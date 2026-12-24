"""Plan independent native certificate replays, then compose their Lean proofs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

from native_refinement import write_refinement

ROOT = Path(__file__).resolve().parent
replay_module = runpy.run_path(str(ROOT / 'replay-native.py'))
native_cases = replay_module['native_cases']
checked_action_count = replay_module['checked_action_count']
regenerate = replay_module['regenerate']
complete_split_cases = replay_module['complete_split_cases']
complete_template_cases = replay_module['complete_template_cases']
template_cuts = replay_module['template_cuts']
split_generator_args = replay_module['split_generator_args']
split_case_groups = replay_module['split_case_groups']
split_case_label = replay_module['split_case_label']
split_case_description = replay_module['split_case_description']
BINS = ROOT / '.lake/build/bin'

ROOT_FLAGS = {
    'root': [], 'strong-root': ['--strong'], 'ordered-root': ['--ordered'],
    'degree-root': ['--degree'], 'pair-root': ['--pair'], 'lex-root': ['--lex'],
    'compact-root': ['--compact'], 'counter-root': ['--counter'], 'exact-root': ['--exact'], 'face-root': ['--root-faces'], 'singleton-root': ['--singleton-faces'], 'source-root': ['--source'], 'state-root': ['--state-ranks'], 'activation-root': ['--activation-ranks'], 'union-root': ['--union-ranks'], 'sink-root': ['--sink'], 'sink-union-root': ['--sink-union'], 'source-three-root': ['--source-three'], 'source-three-union-root': ['--source-three-union'], 'parity-root': ['--parity-closure'], 'missing-root': ['--missing-sources'], 'missing-parity-root': ['--missing-parity'], 'cooccurring-root': ['--cooccurring-sources'], 'blocker-root': ['--omitted-blockers'], 'flat-missing-root': ['--flat-missing-sources'], 'flat-blocker-root': ['--flat-omitted-blockers'], 'nary-missing-root': ['--nary-missing-sources'], 'nary-blocker-root': ['--nary-omitted-blockers'], 'nary-reachable-blocker-root': ['--nary-reachable-blockers'], 'grouped-root': [], 'grouped-activation-root': ['--activation'],
    'refined-strong-root': ['--strong'], 'refined-ordered-root': ['--ordered'],
    'refined-compact-root': ['--compact'], 'refined-sink-root': ['--sink'], 'refined-source-three-root': ['--source-three'], 'refined-sink-union-root': ['--sink-union'], 'refined-parity-closure-root': ['--parity-closure'], 'refined-missing-sources-root': ['--missing-sources'], 'refined-missing-parity-root': ['--missing-parity'], 'refined-cooccurring-sources-root': ['--cooccurring-sources'], 'refined-nary-missing-sources-root': ['--nary-missing-sources'], 'refined-nary-omitted-blockers-root': ['--nary-omitted-blockers'],
}


def make_plan(limit, prefer_run=""):
    if prefer_run and not prefer_run.isdecimal():
        raise ValueError("Expected a numeric preferred native run ID")

    def root_priority(record):
        preferred = bool(prefer_run and record.get("ci_run", "").endswith("/actions/runs/" + prefer_run))
        return (not preferred, record["clauses"])
    direct = {r['dimension']: r for r in json.loads((ROOT / 'direct-formal-certificates.json').read_text())}
    records = json.loads((ROOT / 'native-formal-certificates.json').read_text())
    single, roots, anchors, internal = native_cases(records)
    splits = complete_split_cases(records)
    templates = complete_template_cases(records)
    cases, groups = {}, []

    def add(case_id, generator, arguments, record):
        case = {'generator': generator, 'arguments': arguments,
                'record': {k: v for k, v in record.items() if k not in ('degree_context', 'source_context')}}
        if case_id in cases:
            assert cases[case_id] == case
        else:
            cases[case_id] = case

    for n in range(limit + 1):
        dimension = str(n)
        if n in direct:
            add(dimension, 'finite_decision', [dimension], direct[n])
            groups.append({'mode': 'direct', 'case': dimension, 'parameters': []})
            continue
        if n in single:
            record = single[n]
            mode, _, *parameters = record['arguments']
            add(dimension, 'shared_decision', record['arguments'], record)
            groups.append({'mode': mode, 'case': dimension, 'parameters': parameters})
            continue
        mixed = {}
        for (d, mode, _), batch in roots.items():
            if d != n:
                continue
            for count, record in batch.items():
                if count not in mixed or root_priority(record) < root_priority(mixed[count]):
                    mixed[count] = record
        split_roots = {count: batch for (dimension,count), batch in splits.items() if dimension == n}
        if n >= 11:
            for count, batch in split_roots.items():
                if count in mixed and sum(checked_action_count(r) for r in batch) < checked_action_count(mixed[count]):
                    del mixed[count]
        available = set(mixed) | set(split_roots)
        full = set(range(2, n-1)) <= available
        use_templates = (not full and set(range(2, n-2)) <= available
                         and (n in templates or not template_cuts(n)))
        if full or use_templates:
            items = []
            used_grouped = False
            for count in range(2, n-2 if use_templates else n-1):
                if count not in mixed:
                    mode, parameters, split_groups = split_case_groups(split_roots[count])
                    generator = 'grouped_root_decision' if mode in ('split-grouped-root', 'split-cut-grouped-root', 'split-degree-grouped-root') else 'root_decision'
                    if generator == 'grouped_root_decision':
                        used_grouped = True
                    case_groups = []
                    for group in split_groups:
                        case_ids = []
                        for record in group:
                            label = split_case_label(mode, record)
                            case_id = f'{n}-root-{count}-split-{label}'
                            add(case_id, generator, split_generator_args(record), record)
                            case_ids.append(case_id)
                        case_groups.append(case_ids)
                    items.append({'case_groups': case_groups, 'count': count, 'mode': mode, 'parameters': parameters})
                    continue
                record = mixed[count]
                mode, _, _, *parameters = record['arguments']
                case_id = f'{n}-root-{count}'
                generator = 'root_decision'
                if mode in ('grouped-root', 'grouped-activation-root'):
                    used_grouped = True
                    generator = 'grouped_root_decision'
                add(case_id, generator, [*ROOT_FLAGS[mode], dimension, str(count), *parameters], record)
                items.append({'case': case_id, 'count': count, 'mode': mode, 'parameters': parameters})
            if use_templates:
                template_items = []
                for cuts, record in sorted(templates.get(n, {}).items()):
                    _, _, *parameters = record['arguments']
                    case_id = f'{n}-template-' + '-'.join(map(str, cuts))
                    add(case_id, 'target_template_decision', [dimension, *parameters], record)
                    template_items.append({'case': case_id, 'cuts': cuts, 'parameters': parameters[3:]})
                group_mode = 'mixed-root-hybrid-templates' if used_grouped else 'mixed-root-templates'
                groups.append({'mode': group_mode, 'dimension': n, 'items': items, 'templates': template_items})
            else:
                group_mode = 'mixed-root-hybrid' if used_grouped else 'mixed-root-strict'
                groups.append({'mode': group_mode, 'dimension': n, 'items': items})
            continue
        complete = [(key, batch) for key, batch in anchors.items()
                    if key[0] == n and (n, key[2]) in internal
                    and set(batch) == {(k, d) for k in range(2, n) for d in range(1, k)}]
        if complete:
            (_, mode, parameters), batch = min(complete, key=lambda pair: sum(r['clauses'] for r in pair[1].values()))
            internal_id = f'{n}-internal'
            add(internal_id, 'internal_anchor_decision', ['--ranked', dimension, *parameters],
                internal[n, parameters])
            items = []
            for (k, d), record in sorted(batch.items()):
                case_id = f'{n}-anchor-{k}-{d}'
                add(case_id, 'shared_decision', record['arguments'], record)
                items.append({'case': case_id, 'length': k, 'distance': d})
            groups.append({'mode': mode, 'dimension': n, 'parameters': parameters,
                           'internal': internal_id, 'items': items})
            continue
        raise RuntimeError(f'No complete native family for dimension {n}')
    assert len(groups) == limit + 1 and all(isinstance(group, dict) for group in groups), \
        'Expected one mathematical proof group for each dimension'
    return {'limit': limit, 'cases': cases, 'groups': groups}


def solve_case(plan, case_id, output):
    case = plan['cases'][case_id]
    record = case['record']
    output.mkdir(parents=True, exist_ok=True)
    subprocess.run(['lake', 'build', case['generator']], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as directory:
        prefix = Path(directory) / 'problem'
        args = case['arguments']
        if 'refinement' in record:
            refinement = Path(directory) / 'refinement.txt'
            write_refinement(refinement, record['refinement'])
            args = ['--refine', str(refinement), *args]
        proof = regenerate(BINS / case['generator'], args, record, prefix)
        subprocess.run([str(BINS / case['generator']), '--check', *args, str(proof)], check=True)
        shutil.move(proof, output / 'proof.lrat')
    print(f'Checked {case_id}', flush=True)


def remote_proof_path(path):
    target = path.resolve()
    if target.name != 'proof.lrat' or not target.parent.name.startswith('proof-'):
        raise ValueError(f'Invalid remote proof path: {path}')
    return target


def fetch_proof(run, path):
    target = remote_proof_path(path)
    assert run.isdecimal()
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        raise FileExistsError(target)
    plan = json.loads(Path(os.environ['AND_NET_RANGE_FETCH_PLAN']).read_text())
    case = plan['cases'][target.parent.name.removeprefix('proof-')]
    source = case.get('reused_from', run)
    artifact = case.get('reused_artifact', target.parent.name)
    subprocess.run(['gh', 'run', 'download', source, '--repo', os.environ['GITHUB_REPOSITORY'],
                    '--name', artifact, '--dir', str(target.parent)], check=True)
    if not target.is_file():
        raise FileNotFoundError(target)
    if case.get('reused_kind') == 'native':
        with target.open('rb') as stream:
            if hashlib.file_digest(stream, 'sha256').hexdigest() != case['record']['lrat_sha256']:
                raise RuntimeError(f'Proof checksum mismatch for {artifact}')


def release_proof(path):
    remote_proof_path(path).unlink()


def compose(plan, root, run_id=None):
    root = root.resolve()
    root.mkdir(parents=True, exist_ok=True)

    def proof(case_id):
        path = root / f'proof-{case_id}' / 'proof.lrat'
        if not run_id and not path.is_file():
            raise FileNotFoundError(path)
        return path

    def link_proof(path, case_id):
        source = proof(case_id)
        if run_id:
            path.symlink_to(source)
        else:
            path.hardlink_to(source)

    descriptions = []
    for group in plan['groups']:
        mode = group['mode']
        if 'case' in group:
            descriptions.append('|'.join([mode, *group['parameters'], str(proof(group['case']))]))
            continue
        directory = root / f'dimension-{group["dimension"]}'
        directory.mkdir(exist_ok=True)
        if mode in ('mixed-root', 'mixed-root-strict', 'mixed-root-templates', 'mixed-root-hybrid', 'mixed-root-hybrid-templates'):
            for item in group['items']:
                if 'case_groups' in item:
                    proof_descriptions = [split_case_description(item['mode'],
                        [plan['cases'][case]['record'] for case in group], [str(proof(case)) for case in group])
                        for group in item['case_groups']]
                    (directory / f'root-{item["count"]}.txt').write_text('|'.join(
                        [item['mode'], *item['parameters'], *proof_descriptions]))
                    continue
                if 'cases' in item:
                    (directory / f'root-{item["count"]}.txt').write_text('|'.join(
                        [item['mode'], *item['parameters'], *(str(proof(case)) for case in item['cases'])]))
                    continue
                record = plan['cases'][item['case']]['record']
                extra = []
                if 'refinement' in record:
                    trace = directory / f'root-{item["count"]}.refine'
                    write_refinement(trace, record['refinement'])
                    extra.append(str(trace))
                (directory / f'root-{item["count"]}.txt').write_text(
                    '|'.join([item['mode'], *item['parameters'], *extra, str(proof(item['case']))]))
            for item in group.get('templates', []):
                label = 'template-' + '-'.join(map(str, item['cuts']))
                (directory / f'{label}.txt').write_text('|'.join(
                    ['target-template', *item['parameters'], str(proof(item['case']))]))
            descriptions.append(f'{mode}|{directory}')
        else:
            link_proof(directory / 'internal.lrat', group['internal'])
            for item in group['items']:
                link_proof(directory / f'anchor-{item["length"]}-{item["distance"]}.lrat', item['case'])
            descriptions.append('|'.join([mode, *group['parameters'], str(directory)]))
    subprocess.run(['lake', 'build', 'certified_range'], cwd=ROOT, check=True)
    env = os.environ.copy()
    if run_id:
        fetch_plan = root / 'fetch-plan.json'
        fetch_plan.write_text(json.dumps(plan))
        env.update(AND_NET_RANGE_RUN_ID=run_id, AND_NET_RANGE_HELPER=str(Path(__file__).resolve()),
                   AND_NET_RANGE_FETCH_PLAN=str(fetch_plan))
    subprocess.run([str(BINS / 'certified_range'), *descriptions], env=env, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest='operation', required=True)
    plan_parser = sub.add_parser('plan')
    plan_parser.add_argument('limit', type=int)
    plan_parser.add_argument('output', type=Path)
    plan_parser.add_argument('--prefer-run', default='')
    case_parser = sub.add_parser('case')
    case_parser.add_argument('plan', type=Path)
    case_parser.add_argument('case_id')
    case_parser.add_argument('output', type=Path)
    compose_parser = sub.add_parser('compose')
    compose_parser.add_argument('plan', type=Path)
    compose_parser.add_argument('root', type=Path)
    compose_parser.add_argument('--run-id')
    fetch_parser = sub.add_parser('fetch-proof')
    fetch_parser.add_argument('run')
    fetch_parser.add_argument('path', type=Path)
    release_parser = sub.add_parser('release-proof')
    release_parser.add_argument('path', type=Path)
    args = parser.parse_args()
    if args.operation == 'plan':
        args.output.write_text(json.dumps(make_plan(args.limit, args.prefer_run), indent=2) + '\n')
    elif args.operation == 'fetch-proof':
        fetch_proof(args.run, args.path)
    elif args.operation == 'release-proof':
        release_proof(args.path)
    else:
        plan = json.loads(args.plan.read_text())
        if args.operation == 'case':
            solve_case(plan, args.case_id, args.output)
        else:
            compose(plan, args.root, args.run_id)

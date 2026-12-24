"""Regenerate native certificates and compose the fixed-point theorem in Lean."""
import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess
import tempfile

from native_refinement import write_refinement
from kissat_proof import reproduce as reproduce_kissat

ROOT = Path(__file__).resolve().parent


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def regenerate(generator, arguments, record, prefix):
    formula, proof, log = (prefix.with_suffix(ext) for ext in ('.cnf', '.lrat', '.log'))
    subprocess.run([str(generator), *arguments, str(formula)], check=True)
    if digest(formula) != record['cnf_sha256']:
        raise RuntimeError(f'Formula checksum mismatch for {arguments}')
    seed = record.get('solver_seed', 0)
    if record.get('solver') == 'kissat':
        reproduce_kissat(formula, proof, seed, log)
    else:
        configuration = record.get('solver_configuration', 'default')
        flags = {'default': [], 'unsat': ['--unsat']}[configuration]
        with log.open('w') as stream:
            result = subprocess.run(['cadical', *flags, '--lrat', '--binary', f'--seed={seed}', str(formula), str(proof)],
                                    stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode != 20:
            raise RuntimeError(f'Expected UNSAT for {arguments}, got {result.returncode}')
    return proof


def native_cases(records):
    single, roots, anchors, internal = {}, {}, {}, {}
    for record in records:
        mode, dimension, *parameters = record['arguments']
        n = int(dimension)
        if mode in ('minimum', 'strong', 'expanded', 'ranked'):
            existing = single.get(n)
            if existing is None or record['clauses'] < existing['clauses']:
                single[n] = record
        elif mode in ('root', 'strong-root', 'ordered-root', 'degree-root', 'pair-root', 'lex-root', 'compact-root', 'counter-root', 'exact-root', 'face-root', 'singleton-root', 'source-root', 'state-root', 'activation-root', 'union-root', 'sink-root', 'sink-union-root', 'source-three-root', 'source-three-union-root', 'parity-root', 'missing-root', 'missing-parity-root', 'cooccurring-root', 'blocker-root', 'flat-missing-root', 'flat-blocker-root', 'nary-missing-root', 'nary-blocker-root', 'nary-reachable-blocker-root', 'grouped-root', 'grouped-activation-root', 'refined-strong-root', 'refined-ordered-root', 'refined-compact-root', 'refined-sink-root', 'refined-source-three-root', 'refined-sink-union-root', 'refined-parity-closure-root', 'refined-missing-sources-root', 'refined-missing-parity-root', 'refined-cooccurring-sources-root', 'refined-nary-missing-sources-root', 'refined-nary-omitted-blockers-root'):
            count, *args = parameters
            roots.setdefault((n, mode, tuple(args)), {})[int(count)] = record
        elif mode in ('ranked-anchor', 'ordered-anchor', 'compact-anchor'):
            k, d, *args = parameters
            anchors.setdefault((n, mode, tuple(args)), {})[(int(k), int(d))] = record
        elif mode == 'ranked-internal':
            internal[(n, tuple(parameters))] = record
    return single, roots, anchors, internal


def checked_action_count(record):
    match = re.search(r'(\d+) actions', record.get('lean_checker', ''))
    return int(match[1]) if match else record['clauses']


def complete_split_cases(records):
    """Collect exhaustive root masks and degree partitions, including refined degrees."""
    groups, degrees, seconds, pairs, sources = {}, {}, {}, {}, {}
    for record in records:
        mode, *args = record['arguments']
        if mode == 'split-source-second-structural-cut-mask-grouped-root':
            dimension, roots, max_cycle, fuel, faces, cut, mask, second, key = map(int, args)
            if second != 0:
                continue
            degree = roots-cut
            degrees.setdefault((dimension, roots, max_cycle, fuel, faces), {}).setdefault(degree, {})
            batch = sources.setdefault((dimension, roots, max_cycle, fuel, faces, degree, mask), {})
        elif mode == 'split-pair-second-structural-cut-mask-grouped-root':
            dimension, roots, max_cycle, fuel, faces, cut, mask, second, key = map(int, args)
            degree = roots-cut
            degrees.setdefault((dimension, roots, max_cycle, fuel, faces), {}).setdefault(degree, {})
            batch = pairs.setdefault((dimension, roots, max_cycle, fuel, faces, degree, mask, second), {})
        elif mode == 'split-second-structural-cut-mask-grouped-root':
            dimension, roots, max_cycle, fuel, faces, cut, mask, key = map(int, args)
            degree = roots-cut
            degrees.setdefault((dimension, roots, max_cycle, fuel, faces), {}).setdefault(degree, {})
            batch = seconds.setdefault((dimension, roots, max_cycle, fuel, faces, degree, mask), {})
        elif mode in ('split-degree-grouped-root', 'split-degree-mask-grouped-root', 'split-structural-cut-mask-grouped-root'):
            dimension, roots, max_cycle, fuel, faces, index, *masks = map(int, args)
            degree = roots-index if mode == 'split-structural-cut-mask-grouped-root' else index
            batch = degrees.setdefault((dimension, roots, max_cycle, fuel, faces), {}).setdefault(degree, {})
            key = masks[0] if masks else -1
        elif mode in ('split-source-root', 'split-state-root', 'split-source-three-root', 'split-missing-root', 'split-grouped-root', 'split-cut-grouped-root', 'split-structural-cut-grouped-root'):
            dimension, roots, max_cycle, fuel, faces, key = map(int, args)
            group_mode = 'split-cut-grouped-root' if mode == 'split-structural-cut-grouped-root' else mode
            batch = groups.setdefault((dimension, roots, group_mode, max_cycle, fuel, faces), {})
        else:
            continue
        previous = batch.get(key)
        if previous is None or record['clauses'] < previous['clauses']:
            batch[key] = record

    complete = {}

    def retain(dimension, roots, batch):
        old = complete.get((dimension, roots))
        cost = checked_action_count if dimension >= 11 else lambda record: record['clauses']
        if old is None or sum(cost(r) for r in batch) < sum(cost(r) for r in old):
            complete[dimension, roots] = batch

    for (dimension, roots, mode, _, _, _), batch in groups.items():
        if mode == 'split-cut-grouped-root':
            required = range(roots+1)
        elif dimension == roots + 2 and mode == 'split-source-root':
            required = [1]
        else:
            required = range(4)
        if set(required) <= set(batch):
            retain(dimension, roots, [batch[mask] for mask in required])

    for (dimension, roots, max_cycle, fuel, faces), batch in degrees.items():
        cut_cases = groups.get((dimension, roots, 'split-cut-grouped-root', max_cycle, fuel, faces), {})
        root_masks = groups.get((dimension, roots, 'split-grouped-root', max_cycle, fuel, faces), {})
        chosen = []
        for degree in range(roots + 1):
            cases = batch.get(degree, {})
            if -1 in cases:
                chosen.append(cases[-1])
            elif roots-degree in cut_cases:
                chosen.append(cut_cases[roots-degree])
            else:
                masks = []
                for mask in range(4):
                    subcases = seconds.get((dimension, roots, max_cycle, fuel, faces, degree, mask), {})
                    if mask in cases:
                        masks.append(cases[mask])
                    elif mask in root_masks:
                        masks.append({**root_masks[mask], 'degree_context': degree})
                    else:
                        refinements = []
                        for second in range(4):
                            pair_cases = pairs.get((dimension, roots, max_cycle, fuel, faces, degree, mask, second), {})
                            source_cases = sources.get((dimension, roots, max_cycle, fuel, faces, degree, mask), {})
                            if second in subcases:
                                refinements.append(subcases[second])
                            elif {0, 1} <= set(pair_cases):
                                refinements.extend(pair_cases[bit] for bit in (0, 1))
                            elif second == 0 and all(source in source_cases or int(source == roots-1) in pair_cases
                                                     for source in range(roots+2)):
                                refinements.extend(source_cases[source] if source in source_cases else
                                    {**pair_cases[int(source == roots-1)], 'source_context': source}
                                    for source in range(roots+2))
                            else:
                                break
                        else:
                            masks.extend(refinements)
                            continue
                        break
                else:
                    chosen.extend(masks)
                    continue
                break
        else:
            retain(dimension, roots, chosen)
    return complete


def split_case_groups(batch):
    """Return replay parameters and proof groups in the order Lean requires."""
    mode = batch[0]['arguments'][0]
    parameters = batch[0]['arguments'][3:6]
    if any(record['arguments'][0] in ('split-cut-grouped-root', 'split-structural-cut-grouped-root', 'split-structural-cut-mask-grouped-root', 'split-second-structural-cut-mask-grouped-root', 'split-pair-second-structural-cut-mask-grouped-root', 'split-source-second-structural-cut-mask-grouped-root') for record in batch):
        by_cut = {}
        for record in batch:
            kind, _, roots, _, _, _, index, *_ = record['arguments']
            cut = int(index) if kind in ('split-cut-grouped-root', 'split-structural-cut-grouped-root', 'split-structural-cut-mask-grouped-root', 'split-second-structural-cut-mask-grouped-root', 'split-pair-second-structural-cut-mask-grouped-root', 'split-source-second-structural-cut-mask-grouped-root') else int(roots)-record.get('degree_context', int(index))
            by_cut.setdefault(cut, []).append(record)
        return 'split-cut-grouped-root', parameters, [by_cut[c] for c in sorted(by_cut)]
    if mode in ('split-degree-grouped-root', 'split-degree-mask-grouped-root') or any('degree_context' in r for r in batch):
        by_degree = {}
        for record in batch:
            by_degree.setdefault(record.get('degree_context', int(record['arguments'][6])), []).append(record)
        return 'split-degree-grouped-root', parameters, list(by_degree.values())
    if len(batch) == 1:
        mode = 'split-two-target-root-one-mask'
    return mode, parameters, [[record] for record in batch]


def split_case_label(mode, record):
    if 'degree_context' in record:
        return 'root-mask-' + record['arguments'][-1]
    label = '-'.join(record['arguments'][6:])
    if mode == 'split-cut-grouped-root':
        kind = {
            'split-cut-grouped-root': 'cut',
            'split-structural-cut-grouped-root': 'structural-cut',
            'split-structural-cut-mask-grouped-root': 'structural-mask',
            'split-second-structural-cut-mask-grouped-root': 'second',
            'split-pair-second-structural-cut-mask-grouped-root': 'pair',
            'split-source-second-structural-cut-mask-grouped-root': 'source',
        }.get(record['arguments'][0], 'degree')
        return f'{kind}-{label}'
    return label


def split_case_description(mode, group, paths):
    kind = group[0]['arguments'][0]
    if mode == 'split-cut-grouped-root' and any(r['arguments'][0] in (
            'split-structural-cut-mask-grouped-root', 'split-second-structural-cut-mask-grouped-root', 'split-pair-second-structural-cut-mask-grouped-root', 'split-source-second-structural-cut-mask-grouped-root') for r in group):
        by_mask = {}
        for record, path in zip(group, paths):
            mask_kind = record['arguments'][0]
            mask = int(record['arguments'][6 if mask_kind == 'split-grouped-root' else 7])
            by_mask.setdefault(mask, []).append((record,path))
        descriptions = []
        for mask in range(4):
            entries = by_mask[mask]
            if any(r['arguments'][0] in ('split-second-structural-cut-mask-grouped-root',
                                        'split-pair-second-structural-cut-mask-grouped-root', 'split-source-second-structural-cut-mask-grouped-root') for r, _ in entries):
                by_second = {}
                for record, path in entries:
                    by_second.setdefault(int(record['arguments'][8]), []).append((record,path))
                second_paths = []
                for second in range(4):
                    subcases = by_second[second]
                    if any(r['arguments'][0] == 'split-source-second-structural-cut-mask-grouped-root' for r, _ in subcases):
                        assert all(r['arguments'][0] in ('split-source-second-structural-cut-mask-grouped-root', 'split-pair-second-structural-cut-mask-grouped-root') for r, _ in subcases)
                        second_paths.append('parents:' + '+'.join('pair:' + path if r['arguments'][0] == 'split-pair-second-structural-cut-mask-grouped-root' else path for r, path in subcases))
                    elif len(subcases) == 2:
                        assert all(r['arguments'][0] == 'split-pair-second-structural-cut-mask-grouped-root' for r, _ in subcases)
                        second_paths.append('pair:' + '+'.join(path for _, path in subcases))
                    else:
                        [(record,path)] = subcases
                        assert record['arguments'][0] == 'split-second-structural-cut-mask-grouped-root'
                        second_paths.append(path)
                descriptions.append('second:' + ';'.join(second_paths))
            else:
                [(record,path)] = entries
                kind = record['arguments'][0]
                marker = 'root:' if kind == 'split-grouped-root' else 'structural:' if kind == 'split-structural-cut-mask-grouped-root' else ''
                descriptions.append(marker + path)
        return 'masks:' + ','.join(descriptions)
    if mode == 'split-cut-grouped-root' and kind == 'split-structural-cut-grouped-root':
        prefix = 'structural:'
    elif mode == 'split-cut-grouped-root' and kind != mode:
        prefix = 'degree:'
    else:
        prefix = ''
    if mode in ('split-degree-grouped-root', 'split-cut-grouped-root'):
        paths = ['root:' + path if record['arguments'][0] == 'split-grouped-root' else path
                 for record, path in zip(group, paths)]
    return prefix + ','.join(paths)


def template_cuts(dimension):
    return {(first, second, third)
            for first in range(2, dimension + 1)
            for second in range(first + 2, dimension + 1)
            for third in range(second + 2, dimension + 1)}


def complete_template_cases(records):
    groups = {}
    for record in records:
        mode, dimension, *parameters = record['arguments']
        if mode != 'target-template':
            continue
        dimension = int(dimension)
        cuts = tuple(map(int, parameters[:3]))
        if cuts not in template_cuts(dimension):
            continue
        group = groups.setdefault(dimension, {})
        previous = group.get(cuts)
        if previous is None or record['clauses'] < previous['clauses']:
            group[cuts] = record
    return {dimension: group for dimension, group in groups.items()
            if set(group) == template_cuts(dimension)}


def split_generator_args(record):
    mode, *case, mask = record['arguments']
    if mode == 'split-source-second-structural-cut-mask-grouped-root':
        *case, cut, first, second = case
        return ['--source-second-cut-mask', cut, first, second, mask, *case]
    if mode == 'split-pair-second-structural-cut-mask-grouped-root':
        *case, cut, first, second = case
        return ['--pair-second-cut-mask', cut, first, second, mask, *case]
    if mode == 'split-second-structural-cut-mask-grouped-root':
        *case, cut, first = case
        return ['--second-cut-mask', cut, first, mask, *case]
    if mode == 'split-structural-cut-mask-grouped-root':
        *case, cut = case
        return ['--structural-cut-mask', cut, mask, *case]
    if mode == 'split-degree-mask-grouped-root':
        *case, degree = case
        return ['--degree-mask', degree, mask, *case]
    if mode == 'split-degree-grouped-root':
        return ['--degree-split', mask, *case]
    if mode == 'split-structural-cut-grouped-root':
        return ['--structural-cut', mask, *case]
    if mode == 'split-cut-grouped-root':
        return ['--cut', mask, *case]
    if mode == 'split-grouped-root':
        return ['--split', mask, *case]
    flag = {'split-source-root': '--source', 'split-state-root': '--state-ranks',
            'split-source-three-root': '--source-three', 'split-missing-root': '--missing-sources'}[mode]
    return ['--split', mask, flag, *case]


def replay(limit):
    direct = {r['dimension']: r for r in json.loads((ROOT / 'direct-formal-certificates.json').read_text())}
    records = json.loads((ROOT / 'native-formal-certificates.json').read_text())
    single, roots, anchors, internal = native_cases(records)
    splits = complete_split_cases(records)
    templates = complete_template_cases(records)
    subprocess.run(['lake', 'build', 'finite_decision', 'shared_decision', 'root_decision',
                    'internal_anchor_decision', 'certified_range'], cwd=ROOT, check=True)
    binpath = ROOT / '.lake/build/bin'
    cases = []
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for dimension in range(limit + 1):
            prefix = root / str(dimension)
            if dimension in direct:
                proof = regenerate(binpath / 'finite_decision', [str(dimension)], direct[dimension], prefix)
                cases.append(f'direct|{proof}')
                continue
            if dimension in single:
                record = single[dimension]
                args = record['arguments']
                proof = regenerate(binpath / 'shared_decision', args, record, prefix)
                mode, _, *parameters = args
                cases.append('|'.join([mode, *parameters, str(proof)]))
                continue
            complete_roots = [(key, batch) for key, batch in roots.items()
                              if key[0] == dimension and key[1] in ('root', 'strong-root', 'ordered-root', 'degree-root')
                              and set(range(2, dimension)) <= set(batch)]
            if complete_roots:
                (_, mode, parameters), batch = min(complete_roots, key=lambda item: sum(r['clauses'] for r in item[1].values()))
                prefix.mkdir()
                flags = {'root': [], 'strong-root': ['--strong'], 'ordered-root': ['--ordered'], 'degree-root': ['--degree']}[mode]
                for count in range(2, dimension):
                    record = batch[count]
                    args = [*flags, str(dimension), str(count), *parameters]
                    regenerate(binpath / 'root_decision', args, record, prefix / f'root-{count}')
                cases.append('|'.join([mode, *parameters, str(prefix)]))
                continue
            mixed_roots = {}
            for (n, mode, parameters), batch in roots.items():
                if n != dimension:
                    continue
                for count, record in batch.items():
                    previous = mixed_roots.get(count)
                    if previous is None or record['clauses'] < previous['clauses']:
                        mixed_roots[count] = record
            split_roots = {count: batch for (n,count), batch in splits.items() if n == dimension}
            if dimension >= 11:
                for count, batch in split_roots.items():
                    if count in mixed_roots and sum(checked_action_count(r) for r in batch) < checked_action_count(mixed_roots[count]):
                        del mixed_roots[count]
            available = set(mixed_roots) | set(split_roots)
            full = set(range(2, dimension-1)) <= available
            use_templates = (not full and set(range(2, dimension-2)) <= available
                             and (dimension in templates or not template_cuts(dimension)))
            if full or use_templates:
                prefix.mkdir()
                flags = {'root': [], 'strong-root': ['--strong'],
                         'ordered-root': ['--ordered'], 'degree-root': ['--degree'],
                         'pair-root': ['--pair'], 'lex-root': ['--lex'], 'compact-root': ['--compact'], 'counter-root': ['--counter'], 'exact-root': ['--exact'], 'face-root': ['--root-faces'], 'singleton-root': ['--singleton-faces'], 'source-root': ['--source'], 'state-root': ['--state-ranks'], 'activation-root': ['--activation-ranks'], 'union-root': ['--union-ranks'], 'sink-root': ['--sink'], 'sink-union-root': ['--sink-union'], 'source-three-root': ['--source-three'], 'source-three-union-root': ['--source-three-union'], 'parity-root': ['--parity-closure'], 'missing-root': ['--missing-sources'], 'missing-parity-root': ['--missing-parity'], 'cooccurring-root': ['--cooccurring-sources'], 'blocker-root': ['--omitted-blockers'], 'flat-missing-root': ['--flat-missing-sources'], 'flat-blocker-root': ['--flat-omitted-blockers'], 'nary-missing-root': ['--nary-missing-sources'], 'nary-blocker-root': ['--nary-omitted-blockers'], 'nary-reachable-blocker-root': ['--nary-reachable-blockers'], 'grouped-root': [], 'grouped-activation-root': ['--activation'],
                         'refined-strong-root': ['--strong'], 'refined-ordered-root': ['--ordered'], 'refined-compact-root': ['--compact'], 'refined-sink-root': ['--sink'], 'refined-source-three-root': ['--source-three'], 'refined-sink-union-root': ['--sink-union'], 'refined-parity-closure-root': ['--parity-closure'], 'refined-missing-sources-root': ['--missing-sources'], 'refined-missing-parity-root': ['--missing-parity'], 'refined-cooccurring-sources-root': ['--cooccurring-sources'], 'refined-nary-missing-sources-root': ['--nary-missing-sources'], 'refined-nary-omitted-blockers-root': ['--nary-omitted-blockers']}
                used_grouped = False
                for count in range(2, dimension-2 if use_templates else dimension-1):
                    if count not in mixed_roots:
                        mode, parameters, groups = split_case_groups(split_roots[count])
                        generator = 'grouped_root_decision' if mode in ('split-grouped-root', 'split-cut-grouped-root', 'split-degree-grouped-root') else 'root_decision'
                        if generator == 'grouped_root_decision':
                            used_grouped = True
                            subprocess.run(['lake', 'build', generator], cwd=ROOT, check=True)
                        descriptions = []
                        proof_paths = {}
                        for group in groups:
                            proofs = []
                            for record in group:
                                label = split_case_label(mode, record)
                                if label not in proof_paths:
                                    proof_paths[label] = regenerate(binpath / generator, split_generator_args(record),
                                                                    record, prefix / f'root-{count}-split-{label}')
                                proofs.append(str(proof_paths[label]))
                            descriptions.append(split_case_description(mode, group, proofs))
                        (prefix / f'root-{count}.txt').write_text('|'.join([mode, *parameters, *descriptions]))
                        continue
                    record = mixed_roots[count]
                    mode, n, roots_count, *parameters = record['arguments']
                    args = [*flags[mode], n, roots_count, *parameters]
                    extra = []
                    if mode.startswith('refined-'):
                        trace = prefix / f'root-{count}.refine'
                        write_refinement(trace, record['refinement'])
                        args = ['--refine', str(trace), *args]
                        extra.append(str(trace))
                    generator = 'root_decision'
                    if mode in ('grouped-root', 'grouped-activation-root'):
                        used_grouped = True
                        generator = 'grouped_root_decision'
                        subprocess.run(['lake', 'build', generator], cwd=ROOT, check=True)
                    proof = regenerate(binpath / generator, args, record, prefix / f'root-{count}')
                    (prefix / f'root-{count}.txt').write_text('|'.join([mode, *parameters, *extra, str(proof)]))
                if use_templates:
                    subprocess.run(['lake', 'build', 'target_template_decision'], cwd=ROOT, check=True)
                    for cuts, record in sorted(templates.get(dimension, {}).items()):
                        _, _, *parameters = record['arguments']
                        label = 'template-' + '-'.join(map(str, cuts))
                        proof = regenerate(binpath / 'target_template_decision', [str(dimension), *parameters], record, prefix / label)
                        (prefix / f'{label}.txt').write_text('|'.join(['target-template', *parameters[3:], str(proof)]))
                    group_mode = 'mixed-root-hybrid-templates' if used_grouped else 'mixed-root-templates'
                else:
                    group_mode = 'mixed-root-hybrid' if used_grouped else 'mixed-root-strict'
                cases.append(f'{group_mode}|{prefix}')
                continue
            complete_anchors = [(key, batch) for key, batch in anchors.items()
                               if key[0] == dimension and (key[0], key[2]) in internal
                               and set(batch) == {(k,d) for k in range(2,dimension) for d in range(1,k)}]
            if complete_anchors:
                key, batch = complete_anchors[0]
                _, mode, parameters = key
                prefix.mkdir()
                regenerate(binpath / 'internal_anchor_decision', ['--ranked', str(dimension), *parameters],
                           internal[(dimension, parameters)], prefix / 'internal')
                for (k,d), record in sorted(batch.items()):
                    regenerate(binpath / 'shared_decision', record['arguments'], record, prefix / f'anchor-{k}-{d}')
                cases.append('|'.join([mode, *parameters, str(prefix)]))
                continue
            raise RuntimeError(f'No complete native certificate family for dimension {dimension}')
        subprocess.run([str(binpath / 'certified_range'), *cases], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('limit', type=int, default=7, nargs='?')
    args = parser.parse_args()
    replay(args.limit)

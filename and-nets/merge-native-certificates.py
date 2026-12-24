"""Audit and merge native Lean certificate records from a CI campaign."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from native_refinement import write_refinement

ROOT = Path(__file__).resolve().parent


def command(arguments):
    mode, *parameters = arguments
    executables = ROOT / '.lake/build/bin'
    if mode == 'split-source-second-structural-cut-mask-grouped-root':
        *case, cut, mask, second, source = parameters
        return [str(executables / 'grouped_root_decision'), '--source-second-cut-mask', cut, mask, second, source, *case]
    if mode == 'split-pair-second-structural-cut-mask-grouped-root':
        *case, cut, mask, second, bit = parameters
        return [str(executables / 'grouped_root_decision'), '--pair-second-cut-mask', cut, mask, second, bit, *case]
    if mode == 'split-second-structural-cut-mask-grouped-root':
        *case, cut, mask, second = parameters
        return [str(executables / 'grouped_root_decision'), '--second-cut-mask', cut, mask, second, *case]
    if mode == 'split-structural-cut-mask-grouped-root':
        *case, cut, mask = parameters
        return [str(executables / 'grouped_root_decision'), '--structural-cut-mask', cut, mask, *case]
    if mode == 'split-degree-mask-grouped-root':
        *case, degree, mask = parameters
        return [str(executables / 'grouped_root_decision'), '--degree-mask', degree, mask, *case]
    if mode == 'split-degree-grouped-root':
        *case, degree = parameters
        return [str(executables / 'grouped_root_decision'), '--degree-split', degree, *case]
    if mode == 'split-structural-cut-grouped-root':
        *case, cut = parameters
        return [str(executables / 'grouped_root_decision'), '--structural-cut', cut, *case]
    if mode == 'split-cut-grouped-root':
        *case, cut = parameters
        return [str(executables / 'grouped_root_decision'), '--cut', cut, *case]
    if mode == 'split-grouped-root':
        *case, mask = parameters
        return [str(executables / 'grouped_root_decision'), '--split', mask, *case]
    if mode in ('split-source-root', 'split-state-root', 'split-source-three-root', 'split-missing-root'):
        *case, mask = parameters
        flag = {'split-source-root': '--source', 'split-state-root': '--state-ranks',
                'split-source-three-root': '--source-three', 'split-missing-root': '--missing-sources'}[mode]
        return [str(executables / 'root_decision'), '--split', mask, flag, *case]
    if mode in ('root', 'strong-root', 'ordered-root', 'degree-root', 'pair-root', 'lex-root', 'compact-root', 'counter-root', 'exact-root', 'face-root', 'singleton-root', 'source-root', 'state-root', 'activation-root', 'union-root', 'sink-root', 'sink-union-root', 'source-three-root', 'source-three-union-root', 'parity-root', 'missing-root', 'missing-parity-root', 'cooccurring-root', 'blocker-root', 'flat-missing-root', 'flat-blocker-root', 'nary-missing-root', 'nary-blocker-root', 'nary-reachable-blocker-root'):
        return [str(executables / 'root_decision'), *(['--strong'] if mode == 'strong-root' else ['--ordered'] if mode == 'ordered-root' else ['--degree'] if mode == 'degree-root' else ['--pair'] if mode == 'pair-root' else ['--lex'] if mode == 'lex-root' else ['--compact'] if mode == 'compact-root' else ['--counter'] if mode == 'counter-root' else ['--exact'] if mode == 'exact-root' else ['--root-faces'] if mode == 'face-root' else ['--singleton-faces'] if mode == 'singleton-root' else ['--source'] if mode == 'source-root' else ['--state-ranks'] if mode == 'state-root' else ['--activation-ranks'] if mode == 'activation-root' else ['--union-ranks'] if mode == 'union-root' else ['--sink'] if mode == 'sink-root' else ['--sink-union'] if mode == 'sink-union-root' else ['--source-three'] if mode == 'source-three-root' else ['--source-three-union'] if mode == 'source-three-union-root' else ['--parity-closure'] if mode == 'parity-root' else ['--missing-sources'] if mode == 'missing-root' else ['--missing-parity'] if mode == 'missing-parity-root' else ['--cooccurring-sources'] if mode == 'cooccurring-root' else ['--omitted-blockers'] if mode == 'blocker-root' else ['--flat-missing-sources'] if mode == 'flat-missing-root' else ['--flat-omitted-blockers'] if mode == 'flat-blocker-root' else ['--nary-missing-sources'] if mode == 'nary-missing-root' else ['--nary-omitted-blockers'] if mode == 'nary-blocker-root' else ['--nary-reachable-blockers'] if mode == 'nary-reachable-blocker-root' else []), *parameters]
    if mode == 'grouped-activation-root':
        return [str(executables / 'grouped_root_decision'), '--activation', *parameters]
    if mode == 'grouped-root':
        return [str(executables / 'grouped_root_decision'), *parameters]
    if mode == 'target-template':
        return [str(executables / 'target_template_decision'), *parameters]
    if mode in ('internal', 'ranked-internal'):
        return [str(executables / 'internal_anchor_decision'), *(['--ranked'] if mode == 'ranked-internal' else []), *parameters]
    return [str(executables / 'shared_decision'), *arguments]


def audit(record):
    with tempfile.TemporaryDirectory() as directory:
        formula = Path(directory) / 'problem.cnf'
        mode, *parameters = record['arguments']
        if mode.startswith('refined-'):
            trace = Path(directory) / 'refinement.txt'
            write_refinement(trace, record['refinement'])
            generator = ROOT / '.lake/build/bin/root_decision'
            args = [str(generator), '--refine', str(trace), '--' + mode.removeprefix('refined-').removesuffix('-root'), *parameters]
        else:
            args = command(record['arguments'])
        subprocess.run([*args, str(formula)], check=True)
        with formula.open('rb') as stream:
            checksum = hashlib.file_digest(stream, 'sha256').hexdigest()
        with formula.open() as stream:
            _, _, variables, clauses = stream.readline().split()
        assert checksum == record['cnf_sha256']
        assert int(variables) == record['variables']
        assert int(clauses) == record['clauses']


def certificate_key(record):
    return (tuple(record['arguments']), record['cnf_sha256'], record['lrat_sha256'])


def merge(directory, run):
    manifest = ROOT / 'native-formal-certificates.json'
    existing = json.loads(manifest.read_text())
    known = {certificate_key(record) for record in existing}
    subprocess.run(['lake', 'build', 'root_decision', 'internal_anchor_decision', 'shared_decision'], cwd=ROOT, check=True)
    for path in sorted(directory.rglob('result.json')):
        record = json.loads(path.read_text())
        if not isinstance(record, dict) or 'LRAT verified (' not in record.get('lean_checker', ''):
            continue
        key = certificate_key(record)
        if key in known:
            continue
        if record["arguments"][0] in ("grouped-root", "grouped-activation-root", "split-grouped-root", "split-cut-grouped-root", "split-structural-cut-grouped-root", "split-structural-cut-mask-grouped-root", "split-second-structural-cut-mask-grouped-root", "split-pair-second-structural-cut-mask-grouped-root", "split-source-second-structural-cut-mask-grouped-root", "split-degree-grouped-root", "split-degree-mask-grouped-root"):
            subprocess.run(["lake", "build", "grouped_root_decision"], cwd=ROOT, check=True)
        if record["arguments"][0] == "target-template":
            subprocess.run(["lake", "build", "target_template_decision"], cwd=ROOT, check=True)
        audit(record)
        record['ci_run'] = run
        existing.append(record)
        known.add(key)
        print(path.parent.name, record['lean_checker'], 'CNF hash reproduced', flush=True)
    manifest.write_text(json.dumps(existing, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('run')
    args = parser.parse_args()
    merge(args.directory, args.run)

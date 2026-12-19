"""Reconstruct and merge independently checked results from our certificate workflow."""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

from certificate_record import build_record

ROOT = Path(__file__).resolve().parent


def manifest_name(record):
    dimension = record['dimension']
    assert dimension in (10, 11)
    assert 2 <= record['length'] < dimension
    assert 1 <= record['distance'] < record['length']
    if record.get('positive_root_count') is not None:
        assert 2 <= record['positive_root_count'] < dimension
        assert record.get('anchor_external_degree') is None
        assert record.get('anchor_external_inputs') is None
        assert record.get('anchor_sign') is None or (record['length'] == 3 and record['anchor_sign'] == 7)
        return f'certificates-{dimension}-root-subcases.json'
    if record.get('anchor_external_degree') is not None:
        assert record['length'] == 3
        assert record['anchor_sign'] == 7 and record['positive_closure']
        return f'certificates-{dimension}-triangle-subcases.json'
    if record.get('anchor_sign') is not None and record['length'] >= 4:
        mask = record['anchor_sign']
        assert 0 <= mask < (1 << record['length'])
        assert mask.bit_count() % 2 and mask.bit_count() >= 3 and record['positive_closure']
        assert record.get('anchor_external_inputs') is None
        return f'certificates-{dimension}-sign-subcases.json'
    assert record.get('anchor_sign') is None or (record['length'] == 3 and record['anchor_sign'] == 7 and record.get('positive_closure'))
    assert record.get('anchor_external_inputs') is None
    return f'certificates-{dimension}-partial.json'


def check_formula(record):
    formula = build_record(record)
    assert formula.variables == record['variables']
    assert len(formula.clauses) == record['clauses']
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / 'problem.cnf'
        formula.write(path)
        with path.open('rb') as stream:
            assert hashlib.file_digest(stream, 'sha256').hexdigest() == record['cnf_sha256']


def merge(results, run, root=ROOT):
    manifests = {}
    changed = set()
    for path in sorted(results.rglob('result.json')):
        for record in json.loads(path.read_text()):
            if not record.get('lean_checker', '').startswith('LRAT certificate verified ('):
                print(f"{path.parent.name}: solver status {record.get('status')}", flush=True)
                continue
            name = manifest_name(record)
            manifest = root / name
            if name not in manifests:
                manifests[name] = json.loads(manifest.read_text()) if manifest.exists() else []
            existing = manifests[name]
            if any(r['cnf_sha256'] == record['cnf_sha256'] for r in existing):
                continue
            check_formula(record)
            record['ci_run'] = run
            existing.append(record)
            changed.add(name)
            print(f"{path.parent.name}: {record['lean_checker']}; CNF hash reproduced", flush=True)
    for name in sorted(changed):
        records = manifests[name]
        records.sort(key=lambda r: (r['length'], r['distance'], r.get('anchor_external_degree') or '',
                                    r.get('anchor_external_inputs') or '', r['cnf_sha256']))
        (root / name).write_text(json.dumps(records, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('results', type=Path)
    parser.add_argument('run', help='Source GitHub Actions run URL')
    args = parser.parse_args()
    merge(args.results, args.run)

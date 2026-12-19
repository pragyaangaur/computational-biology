"""Regenerate native certificates and compose the fixed-point theorem in Lean."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def replay(limit):
    direct = {r['dimension']: r for r in json.loads((ROOT / 'direct-formal-certificates.json').read_text())}
    native = {}
    for record in json.loads((ROOT / 'native-formal-certificates.json').read_text()):
        mode, dim, *_ = record['arguments']
        if mode in ('minimum', 'strong', 'expanded', 'ranked'):
            existing = native.get(int(dim))
            if existing is None or record['clauses'] < existing['clauses']:
                native[int(dim)] = record
    subprocess.run(['lake', 'build', 'finite_decision', 'shared_decision', 'certified_range'], cwd=ROOT, check=True)
    binpath = ROOT / '.lake/build/bin'
    cases = []
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for dimension in range(limit + 1):
            formula = root / f'{dimension}.cnf'
            proof = root / f'{dimension}.lrat'
            log = root / f'{dimension}.log'
            if dimension in direct:
                record = direct[dimension]
                args = [str(dimension)]
                generator = binpath / 'finite_decision'
                cases.append(f'direct|{proof}')
            else:
                record = native[dimension]
                args = record['arguments']
                generator = binpath / 'shared_decision'
                mode, _, *parameters = args
                cases.append('|'.join([mode, *parameters, str(proof)]))
            subprocess.run([str(generator), *args, str(formula)], check=True)
            if digest(formula) != record['cnf_sha256']:
                raise RuntimeError(f'Formula checksum mismatch for dimension {dimension}')
            with log.open('w') as stream:
                result = subprocess.run(['cadical', '--lrat', '--binary', str(formula), str(proof)],
                                        stdout=stream, stderr=subprocess.STDOUT)
            if result.returncode != 20:
                raise RuntimeError(f'Expected UNSAT for dimension {dimension}, got {result.returncode}')
        subprocess.run([str(binpath / 'certified_range'), *cases], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('limit', type=int, default=7, nargs='?')
    args = parser.parse_args()
    replay(args.limit)

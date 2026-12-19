"""Regenerate and check certificates of the directly formalized Lean CNF."""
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


def replay(manifest):
    subprocess.run(['lake', 'build', 'finite_decision'], cwd=ROOT, check=True)
    executable = ROOT / '.lake/build/bin/finite_decision'
    for record in json.loads(manifest.read_text()):
        dimension = str(record['dimension'])
        with tempfile.TemporaryDirectory() as directory:
            formula = Path(directory) / 'problem.cnf'
            proof = Path(directory) / 'proof.lrat'
            log = Path(directory) / 'solver.log'
            subprocess.run([str(executable), dimension, str(formula)], check=True)
            if digest(formula) != record['cnf_sha256']:
                raise RuntimeError(f'Formula checksum mismatch in dimension {dimension}')
            with log.open('w') as stream:
                solver = subprocess.run(['cadical', '--lrat', '--binary', str(formula), str(proof)], stdout=stream, stderr=subprocess.STDOUT)
            if solver.returncode != 20:
                raise RuntimeError(f'Expected UNSAT in dimension {dimension}, got {solver.returncode}')
            subprocess.run([str(executable), '--check', dimension, str(proof)], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--manifest', type=Path, default=ROOT / 'direct-formal-certificates.json')
    args = parser.parse_args()
    replay(args.manifest)

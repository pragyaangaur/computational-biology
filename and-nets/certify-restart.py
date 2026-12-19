"""Independently verify a successful Kissat restart-search result."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from certificate_record import build_record
from kissat_proof import convert

ROOT = Path(__file__).resolve().parent


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def certify(directory, trim, kissat):
    raw_path = directory / 'result.json'
    result = json.loads(raw_path.read_text())
    if result['status'] != 20:
        raise ValueError('Expected a completed UNSAT result')
    record = dict(result['options'])
    record.pop('anchor')
    record.update(dimension=result['dimension'], length=result['length'], distance=result['distance'],
                  faces=2, solver_seed=result['seed'], refinement=result['refinement'],
                  solver='kissat', proof_format='binary',
                  kissat_version=subprocess.check_output([kissat,'--version'],text=True).strip())
    formula = directory / 'problem.cnf'
    if digest(formula) != result['cnf_sha256']:
        raise RuntimeError('Starting CNF checksum mismatch')
    with tempfile.TemporaryDirectory() as temp:
        regenerated = Path(temp) / 'problem.cnf'
        build_record(record).write(regenerated)
        if digest(regenerated) != result['cnf_sha256']:
            raise RuntimeError('CNF regeneration mismatch')
    with formula.open() as stream:
        _, _, variables, clauses = stream.readline().split()
    lrat = directory / 'proof.lrat'
    convert(formula, directory / 'proof.drat', lrat, trim)
    subprocess.run(['lake','build','external_lrat'],cwd=ROOT,check=True)
    check = subprocess.run([str(ROOT/'.lake/build/bin/external_lrat'),str(formula),str(lrat)],
                           capture_output=True,text=True,check=True)
    record.update(variables=int(variables),clauses=int(clauses),cnf_sha256=digest(formula),
                  lrat_sha256=digest(lrat),lean_checker=check.stdout.strip())
    (directory/'raw-result.json').write_text(json.dumps(result,indent=2)+'\n')
    raw_path.write_text(json.dumps([record],indent=2)+'\n')
    print(record['lean_checker'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('directory',type=Path)
    parser.add_argument('--trim',default='drat-trim')
    parser.add_argument('--kissat',default='kissat')
    args=parser.parse_args()
    certify(args.directory,args.trim,args.kissat)

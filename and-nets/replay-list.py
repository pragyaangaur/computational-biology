"""Regenerate a manifest of anchored certificates and recheck every result."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from concurrent.futures import ProcessPoolExecutor,as_completed
from certificate_record import build_record
from kissat_proof import reproduce


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def replay(record):
    n,k,d=record['dimension'],record['length'],record['distance']
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        cnf=root/'problem.cnf';proof=root/'proof.lrat'
        formula=build_record(record)
        formula.write(cnf)
        if digest(cnf)!=record['cnf_sha256']:
            raise RuntimeError(f'CNF checksum mismatch for {n},{k},{d}')
        binary=record.get('proof_format','text')=='binary'
        if record.get('solver') == 'kissat':
            reproduce(cnf, proof, record['solver_seed'], root/'solver.log')
        else:
            with (root/'solver.log').open('w') as log:
                flags=['--lrat','--binary' if binary else '--no-binary']
                if record.get('solver_seed') is not None:flags.append(f'--seed={record["solver_seed"]}')
                status=subprocess.run(['cadical',*flags,str(cnf),str(proof)],stdout=log,stderr=subprocess.STDOUT).returncode
            if status!=20:raise RuntimeError(f'Wrong solver status for {n},{k},{d}: {status}')
        root_dir = Path(__file__).resolve().parent
        if binary:
            result=subprocess.run([str(root_dir/'.lake/build/bin/external_lrat'),str(cnf),str(proof)],
                                  capture_output=True,text=True,check=True)
        else:
            result=subprocess.run(['lean','--run',str(root_dir/'CheckLRAT.lean'),str(cnf),str(proof)],
                                  capture_output=True,text=True,check=True)
        return f'{n},{k},{d}: {result.stdout.strip()}'


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('manifest',type=Path)
    parser.add_argument('--workers',type=int,default=1)
    args=parser.parse_args()
    records=json.loads(args.manifest.read_text())
    if any(record.get("proof_format")=="binary" for record in records):
        subprocess.run(["lake","build","external_lrat"],cwd=Path(__file__).resolve().parent,check=True)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for result in as_completed(pool.submit(replay,r) for r in records):
            print(result.result(),flush=True)

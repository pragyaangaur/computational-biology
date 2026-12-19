"""Regenerate a manifest of anchored certificates and recheck every result."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from concurrent.futures import ProcessPoolExecutor,as_completed
from cnf import build


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def replay(record):
    n,k,d=record['dimension'],record['length'],record['distance']
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        cnf=root/'problem.cnf';proof=root/'proof.lrat'
        formula=build(n,True,record.get('faces',1),True,max_cycle=record.get('max_cycle'),
                      reduce=record.get('reduce',True),anchor=(k,d),anchor_sign=record.get('anchor_sign'),signature=record.get('signature',False),
                      bad_anchor=record.get('bad_anchor',False),switch_unary=record.get('switch_unary',False),
                      shortest_anchor=record.get('shortest_anchor',False),
                      positive_closure=record.get('positive_closure',False),
                      context_reduce=record.get('context_reduce',False),
                      symbolic_faces=record.get('symbolic_faces',False),
                      face_closure=record.get('face_closure',False),
                      anchored_collapsed=record.get('anchored_collapsed',False),
                      face_rank=record.get('face_rank',False),
                      multi_zero_closure=record.get('multi_zero_closure',False),
                      all_zero_faces=record.get('all_zero_faces',False),
                      descendant_closure=record.get('descendant_closure',False),
                      zero_face_order=record.get('zero_face_order',False),
                      collapsed_zero_faces=record.get('collapsed_zero_faces',False),
                      anchor_external_order=record.get('anchor_external_order',False),
                      anchor_external_degree=record.get('anchor_external_degree'),
                      anchor_faces=record.get('anchor_faces',False),
                      anchor_complement_faces=record.get('anchor_complement_faces',False),
                      triangle_min_degree=record.get('triangle_min_degree',False),
                      anchor_external_inputs=record.get('anchor_external_inputs'),
                      external_lex_leader=record.get('external_lex_leader',False))
        formula.write(cnf)
        if digest(cnf)!=record['cnf_sha256']:
            raise RuntimeError(f'CNF checksum mismatch for {n},{k},{d}')
        binary=record.get('proof_format','text')=='binary'
        with (root/'solver.log').open('w') as log:
            flags=['--lrat','--binary' if binary else '--no-binary']
            if record.get('solver_seed') is not None:flags.append(f'--seed={record["solver_seed"]}')
            status=subprocess.run(['cadical',*flags,str(cnf),str(proof)],stdout=log,stderr=subprocess.STDOUT).returncode
        if status!=20:raise RuntimeError(f'Wrong solver status for {n},{k},{d}: {status}')
        result=subprocess.run(['lean','--run',str(Path(__file__).resolve().parent/'CheckLRAT.lean'),str(cnf),str(proof)],capture_output=True,text=True,check=True)
        return f'{n},{k},{d}: {result.stdout.strip()}'


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('manifest',type=Path)
    parser.add_argument('--workers',type=int,default=1)
    args=parser.parse_args()
    records=json.loads(args.manifest.read_text())
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for result in as_completed(pool.submit(replay,r) for r in records):
            print(result.result(),flush=True)

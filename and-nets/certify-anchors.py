"""Regenerate and independently verify the LRAT proof for each anchored case."""
import argparse
import concurrent.futures
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path
from cnf import build
from duplicate import read_model
from verify import inspect, masks


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def certify(n,k,d,faces,reduced,existing,sig=False,max_cycle=None,unary=False,shortest=False,binary=False,timeout=None,positive_closure=False,context_reduce=False,symbolic_faces=False,face_closure=False,anchored_collapsed=False,face_rank=False,multi_zero_closure=False,all_zero_faces=False,descendant_closure=False,zero_face_order=False,collapsed_zero_faces=False,anchor_sign=None,anchor_external_order=False,anchor_external_degree=None,anchor_faces=False,anchor_complement_faces=False,triangle_min_degree=False,solver_seed=None,anchor_external_inputs=None,external_lex_leader=False,refinement=None,positive_root_count=None):
    with tempfile.TemporaryDirectory() as temp:
        root=Path(temp)
        cnf=root/'problem.cnf'
        proof=root/'proof.lrat'
        refinement = refinement or {}
        if existing is None:
            formula=build(n,True,faces,True,max_cycle=max_cycle,reduce=reduced,anchor=(k,d),anchor_sign=anchor_sign,signature=sig,switch_unary=unary,shortest_anchor=shortest,positive_closure=positive_closure,context_reduce=context_reduce,symbolic_faces=symbolic_faces,face_closure=face_closure,anchored_collapsed=anchored_collapsed,face_rank=face_rank,multi_zero_closure=multi_zero_closure,all_zero_faces=all_zero_faces,descendant_closure=descendant_closure,zero_face_order=zero_face_order,collapsed_zero_faces=collapsed_zero_faces,anchor_external_order=anchor_external_order,anchor_external_degree=anchor_external_degree,anchor_faces=anchor_faces,anchor_complement_faces=anchor_complement_faces,triangle_min_degree=triangle_min_degree,anchor_external_inputs=anchor_external_inputs,external_lex_leader=external_lex_leader,refinement_cycles=refinement.get('cycles'),refinement_states=refinement.get('states'),positive_root_count=positive_root_count)
            formula.write(cnf)
        else:
            cnf=existing/f'{n}-{k}-{d}.cnf'
        with (root/'solver.log').open('w') as out:
            flags=['--lrat','--binary' if binary else '--no-binary']
            if timeout:flags+=['-t',str(timeout)]
            if solver_seed is not None:flags+=[f'--seed={solver_seed}']
            result=subprocess.run(['cadical',*flags,str(cnf),str(proof)],stdout=out,stderr=subprocess.STDOUT)
        if result.returncode != 20:
            record = {'dimension': n, 'length': k, 'distance': d, 'status': result.returncode}
            if result.returncode == 10:
                rows, _ = read_model(n, root / 'solver.log')
                fixed, cycles = inspect(masks(rows))
                record.update(rows=rows, fixed_points=fixed, local_negative_cycles=sorted(cycles))
            return record
        checked=subprocess.run(['lean','--run',str(Path(__file__).resolve().parent/'CheckLRAT.lean'),str(cnf),str(proof)],capture_output=True,text=True,check=True)
        with cnf.open() as stream:
            _,_,variables,clauses=stream.readline().split()
        return {'dimension':n,'length':k,'distance':d,'faces':faces,'reduce':reduced,
                'variables':int(variables),'clauses':int(clauses),'cnf_sha256':digest(cnf), 'signature':sig, 'max_cycle':max_cycle, 'switch_unary':unary, 'shortest_anchor':shortest, 'positive_closure':positive_closure, 'context_reduce':context_reduce, 'symbolic_faces':symbolic_faces, 'face_closure':face_closure, 'anchored_collapsed':anchored_collapsed, 'face_rank':face_rank, 'multi_zero_closure':multi_zero_closure, 'all_zero_faces':all_zero_faces, 'descendant_closure':descendant_closure, 'zero_face_order':zero_face_order, 'collapsed_zero_faces':collapsed_zero_faces, 'anchor_sign':anchor_sign, 'anchor_external_order':anchor_external_order, 'anchor_external_degree':anchor_external_degree, 'anchor_faces':anchor_faces, 'anchor_complement_faces':anchor_complement_faces, 'triangle_min_degree':triangle_min_degree, 'solver_seed':solver_seed, 'anchor_external_inputs':anchor_external_inputs, 'external_lex_leader':external_lex_leader, 'refinement':refinement, 'proof_format':'binary' if binary else 'text', 'positive_root_count':positive_root_count,
                'lrat_sha256':digest(proof),'lean_checker':checked.stdout.strip()}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('--workers',type=int,default=2)
    parser.add_argument('--faces',type=int,default=1)
    parser.add_argument('--reduce',action='store_true')
    parser.add_argument('--existing',type=Path)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--signature',action='store_true')
    parser.add_argument('--max-cycle',type=int)
    parser.add_argument('--switch-unary',action='store_true')
    parser.add_argument('--shortest-anchor',action='store_true')
    parser.add_argument('--binary',action='store_true')
    parser.add_argument('--positive-closure',action='store_true')
    parser.add_argument('--context-reduce',action='store_true')
    parser.add_argument('--symbolic-faces',action='store_true')
    parser.add_argument('--face-closure',action='store_true')
    parser.add_argument('--anchored-collapsed',action='store_true')
    parser.add_argument('--face-rank',action='store_true')
    parser.add_argument('--multi-zero-closure',action='store_true')
    parser.add_argument('--all-zero-faces',action='store_true')
    parser.add_argument('--descendant-closure',action='store_true')
    parser.add_argument('--zero-face-order',action='store_true')
    parser.add_argument('--collapsed-zero-faces',action='store_true')
    parser.add_argument('--anchor-sign',type=int)
    parser.add_argument('--anchor-external-order',action='store_true')
    parser.add_argument('--anchor-external-degree',choices=['unary','multiple','two','three-plus','three','four-plus'])
    parser.add_argument('--anchor-faces',action='store_true')
    parser.add_argument('--anchor-complement-faces',action='store_true')
    parser.add_argument('--triangle-min-degree',action='store_true')
    parser.add_argument('--solver-seed',type=int)
    parser.add_argument('--anchor-external-inputs',choices=['negative-only','has-positive'])
    parser.add_argument('--external-lex-leader',action='store_true')
    parser.add_argument('--refinement-trace',type=Path)
    parser.add_argument('--positive-root-count',type=int)
    parser.add_argument('--timeout',type=int)
    parser.add_argument('--length-min',type=int,default=2)
    parser.add_argument('--length-max',type=int)
    parser.add_argument('--distance',type=int, help='Restrict to one external-anchor distance')
    args=parser.parse_args()
    refinement = json.loads(args.refinement_trace.read_text()) if args.refinement_trace else None
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as executor:
        futures=[executor.submit(certify,args.n,k,d,args.faces,args.reduce,args.existing,args.signature,args.max_cycle,args.switch_unary,args.shortest_anchor,args.binary,args.timeout,args.positive_closure,args.context_reduce,args.symbolic_faces,args.face_closure,args.anchored_collapsed,args.face_rank,args.multi_zero_closure,args.all_zero_faces,args.descendant_closure,args.zero_face_order,args.collapsed_zero_faces,args.anchor_sign,args.anchor_external_order,args.anchor_external_degree,args.anchor_faces,args.anchor_complement_faces,args.triangle_min_degree,args.solver_seed,args.anchor_external_inputs,args.external_lex_leader,refinement,args.positive_root_count) for k in range(args.length_min,min(args.n,(args.length_max or args.n-1)+1)) for d in range(1,k) if args.distance is None or d==args.distance]
        results=[]
        for future in concurrent.futures.as_completed(futures):
            result=future.result();results.append(result)
            print(json.dumps(result),flush=True)
            args.output.write_text(json.dumps(sorted(results,key=lambda r:(r['length'],r['distance'])),indent=2)+'\n')

"""Split the minimum decision into internally local negative-cycle cases."""
import argparse
import concurrent.futures
import json
import subprocess
import tempfile
import time
from pathlib import Path
from cnf import build
from duplicate import read_model
from verify import inspect, masks


def solve_case(n, k, d, deadline, timeout, root, faces, reduced, signature, max_cycle, bad_anchor, switch_unary, shortest_anchor, positive_closure, context_reduce, symbolic_faces, face_closure, solver, anchored_collapsed, face_rank, multi_zero_closure, all_zero_faces, descendant_closure, zero_face_order, collapsed_zero_faces, anchor_external_order, anchor_faces, anchor_complement_faces, triangle_min_degree):
    prefix = root / f'{n}-{k}-{d}'
    filename = prefix.with_suffix('.cnf')
    logfile = prefix.with_suffix('.log')
    started = time.monotonic()
    cnf = build(n, True, faces, True, max_cycle=max_cycle, reduce=reduced, anchor=(k,d), signature=signature, bad_anchor=bad_anchor, switch_unary=switch_unary, shortest_anchor=shortest_anchor, positive_closure=positive_closure, context_reduce=context_reduce, symbolic_faces=symbolic_faces, face_closure=face_closure, anchored_collapsed=anchored_collapsed, face_rank=face_rank, multi_zero_closure=multi_zero_closure, all_zero_faces=all_zero_faces, descendant_closure=descendant_closure, zero_face_order=zero_face_order, collapsed_zero_faces=collapsed_zero_faces, anchor_external_order=anchor_external_order, anchor_faces=anchor_faces, anchor_complement_faces=anchor_complement_faces, triangle_min_degree=triangle_min_degree)
    cnf.write(filename)
    remaining = min(timeout, max(1, int(deadline-time.monotonic())))
    with logfile.open('w') as stream:
        command = [solver, f'--time={remaining}', str(filename)] if 'kissat' in Path(solver).name else [solver, '-t', str(remaining), str(filename)]
        result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode == 10:
        rows, _ = read_model(n, logfile)
        fixed, cycles = inspect(masks(rows))
        if not fixed and not cycles:
            (root / f'witness-{n}-{k}-{d}.json').write_text(json.dumps({'dimension':n,'rows':rows},indent=2)+'\n')
        elif max_cycle is None:
            raise ValueError('Invalid SAT model for the full cycle encoding')
    return {'length':k,'distance':d,'status':result.returncode,'seconds':round(time.monotonic()-started,2),'faces':faces,'reduce':reduced,'signature':signature,'max_cycle':max_cycle,'bad_anchor':bad_anchor,'switch_unary':switch_unary,'shortest_anchor':shortest_anchor,'positive_closure':positive_closure,'context_reduce':context_reduce,'symbolic_faces':symbolic_faces,'face_closure':face_closure,'solver':Path(solver).name,'anchored_collapsed':anchored_collapsed,'face_rank':face_rank,'multi_zero_closure':multi_zero_closure,'all_zero_faces':all_zero_faces,'descendant_closure':descendant_closure,'zero_face_order':zero_face_order,'collapsed_zero_faces':collapsed_zero_faces,'anchor_external_order':anchor_external_order,'anchor_faces':anchor_faces,'anchor_complement_faces':anchor_complement_faces,'triangle_min_degree':triangle_min_degree}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('n',type=int)
    parser.add_argument('--workers',type=int,default=2)
    parser.add_argument('--timeout',type=int,default=60)
    parser.add_argument('--time-budget',type=int,default=600)
    parser.add_argument('--faces',type=int,default=1)
    parser.add_argument('--reduce',action='store_true')
    parser.add_argument('--signature',action='store_true')
    parser.add_argument('--max-cycle',type=int)
    parser.add_argument('--skip-results',type=Path)
    parser.add_argument('--bad-anchor',action='store_true')
    parser.add_argument('--switch-unary',action='store_true')
    parser.add_argument('--shortest-anchor',action='store_true')
    parser.add_argument('--length-min',type=int,default=2)
    parser.add_argument('--length-max',type=int)
    parser.add_argument('--positive-closure',action='store_true')
    parser.add_argument('--context-reduce',action='store_true')
    parser.add_argument('--symbolic-faces',action='store_true')
    parser.add_argument('--face-closure',action='store_true')
    parser.add_argument('--solver',default='cadical')
    parser.add_argument('--anchored-collapsed',action='store_true')
    parser.add_argument('--face-rank',action='store_true')
    parser.add_argument('--multi-zero-closure',action='store_true')
    parser.add_argument('--all-zero-faces',action='store_true')
    parser.add_argument('--descendant-closure',action='store_true')
    parser.add_argument('--zero-face-order',action='store_true')
    parser.add_argument('--collapsed-zero-faces',action='store_true')
    parser.add_argument('--anchor-external-order',action='store_true')
    parser.add_argument('--anchor-faces',action='store_true')
    parser.add_argument('--anchor-complement-faces',action='store_true')
    parser.add_argument('--triangle-min-degree',action='store_true')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    deadline=time.monotonic()+args.time_budget
    cases=[(k,d) for k in range(args.length_min,min(args.n,(args.length_max or args.n-1)+1)) for d in range(1,k)]
    if args.skip_results and args.skip_results.exists():
        done={(r['length'],r['distance']) for r in json.loads(args.skip_results.read_text()) if r.get('status')==20 or 'lean_checker' in r}
        cases=[c for c in cases if c not in done]
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as executor:
        futures={executor.submit(solve_case,args.n,k,d,deadline,args.timeout,args.output,args.faces,args.reduce,args.signature,args.max_cycle,args.bad_anchor,args.switch_unary,args.shortest_anchor,args.positive_closure,args.context_reduce,args.symbolic_faces,args.face_closure,args.solver,args.anchored_collapsed,args.face_rank,args.multi_zero_closure,args.all_zero_faces,args.descendant_closure,args.zero_face_order,args.collapsed_zero_faces,args.anchor_external_order,args.anchor_faces,args.anchor_complement_faces,args.triangle_min_degree):(k,d) for k,d in cases}
        results=[]
        for future in concurrent.futures.as_completed(futures):
            result=future.result();results.append(result)
            print(json.dumps(result),flush=True)
            (args.output/'results.json').write_text(json.dumps(results,indent=2)+'\n')

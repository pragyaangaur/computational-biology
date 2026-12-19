"""Restart SAT solving on progressively refined exact anchored formulas."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time

from cnf import build
from duplicate import read_model
from verify import inspect, masks


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def search(args):
    args.output.mkdir(parents=True, exist_ok=True)
    cycles = set()
    for trace in args.trace:
        cycles.update(tuple(cycle) for cycle in json.loads(trace.read_text()).get('cycles', []))
    deadline = time.monotonic() + args.seconds
    options = dict(max_cycle=args.max_cycle, reduce=True, anchor=(args.length, args.distance),
                   signature=True, switch_unary=True, shortest_anchor=True,
                   positive_closure=True, context_reduce=True, symbolic_faces=True,
                   face_closure=True, multi_zero_closure=True, descendant_closure=True,
                   zero_face_order=True)
    if args.length == 3:
        options.update(anchor_sign=7, anchor_external_order=True, anchor_faces=True,
                       anchor_complement_faces=True, triangle_min_degree=True, external_lex_leader=True)
    formula_path = args.output / 'problem.cnf'
    proof = args.output / 'proof.drat'
    result_path = args.output / 'result.json'
    best = float('inf')
    for round_number in range(10000):
        remaining = int(deadline - time.monotonic())
        if remaining <= 0:
            break
        formula = build(args.n, True, 2, True, refinement_cycles=sorted(cycles), **options)
        formula.write(formula_path)
        trace_path = args.output / 'refinement.json'
        trace_path.write_text(json.dumps({'cycles': sorted(cycles), 'states': []}, indent=2) + '\n')
        remaining = max(1, int(deadline - time.monotonic()))
        proof.unlink(missing_ok=True)
        logfile = args.output / f'round-{round_number}.log'
        with logfile.open('w') as stream:
            status = subprocess.run([args.kissat, f'--time={min(remaining,args.round_seconds)}',
                                     f'--seed={args.seed+round_number}', str(formula_path), str(proof)],
                                    stdout=stream, stderr=subprocess.STDOUT).returncode
        print(f'Round {round_number}: status={status}, cycle constraints={len(cycles)}', flush=True)
        if status == 20:
            result_path.write_text(json.dumps({'status':20,'dimension':args.n,'length':args.length,
                                               'distance':args.distance,'seed':args.seed+round_number,
                                               'cnf_sha256':digest(formula_path),'options':options,
                                               'refinement':json.loads(trace_path.read_text())}, indent=2)+'\n')
            return 20
        if status != 10:
            proof.unlink(missing_ok=True)
            continue
        rows,_ = read_model(args.n, logfile)
        fixed, local_cycles = inspect(masks(rows))
        if fixed:
            raise RuntimeError('SAT model violates fixed-point freedom')
        if len(local_cycles) < best:
            best = len(local_cycles)
            candidate = {'dimension':args.n,'rows':rows,'fixed_points':fixed,
                         'local_negative_cycles':sorted(local_cycles)}
            (args.output/'candidate.json').write_text(json.dumps(candidate,indent=2)+'\n')
            print(f'Best negative local cycles: {best}', flush=True)
        if not local_cycles:
            return 10
        if not local_cycles - cycles:
            raise RuntimeError('SAT model violates an existing refinement constraint')
        cycles.update(local_cycles)
        proof.unlink(missing_ok=True)
    return 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('n', type=int)
    parser.add_argument('length', type=int)
    parser.add_argument('distance', type=int)
    parser.add_argument('--seconds', type=int, default=5400)
    parser.add_argument('--round-seconds', type=int, default=1800)
    parser.add_argument('--seed', type=int, default=19)
    parser.add_argument('--max-cycle', type=int, default=6)
    parser.add_argument('--kissat', default='kissat')
    parser.add_argument('--trace', type=Path, action='append', default=[])
    parser.add_argument('--output', type=Path, required=True)
    raise SystemExit(search(parser.parse_args()))

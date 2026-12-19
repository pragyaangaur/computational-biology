"""Check a root-partition refinement using a Lean-generated formula."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent


def write_refinement(path, trace):
    cycles = sorted({tuple(cycle) for cycle in trace.get('cycles', [])})
    states = sorted(set(trace.get('states', [])))
    path.write_text(''.join(' '.join(map(str, cycle)) + '\n' for cycle in cycles)
                    + ''.join(f'state {state}\n' for state in states))


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def certify(args):
    args.output.mkdir(parents=True, exist_ok=True)
    trace = json.loads(args.trace.read_text())
    refinement = args.output / 'refinement.txt'
    write_refinement(refinement, trace)
    generator = ROOT / '.lake/build/bin/root_decision'
    subprocess.run(['lake', 'build', 'root_decision'], cwd=ROOT, check=True)
    parameters = list(map(str, (args.dimension, args.roots, args.max_cycle, args.fuel, args.faces)))
    flags = ['--refine', str(refinement), '--' + args.mode]
    formula = args.output / 'problem.cnf'
    proof = args.output / 'proof.lrat'
    subprocess.run([str(generator), *flags, *parameters, str(formula)], check=True)
    with (args.output / 'solver.log').open('w') as stream:
        status = subprocess.run(['cadical', '--lrat', '--binary', '-t', str(args.seconds),
                                 str(formula), str(proof)], stdout=stream,
                                stderr=subprocess.STDOUT).returncode
    if status != 20:
        print(f'Uncertified solver status {status}', flush=True)
        return status
    checker = subprocess.check_output([str(generator), '--check', *flags, *parameters, str(proof)],
                                      text=True).strip()
    if 'LRAT verified (' not in checker:
        raise RuntimeError('Missing successful Lean checker output')
    with formula.open() as stream:
        _, _, variables, clauses = stream.readline().split()
    record = {'arguments': ['refined-' + args.mode + '-root', *parameters],
              'variables': int(variables), 'clauses': int(clauses),
              'cnf_sha256': digest(formula), 'lrat_sha256': digest(proof),
              'lean_checker': checker, 'refinement': trace}
    (args.output / 'result.json').write_text(json.dumps(record, indent=2) + '\n')
    print(checker, flush=True)
    return 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('dimension', type=int)
    parser.add_argument('roots', type=int)
    parser.add_argument('max_cycle', type=int)
    parser.add_argument('fuel', type=int)
    parser.add_argument('faces', type=int)
    parser.add_argument('trace', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--mode', choices=['strong', 'ordered', 'compact', 'sink', 'source-three', 'sink-union', 'parity-closure', 'missing-sources', 'missing-parity', 'cooccurring-sources', 'nary-missing-sources', 'nary-omitted-blockers'], default='ordered')
    parser.add_argument('--seconds', type=int, default=5400)
    raise SystemExit(certify(parser.parse_args()))

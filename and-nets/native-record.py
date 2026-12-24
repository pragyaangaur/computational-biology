"""Record a checked native Lean formula after a successful LRAT replay."""
import argparse
import hashlib
import json
from pathlib import Path


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def record(root, arguments, solver, seed, configuration="default"):
    formula = root / 'problem.cnf'
    with formula.open() as stream:
        _, _, variables, clauses = stream.readline().split()
    result = {
        'arguments': arguments.split(),
        'variables': int(variables),
        'clauses': int(clauses),
        'cnf_sha256': digest(formula),
        'lrat_sha256': digest(root / 'proof.lrat'),
        'lean_checker': (root / 'result/lean.txt').read_text().strip(),
    }
    if solver != 'cadical' or seed:
        result.update(solver=solver, solver_seed=seed)
    if configuration != "default":
        if solver != "cadical":
            raise ValueError("Only CaDiCaL supports this configuration")
        result["solver_configuration"] = configuration
    if 'LRAT verified (' not in result['lean_checker']:
        raise ValueError('Missing successful Lean checker output')
    (root / 'result/result.json').write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path)
    parser.add_argument('arguments')
    parser.add_argument('--solver', choices=['cadical', 'kissat'], default='cadical')
    parser.add_argument('--seed', type=int, default=0)
    parser.add_argument('--configuration', choices=['default', 'unsat'], default='default')
    args = parser.parse_args()
    record(args.root, args.arguments, args.solver, args.seed, args.configuration)

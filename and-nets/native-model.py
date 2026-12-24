"""Decode a native formula SAT assignment and check every state and local graph."""
import argparse
import json
from pathlib import Path
from verify import inspect, masks


def decode(mapping, model):
    lines = mapping.read_text().splitlines()
    n = int(lines[0])
    identifiers = [tuple(map(int, line.split())) for line in lines[1:]]
    if len(identifiers) != n * n:
        raise ValueError('Incorrect number of signed input identifiers')
    literals = {int(literal) for line in model.read_text().splitlines()
                if line.startswith('v ') for literal in line.split()[1:]}
    true = {literal for literal in literals if literal > 0}
    for positive, negative in identifiers:
        for identifier in (positive, negative):
            if (identifier in literals) == (-identifier in literals):
                raise ValueError(f'Missing or contradictory input assignment for variable {identifier}')
    rows = []
    for i in range(n):
        rows.append({
            'positive': [j for j in range(n) if identifiers[i*n+j][0] in true],
            'negative': [j for j in range(n) if identifiers[i*n+j][1] in true],
        })
    fixed, cycles = inspect(masks(rows))
    return {'dimension': n, 'rows': rows, 'fixed_points': fixed, 'local_negative_cycles': sorted(cycles)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('mapping', type=Path)
    parser.add_argument('model', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    result = decode(args.mapping, args.model)
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(f"Fixed points: {len(result['fixed_points'])}; negative local cycles: {len(result['local_negative_cycles'])}")

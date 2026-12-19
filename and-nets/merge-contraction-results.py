"""Record compact, exploratory contraction-search summaries from remote jobs."""
import argparse
from collections import Counter
import json
from math import comb
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
RESULT_LINE = re.compile(r'Merged=(\d+),(\d+) extra_mask=(\d+) status=(\d+) rounds=(\d+) cycles=(\d+)')


def summarize(directory, width):
    name = re.fullmatch(r'contraction-(\d+)-(\d+)', directory.name)
    if not name:
        raise ValueError(f'Invalid artifact name: {directory.name}')
    a, b = map(int, name.groups())
    status = int((directory / 'status.txt').read_text())
    if status == 0:
        raise RuntimeError(f'Potential witness in {directory}; verify and formalize separately')
    if status != 1:
        raise RuntimeError(f'Unexpected search exit {status} for {directory.name}')
    counts = Counter()
    masks = set()
    max_rounds = 0
    for line in (directory / 'search.log').read_text().splitlines():
        match = RESULT_LINE.fullmatch(line)
        if not match:
            raise ValueError(f'Unexpected search output: {line}')
        x, y, mask, code, rounds, _ = map(int, match.groups())
        assert (x, y) == (a, b) and mask < 1 << 11
        assert mask.bit_count() == width and not mask & (1 << a) and mask not in masks
        masks.add(mask)
        counts[code] += 1
        max_rounds = max(max_rounds, rounds)
    assert len(masks) == comb(10, width)
    return {'merged': [a, b], 'subsets': len(masks),
            'solver_status_counts': {str(code): count for code, count in sorted(counts.items())},
            'max_refinement_rounds': max_rounds}


def merge(directory, run, width, seconds):
    manifest = ROOT / f'experiments/ruet-contraction-{width}-rows-11.json'
    if manifest.exists():
        result = json.loads(manifest.read_text())
        assert result['source_run'] == run and result['seconds_per_subset'] == seconds
    else:
        result = {'description': 'Restricted witness searches; solver statuses are exploratory and do not establish a lower bound.',
                  'source_run': run, 'seed': 'ruet-12.json', 'row_width': width,
                  'minimum_positive_closure': True, 'random_seed': 391, 'seconds_per_subset': seconds,
                  'results': []}
    existing = {tuple(item['merged']): item for item in result['results']}
    for entry in sorted(directory.glob('contraction-*')):
        if (entry / 'status.txt').exists():
            row = summarize(entry, width)
            existing[tuple(row['merged'])] = row
    result['results'] = [existing[pair] for pair in sorted(existing)]
    manifest.write_text(json.dumps(result, indent=2) + '\n')
    print(f'Recorded {len(existing)} contraction-orbit representatives')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('run')
    parser.add_argument('width', type=int, choices=[2, 3, 4])
    parser.add_argument('seconds', type=int)
    args = parser.parse_args()
    merge(args.directory, args.run, args.width, args.seconds)

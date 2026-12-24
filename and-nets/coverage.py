"""Report completed anchor cases, including certified triangle splits."""
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def checked(path, dimension):
    records = json.loads(path.read_text()) if path.exists() else []
    return [record for record in records
            if record['dimension'] == dimension and
            record.get('lean_checker', '').startswith('LRAT certificate verified (')]


def covered_cases(dimension=10):
    split = checked(ROOT / f'certificates-{dimension}-triangle-subcases.json', dimension)
    complete = whole_case_coverage(dimension)
    for d in (1, 2):
        cases = [record for record in split if (record['length'], record['distance']) == (3, d)]
        assert all(record.get('anchor_sign') == 7 and record.get('positive_closure') for record in cases)
        unary = any(record.get('anchor_external_degree') == 'unary' and
                    record.get('anchor_external_inputs') is None for record in cases)
        nonunary = [record for record in cases
                    if record.get('anchor_external_degree') in ('multiple', 'two', 'three-plus', 'three', 'four-plus')]
        # Each partition must use a common canonical choice of anchor.
        partitions = {}
        for record in nonunary:
            selection = tuple(record.get(key, False) for key in (
                'anchor_external_order', 'triangle_min_degree', 'external_lex_leader'))
            partitions.setdefault(selection, set()).add((record['anchor_external_degree'],
                                                          record.get('anchor_external_inputs')))
        def covers_nonunary(parts):
            def covers_kind(kind):
                def covered(degree):
                    return (degree, kind) in parts or (degree, None) in parts
                return covered('multiple') or (covered('two') and
                    (covered('three-plus') or (covered('three') and covered('four-plus'))))
            return covers_kind('negative-only') and covers_kind('has-positive')
        if unary and any(covers_nonunary(parts) for parts in partitions.values()):
            complete.add((3, d))
    signRecords = checked(ROOT / f'certificates-{dimension}-sign-subcases.json', dimension)
    for k in range(4, dimension):
        masks = {mask for mask in range(1 << k) if mask.bit_count() >= 3 and mask.bit_count() % 2}
        for d in range(1, k):
            seen = {r['anchor_sign'] for r in signRecords if (r['length'], r['distance']) == (k,d)}
            assert seen <= masks
            if seen == masks:
                complete.add((k,d))
    rootRecords = checked(ROOT / f'certificates-{dimension}-root-subcases.json', dimension)
    requiredRoots = set(range(2, dimension))
    for k in range(2, dimension):
        for d in range(1, k):
            seen = {r['positive_root_count'] for r in rootRecords if (r['length'], r['distance']) == (k,d)}
            assert seen <= requiredRoots
            if seen == requiredRoots:
                complete.add((k,d))
    return complete


def whole_case_coverage(dimension):
    complete = set()
    for record in checked(ROOT / f'certificates-{dimension}-partial.json', dimension):
        assert record.get('anchor_external_degree') is None
        assert record.get('anchor_external_inputs') is None
        assert record.get('positive_root_count') is None
        assert record.get('anchor_sign') is None or (record['length'] == 3 and record['anchor_sign'] == 7 and record.get('positive_closure'))
        complete.add((record['length'], record['distance']))
    return complete


def report(dimension, complete):
    all_cases = {(k, d) for k in range(2, dimension) for d in range(1, k)}
    assert complete <= all_cases
    return {'dimension': dimension, 'checked_whole_cases': len(complete),
            'total_cases': len(all_cases), 'remaining': sorted(all_cases - complete),
            'excluded_as_minimum': complete == all_cases}


if __name__ == '__main__':
    print(json.dumps(report(10, covered_cases())))
    print(json.dumps(report(11, covered_cases(11))))

"""Report completed dimension-ten anchor cases, including exhaustive triangle splits."""
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def checked(path):
    records = json.loads(path.read_text())
    return [record for record in records
            if record['dimension'] == 10 and
            record.get('lean_checker', '').startswith('LRAT certificate verified (')]


def covered_cases():
    whole = checked(ROOT / 'certificates-10-partial.json')
    split = checked(ROOT / 'certificates-10-triangle-subcases.json')
    complete = set()
    for record in whole:
        k, d = record['length'], record['distance']
        assert record.get('anchor_external_degree') is None
        assert record.get('anchor_external_inputs') is None
        assert record.get('anchor_sign') is None or (k == 3 and record['anchor_sign'] == 7)
        complete.add((k, d))
    for d in (1, 2):
        cases = [record for record in split if (record['length'], record['distance']) == (3, d)]
        assert all(record.get('anchor_sign') == 7 and record.get('positive_closure') for record in cases)
        unary = any(record.get('anchor_external_degree') == 'unary' and
                    record.get('anchor_external_inputs') is None for record in cases)
        multiple = [record for record in cases if record.get('anchor_external_degree') == 'multiple']
        kinds = {record.get('anchor_external_inputs') for record in multiple}
        if unary and (None in kinds or {'negative-only', 'has-positive'} <= kinds):
            complete.add((3, d))
    return complete


if __name__ == '__main__':
    all_cases = {(k, d) for k in range(2, 10) for d in range(1, k)}
    complete = covered_cases()
    assert complete <= all_cases
    print(json.dumps({'checked_whole_cases': len(complete),
                      'total_cases': len(all_cases),
                      'remaining': sorted(all_cases - complete),
                      'dimension_10_excluded': complete == all_cases}))

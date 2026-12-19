"""Convert sparse textual LRAT IDs to the dense binary sequence used by Lean."""
import argparse
from pathlib import Path


def encode(value):
    magnitude = 2 * abs(value) + int(value < 0)
    result = bytearray()
    while magnitude >= 128:
        result.append((magnitude & 127) | 128)
        magnitude >>= 7
    result.append(magnitude)
    return result


def renumber(clause_count, source, target):
    mapping = {}
    next_id = clause_count + 1

    def translate(identifier):
        if identifier == 0:
            return 0
        sign = -1 if identifier < 0 else 1
        old = abs(identifier)
        if old <= clause_count:
            return identifier
        return sign * mapping[old]

    with source.open() as original, target.open('wb') as output:
        for line in original:
            tokens = line.split()
            if not tokens or tokens[0] == 'c':
                continue
            identifier = int(tokens[0])
            if tokens[1] == 'd':
                output.write(b'd')
                for reference in tokens[2:]:
                    output.write(encode(translate(int(reference))))
            else:
                if identifier in mapping or identifier <= clause_count:
                    raise ValueError(f'Reused proof identifier {identifier}')
                mapping[identifier] = next_id
                output.write(b'a')
                output.write(encode(next_id))
                next_id += 1
                seen_separator = False
                for token in tokens[1:]:
                    value = int(token)
                    output.write(encode(translate(value) if seen_separator else value))
                    if value == 0:
                        seen_separator = True


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('cnf', type=Path)
    parser.add_argument('source', type=Path)
    parser.add_argument('target', type=Path)
    args = parser.parse_args()
    with args.cnf.open() as stream:
        clauses = next(int(line.split()[3]) for line in stream if line.startswith('p cnf '))
    renumber(clauses, args.source, args.target)

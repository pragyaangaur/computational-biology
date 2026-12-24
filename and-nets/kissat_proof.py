"""Convert a Kissat DRAT proof to dense LRAT for the independent Lean checker."""
from pathlib import Path
import subprocess
from renumber_lrat import renumber


def convert(cnf, drat, lrat, trim='drat-trim'):
    text = lrat.with_suffix('.text.lrat')
    log = lrat.with_suffix('.trim.log')
    with log.open('w') as stream:
        subprocess.run([trim, str(cnf), str(drat), '-L', str(text)],
                       stdout=stream, stderr=subprocess.STDOUT, check=True)
    if 's VERIFIED' not in log.read_text():
        raise RuntimeError('DRAT conversion did not verify')
    with cnf.open() as stream:
        clauses = next(int(line.split()[3]) for line in stream if line.startswith('p cnf '))
    renumber(clauses, text, lrat)


def reproduce(cnf, lrat, seed, log, kissat='kissat', trim='drat-trim'):
    drat = lrat.with_suffix('.drat')
    with log.open('w') as stream:
        result = subprocess.run([kissat, f'--seed={seed}', str(cnf), str(drat)],
                                stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode != 20:
        raise RuntimeError(f'Kissat returned {result.returncode}')
    convert(cnf, drat, lrat, trim)

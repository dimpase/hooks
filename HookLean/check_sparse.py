"""Compare the compiled Lean carries with separate symmetric-group character sums."""

import argparse
import json
from itertools import combinations_with_replacement
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "Hook_constituents" / "checks"))
from matrices_and_arrays import partitions, scalar_product  # noqa: E402


def rows(shape):
    return ",".join(map(str, shape))


def axis(shape):
    diagonal = range(sum(i < x for i, x in enumerate(shape)))
    arms = (shape[i] - i - 1 for i in diagonal)
    legs = (sum(i < x for x in shape) - i - 1 for i in diagonal)
    return rows(arms) + "/" + rows(legs)


def calculate(*args):
    return json.loads(subprocess.check_output([ROOT / ".lake/build/bin/carry", *args]))


def check(expected, *args):
    actual = calculate(*args)
    if actual != expected:
        raise AssertionError((args, expected, actual))


def run(through):
    subprocess.run(["lake", "--no-cache", "build", "carry"], cwd=ROOT, check=True)
    triples = hooks = 0
    for n in range(1, through + 1):
        shapes = list(partitions(n))
        for a, b, c in combinations_with_replacement(shapes, 3):
            check(scalar_product(a, b, c), rows(a), axis(b), rows(c))
            if n <= 5:
                check(scalar_product(a, b, c), "--tree", axis(a), rows(b), axis(c))
            triples += 1
        for a, b in combinations_with_replacement(shapes, 2):
            expected = [scalar_product(a, b, (n-j,) + (1,)*j) for j in range(n)]
            check(expected, axis(a), rows(b))
            hooks += n
        print(f"Through n={n}   triples={triples}   hook values={hooks}", flush=True)
    for bad in ("", "0", "1,2", "-1", "0/1,0", "2,2/1,0", "1,0/1,1", "3"):
        res = subprocess.run([ROOT / ".lake/build/bin/carry", "1", bad], capture_output=True)
        if res.returncode != 2 or res.stdout:
            raise AssertionError(f"invalid input accepted: {bad!r}")
    for shapes in [
        ((6, 3), (5, 4), (5, 1, 1, 1, 1)),
        ((7, 5), (7, 4, 1), (8, 4)),
        ((13, 4), (11, 6), (12, 5)),
        ((20, 3), (17, 6), (16, 7)),
    ]:
        check(scalar_product(*shapes), "--tree", *map(rows, shapes))
    s = 2**128 + 3
    x = f"{2*s-1},{s-2}/1,0"
    check(2**127 + 2, "--tree", x, x, x)
    print("Balanced products passed, including the 129-bit two-row test.", flush=True)
    s = 2**1000 + 3
    x = f"{2*s-1},{s-2}/1,0"
    check(2**999 + 2, x, x, x)
    print("Invalid-input checks and the 1001-bit two-row test passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=7)
    run(parser.parse_args().through)

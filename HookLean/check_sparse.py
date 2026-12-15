"""Compare the compiled Lean carries with separate symmetric-group character sums."""

import argparse
from concurrent.futures import ThreadPoolExecutor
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


def check(expected, *args):
    actual = subprocess.check_output([ROOT / ".lake/build/bin/carry", *args], text=True)
    if actual != f"{expected}\n":
        raise AssertionError((args, expected, actual))


def cases(n, tree_through):
    shapes = list(partitions(n))
    for a, b, c in combinations_with_replacement(shapes, 3):
        expected = scalar_product(a, b, c)
        yield "direct", expected, (rows(a), axis(b), rows(c))
        if n <= tree_through:
            yield "tree", expected, ("--tree", axis(a), rows(b), axis(c))
    for a, b in combinations_with_replacement(shapes, 2):
        expected = [scalar_product(a, b, (n-j,) + (1,)*j) for j in range(n)]
        yield "hooks", expected, (axis(a), rows(b))


def compare(case):
    mode, expected, args = case
    check(expected, *args)
    return mode


def run(through, tree_through=5, jobs=1):
    subprocess.run(["lake", "--no-cache", "build", "carry"], cwd=ROOT, check=True)
    counts = dict(direct=0, tree=0, hooks=0)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for n in range(1, through + 1):
            for mode in pool.map(compare, cases(n, tree_through)):
                counts[mode] += n if mode == "hooks" else 1
            print(f"Through n={n}   {counts}", flush=True)
    malformed = ("", "0", "1,2", "-1", "0/1,0", "2,2/1,0", "1,0/1,1", "3", "1/", "0/0/0")
    invalid = [("1", s) for s in malformed]
    invalid += [(), ("1",), ("--tree", "1", "1"), ("1", "1", "2"), ("--tree", "1", "1", "2")]
    for bad in invalid:
        res = subprocess.run([ROOT / ".lake/build/bin/carry", *bad], capture_output=True)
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
    parser.add_argument("--tree-through", type=int, default=5,
                        help="also test --tree up to this size, limited by --through")
    parser.add_argument("--jobs", type=int, default=1, help="number of concurrent Lean processes")
    args = parser.parse_args()
    run(args.through, args.tree_through, args.jobs)

"""Cross-check the binary algorithm using Murnaghan--Nakayama and character inner products.

The character routines are from the Coleman--Pasechnik manuscript checks.
Run with python3 check_carries.py. Optional argument --through controls
the largest size used for both exhaustive comparisons.
"""
from argparse import ArgumentParser
from itertools import combinations_with_replacement
from carry_kronecker import frobenius, kronecker, hooks
from matrices_and_arrays import partitions, scalar_product


def run(through):
    triples = hook_values = 0
    for n in range(1, through+1):
        shapes = list(partitions(n))
        coords = {s: frobenius(s) for s in shapes}
        for x, y, z in combinations_with_replacement(shapes, 3):
            value = kronecker(coords[x], coords[y], coords[z])
            assert value == scalar_product(x, y, z), (x, y, z, value)
            triples += 1
        for x, y in combinations_with_replacement(shapes, 2):
            values = hooks(coords[x], coords[y])
            assert len(values) == n
            for a, value in enumerate(values):
                h = (n-a,)+(1,)*a
                assert value == scalar_product(x, y, h), (x, y, a, value)
                hook_values += 1
        print(f"Through n={n}   triples={triples}   hook values={hook_values}")

    # A large binary input with a large answer. See the proof in README.md.
    r = 2**1000 + 3
    lam = ((2*r-1, r-2), (1, 0))
    answer = kronecker(lam, lam, lam)
    assert answer == r//2 + 1 == 2**999 + 2
    print("Large two-row test passed for r = 2^1000 + 3, with g = 2^999 + 2.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    parser = ArgumentParser()
    parser.add_argument("--through", type=int, default=7)
    run(parser.parse_args().through)

"""Check balanced products of digit-transition matrices using Python integers.

This example uses the same one-digit routine as carry_kronecker.py.
Instead of propagating a vector of counts, it constructs sparse transition
matrices and multiplies them in a balanced tree. For small partitions,
an independent character calculation checks the result.
"""

from itertools import combinations_with_replacement, product

from carry_kronecker import _plans, _System, _validate, frobenius, kronecker
from matrices_and_arrays import partitions, scalar_product


def compose(first, second):
    """Apply first, then second. Columns are indexed by incoming carry."""
    result = {}
    for start, column in first.items():
        out = {}
        for middle, weight in column.items():
            for end, factor in second.get(middle, {}).items():
                out[end] = out.get(end, 0) + weight * factor
        out = {end: value for end, value in out.items() if value}
        if out:
            result[start] = out
    return result


def balanced(matrices, lo, hi):
    """Return M[hi-1] ... M[lo], with M[0] acting on the lowest digit."""
    if hi - lo == 1:
        return matrices[lo]
    mid = (lo + hi) // 2
    return compose(balanced(matrices, lo, mid), balanced(matrices, mid, hi))


def entry(system, rhs, digits):
    # Start at carry zero. Every omitted column is unreachable from zero
    # by a path of nonzero entries, so cannot affect the desired entry.
    incoming = {0}
    matrices = []
    for j in range(digits):
        targets = tuple(value >> j for value in rhs)
        matrix = {}
        outgoing = set()
        for carry in incoming:
            for _, column in system.advance({carry: 1}, targets, j == 0, False):
                matrix[carry] = column
                outgoing.update(column)
        if not outgoing:
            return 0
        matrices.append(matrix)
        incoming = outgoing
    return balanced(matrices, 0, digits).get(0, {}).get(0, 0)


def tree_kronecker(lam, mu, nu):
    """Evaluate one coefficient with the same Frobenius input as kronecker."""
    shapes = tuple(map(_validate, (lam, mu, nu)))
    sizes = {sum(p) + sum(q) + len(p) for p, q in shapes}
    if len(sizes) != 1:
        raise ValueError("all partitions must have the same size")
    digits = sizes.pop().bit_length()
    system = _System(tuple(len(p) for p, q in shapes))
    answer = 0
    for (s, x), (t, y), (u, z) in product(*map(_plans, shapes)):
        answer += s * t * u * entry(system, x + y + z, digits)
    return answer


def check(parts):
    shapes = tuple(map(frobenius, parts))
    answer = tree_kronecker(*shapes)
    assert answer == kronecker(*shapes) == scalar_product(*parts), parts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    count = 0
    for n in range(1, 6):
        for parts in combinations_with_replacement(partitions(n), 3):
            check(parts)
            count += 1
    print(f"Balanced products verified for {count} unordered triples through n=5.")
    examples = [
        ((6, 3), (5, 4), (5, 1, 1, 1, 1)),
        ((7, 5), (7, 4, 1), (8, 4)),
        ((13, 4), (11, 6), (12, 5)),
        ((20, 3), (17, 6), (16, 7)),
    ]
    for parts in examples:
        check(parts)
    print(f"Balanced products verified for {len(examples)} further character examples.")
    # For three r-subsets of a 3r-set, differencing away singleton
    # membership patterns leaves the three pair-only region sizes equal
    # to j, and the triple intersection has size r - 2j. Thus the answer
    # is the number of integers j between 0 and floor(r/2).
    r = 2**128 + 3
    shape = ((2*r-1, r-2), (1, 0))
    assert tree_kronecker(shape, shape, shape) == kronecker(shape, shape, shape) == r//2 + 1
    print("Balanced products verified for the two-row family at r = 2^128 + 3.")

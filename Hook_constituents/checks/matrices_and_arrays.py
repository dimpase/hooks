"""Small exact checks of the matrix and array formulas. Python standard library only."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, prod


def partitions(n, maximum=None):
    if n == 0:
        yield ()
        return
    for k in range(min(n, maximum or n), 0, -1):
        for tail in partitions(n-k, k):
            yield (k,)+tail


def sign(s):
    return (-1)**sum(y < x for i, x in enumerate(s) for y in s[i+1:])


@cache
def lists(shape):
    """Discard empty blocks but keep each nonempty block's character bit."""
    d = sum(a > i for i, a in enumerate(shape))
    p = [shape[i]-i-1 for i in range(d)]
    q = [sum(a > i for a in shape)-i-1 for i in range(d)]
    terms = Counter()
    for sigma in permutations(range(d)):
        for ks in product(*(range(q[h]+1) for h in sigma)):
            blocks = []
            for i, h in enumerate(sigma):
                blocks.append((p[i]+q[h]+1-ks[i], 0))
                if ks[i]:
                    blocks.append((ks[i], 1))
            terms[tuple(sorted(blocks))] += sign(sigma)*(-1)**(sum(q)-sum(ks))
    return [(R, s) for R, s in terms.items() if s]


@cache
def tables(R, S):
    """Yield the nonempty cells of a two-way intersection matrix, with signs."""
    if not R:
        return [()] if not S else []
    size, parity = R[0]
    out = []
    for row in product(*(range(min(size, m)+1) for m, _ in S)):
        if sum(row) != size:
            continue
        remaining = tuple((m-x, k) for (m, k), x in zip(S, row) if m > x)
        cells = tuple((x, k ^ parity) for (_, k), x in zip(S, row) if x)
        for tail in tables(R[1:], remaining):
            out.append(cells + tail)
    return out


def hooks(lam, mu):
    coeffs = [0]*sum(lam)
    for (R, er), (S, es) in product(lists(lam), lists(mu)):
        for M in tables(R, S):
            w = sum(m-1 for m, odd in M if odd)
            for k in range(len(M)):
                coeffs[w+k] += er*es*comb(len(M)-1, k)
    return coeffs


@cache
def third_axis(M, T):
    return sum(all(not bit or x <= 1 for x, bit in array)
               for array in tables(M, T))


def triple(lam, mu, nu):
    # Split the cells of a two-way matrix along a third axis.
    total = 0
    for (R, er), (S, es), (T, et) in product(lists(lam), lists(mu), lists(nu)):
        total += er*es*et*sum(third_axis(tuple(sorted(M)), T) for M in tables(R, S))
    return total


@cache
def character(shape, cycles):
    """Murnaghan--Nakayama by beta numbers. No Giambelli expansion."""
    if not cycles:
        return int(not shape)
    nrows = len(shape)
    beads = [x+nrows-i-1 for i, x in enumerate(shape)]
    result = 0
    for i, bead in enumerate(beads):
        stop = bead-cycles[0]
        if stop < 0 or stop in beads:
            continue
        height = sum(stop < x < bead for x in beads)
        reduced = sorted(beads[:i]+[stop]+beads[i+1:], reverse=True)
        parts = tuple(x-nrows+j+1 for j, x in enumerate(reduced) if x > nrows-j-1)
        result += (-1)**height * character(parts, cycles[1:])
    return result


def scalar_product(lam, mu, nu):
    total = Fraction(0)
    for rho in partitions(sum(lam)):
        z = prod(k**m*factorial(m) for k, m in Counter(rho).items())
        total += Fraction(prod(character(x, rho) for x in (lam, mu, nu)), z)
    assert total.denominator == 1
    return total.numerator


if __name__ == "__main__":
    for n in range(1, 10):
        parts = list(partitions(n))
        nh = nt = 0
        for lam, mu in combinations_with_replacement(parts, 2):
            for a, g in enumerate(hooks(lam, mu)):
                h = (n-a,)+(1,)*a
                assert g == scalar_product(lam, mu, h), (lam, mu, h, g)
                nh += 1
        if n <= 6:
            for abc in combinations_with_replacement(parts, 3):
                assert triple(*abc) == scalar_product(*abc), abc
                nt += 1
        print(f"n={n}  hook values checked={nh}  triples checked={nt}")
        tables.cache_clear()
        third_axis.cache_clear()

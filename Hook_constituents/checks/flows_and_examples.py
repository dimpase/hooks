"""Reproduce Sections 9 and 10 using exact polynomial arithmetic and LR data."""
from functools import cache
from itertools import product
from sympy import Matrix, cancel, expand, symbols
from lrcalc import skew


def flow_check():
    t = symbols("t")
    A, B, C = t**2 + 2*t**4 - t**6, 2*t**2, 1+t**4
    D, E, F = 2*t**3+t**5-t**7, t**3+2*t**5-t**9, t+t**3
    expected = [Matrix([[A, B, A], [B, C, B], [A, B, A]]),
                Matrix([[D, D, E], [F, F, D], [F, F, D]])]
    c = Matrix([t, 1+t**2, t])
    series = []
    for h in (0, 1):
        P = Matrix.zeros(3)
        for u, v in product((-1, 0, 1), repeat=2):
            points = [u-h, u+v, v, 0]
            left, right = min(points), max(points)

            def k(q):
                return sum(abs(q-x) for x in points)

            inner = sum(t**k(q) for q in range(left, right+1))
            P[u+1, v+1] = expand((1-t**4)*inner + t**4*(t**k(left)+t**k(right)))
        assert P == expected[h]
        series.append(cancel((1+t)**3*(c.T*P*c)[0]/((1-t**2)**4*(1-t**4))))
    even, odd = series
    assert cancel(odd - t*(1+t)*(1-t+3*t**2-t**3+t**4-t**5)/(1-t)**5) == 0

    # Euler differentiation sends t^j to j*t^j. Use it to prove
    # generating-function identities for every j, rather than a truncation.
    powers = [1/(1-t)]
    for _ in range(4):
        powers.append(cancel(t*powers[-1].diff(t)))
    p0, p1, p2, p3, p4 = powers
    periodic = (1-t)/(1+t**2)
    Qseries = (p4 + 2*p3 - 4*p2 + 19*p1 + 3*p0 + 3*periodic)/6
    gap = (6*p2 - 22*p1 + 31*p0 + periodic)/2 - 15 - 5*t - t**2
    assert cancel(even-Qseries) == cancel(even-odd-gap) == 0
    print("Verified all 18 entries, both rational functions and the coefficient identities.")


@cache
def conjugate(p):
    if not p:
        return ()
    return tuple(sum(row >= col for row in p) for col in range(1, p[0]+1))


def subdiagrams(lam, remove, i=0, previous=None):
    """Yield each subpartition with exactly 'remove' deleted boxes once."""
    if i == len(lam):
        if remove == 0:
            yield ()
        return
    limit = lam[i] if previous is None else min(previous, lam[i])
    for a in range(max(0, lam[i]-remove), limit+1):
        for tail in subdiagrams(lam, remove-lam[i]+a, i+1, a):
            yield (a,)+tail if a else ()


def Q(j):
    return (j**4+2*j**3-4*j**2+19*j+3+3*(-1)**(j*(j+1)//2))//6


def check_ladder(m):
    """Use the restriction identity, independently of the flow calculation."""
    lam = (2*m+2, m+2) + (2,)*m + (1,)*m
    g = 0
    for j in range(2*m+2):
        total = number = 0
        for alpha in subdiagrams(lam, j):
            number += 1
            skew_coeffs = skew(lam, alpha)
            total += sum(value*skew_coeffs.get(conjugate(beta), 0)
                         for beta, value in skew_coeffs.items())
        g = total-g
        assert g == Q(j)-(6*m+3 if j == 2*m+1 else 0)
        if j >= 2*m:
            print(f"m={m:2}  j={j:2}  subdiagrams={number:4}  "
                  f"LR sum={total:5}  g={g:5}  Q(j)-g={Q(j)-g:2}")


if __name__ == "__main__":
    flow_check()
    for size_parameter in range(11):
        check_ladder(size_parameter)

"""Check the dynamic program for the entire hook polynomial against characters."""
from itertools import combinations_with_replacement, permutations, product

from matrices_and_arrays import partitions, scalar_product, sign


def frobenius(shape):
    d = sum(x > i for i, x in enumerate(shape))
    p = [shape[i]-i-1 for i in range(d)]
    q = [sum(x > i for x in shape)-i-1 for i in range(d)]
    return p, q


def plans(p, q):
    """For each permutation give its sign factor, pair totals and even caps."""
    for sigma in permutations(range(len(p))):
        pairs = [(p[i]+q[h]+1, q[h]) for i, h in enumerate(sigma)]
        yield sign(sigma)*(-1)**sum(q), pairs


def multiply_cell(U, j, opposite, limit, columns):
    """Multiply by (1+t*x)/(1-x) or (1-x)/(1+t*x), where x = x_j.

    Bucket s contains the coefficients of x^c t^a with sum(c) = s.
    For each s the shifted terms from both U and V go to bucket s+1,
    so the new coefficients in V[s] are complete before we read them.
    """
    V = [bucket.copy() for bucket in U]
    pair_total, even_cap = columns[j//2]
    factor = -1 if opposite else 1
    for s in range(limit):
        # Equal parities: V = U + txU + xV. Opposite: V = U - xU - txV.
        for source, dt in ((U[s], 1-opposite), (V[s], opposite)):
            for (c, a), value in source.items():
                if not value or c[j]+c[j ^ 1] >= pair_total:
                    continue
                if j % 2 and c[j] >= even_cap:
                    continue
                new = c[:j]+(c[j]+1,)+c[j+1:]
                key = (new, a+dt)
                V[s+1][key] = V[s+1].get(key, 0) + factor*value
    return V


def hook_polynomial(lam, mu):
    n = sum(lam)
    assert n == sum(mu) and n > 0
    left, right = frobenius(lam), frobenius(mu)
    if len(left[0]) < len(right[0]):
        left, right = right, left
    F = [0]*(n+1)
    for (er, rows), (es, columns) in product(plans(*left), plans(*right)):
        width = 2*len(columns)
        U = [{} for _ in range(n+1)]
        U[0][((0,)*width, 0)] = er*es
        done = 0
        for size, cap in rows:
            # Zero-based indices. Process the even-numbered row first.
            for parity, limit in ((1, done+cap), (0, done+size)):
                for j in range(width):
                    U = multiply_cell(U, j, parity ^ (j % 2), limit, columns)
            done += size
            # Retain exactly the prescribed total after this row pair.
            U[:done] = [{} for _ in range(done)]
        # The column pair upper bounds sum to n, hence all are attained.
        for (c, a), value in U[n].items():
            F[a] += value
    # Divide F by 1+t.
    for a in range(1, n+1):
        F[a] -= F[a-1]
    assert F[n] == 0
    return F[:n]


if __name__ == "__main__":
    pairs = values = 0
    for n in range(1, 10):
        for lam, mu in combinations_with_replacement(partitions(n), 2):
            pairs += 1
            for a, g in enumerate(hook_polynomial(lam, mu)):
                hook = (n-a,)+(1,)*a
                assert g == scalar_product(lam, mu, hook), (lam, mu, hook, g)
                values += 1
    print(f"Hook DP verified {values} multiplicities for {pairs} pairs through n=9.")

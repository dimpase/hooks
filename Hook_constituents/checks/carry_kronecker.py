"""Kronecker coefficients by binary carries in the signed array formula.

A partition is a pair (p, q) of tuples of Frobenius arm and leg lengths,
excluding the diagonal boxes. For example, ((2, 0), (2, 0)) represents
(3, 2, 1). Only the standard library is needed.

    >>> lam = frobenius((2, 1))
    >>> kronecker(lam, lam, lam)
    1
    >>> hooks(lam, lam)
    [1, 1, 1]

The code uses sparse dictionaries. Its state space can still be large
even when the ranks are fairly small.
"""

from itertools import permutations, product
from operator import index


def frobenius(parts):
    """Convert a nonempty nonincreasing list of positive parts to (p, q)."""
    rows = tuple(map(index, parts))
    if not rows or rows[-1] <= 0 or any(x < y for x, y in zip(rows, rows[1:])):
        raise ValueError("expected a nonempty partition in decreasing order")
    p, q = [], []
    height = len(rows)
    for i, width in enumerate(rows, 1):
        if width < i:
            break
        while rows[height-1] < i:
            height -= 1
        p.append(width-i)
        q.append(height-i)
    return tuple(p), tuple(q)


def _validate(pair):
    p, q = (tuple(map(index, row)) for row in pair)
    if not p or len(p) != len(q):
        raise ValueError("the two Frobenius rows must have the same positive length")
    for row in (p, q):
        if row[-1] < 0 or any(x <= y for x, y in zip(row, row[1:])):
            raise ValueError("Frobenius lengths must be strictly decreasing and nonnegative")
    return p, q


def _plans(pair):
    """Yield a determinant sign with its paired totals and even-plane caps."""
    p, q = pair
    for perm in permutations(range(len(p))):
        inversions = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        rhs = []
        for i, j in enumerate(perm):
            rhs.extend((p[i] + q[j] + 1, q[j]))
        yield (-1)**((inversions + sum(q)) % 2), tuple(rhs)


class _System:
    """One equation pair per diagonal box, with slacks for even-plane caps.

    A state vector is packed into an integer. The low bit in each field
    records parity. Each field has a spare high bit for simultaneous
    coordinatewise comparisons, so arithmetic never crosses field boundaries.
    """

    def __init__(self, ranks):
        d, e, f = ranks
        # Each equation contains at most delta variables. Incoming carries
        # are below delta, and partial sums before halving are below 2*delta.
        delta = 8*max(d*e, d*f, e*f)
        self.limit = 2*delta - 1
        width = self.limit.bit_length() + 1
        self.units = tuple(1 << (width*i) for i in range(2*sum(ranks)))
        self.parities = sum(self.units)
        self.guard = self.parities << (width-1)

        # An odd plane contributes only to its pair's total. An even plane
        # contributes both to that total and to the equation for its cap.
        axes = []
        pos = 0
        for rank in ranks:
            axis = []
            for _ in range(rank):
                total, cap = self.units[pos:pos+2]
                axis.extend(((total, 0), (total+cap, 1)))
                pos += 2
            axes.append(axis)
        self.columns = []
        for (x, i), (y, j), (z, h) in product(*axes):
            self.columns.append((x+y+z, (i+j+h) % 2))
        # Each slack occurs in one cap equation and always has positive sign.
        self.columns.extend((cap, 0) for cap in self.units[1::2])

    def advance(self, table, targets, first, all_hooks):
        """Read one digit, yielding (next digit of a, table of new carries).

        Targets have already been shifted by the number of digits read.
        In all-hooks mode the last target is an upper bound on the
        remaining part of a, and its low bit is free.
        """
        cap = sum(u*min(b, self.limit) for u, b in zip(self.units, targets))
        ceiling = self.guard + cap
        zero = sum(u for u, b in zip(self.units, targets) if b == 0)
        for column, negative in self.columns:
            if (negative and not first) or column & zero:
                continue
            # Digit 0 preserves the state. Digit 1 adds one column, with
            # weight -1 for a binary sign cell and +1 otherwise.
            updated = table.copy()
            for state, count in table.items():
                new = state + column
                if (ceiling - new) & self.guard != self.guard:
                    continue
                count = updated.get(new, 0) + (-count if negative else count)
                if count:
                    updated[new] = count
                else:
                    del updated[new]
            table = updated

        free = self.units[-1] if all_hooks else 0
        fixed = self.parities ^ free
        # Saturating a target above self.limit must not alter its parity.
        parity = sum(u for u, b in zip(self.units, targets) if b & 1) & fixed
        children = ({}, {})
        for state, count in table.items():
            if state & fixed != parity:
                continue
            digit = int(bool(state & free))
            carry = (state - (state & self.parities)) >> 1
            # The leg of the third hook contributes (-1)^a.
            children[digit][carry] = -count if first and digit else count
        for digit, child in enumerate(children):
            if child:
                yield digit, child


def _compute(shapes, all_hooks):
    sizes = {sum(p)+sum(q)+len(p) for p, q in shapes}
    if len(sizes) != 1:
        raise ValueError("all partitions must have the same size")
    n = sizes.pop()
    ranks = tuple(len(p) for p, q in shapes)
    axes = [_plans(shape) for shape in shapes]
    if all_hooks:
        # For (n-a,1^a) the paired total is n, and the even cap is a.
        ranks += (1,)
        axes.append(((1, (n, n-1)),))
    system = _System(ranks)
    result = [0]*(n if all_hooks else 1)
    for (s, r), (t, c), (u, h) in product(*axes):
        rhs = r+c+h
        tables = {0: {0: s*t*u}}
        for bit in range(n.bit_length()):
            targets = tuple(x >> bit for x in rhs)
            next_tables = {}
            for prefix, table in tables.items():
                if all_hooks:
                    # All legs sharing the low bits in prefix use this table.
                    targets = targets[:-1] + ((n-1-prefix) >> bit,)
                for digit, child in system.advance(table, targets, bit == 0, all_hooks):
                    next_tables[prefix+(digit << bit)] = child
            tables = next_tables
            if not tables:
                break
        for prefix, table in tables.items():
            # No higher bits remain in either the variables or the targets.
            result[prefix] += table.get(0, 0)
    return result


def kronecker(lam, mu, nu):
    """Compute one Kronecker coefficient from three Frobenius pairs."""
    return _compute(tuple(map(_validate, (lam, mu, nu))), False)[0]


def hooks(lam, mu):
    """Return g(lam, mu, (n-a,1^a)) for a = 0,...,n-1, sharing low bits."""
    return _compute(tuple(map(_validate, (lam, mu))), True)


if __name__ == "__main__":
    for parts, expected in [((1,), [1]), ((2, 1), [1, 1, 1]), ((2, 2), [1, 0, 0, 1])]:
        lam = frobenius(parts)
        assert hooks(lam, lam) == expected
        for a, value in enumerate(expected):
            hook = ((sum(parts)-1-a,), (a,))
            assert kronecker(lam, lam, hook) == value
    print("Carry algorithm smoke tests passed.")

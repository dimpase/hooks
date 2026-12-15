"""Numerical check only. Run with Python 3.9+ from a built HookLean package."""

from ast import literal_eval
from functools import lru_cache
from pathlib import Path
from subprocess import run


def partitions(n, limit):
    if n == 0:
        yield ()
    for k in range(1, min(n, limit) + 1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


@lru_cache(None)
def character(shape, cycles):
    """Murnaghan–Nakayama using beta numbers and one rim hook per step."""
    if not cycles:
        return int(not shape)
    r = len(shape)
    beta = [length + r - i - 1 for i, length in enumerate(shape)]
    total = 0
    for i, old in enumerate(beta):
        new = old - cycles[0]
        if new < 0 or new in beta:
            continue
        height = sum(new < b < old for b in beta)
        moved = sorted(beta[:i] + [new] + beta[i + 1:], reverse=True)
        rest = tuple(b - r + j + 1 for j, b in enumerate(moved) if b > r - j - 1)
        total += (-1)**height * character(rest, cycles[1:])
    return total


def main():
    pending = {(a, b) for n in range(1, 11)
               for a in partitions(n, n) for b in partitions(n, n)}
    count = len(pending)
    rows = run(["lake", "env", "lean", "--run", "CheckRows.lean"],
               cwd=Path(__file__).resolve().parent, check=True, stdout=-1, text=True)
    for line in rows.stdout.splitlines():
        left, right, value = line.split("|")
        a, b = tuple(literal_eval(left)), tuple(literal_eval(right))
        pending.remove((a, b))
        expected = character(a, b)
        if int(value) != expected:
            raise ValueError((a, b, int(value), expected))
    if pending:
        raise ValueError(f"Missing {len(pending)} entries")
    print(f"All {count} character values agree for 1 ≤ n ≤ 10.")


if __name__ == "__main__":
    main()

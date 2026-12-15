"""Independent finite checks of the two Littlewood--Richardson constructions."""
from math import factorial, prod
from lrcalc import lrcoef
from matrices_and_arrays import partitions


def enlarge(part, T):
    return (T+1,) + tuple(a+1 for a in part) + (1,)*(T-1-len(part))


def dimension(part):
    cols = [sum(x >= j for x in part) for j in range(1, part[0]+1)]
    hooks = prod((x-j) + (cols[j-1]-i) + 1
                 for i, x in enumerate(part, 1) for j in range(1, x+1))
    value, remainder = divmod(factorial(sum(part)), hooks)
    assert not remainder
    return value


def check_dimension(x, y, z, l):
    numerator = factorial(x+y+z+l)*z*(x-y+1)*(x-z+2)*(y-z+1)
    denominator = (prod(factorial(i) for i in (x, y, z, l)) *
                   (x+1)*(x+l+2)*(y+l+1)*(z+l))
    assert numerator == denominator*dimension((x,y,z)+(1,)*l)


if __name__ == "__main__":
    count = 0
    for m in range(1, 8):
        # Any T > m suffices for preservation of the coefficient.
        T = 2*m+1
        for v in range(m+1):
            for alpha in partitions(v):
                for beta in partitions(m-v):
                    for gamma in partitions(m):
                        original = lrcoef(gamma, alpha, beta)
                        padded = lrcoef(enlarge(gamma, 2*T), enlarge(alpha, T),
                                        enlarge(beta, T))
                        assert original == padded
                        count += 1
    print(f"Checked {count} padded LR coefficients through m=7.")
    for s in range(1, 11):
        T = s*s
        a = (T+2*s, T+s, T)
        g = (2*T+3*s, 2*T+2*s, 2*T+s)
        assert lrcoef(g+(1,)*(2*T), a+(1,)*T, a+(1,)*T) == s+1
        check_dimension(*a, T)
        check_dimension(*g, 2*T)
    print("Checked the cubic family and its dimension formula through s=10.")

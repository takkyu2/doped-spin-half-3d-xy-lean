"""Independent integer cross-check by convolution. No random choices."""
from collections import defaultdict
from fractions import Fraction
from math import comb


def check():
    walks = {(0, 0, 0): 1}
    moments = []
    for length in range(11):
        if length % 2 == 0:
            n = length // 2
            c = comb(2*n, n) * sum(comb(n, j)**2 * comb(2*j, j) for j in range(n+1))
            assert c == walks[(0, 0, 0)]
            moments.append(Fraction(c, 6**length))
        assert sum(walks.values()) == 6**length
        step = defaultdict(int)
        for x, m in walks.items():
            for i in range(3):
                for sign in (-1, 1):
                    y = list(x)
                    y[i] += sign
                    step[tuple(y)] += m
        walks = step
    print("cubic returns", *moments)
    assert sum(moments) == Fraction(27413, 20736)


if __name__ == "__main__":
    check()

#!/usr/bin/env python3
"""Reproduce the rational certificates for M and the two comparison endpoints.

Run with Python 3.8 or later. All arithmetic is exact. Polynomial coefficients
are listed in ascending powers of t. This checks the algebra in the proof,
independently of Lean, without evaluating an integral by quadrature.
"""

from fractions import Fraction as Q
from math import comb


def product(a, b):
    """Coefficients of the product of two polynomials."""
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def bernstein(f):
    """Coefficients in the unnormalized basis t^j (1-t)^(n-j)."""
    n = len(f) - 1
    return [sum(comb(n - i, j - i) * f[i] for i in range(j + 1))
            for j in range(n + 1)]


def moment(f, power=2):
    """Integral of t^power f(t) from 0 to 1."""
    return sum(Q(x, i + power + 1) for i, x in enumerate(f))


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def main():
    lower, upper = Q(31, 4), Q(3877, 500)

    # A = a / 10^5, B = b / 10^5. Since B > 0 and AB >= 1,
    # 2 sqrt(R) <= A R + B for R = 1 - v + v t^2.
    a = [280158, -285603, 127317, -23205]
    b = [35695, 36387, 20874, 8396]
    f = product(a, b)
    f[0] -= 10**10
    c = bernstein(f)
    check(min(b) > 0 and min(c) == 97784, "Cubic certificate failed")
    print("10^10 (AB - 1):", c)

    # I(v) <= alpha - beta v. Support 1/I at I = 1/s, then Q(Q-2) at Q = s.
    alpha = (moment(a) + moment(b)) / 200000
    beta = (moment(a) - moment(a, 4)) / 200000
    s = Q(94, 25)
    intercept = 2 * (s - 1) * (2 * s - s**2 * alpha) - s**2
    slope = 2 * (s - 1) * s**2 * beta - lower
    check(intercept > 0 and slope > 0, "Lower bound failed")
    print(f"I(v) <= {alpha} - ({beta}) v")
    print(f"L(v) - ({lower}) v >= {intercept} + ({slope}) v")

    # P = p / 10^6. Nonnegativity of R - P^2 implies P <= sqrt(R).
    v = Q(853, 1000)
    p = [383405, -38409, 1478862, -1402975, 741545, -126084, -61264, 24920]
    f = [-x for x in product(p, p)]
    f[0] += 10**12 * (1 - v)
    f[2] += 10**12 * v
    c = bernstein(f)
    check(min(c[:-1]) == 605975 and c[-1] == 0, "Degree-seven certificate failed")
    print("10^12 (R - P^2):", *c)
    integral = moment(p) / 10**6
    check(0 < integral < Q(1, 2), "Invalid bound on I")
    u = 1 / integral
    test = u * (u - 2) / v
    check(test < upper, "Upper bound failed")
    print(f"I({v}) >= {integral}")
    print(f"{lower} < M <= {test} < {upper}")

    # The quadratic decreases with M at each positive k. Test its least
    # possible value at the outer endpoints and greatest at the inner ones.
    endpoints = ["0.38457", "0.38565", "0.86435", "0.86676"]
    a, b, c, d = map(Q, endpoints)
    check(0 < a < b < c < d, "Unordered endpoints")
    values = [10**10 * (3 * k**2 + (4 - m) * k + 1)
              for k, m in [(a, upper), (b, lower), (c, lower), (d, upper)]]
    check(values[0] > 0 > values[1] and values[2] < 0 < values[3],
          "Endpoint signs failed")
    print("Scaled endpoint tests:", *values)
    print(f"{endpoints[0]} < k- < {endpoints[1]}")
    print(f"{endpoints[2]} < k+ < {endpoints[3]}")


if __name__ == "__main__":
    main()

"""Evaluate the sharp linear comparison interval. Requires mpmath."""
from fractions import Fraction
import mpmath as mp


def verify_tangent():
    """Bound Q and Q' with rational arithmetic at (12/13)^2."""
    f = Fraction
    w = f(12, 13)
    v = w*w
    u = f(2, 3)
    lower = sum(2*u**i/i for i in range(1, 16, 2))
    upper = lower + 2*u**17/(17*(1-u*u))
    assert f('1.6092') < lower < upper < f('1.6095')
    def at(log5):
        return 8*v*w/(w*(1+v) - (1-v)**2*log5)
    q0, q1 = at(f('1.6092')), at(f('1.6095'))
    # Q(3+v-Q) is decreasing for Q>3.
    d0 = q1*(3+v-q1)/(2*v*(1-v))
    d1 = q0*(3+v-q0)/(2*v*(1-v))
    assert f('6.6061') < q0*(q0-2) < q1*(q1-2) < f('6.6062')
    assert f('7.740') < 2*(q0-1)*d0 < 2*(q1-1)*d1 < f('7.742')
    assert f('6.6061')-v*f('7.742') > 0
    assert f('6.6061')+(1-v)*f('7.740') > f('7.75')
    print("Exact rational tangent check passed.")


def Q(v):
    b = mp.sqrt(v)
    return 8*v*b/(b*(1+v) - (1-v)**2*mp.atanh(b))


def derivative_sign(v):
    q = Q(v)
    dq = q*(3+v-q)/(2*v*(1-v))
    return v*2*(q-1)*dq - q*(q-2)


def solve():
    mp.mp.dps = 60
    low, high = mp.mpf('0.8'), mp.mpf('0.9')
    assert derivative_sign(low) < 0 < derivative_sign(high)
    for _ in range(155):
        v = (low+high)/2
        if derivative_sign(v) < 0:
            low = v
        else:
            high = v
    v = (low+high)/2
    q = Q(v)
    m = q*(q-2)/v
    delta = mp.sqrt((m-4)**2-12)
    print("Numerical values by bisection")
    for name, value in zip(['v_*', 'M', 'k_-', 'k_+'], [v, m, (m-4-delta)/6, (m-4+delta)/6]):
        print(f"{name:4s} = {mp.nstr(value, 16)}")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python without -O so the checks are enabled.')
    verify_tangent()
    solve()

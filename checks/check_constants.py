"""Verify the comparison graph and the two Lyapunov roots with exact arithmetic.

Run with Python 3 and SymPy using `python3 check_constants.py`.
All decimal input is parsed as rational numbers. The proof uses no floating point.
"""

from fractions import Fraction as Q

import sympy as sp


def check_graph():
    """Certify that Z decreases and K is positive on 1 <= t <= 3."""
    t, u = sp.symbols("t u")
    Z = (3 - t) * (16*t - 7) / (6*t*(t + 2))
    g = 6*t*(t + 2) / (16*t - 7)
    B = sp.Rational(3, 2) + t/6 + 4*t*(1 + t)/(1 + 6*t + t**2)
    K = -Z.diff(t)*t*(B - g) - (1 + Z)*(t - 1)

    assert Z.subs(t, 1) == 1 and Z.subs(t, 3) == 0
    slope = sp.cancel(-Z.diff(t) * 2*t**2*(t + 2)**2)
    assert sp.expand(slope.subs(t, 1 + u)) == 1 + 44*u + 29*u**2

    # The denominator is positive for t >= 1. Set u = t - 1.
    denominator = 12*t*(t + 2)**2*(16*t - 7)*(t**2 + 6*t + 1)
    P = sp.expand(sp.cancel(denominator*K).subs(t, 1 + u))
    assert sp.Poly(P, u).all_coeffs()[::-1] == [
        288, -1408, 5822, 1257, -6068, 19, 1616, 320
    ]

    # AM-GM gives 3 + u^4 >= 4u. The factored remainder below
    # makes the sign explicit for every u >= 0.
    A = 288 - 1408*u + 2000*u**2
    C = 3822 - 4788*u + 1616*u**2
    assert all(sp.LC(p, u) > 0 and sp.discriminant(p, u) < 0 for p in (A, C))
    remainder = 297*u + 19*u**3 + 320*u*(u - 1)**2*(u**2 + 2*u + 3)
    assert sp.expand(P - A - u**2*(C.subs(u, u**2) + remainder)) == 0
    print("Verified Z(1) = 1, Z(3) = 0, Z' < 0 and K > 0 on [1, 3].")


def log_bounds(lo, hi):
    """Enclose log(x) for 1 <= lo <= x <= hi using 20 terms of 2 atanh."""
    assert 1 <= lo <= hi
    a, b = ((x - 1)/(x + 1) for x in (lo, hi))

    def series(v):
        return 2*sum(v**j / j for j in range(1, 41, 2))

    # Bound every denominator in the positive tail below by 41.
    return series(a), series(b) + 2*b**41/(41*(1 - b*b))


def residual(x, diagonal):
    """Enclose U(x) - J(Y), adding J(x) for the diagonal root."""
    a, b = Q("1.7320508075688772"), Q("1.7320508075688773")
    assert a*a < 3 < b*b
    z0, z1 = (18 - 4*b)/23, (18 - 4*a)/23
    y0, y1 = 3*(8 - 2*b)/13, 3*(8 - 2*a)/13
    h0, h1 = (5 + a)/2, (5 + b)/2
    assert 0 < z0 < z1 < x < 1 and z1 < y0 < y1

    # h(z-x) is negative. The logarithms and their multipliers are positive.
    l0, l1 = log_bounds((1 - z1)/(1 - x), (1 - z0)/(1 - x))
    j0, j1 = log_bounds(y0/z1, y1/z0)
    lo = h1*(z0 - x) + h0*(1 - z1)*l0 - y1 + z0 + z0*j0
    hi = h0*(z1 - x) + h1*(1 - z0)*l1 - y0 + z1 + z1*j1
    if diagonal:
        d0, d1 = log_bounds(x/z1, x/z0)
        lo += x - z1 - z1*d1
        hi += x - z0 - z0*d0
    assert lo <= hi
    return lo, hi


def check_roots():
    # Both residuals strictly increase for z < x < 1.
    for label, left, right, diagonal in [
        ("X_*", "0.673438592838", "0.673438592839", True),
        ("X_*^L", "0.687921252028", "0.687921252029", False),
    ]:
        assert residual(Q(left), diagonal)[1] < 0
        assert residual(Q(right), diagonal)[0] > 0
        print(f"Verified {left} < {label} < {right}.")
        if diagonal:
            assert 2/Q(right) > Q("2.9698327676")
            print("Verified 2/X_* > 2.9698327676.")


def check_december():
    """Check the graph comparison, optical margins and dilute crossing identities."""
    t,x,h=sp.symbols('t x h', positive=True)
    Z=(3-t)*(16*t-7)/(6*t*(t+2))
    q=24*t**2-64*t+49
    assert sp.discriminant(q,t)==-608
    assert sp.cancel(4*(3-t)/7-Z-(3-t)*q/(42*t*(t+2)))==0
    g=4*x-7*x**2/(12*(1-x))
    assert g.subs(x,sp.Rational(8,15))==sp.Rational(16,9)
    assert g.subs(x,sp.Rational(1,2))==sp.Rational(41,24)
    assert sp.simplify(sp.diff(g,x).subs(x,sp.Rational(1,2)))==sp.Rational(9,4)
    L=x/(1-x)
    assert sp.cancel((2-g)/(2*(1-x))-(1-L+7*L**2/24))==0
    opt=sp.cancel(((3+t/3)*Z/(1+Z)).subs(t,1+h))
    q=468-12389*h+86870*h**2
    assert sp.discriminant(q,h)<0
    assert sp.cancel((sp.Rational(1671,1000)-opt)*3000*(36+47*h-10*h**2)-q-16000*h**3)==0
    print("Verified the nested barriers, 41/24, 7/24 and 1671/1000.")
    b,w,bH,wH=sp.symbols('b w bH wH',positive=True)
    # S=(1+b)x+wy-b. At S=0 use y'=0 and H'=-b/2.
    dotS=(1+b)*x*(t-1)-(b/2)*(bH*(x-1)+wH*t*x)
    at=(1+b)*(t-1)+bH*(1+w*t)/2-b*wH*t/2
    assert sp.cancel((dotS/x-at).subs(x,b/(1+b+w*t)))==0
    assert sp.expand(at.subs({b:0,w:0,bH:sp.Rational(8,5)})-t)==-sp.Rational(1,5)
    assert 2-Q(8,5)*Q(10,9)==Q(2,9)
    assert 1-Q(9,10)*Q(4,5)-Q(1,5)==Q(2,25)
    print("Verified the crossing identity and the margins 2/9 and 2/25.")



def check_chord():
    """Bracket the diagonal root for the chord comparison on the outward sector."""
    a, b = Q("1.7320508075688772"), Q("1.7320508075688773")
    assert a*a < 3 < b*b
    z = Q(3, 7)
    h0,h1 = 5-b/2,5-a/2
    y0,y1 = 6/(4+b),6/(4+a)
    def chord_residual(x):
        assert z < x < 1 < y0
        lo,hi = log_bounds((1-z)/(1-x),(1-z)/(1-x))
        l0,l1 = log_bounds(y0/x,y1/x)
        assert z-x+(1-z)*lo > 0
        return (h0*(z-x+(1-z)*lo)+x-y1+z*l0,
                h1*(z-x+(1-z)*hi)+x-y0+z*l1)
    assert chord_residual(Q("0.63197"))[1] < 0
    assert chord_residual(Q("0.63198"))[0] > 0
    print("Verified 0.63197 < X_s < 0.63198 < 2/3.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so the checks are enabled.")
    check_graph()
    check_roots()
    check_chord()
    check_december()

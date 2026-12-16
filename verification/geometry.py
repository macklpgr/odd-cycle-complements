"""Rational arithmetic for the radial test and localization in the paper.

Python 3.11+, standard library. Run with assertions enabled.
The quartic and small-size checks are exhaustive. Samples of the general
algebra serve as regression tests. See the paper for the all-size proof.
"""
from fractions import Fraction as F
from itertools import product


def directional():
    rows = []
    for r, s, o in product((F(1, 13), F(1, 2)), (-1, 1), (-1, 1)):
        lam = (20+17*r)/7
        c = (5+r)/8 + F(1, 160)
        A = F(40, 41) + s*(F(1, 10)+r/5)
        D = s*o*(F(1, 4)+r)
        Q = F(73, 41) + s*(1+o)*(r+F(9, 41))
        a, b, e, f, g = A-c, 2*(D-Q), 4*lam-2*c, -2*(D+Q), -A-c
        # Five values identify the cleared polynomial of degree <= 4.
        for i in range(5):
            y = F(i, 4)
            t, u = s*(1-y*y)/(1+y*y), o*2*y/(1+y*y)
            direct = (F(40, 41)*abs(t) - F(73, 41)*abs(u)
                      - 2*(r+F(9, 41))*s*max(u, 0)
                      + (F(1, 10)+r/5)*t + (F(1, 4)+r)*t*u + lam*u*u - c)
            assert (1+y*y)**2*direct == a+b*y+e*y**2+f*y**3+g*y**4
        y = F(1, 4 if s == 1 else 5)
        disc = 4*a*(e+min(f, 0)*y+g*y*y)-b*b
        first = b+2*e*y+3*f*y*y+4*g*y**3
        third = 6*f+24*g*y
        end = a+b+e+f+g
        assert a > 0 > g and disc > F(1, 50)
        assert first > F(1, 5) and third < -2 and end > F(1, 10)
        rows.append((a, disc, first, -third, end))
    for name, col in zip(("a", "discriminant margin", "P'(y0)", "-P'''(y0)", "P(1)"),
                         zip(*rows)):
        print(f"Minimum {name} in the eight quartics = {min(col)}")


def height():
    eta = F(293, 1000)
    assert eta*(1-eta) > F(6, 29)
    assert F(542, 1000)**2 > eta
    for k in range(5):
        x = F(k, 4)
        assert 135**2*(1-x*x)-(89+200*x-289*x*x)**2 == (
            (1-x)*(17*x-8)**2*(289*x+161))
    assert 89-289*eta > (135*F(77, 50)-200)*F(542, 1000)
    assert F(".988")**2+F(".15")**2 <= 1
    assert F(".124")**2+F(".15")**2 <= F(39, 200)**2
    assert (F(".988")+F(".124"))*F(".77")+F(".15") >= 1
    for m in range(3, 8):
        j, den = m-3, 2*m*m-2*m+1
        r = F(m*m-3*m+1, den)
        y = F(15, 30*m-8)
        h = F(2*(2*m-1), 8*m*m-2*m+1)
        p = (y*(1-y)-h)*(30*m-8)**2*(8*m*m-2*m+1)
        q = ((5+r)/8-r-(20+17*r)*y/7)*28*den*(30*m-8)
        assert p == 60*m*m-76*m-217 > 0
        assert q == 315*j**3+486*j**2-647*j+26 > 0
    assert F(15, 82) < F(3, 16)
    assert (1+3*F(3, 16))*F(1, 200)**2 == F(1, 160)**2
    print("Height constants and cleared polynomial identities passed.")


def corners(m):
    lam, A, beta = 2+F(1, m*(m-1)), F(m+1, m-1), F(m-1, m)
    r = 1-A/lam
    assert r == F(m*m-3*m+1, 2*m*m-2*m+1)
    assert lam*(1+r) == 1+2*beta
    peak = 0
    for i in range(1, m):
        b, w = m-i, i*(m-i)
        peak = max(peak, w)
        for x, y in ((1, 1), (-1, 1), (F(-3, 4), F(-3, 4))):
            G = m*m-w+m*(i*x-b*y)-beta*w*abs(x-y)
            for rho in (r, 1):
                bound = lam*((rho-r)*w+peak*(1-rho+x-y))
                assert G >= bound
                if m == 2:
                    assert G == bound


def localization():
    unit = F(1, 10000)
    for m in range(2, 128):
        delta = unit/m
        L = F((m-1)*(2*m+3)**2, 4*(m+1))
        assert L >= m*m
        assert L-delta >= m*(m+1)-2
        assert delta < F(m-1, 4*m*m*(m+1))
        assert 100*m*m*delta/(m-1) <= F(".02")
        assert 200*delta <= F(".01")
        assert 4*m**4*delta/(m-1)**2 <= F(".052")
        assert (2*m+3)**2*(2*delta/L) <= F(".035")**2
    m = 128
    # For m >= 128, all products by m below use the largest
    # possible value of m(S0-2) and the smallest denominator.
    H = F(1, 2)+unit
    assert 2*H/(2-H/m) <= F(".51")
    assert F(".51")/(1-F("1.02")/m) <= F(".6")
    assert ((2+H/m)/2)**2*F(".6") <= F(".8")**2
    assert ((1-F(".6")/m)/2)**2 >= 9*F(".8")**2/m
    assert F(".24")**2 >= 10*F(".8")**2/m
    assert 4*F(m, m-1) < 5
    assert (2+F(3, m))**2*2*unit/m < F(".003")**2
    assert 28*unit+2*F(".003")/(m+1)+2*(1+F(1, m))*unit+3*F(".003") < F(".015")
    assert (1-F(".006")-F(".015"))/4 > F(".24")
    assert 5*unit+F(1, m) < F(".24")
    assert 2*F(".052")+3*unit+2*F(".035") < F(".175")
    assert F(".035")/6 < F(".006")
    assert (F(".175")+F(".035")+F(".006"))/2 < F(".11")
    assert (F(35, 36)-(F(".01")+F(".026"))/2
            -(F(2, 7)*F(".005")+F(".005")**2)/(4*F(3, 7)**2)) > F(".95")
    assert F(7, 12)+F(".11")+F(".052")+2*unit < F(".75")
    assert F(".95")-F(".052")-F(".02") > F(".87")
    assert (F(".75")/F(".87"))**2 < F(3, 4)
    assert 3*unit/2 < (F(".013")-unit/2)**2
    print("Localization and rounding bounds passed, including all 126 small sizes.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    directional()
    height()
    for size in [*range(2, 65), 127, 128, 129, 256, 1024]:
        corners(size)
    print("Affine corners passed at 68 sample sizes, including every size 2 through 64.")
    localization()

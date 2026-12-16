"""Exact identities and independent high-precision tests of the joint limit.

Python 3.11+, standard library. See Sections 7 and 8 of the paper.
The decimal checks test concrete examples. They use rounded arithmetic.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from random import Random
from pathlib import Path
import re

getcontext().prec = 130
rng = Random(16122026)


def weights(m, ratio):
    return (ratio(m + 1, 2*m + 3), ratio(1, 2*m + 3),
            ratio((m-1)*(2*m+3)**2, 4*(m+1)),
            ratio((2*m+1)*(2*m+3), 4*(m+1)**2),
            ratio(2*m+3, 4*(m+1)))


def dot(p, q):
    return sum(x*y for x, y in zip(p, q))


def action(d, p):
    return [dot(row, p) for row in d]


def objective(d, p):
    return 2*dot(action(d, p), p)


def tripod(a, b, c):
    arms = [(a+b-c)/2, (a+c-b)/2, (b+c-a)/2]
    assert min(arms) > 0
    return sum(arms) - 1/sum(1/x for x in arms)


def raw_distances(t, b, c, U, V):
    # order X, Y, k, W
    return [[0, t, b, 1], [t, 0, b-t+V, 1-t+U],
            [b, b-t+V, 0, c], [1, 1-t+U, c, 0]]


def edge_sum(m, d):
    sizes = [m-1, 1, 1, m]
    return sum(sizes[i]*sizes[j]*d[i][j]
               for i in range(4) for j in range(i)) - sum(d[i-1][i] for i in range(4))


def exact(m):
    mu, nu, L, a0, b0 = weights(m, F)
    assert tripod(a0, b0, b0) == 1
    assert (m*m-1)*a0 + 2*(m-1)*b0 == L
    # An exact extremizer on the first branch. Its unnormalized
    # maximizing masses form a null vector of the Gram matrix.
    r = nu/(250*m)
    t = L*r*r
    assert 0 < t < min(F(1, 10000*m), F(1, 64*(m*m-1)))
    a = ((2*mu+r)**2-nu**2)/(4*mu*(mu+r))
    b = ((mu+nu)**2-(mu+r)**2)/(4*mu*nu)
    c = ((mu+r+nu)**2-mu**2)/(4*nu*(mu+r))
    assert 0 < min(a,b,c) <= max(a,b,c) < 1
    assert a+b+c > 2*max(a,b,c)
    d = [[0,a,b], [a,0,c], [b,c,0]]
    l, opt = [mu,mu,nu], [mu,mu+r,nu]
    assert action(d,opt) == [(1+r)/2]*3
    assert 1-objective(d,l) == r*r
    assert 1-2*action(d,l)[1] == -r
    assert L-((m*m-1)*a+(m-1)*(b+c)) == t
    assert max(abs(a-a0),abs(b-b0),abs(c-b0)) == b0-b
    assert b0-b < min(b,a0-b)
    assert b0-b-t/(m-1) > 0
    assert (b0-b-t/(m-1))**2 == F(m+1,m-1)*t

    # The two homogeneous mass identities on arbitrary rational arrays.
    def q():
        return F(rng.randint(1, 47), rng.randint(1, 43))
    a, b, c, hA, hB, t = [q() for _ in range(6)]
    d = [[hA, a, b], [a, hB, c], [b, c, 0]]
    l = [mu, mu, nu]
    p = action(d, l)
    g = 1-objective(d, l)
    qA, qB, qk = [1-2*x for x in p]
    assert b-b0 == -(m+1)*(hA-hB)/2+qB/(2*nu)-g/(4*mu*nu)
    assert c-b0 == -(m+1)*(hB-hA)/2+qA/(2*nu)-g/(4*mu*nu)
    assert a-a0 == -(hA+hB)/2+nu*qk/(2*mu**2)-g/(4*mu**2)
    assert (1+t)**2-objective(d,[mu,mu+t,nu]) == g+2*t*qB+(1-2*hB)*t*t
    assert 4*mu*nu*L == m-1

    # Joint-limit construction, including mass variation and score.
    eps, s, t, w, V, u, r, z = F(1,m), F(1,m+1), q(), q(), q(), q(), q(), q()
    U = (2*eps+s)*t-s*V
    diff = (1+eps)*(2*t-U)+2*w
    b = (1+2*eps*t-eps*V+s*w-diff)/(2-s)
    c = b+diff
    d = raw_distances(t, b, c, U, V)
    l = [mu*(1-eps), mu*eps, nu, mu]
    p = 1+eps*t+s*b
    assert action(d, l) == [mu*h for h in [p,p,p+s*w,p+2*s*w]]
    assert objective(d,l) == 2*mu*(p+s*w)
    h = [-u-r/2-z, z, r, u-r/2]
    assert (objective(d, [x+y for x,y in zip(l,h)])-objective(d,l))/4 == (
        2*nu*w*u-u*u+(c-b)*u*r-((b+c)/2-F(1,4))*r*r
        +z*((-2*t+U)*u+(-t-U/2+V)*r)-t*z*z)
    assert L*objective(d,l)-edge_sum(m,d) == (1-eps)*V+eps*(1+eps)*t-eps*U


def positive_definite(A):
    # In-place Schur complements. Strict positivity of -d on the
    # zero-total subspace implies strict concavity on the simplex.
    while A:
        assert A[0][0] > 0
        A = [[A[i][j]-A[i][0]*A[0][j]/A[0][0] for j in range(1,len(A))]
             for i in range(1,len(A))]


def solve(A, b):
    aug = [list(map(D,row))+[D(r)] for row,r in zip(A,b)]
    n = len(aug)
    for i in range(n):
        j = max(range(i,n), key=lambda j: abs(aug[j][i]))
        aug[i],aug[j] = aug[j],aug[i]
        pivot = aug[i][i]
        assert pivot != 0
        aug[i] = [x/pivot for x in aug[i]]
        for j in range(n):
            if j == i:
                continue
            t = aug[j][i]
            aug[j] = [x-t*y for x,y in zip(aug[j],aug[i])]
    return [row[-1] for row in aug]


def figure():
    # Test the rounded coordinates actually printed in the four-site drawing.
    tex = (Path(__file__).resolve().parents[1]/'paper'/'four.tex').read_text()
    coords = {name:(D(a),D(b)) for name,a,b in re.findall(
        r"\\coordinate \((\w+)\) at \(([.0-9]+),([.0-9]+)\);",tex)}
    def length(i,j):
        return sum((x-y)**2 for x,y in zip(coords[i],coords[j])).sqrt()
    eps,s = D(1)/12,D(1)/13
    x,w = D('.14'),(D(9)-2*D(6).sqrt())/96
    b,c = length('x','z'),length('w','z')
    gap = length('y','z') + x-b
    assert 0 < gap < 2*eps*x
    d1 = (2*eps+s)*x-s*gap
    c1 = (1+eps)*(2*x-d1)+2*w
    checks = [length('x','w')-1,length('x','y')-x,length('y','w')-(1-x+d1),
              c-b-c1,(2-s)*b-(1+2*eps*x-eps*gap+s*w-c1),
              length('x','old')-1/(2-s),length('w','old')-1/(2-s)]
    err = max(map(abs,checks))
    assert err < D('3e-9')
    print(f'Four-site figure, maximum residual at the rounded coordinates = {err:.3e}.')


def numeric(m, case):
    mu,nu,L,a0,b0 = weights(m, lambda a,b: D(a)/b)
    eps,s = D(1)/m,D(1)/(m+1)
    gamma = D('4.5')-D(6).sqrt()
    K = 2/gamma
    if case == 'small':
        w,t = eps**2,D(0)
    elif case == 'large':
        w,t = D(0),eps.sqrt()
    else:
        target = 1/(4*K*K) if case == 'edge' else D(case)
        budget = target
        W = min(target.sqrt(),1/(2*K))
        w,t = W*eps, (target-W*W)*eps/gamma
        if t < D('1e-120'):
            t = D(0)
    def fixed_point(V):
        U = (2*eps+s)*t-s*V
        diff = (1+eps)*(2*t-U)+2*w
        b = (1+2*eps*t-eps*V+s*w-diff)/(2-s)
        c = b+diff
        ca = (1+b*b-c*c)/(2*b)
        cf = (1+t*t-(1-t+U)**2)/(2*t) if t else D(1)
        assert abs(ca) <= 1 and abs(cf) <= 1
        X,Y,Z,W = ((D(0),D(0)), (t*cf, t*(1-cf*cf).sqrt()),
                   (b*ca,b*(1-ca*ca).sqrt()), (D(1),D(0)))
        points = [X,Y,Z,W]
        d = [[((x-u)**2+(y-v)**2).sqrt() for x,y in points] for u,v in points]
        return t+d[1][2]-b-V,d
    lo,hi = D(0),2*eps*t
    if t:
        assert fixed_point(lo)[0] > 0 > fixed_point(hi)[0]
        for _ in range(316):
            mid = (lo+hi)/2
            if fixed_point(mid)[0] > 0:
                lo = mid
            else:
                hi = mid
    residual,d = fixed_point((lo+hi)/2)
    assert abs(residual) < D('1e-94')
    # Recompute the maximum from the actual planar point distances.
    keep = [0,1,2,3] if t else [0,2,3]
    distances = [[d[i][j] for j in keep] for i in keep]
    n = len(keep)
    positive_definite([[distances[i][-1]+distances[j][-1]-distances[i][j]
                        for j in range(n-1)] for i in range(n-1)])
    p = solve(distances,[1]*n)
    assert min(p)>0
    p = [v/sum(p) for v in p]
    potentials = action(distances,p)
    assert max(potentials)-min(potentials) < D('1e-115')
    C = objective(distances,p)
    delta = L-edge_sum(m,d)/C
    assert delta>0
    # The single YZ entry gives a lower bound for every cyclic shift.
    displacement = min(abs(d[1][2]/C-a) for a in (D(0),a0,b0))
    if case == 'small':
        ratio = displacement/delta.sqrt()
        target = D(1)
    elif case == 'large':
        ratio = displacement/(m*delta)
        target = K
    else:
        ratio = m*displacement
        target = max((budget-W*W)*K+W,D(0))
    # Test every entry in the labelled shape using the measured deficit,
    # not the two parameters used to generate the example.
    w0 = min(delta.sqrt(),1/(2*K*m))
    x0 = K*m*(delta-w0*w0)/2
    R = 2*x0+w0
    shape = [[0,x0,b0-x0-w0,a0], [x0,0,b0-2*x0-w0,a0-x0],
             [b0-x0-w0,b0-2*x0-w0,0,b0+x0+w0], [a0,a0-x0,b0+x0+w0,0]]
    err = max(abs(d[i][j]/C-shape[i][j]) for i in range(4) for j in range(4))/R
    if m >= 10**10:
        assert err < D('1e-4')
        assert abs(ratio-target) < D('1e-4')
        if case not in ('small','large'):
            assert abs(m*m*delta-budget)<D('1e-5')
    print(f'{case:>6} m={m:<12} observed={ratio:.10f} limit={target:.10f}  table error/R={err:.3e}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O.")
    for m in list(range(2,301))+[10**6,10**12]:
        exact(m)
    print('Exact rational checks passed for 301 sizes.')
    figure()
    print("Observed lower bounds from YZ, using 130-digit decimal arithmetic.")
    print("small = error/sqrt(deficit), large = error/(m*deficit), numeric and edge = m*error.\nedge uses lambda = 1/(4*kappa^2).")
    for case in ['small','.01','.25','.262','edge','.264','.3','1','4','large']:
        for m in [10**3,10**6,10**10]:
            numeric(m,case)


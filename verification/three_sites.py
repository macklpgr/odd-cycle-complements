"""Exact checks for the full three-site modulus.

The word enumeration is a separate finite test of the all-size argument.
No floating point arithmetic or external packages are used.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache


def spectrum(m):
    x, y, z = m*m-m-1, 2*m-1, 2*m-3
    H = x*y+x*z+y*z
    R = F(H*H, 4*x*y*z)
    L = F((m-1)*(2*m+3)**2, 4*(m+1))
    T = m*(m+1)-2
    assert T < R < L
    assert L-R == F((m-2)*(4*m**3-5*m*m-8*m+11), 4*(m+1)*x*y*z)
    assert L-T == F(m-1, 4*(m+1))
    assert (x+y,x+z,y+z) == (T,T-2,4*m-4)
    nums = (H-2*x*y, H-2*x*z, H-2*y*z)
    assert nums == (2*m*m-6*m+5, 6*m*m-10*m+1, 4*m**3-12*m*m+8*m+1)
    q = [F(v,H) for v in nums]
    assert 0 < 3*q[0] <= q[1] <= q[2] < 1 and sum(q)==1
    for a, cut in zip(q,(x+y,x+z,y+z)):
        assert R*a*a == R-cut
    p = [(1-a)/2 for a in q]
    scale = sum(4*b*(1-b)/a for a,b in zip(q,p))
    arms = [1/(scale*a) for a in q]
    assert sum(4*b*(1-b)*l for b,l in zip(p,arms)) == 1
    assert len(set(a*l for a,l in zip(q,arms))) == 1
    l, r, s = arms
    assert r+s <= F(1,2) <= l
    assert x*(l+r)+y*(l+s)+z*(r+s) == R
    return R, arms


def check_rotation(m, arms, data, target):
    n = 2*m+1
    a = 1-F(1,4*(m+1)**2)
    b = F(2*m+3,4*(m+1))
    ref = [0]*m+[1]*m+[2]
    assert len(data)==n
    def cost(k):
        cells = set(zip(data,ref[k:]+ref[:k]))
        def error(i,s,j,q):
            d = 0 if i == j else arms[i]+arms[j]
            f = 0 if s == q else b if 2 in (s,q) else a
            return abs(d-f)
        return max(error(i,s,j,q) for i,s in cells for j,q in cells)
    assert min(cost(k) for k in range(n)) == target


@lru_cache(maxsize=8192)
def optimum(weights):
    # Optimize over all three-point metrics, allowing zero distances.
    x, y, z = sorted(weights, reverse=True)
    if x*y >= (x+y)*z:
        return F(x+y)
    return F((x*y+x*z+y*z)**2,4*x*y*z)


def second_jump(m):
    T = m*(m+1)-2
    r = F((m-4)**2,4*m*(m-2))
    R = T+r
    L = F((m-1)*(2*m+3)**2,4*(m+1))
    assert T < R < spectrum(m)[0]
    assert L-R == F(2*m*m-3*m-8, 2*m*(m-2)*(m+1))
    assert F(1,15) <= 4*r < 1
    assert -1+4*r*(m*m-m+1)+4*r*r > 0
    assert (m-2)**3 > m*(m-4)**2
    N = 2*m*m-m-4
    b = F(2*m+3,4*(m+1))
    a = 1-F(1,4*(m+1)**2)
    rows = [
        ((T-2,T-2,6*m-8), (3*m-4,3*m-4,2*m*m-7*m+4)),
        ((T,T-2,4*m-6), (m-4,3*m-4,2*m*m-5*m+4)),
    ]
    for i,(cuts,nums) in enumerate(rows):
        q = [F(v,N) for v in nums]
        assert min(q)>0 and sum(q)==1
        assert all(R*t*t==R-c for t,c in zip(q,cuts))
        p = [(1-t)/2 for t in q]
        scale = sum(4*b*(1-b)/t for b,t in zip(p,q))
        arms = [1/(scale*t) for t in q]
        assert sum(l*c for l,c in zip(arms,cuts))==R
        l,h,k = arms
        if i==0:
            u = F(3*m-4,2*m*(m-2))
            assert F(1,2*(m+1)) <= u <= F(1,2)
            assert l+h==1-u*u and l+k==h+k==(1+u)/2
        else:
            assert h+k<F(1,2)<l
        if m <= 100:
            data = ([0]*(m-1)+[1]*(m-1)+[2]*3 if i==0 else
                    [0]*m+[2]+[1]*(m-1)+[2])
            check_rotation(m,arms,data,a if i==0 else b)
    last = L+1
    js = range((m-1)//2+1) if m<=302 else [0,1,2,(m-1)//2]
    for j in js:
        x,y,z = m*(m-j)-1,m*(j+1)-1,(m-j)*(j+1)-1
        A = F(m-1,z)
        value = T+(m-2+A)**2/(4*(m*m-A))
        assert x>=y>=z and x+y==T and x*y==m*m*z-m+1
        assert R < value < last and value==optimum((x,y,z))
        if j==0:
            assert value==L
        elif j==1:
            assert value==spectrum(m)[0]
        last = value
        if j>0:
            assert T>2*z and z>=2*m-3
            P = (r-F(z,2))**2+T*r-F((m-2)*z+m-1,2)
            assert 4*P==(T+2*r-z)**2-(T*T-2*x*y)>0
            assert z*(z-2*r-m+2)-(m-1)>0
    return R


def class_sizes(m):
    # All partitions into three nonempty classes. For each, test the three
    # arcs and each possible split into four runs. Extra runs only decrease
    # the cuts, since c_i=a_i(n-a_i)-2*(number of runs of color i).
    n = 2*m+1
    R = second_jump(m)
    tested = 0
    ties = set()
    for a in range((n+2)//3,n-1):
        for b in range((n-a+1)//2,min(a,n-a-1)+1):
            c = n-a-b
            assert a>=b>=c>=1
            sizes = (a,b,c)
            # Place the three arcs. If one color splits into two runs,
            # its incident cross counts decrease by one each. The opposite
            # count increases by one since its two colors are separated.
            weights = (b*c-1,a*c-1,a*b-1)
            for split in (-1,0,1,2):
                if split==-1:
                    trial = weights
                elif sizes[split]<2:
                    continue
                else:
                    trial = tuple(k+(1 if i==split else -1)
                                  for i,k in enumerate(weights))
                assert min(trial)>=0
                tested += 1
                value = optimum(trial)
                assert (value>R)==(a==m and split==-1)
                if value==R:
                    ties.add((sizes,split))
    assert ties=={((m-1,m-1,3),-1),((m,m-1,2),2)}
    return tested


def last_interval(m):
    T = m*(m+1)-2
    L = F((m-1)*(2*m+3)**2,4*(m+1))
    u0 = F(1,2*(m+1))
    J = lambda u: (2*m-2)*u-(m*m-m-2)*u*u
    t1,t2 = 3*F(2*m+3,4*(m+1)), L-T+2
    assert t2-J(u0)==t1
    assert 2*m-2-2*(m*m-m-2)*u0==m
    assert 2*m*(m+1)*u0**2 <= J(u0)
    for j in range(5):
        u = u0*j/4
        d,e = 1-u*u,(1+u)/2
        arms = [d/2,d/2,e-d/2]
        assert min(arms)>=0
        assert sum(arms)-(1/sum(1/l for l in arms) if u else 0)==1
        assert (T-2)*d+(4*m-4)*arms[-1]==T-2+J(u)
        if m<=100:
            w = [0]*(m-1)+[1]+[2]*2+[1]*(m-1)
            cuts = [w.count(i)*(len(w)-w.count(i))-
                    sum((a==i)!=(b==i) for a,b in zip(w,w[1:]+w[:1]))
                    for i in range(3)]
            assert cuts==[T-2,T-2,4*m-4]
            check_rotation(m,arms,w,d)


def integer_check(m):
    # Test the strongest simultaneous lower bounds for h and D
    # against the upper bound 1 for the D on the right.
    K = 2*(m+1)
    n = 2*m+1
    tested = 0
    for c in range(3,n-1):
        for a in range(1,n-c):
            b = n-a-c
            p,q = m-a,m-b
            P = max(0,p*(p+1)-2)
            Q = max(0,q*(q+1)-2)
            if p>0 and q>0:
                # Orient the two classes so the second is not an arc.
                Q = q*(q+1)
            h = (K-c+1)*K
            assert h>0
            assert 4*(h+(K*K-1)*P)*(h+(K*K-1)*Q) >= c*c*K**4
            tested += 1
    return tested


def arc_pairs(m):
    # A bit for each of the pairs 12, 02, 01, respectively.
    masks = {}
    for w in product(range(3),repeat=m):
        masks[w] = sum(1<<i for i in range(3) if set(w)|{i}=={0,1,2})
    return masks


def forced_pairs(m,w,weights,masks,profiles):
    # Compute which single pairs (and which pairs of pairs) necessarily
    # occur inside a reference block for every possible choice of singleton.
    n = 2*m+1
    x = w+w
    common,stars = 7,7
    for k in range(n):
        hits = masks[x[k:k+m]] | masks[x[k+m:k+2*m]]
        if hits==0:
            return
        common &= hits
        if hits in (1,2,4):
            stars &= ~hits
    if not stars and not common:
        return
    runs = [sum(a==i and b!=i for a,b in zip(w,w[1:]+w[:1])) for i in range(3)]
    T = m*(m+1)-2
    cuts = [sum(weights)-e for e in weights]
    for i in range(3):
        if stars & (1<<i):
            assert cuts[i]<=T-2
        if common & (1<<i):
            j,k = (i+1)%3,(i+2)%3
            assert max(cuts[j],cuts[k])<=T-2
            if w.count(j)<m and w.count(k)<m:
                assert max(runs[j],runs[k])>=2
            profiles.add((cuts[i],cuts[j],cuts[k]))


def alternative_bound(m, cuts):
    # Independent of the arm estimate and its integer check. Fix distance
    # AB = D. Test masses in the proportions of the two edge counts from
    # C to A,B, optimizing total mass away from C. See the proof guide.
    cC,cA,cB = cuts
    T = m*(m+1)-2
    P,Q = T-2-cA,T-2-cB
    H = 4*m-4
    S = max(H,cC)
    assert min(P,Q)>=0 and S>=abs(P-Q)
    # The left side is concave in u. The right side is the norm of
    # (P-Q, u*sqrt(S^2-(P-Q)^2)), so endpoints suffice for the interval.
    for u in (F(0),F(1,2*(m+1))):
        D = 1-u*u
        left = (P+Q)*D+H*u+(H-S)*u*u
        assert left>=0 and left**2 >= (P-Q)**2*D+S*S*u*u


def enumerate_words(m):
    # Fix the first letter and quotient out swapping the two other labels.
    n = 2*m+1
    best, count, tested = F(0), 0, 0
    examples,threshold = set(),set()
    R = second_jump(m) if m>=5 else None
    masks, profiles = arc_pairs(m), set()
    for rest in product(range(3), repeat=n-1):
        if next((v for v in rest if v),0)==2:
            continue
        w = (0,)+rest
        sizes = tuple(sorted((w.count(0),w.count(1),w.count(2)),reverse=True))
        if sizes[-1] == 0:
            continue
        runs = sum(a!=b for a,b in zip(w,w[1:]+w[:1]))
        if sizes == (m,m,1) and runs == 3:
            continue
        tested += 1
        # Count graph edges directly by omitting neighboring index pairs.
        weights = [0,0,0]
        for i,j in edges[m]:
            a,b = w[i],w[j]
            if a!=b:
                weights[3-a-b] += 1
        value = optimum(tuple(sorted(weights)))
        if R is not None:
            forced_pairs(m,w,weights,masks,profiles)
            assert (value>R)==(sizes[0]==m and runs==3)
            if value==R:
                threshold.add((sizes,runs))
        if value>best:
            best,count,examples = value,0,set()
        if value==best:
            count += 1
            examples.add((sizes,runs))
    if R is not None:
        assert profiles
        for cuts in profiles:
            alternative_bound(m,cuts)
        print(f"m={m}  independent projection bounds for {len(profiles)} forced-pair cut triples")
        assert threshold=={((m-1,m-1,3),3),((m,m-1,2),4)}
    assert best==spectrum(m)[0]
    assert examples=={((m,m-1,2),3)}
    print(f"m={m}  words={tested}  best={best}  ties={count}  sizes={m},{m-1},2  runs=3")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for m in [*range(3,303),10**6,10**12]:
        _, arms = spectrum(m)
        if m <= 100:
            check_rotation(m,arms,[0]*m+[1]*(m-1)+[2,2],F(2*m+3,4*(m+1)))
        if m>=5:
            last_interval(m)
        if m>100:
            second_jump(m)
    print("Identities and attaining masses passed at 302 sizes. All shifts checked for m=3 through 100.")
    checked = sum(integer_check(m) for m in range(5,151))
    print("Final interval. Checked five distances per size, all shifts through m=100.")
    print(f"Integer inequality across {checked} ordered size choices through m=150.")
    cases = sum(class_sizes(m) for m in range(5,101))
    print("Second threshold and both attaining patterns passed at 300 sizes.")
    print("Every intermediate arc size checked for m=5 through 302.")
    print(f"Tested {cases} bounds from three and four runs over all sizes for m=5 through 100.")
    edges = {m:[(i,j) for i in range(2*m+1) for j in range(i+2,2*m+1)
                if (i,j)!=(0,2*m)] for m in range(3,7)}
    for m in edges:
        enumerate_words(m)

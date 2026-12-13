"""Direct recurrence, finite certificates and separate checks of the order criterion. Standard library only."""
from itertools import combinations, product
from collections import Counter
from math import gcd, isqrt, lcm
from pathlib import Path
import runpy

api = runpy.run_path(str(Path(__file__).with_name("classify.py")))
FIVE, classify, progression = (api[name] for name in ("FIVE", "classify", "progression"))

# H, u, v, g, lengths in increasing order, matching positive scales
RAYS = [
    (5, 15, 1, 7, [2, 6, 10, 14, 18], [18, 60, 102, 354, 186]),
    (5, 190, 3, 17, [2, 6, 10, 14, 18], [241, 190, 649, 853, 802]),
    (5, 96, 1, 19, [6, 10, 14, 18], [105, 162, 1074, 276]),
    (7, 8, 1, 7, [0, 2, 11, 15], [60, 144, 81, 1446]),
    (3, 4, 1, 3, [0, 2, 7], [2, 17, 5]),
    (25, 29, 1, 7, [5, 6, 8], [186, 1740, 669]),
    (11, 39, 1, 19, [2, 3, 5], [105, 181, 48]),
    (19, 51, 2, 7, [4, 10, 17], [219, 303, 5553]),
    (29, 119, 3, 29, [0, 2, 13], [324, 672, 4181]),
    (29, 712, 1, 79, [10, 11, 13], [17736, 2568, 1146]),
    (41, 536, 3, 41, [0, 2, 23, 39], [499, 2877, 5255, 23336]),
]
FREE = [
    (231, 35), (287, 49), (329, 35), (833, 133), (651, 91),
    (567, 91), (749, 119), (1043, 161), (581, 77), (1337, 203),
    (1589, 203), (1673, 119), (2261, 203), (707, 35), (1799, 287),
    (623, 77), (791, 119), (917, 77), (1379, 161), (623, 35),
]


def require(test, context):
    if not test:
        raise ValueError(context)


def labels(x, y, steps):
    """Use the unshifted recurrence without modular shortcuts."""
    require(x > y > 0 and x % 2 == y % 2 == 1, (x, y))
    result = []
    for i in range(steps):
        if i:
            require(x < y, (i, x, y))
        d = gcd(x, y)
        result.append(d)
        x, y = y, d + (x+y)//d
    require(y < x, ("terminal drop", x, y))
    return result


def examples():
    total = 0
    for H, u, v, g, lengths, scales in RAYS:
        require(u > v > 0 and gcd(u, v) == 1, (u, v))
        require(len(set(lengths)) == len(scales) == len(lengths), H)
        for k, m in zip(lengths, scales):
            x, y = 2*m*u - 1, 2*m*v - 1
            require(gcd((x+1)//2, (y+1)//2) == m > 0, m)
            require(labels(x, y, k+2) == [g]+[1]*k+[H], (H, k, m))
            total += 1
        if len(lengths) == 5:
            require(H == 5 and u % 5 == 0 and lengths == [2,6,10,14,18], 'rigidity')
            require(g % 30 == 7 or (g % 30 == 17 and v % 3 == 0), 'modulo 30')
        if H == 5 and g == 7:
            require([m % 35 for m in scales] == [18,25,32,4,11], 'residues')
    require(total == 40 and len(FREE) == 20, "number of witnesses")
    for k, (x,y) in enumerate(FREE):
        require(labels(x, y, k+2) == [7]+[1]*k+[5], (k, x, y))
    print("PASS 40 fixed-ray and 20 free-direction witnesses with exact terminal gcds")


def equality():
    # Build Q^j e in forward order. Read the orbit backwards for P^k e.
    q = [(1, 1)]
    for _ in range(20):
        x, y = q[-1]
        q.append((y, (x+y) % 5))
    require(q[0] == q[-1] and len(set(q[:-1])) == 20, "period")
    orbit = q[:0:-1]
    require(orbit[4] == (2,4), "P^4 e is not e")
    require(all((x+3*y)%5 == 4*pow(2,j,5)%5 for j,(x,y) in enumerate(orbit)),
            "order-four projection")
    print("PASS minimum pair period 20, P^4 e = (2,4) modulo 5")
    require([(7*y - 16*x) % 5 for x,y in orbit] == [1,2,4,3]*5, "projection")
    good = set()
    for g,v,b in product(range(5), repeat=3):
        if g*v % 5 == b == 0:
            continue
        hits = [k for k,(x,y) in enumerate(orbit)
                if (g*v*y - b*x - v*(g-1)*(g+2)) % 5 == 0]
        if len(hits) >= 5:
            require(hits == [2,6,10,14,18], (g,v,b,hits))
            good.add((g,v,b))
    require(good == {(g,v,3*g*v % 5) for g in (2,4) for v in range(1,5)}, good)
    print("PASS full orbit 20, projected period 4, 125 triples, 8 extremal line triples")


def offsets():
    # Independent formula for signed row i: (-1)^i (F_{i-1}, F_i).
    f = [0,1]
    while len(f) < 20:
        f.append(sum(f[-2:]))
    rows = [((-1)**i*f[i-1]-1, (-1)**i*f[i]) for i in range(1,20)]
    hits = []
    for i,j in combinations(range(1,20), 2):
        a,b = rows[i-1]
        c,d = rows[j-1]
        if (a*d-b*c) % 25 == 0:
            hits.append((i,j))
    require(hits == [(1,3),(5,15),(11,17)], hits)
    print("PASS 171 offset pairs modulo 25:", hits)


def further_checks():
    # The shifted state must be zero modulo 3 after eight forced unit labels.
    x,y = 1,1
    orbit = set()
    for _ in range(8):
        orbit.add((x,y))
        x,y = y,(x+y)%3
    require(orbit == set(product(range(3),repeat=2))-{(0,0)}, "orbit mod 3")
    for g,v,b in product(range(5),repeat=3):
        if g == 4 and v and b == 3*g*v % 5:
            u = (b-v) % 5
            for m in range(5):
                if 2*m*v % 5 == 1:   # length 2 requires y divisible by 5
                    require(2*m*u % 5 == 1, "x must also be divisible by 5")
    print("PASS length 2 obstruction and all 8 nonzero states modulo 3")
    # Independent exhaustive test in scalar coordinates, bypassing the row formula.
    counts = Counter()
    for x,y in product(range(25),repeat=2):
        if gcd(x,y,25) > 1:
            continue
        seq = []
        for _ in range(20):
            seq.append(x)
            x,y = y,(x-y)%25
        counts[max(Counter(seq).values())] += 1
        require(all((seq[i+8]-7*seq[i+4]+seq[i]) % 25 == 0 for i in range(12)),
                "step of four")
    require(counts == {2:260,3:340}, "scalar sequences mod 25")
    print("PASS 600 primitive scalar pairs modulo 25, maximum multiplicity 3")


def orders_and_lines():
    primes = [p for p in range(3,500,2) if all(p%d for d in range(2,isqrt(p)+1))]
    qualifying, examined, lines = [],0,0
    for p in primes:
        points = []
        x,y = 1,1
        while True:
            points.append((x,y))
            x,y = y,(x+y)%p
            if (x,y) == (1,1):
                break
            require(len(points) < 3*p+5, p)
        T = len(points)
        require(len(set(points)) == T and T%2 == 0, "return time")
        roots = [a for a in range(1,p) if (a*a+a-1)%p == 0]
        orders = {a:next(j for j in range(1,p) if pow(a,j,p)==1) for a in roots}
        if p == 29:
            require(orders == {5:14,23:7}, orders)
        if p == 41:
            require(orders == {6:40,34:40}, orders)
        if p != 5:
            for a,t in orders.items():
                require(T == lcm(2,t), (p,a,t,T))
        test = p != 5 and any(t%4 for t in orders.values())
        if p%20 in (11,19):
            require(test and (p-1)%T == 0, p)
        if test:
            qualifying.append(p)
            examined += p*(p+1)
        # One coefficient vector per projective direction. All intercepts
        # are covered by the histogram, including the empty bins.
        cap = 3 if test or p == 3 else 5 if p == 5 else 4
        max_hits = 0
        for direction in range(p+1):
            values = [x if direction == p else (y-direction*x)%p for x,y in points]
            high = max(Counter(values).values())
            max_hits = max(max_hits,high)
            require(high <= cap, (p,direction,high))
            if test and high >= 3:
                require(0 in values, ("first-kind reduction",p,direction))
        lines += p*(p+1)
        if p == 41:
            require(max_hits == 4, "splitting alone cannot give three")
    require(len(primes)==94 and 29 in qualifying and 41 not in qualifying, "controls")
    print("PASS",len(primes),"odd primes below 500,",lines,"affine lines")
    print("PASS",len(qualifying),"qualifying primes,",examined,"lines under the order criterion")
    print("Extra primes beyond 11 and 19 mod 20:",[p for p in qualifying if p%20 not in (11,19)])


def check_lifts():
    """Keep the other primes fixed and run the actual recurrence on all five lifts."""
    u,v,g,k = 65,2,7,2
    q = (u-v)//g
    D = g*v,u+v
    C = (g-1)*(g+2)
    require(q == 9 and D == (14,67), "prescribed direction")
    targets = [(1,1),(0,1),(1,0)]
    obs = [D[0]*b-D[1]*a-v*C for a,b in targets]
    require(obs == [-161,-94,-175], "exceptional primes")
    other = 3*7*23*47
    lifts = set()
    rows = []
    for j in range(5):
        t = 1+5*other*j
        m = 2+g*t
        require(m == 9+794535*j and t%other == 1, "other prime residues")
        x,y = 2*m*u-1,2*m*v-1
        require(gcd(x,y) == g and gcd(y//g,q) == 1, "initial gcd")
        X,Y = y+1, 1+g+(x+y)//g
        require(X%3 == Y%3 == 0, "prime 3")
        F = X*X+X*Y-Y*Y
        require([F%p for p in (7,23,47)] == [2,9,4], "large primes")
        require((X%5,Y%5)==(1,0) and t%5==1, "forced hit")
        require((X%25,Y%25)==((11+15*j)%25,(5+20*j)%25), "lifted state")
        lifted = (X%25,Y%25)==(1,0)
        require(lifted == (j==1), "unique double factor")
        word = labels(x,y,k+2)
        require(word == [7,1,1,25 if lifted else 5], (j,word))
        lifts.add(t%25)
        rows.append((j,t%25,m,word[-1]))
    require(lifts == {1,6,11,16,21}, "complete fiber")
    print("PASS all five lifts (j, t mod 25, scale, last gcd)", rows)


def bounded_rays():
    # All positive scales below the strict inequality, without CRT prefiltering.
    expected = {
        (5975,166): {2:[(73,5),(258,5),(443,15),(628,5)], 6:[(295,15),(480,5)],
                     10:[(147,5)], 14:[(369,5)], 18:[(591,5)]},
        (19295,536): {2:[(443,5)], 10:[(147,5)], 14:[(369,5)], 18:[(591,5)]},
        (285695,7936): {2:[(73,5),(258,25),(443,15),(628,5)], 6:[(295,15)],
                        10:[(147,5)], 14:[(369,5)], 18:[(591,5)]},
    }
    for (u,v),target in expected.items():
        g = 37
        require(g*v-u-v == 1 and (g-1)*(g+2)//2 == 702, "strict bound")
        # At m=702 the first gcd is still 37 but the next pair is flat.
        x0,y0 = 2*702*u-1,2*702*v-1
        require(gcd(x0,y0) == g and g+(x0+y0)//g == y0, "first excluded scale")
        found = {}
        for m in range(1,702):
            x,y = 2*m*u-1,2*m*v-1
            if gcd(x,y) != g:
                continue
            a,b = y,g+(x+y)//g
            require(a < b, "positive rise inside the bound")
            for k in range(20):
                d = gcd(a,b)
                if d != 1:
                    if d % 5 == 0:
                        found.setdefault(k,[]).append((m,d))
                    break
                a,b = b,a+b+1
        require(found == target, (u,v,found))
        for exact in (False,True):
            prediction = classify(u,v,g,5,exact=exact)
            ks = {k for k,L in found.items() if any(not exact or d == 5 for m,d in L)}
            require(prediction["five"] == (len(ks)==5), (u,exact))
            require(set(prediction["witnesses_scale_gcd"]) == ks, (u,exact,ks))
        print("PASS 701 scales on", (u,v), "lengths and all (scale, gcd) pairs", found)


def families():
    for u,v,g in [(15,1,7),(190,3,17),(25,4,7)]:
        for k in FIVE:
            a,b = progression(u,v,g,k)
            require(min(a,b)>0, "positive AP")
            for j in (0,1,2,17,1009):
                m = a+b*j
                require(labels(2*m*u-1,2*m*v-1,k+2) == [g]+[1]*k+[5],
                        ("progression",u,v,k,j))
    require(progression(15,1,7,2)==(29943,172725), "example progression")
    require(not classify(15,1,7,25)["five"], "wrong divisor")
    require(not classify(96,1,19,5)["five"], "discarded class")
    require(not classify(20,1,7,5)["five"], "initial divisibility")
    require(not classify(35,1,17,5)["five"], "missing factor 3")
    require(not classify(2,1,3,5)["five"], "ineligible boundary")
    print("PASS 15 exact progressions sampled at five indices each and five negative controls")


if __name__ == "__main__":
    examples()
    equality()
    offsets()
    further_checks()
    orders_and_lines()
    check_lifts()
    bounded_rays()
    print("PASS all three first excluded scales at 702")
    families()

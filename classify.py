"""Decide the five-length question. All arithmetic is exact.

Example: python3 -IB classify.py 285695 7936 37 5 --exact
The optional --construct flag uses trial division to find progressions
for eligible unbounded rays. The decision itself needs no factorization.
"""
import argparse
import json
from math import gcd

FIVE = (2, 6, 10, 14, 18)


def eligible(u, v, g):
    return (u > v > 0 and gcd(u, v) == 1 and g > 0 and (u-v) % g == 0
            and u % 5 == 0 and (g % 30 == 7 or (g % 30 == 17 and v % 3 == 0)))


def actual(u, v, g, m):
    """First nonunit label after the initial step, through index 19."""
    x, y = 2*m*u-1, 2*m*v-1
    if not (x > y > 0 and gcd(x, y) == g):
        return None
    x, y = y, g+(x+y)//g
    for k in range(19):
        if x >= y:
            return None
        h = gcd(x, y)
        if h != 1:
            return k, h
        x, y = y, x+y+1
    return None


def factors(n):
    n = abs(n)
    if n == 0:
        raise ArithmeticError("zero determinant")
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        yield n


def reverse(i):
    x, y = 1, 1
    for _ in range(i):
        x, y = y-x, x
    return x, y


def progression(u, v, g, k):
    """Construct m = start + step*j with exact terminal gcd 5.

    Only called when the inequality on the slope permits unbounded scales.
    For efficiency use the first k+1 offsets and one power of each prime
    other than 5. At 5 keep the residue modulo 25.
    """
    if not (eligible(u, v, g) and g*v < u+v and k in FIVE):
        raise ValueError("the progression theorem does not apply")
    q = (u-v)//g
    m0 = pow(2*v, -1, g)
    n0 = (2*m0*v-1)//g
    X, Y = g*n0+1, g+2*n0+2*m0*q+1
    A, B = g*v, u+v
    C = (g-1)*(g+2)
    if A*Y-B*X != v*C:
        raise ArithmeticError("wrong shifted line")
    targets = [reverse(i) for i in range(k+1)]
    primes = {3,5} | set(factors(q))
    for x,y in targets:
        primes.update(factors(A*y-B*x-v*C))

    def allowed(t, p):
        if q % p == 0 and (n0+2*v*t) % p == 0:
            return False
        x, y = X+2*A*t, Y+2*B*t
        if p == 3:
            return x % 3 == y % 3 == 0
        if p == 5:
            a,b = targets[-1]
            return ((x-a) % 5 == (y-b) % 5 == 0
                    and ((x-a) % 25 != 0 or (y-b) % 25 != 0))
        return (x*x+x*y-y*y) % p not in (1, p-1)

    base, step = 0, 1
    for p in sorted(primes-{2}):
        modulus = 25 if p == 5 else p
        # For p>=7 at most five classes are forbidden.
        bound = 6 if p >= 7 else modulus
        r = next(t for t in range(bound) if allowed(t,p))
        base += step*((r-base)*pow(step, -1, modulus) % modulus)
        step *= modulus
    if not all(allowed(base,p) for p in primes-{2}):
        raise ArithmeticError("CRT mismatch")
    start, stride = m0+g*base, g*step
    if actual(u,v,g,start) != (k,5):
        raise ArithmeticError("bad first witness")
    return start, stride


def classify(u, v, g, H, exact=False, construct=False):
    """Decide whether exactly five distinct lengths occur."""
    if not (u > v > 0 and gcd(u,v) == 1 and g > 0 and g % 2 == 1 and H > 1):
        raise ValueError("require coprime u>v>=1, odd g>=1 and H>1")
    if H != 5 or not eligible(u,v,g):
        return dict(five=False, reason="necessary conditions fail")
    delta = g*v-u-v
    # For an eligible ray, gcd(g*v, u+v) = 1 and g*v >= 7.
    if delta == 0:
        raise ArithmeticError("eligible ray cannot have equal direction coordinates")
    if delta < 0:
        result = dict(five=True, lengths=FIVE, unbounded=True)
        if construct:
            result["exact_progressions_start_step"] = {
                k:progression(u,v,g,k) for k in FIVE}
        return result
    maximum = ((g-1)*(g+2)//2-1)//delta
    first = pow(2*v, -1, g)
    witnesses = {}
    for m in range(first, maximum+1, g):
        hit = actual(u,v,g,m)
        if hit is None:
            continue
        k,h = hit
        if k in FIVE and (h == 5 if exact else h % 5 == 0):
            witnesses.setdefault(k, (m,h))
    return dict(five=len(witnesses)==5, maximum_scale=maximum,
                witnesses_scale_gcd=witnesses, unbounded=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("u","v","g","H"):
        parser.add_argument(name, type=int)
    parser.add_argument("--exact", action="store_true", help="require terminal gcd equal to H")
    parser.add_argument("--construct", action="store_true", help="also produce progressions when unbounded")
    try:
        print(json.dumps(classify(**vars(parser.parse_args())), indent=2))
    except ValueError as exc:
        parser.error(str(exc))

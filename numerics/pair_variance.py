"""Second-order test of the Hardy-Littlewood model for prime pairs.

For even h let  Y_h = sum_{n <= x} Lambda(n) Lambda(n+h) - S(h) x.   Three predictions for
E_h[ Y_h^2 / (S(h) x) ]:
   independent (Cramer/Poisson) model :  log x log h
   with singular-series correlations  :  log x log h - c log^2 x ,  c = 1/2  (derived in HYPOTHESES.md)
   Goldston-Montgomery-like guess     :  c = 1
"""
import math, sys, numpy as np
from ritz3 import sieve

def lam_array(n):
    lam = np.zeros(n + 1)
    for p in sieve(n):
        p = int(p); q = p; lp = math.log(p)
        while q <= n:
            lam[q] = lp; q *= p
    return lam

def main(x=200_000, nh=1500):
    pr = sieve(3_000_000)
    C2 = float(np.prod(1 - 1 / (pr[1:].astype(float) - 1) ** 2))
    def S(h):
        v = 2 * C2; m = h
        while m % 2 == 0: m //= 2
        p = 3
        while p * p <= m:
            if m % p == 0:
                v *= (p - 1) / (p - 2)
                while m % p == 0: m //= p
            p += 2
        if m > 1: v *= (m - 1) / (m - 2)
        return v
    for ratio in (1, 8, 64):
        H = ratio * x
        lam = lam_array(x + 2 * H + 10)
        a = lam[1:x + 1]
        hs = (H + 2 * np.arange(nh) * max(1, H // (2 * nh))).astype(np.int64)
        hs = hs + (hs % 2)
        vals = []
        for h in hs:
            h = int(h)
            Y = float(a @ lam[1 + h:x + 1 + h]) - S(h) * x
            vals.append(Y * Y / (S(h) * x))
        m = float(np.mean(vals)); se = float(np.std(vals) / math.sqrt(len(vals)))
        lx = math.log(x) - 1; lh = math.log(1.5 * H)          # mean of log n over n <= x is log x - 1
        print(f"x={x}, h ~ {ratio}x :  measured {m:7.1f} +- {se:4.1f}   | independent {lx*lh:6.1f}"
              f"   c=1/2: {lx*lh - 0.5*lx*lx:6.1f}   c=1: {lx*lh - lx*lx:6.1f}", flush=True)

if __name__ == "__main__":
    main(*(int(t) for t in sys.argv[1:]))

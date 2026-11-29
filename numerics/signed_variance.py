"""Direct test, on prime data, of the variance of the signed sums that build the dominant block:
     X_h = sum_{n <= x, n odd} Lambda(n) [ Lambda(h+n) - Lambda(h-n) ],     h = k N  (N a power of two).
Predictions for  E_k[ X_h^2 ] / (2 S(h) x):
   independent primes :  (log x - 1) log h                      (minus a bounded term)
   Hardy-Littlewood   :  the same minus  c (log^2 x - 2 log x + 2) + b (log x - 1) + c0,
                         with (c, b, c0) = (0.477, 3.82, 2.14) from singular_deficit.py  (c -> 1/2).
"""
import math, sys, numpy as np
from ritz3 import sieve

def main(N=65536, K=1200, xs=(3000, 30000)):
    top = (K + 1) * N + 10
    lam = np.zeros(top + 1)
    pr = sieve(top)
    for p in pr[pr < 4000]:                      # prime powers of small primes
        p = int(p); q = p * p
        while q <= top: lam[q] = math.log(p); q *= p
    lam[pr] = np.log(pr.astype(float))
    C2 = float(np.prod(1 - 1 / (sieve(3_000_000)[1:].astype(float) - 1) ** 2))
    def Srel(k):
        w = 1.0; m = k; p = 3
        while m % 2 == 0: m //= 2
        while p * p <= m:
            if m % p == 0:
                w *= (p - 1) / (p - 2)
                while m % p == 0: m //= p
            p += 2
        if m > 1: w *= (m - 1) / (m - 2)
        return w
    for x in xs:
        a = lam[1:x + 1].copy(); a[1::2] = 0.0   # n odd only (index 0 <-> n=1)
        vals = []; lh = []
        for k in range(max(2, K // 3), K + 1):
            h = k * N
            X = float(a @ (lam[h + 1:h + x + 1] - lam[h - 1:h - x - 1:-1]))
            vals.append(X * X / (2 * 2 * C2 * Srel(k) * x)); lh.append(math.log(h))
        m = float(np.mean(vals)); se = float(np.std(vals) / math.sqrt(len(vals))); Lh = float(np.mean(lh)); lx = math.log(x)
        indep = (lx - 1) * Lh
        hl = indep - (0.477 * (lx * lx - 2 * lx + 2) + 3.82 * (lx - 1) + 2.14)
        print(f"N={N}, x={x:>6}, {len(vals)} shifts h=kN:  measured {m:7.1f} +- {se:4.1f}   independent {indep:6.1f}   Hardy-Littlewood {hl:6.1f}", flush=True)

if __name__ == "__main__":
    main()

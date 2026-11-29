"""Sums of Hardy-Littlewood singular series for the two 4-tuple patterns behind Var(T_N).

  rho_pp(d) = S(n, n+d, n+h, n+h+d)      (two large primes on the same side:  h+n, h+n')
  rho_pm(d) = S(n, n+d, n+h, h-n-d)      (opposite sides:                      h+n, h-n')

Both have mean S(h)^2 over d.  The off-diagonal part of the variance is governed by
  A(D) = sum_{0<|d|<=D} ( rho_pp(d) - rho_pm(d) ),
and the claim tested here is  A(D) = -S(h) * ( (1/2) log^2 D + b log D + c ).
"""
import math, sys, numpy as np
from ritz3 import sieve

def run(h=1024, D=1_000_000):
    assert h & (h - 1) == 0, "h must be a power of two in this script"
    P = D + 2 * h + 10
    pr = sieve(P)
    C2 = float(np.prod(1 - 1 / (pr[1:].astype(float) - 1) ** 2)); Sh = 2 * C2
    ds = np.concatenate([np.arange(-D, 0), np.arange(1, D + 1)])       # index i <-> d
    idx0 = D                                                            # position of d = 0 if it were present
    def pos(d): return d + D if d < 0 else d + D - 1
    res = {}
    for name in ("pp", "pm"):
        lr = np.zeros(2 * D)                                            # log rho, generic value first
        # p = 2 : d must be even; factor (1 - 1/2)/(1/2)^4 = 8
        lr[(ds % 2) != 0] = -np.inf
        lr[(ds % 2) == 0] = math.log(8.0)
        # p = 3 : count residues directly
        r = ds % 3; hh = h % 3
        if name == "pp": sets = [{0, (-d) % 3, (-hh) % 3, (-hh - d) % 3} for d in range(3)]
        else:            sets = [{0, (-d) % 3, (-hh) % 3, (hh - d) % 3} for d in range(3)]
        nu3 = np.array([len(s) for s in sets])[r]
        with np.errstate(divide="ignore"):
            lr += np.log(np.maximum(1 - nu3 / 3, 0.0)) - 4 * math.log(1 - 1 / 3)
        # p >= 5 : generic nu = 4, corrected on the special classes
        ps = pr[2:].astype(float)
        lr += float(np.sum(np.log(1 - 4 / ps) - 4 * np.log(1 - 1 / ps)))
        for p in pr[2:]:
            p = int(p); g = math.log(1 - 4 / p)
            c2 = math.log(1 - 2 / p) - g; c3 = math.log(1 - 3 / p) - g
            if name == "pp": special = [(0, c2), (h % p, c3), ((-h) % p, c3)]
            else:            special = [(h % p, c2), (0, c3), ((2 * h) % p, c3)]
            for cls, corr in special:
                first = (cls - (-D)) % p                                 # offset of first d >= -D with d = cls mod p
                dvals = np.arange(-D + first, D + 1, p)
                dvals = dvals[dvals != 0]
                ii = np.where(dvals < 0, dvals + D, dvals + D - 1)
                lr[ii] += corr
        res[name] = np.exp(lr)
    pp, pm = res["pp"], res["pm"]
    absd = np.abs(ds); order = np.argsort(absd, kind="stable")
    print(f"h = {h}, S(h) = {Sh:.6f}, S(h)^2 = {Sh*Sh:.6f};  mean rho_pp = {pp.mean():.6f}, mean rho_pm = {pm.mean():.6f}")
    cum_pp = np.cumsum((pp - Sh * Sh)[order]); cum_pm = np.cumsum((pm - Sh * Sh)[order]); cum = np.cumsum((pp - pm)[order])
    absd_sorted = absd[order]
    Ds = [10 ** k for k in range(2, int(math.log10(D)) + 1)] + ([D] if D not in [10 ** k for k in range(2, 8)] else [])
    rows = []
    print("        D   sum(rho_pp - S^2)/S   sum(rho_pm - S^2)/S   A(D)/S      -(1/2)log^2 D")
    for Dc in Ds:
        i = int(np.searchsorted(absd_sorted, Dc, side="right")) - 1
        rows.append((math.log(Dc), cum[i] / Sh))
        print(f"{Dc:>9}   {cum_pp[i]/Sh:12.3f}        {cum_pm[i]/Sh:12.3f}     {cum[i]/Sh:9.3f}     {-0.5*math.log(Dc)**2:9.3f}")
    # smooth fit of A(D)/S on a log grid (average over D in [D/2, D] to damp oscillation)
    xs, ys = [], []
    for e in np.linspace(math.log(200), math.log(D), 40):
        Dc = int(math.exp(e)); i1 = int(np.searchsorted(absd_sorted, Dc, side="right")) - 1
        i0 = int(np.searchsorted(absd_sorted, Dc // 2, side="right")) - 1
        xs.append(math.log(0.75 * Dc)); ys.append(float(np.mean(cum[i0:i1 + 1])) / Sh)
    co = np.polyfit(xs, ys, 2)
    print(f"quadratic fit  A(D)/S(h) ~ {co[0]:+.4f} log^2 D {co[1]:+.4f} log D {co[2]:+.4f}    (claim: leading coefficient -1/2)")
    return co

if __name__ == "__main__":
    a = [int(t) for t in sys.argv[1:]]
    run(*a)

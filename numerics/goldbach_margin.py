"""The one inequality left unproved, looked at numerically for the standard weight of StdWeight.lean.

phi_0 is Mathlib's smooth bump centred at 1/2 with inner radius 1/12 and outer radius 1/6:
    phi_0(u) = smoothTransition( (1/6 - |u - 1/2|) / (1/12) ),
    smoothTransition(t) = e(t) / (e(t) + e(1-t)),   e(t) = exp(-1/t) for t > 0, else 0.
The hypothesis of goldbach_of_pairForm_le_stdWeight is equivalent to G(N) >= eps * S(N) for some
fixed eps > 0 and all large even N; the Hardy-Littlewood prediction is G(N) ~ c_phi S(N).
This script prints c_phi, Q_phi and the range of G(N) / (c_phi S(N)) over sampled even N.
"""
import math, sys, numpy as np
from scipy import integrate
from ritz3 import sieve

def e(t): return np.where(t > 0, np.exp(-1 / np.maximum(t, 1e-300)), 0.0)
def smooth_transition(t): return e(t) / (e(t) + e(1 - t))
def phi0(u): return smooth_transition((1 / 6 - np.abs(u - 0.5)) * 12)

def main(lo=22028, hi=400000, step=38):
    us = np.linspace(1 / 3, 2 / 3, 400001); du = us[1] - us[0]
    ph = phi0(us); dph = np.gradient(ph, du)
    cphi = float(np.sum(ph ** 2) * du)
    Qphi = math.exp(2) / (2 * math.pi) * float(np.sum((ph / 2 - us * dph) ** 2) * du)
    print(f"c_phi = {cphi:.6f},  Q_phi = {Qphi:.4f},  admissible kappa < c_phi/Q_phi = {cphi/Qphi:.5f}")
    lam = np.zeros(hi + 1); pr = sieve(hi)
    for p in pr:
        p = int(p); q = p; lp = math.log(p)
        while q <= hi: lam[q] = lp; q *= p
    C2 = float(np.prod(1 - 1 / (sieve(3_000_000)[1:].astype(float) - 1) ** 2))
    def S(N):
        v = 2 * C2; m = N; fs = []
        while m % 2 == 0: m //= 2
        p = 3
        while p * p <= m:
            if m % p == 0:
                fs.append(p); v *= (p - 1) / (p - 2)
                while m % p == 0: m //= p
            p += 2
        if m > 1: fs.append(m); v *= (m - 1) / (m - 2)
        return v, fs
    ratios = []
    for N in range(lo, hi + 1, step):
        n = np.arange(N // 3, 2 * N // 3 + 1)
        w = phi0(n / N); SN, fs = S(N)
        cop = np.ones(len(n), dtype=bool)
        for p in fs: cop &= (n % p != 0)            # (n,N)=1; then (N-n,N)=1 as well
        G = float(np.sum((lam[n] * lam[N - n] * w * w[::-1])[cop])) / N
        ratios.append((G / (cphi * SN), N))
    r = np.array([x[0] for x in ratios])
    print(f"{len(r)} even N in [{lo}, {hi}]:  G(N)/(c_phi S(N))  min {r.min():.4f} (N={ratios[int(r.argmin())][1]}),"
          f"  max {r.max():.4f} (N={ratios[int(r.argmax())][1]}),  mean {r.mean():.4f},  sd {r.std():.4f}")

if __name__ == "__main__":
    main(*(int(a) for a in sys.argv[1:]))

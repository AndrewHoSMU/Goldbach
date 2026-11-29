# Independent slow re-computation of single matrix entries (different code path) to validate ritz2.
import sys, math, numpy as np
from scipy import integrate
sys.path.insert(0, sys.argv[1]); import ritz2
N = int(sys.argv[2]); hi = int(sys.argv[3])
R = ritz2.run(N, hi=hi, r=0.05, M=1001, verbose=False)
edges, nA, PD, K, SN = R["edges"], R["nA"], R["PD"], R["K"], R["S"]
a, b = edges[:-1], edges[1:]
def Phi(i, x): return x*(1/max(x, a[i]) - 1/b[i]) if x < b[i] else 0.0
def phi(i, x): return Phi(i, x)/math.sqrt(x) if x > 0 else 0.0
# prime powers by trial sieve (pure python)
tmax = hi*N
sv = bytearray([1])*(tmax+1); sv[0:2] = b"\0\0"
for i in range(2, int(tmax**.5)+1):
    if sv[i]: sv[i*i::i] = bytearray(len(sv[i*i::i]))
lam = {}
for p in range(2, tmax+1):
    if sv[p] and N % p:
        q = p
        while q <= tmax: lam[q] = math.log(p); q *= p
def S_ratio(k):
    w = 1.0; m = k; p = 2
    while p*p <= m:
        if m % p == 0:
            if p > 2 and N % p: w *= (p-1)/(p-2)
            while m % p == 0: m //= p
        p += 1
    if m > 2 and N % m: w *= (m-1)/(m-2)
    return w
def entry(i, j):
    # arithmetic: sum_{n != m} L(n)L(m)Phi_i(n)Phi_j(m)/sqrt(nm) [1_{n=m (N)} - 1_{n=-m (N)}]
    byres = {}
    for m, l in lam.items():
        v = l*Phi(j, m)/math.sqrt(m)
        if v: byres.setdefault(m % N, []).append((m, v))
    pd = 0.0
    for n, l in lam.items():
        u = l*Phi(i, n)/math.sqrt(n)
        if not u: continue
        for m, v in byres.get(n % N, []):
            if m != n: pd += u*v
        for m, v in byres.get((-n) % N, []): pd -= u*v
    # model: S(N) sum_k w_k [ C_ij(kN) + C_ji(kN) - J_ij(kN) ]
    kk = 0.0
    for k in range(1, 2*hi+1):
        h = k*N
        pts = sorted(set([0, a[i], b[i]] + [t for t in (a[j]-h, b[j]-h, h-a[j], h-b[j], a[j]+h, b[j]+h, a[i]-h, b[i]-h, h-a[i], h-b[i]) if t > 0]))
        f = lambda x: phi(i, x)*phi(j, x+h) + phi(j, x)*phi(i, x+h) - (phi(i, x)*phi(j, h-x) if x < h else 0.0)
        up = max(b[i], b[j])
        pts = [t for t in pts if t < up] + [up]
        val = sum(integrate.quad(f, lo, hi_, limit=200, epsabs=1e-13, epsrel=1e-10)[0] for lo, hi_ in zip(pts[:-1], pts[1:]) if hi_ > lo)
        kk += S_ratio(k)*val
    return pd, SN*kk
rng = np.random.default_rng(1)
nb = len(a)
pairs = [(int(rng.integers(40, nA)), int(rng.integers(nA+60, nb))) for _ in range(3)] + [(int(rng.integers(nA, nb)), int(rng.integers(nA, nb))) for _ in range(2)] + [(nA+90, nA+90)]
for i, j in pairs:
    pd, kk = entry(i, j)
    print(f"cells t~{a[i]:.3g} x t~{a[j]:.3g}:  P-D brute {pd:+.6e} vs {PD[i,j]:+.6e} |  K brute {kk:+.6e} vs {K[i,j]:+.6e}")

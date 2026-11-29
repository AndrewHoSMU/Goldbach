"""Continuum version of model.py, usable for astronomically large N.

Everything is written in the scale-free variables  L = log N,  u = log x  (small side, 1 <= x <= N/2)
and  tau = log(y/N)  (large side), so N itself never has to be represented.  The class of N is
described by the set `odd` of odd primes dividing N (e.g. () for powers of two, (3,) for 3*2^j).

Model (see model.py):  E||AB||^2 = sup_g  sum_{k,+-} int_1^{N/2} w(x) v_k(y) g(y)^2 / y dx / ||g||^2,
   y = kN +- x,   w(x) dx  <->  sum_n Lambda(n)^2/n G_A(n,n),   v_k(y) = S(kN) (log y - S(kN)).
For k <= K0 the sum over k is exact; beyond K0 it is replaced by an integral with the mean values
of S(kN) and S(kN)^2.  Small n <= x0 are exact prime powers, larger n a log-quadrature.
"""
import sys, math, numpy as np
from scipy import linalg
from ritz3 import sieve

BETA = 0.125
_PR = sieve(2_000_000)
C2 = float(np.prod(1 - 1 / (_PR[1:].astype(float) - 1) ** 2))


def class_consts(odd):
    S = 2 * C2 * math.prod((p - 1) / (p - 2) for p in odd)
    P1 = P2 = 1.0
    for p in _PR[1:]:
        p = int(p)
        if p in odd: continue
        P1 *= 1 + 1 / (p * (p - 2))
        P2 *= 1 + (2 * p - 3) / (p * (p - 2) ** 2)
    return S, P1, P2


def run(L, odd=(), r=0.1, K0=300, x0=20000, tau_max=None, nu=600, verbose=True, hl=None):
    """hl = None: independent primes.  hl = (c, b): Hardy-Littlewood correlations, i.e. the variance
    per unit weight is S (log y - c log x - b) instead of S log y  (c = 1/2 in the limit; see
    singular_deficit.py and signed_variance.py)."""
    hc, hb = hl if hl else (0.0, 0.0)
    alpha = 1 / L
    S, P1, P2 = class_consts(odd)
    if tau_max is None: tau_max = max(12.0, 14 * math.sqrt(L))
    tau_max = min(tau_max, 5000.0)
    # ---- weights and kernels in log variables
    def invW(logt):                       # 1/W(t) = t^-2alpha + t^-2beta
        return np.exp(-2 * alpha * logt) + np.exp(-2 * BETA * logt)
    logNh = L - math.log(2)
    def GA(u):                            # reproducing kernel of the A-space at x = e^u
        full = math.pi * (np.exp(-2 * alpha * u) / (1 + alpha) + np.exp(-2 * BETA * u) / (1 + BETA))
        cut = 2 * math.pi * np.exp(2 * (u - logNh)) * (
            math.exp(-2 * alpha * logNh) / (2 + 2 * alpha) + math.exp(-2 * BETA * logNh) / (2 + 2 * BETA))
        return np.maximum(full - cut, 0.0)
    # ---- B cells in tau: step r up to tau = 8, then cells growing by 3% each (keeps the grid small)
    ed = list(np.arange(-math.log(2), min(8.0, tau_max) + 1e-9, r))
    step = r
    while ed[-1] < tau_max:
        step *= 1.03; ed.append(ed[-1] + step)
    ed = np.array(ed); nB = len(ed) - 1; ta, tb = ed[:-1], ed[1:]
    # gram_j = (1/2pi) int W dtau
    gram = np.empty(nB)
    for j in range(nB):
        tt = np.linspace(ta[j], tb[j], 41)
        gram[j] = np.trapezoid(1 / invW(L + tt), tt) / (2 * math.pi)
    def Phi(tau):                         # (nB, len(tau)):  y (1/max(y,a) - 1/b)  for y < b
        t = tau[None, :]
        return np.where(t < tb[:, None], np.exp(t - np.maximum(t, ta[:, None])) - np.exp(t - tb[:, None]), 0.0)
    # ---- small-side points: (u_i, weight_i, prime_i or 0)
    us, ws, ps = [], [], []
    xcut = min(x0, math.exp(min(logNh, 700)))
    for p in _PR[1:]:
        p = int(p)
        if p >= xcut: break
        if p in odd: continue
        q = p
        while q < xcut:
            us.append(math.log(q)); ws.append(math.log(p) ** 2 / q); ps.append(p); q *= p
    us = np.array(us); ws = np.array(ws); ps = np.array(ps, dtype=np.int64)
    if logNh > math.log(xcut) + 1e-9:
        uq = np.linspace(math.log(xcut), logNh, nu)
        wq = np.gradient(uq) * uq                   # du * log x     (sum Lambda^2/n -> int log x dx/x)
        wq[0] *= 0.5; wq[-1] *= 0.5
        us = np.concatenate([us, uq]); ws = np.concatenate([ws, wq]); ps = np.concatenate([ps, np.zeros(nu, dtype=np.int64)])
    ws = ws * GA(us)
    I_N = ws.sum()
    local = np.where(ps > 0, (ps - 1.0) / np.maximum(ps - 2.0, 1.0), 1.0)
    def wk(k):
        w = 1.0; m = k; p = 3
        while m % 2 == 0: m //= 2
        while p * p <= m:
            if m % p == 0:
                if p not in odd: w *= (p - 1) / (p - 2)
                while m % p == 0: m //= p
            p += 2
        if m > 1 and m not in odd: w *= (m - 1) / (m - 2)
        return w
    M = np.zeros((nB, nB))
    xr = np.exp(us - L)                              # x / N
    Kex = K0 if tau_max > math.log(K0) else int(math.exp(tau_max))
    for k in range(1, Kex + 1):
        Sk = S * wk(k)
        s = np.where((ps > 0) & (k % np.maximum(ps, 1) == 0), 0.0, Sk * local)
        for sg in (+1, -1):
            yr = k + sg * xr                         # y / N
            tau = np.log(yr)
            v = np.clip(s * (L + tau - s - hc * us - hb), 0.0, None)
            ok = tau <= tau_max
            ph = Phi(tau[ok])
            M += (ph * (ws * v / yr)[ok][None, :]) @ ph.T
    t0 = math.log(Kex + 0.5)
    if t0 < tau_max:                                 # continuum in k beyond Kex: 8 midpoints per cell
        tq, wt = [], []
        for j in range(nB):
            lo, hi_ = max(ta[j], t0), tb[j]
            if hi_ <= lo: continue
            h = (hi_ - lo) / 8
            tq.extend(lo + h * (np.arange(8) + 0.5)); wt.extend([h] * 8)
        tq = np.array(tq); wt = np.array(wt)
        J_N = float((ws * us).sum())                 # sum of weights times log x
        v = np.clip(S * P1 * ((L + tq - hb) * I_N - hc * J_N) - S * S * P2 * I_N, 0.0, None)
        ph = Phi(tq)
        M += (ph * (2 * v * wt)[None, :]) @ ph.T
    Sg = 1 / np.sqrt(gram); Mn = M * Sg[:, None] * Sg[None, :]
    lam = linalg.eigvalsh(Mn)[-1]                    # this is N * E||AB||^2
    ratio = math.sqrt(lam / (S * L ** 3))
    # limit: C_*^2 = 4 pi^2 e^-2 P1 * int_0^1 theta (1 - c theta) e^(-2 theta) dtheta
    i1 = (1 - 3 * math.exp(-2)) / 4; i2 = i1 - math.exp(-2) / 2
    cstar = math.sqrt(4 * math.pi ** 2 * math.exp(-2) * P1 * (i1 - hc * i2))
    if verbose:
        print(f"log N = {L:9.2f} (N ~ 10^{L/math.log(10):.1f})  odd primes of N {odd}, hl={hl}:  "
              f"model ||AB||/delta_N = {ratio:.4f}   limit C_* = {cstar:.4f}", flush=True)
    return ratio, cstar


if __name__ == "__main__":
    odd = ()
    Ls = []
    for s in sys.argv[1:]:
        if s.startswith("odd="): odd = tuple(int(t) for t in s[4:].split(",") if t)
        else: Ls.append(float(s))
    for L in Ls: run(L, odd)

"""Rayleigh-Ritz lower bound for ||T_N|| from prime data only, basis covering t in [2, hi*N].
Basis: V_i = indicator of a log-spaced cell [a_i,b_i); Phi_i(u)=u(1/max(u,a_i)-1/b_i) for u<b_i.
Group A: cells inside [2, N/2] (form vanishes on A x A);  group B: cells inside [N/2, hi*N].
"""
import sys, math, numpy as np
from scipy import integrate, linalg

def sieve(n):
    s = np.ones(n+1, dtype=bool); s[:2] = False
    for i in range(2, int(n**.5)+1):
        if s[i]: s[i*i::i] = False
    return np.flatnonzero(s)

_C2 = None
def singular(N):
    global _C2
    if _C2 is None: _C2 = np.prod(1-1/(sieve(3_000_000)[1:].astype(float)-1)**2)
    pN = [int(p) for p in sieve(int(N**.5)+2) if N % p == 0]; m = N
    for p in pN:
        while m % p == 0: m //= p
    if m > 1: pN.append(m)
    return 2*_C2*np.prod([(p-1)/(p-2) for p in pN if p > 2]), pN

def run(N, hi=64, r=0.035, M=3003, dxA=0.25, verbose=True, c=1.0):
    tmax = hi*N; alpha = c/math.log(N); beta = 0.125
    SN, pN = singular(N); delta = math.sqrt(SN/N)*math.log(N)**1.5
    pr = sieve(int(tmax)+1); cop = pr[(N % pr) != 0]
    ns, lam = [], []
    for k in range(1, int(math.log2(tmax))+1):
        q = cop[cop.astype(float)**k <= tmax]
        if len(q) == 0: break
        ns.append(q.astype(np.int64)**k); lam.append(np.log(q.astype(float)))
    ns = np.concatenate(ns); lam = np.concatenate(lam)
    nA = max(1, round(math.log(N/4)/r)); nB = max(1, round(math.log(2*hi)/r))
    edges = np.concatenate([np.exp(np.linspace(math.log(2), math.log(N/2), nA+1))[:-1],
                            np.exp(np.linspace(math.log(N/2), math.log(tmax), nB+1))])
    a, b = edges[:-1], edges[1:]; nb = nA+nB
    def Phi(x, sl=slice(None)):
        x = x[None, :]; aa = a[sl][:, None]; bb = b[sl][:, None]
        return np.where(x < bb, x*(1/np.maximum(x, aa) - 1/bb), 0.0)
    # ---- arithmetic part P - D (exact sums over prime powers)
    A = np.zeros((N, nb)); Dm = np.zeros((nb, nb))
    for i0 in range(0, len(ns), 20000):
        x = ns[i0:i0+20000]
        coef = (Phi(x.astype(float))*(lam[i0:i0+20000]/np.sqrt(x))[None, :]).T
        np.add.at(A, x % N, coef); Dm += coef.T @ coef
    PD = A.T @ (A - A[(-np.arange(N)) % N]) - Dm
    del A
    # ---- model part K
    K = np.zeros((nb, nb)); B = slice(nA, nb); Aa = slice(0, nA)
    def wk(k):                      # S(kN)/S(N)
        w = 1.0; m = k; p = 3
        while m % 2 == 0: m //= 2
        while p*p <= m:
            if m % p == 0:
                if N % p: w *= (p-1)/(p-2)
                while m % p == 0: m //= p
            p += 2
        if m > 1 and N % m: w *= (m-1)/(m-2)
        return w
    # B x B: uniform grid + periodisation
    dx = N/M; npts = int(hi*M); x = (np.arange(npts)+0.5)*dx
    ph = Phi(x, B)/np.sqrt(x)[None, :]
    G0 = (ph @ ph.T)*dx; KBB = np.zeros((nB, nB))
    for d in range(1, int(2*hi)+1, 2):
        if math.gcd(d, N) != 1: continue
        g = 1.0; mm = d; ok = True
        for p in range(3, d+1, 2):
            if mm % p == 0:
                mm //= p
                if mm % p == 0: ok = False; break
                g /= (p-2)
        if not ok: continue
        per = d*M; reps = -(-npts//per)
        buf = np.zeros((nB, reps*per)); buf[:, :npts] = ph
        Pi = buf.reshape(nB, reps, per).sum(axis=1)
        KBB += g*((Pi @ (Pi - Pi[:, ::-1]).T)*dx - G0)
    K[B, B] = SN*KBB; del ph, buf, Pi
    # A x B: fine grid on [0, N/2]
    xa = (np.arange(int(N/2/dxA))+0.5)*dxA
    F = np.zeros((nB, len(xa)))
    for k in range(1, int(hi)+1):
        xp = k*N + xa; xm = k*N - xa
        F += wk(k)*(Phi(xp, B)/np.sqrt(xp)[None, :] - Phi(xm, B)/np.sqrt(xm)[None, :])
    phA = Phi(xa, Aa)/np.sqrt(xa)[None, :]
    KAB = SN*(phA @ F.T)*dxA
    K[Aa, B] = KAB; K[B, Aa] = KAB.T
    Mat = PD - K; Mat = (Mat+Mat.T)/2
    wfun = lambda t: 1/(t*(t**(-2*alpha)+t**(-2*beta)))
    gram = np.array([integrate.quad(wfun, a[i], b[i])[0] for i in range(nb)])/(2*math.pi)
    Sg = 1/np.sqrt(gram); Mn = Mat*Sg[:, None]*Sg[None, :]
    ev, evec = linalg.eigh(Mn)
    sAB = linalg.svdvals(Mn[Aa, B]); evBB = linalg.eigvalsh(Mn[B, B])
    nrm = max(-ev[0], ev[-1])
    if verbose:
        print(f"N={N} S(N)={SN:.4f} delta_N={delta:.5f} | {nA}+{nB} cells, t in [2,{hi}N], cell ratio e^{r}, M={M}, dxA={dxA}")
        print(f"  A-A block: max|entry| {np.abs(Mn[Aa,Aa]).max():.2e} (should be 0) | ||A-B block|| = {sAB[0]:.5f} | B-B block eig [{evBB[0]:.5f},{evBB[-1]:.5f}]")
        print(f"  full compression: min {ev[0]:.5f} max {ev[-1]:.5f}  =>  ||T_N|| >= {nrm:.5f} = {nrm/delta:.3f} * delta_N")
    return dict(PD=PD, K=K, gram=gram, N=N, S=SN, delta=delta, ev=ev, lower=nrm, ratio=nrm/delta, sAB=sAB[0], edges=edges, evec=evec*Sg[:, None], nA=nA)

if __name__ == "__main__":
    N = int(sys.argv[1]); kw = {}
    for s in sys.argv[2:]:
        k, v = s.split("="); kw[k] = int(v) if k in ("M", "hi") else float(v)
    run(N, **kw)

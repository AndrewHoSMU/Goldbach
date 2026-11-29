"""Memory-lean Rayleigh-Ritz lower bound for ||T_N|| / delta_N from prime data only (see ritz2.py)."""
import sys, math, time, numpy as np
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

def run(N, hi=256, r=0.05, M=1001, dxA=1.0, c=1.0, verbose=True):
    t0 = time.time()
    tmax = hi*N; alpha = c/math.log(N); beta = 0.125
    SN, pN = singular(N); delta = math.sqrt(SN/N)*math.log(N)**1.5
    pr = sieve(int(tmax)+1); cop = pr[(N % pr) != 0]; del pr
    ns, lam = [cop.astype(np.int64)], [np.log(cop.astype(float))]
    for k in range(2, int(math.log2(tmax))+1):
        q = cop[cop.astype(float)**k <= tmax*(1+1e-12)]
        if len(q) == 0: break
        ns.append(q.astype(np.int64)**k); lam.append(np.log(q.astype(float)))
    ns = np.concatenate(ns); lam = np.concatenate(lam); del cop
    ns_ok = ns <= tmax; ns = ns[ns_ok]; lam = lam[ns_ok]
    nA = max(1, round(math.log(N/4)/r)); nB = max(1, round(math.log(2*hi)/r))
    edges = np.concatenate([np.exp(np.linspace(math.log(2), math.log(N/2), nA+1))[:-1],
                            np.exp(np.linspace(math.log(N/2), math.log(tmax), nB+1))])
    a, b = edges[:-1], edges[1:]; nb = nA+nB
    def Phi(x, sl=slice(None)):
        x = x[None, :]; aa = a[sl][:, None]; bb = b[sl][:, None]
        return np.where(x < bb, x*(1/np.maximum(x, aa) - 1/bb), 0.0)
    # ---- arithmetic part: P = sum over classes {r,-r} of (odd part)^2 ; D = diagonal
    res = ns % N; neg = res > N//2
    cls = np.where(neg, N-res, res); sgn = np.where(neg, -1.0, 1.0)
    order = np.argsort(cls, kind="stable"); cls = cls[order]; ns = ns[order]; lam = lam[order]; sgn = sgn[order]
    Pm = np.zeros((nb, nb)); Dm = np.zeros((nb, nb))
    step = 20000; i0 = 0; L = len(ns)
    while i0 < L:
        i1 = min(L, i0+step)
        if i1 < L: i1 = int(np.searchsorted(cls, cls[i1-1], side="right"))
        x = ns[i0:i1]
        coef = (Phi(x.astype(float))*(lam[i0:i1]/np.sqrt(x))[None, :]).T
        Dm += coef.T @ coef
        cc = cls[i0:i1]; starts = np.flatnonzero(np.r_[True, cc[1:] != cc[:-1]])
        O = np.add.reduceat(coef*sgn[i0:i1, None], starts, axis=0)
        Pm += O.T @ O
        i0 = i1
    PD = Pm - Dm
    # ---- model part K
    K = np.zeros((nb, nb)); B = slice(nA, nb); Aa = slice(0, nA)
    def wk(k):
        w = 1.0; m = k; p = 3
        while m % 2 == 0: m //= 2
        while p*p <= m:
            if m % p == 0:
                if N % p: w *= (p-1)/(p-2)
                while m % p == 0: m //= p
            p += 2
        if m > 1 and N % m: w *= (m-1)/(m-2)
        return w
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
        if reps*per == npts: Pi = ph.reshape(nB, reps, per).sum(axis=1)
        else:
            Pi = ph[:, :(reps-1)*per].reshape(nB, reps-1, per).sum(axis=1) if reps > 1 else np.zeros((nB, per))
            tail = ph[:, (reps-1)*per:]; Pi[:, :tail.shape[1]] += tail
        KBB += g*((Pi @ (Pi - Pi[:, ::-1]).T)*dx - G0)
    K[B, B] = SN*KBB; del ph, Pi
    xa = (np.arange(int(N/2/dxA))+0.5)*dxA
    F = np.zeros((nB, len(xa)))
    for k in range(1, int(hi)+1):
        xp = k*N + xa; xm = k*N - xa
        F += wk(k)*(Phi(xp, B)/np.sqrt(xp)[None, :] - Phi(xm, B)/np.sqrt(xm)[None, :])
    KAB = np.zeros((nA, nB))
    for j0 in range(0, len(xa), 50000):
        xx = xa[j0:j0+50000]
        KAB += (Phi(xx, Aa)/np.sqrt(xx)[None, :]) @ F[:, j0:j0+50000].T
    KAB *= SN*dxA
    K[Aa, B] = KAB; K[B, Aa] = KAB.T
    Mat = PD - K; Mat = (Mat+Mat.T)/2
    wfun = lambda t: 1/(t*(t**(-2*alpha)+t**(-2*beta)))
    gram = np.array([integrate.quad(wfun, a[i], b[i])[0] for i in range(nb)])/(2*math.pi)
    Sg = 1/np.sqrt(gram); Mn = Mat*Sg[:, None]*Sg[None, :]
    ev = linalg.eigvalsh(Mn); sAB = linalg.svdvals(Mn[Aa, B])[0]; evBB = linalg.eigvalsh(Mn[B, B])
    nrm = max(-ev[0], ev[-1])
    if verbose:
        print(f"N={N:>9} S={SN:.3f} delta_N={delta:.5f} hi={hi} cells={nA}+{nB} | AB {sAB:.5f} BB [{evBB[0]:+.4f},{evBB[-1]:+.4f}] | eig [{ev[0]:+.5f},{ev[-1]:+.5f}] | ||T_N||/delta_N >= {nrm/delta:.3f}  ({time.time()-t0:.0f}s)", flush=True)
    return dict(N=N, S=SN, delta=delta, lower=nrm, ratio=nrm/delta, sAB=sAB, ev=ev,
                Mn=Mn, gram=gram, edges=edges, nA=nA)

if __name__ == "__main__":
    kw = {}; Ns = []
    for s in sys.argv[1:]:
        if "=" in s:
            k, v = s.split("="); kw[k] = int(v) if k in ("M", "hi") else float(v)
        else: Ns.append(int(s))
    for N in Ns: run(N, **kw)

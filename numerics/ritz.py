"""Rayleigh-Ritz lower bound for ||T_N|| using only prime data.

For a 'weight' V on (0,inf) (integer scale t), Phi(u)=u*int_u^inf V/t^2 dt (so V=Phi-u Phi'),
the paper's identities give   <T_N v_V, v_W> = (P-D)(Phi_V,Phi_W) - K(Phi_V,Phi_W)   with
  (P-D) = sum_{n!=m,(nm,N)=1} L(n)L(m)Phi_V(n)Phi_W(m)/sqrt(nm) [1_{n=m mod N} - 1_{n=-m mod N}]
  K     = sum_k S(kN) [C(kN)+C'(kN)-J(kN)]   (Hardy-Littlewood density model)
  <v_V,v_W> = (1/2pi) int V W /(t^-2a + t^-2b) dt/t,  a=1/log N, b=1/8.
Any finite-dimensional compression gives  max|eig| <= ||T_N||.
"""
import sys, math, numpy as np
from scipy import integrate, linalg

def sieve(n):
    s = np.ones(n+1, dtype=bool); s[:2] = False
    for i in range(2, int(n**.5)+1):
        if s[i]: s[i*i::i] = False
    return np.flatnonzero(s)

def run(N, lo=1/16, hi=64, nb=200, M=3003, verbose=True):
    tmax = hi*N; alpha = 1/math.log(N); beta = 0.125
    pr = sieve(int(tmax)+1)
    # singular series
    C2 = np.prod(1-1/(sieve(3_000_000)[1:].astype(float)-1)**2)
    pN = [p for p in sieve(int(N**.5)+2) if N % p == 0]
    m = N
    for p in pN:
        while m % p == 0: m //= p
    if m > 1: pN.append(m)
    SN = 2*C2*np.prod([(p-1)/(p-2) for p in pN if p > 2])
    phiN = N*np.prod([1-1/p for p in pN])
    delta = math.sqrt(SN/N)*math.log(N)**1.5
    # prime powers coprime to N
    ns, lam = [], []
    cop = pr[(N % pr) != 0]
    for k in range(1, int(math.log2(tmax))+1):
        q = cop[cop.astype(float)**k <= tmax]
        if len(q) == 0: break
        ns.append(q.astype(np.int64)**k); lam.append(np.log(q.astype(float)))
    ns = np.concatenate(ns); lam = np.concatenate(lam)
    edges = np.exp(np.linspace(math.log(lo*N), math.log(tmax), nb+1))
    a, b = edges[:-1], edges[1:]
    def Phi(x):               # (nb, len(x))
        x = x[None, :]
        return np.where(x < b[:, None], x*(1/np.maximum(x, a[:, None]) - 1/b[:, None]), 0.0)
    # ---- arithmetic part P - D
    A = np.zeros((N, nb)); Dm = np.zeros((nb, nb))
    for c in range(0, len(ns), 20000):
        x = ns[c:c+20000]
        coef = (Phi(x.astype(float))*(lam[c:c+20000]/np.sqrt(x))[None, :]).T   # (chunk, nb)
        np.add.at(A, x % N, coef)
        Dm += coef.T @ coef
    Aneg = A[(-np.arange(N)) % N]
    PD = A.T @ (A - Aneg) - Dm
    # ---- model part K
    dx = N/M; npts = int(hi*M); x = (np.arange(npts)+0.5)*dx
    ph = Phi(x)/np.sqrt(x)[None, :]
    G0 = (ph @ ph.T)*dx
    K = np.zeros((nb, nb)); dmax = int(2*hi)
    for d in range(1, dmax+1, 2):
        if math.gcd(d, N) != 1: continue
        g = 1.0; mm = d; ok = True
        for p in range(3, d+1, 2):
            if mm % p == 0:
                mm //= p
                if mm % p == 0: ok = False; break
                g /= (p-2)
        if not ok: continue
        per = d*M; reps = -(-npts//per)
        buf = np.zeros((nb, reps*per)); buf[:, :npts] = ph
        Pi = buf.reshape(nb, reps, per).sum(axis=1)
        K += g*((Pi @ (Pi - Pi[:, ::-1]).T)*dx - G0)
    K *= SN
    Mat = PD - K; Mat = (Mat+Mat.T)/2
    gram = np.array([integrate.quad(lambda t: 1/(t*(t**(-2*alpha)+t**(-2*beta))), a[i], b[i])[0] for i in range(nb)])/(2*math.pi)
    Sg = 1/np.sqrt(gram)
    ev, evec = linalg.eigh(Mat*Sg[:, None]*Sg[None, :])
    evPD = linalg.eigvalsh(PD*Sg[:, None]*Sg[None, :]); evK = linalg.eigvalsh(((K+K.T)/2)*Sg[:, None]*Sg[None, :])
    if verbose:
        print(f"N={N} S(N)={SN:.4f} delta_N={delta:.5f}  basis={nb} cells on t/N in [{lo:.4g},{hi}], grid M={M}")
        print(f"  compression of P-D alone: eig range [{evPD[0]:.4f}, {evPD[-1]:.4f}];  of K alone: [{evK[0]:.4f}, {evK[-1]:.4f}]")
        print(f"  compression of T_N = P-D-K: min {ev[0]:.5f}  max {ev[-1]:.5f}   =>  ||T_N|| >= {max(-ev[0],ev[-1]):.5f} = {max(-ev[0],ev[-1])/delta:.3f} * delta_N")
    return dict(N=N, S=SN, delta=delta, ev=ev, evec=evec*Sg[:, None], edges=edges)

if __name__ == "__main__":
    N = int(sys.argv[1]); kw = {}
    for s in sys.argv[2:]:
        k, v = s.split("="); kw[k] = float(v) if k in ("lo", "hi") else int(v)
    run(N, **kw)

"""Goldbach quadratic form versus the operator-norm scale.

Weight: the Mathlib-style smooth bump phi0 centred at 1/2 with rIn = 1/12, rOut = 1/6
(support (1/3, 2/3), equal to 1 on [5/12, 7/12]).  Quantities (paper eqs. (1.3), (1.4), (2.37), (7.17)):

  c_phi = int phi0^2
  Q_N   = (1/2pi) int (Nu)^{2a} (phi0/2 - u phi0')^2 / (1 + (Nu)^{-2D}) du,  a = 1/log N, D = 1/8 - a
  G(N)  = (1/N) sum_{n+m=N, (nm,N)=1} Lambda(n) Lambda(m) phi0(n/N) phi0(m/N)
  r(N)  = c_phi S(N) - G(N)  = <T_N v_N, v_N>        (Thm 7.1, under GRH(N))
  rho(N)= r(N)/Q_N           = Rayleigh quotient of T_N at the Goldbach vector; |rho(N)| <= ||T_N||.

Compared with delta_N = sqrt(S(N)/N) (log N)^{3/2} (Hypothesis R's scale) and with the
sufficient bound c_phi S(N)/Q_N  (||T_N|| below it forces G(N) > 0).
"""
import sys, math, time, numpy as np
from scipy import integrate

C2 = 0.66016181584686957392781211001455577843262336028473  # twin-prime constant
RIN, ROUT, CEN = 1/12, 1/6, 0.5

def g(x):
    x = np.asarray(x, float); out = np.zeros_like(x); m = x > 0
    out[m] = np.exp(-1/x[m]); return out
def gp(x):
    x = np.asarray(x, float); out = np.zeros_like(x); m = x > 0
    out[m] = np.exp(-1/x[m])/x[m]**2; return out
def st(x):
    a, b = g(x), g(1-x); return a/(a+b)
def stp(x):
    a, b = g(x), g(1-x); ap, bp = gp(x), -gp(1-x)
    return (ap*(a+b) - a*(ap+bp))/(a+b)**2
def phi(u):
    u = np.asarray(u, float); return st((ROUT - np.abs(u-CEN))/(ROUT-RIN))
def dphi(u):
    u = np.asarray(u, float)
    return stp((ROUT - np.abs(u-CEN))/(ROUT-RIN)) * (-np.sign(u-CEN)/(ROUT-RIN))

def Vsq_over_u(u):            # |V(u)|^2 / u  with V = Phi - u Phi',  Phi = sqrt(u) phi
    return (phi(u)/2 - u*dphi(u))**2

c_phi = integrate.quad(lambda u: float(phi(u)**2), 1/3, 2/3, points=[5/12, 7/12], limit=200)[0]
intphi = integrate.quad(lambda u: float(phi(u)), 1/3, 2/3, points=[5/12, 7/12], limit=200)[0]
Vint = integrate.quad(lambda u: float(Vsq_over_u(u)), 1/3, 2/3, points=[5/12, 7/12], limit=200)[0]
Qinf = math.e**2/(2*math.pi)*Vint

def QN(N):
    a = 1/math.log(N); D = 1/8 - a
    f = lambda u: float((N*u)**(2*a) * Vsq_over_u(u) / (1 + (N*u)**(-2*D)))
    return integrate.quad(f, 1/3, 2/3, points=[5/12, 7/12], limit=200)[0]/(2*math.pi)

def sieve(nmax):
    s = np.ones(nmax+1, dtype=bool); s[:2] = False
    for i in range(2, int(nmax**.5)+1):
        if s[i]: s[i*i::i] = False
    pr = np.flatnonzero(s)
    lam = np.zeros(nmax+1); base = np.ones(nmax+1, dtype=np.int64)
    lam[pr] = np.log(pr); base[pr] = pr
    k = 2
    while 2**k <= nmax:
        q = pr[pr <= int(round(nmax**(1/k)))+1]; q = q[q.astype(float)**k <= nmax]
        pk = q.astype(np.int64)**k; lam[pk] = np.log(q); base[pk] = q; k += 1
    return lam, base

def singular(N):
    m = N; v = 2*C2; p = 3
    while m % 2 == 0: m //= 2
    while p*p <= m:
        if m % p == 0:
            v *= (p-1)/(p-2)
            while m % p == 0: m //= p
        p += 2
    if m > 1: v *= (m-1)/(m-2)
    return v

def Gval(N, lam, base):
    lo = N//3 + 1; hi = (2*N)//3
    n = np.arange(lo, hi+1); m = N - n
    w = lam[n]*lam[m]*phi(n/N)*phi(m/N)
    ok = (N % base[n] != 0) & (N % base[m] != 0)
    return float(np.sum(w[ok]))/N

def delta(N, S): return math.sqrt(S/N)*math.log(N)**1.5

if __name__ == "__main__":
    out = open(sys.argv[1], "w") if len(sys.argv) > 1 else sys.stdout
    P = lambda *a: (print(*a, file=out), out.flush())
    P(f"weight: Mathlib bump, centre 1/2, rIn=1/12, rOut=1/6")
    P(f"c_phi = {c_phi:.10f}   int phi = {intphi:.10f}   (int phi)^2/c_phi = {intphi**2/c_phi:.6f}")
    P(f"int |V|^2 du/u = {Vint:.10f}   Q_inf = e^2/(2pi) * that = {Qinf:.6f}   c_phi/Q_inf = {c_phi/Qinf:.6f}")
    NMAX = 2**24 + 20000
    t0 = time.time(); lam, base = sieve(NMAX); P(f"sieve to {NMAX}: {time.time()-t0:.1f}s")

    P("\n== powers of two ==")
    P(f"{'N':>9} {'S(N)':>6} {'G(N)':>9} {'c S':>9} {'r=cS-G':>10} {'Q_N':>7} {'rho=r/Q':>10} {'delta_N':>9} {'rho/delta':>9} {'cS/Q':>8} {'delta/(cS/Q)':>12}")
    ritz = {2**15: 1.181, 2**16: 1.405, 2**17: 0.982, 2**18: 1.054, 2**19: 1.179}
    for k in range(10, 25):
        N = 2**k; S = singular(N); G = Gval(N, lam, base); Q = QN(N); r = c_phi*S - G; rho = r/Q; d = delta(N, S)
        thr = c_phi*S/Q
        extra = f"   Ritz lower bound ||T_N||/delta >= {ritz[N]:.3f}" if N in ritz else ""
        P(f"{N:>9} {S:6.3f} {G:9.5f} {c_phi*S:9.5f} {r:+10.6f} {Q:7.4f} {rho:+10.6f} {d:9.6f} {rho/d:+9.4f} {thr:8.5f} {d/thr:12.4f}{extra}")

    P("\n== primorial-type N ==")
    for N in (30030, 60060, 90090, 510510, 1021020, 9699690):
        S = singular(N); G = Gval(N, lam, base); Q = QN(N); r = c_phi*S - G; rho = r/Q; d = delta(N, S)
        P(f"{N:>9} {S:6.3f} {G:9.5f} {c_phi*S:9.5f} {r:+10.6f} {Q:7.4f} {rho:+10.6f} {d:9.6f} {rho/d:+9.4f} {c_phi*S/Q:8.5f}")

    P("\n== windows of consecutive even N: statistics of rho(N)/delta_N and of G/(c S) ==")
    for X, L in ((10**4, 20000), (10**5, 20000), (10**6, 20000), (10**7, 6000), (2**24, 4000)):
        t0 = time.time()
        Ns = np.arange(X, X+L+1, 2); rows = []
        Qx = QN(X)  # Q_N varies by O(1/log N) across the window; use one value
        for N in Ns:
            S = singular(int(N)); G = Gval(int(N), lam, base); r = c_phi*S - G
            rows.append((N, S, G, r, r/Qx, delta(int(N), S)))
        A = np.array(rows); q = A[:, 4]/A[:, 5]; rel = A[:, 2]/(c_phi*A[:, 1])
        P(f"X={X:>9} ({len(Ns)} even N, Q_X={Qx:.4f}, {time.time()-t0:.0f}s): mean G/(cS)={rel.mean():.5f} sd={rel.std():.5f} min={rel.min():.4f}")
        P(f"    rho/delta: mean={q.mean():+.4f} rms={np.sqrt((q**2).mean()):.4f} max|.|={np.abs(q).max():.4f} "
          f"q50|.|={np.quantile(np.abs(q),.5):.4f} q90|.|={np.quantile(np.abs(q),.9):.4f} frac(|rho|>delta)={np.mean(np.abs(q)>1):.4f} "
          f"frac(|rho|>cS/Q)={np.mean(np.abs(A[:,4])>c_phi*A[:,1]/Qx):.4f}")
        np.savetxt(f"window_{X}.csv", A, delimiter=",", header="N,S,G,r,rho,delta", comments="")
    P("done")

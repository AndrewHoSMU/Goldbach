"""Goldbach for N = 30 in terms of zeros of the odd Dirichlet L-functions mod 30 (second version).

Weight: phi(u) = exp(-(log 2u)^2/(2 s^2)) on (1/3, 2/3), zero outside, s = 0.045 (numerically C^infty on the
support boundary: phi(2/3) ~ 1e-9, phi(1/3) ~ 1e-18).  Its Mellin weight Phi~(it) is ~ Gaussian with std 1/s, so
zeros up to height T = 130 suffice to ~1e-7.

Identities checked (all exact, weight-independent):
  (A) explicit formula   P_chi = -sum_rho N^{rho-1/2} Phi~(rho-1/2) + (trivial zeros) + (Euler factors)
  (B) Lemma 3.1          P(N) = (2/phi(N)) sum_{chi odd} |P_chi|^2 = D(N) - G(N)
  (C) Weil formula for the diagonal, which has NO prime terms because supp phi is within a factor 2:
        sum_gamma |Phi~(i gamma)|^2 = (1/2pi) int |Phi~(it)|^2 [log(q/pi) + Re psi(3/4 + it/2)] dt   (odd chi)
Then G(N) = [D(N) - Diag(N)] - Off(N) + (terms with the small corrections E_chi) is displayed.
"""
import mpmath as mp, time
mp.mp.dps = 18
N = 30; S_W = mp.mpf('0.045'); LO, HI = mp.mpf(1)/3, mp.mpf(2)/3

def phi(u):
    u = mp.mpf(u)
    return mp.exp(-(mp.log(2*u))**2/(2*S_W**2)) if LO < u < HI else mp.mpf(0)
def Phit(w):
    return mp.quad(lambda u: phi(u)*u**(w-mp.mpf(1)/2), [LO, mp.mpf(1)/2, HI])

def char_mod3(a):  a %= 3; return {0:0, 1:1, 2:-1}[a]
def char_mod5_quartic(a):  a %= 5; return {0:0, 1:1, 2:1j, 4:-1, 3:-1j}[a]
def char_mod5_quad(a):  a %= 5; return {0:0, 1:1, 2:-1, 4:1, 3:-1}[a]
prims = {
 "chi3   (q=3) ": (3,  lambda a: char_mod3(a)),
 "chi5   (q=5) ": (5,  lambda a: char_mod5_quartic(a)),
 "chi5bar(q=5) ": (5,  lambda a: complex(char_mod5_quartic(a)).conjugate()),
 "chi15  (q=15)": (15, lambda a: char_mod3(a)*char_mod5_quad(a)),
}
def lam(n):
    for p in range(2, n+1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return (mp.log(p), p) if m == 1 else (mp.mpf(0), 1)
    return (mp.mpf(0), 1)
def P_exact(ch):
    s = mp.mpc(0)
    for n in range(1, N+1):
        L, p = lam(n)
        if L and N % p: s += L*ch(n)*phi(mp.mpf(n)/N)
    return s/mp.sqrt(N)
D = sum(lam(n)[0]**2*phi(mp.mpf(n)/N)**2 for n in range(1, N+1) if lam(n)[0] and N % lam(n)[1])/N
G = sum(lam(n)[0]*lam(N-n)[0]*phi(mp.mpf(n)/N)*phi(mp.mpf(N-n)/N) for n in range(1, N) if lam(n)[0] and lam(N-n)[0] and N % lam(n)[1] and N % lam(N-n)[1])/N
c_phi = mp.quad(lambda u: phi(u)**2, [LO, mp.mpf(1)/2, HI])
print(f"N={N}, weight s={S_W}: c_phi={mp.nstr(c_phi,10)}  D(N)={mp.nstr(D,12)}  G(N)={mp.nstr(G,12)}  P=D-G={mp.nstr(D-G,12)}")
print("|Phi~(it)| at t =", [(t, mp.nstr(abs(Phit(1j*mp.mpf(t))), 3)) for t in (0, 30, 60, 90, 120, 130)], flush=True)

def Lfun(s, q, ch): return mp.dirichlet(s, [ch(a) for a in range(q)])
def completed(s, q, ch): return (mp.mpf(q)/mp.pi)**((s+1)/2)*mp.gamma((s+1)/2)*Lfun(s, q, ch)
def root_number(q, ch):
    tau = sum(ch(a)*mp.exp(2j*mp.pi*a/q) for a in range(q)); return tau/(1j*mp.sqrt(q))
def zeros(q, ch, T, step=mp.mpf('0.03')):
    se = mp.sqrt(root_number(q, ch)); Z = lambda t: completed(mp.mpf('0.5')+1j*t, q, ch)/se
    out = []; t = -T; prev = Z(t)
    assert abs(prev.imag) < 1e-8*max(1, abs(prev)), "Z not real"
    while t < T:
        t2 = t+step; cur = Z(t2)
        if prev.real*cur.real < 0:
            out.append(mp.findroot(lambda x: Z(x).real, (t, t2), solver='bisect', tol=1e-18))
        t, prev = t2, cur
    return out
def rvm_count(q, T):  # Riemann-von Mangoldt main term for |gamma| < T (both sides)
    return 2*(T/(2*mp.pi))*mp.log(q*T/(2*mp.pi*mp.e))

T = mp.mpf(130)
totient = 8
Ptot = mp.mpf(0); Diag = mp.mpf(0); Off = mp.mpf(0); Pzero = mp.mpf(0)
for name, (q, ch) in prims.items():
    t0 = time.time(); zs = zeros(q, ch, T)
    w = [Phit(1j*gm) for gm in zs]
    exact = P_exact(ch)
    triv = -sum(mp.mpf(N)**(-2*k-mp.mpf(3)/2)*Phit(-2*k-mp.mpf(3)/2) for k in range(0, 14))
    euler = mp.mpc(0)
    for p in (2, 3, 5):
        if q % p == 0: continue
        pj = p
        while pj <= N:
            euler -= mp.log(p)*ch(pj)*phi(mp.mpf(pj)/N)/mp.sqrt(N); pj *= p
    print(f"\n{name}: {len(zs)} zeros in |t|<{T} (Riemann-von Mangoldt main term {mp.nstr(rvm_count(q,T),4)}), {time.time()-t0:.0f}s")
    for Tc in (45, 90, 130):
        zsum = -sum(wi*mp.mpf(N)**(1j*gm) for gm, wi in zip(zs, w) if abs(gm) < Tc)
        print(f"   zeros |t|<{Tc:>3}: explicit formula = {mp.nstr(zsum+triv+euler, 10)}   exact P_chi = {mp.nstr(exact, 10)}   |diff| = {mp.nstr(abs(zsum+triv+euler-exact), 3)}")
    diag_chi = sum(abs(wi)**2 for wi in w)
    # zero density of an ODD character: (1/2pi)[log(q/pi) + Re psi(3/4 + it/2)]  (gamma factor Gamma((s+1)/2))
    arch = mp.quad(lambda t: abs(Phit(1j*t))**2*(mp.log(mp.mpf(q)/mp.pi) + mp.re(mp.digamma(mp.mpf(3)/4+1j*t/2))), [-140, -70, 0, 70, 140])/(2*mp.pi)
    print(f"   diagonal sum_gamma |Phi~(i gamma)|^2 = {mp.nstr(diag_chi, 10)}   archimedean integral (no prime terms) = {mp.nstr(arch, 10)}   |diff| = {mp.nstr(abs(diag_chi-arch),3)}")
    zsum = -sum(wi*mp.mpf(N)**(1j*gm) for gm, wi in zip(zs, w))
    Ptot += abs(exact)**2; Diag += diag_chi; Off += abs(zsum)**2 - diag_chi; Pzero += abs(zsum)**2
P = 2*Ptot/totient; Diag *= mp.mpf(2)/totient; Off *= mp.mpf(2)/totient; Pzero *= mp.mpf(2)/totient
print(f"\n(B) P(N) = {mp.nstr(P,12)}   D(N)-G(N) = {mp.nstr(D-G,12)}   |diff| = {mp.nstr(abs(P-(D-G)),3)}")
print(f"Diag(N) = {mp.nstr(Diag,8)}   Off(N) = {mp.nstr(Off,8)}   zero-only moment Diag+Off = {mp.nstr(Pzero,8)}   (P(N) itself includes the E_chi corrections)")
print(f"Delta(N) = D(N) - Diag(N) = {mp.nstr(D-Diag,8)};   G(N) = {mp.nstr(G,8)};   G = Delta - Off - (E-terms) ->  Delta - Off = {mp.nstr(D-Diag-Off,8)}")
print(f"c_phi*S(30) with S(30)=2*C2*2*(4/3) : {mp.nstr(c_phi*2*mp.mpf('0.6601618158468696')*2*mp.mpf(4)/3,8)}  (Hardy-Littlewood main term for comparison)")

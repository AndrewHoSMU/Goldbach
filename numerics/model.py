"""Random-model prediction for the dominant block of T_N.

The Rayleigh-Ritz experiments (ritz3.py) show that ||T_N|| is carried by the cross block "AB":
  f  = test function living on small scales  n < N/2,
  g  = test function living on scales        >= N/2,
  B(f,g) = sum_{n<N/2} Lambda(n) f(n)/sqrt(n) * sum_{k>=1} [ Lambda(kN+n) g(kN+n)/sqrt(kN+n)
                                                           - Lambda(kN-n) g(kN-n)/sqrt(kN-n) ] - model.
In the Hardy-Littlewood/Cramer model the events "kN +- n is prime" (n a prime power coprime to N)
are independent with probability s(k,n)/log(kN +- n), where s(k,n) = S(kN) (p-1)/(p-2) if p does not
divide k and 0 otherwise (p = the prime of n).  Then, cell by cell,

  E[ (AB^T AB)_{jj'} ] = sum_n Lambda(n)^2/n * G_A(n,n) * sum_{k,+-} Var(Lambda(kN+-n)) g_j g_j' / (kN+-n),

and the square root of the top eigenvalue of this (deterministic) matrix is the model's prediction
for the AB singular value.  This script evaluates it on exactly the same cells as ritz3.py, so the
two numbers can be compared directly.

This is the INDEPENDENT-primes baseline.  Two effects are missing from it (HYPOTHESES.md, section 4.3):
  * primes near each other are correlated (Hardy-Littlewood singular series), which lowers the
    variance by a factor of roughly 0.6 at N ~ 10^5 and changes the limiting constant from 1.096 to
    0.935 for powers of two (signed_variance.py, singular_deficit.py, model_asymptotic.py hl=...);
  * the true singular value is a supremum of a random form, about 1.15 times the supremum of its
    mean at these N (mc_bias.py).
"""
import sys, math, time, numpy as np
from scipy import integrate, linalg
from ritz3 import sieve, singular


def model_AB(N, hi=256, r=0.1, c=1.0, verbose=True):
    t0 = time.time()
    tmax = hi * N; alpha = c / math.log(N); beta = 0.125
    SN, pN = singular(N); delta = math.sqrt(SN / N) * math.log(N) ** 1.5
    nA = max(1, round(math.log(N / 4) / r)); nB = max(1, round(math.log(2 * hi) / r))
    edges = np.concatenate([np.exp(np.linspace(math.log(2), math.log(N / 2), nA + 1))[:-1],
                            np.exp(np.linspace(math.log(N / 2), math.log(tmax), nB + 1))])
    a, b = edges[:-1], edges[1:]; nb = nA + nB
    wfun = lambda t: 1 / (t * (t ** (-2 * alpha) + t ** (-2 * beta)))
    gram = np.array([integrate.quad(wfun, a[i], b[i])[0] for i in range(nb)]) / (2 * math.pi)

    def Phi(x, sl):
        x = x[None, :]; aa = a[sl][:, None]; bb = b[sl][:, None]
        return np.where(x < bb, x * (1 / np.maximum(x, aa) - 1 / bb), 0.0)

    A = slice(0, nA); B = slice(nA, nb)
    # prime powers n < N/2 coprime to N, with their prime
    pr = sieve(N // 2 + 1); pr = pr[(N % pr) != 0]
    ns, ps = [], []
    for p in pr:
        q = int(p)
        while q < N / 2:
            ns.append(q); ps.append(int(p)); q *= int(p)
    ns = np.array(ns, dtype=np.int64); ps = np.array(ps, dtype=np.int64)
    lam = np.log(ps.astype(float)); x = ns.astype(float)
    GA = (Phi(x, A) ** 2 / gram[A][:, None]).sum(axis=0)          # reproducing kernel of the A cells
    wn = lam ** 2 / x * GA
    local = (ps - 1.0) / (ps - 2.0)

    def wk(k):
        w = 1.0; m = k; p = 3
        while m % 2 == 0: m //= 2
        while p * p <= m:
            if m % p == 0:
                if N % p: w *= (p - 1) / (p - 2)
                while m % p == 0: m //= p
            p += 2
        if m > 1 and N % m: w *= (m - 1) / (m - 2)
        return w

    M = np.zeros((nB, nB))
    for k in range(1, int(hi) + 1):
        Sk = SN * wk(k)
        s = np.where(k % ps == 0, 0.0, Sk * local)
        for sg in (+1, -1):
            y = k * N + sg * x
            ok = (y > 1) & (y <= tmax)
            v = np.clip(s * (np.log(np.maximum(y, 2.0)) - s), 0.0, None)
            ph = Phi(y[ok], B)
            M += (ph * (wn * v / y)[ok][None, :]) @ ph.T
    Sg = 1 / np.sqrt(gram[B]); Mn = M * Sg[:, None] * Sg[None, :]
    lam_max = linalg.eigvalsh(Mn)[-1]
    pred = math.sqrt(lam_max)
    if verbose:
        print(f"N={N:>9} S={SN:.3f} delta_N={delta:.5f} hi={hi} | model AB = {pred:.5f} "
              f"= {pred/delta:.3f} delta_N  ({time.time()-t0:.0f}s)", flush=True)
    return dict(N=N, S=SN, delta=delta, pred=pred, ratio=pred / delta)


def cstar(N):
    """Leading-order limit of ||T_N||/delta_N in the model:
       C_*^2 = pi^2 e^-2 (1 - 3 e^-2) * prod_{p>2, p not| N} (1 + 1/(p(p-2)))."""
    prod = 1.0
    for p in sieve(2_000_000)[1:]:
        p = int(p)
        if N % p: prod *= 1 + 1 / (p * (p - 2))
    return math.sqrt(math.pi ** 2 * math.exp(-2) * (1 - 3 * math.exp(-2)) * prod)


if __name__ == "__main__":
    kw = {}; Ns = []
    for s in sys.argv[1:]:
        if "=" in s:
            k, v = s.split("="); kw[k] = int(v) if k in ("hi",) else float(v)
        else: Ns.append(int(s))
    for N in Ns:
        model_AB(N, **kw)
        print(f"            leading-order limit C_* = {cstar(N):.4f}")

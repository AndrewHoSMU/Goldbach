"""Numerical check of the Beta-model evaluation (paper, Lemma 7.2) for a GENERAL test function:

   (1/(2 pi i)^2) int int  Psi~(s) Psi~(z) K_N(s,z) ds dz   =   sum_{k>=1} S(kN) F_Psi(kN),

   K_N(s,z) = S(N) (pi/N)^(s+z) P_N(s+z) zeta(1-s-z) X1(s) X1(z)                (eq. (2.12)),
   F_Psi(h) = 2 int_0^oo Psi(x)Psi(x+h)/sqrt(x(x+h)) dx - int_0^h Psi(x)Psi(h-x)/sqrt(x(h-x)) dx.

Test function: Psi(t) = (t/c)^a exp(-t/c), with Mellin transform c^s Gamma(s+a).
Since K_N depends on s+z only through a factor Z(s+z), the double integral is a 1-D integral of Z
against the convolution of A(t) = Psi~(sigma+it) X1(sigma+it) with itself.
"""
import sys, math, cmath, numpy as np
import mpmath as mp
from scipy import integrate
from scipy.special import loggamma
from ritz3 import sieve

def run(N=6, c=5.0, a=2.0, sigma=0.1, T=45.0, dt=0.01):
    pr = [int(p) for p in sieve(200000)]
    C2 = 1.0
    for p in pr[1:]: C2 *= 1 - 1 / (p - 1) ** 2
    def S(n):
        v = 2 * C2; m = n
        while m % 2 == 0: m //= 2
        for p in pr[1:]:
            if p * p > m: break
            if m % p == 0:
                v *= (p - 1) / (p - 2)
                while m % p == 0: m //= p
        if m > 1: v *= (m - 1) / (m - 2)
        return v
    # ---------- real-variable side
    Psi = lambda t: (t / c) ** a * math.exp(-t / c) if t > 0 else 0.0
    def F(h):
        d = integrate.quad(lambda x: Psi(x) * Psi(x + h) / math.sqrt(x * (x + h)), 0, 60 * c, limit=400)[0]
        s = integrate.quad(lambda x: Psi(x) * Psi(h - x) / math.sqrt(x * (h - x)), 0, h, limit=400)[0]
        return 2 * d - s
    real_side = 0.0; k = 1
    while k * N < 80 * c:
        real_side += S(k * N) * F(k * N); k += 1
    # ---------- contour side
    t = np.arange(-T, T + dt / 2, dt); s = sigma + 1j * t
    X1 = np.exp(loggamma((1.5 - s) / 2) - loggamma((1.5 + s) / 2))
    A = np.exp(s * math.log(c) + loggamma(s + a)) * X1
    conv = np.convolve(A, A) * dt                        # at tau = -2T + j dt
    tau = -2 * T + dt * np.arange(len(conv)); keep = np.abs(conv) > 1e-18 * np.abs(conv).max()
    tau, conv = tau[keep], conv[keep]
    Z = np.empty(len(tau), dtype=complex)
    oddN = [p for p in pr[1:] if N % p == 0]
    for j, tj in enumerate(tau):
        w = complex(2 * sigma, tj)
        PN = complex(mp.zeta(1 + w)) * (1 - 2 ** (-1 - w))
        for p in oddN: PN *= (1 - p ** (-1 - w))
        logprod = 0j
        for p in pr[1:3000]:
            if N % p: logprod += cmath.log((1 + p ** (-w) / (p - 2)) * (1 - p ** (-1 - w)))
        PN *= cmath.exp(logprod)
        Z[j] = (math.pi / N) ** w * PN * complex(mp.zeta(1 - w))
    contour = S(N) * np.sum(Z * conv) * dt / (2 * math.pi) ** 2
    print(f"N={N}, c={c}, a={a}, sigma={sigma}:  contour side = {contour.real:+.8f} {contour.imag:+.1e}i   "
          f"real-variable side = {real_side:+.8f}   difference = {abs(contour - real_side):.2e}", flush=True)

if __name__ == "__main__":
    run(N=6, sigma=0.1, dt=0.02)
    run(N=6, sigma=0.3, dt=0.02)
    run(N=10, c=8.0, a=3.0, sigma=0.2, dt=0.02)

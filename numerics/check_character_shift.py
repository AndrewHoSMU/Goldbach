"""Numerical check of the contour shift for the character sums (paper, Lemma 3.5 / eq. (2.31)),
for a general test function and small moduli (where the relevant zeros are on the critical line):

     sum_n Lambda(n) chi(n) Psi(n) / sqrt(n)  =  -(1/(2 pi i)) int_(sigma) Psi~(s) (L'/L)(1/2 + s, chi) ds

on lines 0 < sigma < 1/2, i.e. to the LEFT of the region of absolute convergence.  This is the
GRH-dependent step of Proposition A in HYPOTHESES.md.  Psi(t) = (t/c)^a exp(-t/c), Psi~(s) = c^s Gamma(s+a).
"""
import math, cmath
import mpmath as mp
from ritz3 import sieve

mp.mp.dps = 20

def run(q, chi, c=6.0, a=2.0, sigma=0.1, T=36.0, dt=0.02):
    # prime side
    lam = {}
    for p in sieve(int(60 * c)):
        p = int(p); k = p
        while k <= 60 * c: lam[k] = math.log(p); k *= p
    prime_side = sum(l * chi[n % q] * (n / c) ** a * math.exp(-n / c) / math.sqrt(n) for n, l in lam.items())
    # contour side (trapezoid in t; the integrand decays like exp(-pi|t|/2))
    tot = 0j; n = int(2 * T / dt)
    for j in range(n + 1):
        t = -T + j * dt; s = mp.mpc(sigma, t)
        L = mp.dirichlet(mp.mpf(1) / 2 + s, chi); dL = mp.dirichlet(mp.mpf(1) / 2 + s, chi, derivative=1)
        val = complex(mp.power(c, s) * mp.gamma(s + a) * dL / L)
        tot += val * (0.5 if j in (0, n) else 1.0)
    contour_side = -tot * dt / (2 * math.pi)
    print(f"q={q}, sigma={sigma}:  prime side = {prime_side.real:+.8f}{prime_side.imag:+.8f}i   "
          f"contour side = {contour_side.real:+.8f}{contour_side.imag:+.8f}i   |difference| = {abs(prime_side - contour_side):.1e}", flush=True)

if __name__ == "__main__":
    run(8, [0, 1, 0, 1, 0, -1, 0, -1], sigma=0.1)            # odd primitive character mod 8
    run(8, [0, 1, 0, -1, 0, 1, 0, -1], sigma=0.25)           # odd character mod 8 induced from mod 4
    run(5, [0, 1, 1j, -1j, -1], sigma=0.1)                   # odd character mod 5

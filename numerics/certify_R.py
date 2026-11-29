"""Rigorous (interval-arithmetic) refutation of the norm bound ||T_N|| <= delta_N at a given N.

What is certified.  For the modulus N a test function Phi is fixed: continuous, piecewise affine,
Phi(x) = x * int_x^oo V(t) dt/t^2 with V constant on finitely many cells (dyadic-rational values on
cells with double-precision endpoints, all treated as exact numbers).  The script encloses, with
outward-rounded interval arithmetic (mpmath.iv),

   E_N(Phi) = sum_{n != m, (nm,N)=1, n = +-m (N)} +- Lambda(n) Lambda(m) Phi(n) Phi(m) / sqrt(nm)
              - sum_{k>=1} S(kN) * ( 2 int_0^oo Phi(x)Phi(x+kN)/sqrt(x(x+kN)) dx
                                     - int_0^{kN} Phi(x)Phi(kN-x)/sqrt(x(kN-x)) dx ),
   ||Phi||_N^2 = (1/2pi) int_0^oo V(t)^2 / (t^(-2/log N) + t^(-1/4)) dt/t      (upper bound),
   delta_N    = sqrt( S(N) (log N)^3 / N )                                      (upper bound),

and checks  |E_N(Phi)| > delta_N * ||Phi||_N^2.  Under GRH(N) the left side is |<T_N h, h>| and
||Phi||_N^2 = ||h||^2 for the Hardy vector h of Phi (paper, Lemma 7.2, Prop. 7.4, Thm 7.1 applied
to Phi instead of the Goldbach weight), so this proves ||T_N|| > delta_N, i.e. the spectral
function X_N has a real zero off the line Re q = 1/2: Hypothesis R fails at this N.

Exactness of the pieces: the prime sums are finite sums; the model integrals are evaluated from
closed-form antiderivatives (log / arcsin); arcsin is enclosed by a verified inversion of iv.sin;
the twin-prime constant C2 is enclosed by a partial product and the tail bound 1/(X-1).
The witness itself comes from an ordinary floating-point Rayleigh-Ritz computation (ritz3.py);
nothing about that step needs to be trusted.

Usage:  python3 certify_R.py N [hi=64] [r=0.1]
"""
import sys, math, json, time, bisect
from fractions import Fraction
import numpy as np
from scipy import linalg
from mpmath import iv, mp
import ritz3

iv.prec = 200
mp.prec = 260


def I(x):
    """Exact embedding of an int / float / Fraction as an interval."""
    if isinstance(x, Fraction): return iv.mpf(x.numerator) / iv.mpf(x.denominator)
    return iv.mpf(x)


def lo(x): return mp.mpf(x.a)
def hi_(x): return mp.mpf(x.b)


def asin_iv(z):
    """Verified enclosure of arcsin on an interval z within [-1, 1]."""
    half_pi = iv.pi / 2
    def one(t, upper):
        t = mp.mpf(t)
        if t >= 1: return hi_(half_pi) if upper else lo(half_pi)
        if t <= -1: return -lo(half_pi) if upper else -hi_(half_pi)
        a = mp.asin(t); eps = mp.mpf(2) ** (-(iv.prec - 30)) * (1 + abs(a))
        for _ in range(60):
            c = a + eps if upper else a - eps
            if upper and c >= lo(half_pi): return hi_(half_pi)
            if (not upper) and c <= -lo(half_pi): return -hi_(half_pi)
            s = iv.sin(iv.mpf(c))
            if upper and lo(s) >= t: return c            # sin(c) >= t and c in (-pi/2, pi/2)
            if (not upper) and hi_(s) <= t: return c
            eps *= 4
        raise RuntimeError("asin enclosure failed")
    return iv.mpf([one(z.a, False), one(z.b, True)])


def primes_upto(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i * i::i] = False
    return np.flatnonzero(s)


def C2_enclosure(X=1_000_000):
    P = iv.mpf(1)
    for p in primes_upto(X)[1:]:
        q = int(p) - 1
        P *= iv.mpf(q * q - 1) / iv.mpf(q * q)
    # tail: prod_{p > X} (1 - 1/(p-1)^2) lies in [1 - 1/(X-1), 1]
    return P * iv.mpf([1 - mp.mpf(1) / (X - 1), 1])


def odd_part_factors(n):
    f = set(); m = n
    while m % 2 == 0: m //= 2
    p = 3
    while p * p <= m:
        if m % p == 0:
            f.add(p)
            while m % p == 0: m //= p
        p += 2
    if m > 1: f.add(m)
    return f


def find_witness(N, hi, r, M=501):
    """Floating-point Rayleigh-Ritz; returns the cell edges and rounded cell values of V."""
    res = ritz3.run(N, hi=hi, r=r, M=M, verbose=True)
    w, U = linalg.eigh(res["Mn"])
    j = int(np.argmax(np.abs(w)))
    V = U[:, j] / np.sqrt(res["gram"])
    V = V / np.max(np.abs(V))
    V = np.round(V * 2 ** 20) / 2 ** 20                    # dyadic rationals
    return [float(e) for e in res["edges"]], [float(v) for v in V], float(w[j]), res


def certify(N, edges, V, verbose=True):
    t0 = time.time()
    m = len(V); assert len(edges) == m + 1
    e = [I(x) for x in edges]; Vi = [I(v) for v in V]
    # Phi(x) = A_j x + B_j on cell j;   on [0, e_0]: Phi(x) = A_{-1} x
    T = [iv.mpf(0)] * (m + 1)
    for j in range(m - 1, -1, -1):
        T[j] = T[j + 1] + Vi[j] * (1 / e[j] - 1 / e[j + 1])     # T[j] = sum_{i >= j} V_i (1/e_i - 1/e_{i+1})
    A = [T[j + 1] - Vi[j] / e[j + 1] for j in range(m)]; B = list(Vi)
    A0 = T[0]
    def coeffs(j):                                         # j = -1: below e_0 ; j = m: above e_m
        if j < 0: return A0, iv.mpf(0)
        if j >= m: return iv.mpf(0), iv.mpf(0)
        return A[j], B[j]
    emax = edges[-1]
    # ---------------- arithmetic part
    pr = primes_upto(int(emax))
    D = iv.mpf(0); cls = {}
    cnt = 0
    for p in pr:
        p = int(p)
        if N % p == 0: continue
        lp = iv.log(iv.mpf(p)); q = p
        while q <= emax:
            j = bisect.bisect_right(edges, q) - 1
            if j < m:
                a_, b_ = coeffs(j)
                an = lp * (a_ * q + b_) / iv.sqrt(iv.mpf(q))
                D += an * an
                rsd = q % N
                if rsd > N // 2: c = N - rsd; an = -an
                else: c = rsd
                cls[c] = cls.get(c, iv.mpf(0)) + an
                cnt += 1
            q *= p
    P = iv.mpf(0)
    for c, o in cls.items(): P += o * o
    arith = P - D
    t1 = time.time()
    # ---------------- model part
    C2 = C2_enclosure(); oddN = odd_part_factors(N)
    def S(n):
        f = Fraction(2)
        for p in odd_part_factors(n): f *= Fraction(p - 1, p - 2)
        return I(f) * C2
    SN = S(N)
    eF = [Fraction(x) for x in edges]                      # exact cell edges
    def cell(xF):                                          # index of the cell containing the exact point xF
        return bisect.bisect_right(eF, xF) - 1
    def pieces(points, a, b):
        pts = sorted(set([a, b] + [x for x in points if a < x < b]))
        return list(zip(pts[:-1], pts[1:]))
    K = iv.mpf(0); npieces = 0
    k = 1
    while k * N < 2 * emax:
        h = k * N; hI = iv.mpf(h); Sk = S(h)
        # difference family: int_0^{emax-h} Phi(x) Phi(x+h) / sqrt(x(x+h)) dx
        Id = iv.mpf(0)
        if h < eF[-1]:
            brk = eF + [x - h for x in eF]                 # exact breakpoints of x -> Phi(x) Phi(x+h)
            def Fd(x, c0, c1, c2):
                xI = I(x); R = iv.sqrt(xI * (xI + hI)); Lg = 2 * iv.log(iv.sqrt(xI) + iv.sqrt(xI + hI))
                return c0 * Lg + c1 * (R - hI / 2 * Lg) + c2 * ((xI / 2 - 3 * hI / 4) * R + 3 * hI * hI / 8 * Lg)
            for (xa, xb) in pieces(brk, Fraction(0), eF[-1] - h):
                xm = (xa + xb) / 2                           # exact midpoint: lies strictly inside one cell pair
                a1, b1 = coeffs(cell(xm)); a2, b2 = coeffs(cell(xm + h))
                d2 = a2 * hI + b2                             # Phi(x+h) = a2 x + d2
                c0, c1, c2 = b1 * d2, a1 * d2 + b1 * a2, a1 * a2
                Id += Fd(xb, c0, c1, c2) - Fd(xa, c0, c1, c2); npieces += 1
        # sum family: int Phi(x) Phi(h-x) / sqrt(x(h-x)) dx over 0 < x < h
        Is = iv.mpf(0)
        brk = eF + [h - x for x in eF]
        def Fs(x, c0, c1, c2):
            xI = I(x); R = iv.sqrt(xI * (hI - xI)); As = asin_iv((2 * xI - hI) / hI)
            return c0 * As + c1 * (-R + hI / 2 * As) + c2 * (-(xI / 2 + 3 * hI / 4) * R + 3 * hI * hI / 8 * As)
        aa = max(Fraction(0), h - eF[-1]); bb = min(Fraction(h), eF[-1])
        if aa < bb:
            for (xa, xb) in pieces(brk, aa, bb):
                xm = (xa + xb) / 2
                a1, b1 = coeffs(cell(xm)); a2, b2 = coeffs(cell(h - xm))
                d2 = a2 * hI + b2                             # Phi(h-x) = -a2 x + d2
                c0, c1, c2 = b1 * d2, a1 * d2 - b1 * a2, -a1 * a2
                Is += Fs(xb, c0, c1, c2) - Fs(xa, c0, c1, c2); npieces += 1
        K += Sk * (2 * Id - Is)
        k += 1
    E = arith - K
    t2 = time.time()
    # ---------------- norm (upper and lower bounds), delta_N
    alpha = 1 / iv.log(iv.mpf(N)); two_pi = 2 * iv.pi
    def W(x):                                              # 1/(t^-2alpha + t^-1/4) at an exact point
        lx = iv.log(I(x))
        return 1 / (iv.exp(-2 * alpha * lx) + iv.exp(-lx / 4))
    nup = iv.mpf(0); nlo = iv.mpf(0); sub = 32
    for j in range(m):
        if V[j] == 0: continue
        la, lb = math.log(edges[j]), math.log(edges[j + 1])
        pts = [edges[j]] + [math.exp(la + (lb - la) * i / sub) for i in range(1, sub)] + [edges[j + 1]]
        assert all(x0 < x1 for x0, x1 in zip(pts[:-1], pts[1:]))    # a genuine partition of the cell
        for x0, x1 in zip(pts[:-1], pts[1:]):
            dl = iv.log(I(x1)) - iv.log(I(x0))
            nup += Vi[j] * Vi[j] * W(x1) * dl               # W increasing: W <= W(x1) on [x0, x1]
            nlo += Vi[j] * Vi[j] * W(x0) * dl
    norm_up = hi_(nup / two_pi); norm_lo = lo(nlo / two_pi)
    delta = iv.sqrt(SN * iv.log(iv.mpf(N)) ** 3 / iv.mpf(N))
    absE_lo = min(abs(lo(E)), abs(hi_(E))) if (lo(E) > 0 or hi_(E) < 0) else mp.mpf(0)
    quot_lo = absE_lo / norm_up
    ok = quot_lo > hi_(delta)
    out = dict(N=N, prime_powers=cnt, model_pieces=npieces,
               arith=[float(lo(arith)), float(hi_(arith))], model=[float(lo(K)), float(hi_(K))],
               E=[float(lo(E)), float(hi_(E))], E_width=float(hi_(E) - lo(E)),
               norm=[float(norm_lo), float(norm_up)], S=[float(lo(SN)), float(hi_(SN))],
               delta=[float(lo(delta)), float(hi_(delta))],
               rayleigh_lower=float(quot_lo), ratio_lower=float(quot_lo / hi_(delta)), certified=bool(ok),
               seconds=[round(t1 - t0, 1), round(t2 - t1, 1), round(time.time() - t2, 1)])
    if verbose:
        print(f"  prime powers used: {cnt};  model pieces: {npieces}")
        print(f"  arithmetic part   in [{mp.nstr(lo(arith), 15)}, {mp.nstr(hi_(arith), 15)}]")
        print(f"  model part        in [{mp.nstr(lo(K), 15)}, {mp.nstr(hi_(K), 15)}]")
        print(f"  E_N(Phi)          in [{mp.nstr(lo(E), 15)}, {mp.nstr(hi_(E), 15)}]   (width {mp.nstr(hi_(E) - lo(E), 3)})")
        print(f"  ||Phi||_N^2       in [{mp.nstr(norm_lo, 12)}, {mp.nstr(norm_up, 12)}]")
        print(f"  S(N) in [{mp.nstr(lo(SN), 12)}, {mp.nstr(hi_(SN), 12)}],  delta_N <= {mp.nstr(hi_(delta), 12)}")
        print(f"  |E_N(Phi)| / ||Phi||_N^2 >= {mp.nstr(quot_lo, 10)}  =  {mp.nstr(quot_lo / hi_(delta), 8)} * delta_N")
        print(f"  CERTIFIED: ||T_N|| > delta_N" if ok else "  not certified")
    return out


if __name__ == "__main__":
    kw = dict(hi=64, r=0.1); Ns = []; results = []
    for s in sys.argv[1:]:
        if "=" in s:
            k, v = s.split("="); kw[k] = int(v) if k == "hi" else float(v)
        else: Ns.append(int(s))
    for N in Ns:
        edges, V, lam, res = find_witness(N, kw["hi"], kw["r"])
        print(f"N = {N}: floating-point Rayleigh quotient of the rounded witness ~ {lam:+.6f}")
        out = certify(N, edges, V)
        out["float_eigenvalue"] = lam
        json.dump(dict(N=N, edges=edges, V=V, result=out), open(f"witness_{N}.json", "w"))

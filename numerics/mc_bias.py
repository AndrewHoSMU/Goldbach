"""Monte Carlo for the independent-primes model of the dominant block AB.

model.py predicts sqrt(lambda_max(E[AB^T AB])).  The actual singular value is a supremum over
test functions of a random form, so its mean is larger.  This script samples the independent
model itself (each kN +- n prime with probability s/log(kN +- n)) on the same cells and reports
the mean and spread of the AB singular value, to separate that bias from genuine arithmetic."""
import sys, math, numpy as np
from scipy import integrate, linalg
from ritz3 import sieve, singular
import model

def run(N=65536, hi=128, r=0.1, samples=60, seed=1):
    rng = np.random.default_rng(seed)
    tmax = hi * N; alpha = 1 / math.log(N); beta = 0.125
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
    pr = sieve(N // 2 + 1); pr = pr[(N % pr) != 0]
    ns, ps = [], []
    for p in pr:
        q = int(p)
        while q < N / 2: ns.append(q); ps.append(int(p)); q *= int(p)
    ns = np.array(ns, dtype=np.int64); ps = np.array(ps, dtype=np.int64); x = ns.astype(float)
    coefA = (Phi(x, A) * (np.log(ps.astype(float)) / np.sqrt(x))[None, :]) / np.sqrt(gram[A])[:, None]   # (nA, n)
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
    blocks = []
    for k in range(1, hi + 1):
        Sk = SN * wk(k); s = np.where(k % ps == 0, 0.0, Sk * local)
        for sg in (+1, -1):
            y = k * N + sg * x; ok = (y > 2) & (y <= tmax)
            ly = np.log(np.maximum(y, 3.0)); prob = np.clip(s / ly, 0, 1) * ok
            phB = (Phi(y, B) / np.sqrt(y)[None, :]) / np.sqrt(gram[B])[:, None]                         # (nB, n)
            blocks.append((sg, prob, ly, phB))
    vals = []
    for _ in range(samples):
        X = np.zeros((nB, len(x)))
        for sg, prob, ly, phB in blocks:
            hit = rng.random(len(x)) < prob
            X += sg * phB * ((hit - prob) * ly)[None, :]          # centred: Lambda(y) - E Lambda(y)
        vals.append(linalg.svdvals(coefA @ X.T)[0])
    vals = np.array(vals) / delta
    pred = model.model_AB(N, hi=hi, r=r, verbose=False)["ratio"]
    print(f"N={N}, hi={hi}: independent model, {samples} samples:  mean AB/delta = {vals.mean():.3f} (sd {vals.std():.3f});"
          f"  sqrt(lambda_max E) = {pred:.3f};  bias factor {vals.mean()/pred:.3f}", flush=True)

if __name__ == "__main__":
    for N in (32768, 65536, 262144):
        run(N)

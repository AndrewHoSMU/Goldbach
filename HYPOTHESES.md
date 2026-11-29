# The remaining statements: what is proved, disproved, weakened, and still open

Second round of work (29 November 2026) on Li–Liu, *A conditional proof of the Goldbach conjecture*.
The first round (see `README.md`) left a list of unproved inputs: two contour shifts, the
Hardy-space operator facts, the link to GRH, and the spectral Hypotheses R and S. This document
says what happened to each of them.

Notation: `𝔖(N)` is the Goldbach singular series, `δ_N = √(𝔖(N)/N)·(log N)^{3/2}`, `T_N` the paper's
operator, `G(N)` the weighted Goldbach count, `c_φ = ∫φ²`.

---

## 1. Verdicts

| Statement | Verdict | Where |
|---|---|---|
| Goldbach for all large even `N` | **Not proved.** Reduced to one elementary inequality per `N`. | §3 |
| The two contour shifts, the Hardy-space facts, the GRH link | **No longer needed** for the implication to Goldbach. They are standard and I believe them true, but they are still not formalized. | §3, §6 |
| Hypothesis R at a given `N` (`‖T_N‖ ≤ δ_N`) | **False at eight moduli** (`N` = 22028, 23554, 32768, 40244, 52604, 65536, 89882, 524288), by interval arithmetic (assuming GRH(N), which is needed for `T_N` to exist). | §4.1 |
| Hypothesis R "for every sufficiently large `N`" | **Not refuted and not provable with known methods.** A Hardy–Littlewood model puts `‖T_N‖/δ_N` close to 1 (about 0.8–1.1 where it can be computed, with a limiting value between 0.77 and 0.94 depending on `N`) with sizeable scatter, and predicts failures that become rare but never stop. | §4.3–4.5 |
| Hypothesis R with a constant (`‖T_N‖ ≤ C·δ_N`) | Plausible for `C` around 2, and enough for Goldbach for any `C` (Lean). | §4.6 |
| Hypothesis S | **Not proved.** Weakened in four ways (Lean). In its weakest form it is equivalent to a lower bound for `G(N)` itself. | §5 |

Bottom line: the Goldbach conjecture is not proved here, and I found no route to it.
What changed is that the unproved part is now a single, explicit, elementary statement about
prime pairs, and that Hypothesis R is known to be false as a statement about individual `N`.

---

## 2. The quadratic form of `T_N` in real variables

Everything below rests on one observation. The paper defines `T_N` through contour integrals of
L-functions, but its quadratic form is elementary.

For a function `ψ` on `(0, ∞)` put

```
𝔈_N(ψ) =   Σ_{n ≠ m, (nm,N)=1}  Λ(n) Λ(m) ψ(n) ψ(m) · ( 1_{n ≡ m (N)} − 1_{n ≡ −m (N)} )
         − Σ_{k ≥ 1} 𝔖(kN) · ( 2 ∫₀^∞ ψ(x) ψ(x + kN) dx − ∫₀^{kN} ψ(x) ψ(kN − x) dx ),

‖ψ‖²_N = (1/2π) ∫₀^∞ ( ψ(t)/2 − t ψ′(t) )² / ( t^{−2/log N} + t^{−1/4} ) dt.
```

**Proposition A** (paper-level, not formalized). Assume GRH(N), `N > e¹⁰`. Let `Ψ(t) = √t·ψ(t)`
be smooth with compact support in `(0, ∞)` and let `h_Ψ` be the Riesz vector of
`h ↦ (1/2πi) ∫ Ψ̃(s)(1+s) h(s) ds` in the paper's Hardy space. Then

```
⟨T_N h_Ψ, h_Ψ⟩ = 𝔈_N(ψ),        ‖h_Ψ‖² = ‖ψ‖²_N.
```

*Proof sketch.* This is the paper's Theorem 7.1 with the Goldbach weight replaced by `Ψ`. The norm
formula is its Proposition 7.4, since `Ψ − tΨ′ = √t (ψ/2 − tψ′)`. For the form, apply the
functional to both variables of the kernel `E_N = P_N − D_N − K_N` and evaluate the three pieces by
Mellin inversion:

- `P_N` and `D_N` on lines `Re s > 1/2`, where their Dirichlet series converge. This gives the
  double sum over `n ≡ ±m (mod N)` and its diagonal. GRH(N) is used only to move the contour back.
- `K_N`: for `0 < Re s, Re z < 1/2` the function `h^{−s−z} K⁻(s, z)` is the double Mellin symbol of
  the three families `y = x + h`, `x = y + h`, `x + y = h`, so its pairing with `Ψ̃ ⊗ Ψ̃` is the
  bracket in the second line of `𝔈_N` with `h` in place of `kN`. `K⁻` is holomorphic for
  `0 < Re s, Re z < 3/2` and vanishes on `s + z = 1`, which cancels the pole of `ζ(s+z)`. Moving both
  contours to a line with `Re(s+z) > 1`, expanding `Σ 𝔖(kN)(kN)^{−s−z}` and moving back gives the
  sum over `k`.

The first two steps are Lean theorems for the paper's weights (`mellinPair_PNker`,
`mellinPair_DNker`). The third step is not formalized. I checked it numerically for general test
functions (`numerics/check_beta_model.py`): for `Ψ(t) = (t/c)^a e^{−t/c}` the contour integral of the
continued kernel (2.12) and the real-variable sum `Σ_k 𝔖(kN)(…)` agree to `4·10⁻¹⁰`, on two different
contours and for two moduli:

| `N`, `Ψ` | contour `σ` | contour integral | real-variable sum |
|---|---|---|---|
| 6, `c = 5, a = 2` | 0.1 and 0.3 | −1.22958712 | −1.22958712 |
| 10, `c = 8, a = 3` | 0.2 | −6.95937598 | −6.95937598 |

The GRH-dependent step (moving the contour for `P_N`) is the standard argument of the paper's
Lemma 3.5. `numerics/check_character_shift.py` confirms it numerically for odd characters modulo 5
and 8 on the lines `σ = 0.1` and `0.25`, left of the region of absolute convergence: the prime sum
and the contour integral differ by less than `10⁻¹⁴`.

Two extensions are used in §4. Piecewise-linear `Ψ` are limits of smooth ones in the Hardy norm,
and both sides are continuous along such limits when the supports stay in a fixed compact set. A
`Ψ` that is linear near 0 instead of vanishing there can be cut off below `t = 1` at arbitrarily
small cost in norm, without changing any value `Ψ(n)`.

For the Goldbach weight `ψ_N(x) = φ(x/N)/√N` the definitions collapse to

```
𝔈_N(ψ_N) = c_φ 𝔖(N) − G(N),        ‖ψ_N‖²_N = Q_N ≤ Q_φ := (e²/2π) ∫ (φ/2 − uφ′)² du.
```

---

## 3. GRH is not needed for the implication (`PairForm.lean`)

`𝔈_N` and `‖·‖_N` make sense without GRH, without L-functions and without any Hilbert space.
`PairForm.lean` defines them (`pairForm`, `hardyNormSq`) and proves the following with **no
analytic hypothesis at all**.

| Lean name | Statement |
|---|---|
| `pairForm_of_window` | For `ψ` supported in `[N/3, 2N/3]`: `𝔈_N(ψ) = 𝔖(N) ∫₀^N ψ(x)ψ(N−x) dx − Σ_{n+m=N, (nm,N)=1} Λ(n)Λ(m)ψ(n)ψ(m)`. |
| `pairForm_goldbachTest` | `𝔈_N(ψ_N) = c_φ 𝔖(N) − G(N)` for every `N ≥ 3`. |
| `hardyNormSq_goldbachTest_le` | `‖ψ_N‖²_N ≤ Q_φ` for every `N ≥ 3`. |
| `goldbach_of_pairForm_le` | If `𝔈_N(ψ_N) ≤ κ 𝔖(N) ‖ψ_N‖²_N` for all large even `N`, with `0 ≤ κ` and `κ Q_φ < c_φ`, then every sufficiently large even integer is a sum of two primes. |
| `goldbach_of_oneSidedBound` | The same from `OneSidedBound κ N`: the inequality for all smooth compactly supported test functions. |
| `goldbach_of_windowBound` | The same from `WindowBound κ N`: only test functions supported in `[N/3, 2N/3]`. |
| `goldbach_of_twoSidedBound_delta` | The same from `∣𝔈_N(ψ)∣ ≤ C δ_N ‖ψ‖²_N` for all test functions, **for any constant `C`**. |
| `pairForm_le_iff_Gcorr_ge` | At `ψ_N` the inequality is equivalent to `G(N) ≥ (c_φ − κ‖ψ_N‖²_N) 𝔖(N)`. |
| `pairForm_goldbachTest_le_trivial` | The trivial bound `𝔈_N(ψ_N) ≤ c_φ 𝔖(N)` (this is `G(N) ≥ 0`). |
| `not_twoSidedBound_of_witness` | One test function with a larger Rayleigh quotient refutes a two-sided bound. |
| `goldbach_of_pairForm_le_stdWeight` (`StdWeight.lean`) | `goldbach_of_pairForm_le` for an explicit weight `φ₀`: nothing is assumed except the inequality. |

What this changes:

- The list "still assumed" in `README.md` §6.4 (`RemainingAnalysis`: two contour shifts, compactness,
  self-adjointness, the norm of `v_N`, the quadratic-form identity) and the GRH hypothesis are
  **not used** by `goldbach_of_pairForm_le`. The only hypothesis is the displayed inequality.
- Those analytic statements are needed for one thing only: to identify `𝔈_N` with the form of the
  paper's `T_N` (Proposition A), i.e. to say that the paper's Hypothesis S implies the inequality.
- The older theorems `goldbach_of_remaining_S/R` are kept; they follow the paper literally.

`OneSided.lean` gives the same weakening in the paper's own operator language:
`re_inner_le_of_eigenvalues_le` (for a compact self-adjoint operator, eigenvalues `≤ M` imply
`Re⟨x, Tx⟩ ≤ M‖x‖²`) and `goldbach_of_positiveSpectrumBound` (if no eigenvalue of `T_N` exceeds
`κ 𝔖(N)` with `κ Q < c`, Goldbach follows for large `N`).

---

## 4. Hypothesis R

By the paper's Theorem 6.1 (Lean: `hypothesisR_iff_norm_le`), `R(N)` is the bound `‖T_N‖ ≤ δ_N`.
By Proposition A, `‖T_N‖ ≥ |𝔈_N(ψ)| / ‖ψ‖²_N` for every test function.

### 4.1 Certified counterexamples

`numerics/certify_R.py` fixes an explicit continuous piecewise-linear `Φ = √t·ψ` and encloses
`𝔈_N(ψ)`, `‖ψ‖²_N` and `δ_N` with outward-rounded interval arithmetic.

| `N` | scales used | `𝔈_N(ψ)` lies in | `‖ψ‖²_N ≤` | `δ_N ≤` | `∣𝔈_N∣/‖ψ‖²_N ≥` | ratio to `δ_N` |
|---|---|---|---|---|---|---|
| 22028 | up to 64N | [0.2077019, 0.2077106] | 0.712877 | 0.244849 | 0.291357 | **1.1899** |
| 23554 | up to 128N | [−0.1109117, −0.1109075] | 0.402709 | 0.239156 | 0.275404 | **1.1515** |
| 32768 | up to 256N | [0.1937257, 0.1937493] | 0.770819 | 0.212810 | 0.251324 | **1.1809** |
| 40244 | up to 128N | [−0.2385024, −0.2384903] | 0.986053 | 0.197760 | 0.241863 | **1.2230** |
| 52604 | up to 128N | [−0.0945548, −0.0945527] | 0.458119 | 0.179567 | 0.206393 | **1.1494** |
| 65536 | up to 64N | [0.1363477, 0.1363532] | 0.623159 | 0.165775 | 0.218801 | **1.3198** |
| 89882 | up to 128N | [−0.2000101, −0.2000048] | 1.097926 | 0.154233 | 0.182166 | **1.1811** |
| 524288 | up to 64N | [−0.2099576, −0.2099472] | 2.355299 | 0.075845 | 0.089138 | **1.1752** |

22028 is the first even integer above `e¹⁰`, the paper's threshold for constructing `T_N`.

So, granting GRH(N) and Proposition A: **`‖T_N‖ > δ_N`, the function `X_N` has a real zero off the
line `Re q = 1/2`, and R(N) fails, for these eight `N`.**

Independently of GRH and of Proposition A, the computation shows that the real-variable two-sided
bound of `PairForm.lean` with `M = δ_N` fails at these `N` (after smoothing the witness, which
changes both sides by arbitrarily little; that last step is not formalized).

How the certificate works:

- The prime part is a finite sum (up to 2.06 million prime powers), computed as
  `Σ_classes (A_r − A_{−r})² − Σ a_n²`.
- The model integrals have closed-form antiderivatives (a logarithm for the difference families,
  an arcsine for the sum family) because `Φ` is piecewise affine. The breakpoints are exact
  rationals. The arcsine is enclosed by a verified inversion of the interval sine.
- `C₂` is enclosed by its partial product over `p ≤ 10⁶` and the tail bound `1/(X−1)`.
- The norm is bounded above cell by cell using that the weight is increasing.
- The witness comes from a floating-point eigenvector with entries rounded to multiples of `2⁻²⁰`.
  Nothing about how it was found needs to be trusted. The witnesses are in `numerics/witness_*.json`.

Limits of the claim: the code is mine and relies on `mpmath`'s interval type; it is not formally
verified. And eight values of `N` do not refute a hypothesis about all sufficiently large `N`.

### 4.2 A survey

`numerics/survey.py` computes the floating-point lower bound for 40 even `N` spread between 22028
and 300000 (scales up to 128N). File `numerics/survey_results.txt`.

| Class | moduli | lower bound `> δ_N` | mean | range |
|---|---|---|---|---|
| `3 ∤ N` | 24 | 13 | 1.02 | 0.73 – 1.27 |
| `3 ∣ N` | 16 | 0 | 0.79 | 0.67 – 0.94 |

These are lower bounds from a finite trial space, so the true counts of failures can only be
higher. In this range R(N) fails for at least half of the moduli not divisible by 3.

Multiples of 3 are not exempt. With a larger trial space (scales up to 512N and cells half as
wide) the bound for `N = 187740 = 2²·3²·5·7·149` rises from 0.94 to 1.03.

### 4.3 Why `‖T_N‖` has the size of `δ_N`

The extremal test functions always have the same shape: a part `f` on small scales `n < N/2` and a
part `g` on scales `kN`, `k ≥ 1`. The form on such a pair is

```
B(f, g) ≈ Σ_k g(kN)/√(kN) · Σ_{n < N/2} Λ(n) f(n)/√n · ( Λ(kN + n) − Λ(kN − n) ).
```

It compares the primes in the residue classes `+n` and `−n` modulo `N`, for prime `n`. The model
term cancels between the two signs, so `B` is a pure fluctuation. Its size is found by a
second-moment computation.

- Prime pairs `(n, kN ± n)` with `n` near `x` contribute `𝔖(kN) · log x · log(kN) / (x · kN)` to the
  variance per unit length in `x` (Hardy–Littlewood density times the square of the weights).
- Summing over `n` with the reproducing kernel of the Hardy norm gives a factor of order
  `(log N)²`; this is where the exponent 3/2 comes from.
- Optimizing over `g` (the best `g` is spread flat over many `k`) gives

```
‖T_N‖² ≈ 4π² e^{−2} · 𝔖̄(N) · (log N)³ / N · ∫₀¹ θ w(θ) e^{−2θ} dθ,      𝔖̄(N) = mean of 𝔖(kN) over k,
```

where `w(θ)` is the variance per pair at scale `n = N^θ`, relative to `log(kN)`.

**Independent primes** (`w = 1`): the limit of `‖T_N‖/δ_N` would be
`C² = π² e^{−2}(1 − 3e^{−2}) · Π_{p∤N, p>2} (1 + 1/(p(p−2)))`, i.e. `C = 1.096` for powers of two
and `0.949` for `N` divisible by 3. `numerics/model.py` evaluates this model on the same cells as
the prime computation, and `numerics/model_asymptotic.py` extends it to huge `N`.

**Hardy–Littlewood correlations** (`w = 1 − θ/2`). Primes near each other are not independent: the
4-tuple singular series for `(n, n+d, h+n, h+n+d)` is enhanced when `d` has small prime factors.
Summing it over `d ≠ 0` leaves a deficit, by the same mechanism that turns the variance of primes
in an interval of length `H` from `H log x` into `H log(x/H)`. Here the deficit is
`𝔖(h)·(½ log² D + b log D)` for a window of length `D`. Three checks:

| Check | Script | Result |
|---|---|---|
| Sum of the singular series over `0 < ∣d∣ ≤ D`, `D ≤ 10⁶` | `singular_deficit.py` | fit `−0.477 log² D − 3.82 log D − 2.1` (leading coefficient `−½` predicted) |
| Variance of `Σ_{n≤x} Λ(n)(Λ(kN+n) − Λ(kN−n))` over 801 shifts, `N = 65536` | `signed_variance.py` | measured 73.5 ± 3.6 and 85.7 ± 4.5; Hardy–Littlewood 71.4 and 85.5; independent 124.2 and 165.0 |
| Variance of plain pair counts `Σ_{n≤x} Λ(n)Λ(n+h)` | `pair_variance.py` | 2–3 times below the independent prediction |

With this correction the limiting constant becomes

```
C_*(N)² = 4π² e^{−2} ∫₀¹ θ(1 − θ/2) e^{−2θ} dθ · Π_{p∤N, p>2} (1 + 1/(p(p−2)))  =  0.5775 · Π(…),
```

so **`C_* = 0.935` for powers of two, `0.810` when `3 | N`, about `0.77` when `N` has many small
prime factors.**

The approach to the limit is very slow (corrections of relative size `1/√(log N)`), and at
accessible `N` several effects of the same size compete:

| Effect on the dominant block at `N ≈ 10⁵` | Size |
|---|---|
| Independent model, supremum of the mean (`model.py`) | 0.98 `δ_N` |
| Supremum of a random form exceeds the supremum of its mean (`mc_bias.py`, Monte Carlo) | × 1.14 – 1.17, with standard deviation 0.2 |
| Hardy–Littlewood correlations (the direct variance tests above give × 0.72 – 0.77) | × 0.7 – 0.8 |
| Measured on primes, moduli with `𝔖(N) ≈ 1.32` (survey) | 0.91 `δ_N` on average |
| Remaining blocks of `T_N` | total about 1.08 `δ_N` on average |

The pieces are consistent with each other, but none of this is a proof.

### 4.4 What the model says about R

- In the model the scale `δ_N`, including the power `(log N)^{3/2}`, is the true order of `‖T_N‖`,
  and the survey agrees. The paper's normalization is right.
- The constant 1 is within about 7% of the model's limiting value for the worst class of `N`, on
  the safe side. For typical very large `N` the model has `‖T_N‖ < δ_N`.
- `‖T_N‖/δ_N` fluctuates from one `N` to the next, with relative standard deviation around
  `0.6/√(log N)`. In the model the probability that R(N) fails therefore decays only like a small
  negative power of `N`, which is not summable. The model predicts that failures become rare but
  **never stop**, so R "for every sufficiently large `N`" would be false. This extrapolation is the
  least certain statement in this document.

### 4.5 Why R cannot be settled rigorously either way

A proof of R would give Goldbach with a square-root error term. A rigorous disproof for large `N`
would need a *lower* bound for the fluctuation of the prime-pair counts `(n, kN ± n)`, with the
exact constant. Nothing of that kind is known: even the existence of one prime `n < N` with
`N + n` prime is open for general even `N` (Maillet's conjecture). So both directions are out of
reach, and only individual `N` can be decided, as in §4.1.

### 4.6 The corrected form

`‖T_N‖ ≤ C δ_N` for all large even `N`, with a fixed constant `C`. The model suggests `C` around 2
would hold. For Goldbach the value of `C` is irrelevant: `goldbach_of_twoSidedBound_delta` proves
the implication for every `C`, without GRH.

---

## 5. Hypothesis S

### 5.1 What S can be weakened to (all in Lean)

Hypothesis S asks for `‖T_N‖ ≤ 𝔖(N)/(2h(N)√(1−η_N))` with `h(N) → ∞`. For Goldbach much less is
used.

1. **One-sided.** Only `𝔈_N(ψ_N) < c_φ 𝔖(N)` matters, so only positive eigenvalues of `T_N` need a
   bound. Negative ones make `G(N)` larger. (`OneSided.lean`.)
2. **A constant instead of `o(1)`.** `κ 𝔖(N)` with `κ Q_φ < c_φ` suffices; `h(N) → ∞` is needed
   only for the asymptotic formula. (`goldbach_of_oneSidedBound`.)
3. **The window.** Only test functions supported in `[N/3, 2N/3]` are needed. For these the form
   involves the representations `n + m = N` and nothing else. (`goldbach_of_windowBound`.)
4. **One test function.** Only `ψ_N` is used. (`goldbach_of_pairForm_le`.)

### 5.2 The weakest form is the conclusion

At `ψ_N` the inequality reads `G(N) ≥ (c_φ − κ‖ψ_N‖²_N) 𝔖(N)` (`pairForm_le_iff_Gcorr_ge`). The
trivial bound is the case of equality `G(N) ≥ 0` (`pairForm_goldbachTest_le_trivial`). So the
hypothesis is: *beat the trivial bound by any fixed factor.* Sieve methods give the opposite
inequality `G(N) ≤ (4 + ε) c_φ 𝔖(N)` and are prevented by the parity barrier from giving any
positive lower bound.

For the concrete weight `φ₀` of `StdWeight.lean` (Mathlib's smooth bump centred at `1/2`, inner
radius `1/12`, outer radius `1/6`), `numerics/goldbach_margin.py` gives `c_φ = 0.2343`,
`Q_φ = 12.49`, so the admissible constants are `κ < 0.0187`. Over 9,947 even `N` sampled between
22028 and 400000 the ratio `G(N)/(c_φ 𝔖(N))` has mean 1.0000 and standard deviation 0.036, with
minimum 0.76 and maximum 1.21. The inequality that is needed (`G(N) ≥ ε 𝔖(N)` for one fixed
`ε > 0`) holds there with a wide margin; what is missing is a proof, not evidence.

The same numbers show how wasteful the operator-norm route is: a bound for *all* test functions
with `κ < 0.0187` needs `‖T_N‖ < 0.025`, which by §4 fails until `N` is about `10⁷`, although
Goldbach itself is not in doubt there.

### 5.3 The full hypothesis says much more than Goldbach

A bound for all test functions, as in S, also contains:

- the Hardy–Littlewood asymptotic for prime pairs `p′ − p = kN` and `p + p′ = kN`, for every `k`;
- a zero-free strip for the odd characters modulo `N`: if the form is bounded in the Hardy norm,
  each `Σ Λ(n)χ(n)Ψ(n)/√n` is a bounded functional, which forces `L′/L(½ + s, χ)` to be holomorphic
  in `1/log N < Re s < 1/8`. So the real-variable hypothesis implies the part of GRH(N) that the
  paper assumes, rather than needing it. (Sketch only.)

Numerically S is comfortable: the certified lower bounds for `‖T_N‖` are 0.09–0.29 while
`𝔖(N) ≈ 1.32`, and the model has `‖T_N‖ ≈ δ_N → 0`.

### 5.4 Why I could not prove it

I looked for a proof of the one-sided inequality at `ψ_N`, which is all that is needed.

- **Positivity.** `G = D − P` with `P ≥ 0` gives only `G ≤ D`. In terms of characters,
  `G(N) > 0` says the even characters carry more than half of the total mean square `2D(N)`; the
  two halves are each of size `log N` and the claim concerns an `O(1)` difference. No positivity
  argument separates them.
- **GRH.** It bounds each character sum by `(log N)²` and says nothing about the difference between
  even and odd characters. In terms of zeros, the needed input is the pair correlation of zeros of
  `L(s, χ)`, `χ mod N`, at the transition point `α = 1`, to second order.
- **The proof of GRH.** The Alpöge–Claude argument gives one-sided bounds for *linear* prime sums
  by a positivity device. The inequality needed here is one-sided too, but quadratic in primes, and
  the device does not apply (`README.md` §5).
- **Averaging.** Summing over `N` gives the classical "almost all even numbers" theorems, not a
  statement for each `N`.

Every reformulation I tried returned to the same statement: a lower bound for the number of prime
pairs with a fixed sum.

---

## 6. The analytic statements of §§3–7

| Statement (paper) | Status |
|---|---|
| Contour shift for `P_N` (Lemmas 3.5, 7.1) | Standard under GRH; confirmed numerically at moduli 5 and 8; not formalized (Mathlib lacks the Hadamard product and bounds for `L′/L`). Not needed for §3. |
| Beta-model evaluation (Lemma 7.2) | Standard; the proof sketched in §2 works for general test functions and agrees with a direct numerical evaluation to `4·10⁻¹⁰`; not formalized. The sampled-value identities are Lean theorems. Not needed for §3. |
| `T_N` compact and self-adjoint (Prop. 5.3) | Standard given the kernel bounds; not formalized. Not needed for §3. |
| `‖v_N‖² ≤ Q` (Prop. 7.4) | The real-variable form of this bound is a Lean theorem (`hardyNormSq_goldbachTest_le`). The Paley–Wiener identification with the Hardy norm is not formalized. |
| `⟨T_N v_N, v_N⟩ = c_φ𝔖(N) − G(N)` (Thm 7.1) | The real-variable form is a Lean theorem (`pairForm_goldbachTest`). The identification with `T_N` is Proposition A, not formalized. |
| GRH(N) | Not used in §3. |

I found no error in these statements, but I did not formalize them and they remain, strictly,
unverified by machine.

---

## 7. Reproducing

Lean (after `lake exe cache get`): `lake build` builds 15 files, 4,147 lines, no `sorry`, and
prints 65 axiom lines, all `[propext, Classical.choice, Quot.sound]`.

Python 3 with `numpy`, `scipy`, `mpmath`, run from `numerics/`:

```
python3 certify_R.py 22028 hi=64          # each prints CERTIFIED; 6 s to 4 min
python3 certify_R.py 32768 hi=256
python3 certify_R.py 65536 hi=64
python3 certify_R.py 524288 hi=64
python3 certify_R.py 23554 40244 52604 89882 hi=128
python3 survey.py 40 128                  # the 40-modulus survey, about 4 min
python3 model.py 65536 hi=256             # independent-primes model on the same cells
python3 model_asymptotic.py 11.09 69.3    # the same model at log N = 11.09, 69.3, ...
python3 singular_deficit.py 4194304 1000000
python3 signed_variance.py
python3 pair_variance.py 200000 1500
python3 mc_bias.py
python3 check_beta_model.py               # Proposition A, model part, 15 s
python3 check_character_shift.py          # Proposition A, character part, 2 min
python3 goldbach_margin.py                # constants of the standard weight, margin of the inequality
```

Results of the runs quoted above are in `certify_log.txt`, `certify_log_more.txt`, `survey_results.txt`,
`model_asymptotic_results.txt` and `model_hl_results.txt`.

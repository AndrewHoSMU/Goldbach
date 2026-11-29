# Goldbach: checking and formalizing the Li–Liu conditional proof

This repository records an attempt to verify, and partly formalize in Lean 4, the preprint

> Jiamin Li and Jianya Liu, *A conditional proof of the Goldbach conjecture* (63 pages, PDF dated 13 November 2026).

The work was done on 28–29 November 2026 in a single Claude Code session. This document describes
everything that was done, what was found, what is machine-checked, and what is not.

The paper itself is included as `李嘉旻_刘建亚.pdf`. It is the authors' preprint and remains their
work; everything else in this repository is commentary on it and a formalization of parts of it.

A second round of work on 29 November 2026 dealt with the statements this document lists as
unproved. Its results are in **[HYPOTHESES.md](HYPOTHESES.md)**; the summary below includes them.
A third round, the same day, tried to prove Goldbach for large even `N` directly. It did not
succeed; every route tried, and the exact statement each one is missing, is in
**[ATTEMPTS.md](ATTEMPTS.md)**.
A fourth session, run in parallel on the same day from the first-round state, is reported in
**[REPORT.md](REPORT.md)**: the verified Lean statement of GRH coincides with `GRHmod` (interface in
`Final.lean`), numerics on the scale dependence of `‖T_N‖` and on the part of `T_N` that Goldbach can
see, and a zero-sum check of the problem written in terms of zeros. **[REMAINING.md](REMAINING.md)**
is that session's layered account of what is still open.

---

## 1. Summary

1. **The paper's deduction is logically valid.** Given its analytic package and one of its two
   "spectral hypotheses", the conclusion (Goldbach for all sufficiently large even numbers) follows.
   This implication is machine-checked in Lean.
2. **The extra hypothesis is not an independent condition.** Hypothesis R is *equivalent* to an
   operator-norm bound `‖T_N‖ ≤ δ_N`, and Hypothesis S to `‖T_N‖ = o(𝔖(N))`. The Goldbach error is
   one quadratic form `⟨T_N v_N, v_N⟩` of that operator. So the hypothesis contains the conclusion
   as a special case; the step from hypothesis to theorem is one Cauchy–Schwarz inequality. The
   equivalence is a Lean theorem (`hypothesisR_iff_norm_le`).
3. **GRH does no arithmetic work in the paper.** It is needed only to define the operator. GRH
   alone gives `‖T_N‖ ≪ (log N)²` (the paper's Theorem 6.2), which is weaker than the trivial bound.
4. **Hypothesis R is false at individual `N`.** At eight moduli between 22028 and 524288 an
   interval-arithmetic computation certifies `‖T_N‖ > δ_N` (assuming GRH(N), which the definition
   of `T_N` needs). In a survey of 40 moduli the bound is exceeded for 13. The scale `δ_N` appears to
   be the true order of `‖T_N‖`: a second-moment model, checked against prime data, puts the ratio
   close to 1 (about 0.8–1.1 where it can be computed) with sizeable scatter. So the constant 1
   does not hold uniformly; with a constant around 2 the hypothesis is plausible. R "for all sufficiently
   large `N`" is not refuted, and cannot be settled by known methods. Hypothesis S is consistent
   with all the numerics. (Section 4 and `HYPOTHESES.md` §4.)
5. **A proved GRH does not make Goldbach reachable by this route.** Web sources report a
   Lean-verified proof of GRH for Dirichlet L-functions (Alpöge–Claude, 20 November 2026). Its
   method does not help with Hypothesis S (section 5).
6. **Lean formalization:** 4,416 lines in 17 files, no `sorry`, standard axioms only (76 audited
   declarations). Everything in §§3–7 of the paper that current Mathlib can support is proved.
7. **GRH and the unformalized analysis are not needed for the implication.** The quadratic form of
   `T_N` is an elementary expression in prime pairs. `PairForm.lean` proves, with no GRH and no
   analytic hypothesis, that **one inequality per `N`** implies Goldbach for all large even `N`
   (`goldbach_of_pairForm_le`). The two contour shifts and the Hardy-space facts are needed only to
   identify that inequality with the paper's Hypothesis S (section 6.3).
8. **Hypothesis S can be weakened but was not proved.** Only positive eigenvalues matter, a
   constant suffices instead of `o(1)`, only test functions on `[N/3, 2N/3]` are needed, and in the
   end only one test function. In that weakest form the hypothesis is equivalent to
   `G(N) ≥ ε·𝔖(N)`, a lower bound for the Goldbach count itself. No route to a proof was found
   (section 7).
9. **Direct attempts at a proof failed.** Nine routes were tried under GRH (sieves with bilinear
   forms, Kloosterman fractions, Möbius–prime correlations, zeros, dilation and entropy methods,
   majorants, parity balance on rough numbers, transfer from function fields, and the paper's
   operator). Each stops at an unaveraged correlation at `n` and `N − n` for a single `N`. The
   sharpest sufficient statements found are in `ATTEMPTS.md` §2; none of them is proved.
10. **Replacing `T_N` by a structured object did not help either.** Four candidates were examined
    (the Hecke operator on matrices of determinant `N`, a Dirichlet series over the multiples of
    `N`, integer points on `x₁⋯x_j + y₁⋯y_k = N`, and a ratios conjecture for Dirichlet
    L-functions from a 2026 preprint). Two give hypotheses that imply Goldbach under GRH; neither
    hypothesis could be proved, and in both the unproved part is a Möbius correlation at the
    single `N`. Two independent checks corrected several of my statements (`ATTEMPTS.md` §4).
11. **The most promising route was tested and has a ceiling.** The 2026 results on Möbius
    correlations (Lü–Wang–Wu and the OpenAI manuscripts they build on, all unrefereed) are proved
    for a fixed shift; the Goldbach configuration, where the shift is as large as the range, is
    only asserted there in a remark, and two components of the proof do not carry over as
    written. Independently of that, the method works through small prime factors of `N − p` and
    cannot see the values with none, which are the ones Goldbach is about (`ATTEMPTS.md` §5).

---

## 2. What the paper claims

For a fixed smooth weight `φ` supported in `[1/3, 2/3]`, with `0 ≤ φ ≤ 1` and `φ(u) = φ(1−u)`:

- `G(N) = (1/N) Σ_{n+m=N, (nm,N)=1} Λ(n) Λ(m) φ(n/N) φ(m/N)` is the weighted Goldbach count.
- `𝔖(N)` is the Goldbach singular series and `c_φ = ∫₀¹ φ²`.
- `GRH(N)`: every nontrivial zero of every primitive Dirichlet L-function of conductor dividing `N`
  has real part 1/2.

The paper's chain of steps:

| Step | Content |
|---|---|
| Dirichlet (§3) | `G(N) = D(N) − P(N)`: diagonal minus the mean square over odd characters mod `N`. |
| Euler (§4) | A "Beta model" `K_N` for the off-diagonal terms, built from Hardy–Littlewood densities. |
| Hilbert–Pólya (§5) | Under GRH(N), the residual `E_N = P_N − D_N − K_N` defines a compact self-adjoint operator `T_N` on a Hardy space of a strip. |
| Riemann (§6) | A function `X_N(q)` built from the eigenvalues of `T_N` and a scale `δ_N = √(𝔖(N)/N)·(log N)^{3/2}`. |
| Hardy (§7) | `c_φ 𝔖(N) − G(N) = ⟨T_N v_N, v_N⟩` with `‖v_N‖² ≪ 1`. |

- **Hypothesis R:** all zeros of `X_N` have real part 1/2.
- **Hypothesis S:** `X_N` has no zeros in `Re q > 1 − η_N` for a prescribed width `η_N`.
- **Theorem 1.2:** GRH + R ⟹ `G(N) = c_φ 𝔖(N) + O(δ_N)`.
- **Theorem 1.1:** GRH + S ⟹ `G(N) = c_φ 𝔖(N) + O(𝔖(N)/h(N))`.

Either gives Goldbach for all sufficiently large even `N`.

---

## 3. Verification of the paper (by reading and by computation)

### 3.1 Reading

The whole paper was read. No error was found in §§3–7. The key observations:

- By the paper's own Theorem 6.1, `R(N) ⟺ ‖T_N‖ ≤ δ_N` and Hypothesis S
  `⟺ ‖T_N‖ ≤ 𝔖(N) / (2 h(N) √(1−η_N))`. The function `X_N` is defined from the eigenvalues with
  `δ_N` inserted by hand, so "zeros on the critical line" restates the norm bound. The quaternionic
  variable plays no role.
- Because `c_φ 𝔖(N) − G(N) = ⟨T_N v_N, v_N⟩`, a norm bound on `T_N` bounds this form *and every
  other one*. Testing other vectors shows Hypothesis S also contains, for example, the
  Hardy–Littlewood asymptotic for prime pairs `(p, p+N)`.
- The scale `δ_N` matches a random-model estimate of `‖T_N‖`, but the constant `1` in Hypothesis R
  has no justification: the normalization of `T_N` (strip boundaries, weights) is a matter of
  convention. The paper's own Appendix A shows R fails if the strip parameter is changed.

### 3.2 Closed-form identities checked numerically (`numerics/checks.py`)

- The Gamma factorization (4.4) and the zeta functional-equation step in (2.12): relative error
  about 10⁻³¹.
- The Euler product and the residue `N/φ(N)` in Lemma 4.3.
- `δ_N` at `N = 30030` (0.43231) and the count of 905 unordered Goldbach pairs of 30030.

All agree with the paper.

---

## 4. Numerical test of Hypothesis R (`numerics/`)

### 4.1 Method

The paper's identities express `⟨T_N v_F, v_G⟩` for weight functions `F, G` using prime data only:

```
⟨T_N v_F, v_G⟩ = Σ_{n≠m, (nm,N)=1} Λ(n)Λ(m) Φ_F(n) Φ_G(m)/√(nm) · [1_{n≡m (N)} − 1_{n≡−m (N)}]
                 − Σ_k 𝔖(kN) · (Hardy–Littlewood model integrals)
⟨v_F, v_G⟩     = (1/2π) ∫ F G / (t^{−2α} + t^{−2β}) dt/t,     α = 1/log N,  β = 1/8.
```

Restricting to a finite-dimensional space of piecewise-constant weights gives a matrix whose
largest eigenvalue in absolute value is a **lower bound** for `‖T_N‖` (Rayleigh–Ritz). No
L-functions are needed. Individual matrix entries were cross-checked against independent
brute-force code (`numerics/bruteforce.py`), and the result is stable under grid refinement.

### 4.2 Results

At `N = 30030` the lower bound is `0.75–0.78 · δ_N` (scales up to `32N … 256N`), consistent with
the paper's own finite-model figure `0.827`.

Sweep over powers of two (scales up to `256N`; file `numerics/sweep_pow2_results.txt`):

| N | 𝔖(N) | δ_N | lower bound for ‖T_N‖ | ratio to δ_N |
|---|---|---|---|---|
| 2^15 = 32768 | 1.320 | 0.2128 | 0.2514 | **1.18** |
| 2^16 = 65536 | 1.320 | 0.1658 | 0.2330 | **1.41** |
| 2^17 = 131072 | 1.320 | 0.1284 | 0.1261 | 0.98 |
| 2^18 = 262144 | 1.320 | 0.0989 | 0.1042 | **1.05** |
| 2^19 = 524288 | 1.320 | 0.0758 | 0.0895 | **1.18** |

A ratio above 1 means `‖T_N‖ > δ_N`, i.e. Hypothesis R fails at that `N`. At `N = 2^15` the bound
grows with the range of scales included: 0.845 (to 64N), 1.028 (to 128N), 1.191 (to 256N).

### 4.3 Caveats

- This is my own code, resting on the paper's identities (and on GRH(N), which is needed for `T_N`
  to exist). It has not been independently reviewed.
- Finitely many `N` cannot refute a hypothesis stated for "all sufficiently large `N`".
- The bounds are *lower* bounds, so they cannot confirm Hypothesis S. They are consistent with it:
  the bound falls from 0.25 to 0.09 while `𝔖(N) ≈ 1.32`.
- The extremal test vectors couple small scales (`t` from 10 to `N/2`) to large scales
  (`64N–256N`). In arithmetic terms they measure discrepancies between residue classes `±n mod N`.

### 4.4 Second round: certified counterexamples, a survey, and a model

Details and derivations are in `HYPOTHESES.md` §4.

**Certified.** `numerics/certify_R.py` fixes an explicit piecewise-linear test function and encloses
its Rayleigh quotient with interval arithmetic (prime sums exactly, model integrals from closed-form
antiderivatives, `C₂` with a tail bound).

| N | scales | certified lower bound for ‖T_N‖ | ratio to δ_N |
|---|---|---|---|
| 22028 | up to 64N | 0.291357 | **1.1899** |
| 23554 | up to 128N | 0.275404 | **1.1515** |
| 32768 | up to 256N | 0.251324 | **1.1809** |
| 40244 | up to 128N | 0.241863 | **1.2230** |
| 52604 | up to 128N | 0.206393 | **1.1494** |
| 65536 | up to 64N | 0.218801 | **1.3198** |
| 89882 | up to 128N | 0.182166 | **1.1811** |
| 524288 | up to 64N | 0.089138 | **1.1752** |

22028 is the first even integer above the paper's threshold `e¹⁰`.

**Survey.** Forty even `N` between 22028 and 300000 (`numerics/survey.py`): the floating-point lower
bound exceeds `δ_N` for 13 of the 24 moduli not divisible by 3 and for none of the 16 divisible
by 3; its mean is 1.02 and 0.79 in the two classes. These are lower bounds from one fixed trial
space: with a larger one the bound for `N = 187740`, a multiple of 3, rises from 0.94 to 1.03.

**Model.** The norm is carried by pairs (small prime `n`, prime `kN ± n`). A second-moment
computation with Hardy–Littlewood densities gives the order `δ_N` exactly, and a limiting constant
`‖T_N‖/δ_N → 0.935` for powers of two and `0.81` for `N` divisible by 3, approached very slowly and
with fluctuations of relative size about `0.6/√(log N)`. Treating primes as independent gives
1.096 and 0.949 instead; the difference is a singular-series correlation, checked directly on prime
data (`numerics/signed_variance.py`).

### 4.5 Running the scripts

Python 3 with `numpy`, `scipy`, `mpmath`.

```
python3 numerics/checks.py
python3 numerics/ritz3.py 32768 65536 hi=256 r=0.1 M=501
python3 numerics/ritz2.py 30030 hi=64 r=0.035
python3 numerics/bruteforce.py numerics 32768 128
python3 numerics/diag.py numerics 32768 256
python3 numerics/certify_R.py 65536 hi=64        # writes witness_65536.json in the current directory
```

- `ritz.py`: first version (scales `≥ N/16` only).
- `ritz2.py`: includes small scales; returns the matrices.
- `ritz3.py`: memory-lean version used for the sweep.
- `bruteforce.py`: independent recomputation of single matrix entries.
- `diag.py`: shows where the extremal vectors are supported.
- `certify_R.py`: the interval-arithmetic certificate; writes `witness_<N>.json`.
- `survey.py`: the 40-modulus survey (`survey_results.txt`).
- `model.py`, `model_asymptotic.py`: the second-moment model on the same cells, and for huge `N`.
- `singular_deficit.py`, `signed_variance.py`, `pair_variance.py`: the correlation correction,
  from the singular series and from prime data.
- `mc_bias.py`: Monte Carlo of the independent model.
- `check_beta_model.py`: the contour-integral form of the model term against its real-variable
  form, for general test functions (agreement to `4·10⁻¹⁰`).
- `goldbach_margin.py`: `c_φ`, `Q_φ` for the concrete weight of `StdWeight.lean`, and the observed
  range of `G(N)/(c_φ𝔖(N))`.
- `check_character_shift.py`: the contour shift for the character sums, checked at moduli 5 and 8.

---

## 5. The reported proof of GRH and why it does not help

**Status.** Web sources (checked 28 November 2026) report that Levent Alpöge announced on
20 November 2026 a Claude-assisted proof of RH and of GRH for Dirichlet L-functions, released as a
Lean development, and that the Lean FRO and Mathlib Initiative certified it; a shorter rewrite
followed on 25 November. I did not inspect the Lean source. I read Michael Rubinstein's 45-page
outline of the shortened proof.

**Method, briefly.** The proof establishes a one-sided upper bound for a smoothed sum over primes
inert in an imaginary quadratic field, using Chebyshev's principle (a nonzero algebraic integer
with prescribed divisibility and controlled size) applied to Gram determinants of derivatives of
CM theta functions. Landau's positivity lemma then excludes zeros off the critical line.

**Why it does not reach Hypothesis S.**

1. It bounds a *linear* sum over single primes; S concerns *pairs* of primes.
2. It selects primes by their splitting in a CM field; "`N − p` is prime" is not a condition of
   that kind.
3. It works for a fixed modulus as the length tends to infinity; S needs modulus comparable to the
   length.
4. It gives upper bounds on prime counts; Goldbach needs a lower bound on a pair count.
5. It uses, and yields, no information about how zeros of different L-functions are correlated.

With GRH a theorem, the paper's result reads "Hypothesis S ⟹ Goldbach for large even `N`".

*Update (fourth session, 29 November).* The independent verification pages (A. Sutherland,
M. Rubinstein) give the verified statement as `LFunction_eq_zero_re : ∀ (N : ℕ) [NeZero N]
(χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 →
s.re = 1 / 2` (Lean v4.33.1, Mathlib v4.33.1, standard axioms), which is exactly `∀ N, GRHmod N`
here; see `Final.lean` (`GRHDirichletAll`, `GRHmod_of_GRHDirichletAll`) and `REPORT.md` §2.

Sources:
- <https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/>
- <https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf>
- <https://en.wikipedia.org/wiki/Alp%C3%B6ge's_proof_of_the_Riemann_hypothesis>
- <https://arxiv.org/pdf/2606.05224> (Li–Liu, *Theorem (1+1.9) on the Goldbach Conjecture*)

---

## 6. The Lean formalization

### 6.1 Building

Requirements: [elan](https://github.com/leanprover/elan). The project pins Lean `v4.30.0` and
Mathlib `v4.30.0` (`lean-toolchain`, `lake-manifest.json`).

```
lake exe cache get     # downloads the prebuilt Mathlib (several GB unpacked); do this first
lake build             # about 1–2 minutes per file after that
```

Do **not** run `lake build` before `lake exe cache get`, or Lean will try to compile Mathlib from
source. The `.lake/` directory is not in the repository.

A successful build prints only `#print axioms` lines, each listing exactly
`[propext, Classical.choice, Quot.sound]`.

### 6.2 Files

All declarations are in `namespace GoldbachConditional`.

| File | Lines | Paper | Content |
|---|---|---|---|
| `GoldbachConditional.lean` | 755 | Thm 6.1, Thms 1.1/1.2, §2.5.3 | Zero–norm dictionary; spectral lemma for compact self-adjoint operators; master estimate; Theorems 1.1 and 1.2 from the operator package (`AnalyticInput`); removal of proper prime powers; `goldbach_of_hypothesis_R/S`. |
| `Section3.lean` | 286 | Lemma 3.1 | `finite_projection`: `G(N) = D(N) − P(N)` for every `N > 2`; `0 ≤ P ≤ D`. |
| `Section4Gamma.lean` | 233 | Lemma 4.2, eq. (2.12) | `Kminus_eq`: Gamma factorization of the Beta model; `zeta_mul_Kminus_eq`: its continued form. |
| `SingularSeries.lean` | 291 | Lemma 4.3 | Twin-prime constant `C2` (with proved convergence of its partial products), `1/2 < C2 ≤ 1`, `𝔖(N) > 1`, `𝔖(N) ≤ N/φ(N)` for even `N`. |
| `DensitySeries.lean` | 260 | Lemma 4.3 | `tsum_singularSeries_mul`: `Σ 𝔖(kN) k^{−w} = 𝔖(N) ζ(w) P_N(w)` for `Re w > 1`; convergence of `P_N(w)`. |
| `MellinDecay.lean` | 167 | eq. (7.1) | For weights supported in `[1/3, 2/3]`: the Mellin transform of `√u·φ(u)` converges (continuous `φ`) and is integrable on vertical lines (`C²` weights). |
| `Section7Diagonal.lean` | 310 | Lemma 7.2, eq. (7.5) | `mellinPair_DNker`: the diagonal Mellin evaluation, for every `σ > 0`. Also defines `DNker`, `PhiW`, `PhiM`, `mellinPair`. |
| `Section7Character.lean` | 359 | Lemma 7.1, eq. (7.3) | `mellinPair_PNker`: the character-sum Mellin formula on any line `σ > 1/2`, unconditionally. Also defines `gchi`, `PNker`. |
| `BetaKernels.lean` | 24 | eq. (7.4) | Definitions of `cphi`, `C0`, `J0`, `H0`. |
| `Section7Samples.lean` | 86 | eq. (7.11) | `H0(1) = −c_φ`, `H0(k) = 0` for `k ≥ 2`, and `Σ_{k≥1} 𝔖(kN) H0(k) = −c_φ 𝔖(N)`. |
| `Section7Mass.lean` | 201 | eq. (7.10) | `∫ C0 = (∫φ)²/2`, `∫ J0 = (∫φ)²`, hence `∫ H0 = 0`. |
| `Sections3to7.lean` | 216 | Prop 4.4, Prop 7.3 | Definitions `GRHmod`, `KNker`; the structure `RemainingAnalysis` (what is still assumed); the glue `residual_identity`; the top-level `goldbach_of_remaining_S/R`. |
| `PairForm.lean` | 660 | (2.34), (2.37), Thm 7.1 in real variables | The prime-pair form `pairForm` and the norm `hardyNormSq`; `pairForm_goldbachTest`: the form at the Goldbach test function is `c_φ𝔖(N) − G(N)`; `hardyNormSq_goldbachTest_le`; **`goldbach_of_pairForm_le`** and its variants (`…oneSidedBound`, `…windowBound`, `…twoSidedBound_delta`); `pairForm_le_iff_Gcorr_ge`. No GRH, no analytic hypothesis. |
| `OneSided.lean` | 162 | Thm 6.1, one-sided | `re_inner_le_of_eigenvalues_le`: for a compact self-adjoint operator, eigenvalues `≤ M` give `Re⟨x,Tx⟩ ≤ M‖x‖²`; `goldbach_of_positiveSpectrumBound`. |
| `StdWeight.lean` | 137 | the weight `φ` | A concrete weight `stdWeight` (Mathlib's smooth bump centred at `1/2`), its properties, `c_φ ≥ 1/6`, and `goldbach_of_pairForm_le_stdWeight`: the final statement with the inequality as its only hypothesis. |
| `Sharp.lean` (fourth session) | 128 | Thm 1.1 | Hypothesis S with a *constant* `h₀ ≥ 2Q/c_φ + 1` (fixed relative zero-free width) suffices, in the paper's `ZeroFree` language; a weight vanishing on `[1/2, ∞)` gives `G(N) = 0`. |
| `Final.lean` (fourth session) | 141 | — | The paper-faithful theorems specialised to `stdWeight`; `GRHDirichletAll` (GRH in its verified Lean shape) with `GRHmod_of_GRHDirichletAll`; end-to-end statements `goldbach_of_GRH_positiveSpectrumBound_stdWeight`, `goldbach_of_GRH_S_stdWeight`. |

`Section4Gamma`, `SingularSeries`, `MellinDecay`, `DensitySeries` and `Section7Mass` were written
by subagents from a precise brief; each was rebuilt and audited for `sorry` and axioms afterwards.
For `PairForm`, `OneSided` and `StdWeight` I wrote the definitions and statements and subagents
supplied the proofs; I checked that the statements were unchanged and rebuilt the files.
`Sharp` and `Final` were added by the fourth session after merging; the whole project was rebuilt
afterwards (see `REPORT.md` §9).

### 6.3 The top-level theorems

**The short one (second round).** `goldbach_of_pairForm_le` in `PairForm.lean`:

```
theorem goldbach_of_pairForm_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (hsym : ∀ u, φ (1 - u) = φ u)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ * Qphi φ < cphi φ)
    (hyp : ∃ N₀, ∀ N, N₀ ≤ N → Even N →
      pairForm N (goldbachTest φ N) ≤ κ * singularSeries N * hardyNormSq N (goldbachTest φ N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N
```

Here `pairForm N ψ` is the explicit sum over prime pairs `n ≡ ±m (mod N)` minus the
Hardy–Littlewood model, and `hardyNormSq N ψ` is an explicit weighted integral (both written out in
`HYPOTHESES.md` §2). The hypothesis `hyp` is the only unproved input. There is no GRH, no
operator and no contour integral in the statement or the proof. By `pairForm_le_iff_Gcorr_ge`,
`hyp` is equivalent to `G(N) ≥ (c_φ − κ‖ψ_N‖²)𝔖(N)`, so this theorem makes precise that the
construction reduces Goldbach to a lower bound for the weighted Goldbach count and to nothing
weaker. `goldbach_of_pairForm_le_stdWeight` (in `StdWeight.lean`) is the same theorem for an explicit
weight, so that nothing but the inequality is assumed; for that weight `c_φ ≈ 0.2343`,
`Q_φ ≈ 12.49`, and any `0 ≤ κ < 0.0187` is admissible (numerical values, `numerics/goldbach_margin.py`).

**The one that follows the paper.** `goldbach_of_remaining_S` (in `Sections3to7.lean`) concludes

```
∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N
```

from the following hypotheses:

- **On the weight `φ`:** smooth; supported in `[1/3, 2/3]`; `φ(1−u) = φ(u)`; `0 ≤ φ ≤ 1`;
  `c_φ > 0`.
- **GRH:** `GRHmod N` for all large even `N`. `GRHmod` is this project's formulation: every zero of
  every Dirichlet L-function mod `N` in the critical strip has real part 1/2.
- **Hypothesis S:** `ZeroFree (T N) (delta 𝔖 N) (eta 𝔖 h N)` with `h → ∞` and `η_N ≤ 1/4`
  eventually.
- **`RemainingAnalysis`:** the unformalized analysis, listed next.

### 6.4 What is still assumed

For `goldbach_of_pairForm_le`: only the inequality `hyp` above.

For the paper-faithful `goldbach_of_remaining_S/R`: GRH, the spectral hypothesis, and the structure
`RemainingAnalysis` below. These analytic statements are standard and I believe them true; they
are needed only to identify `pairForm` with the quadratic form of the paper's `T_N`.

| Field | Paper | What it says | What a proof needs |
|---|---|---|---|
| `contour_shift` | Lemma 7.1 / 3.5 | Under GRH(N), the character integral on the line `σ` equals the one on `Re s = 1`. (The value on `Re s = 1` is proved.) | Growth bounds for `L′/L` from the Hadamard product. |
| `beta_contour_shift` | Lemma 7.2, (7.8), (7.12) | The model integral equals the sampled sum `Σ 𝔖(kN) H0(k)`. (The value of that sum is proved.) | The Beta–Mellin relation and growth bounds for `ζ` in the critical strip. |
| `compact`, `selfAdjoint` | Prop 5.3 | `T_N` is compact and self-adjoint. | A Hardy space on a strip; Hilbert–Schmidt operators. |
| `norm_v` | Prop 7.4 | `‖v_N‖² ≤ Q`. | A Paley–Wiener theorem on a strip. |
| `quadratic_form` | Thm 7.1 | `⟨T_N v_N, v_N⟩` equals the residual integral. | Reproducing kernels of that Hardy space. |

None of the required theory is in Mathlib `v4.30.0`.

### 6.5 Caveats

- **The assumed statements are transcriptions.** The fields of `RemainingAnalysis`, the kernel
  definitions (`PNker`, `DNker`, `KNker`, `mellinPair`) and `GRHmod` were written from the paper
  and never tested by a proof. A misstatement cannot make the final theorem false, but it could
  make a hypothesis unprovable as written.
- **GRH is not linked in.** Nothing here imports the Alpöge–Claude development. *(Fourth session:
  the verified statement `LFunction_eq_zero_re` has exactly the shape of `GRHmod`, so the
  implication is the one-line `GRHmod_of_GRHDirichletAll` in `Final.lean`; what remains is porting
  this project to the Mathlib commit of that development, which pins Lean v4.33.1.)*
- **Only "sufficiently large".** The conclusion has an unspecified threshold `N₂`. The full
  conjecture needs explicit constants and a finite check below the threshold.
- **Concrete weight.** `StdWeight.lean` constructs one admissible `φ`. The paper-faithful theorems
  of `Sections3to7.lean` are still stated for an arbitrary admissible `φ`.
- **`X_N` is not formalized as a product.** Hypothesis R and the zero-free condition are stated
  factor by factor over the nonzero real eigenvalues, on the complex slice only. This assumes
  less than the paper's quaternionic statement, so the Lean theorems are at least as strong.

---

## 7. Hypothesis S

(See `HYPOTHESES.md` §5 for the second round: the four weakenings, the equivalence of the weakest
form with a lower bound for `G(N)`, and where each attempt at a proof stopped. See `ATTEMPTS.md`
for the third round: direct attempts at Goldbach that do not go through Hypothesis S.)

No proof was found, and none is expected with current methods. In arithmetic terms S says: for
all weight functions at all scales, the weighted count of prime pairs `(n, m)` with
`n ≡ ±m (mod N)` differs from the Hardy–Littlewood prediction by `o(𝔖(N))`.

Where each approach stops:

1. **GRH and the explicit formula** give `‖T_N‖ ≪ (log N)²`. GRH locates each zero; S needs the
   joint behaviour of zeros across all characters mod `N`.
2. **Mean values over characters** work when the character sum is shorter than `N` (only the
   diagonal survives). S needs length `≥ N`, where the off-diagonal terms are the prime-pair
   counts themselves.
3. **Circle method or sieves** on those pair counts hit the classical barriers for a single `N`.
   They give only an average over `N` (almost all even numbers are sums of two primes).
4. **A stronger standard conjecture.** By a heuristic estimate, Hardy–Littlewood with square-root
   error for each shift is not enough at scales above `N²`; cancellation among about `T/N` shifts
   is needed, which amounts to pair-correlation statements for zeros. This estimate was not
   checked rigorously.

What is provable: the quadratic form of `T_N` vanishes identically on weights supported below
`N/2` (a consequence of Lemma 3.1), and the averaged-over-`N` Goldbach statement is classical.

---

## 8. What is still needed

The mathematical obstacle is the inequality `hyp` of section 6.3, which is a lower bound for the
Goldbach count. `ATTEMPTS.md` §2 lists, for each route tried, the first statement that would have
to be proved; under GRH the cleanest are

- a level of distribution just beyond `√N` for `Λ(n)μ(N−n)` in the residue class `N`
  (`ATTEMPTS.md` §1.6), or
- Type II estimates for the sequence `N − mn` with `N^{2/5} ≤ m ≤ N^{1/2}` (§2, route C), or
- a bounded parity imbalance among the values `N − p` with no prime factor below `N^{0.18}` (§1.8),
  or
- cancellation of `μ ⊗ μ` along the long lines `dx + ey = N` (Hypothesis M, §4.1), or
- a ratios conjecture for Dirichlet L-functions, uniform in the conductor with a power saving
  (§4.4; from a 2026 preprint, unverified).

All of these are open, and none is known for a single `N` in any range.

Formalization that remains (it does not remove the obstacle), in rough order of tractability:

1. Bound `c_φ` and `Q_φ` for the concrete weight of `StdWeight.lean` rigorously in Lean (only
   `c_φ ≥ 1/6` is proved), so that the admissible `κ` is an explicit number.
2. Formalize Proposition A of `HYPOTHESES.md` (the paper's `T_N` has quadratic form `pairForm`).
   This needs the Beta–Mellin relation (7.8), growth bounds for `ζ` and `L′/L`, and the Hardy space
   of a strip; it would connect the paper's Hypothesis S to `OneSidedBound`.
3. Link `GRHmod` to the published Lean statement of GRH (needed only for item 2). *(The
   statements coincide; the link is a toolchain port, see section 6.5.)*

No further numerical work is proposed: numerical evidence about Hypothesis R at individual `N`
does not bear on a proof. (`REPORT.md` §5 records the fourth session's numerics: `‖T_N‖`
saturates in the scale range at about `1.2 δ_N`, the compression of `T_N` to scales `≤ N` is only
`0.04–0.19 δ_N`, and the Rayleigh quotient at the Goldbach vector is at most `0.04 δ_N` up to
`N = 2^24`.)

---

## 9. Repository layout

```
README.md                  this document
HYPOTHESES.md              second round: status of every remaining statement
ATTEMPTS.md                third round: direct attempts at a proof, and what each is missing
REPORT.md                  fourth session: GRH status, weakenings, the zero form, numerics
REMAINING.md               fourth session: layered account of what is still open
lakefile.toml              Lake project (one library per file)
lean-toolchain             leanprover/lean4:v4.30.0
lake-manifest.json         pinned dependency revisions (Mathlib v4.30.0)
李嘉旻_刘建亚.pdf           the Li–Liu preprint
*.lean                     the formalization (section 6.2)
numerics/                  Python scripts and results (section 4); the fourth session added
                           hiscan.py, block_sweep.py, goldbach_form.py, zerosum_check.py and
                           their *_results.txt (REPORT.md sections 4.4, 5 and 9)
```

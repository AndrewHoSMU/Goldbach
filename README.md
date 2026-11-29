# Goldbach: checking and formalizing the Li–Liu conditional proof

This repository records an attempt to verify, and partly formalize in Lean 4, the preprint

> Jiamin Li and Jianya Liu, *A conditional proof of the Goldbach conjecture* (63 pages, PDF dated 13 November 2026).

The work was done on 28–29 November 2026 in a single Claude Code session. This document describes
everything that was done, what was found, what is machine-checked, and what is not.

**The paper's PDF is not in this repository.** It is a third party's preprint and this repository
is public, so it was left out of the upload (see `.gitignore`). Put your own copy next to this file
if you want it alongside the code.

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
4. **Hypothesis R, as literally stated, appears to fail numerically** at several powers of two
   (section 4). Hypothesis S is consistent with the numerics.
5. **A proved GRH does not make Goldbach reachable by this route.** Web sources report a
   Lean-verified proof of GRH for Dirichlet L-functions (Alpöge–Claude, 20 November 2026). Its
   method does not help with Hypothesis S (section 5).
6. **Lean formalization:** 3,182 lines in 12 files, no `sorry`, standard axioms only. Everything in
   §§3–7 of the paper that current Mathlib can support is proved. Two contour shifts, the
   Hardy-space operator construction, and Hypothesis S itself remain assumptions (section 6).
7. **Hypothesis S was not proved**, and no route to a proof was found (section 7).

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

### 4.4 Running the scripts

Python 3 with `numpy`, `scipy`, `mpmath`.

```
python3 numerics/checks.py
python3 numerics/ritz3.py 32768 65536 hi=256 r=0.1 M=501
python3 numerics/ritz2.py 30030 hi=64 r=0.035
python3 numerics/bruteforce.py numerics 32768 128
python3 numerics/diag.py numerics 32768 256
```

- `ritz.py`: first version (scales `≥ N/16` only).
- `ritz2.py`: includes small scales; returns the matrices.
- `ritz3.py`: memory-lean version used for the sweep.
- `bruteforce.py`: independent recomputation of single matrix entries.
- `diag.py`: shows where the extremal vectors are supported.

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
| `Sections3to7.lean` | 210 | Prop 4.4, Prop 7.3 | Definitions `GRHmod`, `KNker`; the structure `RemainingAnalysis` (what is still assumed); the glue `residual_identity`; the top-level `goldbach_of_remaining_S/R`. |

`Section4Gamma`, `SingularSeries`, `MellinDecay`, `DensitySeries` and `Section7Mass` were written
by subagents from a precise brief; each was rebuilt and audited for `sorry` and axioms afterwards.

### 6.3 The top-level theorem

`goldbach_of_remaining_S` (in `Sections3to7.lean`) concludes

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

### 6.4 What is still assumed (`RemainingAnalysis`)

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
- **GRH is not linked in.** Nothing here imports the Alpöge–Claude development. Someone must show
  their statement implies `GRHmod`.
- **Only "sufficiently large".** The conclusion has an unspecified threshold `N₂`. The full
  conjecture needs explicit constants and a finite check below the threshold.
- **No concrete weight.** A specific `φ` with the required properties is not constructed.
- **`X_N` is not formalized as a product.** Hypothesis R and the zero-free condition are stated
  factor by factor over the nonzero real eigenvalues, on the complex slice only. This assumes
  less than the paper's quaternionic statement, so the Lean theorems are at least as strong.

---

## 7. Hypothesis S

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

## 8. Suggested next steps

In rough order of tractability:

1. Link `GRHmod` to the published Lean statement of GRH.
2. Construct a concrete weight `φ` in Lean.
3. The Beta–Mellin relation (7.8), which is the unconditional half of `beta_contour_shift`.
4. Growth bounds for `ζ` in the strip, then the rest of `beta_contour_shift`.
5. The Hadamard product and `L′/L` bounds under GRH, then `contour_shift`.
6. The Hardy space of a strip and the operator `T_N` (Props 5.3, 5.4, 7.4, Thm 7.1).
7. Extend the numerical experiment: larger `N`, larger scale ranges, and `N` with many small prime
   factors, to see how `‖T_N‖ / δ_N` behaves.

Hypothesis S is not on this list because it is the open problem itself.

---

## 9. Repository layout

```
README.md                  this document
lakefile.toml              Lake project (one library per file)
lean-toolchain             leanprover/lean4:v4.30.0
lake-manifest.json         pinned dependency revisions (Mathlib v4.30.0)
*.lean                     the formalization (section 6.2)
numerics/                  Python scripts and results (section 4)
```

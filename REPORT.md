# Report: an attempt to complete the Li–Liu route to the Goldbach conjecture

Date: 29 November 2026. Author of the work: a Claude Code session run by the repository owner, continuing the
session recorded in `README.md`. Everything stated as proved was machine-checked (Lean 4, Mathlib v4.30.0) or is an
elementary consequence of the paper's identities; everything numerical is reproducible from the scripts listed in §9;
everything taken from the literature carries a URL in §6. The conjecture was **not** proved. What follows is what
was found.

---

## 0. Summary

1. **GRH is now a theorem, and in exactly the form this project needs.** A Lean-verified proof of the Riemann
   Hypothesis and of GRH for all Dirichlet `L`-functions was announced on 20 November 2026 (Alpöge–Claude) and
   independently kernel-checked; the verified statement `LFunction_eq_zero_re` reads
   `∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → LFunction χ s = 0 → s.re = 1/2`,
   which is letter for letter this project's `GRHmod N` (§2). The Li–Liu theorem therefore now reads:
   *their analytic package + Hypothesis S ⟹ Goldbach for all large even N.* The toolchains differ (v4.33.1 vs
   v4.30.0), so the theorem cannot yet be imported; the interface is recorded as `GRHDirichletAll` in `Final.lean`.
2. **The spectral hypothesis can be weakened, but not below Goldbach itself.** A zero-free half-plane of *fixed*
   relative width (constant `h₀ = 2Q/c_φ + 1`), equivalently a constant-factor norm bound `Q‖T_N‖ ≤ θ c_φ 𝔖(N)`,
   already gives the theorem; the growth `h(N) → ∞` only buys the asymptotic (`Sharp.lean`, §3). A parallel
   session (§0.1) went further in Lean: one-sided, window-restricted, and finally GRH-free forms
   (`OneSided.lean`, `PairForm.lean`). Below all of them, the only further weakening is the single Rayleigh
   quotient at the Goldbach vector, and that *is* the weighted Goldbach statement. The framework has no
   hypothesis weaker than Goldbach from which Goldbach follows.
3. **The operator norm measures the wrong thing.** Rayleigh–Ritz numerics show `‖T_N‖ ≈ 1.2 δ_N` at `N = 2^15`,
   saturating as the scale range grows, driven by test vectors that couple scales `10 … N/2` with scales
   `64N … 1024N` (discrepancies of primes in the classes `±a (mod N)` far above `N`). The compression of `T_N` to
   scales `≤ N`, which is all the equation `n + m = N` can see, has norm only `0.04–0.19 δ_N` across
   `N = 2^13 … 2^22` (§5). Hypothesis R is numerically false, Hypothesis S numerically plausible.
4. **Under GRH the problem is exactly a pair-correlation statement for zeros of the odd characters mod N at
   Montgomery's `α = 1`, and it lives in the arithmetic lower-order term.** The identity is exact, the diagonal
   contains no prime terms (so it is explicit), and Goldbach for `N` is the inequality `Off(N) < Δ(N)` of §4. The
   literature confirms the placement: GRH plus a *ratios conjecture* uniform in the conductor implies the
   Hardy–Littlewood Goldbach asymptotic (Gou–Wang–Xu, 13 Nov 2026), while the single-modulus pair-correlation
   function is known only for moduli `q ≤ √x` (Kandhil–Languasco–Moree, 2026); Goldbach needs `q = N ≍ x`.
5. **Lean additions, all with standard axioms:** the constant-width theorems in the paper's own language
   (`Sharp.lean`), and `Final.lean` with the paper-faithful theorems specialised to the concrete weight, the GRH
   interface, and end-to-end statements whose GRH hypothesis is the verified one: 11 audited theorems; the full
   `lake build` of the merged project (17 libraries) passes (§9).
6. **What remains:** Hypothesis S, or its weakest form `G(N) ≥ ε𝔖(N)` (open, Goldbach-strength). After the merge the
   five analytic statements of `RemainingAnalysis` are needed only to identify the paper's `T_N` with the
   elementary prime-pair form, not for the implication to Goldbach. The honest conclusion is in §10.

### 0.1 What arrived in parallel

While this session ran, the repository on GitHub received four commits from another session working from the same
first-round state (`HYPOTHESES.md`, `ATTEMPTS.md`, `PairForm.lean`, `OneSided.lean`, `StdWeight.lean`, a second
round of numerics). They were pulled and merged before anything here was committed. In relation to this report:

* **Superseding.** `PairForm.lean` writes the quadratic form of `T_N` directly as an elementary sum over prime
  pairs and proves `goldbach_of_pairForm_le`: one inequality per `N`, *no GRH and no analytic package*, gives
  Goldbach for all large even `N`. `OneSided.lean` proves the one-sided, constant-factor form in the operator
  language. These are stronger than this session's constant-factor theorem, which was therefore dropped;
  `Sharp.lean` keeps only what is not covered (the fixed-width form in the paper's `ZeroFree` language, and the
  "weight must straddle 1/2" lemmas). `StdWeight.lean` is the same bump weight as this session's `Weight.lean`,
  with the extra bound `c_φ ≥ 1/6`; `Weight.lean` was dropped and `Final.lean` rebased on `stdWeight`.
* **Independent agreement.** `ATTEMPTS.md` §1.5 and route F state the same zero form of the problem as §4 here
  (diagonal given by the archimedean term; Goldbach as the `α = 1` off-diagonal pair sum), and §4.4 there cites
  the same Gou–Wang–Xu ratios-conjecture result. `HYPOTHESES.md` §5.2 reaches the same conclusion that the
  operator-norm route is wasteful (`‖T_N‖ < 0.025` needed, failing until `N ≈ 10^7`). `HYPOTHESES.md` §4 certifies
  by interval arithmetic that Hypothesis R fails at eight moduli and gives a second-moment model with
  `‖T_N‖/δ_N → 0.81–0.94`; §5.1 here, with lower bounds up to `hi = 2048`, is consistent with both.
* **Only here.** The verified GRH statement and its interface (§2, `GRHDirichletAll`); the scale-range saturation
  scans (§5.1); the Goldbach-block compression across `N` (§5.2); the Rayleigh quotient of the Goldbach vector
  across `N` and in windows (§5.3); the numerical verification of the zero identities at `N = 30`, including the
  "no prime terms" diagonal (§4.4); and the literature placement of §4.3 and §6.

---

## 1. What was done

The brief was: finish the remaining tasks if possible, weaken the hypotheses if they are too hard, search the
literature, and report regardless of outcome. Four tracks ran in parallel over the session:

* a literature search (two subagents; results in §2 and §6, all URLs opened);
* a numerical programme on the operator `T_N` (new scripts in `numerics/`; §5);
* Lean work on what is finishable: the concrete weight, the sharpened theorems, the GRH interface (§3, §9);
* a mathematical analysis of the hypothesis: how far it can be weakened, and what it is in terms of zeros (§3–4).

No attempt to prove Hypothesis S succeeded, and §7 records the dead ends.

---

## 2. GRH as a theorem

Facts, as read at the sources (§6 for the full list):

* L. Alpöge announced on 20 November 2026 (alpo.ge/remark.pdf) a Lean proof, found with Claude, of RH and of GRH
  for Dirichlet `L`-functions; only Lean was released.
* The Lean FRO and Mathlib Initiative certified the RH statement and proof on 21 November 2026. The five headline
  theorems, including the GRH ones, were independently checked by A. Sutherland (math.mit.edu/~drew/grh/, page
  updated 27 Nov 2026: Lean v4.33.1, Mathlib v4.33.1, axioms `propext`, `Classical.choice`, `Quot.sound` only, several
  independent kernels) and by M. Rubinstein. A shortened proof (Sernau et al., 25 Nov 2026) passed the same checks.
* Statements verified (Sutherland's page, quoted verbatim):
  - `LFunction_ne_zero_of_half_lt_re : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0`
  - `LFunction_eq_zero_re : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2`
  - and the primitive-character variant.
* There is no natural-language proof; the experts quoted in the press describe the text as hard to read, not as
  wrong. Nothing has been withdrawn.

This project's definition (`Sections3to7.lean`) is
`GRHmod N := ∀ [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2`.
So `(∀ N, GRHmod N)` is the verified statement with the quantifier over `N` moved outside. `Final.lean` now contains
`GRHDirichletAll` (the verified shape as a `Prop`), `GRHmod_of_GRHDirichletAll`, and the end-to-end theorems
`goldbach_of_GRH_positiveSpectrumBound_stdWeight`, `goldbach_of_GRH_S_stdWeight` whose GRH hypothesis is
`GRHDirichletAll`. Importing the actual theorem requires the two developments to share a Mathlib; that is a
porting task, not a mathematical one. (For the GRH-free chain of `PairForm.lean` none of this is needed.)

Consequence for the paper: "GRH" disappears from its hypotheses. Everything in §§3–7 of the paper that assumed
GRH(N) is now unconditional *in principle*, including the existence of `T_N`, Theorem 6.2 (`‖T_N‖ ≪ (log N)²`) and
the identity `c_φ𝔖(N) − G(N) = ⟨T_N v_N, v_N⟩`. Also, by Goldston's refinement of Hardy–Littlewood, the exceptional
set of even `N ≤ X` without a Goldbach representation is now unconditionally `≪ X^{1/2} log³ X` (§6, item 3c).

---

## 3. How far the spectral hypothesis can be weakened

Write, as in the paper and the Lean files,

    c_φ 𝔖(N) − G(N) = ⟨T_N v_N, v_N⟩,     Q_N = ‖v_N‖² ≤ Q,     δ_N = √(𝔖(N)/N) (log N)^{3/2}.

Everything below assumes the paper's analytic package (`RemainingAnalysis`), so that `T_N`, `v_N` exist and the
identity holds. Lean names refer to `Sharp.lean` and `Final.lean`.

### 3.1 A hierarchy of four statements

| | statement | gives | status |
|---|---|---|---|
| R | `‖T_N‖ ≤ δ_N` | `G = c_φ𝔖 + O(δ_N)` | numerically false at `2^15, 2^16, 2^18, 2^19` (ratios up to 1.4; §5.1) |
| S | `‖T_N‖ ≤ 𝔖(N)/(2h(N)√(1−η_N))`, `h → ∞` | `G ~ c_φ𝔖` | consistent with all numerics; open |
| S_const | `Q‖T_N‖ ≤ θ c_φ 𝔖(N)` for one fixed `θ < 1` | `G ≥ (1−θ) c_φ 𝔖 > 0` | open; one-sided form `goldbach_of_positiveSpectrumBound` (`OneSided.lean`); fixed-width form `goldbach_of_hypothesis_S_const` (`Sharp.lean`) |
| S_v | `⟨T_N v_N, v_N⟩ < c_φ 𝔖(N)` | `G > 0` | *is* the weighted Goldbach statement for `N`; GRH-free form `goldbach_of_pairForm_le` (`PairForm.lean`) |

Each line implies the next. The step from S to S_const costs nothing: in the proof of the paper's Theorem 1.1 the
growth `h(N) → ∞` is used only to get `h(N) ≥ 2Q/c_φ + 1` eventually (`G_lower_bound_of_S_eventually`). Hence

> **Observation 1 (fixed width suffices).** A zero-free half-plane of *fixed* relative width
> `η_N = h₀² (log N)³/(N 𝔖(N))` with the constant `h₀ = 2Q/c_φ + 1` already gives Goldbach for all large even `N`
> (`goldbach_of_hypothesis_S_const`, `goldbach_of_remaining_S_const_stdWeight`). Equivalently, any bound
> `‖T_N‖ ≤ θ (c_φ/Q) 𝔖(N)` with `θ < 1`; and by `OneSided.lean` only the eigenvalues above `θ (c_φ/Q) 𝔖(N)`
> have to be excluded.

For the concrete weight `stdWeight` of `StdWeight.lean` (Mathlib's bump centred at `1/2`, radii `1/12` and `1/6`;
the scripts call it `phi0`) the constants are `c_φ₀ = 0.2343` (and `∫φ₀ = 1/4`) and `Q_∞ := (e²/2π)∫|Φ₀ − uΦ₀′|² du/u = 12.49` (the `N → ∞`
value of `Q_N`, paper (2.38); the finite-`N` values grow from `Q_N = 7.1` at `2^15` to `10.3` at `2^24`), so the
sufficient bound is `‖T_N‖ ≤ 0.0188·𝔖(N)` asymptotically, `‖T_N‖ ≤ c_φ₀𝔖(N)/Q_N = 0.043 … 0.030` in the computed
range. `Q` is large because the bump has a steep transition (`Q` is a ratio of `∫(φ/2 − uφ′)²` to `∫φ²`); a flatter
admissible weight would improve the constant by a small factor, not its order. Since numerically `‖T_N‖ ≈ 1.2 δ_N`,
S_const can only begin to hold once `1.2 δ_N < c_φ₀𝔖(N)/Q_N`, i.e. for `N ≳ 2^23 ≈ 10^7` — so S_const is a
statement about a range in which the operator norm itself is out of computational reach (§5.3).

The last step, S_const ⟹ S_v, is where all the slack is: S_const bounds the form on *every* unit vector, S_v on
one. §5 quantifies the gap: the operator norm is `≥ 1.2 δ_N`, the norm of the Goldbach block is `≤ 0.19 δ_N`, and
the Rayleigh quotient at `v_N` itself is between `0.001 δ_N` and `0.033 δ_N` for `N = 2^10 … 2^24`, of root-mean-square
size `0.009–0.016 δ_N` over windows of consecutive even `N` near `10^4, 10^5, 10^6, 10^7, 2^24`, with maximum `0.063 δ_N`;
it never comes within a factor 15 of `δ_N`, let alone of the sufficient threshold.

### 3.2 What cannot be weakened

S_v is not a hypothesis but a restatement: by Lemma 3.1 (`finite_projection`) and the residual identity,

    ⟨T_N v_N, v_N⟩ < c_φ 𝔖(N)  ⟺  P(N) < D(N)  ⟺  G(N) > 0.

Hence every hypothesis H in the framework with "H ⟹ Goldbach for N" satisfies H ⟹ S_v(N): the framework offers
no statement *weaker than Goldbach itself* from which Goldbach follows. What it offers is a family of
stronger-but-structured statements (bounds on `T_N` restricted to larger and larger subspaces containing `v_N`),
and the choice of subspace is the only freedom. Three further points.

* **Scales above `N` are irrelevant to Goldbach.** The weight is supported in `[1/3, 2/3]`, so `v_N` involves only
  scales `t = Nu ∈ [N/3, 2N/3]` (in the Fourier–Laplace picture of the paper's Lemma 5.2, `v_N` is a density with
  compact support in a window of `log t`). The compression of `T_N` to test functions at scale `≤ N` — the
  "Goldbach block" — controls `⟨T_N v_N, v_N⟩`. On that block the arithmetic part contains only pairs with
  `n + m = N` (`pairForm_of_window` in `PairForm.lean` proves this for the window `[N/3, 2N/3]`, and
  `goldbach_of_windowBound` draws the conclusion; `Gcorr_eq_zero_of_vanish_half` shows that even these pairs
  disappear when the weight stays below `N/2`; then `P(N) = D(N)` exactly, `Pmom_eq_Dmom_of_vanish_half`). The large-scale couplings that push `‖T_N‖` above
  `δ_N` measure discrepancies of primes in the classes `±a (mod N)` at heights `64N–1024N` — primes in
  progressions with modulus about a hundredth of the length, a different problem.
* **Positivity gives nothing beyond the trivial inequality.** `T_N = 𝒫_N − 𝒟_N − 𝒦_N` with `𝒫_N ≥ 0` (a Gram operator
  of rank `φ(N)/2`) and `𝒟_N ≥ 0`. The consequence of positivity at the Goldbach vector is `0 ≤ P(N) ≤ D(N)`,
  i.e. `0 ≤ G(N) ≤ D(N)` (the paper's (3.1), `Pmom_le_Dmom`). The trace bound `tr 𝒫_N ≪ (log N)²` (paper,
  Prop. 6.5) gives `P(N) ≤ Q·tr 𝒫_N ≍ (log N)²`, a full `log N` weaker than the trivial `P(N) ≤ D(N) ≍ log N`.
  The three operators each have norm `≍ log N` or `(log N)²`, and S says they cancel to `O(N^{-1/2+ε})`; no
  operator inequality among them is available without arithmetic input of Goldbach strength.
* **A one-sided hypothesis is a valid weakening but does not change the difficulty.** Goldbach needs only
  `λ_max`-type control (`⟨T_N v_N,v_N⟩ < c_φ𝔖`), not `|⟨T_N v_N,v_N⟩|` small; `OneSided.lean` formalises this
  (`goldbach_of_positiveSpectrumBound`). But the positive part of `T_N` comes from `𝒫_N`, whose top eigenvalue is
  at least `P(N)/Q ≍ log N` before the subtraction of `𝒟_N + 𝒦_N`, so one-sidedness buys nothing structurally.

---

## 4. The problem written in terms of zeros only

The Hardy space, the Beta model and the quaternionic function are packaging. Under GRH(N) — now a theorem — the
statement can be written with the zeros alone, and the known theory of pair correlation then says exactly where the
barrier is. (The parallel session reached the same form independently: `ATTEMPTS.md` §1.5 and route F in §2
there. What is added here is the explicit bookkeeping of §4.1–4.2, the placement in §4.3, and the numerical
verification of §4.4.)

### 4.1 An exact identity

Fix the weight `φ` and put `Φ̃(w) = ∫ φ(u) u^{w−1/2} du` (the paper's Mellin transform of `Φ = √u φ`). For an odd
character `χ` mod `N` induced by the primitive `χ*` of conductor `q`, the explicit formula applied to
`f(x) = φ(x/N)/√N` gives

    P_χ = N^{-1/2} Σ_{(n,N)=1} Λ(n) χ(n) φ(n/N)
        = − Σ_ρ N^{ρ−1/2} Φ̃(ρ − 1/2)                                  (nontrivial zeros of L(s, χ*))
          − Σ_{k≥0} N^{−2k−3/2} Φ̃(−2k − 3/2)                          (trivial zeros s = −1, −3, …)
          − N^{-1/2} Σ_{p|N, p∤q} Σ_j log p · χ*(p^j) φ(p^j/N)            (Euler factors removed by imprimitivity).

With `ρ = 1/2 + iγ` the first sum is `−Σ_γ N^{iγ} Φ̃(iγ)`; the other two terms are `O(ω(N) log N/√N)` and are
written `E_χ`. (The identity is checked numerically at `N = 30` in §4.4.) Inserting it into the Lean-verified
Lemma 3.1, `G(N) = D(N) − (2/φ(N)) Σ_{χ odd} |P_χ|²`, and separating equal from unequal zeros:

    G(N) = [D(N) − Diag(N)] − Off(N) + O(E),

    Diag(N) = (2/φ(N)) Σ_{χ odd} Σ_γ |Φ̃(iγ)|²,
    Off(N)  = (2/φ(N)) Σ_{χ odd} Σ_{γ ≠ γ′} N^{i(γ−γ′)} Φ̃(iγ) conj Φ̃(iγ′).

### 4.2 The diagonal is explicit: it contains no primes

Apply the (unconditional) Weil explicit formula for `L(s, χ*)` to the even test function `h(t) = |Φ̃(it)|²`. Its
Fourier transform is the autocorrelation of `ψ(x) = Φ(e^x)`, supported in `|y| ≤ log 2` because
`supp φ ⊂ [1/3, 2/3]`; the prime terms of the explicit formula are evaluated at `y = log n` and therefore vanish for
every `n ≥ 2`. Hence, for an odd character (gamma factor `Γ((s+1)/2)`, zero density `(1/2π)[log(q/π) + Re ψ(3/4 + it/2)]`),

    Σ_γ |Φ̃(iγ)|² = (1/2π) ∫ |Φ̃(it)|² [ log(q_χ/π) + Re ψ(3/4 + it/2) ] dt      (ψ = Γ′/Γ),

and since `(1/2π)∫|Φ̃(it)|² dt = ∫ φ² = c_φ`,

    Diag(N) = c_φ · ⟨log q_χ⟩_{χ odd} + (1/2π) ∫ |Φ̃(it)|² [Re ψ(3/4 + it/2) − log π] dt.

The average log-conductor over odd characters is `log N − O(Σ_{p|N} log p/(p−1))`. On the other side the prime
number theorem (unconditionally; with error `O(N^{-1/2} log² N)` under RH) gives
`D(N) = c_φ log N + ∫ φ(u)² log u du + o(1)`. So `Δ(N) := D(N) − Diag(N)` is an explicit quantity of size
`O(log log N)` whose only arithmetic input is the factorisation of `N`, and

> **Observation 2.** Under GRH(N), Goldbach for `N` (with weight `φ`) is *exactly* the inequality
>
>     Off(N) < Δ(N) + O(E),
>
> and the Hardy–Littlewood prediction `G(N) ≈ c_φ 𝔖(N)` is the statement `Off(N) ≈ Δ(N) − c_φ 𝔖(N)`. Here
> `Off(N)` is the off-diagonal pair sum of zeros of the odd Dirichlet `L`-functions mod `N`, averaged over the
> characters, tested against `N^{i(γ−γ′)}` with a smooth envelope in each height.

### 4.3 Where this sits in the known theory

* **This is Montgomery's `F(α)` at `α = 1`.** The phase `N^{i(γ−γ′)} = e^{i(γ−γ′) log N}` oscillates once per mean
  zero spacing `2π/log N` of the family (the conductor `≈ N` plays the role of the height `T`). In Montgomery's
  normalisation this is the pair-correlation form factor exactly at `α = 1`: the edge of what explicit formulas
  with sums of length `N` reach, and the point where the off-diagonal terms stop being controlled by the diagonal
  and start encoding prime-pair correlations. For `|α| < 1` the analogue is a theorem: only `n = m` survives
  orthogonality, which is Lemma 3.1 for weights below `N/2` (`Pmom_eq_Dmom_of_vanish_half`).
* **It is a lower-order term.** At `α = 1` the leading (GUE) prediction for the off-diagonal sum is `0`; `F(1) = 1`
  is carried by the diagonal. Goldbach lives entirely in the *arithmetic lower-order term* of the χ-averaged pair
  correlation — the level at which the singular series enters the Bogomolny–Keating formula and the Conrey–Snaith
  ratios conjecture. This is why the one published implication of the required type uses ratios-level input:
  Gou–Wang–Xu (arXiv:2611.18825, 13 Nov 2026) prove that GRH plus a ratios conjecture for `χ mod q`, uniform over
  all conductors `q` with a power saving, gives `Σ_{m+n=N} Λ(m)Λ(n) = N𝔖(N) + O(N^{1−ω+ε})` for every even `N`
  (§6, item 4). Their skeleton is the same orthogonality mod `N`; the conjectural input is the uniform ratios
  asymptotic for the family `{χ mod q : q | N}`. That conjecture implies Hypothesis S (it gives the full uniform
  asymptotic at every scale), but it is not weaker than S in any useful sense.
* **Single modulus is the barrier.** For the pair-correlation function of Dirichlet `L`-functions at a single
  modulus `q`, `F_q(x,T)`, the asymptotic is known under GRH only for `q ≤ √x` (Kandhil–Languasco–Moree, Math.
  Ann. 2026, Thm 3; Yıldırım 1991), with just an upper bound for `q ≤ x^{1−ε}` and the trivial bound beyond; their
  Conjecture 2 stops at `q ≤ x^{1−ε}`. Goldbach is the regime `q = N ≍ x`, outside even the conjecture. With an
  extra average over the conductor (`q ≤ Q`) the asymptotic large sieve reaches support `2 − ε` under GRH
  (Chandee–Lee–Liu–Radziwiłł 2014; Conrey–Iwaniec–Soundararajan) and beyond `2` unconditionally
  (Drappeau–Pratt–Radziwiłł 2023): averaging over moduli buys exactly the unit of support that a fixed `N` lacks.
  In our language, an *averaged* Hypothesis S (over `N ∈ [X, 2X]`) is plausibly provable by the dispersion
  method — but it would only reproduce the exceptional-set theorems already known.
* **Siegel zeros (now moot).** For an odd real character `χ` mod `q | N` one has `χ(n)χ(N − n) = χ(−1) = −1` on the
  Goldbach pairs, so an exceptional zero `β` would contribute `−(nm)^{β−1} ≈ −1` to the local pair density: an odd
  Siegel zero of conductor dividing `N` *depletes* the Goldbach count of `N` (cf. Matomäki–Merikoski 2023, whose
  correction term carries the sign `χ(−1)`). GRH removes this; under GRH all terms `N^{ρ−1/2}` are unimodular.

### 4.4 The identity at `N = 30`

`numerics/zerosum_check.py` makes §4.1 concrete at `N = 30` (`φ(30) = 8`, four odd characters: the character of
conductor 3, the two quartic characters of conductor 5, and their product of conductor 15 with the quadratic
character). It computes the exact finite sums `P_χ`, `D(30)`, `G(30)`; finds the zeros of the three primitive
`L`-functions on the critical line through the completed function (sign changes of `Λ(1/2+it,χ)/√ε(χ)`, counts
checked against the Riemann–von Mangoldt formula); and evaluates the zero sum, the trivial-zero sum and the
Euler-factor terms of §4.1. (A first run with the Mathlib bump `phi0` and zeros to height 45 agreed only to
`0.01–0.04`, because `|Φ̃(it)|` of that bump still has size `0.01` at `t = 45`; the final run uses the log-Gaussian
weight `φ(u) = exp(−(log 2u)²/(2·0.045²))` on `(1/3, 2/3)`, for which `|Φ̃(130i)| = 3·10⁻⁹`, and zeros to height 130:
130, 151, 151 and 196 zeros for the four characters, matching the Riemann–von Mangoldt counts 129.4, 150.6, 150.6,
196.0.) Output in `numerics/zerosum_results.txt`:

| character | exact `P_χ` | explicit formula, zeros to 45 / 90 / 130 (error) | `Σ_γ |Φ̃(iγ)|²` vs archimedean integral |
|---|---|---|---|
| conductor 3 | −0.0078267 | 1.7·10⁻³ / 3.2·10⁻⁶ / **5.9·10⁻⁹** | 0.0566626368 = 0.0566626368 (1.8·10⁻¹⁷) |
| conductor 5 | −5.5·10⁻⁷ + 0.0078272 i | 2.6·10⁻² / 1.7·10⁻⁵ / **3.6·10⁻⁹** | 0.0770447867 = 0.0770447867 (2.2·10⁻¹⁷) |
| conductor 5, conjugate | conjugate | same | same |
| conductor 15 | +0.0078278 | 4.9·10⁻³ / 1.2·10⁻⁵ / **1.3·10⁻⁹** | 0.1208798631 = 0.1208798631 (3.2·10⁻¹⁷) |

So the explicit formula of §4.1 reproduces each `P_χ` to one part in `10⁹` (the residual is the tail beyond height
130), and the diagonal of §4.2 is given by the archimedean integral alone to machine precision: there are indeed no
prime terms. With `D(30) = 1.2575·10⁻⁴`, `G(30) = 6.449·10⁻⁵` and `P(30) = D − G = 6.127·10⁻⁵` (the pairs
`11 + 19`, `13 + 17` carry the weight; `7 + 23` is outside it), the decomposition reads

    Diag(30) = 0.08291,   Off(30) = −0.08067,   Δ(30) = D(30) − Diag(30) = −0.08278,

i.e. at this small modulus the off-diagonal zero correlations cancel 97 % of the diagonal, and the remainder
`Δ − Off = −0.0021` differs from `G(30)` by the cross terms with the corrections `E_χ` (trivial zeros and the Euler
factor at `16 = 2⁴`), which at `N = 30` are of relative size `log N/√N ≈ 0.6` and not negligible — they are
`O(ω(N) log N/√N)` and disappear for large `N`. Observation 2, `Off(N) < Δ(N) + O(E)`, is thus an identity one can
compute term by term from zeros; what no one can do is bound `Off(N)` for large `N` without computing the zeros.

---

## 5. Numerical results

All runs use the repository's Rayleigh–Ritz code `numerics/ritz3.py` (prime data only; the matrix is the paper's
quadratic form restricted to piecewise-constant test densities on log-spaced cells of ratio `e^{0.1}`; the largest
eigenvalue in modulus is a **lower bound** for the norm of the compression of `T_N` to the span of the cells, and
hence for `‖T_N‖`). `hi` denotes the largest scale included, in units of `N`. New drivers: `numerics/hiscan.py`,
`numerics/block_sweep.py`, `numerics/goldbach_form.py`, `numerics/zerosum_check.py`.

### 5.1 The norm saturates in the scale range (R is false, the operator is bounded)

`N = 2^15 = 32768`, `𝔖(N) = 1.320`, `δ_N = 0.2128`:

| hi | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 96 | 128 | 192 | 256 | 512 | 1024 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| lower bound for ‖T_N‖ | 0.0334 | 0.0945 | 0.1350 | 0.1676 | 0.1732 | 0.1769 | 0.1775 | 0.1925 | 0.2164 | 0.2468 | 0.2514 | 0.2534 | 0.2591 |
| ratio to δ_N | 0.157 | 0.444 | 0.634 | 0.788 | 0.814 | 0.831 | 0.834 | 0.905 | 1.017 | 1.160 | 1.181 | 1.191 | 1.218 |

The values are stable under refinement (cell ratio `e^{0.05}`–`e^{0.07}`, grid `M = 1001`: hi = 1 gives 0.0349, hi = 2
gives 0.0966, hi = 128 gives 0.2177). The bound exceeds `δ_N` from `hi ≈ 128` on and then saturates near
`1.2 δ_N`: consistent with `T_N` being bounded (the paper proves `‖T_N‖ ≪ (log N)²`) and with R failing by a
constant factor, not by a growing one. The norm is carried by the off-diagonal block coupling scales below `N/2`
to scales above `64N` (column `sAB` in the logs is within 3% of the total).

`N = 2^13 = 8192` (`δ_N = 0.3434`), pushed to `hi = 2048`:

| hi | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 2048 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| ratio to δ_N | 0.474 | 0.757 | 0.776 | 0.795 | 0.808 | 0.870 | 0.874 | 0.879 | 0.919 | 0.955 | 0.959 |

Same picture: slow growth, saturation (here below `δ_N`). `HYPOTHESES.md` §4 (parallel session) certifies eight
such lower bounds by interval arithmetic (ratios `1.15–1.32`, scales up to `64N–256N`) and surveys 40 moduli
(13 exceed `δ_N`); its second-moment model predicts a limit `‖T_N‖/δ_N → 0.94` for powers of two, approached
slowly from below with scatter `≈ 0.6/√(log N)`. Across `N = 2^13 … 2^19` the saturated ratios here lie between
`0.96` and `1.4` with no trend in `N` (the earlier sweep in `README.md` §4 at `hi = 256` gave `1.18, 1.41, 0.98, 1.05,
1.18` for `2^15 … 2^19`). So `‖T_N‖ ≍ δ_N` with a constant of order one that is sometimes above `1`: R, which fixes the
constant at `1`, fails; S, which needs `‖T_N‖/𝔖(N) → 0`, is what the data suggest, since `δ_N/𝔖(N) ≍ N^{-1/2}(log N)^{3/2}`.

### 5.2 The Goldbach block is small

Compression to scales `≤ N` (`hi = 1`: the only arithmetic pairs are `n + m = N`) and `≤ 2N` (`hi = 2`: pairs
`n + m ∈ {N, 2N, 3N}`, `|n − m| = N`), cell ratio `e^{0.1}`:

| N | 𝔖(N) | δ_N | ‖T_N‖ bound, hi=1 | /δ_N | /𝔖(N) | hi=2 | /δ_N |
|---|---|---|---|---|---|---|---|
| 2^13 | 1.320 | 0.3434 | 0.0645 | 0.188 | 0.049 | 0.1627 | 0.474 |
| 2^14 | 1.320 | 0.2714 | 0.0324 | 0.119 | 0.025 | 0.1932 | 0.712 |
| 2^15 | 1.320 | 0.2128 | 0.0334 | 0.157 | 0.025 | 0.0945 | 0.444 |
| 2^16 | 1.320 | 0.1658 | 0.0106 | 0.064 | 0.008 | 0.0996 | 0.601 |
| 2^17 | 1.320 | 0.1284 | 0.0107 | 0.084 | 0.008 | 0.0523 | 0.408 |
| 2^18 | 1.320 | 0.0989 | 0.0071 | 0.071 | 0.005 | 0.0598 | 0.604 |
| 2^19 | 1.320 | 0.0758 | 0.0031 | 0.041 | 0.002 | 0.0556 | 0.733 |
| 2^20 | 1.320 | 0.0579 | 0.0023 | 0.039 | 0.002 | 0.0236 | 0.408 |
| 2^21 | 1.320 | 0.0441 | 0.0057 | 0.129 | 0.004 | 0.0196 | 0.445 |
| 2^22 | 1.320 | 0.0334 | 0.0017 | 0.052 | 0.001 | 0.0169 | 0.506 |
| 30030 | 5.121 | 0.4323 | 0.0554 | 0.128 | 0.011 | 0.1857 | 0.430 |
| 510510 | 5.463 | 0.1559 | 0.0102 | 0.065 | 0.002 | 0.0511 | 0.328 |

The part of the operator that Goldbach can see is one order of magnitude below `δ_N` and two to three below
`𝔖(N)`; the ratio to `𝔖(N)` falls steadily. Everything that makes `‖T_N‖` large sits at scales `≥ 2N`.

### 5.3 The Goldbach Rayleigh quotient itself

For the concrete weight `stdWeight` (`phi0` in the script), `numerics/goldbach_form.py` computes `G(N)` exactly, `r(N) = c_φ𝔖(N) − G(N)`
(`= ⟨T_N v_N, v_N⟩` by the paper's Theorem 7.1), `Q_N` from (2.37), the Rayleigh quotient `ρ(N) = r(N)/Q_N`
(a rigorous lower bound for `‖T_N‖`, independent of the Ritz basis), and the sufficient threshold `c_φ𝔖(N)/Q_N`.
Here `c_φ₀ = 0.23428`, `c_φ₀𝔖(N) = 0.30933` for `N` a power of two.

| N | G(N) | r = c𝔖 − G | Q_N | ρ = r/Q_N | δ_N | ρ/δ_N | c𝔖/Q_N | Ritz ‖T_N‖/δ_N (hi=256) |
|---|---|---|---|---|---|---|---|---|
| 2^10 | 0.32048 | −0.01115 | 4.63 | −0.00241 | 0.6553 | −0.0037 | 0.0668 | |
| 2^12 | 0.23263 | +0.07671 | 5.62 | +0.01364 | 0.4307 | +0.0317 | 0.0550 | |
| 2^13 | 0.34428 | −0.03495 | 6.13 | −0.00571 | 0.3434 | −0.0166 | 0.0505 | 0.88 (hi=256) |
| 2^15 | 0.35858 | −0.04925 | 7.11 | −0.00692 | 0.2128 | −0.0325 | 0.0435 | 1.18 |
| 2^16 | 0.30359 | +0.00574 | 7.58 | +0.00076 | 0.1658 | +0.0046 | 0.0408 | 1.41 |
| 2^17 | 0.29412 | +0.01521 | 8.03 | +0.00189 | 0.1284 | +0.0147 | 0.0385 | 0.98 |
| 2^18 | 0.30755 | +0.00178 | 8.45 | +0.00021 | 0.0989 | +0.0021 | 0.0366 | 1.05 |
| 2^19 | 0.31100 | −0.00167 | 8.85 | −0.00019 | 0.0758 | −0.0025 | 0.0350 | 1.18 |
| 2^20 | 0.31075 | −0.00142 | 9.21 | −0.00015 | 0.0579 | −0.0027 | 0.0336 | |
| 2^22 | 0.30811 | +0.00122 | 9.84 | +0.00012 | 0.0334 | +0.0037 | 0.0314 | |
| 2^24 | 0.31015 | −0.00082 | 10.35 | −0.00008 | 0.0190 | −0.0042 | 0.0299 | |

Windows of consecutive even `N` (all `10^4` even numbers from `X` on; `Q_X` used for the whole window):

| X | mean G/(c𝔖) | sd | min G/(c𝔖) | rms ρ/δ_N | max \|ρ\|/δ_N | 90th pct | #(\|ρ\| > δ_N) | #(\|ρ\| > c𝔖/Q) |
|---|---|---|---|---|---|---|---|---|
| 10^4 | 0.9984 | 0.074 | 0.665 | 0.0160 | 0.0632 | 0.026 | 0 | 0 |
| 10^5 | 0.9970 | 0.040 | 0.818 | 0.0131 | 0.0600 | 0.022 | 0 | 0 |
| 10^6 | 1.0012 | 0.016 | 0.941 | 0.0105 | 0.0387 | 0.017 | 0 | 0 |
| 10^7 (3001 values) | 0.9998 | 0.0063 | 0.979 | 0.0093 | 0.0350 | 0.015 | 0 | 0 |
| 2^24 (2001 values) | 0.9998 | 0.0051 | 0.977 | 0.0091 | 0.0362 | 0.015 | 0 | 0 |

Three readings. (i) The Hardy–Littlewood asymptotic with the smooth weight is visible to within a percent on
average, with relative scatter `≈ 7/√N … 20/√N` in this range (the coefficient grows slowly, as the logarithms in
the conjectured error term suggest). (ii) The Goldbach vector is nowhere near extremal:
`|ρ(N)| ≤ 0.03 δ_N` while `‖T_N‖ ≈ 1.2 δ_N`; the Ritz bound for the Goldbach block (`0.04–0.19 δ_N`) is itself 5–10
times `|ρ(N)|`, i.e. rougher weights at scale `≤ N` have larger discrepancies than the smooth bump. (iii) The
constant-factor hypothesis S_const is comfortably true *at the Goldbach vector* for every `N` computed (`|ρ|` is
`≤ 0.1 %` of the threshold), while for the full operator it cannot hold below `N ≈ 10^7`. What a proof of Goldbach by
this route must supply is precisely the uniformity over test vectors that the data say is wasteful.

### 5.4 Moduli with many small prime factors

`𝔖(N)` is large for primorial-type `N` (`5.12` at `30030`, `5.46` at `510510`, `5.78` at `9699690`), which makes the
target `o(𝔖(N))` and the threshold `c𝔖/Q_N` (`0.17, 0.145, 0.133`) correspondingly easier. At `N = 30030`, `hi = 256`,
the Ritz bound is `0.331 = 0.77 δ_N` (the earlier session found `0.75–0.78`; the paper's own finite model gives
`0.827`); at `N = 510510`, `hi = 256`, it is `0.113 = 0.73 δ_N = 0.021 𝔖(N)`. The Goldbach block is `0.128 δ_N`
(`30030`) and `0.065 δ_N` (`510510`); the Goldbach Rayleigh quotients are
`ρ/δ_N = −0.002, −0.004, +0.008, +0.012, +0.009, +0.005` for `30030, 60060, 90090, 510510, 1021020, 9699690`. Nothing
distinguishes these moduli qualitatively from powers of two once everything is measured against `𝔖(N)`; if anything
the ratios `‖T_N‖/δ_N` are smaller (`0.73–0.77` against `1.0–1.4`), which goes in the direction one would expect if
the divisor structure of `N` (the ingredient Gou–Wang–Xu's argument uses) helps.

---

## 6. Literature (all URLs opened by the search agent; items marked ⚠ are unrefereed or AI-generated)

**GRH as a theorem.** alpo.ge/remark.pdf (20 Nov 2026); Lean FRO + Mathlib certificate
(leanprover-community.github.io/blog/posts/riemann-hypothesis/, 21 Nov); independent checks: math.mit.edu/~drew/grh/
(Sutherland; statements quoted in §2) and mrubinst.github.io/grh-lean-verification/ (Rubinstein); shortened proof
github.com/lsernau/grh-lean (25 Nov) with checks at math.mit.edu/~drew/shortgrh/; human-readable outlines at
www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/. Related ⚠: OpenAI's zero-free half-plane `Re s > 7/8` for ζ and all
Dirichlet `L` (Sep 2026) and B. Liu's improvement arXiv:2610.12234.

**The Li–Liu preprint.** Official page mrc.sdu.edu.cn/english/info/1018/1514.htm (13 Nov 2026); companion paper
arXiv:2606.05224 ("Theorem (1+1.9)"). No MathOverflow/Zulip/blog discussion was found. ⚠ AI-generated repositories
claim: a Lean formalisation of all 38 named results (github.com/subfish-zhou/conditional-goldbach-lean, unverified
here); failure of Hypothesis R for many `N` under GRH (hexagonmath.org/2611.00788v1; github.com/RaymondVoldemortFu/
li-liu-spectral-hypotheses-lean; github.com/tokg-venv/goldbach-liu-structural). Those R-failures are at the scale
`N‖T_N‖ > (log N)^D`, far below the `o(𝔖(N))` threshold of S, and agree in direction with §5.1; none bears on S.

**Theorems relating Goldbach to zeros.**
3a. Granville, Funct. Approx. 37 (2007) 159–173 (+ corrigendum 38 (2008)): RH ⟺ `Σ_{n≤x} (G(n) − J(n)) ≪ x^{3/2+o(1)}`;
GRH-in-progressions version partially recovered by Bhowmik–Halupczok–Matsumoto–Suzuki, Mathematika 65 (2019),
arXiv:1704.06103.
3b. Bhowmik–Schlage-Puchta, Nagoya Math. J. 200 (2010), arXiv:0806.3295; Languasco–Zaccagnini, PAMS 140 (2012);
Bhowmik–Ruzsa, Anal. Math. 44 (2018), arXiv:1711.06442: RH ⟺ `Σ_{n≤x} G(n) = x²/2 + O(x^{3/2+ε})`.
3c. Hardy–Littlewood 1924: GRH ⟹ exceptional set `E(x) ≪ x^{1/2+ε}`; Goldston 1992: `≪ x^{1/2} log³ x`;
survey Bhowmik–Grimmelt arXiv:2607.27282.
3d. Montgomery–Vaughan 1975: `x^{1−δ}`; Pintz: `x^{0.72}` (Acta Arith. 210 (2023)); ⚠ Zhao arXiv:2511.05631 (`x^{7/10}`);
Pintz–Althöfer arXiv:2610.15559; Huixi Li–Zhixin Liu arXiv:2610.26756.
3e. Goldston–Montgomery 1987; Montgomery–Soundararajan, CMP 252 (2004), arXiv:math/0409258: pair correlation ⟺
variance of primes / Hardy–Littlewood error terms.
3f. Bogomolny–Keating, Nonlinearity 8 (1995), 9 (1996), J. Phys. A 46 (2013) arXiv:1307.6010 (single `L(s,χ)`,
lower-order terms depend on primes dividing the conductor); Conrey–Snaith, Proc. LMS 94 (2007), arXiv:math/0509480
(ratios ⟹ pair correlation with all lower-order terms); Keating–Smith arXiv:1903.07057 (heuristic converse).
3g. Özlük, JNT 59 (1996) (average over `q ≤ Q`); Chandee–Lee–Liu–Radziwiłł, Q. J. Math. 65 (2014), arXiv:1211.6725
(conductor-averaged primitive family, support `2 − ε` under GRH); Conrey–Iwaniec–Soundararajan, Crelle 681 (2013),
arXiv:1105.1177 and arXiv:1105.1176; Drappeau–Pratt–Radziwiłł, ANT 17 (2023), arXiv:2002.11968 (support beyond 2,
unconditional, conductor-averaged); **single modulus:** Yıldırım, Manuscripta Math. 72 (1991);
Kandhil–Languasco–Moree, Math. Ann. 394 (2026) 43, arXiv:2411.19762 (`F_q(x,T)` asymptotic for `q ≤ √x`; upper bound
for `q ≤ x^{1−ε}`; Conjecture 2 for `q ≤ x^{1−ε}`; GRH + Conj. 2 ⟹ Montgomery's conjecture and EH-type bounds, not
Goldbach); Fiorilli–Miller, ANT 9 (2015), arXiv:1111.3896.
3h. Heath-Brown, PLMS 47 (1983); Matomäki–Merikoski, IMRN 2023, arXiv:2112.11412 (Goldbach with a Siegel zero:
correction term with sign `χ(−1)`).

**"GRH + named conjecture ⟹ binary Goldbach".** Found: Gou–Wang–Xu, "Landau's problems through ratios of
L-functions", arXiv:2611.18825 (13 Nov 2026): GRH + ratios conjecture `RC_D(ω)` uniform in the conductor ⟹
`Σ_{m+n=N} Λ(m)Λ(n) = N𝔖(N) + O(N^{1−ω+ε})` for every even `N`. EH-type: Huang–Li arXiv:2005.03811 (EH(θ) + Möbius-
twisted EH(θ′), θ + θ′ > 1); the parity obstruction (Tao's 2014 blog post) blocks ordinary EH. Nothing found for
pair-correlation-level, Hooley/Montgomery-variance, or uniform-Hardy–Littlewood-with-power-saving hypotheses.

**2024–26 progress on binary Goldbach.** Exceptional sets as in 3d; short intervals: Grimmelt arXiv:1910.05187
(`X^{7/120}`); Chirre–Hagen arXiv:2512.23534 (RH ⟹ a Goldbach number in `(x, x + 123 log² x]`); Grimmelt–Teräväinen
arXiv:2508.16400; Perelli–Pintz arXiv:2610.29470; Bhowmik–Grimmelt survey arXiv:2607.27282. Computation: no record
beyond `4·10^18` (Oliveira e Silva–Herzog–Pardi, Math. Comp. 2014).

---

## 7. Dead ends, recorded so they are not repeated

1. **Positivity / trace bounds.** `P(N) ≤ Q‖𝒫_N‖ ≤ Q·tr 𝒫_N ≍ (log N)²` loses a `log N` against the trivial
   `P(N) ≤ D(N)` (§3.2). No operator inequality among `𝒫_N, 𝒟_N, 𝒦_N` is available.
2. **Restricting the hypothesis to a subspace.** Any closed subspace containing `v_N` works, and the smallest useful
   one (scales `≤ N`) is numerically much better behaved than the full operator — but a norm bound on it is still a
   worst case over all weights at that scale, i.e. a uniform Hardy–Littlewood statement for `n + m = N`; no proof
   technique distinguishes it from Goldbach.
3. **Averaging over `N`.** Averaged S is plausibly a theorem (dispersion method), but it gives almost-all Goldbach,
   which is classical (Montgomery–Vaughan) and, with GRH now a theorem, already `E(X) ≪ X^{1/2} log³ X`.
4. **Using the zero form directly.** Observation 2 turns Goldbach into `Off(N) < Δ(N)`; everything known about
   `Off`-type sums at a single modulus stops at `q ≤ √x` (Kandhil–Languasco–Moree) or at `|α| < 1`. No new
   estimate was found.
5. **Changing the weight.** `c_φ/Q_φ` is maximised by wide, slowly varying `φ` (it is a ratio of `∫φ²` to
   `∫(φ/2 − uφ′)²`), but the support must stay inside `[1/3, 2/3]`; this moves constants, not the problem.

---

## 8. What would actually be needed

In decreasing order of leverage:

1. **Hypothesis S (or S_const) for a single modulus.** Equivalent (§4) to the arithmetic lower-order term of the
   χ-averaged pair correlation of the odd characters mod `N` at `α = 1`, uniformly in `N`. The only conjecture
   known to imply it is a conductor-uniform ratios conjecture (Gou–Wang–Xu). A proof would have to replace the
   average over conductors that the asymptotic large sieve uses by something that works for the divisor family of
   one `N` — nothing of the kind exists.
2. **Port the GRH theorem.** Bring this project to the Mathlib commit of the GRH development (or wait for the GRH
   proof to enter Mathlib), then replace `GRHDirichletAll` by the theorem. Mechanical, but it makes
   `goldbach_of_GRH_*` unconditional in GRH.
3. **The five fields of `RemainingAnalysis`** (see `REMAINING.md` §Layer 2 and Proposition A of
   `HYPOTHESES.md`): Hardy space of a strip, the two contour shifts, the functional norm, the quadratic-form
   identity. After the merge these are needed only to identify the paper's `T_N` with the elementary
   `pairForm`; finite formalisation work with no mathematical risk expected.
4. **Numerics that could still teach something:** (a) `Off(N)` and `Δ(N)` of §4 for `N` up to a few thousand from
   computed zeros, to see the lower-order term directly; (b) the Goldbach block for `N` with many small prime
   factors vs. prime powers at equal size, to test whether the divisor structure of `N` (which Gou–Wang–Xu's
   argument uses) is visible in the operator.

---

## 9. Changes to the repository and how to reproduce

**Lean (merged project, 17 libraries, 4,416 lines; `lake build` passes with 8,508 jobs and every one of the 76
`#print axioms` lines is `[propext, Classical.choice, Quot.sound]`):**

| file | content |
|---|---|
| `Sharp.lean` (this session) | `G_lower_bound_of_S_eventually`, `G_lower_bound_of_S_const`, `goldbach_of_hypothesis_S_const` (a constant `h₀` suffices in Hypothesis S); `Gcorr_eq_zero_of_vanish_half`, `Pmom_eq_Dmom_of_vanish_half` (the weight must straddle `1/2`). |
| `Final.lean` (this session) | `GRHDirichletAll`, `GRHmod_of_GRHDirichletAll`; `goldbach_of_remaining_S_stdWeight`, `goldbach_of_remaining_R_stdWeight`, `goldbach_of_remaining_S_const_stdWeight`, `goldbach_of_remaining_positiveSpectrumBound_stdWeight`; end-to-end `goldbach_of_GRH_positiveSpectrumBound_stdWeight`, `goldbach_of_GRH_S_stdWeight`. |
| `PairForm.lean`, `OneSided.lean`, `StdWeight.lean` (parallel session) | see `HYPOTHESES.md` §3 and `README.md` §6.2. |
| `lakefile.toml` | `Sharp` and `Final` registered. |

Two end-to-end statements now stand in the repository. The strongest is the parallel session's
`goldbach_of_pairForm_le_stdWeight`: one elementary inequality per `N` and nothing else. The paper-faithful one is
`goldbach_of_GRH_positiveSpectrumBound_stdWeight`: from GRH in its verified shape, the paper's analytic package for
`stdWeight`, and a one-sided spectral bound `μ ≤ κ𝔖(N)` (`κQ < c_φ`) on `T_N` for all large even `N`, every
sufficiently large even integer is a sum of two primes.

**Numerics** (Python 3.12, numpy/scipy/mpmath; run from the repository root):

    python numerics/hiscan.py out.txt 32768 501 2 4 8 16 32 64 128 256 512 1024     # §5.1
    python numerics/block_sweep.py out.txt                                            # §5.2
    python numerics/goldbach_form.py out.txt                                          # §5.3 (sieve to 2^24; ~30 min)
    python numerics/zerosum_check.py                                                  # §4.4 (mpmath; ~15 min)

---

## 10. Bottom line

With GRH a theorem, the Li–Liu paper reduces Goldbach to one statement about one operator per modulus. This session
shows that the statement can be relaxed to a fixed zero-free width, that most of the operator's norm is irrelevant
to Goldbach, and that what is relevant is, in zero language, the arithmetic lower-order term of a pair-correlation
sum at the support-1 edge for a single modulus — a quantity for which no technique beyond the diagonal exists, and
for which the only known sufficient conjecture is of ratios type. The parallel session shows, in Lean, that the
operator can be removed altogether: Goldbach follows from one elementary inequality per `N`, which is a lower
bound for the Goldbach count itself. The conjecture was not proved; the reduction is now as sharp as the framework
allows, formal where it can be, and documented from two independent directions that agree.

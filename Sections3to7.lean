/-
  Li & Liu, "A conditional proof of the Goldbach conjecture", §§3–7: status of the formalisation.

  PROVED in this project (no `sorry`, standard axioms only):
    * Lemma 3.1     G(N) = D(N) − P(N), 0 ≤ P ≤ D            (`Section3.lean`)
    * Lemma 4.2     Gamma factorisation of the Beta model, and eq. (2.12)   (`Section4Gamma.lean`)
    * Lemma 4.3     𝔖(N) > 1 and 𝔖(N) ≤ N/φ(N)                (`SingularSeries.lean`)
                    Euler product ∑ 𝔖(kN) k^{-w} = 𝔖(N) ζ(w) P_N(w), Re w > 1   (`DensitySeries.lean`)
    * Thm 6.1       zero–norm dictionary                      (`GoldbachConditional.lean`)
    * Lemma 7.2     (first half, eq. (7.5)) the diagonal Mellin evaluation   (`Section7Diagonal.lean`,
                    with the Mellin decay (7.1) for smooth weights in `MellinDecay.lean`)
    * Lemma 7.1     eq. (7.3) on the initial contour σ > 1/2 (unconditional)   (`Section7Character.lean`)
    * Lemma 7.2     eqs. (7.10)–(7.11): the Beta-model kernel H₀ has total mass 0, H₀(1) = −c_φ,
                    H₀(k) = 0 for k ≥ 2, and ∑ 𝔖(kN) H₀(k) = −c_φ 𝔖(N)
                    (`Section7Samples.lean`, `Section7Mass.lean`)
    * Prop 7.3      G(N) = c_φ 𝔖(N) − r(N), *given* the two contour shifts   (this file)
    * Thm 1.1/1.2 and the passage to prime pairs              (`GoldbachConditional.lean`)

  NOT PROVED.  The statements below are written out precisely as the fields of the structure
  `RemainingAnalysis`; they are HYPOTHESES of the final theorems, not theorems:
    * Lemma 7.1 / 3.5   the contour shift for P_N from σ = 1 down to a line 0 < σ ≤ 1/9
                        (needs GRH, bounds for L'/L from the Hadamard product — not in Mathlib)
    * Lemma 7.2         (second half) the Beta–Mellin relation (7.8) and the contour shift in
                        (7.12) that turn the model integral into the sampled sum ∑ 𝔖(kN) H₀(k)
                        (needs growth bounds for ζ in the critical strip)
    * Lemma 5.2, Prop 5.3, Prop 5.4, Prop 7.4, Thm 7.1
                        the Hardy space of the strip, the compact self-adjoint operator `T_N`,
                        the vector `v_N` with `‖v_N‖² ≤ Q`, and `r(N) = ⟨T_N v_N, v_N⟩`
                        (needs Paley–Wiener on a strip and Hilbert–Schmidt operators — not in Mathlib)
  Because these are only *stated*, nothing checks that the statements are the right ones beyond
  their being transcribed from the paper.

  NOTE.  None of the unproved items is needed for the implication to Goldbach: `PairForm.lean`
  states the quadratic form of `T_N` directly in terms of prime pairs and proves, with no GRH and
  no analytic hypothesis, that one elementary inequality per `N` implies Goldbach for all large
  even `N` (`goldbach_of_pairForm_le`).  The items above are needed only to identify that
  elementary form with the paper's operator `T_N`.
-/
import GoldbachConditional
import Section3
import Section4Gamma
import SingularSeries
import Section7Diagonal
import Section7Character
import MellinDecay
import DensitySeries
import BetaKernels
import Section7Samples
import Section7Mass

open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.vonMangoldt Real ContDiff

noncomputable section

namespace GoldbachConditional

/-! ## The analytic objects of §§2–4, as Lean definitions -/

/-- **GRH(N)**: every zero in the critical strip of every Dirichlet `L`-function modulo `N` has
real part `1/2`.  (For an imprimitive character the extra Euler factors vanish only on
`Re s = 0`, so this is the paper's condition on the primitive characters of conductor dividing
`N`.) -/
def GRHmod (N : ℕ) : Prop :=
  ∀ [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- The continued Beta model, eq. (2.12):
`K_N(s,z) = 𝔖(N) (π/N)^{s+z} P_N(s+z) ζ(1-s-z) X₁(s) X₁(z)`. -/
def KNker (N : ℕ) (s z : ℂ) : ℂ :=
  (singularSeries N : ℂ) * ((π : ℂ) / ((N : ℝ) : ℂ)) ^ (s + z) * PNprod N (s + z) *
    riemannZeta (1 - (s + z)) * X1 s * X1 z

/-- On the original Beta domain the continued model is the paper's first definition
`N^{-w} · 𝔖(N) ζ(w) P_N(w) · K⁻(s,z)` (using `𝔖_N(w) = 𝔖(N) ζ(w) P_N(w)`, Lemma 4.3).
This is Proposition 4.4, and is proved from `Section4Gamma`. -/
theorem KNker_eq_beta_model {N : ℕ} (hN : 0 < N) (s z : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1 / 2)
    (hz0 : 0 < z.re) (hz1 : z.re < 1 / 2) :
    KNker N s z = (singularSeries N : ℂ) * PNprod N (s + z) *
      (((N : ℝ) : ℂ) ^ (-(s + z)) * riemannZeta (s + z) * Kminus s z) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [zeta_mul_Kminus_eq_of_re s z N hNR hs0 hs1 hz0 hz1]
  unfold KNker
  ring

/-! ## What remains to be formalised, stated precisely -/

section Remaining

variable (H : ℕ → Type) [∀ N, NormedAddCommGroup (H N)] [∀ N, InnerProductSpace ℂ (H N)]
  [∀ N, CompleteSpace (H N)]

/-- **The part of §§3–7 that is NOT formalised**, as explicit hypotheses about the concrete
objects defined above.  `σ` is the contour (the paper takes `0 < σ ≤ 1/9`), `Q` the uniform
bound for `‖v_N‖²`. -/
structure RemainingAnalysis (φ : ℝ → ℝ) (σ Q : ℝ) (N₀ : ℕ)
    (T : ∀ N, H N →L[ℂ] H N) (v : ∀ N, H N) : Prop where
  /-- Lemma 7.1 / Lemma 3.5: under GRH(N) the contour of the character integral can be moved
  from the initial line `Re s = Re z = 1` to the line `σ`.  (On the initial line the value is
  `P(N)`, proved in `Section7Character.mellinPair_PNker`.) -/
  contour_shift : ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → GRHmod N →
    mellinPair φ N σ (PNker N) = mellinPair φ N 1 (PNker N)
  /-- Lemma 7.2, eqs. (7.8) and (7.12): the Beta–Mellin relation and the contour shift from
  `Re w = 2σ` to `Re w = 3/2` turn the model integral into the sampled sum
  `∑_{k ≥ 1} 𝔖(kN) H₀(k)`.  (That sum equals `−c_φ 𝔖(N)`, proved in `Section7Samples`.) -/
  beta_contour_shift : ∀ N : ℕ, N₀ ≤ N → Even N →
    mellinPair φ N σ (KNker N) =
      ((∑' k : ℕ, singularSeries ((k + 1) * N) * H0 φ ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)
  /-- Proposition 5.3. -/
  compact : ∀ N, N₀ ≤ N → Even N → GRHmod N → IsCompactOperator (T N)
  /-- Proposition 5.3. -/
  selfAdjoint : ∀ N, N₀ ≤ N → Even N → GRHmod N → IsSelfAdjoint (T N)
  /-- Proposition 7.4. -/
  norm_v : ∀ N, N₀ ≤ N → Even N → GRHmod N → ‖v N‖ ^ 2 ≤ Q
  /-- Theorem 7.1: the quadratic form of `T_N` at `v_N` is the residual integral
  `r_σ(N) = ∬ N^{s+z} Φ̃ Φ̃ (P_N − D_N − K_N)`, eq. (7.13). -/
  quadratic_form : ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → GRHmod N →
    (((inner ℂ (v N) (T N (v N))).re : ℝ) : ℂ) =
      mellinPair φ N σ (PNker N) - mellinPair φ N σ (fun s z => DNker N (s + z))
        - mellinPair φ N σ (KNker N)

variable {H}
variable {φ : ℝ → ℝ} {σ Q : ℝ} {N₀ : ℕ} {T : ∀ N, H N →L[ℂ] H N} {v : ∀ N, H N}

/-- **Lemma 7.2, eq. (7.5), for the paper's weights**: `φ` smooth and supported in `[1/3, 2/3]`.
Fully proved (`Section7Diagonal.mellinPair_DNker` + `MellinDecay`). -/
theorem mellinPair_DNker_of_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) :
    mellinPair φ N σ (fun s z => DNker N (s + z)) = ((Dmom φ N : ℝ) : ℂ) := by
  refine mellinPair_DNker φ hN hσ hφ.continuous (fun u hu => ?_)
    (mellinConvergent_sqrt_mul φ hφ.continuous hsupp σ)
    (verticalIntegrable_mellin_sqrt_mul φ hφ hsupp σ)
  by_contra h
  have := (hsupp u h).2
  linarith

/-- **Lemma 7.1, eq. (7.3), on the initial contour, for the paper's weights.**  Fully proved
(`Section7Character.mellinPair_PNker` + `MellinDecay`); unconditional. -/
theorem mellinPair_PNker_of_smooth {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) {N : ℕ} [NeZero N] {σ : ℝ}
    (hσ : 1 / 2 < σ) :
    mellinPair φ N σ (PNker N) = ((Pmom φ N : ℝ) : ℂ) := by
  refine mellinPair_PNker φ hσ hφ.continuous (fun u hu => ?_)
    (mellinConvergent_sqrt_mul φ hφ.continuous hsupp σ)
    (verticalIntegrable_mellin_sqrt_mul φ hφ hsupp σ)
  by_contra h
  have := (hsupp u h).2
  linarith

/-- **Proposition 7.3 + Theorem 7.1 (the algebra).**  From the proved Lemma 3.1, the proved
evaluations (7.3) at `σ = 1`, (7.5) and (7.11), and the two stated contour shifts:
`c_φ 𝔖(N) − G(N) = ⟨T_N v_N, v_N⟩`. -/
theorem residual_identity (hφ : ContDiff ℝ ∞ φ) (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3)
    (hsym : ∀ u, φ (1 - u) = φ u) (hσ : 0 < σ) (hR : RemainingAnalysis H φ σ Q N₀ T v) {N : ℕ} (hN : N₀ ≤ N)
    (h3 : 3 ≤ N) (hev : Even N) (hg : GRHmod N) :
    cphi φ * singularSeries N - Gcorr φ N = (inner ℂ (v N) (T N (v N))).re := by
  haveI : NeZero N := ⟨by omega⟩
  apply Complex.ofReal_injective
  rw [hR.quadratic_form N hN hev hg, hR.contour_shift N hN hev hg,
    mellinPair_PNker_of_smooth hφ hsupp (by norm_num : (1 : ℝ) / 2 < 1),
    mellinPair_DNker_of_smooth hφ hsupp (by omega : 0 < N) hσ,
    hR.beta_contour_shift N hN hev, tsum_singularSeries_H0 hsupp hsym N,
    finite_projection φ (by omega : 2 < N)]
  push_cast
  ring

/-- The stated remainder of §§3–7 yields the operator package used by Theorems 1.1 and 1.2,
with the *actual* singular series and the *actual* constant `c_φ`. -/
theorem analyticInput_of_remaining (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (hsym : ∀ u, φ (1 - u) = φ u) (hσ : 0 < σ)
    (hc : 0 < cphi φ) (hQ : 0 ≤ Q) (hR : RemainingAnalysis H φ σ Q N₀ T v) :
    AnalyticInput H GRHmod (Gcorr φ) singularSeries (cphi φ) Q (max N₀ 3) T v where
  c_pos := hc
  Q_nonneg := hQ
  S_ge_one := one_le_singularSeries
  compact := fun N hN hev hg => hR.compact N (le_trans (le_max_left _ _) hN) hev hg
  selfAdjoint := fun N hN hev hg => hR.selfAdjoint N (le_trans (le_max_left _ _) hN) hev hg
  norm_v := fun N hN hev hg => hR.norm_v N (le_trans (le_max_left _ _) hN) hev hg
  identity := fun _ hN hev hg =>
    residual_identity hφ hsupp hsym hσ hR (le_trans (le_max_left _ _) hN)
      (le_trans (le_max_right _ _) hN) hev hg

/-- **Goldbach for all large even `N`, from: GRH + Hypothesis S + the unformalised analysis.** -/
theorem goldbach_of_remaining_S (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (hsym : ∀ u, φ (1 - u) = φ u)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hσ : 0 < σ) (hc : 0 < cphi φ) (hQ : 0 ≤ Q) (hR : RemainingAnalysis H φ σ Q N₀ T v)
    (hGRH : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (hadm : ∀ᶠ N in atTop, eta singularSeries h N ≤ 1 / 4)
    (hS : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N →
      ZeroFree (T N) (delta singularSeries N) (eta singularSeries h N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  goldbach_of_hypothesis_S φ hφ0 hφ1 (analyticInput_of_remaining hφ hsupp hsym hσ hc hQ hR) hGRH h hh hadm hS

/-- **Goldbach for all large even `N`, from: GRH + Hypothesis R + the unformalised analysis.** -/
theorem goldbach_of_remaining_R (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (hsym : ∀ u, φ (1 - u) = φ u)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hσ : 0 < σ) (hc : 0 < cphi φ) (hQ : 0 ≤ Q) (hR : RemainingAnalysis H φ σ Q N₀ T v)
    (hGRH : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N)
    (hRz : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N →
      HypothesisR (T N) (delta singularSeries N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  goldbach_of_hypothesis_R φ hφ0 hφ1 (analyticInput_of_remaining hφ hsupp hsym hσ hc hQ hR) hGRH hRz

end Remaining

end GoldbachConditional

#print axioms GoldbachConditional.KNker_eq_beta_model
#print axioms GoldbachConditional.mellinPair_DNker_of_smooth
#print axioms GoldbachConditional.mellinPair_PNker_of_smooth
#print axioms GoldbachConditional.residual_identity
#print axioms GoldbachConditional.goldbach_of_remaining_S
#print axioms GoldbachConditional.goldbach_of_remaining_R

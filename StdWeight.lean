/-
  A concrete admissible weight.

  The theorems of `PairForm.lean` are stated for an arbitrary weight `φ` with the paper's
  properties (smooth, supported in `[1/3, 2/3]`, symmetric about `1/2`, `0 ≤ φ ≤ 1`, `c_φ > 0`).
  This file exhibits one such weight, built from Mathlib's smooth bump function centred at `1/2`
  with inner radius `1/12` and outer radius `1/6`, so that the final statement has no hypothesis
  other than the one inequality about prime pairs.
-/
import PairForm

open MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Real ContDiff

noncomputable section

namespace GoldbachConditional

/-- The smooth bump centred at `1/2`: equal to `1` on `[5/12, 7/12]`, supported in `(1/3, 2/3)`. -/
noncomputable def stdBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 12
  rOut := 1 / 6
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- **The standard weight** `φ₀`. -/
noncomputable def stdWeight : ℝ → ℝ := fun u => stdBump u

theorem stdWeight_contDiff : ContDiff ℝ ∞ stdWeight := by
  change ContDiff ℝ ∞ (stdBump : ℝ → ℝ)
  exact stdBump.contDiff

theorem stdWeight_supp : ∀ u, stdWeight u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3 := by
  intro u hu
  have hmem : u ∈ Function.support (stdBump : ℝ → ℝ) := Function.mem_support.mpr hu
  rw [stdBump.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  have h : |u - 1 / 2| < 1 / 6 := hmem
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  constructor <;> linarith

theorem stdWeight_symm : ∀ u, stdWeight (1 - u) = stdWeight u := by
  intro u
  have h := stdBump.sub (u - 1 / 2)
  have e1 : (1 / 2 : ℝ) - (u - 1 / 2) = 1 - u := by ring
  have e2 : (1 / 2 : ℝ) + (u - 1 / 2) = u := by ring
  rw [e1, e2] at h
  exact h

theorem stdWeight_nonneg : ∀ x, 0 ≤ stdWeight x :=
  fun _ => stdBump.nonneg

theorem stdWeight_le_one : ∀ x, stdWeight x ≤ 1 :=
  fun _ => stdBump.le_one

/-- `φ₀ = 1` on `[5/12, 7/12]`, the closed ball of radius `1/12` about `1/2`. -/
theorem stdWeight_eq_one {u : ℝ} (h1 : 5 / 12 ≤ u) (h2 : u ≤ 7 / 12) : stdWeight u = 1 := by
  refine stdBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |u - 1 / 2| ≤ 1 / 12
  rw [abs_le]
  constructor <;> linarith

/-- `c_{φ₀} = ∫₀¹ φ₀² ≥ 1/6`, because `φ₀ = 1` on `[5/12, 7/12]`. -/
theorem one_sixth_le_cphi_stdWeight : 1 / 6 ≤ cphi stdWeight := by
  unfold cphi
  have hcont : Continuous fun u => stdWeight u ^ 2 := stdWeight_contDiff.continuous.pow 2
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => stdWeight u ^ 2) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  -- split `[0, 1]` at `5/12` and `7/12`
  have hsplit : ∫ u in (0 : ℝ)..1, stdWeight u ^ 2 =
      (∫ u in (0 : ℝ)..5 / 12, stdWeight u ^ 2) + (∫ u in (5 / 12 : ℝ)..7 / 12, stdWeight u ^ 2) +
        ∫ u in (7 / 12 : ℝ)..1, stdWeight u ^ 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  -- the two outer pieces are nonnegative
  have h1 : 0 ≤ ∫ u in (0 : ℝ)..5 / 12, stdWeight u ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ => sq_nonneg _
  have h3 : 0 ≤ ∫ u in (7 / 12 : ℝ)..1, stdWeight u ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ => sq_nonneg _
  -- on the middle piece the integrand is `1`
  have h2 : ∫ u in (5 / 12 : ℝ)..7 / 12, stdWeight u ^ 2 = 1 / 6 := by
    have hcongr : ∫ u in (5 / 12 : ℝ)..7 / 12, stdWeight u ^ 2 =
        ∫ _ in (5 / 12 : ℝ)..7 / 12, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      simp only [stdWeight_eq_one hu.1 hu.2, one_pow]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hsplit, h2]
  linarith

theorem cphi_stdWeight_pos : 0 < cphi stdWeight :=
  lt_of_lt_of_le (by norm_num) one_sixth_le_cphi_stdWeight

theorem Qphi_stdWeight_nonneg : 0 ≤ Qphi stdWeight := by
  unfold Qphi
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u _ => sq_nonneg _)

/-- There are positive admissible constants `κ`. -/
theorem exists_admissible_kappa : ∃ κ : ℝ, 0 < κ ∧ κ * Qphi stdWeight < cphi stdWeight := by
  have hc : 0 < cphi stdWeight := cphi_stdWeight_pos
  have hQ : 0 ≤ Qphi stdWeight := Qphi_stdWeight_nonneg
  have hpos : (0 : ℝ) < 2 * (Qphi stdWeight + 1) := by positivity
  refine ⟨cphi stdWeight / (2 * (Qphi stdWeight + 1)), div_pos hc hpos, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
  nlinarith [mul_nonneg hc.le hQ]

/-- **Goldbach for all large even `N` from one inequality about prime pairs, and nothing else.**
For the standard weight `φ₀` and any `κ ≥ 0` with `κ Q_{φ₀} < c_{φ₀}` (such `κ > 0` exist): if

  `𝔈_N(ψ_N) ≤ κ 𝔖(N) ‖ψ_N‖²_N`   for all sufficiently large even `N`,   `ψ_N(x) = φ₀(x/N)/√N`,

then every sufficiently large even integer is a sum of two primes. -/
theorem goldbach_of_pairForm_le_stdWeight {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ * Qphi stdWeight < cphi stdWeight)
    (hyp : ∃ N₀, ∀ N, N₀ ≤ N → Even N →
      pairForm N (goldbachTest stdWeight N) ≤
        κ * singularSeries N * hardyNormSq N (goldbachTest stdWeight N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  goldbach_of_pairForm_le stdWeight stdWeight_contDiff stdWeight_supp stdWeight_symm
    stdWeight_nonneg stdWeight_le_one hκ0 hκ hyp

/-- The same statement in terms of the weighted Goldbach count itself: if
`G(N) ≥ ε` for all large even `N`, for some fixed `ε > 0`, then every sufficiently large even
integer is a sum of two primes.  (This is the removal of proper prime powers; it shows what the
inequality above amounts to.) -/
theorem goldbach_of_Gcorr_stdWeight {ε : ℝ} (hε : 0 < ε)
    (hyp : ∃ N₀, ∀ N, N₀ ≤ N → Even N → ε ≤ Gcorr stdWeight N) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  goldbach_of_Gcorr_lower_bound stdWeight stdWeight_nonneg stdWeight_le_one hε hyp

end GoldbachConditional

#print axioms GoldbachConditional.one_sixth_le_cphi_stdWeight
#print axioms GoldbachConditional.exists_admissible_kappa
#print axioms GoldbachConditional.goldbach_of_pairForm_le_stdWeight
#print axioms GoldbachConditional.goldbach_of_Gcorr_stdWeight

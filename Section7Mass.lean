/-
Section 7, eq. (7.10): the Beta-model kernel `H0 φ = 2 * C0 φ - J0 φ` has total mass zero
on the half-line `(0, ∞)`.
-/
import BetaKernels

open MeasureTheory Set
open scoped Convolution

noncomputable section

namespace GoldbachConditional

/-- `φ` vanishes to the left of `1/3`. -/
private lemma phi_zero_lo {φ : ℝ → ℝ} (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3)
    {u : ℝ} (hu : u < 1/3) : φ u = 0 := by
  by_contra h
  have := (hsupp u h).1
  linarith

/-- `φ` vanishes to the right of `2/3`. -/
private lemma phi_zero_hi {φ : ℝ → ℝ} (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3)
    {u : ℝ} (hu : 2/3 < u) : φ u = 0 := by
  by_contra h
  have := (hsupp u h).2
  linarith

/-- A continuous weight supported in `[1/3, 2/3]` is integrable on `ℝ`. -/
theorem integrable_phi (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) : Integrable φ := by
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (1/3 : ℝ)) (b := 2/3)) ?_)
  intro x hx
  by_contra h
  exact hx (hsupp x h)

/-! ### The convolution `φ ⋆ φ` -/

private lemma conv_eq (φ : ℝ → ℝ) :
    (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) = fun y => ∫ u, φ u * φ (y - u) := by
  funext y
  simp [convolution_def]

private lemma conv_integrable (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    Integrable (fun y => ∫ u, φ u * φ (y - u)) := by
  have hint := integrable_phi φ hcont hsupp
  rw [← conv_eq]
  exact hint.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hint

private lemma conv_integral (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    ∫ y, ∫ u, φ u * φ (y - u) = (∫ u, φ u) ^ 2 := by
  have hint := integrable_phi φ hcont hsupp
  have h := integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (ν := volume) hint hint
  rw [conv_eq] at h
  rw [h, ContinuousLinearMap.mul_apply', sq]

/-- For `y > 0`, `J0 φ y` is the full-line convolution integral. -/
private lemma J0_eq {φ : ℝ → ℝ} (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3)
    {y : ℝ} (hy : 0 < y) : J0 φ y = ∫ u, φ u * φ (y - u) := by
  unfold J0
  rw [intervalIntegral.integral_of_le hy.le]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  rw [mem_Ioc, not_and_or] at hu
  rcases hu with h | h
  · rw [phi_zero_lo hsupp (u := u) (by linarith [not_lt.mp h]), zero_mul]
  · rw [phi_zero_lo hsupp (u := y - u) (by linarith [not_le.mp h]), mul_zero]

/-- For `y ≤ 0` the convolution integral vanishes. -/
private lemma conv_zero_of_nonpos {φ : ℝ → ℝ} (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3)
    {y : ℝ} (hy : y ≤ 0) : ∫ u, φ u * φ (y - u) = 0 := by
  have h0 : (fun u => φ u * φ (y - u)) = fun _ => (0 : ℝ) := by
    funext u
    by_cases h : φ u = 0
    · rw [h, zero_mul]
    · have := (hsupp u h).1
      rw [phi_zero_lo hsupp (u := y - u) (by linarith), mul_zero]
  rw [h0, integral_zero]

/-- `J0 φ` is integrable on `(0, ∞)`. -/
theorem integrableOn_J0 (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    IntegrableOn (J0 φ) (Ioi (0 : ℝ)) :=
  (conv_integrable φ hcont hsupp).integrableOn.congr_fun
    (fun _ hy => (J0_eq hsupp hy).symm) measurableSet_Ioi

/-- Total mass of `J0 φ` on `(0, ∞)`. -/
theorem integral_J0 (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    ∫ y in Set.Ioi (0 : ℝ), J0 φ y = (∫ u, φ u) ^ 2 := by
  have h1 : ∫ y in Ioi (0 : ℝ), J0 φ y = ∫ y in Ioi (0 : ℝ), ∫ u, φ u * φ (y - u) :=
    setIntegral_congr_fun measurableSet_Ioi (fun y hy => J0_eq hsupp hy)
  rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero, conv_integral φ hcont hsupp]
  intro y hy
  exact conv_zero_of_nonpos hsupp (not_lt.mp hy)

/-! ### The autocorrelation `A y = ∫ u, φ u * φ (u + y)` -/

/-- `C0 φ y` is the full-line autocorrelation integral. -/
private lemma C0_eq {φ : ℝ → ℝ} (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3)
    (y : ℝ) : C0 φ y = ∫ u, φ u * φ (u + y) := by
  unfold C0
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  rw [mem_Ioi, not_lt] at hu
  rw [phi_zero_lo hsupp (u := u) (by linarith), zero_mul]

private lemma autocorr_eq (φ : ℝ → ℝ) :
    ((fun t => φ (-t)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ)
      = fun y => ∫ u, φ u * φ (u + y) := by
  funext y
  have h := integral_neg_eq_self (fun u => φ u * φ (u + y)) (volume : Measure ℝ)
  rw [← h]
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  show φ (-t) * φ (y - t) = φ (-t) * φ (-t + y)
  rw [sub_eq_neg_add]

private lemma autocorr_integrable (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    Integrable (fun y => ∫ u, φ u * φ (u + y)) := by
  have hint := integrable_phi φ hcont hsupp
  rw [← autocorr_eq]
  exact hint.comp_neg.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hint

private lemma autocorr_integral (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    ∫ y, ∫ u, φ u * φ (u + y) = (∫ u, φ u) ^ 2 := by
  have hint := integrable_phi φ hcont hsupp
  have h := integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (ν := volume) hint.comp_neg hint
  rw [autocorr_eq] at h
  rw [h, ContinuousLinearMap.mul_apply', integral_neg_eq_self φ volume, sq]

private lemma autocorr_even (φ : ℝ → ℝ) (y : ℝ) :
    ∫ u, φ u * φ (u + -y) = ∫ u, φ u * φ (u + y) := by
  have h := integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun u => φ u * φ (u + -y)) y
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  show φ (u + y) * φ (u + y + -y) = φ u * φ (u + y)
  rw [add_neg_cancel_right, mul_comm]

/-- `C0 φ` is integrable on `(0, ∞)`. -/
theorem integrableOn_C0 (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    IntegrableOn (C0 φ) (Ioi (0 : ℝ)) :=
  (autocorr_integrable φ hcont hsupp).integrableOn.congr_fun
    (fun y _ => (C0_eq hsupp y).symm) measurableSet_Ioi

/-- Total mass of `C0 φ` on `(0, ∞)`. -/
theorem integral_C0 (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    ∫ y in Set.Ioi (0 : ℝ), C0 φ y = (∫ u, φ u) ^ 2 / 2 := by
  set A : ℝ → ℝ := fun y => ∫ u, φ u * φ (u + y) with hA
  have hAint : Integrable A := autocorr_integrable φ hcont hsupp
  have hAtot : ∫ y, A y = (∫ u, φ u) ^ 2 := autocorr_integral φ hcont hsupp
  have h1 : ∫ y in Ioi (0 : ℝ), C0 φ y = ∫ y in Ioi (0 : ℝ), A y :=
    setIntegral_congr_fun measurableSet_Ioi (fun y _ => C0_eq hsupp y)
  have h2 : ∫ y in Ioi (0 : ℝ), A y = ∫ y in Iic (0 : ℝ), A y := by
    have h := integral_comp_neg_Ioi (0 : ℝ) A
    rw [neg_zero] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi (fun y _ => (autocorr_even φ y).symm)
  have h3 : (∫ y in Iic (0 : ℝ), A y) + ∫ y in Ioi (0 : ℝ), A y = ∫ y, A y :=
    intervalIntegral.integral_Iic_add_Ioi hAint.integrableOn hAint.integrableOn
  rw [h1]
  linarith

/-- `H0 φ` is integrable on `(0, ∞)`. -/
theorem integrableOn_H0 (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    IntegrableOn (H0 φ) (Ioi (0 : ℝ)) :=
  ((integrableOn_C0 φ hcont hsupp).const_mul 2).sub (integrableOn_J0 φ hcont hsupp)

/-- Eq. (7.10): the Beta-model kernel has total mass zero. -/
theorem integral_H0 (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    ∫ y in Set.Ioi (0 : ℝ), H0 φ y = 0 := by
  have hC := integrableOn_C0 φ hcont hsupp
  have hJ := integrableOn_J0 φ hcont hsupp
  have h : ∫ y in Ioi (0 : ℝ), H0 φ y
      = 2 * (∫ y in Ioi (0 : ℝ), C0 φ y) - ∫ y in Ioi (0 : ℝ), J0 φ y := by
    show ∫ y in Ioi (0 : ℝ), (2 * C0 φ y - J0 φ y) = _
    rw [integral_sub (hC.const_mul 2) hJ, integral_const_mul]
  rw [h, integral_C0 φ hcont hsupp, integral_J0 φ hcont hsupp]
  ring

end GoldbachConditional

end

#print axioms GoldbachConditional.integral_C0
#print axioms GoldbachConditional.integral_J0
#print axioms GoldbachConditional.integral_H0
#print axioms GoldbachConditional.integrableOn_C0
#print axioms GoldbachConditional.integrableOn_J0
#print axioms GoldbachConditional.integrableOn_H0

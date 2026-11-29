import Mathlib

/-!
# Mellin transform of the weight `Φ(u) = √u · φ(u)`

`φ` is supported in `[1/3, 2/3]`.  We prove that the Mellin transform of `Φ` converges
everywhere (for continuous `φ`) and is integrable on every vertical line (for smooth `φ`).
-/

noncomputable section

namespace GoldbachConditional

open Real Complex Set MeasureTheory
open scoped FourierTransform ContDiff

/-- The Mellin transform of `Φ(u) = √u · φ(u)` converges for every `s : ℂ`, as soon as `φ` is
continuous and supported in `[1/3, 2/3]`. -/
theorem mellinConvergent_sqrt_mul (φ : ℝ → ℝ) (hcont : Continuous φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) (s : ℂ) :
    MellinConvergent (fun u : ℝ => ((Real.sqrt u * φ u : ℝ) : ℂ)) s := by
  unfold MellinConvergent
  set F : ℝ → ℂ := fun t : ℝ => (t : ℂ) ^ (s - 1) • ((Real.sqrt t * φ t : ℝ) : ℂ) with hF
  have hcontOn : ContinuousOn F (Icc (1/3 : ℝ) (2/3)) := by
    intro t ht
    have ht0 : t ≠ 0 := by
      have := ht.1
      intro h
      rw [h] at this
      norm_num at this
    have h1 : ContinuousAt (fun a : ℝ => (a : ℂ) ^ (s - 1)) t :=
      Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr ht0)
    have h2 : ContinuousAt (fun a : ℝ => ((Real.sqrt a * φ a : ℝ) : ℂ)) t :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.mul hcont)).continuousAt
    exact (h1.smul h2).continuousWithinAt
  have hIcc : IntegrableOn F (Icc (1/3 : ℝ) (2/3)) :=
    hcontOn.integrableOn_compact isCompact_Icc
  have hind : Integrable ((Icc (1/3 : ℝ) (2/3)).indicator F) :=
    (integrable_indicator_iff measurableSet_Icc).2 hIcc
  have heq : (Icc (1/3 : ℝ) (2/3)).indicator F = F := by
    funext t
    by_cases ht : t ∈ Icc (1/3 : ℝ) (2/3)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hφ : φ t = 0 := by
        by_contra h
        exact ht (hsupp t h)
      simp [hF, hφ]
  rw [heq] at hind
  exact hind.integrableOn

/-- The Fourier transform of an integrable function is bounded by its `L¹` norm. -/
theorem norm_fourier_le_integral_norm_aux (f : ℝ → ℂ) (x : ℝ) : ‖𝓕 f x‖ ≤ ∫ v, ‖f v‖ := by
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [Circle.norm_smul]

/-- The Fourier transform of a compactly supported `C²` function on `ℝ` is integrable
(it is `O(1 / (1 + x²))`). -/
theorem integrable_fourier_of_contDiff_two (G : ℝ → ℂ) (hG : ContDiff ℝ 2 G)
    (hGs : HasCompactSupport G) : Integrable (𝓕 G) := by
  have hint : ∀ n : ℕ, (n : ℕ∞) ≤ (2 : ℕ∞) → Integrable (iteratedDeriv n G) := by
    intro n hn
    have hn' : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
    have hc : Continuous (iteratedDeriv n G) := hG.continuous_iteratedDeriv n hn'
    have hs : HasCompactSupport (iteratedDeriv n G) := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (hGs.iteratedFDeriv n).comp_left (map_zero _)
    exact hc.integrable_of_hasCompactSupport hs
  have hG0 : Integrable G := by
    have := hint 0 (by norm_num)
    simpa using this
  have key : 𝓕 (iteratedDeriv 2 G) = fun x : ℝ => (2 * π * I * x) ^ 2 • 𝓕 G x :=
    Real.fourier_iteratedDeriv (N := 2) (n := 2) (by exact_mod_cast hG) hint le_rfl
  set C₀ : ℝ := ∫ v, ‖G v‖ with hC₀
  set C₂ : ℝ := ∫ v, ‖iteratedDeriv 2 G v‖ with hC₂
  have hcont : Continuous (𝓕 G) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hG0
  have hbound : ∀ x : ℝ, ‖𝓕 G x‖ ≤ (C₀ + C₂) * (1 + x ^ 2)⁻¹ := by
    intro x
    have h0 : ‖𝓕 G x‖ ≤ C₀ := norm_fourier_le_integral_norm_aux G x
    have h2 : ‖𝓕 (iteratedDeriv 2 G) x‖ ≤ C₂ := norm_fourier_le_integral_norm_aux _ x
    rw [key] at h2
    have hnorm : ‖(2 * (π : ℂ) * I * x) ^ 2 • 𝓕 G x‖ = (2 * π) ^ 2 * x ^ 2 * ‖𝓕 G x‖ := by
      rw [norm_smul, norm_pow]
      have : ‖2 * (π : ℂ) * I * x‖ = 2 * π * |x| := by
        simp [abs_of_pos Real.pi_pos]
      rw [this, mul_pow, sq_abs]
    simp only [hnorm] at h2
    have hpi : (1 : ℝ) ≤ (2 * π) ^ 2 := by
      have : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
      nlinarith
    have hnn : 0 ≤ x ^ 2 * ‖𝓕 G x‖ := by positivity
    have h3 : x ^ 2 * ‖𝓕 G x‖ ≤ C₂ := by nlinarith
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    nlinarith
  exact (integrable_inv_one_add_sq.const_mul (C₀ + C₂)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

/-- The Mellin transform of `Φ(u) = √u · φ(u)` is integrable along every vertical line, for
`φ` of class `C²` and supported in `[1/3, 2/3]`. -/
theorem verticalIntegrable_mellin_sqrt_mul_of_contDiff_two (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) (σ : ℝ) :
    Complex.VerticalIntegrable (mellin (fun u : ℝ => ((Real.sqrt u * φ u : ℝ) : ℂ))) σ := by
  -- the function whose Fourier transform is the Mellin transform on the line `re s = σ`
  set G : ℝ → ℂ := fun u : ℝ =>
    ((Real.exp (-σ * u) * (Real.exp (-u / 2) * φ (Real.exp (-u))) : ℝ) : ℂ) with hG
  have hGsmooth : ContDiff ℝ 2 G := by
    have hreal : ContDiff ℝ 2
        (fun u : ℝ => Real.exp (-σ * u) * (Real.exp (-u / 2) * φ (Real.exp (-u)))) := by
      have h1 : ContDiff ℝ 2 (fun u : ℝ => Real.exp (-σ * u)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
      have h2 : ContDiff ℝ 2 (fun u : ℝ => Real.exp (-u / 2)) :=
        Real.contDiff_exp.comp (contDiff_id.neg.div_const 2)
      have h3 : ContDiff ℝ 2 (fun u : ℝ => φ (Real.exp (-u))) :=
        hφ.comp (Real.contDiff_exp.comp contDiff_id.neg)
      exact h1.mul (h2.mul h3)
    exact Complex.ofRealCLM.contDiff.comp hreal
  have hGsupp : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -Real.log (2/3)) (b := -Real.log (1/3))) ?_
    intro u hu
    have hφ0 : φ (Real.exp (-u)) = 0 := by
      by_contra h
      obtain ⟨h1, h2⟩ := hsupp _ h
      apply hu
      constructor
      · have := Real.log_le_log (Real.exp_pos _) h2
        rw [Real.log_exp] at this
        linarith
      · have := Real.log_le_log (by norm_num : (0 : ℝ) < 1/3) h1
        rw [Real.log_exp] at this
        linarith
    simp [hG, hφ0]
  have hFint : Integrable (𝓕 G) := integrable_fourier_of_contDiff_two G hGsmooth hGsupp
  have hscaled : Integrable (fun y : ℝ => 𝓕 G (y / (2 * π))) :=
    hFint.comp_div (by positivity)
  -- identify with the Mellin transform
  have hfun : (fun u : ℝ => Real.exp (-σ * u) •
      (((Real.sqrt (Real.exp (-u)) * φ (Real.exp (-u)) : ℝ) : ℂ))) = G := by
    funext u
    simp only [hG]
    rw [show -u / 2 = (-u) / 2 by ring, Real.exp_half]
    simp [Complex.real_smul]
  unfold Complex.VerticalIntegrable
  refine hscaled.congr (Filter.Eventually.of_forall fun y => ?_)
  show 𝓕 G (y / (2 * π)) = mellin (fun u : ℝ => ((Real.sqrt u * φ u : ℝ) : ℂ)) (σ + y * I)
  rw [mellin_eq_fourier]
  have hre : ((σ : ℂ) + y * I).re = σ := by simp
  have him : ((σ : ℂ) + y * I).im = y := by simp
  rw [hre, him, hfun]

/-- The Mellin transform of `Φ(u) = √u · φ(u)` is integrable along every vertical line, for
`φ` smooth and supported in `[1/3, 2/3]`. -/
theorem verticalIntegrable_mellin_sqrt_mul (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) (σ : ℝ) :
    Complex.VerticalIntegrable (mellin (fun u : ℝ => ((Real.sqrt u * φ u : ℝ) : ℂ))) σ := by
  have h2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) φ := contDiff_infty.1 hφ 2
  exact verticalIntegrable_mellin_sqrt_mul_of_contDiff_two φ (by exact_mod_cast h2) hsupp σ

end GoldbachConditional

#print axioms GoldbachConditional.mellinConvergent_sqrt_mul
#print axioms GoldbachConditional.verticalIntegrable_mellin_sqrt_mul_of_contDiff_two
#print axioms GoldbachConditional.verticalIntegrable_mellin_sqrt_mul

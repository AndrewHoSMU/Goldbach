/-
  Li & Liu, "A conditional proof of the Goldbach conjecture", Lemma 7.1 / Lemma 3.5, eq. (7.3),
  on the initial contour:

      P(N) = (2πi)⁻² ∫_{(σ)} ∫_{(σ)} N^{s+z} Φ̃(s) Φ̃(z) P_N(s,z) ds dz       for every σ > 1/2.

  Unconditional (the paper: "holds unconditionally for σ > 1/2 by absolute convergence").
  What is NOT proved here is the passage to a line 0 < σ ≤ 1/9, which needs GRH(N) and growth
  bounds for L'/L.
-/
import Section7Diagonal

open Complex Filter Topology MeasureTheory Finset
open scoped ArithmeticFunction.vonMangoldt Real ComplexConjugate LSeries.notation

noncomputable section

namespace GoldbachConditional

/-! ## Definitions -/

/-- `g_χ(s) = (L'/L)(1/2 + s, χ)`, eq. (2.13). -/
def gchi {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)

/-- The character kernel `P_N(s,z) = (2/φ(N)) ∑_{χ odd} g_χ(s) g_{χ̄}(z)`, eq. (2.6). -/
def PNker (N : ℕ) [NeZero N] (s z : ℂ) : ℂ :=
  2 / (N.totient : ℂ) * ∑ χ : DirichletCharacter ℂ N, oddInd χ * (gchi χ s * gchi χ⁻¹ z)

/-- `e_n = χ(n) Λ(n) / √n`. -/
def ecoef {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  χ (n : ZMod N) * (((Λ n) / Real.sqrt n : ℝ) : ℂ)

/-- The single-variable integrand `N^s Φ̃(s) g_χ(s)` on the line `s = σ + it`, eq. (2.31). -/
def aker (φ : ℝ → ℝ) (N : ℕ) [NeZero N] (σ : ℝ) (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ :=
  ((N : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) * PhiM φ ((σ : ℂ) + t * I) * gchi χ ((σ : ℂ) + t * I)

/-! ## The logarithmic derivative as a Dirichlet series -/

/-- For `Re s > 1/2`: `g_χ(s) = −∑ Λ(n) χ(n) n^{-1/2-s}`. -/
lemma gchi_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    gchi χ s = -∑' n : ℕ, LSeries.term (↗χ * ↗Λ) (1 / 2 + s) n := by
  have hw : 1 < (1 / 2 + s).re := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    linarith
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hw
  unfold gchi
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hw,
    DirichletCharacter.LFunction_eq_LSeries χ hw]
  have h' : -∑' n : ℕ, LSeries.term (↗χ * ↗Λ) (1 / 2 + s) n = -(L (↗χ * ↗Λ) (1 / 2 + s)) := rfl
  rw [h', h]
  ring

lemma ecoef_zero {N : ℕ} (χ : DirichletCharacter ℂ N) : ecoef χ 0 = 0 := by
  simp [ecoef]

lemma norm_ecoef_le {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖ecoef χ n‖ ≤ Λ n / Real.sqrt n := by
  have h0 : 0 ≤ Λ n / Real.sqrt n :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  unfold ecoef
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  calc ‖χ (n : ZMod N)‖ * (Λ n / Real.sqrt n) ≤ 1 * (Λ n / Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one _) h0
    _ = Λ n / Real.sqrt n := one_mul _

/-- Term-by-term: `N^s Φ̃(s) · χ(n)Λ(n) n^{-1/2-s} = e_n · (n/N)^{-s} Φ̃(s)`. -/
lemma term_eq (φ : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (χ : DirichletCharacter ℂ N) (σ t : ℝ) (n : ℕ) :
    ((N : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) * PhiM φ ((σ : ℂ) + t * I) *
        LSeries.term (↗χ * ↗Λ) (1 / 2 + ((σ : ℂ) + t * I)) n =
      ecoef χ n * Gker φ N σ n t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ecoef_zero]
  · have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : (0 : ℝ) < (n : ℝ) / N := div_pos hnR hNR
    have key : ∀ s : ℂ, ((N : ℝ) : ℂ) ^ s / (n : ℂ) ^ (1 / 2 + s) =
        (1 / ((Real.sqrt n : ℝ) : ℂ)) * (((n : ℝ) / N : ℝ) : ℂ) ^ (-s) := by
      intro s
      have hn' : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
      have h1 : (1 : ℂ) / ((Real.sqrt n : ℝ) : ℂ) = cexp (-((Real.log n : ℂ) / 2)) := by
        have hs : Real.sqrt n = Real.exp (Real.log n / 2) := by
          rw [Real.exp_half, Real.exp_log hnR]
        rw [hs, Complex.ofReal_exp, one_div, ← Complex.exp_neg]
        congr 1
        push_cast
        ring
      rw [h1, hn', cpow_ofReal_pos hNR, cpow_ofReal_pos hnR, cpow_ofReal_pos hx,
        Real.log_div hnR.ne' hNR.ne', ← Complex.exp_sub, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [LSeries.term_of_ne_zero hn.ne']
    unfold ecoef Gker
    rw [Complex.ofReal_div]
    simp only [Pi.mul_apply]
    calc ((N : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) * PhiM φ ((σ : ℂ) + t * I) *
          (χ (n : ZMod N) * ((Λ n : ℝ) : ℂ) / (n : ℂ) ^ (1 / 2 + ((σ : ℂ) + t * I)))
        = χ (n : ZMod N) * ((Λ n : ℝ) : ℂ) *
            (((N : ℝ) : ℂ) ^ ((σ : ℂ) + t * I) / (n : ℂ) ^ (1 / 2 + ((σ : ℂ) + t * I))) *
            PhiM φ ((σ : ℂ) + t * I) := by ring
      _ = _ := by rw [key]; ring

/-- `∑ |e_n| (n/N)^{-σ} < ∞` for `σ > 1/2`. -/
lemma summable_ecoef {N : ℕ} (hN : 0 < N) (χ : DirichletCharacter ℂ N) {σ : ℝ}
    (hσ : 1 / 2 < σ) :
    Summable (fun n : ℕ => ‖ecoef χ n‖ * ((n : ℝ) / N) ^ (-σ)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < (σ - 1 / 2) / 2 := by linarith
  have hcmp : Summable (fun n : ℕ =>
      ((N : ℝ) ^ σ / ((σ - 1 / 2) / 2)) * ((n : ℝ) ^ (1 + (σ - 1 / 2) / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left _
  have hNσ : 0 < (N : ℝ) ^ σ := Real.rpow_pos_of_pos hNR σ
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hcmp
  · exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ecoef_zero, norm_zero, zero_mul]
      positivity
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have ha : 0 < (n : ℝ) ^ ((σ - 1 / 2) / 2) := Real.rpow_pos_of_pos hnR _
      have hq : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hnR σ
      have hr : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
      have hm : 0 < (n : ℝ) ^ (1 + (σ - 1 / 2) / 2) := Real.rpow_pos_of_pos hnR _
      have hx : ((n : ℝ) / N) ^ (-σ) = (N : ℝ) ^ σ / (n : ℝ) ^ σ := by
        rw [Real.rpow_neg (div_pos hnR hNR).le, Real.div_rpow hnR.le hNR.le, inv_div]
      have hrq : Real.sqrt n * (n : ℝ) ^ σ =
          (n : ℝ) ^ ((σ - 1 / 2) / 2) * (n : ℝ) ^ (1 + (σ - 1 / 2) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hnR, ← Real.rpow_add hnR]
        congr 1
        ring
      have hminv : ((n : ℝ) ^ (1 + (σ - 1 / 2) / 2))⁻¹ =
          (n : ℝ) ^ ((σ - 1 / 2) / 2) / (Real.sqrt n * (n : ℝ) ^ σ) := by
        rw [hrq]; field_simp
      have hΛ : Λ n ≤ (n : ℝ) ^ ((σ - 1 / 2) / 2) / ((σ - 1 / 2) / 2) :=
        le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_rpow_div hnR.le hε)
      have he : ‖ecoef χ n‖ ≤ (n : ℝ) ^ ((σ - 1 / 2) / 2) / ((σ - 1 / 2) / 2) / Real.sqrt n :=
        le_trans (norm_ecoef_le χ n) (div_le_div_of_nonneg_right hΛ hr.le)
      rw [hx, hminv]
      calc ‖ecoef χ n‖ * ((N : ℝ) ^ σ / (n : ℝ) ^ σ)
          ≤ (n : ℝ) ^ ((σ - 1 / 2) / 2) / ((σ - 1 / 2) / 2) / Real.sqrt n *
              ((N : ℝ) ^ σ / (n : ℝ) ^ σ) :=
            mul_le_mul_of_nonneg_right he (div_pos hNσ hq).le
        _ = (N : ℝ) ^ σ / ((σ - 1 / 2) / 2) *
              ((n : ℝ) ^ ((σ - 1 / 2) / 2) / (Real.sqrt n * (n : ℝ) ^ σ)) := by ring

/-! ## One character: `∫ N^s Φ̃(s) g_χ(s) = −(2π/√N) ∑ Λ(n) χ(n) φ(n/N)` -/

section OneCharacter

variable (φ : ℝ → ℝ) {N : ℕ} [NeZero N] {σ : ℝ}

/-- The integrand is the series `−∑ e_n G_n(t)`. -/
lemma aker_eq_tsum (hσ : 1 / 2 < σ) (χ : DirichletCharacter ℂ N) (t : ℝ) :
    aker φ N σ χ t = ∑' n : ℕ, -(ecoef χ n) * Gker φ N σ n t := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hs : 1 / 2 < ((σ : ℂ) + t * I).re := by simpa using hσ
  unfold aker
  rw [gchi_eq χ hs, mul_neg, ← tsum_mul_left, ← tsum_neg]
  refine tsum_congr fun n => ?_
  rw [term_eq φ hN χ σ t n]
  ring

lemma norm_term_aker (χ : DirichletCharacter ℂ N) (n : ℕ) (t : ℝ) :
    ‖-(ecoef χ n) * Gker φ N σ n t‖ =
      ‖ecoef χ n‖ * ((n : ℝ) / N) ^ (-σ) * ‖PhiM φ ((σ : ℂ) + t * I)‖ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ecoef_zero]
  · rw [norm_mul, norm_neg, norm_Gker φ hN hn]
    ring

/-- Integrability of `t ↦ N^s Φ̃(s) g_χ(s)` on a line `σ > 1/2`. -/
lemma integrable_aker (hσ : 1 / 2 < σ) (hVI : Complex.VerticalIntegrable (PhiM φ) σ)
    (χ : DirichletCharacter ℂ N) : Integrable (aker φ N σ χ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hVI' : Integrable (fun t : ℝ => PhiM φ ((σ : ℂ) + t * I)) := hVI
  have hE := summable_ecoef hN χ hσ
  have hFint : ∀ n : ℕ, Integrable (fun t : ℝ => -(ecoef χ n) * Gker φ N σ n t) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ecoef_zero]
    · exact (integrable_Gker φ hN hn hVI).const_mul _
  have hsumt : ∀ t : ℝ, Summable (fun n : ℕ => ‖-(ecoef χ n) * Gker φ N σ n t‖) := by
    intro t
    simp_rw [norm_term_aker φ χ]
    exact hE.mul_right _
  have hfun : aker φ N σ χ = fun t => ∑' n : ℕ, -(ecoef χ n) * Gker φ N σ n t :=
    funext fun t => aker_eq_tsum φ hσ χ t
  rw [hfun]
  refine Integrable.mono' (hVI'.norm.const_mul (∑' n : ℕ, ‖ecoef χ n‖ * ((n : ℝ) / N) ^ (-σ)))
    ?_ (Filter.Eventually.of_forall fun t => ?_)
  · -- measurability: pointwise limit of the partial sums
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (k : ℕ) (t : ℝ) => ∑ n ∈ range k, -(ecoef χ n) * Gker φ N σ n t)
      (fun k => ?_) (Filter.Eventually.of_forall fun t => ?_)
    · exact (integrable_finsetSum _ fun n _ => hFint n).aestronglyMeasurable
    · exact (hsumt t).of_norm.hasSum.tendsto_sum_nat
  · calc ‖∑' n : ℕ, -(ecoef χ n) * Gker φ N σ n t‖
        ≤ ∑' n : ℕ, ‖-(ecoef χ n) * Gker φ N σ n t‖ := norm_tsum_le_tsum_norm (hsumt t)
      _ = (∑' n : ℕ, ‖ecoef χ n‖ * ((n : ℝ) / N) ^ (-σ)) * ‖PhiM φ ((σ : ℂ) + t * I)‖ := by
          simp_rw [norm_term_aker φ χ]
          rw [tsum_mul_right]

/-- **Eq. (2.31)/(7.2) on a line `σ > 1/2`**:
`∫ N^s Φ̃(s) (L'/L)(1/2+s, χ) dt = −(2π/√N) ∑_{n ≤ N} Λ(n) χ(n) φ(n/N)`. -/
lemma integral_aker (hσ : 1 / 2 < σ) (hcont : Continuous φ) (hφ1 : ∀ u, 1 < u → φ u = 0)
    (hMC : MellinConvergent (fun u : ℝ => ((PhiW φ u : ℝ) : ℂ)) (σ : ℂ))
    (hVI : Complex.VerticalIntegrable (PhiM φ) σ) (χ : DirichletCharacter ℂ N) :
    ∫ t : ℝ, aker φ N σ χ t =
      -(2 * π : ℂ) / ((Real.sqrt N : ℝ) : ℂ) * Pchi φ N χ := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hE := summable_ecoef hN χ hσ
  have hFint : ∀ n : ℕ, Integrable (fun t : ℝ => -(ecoef χ n) * Gker φ N σ n t) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ecoef_zero]
    · exact (integrable_Gker φ hN hn hVI).const_mul _
  have hnorm : ∀ n : ℕ, ∫ t : ℝ, ‖-(ecoef χ n) * Gker φ N σ n t‖ =
      ‖ecoef χ n‖ * ((n : ℝ) / N) ^ (-σ) * ∫ t : ℝ, ‖PhiM φ ((σ : ℂ) + t * I)‖ := by
    intro n
    simp_rw [norm_term_aker φ χ]
    rw [MeasureTheory.integral_const_mul]
  have hFsum : Summable fun n : ℕ => ∫ t : ℝ, ‖-(ecoef χ n) * Gker φ N σ n t‖ := by
    simp_rw [hnorm]
    exact hE.mul_right _
  have hfun : aker φ N σ χ = fun t => ∑' n : ℕ, -(ecoef χ n) * Gker φ N σ n t :=
    funext fun t => aker_eq_tsum φ hσ χ t
  rw [hfun, ← integral_tsum_of_summable_integral_norm hFint hFsum]
  have hterm : ∀ n : ℕ, ∫ t : ℝ, -(ecoef χ n) * Gker φ N σ n t =
      -(2 * π : ℂ) / ((Real.sqrt N : ℝ) : ℂ) * ((coeff φ N n : ℂ) * χ (n : ZMod N)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ecoef_zero, coeff]
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hσ0 : 0 < σ := by linarith
      rw [MeasureTheory.integral_const_mul, integral_Gker φ hN hn hcont hMC hVI]
      have hreal : Λ n / Real.sqrt n * PhiW φ ((n : ℝ) / N) = coeff φ N n / Real.sqrt N := by
        unfold PhiW coeff
        rw [Real.sqrt_div hnR.le]
        have h1 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
        have h2 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNR).ne'
        field_simp
      have hC : (((Λ n) / Real.sqrt n : ℝ) : ℂ) * ((PhiW φ ((n : ℝ) / N) : ℝ) : ℂ) =
          (coeff φ N n : ℂ) / ((Real.sqrt N : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hreal, Complex.ofReal_div]
      unfold ecoef
      calc -(χ (n : ZMod N) * (((Λ n) / Real.sqrt n : ℝ) : ℂ)) *
            ((2 * π : ℂ) * ((PhiW φ ((n : ℝ) / N) : ℝ) : ℂ))
          = -(2 * π : ℂ) * χ (n : ZMod N) *
              ((((Λ n) / Real.sqrt n : ℝ) : ℂ) * ((PhiW φ ((n : ℝ) / N) : ℝ) : ℂ)) := by ring
        _ = _ := by rw [hC]; ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  congr 1
  unfold Pchi
  refine tsum_eq_sum fun n hn => ?_
  have hnN : N < n := by
    by_contra hle
    exact hn (mem_range.mpr (by omega))
  have hgt : 1 < (n : ℝ) / N := by
    rw [one_lt_div hNR]; exact_mod_cast hnN
  unfold coeff
  rw [hφ1 _ hgt]
  simp

end OneCharacter

/-! ## The moment -/

/-- `χ⁻¹ = χ̄` pointwise. -/
lemma inv_apply_eq_conj {N : ℕ} (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    χ⁻¹ a = conj (χ a) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases ha : IsUnit a
  · have h1 : ‖χ a‖ = 1 := by
      obtain ⟨u, rfl⟩ := ha
      exact χ.unit_norm_eq_one u
    exact Complex.inv_eq_conj h1
  · rw [MulChar.map_nonunit χ ha]; simp

lemma Pchi_inv (φ : ℝ → ℝ) {N : ℕ} (χ : DirichletCharacter ℂ N) :
    Pchi φ N χ⁻¹ = conj (Pchi φ N χ) := by
  unfold Pchi
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, Complex.conj_ofReal, inv_apply_eq_conj]

open Classical in
/-- The odd moment as a complex sum with the odd indicator. -/
lemma Pmom_cast (φ : ℝ → ℝ) (N : ℕ) : ((Pmom φ N : ℝ) : ℂ) = 2 / (N.totient : ℂ) *
    ∑ χ : DirichletCharacter ℂ N, oddInd χ * (((‖Pchi φ N χ‖ ^ 2 : ℝ) : ℂ) / N) := by
  unfold Pmom
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  · push_cast; rfl
  · refine Finset.sum_congr rfl fun χ _ => ?_
    unfold oddInd
    split_ifs <;> simp

/-- **Lemma 7.1, eq. (7.3), on a line `σ > 1/2` (unconditional).** -/
theorem mellinPair_PNker (φ : ℝ → ℝ) {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 1 / 2 < σ)
    (hcont : Continuous φ) (hφ1 : ∀ u, 1 < u → φ u = 0)
    (hMC : MellinConvergent (fun u : ℝ => ((PhiW φ u : ℝ) : ℂ)) (σ : ℂ))
    (hVI : Complex.VerticalIntegrable (PhiM φ) σ) :
    mellinPair φ N σ (PNker N) = ((Pmom φ N : ℝ) : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hNC : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNR.ne'
  -- the integrand as a finite sum of products of one-variable functions
  have h1 : ∀ t u : ℝ,
      ((N : ℝ) : ℂ) ^ (((σ : ℂ) + t * I) + ((σ : ℂ) + u * I)) *
        PhiM φ ((σ : ℂ) + t * I) * PhiM φ ((σ : ℂ) + u * I) *
        PNker N ((σ : ℂ) + t * I) ((σ : ℂ) + u * I) =
      ∑ χ : DirichletCharacter ℂ N,
        (2 / (N.totient : ℂ) * oddInd χ * aker φ N σ χ t) * aker φ N σ χ⁻¹ u := by
    intro t u
    unfold PNker aker
    rw [Complex.cpow_add _ _ hNC, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    ring
  unfold mellinPair
  simp_rw [h1]
  -- inner integral
  have hin : ∀ t : ℝ, ∫ u : ℝ, ∑ χ : DirichletCharacter ℂ N,
      (2 / (N.totient : ℂ) * oddInd χ * aker φ N σ χ t) * aker φ N σ χ⁻¹ u =
      ∑ χ : DirichletCharacter ℂ N, (2 / (N.totient : ℂ) * oddInd χ * aker φ N σ χ t) *
        (-(2 * π : ℂ) / ((Real.sqrt N : ℝ) : ℂ) * Pchi φ N χ⁻¹) := by
    intro t
    rw [integral_finsetSum _ fun χ _ => (integrable_aker φ hσ hVI χ⁻¹).const_mul _]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [MeasureTheory.integral_const_mul, integral_aker φ hσ hcont hφ1 hMC hVI χ⁻¹]
  simp_rw [hin]
  -- outer integral
  rw [integral_finsetSum _ fun χ _ =>
    (((integrable_aker φ hσ hVI χ).const_mul _).mul_const _)]
  have hout : ∀ χ : DirichletCharacter ℂ N, ∫ t : ℝ,
      (2 / (N.totient : ℂ) * oddInd χ * aker φ N σ χ t) *
        (-(2 * π : ℂ) / ((Real.sqrt N : ℝ) : ℂ) * Pchi φ N χ⁻¹) =
      (2 * (π : ℂ)) ^ 2 * (2 / (N.totient : ℂ) *
        (oddInd χ * (((‖Pchi φ N χ‖ ^ 2 : ℝ) : ℂ) / N))) := by
    intro χ
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
      integral_aker φ hσ hcont hφ1 hMC hVI χ, Pchi_inv]
    have hsq : ((‖Pchi φ N χ‖ ^ 2 : ℝ) : ℂ) = Pchi φ N χ * conj (Pchi φ N χ) := by
      rw [Complex.mul_conj']; push_cast; rfl
    have hsqrt : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = (N : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hNR.le, Complex.ofReal_natCast]
    have hs0 : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hNR).ne'
    rw [hsq, ← hsqrt]
    field_simp
  rw [Finset.sum_congr rfl fun χ _ => hout χ, ← Finset.mul_sum, ← mul_assoc,
    one_div_mul_cancel (by simp [Real.pi_ne_zero] : (2 * (π : ℂ)) ^ 2 ≠ 0), one_mul,
    ← Finset.mul_sum, Pmom_cast]

end GoldbachConditional

#print axioms GoldbachConditional.mellinPair_PNker

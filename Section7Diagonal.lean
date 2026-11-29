/-
  Li & Liu, "A conditional proof of the Goldbach conjecture", Lemma 7.2, eq. (7.5):

      (2πi)⁻² ∫_{(σ)} ∫_{(σ)} N^{s+z} Φ̃(s) Φ̃(z) D_N(s+z) ds dz  =  D(N)        (σ > 0).

  Unconditional.  Proved here from Mathlib's Mellin inversion theorem and an exchange of the
  Dirichlet series with the integral, for a weight `φ` that is continuous, vanishes on `(1, ∞)`,
  and whose companion `Φ(u) = √u φ(u)` has a convergent Mellin transform that is integrable on
  the line `Re s = σ`.  (Those two analytic conditions are proved for smooth weights supported
  in `[1/3, 2/3]` in `MellinDecay.lean`.)
-/
import Section3

open Complex Filter Topology MeasureTheory Finset
open scoped ArithmeticFunction.vonMangoldt Real

noncomputable section

namespace GoldbachConditional

/-! ## Definitions -/

/-- The diagonal series `D_N(w) = ∑_{(n,N)=1} Λ(n)² n^{-1-w}`, eq. (2.11). -/
def DNker (N : ℕ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, if n.Coprime N then ((Λ n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0

/-- The companion weight `Φ(u) = √u φ(u)`, eq. (2.5). -/
def PhiW (φ : ℝ → ℝ) (u : ℝ) : ℝ := Real.sqrt u * φ u

/-- Its Mellin transform `Φ̃(s) = ∫₀^∞ Φ(u) u^{s-1} du`, eq. (2.7). -/
def PhiM (φ : ℝ → ℝ) (s : ℂ) : ℂ := mellin (fun u => ((PhiW φ u : ℝ) : ℂ)) s

/-- The double Mellin pairing on the line `Re s = Re z = σ`:
`(2πi)⁻² ∫_{(σ)} ∫_{(σ)} N^{s+z} Φ̃(s) Φ̃(z) F(s,z) ds dz`  (with `ds dz = i² dt du`). -/
def mellinPair (φ : ℝ → ℝ) (N : ℕ) (σ : ℝ) (F : ℂ → ℂ → ℂ) : ℂ :=
  1 / (2 * (π : ℂ)) ^ 2 * ∫ t : ℝ, ∫ u : ℝ,
    ((N : ℝ) : ℂ) ^ (((σ : ℂ) + t * I) + ((σ : ℂ) + u * I)) *
      PhiM φ ((σ : ℂ) + t * I) * PhiM φ ((σ : ℂ) + u * I) *
      F ((σ : ℂ) + t * I) ((σ : ℂ) + u * I)

/-- `c_n = Λ(n)²/n` for `(n,N) = 1`, else `0`. -/
def dcoef (N n : ℕ) : ℝ := if n.Coprime N then (Λ n) ^ 2 / n else 0

/-- `G_n(t) = (n/N)^{-(σ+it)} Φ̃(σ+it)`: the integrand of the inverse Mellin transform at `n/N`. -/
def Gker (φ : ℝ → ℝ) (N : ℕ) (σ : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ((((n : ℝ) / N : ℝ)) : ℂ) ^ (-((σ : ℂ) + t * I)) * PhiM φ ((σ : ℂ) + t * I)

/-! ## Elementary facts -/

lemma dcoef_nonneg (N n : ℕ) : 0 ≤ dcoef N n := by
  unfold dcoef; split_ifs <;> positivity

lemma dcoef_zero (N : ℕ) : dcoef N 0 = 0 := by
  unfold dcoef; simp

lemma cpow_ofReal_pos {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (a : ℂ) ^ w = cexp ((Real.log a : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), ← Complex.ofReal_log ha.le]

/-- `N^{s+z} n^{-1-s-z} = n⁻¹ (n/N)^{-s} (n/N)^{-z}`, term by term in the Dirichlet series. -/
lemma diag_term (φ : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (n : ℕ) (s z : ℂ) :
    ((N : ℝ) : ℂ) ^ (s + z) * PhiM φ s * PhiM φ z *
      (if n.Coprime N then ((Λ n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ (1 + (s + z)) else 0) =
    (dcoef N n : ℂ) * ((((n : ℝ) / N : ℝ) : ℂ) ^ (-s) * PhiM φ s) *
      ((((n : ℝ) / N : ℝ) : ℂ) ^ (-z) * PhiM φ z) := by
  unfold dcoef
  by_cases hc : n.Coprime N
  · rw [if_pos hc, if_pos hc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hx : (0 : ℝ) < (n : ℝ) / N := div_pos hnR hNR
      have key : ((N : ℝ) : ℂ) ^ (s + z) / (n : ℂ) ^ (1 + (s + z)) =
          (1 / ((n : ℝ) : ℂ)) * (((n : ℝ) / N : ℝ) : ℂ) ^ (-s) *
            (((n : ℝ) / N : ℝ) : ℂ) ^ (-z) := by
        have hn' : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
        rw [hn', cpow_ofReal_pos hNR, cpow_ofReal_pos hnR, cpow_ofReal_pos hx,
          cpow_ofReal_pos hx, Real.log_div hnR.ne' hNR.ne']
        have h1 : (1 : ℂ) / ((n : ℝ) : ℂ) = cexp (-(Real.log n : ℂ)) := by
          rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hnR, one_div]
        rw [h1, ← Complex.exp_sub, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hcast : (((Λ n) ^ 2 / n : ℝ) : ℂ) = ((Λ n : ℝ) : ℂ) ^ 2 / ((n : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast]
      calc ((N : ℝ) : ℂ) ^ (s + z) * PhiM φ s * PhiM φ z *
            (((Λ n : ℝ) : ℂ) ^ 2 / (n : ℂ) ^ (1 + (s + z)))
          = ((Λ n : ℝ) : ℂ) ^ 2 * (((N : ℝ) : ℂ) ^ (s + z) / (n : ℂ) ^ (1 + (s + z))) *
              PhiM φ s * PhiM φ z := by ring
        _ = _ := by rw [key]; ring
  · rw [if_neg hc, if_neg hc]; simp

lemma norm_Gker (φ : ℝ → ℝ) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (σ t : ℝ) :
    ‖Gker φ N σ n t‖ = ((n : ℝ) / N) ^ (-σ) * ‖PhiM φ ((σ : ℂ) + t * I)‖ := by
  have hx : (0 : ℝ) < (n : ℝ) / N := div_pos (by exact_mod_cast hn) (by exact_mod_cast hN)
  unfold Gker
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma integrable_Gker (φ : ℝ → ℝ) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {σ : ℝ}
    (hVI : Complex.VerticalIntegrable (PhiM φ) σ) : Integrable (Gker φ N σ n) := by
  have hx : (0 : ℝ) < (n : ℝ) / N := div_pos (by exact_mod_cast hn) (by exact_mod_cast hN)
  have hVI' : Integrable (fun t : ℝ => PhiM φ ((σ : ℂ) + t * I)) := hVI
  have hc : Continuous (fun t : ℝ => ((((n : ℝ) / N : ℝ)) : ℂ) ^ (-((σ : ℂ) + t * I))) :=
    (by fun_prop : Continuous fun t : ℝ => -((σ : ℂ) + t * I)).const_cpow
      (Or.inl (by exact_mod_cast hx.ne'))
  refine Integrable.mono' (hVI'.norm.const_mul (((n : ℝ) / N) ^ (-σ)))
    (hc.aestronglyMeasurable.mul hVI'.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun t => (norm_Gker φ hN hn σ t).le

/-- Mellin inversion at the point `n/N`. -/
lemma integral_Gker (φ : ℝ → ℝ) {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {σ : ℝ}
    (hcont : Continuous φ)
    (hMC : MellinConvergent (fun u : ℝ => ((PhiW φ u : ℝ) : ℂ)) (σ : ℂ))
    (hVI : Complex.VerticalIntegrable (PhiM φ) σ) :
    ∫ t : ℝ, Gker φ N σ n t = (2 * π : ℂ) * ((PhiW φ ((n : ℝ) / N) : ℝ) : ℂ) := by
  have hx : (0 : ℝ) < (n : ℝ) / N := div_pos (by exact_mod_cast hn) (by exact_mod_cast hN)
  have hfc : Continuous (fun u : ℝ => ((PhiW φ u : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.mul hcont)
  have h := mellinInv_mellin_eq σ (fun u : ℝ => ((PhiW φ u : ℝ) : ℂ)) hx hMC hVI
    hfc.continuousAt
  unfold mellinInv at h
  have hI : ∫ t : ℝ, Gker φ N σ n t =
      ∫ y : ℝ, ((((n : ℝ) / N : ℝ)) : ℂ) ^ (-((σ : ℂ) + y * I)) •
        mellin (fun u : ℝ => ((PhiW φ u : ℝ) : ℂ)) ((σ : ℂ) + y * I) := rfl
  rw [hI]
  have h2 : (2 * π : ℝ) • ((1 / (2 * π) : ℝ) •
      ∫ y : ℝ, ((((n : ℝ) / N : ℝ)) : ℂ) ^ (-((σ : ℂ) + y * I)) •
        mellin (fun u : ℝ => ((PhiW φ u : ℝ) : ℂ)) ((σ : ℂ) + y * I)) =
      (2 * π : ℝ) • ((PhiW φ ((n : ℝ) / N) : ℝ) : ℂ) := by rw [h]
  rw [smul_smul, mul_one_div_cancel (by positivity : (2 * π : ℝ) ≠ 0), one_smul] at h2
  rw [h2, Complex.real_smul]
  push_cast
  ring

/-- The diagonal coefficients are summable against `(n/N)^{-2σ}` for every `σ > 0`. -/
lemma summable_dcoef {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => dcoef N n * ((n : ℝ) / N) ^ (-σ) * ((n : ℝ) / N) ^ (-σ)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hcmp : Summable (fun n : ℕ => (4 / σ ^ 2 * ((N : ℝ) ^ σ) ^ 2) * ((n : ℝ) ^ (1 + σ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hcmp
  · exact mul_nonneg (mul_nonneg (dcoef_nonneg N n) (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (by positivity) _)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [dcoef_zero]
      simp only [zero_mul]
      positivity
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hp0 : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hnR σ
      have hNσ : 0 < (N : ℝ) ^ σ := Real.rpow_pos_of_pos hNR σ
      have hx : ((n : ℝ) / N) ^ (-σ) = (N : ℝ) ^ σ / (n : ℝ) ^ σ := by
        rw [Real.rpow_neg (div_pos hnR hNR).le, Real.div_rpow hnR.le hNR.le, inv_div]
      have hn1 : (n : ℝ) ^ (1 + σ) = n * (n : ℝ) ^ σ := by
        rw [Real.rpow_add hnR, Real.rpow_one]
      have hΛ : (Λ n) ^ 2 ≤ 4 / σ ^ 2 * (n : ℝ) ^ σ := by
        have h1 : Λ n ≤ (n : ℝ) ^ (σ / 2) / (σ / 2) :=
          le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_rpow_div hnR.le (by linarith))
        have h2 : ((n : ℝ) ^ (σ / 2)) ^ 2 = (n : ℝ) ^ σ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
          congr 1
          push_cast
          ring
        have h0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
        calc (Λ n) ^ 2 ≤ ((n : ℝ) ^ (σ / 2) / (σ / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
          _ = 4 / σ ^ 2 * (n : ℝ) ^ σ := by
            rw [div_pow, h2]; field_simp; ring
      have hd : dcoef N n ≤ (Λ n) ^ 2 / n := by
        unfold dcoef
        split_ifs
        · exact le_rfl
        · positivity
      rw [hx, hn1]
      have hq : 0 ≤ (N : ℝ) ^ σ / (n : ℝ) ^ σ := (div_pos hNσ hp0).le
      calc dcoef N n * ((N : ℝ) ^ σ / (n : ℝ) ^ σ) * ((N : ℝ) ^ σ / (n : ℝ) ^ σ)
          ≤ (Λ n) ^ 2 / n * ((N : ℝ) ^ σ / (n : ℝ) ^ σ) * ((N : ℝ) ^ σ / (n : ℝ) ^ σ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hq) hq
        _ ≤ (4 / σ ^ 2 * (n : ℝ) ^ σ) / n * ((N : ℝ) ^ σ / (n : ℝ) ^ σ) *
              ((N : ℝ) ^ σ / (n : ℝ) ^ σ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hΛ hnR.le) hq) hq
        _ = 4 / σ ^ 2 * ((N : ℝ) ^ σ) ^ 2 * (n * (n : ℝ) ^ σ)⁻¹ := by
            field_simp

/-- `c_n Φ(n/N)² = N⁻¹ Λ(n)² φ(n/N)²` on the integers coprime to `N`. -/
lemma dcoef_mul_PhiW_sq (φ : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    dcoef N n * (PhiW φ ((n : ℝ) / N)) ^ 2 =
      1 / (N : ℝ) * (if n.Coprime N then coeff φ N n ^ 2 else 0) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  unfold dcoef coeff PhiW
  by_cases hc : n.Coprime N
  · rw [if_pos hc, if_pos hc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      rw [mul_pow, Real.sq_sqrt (div_pos hnR hNR).le]
      field_simp
  · rw [if_neg hc, if_neg hc]; simp

/-! ## The evaluation -/

/-- Inner integral: for fixed `t`, exchange the Dirichlet series with the `u`-integral and apply
Mellin inversion.  Only `n ≤ N` survive, because `φ` vanishes on `(1, ∞)`. -/
lemma inner_integral (φ : ℝ → ℝ) {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (hcont : Continuous φ) (hφ1 : ∀ u, 1 < u → φ u = 0)
    (hMC : MellinConvergent (fun u : ℝ => ((PhiW φ u : ℝ) : ℂ)) (σ : ℂ))
    (hVI : Complex.VerticalIntegrable (PhiM φ) σ) (t : ℝ) :
    ∫ u : ℝ, ∑' n : ℕ, (dcoef N n : ℂ) * Gker φ N σ n t * Gker φ N σ n u =
      ∑ n ∈ range (N + 1), (dcoef N n : ℂ) * Gker φ N σ n t *
        ((2 * π : ℂ) * ((PhiW φ ((n : ℝ) / N) : ℝ) : ℂ)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hVI' : Integrable (fun t : ℝ => PhiM φ ((σ : ℂ) + t * I)) := hVI
  -- integrability of each term
  have hFint : ∀ n : ℕ,
      Integrable (fun u : ℝ => (dcoef N n : ℂ) * Gker φ N σ n t * Gker φ N σ n u) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dcoef_zero]
    · exact (integrable_Gker φ hN hn hVI).const_mul _
  -- summability of the integrated norms
  have hnorm : ∀ n : ℕ, ∫ u : ℝ, ‖(dcoef N n : ℂ) * Gker φ N σ n t * Gker φ N σ n u‖ =
      (‖PhiM φ ((σ : ℂ) + t * I)‖ * ∫ u : ℝ, ‖PhiM φ ((σ : ℂ) + u * I)‖) *
        (dcoef N n * ((n : ℝ) / N) ^ (-σ) * ((n : ℝ) / N) ^ (-σ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dcoef_zero]
    · have e : ∀ u : ℝ, ‖(dcoef N n : ℂ) * Gker φ N σ n t * Gker φ N σ n u‖ =
          (dcoef N n * (((n : ℝ) / N) ^ (-σ) * ‖PhiM φ ((σ : ℂ) + t * I)‖) *
            ((n : ℝ) / N) ^ (-σ)) * ‖PhiM φ ((σ : ℂ) + u * I)‖ := by
        intro u
        rw [norm_mul, norm_mul, norm_Gker φ hN hn, norm_Gker φ hN hn, Complex.norm_real,
          Real.norm_of_nonneg (dcoef_nonneg N n)]
        ring
      simp_rw [e]
      rw [MeasureTheory.integral_const_mul]
      ring
  have hFsum : Summable fun n : ℕ =>
      ∫ u : ℝ, ‖(dcoef N n : ℂ) * Gker φ N σ n t * Gker φ N σ n u‖ := by
    simp_rw [hnorm]
    exact (summable_dcoef hN hσ).mul_left _
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum]
  -- evaluate each integral
  have hterm : ∀ n : ℕ, ∫ u : ℝ, (dcoef N n : ℂ) * Gker φ N σ n t * Gker φ N σ n u =
      (dcoef N n : ℂ) * Gker φ N σ n t * ((2 * π : ℂ) * ((PhiW φ ((n : ℝ) / N) : ℝ) : ℂ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dcoef_zero]
    · rw [MeasureTheory.integral_const_mul, integral_Gker φ hN hn hcont hMC hVI]
  simp_rw [hterm]
  refine tsum_eq_sum fun n hn => ?_
  have hnN : N < n := by
    by_contra hle
    exact hn (mem_range.mpr (by omega))
  have hgt : 1 < (n : ℝ) / N := by
    rw [one_lt_div hNR]; exact_mod_cast hnN
  have hΦ : PhiW φ ((n : ℝ) / N) = 0 := by
    unfold PhiW; rw [hφ1 _ hgt, mul_zero]
  rw [hΦ]; simp

/-- **Lemma 7.2, eq. (7.5): the diagonal Mellin evaluation.** -/
theorem mellinPair_DNker (φ : ℝ → ℝ) {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (hcont : Continuous φ) (hφ1 : ∀ u, 1 < u → φ u = 0)
    (hMC : MellinConvergent (fun u : ℝ => ((PhiW φ u : ℝ) : ℂ)) (σ : ℂ))
    (hVI : Complex.VerticalIntegrable (PhiM φ) σ) :
    mellinPair φ N σ (fun s z => DNker N (s + z)) = ((Dmom φ N : ℝ) : ℂ) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  -- the integrand as a series
  have h1 : ∀ t u : ℝ,
      ((N : ℝ) : ℂ) ^ (((σ : ℂ) + t * I) + ((σ : ℂ) + u * I)) *
        PhiM φ ((σ : ℂ) + t * I) * PhiM φ ((σ : ℂ) + u * I) *
        DNker N (((σ : ℂ) + t * I) + ((σ : ℂ) + u * I)) =
      ∑' n : ℕ, (dcoef N n : ℂ) * Gker φ N σ n t * Gker φ N σ n u := by
    intro t u
    unfold DNker
    rw [← tsum_mul_left]
    exact tsum_congr fun n => diag_term φ hN n _ _
  unfold mellinPair
  simp_rw [h1, inner_integral φ hN hσ hcont hφ1 hMC hVI]
  -- outer integral: a finite sum
  have hint : ∀ n ∈ range (N + 1), Integrable (fun t : ℝ => (dcoef N n : ℂ) * Gker φ N σ n t *
      ((2 * π : ℂ) * ((PhiW φ ((n : ℝ) / N) : ℝ) : ℂ))) := by
    intro n _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dcoef_zero]
    · exact ((integrable_Gker φ hN hn hVI).const_mul _).mul_const _
  rw [integral_finsetSum _ hint]
  have hout : ∀ n ∈ range (N + 1), ∫ t : ℝ, (dcoef N n : ℂ) * Gker φ N σ n t *
      ((2 * π : ℂ) * ((PhiW φ ((n : ℝ) / N) : ℝ) : ℂ)) =
      (2 * (π : ℂ)) ^ 2 * ((dcoef N n * (PhiW φ ((n : ℝ) / N)) ^ 2 : ℝ) : ℂ) := by
    intro n _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dcoef_zero]
    · rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
        integral_Gker φ hN hn hcont hMC hVI]
      push_cast
      ring
  rw [Finset.sum_congr rfl hout, ← Finset.mul_sum, ← mul_assoc,
    one_div_mul_cancel (by simp [Real.pi_ne_zero] : (2 * (π : ℂ)) ^ 2 ≠ 0), one_mul]
  unfold Dmom
  rw [← Complex.ofReal_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ => dcoef_mul_PhiW_sq φ hN n

end GoldbachConditional

#print axioms GoldbachConditional.mellinPair_DNker

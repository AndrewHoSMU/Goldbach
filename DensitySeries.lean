import SingularSeries

/-!
# The density series (Lemma 4.3): `∑_{k ≥ 1} 𝔖(kN) k^{-w} = 𝔖(N) ζ(w) P_N(w)`

Main results (for `1 < w.re`):
* `multipliable_PNprod` : the Euler product `P_N(w)` converges;
* `LSeriesSummable_singularSeries_mul` : absolute convergence of `∑ 𝔖(kN) k^{-w}`;
* `LSeries_singularSeries_mul` : `L(k ↦ 𝔖(kN), w) = 𝔖(N) ζ(w) P_N(w)`;
* `tsum_singularSeries_mul` : the same identity as a plain `tsum`.
-/

namespace GoldbachConditional

noncomputable section

open Finset ArithmeticFunction
open scoped LSeries.notation ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The Euler product `P_N(w) = ∏_{p > 2, p ∤ N} (1 + p^{-w}/(p-2))`. -/
def PNprod (N : ℕ) (w : ℂ) : ℂ :=
  ∏' p : Nat.Primes, if 2 < (p : ℕ) ∧ ¬ (p : ℕ) ∣ N then
    1 + ((p : ℕ) : ℂ) ^ (-w) / (((p : ℕ) : ℂ) - 2) else 1

/-! ### Step 1: the ratio `𝔖(kN) / 𝔖(N)` -/

/-- `𝔖(kN) = 𝔖(N) ∏_{p ∣ k, p > 2, p ∤ N} (p-1)/(p-2)`. -/
lemma singularSeries_mul_eq (N : ℕ) (hN : N ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    singularSeries (k * N) = singularSeries N *
      ∏ p ∈ k.primeFactors, (if 2 < p ∧ ¬ p ∣ N then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
  unfold singularSeries
  rw [mul_assoc (2 * C2)]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hdisj : Disjoint (N.primeFactors.filter (fun p => 2 < p))
      (k.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ N)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact (Finset.mem_filter.mp hp').2.2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  rw [← Finset.prod_union hdisj]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_union, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hdvd, -⟩, h2⟩
    by_cases hpN : p ∣ N
    · exact Or.inl ⟨⟨hp, hpN, hN⟩, h2⟩
    · exact Or.inr ⟨⟨hp, (hp.dvd_mul.mp hdvd).resolve_right hpN, hk⟩, h2, hpN⟩
  · rintro (⟨⟨hp, hdvd, -⟩, h2⟩ | ⟨⟨hp, hdvd, -⟩, h2, -⟩)
    · exact ⟨⟨hp, dvd_mul_of_dvd_right hdvd k, mul_ne_zero hk hN⟩, h2⟩
    · exact ⟨⟨hp, dvd_mul_of_dvd_left hdvd N, mul_ne_zero hk hN⟩, h2⟩

/-! ### Step 2: arithmetic functions -/

/-- `ρ(k) = ∏_{p ∣ k, p > 2, p ∤ N} (p-1)/(p-2)`. -/
def rhoAF (N : ℕ) : ArithmeticFunction ℂ :=
  prodPrimeFactors (fun p => if 2 < p ∧ ¬ p ∣ N then ((p : ℂ) - 1) / ((p : ℂ) - 2) else 1)

/-- `h(d) = ∏_{p ∣ d} (1/(p-2) if p > 2, p ∤ N, else 0)`. -/
def hAF (N : ℕ) : ArithmeticFunction ℂ :=
  prodPrimeFactors (fun p => if 2 < p ∧ ¬ p ∣ N then 1 / ((p : ℂ) - 2) else 0)

/-- `g(d) = μ(d)² h(d)`. -/
def gAF (N : ℕ) : ArithmeticFunction ℂ :=
  ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ).pmul
    (((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ).pmul (hAF N))

lemma isMultiplicative_rhoAF (N : ℕ) : (rhoAF N).IsMultiplicative :=
  IsMultiplicative.prodPrimeFactors _

lemma isMultiplicative_gAF (N : ℕ) : (gAF N).IsMultiplicative :=
  isMultiplicative_moebius.intCast.pmul
    (isMultiplicative_moebius.intCast.pmul (IsMultiplicative.prodPrimeFactors _))

lemma gAF_prime_pow (N : ℕ) {p i : ℕ} (hp : p.Prime) (hi : i ≠ 0) :
    gAF N (p ^ i)
      = if i = 1 then (if 2 < p ∧ ¬ p ∣ N then 1 / ((p : ℂ) - 2) else 0) else 0 := by
  simp only [gAF, hAF, pmul_apply, intCoe_apply, moebius_apply_prime_pow hp hi,
    prodPrimeFactors_apply (pow_ne_zero i hp.ne_zero), Nat.primeFactors_prime_pow hi hp,
    Finset.prod_singleton]
  split_ifs <;> simp

lemma gAF_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    gAF N p = if 2 < p ∧ ¬ p ∣ N then 1 / ((p : ℂ) - 2) else 0 := by
  have h := gAF_prime_pow N hp one_ne_zero
  rwa [pow_one, if_pos rfl] at h

lemma rhoAF_eq (N : ℕ) : rhoAF N = (ζ : ArithmeticFunction ℂ) * gAF N := by
  have hmul : ((ζ : ArithmeticFunction ℂ) * gAF N).IsMultiplicative :=
    isMultiplicative_zeta.natCast.mul (isMultiplicative_gAF N)
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_rhoAF N) _ hmul]
  intro p i hp
  rcases eq_or_ne i 0 with rfl | hi
  · rw [pow_zero, (isMultiplicative_rhoAF N).map_one, hmul.map_one]
  · rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', pow_zero,
      (isMultiplicative_gAF N).map_one,
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hi))]
    · rw [zero_add, pow_one, gAF_prime N hp, rhoAF,
        prodPrimeFactors_apply (pow_ne_zero i hp.ne_zero), Nat.primeFactors_prime_pow hi hp,
        Finset.prod_singleton]
      split_ifs with h
      · have h2 : (p : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.1.ne')
        field_simp
        ring
      · simp
    · intro b _ hb
      rw [gAF_prime_pow N hp (Nat.succ_ne_zero b), if_neg (by omega)]

lemma norm_gAF_le_one (N d : ℕ) : ‖gAF N d‖ ≤ 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have hμ : ‖((μ d : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one (n := d)
  have hh : ‖hAF N d‖ ≤ 1 := by
    rw [hAF, prodPrimeFactors_apply hd, norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) ?_
    intro p _
    split_ifs with h
    · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h.1
      have e : ((p : ℂ) - 2) = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), div_le_one (by linarith)]
      linarith
    · simp
  simp only [gAF, pmul_apply, intCoe_apply, norm_mul]
  calc ‖((μ d : ℤ) : ℂ)‖ * (‖((μ d : ℤ) : ℂ)‖ * ‖hAF N d‖) ≤ 1 * (1 * 1) := by gcongr
    _ = 1 := by norm_num

/-! ### Step 3: L-series and the Euler product of `g` -/

lemma LSeriesSummable_gAF (N : ℕ) {w : ℂ} (hw : 1 < w.re) : LSeriesSummable ↗(gAF N) w :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => norm_gAF_le_one N n) hw

/-- Euler product: `∏_p (local factor) = L(g, w)`. -/
lemma hasProd_gAF (N : ℕ) {w : ℂ} (hw : 1 < w.re) :
    HasProd (fun p : Nat.Primes => if 2 < (p : ℕ) ∧ ¬ (p : ℕ) ∣ N then
      1 + ((p : ℕ) : ℂ) ^ (-w) / (((p : ℕ) : ℂ) - 2) else 1) (LSeries ↗(gAF N) w) := by
  have hf₁ : LSeries.term ↗(gAF N) w 1 = 1 := by
    simp [LSeries.term_of_ne_zero, (isMultiplicative_gAF N).map_one]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      LSeries.term ↗(gAF N) w (m * n)
        = LSeries.term ↗(gAF N) w m * LSeries.term ↗(gAF N) w n := by
    intro m n hmn
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn]
    rw [(isMultiplicative_gAF N).map_mul_of_coprime hmn, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, mul_div_mul_comm]
  have hsum : Summable (fun n => ‖LSeries.term ↗(gAF N) w n‖) := (LSeriesSummable_gAF N hw).norm
  have key := EulerProduct.eulerProduct_hasProd hf₁ hmul hsum (LSeries.term_zero _ _)
  have hfac : (fun p : Nat.Primes => ∑' e, LSeries.term ↗(gAF N) w ((p : ℕ) ^ e))
      = fun p : Nat.Primes => if 2 < (p : ℕ) ∧ ¬ (p : ℕ) ∣ N then
          1 + ((p : ℕ) : ℂ) ^ (-w) / (((p : ℕ) : ℂ) - 2) else 1 := by
    funext p
    have hp : (p : ℕ).Prime := p.prop
    rw [tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, hf₁]
      simp only [LSeries.term_of_ne_zero hp.ne_zero]
      rw [gAF_prime N hp]
      split_ifs with h
      · rw [Complex.cpow_neg]
        ring
      · simp
    · intro e he
      have he2 : 2 ≤ e := by simpa using he
      simp only [LSeries.term_of_ne_zero (pow_ne_zero e hp.ne_zero)]
      rw [gAF_prime_pow N hp (by omega), if_neg (by omega), zero_div]
  rw [← hfac]
  exact key

/-- The Euler product `P_N(w)` converges for `1 < w.re`. -/
theorem multipliable_PNprod (N : ℕ) {w : ℂ} (hw : 1 < w.re) :
    Multipliable (fun p : Nat.Primes => if 2 < (p : ℕ) ∧ ¬ (p : ℕ) ∣ N then
      1 + ((p : ℕ) : ℂ) ^ (-w) / (((p : ℕ) : ℂ) - 2) else 1) :=
  (hasProd_gAF N hw).multipliable

/-- `P_N(w)` is the L-series of `g`. -/
lemma PNprod_eq_LSeries (N : ℕ) {w : ℂ} (hw : 1 < w.re) :
    PNprod N w = LSeries ↗(gAF N) w :=
  (hasProd_gAF N hw).tprod_eq

/-! ### Step 4: the density series -/

lemma singularSeries_mul_cast (N : ℕ) (hN : N ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    ((singularSeries (k * N) : ℝ) : ℂ) = (singularSeries N : ℂ) * rhoAF N k := by
  rw [singularSeries_mul_eq N hN hk, rhoAF, prodPrimeFactors_apply hk, Complex.ofReal_mul,
    Complex.ofReal_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  split_ifs <;> simp

lemma LSeriesSummable_rhoAF (N : ℕ) {w : ℂ} (hw : 1 < w.re) : LSeriesSummable ↗(rhoAF N) w := by
  rw [rhoAF_eq]
  exact LSeriesSummable_mul (LSeriesSummable_zeta_iff.mpr hw) (LSeriesSummable_gAF N hw)

lemma LSeries_rhoAF (N : ℕ) {w : ℂ} (hw : 1 < w.re) :
    LSeries ↗(rhoAF N) w = riemannZeta w * PNprod N w := by
  have hz : LSeries ↗(ζ : ArithmeticFunction ℂ) w = riemannZeta w :=
    (LSeries_congr (fun {n} _ => natCoe_apply) w).trans (LSeries_zeta_eq_riemannZeta hw)
  have hζ : LSeriesSummable ↗(ζ : ArithmeticFunction ℂ) w := LSeriesSummable_zeta_iff.mpr hw
  have h : LSeries ↗((ζ : ArithmeticFunction ℂ) * gAF N) w
      = LSeries ↗(ζ : ArithmeticFunction ℂ) w * LSeries ↗(gAF N) w :=
    LSeries_mul' hζ (LSeriesSummable_gAF N hw)
  rw [rhoAF_eq, h, PNprod_eq_LSeries N hw, hz]

/-- Absolute convergence of the density series `∑_{k ≥ 1} 𝔖(kN) k^{-w}` for `1 < w.re`. -/
theorem LSeriesSummable_singularSeries_mul (N : ℕ) (hN : N ≠ 0) {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (fun k : ℕ => ((singularSeries (k * N) : ℝ) : ℂ)) w := by
  refine (LSeriesSummable_congr w ?_).mpr
    ((LSeriesSummable_rhoAF N hw).smul (singularSeries N : ℂ))
  intro k hk
  simp [singularSeries_mul_cast N hN hk]

/-- **Lemma 4.3.** `∑_{k ≥ 1} 𝔖(kN) k^{-w} = 𝔖(N) ζ(w) P_N(w)` for `1 < w.re`. -/
theorem LSeries_singularSeries_mul (N : ℕ) (hN : N ≠ 0) {w : ℂ} (hw : 1 < w.re) :
    LSeries (fun k : ℕ => ((singularSeries (k * N) : ℝ) : ℂ)) w
      = (singularSeries N : ℂ) * riemannZeta w * PNprod N w := by
  have h : LSeries (fun k : ℕ => ((singularSeries (k * N) : ℝ) : ℂ)) w
      = LSeries ((singularSeries N : ℂ) • ↗(rhoAF N)) w := by
    apply LSeries_congr
    intro k hk
    simp [singularSeries_mul_cast N hN hk]
  rw [h, LSeries_smul, LSeries_rhoAF N hw, mul_assoc]

lemma div_cpow_eq_term (f : ℕ → ℂ) {w : ℂ} (hw : 1 < w.re) :
    (fun k : ℕ => f k / (k : ℂ) ^ w) = LSeries.term f w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
    linarith
  funext k
  rw [LSeries.term_of_ne_zero' hw0]

/-- Summability of the plain series `∑_k 𝔖(kN) / k^w`. -/
theorem summable_singularSeries_mul (N : ℕ) (hN : N ≠ 0) {w : ℂ} (hw : 1 < w.re) :
    Summable (fun k : ℕ => ((singularSeries (k * N) : ℝ) : ℂ) / (k : ℂ) ^ w) := by
  rw [div_cpow_eq_term _ hw]
  exact LSeriesSummable_singularSeries_mul N hN hw

/-- **Lemma 4.3**, plain `tsum` form (the `k = 0` term vanishes since `(0 : ℂ) ^ w = 0`). -/
theorem tsum_singularSeries_mul (N : ℕ) (hN : N ≠ 0) {w : ℂ} (hw : 1 < w.re) :
    ∑' k : ℕ, ((singularSeries (k * N) : ℝ) : ℂ) / (k : ℂ) ^ w
      = (singularSeries N : ℂ) * riemannZeta w * PNprod N w := by
  rw [← LSeries_singularSeries_mul N hN hw, div_cpow_eq_term _ hw]
  rfl

end

end GoldbachConditional

#print axioms GoldbachConditional.multipliable_PNprod
#print axioms GoldbachConditional.LSeriesSummable_singularSeries_mul
#print axioms GoldbachConditional.LSeries_singularSeries_mul
#print axioms GoldbachConditional.summable_singularSeries_mul
#print axioms GoldbachConditional.tsum_singularSeries_mul

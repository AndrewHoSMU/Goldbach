import Mathlib

/-!
# The Goldbach singular series (Lemma 4.3)

`C2` is the twin-prime constant `∏_{p > 2} (1 - 1/(p-1)^2)` and
`singularSeries N = 2 * C2 * ∏_{p ∣ N, p > 2} (p-1)/(p-2)`.

Main results:
* `half_le_C2partial`, `C2partial_antitone`, `tendsto_C2partial`
* `half_le_C2`, `half_lt_C2`, `C2_le_one`
* `one_le_singularSeries`, `one_lt_singularSeries`
* `singularSeries_le_div_totient`
-/

namespace GoldbachConditional

noncomputable section

open Finset Filter

/-- Partial products of the twin-prime constant: the product over primes `2 < p ≤ x`. -/
def C2partial (x : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (x + 1)).filter (fun p => p.Prime ∧ 2 < p), (1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- The twin-prime constant, defined as the infimum of the (antitone, bounded below) partial
products. `tendsto_C2partial` certifies that it is the limit of the partial products. -/
def C2 : ℝ := ⨅ x, C2partial x

/-- The Goldbach singular series. -/
def singularSeries (N : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- Each factor of the twin-prime product lies in `[0, 1]`. -/
lemma C2factor_mem (p : ℕ) (hp : 2 < p) :
    0 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 ∧ 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
  have h : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  constructor
  · rw [sub_nonneg, div_le_one (by positivity)]
    exact h1
  · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith

/-- Recursion for the partial products. -/
lemma C2partial_succ (x : ℕ) :
    C2partial (x + 1) = if (x + 1).Prime ∧ 2 < x + 1 then
      C2partial x * (1 - 1 / (((x + 1 : ℕ) : ℝ) - 1) ^ 2) else C2partial x := by
  unfold C2partial
  rw [Finset.range_add_one (n := x + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rfl

lemma C2partial_of_le_two (x : ℕ) (hx : x ≤ 2) : C2partial x = 1 := by
  unfold C2partial
  apply Finset.prod_eq_one
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  omega

/-- Telescoping lower bound: if `c * x₀ / (2 (x₀ - 1)) ≤ C2partial x₀` then the same holds for
all `x ≥ x₀`. -/
lemma C2partial_lower (c : ℝ) (hc : 0 ≤ c) (x0 : ℕ) (hx0 : 2 ≤ x0)
    (hbase : c * ((x0 : ℝ) / (2 * ((x0 : ℝ) - 1))) ≤ C2partial x0) :
    ∀ x, x0 ≤ x → c * ((x : ℝ) / (2 * ((x : ℝ) - 1))) ≤ C2partial x := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => exact hbase
  | succ x hx ih =>
    have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx0.trans hx
    have hcast : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := by push_cast; ring
    rw [C2partial_succ, hcast]
    have hsimp : (x : ℝ) + 1 - 1 = x := by ring
    rw [hsimp]
    have key : ((x : ℝ) + 1) / (2 * (x : ℝ)) ≤ (x : ℝ) / (2 * ((x : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    split_ifs with h
    · have e : (x : ℝ) / (2 * ((x : ℝ) - 1)) * (1 - 1 / (x : ℝ) ^ 2)
          = ((x : ℝ) + 1) / (2 * (x : ℝ)) := by
        have h1 : (x : ℝ) ≠ 0 := by linarith
        have h2 : (x : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      have hf : 0 ≤ 1 - 1 / (x : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith
        rw [sub_nonneg, div_le_one (by positivity)]
        exact h1
      calc c * (((x : ℝ) + 1) / (2 * (x : ℝ)))
          = c * ((x : ℝ) / (2 * ((x : ℝ) - 1))) * (1 - 1 / (x : ℝ) ^ 2) := by
            rw [← e]; ring
        _ ≤ C2partial x * (1 - 1 / (x : ℝ) ^ 2) := mul_le_mul_of_nonneg_right ih hf
    · exact (mul_le_mul_of_nonneg_left key hc).trans ih

lemma half_le_ratio (x : ℕ) (hx : 2 ≤ x) : (1 / 2 : ℝ) ≤ (x : ℝ) / (2 * ((x : ℝ) - 1)) := by
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- **Target 1.** Every partial product of the twin-prime constant is at least `1/2`. -/
theorem half_le_C2partial (x : ℕ) : 1 / 2 ≤ C2partial x := by
  rcases le_or_gt x 2 with hx | hx
  · rw [C2partial_of_le_two x hx]; norm_num
  · have h := C2partial_lower 1 zero_le_one 2 le_rfl
      (by rw [C2partial_of_le_two 2 le_rfl]; norm_num) x hx.le
    have h2 := half_le_ratio x hx.le
    linarith

lemma C2partial_pos (x : ℕ) : 0 < C2partial x := by
  linarith [half_le_C2partial x]

/-- **Target 2a.** The partial products are antitone. -/
theorem C2partial_antitone : Antitone C2partial := by
  apply antitone_nat_of_succ_le
  intro x
  rw [C2partial_succ]
  split_ifs with h
  · exact mul_le_of_le_one_right (C2partial_pos x).le (C2factor_mem (x + 1) h.2).2
  · exact le_rfl

lemma C2partial_bddBelow : BddBelow (Set.range C2partial) :=
  ⟨1 / 2, by rintro _ ⟨x, rfl⟩; exact half_le_C2partial x⟩

/-- **Target 2b.** The partial products converge to `C2`; this certifies that `C2` is the
infinite product `∏_{p > 2} (1 - 1/(p-1)^2)`. -/
theorem tendsto_C2partial : Tendsto C2partial atTop (nhds C2) :=
  tendsto_atTop_ciInf C2partial_antitone C2partial_bddBelow

theorem C2_le_C2partial (x : ℕ) : C2 ≤ C2partial x :=
  ciInf_le C2partial_bddBelow x

/-- **Target 2c.** -/
theorem half_le_C2 : 1 / 2 ≤ C2 :=
  le_ciInf half_le_C2partial

/-- **Target 2d.** -/
theorem C2_le_one : C2 ≤ 1 :=
  (C2_le_C2partial 0).trans_eq (C2partial_of_le_two 0 (by norm_num))

lemma C2partial_three : C2partial 3 = 3 / 4 := by
  show C2partial (2 + 1) = 3 / 4
  rw [C2partial_succ, C2partial_of_le_two 2 le_rfl]
  norm_num

lemma C2partial_four : C2partial 4 = 3 / 4 := by
  show C2partial (3 + 1) = 3 / 4
  rw [C2partial_succ, C2partial_three]
  norm_num

/-- Sharper lower bound: skipping `m = 3` (as `4` is not prime) gains a factor `9/8`. -/
theorem nine_sixteenths_le_C2partial (x : ℕ) : 9 / 16 ≤ C2partial x := by
  rcases le_or_gt x 4 with hx | hx
  · have := C2partial_antitone hx
    rw [C2partial_four] at this
    linarith
  · have h := C2partial_lower (9 / 8) (by norm_num) 4 (by norm_num)
      (by rw [C2partial_four]; norm_num) x hx.le
    have h2 := half_le_ratio x (by omega)
    linarith

theorem nine_sixteenths_le_C2 : 9 / 16 ≤ C2 :=
  le_ciInf nine_sixteenths_le_C2partial

/-- **Target 4a.** -/
theorem half_lt_C2 : 1 / 2 < C2 :=
  lt_of_lt_of_le (by norm_num) nine_sixteenths_le_C2

lemma one_le_singularProd (N : ℕ) :
    1 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  apply Finset.prod_induction _ (fun r : ℝ => 1 ≤ r)
  · intro a b ha hb
    exact one_le_mul_of_one_le_of_one_le ha hb
  · exact le_rfl
  · intro p hp
    have h2 : 2 < p := (Finset.mem_filter.mp hp).2
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast h2
    rw [le_div_iff₀ (by linarith)]
    linarith

/-- **Target 3.** The singular series is at least `1` for every natural number `N`. -/
theorem one_le_singularSeries (N : ℕ) : 1 ≤ singularSeries N := by
  unfold singularSeries
  exact one_le_mul_of_one_le_of_one_le (by linarith [half_le_C2]) (one_le_singularProd N)

/-- **Target 4b.** The singular series is strictly greater than `1`. -/
theorem one_lt_singularSeries (N : ℕ) : 1 < singularSeries N := by
  unfold singularSeries
  have h1 : 1 < 2 * C2 := by linarith [half_lt_C2]
  have h2 := one_le_singularProd N
  nlinarith

/-- **Target 5.** For even `N ≥ 2`, `𝔖(N) ≤ N / φ(N)`. -/
theorem singularSeries_le_div_totient (N : ℕ) (hN : 2 ≤ N) (heven : Even N) :
    singularSeries N ≤ (N : ℝ) / (N.totient : ℝ) := by
  have hN0 : N ≠ 0 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  set S := N.primeFactors.filter (fun p => 2 < p) with hS
  set A := ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) with hA
  set B := ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) with hB
  set G := ∏ p ∈ S, (1 - (p : ℝ)⁻¹) with hG
  have hmem : ∀ p ∈ S, (3 : ℝ) ≤ p := by
    intro p hp
    have h2 : 2 < p := (Finset.mem_filter.mp hp).2
    exact_mod_cast h2
  -- Step A: `C2 ≤ A`
  have hsub : S ⊆ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p) := by
    intro p hp
    rw [hS, Finset.mem_filter] at hp
    have hpf := Nat.mem_primeFactors.mp hp.1
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hpf.2.1), hpf.1, hp.2⟩
  have hA0 : 0 ≤ A := Finset.prod_nonneg fun p hp =>
    (C2factor_mem p (Finset.mem_filter.mp hp).2).1
  have hCA : C2 ≤ A := by
    refine (C2_le_C2partial N).trans ?_
    unfold C2partial
    rw [← Finset.prod_sdiff hsub]
    apply mul_le_of_le_one_left hA0
    apply Finset.prod_le_one
    · intro p hp
      exact (C2factor_mem p (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2).1
    · intro p hp
      exact (C2factor_mem p (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2).2
  -- Step B: `A * B * G = 1`
  have hABG : A * B * G = 1 := by
    rw [hA, hB, hG, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have h3 := hmem p hp
    have h0 : (p : ℝ) ≠ 0 := by linarith
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  have hGpos : 0 < G := by
    apply Finset.prod_pos
    intro p hp
    have h3 := hmem p hp
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hB0 : 0 ≤ B := by
    have := one_le_singularProd N
    linarith
  -- Step C: `φ(N) = N * (G / 2)`
  have hφ : (N.totient : ℝ) = N * ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors N
    have h' : ((N.totient : ℚ) : ℝ)
        = ((N * ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by rw [h]
    push_cast at h'
    exact h'
  have hfilter : N.primeFactors.filter (fun p => ¬ 2 < p) = {2} := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp, -, -⟩, hle⟩
      have := hp.two_le
      omega
    · rintro rfl
      exact ⟨⟨Nat.prime_two, heven.two_dvd, hN0⟩, by omega⟩
  have hsplit : ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) = G * (1 / 2) := by
    have h := Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p => 2 < p)
      (fun p => (1 - (p : ℝ)⁻¹))
    have hG' : ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (1 - (p : ℝ)⁻¹) = G := rfl
    rw [hfilter, Finset.prod_singleton, hG'] at h
    rw [← h]
    norm_num
  rw [hφ, hsplit]
  have hrhs : (N : ℝ) / (N * (G * (1 / 2))) = 2 / G := by
    field_simp
  rw [hrhs, le_div_iff₀ hGpos]
  unfold singularSeries
  have h1 : C2 * B * G ≤ A * B * G :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA hB0) hGpos.le
  calc 2 * C2 * B * G = 2 * (C2 * B * G) := by ring
    _ ≤ 2 * (A * B * G) := by linarith
    _ = 2 := by rw [hABG]; ring

end

end GoldbachConditional

#print axioms GoldbachConditional.half_le_C2partial
#print axioms GoldbachConditional.C2partial_antitone
#print axioms GoldbachConditional.tendsto_C2partial
#print axioms GoldbachConditional.half_le_C2
#print axioms GoldbachConditional.C2_le_one
#print axioms GoldbachConditional.one_le_singularSeries
#print axioms GoldbachConditional.half_lt_C2
#print axioms GoldbachConditional.one_lt_singularSeries
#print axioms GoldbachConditional.singularSeries_le_div_totient

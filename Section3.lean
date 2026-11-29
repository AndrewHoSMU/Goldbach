/-
  Li & Liu, "A conditional proof of the Goldbach conjecture", §3.1:

      Lemma 3.1 (finite projection).   G(N) = D(N) − P(N)

  where D(N) is the diagonal moment and P(N) is the mean square over the ODD Dirichlet characters
  modulo N of the prime character sums.  This is unconditional and fully proved here.
-/
import GoldbachConditional

open Finset Complex
open scoped ArithmeticFunction.vonMangoldt ComplexConjugate

noncomputable section

namespace GoldbachConditional

/-- `a_n = Λ(n) φ(n/N)`. -/
def coeff (φ : ℝ → ℝ) (N n : ℕ) : ℝ := Λ n * φ ((n : ℝ) / N)

/-- The un-normalised character sum `∑_{n ≤ N} Λ(n) χ(n) φ(n/N)`; the paper's `P_χ` (2.4) is this
divided by `√N`.  (When `φ` is supported in `[1/3, 2/3]` the restriction `n ≤ N` is automatic.) -/
def Pchi (φ : ℝ → ℝ) (N : ℕ) (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ n ∈ range (N + 1), (coeff φ N n : ℂ) * χ (n : ZMod N)

open Classical in
/-- The odd-character moment `P(N) = (2/φ(N)) ∑_{χ odd} |P_χ|²`, eq. (2.3). -/
def Pmom (φ : ℝ → ℝ) (N : ℕ) : ℝ :=
  2 / (N.totient : ℝ) *
    ∑ χ : DirichletCharacter ℂ N, if χ.Odd then ‖Pchi φ N χ‖ ^ 2 / N else 0

/-- The diagonal moment `D(N) = N⁻¹ ∑_{(n,N)=1} Λ(n)² φ(n/N)²`, eq. (2.3). -/
def Dmom (φ : ℝ → ℝ) (N : ℕ) : ℝ :=
  1 / (N : ℝ) * ∑ n ∈ range (N + 1), if n.Coprime N then coeff φ N n ^ 2 else 0

open Classical in
/-- Indicator of the odd characters. -/
def oddInd {N : ℕ} (χ : DirichletCharacter ℂ N) : ℂ := if χ.Odd then 1 else 0

lemma oddInd_mul {N : ℕ} (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    oddInd χ * χ a = (χ a - χ (-a)) / 2 := by
  unfold oddInd
  rcases χ.even_or_odd with h | h
  · have hno : ¬ χ.Odd := fun ho => DirichletCharacter.Odd.not_even χ ho h
    rw [if_neg hno, h.eval_neg]; ring
  · rw [if_pos h, h.eval_neg]; ring

lemma conj_apply_of_isUnit {N : ℕ} (χ : DirichletCharacter ℂ N) {b : ZMod N} (hb : IsUnit b) :
    conj (χ b) = χ b⁻¹ := by
  have h1 : ‖χ b‖ = 1 := by
    obtain ⟨u, rfl⟩ := hb
    exact χ.unit_norm_eq_one u
  have h2 : χ b⁻¹ * χ b = 1 := by rw [← map_mul, ZMod.inv_mul_of_unit b hb, map_one]
  rw [← Complex.inv_eq_conj h1]
  exact (eq_inv_of_mul_eq_one_left h2).symm

open Classical in
/-- Orthogonality of all characters, in the form `∑_χ χ(a) conj χ(b)`. -/
lemma sum_mul_conj {N : ℕ} [NeZero N] (a b : ZMod N) :
    ∑ χ : DirichletCharacter ℂ N, χ a * conj (χ b) =
      if IsUnit b ∧ b = a then (N.totient : ℂ) else 0 := by
  by_cases hb : IsUnit b
  · have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb a
    simp only [hb, true_and]
    rw [← h]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [conj_apply_of_isUnit χ hb, mul_comm]
  · simp only [hb, false_and, if_false]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [MulChar.map_nonunit χ hb]; simp

open Classical in
/-- **Odd-character orthogonality**, eq. (2.1):
`(2/φ(N)) ∑_{χ odd} χ(a) conj χ(b) = 1_{b ≡ a} − 1_{b ≡ −a}` on units. -/
lemma sum_oddInd {N : ℕ} [NeZero N] (a b : ZMod N) :
    ∑ χ : DirichletCharacter ℂ N, oddInd χ * (χ a * conj (χ b)) =
      (N.totient : ℂ) / 2 *
        ((if IsUnit b ∧ b = a then 1 else 0) - (if IsUnit b ∧ b = -a then 1 else 0)) := by
  have h : ∀ χ : DirichletCharacter ℂ N, oddInd χ * (χ a * conj (χ b)) =
      (χ a * conj (χ b) - χ (-a) * conj (χ b)) / 2 := by
    intro χ; rw [← mul_assoc, oddInd_mul]; ring
  simp_rw [h]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_mul_conj, sum_mul_conj]
  split_ifs <;> ring

/-- For `0 ≤ n, m ≤ N`: `m` is a unit mod `N` congruent to `n` iff `m = n` is coprime to `N`. -/
lemma cast_eq_iff {N n m : ℕ} (hN : 1 < N) (hn : n ≤ N) (hm : m ≤ N) :
    (IsUnit (m : ZMod N) ∧ (m : ZMod N) = (n : ZMod N)) ↔ (n.Coprime N ∧ m = n) := by
  constructor
  · rintro ⟨hu, he⟩
    have hc : m.Coprime N := (ZMod.isUnit_iff_coprime m N).mp hu
    have hmod : m ≡ n [MOD N] := (ZMod.natCast_eq_natCast_iff m n N).mp he
    have hcn : n.Coprime N := by
      unfold Nat.Coprime at hc ⊢
      rw [← hmod.gcd_eq]; exact hc
    have hm0 : m ≠ N := by
      rintro rfl; rw [Nat.coprime_self] at hc; omega
    have hn0 : n ≠ N := by
      rintro rfl; rw [Nat.coprime_self] at hcn; omega
    exact ⟨hcn, hmod.eq_of_lt_of_lt (by omega) (by omega)⟩
  · rintro ⟨hc, rfl⟩
    exact ⟨(ZMod.isUnit_iff_coprime m N).mpr hc, rfl⟩

/-- For `0 ≤ n, m ≤ N`: `m` is a unit mod `N` congruent to `−n` iff `m = N − n` is coprime
to `N`.  This is where "`n ≡ −m (mod N)` means `n + m = N`" enters. -/
lemma cast_eq_neg_iff {N n m : ℕ} (hN : 1 < N) (hn : n ≤ N) (hm : m ≤ N) :
    (IsUnit (m : ZMod N) ∧ (m : ZMod N) = -(n : ZMod N)) ↔ ((N - n).Coprime N ∧ m = N - n) := by
  constructor
  · rintro ⟨hu, he⟩
    have hc : m.Coprime N := (ZMod.isUnit_iff_coprime m N).mp hu
    have hm0 : m ≠ 0 := by
      rintro rfl; rw [Nat.coprime_zero_left] at hc; omega
    have hmN : m ≠ N := by
      rintro rfl; rw [Nat.coprime_self] at hc; omega
    have hsum : ((m + n : ℕ) : ZMod N) = 0 := by
      push_cast; rw [he]; ring
    have hdvd : N ∣ m + n := (ZMod.natCast_eq_zero_iff (m + n) N).mp hsum
    have hnN : n ≠ N := by
      intro hnN'
      rw [hnN'] at hdvd
      have : N ∣ m := (Nat.dvd_add_left (dvd_refl N)).mp hdvd
      have := Nat.le_of_dvd (by omega) this
      omega
    have heq : m + n = N := Nat.eq_of_dvd_of_lt_two_mul (by omega) hdvd (by omega)
    have hmeq : m = N - n := by omega
    exact ⟨hmeq ▸ hc, hmeq⟩
  · rintro ⟨hc, rfl⟩
    refine ⟨(ZMod.isUnit_iff_coprime _ N).mpr hc, ?_⟩
    rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub]

/-- **Lemma 3.1, in the form `P(N) = D(N) − G(N)`.** -/
theorem Pmom_eq (φ : ℝ → ℝ) {N : ℕ} (hN : 2 < N) : Pmom φ N = Dmom φ N - Gcorr φ N := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  have hφN : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  -- Step 1: |P_χ|² as a double sum
  have h1 : ∀ χ : DirichletCharacter ℂ N, ((‖Pchi φ N χ‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1),
        (coeff φ N n : ℂ) * (coeff φ N m : ℂ) * (χ (n : ZMod N) * conj (χ (m : ZMod N))) := by
    intro χ
    have hsq : ((‖Pchi φ N χ‖ ^ 2 : ℝ) : ℂ) = Pchi φ N χ * conj (Pchi φ N χ) := by
      rw [Complex.mul_conj']; push_cast; rfl
    rw [hsq]; unfold Pchi
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, Complex.conj_ofReal]; ring
  -- Step 2: the moment as a complex sum with the odd indicator
  have h2 : ((Pmom φ N : ℝ) : ℂ) = 2 / (N.totient : ℂ) *
      ∑ χ : DirichletCharacter ℂ N, oddInd χ * (((‖Pchi φ N χ‖ ^ 2 : ℝ) : ℂ) / N) := by
    unfold Pmom
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    · push_cast; rfl
    · refine Finset.sum_congr rfl fun χ _ => ?_
      unfold oddInd
      split_ifs <;> simp
  -- Step 3: exchange the sums
  have h3 : ∑ χ : DirichletCharacter ℂ N, oddInd χ * (((‖Pchi φ N χ‖ ^ 2 : ℝ) : ℂ) / N) =
      1 / (N : ℂ) * ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1),
        (coeff φ N n : ℂ) * (coeff φ N m : ℂ) *
          ∑ χ : DirichletCharacter ℂ N, oddInd χ * (χ (n : ZMod N) * conj (χ (m : ZMod N))) := by
    have e : ∀ χ : DirichletCharacter ℂ N, oddInd χ * (((‖Pchi φ N χ‖ ^ 2 : ℝ) : ℂ) / N) =
        ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), 1 / (N : ℂ) *
          ((coeff φ N n : ℂ) * (coeff φ N m : ℂ) *
            (oddInd χ * (χ (n : ZMod N) * conj (χ (m : ZMod N))))) := by
      intro χ
      rw [h1 χ, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [Finset.sum_congr rfl (fun χ _ => e χ), Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  -- Step 4: orthogonality collapses the inner sum over m
  have h5 : ∀ n ∈ range (N + 1), ∑ m ∈ range (N + 1),
      (coeff φ N n : ℂ) * (coeff φ N m : ℂ) *
        ∑ χ : DirichletCharacter ℂ N, oddInd χ * (χ (n : ZMod N) * conj (χ (m : ZMod N))) =
      (N.totient : ℂ) / 2 *
        ((if n.Coprime N then (coeff φ N n : ℂ) * (coeff φ N n : ℂ) else 0) -
         (if (N - n).Coprime N then (coeff φ N n : ℂ) * (coeff φ N (N - n) : ℂ) else 0)) := by
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have e1 : ∀ m ∈ range (N + 1), (coeff φ N n : ℂ) * (coeff φ N m : ℂ) *
        ∑ χ : DirichletCharacter ℂ N, oddInd χ * (χ (n : ZMod N) * conj (χ (m : ZMod N))) =
        (N.totient : ℂ) / 2 *
          ((if n.Coprime N ∧ m = n then (coeff φ N n : ℂ) * (coeff φ N m : ℂ) else 0) -
           (if (N - n).Coprime N ∧ m = N - n then
              (coeff φ N n : ℂ) * (coeff φ N m : ℂ) else 0)) := by
      intro m hm
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [sum_oddInd]
      simp only [cast_eq_iff (by omega : 1 < N) hnN hmN,
        cast_eq_neg_iff (by omega : 1 < N) hnN hmN]
      split_ifs <;> ring
    have s1 : ∑ m ∈ range (N + 1),
        (if n.Coprime N ∧ m = n then (coeff φ N n : ℂ) * (coeff φ N m : ℂ) else 0) =
        if n.Coprime N then (coeff φ N n : ℂ) * (coeff φ N n : ℂ) else 0 := by
      by_cases hc : n.Coprime N
      · have e : ∀ m ∈ range (N + 1),
            (if n.Coprime N ∧ m = n then (coeff φ N n : ℂ) * (coeff φ N m : ℂ) else 0) =
            if m = n then (coeff φ N n : ℂ) * (coeff φ N m : ℂ) else 0 :=
          fun m _ => if_congr (and_iff_right hc) rfl rfl
        rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' (range (N + 1)) n, if_pos hn, if_pos hc]
      · rw [if_neg hc]
        exact Finset.sum_eq_zero fun m _ => if_neg (fun h => hc h.1)
    have hmem : N - n ∈ range (N + 1) := mem_range.mpr (by omega)
    have s2 : ∑ m ∈ range (N + 1),
        (if (N - n).Coprime N ∧ m = N - n then (coeff φ N n : ℂ) * (coeff φ N m : ℂ) else 0) =
        if (N - n).Coprime N then (coeff φ N n : ℂ) * (coeff φ N (N - n) : ℂ) else 0 := by
      by_cases hc : (N - n).Coprime N
      · have e : ∀ m ∈ range (N + 1),
            (if (N - n).Coprime N ∧ m = N - n then
              (coeff φ N n : ℂ) * (coeff φ N m : ℂ) else 0) =
            if m = N - n then (coeff φ N n : ℂ) * (coeff φ N m : ℂ) else 0 :=
          fun m _ => if_congr (and_iff_right hc) rfl rfl
        rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' (range (N + 1)) (N - n), if_pos hmem,
          if_pos hc]
      · rw [if_neg hc]
        exact Finset.sum_eq_zero fun m _ => if_neg (fun h => hc h.1)
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_sub_distrib, s1, s2]
  -- Step 5: identify with D(N) − G(N)
  apply Complex.ofReal_injective
  rw [h2, h3, Finset.sum_congr rfl h5, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hD : ((Dmom φ N : ℝ) : ℂ) = 1 / (N : ℂ) * ∑ n ∈ range (N + 1),
      (if n.Coprime N then (coeff φ N n : ℂ) * (coeff φ N n : ℂ) else 0) := by
    unfold Dmom
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    · push_cast; rfl
    · refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp [sq]
  have hG : ((Gcorr φ N : ℝ) : ℂ) = 1 / (N : ℂ) * ∑ n ∈ range (N + 1),
      (if (N - n).Coprime N then (coeff φ N n : ℂ) * (coeff φ N (N - n) : ℂ) else 0) := by
    unfold Gcorr
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    · push_cast; rfl
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hnN : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
      have hiff : Nat.Coprime (n * (N - n)) N ↔ (N - n).Coprime N := by
        rw [Nat.coprime_mul_iff_left, ← Nat.coprime_self_sub_left hnN]
        exact and_self_iff
      simp only [hiff]
      split_ifs
      · unfold coeff; push_cast; ring
      · simp
  rw [Complex.ofReal_sub, hD, hG]
  field_simp

/-- **Lemma 3.1 (finite projection).**  For every `N > 2` and every weight `φ`,
`G(N) = D(N) − P(N)`.  Unconditional. -/
theorem finite_projection (φ : ℝ → ℝ) {N : ℕ} (hN : 2 < N) :
    Gcorr φ N = Dmom φ N - Pmom φ N := by
  rw [Pmom_eq φ hN]; ring

lemma Pmom_nonneg (φ : ℝ → ℝ) (N : ℕ) : 0 ≤ Pmom φ N := by
  classical
  unfold Pmom
  apply mul_nonneg (by positivity)
  refine Finset.sum_nonneg fun χ _ => ?_
  split_ifs <;> positivity

lemma Gcorr_nonneg (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (N : ℕ) : 0 ≤ Gcorr φ N := by
  unfold Gcorr
  apply mul_nonneg (by positivity)
  refine Finset.sum_nonneg fun n _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg) (hφ0 _)) (hφ0 _)
  · exact le_rfl

/-- Second half of Lemma 3.1, eq. (3.1): `0 ≤ P(N) ≤ D(N)` for nonnegative weights. -/
theorem Pmom_le_Dmom (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) {N : ℕ} (hN : 2 < N) :
    0 ≤ Pmom φ N ∧ Pmom φ N ≤ Dmom φ N := by
  refine ⟨Pmom_nonneg φ N, ?_⟩
  have := Gcorr_nonneg φ hφ0 N
  rw [Pmom_eq φ hN]; linarith

end GoldbachConditional

#print axioms GoldbachConditional.finite_projection
#print axioms GoldbachConditional.Pmom_le_Dmom

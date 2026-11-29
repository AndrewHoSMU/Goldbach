/-
  A GRH-free, real-variable form of the Li–Liu reduction.

  The paper builds, under GRH(N), an operator `T_N` on a Hardy space and proves
  `c_φ 𝔖(N) − G(N) = ⟨T_N v_N, v_N⟩`.  By Mellin inversion the quadratic form of `T_N` at the
  Hardy vector attached to a test function `Ψ` on `(0, ∞)` is an *elementary* expression in
  prime pairs:  with `ψ(x) = Ψ(x)/√x`,

      𝔈_N(ψ) = ∑_{n ≠ m, (nm,N)=1} Λ(n) Λ(m) ψ(n) ψ(m) (1_{n ≡ m (N)} − 1_{n ≡ −m (N)})
                − ∑_{k ≥ 1} 𝔖(kN) · ( 2 ∫₀^∞ ψ(x) ψ(x + kN) dx − ∫₀^{kN} ψ(x) ψ(kN − x) dx ),

  and the squared Hardy norm of that vector is

      ‖ψ‖²_N = (1/2π) ∫₀^∞ (ψ(t)/2 − t ψ'(t))² / (t^{−2/log N} + t^{−1/4}) dt

  (the paper's (2.37), with `α_N = 1/log N`, `β = 1/8`).  Both make sense without GRH and without
  any contour integral.  This file defines them and proves, with no analytic hypothesis at all:

    * for the Goldbach test function `ψ_N(x) = φ(x/N)/√N`:
        `𝔈_N(ψ_N) = c_φ 𝔖(N) − G(N)`   and   `‖ψ_N‖²_N ≤ Q_φ`  (uniformly in `N`);
    * hence any bound `𝔈_N(ψ_N) ≤ κ 𝔖(N) ‖ψ_N‖²_N` with `κ Q_φ < c_φ`, for all large even `N`,
      implies that every sufficiently large even integer is a sum of two primes.

  In particular the spectral hypotheses of the paper can be replaced by the elementary one-sided
  inequality `OneSidedBound`, and neither GRH nor the contour shifts of §§3–7 are needed for the
  implication to Goldbach.
-/
import Section3
import SingularSeries
import BetaKernels
import Section7Samples

open Finset MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Real ContDiff

noncomputable section

namespace GoldbachConditional

/-! ## Definitions -/

/-- The sign of an ordered pair in the odd-character projection (2.1):
`1_{n ≡ m (mod N)} − 1_{n ≡ −m (mod N)}`. -/
def pairSign (N n m : ℕ) : ℝ :=
  (if n ≡ m [MOD N] then 1 else 0) - (if N ∣ n + m then 1 else 0)

/-- The arithmetic part of the form: the off-diagonal prime pairs `n ≡ ±m (mod N)`. -/
def arithPart (N : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, ∑' m : ℕ,
    if n ≠ m ∧ n.Coprime N ∧ m.Coprime N then Λ n * Λ m * ψ n * ψ m * pairSign N n m else 0

/-- The continuous density of the three families at shift `h`: two difference families with
sign `+`, the sum family with sign `−`. -/
def modelDensity (ψ : ℝ → ℝ) (h : ℝ) : ℝ :=
  2 * (∫ x in Set.Ioi (0 : ℝ), ψ x * ψ (x + h)) - ∫ x in (0 : ℝ)..h, ψ x * ψ (h - x)

/-- The Hardy–Littlewood (Beta) model: `∑_{k ≥ 1} 𝔖(kN) · modelDensity ψ (kN)`. -/
def modelPart (N : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∑' k : ℕ, singularSeries ((k + 1) * N) * modelDensity ψ (((k + 1) * N : ℕ) : ℝ)

/-- **The prime-pair form** `𝔈_N(ψ)`: the real-variable expression of `⟨T_N h, h⟩`. -/
def pairForm (N : ℕ) (ψ : ℝ → ℝ) : ℝ := arithPart N ψ - modelPart N ψ

/-- The Hardy weight `1 / (t^{−2α_N} + t^{−2β})`, `α_N = 1/log N`, `β = 1/8`. -/
def hardyWeight (N : ℕ) (t : ℝ) : ℝ :=
  1 / (t ^ (-(2 / Real.log N)) + t ^ (-(1 / 4 : ℝ)))

/-- **The squared Hardy norm** in real variables, eq. (2.37). -/
def hardyNormSq (N : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  1 / (2 * π) * ∫ t in Set.Ioi (0 : ℝ), (ψ t / 2 - t * deriv ψ t) ^ 2 * hardyWeight N t

/-- The Goldbach test function `ψ_N(x) = φ(x/N)/√N`. -/
def goldbachTest (φ : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ := φ (x / N) / Real.sqrt N

/-- The uniform bound for `‖ψ_N‖²_N`, eq. (2.38):
`Q_φ = (e²/2π) ∫₀^∞ (φ(u)/2 − u φ'(u))² du`. -/
def Qphi (φ : ℝ → ℝ) : ℝ :=
  Real.exp 2 / (2 * π) * ∫ u in Set.Ioi (0 : ℝ), (φ u / 2 - u * deriv φ u) ^ 2

/-- The class of test functions: smooth, compactly supported in `(0, ∞)`. -/
def IsTest (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x, ψ x ≠ 0 → 0 < x

/-- **One-sided bound** at modulus `N`: `𝔈_N(ψ) ≤ κ 𝔖(N) ‖ψ‖²_N` for every test function.
(Under GRH(N) this says that the largest eigenvalue of `T_N` is at most `κ 𝔖(N)`.) -/
def OneSidedBound (κ : ℝ) (N : ℕ) : Prop :=
  ∀ ψ : ℝ → ℝ, IsTest ψ → pairForm N ψ ≤ κ * singularSeries N * hardyNormSq N ψ

/-- **Two-sided bound** at modulus `N`: `|𝔈_N(ψ)| ≤ M ‖ψ‖²_N` for every test function.
(Under GRH(N) this is `‖T_N‖ ≤ M`.) -/
def TwoSidedBound (M : ℝ) (N : ℕ) : Prop :=
  ∀ ψ : ℝ → ℝ, IsTest ψ → |pairForm N ψ| ≤ M * hardyNormSq N ψ

/-! ## The form on the Goldbach window -/

/-- On the window `[N/3, 2N/3]`, a nonzero summand of `arithPart` has `n + m = N`: both `n` and
`m` lie in `[N/3, 2N/3]`, so `n ≡ m (mod N)` would force `n = m`, and `N ∣ n + m` forces
`n + m = N`. -/
lemma add_eq_of_arithTerm_ne_zero {N : ℕ} (hN : 3 ≤ N) {ψ : ℝ → ℝ}
    (hψ : ∀ x, ψ x ≠ 0 → (N : ℝ) / 3 ≤ x ∧ x ≤ 2 * (N : ℝ) / 3) {n m : ℕ}
    (h : (if n ≠ m ∧ n.Coprime N ∧ m.Coprime N then
      Λ n * Λ m * ψ n * ψ m * pairSign N n m else 0) ≠ 0) : n + m = N := by
  by_cases hc : n ≠ m ∧ n.Coprime N ∧ m.Coprime N
  · rw [if_pos hc] at h
    have hψn : ψ n ≠ 0 := fun h0 => h (by rw [h0]; ring)
    have hψm : ψ m ≠ 0 := fun h0 => h (by rw [h0]; ring)
    have hps : pairSign N n m ≠ 0 := fun h0 => h (by rw [h0]; ring)
    obtain ⟨an, bn⟩ := hψ n hψn
    obtain ⟨am, bm⟩ := hψ m hψm
    have hn1 : N ≤ 3 * n := by
      have h' : (N : ℝ) ≤ 3 * (n : ℝ) := by linarith
      exact_mod_cast h'
    have hn2 : 3 * n ≤ 2 * N := by
      have h' : 3 * (n : ℝ) ≤ 2 * (N : ℝ) := by linarith
      exact_mod_cast h'
    have hm1 : N ≤ 3 * m := by
      have h' : (N : ℝ) ≤ 3 * (m : ℝ) := by linarith
      exact_mod_cast h'
    have hm2 : 3 * m ≤ 2 * N := by
      have h' : 3 * (m : ℝ) ≤ 2 * (N : ℝ) := by linarith
      exact_mod_cast h'
    have hmod : ¬ n ≡ m [MOD N] := fun hmod =>
      hc.1 (hmod.eq_of_lt_of_lt (by omega) (by omega))
    have hdvd : N ∣ n + m := by
      by_contra hd
      apply hps
      unfold pairSign
      rw [if_neg hmod, if_neg hd, sub_zero]
    exact Nat.eq_of_dvd_of_lt_two_mul (by omega) hdvd (by omega)
  · rw [if_neg hc] at h
    exact absurd rfl h

/-- For `n + m = N` the summand of `arithPart` is the Goldbach term with sign `−1`.  (No support
condition is needed here; `n = m` is excluded on both sides because `N = 2n ≥ 3` is not coprime
to `n`.) -/
lemma arithTerm_of_add_eq {N : ℕ} (hN : 3 ≤ N) (ψ : ℝ → ℝ) {n m : ℕ} (hnm : n + m = N) :
    (if n ≠ m ∧ n.Coprime N ∧ m.Coprime N then
      Λ n * Λ m * ψ n * ψ m * pairSign N n m else 0) =
      -(if Nat.Coprime (n * m) N then Λ n * Λ m * ψ n * ψ m else 0) := by
  by_cases hc : n ≠ m ∧ n.Coprime N ∧ m.Coprime N
  · obtain ⟨hne, hcn, hcm⟩ := hc
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, Nat.coprime_zero_left] at hcn
      omega
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, Nat.coprime_zero_left] at hcm
      omega
    have hmod : ¬ n ≡ m [MOD N] := fun hmod =>
      hne (hmod.eq_of_lt_of_lt (by omega) (by omega))
    have hdvd : N ∣ n + m := dvd_of_eq hnm.symm
    have hps : pairSign N n m = -1 := by
      unfold pairSign
      rw [if_neg hmod, if_pos hdvd]
      norm_num
    rw [if_pos ⟨hne, hcn, hcm⟩, if_pos (Nat.Coprime.mul_left hcn hcm), hps]
    ring
  · have hc2 : ¬ Nat.Coprime (n * m) N := by
      intro h
      obtain ⟨hcn, hcm⟩ := Nat.coprime_mul_iff_left.mp h
      refine hc ⟨?_, hcn, hcm⟩
      intro hEq
      have hdvd : n ∣ N := ⟨2, by omega⟩
      have hn1 : n = 1 := hcn.eq_one_of_dvd hdvd
      omega
    rw [if_neg hc, if_neg hc2, neg_zero]

/-- For `ψ` supported in `[N/3, 2N/3]` only the pairs `n + m = N` survive. -/
theorem arithPart_of_window {N : ℕ} (hN : 3 ≤ N) {ψ : ℝ → ℝ}
    (hψ : ∀ x, ψ x ≠ 0 → (N : ℝ) / 3 ≤ x ∧ x ≤ 2 * (N : ℝ) / 3) :
    arithPart N ψ = -∑ n ∈ range (N + 1),
      if Nat.Coprime (n * (N - n)) N then Λ n * Λ (N - n) * ψ n * ψ ((N - n : ℕ) : ℝ) else 0 := by
  unfold arithPart
  -- the inner sum over `m` has the single term `m = N - n`
  have hinner : ∀ n : ℕ, (∑' m : ℕ,
      if n ≠ m ∧ n.Coprime N ∧ m.Coprime N then Λ n * Λ m * ψ n * ψ m * pairSign N n m else 0) =
      if n ≠ (N - n) ∧ n.Coprime N ∧ (N - n).Coprime N then
        Λ n * Λ (N - n) * ψ n * ψ ((N - n : ℕ) : ℝ) * pairSign N n (N - n) else 0 := by
    intro n
    refine tsum_eq_single (N - n) fun m hm => ?_
    by_contra hne
    have := add_eq_of_arithTerm_ne_zero hN hψ hne
    omega
  -- the outer sum is supported on `n ≤ N`
  rw [tsum_congr hinner, tsum_eq_sum (s := range (N + 1))]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
    exact arithTerm_of_add_eq hN ψ (by omega : n + (N - n) = N)
  · intro n hn
    by_contra hne
    have := add_eq_of_arithTerm_ne_zero hN hψ hne
    rw [mem_range] at hn
    omega

/-- For `ψ` supported in `[N/3, 2N/3]` only the sum family at `k = 1` survives in the model. -/
theorem modelPart_of_window {N : ℕ} (hN : 3 ≤ N) {ψ : ℝ → ℝ}
    (hψ : ∀ x, ψ x ≠ 0 → (N : ℝ) / 3 ≤ x ∧ x ≤ 2 * (N : ℝ) / 3) :
    modelPart N ψ = -(singularSeries N * ∫ x in (0 : ℝ)..N, ψ x * ψ (N - x)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- the difference families vanish at every shift `h ≥ N`
  have h1 : ∀ h : ℝ, (N : ℝ) ≤ h → (fun x : ℝ => ψ x * ψ (x + h)) = fun _ => (0 : ℝ) := by
    intro h hh
    funext x
    by_contra hne
    obtain ⟨a, b⟩ := mul_ne_zero_iff.mp hne
    have a' := hψ x a
    have b' := hψ (x + h) b
    linarith [a'.1, b'.2]
  -- the sum family vanishes at every shift `h ≥ 2N`
  have h2 : ∀ h : ℝ, 2 * (N : ℝ) ≤ h → (fun x : ℝ => ψ x * ψ (h - x)) = fun _ => (0 : ℝ) := by
    intro h hh
    funext x
    by_contra hne
    obtain ⟨a, b⟩ := mul_ne_zero_iff.mp hne
    have a' := hψ x a
    have b' := hψ (h - x) b
    linarith [a'.2, b'.2]
  have hd0 : modelDensity ψ (N : ℝ) = -∫ x in (0 : ℝ)..N, ψ x * ψ (N - x) := by
    unfold modelDensity
    rw [h1 N le_rfl]
    simp
  have hd : ∀ h : ℝ, 2 * (N : ℝ) ≤ h → modelDensity ψ h = 0 := by
    intro h hh
    unfold modelDensity
    rw [h1 h (by linarith), h2 h hh]
    simp
  unfold modelPart
  rw [tsum_eq_single 0]
  · simp only [zero_add, one_mul]
    rw [hd0]
    ring
  · intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have hk2 : 2 * (N : ℝ) ≤ (((k + 1) * N : ℕ) : ℝ) := by
      push_cast
      nlinarith
    rw [hd _ hk2, mul_zero]

/-- **Window form of the prime-pair form**: for `ψ` supported in `[N/3, 2N/3]`,
`𝔈_N(ψ) = 𝔖(N) ∫₀^N ψ(x) ψ(N − x) dx − ∑_{n+m=N, (nm,N)=1} Λ(n) Λ(m) ψ(n) ψ(m)`. -/
theorem pairForm_of_window {N : ℕ} (hN : 3 ≤ N) {ψ : ℝ → ℝ}
    (hψ : ∀ x, ψ x ≠ 0 → (N : ℝ) / 3 ≤ x ∧ x ≤ 2 * (N : ℝ) / 3) :
    pairForm N ψ = singularSeries N * (∫ x in (0 : ℝ)..N, ψ x * ψ (N - x)) -
      ∑ n ∈ range (N + 1),
        if Nat.Coprime (n * (N - n)) N then Λ n * Λ (N - n) * ψ n * ψ ((N - n : ℕ) : ℝ)
        else 0 := by
  unfold pairForm
  rw [arithPart_of_window hN hψ, modelPart_of_window hN hψ]
  ring

/-! ## The Goldbach test function -/

/-- The Goldbach test function `ψ_N` is supported in the window `[N/3, 2N/3]`. -/
lemma goldbachTest_window {φ : ℝ → ℝ} (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) {N : ℕ}
    (hN : 1 ≤ N) (x : ℝ) (hx : goldbachTest φ N x ≠ 0) :
    (N : ℝ) / 3 ≤ x ∧ x ≤ 2 * (N : ℝ) / 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : φ (x / N) ≠ 0 := by
    intro h0
    apply hx
    unfold goldbachTest
    rw [h0, zero_div]
  obtain ⟨a, b⟩ := hsupp _ h1
  rw [le_div_iff₀ hNpos] at a
  rw [div_le_iff₀ hNpos] at b
  constructor <;> linarith

/-- **The exact identity** `𝔈_N(ψ_N) = c_φ 𝔖(N) − G(N)`, unconditionally. -/
theorem pairForm_goldbachTest (φ : ℝ → ℝ) (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3)
    (hsym : ∀ u, φ (1 - u) = φ u) {N : ℕ} (hN : 3 ≤ N) :
    pairForm N (goldbachTest φ N) = cphi φ * singularSeries N - Gcorr φ N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsqrt : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have key : ∀ b c : ℝ, b / Real.sqrt N * (c / Real.sqrt N) = 1 / (N : ℝ) * (b * c) := by
    intro b c
    rw [div_mul_div_comm, hsqrt]
    ring
  rw [pairForm_of_window hN (goldbachTest_window hsupp (by omega : 1 ≤ N))]
  -- the continuous term: `∫₀^N ψ_N(x) ψ_N(N − x) dx = ∫₀¹ φ(u)² du`
  have hint : ∫ x in (0 : ℝ)..N, goldbachTest φ N x * goldbachTest φ N (N - x) = cphi φ := by
    have e : ∀ x : ℝ, goldbachTest φ N x * goldbachTest φ N (N - x) =
        1 / (N : ℝ) * φ (x / N) ^ 2 := by
      intro x
      unfold goldbachTest
      have h1 : ((N : ℝ) - x) / N = 1 - x / N := by field_simp
      rw [h1, hsym, key]
      ring
    unfold cphi
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (fun u => φ u ^ 2) hNpos.ne', zero_div,
      div_self hNpos.ne', smul_eq_mul]
    field_simp
  -- the arithmetic term is `G(N)`
  have hsum : (∑ n ∈ range (N + 1),
      if Nat.Coprime (n * (N - n)) N then
        Λ n * Λ (N - n) * goldbachTest φ N n * goldbachTest φ N ((N - n : ℕ) : ℝ)
      else 0) = Gcorr φ N := by
    unfold Gcorr
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · unfold goldbachTest
      rw [mul_assoc, key]
      ring
    · rw [mul_zero]
  rw [hint, hsum, mul_comm]

/-- Change of variables `t = c u` on the half-line. -/
lemma integral_Ioi_comp_div (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), g (t / c) = c * ∫ u in Set.Ioi (0 : ℝ), g u := by
  have h := integral_comp_mul_left_Ioi g 0 (inv_pos.mpr hc)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [div_eq_inv_mul]

/-- The Hardy weight is positive on `(0, ∞)`. -/
lemma hardyWeight_pos (N : ℕ) {t : ℝ} (ht : 0 < t) : 0 < hardyWeight N t := by
  have h1 : 0 < t ^ (-(2 / Real.log N)) := Real.rpow_pos_of_pos ht _
  have h2 : 0 < t ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos ht _
  unfold hardyWeight
  positivity

/-- On `(0, N]` the Hardy weight is at most `e²`: it is `≤ t^{2/log N} ≤ N^{2/log N} = e²`. -/
lemma hardyWeight_le_exp_two {N : ℕ} (hN : 3 ≤ N) {t : ℝ} (ht : 0 < t) (htN : t ≤ N) :
    hardyWeight N t ≤ Real.exp 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := log_natCast_pos (by omega)
  have ha : 0 < t ^ (-(2 / Real.log N)) := Real.rpow_pos_of_pos ht _
  have hb : 0 < t ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos ht _
  unfold hardyWeight
  calc 1 / (t ^ (-(2 / Real.log N)) + t ^ (-(1 / 4 : ℝ)))
      ≤ 1 / t ^ (-(2 / Real.log N)) := one_div_le_one_div_of_le ha (by linarith)
    _ = t ^ (2 / Real.log N) := by rw [Real.rpow_neg ht.le, one_div, inv_inv]
    _ ≤ (N : ℝ) ^ (2 / Real.log N) := Real.rpow_le_rpow ht.le htN (by positivity)
    _ = Real.exp 2 := by
        rw [Real.rpow_def_of_pos hNpos]
        congr 1
        field_simp

/-- The profile `(φ(u)/2 − u φ'(u))²` whose integral over `(0, ∞)` is `Q_φ` up to `e²/2π`. -/
def hardyProfile (φ : ℝ → ℝ) (u : ℝ) : ℝ := (φ u / 2 - u * deriv φ u) ^ 2

lemma hardyProfile_nonneg (φ : ℝ → ℝ) (u : ℝ) : 0 ≤ hardyProfile φ u := sq_nonneg _

/-- The profile vanishes off `[1/3, 2/3]`: there `φ` is locally zero, so `φ'` vanishes too. -/
lemma hardyProfile_eq_zero {φ : ℝ → ℝ} (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) {u : ℝ}
    (hu : u ∉ Set.Icc (1 / 3 : ℝ) (2 / 3)) : hardyProfile φ u = 0 := by
  have hsub : Function.support φ ⊆ Set.Icc (1 / 3 : ℝ) (2 / 3) := fun v hv => hsupp v hv
  have hts : tsupport φ ⊆ Set.Icc (1 / 3 : ℝ) (2 / 3) := closure_minimal hsub isClosed_Icc
  have h0 : φ u = 0 := by
    by_contra h
    exact hu (hsub h)
  have h1 : deriv φ u = 0 := by
    by_contra h
    have hmem : u ∈ Function.support (deriv φ) := h
    exact hu (hts (support_deriv_subset hmem))
  unfold hardyProfile
  rw [h0, h1]
  simp

lemma continuous_hardyProfile {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (hardyProfile φ) := by
  have hφc : Continuous φ := hφ.continuous
  have hdc : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  exact ((hφc.div_const 2).sub (continuous_id.mul hdc)).pow 2

lemma integrable_hardyProfile {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) : Integrable (hardyProfile φ) :=
  (continuous_hardyProfile hφ).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (1 / 3 : ℝ)) (b := 2 / 3))
      fun _ hu => hardyProfile_eq_zero hsupp hu)

/-- Chain rule for the Goldbach test function: `ψ_N'(t) = φ'(t/N) / (N √N)`. -/
lemma deriv_goldbachTest {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (N : ℕ) (t : ℝ) :
    deriv (goldbachTest φ N) t = deriv φ (t / N) / N / Real.sqrt N := by
  have h1 : HasDerivAt (fun x : ℝ => x / (N : ℝ)) (1 / (N : ℝ)) t :=
    (hasDerivAt_id t).div_const _
  have h2 : HasDerivAt φ (deriv φ (t / N)) (t / N) := (hφ (t / N)).hasDerivAt
  have h3 : HasDerivAt (fun x : ℝ => φ (x / N)) (deriv φ (t / N) * (1 / (N : ℝ))) t :=
    HasDerivAt.comp t h2 h1
  have h4 := h3.div_const (Real.sqrt N)
  have hfun : goldbachTest φ N = fun x : ℝ => φ (x / N) / Real.sqrt N := rfl
  rw [hfun, h4.deriv]
  ring

/-- The Hardy integrand of `ψ_N` is the rescaled profile of `φ`:
`(ψ_N(t)/2 − t ψ_N'(t))² = (φ(u)/2 − u φ'(u))² / N` at `u = t/N`. -/
lemma goldbachTest_profile {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (goldbachTest φ N t / 2 - t * deriv (goldbachTest φ N) t) ^ 2 =
      hardyProfile φ (t / N) / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  have hs2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
  rw [deriv_goldbachTest hφ]
  unfold goldbachTest hardyProfile
  have e : φ (t / N) / Real.sqrt N / 2 - t * (deriv φ (t / N) / N / Real.sqrt N) =
      (φ (t / N) / 2 - t / N * deriv φ (t / N)) / Real.sqrt N := by
    field_simp
  rw [e, div_pow, hs2]

/-- **The uniform norm bound** `‖ψ_N‖²_N ≤ Q_φ`, eq. (2.38). -/
theorem hardyNormSq_goldbachTest_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) {N : ℕ} (hN : 3 ≤ N) :
    hardyNormSq N (goldbachTest φ N) ≤ Qphi φ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hgi : Integrable (hardyProfile φ) := integrable_hardyProfile hφ hsupp
  -- pointwise bound of the integrand on `(0, ∞)`
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      (goldbachTest φ N t / 2 - t * deriv (goldbachTest φ N) t) ^ 2 * hardyWeight N t ≤
        Real.exp 2 * (hardyProfile φ (t / N) / N) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [goldbachTest_profile hφd (by omega : 1 ≤ N)]
    by_cases htN : t ≤ N
    · have hw := hardyWeight_le_exp_two hN ht0 htN
      have h0 : 0 ≤ hardyProfile φ (t / N) / N := div_nonneg (hardyProfile_nonneg φ _) hNpos.le
      calc hardyProfile φ (t / N) / N * hardyWeight N t
          ≤ hardyProfile φ (t / N) / N * Real.exp 2 := mul_le_mul_of_nonneg_left hw h0
        _ = Real.exp 2 * (hardyProfile φ (t / N) / N) := mul_comm _ _
    · have h1 : (1 : ℝ) < t / N := by
        rw [lt_div_iff₀ hNpos]
        linarith [not_le.mp htN]
      have h0 : hardyProfile φ (t / N) = 0 :=
        hardyProfile_eq_zero hsupp (fun hmem => by linarith [hmem.2])
      rw [h0]
      simp
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ (goldbachTest φ N t / 2 - t * deriv (goldbachTest φ N) t) ^ 2 * hardyWeight N t :=
    fun t ht => mul_nonneg (sq_nonneg _) (hardyWeight_pos N ht).le
  -- the dominating function is integrable, so the bound may be integrated
  have hdom : Integrable (fun t : ℝ => Real.exp 2 * (hardyProfile φ (t / N) / N))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (((hgi.comp_div hN0).div_const _).const_mul _).restrict
  have hle : ∫ t in Set.Ioi (0 : ℝ),
      (goldbachTest φ N t / 2 - t * deriv (goldbachTest φ N) t) ^ 2 * hardyWeight N t ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp 2 * (hardyProfile φ (t / N) / N) :=
    integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi hnn) hdom
      (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  -- change of variables `t = N u`
  have hcv : ∫ t in Set.Ioi (0 : ℝ), Real.exp 2 * (hardyProfile φ (t / N) / N) =
      Real.exp 2 * ∫ u in Set.Ioi (0 : ℝ), hardyProfile φ u := by
    rw [integral_const_mul, integral_div, integral_Ioi_comp_div (hardyProfile φ) hNpos,
      mul_div_cancel_left₀ _ hN0]
  have hQ : Qphi φ = 1 / (2 * π) * (Real.exp 2 * ∫ u in Set.Ioi (0 : ℝ), hardyProfile φ u) := by
    unfold Qphi hardyProfile
    ring
  rw [hQ, ← hcv]
  unfold hardyNormSq
  exact mul_le_mul_of_nonneg_left hle (by positivity)

theorem hardyNormSq_nonneg (N : ℕ) (ψ : ℝ → ℝ) : 0 ≤ hardyNormSq N ψ := by
  unfold hardyNormSq
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (sq_nonneg _) (hardyWeight_pos N ht).le)

theorem isTest_goldbachTest (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) {N : ℕ} (hN : 1 ≤ N) :
    IsTest (goldbachTest φ N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hwin := goldbachTest_window hsupp hN
  refine ⟨?_, ?_, ?_⟩
  · have hfun : goldbachTest φ N = fun x : ℝ => φ (x / N) / Real.sqrt N := rfl
    rw [hfun]
    exact (hφ.comp (contDiff_id.div_const _)).div_const _
  · refine HasCompactSupport.intro (isCompact_Icc (a := (N : ℝ) / 3) (b := 2 * (N : ℝ) / 3))
      fun x hx => ?_
    by_contra h
    exact hx (hwin x h)
  · intro x hx
    have := (hwin x hx).1
    linarith

/-! ## Goldbach from an elementary inequality -/

/-- **Goldbach for all large even `N` from one inequality per `N`** — no GRH, no operator, no
contour integral.  If `𝔈_N(ψ_N) ≤ κ 𝔖(N) ‖ψ_N‖²_N` for all large even `N`, with `0 ≤ κ` and
`κ Q_φ < c_φ`, then every sufficiently large even integer is a sum of two primes. -/
theorem goldbach_of_pairForm_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (hsym : ∀ u, φ (1 - u) = φ u)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ * Qphi φ < cphi φ)
    (hyp : ∃ N₀, ∀ N, N₀ ≤ N → Even N →
      pairForm N (goldbachTest φ N) ≤
        κ * singularSeries N * hardyNormSq N (goldbachTest φ N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨N₀, hN₀⟩ := hyp
  -- `G(N) ≥ (c_φ − κ Q_φ) 𝔖(N) ≥ c_φ − κ Q_φ > 0` for all even `N ≥ max N₀ 3`
  refine goldbach_of_Gcorr_lower_bound φ hφ0 hφ1 (κ := cphi φ - κ * Qphi φ) (by linarith)
    ⟨max N₀ 3, fun N hN hev => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have h1 := hN₀ N hN0 hev
  rw [pairForm_goldbachTest φ hsupp hsym hN3] at h1
  have h2 := hardyNormSq_goldbachTest_le φ hφ hsupp hN3
  have hS := one_le_singularSeries N
  have h3 : κ * singularSeries N * hardyNormSq N (goldbachTest φ N) ≤
      κ * singularSeries N * Qphi φ :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hκ0 (by linarith))
  nlinarith [mul_nonneg (sub_nonneg.mpr hκ.le) (sub_nonneg.mpr hS)]

/-- **Goldbach from the one-sided real-variable Hypothesis S.** -/
theorem goldbach_of_oneSidedBound (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (hsym : ∀ u, φ (1 - u) = φ u)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ * Qphi φ < cphi φ)
    (hyp : ∃ N₀, ∀ N, N₀ ≤ N → Even N → OneSidedBound κ N) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨N₀, hN₀⟩ := hyp
  refine goldbach_of_pairForm_le φ hφ hsupp hsym hφ0 hφ1 hκ0 hκ ⟨max N₀ 1, fun N hN hev => ?_⟩
  exact hN₀ N (le_trans (le_max_left _ _) hN) hev _
    (isTest_goldbachTest φ hφ hsupp (le_trans (le_max_right _ _) hN))

/-- Real algebra behind the two-sided statement: if `|c S − G| ≤ Q δ` with `δ² = S L`, `S ≥ 1`
and `L < c² / (4 (Q² + 1))`, then `Q δ ≤ c S / 2` and hence `G ≥ c S / 2 ≥ c / 2`. -/
lemma half_le_of_abs_sub_le {c Q S δ L G : ℝ} (hc : 0 < c) (hS : 1 ≤ S)
    (hδ2 : δ ^ 2 = S * L) (hL : L < c ^ 2 / (4 * (Q ^ 2 + 1)))
    (herr : |c * S - G| ≤ Q * δ) : c / 2 ≤ G := by
  have hQε : Q ^ 2 * (c ^ 2 / (4 * (Q ^ 2 + 1))) ≤ c ^ 2 / 4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg c, sq_nonneg Q, mul_nonneg (sq_nonneg Q) (sq_nonneg c)]
  have hQL : Q ^ 2 * L ≤ c ^ 2 / 4 :=
    le_trans (mul_le_mul_of_nonneg_left hL.le (sq_nonneg Q)) hQε
  have hS0 : 0 ≤ S := by linarith
  have hsq : (Q * δ) ^ 2 ≤ (c * S / 2) ^ 2 := by
    have e1 : (Q * δ) ^ 2 = S * (Q ^ 2 * L) := by rw [mul_pow, hδ2]; ring
    rw [e1]
    have h1 : S * (Q ^ 2 * L) ≤ S * (c ^ 2 / 4) := mul_le_mul_of_nonneg_left hQL hS0
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hS)) hS0]
  have hQδ : Q * δ ≤ c * S / 2 :=
    le_trans (le_abs_self _) (abs_le_of_sq_le_sq hsq (by positivity))
  have h2 := (abs_le.mp herr).2
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hS)]

/-- **Goldbach from Hypothesis R with any constant**: if `|𝔈_N(ψ)| ≤ C δ_N ‖ψ‖²_N` for all test
functions and all large even `N` (the paper's Hypothesis R is `C = 1`), then every sufficiently
large even integer is a sum of two primes. -/
theorem goldbach_of_twoSidedBound_delta (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (hsym : ∀ u, φ (1 - u) = φ u)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) (hc : 0 < cphi φ) (C : ℝ)
    (hyp : ∃ N₀, ∀ N, N₀ ≤ N → Even N → TwoSidedBound (C * delta singularSeries N) N) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨N₀, hN₀⟩ := hyp
  -- choose `N` so large that `(log N)³ / N < c_φ² / (4 ((|C| Q_φ)² + 1))`
  have hε : (0 : ℝ) < cphi φ ^ 2 / (4 * ((|C| * Qphi φ) ^ 2 + 1)) := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_order.1 tendsto_log_cube_div_nat).2 _ hε)
  refine goldbach_of_Gcorr_lower_bound φ hφ0 hφ1 (κ := cphi φ / 2) (half_pos hc)
    ⟨max (max N₀ 3) N₁, fun N hN hev => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have h3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have h2 : 2 ≤ N := by omega
  have hL := hN₁ N (le_trans (le_max_right _ _) hN)
  have hδ0 := (delta_pos one_le_singularSeries h2).le
  have hδ2 : delta singularSeries N ^ 2 = singularSeries N * (Real.log N ^ 3 / N) := by
    rw [delta_sq one_le_singularSeries h2, mul_div_assoc]
  -- the two-sided bound at the Goldbach test function
  have hb := hN₀ N hN0 hev (goldbachTest φ N) (isTest_goldbachTest φ hφ hsupp (by omega))
  rw [pairForm_goldbachTest φ hsupp hsym h3] at hb
  have hH0 := hardyNormSq_nonneg N (goldbachTest φ N)
  have hHle := hardyNormSq_goldbachTest_le φ hφ hsupp h3
  have herr : |cphi φ * singularSeries N - Gcorr φ N| ≤
      |C| * Qphi φ * delta singularSeries N := by
    calc |cphi φ * singularSeries N - Gcorr φ N|
        ≤ C * delta singularSeries N * hardyNormSq N (goldbachTest φ N) := hb
      _ ≤ |C| * delta singularSeries N * hardyNormSq N (goldbachTest φ N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hδ0) hH0
      _ ≤ |C| * delta singularSeries N * Qphi φ :=
          mul_le_mul_of_nonneg_left hHle (mul_nonneg (abs_nonneg C) hδ0)
      _ = |C| * Qphi φ * delta singularSeries N := by ring
  exact half_le_of_abs_sub_le hc (one_le_singularSeries N) hδ2 hL herr

/-- A single test function with a large Rayleigh quotient refutes a two-sided bound. -/
theorem not_twoSidedBound_of_witness {M : ℝ} {N : ℕ} {ψ : ℝ → ℝ} (hψ : IsTest ψ)
    (h : M * hardyNormSq N ψ < |pairForm N ψ|) : ¬ TwoSidedBound M N := by
  intro hT
  exact absurd (hT ψ hψ) (not_le.mpr h)

/-! ## How weak can the hypothesis be made? -/

/-- At the Goldbach test function the one-sided inequality *is* a lower bound for the weighted
Goldbach correlation `G(N)`; nothing weaker than a statement about `G(N)` itself can be extracted
from the construction. -/
theorem pairForm_le_iff_Gcorr_ge (φ : ℝ → ℝ) (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3)
    (hsym : ∀ u, φ (1 - u) = φ u) {N : ℕ} (hN : 3 ≤ N) (κ : ℝ) :
    pairForm N (goldbachTest φ N) ≤ κ * singularSeries N * hardyNormSq N (goldbachTest φ N) ↔
      (cphi φ - κ * hardyNormSq N (goldbachTest φ N)) * singularSeries N ≤ Gcorr φ N := by
  rw [pairForm_goldbachTest φ hsupp hsym hN]
  constructor <;> intro h <;> linarith

/-- The trivial one-sided bound `𝔈_N(ψ_N) ≤ c_φ 𝔖(N)`, which only says `G(N) ≥ 0`.  The
hypothesis of `goldbach_of_pairForm_le` asks for this bound to be improved by a constant factor
(`κ ‖ψ_N‖²_N ≤ κ Q_φ < c_φ`); by `pairForm_le_iff_Gcorr_ge` any such improvement *is* a lower
bound `G(N) ≥ ε 𝔖(N)`. -/
theorem pairForm_goldbachTest_le_trivial (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (hsym : ∀ u, φ (1 - u) = φ u) {N : ℕ}
    (hN : 3 ≤ N) : pairForm N (goldbachTest φ N) ≤ cphi φ * singularSeries N := by
  rw [pairForm_goldbachTest φ hsupp hsym hN]
  linarith [Gcorr_nonneg φ hφ0 N]

/-- **Window form of the hypothesis**: only test functions supported in `[N/3, 2N/3]`.  For those
the form involves nothing but the representations `n + m = N`, so `WindowBound κ N` says that the
weighted count `∑_{n+m=N} Λ(n) Λ(m) ψ(n) ψ(m)` is at least its Hardy–Littlewood prediction
`𝔖(N) ∫₀^N ψ(x) ψ(N − x) dx` minus `κ 𝔖(N) ‖ψ‖²_N`, for every smooth `ψ` on the window. -/
def WindowBound (κ : ℝ) (N : ℕ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → (∀ x, ψ x ≠ 0 → (N : ℝ) / 3 ≤ x ∧ x ≤ 2 * (N : ℝ) / 3) →
    singularSeries N * (∫ x in (0 : ℝ)..N, ψ x * ψ (N - x)) -
        (∑ n ∈ range (N + 1),
          if Nat.Coprime (n * (N - n)) N then Λ n * Λ (N - n) * ψ n * ψ ((N - n : ℕ) : ℝ)
          else 0) ≤
      κ * singularSeries N * hardyNormSq N ψ

/-- The window form is implied by the one-sided bound over all test functions. -/
theorem windowBound_of_oneSidedBound {κ : ℝ} {N : ℕ} (hN : 3 ≤ N) (h : OneSidedBound κ N) :
    WindowBound κ N := by
  intro ψ hψ hwin
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [← pairForm_of_window hN hwin]
  refine h ψ ⟨hψ, ?_, fun x hx => ?_⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := (N : ℝ) / 3) (b := 2 * (N : ℝ) / 3))
      fun x hx => ?_
    by_contra hne
    exact hx (hwin x hne)
  · have := (hwin x hx).1
    linarith

/-- **Goldbach from the window form alone.** -/
theorem goldbach_of_windowBound (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (hsym : ∀ u, φ (1 - u) = φ u)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ * Qphi φ < cphi φ)
    (hyp : ∃ N₀, ∀ N, N₀ ≤ N → Even N → WindowBound κ N) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨N₀, hN₀⟩ := hyp
  refine goldbach_of_pairForm_le φ hφ hsupp hsym hφ0 hφ1 hκ0 hκ ⟨max N₀ 3, fun N hN hev => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hwin := goldbachTest_window hsupp (by omega : 1 ≤ N)
  rw [pairForm_of_window hN3 hwin]
  exact hN₀ N (le_trans (le_max_left _ _) hN) hev _
    (isTest_goldbachTest φ hφ hsupp (by omega : 1 ≤ N)).1 hwin

end GoldbachConditional

/-! ## Axiom audit: each line should list only `propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms GoldbachConditional.pairForm_of_window
#print axioms GoldbachConditional.pairForm_goldbachTest
#print axioms GoldbachConditional.hardyNormSq_goldbachTest_le
#print axioms GoldbachConditional.goldbach_of_pairForm_le
#print axioms GoldbachConditional.goldbach_of_oneSidedBound
#print axioms GoldbachConditional.goldbach_of_twoSidedBound_delta
#print axioms GoldbachConditional.not_twoSidedBound_of_witness
#print axioms GoldbachConditional.pairForm_le_iff_Gcorr_ge
#print axioms GoldbachConditional.windowBound_of_oneSidedBound
#print axioms GoldbachConditional.goldbach_of_windowBound
#print axioms GoldbachConditional.pairForm_goldbachTest_le_trivial

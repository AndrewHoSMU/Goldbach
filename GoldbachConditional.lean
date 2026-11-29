/-
  A Lean 4 / Mathlib check of the deductive skeleton of

      J. Li & J. Liu, "A conditional proof of the Goldbach conjecture" (李嘉旻_刘建亚.pdf).

  WHAT THIS FILE VERIFIES (fully, no `sorry`, no extra axioms):

  §1  The "zero–norm dictionary" (paper: Prop. 6.3, Thm. 6.1, eqs. (2.28), (2.30)):
        all zeros of a spectral factor lie on Re q = 1/2      ⟺   |μ| ≤ δ
        no zero of a spectral factor in Re q > 1 - η          ⟺   4η(1-η)μ² ≤ δ²
  §2  Spectral step (paper: Prop. 5.3, last sentence): for a compact self-adjoint operator,
        a bound on all eigenvalues is a bound on the operator norm.
  §3  The "master estimate" (paper: (2.18), (7.17)): |⟨Tv,v⟩| ≤ ‖T‖‖v‖².
  §4  Theorems 1.1 and 1.2: *given* the analytic package of §§3–7 of the paper
        (an operator T_N, a vector v_N, and the identity c𝔖(N) − G(N) = ⟨T_N v_N, v_N⟩),
        Hypothesis R / Hypothesis S imply the stated error bounds, and G(N) > 0 eventually.
  §5  Removal of proper prime powers: G(N) bounded below ⟹ N is a sum of two primes;
        hence "GRH-package + Hypothesis ⟹ Goldbach for all large even N".

  WHAT THIS FILE DOES **NOT** VERIFY:

  The analytic package itself (structure `AnalyticInput` below) is an *assumption* here.
  It is what the paper derives from GRH(N) in §§3–7 (Dirichlet L-functions, Mellin contour
  shifts, the Beta model, the Hardy space on a strip, Hilbert–Schmidt bounds).  None of that
  is formalised; Mathlib does not currently contain the required theory.

  Build (from this folder):   lake build
-/
import Mathlib

open Complex Filter Topology

noncomputable section

namespace GoldbachConditional

/-! ## §1  The zero–norm dictionary -/

/-- One factor `1 - (4 μ² / δ²) q (1 - q)` of the paper's spectral product (1.6),
on the usual complex slice `q ∈ ℂ ⊂ ℍ`. -/
def factor (μ δ : ℝ) (q : ℂ) : ℂ :=
  1 - ((4 * μ ^ 2 / δ ^ 2 : ℝ) : ℂ) * q * (1 - q)

/-- Real and imaginary parts of the equation `factor μ δ q = 0` (paper, proof of Prop. 6.3). -/
lemma factor_eq_zero_iff (μ δ : ℝ) (q : ℂ) :
    factor μ δ q = 0 ↔
      4 * μ ^ 2 / δ ^ 2 * (q.re * (1 - q.re) + q.im ^ 2) = 1 ∧
      4 * μ ^ 2 / δ ^ 2 * (q.im * (1 - 2 * q.re)) = 0 := by
  unfold factor
  rw [Complex.ext_iff]
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, sub_im, one_im, mul_im, zero_re,
    zero_im, zero_mul, sub_zero, zero_sub, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith [h1, h2]
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith [h1, h2]

/-- The explicit real zero `1/2 + (1/2)√(1 - δ²/μ²)` produced by an eigenvalue with `|μ| > δ`
(the "exceptional pair" of Prop. 6.3). -/
lemma factor_exceptional_zero {μ δ : ℝ} (hδ : 0 < δ) (h : δ ^ 2 < μ ^ 2) :
    factor μ δ ((1 / 2 + Real.sqrt (1 - δ ^ 2 / μ ^ 2) / 2 : ℝ) : ℂ) = 0 := by
  have hμ : 0 < μ ^ 2 := lt_trans (by positivity) h
  have hpos : 0 ≤ 1 - δ ^ 2 / μ ^ 2 := by
    rw [sub_nonneg, div_le_one hμ]; exact h.le
  have hr2 : Real.sqrt (1 - δ ^ 2 / μ ^ 2) ^ 2 = 1 - δ ^ 2 / μ ^ 2 := Real.sq_sqrt hpos
  rw [factor_eq_zero_iff]
  simp only [ofReal_re, ofReal_im]
  refine ⟨?_, by simp⟩
  have key : (1 / 2 + Real.sqrt (1 - δ ^ 2 / μ ^ 2) / 2) *
      (1 - (1 / 2 + Real.sqrt (1 - δ ^ 2 / μ ^ 2) / 2)) + (0 : ℝ) ^ 2 = δ ^ 2 / (4 * μ ^ 2) := by
    have : (1 / 2 + Real.sqrt (1 - δ ^ 2 / μ ^ 2) / 2) *
        (1 - (1 / 2 + Real.sqrt (1 - δ ^ 2 / μ ^ 2) / 2)) + (0 : ℝ) ^ 2
        = (1 - Real.sqrt (1 - δ ^ 2 / μ ^ 2) ^ 2) / 4 := by ring
    rw [this, hr2]
    field_simp
    ring
  rw [key]
  have hδ2 : δ ≠ 0 := hδ.ne'
  have hμne : μ ≠ 0 := by
    intro h0; rw [h0] at hμ; simp at hμ
  field_simp

/-- **Paper, Theorem 6.1, first equivalence** (one factor):
every zero of the factor has real part `1/2`  ⟺  `|μ| ≤ δ`. -/
theorem zeros_on_critical_line_iff {μ δ : ℝ} (hδ : 0 < δ) :
    (∀ q : ℂ, factor μ δ q = 0 → q.re = 1 / 2) ↔ |μ| ≤ δ := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hμ2 : δ ^ 2 < μ ^ 2 := by
      have := sq_abs μ
      nlinarith [abs_nonneg μ]
    have hμ : 0 < μ ^ 2 := lt_trans (by positivity) hμ2
    have hpos : 0 < 1 - δ ^ 2 / μ ^ 2 := by
      rw [sub_pos, div_lt_one hμ]; exact hμ2
    have hz := h _ (factor_exceptional_zero hδ hμ2)
    have hr : 0 < Real.sqrt (1 - δ ^ 2 / μ ^ 2) := Real.sqrt_pos.mpr hpos
    simp only [ofReal_re] at hz
    linarith
  · intro hle q hq
    rw [factor_eq_zero_iff] at hq
    obtain ⟨h1, h2⟩ := hq
    have hδ2 : 0 < δ ^ 2 := by positivity
    have hμδ : μ ^ 2 ≤ δ ^ 2 := by
      have := sq_abs μ
      nlinarith [abs_nonneg μ]
    have hκ4 : 4 * μ ^ 2 / δ ^ 2 ≤ 4 := by
      rw [div_le_iff₀ hδ2]; nlinarith
    have hκ0 : 0 ≤ 4 * μ ^ 2 / δ ^ 2 := by positivity
    have hκne : 4 * μ ^ 2 / δ ^ 2 ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have hκpos : 0 < 4 * μ ^ 2 / δ ^ 2 := lt_of_le_of_ne hκ0 (Ne.symm hκne)
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hκne
    · rcases mul_eq_zero.mp h with hy | hx
      · -- real zero: κ x (1 - x) = 1 with κ ≤ 4 forces x = 1/2
        rw [hy] at h1
        have h3 : 4 * μ ^ 2 / δ ^ 2 * (q.re - 1 / 2) ^ 2 ≤ 0 := by nlinarith
        have h4 : (q.re - 1 / 2) ^ 2 ≤ 0 := by
          by_contra hc
          push Not at hc
          nlinarith [mul_pos hκpos hc]
        have h5 : q.re - 1 / 2 = 0 := by
          have := le_antisymm h4 (sq_nonneg _)
          exact pow_eq_zero_iff (two_ne_zero) |>.mp this
        linarith
      · linarith

/-- **Paper, Theorem 6.1, second equivalence** (one factor), in square-root-free form:
the factor has no zero in the open half-plane `Re q > 1 - η`  ⟺  `4 η (1-η) μ² ≤ δ²`,
i.e. `|μ| ≤ δ / (2 √(η(1-η)))`. -/
theorem zero_free_halfplane_iff {μ δ η : ℝ} (hδ : 0 < δ) (hη0 : 0 < η) (hη : η < 1 / 2) :
    (∀ q : ℂ, factor μ δ q = 0 → q.re ≤ 1 - η) ↔ 4 * η * (1 - η) * μ ^ 2 ≤ δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h4 : 4 * η * (1 - η) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * η)]
    have h40 : 0 < 4 * η * (1 - η) := by nlinarith
    have hμ2 : δ ^ 2 < μ ^ 2 := by nlinarith [sq_nonneg μ]
    have hμ : 0 < μ ^ 2 := lt_trans hδ2 hμ2
    have hz := h _ (factor_exceptional_zero hδ hμ2)
    simp only [ofReal_re] at hz
    -- hz : 1/2 + √(1 - δ²/μ²)/2 ≤ 1 - η, i.e. √(…) ≤ 1 - 2η
    have hs : Real.sqrt (1 - δ ^ 2 / μ ^ 2) ≤ 1 - 2 * η := by linarith
    have hpos : 0 ≤ 1 - δ ^ 2 / μ ^ 2 := by
      rw [sub_nonneg, div_le_one hμ]; exact hμ2.le
    have hsq : 1 - δ ^ 2 / μ ^ 2 ≤ (1 - 2 * η) ^ 2 := by
      have := Real.sq_sqrt hpos
      nlinarith [Real.sqrt_nonneg (1 - δ ^ 2 / μ ^ 2)]
    have hdiv : 4 * η * (1 - η) ≤ δ ^ 2 / μ ^ 2 := by nlinarith
    rw [le_div_iff₀ hμ] at hdiv
    linarith
  · intro hle q hq
    rw [factor_eq_zero_iff] at hq
    obtain ⟨h1, h2⟩ := hq
    have hκne : 4 * μ ^ 2 / δ ^ 2 ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hκne
    · rcases mul_eq_zero.mp h with hy | hx
      · rw [hy] at h1
        -- κ x(1-x) = 1  and κ η(1-η) ≤ 1  give  x(1-x) ≥ η(1-η)
        have hκ0 : 0 < 4 * μ ^ 2 / δ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hκne)
        have hκη : 4 * μ ^ 2 / δ ^ 2 * (η * (1 - η)) ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one hδ2]; nlinarith
        have h3 : 4 * μ ^ 2 / δ ^ 2 * ((q.re - η) * (q.re - (1 - η))) ≤ 0 := by nlinarith
        have h4 : (q.re - η) * (q.re - (1 - η)) ≤ 0 := by
          by_contra hc
          push Not at hc
          nlinarith [mul_pos hκ0 hc]
        by_contra hgt
        push Not at hgt
        nlinarith
      · linarith

/-! ## §2  Compact self-adjoint operators: eigenvalue bound ⟹ norm bound -/

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a compact self-adjoint operator, a bound on all (real, nonzero) eigenvalues bounds the
operator norm.  (Paper: `‖T_N‖ = sup_j |μ_j(N)|`, Prop. 5.3.)  Proved from Mathlib's
`spectralRadius_eq_nnnorm` and the Fredholm alternative. -/
theorem norm_le_of_eigenvalues_le (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    (hs : IsSelfAdjoint T) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ μ : ℝ, μ ≠ 0 → Module.End.HasEigenvalue (T : Module.End ℂ H) (μ : ℂ) → |μ| ≤ M) :
    ‖T‖ ≤ M := by
  have h1 : spectralRadius ℂ T ≤ ENNReal.ofReal M := by
    refine iSup₂_le fun μ hμ => ?_
    by_cases h0 : μ = 0
    · simp [h0]
    · have hev : Module.End.HasEigenvalue (T : Module.End ℂ H) μ :=
        (hc.hasEigenvalue_iff_mem_spectrum h0).mpr hμ
      have hreal : (starRingEnd ℂ) μ = μ := hs.isSymmetric.conj_eigenvalue_eq_self hev
      have hμre : ((μ.re : ℝ) : ℂ) = μ := Complex.conj_eq_iff_re.mp hreal
      have hre0 : μ.re ≠ 0 := by
        intro hz; apply h0; rw [← hμre, hz]; simp
      have hb := h μ.re hre0 (by rw [hμre]; exact hev)
      have hnorm : ‖μ‖ = |μ.re| := by
        rw [← hμre]; simp
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
      exact ENNReal.ofReal_le_ofReal (hnorm ▸ hb)
  rw [T.spectralRadius_eq_nnnorm hs] at h1
  have h2 : ((‖T‖₊ : NNReal) : ENNReal) ≤ ENNReal.ofReal M := h1
  rw [← ENNReal.ofReal_coe_nnreal] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp h2

/-! ## §3  The master estimate -/

omit [CompleteSpace H] in
/-- Paper (2.18)/(7.17): `|⟨T v, v⟩| ≤ ‖T‖ ‖v‖²`. -/
theorem abs_quadratic_form_le (T : H →L[ℂ] H) (v : H) :
    |(inner ℂ v (T v)).re| ≤ ‖T‖ * ‖v‖ ^ 2 := by
  calc |(inner ℂ v (T v)).re| ≤ ‖inner ℂ v (T v)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := by gcongr; exact T.le_opNorm v
    _ = ‖T‖ * ‖v‖ ^ 2 := by ring

end Spectral


/-! ## §4  Hypotheses R and S, and Theorems 1.1 / 1.2 -/

section FixedModulus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Hypothesis R at one modulus.**  The zeros of the spectral function `X_N` are exactly the
zeros of its factors (paper, Prop. 6.3; the infinite product itself is not formalised), so
"every zero of `X_N` has real part 1/2" is stated factor by factor, over the nonzero real
eigenvalues `μ` of `T`.  Only the complex slice `ℂ ⊂ ℍ` is quantified over; the paper's
quaternionic statement implies this one, so assuming this one is assuming *less*. -/
def HypothesisR (T : H →L[ℂ] H) (δ : ℝ) : Prop :=
  ∀ μ : ℝ, μ ≠ 0 → Module.End.HasEigenvalue (T : Module.End ℂ H) (μ : ℂ) →
    ∀ q : ℂ, factor μ δ q = 0 → q.re = 1 / 2

/-- **Zero-free half-plane at one modulus** (the assertion of Hypothesis S, with width `η`):
`X_N(q) ≠ 0` for `Re q > 1 - η`. -/
def ZeroFree (T : H →L[ℂ] H) (δ η : ℝ) : Prop :=
  ∀ μ : ℝ, μ ≠ 0 → Module.End.HasEigenvalue (T : Module.End ℂ H) (μ : ℂ) →
    ∀ q : ℂ, factor μ δ q = 0 → q.re ≤ 1 - η

omit [CompleteSpace H] in
lemma abs_eigenvalue_le_norm (T : H →L[ℂ] H) {μ : ℝ}
    (hev : Module.End.HasEigenvalue (T : Module.End ℂ H) (μ : ℂ)) : |μ| ≤ ‖T‖ := by
  obtain ⟨x, hx⟩ := hev.exists_hasEigenvector
  have hx0 : x ≠ 0 := hx.2
  have hTx : T x = (μ : ℂ) • x := hx.apply_eq_smul
  have h1 : |μ| * ‖x‖ ≤ ‖T‖ * ‖x‖ := by
    calc |μ| * ‖x‖ = ‖(μ : ℂ) • x‖ := by rw [norm_smul]; simp
      _ = ‖T x‖ := by rw [hTx]
      _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hx0)

/-- **Paper, Theorem 6.1 / eq. (2.30):  `R(N) ⟺ ‖T_N‖ ≤ δ_N`.**
Hypothesis R is *literally equivalent* to an operator-norm bound. -/
theorem hypothesisR_iff_norm_le (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    (hs : IsSelfAdjoint T) {δ : ℝ} (hδ : 0 < δ) : HypothesisR T δ ↔ ‖T‖ ≤ δ := by
  constructor
  · intro hR
    exact norm_le_of_eigenvalues_le T hc hs hδ.le fun μ hμ hev =>
      (zeros_on_critical_line_iff hδ).mp (hR μ hμ hev)
  · intro hle μ _ hev
    exact (zeros_on_critical_line_iff hδ).mpr (le_trans (abs_eigenvalue_le_norm T hev) hle)

/-- A zero-free half-plane of width `η` gives a norm bound (paper, Thm. 6.1, second part). -/
theorem norm_le_of_zeroFree (T : H →L[ℂ] H) (hc : IsCompactOperator T) (hs : IsSelfAdjoint T)
    {δ η M : ℝ} (hδ : 0 < δ) (hη0 : 0 < η) (hη : η < 1 / 2) (hM : 0 ≤ M)
    (hconv : ∀ μ : ℝ, 4 * η * (1 - η) * μ ^ 2 ≤ δ ^ 2 → |μ| ≤ M)
    (hZ : ZeroFree T δ η) : ‖T‖ ≤ M :=
  norm_le_of_eigenvalues_le T hc hs hM fun μ hμ hev =>
    hconv μ ((zero_free_halfplane_iff hδ hη0 hη).mp (hZ μ hμ hev))

omit [CompleteSpace H] in
/-- Conversely a norm bound gives the zero-free half-plane, so the two are equivalent. -/
theorem zeroFree_of_norm_le (T : H →L[ℂ] H) {δ η : ℝ} (hδ : 0 < δ) (hη0 : 0 < η)
    (hη : η < 1 / 2) (hle : 4 * η * (1 - η) * ‖T‖ ^ 2 ≤ δ ^ 2) : ZeroFree T δ η := by
  intro μ _ hev
  refine (zero_free_halfplane_iff hδ hη0 hη).mpr ?_
  have h1 : |μ| ≤ ‖T‖ := abs_eigenvalue_le_norm T hev
  have h2 : μ ^ 2 ≤ ‖T‖ ^ 2 := by
    have := sq_abs μ
    nlinarith [abs_nonneg μ, norm_nonneg T]
  have h3 : 0 ≤ 4 * η * (1 - η) := by nlinarith
  nlinarith

end FixedModulus

/-- The substitution behind eq. (2.28): with `δ² = 𝔖 L / n` and `η = h² L / (n 𝔖)`,
`4 η (1-η) μ² ≤ δ²` and `η ≤ 1/4` give `|μ| ≤ 𝔖 / (√3 h)`. -/
lemma abs_le_of_zero_free_arith {μ δ η S h L n : ℝ} (hS : 0 < S) (hh : 0 < h) (hL : 0 < L)
    (hn : 0 < n) (hδ : δ ^ 2 = S * L / n) (hη : η = h ^ 2 * L / (n * S)) (hη4 : η ≤ 1 / 4)
    (hle : 4 * η * (1 - η) * μ ^ 2 ≤ δ ^ 2) : |μ| ≤ S / (Real.sqrt 3 * h) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hη0 : 0 < η := by rw [hη]; positivity
  have h1 : 3 * η * μ ^ 2 ≤ δ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hη4) (mul_nonneg hη0.le (sq_nonneg μ))]
  have hM : 3 * η * (S / (Real.sqrt 3 * h)) ^ 2 = δ ^ 2 := by
    rw [hδ, hη, div_pow, mul_pow, h3]
    field_simp
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h4 : 3 * η * μ ^ 2 ≤ 3 * η * (S / (Real.sqrt 3 * h)) ^ 2 := by rw [hM]; exact h1
  exact le_of_mul_le_mul_left h4 (by positivity)

section Asymptotic

/-- The paper's scale `δ_N = √(𝔖(N)/N) (log N)^{3/2}`, written as `√(𝔖(N) (log N)³ / N)`. -/
def delta (S : ℕ → ℝ) (N : ℕ) : ℝ := Real.sqrt (S N * Real.log N ^ 3 / N)

/-- The width `η_N = h(N)² (log N)³ / (N 𝔖(N))` of Hypothesis S, eq. (1.7). -/
def eta (S h : ℕ → ℝ) (N : ℕ) : ℝ := h N ^ 2 * Real.log N ^ 3 / (N * S N)

lemma log_natCast_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.log (N : ℝ) :=
  Real.log_pos (by exact_mod_cast hN)

lemma delta_sq {S : ℕ → ℝ} (hS : ∀ N, 1 ≤ S N) {N : ℕ} (hN : 2 ≤ N) :
    delta S N ^ 2 = S N * Real.log N ^ 3 / N := by
  have h1 := log_natCast_pos hN
  have h2 : (0 : ℝ) < S N := lt_of_lt_of_le one_pos (hS N)
  exact Real.sq_sqrt (by positivity)

lemma delta_pos {S : ℕ → ℝ} (hS : ∀ N, 1 ≤ S N) {N : ℕ} (hN : 2 ≤ N) : 0 < delta S N := by
  have h1 := log_natCast_pos hN
  have h2 : (0 : ℝ) < S N := lt_of_lt_of_le one_pos (hS N)
  have h3 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact Real.sqrt_pos.mpr (by positivity)

variable (H : ℕ → Type) [∀ N, NormedAddCommGroup (H N)] [∀ N, InnerProductSpace ℂ (H N)]
  [∀ N, CompleteSpace (H N)]

/-- **The analytic package of the paper — ASSUMED, not verified here.**

For every even `N ≥ N₀` satisfying `GRH N`, §§3–7 of the paper claim to construct a compact
self-adjoint operator `T N` on a Hilbert space `H N` and a vector `v N` such that

* `‖v N‖² ≤ Q` with `Q` independent of `N`                          (Prop. 7.4),
* `c·𝔖(N) − G(N) = ⟨T_N v_N, v_N⟩`                                  (Thm. 7.1),
* `𝔖(N) ≥ 1`                                                         (Lemma 4.3).

`GRH : ℕ → Prop` is an opaque placeholder for the paper's "GRH(N)". -/
structure AnalyticInput (GRH : ℕ → Prop) (G S : ℕ → ℝ) (c Q : ℝ) (N₀ : ℕ)
    (T : ∀ N, H N →L[ℂ] H N) (v : ∀ N, H N) : Prop where
  c_pos : 0 < c
  Q_nonneg : 0 ≤ Q
  S_ge_one : ∀ N, 1 ≤ S N
  compact : ∀ N, N₀ ≤ N → Even N → GRH N → IsCompactOperator (T N)
  selfAdjoint : ∀ N, N₀ ≤ N → Even N → GRH N → IsSelfAdjoint (T N)
  norm_v : ∀ N, N₀ ≤ N → Even N → GRH N → ‖v N‖ ^ 2 ≤ Q
  identity : ∀ N, N₀ ≤ N → Even N → GRH N →
    c * S N - G N = (inner ℂ (v N) (T N (v N))).re

variable {H}
variable {GRH : ℕ → Prop} {G S : ℕ → ℝ} {c Q : ℝ} {N₀ : ℕ}
  {T : ∀ N, H N →L[ℂ] H N} {v : ∀ N, H N}

/-- Master estimate at modulus `N`:  `|G(N) − c𝔖(N)| ≤ Q · M` whenever `‖T_N‖ ≤ M`. -/
lemma error_le_of_norm_le (hA : AnalyticInput H GRH G S c Q N₀ T v) {N : ℕ} (hN : N₀ ≤ N)
    (hev : Even N) (hg : GRH N) {M : ℝ} (hM : ‖T N‖ ≤ M) : |G N - c * S N| ≤ Q * M := by
  have hid := hA.identity N hN hev hg
  have hv := hA.norm_v N hN hev hg
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hM
  calc |G N - c * S N| = |c * S N - G N| := abs_sub_comm _ _
    _ = |(inner ℂ (v N) (T N (v N))).re| := by rw [hid]
    _ ≤ ‖T N‖ * ‖v N‖ ^ 2 := abs_quadratic_form_le (T N) (v N)
    _ ≤ M * Q := mul_le_mul hM hv (by positivity) hM0
    _ = Q * M := mul_comm _ _

/-- **Theorem 1.2 of the paper** (from the analytic package + Hypothesis R):
`|G(N) − c_φ 𝔖(N)| ≤ Q · δ_N` for all even `N ≥ max(N₀, 2)`. -/
theorem theorem_1_2 (hA : AnalyticInput H GRH G S c Q N₀ T v)
    (hGRH : ∀ N, N₀ ≤ N → Even N → GRH N)
    (hR : ∀ N, N₀ ≤ N → Even N → GRH N → HypothesisR (T N) (delta S N)) :
    ∀ N, N₀ ≤ N → 2 ≤ N → Even N → |G N - c * S N| ≤ Q * delta S N := by
  intro N hN h2 hev
  have hg := hGRH N hN hev
  have hδ := delta_pos hA.S_ge_one h2
  exact error_le_of_norm_le hA hN hev hg
    ((hypothesisR_iff_norm_le (T N) (hA.compact N hN hev hg) (hA.selfAdjoint N hN hev hg) hδ).mp
      (hR N hN hev hg))

/-- **Theorem 1.1 of the paper** (from the analytic package + Hypothesis S with function `h`):
`|G(N) − c_φ 𝔖(N)| ≤ Q · 𝔖(N) / (√3 h(N))` whenever `h(N) > 0` and `η_N ≤ 1/4`. -/
theorem theorem_1_1 (hA : AnalyticInput H GRH G S c Q N₀ T v)
    (hGRH : ∀ N, N₀ ≤ N → Even N → GRH N) (h : ℕ → ℝ)
    (hS : ∀ N, N₀ ≤ N → Even N → GRH N → ZeroFree (T N) (delta S N) (eta S h N)) :
    ∀ N, N₀ ≤ N → 2 ≤ N → Even N → 0 < h N → eta S h N ≤ 1 / 4 →
      |G N - c * S N| ≤ Q * (S N / (Real.sqrt 3 * h N)) := by
  intro N hN h2 hev hh hη4
  have hg := hGRH N hN hev
  have hδ := delta_pos hA.S_ge_one h2
  have hlog := log_natCast_pos h2
  have hSpos : (0 : ℝ) < S N := lt_of_lt_of_le one_pos (hA.S_ge_one N)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hη0 : 0 < eta S h N := by unfold eta; positivity
  refine error_le_of_norm_le hA hN hev hg ?_
  refine norm_le_of_zeroFree (T N) (hA.compact N hN hev hg) (hA.selfAdjoint N hN hev hg)
    hδ hη0 (by linarith) (by positivity) (fun μ hμ => ?_) (hS N hN hev hg)
  exact abs_le_of_zero_free_arith hSpos hh (pow_pos hlog 3) hNpos
    (delta_sq hA.S_ge_one h2) rfl hη4 hμ

lemma tendsto_log_cube_div_nat :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 3 / (N : ℝ)) atTop (𝓝 0) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero
  have := h.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using this

/-- Under Hypothesis R the main term wins: `G(N) ≥ c_φ 𝔖(N) / 2` for all large even `N`. -/
theorem G_lower_bound_of_R (hA : AnalyticInput H GRH G S c Q N₀ T v)
    (hGRH : ∀ N, N₀ ≤ N → Even N → GRH N)
    (hR : ∀ N, N₀ ≤ N → Even N → GRH N → HypothesisR (T N) (delta S N)) :
    ∃ N₁, ∀ N, N₁ ≤ N → Even N → c * S N / 2 ≤ G N := by
  have hc := hA.c_pos
  have hε : (0 : ℝ) < c ^ 2 / (4 * (Q ^ 2 + 1)) := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_order.1 tendsto_log_cube_div_nat).2 _ hε)
  refine ⟨max (max N₀ 2) N₂, fun N hN hev => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have h2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hL := hN₂ N (le_trans (le_max_right _ _) hN)
  have herr := theorem_1_2 hA hGRH hR N hN0 h2 hev
  have hS1 := hA.S_ge_one N
  have hδ0 := (delta_pos hA.S_ge_one h2).le
  have hδ2 := delta_sq hA.S_ge_one h2
  have hlog := log_natCast_pos h2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL0 : 0 ≤ Real.log (N : ℝ) ^ 3 / (N : ℝ) := by positivity
  -- (Q δ)² ≤ (c 𝔖 / 2)²
  have hQε : Q ^ 2 * (c ^ 2 / (4 * (Q ^ 2 + 1))) ≤ c ^ 2 / 4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg c, sq_nonneg Q, mul_nonneg (sq_nonneg Q) (sq_nonneg c)]
  have hQL : Q ^ 2 * (Real.log (N : ℝ) ^ 3 / (N : ℝ)) ≤ c ^ 2 / 4 :=
    le_trans (mul_le_mul_of_nonneg_left hL.le (sq_nonneg Q)) hQε
  have hsq : (Q * delta S N) ^ 2 ≤ (c * S N / 2) ^ 2 := by
    have e1 : (Q * delta S N) ^ 2 = S N * (Q ^ 2 * (Real.log (N : ℝ) ^ 3 / (N : ℝ))) := by
      rw [mul_pow, hδ2]; ring
    rw [e1]
    have : S N * (Q ^ 2 * (Real.log (N : ℝ) ^ 3 / (N : ℝ))) ≤ S N * (c ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hQL (by linarith)
    nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hS1)]
  have hQδ : Q * delta S N ≤ c * S N / 2 :=
    le_trans (le_abs_self _) (abs_le_of_sq_le_sq hsq (by positivity))
  have := abs_le.mp herr
  linarith [this.1]

/-- Under Hypothesis S (with `h → ∞` and admissible widths) the main term wins as well. -/
theorem G_lower_bound_of_S (hA : AnalyticInput H GRH G S c Q N₀ T v)
    (hGRH : ∀ N, N₀ ≤ N → Even N → GRH N) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (hadm : ∀ᶠ N in atTop, eta S h N ≤ 1 / 4)
    (hS : ∀ N, N₀ ≤ N → Even N → GRH N → ZeroFree (T N) (delta S N) (eta S h N)) :
    ∃ N₁, ∀ N, N₁ ≤ N → Even N → c * S N / 2 ≤ G N := by
  have hc := hA.c_pos
  have hQ := hA.Q_nonneg
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hadm.and (hh.eventually_ge_atTop (2 * Q / c + 1)))
  refine ⟨max (max N₀ 2) N₂, fun N hN hev => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have h2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  obtain ⟨hη4, hhN⟩ := hN₂ N (le_trans (le_max_right _ _) hN)
  have hhpos : 0 < h N := lt_of_lt_of_le (by positivity) hhN
  have herr := theorem_1_1 hA hGRH h hS N hN0 h2 hev hhpos hη4
  have hS1 := hA.S_ge_one N
  have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h2Q : 2 * Q ≤ c * h N := by
    have : 2 * Q / c ≤ h N := by linarith
    rw [div_le_iff₀ hc] at this
    linarith
  have hbound : Q * (S N / (Real.sqrt 3 * h N)) ≤ c * S N / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have e1 : Q * S N ≤ c * h N / 2 * S N := by nlinarith
    have e2 : c * h N / 2 * S N ≤ c * h N / 2 * S N * Real.sqrt 3 := by
      have : 0 ≤ c * h N / 2 * S N := by positivity
      nlinarith
    linarith
  have := abs_le.mp herr
  linarith [this.1]

end Asymptotic


/-! ## §5  From the weighted correlation to prime pairs -/

section PrimePairs

open scoped ArithmeticFunction.vonMangoldt

/-- The paper's normalised weighted Goldbach correlation, eq. (1.3):
`G(N) = N⁻¹ ∑_{n+m=N, (nm,N)=1} Λ(n) Λ(m) φ(n/N) φ(m/N)`. -/
def Gcorr (φ : ℝ → ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.range (N + 1),
    if Nat.Coprime (n * (N - n)) N then
      Λ n * Λ (N - n) * φ ((n : ℝ) / N) * φ (((N - n : ℕ) : ℝ) / N)
    else 0

/-- Proper prime powers `p^k ≤ N`, `k ≥ 2`. -/
def properPP (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun n => IsPrimePow n ∧ ¬ n.Prime

lemma card_properPP_le (N : ℕ) :
    (properPP N).card ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  have hsub : properPP N ⊆
      ((Finset.range (Nat.sqrt N + 1)) ×ˢ (Finset.range (Nat.log 2 N + 1))).image
        (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
    intro n hn
    simp only [properPP, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hpp, hnp⟩ := hn
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk
      exact hnp (hpk ▸ hp)
    have hle : p ^ k ≤ N := by omega
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    refine ⟨p, k, ⟨?_, ?_⟩, hpk⟩
    · have hpp2 : p * p ≤ N := by
        calc p * p = p ^ 2 := by ring
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
          _ ≤ N := hle
      exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hpp2)
    · have h2k : 2 ^ k ≤ N := le_trans (Nat.pow_le_pow_left hp.two_le k) hle
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) h2k)
  calc (properPP N).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ((Finset.range (Nat.sqrt N + 1)) ×ˢ (Finset.range (Nat.log 2 N + 1))).card :=
        Finset.card_image_le
    _ = (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by simp

/-- If `N` is not a sum of two primes, the correlation is carried by proper prime powers. -/
lemma Gcorr_le_of_no_prime_pair (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) (hno : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) :
    Gcorr φ N ≤ 2 * ((properPP N).card : ℝ) * Real.log N ^ 2 / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  -- pointwise bound on each term
  have hterm : ∀ n ∈ Finset.range (N + 1),
      (if Nat.Coprime (n * (N - n)) N then
        Λ n * Λ (N - n) * φ ((n : ℝ) / N) * φ (((N - n : ℕ) : ℝ) / N) else 0)
      ≤ (if n ∈ properPP N then Real.log N ^ 2 else 0)
        + (if N - n ∈ properPP N then Real.log N ^ 2 else 0) := by
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hrhs : (0 : ℝ) ≤ (if n ∈ properPP N then Real.log N ^ 2 else 0)
        + (if N - n ∈ properPP N then Real.log N ^ 2 else 0) := by
      apply add_nonneg <;> split_ifs <;> positivity
    split_ifs with hcop h1 h2 h2
    all_goals
      -- remaining goals: coprime case; bound the product
      have hΛ1 : Λ n ≤ Real.log N := by
        by_cases hn0 : n = 0
        · simp [hn0, hL0]
        · exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by exact_mod_cast hnN))
      have hΛ2 : Λ (N - n) ≤ Real.log N := by
        by_cases hn0 : N - n = 0
        · simp [hn0, hL0]
        · exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0)
              (by exact_mod_cast Nat.sub_le N n))
      have hprod : Λ n * Λ (N - n) * φ ((n : ℝ) / N) * φ (((N - n : ℕ) : ℝ) / N)
          ≤ Real.log N ^ 2 := by
        have a1 : Λ n * Λ (N - n) ≤ Real.log N * Real.log N :=
          mul_le_mul hΛ1 hΛ2 ArithmeticFunction.vonMangoldt_nonneg hL0
        have a0 : 0 ≤ Λ n * Λ (N - n) :=
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
        have a2 : Λ n * Λ (N - n) * φ ((n : ℝ) / N) ≤ Real.log N * Real.log N * 1 :=
          mul_le_mul a1 (hφ1 _) (hφ0 _) (by positivity)
        have a3 : 0 ≤ Λ n * Λ (N - n) * φ ((n : ℝ) / N) := mul_nonneg a0 (hφ0 _)
        calc Λ n * Λ (N - n) * φ ((n : ℝ) / N) * φ (((N - n : ℕ) : ℝ) / N)
            ≤ Real.log N * Real.log N * 1 * 1 := mul_le_mul a2 (hφ1 _) (hφ0 _) (by positivity)
          _ = Real.log N ^ 2 := by ring
      first
        | (have hsq : 0 ≤ Real.log (N : ℝ) ^ 2 := by positivity
           linarith)
        | skip
    -- the only case left: coprime, n ∉ properPP, N - n ∉ properPP
    · by_cases hz : Λ n * Λ (N - n) = 0
      · simp [hz]
      · exfalso
        have hn1 : Λ n ≠ 0 := fun h0 => hz (by rw [h0, zero_mul])
        have hn2 : Λ (N - n) ≠ 0 := fun h0 => hz (by rw [h0, mul_zero])
        have hp1 : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn1
        have hp2 : IsPrimePow (N - n) := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn2
        have hpr1 : n.Prime := by
          by_contra hnp
          exact h1 (by
            unfold properPP
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp1, hnp⟩)
        have hpr2 : (N - n).Prime := by
          by_contra hnp
          exact h2 (by
            unfold properPP
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp2, hnp⟩)
        exact hno ⟨n, N - n, hpr1, hpr2, by omega⟩
  -- sum the pointwise bounds
  have hsum1 : ∑ n ∈ Finset.range (N + 1), (if n ∈ properPP N then Real.log (N : ℝ) ^ 2 else 0)
      ≤ ((properPP N).card : ℝ) * Real.log N ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).2)
  have hsum2 : ∑ n ∈ Finset.range (N + 1),
      (if N - n ∈ properPP N then Real.log (N : ℝ) ^ 2 else 0)
      ≤ ((properPP N).card : ℝ) * Real.log N ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hinj : ((Finset.range (N + 1)).filter fun n => N - n ∈ properPP N).card
        ≤ (properPP N).card := by
      apply Finset.card_le_card_of_injOn (fun n => N - n)
      · intro n hn
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
      · intro a ha b hb hab
        have ha' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
        have hb' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
        simp only at hab
        omega
    exact_mod_cast hinj
  unfold Gcorr
  calc (1 / (N : ℝ)) * ∑ n ∈ Finset.range (N + 1), _
      ≤ (1 / (N : ℝ)) * (((properPP N).card : ℝ) * Real.log N ^ 2
          + ((properPP N).card : ℝ) * Real.log N ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc _ ≤ ∑ n ∈ Finset.range (N + 1),
              ((if n ∈ properPP N then Real.log (N : ℝ) ^ 2 else 0)
                + (if N - n ∈ properPP N then Real.log (N : ℝ) ^ 2 else 0)) :=
              Finset.sum_le_sum hterm
          _ = _ := Finset.sum_add_distrib
          _ ≤ _ := add_le_add hsum1 hsum2
    _ = 2 * ((properPP N).card : ℝ) * Real.log N ^ 2 / N := by ring

/-- The proper-prime-power contribution is `≤ 128 (log √N)³ / √N`. -/
lemma pp_bound_le {N : ℕ} (hN : 2 ≤ N) :
    2 * ((properPP N).card : ℝ) * Real.log N ^ 2 / N
      ≤ 128 * (Real.log (Real.sqrt N) ^ 3 / Real.sqrt N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set s := Real.sqrt (N : ℝ) with hs
  set l := Real.log (N : ℝ) with hl
  have hs2 : s ^ 2 = N := Real.sq_sqrt hNpos.le
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2 : Real.log 2 ≤ l := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlhalf : 1 / 2 < l := lt_of_lt_of_le hlog2 hl2
  -- Nat.sqrt N ≤ s
  have h1 : ((Nat.sqrt N : ℕ) : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  -- Nat.log 2 N ≤ 2 l
  have h2 : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * l := by
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at this
    have hk0 : (0 : ℝ) ≤ (Nat.log 2 N : ℕ) := Nat.cast_nonneg _
    nlinarith
  have hcard : ((properPP N).card : ℝ) ≤ 8 * s * l := by
    have hc : ((properPP N).card : ℝ) ≤ ((Nat.sqrt N : ℕ) + 1 : ℝ) * ((Nat.log 2 N : ℕ) + 1 : ℝ) := by
      exact_mod_cast card_properPP_le N
    have hk0 : (0 : ℝ) ≤ (Nat.log 2 N : ℕ) := Nat.cast_nonneg _
    have hq0 : (0 : ℝ) ≤ (Nat.sqrt N : ℕ) := Nat.cast_nonneg _
    have e1 : ((Nat.sqrt N : ℕ) + 1 : ℝ) ≤ 2 * s := by linarith
    have e2 : ((Nat.log 2 N : ℕ) + 1 : ℝ) ≤ 4 * l := by linarith
    calc ((properPP N).card : ℝ) ≤ _ := hc
      _ ≤ (2 * s) * (4 * l) := mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 8 * s * l := by ring
  have hl0 : 0 ≤ l := by linarith
  have hspos : 0 < s := by linarith
  rw [Real.log_sqrt hNpos.le, div_le_iff₀ hNpos]
  have e3 : 128 * ((l / 2) ^ 3 / s) * (N : ℝ) = 16 * l ^ 3 * s := by
    rw [← hs2]; field_simp; ring
  rw [e3]
  have : 2 * ((properPP N).card : ℝ) * l ^ 2 ≤ 2 * (8 * s * l) * l ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  nlinarith

lemma tendsto_pp_bound :
    Tendsto (fun N : ℕ => 128 * (Real.log (Real.sqrt N) ^ 3 / Real.sqrt N)) atTop (𝓝 0) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).tendsto_div_nhds_zero
  have h2 := (h.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 128
  simpa [Function.comp_def] using h2

/-- **Removal of proper prime powers** (paper, §2.5.3): if `G(N) ≥ κ > 0` for all large even
`N`, then every sufficiently large even `N` is a sum of two primes. -/
theorem goldbach_of_Gcorr_lower_bound (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    {κ : ℝ} (hκ : 0 < κ) (hG : ∃ N₁, ∀ N, N₁ ≤ N → Even N → κ ≤ Gcorr φ N) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨N₁, hN₁⟩ := hG
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp ((tendsto_order.1 tendsto_pp_bound).2 κ hκ)
  refine ⟨max (max N₁ 2) N₃, fun N hN hev => ?_⟩
  have h1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have h2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have h3 := hN₃ N (le_trans (le_max_right _ _) hN)
  by_contra hno
  have hle := Gcorr_le_of_no_prime_pair φ hφ0 hφ1 (by omega : 1 ≤ N) hno
  have := hN₁ N h1 hev
  have := pp_bound_le h2
  linarith

end PrimePairs

/-! ## Final statements: analytic package + spectral hypothesis ⟹ Goldbach for large even N -/

section Final

variable {H : ℕ → Type} [∀ N, NormedAddCommGroup (H N)] [∀ N, InnerProductSpace ℂ (H N)]
  [∀ N, CompleteSpace (H N)]
  {GRH : ℕ → Prop} {S : ℕ → ℝ} {c Q : ℝ} {N₀ : ℕ}
  {T : ∀ N, H N →L[ℂ] H N} {v : ∀ N, H N}

/-- **Conditional Goldbach under Hypothesis R.**  Assuming the paper's analytic package for the
weighted correlation `Gcorr φ` (which the paper derives from GRH), GRH(N) for all large even `N`,
and Hypothesis R, every sufficiently large even integer is a sum of two primes. -/
theorem goldbach_of_hypothesis_R (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hA : AnalyticInput H GRH (Gcorr φ) S c Q N₀ T v)
    (hGRH : ∀ N, N₀ ≤ N → Even N → GRH N)
    (hR : ∀ N, N₀ ≤ N → Even N → GRH N → HypothesisR (T N) (delta S N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨N₁, hN₁⟩ := G_lower_bound_of_R hA hGRH hR
  refine goldbach_of_Gcorr_lower_bound φ hφ0 hφ1 (κ := c / 2) (half_pos hA.c_pos)
    ⟨N₁, fun N hN hev => ?_⟩
  have h1 := hN₁ N hN hev
  have h2 := hA.S_ge_one N
  nlinarith [hA.c_pos]

/-- **Conditional Goldbach under Hypothesis S.** -/
theorem goldbach_of_hypothesis_S (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hA : AnalyticInput H GRH (Gcorr φ) S c Q N₀ T v)
    (hGRH : ∀ N, N₀ ≤ N → Even N → GRH N) (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (hadm : ∀ᶠ N in atTop, eta S h N ≤ 1 / 4)
    (hS : ∀ N, N₀ ≤ N → Even N → GRH N → ZeroFree (T N) (delta S N) (eta S h N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨N₁, hN₁⟩ := G_lower_bound_of_S hA hGRH h hh hadm hS
  refine goldbach_of_Gcorr_lower_bound φ hφ0 hφ1 (κ := c / 2) (half_pos hA.c_pos)
    ⟨N₁, fun N hN hev => ?_⟩
  have h1 := hN₁ N hN hev
  have h2 := hA.S_ge_one N
  nlinarith [hA.c_pos]

end Final

end GoldbachConditional

/-! ## Axiom audit: each line should list only `propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms GoldbachConditional.hypothesisR_iff_norm_le
#print axioms GoldbachConditional.theorem_1_1
#print axioms GoldbachConditional.theorem_1_2
#print axioms GoldbachConditional.goldbach_of_hypothesis_R
#print axioms GoldbachConditional.goldbach_of_hypothesis_S

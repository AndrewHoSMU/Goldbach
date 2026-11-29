import Mathlib

/-!
# Lemma 4.2 (Gamma factorization of `K⁻`) and eq. (2.12)

With `r = 1/2 - s`, `t = 1/2 - z`, `w = s + z` (so `r + t + w = 1`):

* `sin_add_sin_sub_sin` : the trigonometric identity
  `sin πr + sin πt - sin πw = 4 sin(πr/2) sin(πt/2) cos(πw/2)`.
* `Kminus_eq` : `K⁻(s,z) = 2^(1-w) Γ(w) cos(πw/2) X₁(s) X₁(z)`, provided none of `r, t, w` is a
  non-positive integer.
* `zeta_mul_Kminus_eq` : eq. (2.12).

`Complex.Gamma` is total in Mathlib (value `0` at the poles), so the hypotheses that
`r, t, w ∉ {0, -1, -2, …}` are genuinely needed.  The `_of_re` versions specialise to the paper's
initial Beta domain `0 < Re s, Re z < 1/2`.
-/

namespace GoldbachConditional

noncomputable section

open Complex
open scoped Real

/-- The Beta function written as a Gamma quotient. -/
def betaC (a b : ℂ) : ℂ := Gamma a * Gamma b / Gamma (a + b)

/-- `X₁(s) = Γ((3/2 - s)/2) / Γ((3/2 + s)/2)`. -/
def X1 (s : ℂ) : ℂ := Gamma ((3 / 2 - s) / 2) / Gamma ((3 / 2 + s) / 2)

/-- `K⁻(s,z) = B(1/2 - s, s + z) + B(1/2 - z, s + z) - B(1/2 - s, 1/2 - z)`. -/
def Kminus (s z : ℂ) : ℂ :=
  betaC (1 / 2 - s) (s + z) + betaC (1 / 2 - z) (s + z) - betaC (1 / 2 - s) (1 / 2 - z)

/-! ### Target 1: the trigonometric identity -/

/-- Auxiliary form: `sin 2a + sin 2b - sin (2a + 2b) = 4 sin a sin b sin (a + b)`. -/
theorem sin_two_mul_add_sin_two_mul_sub (a b : ℂ) :
    sin (2 * a) + sin (2 * b) - sin (2 * a + 2 * b) = 4 * sin a * sin b * sin (a + b) := by
  simp only [Complex.sin_add, Complex.sin_two_mul, Complex.cos_two_mul]
  linear_combination (-4 * sin a * cos a) * Complex.sin_sq_add_cos_sq b
    + (-4 * sin b * cos b) * Complex.sin_sq_add_cos_sq a

/-- For `r + t + w = 1`:
`sin (π r) + sin (π t) - sin (π w) = 4 sin (π r / 2) sin (π t / 2) cos (π w / 2)`. -/
theorem sin_add_sin_sub_sin (r t w : ℂ) (h : r + t + w = 1) :
    sin (π * r) + sin (π * t) - sin (π * w)
      = 4 * sin (π * r / 2) * sin (π * t / 2) * cos (π * w / 2) := by
  have hw : w = 1 - r - t := by linear_combination h
  subst hw
  have e1 : (π : ℂ) * r = 2 * (π * r / 2) := by ring
  have e2 : (π : ℂ) * t = 2 * (π * t / 2) := by ring
  have e3 : (π : ℂ) * (1 - r - t) = π - (2 * (π * r / 2) + 2 * (π * t / 2)) := by ring
  have e4 : (π : ℂ) * (1 - r - t) / 2 = π / 2 - (π * r / 2 + π * t / 2) := by ring
  have key := sin_two_mul_add_sin_two_mul_sub (π * r / 2) (π * t / 2)
  rw [e4, Complex.cos_pi_div_two_sub, ← key, e3, Complex.sin_pi_sub, ← e1, ← e2]

/-! ### Reflection and duplication consequences -/

/-- Reflection formula in the form `1/Γ(1-u) = Γ(u) sin(πu) / π`, valid whenever `u` is not a
non-positive integer (also at positive integers, where both sides vanish). -/
theorem inv_Gamma_one_sub_eq (u : ℂ) (hu : ∀ n : ℕ, u ≠ -n) :
    (Gamma (1 - u))⁻¹ = Gamma u * sin (π * u) / π := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG : Gamma u ≠ 0 := Complex.Gamma_ne_zero hu
  have hrefl := Complex.Gamma_mul_Gamma_one_sub u
  by_cases hsin : sin (π * u) = 0
  · rw [hsin, div_zero] at hrefl
    have h0 : Gamma (1 - u) = 0 := by
      rcases mul_eq_zero.mp hrefl with h | h
      · exact absurd h hG
      · exact h
    rw [h0, hsin]
    simp
  · have hG1 : Gamma (1 - u) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hrefl
      exact (div_ne_zero hpi hsin) hrefl.symm
    rw [eq_div_iff hsin] at hrefl
    apply inv_eq_of_mul_eq_one_right
    calc Gamma (1 - u) * (Gamma u * sin (π * u) / π)
        = (Gamma u * Gamma (1 - u) * sin (π * u)) / π := by ring
      _ = 1 := by rw [hrefl, div_self hpi]

/-- Each Beta term via reflection: if `a + b = 1 - c` and `c` is not a non-positive integer then
`B(a,b) = Γ(a) Γ(b) Γ(c) sin(πc) / π`. -/
theorem betaC_eq (a b c : ℂ) (habc : a + b + c = 1) (hc : ∀ n : ℕ, c ≠ -n) :
    betaC a b = Gamma a * Gamma b * (Gamma c * sin (π * c) / π) := by
  have hab : a + b = 1 - c := by linear_combination habc
  rw [betaC, hab, div_eq_mul_inv, inv_Gamma_one_sub_eq c hc]

/-- `X₁(s) = 2^(1-r) Γ(r) sin(πr/2) √π / π` with `r = 1/2 - s`, provided `r` is not a non-positive
integer. -/
theorem X1_eq (s : ℂ) (hr : ∀ n : ℕ, 1 / 2 - s ≠ -n) :
    X1 s = (2 : ℂ) ^ (1 - (1 / 2 - s)) * Gamma (1 / 2 - s) * sin (π * (1 / 2 - s) / 2)
      * ((√π : ℝ) : ℂ) / π := by
  have hr2 : ∀ n : ℕ, (1 / 2 - s) / 2 ≠ -n := by
    intro n h
    apply hr (2 * n)
    push_cast
    linear_combination 2 * h
  have e1 : (3 / 2 + s) / 2 = 1 - (1 / 2 - s) / 2 := by ring
  have e2 : (3 / 2 - s) / 2 = (1 / 2 - s) / 2 + 1 / 2 := by ring
  have e3 : (π : ℂ) * ((1 / 2 - s) / 2) = π * (1 / 2 - s) / 2 := by ring
  have hdup := Complex.Gamma_mul_Gamma_add_half ((1 / 2 - s) / 2)
  have e4 : 2 * ((1 / 2 - s) / 2) = 1 / 2 - s := by ring
  rw [e4] at hdup
  rw [X1, e1, e2, div_eq_mul_inv, inv_Gamma_one_sub_eq _ hr2, e3]
  linear_combination (sin (π * (1 / 2 - s) / 2) / π) * hdup

/-! ### Target 2: the Gamma factorization (Lemma 4.2) -/

/-- **Lemma 4.2 (Gamma factorization).**  With `w = s + z`,
`K⁻(s,z) = 2^(1-w) Γ(w) cos(πw/2) X₁(s) X₁(z)`,
provided none of `1/2 - s`, `1/2 - z`, `s + z` is a non-positive integer. -/
theorem Kminus_eq (s z : ℂ) (hr : ∀ n : ℕ, 1 / 2 - s ≠ -n) (ht : ∀ n : ℕ, 1 / 2 - z ≠ -n)
    (hw : ∀ n : ℕ, s + z ≠ -n) :
    Kminus s z
      = (2 : ℂ) ^ (1 - (s + z)) * Gamma (s + z) * cos (π * (s + z) / 2) * X1 s * X1 z := by
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt : (((√π : ℝ) : ℂ)) * ((√π : ℝ) : ℂ) = π := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsum : (1 / 2 - s) + (1 / 2 - z) + (s + z) = 1 := by ring
  have htrig := sin_add_sin_sub_sin (1 / 2 - s) (1 / 2 - z) (s + z) hsum
  have h2 : (2 : ℂ) ^ (1 - (s + z)) * (2 : ℂ) ^ (1 - (1 / 2 - s)) * (2 : ℂ) ^ (1 - (1 / 2 - z))
      = 4 := by
    rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]
    have : 1 - (s + z) + (1 - (1 / 2 - s)) + (1 - (1 / 2 - z)) = ((2 : ℕ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.cpow_natCast]
    norm_num
  rw [Kminus, betaC_eq (1 / 2 - s) (s + z) (1 / 2 - z) (by ring) ht,
    betaC_eq (1 / 2 - z) (s + z) (1 / 2 - s) (by ring) hr,
    betaC_eq (1 / 2 - s) (1 / 2 - z) (s + z) (by ring) hw, X1_eq s hr, X1_eq z ht]
  -- Abbreviate the transcendental atoms.
  generalize Gamma (1 / 2 - s) = Gr at *
  generalize Gamma (1 / 2 - z) = Gt at *
  generalize Gamma (s + z) = Gw at *
  generalize sin (π * (1 / 2 - s)) = Sr at *
  generalize sin (π * (1 / 2 - z)) = St at *
  generalize sin (π * (s + z)) = Sw at *
  generalize sin (π * (1 / 2 - s) / 2) = sr at *
  generalize sin (π * (1 / 2 - z) / 2) = st at *
  generalize cos (π * (s + z) / 2) = cw at *
  generalize (2 : ℂ) ^ (1 - (s + z)) = pw at *
  generalize (2 : ℂ) ^ (1 - (1 / 2 - s)) = pr at *
  generalize (2 : ℂ) ^ (1 - (1 / 2 - z)) = pt at *
  generalize ((√π : ℝ) : ℂ) = q at *
  field_simp
  linear_combination (Gr * Gt * Gw * π) * htrig - (Gr * Gt * Gw * cw * sr * st * π) * h2
    - (Gr * Gt * Gw * cw * sr * st * pw * pr * pt) * hsqrt

/-- Non-positive integers have non-positive real part. -/
theorem ne_neg_natCast_of_re_pos {u : ℂ} (hu : 0 < u.re) (n : ℕ) : u ≠ -n := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.natCast_re] at h'
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- **Lemma 4.2 on the initial Beta domain** `0 < Re s < 1/2`, `0 < Re z < 1/2`. -/
theorem Kminus_eq_of_re (s z : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1 / 2) (hz0 : 0 < z.re)
    (hz1 : z.re < 1 / 2) :
    Kminus s z
      = (2 : ℂ) ^ (1 - (s + z)) * Gamma (s + z) * cos (π * (s + z) / 2) * X1 s * X1 z := by
  refine Kminus_eq s z (ne_neg_natCast_of_re_pos ?_) (ne_neg_natCast_of_re_pos ?_)
    (ne_neg_natCast_of_re_pos ?_)
  · simp; linarith
  · simp; linarith
  · simp; linarith

/-! ### Target 3: eq. (2.12) -/

/-- **Eq. (2.12).**  For real `N > 0` and `w = s + z ≠ 1`, with none of `1/2 - s`, `1/2 - z`, `s + z`
a non-positive integer,
`N^(-w) ζ(w) K⁻(s,z) = (π/N)^w ζ(1-w) X₁(s) X₁(z)`. -/
theorem zeta_mul_Kminus_eq (s z : ℂ) (N : ℝ) (hN : 0 < N) (hr : ∀ n : ℕ, 1 / 2 - s ≠ -n)
    (ht : ∀ n : ℕ, 1 / 2 - z ≠ -n) (hw : ∀ n : ℕ, s + z ≠ -n) (hw1 : s + z ≠ 1) :
    (N : ℂ) ^ (-(s + z)) * riemannZeta (s + z) * Kminus s z
      = ((π : ℂ) / N) ^ (s + z) * riemannZeta (1 - (s + z)) * X1 s * X1 z := by
  have hN0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  have hpiN : (0 : ℝ) ≤ π / N := (div_pos Real.pi_pos hN).le
  -- `π ^ w = (π / N) ^ w * N ^ w`
  have hpow1 : (π : ℂ) ^ (s + z) = ((π : ℂ) / N) ^ (s + z) * (N : ℂ) ^ (s + z) := by
    have h := Complex.mul_cpow_ofReal_nonneg hpiN hN.le (s + z)
    have e : ((π / N : ℝ) : ℂ) * (N : ℂ) = π := by
      push_cast; field_simp
    rw [e] at h
    rw [h]
    push_cast
    rfl
  -- `(2π) ^ w = 2 ^ w * π ^ w`
  have hpow2 : (2 * (π : ℂ)) ^ (s + z) = (2 : ℂ) ^ (s + z) * (π : ℂ) ^ (s + z) := by
    have h := Complex.mul_cpow_ofReal_nonneg (zero_le_two) Real.pi_pos.le (s + z)
    simpa using h
  have h2w : (2 : ℂ) ^ (s + z) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp
  have hNw : (N : ℂ) ^ (s + z) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hN0]
  have hpiNw : ((π : ℂ) / N) ^ (s + z) ≠ 0 := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hN0, hpi]
  have h21 : (2 : ℂ) ^ (1 - (s + z)) = 2 / (2 : ℂ) ^ (s + z) := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
  rw [Kminus_eq s z hr ht hw, riemannZeta_one_sub hw hw1, Complex.cpow_neg, Complex.cpow_neg,
    hpow2, hpow1, h21]
  field_simp

/-- **Eq. (2.12) on the initial Beta domain** `0 < Re s < 1/2`, `0 < Re z < 1/2`, `N > 0`. -/
theorem zeta_mul_Kminus_eq_of_re (s z : ℂ) (N : ℝ) (hN : 0 < N) (hs0 : 0 < s.re)
    (hs1 : s.re < 1 / 2) (hz0 : 0 < z.re) (hz1 : z.re < 1 / 2) :
    (N : ℂ) ^ (-(s + z)) * riemannZeta (s + z) * Kminus s z
      = ((π : ℂ) / N) ^ (s + z) * riemannZeta (1 - (s + z)) * X1 s * X1 z := by
  refine zeta_mul_Kminus_eq s z N hN (ne_neg_natCast_of_re_pos ?_) (ne_neg_natCast_of_re_pos ?_)
    (ne_neg_natCast_of_re_pos ?_) ?_
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith

end

end GoldbachConditional

#print axioms GoldbachConditional.sin_add_sin_sub_sin
#print axioms GoldbachConditional.Kminus_eq
#print axioms GoldbachConditional.Kminus_eq_of_re
#print axioms GoldbachConditional.zeta_mul_Kminus_eq
#print axioms GoldbachConditional.zeta_mul_Kminus_eq_of_re

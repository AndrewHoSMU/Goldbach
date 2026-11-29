/-
  Li & Liu, "A conditional proof of the Goldbach conjecture", Lemma 7.2, eq. (7.11) and the last
  step of (7.12): the sampled values of the Beta-model kernel at the integers,

      C₀(k) = 0 (k ≥ 1),   J₀(k) = 0 (k ≥ 2),   J₀(1) = c_φ,   H₀(1) = −c_φ,

  and hence   ∑_{k ≥ 1} 𝔖(kN) H₀(k) = −c_φ 𝔖(N).

  Unconditional and elementary: only the support `[1/3, 2/3]` and the symmetry `φ(u) = φ(1−u)`
  of the weight are used.
-/
import BetaKernels
import SingularSeries

noncomputable section

namespace GoldbachConditional

variable {φ : ℝ → ℝ}

/-- `C₀(y) = 0` for `y > 1/3`: the two factors cannot both be nonzero. -/
theorem C0_eq_zero (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) {y : ℝ} (hy : 1 / 3 < y) :
    C0 φ y = 0 := by
  have h : ∀ u : ℝ, φ u * φ (u + y) = 0 := by
    intro u
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    have a := hsupp u h1
    have b := hsupp (u + y) h2
    linarith [a.1, b.2]
  unfold C0
  simp [h]

/-- `J₀(y) = 0` for `y > 4/3`. -/
theorem J0_eq_zero (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) {y : ℝ} (hy : 4 / 3 < y) :
    J0 φ y = 0 := by
  have h : ∀ u : ℝ, φ u * φ (y - u) = 0 := by
    intro u
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    have a := hsupp u h1
    have b := hsupp (y - u) h2
    linarith [a.2, b.2]
  unfold J0
  simp [h]

/-- `J₀(1) = c_φ`, by the symmetry `φ(1 − u) = φ(u)`. -/
theorem J0_one (hsym : ∀ u, φ (1 - u) = φ u) : J0 φ 1 = cphi φ := by
  unfold J0 cphi
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [hsym]
  ring

/-- **Eq. (7.11):** `H₀(1) = −c_φ`. -/
theorem H0_one (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (hsym : ∀ u, φ (1 - u) = φ u) :
    H0 φ 1 = -cphi φ := by
  unfold H0
  rw [C0_eq_zero hsupp (by norm_num), J0_one hsym]
  ring

/-- **Eq. (7.11):** `H₀(k) = 0` for integers `k ≥ 2`. -/
theorem H0_natCast_of_two_le (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) {k : ℕ}
    (hk : 2 ≤ k) : H0 φ (k : ℝ) = 0 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold H0
  rw [C0_eq_zero hsupp (by linarith), J0_eq_zero hsupp (by linarith)]
  ring

/-- **The sampled sum in eq. (7.12):** `∑_{k ≥ 1} 𝔖(kN) H₀(k) = −c_φ 𝔖(N)`; only `k = 1`
survives.  (The sum is indexed by `k + 1`, `k : ℕ`.) -/
theorem tsum_singularSeries_H0 (hsupp : ∀ u, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3)
    (hsym : ∀ u, φ (1 - u) = φ u) (N : ℕ) :
    ∑' k : ℕ, singularSeries ((k + 1) * N) * H0 φ ((k + 1 : ℕ) : ℝ) =
      -(cphi φ * singularSeries N) := by
  rw [tsum_eq_single 0]
  · simp only [zero_add, one_mul, Nat.cast_one]
    rw [H0_one hsupp hsym]
    ring
  · intro k hk
    rw [H0_natCast_of_two_le hsupp (by omega : 2 ≤ k + 1), mul_zero]

end GoldbachConditional

#print axioms GoldbachConditional.H0_one
#print axioms GoldbachConditional.H0_natCast_of_two_le
#print axioms GoldbachConditional.tsum_singularSeries_H0

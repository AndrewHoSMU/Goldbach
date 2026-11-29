/-
  Li & Liu, "A conditional proof of the Goldbach conjecture", §7.1.2, eq. (7.4):
  the convolutions that encode the two positive difference families and the negative sum family.
-/
import Mathlib

noncomputable section

namespace GoldbachConditional

/-- `c_φ = ∫₀¹ φ(u)² du`, eq. (1.4). -/
def cphi (φ : ℝ → ℝ) : ℝ := ∫ u in (0 : ℝ)..1, φ u ^ 2

/-- `C₀(y) = ∫₀^∞ φ(u) φ(u + y) du` (a difference family), eq. (7.4). -/
def C0 (φ : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), φ u * φ (u + y)

/-- `J₀(y) = ∫₀^y φ(u) φ(y − u) du` (the sum family), eq. (7.4). -/
def J0 (φ : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u in (0 : ℝ)..y, φ u * φ (y - u)

/-- `H₀(y) = 2 C₀(y) − J₀(y)`: two difference families with sign `+`, the sum family with
sign `−`, eq. (7.4). -/
def H0 (φ : ℝ → ℝ) (y : ℝ) : ℝ := 2 * C0 φ y - J0 φ y

end GoldbachConditional

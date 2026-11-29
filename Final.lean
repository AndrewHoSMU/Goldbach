/-
  End-to-end statements with the concrete weight `stdWeight` (`StdWeight.lean`), and an interface
  to GRH in its machine-verified form.

  Two chains end here.

  * The GRH-free chain (`PairForm.lean`, `StdWeight.lean`): `goldbach_of_pairForm_le_stdWeight`
    assumes nothing but one inequality about prime pairs per `N`.  Nothing in this file is needed
    for it.
  * The paper-faithful chain (`Sections3to7.lean`, `OneSided.lean`, `Sharp.lean`): GRH, the
    unformalised analysis `RemainingAnalysis`, and a spectral hypothesis on the paper's operator
    `T_N`.  This file specialises those theorems to `stdWeight` and replaces the GRH hypothesis by
    the statement that has been machine-verified elsewhere.

  GRH for Dirichlet `L`-functions was announced as a Lean theorem in November 2026 (Alpöge–Claude).
  As reported by its independent checkers (A. Sutherland, `LFunction_eq_zero_re`), the statement is
  `∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
  DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2` (Lean v4.33.1, Mathlib v4.33.1).  That
  development uses a different toolchain and cannot be imported here, so the statement is recorded
  as a `def` and shown to be literally `∀ N, GRHmod N`; nothing is assumed.
-/
import Sections3to7
import StdWeight
import OneSided
import Sharp

open Filter Topology

noncomputable section

namespace GoldbachConditional

/-! ## Interface to GRH as a theorem -/

/-- GRH for all Dirichlet `L`-functions, in the shape of the November 2026 Lean statement
`LFunction_eq_zero_re`. -/
def GRHDirichletAll : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- The verified statement is this project's `GRHmod` for every modulus. -/
theorem GRHmod_of_GRHDirichletAll (h : GRHDirichletAll) (N : ℕ) : GRHmod N := by
  intro _ χ s h1 h2 h3
  exact h N χ s h1 h2 h3

section Final

variable {H : ℕ → Type} [∀ N, NormedAddCommGroup (H N)] [∀ N, InnerProductSpace ℂ (H N)]
  [∀ N, CompleteSpace (H N)]
  {σ Q : ℝ} {N₀ : ℕ} {T : ∀ N, H N →L[ℂ] H N} {v : ∀ N, H N}

/-- The paper's analytic package for the concrete weight. -/
theorem analyticInput_stdWeight (hσ : 0 < σ) (hQ : 0 ≤ Q)
    (hR : RemainingAnalysis H stdWeight σ Q N₀ T v) :
    AnalyticInput H GRHmod (Gcorr stdWeight) singularSeries (cphi stdWeight) Q (max N₀ 3) T v :=
  analyticInput_of_remaining stdWeight_contDiff stdWeight_supp stdWeight_symm hσ
    cphi_stdWeight_pos hQ hR

/-- **Paper-faithful chain, Hypothesis S, concrete weight.** -/
theorem goldbach_of_remaining_S_stdWeight (hσ : 0 < σ) (hQ : 0 ≤ Q)
    (hR : RemainingAnalysis H stdWeight σ Q N₀ T v)
    (hGRH : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (hadm : ∀ᶠ N in atTop, eta singularSeries h N ≤ 1 / 4)
    (hS : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N →
      ZeroFree (T N) (delta singularSeries N) (eta singularSeries h N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  goldbach_of_remaining_S stdWeight_contDiff stdWeight_supp stdWeight_symm stdWeight_nonneg
    stdWeight_le_one hσ cphi_stdWeight_pos hQ hR hGRH h hh hadm hS

/-- **Paper-faithful chain, Hypothesis R, concrete weight.** -/
theorem goldbach_of_remaining_R_stdWeight (hσ : 0 < σ) (hQ : 0 ≤ Q)
    (hR : RemainingAnalysis H stdWeight σ Q N₀ T v)
    (hGRH : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N)
    (hRz : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N →
      HypothesisR (T N) (delta singularSeries N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  goldbach_of_remaining_R stdWeight_contDiff stdWeight_supp stdWeight_symm stdWeight_nonneg
    stdWeight_le_one hσ cphi_stdWeight_pos hQ hR hGRH hRz

/-- **Hypothesis S with a constant `h₀ ≥ 2Q/c_φ + 1`** (fixed relative zero-free width,
`Sharp.lean`), concrete weight. -/
theorem goldbach_of_remaining_S_const_stdWeight (hσ : 0 < σ) (hQ : 0 ≤ Q)
    (hR : RemainingAnalysis H stdWeight σ Q N₀ T v)
    (hGRH : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N)
    (h₀ : ℝ) (hh : 2 * Q / cphi stdWeight + 1 ≤ h₀)
    (hadm : ∀ᶠ N in atTop, eta singularSeries (fun _ => h₀) N ≤ 1 / 4)
    (hS : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N →
      ZeroFree (T N) (delta singularSeries N) (eta singularSeries (fun _ => h₀) N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  goldbach_of_hypothesis_S_const stdWeight stdWeight_nonneg stdWeight_le_one
    (analyticInput_stdWeight hσ hQ hR) hGRH h₀ hh hadm hS

/-- **The weakest spectral hypothesis in the paper's operator language** (`OneSided.lean`):
no eigenvalue of `T_N` exceeds `κ 𝔖(N)`, for one `κ` with `κ Q < c_φ`; concrete weight. -/
theorem goldbach_of_remaining_positiveSpectrumBound_stdWeight (hσ : 0 < σ) (hQ : 0 ≤ Q)
    (hR : RemainingAnalysis H stdWeight σ Q N₀ T v)
    (hGRH : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ * Q < cphi stdWeight)
    (hP : ∀ N, max N₀ 3 ≤ N → Even N → GRHmod N →
      PositiveSpectrumBound (T N) (κ * singularSeries N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  goldbach_of_positiveSpectrumBound stdWeight stdWeight_nonneg stdWeight_le_one
    (analyticInput_stdWeight hσ hQ hR) hGRH hκ0 hκ hP

/-! ### With GRH in its verified shape -/

/-- **End-to-end statement.**  Given GRH (in its proved shape), the unformalised analysis of the
paper for `stdWeight`, and a one-sided constant-factor spectral bound for all large even `N`,
every sufficiently large even integer is a sum of two primes. -/
theorem goldbach_of_GRH_positiveSpectrumBound_stdWeight (hσ : 0 < σ) (hQ : 0 ≤ Q)
    (hR : RemainingAnalysis H stdWeight σ Q N₀ T v) (hGRH : GRHDirichletAll)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ * Q < cphi stdWeight)
    (hP : ∀ N, max N₀ 3 ≤ N → Even N → PositiveSpectrumBound (T N) (κ * singularSeries N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  goldbach_of_remaining_positiveSpectrumBound_stdWeight hσ hQ hR
    (fun N _ _ => GRHmod_of_GRHDirichletAll hGRH N) hκ0 hκ (fun N hN hev _ => hP N hN hev)

/-- The same with the paper's Hypothesis S. -/
theorem goldbach_of_GRH_S_stdWeight (hσ : 0 < σ) (hQ : 0 ≤ Q)
    (hR : RemainingAnalysis H stdWeight σ Q N₀ T v) (hGRH : GRHDirichletAll)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (hadm : ∀ᶠ N in atTop, eta singularSeries h N ≤ 1 / 4)
    (hS : ∀ N, max N₀ 3 ≤ N → Even N →
      ZeroFree (T N) (delta singularSeries N) (eta singularSeries h N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  goldbach_of_remaining_S_stdWeight hσ hQ hR (fun N _ _ => GRHmod_of_GRHDirichletAll hGRH N)
    h hh hadm (fun N hN hev _ => hS N hN hev)

end Final

end GoldbachConditional

/-! ## Axiom audit: each line should list only `propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms GoldbachConditional.GRHmod_of_GRHDirichletAll
#print axioms GoldbachConditional.goldbach_of_remaining_S_stdWeight
#print axioms GoldbachConditional.goldbach_of_remaining_R_stdWeight
#print axioms GoldbachConditional.goldbach_of_remaining_S_const_stdWeight
#print axioms GoldbachConditional.goldbach_of_remaining_positiveSpectrumBound_stdWeight
#print axioms GoldbachConditional.goldbach_of_GRH_positiveSpectrumBound_stdWeight
#print axioms GoldbachConditional.goldbach_of_GRH_S_stdWeight

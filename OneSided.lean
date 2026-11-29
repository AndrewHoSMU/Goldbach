/-
  A one-sided form of the paper's spectral hypotheses.

  The paper bounds the Goldbach error through `|⟨T_N v_N, v_N⟩| ≤ ‖T_N‖ ‖v_N‖²` and asks for
  `‖T_N‖ = o(𝔖(N))` (Hypothesis S) or `‖T_N‖ ≤ δ_N` (Hypothesis R).  For the existence of Goldbach
  representations much less is used:

    * only the sign `c_φ 𝔖(N) − G(N) = ⟨T_N v_N, v_N⟩ < c_φ 𝔖(N)` matters, so only the *positive*
      eigenvalues of `T_N` have to be bounded (the negative ones make `G(N)` larger);
    * a bound by a small *constant* multiple of `𝔖(N)` suffices; no `o(1)` is needed.

  This file proves the one-sided dictionary for compact self-adjoint operators and the resulting
  form of the conditional theorem.
-/
import GoldbachConditional

open Filter Topology

noncomputable section

namespace GoldbachConditional

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **One-sided spectral bound** at one modulus: no eigenvalue of `T` exceeds `M`. -/
def PositiveSpectrumBound (T : H →L[ℂ] H) (M : ℝ) : Prop :=
  ∀ μ : ℝ, Module.End.HasEigenvalue (T : Module.End ℂ H) (μ : ℂ) → μ ≤ M

/-- Auxiliary step for `re_inner_le_of_eigenvalues_le`: for a compact self-adjoint operator `T`
whose eigenvalues are all `≤ M` (with `M ≥ 0`), the shifted operator `T + ‖T‖` has norm at most
`M + ‖T‖`.  The shifted operator is self-adjoint, so its norm is its spectral radius; its spectrum
is the spectrum of `T` translated by `‖T‖`; and a nonzero point of the spectrum of `T` is a real
eigenvalue `ν` with `-‖T‖ ≤ ν ≤ M`. -/
theorem norm_shift_le_of_eigenvalues_le (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    (hs : IsSelfAdjoint T) {M : ℝ} (hM : 0 ≤ M) (h : PositiveSpectrumBound T M) :
    ‖T + algebraMap ℂ (H →L[ℂ] H) ((‖T‖ : ℝ) : ℂ)‖ ≤ M + ‖T‖ := by
  have ha0 : 0 ≤ ‖T‖ := norm_nonneg T
  have hs' : IsSelfAdjoint (T + algebraMap ℂ (H →L[ℂ] H) ((‖T‖ : ℝ) : ℂ)) :=
    hs.add (IsSelfAdjoint.algebraMap _ (Complex.conj_ofReal ‖T‖))
  -- every point of the spectrum of the shifted operator has modulus `≤ M + ‖T‖`
  have hsp : ∀ μ ∈ spectrum ℂ (T + algebraMap ℂ (H →L[ℂ] H) ((‖T‖ : ℝ) : ℂ)),
      ‖μ‖ ≤ M + ‖T‖ := by
    intro μ hμ
    -- write `μ = ν + ‖T‖` with `ν` in the spectrum of `T`
    obtain ⟨ν, rfl⟩ : ∃ ν : ℂ, μ = ν + ((‖T‖ : ℝ) : ℂ) :=
      ⟨μ - ((‖T‖ : ℝ) : ℂ), (sub_add_cancel _ _).symm⟩
    have hν : ν ∈ spectrum ℂ T := by
      rw [add_comm T] at hμ
      exact spectrum.add_mem_add_iff.mp hμ
    by_cases h0 : ν = 0
    · rw [h0, zero_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0]
      linarith
    · -- a nonzero point of the spectrum of the compact operator `T` is a (real) eigenvalue
      have hev : Module.End.HasEigenvalue (T : Module.End ℂ H) ν :=
        (hc.hasEigenvalue_iff_mem_spectrum h0).mpr hν
      have hνre : ((ν.re : ℝ) : ℂ) = ν :=
        Complex.conj_eq_iff_re.mp (hs.isSymmetric.conj_eigenvalue_eq_self hev)
      rw [← hνre] at hev ⊢
      have hup : ν.re ≤ M := h _ hev
      have hlow : -‖T‖ ≤ ν.re := (abs_le.mp (abs_eigenvalue_le_norm T hev)).1
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
  -- the norm of a self-adjoint operator is its spectral radius
  have h1 : spectralRadius ℂ (T + algebraMap ℂ (H →L[ℂ] H) ((‖T‖ : ℝ) : ℂ))
      ≤ ENNReal.ofReal (M + ‖T‖) := by
    refine iSup₂_le fun μ hμ => ?_
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
    exact ENNReal.ofReal_le_ofReal (hsp μ hμ)
  rw [ContinuousLinearMap.spectralRadius_eq_nnnorm _ hs'] at h1
  have h2 : ((‖T + algebraMap ℂ (H →L[ℂ] H) ((‖T‖ : ℝ) : ℂ)‖₊ : NNReal) : ENNReal)
      ≤ ENNReal.ofReal (M + ‖T‖) := h1
  rw [← ENNReal.ofReal_coe_nnreal] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h2

/-- For a compact self-adjoint operator, an upper bound `M ≥ 0` for all eigenvalues bounds the
quadratic form from above: `Re ⟨x, T x⟩ ≤ M ‖x‖²`. -/
theorem re_inner_le_of_eigenvalues_le (T : H →L[ℂ] H) (hc : IsCompactOperator T)
    (hs : IsSelfAdjoint T) {M : ℝ} (hM : 0 ≤ M) (h : PositiveSpectrumBound T M) (x : H) :
    (inner ℂ x (T x)).re ≤ M * ‖x‖ ^ 2 := by
  -- `Re ⟨x, (T + ‖T‖) x⟩ ≤ ‖T + ‖T‖‖ ‖x‖² ≤ (M + ‖T‖) ‖x‖²`
  have h1 : (inner ℂ x ((T + algebraMap ℂ (H →L[ℂ] H) ((‖T‖ : ℝ) : ℂ)) x)).re
      ≤ (M + ‖T‖) * ‖x‖ ^ 2 :=
    calc (inner ℂ x ((T + algebraMap ℂ (H →L[ℂ] H) ((‖T‖ : ℝ) : ℂ)) x)).re
        ≤ |(inner ℂ x ((T + algebraMap ℂ (H →L[ℂ] H) ((‖T‖ : ℝ) : ℂ)) x)).re| := le_abs_self _
      _ ≤ ‖T + algebraMap ℂ (H →L[ℂ] H) ((‖T‖ : ℝ) : ℂ)‖ * ‖x‖ ^ 2 :=
          abs_quadratic_form_le _ x
      _ ≤ (M + ‖T‖) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (norm_shift_le_of_eigenvalues_le T hc hs hM h) (by positivity)
  -- `Re ⟨x, (T + ‖T‖) x⟩ = Re ⟨x, T x⟩ + ‖T‖ ‖x‖²`
  have h2 : (inner ℂ x ((T + algebraMap ℂ (H →L[ℂ] H) ((‖T‖ : ℝ) : ℂ)) x)).re
      = (inner ℂ x (T x)).re + ‖T‖ * ‖x‖ ^ 2 := by
    have hxx : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.algebraMap_apply, inner_add_right,
      inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, hxx]
  rw [h2] at h1
  linarith

omit [CompleteSpace H] in
/-- A two-sided norm bound implies the one-sided spectral bound. -/
theorem positiveSpectrumBound_of_norm_le (T : H →L[ℂ] H) {M : ℝ} (h : ‖T‖ ≤ M) :
    PositiveSpectrumBound T M := by
  intro μ hev
  exact le_trans (le_abs_self μ) (le_trans (abs_eigenvalue_le_norm T hev) h)

end Spectral

section Asymptotic

variable {H : ℕ → Type} [∀ N, NormedAddCommGroup (H N)] [∀ N, InnerProductSpace ℂ (H N)]
  [∀ N, CompleteSpace (H N)]
  {GRH : ℕ → Prop} {G S : ℕ → ℝ} {c Q : ℝ} {N₀ : ℕ}
  {T : ∀ N, H N →L[ℂ] H N} {v : ∀ N, H N}

/-- From the paper's analytic package and a one-sided spectral bound `μ ≤ κ 𝔖(N)` for the
eigenvalues of `T_N`:  `G(N) ≥ (c − κ Q) 𝔖(N)`. -/
theorem G_lower_bound_of_positiveSpectrumBound (hA : AnalyticInput H GRH G S c Q N₀ T v)
    (hGRH : ∀ N, N₀ ≤ N → Even N → GRH N) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hP : ∀ N, N₀ ≤ N → Even N → GRH N → PositiveSpectrumBound (T N) (κ * S N)) :
    ∀ N, N₀ ≤ N → Even N → (c - κ * Q) * S N ≤ G N := by
  intro N hN hev
  have hg := hGRH N hN hev
  have hS1 := hA.S_ge_one N
  have hM : 0 ≤ κ * S N := mul_nonneg hκ0 (by linarith)
  have hid := hA.identity N hN hev hg
  have hv := hA.norm_v N hN hev hg
  -- `c 𝔖(N) − G(N) = Re ⟨v, T v⟩ ≤ κ 𝔖(N) ‖v‖² ≤ κ 𝔖(N) Q`
  have hre : (inner ℂ (v N) (T N (v N))).re ≤ κ * S N * ‖v N‖ ^ 2 :=
    re_inner_le_of_eigenvalues_le (T N) (hA.compact N hN hev hg) (hA.selfAdjoint N hN hev hg)
      hM (hP N hN hev hg) (v N)
  have h1 : κ * S N * ‖v N‖ ^ 2 ≤ κ * S N * Q := mul_le_mul_of_nonneg_left hv hM
  have h2 : (c - κ * Q) * S N = c * S N - κ * S N * Q := by ring
  rw [h2]
  linarith

/-- **Conditional Goldbach under a one-sided, constant-factor spectral hypothesis**: if no
eigenvalue of `T_N` exceeds `κ 𝔖(N)`, where `κ Q < c`, then every sufficiently large even
integer is a sum of two primes. -/
theorem goldbach_of_positiveSpectrumBound (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hA : AnalyticInput H GRH (Gcorr φ) S c Q N₀ T v)
    (hGRH : ∀ N, N₀ ≤ N → Even N → GRH N) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ * Q < c)
    (hP : ∀ N, N₀ ≤ N → Even N → GRH N → PositiveSpectrumBound (T N) (κ * S N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  have hpos : 0 < c - κ * Q := sub_pos.mpr hκ
  refine goldbach_of_Gcorr_lower_bound φ hφ0 hφ1 (κ := c - κ * Q) hpos ⟨N₀, fun N hN hev => ?_⟩
  -- `Gcorr φ N ≥ (c − κ Q) 𝔖(N) ≥ c − κ Q` because `𝔖(N) ≥ 1`
  have h1 := G_lower_bound_of_positiveSpectrumBound hA hGRH hκ0 hP N hN hev
  have h2 := hA.S_ge_one N
  have h3 : (c - κ * Q) * 1 ≤ (c - κ * Q) * S N := mul_le_mul_of_nonneg_left h2 hpos.le
  linarith

end Asymptotic

end GoldbachConditional

/-! ## Axiom audit: each line should list only `propext`, `Classical.choice`, `Quot.sound`. -/
#print axioms GoldbachConditional.re_inner_le_of_eigenvalues_le
#print axioms GoldbachConditional.positiveSpectrumBound_of_norm_le
#print axioms GoldbachConditional.G_lower_bound_of_positiveSpectrumBound
#print axioms GoldbachConditional.goldbach_of_positiveSpectrumBound

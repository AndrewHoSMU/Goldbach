/-
  Two small sharpenings of the paper-faithful chain, complementing `OneSided.lean` and
  `PairForm.lean` (which contain the strongest forms: a one-sided constant-factor spectral bound
  suffices, and the whole implication to Goldbach needs neither GRH nor the analytic package).

  1. Hypothesis S with a *constant* `h`.  In the paper's own language (`ZeroFree`, `eta`, `delta`),
     the growth `h(N) → ∞` in Hypothesis S is used only through `h(N) ≥ 2Q/c_φ + 1`; a zero-free
     half-plane of fixed relative width `η_N = h₀² (log N)³ / (N 𝔖(N))` already gives
     `G(N) ≥ c_φ 𝔖(N)/2` and hence Goldbach for all large even `N`.

  2. The weight must straddle `1/2`.  A weight vanishing on `[1/2, ∞)` has `G(N) = 0` identically,
     so Lemma 3.1 collapses to `P(N) = D(N)` and the operator sees nothing.  All Goldbach
     information in the quadratic form comes from pairs `(n, N − n)` with `n < N/2 < N − n`.
-/
import Section3

open Filter Topology

noncomputable section

namespace GoldbachConditional

section Const

variable {H : ℕ → Type} [∀ N, NormedAddCommGroup (H N)] [∀ N, InnerProductSpace ℂ (H N)]
  [∀ N, CompleteSpace (H N)]
  {GRH : ℕ → Prop} {G S : ℕ → ℝ} {c Q : ℝ} {N₀ : ℕ}
  {T : ∀ N, H N →L[ℂ] H N} {v : ∀ N, H N}

/-- `G_lower_bound_of_S` with the growth condition `h → ∞` replaced by the only consequence of
it that the proof uses: `h(N) ≥ 2Q/c + 1` for all large `N`. -/
theorem G_lower_bound_of_S_eventually (hA : AnalyticInput H GRH G S c Q N₀ T v)
    (hGRH : ∀ N, N₀ ≤ N → Even N → GRH N) (h : ℕ → ℝ)
    (hh : ∀ᶠ N in atTop, 2 * Q / c + 1 ≤ h N)
    (hadm : ∀ᶠ N in atTop, eta S h N ≤ 1 / 4)
    (hS : ∀ N, N₀ ≤ N → Even N → GRH N → ZeroFree (T N) (delta S N) (eta S h N)) :
    ∃ N₁, ∀ N, N₁ ≤ N → Even N → c * S N / 2 ≤ G N := by
  have hc := hA.c_pos
  have hQ := hA.Q_nonneg
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hadm.and hh)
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

/-- **Hypothesis S with a constant `h`.**  A zero-free half-plane of fixed relative width
`η_N = h₀² (log N)³ / (N 𝔖(N))`, with any constant `h₀ ≥ 2Q/c + 1`, gives `G(N) ≥ c 𝔖(N)/2`
for all large even `N`. -/
theorem G_lower_bound_of_S_const (hA : AnalyticInput H GRH G S c Q N₀ T v)
    (hGRH : ∀ N, N₀ ≤ N → Even N → GRH N) (h₀ : ℝ) (hh : 2 * Q / c + 1 ≤ h₀)
    (hadm : ∀ᶠ N in atTop, eta S (fun _ => h₀) N ≤ 1 / 4)
    (hS : ∀ N, N₀ ≤ N → Even N → GRH N →
      ZeroFree (T N) (delta S N) (eta S (fun _ => h₀) N)) :
    ∃ N₁, ∀ N, N₁ ≤ N → Even N → c * S N / 2 ≤ G N :=
  G_lower_bound_of_S_eventually hA hGRH (fun _ => h₀) (Eventually.of_forall fun _ => hh) hadm hS

/-- **Conditional Goldbach under Hypothesis S with a constant `h₀`.** -/
theorem goldbach_of_hypothesis_S_const (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hA : AnalyticInput H GRH (Gcorr φ) S c Q N₀ T v)
    (hGRH : ∀ N, N₀ ≤ N → Even N → GRH N) (h₀ : ℝ) (hh : 2 * Q / c + 1 ≤ h₀)
    (hadm : ∀ᶠ N in atTop, eta S (fun _ => h₀) N ≤ 1 / 4)
    (hS : ∀ N, N₀ ≤ N → Even N → GRH N →
      ZeroFree (T N) (delta S N) (eta S (fun _ => h₀) N)) :
    ∃ N₂, ∀ N, N₂ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨N₁, hN₁⟩ := G_lower_bound_of_S_const hA hGRH h₀ hh hadm hS
  refine goldbach_of_Gcorr_lower_bound φ hφ0 hφ1 (κ := c / 2) (half_pos hA.c_pos)
    ⟨N₁, fun N hN hev => ?_⟩
  have h1 := hN₁ N hN hev
  have h2 := hA.S_ge_one N
  nlinarith [hA.c_pos]

end Const

/-! ## The weight must straddle `1/2` -/

/-- A weight vanishing on `[1/2, ∞)` sees no Goldbach pairs: `G(N) = 0` for every `N`. -/
theorem Gcorr_eq_zero_of_vanish_half (φ : ℝ → ℝ) (hφ : ∀ u, 1 / 2 ≤ u → φ u = 0) (N : ℕ) :
    Gcorr φ N = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Gcorr]
  unfold Gcorr
  rw [Finset.sum_eq_zero, mul_zero]
  intro n hn
  have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : (n : ℝ) / N + ((N - n : ℕ) : ℝ) / N = 1 := by
    have e : (n : ℝ) + ((N : ℝ) - n) = N := by ring
    rw [Nat.cast_sub hnN, ← add_div, e, div_self hNR.ne']
  split_ifs
  · rcases le_or_gt (1 / 2 : ℝ) ((n : ℝ) / N) with h | h
    · rw [hφ _ h]; ring
    · have : (1 / 2 : ℝ) ≤ ((N - n : ℕ) : ℝ) / N := by linarith
      rw [hφ _ this]; ring
  · rfl

/-- For such a weight the odd-character moment equals the diagonal: `P(N) = D(N)`
(Lemma 3.1 with `G(N) = 0`). -/
theorem Pmom_eq_Dmom_of_vanish_half (φ : ℝ → ℝ) (hφ : ∀ u, 1 / 2 ≤ u → φ u = 0) {N : ℕ}
    (hN : 2 < N) : Pmom φ N = Dmom φ N := by
  have := finite_projection φ hN
  rw [Gcorr_eq_zero_of_vanish_half φ hφ N] at this
  linarith

end GoldbachConditional

#print axioms GoldbachConditional.G_lower_bound_of_S_const
#print axioms GoldbachConditional.goldbach_of_hypothesis_S_const
#print axioms GoldbachConditional.Gcorr_eq_zero_of_vanish_half
#print axioms GoldbachConditional.Pmom_eq_Dmom_of_vanish_half

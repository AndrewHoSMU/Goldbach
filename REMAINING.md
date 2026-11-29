# What remains before Goldbach follows, assuming GRH

> **Update after merging the parallel sessions (29 November 2026).** `HYPOTHESES.md` and
> `PairForm.lean`, written in parallel, change Layer 2 below: the five analytic statements of
> `RemainingAnalysis` are **no longer needed for the implication to Goldbach**. `goldbach_of_pairForm_le`
> proves, with no GRH and no analytic hypothesis, that one elementary inequality per `N` (the
> real-variable form of the quadratic form at the Goldbach vector) implies Goldbach for all large
> even `N`. Those statements are needed only to identify that inequality with the paper's Hypothesis S
> (Proposition A of `HYPOTHESES.md`). Layer 3 is unchanged in substance: the inequality is equivalent
> to `G(N) ≥ ε 𝔖(N)`, a lower bound for the Goldbach count itself. `HYPOTHESES.md` also certifies, by
> interval arithmetic, that Hypothesis R fails at eight individual moduli.
>
> **Update, later on 29 November 2026** (see `REPORT.md` for details and sources):
> * GRH for all Dirichlet `L`-functions is reported as a kernel-checked Lean theorem (Alpöge–Claude, 20–27 Nov 2026),
>   with the verified statement `LFunction_eq_zero_re` identical in shape to this project's `GRHmod N`
>   (`Final.lean`: `GRHDirichletAll`, `GRHmod_of_GRHDirichletAll`). Layer 1 item 2 is therefore a toolchain-porting
>   task, not a mathematical one.
> * Layer 1 item 1 is done: `StdWeight.lean` constructs `stdWeight` with all six properties (and `c_φ ≥ 1/6`),
>   and `Final.lean` specialises the paper-faithful theorems to it.
> * Hypothesis S can be weakened to a one-sided *constant-factor* bound (`OneSided.lean`), to a fixed zero-free
>   width in the paper's own language (`Sharp.lean`), and to the window `[N/3, 2N/3]` and a single test
>   function (`PairForm.lean`). It cannot be weakened below the Goldbach statement itself (`REPORT.md` §3).
> * Layer 2 (the five fields of `RemainingAnalysis`) is unchanged.

Status as of 29 November 2026. This note assumes GRH(N) for every sufficiently large even `N`
and asks what else must be established, by this route, before every even integer is a sum of two
primes. It complements `README.md` §6–8.

The build was re-verified on 29 November 2026: Lean `v4.30.0`, Mathlib `v4.30.0`, `lake build`
passed all 8,498 jobs, every `#print axioms` line lists only `propext`, `Classical.choice`,
`Quot.sound`, and the sources contain no `sorry`, `axiom`, `opaque` or `native_decide`.

What remains falls into three layers of very different character.

---

## Layer 1. Bookkeeping: routine, but not done

Gaps between the Lean theorems and a statement about every even number.

1. **A concrete weight.** The theorems quantify over any `φ` that is smooth, supported in
   `[1/3, 2/3]`, symmetric under `u ↦ 1 − u`, with `0 ≤ φ ≤ 1` and `c_φ = ∫ φ² > 0`. No such `φ`
   is constructed. Mathlib's smooth bump functions (`ContDiffBump`) make this a short exercise.

2. **Matching the GRH formulation.** The project's `GRHmod N` (in `Sections3to7.lean`) says: every
   Dirichlet `L`-function modulo `N`, imprimitive ones included, has no zero with
   `0 < Re s < 1` off `Re s = 1/2`. Whatever form of GRH is assumed or imported must be shown to
   imply this. Imprimitive characters add only zeros on `Re s = 0`, so this is an easy but
   necessary lemma.

3. **Explicit thresholds.** Every conclusion is "for all sufficiently large even `N`". The full
   conjecture needs a numerical `N₂` and a check below it. Already explicit or easily made so:
   - the constant `Q` bounding `‖v_N‖²` (paper (2.38): `Q ≤ (e²/2π) ∫ |Φ(u) − uΦ′(u)|² du/u`);
   - the prime-power removal bound `128 (log √N)³ / √N < c_φ 𝔖(N)/2`;
   - the paper's standing requirement `N > e¹⁰ ≈ 22026` for the strip geometry.

   Not available: the threshold `N₀` inside Hypothesis S itself (see Layer 3).

4. **The finite range.** Below whatever `N₂` emerges, Goldbach is known by computation up to
   `4 · 10¹⁸` (Oliveira e Silva, Herzog, Pardi, 2014). If `N₂` exceeds that, more computation is
   needed. A fully formal proof would need that computation certified in Lean, a separate large
   project.

---

## Layer 2. The paper's analysis: claimed proved, not machine-checked

This is the structure `RemainingAnalysis` in `Sections3to7.lean`. Each field is a theorem of the
paper that the Lean development takes as a hypothesis. Note that the operator `T` and the vector
`v` are *free variables* in Lean: a verification must first construct the actual Hardy space
`H²(S_N)`, the operator `T_N` and the vector `v_N`, and then prove the five statements about them.

| Field | Paper | What a proof needs | Mathlib `v4.30.0` support |
|---|---|---|---|
| `contour_shift` | Lemma 7.1 / 3.5 | Under GRH(N), move the character integral from `Re s = 1` down to `0 < σ ≤ 1/9`. Needs the Hadamard product, zero counting (Lemma 3.3), growth bounds for `L′/L` on fixed strips (Lemma 3.4), and the Mellin decay rate (7.1) uniform on compact `σ` ranges so that horizontal segments vanish. | None of the `L`-function growth theory exists. (`MellinDecay.lean` proves integrability on vertical lines, not the `(1+|t|)^{-6}` rate.) |
| `beta_contour_shift` | Lemma 7.2, eqs (7.7)–(7.12) | Unconditional. The Beta–Mellin relation (7.8) from Euler's integrals (7.7) and Fubini; decay (7.9) of `H̃₀`; continuation of the density series `𝒮_N` to `Re w > 0` with the bound (4.6); growth of `ζ` in the critical strip; removability of the pole at `w = 1` via `H̃₀(1) = 0` (proved: `integral_H0`); shift to `Re w = 3/2`; termwise inversion. | `riemannZeta` and its functional equation exist; strip growth bounds and Euler-summation estimates do not. |
| `compact`, `selfAdjoint` | Lemma 5.2, Prop 5.3 | The Hardy space of a strip with its Fourier–Laplace representation and boundary traces; the Hilbert–Schmidt kernel bound (5.5), which itself uses Lemma 3.4, the `ζ` strip bound and Stirling for `𝒳₁`; the restriction argument from `L²(Γ_N)` to the trace subspace. | No `H²` of a strip, no Paley–Wiener on a strip. `IsCompactOperator` and `IsSelfAdjoint` exist; Hilbert–Schmidt theory is thin. |
| `norm_v` | Prop 7.4 | The Riesz vector of the Mellin functional `ℓ_N`, the exact norm formula (7.15), and uniformity of `Q` in `N` (uses `N^{2α_N} = e²`). | Riesz representation exists; the Fourier–Laplace calculation does not. |
| `quadratic_form` | Prop 5.4, Thm 7.1 | The reproducing kernel of the strip (the cosecant formula (5.6)), a Bochner integral of evaluation vectors, and the identity (7.17) recovering the residual integral (7.13). | Reproducing-kernel Hilbert spaces are not developed. |

Two further cautions:

- **A human second reading.** No error was found in §§3–7, but the operator construction in
  §5 and §7 is where a normalization slip (strip boundaries, the factor `1 + s`, arc-length
  measure) would hide. The Appendix A dependence on the strip parameter `c` shows how sensitive
  Hypothesis R's constant is to such conventions.
- **Untested definitions.** `PNker`, `DNker`, `KNker`, `mellinPair`, `GRHmod` were transcribed
  from the paper and never exercised by a proof. A misstatement cannot make the final theorem
  false, but it could make a field of `RemainingAnalysis` unprovable as written.

All of this is finite, well-specified work: a serious formalization effort, but nothing in it is
mathematically uncertain. A rough order of attack is in `README.md` §8.

---

## Layer 3. The one item that is not a verification task: Hypothesis S

With GRH granted and Layer 2 checked, the whole conjecture rests on one statement. For a function
`h(N) → ∞` chosen in advance, and all sufficiently large even `N`,

```
‖T_N‖ ≤ 𝔖(N) / (2 h(N) √(1 − η_N)),        η_N = h(N)² (log N)³ / (N 𝔖(N)) ≤ 1/4.
```

(Paper, Theorem 6.1 and eq. (2.28); Lean: `ZeroFree (T N) (delta 𝔖 N) (eta 𝔖 h N)`, which
`norm_le_of_zeroFree` converts to the norm bound.)

In arithmetic terms (README §4.1, §7): for every pair of test weights at every scale, the weighted
count of prime pairs `(n, m)` with `n ≡ ±m (mod N)` differs from the Hardy–Littlewood model by
`o(𝔖(N))`. This is strictly stronger than Goldbach:

- the Goldbach error `c_φ 𝔖(N) − G(N)` is *one* quadratic form `⟨T_N v_N, v_N⟩` of `T_N`;
- other test vectors encode the Hardy–Littlewood asymptotic for prime pairs with difference `N`,
  uniformly in `N`;
- GRH does not help: the paper's own Theorem 6.2 gives only `‖T_N‖ ≪ (log N)²`, weaker than the
  trivial bound, and GRH locates each zero individually while S needs the joint behaviour of
  zeros across all odd characters mod `N`.

**Hypothesis R is off the table.** R is `‖T_N‖ ≤ δ_N` with constant `1`. The Rayleigh–Ritz lower
bounds in `numerics/sweep_pow2_results.txt` give `‖T_N‖/δ_N ≥ 1.18, 1.41, 0.98, 1.05, 1.18` at
`N = 2^15, …, 2^19`, so R as literally stated fails at four of five tested moduli, and the bound
at `2^15` grows as more scales are included. Theorem 1.2's route is therefore numerically dead;
only Theorem 1.1 (via S) remains, and S is consistent with the data because the bounds fall while
`𝔖(N) ≈ 1.32`.

A proof of S must also come with an explicit `N₀(h)` to feed Layer 1, item 3.

---

## Bottom line

| Item | Nature | Status |
|---|---|---|
| Deduction "GRH + analytic package + S ⟹ Goldbach for large `N`" | theorem | machine-checked (`goldbach_of_remaining_S`) |
| Concrete `φ`, GRH-formulation lemma, explicit thresholds, finite range | bookkeeping | not done; routine except the threshold inside S |
| Five fields of `RemainingAnalysis` | paper's analysis | proved on paper, not in Lean; months of formalization, no mathematical risk expected |
| Hypothesis S | open problem | the Goldbach conjecture restated as an operator-norm bound; no route known |

Granting GRH, everything except Hypothesis S is checkable in principle. Hypothesis S is not
something to verify; proving it would require new mathematics that neither the paper nor the
sessions recorded here have found.

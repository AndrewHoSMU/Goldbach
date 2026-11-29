# Attempts at a proof of Goldbach for large even N

Record of direct attempts made on 29 November 2026, by argument only: no numerical experiments.
GRH for Dirichlet L-functions is used as a theorem throughout. Notation:
`R(N) = Σ_{n+m=N} Λ(n)Λ(m)`, `𝔖(N)` the Goldbach singular series, `λ` the Liouville function,
`μ` the Möbius function, `U = 𝔖(N)·N/log²N`. The target is `R(N) ≥ εN` for a fixed `ε > 0` and all
large even `N`.

**Outcome: no proof.** Nine routes were tried. Each one stops at a statement of the same kind: a
correlation of two arithmetic functions at `n` and `N − n` for one `N`, known with enough precision
to tell the primes apart from the "parity twin" of section 3.

- Section 1: reductions that are proved.
- Section 2: route by route, the first statement that is missing and why known tools do not give it.
- Section 3: two tests that any proposed proof has to pass.
- Section 4: a further attempt, replacing the paper's operator by objects with their own structure
  (Hecke operators, a Dirichlet series, integer points on varieties). No proof either.
- Section 5: the first step on the route I had ranked most promising, reading the 2026 papers on
  Möbius correlations. It does not reach the Goldbach configuration, and the method has a ceiling.
- Section 6: sources.

How the work was done. Reductions 1.1–1.3 and 1.6–1.8 are mine. Four attempts (bilinear forms and
sieves; zeros; transfer from function fields; multiplicative functions) were delegated to
independent agents with instructions to try for a proof and report the first gap. Their results
are in section 2; where I rechecked a step I say so. Preprints from 2026 are quoted as reported by
the literature searches and have not been verified by anyone here.

---

## 1. Reductions that are proved

### 1.1 The deviation from Hardy–Littlewood is a correlation over composites

Let `0 < δ ≤ 1/6`, `D = N^{1/2−δ}`, and `Λ♭(n) = Σ_{d|n, d≤D} μ(d) log(n/d)`.

**Proposition 1 (GRH).**
`R(N) = 𝔖(N)·N + Σ_{n+m=N; n, m not prime powers} Λ♭(n) Λ♭(m) + O(N^{1−δ+ε})`.

*Proof.* Put `Λ♯ = Λ − Λ♭`. Then `R = 2 Σ Λ♭(n)Λ(N−n) − Σ Λ♭(n)Λ♭(N−n) + Σ Λ♯(n)Λ♯(N−n)`.

- `Σ Λ♭(n)Λ(N−n) = Σ_{d≤D} μ(d) Σ_{m ≡ N (d)} Λ(m) log((N−m)/d)`. For `(d,N) = 1`, GRH gives the inner
  sum as `(N/φ(d))(log(N/d) − 1) + O(√N log³N)`; for `(d,N) > 1` it is `O(log²N)`. The Dirichlet
  series `Σ_{(d,N)=1} μ(d) d^{−s}/φ(d)` equals `H_N(s)/ζ(1+s)` with `H_N(0) = 𝔖(N)`, so the main term
  is `𝔖(N)N`, with truncation error `O(N·D^{−1/2+ε})` under RH.
- `Σ Λ♭(n)Λ♭(N−n) = Σ_{d,e≤D} μ(d)μ(e) Σ_{dx+ey=N} log x log y`. For each pair the inner sum is its
  integral plus `O(log²N)`; the main term is again `𝔖(N)N` (the two-variable Dirichlet series has
  the same value `H(0,0) = 𝔖(N)`), and the total error is `O(D² log²N)`.
- `Λ♭(p) = log p` for every prime `p`, so `Λ♯` vanishes on primes; on integers that are not prime
  powers `Λ♯ = −Λ♭`. Prime powers contribute `O(N^{1/2+ε})`. ∎

So the Hardy–Littlewood asymptotic for `N` is equivalent to: the truncated divisor sum `Λ♭` has
correlation `o(N)` over pairs of composites summing to `N`. Goldbach for `N` needs that correlation
to be at least `−(1−ε)𝔖(N)N`. The trivial bound for it is of order `N log²N`.

The same decomposition in one variable (found independently by two of the agents):
`R(N) = 𝔖(N)N + T_D + O(N^{1−δ+ε})` with `T_D = Σ_{m<N/D} log m · Σ_{D<d<N/m} μ(d) Λ(N − dm)`.
Goldbach for `N` follows if every inner sum is at most `10N/(m log²N)` in absolute value (with `δ`
small): a saving of about `log²N` over the trivial bound in a Möbius-weighted sum over the
progression `N − dm`.

### 1.2 A criterion from majorants

**Proposition 2.** If `W ≥ Λ` on `[1, N]`, then
`R(N) ≥ 2 Σ_{n+m=N} W(n)Λ(m) − Σ_{n+m=N} W(n)W(m)`.

*Proof.* `(W − Λ)(n)·(W − Λ)(m) ≥ 0`. ∎

For a divisor-sum majorant of level at most `N^{1/2−ε}` both sums on the right are evaluated under
GRH, and the bound has the shape `(2M − M²)·𝔖(N)N`, where `M` is the mean value of `W`. It is
positive only if `M < 2`. A sieve majorant of the primes of level `N^θ` has `M ≥ 2/θ`, so `M ≥ 4`
at level `N^{1/2}` and `M ≥ 2` at any level. A proof along this line needs a majorant of the primes
with mean below 2 that is not a sieve weight.

The dual form: for a symmetric `b` (`b(n) = b(N−n)`), Cauchy–Schwarz gives
`R(N) ≥ 2⟨Λ, b⟩²/‖b‖² − ‖Λ‖²`, so `R(N) > 0` as soon as the squared cosine of the angle between `Λ`
and `b` exceeds `1/2`. Symmetrised divisor sums of level `N^θ` reach `θ/2`.

### 1.3 A bilinear form with Kloosterman fractions

For coprime `d, e`, the number of solutions of `dx + ey = N` in positive integers is
`N/(de) − ψ(N d̄/e) − ψ(N ē/d)`, with `ψ` the sawtooth and `d̄` the inverse of `d` modulo `e`.
With `Λ_R(n) = Σ_{d|n, d≤R} μ(d) log(R/d)`:

**Proposition 3.** `Σ_{n+m=N} Λ_R(n)Λ_R(m) = 𝔖(N)N(1+o(1)) − 2·B(R)`, where
`B(R) = Σ_{d,e≤R} μ(d)μ(e) log(R/d) log(R/e) ψ(N d̄/e)`, and the left side equals `R(N) + O(log²N)`
once `R ≥ N`.

So Goldbach for `N` is equivalent to `B(N) ≤ (½ − ε)𝔖(N)N`, and Hardy–Littlewood to `B(N) = o(N)`.
Trivially `|B(R)| ≪ R² log²R`. The Duke–Friedlander–Iwaniec bound for bilinear forms with
Kloosterman fractions saves about `R^{1/48}`, which gives `B(R) = o(N)` only for
`R ≤ N^{1/2+1/190}`.

*No power barrier, only a logarithmic one* (corrected after the second attempt of §4.1). For the
one-sided form `Σ α_d β_e ψ(N d̄/e)` with unrelated bounded coefficients,
`Σ_{d,e≤R} ψ(N d̄/e)² ≫ R^{2−o(1)}` forces values `≫ R^{3/2−o(1)}`, which would stop at `R = N^{2/3}`.
An earlier version of this paragraph stated that as a barrier for `B(R)`. It is not one: `B(R)`
has the same coefficients on both sides, so only the symmetric kernel
`ψ(N d̄/e) + ψ(N ē/d) = N/(de) − #{dx+ey=N}` matters, and for it the same argument gives only
`(NR)^{1/2}`, which is no obstacle before `R = N`. What is true: with all coefficients equal to 1
the symmetric form is in general of order `N log²N` (by Ingham's asymptotic for `Σ d(n)d(N−n)`),
which is the trivial bound. So no inequality for general coefficients saves anything at `R = N`,
and the saving needed, a power of `log N`, has to come from `μ`.

### 1.4 Where the Möbius function has to cancel

Writing `Λ = μ * log` in both variables, `R(N) = Σ_{dx+ey=N} μ(d)μ(e) log x log y`. By
Proposition 1 everything with `d ≤ N^{1/2−δ}` or `e ≤ N^{1/2−δ}` is accounted for under GRH. What
remains is `d, e > N^{1/2−δ}`, hence `x, y < N^{1/2+δ}`:

- the balanced range, both `d, e ≤ N^{1/2+δ₂}` with `δ₂` small, is covered by the
  Kloosterman-fraction bound of §1.3;
- otherwise `max(d, e) > N^{1/2+δ₂}`, and then `xy < N^{1−η}` with `η = δ₂ − δ > 0`. One fixes
  `(x, y)` and needs `Σ_{dx+ey=N, d∈I} μ(d)μ(e) ≪ (N/xy)(log N)^{−A}` with `A > 4`, for all such
  `(x, y)` and all intervals `I`. (The pair `x = y = 1`, the plain correlation
  `Σ_{d+e=N} μ(d)μ(e)`, has weight `log 1 · log 1 = 0` and does not enter; the first instances
  have `x, y ≥ 2`.)

§4.1 states this precisely as Hypothesis M. (An earlier version of this list left out the case
of one large and one balanced variable.)

### 1.5 The statement about zeros

For the smoothed count `G(N) = D(N) − P(N)` of the paper, and a primitive character `χ` mod `N`,
`P_χ = −Σ_γ Φ̃(iγ) N^{iγ} + O(N^{−1/2})` under GRH. Because the weight is supported in `[1/3, 2/3]`,
the diagonal `Σ_γ |Φ̃(iγ)|²` is given exactly by the archimedean term of the explicit formula. So
`G(N) ≥ ε` is an upper bound, by an explicit constant, for the off-diagonal sum
`Σ_{γ≠γ′} Φ̃(iγ) conj Φ̃(iγ′) N^{i(γ−γ′)}` averaged over the odd characters modulo `N`. This is the pair
correlation of the zeros of that family at the edge `α = 1` of the range where only diagonal terms
occur.

### 1.6 The deviation is one Möbius–prime correlation (after Huang–Li)

Let `M(N) = Σ_{n<N} Λ(n) μ(N−n)`, and let `𝒜(N) = Π_{p∤N} (1 − 1/(p(p−1)))` be the density of primes
`p` with `N − p` squarefree. Let `EH_μ(Q)` be the statement: for every `A`,

`Σ_{q≤Q, (q,N)=1} max_{y≤N} | Σ_{n≤y, n≡N (q)} Λ(n)μ(N−n) − φ(q)^{−1} Σ_{n≤y} Λ(n)μ(N−n) | ≪_A N/(log N)^A`.

**Proposition 4 (GRH; Huang–Li, arXiv:2005.03811, with GRH supplying their hypothesis on primes).**
If `EH_μ(√N·(log N)^B)` holds for every `B`, then
`R(N) = 𝔖(N)·(N − M(N)) + O_A(N/(log N)^A)`.
Since `|M(N)| ≤ Σ Λ(n)μ²(N−n) = (𝒜(N) + o(1))N` and `1 − 𝒜(N) ≫ 1/(log N · log log N)`, this
gives `R(N) > 0` for large `N`.

*Why the identity has this form* (my re-derivation of the main terms; the error analysis is in the
paper). Up to prime powers, `Λ(m) = −μ²(m) Σ_{d|m} μ(d) log d`. Put `m = N − n` and split at
`d ≤ α = √N/(log N)^B`.

- `d ≤ α`: one needs primes `n ≡ N (mod d)` with `N − n` squarefree. Under GRH their weighted number
  is `𝒜(N)·N·g(d)/φ(d)` with `g(d) = Π_{p|d} (1 − 1/p)/(1 − 1/(p(p−1)))`, and
  `−𝒜(N) Σ μ(d) g(d) log d/φ(d) = 𝔖(N)` (compare Euler factors: each `p ∤ N` gives
  `p(p−2)/(p−1)²`). This part is `𝔖(N)N`.
- `d > α`: for squarefree `m` and `d | m`, `μ(d) = μ(m)μ(m/d)`. With `k = m/d` the part is
  `−Σ_{k<N/α} μ(k) Σ_{n ≡ N (k), N−n > αk} Λ(n)μ(N−n) log((N−n)/k)`. `EH_μ` replaces the inner sum by
  `1/φ(k)` times the sum over all `n`, and `Σ_{k<K} μ(k) log(K/k)/φ(k) → 𝔖(N)`. This part is
  `−𝔖(N)·M(N)`.

So under GRH and `EH_μ` just beyond `√N`, the Hardy–Littlewood asymptotic for `N` is equivalent to
`M(N) = o(N)`, and Goldbach needs no bound for `M(N)` at all. Only the residue class `N` and
squarefree moduli are used. Huang and Li state `EH_μ` with a maximum over all reduced classes,
and their theorem takes levels `N^θ` for primes and `N^{1−θ}` for `EH_μ`, up to powers of `log N`;
the version here with level `√N(log N)^B` is my specialisation to GRH.

### 1.7 Dilation: averages over multiples of `N`, and why they do not localise

Let `c(M) = M^{−1} Σ_{n+m=M} λ(n)λ(m)`. Since `λ` is completely multiplicative,
`λ(pa)λ(p(N−a)) = λ(a)λ(N−a)`, which gives the exact identity

`c(N) − c(pN) = N^{−1} Σ_{m<pN} (1_{p|m} − 1/p) λ(m)λ(pN−m)`.

Under GRH the averages over multiples of `N` are known:

- with a smooth weight `w` and `K ≤ N`, `Σ_k w(k/K) R(kN)` has its Hardy–Littlewood asymptotic
  with relative error `O((log N)²/K)`: write the condition `N | n + m` with characters modulo `N`;
  the principal character gives the main term, and the other characters contribute `O(KN log²N)`
  in total, because for a smooth weight only zeros of bounded height matter. (Two independent
  derivations, mine and the checker's of §4. With a sharp cutoff Ikeda–Suriajaya have `log³`. For
  `K > N` there is a further term of size `(KN)^{3/2}/φ(N)` from the zeros of `ζ`; an earlier
  version of this item omitted the range of `K`.)
- the average of `c(pN)` over primes `p ≈ P` is `≪ (log P)^{−A}` once `P ≥ N^η` (Chowla agent;
  rechecked: on the major arcs of `Σ_p e(pNα)`, which sit at fractions with denominator `qN`, GRH
  bounds the variance of `λ` in progressions modulo `qN`; the minor arcs use Vinogradov's bound and
  Parseval);
- for a subgroup `H` of `(ℤ/N)^×` with `−1 ∉ H` and `|H| ≥ C log²N`, there are `h ∈ H` and primes
  `p, p′ < N` with `p + h p′ ≡ 0 (mod N)` (zeros agent; rechecked: only the `φ(N)/|H|` characters
  trivial on `H` occur, each with `|P_χ| ≪ √N log N`).

So GRH gives Goldbach after averaging over `(log N)^C` multiples of `N`, or over a subgroup of
multipliers of size `log²N`. With no averaging it gives nothing: by the identity above, "`1_{p|m}`
may be replaced by `1/p` on average over `p`" is the same statement as `c(N) = o(1)`.

*No inequality for general functions can do the replacement.* In the setting of consecutive values
`λ(n)λ(n+1)`, Helfgott and Radziwiłł prove such a replacement for all bounded functions. Here the
corresponding inequality is false. Take independent random signs `ε_a` for `a < N/2`, put
`h(a) = h(N−a) = ε_a`, and for a set `𝒫` of primes in `[P, 2P]`, `P ≤ √N`, let `f(pa) = h(a)` when
`p ∈ 𝒫`, `a < N` and `a` has no prime factor in `𝒫`, and `f = 0` elsewhere. Then
`Σ_{p∈𝒫} Σ_{m<pN} 1_{p|m} f(m)f(pN−m) = (1 − o(1))·|𝒫|·N`, while with high probability
`Σ_{p∈𝒫} p^{−1} Σ_{m<pN} f(m)f(pN−m) = o(|𝒫|·N)`. The reflection `a ↦ N − a` has `N/2` separate
orbits, and a function can be given the same sign on each orbit without any other correlation
changing. For shifts `a ↦ a + 1` there is one orbit, which is why the shifted problem is rigid.

### 1.8 A sieve inequality: a bounded parity imbalance on rough numbers suffices

Let `u₀ = 2 + 2e^γ = 5.562…` and `z = N^{1/u₀}`. Call an integer *rough* if all its prime factors
are `≥ z`; a rough integer below `N` has at most 5 prime factors. Let

- `𝒜 = {N − p : p < N prime}`,
- `ℬ_j = {N − n : n < N, n a product of j primes, all ≥ z}` for `j = 3, 5`,
- `Λ_𝒜`, `Λ_3`, `Λ_5` the sums of `λ` over the rough elements of `𝒜`, `ℬ_3`, `ℬ_5`.

**Proposition 5 (unconditional).**
`#{p < N : N − p prime} ≥ (0.030 − o(1))·U − ½(Λ_𝒜 − Λ_3 − Λ_5)`.

*Proof.* Let `x_j` be the number of `p < N` with `N − p` rough with exactly `j` prime factors, and
`k_j` the limit of `(log N/N)·#{n < N : n rough with j prime factors}`.

- The linear sieve with level `N^{1/2−ε}` (Bombieri–Vinogradov) gives
  `x_1 + … + x_5 ≥ (4 log(u₀/2 − 1) − o(1))·U`, and `x_1 + x_3 + x_5 = ½(x_1 + … + x_5 − Λ_𝒜)`.
- `x_j` is the number of primes in `ℬ_j`, and these are rough with an odd number of prime factors.
  So `x_j ≤ ½(S_j − Λ_j) + z`, where `S_j` is the number of rough elements of `ℬ_j`. The upper-bound
  sieve (level `N^{1/2−ε}` for products of `j` large primes) gives `S_j ≤ (4k_j + o(1))·U`.
- Hence `x_1 ≥ [2 log(u₀/2 − 1) − 2k_3 − 2k_5 − o(1)]·U − ½(Λ_𝒜 − Λ_3 − Λ_5)`.
- `k_1 = 1`, `Σ_j k_j = u₀·ω(u₀)` (Buchstab's function) and `Σ_j (−1)^j k_j = ℓ(u₀)`, where `ℓ` is the
  analogue for `λ` on rough numbers: `ℓ(u) = −1` on `(1, 2]` and `ℓ′(u) = −ℓ(u−1)/(u−1)`. So
  `2k_3 + 2k_5 = u₀ω(u₀) − ℓ(u₀) − 2`. With `ω(u₀) = e^{−γ}` up to `10^{−5}` and `log(u₀/2 − 1) = γ`,
  the bracket is `2γ − 2e^{−γ} + ℓ(u₀) = 0.0315 − 0.0011`. ∎

The values `ℓ(4) = −0.0486`, `ℓ(5) = −0.0049`, `ℓ(5.5) = −0.0013` were computed by hand from the
recursion (Simpson's rule) and not checked independently; the conclusion needs only
`|ℓ(u₀)| < 0.03`.

So Goldbach for large `N` follows from `Λ_𝒜 − Λ_3 − Λ_5 ≤ 0.05·U`. The trivial bound for the
combination is about `6U` (`|Λ_𝒜| ≤ 4U`, `|Λ_3| + |Λ_5| ≤ 4(k_3 + k_5)U ≈ 2.2U`), and the
Hardy–Littlewood prediction for it is about `−0.0005·U`. What is asked is a constant-factor saving
(about 100) in three parity-sensitive sums, with no power of `log N`. The margin is positive only
because `γ > e^{−γ}`.

---

## 2. What each route still needs

| Route | Proved part | First missing statement |
|---|---|---|
| A. The paper's operator (Hypothesis S) | form identity (Lean, `PairForm.lean`) | the bound itself; at the one vector that matters it is `G(N) ≥ ε𝔖(N)` |
| B. Circle method under GRH | major arcs to `q ≤ √N/(log N)^B` | minor arcs for a binary problem |
| C. Type I information plus a sieve | §1.1; level `1/2` | Type II sums for `N − mn`, `N^{2/5} ≤ m ≤ N^{1/2}` |
| D. Kloosterman fractions | §1.3 | `B(N) ≤ (½ − ε)𝔖(N)N` |
| E. Möbius–prime correlation | §1.6 | `EH_μ` at level `√N(log N)^B` for the single `N` |
| F. Zeros | §1.5 | a lower bound for an off-diagonal sum over pairs of zeros |
| G. Dilation, entropy, expanders | §1.7 | replacing `1_{p|m}` by `1/p`: equivalent to the goal |
| H. Majorants and duality | §1.2 | a majorant of the primes with mean `< 2` |
| I. Parity balance on rough numbers | §1.8 | `Λ_𝒜 − Λ_3 − Λ_5 ≤ 0.05·U` |
| J. Transfer from `F_q[T]` | none | a substitute for the derivative |

**A. The paper's operator.** Hypothesis S says `‖T_N‖ = o(𝔖(N))`. The quadratic form of `T_N` is the
prime-pair count minus its Hardy–Littlewood model (`HYPOTHESES.md` §2), so the operator language
adds no information: S is the Hardy–Littlewood asymptotic, in mean-square form, for all the
problems `p ± p′ = kN` at every scale. Even at scales far above `N` it contains the asymptotic for
the variance of primes in progressions to the single modulus `N`, which as far as I know is open
under GRH (Hooley's problem). The one-sided bound at the single test function that Goldbach needs
is `G(N) ≥ ε𝔖(N)`, the conclusion. No argument was found that bounds the form without counting the
pairs.

**B. Circle method.** Under GRH the major arcs up to denominators `√N/(log N)^B` give `𝔖(N)N`. On
the rest the only general bound is Parseval, `∫|S(α)|² dα ≈ N log N`, which exceeds the main term
by a factor `log N`. This is the classical position; GRH improves the exceptional set to
`O(X^{1/2+ε})` and does not reach a single `N`.

**C. Type I information plus a sieve** (bilinear agent). Let `T2(σ)` be: for every `A`, uniformly in
even `N`, `M ∈ [N^σ, N^{1/2}]` and divisor-bounded `α, β`,
`Σ_{m~M} Σ_{mn<N} α_m β_n (Λ − Λ♯)(N − mn) ≪ N/(log N)^A`, with `Λ♯` the usual model of `Λ`.

- Type I information alone never suffices: even with level of distribution 1, far beyond GRH, it
  gives only `0 ≤ R(N) ≤ (2 + o(1))𝔖(N)N` (Bombieri's asymptotic sieve). Chen's switching and
  weighted sieves use only Type I information.
- `T2(1/3)` gives `R(N) ~ 𝔖(N)N` by Heath-Brown's identity (rechecked: with every factor below
  `N^{1/3}` some partial product lands in `[N^{1/3}, N^{2/3}]`).
- `T2(2/5)` gives `R(N) ≥ (0.79 − o(1))𝔖(N)N` by Harman's sieve (the agent's hand estimate, not
  rechecked).
- Missing: `T2(σ)` for any `σ < 1/2`. No Type II estimate for the sequence `N − p` is known in any
  range, under GRH or not. After Cauchy–Schwarz it asks for prime pairs
  `(N − mn₁, N − mn₂)` against arbitrary weights. With `α, β` supported on primes it contains the
  asymptotic for `N = p + p₁p₂`.
- Level of distribution beyond `1/2` for the residue class `N` (Lichtman, about `0.597` for
  well-factorable weights; Maynard; Pascadi) is Type I information. It improves upper bounds for
  `R(N)` (Lichtman: `3.39` times the expected value) and cannot give a lower bound.

**D. Kloosterman fractions.** Proposition 3 and the remark after it. Characters and GRH give
`Σ_{d≤D} μ(d) log(R/d) e(a d̄/e) ≪ (eD)^{1/2+ε}`, trivial once `e ≥ D` because the Gauss sums cost
`√e`; reciprocity only exchanges `d` and `e`. Bounds for general coefficients cover `d, e` within
a small power of `N^{1/2}`: about `N^{1/2+1/190}` from Duke–Friedlander–Iwaniec (a 2026 preprint
claims `N^{12/23}`), and a neighbourhood of radius about `1/66` in the exponents from
Bettin–Chandee (§4.1). Outside it most pairs `(d, e)` carry at most one solution and bounds for
general coefficients give nothing. Kuznetsov-type methods need one smooth variable, and both
variables carry `μ`. (An earlier version said the Bettin–Chandee bound does not apply here and
that `N^{2/3}` is a barrier; both statements were wrong, see §1.3.)

**E. Möbius–prime correlation** (Chowla agent, and §1.6). The cleanest sufficient statement found:
`EH_μ(√N(log N)^B)` for the single `N`, where a right-hand side `N/(log N)^{2+ε}` would be enough.
For a modulus `q` it concerns `Σ_{k<N/q} μ(k) Λ(N − qk)`.

- Status: open at every level. Already `q = 3` is a binary problem. GRH is information about `μ`
  or `Λ` against one character at a time; `EH_μ` is about their product.
- Known for a single `N`, as reported: `|Σ_{n<N} λ(n)λ(N−n)| < N − 1` (Mangerel, arXiv:2404.12117),
  and under GRH each sign pattern of `(λ(n), λ(N−n))` occurs at least `N·exp(−C(log log N)⁶)` times
  for prime `N` (Mangerel, arXiv:2412.17199). Even `(1 − δ)N` appears to be open.
- Claimed in 2026, unrefereed: `Σ_{n≤X} λ(a₁n+b₁)λ(a₂n+b₂) ≪ X/(log X)^c` for fixed forms (OpenAI,
  September 2026), and `Σ_{p≤x} μ(p+2) = o(π(x))` with no rate (Lü–Wang–Wu, arXiv:2610.20242; shifts
  of size `x` under a quasi-Riemann hypothesis are asserted in a remark). If correct, these are
  the first unaveraged binary correlations of this kind.
- Why they do not reach Goldbach: the forms are fixed while here the constant term `N` is as large
  as the range; the level needed is beyond `√N`; and the saving needed is two powers of `log N`.
  The methods work through prime factors of `n` from a set `𝒫` with `Σ_{p∈𝒫} 1/p ≤ log log N`.
  Integers with no prime factor in `𝒫` have density at least `c/log N` and are invisible to them,
  so they cannot save a full logarithm.

**F. Zeros** (zeros agent). Under GRH,
`G(N) = (N/φ(N))·φ̃(1)² − δ/2 + T(N) + O(N^{−1/2+ε})`, where `δ = ∬ φ(u)φ(v)/(u+v) du dv` and
`T(N) = φ(N)^{−1} Σ_{χ≠χ₀} χ(−1) Σ_{γ≠γ′} Φ̃(iγ) conj Φ̃(iγ′) N^{i(γ−γ′)}` (constants as computed by the
agent, not rechecked). Goldbach for large `N` follows from `T(N) ≥ −φ̃(1)²`.

- This is a correlation between zeros of different L-functions in the family, evaluated only by
  orthogonality, that is, by counting prime pairs. GRH constrains each L-function separately.
- Mean-value theorems for the family hold in the range where only diagonal terms occur; Goldbach
  is the first off-diagonal term, of relative size `1/log²N`. Results with extended support
  average over the modulus or assume a hypothesis of Montgomery type.
- Writing `L′/L = L′·Σ μ(d)χ(d)d^{−s}`, the Dirichlet polynomial has length `N`; truncating at `N^θ`
  leaves a relative mean-square error about `1 − θ`, and `O(1/log N)` is needed.
- The ratios conjecture, checked Euler factor by Euler factor, predicts exactly the
  Hardy–Littlewood value: it is the same conjecture in other notation.
- Conditional results of this type (Goldston 1990; Languasco–Perelli 1996; Kandhil–Languasco–Moree
  2024) need pair-correlation hypotheses and give short intervals or almost all `N`.

**G. Dilation, entropy, expanders** (§1.7; Chowla agent). The identity relating `c(N)` to `c(pN)` is
exact and the averages over `pN` are small under GRH, so everything rests on replacing `1_{p|m}`
by `1/p`. That is the goal restated. The entropy-decrement argument needs many primes acting on
one stationary sequence; here each `p` changes the target to `pN`, the patterns for different `p`
sit in disjoint windows, and `Σ_{p≈P} 1/p → 0`. The Helfgott–Radziwiłł operator bound has no
analogue (the counterexample in §1.7). A version with composite multipliers `e = p₁⋯p_J` reduces to
an estimate for closed walks that is not available, and would give at most `c(N) ≪ (log N)^{−c}`.

**H. Majorants and duality.** §1.2. A majorant of mean below 2, or a symmetric vector at angle less
than 45° from `Λ`, cannot be a divisor sum of level below `N`.

**I. Parity balance on rough numbers.** §1.8 asks only for a constant-factor saving, but in sums
of `λ` over integers with no prime factor below `N^{0.18}`. Written out, `Λ_𝒜 = x_2 + x_4 − x_1 −
x_3 − x_5`, and each `x_j` with `j ≥ 2` is a Type II sum for the sequence `N − mn` (route C). The
methods of route E use small prime factors and have nothing to act on.

**J. Transfer from `F_q[T]`** (structural agent). Sawin and Shusterman prove the twin-prime and
Goldbach analogues over `F_q[T]` for `q > 685090p²`. The step with no integer counterpart, as the
agent summarised their Lemma 3.2: in characteristic `p` one has `(r + s^p)′ = r′`, and the Möbius
function of a polynomial is a quadratic character of its discriminant, so on the family
`g = r + s^p` the value `μ(a + gM)` is, up to sign, a real character of small modulus at a shift
of `s`. This turns the correlation into short character sums. It needs a ring self-map that a
derivation annihilates; `ℤ` has neither. The
nearest integer analogue is a real character that agrees with `λ` on `[1, N]`, whose conductor is
at least `exp(cN^{1/4})` under GRH. The reported proof of GRH rests on a product formula for a
determinant of theta values; it is linear in the L-values and gives upper bounds, and no version
for a product of two prime sums was found.

---

## 3. Two tests for any proposed proof

**The parity twin.** Let `w(n) = Λ(n)(1 + λ(N−n))`. It is supported on `n` with `N − n` having an
even number of prime factors, so `Σ w(n)·1_{N−n prime} = 0`. Any argument that would apply equally
to `w` cannot prove Goldbach. This rules out every argument that uses only sums of `Λ` over
progressions (Type I information), at any level. Each statement in the table of section 2 fails
for `w`, as it must: for example `Σ_{n ≡ N (q)} w(n)μ(N−n)` contains `Σ Λ(n)μ²(N−n)`, whose density
in the class depends on `q` through `g(q)` (§1.6), so `w` violates `EH_μ`.

**Reflection-symmetric functions.** If `q ≡ 1 (mod 4)` is prime and `q | N`, the Legendre symbol
`χ` modulo `q` is completely multiplicative with values `±1` and satisfies `χ(a)χ(N−a) = 1` for all
`a` prime to `q`. So an argument for `Σ λ(a)λ(N−a) = o(N)` cannot rest on complete multiplicativity
and boundedness; it has to use `λ(p) = −1` at the primes. GRH does separate `λ` from such `χ`
(`χ(p) = +1` for half of the primes up to `N`), but the known ways of turning that into
cancellation need an average over shifts or over scales. The random example of §1.7 shows the
same for arguments that treat one factor as an arbitrary bounded function.

---

## 4. Replacing `T_N` by an object with its own structure

A further attempt, 29 November 2026. The paper's operator `T_N` is defined from the prime pairs it
is meant to control (README §1, item 2). The question here: can it be replaced by an object with
independent structure, so that a hypothesis on that object, together with GRH, gives Goldbach, and
can the hypothesis then be proved?

**Outcome: no proof.** There are hypotheses of this kind that do imply Goldbach under GRH:
Hypothesis M below (§4.1), and a ratios conjecture for Dirichlet L-functions (§4.4, from a 2026
preprint). Neither could be proved. In both, the part that the structure proves is the part that
contains no information about primes, and what is left is a correlation at the single `N` again.
The other two candidates (§4.2, §4.3) give exact identities but no usable hypothesis.

**Status of checking.** §4.1–§4.3 are my derivations. An independent checker went through them
and the literature; its corrections are incorporated and marked "(checker)". It found my first
version of Hypothesis M false. A second independent attempt tried to derive Goldbach from
hypotheses on the Hecke side; it found no proof, and its findings and corrections are marked
"(second attempt)". Preprints from 2026 are unverified.

### 4.1 Matrices of determinant `N` and the Hecke operator

**Proposition 6 (exact).** `R(N) = Σ_{ac+bd=N} μ(a) μ(b) log c · log d`, summed over positive
integers. Equivalently `R(N) = Σ_{x,y≥1} log x · log y · C_N(x,y)` with
`C_N(x,y) = Σ_{dx+ey=N} μ(d) μ(e)`.

*Proof.* `Λ = μ * log` in both variables. ∎

The quadruples `(a, b, c, d)` are the integer matrices `[[a, −b], [d, c]]` of determinant `N`, the
set on which the Hecke operator `T(N)` of the modular group is built. With `μ` replaced by 1 and
the logarithms dropped, the sum is `Σ_{n+m=N} d(n)d(m)`, the additive divisor problem.

*The divisor analogue is a theorem.* Motohashi (1994, Theorem 4) gives, for a smooth weight `W`
supported in `(0, 1)`: `Σ_{n<N} d(n)d(N−n)W(n/N)` equals a main term plus
`N^{1/2} Σ_j α_j t_j(N) H_j(1/2)² Δ(κ_j; W)` plus holomorphic and Eisenstein terms, where `t_j(N)`
are the Hecke eigenvalues of the Maass forms and nothing else on the spectral side depends on `N`.
His Theorem 6: the unweighted error is `≪ N^{1/2+α+ε}` whenever `|t_j(n)| ≤ n^α`. So the analogue
of Hypothesis R is the Ramanujan–Petersson conjecture (`α = 0`, error `N^{1/2+ε}`), and a weaker
bound is a theorem: `α = 7/64` (Kim–Sarnak), error `N^{39/64+ε}`. (Statement read by the checker
from the published paper; the exponent with `7/64` is its substitution.)

**Proposition 7 (GRH).** Let `0 < δ ≤ 1/6` and `D = N^{1/2−δ}`. Then
`R(N) = 𝔖(N)N + 𝒞_D(N) + O(N^{1−δ+ε})`, where
`𝒞_D(N) = Σ_{x,y<N^{1/2+δ}} log x · log y · C_{N,D}(x,y)` and
`C_{N,D}(x,y) = Σ_{dx+ey=N; d,e>D} μ(d) μ(e)`.

*Proof.* Proposition 1, with `Σ Λ♯(n)Λ♯(N−n)` written out: `Λ♯(n) = Σ_{d|n, d>D} μ(d) log(n/d)`. ∎

What is known about `𝒞_D(N)` under GRH: `−(1+o(1))𝔖(N)N ≤ 𝒞_D(N) ≤ (3+o(1))𝔖(N)N`, from
`R(N) ≥ 0` and the sieve bound `R(N) ≤ (4+o(1))𝔖(N)N` (Lichtman's bound gives 2.39 in place of
3). Goldbach says the lower bound is not
attained: `𝒞_D(N) ≥ −(1−ε)𝔖(N)N`. Hardy–Littlewood says `𝒞_D(N) = o(N)`. The term-by-term bound is
`N log⁴N`.

*Splitting the remainder.* Fix `0 < δ < δ₂` with `δ₂` below a small absolute constant, and put
`D₂ = N^{1/2+δ₂}`, `η = δ₂ − δ`.

- Balanced part, both `d, e ≤ D₂`: it is `O(N^{1−c})` by bounds for bilinear forms with
  Kloosterman fractions (§1.3). The reduction is routine (Euler–Maclaurin on each line; the
  logarithmic weights vanish at both ends) and is not written out. By my count `δ₂ < 1/300`
  suffices with the Duke–Friedlander–Iwaniec bound. The second attempt splits at `de ≤ N^{1+η}`
  instead and uses Bettin–Chandee; by its count that covers a neighbourhood of `(1/2, 1/2)` of
  radius about `1/66` in the exponents.
- Long lines, `max(d, e) > D₂`: then `xy < N^{1−η}`, so the line `dx + ey = N` carries at least
  `N^η` points.

**Hypothesis M (Möbius on the long lines of the determinant variety).** For some `A > 4`, all
positive integers `x, y` with `xy ≤ N^{1−η}`, and every interval `I`:
`| Σ_{dx+ey=N, d∈I} μ(d) μ(e) | ≤ (N/(xy)) · (log N)^{−A}`.

**GRH + M ⟹ `R(N) = 𝔖(N)N + o(N)`.** By Proposition 7 and the splitting: the long-line part is
a sum over `(x, y)` of at most two interval sums each, so it is at most
`2N(log N)^{−A} (Σ_{x≤N} (log x)/x)² ≪ N(log N)^{4−A}`.

A first version of M bounded `Σ_{x~X, y~Y} |C_{N,D}(x,y)|` for all `X, Y ≤ N^{1/2+δ}`. That is
false: for `X = Y ≈ N^{1/2+δ}` a line has at most one point, and the sum of absolute values is
`≫ N/(log log N)³` (checker). Absolute values are tenable only on long lines, which is why the
balanced part has to be split off.

*What the structure proves.*

- With `μ` replaced by 1, everything (Motohashi's formula above).
- With `μ`, the parts in which a smooth entry is longer than the entry it is summed against:
  `min(a, b) ≤ N^{1/2−δ}`, which is Proposition 7, and the balanced part.
- With general coefficients in place of `μ`, nothing outside the balanced part: there most pairs
  `(d, e)` carry at most one solution, the kernel is a sparse 0/1 matrix, and no bound for general
  coefficients saves anything (§1.3).

*Hypotheses on the Hecke side.* The second attempt tried to derive M, or Goldbach, from GRH
together with Ramanujan–Petersson, Selberg's eigenvalue conjecture and GRH for the L-functions of
Maass forms. It found no proof, and no hypothesis of that kind that replaces the Möbius
correlation. Its findings (arguments about the methods tried, not a proof that no such hypothesis
exists):

- GRH for Maass L-functions bounds `Σ μ(m) t_j(m)`. To use it, `μ` has to sit as a frequency in
  Kloosterman sums `S(m, n; c)` with a smooth modulus `c`. In `dx + ey = N` both Möbius variables
  are a modulus or an inverted numerator. Forcing `μ` into frequency position with a
  Petersson–Kuznetsov delta symbol needs at least `N/x` forms, and the bound that results for one
  line is the trivial bound times `√y`: it is Cauchy–Schwarz.
- No formula of Motohashi's shape was found. His `t_j(N) H_j(1/2)²` comes from unfolding two
  Eisenstein series; with `μ` or `Λ` the same step returns `Σ_k ρ_j(k)` times the correlation at
  shift `k`, the unknown itself.
- A model sequence shows the limit of such information. Let `μ̃ = μ` on `[1, N/2)` and
  `μ̃(m) = μ²(m)μ(N−m)` on `(N/2, N)`. Under GRH it has small sums against characters, yet
  `Σ_{d+e=N} μ̃(d)μ̃(e) ≍ N`. Hypotheses that bound linear statistics of `μ` cannot separate `μ`
  from `μ̃`. (Its claim for sums against a fixed Maass form was not checked, and I have not
  checked the character sums for all conductors.)
- Level of distribution beyond `1/2` for the class `N`, which is where Selberg's conjecture does
  enter Goldbach (through Lichtman's theorem), would lower the level needed in `EH_μ` (§1.6) but
  not remove it. Even level `1 − ε` leaves `Σ_{x<N^ε} log x · Σ_k μ(k)Λ(N − kx)`, trivially of size
  `ε²N log²N`. Whether Möbius-weighted moduli can be taken beyond `N^{1/2}` at all was not settled.

My own reason for expecting none: `μ(a)μ(b)` is not invariant under `SL₂(ℤ)`, so `R(N)` is not a
matrix coefficient of `T(N)`, and on the long lines the smooth entries `c, d` are shorter than
`a, b`.

*Attempt to prove M.* Not proved for any `(x, y)`. The pair `x = y = 1` has weight
`log 1 · log 1 = 0` and does not enter. For bounded `x, y ≥ 2` the statement needed is
`Σ_{dx+ey=N} μ(d)μ(e) = o(N)`, a binary correlation at the single `N`; the factor `(log N)^{−A}` is
needed only for the sum over all `(x, y)`. The dilation and entropy methods fail for such sums
(§1.7), and the known results for a single `N` are far weaker (§2, route E). In its smallest form
the missing statement is `Σ_{x≤X₀} log x · Σ_{k<N/x} μ(k)Λ(N − kx) ≥ −(1−ε)𝔖(N)N` (second
attempt): the cofactors `x` that are small compared with any power of `N` are where no averaging
is available.

*Related results* (checker's search). Nothing was found linking binary Goldbach to Hecke
operators or a relative trace formula. Nearest: Motohashi's formula as a relative trace formula
(Wu; no primes); matrices of fixed determinant with prime entries for size `n ≥ 3` (Nevo–Sarnak;
`n = 2` is a binary problem and open); `N = p + x² + y²` by spectral methods uniform in the shift
(Assing–Blomer–Li). Level of distribution beyond `1/2` for the class `N` (Lichtman, `153/256` for
triply well-factorable weights; Maynard, moduli with prescribed factorization) is Type I
information.

### 4.2 The Dirichlet series over the multiples of `N`

Let `E(M) = R(M) − 𝔖(M)M`, `Z_N(s) = Σ_{k≥1} R(kN) k^{−s}` and `E_N(s) = Σ_{k≥1} E(kN) k^{−s}`.

**Proposition 8 (exact).** Let `w` be smooth with support in `(1/2, 3/2)` and `w(1) = 1`, and let
`w̃` be its Mellin transform. For `c > 2`, `E(N) = (1/2πi) ∫_{Re s = c} E_N(s) w̃(s) ds`. Hence if
`|E_N(c+it)| ≤ M(1+|t|)^A` on one line `Re s = c > 2`, then `|E(N)| ≤ M·C(w, A, c)`, and `N` is a
sum of two primes as soon as `M·C(w, A, c) ≤ 𝔖(N)N − C′√N log²N` (the last term allows for prime
powers).

*Proof.* Mellin inversion term by term, which is allowed where the series converges absolutely;
only `k = 1` lies in the support of `w`. ∎

So a bound on one vertical line suffices. I see no way to prove it from what is known about `Z_N`:

- The hypothesis is the conclusion in other notation. The mean square of `E_N(c+it)` over `t` is
  `Σ_k |E(kN)|² k^{−2c} ≥ |E(N)|²`; and by the sieve bound
  `sup_t |E_N(c+it)| = |E(N)| + O(𝔖(N)N·2^{−c})`, so for large `c` the two are equivalent
  (checker).
- The sieve gives `|E(kN)| ≤ (3+o(1))𝔖(kN)kN`, hence a bound of the right order `𝔖(N)N` on the
  line with a constant that is too large. What is missing is a constant.
- No structure of `Z_N` is known that would give one. `R(kN)` is not multiplicative in `k`, so
  there is no Euler product, and no functional equation is known. Under GRH, `Z_N` is meromorphic
  in `Re s > 1` with poles only at `s = 2` and at `s = 1 + ρ` for the zeros `ρ` of `ζ` (checker's
  derivation, agreeing with Ikeda–Suriajaya, Cor. 1.4). For the full series `Σ R(n) n^{−s}` the
  line `Re s = 1` is a natural boundary under RH and a further hypothesis on the zeros
  (Egami–Matsumoto; Bhowmik–Schlage-Puchta, Theorem 2). For series over a progression only the
  continuation to `Re s > 1` was found.
- GRH controls `E_N` only through averages: for smooth `w` and `K ≤ N`,
  `Σ_k w(k/K) E(kN) ≪ KN log²N` (§1.7). This says nothing about the first coefficient.

### 4.3 Integer points on `x₁⋯x_j + y₁⋯y_k = N`

**Proposition 9 (exact; Linnik's identity).** Let `V_{j,k}(N)` be the number of
`(x, y) ∈ ℤ_{≥2}^j × ℤ_{≥2}^k` with `x₁⋯x_j + y₁⋯y_k = N`. Then
`Σ_{p^a + q^b = N} 1/(ab) = Σ_{j,k≥1} ((−1)^{j+k}/(jk)) · V_{j,k}(N)`,
and `Σ_{a+b=N} μ(a)μ(b) = Σ_{j,k≥0} (−1)^{j+k} V_{j,k}(N)` (an empty product is 1).

*Proof.* As formal Dirichlet series `log ζ = Σ_{k≥1} (−1)^{k−1}(ζ−1)^k/k` and
`1/ζ = Σ_{k≥0} (−1)^k(ζ−1)^k`; the coefficient of `n^{−s}` in `(ζ−1)^k` is the number of ordered
factorizations of `n` into `k` factors, each at least 2. ∎

The right side contains no primes and no Möbius function: it counts integer points on a family
of affine varieties. Up to elementary terms `V_{2,2}(N)` is the divisor sum of §4.1:
`V_{2,2}(N) = Σ_{n<N} d(n)d(N−n) − 4Σ_{n<N} d(n) + 4(N−1) + 2d(N−1) − 4` (checker). So the sum
governed by `T(N)` is one term of an exact expansion of the Goldbach count.

What is known for fixed `(j, k)`, in the form `n + m = N`: `(2,2)`, Motohashi; `(3,2)`,
Topacogullari, error `N^{11/12+ε}`; `(k,2)` with `k ≥ 4`, the dispersion method (Linnik,
Bredikhin; cited second-hand); nothing when both `j, k ≥ 3`, where no asymptotic formula is
proved even to leading order (Ng–Thom, for the shifted form).

It is not a route to a proof.

- In this raw form the terms are far larger than their alternating sum. The terms with `k = 1`
  alone add up to `Σ_{n≤N−2} H(n) ≫ N^{ρ₀}`, where `H(n)` is the number of ordered factorizations
  of `n` and `ζ(ρ₀) = 2`, `ρ₀ = 1.7286…` (Kalmár). The alternating sum is about `N/log²N`. So each
  count would be needed to a relative precision of `N^{−0.73}` or better, uniformly for `j, k` up
  to `log₂N`. (On average over `N` the total is about `N^{2ρ₀−1}`; for an individual `N` its size
  is not established.)
- The size problem goes away if small prime factors are sifted out first: on integers with no
  prime factor below `N^{1/K}` the identity has at most `K` terms. But the variables are then
  restricted to such integers, and the terms are the Type II sums of route C and the parity sums
  of §1.8 again (checker).

### 4.4 A ratios conjecture for Dirichlet L-functions

Gou, Wang and Xu ("Landau's problems through ratios of L-functions", arXiv:2611.18825, November
2026; unrefereed, and only its statements were read here) state: assume GRH for Dirichlet
L-functions and a ratios hypothesis `RC_D(ω)`; then for every even `N`,
`R(N) = 𝔖(N)N + O(N^{1−ω+ε})`. The hypothesis is an asymptotic formula, with error
`O(q^{1−ω+ε})`, for `Σ_χ L(a,χ)L(b,χ̄)/(L(s,χ)L(t,χ̄))` over the primitive characters modulo `q`,
uniform in all conductors `q`, with `Re a = Re b = 1/2`, `Re s = Re t = 1/2 + η` and imaginary
parts up to `100·log 2q`.

This is the most direct positive answer to the question: a hypothesis about L-functions, which
have Euler products and functional equations, of a standard kind (the ratios conjectures of
Conrey, Farmer and Zirnbauer).

*Attempt to prove it.* I could not. The proved formulas of this type for the family need the
Dirichlet polynomial standing for `1/L` to be short: length about `q^{1/2}`, and `q^{51/101}` for
prime `q` (Bui–Pratt–Robles–Zaharescu; §2, route F). The hypothesis needs it far longer. The terms
that then appear are sums over `n m − n′ m′ = kq` with `μ` on `m, m′`: integer matrices of
determinant `kq` with Möbius weights on two entries, the sums of §4.1. The zeros attempt (§2,
route F) checked by hand that the "swap" terms of the ratios recipe reproduce the
Hardy–Littlewood singular series factor by factor. So in the range needed the ratios hypothesis
contains the Hardy–Littlewood formula for `N`; it does not give an independent way to it.

### 4.5 The function-field model

Over `F_q[T]` the Goldbach analogue is a theorem for large `q` (§2, route J). I did not find a
statement over the integers modelled on its mechanism beyond the hypotheses above. My earlier
description of that mechanism as "the L-function of a sheaf" was from memory and is not checked.

A related 2026 note (Zeng, Zenodo) replaces the norm bound of Hypothesis S by a bound on how much
of the paper's vector `v_N` lies in the top eigenspaces of `T_N`. It is conditional on the same
operator and was not examined further.

---

## 5. First step on the Möbius–prime route: what the 2026 sources give

Attempt of 29 November 2026. I had ranked the Möbius–prime route (§1.6, route E) as the most
promising, because the only recent progress on parity-sensitive correlations at a single scale is
there. The first step was to test whether the argument of Lü, Wang and Wu (arXiv:2610.20242v2)
reaches the Goldbach configuration `M(N) = Σ_{n<N} Λ(n)μ(N−n)` under GRH, as their Remark 3
suggests.

**Outcome: it does not as written, and the method has a ceiling that keeps it away from Goldbach
even if it did.**

How this was done: I read the paper's statements, its Type I section, the set-up and reductions of
its Type II section (their §4.1–4.4) and its major-arc section (their §5). I did not check the
operator estimates (their §4.5–4.8, most of the paper). I also read the introduction of the OpenAI
manuscript the paper builds on. Both are unrefereed. Nobody else has checked this section.

### 5.1 What is proved there

- Their Theorem 1: `Σ_{p≤x} μ(p+2) = o(π(x))`, with no rate.
- A weighted form with a strong saving. Let `L = log x` and let `𝒲(v)` be a bounded weight that
  vanishes unless `v` has a prime factor in each of `K` fixed bands `exp(L^a) < q ≤ exp(2L^a)`,
  `0.1 < a < 0.2`. Then `Σ_{x<p≤2x} (log p) μ(p+2) 𝒲(p+2) ≪ x L^{−A}` for every `A`.
- The weight is removed at the end by averaging `b` weights built on disjoint bands. The loss in
  that step is `√(C/b) + o(1)`, which is why the theorem has no rate.

The structure of the proof:

1. Vaughan's identity for `Λ(n)`, restricted to `n` free of primes below `exp(L^{0.24})`.
2. Type I sums: the Bombieri–Vinogradov theorem for `μ`.
3. Type II sums `Σ α_m β_n μ(mn+2) 𝒲(mn+2)`: write `mn + 2 = a·h` with `a` a product of one prime
   from each band, so that `μ(mn+2) = ±μ(h)`, and apply Cauchy–Schwarz in `h`. This removes `μ`. What
   is left is `Q = Σ_{a,b} Σ_h γ(ah−2) γ̄(bh−2)` with `γ = α*β`: a weighted count of solutions of
   `b·mn − a·rs = 2(a − b)`, averaged over the pairs `(a, b)`.
4. The key proposition holds for arbitrary bounded coefficients supported on integers free of
   small primes: `Q` equals its major-arc approximation up to `XY·L^{−A}`. The proof is by high
   moments of an operator on a space of primitive lattice vectors carrying lists of primes: the
   method of Helfgott–Radziwiłł and Pilatte, in a form taken from an OpenAI manuscript of September
   2026.
5. The major-arc approximation is small because `α_m = μ(m)`, which comes from Vaughan's identity,
   does not correlate with characters of small conductor twisted by `m^{it}`.

So the cancellation does not come from `μ(p+2)` directly. It comes from an expansion property of
"divide by `a`, multiply by `b`" on the integers, and it needs `p + 2` to have the prime factors
`a`.

### 5.2 Where the fixed shift is used

For Goldbach the shift 2 becomes `−N`, as large as the range, and the equation in step 3 becomes
`b·mn − a·rs = N(b − a)`, that is `b(N − mn) = a(N − rs)`.

- **Type I sums carry over.** They need `μ` in the progression `N mod q` for `q ≤ x^{2/5}`, which
  the Bombieri–Vinogradov theorem for `μ` gives. No hypothesis is needed.
- **The normalisation of the shift does not carry over** (their §4.4). The equation is turned into
  `det(P, Q) = D·(b − a)` for lattice vectors `P, Q` by a linear map of determinant `−1/2`, which
  works because all the variables are odd. For a shift `N` the same device needs one map for each
  class of vectors modulo `N`. There are about `N` classes, which are the left cosets of the
  integer matrices of determinant `N` (the Hecke orbit of §4.1). Each class is a lattice of index
  `N` that meets the relevant box in only `x^{o(1)}` points. The lattice-point estimates in the
  proof are for one fixed region with a bounded shift. Whether the moment estimates survive in
  this regime I could not decide.
- **The major-arc evaluation does not carry over** (their §5.2). It separates variables with
  Mellin transforms, using that `b·mn` and `a·rs` agree to within a relative error `1/x`. With
  shift `N` the relation is affine and that separation fails. A replacement has to use characters
  modulo divisors of `N`, because `χ(N − mn) = χ(−1)χ(m)χ(n)` for such `χ`: conductors far beyond
  the Siegel–Walfisz range. This is presumably why the remark asks for a quasi-Riemann hypothesis.
  Under GRH these terms are harmless.
- **One small step uses that the shift is small** (primitivity of the vectors, their §4.3). With
  shift `N` it fails only for primes dividing `N`, a negligible set.

So `M(N) = o(N)` under GRH is not established. It rests on one sentence of the paper. Two
components of the proof would have to be redone, and I found no reduction of the large shift to
the theorem for the shift 2.

### 5.3 The ceiling

Suppose the extension were done. It would still not give what Goldbach needs.

- The strong saving `L^{−A}` holds only with the weight `𝒲`. Without it the paper expects at most a
  power of `log log x`. The reason is structural: integers with no prime factor in the bands are
  invisible to the method, and for one band that is about half of all integers.
- Taking every prime between `exp(L^{0.1})` and `exp(2L^{0.2})` as a possible mark still leaves a
  proportion of about `L^{−0.1}` of the integers unmarked. Taking every prime up to `x^ε` would
  leave about `1/(ε log x)`. The unmarked integers are those with no small prime factor.
- Goldbach is about exactly those. If `N − p` is prime it has no small prime factor. In the
  reduction of §1.6 the hypothesis `EH_μ` is needed with a saving `(log N)^{−2−ε}`, and it enters
  through the weight `Σ_{k|v, k<v/α} μ(k) log(v/k)`, which is concentrated on integers `v` with no
  small prime factor.
- The inequality of §1.8 is no better placed. The integers there have at most five prime factors,
  all above `N^{0.18}`. Using those as marks gives a divisibility graph of bounded degree, which
  has no expansion to exploit.

So this method yields statistics of typical values of `N − p` and cannot see its prime values.
The OpenAI manuscript makes the same division explicit: it obtains the joint law of the large
prime factors of `p − 1` for a typical prime `p`, including ranges beyond level of distribution
`1/2`, by replacing primes with integers free of small primes in sums that carry marks. Its
results say nothing about `p − 1` with no small prime factor.

### 5.4 Effect on the ranking

The reason I gave for ranking this route first was that progress is being made there. That
progress works through small prime factors of the integers in question. Both statements I had
ranked highest (§1.6 and §1.8) need information about integers with no small prime factors. I no
longer consider this route more promising than the others, and I do not have a replacement
candidate.

---

## 6. Sources

Papers and preprints from before 2026 (as cited by the searches; not re-read here):

- Huang, Li: https://arxiv.org/abs/2005.03811 (Goldbach from `EH` and `EH_μ`)
- Sawin, Shusterman: https://arxiv.org/abs/1808.04001 (twin primes and Goldbach over `F_q[T]`)
- Duke, Friedlander, Iwaniec: https://doi.org/10.1007/s002220050135; Bettin, Chandee:
  https://arxiv.org/abs/1502.00769 (Kloosterman fractions)
- Friedlander, Iwaniec: https://arxiv.org/abs/math/9811186 (asymptotic sieve for primes)
- Matomäki, Radziwiłł, Tao: https://arxiv.org/abs/1503.05121; Pilatte:
  https://arxiv.org/abs/2310.19357; Helfgott, Radziwiłł (expansion in the divisibility graph)
- Lichtman: https://arxiv.org/abs/2309.08522; Maynard: https://arxiv.org/abs/2006.08250; Pascadi:
  https://arxiv.org/abs/2505.00653 (level of distribution beyond `1/2`)
- Mangerel: https://arxiv.org/abs/2404.12117, https://arxiv.org/abs/2412.17199
- Kandhil, Languasco, Moree: https://arxiv.org/abs/2411.19762; Ikeda, Suriajaya:
  https://arxiv.org/abs/2405.04315; Bui, Pratt, Robles, Zaharescu: https://arxiv.org/abs/1808.10803
- Polymath8b: https://arxiv.org/abs/1407.4897; Goldbach under Siegel zeros:
  https://arxiv.org/abs/2112.11412

Added for section 4 (as cited by the checker; Motohashi's paper was read from the scan, the others
from their arXiv pages):

- Motohashi, "The binary additive divisor problem" (1994):
  https://www.numdam.org/item/ASENS_1994_4_27_5_529_0/
- Topacogullari: https://arxiv.org/abs/1506.02608; Ng, Thom: https://arxiv.org/abs/1609.01411; Lau:
  https://arxiv.org/abs/2509.07556 (additive divisor sums)
- Bhowmik, Schlage-Puchta: https://arxiv.org/abs/1002.4806; Bhowmik, Halupczok, Matsumoto, Suzuki:
  https://arxiv.org/abs/1704.06103; Suzuki: https://arxiv.org/abs/1504.01967 (Goldbach generating
  functions)
- Fouvry, Radziwiłł: https://arxiv.org/abs/1811.08672; Drappeau: https://arxiv.org/abs/1504.05549
  (level of distribution, dispersion method)
- Assing, Blomer, Li: https://arxiv.org/abs/2005.13915; Nevo, Sarnak:
  https://arxiv.org/abs/0902.0692; Wu: https://arxiv.org/abs/2001.09733

Preprints and claims from 2026, unrefereed and not verified here:

- OpenAI, "The Poisson–Dirichlet law for prime predecessors" (24 September 2026) and "Prime
  predecessors with an even number of prime factors" (17 September 2026):
  https://github.com/openai/math/tree/main/preprints (TeX sources under each `build/` folder)
- Gou, Wang, Xu, "Landau's problems through ratios of L-functions":
  https://arxiv.org/abs/2611.18825
- Zeng, "Conditional approaches to the binary Goldbach conjecture" (Zenodo):
  https://doi.org/10.5281/zenodo.24413657

- Lü, Wang, Wu: https://arxiv.org/abs/2610.20242 (`Σ_{p≤x} μ(p+2) = o(π(x))`)
- OpenAI, "Ordinary two-point correlations of multiplicative functions", 24 September 2026:
  https://github.com/openai/math
- Cantarini: https://arxiv.org/abs/2607.09110; Tian, Yang: https://arxiv.org/abs/2611.10499; Guo:
  https://arxiv.org/abs/2608.23500
- Bhowmik, Grimmelt (survey): https://arxiv.org/abs/2607.27282; Johnston, Trudgian:
  https://arxiv.org/abs/2605.17825; Dong, Robles, Zeindler: https://arxiv.org/abs/2601.00292
- Reported proof of GRH (outline): https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/

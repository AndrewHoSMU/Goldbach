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
- Section 4: sources.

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

*A limit for this route* (bilinear agent; rechecked). `Σ_{d,e≤R} ψ(N d̄/e)² ≫ R^{2−o(1)}`, since for
fixed `e` prime to `N` the fractions `N d̄/e` run over the reduced residues. So for random signs
`β_e`, and `α_d` the sign of `Σ_e β_e ψ(N d̄/e)`, the bilinear form is `≫ R^{3/2−o(1)}`. No inequality
valid for arbitrary bounded coefficients can therefore bound `B(R)` better than `R^{3/2−o(1)}`, and
none reaches `R > N^{2/3+o(1)}`. Getting to `R = N` has to use that the coefficients are `μ`.

### 1.4 Where the Möbius function has to cancel

Writing `Λ = μ * log` in both variables, `R(N) = Σ_{dx+ey=N} μ(d)μ(e) log x log y`. By
Proposition 1 everything with `d ≤ N^{1/2−δ}` or `e ≤ N^{1/2−δ}` is accounted for under GRH. What
remains is `d, e > N^{1/2−δ}`, hence `x, y < N^{1/2+δ}`:

- the balanced range `d, e ≈ N^{1/2}` is covered by the Kloosterman-fraction bound of §1.3;
- for `d, e ≥ N^{1/2+δ}` one fixes `(x, y)` and needs
  `C(x,y) = Σ_{dx+ey=N} μ(d)μ(e) ≪ (N/xy)(log N)^{−A}` with `A > 4`, for all `x, y ≤ N^{1/2−δ}`.
  The case `x = y = 1` is `Σ_{d+e=N} μ(d)μ(e) = o(N)`.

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
squarefree moduli are used. Huang and Li state `EH_μ` with a maximum over all reduced classes.

### 1.7 Dilation: averages over multiples of `N`, and why they do not localise

Let `c(M) = M^{−1} Σ_{n+m=M} λ(n)λ(m)`. Since `λ` is completely multiplicative,
`λ(pa)λ(p(N−a)) = λ(a)λ(N−a)`, which gives the exact identity

`c(N) − c(pN) = N^{−1} Σ_{m<pN} (1_{p|m} − 1/p) λ(m)λ(pN−m)`.

Under GRH the averages over multiples of `N` are known:

- with a smooth weight `w`, `Σ_k w(k/K) R(kN)` has its Hardy–Littlewood asymptotic with relative
  error `O((log KN)⁴/K)`: write the condition `N | n + m` with characters modulo `N`; the principal
  character gives the main term and each other character contributes `O(KN log⁴(KN))` in total;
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

**D. Kloosterman fractions.** Proposition 3 and the limit stated after it. Characters and GRH give
`Σ_{d≤D} μ(d) log(R/d) e(a d̄/e) ≪ (eD)^{1/2+ε}`, trivial once `e ≥ D` because the Gauss sums cost
`√e`; reciprocity only exchanges `d` and `e`. Bounds for general coefficients stop near
`N^{1/2+1/190}` (Duke–Friedlander–Iwaniec; a 2026 preprint claims `N^{12/23}`), the Bettin–Chandee
bound needs a numerator much smaller than `N`, and none can pass `N^{2/3}`. Kuznetsov-type methods
need one smooth variable, and both variables carry `μ`.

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

## 4. Sources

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

Preprints and claims from 2026, unrefereed and not verified here:

- Lü, Wang, Wu: https://arxiv.org/abs/2610.20242 (`Σ_{p≤x} μ(p+2) = o(π(x))`)
- OpenAI, "Ordinary two-point correlations of multiplicative functions", 24 September 2026:
  https://github.com/openai/math
- Cantarini: https://arxiv.org/abs/2607.09110; Tian, Yang: https://arxiv.org/abs/2611.10499; Guo:
  https://arxiv.org/abs/2608.23500
- Bhowmik, Grimmelt (survey): https://arxiv.org/abs/2607.27282; Johnston, Trudgian:
  https://arxiv.org/abs/2605.17825; Dong, Robles, Zeindler: https://arxiv.org/abs/2601.00292
- Reported proof of GRH (outline): https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/

# M10 Main
**`mainTheorem`.** `n=m+1`. `⇒` is `exists_iUnion_isInterpolating`. `⇐`: `Lᵢ⊆Λ⊆Ω`; `⊆` is Proposition 2.1 and `⊇` is `diffSpace_subset_traceSpace`. **`theorem1_4`**: `Ω=univ`.

**`hypDiff_succ`**: `x/(y/q)=xq/y` holds also when `y` or `q` is `0`.

**`norm_discQuotient`**: `TauCeti.pseudoHyperbolicExpr_def`. **`isWeaklySeparated_disc_iff`**: `|z-a|/2 ≤ ρ(z,a)`, and `ρ(z,a) ≤ |z-a|/(1-|a|) ≤ e^{φ(a)/K}|z-a|` by (wd1). `⇒`: use `exists_le_norm_sub` and the argument of `disc_separation`. `⇐`: if `|a-b|<εe^{-Cφ(a)}`, `a≠b`, then
`ρ(b,a) < εe^{-(C-1/K)φ(a)}`; so with `C'=C+1/K` a pair with `|a-b|<εe^{-C'φ(a)}` would have `b` in both pseudo-hyperbolic discs. Conclude with `isWeaklySeparated_of_le_norm_sub`.

**`diffSpace_hypDiff`.** Order `0`: equal by definition. Order `n+1`: `1-|v₀| ≤ |1-v̄₀v_{n+1}| ≤ 2`, and `1-|v₀| ≥ e^{-φ(v₀)/K}` by (wd1). So `|δ| ≤ 2|Δ|` and `|Δ| ≤ e^{φ(v₀)/K}|δ|`.

Lean proofs of `mainTheorem`, `hypDiff_succ`, `theorem5_disc` from the other statements: `/data/lean/papers-lean/MR2724622/scratch/rv3_check.lean`.

**`theorem5_disc`**: `mainTheorem` for `Ω=ball 0 1` and `diffSpace_hypDiff`.

**`disc_separation`.** `Λ` is weakly separated (`IsInterpolating.isWeaklySeparated`): `|a-b| ≥ εe^{-Cφ(a)}` for `a≠b`. As `|x-a| ≤ 2ρ(x,a)`, a common point `x` of the pseudo-hyperbolic discs of radii `(ε/4)e^{-Cφ}` gives `|a-b| < (ε/2)(e^{-Cφ(a)}+e^{-Cφ(b)}) ≤ ε max(…)`, impossible.
Let `∑e^{-C₁φ(a)}<∞` (`exists_summable`) and replace `C` by a constant with `2C ≥ C₁`: `(1-|a|)²e^{-2Cφ(a)} ≤ e^{-C₁φ(a)}`.
(The paper goes in the other direction: disjoint discs, finite area, and then (ii) from (wd1).)

## Implementation notes
* The proofs are those of the document. In `disc_separation` the constant `C` is the maximum of the constant of the weak separation and the constant `C₁` of `exists_summable`.
* `one_sub_norm_le_norm_one_sub_mul` (`1-|z| ≤ |1-az|` for `|a| ≤ 1`) is public; it is also used in `HormanderTraces/Korenblum.lean`.
* The inequality `|z-a| ≤ 2ρ(z,a)` is in Tau Ceti as `TauCeti.norm_sub_le_two_mul_pseudoHyperbolicExpr` (`Analysis/Complex/Conformal/Poincare/Topology.lean`), but that module is not among the built ones of the shared packages, so the private lemma is kept.

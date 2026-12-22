# M10 Main
**`mainTheorem`.** `n=m+1`. `⇒` is `exists_iUnion_isInterpolating`. `⇐`: `Lᵢ⊆Λ⊆Ω`; `⊆` is Proposition 2.1 and `⊇` is `diffSpace_subset_traceSpace`. **`theorem1_4`**: `Ω=univ`.

**`hypDiff_succ`**: `x/(y/q)=xq/y` holds also when `y` or `q` is `0`.

**`diffSpace_hypDiff`.** Order `0`: equal by definition. Order `n+1`: `1-|v₀| ≤ |1-v̄₀v_{n+1}| ≤ 2`, and `1-|v₀| ≥ e^{-φ(v₀)/K}` by (wd1). So `|δ| ≤ 2|Δ|` and `|Δ| ≤ e^{φ(v₀)/K}|δ|`.

**`theorem5_disc`**: `mainTheorem` for `Ω=ball 0 1` and `diffSpace_hypDiff`.

**`disc_separation`.** `Λ` is weakly separated (`IsInterpolating.isWeaklySeparated`): `|a-b| ≥ εe^{-Cφ(a)}` for `a≠b`. As `|x-a| ≤ 2ρ(x,a)`, a common point `x` of the pseudo-hyperbolic discs of radii `(ε/4)e^{-Cφ}` gives `|a-b| < (ε/2)(e^{-Cφ(a)}+e^{-Cφ(b)}) ≤ ε max(…)`, impossible.
Let `∑e^{-C₁φ(a)}<∞` (`exists_summable`) and replace `C` by a constant with `2C ≥ C₁`: `(1-|a|)²e^{-2Cφ(a)} ≤ e^{-C₁φ(a)}`.
(The paper goes in the other direction: disjoint discs, finite area, and then (ii) from (wd1).)

# M02 DivDiff
Write `xᵢ = v i`. All the nodes are different where injectivity is assumed.

**`divDiff_congr`**: induction on `n`.

**`divDiff_eq_sum`**: induction on `n`. For `n+1`, by the recursion the coefficient of `ω(xᵢ)`, `0<i<n+1`, is `[1/∏_{j≠i,0}(xᵢ-xⱼ) - 1/∏_{j≠i,n+1}(xᵢ-xⱼ)]/(x_{n+1}-x₀) = [(xᵢ-x₀)-(xᵢ-x_{n+1})]/((x_{n+1}-x₀)∏_{j≠i}(xᵢ-xⱼ)) = 1/∏_{j≠i}(xᵢ-xⱼ)`.
For `i=0` only the second sum contributes: `-1/((x_{n+1}-x₀)∏_{j≠0,n+1}(x₀-xⱼ)) = 1/∏_{j≠0}(x₀-xⱼ)`; for `i=n+1` only the first. (`Fin.sum_univ_succ`, `Fin.sum_univ_castSucc`; it can be convenient to write the products over `{j // j≠i}`
or as `∏_j if j=i then 1 else xᵢ-xⱼ`.)

**`divDiff_comp_perm`**: from Lagrange's formula, reindexing the sum and the products.

**`divDiff_succ_eq_zero`**: induction on `n` from the recursion: the numerator is `c-c` (`n=0`) or `0-0`.

**`divDiff_eq_of_eq_zero`**: one term of Lagrange's formula.

**`divDiff_cons`**: by Lagrange's formula `Δ^{n+1}ω(a,v) = ω(a)/∏ⱼ(a-xⱼ) + ∑ᵢ ω(xᵢ)/((xᵢ-a)∏_{j≠i}(xᵢ-xⱼ))`. For `ω=1` the left side is `0`, so `1/∏ⱼ(a-xⱼ) = -∑ᵢ 1/((xᵢ-a)∏_{j≠i}(xᵢ-xⱼ))`.
Therefore `Δ^{n+1}ω(a,v) = ∑ᵢ (ω(xᵢ)-ω(a))/(xᵢ-a)/∏_{j≠i}(xᵢ-xⱼ)`, and `dslope ω a xᵢ = (ω(xᵢ)-ω(a))/(xᵢ-a)` because `xᵢ≠a`.

**`newtonPoly_apply`**. First the *error formula* (private lemma): if `z` is different from all the nodes and `v` is injective, `ω(z) = N_n(z) + Δ^{n+1}ω(x₀,…,xₙ,z)∏_{i≤n}(z-xᵢ)`. Induction on `n`; `n=0` is the definition.
For `n+1`, by the induction hypothesis for `(x₀,…,xₙ)`, `ω(z)-N_{n+1}(z) = [Δ^{n+1}ω(x₀,…,xₙ,z)-Δ^{n+1}ω(x₀,…,x_{n+1})]∏_{i≤n}(z-xᵢ)`, and the bracket is `Δ^{n+2}ω(x₀,…,x_{n+1},z)(z-x_{n+1})`: by the invariance under permutations the
nodes can be ordered `(x_{n+1},x₀,…,xₙ,z)`, and this is the recursion. Then `newtonPoly_apply` by induction on `n`: for `i=n+1` it is the error formula for `(x₀,…,xₙ)` with `z=x_{n+1}`; for `i≤n` the product has the factor `0`.

**`differentiable_newtonPoly`**: induction on `n`.

## Implementation notes
* The permutation invariance is used through the private lemma `divDiff_eq_of_range_eq`: two tuples
  of different nodes with the same set of values have the same divided difference.
* The step of the error formula (the recursion with the nodes `(xₙ₊₁, x₀,…,xₙ, z)`) is the private
  lemma `divDiff_snoc_mul_sub`.

# Referee rv2: Separation (M05), Covering (M06), Interpolation (M07)

| Module | Statements | Written proof | Verdict |
|---|---|---|---|
| M05 `Separation` | true, faithful | correct; two one-line gaps (1, 2) | **accept** after minor edits |
| M06 `Covering` | true, faithful | correct, every inequality rechecked | **accept** after minor edits |
| M07 `Interpolation` | true, faithful; one unused hypothesis (9) | correct; one gap in the constants (10) | **accept after fixing 9 before the freeze** |

Blockers: none. Majors: one (finding 9, an unused hypothesis in `lemma4_1_i`).

## What was checked, and how
* By hand, line by line: all of M05, M06, M07 against the PDF pp. 400-404 and the statements of M01-M04.
* `scratch/rv2_iface.lean` (compiles): Lean proofs, from the longer statements (still `sorry`), of `lemma2_4`, `corollary2_5`, `IsSeparatedCover.le_norm_sub`, `lemma2_6`, `lemma4_1_i`, `lemma4_1_ii`, `IsInterpolating.mono`.
  `le_norm_sub` and `mono` use no `sorry`-ed lemma. The interfaces fit. The proofs can be copied. (`List.TFAE.out` is indexed from 1 in this Mathlib.)
* `scratch/rv2_sim.py` (80 digits, `n ≤ 4`, 400 random clustered configurations for each of `p = const, |z|, |z|², log(1+|z|²)` and `log 1/(1-|z|)` in the disc): the construction of M06 with (i), (ii), (iii) in both orders and the final `subsingleton`.
  No failure. All near cases occur (`S_k`/`S_k`, `M₁`/`N₂`, `M₂`/`N₂`), but `M₁`/`N₂` only for `p` constant, 10 pairs. (If `E>0` or `D>1`, `u` is much smaller than the true separation, so such pairs are usually far; this case rests on the hand check `17/56 ≥ 1/8`.) The least value of `(|z-w|-R'_z-R'_w)/δ_{k+1}(z)` was 1.02, so the constant `1/8` has no slack: do not change the numbers. This is evidence only; the proof is the hand check.
* The same script tests the nearest-points lemma of M05 by brute force (3000 random sets, `n ≤ 3`): no failure.
* All Mathlib/Tau Ceti names cited in M05-M07 exist with the expected form. `TauCeti.IsLocallyBoundedOn F Ω` is "bounded, uniformly in the index, on each compact `K ⊆ Ω`", which is what `exists_le_of_isCompact` gives.
* Binder scopes (`⋃ i, L i ∧ …`, `⋃ i, L i ⊆ …`, `-C * p z`) parse as intended (`pp.parens`). Edge cases `n = 0`, `Λ = ∅`, `Γ = ∅`, `Ω = ∅`, `κ ≤ 0` in `exists_isSeparatedCover`, `B ≤ 0` and `A = 0` in `exists_const`: all statements true.

## Findings, M05
**1. (minor, proof) (c)⇒(b), step 1, `P_0`.** The negation of (b) has `C > 0`, so it does not give `P_0 ≠ ∅` directly (exponent `C = l = 0`). Replace "`P_l≠∅` and `P_{l+1}⊆P_l`" by:
"`P_{l+1}⊆P_l`, as `p≥0`; for `l≥1`, `P_l≠∅` by the negation of (b) with `ε=(l+1)⁻¹`, `C=l`; so also `P_0≠∅`."

**2. (minor, proof) common constants when `n = 0`** (also M06). A minimum over `Fin 0` does not exist; M05 says that `n=0` is trivial, M06 does not. The same fact is needed in both modules, which do not import each other. Put it in `Spaces.lean`, before the freeze:
```lean
/-- Finitely many weakly separated sequences have common constants. -/
theorem exists_common_le_norm_sub {n : ℕ} {L : Fin n → Set ℂ} (h0 : ∀ i, ∀ z ∈ L i, 0 ≤ p z)
    (hs : ∀ i, IsWeaklySeparated p (L i)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ i, ∀ z ∈ L i, ∀ w ∈ L i, z ≠ w →
      ε * Real.exp (-C * p z) ≤ ‖z - w‖
```
Proof: induction on `n` (`ε=C=1` for `n=0`; minimum and maximum in the step).

**3. (minor, proof) details to write for a literal implementer.**
* (b)⇒(a): the induction hypothesis is a statement with `ε≤c`, `C≥κ` fixed, for all `Λ⊆Ω`. In the step `λ∈Λ₁∩D(α,…)`, so `(Λ∖Λ₁)∩D ∪ {λ} ⊆ Λ∩D`, and one cancels `1` in `ℕ∞`. The new family is `Fin.cons Λ₁ L'`.
* (b)⇒(c): the final constants are `A'=2A/ε`, `B'=B+C` (with `p(v₀) ≤ ∑p`). The transposition of `k` and the last index fixes `0`, because both are `≠0`; this is why the denominator contains `v₀`.
* (c)⇒(b), step 4: `ω` is well defined because `k ↦ α_k` is injective, by `|α_j-α_k| > t(α_k) > 0`.
* Step 5: the constants for `X^n` are `A=n+1`, `B=1`.

**4. (checked) the selection argument is correct.**
* `P_m⊄Q`: `Λ∩Q` is finite; a decreasing sequence of nonempty subsets has a common point `z∈Λ`; more than `n+1≥1` points give a second point at distance `<1/(l+1)` for all `l`, so `AccPt z`, with `z∈Q⊆Ω`.
* `t≤s` by `D≥1`, `E≥0`. `closedBall(α_j,s(α_j))⊆Ω` is the field `mem`.
* For `j<k`, `|α_j-α_k| ≤ t(α_k) ≤ s(α_k)` gives `p(α_j) ≤ Dp(α_k)+E`, hence `s(α_j) ≥ t(α_k)`: contradiction.
* `ρ_k≤t(α_k)` uses `l_k≥κD` and `l_k+1≥c⁻¹e^{κE}`: both are in `m₀`.
* `F_k` is finite because `closedBall(α_k,ρ_k)` is compact in `Ω`. `|F_k| ≥ (n+2)-1`.
* Step 3 holds for all `T⊆Λ∖{α}`, also with points of `𝓛`; this makes the case of "distant points" of the paper unnecessary. It is correct for `n=0` (empty products).
* Step 6: the exponent `B((n+1)D+1)` is right (`n+1` nodes with `p ≤ Dp(α_k)+E`, and `α_k`).

**5. (minor, remark) `corollary2_5` and `IsInterpolating.isWeaklySeparated`** have the same conclusion; the second does not need `IsDiscreteIn`. Keep both (they are the two proofs of the paper), and say so in the docstring of `corollary2_5`.
A weakly separated `Λ⊆Ω` has no accumulation points in `Ω` (near `z₀∈Ω`, `p ≤ Dp(z₀)+E`, so the distances are bounded below), so for interpolating sequences discreteness is a consequence.

## Findings, M06
All the inequalities are right. The points that I recomputed:
* (2.1') is applied with `x=β` and `y=w`, and needs only `p(β) ≤ Dp(z)+E`.
* `δ_{k+1}(w) ≤ δ_k(z)/8` uses `p(z) ≤ Dp(w)+E`; both comparisons are available for near points in either order (`le`, `ge`).
* `σ_k=(2/7)(1-8^{-k})`. For `N₂`: `2^{-3k-3} ≤ 1/4 ≤ σ_{k+1}`.
* `S_k`/`S_k`: `max-max/4-max/4 = max/2`. Far: `1/2-2/7=3/14 ≥ 1/8`. `M₁`/`N₂`: `1-4/7-1/8=17/56 ≥ 1/8`. `M₂`/`N₂`: `1/4-1/8=1/8`, exactly what is needed.
* In each case the bound is also `≥ δ_{k+1}` at the other point, so (iii) holds in both orders.
* `subsingleton`: `2r_z ≤ (4/7)u(z) < u(z)`.

**6. (minor, proof)** Add "`n=0`: take `ε₀=C₀=1`" or use finding 2. Add that (ii) for `N₂` uses `σ_{k+1} ≥ 1/4`: now it says only "`δ_{k+1} ≤ 2^{-3k-3}u`", and the bound needed is `σ_{k+1}u`.

**7. (minor, docstring)** `IsSeparatedCover.le_norm_sub` does not state the first half of its docstring. Replace by: "Points of different discs of the covering are at distance at least `a e^{-B p(z)}`, where `z` is the centre of the first one."

**8. (minor, suggestion)** Shape of the induction: fix `ε₀, C₀` and the functions `u, δ_k` outside, and do induction on `k ≤ n` for the union of the `L i` with `(i : ℕ) < k`. An induction on `n` with `IsWeaklySeparated` inside would lose the common constants.

## Findings, M07
**9. (MAJOR, statement) `lemma4_1_i`: `hB : 0 < B` is not used.** `exists_const` holds for all real `B`. My proof in `scratch/rv2_iface.lean` compiles with the warning "`hB` is not explicitly referenced". `GUIDE_impl.md` asks for silent linters and tells the implementer to stop on an unused hypothesis, so fix it before the freeze:
```lean
theorem lemma4_1_i (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω) (h : IsInterpolating Ω p Γ)
    {A : ℝ} (hA : 0 < A) (B : ℝ) :
```
with the same conclusion (stronger than the paper, which has `B > 0`).

**10. (minor, proof) `exists_const`, positivity of the constants.** Baire's theorem may give `m = 0` (for example when `Γ=∅`), and then `C=4m/ρ` and `B'=m` are not positive. Add: "`T_m⊆T_{m+1}`, so we may take `m≥1`."

**11. (minor, proof) `T_m` closed.** The proof in `MR2500512` uses a lemma for ultrafilters that needs a *continuous* majorant (`hcont`). Here `e^{mp}` is not continuous, so that step cannot be copied: use `TauCeti.montel` with `exists_le_of_isCompact`, as M07 says. Replace "which can be adapted" by "which can be adapted, except the proof that the sets are closed".

**12. (minor, structure)** The proofs of M07 use only M03 and M04. `Interpolation.lean` can import `HormanderTraces.Spaces` instead of `Separation`; then correct the table of `README.md`.

Checked without remarks:
* `(2A/ρ)(f₁-f₂)=ω` on `Γ`, with bound `(4m/ρ)Ae^{mp}`.
* `isWeaklySeparated`: `C₂ = C₁C`, final exponent `max(κ,B₂(1+D))>0`.
* `exists_summable`: exponent `2C+4B₁D`; smaller discs stay disjoint; `integrable_one_add_norm` with `2<4`.
* `mono` needs neither `hp` nor `Γ⊆Ω`.

## For NOTEBOOK.md: the paper
What the blueprint says about the paper in M05 is right. M06 does not record the mistakes of the paper; they are N4-N7.

* **N1 (p. 401, Lemma 2.4 (c)⇒(b); gap, real).** `C` is fixed before `𝓛` and `ω` are chosen, and at the end "for any `B>0`, choosing `C=B(nD₀+1)`". So `ω` depends on `B`, and no single `ω` is shown to be outside `X^n`.
  The step fails as written. Let `n=1`, `p(z)=log(1+|z|²)`, and let `Λ` be formed by pairs `{α,α'}` far from each other with `|α-α'|=e^{-mp(α)}`, infinitely many for each `m∈ℕ`. Then (b) fails. For a fixed `C∈ℕ` the paper allows `𝓛` to be formed by points `α^l` of pairs with `m=C+1` and `e^{p(α^l)}>l`.
  Then `ω=1` on `𝓛`, `ω=0` on `Λ∖𝓛`, and `|Δ¹ω| ≤ 2e^{(C+1)∑p}`: `ω∈X^1`. *Fix*: radii `(l+1)⁻¹e^{-lp}` (`C=l→∞`), as in M05.
* **N2 (p. 401; gap).** The selection of `𝓛` ("since `Λ` has no accumulation points … we can extract") is not proved: one needs that the bad points leave every compact set, that `𝓛` is separated, and that the small discs contain no other point of `𝓛`. *Fix*: M05, steps 1 and 2.
* **N3 (p. 401; imprecision).** "We don't need to consider the case where the points are distant" needs a bound for the differences of lower order, hence an induction. *Simplification*: Lagrange's formula and the nearest-points lemma (M05, 3 and 5) give `|Δ^{n-1}ω| ≤ n` for all the tuples at once.
* **N4 (p. 403, `λ∈M₁`, `λ'∈N₂`; wrong constant).** `1-4/7` is `3/7`, not `3/4`: the last bound has to be `εe^{-Cp(λ)}(3/7-2^{-3k})`. It is still enough for `k≥1` (`3/7-1/8=17/56`).
* **N5 (p. 403, `λ∈M₂`, `λ'∈N₂`; wrong inequality).** The last line has `≥2^{-3k-3}εe^{-Cp(λ)}`. It should be `2^{-3k-3}εe^{-C_kp(λ)-B_k}`: as `C_k≥C` and `B_k≥0`, the printed one goes in the wrong direction. The corrected bound is enough.
* **N6 (p. 403, first display; misprint).** `e^{-C_{k+1}p(λ)+B_{k+1}}` should be `e^{-C_{k+1}p(λ)-B_{k+1}}`.
* **N7 (p. 402; imprecision).** "As `r_λ<e^{-Cp(λ)}ε`, it is clear that `D(λ,r_λ)` contains at most one point of each `Λ_j`": this needs `2r_λ ≤ εe^{-Cp(λ)}`. It holds because `r_λ ≤ (2/7)εe^{-Cp(λ)}`; (w2) is also used, to pass from `p` at the point of `Λ_j` to `p(λ)`.
* **N8 (p. 402-403; imprecision).** (iii) is asymmetric in `λ,λ'`, but for `M_i`/`N₂` only the bound with `p(λ)` is discussed. The one with `p(λ')` follows from the choice of `C_{k+1}, B_{k+1}` when `|λ-λ'|≤1`.
* **N9 (p. 400; imprecision).** (a)⇒(b) is not only "by the weak separation": it uses (w2) to compare `p` in the disc with `p` at its centre. The proofs use `D₀≥1`, and (w2) says only `D₀>0`; one can enlarge it.
* **N10 (p. 400, last line; misprint).** "`Λ^n` is invariant by permutation of the `n+1` points" should be "`Δ^n`".
* **N11 (p. 401, estimate of `Δ^{n-1}ω(λ₁,…,λ_{n-1},α^l)`; misprint).** The factors are printed `|α^l-λ_k^l|^{-1}`, with the nearest points; they should be `|α^l-λ_k|^{-1}`, with the given nodes. As printed the product is identically `1`;
  the inequality `≤1` is where the choice of the nearest points is used.
* **N12 (p. 407, Lemma 4.1 in the disc; misprint).** In `D_H(λ,εe^{-Cφ(λ)})={z : ρ(z,λ)<e^{-Cφ(λ)}}` the factor `ε` is missing on the right.
* **Simplification.** In Lemma 2.6 the induction can start at `k=0` with `𝓛_0=∅`; the case `k=1` is then a case of the general step.
* **Remark.** Corollary 2.5 follows directly from Lemma 4.1 (i), without Lemma 2.4, and does not need that `Λ` is discrete.

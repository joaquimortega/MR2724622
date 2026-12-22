/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Defs

/-!
# Algebra of the divided differences

Lagrange's formula for the divided differences with different nodes, their invariance under
permutations of the nodes, the relation with the difference quotient `dslope`, and Newton's
interpolation formula.

See `blueprint/M02_DivDiff.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {ω ω' : ℂ → ℂ} {n : ℕ}

/-- Divided differences only depend on the values at the nodes. -/
theorem divDiff_congr {v : Fin (n + 1) → ℂ} (h : ∀ i, ω (v i) = ω' (v i)) :
    divDiff ω n v = divDiff ω' n v := by
  sorry

/-- **Lagrange's formula** for the divided differences. -/
theorem divDiff_eq_sum {v : Fin (n + 1) → ℂ} (hv : Function.Injective v) :
    divDiff ω n v = ∑ i, ω (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j) := by
  sorry

/-- The divided differences are invariant by permutation of the nodes. -/
theorem divDiff_comp_perm {v : Fin (n + 1) → ℂ} (hv : Function.Injective v)
    (σ : Equiv.Perm (Fin (n + 1))) : divDiff ω n (v ∘ σ) = divDiff ω n v := by
  sorry

/-- The divided differences of order at least one vanish on the constants. -/
theorem divDiff_succ_eq_zero {v : Fin (n + 2) → ℂ} {c : ℂ} (h : ∀ i, ω (v i) = c) :
    divDiff ω (n + 1) v = 0 := by
  sorry

/-- The divided differences of a sequence that vanishes at all the nodes but one. -/
theorem divDiff_eq_of_eq_zero {v : Fin (n + 1) → ℂ} (hv : Function.Injective v)
    (k : Fin (n + 1)) (h : ∀ i, i ≠ k → ω (v i) = 0) :
    divDiff ω n v = ω (v k) / ∏ j ∈ Finset.univ.erase k, (v k - v j) := by
  sorry

/-- The divided differences of order `n + 1` of `ω`, with first node `a`, are those of order `n` of
the difference quotient of `ω` at `a`. -/
theorem divDiff_cons {a : ℂ} {v : Fin (n + 1) → ℂ}
    (hv : Function.Injective (Fin.cons a v : Fin (n + 2) → ℂ)) :
    divDiff ω (n + 1) (Fin.cons a v) = divDiff (dslope ω a) n v := by
  sorry

/-- The Newton polynomial
`Δ⁰ω(α₀) + Δ¹ω(α₀, α₁)(z - α₀) + ⋯ + Δⁿω(α₀, …, αₙ)(z - α₀)⋯(z - αₙ₋₁)`. -/
def newtonPoly (ω : ℂ → ℂ) : (n : ℕ) → (Fin (n + 1) → ℂ) → ℂ → ℂ
  | 0, v, _ => ω (v 0)
  | n + 1, v, z => newtonPoly ω n (fun i ↦ v i.castSucc) z +
      divDiff ω (n + 1) v * ∏ i : Fin (n + 1), (z - v i.castSucc)

/-- The Newton polynomial interpolates the values of `ω` at the nodes. -/
theorem newtonPoly_apply {v : Fin (n + 1) → ℂ} (hv : Function.Injective v) (i : Fin (n + 1)) :
    newtonPoly ω n v (v i) = ω (v i) := by
  sorry

/-- The Newton polynomial is entire. -/
theorem differentiable_newtonPoly (ω : ℂ → ℂ) (n : ℕ) (v : Fin (n + 1) → ℂ) :
    Differentiable ℂ (newtonPoly ω n v) := by
  sorry

end HormanderTraces

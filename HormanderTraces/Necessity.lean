/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Separation
public import HormanderTraces.Covering

/-!
# Necessity in the Main Theorem

Section 3 of the paper.

See `blueprint/M08_Necessity.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω Λ : Set ℂ} {p : ℂ → ℝ} {n : ℕ}

/-- A sequence with the growth of the weight that is constant in each disc of the covering belongs
to all the spaces `X^k_p(Λ)`. -/
theorem IsSeparatedCover.mem_diffSpace {L : Fin n → Set ℂ} {S : Set ℂ} {r : ℂ → ℝ}
    {a B c κ D E : ℝ} (hc : LocalControl Ω p c κ D E) (hL : ∀ i, L i ⊆ Ω)
    (h : IsSeparatedCover p L S r a B c κ) {ω : ℂ → ℂ} (hω : ω ∈ growthSpace p (⋃ i, L i))
    (hconst : ∀ z ∈ S, ∀ x ∈ (⋃ i, L i) ∩ ball z (r z), ∀ y ∈ (⋃ i, L i) ∩ ball z (r z), ω x = ω y)
    (k : ℕ) : ω ∈ diffSpace divDiff p (⋃ i, L i) k := by
  sorry

/-- **Necessity in the Main Theorem**: if `R_Λ(A_p) = X^n_p(Λ)`, then `Λ` is the union of `n + 1`
interpolating sequences. -/
theorem exists_iUnion_isInterpolating (hp : IsHormanderWeight Ω p) (hΛ : IsDiscreteIn Λ Ω)
    (h : traceSpace Ω p Λ = diffSpace divDiff p Λ n) :
    ∃ L : Fin (n + 1) → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsInterpolating Ω p (L i) := by
  sorry

end HormanderTraces

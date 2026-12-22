/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Defs

/-!
# Weights

The weights of the paper in the plane and in the disc are weights in the sense of Hörmander, and the
local comparison of the values of a weight (`LocalControl`), which replaces the condition (w2).

See `blueprint/M01_Weight.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω K : Set ℂ} {p φ : ℂ → ℝ} {c κ D E c' κ' : ℝ}

/-- Quantitative form of the condition (w2) for a weight on `Ω`: if `z ∈ Ω` and
`|w - z| ≤ c e^{-κ p(z)}`, then `w ∈ Ω`, and `p(z)` and `p(w)` are comparable. -/
structure LocalControl (Ω : Set ℂ) (p : ℂ → ℝ) (c κ D E : ℝ) : Prop where
  c_pos : 0 < c
  c_le_one : c ≤ 1
  κ_pos : 0 < κ
  one_le_D : 1 ≤ D
  E_nonneg : 0 ≤ E
  nonneg : ∀ z ∈ Ω, 0 ≤ p z
  mem : ∀ z ∈ Ω, ∀ w, ‖w - z‖ ≤ c * Real.exp (-κ * p z) → w ∈ Ω
  le : ∀ z ∈ Ω, ∀ w, ‖w - z‖ ≤ c * Real.exp (-κ * p z) → p w ≤ D * p z + E
  ge : ∀ z ∈ Ω, ∀ w, ‖w - z‖ ≤ c * Real.exp (-κ * p z) → p z ≤ D * p w + E

/-- The radius of the comparison can be reduced. -/
theorem LocalControl.mono (h : LocalControl Ω p c κ D E) (hc' : 0 < c') (hc : c' ≤ c)
    (hκ : κ ≤ κ') : LocalControl Ω p c' κ' D E := by
  sorry

/-- A weight has local control for some constants. -/
theorem IsHormanderWeight.exists_localControl (hp : IsHormanderWeight Ω p) :
    ∃ c κ D E : ℝ, LocalControl Ω p c κ D E := by
  sorry

/-- The weights of the paper in the plane are weights in the sense of Hörmander. -/
theorem IsWeight.isHormanderWeight (hp : IsWeight p) : IsHormanderWeight univ p := by
  sorry

/-- The weights of the paper in the disc are weights in the sense of Hörmander. -/
theorem IsDiscWeight.isHormanderWeight (hφ : IsDiscWeight φ) :
    IsHormanderWeight (ball 0 1) φ := by
  sorry

/-- `1 + |z| ≤ A e^{B p(z)}`: the form in which the condition (w1) is used. -/
theorem IsHormanderWeight.exists_one_add_norm_le (hp : IsHormanderWeight Ω p) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 < B ∧ ∀ z ∈ Ω, 1 + ‖z‖ ≤ A * Real.exp (B * p z) := by
  sorry

/-- A weight is bounded on the compact subsets of `Ω`. -/
theorem IsHormanderWeight.exists_le_of_isCompact (hp : IsHormanderWeight Ω p) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ M : ℝ, ∀ z ∈ K, p z ≤ M := by
  sorry

/-- A discrete subset of `Ω` has finitely many points in each compact subset of `Ω`. -/
theorem IsDiscreteIn.finite_inter {Λ : Set ℂ} (hΛ : IsDiscreteIn Λ Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : (Λ ∩ K).Finite := by
  sorry

/-- A subset of a discrete subset is discrete. -/
theorem IsDiscreteIn.mono {Λ Λ' : Set ℂ} (hΛ : IsDiscreteIn Λ Ω) (h : Λ' ⊆ Λ) :
    IsDiscreteIn Λ' Ω := by
  sorry

end HormanderTraces

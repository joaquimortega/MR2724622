/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Algebra

/-!
# The spaces `X^n_p(Λ)`

Remark 1.3 (the inclusions between the spaces) and Remark 2.3 (they coincide if `Λ` is weakly
separated).

See `blueprint/M04_Spaces.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω Λ : Set ℂ} {p : ℂ → ℝ}

/-- `X^0_p(Λ) = A_p(Λ)`. -/
theorem diffSpace_zero (p : ℂ → ℝ) (Λ : Set ℂ) :
    diffSpace divDiff p Λ 0 = growthSpace p Λ := by
  sorry

/-- **Remark 1.3**: `X^{n+1}_p(Λ) ⊆ X^n_p(Λ)`. -/
theorem remark1_3 (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω) (n : ℕ) :
    diffSpace divDiff p Λ (n + 1) ⊆ diffSpace divDiff p Λ n := by
  sorry

/-- The spaces `X^n_p(Λ)` decrease with `n`. -/
theorem diffSpace_antitone (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω) :
    Antitone (diffSpace divDiff p Λ) := by
  sorry

/-- In a weakly separated sequence, different points satisfy `|z - w| ≥ ε e^{-C p(z)}`. -/
theorem IsWeaklySeparated.exists_le_norm_sub (h : IsWeaklySeparated p Λ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε * Real.exp (-C * p z) ≤ ‖z - w‖ := by
  sorry

/-- Finitely many weakly separated sequences have common constants. -/
theorem exists_common_le_norm_sub {n : ℕ} {L : Fin n → Set ℂ} (h0 : ∀ i, ∀ z ∈ L i, 0 ≤ p z)
    (hs : ∀ i, IsWeaklySeparated p (L i)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ i, ∀ z ∈ L i, ∀ w ∈ L i, z ≠ w →
      ε * Real.exp (-C * p z) ≤ ‖z - w‖ := by
  sorry

/-- Conversely, such a lower bound gives the weak separation. -/
theorem isWeaklySeparated_of_le_norm_sub {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (h : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε * Real.exp (-C * p z) ≤ ‖z - w‖) :
    IsWeaklySeparated p Λ := by
  sorry

/-- **Remark 2.3**: if `Λ` is weakly separated, then `X^n_p(Λ) = X^0_p(Λ)` for all `n`. -/
theorem remark2_3 (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω) (h : IsWeaklySeparated p Λ) (n : ℕ) :
    diffSpace divDiff p Λ n = diffSpace divDiff p Λ 0 := by
  sorry

end HormanderTraces

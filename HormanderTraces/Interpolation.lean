/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Separation
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Interpolating sequences: uniform interpolation and summability

Lemma 4.1, quoted in the paper from Berenstein and Gay, *Complex Analysis and Special Topics in
Harmonic Analysis*, Lemma 2.2.6, is proved here. The open mapping theorem for (LF)-spaces is
replaced by Baire's theorem in the Banach space of the values and by Montel's theorem.

See `blueprint/M07_Interpolation.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω Γ : Set ℂ} {p : ℂ → ℝ}

/-- Lemma 4.1 (i), with constants that are linear in the bound of the values. -/
theorem IsInterpolating.exists_const (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω)
    (h : IsInterpolating Ω p Γ) (B : ℝ) :
    ∃ C B' : ℝ, 0 < C ∧ 0 < B' ∧ ∀ A : ℝ, 0 ≤ A → ∀ ω : ℂ → ℂ,
      (∀ z ∈ Γ, ‖ω z‖ ≤ A * Real.exp (B * p z)) →
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ C * A * Real.exp (B' * p z)) ∧
        ∀ z ∈ Γ, f z = ω z := by
  sorry

/-- **Lemma 4.1 (i)**: uniform interpolation. -/
theorem lemma4_1_i (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω) (h : IsInterpolating Ω p Γ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ A' B' : ℝ, 0 < A' ∧ 0 < B' ∧ ∀ ω : ℂ → ℂ,
      (∀ z ∈ Γ, ‖ω z‖ * Real.exp (-B * p z) ≤ A) →
      ∃ f ∈ hormanderAlgebra Ω p, (∀ z ∈ Ω, ‖f z‖ * Real.exp (-B' * p z) ≤ A') ∧
        ∀ z ∈ Γ, f z = ω z := by
  sorry

/-- An interpolating sequence is weakly separated; here it is not assumed to be discrete, and this
is the proof indicated after Lemma 4.1. -/
theorem IsInterpolating.isWeaklySeparated (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω)
    (h : IsInterpolating Ω p Γ) : IsWeaklySeparated p Γ := by
  sorry

/-- For a weakly separated sequence, `∑ e^{-C p(γ)} < ∞` for some `C > 0`. -/
theorem IsWeaklySeparated.exists_summable (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω)
    (h : IsWeaklySeparated p Γ) :
    ∃ C : ℝ, 0 < C ∧ Summable fun z : Γ ↦ Real.exp (-C * p z) := by
  sorry

/-- **Lemma 4.1 (ii)**: for an interpolating sequence `Γ`, `∑ e^{-C p(γ)} < ∞` for some `C > 0`. -/
theorem lemma4_1_ii (hp : IsHormanderWeight Ω p) (hΓ : Γ ⊆ Ω) (h : IsInterpolating Ω p Γ) :
    ∃ C : ℝ, 0 < C ∧ Summable fun z : Γ ↦ Real.exp (-C * p z) := by
  sorry

/-- A subset of an interpolating sequence is interpolating. -/
theorem IsInterpolating.mono {Γ' : Set ℂ} (h : IsInterpolating Ω p Γ) (hΓ : Γ' ⊆ Γ) :
    IsInterpolating Ω p Γ' := by
  sorry

end HormanderTraces

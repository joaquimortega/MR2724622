/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Spaces

/-!
# Unions of weakly separated sequences

Lemma 2.4 and Corollary 2.5.

See `blueprint/M05_Separation.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω Λ : Set ℂ} {p : ℂ → ℝ} {n : ℕ}

/-- The condition (b) of Lemma 2.4: for some `ε, C > 0` the discs `D(λ, ε e^{-C p(λ)})`, `λ ∈ Λ`,
have at most `n` points of `Λ`. -/
def HasFewNeighbours (p : ℂ → ℝ) (Λ : Set ℂ) (n : ℕ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z ∈ Λ, (Λ ∩ ball z (ε * Real.exp (-C * p z))).encard ≤ n

/-- (a) ⇒ (b) in Lemma 2.4. -/
theorem hasFewNeighbours_of_iUnion (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω)
    {L : Fin n → Set ℂ} (hL : Λ = ⋃ i, L i) (hs : ∀ i, IsWeaklySeparated p (L i)) :
    HasFewNeighbours p Λ n := by
  sorry

/-- (b) ⇒ (a) in Lemma 2.4. -/
theorem HasFewNeighbours.exists_iUnion (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω)
    (h : HasFewNeighbours p Λ n) :
    ∃ L : Fin n → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsWeaklySeparated p (L i) := by
  sorry

/-- (b) ⇒ (c) in Lemma 2.4. -/
theorem HasFewNeighbours.diffSpace_eq (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω)
    (h : HasFewNeighbours p Λ (n + 1)) :
    diffSpace divDiff p Λ n = diffSpace divDiff p Λ (n + 1) := by
  sorry

/-- (c) ⇒ (b) in Lemma 2.4. -/
theorem hasFewNeighbours_of_diffSpace_eq (hp : IsHormanderWeight Ω p) (hΛ : IsDiscreteIn Λ Ω)
    (h : diffSpace divDiff p Λ n = diffSpace divDiff p Λ (n + 1)) :
    HasFewNeighbours p Λ (n + 1) := by
  sorry

/-- **Lemma 2.4**: for `n ≥ 1`, `Λ` is the union of `n` weakly separated sequences if and only if
for some `ε, C > 0` the discs `D(λ, ε e^{-C p(λ)})`, `λ ∈ Λ`, have at most `n` points of `Λ`, if and
only if `X^{n-1}_p(Λ) = X^n_p(Λ)`. -/
theorem lemma2_4 (hp : IsHormanderWeight Ω p) (hΛ : IsDiscreteIn Λ Ω) (hn : 1 ≤ n) :
    List.TFAE [∃ L : Fin n → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsWeaklySeparated p (L i),
      ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z ∈ Λ, (Λ ∩ ball z (ε * Real.exp (-C * p z))).encard ≤ n,
      diffSpace divDiff p Λ (n - 1) = diffSpace divDiff p Λ n] := by
  sorry

/-- **Corollary 2.5**: an interpolating sequence is weakly separated. This is the proof of the
paper; `IsInterpolating.isWeaklySeparated` is the other one, from Lemma 4.1 (i), and it does not
assume that `Λ` is discrete. -/
theorem corollary2_5 (hp : IsHormanderWeight Ω p) (hΛ : IsDiscreteIn Λ Ω)
    (h : IsInterpolating Ω p Λ) : IsWeaklySeparated p Λ := by
  sorry

end HormanderTraces

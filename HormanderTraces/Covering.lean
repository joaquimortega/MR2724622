/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Spaces

/-!
# The covering of a union of weakly separated sequences

Lemma 2.6.

See `blueprint/M06_Covering.md`.
-/

open Metric Set Filter Topology
open scoped ComplexConjugate

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω : Set ℂ} {p : ℂ → ℝ} {n : ℕ} {L : Fin n → Set ℂ}

/-- The discs `D(λ, r_λ)`, `λ ∈ S`, are a covering of `⋃ i, L i` as in Lemma 2.6: they have centres
in `⋃ i, L i`, radii `0 < r_λ ≤ c e^{-κ p(λ)}`, mutual distances at least `a e^{-B p(λ)}`, and each
one has at most one point of each `L i`. -/
structure IsSeparatedCover (p : ℂ → ℝ) (L : Fin n → Set ℂ) (S : Set ℂ) (r : ℂ → ℝ)
    (a B c κ : ℝ) : Prop where
  a_pos : 0 < a
  B_pos : 0 < B
  subset : S ⊆ ⋃ i, L i
  cover : ⋃ i, L i ⊆ ⋃ z ∈ S, ball z (r z)
  le_radius : ∀ z ∈ S, a * Real.exp (-B * p z) ≤ r z
  radius_le : ∀ z ∈ S, r z ≤ c * Real.exp (-κ * p z)
  separated : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → a * Real.exp (-B * p z) + r z + r w ≤ ‖z - w‖
  subsingleton : ∀ i, ∀ z ∈ S, (L i ∩ ball z (r z)).Subsingleton

/-- Lemma 2.6, with radii as small as we want. -/
theorem exists_isSeparatedCover (hp : IsHormanderWeight Ω p) (hL : ∀ i, L i ⊆ Ω)
    (hs : ∀ i, IsWeaklySeparated p (L i)) {c κ : ℝ} (hc : 0 < c) :
    ∃ (S : Set ℂ) (r : ℂ → ℝ) (a B : ℝ), IsSeparatedCover p L S r a B c κ := by
  sorry

/-- The centre of a disc of the covering is a point of the sequence in this disc, and the points of
different discs are at distance at least `a e^{-B p(λ)}`. -/
theorem IsSeparatedCover.le_norm_sub {S : Set ℂ} {r : ℂ → ℝ} {a B c κ : ℝ}
    (h : IsSeparatedCover p L S r a B c κ) {z w x y : ℂ} (hz : z ∈ S) (hw : w ∈ S) (hzw : z ≠ w)
    (hx : x ∈ ball z (r z)) (hy : y ∈ ball w (r w)) :
    a * Real.exp (-B * p z) ≤ ‖x - y‖ := by
  sorry

/-- **Lemma 2.6**: a union of `n` weakly separated sequences is covered by discs `D_λ = D(λ, r_λ)`
with centres in a subsequence, which are far from each other and have at most one point of each of
the `n` sequences. -/
theorem lemma2_6 (hp : IsHormanderWeight Ω p) (hL : ∀ i, L i ⊆ Ω)
    (hs : ∀ i, IsWeaklySeparated p (L i)) :
    ∃ (a b B₁ B₂ ε : ℝ) (S : Set ℂ) (r : ℂ → ℝ), 0 < a ∧ 0 < b ∧ 0 < B₁ ∧ 0 < B₂ ∧ 0 < ε ∧
      S ⊆ ⋃ i, L i ∧ (⋃ i, L i ⊆ ⋃ z ∈ S, ball z (r z)) ∧
      (∀ z ∈ S, a * ε * Real.exp (-B₁ * p z) ≤ r z ∧ r z ≤ b * ε * Real.exp (-B₂ * p z)) ∧
      (∀ z ∈ S, ∀ w ∈ S, z ≠ w → ∀ x ∈ ball z (r z), ∀ y ∈ ball w (r w),
        a * ε * Real.exp (-B₁ * p z) ≤ dist x y) ∧
      ∀ i, ∀ z ∈ S, (L i ∩ ball z (r z)).encard ≤ 1 := by
  sorry

end HormanderTraces

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Spaces

/-!
# The covering of a union of weakly separated sequences

Lemma 2.6 of the paper: a union of `n` weakly separated sequences is covered by discs
`D(λ, r_λ)`, with centres `λ` in the union and `r_λ` small, which are far from each other and have
at most one point of each sequence.

The proof is by induction on `n`. The discs of the previous step which come close to the new
sequence are enlarged a little, and new small discs are centred at the points of the new sequence
which stay outside. The radii are bounded by `2/7 (1 - q) u(z)`, where `u(z) = ε e^{-C p(z)}` is the
scale of separation and `q = 8^{-k}` after `k` steps, so that they never exceed `2/7 u(z)`.

See `blueprint/M06_Covering.md`.
-/

open Metric Set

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

/-! ### The inductive step -/

/-- Two centres of the previous step: the radii grow by at most `δ / 4`. -/
private lemma old_old {d δz δw δ'z δ'w Rz Rw R'z R'w : ℝ} (hδz : 0 ≤ δz)
    (hz : δz + Rz + Rw ≤ d) (hw : δw + Rz + Rw ≤ d) (h'z : δ'z ≤ δz / 8) (h'w : δ'w ≤ δw / 8)
    (hRz : R'z ≤ Rz + δz / 4) (hRw : R'w ≤ Rw + δw / 4) :
    δ'z + R'z + R'w ≤ d ∧ δ'w + R'z + R'w ≤ d := by
  constructor <;> linarith

/-- Two centres which are far from each other. -/
private lemma far_far {d uz uw δ'z δ'w R'z R'w : ℝ} (hz : uz ≤ d) (hw : uw ≤ d)
    (huz : 0 ≤ uz) (h'z : δ'z ≤ uz / 8) (h'w : δ'w ≤ uw / 8)
    (hRz : R'z ≤ 2 / 7 * uz) (hRw : R'w ≤ 2 / 7 * uw) :
    δ'z + R'z + R'w ≤ d ∧ δ'w + R'z + R'w ≤ d := by
  constructor <;> linarith

/-- An old centre whose disc meets the new sequence, and a new centre near to it. -/
private lemma meet_new {d uz δ'z δ'w R'z : ℝ} (huz : 0 ≤ uz) (hd : uz - R'z ≤ d)
    (hR : R'z ≤ 2 / 7 * uz) (h'z : δ'z ≤ uz / 8) (h'w : δ'w ≤ uz / 8) :
    δ'z + R'z + δ'w ≤ d ∧ δ'w + R'z + δ'w ≤ d := by
  constructor <;> linarith

/-- An old centre whose disc does not meet the new sequence, and a new centre near to it. -/
private lemma miss_new {d δz δ'z δ'w Rz : ℝ} (hd : Rz + δz / 4 ≤ d) (h'z : δ'z ≤ δz / 8)
    (h'w : δ'w ≤ δz / 8) : δ'z + Rz + δ'w ≤ d ∧ δ'w + Rz + δ'w ≤ d := by
  constructor <;> linarith

/-- An old centre `z` and a new centre `w`, that is, a point of the new sequence `Λ'` outside the
disc `D(z, Rz + δz / 4)`. The radius `r` of the new disc at `z` is `Rz + δz / 4` if this disc meets
`Λ'`, and `Rz` otherwise. -/
private lemma old_new {Λ' : Set ℂ} {z w : ℂ} {uz uw δz δ'z δ'w Rz r q : ℝ} (hq1 : q ≤ 1)
    (huz : 0 ≤ uz) (hδu : δz ≤ q * uz) (hδδ : δ'z ≤ δz / 8) (h'z : δ'z ≤ uz / 8)
    (h'w : δ'w ≤ uw / 8) (hr : r ≤ 2 / 7 * uz) (hrw : δ'w ≤ 2 / 7 * uw)
    (hnear : ‖z - w‖ < uz ∨ ‖z - w‖ < uw → δ'w ≤ δz / 8)
    (hsep : ∀ x ∈ Λ', ∀ y ∈ Λ', x ≠ y → ‖x - z‖ < uz → uz ≤ ‖x - y‖)
    (hw : w ∈ Λ') (hwz : w ∉ ball z (Rz + δz / 4))
    (hmeet : (∃ β ∈ Λ', β ∈ ball z (Rz + δz / 4)) → r = Rz + δz / 4)
    (hmiss : (¬ ∃ β ∈ Λ', β ∈ ball z (Rz + δz / 4)) → r = Rz) :
    δ'z + r + δ'w ≤ ‖z - w‖ ∧ δ'w + r + δ'w ≤ ‖z - w‖ := by
  by_cases hf : uz ≤ ‖z - w‖ ∧ uw ≤ ‖z - w‖
  · exact far_far hf.1 hf.2 huz h'z h'w hr hrw
  have h'wz : δ'w ≤ δz / 8 := hnear (by rwa [not_and_or, not_le, not_le] at hf)
  by_cases hM : ∃ β ∈ Λ', β ∈ ball z (Rz + δz / 4)
  · have hr' := hmeet hM
    obtain ⟨β, hβ, hβz⟩ := hM
    have hβw : β ≠ w := by
      rintro rfl
      exact hwz hβz
    rw [← hr', mem_ball, dist_eq_norm] at hβz
    have h1 := hsep β hβ w hw hβw (by linarith)
    have h2 := norm_sub_le_norm_sub_add_norm_sub β z w
    have h3 := mul_le_of_le_one_left huz hq1
    exact meet_new huz (by linarith) hr h'z (by linarith)
  · rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hwz
    rw [hmiss hM]
    exact miss_new hwz hδδ h'wz

/-- The new radius `r` of an old centre, between `Rz` and `Rz + δz / 4`. -/
private lemma old_radius {δz δ'z Rz r uz q : ℝ} (hδ : 0 < δz) (hRz : δz ≤ Rz)
    (hRu : Rz ≤ 2 / 7 * (1 - q) * uz) (hr : Rz ≤ r) (hr' : r ≤ Rz + δz / 4) (hδu : δz ≤ q * uz)
    (hδδ : δ'z ≤ δz / 8) : δ'z ≤ r ∧ r ≤ 2 / 7 * (1 - q / 8) * uz := by
  constructor <;> linarith

/-- The radius `δ'w` of a new centre. -/
private lemma new_radius {δ'w uw q : ℝ} (hq1 : q ≤ 1) (huw : 0 ≤ uw) (h'w : δ'w ≤ uw / 8) :
    δ'w ≤ 2 / 7 * (1 - q / 8) * uw := by
  linarith [mul_le_mul_of_nonneg_right hq1 huw]

/-- The new discs cover `U ∪ Λ'`: the old discs are not smaller, a point of `Λ'` in some disc
`D(z, Rz + δz / 4)` is covered by the enlarged disc, and the other points of `Λ'` are new
centres. -/
private lemma union_subset_biUnion_ball {U Λ' S N : Set ℂ} {δ R R' : ℂ → ℝ}
    (hcov : U ⊆ ⋃ z ∈ S, ball z (R z)) (hRR' : ∀ z ∈ S, R z ≤ R' z)
    (hmeet : ∀ z ∈ S, ∀ x ∈ Λ', x ∈ ball z (R z + δ z / 4) → R' z = R z + δ z / 4)
    (hN : ∀ x ∈ Λ', (∀ z ∈ S, x ∉ ball z (R z + δ z / 4)) → x ∈ N) (hpos : ∀ x ∈ N, 0 < R' x) :
    U ∪ Λ' ⊆ ⋃ z ∈ S ∪ N, ball z (R' z) := by
  rintro x (hx | hx)
  · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion₂.2 ⟨z, Or.inl hz, ball_subset_ball (hRR' z hz) hxz⟩
  by_cases h : ∃ z ∈ S, x ∈ ball z (R z + δ z / 4)
  · obtain ⟨z, hz, hxz⟩ := h
    exact mem_iUnion₂.2 ⟨z, Or.inl hz, (hmeet z hz x hx hxz).symm ▸ hxz⟩
  · have hxN : x ∈ N := hN x hx fun z hz hxz ↦ h ⟨z, hz, hxz⟩
    exact mem_iUnion₂.2 ⟨x, Or.inr hxN, mem_ball_self (hpos x hxN)⟩

/-- The inductive step of Lemma 2.6: from a covering of `U` to a covering of `U ∪ Λ'`. The radii
`R`, between `δ` and `2/7 (1 - q) u`, are replaced by radii between `δ'` and `2/7 (1 - q / 8) u`. -/
private lemma cover_step {U Λ' S : Set ℂ} {δ δ' u R : ℂ → ℝ} {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (hU : U ⊆ Ω) (hΛ' : Λ' ⊆ Ω) (hS : S ⊆ U) (hcov : U ⊆ ⋃ z ∈ S, ball z (R z))
    (hR : ∀ z ∈ S, δ z ≤ R z ∧ R z ≤ 2 / 7 * (1 - q) * u z)
    (hsepS : ∀ z ∈ S, ∀ w ∈ S, z ≠ w → δ z + R z + R w ≤ ‖z - w‖)
    (hδ' : ∀ z ∈ Ω, 0 < δ' z) (hδu : ∀ z ∈ Ω, δ z ≤ q * u z) (hδδ : ∀ z ∈ Ω, δ' z ≤ δ z / 8)
    (hnear : ∀ z ∈ Ω, ∀ w ∈ Ω, ‖z - w‖ < u z ∨ ‖z - w‖ < u w → δ' w ≤ δ z / 8)
    (hsep : ∀ z ∈ Ω, ∀ x ∈ Λ', ∀ y ∈ Λ', x ≠ y → ‖x - z‖ < u z → u z ≤ ‖x - y‖) :
    ∃ (S' : Set ℂ) (R' : ℂ → ℝ), S' ⊆ U ∪ Λ' ∧ U ∪ Λ' ⊆ ⋃ z ∈ S', ball z (R' z) ∧
      (∀ z ∈ S', δ' z ≤ R' z ∧ R' z ≤ 2 / 7 * (1 - q / 8) * u z) ∧
      ∀ z ∈ S', ∀ w ∈ S', z ≠ w → δ' z + R' z + R' w ≤ ‖z - w‖ := by
  classical
  -- the old centres whose disc meets `Λ'`, the new centres, and the new radii
  set M : Set ℂ := {z | ∃ β ∈ Λ', β ∈ ball z (R z + δ z / 4)}
  set N : Set ℂ := {w | w ∈ Λ' ∧ ∀ z ∈ S, w ∉ ball z (R z + δ z / 4)}
  set R' : ℂ → ℝ := fun z ↦ if z ∈ S then (if z ∈ M then R z + δ z / 4 else R z) else δ' z
    with hR'
  have hSΩ : S ⊆ Ω := hS.trans hU
  have hNΩ : N ⊆ Ω := fun w hw ↦ hΛ' hw.1
  have hδ0 : ∀ z ∈ Ω, 0 < δ z := fun z hz ↦ by linarith [hδ' z hz, hδδ z hz]
  have hu0 : ∀ z ∈ Ω, 0 < u z := fun z hz ↦
    pos_of_mul_pos_right ((hδ0 z hz).trans_le (hδu z hz)) hq.le
  have hδ'u : ∀ z ∈ Ω, δ' z ≤ u z / 8 := fun z hz ↦ by
    have := mul_le_of_le_one_left (hu0 z hz).le hq1
    linarith [hδδ z hz, hδu z hz]
  have hNS : ∀ w ∈ N, w ∉ S := by
    intro w hw hwS
    refine hw.2 w hwS (mem_ball_self ?_)
    linarith [(hR w hwS).1, hδ0 w (hSΩ hwS)]
  have hRS : ∀ z ∈ S, R z ≤ R' z ∧ R' z ≤ R z + δ z / 4 := by
    intro z hz
    have := hδ0 z (hSΩ hz)
    simp only [hR', ite_eq_left hz]
    split_ifs <;> constructor <;> linarith
  have hRM : ∀ z ∈ S, z ∈ M → R' z = R z + δ z / 4 := fun z hz hzM ↦ by
    simp only [hR', ite_eq_left hz, ite_eq_left hzM]
  have hRN : ∀ w ∈ N, R' w = δ' w := fun w hw ↦ by simp only [hR', ite_eq_right (hNS w hw)]
  -- the bounds of the new radii
  have hb : ∀ z ∈ S ∪ N, δ' z ≤ R' z ∧ R' z ≤ 2 / 7 * (1 - q / 8) * u z := by
    rintro z (hz | hz)
    · exact old_radius (hδ0 z (hSΩ hz)) (hR z hz).1 (hR z hz).2 (hRS z hz).1 (hRS z hz).2
        (hδu z (hSΩ hz)) (hδδ z (hSΩ hz))
    · rw [hRN z hz]
      exact ⟨le_rfl, new_radius hq1 (hu0 z (hNΩ hz)).le (hδ'u z (hNΩ hz))⟩
  have h27 : ∀ z ∈ S ∪ N, R' z ≤ 2 / 7 * u z := by
    intro z hz
    have := mul_nonneg hq.le (hu0 z (union_subset hSΩ hNΩ hz)).le
    linarith [(hb z hz).2]
  -- the separation of an old centre and a new one
  have hSN : ∀ z ∈ S, ∀ w ∈ N,
      δ' z + R' z + R' w ≤ ‖z - w‖ ∧ δ' w + R' z + R' w ≤ ‖z - w‖ := by
    intro z hz w hw
    have hzΩ := hSΩ hz
    have hwΩ := hNΩ hw
    rw [hRN w hw]
    exact old_new hq1 (hu0 z hzΩ).le (hδu z hzΩ) (hδδ z hzΩ) (hδ'u z hzΩ)
      (hδ'u w hwΩ) (h27 z (Or.inl hz)) (hRN w hw ▸ h27 w (Or.inr hw)) (hnear z hzΩ w hwΩ)
      (hsep z hzΩ) hw.1 (hw.2 z hz) (hRM z hz) fun h ↦ by
        simp only [hR', ite_eq_left hz, ite_eq_right (show z ∉ M from h)]
  have hcov' : U ∪ Λ' ⊆ ⋃ z ∈ S ∪ N, ball z (R' z) :=
    union_subset_biUnion_ball hcov (fun z hz ↦ (hRS z hz).1)
      (fun z hz x hx hxz ↦ hRM z hz ⟨x, hx, hxz⟩) (fun x hx h ↦ ⟨hx, h⟩)
      fun x hx ↦ (hRN x hx).symm ▸ hδ' x (hNΩ hx)
  refine ⟨S ∪ N, R', union_subset_union hS fun w hw ↦ hw.1, hcov', hb, ?_⟩
  rintro z (hz | hz) w (hw | hw) hzw
  · have h := hsepS w hw z hz hzw.symm
    rw [norm_sub_rev] at h
    exact (old_old (hδ0 z (hSΩ hz)).le (hsepS z hz w hw hzw) (by linarith)
      (hδδ z (hSΩ hz)) (hδδ w (hSΩ hw)) (hRS z hz).2 (hRS w hw).2).1
  · exact (hSN z hz w hw).1
  · have := (hSN w hw z hz).2
    rw [norm_sub_rev]
    linarith
  · have hzΩ := hNΩ hz
    have hwΩ := hNΩ hw
    have h1 : u z ≤ ‖z - w‖ := by
      by_contra h
      exact h (hsep z hzΩ z hz.1 w hw.1 hzw (by simpa using hu0 z hzΩ))
    have h2 : u w ≤ ‖z - w‖ := by
      by_contra h
      rw [norm_sub_rev] at h
      exact h (hsep w hwΩ w hw.1 z hz.1 hzw.symm (by simpa using hu0 w hwΩ))
    exact (far_far h1 h2 (hu0 z hzΩ).le (hδ'u z hzΩ) (hδ'u w hwΩ)
      (h27 z (Or.inr hz)) (h27 w (Or.inr hw))).1

/-! ### Lemma 2.6 -/

/-- The separation (2.1') at the scale `u(z) = ε e^{-C p(z)}`: if `x ≠ y` belong to a sequence with
`|x - y| ≥ ε₀ e^{-C₀ p(x)}`, and `x` is in the disc `D(z, u(z))`, then `|x - y| ≥ u(z)`. -/
private lemma le_norm_sub_of_norm_sub_lt {c κ D E ε C ε₀ C₀ : ℝ} {M : Set ℂ}
    (hl : LocalControl Ω p c κ D E) (hε : 0 ≤ ε) (hεc : ε ≤ c)
    (hεε₀ : ε ≤ ε₀ * Real.exp (-C₀ * E)) (hκC : κ ≤ C) (hC₀C : C₀ * D ≤ C) (hε₀ : 0 ≤ ε₀)
    (hC₀ : 0 ≤ C₀) (hM : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → ε₀ * Real.exp (-C₀ * p x) ≤ ‖x - y‖)
    {z x y : ℂ} (hz : z ∈ Ω) (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y)
    (hxz : ‖x - z‖ < ε * Real.exp (-C * p z)) : ε * Real.exp (-C * p z) ≤ ‖x - y‖ := by
  have hpz := hl.nonneg z hz
  have hpx : p x ≤ D * p z + E :=
    hl.le z hz x (hxz.le.trans (mul_exp_neg_mul_le hε hεc hκC hpz))
  calc ε * Real.exp (-C * p z) ≤ ε₀ * Real.exp (-C₀ * E) * Real.exp (-(C₀ * D) * p z) :=
        mul_exp_neg_mul_le hε hεε₀ hC₀C hpz
    _ ≤ ε₀ * Real.exp (-C₀ * p x) := mul_exp_neg_mul_le_of_le_mul_add hε₀ hC₀ hpx
    _ ≤ ‖x - y‖ := hM x hx y hy hxy

/-- The induction of Lemma 2.6 on the number `m` of sequences. The sequences `M i` are separated at
the scale `u(z) = ε e^{-C p(z)}`; the radii are between `a e^{-B p}` and `2/7 (1 - q) u`. -/
private lemma exists_cover_iUnion {c κ D E ε C : ℝ} (hl : LocalControl Ω p c κ D E)
    (hε : 0 < ε) (hεc : ε ≤ c) (hκC : κ ≤ C) (m : ℕ) (M : Fin m → Set ℂ) (hMΩ : ∀ i, M i ⊆ Ω)
    (hM : ∀ i, ∀ z ∈ Ω, ∀ x ∈ M i, ∀ y ∈ M i, x ≠ y → ‖x - z‖ < ε * Real.exp (-C * p z) →
      ε * Real.exp (-C * p z) ≤ ‖x - y‖) :
    ∃ (S : Set ℂ) (R : ℂ → ℝ) (a B q : ℝ), 0 < a ∧ C ≤ B ∧ 0 < q ∧ q ≤ 1 ∧ a ≤ q * ε ∧
      S ⊆ ⋃ i, M i ∧ ⋃ i, M i ⊆ ⋃ z ∈ S, ball z (R z) ∧
      (∀ z ∈ S, a * Real.exp (-B * p z) ≤ R z ∧
        R z ≤ 2 / 7 * (1 - q) * (ε * Real.exp (-C * p z))) ∧
      ∀ z ∈ S, ∀ w ∈ S, z ≠ w → a * Real.exp (-B * p z) + R z + R w ≤ ‖z - w‖ := by
  have hC : 0 < C := hl.κ_pos.trans_le hκC
  have hD : 1 ≤ D := hl.one_le_D
  have hE : 0 ≤ E := hl.E_nonneg
  have huc : ∀ z ∈ Ω, ε * Real.exp (-C * p z) ≤ c * Real.exp (-κ * p z) := fun z hz ↦
    mul_exp_neg_mul_le hε.le hεc hκC (hl.nonneg z hz)
  induction m with
  | zero =>
    refine ⟨∅, 0, ε, C, 1, hε, le_rfl, one_pos, le_rfl, (one_mul ε).ge, empty_subset _,
      ?_, by simp, by simp⟩
    simp [iUnion_of_empty]
  | succ m ih =>
    obtain ⟨S, R, a, B, q, ha, hCB, hq, hq1, haq, hS, hcov, hR, hsepS⟩ :=
      ih (fun i ↦ M i.castSucc) (fun i ↦ hMΩ _) (fun i ↦ hM _)
    have hB : 0 ≤ B := hC.le.trans hCB
    set a' := a * Real.exp (-B * E) / 8 with ha'
    have ha'0 : 0 < a' := by positivity
    have hcmp : ∀ z w, p z ≤ D * p w + E →
        a' * Real.exp (-(D * B) * p w) ≤ a * Real.exp (-B * p z) / 8 := by
      intro z w h
      have := mul_exp_neg_mul_le_of_le_mul_add ha.le hB h
      rw [mul_comm B D] at this
      rw [ha', div_mul_eq_mul_div]
      linarith
    have hunion : ⋃ i, M i = (⋃ i : Fin m, M i.castSucc) ∪ M (Fin.last m) := by
      ext x
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ']
    obtain ⟨S', R', hS', hcov', hR', hsep'⟩ := cover_step (Ω := Ω) (Λ' := M (Fin.last m))
      (δ := fun z ↦ a * Real.exp (-B * p z)) (δ' := fun z ↦ a' * Real.exp (-(D * B) * p z))
      (u := fun z ↦ ε * Real.exp (-C * p z)) hq hq1 (iUnion_subset fun i ↦ hMΩ _) (hMΩ _)
      hS hcov hR hsepS (fun z _ ↦ by positivity)
      (fun z hz ↦ (mul_exp_neg_mul_le ha.le haq hCB (hl.nonneg z hz)).trans_eq (mul_assoc _ _ _))
      (fun z hz ↦ hcmp z z (hl.le_mul_add_self hz))
      (fun z hz w hw h ↦ hcmp z w <| by
        rcases h with h | h
        · exact hl.ge z hz w (by rw [norm_sub_rev]; exact h.le.trans (huc z hz))
        · exact hl.le w hw z (h.le.trans (huc w hw)))
      (hM _)
    rw [← hunion] at hS' hcov'
    refine ⟨S', R', a', D * B, q / 8, ha'0, hCB.trans (le_mul_of_one_le_left hB hD),
      by positivity, by linarith, ?_, hS', hcov', hR', hsep'⟩
    have h1 : Real.exp (-B * E) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
      positivity
    have h2 := mul_le_of_le_one_right ha.le h1
    rw [ha']
    linarith

/-- Lemma 2.6, with radii as small as we want: for all `c > 0` and `κ` the union of `n` weakly
separated sequences has a covering by separated discs `D(λ, r_λ)` with `r_λ ≤ c e^{-κ p(λ)}`, each
of which has at most one point of each sequence. -/
theorem exists_isSeparatedCover (hp : IsHormanderWeight Ω p) (hL : ∀ i, L i ⊆ Ω)
    (hs : ∀ i, IsWeaklySeparated p (L i)) {c κ : ℝ} (hc : 0 < c) :
    ∃ (S : Set ℂ) (r : ℂ → ℝ) (a B : ℝ), IsSeparatedCover p L S r a B c κ := by
  obtain ⟨c₁, κ₁, D, E, hLC⟩ := hp.exists_localControl
  set c₀ := min c₁ c
  set κ₀ := max κ₁ κ
  have hc₀0 : 0 < c₀ := lt_min hLC.c_pos hc
  have hLC' : LocalControl Ω p c₀ κ₀ D E := hLC.mono hc₀0 (min_le_left _ _) (le_max_left _ _)
  obtain ⟨ε₀, C₀, hε₀, hC₀, hcommon⟩ :=
    exists_common_le_norm_sub (L := L) (fun i z hz ↦ hLC'.nonneg z (hL i hz)) hs
  set C := max (C₀ * D) κ₀
  set ε := min (ε₀ * Real.exp (-C₀ * E)) c₀
  have hε0 : 0 < ε := lt_min (by positivity) hc₀0
  have hC0 : 0 < C := lt_max_of_lt_right hLC'.κ_pos
  have h21 : ∀ i, ∀ z ∈ Ω, ∀ x ∈ L i, ∀ y ∈ L i, x ≠ y → ‖x - z‖ < ε * Real.exp (-C * p z) →
      ε * Real.exp (-C * p z) ≤ ‖x - y‖ := fun i z hz x hx y hy hxy hxz ↦
    le_norm_sub_of_norm_sub_lt hLC' hε0.le (min_le_right _ _) (min_le_left _ _)
      (le_max_right _ _) (le_max_left _ _) hε₀.le hC₀.le (hcommon i) hz hx hy hxy hxz
  obtain ⟨S, R, a, B, q, ha, hCB, hq, -, -, hS, hcov, hR, hsepS⟩ :=
    exists_cover_iUnion hLC' hε0 (min_le_right _ _) (le_max_right _ _) n L hL h21
  have hSΩ : S ⊆ Ω := hS.trans (iUnion_subset hL)
  have hRu : ∀ z ∈ S, R z ≤ 2 / 7 * (ε * Real.exp (-C * p z)) := by
    intro z hz
    have h0 : 0 ≤ ε * Real.exp (-C * p z) := by positivity
    have := mul_nonneg hq.le h0
    linarith [(hR z hz).2]
  refine ⟨S, R, a, B, ha, hC0.trans_le hCB, hS, hcov, fun z hz ↦ (hR z hz).1, ?_, hsepS, ?_⟩
  · intro z hz
    have h0 : 0 ≤ ε * Real.exp (-C * p z) := by positivity
    have hpz := hLC'.nonneg z (hSΩ hz)
    calc R z ≤ ε * Real.exp (-C * p z) := by linarith [hRu z hz]
      _ ≤ c₀ * Real.exp (-κ₀ * p z) :=
          mul_exp_neg_mul_le hε0.le (min_le_right _ _) (le_max_right _ _) hpz
      _ ≤ c * Real.exp (-κ * p z) :=
          mul_exp_neg_mul_le hc₀0.le (min_le_right _ _) (le_max_right _ _) hpz
  · intro i z hz x hx y hy
    by_contra hxy
    have h0 : 0 < ε * Real.exp (-C * p z) := by positivity
    have hx' := hx.2
    have hy' := hy.2
    rw [mem_ball, dist_eq_norm] at hx' hy'
    have h1 := h21 i z (hSΩ hz) x hx.1 y hy.1 hxy (by linarith [hRu z hz])
    have h2 := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [norm_sub_rev z y] at h2
    linarith [hRu z hz]

/-- Points of different discs of the covering are at distance at least `a e^{-B p(z)}`, where `z` is
the centre of the first disc. -/
theorem IsSeparatedCover.le_norm_sub {S : Set ℂ} {r : ℂ → ℝ} {a B c κ : ℝ}
    (h : IsSeparatedCover p L S r a B c κ) {z w x y : ℂ} (hz : z ∈ S) (hw : w ∈ S) (hzw : z ≠ w)
    (hx : x ∈ ball z (r z)) (hy : y ∈ ball w (r w)) :
    a * Real.exp (-B * p z) ≤ ‖x - y‖ := by
  have h1 := h.separated z hz w hw hzw
  rw [mem_ball, dist_eq_norm] at hx hy
  have h2 : ‖z - w‖ ≤ ‖x - z‖ + ‖x - y‖ + ‖y - w‖ := by
    have : z - w = -(x - z) + (x - y) + (y - w) := by ring
    rw [this]; exact (norm_add₃_le).trans (by rw [norm_neg])
  linarith

/-- The points of a disc of the covering are in `Ω`, and their weight is comparable with that of
the centre. -/
theorem IsSeparatedCover.near {S : Set ℂ} {r : ℂ → ℝ} {a B c κ D E : ℝ}
    (h : IsSeparatedCover p L S r a B c κ) (hc : LocalControl Ω p c κ D E) (hL : ∀ i, L i ⊆ Ω)
    {z x : ℂ} (hz : z ∈ S) (hx : x ∈ ball z (r z)) :
    z ∈ Ω ∧ x ∈ Ω ∧ p x ≤ D * p z + E ∧ p z ≤ D * p x + E := by
  have hzΩ : z ∈ Ω := iUnion_subset hL (h.subset hz)
  have hxz : ‖x - z‖ ≤ c * Real.exp (-κ * p z) :=
    (mem_ball_iff_norm.1 hx).le.trans (h.radius_le z hz)
  exact ⟨hzΩ, hc.mem z hzΩ x hxz, hc.le z hzΩ x hxz, hc.ge z hzΩ x hxz⟩

/-- The centre of a disc of the covering belongs to the disc. -/
theorem IsSeparatedCover.mem_ball_self {S : Set ℂ} {r : ℂ → ℝ} {a B c κ : ℝ}
    (h : IsSeparatedCover p L S r a B c κ) {z : ℂ} (hz : z ∈ S) : z ∈ ball z (r z) :=
  Metric.mem_ball_self ((mul_pos h.a_pos (Real.exp_pos _)).trans_le (h.le_radius z hz))

/-- A point belongs to at most one disc of the covering. -/
theorem IsSeparatedCover.eq_of_mem_ball {S : Set ℂ} {r : ℂ → ℝ} {a B c κ : ℝ}
    (h : IsSeparatedCover p L S r a B c κ) {z w x : ℂ} (hz : z ∈ S) (hw : w ∈ S)
    (hxz : x ∈ ball z (r z)) (hxw : x ∈ ball w (r w)) : z = w := by
  by_contra hzw
  have h1 := h.le_norm_sub hz hw hzw hxz hxw
  rw [sub_self, norm_zero] at h1
  exact h1.not_gt (mul_pos h.a_pos (Real.exp_pos _))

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
  obtain ⟨S, r, a, B, h⟩ := exists_isSeparatedCover hp hL hs (c := 1) (κ := 1) one_pos
  refine ⟨a, 1, B, 1, 1, S, r, h.a_pos, one_pos, h.B_pos, one_pos, one_pos, h.subset, h.cover,
    fun z hz ↦ ⟨by simpa using h.le_radius z hz, by simpa using h.radius_le z hz⟩,
    fun z hz w hw hzw x hx y hy ↦ ?_, fun i z hz ↦ encard_le_one_iff_subsingleton.2
      (h.subsingleton i z hz)⟩
  rw [mul_one, dist_eq_norm]; exact h.le_norm_sub hz hw hzw hx hy

end HormanderTraces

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

/-- The inductive step of Lemma 2.6: from a covering of `U` to a covering of `U ∪ Λ'`. -/
private lemma cover_step {Ω U Λ' S : Set ℂ} {δ δ' u R : ℂ → ℝ} {q : ℝ} (hq : 0 < q)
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
  have hRN : ∀ w ∈ N, R' w = δ' w := fun w hw ↦ by simp only [hR', ite_eq_right (hNS w hw)]
  have hbS : ∀ z ∈ S, δ' z ≤ R' z ∧ R' z ≤ 2 / 7 * (1 - q / 8) * u z := by
    intro z hz
    have hzΩ := hSΩ hz
    refine ⟨?_, ?_⟩
    · linarith [(hRS z hz).1, (hR z hz).1, hδδ z hzΩ, hδ0 z hzΩ]
    · linarith [(hRS z hz).2, (hR z hz).2, hδu z hzΩ]
  have hbN : ∀ w ∈ N, δ' w ≤ R' w ∧ R' w ≤ 2 / 7 * (1 - q / 8) * u w := by
    intro w hw
    have hwΩ := hNΩ hw
    refine ⟨(hRN w hw).ge, ?_⟩
    rw [hRN w hw]
    have := mul_le_mul_of_nonneg_right hq1 (hu0 w hwΩ).le
    linarith [hδ'u w hwΩ, hu0 w hwΩ]
  have h27 : ∀ z ∈ Ω, R' z ≤ 2 / 7 * (1 - q / 8) * u z → R' z ≤ 2 / 7 * u z := by
    intro z hz h
    have := mul_nonneg hq.le (hu0 z hz).le
    linarith
  have hSS : ∀ z ∈ S, ∀ w ∈ S, z ≠ w →
      δ' z + R' z + R' w ≤ ‖z - w‖ ∧ δ' w + R' z + R' w ≤ ‖z - w‖ := by
    intro z hz w hw hzw
    have h2 := hsepS w hw z hz hzw.symm
    rw [norm_sub_rev] at h2
    exact old_old (hδ0 z (hSΩ hz)).le (hsepS z hz w hw hzw)
      (by linarith) (hδδ z (hSΩ hz)) (hδδ w (hSΩ hw)) (hRS z hz).2 (hRS w hw).2
  have hfar : ∀ z ∈ S ∪ N, ∀ w ∈ S ∪ N, u z ≤ ‖z - w‖ → u w ≤ ‖z - w‖ →
      δ' z + R' z + R' w ≤ ‖z - w‖ ∧ δ' w + R' z + R' w ≤ ‖z - w‖ := by
    intro z hz w hw h1 h2
    have hzΩ : z ∈ Ω := union_subset hSΩ hNΩ hz
    have hwΩ : w ∈ Ω := union_subset hSΩ hNΩ hw
    have hb : ∀ x ∈ S ∪ N, R' x ≤ 2 / 7 * (1 - q / 8) * u x := by
      rintro x (hx | hx)
      exacts [(hbS x hx).2, (hbN x hx).2]
    exact far_far h1 h2 (hu0 z hzΩ).le (hδ'u z hzΩ) (hδ'u w hwΩ)
      (h27 z hzΩ (hb z hz)) (h27 w hwΩ (hb w hw))
  have hSN : ∀ z ∈ S, ∀ w ∈ N,
      δ' z + R' z + R' w ≤ ‖z - w‖ ∧ δ' w + R' z + R' w ≤ ‖z - w‖ := by
    intro z hz w hw
    have hzΩ := hSΩ hz
    have hwΩ := hNΩ hw
    by_cases hf : u z ≤ ‖z - w‖ ∧ u w ≤ ‖z - w‖
    · exact hfar z (Or.inl hz) w (Or.inr hw) hf.1 hf.2
    have hn : ‖z - w‖ < u z ∨ ‖z - w‖ < u w := by
      rwa [not_and_or, not_le, not_le] at hf
    have h'w : δ' w ≤ δ z / 8 := hnear z hzΩ w hwΩ hn
    rw [hRN w hw]
    by_cases hzM : z ∈ M
    · have hR'z : R' z = R z + δ z / 4 := by simp only [hR', ite_eq_left hz, ite_eq_left hzM]
      obtain ⟨β, hβ, hβz⟩ := hzM
      have hβw : β ≠ w := by
        rintro rfl
        exact hw.2 z hz hβz
      rw [← hR'z, mem_ball, dist_eq_norm] at hβz
      have h2 := h27 z hzΩ (hbS z hz).2
      have h3 := hsep z hzΩ β hβ w hw.1 hβw (by linarith [hu0 z hzΩ])
      have h4 := norm_sub_le_norm_sub_add_norm_sub β z w
      have h5 := mul_le_of_le_one_left (hu0 z hzΩ).le hq1
      exact meet_new (hu0 z hzΩ).le (by linarith) h2 (hδ'u z hzΩ)
        (by linarith [hδu z hzΩ])
    · have hR'z : R' z = R z := by simp only [hR', ite_eq_left hz, ite_eq_right hzM]
      have h1 := hw.2 z hz
      rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at h1
      rw [hR'z]
      exact miss_new h1 (hδδ z hzΩ) h'w
  refine ⟨S ∪ N, R', union_subset_union hS fun w hw ↦ hw.1, ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion₂.2 ⟨z, Or.inl hz, ball_subset_ball (hRS z hz).1 hxz⟩
    by_cases h : ∃ z ∈ S, x ∈ ball z (R z + δ z / 4)
    · obtain ⟨z, hz, hxz⟩ := h
      have hzM : z ∈ M := ⟨x, hx, hxz⟩
      have hR'z : R' z = R z + δ z / 4 := by simp only [hR', ite_eq_left hz, ite_eq_left hzM]
      exact mem_iUnion₂.2 ⟨z, Or.inl hz, hR'z ▸ hxz⟩
    · have hxN : x ∈ N := ⟨hx, fun z hz hxz ↦ h ⟨z, hz, hxz⟩⟩
      refine mem_iUnion₂.2 ⟨x, Or.inr hxN, mem_ball_self ?_⟩
      rw [hRN x hxN]
      exact hδ' x (hΛ' hx)
  · rintro z (hz | hz)
    exacts [hbS z hz, hbN z hz]
  · rintro z (hz | hz) w (hw | hw) hzw
    · exact (hSS z hz w hw hzw).1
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
      exact (hfar z (Or.inr hz) w (Or.inr hw) h1 h2).1

/-! ### Lemma 2.6 -/

/-- Lemma 2.6, with radii as small as we want. -/
theorem exists_isSeparatedCover (hp : IsHormanderWeight Ω p) (hL : ∀ i, L i ⊆ Ω)
    (hs : ∀ i, IsWeaklySeparated p (L i)) {c κ : ℝ} (hc : 0 < c) :
    ∃ (S : Set ℂ) (r : ℂ → ℝ) (a B : ℝ), IsSeparatedCover p L S r a B c κ := by
  obtain ⟨c₁, κ₁, D, E, hLC⟩ := hp.exists_localControl
  set c₀ := min c₁ c
  set κ₀ := max κ₁ κ
  have hc₀0 : 0 < c₀ := lt_min hLC.c_pos hc
  have hLC' : LocalControl Ω p c₀ κ₀ D E := hLC.mono hc₀0 (min_le_left _ _) (le_max_left _ _)
  have hD : 1 ≤ D := hLC'.one_le_D
  have hE : 0 ≤ E := hLC'.E_nonneg
  obtain ⟨ε₀, C₀, hε₀, hC₀, hcommon⟩ :=
    exists_common_le_norm_sub (L := L) (fun i z hz ↦ hLC'.nonneg z (hL i hz)) hs
  set C := max (C₀ * D) κ₀
  set ε := min (ε₀ * Real.exp (-C₀ * E)) c₀
  set u : ℂ → ℝ := fun z ↦ ε * Real.exp (-C * p z)
  have hε0 : 0 < ε := lt_min (by positivity) hc₀0
  have hC0 : 0 < C := lt_max_of_lt_right hLC'.κ_pos
  have huc : ∀ z ∈ Ω, u z ≤ c₀ * Real.exp (-κ₀ * p z) := by
    intro z hz
    refine mul_le_mul (min_le_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hc₀0.le
    exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) (hLC'.nonneg z hz)
  have h21 : ∀ i, ∀ z ∈ Ω, ∀ x ∈ L i, ∀ y ∈ L i, x ≠ y → ‖x - z‖ < u z → u z ≤ ‖x - y‖ := by
    intro i z hz x hx y hy hxy hxz
    have hpx : p x ≤ D * p z + E := hLC'.le z hz x (hxz.le.trans (huc z hz))
    refine le_trans ?_ (hcommon i x hx y hy hxy)
    calc u z ≤ ε₀ * Real.exp (-C₀ * E) * Real.exp (-(C₀ * D) * p z) := by
          refine mul_le_mul (min_le_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
            (by positivity)
          exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (hLC'.nonneg z hz)
      _ = ε₀ * Real.exp (-C₀ * (D * p z + E)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ ε₀ * Real.exp (-C₀ * p x) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hε₀.le
          exact mul_le_mul_of_nonpos_left hpx (neg_nonpos.2 hC₀.le)
  have key : ∀ (m : ℕ) (M : Fin m → Set ℂ), (∀ i, M i ⊆ Ω) →
      (∀ i, ∀ z ∈ Ω, ∀ x ∈ M i, ∀ y ∈ M i, x ≠ y → ‖x - z‖ < u z → u z ≤ ‖x - y‖) →
      ∃ (S : Set ℂ) (R : ℂ → ℝ) (a B q : ℝ), 0 < a ∧ C ≤ B ∧ 0 < q ∧ q ≤ 1 ∧ a ≤ q * ε ∧
        S ⊆ ⋃ i, M i ∧ ⋃ i, M i ⊆ ⋃ z ∈ S, ball z (R z) ∧
        (∀ z ∈ S, a * Real.exp (-B * p z) ≤ R z ∧ R z ≤ 2 / 7 * (1 - q) * u z) ∧
        ∀ z ∈ S, ∀ w ∈ S, z ≠ w → a * Real.exp (-B * p z) + R z + R w ≤ ‖z - w‖ := by
    intro m
    induction m with
    | zero =>
      intro M _ _
      refine ⟨∅, 0, ε, C, 1, hε0, le_rfl, one_pos, le_rfl, (one_mul ε).ge, empty_subset _,
        ?_, by simp, by simp⟩
      simp [iUnion_of_empty]
    | succ m ih =>
      intro M hM hM'
      obtain ⟨S, R, a, B, q, ha, hCB, hq, hq1, haq, hS, hcov, hR, hsepS⟩ :=
        ih (fun i ↦ M i.castSucc) (fun i ↦ hM _) (fun i ↦ hM' _)
      have hB : 0 ≤ B := hC0.le.trans hCB
      set a' := a * Real.exp (-B * E) / 8 with ha'
      have ha'0 : 0 < a' := by positivity
      have hcmp : ∀ z ∈ Ω, ∀ w, p z ≤ D * p w + E →
          a' * Real.exp (-(D * B) * p w) ≤ a * Real.exp (-B * p z) / 8 := by
        intro z _ w h
        rw [ha', div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
        gcongr
        have := mul_le_mul_of_nonneg_left h hB
        linarith
      have hunion : ⋃ i, M i = (⋃ i : Fin m, M i.castSucc) ∪ M (Fin.last m) := by
        ext x
        simp only [mem_iUnion, mem_union, Fin.exists_fin_succ']
      obtain ⟨S', R', hS', hcov', hR', hsep'⟩ := cover_step (Ω := Ω) (Λ' := M (Fin.last m))
        (δ := fun z ↦ a * Real.exp (-B * p z)) (δ' := fun z ↦ a' * Real.exp (-(D * B) * p z))
        (u := u) hq hq1 (iUnion_subset fun i ↦ hM _) (hM _) hS hcov hR hsepS
        (fun z _ ↦ by positivity)
        (fun z hz ↦ by
          have h0 := hLC'.nonneg z hz
          change _ ≤ q * (ε * Real.exp (-C * p z))
          rw [← mul_assoc]
          refine mul_le_mul haq (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right (neg_le_neg hCB) h0)
        (fun z hz ↦ hcmp z hz z <| by
          have := le_mul_of_one_le_left (hLC'.nonneg z hz) hD
          linarith)
        (fun z hz w hw h ↦ hcmp z hz w <| by
          rcases h with h | h
          · exact hLC'.ge z hz w (by rw [norm_sub_rev]; exact h.le.trans (huc z hz))
          · exact hLC'.le w hw z (h.le.trans (huc w hw)))
        (hM' _)
      rw [← hunion] at hS' hcov'
      refine ⟨S', R', a', D * B, q / 8, ha'0, hCB.trans (le_mul_of_one_le_left hB hD),
        by positivity, by linarith, ?_, hS', hcov', hR', hsep'⟩
      have h1 : Real.exp (-B * E) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
        positivity
      have h2 := mul_le_of_le_one_right ha.le h1
      rw [ha']
      linarith
  obtain ⟨S, R, a, B, q, ha, hCB, hq, -, -, hS, hcov, hR, hsepS⟩ := key n L hL h21
  have hSΩ : S ⊆ Ω := hS.trans (iUnion_subset hL)
  have hRu : ∀ z ∈ S, R z ≤ 2 / 7 * u z := by
    intro z hz
    have h0 : 0 ≤ u z := by positivity
    have := mul_nonneg hq.le h0
    linarith [(hR z hz).2]
  refine ⟨S, R, a, B, ha, hC0.trans_le hCB, hS, hcov, fun z hz ↦ (hR z hz).1, ?_, hsepS, ?_⟩
  · intro z hz
    have h0 : 0 ≤ u z := by positivity
    have hpz := hLC'.nonneg z (hSΩ hz)
    calc R z ≤ u z := by linarith [hRu z hz]
      _ ≤ c₀ * Real.exp (-κ₀ * p z) := huc z (hSΩ hz)
      _ ≤ c * Real.exp (-κ * p z) := by
          refine mul_le_mul (min_le_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hc.le
          exact mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) hpz
  · intro i z hz x hx y hy
    by_contra hxy
    have h0 : 0 < u z := by positivity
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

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

Section 3 of the paper: if `R_Λ(A_p) = X^n_p(Λ)`, then `Λ` is the union of `n + 1`
interpolating sequences (`exists_iUnion_isInterpolating`).

The hypothesis gives `X^n_p(Λ) = X^{n+1}_p(Λ)`, so `Λ` is the union of `n + 1` weakly separated
sequences `L i` (Lemma 2.4). For such a sequence there is a covering of `Λ` by discs, each with at
most one point of each `L i` (Lemma 2.6). The values of a sequence on `L j`, extended by a constant
on each disc, belong to `X^n_p(Λ)` (`IsSeparatedCover.mem_diffSpace`), so they are interpolated by
a function of `A_p`.

See `blueprint/M08_Necessity.md`.
-/

open Metric Set

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω Λ : Set ℂ} {p : ℂ → ℝ} {n : ℕ}

/-- The bound of the difference of order `k + 1` when the first and the last node are in
different discs of the covering. -/
private lemma norm_divDiff_le_of_ne {L : Fin n → Set ℂ} {S : Set ℂ} {r : ℂ → ℝ}
    {a B c κ D E A' B' : ℝ} (hc : LocalControl Ω p c κ D E) (hL : ∀ i, L i ⊆ Ω)
    (h : IsSeparatedCover p L S r a B c κ) {ω : ℂ → ℂ} {k : ℕ} (hA' : 0 ≤ A') (hB' : 0 ≤ B')
    (hb : ∀ v : Fin (k + 1) → ℂ, Function.Injective v → (∀ i, v i ∈ ⋃ i, L i) →
      ‖divDiff ω k v‖ ≤ A' * Real.exp (B' * ∑ i, p (v i)))
    {v : Fin (k + 2) → ℂ} (hv : Function.Injective v) (hvL : ∀ i, v i ∈ ⋃ i, L i)
    {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) (hzw : z ≠ w) (h0 : v 0 ∈ ball z (r z))
    (hl : v (Fin.last (k + 1)) ∈ ball w (r w)) :
    ‖divDiff ω (k + 1) v‖ ≤ 2 * A' * Real.exp (B * E) / a *
      Real.exp ((B' + B * D) * ∑ i, p (v i)) := by
  have hΛ : (⋃ i, L i) ⊆ Ω := iUnion_subset hL
  have hp0 : ∀ i, 0 ≤ p (v i) := fun i ↦ hc.nonneg _ (hΛ (hvL i))
  set P := ∑ i, p (v i) with hP
  have hzΩ : z ∈ Ω := hΛ (h.subset hz)
  have hpz : p z ≤ D * p (v 0) + E := by
    refine hc.ge z hzΩ (v 0) ?_
    rw [mem_ball, dist_eq_norm] at h0
    exact h0.le.trans (h.radius_le z hz)
  have hp0P : p (v 0) ≤ P := Finset.single_le_sum (fun i _ ↦ hp0 i) (Finset.mem_univ 0)
  have hden : a * Real.exp (-B * (D * P + E)) ≤ ‖v (Fin.last (k + 1)) - v 0‖ := by
    rw [norm_sub_rev]
    refine le_trans ?_ (h.le_norm_sub hz hw hzw h0 hl)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.a_pos.le
    refine mul_le_mul_of_nonpos_left (hpz.trans ?_) (neg_nonpos.2 h.B_pos.le)
    have := mul_le_mul_of_nonneg_left hp0P (zero_le_one.trans hc.one_le_D)
    linarith
  have hbound : ∀ e : Fin (k + 1) → Fin (k + 2), Function.Injective e →
      ∑ i, p (v (e i)) ≤ P → ‖divDiff ω k (fun i ↦ v (e i))‖ ≤ A' * Real.exp (B' * P) := by
    intro e he hsum
    refine (hb _ (hv.comp he) fun i ↦ hvL _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum hB')) hA'
  have h1 := hbound Fin.succ (Fin.succ_injective _) (by
    rw [hP, Fin.sum_univ_succ (fun i ↦ p (v i))]
    linarith [hp0 0])
  have h2 := hbound Fin.castSucc (Fin.castSucc_injective _) (by
    rw [hP, Fin.sum_univ_castSucc (fun i ↦ p (v i))]
    linarith [hp0 (Fin.last (k + 1))])
  have ha := h.a_pos
  rw [divDiff, norm_div]
  refine (div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add h1 h2))
    (by positivity) hden).trans_eq ?_
  have he : Real.exp ((B' + B * D) * P) =
      Real.exp (B' * P) * Real.exp (-(-B * (D * P + E))) / Real.exp (B * E) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    ring_nf
  rw [he, Real.exp_neg]
  field_simp
  ring

/-- A sequence with the growth of the weight that is constant in each disc of the covering belongs
to all the spaces `X^k_p(Λ)`. -/
theorem IsSeparatedCover.mem_diffSpace {L : Fin n → Set ℂ} {S : Set ℂ} {r : ℂ → ℝ}
    {a B c κ D E : ℝ} (hc : LocalControl Ω p c κ D E) (hL : ∀ i, L i ⊆ Ω)
    (h : IsSeparatedCover p L S r a B c κ) {ω : ℂ → ℂ} (hω : ω ∈ growthSpace p (⋃ i, L i))
    (hconst : ∀ z ∈ S, ∀ x ∈ (⋃ i, L i) ∩ ball z (r z), ∀ y ∈ (⋃ i, L i) ∩ ball z (r z), ω x = ω y)
    (k : ℕ) : ω ∈ diffSpace divDiff p (⋃ i, L i) k := by
  induction k with
  | zero => rwa [diffSpace_zero]
  | succ k ih =>
    obtain ⟨A', B', hA', hB', hb⟩ := ih
    have ha := h.a_pos
    have hB := h.B_pos
    have hD : 0 < D := zero_lt_one.trans_le hc.one_le_D
    refine ⟨2 * A' * Real.exp (B * E) / a, B' + B * D, by positivity, by positivity,
      fun v hv hvL ↦ ?_⟩
    have hcov : ∀ i, ∃ z ∈ S, v i ∈ ball z (r z) := fun i ↦ by
      simpa only [mem_iUnion, exists_prop] using h.cover (hvL i)
    obtain ⟨z, hz, h0⟩ := hcov 0
    by_cases hall : ∀ i, v i ∈ ball z (r z)
    · rw [divDiff_succ_eq_zero (c := ω (v 0))
        fun i ↦ hconst z hz _ ⟨hvL i, hall i⟩ _ ⟨hvL 0, h0⟩, norm_zero]
      positivity
    obtain ⟨i, hi⟩ := not_forall.1 hall
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hi h0
    obtain ⟨w, hw, hiw⟩ := hcov i
    have hzw : z ≠ w := by
      rintro rfl
      exact hi hiw
    set σ := Equiv.swap i (Fin.last (k + 1))
    have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hi0.symm (Fin.last_pos.ne)
    have hσl : σ (Fin.last (k + 1)) = i := Equiv.swap_apply_right _ _
    have := norm_divDiff_le_of_ne hc hL h hA'.le hB'.le hb (v := v ∘ σ) (hv.comp σ.injective)
      (fun j ↦ hvL _) hz hw hzw (by rwa [Function.comp_apply, hσ0])
      (by rwa [Function.comp_apply, hσl])
    rwa [divDiff_comp_perm hv, show ∑ j, p ((v ∘ σ) j) = ∑ j, p (v j) from
      Equiv.sum_comp σ (fun j ↦ p (v j))] at this

/-- **Necessity in the Main Theorem**: if `R_Λ(A_p) = X^n_p(Λ)`, then `Λ` is the union of `n + 1`
interpolating sequences. -/
theorem exists_iUnion_isInterpolating (hp : IsHormanderWeight Ω p) (hΛ : IsDiscreteIn Λ Ω)
    (h : traceSpace Ω p Λ = diffSpace divDiff p Λ n) :
    ∃ L : Fin (n + 1) → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsInterpolating Ω p (L i) := by
  classical
  have hX : diffSpace divDiff p Λ n = diffSpace divDiff p Λ (n + 1) :=
    Subset.antisymm (h ▸ proposition2_1 hp hΛ.1 (n + 1)) (remark1_3 hp hΛ.1 n)
  obtain ⟨L, rfl, hs⟩ := HasFewNeighbours.exists_iUnion hp hΛ.1
    (hasFewNeighbours_of_diffSpace_eq hp hΛ hX)
  refine ⟨L, rfl, fun j ↦ ?_⟩
  have hLΩ : ∀ i, L i ⊆ Ω := fun i ↦ (subset_iUnion L i).trans hΛ.1
  have hjΩ := hLΩ j
  refine Subset.antisymm (diffSpace_zero p (L j) ▸ proposition2_1 hp hjΩ 0) ?_
  rintro ω ⟨A', B', hA', hB', hω⟩
  obtain ⟨c, κ, D, E, hc⟩ := hp.exists_localControl
  obtain ⟨S, r, a, B, hS⟩ := exists_isSeparatedCover hp hLΩ hs (c := c) (κ := κ) hc.c_pos
  have hD : 0 < D := zero_lt_one.trans_le hc.one_le_D
  have huniq : ∀ z ∈ S, ∀ w ∈ S, ∀ x, x ∈ ball z (r z) → x ∈ ball w (r w) → z = w := by
    intro z hz w hw x hxz hxw
    by_contra hzw
    have := hS.le_norm_sub hz hw hzw hxz hxw
    rw [sub_self, norm_zero] at this
    exact this.not_gt (mul_pos hS.a_pos (Real.exp_pos _))
  set ω' : ℂ → ℂ := fun x ↦
    if hx : ∃ y ∈ L j, ∃ z ∈ S, x ∈ ball z (r z) ∧ y ∈ ball z (r z) then ω hx.choose else 0
    with hω'
  have hval : ∀ z ∈ S, ∀ x ∈ ball z (r z), ∀ y ∈ L j ∩ ball z (r z), ω' x = ω y := by
    intro z hz x hx y hy
    have hex : ∃ y ∈ L j, ∃ z ∈ S, x ∈ ball z (r z) ∧ y ∈ ball z (r z) :=
      ⟨y, hy.1, z, hz, hx, hy.2⟩
    obtain ⟨hy', w, hw, hxw, hyw⟩ := hex.choose_spec
    obtain rfl := huniq w hw z hz x hxw hx
    simp only [hω', dite_eq_left hex]
    exact congrArg ω (hS.subsingleton j w hw ⟨hy', hyw⟩ hy)
  have hzero : ∀ x, (¬ ∃ y ∈ L j, ∃ z ∈ S, x ∈ ball z (r z) ∧ y ∈ ball z (r z)) → ω' x = 0 :=
    fun x hx ↦ by simp only [hω', dite_eq_right hx]
  have hagree : ∀ y ∈ L j, ω' y = ω y := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ : ∃ z ∈ S, y ∈ ball z (r z) := by
      simpa only [mem_iUnion, exists_prop] using hS.cover (mem_iUnion_of_mem j hy)
    exact hval z hz y hyz y ⟨hy, hyz⟩
  have hgrowth : ω' ∈ growthSpace p (⋃ i, L i) := by
    refine ⟨A' * Real.exp (B' * (D * E + E)), B' * (D * D), by positivity, by positivity,
      fun x _ ↦ ?_⟩
    by_cases hex : ∃ y ∈ L j, ∃ z ∈ S, x ∈ ball z (r z) ∧ y ∈ ball z (r z)
    swap
    · rw [hzero x hex, norm_zero]
      positivity
    obtain ⟨y, hy, z, hz, hxz, hyz⟩ := hex
    rw [hval z hz x hxz y ⟨hy, hyz⟩]
    have hzΩ : z ∈ Ω := iUnion_subset hLΩ (hS.subset hz)
    rw [mem_ball, dist_eq_norm] at hxz hyz
    have h1 : p y ≤ D * p z + E := hc.le z hzΩ y (hyz.le.trans (hS.radius_le z hz))
    have h2 : p z ≤ D * p x + E := hc.ge z hzΩ x (hxz.le.trans (hS.radius_le z hz))
    have h3 : p y ≤ D * D * p x + (D * E + E) := by
      have := mul_le_mul_of_nonneg_left h2 hD.le
      linarith
    refine (hω y hy).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA'.le
    have := mul_le_mul_of_nonneg_left h3 hB'.le
    linarith
  have hmem : ω' ∈ traceSpace Ω p (⋃ i, L i) := by
    rw [h]
    refine hS.mem_diffSpace hc hLΩ hgrowth (fun z hz x hx y hy ↦ ?_) n
    by_cases hex : ∃ t ∈ L j, t ∈ ball z (r z)
    · obtain ⟨t, ht⟩ := hex
      rw [hval z hz x hx.2 t ht, hval z hz y hy.2 t ht]
    · have : ∀ x ∈ ball z (r z), ω' x = 0 := by
        refine fun x hx ↦ hzero x ?_
        rintro ⟨t, ht, w, hw, hxw, htw⟩
        obtain rfl := huniq w hw z hz x hxw hx
        exact hex ⟨t, ht, htw⟩
      rw [this x hx.2, this y hy.2]
  obtain ⟨f, hf, hfω⟩ := hmem
  exact ⟨f, hf, fun y hy ↦ (hfω y (mem_iUnion_of_mem j hy)).trans (hagree y hy)⟩

end HormanderTraces

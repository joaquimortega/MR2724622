/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderTraces.Spaces

/-!
# Unions of weakly separated sequences

Lemma 2.4 and Corollary 2.5 of the paper: a discrete `Λ` is the union of `n ≥ 1` weakly separated
sequences (a) if and only if for some `ε, C > 0` the discs `D(λ, ε e^{-C p(λ)})`, `λ ∈ Λ`, have at
most `n` points of `Λ` (b), if and only if `X^{n-1}_p(Λ) = X^n_p(Λ)` (c). An interpolating sequence
is weakly separated.

* (a) ⇒ (b): a disc with a small radius has at most one point of each sequence.
* (b) ⇒ (a): induction on `n`; one removes from `Λ` a maximal subfamily with disjoint discs.
* (b) ⇒ (c): among `n + 2` points of `Λ`, one is far from the first one.
* (c) ⇒ (b): if (b) fails, there is `ω ∈ X^n` which is not in `X^{n+1}`.

The file also has two elementary estimates for radii `a e^{-B p(z)}`, used in the covering lemma.

See `blueprint/M05_Separation.md`.

## Implementation notes

* NOTEBOOK: in (c) ⇒ (b) the paper fixes `C`, constructs `ω`, and chooses `C` depending on `B` at
  the end. This does not show `ω ∉ X^{n+1}`, since `B` is arbitrary for one `ω`. Here the radii are
  `(l + 1)⁻¹ e^{-l p(z)}` with `l → ∞`.
* SIMPLIFICATION: in the claim of step 1 (the bad points cannot all lie in a compact set)
  every point of the finite set `Λ ∩ Q` stops being bad for `l` large, instead of taking a common
  point of the decreasing sets.
-/

open Metric Set Filter

@[expose] public noncomputable section

namespace HormanderTraces

variable {Ω Λ : Set ℂ} {p : ℂ → ℝ} {n : ℕ}

/-- The condition (b) of Lemma 2.4: for some `ε, C > 0` the discs `D(λ, ε e^{-C p(λ)})`, `λ ∈ Λ`,
have at most `n` points of `Λ`. -/
def HasFewNeighbours (p : ℂ → ℝ) (Λ : Set ℂ) (n : ℕ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z ∈ Λ, (Λ ∩ ball z (ε * Real.exp (-C * p z))).encard ≤ n

/-! ### Radii of the form `a e^{-B p(z)}` -/

/-- A smaller factor and a larger exponent give a smaller radius:
`ε e^{-C t} ≤ ε' e^{-C' t}` if `0 ≤ ε ≤ ε'`, `C' ≤ C` and `0 ≤ t`. -/
theorem mul_exp_neg_mul_le {ε ε' C C' t : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ε') (hC : C' ≤ C)
    (ht : 0 ≤ t) : ε * Real.exp (-C * t) ≤ ε' * Real.exp (-C' * t) :=
  mul_le_mul h (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hC) ht))
    (Real.exp_pos _).le (hε.trans h)

/-- A radius at a point with weight `t` can be compared with a radius at a point with weight
`s ≤ D t + E`: then `a e^{-B E} e^{-B D t} ≤ a e^{-B s}`. -/
theorem mul_exp_neg_mul_le_of_le_mul_add {a B D E s t : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (h : s ≤ D * t + E) :
    a * Real.exp (-B * E) * Real.exp (-(B * D) * t) ≤ a * Real.exp (-B * s) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha
  linarith [mul_le_mul_of_nonneg_left h hB]

/-- The inequality `p(z) ≤ D p(z) + E` for the constants of a local control. -/
theorem LocalControl.le_mul_add_self {c κ D E : ℝ} (h : LocalControl Ω p c κ D E) {z : ℂ}
    (hz : z ∈ Ω) : p z ≤ D * p z + E :=
  h.le z hz z (by rw [sub_self, norm_zero]; exact (mul_pos h.c_pos (Real.exp_pos _)).le)

/-! ### Lemma 2.4: (a) ⇔ (b) -/

/-- (a) ⇒ (b) in Lemma 2.4: if `Λ` is the union of `n` weakly separated sequences, then some discs
`D(λ, ε e^{-C p(λ)})`, `λ ∈ Λ`, have at most `n` points of `Λ`. -/
theorem hasFewNeighbours_of_iUnion (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω)
    {L : Fin n → Set ℂ} (hL : Λ = ⋃ i, L i) (hs : ∀ i, IsWeaklySeparated p (L i)) :
    HasFewNeighbours p Λ n := by
  obtain ⟨c, κ, D, E, hl⟩ := hp.exists_localControl
  have h0 : ∀ i, ∀ z ∈ L i, 0 ≤ p z := fun i z hz ↦
    hp.nonneg z (hΛ (hL ▸ mem_iUnion.2 ⟨i, hz⟩))
  obtain ⟨ε₀, C₀, hε₀, hC₀, hsep⟩ := exists_common_le_norm_sub h0 hs
  have hD : 0 < D := one_pos.trans_le hl.one_le_D
  set ε := min (ε₀ * Real.exp (-C₀ * E) / 2) c
  set C := max (C₀ * D) κ
  have hε : 0 < ε := lt_min (by positivity) hl.c_pos
  have hC : 0 < C := (mul_pos hC₀ hD).trans_le (le_max_left _ _)
  refine ⟨ε, C, hε, hC, fun z hz ↦ ?_⟩
  have hpz := hp.nonneg z (hΛ hz)
  have hex : ∀ x ∈ Λ ∩ ball z (ε * Real.exp (-C * p z)), ∃ i, x ∈ L i := by
    intro x hx
    exact mem_iUnion.1 (hL ▸ hx.1)
  have key : ∀ i, ∀ x ∈ L i, ∀ y ∈ L i, x ∈ ball z (ε * Real.exp (-C * p z)) →
      y ∈ ball z (ε * Real.exp (-C * p z)) → x = y := by
    intro i x hxi y hyi hx hy
    by_contra hne
    rw [mem_ball, dist_eq_norm] at hx hy
    have hpx : p x ≤ D * p z + E :=
      hl.le z (hΛ hz) x (hx.le.trans (mul_exp_neg_mul_le hε.le (min_le_right _ _)
        (le_max_right _ _) hpz))
    have h1 : ε * Real.exp (-C * p z) ≤
        ε₀ * Real.exp (-C₀ * E) / 2 * Real.exp (-(C₀ * D) * p z) :=
      mul_exp_neg_mul_le hε.le (min_le_left _ _) (le_max_left _ _) hpz
    have h2 := mul_exp_neg_mul_le_of_le_mul_add hε₀.le hC₀.le hpx
    have h3 : ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
      rw [norm_sub_rev y z]; exact norm_sub_le_norm_sub_add_norm_sub x z y
    linarith [hsep i x hxi y hyi hne]
  choose g hg using fun x : ↥(Λ ∩ ball z (ε * Real.exp (-C * p z))) ↦ hex x x.property
  have hinj : Function.Injective g := fun x y hxy ↦
    Subtype.ext (key (g x) x (hg x) y (hxy ▸ hg y) x.property.2 y.property.2)
  simpa using ENat.card_le_card_of_injective hinj

/-- The step of (b) ⇒ (a) on two discs: if the discs of radius `ε' e^{-C D p}`, where
`ε' = ε e^{-C E} / 2`, with centres `z` and `a` intersect, then `|z - a| < ε e^{-C p(a)}`. -/
private lemma norm_sub_lt_of_not_disjoint {c κ D E ε C : ℝ} {a z : ℂ}
    (hl : LocalControl Ω p c κ D E) (hε : 0 < ε) (hεc : ε ≤ c) (hκC : κ ≤ C) (ha : a ∈ Ω)
    (hz : z ∈ Ω)
    (h : ¬ Disjoint (ball z (ε * Real.exp (-C * E) / 2 * Real.exp (-(C * D) * p z)))
      (ball a (ε * Real.exp (-C * E) / 2 * Real.exp (-(C * D) * p a)))) :
    ‖z - a‖ < ε * Real.exp (-C * p a) := by
  have hC : 0 < C := hl.κ_pos.trans_le hκC
  have hCC' : C ≤ C * D := le_mul_of_one_le_right hC.le hl.one_le_D
  set ε' := ε * Real.exp (-C * E) / 2 with hε'def
  have hε' : 0 < ε' := by positivity
  have hsmall : 2 * ε' ≤ ε := by
    have : Real.exp (-C * E) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hl.E_nonneg])
    nlinarith
  obtain ⟨x, hxz, hxa⟩ := not_disjoint_iff.1 h
  rw [mem_ball] at hxz hxa
  have hlt : ‖z - a‖ < ε' * Real.exp (-(C * D) * p z) + ε' * Real.exp (-(C * D) * p a) := by
    rw [← dist_eq_norm]
    exact (dist_triangle_left z a x).trans_lt (add_lt_add hxz hxa)
  have hpa := hl.nonneg a ha
  have hpz := hl.nonneg z hz
  have hmono : ∀ s t : ℝ, s ≤ t →
      ε' * Real.exp (-(C * D) * t) ≤ ε' * Real.exp (-(C * D) * s) := fun s t hst ↦
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hst (by linarith))) hε'.le
  rcases le_total (p a) (p z) with hle | hle
  · have h2 : 2 * ε' * Real.exp (-(C * D) * p a) ≤ ε * Real.exp (-C * p a) :=
      mul_exp_neg_mul_le (by positivity) hsmall hCC' hpa
    linarith [hmono _ _ hle]
  · have h2 : 2 * ε' * Real.exp (-(C * D) * p z) = ε * Real.exp (-C * (D * p z + E)) := by
      have : -C * (D * p z + E) = -C * E + -(C * D) * p z := by ring
      rw [this, Real.exp_add, hε'def]; ring
    have h3 : ‖a - z‖ ≤ ε * Real.exp (-C * (D * p z + E)) := by
      rw [norm_sub_rev]; linarith [hmono _ _ hle]
    have h4 : ε * Real.exp (-C * (D * p z + E)) ≤ c * Real.exp (-κ * p z) := by
      refine mul_le_mul hεc (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hl.c_pos.le
      nlinarith [mul_le_mul hκC (hl.le_mul_add_self hz) hpz hC.le]
    have h5 : p a ≤ D * p z + E := hl.le z hz a (h3.trans h4)
    have h6 : ε * Real.exp (-C * (D * p z + E)) ≤ ε * Real.exp (-C * p a) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left h5 (by linarith))) hε.le
    linarith [hmono _ _ hle]

/-- (b) ⇒ (a) with fixed constants, by induction on `n`. -/
private theorem exists_iUnion_aux {c κ D E ε C : ℝ} (hl : LocalControl Ω p c κ D E)
    (hε : 0 < ε) (hεc : ε ≤ c) (hκC : κ ≤ C) :
    ∀ (n : ℕ) (Λ : Set ℂ), Λ ⊆ Ω →
      (∀ z ∈ Λ, (Λ ∩ ball z (ε * Real.exp (-C * p z))).encard ≤ n) →
      ∃ L : Fin n → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsWeaklySeparated p (L i) := by
  have hC : 0 < C := hl.κ_pos.trans_le hκC
  have hD : 0 < D := one_pos.trans_le hl.one_le_D
  intro n
  induction n with
  | zero =>
    intro Λ _ h
    have hempty : Λ = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      have h0 := h z hz
      rw [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at h0
      exact (h0 ▸ ⟨hz, mem_ball_self (by positivity)⟩ : z ∈ (∅ : Set ℂ))
    exact ⟨finZeroElim, by simp [hempty], finZeroElim⟩
  | succ n ih =>
    intro Λ hΛ h
    set ε' := ε * Real.exp (-C * E) / 2
    set C' := C * D
    have hε' : 0 < ε' := by positivity
    have hC' : 0 < C' := by positivity
    have hr : ∀ z ∈ Λ, ε' * Real.exp (-C' * p z) ≤ ε' := fun z hz ↦
      mul_le_of_le_one_right hε'.le (Real.exp_le_one_iff.2
        (by nlinarith [hl.nonneg z (hΛ hz)]))
    -- a maximal subfamily with disjoint discs
    obtain ⟨Γ, hΓΛ, hdisj, hmax⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun z ↦ ball z (ε' * Real.exp (-C' * p z))) Λ (fun z ↦ ε' * Real.exp (-C' * p z)) 2
      one_lt_two (fun _ _ ↦ by positivity) ε' hr (fun _ _ ↦ nonempty_ball.2 (by positivity))
    have hnear : ∀ a ∈ Λ \ Γ, ∃ z ∈ Γ, ‖z - a‖ < ε * Real.exp (-C * p a) := by
      rintro a ⟨ha, -⟩
      obtain ⟨z, hz, hnd, -⟩ := hmax a ha
      rw [inter_comm] at hnd
      exact ⟨z, hz, norm_sub_lt_of_not_disjoint hl hε hεc hκC (hΛ ha) (hΛ (hΓΛ hz))
        (not_disjoint_iff_nonempty_inter.2 hnd)⟩
    have hrest : ∀ a ∈ Λ \ Γ, ((Λ \ Γ) ∩ ball a (ε * Real.exp (-C * p a))).encard ≤ n := by
      intro a ha
      obtain ⟨z, hz, hza⟩ := hnear a ha
      have hzn : z ∉ (Λ \ Γ) ∩ ball a (ε * Real.exp (-C * p a)) := fun h ↦ h.1.2 hz
      have hsub : insert z ((Λ \ Γ) ∩ ball a (ε * Real.exp (-C * p a))) ⊆
          Λ ∩ ball a (ε * Real.exp (-C * p a)) :=
        insert_subset ⟨hΓΛ hz, by rwa [mem_ball, dist_eq_norm]⟩
          (inter_subset_inter_left _ sdiff_subset)
      have := (encard_le_encard hsub).trans (h a ha.1)
      rw [encard_insert_of_notMem hzn, Nat.cast_add, Nat.cast_one] at this
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 this
    obtain ⟨L, hL, hs⟩ := ih (Λ \ Γ) (sdiff_subset.trans hΛ) hrest
    refine ⟨Fin.cons Γ L, ?_, Fin.cases ⟨ε', C', hε', hC', hdisj⟩ fun i ↦ by simpa using hs i⟩
    ext x
    have hx : x ∈ Λ ↔ x ∈ Γ ∨ x ∈ ⋃ i, L i := by
      rw [← hL]
      refine ⟨fun hx ↦ (em (x ∈ Γ)).imp_right fun h ↦ ⟨hx, h⟩, ?_⟩
      rintro (hx | hx)
      exacts [hΓΛ hx, hx.1]
    simp [hx]

/-- (b) ⇒ (a) in Lemma 2.4: if some discs `D(λ, ε e^{-C p(λ)})`, `λ ∈ Λ`, have at most `n` points
of `Λ`, then `Λ` is the union of `n` weakly separated sequences. -/
theorem HasFewNeighbours.exists_iUnion (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω)
    (h : HasFewNeighbours p Λ n) :
    ∃ L : Fin n → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsWeaklySeparated p (L i) := by
  obtain ⟨c, κ, D, E, hl⟩ := hp.exists_localControl
  obtain ⟨ε, C, hε, -, hb⟩ := h
  have hmin : 0 < min ε c := lt_min hε hl.c_pos
  refine exists_iUnion_aux hl hmin (min_le_right _ _) (le_max_right C κ) n Λ hΛ
    fun z hz ↦ (encard_le_encard (inter_subset_inter_right _ (ball_subset_ball ?_))).trans (hb z hz)
  exact mul_exp_neg_mul_le hmin.le (min_le_left _ _) (le_max_left _ _) (hp.nonneg z (hΛ hz))

/-! ### Lemma 2.4: (b) ⇒ (c) -/

/-- (b) ⇒ (c) in Lemma 2.4: if some discs `D(λ, ε e^{-C p(λ)})`, `λ ∈ Λ`, have at most `n + 1`
points of `Λ`, then `X^n_p(Λ) = X^{n+1}_p(Λ)`. -/
theorem HasFewNeighbours.diffSpace_eq (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω)
    (h : HasFewNeighbours p Λ (n + 1)) :
    diffSpace divDiff p Λ n = diffSpace divDiff p Λ (n + 1) := by
  refine Subset.antisymm ?_ (remark1_3 hp hΛ n)
  rintro ω ⟨A, B, hA, hB, hω⟩
  obtain ⟨ε, C, hε, hC, hb⟩ := h
  refine ⟨2 * A / ε, B + C, by positivity, by positivity, fun v hv hvΛ ↦ ?_⟩
  have hpv : ∀ i, 0 ≤ p (v i) := fun i ↦ hp.nonneg _ (hΛ (hvΛ i))
  obtain ⟨k, hk⟩ : ∃ k, v k ∉ ball (v 0) (ε * Real.exp (-C * p (v 0))) := by
    by_contra! hcon
    have hsub : range v ⊆ Λ ∩ ball (v 0) (ε * Real.exp (-C * p (v 0))) :=
      range_subset_iff.2 fun i ↦ ⟨hvΛ i, hcon i⟩
    have := (encard_le_encard hsub).trans (hb _ (hvΛ 0))
    rw [← image_univ, hv.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_le] at this
    omega
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hk (mem_ball_self (by positivity))
  set w := v ∘ Equiv.swap k (Fin.last (n + 1)) with hwdef
  have hw : Function.Injective w := hv.comp (Equiv.injective _)
  have hw0 : w 0 = v 0 := by
    rw [hwdef, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk0.symm]
    exact (Fin.last_pos' (n := n + 1)).ne
  have hwl : w (Fin.last (n + 1)) = v k := by
    rw [hwdef, Function.comp_apply, Equiv.swap_apply_right]
  have hsum : ∑ i, p (w i) = ∑ i, p (v i) :=
    Equiv.sum_comp (Equiv.swap k (Fin.last (n + 1))) fun i ↦ p (v i)
  have hpart : ∀ f : Fin (n + 1) → Fin (n + 2), Function.Injective f →
      ‖divDiff ω n (fun i ↦ w (f i))‖ ≤ A * Real.exp (B * ∑ i, p (v i)) := by
    intro f hf
    refine (hω _ (hw.comp hf) fun i ↦ hvΛ _).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hB.le)) hA.le
    rw [← hsum]
    calc ∑ i, p (w (f i)) = ∑ j ∈ Finset.univ.map ⟨f, hf⟩, p (w j) := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ j, p (w j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hpv _
  have hden : ε * Real.exp (-C * p (v 0)) ≤ ‖w (Fin.last (n + 1)) - w 0‖ := by
    rw [hwl, hw0, ← dist_eq_norm]
    exact not_lt.1 hk
  have hp0 : p (v 0) ≤ ∑ i, p (v i) :=
    Finset.single_le_sum (fun i _ ↦ hpv i) (Finset.mem_univ 0)
  rw [← divDiff_comp_perm hv (Equiv.swap k (Fin.last (n + 1))), ← hwdef, divDiff, norm_div]
  have hnum := (norm_sub_le _ _).trans (add_le_add (hpart _ (Fin.succ_injective _))
    (hpart _ (Fin.castSucc_injective _)))
  have hden' : ε * Real.exp (-C * ∑ i, p (v i)) ≤ ‖w (Fin.last (n + 1)) - w 0‖ :=
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hp0 (by linarith))) hε.le).trans hden
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden').trans_eq ?_
  rw [add_mul, Real.exp_add, neg_mul, Real.exp_neg]
  field_simp
  ring

/-! ### Lemma 2.4: (c) ⇒ (b) -/

/-- The points of `Λ` that have more than `n + 1` points of `Λ` in the disc of radius
`(l + 1)⁻¹ e^{-l p(z)}` cannot all lie in a fixed compact set, for `l ≥ m`. -/
private theorem exists_bad_notMem {Q : Set ℂ} (h0 : ∀ z ∈ Ω, 0 ≤ p z)
    (hΛ : IsDiscreteIn Λ Ω) (h : ¬ HasFewNeighbours p Λ (n + 1)) (hQ : IsCompact Q)
    (hQΩ : Q ⊆ Ω) (m : ℕ) :
    ∃ l, m ≤ l ∧ ∃ z ∈ Λ, z ∉ Q ∧ ((n + 1 : ℕ) : ℕ∞) <
      (Λ ∩ ball z (1 / ((l : ℝ) + 1) * Real.exp (-(l : ℝ) * p z))).encard := by
  have hev : ∀ z ∈ Λ ∩ Q, ∀ᶠ l : ℕ in atTop, ¬ ((n + 1 : ℕ) : ℕ∞) <
      (Λ ∩ ball z (1 / ((l : ℝ) + 1) * Real.exp (-(l : ℝ) * p z))).encard := by
    rintro z ⟨hzΛ, -⟩
    have hacc := hΛ.2 z (hΛ.1 hzΛ)
    rw [accPt_iff_nhds] at hacc
    push Not at hacc
    obtain ⟨U, hU, hUz⟩ := hacc
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
      with l hlδ
    have hpz := h0 z (hΛ.1 hzΛ)
    have hrad : 1 / ((l : ℝ) + 1) * Real.exp (-(l : ℝ) * p z) ≤ δ := by
      refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)).trans hlδ.le
      rw [neg_mul]
      exact neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg l) hpz)
    have hsub : Λ ∩ ball z (1 / ((l : ℝ) + 1) * Real.exp (-(l : ℝ) * p z)) ⊆ {z} :=
      fun x hx ↦ hUz x ⟨hδU (ball_subset_ball hrad hx.2), hx.1⟩
    refine not_lt.2 ((encard_le_encard hsub).trans ?_)
    rw [encard_singleton]
    exact_mod_cast Nat.le_add_left 1 n
  obtain ⟨l, hl, hlm⟩ := (((hΛ.finite_inter hQ hQΩ).eventually_all.2 hev).and
    (eventually_ge_atTop (max m 1))).exists
  have hl1 : (0 : ℝ) < l := by exact_mod_cast (le_max_right m 1).trans hlm
  obtain ⟨z, hz, hbad⟩ : ∃ z ∈ Λ, ((n + 1 : ℕ) : ℕ∞) <
      (Λ ∩ ball z (1 / ((l : ℝ) + 1) * Real.exp (-(l : ℝ) * p z))).encard := by
    by_contra! hcon
    exact h ⟨1 / ((l : ℝ) + 1), l, by positivity, hl1, hcon⟩
  exact ⟨l, (le_max_left _ _).trans hlm, z, hz, fun hzQ ↦ hl z ⟨hz, hzQ⟩ hbad, hbad⟩

/-- The sequence of points of `Λ` with many neighbours used in (c) ⇒ (b). -/
private theorem exists_bad_seq {c κ D E : ℝ}
    (hlc : LocalControl Ω p c κ D E) (hΛ : IsDiscreteIn Λ Ω)
    (h : ¬ HasFewNeighbours p Λ (n + 1)) :
    ∃ (a : ℕ → ℂ) (l : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono l ∧ (∀ k, a k ∈ Λ) ∧
      (∀ k, ρ k = 1 / ((l k : ℝ) + 1) * Real.exp (-(l k : ℝ) * p (a k))) ∧
      (∀ k, ((n + 1 : ℕ) : ℕ∞) < (Λ ∩ ball (a k) (ρ k)).encard) ∧
      (∀ k, closedBall (a k) (ρ k) ⊆ Ω) ∧
      (∀ j k, j ≠ k → ρ k < ‖a j - a k‖) ∧
      ∀ k z, ‖z - a k‖ < ρ k → p z ≤ D * p (a k) + E := by
  have hc := hlc.c_pos
  have hκ := hlc.κ_pos
  set s : ℂ → ℝ := fun z ↦ c * Real.exp (-κ * p z)
  set t : ℂ → ℝ := fun z ↦ c * Real.exp (-κ * E) * Real.exp (-(κ * D) * p z)
  obtain ⟨m, hm⟩ := exists_nat_ge (max (κ * D) (c⁻¹ * Real.exp (κ * E)))
  have hsub : ∀ z ∈ Λ, closedBall z (s z) ⊆ Ω := fun z hz w hw ↦
    hlc.mem z (hΛ.1 hz) w (by rwa [mem_closedBall, dist_eq_norm] at hw)
  obtain ⟨f, hf, hf'⟩ := exists_seq_of_forall_finset_exists
    (fun x : ℕ × ℂ ↦ m ≤ x.1 ∧ x.2 ∈ Λ ∧ ((n + 1 : ℕ) : ℕ∞) <
      (Λ ∩ ball x.2 (1 / ((x.1 : ℝ) + 1) * Real.exp (-(x.1 : ℝ) * p x.2))).encard)
    (fun x y ↦ x.1 < y.1 ∧ y.2 ∉ closedBall x.2 (s x.2)) fun F hF ↦ by
      have hQ : IsCompact (⋃ x ∈ F, closedBall x.2 (s x.2)) :=
        F.isCompact_biUnion fun x _ ↦ isCompact_closedBall _ _
      obtain ⟨l, hl, z, hz, hzQ, hbad⟩ := exists_bad_notMem hlc.nonneg hΛ h hQ
        (iUnion₂_subset fun x hx ↦ hsub _ (hF x hx).2.1) (max m (F.sup Prod.fst + 1))
      refine ⟨(l, z), ⟨(le_max_left _ _).trans hl, hz, hbad⟩, fun x hx ↦ ⟨?_, fun hmem ↦
        hzQ (mem_iUnion₂.2 ⟨x, hx, hmem⟩)⟩⟩
      have h1 : x.1 ≤ F.sup Prod.fst := Finset.le_sup (f := Prod.fst) hx
      exact lt_of_lt_of_le (Nat.lt_succ_of_le h1) ((le_max_right _ _).trans hl)
  set a : ℕ → ℂ := fun k ↦ (f k).2
  set l : ℕ → ℕ := fun k ↦ (f k).1
  set ρ : ℕ → ℝ := fun k ↦ 1 / ((l k : ℝ) + 1) * Real.exp (-(l k : ℝ) * p (a k))
  have haΛ : ∀ k, a k ∈ Λ := fun k ↦ (hf k).2.1
  have hpa : ∀ k, 0 ≤ p (a k) := fun k ↦ hlc.nonneg _ (hΛ.1 (haΛ k))
  have hts : ∀ j k, p (a j) ≤ D * p (a k) + E → t (a k) ≤ s (a j) := fun j k h ↦
    mul_exp_neg_mul_le_of_le_mul_add hc.le hκ.le h
  have hρt : ∀ k, ρ k ≤ t (a k) := by
    intro k
    have hml : (m : ℝ) ≤ l k := by exact_mod_cast (hf k).1
    have h1 : κ * D ≤ l k := ((le_max_left _ _).trans hm).trans hml
    have h2 : c⁻¹ * Real.exp (κ * E) ≤ (l k : ℝ) + 1 :=
      (((le_max_right _ _).trans hm).trans hml).trans (by linarith)
    have h3 : 1 / ((l k : ℝ) + 1) ≤ c * Real.exp (-κ * E) := by
      refine (one_div_le_one_div_of_le (by positivity) h2).trans_eq ?_
      rw [neg_mul, Real.exp_neg, one_div, mul_inv, inv_inv]
    refine mul_le_mul h3 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right (neg_le_neg h1) (hpa k)
  have htsk : ∀ k, t (a k) ≤ s (a k) := fun k ↦
    hts k k (hlc.le_mul_add_self (hΛ.1 (haΛ k)))
  have hρs : ∀ k, ρ k ≤ s (a k) := fun k ↦ (hρt k).trans (htsk k)
  refine ⟨a, l, ρ, fun j k hjk ↦ (hf' j k hjk).1, haΛ, fun k ↦ rfl, fun k ↦ (hf k).2.2,
    fun k ↦ (closedBall_subset_closedBall (hρs k)).trans (hsub _ (haΛ k)), fun j k hjk ↦ ?_,
    fun k z hz ↦ hlc.le _ (hΛ.1 (haΛ k)) z (hz.le.trans (hρs k))⟩
  refine (hρt k).trans_lt ?_
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · have h1 : s (a j) < ‖a k - a j‖ := by
      rw [← dist_eq_norm]
      exact not_le.1 (hf' j k hlt).2
    rw [norm_sub_rev] at h1
    by_contra! hcon
    have h2 : p (a j) ≤ D * p (a k) + E := hlc.le _ (hΛ.1 (haΛ k)) _ (hcon.trans (htsk k))
    linarith [hts j k h2]
  · have h1 : s (a k) < ‖a j - a k‖ := by
      rw [← dist_eq_norm]
      exact not_le.1 (hf' k j hlt).2
    exact (htsk k).trans_lt h1

/-- Among the sets of `n` points of `Λ`, the product of a function is minimal on one contained in
`F`, if `f ≤ ρ` on `F` and `ρ ≤ f` on the rest of `Λ`. -/
private theorem exists_min_prod {f : ℂ → ℝ} {F : Finset ℂ} {ρ : ℝ} (hf : ∀ z, 0 ≤ f z)
    (hρ : 0 ≤ ρ) (hn : n ≤ F.card) (hin : ∀ z ∈ F, f z ≤ ρ)
    (hout : ∀ z ∈ Λ, z ∉ F → ρ ≤ f z) :
    ∃ S ⊆ F, S.card = n ∧
      ∀ T : Finset ℂ, ↑T ⊆ Λ → T.card = n → ∏ z ∈ S, f z ≤ ∏ z ∈ T, f z := by
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (F.powersetCard n) (fun S ↦ ∏ z ∈ S, f z)
    (Finset.powersetCard_nonempty.2 hn)
  rw [Finset.mem_powersetCard] at hS
  refine ⟨S, hS.1, hS.2, fun T hT hTn ↦ ?_⟩
  have hcard : (T \ F).card ≤ (F \ T).card := Finset.card_sdiff_le_card_sdiff_iff.2 (hTn ▸ hn)
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hcard
  have hdisj : Disjoint (T ∩ F) U :=
    Finset.disjoint_left.2 fun x hx hxU ↦ (Finset.mem_sdiff.1 (hU hxU)).2
      (Finset.mem_inter.1 hx).1
  have hT' : (T ∩ F) ∪ U ∈ F.powersetCard n := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.union_subset Finset.inter_subset_right (hU.trans Finset.sdiff_subset), ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, hUc, Finset.card_inter_add_card_sdiff, hTn]
  refine (hmin _ hT').trans ?_
  rw [Finset.prod_union hdisj, ← Finset.prod_inter_mul_prod_sdiff T F f]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun z _ ↦ hf z)
  calc ∏ z ∈ U, f z ≤ ∏ _z ∈ U, ρ :=
        Finset.prod_le_prod₀ (fun z _ ↦ hf z) fun z hz ↦ hin z (Finset.mem_sdiff.1 (hU hz)).1
    _ = ∏ _z ∈ T \ F, ρ := by rw [Finset.prod_const, Finset.prod_const, hUc]
    _ ≤ ∏ z ∈ T \ F, f z :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hρ) fun z hz ↦
          hout z (hT (Finset.mem_sdiff.1 hz).1) (Finset.mem_sdiff.1 hz).2

/-- A divided difference with `n + 2` nodes, the first one `a` and `ω = 0` at the others. -/
private theorem exists_divDiff_of_eq_zero {ω : ℂ → ℂ} {W : Finset ℂ} {a : ℂ} (hW : W.card = n + 1)
    (hWΛ : ↑W ⊆ Λ) (ha : a ∈ Λ) (haW : a ∉ W) (hω : ∀ z ∈ W, ω z = 0) :
    ∃ v : Fin (n + 2) → ℂ, Function.Injective v ∧ (∀ i, v i ∈ Λ) ∧
      ‖divDiff ω (n + 1) v‖ = ‖ω a‖ / ∏ z ∈ W, ‖a - z‖ ∧
      ∑ i, p (v i) = p a + ∑ z ∈ W, p z := by
  set e : Fin (n + 1) → ℂ := fun i ↦ (W.equivFin.symm (i.cast hW.symm) : ℂ)
  have hemem : ∀ i, e i ∈ W := fun i ↦ (W.equivFin.symm (i.cast hW.symm)).property
  have heinj : Function.Injective e := fun i j hij ↦
    Fin.cast_injective hW.symm (W.equivFin.symm.injective (Subtype.ext hij))
  have hprod : ∀ {M : Type} [CommMonoid M] (g : ℂ → M), ∏ i, g (e i) = ∏ z ∈ W, g z := by
    intro M _ g
    rw [← Finset.prod_coe_sort W g]
    exact Fintype.prod_equiv ((finCongr hW.symm).trans W.equivFin.symm) _ _ fun _ ↦ rfl
  have hsum : ∑ i, p (e i) = ∑ z ∈ W, p z := by
    rw [← Finset.sum_coe_sort W p]
    exact Fintype.sum_equiv ((finCongr hW.symm).trans W.equivFin.symm) _ _ fun _ ↦ rfl
  set v : Fin (n + 2) → ℂ := Fin.cons a e with hv
  have hvinj : Function.Injective v :=
    Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ ↦ haW (hi ▸ hemem i), heinj⟩
  refine ⟨v, hvinj, Fin.cases ha fun i ↦ hWΛ (hemem i), ?_, ?_⟩
  · have hzero : ∀ i, i ≠ 0 → ω (v i) = 0 := by
      intro i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      rw [hv, Fin.cons_succ]
      exact hω _ (hemem j)
    have herase : ∏ j ∈ Finset.univ.erase 0, (v 0 - v j) = ∏ z ∈ W, (a - z) := by
      rw [← hprod fun z ↦ a - z, Fin.univ_succ, Finset.erase_cons, Finset.prod_map]
      rfl
    rw [divDiff_eq_of_eq_zero hvinj 0 hzero, herase, norm_div, norm_prod]
    rfl
  · rw [Fin.sum_univ_succ, ← hsum]
    rfl

/-- The `n` nearest points of `a`, and one more point of `Λ` in the disc `D(a, ρ)`. -/
private theorem exists_nearest {a : ℂ} {ρ : ℝ} (hΛ : IsDiscreteIn Λ Ω) (hρ0 : 0 < ρ)
    (hΩ : closedBall a ρ ⊆ Ω) (hbad : ((n + 1 : ℕ) : ℕ∞) < (Λ ∩ ball a ρ).encard) :
    ∃ (S : Finset ℂ) (μ : ℂ), S.card = n ∧ μ ∉ S ∧
      (∀ z ∈ insert μ S, z ∈ Λ ∧ z ≠ a ∧ ‖z - a‖ < ρ) ∧
      ∀ T : Finset ℂ, ↑T ⊆ Λ \ {a} → T.card = n →
        ∏ z ∈ S, ‖a - z‖ ≤ ∏ z ∈ T, ‖a - z‖ := by
  have hfin : (Λ ∩ ball a ρ).Finite :=
    (hΛ.finite_inter (isCompact_closedBall _ _) hΩ).subset
      (inter_subset_inter_right _ ball_subset_closedBall)
  set F := hfin.toFinset.erase a with hFdef
  have hmemF : ∀ z, z ∈ F ↔ z ≠ a ∧ z ∈ Λ ∧ ‖z - a‖ < ρ := by
    intro z
    rw [hFdef, Finset.mem_erase, Finite.mem_toFinset, mem_inter_iff, mem_ball, dist_eq_norm]
  have hFcard : n + 1 ≤ F.card := by
    have h1 := hbad
    rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_lt] at h1
    have h2 := Finset.pred_card_le_card_erase (s := hfin.toFinset) (a := a)
    rw [← hFdef] at h2
    omega
  obtain ⟨S, hSF, hSn, hSmin⟩ := exists_min_prod (Λ := Λ \ {a}) (n := n)
    (f := fun z ↦ ‖a - z‖) (F := F) (ρ := ρ) (fun _ ↦ norm_nonneg _) hρ0.le
    (by omega)
    (fun z hz ↦ by rw [norm_sub_rev]; exact ((hmemF z).1 hz).2.2.le)
    (fun z hz hzF ↦ by
      rw [norm_sub_rev]
      exact not_lt.1 fun h ↦ hzF ((hmemF z).2 ⟨hz.2, hz.1, h⟩))
  obtain ⟨μ, hμF, hμS⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := F) (by omega)
  refine ⟨S, μ, hSn, hμS, fun z hz ↦ ?_, hSmin⟩
  have hzF : z ∈ F := by
    rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [hμF, hSF hz]
  have := (hmemF z).1 hzF
  exact ⟨this.2.1, this.1, this.2.2⟩

/-- The sequence of step 4 belongs to `X^n`. -/
private theorem extend_mem_diffSpace {a : ℕ → ℂ} {S : ℕ → Finset ℂ} (h0 : ∀ z ∈ Ω, 0 ≤ p z)
    (hΛ : Λ ⊆ Ω) (hainj : Function.Injective a)
    (hmin : ∀ k, ∀ T : Finset ℂ, ↑T ⊆ Λ \ {a k} → T.card = n →
      ∏ z ∈ S k, ‖a k - z‖ ≤ ∏ z ∈ T, ‖a k - z‖) :
    Function.extend a (fun k ↦ ∏ z ∈ S k, (a k - z)) 0 ∈ diffSpace divDiff p Λ n := by
  set ω : ℂ → ℂ := Function.extend a (fun k ↦ ∏ z ∈ S k, (a k - z)) 0 with hωdef
  have hωa : ∀ k, ω (a k) = ∏ z ∈ S k, (a k - z) := fun k ↦ hainj.extend_apply _ _ _
  refine ⟨n + 1, 1, by positivity, one_pos, fun v hv hvΛ ↦ ?_⟩
  have hterm : ∀ i, ‖ω (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j)‖ ≤ 1 := by
    intro i
    by_cases hi : ∃ k, a k = v i
    · obtain ⟨k, hk⟩ := hi
      set T := (Finset.univ.erase i).image v with hT
      have hTsub : ↑T ⊆ Λ \ {a k} := by
        intro z hz
        rw [hT, Finset.coe_image] at hz
        obtain ⟨j, hj, rfl⟩ := hz
        refine ⟨hvΛ j, fun h ↦ ?_⟩
        exact (Finset.mem_erase.1 hj).1 (hv (h.trans hk))
      have hTn : T.card = n := by
        rw [hT, Finset.card_image_of_injective _ hv, Finset.card_erase_of_mem
          (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      have h1 := hmin k T hTsub hTn
      rw [hT, Finset.prod_image hv.injOn, hk] at h1
      rw [← hk, hωa, norm_div, norm_prod, norm_prod, hk]
      exact div_le_one_of_le₀ h1 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · rw [hωdef, Function.extend_apply' _ _ _ hi]
      simp
  rw [divDiff_eq_sum hv]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, Nat.cast_add,
    Nat.cast_one]
  refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
  rw [one_mul]
  exact Finset.sum_nonneg fun i _ ↦ h0 _ (hΛ (hvΛ i))

/-- The sequence of step 4 does not belong to `X^{n+1}`. -/
private theorem extend_notMem_diffSpace {a : ℕ → ℂ} {l : ℕ → ℕ} {ρ : ℕ → ℝ} {S : ℕ → Finset ℂ}
    {μ : ℕ → ℂ} {D E : ℝ} (h0 : ∀ z ∈ Ω, 0 ≤ p z) (hΛ : Λ ⊆ Ω) (hainj : Function.Injective a)
    (hl : StrictMono l) (haΛ : ∀ k, a k ∈ Λ)
    (hρ : ∀ k, ρ k = 1 / ((l k : ℝ) + 1) * Real.exp (-(l k : ℝ) * p (a k)))
    (hsep : ∀ j k, j ≠ k → ρ k < ‖a j - a k‖)
    (hpnear : ∀ k z, ‖z - a k‖ < ρ k → p z ≤ D * p (a k) + E)
    (hSn : ∀ k, (S k).card = n) (hμS : ∀ k, μ k ∉ S k)
    (hnear : ∀ k, ∀ z ∈ insert (μ k) (S k), z ∈ Λ ∧ z ≠ a k ∧ ‖z - a k‖ < ρ k) :
    Function.extend a (fun k ↦ ∏ z ∈ S k, (a k - z)) 0 ∉ diffSpace divDiff p Λ (n + 1) := by
  set ω : ℂ → ℂ := Function.extend a (fun k ↦ ∏ z ∈ S k, (a k - z)) 0
  have hωa : ∀ k, ω (a k) = ∏ z ∈ S k, (a k - z) := fun k ↦ hainj.extend_apply _ _ _
  rintro ⟨A, B, hA, hB, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (max (B * ((n + 1) * D + 1)) (A * Real.exp (B * (n + 1) * E)))
  have hW : ∀ z ∈ insert (μ k) (S k), ω z = 0 := by
    intro z hz
    obtain ⟨-, hne, hlt⟩ := hnear k z hz
    refine (Function.extend_apply' _ _ _ ?_).trans rfl
    rintro ⟨j, rfl⟩
    have hjk : j ≠ k := fun h ↦ hne (h ▸ rfl)
    exact (hsep j k hjk).not_gt hlt
  have hWn : (insert (μ k) (S k)).card = n + 1 := by
    rw [Finset.card_insert_of_notMem (hμS k), hSn]
  obtain ⟨v, hv, hvΛ, hval, hsum⟩ := exists_divDiff_of_eq_zero (p := p) (Λ := Λ) (ω := ω)
    (a := a k) hWn (fun z hz ↦ (hnear k z hz).1) (haΛ k)
    (fun h ↦ (hnear k _ h).2.1 rfl) hW
  obtain ⟨-, -, hμlt⟩ := hnear k (μ k) (Finset.mem_insert_self _ _)
  have hpos : ∀ z ∈ insert (μ k) (S k), 0 < ‖a k - z‖ := fun z hz ↦
    norm_pos_iff.2 (sub_ne_zero.2 (hnear k z hz).2.1.symm)
  have hSpos : 0 < ∏ z ∈ S k, ‖a k - z‖ :=
    Finset.prod_pos fun z hz ↦ hpos z (Finset.mem_insert_of_mem hz)
  have hval' : ‖divDiff ω (n + 1) v‖ = 1 / ‖a k - μ k‖ := by
    rw [hval, hωa, norm_prod, Finset.prod_insert (hμS k), div_mul_cancel_right₀ hSpos.ne',
      one_div]
  have h1 : 1 / ρ k ≤ ‖divDiff ω (n + 1) v‖ := by
    rw [hval']
    refine one_div_le_one_div_of_le (hpos _ (Finset.mem_insert_self _ _)) ?_
    rw [norm_sub_rev]
    exact hμlt.le
  have h2 := h1.trans (hbound v hv hvΛ)
  have hpa : 0 ≤ p (a k) := h0 _ (hΛ (haΛ k))
  have h3 : ∑ z ∈ insert (μ k) (S k), p z ≤ (n + 1) * (D * p (a k) + E) := by
    have := Finset.sum_le_card_nsmul (insert (μ k) (S k)) p (D * p (a k) + E)
      fun z hz ↦ hpnear k z (hnear k z hz).2.2
    rwa [hWn, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at this
  have h4 : B * ∑ i, p (v i) ≤ B * (n + 1) * E + B * ((n + 1) * D + 1) * p (a k) := by
    rw [hsum]
    nlinarith [mul_le_mul_of_nonneg_left h3 hB.le]
  have hkl : (k : ℝ) ≤ l k := by exact_mod_cast hl.id_le k
  have h5 : B * ((n + 1) * D + 1) * p (a k) ≤ l k * p (a k) :=
    mul_le_mul_of_nonneg_right (((le_max_left _ _).trans hk).trans hkl) hpa
  have h6 : ((l k : ℝ) + 1) * Real.exp (l k * p (a k)) ≤
      A * Real.exp (B * (n + 1) * E) * Real.exp (l k * p (a k)) := by
    have : 1 / ρ k = ((l k : ℝ) + 1) * Real.exp (l k * p (a k)) := by
      rw [hρ k, neg_mul, Real.exp_neg, one_div, mul_inv, inv_inv, one_div, inv_inv]
    rw [← this, mul_assoc, ← Real.exp_add]
    exact h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hA.le)
  have h7 := le_of_mul_le_mul_right h6 (Real.exp_pos _)
  linarith [(le_max_right _ _).trans hk]

/-- (c) ⇒ (b) in Lemma 2.4: if `X^n_p(Λ) = X^{n+1}_p(Λ)`, then some discs
`D(λ, ε e^{-C p(λ)})`, `λ ∈ Λ`, have at most `n + 1` points of `Λ`. -/
theorem hasFewNeighbours_of_diffSpace_eq (hp : IsHormanderWeight Ω p) (hΛ : IsDiscreteIn Λ Ω)
    (h : diffSpace divDiff p Λ n = diffSpace divDiff p Λ (n + 1)) :
    HasFewNeighbours p Λ (n + 1) := by
  by_contra hcon
  obtain ⟨c, κ, D, E, hlc⟩ := hp.exists_localControl
  obtain ⟨a, l, ρ, hl, haΛ, hρ, hbad, hΩ, hsep, hpnear⟩ := exists_bad_seq hlc hΛ hcon
  have hρ0 : ∀ k, 0 < ρ k := fun k ↦ by rw [hρ k]; positivity
  have hainj : Function.Injective a := by
    intro j k hjk
    by_contra hne
    have := hsep j k hne
    rw [hjk, sub_self, norm_zero] at this
    exact (hρ0 k).not_gt this
  choose S μ hSn hμS hnear hmin using fun k ↦
    exists_nearest (n := n) hΛ (hρ0 k) (hΩ k) (hbad k)
  have hmem := extend_mem_diffSpace hlc.nonneg hΛ.1 hainj hmin
  rw [h] at hmem
  exact extend_notMem_diffSpace hlc.nonneg hΛ.1 hainj hl haΛ hρ hsep hpnear hSn hμS hnear hmem

/-! ### Lemma 2.4 and Corollary 2.5 -/

/-- **Lemma 2.4**: for `n ≥ 1`, `Λ` is the union of `n` weakly separated sequences if and only if
for some `ε, C > 0` the discs `D(λ, ε e^{-C p(λ)})`, `λ ∈ Λ`, have at most `n` points of `Λ`, if and
only if `X^{n-1}_p(Λ) = X^n_p(Λ)`. -/
theorem lemma2_4 (hp : IsHormanderWeight Ω p) (hΛ : IsDiscreteIn Λ Ω) (hn : 1 ≤ n) :
    List.TFAE [∃ L : Fin n → Set ℂ, Λ = ⋃ i, L i ∧ ∀ i, IsWeaklySeparated p (L i),
      ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z ∈ Λ, (Λ ∩ ball z (ε * Real.exp (-C * p z))).encard ≤ n,
      diffSpace divDiff p Λ (n - 1) = diffSpace divDiff p Λ n] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  tfae_have 1 → 2 := fun ⟨_, hL, hs⟩ ↦ hasFewNeighbours_of_iUnion hp hΛ.1 hL hs
  tfae_have 2 → 1 := fun h ↦ HasFewNeighbours.exists_iUnion hp hΛ.1 h
  tfae_have 2 → 3 := fun h ↦ HasFewNeighbours.diffSpace_eq hp hΛ.1 h
  tfae_have 3 → 2 := fun h ↦ hasFewNeighbours_of_diffSpace_eq hp hΛ h
  tfae_finish

/-- **Corollary 2.5**: an interpolating sequence is weakly separated. This is the proof of the
paper; `IsInterpolating.isWeaklySeparated` is the other one, from Lemma 4.1 (i), and it does not
assume that `Λ` is discrete. -/
theorem corollary2_5 (hp : IsHormanderWeight Ω p) (hΛ : IsDiscreteIn Λ Ω)
    (h : IsInterpolating Ω p Λ) : IsWeaklySeparated p Λ := by
  have h01 : diffSpace divDiff p Λ (1 - 1) = diffSpace divDiff p Λ 1 := by
    refine Subset.antisymm ?_ (remark1_3 hp hΛ.1 0)
    rw [Nat.sub_self, diffSpace_zero, ← h]
    exact proposition2_1 hp hΛ.1 1
  obtain ⟨L, hL, hs⟩ := ((lemma2_4 hp hΛ le_rfl).out 3 1).1 h01
  have : Λ = L 0 := by rw [hL]; ext x; simp
  exact this ▸ hs 0

end HormanderTraces

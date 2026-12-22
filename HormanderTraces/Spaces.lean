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
separated) of X. Massaneda, J. Ortega-Cerdà and M. Ounaïes, *Traces of Hörmander algebras on
discrete sequences* (2009).

For Remark 1.3, given different nodes `v₀, …, vₙ` one takes `n + 1` further points `μ₀, …, μₙ` of a
fixed finite subset of `Λ` and passes from `Δⁿω(μ)` to `Δⁿω(v)` in `n + 1` steps along the sequence
`(μ₀, …, μₙ, v₀, …, vₙ)`, each step being a difference of order `n + 1` times the distance of two
points. If `Λ` is finite there is nothing to estimate. Remark 2.3 is an induction on the order, the
weak separation bounding the denominator of the recursion from below.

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
  ext ω
  constructor
  · rintro ⟨A, B, hA, hB, h⟩
    refine ⟨A, B, hA, hB, fun z hz ↦ ?_⟩
    simpa [divDiff] using h (fun _ ↦ z) (fun i j _ ↦ Subsingleton.elim (α := Fin 1) i j) fun _ ↦ hz
  · rintro ⟨A, B, hA, hB, h⟩
    refine ⟨A, B, hA, hB, fun v _ hv ↦ ?_⟩
    simpa [divDiff] using h _ (hv 0)

/-- The sum of a nonnegative function over an injective family in `t` is at most its sum
over `t`. -/
private lemma sum_comp_le_sum {ι α : Type*} [Fintype ι] {g : ι → α} (hg : Function.Injective g)
    {t : Finset α} (hgt : ∀ i, g i ∈ t) {f : α → ℝ} (hf : ∀ a ∈ t, 0 ≤ f a) :
    ∑ i, f (g i) ≤ ∑ a ∈ t, f a := by
  refine (Finset.sum_map Finset.univ ⟨g, hg⟩ f).symm.trans_le ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) fun a ha _ ↦ hf a ha
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
  exact hgt i

/-- `|z - w| ≤ (1 + |w|) (1 + |z|)`. -/
private lemma norm_sub_le_one_add_mul_one_add (z w : ℂ) : ‖z - w‖ ≤ (1 + ‖w‖) * (1 + ‖z‖) :=
  (norm_sub_le z w).trans (by nlinarith [norm_nonneg z, norm_nonneg w])

/-- On a finite set there are finitely many tuples of nodes, so that every sequence belongs to
every `X^n_p(Λ)`. -/
private lemma mem_diffSpace_of_finite (hfin : Λ.Finite) (hp0 : ∀ z ∈ Λ, 0 ≤ p z) (ω : ℂ → ℂ)
    (n : ℕ) : ω ∈ diffSpace divDiff p Λ n := by
  have hS : {v : Fin (n + 1) → ℂ | ∀ i, v i ∈ Λ}.Finite := Set.Finite.pi' fun _ ↦ hfin
  refine ⟨∑ v ∈ hS.toFinset, ‖divDiff ω n v‖ + 1, 1, by positivity, one_pos,
    fun v _ hv ↦ ?_⟩
  have h1 : ‖divDiff ω n v‖ ≤ ∑ w ∈ hS.toFinset, ‖divDiff ω n w‖ :=
    Finset.single_le_sum (f := fun w ↦ ‖divDiff ω n w‖) (fun _ _ ↦ norm_nonneg _)
      (hS.mem_toFinset.2 hv)
  have h2 : 1 ≤ Real.exp (1 * ∑ i, p (v i)) :=
    Real.one_le_exp (by rw [one_mul]; exact Finset.sum_nonneg fun i _ ↦ hp0 _ (hv i))
  exact (h1.trans (le_add_of_nonneg_right zero_le_one)).trans
    (le_mul_of_one_le_right (by positivity) h2)

/-- A set with `2(n + 1)` points contains `n + 1` different points which are not among `n + 1`
given nodes. -/
private lemma exists_injective_ne {n : ℕ} {F : Finset ℂ} (hF : (n + 1) + (n + 1) ≤ F.card)
    (v : Fin (n + 1) → ℂ) :
    ∃ μ : Fin (n + 1) → ℂ, Function.Injective μ ∧ (∀ i, μ i ∈ F) ∧ ∀ i j, μ i ≠ v j := by
  have hcard : n + 1 ≤ (F \ Finset.univ.image v).card := by
    have h1 := Finset.le_card_sdiff (Finset.univ.image v) F
    have h2 : (Finset.univ.image v).card ≤ n + 1 :=
      Finset.card_image_le.trans_eq (Finset.card_fin _)
    omega
  obtain ⟨G, hG, hGc⟩ := Finset.exists_subset_card_eq hcard
  set e := (G.equivFinOfCardEq hGc).symm
  have hμ : ∀ i, (e i : ℂ) ∈ F ∧ (e i : ℂ) ∉ Finset.univ.image v := fun i ↦
    Finset.mem_sdiff.1 (hG (e i).property)
  exact ⟨fun i ↦ e i, Subtype.val_injective.comp e.injective, fun i ↦ (hμ i).1,
    fun i j hij ↦ (hμ i).2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hij.symm⟩)⟩

/-- The telescopic estimate of Remark 1.3. Along a sequence `u₀, …, u₂ₙ₊₁` of different points of
`Λ`, the difference of the `n`-th divided differences at the last and at the first `n + 1` points
is a sum of `n + 1` terms `Δⁿ⁺¹ω(uₛ, …, uₛ₊ₙ₊₁) (uₛ₊ₙ₊₁ - uₛ)`. -/
private lemma norm_divDiff_sub_le {ω : ℂ → ℂ} {n : ℕ} {A B R T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp0 : ∀ z ∈ Λ, 0 ≤ p z)
    (h : ∀ v : Fin (n + 2) → ℂ, Function.Injective v → (∀ i, v i ∈ Λ) →
      ‖divDiff ω (n + 1) v‖ ≤ A * Real.exp (B * ∑ i, p (v i)))
    {u : ℕ → ℂ} (hui : Set.InjOn u (Finset.range ((n + 1) + (n + 1))))
    (huΛ : ∀ k < (n + 1) + (n + 1), u k ∈ Λ) (hR : ∀ s < n + 1, ‖u (n + 1 + s) - u s‖ ≤ R)
    (hT : ∑ k ∈ Finset.range ((n + 1) + (n + 1)), p (u k) ≤ T) :
    ‖divDiff ω n (fun i ↦ u (n + 1 + i)) - divDiff ω n (fun i ↦ u i)‖ ≤
      (n + 1) * (A * Real.exp (B * T) * R) := by
  set W : ℕ → ℂ := fun s ↦ divDiff ω n fun i ↦ u (s + i) with hW
  have hstep : ∀ s ∈ Finset.range (n + 1), ‖W (s + 1) - W s‖ ≤ A * Real.exp (B * T) * R := by
    intro s hs
    rw [Finset.mem_range] at hs
    set t : Fin (n + 2) → ℂ := fun i ↦ u (s + i) with ht
    have hmem : ∀ i : Fin (n + 2), s + (i : ℕ) ∈ Finset.range ((n + 1) + (n + 1)) := fun i ↦
      Finset.mem_range.2 (by omega)
    have hinj : Function.Injective fun i : Fin (n + 2) ↦ s + (i : ℕ) := fun i j hij ↦
      Fin.ext (Nat.add_left_cancel hij)
    have hti : Function.Injective t := fun i j hij ↦ hinj (hui (hmem i) (hmem j) hij)
    have htΛ : ∀ i, t i ∈ Λ := fun i ↦ huΛ _ (Finset.mem_range.1 (hmem i))
    have hne : u (n + 1 + s) - u s ≠ 0 := sub_ne_zero.2 fun he ↦ by
      have := hui (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) he
      omega
    have hrec : W (s + 1) - W s = divDiff ω (n + 1) t * (u (n + 1 + s) - u s) := by
      have h1 : (fun i : Fin (n + 1) ↦ t i.succ) = fun i : Fin (n + 1) ↦ u (s + 1 + i) := by
        funext i
        simp only [ht, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1]
      have h2 : t (Fin.last (n + 1)) = u (n + 1 + s) := congrArg u (Nat.add_comm _ _)
      have h3 : t 0 = u s := rfl
      have h4 : (fun i : Fin (n + 1) ↦ t i.castSucc) = fun i : Fin (n + 1) ↦ u (s + i) := rfl
      rw [divDiff, h1, h2, h3, h4, div_mul_cancel₀ _ hne]
    have htsum : ∑ i, p (t i) ≤ T :=
      (sum_comp_le_sum (f := fun k ↦ p (u k)) hinj hmem
        fun k hk ↦ hp0 _ (huΛ _ (Finset.mem_range.1 hk))).trans hT
    rw [hrec, norm_mul]
    exact mul_le_mul ((h t hti htΛ).trans (by gcongr)) (hR s hs) (norm_nonneg _) (by positivity)
  have hfirst : W 0 = divDiff ω n fun i ↦ u i := by simp only [hW, Nat.zero_add]
  rw [← hfirst, show divDiff ω n (fun i ↦ u (n + 1 + i)) = W (n + 1) from rfl,
    ← Finset.sum_range_sub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hstep).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]

/-- **Remark 1.3**: `X^{n+1}_p(Λ) ⊆ X^n_p(Λ)`. -/
theorem remark1_3 (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω) (n : ℕ) :
    diffSpace divDiff p Λ (n + 1) ⊆ diffSpace divDiff p Λ n := by
  rintro ω ⟨A, B, hA, hB, h⟩
  have hp0 : ∀ z ∈ Λ, 0 ≤ p z := fun z hz ↦ hp.nonneg z (hΛ hz)
  rcases Λ.finite_or_infinite with hfin | hinf
  -- there may be too few points
  · exact mem_diffSpace_of_finite hfin hp0 ω n
  obtain ⟨A₁, B₁, hA₁, hB₁, hg⟩ := hp.exists_one_add_norm_le
  obtain ⟨F, hFΛ, hF⟩ := hinf.exists_subset_card_eq ((n + 1) + (n + 1))
  set P := ∑ z ∈ F, p z
  set K := ∑ z ∈ F, (1 + ‖z‖)
  set M := ∑ t ∈ Fintype.piFinset fun _ : Fin (n + 1) ↦ F, ‖divDiff ω n t‖
  have : 0 ≤ P := Finset.sum_nonneg fun z hz ↦ hp0 z (hFΛ hz)
  have : 0 ≤ K := Finset.sum_nonneg fun z _ ↦ by positivity
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set Q := (n + 1) * (A * Real.exp (B * P) * (K * A₁)) with hQ
  have : 0 ≤ Q := by positivity
  refine ⟨M + Q + 1, B + B₁, by positivity, by positivity, fun v hvi hv ↦ ?_⟩
  set S := ∑ i, p (v i)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hp0 _ (hv i)
  obtain ⟨μ, hμi, hμF, hμv⟩ := exists_injective_ne hF.ge v
  -- the sequence `(μ₀, …, μₙ, v₀, …, vₙ)`
  set a : Fin ((n + 1) + (n + 1)) → ℂ := Fin.append μ v with ha
  have hai : Function.Injective a := Fin.append_injective_iff.2 ⟨hμi, hvi, hμv⟩
  set u : ℕ → ℂ := Function.extend Fin.val a 0
  have hua : ∀ k, u k.val = a k := fun k ↦ Fin.val_injective.extend_apply _ _ k
  have huμ : ∀ i : Fin (n + 1), u i = μ i := fun i ↦
    (hua (Fin.castAdd (n + 1) i)).trans (Fin.append_left μ v i)
  have huv : ∀ i : Fin (n + 1), u (n + 1 + i) = v i := fun i ↦
    (hua (Fin.natAdd (n + 1) i)).trans (Fin.append_right μ v i)
  have hui : Set.InjOn u (Finset.range ((n + 1) + (n + 1))) := by
    intro k hk l hl hkl
    rw [Finset.coe_range] at hk hl
    rw [hua ⟨k, hk⟩, hua ⟨l, hl⟩] at hkl
    exact Fin.mk.inj_iff.1 (hai hkl)
  have huΛ : ∀ k < (n + 1) + (n + 1), u k ∈ Λ := by
    intro k hk
    rw [hua ⟨k, hk⟩]
    refine Fin.addCases (motive := fun j ↦ a j ∈ Λ) (fun i ↦ ?_) (fun i ↦ ?_) ⟨k, hk⟩
    · rw [ha, Fin.append_left]
      exact hFΛ (hμF i)
    · rw [ha, Fin.append_right]
      exact hv i
  have hsum : ∑ k ∈ Finset.range ((n + 1) + (n + 1)), p (u k) ≤ P + S := by
    rw [Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range (fun k ↦ p (u k)),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ p (u (n + 1 + k)))]
    simp only [huμ, huv]
    exact add_le_add (sum_comp_le_sum hμi hμF fun z hz ↦ hp0 z (hFΛ hz)) le_rfl
  have hdist : ∀ s < n + 1, ‖u (n + 1 + s) - u s‖ ≤ K * A₁ * Real.exp (B₁ * S) := by
    intro s hs
    rw [huμ ⟨s, hs⟩, huv ⟨s, hs⟩, mul_assoc]
    refine (norm_sub_le_one_add_mul_one_add _ _).trans
      (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact Finset.single_le_sum (f := fun z : ℂ ↦ 1 + ‖z‖) (fun _ _ ↦ by positivity) (hμF _)
    · refine (hg _ (hΛ (hv _))).trans ?_
      gcongr
      exact Finset.single_le_sum (f := fun i ↦ p (v i)) (fun i _ ↦ hp0 _ (hv i))
        (Finset.mem_univ _)
  have htel := norm_divDiff_sub_le hA.le hB.le hp0 h hui huΛ hdist hsum
  simp only [huμ, huv] at htel
  have hW0 : ‖divDiff ω n μ‖ ≤ M :=
    Finset.single_le_sum (f := fun t ↦ ‖divDiff ω n t‖) (fun _ _ ↦ norm_nonneg _)
      (Fintype.mem_piFinset.2 hμF)
  have hbound : ‖divDiff ω n v - divDiff ω n μ‖ ≤ Q * Real.exp ((B + B₁) * S) := by
    refine htel.trans_eq ?_
    rw [hQ, add_mul B B₁, Real.exp_add, mul_add B P S, Real.exp_add]
    ring
  have hexp : 1 ≤ Real.exp ((B + B₁) * S) := Real.one_le_exp (by positivity)
  calc ‖divDiff ω n v‖ = ‖divDiff ω n μ + (divDiff ω n v - divDiff ω n μ)‖ := by
        rw [add_sub_cancel]
    _ ≤ M + Q * Real.exp ((B + B₁) * S) := (norm_add_le _ _).trans (add_le_add hW0 hbound)
    _ ≤ (M + Q + 1) * Real.exp ((B + B₁) * S) := by
      nlinarith [le_mul_of_one_le_right hM0 hexp]

/-- The spaces `X^n_p(Λ)` decrease with `n`. -/
theorem diffSpace_antitone (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω) :
    Antitone (diffSpace divDiff p Λ) :=
  antitone_nat_of_succ_le fun n ↦ remark1_3 hp hΛ n

/-- In a weakly separated sequence, different points satisfy `|z - w| ≥ ε e^{-C p(z)}`. -/
theorem IsWeaklySeparated.exists_le_norm_sub (h : IsWeaklySeparated p Λ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε * Real.exp (-C * p z) ≤ ‖z - w‖ := by
  obtain ⟨ε, C, hε, hC, hd⟩ := h
  refine ⟨ε, C, hε, hC, fun z hz w hw hzw ↦ le_of_not_gt fun hlt ↦ ?_⟩
  have h1 : w ∈ ball z (ε * Real.exp (-C * p z)) := by rwa [mem_ball', dist_eq_norm]
  have h2 : w ∈ ball w (ε * Real.exp (-C * p w)) := mem_ball_self (by positivity)
  exact Set.disjoint_left.1 (hd hz hw hzw) h1 h2

/-- Finitely many weakly separated sequences have common constants. -/
theorem exists_common_le_norm_sub {n : ℕ} {L : Fin n → Set ℂ} (h0 : ∀ i, ∀ z ∈ L i, 0 ≤ p z)
    (hs : ∀ i, IsWeaklySeparated p (L i)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ i, ∀ z ∈ L i, ∀ w ∈ L i, z ≠ w →
      ε * Real.exp (-C * p z) ≤ ‖z - w‖ := by
  induction n with
  | zero => exact ⟨1, 1, one_pos, one_pos, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨ε, C, hε, hC, h⟩ := ih (L := fun i ↦ L i.succ) (fun i ↦ h0 i.succ) fun i ↦ hs i.succ
    obtain ⟨ε', C', hε', -, h'⟩ := (hs 0).exists_le_norm_sub
    refine ⟨min ε ε', max C C', lt_min hε hε', lt_max_of_lt_left hC, fun i z hz w hw hzw ↦ ?_⟩
    have hp : 0 ≤ p z := h0 i z hz
    have key : ∀ e c : ℝ, min ε ε' ≤ e → c ≤ max C C' → 0 ≤ e →
        min ε ε' * Real.exp (-max C C' * p z) ≤ e * Real.exp (-c * p z) := by
      intro e c he hc he0
      gcongr
    induction i using Fin.cases with
    | zero =>
      exact (key ε' C' (min_le_right _ _) (le_max_right _ _) hε'.le).trans (h' z hz w hw hzw)
    | succ i =>
      exact (key ε C (min_le_left _ _) (le_max_left _ _) hε.le).trans (h i z hz w hw hzw)

/-- Conversely, such a lower bound gives the weak separation. -/
theorem isWeaklySeparated_of_le_norm_sub {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (h : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → ε * Real.exp (-C * p z) ≤ ‖z - w‖) :
    IsWeaklySeparated p Λ := by
  refine ⟨ε / 2, C, half_pos hε, hC, fun z hz w hw hzw ↦ Set.disjoint_left.2 fun x hx hx' ↦ ?_⟩
  rw [mem_ball'] at hx
  rw [mem_ball] at hx'
  have h1 := h z hz w hw hzw
  have h2 := h w hw z hz hzw.symm
  rw [← dist_eq_norm] at h1 h2
  rw [dist_comm w z] at h2
  have h3 := dist_triangle z x w
  linarith

/-- **Remark 2.3**: if `Λ` is weakly separated, then `X^n_p(Λ) = X^0_p(Λ)` for all `n`. -/
theorem remark2_3 (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω) (h : IsWeaklySeparated p Λ) (n : ℕ) :
    diffSpace divDiff p Λ n = diffSpace divDiff p Λ 0 := by
  have hp0 : ∀ z ∈ Λ, 0 ≤ p z := fun z hz ↦ hp.nonneg z (hΛ hz)
  obtain ⟨ε, C, hε, hC, hsep⟩ := h.exists_le_norm_sub
  refine (diffSpace_antitone hp hΛ (Nat.zero_le n)).antisymm ?_
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    intro ω hω
    obtain ⟨A, B, hA, hB, hb⟩ := ih hω
    refine ⟨2 * A / ε, B + C, by positivity, by positivity, fun v hvi hv ↦ ?_⟩
    set S := ∑ i, p (v i)
    have hsub : ∀ g : Fin (n + 1) → Fin (n + 2), Function.Injective g →
        ‖divDiff ω n (v ∘ g)‖ ≤ A * Real.exp (B * S) := by
      intro g hg
      refine (hb _ (hvi.comp hg) fun i ↦ hv _).trans ?_
      gcongr
      exact sum_comp_le_sum (f := fun i ↦ p (v i)) hg (fun _ ↦ Finset.mem_univ _)
        fun i _ ↦ hp0 _ (hv i)
    have hden : ε * Real.exp (-C * p (v 0)) ≤ ‖v (Fin.last (n + 1)) - v 0‖ := by
      rw [norm_sub_rev]
      exact hsep _ (hv _) _ (hv _) (hvi.ne Fin.last_pos.ne)
    have hv0 : p (v 0) ≤ S :=
      Finset.single_le_sum (f := fun i ↦ p (v i)) (fun i _ ↦ hp0 _ (hv i)) (Finset.mem_univ _)
    have hnum : ‖divDiff ω n (fun i ↦ v i.succ) - divDiff ω n (fun i ↦ v i.castSucc)‖ ≤
        2 * A * Real.exp (B * S) := by
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul, add_mul]
      exact add_le_add (hsub _ (Fin.succ_injective _)) (hsub _ (Fin.castSucc_injective _))
    rw [divDiff, norm_div]
    calc _ ≤ 2 * A * Real.exp (B * S) / (ε * Real.exp (-C * p (v 0))) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * A / ε * Real.exp (B * S + C * p (v 0)) := by
          rw [neg_mul, Real.exp_neg, Real.exp_add]
          field_simp
      _ ≤ 2 * A / ε * Real.exp ((B + C) * S) := by
          rw [add_mul]
          gcongr

end HormanderTraces

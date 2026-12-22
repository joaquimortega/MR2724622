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
  ext ω
  constructor
  · rintro ⟨A, B, hA, hB, h⟩
    refine ⟨A, B, hA, hB, fun z hz ↦ ?_⟩
    simpa [divDiff] using h (fun _ ↦ z) (fun i j _ ↦ Fin.ext (by omega)) fun _ ↦ hz
  · rintro ⟨A, B, hA, hB, h⟩
    refine ⟨A, B, hA, hB, fun v _ hv ↦ ?_⟩
    simpa [divDiff] using h _ (hv 0)

/-- **Remark 1.3**: `X^{n+1}_p(Λ) ⊆ X^n_p(Λ)`. -/
theorem remark1_3 (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω) (n : ℕ) :
    diffSpace divDiff p Λ (n + 1) ⊆ diffSpace divDiff p Λ n := by
  rintro ω ⟨A, B, hA, hB, h⟩
  have hp0 : ∀ z ∈ Λ, 0 ≤ p z := fun z hz ↦ hp.nonneg z (hΛ hz)
  rcases Λ.finite_or_infinite with hfin | hinf
  · -- there may be too few points: finitely many tuples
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
  · obtain ⟨A₁, B₁, hA₁, hB₁, hg⟩ := hp.exists_one_add_norm_le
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
    -- `n + 1` points of `F` which are not nodes
    have hcard : n + 1 ≤ (F \ Finset.univ.image v).card := by
      have h1 := Finset.le_card_sdiff (Finset.univ.image v) F
      have h2 : (Finset.univ.image v).card ≤ n + 1 :=
        Finset.card_image_le.trans_eq (Finset.card_fin _)
      omega
    obtain ⟨G, hG, hGc⟩ := Finset.exists_subset_card_eq hcard
    set μ : Fin (n + 1) → ℂ := fun i ↦ (G.equivFinOfCardEq hGc).symm i
    have hμi : Function.Injective μ :=
      Subtype.val_injective.comp (G.equivFinOfCardEq hGc).symm.injective
    have hμG : ∀ i, μ i ∈ F ∧ μ i ∉ Finset.univ.image v := fun i ↦
      Finset.mem_sdiff.1 (hG ((G.equivFinOfCardEq hGc).symm i).property)
    set a : Fin ((n + 1) + (n + 1)) → ℂ := Fin.append μ v with ha
    have hai : Function.Injective a := Fin.append_injective_iff.2
      ⟨hμi, hvi, fun i j hij ↦ (hμG i).2 (by simp [hij])⟩
    have haΛ : ∀ k, a k ∈ Λ := by
      intro k
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
      · simpa [ha] using hFΛ (hμG i).1
      · rw [ha, Fin.append_right]
        exact hv i
    set u : ℕ → ℂ := fun k ↦ if hk : k < (n + 1) + (n + 1) then a ⟨k, hk⟩ else 0
    have hua : ∀ (k : ℕ) (hk : k < (n + 1) + (n + 1)), u k = a ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
    have huμ : ∀ i : Fin (n + 1), u i = μ i := by
      intro i
      rw [hua i (by omega),
        show (⟨i, _⟩ : Fin ((n + 1) + (n + 1))) = Fin.castAdd (n + 1) i from rfl, ha,
        Fin.append_left]
    have huv : ∀ i : Fin (n + 1), u (n + 1 + i) = v i := by
      intro i
      rw [hua (n + 1 + i) (by omega),
        show (⟨n + 1 + i, _⟩ : Fin ((n + 1) + (n + 1))) = Fin.natAdd (n + 1) i from rfl,
        ha, Fin.append_right]
    have huinj : ∀ k l, k < (n + 1) + (n + 1) → l < (n + 1) + (n + 1) → u k = u l → k = l := by
      intro k l hk hl hkl
      rw [hua k hk, hua l hl] at hkl
      exact Fin.mk.inj_iff.1 (hai hkl)
    have hsum : ∑ k ∈ Finset.range ((n + 1) + (n + 1)), p (u k) ≤ P + S := by
      rw [← Fin.sum_univ_eq_sum_range fun k ↦ p (u k)]
      simp only [hua _ (Fin.is_lt _), Fin.eta]
      rw [Fin.sum_univ_add]
      simp only [ha, Fin.append_left, Fin.append_right]
      refine add_le_add ?_ le_rfl
      rw [← Finset.sum_image (f := p) hμi.injOn]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z hz _ ↦ hp0 z (hFΛ hz)
      exact Finset.image_subset_iff.2 fun i _ ↦ (hμG i).1
    set W : ℕ → ℂ := fun s ↦ divDiff ω n fun i ↦ u (s + i) with hW
    have hstep : ∀ s ∈ Finset.range (n + 1),
        ‖W (s + 1) - W s‖ ≤ A * Real.exp (B * P) * (K * A₁) * Real.exp ((B + B₁) * S) := by
      intro s hs
      rw [Finset.mem_range] at hs
      set T : Fin (n + 2) → ℂ := fun i ↦ u (s + i) with hT
      have hTi : Function.Injective T := fun i j hij ↦ by
        have := huinj _ _ (by omega) (by omega) hij
        exact Fin.ext (by omega)
      have hTΛ : ∀ i, T i ∈ Λ := fun i ↦ by
        simp only [hT]
        rw [hua _ (by omega)]
        exact haΛ _
      have hne : u (s + (n + 1)) - u s ≠ 0 := sub_ne_zero.2 fun he ↦ by
        have := huinj _ _ (by omega) (by omega) he
        omega
      have hrec : W (s + 1) - W s = divDiff ω (n + 1) T * (u (s + (n + 1)) - u s) := by
        have h1 : (fun i : Fin (n + 1) ↦ T i.succ) =
            fun i : Fin (n + 1) ↦ u (s + 1 + (i : ℕ)) := by
          funext i
          simp only [hT, Fin.val_succ]
          congr 1
          omega
        have h2 : (fun i : Fin (n + 1) ↦ T i.castSucc) =
            fun i : Fin (n + 1) ↦ u (s + (i : ℕ)) := rfl
        have h3 : T (Fin.last (n + 1)) = u (s + (n + 1)) := rfl
        have h4 : T 0 = u s := rfl
        rw [divDiff, h1, h2, h3, h4, div_mul_cancel₀ _ hne]
      have hTsum : ∑ i, p (T i) ≤ P + S := by
        refine le_trans ?_ hsum
        have hinj : Set.InjOn (fun i : Fin (n + 2) ↦ s + (i : ℕ))
            (Finset.univ : Finset (Fin (n + 2))) := fun i _ j _ hij ↦
          Fin.ext (Nat.add_left_cancel hij)
        simp only [hT]
        rw [← Finset.sum_image (f := fun k ↦ p (u k)) hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k hk _ ↦ ?_
        · refine Finset.image_subset_iff.2 fun i _ ↦ Finset.mem_range.2 ?_
          omega
        · rw [Finset.mem_range] at hk
          rw [hua k hk]
          exact hp0 _ (haΛ _)
      have hs' : u s = μ ⟨s, hs⟩ := huμ ⟨s, hs⟩
      have hs'' : u (s + (n + 1)) = v ⟨s, hs⟩ := by
        rw [Nat.add_comm]
        exact huv ⟨s, hs⟩
      have hdist : ‖u (s + (n + 1)) - u s‖ ≤ K * A₁ * Real.exp (B₁ * S) := by
        rw [hs', hs'']
        have h1 : 1 + ‖μ ⟨s, hs⟩‖ ≤ K :=
          Finset.single_le_sum (f := fun z : ℂ ↦ 1 + ‖z‖) (fun _ _ ↦ by positivity) (hμG _).1
        have h2 : 1 + ‖v ⟨s, hs⟩‖ ≤ A₁ * Real.exp (B₁ * S) := by
          refine (hg _ (hΛ (hv _))).trans ?_
          gcongr
          exact Finset.single_le_sum (f := fun i ↦ p (v i)) (fun i _ ↦ hp0 _ (hv i))
            (Finset.mem_univ _)
        calc ‖v ⟨s, hs⟩ - μ ⟨s, hs⟩‖ ≤ ‖v ⟨s, hs⟩‖ + ‖μ ⟨s, hs⟩‖ := norm_sub_le _ _
          _ ≤ (1 + ‖μ ⟨s, hs⟩‖) * (1 + ‖v ⟨s, hs⟩‖) := by
            nlinarith [norm_nonneg (v ⟨s, hs⟩), norm_nonneg (μ ⟨s, hs⟩)]
          _ ≤ K * (A₁ * Real.exp (B₁ * S)) := by gcongr
          _ = K * A₁ * Real.exp (B₁ * S) := (mul_assoc _ _ _).symm
      rw [hrec, norm_mul]
      calc ‖divDiff ω (n + 1) T‖ * ‖u (s + (n + 1)) - u s‖
          ≤ (A * Real.exp (B * (P + S))) * (K * A₁ * Real.exp (B₁ * S)) := by
            gcongr
            exact (h T hTi hTΛ).trans (by gcongr)
        _ = A * Real.exp (B * P) * (K * A₁) * Real.exp ((B + B₁) * S) := by
            rw [mul_add, add_mul, Real.exp_add, Real.exp_add]
            ring
    have hW0 : ‖W 0‖ ≤ M := by
      have : (fun i : Fin (n + 1) ↦ u (0 + i)) = μ := by
        funext i
        rw [Nat.zero_add, huμ]
      simp only [hW, this]
      exact Finset.single_le_sum (f := fun t ↦ ‖divDiff ω n t‖) (fun _ _ ↦ norm_nonneg _)
        (Fintype.mem_piFinset.2 fun i ↦ (hμG i).1)
    have hWn : W (n + 1) = divDiff ω n v := by
      simp only [hW, huv]
    have htel : ‖W (n + 1) - W 0‖ ≤ Q * Real.exp ((B + B₁) * S) := by
      rw [← Finset.sum_range_sub]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hstep).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hQ]
      push_cast
      ring
    have hexp : 1 ≤ Real.exp ((B + B₁) * S) := Real.one_le_exp (by positivity)
    calc ‖divDiff ω n v‖ = ‖W 0 + (W (n + 1) - W 0)‖ := by rw [add_sub_cancel, hWn]
      _ ≤ M + Q * Real.exp ((B + B₁) * S) := (norm_add_le _ _).trans (add_le_add hW0 htel)
      _ ≤ (M + Q + 1) * Real.exp ((B + B₁) * S) := by
        nlinarith [le_mul_of_one_le_right hM0 hexp]

/-- The spaces `X^n_p(Λ)` decrease with `n`. -/
theorem diffSpace_antitone (hp : IsHormanderWeight Ω p) (hΛ : Λ ⊆ Ω) :
    Antitone (diffSpace divDiff p Λ) := by
  exact antitone_nat_of_succ_le fun n ↦ remark1_3 hp hΛ n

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
      simp only [Function.comp_apply]
      rw [← Finset.sum_image (f := fun i ↦ p (v i)) hg.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hp0 _ (hv i)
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

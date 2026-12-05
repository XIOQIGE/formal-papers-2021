module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.GameCore

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Nesting, Iterated Amplification, Winning Attention, and Dynamic-to-Catching Reduction

Formalizes the four generic game-theoretic reductions shared across the single-sided, kastergale,
and general approximation-class arguments:

1. **Nesting (`classCatchWins_nest`)**: composes winning strategies for `(c₀, 1, n₀, ε₀)` and
   `(c₁, 1, n₁, ε₁)` catching games (`0 < c₁ ≤ 1`) into a winning strategy for
   `(c₀ * c₁, 1, n₀ + n₁, ε₀ * ε₁)` by scaling and prefix-shifted subgame forcing.
2. **Iterated amplification (`classCatchWins_of_iterated_step`)**: amplifies small-parameter
   `(1 - δ, 1, n, 1 - a * δ)` catching wins into arbitrary `(c, 1, n, ε)` wins for all `c < 1`
   and `ε > 0`.
3. **Winning attention (`condWordMeasure`, `ReceivesAttention`,
   `canWinFrom_of_receivesAttention`)**: defines conditional measure `μ(A | ρ)` on fixed-length
   enumerations, the winning-attention predicate at a prefix `ρ`, and proves that once any prefix
   receives winning attention, Alice wins the strict dynamic game by enumerating `2^n \ [ρ]`.
4. **Dynamic-to-catching reduction (`classCatchWins_of_classDynamicWins`)**: converts a
   closed-cost dynamic `(a, nHat, 1 - ε)` winning strategy into `(1 - 2 * δ, 1, n, 1 - a * δ)`
   catching wins for all `0 < δ ≤ ε / (2 * a)`.

## Main declarations

- `Papers.arxiv_2112_14416.classCatchWins_nest`
- `Papers.arxiv_2112_14416.classCatchWins_of_iterated_step`
- `Papers.arxiv_2112_14416.condWordMeasure`
- `Papers.arxiv_2112_14416.ReceivesAttention`
- `Papers.arxiv_2112_14416.canWinFrom_of_receivesAttention_general`
- `Papers.arxiv_2112_14416.canWinFrom_of_receivesAttention`
- `Papers.arxiv_2112_14416.canWinFrom_of_receivesAttention_restricted`
- `Papers.arxiv_2112_14416.classCatchWins_of_classDynamicWins`

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `singlesidedcombine.tex`: Claim `\label{singclaim0}` (`classCatchWins_nest`), Claim
  `\label{singclaim1}` (`classCatchWins_of_iterated_step`), Claim `\label{singclaim2}`
  (`classCatchWins_of_classDynamicWins`), Definition `\label{singeq11}` (`ReceivesAttention`),
  and Fact `\label{singfactwinatt}` (`canWinFrom_of_receivesAttention`).
- `partialsided5.tex`: Claims `\label{singclaim960}`, and
  `\label{singclaim962}`.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability InformationTheory

/-! ### 0. Shared Subgame, Measure, and Prefix-Free Cut Helpers -/

private lemma two_pow_mul_inv (n : ℕ) : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

private lemma two_inv_pow_mul (n : ℕ) : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]

private lemma prefix_split_of_prefix_append {α : Type*} {ρ u τ : List α}
    (hpref : τ <+: ρ ++ u) : τ <+: ρ ∨ ∃ v, v <+: u ∧ τ = ρ ++ v := by
  by_cases hlen : τ.length ≤ ρ.length
  · left; rw [List.prefix_iff_eq_take] at hpref
    rw [hpref, List.take_append_of_le_length hlen]; exact List.take_prefix _ _
  · right; have hge : ρ.length ≤ τ.length := Nat.le_of_not_ge hlen
    have hρτ : ρ <+: τ := by
      rw [List.prefix_iff_eq_take] at hpref ⊢
      have ht := congr_arg (List.take ρ.length) hpref
      rw [List.take_take, Nat.min_eq_left hge, List.take_append_of_le_length le_rfl,
        List.take_length] at ht
      exact ht.symm
    obtain ⟨v, hv⟩ := hρτ; obtain ⟨w, hw⟩ := hpref
    rw [← hv, List.append_assoc] at hw
    exact ⟨v, ⟨w, List.append_cancel_left hw⟩, hv.symm⟩

private lemma vecL1Norm_le_of_le {k : ℕ} {u v : Fin k → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hle : ∀ j, u j ≤ v j) : vecL1Norm u ≤ vecL1Norm v := by
  rw [vecL1Norm_eq_sum_of_nonneg hu, vecL1Norm_eq_sum_of_nonneg fun j ↦ (hu j).trans (hle j)]
  exact Finset.sum_le_sum fun j _ ↦ hle j

private lemma histCoord_le_last {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j)) {h : GameHistory k} {M : Fin k → List Bool → ℝ}
    (h𝓜 : ∀ j, histCoord h M j ∈ 𝓜 j) (hne : h ≠ []) (j : Fin k) (τ : List Bool) :
    (h.getLast hne).2 j τ ≤ M j τ := by
  have hnd_L := (hnd j).isNondecreasingList (h𝓜 j)
  have hpos : 0 < h.length := List.length_pos_of_ne_nil hne
  have hidx : h.length - 1 < (histCoord h M j).length := by rw [histCoord_length]; omega
  have hle := hnd_L.le_getLast (histCoord_ne_nil h M j) hidx τ
  have hL : (histCoord h M j)[h.length - 1] = (h.getLast hne).2 j := by
    simp only [histCoord_def]
    rw [List.getElem_append_left (by rw [List.length_map]; omega),
      List.getElem_map, List.getLast_eq_getElem]
  have hR : (histCoord h M j).getLast (histCoord_ne_nil h M j) = M j := by simp [histCoord_def]
  rwa [hL, hR] at hle

private lemma append_le_last {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j)) {h₁ h₂ : GameHistory k}
    (hmem : ∀ j, (h₁ ++ h₂).map (fun p ↦ p.2 j) ∈ 𝓜 j)
    (hne₁ : h₁ ≠ []) (hne₁₂ : h₁ ++ h₂ ≠ []) (j : Fin k) (τ : List Bool) :
    (h₁.getLast hne₁).2 j τ ≤ ((h₁ ++ h₂).getLast hne₁₂).2 j τ := by
  have hnd_L := (hnd j).isNondecreasingList (hmem j)
  have hpos : 0 < h₁.length := List.length_pos_of_ne_nil hne₁
  have hidx : h₁.length - 1 < ((h₁ ++ h₂).map fun p ↦ p.2 j).length := by
    rw [List.length_map, List.length_append]; omega
  have hmap_ne : (h₁ ++ h₂).map (fun p ↦ p.2 j) ≠ [] := mt List.map_eq_nil_iff.mp hne₁₂
  have hle := hnd_L.le_getLast hmap_ne hidx τ
  have hL : ((h₁ ++ h₂).map fun p ↦ p.2 j)[h₁.length - 1] = (h₁.getLast hne₁).2 j := by
    rw [List.getElem_map, List.getElem_append_left (by omega), List.getLast_eq_getElem]
  have hR : ((h₁ ++ h₂).map fun p ↦ p.2 j).getLast hmap_ne = ((h₁ ++ h₂).getLast hne₁₂).2 j := by
    rw [List.getLast_map]
  rwa [hL, hR] at hle

private lemma append_vecL1Norm_le_last {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    {h₁ h₂ : GameHistory k} (hmem₁ : ∀ j, h₁.map (fun p ↦ p.2 j) ∈ 𝓜 j)
    (hmem₁₂ : ∀ j, (h₁ ++ h₂).map (fun p ↦ p.2 j) ∈ 𝓜 j)
    (hne₁ : h₁ ≠ []) (hne₁₂ : h₁ ++ h₂ ≠ []) (τ : List Bool) :
    vecL1Norm (fun j ↦ (h₁.getLast hne₁).2 j τ) ≤
      vecL1Norm (fun j ↦ ((h₁ ++ h₂).getLast hne₁₂).2 j τ) :=
  vecL1Norm_le_of_le
    (fun j ↦ ((hsm j).isSupermartingale (hmem₁ j)
      (List.mem_map.mpr ⟨h₁.getLast hne₁, List.getLast_mem hne₁, rfl⟩)).nonneg τ)
    (fun j ↦ append_le_last hnd hmem₁₂ hne₁ hne₁₂ j τ)

private lemma canWinFrom_subgame_force_ne {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j)) (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {n₀ n₁ : ℕ} {ρ : List Bool} (hρ : ρ.length = n₀) {d ε₁ : ℝ}
    {WinCond_in : GameHistory k → Prop} (hWin_ne : ∀ h, WinCond_in h → h ≠ [])
    {CostOK_out : List (List Bool) → Prop}
    (h₀ : GameHistory k) (hDisj : ∀ τ ∈ playedStrings h₀, ¬ ρ <+: τ)
    (hCost_bound : ∀ A : List (List Bool),
      wordListMeasure (n₀ + n₁) A ≤
        wordListMeasure (n₀ + n₁) (playedStrings h₀) + (2 : ℝ)⁻¹ ^ n₀ * ε₁ →
      CostOK_out A)
    (hwin : CanWinFrom (fun A σ ↦ σ.length = n₁ ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
      WinCond_in (fun A ↦ wordListMeasure n₁ A ≤ ε₁) []) :
    CanWinFrom (fun A σ ↦ σ.length = n₀ + n₁ ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
      (fun h' ↦ ∃ h_sub : GameHistory k, h' = h₀ ++ h_sub ∧ h_sub ≠ [] ∧
        (∀ p ∈ h_sub, ρ <+: p.1) ∧
        wordListMeasure (n₀ + n₁) (playedStrings h_sub) ≤ (2 : ℝ)⁻¹ ^ n₀ * ε₁ ∧
        ((∃ hne : h' ≠ [], ∃ ρ', ρ' <+: ρ ∧
            d ≤ vecL1Norm (fun j ↦ (h'.getLast hne).2 j ρ')) ∨
          (WinCond_in (shiftHistory ρ h_sub) ∧
            wordListMeasure n₁ (playedStrings (shiftHistory ρ h_sub)) ≤ ε₁)))
      CostOK_out h₀ := by
  classical
  have hε₁ : 0 ≤ ε₁ := by
    cases hwin with
    | win _ hc => exact (wordListMeasure_nonneg n₁ _).trans hc
    | step _ _ hc _ => exact (wordListMeasure_nonneg n₁ _).trans hc
  let Esc : GameHistory k → Prop := fun h' ↦ h₀.length < h'.length ∧
    ∃ hne : h' ≠ [], ∃ ρ', ρ' <+: ρ ∧ d ≤ vecL1Norm (fun j ↦ (h'.getLast hne).2 j ρ')
  let CostOK' : List (List Bool) → Prop := fun A ↦
    wordListMeasure (n₀ + n₁) A ≤
      wordListMeasure (n₀ + n₁) (playedStrings h₀) + (2 : ℝ)⁻¹ ^ n₀ * ε₁
  have hshift := canWinFrom_shift (k := k) ρ
    (Allowed_in := fun A σ ↦ σ.length = n₁ ∧ σ ∉ A)
    (Allowed_out := fun A σ ↦ σ.length = n₀ + n₁ ∧ σ ∉ A)
    (ValidMove_in := fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
    (ValidMove_out := fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
    (WinCond_in := WinCond_in) (CostOK_in := fun A ↦ wordListMeasure n₁ A ≤ ε₁)
    (CostOK_out := CostOK') Esc h₀ (le_add_of_nonneg_right (mul_nonneg (by positivity) hε₁))
    (fun A σ hc ↦ by simpa only [wordListMeasure_append_singleton] using hc)
    (fun A σ hc ↦ by simpa only [CostOK', wordListMeasure_append_singleton] using hc)
    (fun h_sub σ hpref _ ⟨hlen, hnot⟩ ↦ by
      refine ⟨by rw [List.length_append, hρ, hlen], fun hmem ↦ ?_⟩
      rw [playedStrings_append, List.mem_append] at hmem
      rcases hmem with h0 | hsub
      · exact hDisj (ρ ++ σ) h0 (List.prefix_append _ _)
      · rw [← playedStrings_shiftHistory_map ρ hpref, List.mem_map] at hsub
        rcases hsub with ⟨τ, hτ, hEq⟩; exact hnot ((List.append_cancel_left hEq) ▸ hτ))
    (fun h_sub σ hpref _ _ hc_in ↦ by
      have hdisj_sub : List.Disjoint (playedStrings h₀) ((ρ ++ σ) :: playedStrings h_sub) := by
        intro x hx0 hxsub; refine hDisj x hx0 ?_
        rcases List.mem_cons.mp hxsub with rfl | hxsub
        · exact List.prefix_append _ _
        · rw [mem_playedStrings] at hxsub; rcases hxsub with ⟨M', hM'⟩; exact hpref (x, M') hM'
      have hperm : List.Perm ((ρ ++ σ) :: playedStrings (h₀ ++ h_sub))
          (playedStrings h₀ ++ (ρ ++ σ) :: playedStrings h_sub) := by
        rw [playedStrings_append]; exact List.perm_middle.symm
      have hmap : (ρ ++ σ) :: playedStrings h_sub =
          (σ :: playedStrings (shiftHistory ρ h_sub)).map (ρ ++ ·) := by
        rw [List.map_cons, playedStrings_shiftHistory_map ρ hpref]
      dsimp only [CostOK']
      rw [wordListMeasure_perm _ hperm, wordListMeasure_append_disjoint hdisj_sub,
        hmap, ← hρ, wordListMeasure_map_append, hρ]
      linarith [mul_le_mul_of_nonneg_left hc_in (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n₀)])
    (fun h_sub σ M hpref _ _ ⟨h𝓜, hcatch⟩ ↦ by
      by_cases hEsc : ∃ ρ', ρ' <+: ρ ∧ d ≤ vecL1Norm (fun j ↦ M j ρ')
      · refine Or.inl ⟨by simp,
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
        simpa [List.getLast_append_singleton] using hEsc
      · refine Or.inr ⟨fun j ↦ ?_, fun τ' hτ' ↦ ?_⟩
        · rw [histCoord_shiftHistory]
          exact (hHom j).shift ((hSub j).mem_of_sublist (histCoord_ne_nil h_sub M j)
            (histCoord_suffix_append h₀ h_sub M j) (h𝓜 j)) ρ
        · have hmem_out : ρ ++ τ' ∈ (ρ ++ σ) :: playedStrings (h₀ ++ h_sub) := by
            rcases List.mem_cons.mp hτ' with rfl | hτ'
            · exact List.mem_cons_self
            · refine List.mem_cons_of_mem _ ?_
              rw [playedStrings_append, List.mem_append, ← playedStrings_shiftHistory_map ρ hpref]
              exact Or.inr (List.mem_map.mpr ⟨τ', hτ', rfl⟩)
          obtain ⟨τ₀, hτ₀_pref, hτ₀_norm⟩ := hcatch (ρ ++ τ') hmem_out
          rcases prefix_split_of_prefix_append hτ₀_pref with hρ' | ⟨u, hu_pref, hu_eq⟩
          · exact False.elim (hEsc ⟨τ₀, hρ', hτ₀_norm⟩)
          · exact ⟨u, hu_pref, by dsimp only; rwa [← hu_eq]⟩)
    hwin
  refine canWinFrom_mono (fun _ _ h ↦ h) (fun _ _ _ h ↦ h) (fun h' hw' ↦ ?_) hCost_bound hshift
  rcases hw' with ⟨h_sub, rfl, hpref, hres, hc_in⟩
  have hsub_ne : h_sub ≠ [] := by
    rcases hres with ⟨hlt, _⟩ | hw
    · intro h0; simp [h0] at hlt
    · intro h0; exact hWin_ne _ hw (by simp [h0])
  have hsub_meas : wordListMeasure (n₀ + n₁) (playedStrings h_sub) ≤ (2 : ℝ)⁻¹ ^ n₀ * ε₁ := by
    rw [← playedStrings_shiftHistory_map ρ hpref, ← hρ, wordListMeasure_map_append, hρ]
    exact mul_le_mul_of_nonneg_left hc_in (by positivity)
  exact ⟨h_sub, rfl, hsub_ne, hpref, hsub_meas, hres.imp (fun h ↦ h.2) (fun h ↦ ⟨h, hc_in⟩)⟩

/-- Supermartingale prefix-free cut inequality: if every `τ ∈ 2^m \ T` has a prefix `τ' <+: τ`
with `1 ≤ ‖M(τ')‖₁`, then `1 - ‖M([])‖₁ ≤ ∑ τ ∈ T, 2⁻¹ ^ m * max 0 (1 - ‖M(τ)‖₁)`. -/
private lemma one_sub_vecL1Norm_nil_le_sum_of_catch {k : ℕ}
    {M : Fin k → List Bool → ℝ} (hsm : ∀ j, IsSupermartingale (M j))
    {m : ℕ} {T : Finset (List Bool)} (hT : T ⊆ stringsOfLength m)
    (hcatch : ∀ τ ∈ stringsOfLength m, τ ∉ T →
      ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ')) :
    1 - vecL1Norm (fun j ↦ M j []) ≤
      ∑ τ ∈ T, (2 : ℝ)⁻¹ ^ m * max 0 (1 - vecL1Norm (fun j ↦ M j τ)) := by
  classical
  let S : Finset (List Bool) :=
    ((Finset.range (m + 1)).biUnion stringsOfLength).filter
      (fun u ↦ 1 ≤ vecL1Norm (fun j ↦ M j u) ∨ u ∈ T)
  let F : Finset (List Bool) := S.filter (fun u ↦ ∀ v ∈ S, v <+: u → v = u)
  have hF_sub : F ⊆ S := Finset.filter_subset _ _
  have hF_pf : IsPrefixFree (F : Set (List Bool)) := fun u hu v hv huv ↦
    (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2 u (hF_sub (Finset.mem_coe.mp hu)) huv
  have hF_cov : (⋃ u ∈ (F : Set (List Bool)), PiNat.wordCylinder u) = Set.univ := by
    ext X
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion, exists_prop, Finset.mem_coe]
    let τ := prefixWord X m
    have hτ_mem : τ ∈ stringsOfLength m := mem_stringsOfLength.mpr (length_prefixWord X m)
    have hexS : ∃ u ∈ S, u <+: τ := by
      by_cases hτT : τ ∈ T
      · exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hτ_mem⟩, Or.inr hτT⟩, List.prefix_refl τ⟩
      · obtain ⟨u, hu_pref, hu_norm⟩ := hcatch τ hτ_mem hτT
        have hu_len : u.length ≤ m := by simpa [τ, length_prefixWord] using hu_pref.length_le
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
          ⟨u.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hu_len),
            mem_stringsOfLength.mpr rfl⟩, Or.inl hu_norm⟩, hu_pref⟩
    let P := S.filter (fun v ↦ v <+: τ)
    obtain ⟨u₀, hu₀S, hu₀_pref⟩ := hexS
    obtain ⟨v, hvP, hv_min⟩ := P.exists_min_image List.length
      ⟨u₀, Finset.mem_filter.mpr ⟨hu₀S, hu₀_pref⟩⟩
    obtain ⟨hvS, hvτ⟩ := Finset.mem_filter.mp hvP
    have hvF : v ∈ F := Finset.mem_filter.mpr ⟨hvS, fun w hwS hwv ↦
      hwv.eq_of_length (le_antisymm hwv.length_le
        (hv_min w (Finset.mem_filter.mpr ⟨hwS, hwv.trans hvτ⟩)))⟩
    have hv_len : v.length ≤ m := by simpa [τ, length_prefixWord] using hvτ.length_le
    exact ⟨v, hvF, (mem_wordCylinder_iff_isPrefix hv_len).mpr hvτ⟩
  have hsum1 : ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length = 1 := by
    rw [← strSetMeasure_finset_eq_sum hF_pf, strSetMeasure_of_biUnion_eq_univ hF_cov]
  have hsum_sm : ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length * vecL1Norm (fun j ↦ M j u) ≤
      vecL1Norm (fun j ↦ M j []) := by
    rw [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm j).nonneg []]
    calc ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length * vecL1Norm (fun j ↦ M j u)
        = ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length * ∑ j : Fin k, M j u :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm j).nonneg u]
      _ = ∑ j : Fin k, ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length * M j u := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ j : Fin k, M j [] :=
          Finset.sum_le_sum fun j _ ↦ (hsm j).sum_two_inv_pow_mul_le hF_pf
  have hpart := (Finset.sum_filter_add_sum_filter_not F (fun u ↦ u ∈ T)
    (fun u ↦ (2 : ℝ)⁻¹ ^ u.length * (1 - vecL1Norm (fun j ↦ M j u)))).symm
  have hFC_le : ∑ u ∈ F.filter (fun u ↦ u ∉ T),
      (2 : ℝ)⁻¹ ^ u.length * (1 - vecL1Norm (fun j ↦ M j u)) ≤ 0 := by
    refine Finset.sum_nonpos fun u hu ↦ ?_
    obtain ⟨huF, huNot⟩ := Finset.mem_filter.mp hu
    have hge : 1 ≤ vecL1Norm (fun j ↦ M j u) :=
      (Finset.mem_filter.mp (hF_sub huF)).2.resolve_right huNot
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hFT_le : ∑ u ∈ F.filter (fun u ↦ u ∈ T),
      (2 : ℝ)⁻¹ ^ u.length * (1 - vecL1Norm (fun j ↦ M j u)) ≤
      ∑ τ ∈ T, (2 : ℝ)⁻¹ ^ m * max 0 (1 - vecL1Norm (fun j ↦ M j τ)) := by
    have hsubT : F.filter (fun u ↦ u ∈ T) ⊆ T := fun u hu ↦ (Finset.mem_filter.mp hu).2
    calc ∑ u ∈ F.filter (fun u ↦ u ∈ T), (2 : ℝ)⁻¹ ^ u.length * (1 - vecL1Norm (fun j ↦ M j u))
        ≤ ∑ u ∈ F.filter (fun u ↦ u ∈ T),
            (2 : ℝ)⁻¹ ^ m * max 0 (1 - vecL1Norm (fun j ↦ M j u)) :=
          Finset.sum_le_sum fun u hu ↦ by
            rw [mem_stringsOfLength.mp (hT (hsubT hu))]
            exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ ≤ ∑ τ ∈ T, (2 : ℝ)⁻¹ ^ m * max 0 (1 - vecL1Norm (fun j ↦ M j τ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubT fun τ _ _ ↦
            mul_nonneg (by positivity) (le_max_left _ _)
  have hdiff : 1 - vecL1Norm (fun j ↦ M j []) ≤
      ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length * (1 - vecL1Norm (fun j ↦ M j u)) := by
    have heq : ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length * (1 - vecL1Norm (fun j ↦ M j u)) =
        (∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length) -
          ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length * vecL1Norm (fun j ↦ M j u) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [heq, hsum1]; linarith
  linarith

private lemma supermartingale_catch_lift_one {k m : ℕ} {M : Fin k → List Bool → ℝ}
    (hsm : ∀ j, IsSupermartingale (M j)) {σ : List Bool}
    (hcatch : ∀ r : List Bool, r.length = m →
      ∃ τ', τ' <+: σ ++ r ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ')) :
    ∃ σ', σ' <+: σ ∧ 1 ≤ vecL1Norm (fun j ↦ M j σ') := by
  by_cases hpre : ∃ σ', σ' <+: σ ∧ 1 ≤ vecL1Norm (fun j ↦ M j σ')
  · exact hpre
  · refine ⟨σ, List.prefix_refl σ, ?_⟩
    have hcut := one_sub_vecL1Norm_nil_le_sum_of_catch
      (fun j ↦ isSupermartingale_shift (hsm j) σ) (m := m) (T := ∅)
      (Finset.empty_subset _) fun r hr _ ↦ by
        obtain ⟨τ', hτ'_pref, hτ'_norm⟩ := hcatch r (mem_stringsOfLength.mp hr)
        rcases prefix_split_of_prefix_append hτ'_pref with hσ' | ⟨v, hv_pref, hv_eq⟩
        · exact False.elim (hpre ⟨τ', hσ', hτ'_norm⟩)
        · exact ⟨v, hv_pref, by rwa [← hv_eq]⟩
    simp only [List.append_nil, Finset.sum_empty] at hcut
    linarith

/-! ### 1. Nesting (`classCatchWins_nest`) -/

private lemma classCatchWins_eps_nonneg {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    {c d : ℝ} {n : ℕ} {ε : ℝ} (h : ClassCatchWins 𝓜 c d n ε) : 0 ≤ ε := by
  rw [classCatchWins_iff] at h
  cases h with
  | win _ hc => exact (wordListMeasure_nonneg n _).trans hc
  | step _ _ hc _ => exact (wordListMeasure_nonneg n _).trans hc

/-- **Nesting (Claims 2.3 / 3.3, `singclaim0` / `singclaim960`)**: nesting a `(c₁, 1, n₁, ε₁)`
winning strategy (`0 < c₁ ≤ 1`) inside a `c₁`-scaled `(c₀, 1, n₀, ε₀)` strategy yields a
`(c₀ * c₁, 1, n₀ + n₁, ε₀ * ε₁)` catching strategy. -/
theorem classCatchWins_nest {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j))
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j))
    (hScale : ∀ j, IsScaleClosedClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {c₀ c₁ ε₀ ε₁ : ℝ} (hc₁ : 0 < c₁) (hc₁_le : c₁ ≤ 1) {n₀ n₁ : ℕ}
    (h₀ : ClassCatchWins 𝓜 c₀ 1 n₀ ε₀) (h₁ : ClassCatchWins 𝓜 c₁ 1 n₁ ε₁) :
    ClassCatchWins 𝓜 (c₀ * c₁) 1 (n₀ + n₁) (ε₀ * ε₁) := by
  have hε₁ : 0 ≤ ε₁ := classCatchWins_eps_nonneg h₁
  have h₀_sc : ClassCatchWins 𝓜 (c₀ * c₁) c₁ n₀ ε₀ := by
    simpa only [one_mul] using classCatchWins_scale hScale hc₁ h₀
  rw [classCatchWins_iff] at h₀_sc h₁ ⊢
  let ValidOut : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop :=
    fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ')
  let MatchHist (h_in h_out : GameHistory k) : Prop :=
    (∀ σ ∈ playedStrings h_in, σ.length = n₀) ∧
    (∀ τ ∈ playedStrings h_out, ∃ σ ∈ playedStrings h_in, σ <+: τ) ∧
    wordListMeasure (n₀ + n₁) (playedStrings h_out) ≤
      wordListMeasure n₀ (playedStrings h_in) * ε₁ ∧
    (∀ j, List.Sublist (h_in.map fun p ↦ p.2 j) (h_out.map fun p ↦ p.2 j)) ∧
    (h_in ≠ [] → ∃ hne_in : h_in ≠ [], ∃ hne_out : h_out ≠ [],
      (h_in.getLast hne_in).2 = (h_out.getLast hne_out).2) ∧
    (∀ σ ∈ playedStrings h_in, ∀ hne : h_out ≠ [],
      ∃ σ', σ' <+: σ ∧ c₁ ≤ vecL1Norm (fun j ↦ (h_out.getLast hne).2 j σ')) ∧
    (h_out ≠ [] → ∀ j, h_out.map (fun p ↦ p.2 j) ∈ 𝓜 j)
  suffices ∀ h_in : GameHistory k,
      CanWinFrom (fun A σ ↦ σ.length = n₀ ∧ σ ∉ A)
        (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
          ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ c₁ ≤ vecL1Norm (fun j ↦ M j τ'))
        (fun h ↦ ∃ hne : h ≠ [], c₀ * c₁ ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j []))
        (fun A ↦ wordListMeasure n₀ A ≤ ε₀) h_in →
      ∀ h_out : GameHistory k, MatchHist h_in h_out →
        CanWinFrom (fun A σ ↦ σ.length = n₀ + n₁ ∧ σ ∉ A) ValidOut
          (fun h ↦ ∃ hne : h ≠ [], c₀ * c₁ ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j []))
          (fun A ↦ wordListMeasure (n₀ + n₁) A ≤ ε₀ * ε₁) h_out from
    this [] h₀_sc [] ⟨by simp, by simp, by simp, fun _ ↦ List.Sublist.refl _,
      fun h ↦ False.elim (h rfl), by simp, fun h ↦ False.elim (h rfl)⟩
  intro h_in hwin_in
  induction hwin_in with
  | @win h_in hw hc =>
    intro h_out ⟨_, _, hmeas, _, hlast, _, _⟩
    obtain ⟨hne_in, hnorm⟩ := hw
    obtain ⟨_, hne_out, hlast_eq⟩ := hlast hne_in
    refine CanWinFrom.win ⟨hne_out, by rwa [← hlast_eq]⟩
      (hmeas.trans (mul_le_mul_of_nonneg_right hc hε₁))
  | @step h_in σ ha hc _ ih =>
    intro h_out ⟨hlen_in, hpref_out, hmeas, hsub_out, hlast_out, hcatch_prev, hmem_out⟩
    have hDisj : ∀ τ ∈ playedStrings h_out, ¬ σ <+: τ := by
      intro τ hτ hστ
      obtain ⟨σ', hσ'_mem, hσ'_pref⟩ := hpref_out τ hτ
      have hlen' : σ'.length = n₀ := hlen_in σ' hσ'_mem
      rw [List.prefix_iff_eq_take] at hστ hσ'_pref
      exact ha.2 ((by rw [hστ, hσ'_pref, ha.1, hlen'] : σ = σ') ▸ hσ'_mem)
    have hCost_bound : ∀ A : List (List Bool),
        wordListMeasure (n₀ + n₁) A ≤
          wordListMeasure (n₀ + n₁) (playedStrings h_out) + (2 : ℝ)⁻¹ ^ n₀ * ε₁ →
        wordListMeasure (n₀ + n₁) A ≤ ε₀ * ε₁ := fun A hA ↦ by
      have hcons := wordListMeasure_cons_of_not_mem (n := n₀) ha.2
      have hmul := mul_le_mul_of_nonneg_right hc hε₁
      nlinarith [show (wordListMeasure n₀ (playedStrings h_in) + (2 : ℝ)⁻¹ ^ n₀) * ε₁ =
        wordListMeasure n₀ (playedStrings h_in) * ε₁ + (2 : ℝ)⁻¹ ^ n₀ * ε₁ by ring]
    have hsubgame := canWinFrom_subgame_force_ne hHom hSub ha.1
      (fun _ ⟨hne, _⟩ ↦ hne) h_out hDisj hCost_bound h₁
    refine canWinFrom_bind_invariant
      (Inv := fun h_cur ↦ h_cur ≠ [] → ∀ j, h_cur.map (fun p ↦ p.2 j) ∈ 𝓜 j)
      hmem_out (fun h' σ' M _ _ _ ⟨h𝓜, _⟩ _ j ↦ by simpa [histCoord_def] using h𝓜 j)
      hsubgame ?_
    intro h' hmem' hw' _
    rcases hw' with ⟨h_sub, rfl, hsub_ne, hsub_pref, hsub_meas, hres⟩
    have hne' : h_out ++ h_sub ≠ [] := List.append_ne_nil_of_right_ne_nil _ hsub_ne
    let M_last : Fin k → List Bool → ℝ := ((h_out ++ h_sub).getLast hne').2
    have hmap_sub : ∀ j, List.Sublist (histCoord h_in M_last j)
        ((h_out ++ h_sub).map fun p ↦ p.2 j) := fun j ↦ by
      rw [histCoord_def, List.map_append]
      have hlast_mem : M_last j ∈ h_sub.map (fun p ↦ p.2 j) := by
        rw [show M_last j = (h_sub.getLast hsub_ne).2 j by
          simp only [M_last, List.getLast_append_of_ne_nil _ hsub_ne]]
        exact List.mem_map.mpr ⟨h_sub.getLast hsub_ne, List.getLast_mem hsub_ne, rfl⟩
      exact (hsub_out j).append (List.singleton_sublist.mpr hlast_mem)
    have h𝓜_in : ∀ j, histCoord h_in M_last j ∈ 𝓜 j := fun j ↦
      (hSub j).mem_of_sublist (histCoord_ne_nil h_in M_last j) (hmap_sub j) (hmem' hne' j)
    have hcatch_σ : ∃ ρ', ρ' <+: σ ∧ c₁ ≤ vecL1Norm (fun j ↦ M_last j ρ') := by
      rcases hres with ⟨_, ρ', hρ'_pref, hρ'_norm⟩ | ⟨⟨hne_s, hnorm_s⟩, _⟩
      · exact ⟨ρ', hρ'_pref, hc₁_le.trans hρ'_norm⟩
      · refine ⟨σ, List.prefix_refl σ, ?_⟩
        have hlast_s : ((shiftHistory σ h_sub).getLast hne_s).2 =
            fun j τ ↦ M_last j (σ ++ τ) := by
          funext j τ
          simp only [M_last, List.getLast_append_of_ne_nil _ hsub_ne, shiftHistory_def]
          rw [List.getLast_map]
        simpa [hlast_s] using hnorm_s
    have hcatch_in : ∀ τ ∈ σ :: playedStrings h_in,
        ∃ τ', τ' <+: τ ∧ c₁ ≤ vecL1Norm (fun j ↦ M_last j τ') := by
      intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hcatch_σ
      · have hne_in : h_in ≠ [] := fun h0 ↦ by simp [h0] at hτ
        obtain ⟨_, hne_out, _⟩ := hlast_out hne_in
        obtain ⟨τ', hτ'_pref, hτ'_norm⟩ := hcatch_prev τ hτ hne_out
        exact ⟨τ', hτ'_pref, hτ'_norm.trans
          (append_vecL1Norm_le_last hsm hnd (hmem_out hne_out) (hmem' hne') hne_out hne' τ')⟩
    refine ih M_last ⟨h𝓜_in, hcatch_in⟩ (h_out ++ h_sub) ⟨?_, ?_, ?_, ?_, ?_, ?_, hmem'⟩
    · intro τ hτ
      simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
        List.mem_singleton] at hτ
      exact hτ.elim (hlen_in τ) (fun h ↦ h ▸ ha.1)
    · intro τ hτ
      rw [playedStrings_append, List.mem_append] at hτ
      rcases hτ with h0 | hs
      · obtain ⟨σ', hσ'_mem, hσ'_pref⟩ := hpref_out τ h0
        exact ⟨σ', by rw [playedStrings_append, List.mem_append]; exact Or.inl hσ'_mem, hσ'_pref⟩
      · rw [mem_playedStrings] at hs; obtain ⟨M', hM'⟩ := hs
        exact ⟨σ, by simp, hsub_pref (τ, M') hM'⟩
    · have hdisj_sub : List.Disjoint (playedStrings h_out) (playedStrings h_sub) := by
        intro x hx0 hxs
        rw [mem_playedStrings] at hxs; obtain ⟨M', hM'⟩ := hxs
        exact hDisj x hx0 (hsub_pref (x, M') hM')
      rw [playedStrings_append, wordListMeasure_append_disjoint hdisj_sub,
        playedStrings_append, playedStrings_cons, playedStrings_nil,
        wordListMeasure_append_singleton, wordListMeasure_cons_of_not_mem ha.2]
      linarith [show (wordListMeasure n₀ (playedStrings h_in) + (2 : ℝ)⁻¹ ^ n₀) * ε₁ =
        wordListMeasure n₀ (playedStrings h_in) * ε₁ + (2 : ℝ)⁻¹ ^ n₀ * ε₁ by ring]
    · intro j; simpa [histCoord_def] using hmap_sub j
    · intro _
      exact ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), hne', by simp [M_last]⟩
    · intro τ hτ _
      have hτ' : τ ∈ σ :: playedStrings h_in := by
        simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
          List.mem_singleton] at hτ
        exact hτ.elim (List.mem_cons_of_mem _) (fun h ↦ h ▸ List.mem_cons_self)
      exact hcatch_in τ hτ'

/-! ### 2. Iterated Amplification (`classCatchWins_of_iterated_step`) -/

private lemma classCatchWins_pow {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j)) (hScale : ∀ j, IsScaleClosedClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {c ε : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1) {n : ℕ}
    (h : ClassCatchWins 𝓜 c 1 n ε) :
    ∀ m : ℕ, 1 ≤ m → ClassCatchWins 𝓜 (c ^ m) 1 (m * n) (ε ^ m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simpa using h
    · simpa only [pow_succ, Nat.succ_mul] using
        classCatchWins_nest hsm hnd hHom hScale hSub hc₀ hc₁ (ih (Nat.succ_pos m)) h

/-- **Iterated amplification (Claims 2.4 / 3.4, `singclaim1` / `singclaim961`)**: if for every
`a > 0` there is `δ₀ > 0` such that every `0 < δ < δ₀` admits a `(1 - δ, 1, n, 1 - a * δ)`
catching strategy, then Alice wins `(c, 1, n, ε)` for all `c < 1` and `ε > 0`. -/
theorem classCatchWins_of_iterated_step {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j))
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j))
    (hScale : ∀ j, IsScaleClosedClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    (hstep : ∀ a : ℝ, 0 < a → ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ n : ℕ, ClassCatchWins 𝓜 (1 - δ) 1 n (1 - a * δ)) :
    ∀ c ε : ℝ, c < 1 → 0 < ε → ∃ n : ℕ, ClassCatchWins 𝓜 c 1 n ε := by
  intro c ε hc hε
  let c' : ℝ := max c (1 / 2)
  let ε' : ℝ := min ε (1 / 2)
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_right c (1 / 2))
  have hc'_lt : c' < 1 := max_lt hc (by norm_num)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_lt : ε' < 1 := lt_of_le_of_lt (min_le_right ε (1 / 2)) (by norm_num)
  let T : ℝ := -Real.log c'
  let S : ℝ := -Real.log ε'
  have hT_pos : 0 < T := neg_pos.mpr (Real.log_neg hc'_pos hc'_lt)
  have hS_pos : 0 < S := neg_pos.mpr (Real.log_neg hε'_pos hε'_lt)
  let a : ℝ := 4 * (S + 1) / T
  have ha_pos : 0 < a := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hstep a ha_pos
  let δ : ℝ := min (δ₀ / 2) (min (1 / (2 * (a + 1))) (T / 4))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by positivity) (by linarith))
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_a : δ ≤ 1 / (2 * (a + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_half : δ ≤ 1 / 2 := hδ_le_a.trans <|
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδ_le_T : δ ≤ T / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have haδ_lt : a * δ < 1 := by
    have hmul : a * δ ≤ a / (2 * (a + 1)) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hδ_le_a ha_pos.le
    exact lt_of_le_of_lt hmul ((div_lt_one (by positivity)).mpr (by linarith))
  let m : ℕ := Nat.floor (T / (2 * δ))
  have hm_ge_two : 2 ≤ m :=
    Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by push_cast; linarith))
  have hm_le : (m : ℝ) ≤ T / (2 * δ) := Nat.floor_le (by positivity)
  have hm_ge_quarter : T / (4 * δ) ≤ (m : ℝ) := by
    have hm_gt : T / (2 * δ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have hge1 : 1 ≤ T / (4 * δ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith [show T / (2 * δ) - T / (4 * δ) = T / (4 * δ) by ring]
  obtain ⟨n, hn⟩ := hδ₀ δ hδ_pos hδ_lt
  refine ⟨m * n, classCatchWins_mono
    (classCatchWins_pow hsm hnd hHom hScale hSub h1mδ_pos (by linarith) hn m (by omega))
    ?_ le_rfl ?_⟩
  · have hexp_step : Real.exp (-2 * δ) ≤ 1 - δ := by
      have hprod : 1 ≤ (1 - δ) * Real.exp (2 * δ) :=
        (by nlinarith : 1 ≤ (1 - δ) * (1 + 2 * δ)).trans
          (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * δ)]) h1mδ_pos.le)
      rw [show (-2 * δ : ℝ) = -(2 * δ) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by rwa [mul_comm])
    have h2δm : 2 * δ * (m : ℝ) ≤ T := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hm_le; linarith
    have hc'_le_exp : c' ≤ Real.exp (-2 * δ * (m : ℝ)) := by
      rw [← Real.exp_log hc'_pos]
      exact Real.exp_le_exp.mpr (by dsimp only [T] at h2δm; linarith)
    calc c ≤ c' := le_max_left c (1 / 2)
      _ ≤ Real.exp (-2 * δ * (m : ℝ)) := hc'_le_exp
      _ = (Real.exp (-2 * δ)) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - δ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hexp_step m
  · have hδm : T / 4 ≤ δ * (m : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * δ)).mp hm_ge_quarter; linarith
    have haδm : S ≤ a * δ * (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hδm ha_pos.le
      have h2 : a * (T / 4) = S + 1 := by dsimp only [a]; field_simp [hT_pos.ne']
      linarith
    have hexp_le_ε' : Real.exp (-(a * δ) * (m : ℝ)) ≤ ε' := by
      rw [← Real.exp_log hε'_pos]
      exact Real.exp_le_exp.mpr (by dsimp only [S] at haδm; linarith)
    calc (1 - a * δ) ^ m ≤ (Real.exp (-(a * δ))) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(a * δ))]) m
      _ = Real.exp (-(a * δ) * (m : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ ε' := hexp_le_ε'
      _ ≤ ε := min_le_left ε (1 / 2)

/-! ### 3. Conditional Word Measure and Winning Attention -/

/-- Conditional measure `μ(A | ρ) = 2^{|ρ|} * μ(A ∩ [ρ])` of a list `A` of length-`n` words
conditioned on prefix `ρ`. -/
noncomputable def condWordMeasure (n : ℕ) (A : List (List Bool)) (ρ : List Bool) : ℝ :=
  (2 : ℝ) ^ ρ.length * wordListMeasure n (A.filter fun σ ↦ decide (ρ <+: σ))

lemma condWordMeasure_def (n : ℕ) (A : List (List Bool)) (ρ : List Bool) :
    condWordMeasure n A ρ =
      (2 : ℝ) ^ ρ.length * wordListMeasure n (A.filter fun σ ↦ decide (ρ <+: σ)) := by rfl

@[simp, grind =] lemma condWordMeasure_nil_word (n : ℕ) (A : List (List Bool)) :
    condWordMeasure n A [] = wordListMeasure n A := by simp [condWordMeasure_def]

@[simp, grind =] lemma condWordMeasure_nil_list (n : ℕ) (ρ : List Bool) :
    condWordMeasure n [] ρ = 0 := by simp [condWordMeasure_def]

lemma condWordMeasure_nonneg (n : ℕ) (A : List (List Bool)) (ρ : List Bool) :
    0 ≤ condWordMeasure n A ρ := by
  rw [condWordMeasure_def]; exact mul_nonneg (by positivity) (wordListMeasure_nonneg n _)

lemma condWordMeasure_perm (n : ℕ) {A B : List (List Bool)} (h : List.Perm A B)
    (ρ : List Bool) : condWordMeasure n A ρ = condWordMeasure n B ρ := by
  rw [condWordMeasure_def, condWordMeasure_def, wordListMeasure_perm n (h.filter _)]

lemma condWordMeasure_cons_of_not_prefix (n : ℕ) {σ ρ : List Bool} (hnot : ¬ ρ <+: σ)
    (A : List (List Bool)) : condWordMeasure n (σ :: A) ρ = condWordMeasure n A ρ := by
  simp [condWordMeasure_def, hnot]

lemma condWordMeasure_append_of_not_prefix (n : ℕ) {A B : List (List Bool)} {ρ : List Bool}
    (hB : ∀ σ ∈ B, ¬ ρ <+: σ) : condWordMeasure n (A ++ B) ρ = condWordMeasure n A ρ := by
  have hfilt : (B.filter fun σ ↦ decide (ρ <+: σ)) = [] :=
    List.filter_eq_nil_iff.mpr fun σ hσ ↦ by simp [hB σ hσ]
  simp [condWordMeasure_def, List.filter_append, hfilt]

private lemma dedup_length_eq_card (A : List (List Bool)) : A.dedup.length = A.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup A)]; congr 1; ext x; simp

private lemma card_stringsOfLength_prefix (n : ℕ) {ρ : List Bool} (hρ : ρ.length ≤ n) :
    ((stringsOfLength n).filter (fun σ ↦ ρ <+: σ)).card = 2 ^ (n - ρ.length) := by
  have hEq : (stringsOfLength n).filter (fun σ ↦ ρ <+: σ) =
      (stringsOfLength (n - ρ.length)).image (ρ ++ ·) := by
    ext σ; simp only [Finset.mem_filter, mem_stringsOfLength, Finset.mem_image]
    refine ⟨fun ⟨hlen, ⟨t, ht⟩⟩ ↦ ⟨t, by rw [← ht, List.length_append] at hlen; omega, ht⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩; exact ⟨by rw [List.length_append, ht]; omega, List.prefix_append _ _⟩
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_cancel_left h),
    card_stringsOfLength]

lemma condWordMeasure_le_one {n : ℕ} {A : List (List Bool)} {ρ : List Bool}
    (hA : ∀ σ ∈ A, σ.length = n) (hρ : ρ.length ≤ n) : condWordMeasure n A ρ ≤ 1 := by
  have hsub : (A.filter fun σ ↦ decide (ρ <+: σ)).toFinset ⊆
      (stringsOfLength n).filter (fun σ ↦ ρ <+: σ) := fun σ hσ ↦ by
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hσ
    exact Finset.mem_filter.mpr ⟨mem_stringsOfLength.mpr (hA σ hσ.1), hσ.2⟩
  have hcard : (A.filter fun σ ↦ decide (ρ <+: σ)).dedup.length ≤ 2 ^ (n - ρ.length) := by
    rw [dedup_length_eq_card]
    exact (Finset.card_le_card hsub).trans_eq (card_stringsOfLength_prefix n hρ)
  have hpow : (2 : ℝ) ^ ρ.length * (((2 ^ (n - ρ.length) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hρ,
      two_pow_mul_inv]
  rw [condWordMeasure_def, wordListMeasure_def, ← hpow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)) (by positivity)

lemma condWordMeasure_lt_one_iff {n : ℕ} {A : List (List Bool)} {ρ : List Bool}
    (hA : ∀ σ ∈ A, σ.length = n) (hρ : ρ.length ≤ n) :
    condWordMeasure n A ρ < 1 ↔ ∃ σ : List Bool, σ.length = n ∧ ρ <+: σ ∧ σ ∉ A := by
  let F : Finset (List Bool) := (A.filter fun σ ↦ decide (ρ <+: σ)).toFinset
  let S : Finset (List Bool) := (stringsOfLength n).filter (fun σ ↦ ρ <+: σ)
  have hsub : F ⊆ S := fun σ hσ ↦ by
    simp only [F, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hσ
    exact Finset.mem_filter.mpr ⟨mem_stringsOfLength.mpr (hA σ hσ.1), hσ.2⟩
  have hS_card : S.card = 2 ^ (n - ρ.length) := card_stringsOfLength_prefix n hρ
  have hpow : (2 : ℝ) ^ ρ.length * (((2 ^ (n - ρ.length) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hρ,
      two_pow_mul_inv]
  have hlt_iff : condWordMeasure n A ρ < 1 ↔ F.card < S.card := by
    rw [condWordMeasure_def, wordListMeasure_def, dedup_length_eq_card, hS_card]
    constructor
    · intro hlt; by_contra hge
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ρ.length * ((F.card : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
        rw [← hpow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.le_of_not_lt hge) (by positivity)) (by positivity)
      linarith
    · intro hlt; rw [← hpow]
      exact mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right (by exact_mod_cast hlt) (by positivity)) (by positivity)
  rw [hlt_iff]
  constructor
  · intro hlt
    have hne : F ≠ S := fun hEq ↦ by rw [hEq] at hlt; exact lt_irrefl _ hlt
    obtain ⟨σ, hσS, hσF⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    obtain ⟨hlen, hpref⟩ := Finset.mem_filter.mp hσS
    exact ⟨σ, mem_stringsOfLength.mp hlen, hpref, fun hm ↦ hσF (by simp [F, hm, hpref])⟩
  · rintro ⟨σ, hlen, hpref, hnot⟩
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ ?_⟩)
    have hmemS : σ ∈ S := Finset.mem_filter.mpr ⟨mem_stringsOfLength.mpr hlen, hpref⟩
    rw [← hEq] at hmemS; simp [F, hnot] at hmemS

lemma wordListMeasure_lt_one_of_exists_not_mem {n : ℕ} {A : List (List Bool)}
    (hA : ∀ σ ∈ A, σ.length = n) (hex : ∃ σ : List Bool, σ.length = n ∧ σ ∉ A) :
    wordListMeasure n A < 1 := by
  rw [← condWordMeasure_nil_word n A, condWordMeasure_lt_one_iff (ρ := []) hA (Nat.zero_le n)]
  obtain ⟨σ, hlen, hnot⟩ := hex
  exact ⟨σ, hlen, List.nil_prefix, hnot⟩

lemma one_sub_wordListMeasure_of_outside_covered {n : ℕ} {A : List (List Bool)} {ρ : List Bool}
    (hA : ∀ σ ∈ A, σ.length = n) (hρ : ρ.length ≤ n)
    (hcov : ∀ σ : List Bool, σ.length = n → ¬ ρ <+: σ → σ ∈ A) :
    1 - wordListMeasure n A = (2 : ℝ)⁻¹ ^ ρ.length * (1 - condWordMeasure n A ρ) := by
  let S_in : Finset (List Bool) := (stringsOfLength n).filter (fun σ ↦ ρ <+: σ)
  let S_out : Finset (List Bool) := (stringsOfLength n).filter (fun σ ↦ ¬ ρ <+: σ)
  let F_in : Finset (List Bool) := (A.filter fun σ ↦ decide (ρ <+: σ)).toFinset
  have hpart_A : A.toFinset = F_in ∪ S_out := by
    ext σ
    simp only [Finset.mem_union, List.mem_toFinset, F_in, List.mem_filter, decide_eq_true_eq,
      S_out, Finset.mem_filter, mem_stringsOfLength]
    exact ⟨fun hσ ↦ if hp : ρ <+: σ then Or.inl ⟨hσ, hp⟩ else Or.inr ⟨hA σ hσ, hp⟩,
      fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦ hcov σ h2.1 h2.2⟩
  have hdisj : Disjoint F_in S_out := Finset.disjoint_left.mpr fun σ h1 h2 ↦ by
    simp only [F_in, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at h1
    exact (Finset.mem_filter.mp h2).2 h1.2
  have hcard_S : S_in.card + S_out.card = 2 ^ n := by
    simpa [S_in, S_out, card_stringsOfLength] using
      Finset.card_filter_add_card_filter_not (s := stringsOfLength n) (p := fun σ ↦ ρ <+: σ)
  have hcard_A : A.toFinset.card = F_in.card + S_out.card := by
    rw [hpart_A, Finset.card_union_of_disjoint hdisj]
  have hSin_card : S_in.card = 2 ^ (n - ρ.length) := card_stringsOfLength_prefix n hρ
  have hpow1 : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, two_pow_mul_inv]
  have hpow2 : ((2 ^ (n - ρ.length) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ ρ.length := by
    rw [Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ ρ.length * (2 : ℝ)⁻¹ ^ (n - ρ.length) by
        rw [← pow_add, Nat.add_sub_of_le hρ]]
    linear_combination (2 : ℝ)⁻¹ ^ ρ.length * two_pow_mul_inv (n - ρ.length)
  have hcast : (A.toFinset.card : ℝ) + (2 ^ (n - ρ.length) : ℕ) =
      (F_in.card : ℝ) + (2 ^ n : ℕ) := by
    exact_mod_cast (by omega : A.toFinset.card + 2 ^ (n - ρ.length) = F_in.card + 2 ^ n)
  rw [wordListMeasure_def, condWordMeasure_def, wordListMeasure_def, dedup_length_eq_card,
    dedup_length_eq_card]
  change 1 - (A.toFinset.card : ℝ) * (2 : ℝ)⁻¹ ^ n =
    (2 : ℝ)⁻¹ ^ ρ.length * (1 - (2 : ℝ) ^ ρ.length * ((F_in.card : ℝ) * (2 : ℝ)⁻¹ ^ n))
  have hm := congr_arg (· * (2 : ℝ)⁻¹ ^ n) hcast
  simp only [add_mul, hpow1, hpow2] at hm
  rw [mul_sub, mul_one, ← mul_assoc, two_inv_pow_mul, one_mul]
  linarith

/-- **Winning attention (Definition `singeq11`, `singlesidedcombine.tex:534-542`)**: prefix `ρ`
receives winning attention at history `h` if `1 - ‖M_last(ρ)‖₁ ≤ (1 / a) * (1 - μ(A | ρ))`
and `μ(A | ρ) < 1`. -/
def ReceivesAttention {k : ℕ} (h : GameHistory k) (a : ℝ) (n : ℕ) (ρ : List Bool) : Prop :=
  ∃ hne : h ≠ [],
    1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j ρ) ≤
      (1 / a) * (1 - condWordMeasure n (playedStrings h) ρ) ∧
    condWordMeasure n (playedStrings h) ρ < 1

lemma receivesAttention_def {k : ℕ} (h : GameHistory k) (a : ℝ) (n : ℕ) (ρ : List Bool) :
    ReceivesAttention h a n ρ =
      (∃ hne : h ≠ [],
        1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j ρ) ≤
          (1 / a) * (1 - condWordMeasure n (playedStrings h) ρ) ∧
        condWordMeasure n (playedStrings h) ρ < 1) := by rfl

@[grind =] lemma receivesAttention_iff {k : ℕ} {h : GameHistory k} {a : ℝ} {n : ℕ}
    {ρ : List Bool} :
    ReceivesAttention h a n ρ ↔
      ∃ hne : h ≠ [],
        1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j ρ) ≤
          (1 / a) * (1 - condWordMeasure n (playedStrings h) ρ) ∧
        condWordMeasure n (playedStrings h) ρ < 1 := Iff.rfl

/-- **Fact 2.11 (`singfactwinatt`, general form)**: for any move rule `ValidMove` enforcing
supermartingale coordinates, monotone progression, and prefix catching at threshold `1`, once
some prefix `ρ` (`|ρ| ≤ n`) receives winning attention, Alice wins the strict dynamic game by
enumerating all remaining length-`n` words outside `[ρ]`. -/
theorem canWinFrom_of_receivesAttention_general {k : ℕ}
    {ValidMove : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop}
    (hValid_sm : ∀ h' σ M, ValidMove h' σ M → ∀ j, IsSupermartingale (M j))
    (hValid_mono : ∀ h' σ M, ValidMove h' σ M →
      ∀ (hne : h' ≠ []) (j : Fin k) (τ : List Bool), (h'.getLast hne).2 j τ ≤ M j τ)
    (hValid_catch : ∀ h' σ M, ValidMove h' σ M →
      ∀ τ ∈ σ :: playedStrings h', ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
    {a : ℝ} (ha : 0 < a) {n : ℕ} {ρ : List Bool} (hρ : ρ.length ≤ n)
    {h : GameHistory k} (hlen : ∀ σ ∈ playedStrings h, σ.length = n)
    (hsm_last : ∀ hne : h ≠ [], ∀ j, IsSupermartingale ((h.getLast hne).2 j))
    (hcatch_last : ∀ hne : h ≠ [], ∀ τ ∈ playedStrings h,
      ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j τ'))
    (hatt : ReceivesAttention h a n ρ) :
    CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A) ValidMove
      (fun h' ↦ ∃ hne : h' ≠ [], 1 - vecL1Norm (fun j ↦ (h'.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure n (playedStrings h')))
      (fun A ↦ wordListMeasure n A < 1) h := by
  let rem₀ : List (List Bool) :=
    (wordsOfLength n).filter (fun σ ↦ !decide (ρ <+: σ) && !decide (σ ∈ playedStrings h))
  suffices ∀ rem : List (List Bool), ∀ h_cur : GameHistory k,
      rem.Nodup →
      (∀ σ ∈ rem, σ.length = n ∧ ¬ ρ <+: σ ∧ σ ∉ playedStrings h_cur) →
      (∀ σ : List Bool, σ.length = n → ¬ ρ <+: σ → σ ∈ playedStrings h_cur ∨ σ ∈ rem) →
      (∀ σ ∈ playedStrings h_cur, σ.length = n) →
      (∀ hne : h_cur ≠ [], ∀ j, IsSupermartingale ((h_cur.getLast hne).2 j)) →
      (∀ hne : h_cur ≠ [], ∀ τ ∈ playedStrings h_cur,
        ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ (h_cur.getLast hne).2 j τ')) →
      ReceivesAttention h_cur a n ρ →
      CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A) ValidMove
        (fun h' ↦ ∃ hne : h' ≠ [], 1 - vecL1Norm (fun j ↦ (h'.getLast hne).2 j []) ≤
          (1 / a) * (1 - wordListMeasure n (playedStrings h')))
        (fun A ↦ wordListMeasure n A < 1) h_cur by
    refine this rem₀ h ((nodup_wordsOfLength n).filter _) (fun σ hσ ↦ ?_) (fun σ hlenσ hnot ↦ ?_)
      hlen hsm_last hcatch_last hatt
    · simp only [rem₀, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hσ
      exact ⟨mem_wordsOfLength.mp hσ.1, hσ.2.1, hσ.2.2⟩
    · by_cases hmem : σ ∈ playedStrings h
      · exact Or.inl hmem
      · right; simp only [rem₀, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨mem_wordsOfLength.mpr hlenσ, hnot, hmem⟩
  intro rem
  induction rem with
  | nil =>
    intro h_cur _ _ hcov hlen_c hsm_c hcatch_c hatt_c
    obtain ⟨hne_c, hineq_c, hlt_c⟩ := receivesAttention_iff.mp hatt_c
    have hcov' : ∀ σ : List Bool, σ.length = n → ¬ ρ <+: σ → σ ∈ playedStrings h_cur :=
      fun σ hl hn ↦ (hcov σ hl hn).resolve_right List.not_mem_nil
    have hmeas_eq := one_sub_wordListMeasure_of_outside_covered hlen_c hρ hcov'
    have hcost_c : wordListMeasure n (playedStrings h_cur) < 1 := by
      linarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ ρ.length) (by linarith :
        0 < 1 - condWordMeasure n (playedStrings h_cur) ρ)]
    refine CanWinFrom.win ⟨hne_c, ?_⟩ hcost_c
    let M := (h_cur.getLast hne_c).2
    have hcut := one_sub_vecL1Norm_nil_le_sum_of_catch (hsm_c hne_c)
      (m := ρ.length) (T := {ρ}) (Finset.singleton_subset_iff.mpr (mem_stringsOfLength.mpr rfl))
      fun τ hτ hnot ↦ by
        have hτ_len : τ.length = ρ.length := mem_stringsOfLength.mp hτ
        have hτ_ne : τ ≠ ρ := fun hEq ↦ hnot (Finset.mem_singleton.mpr hEq)
        refine supermartingale_catch_lift_one (hsm_c hne_c) (m := n - ρ.length) fun r hr ↦ ?_
        have hlen_tr : (τ ++ r).length = n := by rw [List.length_append, hτ_len, hr]; omega
        have hnot_pref : ¬ ρ <+: τ ++ r := fun hp ↦ by
          rw [List.prefix_iff_eq_take, List.take_append_of_le_length hτ_len.ge,
            ← hτ_len, List.take_length] at hp
          exact hτ_ne hp.symm
        exact hcatch_c hne_c (τ ++ r) (hcov' (τ ++ r) hlen_tr hnot_pref)
    rw [Finset.sum_singleton] at hcut
    have hmax_le : max 0 (1 - vecL1Norm (fun j ↦ M j ρ)) ≤
        (1 / a) * (1 - condWordMeasure n (playedStrings h_cur) ρ) :=
      max_le (mul_nonneg (div_nonneg zero_le_one ha.le) (by linarith)) hineq_c
    rw [hmeas_eq]
    calc 1 - vecL1Norm (fun j ↦ M j [])
        ≤ (2 : ℝ)⁻¹ ^ ρ.length * max 0 (1 - vecL1Norm (fun j ↦ M j ρ)) := hcut
      _ ≤ (2 : ℝ)⁻¹ ^ ρ.length * ((1 / a) * (1 - condWordMeasure n (playedStrings h_cur) ρ)) :=
          mul_le_mul_of_nonneg_left hmax_le (by positivity)
      _ = (1 / a) * ((2 : ℝ)⁻¹ ^ ρ.length * (1 - condWordMeasure n (playedStrings h_cur) ρ)) := by
          ring
  | cons σ₀ rest ih =>
    intro h_cur hnodup hspec hcov hlen_c hsm_c hcatch_c hatt_c
    obtain ⟨hσ₀_len, hσ₀_not_pref, hσ₀_not_mem⟩ := hspec σ₀ List.mem_cons_self
    obtain ⟨hne_c, hineq_c, hlt_c⟩ := receivesAttention_iff.mp hatt_c
    obtain ⟨τ₀, hτ₀_len, hτ₀_pref, hτ₀_not⟩ :=
      (condWordMeasure_lt_one_iff hlen_c hρ).mp hlt_c
    have hτ₀_ne : τ₀ ≠ σ₀ := fun hEq ↦ hσ₀_not_pref (hEq ▸ hτ₀_pref)
    have hcost_step : wordListMeasure n (σ₀ :: playedStrings h_cur) < 1 :=
      wordListMeasure_lt_one_of_exists_not_mem
        (fun σ hσ ↦ (List.mem_cons.mp hσ).elim (fun h ↦ h ▸ hσ₀_len) (hlen_c σ))
        ⟨τ₀, hτ₀_len, fun hmem ↦ (List.mem_cons.mp hmem).elim hτ₀_ne hτ₀_not⟩
    refine CanWinFrom.step σ₀ ⟨hσ₀_len, hσ₀_not_mem⟩ hcost_step fun M hM ↦ ?_
    let h_next := h_cur ++ [(σ₀, M)]
    have hne_next : h_next ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hps_next : playedStrings h_next = playedStrings h_cur ++ [σ₀] := by simp [h_next]
    have hcond_next : condWordMeasure n (playedStrings h_next) ρ =
        condWordMeasure n (playedStrings h_cur) ρ := by
      rw [hps_next, condWordMeasure_perm n (List.perm_append_singleton σ₀ _),
        condWordMeasure_cons_of_not_prefix n hσ₀_not_pref]
    have hnorm_le : vecL1Norm (fun j ↦ (h_cur.getLast hne_c).2 j ρ) ≤
        vecL1Norm (fun j ↦ (h_next.getLast hne_next).2 j ρ) := by
      rw [show (h_next.getLast hne_next).2 = M by simp [h_next]]
      exact vecL1Norm_le_of_le (fun j ↦ (hsm_c hne_c j).nonneg ρ)
        (fun j ↦ hValid_mono h_cur σ₀ M hM hne_c j ρ)
    refine ih h_next (List.nodup_cons.mp hnodup).2 (fun σ hσ ↦ ?_) (fun σ hl hn ↦ ?_)
      (fun σ hσ ↦ ?_) (fun _ j ↦ by simpa [h_next] using hValid_sm h_cur σ₀ M hM j)
      (fun _ τ hτ ↦ ?_)
      (receivesAttention_iff.mpr ⟨hne_next, by rw [hcond_next]; linarith, by rwa [hcond_next]⟩)
    · obtain ⟨hl, hnp, hnm⟩ := hspec σ (List.mem_cons_of_mem _ hσ)
      refine ⟨hl, hnp, fun hmem ↦ ?_⟩
      rw [hps_next, List.mem_append, List.mem_singleton] at hmem
      exact hmem.elim hnm fun hEq ↦ (List.nodup_cons.mp hnodup).1 (hEq ▸ hσ)
    · rcases hcov σ hl hn with hmem | hmem
      · exact Or.inl (by rw [hps_next, List.mem_append]; exact Or.inl hmem)
      · exact (List.mem_cons.mp hmem).elim (fun h ↦ Or.inl (by rw [hps_next]; simp [h])) Or.inr
    · rw [hps_next, List.mem_append, List.mem_singleton] at hσ
      exact hσ.elim (hlen_c σ) (fun h ↦ h ▸ hσ₀_len)
    · have hτ' : τ ∈ σ₀ :: playedStrings h_cur := by
        rw [hps_next, List.mem_append, List.mem_singleton] at hτ
        exact hτ.elim (List.mem_cons_of_mem _) (fun h ↦ h ▸ List.mem_cons_self)
      simpa [h_next] using hValid_catch h_cur σ₀ M hM τ hτ'

/-- **Fact 2.11 (`singfactwinatt`) for `ClassDynamicWinsStrict` rules**: once a prefix `ρ`
(`|ρ| ≤ n`) receives winning attention from a valid supermartingale history `h`, Alice wins the
strict dynamic game. -/
theorem canWinFrom_of_receivesAttention {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j))
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    {a : ℝ} (ha : 0 < a) {n : ℕ} {ρ : List Bool} (hρ : ρ.length ≤ n)
    {h : GameHistory k} (hlen : ∀ σ ∈ playedStrings h, σ.length = n)
    (hmem : h ≠ [] → ∀ j, h.map (fun p ↦ p.2 j) ∈ 𝓜 j)
    (hcatch_last : ∀ hne : h ≠ [], ∀ τ ∈ playedStrings h,
      ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j τ'))
    (hatt : ReceivesAttention h a n ρ) :
    CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h' σ M ↦ (∀ j, histCoord h' M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h', ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
      (fun h' ↦ ∃ hne : h' ≠ [], 1 - vecL1Norm (fun j ↦ (h'.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure n (playedStrings h')))
      (fun A ↦ wordListMeasure n A < 1) h :=
  canWinFrom_of_receivesAttention_general
    (fun h' _ M ⟨h𝓜, _⟩ j ↦ (hsm j).isSupermartingale (h𝓜 j) (by simp [histCoord_def]))
    (fun _ _ _ ⟨h𝓜, _⟩ hne j τ ↦ histCoord_le_last hnd h𝓜 hne j τ)
    (fun _ _ _ ⟨_, hc⟩ ↦ hc) ha hρ hlen
    (fun hne j ↦ (hsm j).isSupermartingale (hmem hne j)
      (List.mem_map.mpr ⟨h.getLast hne, List.getLast_mem hne, rfl⟩))
    hcatch_last hatt

/-- **Fact 2.11 (`singfactwinatt`) for `ClassRestrictedDynamicWins` rules**: once a prefix `ρ`
(`|ρ| ≤ n`) receives winning attention from a valid restricted-dynamic history `h`, Alice wins the
restricted dynamic game. -/
theorem canWinFrom_of_receivesAttention_restricted {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j))
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    {a δ : ℝ} (ha : 0 < a) {n : ℕ} {ρ : List Bool} (hρ : ρ.length ≤ n)
    {h : GameHistory k} (hlen : ∀ σ ∈ playedStrings h, σ.length = n)
    (hmem : h ≠ [] → ∀ j, h.map (fun p ↦ p.2 j) ∈ 𝓜 j)
    (hcatch_last : ∀ hne : h ≠ [], ∀ τ ∈ playedStrings h,
      1 ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j τ))
    (hatt : ReceivesAttention h a n ρ) :
    CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h' σ M ↦ (∀ j, histCoord h' M j ∈ 𝓜 j) ∧
        (∀ τ ∈ σ :: playedStrings h', 1 ≤ vecL1Norm (fun j ↦ M j τ)) ∧
        (∀ u : List Bool, u.length ≤ n → vecL1Norm (fun j ↦ M j u) ≤ 1 + δ))
      (fun h' ↦ ∃ hne : h' ≠ [], 1 - vecL1Norm (fun j ↦ (h'.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure n (playedStrings h')))
      (fun A ↦ wordListMeasure n A < 1) h :=
  canWinFrom_of_receivesAttention_general
    (fun h' _ M ⟨h𝓜, _, _⟩ j ↦ (hsm j).isSupermartingale (h𝓜 j) (by simp [histCoord_def]))
    (fun _ _ _ ⟨h𝓜, _, _⟩ hne j τ ↦ histCoord_le_last hnd h𝓜 hne j τ)
    (fun _ _ _ ⟨_, hc, _⟩ τ hτ ↦ ⟨τ, List.prefix_refl τ, hc τ hτ⟩) ha hρ hlen
    (fun hne j ↦ (hsm j).isSupermartingale (hmem hne j)
      (List.mem_map.mpr ⟨h.getLast hne, List.getLast_mem hne, rfl⟩))
    (fun hne τ hτ ↦ ⟨τ, List.prefix_refl τ, hcatch_last hne τ hτ⟩) hatt

/-! ### 4. Dynamic-to-Catching Reduction (`classCatchWins_of_classDynamicWins`) -/

private lemma wordListMeasure_eq_sum_cond {nTilde nHat : ℕ}
    {Done : Finset (List Bool)} (hDone : Done ⊆ stringsOfLength nTilde)
    {A : List (List Bool)}
    (hA : ∀ τ ∈ A, τ.length = nTilde + nHat ∧ τ.take nTilde ∈ Done) :
    wordListMeasure (nTilde + nHat) A =
      ∑ ρ ∈ Done, (2 : ℝ)⁻¹ ^ nTilde * condWordMeasure (nTilde + nHat) A ρ := by
  classical
  have hbi : A.toFinset = Done.biUnion fun ρ ↦
      (A.filter fun τ ↦ decide (ρ <+: τ)).toFinset := by
    ext τ
    simp only [List.mem_toFinset, Finset.mem_biUnion, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hτ ↦ ⟨τ.take nTilde, (hA τ hτ).2, hτ, List.take_prefix nTilde τ⟩,
      fun ⟨_, _, hτ, _⟩ ↦ hτ⟩
  have hdisj : Set.PairwiseDisjoint (Done : Set (List Bool))
      fun ρ ↦ (A.filter fun τ ↦ decide (ρ <+: τ)).toFinset := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ hne
    refine Finset.disjoint_left.mpr fun τ h1 h2 ↦ hne ?_
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at h1 h2
    have hp₁ := List.prefix_iff_eq_take.mp h1.2
    have hp₂ := List.prefix_iff_eq_take.mp h2.2
    rw [mem_stringsOfLength.mp (hDone hρ₁)] at hp₁
    rw [mem_stringsOfLength.mp (hDone hρ₂)] at hp₂
    exact hp₁.trans hp₂.symm
  have hcard : A.toFinset.card =
      ∑ ρ ∈ Done, (A.filter fun τ ↦ decide (ρ <+: τ)).toFinset.card := by
    rw [hbi, Finset.card_biUnion hdisj]
  rw [wordListMeasure_def, dedup_length_eq_card, hcard, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  rw [condWordMeasure_def, wordListMeasure_def, dedup_length_eq_card,
    mem_stringsOfLength.mp (hDone hρ), ← mul_assoc, two_inv_pow_mul, one_mul]

private lemma wordListMeasure_le_one_sub_spare {nTilde nHat : ℕ}
    {Done : Finset (List Bool)} (hDone : Done ⊆ stringsOfLength nTilde)
    {A B : List (List Bool)}
    (hA : ∀ τ ∈ A, τ.length = nTilde + nHat ∧ τ.take nTilde ∈ Done)
    (hB : ∀ τ ∈ B, τ.length = nTilde + nHat ∧ τ.take nTilde ∉ Done) :
    wordListMeasure (nTilde + nHat) (A ++ B) ≤
      1 - ∑ ρ ∈ Done, (2 : ℝ)⁻¹ ^ nTilde * (1 - condWordMeasure (nTilde + nHat) A ρ) := by
  classical
  rw [wordListMeasure_append_disjoint (fun τ hτA hτB ↦ (hB τ hτB).2 (hA τ hτA).2),
    wordListMeasure_eq_sum_cond hDone hA]
  have hB_sub : B.toFinset ⊆
      (stringsOfLength nTilde \ Done).biUnion fun ρ ↦
        (stringsOfLength nHat).image (ρ ++ ·) := fun τ hτ ↦ by
    obtain ⟨hlen, hnot⟩ := hB τ (List.mem_toFinset.mp hτ)
    exact Finset.mem_biUnion.mpr ⟨τ.take nTilde,
      Finset.mem_sdiff.mpr ⟨mem_stringsOfLength.mpr (by rw [List.length_take]; omega), hnot⟩,
      Finset.mem_image.mpr ⟨τ.drop nTilde,
        mem_stringsOfLength.mpr (by rw [List.length_drop, hlen]; omega),
        List.take_append_drop nTilde τ⟩⟩
  have hB_card : B.toFinset.card ≤ (stringsOfLength nTilde \ Done).card * 2 ^ nHat := by
    refine (Finset.card_le_card hB_sub).trans (Finset.card_biUnion_le.trans ?_)
    exact (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans_eq
      (by simp [card_stringsOfLength])
  have hsdiff_card : (stringsOfLength nTilde \ Done).card + Done.card = 2 ^ nTilde := by
    rw [Finset.card_sdiff_add_card_eq_card hDone, card_stringsOfLength]
  have hB_meas : wordListMeasure (nTilde + nHat) B ≤
      1 - (Done.card : ℝ) * (2 : ℝ)⁻¹ ^ nTilde := by
    rw [wordListMeasure_def, dedup_length_eq_card, pow_add]
    have hcard_cast : ((stringsOfLength nTilde \ Done).card : ℝ) =
        (2 : ℝ) ^ nTilde - (Done.card : ℝ) := by
      have : ((stringsOfLength nTilde \ Done).card : ℝ) + (Done.card : ℝ) = (2 : ℝ) ^ nTilde := by
        exact_mod_cast hsdiff_card
      linarith
    calc (B.toFinset.card : ℝ) * ((2 : ℝ)⁻¹ ^ nTilde * (2 : ℝ)⁻¹ ^ nHat)
        ≤ (((stringsOfLength nTilde \ Done).card * 2 ^ nHat : ℕ) : ℝ) *
            ((2 : ℝ)⁻¹ ^ nTilde * (2 : ℝ)⁻¹ ^ nHat) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card) (by positivity)
      _ = ((stringsOfLength nTilde \ Done).card : ℝ) * (2 : ℝ)⁻¹ ^ nTilde := by
          push_cast; linear_combination
            (((stringsOfLength nTilde \ Done).card : ℝ) * (2 : ℝ)⁻¹ ^ nTilde) *
              two_pow_mul_inv nHat
      _ = ((2 : ℝ) ^ nTilde - (Done.card : ℝ)) * (2 : ℝ)⁻¹ ^ nTilde := by rw [hcard_cast]
      _ = 1 - (Done.card : ℝ) * (2 : ℝ)⁻¹ ^ nTilde := by
          rw [sub_mul, two_pow_mul_inv]
  have hsum_eq : ∑ ρ ∈ Done, (2 : ℝ)⁻¹ ^ nTilde * (1 - condWordMeasure (nTilde + nHat) A ρ) =
      (Done.card : ℝ) * (2 : ℝ)⁻¹ ^ nTilde -
        ∑ ρ ∈ Done, (2 : ℝ)⁻¹ ^ nTilde * condWordMeasure (nTilde + nHat) A ρ := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- **Dynamic-to-catching reduction (Claims 2.7 / 3.7, `singclaim2` / `singclaim962`)**:
a closed-cost `(a, nHat, 1 - ε)` dynamic winning strategy implies `(1 - 2 * δ, 1, n, 1 - a * δ)`
catching wins for every `0 < δ ≤ ε / (2 * a)`. -/
theorem classCatchWins_of_classDynamicWins {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j))
    (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j))
    (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {a ε : ℝ} (ha : 0 < a) {nHat : ℕ}
    (hwin : ClassDynamicWins 𝓜 a nHat (1 - ε))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ ε / (2 * a)) :
    ∃ n : ℕ, ClassCatchWins 𝓜 (1 - 2 * δ) 1 n (1 - a * δ) := by
  classical
  have haδ_pos : 0 < a * δ := mul_pos ha hδ₀
  have h2aδ_le : 2 * a * δ ≤ ε := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * a)).mp hδ₁; linarith
  obtain ⟨nTilde, hnTilde⟩ : ∃ nTilde : ℕ, (2 : ℝ)⁻¹ ^ nTilde < a * δ :=
    exists_pow_lt_of_lt_one haδ_pos (by norm_num)
  refine ⟨nTilde + nHat, ?_⟩
  rw [classDynamicWins_iff] at hwin
  rw [classCatchWins_iff]
  let ValidOut : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop :=
    fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ')
  let spare (Done : Finset (List Bool)) (h : GameHistory k) : ℝ :=
    ∑ ρ ∈ Done, (2 : ℝ)⁻¹ ^ nTilde * (1 - condWordMeasure (nTilde + nHat) (playedStrings h) ρ)
  let GoodDone (Done : Finset (List Bool)) (h : GameHistory k) : Prop :=
    Done ⊆ stringsOfLength nTilde ∧
    (∀ τ ∈ playedStrings h, τ.length = nTilde + nHat ∧ τ.take nTilde ∈ Done) ∧
    (∀ ρ ∈ Done, condWordMeasure (nTilde + nHat) (playedStrings h) ρ ≤ 1 - ε) ∧
    (h ≠ [] → ∀ j, h.map (fun p ↦ p.2 j) ∈ 𝓜 j) ∧
    (∀ hne : h ≠ [], ∀ τ ∈ playedStrings h,
      ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j τ')) ∧
    (Done.Nonempty → h ≠ []) ∧
    (∀ ρ ∈ Done, ∀ hne : h ≠ [],
      (∃ ρ', ρ' <+: ρ ∧ 1 ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j ρ')) ∨
      1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j ρ) ≤
        (1 / a) * (1 - condWordMeasure (nTilde + nHat) (playedStrings h) ρ))
  have phase2 : ∀ (Done : Finset (List Bool)) (h_mid : GameHistory k),
      GoodDone Done h_mid → a * δ ≤ spare Done h_mid → spare Done h_mid ≤ 2 * a * δ →
      CanWinFrom (fun A σ ↦ σ.length = nTilde + nHat ∧ σ ∉ A) ValidOut
        (fun h ↦ ∃ hne : h ≠ [], 1 - 2 * δ ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j []))
        (fun A ↦ wordListMeasure (nTilde + nHat) A ≤ 1 - a * δ) h_mid := by
    intro Done h_mid ⟨hDone_sub, hmid_take, _, hmid_mem, hmid_catch, hmid_ne_of, hmid_good⟩
      hsp_lo hsp_hi
    have hDone_ne : Done.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [spare, hempty] at hsp_lo; linarith
    have hne_mid : h_mid ≠ [] := hmid_ne_of hDone_ne
    let rem₀ : List (List Bool) :=
      (wordsOfLength (nTilde + nHat)).filter (fun σ ↦ !decide (σ.take nTilde ∈ Done))
    suffices ∀ rem : List (List Bool), ∀ h_ext : GameHistory k,
        rem.Nodup →
        (∀ σ ∈ rem, σ.length = nTilde + nHat ∧ σ.take nTilde ∉ Done ∧
          σ ∉ playedStrings h_ext) →
        (∀ σ : List Bool, σ.length = nTilde + nHat → σ.take nTilde ∉ Done →
          σ ∈ playedStrings h_ext ∨ σ ∈ rem) →
        (∀ τ ∈ playedStrings h_ext, τ.length = nTilde + nHat ∧ τ.take nTilde ∉ Done) →
        (∀ j, (h_mid ++ h_ext).map (fun p ↦ p.2 j) ∈ 𝓜 j) →
        (∀ hne : h_mid ++ h_ext ≠ [], ∀ τ ∈ playedStrings (h_mid ++ h_ext),
          ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ ((h_mid ++ h_ext).getLast hne).2 j τ')) →
        CanWinFrom (fun A σ ↦ σ.length = nTilde + nHat ∧ σ ∉ A) ValidOut
          (fun h ↦ ∃ hne : h ≠ [], 1 - 2 * δ ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j []))
          (fun A ↦ wordListMeasure (nTilde + nHat) A ≤ 1 - a * δ) (h_mid ++ h_ext) by
      simpa only [List.append_nil] using this rem₀ [] ((nodup_wordsOfLength _).filter _)
        (fun σ hσ ↦ by
          simp only [rem₀, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hσ
          exact ⟨mem_wordsOfLength.mp hσ.1, hσ.2, by simp⟩)
        (fun σ hl hnot ↦ Or.inr (by
          simp only [rem₀, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
          exact ⟨mem_wordsOfLength.mpr hl, hnot⟩))
        (by simp) (by simpa using hmid_mem hne_mid) (by simpa using hmid_catch)
    intro rem
    induction rem with
    | nil =>
      intro h_ext _ _ hcov hext_take hmem_all hcatch_all
      have hne_all : h_mid ++ h_ext ≠ [] := List.append_ne_nil_of_left_ne_nil hne_mid _
      let M := ((h_mid ++ h_ext).getLast hne_all).2
      have hsm_M : ∀ j, IsSupermartingale (M j) := fun j ↦
        (hsm j).isSupermartingale (hmem_all j)
          (List.mem_map.mpr ⟨(h_mid ++ h_ext).getLast hne_all, List.getLast_mem hne_all, rfl⟩)
      have hnorm_mono : ∀ u : List Bool,
          vecL1Norm (fun j ↦ (h_mid.getLast hne_mid).2 j u) ≤ vecL1Norm (fun j ↦ M j u) :=
        fun u ↦ append_vecL1Norm_le_last hsm hnd (hmid_mem hne_mid) hmem_all hne_mid hne_all u
      have hcost_all : wordListMeasure (nTilde + nHat) (playedStrings (h_mid ++ h_ext)) ≤
          1 - a * δ := by
        rw [playedStrings_append]
        exact (wordListMeasure_le_one_sub_spare hDone_sub hmid_take hext_take).trans
          (by dsimp only [spare] at hsp_lo; linarith)
      refine CanWinFrom.win ⟨hne_all, ?_⟩ hcost_all
      let T : Finset (List Bool) :=
        Done.filter fun ρ ↦ ¬ ∃ ρ', ρ' <+: ρ ∧ 1 ≤ vecL1Norm (fun j ↦ M j ρ')
      have hcut := one_sub_vecL1Norm_nil_le_sum_of_catch hsm_M
        ((Finset.filter_subset _ _).trans hDone_sub) fun τ hτ hnotT ↦ by
          by_cases hτD : τ ∈ Done
          · by_contra hno; exact hnotT (Finset.mem_filter.mpr ⟨hτD, hno⟩)
          · refine supermartingale_catch_lift_one hsm_M (m := nHat) fun r hr ↦ ?_
            have hτlen : τ.length = nTilde := mem_stringsOfLength.mp hτ
            have hmem_ext : τ ++ r ∈ playedStrings h_ext :=
              (hcov (τ ++ r) (by rw [List.length_append, hτlen, hr])
                (by rwa [List.take_left' hτlen])).resolve_right List.not_mem_nil
            exact hcatch_all hne_all (τ ++ r)
              (by rw [playedStrings_append, List.mem_append]; exact Or.inr hmem_ext)
      have hstep1 : ∑ ρ ∈ T, (2 : ℝ)⁻¹ ^ nTilde * max 0 (1 - vecL1Norm (fun j ↦ M j ρ)) ≤
          ∑ ρ ∈ T, (2 : ℝ)⁻¹ ^ nTilde *
            ((1 / a) * (1 - condWordMeasure (nTilde + nHat) (playedStrings h_mid) ρ)) := by
        refine Finset.sum_le_sum fun ρ hρT ↦ ?_
        obtain ⟨hρD, hno_catch⟩ := Finset.mem_filter.mp hρT
        have hcond_le : condWordMeasure (nTilde + nHat) (playedStrings h_mid) ρ ≤ 1 :=
          condWordMeasure_le_one (fun τ hτ ↦ (hmid_take τ hτ).1)
            (by rw [mem_stringsOfLength.mp (hDone_sub hρD)]; omega)
        have hdyn : 1 - vecL1Norm (fun j ↦ M j ρ) ≤
            (1 / a) * (1 - condWordMeasure (nTilde + nHat) (playedStrings h_mid) ρ) := by
          rcases hmid_good ρ hρD hne_mid with ⟨ρ', hρ'_pref, hρ'_norm⟩ | hdyn_mid
          · exact False.elim (hno_catch ⟨ρ', hρ'_pref, hρ'_norm.trans (hnorm_mono ρ')⟩)
          · linarith [hnorm_mono ρ]
        exact mul_le_mul_of_nonneg_left
          (max_le (mul_nonneg (div_nonneg zero_le_one ha.le) (by linarith)) hdyn) (by positivity)
      have hstep2 : ∑ ρ ∈ T, (2 : ℝ)⁻¹ ^ nTilde *
            ((1 / a) * (1 - condWordMeasure (nTilde + nHat) (playedStrings h_mid) ρ)) ≤
          (1 / a) * spare Done h_mid := by
        calc ∑ ρ ∈ T, (2 : ℝ)⁻¹ ^ nTilde *
              ((1 / a) * (1 - condWordMeasure (nTilde + nHat) (playedStrings h_mid) ρ))
            ≤ ∑ ρ ∈ Done, (2 : ℝ)⁻¹ ^ nTilde *
                ((1 / a) * (1 - condWordMeasure (nTilde + nHat) (playedStrings h_mid) ρ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ρ hρD _ ↦ by
                have hcond_le := condWordMeasure_le_one (fun τ hτ ↦ (hmid_take τ hτ).1)
                  (by rw [mem_stringsOfLength.mp (hDone_sub hρD)]; omega)
                exact mul_nonneg (by positivity)
                  (mul_nonneg (div_nonneg zero_le_one ha.le) (by linarith))
          _ = (1 / a) * spare Done h_mid := by
              dsimp only [spare]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun ρ _ ↦ by ring
      have h2δ : (1 / a) * spare Done h_mid ≤ 2 * δ :=
        (mul_le_mul_of_nonneg_left hsp_hi (by positivity)).trans_eq (by field_simp [ha.ne'])
      linarith
    | cons σ₀ rest ih =>
      intro h_ext hnodup hspec hcov hext_take hmem_all hcatch_all
      obtain ⟨hσ₀_len, hσ₀_notD, hσ₀_notE⟩ := hspec σ₀ List.mem_cons_self
      have hσ₀_not : σ₀ ∉ playedStrings (h_mid ++ h_ext) := by
        rw [playedStrings_append, List.mem_append]
        exact fun h ↦ h.elim (fun hm ↦ hσ₀_notD (hmid_take σ₀ hm).2) hσ₀_notE
      have hcost_step : wordListMeasure (nTilde + nHat) (σ₀ :: playedStrings (h_mid ++ h_ext)) ≤
          1 - a * δ := by
        have hperm : List.Perm (σ₀ :: playedStrings (h_mid ++ h_ext))
            (playedStrings h_mid ++ (σ₀ :: playedStrings h_ext)) := by
          rw [playedStrings_append]; exact List.perm_middle.symm
        rw [wordListMeasure_perm _ hperm]
        refine (wordListMeasure_le_one_sub_spare hDone_sub hmid_take fun τ hτ ↦ ?_).trans
          (by dsimp only [spare] at hsp_lo; linarith)
        exact (List.mem_cons.mp hτ).elim (fun h ↦ h ▸ ⟨hσ₀_len, hσ₀_notD⟩) (hext_take τ)
      refine CanWinFrom.step σ₀ ⟨hσ₀_len, hσ₀_not⟩ hcost_step fun M ⟨h𝓜, hcatch⟩ ↦ ?_
      rw [List.append_assoc]
      refine ih (h_ext ++ [(σ₀, M)]) (List.nodup_cons.mp hnodup).2 (fun σ hσ ↦ ?_)
        (fun σ hl hn ↦ ?_) (fun τ hτ ↦ ?_)
        (fun j ↦ by simpa only [← List.append_assoc, histCoord_def, List.map_append,
          List.map_cons, List.map_nil] using h𝓜 j)
        (fun hne τ hτ ↦ ?_)
      · obtain ⟨hl, hnd', hne'⟩ := hspec σ (List.mem_cons_of_mem _ hσ)
        refine ⟨hl, hnd', fun hm ↦ ?_⟩
        simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
          List.mem_singleton] at hm
        exact hm.elim hne' fun hEq ↦ (List.nodup_cons.mp hnodup).1 (hEq ▸ hσ)
      · rcases hcov σ hl hn with hm | hm
        · exact Or.inl (by rw [playedStrings_append, List.mem_append]; exact Or.inl hm)
        · exact (List.mem_cons.mp hm).elim (fun h ↦ Or.inl (by simp [h])) Or.inr
      · simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
          List.mem_singleton] at hτ
        exact hτ.elim (hext_take τ) (fun h ↦ h ▸ ⟨hσ₀_len, hσ₀_notD⟩)
      · have hτ' : τ ∈ σ₀ :: playedStrings (h_mid ++ h_ext) := by
          rw [← List.append_assoc, playedStrings_append, playedStrings_cons, playedStrings_nil,
            List.mem_append, List.mem_singleton] at hτ
          exact hτ.elim (List.mem_cons_of_mem _) (fun h ↦ h ▸ List.mem_cons_self)
        have hlast_eq : ((h_mid ++ (h_ext ++ [(σ₀, M)])).getLast hne).2 = M := by
          rw [List.getLast_append_of_ne_nil _
            (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
            List.getLast_append_singleton]
        simpa [hlast_eq] using hcatch τ hτ'
  suffices ∀ rem : List (List Bool), ∀ (Done : Finset (List Bool)) (h_cur : GameHistory k),
      rem.Nodup →
      (∀ ρ ∈ rem, ρ.length = nTilde ∧ ρ ∉ Done) →
      (∀ ρ ∈ stringsOfLength nTilde, ρ ∈ Done ∨ ρ ∈ rem) →
      GoodDone Done h_cur → spare Done h_cur ≤ 2 * a * δ →
      CanWinFrom (fun A σ ↦ σ.length = nTilde + nHat ∧ σ ∉ A) ValidOut
        (fun h ↦ ∃ hne : h ≠ [], 1 - 2 * δ ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j []))
        (fun A ↦ wordListMeasure (nTilde + nHat) A ≤ 1 - a * δ) h_cur by
    refine this (wordsOfLength nTilde) ∅ [] (nodup_wordsOfLength nTilde)
      (fun ρ hρ ↦ ⟨mem_wordsOfLength.mp hρ, Finset.notMem_empty _⟩)
      (fun ρ hρ ↦ Or.inr (mem_wordsOfLength.mpr (mem_stringsOfLength.mp hρ)))
      ⟨Finset.empty_subset _, by simp, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun h ↦ False.elim (h rfl), fun h ↦ False.elim (h rfl),
        fun h ↦ False.elim (Finset.not_nonempty_empty h),
        fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      (by simp only [spare, Finset.sum_empty]; linarith)
  intro rem
  induction rem with
  | nil =>
    intro Done h_cur _ _ hAll hGood hsp_hi
    have hDone_eq : Done = stringsOfLength nTilde :=
      Finset.Subset.antisymm hGood.1 fun ρ hρ ↦ (hAll ρ hρ).resolve_right List.not_mem_nil
    have hsp_lo : a * δ ≤ spare Done h_cur := by
      have hge : ∑ ρ ∈ Done, (2 : ℝ)⁻¹ ^ nTilde * ε ≤ spare Done h_cur :=
        Finset.sum_le_sum fun ρ hρ ↦
          mul_le_mul_of_nonneg_left (by linarith [hGood.2.2.1 ρ hρ]) (by positivity)
      have hsum : ∑ ρ ∈ Done, (2 : ℝ)⁻¹ ^ nTilde * ε = ε := by
        rw [Finset.sum_const, hDone_eq, card_stringsOfLength, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, ← mul_assoc, two_pow_mul_inv, one_mul]
      linarith
    exact phase2 Done h_cur hGood hsp_lo hsp_hi
  | cons ρ₀ rest ih =>
    intro Done h_cur hnodup hspec hAll hGood hsp_hi
    by_cases hsp_lo : a * δ ≤ spare Done h_cur
    · exact phase2 Done h_cur hGood hsp_lo hsp_hi
    · have hsp_lt : spare Done h_cur < a * δ := lt_of_not_ge hsp_lo
      obtain ⟨hρ₀_len, hρ₀_notD⟩ := hspec ρ₀ List.mem_cons_self
      obtain ⟨hDone_sub, hcur_take, hcur_cond, hcur_mem, hcur_catch, hcur_ne_of, hcur_good⟩ :=
        hGood
      have hDisj : ∀ τ ∈ playedStrings h_cur, ¬ ρ₀ <+: τ := fun τ hτ hp ↦ by
        rw [List.prefix_iff_eq_take, hρ₀_len] at hp
        exact hρ₀_notD (hp ▸ (hcur_take τ hτ).2)
      have hCost_bound : ∀ A : List (List Bool),
          wordListMeasure (nTilde + nHat) A ≤
            wordListMeasure (nTilde + nHat) (playedStrings h_cur) + (2 : ℝ)⁻¹ ^ nTilde * (1 - ε) →
          wordListMeasure (nTilde + nHat) A ≤ 1 - a * δ := fun A hA ↦ by
        have hcur_meas : wordListMeasure (nTilde + nHat) (playedStrings h_cur) ≤
            (Done.card : ℝ) * (2 : ℝ)⁻¹ ^ nTilde * (1 - ε) := by
          rw [wordListMeasure_eq_sum_cond hDone_sub hcur_take]
          calc ∑ ρ ∈ Done, (2 : ℝ)⁻¹ ^ nTilde *
                condWordMeasure (nTilde + nHat) (playedStrings h_cur) ρ
              ≤ ∑ _ρ ∈ Done, (2 : ℝ)⁻¹ ^ nTilde * (1 - ε) :=
                Finset.sum_le_sum fun ρ hρ ↦
                  mul_le_mul_of_nonneg_left (hcur_cond ρ hρ) (by positivity)
            _ = (Done.card : ℝ) * (2 : ℝ)⁻¹ ^ nTilde * (1 - ε) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
        have hcard_le : Done.card + 1 ≤ 2 ^ nTilde := by
          have hc := (Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨mem_stringsOfLength.mpr hρ₀_len, hDone_sub⟩)).trans_eq (card_stringsOfLength nTilde)
          rwa [Finset.card_insert_of_notMem hρ₀_notD] at hc
        have h1mε_nn : 0 ≤ 1 - ε := by
          cases hwin with
          | win _ hc => exact (wordListMeasure_nonneg nHat _).trans hc
          | step _ _ hc _ => exact (wordListMeasure_nonneg nHat _).trans hc
        have hfrac : ((Done.card : ℝ) + 1) * (2 : ℝ)⁻¹ ^ nTilde ≤ 1 :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)).trans_eq
            (two_pow_mul_inv nTilde)
        have hsum_le : (Done.card : ℝ) * (2 : ℝ)⁻¹ ^ nTilde * (1 - ε) +
            (2 : ℝ)⁻¹ ^ nTilde * (1 - ε) ≤ 1 - ε := by
          rw [show (Done.card : ℝ) * (2 : ℝ)⁻¹ ^ nTilde * (1 - ε) +
              (2 : ℝ)⁻¹ ^ nTilde * (1 - ε) =
              (((Done.card : ℝ) + 1) * (2 : ℝ)⁻¹ ^ nTilde) * (1 - ε) by ring]
          exact (mul_le_mul_of_nonneg_right hfrac h1mε_nn).trans_eq (one_mul _)
        linarith
      have hsubgame := canWinFrom_subgame_force_ne hHom hSub hρ₀_len
        (fun _ ⟨hne, _⟩ ↦ hne) h_cur hDisj hCost_bound hwin
      let StepInv (h_s : GameHistory k) : Prop :=
        (∀ τ ∈ playedStrings h_s, τ.length = nTilde + nHat) ∧
        (h_s ≠ [] → ∀ j, h_s.map (fun p ↦ p.2 j) ∈ 𝓜 j) ∧
        (∀ hne : h_s ≠ [], ∀ τ ∈ playedStrings h_s,
          ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ (h_s.getLast hne).2 j τ'))
      refine canWinFrom_bind_invariant (Inv := StepInv)
        ⟨fun τ hτ ↦ (hcur_take τ hτ).1, hcur_mem, hcur_catch⟩
        (fun h' σ' M ⟨hl', _, _⟩ ⟨hσ'len, _⟩ _ ⟨h𝓜, hcatch⟩ ↦
          ⟨fun τ hτ ↦ by
              simp only [playedStrings_append, playedStrings_cons, playedStrings_nil,
                List.mem_append, List.mem_singleton] at hτ
              exact hτ.elim (hl' τ) (fun h ↦ h ▸ hσ'len),
            fun _ j ↦ by simpa [histCoord_def] using h𝓜 j,
            fun hne τ hτ ↦ by
              have hτ' : τ ∈ σ' :: playedStrings h' := by
                simp only [playedStrings_append, playedStrings_cons, playedStrings_nil,
                  List.mem_append, List.mem_singleton] at hτ
                exact hτ.elim (List.mem_cons_of_mem _) (fun h ↦ h ▸ List.mem_cons_self)
              simpa [List.getLast_append_singleton] using hcatch τ hτ'⟩)
        hsubgame ?_
      intro h' ⟨hl', hmem', hcatch'⟩ hw' _
      rcases hw' with ⟨h_sub, rfl, hsub_ne, hsub_pref, hsub_meas, hres⟩
      have hne' : h_cur ++ h_sub ≠ [] := List.append_ne_nil_of_right_ne_nil _ hsub_ne
      have hcond_old : ∀ ρ ∈ Done,
          condWordMeasure (nTilde + nHat) (playedStrings (h_cur ++ h_sub)) ρ =
            condWordMeasure (nTilde + nHat) (playedStrings h_cur) ρ := fun ρ hρ ↦ by
        rw [playedStrings_append]
        refine condWordMeasure_append_of_not_prefix _ fun τ hτ hρτ ↦ ?_
        rw [mem_playedStrings] at hτ; obtain ⟨M', hM'⟩ := hτ
        have hp₁ := List.prefix_iff_eq_take.mp (hsub_pref (τ, M') hM')
        have hp₂ := List.prefix_iff_eq_take.mp hρτ
        rw [hρ₀_len] at hp₁; rw [mem_stringsOfLength.mp (hDone_sub hρ)] at hp₂
        exact hρ₀_notD ((hp₁.trans hp₂.symm) ▸ hρ)
      have hcond_ρ₀ : condWordMeasure (nTilde + nHat) (playedStrings (h_cur ++ h_sub)) ρ₀ =
          (2 : ℝ) ^ nTilde * wordListMeasure (nTilde + nHat) (playedStrings h_sub) := by
        have hfilt_cur : ((playedStrings h_cur).filter fun σ ↦ decide (ρ₀ <+: σ)) = [] :=
          List.filter_eq_nil_iff.mpr fun σ hσ ↦ by simp [hDisj σ hσ]
        have hfilt_sub : ((playedStrings h_sub).filter fun σ ↦ decide (ρ₀ <+: σ)) =
            playedStrings h_sub :=
          List.filter_eq_self.mpr fun σ hσ ↦ by
            rw [mem_playedStrings] at hσ; obtain ⟨M', hM'⟩ := hσ
            simp [hsub_pref (σ, M') hM']
        rw [condWordMeasure_def, hρ₀_len, playedStrings_append, List.filter_append,
          hfilt_cur, List.nil_append, hfilt_sub]
      have hcond_ρ₀_le : condWordMeasure (nTilde + nHat) (playedStrings (h_cur ++ h_sub)) ρ₀ ≤
          1 - ε := by
        rw [hcond_ρ₀]
        exact (mul_le_mul_of_nonneg_left hsub_meas (by positivity)).trans_eq
          (by rw [← mul_assoc, two_pow_mul_inv, one_mul])
      have hsp_next_hi : spare (insert ρ₀ Done) (h_cur ++ h_sub) ≤ 2 * a * δ := by
        dsimp only [spare]; rw [Finset.sum_insert hρ₀_notD]
        rw [show ∑ ρ ∈ Done, (2 : ℝ)⁻¹ ^ nTilde *
              (1 - condWordMeasure (nTilde + nHat) (playedStrings (h_cur ++ h_sub)) ρ) =
            spare Done h_cur from Finset.sum_congr rfl fun ρ hρ ↦ by rw [hcond_old ρ hρ]]
        have hnn := condWordMeasure_nonneg (nTilde + nHat) (playedStrings (h_cur ++ h_sub)) ρ₀
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ nTilde by positivity]
      have hgood_next : GoodDone (insert ρ₀ Done) (h_cur ++ h_sub) := by
        refine ⟨Finset.insert_subset_iff.mpr ⟨mem_stringsOfLength.mpr hρ₀_len, hDone_sub⟩,
          fun τ hτ ↦ ?_, fun ρ hρ ↦ ?_, hmem', hcatch', fun _ ↦ hne', fun ρ hρ _ ↦ ?_⟩
        · refine ⟨hl' τ hτ, ?_⟩
          rw [playedStrings_append, List.mem_append] at hτ
          rcases hτ with hc | hs
          · exact Finset.mem_insert_of_mem (hcur_take τ hc).2
          · rw [mem_playedStrings] at hs; obtain ⟨M', hM'⟩ := hs
            have hp := List.prefix_iff_eq_take.mp (hsub_pref (τ, M') hM')
            rw [hρ₀_len] at hp; exact Finset.mem_insert.mpr (Or.inl hp.symm)
        · rcases Finset.mem_insert.mp hρ with rfl | hρD
          · exact hcond_ρ₀_le
          · rw [hcond_old ρ hρD]; exact hcur_cond ρ hρD
        · rcases Finset.mem_insert.mp hρ with hρeq | hρD
          · rw [hρeq]
            rcases hres with ⟨_, ρ', hρ'_pref, hρ'_norm⟩ | ⟨⟨hne_s, hdyn_s⟩, _⟩
            · exact Or.inl ⟨ρ', hρ'_pref, hρ'_norm⟩
            · right
              have hlast_s : ((shiftHistory ρ₀ h_sub).getLast hne_s).2 =
                  fun j u ↦ ((h_cur ++ h_sub).getLast hne').2 j (ρ₀ ++ u) := by
                funext j u
                simp only [List.getLast_append_of_ne_nil _ hsub_ne, shiftHistory_def]
                rw [List.getLast_map]
              have hcond_s : condWordMeasure (nTilde + nHat) (playedStrings (h_cur ++ h_sub)) ρ₀ =
                  wordListMeasure nHat (playedStrings (shiftHistory ρ₀ h_sub)) := by
                rw [hcond_ρ₀, ← playedStrings_shiftHistory_map ρ₀ hsub_pref, ← hρ₀_len,
                  wordListMeasure_map_append, hρ₀_len, ← mul_assoc, two_pow_mul_inv, one_mul]
              rw [hcond_s]; simpa [hlast_s] using hdyn_s
          · have hne_cur : h_cur ≠ [] := hcur_ne_of ⟨ρ, hρD⟩
            have hnorm_mono : ∀ u : List Bool,
                vecL1Norm (fun j ↦ (h_cur.getLast hne_cur).2 j u) ≤
                  vecL1Norm (fun j ↦ ((h_cur ++ h_sub).getLast hne').2 j u) :=
              fun u ↦ append_vecL1Norm_le_last hsm hnd (hcur_mem hne_cur) (hmem' hne')
                hne_cur hne' u
            rcases hcur_good ρ hρD hne_cur with ⟨ρ', hρ'_pref, hρ'_norm⟩ | hdyn_old
            · exact Or.inl ⟨ρ', hρ'_pref, hρ'_norm.trans (hnorm_mono ρ')⟩
            · right; rw [hcond_old ρ hρD]; linarith [hnorm_mono ρ]
      refine ih (insert ρ₀ Done) (h_cur ++ h_sub) (List.nodup_cons.mp hnodup).2
        (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ ?_) hgood_next hsp_next_hi
      · obtain ⟨hl, hnot⟩ := hspec ρ (List.mem_cons_of_mem _ hρ)
        refine ⟨hl, fun hm ↦ (Finset.mem_insert.mp hm).elim
          (fun hEq ↦ (List.nodup_cons.mp hnodup).1 (hEq ▸ hρ)) hnot⟩
      · rcases hAll ρ hρ with hd | hr
        · exact Or.inl (Finset.mem_insert_of_mem hd)
        · exact (List.mem_cons.mp hr).elim
            (fun h ↦ Or.inl (h ▸ Finset.mem_insert_self _ _)) Or.inr

end Papers.arxiv_2112_14416

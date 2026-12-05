/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linard Hoessly, Carsten Wiuf, Panqiu Xia,
   "On the sum of chemical reactions", arXiv:2105.04353, https://arxiv.org/abs/2105.04353, DOI:
   https://doi.org/10.1017/S0956792522000146. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_04353.Elimination

import Mathlib.Tactic.FinCases

/-!
# Union Elimination Criteria, Sharpness Counterexamples, and Iterated Elimination

Lean 4 formalization under standard Lean axioms of the disjoint-touching union elimination
criterion (Proposition 4.6, lines 633–649), union sharpness counterexamples (lines 631–632 and
727), and iterated elimination of non-interacting species (Proposition 4.10, ``,
lines 694–724) from Section 4 of Linard Hoessly, Carsten Wiuf, and Panqiu Xia,
*"On the sum of chemical reactions"* (`sum_arxiv.tex`).

## Main declarations

* **Disjoint-touching union & sharpness counterexamples**:
  `ReactionNetwork.IsEliminable.union_of_disjoint_touching`,
  `ReactionNetwork.exists_isEliminable_not_isEliminable_union_fast`,
  `ReactionNetwork.exists_disjoint_isEliminable_not_isEliminable_union`.
* **Iterated elimination of non-interacting species**:
  `ReactionNetwork.IsNonInteracting.isEliminable_union`.

## Source correspondence

`sum_arxiv.tex`, Section 4 (lines 631–649 and 694–727):
* Lines 631–649 & 727 (union criterion & sharpness; `IsEliminable.union_of_disjoint_touching`
  generalizes Proposition 4.6 by omitting unneeded `IsReactionNetwork R` and `Disjoint U₁ U₂`):
  `IsEliminable.union_of_disjoint_touching`, `exists_isEliminable_not_isEliminable_union_fast`,
  `exists_disjoint_isEliminable_not_isEliminable_union`.
* `` (lines 694–724; `IsNonInteracting.isEliminable_union` generalizes
  Proposition 4.10 by omitting unneeded `IsReactionNetwork R`):
  `IsNonInteracting.isEliminable_union`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_04353
namespace ReactionNetwork

private lemma mem_nonTouching_of_eq {n : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {U : Set (Fin n)} {r : (Fin n → ℕ) × (Fin n → ℕ)}
    (hr : r ∈ rcl R) (h1 : ∀ u ∈ U, r.1 u = 0) (h2 : ∀ u ∈ U, r.2 u = 0) :
    r ∈ nonTouching (rcl R) U :=
  mem_nonTouching_iff.2 ⟨hr, inter_support_eq_empty_iff.2 h1, inter_support_eq_empty_iff.2 h2⟩

private lemma ne_of_apply_ne {n : ℕ} {x y : Fin n → ℕ} (i : Fin n) (hi : x i ≠ y i) : x ≠ y :=
  fun h ↦ hi (congr_fun h i)

private lemma hasAtMostOneUnitIn_speciesVec {n : ℕ} (U : Set (Fin n)) (a : Fin n) :
    HasAtMostOneUnitIn U (speciesVec a) :=
  ⟨fun i _ ↦ by by_cases h : i = a <;> simp [h],
   fun i _ j _ hij ↦ by
     by_cases hi : i = a <;> by_cases hj : j = a <;> simp_all⟩

private lemma hasAtMostOneUnitIn_zero {n : ℕ} (U : Set (Fin n)) :
    HasAtMostOneUnitIn U (0 : Fin n → ℕ) :=
  ⟨fun _ _ ↦ by simp, fun _ _ _ _ _ ↦ by simp⟩


/-! ### Disjoint-touching union criterion and union sharpness counterexamples -/

section DisjointTouchingAndSharpness

private lemma isEliminable_union_aux {n : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {U₁ U₂ : Set (Fin n)} {F₁ F₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (h₁ : IsEliminable R U₁ F₁) (hF₂ : F₂ ⊆ reactantTouching R U₂)
    (hdisj : Disjoint (reactantTouching R U₁ ∪ productTouching R U₁)
      (reactantTouching R U₂ ∪ productTouching R U₂))
    {r₀ r₁ : (Fin n → ℕ) × (Fin n → ℕ)}
    (hr₀ : r₀ ∈ productTouching R U₁) (hr₁ : r₁ ∈ rcl (F₁ ∪ F₂))
    (hnot : r₀ ⊕ᵣ r₁ ∉ reactantTouching (rcl R) (U₁ ∪ U₂)) :
    ∃ r₂ ∈ rcl (F₁ ∪ F₂), r₀ ⊕ᵣ r₁ ⊕ᵣ r₂ ∈ nonTouching (rcl R) (U₁ ∪ U₂) := by
  have hr₀_non₂ : r₀ ∈ nonTouching R U₂ :=
    mem_nonTouching_iff_notMem.2 ⟨hr₀.1,
      fun h ↦ Set.disjoint_left.1 hdisj (Or.inr hr₀) (Or.inl h),
      fun h ↦ Set.disjoint_left.1 hdisj (Or.inr hr₀) (Or.inr h)⟩
  have hF₁_non₂ : F₁ ⊆ nonTouching R U₂ := fun s hs ↦
    let hs₁ := h₁.1 hs
    mem_nonTouching_iff_notMem.2 ⟨hs₁.1,
      fun h ↦ Set.disjoint_left.1 hdisj (Or.inl hs₁) (Or.inl h),
      fun h ↦ Set.disjoint_left.1 hdisj (Or.inl hs₁) (Or.inr h)⟩
  have hrcl_F₁_non₂ : rcl F₁ ⊆ nonTouching (rcl R) U₂ :=
    (rcl_mono hF₁_non₂).trans (rcl_nonTouching_subset R U₂)
  rcases hr₁ with ⟨rs, hrs, rfl⟩
  have hrsR : ∀ s ∈ rs, s ∈ R := fun s hs ↦
    (hrs s hs).elim (fun h ↦ (h₁.1 h).1) (fun h ↦ (hF₂ h).1)
  have hfull_rcl : r₀ ⊕ᵣ rsumList rs ∈ rcl R :=
    rsum_mem_rcl (mem_rcl_of_mem hr₀.1) (rsumList_mem_rcl_of_mem hrsR)
  have hall_F₁ : ∀ m (hm : m ≤ rs.length) i (hi : i < m),
      (rs[i]'(Nat.lt_of_lt_of_le hi hm)) ∈ F₁ := by
    intro m hm; induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ m ih =>
      have hm_lt : m < rs.length := hm
      have hprev : ∀ i (hi : i < m), (rs[i]'(Nat.lt_trans hi hm_lt)) ∈ F₁ :=
        fun i hi ↦ ih hm_lt.le i hi
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hilt | him
      · exact hprev i hilt
      · suffices hres : rs[m] ∈ F₁ by simpa [him] using hres
        by_contra hm_not
        have hm_F₂ : rs[m] ∈ F₂ :=
          (hrs _ (List.getElem_mem hm_lt)).elim (fun h ↦ absurd h hm_not) id
        obtain ⟨u, huU₂, hpos⟩ := inter_support_nonempty_iff.1 (hF₂ hm_F₂).2
        have htake_F₁ : rsumList (rs.take m) ∈ rcl F₁ := by
          refine rsumList_mem_rcl_of_mem fun s hs ↦ ?_
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs
          rw [List.length_take, Nat.min_eq_left hm_lt.le] at hj
          rw [List.getElem_take]; exact hprev j hj
        have hzk_non₂ : r₀ ⊕ᵣ rsumList (rs.take m) ∈ nonTouching (rcl R) U₂ :=
          isRsumClosed_nonTouching_rcl R U₂
            (nonTouching_mono_left (subset_rcl R) U₂ hr₀_non₂) (hrcl_F₁_non₂ htake_F₁)
        have hzk_snd0 : (r₀ ⊕ᵣ rsumList (rs.take m)).2 u = 0 :=
          inter_support_eq_empty_iff.1 (mem_nonTouching_iff.1 hzk_non₂).2.2 u huU₂
        have hstep : r₀ ⊕ᵣ rsumList (rs.take (m + 1)) =
            (r₀ ⊕ᵣ rsumList (rs.take m)) ⊕ᵣ rs[m] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hm_lt, Option.toList_some,
            rsumList_append, rsumList_singleton, rsum_assoc]
        have hsplit : r₀ ⊕ᵣ rsumList rs =
            (r₀ ⊕ᵣ rsumList (rs.take (m + 1))) ⊕ᵣ rsumList (rs.drop (m + 1)) := by
          conv_lhs => rw [← List.take_append_drop (m + 1) rs, rsumList_append, ← rsum_assoc]
        have hpos_full : 0 < (r₀ ⊕ᵣ rsumList rs).1 u := by
          have h1 : 0 < ((r₀ ⊕ᵣ rsumList (rs.take m)) ⊕ᵣ rs[m]).1 u := by
            rw [rsum_fst_apply, hzk_snd0]; omega
          rw [← hstep] at h1; exact lt_of_lt_of_le h1 (hsplit ▸ fst_le_rsum_fst _ _ u)
        exact hnot ⟨hfull_rcl, u, Or.inr huU₂, hpos_full.ne'⟩
  have hr₁_F₁ : rsumList rs ∈ rcl F₁ := rsumList_mem_rcl_of_mem fun s hs ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs; exact hall_F₁ rs.length le_rfl i hi
  have hnot₁ : r₀ ⊕ᵣ rsumList rs ∉ reactantTouching (rcl R) U₁ := fun h ↦
    hnot (reactantTouching_mono_right (rcl R) Set.subset_union_left h)
  obtain ⟨r₂, hr₂_F₁, hr₂_non₁⟩ := h₁.2 r₀ hr₀ (rsumList rs) hr₁_F₁ hnot₁
  refine ⟨r₂, rcl_mono Set.subset_union_left hr₂_F₁, ?_⟩
  rw [nonTouching_union]
  exact ⟨hr₂_non₁, isRsumClosed_nonTouching_rcl R U₂
    (isRsumClosed_nonTouching_rcl R U₂ (nonTouching_mono_left (subset_rcl R) U₂ hr₀_non₂)
      (hrcl_F₁_non₂ hr₁_F₁))
    (hrcl_F₁_non₂ hr₂_F₁)⟩

/-- Union criterion for disjoint touching reaction sets: if `U₁` is eliminable wrt `F₁`, `U₂` is
eliminable wrt `F₂`, and `(R_{U₁} ∪ R'_{U₁})` is disjoint from `(R_{U₂} ∪ R'_{U₂})`, then
`U₁ ∪ U₂` is eliminable wrt `F₁ ∪ F₂`. -/
theorem IsEliminable.union_of_disjoint_touching {n : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {U₁ U₂ : Set (Fin n)} {F₁ F₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (h₁ : IsEliminable R U₁ F₁) (h₂ : IsEliminable R U₂ F₂)
    (hdisj : Disjoint (reactantTouching R U₁ ∪ productTouching R U₁)
      (reactantTouching R U₂ ∪ productTouching R U₂)) :
    IsEliminable R (U₁ ∪ U₂) (F₁ ∪ F₂) := by
  refine ⟨?_, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  · rw [reactantTouching_union]
    exact Set.union_subset (h₁.1.trans Set.subset_union_left) (h₂.1.trans Set.subset_union_right)
  · rw [productTouching_union] at hr₀
    rcases hr₀ with hr₀₁ | hr₀₂
    · exact isEliminable_union_aux h₁ h₂.1 hdisj hr₀₁ hr₁ hnot
    · rw [Set.union_comm F₁ F₂] at hr₁
      rw [Set.union_comm U₁ U₂] at hnot ⊢
      rw [Set.union_comm F₁ F₂]
      exact isEliminable_union_aux h₂ h₁.1 hdisj.symm hr₀₂ hr₁ hnot

private lemma unionFast_not_isEliminable :
    let s : Fin 4 → ℕ := speciesVec 0
    let u₁ : Fin 4 → ℕ := speciesVec 1
    let u₂ : Fin 4 → ℕ := speciesVec 2
    let u₃ : Fin 4 → ℕ := speciesVec 3
    let R : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := {(s, u₁), (u₁, u₂), (u₂, 0), (u₁, 0), (u₂, u₃)}
    let U : Set (Fin 4) := {1, 2, 3}
    let F₁ : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := {(u₁, u₂), (u₂, 0)}
    let F₂ : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := {(u₁, 0), (u₂, u₃)}
    ¬ IsEliminable R U (F₁ ∪ F₂) := by
  intro s u₁ u₂ u₃ R U F₁ F₂ helim
  have hni : IsNonInteracting R U := fun r hr ↦ by
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hasAtMostOneUnitIn_speciesVec U 0, hasAtMostOneUnitIn_speciesVec U 1⟩
    · exact ⟨hasAtMostOneUnitIn_speciesVec U 1, hasAtMostOneUnitIn_speciesVec U 2⟩
    · exact ⟨hasAtMostOneUnitIn_speciesVec U 2, hasAtMostOneUnitIn_zero U⟩
    · exact ⟨hasAtMostOneUnitIn_speciesVec U 1, hasAtMostOneUnitIn_zero U⟩
    · exact ⟨hasAtMostOneUnitIn_speciesVec U 2, hasAtMostOneUnitIn_speciesVec U 3⟩
  have hsu₁ : (s, u₁) ∈ productTouching R U := ⟨Or.inl rfl, 1, Or.inl rfl, by simp [u₁]⟩
  have hF₁_sub : F₁ ⊆ reactantTouching R U := by
    rintro r (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), 1, Or.inl rfl, by simp [u₁]⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), 2, Or.inr (Or.inl rfl), by simp [u₂]⟩
  have hF₂_sub : F₂ ⊆ reactantTouching R U := by
    rintro r (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), 1, Or.inl rfl, by simp [u₁]⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), 2, Or.inr (Or.inl rfl), by simp [u₂]⟩
  let r₁ : (Fin 4 → ℕ) × (Fin 4 → ℕ) := (u₁, u₂) ⊕ᵣ (u₂, u₃)
  have hr₁_mem : r₁ ∈ rcl (F₁ ∪ F₂) :=
    rsum_mem_rcl (mem_rcl_of_mem (Or.inl (Or.inl rfl))) (mem_rcl_of_mem (Or.inr (Or.inr rfl)))
  have hsum₁ : (s, u₁) ⊕ᵣ r₁ = (s, u₃) := by
    dsimp [r₁]; ext i <;> fin_cases i <;> simp [s, u₁, u₂, u₃]
  have hnot : (s, u₁) ⊕ᵣ r₁ ∉ reactantTouching (rcl R) U := by
    rw [hsum₁]; rintro ⟨_, i, hi, hpos⟩; rcases hi with rfl | rfl | rfl <;> simp [s] at hpos
  obtain ⟨_, ⟨rs, hrs, rfl⟩, hnon⟩ := helim.2 (s, u₁) hsu₁ r₁ hr₁_mem hnot
  have hfull_eq : ((s, u₁) ⊕ᵣ r₁) ⊕ᵣ rsumList rs =
      (s, u₁) ⊕ᵣ rsumList ([(u₁, u₂), (u₂, u₃)] ++ rs) := by
    dsimp [r₁]; rw [rsum_assoc (s, u₁), rsum_assoc (u₁, u₂)]
  rw [hfull_eq] at hnon
  have hrs_react : ∀ w ∈ ([(u₁, u₂), (u₂, u₃)] ++ rs), w ∈ reactantTouching R U := fun w hw ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | hw
    · exact hF₁_sub (Or.inl rfl)
    · exact hF₂_sub (Or.inr rfl)
    · exact (hrs w hw).elim (fun h ↦ hF₁_sub h) (fun h ↦ hF₂_sub h)
  obtain ⟨_, hchain, _, _⟩ := hni.mem_diff_and_support_chain_of_notMem_reactantTouching
    hsu₁ hrs_react (mem_nonTouching_iff_notMem.1 hnon).2.1
  cases rs with
  | nil =>
    have hsnd := (mem_nonTouching_iff.1 hnon).2.2
    rw [← hfull_eq, rsumList_nil, rsum_zero, hsum₁, inter_support_eq_empty_iff] at hsnd
    exact absurd (hsnd 3 (Or.inr (Or.inr rfl))) (by simp [u₃])
  | cons a tail =>
    have ha3 : (3 : Fin 4) ∈ U ∩ Function.support a.1 :=
      (hchain 2 (by simp)).1 ▸ (⟨Or.inr (Or.inr rfl), by simp [u₃]⟩ :
        (3 : Fin 4) ∈ U ∩ Function.support u₃)
    rcases hrs a List.mem_cons_self with (rfl | rfl) | (rfl | rfl) <;> simp [u₁, u₂] at ha3

/-- Sharpness of union over fast subsets: there exist a reaction network `R`, species set `U`,
and fast subsets `F₁, F₂ ⊆ R_U` such that `U` is eliminable wrt `F₁` and `F₂` individually, but
not wrt `F₁ ∪ F₂`. -/
theorem exists_isEliminable_not_isEliminable_union_fast :
    ∃ (R : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ))) (U : Set (Fin 4))
      (F₁ F₂ : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ))),
      IsReactionNetwork R ∧ IsEliminable R U F₁ ∧ IsEliminable R U F₂ ∧
        ¬ IsEliminable R U (F₁ ∪ F₂) := by
  let s : Fin 4 → ℕ := speciesVec 0
  let u₁ : Fin 4 → ℕ := speciesVec 1
  let u₂ : Fin 4 → ℕ := speciesVec 2
  let u₃ : Fin 4 → ℕ := speciesVec 3
  let R : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := {(s, u₁), (u₁, u₂), (u₂, 0), (u₁, 0), (u₂, u₃)}
  let U : Set (Fin 4) := {1, 2, 3}
  let F₁ : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := {(u₁, u₂), (u₂, 0)}
  let F₂ : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ)) := {(u₁, 0), (u₂, u₃)}
  have hR : IsReactionNetwork R := by
    rw [isReactionNetwork_iff_forall_ne]
    rintro r (rfl | rfl | rfl | rfl | rfl)
    · exact ne_of_apply_ne 0 (by simp [s, u₁])
    · exact ne_of_apply_ne 1 (by simp [u₁, u₂])
    · exact ne_of_apply_ne 2 (by simp [u₂])
    · exact ne_of_apply_ne 1 (by simp [u₁])
    · exact ne_of_apply_ne 2 (by simp [u₂, u₃])
  have hni : IsNonInteracting R U := fun r hr ↦ by
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hasAtMostOneUnitIn_speciesVec U 0, hasAtMostOneUnitIn_speciesVec U 1⟩
    · exact ⟨hasAtMostOneUnitIn_speciesVec U 1, hasAtMostOneUnitIn_speciesVec U 2⟩
    · exact ⟨hasAtMostOneUnitIn_speciesVec U 2, hasAtMostOneUnitIn_zero U⟩
    · exact ⟨hasAtMostOneUnitIn_speciesVec U 1, hasAtMostOneUnitIn_zero U⟩
    · exact ⟨hasAtMostOneUnitIn_speciesVec U 2, hasAtMostOneUnitIn_speciesVec U 3⟩
  have hprod_diff : ∀ {r₀}, r₀ ∈ productTouching R U \ reactantTouching R U → r₀ = (s, u₁) := by
    rintro r₀ ⟨⟨rfl | rfl | rfl | rfl | rfl, hp⟩, hnot⟩
    · rfl
    · exact False.elim (hnot ⟨Or.inr (Or.inl rfl), 1, Or.inl rfl, by simp [u₁]⟩)
    · obtain ⟨_, _, hpos⟩ := inter_support_nonempty_iff.1 hp; simp at hpos
    · obtain ⟨_, _, hpos⟩ := inter_support_nonempty_iff.1 hp; simp at hpos
    · exact False.elim (hnot ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))),
        2, Or.inr (Or.inl rfl), by simp [u₂]⟩)
  have hsu₁ : (s, u₁) ∈ productTouching R U := ⟨Or.inl rfl, 1, Or.inl rfl, by simp [u₁]⟩
  have hF₁_sub : F₁ ⊆ reactantTouching R U := by
    rintro r (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), 1, Or.inl rfl, by simp [u₁]⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), 2, Or.inr (Or.inl rfl), by simp [u₂]⟩
  have hF₂_sub : F₂ ⊆ reactantTouching R U := by
    rintro r (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), 1, Or.inl rfl, by simp [u₁]⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), 2, Or.inr (Or.inl rfl), by simp [u₂]⟩
  have hS0_non : (s, (0 : Fin 4 → ℕ)) ∈ nonTouching (rcl R) U := by
    have hsum : (s, u₁) ⊕ᵣ (u₁, (0 : Fin 4 → ℕ)) = (s, 0) := by
      ext i <;> fin_cases i <;> simp [s, u₁]
    exact mem_nonTouching_of_eq (hsum ▸ rsum_mem_rcl (mem_rcl_of_mem (Or.inl rfl))
        (mem_rcl_of_mem (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (fun i hi ↦ by rcases hi with rfl | rfl | rfl <;> simp [s]) (fun _ _ ↦ rfl)
  refine ⟨R, U, F₁, F₂, hR, ?_, ?_, unionFast_not_isEliminable⟩
  · rw [isEliminable_iff_or_exists]; refine ⟨hF₁_sub, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
    have hr₀_eq := hprod_diff hr₀; subst hr₀_eq; rcases hr₁ with ⟨rs, hrs, rfl⟩
    obtain ⟨_, hchain, _, _⟩ := hni.mem_diff_and_support_chain_of_notMem_reactantTouching
      hsu₁ (fun w hw ↦ hF₁_sub (hrs w hw)) hnot
    cases rs with
    | nil =>
      refine Or.inr ⟨(u₁, u₂) ⊕ᵣ (u₂, 0),
        rsum_mem_rcl (mem_rcl_of_mem (Or.inl rfl)) (mem_rcl_of_mem (Or.inr rfl)), ?_⟩
      have hsum : ((s, u₁) ⊕ᵣ rsumList []) ⊕ᵣ ((u₁, u₂) ⊕ᵣ (u₂, 0)) = (s, 0) := by
        ext i <;> fin_cases i <;> simp [s, u₁, u₂]
      exact hsum ▸ hS0_non
    | cons a tail =>
      have ha1 : (1 : Fin 4) ∈ U ∩ Function.support a.1 :=
        (hchain 0 (by simp)).1 ▸ (⟨Or.inl rfl, by simp [u₁]⟩ :
          (1 : Fin 4) ∈ U ∩ Function.support u₁)
      rcases hrs a List.mem_cons_self with rfl | rfl
      · cases tail with
        | nil =>
          refine Or.inr ⟨(u₂, 0), mem_rcl_of_mem (Or.inr rfl), ?_⟩
          have hsum : ((s, u₁) ⊕ᵣ rsumList [(u₁, u₂)]) ⊕ᵣ (u₂, 0) = (s, 0) := by
            ext i <;> fin_cases i <;> simp [s, u₁, u₂]
          exact hsum ▸ hS0_non
        | cons b rest =>
          have hb2 : (2 : Fin 4) ∈ U ∩ Function.support b.1 :=
            (hchain 1 (by simp)).1 ▸ (⟨Or.inr (Or.inl rfl), by simp [u₂]⟩ :
              (2 : Fin 4) ∈ U ∩ Function.support u₂)
          rcases hrs b (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
          · simp [u₁] at hb2
          · cases rest with
            | nil =>
              have hsum : (s, u₁) ⊕ᵣ rsumList [(u₁, u₂), (u₂, 0)] = (s, 0) := by
                ext i <;> fin_cases i <;> simp [s, u₁, u₂]
              exact Or.inl (hsum ▸ hS0_non)
            | cons c rest' =>
              exfalso
              obtain ⟨i, hi, hpos⟩ := inter_support_nonempty_iff.1
                (hF₁_sub (hrs c (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))).2
              have hi' : i ∈ U ∩ Function.support c.1 := ⟨hi, hpos.ne'⟩
              have hc := (hchain 2 (by simp)).1
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc
              rw [hc] at hi'; simp at hi'
      · simp [u₂] at ha1
  · rw [isEliminable_iff_or_exists]; refine ⟨hF₂_sub, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
    have hr₀_eq := hprod_diff hr₀; subst hr₀_eq; rcases hr₁ with ⟨rs, hrs, rfl⟩
    obtain ⟨_, hchain, _, _⟩ := hni.mem_diff_and_support_chain_of_notMem_reactantTouching
      hsu₁ (fun w hw ↦ hF₂_sub (hrs w hw)) hnot
    cases rs with
    | nil =>
      refine Or.inr ⟨(u₁, 0), mem_rcl_of_mem (Or.inl rfl), ?_⟩
      have hsum : ((s, u₁) ⊕ᵣ rsumList []) ⊕ᵣ (u₁, 0) = (s, 0) := by
        ext i <;> fin_cases i <;> simp [s, u₁]
      exact hsum ▸ hS0_non
    | cons a tail =>
      have ha1 : (1 : Fin 4) ∈ U ∩ Function.support a.1 :=
        (hchain 0 (by simp)).1 ▸ (⟨Or.inl rfl, by simp [u₁]⟩ :
          (1 : Fin 4) ∈ U ∩ Function.support u₁)
      rcases hrs a List.mem_cons_self with rfl | rfl
      · cases tail with
        | nil =>
          have hsum : (s, u₁) ⊕ᵣ rsumList [(u₁, 0)] = (s, 0) := by
            ext i <;> fin_cases i <;> simp [s, u₁]
          exact Or.inl (hsum ▸ hS0_non)
        | cons b rest =>
          exfalso
          obtain ⟨i, hi, hpos⟩ := inter_support_nonempty_iff.1
            (hF₂_sub (hrs b (List.mem_cons_of_mem _ List.mem_cons_self))).2
          have hi' : i ∈ U ∩ Function.support b.1 := ⟨hi, hpos.ne'⟩
          have hc := (hchain 1 (by simp)).1
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc
          rw [hc] at hi'; simp at hi'
      · simp [u₂] at ha1

/-- Sharpness of disjoint union without iterated-elimination hypothesis: on `Fin 3`,
`R = {S₀ → U₁, U₁ ⇌ U₂}` has `U₁ = {1}` and `U₂ = {2}` intermediate, disjoint, and individually
eliminable wrt `R_{U₁}` and `R_{U₂}`, yet `U₁ ∪ U₂` is not eliminable wrt `R_{U₁ ∪ U₂}`. -/
theorem exists_disjoint_isEliminable_not_isEliminable_union :
    ∃ (R : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) (U₁ U₂ : Set (Fin 3)),
      IsReactionNetwork R ∧ IsIntermediate R (U₁ ∪ U₂) ∧ Disjoint U₁ U₂ ∧
        IsEliminable R U₁ (reactantTouching R U₁) ∧
        IsEliminable R U₂ (reactantTouching R U₂) ∧
        ¬ IsEliminable R (U₁ ∪ U₂) (reactantTouching R (U₁ ∪ U₂)) := by
  let s : Fin 3 → ℕ := speciesVec 0
  let u₁ : Fin 3 → ℕ := speciesVec 1
  let u₂ : Fin 3 → ℕ := speciesVec 2
  let R : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ)) := {(s, u₁), (u₁, u₂), (u₂, u₁)}
  let U₁ : Set (Fin 3) := {1}
  let U₂ : Set (Fin 3) := {2}
  have hR : IsReactionNetwork R := by
    rw [isReactionNetwork_iff_forall_ne]
    rintro r (rfl | rfl | rfl)
    · exact ne_of_apply_ne 0 (by simp [s, u₁])
    · exact ne_of_apply_ne 1 (by simp [u₁, u₂])
    · exact ne_of_apply_ne 1 (by simp [u₁, u₂])
  have hint : IsIntermediate R (U₁ ∪ U₂) := by
    refine ⟨fun r hr ↦ ?_, fun r hr i _ ↦ ?_⟩
    · rcases hr with rfl | rfl | rfl
      · exact ⟨hasAtMostOneUnitIn_speciesVec _ 0, hasAtMostOneUnitIn_speciesVec _ 1⟩
      · exact ⟨hasAtMostOneUnitIn_speciesVec _ 1, hasAtMostOneUnitIn_speciesVec _ 2⟩
      · exact ⟨hasAtMostOneUnitIn_speciesVec _ 2, hasAtMostOneUnitIn_speciesVec _ 1⟩
    · rcases hr with rfl | rfl | rfl <;> fin_cases i <;> simp [s, u₁, u₂]
  have hdisj : Disjoint U₁ U₂ := Set.disjoint_singleton.2 (by decide)
  have hni₁ : IsNonInteracting R U₁ := hint.1.mono_right Set.subset_union_left
  have hni₂ : IsNonInteracting R U₂ := hint.1.mono_right Set.subset_union_right
  refine ⟨R, U₁, U₂, hR, hint, hdisj, ?_, ?_, ?_⟩
  · rw [isEliminable_iff_or_exists]; refine ⟨Set.Subset.rfl, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
    have hr₀_eq : r₀ = (s, u₁) ∨ r₀ = (u₂, u₁) := by
      rcases hr₀ with ⟨⟨rfl | rfl | rfl, _⟩, hnot_in⟩
      · exact Or.inl rfl
      · exact False.elim (hnot_in ⟨Or.inr (Or.inl rfl), 1, rfl, by simp [u₁]⟩)
      · exact Or.inr rfl
    rcases hr₁ with ⟨rs, hrs, rfl⟩
    have hrs_eq : ∀ w ∈ rs, w = (u₁, u₂) := fun w hw ↦ by
      rcases hrs w hw with ⟨rfl | rfl | rfl, i, hi, hpos⟩
      · rw [Set.mem_singleton_iff.1 hi] at hpos; simp [s] at hpos
      · rfl
      · rw [Set.mem_singleton_iff.1 hi] at hpos; simp [u₂] at hpos
    cases rs with
    | nil =>
      refine Or.inr ⟨(u₁, u₂), mem_rcl_of_mem ⟨Or.inr (Or.inl rfl), 1, rfl, by simp [u₁]⟩, ?_⟩
      rcases hr₀_eq with rfl | rfl <;>
        exact mem_nonTouching_of_eq (rsum_mem_rcl (mem_rcl_of_mem (by simp [R]))
          (mem_rcl_of_mem (by simp [R])))
          (fun i hi ↦ by rw [Set.mem_singleton_iff.1 hi]; simp [s, u₁, u₂])
          (fun i hi ↦ by rw [Set.mem_singleton_iff.1 hi]; simp [s, u₁, u₂])
    | cons a tail =>
      have ha := hrs_eq a List.mem_cons_self; subst ha
      cases tail with
      | nil =>
        refine Or.inl (mem_nonTouching_of_eq (rsum_mem_rcl (mem_rcl_of_mem (by
            rcases hr₀_eq with rfl | rfl <;> simp [R]))
            (rsumList_mem_rcl_of_mem fun w hw ↦ (hrs w hw).1))
          (fun i hi ↦ by rcases hr₀_eq with rfl | rfl <;>
            rw [Set.mem_singleton_iff.1 hi] <;> simp [s, u₁, u₂])
          (fun i hi ↦ by rcases hr₀_eq with rfl | rfl <;>
            rw [Set.mem_singleton_iff.1 hi] <;> simp [s, u₁, u₂]))
      | cons b rest =>
        have hb := hrs_eq b (List.mem_cons_of_mem _ List.mem_cons_self); subst hb; exfalso
        obtain ⟨_, hchain, _, _⟩ := hni₁.mem_diff_and_support_chain_of_notMem_reactantTouching
          hr₀.1 hrs hnot
        have h1 : (1 : Fin 3) ∈ U₁ ∩ Function.support (u₁ : Fin 3 → ℕ) := ⟨rfl, by simp [u₁]⟩
        have hc := (hchain 1 (by simp)).1
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc
        rw [hc] at h1; simp [u₂, U₁] at h1
  · rw [isEliminable_iff_or_exists]; refine ⟨Set.Subset.rfl, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
    have hr₀_eq : r₀ = (u₁, u₂) := by
      rcases hr₀ with ⟨⟨rfl | rfl | rfl, hp⟩, hnot_in⟩
      · obtain ⟨i, hi, hpos⟩ := inter_support_nonempty_iff.1 hp
        rw [Set.mem_singleton_iff.1 hi] at hpos; simp [u₁] at hpos
      · rfl
      · exact False.elim (hnot_in ⟨Or.inr (Or.inr rfl), 2, rfl, by simp [u₂]⟩)
    subst hr₀_eq; rcases hr₁ with ⟨rs, hrs, rfl⟩
    have hrs_eq : ∀ w ∈ rs, w = (u₂, u₁) := fun w hw ↦ by
      rcases hrs w hw with ⟨rfl | rfl | rfl, i, hi, hpos⟩
      · rw [Set.mem_singleton_iff.1 hi] at hpos; simp [s] at hpos
      · rw [Set.mem_singleton_iff.1 hi] at hpos; simp [u₁] at hpos
      · rfl
    cases rs with
    | nil =>
      refine Or.inr ⟨(u₂, u₁), mem_rcl_of_mem ⟨Or.inr (Or.inr rfl), 2, rfl, by simp [u₂]⟩,
        mem_nonTouching_of_eq (rsum_mem_rcl (mem_rcl_of_mem (by simp [R]))
            (mem_rcl_of_mem (by simp [R])))
          (fun i hi ↦ by rw [Set.mem_singleton_iff.1 hi]; simp [u₁, u₂])
          (fun i hi ↦ by rw [Set.mem_singleton_iff.1 hi]; simp [u₁, u₂])⟩
    | cons a tail =>
      have ha := hrs_eq a List.mem_cons_self; subst ha
      cases tail with
      | nil =>
        exact Or.inl (mem_nonTouching_of_eq (rsum_mem_rcl (mem_rcl_of_mem (by simp [R]))
            (mem_rcl_of_mem (by simp [R])))
          (fun i hi ↦ by rw [Set.mem_singleton_iff.1 hi]; simp [u₁, u₂])
          (fun i hi ↦ by rw [Set.mem_singleton_iff.1 hi]; simp [u₁, u₂]))
      | cons b rest =>
        have hb := hrs_eq b (List.mem_cons_of_mem _ List.mem_cons_self); subst hb; exfalso
        have hr₀_p : (u₁, u₂) ∈ productTouching R U₂ := ⟨Or.inr (Or.inl rfl), 2, rfl, by simp [u₂]⟩
        obtain ⟨_, hchain, _, _⟩ := hni₂.mem_diff_and_support_chain_of_notMem_reactantTouching
          hr₀_p hrs hnot
        have h2 : (2 : Fin 3) ∈ U₂ ∩ Function.support (u₂ : Fin 3 → ℕ) := ⟨rfl, by simp [u₂]⟩
        have hc := (hchain 1 (by simp)).1
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc
        rw [hc] at h2; simp [u₁, U₂] at h2
  · intro helim
    have hsu₁ : (s, u₁) ∈ productTouching R (U₁ ∪ U₂) :=
      ⟨Or.inl rfl, 1, Or.inl rfl, by simp [u₁]⟩
    have hnot : (s, u₁) ⊕ᵣ (0, 0) ∉ reactantTouching (rcl R) (U₁ ∪ U₂) := by
      rintro ⟨_, i, hi, hpos⟩
      rcases hi with hi | hi <;> (rw [Set.mem_singleton_iff.1 hi] at hpos; simp [s] at hpos)
    obtain ⟨_, ⟨rs, hrs, rfl⟩, hnon⟩ := helim.2 (s, u₁) hsu₁ (0, 0) (zero_mem_rcl _) hnot
    rw [rsum_zero] at hnon
    obtain ⟨_, hlast, _⟩ :=
      getLast_and_drop_mem_reactantTouching_diff_of_mem_nonTouching hsu₁ hrs hnon
    rcases hlast.1 with ⟨hmem | hmem | hmem, i, hi, hpos⟩
    · rw [hmem] at hpos; rcases hi with hi | hi <;> simp [s, Set.mem_singleton_iff.1 hi] at hpos
    · exact hlast.2 (hmem ▸ ⟨Or.inr (Or.inl rfl), 2, Or.inr rfl, by simp [u₂]⟩)
    · exact hlast.2 (hmem ▸ ⟨Or.inr (Or.inr rfl), 1, Or.inl rfl, by simp [u₁]⟩)

end DisjointTouchingAndSharpness

/-! ### Iterated elimination of non-interacting species -/

section NonInteractingIteratedElimination

private lemma list_split_while {α : Type*} (p : α → Bool) (xs : List α) :
    ∃ mid post, xs = mid ++ post ∧ (∀ x ∈ mid, p x = true) ∧
      (post = [] ∨ ∃ s tail, post = s :: tail ∧ p s = false) := by
  induction xs with
  | nil => exact ⟨[], [], rfl, by simp, Or.inl rfl⟩
  | cons a rest ih =>
    by_cases ha : p a = true
    · obtain ⟨mid, post, hsplit, hmid, hpost⟩ := ih
      refine ⟨a :: mid, post, by simp [hsplit], fun x hx ↦ ?_, hpost⟩
      exact (List.mem_cons.1 hx).elim (· ▸ ha) (hmid x)
    · refine ⟨[], a :: rest, rfl, by simp, Or.inr ⟨a, rest, rfl, ?_⟩⟩
      cases h : p a <;> simp_all

private lemma list_split_last_not {α : Type*} (p : α → Bool) (xs : List α) :
    (∀ x ∈ xs, p x = true) ∨
      ∃ pre s suf, xs = pre ++ s :: suf ∧ p s = false ∧ ∀ t ∈ suf, p t = true := by
  induction xs using List.reverseRecOn with
  | nil => exact Or.inl (by simp)
  | append_singleton init a ih =>
    by_cases ha : p a = true
    · rcases ih with hall | ⟨pre, s, suf, hsplit, hs, hsuf⟩
      · refine Or.inl fun x hx ↦ ?_
        exact (List.mem_append.1 hx).elim (hall x) (fun h ↦ List.mem_singleton.1 h ▸ ha)
      · refine Or.inr ⟨pre, s, suf ++ [a], by simp [hsplit], hs, fun t ht ↦ ?_⟩
        exact (List.mem_append.1 ht).elim (hsuf t) (fun h ↦ List.mem_singleton.1 h ▸ ha)
    · refine Or.inr ⟨init, a, [], by simp, ?_, by simp⟩; cases h : p a <;> simp_all

private lemma rsum_eq_on_U_of_fst_zero_of_snd_eq {n : ℕ} {U : Set (Fin n)}
    {z₁ z₂ : (Fin n → ℕ) × (Fin n → ℕ)}
    (h1₁ : U ∩ Function.support z₁.1 = ∅) (h1₂ : U ∩ Function.support z₂.1 = ∅)
    (h2eq : ∀ u ∈ U, z₁.2 u = z₂.2 u) (r₂ : (Fin n → ℕ) × (Fin n → ℕ)) :
    ∀ u ∈ U, (z₁ ⊕ᵣ r₂).1 u = (z₂ ⊕ᵣ r₂).1 u ∧ (z₁ ⊕ᵣ r₂).2 u = (z₂ ⊕ᵣ r₂).2 u := by
  intro u hu
  rw [rsum_fst_apply, rsum_fst_apply, rsum_snd_apply, rsum_snd_apply,
    inter_support_eq_empty_iff.1 h1₁ u hu, inter_support_eq_empty_iff.1 h1₂ u hu, h2eq u hu]
  exact ⟨rfl, rfl⟩

private lemma mem_nonTouching_rcl_iff_of_U_eq {n : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {U : Set (Fin n)} {z₁ z₂ : (Fin n → ℕ) × (Fin n → ℕ)}
    (hz₁ : z₁ ∈ rcl R) (hz₂ : z₂ ∈ rcl R)
    (h1₁ : U ∩ Function.support z₁.1 = ∅) (h1₂ : U ∩ Function.support z₂.1 = ∅)
    (h2eq : ∀ u ∈ U, z₁.2 u = z₂.2 u)
    {r₂ : (Fin n → ℕ) × (Fin n → ℕ)} (hr₂ : r₂ ∈ rcl R) :
    z₁ ⊕ᵣ r₂ ∈ nonTouching (rcl R) U ↔ z₂ ⊕ᵣ r₂ ∈ nonTouching (rcl R) U := by
  have heq := rsum_eq_on_U_of_fst_zero_of_snd_eq h1₁ h1₂ h2eq r₂
  simp only [mem_nonTouching_iff, rsum_mem_rcl hz₁ hr₂, rsum_mem_rcl hz₂ hr₂, true_and,
    inter_support_eq_empty_iff]
  exact and_congr (forall₂_congr fun u hu ↦ by rw [(heq u hu).1])
    (forall₂_congr fun u hu ↦ by rw [(heq u hu).2])

private lemma inter_support_U₁_eq_empty_of_inter_support_U₂_nonempty {n : ℕ}
    {U₁ U₂ : Set (Fin n)} {x : Fin n → ℕ} (hdisj : Disjoint U₁ U₂)
    (hunit : HasAtMostOneUnitIn (U₁ ∪ U₂) x) (hne : (U₂ ∩ Function.support x).Nonempty) :
    U₁ ∩ Function.support x = ∅ := by
  rw [inter_support_eq_empty_iff]
  obtain ⟨u₂, hu₂, hpos⟩ := inter_support_nonempty_iff.1 hne
  intro u₁ hu₁; by_contra hne0
  have h1 := hunit.1 u₁ (Or.inl hu₁); have h2 := hunit.1 u₂ (Or.inr hu₂)
  have hsum := hunit.2 u₁ (Or.inl hu₁) u₂ (Or.inr hu₂)
    (fun h ↦ Set.disjoint_left.1 hdisj hu₁ (h ▸ hu₂))
  have : 0 < x u₁ := Nat.pos_of_ne_zero hne0; omega

private lemma nonInteracting_mem_U₂_and_U₁_fst0 {n : ℕ}
    {R F₁ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U₁ U₂ : Set (Fin n)}
    (hdisj : Disjoint U₁ U₂) (hni : IsNonInteracting R (U₁ ∪ U₂))
    {s : (Fin n → ℕ) × (Fin n → ℕ)} (hs : s ∈ F₁ ∪ reactantTouching R U₂) (hs_not : s ∉ F₁) :
    s ∈ reactantTouching R U₂ ∧ U₁ ∩ Function.support s.1 = ∅ :=
  have hs₂ : s ∈ reactantTouching R U₂ := hs.elim (fun h ↦ absurd h hs_not) id
  ⟨hs₂, inter_support_U₁_eq_empty_of_inter_support_U₂_nonempty hdisj (hni s hs₂.1).1 hs₂.2⟩

private lemma inter_support_U₂_fst_eq_empty_of_mem_rcl_F₁ {n : ℕ}
    {R F₁ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U₁ U₂ : Set (Fin n)}
    (hdisj : Disjoint U₁ U₂) (hni : IsNonInteracting R (U₁ ∪ U₂))
    (hF₁ : F₁ ⊆ reactantTouching R U₁) {w : (Fin n → ℕ) × (Fin n → ℕ)} (hw : w ∈ rcl F₁) :
    U₂ ∩ Function.support w.1 = ∅ := by
  rcases hw with ⟨ws, hws, rfl⟩
  refine inter_support_rsumList_fst_eq_empty fun s hs ↦ ?_
  have hs₁ := hF₁ (hws s hs)
  exact inter_support_U₁_eq_empty_of_inter_support_U₂_nonempty hdisj.symm
    (by simpa [Set.union_comm] using (hni s hs₁.1).1) hs₁.2

private lemma nonTouching_rcl_reducedRN_subset_nonTouching_union {n : ℕ}
    {R F₁ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U₁ U₂ : Set (Fin n)}
    {w : (Fin n → ℕ) × (Fin n → ℕ)}
    (hw : w ∈ nonTouching (rcl (reducedRN R U₁ F₁)) U₂) :
    w ∈ nonTouching (rcl R) (U₁ ∪ U₂) := by
  rw [nonTouching_union]
  have hw_rcl := mem_nonTouching_iff.1 hw
  have hsub := rcl_reducedRN_subset_nonTouching_rcl R U₁ F₁ hw_rcl.1
  exact ⟨hsub, mem_nonTouching_iff.2 ⟨hsub.1, hw_rcl.2.1, hw_rcl.2.2⟩⟩

private lemma contracted_U₂_mem_rcl_union {n : ℕ}
    {R F₁ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U₁ U₂ : Set (Fin n)}
    (hdisj : Disjoint U₁ U₂) (hni : IsNonInteracting R (U₁ ∪ U₂))
    (hF₁ : F₁ ⊆ reactantTouching R U₁) :
    reactantTouching (reducedRN R U₁ F₁) U₂ ⊆ rcl (F₁ ∪ reactantTouching R U₂) := by
  intro r hr
  rcases hr with ⟨hr_R₁ | hr_con, hU₂⟩
  · exact mem_rcl_of_mem (Or.inr ⟨hr_R₁.1, hU₂⟩)
  · rcases hr_con with ⟨_, _, r₀, hr₀, r₁, hr₁, rfl⟩
    obtain ⟨u, huU₂, hpos⟩ := inter_support_nonempty_iff.1 hU₂
    have hr₁_0 : r₁.1 u = 0 := inter_support_eq_empty_iff.1
      (inter_support_U₂_fst_eq_empty_of_mem_rcl_F₁ hdisj hni hF₁ hr₁) u huU₂
    have hr₀_pos : 0 < r₀.1 u := by rw [rsum_fst_apply] at hpos; omega
    exact rsum_mem_rcl
      (mem_rcl_of_mem (Or.inr ⟨hr₀.1, inter_support_nonempty_iff.2 ⟨u, huU₂, hr₀_pos⟩⟩))
      (rcl_mono Set.subset_union_left hr₁)

private lemma chain_join_snd_eq_next_fst {n : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {U : Set (Fin n)} (hni : IsNonInteracting R U)
    {r₀ x : (Fin n → ℕ) × (Fin n → ℕ)} {A B : List ((Fin n → ℕ) × (Fin n → ℕ))}
    (hr₀ : r₀ ∈ productTouching R U)
    (hrs : ∀ t ∈ A ++ x :: B, t ∈ reactantTouching R U)
    (hnot : r₀ ⊕ᵣ rsumList (A ++ x :: B) ∉ reactantTouching (rcl R) U) :
    U ∩ Function.support (r₀ ⊕ᵣ rsumList A).2 = U ∩ Function.support x.1 ∧
      U ∩ Function.support (r₀ ⊕ᵣ rsumList A).1 = ∅ := by
  have hrsA : ∀ t ∈ A, t ∈ reactantTouching R U := fun t ht ↦ hrs t (List.mem_append.2 (Or.inl ht))
  have hfull_rcl : r₀ ⊕ᵣ rsumList (A ++ x :: B) ∈ rcl R :=
    rsum_mem_rcl (mem_rcl_of_mem hr₀.1) (rsumList_mem_rcl_of_mem fun t ht ↦ (hrs t ht).1)
  have hfull_fst0 : U ∩ Function.support (r₀ ⊕ᵣ rsumList (A ++ x :: B)).1 = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun u hu ↦ hnot ⟨hfull_rcl, u, hu⟩
  have hA_fst0 : U ∩ Function.support (r₀ ⊕ᵣ rsumList A).1 = ∅ := by
    have hsplit : r₀ ⊕ᵣ rsumList (A ++ x :: B) =
        (r₀ ⊕ᵣ rsumList A) ⊕ᵣ rsumList (x :: B) := by rw [rsumList_append, rsum_assoc]
    exact inter_support_eq_empty_of_le (hsplit ▸ fst_le_rsum_fst _ _) hfull_fst0
  have hA_not : r₀ ⊕ᵣ rsumList A ∉ reactantTouching (rcl R) U :=
    fun h ↦ h.2.ne_empty hA_fst0
  obtain ⟨_, hchain, _, _⟩ :=
    hni.mem_diff_and_support_chain_of_notMem_reactantTouching hr₀ hrs hnot
  obtain ⟨_, _, hsndA, _⟩ :=
    hni.mem_diff_and_support_chain_of_notMem_reactantTouching hr₀ hrsA hA_not
  have hlen : A.length < (A ++ x :: B).length := by simp
  have hc := (hchain A.length hlen).1
  have hget1 : (A ++ x :: B)[A.length] = x := by simp
  have hget2 : ((r₀ :: (A ++ x :: B))[A.length]'(Nat.lt_succ_of_lt hlen)) =
      (r₀ :: A).getLast (List.cons_ne_nil r₀ A) := by
    have haux : ∀ (y : (Fin n → ℕ) × (Fin n → ℕ)) (L : List ((Fin n → ℕ) × (Fin n → ℕ)))
        (h : L.length < (y :: (L ++ x :: B)).length),
        (y :: (L ++ x :: B))[L.length]'h = (y :: L).getLast (List.cons_ne_nil y L) := by
      intro y L; induction L generalizing y with
      | nil => intro _; simp
      | cons a L' ih =>
        intro h
        simp only [List.length_cons, List.cons_append, List.getElem_cons_succ,
          List.getLast_cons (List.cons_ne_nil a L')]
        exact ih a _
    exact haux r₀ A _
  rw [hget1, hget2] at hc
  have hsnd_eq : U ∩ Function.support (r₀ ⊕ᵣ rsumList A).2 =
      U ∩ Function.support ((r₀ :: A).getLast (List.cons_ne_nil r₀ A)).2 := by
    ext u; simp only [Set.mem_inter_iff, Function.mem_support]
    exact and_congr_right fun hu ↦ by rw [hsndA u hu]
  exact ⟨hsnd_eq.trans hc.symm, hA_fst0⟩

private lemma nonInteracting_pre_U₁_snd_eq_empty {n : ℕ}
    {R F₁ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U₁ U₂ : Set (Fin n)}
    (hdisj : Disjoint U₁ U₂) (hni : IsNonInteracting R (U₁ ∪ U₂))
    {r₀ s : (Fin n → ℕ) × (Fin n → ℕ)} {pre B : List ((Fin n → ℕ) × (Fin n → ℕ))}
    (hr₀ : r₀ ∈ productTouching R (U₁ ∪ U₂))
    (hrs : ∀ t ∈ pre ++ s :: B, t ∈ reactantTouching R (U₁ ∪ U₂))
    (hnot : r₀ ⊕ᵣ rsumList (pre ++ s :: B) ∉ reactantTouching (rcl R) (U₁ ∪ U₂))
    (hs_mem : s ∈ F₁ ∪ reactantTouching R U₂) (hs_not : s ∉ F₁) :
    U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList pre).2 = ∅ ∧
      U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList pre).1 = ∅ ∧
      s ∈ reactantTouching R U₂ := by
  obtain ⟨hs_U₂, hs_U₁_fst0⟩ := nonInteracting_mem_U₂_and_U₁_fst0 hdisj hni hs_mem hs_not
  have hjoin := chain_join_snd_eq_next_fst hni hr₀ hrs hnot
  refine ⟨inter_support_eq_empty_iff.2 (fun u huU₁ ↦ by
      by_contra hne0
      have hu_mem : u ∈ (U₁ ∪ U₂) ∩ Function.support (r₀ ⊕ᵣ rsumList pre).2 := ⟨Or.inl huU₁, hne0⟩
      rw [hjoin.1] at hu_mem
      exact hu_mem.2 (inter_support_eq_empty_iff.1 hs_U₁_fst0 u huU₁)),
    Set.eq_empty_of_subset (Set.inter_subset_inter_left _ Set.subset_union_left) hjoin.2, hs_U₂⟩

private lemma nonInteracting_close_trailing_U₁ {n : ℕ}
    {R F₁ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U₁ U₂ : Set (Fin n)}
    (hdisj : Disjoint U₁ U₂) (hni : IsNonInteracting R (U₁ ∪ U₂)) (h₁ : IsEliminable R U₁ F₁)
    {r₀ : (Fin n → ℕ) × (Fin n → ℕ)} {rs : List ((Fin n → ℕ) × (Fin n → ℕ))}
    (hr₀ : r₀ ∈ productTouching R (U₁ ∪ U₂))
    (hrs : ∀ t ∈ rs, t ∈ F₁ ∪ reactantTouching R U₂)
    (hnot : r₀ ⊕ᵣ rsumList rs ∉ reactantTouching (rcl R) (U₁ ∪ U₂)) :
    ∃ ws : List ((Fin n → ℕ) × (Fin n → ℕ)), (∀ t ∈ ws, t ∈ F₁) ∧
      U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList (rs ++ ws)).2 = ∅ ∧
      (r₀ ⊕ᵣ rsumList (rs ++ ws)) ∉ reactantTouching (rcl R) (U₁ ∪ U₂) := by
  classical
  have hrs_U : ∀ t ∈ rs, t ∈ reactantTouching R (U₁ ∪ U₂) := fun t ht ↦
    (hrs t ht).elim (fun h ↦ reactantTouching_mono_right R Set.subset_union_left (h₁.1 h))
      (fun h ↦ reactantTouching_mono_right R Set.subset_union_right h)
  have hfull_rcl : r₀ ⊕ᵣ rsumList rs ∈ rcl R :=
    rsum_mem_rcl (mem_rcl_of_mem hr₀.1) (rsumList_mem_rcl_of_mem fun t ht ↦ (hrs_U t ht).1)
  have hfull_fst0 : (U₁ ∪ U₂) ∩ Function.support (r₀ ⊕ᵣ rsumList rs).1 = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun u hu ↦ hnot ⟨hfull_rcl, u, hu⟩
  by_cases hzU₁ : U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList rs).2 = ∅
  · exact ⟨[], by simp, by simpa using hzU₁, by simpa using hnot⟩
  · have hzU₁_ne : (U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList rs).2).Nonempty :=
      Set.nonempty_iff_ne_empty.2 hzU₁
    obtain ⟨_, _, hsnd_last, _⟩ :=
      hni.mem_diff_and_support_chain_of_notMem_reactantTouching hr₀ hrs_U hnot
    rcases list_split_last_not (fun t ↦ decide (t ∈ F₁)) rs with
      hall | ⟨pre, s, suf, hsplit, hs_not, hsuf⟩
    · have hrs_F₁ : ∀ t ∈ rs, t ∈ F₁ := fun t ht ↦ of_decide_eq_true (hall t ht)
      have hr₀_U₁ : r₀ ∈ productTouching R U₁ := by
        cases hrs_nil : rs with
        | nil =>
          subst hrs_nil; simp only [rsumList_nil, rsum_zero] at hzU₁_ne; exact ⟨hr₀.1, hzU₁_ne⟩
        | cons t tail =>
          have ht_F₁ := hrs_F₁ t (hrs_nil ▸ List.mem_cons_self)
          rw [hrs_nil] at hrs_U hnot
          have hjoin := (chain_join_snd_eq_next_fst hni hr₀ (A := []) (x := t) (B := tail)
            hrs_U hnot).1
          simp only [rsumList_nil, rsum_zero] at hjoin
          obtain ⟨u, huU₁, hpos⟩ := inter_support_nonempty_iff.1 (h₁.1 ht_F₁).2
          have hu' : u ∈ (U₁ ∪ U₂) ∩ Function.support t.1 := ⟨Or.inl huU₁, hpos.ne'⟩
          rw [← hjoin] at hu'; exact ⟨hr₀.1, u, huU₁, hu'.2⟩
      obtain ⟨w₂, ⟨ws, hws, rfl⟩, hw₂_non₁⟩ := h₁.2 r₀ hr₀_U₁ (rsumList rs)
        (rsumList_mem_rcl_of_mem hrs_F₁)
        (fun h ↦ hnot (reactantTouching_mono_right (rcl R) Set.subset_union_left h))
      have hw₂_U₂ := inter_support_U₂_fst_eq_empty_of_mem_rcl_F₁ hdisj hni h₁.1
        (rsumList_mem_rcl_of_mem hws)
      have hU₂_fst0 : U₂ ∩ Function.support (r₀ ⊕ᵣ rsumList rs).1 = ∅ :=
        Set.eq_empty_of_subset (Set.inter_subset_inter_left _ Set.subset_union_right) hfull_fst0
      have hnew_U₁ : U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList (rs ++ ws)).1 = ∅ ∧
          U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList (rs ++ ws)).2 = ∅ := by
        rw [rsumList_append, ← rsum_assoc]
        exact ⟨(mem_nonTouching_iff.1 hw₂_non₁).2.1, (mem_nonTouching_iff.1 hw₂_non₁).2.2⟩
      refine ⟨ws, hws, hnew_U₁.2, fun hmem ↦ ?_⟩
      obtain ⟨u, huU, hpos⟩ := inter_support_nonempty_iff.1 hmem.2
      rcases huU with hu₁ | hu₂
      · have := inter_support_eq_empty_iff.1 hnew_U₁.1 u hu₁; omega
      · have hnew_U₂ : U₂ ∩ Function.support (r₀ ⊕ᵣ rsumList (rs ++ ws)).1 = ∅ := by
          rw [rsumList_append, ← rsum_assoc]
          exact inter_support_rsum_fst_eq_empty hU₂_fst0 hw₂_U₂
        have := inter_support_eq_empty_iff.1 hnew_U₂ u hu₂; omega
    · subst hsplit
      have hs_not_F₁ : s ∉ F₁ := fun h ↦ by simp [h] at hs_not
      have hsuf_F₁ : ∀ t ∈ suf, t ∈ F₁ := fun t ht ↦ of_decide_eq_true (hsuf t ht)
      obtain ⟨hpre_U₁_snd0, hpre_U₁_fst0, hs_U₂⟩ := nonInteracting_pre_U₁_snd_eq_empty hdisj hni
        hr₀ hrs_U hnot (hrs s (List.mem_append.2 (Or.inr List.mem_cons_self))) hs_not_F₁
      have hpre_non₁ : r₀ ⊕ᵣ rsumList pre ∈ nonTouching (rcl R) U₁ :=
        mem_nonTouching_iff.2 ⟨rsum_mem_rcl (mem_rcl_of_mem hr₀.1)
          (rsumList_mem_rcl_of_mem fun t ht ↦ (hrs_U t (List.mem_append.2 (Or.inl ht))).1),
          hpre_U₁_fst0, hpre_U₁_snd0⟩
      have hs_U₁_prod : s ∈ productTouching R U₁ := by
        refine ⟨hs_U₂.1, ?_⟩
        cases hsuf_nil : suf with
        | nil =>
          obtain ⟨u, huU₁, hpos⟩ := inter_support_nonempty_iff.1 hzU₁_ne
          have hu_eq := hsnd_last u (Or.inl huU₁)
          have hlast_eq : (r₀ :: (pre ++ s :: suf)).getLast (List.cons_ne_nil _ _) = s := by
            subst hsuf_nil; simp
          rw [hlast_eq] at hu_eq
          exact inter_support_nonempty_iff.2 ⟨u, huU₁, hu_eq ▸ hpos⟩
        | cons t rest =>
          have ht_F₁ := hsuf_F₁ t (hsuf_nil ▸ List.mem_cons_self)
          have hjoin2 := (chain_join_snd_eq_next_fst hni hr₀ (A := pre ++ [s]) (x := t) (B := rest)
            (by simpa [hsuf_nil, List.append_assoc] using hrs_U)
            (by simpa [hsuf_nil, List.append_assoc] using hnot)).1
          obtain ⟨u, huU₁, hpos⟩ := inter_support_nonempty_iff.1 (h₁.1 ht_F₁).2
          have hu' : u ∈ (U₁ ∪ U₂) ∩ Function.support t.1 := ⟨Or.inl huU₁, hpos.ne'⟩
          rw [← hjoin2] at hu'
          have hsum_eq : (r₀ ⊕ᵣ rsumList (pre ++ [s])).2 u = s.2 u := by
            rw [rsumList_append, rsumList_singleton, ← rsum_assoc, rsum_snd_apply,
              inter_support_eq_empty_iff.1 hpre_U₁_snd0 u huU₁]; simp
          simp only [Set.mem_inter_iff, Function.mem_support] at hu'
          rw [hsum_eq] at hu'
          exact inter_support_nonempty_iff.2 ⟨u, huU₁, Nat.pos_of_ne_zero hu'.2⟩
      have hsuf_not₁ : s ⊕ᵣ rsumList suf ∉ reactantTouching (rcl R) U₁ := by
        rintro ⟨_, u, huU₁, hpos⟩
        simp only [Function.mem_support] at hpos
        have hz_eq : (r₀ ⊕ᵣ rsumList (pre ++ s :: suf)).1 u = (s ⊕ᵣ rsumList suf).1 u := by
          rw [rsumList_append, rsumList_cons, ← rsum_assoc, rsum_fst_apply,
            inter_support_eq_empty_iff.1 hpre_U₁_fst0 u huU₁,
            inter_support_eq_empty_iff.1 hpre_U₁_snd0 u huU₁]; simp
        have h0 := inter_support_eq_empty_iff.1 hfull_fst0 u (Or.inl huU₁); omega
      obtain ⟨w₂, ⟨ws, hws, rfl⟩, hw₂_non₁⟩ :=
        h₁.2 s hs_U₁_prod (rsumList suf) (rsumList_mem_rcl_of_mem hsuf_F₁) hsuf_not₁
      have hfull_non₁ : r₀ ⊕ᵣ rsumList ((pre ++ s :: suf) ++ ws) ∈ nonTouching (rcl R) U₁ := by
        rw [List.append_assoc, List.cons_append, rsumList_append, rsumList_cons, rsumList_append,
          ← rsum_assoc r₀, ← rsum_assoc s]
        exact isRsumClosed_nonTouching_rcl R U₁ hpre_non₁ hw₂_non₁
      have hw₂_U₂ := inter_support_U₂_fst_eq_empty_of_mem_rcl_F₁ hdisj hni h₁.1
        (rsumList_mem_rcl_of_mem hws)
      have hU₂_fst0 : U₂ ∩ Function.support (r₀ ⊕ᵣ rsumList (pre ++ s :: suf)).1 = ∅ :=
        Set.eq_empty_of_subset (Set.inter_subset_inter_left _ Set.subset_union_right) hfull_fst0
      refine ⟨ws, hws, (mem_nonTouching_iff.1 hfull_non₁).2.2, fun hmem ↦ ?_⟩
      obtain ⟨u, huU, hpos⟩ := inter_support_nonempty_iff.1 hmem.2
      rcases huU with hu₁ | hu₂
      · have := inter_support_eq_empty_iff.1 (mem_nonTouching_iff.1 hfull_non₁).2.1 u hu₁; omega
      · have hnew_U₂ : U₂ ∩ Function.support (r₀ ⊕ᵣ rsumList ((pre ++ s :: suf) ++ ws)).1 = ∅ := by
          rw [rsumList_append, ← rsum_assoc]
          exact inter_support_rsum_fst_eq_empty hU₂_fst0 hw₂_U₂
        have := inter_support_eq_empty_iff.1 hnew_U₂ u hu₂; omega

private lemma nonInteracting_decompose_rest {n : ℕ}
    {R F₁ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U₁ U₂ : Set (Fin n)}
    (hdisj : Disjoint U₁ U₂) (hni : IsNonInteracting R (U₁ ∪ U₂))
    (hF₁ : F₁ ⊆ reactantTouching R U₁)
    {r₀ : (Fin n → ℕ) × (Fin n → ℕ)} (hr₀ : r₀ ∈ productTouching R (U₁ ∪ U₂)) :
    ∀ (m : ℕ) (pre rest : List ((Fin n → ℕ) × (Fin n → ℕ))),
      rest.length ≤ m →
      (∀ t ∈ pre ++ rest, t ∈ F₁ ∪ reactantTouching R U₂) →
      (U₁ ∪ U₂) ∩ Function.support (r₀ ⊕ᵣ rsumList (pre ++ rest)).1 = ∅ →
      U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList (pre ++ rest)).2 = ∅ →
      (rest = [] ∨ ∃ s tail, rest = s :: tail ∧ s ∉ F₁) →
      (∃ pre' s mid post, pre ++ rest = pre' ++ (s :: mid) ++ post ∧
        s ∉ F₁ ∧ (∀ t ∈ mid, t ∈ F₁) ∧
        (∀ t ∈ pre', t ∈ F₁ ∪ reactantTouching R U₂) ∧
        (∀ t ∈ post, t ∈ F₁ ∪ reactantTouching R U₂) ∧
        U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList pre').2 = ∅ ∧
        (s ⊕ᵣ rsumList mid) ∈ nonTouching (rcl R) U₁ ∧
        (s ⊕ᵣ rsumList mid) ≈ᵣ (0, 0)) ∨
      (∃ gs : List ((Fin n → ℕ) × (Fin n → ℕ)), rsumList rest = rsumList gs ∧
        ∀ g ∈ gs, g ∈ reactantTouching (reducedRN R U₁ F₁) U₂) := by
  classical
  intro m
  induction m with
  | zero =>
    intro pre rest hlen _ _ _ _
    cases rest with
    | nil => exact Or.inr ⟨[], rfl, by simp⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro pre rest hlen hrs hfst0 hsndU₁ hstart
    rcases hstart with rfl | ⟨s, tail, rfl, hs_not_F₁⟩
    · exact Or.inr ⟨[], rfl, by simp⟩
    · obtain ⟨mid, post, htail_eq, hmid_F₁, hpost_start⟩ :=
        list_split_while (fun t ↦ decide (t ∈ F₁)) tail
      have hmid_mem : ∀ t ∈ mid, t ∈ F₁ := fun t ht ↦ of_decide_eq_true (hmid_F₁ t ht)
      have hpost_mem : post = [] ∨ ∃ s' tail', post = s' :: tail' ∧ s' ∉ F₁ := by
        rcases hpost_start with rfl | ⟨s', tail', rfl, hs'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨s', tail', rfl, fun h ↦ by simp [h] at hs'⟩
      have hhrs_split : pre ++ s :: tail = pre ++ s :: (mid ++ post) := by rw [htail_eq]
      have hrs_U : ∀ t ∈ pre ++ s :: (mid ++ post), t ∈ reactantTouching R (U₁ ∪ U₂) :=
        fun t ht ↦ (hrs t (hhrs_split ▸ ht)).elim
          (fun h ↦ reactantTouching_mono_right R Set.subset_union_left (hF₁ h))
          (fun h ↦ reactantTouching_mono_right R Set.subset_union_right h)
      have hnot_full : r₀ ⊕ᵣ rsumList (pre ++ s :: (mid ++ post)) ∉
          reactantTouching (rcl R) (U₁ ∪ U₂) := fun h ↦ h.2.ne_empty (hhrs_split ▸ hfst0)
      obtain ⟨hpre_U₁_snd0, hpre_U₁_fst0, hs_U₂⟩ := nonInteracting_pre_U₁_snd_eq_empty hdisj hni
        hr₀ hrs_U hnot_full (hrs s (List.mem_append.2 (Or.inr List.mem_cons_self))) hs_not_F₁
      let g := s ⊕ᵣ rsumList mid
      have hg_rcl : g ∈ rcl R := rsum_mem_rcl (mem_rcl_of_mem hs_U₂.1)
        (rsumList_mem_rcl_of_mem fun t ht ↦ (hF₁ (hmid_mem t ht)).1)
      have hpre_g_U₁_fst0 : U₁ ∩ Function.support ((r₀ ⊕ᵣ rsumList pre) ⊕ᵣ g).1 = ∅ := by
        have hsplit_g : r₀ ⊕ᵣ rsumList (pre ++ s :: (mid ++ post)) =
            ((r₀ ⊕ᵣ rsumList pre) ⊕ᵣ g) ⊕ᵣ rsumList post := by
          rw [rsumList_append, rsumList_cons, rsumList_append, ← rsum_assoc s,
            ← rsum_assoc (rsumList pre), ← rsum_assoc r₀, ← rsum_assoc r₀]
        exact inter_support_eq_empty_of_le
          (hsplit_g ▸ fst_le_rsum_fst ((r₀ ⊕ᵣ rsumList pre) ⊕ᵣ g) (rsumList post))
          (Set.eq_empty_of_subset (Set.inter_subset_inter_left _ Set.subset_union_left)
            (hhrs_split ▸ hfst0))
      have hg_U₁_fst0 : U₁ ∩ Function.support g.1 = ∅ := by
        rw [inter_support_eq_empty_iff]; intro u huU₁
        have h0 := inter_support_eq_empty_iff.1 hpre_g_U₁_fst0 u huU₁
        rw [rsum_fst_apply, inter_support_eq_empty_iff.1 hpre_U₁_fst0 u huU₁,
          inter_support_eq_empty_iff.1 hpre_U₁_snd0 u huU₁] at h0; omega
      have hpre_g_U₁_snd0 : U₁ ∩ Function.support ((r₀ ⊕ᵣ rsumList pre) ⊕ᵣ g).2 = ∅ := by
        rcases hpost_mem with rfl | ⟨s', tail', rfl, hs'_not_F₁⟩
        · simpa [g, htail_eq, rsumList_append, rsumList_cons, rsum_assoc] using hsndU₁
        · have hrs_U' : ∀ t ∈ (pre ++ s :: mid) ++ s' :: tail',
              t ∈ reactantTouching R (U₁ ∪ U₂) := by
            simpa [List.append_assoc, List.cons_append] using hrs_U
          have hnot_full' : r₀ ⊕ᵣ rsumList ((pre ++ s :: mid) ++ s' :: tail') ∉
              reactantTouching (rcl R) (U₁ ∪ U₂) := by
            simpa [List.append_assoc, List.cons_append] using hnot_full
          have hs'_mem := hrs s' (hhrs_split ▸ List.mem_append.2
            (Or.inr (List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr List.mem_cons_self)))))
          have h_snd := (nonInteracting_pre_U₁_snd_eq_empty hdisj hni hr₀ hrs_U' hnot_full'
            hs'_mem hs'_not_F₁).1
          rwa [rsumList_append, rsumList_cons, ← rsum_assoc] at h_snd
      have hg_non₁ : g ∈ nonTouching (rcl R) U₁ := mem_nonTouching_iff.2 ⟨hg_rcl, hg_U₁_fst0,
        inter_support_eq_empty_of_le (snd_le_rsum_snd (r₀ ⊕ᵣ rsumList pre) g) hpre_g_U₁_snd0⟩
      by_cases hzero : g ≈ᵣ (0, 0)
      · exact Or.inl ⟨pre, s, mid, post, by rw [htail_eq]; simp, hs_not_F₁, hmid_mem,
          fun t ht ↦ hrs t (List.mem_append.2 (Or.inl ht)),
          fun t ht ↦ hrs t (hhrs_split ▸ List.mem_append.2
            (Or.inr (List.mem_cons_of_mem _ (List.mem_append.2 (Or.inr ht))))),
          hpre_U₁_snd0, hg_non₁, hzero⟩
      · have hg_F₂ : g ∈ reactantTouching (reducedRN R U₁ F₁) U₂ := by
          refine ⟨?_, show (U₂ ∩ Function.support g.1).Nonempty from
            inter_support_nonempty_of_le (fst_le_rsum_fst s (rsumList mid)) hs_U₂.2⟩
          cases hmid_nil : mid with
          | nil =>
            have hgs : g = s := by simp [g, hmid_nil]
            rw [hgs] at hg_U₁_fst0 ⊢
            exact Or.inl (mem_nonTouching_iff.2 ⟨hs_U₂.1, hg_U₁_fst0, by
              have h2 := (mem_nonTouching_iff.1 hg_non₁).2.2
              rw [hgs] at h2; exact h2⟩)
          | cons t mid_tail =>
            have ht_F₁ := hmid_mem t (hmid_nil ▸ List.mem_cons_self)
            have hjoin_t := (chain_join_snd_eq_next_fst hni hr₀
              (A := pre ++ [s]) (x := t) (B := mid_tail ++ post)
              (by simpa [hmid_nil, List.append_assoc, List.cons_append] using hrs_U)
              (by simpa [hmid_nil, List.append_assoc, List.cons_append] using hnot_full)).1
            obtain ⟨u, huU₁, hpos⟩ := inter_support_nonempty_iff.1 (hF₁ ht_F₁).2
            have hu' : u ∈ (U₁ ∪ U₂) ∩ Function.support t.1 := ⟨Or.inl huU₁, hpos.ne'⟩
            rw [← hjoin_t] at hu'
            have hsum_eq : (r₀ ⊕ᵣ rsumList (pre ++ [s])).2 u = s.2 u := by
              rw [rsumList_append, rsumList_singleton, ← rsum_assoc, rsum_snd_apply,
                inter_support_eq_empty_iff.1 hpre_U₁_snd0 u huU₁]; simp
            simp only [Set.mem_inter_iff, Function.mem_support] at hu'
            rw [hsum_eq] at hu'
            exact Or.inr ⟨hg_non₁, hzero, s,
              ⟨hs_U₂.1, inter_support_nonempty_iff.2 ⟨u, huU₁, Nat.pos_of_ne_zero hu'.2⟩⟩,
              rsumList mid, rsumList_mem_rcl_of_mem hmid_mem, rfl⟩
        have hlen_post : post.length ≤ m := by
          have : mid.length + post.length = tail.length := by rw [← List.length_append, ← htail_eq]
          rw [List.length_cons] at hlen; omega
        have hpre_post_eq : (pre ++ s :: mid) ++ post = pre ++ s :: tail := by
          rw [htail_eq, List.append_assoc, List.cons_append]
        rcases ih (pre ++ s :: mid) post hlen_post (hpre_post_eq ▸ hrs) (hpre_post_eq ▸ hfst0)
          (hpre_post_eq ▸ hsndU₁) hpost_mem with
          ⟨pre', s', mid', post', heq', hs', hmid', hpre', hpost', hpre'_snd0, hg'_non₁, hg'_0⟩ |
          ⟨gs, hgs_sum, hgs_mem⟩
        · exact Or.inl ⟨pre', s', mid', post', hpre_post_eq ▸ heq', hs', hmid', hpre', hpost',
            hpre'_snd0, hg'_non₁, hg'_0⟩
        · refine Or.inr ⟨g :: gs, ?_, fun g' hg' ↦ ?_⟩
          · rw [htail_eq, rsumList_cons, rsumList_append, ← rsum_assoc, rsumList_cons, hgs_sum]
          · exact (List.mem_cons.1 hg').elim (· ▸ hg_F₂) (hgs_mem g')

private lemma nonInteracting_step_E_reduced {n : ℕ}
    {R F₁ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U₁ U₂ : Set (Fin n)}
    (hdisj : Disjoint U₁ U₂) (hni : IsNonInteracting R (U₁ ∪ U₂))
    (h₁ : IsEliminable R U₁ F₁)
    (h₂ : IsEliminable (reducedRN R U₁ F₁) U₂ (reactantTouching (reducedRN R U₁ F₁) U₂))
    {r₀ : (Fin n → ℕ) × (Fin n → ℕ)} (hr₀ : r₀ ∈ productTouching R (U₁ ∪ U₂))
    {rs mid₀ rest gs : List ((Fin n → ℕ) × (Fin n → ℕ))}
    (hrs_eq : rs = mid₀ ++ rest) (hmid₀_mem : ∀ t ∈ mid₀, t ∈ F₁)
    (hrest_mem : rest = [] ∨ ∃ s tail, rest = s :: tail ∧ s ∉ F₁)
    (hrs : ∀ t ∈ rs, t ∈ F₁ ∪ reactantTouching R U₂)
    (hfst0 : (U₁ ∪ U₂) ∩ Function.support (r₀ ⊕ᵣ rsumList rs).1 = ∅)
    (hsndU₁ : U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList rs).2 = ∅)
    (hsndU₂ : (U₂ ∩ Function.support (r₀ ⊕ᵣ rsumList rs).2).Nonempty)
    (hgs_sum : rsumList rest = rsumList gs)
    (hgs_mem : ∀ g ∈ gs, g ∈ reactantTouching (reducedRN R U₁ F₁) U₂) :
    ∃ r₂ ∈ rcl (F₁ ∪ reactantTouching R U₂),
      (r₀ ⊕ᵣ rsumList rs) ⊕ᵣ r₂ ∈ nonTouching (rcl R) (U₁ ∪ U₂) := by
  let U := U₁ ∪ U₂
  let R₁ := reducedRN R U₁ F₁
  have hrs_U : ∀ t ∈ rs, t ∈ reactantTouching R U := fun t ht ↦
    (hrs t ht).elim (fun h ↦ reactantTouching_mono_right R Set.subset_union_left (h₁.1 h))
      (fun h ↦ reactantTouching_mono_right R Set.subset_union_right h)
  have hnot : r₀ ⊕ᵣ rsumList rs ∉ reactantTouching (rcl R) U := fun h ↦ h.2.ne_empty hfst0
  let g₀ := r₀ ⊕ᵣ rsumList mid₀
  have hg₀_rcl : g₀ ∈ rcl R := rsum_mem_rcl (mem_rcl_of_mem hr₀.1)
    (rsumList_mem_rcl_of_mem fun t ht ↦ (h₁.1 (hmid₀_mem t ht)).1)
  have hz_split : r₀ ⊕ᵣ rsumList rs = g₀ ⊕ᵣ rsumList rest := by
    rw [hrs_eq, rsumList_append, ← rsum_assoc]
  have hg₀_fst0 : U ∩ Function.support g₀.1 = ∅ :=
    inter_support_eq_empty_of_le (hz_split ▸ fst_le_rsum_fst g₀ (rsumList rest)) hfst0
  have hg₀_U₁_snd0 : U₁ ∩ Function.support g₀.2 = ∅ := by
    rcases hrest_mem with rfl | ⟨s₁, tail₁, rfl, hs₁_not_F₁⟩
    · simpa [g₀, hrs_eq] using hsndU₁
    · exact (nonInteracting_pre_U₁_snd_eq_empty hdisj hni hr₀ (hrs_eq ▸ hrs_U)
        (hrs_eq ▸ hnot) (hrs s₁ (hrs_eq.symm ▸ List.mem_append.2 (Or.inr List.mem_cons_self)))
        hs₁_not_F₁).1
  have hg₀_U₂_snd_ne : (U₂ ∩ Function.support g₀.2).Nonempty := by
    rcases hrest_mem with rfl | ⟨s₁, tail₁, rfl, hs₁_not_F₁⟩
    · simpa [g₀, hrs_eq] using hsndU₂
    · have hs₁_U₂ := (nonInteracting_mem_U₂_and_U₁_fst0 hdisj hni
        (hrs s₁ (hrs_eq.symm ▸ List.mem_append.2 (Or.inr List.mem_cons_self))) hs₁_not_F₁).1
      have hjoin := (chain_join_snd_eq_next_fst hni hr₀ (hrs_eq ▸ hrs_U) (hrs_eq ▸ hnot)).1
      obtain ⟨u, huU₂, hpos⟩ := inter_support_nonempty_iff.1 hs₁_U₂.2
      have hu_mem : u ∈ U ∩ Function.support s₁.1 := ⟨Or.inr huU₂, hpos.ne'⟩
      rw [← hjoin] at hu_mem; exact ⟨u, huU₂, hu_mem.2⟩
  have hg₀_R₁ : g₀ ∈ R₁ := by
    rw [hrs_eq] at hrs_U hnot
    cases hmid₀_nil : mid₀ with
    | nil =>
      have hg₀_eq : g₀ = r₀ := by simp [g₀, hmid₀_nil]
      rw [hg₀_eq]
      exact Or.inl (mem_nonTouching_iff.2 ⟨hr₀.1,
        Set.eq_empty_of_subset (Set.inter_subset_inter_left _ Set.subset_union_left)
          (by simpa [hg₀_eq] using hg₀_fst0),
        by simpa [hg₀_eq] using hg₀_U₁_snd0⟩)
    | cons t mid₀_tail =>
      have ht_F₁ := hmid₀_mem t (hmid₀_nil ▸ List.mem_cons_self)
      have hjoin0 := (chain_join_snd_eq_next_fst hni hr₀ (A := []) (x := t)
        (B := mid₀_tail ++ rest) (by simpa [hmid₀_nil] using hrs_U)
        (by simpa [hmid₀_nil] using hnot)).1
      simp only [rsumList_nil, rsum_zero] at hjoin0
      have hr₀_U₁ : r₀ ∈ productTouching R U₁ := by
        obtain ⟨u, huU₁, hpos⟩ := inter_support_nonempty_iff.1 (h₁.1 ht_F₁).2
        have hu' : u ∈ U ∩ Function.support t.1 := ⟨Or.inl huU₁, hpos.ne'⟩
        rw [← hjoin0] at hu'; exact ⟨hr₀.1, u, huU₁, hu'.2⟩
      have hg₀_ne0 : ¬ (g₀ ≈ᵣ (0, 0)) := fun h0 ↦ by
        obtain ⟨u, huU₂, hpos⟩ := inter_support_nonempty_iff.1 hg₀_U₂_snd_ne
        have := inter_support_eq_empty_iff.1 hg₀_fst0 u (Or.inr huU₂)
        have := congr_fun (reactionEquiv_zero_iff.1 h0) u; omega
      exact Or.inr ⟨mem_nonTouching_iff.2 ⟨hg₀_rcl,
        Set.eq_empty_of_subset (Set.inter_subset_inter_left _ Set.subset_union_left) hg₀_fst0,
        hg₀_U₁_snd0⟩, hg₀_ne0, r₀, hr₀_U₁, rsumList mid₀,
        rsumList_mem_rcl_of_mem hmid₀_mem, by simp [g₀, hmid₀_nil]⟩
  have hgs_not : g₀ ⊕ᵣ rsumList gs ∉ reactantTouching (rcl R₁) U₂ := by
    intro h
    have hz_eq : r₀ ⊕ᵣ rsumList rs = g₀ ⊕ᵣ rsumList gs := by rw [hz_split, hgs_sum]
    rw [← hz_eq] at h; obtain ⟨_, u, huU₂, hpos⟩ := h
    simp only [Function.mem_support] at hpos
    have h0 := inter_support_eq_empty_iff.1 hfst0 u (Or.inr huU₂); omega
  obtain ⟨r₂, hr₂_F₂, hr₂_non⟩ :=
    h₂.2 g₀ ⟨hg₀_R₁, hg₀_U₂_snd_ne⟩ (rsumList gs) (rsumList_mem_rcl_of_mem hgs_mem) hgs_not
  have hr₂_F : r₂ ∈ rcl (F₁ ∪ reactantTouching R U₂) := by
    have := rcl_mono (contracted_U₂_mem_rcl_union hdisj hni h₁.1) hr₂_F₂
    rwa [rcl_idem] at this
  refine ⟨r₂, hr₂_F, ?_⟩
  rw [hz_split, hgs_sum]; exact nonTouching_rcl_reducedRN_subset_nonTouching_union hr₂_non

private lemma nonInteracting_step_E {n : ℕ}
    {R F₁ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U₁ U₂ : Set (Fin n)}
    (hdisj : Disjoint U₁ U₂) (hni : IsNonInteracting R (U₁ ∪ U₂))
    (h₁ : IsEliminable R U₁ F₁)
    (h₂ : IsEliminable (reducedRN R U₁ F₁) U₂ (reactantTouching (reducedRN R U₁ F₁) U₂))
    {r₀ : (Fin n → ℕ) × (Fin n → ℕ)} (hr₀ : r₀ ∈ productTouching R (U₁ ∪ U₂)) :
    ∀ (N : ℕ) (rs : List ((Fin n → ℕ) × (Fin n → ℕ))),
      rs.length ≤ N →
      (∀ t ∈ rs, t ∈ F₁ ∪ reactantTouching R U₂) →
      (U₁ ∪ U₂) ∩ Function.support (r₀ ⊕ᵣ rsumList rs).1 = ∅ →
      U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList rs).2 = ∅ →
      (U₂ ∩ Function.support (r₀ ⊕ᵣ rsumList rs).2).Nonempty →
      ∃ r₂ ∈ rcl (F₁ ∪ reactantTouching R U₂),
        (r₀ ⊕ᵣ rsumList rs) ⊕ᵣ r₂ ∈ nonTouching (rcl R) (U₁ ∪ U₂) := by
  classical
  let U := U₁ ∪ U₂
  let F := F₁ ∪ reactantTouching R U₂
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro rs hlen hrs hfst0 hsndU₁ hsndU₂
    obtain ⟨mid₀, rest, hrs_eq, hmid₀_F₁, hrest_start⟩ :=
      list_split_while (fun t ↦ decide (t ∈ F₁)) rs
    have hmid₀_mem : ∀ t ∈ mid₀, t ∈ F₁ := fun t ht ↦ of_decide_eq_true (hmid₀_F₁ t ht)
    have hrest_mem : rest = [] ∨ ∃ s tail, rest = s :: tail ∧ s ∉ F₁ := by
      rcases hrest_start with rfl | ⟨s, tail, rfl, hs⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨s, tail, rfl, fun h ↦ by simp [h] at hs⟩
    rcases nonInteracting_decompose_rest hdisj hni h₁.1 hr₀ rest.length mid₀ rest le_rfl
      (hrs_eq ▸ hrs) (hrs_eq ▸ hfst0) (hrs_eq ▸ hsndU₁) hrest_mem with
      ⟨pre', s, mid, post, hsplit, _, _, hpre', hpost', hpre'_U₁_snd0, hg_non₁, hg_zero⟩ |
      ⟨gs, hgs_sum, hgs_mem⟩
    · have hrs_split : rs = pre' ++ (s :: mid) ++ post := hrs_eq.trans hsplit
      let g := s ⊕ᵣ rsumList mid; let z_pre := r₀ ⊕ᵣ rsumList pre'
      let z_post := rsumList post; let z₁ := z_pre ⊕ᵣ g
      have hz_pre_rcl : z_pre ∈ rcl R := rsum_mem_rcl (mem_rcl_of_mem hr₀.1)
        (rsumList_mem_rcl_of_mem fun t ht ↦ (hpre' t ht).elim (fun h ↦ (h₁.1 h).1) (fun h ↦ h.1))
      have hz₁_rcl : z₁ ∈ rcl R := rsum_mem_rcl hz_pre_rcl (mem_nonTouching_iff.1 hg_non₁).1
      have hz_post_rcl : z_post ∈ rcl R := rsumList_mem_rcl_of_mem fun t ht ↦
        (hpost' t ht).elim (fun h ↦ (h₁.1 h).1) (fun h ↦ h.1)
      have hz_split : r₀ ⊕ᵣ rsumList rs = z₁ ⊕ᵣ z_post := by
        rw [hrs_split, rsumList_append, rsumList_append, ← rsum_assoc, ← rsum_assoc]; rfl
      have hz₁_fst0 : U ∩ Function.support z₁.1 = ∅ :=
        inter_support_eq_empty_of_le (hz_split ▸ fst_le_rsum_fst z₁ z_post) hfst0
      have hz_pre_fst0 : U ∩ Function.support z_pre.1 = ∅ :=
        inter_support_eq_empty_of_le (fst_le_rsum_fst z_pre g) hz₁_fst0
      have hsnd_eq : ∀ u ∈ U, z₁.2 u = z_pre.2 u := by
        intro u hu; rcases hu with hu₁ | hu₂
        · have h1 := inter_support_eq_empty_iff.1 hpre'_U₁_snd0 u hu₁
          have h2 : z₁.2 u = 0 := by
            rw [rsum_snd_apply, h1,
              inter_support_eq_empty_iff.1 (mem_nonTouching_iff.1 hg_non₁).2.2 u hu₁,
              inter_support_eq_empty_iff.1 (mem_nonTouching_iff.1 hg_non₁).2.1 u hu₁]
          rw [h1, h2]
        · have h1 := inter_support_eq_empty_iff.1
            (Set.eq_empty_of_subset (Set.inter_subset_inter_left _ Set.subset_union_right) hz₁_fst0)
            u hu₂
          have hg_eq : g.1 u = g.2 u := congr_fun (reactionEquiv_zero_iff.1 hg_zero) u
          dsimp only [z₁, g] at h1 hg_eq ⊢
          rw [rsum_fst_apply] at h1
          rw [rsum_snd_apply, ← hg_eq]; omega
      let rs' := pre' ++ post
      have hrs'_len : rs'.length < rs.length := by
        rw [hrs_split]; simp only [List.length_append, List.length_cons, rs']; omega
      have hrs'_mem : ∀ t ∈ rs', t ∈ F := fun t ht ↦
        (List.mem_append.1 ht).elim (fun h ↦ hpre' t h) (fun h ↦ hpost' t h)
      have heq_post := rsum_eq_on_U_of_fst_zero_of_snd_eq hz₁_fst0 hz_pre_fst0 hsnd_eq z_post
      have hz'_eq : r₀ ⊕ᵣ rsumList rs' = z_pre ⊕ᵣ z_post := by rw [rsumList_append, ← rsum_assoc]
      have hz'_fst0 : U ∩ Function.support (r₀ ⊕ᵣ rsumList rs').1 = ∅ := by
        rw [hz'_eq, inter_support_eq_empty_iff]; intro u hu
        rw [← (heq_post u hu).1, ← hz_split]; exact inter_support_eq_empty_iff.1 hfst0 u hu
      have hz'_U₁_snd0 : U₁ ∩ Function.support (r₀ ⊕ᵣ rsumList rs').2 = ∅ := by
        rw [hz'_eq, inter_support_eq_empty_iff]; intro u hu₁
        rw [← (heq_post u (Or.inl hu₁)).2, ← hz_split]
        exact inter_support_eq_empty_iff.1 hsndU₁ u hu₁
      have hz'_U₂_snd_ne : (U₂ ∩ Function.support (r₀ ⊕ᵣ rsumList rs').2).Nonempty := by
        obtain ⟨u, hu₂, hpos⟩ := inter_support_nonempty_iff.1 hsndU₂
        rw [hz_split, (heq_post u (Or.inr hu₂)).2, ← hz'_eq] at hpos
        exact inter_support_nonempty_iff.2 ⟨u, hu₂, hpos⟩
      obtain ⟨r₂, hr₂_F, hr₂_non⟩ :=
        ih rs'.length (lt_of_lt_of_le hrs'_len hlen) rs' le_rfl hrs'_mem hz'_fst0 hz'_U₁_snd0
          hz'_U₂_snd_ne
      refine ⟨r₂, hr₂_F, ?_⟩
      have hr₂_rcl : r₂ ∈ rcl R :=
        rcl_mono (A := F) (B := R) (fun t ht ↦ Or.elim ht (fun h ↦ (h₁.1 h).1) (fun h ↦ h.1))
          hr₂_F
      rw [hz_split, rsum_assoc]
      refine (mem_nonTouching_rcl_iff_of_U_eq hz₁_rcl hz_pre_rcl hz₁_fst0 hz_pre_fst0
        hsnd_eq (rsum_mem_rcl hz_post_rcl hr₂_rcl)).2 ?_
      rwa [← rsum_assoc, ← hz'_eq]
    · exact nonInteracting_step_E_reduced hdisj hni h₁ h₂ hr₀ hrs_eq hmid₀_mem hrest_mem
        hrs hfst0 hsndU₁ hsndU₂ hgs_sum hgs_mem

/-- Iterated elimination of non-interacting species: if `U₁ ∪ U₂` consists of non-interacting
species in `R` with `Disjoint U₁ U₂`, `U₁` is eliminable wrt `F₁`, and `U₂` is eliminable in
`reducedRN R U₁ F₁` wrt `reactantTouching (reducedRN R U₁ F₁) U₂`, then `U₁ ∪ U₂` is eliminable
in `R` wrt `F₁ ∪ reactantTouching R U₂`. -/
theorem IsNonInteracting.isEliminable_union {n : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {U₁ U₂ : Set (Fin n)} {F₁ : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (hdisj : Disjoint U₁ U₂) (hni : IsNonInteracting R (U₁ ∪ U₂))
    (h₁ : IsEliminable R U₁ F₁)
    (h₂ : IsEliminable (reducedRN R U₁ F₁) U₂ (reactantTouching (reducedRN R U₁ F₁) U₂)) :
    IsEliminable R (U₁ ∪ U₂) (F₁ ∪ reactantTouching R U₂) := by
  refine ⟨?_, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  · rw [reactantTouching_union]
    exact Set.union_subset (h₁.1.trans Set.subset_union_left) Set.subset_union_right
  · rcases hr₁ with ⟨rs, hrs, rfl⟩
    obtain ⟨ws, hws_F₁, hzU₁, hnot'⟩ :=
      nonInteracting_close_trailing_U₁ hdisj hni h₁ hr₀ hrs hnot
    have hfull_rcl : r₀ ⊕ᵣ rsumList (rs ++ ws) ∈ rcl R :=
      rsum_mem_rcl (mem_rcl_of_mem hr₀.1) (rsumList_mem_rcl_of_mem fun t ht ↦
        (List.mem_append.1 ht).elim
          (fun h ↦ (hrs t h).elim (fun h' ↦ (h₁.1 h').1) (fun h' ↦ h'.1))
          (fun h ↦ (h₁.1 (hws_F₁ t h)).1))
    have hfst0 : (U₁ ∪ U₂) ∩ Function.support (r₀ ⊕ᵣ rsumList (rs ++ ws)).1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun u hu ↦ hnot' ⟨hfull_rcl, u, hu⟩
    by_cases hzU₂ : U₂ ∩ Function.support (r₀ ⊕ᵣ rsumList (rs ++ ws)).2 = ∅
    · have hz_non : (r₀ ⊕ᵣ rsumList (rs ++ ws)) ∈ nonTouching (rcl R) (U₁ ∪ U₂) := by
        rw [nonTouching_union]
        exact ⟨mem_nonTouching_iff.2 ⟨hfull_rcl,
            Set.eq_empty_of_subset (Set.inter_subset_inter_left _ Set.subset_union_left) hfst0,
              hzU₁⟩,
          mem_nonTouching_iff.2 ⟨hfull_rcl,
            Set.eq_empty_of_subset (Set.inter_subset_inter_left _ Set.subset_union_right) hfst0,
              hzU₂⟩⟩
      refine ⟨rsumList ws, rsumList_mem_rcl_of_mem fun t ht ↦ Or.inl (hws_F₁ t ht), ?_⟩
      rwa [rsum_assoc, ← rsumList_append]
    · have hrs_ws : ∀ t ∈ rs ++ ws, t ∈ F₁ ∪ reactantTouching R U₂ := fun t ht ↦
        (List.mem_append.1 ht).elim (hrs t) (fun h ↦ Or.inl (hws_F₁ t h))
      obtain ⟨w₃, hw₃, hfin_non⟩ := nonInteracting_step_E hdisj hni h₁ h₂ hr₀
        (rs ++ ws).length (rs ++ ws) le_rfl hrs_ws hfst0 hzU₁
        (Set.nonempty_iff_ne_empty.2 hzU₂)
      refine ⟨rsumList ws ⊕ᵣ w₃,
        rsum_mem_rcl (rsumList_mem_rcl_of_mem fun t ht ↦ Or.inl (hws_F₁ t ht)) hw₃, ?_⟩
      rwa [← rsum_assoc, rsum_assoc r₀, ← rsumList_append]

end NonInteractingIteratedElimination

end ReactionNetwork
end Papers.arxiv_2105_04353

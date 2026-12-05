/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Zachary Hamaker,
   "Involutions under Bruhat order and labeled Motzkin paths", arXiv:2106.06021v1,
   https://arxiv.org/abs/2106.06021v1, DOI: https://doi.org/10.1016/j.ejc.2022.103513. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06021.Motzkin

import Mathlib.Data.Finset.Sort

/-!
# Watson's Young-Diagram Rook Placements

This module formalizes the geometric rook-placement bijection of Section 4.1 (`Watson's
description`) of Coopman–Hamaker (`arXiv:2106.06021v1`), identifying labeled Dyck paths of
length `2 * n` with full rook placements on the Young diagram cut out by the Dyck path.

## Main declarations

* `Papers.arxiv_2106_06021.watsonRowWidth`, `Papers.arxiv_2106_06021.watsonYoungDiagram`:
  the `n`-row Young diagram cut out by a Dyck path `δ : DyckPath (2 * n) 0 0`.
* `Papers.arxiv_2106_06021.FullRookPlacement`: full non-attacking rook placements on a Young
  diagram with `n` rows.
* `Papers.arxiv_2106_06021.labeledDyckPathEquivRookPlacement`: explicit bijection between
  `LabeledDyckPath n` and pairs `(δ, R)` with `R : FullRookPlacement (watsonYoungDiagram δ) n`.

## Source correspondence

* `arXiv1.tex:490-496` (`\label{ss:watson}`).

## Formalization notes

None (note that `Mathlib`'s `YoungDiagram` uses English notation with antitone row lengths, so
Watson's bottom-to-top rows `r = 0, ..., n - 1` appear at `YoungDiagram` rows `n - 1 - r`).
-/

public section

namespace Papers.arxiv_2106_06021

open Combinatorics

/-- Row width `w_r = d_{r+1}(δ) - (r+1)` of the `r`-th down step in Watson's diagram. -/
def watsonRowWidth {n : ℕ} (δ : DyckPath (2 * n) 0 0) (r : Fin n) : ℕ :=
  (downStepPos δ r).val - r.val

theorem watsonRowWidth_eq_stepHeight_add {n : ℕ} (δ : DyckPath (2 * n) 0 0) (r : Fin n) :
    watsonRowWidth δ r = stepHeight δ.1 (downStepPos δ r) + r.val := by
  have hs := stepHeight_downStepPos δ r
  unfold watsonRowWidth
  omega

theorem watsonRowWidth_mono {n : ℕ} (δ : DyckPath (2 * n) 0 0) :
    Monotone (watsonRowWidth δ) := by
  intro r₁ r₂ hr
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  · have hr2 : r₂.val < n := r₂.isLt
    have h : ∀ k (hk : r₁.val + k < n),
        (downStepPos δ r₁).val + k ≤ (downStepPos δ ⟨r₁.val + k, hk⟩).val := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 : (downStepPos δ ⟨r₁.val + k, by omega⟩).val <
            (downStepPos δ ⟨r₁.val + (k + 1), hk⟩).val :=
          (downStepPos δ).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
        omega
    have h' := h (r₂.val - r₁.val) (by omega)
    have heq : (⟨r₁.val + (r₂.val - r₁.val), by omega⟩ : Fin n) = r₂ := by
      ext; dsimp only; omega
    rw [heq] at h'
    unfold watsonRowWidth
    omega

theorem watsonRowWidth_le_n {n : ℕ} (δ : DyckPath (2 * n) 0 0) (r : Fin n) :
    watsonRowWidth δ r ≤ n := by
  have hr : r.val < n := r.isLt
  have hmono : ∀ k (hk : r.val + k < n),
      (downStepPos δ r).val + k ≤ (downStepPos δ ⟨r.val + k, hk⟩).val := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hprev := ih (by omega)
      have hlt : (downStepPos δ ⟨r.val + k, by omega⟩).val <
          (downStepPos δ ⟨r.val + (k + 1), hk⟩).val :=
        (downStepPos δ).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hlast := hmono (n - 1 - r.val) (by omega)
  have hlt_top : (downStepPos δ ⟨r.val + (n - 1 - r.val), by omega⟩).val < 2 * n :=
    (downStepPos δ _).isLt
  unfold watsonRowWidth
  omega

/-- Watson's Young diagram cut out by a Dyck path `δ`, represented in English notation by
reversing rows `i ↦ n - 1 - i` so row lengths are antitone. -/
def watsonYoungDiagram {n : ℕ} (δ : DyckPath (2 * n) 0 0) : YoungDiagram where
  cells := (Finset.range n ×ˢ Finset.range n).filter fun p ↦
    if h : p.1 < n then p.2 < watsonRowWidth δ ⟨n - 1 - p.1, by omega⟩ else False
  isLowerSet := by
    intro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hle hmem
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
    obtain ⟨⟨hi₂, hj₂⟩, hwidth⟩ := hmem
    simp only [hi₂, ↓reduceDIte] at hwidth
    obtain ⟨hi, hj⟩ := Prod.mk_le_mk.mp hle
    have hi₁ : i₁ < n := lt_of_le_of_lt hi hi₂
    refine ⟨⟨hi₁, lt_of_le_of_lt hj hj₂⟩, ?_⟩
    simp only [hi₁, ↓reduceDIte]
    have hmon := watsonRowWidth_mono δ (Fin.mk_le_mk.mpr (by omega) :
      (⟨n - 1 - i₂, by omega⟩ : Fin n) ≤ ⟨n - 1 - i₁, by omega⟩)
    exact lt_of_lt_of_le (lt_of_le_of_lt hj hwidth) hmon

theorem mem_watsonYoungDiagram_iff {n : ℕ} (δ : DyckPath (2 * n) 0 0) (i j : ℕ) :
    (i, j) ∈ watsonYoungDiagram δ ↔
      ∃ h : i < n, j < watsonRowWidth δ ⟨n - 1 - i, by omega⟩ := by
  rw [← YoungDiagram.mem_cells]
  change (i, j) ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦
    if h : p.1 < n then p.2 < watsonRowWidth δ ⟨n - 1 - p.1, by omega⟩ else False) ↔ _
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨⟨hi, _⟩, hjw⟩
    simp only [hi, ↓reduceDIte] at hjw
    exact ⟨hi, hjw⟩
  · rintro ⟨hi, hjw⟩
    refine ⟨⟨hi, lt_of_lt_of_le hjw (watsonRowWidth_le_n δ _)⟩, ?_⟩
    simp only [hi, ↓reduceDIte]
    exact hjw

/-- A full rook placement on a Young diagram `Y` of `n` rows: one rook in each row `i < n` with
pairwise distinct columns. -/
@[ext]
structure FullRookPlacement (Y : YoungDiagram) (n : ℕ) where
  /-- Column of the rook placed in row `i : Fin n`. -/
  col : Fin n → ℕ
  /-- Every rook cell `(i, col i)` belongs to `Y`. -/
  mem_diagram : ∀ i : Fin n, (i.val, col i) ∈ Y
  /-- Columns are pairwise distinct across rows. -/
  col_injective : Function.Injective col
  deriving DecidableEq

instance FullRookPlacement.instFintype (Y : YoungDiagram) (n : ℕ) :
    Fintype (FullRookPlacement Y n) := by
  let B : Finset ℕ := Y.cells.image Prod.snd
  refine Fintype.ofEquiv
    { f : (i : Fin n) → { j : B // (i.val, j.1) ∈ Y } //
        Function.Injective fun i ↦ (f i).1.1 }
    { toFun := fun ⟨f, hf⟩ ↦
        ⟨fun i ↦ (f i).1.1, fun i ↦ (f i).2, fun a b hab ↦ hf hab⟩
      invFun := fun R ↦
        ⟨fun i ↦ ⟨⟨R.col i, Finset.mem_image.mpr ⟨(i.val, R.col i), R.mem_diagram i, rfl⟩⟩,
            R.mem_diagram i⟩,
          fun a b hab ↦ R.col_injective hab⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext i; rfl
      right_inv := fun _ ↦ by ext i; rfl }

private lemma card_filter_lt_fin {m : ℕ} (k : Fin m) :
    (Finset.univ.filter fun j : Fin m ↦ j < k).card = k.val := by
  rw [← Finset.card_range k.val]
  refine Finset.card_bij (fun (j : Fin m) _ ↦ j.val) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro r hr
    refine ⟨⟨r, lt_trans (Finset.mem_range.mp hr) k.isLt⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩

private lemma card_filter_lt_orderEmbOfFin {S : Finset ℕ} {m : ℕ} (hm : S.card = m)
    (k : Fin m) : (S.filter (· < S.orderEmbOfFin hm k)).card = k.val := by
  have hmem : S.filter (· < S.orderEmbOfFin hm k) =
      (Finset.univ.filter (· < k)).image (S.orderEmbOfFin hm) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hxS, hxk⟩
      have hrange := Finset.range_orderEmbOfFin S hm
      have hx_range : x ∈ Set.range (S.orderEmbOfFin hm) :=
        hrange.symm ▸ Finset.mem_coe.mpr hxS
      obtain ⟨j, rfl⟩ := hx_range
      exact ⟨j, (S.orderEmbOfFin hm).lt_iff_lt.mp hxk, rfl⟩
    · rintro ⟨j, hjk, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ j, (S.orderEmbOfFin hm).lt_iff_lt.mpr hjk⟩
  rw [hmem, Finset.card_image_of_injective _ (S.orderEmbOfFin hm).injective, card_filter_lt_fin]

private lemma orderEmbOfFin_card_filter_lt {S : Finset ℕ} {m : ℕ} (hm : S.card = m)
    {x : ℕ} (hx : x ∈ S) :
    S.orderEmbOfFin hm ⟨(S.filter (· < x)).card, by
      rw [← hm]
      exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
        ⟨x, hx, fun h ↦ (Finset.mem_filter.mp h).2.false⟩)⟩ = x := by
  have hrange := Finset.range_orderEmbOfFin S hm
  have hx_range : x ∈ Set.range (S.orderEmbOfFin hm) :=
    hrange.symm ▸ Finset.mem_coe.mpr hx
  obtain ⟨k, rfl⟩ := hx_range
  have hc := card_filter_lt_orderEmbOfFin hm k
  have hlt_m : (S.filter (· < S.orderEmbOfFin hm k)).card < m :=
    lt_of_lt_of_eq (Finset.card_lt_card ((Finset.ssubset_iff_of_subset
      (Finset.filter_subset _ _)).mpr ⟨S.orderEmbOfFin hm k, Finset.orderEmbOfFin_mem _ _ k,
        fun h ↦ (Finset.mem_filter.mp h).2.false⟩)) hm
  have hk : (⟨(S.filter (· < S.orderEmbOfFin hm k)).card, hlt_m⟩ : Fin m) = k := by
    ext; exact hc
  rw [hk]

private lemma orderEmbOfFin_eq_of_eq {S₁ S₂ : Finset ℕ} {m : ℕ}
    (hS : S₁ = S₂) (h₁ : S₁.card = m) (h₂ : S₂.card = m) {k₁ k₂ : Fin m} (hk : k₁ = k₂) :
    S₁.orderEmbOfFin h₁ k₁ = S₂.orderEmbOfFin h₂ k₂ := by
  subst hS
  subst hk
  rfl

private structure RookPrefix {n : ℕ} (δ : DyckPath (2 * n) 0 0) (k : ℕ) (hk : k ≤ n) where
  col : Fin k → ℕ
  lt_width : ∀ j : Fin k, col j < watsonRowWidth δ ⟨j.val, by omega⟩
  inj : Function.Injective col

private def greedyRookStep {n : ℕ} (δ : DyckPath (2 * n) 0 0) (lam : MotzkinLabeling δ.1) :
    (k : ℕ) → (hk : k ≤ n) → RookPrefix δ k hk
  | 0, _ =>
    { col := fun j ↦ j.elim0
      lt_width := fun j ↦ j.elim0
      inj := fun j ↦ j.elim0 }
  | k + 1, hk =>
    let prev := greedyRookStep δ lam k (Nat.le_of_lt hk)
    let r : Fin n := ⟨k, hk⟩
    let S : Finset ℕ := Finset.range (watsonRowWidth δ r)
    let U : Finset ℕ := Finset.univ.image prev.col
    let hsub : U ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [Finset.mem_range]
      have hj : j.val < n := lt_of_lt_of_le j.isLt (Nat.le_of_lt hk)
      have h1 := prev.lt_width j
      have hmon := watsonRowWidth_mono δ (Fin.mk_le_mk.mpr (by omega : j.val ≤ k) :
        (⟨j.val, hj⟩ : Fin n) ≤ r)
      exact lt_of_lt_of_le h1 hmon
    let hcard : (S \ U).card = stepHeight δ.1 (downStepPos δ r) := by
      have hU : U.card = k := by
        rw [Finset.card_image_of_injective _ prev.inj, Finset.card_univ, Fintype.card_fin]
      have hS : S.card = stepHeight δ.1 (downStepPos δ r) + k := by
        simpa [S, Finset.card_range, r] using watsonRowWidth_eq_stepHeight_add δ r
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      omega
    let newCol := (S \ U).orderEmbOfFin hcard (lam (downStepPos δ r) (step_downStepPos δ r))
    let hnew_mem : newCol ∈ S \ U := Finset.orderEmbOfFin_mem _ _ _
    { col := Fin.snoc prev.col newCol
      lt_width := fun j ↦ Fin.lastCases
        (by simpa [Fin.snoc_last] using (Finset.mem_range.mp (Finset.mem_sdiff.mp hnew_mem).1))
        (fun j' ↦ by simpa [Fin.snoc_castSucc] using prev.lt_width j') j
      inj := by
        intro a b hab
        induction a using Fin.lastCases with
        | last =>
          induction b using Fin.lastCases with
          | last => rfl
          | cast b' =>
            exfalso
            apply (Finset.mem_sdiff.mp hnew_mem).2
            rw [Finset.mem_image]
            refine ⟨b', Finset.mem_univ _, ?_⟩
            simpa [Fin.snoc_last, Fin.snoc_castSucc] using hab.symm
        | cast a' =>
          induction b using Fin.lastCases with
          | last =>
            exfalso
            apply (Finset.mem_sdiff.mp hnew_mem).2
            rw [Finset.mem_image]
            refine ⟨a', Finset.mem_univ _, ?_⟩
            simpa [Fin.snoc_last, Fin.snoc_castSucc] using hab
          | cast b' =>
            simp only [Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (prev.inj hab) }

private lemma greedyRookStep_castSucc {n : ℕ} (δ : DyckPath (2 * n) 0 0)
    (lam : MotzkinLabeling δ.1) (k : ℕ) (hk : k + 1 ≤ n) (j : Fin k) :
    (greedyRookStep δ lam (k + 1) hk).col j.castSucc =
      (greedyRookStep δ lam k (Nat.le_of_lt hk)).col j := by
  simp [greedyRookStep]

private lemma greedyRookStep_col_eq {n : ℕ} (δ : DyckPath (2 * n) 0 0)
    (lam : MotzkinLabeling δ.1) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (hkle : k₁ ≤ k₂) (j : Fin k₁) :
    (greedyRookStep δ lam k₂ hk₂).col ⟨j.val, lt_of_lt_of_le j.isLt hkle⟩ =
      (greedyRookStep δ lam k₁ hk₁).col j := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := Nat.eq_zero_of_le_zero hkle
    subst this; rfl
  | succ k₂ ih =>
    rcases eq_or_lt_of_le hkle with rfl | hlt
    · rfl
    · have hle : k₁ ≤ k₂ := Nat.lt_succ_iff.mp hlt
      have heq : (⟨j.val, lt_of_lt_of_le j.isLt hkle⟩ : Fin (k₂ + 1)) =
          (⟨j.val, lt_of_lt_of_le j.isLt hle⟩ : Fin k₂).castSucc := rfl
      rw [heq, greedyRookStep_castSucc, ih (Nat.le_of_lt hk₂) hle]

private def labelingToRookPlacement {n : ℕ} (δ : DyckPath (2 * n) 0 0)
    (lam : MotzkinLabeling δ.1) : FullRookPlacement (watsonYoungDiagram δ) n :=
  let full := greedyRookStep δ lam n le_rfl
  { col := fun i ↦ full.col ⟨n - 1 - i.val, by omega⟩
    mem_diagram := fun i ↦ by
      rw [mem_watsonYoungDiagram_iff]
      refine ⟨i.isLt, ?_⟩
      simpa using full.lt_width ⟨n - 1 - i.val, by omega⟩
    col_injective := fun a b hab ↦ by
      have hfin := full.inj hab
      have hval : n - 1 - a.val = n - 1 - b.val := congrArg Fin.val hfin
      ext; omega }

private noncomputable def downStepRank {n : ℕ} (δ : DyckPath (2 * n) 0 0)
    {i : Fin (2 * n)} (hi : δ.1.step i = .down) :
    { r : Fin n // downStepPos δ r = i } :=
  let h := exists_downStepPos_eq δ hi
  ⟨Classical.choose h, Classical.choose_spec h⟩

private noncomputable def rookPlacementToLabeling {n : ℕ} (δ : DyckPath (2 * n) 0 0)
    (R : FullRookPlacement (watsonYoungDiagram δ) n) : MotzkinLabeling δ.1 := by
  intro i hi
  obtain ⟨r, hr⟩ := downStepRank δ hi
  have hri : r.val < n := r.isLt
  let S : Finset ℕ := Finset.range (watsonRowWidth δ r)
  let U : Finset ℕ := (Finset.univ : Finset (Fin r.val)).image fun j ↦
    R.col ⟨n - 1 - j.val, by omega⟩
  let c : ℕ := R.col ⟨n - 1 - r.val, by omega⟩
  have hcS : c ∈ S := by
    rw [Finset.mem_range]
    have hmem := (mem_watsonYoungDiagram_iff δ (n - 1 - r.val) c).mp
      (R.mem_diagram ⟨n - 1 - r.val, by omega⟩)
    obtain ⟨_, hlt⟩ := hmem
    have heq : (⟨n - 1 - (n - 1 - r.val), by omega⟩ : Fin n) = r := by
      ext; dsimp only; omega
    simpa [heq] using hlt
  have hcU : c ∉ U := by
    intro hcU
    rcases Finset.mem_image.mp hcU with ⟨j, _, hj⟩
    have hfin := R.col_injective hj
    have hval : n - 1 - j.val = n - 1 - r.val := congrArg Fin.val hfin
    omega
  have hcSU : c ∈ S \ U := Finset.mem_sdiff.mpr ⟨hcS, hcU⟩
  have hsub : U ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    have hj : j.val < r.val := j.isLt
    rw [Finset.mem_range]
    have hmem := (mem_watsonYoungDiagram_iff δ (n - 1 - j.val) _).mp
      (R.mem_diagram ⟨n - 1 - j.val, by omega⟩)
    have heq : (⟨n - 1 - (n - 1 - j.val), by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := by
      ext; dsimp only; omega
    have hlt : R.col ⟨n - 1 - j.val, by omega⟩ < watsonRowWidth δ ⟨j.val, by omega⟩ := by
      simpa [heq] using hmem.2
    exact lt_of_lt_of_le hlt (watsonRowWidth_mono δ (Fin.mk_le_mk.mpr (by omega)))
  have hUcard : U.card = r.val := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hval : n - 1 - a.val = n - 1 - b.val := congrArg Fin.val (R.col_injective hab)
      ext; omega
  have hcard : (S \ U).card = stepHeight δ.1 i := by
    have hS : S.card = stepHeight δ.1 (downStepPos δ r) + r.val := by
      simpa [S, Finset.card_range] using watsonRowWidth_eq_stepHeight_add δ r
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    rw [hr] at hS
    omega
  refine ⟨((S \ U).filter (· < c)).card, ?_⟩
  rw [← hcard]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨c, hcSU, fun h ↦ (Finset.mem_filter.mp h).2.false⟩)

private lemma greedyRookStep_last {n : ℕ} (δ : DyckPath (2 * n) 0 0)
    (lam : MotzkinLabeling δ.1) (k : ℕ) (hk : k + 1 ≤ n) :
    let r : Fin n := ⟨k, hk⟩
    let prev := greedyRookStep δ lam k (Nat.le_of_lt hk)
    let S : Finset ℕ := Finset.range (watsonRowWidth δ r)
    let U : Finset ℕ := Finset.univ.image prev.col
    ∃ hcard : (S \ U).card = stepHeight δ.1 (downStepPos δ r),
      (greedyRookStep δ lam (k + 1) hk).col (Fin.last k) =
        (S \ U).orderEmbOfFin hcard (lam (downStepPos δ r) (step_downStepPos δ r)) := by
  refine ⟨?_, ?_⟩
  · have hsub : Finset.univ.image (greedyRookStep δ lam k (Nat.le_of_lt hk)).col ⊆
        Finset.range (watsonRowWidth δ ⟨k, hk⟩) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [Finset.mem_range]
      have hj : j.val < n := lt_of_lt_of_le j.isLt (Nat.le_of_lt hk)
      exact lt_of_lt_of_le ((greedyRookStep δ lam k (Nat.le_of_lt hk)).lt_width j)
        (watsonRowWidth_mono δ (Fin.mk_le_mk.mpr (by omega : j.val ≤ k) :
          (⟨j.val, hj⟩ : Fin n) ≤ ⟨k, hk⟩))
    have hU : (Finset.univ.image (greedyRookStep δ lam k (Nat.le_of_lt hk)).col).card = k := by
      rw [Finset.card_image_of_injective _ (greedyRookStep δ lam k (Nat.le_of_lt hk)).inj,
        Finset.card_univ, Fintype.card_fin]
    have hS : (Finset.range (watsonRowWidth δ ⟨k, hk⟩)).card =
        stepHeight δ.1 (downStepPos δ ⟨k, hk⟩) + k := by
      simpa [Finset.card_range] using watsonRowWidth_eq_stepHeight_add δ ⟨k, hk⟩
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  · simp [greedyRookStep]

private lemma rookPlacementToLabeling_greedy {n : ℕ} (δ : DyckPath (2 * n) 0 0)
    (lam : MotzkinLabeling δ.1) (i : Fin (2 * n)) (hi : δ.1.step i = .down) :
    rookPlacementToLabeling δ (labelingToRookPlacement δ lam) i hi = lam i hi := by
  unfold rookPlacementToLabeling
  rcases hrank : downStepRank δ hi with ⟨r, hr⟩
  have hri : r.val < n := r.isLt
  have hcol : ∀ (j : Fin r.val),
      (labelingToRookPlacement δ lam).col ⟨n - 1 - j.val, by omega⟩ =
        (greedyRookStep δ lam r.val (Nat.le_of_lt r.isLt)).col j := by
    intro j
    have hj : j.val < r.val := j.isLt
    simp only [labelingToRookPlacement]
    have heq : (⟨n - 1 - (n - 1 - j.val), by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := by
      ext; dsimp only; omega
    have h1 := greedyRookStep_col_eq δ lam (Nat.le_of_lt r.isLt) le_rfl (Nat.le_of_lt r.isLt) j
    convert h1 using 2
  have hc : (labelingToRookPlacement δ lam).col ⟨n - 1 - r.val, by omega⟩ =
      (greedyRookStep δ lam (r.val + 1) r.isLt).col (Fin.last r.val) := by
    simp only [labelingToRookPlacement]
    have h1 := greedyRookStep_col_eq δ lam r.isLt le_rfl r.isLt (Fin.last r.val)
    convert h1 using 2
    ext; simp; omega
  obtain ⟨hcard, hlast⟩ := greedyRookStep_last δ lam r.val r.isLt
  have hU_eq : (Finset.univ : Finset (Fin r.val)).image
        (fun j ↦ (labelingToRookPlacement δ lam).col ⟨n - 1 - j.val, by omega⟩) =
      Finset.univ.image (greedyRookStep δ lam r.val (Nat.le_of_lt r.isLt)).col := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hcol j ▸ hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, (hcol j).symm ▸ hj⟩⟩
  rw [Fin.ext_iff]
  dsimp only
  rw [hc, hlast]
  have hemb := card_filter_lt_orderEmbOfFin hcard (lam (downStepPos δ r) (step_downStepPos δ r))
  simp_rw [hU_eq]
  rw [hemb]
  subst hr
  rfl

private lemma greedyRookStep_rookPlacement {n : ℕ} (δ : DyckPath (2 * n) 0 0)
    (R : FullRookPlacement (watsonYoungDiagram δ) n) :
    ∀ (k : ℕ) (hk : k ≤ n) (j : Fin k),
      (greedyRookStep δ (rookPlacementToLabeling δ R) k hk).col j =
        R.col ⟨n - 1 - j.val, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _ j; exact j.elim0
  | succ k ih =>
    intro hk j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · obtain ⟨hcard, hlast⟩ := greedyRookStep_last δ (rookPlacementToLabeling δ R) k hk
      rw [hlast]
      set r : Fin n := ⟨k, hk⟩
      have hU_eq : Finset.univ.image (greedyRookStep δ (rookPlacementToLabeling δ R) k
            (Nat.le_of_lt hk)).col =
          (Finset.univ : Finset (Fin r.val)).image
            (fun j' ↦ R.col ⟨n - 1 - j'.val, by omega⟩) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha⟩
          exact ⟨a, (ih (Nat.le_of_lt hk) a).symm ▸ ha⟩
        · rintro ⟨a, ha⟩
          exact ⟨a, (ih (Nat.le_of_lt hk) a) ▸ ha⟩
      let S : Finset ℕ := Finset.range (watsonRowWidth δ r)
      let U : Finset ℕ := (Finset.univ : Finset (Fin r.val)).image
        fun j' ↦ R.col ⟨n - 1 - j'.val, by omega⟩
      let c : ℕ := R.col ⟨n - 1 - r.val, by omega⟩
      have hcS : c ∈ S := by
        rw [Finset.mem_range]
        have hmem := (mem_watsonYoungDiagram_iff δ (n - 1 - r.val) c).mp
          (R.mem_diagram ⟨n - 1 - r.val, by omega⟩)
        have heq : (⟨n - 1 - (n - 1 - r.val), by omega⟩ : Fin n) = r := by
          ext; dsimp only; change n - 1 - (n - 1 - k) = k; omega
        simpa [heq] using hmem.2
      have hcU : c ∉ U := by
        intro hcU
        rcases Finset.mem_image.mp hcU with ⟨a, _, ha⟩
        have hval : n - 1 - a.val = n - 1 - r.val := congrArg Fin.val (R.col_injective ha)
        omega
      have hcSU : c ∈ S \ U := Finset.mem_sdiff.mpr ⟨hcS, hcU⟩
      have hval : (rookPlacementToLabeling δ R (downStepPos δ r) (step_downStepPos δ r)).val =
          ((S \ U).filter (· < c)).card := by
        unfold rookPlacementToLabeling
        rcases hrk : downStepRank δ (step_downStepPos δ r) with ⟨r', hr'⟩
        have hr'r : r' = r := (downStepPos δ).injective hr'
        subst hr'r
        rfl
      have hcard' : (S \ U).card = stepHeight δ.1 (downStepPos δ r) := by
        simpa [S, U, ← hU_eq] using hcard
      have hord := orderEmbOfFin_card_filter_lt hcard' hcSU
      have hemb_eq :
          (Finset.range (watsonRowWidth δ r) \
            Finset.univ.image (greedyRookStep δ (rookPlacementToLabeling δ R) k
              (Nat.le_of_lt hk)).col).orderEmbOfFin hcard
              (rookPlacementToLabeling δ R (downStepPos δ r) (step_downStepPos δ r)) =
          (S \ U).orderEmbOfFin hcard'
            ⟨((S \ U).filter (· < c)).card, by
              rw [← hcard']
              exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset
                (Finset.filter_subset _ _)).mpr
                ⟨c, hcSU, fun h ↦ (Finset.mem_filter.mp h).2.false⟩)⟩ := by
        apply orderEmbOfFin_eq_of_eq
        · rw [hU_eq]
        · exact Fin.ext hval
      rw [hemb_eq, hord]
      rfl
    · rw [greedyRookStep_castSucc]
      exact ih (Nat.le_of_lt hk) j'

/-- Explicit bijection between labeled Dyck paths of length `2 * n` and pairs `(δ, R)` where
`δ : DyckPath (2 * n) 0 0` and `R` is a full rook placement on `watsonYoungDiagram δ`
(`arXiv1.tex:490-496`). -/
noncomputable def labeledDyckPathEquivRookPlacement (n : ℕ) :
    LabeledDyckPath n ≃ Σ δ : DyckPath (2 * n) 0 0, FullRookPlacement (watsonYoungDiagram δ) n where
  toFun p := ⟨p.path, labelingToRookPlacement p.path p.label⟩
  invFun x := ⟨x.1, rookPlacementToLabeling x.1 x.2⟩
  left_inv p := by
    rcases p with ⟨δ, lam⟩
    refine LabeledDyckPath.ext rfl (heq_of_eq (funext fun i ↦ funext fun h ↦ ?_))
    exact rookPlacementToLabeling_greedy δ lam i h
  right_inv x := by
    obtain ⟨δ, R⟩ := x
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext i
    have hi : i.val < n := i.isLt
    simp only [labelingToRookPlacement]
    have h := greedyRookStep_rookPlacement δ R n le_rfl ⟨n - 1 - i.val, by omega⟩
    have heq : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := by
      ext; dsimp only; omega
    simpa [heq] using h

end Papers.arxiv_2106_06021

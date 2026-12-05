module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "C-MinHash:
   Practically Reducing Two Permutations to Just One", arXiv:2109.04595,
   https://arxiv.org/abs/2109.04595. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04595.OnePermCount
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Expectation Formula for C-MinHash-$(\pi,\pi)$ (Theorem 3.1)

This module proves Theorem 3.1 (``, `main.tex:277-299`) and the estimator
expectation identity Eq. (`\ref{est:1-perm}`, `main.tex:266`) of Xiaoyun Li and Ping Li,
*C-MinHash: Practically Reducing Two Permutations to Just One* (`arXiv:2109.04595`), by
averaging the fixed-complement conditional collision fractions from `OnePermCount` over the
6-cell hypergeometric complement subsets `C \in \mathrm{setFiber}(z)`.

## Main results

* `Papers.arxiv_2109_04595.cMinHashOnePerm_collisionProb_eq`:
  exact expectation `\mathbb{E}[\mathbbm{1}_k]` (repaired Theorem 3.1).
* `Papers.arxiv_2109_04595.cMinHashOnePermEstimator_expect_eq_avg`:
  expectation of `\hat J_{\pi,\pi}` as the average of the `K` shift collision probabilities.
* `Papers.arxiv_2109_04595.cMinHashOnePermEstimator_expect_eq`:
  exact expectation `\mathbb{E}[\hat J_{\pi,\pi}]` via Theorem 3.1.
-/

public section

namespace Papers.arxiv_2109_04595

open MeasureTheory Finset
open scoped BigOperators

section PowersetAveraging

variable {D : ℕ}

/-- The fiber of `(D - f)`-subsets `C ⊆ Fin D` having 6-cell count vector `z`. -/
private def setFiber (v w : Fin D → Bool) (k : ℕ) (j : Fin D)
    (z : Side × LocType → ℕ) : Finset (Finset (Fin D)) :=
  (Finset.univ.powersetCard (D - unionCard v w)).filter fun C ↦ countVecOfSet v w k j C = z

/-- Cardinality of `z`-subsets of `S` avoiding two distinct elements `x ≠ y ∈ S`. -/
private theorem card_powersetCard_notMem_two {α : Type*} [DecidableEq α] {S : Finset α}
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (z : ℕ) :
    ((S.powersetCard z).filter fun C ↦ x ∉ C ∧ y ∉ C).card = (S.card - 2).choose z := by
  have heq : (S.powersetCard z).filter (fun C ↦ x ∉ C ∧ y ∉ C) =
      ((S.erase x).erase y).powersetCard z := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  rw [heq, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
    Finset.card_erase_of_mem hx, Nat.sub_sub]

/-- Cardinality of `z`-subsets of `S` avoiding `x ∈ S` and containing `y ∈ S` (`x ≠ y`). -/
private theorem card_powersetCard_notMem_and_mem {α : Type*} [DecidableEq α] {S : Finset α}
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (z : ℕ) :
    ((S.powersetCard z).filter fun C ↦ x ∉ C ∧ y ∈ C).card =
      if z = 0 then 0 else (S.card - 2).choose (z - 1) := by
  have heq : (S.powersetCard z).filter (fun C ↦ x ∉ C ∧ y ∈ C) =
      ((S.erase x).powersetCard z).filter (fun C ↦ y ∈ C) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  rw [heq, card_powersetCard_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
    Finset.card_erase_of_mem hx, Nat.sub_sub]

/-- Bijection between `setFiber v w k j z` (filtered by cellwise predicates `P c`) and the
6-fold Cartesian product of filtered cell powersets. -/
private theorem card_setFiber_filter_pi {v w : Fin D → Bool} {k : ℕ} {j : Fin D}
    {z : Side × LocType → ℕ} (hz : z ∈ thetaDomain v w k j)
    (P : (Side × LocType) → Finset (Fin D) → Prop) [∀ c, DecidablePred (P c)] :
    ((setFiber v w k j z).filter fun C ↦ ∀ c, P c (C ∩ cell v w k j c)).card =
      ∏ c : Side × LocType, (((cell v w k j c).powersetCard (z c)).filter (P c)).card := by
  classical
  let prodSet : Finset (∀ _ : Side × LocType, Finset (Fin D)) :=
    Fintype.piFinset fun c ↦ ((cell v w k j c).powersetCard (z c)).filter (P c)
  have hbij : ((setFiber v w k j z).filter fun C ↦ ∀ c, P c (C ∩ cell v w k j c)).card =
      prodSet.card := by
    refine Finset.card_bij'
      (fun C _ c ↦ C ∩ cell v w k j c)
      (fun f _ ↦ Finset.univ.biUnion f)
      ?_ ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, setFiber, Finset.mem_powersetCard] at hC
      rw [Fintype.mem_piFinset]
      intro c
      have hzc : (C ∩ cell v w k j c).card = z c := by
        have := congrFun hC.1.2 c
        rwa [countVecOfSet_apply] at this
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hzc⟩, hC.2 c⟩
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      have hfsub : ∀ c, f c ⊆ cell v w k j c := fun c ↦
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf c)).1).1
      have hfcard : ∀ c, (f c).card = z c := fun c ↦
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf c)).1).2
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Side × LocType)) f := by
        intro c₁ _ c₂ _ hne
        dsimp only [Function.onFun]
        exact Disjoint.mono (hfsub c₁) (hfsub c₂)
          (pairwiseDisjoint_cell v w k j (Finset.mem_univ c₁) (Finset.mem_univ c₂) hne)
      have hinter : ∀ c, (Finset.univ.biUnion f) ∩ cell v w k j c = f c := by
        intro c
        ext x
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨c', hxc'⟩, hxc⟩
          have hceq : c' = c := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (pairwiseDisjoint_cell v w k j (Finset.mem_univ c') (Finset.mem_univ c) hne)
              (hfsub c' hxc') hxc
          rwa [hceq] at hxc'
        · intro hxc; exact ⟨⟨c, hxc⟩, hfsub c hxc⟩
      simp only [Finset.mem_filter, setFiber, Finset.mem_powersetCard]
      refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun c _ ↦ hfcard c,
          (mem_thetaDomain.mp hz).1]
      · ext c; rw [countVecOfSet_apply, hinter c, hfcard c]
      · intro c; rw [hinter c]; exact (Finset.mem_filter.mp (hf c)).2
    · intro C _
      rw [← Finset.inter_biUnion, biUnion_cell, Finset.inter_univ]
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      have hfsub : ∀ c, f c ⊆ cell v w k j c := fun c ↦
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf c)).1).1
      ext c x
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨c', hxc'⟩, hxc⟩
        have hceq : c' = c := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (pairwiseDisjoint_cell v w k j (Finset.mem_univ c') (Finset.mem_univ c) hne)
            (hfsub c' hxc') hxc
        rwa [hceq] at hxc'
      · intro hxc; exact ⟨⟨c, hxc⟩, hfsub c hxc⟩
  rw [hbij, Fintype.card_piFinset]

/-- Cardinality of `setFiber` filtered by a single cell predicate `P₀` on `c₀`, expressed as a
fraction of `∏ c, (classCounts c).choose (z c)`. -/
private theorem card_setFiber_filter_one {v w : Fin D → Bool} {k : ℕ} {j : Fin D}
    {z : Side × LocType → ℕ} (hz : z ∈ thetaDomain v w k j)
    (c₀ : Side × LocType) (P₀ : Finset (Fin D) → Prop) [DecidablePred P₀] :
    (((setFiber v w k j z).filter fun C ↦ P₀ (C ∩ cell v w k j c₀)).card : ℝ) =
      ((((cell v w k j c₀).powersetCard (z c₀)).filter P₀).card : ℝ) /
        (((classCounts v w k j c₀).choose (z c₀) : ℕ) : ℝ) *
        ∏ c : Side × LocType, ((classCounts v w k j c).choose (z c) : ℝ) := by
  classical
  let P : (Side × LocType) → Finset (Fin D) → Prop := fun c S ↦ if c = c₀ then P₀ S else True
  have heq : (setFiber v w k j z).filter (fun C ↦ P₀ (C ∩ cell v w k j c₀)) =
      (setFiber v w k j z).filter (fun C ↦ ∀ c, P c (C ∩ cell v w k j c)) := by
    ext C
    simp only [Finset.mem_filter, P]
    exact ⟨fun ⟨hC, hP⟩ ↦ ⟨hC, fun c ↦ by by_cases hc : c = c₀ <;> simp [hc, hP]⟩,
      fun ⟨hC, hP⟩ ↦ ⟨hC, by simpa using hP c₀⟩⟩
  rw [heq, card_setFiber_filter_pi hz P, Nat.cast_prod]
  have hne : ∀ c : Side × LocType, ((classCounts v w k j c).choose (z c) : ℝ) ≠ 0 := fun c ↦
    Nat.cast_ne_zero.mpr (Nat.choose_pos ((mem_thetaDomain.mp hz).2 c)).ne'
  rw [← Finset.mul_prod_erase Finset.univ (fun c ↦ ((classCounts v w k j c).choose (z c) : ℝ))
      (Finset.mem_univ c₀),
    ← Finset.mul_prod_erase Finset.univ
      (fun c ↦ ((((cell v w k j c).powersetCard (z c)).filter (P c)).card : ℝ))
      (Finset.mem_univ c₀)]
  have herase : ∏ c ∈ Finset.univ.erase c₀,
      ((((cell v w k j c).powersetCard (z c)).filter (P c)).card : ℝ) =
      ∏ c ∈ Finset.univ.erase c₀, ((classCounts v w k j c).choose (z c) : ℝ) := by
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hne' : c ≠ c₀ := (Finset.mem_erase.mp hc).1
    simp [P, hne', classCounts_eq]
  rw [herase]
  simp only [P, ↓reduceIte]
  field_simp [hne c₀]

/-- Cardinality of `setFiber` filtered by two predicates on distinct cells `c₁ ≠ c₂`. -/
private theorem card_setFiber_filter_two {v w : Fin D → Bool} {k : ℕ} {j : Fin D}
    {z : Side × LocType → ℕ} (hz : z ∈ thetaDomain v w k j)
    {c₁ c₂ : Side × LocType} (hcne : c₁ ≠ c₂)
    (P₁ P₂ : Finset (Fin D) → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    (((setFiber v w k j z).filter fun C ↦
        P₁ (C ∩ cell v w k j c₁) ∧ P₂ (C ∩ cell v w k j c₂)).card : ℝ) =
      (((((cell v w k j c₁).powersetCard (z c₁)).filter P₁).card : ℝ) /
        (((classCounts v w k j c₁).choose (z c₁) : ℕ) : ℝ)) *
      (((((cell v w k j c₂).powersetCard (z c₂)).filter P₂).card : ℝ) /
        (((classCounts v w k j c₂).choose (z c₂) : ℕ) : ℝ)) *
        ∏ c : Side × LocType, ((classCounts v w k j c).choose (z c) : ℝ) := by
  classical
  let P : (Side × LocType) → Finset (Fin D) → Prop := fun c S ↦
    if c = c₁ then P₁ S else if c = c₂ then P₂ S else True
  have heq : (setFiber v w k j z).filter
        (fun C ↦ P₁ (C ∩ cell v w k j c₁) ∧ P₂ (C ∩ cell v w k j c₂)) =
      (setFiber v w k j z).filter (fun C ↦ ∀ c, P c (C ∩ cell v w k j c)) := by
    ext C
    simp only [Finset.mem_filter, P]
    refine ⟨fun ⟨hC, h1, h2⟩ ↦ ⟨hC, fun c ↦ ?_⟩, fun ⟨hC, h⟩ ↦ ⟨hC, ?_, ?_⟩⟩
    · by_cases h1' : c = c₁
      · subst h1'; simpa using h1
      · by_cases h2' : c = c₂
        · subst h2'; simpa [h1'] using h2
        · simp [h1', h2']
    · simpa using h c₁
    · simpa [hcne.symm] using h c₂
  rw [heq, card_setFiber_filter_pi hz P, Nat.cast_prod]
  have hne : ∀ c : Side × LocType, ((classCounts v w k j c).choose (z c) : ℝ) ≠ 0 := fun c ↦
    Nat.cast_ne_zero.mpr (Nat.choose_pos ((mem_thetaDomain.mp hz).2 c)).ne'
  have hc2_mem : c₂ ∈ Finset.univ.erase c₁ := Finset.mem_erase.mpr ⟨hcne.symm, Finset.mem_univ c₂⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun c ↦ ((classCounts v w k j c).choose (z c) : ℝ))
      (Finset.mem_univ c₁),
    ← Finset.mul_prod_erase (Finset.univ.erase c₁)
      (fun c ↦ ((classCounts v w k j c).choose (z c) : ℝ)) hc2_mem,
    ← Finset.mul_prod_erase Finset.univ
      (fun c ↦ ((((cell v w k j c).powersetCard (z c)).filter (P c)).card : ℝ))
      (Finset.mem_univ c₁),
    ← Finset.mul_prod_erase (Finset.univ.erase c₁)
      (fun c ↦ ((((cell v w k j c).powersetCard (z c)).filter (P c)).card : ℝ)) hc2_mem]
  have herase : ∏ c ∈ (Finset.univ.erase c₁).erase c₂,
      ((((cell v w k j c).powersetCard (z c)).filter (P c)).card : ℝ) =
      ∏ c ∈ (Finset.univ.erase c₁).erase c₂, ((classCounts v w k j c).choose (z c) : ℝ) := by
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hne2 : c ≠ c₂ := (Finset.mem_erase.mp hc).1
    have hne1 : c ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    simp [P, hne1, hne2, classCounts_eq]
  rw [herase]
  simp only [P, ↓reduceIte, hcne.symm]
  field_simp [hne c₁, hne c₂]

/-- Averaging `1_{i ∉ C}` over `setFiber v w k j z` for `i ∈ cell v w k j c₀`. -/
private theorem sum_setFiber_notMem {v w : Fin D → Bool} {k : ℕ} {j i : Fin D}
    {z : Side × LocType → ℕ} (hz : z ∈ thetaDomain v w k j)
    {c₀ : Side × LocType} (hi : i ∈ cell v w k j c₀) :
    (((setFiber v w k j z).filter fun C ↦ i ∉ C).card : ℝ) =
      (1 - (z c₀ : ℝ) / (classCounts v w k j c₀ : ℝ)) *
        ∏ c : Side × LocType, ((classCounts v w k j c).choose (z c) : ℝ) := by
  have heq : (setFiber v w k j z).filter (fun C ↦ i ∉ C) =
      (setFiber v w k j z).filter (fun C ↦ i ∉ C ∩ cell v w k j c₀) := by
    ext C; simp [hi]
  rw [heq, card_setFiber_filter_one hz c₀ (fun S ↦ i ∉ S),
    card_powersetCard_notMem hi, ← classCounts_eq,
    choose_sub_one_div_choose (by rw [classCounts_eq]; exact Finset.card_pos.mpr ⟨i, hi⟩)
      ((mem_thetaDomain.mp hz).2 c₀)]

/-- Averaging `1_{i ∉ C ∧ y ∉ C}` over `setFiber v w k j z` when `i, y` lie in distinct cells. -/
private theorem sum_setFiber_notMem_notMem_diff {v w : Fin D → Bool} {k : ℕ} {j i y : Fin D}
    {z : Side × LocType → ℕ} (hz : z ∈ thetaDomain v w k j)
    {c₁ c₂ : Side × LocType} (hcne : c₁ ≠ c₂)
    (hi : i ∈ cell v w k j c₁) (hy : y ∈ cell v w k j c₂) :
    (((setFiber v w k j z).filter fun C ↦ i ∉ C ∧ y ∉ C).card : ℝ) =
      (1 - (z c₁ : ℝ) / (classCounts v w k j c₁ : ℝ)) *
      (1 - (z c₂ : ℝ) / (classCounts v w k j c₂ : ℝ)) *
        ∏ c : Side × LocType, ((classCounts v w k j c).choose (z c) : ℝ) := by
  have heq : (setFiber v w k j z).filter (fun C ↦ i ∉ C ∧ y ∉ C) =
      (setFiber v w k j z).filter
        (fun C ↦ i ∉ C ∩ cell v w k j c₁ ∧ y ∉ C ∩ cell v w k j c₂) := by
    ext C; simp [hi, hy]
  rw [heq, card_setFiber_filter_two hz hcne (fun S ↦ i ∉ S) (fun S ↦ y ∉ S),
    card_powersetCard_notMem hi, card_powersetCard_notMem hy,
    ← classCounts_eq, ← classCounts_eq,
    choose_sub_one_div_choose (by rw [classCounts_eq]; exact Finset.card_pos.mpr ⟨i, hi⟩)
      ((mem_thetaDomain.mp hz).2 c₁),
    choose_sub_one_div_choose (by rw [classCounts_eq]; exact Finset.card_pos.mpr ⟨y, hy⟩)
      ((mem_thetaDomain.mp hz).2 c₂)]

/-- Averaging `1_{i ∉ C ∧ y ∈ C}` over `setFiber v w k j z` when `i, y` lie in distinct cells. -/
private theorem sum_setFiber_notMem_mem_diff {v w : Fin D → Bool} {k : ℕ} {j i y : Fin D}
    {z : Side × LocType → ℕ} (hz : z ∈ thetaDomain v w k j)
    {c₁ c₂ : Side × LocType} (hcne : c₁ ≠ c₂)
    (hi : i ∈ cell v w k j c₁) (hy : y ∈ cell v w k j c₂) :
    (((setFiber v w k j z).filter fun C ↦ i ∉ C ∧ y ∈ C).card : ℝ) =
      (1 - (z c₁ : ℝ) / (classCounts v w k j c₁ : ℝ)) *
      ((z c₂ : ℝ) / (classCounts v w k j c₂ : ℝ)) *
        ∏ c : Side × LocType, ((classCounts v w k j c).choose (z c) : ℝ) := by
  have heq : (setFiber v w k j z).filter (fun C ↦ i ∉ C ∧ y ∈ C) =
      (setFiber v w k j z).filter
        (fun C ↦ i ∉ C ∩ cell v w k j c₁ ∧ y ∈ C ∩ cell v w k j c₂) := by
    ext C; simp [hi, hy]
  rw [heq, card_setFiber_filter_two hz hcne (fun S ↦ i ∉ S) (fun S ↦ y ∈ S),
    card_powersetCard_notMem hi, card_powersetCard_mem hy,
    ← classCounts_eq, ← classCounts_eq,
    choose_sub_one_div_choose (by rw [classCounts_eq]; exact Finset.card_pos.mpr ⟨i, hi⟩)
      ((mem_thetaDomain.mp hz).2 c₁),
    apply_ite (Nat.cast (R := ℝ)),
    choose_sub_one_sub_one_div_choose (by rw [classCounts_eq]; exact Finset.card_pos.mpr ⟨y, hy⟩)
      ((mem_thetaDomain.mp hz).2 c₂)]

/-- Averaging `1_{i ∉ C ∧ y ∉ C}` over `setFiber v w k j z` when `i ≠ y` lie in the same cell. -/
private theorem sum_setFiber_notMem_notMem_same {v w : Fin D → Bool} {k : ℕ} {j i y : Fin D}
    {z : Side × LocType → ℕ} (hz : z ∈ thetaDomain v w k j)
    {c₀ : Side × LocType} (hi : i ∈ cell v w k j c₀) (hy : y ∈ cell v w k j c₀) (hne : i ≠ y) :
    (((setFiber v w k j z).filter fun C ↦ i ∉ C ∧ y ∉ C).card : ℝ) =
      (1 - (z c₀ : ℝ) / (classCounts v w k j c₀ : ℝ)) *
      (1 - (z c₀ : ℝ) / ((classCounts v w k j c₀ - 1 : ℕ) : ℝ)) *
        ∏ c : Side × LocType, ((classCounts v w k j c).choose (z c) : ℝ) := by
  have heq : (setFiber v w k j z).filter (fun C ↦ i ∉ C ∧ y ∉ C) =
      (setFiber v w k j z).filter
        (fun C ↦ i ∉ C ∩ cell v w k j c₀ ∧ y ∉ C ∩ cell v w k j c₀) := by
    ext C; simp [hi, hy]
  have h2 : 2 ≤ classCounts v w k j c₀ := by
    rw [classCounts_eq]
    exact Finset.one_lt_card.mpr ⟨i, hi, y, hy, hne⟩
  rw [heq, card_setFiber_filter_one hz c₀ (fun S ↦ i ∉ S ∧ y ∉ S),
    card_powersetCard_notMem_two hi hy hne, ← classCounts_eq,
    choose_sub_two_div_choose h2 ((mem_thetaDomain.mp hz).2 c₀)]

/-- Averaging `1_{i ∉ C ∧ y ∈ C}` over `setFiber v w k j z` when `i ≠ y` lie in the same cell. -/
private theorem sum_setFiber_notMem_mem_same {v w : Fin D → Bool} {k : ℕ} {j i y : Fin D}
    {z : Side × LocType → ℕ} (hz : z ∈ thetaDomain v w k j)
    {c₀ : Side × LocType} (hi : i ∈ cell v w k j c₀) (hy : y ∈ cell v w k j c₀) (hne : i ≠ y) :
    (((setFiber v w k j z).filter fun C ↦ i ∉ C ∧ y ∈ C).card : ℝ) =
      ((z c₀ : ℝ) / (classCounts v w k j c₀ : ℝ)) *
      (((classCounts v w k j c₀ - z c₀ : ℕ) : ℝ) / ((classCounts v w k j c₀ - 1 : ℕ) : ℝ)) *
        ∏ c : Side × LocType, ((classCounts v w k j c).choose (z c) : ℝ) := by
  have heq : (setFiber v w k j z).filter (fun C ↦ i ∉ C ∧ y ∈ C) =
      (setFiber v w k j z).filter
        (fun C ↦ i ∉ C ∩ cell v w k j c₀ ∧ y ∈ C ∩ cell v w k j c₀) := by
    ext C; simp [hi, hy]
  have h2 : 2 ≤ classCounts v w k j c₀ := by
    rw [classCounts_eq]
    exact Finset.one_lt_card.mpr ⟨i, hi, y, hy, hne⟩
  rw [heq, card_setFiber_filter_one hz c₀ (fun S ↦ i ∉ S ∧ y ∈ S),
    card_powersetCard_notMem_and_mem hi hy hne, ← classCounts_eq,
    apply_ite (Nat.cast (R := ℝ)),
    choose_sub_two_sub_one_div_choose h2 ((mem_thetaDomain.mp hz).2 c₀)]

/-- Sum of `indHash v w k j p * g p` collapses to `g (locVec v w ((circShift D k).symm j))`. -/
private theorem sum_indHash_mul (v w : Fin D → Bool) (k : ℕ) (j : Fin D) (g : LocType → ℝ) :
    ∑ p : LocType, indHash v w k j p * g p = g (locVec v w ((circShift D k).symm j)) := by
  rw [Finset.sum_eq_single (locVec v w ((circShift D k).symm j))]
  · simp [indHash_eq]
  · intro p _ hp; simp [indHash_eq, hp.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

end PowersetAveraging

section TheoremMeanM2

variable {D : ℕ}

/-- **Theorem 3.1 (``, repaired)**: exact collision probability
`\mathbb{E}[\mathbbm{1}_k]` of the `k`-th hash of C-MinHash-$(\pi,\pi)$ for any binary vectors
`\bm v, \bm w \in \{0,1\}^D` with `f = |\mathrm{support}(\bm v) \cup \mathrm{support}(\bm w)| > 0`
and any shift `k : \mathbb{N}`.

This proves the repaired formula restoring `j = i^*` in Case 1b (Appendix A Eq. `\ref{thm4-1=}`,
`main.tex:897`) and the `q = 3, j > i^*` branch (Appendix A Eq. `\ref{thm4-3>}`, `main.tex:964`),
summed over all `j \in \mathrm{Fin}\ D` (corresponding to `1 \le j \le D` in 1-based indexing). -/
theorem cMinHashOnePerm_collisionProb_eq {v w : Fin D → Bool} (hf : 0 < unionCard v w) (k : ℕ) :
    ∫ π, collisionInd (cMinHashOnePermVal k π v) (cMinHashOnePermVal k π w)
        ∂(onePermMeasure D) =
      theoremMeanM2RHS v w k := by
  classical
  have hD_pos : 0 < D := lt_of_lt_of_le hf (unionCard_le_dim v w)
  have hf_le : unionCard v w ≤ D := unionCard_le_dim v w
  rw [onePermMeasure_eq_discreteUniform]
  simp_rw [collisionInd_eq_ite]
  rw [integral_discreteUniform_ite, Fintype.card_perm, Fintype.card_fin]
  -- Partition colliding permutations by the unique `(j, i)` satisfying `collEvent v w k j i π`.
  have hcoll_card : (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
        cMinHashOnePermVal k π v = cMinHashOnePermVal k π w).card =
      ∑ j : Fin D, ∑ i : Fin D,
        (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ collEvent v w k j i π).card := by
    have hunion : (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
          cMinHashOnePermVal k π v = cMinHashOnePermVal k π w) =
        (Finset.univ : Finset (Fin D × Fin D)).biUnion fun ji ↦
          Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ collEvent v w k ji.1 ji.2 π := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Prod.exists]
      exact cMinHashOnePerm_eq_iff_exists_collEvent hf k π
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin D × Fin D)) : Set (Fin D × Fin D))
        (fun ji ↦ Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ collEvent v w k ji.1 ji.2 π) := by
      intro ji₁ _ ji₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro π h₁ h₂
      obtain ⟨hj, hi⟩ := collEvent_unique (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
      exact hne (Prod.ext hj hi)
    rw [hunion, Finset.card_biUnion hdisj, ← Finset.univ_product_univ, Finset.sum_product]
  rw [hcoll_card, Nat.cast_sum, Finset.sum_div, theoremMeanM2RHS_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  -- Factor `D! = D.choose (D - f) * ((D - f)! * f!)`.
  set f := unionCard v w
  have hDfac : (D.factorial : ℝ) =
      (D.choose (D - f) : ℝ) * (((D - f).factorial * f.factorial : ℕ) : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le D f)
    rw [show D - (D - f) = f from by omega] at hnat
    have hnat' : D.choose (D - f) * ((D - f).factorial * f.factorial) = D.factorial := by
      linarith
    exact_mod_cast hnat'.symm
  -- Partition `Equiv.Perm (Fin D)` by `C = mBackCompl v w k π` and then by `z`.
  have hinner : ∀ i : Fin D,
      ((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ collEvent v w k j i π).card : ℝ) /
          (D.factorial : ℝ) =
        ∑ z ∈ thetaDomain v w k j,
          (1 / (D.choose (D - f) : ℝ)) *
            ∑ C ∈ setFiber v w k j z,
              (((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
                  mBackCompl v w k π = C).filter fun π ↦ collEvent v w k j i π).card : ℝ) /
                (((D - f).factorial * f.factorial : ℕ) : ℝ) := by
    intro i
    have hpartC : (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ collEvent v w k j i π).card =
        ∑ C ∈ Finset.univ.powersetCard (D - f),
          ((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
            mBackCompl v w k π = C).filter fun π ↦ collEvent v w k j i π).card := by
      have hunion : (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦ collEvent v w k j i π) =
          (Finset.univ.powersetCard (D - f)).biUnion fun C ↦
            (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
              mBackCompl v w k π = C).filter fun π ↦ collEvent v w k j i π := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard, Finset.subset_univ]
        exact ⟨fun h ↦ ⟨mBackCompl v w k π, card_mBackCompl v w k π, rfl, h⟩,
          fun ⟨_, _, _, h⟩ ↦ h⟩
      have hdisj : Set.PairwiseDisjoint
          ((Finset.univ.powersetCard (D - f) : Finset (Finset (Fin D))) : Set (Finset (Fin D)))
          (fun C ↦ (Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
            mBackCompl v w k π = C).filter fun π ↦ collEvent v w k j i π) := by
        intro C₁ _ C₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro π h₁ h₂
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
        exact hne (h1.symm.trans h2)
      rw [hunion, Finset.card_biUnion hdisj]
    have hpartZ : ∀ g : Finset (Fin D) → ℝ,
        ∑ C ∈ Finset.univ.powersetCard (D - f), g C =
          ∑ z ∈ thetaDomain v w k j, ∑ C ∈ setFiber v w k j z, g C := by
      intro g
      have hunion : (Finset.univ : Finset (Fin D)).powersetCard (D - f) =
          (thetaDomain v w k j).biUnion fun z ↦ setFiber v w k j z := by
        ext C
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_biUnion,
          setFiber, Finset.mem_filter]
        exact ⟨fun hC ↦ ⟨countVecOfSet v w k j C, countVecOfSet_mem_thetaDomain hC, hC, rfl⟩,
          fun ⟨_, _, hC, _⟩ ↦ hC⟩
      have hdisj : Set.PairwiseDisjoint (thetaDomain v w k j : Set (Side × LocType → ℕ))
          (fun z ↦ setFiber v w k j z) := by
        intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro C h₁ h₂
        exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      rw [hunion, Finset.sum_biUnion hdisj]
    rw [hpartC, Nat.cast_sum, Finset.sum_div, hpartZ]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [hDfac, one_div, div_mul_eq_div_div_swap, div_eq_inv_mul]
  rw [Nat.cast_sum, Finset.sum_div, Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [← Finset.mul_sum]
  -- Evaluate the inner sum over `i : Fin D` and `C ∈ setFiber v w k j z`.
  set N : ℝ := ∏ c : Side × LocType, ((classCounts v w k j c).choose (z c) : ℝ)
  have hhp : hyperProb v w k j z = N / (D.choose (D - f) : ℝ) := hyperProb_eq_of_mem hz
  have hC_eval : ∀ i : Fin D,
      (∑ C ∈ setFiber v w k j z,
        (((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
            mBackCompl v w k π = C).filter fun π ↦ collEvent v w k j i π).card : ℝ) /
          (((D - f).factorial * f.factorial : ℕ) : ℝ)) =
      N * (if j < circShift D k i then
            (∑ p : LocType, indHash v w k j p *
              (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ) +
                (if locVec v w i = .dash then (1 : ℝ) else 0) *
                  (2 * ((z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ)) - 1))) *
              (1 - (z (.plus, locVec v w i) : ℝ) /
                (classCounts v w k j (.plus, locVec v w i) : ℝ)) *
              tildeP v w j z (locVec v w i) * jBar v w j z (locVec v w i)
          else if j = circShift D k i then
            if locVec v w i = .O then
              (1 - (z (.minus, .O) : ℝ) / (classCounts v w k j (.minus, .O) : ℝ)) *
                tildeP v w j z .O
            else 0
          else
            (match locVec v w i with
            | .O | .X =>
              indHash v w k j (locVec v w i) *
                (1 - (z (.minus, locVec v w i) : ℝ) /
                  (classCounts v w k j (.minus, locVec v w i) : ℝ)) *
                (1 - (z (.minus, locVec v w i) : ℝ) /
                  ((classCounts v w k j (.minus, locVec v w i) - 1 : ℕ) : ℝ)) +
              ∑ p ∈ Finset.univ.filter (· ≠ locVec v w i),
                indHash v w k j p *
                  (1 - (z (.minus, locVec v w i) : ℝ) /
                    (classCounts v w k j (.minus, locVec v w i) : ℝ)) *
                  (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))
            | .dash =>
              indHash v w k j .dash *
                ((z (.minus, .dash) : ℝ) / (classCounts v w k j (.minus, .dash) : ℝ)) *
                (((classCounts v w k j (.minus, .dash) - z (.minus, .dash) : ℕ) : ℝ) /
                  ((classCounts v w k j (.minus, .dash) - 1 : ℕ) : ℝ)) +
              (1 - (z (.minus, .dash) : ℝ) / (classCounts v w k j (.minus, .dash) : ℝ)) *
                ∑ p ∈ Finset.univ.filter (· ≠ LocType.dash),
                  indHash v w k j p *
                    ((z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))) *
              tildeP v w j z (locVec v w i) * jStar v w z) := by
    intro i
    set q := locVec v w i
    set y := (circShift D k).symm j
    set p₀ := locVec v w y
    have hy_cell : y ∈ cell v w k j (.minus, p₀) := by
      rw [mem_cell, mem_region_minus]
      exact ⟨by simp [y], rfl⟩
    rcases lt_trichotomy j (circShift D k i) with hlt | heq | hgt
    · -- Case `j < i^*`
      simp only [hlt, ↓reduceIte]
      have hi_cell : i ∈ cell v w k j (.plus, q) := by
        rw [mem_cell, mem_region_plus]; exact ⟨hlt, rfl⟩
      have hterm : ∀ C ∈ setFiber v w k j z,
          (((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
              mBackCompl v w k π = C).filter fun π ↦ collEvent v w k j i π).card : ℝ) /
            (((D - f).factorial * f.factorial : ℕ) : ℝ) =
          if i ∉ C ∧ (if q = .dash then y ∈ C else y ∉ C) then
            tildeP v w j z q * jBar v w j z q else 0 := by
        intro C hC
        have hC' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC).1).2
        have hcz : countVecOfSet v w k j C = z := (Finset.mem_filter.mp hC).2
        have hprob := prob_collEvent_given_C_lt (v := v) (w := w) (k := k) hlt hC'
        simpa only [hcz, q, y] using hprob
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, sum_indHash_mul]
      have hcne : (Side.plus, q) ≠ (Side.minus, p₀) := by simp
      by_cases hq : q = .dash
      · simp only [hq, ↓reduceIte]
        have havg := sum_setFiber_notMem_mem_diff hz hcne hi_cell hy_cell
        rw [hq] at havg
        rw [havg]
        ring
      · simp only [hq, ↓reduceIte]
        have havg := sum_setFiber_notMem_notMem_diff hz hcne hi_cell hy_cell
        rw [havg]
        ring
    · -- Case `j = i^*`
      have hnotlt : ¬ j < circShift D k i := by rw [heq]; exact lt_irrefl _
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt),
        ite_eq_left_of_eq_true _ _ (eq_true heq)]
      have hterm : ∀ C ∈ setFiber v w k j z,
          (((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
              mBackCompl v w k π = C).filter fun π ↦ collEvent v w k j i π).card : ℝ) /
            (((D - f).factorial * f.factorial : ℕ) : ℝ) =
          if q = .O ∧ i ∉ C then tildeP v w j z .O else 0 := by
        intro C hC
        have hC' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC).1).2
        have hcz : countVecOfSet v w k j C = z := (Finset.mem_filter.mp hC).2
        have hprob := prob_collEvent_given_C_eq (v := v) (w := w) (k := k) heq hC'
        simpa only [hcz, q] using hprob
      rw [Finset.sum_congr rfl hterm]
      by_cases hqO : q = .O
      · simp only [hqO, true_and, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
        have hi_cell : i ∈ cell v w k j (.minus, .O) := by
          rw [mem_cell, mem_region_minus]; exact ⟨le_of_eq heq.symm, hqO⟩
        rw [sum_setFiber_notMem hz hi_cell]; ring
      · simp [hqO]
    · -- Case `i^* < j`
      have hnotlt : ¬ j < circShift D k i := not_lt.mpr (le_of_lt hgt)
      have hne_j : j ≠ circShift D k i := ne_of_gt hgt
      simp only [hnotlt, hne_j, ↓reduceIte]
      have hi_cell : i ∈ cell v w k j (.minus, q) := by
        rw [mem_cell, mem_region_minus]; exact ⟨le_of_lt hgt, rfl⟩
      have hiy_ne : i ≠ y := fun h ↦ by
        have : circShift D k i = j := by rw [h]; simp [y]
        exact hne_j this.symm
      have hterm : ∀ C ∈ setFiber v w k j z,
          (((Finset.univ.filter fun π : Equiv.Perm (Fin D) ↦
              mBackCompl v w k π = C).filter fun π ↦ collEvent v w k j i π).card : ℝ) /
            (((D - f).factorial * f.factorial : ℕ) : ℝ) =
          if i ∉ C ∧ (if q = .dash then y ∈ C else y ∉ C) then
            tildeP v w j z q * jStar v w z else 0 := by
        intro C hC
        have hC' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC).1).2
        have hcz : countVecOfSet v w k j C = z := (Finset.mem_filter.mp hC).2
        have hprob := prob_collEvent_given_C_gt (v := v) (w := w) (k := k) hgt hC'
        simpa only [hcz, q, y] using hprob
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      by_cases hpq : p₀ = q
      · -- Same cell `(.minus, q)`
        have hind_eq : indHash v w k j q = 1 := by simp [indHash_eq, ← hpq, p₀, y]
        have hind_other : ∀ p ∈ Finset.univ.filter (· ≠ q), indHash v w k j p = 0 := by
          intro p hp
          have hpne : p ≠ q := (Finset.mem_filter.mp hp).2
          have hp0ne : locVec v w ((circShift D k).symm j) ≠ p := by
            change p₀ ≠ p; rw [hpq]; exact hpne.symm
          simp [indHash_eq, hp0ne]
        have hy_cell' : y ∈ cell v w k j (.minus, q) := hpq ▸ hy_cell
        cases hqv : q with
        | dash =>
          simp only [↓reduceIte]
          rw [hqv] at hi_cell hy_cell' hind_eq hind_other
          rw [sum_setFiber_notMem_mem_same hz hi_cell hy_cell' hiy_ne, hind_eq,
            Finset.sum_eq_zero fun p hp ↦ by rw [hind_other p hp, zero_mul]]
          ring
        | O =>
          simp only [reduceCtorEq, ↓reduceIte]
          rw [hqv] at hi_cell hy_cell' hind_eq hind_other
          rw [sum_setFiber_notMem_notMem_same hz hi_cell hy_cell' hiy_ne, hind_eq,
            Finset.sum_eq_zero fun p hp ↦ by rw [hind_other p hp, zero_mul, zero_mul]]
          ring
        | X =>
          simp only [reduceCtorEq, ↓reduceIte]
          rw [hqv] at hi_cell hy_cell' hind_eq hind_other
          rw [sum_setFiber_notMem_notMem_same hz hi_cell hy_cell' hiy_ne, hind_eq,
            Finset.sum_eq_zero fun p hp ↦ by rw [hind_other p hp, zero_mul, zero_mul]]
          ring
      · -- Distinct cells `(.minus, q) ≠ (.minus, p₀)`
        have hcne : (Side.minus, q) ≠ (Side.minus, p₀) := by simp [Ne.symm hpq]
        have hind_q : indHash v w k j q = 0 := by
          have hne : locVec v w ((circShift D k).symm j) ≠ q := hpq
          simp [indHash_eq, hne]
        have hsum_ne : ∀ g : LocType → ℝ,
            ∑ p ∈ Finset.univ.filter (· ≠ q), indHash v w k j p * g p = g p₀ := by
          intro g
          rw [Finset.sum_eq_single p₀]
          · simp [indHash_eq, p₀, y]
          · intro p _ hp
            have hne : locVec v w ((circShift D k).symm j) ≠ p := hp.symm
            simp [indHash_eq, hne]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hpq⟩) h
        cases hqv : q with
        | dash =>
          simp only [↓reduceIte]
          rw [hqv] at hi_cell hcne hind_q hsum_ne
          rw [sum_setFiber_notMem_mem_diff hz hcne hi_cell hy_cell, hind_q, hsum_ne]
          ring
        | O =>
          simp only [reduceCtorEq, ↓reduceIte]
          rw [hqv] at hi_cell hcne hind_q hsum_ne
          have hsum' : ∑ p ∈ Finset.univ.filter (· ≠ LocType.O),
              indHash v w k j p *
                (1 - (z (.minus, .O) : ℝ) / (classCounts v w k j (.minus, .O) : ℝ)) *
                (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ)) =
              (1 - (z (.minus, .O) : ℝ) / (classCounts v w k j (.minus, .O) : ℝ)) *
                (1 - (z (.minus, p₀) : ℝ) / (classCounts v w k j (.minus, p₀) : ℝ)) := by
            have := hsum_ne fun p ↦
              (1 - (z (.minus, .O) : ℝ) / (classCounts v w k j (.minus, .O) : ℝ)) *
                (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))
            simpa only [mul_assoc] using this
          rw [sum_setFiber_notMem_notMem_diff hz hcne hi_cell hy_cell, hind_q, hsum']
          ring
        | X =>
          simp only [reduceCtorEq, ↓reduceIte]
          rw [hqv] at hi_cell hcne hind_q hsum_ne
          have hsum' : ∑ p ∈ Finset.univ.filter (· ≠ LocType.X),
              indHash v w k j p *
                (1 - (z (.minus, .X) : ℝ) / (classCounts v w k j (.minus, .X) : ℝ)) *
                (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ)) =
              (1 - (z (.minus, .X) : ℝ) / (classCounts v w k j (.minus, .X) : ℝ)) *
                (1 - (z (.minus, p₀) : ℝ) / (classCounts v w k j (.minus, p₀) : ℝ)) := by
            have := hsum_ne fun p ↦
              (1 - (z (.minus, .X) : ℝ) / (classCounts v w k j (.minus, .X) : ℝ)) *
                (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))
            simpa only [mul_assoc] using this
          rw [sum_setFiber_notMem_notMem_diff hz hcne hi_cell hy_cell, hind_q, hsum']
          ring
  rw [Finset.sum_congr rfl fun i _ ↦ hC_eval i, ← Finset.mul_sum, hhp, div_eq_inv_mul]
  -- Partition `∑ i : Fin D` by `q = locVec v w i` and trichotomy on `j` vs `i^*`.
  have hpart_i : ∀ F : Fin D → ℝ,
      ∑ i : Fin D, F i = ∑ q : LocType, ∑ i ∈ locSet v w q, F i := by
    intro F
    have hunion : (Finset.univ : Finset (Fin D)) =
        (Finset.univ : Finset LocType).biUnion (locSet v w) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, mem_locSet, true_iff]
      exact ⟨locVec v w i, rfl⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset LocType) (locSet v w) := by
      intro q₁ _ q₂ _ hne; exact disjoint_locSet v w hne
    conv_lhs => rw [hunion]
    rw [Finset.sum_biUnion hdisj]
  have hsplit_loc : ∀ (q : LocType) (F : Fin D → ℝ),
      ∑ i ∈ locSet v w q, F i =
        (∑ i ∈ (locSet v w q).filter (fun i ↦ j < circShift D k i), F i) +
        (∑ i ∈ (locSet v w q).filter (fun i ↦ j = circShift D k i), F i) +
        (∑ i ∈ (locSet v w q).filter (fun i ↦ circShift D k i < j), F i) := by
    intro q F
    set S := locSet v w q
    have h12 : Disjoint (S.filter fun i ↦ j < circShift D k i)
        (S.filter fun i ↦ j = circShift D k i) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have h123 : Disjoint ((S.filter fun i ↦ j < circShift D k i) ∪
        (S.filter fun i ↦ j = circShift D k i)) (S.filter fun i ↦ circShift D k i < j) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have hgt := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · exact lt_asymm (Finset.mem_filter.mp h).2 hgt
      · exact ne_of_gt hgt (Finset.mem_filter.mp h).2
    have hunion : ((S.filter fun i ↦ j < circShift D k i) ∪
        (S.filter fun i ↦ j = circShift D k i)) ∪ (S.filter fun i ↦ circShift D k i < j) = S := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy j (circShift D k i) with h' | h' | h'
        · exact Or.inl (Or.inl ⟨h, h'⟩)
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact Or.inr ⟨h, h'⟩
    rw [← Finset.sum_union h12, ← Finset.sum_union h123, hunion]
  rw [hpart_i]
  let G : Fin D → ℝ := fun i ↦
    if j < circShift D k i then
      (∑ p : LocType, indHash v w k j p *
        (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ) +
          (if locVec v w i = .dash then (1 : ℝ) else 0) *
            (2 * ((z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ)) - 1))) *
        (1 - (z (.plus, locVec v w i) : ℝ) /
          (classCounts v w k j (.plus, locVec v w i) : ℝ)) *
        tildeP v w j z (locVec v w i) * jBar v w j z (locVec v w i)
    else if j = circShift D k i then
      if locVec v w i = .O then
        (1 - (z (.minus, .O) : ℝ) / (classCounts v w k j (.minus, .O) : ℝ)) *
          tildeP v w j z .O
      else 0
    else
      (match locVec v w i with
      | .O | .X =>
        indHash v w k j (locVec v w i) *
          (1 - (z (.minus, locVec v w i) : ℝ) /
            (classCounts v w k j (.minus, locVec v w i) : ℝ)) *
          (1 - (z (.minus, locVec v w i) : ℝ) /
            ((classCounts v w k j (.minus, locVec v w i) - 1 : ℕ) : ℝ)) +
        ∑ p ∈ Finset.univ.filter (· ≠ locVec v w i),
          indHash v w k j p *
            (1 - (z (.minus, locVec v w i) : ℝ) /
              (classCounts v w k j (.minus, locVec v w i) : ℝ)) *
            (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))
      | .dash =>
        indHash v w k j .dash *
          ((z (.minus, .dash) : ℝ) / (classCounts v w k j (.minus, .dash) : ℝ)) *
          (((classCounts v w k j (.minus, .dash) - z (.minus, .dash) : ℕ) : ℝ) /
            ((classCounts v w k j (.minus, .dash) - 1 : ℕ) : ℝ)) +
        (1 - (z (.minus, .dash) : ℝ) / (classCounts v w k j (.minus, .dash) : ℝ)) *
          ∑ p ∈ Finset.univ.filter (· ≠ LocType.dash),
            indHash v w k j p *
              ((z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ))) *
        tildeP v w j z (locVec v w i) * jStar v w z
  have hsum_eq : (∑ q : LocType, ∑ i ∈ locSet v w q, G i) =
      (∑ q : LocType, psi v w k j z q) + case1bTerm v w k j z := by
    have hq_term : ∀ q : LocType,
        (∑ i ∈ locSet v w q, G i) =
          psi v w k j z q + (if q = .O then case1bTerm v w k j z else 0) := by
      intro q
      rw [hsplit_loc q, psi_eq, psiLtTerm_eq]
      have hlt_s :
          (∑ i ∈ (locSet v w q).filter (fun i ↦ j < circShift D k i), G i) =
          ∑ _i ∈ (locSet v w q).filter (fun i ↦ j < circShift D k i),
            (∑ p : LocType, indHash v w k j p *
              (1 - (z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ) +
                (if q = .dash then (1 : ℝ) else 0) *
                  (2 * ((z (.minus, p) : ℝ) / (classCounts v w k j (.minus, p) : ℝ)) - 1))) *
              (1 - (z (.plus, q) : ℝ) / (classCounts v w k j (.plus, q) : ℝ)) *
              tildeP v w j z q * jBar v w j z q := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hiq, hlt⟩ := Finset.mem_filter.mp hi
        rw [mem_locSet] at hiq
        simp only [G, hlt, ↓reduceIte, hiq]
      have heq_s :
          (∑ i ∈ (locSet v w q).filter (fun i ↦ j = circShift D k i), G i) =
          if q = .O then case1bTerm v w k j z else 0 := by
        by_cases hqO : q = .O
        · subst hqO
          simp only [↓reduceIte, case1bTerm_eq]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hiq, heq⟩ := Finset.mem_filter.mp hi
          rw [mem_locSet] at hiq
          have hnotlt : ¬ j < circShift D k i := by rw [heq]; exact lt_irrefl _
          dsimp only [G]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt),
            ite_eq_left_of_eq_true _ _ (eq_true heq), hiq]
          simp only [↓reduceIte]
        · simp only [hqO, ↓reduceIte]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          obtain ⟨hiq, heq⟩ := Finset.mem_filter.mp hi
          rw [mem_locSet] at hiq
          have hnotlt : ¬ j < circShift D k i := by rw [heq]; exact lt_irrefl _
          dsimp only [G]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt),
            ite_eq_left_of_eq_true _ _ (eq_true heq), hiq]
          simp only [hqO, ↓reduceIte]
      have hgt_s :
          (∑ i ∈ (locSet v w q).filter (fun i ↦ circShift D k i < j), G i) =
          psiGtTerm v w k j z q := by
        cases q with
        | dash =>
          rw [psiGtTerm_dash]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hiq, hgt⟩ := Finset.mem_filter.mp hi
          rw [mem_locSet] at hiq
          simp only [G, not_lt.mpr (le_of_lt hgt), ne_of_gt hgt, hiq, ↓reduceIte]
        | O =>
          rw [psiGtTerm_of_ne_dash v w k j z (by decide)]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hiq, hgt⟩ := Finset.mem_filter.mp hi
          rw [mem_locSet] at hiq
          simp only [G, not_lt.mpr (le_of_lt hgt), ne_of_gt hgt, hiq, ↓reduceIte]
        | X =>
          rw [psiGtTerm_of_ne_dash v w k j z (by decide)]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hiq, hgt⟩ := Finset.mem_filter.mp hi
          rw [mem_locSet] at hiq
          simp only [G, not_lt.mpr (le_of_lt hgt), ne_of_gt hgt, hiq, ↓reduceIte]
      rw [hlt_s, heq_s, hgt_s]
      ring
    rw [Finset.sum_congr rfl fun q _ ↦ hq_term q, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  change (D.choose (D - f) : ℝ)⁻¹ * 1 * (N * ∑ q : LocType, ∑ i ∈ locSet v w q, G i) = _
  rw [hsum_eq]; ring

/-- Expectation of the C-MinHash-$(\pi,\pi)$ estimator equals the average of the `K` shift
collision probabilities (`main.tex:266`, Eq. `\ref{est:1-perm}`). -/
theorem cMinHashOnePermEstimator_expect_eq_avg {v w : Fin D → Bool} (K : ℕ) :
    ∫ π, cMinHashOnePermEstimator K v w π ∂(onePermMeasure D) =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        ∫ π, collisionInd (cMinHashOnePermVal (k.val + 1) π v)
            (cMinHashOnePermVal (k.val + 1) π w) ∂(onePermMeasure D) := by
  rw [onePermMeasure_eq_discreteUniform]
  simp_rw [cMinHashOnePermEstimator_apply, integral_discreteUniform]
  rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]
  ring

/-- Exact expectation of `\hat J_{\pi,\pi}` via Theorem 3.1 (``) for `f > 0`. -/
theorem cMinHashOnePermEstimator_expect_eq {v w : Fin D → Bool} (hf : 0 < unionCard v w) (K : ℕ) :
    ∫ π, cMinHashOnePermEstimator K v w π ∂(onePermMeasure D) =
      (1 / (K : ℝ)) * ∑ k : Fin K, theoremMeanM2RHS v w (k.val + 1) := by
  rw [cMinHashOnePermEstimator_expect_eq_avg]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ cMinHashOnePerm_collisionProb_eq hf (k.val + 1)

end TheoremMeanM2


end Papers.arxiv_2109_04595

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrique Becker, Olinto Araujo, Luciana S.
   Buriol, "Enhanced Formulation for Guillotine 2D Cutting Problems", arXiv:2111.06348,
   https://arxiv.org/abs/2111.06348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.GuillotineNormalCuts

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Mid-Plate Cut Restriction and Correctness (`arXiv:2111.06348`, Sections 4.2–4.3)

Formalization of Sections 4.2 (*The revised variable enumeration*) and 4.3
(*The proof of correctness*, Theorem `the:enhanced_correctness`) of Henrique Becker, Olinto Araujo,
and Luciana S. Buriol, *Enhanced Formulation for Guillotine 2D Cutting Problems*
(`arXiv:2111.06348`):

1. **Mid-or-before cuts (`IsFirstHalfCut`, `IsMidOrBeforeCut`, `midOrBeforeNormalCuts`)**:
   restriction of normal cuts `N_{jo}` to `Q_{jo} = {q ∈ N_{jo} | q ≤ ⌈d_o(j) / 2⌉}`
   (`revised_PPG2KP.tex:495`, `515`).
2. **Restricted extraction set `E` (`CanFitExtraPiece`, `IsExtractionPair`,
   `extractionPiecesForPlate`, `extractionPlatesForPiece`)**: `(i, j) ∈ E` iff `i` fits `j` and
   no additional piece `i'` can fit alongside `i` inside `j` (`revised_PPG2KP.tex:454-457`,
   `501`, `516`), together with the geometric two-piece characterization
   (`canFitExtraPiece_iff_exists_twoPiece_tree`) and inclusion of exact piece-sized plates
   (`isExtractionPair_toPlate`, `revised_PPG2KP.tex:523`).
3. **Enhanced guillotine trees and 5-case decomposition (`GuillotineTree.IsEnhancedTree`,
   `AfterMidCutCase`, `afterMidCut_five_cases`)**: exhaustive partition of all normal cuts after
   the middle of a plate into Cases 1–5 (`perfectlySymmetric`, `usableSecondChild`, `noPieces`,
   `onePiece`, `manyPieces`, `revised_PPG2KP.tex:536-551`).
4. **Theorem `the:enhanced_correctness` (`theorem_enhanced_correctness`)**: every normal-cut
   demand-valid guillotine tree on `j` transforms into an enhanced tree on `j` (using only cuts
   at or before the middle of each plate and extractions in `E`) extracting the exact same piece
   multiset (`revised_PPG2KP.tex:526-581`).

## Main declarations

- `Papers.arxiv_2111_06348.IsFirstHalfCut`, `Papers.arxiv_2111_06348.IsMidOrBeforeCut`,
  `Papers.arxiv_2111_06348.midOrBeforeNormalCuts`
- `Papers.arxiv_2111_06348.CanFitExtraPiece`, `Papers.arxiv_2111_06348.IsExtractionPair`,
  `Papers.arxiv_2111_06348.isExtractionPair_toPlate`,
  `Papers.arxiv_2111_06348.canFitExtraPiece_iff_exists_twoPiece_tree`
- `Papers.arxiv_2111_06348.IsEnhancedTree`
- `Papers.arxiv_2111_06348.AfterMidCutCase`, `Papers.arxiv_2111_06348.afterMidCut_five_cases`
- `Papers.arxiv_2111_06348.theorem_enhanced_correctness`

## Source correspondence

Corresponds to `revised_PPG2KP.tex` Sections 4.2–4.3:

- Section 4.2 (*The revised variable enumeration*, lines 494–502): `IsMidOrBeforeCut`,
  `midOrBeforeNormalCuts`, `CanFitExtraPiece`, `IsExtractionPair`,
  `extractionPiecesForPlate`, `extractionPlatesForPiece`.
- Lines 514–524: `isExtractionPair_toPlate`, `canFitExtraPiece_iff_exists_twoPiece_tree`.
- Theorem `the:enhanced_correctness` & 5-case proof (lines 526–581):
  `IsEnhancedTree`, `AfterMidCutCase`, `afterMidCut_five_cases`,
  `exists_enhancedTree_singleton`, `theorem_enhanced_correctness`.

## Formalization Notes

None in Sections 4.2–4.3.
-/

public section

namespace Papers.arxiv_2111_06348

open Optimization

/-! ### 1. Mid-plate cut restriction (`revised_PPG2KP.tex:495`, `515`) -/

/-- Cut position `q` lies in the first half of plate `j` along `o` (`q ≤ d_o(j) - q`). -/
def IsFirstHalfCut (j : Plate) (o : CutOrientation) (q : ℕ) : Prop :=
  q ≤ j.dim o - q

lemma isFirstHalfCut_def (j : Plate) (o : CutOrientation) (q : ℕ) :
    IsFirstHalfCut j o q = (q ≤ j.dim o - q) := by
  unfold IsFirstHalfCut; rfl

@[simp, grind =]
lemma isFirstHalfCut_iff {j : Plate} {o : CutOrientation} {q : ℕ} :
    IsFirstHalfCut j o q ↔ q ≤ j.dim o - q := by
  rw [isFirstHalfCut_def]

/-- Cut position `q` is at or before the ceiling midpoint `⌈d_o(j) / 2⌉ = (d_o(j) + 1) / 2`
(`revised_PPG2KP.tex:495`). -/
def IsMidOrBeforeCut (j : Plate) (o : CutOrientation) (q : ℕ) : Prop :=
  q ≤ (j.dim o + 1) / 2

lemma isMidOrBeforeCut_def (j : Plate) (o : CutOrientation) (q : ℕ) :
    IsMidOrBeforeCut j o q = (q ≤ (j.dim o + 1) / 2) := by
  unfold IsMidOrBeforeCut; rfl

@[simp, grind =]
lemma isMidOrBeforeCut_iff {j : Plate} {o : CutOrientation} {q : ℕ} :
    IsMidOrBeforeCut j o q ↔ q ≤ (j.dim o + 1) / 2 := by
  rw [isMidOrBeforeCut_def]

/-- Every first-half cut (`q ≤ d_o(j) - q`) is at or before the ceiling midpoint. -/
lemma IsFirstHalfCut.isMidOrBeforeCut {j : Plate} {o : CutOrientation} {q : ℕ}
    (h : IsFirstHalfCut j o q) : IsMidOrBeforeCut j o q := by
  rw [isFirstHalfCut_iff] at h
  rw [isMidOrBeforeCut_iff]
  omega

/-- If a cut `q < j.dim o` lies strictly after the ceiling midpoint, its symmetric partner
`j.dim o - q` lies strictly in the first half (`j.dim o - q ≤ q`). -/
lemma symm_isFirstHalfCut_of_not_isMidOrBeforeCut {j : Plate} {o : CutOrientation} {q : ℕ}
    (hq : q < j.dim o) (hafter : ¬ IsMidOrBeforeCut j o q) :
    IsFirstHalfCut j o (j.dim o - q) := by
  rw [isMidOrBeforeCut_iff] at hafter
  rw [isFirstHalfCut_iff]
  omega

/-- Restricted normal-cut set `Q_{jo} = {q ∈ N_{jo} | q ≤ ⌈d_o(j) / 2⌉}`. -/
noncomputable def midOrBeforeNormalCuts {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) : Finset ℕ :=
  (inst.normalCuts j o).filter fun q ↦ q ≤ (j.dim o + 1) / 2

lemma midOrBeforeNormalCuts_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) :
    midOrBeforeNormalCuts inst j o =
      (inst.normalCuts j o).filter fun q ↦ q ≤ (j.dim o + 1) / 2 := by
  unfold midOrBeforeNormalCuts; rfl

@[simp, grind =]
lemma mem_midOrBeforeNormalCuts_iff {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι}
    {j : Plate} {o : CutOrientation} {q : ℕ} :
    q ∈ midOrBeforeNormalCuts inst j o ↔ q ∈ inst.normalCuts j o ∧ IsMidOrBeforeCut j o q := by
  simp [midOrBeforeNormalCuts_def, Finset.mem_filter]

lemma mem_midOrBeforeNormalCuts_of_isFirstHalfCut {ι : Type*} [Fintype ι]
    {inst : GuillotineProblem ι} {j : Plate} {o : CutOrientation} {q : ℕ}
    (hq : q ∈ inst.normalCuts j o) (hhalf : IsFirstHalfCut j o q) :
    q ∈ midOrBeforeNormalCuts inst j o :=
  mem_midOrBeforeNormalCuts_iff.mpr ⟨hq, hhalf.isMidOrBeforeCut⟩

/-! ### 2. Extraction pairs `E`, `E_{i*}`, and `E_{*j}` (`revised_PPG2KP.tex:454-457`, `501`) -/

/-- Packing piece `i` inside plate `j` leaves enough room for some additional piece `i'`
either horizontally (`l_i + l_{i'} ≤ l_j`) or vertically (`w_i + w_{i'} ≤ w_j`). -/
def CanFitExtraPiece {ι : Type*} (inst : GuillotineProblem ι) (i : ι) (j : Plate) : Prop :=
  ∃ i' : ι,
    ((inst.pieces i).length + (inst.pieces i').length ≤ j.length ∧
      (inst.pieces i').width ≤ j.width) ∨
    ((inst.pieces i').length ≤ j.length ∧
      (inst.pieces i).width + (inst.pieces i').width ≤ j.width)

lemma canFitExtraPiece_def {ι : Type*} (inst : GuillotineProblem ι) (i : ι) (j : Plate) :
    CanFitExtraPiece inst i j =
      ∃ i' : ι,
        ((inst.pieces i).length + (inst.pieces i').length ≤ j.length ∧
          (inst.pieces i').width ≤ j.width) ∨
        ((inst.pieces i').length ≤ j.length ∧
          (inst.pieces i).width + (inst.pieces i').width ≤ j.width) := by
  unfold CanFitExtraPiece; rfl

@[simp, grind =]
lemma canFitExtraPiece_iff {ι : Type*} {inst : GuillotineProblem ι} {i : ι} {j : Plate} :
    CanFitExtraPiece inst i j ↔
      ∃ i' : ι,
        ((inst.pieces i).length + (inst.pieces i').length ≤ j.length ∧
          (inst.pieces i').width ≤ j.width) ∨
        ((inst.pieces i').length ≤ j.length ∧
          (inst.pieces i).width + (inst.pieces i').width ≤ j.width) := by
  rw [canFitExtraPiece_def]

/-- Pair `(i, j) ∈ E`: piece `i` fits plate `j` and no second piece can be packed alongside `i`
inside `j` (`revised_PPG2KP.tex:501`, `516`). -/
def IsExtractionPair {ι : Type*} (inst : GuillotineProblem ι) (i : ι) (j : Plate) : Prop :=
  inst.fitsPlate i j ∧ ¬ CanFitExtraPiece inst i j

lemma isExtractionPair_def {ι : Type*} (inst : GuillotineProblem ι) (i : ι) (j : Plate) :
    IsExtractionPair inst i j = (inst.fitsPlate i j ∧ ¬ CanFitExtraPiece inst i j) := by
  unfold IsExtractionPair; rfl

@[simp, grind =]
lemma isExtractionPair_iff {ι : Type*} {inst : GuillotineProblem ι} {i : ι} {j : Plate} :
    IsExtractionPair inst i j ↔ inst.fitsPlate i j ∧ ¬ CanFitExtraPiece inst i j := by
  rw [isExtractionPair_def]

/-- Slice `E_{*j} = {i ∈ \bar{J} | (i, j) ∈ E}` (`revised_PPG2KP.tex:457`). -/
noncomputable def extractionPiecesForPlate {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) : Finset ι :=
  @Finset.filter ι (fun i ↦ IsExtractionPair inst i j) (Classical.decPred _) Finset.univ

/-- Slice `E_{i*} = {j ∈ J | (i, j) ∈ E}` (`revised_PPG2KP.tex:457`). -/
noncomputable def extractionPlatesForPiece {ι : Type*} (inst : GuillotineProblem ι)
    (plates : Finset Plate) (i : ι) : Finset Plate :=
  @Finset.filter Plate (fun j ↦ IsExtractionPair inst i j) (Classical.decPred _) plates

@[simp]
lemma mem_extractionPiecesForPlate_iff {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι}
    {j : Plate} {i : ι} :
    i ∈ extractionPiecesForPlate inst j ↔ IsExtractionPair inst i j := by
  simp [extractionPiecesForPlate]

@[simp]
lemma mem_extractionPlatesForPiece_iff {ι : Type*} {inst : GuillotineProblem ι}
    {plates : Finset Plate} {i : ι} {j : Plate} :
    j ∈ extractionPlatesForPiece inst plates i ↔ j ∈ plates ∧ IsExtractionPair inst i j := by
  simp [extractionPlatesForPiece]

/-- Every exact piece-sized plate `(l_i, w_i)` forms a valid extraction pair with piece `i`
(`revised_PPG2KP.tex:523`). -/
theorem isExtractionPair_toPlate {ι : Type*} (inst : GuillotineProblem ι) (i : ι) :
    IsExtractionPair inst i (inst.pieces i).toPlate := by
  refine isExtractionPair_iff.mpr
    ⟨GuillotineProblem.fitsPlate_iff_toPlate_le.mpr le_rfl, ?_⟩
  rintro ⟨i', ⟨hl, _⟩ | ⟨_, hw⟩⟩
  · simp only [PieceSpec.length_toPlate] at hl
    have := (inst.pieces i').length_pos
    omega
  · simp only [PieceSpec.width_toPlate] at hw
    have := (inst.pieces i').width_pos
    omega

/-- Geometric equivalence: when `i` fits `j`, `CanFitExtraPiece inst i j` holds iff there exists
another piece `i'` and a valid guillotine cutting tree on `j` extracting `{i, i'}`. -/
theorem canFitExtraPiece_iff_exists_twoPiece_tree {ι : Type*} (inst : GuillotineProblem ι)
    {i : ι} {j : Plate} (hfit : inst.fitsPlate i j) :
    CanFitExtraPiece inst i j ↔
      ∃ (i' : ι) (t : GuillotineTree ι), t.ValidFor inst j ∧ t.extractedPieces = {i, i'} := by
  have hfit0 := GuillotineProblem.fitsPlate_iff.mp hfit
  constructor
  · rintro ⟨i', ⟨hl, hw⟩ | ⟨hl, hw⟩⟩
    · have hq₀ : 0 < (inst.pieces i).length := (inst.pieces i).length_pos
      have hq : (inst.pieces i).length < j.dim .vertical := by
        rw [Plate.dim_vertical]; have := (inst.pieces i').length_pos; omega
      refine ⟨i', .cut .vertical (inst.pieces i).length (.extract i) (.extract i'),
        GuillotineTree.validFor_cut_iff.mpr ⟨hq₀, hq, ?_, ?_⟩, by simp⟩
      · simp [GuillotineProblem.fitsPlate_iff, Plate.cutChild₁_def, hfit0.2]
      · simp only [GuillotineTree.validFor_extract, GuillotineProblem.fitsPlate_iff,
          Plate.cutChild₂_def, Plate.dim_vertical, Plate.length_withDim_vertical,
          Plate.width_withDim_vertical]
        exact ⟨by omega, hw⟩
    · have hq₀ : 0 < (inst.pieces i).width := (inst.pieces i).width_pos
      have hq : (inst.pieces i).width < j.dim .horizontal := by
        rw [Plate.dim_horizontal]; have := (inst.pieces i').width_pos; omega
      refine ⟨i', .cut .horizontal (inst.pieces i).width (.extract i) (.extract i'),
        GuillotineTree.validFor_cut_iff.mpr ⟨hq₀, hq, ?_, ?_⟩, by simp⟩
      · simp [GuillotineProblem.fitsPlate_iff, Plate.cutChild₁_def, hfit0.1]
      · simp only [GuillotineTree.validFor_extract, GuillotineProblem.fitsPlate_iff,
          Plate.cutChild₂_def, Plate.dim_horizontal, Plate.length_withDim_horizontal,
          Plate.width_withDim_horizontal]
        exact ⟨hl, by omega⟩
  · rintro ⟨i', t, ht, hext⟩
    have hextract_bound : ∀ {k : Plate} {s : GuillotineTree ι},
        s.ValidFor inst k → ∀ a ∈ s.extractedPieces,
          (inst.pieces a).length ≤ k.length ∧ (inst.pieces a).width ≤ k.width := by
      intro k s hs a ha
      exact GuillotineProblem.fitsPlate_iff.mp (hs.mem_extractedPieces_fitsPlate ha)
    have hsplit : ∀ {k : Plate} {s : GuillotineTree ι} {a b : ι},
        s.ValidFor inst k → s.extractedPieces = {a, b} →
        ((inst.pieces a).length + (inst.pieces b).length ≤ k.length ∧
          (inst.pieces b).width ≤ k.width) ∨
        ((inst.pieces b).length ≤ k.length ∧
          (inst.pieces a).width + (inst.pieces b).width ≤ k.width) := by
      intro k s a b hs hsab
      induction s generalizing k a b with
      | waste => simp at hsab
      | extract c =>
        simp only [GuillotineTree.extractedPieces_extract] at hsab
        have hcard := congrArg Multiset.card hsab
        simp at hcard
      | cut o q l r ihl ihr =>
        rcases GuillotineTree.validFor_cut_iff.mp hs with ⟨hq₀, hq, hl, hr⟩
        simp only [GuillotineTree.extractedPieces_cut] at hsab
        have hcard := congrArg Multiset.card hsab
        simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
          Multiset.card_singleton] at hcard
        by_cases hl0 : l.extractedPieces.card = 0
        · rw [Multiset.card_eq_zero.mp hl0, zero_add] at hsab
          rcases ihr hr hsab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hk := (Plate.le_def _ _).mp (k.cutChild₂_le o q hq)
            exact Or.inl ⟨le_trans h1 hk.1, le_trans h2 hk.2⟩
          · have hk := (Plate.le_def _ _).mp (k.cutChild₂_le o q hq)
            exact Or.inr ⟨le_trans h1 hk.1, le_trans h2 hk.2⟩
        · by_cases hr0 : r.extractedPieces.card = 0
          · rw [Multiset.card_eq_zero.mp hr0, add_zero] at hsab
            rcases ihl hl hsab with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hk := (Plate.le_def _ _).mp (k.cutChild₁_le o q hq₀ hq)
              exact Or.inl ⟨le_trans h1 hk.1, le_trans h2 hk.2⟩
            · have hk := (Plate.le_def _ _).mp (k.cutChild₁_le o q hq₀ hq)
              exact Or.inr ⟨le_trans h1 hk.1, le_trans h2 hk.2⟩
          · have hlc : l.extractedPieces.card = 1 := by omega
            have hrc : r.extractedPieces.card = 1 := by omega
            rcases Multiset.card_eq_one.mp hlc with ⟨x, hx⟩
            rcases Multiset.card_eq_one.mp hrc with ⟨y, hy⟩
            rw [hx, hy] at hsab
            have hx_fit := hextract_bound hl x (by simp [hx])
            have hy_fit := hextract_bound hr y (by simp [hy])
            have hpair : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
              have hmem_a : a ∈ ({x} + {y} : Multiset ι) := hsab ▸ by simp
              simp only [Multiset.singleton_add, Multiset.mem_cons,
                Multiset.mem_singleton] at hmem_a
              rcases hmem_a with rfl | rfl
              · have hyb : ({y} : Multiset ι) = {b} :=
                  add_left_cancel (a := ({a} : Multiset ι)) (by simpa using hsab)
                exact Or.inl ⟨rfl, Multiset.singleton_inj.mp hyb⟩
              · have hxb : x = b := by
                  simpa [add_comm] using hsab
                exact Or.inr ⟨hxb, rfl⟩
            cases o with
            | vertical =>
              simp only [Plate.cutChild₁_def, Plate.cutChild₂_def, Plate.dim_vertical,
                Plate.length_withDim_vertical, Plate.width_withDim_vertical] at hx_fit hy_fit hq
              refine Or.inl ⟨?_, ?_⟩
              · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
              · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hy_fit.2; exact hx_fit.2]
            | horizontal =>
              simp only [Plate.cutChild₁_def, Plate.cutChild₂_def, Plate.dim_horizontal,
                Plate.length_withDim_horizontal, Plate.width_withDim_horizontal] at hx_fit hy_fit hq
              refine Or.inr ⟨?_, ?_⟩
              · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hy_fit.1; exact hx_fit.1]
              · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact ⟨i', hsplit ht hext⟩

/-! ### 3. Enhanced Guillotine Trees & 5-Case Decomposition (`revised_PPG2KP.tex:535-581`) -/

/-- A guillotine cutting tree `t` is *enhanced* on plate `j` if every cut lies in
`midOrBeforeNormalCuts` (`Q_{jo}`) and every extracted leaf `(i, k)` lies in `E`
(`IsExtractionPair inst i k`). -/
def IsEnhancedTree {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) :
    Plate → GuillotineTree ι → Prop
  | _, .waste => True
  | j, .extract i => IsExtractionPair inst i j
  | j, .cut o q l r =>
      ∃ (hq : q ∈ midOrBeforeNormalCuts inst j o),
        let hq₀ : 0 < q :=
          (GuillotineProblem.mem_normalCuts_iff.mp (mem_midOrBeforeNormalCuts_iff.mp hq).1).1
        let hqdim : q < j.dim o :=
          (GuillotineProblem.mem_normalCuts_iff.mp (mem_midOrBeforeNormalCuts_iff.mp hq).1).2.1
        IsEnhancedTree inst (j.cutChild₁ o q hq₀) l ∧
        IsEnhancedTree inst (j.cutChild₂ o q hqdim) r

@[simp]
lemma isEnhancedTree_waste {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate) :
    IsEnhancedTree inst j (.waste : GuillotineTree ι) ↔ True := by
  rw [IsEnhancedTree]

@[simp]
lemma isEnhancedTree_extract {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate)
    (i : ι) : IsEnhancedTree inst j (.extract i) ↔ IsExtractionPair inst i j := by
  rw [IsEnhancedTree]

lemma isEnhancedTree_cut_iff {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι} {j : Plate}
    {o : CutOrientation} {q : ℕ} {l r : GuillotineTree ι} :
    IsEnhancedTree inst j (.cut o q l r) ↔
      ∃ (hq : q ∈ midOrBeforeNormalCuts inst j o),
        IsEnhancedTree inst (j.cutChild₁ o q
          (GuillotineProblem.mem_normalCuts_iff.mp (mem_midOrBeforeNormalCuts_iff.mp hq).1).1) l ∧
        IsEnhancedTree inst (j.cutChild₂ o q
          (GuillotineProblem.mem_normalCuts_iff.mp
            (mem_midOrBeforeNormalCuts_iff.mp hq).1).2.1) r := by
  rw [IsEnhancedTree]

/-- Every enhanced guillotine tree uses normal cuts (and hence is geometrically valid). -/
lemma IsEnhancedTree.usesNormalCuts {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι}
    {j : Plate} {t : GuillotineTree ι} (ht : IsEnhancedTree inst j t) :
    t.UsesNormalCuts inst j := by
  induction t generalizing j with
  | waste => exact (GuillotineTree.usesNormalCuts_waste inst j).mpr trivial
  | extract i =>
    exact (GuillotineTree.usesNormalCuts_extract inst j i).mpr
      (isExtractionPair_iff.mp ((isEnhancedTree_extract inst j i).mp ht)).1
  | cut o q l r ihl ihr =>
    rcases isEnhancedTree_cut_iff.mp ht with ⟨hq, hl, hr⟩
    exact GuillotineTree.usesNormalCuts_cut_iff.mpr
      ⟨(mem_midOrBeforeNormalCuts_iff.mp hq).1, ihl hl, ihr hr⟩

/-- The five exhaustive cases partitioning all normal cuts after the middle of a plate in the
proof of Theorem `the:enhanced_correctness` (`revised_PPG2KP.tex:537-549`). -/
inductive AfterMidCutCase : Type
  | perfectlySymmetric
  | usableSecondChild
  | noPieces
  | onePiece
  | manyPieces
  deriving DecidableEq, Repr

/-- Explicit classifier assigning every normal cut `(j, o, q)` with left subtree `l` to one of
the five cases in `revised_PPG2KP.tex:537-549`. -/
noncomputable def classifyAfterMidCut {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) (q : ℕ) (hq : q ∈ inst.normalCuts j o)
    (l : GuillotineTree ι) : AfterMidCutCase := by
  classical
  let hqdim := (GuillotineProblem.mem_normalCuts_iff.mp hq).2.1
  exact if j.dim o - q ∈ inst.normalCuts j o then .perfectlySymmetric
  else if (inst.fittingPieces (j.cutChild₂ o q hqdim)).Nonempty then .usableSecondChild
  else if l.extractedPieces.card = 0 then .noPieces
  else if l.extractedPieces.card = 1 then .onePiece
  else .manyPieces

/-- **Exhaustiveness of the 5-Case Decomposition (`revised_PPG2KP.tex:537-551`)**: Every normal
cut `q ∈ inst.normalCuts j o` strictly after the middle (`¬ IsMidOrBeforeCut j o q`) falls into
one of the five cases with its exact structural properties. -/
theorem afterMidCut_five_cases {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    {j : Plate} {o : CutOrientation} {q : ℕ} (hq : q ∈ inst.normalCuts j o)
    (hafter : ¬ IsMidOrBeforeCut j o q) (l r : GuillotineTree ι)
    (hr : r.UsesNormalCuts inst
      (j.cutChild₂ o q (GuillotineProblem.mem_normalCuts_iff.mp hq).2.1)) :
    let hqdim := (GuillotineProblem.mem_normalCuts_iff.mp hq).2.1
    match classifyAfterMidCut inst j o q hq l with
    | .perfectlySymmetric =>
        j.dim o - q ∈ inst.normalCuts j o ∧ IsFirstHalfCut j o (j.dim o - q)
    | .usableSecondChild =>
        j.dim o - q ∉ inst.normalCuts j o ∧ (inst.fittingPieces (j.cutChild₂ o q hqdim)).Nonempty
    | .noPieces =>
        r.extractedPieces = 0 ∧ l.extractedPieces = 0
    | .onePiece =>
        r.extractedPieces = 0 ∧ ∃ i : ι, l.extractedPieces = {i}
    | .manyPieces =>
        r.extractedPieces = 0 ∧ 2 ≤ l.extractedPieces.card := by
  intro hqdim
  unfold classifyAfterMidCut
  dsimp only
  have hsymm : IsFirstHalfCut j o (j.dim o - q) :=
    symm_isFirstHalfCut_of_not_isMidOrBeforeCut hqdim hafter
  split_ifs with h1 h2 h3 h4
  · exact ⟨h1, hsymm⟩
  · exact ⟨h1, h2⟩
  · have hr0 : r.extractedPieces = 0 := by
      by_contra hne
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨i, hi⟩
      have hfit := hr.validFor.mem_extractedPieces_fitsPlate hi
      exact h2 ⟨i, GuillotineProblem.mem_fittingPieces_iff.mpr hfit⟩
    exact ⟨hr0, Multiset.card_eq_zero.mp h3⟩
  · have hr0 : r.extractedPieces = 0 := by
      by_contra hne
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨i, hi⟩
      have hfit := hr.validFor.mem_extractedPieces_fitsPlate hi
      exact h2 ⟨i, GuillotineProblem.mem_fittingPieces_iff.mpr hfit⟩
    exact ⟨hr0, Multiset.card_eq_one.mp h4⟩
  · have hr0 : r.extractedPieces = 0 := by
      by_contra hne
      rcases Multiset.exists_mem_of_ne_zero hne with ⟨i, hi⟩
      have hfit := hr.validFor.mem_extractedPieces_fitsPlate hi
      exact h2 ⟨i, GuillotineProblem.mem_fittingPieces_iff.mpr hfit⟩
    exact ⟨hr0, by omega⟩

/-! ### 4. Theorem `the:enhanced_correctness` (`revised_PPG2KP.tex:526-581`) -/

/-- **Single-Piece Extraction Reduction (`case:one_piece`, `revised_PPG2KP.tex:567-573`)**:
If piece `i` fits plate `j`, then `j` can be partitioned using only mid-or-before normal cuts and
extractions in `E` (`IsEnhancedTree`) to extract `{i}`. -/
theorem exists_enhancedTree_singleton {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (i : ι) (hfit : inst.fitsPlate i j) :
    ∃ t' : GuillotineTree ι, IsEnhancedTree inst j t' ∧ t'.extractedPieces = {i} := by
  induction hn : j.semiPerimeter using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    by_cases hextra : CanFitExtraPiece inst i j
    · have hfit0 := GuillotineProblem.fitsPlate_iff.mp hfit
      rcases canFitExtraPiece_iff.mp hextra with ⟨i', ⟨hl, hw⟩ | ⟨hl, hw⟩⟩
      · by_cases hhalf : (inst.pieces i).length ≤ j.length - (inst.pieces i).length
        · have hq₀ : 0 < (inst.pieces i).length := (inst.pieces i).length_pos
          have hqdim : (inst.pieces i).length < j.dim .vertical := by
            rw [Plate.dim_vertical]; have := (inst.pieces i').length_pos; omega
          have hq_norm : (inst.pieces i).length ∈ inst.normalCuts j .vertical := by
            have hdimv : (inst.pieces i).dim .vertical = (inst.pieces i).length :=
              PieceSpec.dim_vertical _
            rw [← hdimv]
            exact inst.piece_dim_mem_normalCuts hfit (by simpa [hdimv] using hqdim)
          have hq_mid : (inst.pieces i).length ∈ midOrBeforeNormalCuts inst j .vertical := by
            refine mem_midOrBeforeNormalCuts_of_isFirstHalfCut hq_norm ?_
            rw [isFirstHalfCut_iff, Plate.dim_vertical]; exact hhalf
          let c₁ := j.cutChild₁ .vertical (inst.pieces i).length
            (GuillotineProblem.mem_normalCuts_iff.mp
              (mem_midOrBeforeNormalCuts_iff.mp hq_mid).1).1
          have hfit_c1 : inst.fitsPlate i c₁ := by
            simp [c₁, Plate.cutChild₁_def, GuillotineProblem.fitsPlate_iff, hfit0.2]
          rcases ih c₁.semiPerimeter (hn ▸ j.semiPerimeter_cutChild₁_lt .vertical _ _ hqdim)
            c₁ hfit_c1 rfl with ⟨t₁, ht₁, hext₁⟩
          refine ⟨.cut .vertical (inst.pieces i).length t₁ .waste,
            isEnhancedTree_cut_iff.mpr
              ⟨hq_mid, ht₁, (isEnhancedTree_waste _ _).mpr trivial⟩,
            by simp [hext₁]⟩
        · have hq₀ : 0 < (inst.pieces i').length := (inst.pieces i').length_pos
          have hqdim : (inst.pieces i').length < j.dim .vertical := by
            rw [Plate.dim_vertical]; have := (inst.pieces i).length_pos; omega
          have hfit' : inst.fitsPlate i' j :=
            GuillotineProblem.fitsPlate_iff.mpr ⟨by omega, hw⟩
          have hq_norm : (inst.pieces i').length ∈ inst.normalCuts j .vertical := by
            have hdimv : (inst.pieces i').dim .vertical = (inst.pieces i').length :=
              PieceSpec.dim_vertical _
            rw [← hdimv]
            exact inst.piece_dim_mem_normalCuts hfit' (by simpa [hdimv] using hqdim)
          have hq_mid : (inst.pieces i').length ∈ midOrBeforeNormalCuts inst j .vertical := by
            refine mem_midOrBeforeNormalCuts_of_isFirstHalfCut hq_norm ?_
            rw [isFirstHalfCut_iff, Plate.dim_vertical]; omega
          let hq_inner := GuillotineProblem.mem_normalCuts_iff.mp
            (mem_midOrBeforeNormalCuts_iff.mp hq_mid).1
          let c₂ := j.cutChild₂ .vertical (inst.pieces i').length hq_inner.2.1
          have hfit_c2 : inst.fitsPlate i c₂ := by
            simp only [c₂, Plate.cutChild₂_def, Plate.dim_vertical,
              Plate.length_withDim_vertical, Plate.width_withDim_vertical,
              GuillotineProblem.fitsPlate_iff]
            exact ⟨by omega, hfit0.2⟩
          rcases ih c₂.semiPerimeter
            (hn ▸ j.semiPerimeter_cutChild₂_lt .vertical _ hq_inner.1 hq_inner.2.1)
            c₂ hfit_c2 rfl with ⟨t₂, ht₂, hext₂⟩
          refine ⟨.cut .vertical (inst.pieces i').length .waste t₂,
            isEnhancedTree_cut_iff.mpr
              ⟨hq_mid, (isEnhancedTree_waste _ _).mpr trivial, ht₂⟩,
            by simp [hext₂]⟩
      · by_cases hhalf : (inst.pieces i).width ≤ j.width - (inst.pieces i).width
        · have hq₀ : 0 < (inst.pieces i).width := (inst.pieces i).width_pos
          have hqdim : (inst.pieces i).width < j.dim .horizontal := by
            rw [Plate.dim_horizontal]; have := (inst.pieces i').width_pos; omega
          have hq_norm : (inst.pieces i).width ∈ inst.normalCuts j .horizontal := by
            have hdimh : (inst.pieces i).dim .horizontal = (inst.pieces i).width :=
              PieceSpec.dim_horizontal _
            rw [← hdimh]
            exact inst.piece_dim_mem_normalCuts hfit (by simpa [hdimh] using hqdim)
          have hq_mid : (inst.pieces i).width ∈ midOrBeforeNormalCuts inst j .horizontal := by
            refine mem_midOrBeforeNormalCuts_of_isFirstHalfCut hq_norm ?_
            rw [isFirstHalfCut_iff, Plate.dim_horizontal]; exact hhalf
          let c₁ := j.cutChild₁ .horizontal (inst.pieces i).width
            (GuillotineProblem.mem_normalCuts_iff.mp
              (mem_midOrBeforeNormalCuts_iff.mp hq_mid).1).1
          have hfit_c1 : inst.fitsPlate i c₁ := by
            simp [c₁, Plate.cutChild₁_def, GuillotineProblem.fitsPlate_iff, hfit0.1]
          rcases ih c₁.semiPerimeter (hn ▸ j.semiPerimeter_cutChild₁_lt .horizontal _ _ hqdim)
            c₁ hfit_c1 rfl with ⟨t₁, ht₁, hext₁⟩
          refine ⟨.cut .horizontal (inst.pieces i).width t₁ .waste,
            isEnhancedTree_cut_iff.mpr
              ⟨hq_mid, ht₁, (isEnhancedTree_waste _ _).mpr trivial⟩,
            by simp [hext₁]⟩
        · have hq₀ : 0 < (inst.pieces i').width := (inst.pieces i').width_pos
          have hqdim : (inst.pieces i').width < j.dim .horizontal := by
            rw [Plate.dim_horizontal]; have := (inst.pieces i).width_pos; omega
          have hfit' : inst.fitsPlate i' j :=
            GuillotineProblem.fitsPlate_iff.mpr ⟨hl, by omega⟩
          have hq_norm : (inst.pieces i').width ∈ inst.normalCuts j .horizontal := by
            have hdimh : (inst.pieces i').dim .horizontal = (inst.pieces i').width :=
              PieceSpec.dim_horizontal _
            rw [← hdimh]
            exact inst.piece_dim_mem_normalCuts hfit' (by simpa [hdimh] using hqdim)
          have hq_mid : (inst.pieces i').width ∈ midOrBeforeNormalCuts inst j .horizontal := by
            refine mem_midOrBeforeNormalCuts_of_isFirstHalfCut hq_norm ?_
            rw [isFirstHalfCut_iff, Plate.dim_horizontal]; omega
          let hq_inner := GuillotineProblem.mem_normalCuts_iff.mp
            (mem_midOrBeforeNormalCuts_iff.mp hq_mid).1
          let c₂ := j.cutChild₂ .horizontal (inst.pieces i').width hq_inner.2.1
          have hfit_c2 : inst.fitsPlate i c₂ := by
            simp only [c₂, Plate.cutChild₂_def, Plate.dim_horizontal,
              Plate.length_withDim_horizontal, Plate.width_withDim_horizontal,
              GuillotineProblem.fitsPlate_iff]
            exact ⟨hfit0.1, by omega⟩
          rcases ih c₂.semiPerimeter
            (hn ▸ j.semiPerimeter_cutChild₂_lt .horizontal _ hq_inner.1 hq_inner.2.1)
            c₂ hfit_c2 rfl with ⟨t₂, ht₂, hext₂⟩
          refine ⟨.cut .horizontal (inst.pieces i').width .waste t₂,
            isEnhancedTree_cut_iff.mpr
              ⟨hq_mid, (isEnhancedTree_waste _ _).mpr trivial, ht₂⟩,
            by simp [hext₂]⟩
    · exact ⟨.extract i,
        (isEnhancedTree_extract inst j i).mpr
          (isExtractionPair_iff.mpr ⟨hfit, hextra⟩),
        GuillotineTree.extractedPieces_extract i⟩

/-- **Theorem `the:enhanced_correctness` (`revised_PPG2KP.tex:526-529`)**: Without changing the
multiset of pieces obtained from a packing, any normal-cut guillotine tree on `j` may be replaced
by an enhanced tree on `j` using only normal cuts at or before the middle of each plate (`Q_{ko}`)
and extractions in `E` (`IsExtractionPair`). -/
theorem theorem_enhanced_correctness {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (t : GuillotineTree ι) (ht : t.UsesNormalCuts inst j)
    (hd : t.IsDemandValid inst) :
    ∃ t' : GuillotineTree ι, IsEnhancedTree inst j t' ∧ t'.extractedPieces = t.extractedPieces := by
  induction hn : j.semiPerimeter using Nat.strong_induction_on generalizing j t with
  | ind n ih_sp =>
    induction t generalizing j with
    | waste =>
      exact ⟨.waste, (isEnhancedTree_waste inst j).mpr trivial, rfl⟩
    | extract i =>
      simpa using exists_enhancedTree_singleton inst j i
        ((GuillotineTree.usesNormalCuts_extract inst j i).mp ht)
    | cut o q l r ihl ihr =>
      classical
      rcases GuillotineTree.usesNormalCuts_cut_iff.mp ht with ⟨hq, hl, hr⟩
      have hmem := GuillotineProblem.mem_normalCuts_iff.mp hq
      have hd' := GuillotineTree.isDemandValid_iff_count.mp hd
      have hdl : l.IsDemandValid inst := GuillotineTree.isDemandValid_iff_count.mpr fun i ↦ by
        have hi := hd' i
        rw [GuillotineTree.extractedPieces_cut] at hi
        exact le_trans (Multiset.count_le_of_le i (Multiset.le_add_right _ _)) hi
      have hdr : r.IsDemandValid inst := GuillotineTree.isDemandValid_iff_count.mpr fun i ↦ by
        have hi := hd' i
        rw [GuillotineTree.extractedPieces_cut] at hi
        exact le_trans (Multiset.count_le_of_le i (Multiset.le_add_left _ _)) hi
      by_cases hmid : IsMidOrBeforeCut j o q
      · have hq_mid : q ∈ midOrBeforeNormalCuts inst j o :=
          mem_midOrBeforeNormalCuts_iff.mpr ⟨hq, hmid⟩
        let hq_in := GuillotineProblem.mem_normalCuts_iff.mp
          (mem_midOrBeforeNormalCuts_iff.mp hq_mid).1
        rcases ih_sp (j.cutChild₁ o q hq_in.1).semiPerimeter
          (hn ▸ j.semiPerimeter_cutChild₁_lt o q hq_in.1 hq_in.2.1)
          (j.cutChild₁ o q hq_in.1) l hl hdl rfl with ⟨l', hl', hextl⟩
        rcases ih_sp (j.cutChild₂ o q hq_in.2.1).semiPerimeter
          (hn ▸ j.semiPerimeter_cutChild₂_lt o q hq_in.1 hq_in.2.1)
          (j.cutChild₂ o q hq_in.2.1) r hr hdr rfl with ⟨r', hr', hextr⟩
        exact ⟨.cut o q l' r',
          isEnhancedTree_cut_iff.mpr ⟨hq_mid, hl', hr'⟩,
          by simp only [GuillotineTree.extractedPieces_cut, hextl, hextr]⟩
      · by_cases hsymm : j.dim o - q ∈ inst.normalCuts j o
        · have hq'_half : IsFirstHalfCut j o (j.dim o - q) :=
            symm_isFirstHalfCut_of_not_isMidOrBeforeCut hmem.2.1 hmid
          have hq'_mid : j.dim o - q ∈ midOrBeforeNormalCuts inst j o :=
            mem_midOrBeforeNormalCuts_of_isFirstHalfCut hsymm hq'_half
          let hq'_in := GuillotineProblem.mem_normalCuts_iff.mp
            (mem_midOrBeforeNormalCuts_iff.mp hq'_mid).1
          have hc1_eq : j.cutChild₁ o (j.dim o - q) hq'_in.1 = j.cutChild₂ o q hmem.2.1 := by
            apply le_antisymm
            · rw [Plate.le_iff_dim_and_other _ _ o]; simp
            · rw [Plate.le_iff_dim_and_other _ _ o]; simp
          have hc2_eq : j.cutChild₂ o (j.dim o - q) hq'_in.2.1 = j.cutChild₁ o q hmem.1 := by
            apply le_antisymm
            · rw [Plate.le_iff_dim_and_other _ _ o]; simp [Nat.sub_sub_self (le_of_lt hmem.2.1)]
            · rw [Plate.le_iff_dim_and_other _ _ o]; simp [Nat.sub_sub_self (le_of_lt hmem.2.1)]
          rcases ih_sp (j.cutChild₁ o (j.dim o - q) hq'_in.1).semiPerimeter
            (hn ▸ j.semiPerimeter_cutChild₁_lt o (j.dim o - q) hq'_in.1 hq'_in.2.1)
            (j.cutChild₁ o (j.dim o - q) hq'_in.1) r (hc1_eq ▸ hr) hdr rfl with
            ⟨r', hr', hextr⟩
          rcases ih_sp (j.cutChild₂ o (j.dim o - q) hq'_in.2.1).semiPerimeter
            (hn ▸ j.semiPerimeter_cutChild₂_lt o (j.dim o - q) hq'_in.1 hq'_in.2.1)
            (j.cutChild₂ o (j.dim o - q) hq'_in.2.1) l (hc2_eq ▸ hl) hdl rfl with
            ⟨l', hl', hextl⟩
          exact ⟨.cut o (j.dim o - q) r' l',
            isEnhancedTree_cut_iff.mpr ⟨hq'_mid, hr', hl'⟩,
            by simp only [GuillotineTree.extractedPieces_cut, hextr, hextl, add_comm]⟩
        · by_cases hfit2 : (inst.fittingPieces (j.cutChild₂ o q hmem.2.1)).Nonempty
          · let c₂ := j.cutChild₂ o q hmem.2.1
            let qStar := inst.normalizedDim c₂ o hfit2
            have hqStar₀ : 0 < qStar := inst.normalizedDim_pos c₂ o hfit2
            have hqStarLe : qStar ≤ j.dim o - q := by
              have h := inst.normalizedDim_le c₂ o hfit2
              simpa [c₂, Plate.dim_cutChild₂_same] using h
            have hafter2 : j.dim o - q < q := by
              rw [isMidOrBeforeCut_iff] at hmid
              omega
            have hqStarDim : qStar < j.dim o := by omega
            have hqStarHalf : IsFirstHalfCut j o qStar := by
              rw [isFirstHalfCut_iff]; omega
            have hqStarSum : inst.IsNormalSum j o qStar := by
              have hsum2 : inst.IsNormalSum c₂ o qStar :=
                (GuillotineProblem.mem_normalizedDimCandidate_iff.mp
                  (inst.normalizedDim_mem_candidate c₂ o hfit2)).2.2
              exact hsum2.mono (j.cutChild₂_le o q hmem.2.1)
            have hqStarNorm : qStar ∈ inst.normalCuts j o :=
              GuillotineProblem.mem_normalCuts_iff.mpr ⟨hqStar₀, hqStarDim, hqStarSum⟩
            have hqStarMid : qStar ∈ midOrBeforeNormalCuts inst j o :=
              mem_midOrBeforeNormalCuts_of_isFirstHalfCut hqStarNorm hqStarHalf
            let hqStarIn := GuillotineProblem.mem_normalCuts_iff.mp
              (mem_midOrBeforeNormalCuts_iff.mp hqStarMid).1
            rcases exists_normalCutTree_normalizePlateDim o hfit2 hr.validFor hdr with
              ⟨r₁, hr₁, hextr₁⟩
            have hdr₁ : r₁.IsDemandValid inst := GuillotineTree.isDemandValid_iff_count.mpr fun i ↦
              by simpa [hextr₁] using GuillotineTree.isDemandValid_iff_count.mp hdr i
            have hc1_eq : j.cutChild₁ o qStar hqStarIn.1 = inst.normalizePlateDim c₂ o hfit2 := by
              apply le_antisymm
              · rw [Plate.le_iff_dim_and_other _ _ o]
                simp [c₂, GuillotineProblem.normalizePlateDim_def, qStar]
              · rw [Plate.le_iff_dim_and_other _ _ o]
                simp [c₂, GuillotineProblem.normalizePlateDim_def, qStar]
            have hc1_le_c2 : j.cutChild₁ o q hmem.1 ≤ j.cutChild₂ o qStar hqStarIn.2.1 := by
              rw [Plate.le_iff_dim_and_other _ _ o]
              simp only [Plate.dim_cutChild₁_same, Plate.dim_cutChild₁_other,
                Plate.dim_cutChild₂_same, Plate.dim_cutChild₂_other]
              exact ⟨by omega, le_rfl⟩
            rcases ih_sp (j.cutChild₁ o qStar hqStarIn.1).semiPerimeter
              (hn ▸ j.semiPerimeter_cutChild₁_lt o qStar hqStarIn.1 hqStarIn.2.1)
              (j.cutChild₁ o qStar hqStarIn.1) r₁ (hc1_eq ▸ hr₁) hdr₁ rfl with ⟨r', hr', hextr⟩
            rcases ih_sp (j.cutChild₂ o qStar hqStarIn.2.1).semiPerimeter
              (hn ▸ j.semiPerimeter_cutChild₂_lt o qStar hqStarIn.1 hqStarIn.2.1)
              (j.cutChild₂ o qStar hqStarIn.2.1) l (hl.mono hc1_le_c2) hdl rfl with ⟨l', hl', hextl⟩
            exact ⟨.cut o qStar r' l',
              isEnhancedTree_cut_iff.mpr ⟨hqStarMid, hr', hl'⟩,
              by simp only [GuillotineTree.extractedPieces_cut, hextr, hextr₁, hextl, add_comm]⟩
          · have hr0 : r.extractedPieces = 0 := by
              by_contra hne
              rcases Multiset.exists_mem_of_ne_zero hne with ⟨i, hi⟩
              have hfit := hr.validFor.mem_extractedPieces_fitsPlate hi
              exact hfit2 ⟨i, GuillotineProblem.mem_fittingPieces_iff.mpr hfit⟩
            rcases ihl j (hl.mono (j.cutChild₁_le o q hmem.1 hmem.2.1)) hdl hn with
              ⟨t', ht', hextl⟩
            exact ⟨t', ht', by simp [GuillotineTree.extractedPieces_cut, hr0, hextl]⟩

end Papers.arxiv_2111_06348

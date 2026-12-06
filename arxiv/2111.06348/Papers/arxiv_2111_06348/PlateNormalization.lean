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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Plate-Size Normalization and Child-Plate Properties (`arXiv:2111.06348`, Section 3)

Formalization of Section 3 (*Notation, Discretization, and Plate-Size Normalization*) of Henrique
Becker, Olinto Araujo, and Luciana S. Buriol, *Enhanced Formulation for Guillotine 2D Cutting
Problems* (`arXiv:2111.06348`):

1. **Proposition `pro:normalization`** (`proposition_normalization_length`,
   `proposition_normalization_width`, `proposition_normalization_plate`,
   `normalizedDim_eq_sSup_larger`): replacing a plate's length, width, or both by their
   normalized counterparts `l'_j`, `w'_j` preserves optimal guillotine profit (requires the tacit
   usability condition `(inst.fittingPieces j).Nonempty` so `l'_j, w'_j > 0`).
2. **Plate normalization predicates** (`IsDimNormalized`, `IsLengthNormalized`,
   `IsWidthNormalized`, `IsSizeNormalized`): characterization via fixed points of
   `GuillotineProblem.normalizePlate` (`isSizeNormalized_iff_normalizePlate_eq`).
3. **Remark (`revised_PPG2KP.tex:331-333`) — source discrepancy and sharp repairs**:
   - `remark_first_child_not_always_size_normalized`: counterexample showing that when a normal
     cut `q` divides a size-normalized plate `j`, the first child need *not* be size-normalized
     because shrinking the cut dimension can drop pieces from `I_j` and strictly lower the
     normalized orthogonal dimension.
   - `first_child_cut_dim_normalized` and `first_child_size_normalized_of_same_fittingPieces`:
     the first child's cut dimension is always normalized, and the first child is fully
     size-normalized whenever `I_{c_1} = I_j`.
4. **Example (`revised_PPG2KP.tex:405-407`)**: `example_plate_21_cut_12` verifying that on pieces
   with lengths `[5, 7]` and demands `[2, 3]` and a size-normalized plate of length `21`, a
   normal cut at `12` produces a second child of length `9` that is not normalized.

## Main declarations

- `Papers.arxiv_2111_06348.proposition_normalization_length`
- `Papers.arxiv_2111_06348.proposition_normalization_width`
- `Papers.arxiv_2111_06348.proposition_normalization_plate`
- `Papers.arxiv_2111_06348.IsLengthNormalized`, `Papers.arxiv_2111_06348.IsWidthNormalized`,
  `Papers.arxiv_2111_06348.IsSizeNormalized`
- `Papers.arxiv_2111_06348.remark_first_child_not_always_size_normalized`
- `Papers.arxiv_2111_06348.first_child_cut_dim_normalized`
- `Papers.arxiv_2111_06348.first_child_size_normalized_of_same_fittingPieces`
- `Papers.arxiv_2111_06348.example_plate_21_cut_12`

## Source correspondence

Corresponds to `revised_PPG2KP.tex` Section 3 (*Notation, Discretization, and Plate-Size
Normalization*):

- Proposition `pro:normalization` (lines 311–316): `normalizedDim_eq_sSup_larger`,
  `proposition_normalization_dim`, `proposition_normalization_length`,
  `proposition_normalization_width`, `proposition_normalization_plate`.
- Definition (lines 320–324): `IsDimNormalized`, `IsLengthNormalized`, `IsWidthNormalized`,
  `IsSizeNormalized`, `isSizeNormalized_iff_normalizePlate_eq`.
- Remark (lines 331–333): `remark_first_child_not_always_size_normalized`,
  `first_child_cut_dim_normalized`, `first_child_size_normalized_of_same_fittingPieces`.
- Example (lines 405–407): `example_plate_21_cut_12`.

## Formalization Notes

- **Remark (`revised_PPG2KP.tex:331-333`)**: Claims that if a normal cut `q` divides a
  size-normalized plate `j`, the first child is always size-normalized. False whenever `q`
  shrinks the cut dimension enough to exclude pieces needed to attain the orthogonal dimension:
  for pieces `(3, 5)` and `(10, 4)` (`u = [1, 1]`) and size-normalized plate `(10, 9)`, the
  vertical normal cut `q = 3` yields first child `(3, 9)` whose normalized width is `5 ≠ 9`.
  Formalized in `remark_first_child_not_always_size_normalized`, with sharp proved repairs in
  `first_child_cut_dim_normalized` and `first_child_size_normalized_of_same_fittingPieces`.
-/

public section

namespace Papers.arxiv_2111_06348

open Optimization

/-! ### 1. Proposition `pro:normalization` (`revised_PPG2KP.tex:311-316`) -/

/-- Supremum formula `d'_o(j) = max {q ∈ N_{ko} | q ≤ d_o(j)}` for any larger plate `k`
with `k.dim o.other = j.dim o.other` and `j.dim o < k.dim o`. -/
theorem normalizedDim_eq_sSup_larger {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    {j k : Plate} {o : CutOrientation} (hfit : (inst.fittingPieces j).Nonempty)
    (hother : k.dim o.other = j.dim o.other) (hlt : j.dim o < k.dim o) :
    inst.normalizedDim j o hfit = sSup {q : ℕ | q ∈ inst.normalCuts k o ∧ q ≤ j.dim o} :=
  inst.normalizedDim_eq_sSup_of_plate hfit hother hlt

/-- Replacing dimension `o` of usable plate `j` by `inst.normalizedDim j o hfit` preserves
optimal guillotine profit (Proposition `pro:normalization`). -/
theorem proposition_normalization_dim {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (o : CutOrientation) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.optimalPlateProfit (inst.normalizePlateDim j o hfit) = inst.optimalPlateProfit j := by
  apply le_antisymm (inst.optimalPlateProfit_mono (inst.normalizePlateDim_le j o hfit))
  rcases inst.exists_optimal_packing j with ⟨t, hpack, hprof⟩
  rcases GuillotineTree.isPackingOf_iff.mp hpack with ⟨hval, hdem⟩
  rcases exists_normalCutTree_normalizePlateDim o hfit hval hdem with ⟨t', hnt, hext⟩
  have hdem' : t'.IsDemandValid inst := by
    classical
    exact GuillotineTree.isDemandValid_iff_count.mpr fun i ↦ by
      simpa [hext] using GuillotineTree.isDemandValid_iff_count.mp hdem i
  have hprof' : t'.totalProfit inst = inst.optimalPlateProfit j := by
    simpa [GuillotineTree.totalProfit_def, hext] using hprof
  rw [← hprof']
  exact inst.totalProfit_le_optimalPlateProfit
    (GuillotineTree.isPackingOf_iff.mpr ⟨hnt.validFor, hdem'⟩)

/-- **Proposition `pro:normalization` (length)**: `l_j` may be replaced by `l'_j` without loss
of optimality. -/
theorem proposition_normalization_length {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.optimalPlateProfit (inst.normalizePlateDim j .vertical hfit) =
      inst.optimalPlateProfit j :=
  proposition_normalization_dim inst j .vertical hfit

/-- **Proposition `pro:normalization` (width)**: `w_j` may be replaced by `w'_j` without loss
of optimality. -/
theorem proposition_normalization_width {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.optimalPlateProfit (inst.normalizePlateDim j .horizontal hfit) =
      inst.optimalPlateProfit j :=
  proposition_normalization_dim inst j .horizontal hfit

/-- Simultaneous normalization of length and width preserves optimal guillotine profit. -/
theorem proposition_normalization_plate {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (hfit : (inst.fittingPieces j).Nonempty) :
    inst.optimalPlateProfit (inst.normalizePlate j hfit) = inst.optimalPlateProfit j :=
  inst.optimalPlateProfit_normalizePlate j hfit

/-! ### 2. Normalized length, width, and plate size (`revised_PPG2KP.tex:320-324`) -/

/-- Dimension `o` of plate `j` is normalized iff at least one piece fits `j` and
`j.dim o = inst.normalizedDim j o hfit`. -/
def IsDimNormalized {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate)
    (o : CutOrientation) : Prop :=
  ∃ hfit : (inst.fittingPieces j).Nonempty, j.dim o = inst.normalizedDim j o hfit

lemma isDimNormalized_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate)
    (o : CutOrientation) :
    IsDimNormalized inst j o =
      ∃ hfit : (inst.fittingPieces j).Nonempty, j.dim o = inst.normalizedDim j o hfit := by
  unfold IsDimNormalized; rfl

/-- The length of plate `j` is normalized iff `l_j = l'_j` (`revised_PPG2KP.tex:321`). -/
def IsLengthNormalized {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate) : Prop :=
  IsDimNormalized inst j .vertical

/-- The width of plate `j` is normalized iff `w_j = w'_j` (`revised_PPG2KP.tex:322`). -/
def IsWidthNormalized {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate) : Prop :=
  IsDimNormalized inst j .horizontal

/-- The size of plate `j` is normalized iff both its length and its width are normalized
(`revised_PPG2KP.tex:323`). -/
def IsSizeNormalized {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate) : Prop :=
  IsLengthNormalized inst j ∧ IsWidthNormalized inst j

lemma isLengthNormalized_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate) :
    IsLengthNormalized inst j = IsDimNormalized inst j .vertical := by
  unfold IsLengthNormalized; rfl

lemma isWidthNormalized_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate) :
    IsWidthNormalized inst j = IsDimNormalized inst j .horizontal := by
  unfold IsWidthNormalized; rfl

lemma isSizeNormalized_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) (j : Plate) :
    IsSizeNormalized inst j = (IsLengthNormalized inst j ∧ IsWidthNormalized inst j) := by
  unfold IsSizeNormalized; rfl

/-- Criterion for `IsDimNormalized`: `j.dim o` is itself a normal sum over `I_j`. -/
lemma isDimNormalized_iff_isNormalSum {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι}
    {j : Plate} {o : CutOrientation} :
    IsDimNormalized inst j o ↔
      (inst.fittingPieces j).Nonempty ∧ inst.IsNormalSum j o (j.dim o) := by
  rw [isDimNormalized_def]
  constructor
  · rintro ⟨hfit, heq⟩
    refine ⟨hfit, ?_⟩
    rw [heq]
    exact (GuillotineProblem.mem_normalizedDimCandidate_iff.mp
      (inst.normalizedDim_mem_candidate j o hfit)).2.2
  · rintro ⟨hfit, hsum⟩
    refine ⟨hfit, le_antisymm ?_ (inst.normalizedDim_le j o hfit)⟩
    have hmem : j.dim o ∈ inst.normalizedDimCandidate j o :=
      GuillotineProblem.mem_normalizedDimCandidate_iff.mpr ⟨j.dim_pos o, le_rfl, hsum⟩
    rw [GuillotineProblem.normalizedDim_def]
    exact Finset.le_max' _ _ hmem

/-- A plate is size-normalized iff it is fixed by `GuillotineProblem.normalizePlate`. -/
theorem isSizeNormalized_iff_normalizePlate_eq {ι : Type*} [Fintype ι]
    {inst : GuillotineProblem ι} {j : Plate} :
    IsSizeNormalized inst j ↔
      ∃ hfit : (inst.fittingPieces j).Nonempty, inst.normalizePlate j hfit = j := by
  rw [isSizeNormalized_def, isLengthNormalized_def, isWidthNormalized_def,
    isDimNormalized_def, isDimNormalized_def]
  simp only [Plate.dim_vertical, Plate.dim_horizontal]
  constructor
  · rintro ⟨⟨hfit, hlen⟩, ⟨_, hwid⟩⟩
    refine ⟨hfit, ?_⟩
    ext
    · rw [GuillotineProblem.length_normalizePlate]; exact hlen.symm
    · rw [GuillotineProblem.width_normalizePlate]; exact hwid.symm
  · rintro ⟨hfit, heq⟩
    refine ⟨⟨hfit, ?_⟩, ⟨hfit, ?_⟩⟩
    · rw [← GuillotineProblem.length_normalizePlate inst j hfit, heq]
    · rw [← GuillotineProblem.width_normalizePlate inst j hfit, heq]

/-- Every normalized plate `inst.normalizePlate j hfit` is size-normalized. -/
theorem isSizeNormalized_normalizePlate {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (j : Plate) (hfit : (inst.fittingPieces j).Nonempty) :
    IsSizeNormalized inst (inst.normalizePlate j hfit) := by
  have hfit' : (inst.fittingPieces (inst.normalizePlate j hfit)).Nonempty := by
    simpa [GuillotineProblem.fittingPieces_normalizePlate_eq] using hfit
  rw [isSizeNormalized_def, isLengthNormalized_def, isWidthNormalized_def,
    isDimNormalized_def, isDimNormalized_def]
  simp only [Plate.dim_vertical, Plate.dim_horizontal]
  refine ⟨⟨hfit', ?_⟩, ⟨hfit', ?_⟩⟩
  · rw [GuillotineProblem.length_normalizePlate]
    have hcand : inst.normalizedDimCandidate (inst.normalizePlate j hfit) .vertical =
        inst.normalizedDimCandidate j .vertical := by
      ext q
      simp only [GuillotineProblem.mem_normalizedDimCandidate_iff, Plate.dim_vertical,
        GuillotineProblem.length_normalizePlate, GuillotineProblem.isNormalSum_iff,
        GuillotineProblem.fittingPieces_normalizePlate_eq]
      constructor
      · rintro ⟨hq₀, hqle, hsum⟩
        have hle := inst.normalizedDim_le j .vertical hfit
        rw [Plate.dim_vertical] at hle
        exact ⟨hq₀, le_trans hqle hle, hsum⟩
      · rintro ⟨hq₀, hqle, hsum⟩
        refine ⟨hq₀, ?_, hsum⟩
        rw [GuillotineProblem.normalizedDim_def]
        exact Finset.le_max' _ _
          ((GuillotineProblem.mem_normalizedDimCandidate_iff (inst := inst) (j := j)).mpr
            ⟨hq₀, by simpa [Plate.dim_vertical] using hqle,
              GuillotineProblem.isNormalSum_iff.mpr hsum⟩)
    simp only [GuillotineProblem.normalizedDim_def, hcand]
  · rw [GuillotineProblem.width_normalizePlate]
    have hcand : inst.normalizedDimCandidate (inst.normalizePlate j hfit) .horizontal =
        inst.normalizedDimCandidate j .horizontal := by
      ext q
      simp only [GuillotineProblem.mem_normalizedDimCandidate_iff, Plate.dim_horizontal,
        GuillotineProblem.width_normalizePlate, GuillotineProblem.isNormalSum_iff,
        GuillotineProblem.fittingPieces_normalizePlate_eq]
      constructor
      · rintro ⟨hq₀, hqle, hsum⟩
        have hle := inst.normalizedDim_le j .horizontal hfit
        rw [Plate.dim_horizontal] at hle
        exact ⟨hq₀, le_trans hqle hle, hsum⟩
      · rintro ⟨hq₀, hqle, hsum⟩
        refine ⟨hq₀, ?_, hsum⟩
        rw [GuillotineProblem.normalizedDim_def]
        exact Finset.le_max' _ _
          ((GuillotineProblem.mem_normalizedDimCandidate_iff (inst := inst) (j := j)).mpr
            ⟨hq₀, by simpa [Plate.dim_horizontal] using hqle,
              GuillotineProblem.isNormalSum_iff.mpr hsum⟩)
    simp only [GuillotineProblem.normalizedDim_def, hcand]

/-! ### 3. Remark (`revised_PPG2KP.tex:331-333`): Disproof and Sharp Repairs -/

private noncomputable def remarkCounterexampleInst : GuillotineProblem (Fin 2) :=
  ⟨⟨10, 9, by omega, by omega⟩, fun i ↦
    if i = 0 then ⟨3, 5, 1, 1, by omega, by omega, by omega, by omega⟩
    else ⟨10, 4, 1, 1, by omega, by omega, by omega, by omega⟩⟩

/-- **Erratum 1 (`revised_PPG2KP.tex:331-333`)**: The remark claiming that the first child of a
normal cut `q` on a size-normalized plate `j` is always size-normalized is false.
On pieces `(3, 5)` and `(10, 4)` with demands `[1, 1]` and size-normalized plate `(10, 9)`,
the vertical normal cut `q = 3` produces first child `(3, 9)` whose length is normalized (`3 = 3`)
but whose normalized width is `5 ≠ 9`, so the first child is not size-normalized. -/
theorem remark_first_child_not_always_size_normalized :
    ∃ (inst : GuillotineProblem (Fin 2)) (j : Plate) (o : CutOrientation) (q : ℕ)
      (hq : q ∈ inst.normalCuts j o),
      IsSizeNormalized inst j ∧
      let c₁ := j.cutChild₁ o q (GuillotineProblem.mem_normalCuts_iff.mp hq).1
      (inst.fittingPieces c₁).Nonempty ∧
      IsDimNormalized inst c₁ o ∧
      ¬ IsDimNormalized inst c₁ o.other ∧
      ¬ IsSizeNormalized inst c₁ := by
  let inst := remarkCounterexampleInst
  let j := inst.originalPlate
  have hfit0 : inst.fitsPlate 0 j := by simp [inst, j, remarkCounterexampleInst]
  have hfit1 : inst.fitsPlate 1 j := by simp [inst, j, remarkCounterexampleInst]
  have huniv : inst.fittingPieces j = Finset.univ := by
    ext x
    simp only [GuillotineProblem.mem_fittingPieces_iff, Finset.mem_univ, iff_true]
    fin_cases x <;> [exact hfit0; exact hfit1]
  have hfitj : (inst.fittingPieces j).Nonempty :=
    ⟨0, GuillotineProblem.mem_fittingPieces_iff.mpr hfit0⟩
  have hlenj : IsLengthNormalized inst j := by
    refine isDimNormalized_iff_isNormalSum.mpr
      ⟨hfitj, GuillotineProblem.isNormalSum_iff.mpr
        ⟨fun i ↦ if i = 1 then 1 else 0, ?_, ?_, ?_⟩⟩
    · intro i hi; simp [huniv] at hi
    · intro i; fin_cases i <;> simp [inst, remarkCounterexampleInst]
    · rw [huniv, Fin.sum_univ_two]
      simp [inst, j, remarkCounterexampleInst]
  have hwidj : IsWidthNormalized inst j := by
    refine isDimNormalized_iff_isNormalSum.mpr
      ⟨hfitj, GuillotineProblem.isNormalSum_iff.mpr ⟨fun _ ↦ 1, ?_, ?_, ?_⟩⟩
    · intro i hi; simp [huniv] at hi
    · intro i; fin_cases i <;> simp [inst, remarkCounterexampleInst]
    · rw [huniv, Fin.sum_univ_two]
      simp [inst, j, remarkCounterexampleInst]
  have hq : 3 ∈ inst.normalCuts j .vertical := by
    refine GuillotineProblem.mem_normalCuts_iff.mpr
      ⟨by omega, by simp [inst, j, remarkCounterexampleInst], ?_⟩
    have h3 : (inst.pieces 0).dim .vertical = 3 := by simp [inst, remarkCounterexampleInst]
    rw [← h3]
    exact inst.piece_dim_isNormalSum hfit0 .vertical
  let c₁ := j.cutChild₁ .vertical 3 (GuillotineProblem.mem_normalCuts_iff.mp hq).1
  have hfit0_c1 : inst.fitsPlate 0 c₁ := by
    simp [c₁, Plate.cutChild₁_def, inst, j, remarkCounterexampleInst]
  have hnfit1_c1 : ¬ inst.fitsPlate 1 c₁ := by
    simp [c₁, Plate.cutChild₁_def, inst, j, remarkCounterexampleInst]
  have hfp_c1 : inst.fittingPieces c₁ = {0} := by
    ext x
    rw [GuillotineProblem.mem_fittingPieces_iff, Finset.mem_singleton]
    fin_cases x
    · exact iff_of_true hfit0_c1 rfl
    · exact iff_of_false hnfit1_c1 (by decide)
  have hfit_c1 : (inst.fittingPieces c₁).Nonempty := ⟨0, by simp [hfp_c1]⟩
  have hc1_len : IsDimNormalized inst c₁ .vertical := by
    refine isDimNormalized_iff_isNormalSum.mpr ⟨hfit_c1, ?_⟩
    have hc1v : c₁.dim .vertical = (inst.pieces 0).dim .vertical := by
      simp [c₁, Plate.cutChild₁_def, inst, remarkCounterexampleInst]
    rw [hc1v]
    exact inst.piece_dim_isNormalSum hfit0_c1 .vertical
  have hc1_not_wid : ¬ IsDimNormalized inst c₁ .horizontal := by
    intro hwid
    rcases isDimNormalized_iff_isNormalSum.mp hwid with ⟨_, hsum_c1⟩
    rcases GuillotineProblem.isNormalSum_iff.mp hsum_c1 with ⟨n, _, hdem, hsum⟩
    rw [hfp_c1, Finset.sum_singleton] at hsum
    have hc1w : c₁.dim .horizontal = 9 := by
      simp [c₁, Plate.cutChild₁_def, inst, j, remarkCounterexampleInst]
    have hp0w : (inst.pieces 0).dim .horizontal = 5 := by
      simp [inst, remarkCounterexampleInst]
    rw [hc1w, hp0w] at hsum
    have hn0 : n 0 ≤ 1 := by simpa [inst, remarkCounterexampleInst] using hdem 0
    omega
  refine ⟨inst, j, .vertical, 3, hq, ⟨hlenj, hwidj⟩, hfit_c1, hc1_len, ?_, ?_⟩
  · simpa [CutOrientation.other_vertical] using hc1_not_wid
  · intro hsz
    exact hc1_not_wid hsz.2

/-- **Sharp Repair 1 of Remark (`revised_PPG2KP.tex:331-333`)**: For *every* plate `j` and every
normal cut `q ∈ inst.normalCuts j o`, the first child `c₁ = j.cutChild₁ o q hq₀` is always
nonempty-fitting and normalized along the cut orientation `o`. -/
theorem first_child_cut_dim_normalized {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    {j : Plate} {o : CutOrientation} {q : ℕ} (hq : q ∈ inst.normalCuts j o) :
    let c₁ := j.cutChild₁ o q (GuillotineProblem.mem_normalCuts_iff.mp hq).1
    (inst.fittingPieces c₁).Nonempty ∧ IsDimNormalized inst c₁ o := by
  intro c₁
  rcases GuillotineProblem.mem_normalCuts_iff.mp hq with ⟨hq₀, _, hsum_j⟩
  rcases GuillotineProblem.isNormalSum_iff.mp hsum_j with ⟨n, hzero, hdem, hsum⟩
  have hex : ∃ i ∈ inst.fittingPieces j, 0 < n i := by
    by_contra hall
    push Not at hall
    have hq0 : q = 0 := by
      rw [hsum]
      exact Finset.sum_eq_zero fun i hi ↦ by simp [Nat.eq_zero_of_le_zero (hall i hi)]
    omega
  rcases hex with ⟨i₀, hi₀, hn₀⟩
  have hfit_sub : ∀ i ∈ inst.fittingPieces j, 0 < n i → inst.fitsPlate i c₁ := by
    intro i hi hni
    have hfi := GuillotineProblem.fitsPlate_iff.mp
      (GuillotineProblem.mem_fittingPieces_iff.mp hi)
    have hdimle : (inst.pieces i).dim o ≤ q := by
      rw [hsum]
      exact le_trans (Nat.le_mul_of_pos_left _ hni)
        (Finset.single_le_sum (f := fun x ↦ n x * (inst.pieces x).dim o)
          (fun _ _ ↦ Nat.zero_le _) hi)
    refine GuillotineProblem.fitsPlate_iff.mpr ?_
    cases o
    · simp only [c₁, Plate.cutChild₁_def, Plate.length_withDim_horizontal,
        Plate.width_withDim_horizontal]
      exact ⟨hfi.1, by simpa [PieceSpec.dim_horizontal] using hdimle⟩
    · simp only [c₁, Plate.cutChild₁_def, Plate.length_withDim_vertical,
        Plate.width_withDim_vertical]
      exact ⟨by simpa [PieceSpec.dim_vertical] using hdimle, hfi.2⟩
  have hfit_c1 : (inst.fittingPieces c₁).Nonempty :=
    ⟨i₀, GuillotineProblem.mem_fittingPieces_iff.mpr (hfit_sub i₀ hi₀ hn₀)⟩
  refine ⟨hfit_c1, isDimNormalized_iff_isNormalSum.mpr
    ⟨hfit_c1, GuillotineProblem.isNormalSum_iff.mpr ⟨n, ?_, hdem, ?_⟩⟩⟩
  · intro i hi
    by_cases hni : 0 < n i
    · by_cases hij : i ∈ inst.fittingPieces j
      · exact absurd (GuillotineProblem.mem_fittingPieces_iff.mpr (hfit_sub i hij hni)) hi
      · exact hzero i hij
    · omega
  · simp only [c₁, Plate.dim_cutChild₁_same]
    conv_lhs => rw [hsum]
    refine (Finset.sum_subset
      (GuillotineProblem.fittingPieces_mono (j.cutChild₁_le o q hq₀
        (GuillotineProblem.mem_normalCuts_iff.mp hq).2.1)) ?_).symm
    intro i hij hic1
    by_cases hni : 0 < n i
    · exact absurd (GuillotineProblem.mem_fittingPieces_iff.mpr (hfit_sub i hij hni)) hic1
    · have : n i = 0 := by omega
      simp [this]

/-- **Sharp Repair 2 of Remark (`revised_PPG2KP.tex:331-333`)**: If `j` is size-normalized,
`q ∈ inst.normalCuts j o`, and the first child `c₁` retains the same fitting piece set
(`inst.fittingPieces c₁ = inst.fittingPieces j`), then `c₁` is size-normalized. -/
theorem first_child_size_normalized_of_same_fittingPieces {ι : Type*} [Fintype ι]
    (inst : GuillotineProblem ι) {j : Plate} (hj : IsSizeNormalized inst j)
    {o : CutOrientation} {q : ℕ} (hq : q ∈ inst.normalCuts j o)
    (hsame : inst.fittingPieces
      (j.cutChild₁ o q (GuillotineProblem.mem_normalCuts_iff.mp hq).1) = inst.fittingPieces j) :
    IsSizeNormalized inst (j.cutChild₁ o q (GuillotineProblem.mem_normalCuts_iff.mp hq).1) := by
  let c₁ := j.cutChild₁ o q (GuillotineProblem.mem_normalCuts_iff.mp hq).1
  obtain ⟨hfit_c1, hcut⟩ := first_child_cut_dim_normalized inst hq
  have hother_j : IsDimNormalized inst j o.other := by
    cases o
    · have hj1 := hj.1
      rw [isLengthNormalized_def] at hj1
      simpa [CutOrientation.other_horizontal] using hj1
    · have hj2 := hj.2
      rw [isWidthNormalized_def] at hj2
      simpa [CutOrientation.other_vertical] using hj2
  rcases isDimNormalized_iff_isNormalSum.mp hother_j with ⟨_, hsum_j⟩
  have hother_c1 : IsDimNormalized inst c₁ o.other := by
    refine isDimNormalized_iff_isNormalSum.mpr ⟨hfit_c1, ?_⟩
    have hdim_eq : c₁.dim o.other = j.dim o.other := Plate.dim_cutChild₁_other j o q _
    rw [hdim_eq]
    rcases GuillotineProblem.isNormalSum_iff.mp hsum_j with ⟨n, hzero, hdem, hsum⟩
    refine GuillotineProblem.isNormalSum_iff.mpr ⟨n, ?_, hdem, ?_⟩
    · intro i hi
      rw [hsame] at hi
      exact hzero i hi
    · rw [hsame]
      exact hsum
  cases o
  · rw [isSizeNormalized_def, isLengthNormalized_def, isWidthNormalized_def]
    exact ⟨by simpa [CutOrientation.other_horizontal] using hother_c1, hcut⟩
  · rw [isSizeNormalized_def, isLengthNormalized_def, isWidthNormalized_def]
    exact ⟨hcut, by simpa [CutOrientation.other_vertical] using hother_c1⟩

/-! ### 4. Example (`revised_PPG2KP.tex:405-407`): Plate of length `21` cut at `12` -/

private noncomputable def example21Inst : GuillotineProblem (Fin 2) :=
  ⟨⟨21, 1, by omega, by omega⟩, fun i ↦
    if i = 0 then ⟨5, 1, 1, 2, by omega, by omega, by omega, by omega⟩
    else ⟨7, 1, 1, 3, by omega, by omega, by omega, by omega⟩⟩

/-- **Example (`revised_PPG2KP.tex:405-407`)**: Given pieces with lengths `[5, 7]` and demands
`[2, 3]` and a size-normalized plate of length `21`, a normal cut at `12` creates a second child
of length `9` whose length is not normalized. -/
theorem example_plate_21_cut_12 :
    ∃ (inst : GuillotineProblem (Fin 2)) (j : Plate) (q : ℕ)
      (hq : q ∈ inst.normalCuts j .vertical),
      j.length = 21 ∧ q = 12 ∧
      IsSizeNormalized inst j ∧
      let c₂ := j.cutChild₂ .vertical q (GuillotineProblem.mem_normalCuts_iff.mp hq).2.1
      c₂.length = 9 ∧
      ¬ IsLengthNormalized inst c₂ ∧
      ¬ IsSizeNormalized inst c₂ := by
  let inst := example21Inst
  let j := inst.originalPlate
  have hfit0 : inst.fitsPlate 0 j := by simp [inst, j, example21Inst]
  have hfit1 : inst.fitsPlate 1 j := by simp [inst, j, example21Inst]
  have huniv : inst.fittingPieces j = Finset.univ := by
    ext x
    simp only [GuillotineProblem.mem_fittingPieces_iff, Finset.mem_univ, iff_true]
    fin_cases x <;> [exact hfit0; exact hfit1]
  have hfitj : (inst.fittingPieces j).Nonempty :=
    ⟨0, GuillotineProblem.mem_fittingPieces_iff.mpr hfit0⟩
  have hlenj : IsLengthNormalized inst j := by
    refine isDimNormalized_iff_isNormalSum.mpr
      ⟨hfitj, GuillotineProblem.isNormalSum_iff.mpr
        ⟨fun i ↦ if i = 1 then 3 else 0, ?_, ?_, ?_⟩⟩
    · intro i hi; simp [huniv] at hi
    · intro i; fin_cases i <;> simp [inst, example21Inst]
    · rw [huniv, Fin.sum_univ_two]
      simp [inst, j, example21Inst]
  have hwidj : IsWidthNormalized inst j := by
    refine isDimNormalized_iff_isNormalSum.mpr ⟨hfitj, ?_⟩
    have hjw : j.dim .horizontal = (inst.pieces 0).dim .horizontal := by
      simp [inst, j, example21Inst]
    rw [hjw]
    exact inst.piece_dim_isNormalSum hfit0 .horizontal
  have hq : 12 ∈ inst.normalCuts j .vertical := by
    refine GuillotineProblem.mem_normalCuts_iff.mpr
      ⟨by omega, by simp [inst, j, example21Inst],
        GuillotineProblem.isNormalSum_iff.mpr ⟨fun _ ↦ 1, ?_, ?_, ?_⟩⟩
    · intro i hi; simp [huniv] at hi
    · intro i; fin_cases i <;> simp [inst, example21Inst]
    · rw [huniv, Fin.sum_univ_two]
      simp [inst, example21Inst]
  let c₂ := j.cutChild₂ .vertical 12 (GuillotineProblem.mem_normalCuts_iff.mp hq).2.1
  have hc2_len : c₂.length = 9 := by
    simp [c₂, Plate.cutChild₂_def, inst, j, example21Inst]
  have hc2_not_len : ¬ IsLengthNormalized inst c₂ := by
    intro hlen2
    rcases isDimNormalized_iff_isNormalSum.mp hlen2 with ⟨_, hsum_c2⟩
    rcases GuillotineProblem.isNormalSum_iff.mp hsum_c2 with ⟨n, _, hdem, hsum⟩
    have huniv2 : inst.fittingPieces c₂ = Finset.univ := by
      ext x
      simp only [GuillotineProblem.mem_fittingPieces_iff, Finset.mem_univ, iff_true]
      fin_cases x <;> simp [c₂, Plate.cutChild₂_def, inst, j, example21Inst]
    rw [huniv2, Fin.sum_univ_two] at hsum
    have hc2v : c₂.dim .vertical = 9 := by simp [hc2_len]
    have hp0v : (inst.pieces 0).dim .vertical = 5 := by simp [inst, example21Inst]
    have hp1v : (inst.pieces 1).dim .vertical = 7 := by simp [inst, example21Inst]
    rw [hc2v, hp0v, hp1v] at hsum
    have hn0 : n 0 ≤ 2 := by simpa [inst, example21Inst] using hdem 0
    have hn1 : n 1 ≤ 3 := by simpa [inst, example21Inst] using hdem 1
    omega
  refine ⟨inst, j, 12, hq, by simp [inst, j, example21Inst], rfl, ⟨hlenj, hwidj⟩, hc2_len,
    hc2_not_len, fun hsz ↦ hc2_not_len hsz.1⟩

end Papers.arxiv_2111_06348

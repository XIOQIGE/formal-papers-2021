module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling
   Cheng, "A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations",
   arXiv:2104.09925 (v1), https://arxiv.org/abs/2104.09925. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import PaperLib.InformationTheory.Entropy.MarkovChain
public import Papers.arxiv_2104_09925.PrefixRateBounds
public import Papers.arxiv_2104_09925.RateRegion

/-!
# Categorised Correlation Structures and Thresholded Graph Total Rate Bound

Formalization of the first part of Section V (``) of Rosen, Abu-Mahfouz,
and Cheng (`arXiv:2104.09925v1`): thresholded correlation adjacency matrices $\boldsymbol{C}$,
lower-triangular neighbor sets $S_i$, and Theorem 3 (unconditional conservative total rate bound,
corner-point achievability, exact converse under graph conditional independence, and strict-gap
witness with an admissible rate allocation achieving strictly less than the thresholded bound).

## Main declarations

- `Papers.arxiv_2104_09925.thresholdCorrMatrix`,
  `Papers.arxiv_2104_09925.lowerCorrNeighbors`,
  `Papers.arxiv_2104_09925.mem_lowerCorrNeighbors_thresholdCorrMatrix_iff`,
  `Papers.arxiv_2104_09925.graphCorrTotalRateBound`,
  `Papers.arxiv_2104_09925.graphCorrCornerPoint`,
  `Papers.arxiv_2104_09925.totalRate_graphCorrCornerPoint`,
  `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_graphCorrCornerPoint`,
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_of_graphCorrTotalRateBound_le`,
  `Papers.arxiv_2104_09925.shannonEntropyRVReal_le_graphCorrTotalRateBound`,
  `Papers.arxiv_2104_09925.HasGraphCondIndep`,
  `Papers.arxiv_2104_09925.graphCorrTotalRateBound_eq_shannonEntropyRVReal`,
  `Papers.arxiv_2104_09925.graphCorrTotalRateBound_le_totalRate`,
  `Papers.arxiv_2104_09925.exists_thresholdCorrMatrix_strict_gap`.

## Source correspondence

In `bounds_paper.tex` (`arXiv:2104.09925v1`):
- Section V (``), thresholded correlation adjacency matrix $\boldsymbol{C}$
  and lower-triangular neighbor sets $S_i$:
  `thresholdCorrMatrix`, `lowerCorrNeighbors`, `mem_lowerCorrNeighbors_thresholdCorrMatrix_iff`.
- Section V, Theorem 3 (lower-triangular neighbor total rate bound, corner point, exact converse
  under graph conditional independence, and strict-gap witness):
  `graphCorrTotalRateBound`, `shannonEntropyRVReal_le_graphCorrTotalRateBound`,
  `graphCorrCornerPoint`, `totalRate_graphCorrCornerPoint`,
  `isSlepianWolfAdmissible_graphCorrCornerPoint`,
  `exists_isSlepianWolfAdmissible_of_graphCorrTotalRateBound_le`, `HasGraphCondIndep`,
  `graphCorrTotalRateBound_eq_shannonEntropyRVReal`, `graphCorrTotalRateBound_le_totalRate`,
  `exists_thresholdCorrMatrix_strict_gap`.

## Formalization Notes

None in this module; for the omitted `+` signs in Theorem 4 and Lemma 2, see
`Papers/arxiv_2104_09925/DisjointGrouping.lean`,
`Papers/arxiv_2104_09925/ErrataCounterexamples.lean`, and `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability

namespace Papers.arxiv_2104_09925

/-! ### Thresholded correlation adjacency matrix and lower-triangular neighbor bound -/

/-- Thresholded correlation adjacency matrix with entry `fC i j` when `i ≠ j` and `τ ≤ fC i j`,
and `0` otherwise. -/
def thresholdCorrMatrix {N : ℕ} (fC : Fin N → Fin N → ℝ) (τ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j ∨ fC i j < τ then 0 else fC i j

/-- Definitional unfolding of `thresholdCorrMatrix`. -/
lemma thresholdCorrMatrix_def {N : ℕ} (fC : Fin N → Fin N → ℝ) (τ : ℝ) :
    thresholdCorrMatrix fC τ =
      Matrix.of fun i j ↦ if i = j ∨ fC i j < τ then 0 else fC i j := by rfl

/-- Entrywise evaluation of `thresholdCorrMatrix`. -/
@[simp, grind =] theorem thresholdCorrMatrix_apply {N : ℕ} (fC : Fin N → Fin N → ℝ) (τ : ℝ)
    (i j : Fin N) :
    thresholdCorrMatrix fC τ i j = if i = j ∨ fC i j < τ then 0 else fC i j := by rfl

/-- Diagonal entries of `thresholdCorrMatrix` vanish. -/
theorem thresholdCorrMatrix_diag {N : ℕ} (fC : Fin N → Fin N → ℝ) (τ : ℝ) (i : Fin N) :
    thresholdCorrMatrix fC τ i i = 0 := by
  simp [thresholdCorrMatrix_apply]

/-- Lower-triangular correlation neighbor set $\{j < i \mid C_{i,j} \ne 0\}$ of node `i`. -/
def lowerCorrNeighbors {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : Finset (Fin N) :=
  (Finset.Iio i).filter fun j ↦ C i j ≠ 0

/-- Definitional unfolding of `lowerCorrNeighbors`. -/
lemma lowerCorrNeighbors_def {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    lowerCorrNeighbors C i = (Finset.Iio i).filter fun j ↦ C i j ≠ 0 := by rfl

/-- Membership characterization for `lowerCorrNeighbors`. -/
@[simp, grind =] theorem mem_lowerCorrNeighbors_iff {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    j ∈ lowerCorrNeighbors C i ↔ j < i ∧ C i j ≠ 0 := by
  simp [lowerCorrNeighbors_def]

/-- Every lower-triangular correlation neighbor of `i` strictly precedes `i`. -/
theorem lowerCorrNeighbors_subset_Iio {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    lowerCorrNeighbors C i ⊆ Finset.Iio i :=
  Finset.filter_subset _ _

/-- Membership characterization for `lowerCorrNeighbors` of a thresholded correlation matrix. -/
theorem mem_lowerCorrNeighbors_thresholdCorrMatrix_iff {N : ℕ} (fC : Fin N → Fin N → ℝ)
    (τ : ℝ) (i j : Fin N) :
    j ∈ lowerCorrNeighbors (thresholdCorrMatrix fC τ) i ↔
      j < i ∧ τ ≤ fC i j ∧ fC i j ≠ 0 := by
  rw [mem_lowerCorrNeighbors_iff, thresholdCorrMatrix_apply]
  split_ifs with h
  · simp only [ne_eq, not_true_eq_false, and_false, false_iff, not_and]
    rintro hji hτ _
    rcases h with rfl | hlt
    · exact lt_irrefl _ hji
    · exact not_lt_of_ge hτ hlt
  · push Not at h
    exact ⟨fun ⟨hji, hne⟩ ↦ ⟨hji, h.2, hne⟩, fun ⟨hji, _, hne⟩ ↦ ⟨hji, hne⟩⟩

/-- Total rate bound $H_{P,\mathbb{R}}(X_0) + \sum_{i \ne 0} H_{P,\mathbb{R}}(X_i \mid X_{S_i})$
associated with the lower-triangular correlation neighbor sets of `C`. -/
def graphCorrTotalRateBound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  shannonEntropyRVReal (X 0) P +
    ∑ i ∈ Finset.univ.erase (0 : Fin N),
      condEntropyRVReal (X i) (coordBlock X (lowerCorrNeighbors C i)) P

/-- Definitional unfolding of `graphCorrTotalRateBound`. -/
lemma graphCorrTotalRateBound_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ) :
    graphCorrTotalRateBound X P C =
      shannonEntropyRVReal (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVReal (X i) (coordBlock X (lowerCorrNeighbors C i)) P := by rfl

/-- Evaluation of `graphCorrTotalRateBound`. -/
@[simp, grind =] theorem graphCorrTotalRateBound_apply {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ) :
    graphCorrTotalRateBound X P C =
      shannonEntropyRVReal (X 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin N),
          condEntropyRVReal (X i) (coordBlock X (lowerCorrNeighbors C i)) P := by rfl

/-- Corner-point rate tuple achieving `graphCorrTotalRateBound X P C`. -/
def graphCorrCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) : ℝ :=
  if i.val = 0 then shannonEntropyRVReal (X i) P
  else condEntropyRVReal (X i) (coordBlock X (lowerCorrNeighbors C i)) P

/-- Definitional unfolding of `graphCorrCornerPoint`. -/
lemma graphCorrCornerPoint_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) :
    graphCorrCornerPoint X P C i =
      if i.val = 0 then shannonEntropyRVReal (X i) P
      else condEntropyRVReal (X i) (coordBlock X (lowerCorrNeighbors C i)) P := by rfl

/-- Coordinate evaluation of `graphCorrCornerPoint`. -/
@[simp, grind =] theorem graphCorrCornerPoint_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) :
    graphCorrCornerPoint X P C i =
      if i.val = 0 then shannonEntropyRVReal (X i) P
      else condEntropyRVReal (X i) (coordBlock X (lowerCorrNeighbors C i)) P := by rfl

/-- Total encoding rate of `graphCorrCornerPoint X P C` equals `graphCorrTotalRateBound X P C`. -/
theorem totalRate_graphCorrCornerPoint {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ) :
    totalRate (graphCorrCornerPoint X P C) = graphCorrTotalRateBound X P C := by
  rw [totalRate_apply, graphCorrTotalRateBound_apply,
    ← Finset.add_sum_erase Finset.univ (graphCorrCornerPoint X P C) (Finset.mem_univ (0 : Fin N))]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [graphCorrCornerPoint_apply]
  split_ifs with hi0
  · exact False.elim (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi) hi0)
  · rfl

/-- For any matrix `C`, `graphCorrCornerPoint X P C` is Slepian–Wolf admissible. -/
theorem isSlepianWolfAdmissible_graphCorrCornerPoint {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P)
    (C : Matrix (Fin N) (Fin N) ℝ) :
    IsSlepianWolfAdmissible X P (graphCorrCornerPoint X P C) := by
  refine isSlepianWolfAdmissible_of_subset_prefix_le X P hX
    (lowerCorrNeighbors C) (lowerCorrNeighbors_subset_Iio C)
    (graphCorrCornerPoint X P C) fun i ↦ ?_
  rw [graphCorrCornerPoint_apply]
  split_ifs with hi
  · have hsub : lowerCorrNeighbors C i = ∅ := by
      ext j
      simp only [mem_lowerCorrNeighbors_iff, Fin.lt_def, hi, Nat.not_lt_zero, false_and,
        Finset.notMem_empty]
    rw [condEntropyRVReal_coordBlock_congr X P (hX i) hX hsub]
    exact (condEntropyRVReal_coordBlock_empty X (hX i)).le
  · exact le_rfl

/-- Any total rate `R_T ≥ graphCorrTotalRateBound X P C` is realized by a Slepian–Wolf
admissible rate vector. -/
theorem exists_isSlepianWolfAdmissible_of_graphCorrTotalRateBound_le {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (C : Matrix (Fin N) (Fin N) ℝ)
    (R_T : ℝ) (hRT : graphCorrTotalRateBound X P C ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P R ∧ totalRate R = R_T :=
  exists_isSlepianWolfAdmissible_of_subset_prefix_bound_le X P hX
    (lowerCorrNeighbors C) (lowerCorrNeighbors_subset_Iio C) R_T hRT

/-- Unconditional conservative bound: for any matrix `C` and any discrete sources `X`,
$H_{P,\mathbb{R}}(X_0, \dots, X_{N-1}) \le \mathrm{graphCorrTotalRateBound}(X, P, C)$. -/
theorem shannonEntropyRVReal_le_graphCorrTotalRateBound {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (C : Matrix (Fin N) (Fin N) ℝ) :
    shannonEntropyRVReal (fun ω i ↦ X i ω) P ≤ graphCorrTotalRateBound X P C := by
  rw [← totalRate_graphCorrCornerPoint X P C]
  exact shannonEntropyRVReal_le_totalRate_of_isSlepianWolfAdmissible X P hX
    (graphCorrCornerPoint X P C) (isSlepianWolfAdmissible_graphCorrCornerPoint X P hX C)

/-- Graph conditional independence relative to `C`: each node `X i` is conditionally independent
of its non-neighbor predecessors `{j < i | C i j = 0}` given `lowerCorrNeighbors C i`. -/
def HasGraphCondIndep {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    (C : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i : Fin N,
    blockCondIndep X P {i}
      ((Finset.Iio i \ lowerCorrNeighbors C i : Finset (Fin N)) : Set (Fin N))
      (lowerCorrNeighbors C i : Set (Fin N))

/-- Definitional unfolding of `HasGraphCondIndep`. -/
lemma hasGraphCondIndep_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ i, MeasurableSpace (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    (C : Matrix (Fin N) (Fin N) ℝ) :
    HasGraphCondIndep X P C =
      (∀ i : Fin N,
        blockCondIndep X P {i}
          ((Finset.Iio i \ lowerCorrNeighbors C i : Finset (Fin N)) : Set (Fin N))
          (lowerCorrNeighbors C i : Set (Fin N))) := by rfl

/-- Characterization of `HasGraphCondIndep`. -/
@[simp, grind =] theorem hasGraphCondIndep_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, MeasurableSpace (α i)] (X : ∀ i : Fin N, Ω → α i)
    (P : Measure Ω) (C : Matrix (Fin N) (Fin N) ℝ) :
    HasGraphCondIndep X P C ↔
      ∀ i : Fin N,
        blockCondIndep X P {i}
          ((Finset.Iio i \ lowerCorrNeighbors C i : Finset (Fin N)) : Set (Fin N))
          (lowerCorrNeighbors C i : Set (Fin N)) := Iff.rfl

/-- Under `HasGraphCondIndep X P C`, `graphCorrTotalRateBound X P C` equals the joint Shannon
entropy $H_{P,\mathbb{R}}(X_0, \dots, X_{N-1})$. -/
theorem graphCorrTotalRateBound_eq_shannonEntropyRVReal {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (C : Matrix (Fin N) (Fin N) ℝ)
    (hCI : HasGraphCondIndep X P C) :
    graphCorrTotalRateBound X P C = shannonEntropyRVReal (fun ω i ↦ X i ω) P := by
  rw [shannonEntropyRVReal_eq_add_sum_erase_zero X P fun i ↦ (hX i).aemeasurable,
    graphCorrTotalRateBound_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (condEntropyRVReal_coordBlock_eq_of_blockCondIndep hX i
    (lowerCorrNeighbors_subset_Iio C i) (hCI i)).symm

/-- Converse bound under graph conditional independence: if `HasGraphCondIndep X P C` holds, then
every Slepian–Wolf admissible rate tuple `R` satisfies
`graphCorrTotalRateBound X P C ≤ totalRate R`. -/
theorem graphCorrTotalRateBound_le_totalRate {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (C : Matrix (Fin N) (Fin N) ℝ)
    (hCI : HasGraphCondIndep X P C) (R : Fin N → ℝ) (hR : IsSlepianWolfAdmissible X P R) :
    graphCorrTotalRateBound X P C ≤ totalRate R := by
  rw [graphCorrTotalRateBound_eq_shannonEntropyRVReal X P hX C hCI]
  exact shannonEntropyRVReal_le_totalRate_of_isSlepianWolfAdmissible X P
    (fun i ↦ (hX i).aemeasurable) R hR

/-! ### Strict-gap witness under thresholded weak correlation -/

private def twoNodeCorrMeasure : Measure (Fin 4) :=
  (PMF.uniformFintype (Fin 4)).toMeasure

private instance : IsProbabilityMeasure twoNodeCorrMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

private def twoNodeSrc0 : Fin 4 → Bool :=
  fun z ↦ decide (z.val < 2)

private def twoNodeSrc1 : Fin 4 → Bool :=
  fun z ↦ decide (z.val = 0)

private lemma twoNodeCorrMeasure_singleton (z : Fin 4) :
    twoNodeCorrMeasure {z} = (4 : ℝ≥0∞)⁻¹ := by
  rw [twoNodeCorrMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
    PMF.uniformFintype_apply, Fintype.card_fin]
  norm_num

private lemma condEntropyRVReal_twoNode_lt :
    condEntropyRVReal twoNodeSrc1 twoNodeSrc0 twoNodeCorrMeasure <
      shannonEntropyRVReal twoNodeSrc1 twoNodeCorrMeasure := by
  have hle : condEntropyRVReal twoNodeSrc1 twoNodeSrc0 twoNodeCorrMeasure ≤
      shannonEntropyRVReal twoNodeSrc1 twoNodeCorrMeasure :=
    condEntropyRVReal_le_shannonEntropyRVReal
      (Measurable.of_discrete : Measurable twoNodeSrc1).aemeasurable
      (Measurable.of_discrete : Measurable twoNodeSrc0).aemeasurable
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hind : twoNodeSrc1 ⟂ᵢ[twoNodeCorrMeasure] twoNodeSrc0 :=
    (condEntropyRVReal_eq_shannonEntropyRVReal_iff
      (Measurable.of_discrete : Measurable twoNodeSrc1).aemeasurable
      (Measurable.of_discrete : Measurable twoNodeSrc0).aemeasurable).mp heq
  have hinter : twoNodeCorrMeasure (twoNodeSrc1 ⁻¹' {true} ∩ twoNodeSrc0 ⁻¹' {false}) =
      twoNodeCorrMeasure (twoNodeSrc1 ⁻¹' {true}) *
        twoNodeCorrMeasure (twoNodeSrc0 ⁻¹' {false}) :=
    hind.meas_inter ⟨{true}, measurableSet_singleton true, rfl⟩
      ⟨{false}, measurableSet_singleton false, rfl⟩
  have h0 : twoNodeSrc1 ⁻¹' {true} ∩ twoNodeSrc0 ⁻¹' {false} = ∅ := by
    ext z; fin_cases z <;> simp [twoNodeSrc1, twoNodeSrc0]
  have h1 : twoNodeSrc1 ⁻¹' {true} = ({0} : Set (Fin 4)) := by
    ext z; fin_cases z <;> simp [twoNodeSrc1]
  have h2 : twoNodeSrc0 ⁻¹' {false} = ({2} ∪ {3} : Set (Fin 4)) := by
    ext z; fin_cases z <;> simp [twoNodeSrc0]
  rw [h0, measure_empty, h1, h2,
    measure_union (by simp) (measurableSet_singleton _),
    twoNodeCorrMeasure_singleton, twoNodeCorrMeasure_singleton, twoNodeCorrMeasure_singleton]
    at hinter
  have hne : (4 : ℝ≥0∞)⁻¹ * ((4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹) ≠ 0 := by norm_num
  exact hne hinter.symm

/-- Concrete two-node witness where positive weak correlation $0 < f_C(X_1, X_0) < \tau$ is
thresholded to zero, yielding a strict gap between the joint Shannon entropy and
`graphCorrTotalRateBound`, together with a Slepian–Wolf admissible rate allocation achieving
strictly less than `graphCorrTotalRateBound`. -/
theorem exists_thresholdCorrMatrix_strict_gap :
    ∃ (P : Measure (Fin 4)) (X : ∀ _ : Fin 2, Fin 4 → Bool)
      (fC : Fin 2 → Fin 2 → ℝ) (τ : ℝ),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧
      0 < fC 1 0 ∧ fC 1 0 < τ ∧
      shannonEntropyRVReal (fun ω i ↦ X i ω) P <
        graphCorrTotalRateBound X P (thresholdCorrMatrix fC τ) ∧
      ∃ R : Fin 2 → ℝ, IsSlepianWolfAdmissible X P R ∧
        totalRate R < graphCorrTotalRateBound X P (thresholdCorrMatrix fC τ) := by
  let P : Measure (Fin 4) := twoNodeCorrMeasure
  let X : ∀ _ : Fin 2, Fin 4 → Bool := fun i ↦ match i with
    | ⟨0, _⟩ => twoNodeSrc0
    | ⟨1, _⟩ => twoNodeSrc1
  have hX : ∀ i, Measurable (X i) := fun _ ↦ Measurable.of_discrete
  let fC : Fin 2 → Fin 2 → ℝ := fun i j ↦ (mutualInfoRV (X i) (X j) P).toReal
  let τ : ℝ := fC 1 0 + 1
  have hfC_pos : 0 < fC 1 0 := by
    dsimp only [fC]
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hX 1).aemeasurable (hX 0).aemeasurable]
    exact sub_pos.mpr condEntropyRVReal_twoNode_lt
  have hfC_lt : fC 1 0 < τ := lt_add_one _
  have hS1 : lowerCorrNeighbors (thresholdCorrMatrix fC τ) 1 = ∅ := by
    ext j
    fin_cases j <;> simp [mem_lowerCorrNeighbors_iff, thresholdCorrMatrix_apply, τ]
  have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have hbound : graphCorrTotalRateBound X P (thresholdCorrMatrix fC τ) =
      shannonEntropyRVReal twoNodeSrc0 P + shannonEntropyRVReal twoNodeSrc1 P := by
    rw [graphCorrTotalRateBound_apply, herase, Finset.sum_singleton,
      condEntropyRVReal_coordBlock_congr X P (hX 1).aemeasurable
        (fun i ↦ (hX i).aemeasurable) hS1,
      condEntropyRVReal_coordBlock_empty X (hX 1).aemeasurable]
  have hjoint : shannonEntropyRVReal (fun ω i ↦ X i ω) P =
      shannonEntropyRVReal twoNodeSrc0 P + condEntropyRVReal twoNodeSrc1 twoNodeSrc0 P := by
    rw [shannonEntropyRVReal_eq_add_sum_erase_zero X P fun i ↦ (hX i).aemeasurable,
      herase, Finset.sum_singleton]
    have hiio1 : Finset.Iio (1 : Fin 2) = {0} := by decide
    rw [condEntropyRVReal_coordBlock_congr X P (hX 1).aemeasurable
        (fun i ↦ (hX i).aemeasurable) hiio1,
      condEntropyRVReal_coordBlock_singleton X 0 (hX 1).aemeasurable (hX 0).aemeasurable]
  have hgap : shannonEntropyRVReal (fun ω i ↦ X i ω) P <
      graphCorrTotalRateBound X P (thresholdCorrMatrix fC τ) := by
    rw [hjoint, hbound]
    linarith [condEntropyRVReal_twoNode_lt]
  let R : Fin 2 → ℝ := fun i ↦
    if i = 0 then shannonEntropyRVReal (X 0) P
    else condEntropyRVReal (X 1) (coordBlock X (Finset.Iio 1)) P
  have hR_adm : IsSlepianWolfAdmissible X P R := by
    refine isSlepianWolfAdmissible_of_subset_prefix_le X P
      (fun i ↦ (hX i).aemeasurable) Finset.Iio (fun _ ↦ Subset.rfl) R fun i ↦ ?_
    by_cases hi : i = 0
    · subst hi
      simp only [R, ↓reduceIte]
      exact (condEntropyRVReal_coordBlock_Iio_zero X P (hX 0).aemeasurable).le
    · have hi1 : i = 1 := by fin_cases i <;> [exact absurd rfl hi; rfl]
      subst hi1
      simp only [R, one_ne_zero, ↓reduceIte, le_rfl]
  have hR_tot : totalRate R = shannonEntropyRVReal (fun ω i ↦ X i ω) P := by
    rw [totalRate_apply, Fin.sum_univ_two,
      shannonEntropyRVReal_eq_add_sum_erase_zero X P fun i ↦ (hX i).aemeasurable,
      herase, Finset.sum_singleton]
    simp [R]
  exact ⟨P, X, fC, τ, inferInstance, hX, hfC_pos, hfC_lt, hgap,
    R, hR_adm, hR_tot.symm ▸ hgap⟩

end Papers.arxiv_2104_09925

end

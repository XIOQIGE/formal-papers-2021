module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxing Wu, Chaoyue Tan, Gül Deniz Çaylı,
   and Peide Liu, "On the algebraic structures of the space of interval-valued intuitionistic
   fuzzy numbers", arXiv:2112.03026 (v1), https://arxiv.org/abs/2112.03026. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Interval-Valued Intuitionistic Fuzzy Numbers, Sets, and Admissible Orders

This module formalizes interval-valued intuitionistic fuzzy sets (IVIFSs), interval-valued
intuitionistic fuzzy numbers (IVIFNs), score and accuracy functions, Xu's ranking preorder, the
inclusion partial order, admissible orders, and the compact Euclidean topology on the space of
all IVIFNs from Sections 2.2 and 3 of Xinxing Wu, Chaoyue Tan, Gül Deniz Çaylı, and Peide Liu,
*"On the algebraic structures of the space of interval-valued intuitionistic fuzzy numbers"*
(`arXiv:2112.03026v1`):

1. **IVIFNs and IVIFSs**: `Fuzzy.IVIFN` models pairs
   `⟨[μ^L, μ^R], [ν^L, ν^R]⟩` of subintervals of `[0, 1]` satisfying `μ^R + ν^R ≤ 1`, with
   indeterminacy endpoints `Fuzzy.IVIFN.piL` and `Fuzzy.IVIFN.piR`, the traditional IFS subclass
   `Fuzzy.IVIFN.IsIFS`, `Fuzzy.IVIFS X := X → Fuzzy.IVIFN`, extremal elements
   `Fuzzy.IVIFN.botIVIFN` and `Fuzzy.IVIFN.topIVIFN`, and compact Hausdorff topology
   (`CompactSpace Fuzzy.IVIFN`, `T2Space Fuzzy.IVIFN`).
2. **Score, accuracy, and Xu's ranking principle**: `Fuzzy.IVIFN.score` (`S(α) ∈ [-1, 1]`),
   `Fuzzy.IVIFN.accuracy` (`H(α) ∈ [0, 1]`), Xu's ranking preorder `Fuzzy.IVIFN.leXu` and strict
   weak order `Fuzzy.IVIFN.ltXu`, together with the explicit non-antisymmetry witness
   `Fuzzy.IVIFN.exists_score_eq_accuracy_eq_ne`.
3. **Inclusion partial order and admissible orders**: `⊆` on `Fuzzy.IVIFN`
   (`Fuzzy.IVIFN.Subset`, `Fuzzy.IVIFN.isPartialOrder_subset`) and `Fuzzy.IVIFN.IsAdmissibleOrder`
   characterizing total orders refining `⊆`.

## Main declarations

* `Fuzzy.IVIFN`, `Fuzzy.IVIFS`
* `Fuzzy.IVIFN.memInterval`, `Fuzzy.IVIFN.nonmemInterval`, `Fuzzy.IVIFN.piL`, `Fuzzy.IVIFN.piR`,
  `Fuzzy.IVIFN.indeterminacyInterval`, `Fuzzy.IVIFN.IsIFS`
* `Fuzzy.IVIFN.botIVIFN`, `Fuzzy.IVIFN.topIVIFN`
* `Fuzzy.IVIFN.toVec`, `Fuzzy.IVIFN.instCompactSpace`, `Fuzzy.IVIFN.instT2Space`
* `Fuzzy.IVIFN.score`, `Fuzzy.IVIFN.accuracy`, `Fuzzy.IVIFN.score_mem_Icc`,
  `Fuzzy.IVIFN.accuracy_mem_Icc`
* `Fuzzy.IVIFN.ltXu`, `Fuzzy.IVIFN.leXu`, `Fuzzy.IVIFN.isPreorder_leXu`,
  `Fuzzy.IVIFN.total_leXu`, `Fuzzy.IVIFN.exists_score_eq_accuracy_eq_ne`
* `Fuzzy.IVIFN.Subset`, `Fuzzy.IVIFN.isPartialOrder_subset`, `Fuzzy.IVIFN.IsAdmissibleOrder`

## Source correspondence

* Section 2.2,  and indeterminacy degree: `Fuzzy.IVIFN`, `Fuzzy.IVIFS`,
  `Fuzzy.IVIFN.piL`, `Fuzzy.IVIFN.piR`, `Fuzzy.IVIFN.indeterminacyInterval`, `Fuzzy.IVIFN.IsIFS`.
* Section 2.2, Definition 2.5: `Fuzzy.IVIFN.score`, `Fuzzy.IVIFN.accuracy`,
  `Fuzzy.IVIFN.score_mem_Icc`.
* Section 2.2, : `Fuzzy.IVIFN.ltXu`, `Fuzzy.IVIFN.leXu`,
  `Fuzzy.IVIFN.isPreorder_leXu`, `Fuzzy.IVIFN.total_leXu`,
  `Fuzzy.IVIFN.exists_score_eq_accuracy_eq_ne`.
* Section 3, : `Fuzzy.IVIFN.botIVIFN`, `Fuzzy.IVIFN.topIVIFN`.
* Section 3, : `Fuzzy.IVIFN.Subset`, `Fuzzy.IVIFN.isPartialOrder_subset`.
* Section 3, Definition 3.4: `Fuzzy.IVIFN.IsAdmissibleOrder`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Fuzzy

/-- An interval-valued intuitionistic fuzzy number (IVIFN) `⟨[μL, μR], [νL, νR]⟩`, consisting of
closed subintervals `[μL, μR] ⊆ [0, 1]` and `[νL, νR] ⊆ [0, 1]` with `μR + νR ≤ 1`. -/
@[ext]
structure IVIFN where
  /-- Lower membership endpoint `μ^L`. -/
  muL : ℝ
  /-- Upper membership endpoint `μ^R`. -/
  muR : ℝ
  /-- Lower non-membership endpoint `ν^L`. -/
  nuL : ℝ
  /-- Upper non-membership endpoint `ν^R`. -/
  nuR : ℝ
  /-- Non-negativity of `μ^L`. -/
  zero_le_muL : 0 ≤ muL
  /-- Interval ordering `μ^L ≤ μ^R`. -/
  muL_le_muR : muL ≤ muR
  /-- Non-negativity of `ν^L`. -/
  zero_le_nuL : 0 ≤ nuL
  /-- Interval ordering `ν^L ≤ ν^R`. -/
  nuL_le_nuR : nuL ≤ nuR
  /-- Sum of upper endpoints is bounded by `1`. -/
  muR_add_nuR_le_one : muR + nuR ≤ 1

namespace IVIFN

section BasicBounds

variable (α : IVIFN)

theorem zero_le_muR : 0 ≤ α.muR :=
  α.zero_le_muL.trans α.muL_le_muR

theorem zero_le_nuR : 0 ≤ α.nuR :=
  α.zero_le_nuL.trans α.nuL_le_nuR

theorem muR_le_one : α.muR ≤ 1 := by
  linarith [α.zero_le_nuR, α.muR_add_nuR_le_one]

theorem nuR_le_one : α.nuR ≤ 1 := by
  linarith [α.zero_le_muR, α.muR_add_nuR_le_one]

theorem muL_le_one : α.muL ≤ 1 :=
  α.muL_le_muR.trans α.muR_le_one

theorem nuL_le_one : α.nuL ≤ 1 :=
  α.nuL_le_nuR.trans α.nuR_le_one

theorem muL_add_nuL_le_one : α.muL + α.nuL ≤ 1 := by
  linarith [α.muL_le_muR, α.nuL_le_nuR, α.muR_add_nuR_le_one]

theorem muL_mem_Icc : α.muL ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨α.zero_le_muL, α.muL_le_one⟩

theorem muR_mem_Icc : α.muR ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨α.zero_le_muR, α.muR_le_one⟩

theorem nuL_mem_Icc : α.nuL ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨α.zero_le_nuL, α.nuL_le_one⟩

theorem nuR_mem_Icc : α.nuR ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨α.zero_le_nuR, α.nuR_le_one⟩

/-- The membership degree interval `[μ^L, μ^R]`. -/
def memInterval : Set ℝ := Set.Icc α.muL α.muR

theorem memInterval_def : α.memInterval = Set.Icc α.muL α.muR := rfl

/-- The non-membership degree interval `[ν^L, ν^R]`. -/
def nonmemInterval : Set ℝ := Set.Icc α.nuL α.nuR

theorem nonmemInterval_def : α.nonmemInterval = Set.Icc α.nuL α.nuR := rfl

theorem memInterval_subset_unit : α.memInterval ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc α.zero_le_muL α.muR_le_one

theorem nonmemInterval_subset_unit : α.nonmemInterval ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc α.zero_le_nuL α.nuR_le_one

/-- Lower indeterminacy endpoint `1 - μ^R - ν^R`. -/
def piL : ℝ := 1 - α.muR - α.nuR

theorem piL_def : α.piL = 1 - α.muR - α.nuR := rfl

/-- Upper indeterminacy endpoint `1 - μ^L - ν^L`. -/
def piR : ℝ := 1 - α.muL - α.nuL

theorem piR_def : α.piR = 1 - α.muL - α.nuL := rfl

theorem zero_le_piL : 0 ≤ α.piL := by
  rw [piL_def]
  linarith [α.muR_add_nuR_le_one]

theorem piL_le_piR : α.piL ≤ α.piR := by
  rw [piL_def, piR_def]
  linarith [α.muL_le_muR, α.nuL_le_nuR]

theorem piR_le_one : α.piR ≤ 1 := by
  rw [piR_def]
  linarith [α.zero_le_muL, α.zero_le_nuL]

/-- The indeterminacy degree interval `[1 - μ^R - ν^R, 1 - μ^L - ν^L]`. -/
def indeterminacyInterval : Set ℝ := Set.Icc α.piL α.piR

theorem indeterminacyInterval_def : α.indeterminacyInterval = Set.Icc α.piL α.piR := rfl

theorem indeterminacyInterval_subset_unit : α.indeterminacyInterval ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc α.zero_le_piL α.piR_le_one

/-- Two IVIFNs with identical membership and non-membership intervals are equal. -/
theorem ext_intervals {β : IVIFN} (hmu : α.memInterval = β.memInterval)
    (hnu : α.nonmemInterval = β.nonmemInterval) : α = β := by
  rw [memInterval_def, memInterval_def] at hmu
  rw [nonmemInterval_def, nonmemInterval_def] at hnu
  obtain ⟨hmuL, hmuR⟩ := (Set.Icc_eq_Icc_iff α.muL_le_muR).mp hmu
  obtain ⟨hnuL, hnuR⟩ := (Set.Icc_eq_Icc_iff α.nuL_le_nuR).mp hnu
  exact IVIFN.ext hmuL hmuR hnuL hnuR

/-- An IVIFN reduces to a traditional intuitionistic fuzzy value when both intervals degenerate to
singletons (`μ^L = μ^R` and `ν^L = ν^R`). -/
def IsIFS : Prop := α.muL = α.muR ∧ α.nuL = α.nuR

theorem isIFS_def : α.IsIFS ↔ α.muL = α.muR ∧ α.nuL = α.nuR := Iff.rfl

end BasicBounds

section Extremal

/-- The least IVIFN `⟨[0, 0], [1, 1]⟩`. -/
def botIVIFN : IVIFN where
  muL := 0
  muR := 0
  nuL := 1
  nuR := 1
  zero_le_muL := le_rfl
  muL_le_muR := le_rfl
  zero_le_nuL := zero_le_one
  nuL_le_nuR := le_rfl
  muR_add_nuR_le_one := by norm_num

/-- The greatest IVIFN `⟨[1, 1], [0, 0]⟩`. -/
def topIVIFN : IVIFN where
  muL := 1
  muR := 1
  nuL := 0
  nuR := 0
  zero_le_muL := zero_le_one
  muL_le_muR := le_rfl
  zero_le_nuL := le_rfl
  nuL_le_nuR := le_rfl
  muR_add_nuR_le_one := by norm_num

@[simp] theorem botIVIFN_muL : botIVIFN.muL = 0 := rfl
@[simp] theorem botIVIFN_muR : botIVIFN.muR = 0 := rfl
@[simp] theorem botIVIFN_nuL : botIVIFN.nuL = 1 := rfl
@[simp] theorem botIVIFN_nuR : botIVIFN.nuR = 1 := rfl

@[simp] theorem topIVIFN_muL : topIVIFN.muL = 1 := rfl
@[simp] theorem topIVIFN_muR : topIVIFN.muR = 1 := rfl
@[simp] theorem topIVIFN_nuL : topIVIFN.nuL = 0 := rfl
@[simp] theorem topIVIFN_nuR : topIVIFN.nuR = 0 := rfl

instance : Inhabited IVIFN := ⟨botIVIFN⟩

theorem botIVIFN_ne_topIVIFN : botIVIFN ≠ topIVIFN := by
  intro h
  have h01 : (0 : ℝ) = 1 := congrArg IVIFN.muL h
  norm_num at h01

instance : Nontrivial IVIFN := ⟨⟨botIVIFN, topIVIFN, botIVIFN_ne_topIVIFN⟩⟩

end Extremal

section Topology

/-- Embedding of an IVIFN `(μ^L, μ^R, ν^L, ν^R)` into `Fin 4 → ℝ`. -/
def toVec (α : IVIFN) : Fin 4 → ℝ
  | 0 => α.muL
  | 1 => α.muR
  | 2 => α.nuL
  | 3 => α.nuR

@[simp] theorem toVec_zero (α : IVIFN) : α.toVec 0 = α.muL := rfl
@[simp] theorem toVec_one (α : IVIFN) : α.toVec 1 = α.muR := rfl
@[simp] theorem toVec_two (α : IVIFN) : α.toVec 2 = α.nuL := rfl
@[simp] theorem toVec_three (α : IVIFN) : α.toVec 3 = α.nuR := rfl

theorem injective_toVec : Function.Injective toVec := by
  intro α β h
  exact IVIFN.ext
    (congrFun h 0) (congrFun h 1) (congrFun h 2) (congrFun h 3)

private lemma mem_range_toVec_iff (v : Fin 4 → ℝ) :
    v ∈ Set.range toVec ↔
      0 ≤ v 0 ∧ v 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ v 2 ≤ v 3 ∧ v 1 + v 3 ≤ 1 := by
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨α.zero_le_muL, α.muL_le_muR, α.zero_le_nuL, α.nuL_le_nuR, α.muR_add_nuR_le_one⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨⟨v 0, v 1, v 2, v 3, h0, h1, h2, h3, h4⟩, ?_⟩
    ext i
    fin_cases i <;> rfl

private lemma isClosed_range_toVec : IsClosed (Set.range toVec) := by
  have heq : Set.range toVec =
      {v : Fin 4 → ℝ | 0 ≤ v 0} ∩
      {v : Fin 4 → ℝ | v 0 ≤ v 1} ∩
      {v : Fin 4 → ℝ | 0 ≤ v 2} ∩
      {v : Fin 4 → ℝ | v 2 ≤ v 3} ∩
      {v : Fin 4 → ℝ | v 1 + v 3 ≤ 1} := by
    ext v
    rw [mem_range_toVec_iff]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact ((((isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le (continuous_apply 0) (continuous_apply 1))).inter
    (isClosed_le continuous_const (continuous_apply 2))).inter
    (isClosed_le (continuous_apply 2) (continuous_apply 3))).inter
    (isClosed_le ((continuous_apply 1).add (continuous_apply 3)) continuous_const)

private lemma range_toVec_subset_box :
    Set.range toVec ⊆ Set.univ.pi fun _ : Fin 4 ↦ Set.Icc (0 : ℝ) 1 := by
  rintro _ ⟨α, rfl⟩ i _
  fin_cases i
  · exact α.muL_mem_Icc
  · exact α.muR_mem_Icc
  · exact α.nuL_mem_Icc
  · exact α.nuR_mem_Icc

private lemma isCompact_range_toVec : IsCompact (Set.range toVec) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    isClosed_range_toVec range_toVec_subset_box

instance instTopologicalSpace : TopologicalSpace IVIFN :=
  TopologicalSpace.induced toVec inferInstance

theorem isEmbedding_toVec : Topology.IsEmbedding toVec where
  eq_induced := rfl
  injective := injective_toVec

theorem isClosedEmbedding_toVec : Topology.IsClosedEmbedding toVec where
  toIsEmbedding := isEmbedding_toVec
  isClosed_range := isClosed_range_toVec

instance instCompactSpace : CompactSpace IVIFN :=
  ⟨isEmbedding_toVec.isCompact_iff.mpr (by simpa using isCompact_range_toVec)⟩

instance instT2Space : T2Space IVIFN :=
  isEmbedding_toVec.t2Space

theorem continuous_toVec : Continuous toVec :=
  continuous_induced_dom

theorem continuous_muL : Continuous muL := by
  change Continuous (fun α : IVIFN ↦ α.toVec 0)
  exact (continuous_apply 0).comp continuous_toVec

theorem continuous_muR : Continuous muR := by
  change Continuous (fun α : IVIFN ↦ α.toVec 1)
  exact (continuous_apply 1).comp continuous_toVec

theorem continuous_nuL : Continuous nuL := by
  change Continuous (fun α : IVIFN ↦ α.toVec 2)
  exact (continuous_apply 2).comp continuous_toVec

theorem continuous_nuR : Continuous nuR := by
  change Continuous (fun α : IVIFN ↦ α.toVec 3)
  exact (continuous_apply 3).comp continuous_toVec

end Topology

section ScoreAndAccuracy

/-- The score function `S(α) = (μ^L + μ^R) / 2 - (ν^L + ν^R) / 2`. -/
noncomputable def score (α : IVIFN) : ℝ := (α.muL + α.muR) / 2 - (α.nuL + α.nuR) / 2

theorem score_def (α : IVIFN) :
    α.score = (α.muL + α.muR) / 2 - (α.nuL + α.nuR) / 2 := (rfl)

/-- The accuracy function `H(α) = (μ^L + μ^R) / 2 + (ν^L + ν^R) / 2`. -/
noncomputable def accuracy (α : IVIFN) : ℝ := (α.muL + α.muR) / 2 + (α.nuL + α.nuR) / 2

theorem accuracy_def (α : IVIFN) :
    α.accuracy = (α.muL + α.muR) / 2 + (α.nuL + α.nuR) / 2 := (rfl)

@[simp] theorem score_botIVIFN : botIVIFN.score = -1 := by
  rw [score_def]
  norm_num

@[simp] theorem score_topIVIFN : topIVIFN.score = 1 := by
  rw [score_def]
  norm_num

@[simp] theorem accuracy_botIVIFN : botIVIFN.accuracy = 1 := by
  rw [accuracy_def]
  norm_num

@[simp] theorem accuracy_topIVIFN : topIVIFN.accuracy = 1 := by
  rw [accuracy_def]
  norm_num

theorem score_mem_Icc (α : IVIFN) : α.score ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [score_def]
  refine ⟨?_, ?_⟩ <;> linarith [α.zero_le_muL, α.zero_le_muR, α.zero_le_nuL, α.zero_le_nuR,
    α.muL_le_one, α.muR_le_one, α.nuL_le_one, α.nuR_le_one]

theorem accuracy_mem_Icc (α : IVIFN) : α.accuracy ∈ Set.Icc (0 : ℝ) 1 := by
  rw [accuracy_def]
  refine ⟨?_, ?_⟩ <;> linarith [α.zero_le_muL, α.zero_le_muR, α.zero_le_nuL, α.zero_le_nuR,
    α.muL_add_nuL_le_one, α.muR_add_nuR_le_one]

theorem score_eq_neg_one_iff (α : IVIFN) : α.score = -1 ↔ α = botIVIFN := by
  constructor
  · intro h
    rw [score_def] at h
    simp only [IVIFN.ext_iff, botIVIFN_muL, botIVIFN_muR, botIVIFN_nuL, botIVIFN_nuR]
    exact ⟨by linarith [α.zero_le_muL, α.muL_le_muR, α.nuL_le_nuR, α.muR_add_nuR_le_one],
      by linarith [α.zero_le_muL, α.muL_le_muR, α.nuL_le_nuR, α.muR_add_nuR_le_one],
      by linarith [α.zero_le_muL, α.muL_le_muR, α.nuL_le_nuR, α.muR_add_nuR_le_one],
      by linarith [α.zero_le_muL, α.muL_le_muR, α.nuL_le_nuR, α.muR_add_nuR_le_one]⟩
  · rintro rfl
    exact score_botIVIFN

theorem score_eq_one_iff (α : IVIFN) : α.score = 1 ↔ α = topIVIFN := by
  constructor
  · intro h
    rw [score_def] at h
    simp only [IVIFN.ext_iff, topIVIFN_muL, topIVIFN_muR, topIVIFN_nuL, topIVIFN_nuR]
    exact ⟨by linarith [α.zero_le_nuL, α.muL_le_muR, α.nuL_le_nuR, α.muR_add_nuR_le_one],
      by linarith [α.zero_le_nuL, α.muL_le_muR, α.nuL_le_nuR, α.muR_add_nuR_le_one],
      by linarith [α.zero_le_nuL, α.muL_le_muR, α.nuL_le_nuR, α.muR_add_nuR_le_one],
      by linarith [α.zero_le_nuL, α.muL_le_muR, α.nuL_le_nuR, α.muR_add_nuR_le_one]⟩
  · rintro rfl
    exact score_topIVIFN

theorem muL_add_muR_div_two_eq (α : IVIFN) :
    (α.muL + α.muR) / 2 = (α.score + α.accuracy) / 2 := by
  rw [score_def, accuracy_def]
  ring

theorem nuL_add_nuR_div_two_eq (α : IVIFN) :
    (α.nuL + α.nuR) / 2 = (α.accuracy - α.score) / 2 := by
  rw [score_def, accuracy_def]
  ring

theorem continuous_score : Continuous score := by
  change Continuous (fun α : IVIFN ↦ (α.muL + α.muR) / 2 - (α.nuL + α.nuR) / 2)
  exact ((continuous_muL.add continuous_muR).div_const 2).sub
    ((continuous_nuL.add continuous_nuR).div_const 2)

theorem continuous_accuracy : Continuous accuracy := by
  change Continuous (fun α : IVIFN ↦ (α.muL + α.muR) / 2 + (α.nuL + α.nuR) / 2)
  exact ((continuous_muL.add continuous_muR).div_const 2).add
    ((continuous_nuL.add continuous_nuR).div_const 2)

end ScoreAndAccuracy

section XuRanking

/-- Xu's strict ranking relation on IVIFNs comparing `(S, H)` lexicographically. -/
def ltXu (α₁ α₂ : IVIFN) : Prop :=
  α₁.score < α₂.score ∨ (α₁.score = α₂.score ∧ α₁.accuracy < α₂.accuracy)

theorem ltXu_def (α₁ α₂ : IVIFN) :
    ltXu α₁ α₂ ↔ α₁.score < α₂.score ∨ (α₁.score = α₂.score ∧ α₁.accuracy < α₂.accuracy) :=
  Iff.rfl

/-- Xu's non-strict ranking preorder on IVIFNs comparing `(S, H)` lexicographically. -/
def leXu (α₁ α₂ : IVIFN) : Prop :=
  α₁.score < α₂.score ∨ (α₁.score = α₂.score ∧ α₁.accuracy ≤ α₂.accuracy)

theorem leXu_def (α₁ α₂ : IVIFN) :
    leXu α₁ α₂ ↔ α₁.score < α₂.score ∨ (α₁.score = α₂.score ∧ α₁.accuracy ≤ α₂.accuracy) :=
  Iff.rfl

theorem ltXu_iff_leXu_and_not_leXu (α₁ α₂ : IVIFN) :
    ltXu α₁ α₂ ↔ leXu α₁ α₂ ∧ ¬leXu α₂ α₁ := by
  rw [ltXu_def, leXu_def, leXu_def]
  constructor
  · rintro (h | ⟨hs, ha⟩)
    · refine ⟨Or.inl h, fun h2 ↦ ?_⟩
      rcases h2 with h2 | ⟨h2s, _⟩ <;> linarith
    · refine ⟨Or.inr ⟨hs, ha.le⟩, fun h2 ↦ ?_⟩
      rcases h2 with h2 | ⟨_, h2a⟩ <;> linarith
  · rintro ⟨h1 | ⟨hs, ha⟩, hn⟩
    · exact Or.inl h1
    · refine Or.inr ⟨hs, lt_of_le_of_ne ha fun heq ↦ hn (Or.inr ⟨hs.symm, heq.ge⟩)⟩

theorem isPreorder_leXu : IsPreorder IVIFN leXu where
  refl _ := Or.inr ⟨rfl, le_rfl⟩
  trans a b c hab hbc := by
    rw [leXu_def] at hab hbc ⊢
    rcases hab with hab | ⟨hs1, ha1⟩
    · rcases hbc with hbc | ⟨hs2, _⟩
      · exact Or.inl (hab.trans hbc)
      · exact Or.inl (hs2 ▸ hab)
    · rcases hbc with hbc | ⟨hs2, ha2⟩
      · exact Or.inl (hs1 ▸ hbc)
      · exact Or.inr ⟨hs1.trans hs2, ha1.trans ha2⟩

theorem total_leXu : Std.Total leXu where
  total a b := by
    rw [leXu_def, leXu_def]
    rcases lt_trichotomy a.score b.score with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.accuracy b.accuracy with ha | ha
      · exact Or.inl (Or.inr ⟨h, ha⟩)
      · exact Or.inr (Or.inr ⟨h.symm, ha⟩)
    · exact Or.inr (Or.inl h)

theorem isStrictWeakOrder_ltXu : IsStrictWeakOrder IVIFN ltXu where
  irrefl a h := by
    rw [ltXu_def] at h
    rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  trans a b c hab hbc := by
    rw [ltXu_def] at hab hbc ⊢
    rcases hab with hab | ⟨hs1, ha1⟩
    · rcases hbc with hbc | ⟨hs2, _⟩
      · exact Or.inl (hab.trans hbc)
      · exact Or.inl (hs2 ▸ hab)
    · rcases hbc with hbc | ⟨hs2, ha2⟩
      · exact Or.inl (hs1 ▸ hbc)
      · exact Or.inr ⟨hs1.trans hs2, ha1.trans ha2⟩
  incomp_trans a b c hab hbc := by
    rw [ltXu_def, ltXu_def] at hab hbc
    have hsa : a.score = b.score ∧ a.accuracy = b.accuracy := by
      rcases lt_trichotomy a.score b.score with hs | hs | hs
      · exact absurd (Or.inl hs) hab.1
      · refine ⟨hs, ?_⟩
        rcases lt_trichotomy a.accuracy b.accuracy with ha | ha | ha
        · exact absurd (Or.inr ⟨hs, ha⟩) hab.1
        · exact ha
        · exact absurd (Or.inr ⟨hs.symm, ha⟩) hab.2
      · exact absurd (Or.inl hs) hab.2
    have hsb : b.score = c.score ∧ b.accuracy = c.accuracy := by
      rcases lt_trichotomy b.score c.score with hs | hs | hs
      · exact absurd (Or.inl hs) hbc.1
      · refine ⟨hs, ?_⟩
        rcases lt_trichotomy b.accuracy c.accuracy with ha | ha | ha
        · exact absurd (Or.inr ⟨hs, ha⟩) hbc.1
        · exact ha
        · exact absurd (Or.inr ⟨hs.symm, ha⟩) hbc.2
      · exact absurd (Or.inl hs) hbc.2
    rw [ltXu_def, ltXu_def]
    constructor <;> rintro (h | ⟨_, h⟩) <;> linarith

/-- Explicit witness showing Xu's `(S, H)` ranking fails to separate distinct IVIFNs. -/
theorem exists_score_eq_accuracy_eq_ne :
    ∃ α₁ α₂ : IVIFN, α₁.score = α₂.score ∧ α₁.accuracy = α₂.accuracy ∧ α₁ ≠ α₂ := by
  refine ⟨⟨0.2, 0.4, 0.2, 0.4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨0.3, 0.3, 0.3, 0.3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ?_, ?_, ?_⟩
  · rw [score_def, score_def]
    norm_num
  · rw [accuracy_def, accuracy_def]
    norm_num
  · intro h
    have h0 : (0.2 : ℝ) = 0.3 := congrArg IVIFN.muL h
    norm_num at h0

theorem not_antisymm_leXu : ¬Std.Antisymm leXu := by
  intro h
  obtain ⟨α₁, α₂, hs, ha, hne⟩ := exists_score_eq_accuracy_eq_ne
  apply hne
  exact h.antisymm α₁ α₂ (Or.inr ⟨hs, ha.le⟩) (Or.inr ⟨hs.symm, ha.ge⟩)

end XuRanking

section InclusionAndAdmissible

/-- The inclusion partial order `α ⊆ β` on IVIFNs:
`μ_α^L ≤ μ_β^L`, `μ_α^R ≤ μ_β^R`, `ν_α^L ≥ ν_β^L`, and `ν_α^R ≥ ν_β^R`. -/
def Subset (α β : IVIFN) : Prop :=
  α.muL ≤ β.muL ∧ α.muR ≤ β.muR ∧ β.nuL ≤ α.nuL ∧ β.nuR ≤ α.nuR

instance : HasSubset IVIFN := ⟨Subset⟩

theorem subset_def (α β : IVIFN) :
    α ⊆ β ↔ α.muL ≤ β.muL ∧ α.muR ≤ β.muR ∧ β.nuL ≤ α.nuL ∧ β.nuR ≤ α.nuR :=
  Iff.rfl

theorem subset_iff (α β : IVIFN) :
    α ⊆ β ↔ α.muL ≤ β.muL ∧ α.muR ≤ β.muR ∧ β.nuL ≤ α.nuL ∧ β.nuR ≤ α.nuR :=
  Iff.rfl

theorem isPartialOrder_subset : IsPartialOrder IVIFN (· ⊆ ·) where
  refl _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.trans h1.2.2.2⟩
  antisymm _ _ h1 h2 := IVIFN.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2.1 h2.2.1)
    (le_antisymm h2.2.2.1 h1.2.2.1) (le_antisymm h2.2.2.2 h1.2.2.2)

@[simp] theorem botIVIFN_subset (α : IVIFN) : botIVIFN ⊆ α :=
  ⟨α.zero_le_muL, α.zero_le_muR, α.nuL_le_one, α.nuR_le_one⟩

@[simp] theorem subset_topIVIFN (α : IVIFN) : α ⊆ topIVIFN :=
  ⟨α.muL_le_one, α.muR_le_one, α.zero_le_nuL, α.zero_le_nuR⟩

/-- A binary relation `r` on `IVIFN` is an admissible order if it is a total order that refines
the inclusion partial order `⊆`. -/
def IsAdmissibleOrder (r : IVIFN → IVIFN → Prop) : Prop :=
  IsLinearOrder IVIFN r ∧ ∀ α β : IVIFN, α ⊆ β → r α β

theorem isAdmissibleOrder_def (r : IVIFN → IVIFN → Prop) :
    IsAdmissibleOrder r ↔ IsLinearOrder IVIFN r ∧ ∀ α β : IVIFN, α ⊆ β → r α β :=
  Iff.rfl

theorem IsAdmissibleOrder.bot_le {r : IVIFN → IVIFN → Prop} (hr : IsAdmissibleOrder r)
    (α : IVIFN) : r botIVIFN α :=
  hr.2 botIVIFN α (botIVIFN_subset α)

theorem IsAdmissibleOrder.le_top {r : IVIFN → IVIFN → Prop} (hr : IsAdmissibleOrder r)
    (α : IVIFN) : r α topIVIFN :=
  hr.2 α topIVIFN (subset_topIVIFN α)

end InclusionAndAdmissible

end IVIFN

/-- An interval-valued intuitionistic fuzzy set (IVIFS) on a universe `X`. -/
abbrev IVIFS (X : Type*) := X → IVIFN

namespace IVIFS

variable {X : Type*} (A : IVIFS X)

/-- Lower membership degree function `μ_A^L` of an IVIFS `A`. -/
def muL (x : X) : ℝ := (A x).muL

/-- Upper membership degree function `μ_A^R` of an IVIFS `A`. -/
def muR (x : X) : ℝ := (A x).muR

/-- Lower non-membership degree function `ν_A^L` of an IVIFS `A`. -/
def nuL (x : X) : ℝ := (A x).nuL

/-- Upper non-membership degree function `ν_A^R` of an IVIFS `A`. -/
def nuR (x : X) : ℝ := (A x).nuR

/-- Lower indeterminacy degree function `π_A^L` of an IVIFS `A`. -/
def piL (x : X) : ℝ := (A x).piL

/-- Upper indeterminacy degree function `π_A^R` of an IVIFS `A`. -/
def piR (x : X) : ℝ := (A x).piR

@[simp] theorem muL_apply (x : X) : A.muL x = (A x).muL := (rfl)
@[simp] theorem muR_apply (x : X) : A.muR x = (A x).muR := (rfl)
@[simp] theorem nuL_apply (x : X) : A.nuL x = (A x).nuL := (rfl)
@[simp] theorem nuR_apply (x : X) : A.nuR x = (A x).nuR := (rfl)
@[simp] theorem piL_apply (x : X) : A.piL x = (A x).piL := (rfl)
@[simp] theorem piR_apply (x : X) : A.piR x = (A x).piR := (rfl)

/-- An IVIFS reduces to a traditional IFS when `μ_A^L(x) = μ_A^R(x)` and `ν_A^L(x) = ν_A^R(x)`
for every `x ∈ X`. -/
def IsIFS : Prop := ∀ x : X, (A x).IsIFS

theorem isIFS_def : A.IsIFS ↔ ∀ x : X, (A x).IsIFS := Iff.rfl

end IVIFS

end Fuzzy

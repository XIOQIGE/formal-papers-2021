module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudesh K. Agrawal, John J. Hasenbein,
   "Detecting Viruses in Contact Networks with Unreliable Detectors", arXiv:2106.07788,
   https://arxiv.org/abs/2106.07788. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.RamseyCore
public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.SubmodularityRatio.Constrained
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.InformationTheory.Hamming
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Heuristic, Sample Detection Matrices, $c$-Cores, McNemar Tests, and Semi-Hamming Distance

Formalization of Sections 3.2, 4, and 5 and Appendices A--B of Agrawal and Hasenbein
(`arXiv:2106.07788`) under standard Lean axioms:

1. **Detection matrices (`VSM`, `VDM`, `SDM`)**: ragged path lists `Fin n → List V`, Boolean
   virtual-detection rows `Fin n → List Bool`, Hadamard filtering (`sdmRowNodes`, `sdmRows`,
   `hadamardMask`), the `SDM = VSM` identity at `r = 0`, the concrete `RA1PC` example, and the
   `TN11C` cardinality bound `|P_l| ≤ t₀ + 1` for sequences and graph walks.
2. **SDM greedy heuristic and `(1 - 1 / e)` guarantee**: `sdmCoverageObj`, monotonicity,
   submodularity (`TauCeti.IsSubmodular`), candidate-row degree equivalence with `marginalReturn`,
   `IsSDMGreedyRun` and `IsGreedyFamilyRun` cardinality `min k (Fintype.card V)`, `(1 - 1 / e)`
   and `(1 - (1 - 1 / k)^k)` guarantees, and a `Fin 5` greedy-versus-optimal witness.
3. **`$c$-core` decomposition**: `IsCoreSubset`, union closure, unique maximum characterization
   `cCore`, iterative peeling `peelSeq` converging in `≤ Fintype.card V` steps, bridge to
   `SimpleGraph.HasNonemptyCore`, checks on `wheelGraph 4`, and a disconnected `3`-core of a
   connected graph.
4. **McNemar procedure**: `mcNemarDiff`, `mcNemarVar`, exact identity
   `n^3 * mcNemarVar = n * (n₁₂ + n₂₁) - (n₁₂ - n₂₁)^2`, nonnegativity, and confidence-interval
   midpoint, symmetry, and sign properties (`mcNemarCI`).
5. **Semi-Hamming distance**: `semiHamming` and `semiHammingReal`, equal-cardinality identities,
   bridge to `hammingDist` on characteristic vectors `charVec`, metric axioms, and exact
   minimum-swap characterization (`IsSwapChain`).

## Main declarations

* `sdmRowNodes`, `sdmRows`, `hadamardMask`, `sdmRows_replicate_true`, `tn11c_card_image_le`,
  `Walk.card_toFinset_support_le`, `exampleRA1PC_hadamard`.
* `sdmCoverageCount`, `sdmCoverageObj`, `monotone_sdmCoverageObj`, `isSubmodular_sdmCoverageObj`,
  `candidateRows`, `candidateRowDegree`, `marginalReturn_sdmCoverageObj`,
  `isSDMGreedyStep_iff_isGreedyFamilyStep`, `sdmGreedy_card_eq_min`, `sdmGreedy_approx`,
  `isSDMGreedyRun_approx`, `exists_sdm_fin_five_greedy_vs_opt`.
* `IsCoreSubset`, `cCore`, `isCoreSubset_cCore`, `subset_cCore_of_isCoreSubset`,
  `eq_cCore_iff_isMaximumCore`, `peelStep`, `peelSeq`, `peelSeq_card_univ_eq_cCore`,
  `cCore_nonempty_iff_hasNonemptyCore`, `cCore_wheelGraph_four_three`,
  `cCore_wheelGraph_four_four`, `exists_connected_not_connected_induce_cCore`.
* `mcNemarDiff`, `mcNemarVar`, `mcNemarVar_mul_cube`, `mcNemarVar_nonneg`, `mcNemarCI`,
  `mcNemarCI_symm_mem`, `mcNemarCI_pos_of_lt`.
* `semiHamming`, `semiHammingReal`, `charVec`, `hammingDist_charVec`,
  `two_mul_semiHamming_eq_hammingDist`, `semiHamming_eq_zero_iff`, `semiHamming_triangle`,
  `SingleSwap`, `IsSwapChain`, `isLeast_isSwapChain_semiHamming`.

## Source correspondence

* `falsenegative.tex`: Section 3.2 (greedy guarantee), Section 4 (`VSM`, `VDM`, `SDM`, `RA1PC`
  example, greedy heuristic), Section 5.1 (McNemar CI), Section 5.4 (semi-hamming distance).
* `appendix.tex`: Appendix A (Definition 5, `$c$-core`), Appendix B (`|P_l| ≤ t₀ + 1` for `TN11C`).
-/

@[expose] public section

namespace Papers.arxiv_2106_07788

open scoped Finset

/-! ### 1. Virus Spread, Virtual Detection, and Successful Detection Matrices -/

section DetectionMatrices

/-- Hadamard row filter retaining distinct vertices `v` where the paired `Bool` entry is `true`. -/
def sdmRowNodes {V : Type*} [DecidableEq V] (vs : List V) (bs : List Bool) : Finset V :=
  ((vs.zip bs).filterMap fun p ↦ if p.2 then some p.1 else none).toFinset

/-- Definitional formula for `sdmRowNodes`. -/
theorem sdmRowNodes_def {V : Type*} [DecidableEq V] (vs : List V) (bs : List Bool) :
    sdmRowNodes vs bs =
      ((vs.zip bs).filterMap fun p ↦ if p.2 then some p.1 else none).toFinset := rfl

/-- Evaluation of `sdmRowNodes` on an empty vertex list. -/
@[simp, grind =]
theorem sdmRowNodes_nil_left {V : Type*} [DecidableEq V] (bs : List Bool) :
    sdmRowNodes ([] : List V) bs = ∅ := rfl

/-- Evaluation of `sdmRowNodes` on an empty virtual-detection list. -/
@[simp, grind =]
theorem sdmRowNodes_nil_right {V : Type*} [DecidableEq V] (vs : List V) :
    sdmRowNodes vs ([] : List Bool) = ∅ := by
  simp [sdmRowNodes]

/-- Evaluation of `sdmRowNodes` on a head visit with virtual detection (`true`). -/
@[simp, grind =]
theorem sdmRowNodes_cons_true {V : Type*} [DecidableEq V] (v : V) (vs : List V) (bs : List Bool) :
    sdmRowNodes (v :: vs) (true :: bs) = insert v (sdmRowNodes vs bs) := by
  simp [sdmRowNodes]

/-- Evaluation of `sdmRowNodes` on a head visit with a false negative (`false`). -/
@[simp, grind =]
theorem sdmRowNodes_cons_false {V : Type*} [DecidableEq V] (v : V) (vs : List V) (bs : List Bool) :
    sdmRowNodes (v :: vs) (false :: bs) = sdmRowNodes vs bs := by
  simp [sdmRowNodes]

/-- `v ∈ sdmRowNodes vs bs` iff `(v, true)` appears in `vs.zip bs`. -/
@[simp, grind =]
theorem mem_sdmRowNodes_iff {V : Type*} [DecidableEq V] {vs : List V} {bs : List Bool} {v : V} :
    v ∈ sdmRowNodes vs bs ↔ (v, true) ∈ vs.zip bs := by
  simp only [sdmRowNodes, List.mem_toFinset, List.mem_filterMap, Prod.exists]
  exact ⟨fun ⟨a, b, hab, h⟩ ↦ by cases b <;> simp_all, fun hv ↦ ⟨v, true, hv, rfl⟩⟩

/-- Positional membership characterization for `sdmRowNodes`. -/
theorem mem_sdmRowNodes_iff_exists_idx {V : Type*} [DecidableEq V] {vs : List V} {bs : List Bool}
    {v : V} :
    v ∈ sdmRowNodes vs bs ↔
      ∃ (k : ℕ) (h₁ : k < vs.length) (h₂ : k < bs.length), vs[k] = v ∧ bs[k] = true := by
  rw [mem_sdmRowNodes_iff, List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, hget⟩
    have hlt : k < vs.length ∧ k < bs.length := by rw [List.length_zip] at hk; omega
    rw [List.getElem_zip] at hget
    exact ⟨k, hlt.1, hlt.2, congrArg Prod.fst hget, congrArg Prod.snd hget⟩
  · rintro ⟨k, h₁, h₂, hv, hb⟩
    refine ⟨k, by rw [List.length_zip]; exact lt_min h₁ h₂, ?_⟩
    rw [List.getElem_zip]
    exact Prod.ext hv hb

/-- If every entry of `bs` is `true` and `vs.length ≤ bs.length`,
`sdmRowNodes` yields `vs.toFinset`. -/
theorem sdmRowNodes_of_forall_true {V : Type*} [DecidableEq V] {vs : List V} {bs : List Bool}
    (hlen : vs.length ≤ bs.length) (htrue : ∀ b ∈ bs, b = true) :
    sdmRowNodes vs bs = vs.toFinset := by
  ext v
  rw [mem_sdmRowNodes_iff_exists_idx, List.mem_toFinset, List.mem_iff_getElem]
  refine ⟨fun ⟨k, h₁, _, hv, _⟩ ↦ ⟨k, h₁, hv⟩, fun ⟨k, h₁, hv⟩ ↦ ?_⟩
  have h₂ : k < bs.length := h₁.trans_le hlen
  exact ⟨k, h₁, h₂, hv, htrue bs[k] (List.getElem_mem h₂)⟩

/-- Cardinality of `sdmRowNodes vs bs` is bounded by `vs.length`. -/
theorem card_sdmRowNodes_le_length {V : Type*} [DecidableEq V] (vs : List V) (bs : List Bool) :
    (sdmRowNodes vs bs).card ≤ vs.length :=
  (List.toFinset_card_le _).trans <|
    (List.length_filterMap_le _ _).trans <| (List.length_zip).trans_le (min_le_left _ _)

/-- Successful detection matrix rows `Fin n → Finset V` from VSM rows `vsm` and VDM bits `vdm`. -/
def sdmRows {n : ℕ} {V : Type*} [DecidableEq V] (vsm : Fin n → List V) (vdm : Fin n → List Bool) :
    Fin n → Finset V :=
  fun l ↦ sdmRowNodes (vsm l) (vdm l)

/-- Definitional formula for `sdmRows`. -/
theorem sdmRows_def {n : ℕ} {V : Type*} [DecidableEq V] (vsm : Fin n → List V)
    (vdm : Fin n → List Bool) (l : Fin n) :
    sdmRows vsm vdm l = sdmRowNodes (vsm l) (vdm l) := rfl

/-- Evaluation of `sdmRows` at row `l`. -/
@[simp, grind =]
theorem sdmRows_apply {n : ℕ} {V : Type*} [DecidableEq V] (vsm : Fin n → List V)
    (vdm : Fin n → List Bool) (l : Fin n) :
    sdmRows vsm vdm l = sdmRowNodes (vsm l) (vdm l) := rfl

/-- When detectors are reliable (`r = 0`, all-`true` VDM), `SDM` equals the `VSM` vertex sets. -/
theorem sdmRows_replicate_true {n : ℕ} {V : Type*} [DecidableEq V] (vsm : Fin n → List V)
    (l : Fin n) :
    sdmRows vsm (fun i ↦ List.replicate (vsm i).length true) l = (vsm l).toFinset :=
  sdmRowNodes_of_forall_true (by simp) fun _ hb ↦ List.eq_of_mem_replicate hb

/-- Entrywise integer Hadamard product encoding false-negative entries as `0`. -/
def hadamardMask (vs : List ℕ) (bs : List Bool) : List ℕ :=
  List.zipWith (fun v b ↦ if b then v else 0) vs bs

/-- Definitional formula for `hadamardMask`. -/
theorem hadamardMask_def (vs : List ℕ) (bs : List Bool) :
    hadamardMask vs bs = List.zipWith (fun v b ↦ if b then v else 0) vs bs := rfl

/-- For nonzero labels (`0 ∉ vs`), the nonzero entries of `hadamardMask` match `sdmRowNodes`. -/
theorem toFinset_filter_hadamardMask_eq {vs : List ℕ} {bs : List Bool} (h0 : 0 ∉ vs) :
    ((hadamardMask vs bs).filter (· ≠ 0)).toFinset = sdmRowNodes vs bs := by
  ext v
  rw [List.mem_toFinset, List.mem_filter, mem_sdmRowNodes_iff_exists_idx]
  simp only [hadamardMask_def, List.mem_iff_getElem, List.length_zipWith, List.getElem_zipWith]
  constructor
  · rintro ⟨⟨k, hk, hget⟩, hne⟩
    have hlt : k < vs.length ∧ k < bs.length := by omega
    cases hbk : bs[k] with
    | false =>
      simp only [hbk, Bool.false_eq_true, ↓reduceIte] at hget
      exact absurd hget.symm (by simpa using hne)
    | true =>
      simp only [hbk, ↓reduceIte] at hget
      exact ⟨k, hlt.1, hlt.2, hget, hbk⟩
  · rintro ⟨k, h₁, h₂, hv, hb⟩
    refine ⟨⟨k, lt_min h₁ h₂, by simp [hb, hv]⟩, ?_⟩
    simp only [ne_eq, decide_eq_true_eq]
    intro hv0
    exact h0 (hv0 ▸ hv ▸ List.getElem_mem h₁)

/-- Concrete `RA1PC` Virus Spread Matrix (`n = 3`, `t₀ = 2`). -/
def exampleRA1PCVSM : Fin 3 → List ℕ
  | 0 => [5, 192, 3, 7, 13]
  | 1 => [4, 3, 5]
  | 2 => [1, 11, 13, 23]

/-- Concrete `RA1PC` Virtual Detection Matrix (`n = 3`, `t₀ = 2`). -/
def exampleRA1PCVDM : Fin 3 → List Bool
  | 0 => [true, false, true, false, true]
  | 1 => [false, true, true]
  | 2 => [false, true, true, true]

/-- Concrete `RA1PC` Successful Detection Matrix (`n = 3`, `t₀ = 2`). -/
def exampleRA1PCSDM : Fin 3 → List ℕ
  | 0 => [5, 0, 3, 0, 13]
  | 1 => [0, 3, 5]
  | 2 => [0, 11, 13, 23]

/-- Hadamard-product and row-set verification of the `RA1PC` matrix example. -/
theorem exampleRA1PC_hadamard :
    (∀ l : Fin 3, hadamardMask (exampleRA1PCVSM l) (exampleRA1PCVDM l) = exampleRA1PCSDM l) ∧
      sdmRows exampleRA1PCVSM exampleRA1PCVDM 0 = {5, 3, 13} ∧
      sdmRows exampleRA1PCVSM exampleRA1PCVDM 1 = {3, 5} ∧
      sdmRows exampleRA1PCVSM exampleRA1PCVDM 2 = {11, 13, 23} := by
  decide

/-- `TN11C` infected-set cardinality bound for discrete-time vertex sequences `Fin (t₀ + 1) → V`. -/
theorem tn11c_card_image_le {V : Type*} [DecidableEq V] (t₀ : ℕ) (path : Fin (t₀ + 1) → V) :
    (Finset.univ.image path).card ≤ t₀ + 1 :=
  Finset.card_image_le.trans (by simp)

/-- `TN11C` infected-set cardinality bound for graph walks `p : G.Walk u v` of length `≤ t₀`. -/
theorem Walk.card_toFinset_support_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) {t₀ : ℕ} (hp : p.length ≤ t₀) :
    p.support.toFinset.card ≤ t₀ + 1 :=
  (List.toFinset_card_le p.support).trans <| p.length_support.trans_le (Nat.add_le_add_right hp 1)

end DetectionMatrices

/-! ### 2. Greedy Heuristic on SDM and `(1 - 1 / e)` Approximation Guarantee -/

section SDMGreedy

variable {n : ℕ} {V : Type*} [DecidableEq V]

/-- Number of SDM sample rows `l : Fin n` detected by `S`. -/
def sdmCoverageCount (sdm : Fin n → Finset V) (S : Finset V) : ℕ :=
  #{l : Fin n | (S ∩ sdm l).Nonempty}

/-- Definitional formula for `sdmCoverageCount`. -/
theorem sdmCoverageCount_def (sdm : Fin n → Finset V) (S : Finset V) :
    sdmCoverageCount sdm S = #{l : Fin n | (S ∩ sdm l).Nonempty} := rfl

/-- Sample-average detection probability objective over `n` SDM rows
(totaling to `0` at `n = 0`). -/
noncomputable def sdmCoverageObj (sdm : Fin n → Finset V) (S : Finset V) : ℝ :=
  (n : ℝ)⁻¹ * (#{l : Fin n | (S ∩ sdm l).Nonempty} : ℝ)

/-- Definitional formula for `sdmCoverageObj`. -/
theorem sdmCoverageObj_def (sdm : Fin n → Finset V) (S : Finset V) :
    sdmCoverageObj sdm S = (n : ℝ)⁻¹ * (#{l : Fin n | (S ∩ sdm l).Nonempty} : ℝ) := rfl

/-- Expresses `sdmCoverageObj` in terms of `sdmCoverageCount`. -/
@[grind =]
theorem sdmCoverageObj_eq_inv_mul_count (sdm : Fin n → Finset V) (S : Finset V) :
    sdmCoverageObj sdm S = (n : ℝ)⁻¹ * (sdmCoverageCount sdm S : ℝ) := rfl

/-- On zero samples (`n = 0`), `sdmCoverageObj` vanishes. -/
@[simp]
theorem sdmCoverageObj_zero_rows (sdm : Fin 0 → Finset V) (S : Finset V) :
    sdmCoverageObj sdm S = 0 := by
  simp [sdmCoverageObj]

/-- Empty detector set detects zero rows: `sdmCoverageObj sdm ∅ = 0`. -/
@[simp, grind =]
theorem sdmCoverageObj_empty (sdm : Fin n → Finset V) :
    sdmCoverageObj sdm ∅ = 0 := by
  simp [sdmCoverageObj]

/-- `sdmCoverageObj` is nonnegative. -/
theorem sdmCoverageObj_nonneg (sdm : Fin n → Finset V) (S : Finset V) :
    0 ≤ sdmCoverageObj sdm S := by
  rw [sdmCoverageObj_def]
  positivity

/-- `sdmCoverageObj` is at most `1`. -/
theorem sdmCoverageObj_le_one (sdm : Fin n → Finset V) (S : Finset V) :
    sdmCoverageObj sdm S ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcount : (#{l : Fin n | (S ∩ sdm l).Nonempty} : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [sdmCoverageObj_def]
    calc
      (n : ℝ)⁻¹ * (#{l : Fin n | (S ∩ sdm l).Nonempty} : ℝ) ≤ (n : ℝ)⁻¹ * n :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'

/-- `sdmCoverageObj sdm` is monotone under set inclusion. -/
theorem monotone_sdmCoverageObj (sdm : Fin n → Finset V) :
    Monotone (sdmCoverageObj sdm) := by
  intro A B hAB
  rw [sdmCoverageObj_def, sdmCoverageObj_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Nat.cast_le.mpr (Finset.card_le_card fun l hl ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  obtain ⟨x, hx⟩ := hl
  exact ⟨x, Finset.mem_inter.mpr ⟨hAB (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩

private lemma isSubmodular_indicator_row (P : Finset V) :
    TauCeti.IsSubmodular (fun S : Finset V ↦ if (S ∩ P).Nonempty then (1 : ℝ) else 0) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  change (if ((A ∪ B) ∩ P).Nonempty then (1 : ℝ) else 0) +
      (if ((A ∩ B) ∩ P).Nonempty then (1 : ℝ) else 0) ≤
    (if (A ∩ P).Nonempty then (1 : ℝ) else 0) + (if (B ∩ P).Nonempty then (1 : ℝ) else 0)
  by_cases hA : (A ∩ P).Nonempty <;> by_cases hB : (B ∩ P).Nonempty
  · simp only [hA, hB, ↓reduceIte]; split_ifs <;> norm_num
  · have hi : ¬ (A ∩ (B ∩ P)).Nonempty := fun ⟨x, hx⟩ ↦
      hB ⟨x, (Finset.mem_inter.mp hx).2⟩
    have hu : ((A ∪ B) ∩ P).Nonempty := let ⟨x, hx⟩ := hA
      ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_left B (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩⟩
    simp [hA, hB, hi, hu]
  · have hi : ¬ (A ∩ (B ∩ P)).Nonempty := fun ⟨x, hx⟩ ↦
      hA ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2⟩⟩
    have hu : ((A ∪ B) ∩ P).Nonempty := let ⟨x, hx⟩ := hB
      ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_right A (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩⟩
    simp [hA, hB, hi, hu]
  · have hu : ¬ ((A ∪ B) ∩ P).Nonempty := by
      rintro ⟨x, hx⟩
      rw [Finset.mem_inter, Finset.mem_union] at hx
      rcases hx.1 with hxA | hxB
      · exact hA ⟨x, Finset.mem_inter.mpr ⟨hxA, hx.2⟩⟩
      · exact hB ⟨x, Finset.mem_inter.mpr ⟨hxB, hx.2⟩⟩
    have hi : ¬ (A ∩ (B ∩ P)).Nonempty := fun ⟨x, hx⟩ ↦
      hA ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2⟩⟩
    simp [hA, hB, hu, hi]

/-- `sdmCoverageObj sdm` is submodular (`TauCeti.IsSubmodular`). -/
theorem isSubmodular_sdmCoverageObj (sdm : Fin n → Finset V) :
    TauCeti.IsSubmodular (sdmCoverageObj sdm) := by
  have hsum : TauCeti.IsSubmodular
      (fun S : Finset V ↦ ∑ l : Fin n, if (S ∩ sdm l).Nonempty then (1 : ℝ) else 0) := by
    rw [TauCeti.isSubmodular_def]
    intro A B
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ ↦ (isSubmodular_indicator_row (sdm l)).apply A B
  have hsmul := hsum.smul (c := (n : ℝ)⁻¹) (by positivity)
  refine (TauCeti.isSubmodular_def _).mpr fun A B ↦ ?_
  have heq : ∀ S, ((n : ℝ)⁻¹ •
      ∑ l : Fin n, if (S ∩ sdm l).Nonempty then (1 : ℝ) else 0) = sdmCoverageObj sdm S := by
    intro S
    rw [smul_eq_mul, sdmCoverageObj_def, Finset.sum_boole]
  simpa only [heq] using hsmul.apply A B

/-- `sdmCoverageObj sdm` is a polymatroid rank function. -/
theorem isPolymatroidFn_sdmCoverageObj (sdm : Fin n → Finset V) :
    IsPolymatroidFn (sdmCoverageObj sdm) :=
  ⟨sdmCoverageObj_empty sdm, monotone_sdmCoverageObj sdm, isSubmodular_sdmCoverageObj sdm⟩

/-- Candidate rows at detector set `S`: rows of `sdm` disjoint from `S`. -/
def candidateRows (sdm : Fin n → Finset V) (S : Finset V) : Finset (Fin n) :=
  Finset.univ.filter fun l ↦ Disjoint S (sdm l)

/-- Definitional formula for `candidateRows`. -/
theorem candidateRows_def (sdm : Fin n → Finset V) (S : Finset V) :
    candidateRows sdm S = Finset.univ.filter fun l ↦ Disjoint S (sdm l) := rfl

/-- Membership characterization for `candidateRows`. -/
@[simp, grind =]
theorem mem_candidateRows_iff {sdm : Fin n → Finset V} {S : Finset V} {l : Fin n} :
    l ∈ candidateRows sdm S ↔ Disjoint S (sdm l) := by
  simp [candidateRows]

/-- Number of candidate rows at `S` containing vertex `j`. -/
def candidateRowDegree (sdm : Fin n → Finset V) (S : Finset V) (j : V) : ℕ :=
  #{l ∈ candidateRows sdm S | j ∈ sdm l}

/-- Definitional formula for `candidateRowDegree`. -/
theorem candidateRowDegree_def (sdm : Fin n → Finset V) (S : Finset V) (j : V) :
    candidateRowDegree sdm S j = #{l ∈ candidateRows sdm S | j ∈ sdm l} := rfl

/-- Exact marginal coverage-count increment equals `candidateRowDegree sdm S j`. -/
theorem sdmCoverageCount_insert_sub (sdm : Fin n → Finset V) (j : V) (S : Finset V) :
    sdmCoverageCount sdm (insert j S) - sdmCoverageCount sdm S = candidateRowDegree sdm S j := by
  let A := Finset.univ.filter fun l : Fin n ↦ ((insert j S) ∩ sdm l).Nonempty
  let B := Finset.univ.filter fun l : Fin n ↦ (S ∩ sdm l).Nonempty
  have hBA : B ⊆ A := fun l hl ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    obtain ⟨x, hx⟩ := hl
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).1,
      (Finset.mem_inter.mp hx).2⟩⟩
  have hsdiff : A \ B = (candidateRows sdm S).filter fun l ↦ j ∈ sdm l := by
    ext l
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_candidateRows_iff, Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty]
    constructor
    · rintro ⟨⟨x, hx⟩, hdisj⟩
      rw [Finset.mem_inter, Finset.mem_insert] at hx
      rcases hx.1 with rfl | hxS
      · exact ⟨hdisj, hx.2⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj hxS hx.2)
    · rintro ⟨hdisj, hj⟩
      exact ⟨⟨j, Finset.mem_inter.mpr ⟨Finset.mem_insert_self j S, hj⟩⟩, hdisj⟩
  rw [sdmCoverageCount_def, sdmCoverageCount_def, candidateRowDegree_def, ← hsdiff,
    Finset.card_sdiff_of_subset hBA]

/-- Exact identity `marginalReturn (sdmCoverageObj sdm) j S = n⁻¹ * candidateRowDegree sdm S j`. -/
theorem marginalReturn_sdmCoverageObj (sdm : Fin n → Finset V) (j : V) (S : Finset V) :
    marginalReturn (sdmCoverageObj sdm) j S =
      (n : ℝ)⁻¹ * (candidateRowDegree sdm S j : ℝ) := by
  have hle : sdmCoverageCount sdm S ≤ sdmCoverageCount sdm (insert j S) := by
    refine Finset.card_le_card fun l hl ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    obtain ⟨x, hx⟩ := hl
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).1,
      (Finset.mem_inter.mp hx).2⟩⟩
  rw [marginalReturn_def, sdmCoverageObj_eq_inv_mul_count, sdmCoverageObj_eq_inv_mul_count,
    ← mul_sub, ← sdmCoverageCount_insert_sub sdm j S, Nat.cast_sub hle]

/-- Maximizing `candidateRowDegree` is order-equivalent to maximizing `marginalReturn` when
`0 < n`. -/
theorem candidateRowDegree_le_iff_marginalReturn_le {sdm : Fin n → Finset V} (hn : 0 < n)
    {S : Finset V} {j₁ j₂ : V} :
    candidateRowDegree sdm S j₁ ≤ candidateRowDegree sdm S j₂ ↔
      marginalReturn (sdmCoverageObj sdm) j₁ S ≤ marginalReturn (sdmCoverageObj sdm) j₂ S := by
  rw [marginalReturn_sdmCoverageObj, marginalReturn_sdmCoverageObj]
  rw [mul_le_mul_iff_right₀ (inv_pos.mpr (Nat.cast_pos.mpr hn))]
  exact Nat.cast_le.symm

/-- Single step of the SDM candidate-row greedy heuristic under cardinality budget `k`. -/
def IsSDMGreedyStep [Fintype V] (sdm : Fin n → Finset V) (k : ℕ) (S S' : Finset V) : Prop :=
  (greedyCandidates Finset.univ {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k} S = ∅ ∧ S' = S) ∨
  ∃ m ∈ greedyCandidates Finset.univ {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k} S,
    S' = insert m S ∧
      ∀ y ∈ greedyCandidates Finset.univ {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k} S,
        candidateRowDegree sdm S y ≤ candidateRowDegree sdm S m

/-- Definitional formula for `IsSDMGreedyStep`. -/
theorem isSDMGreedyStep_def [Fintype V] (sdm : Fin n → Finset V) (k : ℕ) (S S' : Finset V) :
    IsSDMGreedyStep sdm k S S' =
      ((greedyCandidates Finset.univ {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k} S = ∅ ∧
        S' = S) ∨
      ∃ m ∈ greedyCandidates Finset.univ {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k} S,
        S' = insert m S ∧
          ∀ y ∈ greedyCandidates Finset.univ {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k} S,
            candidateRowDegree sdm S y ≤ candidateRowDegree sdm S m) := rfl

/-- Full trajectory predicate for the SDM candidate-row greedy heuristic under budget `k`. -/
def IsSDMGreedyRun [Fintype V] (sdm : Fin n → Finset V) (k : ℕ)
    (seq : ℕ → Finset V) (out : Finset V) : Prop :=
  seq 0 = ∅ ∧ (∀ i, IsSDMGreedyStep sdm k (seq i) (seq (i + 1))) ∧
    ∃ m, greedyCandidates Finset.univ {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k} (seq m) = ∅ ∧
      out = seq m

/-- Definitional formula for `IsSDMGreedyRun`. -/
theorem isSDMGreedyRun_def [Fintype V] (sdm : Fin n → Finset V) (k : ℕ)
    (seq : ℕ → Finset V) (out : Finset V) :
    IsSDMGreedyRun sdm k seq out =
      (seq 0 = ∅ ∧ (∀ i, IsSDMGreedyStep sdm k (seq i) (seq (i + 1))) ∧
        ∃ m, greedyCandidates Finset.univ {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k}
          (seq m) = ∅ ∧ out = seq m) := rfl

/-- For `0 < n`, `IsSDMGreedyStep` is equivalent to `IsGreedyFamilyStep (sdmCoverageObj sdm)`. -/
theorem isSDMGreedyStep_iff_isGreedyFamilyStep [Fintype V] {sdm : Fin n → Finset V} (hn : 0 < n)
    {k : ℕ} {S S' : Finset V} :
    IsSDMGreedyStep sdm k S S' ↔
      IsGreedyFamilyStep (sdmCoverageObj sdm) Finset.univ
        {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k} S S' := by
  simp only [IsSDMGreedyStep, isGreedyFamilyStep_iff,
    candidateRowDegree_le_iff_marginalReturn_le hn]

/-- For `0 < n`, `IsSDMGreedyRun` is equivalent to `IsGreedyFamilyRun (sdmCoverageObj sdm)`. -/
theorem isSDMGreedyRun_iff_isGreedyFamilyRun [Fintype V] {sdm : Fin n → Finset V} (hn : 0 < n)
    {k : ℕ} {seq : ℕ → Finset V} {out : Finset V} :
    IsSDMGreedyRun sdm k seq out ↔
      IsGreedyFamilyRun (sdmCoverageObj sdm) Finset.univ
        {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k} seq out := by
  simp only [IsSDMGreedyRun, isGreedyFamilyRun_iff,
    isSDMGreedyStep_iff_isGreedyFamilyStep hn]

/-- Any greedy trajectory on `sdmCoverageObj sdm` under budget `k` has output size
`min k (Fintype.card V)`. -/
theorem sdmGreedy_card_eq_min [Fintype V] {sdm : Fin n → Finset V} {k : ℕ}
    {seq : ℕ → Finset V} {out : Finset V}
    (hrun : IsGreedyFamilyRun (sdmCoverageObj sdm) Finset.univ
      {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k} seq out) :
    out.card = min k (Fintype.card V) := by
  simpa using hrun.card_eq_min

/-- Cardinality-constrained `(1 - (1 - 1 / k)^k)` and `(1 - exp(-1))` guarantees for
`IsGreedyFamilyRun (sdmCoverageObj sdm)`. -/
theorem sdmGreedy_approx [Fintype V] (sdm : Fin n → Finset V) {k : ℕ} (hk : 1 ≤ k)
    {seq : ℕ → Finset V} {out : Finset V}
    (hrun : IsGreedyFamilyRun (sdmCoverageObj sdm) Finset.univ
      {T : Finset V | T ⊆ Finset.univ ∧ T.card ≤ k} seq out)
    {T : Finset V} (hT : T.card ≤ k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) * sdmCoverageObj sdm T ≤ sdmCoverageObj sdm out ∧
      (1 - Real.exp (-1)) * sdmCoverageObj sdm T ≤ sdmCoverageObj sdm out :=
  hrun.approx_of_isSubmodularOver_of_nonneg hk (sdmCoverageObj_empty sdm).ge
    ((monotone_sdmCoverageObj sdm).isMonotoneOver _)
    ((isSubmodular_sdmCoverageObj sdm).isSubmodularOver _)
    ⟨Finset.subset_univ T, hT⟩

/-- Cardinality-constrained `(1 - (1 - 1 / k)^k)` and `(1 - exp(-1))` guarantees for
`IsSDMGreedyRun`. -/
theorem isSDMGreedyRun_approx [Fintype V] (sdm : Fin n → Finset V) {k : ℕ} (hk : 1 ≤ k)
    {seq : ℕ → Finset V} {out : Finset V} (hrun : IsSDMGreedyRun sdm k seq out)
    {T : Finset V} (hT : T.card ≤ k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) * sdmCoverageObj sdm T ≤ sdmCoverageObj sdm out ∧
      (1 - Real.exp (-1)) * sdmCoverageObj sdm T ≤ sdmCoverageObj sdm out := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sdmCoverageObj]
  · exact sdmGreedy_approx sdm hk ((isSDMGreedyRun_iff_isGreedyFamilyRun hn).mp hrun) hT

/-- Specialization of `sdmGreedy_approx` to `greedyFamilyOut`. -/
theorem greedyFamilyOut_sdm_approx [Fintype V] (sdm : Fin n → Finset V) {k : ℕ} (hk : 1 ≤ k)
    {T : Finset V} (hT : T.card ≤ k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) * sdmCoverageObj sdm T ≤
        sdmCoverageObj sdm (greedyFamilyOut (sdmCoverageObj sdm) Finset.univ
          {S : Finset V | S ⊆ Finset.univ ∧ S.card ≤ k}) ∧
      (1 - Real.exp (-1)) * sdmCoverageObj sdm T ≤
        sdmCoverageObj sdm (greedyFamilyOut (sdmCoverageObj sdm) Finset.univ
          {S : Finset V | S ⊆ Finset.univ ∧ S.card ≤ k}) :=
  sdmGreedy_approx sdm hk (greedyFamilyOut_isGreedyFamilyRun _ _ _) hT

/-- Concrete `Fin 5` SDM benchmark (`n = 6`, `k = 2`): greedy achieves `5 / 6` vs optimal `1` on
`{1, 2}`, strictly above `(1 - exp(-1))`. -/
theorem exists_sdm_fin_five_greedy_vs_opt :
    ∃ sdm : Fin 6 → Finset (Fin 5),
      let out := greedyFamilyOut (sdmCoverageObj sdm) Finset.univ
        {S : Finset (Fin 5) | S ⊆ Finset.univ ∧ S.card ≤ 2}
      out.card = 2 ∧
        sdmCoverageObj sdm out = 5 / 6 ∧
        sdmCoverageObj sdm ({1, 2} : Finset (Fin 5)) = 1 ∧
        sdmCoverageObj sdm out < sdmCoverageObj sdm ({1, 2} : Finset (Fin 5)) ∧
        (1 - Real.exp (-1)) * sdmCoverageObj sdm ({1, 2} : Finset (Fin 5)) ≤
          sdmCoverageObj sdm out := by
  let sdm : Fin 6 → Finset (Fin 5)
    | 0 => {0, 1} | 1 => {0, 1} | 2 => {0, 2} | 3 => {0, 2} | 4 => {1, 3} | 5 => {2, 4}
  let ℱ : Set (Finset (Fin 5)) := {S : Finset (Fin 5) | S ⊆ Finset.univ ∧ S.card ≤ 2}
  let f := sdmCoverageObj sdm
  have hrun := greedyFamilyOut_isGreedyFamilyRun f Finset.univ ℱ
  have hseq1 : greedyFamilySeq f Finset.univ ℱ 1 = ({0} : Finset (Fin 5)) := by
    rw [greedyFamilySeq_succ, greedyFamilySeq_zero]
    have h0c : (0 : Fin 5) ∈ greedyCandidates Finset.univ ℱ ∅ :=
      mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ 0, by simp, Finset.subset_univ _, by simp⟩
    obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyFamilyStep f Finset.univ ℱ ⟨0, h0c⟩
    have hm0 : m = 0 := by
      have hle := (candidateRowDegree_le_iff_marginalReturn_le (by decide)).mpr (hm_max 0 h0c)
      have h0 : candidateRowDegree sdm ∅ 0 = 4 := by decide
      have h1 : candidateRowDegree sdm ∅ 1 = 3 := by decide
      have h2 : candidateRowDegree sdm ∅ 2 = 3 := by decide
      have h3 : candidateRowDegree sdm ∅ 3 = 1 := by decide
      have h4 : candidateRowDegree sdm ∅ 4 = 1 := by decide
      fin_cases m <;> simp_all
    rw [hm_eq, hm0]; rfl
  have hcand1 : (greedyCandidates Finset.univ ℱ ({0} : Finset (Fin 5))).Nonempty :=
    ⟨1, mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ 1, by decide, Finset.subset_univ _,
      by decide⟩⟩
  obtain ⟨m, hm_cand, hm_eq, _⟩ := exists_mem_greedyFamilyStep f Finset.univ ℱ hcand1
  have hm_ne0 : m ≠ 0 := by
    rintro rfl
    exact (mem_greedyCandidates_iff.mp hm_cand).2.1 (Finset.mem_singleton_self 0)
  have hout_eq : greedyFamilyOut f Finset.univ ℱ = insert m ({0} : Finset (Fin 5)) := by
    have hc2 : (insert m ({0} : Finset (Fin 5))).card = 2 := by
      rw [Finset.card_insert_of_notMem (mem_greedyCandidates_iff.mp hm_cand).2.1]; simp
    have hemp : greedyCandidates Finset.univ ℱ (insert m ({0} : Finset (Fin 5))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      have hmem := mem_greedyCandidates_iff.mp hℓ
      have hc3 : (insert ℓ (insert m ({0} : Finset (Fin 5)))).card = 3 := by
        rw [Finset.card_insert_of_notMem hmem.2.1, hc2]
      have hle2 := hmem.2.2.2
      omega
    have hs := greedyFamilyStep_of_candidates_empty f Finset.univ ℱ hemp
    have hcardU : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
    rw [greedyFamilyOut_def, hcardU, greedyFamilySeq_succ, greedyFamilySeq_succ,
      greedyFamilySeq_succ, greedyFamilySeq_succ, hseq1, hm_eq, hs, hs, hs]
  have hcard_out : (greedyFamilyOut f Finset.univ ℱ).card = 2 := by
    simpa [ℱ] using sdmGreedy_card_eq_min hrun
  have hval_out : f (greedyFamilyOut f Finset.univ ℱ) = 5 / 6 := by
    rw [hout_eq]
    have hcount5 : sdmCoverageCount sdm (insert m ({0} : Finset (Fin 5))) = 5 := by
      fin_cases m
      · exact False.elim (hm_ne0 rfl)
      · decide
      · decide
      · decide
      · decide
    dsimp only [f]
    rw [sdmCoverageObj_eq_inv_mul_count, hcount5]
    norm_num
  have hval_opt : f ({1, 2} : Finset (Fin 5)) = 1 := by
    have hcount6 : sdmCoverageCount sdm ({1, 2} : Finset (Fin 5)) = 6 := by decide
    dsimp only [f]
    rw [sdmCoverageObj_eq_inv_mul_count, hcount6]
    norm_num
  have hbound := (sdmGreedy_approx sdm (k := 2) (by decide) hrun (T := {1, 2}) (by decide)).2
  exact ⟨sdm, hcard_out, hval_out, hval_opt, by linarith, hbound⟩

end SDMGreedy

/-! ### 3. `$c$-Core` Decomposition and Iterative Peeling -/

section CCore

variable {V : Type*}

/-- `S : Finset V` is a `$c$-core` subset of `G` if every vertex `v ∈ S` has at least `c`
`G`-neighbors inside `S`. -/
def IsCoreSubset (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (S : Finset V) : Prop :=
  ∀ v ∈ S, c ≤ #{w ∈ S | G.Adj v w}

/-- Definitional formula for `IsCoreSubset`. -/
theorem isCoreSubset_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (S : Finset V) :
    IsCoreSubset G c S = (∀ v ∈ S, c ≤ #{w ∈ S | G.Adj v w}) := rfl

/-- Characterization of `IsCoreSubset`. -/
@[simp, grind =]
theorem isCoreSubset_iff {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {S : Finset V} :
    IsCoreSubset G c S ↔ ∀ v ∈ S, c ≤ #{w ∈ S | G.Adj v w} := Iff.rfl

/-- Decidability of `IsCoreSubset G c` on finite subsets. -/
instance instDecidablePredIsCoreSubset (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    DecidablePred (IsCoreSubset G c) :=
  fun S ↦ inferInstanceAs (Decidable (∀ v ∈ S, c ≤ #{w ∈ S | G.Adj v w}))

/-- `IsCoreSubset G c S` holds iff every vertex in `G.induce (S : Set V)` has degree `≥ c`. -/
theorem isCoreSubset_iff_degree_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℕ} {S : Finset V} :
    IsCoreSubset G c S ↔ ∀ v : S, c ≤ (G.induce (S : Set V)).degree v := by
  have hdeg : ∀ v : S, (G.induce (S : Set V)).degree v = #{w ∈ S | G.Adj v.1 w} := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ Finset.mem_filter.mpr
        ⟨w.2, (SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) v w).mp hw⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ let h := Finset.mem_filter.mp hw
        ⟨⟨w, h.1⟩, (SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) v ⟨w, h.1⟩).mpr h.2, rfl⟩)
  simp only [isCoreSubset_iff, Subtype.forall]
  refine forall₂_congr fun v hv ↦ ?_
  rw [hdeg ⟨v, hv⟩]

/-- The empty set is a `$c$-core` subset for every `c`. -/
theorem isCoreSubset_empty (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    IsCoreSubset G c ∅ := fun _ hv ↦ by simp at hv

/-- `$c$-core` subsets are closed under binary unions. -/
theorem isCoreSubset_union [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ}
    {S₁ S₂ : Finset V} (h₁ : IsCoreSubset G c S₁) (h₂ : IsCoreSubset G c S₂) :
    IsCoreSubset G c (S₁ ∪ S₂) := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv₁ | hv₂
  · exact (h₁ v hv₁).trans (Finset.card_le_card
      (Finset.monotone_filter_left _ Finset.subset_union_left))
  · exact (h₂ v hv₂).trans (Finset.card_le_card
      (Finset.monotone_filter_left _ Finset.subset_union_right))

/-- `$c$-core` subsets are closed under indexed finite unions. -/
theorem isCoreSubset_sup {ι : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℕ} {s : Finset ι} {f : ι → Finset V} (hf : ∀ i ∈ s, IsCoreSubset G c (f i)) :
    IsCoreSubset G c (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' _ ih =>
    rw [Finset.sup_insert]
    exact isCoreSubset_union (hf a (Finset.mem_insert_self a s'))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Single peeling step removing vertices of `S` with induced degree `< c`. -/
def peelStep (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (S : Finset V) : Finset V :=
  S.filter fun v ↦ c ≤ #{w ∈ S | G.Adj v w}

/-- Definitional formula for `peelStep`. -/
theorem peelStep_def (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (S : Finset V) :
    peelStep G c S = S.filter fun v ↦ c ≤ #{w ∈ S | G.Adj v w} := rfl

/-- `peelStep G c S` is a subset of `S`. -/
theorem peelStep_subset (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (S : Finset V) :
    peelStep G c S ⊆ S :=
  Finset.filter_subset _ S

/-- `S` is fixed by `peelStep G c` iff `S` is a `$c$-core` subset. -/
theorem peelStep_eq_self_iff {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {S : Finset V} :
    peelStep G c S = S ↔ IsCoreSubset G c S := by
  rw [peelStep_def, Finset.filter_eq_self, isCoreSubset_iff]

/-- Any `$c$-core` subset inside `S` survives `peelStep G c S`. -/
theorem subset_peelStep_of_isCoreSubset {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ}
    {C S : Finset V} (hC : IsCoreSubset G c C) (hCS : C ⊆ S) : C ⊆ peelStep G c S :=
  fun v hv ↦ Finset.mem_filter.mpr
    ⟨hCS hv, (hC v hv).trans (Finset.card_le_card (Finset.monotone_filter_left _ hCS))⟩

/-- Iterated vertex peeling starting from `Finset.univ`. -/
def peelSeq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) : ℕ → Finset V
  | 0 => Finset.univ
  | k + 1 => peelStep G c (peelSeq G c k)

/-- At step `0`, `peelSeq` starts at `Finset.univ`. -/
@[simp, grind =]
theorem peelSeq_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    peelSeq G c 0 = Finset.univ := rfl

/-- Step recurrence unfolding `peelSeq G c (k + 1)`. -/
@[simp, grind =]
theorem peelSeq_succ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) (k : ℕ) :
    peelSeq G c (k + 1) = peelStep G c (peelSeq G c k) := rfl

/-- `peelSeq` is antitone in the step index. -/
theorem peelSeq_antitone [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    Antitone (peelSeq G c) :=
  antitone_nat_of_succ_le fun k ↦ peelStep_subset G c (peelSeq G c k)

/-- Every `$c$-core` subset `S` is contained in every peeling iterate `peelSeq G c k`. -/
theorem subset_peelSeq_of_isCoreSubset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℕ} {S : Finset V} (hS : IsCoreSubset G c S) (k : ℕ) : S ⊆ peelSeq G c k := by
  induction k with
  | zero => exact Finset.subset_univ _
  | succ _ ih => exact subset_peelStep_of_isCoreSubset hS ih

private lemma peelSeq_eq_of_eq_succ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    {i : ℕ} (h : peelSeq G c (i + 1) = peelSeq G c i) :
    ∀ d, peelSeq G c (i + d) = peelSeq G c i := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih => rw [← add_assoc, peelSeq_succ, ih, ← peelSeq_succ, h]

private lemma exists_peelSeq_fixed_point [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℕ) : ∃ i ≤ Fintype.card V, peelSeq G c (i + 1) = peelSeq G c i := by
  by_contra hno
  push Not at hno
  have hlt : ∀ i ≤ Fintype.card V, (peelSeq G c (i + 1)).card < (peelSeq G c i).card :=
    fun i hi ↦ Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨peelStep_subset G c _, hno i hi⟩)
  have hcard : ∀ i ≤ Fintype.card V + 1, (peelSeq G c i).card + i ≤ Fintype.card V := by
    intro i hi
    induction i with
    | zero => simp
    | succ j ih =>
      have hj : j ≤ Fintype.card V := Nat.lt_succ_iff.mp hi
      have hstep := hlt j hj
      have hih := ih (hj.trans (Nat.le_succ _))
      omega
  have hbot := hcard (Fintype.card V + 1) le_rfl
  omega

/-- The `$c$-core` of `G`, computed by iterating vertex peeling for `Fintype.card V` steps. -/
def cCore [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) : Finset V :=
  peelSeq G c (Fintype.card V)

/-- Definitional formula for `cCore`. -/
theorem cCore_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    cCore G c = peelSeq G c (Fintype.card V) := rfl

/-- Peeling stabilizes at `cCore G c` for all `k ≥ Fintype.card V`. -/
theorem peelSeq_eq_cCore_of_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    {k : ℕ} (hk : Fintype.card V ≤ k) : peelSeq G c k = cCore G c := by
  obtain ⟨i, hi, heq⟩ := exists_peelSeq_fixed_point G c
  have h1 : peelSeq G c k = peelSeq G c i := by
    rw [← Nat.add_sub_of_le (hi.trans hk), peelSeq_eq_of_eq_succ G c heq]
  have h2 : peelSeq G c (Fintype.card V) = peelSeq G c i := by
    rw [← Nat.add_sub_of_le hi, peelSeq_eq_of_eq_succ G c heq]
  exact h1.trans h2.symm

/-- `peelSeq G c (Fintype.card V) = cCore G c`. -/
theorem peelSeq_card_univ_eq_cCore [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    peelSeq G c (Fintype.card V) = cCore G c := rfl

/-- `cCore G c` is itself a `$c$-core` subset. -/
theorem isCoreSubset_cCore [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    IsCoreSubset G c (cCore G c) := by
  obtain ⟨i, hi, heq⟩ := exists_peelSeq_fixed_point G c
  have hcore : IsCoreSubset G c (peelSeq G c i) :=
    peelStep_eq_self_iff.mp (by simpa [peelSeq_succ] using heq)
  have heq_core : cCore G c = peelSeq G c i := by
    rw [cCore_def, ← Nat.add_sub_of_le hi, peelSeq_eq_of_eq_succ G c heq]
  rwa [heq_core]

/-- Every `$c$-core` subset `S` is contained in `cCore G c`. -/
theorem subset_cCore_of_isCoreSubset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℕ} {S : Finset V} (hS : IsCoreSubset G c S) : S ⊆ cCore G c :=
  subset_peelSeq_of_isCoreSubset hS (Fintype.card V)

/-- `cCore G c` equals the union of all `$c$-core` subsets of `G`. -/
theorem cCore_eq_sup_filter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℕ) :
    cCore G c = (Finset.univ.filter (IsCoreSubset G c)).sup id :=
  Finset.Subset.antisymm
    (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCoreSubset_cCore G c⟩))
    (Finset.sup_le fun _ hS ↦ subset_cCore_of_isCoreSubset (Finset.mem_filter.mp hS).2)

/-- Membership characterization for `cCore G c`. -/
theorem mem_cCore_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ} {v : V} :
    v ∈ cCore G c ↔ ∃ S : Finset V, IsCoreSubset G c S ∧ v ∈ S :=
  ⟨fun hv ↦ ⟨cCore G c, isCoreSubset_cCore G c, hv⟩,
    fun ⟨_, hS, hv⟩ ↦ subset_cCore_of_isCoreSubset hS hv⟩

/-- For `c = 0`, `cCore G 0 = Finset.univ`. -/
@[simp]
theorem cCore_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cCore G 0 = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun v ↦ subset_cCore_of_isCoreSubset
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

/-- Every `$c$-core` subset has cardinality at most `(cCore G c).card`. -/
theorem card_le_card_cCore [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ}
    {S : Finset V} (hS : IsCoreSubset G c S) : S.card ≤ (cCore G c).card :=
  Finset.card_le_card (subset_cCore_of_isCoreSubset hS)

/-- Unique maximum-cardinality characterization of `cCore G c`. -/
theorem eq_cCore_iff_isMaximumCore [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℕ} {S : Finset V} :
    S = cCore G c ↔
      IsCoreSubset G c S ∧ ∀ T : Finset V, IsCoreSubset G c T → T.card ≤ S.card :=
  ⟨fun h ↦ h ▸ ⟨isCoreSubset_cCore G c, fun _ hT ↦ card_le_card_cCore hT⟩,
    fun ⟨hS, hmax⟩ ↦ Finset.eq_of_subset_of_card_le (subset_cCore_of_isCoreSubset hS)
      (hmax (cCore G c) (isCoreSubset_cCore G c))⟩

/-- `cCore G c` is contained in every iterate `peelSeq G c k`. -/
theorem cCore_subset_peelSeq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c k : ℕ) : cCore G c ⊆ peelSeq G c k :=
  subset_peelSeq_of_isCoreSubset (isCoreSubset_cCore G c) k

/-- Bridge to `SimpleGraph.HasNonemptyCore`: `(cCore G c).Nonempty ↔ G.HasNonemptyCore c`. -/
theorem cCore_nonempty_iff_hasNonemptyCore [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℕ) : (cCore G c).Nonempty ↔ G.HasNonemptyCore c := by
  rw [SimpleGraph.hasNonemptyCore_iff_exists_set_ncard]
  constructor
  · intro hne
    refine ⟨(cCore G c : Set V), hne, fun v hv ↦ ?_⟩
    have hset : ({w : V | w ∈ (cCore G c : Set V) ∧ G.Adj v w} : Set V) =
        ((cCore G c).filter (fun w ↦ G.Adj v w) : Finset V) := by ext w; simp
    have hdeg := isCoreSubset_cCore G c v (Finset.mem_coe.mp hv)
    rwa [hset, Set.ncard_coe_finset]
  · rintro ⟨S, hne, hdeg⟩
    classical
    let S' : Finset V := Finset.univ.filter (· ∈ S)
    have hS'_ne : S'.Nonempty := by
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    have hcore : IsCoreSubset G c S' := by
      intro v hv
      have hvS : v ∈ S := (Finset.mem_filter.mp hv).2
      have hset : ({w : V | w ∈ S ∧ G.Adj v w} : Set V) =
          (S'.filter (fun w ↦ G.Adj v w) : Finset V) := by ext w; simp [S']
      have h := hdeg v hvS
      rwa [hset, Set.ncard_coe_finset] at h
    exact hS'_ne.mono (subset_cCore_of_isCoreSubset hcore)

/-- On `SimpleGraph.wheelGraph 4`, the `3`-core is `Finset.univ`. -/
theorem cCore_wheelGraph_four_three :
    cCore (SimpleGraph.wheelGraph 4) 3 = Finset.univ := by
  rw [cCore_def]
  decide

/-- On `SimpleGraph.wheelGraph 4`, the `4`-core is `∅`. -/
theorem cCore_wheelGraph_four_four :
    cCore (SimpleGraph.wheelGraph 4) 4 = ∅ := by
  rw [cCore_def]
  decide

private def bridgedTwoK4 : SimpleGraph (Option (Fin 4 ⊕ Fin 4)) where
  Adj
    | none, some (Sum.inl i) => i = 0
    | none, some (Sum.inr i) => i = 0
    | some (Sum.inl i), none => i = 0
    | some (Sum.inr i), none => i = 0
    | some (Sum.inl i), some (Sum.inl j) => i ≠ j
    | some (Sum.inr i), some (Sum.inr j) => i ≠ j
    | _, _ => False
  symm.symm
    | none, none => id
    | none, some (Sum.inl _) => id
    | none, some (Sum.inr _) => id
    | some (Sum.inl _), none => id
    | some (Sum.inr _), none => id
    | some (Sum.inl _), some (Sum.inl _) => Ne.symm
    | some (Sum.inr _), some (Sum.inr _) => Ne.symm
    | some (Sum.inl _), some (Sum.inr _) => id
    | some (Sum.inr _), some (Sum.inl _) => id
  loopless.irrefl
    | none => id
    | some (Sum.inl _) => fun h ↦ h rfl
    | some (Sum.inr _) => fun h ↦ h rfl

private instance : DecidableRel bridgedTwoK4.Adj
  | none, some (Sum.inl i) => inferInstanceAs (Decidable (i = 0))
  | none, some (Sum.inr i) => inferInstanceAs (Decidable (i = 0))
  | some (Sum.inl i), none => inferInstanceAs (Decidable (i = 0))
  | some (Sum.inr i), none => inferInstanceAs (Decidable (i = 0))
  | some (Sum.inl i), some (Sum.inl j) => inferInstanceAs (Decidable (i ≠ j))
  | some (Sum.inr i), some (Sum.inr j) => inferInstanceAs (Decidable (i ≠ j))
  | none, none => isFalse id
  | some (Sum.inl _), some (Sum.inr _) => isFalse id
  | some (Sum.inr _), some (Sum.inl _) => isFalse id

private lemma bridgedTwoK4_cCore_three :
    cCore bridgedTwoK4 3 = Finset.univ.erase none := by
  have hiscore : IsCoreSubset bridgedTwoK4 3 (Finset.univ.erase none) := by
    rintro (_ | (i | i)) hv
    · simp at hv
    · have hsub : ((Finset.univ : Finset (Fin 4)).erase i).image
          (fun j ↦ (some (Sum.inl j) : Option (Fin 4 ⊕ Fin 4))) ⊆
          (Finset.univ.erase none).filter (bridgedTwoK4.Adj (some (Sum.inl i))) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, ?_⟩
        exact Ne.symm (Finset.mem_erase.mp hj).1
      have hcard : (((Finset.univ : Finset (Fin 4)).erase i).image
          (fun j ↦ (some (Sum.inl j) : Option (Fin 4 ⊕ Fin 4)))).card = 3 := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ Sum.inl.inj (Option.some.inj h)),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      exact hcard ▸ Finset.card_le_card hsub
    · have hsub : ((Finset.univ : Finset (Fin 4)).erase i).image
          (fun j ↦ (some (Sum.inr j) : Option (Fin 4 ⊕ Fin 4))) ⊆
          (Finset.univ.erase none).filter (bridgedTwoK4.Adj (some (Sum.inr i))) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, ?_⟩
        exact Ne.symm (Finset.mem_erase.mp hj).1
      have hcard : (((Finset.univ : Finset (Fin 4)).erase i).image
          (fun j ↦ (some (Sum.inr j) : Option (Fin 4 ⊕ Fin 4)))).card = 3 := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ Sum.inr.inj (Option.some.inj h)),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      exact hcard ▸ Finset.card_le_card hsub
  have hnone_notMem : none ∉ cCore bridgedTwoK4 3 := by
    intro hmem
    have h3 := isCoreSubset_cCore bridgedTwoK4 3 none hmem
    have hsub : (cCore bridgedTwoK4 3).filter (fun w ↦ bridgedTwoK4.Adj none w) ⊆
        ({some (Sum.inl 0), some (Sum.inr 0)} : Finset (Option (Fin 4 ⊕ Fin 4))) := by
      intro w hw
      have hadj := (Finset.mem_filter.mp hw).2
      rcases w with _ | (i | i)
      · exact False.elim hadj
      · have hi : i = 0 := hadj; simp [hi]
      · have hi : i = 0 := hadj; simp [hi]
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  exact Finset.Subset.antisymm
    (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnone_notMem⟩)
    (subset_cCore_of_isCoreSubset hiscore)

/-- A `$c$-core` of a connected graph need not be connected (`bridgedTwoK4` at `c = 3`). -/
theorem exists_connected_not_connected_induce_cCore :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (c : ℕ), G.Connected ∧ ¬ (G.induce (cCore G c : Set V)).Connected := by
  refine ⟨Option (Fin 4 ⊕ Fin 4), inferInstance, inferInstance, bridgedTwoK4, inferInstance, 3,
    ?_, ?_⟩
  · have hnone : ∀ x : Option (Fin 4 ⊕ Fin 4), bridgedTwoK4.Reachable x none := by
      rintro (_ | (i | i))
      · exact SimpleGraph.Reachable.refl none
      · by_cases hi : i = 0
        · subst hi; exact SimpleGraph.Adj.reachable rfl
        · exact (SimpleGraph.Adj.reachable (show bridgedTwoK4.Adj (some (Sum.inl i))
            (some (Sum.inl 0)) from hi)).trans (SimpleGraph.Adj.reachable rfl)
      · by_cases hi : i = 0
        · subst hi; exact SimpleGraph.Adj.reachable rfl
        · exact (SimpleGraph.Adj.reachable (show bridgedTwoK4.Adj (some (Sum.inr i))
            (some (Sum.inr 0)) from hi)).trans (SimpleGraph.Adj.reachable rfl)
    exact ⟨fun x y ↦ (hnone x).trans (hnone y).symm⟩
  · intro hconn
    have hL : some (Sum.inl 0) ∈ (cCore bridgedTwoK4 3 : Set (Option (Fin 4 ⊕ Fin 4))) := by
      rw [bridgedTwoK4_cCore_three]; simp
    have hR : some (Sum.inr 0) ∈ (cCore bridgedTwoK4 3 : Set (Option (Fin 4 ⊕ Fin 4))) := by
      rw [bridgedTwoK4_cCore_three]; simp
    obtain ⟨w⟩ := hconn.preconnected ⟨some (Sum.inl 0), hL⟩ ⟨some (Sum.inr 0), hR⟩
    have hstay : ∀ {u v : (cCore bridgedTwoK4 3 : Set (Option (Fin 4 ⊕ Fin 4)))}
        (_ : (bridgedTwoK4.induce (cCore bridgedTwoK4 3 : Set _)).Walk u v),
        (∃ i : Fin 4, u.1 = some (Sum.inl i)) → ∃ j : Fin 4, v.1 = some (Sum.inl j) := by
      intro u v p hu
      induction p with
      | nil => exact hu
      | @cons a b _ hab _ ih =>
        obtain ⟨i, ha⟩ := hu
        apply ih
        rcases b with ⟨_ | (j | j), hb⟩
        · rw [bridgedTwoK4_cCore_three] at hb; simp at hb
        · exact ⟨j, rfl⟩
        · exfalso; change bridgedTwoK4.Adj a.1 (some (Sum.inr j)) at hab; rw [ha] at hab; exact hab
    obtain ⟨_, hj⟩ := hstay w ⟨0, rfl⟩
    simp at hj

end CCore

/-! ### 4. McNemar Marginal Proportion Difference, Variance, and Confidence Intervals -/

section McNemar

/-- McNemar estimator `d̂ = (n₁₂ - n₂₁) / n` (guarded to `0` at `n = 0`). -/
noncomputable def mcNemarDiff (n₁₂ n₂₁ n : ℕ) : ℝ :=
  if n = 0 then 0 else ((n₁₂ : ℝ) - (n₂₁ : ℝ)) / (n : ℝ)

/-- Definitional formula for `mcNemarDiff`. -/
theorem mcNemarDiff_def (n₁₂ n₂₁ n : ℕ) :
    mcNemarDiff n₁₂ n₂₁ n = if n = 0 then 0 else ((n₁₂ : ℝ) - (n₂₁ : ℝ)) / (n : ℝ) := rfl

/-- At `n = 0`, `mcNemarDiff` evaluates to `0`. -/
@[simp, grind =]
theorem mcNemarDiff_zero (n₁₂ n₂₁ : ℕ) : mcNemarDiff n₁₂ n₂₁ 0 = 0 := rfl

/-- For `0 < n`, `mcNemarDiff` equals `((n₁₂ : ℝ) - (n₂₁ : ℝ)) / n`. -/
theorem mcNemarDiff_of_pos {n₁₂ n₂₁ n : ℕ} (hn : 0 < n) :
    mcNemarDiff n₁₂ n₂₁ n = ((n₁₂ : ℝ) - (n₂₁ : ℝ)) / (n : ℝ) := by
  simp [mcNemarDiff, hn.ne']

/-- Swapping discordant counts negates `mcNemarDiff`. -/
theorem mcNemarDiff_swap (n₁₂ n₂₁ n : ℕ) :
    mcNemarDiff n₂₁ n₁₂ n = -mcNemarDiff n₁₂ n₂₁ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [mcNemarDiff, hn, ↓reduceIte]; ring

/-- McNemar sample variance `s²(d̂)` (guarded to `0` at `n = 0`). -/
noncomputable def mcNemarVar (n₁₂ n₂₁ n : ℕ) : ℝ :=
  if n = 0 then 0 else
    (1 / (n : ℝ)) *
      (((n₁₂ : ℝ) / n) * (1 - (n₁₂ : ℝ) / n) +
        ((n₂₁ : ℝ) / n) * (1 - (n₂₁ : ℝ) / n) +
        2 * (((n₁₂ : ℝ) * n₂₁) / (n : ℝ) ^ 2))

/-- Definitional formula for `mcNemarVar`. -/
theorem mcNemarVar_def (n₁₂ n₂₁ n : ℕ) :
    mcNemarVar n₁₂ n₂₁ n =
      if n = 0 then 0 else
        (1 / (n : ℝ)) *
          (((n₁₂ : ℝ) / n) * (1 - (n₁₂ : ℝ) / n) +
            ((n₂₁ : ℝ) / n) * (1 - (n₂₁ : ℝ) / n) +
            2 * (((n₁₂ : ℝ) * n₂₁) / (n : ℝ) ^ 2)) := rfl

/-- At `n = 0`, `mcNemarVar` evaluates to `0`. -/
@[simp, grind =]
theorem mcNemarVar_zero (n₁₂ n₂₁ : ℕ) : mcNemarVar n₁₂ n₂₁ 0 = 0 := rfl

/-- Symmetry of `mcNemarVar` in `n₁₂` and `n₂₁`. -/
theorem mcNemarVar_comm (n₁₂ n₂₁ n : ℕ) : mcNemarVar n₁₂ n₂₁ n = mcNemarVar n₂₁ n₁₂ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [mcNemarVar, hn, ↓reduceIte]; ring

/-- Exact identity `n ^ 3 * mcNemarVar n₁₂ n₂₁ n = n * (n₁₂ + n₂₁) - (n₁₂ - n₂₁) ^ 2`. -/
theorem mcNemarVar_mul_cube {n₁₂ n₂₁ n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ 3 * mcNemarVar n₁₂ n₂₁ n =
      (n : ℝ) * ((n₁₂ : ℝ) + (n₂₁ : ℝ)) - ((n₁₂ : ℝ) - (n₂₁ : ℝ)) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [mcNemarVar, hn.ne', ↓reduceIte]
  field_simp [hn_ne]
  ring

/-- Closed-form ratio `mcNemarVar = (n * (n₁₂ + n₂₁) - (n₁₂ - n₂₁) ^ 2) / n ^ 3` for `0 < n`. -/
theorem mcNemarVar_eq_div {n₁₂ n₂₁ n : ℕ} (hn : 0 < n) :
    mcNemarVar n₁₂ n₂₁ n =
      ((n : ℝ) * ((n₁₂ : ℝ) + (n₂₁ : ℝ)) - ((n₁₂ : ℝ) - (n₂₁ : ℝ)) ^ 2) / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) 3
  rw [eq_div_iff hn_pos.ne', mul_comm, mcNemarVar_mul_cube hn]

/-- Nonnegativity of `mcNemarVar` whenever `n₁₂ + n₂₁ ≤ n`. -/
theorem mcNemarVar_nonneg {n₁₂ n₂₁ n : ℕ} (hle : n₁₂ + n₂₁ ≤ n) :
    0 ≤ mcNemarVar n₁₂ n₂₁ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [mcNemarVar_eq_div hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnum : 0 ≤ (n : ℝ) * ((n₁₂ : ℝ) + n₂₁) - ((n₁₂ : ℝ) - n₂₁) ^ 2 := by
      have ha : (0 : ℝ) ≤ n₁₂ := Nat.cast_nonneg n₁₂
      have hb : (0 : ℝ) ≤ n₂₁ := Nat.cast_nonneg n₂₁
      have hle_R : (n₁₂ : ℝ) + n₂₁ ≤ n := by exact_mod_cast hle
      have hsq : ((n₁₂ : ℝ) - n₂₁) ^ 2 ≤ ((n₁₂ : ℝ) + n₂₁) ^ 2 := by nlinarith
      have hmul : ((n₁₂ : ℝ) + n₂₁) ^ 2 ≤ (n : ℝ) * ((n₁₂ : ℝ) + n₂₁) := by nlinarith
      linarith
    exact div_nonneg hnum (pow_nonneg hn_pos.le 3)

/-- Nonnegativity of `mcNemarVar` from full `2 × 2` table total `n₁₁ + n₁₂ + n₂₁ + n₂₂ = n`. -/
theorem mcNemarVar_nonneg_of_table {n₁₁ n₁₂ n₂₁ n₂₂ n : ℕ}
    (htot : n₁₁ + n₁₂ + n₂₁ + n₂₂ = n) : 0 ≤ mcNemarVar n₁₂ n₂₁ n :=
  mcNemarVar_nonneg (by omega)

/-- Approximate McNemar confidence interval `[d̂ - z * s(d̂), d̂ + z * s(d̂)]`. -/
noncomputable def mcNemarCI (n₁₂ n₂₁ n : ℕ) (z : ℝ) : Set ℝ :=
  Set.Icc (mcNemarDiff n₁₂ n₂₁ n - z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n))
    (mcNemarDiff n₁₂ n₂₁ n + z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n))

/-- Definitional formula for `mcNemarCI`. -/
theorem mcNemarCI_def (n₁₂ n₂₁ n : ℕ) (z : ℝ) :
    mcNemarCI n₁₂ n₂₁ n z =
      Set.Icc (mcNemarDiff n₁₂ n₂₁ n - z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n))
        (mcNemarDiff n₁₂ n₂₁ n + z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n)) := rfl

/-- Membership characterization for `mcNemarCI`. -/
@[simp, grind =]
theorem mem_mcNemarCI_iff {n₁₂ n₂₁ n : ℕ} {z x : ℝ} :
    x ∈ mcNemarCI n₁₂ n₂₁ n z ↔
      mcNemarDiff n₁₂ n₂₁ n - z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n) ≤ x ∧
        x ≤ mcNemarDiff n₁₂ n₂₁ n + z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n) := Iff.rfl

/-- `mcNemarDiff` is the exact midpoint of `mcNemarCI`. -/
theorem mcNemarCI_midpoint (n₁₂ n₂₁ n : ℕ) (z : ℝ) :
    ((mcNemarDiff n₁₂ n₂₁ n - z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n)) +
      (mcNemarDiff n₁₂ n₂₁ n + z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n))) / 2 =
      mcNemarDiff n₁₂ n₂₁ n := by ring

/-- For `z ≥ 0`, `mcNemarDiff` belongs to `mcNemarCI`. -/
theorem mcNemarDiff_mem_mcNemarCI {n₁₂ n₂₁ n : ℕ} {z : ℝ} (hz : 0 ≤ z) :
    mcNemarDiff n₁₂ n₂₁ n ∈ mcNemarCI n₁₂ n₂₁ n z := by
  have hrad : 0 ≤ z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n) := mul_nonneg hz (Real.sqrt_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Symmetry of `mcNemarCI` about `mcNemarDiff`. -/
theorem mcNemarCI_symm_mem (n₁₂ n₂₁ n : ℕ) (z δ : ℝ) :
    mcNemarDiff n₁₂ n₂₁ n + δ ∈ mcNemarCI n₁₂ n₂₁ n z ↔
      mcNemarDiff n₁₂ n₂₁ n - δ ∈ mcNemarCI n₁₂ n₂₁ n z := by
  simp only [mem_mcNemarCI_iff]
  constructor <;> intro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Positive lower confidence endpoint implies all CI points are positive (`n₂₁ < n₁₂`). -/
theorem mcNemarCI_pos_of_lt {n₁₂ n₂₁ n : ℕ} {z : ℝ}
    (hlo : 0 < mcNemarDiff n₁₂ n₂₁ n - z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n)) :
    (∀ x ∈ mcNemarCI n₁₂ n₂₁ n z, 0 < x) ∧ (0 ≤ z → 0 < n → n₂₁ < n₁₂) := by
  refine ⟨fun _ hx ↦ lt_of_lt_of_le hlo hx.1, fun hz hn ↦ ?_⟩
  have hrad : 0 ≤ z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n) := mul_nonneg hz (Real.sqrt_nonneg _)
  have hdiff : 0 < mcNemarDiff n₁₂ n₂₁ n := by linarith
  rw [mcNemarDiff_of_pos hn, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)] at hdiff
  exact_mod_cast (show (n₂₁ : ℝ) < n₁₂ by linarith)

/-- Negative upper confidence endpoint implies all CI points are negative (`n₁₂ < n₂₁`). -/
theorem mcNemarCI_neg_of_lt {n₁₂ n₂₁ n : ℕ} {z : ℝ}
    (hhi : mcNemarDiff n₁₂ n₂₁ n + z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n) < 0) :
    (∀ x ∈ mcNemarCI n₁₂ n₂₁ n z, x < 0) ∧ (0 ≤ z → 0 < n → n₁₂ < n₂₁) := by
  refine ⟨fun _ hx ↦ lt_of_le_of_lt hx.2 hhi, fun hz hn ↦ ?_⟩
  have hrad : 0 ≤ z * Real.sqrt (mcNemarVar n₁₂ n₂₁ n) := mul_nonneg hz (Real.sqrt_nonneg _)
  have hdiff : mcNemarDiff n₁₂ n₂₁ n < 0 := by linarith
  rw [mcNemarDiff_of_pos hn, div_neg_iff] at hdiff
  rcases hdiff with ⟨hn_pos, _⟩ | ⟨hneg, _⟩
  · exfalso; have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith
  · exact_mod_cast (show (n₁₂ : ℝ) < n₂₁ by linarith)

end McNemar

/-! ### 5. Semi-Hamming Distance and Minimum-Swap Characterization -/

section SemiHamming

open scoped symmDiff

variable {V : Type*} [DecidableEq V]

/-- Semi-Hamming distance `(symmDiff S₁ S₂).card / 2` between finite sets `S₁` and `S₂`. -/
def semiHamming (S₁ S₂ : Finset V) : ℕ :=
  (symmDiff S₁ S₂).card / 2

/-- Definitional formula for `semiHamming`. -/
theorem semiHamming_def (S₁ S₂ : Finset V) :
    semiHamming S₁ S₂ = (symmDiff S₁ S₂).card / 2 := rfl

/-- Real-valued semi-Hamming distance `((symmDiff S₁ S₂).card : ℝ) / 2`. -/
noncomputable def semiHammingReal (S₁ S₂ : Finset V) : ℝ :=
  ((symmDiff S₁ S₂).card : ℝ) / 2

/-- Definitional formula for `semiHammingReal`. -/
theorem semiHammingReal_def (S₁ S₂ : Finset V) :
    semiHammingReal S₁ S₂ = ((symmDiff S₁ S₂).card : ℝ) / 2 := rfl

/-- `semiHamming` vanishes on equal sets. -/
@[simp, grind =]
theorem semiHamming_self (S : Finset V) : semiHamming S S = 0 := by simp [semiHamming]

/-- `semiHammingReal` vanishes on equal sets. -/
@[simp, grind =]
theorem semiHammingReal_self (S : Finset V) : semiHammingReal S S = 0 := by simp [semiHammingReal]

/-- Symmetry of `semiHamming`. -/
theorem semiHamming_comm (S₁ S₂ : Finset V) : semiHamming S₁ S₂ = semiHamming S₂ S₁ := by
  simp [semiHamming, symmDiff_comm]

/-- Symmetry of `semiHammingReal`. -/
theorem semiHammingReal_comm (S₁ S₂ : Finset V) :
    semiHammingReal S₁ S₂ = semiHammingReal S₂ S₁ := by
  simp [semiHammingReal, symmDiff_comm]

private lemma card_symmDiff_eq_add (S₁ S₂ : Finset V) :
    (symmDiff S₁ S₂).card = (S₁ \ S₂).card + (S₂ \ S₁).card := by
  rw [Finset.symmDiff_def]
  exact Finset.card_union_of_disjoint <| Finset.disjoint_left.mpr fun _ hx hy ↦
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1

private lemma card_sdiff_eq_card_sdiff {S₁ S₂ : Finset V} (hcard : S₁.card = S₂.card) :
    (S₁ \ S₂).card = (S₂ \ S₁).card := by
  have h₁ := Finset.card_sdiff_add_card_inter S₁ S₂
  have h₂ := Finset.card_sdiff_add_card_inter S₂ S₁
  rw [Finset.inter_comm] at h₂
  omega

private lemma card_symmDiff_eq_two_mul_sdiff {S₁ S₂ : Finset V} (hcard : S₁.card = S₂.card) :
    (symmDiff S₁ S₂).card = 2 * (S₁ \ S₂).card := by
  rw [card_symmDiff_eq_add, card_sdiff_eq_card_sdiff hcard, two_mul]

/-- For equal-cardinality sets, `semiHamming S₁ S₂ = (S₁ \ S₂).card`. -/
theorem semiHamming_eq_card_sdiff {S₁ S₂ : Finset V} (hcard : S₁.card = S₂.card) :
    semiHamming S₁ S₂ = (S₁ \ S₂).card := by
  rw [semiHamming_def, card_symmDiff_eq_two_mul_sdiff hcard]
  omega

/-- For equal-cardinality sets, `semiHamming S₁ S₂ = (S₂ \ S₁).card`. -/
theorem semiHamming_eq_card_sdiff' {S₁ S₂ : Finset V} (hcard : S₁.card = S₂.card) :
    semiHamming S₁ S₂ = (S₂ \ S₁).card := by
  rw [semiHamming_eq_card_sdiff hcard, card_sdiff_eq_card_sdiff hcard]

/-- On sets of cardinality `k`, `semiHamming S₁ S₂ = k - (S₁ ∩ S₂).card`. -/
theorem semiHamming_eq_sub_card_inter {S₁ S₂ : Finset V} {k : ℕ}
    (h₁ : S₁.card = k) (h₂ : S₂.card = k) :
    semiHamming S₁ S₂ = k - (S₁ ∩ S₂).card := by
  rw [semiHamming_eq_card_sdiff (h₁.trans h₂.symm)]
  have hsum := Finset.card_sdiff_add_card_inter S₁ S₂
  omega

/-- On equal-cardinality sets, `(semiHamming S₁ S₂ : ℝ) = semiHammingReal S₁ S₂`. -/
theorem coe_semiHamming_eq_semiHammingReal {S₁ S₂ : Finset V} (hcard : S₁.card = S₂.card) :
    (semiHamming S₁ S₂ : ℝ) = semiHammingReal S₁ S₂ := by
  rw [semiHamming_def, semiHammingReal_def, card_symmDiff_eq_two_mul_sdiff hcard]
  have h2 : 2 * (S₁ \ S₂).card / 2 = (S₁ \ S₂).card := Nat.mul_div_right _ (by decide)
  rw [h2]
  push_cast
  ring

/-- Characteristic Boolean indicator vector `V → Bool` of `S : Finset V`. -/
def charVec (S : Finset V) : V → Bool := fun v ↦ decide (v ∈ S)

/-- Definitional formula for `charVec`. -/
theorem charVec_def (S : Finset V) : charVec S = fun v ↦ decide (v ∈ S) := rfl

/-- Evaluation of `charVec S` at `v`. -/
@[simp, grind =]
theorem charVec_apply (S : Finset V) (v : V) : charVec S v = decide (v ∈ S) := rfl

/-- Bridge to Mathlib `hammingDist`:
`hammingDist (charVec S₁) (charVec S₂) = (symmDiff S₁ S₂).card`. -/
theorem hammingDist_charVec [Fintype V] (S₁ S₂ : Finset V) :
    hammingDist (charVec S₁) (charVec S₂) = (symmDiff S₁ S₂).card := by
  rw [hammingDist]
  congr 1
  ext v
  simp only [charVec_apply, Finset.mem_symmDiff]
  by_cases h₁ : v ∈ S₁ <;> by_cases h₂ : v ∈ S₂ <;> simp [h₁, h₂]

/-- On equal-cardinality sets, `2 * semiHamming S₁ S₂ = hammingDist (charVec S₁) (charVec S₂)`. -/
theorem two_mul_semiHamming_eq_hammingDist [Fintype V] {S₁ S₂ : Finset V}
    (hcard : S₁.card = S₂.card) :
    2 * semiHamming S₁ S₂ = hammingDist (charVec S₁) (charVec S₂) := by
  rw [hammingDist_charVec, card_symmDiff_eq_two_mul_sdiff hcard, semiHamming_eq_card_sdiff hcard]

/-- `semiHammingReal S₁ S₂` equals half the Hamming distance of characteristic vectors. -/
theorem semiHammingReal_eq_hammingDist_div_two [Fintype V] (S₁ S₂ : Finset V) :
    semiHammingReal S₁ S₂ = (hammingDist (charVec S₁) (charVec S₂) : ℝ) / 2 := by
  rw [semiHammingReal_def, hammingDist_charVec]

/-- On equal-cardinality sets, `semiHamming S₁ S₂ = 0 ↔ S₁ = S₂`. -/
theorem semiHamming_eq_zero_iff {S₁ S₂ : Finset V} (hcard : S₁.card = S₂.card) :
    semiHamming S₁ S₂ = 0 ↔ S₁ = S₂ := by
  rw [semiHamming_eq_card_sdiff hcard, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun hsub ↦ Finset.eq_of_subset_of_card_le hsub hcard.ge, fun heq ↦ heq ▸ Finset.Subset.rfl⟩

/-- Unconditionally, `semiHammingReal S₁ S₂ = 0 ↔ S₁ = S₂`. -/
@[simp, grind =]
theorem semiHammingReal_eq_zero_iff {S₁ S₂ : Finset V} :
    semiHammingReal S₁ S₂ = 0 ↔ S₁ = S₂ := by
  simp [semiHammingReal_def]

/-- Nonnegativity of `semiHammingReal`. -/
theorem semiHammingReal_nonneg (S₁ S₂ : Finset V) : 0 ≤ semiHammingReal S₁ S₂ := by
  rw [semiHammingReal_def]; positivity

private lemma card_symmDiff_triangle (S₁ S₂ S₃ : Finset V) :
    (symmDiff S₁ S₃).card ≤ (symmDiff S₁ S₂).card + (symmDiff S₂ S₃).card := by
  have hsub : symmDiff S₁ S₃ ⊆ symmDiff S₁ S₂ ∪ symmDiff S₂ S₃ := by
    intro v hv
    rw [Finset.mem_symmDiff] at hv
    rw [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_symmDiff]
    by_cases hv₂ : v ∈ S₂ <;> rcases hv with ⟨h₁, h₃⟩ | ⟨h₃, h₁⟩ <;> simp_all
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Triangle inequality for `semiHamming` on equal-cardinality sets. -/
theorem semiHamming_triangle {S₁ S₂ S₃ : Finset V}
    (h₁₂ : S₁.card = S₂.card) (h₂₃ : S₂.card = S₃.card) :
    semiHamming S₁ S₃ ≤ semiHamming S₁ S₂ + semiHamming S₂ S₃ := by
  have htri := card_symmDiff_triangle S₁ S₂ S₃
  rw [card_symmDiff_eq_two_mul_sdiff (h₁₂.trans h₂₃), card_symmDiff_eq_two_mul_sdiff h₁₂,
    card_symmDiff_eq_two_mul_sdiff h₂₃] at htri
  rw [semiHamming_eq_card_sdiff (h₁₂.trans h₂₃), semiHamming_eq_card_sdiff h₁₂,
    semiHamming_eq_card_sdiff h₂₃]
  omega

/-- Triangle inequality for `semiHammingReal`. -/
theorem semiHammingReal_triangle (S₁ S₂ S₃ : Finset V) :
    semiHammingReal S₁ S₃ ≤ semiHammingReal S₁ S₂ + semiHammingReal S₂ S₃ := by
  rw [semiHammingReal_def, semiHammingReal_def, semiHammingReal_def, ← add_div]
  have htri : ((symmDiff S₁ S₃).card : ℝ) ≤ (symmDiff S₁ S₂).card + (symmDiff S₂ S₃).card := by
    exact_mod_cast card_symmDiff_triangle S₁ S₂ S₃
  exact div_le_div_of_nonneg_right htri (by norm_num)

/-- On sets of cardinality `k`, `semiHamming S₁ S₂ ≤ k`. -/
theorem semiHamming_le_card {S₁ S₂ : Finset V} {k : ℕ}
    (h₁ : S₁.card = k) (h₂ : S₂.card = k) : semiHamming S₁ S₂ ≤ k := by
  rw [semiHamming_eq_card_sdiff (h₁.trans h₂.symm), ← h₁]
  exact Finset.card_le_card Finset.sdiff_subset

/-- One-element replacement step removing `x ∈ A` and inserting `y ∉ A`. -/
def SingleSwap (A B : Finset V) : Prop :=
  ∃ x ∈ A, ∃ y ∉ A, B = insert y (A.erase x)

/-- Definitional formula for `SingleSwap`. -/
theorem singleSwap_def (A B : Finset V) :
    SingleSwap A B = (∃ x ∈ A, ∃ y ∉ A, B = insert y (A.erase x)) := rfl

/-- A `SingleSwap` preserves cardinality and has `semiHamming A B = 1`. -/
theorem SingleSwap.card_eq_and_semiHamming_eq_one {A B : Finset V} (h : SingleSwap A B) :
    A.card = B.card ∧ semiHamming A B = 1 := by
  rcases h with ⟨x, hxA, y, hyA, rfl⟩
  have hy_erase : y ∉ A.erase x := fun hm ↦ hyA (Finset.mem_of_mem_erase hm)
  have hcard : (insert y (A.erase x)).card = A.card := by
    rw [Finset.card_insert_of_notMem hy_erase, Finset.card_erase_add_one hxA]
  have hsdiff : A \ insert y (A.erase x) = {x} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    refine ⟨fun ⟨hzA, hnot⟩ ↦ by by_contra hzx; exact hnot (Or.inr ⟨hzx, hzA⟩), ?_⟩
    rintro rfl
    exact ⟨hxA, fun h ↦ h.elim (fun heq ↦ hyA (heq ▸ hxA)) fun hne ↦ hne.1 rfl⟩
  refine ⟨hcard.symm, ?_⟩
  rw [semiHamming_eq_card_sdiff hcard.symm, hsdiff, Finset.card_singleton]

/-- Sequence of `m` single-element swaps transforming `A` into `B`. -/
def IsSwapChain (m : ℕ) (A B : Finset V) : Prop :=
  ∃ seq : Fin (m + 1) → Finset V,
    seq 0 = A ∧ seq (Fin.last m) = B ∧ ∀ i : Fin m, SingleSwap (seq i.castSucc) (seq i.succ)

/-- Definitional formula for `IsSwapChain`. -/
theorem isSwapChain_def (m : ℕ) (A B : Finset V) :
    IsSwapChain m A B =
      (∃ seq : Fin (m + 1) → Finset V,
        seq 0 = A ∧ seq (Fin.last m) = B ∧
          ∀ i : Fin m, SingleSwap (seq i.castSucc) (seq i.succ)) := rfl

/-- Any `m`-step swap chain preserves cardinality and satisfies `semiHamming A B ≤ m`. -/
theorem IsSwapChain.card_eq_and_semiHamming_le {m : ℕ} {A B : Finset V}
    (h : IsSwapChain m A B) : A.card = B.card ∧ semiHamming A B ≤ m := by
  induction m generalizing A with
  | zero =>
    rcases h with ⟨seq, h0, hlast, _⟩
    have hAB : A = B := by rw [← h0, ← hlast]; rfl
    subst hAB; simp
  | succ k ih =>
    rcases h with ⟨seq, h0, hlast, hstep⟩
    have hstep0 : SingleSwap A (seq 1) := by rw [← h0]; exact hstep 0
    obtain ⟨hcard0, hdist0⟩ := hstep0.card_eq_and_semiHamming_eq_one
    obtain ⟨hcard1, hdist1⟩ := ih (A := seq 1)
      ⟨fun j ↦ seq j.succ, by simp [Fin.succ_zero_eq_one], hlast, fun i ↦ hstep i.succ⟩
    exact ⟨hcard0.trans hcard1, (semiHamming_triangle hcard0 hcard1).trans (by omega)⟩

/-- Equal-cardinality sets admit a swap chain of length `semiHamming A B`. -/
theorem isSwapChain_semiHamming {A B : Finset V} (hcard : A.card = B.card) :
    IsSwapChain (semiHamming A B) A B := by
  have haux : ∀ m : ℕ, ∀ A : Finset V, A.card = B.card → (A \ B).card = m →
      IsSwapChain m A B := by
    intro m
    induction m with
    | zero =>
      intro A hAB hc0
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hc0
      exact ⟨fun _ ↦ A, rfl, Finset.eq_of_subset_of_card_le hc0 hAB.ge, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro A hAB hck
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (A \ B).card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp
        (by rw [← card_sdiff_eq_card_sdiff hAB]; omega : 0 < (B \ A).card)
      rw [Finset.mem_sdiff] at hx hy
      let A' : Finset V := insert y (A.erase x)
      have hswap : SingleSwap A A' := ⟨x, hx.1, y, hy.2, rfl⟩
      have hcard' : A'.card = B.card := hswap.card_eq_and_semiHamming_eq_one.1.symm.trans hAB
      have hsdiff' : A' \ B = (A \ B).erase x := by
        ext z
        simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        refine ⟨?_, fun ⟨hzx, hzA, hzB⟩ ↦ ⟨Or.inr ⟨hzx, hzA⟩, hzB⟩⟩
        rintro ⟨rfl | ⟨hzx, hzA⟩, hzB⟩
        · exact False.elim (hzB hy.1)
        · exact ⟨hzx, hzA, hzB⟩
      have hc' : (A' \ B).card = k := by
        rw [hsdiff', Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hx), hck]; omega
      obtain ⟨seq', h0', hlast', hstep'⟩ := ih A' hcard' hc'
      refine ⟨Fin.cons A seq', rfl, hlast', fun i ↦ ?_⟩
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa [h0'] using hswap
      · simpa using hstep' j
  exact haux (semiHamming A B) A hcard (semiHamming_eq_card_sdiff hcard).symm

/-- Minimum-swap characterization: `semiHamming A B` is the least swap-chain length from `A` to
`B` when `A.card = B.card`. -/
theorem isLeast_isSwapChain_semiHamming {A B : Finset V} (hcard : A.card = B.card) :
    IsLeast {m : ℕ | IsSwapChain m A B} (semiHamming A B) :=
  ⟨isSwapChain_semiHamming hcard, fun _ hm ↦ hm.card_eq_and_semiHamming_le.2⟩

/-- Equivalence form of the minimum-swap characterization for equal-cardinality sets. -/
theorem semiHamming_eq_iff_isLeast_isSwapChain {A B : Finset V} (hcard : A.card = B.card) (m : ℕ) :
    semiHamming A B = m ↔ IsLeast {d : ℕ | IsSwapChain d A B} m :=
  ⟨fun h ↦ h ▸ isLeast_isSwapChain_semiHamming hcard,
    fun hm ↦ (isLeast_isSwapChain_semiHamming hcard).unique hm⟩

end SemiHamming

end Papers.arxiv_2106_07788

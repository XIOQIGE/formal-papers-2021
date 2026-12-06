module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semion Gutman, Junhong Ha, Sudeok Shon,
   "Variational setting for cracked beams and shallow arches", arXiv:2110.06406 (v1),
   https://arxiv.org/abs/2110.06406, DOI: https://doi.org/10.1007/s00419-022-02174-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Cracked Beam Partitions and Hilbert Spaces `H`, `X`, and `V`

Mesh partition, ambient Hilbert spaces, and cracked Sobolev energy space from Sections 2–3 of
S. Gutman, J. Ha, and S. Shon, *Variational setting for cracked beams and shallow arches*
(arXiv:2110.06406v1), for `m : ℕ` interior crack locations `0 = x₀ < x₁ < ⋯ < xₘ < x_{m+1} = π`
and subintervals `lᵢ = (x_{i-1}, xᵢ)`.

## Main declarations

* `Papers.arxiv_2110_06406.CrackPartition`, `equispacedPartition`, `uniformPartition`.
* `Papers.arxiv_2110_06406.SubintervalL2`, `HSpace`, `l2IntervalEquiv`.
* `Papers.arxiv_2110_06406.SubintervalH2`, `PiecewiseH2`, `valH`, `deriv1H`, `deriv2H`.
* `Papers.arxiv_2110_06406.repValL`, `repDeriv1L`, `leftZeroValL`, `rightPiValL`, `jumpValL`,
  `jumpDeriv1L`, `boundaryJumpTraceL`, `piecewiseEvalVal`, `piecewiseEvalDeriv1`.
* `Papers.arxiv_2110_06406.vSubmodule`, `finrank_quotient_vSubmodule`, `VSpace`,
  `VSpace.inner_def`,
  `VSpace.norm_sq_eq`, `VSpace.ofContDiffOn`, `VSpace.sin`, `VSpace.tent`.

## Source correspondence

* `g37ar.tex`:
  * Section 2: `CrackPartition`, `jumpValL`,
    `jumpDeriv1L`.
  * Section 3: `SubintervalL2`, `HSpace`,
    `HSpace.inner_eq_sum`, `HSpace.norm_sq_eq_sum`, `l2IntervalEquiv`.
  * Section 3 (`\label{hilbert:eq22}`–`\label{hilbert:eq26}`): `SubintervalH2`, `PiecewiseH2`,
    `vSubmodule`, `VSpace`, `VSpace.inner_def`, `VSpace.norm_sq_eq`.
  * Section 3 (`\label{hilbert:lemma16}`(ii), (iii)): `isClosed_vSubmodule`,
    `boundaryJumpTraceL_surjective`, `finrank_quotient_vSubmodule`, `CompleteSpace` instances.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2110_06406

open TauCeti

private local instance instFactOneLeTwoPart : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

/-! ### Section 1: Crack Partitions of `[0, π]` -/
/-- A partition `0 = x₀ < x₁ < ⋯ < xₘ < x_{m+1} = π` of `[0, π]` by `m` interior crack
locations. -/
@[ext]
structure CrackPartition (m : ℕ) where
  /-- Partition nodes `0 = x₀ < x₁ < ⋯ < x_{m+1} = π`. -/
  node : Fin (m + 2) → ℝ
  /-- Left endpoint condition `x₀ = 0`. -/
  node_zero : node 0 = 0
  /-- Right endpoint condition `x_{m+1} = π`. -/
  node_last : node (Fin.last (m + 1)) = Real.pi
  /-- Strict monotonicity of the partition nodes. -/
  strictMono_node : StrictMono node

namespace CrackPartition

variable {m : ℕ} (P : CrackPartition m)
/-- The `j`-th interior crack point `x_{j+1} ∈ (0, π)`. -/
@[expose] def crackPoint (j : Fin m) : ℝ := P.node j.succ.castSucc
theorem crackPoint_def (j : Fin m) : P.crackPoint j = P.node j.succ.castSucc := rfl
/-- Every interior crack point is strictly positive. -/
theorem crackPoint_pos (j : Fin m) : 0 < P.crackPoint j := by
  rw [crackPoint_def, ← P.node_zero]; exact P.strictMono_node (Fin.castSucc_pos (Fin.succ_pos j))
/-- Every interior crack point is strictly less than `π`. -/
theorem crackPoint_lt_pi (j : Fin m) : P.crackPoint j < Real.pi := by
  rw [crackPoint_def, ← P.node_last]; exact P.strictMono_node (Fin.castSucc_lt_last j.succ)
/-- Interior crack points are strictly increasing. -/
theorem strictMono_crackPoint : StrictMono P.crackPoint := fun _ _ hjk ↦
  P.strictMono_node (Fin.castSucc_lt_castSucc_iff.2 (Fin.succ_lt_succ_iff.2 hjk))
/-- The `i`-th open subinterval `(x_i, x_{i+1})`. -/
abbrev subinterval (i : Fin (m + 1)) : Set ℝ := Set.Ioo (P.node i.castSucc) (P.node i.succ)
/-- The `i`-th closed subinterval `[x_i, x_{i+1}]`. -/
abbrev closedSubinterval (i : Fin (m + 1)) : Set ℝ := Set.Icc (P.node i.castSucc) (P.node i.succ)
/-- The `i`-th open subinterval bundled as an open set `Opens ℝ`. -/
abbrev subintervalOpens (i : Fin (m + 1)) : Opens ℝ := ⟨P.subinterval i, isOpen_Ioo⟩
/-- Adjacent partition nodes satisfy `x_i < x_{i+1}`. -/
theorem node_lt_succ (i : Fin (m + 1)) : P.node i.castSucc < P.node i.succ :=
  P.strictMono_node Fin.castSucc_lt_succ
/-- Length `x_{i+1} - x_i` of the `i`-th subinterval. -/
@[expose] def subintervalLength (i : Fin (m + 1)) : ℝ := P.node i.succ - P.node i.castSucc
theorem subintervalLength_def (i : Fin (m + 1)) :
    P.subintervalLength i = P.node i.succ - P.node i.castSucc := rfl
/-- Every subinterval has strictly positive length. -/
theorem subintervalLength_pos (i : Fin (m + 1)) : 0 < P.subintervalLength i :=
  sub_pos.2 (P.node_lt_succ i)
/-- Every partition node lies in `[0, ∞)`. -/
theorem node_nonneg (k : Fin (m + 2)) : 0 ≤ P.node k := by
  rw [← P.node_zero]; exact P.strictMono_node.monotone (Fin.zero_le k)
/-- Every partition node lies in `(-∞, π]`. -/
theorem node_le_pi (k : Fin (m + 2)) : P.node k ≤ Real.pi := by
  rw [← P.node_last]; exact P.strictMono_node.monotone (Fin.le_last k)
/-- Every open subinterval lies in `(0, π)`. -/
theorem subinterval_subset_Ioo (i : Fin (m + 1)) : P.subinterval i ⊆ Set.Ioo 0 Real.pi :=
  fun _ hx ↦ ⟨lt_of_le_of_lt (P.node_nonneg i.castSucc) hx.1,
    lt_of_lt_of_le hx.2 (P.node_le_pi i.succ)⟩
/-- Every closed subinterval lies in `[0, π]`. -/
theorem closedSubinterval_subset_Icc (i : Fin (m + 1)) :
    P.closedSubinterval i ⊆ Set.Icc 0 Real.pi := fun _ hx ↦
  ⟨(P.node_nonneg i.castSucc).trans hx.1, hx.2.trans (P.node_le_pi i.succ)⟩
/-- Each open subinterval lies in the corresponding closed subinterval. -/
theorem subinterval_subset_closedSubinterval (i : Fin (m + 1)) :
    P.subinterval i ⊆ P.closedSubinterval i := Set.Ioo_subset_Icc_self
/-- The left node `x_i` belongs to `closedSubinterval i`. -/
theorem left_mem_closedSubinterval (i : Fin (m + 1)) :
    P.node i.castSucc ∈ P.closedSubinterval i := Set.left_mem_Icc.2 (P.node_lt_succ i).le
/-- The right node `x_{i+1}` belongs to `closedSubinterval i`. -/
theorem right_mem_closedSubinterval (i : Fin (m + 1)) :
    P.node i.succ ∈ P.closedSubinterval i := Set.right_mem_Icc.2 (P.node_lt_succ i).le
/-- `0` belongs to `closedSubinterval 0`. -/
theorem zero_mem_closedSubinterval_zero : (0 : ℝ) ∈ P.closedSubinterval 0 := by
  simpa only [Fin.castSucc_zero, P.node_zero] using P.left_mem_closedSubinterval 0
/-- `π` belongs to `closedSubinterval (Fin.last m)`. -/
theorem pi_mem_closedSubinterval_last : Real.pi ∈ P.closedSubinterval (Fin.last m) := by
  simpa only [Fin.succ_last, P.node_last] using P.right_mem_closedSubinterval (Fin.last m)
/-- The `j`-th crack point is the right endpoint of `closedSubinterval j.castSucc`. -/
theorem crackPoint_mem_closedSubinterval_castSucc (j : Fin m) :
    P.crackPoint j ∈ P.closedSubinterval j.castSucc := by
  simpa only [crackPoint_def, Fin.succ_castSucc] using P.right_mem_closedSubinterval j.castSucc
/-- The `j`-th crack point is the left endpoint of `closedSubinterval j.succ`. -/
theorem crackPoint_mem_closedSubinterval_succ (j : Fin m) :
    P.crackPoint j ∈ P.closedSubinterval j.succ := P.left_mem_closedSubinterval j.succ
private theorem node_succ_le_castSucc_of_lt {i k : Fin (m + 1)} (hik : i < k) :
    P.node i.succ ≤ P.node k.castSucc :=
  P.strictMono_node.monotone (Fin.le_iff_val_le_val.2 (Nat.succ_le_of_lt hik))
/-- Distinct open subintervals are pairwise disjoint. -/
theorem pairwise_disjoint_subinterval : Pairwise (Disjoint on P.subinterval) := fun _ _ hik ↦ by
  rcases lt_or_gt_of_ne hik with h | h
  · exact Set.disjoint_left.2 fun _ h1 h2 ↦
      (h1.2.trans_le (P.node_succ_le_castSucc_of_lt h)).not_gt h2.1
  · exact Set.disjoint_left.2 fun _ h1 h2 ↦
      (h2.2.trans_le (P.node_succ_le_castSucc_of_lt h)).not_gt h1.1
/-- Distinct half-open subintervals `[x_i, x_{i+1})` are pairwise disjoint. -/
theorem pairwise_disjoint_Ico :
    Pairwise (Disjoint on fun i : Fin (m + 1) ↦ Set.Ico (P.node i.castSucc) (P.node i.succ)) :=
  fun _ _ hik ↦ by
  rcases lt_or_gt_of_ne hik with h | h
  · exact Set.disjoint_left.2 fun _ h1 h2 ↦
      (h1.2.trans_le (P.node_succ_le_castSucc_of_lt h)).not_ge h2.1
  · exact Set.disjoint_left.2 fun _ h1 h2 ↦
      (h2.2.trans_le (P.node_succ_le_castSucc_of_lt h)).not_ge h1.1
/-- Every point `x ∈ [0, π)` belongs to a unique half-open subinterval `[x_i, x_{i+1})`. -/
theorem existsUnique_Ico_subinterval {x : ℝ} (hx : x ∈ Set.Ico 0 Real.pi) :
    ∃! i : Fin (m + 1), x ∈ Set.Ico (P.node i.castSucc) (P.node i.succ) := by
  let S : Finset (Fin (m + 2)) := Finset.univ.filter fun k ↦ P.node k ≤ x
  have hS : S.Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [P.node_zero] using hx.1⟩⟩
  let k : Fin (m + 2) := S.max' hS
  have hk_le : P.node k ≤ x := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have hk_lt : k < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last k) fun hk ↦ by
    rw [hk, P.node_last] at hk_le; exact hx.2.not_ge hk_le
  let i : Fin (m + 1) := ⟨k.val, hk_lt⟩
  have hi_cast : i.castSucc = k := Fin.ext rfl
  have hi_lt : x < P.node i.succ := by
    by_contra hnot
    have hle : i.succ ≤ k :=
      S.le_max' i.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 hnot⟩)
    rw [← hi_cast] at hle; exact Fin.castSucc_lt_succ.not_ge hle
  refine ⟨i, ⟨by rwa [hi_cast], hi_lt⟩, fun i' hi' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (P.pairwise_disjoint_Ico hne) hi' ⟨by rwa [hi_cast], hi_lt⟩
/-- The closed subintervals cover `[0, π]`. -/
theorem iUnion_closedSubinterval_eq_Icc :
    (⋃ i : Fin (m + 1), P.closedSubinterval i) = Set.Icc 0 Real.pi := by
  refine Set.Subset.antisymm (Set.iUnion_subset P.closedSubinterval_subset_Icc) fun x hx ↦ ?_
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact Set.mem_iUnion.2 ⟨Fin.last m, P.pi_mem_closedSubinterval_last⟩
  · obtain ⟨i, hi, -⟩ := P.existsUnique_Ico_subinterval ⟨hx.1, hlt⟩
    exact Set.mem_iUnion.2 ⟨i, Set.Ico_subset_Icc_self hi⟩
/-- The union of the open subintervals lies in `(0, π)`. -/
theorem iUnion_subinterval_subset_Ioo : (⋃ i : Fin (m + 1), P.subinterval i) ⊆ Set.Ioo 0 Real.pi :=
  Set.iUnion_subset P.subinterval_subset_Ioo
/-- The set `(0, π) \ ⋃ i, lᵢ` consists of finitely many nodes, hence has Lebesgue measure zero. -/
theorem volume_Ioo_diff_iUnion_subinterval :
    volume (Set.Ioo 0 Real.pi \ ⋃ i : Fin (m + 1), P.subinterval i) = 0 := by
  refine measure_mono_null ?_ ((Set.finite_range P.node).measure_zero volume)
  rintro x ⟨hx, hnot⟩; obtain ⟨i, hi, -⟩ := P.existsUnique_Ico_subinterval ⟨hx.1.le, hx.2⟩
  rcases eq_or_lt_of_le hi.1 with hleft | hgt
  · exact ⟨i.castSucc, hleft⟩
  · exact False.elim (hnot (Set.mem_iUnion.2 ⟨i, ⟨hgt, hi.2⟩⟩))
/-- Restricting Lebesgue measure to `⋃ i, lᵢ` equals restricting it to `(0, π)`. -/
theorem volume_restrict_iUnion_subinterval :
    volume.restrict (⋃ i : Fin (m + 1), P.subinterval i) = volume.restrict (Set.Ioo 0 Real.pi) := by
  refine Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.1 ?_)
  rw [Set.symmDiff_def, Set.sdiff_eq_empty.2 P.iUnion_subinterval_subset_Ioo, Set.empty_union]
  exact P.volume_Ioo_diff_iUnion_subinterval
/-- Equispaced partition of `[0, π]` with `m` interior crack points `k * π / (m + 1)`. -/
@[expose] def equispacedPartition (m : ℕ) : CrackPartition m where
  node k := (k : ℝ) * Real.pi / (m + 1)
  node_zero := by simp
  node_last := by simp [mul_div_cancel_left₀ Real.pi (by positivity : (m : ℝ) + 1 ≠ 0)]
  strictMono_node _ _ hjk :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hjk) Real.pi_pos)
      (by positivity)
@[simp] theorem equispacedPartition_node (m : ℕ) (k : Fin (m + 2)) :
    (equispacedPartition m).node k = (k : ℝ) * Real.pi / (m + 1) := rfl
/-- The uniform partition of `[0, π]` with zero cracks (`m = 0`). -/
@[expose] def uniformPartition : CrackPartition 0 := equispacedPartition 0
@[simp] theorem uniformPartition_subinterval_zero :
    uniformPartition.subinterval 0 = Set.Ioo 0 Real.pi := by
  simp [subinterval, uniformPartition, show (0 : Fin 1).succ = Fin.last 1 from rfl]
/-- Default equispaced partition inhabitant of `CrackPartition m`. -/
instance instInhabited : Inhabited (CrackPartition m) := ⟨equispacedPartition m⟩

end CrackPartition

/-! ### Section 2: Direct-Sum Space `H = ⨁ i, L²(lᵢ)` -/
/-- The `L²` space on the `i`-th subinterval `lᵢ`. -/
abbrev SubintervalL2 {m : ℕ} (P : CrackPartition m) (i : Fin (m + 1)) : Type :=
  Lp ℝ 2 (volume.restrict (P.subinterval i))
/-- The cracked-beam Hilbert space `H = ⨁_{i=1}^{m+1} L²(lᵢ)`. -/
abbrev HSpace {m : ℕ} (P : CrackPartition m) : Type :=
  PiLp 2 (fun i : Fin (m + 1) ↦ SubintervalL2 P i)

namespace HSpace

variable {m : ℕ} (P : CrackPartition m)
/-- The inner product on `HSpace P` is the sum of subinterval `L²` inner products. -/
theorem inner_eq_sum (u v : HSpace P) : ⟪u, v⟫_ℝ = ∑ i : Fin (m + 1), ⟪u i, v i⟫_ℝ :=
  PiLp.inner_apply u v
/-- The squared norm on `HSpace P` is the sum of subinterval `L²` squared norms. -/
theorem norm_sq_eq_sum (u : HSpace P) : ‖u‖ ^ 2 = ∑ i : Fin (m + 1), ‖u i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ u

end HSpace

section L2Equiv

variable {m : ℕ} (P : CrackPartition m)
private def restrictSubintervalL2 (i : Fin (m + 1))
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi))) : SubintervalL2 P i :=
  ((Lp.memLp f).mono_measure (Measure.restrict_mono (P.subinterval_subset_Ioo i) le_rfl)).toLp f
private theorem restrictSubintervalL2_coe (i : Fin (m + 1))
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi))) :
    (restrictSubintervalL2 P i f : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_measure
    (Measure.restrict_mono (P.subinterval_subset_Ioo i) le_rfl))
private def toHSpaceLM : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi)) →ₗ[ℝ] HSpace P where
  toFun f := WithLp.toLp 2 fun i ↦ restrictSubintervalL2 P i f
  map_add' f g := by
    ext1 i; refine Lp.ext ?_; simp only [PiLp.add_apply]
    filter_upwards [restrictSubintervalL2_coe P i (f + g),
      Lp.coeFn_add (restrictSubintervalL2 P i f) (restrictSubintervalL2 P i g),
      restrictSubintervalL2_coe P i f, restrictSubintervalL2_coe P i g,
      ae_restrict_of_ae_restrict_of_subset (P.subinterval_subset_Ioo i) (Lp.coeFn_add f g)]
      with x hx1 hx2 hx3 hx4 hadd
    rw [hx1, hx2, Pi.add_apply]; exact hadd.trans (by rw [Pi.add_apply, ← hx3, ← hx4])
  map_smul' c f := by
    ext1 i; refine Lp.ext ?_; simp only [RingHom.id_apply, PiLp.smul_apply]
    filter_upwards [restrictSubintervalL2_coe P i (c • f),
      Lp.coeFn_smul c (restrictSubintervalL2 P i f), restrictSubintervalL2_coe P i f,
      ae_restrict_of_ae_restrict_of_subset (P.subinterval_subset_Ioo i) (Lp.coeFn_smul c f)]
      with x hx1 hx2 hx3 hsmul
    rw [hx1, hx2, Pi.smul_apply]; exact hsmul.trans (by rw [Pi.smul_apply, ← hx3])
private theorem norm_sq_eq_integral_norm_sq {μ : Measure ℝ} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]
private theorem toHSpaceLM_norm (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi))) :
    ‖toHSpaceLM P f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_; rw [HSpace.norm_sq_eq_sum]
  have hsub : ∀ i : Fin (m + 1), ‖toHSpaceLM P f i‖ ^ 2 = ∫ x in P.subinterval i, ‖f x‖ ^ 2 :=
    fun i ↦ by
      rw [norm_sq_eq_integral_norm_sq]; refine integral_congr_ae ?_
      filter_upwards [restrictSubintervalL2_coe P i f] with x hx; rw [← hx]; rfl
  simp_rw [hsub]
  have hint_sq : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (Set.Ioo 0 Real.pi) volume :=
    (Lp.memLp f).norm.integrable_sq
  have hbi : ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))), ∫ x in P.subinterval i, ‖f x‖ ^ 2 =
      ∫ x in ⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), P.subinterval i, ‖f x‖ ^ 2 :=
    (integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioo)
      (fun _ _ _ _ hik ↦ P.pairwise_disjoint_subinterval hik) fun i _ ↦
      hint_sq.mono_set (P.subinterval_subset_Ioo i)).symm
  rw [hbi, show (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), P.subinterval i) =
      ⋃ i : Fin (m + 1), P.subinterval i by simp,
    P.volume_restrict_iUnion_subinterval, ← norm_sq_eq_integral_norm_sq]
private def fromHSpaceLM : HSpace P →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi)) where
  toFun g := ∑ i : Fin (m + 1),
    TauCeti.extendByZeroLpₗᵢ ℝ volume measurableSet_Ioo.nullMeasurableSet
      (P.subinterval_subset_Ioo i) (g i)
  map_add' g h := by
    change (∑ i : Fin (m + 1), TauCeti.extendByZeroLpₗᵢ ℝ volume
      measurableSet_Ioo.nullMeasurableSet (P.subinterval_subset_Ioo i) (g i + h i)) = _
    simp_rw [map_add, Finset.sum_add_distrib]
  map_smul' c g := by
    change (∑ i : Fin (m + 1), TauCeti.extendByZeroLpₗᵢ ℝ volume
      measurableSet_Ioo.nullMeasurableSet (P.subinterval_subset_Ioo i) (c • g i)) = _
    simp_rw [map_smul, Finset.smul_sum, RingHom.id_apply]
private theorem toHSpaceLM_fromHSpaceLM (g : HSpace P) : toHSpaceLM P (fromHSpaceLM P g) = g := by
  ext1 i; refine Lp.ext ?_
  have hsum_ae : (fromHSpaceLM P g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      fun x ↦ ∑ k : Fin (m + 1), (P.subinterval k).indicator (g k : ℝ → ℝ) x := by
    have h1 := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin (m + 1))) fun k ↦
      TauCeti.extendByZeroLpₗᵢ ℝ volume measurableSet_Ioo.nullMeasurableSet
        (P.subinterval_subset_Ioo k) (g k)
    have h2 : ∀ k : Fin (m + 1),
        (TauCeti.extendByZeroLpₗᵢ ℝ volume measurableSet_Ioo.nullMeasurableSet
          (P.subinterval_subset_Ioo k) (g k) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
          (P.subinterval k).indicator (g k : ℝ → ℝ) := fun k ↦
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ measurableSet_Ioo.nullMeasurableSet
        (P.subinterval_subset_Ioo k) (g k)
    filter_upwards [h1, (Filter.eventually_all_finset Finset.univ).2 fun k _ ↦ h2 k]
      with x hx1 hx2
    rw [fromHSpaceLM, LinearMap.coe_mk, AddHom.coe_mk, hx1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hx2 k (Finset.mem_univ k)
  filter_upwards [restrictSubintervalL2_coe P i (fromHSpaceLM P g),
    ae_restrict_of_ae_restrict_of_subset (P.subinterval_subset_Ioo i) hsum_ae,
    ae_restrict_mem (measurableSet_Ioo : MeasurableSet (P.subinterval i))] with x hx1 hx2 hxi
  change (restrictSubintervalL2 P i (fromHSpaceLM P g) : ℝ → ℝ) x = _
  rw [hx1, hx2, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hxi (g i)
  · intro k _ hki
    exact Set.indicator_of_notMem ((P.pairwise_disjoint_subinterval hki).notMem_of_mem_right hxi) _
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
/-- Canonical linear isometric equivalence identifying `L²(0, π)` with `HSpace P`. -/
def l2IntervalEquiv : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi)) ≃ₗᵢ[ℝ] HSpace P where
  toLinearMap := toHSpaceLM P; invFun := fromHSpaceLM P
  left_inv f := ((injective_iff_map_eq_zero (toHSpaceLM P)).2 fun x hx ↦
    norm_eq_zero.1 ((toHSpaceLM_norm P x).symm.trans (hx ▸ norm_zero)))
    (toHSpaceLM_fromHSpaceLM P (toHSpaceLM P f))
  right_inv := toHSpaceLM_fromHSpaceLM P; norm_map' := toHSpaceLM_norm P
/-- Almost everywhere on `lᵢ`, `l2IntervalEquiv P f i` agrees with `f`. -/
theorem l2IntervalEquiv_apply_ae (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi)))
    (i : Fin (m + 1)) : (l2IntervalEquiv P f i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] f :=
  restrictSubintervalL2_coe P i f
/-- Almost everywhere on `lᵢ`, `(l2IntervalEquiv P).symm g` agrees with `g i`. -/
theorem l2IntervalEquiv_symm_apply_ae (g : HSpace P) (i : Fin (m + 1)) :
    ((l2IntervalEquiv P).symm g : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] g i := by
  have hi : l2IntervalEquiv P ((l2IntervalEquiv P).symm g) i = g i :=
    congrArg (fun z ↦ z i) ((l2IntervalEquiv P).apply_symm_apply g)
  rw [← hi]; exact (l2IntervalEquiv_apply_ae P ((l2IntervalEquiv P).symm g) i).symm

end L2Equiv

/-! ### Section 3: Subinterval `H²(lᵢ)` and Piecewise Space `X = ⨁ i, H²(lᵢ)` -/
/-- Element of `H²(lᵢ) = W^{2,2}(lᵢ)` on the `i`-th subinterval `lᵢ`. -/
@[ext]
structure SubintervalH2 {m : ℕ} (P : CrackPartition m) (i : Fin (m + 1)) where
  /-- Underlying `W^{2,2}(lᵢ)` Sobolev function. -/
  wkp : TauCeti.Wkp volume (P.subintervalOpens i) 2 2

namespace SubintervalH2

section Algebraic

variable {m : ℕ} {P : CrackPartition m} {i : Fin (m + 1)}
/-- Additive commutative group structure on `SubintervalH2 P i`. -/
instance instAddCommGroup : AddCommGroup (SubintervalH2 P i) where
  zero := ⟨0⟩; add u v := ⟨u.wkp + v.wkp⟩; neg u := ⟨-u.wkp⟩; sub u v := ⟨u.wkp - v.wkp⟩
  nsmul n u := ⟨n • u.wkp⟩; zsmul z u := ⟨z • u.wkp⟩
  add_assoc _ _ _ := SubintervalH2.ext (add_assoc _ _ _)
  zero_add _ := SubintervalH2.ext (zero_add _); add_zero _ := SubintervalH2.ext (add_zero _)
  nsmul_zero u := SubintervalH2.ext (zero_nsmul u.wkp)
  nsmul_succ n u := SubintervalH2.ext (succ_nsmul u.wkp n)
  zsmul_zero' u := SubintervalH2.ext (zero_zsmul u.wkp)
  zsmul_succ' n u := SubintervalH2.ext (by
    change (n.succ : ℤ) • u.wkp = (n : ℤ) • u.wkp + u.wkp; rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n u := SubintervalH2.ext (by
    change Int.negSucc n • u.wkp = -((n.succ : ℤ) • u.wkp)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel _ := SubintervalH2.ext (neg_add_cancel _)
  add_comm _ _ := SubintervalH2.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SubintervalH2.ext (sub_eq_add_neg _ _)
/-- Real vector space structure on `SubintervalH2 P i`. -/
instance instModuleReal : Module ℝ (SubintervalH2 P i) where
  smul c u := ⟨c • u.wkp⟩; one_smul u := SubintervalH2.ext (one_smul ℝ u.wkp)
  mul_smul c d u := SubintervalH2.ext (mul_smul c d u.wkp)
  smul_zero c := SubintervalH2.ext (smul_zero c)
  smul_add c u v := SubintervalH2.ext (smul_add c u.wkp v.wkp)
  add_smul c d u := SubintervalH2.ext (add_smul c d u.wkp)
  zero_smul u := SubintervalH2.ext (zero_smul ℝ u.wkp)
@[simp] theorem wkp_zero : (0 : SubintervalH2 P i).wkp = 0 := rfl
@[simp] theorem wkp_add (u v : SubintervalH2 P i) : (u + v).wkp = u.wkp + v.wkp := rfl
@[simp] theorem wkp_neg (u : SubintervalH2 P i) : (-u).wkp = -u.wkp := rfl
@[simp] theorem wkp_sub (u v : SubintervalH2 P i) : (u - v).wkp = u.wkp - v.wkp := rfl
@[simp] theorem wkp_smul (c : ℝ) (u : SubintervalH2 P i) : (c • u).wkp = c • u.wkp := rfl
/-- Evaluation at direction `1` on one-dimensional weak Hessians. -/
@[expose] def evalOneCLM : TauCeti.IteratedGradient ℝ 1 →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
/-- `L²(lᵢ)` value component of `u : SubintervalH2 P i`. -/
@[expose] def val (u : SubintervalH2 P i) : SubintervalL2 P i := TauCeti.Wkp.value 2 u.wkp
/-- `L²(lᵢ)` weak first derivative component of `u : SubintervalH2 P i`. -/
@[expose] def deriv1 (u : SubintervalH2 P i) : SubintervalL2 P i :=
  TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.wkp)
/-- `L²(lᵢ)` weak second derivative component of `u : SubintervalH2 P i`. -/
@[expose] def deriv2 (u : SubintervalH2 P i) : SubintervalL2 P i :=
  evalOneCLM.compLpL 2 (volume.restrict (P.subinterval i)) (TauCeti.Wkp.iteratedGradient 1 u.wkp)
theorem val_def (u : SubintervalH2 P i) : u.val = TauCeti.Wkp.value 2 u.wkp := rfl
theorem deriv1_def (u : SubintervalH2 P i) :
    u.deriv1 = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.wkp) := rfl
theorem deriv2_def (u : SubintervalH2 P i) :
    u.deriv2 = evalOneCLM.compLpL 2 (volume.restrict (P.subinterval i))
      (TauCeti.Wkp.iteratedGradient 1 u.wkp) := rfl
@[simp] theorem val_add (u v : SubintervalH2 P i) : (u + v).val = u.val + v.val := by
  rw [val_def, wkp_add, ← TauCeti.Wkp.valueL_apply, map_add, TauCeti.Wkp.valueL_apply,
    TauCeti.Wkp.valueL_apply]; rfl
@[simp] theorem val_smul (c : ℝ) (u : SubintervalH2 P i) : (c • u).val = c • u.val := by
  rw [val_def, wkp_smul, ← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply]; rfl
@[simp] theorem deriv1_add (u v : SubintervalH2 P i) : (u + v).deriv1 = u.deriv1 + v.deriv1 := by
  simp only [deriv1_def, wkp_add, ← TauCeti.Wkp.value_derivW1pL (p := 2) (a := P.node i.castSucc)
    (b := P.node i.succ), ← TauCeti.W1p.valueL_apply, map_add]
@[simp] theorem deriv1_smul (c : ℝ) (u : SubintervalH2 P i) : (c • u).deriv1 = c • u.deriv1 := by
  simp only [deriv1_def, wkp_smul, ← TauCeti.Wkp.value_derivW1pL (p := 2) (a := P.node i.castSucc)
    (b := P.node i.succ), ← TauCeti.W1p.valueL_apply, map_smul]
@[simp] theorem deriv2_add (u v : SubintervalH2 P i) : (u + v).deriv2 = u.deriv2 + v.deriv2 := by
  rw [deriv2_def, wkp_add, ← TauCeti.Wkp.iteratedGradientL_apply, map_add, map_add,
    TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradientL_apply]; rfl
@[simp] theorem deriv2_smul (c : ℝ) (u : SubintervalH2 P i) : (c • u).deriv2 = c • u.deriv2 := by
  rw [deriv2_def, wkp_smul, ← TauCeti.Wkp.iteratedGradientL_apply, map_smul, map_smul,
    TauCeti.Wkp.iteratedGradientL_apply]; rfl
private theorem norm_apply_one_eq (L : TauCeti.IteratedGradient ℝ 1) : ‖evalOneCLM L‖ = ‖L‖ := by
  refine le_antisymm ((L.le_opNorm (1 : ℝ)).trans_eq (by simp))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  have hx : L x = x • L 1 := by simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
  rw [hx, smul_eq_mul, norm_mul, mul_comm]; rfl
private theorem norm_deriv2_eq_iteratedGradient (u : SubintervalH2 P i) :
    ‖u.deriv2‖ = ‖TauCeti.Wkp.iteratedGradient 1 u.wkp‖ := by
  rw [deriv2_def, Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [evalOneCLM.coeFn_compLpL (μ := volume.restrict (P.subinterval i)) (p := 2)
    (TauCeti.Wkp.iteratedGradient 1 u.wkp)] with x hx; rw [hx, norm_apply_one_eq]
private theorem norm_sq_wkp_eq (u : SubintervalH2 P i) :
    ‖u.wkp‖ ^ 2 = ‖u.val‖ ^ 2 + ‖u.deriv1‖ ^ 2 + ‖u.deriv2‖ ^ 2 := by
  rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u.wkp,
    TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
      (TauCeti.Wkp.lowerOrder 1 u.wkp),
    TauCeti.Wkp.lowerOrder_zero, TauCeti.Wkp.value_lowerOrder_one,
    TauCeti.Wkp.iteratedGradient_zero, val_def, deriv1_def, norm_deriv2_eq_iteratedGradient]
/-- `InnerProductSpace.Core` data on `SubintervalH2 P i`. -/
@[instance_reducible, expose]
def innerCore (P : CrackPartition m) (i : Fin (m + 1)) :
    InnerProductSpace.Core ℝ (SubintervalH2 P i) where
  inner u v := ⟪u.val, v.val⟫_ℝ + ⟪u.deriv1, v.deriv1⟫_ℝ + ⟪u.deriv2, v.deriv2⟫_ℝ
  conj_inner_symm u v := by
    simp only [conj_trivial]
    rw [real_inner_comm u.val, real_inner_comm u.deriv1, real_inner_comm u.deriv2]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
      real_inner_self_nonneg
  add_left u v w := by simp only [val_add, deriv1_add, deriv2_add, inner_add_left]; ring
  smul_left u v c := by
    simp only [val_smul, deriv1_smul, deriv2_smul, conj_trivial, inner_smul_left]; ring
  definite u hu := by
    have h01 : ⟪u.val, u.val⟫_ℝ + ⟪u.deriv1, u.deriv1⟫_ℝ = 0 :=
      (add_eq_zero_iff_of_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
        real_inner_self_nonneg).1 hu |>.1
    have hv0 : u.val = 0 := inner_self_eq_zero.1
      ((add_eq_zero_iff_of_nonneg real_inner_self_nonneg real_inner_self_nonneg).1 h01).1
    have hv0' : TauCeti.Wkp.value 2 u.wkp = TauCeti.Wkp.value 2 0 := by
      rw [← val_def, hv0, ← TauCeti.Wkp.valueL_apply, map_zero]
    exact SubintervalH2.ext (TauCeti.Wkp.ext 2 hv0')
attribute [local instance] innerCore
/-- Normed additive group structure on `SubintervalH2 P i` induced by its `H²` inner product. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SubintervalH2 P i) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
/-- Real inner product space structure on `SubintervalH2 P i`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (SubintervalH2 P i) :=
  InnerProductSpace.ofCore _
/-- Explicit formula for the inner product on `SubintervalH2 P i`. -/
theorem inner_def (u v : SubintervalH2 P i) :
    ⟪u, v⟫_ℝ = ⟪u.val, v.val⟫_ℝ + ⟪u.deriv1, v.deriv1⟫_ℝ + ⟪u.deriv2, v.deriv2⟫_ℝ := rfl
/-- Squared norm decomposition `‖u‖² = ‖u‖²_{L²} + ‖u'‖²_{L²} + ‖u''‖²_{L²}`. -/
theorem norm_sq_eq (u : SubintervalH2 P i) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖u.deriv1‖ ^ 2 + ‖u.deriv2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
/-- The norm on `SubintervalH2 P i` equals `‖u.wkp‖`. -/
theorem norm_eq_wkp (u : SubintervalH2 P i) : ‖u‖ = ‖u.wkp‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [norm_sq_eq, norm_sq_wkp_eq])
end Algebraic
section EquivAndAPI
variable {m : ℕ} (P : CrackPartition m) (i : Fin (m + 1))
/-- Canonical linear isometric equivalence `SubintervalH2 P i ≃ₗᵢ[ℝ] W^{2,2}(lᵢ)`. -/
@[expose] def wkpEquiv :
    SubintervalH2 P i ≃ₗᵢ[ℝ] TauCeti.Wkp volume (P.subintervalOpens i) 2 2 where
  toFun u := u.wkp; invFun w := ⟨w⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' u := (SubintervalH2.norm_eq_wkp u).symm
theorem wkpEquiv_apply (u : SubintervalH2 P i) : wkpEquiv P i u = u.wkp := rfl
theorem wkpEquiv_symm_apply (w : TauCeti.Wkp volume (P.subintervalOpens i) 2 2) :
    (wkpEquiv P i).symm w = ⟨w⟩ := rfl
/-- Completeness of `SubintervalH2 P i`. -/
instance instCompleteSpace : CompleteSpace (SubintervalH2 P i) :=
  (wkpEquiv P i).toIsometryEquiv.completeSpace
/-- Continuous `L²(lᵢ)` value projection `SubintervalH2 P i →L[ℝ] SubintervalL2 P i`. -/
@[expose] def valL : SubintervalH2 P i →L[ℝ] SubintervalL2 P i :=
  (TauCeti.Wkp.valueL 2).comp (wkpEquiv P i).toLinearIsometry.toContinuousLinearMap
/-- Continuous `L²(lᵢ)` first-derivative projection `SubintervalH2 P i →L[ℝ] SubintervalL2 P i`. -/
@[expose] def deriv1L : SubintervalH2 P i →L[ℝ] SubintervalL2 P i :=
  TauCeti.W1p.valueL.comp ((TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2).comp
    (wkpEquiv P i).toLinearIsometry.toContinuousLinearMap)
/-- Continuous `L²(lᵢ)` second-derivative projection `SubintervalH2 P i →L[ℝ] SubintervalL2 P i`. -/
@[expose] def deriv2L : SubintervalH2 P i →L[ℝ] SubintervalL2 P i :=
  (evalOneCLM.compLpL 2 (volume.restrict (P.subinterval i))).comp
    ((TauCeti.Wkp.iteratedGradientL 1).comp (wkpEquiv P i).toLinearIsometry.toContinuousLinearMap)
@[simp] theorem valL_apply (u : SubintervalH2 P i) : valL P i u = u.val := by
  dsimp [valL]; rw [TauCeti.Wkp.valueL_apply]; rfl
@[simp] theorem deriv1L_apply (u : SubintervalH2 P i) : deriv1L P i u = u.deriv1 := by
  dsimp [deriv1L]; rw [TauCeti.W1p.valueL_apply, TauCeti.Wkp.value_derivW1pL]; rfl
@[simp] theorem deriv2L_apply (u : SubintervalH2 P i) : deriv2L P i u = u.deriv2 := by
  dsimp [deriv2L]; rw [TauCeti.Wkp.iteratedGradientL_apply]; rfl
theorem norm_val_le (u : SubintervalH2 P i) : ‖u.val‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_eq]; nlinarith [sq_nonneg ‖u.deriv1‖, sq_nonneg ‖u.deriv2‖]
theorem norm_deriv1_le (u : SubintervalH2 P i) : ‖u.deriv1‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_eq]; nlinarith [sq_nonneg ‖u.val‖, sq_nonneg ‖u.deriv2‖]
theorem norm_deriv2_le (u : SubintervalH2 P i) : ‖u.deriv2‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [norm_sq_eq]; nlinarith [sq_nonneg ‖u.val‖, sq_nonneg ‖u.deriv1‖]
private theorem memLp_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (P.closedSubinterval i)) :
    MemLp f 2 (volume.restrict (P.subinterval i)) ∧
      MemLp (deriv f) 2 (volume.restrict (P.subinterval i)) ∧
      MemLp (iteratedDeriv 2 f) 2 (volume.restrict (P.subinterval i)) := by
  have hIoo := P.subinterval_subset_closedSubinterval i
  have huniq : UniqueDiffOn ℝ (P.closedSubinterval i) := uniqueDiffOn_Icc (P.node_lt_succ i)
  refine ⟨hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo hIoo 2,
    ((hf.continuousOn_derivWithin huniq (by norm_num)).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo hIoo 2).ae_eq ?_,
    ((hf.continuousOn_iteratedDerivWithin le_rfl huniq).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo hIoo 2).ae_eq ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact derivWithin_of_mem_nhds (f := f)
      (Filter.mem_of_superset ((isOpen_Ioo : IsOpen (P.subinterval i)).mem_nhds hx) hIoo)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact iteratedDerivWithin_eq_iteratedDeriv huniq (hf.contDiffAt
      (Filter.mem_of_superset ((isOpen_Ioo : IsOpen (P.subinterval i)).mem_nhds hx) hIoo)) (hIoo hx)
/-- Lift a `C²` function on the closed subinterval `[x_i, x_{i+1}]` into `SubintervalH2 P i`. -/
def ofContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (P.closedSubinterval i)) :
    SubintervalH2 P i :=
  let hm := memLp_contDiffOn P i hf
  ⟨(TauCeti.Wkp.exists_two_of_contDiffOn (p := 2)
    (hf.mono (P.subinterval_subset_closedSubinterval i)) hm.1 hm.2.1 hm.2.2).choose⟩
private theorem intervalRep_ofContDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (P.closedSubinterval i)) :
    TauCeti.W1p.intervalRepresentativeL (p := 2) (P.node_lt_succ i)
      (TauCeti.Wkp.lowerOrder 1 (ofContDiffOn P i hf).wkp) =
      ⟨fun t ↦ f t.1, hf.continuousOn.comp_continuous continuous_subtype_val fun ht ↦ ht.2⟩ := by
  apply (TauCeti.W1p.intervalRepresentativeL_eq_iff (p := 2) (P.node_lt_succ i) _ _).2
  have hm := memLp_contDiffOn P i hf
  have hval := (TauCeti.Wkp.exists_two_of_contDiffOn (p := 2)
    (hf.mono (P.subinterval_subset_closedSubinterval i)) hm.1 hm.2.1 hm.2.2).choose_spec.1
  rw [TauCeti.Wkp.value_lowerOrder_one]
  filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  change (TauCeti.Wkp.value 2 (TauCeti.Wkp.exists_two_of_contDiffOn (p := 2)
    (hf.mono (P.subinterval_subset_closedSubinterval i)) hm.1 hm.2.1 hm.2.2).choose : ℝ → ℝ) t = _
  rw [ht]
  simp [projIcc_of_mem (P.node_lt_succ i).le (P.subinterval_subset_closedSubinterval i hmem)]
private theorem derivIntervalRep_ofContDiffOn {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (P.closedSubinterval i)) :
    TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) (P.node_lt_succ i)
      (ofContDiffOn P i hf).wkp =
      ⟨fun t ↦ derivWithin f (P.closedSubinterval i) t.1,
        ((hf.continuousOn_derivWithin (uniqueDiffOn_Icc (P.node_lt_succ i))
          (by norm_num)).comp_continuous continuous_subtype_val fun ht ↦ ht.2)⟩ := by
  rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
  apply (TauCeti.W1p.intervalRepresentativeL_eq_iff (p := 2) (P.node_lt_succ i) _ _).2
  have hm := memLp_contDiffOn P i hf
  have hspec := (TauCeti.Wkp.exists_two_of_contDiffOn (p := 2)
    (hf.mono (P.subinterval_subset_closedSubinterval i)) hm.1 hm.2.1 hm.2.2).choose_spec
  have hgrad : (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ)
      2 (ofContDiffOn P i hf).wkp) : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] deriv f := by
    have hv := TauCeti.Wkp.value_derivW1pL (p := 2) (a := P.node i.castSucc)
      (b := P.node i.succ) (ofContDiffOn P i hf).wkp
    filter_upwards [hspec.2.1] with t ht; rw [hv]; exact ht
  filter_upwards [hgrad, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have hd : deriv f t = derivWithin f (P.closedSubinterval i) t :=
    (derivWithin_of_mem_nhds (Filter.mem_of_superset
      ((isOpen_Ioo : IsOpen (P.subinterval i)).mem_nhds hmem)
      (P.subinterval_subset_closedSubinterval i))).symm
  simpa [projIcc_of_mem (P.node_lt_succ i).le
    (P.subinterval_subset_closedSubinterval i hmem)] using ht.trans hd
/-- Almost-everywhere second derivative of `SubintervalH2.ofContDiffOn` on `lᵢ`. -/
theorem deriv2_ofContDiffOn_ae {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (P.closedSubinterval i)) :
    ((ofContDiffOn P i hf).deriv2 : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
      deriv (deriv f) := by
  have hm := memLp_contDiffOn P i hf
  have hspec := (TauCeti.Wkp.exists_two_of_contDiffOn (p := 2)
    (hf.mono (P.subinterval_subset_closedSubinterval i)) hm.1 hm.2.1 hm.2.2).choose_spec.2.2
  have hcomp := evalOneCLM.coeFn_compLpL (μ := volume.restrict (P.subinterval i)) (p := 2)
    (TauCeti.Wkp.iteratedGradient 1 (ofContDiffOn P i hf).wkp)
  filter_upwards [hcomp, hspec] with x hx1 hx2
  rw [deriv2_def, hx1, ← iteratedDeriv_one (f := f), ← iteratedDeriv_succ]; exact hx2
end EquivAndAPI

end SubintervalH2
/-- Ambient piecewise `H²` Hilbert space `X = ⨁_{i=1}^{m+1} H²(lᵢ)`. -/
abbrev PiecewiseH2 {m : ℕ} (P : CrackPartition m) : Type :=
  PiLp 2 (fun i : Fin (m + 1) ↦ SubintervalH2 P i)

section PiecewiseH2Ops
variable {m : ℕ} (P : CrackPartition m)
/-- Coordinatewise assembly of `1`-bounded subinterval operators into `HSpace P`. -/
@[expose] def mkHSpaceCLM (f : ∀ i : Fin (m + 1), SubintervalH2 P i →L[ℝ] SubintervalL2 P i)
    (hf : ∀ i u, ‖f i u‖ ≤ ‖u‖) : PiecewiseH2 P →L[ℝ] HSpace P :=
  LinearMap.mkContinuous
    { toFun u := WithLp.toLp 2 fun i ↦ f i (u i)
      map_add' _ _ := by ext1 i; simp
      map_smul' _ _ := by ext1 i; simp }
    1 fun u ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [HSpace.norm_sq_eq_sum, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hf i (u i))
/-- Continuous projection sending `u : PiecewiseH2 P` to its `L²` value family in `HSpace P`. -/
@[expose] def valH : PiecewiseH2 P →L[ℝ] HSpace P :=
  mkHSpaceCLM P (SubintervalH2.valL P) fun i u ↦ by
    rw [SubintervalH2.valL_apply]; exact SubintervalH2.norm_val_le P i u
/-- Continuous projection sending `u : PiecewiseH2 P` to its `L²` first-derivative family. -/
@[expose] def deriv1H : PiecewiseH2 P →L[ℝ] HSpace P :=
  mkHSpaceCLM P (SubintervalH2.deriv1L P) fun i u ↦ by
    rw [SubintervalH2.deriv1L_apply]; exact SubintervalH2.norm_deriv1_le P i u
/-- Continuous projection sending `u : PiecewiseH2 P` to its `L²` second-derivative family. -/
@[expose] def deriv2H : PiecewiseH2 P →L[ℝ] HSpace P :=
  mkHSpaceCLM P (SubintervalH2.deriv2L P) fun i u ↦ by
    rw [SubintervalH2.deriv2L_apply]; exact SubintervalH2.norm_deriv2_le P i u
@[simp] theorem valH_apply (u : PiecewiseH2 P) (i : Fin (m + 1)) : valH P u i = (u i).val :=
  SubintervalH2.valL_apply P i (u i)
@[simp] theorem deriv1H_apply (u : PiecewiseH2 P) (i : Fin (m + 1)) :
    deriv1H P u i = (u i).deriv1 := SubintervalH2.deriv1L_apply P i (u i)
@[simp] theorem deriv2H_apply (u : PiecewiseH2 P) (i : Fin (m + 1)) :
    deriv2H P u i = (u i).deriv2 := SubintervalH2.deriv2L_apply P i (u i)
/-- Explicit inner product on `PiecewiseH2 P`: sum of `L²` inner products of `u`, `u'`, `u''`. -/
theorem PiecewiseH2.inner_eq (u v : PiecewiseH2 P) :
    ⟪u, v⟫_ℝ = ⟪valH P u, valH P v⟫_ℝ + ⟪deriv1H P u, deriv1H P v⟫_ℝ +
      ⟪deriv2H P u, deriv2H P v⟫_ℝ := by
  rw [PiLp.inner_apply]; simp_rw [SubintervalH2.inner_def, Finset.sum_add_distrib,
    HSpace.inner_eq_sum, valH_apply, deriv1H_apply, deriv2H_apply]
/-- Squared norm on `PiecewiseH2 P`: `‖u‖² = ‖u‖_H² + ‖u'‖_H² + ‖u''‖_H²`. -/
theorem PiecewiseH2.norm_sq_eq (u : PiecewiseH2 P) :
    ‖u‖ ^ 2 = ‖valH P u‖ ^ 2 + ‖deriv1H P u‖ ^ 2 + ‖deriv2H P u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiecewiseH2.inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
/-- The value map `valH P` is injective on `PiecewiseH2 P`. -/
theorem valH_injective : Function.Injective (valH P) := fun u v huv ↦ by
  ext1 i; have hi := congrArg (fun z ↦ z i) huv
  simp only [valH_apply, SubintervalH2.val_def] at hi
  exact SubintervalH2.ext (TauCeti.Wkp.ext 2 hi)
/-! #### Continuous Representatives, Traces, and Jumps -/
/-- Continuous representative of `u` on the `i`-th closed subinterval `[x_i, x_{i+1}]`. -/
@[expose] def repValL (i : Fin (m + 1)) : PiecewiseH2 P →L[ℝ] C(P.closedSubinterval i, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := 2) (P.node_lt_succ i)).comp
    ((TauCeti.Wkp.lowerOrderL 1).comp
      ((SubintervalH2.wkpEquiv P i).toLinearIsometry.toContinuousLinearMap.comp (PiLp.proj 2 _ i)))
/-- Continuous representative of `u'` on the `i`-th closed subinterval `[x_i, x_{i+1}]`. -/
@[expose] def repDeriv1L (i : Fin (m + 1)) : PiecewiseH2 P →L[ℝ] C(P.closedSubinterval i, ℝ) :=
  (TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) (P.node_lt_succ i)).comp
    ((SubintervalH2.wkpEquiv P i).toLinearIsometry.toContinuousLinearMap.comp (PiLp.proj 2 _ i))
private theorem repValL_eq_intervalRepresentativeL (i : Fin (m + 1)) (u : PiecewiseH2 P) :
    repValL P i u = TauCeti.W1p.intervalRepresentativeL (p := 2) (P.node_lt_succ i)
      (TauCeti.Wkp.lowerOrder 1 (u i).wkp) := by
  change TauCeti.W1p.intervalRepresentativeL (p := 2) (P.node_lt_succ i)
    (TauCeti.Wkp.lowerOrderL 1 (u i).wkp) = _
  exact congrArg (fun x : TauCeti.Wkp volume (P.subintervalOpens i) 2 1 ↦
    TauCeti.W1p.intervalRepresentativeL (p := 2) (P.node_lt_succ i) x)
    (TauCeti.Wkp.lowerOrderL_apply 1 (u i).wkp)
private theorem repDeriv1L_eq_derivIntervalRepresentativeL (i : Fin (m + 1)) (u : PiecewiseH2 P) :
    repDeriv1L P i u =
      TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) (P.node_lt_succ i) (u i).wkp := rfl
theorem repValL_ae_eq (i : Fin (m + 1)) (u : PiecewiseH2 P) :
    (valH P u i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
      fun t ↦ repValL P i u (projIcc (P.node i.castSucc) (P.node i.succ)
        (P.node_lt_succ i).le t) := by
  have h := TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) (P.node_lt_succ i)
    (TauCeti.Wkp.lowerOrder 1 (u i).wkp)
  simpa only [valH_apply, SubintervalH2.val_def, ← TauCeti.Wkp.value_lowerOrder_one,
    repValL_eq_intervalRepresentativeL] using h
theorem repDeriv1L_ae_eq (i : Fin (m + 1)) (u : PiecewiseH2 P) :
    (deriv1H P u i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
      fun t ↦ repDeriv1L P i u (projIcc (P.node i.castSucc) (P.node i.succ)
        (P.node_lt_succ i).le t) := by
  have h := TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL (p := 2)
    (P.node_lt_succ i) (u i).wkp
  simpa only [deriv1H_apply, SubintervalH2.deriv1_def,
    repDeriv1L_eq_derivIntervalRepresentativeL] using h
/-- Left endpoint trace `u(0^+)`. -/
@[expose] def leftZeroValL : PiecewiseH2 P →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨0, P.zero_mem_closedSubinterval_zero⟩).comp (repValL P 0)
/-- Right endpoint trace `u(π^-)`. -/
@[expose] def rightPiValL : PiecewiseH2 P →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩).comp
    (repValL P (Fin.last m))
/-- Jump of the value across the `j`-th crack point: `J[u](xⱼ) = u(xⱼ^+) - u(xⱼ^-)`. -/
@[expose] def jumpValL (j : Fin m) : PiecewiseH2 P →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩).comp
      (repValL P j.succ) -
    (ContinuousMap.evalCLM ℝ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩).comp
      (repValL P j.castSucc)
/-- Jump of the first derivative across the `j`-th crack point:
`J[u'](xⱼ) = u'(xⱼ^+) - u'(xⱼ^-)`. -/
@[expose] def jumpDeriv1L (j : Fin m) : PiecewiseH2 P →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩).comp
      (repDeriv1L P j.succ) -
    (ContinuousMap.evalCLM ℝ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩).comp
      (repDeriv1L P j.castSucc)
/-- Combined boundary and interior jump trace map `u ↦ ((u(0), u(π)), fun j ↦ J[u](xⱼ))`. -/
@[expose] def boundaryJumpTraceL : PiecewiseH2 P →L[ℝ] (ℝ × ℝ) × (Fin m → ℝ) :=
  ((leftZeroValL P).prod (rightPiValL P)).prod (ContinuousLinearMap.pi (jumpValL P))
@[simp] theorem leftZeroValL_apply (u : PiecewiseH2 P) :
    leftZeroValL P u = repValL P 0 u ⟨0, P.zero_mem_closedSubinterval_zero⟩ := rfl
@[simp] theorem rightPiValL_apply (u : PiecewiseH2 P) :
    rightPiValL P u = repValL P (Fin.last m) u ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ := rfl
@[simp] theorem jumpValL_apply (j : Fin m) (u : PiecewiseH2 P) :
    jumpValL P j u =
      repValL P j.succ u ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ -
        repValL P j.castSucc u
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ := rfl
@[simp] theorem jumpDeriv1L_apply (j : Fin m) (u : PiecewiseH2 P) :
    jumpDeriv1L P j u =
      repDeriv1L P j.succ u ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ -
        repDeriv1L P j.castSucc u
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ := rfl
@[simp] theorem boundaryJumpTraceL_apply (u : PiecewiseH2 P) :
    boundaryJumpTraceL P u = ((leftZeroValL P u, rightPiValL P u), fun j ↦ jumpValL P j u) := rfl
/-! #### Global Right-Continuous Evaluation Maps on `[0, π]` -/
/-- Right-continuous global evaluation on `[0, π]` assembled from subinterval representatives. -/
@[expose] def piecewiseRightContEval
    (f : ∀ i : Fin (m + 1), C(P.closedSubinterval i, ℝ)) (x : ℝ) : ℝ :=
  if x = Real.pi then f (Fin.last m) ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩
  else ∑ i : Fin (m + 1), if h : x ∈ Set.Ico (P.node i.castSucc) (P.node i.succ)
    then f i ⟨x, Set.Ico_subset_Icc_self h⟩ else 0
private theorem piecewiseRightContEval_eq_of_mem_Ico
    (f : ∀ i : Fin (m + 1), C(P.closedSubinterval i, ℝ))
    {i : Fin (m + 1)} {x : ℝ} (hx : x ∈ Set.Ico (P.node i.castSucc) (P.node i.succ)) :
    piecewiseRightContEval P f x = f i ⟨x, Set.Ico_subset_Icc_self hx⟩ := by
  have hne : x ≠ Real.pi := (hx.2.trans_le (P.node_le_pi i.succ)).ne
  rw [piecewiseRightContEval, ite_eq_right_iff.2 fun h ↦ absurd h hne, Finset.sum_eq_single i]
  · simp [hx]
  · intro k _ hki; simp [(P.pairwise_disjoint_Ico hki).notMem_of_mem_right hx]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))
private theorem piecewiseRightContEval_pi (f : ∀ i : Fin (m + 1), C(P.closedSubinterval i, ℝ)) :
    piecewiseRightContEval P f Real.pi =
      f (Fin.last m) ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ := by simp [piecewiseRightContEval]
private theorem piecewiseRightContEval_eq_zero_of_notMem
    (f : ∀ i : Fin (m + 1), C(P.closedSubinterval i, ℝ)) {x : ℝ} (hx : x ∉ Set.Icc 0 Real.pi) :
    piecewiseRightContEval P f x = 0 := by
  have hne : x ≠ Real.pi := fun h ↦ hx (by rw [h]; exact Set.right_mem_Icc.2 Real.pi_pos.le)
  rw [piecewiseRightContEval, ite_eq_right_iff.2 fun h ↦ absurd h hne]
  exact Finset.sum_eq_zero fun i _ ↦ dite_eq_right_iff.2 fun hi ↦
    False.elim (hx (P.closedSubinterval_subset_Icc i (Set.Ico_subset_Icc_self hi)))
private theorem piecewiseRightContEval_add
    (f g : ∀ i : Fin (m + 1), C(P.closedSubinterval i, ℝ)) (x : ℝ) :
    piecewiseRightContEval P (fun i ↦ f i + g i) x =
      piecewiseRightContEval P f x + piecewiseRightContEval P g x := by
  dsimp only [piecewiseRightContEval]; split_ifs
  · simp
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
private theorem piecewiseRightContEval_smul
    (c : ℝ) (f : ∀ i : Fin (m + 1), C(P.closedSubinterval i, ℝ)) (x : ℝ) :
    piecewiseRightContEval P (fun i ↦ c • f i) x = c * piecewiseRightContEval P f x := by
  dsimp only [piecewiseRightContEval]; split_ifs
  · simp
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
/-- Global right-continuous value representative on `[0, π]` (equal to `0` outside `[0, π]`). -/
@[expose] def piecewiseEvalVal (u : PiecewiseH2 P) (x : ℝ) : ℝ :=
  piecewiseRightContEval P (fun i ↦ repValL P i u) x
/-- Global right-continuous first-derivative representative on `[0, π]` (equal to `0` outside
`[0, π]`). -/
@[expose] def piecewiseEvalDeriv1 (u : PiecewiseH2 P) (x : ℝ) : ℝ :=
  piecewiseRightContEval P (fun i ↦ repDeriv1L P i u) x

theorem piecewiseEvalVal_eq_of_mem_Ico (u : PiecewiseH2 P) {i : Fin (m + 1)} {x : ℝ}
    (hx : x ∈ Set.Ico (P.node i.castSucc) (P.node i.succ)) :
    piecewiseEvalVal P u x = repValL P i u ⟨x, Set.Ico_subset_Icc_self hx⟩ :=
  piecewiseRightContEval_eq_of_mem_Ico P _ hx
theorem piecewiseEvalDeriv1_eq_of_mem_Ico (u : PiecewiseH2 P) {i : Fin (m + 1)} {x : ℝ}
    (hx : x ∈ Set.Ico (P.node i.castSucc) (P.node i.succ)) :
    piecewiseEvalDeriv1 P u x = repDeriv1L P i u ⟨x, Set.Ico_subset_Icc_self hx⟩ :=
  piecewiseRightContEval_eq_of_mem_Ico P _ hx
@[simp] theorem piecewiseEvalVal_zero_point (u : PiecewiseH2 P) :
    piecewiseEvalVal P u 0 = leftZeroValL P u :=
  (piecewiseEvalVal_eq_of_mem_Ico P u ⟨by simp [P.node_zero],
    by simpa [P.node_zero] using P.node_lt_succ 0⟩).trans rfl
@[simp] theorem piecewiseEvalVal_pi (u : PiecewiseH2 P) :
    piecewiseEvalVal P u Real.pi = rightPiValL P u := piecewiseRightContEval_pi P _
@[simp] theorem piecewiseEvalDeriv1_pi (u : PiecewiseH2 P) :
    piecewiseEvalDeriv1 P u Real.pi =
      repDeriv1L P (Fin.last m) u ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ :=
  piecewiseRightContEval_pi P _
theorem piecewiseEvalVal_eq_zero_of_notMem (u : PiecewiseH2 P) {x : ℝ}
    (hx : x ∉ Set.Icc 0 Real.pi) : piecewiseEvalVal P u x = 0 :=
  piecewiseRightContEval_eq_zero_of_notMem P _ hx
theorem piecewiseEvalDeriv1_eq_zero_of_notMem (u : PiecewiseH2 P) {x : ℝ}
    (hx : x ∉ Set.Icc 0 Real.pi) : piecewiseEvalDeriv1 P u x = 0 :=
  piecewiseRightContEval_eq_zero_of_notMem P _ hx
@[simp] theorem piecewiseEvalVal_zero (x : ℝ) : piecewiseEvalVal P 0 x = 0 := by
  simpa [piecewiseEvalVal] using piecewiseRightContEval_smul P 0 (fun i ↦ repValL P i 0) x
@[simp] theorem piecewiseEvalVal_add (u v : PiecewiseH2 P) (x : ℝ) :
    piecewiseEvalVal P (u + v) x = piecewiseEvalVal P u x + piecewiseEvalVal P v x := by
  simpa [piecewiseEvalVal, map_add] using piecewiseRightContEval_add P (fun i ↦ repValL P i u)
    (fun i ↦ repValL P i v) x
@[simp] theorem piecewiseEvalVal_smul (c : ℝ) (u : PiecewiseH2 P) (x : ℝ) :
    piecewiseEvalVal P (c • u) x = c * piecewiseEvalVal P u x := by
  simpa [piecewiseEvalVal, map_smul] using piecewiseRightContEval_smul P c (fun i ↦ repValL P i u) x
@[simp] theorem piecewiseEvalDeriv1_zero (x : ℝ) : piecewiseEvalDeriv1 P 0 x = 0 := by
  simpa [piecewiseEvalDeriv1] using piecewiseRightContEval_smul P 0 (fun i ↦ repDeriv1L P i 0) x
@[simp] theorem piecewiseEvalDeriv1_add (u v : PiecewiseH2 P) (x : ℝ) :
    piecewiseEvalDeriv1 P (u + v) x = piecewiseEvalDeriv1 P u x + piecewiseEvalDeriv1 P v x := by
  simpa [piecewiseEvalDeriv1, map_add] using piecewiseRightContEval_add P
    (fun i ↦ repDeriv1L P i u) (fun i ↦ repDeriv1L P i v) x
@[simp] theorem piecewiseEvalDeriv1_smul (c : ℝ) (u : PiecewiseH2 P) (x : ℝ) :
    piecewiseEvalDeriv1 P (c • u) x = c * piecewiseEvalDeriv1 P u x := by
  simpa [piecewiseEvalDeriv1, map_smul] using
    piecewiseRightContEval_smul P c (fun i ↦ repDeriv1L P i u) x
/-- Every value of `piecewiseEvalDeriv1 P u` on `[0, π]` comes from some subinterval
representative `repDeriv1L P i u`. -/
theorem exists_repDeriv1L_eq_piecewiseEvalDeriv1 (u : PiecewiseH2 P) {x : ℝ}
    (hx : x ∈ Set.Icc 0 Real.pi) :
    ∃ (i : Fin (m + 1)) (t : P.closedSubinterval i),
      t.1 = x ∧ piecewiseEvalDeriv1 P u x = repDeriv1L P i u t := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact ⟨Fin.last m, ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩, rfl, piecewiseEvalDeriv1_pi P u⟩
  · obtain ⟨i, hi, -⟩ := P.existsUnique_Ico_subinterval ⟨hx.1, hlt⟩
    exact ⟨i, ⟨x, Set.Ico_subset_Icc_self hi⟩, rfl, piecewiseEvalDeriv1_eq_of_mem_Ico P u hi⟩

theorem bddAbove_abs_piecewiseEvalDeriv1 (u : PiecewiseH2 P) :
    BddAbove (Set.range fun x : Set.Icc (0 : ℝ) Real.pi ↦ |piecewiseEvalDeriv1 P u x|) := by
  refine ⟨⨆ i : Fin (m + 1), ‖repDeriv1L P i u‖, ?_⟩; rintro _ ⟨x, rfl⟩
  obtain ⟨i, t, -, hxt⟩ := exists_repDeriv1L_eq_piecewiseEvalDeriv1 P u x.2
  dsimp only; rw [hxt]; exact ((repDeriv1L P i u).norm_coe_le_norm t).trans
    (le_ciSup (f := fun j ↦ ‖repDeriv1L P j u‖) (Set.Finite.bddAbove (Set.finite_range _)) i)

theorem abs_piecewiseEvalDeriv1_le_iSup (u : PiecewiseH2 P) (x : Set.Icc (0 : ℝ) Real.pi) :
    |piecewiseEvalDeriv1 P u x| ≤ ⨆ y : Set.Icc (0 : ℝ) Real.pi, |piecewiseEvalDeriv1 P u y| :=
  le_ciSup (bddAbove_abs_piecewiseEvalDeriv1 P u) x
/-- The supremum of `|u'|` on `[0, π]` equals the maximum of the subinterval suprema
`‖repDeriv1L P i u‖`. -/
theorem iSup_abs_piecewiseEvalDeriv1_eq (u : PiecewiseH2 P) :
    (⨆ x : Set.Icc (0 : ℝ) Real.pi, |piecewiseEvalDeriv1 P u x|) =
      ⨆ i : Fin (m + 1), ‖repDeriv1L P i u‖ := by
  have : Nonempty (Set.Icc (0 : ℝ) Real.pi) := ⟨⟨0, Set.left_mem_Icc.2 Real.pi_pos.le⟩⟩
  refine le_antisymm (ciSup_le fun x ↦ ?_) (ciSup_le fun i ↦ ?_)
  · obtain ⟨i, t, -, hxt⟩ := exists_repDeriv1L_eq_piecewiseEvalDeriv1 P u x.2
    rw [hxt]; exact ((repDeriv1L P i u).norm_coe_le_norm t).trans
      (le_ciSup (f := fun j ↦ ‖repDeriv1L P j u‖) (Set.Finite.bddAbove (Set.finite_range _)) i)
  · have hnonneg : 0 ≤ ⨆ x : Set.Icc (0 : ℝ) Real.pi, |piecewiseEvalDeriv1 P u x| :=
      (abs_nonneg _).trans
        (abs_piecewiseEvalDeriv1_le_iSup P u ⟨0, Set.left_mem_Icc.2 Real.pi_pos.le⟩)
    refine (ContinuousMap.norm_le _ hnonneg).2 fun t ↦ ?_
    rcases lt_or_eq_of_le t.2.2 with hlt | hright
    · rw [Real.norm_eq_abs, ← piecewiseEvalDeriv1_eq_of_mem_Ico P u ⟨t.2.1, hlt⟩]
      exact abs_piecewiseEvalDeriv1_le_iSup P u ⟨t.1, P.closedSubinterval_subset_Icc i t.2⟩
    · let seq : ℕ → P.closedSubinterval i := fun n ↦
        ⟨P.node i.succ - P.subintervalLength i / ((n : ℝ) + 2), by
          have hd0 : 0 < P.subintervalLength i / ((n : ℝ) + 2) :=
            div_pos (P.subintervalLength_pos i) (by positivity)
          have hd1 : P.subintervalLength i / ((n : ℝ) + 2) < P.subintervalLength i :=
            div_lt_self (P.subintervalLength_pos i) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          rw [CrackPartition.subintervalLength_def] at hd0 hd1 ⊢; exact ⟨by linarith, by linarith⟩⟩
      have hseq_lt : ∀ n : ℕ, (seq n).1 < P.node i.succ := fun n ↦ by
        have hd0 : 0 < P.subintervalLength i / ((n : ℝ) + 2) :=
          div_pos (P.subintervalLength_pos i) (by positivity)
        dsimp [seq]; linarith
      have hseq_tend : Tendsto seq atTop (𝓝 t) := by
        rw [tendsto_subtype_rng]
        have h0 : Tendsto (fun n : ℕ ↦ P.subintervalLength i / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [hright] using tendsto_const_nhds.sub h0
      refine le_of_tendsto_of_tendsto (((repDeriv1L P i u).continuous.abs.tendsto t).comp hseq_tend)
        tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [← piecewiseEvalDeriv1_eq_of_mem_Ico P u ⟨(seq n).2.1, hseq_lt n⟩]
      exact abs_piecewiseEvalDeriv1_le_iSup P u
        ⟨(seq n).1, P.closedSubinterval_subset_Icc i (seq n).2⟩
end PiecewiseH2Ops
/-! ### Section 4: Closed Subspace `V` and Inner Product Space `VSpace` -/
section VSubmodule
variable {m : ℕ} (P : CrackPartition m)
/-- Closed subspace `V = {u ∈ X : u(0) = u(π) = 0, J[u](xⱼ) = 0}` of `PiecewiseH2 P`. -/
@[expose] def vSubmodule : Submodule ℝ (PiecewiseH2 P) :=
  LinearMap.ker (boundaryJumpTraceL P : PiecewiseH2 P →ₗ[ℝ] (ℝ × ℝ) × (Fin m → ℝ))
theorem vSubmodule_def :
    vSubmodule P =
      LinearMap.ker (boundaryJumpTraceL P : PiecewiseH2 P →ₗ[ℝ] (ℝ × ℝ) × (Fin m → ℝ)) := rfl
@[simp] theorem mem_vSubmodule_iff (u : PiecewiseH2 P) :
    u ∈ vSubmodule P ↔
      leftZeroValL P u = 0 ∧ rightPiValL P u = 0 ∧ ∀ j : Fin m, jumpValL P j u = 0 := by
  rw [vSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, boundaryJumpTraceL_apply]
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.zero_apply, and_assoc]
/-- `vSubmodule P` is a closed subspace of `PiecewiseH2 P`. -/
theorem isClosed_vSubmodule : IsClosed (vSubmodule P : Set (PiecewiseH2 P)) :=
  isClosed_singleton.preimage (boundaryJumpTraceL P).continuous
/-- Completeness of the closed cracked-beam subspace `vSubmodule P`. -/
instance instCompleteSpaceVSubmodule : CompleteSpace (vSubmodule P) :=
  (isClosed_vSubmodule P).completeSpace_coe
/-- When `u ∈ vSubmodule P`, `piecewiseEvalVal P u` agrees with `repValL P i u` on every closed
subinterval `P.closedSubinterval i` (including right endpoints). -/
theorem piecewiseEvalVal_eq_repValL_of_mem_vSubmodule {u : PiecewiseH2 P}
    (hu : u ∈ vSubmodule P) (i : Fin (m + 1)) {x : ℝ} (hx : x ∈ P.closedSubinterval i) :
    piecewiseEvalVal P u x = repValL P i u ⟨x, hx⟩ := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact piecewiseEvalVal_eq_of_mem_Ico P u ⟨hx.1, hlt⟩
  · by_cases hi : i = Fin.last m
    · subst hi; have hpi : P.node (Fin.last m).succ = Real.pi := by rw [Fin.succ_last, P.node_last]
      calc piecewiseEvalVal P u (P.node (Fin.last m).succ)
          = piecewiseEvalVal P u Real.pi := by rw [hpi]
        _ = repValL P (Fin.last m) u ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ :=
          piecewiseEvalVal_pi P u
        _ = repValL P (Fin.last m) u ⟨P.node (Fin.last m).succ, hx⟩ :=
          congrArg (repValL P (Fin.last m) u) (Subtype.ext hpi.symm)
    · obtain ⟨j, rfl⟩ : ∃ j : Fin m, j.castSucc = i :=
        ⟨⟨i.val, Nat.lt_of_le_of_ne (Fin.is_le i) (Fin.val_ne_of_ne hi)⟩, Fin.ext rfl⟩
      have hcp : P.node j.castSucc.succ = P.crackPoint j := by rw [Fin.succ_castSucc]; rfl
      have hxIco : P.node j.castSucc.succ ∈
          Set.Ico (P.node j.succ.castSucc) (P.node j.succ.succ) := by
        rw [hcp]
        exact ⟨le_rfl, by simpa [CrackPartition.crackPoint_def] using P.node_lt_succ j.succ⟩
      have hj := ((mem_vSubmodule_iff P u).1 hu).2.2 j
      rw [jumpValL_apply, sub_eq_zero] at hj
      calc piecewiseEvalVal P u (P.node j.castSucc.succ)
          = repValL P j.succ u ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ := by
            rw [piecewiseEvalVal_eq_of_mem_Ico P u hxIco]
            exact congrArg (repValL P j.succ u) (Subtype.ext hcp)
        _ = repValL P j.castSucc u
              ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ := hj
        _ = repValL P j.castSucc u ⟨P.node j.castSucc.succ, hx⟩ :=
          congrArg (repValL P j.castSucc u) (Subtype.ext hcp.symm)
/-- When `u ∈ vSubmodule P`, `piecewiseEvalVal P u` is continuous on `[0, π]`. -/
theorem continuousOn_piecewiseEvalVal_of_mem_vSubmodule {u : PiecewiseH2 P}
    (hu : u ∈ vSubmodule P) : ContinuousOn (piecewiseEvalVal P u) (Set.Icc 0 Real.pi) := by
  rw [← P.iUnion_closedSubinterval_eq_Icc]
  refine (locallyFinite_of_finite P.closedSubinterval).continuousOn_iUnion
    (fun _ ↦ isClosed_Icc) fun i ↦ ?_
  exact (((repValL P i u).continuous.comp continuous_projIcc).continuousOn).congr fun x hx ↦
    (piecewiseEvalVal_eq_repValL_of_mem_vSubmodule P hu i hx).trans
      (congrArg (repValL P i u) (projIcc_of_mem (P.node_lt_succ i).le hx).symm)
/-- The boundary and jump trace map `boundaryJumpTraceL P` is surjective onto
`(ℝ × ℝ) × (Fin m → ℝ)`. -/
theorem boundaryJumpTraceL_surjective : Function.Surjective (boundaryJumpTraceL P) := by
  rintro ⟨⟨a₀, aπ⟩, d⟩
  let valLeft : Fin (m + 1) → ℝ := fun i ↦
    a₀ + ∑ j : Fin m, if (j : ℕ) < (i : ℕ) then d j else 0
  have hvalLeft_step : ∀ j : Fin m, valLeft j.succ - valLeft j.castSucc = d j := fun j ↦ by
    dsimp [valLeft]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
      · simp [lt_trans hlt (Nat.lt_succ_self _), hlt]
      · simp [not_le.2 hgt, hgt.not_gt]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  let coeffSlope : Fin (m + 1) → ℝ := fun i ↦
    if i = Fin.last m then (aπ - valLeft (Fin.last m)) / P.subintervalLength (Fin.last m) else 0
  let coeffConst : Fin (m + 1) → ℝ := fun i ↦ valLeft i - coeffSlope i * P.node i.castSucc
  let pieceFn : Fin (m + 1) → ℝ → ℝ := fun i x ↦ coeffConst i + coeffSlope i * x
  have hpieceFn_cont : ∀ i : Fin (m + 1), ContDiffOn ℝ 2 (pieceFn i) (P.closedSubinterval i) :=
    fun i ↦ (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  let u : PiecewiseH2 P := WithLp.toLp 2 fun i ↦ SubintervalH2.ofContDiffOn P i (hpieceFn_cont i)
  have hrep : ∀ (i : Fin (m + 1)) (t : P.closedSubinterval i),
      repValL P i u t = pieceFn i t.1 := fun i t ↦ by
    rw [repValL_eq_intervalRepresentativeL]
    exact congrArg (fun φ : C(P.closedSubinterval i, ℝ) ↦ φ t)
      (SubintervalH2.intervalRep_ofContDiffOn P i (hpieceFn_cont i))
  refine ⟨u, ?_⟩; dsimp only [boundaryJumpTraceL_apply]
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun j ↦ ?_)
  · rw [leftZeroValL_apply, hrep 0]; simp [pieceFn, coeffConst, P.node_zero, valLeft]
  · rw [rightPiValL_apply, hrep (Fin.last m)]
    dsimp [pieceFn, coeffConst, coeffSlope]; simp only [↓reduceIte]
    have hL : P.subintervalLength (Fin.last m) ≠ 0 := (P.subintervalLength_pos (Fin.last m)).ne'
    have hlen : Real.pi - P.node (Fin.last m).castSucc = P.subintervalLength (Fin.last m) := by
      rw [CrackPartition.subintervalLength_def, Fin.succ_last, P.node_last]
    calc valLeft (Fin.last m) - (aπ - valLeft (Fin.last m)) / P.subintervalLength (Fin.last m) *
          P.node (Fin.last m).castSucc +
          (aπ - valLeft (Fin.last m)) / P.subintervalLength (Fin.last m) * Real.pi
        = valLeft (Fin.last m) + (aπ - valLeft (Fin.last m)) / P.subintervalLength (Fin.last m) *
            (Real.pi - P.node (Fin.last m).castSucc) := by ring
      _ = aπ := by rw [hlen, div_mul_cancel₀ _ hL]; ring
  · dsimp only; rw [jumpValL_apply, hrep j.succ, hrep j.castSucc]
    have hj_ne : j.castSucc ≠ Fin.last m := fun h ↦ by
      have hval := congrArg Fin.val h; simp [Fin.val_castSucc, Fin.val_last] at hval; omega
    have hright : pieceFn j.succ (P.crackPoint j) = valLeft j.succ := by
      dsimp [pieceFn, coeffConst]; rw [CrackPartition.crackPoint_def, Fin.succ_castSucc]; ring
    have hleft : pieceFn j.castSucc (P.crackPoint j) = valLeft j.castSucc := by
      dsimp [pieceFn, coeffConst, coeffSlope]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hj_ne]; ring
    rw [hright, hleft, hvalLeft_step j]
/-- The closed subspace `vSubmodule P` has codimension `m + 2` in `PiecewiseH2 P`. -/
theorem finrank_quotient_vSubmodule :
    Module.finrank ℝ (PiecewiseH2 P ⧸ vSubmodule P) = m + 2 := by
  have heq : (PiecewiseH2 P ⧸ vSubmodule P) ≃ₗ[ℝ] (ℝ × ℝ) × (Fin m → ℝ) :=
    LinearMap.quotKerEquivOfSurjective
      (boundaryJumpTraceL P : PiecewiseH2 P →ₗ[ℝ] (ℝ × ℝ) × (Fin m → ℝ))
      (boundaryJumpTraceL_surjective P)
  rw [heq.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun]; omega
end VSubmodule

/-- The cracked Sobolev energy space `V = {u ∈ X : u(0) = u(π) = 0, J[u](xⱼ) = 0}` equipped with
the inner product `((u, v))_V = ⟪u'', v''⟫_H + ∑ j, J[u'](xⱼ) J[v'](xⱼ)`. -/
@[ext]
structure VSpace {m : ℕ} (P : CrackPartition m) where
  /-- Underlying element of the closed subspace `vSubmodule P`. -/
  toSubmodule : vSubmodule P
namespace VSpace
section Algebraic
variable {m : ℕ} {P : CrackPartition m}
/-- Underlying element of `PiecewiseH2 P`. -/
@[expose] def toPiecewiseH2 (u : VSpace P) : PiecewiseH2 P := u.toSubmodule.1
theorem toPiecewiseH2_def (u : VSpace P) : u.toPiecewiseH2 = u.toSubmodule.1 := rfl
theorem mem_vSubmodule (u : VSpace P) : u.toPiecewiseH2 ∈ vSubmodule P := u.toSubmodule.2
theorem toPiecewiseH2_injective : Function.Injective (toPiecewiseH2 (P := P)) :=
  fun _ _ h ↦ VSpace.ext (Subtype.ext h)
/-- Additive commutative group structure on `VSpace P`. -/
instance instAddCommGroup : AddCommGroup (VSpace P) where
  zero := ⟨0⟩; add u v := ⟨u.toSubmodule + v.toSubmodule⟩; neg u := ⟨-u.toSubmodule⟩
  sub u v := ⟨u.toSubmodule - v.toSubmodule⟩
  nsmul n u := ⟨n • u.toSubmodule⟩; zsmul z u := ⟨z • u.toSubmodule⟩
  add_assoc _ _ _ := VSpace.ext (add_assoc _ _ _)
  zero_add _ := VSpace.ext (zero_add _); add_zero _ := VSpace.ext (add_zero _)
  nsmul_zero u := VSpace.ext (zero_nsmul u.toSubmodule)
  nsmul_succ n u := VSpace.ext (succ_nsmul u.toSubmodule n)
  zsmul_zero' u := VSpace.ext (zero_zsmul u.toSubmodule)
  zsmul_succ' n u := VSpace.ext (by
    change (n.succ : ℤ) • u.toSubmodule = (n : ℤ) • u.toSubmodule + u.toSubmodule
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n u := VSpace.ext (by
    change Int.negSucc n • u.toSubmodule = -((n.succ : ℤ) • u.toSubmodule)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel _ := VSpace.ext (neg_add_cancel _)
  add_comm _ _ := VSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := VSpace.ext (sub_eq_add_neg _ _)
/-- Real vector space structure on `VSpace P`. -/
instance instModuleReal : Module ℝ (VSpace P) where
  smul c u := ⟨c • u.toSubmodule⟩; one_smul u := VSpace.ext (one_smul ℝ u.toSubmodule)
  mul_smul c d u := VSpace.ext (mul_smul c d u.toSubmodule); smul_zero c := VSpace.ext (smul_zero c)
  smul_add c u v := VSpace.ext (smul_add c u.toSubmodule v.toSubmodule)
  add_smul c d u := VSpace.ext (add_smul c d u.toSubmodule)
  zero_smul u := VSpace.ext (zero_smul ℝ u.toSubmodule)
@[simp] theorem toSubmodule_zero : (0 : VSpace P).toSubmodule = 0 := rfl
@[simp] theorem toSubmodule_add (u v : VSpace P) :
    (u + v).toSubmodule = u.toSubmodule + v.toSubmodule := rfl
@[simp] theorem toSubmodule_neg (u : VSpace P) : (-u).toSubmodule = -u.toSubmodule := rfl
@[simp] theorem toSubmodule_sub (u v : VSpace P) :
    (u - v).toSubmodule = u.toSubmodule - v.toSubmodule := rfl
@[simp] theorem toSubmodule_smul (c : ℝ) (u : VSpace P) :
    (c • u).toSubmodule = c • u.toSubmodule := rfl
@[simp] theorem toPiecewiseH2_zero : (0 : VSpace P).toPiecewiseH2 = 0 := rfl
@[simp] theorem toPiecewiseH2_add (u v : VSpace P) :
    (u + v).toPiecewiseH2 = u.toPiecewiseH2 + v.toPiecewiseH2 := rfl
@[simp] theorem toPiecewiseH2_neg (u : VSpace P) : (-u).toPiecewiseH2 = -u.toPiecewiseH2 := rfl
@[simp] theorem toPiecewiseH2_sub (u v : VSpace P) :
    (u - v).toPiecewiseH2 = u.toPiecewiseH2 - v.toPiecewiseH2 := rfl
@[simp] theorem toPiecewiseH2_smul (c : ℝ) (u : VSpace P) :
    (c • u).toPiecewiseH2 = c • u.toPiecewiseH2 := rfl
/-- Canonical `ℝ`-linear equivalence `VSpace P ≃ₗ[ℝ] vSubmodule P`. -/
@[expose] def toSubmoduleLinearEquiv : VSpace P ≃ₗ[ℝ] vSubmodule P where
  toFun u := u.toSubmodule; invFun w := ⟨w⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem toSubmoduleLinearEquiv_apply (u : VSpace P) :
    toSubmoduleLinearEquiv u = u.toSubmodule := rfl
@[simp] theorem toSubmoduleLinearEquiv_symm_apply (w : vSubmodule P) :
    toSubmoduleLinearEquiv.symm w = ⟨w⟩ := rfl
/-- `HSpace P` value family of `u : VSpace P`. -/
@[expose] def valH (u : VSpace P) : HSpace P := Papers.arxiv_2110_06406.valH P u.toPiecewiseH2
/-- `HSpace P` first-derivative family of `u : VSpace P`. -/
@[expose] def deriv1H (u : VSpace P) : HSpace P :=
  Papers.arxiv_2110_06406.deriv1H P u.toPiecewiseH2
/-- `HSpace P` second-derivative family of `u : VSpace P`. -/
@[expose] def deriv2H (u : VSpace P) : HSpace P :=
  Papers.arxiv_2110_06406.deriv2H P u.toPiecewiseH2
/-- Jump of the first derivative at the `j`-th crack point `J[u'](xⱼ)`. -/
@[expose] def jumpDeriv1 (u : VSpace P) (j : Fin m) : ℝ := jumpDeriv1L P j u.toPiecewiseH2
/-- Global continuous value representative on `[0, π]` (equal to `0` outside `[0, π]`). -/
@[expose] def evalVal (u : VSpace P) (x : ℝ) : ℝ := piecewiseEvalVal P u.toPiecewiseH2 x
/-- Global right-continuous first-derivative representative on `[0, π]` (equal to `0` outside
`[0, π]`). -/
@[expose] def evalDeriv1 (u : VSpace P) (x : ℝ) : ℝ := piecewiseEvalDeriv1 P u.toPiecewiseH2 x
theorem valH_def (u : VSpace P) : u.valH = Papers.arxiv_2110_06406.valH P u.toPiecewiseH2 := rfl
theorem deriv1H_def (u : VSpace P) :
    u.deriv1H = Papers.arxiv_2110_06406.deriv1H P u.toPiecewiseH2 := rfl
theorem deriv2H_def (u : VSpace P) :
    u.deriv2H = Papers.arxiv_2110_06406.deriv2H P u.toPiecewiseH2 := rfl
theorem jumpDeriv1_def (u : VSpace P) (j : Fin m) :
    u.jumpDeriv1 j = jumpDeriv1L P j u.toPiecewiseH2 := rfl
theorem evalVal_def (u : VSpace P) (x : ℝ) :
    u.evalVal x = piecewiseEvalVal P u.toPiecewiseH2 x := rfl
theorem evalDeriv1_def (u : VSpace P) (x : ℝ) :
    u.evalDeriv1 x = piecewiseEvalDeriv1 P u.toPiecewiseH2 x := rfl
@[simp] theorem valH_zero : (0 : VSpace P).valH = 0 := by simp [valH_def]
@[simp] theorem valH_add (u v : VSpace P) : (u + v).valH = u.valH + v.valH := by simp [valH_def]
@[simp] theorem valH_neg (u : VSpace P) : (-u).valH = -u.valH := by simp [valH_def]
@[simp] theorem valH_sub (u v : VSpace P) : (u - v).valH = u.valH - v.valH := by simp [valH_def]
@[simp] theorem valH_smul (c : ℝ) (u : VSpace P) : (c • u).valH = c • u.valH := by simp [valH_def]
@[simp] theorem deriv1H_zero : (0 : VSpace P).deriv1H = 0 := by simp [deriv1H_def]
@[simp] theorem deriv1H_add (u v : VSpace P) : (u + v).deriv1H = u.deriv1H + v.deriv1H := by
  simp [deriv1H_def]
@[simp] theorem deriv1H_neg (u : VSpace P) : (-u).deriv1H = -u.deriv1H := by simp [deriv1H_def]
@[simp] theorem deriv1H_sub (u v : VSpace P) : (u - v).deriv1H = u.deriv1H - v.deriv1H := by
  simp [deriv1H_def]
@[simp] theorem deriv1H_smul (c : ℝ) (u : VSpace P) : (c • u).deriv1H = c • u.deriv1H := by
  simp [deriv1H_def]
@[simp] theorem deriv2H_zero : (0 : VSpace P).deriv2H = 0 := by simp [deriv2H_def]
@[simp] theorem deriv2H_add (u v : VSpace P) : (u + v).deriv2H = u.deriv2H + v.deriv2H := by
  simp [deriv2H_def]
@[simp] theorem deriv2H_neg (u : VSpace P) : (-u).deriv2H = -u.deriv2H := by simp [deriv2H_def]
@[simp] theorem deriv2H_sub (u v : VSpace P) : (u - v).deriv2H = u.deriv2H - v.deriv2H := by
  simp [deriv2H_def]
@[simp] theorem deriv2H_smul (c : ℝ) (u : VSpace P) : (c • u).deriv2H = c • u.deriv2H := by
  simp [deriv2H_def]
@[simp] theorem jumpDeriv1_zero (j : Fin m) : (0 : VSpace P).jumpDeriv1 j = 0 := by
  simp [jumpDeriv1_def]
@[simp] theorem jumpDeriv1_add (u v : VSpace P) (j : Fin m) :
    (u + v).jumpDeriv1 j = u.jumpDeriv1 j + v.jumpDeriv1 j := by simp [jumpDeriv1_def]; ring
@[simp] theorem jumpDeriv1_neg (u : VSpace P) (j : Fin m) :
    (-u).jumpDeriv1 j = -u.jumpDeriv1 j := by simp [jumpDeriv1_def]; ring
@[simp] theorem jumpDeriv1_sub (u v : VSpace P) (j : Fin m) :
    (u - v).jumpDeriv1 j = u.jumpDeriv1 j - v.jumpDeriv1 j := by simp [jumpDeriv1_def]; ring
@[simp] theorem jumpDeriv1_smul (c : ℝ) (u : VSpace P) (j : Fin m) :
    (c • u).jumpDeriv1 j = c * u.jumpDeriv1 j := by simp [jumpDeriv1_def]
@[simp] theorem evalVal_zero (x : ℝ) : (0 : VSpace P).evalVal x = 0 := by simp [evalVal_def]
@[simp] theorem evalVal_add (u v : VSpace P) (x : ℝ) :
    (u + v).evalVal x = u.evalVal x + v.evalVal x := by simp [evalVal_def]
@[simp] theorem evalVal_smul (c : ℝ) (u : VSpace P) (x : ℝ) :
    (c • u).evalVal x = c * u.evalVal x := by simp [evalVal_def]
@[simp] theorem evalDeriv1_zero (x : ℝ) : (0 : VSpace P).evalDeriv1 x = 0 := by
  simp [evalDeriv1_def]
@[simp] theorem evalDeriv1_add (u v : VSpace P) (x : ℝ) :
    (u + v).evalDeriv1 x = u.evalDeriv1 x + v.evalDeriv1 x := by simp [evalDeriv1_def]
@[simp] theorem evalDeriv1_smul (c : ℝ) (u : VSpace P) (x : ℝ) :
    (c • u).evalDeriv1 x = c * u.evalDeriv1 x := by simp [evalDeriv1_def]
theorem leftZeroVal_eq_zero (u : VSpace P) : leftZeroValL P u.toPiecewiseH2 = 0 :=
  ((mem_vSubmodule_iff P u.toPiecewiseH2).1 u.mem_vSubmodule).1
theorem rightPiVal_eq_zero (u : VSpace P) : rightPiValL P u.toPiecewiseH2 = 0 :=
  ((mem_vSubmodule_iff P u.toPiecewiseH2).1 u.mem_vSubmodule).2.1
theorem jumpVal_eq_zero (u : VSpace P) (j : Fin m) : jumpValL P j u.toPiecewiseH2 = 0 :=
  ((mem_vSubmodule_iff P u.toPiecewiseH2).1 u.mem_vSubmodule).2.2 j
@[simp] theorem evalVal_zero_point (u : VSpace P) : u.evalVal 0 = 0 := by
  rw [evalVal_def, piecewiseEvalVal_zero_point, leftZeroVal_eq_zero]
@[simp] theorem evalVal_pi (u : VSpace P) : u.evalVal Real.pi = 0 := by
  rw [evalVal_def, piecewiseEvalVal_pi, rightPiVal_eq_zero]
theorem evalVal_eq_repValL (u : VSpace P) (i : Fin (m + 1)) {x : ℝ}
    (hx : x ∈ P.closedSubinterval i) :
    u.evalVal x = repValL P i u.toPiecewiseH2 ⟨x, hx⟩ :=
  piecewiseEvalVal_eq_repValL_of_mem_vSubmodule P u.mem_vSubmodule i hx
theorem continuousOn_evalVal (u : VSpace P) : ContinuousOn u.evalVal (Set.Icc 0 Real.pi) :=
  continuousOn_piecewiseEvalVal_of_mem_vSubmodule P u.mem_vSubmodule
private theorem fin_sum_sub_succ_castSucc (n : ℕ) (g : Fin (n + 2) → ℝ) :
    ∑ i : Fin (n + 1), (g i.succ - g i.castSucc) = g (Fin.last (n + 1)) - g 0 := by
  have h1 := Fin.sum_univ_succ g; have h2 := Fin.sum_univ_castSucc g
  rw [Finset.sum_sub_distrib]; linarith
private theorem w1p_intervalRep_sub_of_grad_ae_const {a b : ℝ} (hab : a < b)
    (w : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) {c : ℝ}
    (hgrad : (TauCeti.W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] fun _ ↦ c)
    (s t : Set.Icc a b) (hst : s.1 ≤ t.1) :
    TauCeti.W1p.intervalRepresentativeL (p := 2) hab w t -
      TauCeti.W1p.intervalRepresentativeL (p := 2) hab w s = c * (t.1 - s.1) := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2) hab w s t
  have hae : ∀ᵐ r ∂volume, r ∈ Set.uIoc s.1 t.1 → TauCeti.W1p.gradient w r = c := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hgrad, volume.ae_ne t.1]
      with r hr hne hru
    rw [Set.uIoc_of_le hst] at hru
    exact hr ⟨s.2.1.trans_lt hru.1, (lt_of_le_of_ne hru.2 hne).trans_le t.2.2⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm] at hftc
  exact hftc.symm

/-- **Positive-definiteness of the cracked-beam inner product on `VSpace P`**:
if `u'' = 0` in `H` and `J[u'](xⱼ) = 0` for all `j`, then `u = 0`. -/
theorem eq_zero_of_deriv2H_eq_zero_of_jumpDeriv1_eq_zero (u : VSpace P)
    (h2 : Papers.arxiv_2110_06406.deriv2H P u.toPiecewiseH2 = 0)
    (hJ : ∀ j : Fin m, jumpDeriv1L P j u.toPiecewiseH2 = 0) : u = 0 := by
  have hconst_rep1 : ∀ (i : Fin (m + 1)) (t : P.closedSubinterval i),
      repDeriv1L P i u.toPiecewiseH2 t =
        repDeriv1L P i u.toPiecewiseH2 ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ := by
    intro i t
    have hdi : (u.toPiecewiseH2 i).deriv2 = 0 := by
      simpa only [deriv2H_apply, PiLp.zero_apply] using congrArg (fun z ↦ z i) h2
    have hgrad_ae : (TauCeti.W1p.gradient
        (TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (u.toPiecewiseH2 i).wkp) :
          ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] fun _ ↦ 0 := by
      have hg := TauCeti.Wkp.gradient_derivW1pL_ae (p := 2) (a := P.node i.castSucc)
        (b := P.node i.succ) (u.toPiecewiseH2 i).wkp
      have hcomp := SubintervalH2.evalOneCLM.coeFn_compLpL
        (μ := volume.restrict (P.subinterval i)) (p := 2)
        (TauCeti.Wkp.iteratedGradient 1 (u.toPiecewiseH2 i).wkp)
      have hzero : ((u.toPiecewiseH2 i).deriv2 : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
          fun _ ↦ 0 := by rw [hdi]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (P.subinterval i))
      refine hg.trans ?_; filter_upwards [hcomp, hzero] with x hx1 hx2
      rw [SubintervalH2.deriv2_def] at hx2
      change SubintervalH2.evalOneCLM (TauCeti.Wkp.iteratedGradient 1 (u.toPiecewiseH2 i).wkp x) = 0
      rw [← hx1]; exact hx2
    have hsub := w1p_intervalRep_sub_of_grad_ae_const (P.node_lt_succ i)
      (TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (u.toPiecewiseH2 i).wkp)
      hgrad_ae ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ t t.2.1
    rw [zero_mul, sub_eq_zero] at hsub
    rw [repDeriv1L_eq_derivIntervalRepresentativeL, TauCeti.Wkp.derivIntervalRepresentativeL_def]
    exact hsub
  let slope : Fin (m + 1) → ℝ := fun i ↦
    repDeriv1L P i u.toPiecewiseH2 ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩
  have hslope_eq : ∀ i : Fin (m + 1), slope i = slope 0 :=
    Fin.induction rfl fun j ih ↦ by
      have hj := hJ j; rw [jumpDeriv1L_apply, sub_eq_zero, hconst_rep1 j.castSucc] at hj
      exact hj.trans ih
  let c : ℝ := slope 0
  have hgrad1_ae : ∀ i : Fin (m + 1),
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u.toPiecewiseH2 i).wkp) : ℝ → ℝ) =ᵐ[
        volume.restrict (P.subinterval i)] fun _ ↦ c := fun i ↦ by
    filter_upwards [TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL (p := 2)
      (P.node_lt_succ i) (u.toPiecewiseH2 i).wkp] with r hr
    rw [← repDeriv1L_eq_derivIntervalRepresentativeL] at hr
    exact hr.trans ((hconst_rep1 i _).trans (hslope_eq i))
  have hstep_val : ∀ i : Fin (m + 1),
      u.evalVal (P.node i.succ) - u.evalVal (P.node i.castSucc) =
        c * (P.node i.succ - P.node i.castSucc) := fun i ↦ by
    have hsub := w1p_intervalRep_sub_of_grad_ae_const (P.node_lt_succ i)
      (TauCeti.Wkp.lowerOrder 1 (u.toPiecewiseH2 i).wkp) (hgrad1_ae i)
      ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩
      ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩ (P.node_lt_succ i).le
    rwa [← repValL_eq_intervalRepresentativeL,
      ← u.evalVal_eq_repValL i (P.right_mem_closedSubinterval i),
      ← u.evalVal_eq_repValL i (P.left_mem_closedSubinterval i)] at hsub
  have hc0 : c = 0 := by
    have hsum : c * Real.pi = 0 := calc
      c * Real.pi = ∑ i : Fin (m + 1), c * (P.node i.succ - P.node i.castSucc) := by
        rw [← Finset.mul_sum, fin_sum_sub_succ_castSucc m P.node, P.node_last, P.node_zero,
          sub_zero]
      _ = ∑ i : Fin (m + 1), (u.evalVal (P.node i.succ) - u.evalVal (P.node i.castSucc)) :=
        Finset.sum_congr rfl fun i _ ↦ (hstep_val i).symm
      _ = 0 := by
        rw [fin_sum_sub_succ_castSucc m (fun k ↦ u.evalVal (P.node k)), P.node_last, P.node_zero,
          u.evalVal_pi, u.evalVal_zero_point, sub_zero]
    exact (mul_eq_zero.1 hsum).resolve_right Real.pi_ne_zero
  have hval_node : ∀ k : Fin (m + 2), u.evalVal (P.node k) = 0 :=
    Fin.induction (by rw [P.node_zero, u.evalVal_zero_point]) fun i ih ↦ by
      have h := hstep_val i; rw [hc0, zero_mul, sub_eq_zero] at h; exact h.trans ih
  apply toPiecewiseH2_injective; apply valH_injective; ext1 i
  rw [toPiecewiseH2_zero, map_zero, PiLp.zero_apply, valH_apply, SubintervalH2.val_def,
    ← TauCeti.Wkp.value_lowerOrder_one]
  refine Lp.ext ?_
  have hrep_zero : repValL P i u.toPiecewiseH2 = 0 := by
    ext t
    have hgrad0 : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u.toPiecewiseH2 i).wkp) :
        ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] fun _ ↦ 0 :=
      (hgrad1_ae i).mono fun _ hr ↦ hr.trans hc0
    have hsub := w1p_intervalRep_sub_of_grad_ae_const (P.node_lt_succ i)
      (TauCeti.Wkp.lowerOrder 1 (u.toPiecewiseH2 i).wkp) hgrad0
      ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ t t.2.1
    rwa [zero_mul, ← repValL_eq_intervalRepresentativeL,
      ← u.evalVal_eq_repValL i (P.left_mem_closedSubinterval i), hval_node i.castSucc,
      sub_zero] at hsub
  have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) (P.node_lt_succ i)
    (TauCeti.Wkp.lowerOrder 1 (u.toPiecewiseH2 i).wkp)
  have hae' : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 (u.toPiecewiseH2 i).wkp) : ℝ → ℝ) =ᵐ[
      volume.restrict (P.subinterval i)] fun _ ↦ 0 := by
    filter_upwards [hae] with x hx
    rw [← repValL_eq_intervalRepresentativeL] at hx; rw [hx, hrep_zero]; rfl
  exact hae'.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (P.subinterval i))).symm

/-- `InnerProductSpace.Core` data on `VSpace P`. -/
@[instance_reducible, expose]
def innerCore (P : CrackPartition m) : InnerProductSpace.Core ℝ (VSpace P) where
  inner u v := ⟪u.deriv2H, v.deriv2H⟫_ℝ + ∑ j : Fin m, u.jumpDeriv1 j * v.jumpDeriv1 j
  conj_inner_symm u v := by
    simp only [conj_trivial]; rw [real_inner_comm u.deriv2H v.deriv2H]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
  add_left u v w := by
    simp only [deriv2H_add, jumpDeriv1_add, inner_add_left, add_mul, Finset.sum_add_distrib]; ring
  smul_left u v c := by
    simp only [deriv2H_smul, jumpDeriv1_smul, conj_trivial, inner_smul_left, mul_assoc,
      ← Finset.mul_sum]; ring
  definite u hu := by
    have hp := (add_eq_zero_iff_of_nonneg real_inner_self_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (u.jumpDeriv1 j))).1 hu
    exact eq_zero_of_deriv2H_eq_zero_of_jumpDeriv1_eq_zero u (inner_self_eq_zero.1 hp.1) fun j ↦
      mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        mul_self_nonneg (u.jumpDeriv1 k))).1 hp.2 j (Finset.mem_univ j))

attribute [local instance] innerCore

/-- Normed additive group structure on `VSpace P` induced by `((·, ·))_V`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (VSpace P) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
/-- Real inner product space structure on `VSpace P`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (VSpace P) := InnerProductSpace.ofCore _

/-- Explicit formula for the inner product on `VSpace P`. -/
theorem inner_def (u v : VSpace P) :
    ⟪u, v⟫_ℝ = ⟪Papers.arxiv_2110_06406.deriv2H P u.toPiecewiseH2,
        Papers.arxiv_2110_06406.deriv2H P v.toPiecewiseH2⟫_ℝ +
      ∑ j : Fin m, jumpDeriv1L P j u.toPiecewiseH2 * jumpDeriv1L P j v.toPiecewiseH2 := rfl
/-- Squared norm on `VSpace P`. -/
theorem norm_sq_eq (u : VSpace P) :
    ‖u‖ ^ 2 = ‖Papers.arxiv_2110_06406.deriv2H P u.toPiecewiseH2‖ ^ 2 +
      ∑ j : Fin m, (jumpDeriv1L P j u.toPiecewiseH2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq]; simp_rw [sq]

end Algebraic

section ConstructorsAndWitnesses

variable {m : ℕ} (P : CrackPartition m)

/-- Continuous value representative of a piecewise `C²` family on `[xᵢ, x_{i+1}]`. -/
theorem repValL_ofContDiffOn_piece (f : Fin (m + 1) → ℝ → ℝ)
    (hf : ∀ r, ContDiffOn ℝ 2 (f r) (P.closedSubinterval r))
    (i : Fin (m + 1)) (t : P.closedSubinterval i) :
    repValL P i (WithLp.toLp 2 fun r ↦ SubintervalH2.ofContDiffOn P r (hf r)) t = f i t.1 := by
  rw [repValL_eq_intervalRepresentativeL]
  exact congrArg (fun φ : C(P.closedSubinterval i, ℝ) ↦ φ t)
    (SubintervalH2.intervalRep_ofContDiffOn P i (hf i))

/-- Continuous first-derivative representative of a piecewise `C²` family on `[xᵢ, x_{i+1}]`. -/
theorem repDeriv1L_ofContDiffOn_piece (f : Fin (m + 1) → ℝ → ℝ)
    (hf : ∀ r, ContDiffOn ℝ 2 (f r) (P.closedSubinterval r))
    (i : Fin (m + 1)) (t : P.closedSubinterval i) :
    repDeriv1L P i (WithLp.toLp 2 fun r ↦ SubintervalH2.ofContDiffOn P r (hf r)) t =
      derivWithin (f i) (P.closedSubinterval i) t.1 := by
  rw [repDeriv1L_eq_derivIntervalRepresentativeL]
  exact congrArg (fun φ : C(P.closedSubinterval i, ℝ) ↦ φ t)
    (SubintervalH2.derivIntervalRep_ofContDiffOn P i (hf i))
private theorem derivWithin_subinterval_eq {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) (i : Fin (m + 1)) (t : P.closedSubinterval i) :
    derivWithin f (P.closedSubinterval i) t.1 = derivWithin f (Set.Icc 0 Real.pi) t.1 :=
  derivWithin_subset (P.closedSubinterval_subset_Icc i)
    (uniqueDiffOn_Icc (P.node_lt_succ i) t.1 t.2)
    ((hf t.1 (P.closedSubinterval_subset_Icc i t.2)).differentiableWithinAt (by norm_num))

/-- Lift a `C²` function `f` on `[0, π]` with `f 0 = 0` and `f π = 0` into `VSpace P`. -/
def ofContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi))
    (h0 : f 0 = 0) (hpi : f Real.pi = 0) : VSpace P :=
  let hf' : ∀ i, ContDiffOn ℝ 2 f (P.closedSubinterval i) :=
    fun i ↦ hf.mono (P.closedSubinterval_subset_Icc i)
  let uX : PiecewiseH2 P := WithLp.toLp 2 fun i ↦ SubintervalH2.ofContDiffOn P i (hf' i)
  ⟨⟨uX, (mem_vSubmodule_iff P uX).2
    ⟨by rw [leftZeroValL_apply, repValL_ofContDiffOn_piece]; exact h0,
      by rw [rightPiValL_apply, repValL_ofContDiffOn_piece]; exact hpi,
      fun j ↦ by
        rw [jumpValL_apply, repValL_ofContDiffOn_piece, repValL_ofContDiffOn_piece, sub_self]⟩⟩⟩
private theorem ofContDiffOn_toPiecewiseH2 {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) (h0 : f 0 = 0) (hpi : f Real.pi = 0) :
    (ofContDiffOn P hf h0 hpi).toPiecewiseH2 =
      WithLp.toLp 2 fun i ↦
        SubintervalH2.ofContDiffOn P i (hf.mono (P.closedSubinterval_subset_Icc i)) := rfl
/-- Pointwise value of `ofContDiffOn` on `[0, π]`. -/
theorem evalVal_ofContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi))
    (h0 : f 0 = 0) (hpi : f Real.pi = 0) {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    (ofContDiffOn P hf h0 hpi).evalVal x = f x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [evalVal_pi]; exact hpi.symm
  · obtain ⟨i, hi, -⟩ := P.existsUnique_Ico_subinterval ⟨hx.1, hlt⟩
    rw [evalVal_def, piecewiseEvalVal_eq_of_mem_Ico P _ hi, ofContDiffOn_toPiecewiseH2,
      repValL_ofContDiffOn_piece]
/-- Pointwise first derivative of `ofContDiffOn` on `[0, π]`. -/
theorem evalDeriv1_ofContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi))
    (h0 : f 0 = 0) (hpi : f Real.pi = 0) {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    (ofContDiffOn P hf h0 hpi).evalDeriv1 x = derivWithin f (Set.Icc 0 Real.pi) x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [evalDeriv1_def, piecewiseEvalDeriv1_pi, ofContDiffOn_toPiecewiseH2,
      repDeriv1L_ofContDiffOn_piece]
    exact derivWithin_subinterval_eq P hf (Fin.last m) ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩
  · obtain ⟨i, hi, -⟩ := P.existsUnique_Ico_subinterval ⟨hx.1, hlt⟩
    rw [evalDeriv1_def, piecewiseEvalDeriv1_eq_of_mem_Ico P _ hi, ofContDiffOn_toPiecewiseH2,
      repDeriv1L_ofContDiffOn_piece]
    exact derivWithin_subinterval_eq P hf i ⟨x, Set.Ico_subset_Icc_self hi⟩
/-- Pointwise first derivative of `ofContDiffOn` when `f` is `C²` on `ℝ`. -/
theorem evalDeriv1_ofContDiffOn_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) (hpi : f Real.pi = 0) {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    (ofContDiffOn P hf.contDiffOn h0 hpi).evalDeriv1 x = deriv f x := by
  rw [evalDeriv1_ofContDiffOn P hf.contDiffOn h0 hpi hx]
  exact (hf.differentiable (by norm_num) x).derivWithin (uniqueDiffOn_Icc Real.pi_pos x hx)
/-- Almost-everywhere second derivative of `ofContDiffOn` on each subinterval `lᵢ`. -/
theorem deriv2H_ofContDiffOn_ae {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi))
    (h0 : f 0 = 0) (hpi : f Real.pi = 0) (i : Fin (m + 1)) :
    ((ofContDiffOn P hf h0 hpi).deriv2H i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
      deriv (deriv f) := by
  rw [deriv2H_def, deriv2H_apply, ofContDiffOn_toPiecewiseH2]
  exact SubintervalH2.deriv2_ofContDiffOn_ae P i (hf.mono (P.closedSubinterval_subset_Icc i))
/-- Every `C²` function on `[0, π]` has zero derivative jump across every crack point. -/
@[simp] theorem jumpDeriv1_ofContDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi))
    (h0 : f 0 = 0) (hpi : f Real.pi = 0) (j : Fin m) :
    (ofContDiffOn P hf h0 hpi).jumpDeriv1 j = 0 := by
  rw [jumpDeriv1_def, jumpDeriv1L_apply, ofContDiffOn_toPiecewiseH2,
    repDeriv1L_ofContDiffOn_piece, repDeriv1L_ofContDiffOn_piece,
    derivWithin_subinterval_eq P hf j.succ
      ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩,
    derivWithin_subinterval_eq P hf j.castSucc
      ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩, sub_self]
/-- Smooth nontrivial witness `x ↦ sin x` in `VSpace P` for every partition `P`. -/
def sin : VSpace P :=
  ofContDiffOn P (Real.contDiff_sin (n := 2)).contDiffOn Real.sin_zero Real.sin_pi
@[simp] theorem evalVal_sin {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    (sin P).evalVal x = Real.sin x :=
  evalVal_ofContDiffOn P (Real.contDiff_sin (n := 2)).contDiffOn Real.sin_zero Real.sin_pi hx
theorem sin_ne_zero : sin P ≠ 0 := fun h ↦ by
  have hhalf : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hval := congrArg (fun u : VSpace P ↦ u.evalVal (Real.pi / 2)) h
  rw [evalVal_sin P hhalf, Real.sin_pi_div_two, evalVal_zero] at hval; norm_num at hval
theorem norm_sin_pos : 0 < ‖sin P‖ := norm_pos_iff.2 (sin_ne_zero P)
private def tentPiece (j : Fin m) (i : Fin (m + 1)) (x : ℝ) : ℝ :=
  if i.val ≤ j.val then ((P.crackPoint j - Real.pi) / Real.pi) * x
  else (P.crackPoint j / Real.pi) * (x - Real.pi)
private theorem contDiff_tentPiece (j : Fin m) (i : Fin (m + 1)) :
    ContDiff ℝ 2 (tentPiece P j i) := by
  unfold tentPiece; split_ifs
  · exact contDiff_const.mul contDiff_id
  · exact contDiff_const.mul (contDiff_id.sub contDiff_const)
private theorem deriv_tentPiece (j : Fin m) (i : Fin (m + 1)) (x : ℝ) :
    deriv (tentPiece P j i) x =
      if i.val ≤ j.val then (P.crackPoint j - Real.pi) / Real.pi
      else P.crackPoint j / Real.pi := by
  unfold tentPiece; split_ifs <;> simp
private theorem deriv2_tentPiece (j : Fin m) (i : Fin (m + 1)) (x : ℝ) :
    deriv (deriv (tentPiece P j i)) x = 0 := by
  have hfn : deriv (tentPiece P j i) = fun _ ↦
      if i.val ≤ j.val then (P.crackPoint j - Real.pi) / Real.pi
      else P.crackPoint j / Real.pi := funext (deriv_tentPiece P j i)
  rw [hfn, deriv_const]
/-- Piecewise-linear cracked tent witness `wⱼ ∈ VSpace P` with `wⱼ'' = 0` on every subinterval
and unit slope jump `J[wⱼ'](xₖ) = δ_{j,k}`. -/
def tent (j : Fin m) : VSpace P :=
  let hf : ∀ i, ContDiffOn ℝ 2 (tentPiece P j i) (P.closedSubinterval i) :=
    fun i ↦ (contDiff_tentPiece P j i).contDiffOn
  let uX : PiecewiseH2 P := WithLp.toLp 2 fun i ↦ SubintervalH2.ofContDiffOn P i (hf i)
  ⟨⟨uX, (mem_vSubmodule_iff P uX).2
    ⟨by rw [leftZeroValL_apply, repValL_ofContDiffOn_piece]; simp [tentPiece],
    by rw [rightPiValL_apply, repValL_ofContDiffOn_piece]; simp [tentPiece],
    fun k ↦ by
      rw [jumpValL_apply, repValL_ofContDiffOn_piece, repValL_ofContDiffOn_piece]
      by_cases hkj : k.val < j.val
      · simp [tentPiece, hkj, hkj.le]
      · by_cases heq : k = j
        · subst heq; simp [tentPiece]; ring
        · have hgt : j.val < k.val := lt_of_le_of_ne (not_lt.1 hkj) (Fin.val_ne_of_ne heq).symm
          simp [tentPiece, hgt.not_gt, hgt.not_ge]⟩⟩⟩
private theorem tent_toPiecewiseH2 (j : Fin m) :
    (tent P j).toPiecewiseH2 =
      WithLp.toLp 2 fun i ↦ SubintervalH2.ofContDiffOn P i (contDiff_tentPiece P j i).contDiffOn :=
  rfl
@[simp] theorem deriv2H_tent (j : Fin m) : (tent P j).deriv2H = 0 := by
  ext1 i; rw [PiLp.zero_apply, deriv2H_def, deriv2H_apply, tent_toPiecewiseH2]; refine Lp.ext ?_
  filter_upwards [SubintervalH2.deriv2_ofContDiffOn_ae P i (contDiff_tentPiece P j i).contDiffOn,
    Lp.coeFn_zero ℝ 2 (volume.restrict (P.subinterval i))] with x hx hz
  exact hx.trans ((deriv2_tentPiece P j i x).trans hz.symm)
@[simp] theorem jumpDeriv1_tent (j k : Fin m) :
    (tent P j).jumpDeriv1 k = if k = j then 1 else 0 := by
  rw [jumpDeriv1_def, jumpDeriv1L_apply, tent_toPiecewiseH2, repDeriv1L_ofContDiffOn_piece,
    repDeriv1L_ofContDiffOn_piece]
  have hd : ∀ (i : Fin (m + 1)) (t : P.closedSubinterval i),
      derivWithin (tentPiece P j i) (P.closedSubinterval i) t.1 = deriv (tentPiece P j i) t.1 :=
    fun i t ↦ ((contDiff_tentPiece P j i).differentiable (by norm_num) t.1).derivWithin
      (uniqueDiffOn_Icc (P.node_lt_succ i) t.1 t.2)
  rw [hd k.succ, hd k.castSucc, deriv_tentPiece, deriv_tentPiece]
  by_cases hkj : k.val < j.val
  · have hne : k ≠ j := fun h ↦ by subst h; exact hkj.false
    simp [hne, hkj, hkj.le]
  · by_cases heq : k = j
    · subst heq; simp; field_simp; ring
    · have hgt : j.val < k.val := lt_of_le_of_ne (not_lt.1 hkj) (Fin.val_ne_of_ne heq).symm
      simp [heq, hgt.not_gt, hgt.not_ge]
@[simp] theorem norm_tent (j : Fin m) : ‖tent P j‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_; rw [norm_sq_eq]
  change ‖(tent P j).deriv2H‖ ^ 2 + ∑ k : Fin m, ((tent P j).jumpDeriv1 k) ^ 2 = 1 ^ 2
  simp only [deriv2H_tent, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, jumpDeriv1_tent, ite_pow, one_pow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
theorem tent_ne_zero (j : Fin m) : tent P j ≠ 0 := fun h ↦ by
  have h1 := congrArg norm h; simp at h1

end ConstructorsAndWitnesses

end VSpace

end Papers.arxiv_2110_06406

end

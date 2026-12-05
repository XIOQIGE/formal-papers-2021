module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Garibaldi, Irene Inoquio-Renteria,
   "A Ruelle–Perron–Frobenius theorem for expanding circle maps with an indifferent fixed
   point", arXiv:2111.12882, https://arxiv.org/abs/2111.12882, DOI:
   https://doi.org/10.1007/s11005-022-01573-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12882.TransferOperator
public import PaperLib.Dynamics.IntervalMap.BranchEntropy
public import PaperLib.Dynamics.IntervalMap.GeneratingPartition

import PaperLib.Dynamics.Circle.OrderCocycle
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Generating Partitions, Rokhlin's Formula, and the Equilibrium Measure (`arXiv:2111.12882`)

Formalizes Section 5.1 (`main.tex:674-795`):
- `branchPartition`, `branchOpenArc`, `isMeasurablePartition_branchPartition`,
  `hasMeasurableInverseBranches_branchPartition`, `forall_exists_diam_dynamicalCylinder_lt`,
  and `isGeneratingPartition_branchPartition`.
- `isJacobian_reciprocal_branchCondProbOf`, `theorem_rokhlin_formula_of_branches`,
  `theorem_rokhlin_formula`, and `lemma_partition_and_rokhlin_formula`.
- `eigenEquilibriumMeasure` and `lemma_4_eigenmeasure_jacobian`.
-/

public section

namespace Papers.arxiv_2111_12882

open scoped Topology ENNReal NNReal BigOperators
open Filter Function MeasureTheory Set

/-! ### Branch Partitions, Inverse Branches, and Generating Property -/

/-- Half-open Markov branch partition atom $P_i := e([a_i, a_{i+1}))$ of `circleMapOfCoeff V`,
where $a_k = G^{-1}(k)$. -/
noncomputable def branchPartition (V : ℝ → ℝ) (i : Fin (branchCount V)) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) ''
    Set.Ico (invLiftOfCoeff V (i.1 : ℝ)) (invLiftOfCoeff V ((i.1 + 1 : ℕ) : ℝ))

lemma branchPartition_def (V : ℝ → ℝ) (i : Fin (branchCount V)) :
    branchPartition V i = ((↑) : ℝ → UnitAddCircle) ''
      Set.Ico (invLiftOfCoeff V (i.1 : ℝ)) (invLiftOfCoeff V ((i.1 + 1 : ℕ) : ℝ)) := by
  rw [branchPartition]

/-- Positively oriented open arc $A_i := (a_i, a_{i+1})_{\mathbb{T}}$ between consecutive
preimages of `0` under `circleMapOfCoeff V` (`main.tex:724`). -/
noncomputable def branchOpenArc (V : ℝ → ℝ) (i : Fin (branchCount V)) : Set UnitAddCircle :=
  Dynamics.circleIoo (invLiftOfCoeff V (i.1 : ℝ)) (invLiftOfCoeff V ((i.1 + 1 : ℕ) : ℝ))

lemma branchOpenArc_def (V : ℝ → ℝ) (i : Fin (branchCount V)) :
    branchOpenArc V i =
      Dynamics.circleIoo (invLiftOfCoeff V (i.1 : ℝ))
        (invLiftOfCoeff V ((i.1 + 1 : ℕ) : ℝ)) := by
  rw [branchOpenArc]

lemma isOpen_branchOpenArc (V : ℝ → ℝ) (i : Fin (branchCount V)) :
    IsOpen (branchOpenArc V i) := by
  rw [branchOpenArc_def]; exact Dynamics.isOpen_circleIoo _ _

lemma branchOpenArc_subset_branchPartition (V : ℝ → ℝ) (i : Fin (branchCount V)) :
    branchOpenArc V i ⊆ branchPartition V i := by
  rw [branchOpenArc_def, branchPartition_def, Dynamics.circleIoo_def]
  exact Set.image_mono Set.Ioo_subset_Ico_self

lemma branchInv_zero_eq (V : ℝ → ℝ) (i : ℕ) :
    branchInv V i 0 = ((invLiftOfCoeff V (i : ℝ) : ℝ) : UnitAddCircle) := by
  rw [branchInv_def, circleRep_zero, zero_add]

private lemma invLiftOfCoeff_zero_eq {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    invLiftOfCoeff V 0 = 0 := by simpa [liftOfCoeff_zero] using invLiftOfCoeff_liftOfCoeff hV 0

private lemma invLiftOfCoeff_branchCount_eq {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) : invLiftOfCoeff V (branchCount V : ℝ) = 1 := by
  rw [coe_branchCount_eq hV, ← liftOfCoeff_one V, invLiftOfCoeff_liftOfCoeff hV 1]

private lemma invLiftOfCoeff_nat_nonneg {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (k : ℕ) : 0 ≤ invLiftOfCoeff V (k : ℝ) :=
  (invLiftOfCoeff_zero_eq hV).symm.trans_le
    ((strictMono_invLiftOfCoeff hV).monotone k.cast_nonneg)

private lemma invLiftOfCoeff_nat_le_one {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {k : ℕ} (hk : k ≤ branchCount V) :
    invLiftOfCoeff V (k : ℝ) ≤ 1 :=
  ((strictMono_invLiftOfCoeff hV).monotone (Nat.cast_le.mpr hk)).trans_eq
    (invLiftOfCoeff_branchCount_eq hV)

private lemma invLiftOfCoeff_fin_mem_Ico {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (i : Fin (branchCount V)) :
    invLiftOfCoeff V (i.1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨invLiftOfCoeff_nat_nonneg hV i.1,
    (strictMono_invLiftOfCoeff hV (Nat.cast_lt.mpr i.isLt)).trans_eq
      (invLiftOfCoeff_branchCount_eq hV)⟩

private lemma invLiftOfCoeff_Ico_subset {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (i : Fin (branchCount V)) :
    Set.Ico (invLiftOfCoeff V (i.1 : ℝ)) (invLiftOfCoeff V ((i.1 + 1 : ℕ) : ℝ)) ⊆
      Set.Ico (0 : ℝ) 1 :=
  Set.Ico_subset_Ico (invLiftOfCoeff_nat_nonneg hV i.1) (invLiftOfCoeff_nat_le_one hV i.isLt)

lemma measurable_circleRep : Measurable circleRep := by
  refine measurable_of_Iio fun c ↦ ?_
  by_cases hc0 : c ≤ 0
  · convert MeasurableSet.empty
    exact Set.eq_empty_of_forall_notMem fun x hx ↦
      (circleRep_nonneg x).not_gt (lt_of_lt_of_le hx hc0)
  · by_cases hc1 : 1 ≤ c
    · convert MeasurableSet.univ
      exact Set.eq_univ_of_forall fun x ↦ (circleRep_lt_one x).trans_le hc1
    · push Not at hc0 hc1
      rw [show circleRep ⁻¹' Set.Iio c = {(0 : UnitAddCircle)} ∪ Dynamics.circleIoo 0 c by
        ext x; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff,
          Dynamics.mem_circleIoo_iff, Set.mem_Ioo]
        refine ⟨fun hx ↦ (eq_or_lt_of_le (circleRep_nonneg x)).elim
          (fun h0 ↦ Or.inl (by rw [← coe_circleRep x, ← h0]; rfl))
          (fun hpos ↦ Or.inr ⟨circleRep x, ⟨hpos, hx⟩, coe_circleRep x⟩), ?_⟩
        rintro (rfl | ⟨u, ⟨hu0, huc⟩, rfl⟩)
        · simpa using hc0
        · rwa [circleRep_coe_of_mem ⟨hu0.le, huc.trans hc1⟩]]
      exact (measurableSet_singleton 0).union (Dynamics.isOpen_circleIoo 0 c).measurableSet

lemma measurable_branchInv {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    (i : ℕ) : Measurable (branchInv V i) := by
  rw [show branchInv V i = fun x ↦ ((invLiftOfCoeff V (circleRep x + (i : ℝ)) : ℝ) :
      UnitAddCircle) from funext fun x ↦ branchInv_def V i x]
  exact (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp
    ((continuous_invLiftOfCoeff hV).measurable.comp (measurable_circleRep.add_const (i : ℝ)))

lemma mem_branchPartition_iff {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    {i : Fin (branchCount V)} {x : UnitAddCircle} :
    x ∈ branchPartition V i ↔ circleRep x ∈
      Set.Ico (invLiftOfCoeff V (i.1 : ℝ)) (invLiftOfCoeff V ((i.1 + 1 : ℕ) : ℝ)) := by
  rw [branchPartition_def]
  refine ⟨fun ⟨u, hu, hux⟩ ↦ ?_, fun hx ↦ ⟨circleRep x, hx, coe_circleRep x⟩⟩
  rwa [← hux, circleRep_coe_of_mem (invLiftOfCoeff_Ico_subset hV i hu)]

lemma branchInv_zero_mem_branchPartition {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (i : Fin (branchCount V)) :
    branchInv V i.1 0 ∈ branchPartition V i := by
  rw [branchInv_zero_eq, branchPartition_def]
  exact ⟨invLiftOfCoeff V (i.1 : ℝ),
    ⟨le_rfl, strictMono_invLiftOfCoeff hV (by exact_mod_cast Nat.lt_succ_self i.1)⟩, rfl⟩

lemma branchPartition_diff_branchOpenArc {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (i : Fin (branchCount V)) :
    branchPartition V i \ branchOpenArc V i = {branchInv V i.1 0} := by
  rw [branchInv_zero_eq]; ext x
  simp only [Set.mem_sdiff, mem_branchPartition_iff hV, branchOpenArc_def,
    Dynamics.mem_circleIoo_iff, Set.mem_Ico, Set.mem_Ioo, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le h1 with h1' | h1'
    · rw [← coe_circleRep x, h1']
    · exact absurd ⟨circleRep x, ⟨h1', h2⟩, coe_circleRep x⟩ hnot
  · rintro rfl; have hmem := invLiftOfCoeff_fin_mem_Ico hV i
    refine ⟨⟨(circleRep_coe_of_mem hmem).ge, (circleRep_coe_of_mem hmem).trans_lt
      (strictMono_invLiftOfCoeff hV (Nat.cast_lt.mpr (Nat.lt_succ_self i.1)))⟩, ?_⟩
    rintro ⟨u, ⟨hu1, hu2⟩, hu_eq⟩
    have heq := UnitAddCircle.injOn_coe_Ico 0
      (by simpa using invLiftOfCoeff_Ico_subset hV i ⟨hu1.le, hu2⟩) (by simpa using hmem) hu_eq
    linarith

lemma compl_iUnion_branchOpenArc {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) :
    (Set.univ \ ⋃ i : Fin (branchCount V), branchOpenArc V i) =
      ⋃ i : Fin (branchCount V), {branchInv V i.1 0} := by
  have hge := branchCount_ge_two hV; ext x
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hrep := circleRep_mem_Ico x
    let S := Finset.univ.filter fun i : Fin (branchCount V) ↦
      invLiftOfCoeff V (i.1 : ℝ) ≤ circleRep x
    have hne : S.Nonempty := ⟨⟨0, by omega⟩, by simp [S, invLiftOfCoeff_zero_eq hV, hrep.1]⟩
    let i := S.max' hne
    have hi_lt : circleRep x < invLiftOfCoeff V ((i.1 + 1 : ℕ) : ℝ) := by
      by_cases hilast : i.1 + 1 = branchCount V
      · rw [hilast, invLiftOfCoeff_branchCount_eq hV]; exact hrep.2
      · by_contra hge_next; push Not at hge_next
        have hjle : (⟨i.1 + 1, by omega⟩ : Fin (branchCount V)) ≤ i :=
          S.le_max' _ (by simpa [S] using hge_next)
        change i.1 + 1 ≤ i.1 at hjle; omega
    have hmem := Set.mem_sdiff_of_mem ((mem_branchPartition_iff hV).mpr
      ⟨(Finset.mem_filter.mp (S.max'_mem hne)).2, hi_lt⟩) fun h ↦ hx ⟨i, h⟩
    rw [branchPartition_diff_branchOpenArc hV i, Set.mem_singleton_iff] at hmem; exact ⟨i, hmem⟩
  · rintro ⟨i, rfl⟩ ⟨j, hj⟩
    rw [branchOpenArc_def, Dynamics.mem_circleIoo_iff] at hj
    obtain ⟨u, hu, hueq⟩ := hj; rw [branchInv_zero_eq] at hueq
    have heq := UnitAddCircle.injOn_coe_Ico 0
      (by simpa using invLiftOfCoeff_Ico_subset hV j ⟨hu.1.le, hu.2⟩)
      (by simpa using invLiftOfCoeff_fin_mem_Ico hV i) hueq
    rcases lt_trichotomy i.1 j.1 with hij | hij | hij
    · have := strictMono_invLiftOfCoeff hV (Nat.cast_lt.mpr hij); linarith [hu.1]
    · rw [hij] at heq; linarith [hu.1]
    · have := (strictMono_invLiftOfCoeff hV).monotone
        (Nat.cast_le.mpr (show j.1 + 1 ≤ i.1 from hij)); linarith [hu.2]

lemma isMeasurablePartition_branchPartition {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) :
    Dynamics.IsMeasurablePartition (branchPartition V) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [show branchPartition V i = circleRep ⁻¹' Set.Ico (invLiftOfCoeff V (i.1 : ℝ))
        (invLiftOfCoeff V ((i.1 + 1 : ℕ) : ℝ)) from Set.ext fun _ ↦ mem_branchPartition_iff hV]
    exact measurableSet_Ico.preimage measurable_circleRep
  · rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rw [mem_branchPartition_iff hV] at hxi hxj
    rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · linarith [(strictMono_invLiftOfCoeff hV).monotone (Nat.cast_le.mpr hlt), hxi.2, hxj.1]
    · exact hij (Fin.ext heq)
    · linarith [(strictMono_invLiftOfCoeff hV).monotone (Nat.cast_le.mpr hgt), hxj.2, hxi.1]
  · rw [Set.eq_univ_iff_forall]; intro x
    by_cases hmem : x ∈ ⋃ i : Fin (branchCount V), branchOpenArc V i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_iUnion.mpr ⟨i, branchOpenArc_subset_branchPartition V i hi⟩
    · have hx : x ∈ ⋃ i : Fin (branchCount V), {branchInv V i.1 0} := by
        rw [← compl_iUnion_branchOpenArc hV]; exact ⟨Set.mem_univ x, hmem⟩
      obtain ⟨i, rfl⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i, branchInv_zero_mem_branchPartition hV i⟩

private lemma realBranchInv_coe_eq {V : ℝ → ℝ} (i : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ((invLiftOfCoeff V (t + (i : ℝ)) : ℝ) : UnitAddCircle) =
      branchInv V i (t : UnitAddCircle) := by
  rw [branchInv_def, circleRep_coe_of_mem ht]

lemma hasMeasurableInverseBranches_branchPartition {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) :
    Dynamics.HasMeasurableInverseBranches (circleMapOfCoeff V) (branchPartition V)
      (fun _ ↦ Set.univ) (fun i ↦ branchInv V i.1) := by
  refine ⟨fun _ ↦ MeasurableSet.univ, fun i ↦ measurable_branchInv hV i.1, fun i y hy ↦ ?_,
    fun i x _ ↦ ?_⟩
  · refine ⟨Set.mem_univ _, ?_⟩; rw [mem_branchPartition_iff hV] at hy; let u := circleRep y
    have hG_lo : (i.1 : ℝ) ≤ liftOfCoeff V u :=
      (liftOfCoeff_invLiftOfCoeff hV (i.1 : ℝ)).symm.trans_le
        ((strictMono_liftOfCoeff hV).monotone hy.1)
    have hG_hi : liftOfCoeff V u < (i.1 : ℝ) + 1 := by
      have hlt := strictMono_liftOfCoeff hV hy.2
      rwa [liftOfCoeff_invLiftOfCoeff hV, Nat.cast_succ] at hlt
    have hTy_eq : circleMapOfCoeff V y = ((liftOfCoeff V u - (i.1 : ℝ) : ℝ) : UnitAddCircle) := by
      rw [← coe_circleRep y, ← coe_liftOfCoeff hV u]
      simpa only [Int.cast_natCast, sub_add_cancel] using
        UnitAddCircle.coe_add_int (liftOfCoeff V u - (i.1 : ℝ)) (i.1 : ℤ)
    dsimp only; rw [branchInv_def, hTy_eq,
      circleRep_coe_of_mem ⟨sub_nonneg.mpr hG_lo, sub_lt_iff_lt_add'.mpr hG_hi⟩, sub_add_cancel,
      invLiftOfCoeff_liftOfCoeff hV u, coe_circleRep]
  · refine ⟨?_, circleMapOfCoeff_branchInv hV i.1 x⟩
    dsimp only; rw [branchInv_def, mem_branchPartition_iff hV]
    have hmem : invLiftOfCoeff V (circleRep x + (i.1 : ℝ)) ∈
        Set.Ico (invLiftOfCoeff V (i.1 : ℝ)) (invLiftOfCoeff V ((i.1 + 1 : ℕ) : ℝ)) :=
      ⟨(strictMono_invLiftOfCoeff hV).monotone (by linarith [circleRep_nonneg x]),
        strictMono_invLiftOfCoeff hV (by push_cast; linarith [circleRep_lt_one x])⟩
    rwa [circleRep_coe_of_mem (invLiftOfCoeff_Ico_subset hV i hmem)]

private noncomputable def cylLeft (V : ℝ → ℝ) :
    ∀ n : ℕ, (Fin n → Fin (branchCount V)) → ℝ
  | 0, _ => 0
  | n + 1, u => invLiftOfCoeff V (cylLeft V n (fun k ↦ u k.succ) + ((u 0).1 : ℝ))

private noncomputable def cylRight (V : ℝ → ℝ) :
    ∀ n : ℕ, (Fin n → Fin (branchCount V)) → ℝ
  | 0, _ => 1
  | n + 1, u => invLiftOfCoeff V (cylRight V n (fun k ↦ u k.succ) + ((u 0).1 : ℝ))

private lemma cylBounds_and_eq {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ) :
    ∀ (n : ℕ) (u : Fin n → Fin (branchCount V)),
      0 ≤ cylLeft V n u ∧ cylLeft V n u < cylRight V n u ∧ cylRight V n u ≤ 1 ∧
        Dynamics.dynamicalCylinder (circleMapOfCoeff V) (branchPartition V) n u =
          ((↑) : ℝ → UnitAddCircle) '' Set.Ico (cylLeft V n u) (cylRight V n u)
  | 0, u => ⟨le_rfl, zero_lt_one, le_rfl, by
    rw [Dynamics.dynamicalCylinder_zero, cylLeft, cylRight]
    simpa using (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).symm⟩
  | n + 1, u => by
    obtain ⟨hL0, hLR, hR1, heq⟩ := cylBounds_and_eq hV n (fun k ↦ u k.succ)
    have hL' : invLiftOfCoeff V ((u 0).1 : ℝ) ≤ cylLeft V (n + 1) u :=
      (strictMono_invLiftOfCoeff hV).monotone (by linarith)
    have hR' : cylRight V (n + 1) u ≤ invLiftOfCoeff V (((u 0).1 + 1 : ℕ) : ℝ) := by
      rw [cylRight, Nat.cast_succ]; exact (strictMono_invLiftOfCoeff hV).monotone (by linarith)
    refine ⟨(invLiftOfCoeff_nat_nonneg hV (u 0).1).trans hL',
      strictMono_invLiftOfCoeff hV (by linarith),
      hR'.trans (invLiftOfCoeff_nat_le_one hV (u 0).isLt), ?_⟩
    rw [Dynamics.dynamicalCylinder_succ]
    have hpre := (hasMeasurableInverseBranches_branchPartition hV).preimage_inter_eq_image (u 0)
      (Dynamics.dynamicalCylinder (circleMapOfCoeff V) (branchPartition V) n (fun k ↦ u k.succ))
    rw [Set.univ_inter] at hpre; rw [hpre, heq]; ext z; simp only [Set.mem_image, Set.mem_Ico]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      exact ⟨invLiftOfCoeff V (t + ((u 0).1 : ℝ)), ⟨(strictMono_invLiftOfCoeff hV).monotone
        (by linarith), strictMono_invLiftOfCoeff hV (by linarith)⟩,
        realBranchInv_coe_eq (u 0).1 ⟨hL0.trans ht1, ht2.trans_le hR1⟩⟩
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; let t := liftOfCoeff V y - ((u 0).1 : ℝ)
      have hG_lo : cylLeft V n (fun k ↦ u k.succ) + ((u 0).1 : ℝ) ≤ liftOfCoeff V y :=
        (liftOfCoeff_invLiftOfCoeff hV _).symm.trans_le ((strictMono_liftOfCoeff hV).monotone hy1)
      have hG_hi : liftOfCoeff V y < cylRight V n (fun k ↦ u k.succ) + ((u 0).1 : ℝ) := by
        rw [← liftOfCoeff_invLiftOfCoeff hV (cylRight V n (fun k ↦ u k.succ) + ((u 0).1 : ℝ))]
        exact strictMono_liftOfCoeff hV hy2
      have ht_ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
      refine ⟨(t : UnitAddCircle), ⟨t, ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, rfl⟩, ?_⟩
      rw [← realBranchInv_coe_eq (u 0).1 ht_ico,
        show t + ((u 0).1 : ℝ) = liftOfCoeff V y by dsimp [t]; ring,
        invLiftOfCoeff_liftOfCoeff hV y]

/-- Uniform dynamical cylinder diameter shrinkage (`main.tex:691-693`, `733-748`). -/
lemma forall_exists_diam_dynamicalCylinder_lt {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, ∀ u : Fin n → Fin (branchCount V),
      Metric.diam (Dynamics.dynamicalCylinder (circleMapOfCoeff V) (branchPartition V) n u) <
        r := by
  by_contra hnot; push Not at hnot; choose u hu_ge using hnot
  have hx_mem (n : ℕ) :
      (cylLeft V n (u n), cylRight V n (u n)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hL0, hLR, hR1, _⟩ := cylBounds_and_eq hV n (u n)
    exact ⟨⟨hL0, hLR.le.trans hR1⟩, ⟨hL0.trans hLR.le, hR1⟩⟩
  obtain ⟨⟨Lstar, Rstar⟩, _, ns, hns_mono, htend⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hx_mem
  have hgap (n : ℕ) : r ≤ cylRight V n (u n) - cylLeft V n (u n) := by
    obtain ⟨_, hLR, _, heq⟩ := cylBounds_and_eq hV n (u n)
    refine (hu_ge n).trans ?_; rw [heq]
    refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hLR.le) fun _ ⟨a, ha, hae⟩ _
        ⟨b, hb, hbe⟩ ↦ ?_
    rw [← hae, ← hbe]; refine (UnitAddCircle.dist_coe_le_abs_add_int_sub a b 0).trans ?_
    rw [Int.cast_zero, add_zero]
    exact abs_sub_le_iff.mpr ⟨by linarith [ha.2, hb.1], by linarith [hb.2, ha.1]⟩
  have hgap_lim : r ≤ Rstar - Lstar := ge_of_tendsto
    (((continuous_snd.tendsto _).comp htend).sub ((continuous_fst.tendsto _).comp htend))
    (Eventually.of_forall fun j ↦ hgap (ns j))
  let U : Set UnitAddCircle := Dynamics.circleIoo (Lstar + r / 4) (Rstar - r / 4)
  obtain ⟨M, _, hM⟩ := topologicallyExact_circleMapOfCoeff hV (U := U)
    (Dynamics.isOpen_circleIoo _ _) (Dynamics.circleIoo_nonempty (by linarith))
  obtain ⟨J₁, hJ₁⟩ := (((continuous_fst.tendsto _).comp htend).eventually
    (eventually_lt_nhds (by linarith : Lstar < Lstar + r / 4))).exists_forall_of_atTop
  obtain ⟨J₂, hJ₂⟩ := (((continuous_snd.tendsto _).comp htend).eventually
    (eventually_gt_nhds (by linarith : Rstar - r / 4 < Rstar))).exists_forall_of_atTop
  let j := max (M + 1) (max J₁ J₂)
  have hU_sub : U ⊆
      Dynamics.dynamicalCylinder (circleMapOfCoeff V) (branchPartition V) (ns j) (u (ns j)) := by
    obtain ⟨_, _, _, heq⟩ := cylBounds_and_eq hV (ns j) (u (ns j))
    rw [heq]; exact Set.image_mono fun t ht ↦
      ⟨(hJ₁ j (le_trans (le_max_left _ _) (le_max_right _ _))).le.trans ht.1.le,
        ht.2.trans (hJ₂ j (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
  let k : Fin (ns j) := ⟨M,
    (Nat.lt_succ_self M).trans_le ((le_max_left (M + 1) (max J₁ J₂)).trans (hns_mono.id_le j))⟩
  have hP_univ : branchPartition V (u (ns j) k) = Set.univ := Set.eq_univ_of_subset
    (by rintro z ⟨x, hxU, rfl⟩; exact (Dynamics.mem_dynamicalCylinder_iff.mp (hU_sub hxU)) k) hM
  have hge2 := branchCount_ge_two hV
  let other : Fin (branchCount V) := if (u (ns j) k).1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : other ≠ u (ns j) k := fun e ↦ by
    dsimp only [other] at e; split_ifs at e with h0 <;> simp [Fin.ext_iff] at e <;> omega
  exact Set.disjoint_left.mp ((isMeasurablePartition_branchPartition hV).pairwise_disjoint hne)
    (branchInv_zero_mem_branchPartition hV other) (hP_univ ▸ Set.mem_univ _)

lemma dynamicalSigmaAlgebra_branchPartition_eq {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) :
    Dynamics.dynamicalSigmaAlgebra (circleMapOfCoeff V) (branchPartition V) =
      (inferInstance : MeasurableSpace UnitAddCircle) :=
  Dynamics.dynamicalSigmaAlgebra_eq_of_forall_exists_diam_lt
    (continuous_circleMapOfCoeff hV).measurable
    (isMeasurablePartition_branchPartition hV)
    (forall_exists_diam_dynamicalCylinder_lt hV)

lemma isGeneratingPartition_branchPartition {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (m : Measure UnitAddCircle) :
    Dynamics.IsGeneratingPartition (circleMapOfCoeff V) m (branchPartition V) :=
  Dynamics.isGeneratingPartition_of_dynamicalSigmaAlgebra_eq
    (isMeasurablePartition_branchPartition hV) (dynamicalSigmaAlgebra_branchPartition_eq hV)

/-! ### Rokhlin's Entropy Formula (`main.tex:710-749`) -/

private lemma measurableSet_image_subset_atom {X ι : Type*} [MeasurableSpace X]
    {T : X → X} {P D : ι → Set X} {ψ : ι → X → X}
    (hbr : Dynamics.HasMeasurableInverseBranches T P D ψ) {a : ι} {A : Set X}
    (hA : MeasurableSet A) (hAP : A ⊆ P a) : MeasurableSet (T '' A) := by
  have heq : T '' A = D a ∩ ψ a ⁻¹' A := by
    ext x; exact ⟨fun ⟨y, hyA, hyx⟩ ↦ hyx ▸ ⟨hbr.apply_mem_domain a (hAP hyA),
        by simpa [Set.mem_preimage, hbr.left_inv a (hAP hyA)] using hyA⟩,
      fun ⟨hxD, hxA⟩ ↦ ⟨ψ a x, hxA, hbr.right_inv a hxD⟩⟩
  rw [heq]; exact (hbr.measurableSet_domain a).inter (hA.preimage (hbr.measurable_inv a))

private lemma map_restrict_le_self {X : Type*} [MeasurableSpace X] {T : X → X} {m : Measure X}
    (hmp : MeasurePreserving T m m) (s : Set X) : (m.restrict s).map T ≤ m :=
  Measure.le_iff.mpr fun t ht ↦ by
    rw [Measure.map_apply hmp.measurable ht, Measure.restrict_apply (hmp.measurable ht)]
    exact (measure_mono Set.inter_subset_left).trans_eq
      (hmp.measure_preimage ht.nullMeasurableSet)

private lemma integrable_of_isJacobian {ι : Type*} [Finite ι]
    {T : UnitAddCircle → UnitAddCircle} {P D : ι → Set UnitAddCircle}
    {ψ : ι → UnitAddCircle → UnitAddCircle}
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m]
    (hP : Dynamics.IsMeasurablePartition P)
    (hbr : Dynamics.HasMeasurableInverseBranches T P D ψ)
    {J : UnitAddCircle → ℝ} (hJ : IsJacobian T m J) : Integrable J m := by
  obtain ⟨hJ_meas, hJ_nn, hJ_eq⟩ := isJacobian_iff.mp hJ; have _ := Fintype.ofFinite ι
  refine ⟨hJ_meas.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
  have hcov : (⋃ a ∈ (Finset.univ : Finset ι), P a) = Set.univ := by simpa using hP.iUnion_eq_univ
  simp_rw [fun y ↦ show ‖J y‖ₑ = ENNReal.ofReal (J y) by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hJ_nn y)]]
  rw [← setLIntegral_univ, ← hcov,
    lintegral_biUnion_finset (fun _ _ _ _ hne ↦ hP.pairwise_disjoint hne)
      (fun a _ ↦ hP.measurableSet a)]
  refine ENNReal.sum_lt_top.mpr fun a _ ↦ ?_
  rw [← hJ_eq (P a) (hP.measurableSet a) ((hbr.bijOn a).injOn)]; exact measure_lt_top m _

/-- For an invariant probability measure `m`, any Jacobian `J` satisfies `1 ≤ J y` `m`-a.e.
(`main.tex:702`). -/
lemma isJacobian_ae_one_le {ι : Type*} [Finite ι]
    {T : UnitAddCircle → UnitAddCircle} {P D : ι → Set UnitAddCircle}
    {ψ : ι → UnitAddCircle → UnitAddCircle}
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m]
    (hmp : MeasurePreserving T m m) (hP : Dynamics.IsMeasurablePartition P)
    (hbr : Dynamics.HasMeasurableInverseBranches T P D ψ)
    {J : UnitAddCircle → ℝ} (hJ : IsJacobian T m J) :
    ∀ᵐ y ∂m, 1 ≤ J y := by
  obtain ⟨hJ_meas, hJ_nn, hJ_eq⟩ := isJacobian_iff.mp hJ
  have hJ_int := integrable_of_isJacobian hP hbr hJ
  have ha_null (a : ι) : m (P a ∩ {y | J y < 1}) = 0 := by
    let A := P a ∩ {y | J y < 1}
    have hA_meas : MeasurableSet A :=
      (hP.measurableSet a).inter (measurableSet_lt hJ_meas measurable_const)
    have hm_le : m A ≤ m (T '' A) := (measure_mono (Set.subset_preimage_image T A)).trans_eq
      (hmp.measure_preimage
        (measurableSet_image_subset_atom hbr hA_meas Set.inter_subset_left).nullMeasurableSet)
    have hint_le : ∫ y in A, (1 - J y) ∂m ≤ 0 := by
      rw [integral_sub (integrable_const _).integrableOn hJ_int.integrableOn,
        show ∫ _ in A, (1 : ℝ) ∂m = m.real A by simp,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hJ_nn)
          hJ_int.aestronglyMeasurable.restrict,
        ← hJ_eq A hA_meas ((hbr.bijOn a).injOn.mono Set.inter_subset_left)]
      exact sub_nonpos.mpr (ENNReal.toReal_mono (measure_ne_top m _) hm_le)
    have hnn : 0 ≤ᵐ[m.restrict A] fun y ↦ 1 - J y :=
      (ae_restrict_mem hA_meas).mono fun _ hy ↦ sub_nonneg.mpr hy.2.le
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn
      ((integrable_const _).sub hJ_int).integrableOn).mp
      (le_antisymm hint_le (integral_nonneg_of_ae hnn))
    have hfalse : ∀ᵐ y ∂(m.restrict A), False := by
      filter_upwards [ae_restrict_mem hA_meas, hae0] with y hy h0
      simp only [Pi.zero_apply, sub_eq_zero] at h0; exact absurd h0.symm hy.2.ne
    simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse
  rw [ae_iff]; refine measure_mono_null (fun y hy ↦ ?_) (measure_iUnion_null ha_null)
  obtain ⟨a, ha⟩ := hP.exists_mem y; exact Set.mem_iUnion.mpr ⟨a, ha, not_le.mp hy⟩

private lemma branchCondProbOf_mul_jacobian_ae_eq {ι : Type*} [Finite ι]
    {T : UnitAddCircle → UnitAddCircle} {P D : ι → Set UnitAddCircle}
    {ψ : ι → UnitAddCircle → UnitAddCircle}
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m]
    (hmp : MeasurePreserving T m m) (hP : Dynamics.IsMeasurablePartition P)
    (hbr : Dynamics.HasMeasurableInverseBranches T P D ψ)
    {J : UnitAddCircle → ℝ} (hJ : IsJacobian T m J) (a : ι) :
    ∀ᵐ x ∂m, Dynamics.branchCondProbOf T P m a x * J (ψ a x) =
      (D a).indicator (fun _ ↦ (1 : ℝ)) x := by
  obtain ⟨hJ_meas, hJ_nn, hJ_eq⟩ := isJacobian_iff.mp hJ
  have hJ_int := integrable_of_isJacobian hP hbr hJ
  have hle_m := map_restrict_le_self hmp (P a)
  have _ := isFiniteMeasure_of_le m hle_m
  have hac := Measure.absolutelyContinuous_of_le hle_m
  have hprod_int : Integrable (fun x ↦ Dynamics.branchCondProbOf T P m a x * J (ψ a x)) m := by
    refine ⟨((Dynamics.measurable_branchCondProbOf T P m a).mul
      (hJ_meas.comp (hbr.measurable_inv a))).aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
    have hae_eq : (fun x ↦ ‖Dynamics.branchCondProbOf T P m a x * J (ψ a x)‖ₑ) =ᵐ[m]
        fun x ↦ ((m.restrict (P a)).map T).rnDeriv m x * ENNReal.ofReal ((J ∘ ψ a) x) := by
      filter_upwards [Measure.rnDeriv_lt_top ((m.restrict (P a)).map T) m] with x hx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg
        (Dynamics.branchCondProbOf_nonneg T P m a x) (hJ_nn _)),
        ENNReal.ofReal_mul (Dynamics.branchCondProbOf_nonneg T P m a x),
        Dynamics.branchCondProbOf_def, ENNReal.ofReal_toReal hx.ne]; rfl
    have h3 : ∫⁻ y in P a, ENNReal.ofReal ((J ∘ ψ a) (T y)) ∂m =
        ∫⁻ y in P a, ENNReal.ofReal (J y) ∂m := setLIntegral_congr_fun (hP.measurableSet a)
      fun y hy ↦ by simp only [Function.comp_apply, hbr.left_inv a hy]
    rw [lintegral_congr_ae hae_eq,
      lintegral_rnDeriv_mul hac (hJ_meas.comp (hbr.measurable_inv a)).ennreal_ofReal.aemeasurable,
      lintegral_map (hJ_meas.comp (hbr.measurable_inv a)).ennreal_ofReal hmp.measurable, h3,
      ← hJ_eq (P a) (hP.measurableSet a) (hbr.bijOn a).injOn]
    exact measure_lt_top m _
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := m)
    (fun _ _ _ ↦ hprod_int.integrableOn)
    (fun _ _ _ ↦ ((integrable_const 1).indicator (hbr.measurableSet_domain a)).integrableOn)
    fun s hs _ ↦ ?_
  have hB_meas : MeasurableSet (P a ∩ T ⁻¹' s) := (hP.measurableSet a).inter (hmp.measurable hs)
  have hTB : T '' (P a ∩ T ⁻¹' s) = D a ∩ s := Set.ext fun x ↦
    ⟨fun ⟨y, ⟨hyP, hys⟩, hyx⟩ ↦ hyx ▸ ⟨hbr.apply_mem_domain a hyP, hys⟩,
      fun ⟨hxD, hxs⟩ ↦ ⟨ψ a x, ⟨hbr.inv_mem_atom a hxD,
        by rwa [Set.mem_preimage, hbr.right_inv a hxD]⟩, hbr.right_inv a hxD⟩⟩
  have hmul_eq : ∫ x in s, Dynamics.branchCondProbOf T P m a x * J (ψ a x) ∂m =
      ∫ y in P a ∩ T ⁻¹' s, J y ∂m := by
    rw [← integral_indicator hs,
      show (fun x ↦ s.indicator (fun z ↦ Dynamics.branchCondProbOf T P m a z * J (ψ a z)) x) =
        fun x ↦ Dynamics.branchCondProbOf T P m a x * s.indicator (J ∘ ψ a) x from
        funext fun x ↦ by by_cases hx : x ∈ s <;> simp [hx],
      Dynamics.integral_branchCondProbOf_mul hmp (P := P) a
        ((hJ_meas.comp (hbr.measurable_inv a)).indicator hs),
      show (fun y ↦ s.indicator (J ∘ ψ a) (T y)) =
        fun y ↦ (T ⁻¹' s).indicator (fun z ↦ J (ψ a (T z))) y from
        funext fun y ↦ by by_cases hy : T y ∈ s <;> simp [hy],
      setIntegral_indicator (hmp.measurable hs)]
    exact setIntegral_congr_fun hB_meas fun y hy ↦ by rw [hbr.left_inv a hy.1]
  rw [hmul_eq, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hJ_nn)
      hJ_int.aestronglyMeasurable.restrict,
    ← hJ_eq (P a ∩ T ⁻¹' s) hB_meas ((hbr.bijOn a).injOn.mono Set.inter_subset_left), hTB,
    setIntegral_indicator (hbr.measurableSet_domain a), setIntegral_const, smul_eq_mul, mul_one,
    Set.inter_comm]; rfl

/-- Jacobian–conditional-probability reciprocity and sum-of-reciprocals identity
(`main.tex:704-706`) for `circleMapOfCoeff V`. -/
theorem isJacobian_reciprocal_branchCondProbOf {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {m : Measure UnitAddCircle} [IsProbabilityMeasure m]
    (hmp : MeasurePreserving (circleMapOfCoeff V) m m) {J : UnitAddCircle → ℝ}
    (hJ : IsJacobian (circleMapOfCoeff V) m J) :
    (∀ᵐ y ∂m, 1 ≤ J y) ∧
      (∀ i : Fin (branchCount V), ∀ᵐ x ∂m,
        Dynamics.branchCondProbOf (circleMapOfCoeff V) (branchPartition V) m i x *
          J (branchInv V i.1 x) = 1) ∧
      (∀ᵐ x ∂m, ∑ i : Fin (branchCount V), (J (branchInv V i.1 x))⁻¹ = 1) := by
  have h1 := isJacobian_ae_one_le hmp (isMeasurablePartition_branchPartition hV)
    (hasMeasurableInverseBranches_branchPartition hV) hJ
  have hmul (i : Fin (branchCount V)) : ∀ᵐ x ∂m,
      Dynamics.branchCondProbOf (circleMapOfCoeff V) (branchPartition V) m i x *
        J (branchInv V i.1 x) = 1 :=
    (branchCondProbOf_mul_jacobian_ae_eq hmp (isMeasurablePartition_branchPartition hV)
      (hasMeasurableInverseBranches_branchPartition hV) hJ i).mono fun x hx ↦ by simpa using hx
  refine ⟨h1, hmul, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ (hmul i).mono fun x hx ↦ eq_inv_of_mul_eq_one_left hx,
    Dynamics.sum_branchCondProbOf_ae_eq_one hmp (isMeasurablePartition_branchPartition hV)]
    with x hrec hsum1
  exact (Finset.sum_congr rfl fun i _ ↦ (hrec i).symm).trans hsum1

private lemma negMulLog_le_one {x : ℝ} (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 := by
  linarith [Real.negMulLog_le_one_sub_self hx]

/-- General **Rokhlin entropy formula** (`teorema[Rokhlin formula]`, `main.tex:710-717`): for any
invariant probability measure `m` of a map `T` on `UnitAddCircle` admitting a generating partition
`P` of measurable inverse-branch domains `(D, ψ)` and a Jacobian `J`, `Real.log ∘ J` is
`m`-integrable and `(kolmogorovSinaiEntropy T m).toReal = ∫ y, Real.log (J y) ∂m`. -/
theorem theorem_rokhlin_formula_of_branches {ι : Type*} [Finite ι]
    {T : UnitAddCircle → UnitAddCircle} {P D : ι → Set UnitAddCircle}
    {ψ : ι → UnitAddCircle → UnitAddCircle}
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m]
    (hmp : MeasurePreserving T m m)
    (hgen : Dynamics.IsGeneratingPartition T m P)
    (hbr : Dynamics.HasMeasurableInverseBranches T P D ψ)
    {J : UnitAddCircle → ℝ} (hJ : IsJacobian T m J) :
    Integrable (fun y ↦ Real.log (J y)) m ∧
      (MeasureTheory.kolmogorovSinaiEntropy T m).toReal = ∫ y, Real.log (J y) ∂m := by
  obtain ⟨hJ_meas, _, _⟩ := isJacobian_iff.mp hJ; have hP := hgen.isMeasurablePartition
  have _ := Fintype.ofFinite ι
  have hlog_nn : ∀ᵐ y ∂m, 0 ≤ Real.log (J y) :=
    (isJacobian_ae_one_le hmp hP hbr hJ).mono fun _ hy ↦ Real.log_nonneg hy
  have hbranch_lint (a : ι) :
      ∫⁻ y in P a, ENNReal.ofReal (Real.log (J y)) ∂m =
        ∫⁻ x, ENNReal.ofReal (Real.negMulLog (Dynamics.branchCondProbOf T P m a x)) ∂m := by
    have hac := Measure.absolutelyContinuous_of_le (map_restrict_le_self hmp (P a))
    have h1 : ∫⁻ y in P a, ENNReal.ofReal (Real.log (J y)) ∂m =
        ∫⁻ y in P a, ENNReal.ofReal (Real.log ((J ∘ ψ a) (T y))) ∂m :=
      setLIntegral_congr_fun (hP.measurableSet a) fun y hy ↦ by
        simp only [Function.comp_apply, hbr.left_inv a hy]
    rw [h1,
      ← lintegral_map (hJ_meas.comp (hbr.measurable_inv a)).log.ennreal_ofReal hmp.measurable,
      ← lintegral_rnDeriv_mul hac
        (hJ_meas.comp (hbr.measurable_inv a)).log.ennreal_ofReal.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top ((m.restrict (P a)).map T) m,
      Dynamics.branchCondProbOf_ae_le_one (P := P) hmp a,
      Dynamics.branchCondProbOf_ae_eq_zero_of_notMem_domain hmp hbr a,
      branchCondProbOf_mul_jacobian_ae_eq hmp hP hbr hJ a] with x hx_top _ hq0 hqJ
    rw [← ENNReal.ofReal_toReal hx_top.ne, ← Dynamics.branchCondProbOf_def T P m a x]
    by_cases hxD : x ∈ D a
    · rw [Set.indicator_of_mem hxD] at hqJ
      change ENNReal.ofReal (Dynamics.branchCondProbOf T P m a x) *
          ENNReal.ofReal (Real.log (J (ψ a x))) = _
      rw [← inv_eq_of_mul_eq_one_right hqJ, Real.log_inv,
        ← ENNReal.ofReal_mul (Dynamics.branchCondProbOf_nonneg T P m a x), Real.negMulLog_def]
      congr 1; ring
    · simp [hq0 hxD, Real.negMulLog_zero]
  have hcov : (⋃ a ∈ (Finset.univ : Finset ι), P a) = Set.univ := by simpa using hP.iUnion_eq_univ
  have hint_log : Integrable (fun y ↦ Real.log (J y)) m := by
    refine ⟨hJ_meas.log.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
    have hae_enorm :
        (fun y ↦ ‖Real.log (J y)‖ₑ) =ᵐ[m] fun y ↦ ENNReal.ofReal (Real.log (J y)) :=
      hlog_nn.mono fun y hy ↦ by dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy]
    rw [lintegral_congr_ae hae_enorm, ← setLIntegral_univ, ← hcov,
      lintegral_biUnion_finset (fun _ _ _ _ hne ↦ hP.pairwise_disjoint hne)
        (fun a _ ↦ hP.measurableSet a)]
    refine ENNReal.sum_lt_top.mpr fun a _ ↦ ?_; rw [hbranch_lint a]
    exact (lintegral_mono_ae (Eventually.of_forall fun x ↦ ENNReal.ofReal_le_one.mpr
      (negMulLog_le_one (Dynamics.branchCondProbOf_nonneg T P m a x)))).trans_lt (by simp)
  refine ⟨hint_log, ?_⟩
  rw [Dynamics.kolmogorovSinaiEntropy_toReal_eq_sum_integral_negMulLog hmp hgen,
    ← setIntegral_univ, ← hcov,
    integral_biUnion_finset Finset.univ (fun a _ ↦ hP.measurableSet a)
      (fun _ _ _ _ hne ↦ hP.pairwise_disjoint hne) (fun _ _ ↦ hint_log.integrableOn)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hq_le1 := Dynamics.branchCondProbOf_ae_le_one (P := P) hmp a
  have hneg_nn : 0 ≤ᵐ[m] fun x ↦ Real.negMulLog (Dynamics.branchCondProbOf T P m a x) :=
    hq_le1.mono fun x hx ↦ Real.negMulLog_nonneg (Dynamics.branchCondProbOf_nonneg T P m a x) hx
  rw [integral_eq_lintegral_of_nonneg_ae hneg_nn (Real.continuous_negMulLog.measurable.comp
      (Dynamics.measurable_branchCondProbOf T P m a)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hlog_nn)
      hint_log.aestronglyMeasurable.restrict, hbranch_lint a]

/-- **Rokhlin entropy formula** (`teorema[Rokhlin formula]`, `main.tex:710-717`) instantiated on
`circleMapOfCoeff V` via the canonical Markov partition `branchPartition V`. -/
theorem theorem_rokhlin_formula {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {m : Measure UnitAddCircle} [IsProbabilityMeasure m]
    (hmp : MeasurePreserving (circleMapOfCoeff V) m m) {J : UnitAddCircle → ℝ}
    (hJ : IsJacobian (circleMapOfCoeff V) m J) :
    Integrable (fun y ↦ Real.log (J y)) m ∧
      (MeasureTheory.kolmogorovSinaiEntropy (circleMapOfCoeff V) m).toReal =
        ∫ y, Real.log (J y) ∂m :=
  theorem_rokhlin_formula_of_branches hmp (isGeneratingPartition_branchPartition hV m)
    (hasMeasurableInverseBranches_branchPartition hV) hJ

@[instance_reducible]
private noncomputable def modNullMeasurableSpace (m : Measure UnitAddCircle)
    (ℱ : MeasurableSpace UnitAddCircle) : MeasurableSpace UnitAddCircle where
  MeasurableSet' A := ∃ B, MeasurableSet[ℱ] B ∧ m (symmDiff A B) = 0
  measurableSet_empty := ⟨∅, ℱ.measurableSet_empty, by simp⟩
  measurableSet_compl s := fun ⟨B, hB, hsym⟩ ↦ ⟨Bᶜ, ℱ.measurableSet_compl B hB, by
    rwa [show symmDiff sᶜ Bᶜ = symmDiff s B from by ext x; simp]⟩
  measurableSet_iUnion f hf := by
    choose B hB_m hB_sym using hf
    refine ⟨⋃ n, B n, ℱ.measurableSet_iUnion B hB_m,
      measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hB_sym)⟩
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx1
    · exact Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hn, fun hBn ↦ hx2 (Set.mem_iUnion.mpr ⟨n, hBn⟩)⟩⟩
    · exact Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hn, fun hfn ↦ hx2 (Set.mem_iUnion.mpr ⟨n, hfn⟩)⟩⟩

/-- Lemma `Partition and Rokhlin formula` (`main.tex:721-729`): if a
`circleMapOfCoeff V`-invariant probability measure `m` does not charge `0`, then it assigns
measure zero to every preimage $a_i$ of `0`, the open arcs `branchOpenArc V` form an $m$-a.e.
partition whose dynamical $\sigma$-algebra generates the Borel $\sigma$-algebra mod $m$-null
sets, `branchPartition V` is `m`-generating, and `m` satisfies Rokhlin's formula. -/
theorem lemma_partition_and_rokhlin_formula {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {m : Measure UnitAddCircle} [IsProbabilityMeasure m]
    (hmp : MeasurePreserving (circleMapOfCoeff V) m m) (hm0 : m {0} = 0) :
    (∀ i : Fin (branchCount V), m {branchInv V i.1 0} = 0) ∧
      Pairwise (Function.onFun Disjoint (branchOpenArc V)) ∧
      m (Set.univ \ ⋃ i : Fin (branchCount V), branchOpenArc V i) = 0 ∧
      (∀ A : Set UnitAddCircle, MeasurableSet A →
        ∃ B : Set UnitAddCircle,
          MeasurableSet[Dynamics.dynamicalSigmaAlgebra (circleMapOfCoeff V) (branchOpenArc V)] B ∧
          m (symmDiff A B) = 0) ∧
      Dynamics.IsGeneratingPartition (circleMapOfCoeff V) m (branchPartition V) ∧
      (∀ {J : UnitAddCircle → ℝ}, IsJacobian (circleMapOfCoeff V) m J →
        Integrable (fun y ↦ Real.log (J y)) m ∧
          (MeasureTheory.kolmogorovSinaiEntropy (circleMapOfCoeff V) m).toReal =
            ∫ y, Real.log (J y) ∂m) := by
  have ha_null (i : Fin (branchCount V)) : m {branchInv V i.1 0} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (by rw [hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet, hm0])
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff.mp hx]
    exact circleMapOfCoeff_branchInv hV i.1 0
  have hdisj : Pairwise (Function.onFun Disjoint (branchOpenArc V)) := fun _ _ hij ↦
    ((isMeasurablePartition_branchPartition hV).pairwise_disjoint hij).mono
      (branchOpenArc_subset_branchPartition V _) (branchOpenArc_subset_branchPartition V _)
  have hcompl_null : m (Set.univ \ ⋃ i : Fin (branchCount V), branchOpenArc V i) = 0 := by
    rw [compl_iUnion_branchOpenArc hV]; exact measure_iUnion_null ha_null
  have hgen_open : ∀ A : Set UnitAddCircle, MeasurableSet A →
      ∃ B : Set UnitAddCircle,
        MeasurableSet[Dynamics.dynamicalSigmaAlgebra (circleMapOfCoeff V) (branchOpenArc V)] B ∧
        m (symmDiff A B) = 0 := fun A hA ↦ by
    have hle : Dynamics.dynamicalSigmaAlgebra (circleMapOfCoeff V) (branchPartition V) ≤
        modNullMeasurableSpace m
          (Dynamics.dynamicalSigmaAlgebra (circleMapOfCoeff V) (branchOpenArc V)) := by
      refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨k, i, rfl⟩
      refine ⟨(circleMapOfCoeff V)^[k] ⁻¹' branchOpenArc V i,
        Dynamics.measurableSet_preimage_iterate_dynamicalSigmaAlgebra
          (circleMapOfCoeff V) (branchOpenArc V) k i, ?_⟩
      rw [← Set.preimage_symmDiff, symmDiff_of_ge (branchOpenArc_subset_branchPartition V i),
        branchPartition_diff_branchOpenArc hV i,
        (MeasurePreserving.iterate hmp k).measure_preimage
          (measurableSet_singleton (branchInv V i.1 0)).nullMeasurableSet]
      exact ha_null i
    exact hle A (by rwa [dynamicalSigmaAlgebra_branchPartition_eq hV])
  exact ⟨ha_null, hdisj, hcompl_null, hgen_open, isGeneratingPartition_branchPartition hV m,
    fun hJ ↦ theorem_rokhlin_formula hV hmp hJ⟩

/-! ### Equilibrium Candidate Measure $\mu = h\nu$ and Lemma 4 (`main.tex:755-794`) -/

/-- Equilibrium candidate measure $\mu := h \nu$ on `UnitAddCircle`, defined via
`Measure.withDensity` against the Ruelle–Perron–Frobenius eigenmeasure `ν` and `h`. -/
noncomputable def eigenEquilibriumMeasure (ν : ProbabilityMeasure UnitAddCircle)
    (h : C(UnitAddCircle, ℝ)) : Measure UnitAddCircle :=
  (ν : Measure UnitAddCircle).withDensity (fun x ↦ ENNReal.ofReal (h x))

lemma eigenEquilibriumMeasure_def (ν : ProbabilityMeasure UnitAddCircle)
    (h : C(UnitAddCircle, ℝ)) :
    eigenEquilibriumMeasure ν h =
      (ν : Measure UnitAddCircle).withDensity (fun x ↦ ENNReal.ofReal (h x)) := by
  rw [eigenEquilibriumMeasure]

@[simp]
lemma eigenEquilibriumMeasure_apply (ν : ProbabilityMeasure UnitAddCircle)
    (h : C(UnitAddCircle, ℝ)) {s : Set UnitAddCircle} (hs : MeasurableSet s) :
    eigenEquilibriumMeasure ν h s =
      ∫⁻ x in s, ENNReal.ofReal (h x) ∂(ν : Measure UnitAddCircle) := by
  rw [eigenEquilibriumMeasure_def, withDensity_apply _ hs]

@[simp]
lemma integral_eigenEquilibriumMeasure (ν : ProbabilityMeasure UnitAddCircle)
    {h : C(UnitAddCircle, ℝ)} (hh_nn : ∀ x, 0 ≤ h x) (φ : UnitAddCircle → ℝ) :
    ∫ x, φ x ∂(eigenEquilibriumMeasure ν h) = ∫ x, h x * φ x ∂(ν : Measure UnitAddCircle) := by
  rw [eigenEquilibriumMeasure_def, integral_withDensity_eq_integral_toReal_smul
    h.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) φ]
  exact integral_congr_ae <| Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hh_nn x), smul_eq_mul]

lemma setIntegral_eigenEquilibriumMeasure (ν : ProbabilityMeasure UnitAddCircle)
    {h : C(UnitAddCircle, ℝ)} (hh_nn : ∀ x, 0 ≤ h x) (s : Set UnitAddCircle)
    (φ : UnitAddCircle → ℝ) :
    ∫ x in s, φ x ∂(eigenEquilibriumMeasure ν h) =
      ∫ x in s, h x * φ x ∂(ν : Measure UnitAddCircle) := by
  rw [eigenEquilibriumMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul' s
    h.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) φ]
  exact integral_congr_ae <| Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hh_nn x), smul_eq_mul]

lemma isProbabilityMeasure_eigenEquilibriumMeasure {ν : ProbabilityMeasure UnitAddCircle}
    {h : C(UnitAddCircle, ℝ)} (hh_nn : ∀ x, 0 ≤ h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1) :
    IsProbabilityMeasure (eigenEquilibriumMeasure ν h) := ⟨by
  rw [eigenEquilibriumMeasure_apply ν h MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall hh_nn), hh_int,
    ENNReal.ofReal_one]⟩

private noncomputable def normalizedPot {T : UnitAddCircle → UnitAddCircle}
    (hT : InFamilyF T) (f h : C(UnitAddCircle, ℝ)) (hh_pos : ∀ x, 0 < h x) (χ : ℝ) :
    C(UnitAddCircle, ℝ) :=
  let hT_cont : Continuous T :=
    let ⟨_, _, hV, hEq⟩ := inFamilyF_iff.mp hT; hEq ▸ continuous_circleMapOfCoeff hV
  ⟨fun x ↦ f x + Real.log (h x) - Real.log (h (T x)) - Real.log χ,
    ((f.continuous.add (h.continuous.log fun x ↦ (hh_pos x).ne')).sub
      ((h.continuous.comp hT_cont).log fun _ ↦ (hh_pos _).ne')).sub continuous_const⟩

private lemma transferOp_normalizedPot_eq {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (hT : InFamilyF (circleMapOfCoeff V))
    (f h : C(UnitAddCircle, ℝ)) (hh_pos : ∀ x, 0 < h x) {χ : ℝ} (hχ_pos : 0 < χ)
    (φ : C(UnitAddCircle, ℝ)) (x : UnitAddCircle) :
    transferOp hT (normalizedPot hT f h hh_pos χ) φ x =
      (χ * h x)⁻¹ * transferOp hT f ⟨fun y ↦ h y * φ y, h.continuous.mul φ.continuous⟩ x := by
  rw [transferOp_apply, transferOp_apply, transferOpFun_eq_sum hV, transferOpFun_eq_sum hV,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [normalizedPot]
  rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log (hh_pos _),
    circleMapOfCoeff_branchInv hV i.1 x, Real.exp_log (hh_pos x), Real.exp_log hχ_pos]
  have hhx := (hh_pos x).ne'; have hχ := hχ_pos.ne'; field_simp [hhx, hχ]

private lemma integral_transferOp_normalizedPot {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) (hT : InFamilyF (circleMapOfCoeff V))
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (φ : C(UnitAddCircle, ℝ)) :
    ∫ x, transferOp hT (normalizedPot hT f h hh_pos χ) φ x ∂(eigenEquilibriumMeasure ν h) =
      ∫ x, φ x ∂(eigenEquilibriumMeasure ν h) := by
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ (hh_pos x).le
  rw [integral_eigenEquilibriumMeasure ν hh_nn, integral_eigenEquilibriumMeasure ν hh_nn]
  let hφ : C(UnitAddCircle, ℝ) := ⟨fun y ↦ h y * φ y, h.continuous.mul φ.continuous⟩
  have hintegrand : (fun x ↦ h x * transferOp hT (normalizedPot hT f h hh_pos χ) φ x) =
      fun x ↦ χ⁻¹ * transferOp hT f hφ x := funext fun x ↦ by
    rw [transferOp_normalizedPot_eq hV hT f h hh_pos hχ_pos φ x]
    dsimp only [hφ]; field_simp [(hh_pos x).ne', hχ_pos.ne']
  rw [hintegrand, integral_const_mul,
    ← integral_transferDualMeasure hT f (ν : Measure UnitAddCircle) hφ, hν_eig,
    integral_smul_measure, ENNReal.toReal_ofReal hχ_pos.le, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hχ_pos.ne', one_mul]; rfl

private lemma transferOp_comp_mul {V : ℝ → ℝ} {σ : ℝ} (hV : IsIndifferentExpandingCoeff V σ)
    (hT : InFamilyF (circleMapOfCoeff V)) (p α β : C(UnitAddCircle, ℝ)) :
    transferOp hT p ⟨fun y ↦ α (circleMapOfCoeff V y) * β y,
      (α.continuous.comp (continuous_circleMapOfCoeff hV)).mul β.continuous⟩ =
      ⟨fun x ↦ α x * transferOp hT p β x, α.continuous.mul (transferOp hT p β).continuous⟩ := by
  ext x; dsimp only [ContinuousMap.coe_mk]
  rw [transferOp_apply, transferOp_apply, transferOpFun_eq_sum hV,
    transferOpFun_eq_sum hV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [ContinuousMap.coe_mk]; rw [circleMapOfCoeff_branchInv hV i.1 x]; ring

lemma measurePreserving_eigenEquilibriumMeasure {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {hT : InFamilyF (circleMapOfCoeff V)}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (hh_eig : transferOp hT f h = χ • h) :
    MeasurePreserving (circleMapOfCoeff V) (eigenEquilibriumMeasure ν h)
      (eigenEquilibriumMeasure ν h) := by
  let μ := eigenEquilibriumMeasure ν h; have hT_cont := continuous_circleMapOfCoeff hV
  have _ := isProbabilityMeasure_eigenEquilibriumMeasure (fun x ↦ (hh_pos x).le) hh_int
  have _ := Measure.isFiniteMeasure_map μ (circleMapOfCoeff V)
  refine ⟨hT_cont.measurable, Measure.ext_of_integral_eq_on_compactlySupported fun ψ ↦ ?_⟩
  let ψc : C(UnitAddCircle, ℝ) := ψ.toContinuousMap
  change ∫ x, ψc x ∂(Measure.map (circleMapOfCoeff V) μ) = ∫ x, ψc x ∂μ
  rw [integral_map hT_cont.measurable.aemeasurable ψc.continuous.aestronglyMeasurable]
  have hL1 : transferOp hT (normalizedPot hT f h hh_pos χ) 1 = 1 := by
    ext x; rw [transferOp_normalizedPot_eq hV hT f h hh_pos hχ_pos 1 x,
      show (⟨fun y ↦ h y * (1 : C(UnitAddCircle, ℝ)) y,
        h.continuous.mul continuous_const⟩ : C(UnitAddCircle, ℝ)) = h from by ext y; simp, hh_eig]
    exact inv_mul_cancel₀ (mul_pos hχ_pos (hh_pos x)).ne'
  let ψT : C(UnitAddCircle, ℝ) := ⟨fun y ↦ ψc (circleMapOfCoeff V y) * (1 : C(UnitAddCircle, ℝ))
    y, (ψc.continuous.comp hT_cont).mul continuous_const⟩
  have hLψT : transferOp hT (normalizedPot hT f h hh_pos χ) ψT = ψc := by
    rw [transferOp_comp_mul hV hT _ ψc 1, hL1]; ext x; simp
  rw [show ∫ x, ψc (circleMapOfCoeff V x) ∂μ = ∫ x, ψT x ∂μ from by congr 1; ext x; simp [ψT],
    ← integral_transferOp_normalizedPot hV hT hχ_pos hh_pos hν_eig ψT, hLψT]

private lemma eigenEquilibriumMeasure_null_zero_preimages {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {hT : InFamilyF (circleMapOfCoeff V)}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (hh_eig : transferOp hT f h = χ • h) :
    let μ := eigenEquilibriumMeasure ν h
    μ {0} = 0 ∧ ∀ i : Fin (branchCount V), μ {branchInv V i.1 0} = 0 := by
  let T := circleMapOfCoeff V; let μ := eigenEquilibriumMeasure ν h
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ (hh_pos x).le
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_eigenEquilibriumMeasure hh_nn hh_int
  have hmp := measurePreserving_eigenEquilibriumMeasure hV hχ_pos hh_pos hh_int hν_eig hh_eig
  have hT_cont := continuous_circleMapOfCoeff hV
  have ha_inj : ∀ i j : Fin (branchCount V), branchInv V i.1 0 = branchInv V j.1 0 → i = j :=
    fun i j hij ↦ (bijOn_branchInv hV 0).injOn (Set.mem_univ i) (Set.mem_univ j) hij
  have hpre_eq : T ⁻¹' {(0 : UnitAddCircle)} =
      ⋃ i : Fin (branchCount V), {branchInv V i.1 0} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    exact ⟨fun hy ↦ let ⟨i, _, hi⟩ := (bijOn_branchInv hV 0).2.2 hy; ⟨i, hi.symm⟩,
      fun ⟨i, hy⟩ ↦ hy ▸ circleMapOfCoeff_branchInv hV i.1 0⟩
  have hge2 := branchCount_ge_two hV; let i0 : Fin (branchCount V) := ⟨0, by omega⟩
  have ha0 : branchInv V i0.1 0 = 0 := by simp [i0, branchInv_zero_eq, invLiftOfCoeff_zero_eq hV]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (branchCount V))))
      fun (i : Fin (branchCount V)) ↦ ({branchInv V i.1 0} : Set UnitAddCircle) :=
    fun i _ j _ hij ↦ Set.disjoint_singleton.mpr fun heq ↦ hij (ha_inj i j heq)
  have hsum_real : μ.real {0} = ∑ i : Fin (branchCount V), μ.real {branchInv V i.1 0} := by
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
      show (⋃ i ∈ (Finset.univ : Finset (Fin (branchCount V))), {branchInv V i.1 0}) =
        T ⁻¹' {(0 : UnitAddCircle)} by rw [hpre_eq]; ext; simp]
    exact (congrArg ENNReal.toReal (hmp.measure_preimage
      (measurableSet_singleton (0 : UnitAddCircle)).nullMeasurableSet)).symm
  have hother_null (i : Fin (branchCount V)) (hi : i ≠ i0) : μ {branchInv V i.1 0} = 0 := by
    have hsum0 : ∑ j ∈ Finset.univ.erase i0, μ.real {branchInv V j.1 0} = 0 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun j ↦ μ.real {branchInv V j.1 0})
        (Finset.mem_univ i0)
      rw [ha0] at hsp; linarith
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp <| (Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ measureReal_nonneg).mp hsum0 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hμ0 : μ {0} = 0 := by
    let i1 : Fin (branchCount V) := ⟨1, by omega⟩
    have hi1_ne : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i1, i0] at this
    let a1 : UnitAddCircle := branchInv V i1.1 0
    have hdist_pos : 0 < dist a1 0 :=
      dist_pos.mpr fun h ↦ hi1_ne (ha_inj i1 i0 (h.trans ha0.symm))
    let ψ : C(UnitAddCircle, ℝ) :=
      ⟨fun x ↦ dist x 0 / dist a1 0, (continuous_id.dist continuous_const).div_const _⟩
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ1 : ψ a1 = 1 := div_self hdist_pos.ne'
    let g : ℕ → C(UnitAddCircle, ℝ) := fun n ↦
      ⟨fun x ↦ max 0 (1 - ((n + 1 : ℕ) : ℝ) * dist x 0), continuous_const.max
        (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const)))⟩
    have hg_mul_bound (φ : C(UnitAddCircle, ℝ)) (n : ℕ) (w z : UnitAddCircle) :
        ‖g n w * φ z‖ ≤ ‖φ‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact (mul_le_mul (max_le zero_le_one (sub_le_self _ (by positivity)))
        (φ.norm_coe_le_norm z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hg_tend (x : UnitAddCircle) : Tendsto (fun n ↦ g n x) atTop
        (𝓝 (({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator (fun _ ↦ (1 : ℝ)) x)) := by
      by_cases hx0 : x = 0
      · subst hx0; simp [g]
      · rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hx0)]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist x 0)
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
          max_eq_left (sub_nonpos.mpr ((div_lt_iff₀ (dist_pos.mpr hx0)).mp
            (hN.trans (Nat.cast_lt.mpr (by omega)))).le)
    let Lψ := transferOp hT (normalizedPot hT f h hh_pos χ) ψ
    have hid (n : ℕ) : ∫ y, g n (T y) * ψ y ∂μ = ∫ x, g n x * Lψ x ∂μ := by
      have hint := integral_transferOp_normalizedPot hV hT hχ_pos hh_pos hν_eig
        ⟨fun y ↦ g n (T y) * ψ y, ((g n).continuous.comp hT_cont).mul ψ.continuous⟩
      rw [transferOp_comp_mul hV hT _ (g n) ψ] at hint; exact hint.symm
    have hlhs_tend : Tendsto (fun n ↦ ∫ y, g n (T y) * ψ y ∂μ) atTop (𝓝 (0 : ℝ)) := by
      have hdiff_null : μ (T ⁻¹' {(0 : UnitAddCircle)} \ {(0 : UnitAddCircle)}) = 0 :=
        measure_mono_null (fun y ⟨hy1, hy2⟩ ↦ by
            obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hpre_eq ▸ hy1)
            exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨fun e ↦ hy2 <| by
              simpa [e, ha0] using hi, Finset.mem_univ i⟩, hi⟩)
          ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun i hi ↦
            hother_null i (Finset.mem_erase.mp hi).1)
      have hae_diff : ∀ᵐ y ∂μ, y ∉ T ⁻¹' {(0 : UnitAddCircle)} \ {(0 : UnitAddCircle)} := by
        rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hdiff_null
      have hae : (fun y ↦ (T ⁻¹' {(0 : UnitAddCircle)}).indicator (fun _ ↦ (1 : ℝ)) y * ψ y) =ᵐ[μ]
          0 := hae_diff.mono fun y hy ↦ by
        by_cases hy0 : y = 0
        · simp [hy0, hψ0]
        · simp [Set.indicator_of_notMem fun h ↦ hy ⟨h, hy0⟩]
      rw [← show ∫ y, (T ⁻¹' {(0 : UnitAddCircle)}).indicator (fun _ ↦ (1 : ℝ)) y * ψ y ∂μ = 0 by
          rw [integral_congr_ae hae]; simp]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖ψ‖)
        (fun n ↦ (((g n).continuous.comp hT_cont).mul ψ.continuous).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ Eventually.of_forall fun y ↦ hg_mul_bound ψ n (T y) y)
        (Eventually.of_forall fun y ↦ (hg_tend (T y)).mul_const (ψ y))
    have hrhs_tend : Tendsto (fun n ↦ ∫ x, g n x * Lψ x ∂μ) atTop
        (𝓝 (Lψ 0 * μ.real {(0 : UnitAddCircle)})) := by
      rw [← show ∫ x, ({(0 : UnitAddCircle)} : Set UnitAddCircle).indicator
            (fun _ ↦ Lψ 0) x ∂μ = Lψ 0 * μ.real {(0 : UnitAddCircle)} by
          rw [integral_indicator (measurableSet_singleton 0), setIntegral_const,
            smul_eq_mul, mul_comm]]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖Lψ‖)
        (fun n ↦ ((g n).continuous.mul Lψ.continuous).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ Eventually.of_forall fun x ↦ hg_mul_bound Lψ n x x)
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x = 0
      · subst hx; simpa using (hg_tend 0).mul_const (Lψ 0)
      · simpa [hx] using (hg_tend x).mul_const (Lψ x)
    have hprod0 := tendsto_nhds_unique (hrhs_tend.congr fun n ↦ (hid n).symm) hlhs_tend
    have hLψ0_pos : 0 < Lψ 0 := by
      dsimp [Lψ]; rw [transferOp_normalizedPot_eq hV hT f h hh_pos hχ_pos ψ 0, transferOp_apply,
        transferOpFun_eq_sum hV]
      refine mul_pos (inv_pos.mpr (mul_pos hχ_pos (hh_pos 0)))
        (Finset.sum_pos' (fun i _ ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg (hh_nn _)
          (div_nonneg dist_nonneg hdist_pos.le))) ⟨i1, Finset.mem_univ i1, ?_⟩)
      simpa [a1, hψ1] using mul_pos (Real.exp_pos _) (hh_pos a1)
    exact (measureReal_eq_zero_iff (measure_ne_top μ {0})).mp
      ((mul_eq_zero.mp hprod0).resolve_left hLψ0_pos.ne')
  exact ⟨hμ0, fun i ↦ if hi : i = i0 then by subst hi; rwa [ha0] else hother_null i hi⟩

private lemma eigenEquilibriumMeasure_isJacobian {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {hT : InFamilyF (circleMapOfCoeff V)}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle)) :
    IsJacobian (circleMapOfCoeff V) (eigenEquilibriumMeasure ν h)
      (fun y ↦ χ * (h (circleMapOfCoeff V y) / h y) * Real.exp (-f y)) := by
  let T := circleMapOfCoeff V; let μ := eigenEquilibriumMeasure ν h
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ (hh_pos x).le
  have _ := isProbabilityMeasure_eigenEquilibriumMeasure hh_nn hh_int
  have hT_cont := continuous_circleMapOfCoeff hV
  let J : UnitAddCircle → ℝ := fun y ↦ χ * (h (T y) / h y) * Real.exp (-f y)
  have hJ_cont : Continuous J :=
    (continuous_const.mul ((h.continuous.comp hT_cont).div h.continuous
      fun x ↦ (hh_pos x).ne')).mul (Real.continuous_exp.comp f.continuous.neg)
  have hJ_nn : ∀ y, 0 ≤ J y := fun y ↦
    mul_nonneg (mul_nonneg hχ_pos.le (div_nonneg (hh_nn _) (hh_pos y).le)) (Real.exp_pos _).le
  have hJ_int : Integrable J μ :=
    hJ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine isJacobian_iff.mpr ⟨hJ_cont.measurable, hJ_nn, fun A hA_meas hA_inj ↦ ?_⟩
  let ν₀ : Measure UnitAddCircle := (ν : Measure UnitAddCircle)
  let μs : Fin (branchCount V) → Measure UnitAddCircle := fun i ↦ Measure.map (branchInv V i.1) ν₀
  let σ₀ : Measure UnitAddCircle := ν₀ + Measure.sum μs
  have _ : IsFiniteMeasure σ₀ := ⟨by
    simp only [σ₀, add_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    exact ENNReal.add_lt_top.mpr ⟨measure_lt_top ν₀ _, ENNReal.sum_lt_top.mpr fun i _ ↦ by
      rw [Measure.map_apply (measurable_branchInv hV i.1) MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top ν₀ _⟩⟩
  have h1A_int : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) σ₀ :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  choose g _ hg_le hg_cont _ using fun n : ℕ ↦
    MeasureTheory.Integrable.exists_hasCompactSupport_lintegral_sub_le h1A_int
      (pow_ne_zero n (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0))
  have htend_eLp : Tendsto (fun n ↦ eLpNorm (g n - A.indicator (fun _ ↦ (1 : ℝ))) 1 σ₀)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
      (fun _ ↦ bot_le) fun n ↦ by
        rw [eLpNorm_one_eq_lintegral_eNorm]
        · exact (lintegral_mono fun x ↦ le_of_eq (eNorm_sub_rev _ _)).trans (hg_le n)
        · exact (hg_cont n).aestronglyMeasurable.sub h1A_int.aestronglyMeasurable
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero htend_eLp).exists_seq_tendsto_ae
  let ψ : ℕ → C(UnitAddCircle, ℝ) := fun k ↦ ⟨fun x ↦ max 0 (min 1 (g (ns k) x)),
    continuous_const.max (continuous_const.min (hg_cont (ns k)))⟩
  have hψ_bounds (k : ℕ) (x : UnitAddCircle) : 0 ≤ ψ k x ∧ ψ k x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ_ae_σ : ∀ᵐ x ∂σ₀, Tendsto (fun k ↦ ψ k x) atTop
      (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) x)) := hns_ae.mono fun x hx ↦ by
    rw [← show max 0 (min 1 (A.indicator (fun _ ↦ (1 : ℝ)) x)) =
        A.indicator (fun _ ↦ (1 : ℝ)) x from by by_cases hxA : x ∈ A <;> simp [hxA]]
    exact (continuous_const.max (continuous_const.min continuous_id)).continuousAt.tendsto.comp hx
  have hψ_ae_μ : ∀ᵐ x ∂μ,
      Tendsto (fun k ↦ ψ k x) atTop (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) x)) :=
    (withDensity_absolutelyContinuous ν₀ _) (ae_mono (fun _ ↦ le_self_add) hψ_ae_σ)
  obtain ⟨t, hsub_t, ht_meas, ht_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hψ_ae_σ)
  have hψ_branch_ae (i : Fin (branchCount V)) : ∀ᵐ x ∂ν₀,
      Tendsto (fun k ↦ ψ k (branchInv V i.1 x)) atTop
        (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) (branchInv V i.1 x))) := by
    have hmap_t0 : ν₀ (branchInv V i.1 ⁻¹' t) = 0 := by
      rw [← Measure.map_apply (measurable_branchInv hV i.1) ht_meas]
      exact le_antisymm (((Measure.le_add_left (Measure.le_sum μs i)) t).trans ht_null.le) bot_le
    rw [ae_iff]
    exact measure_mono_null (fun x (hx : _) ↦ hsub_t (a := branchInv V i.1 x) hx) hmap_t0
  have hLψ_tend_μ : ∀ᵐ x ∂μ, Tendsto (fun k ↦ transferOp hT 0 (ψ k) x) atTop
      (𝓝 ((T '' A).indicator (fun _ ↦ (1 : ℝ)) x)) := by
    refine (withDensity_absolutelyContinuous ν₀ _) ?_
    filter_upwards [ae_all_iff.mpr hψ_branch_ae] with x hx
    have heq_sum (k : ℕ) : transferOp hT 0 (ψ k) x =
        ∑ i : Fin (branchCount V), ψ k (branchInv V i.1 x) := by
      rw [transferOp_apply, transferOpFun_eq_sum hV]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have hlim_ind : ∑ i : Fin (branchCount V),
        A.indicator (fun _ ↦ (1 : ℝ)) (branchInv V i.1 x) =
        (T '' A).indicator (fun _ ↦ (1 : ℝ)) x := by
      by_cases hxTA : x ∈ T '' A
      · have hxTA' := hxTA; obtain ⟨y, hyA, hyx⟩ := hxTA
        obtain ⟨i₀, _, hi₀⟩ := (bijOn_branchInv hV x).2.2 hyx; dsimp only at hi₀
        rw [Set.indicator_of_mem hxTA',
          Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
        · rw [hi₀, Set.indicator_of_mem hyA]
        · exact Set.indicator_of_notMem (fun hiA ↦ hii₀ ((bijOn_branchInv hV x).injOn
            (Set.mem_univ i) (Set.mem_univ i₀) (hA_inj hiA (hi₀ ▸ hyA)
              ((circleMapOfCoeff_branchInv hV i.1 x).trans
                (circleMapOfCoeff_branchInv hV i₀.1 x).symm)))) _
      · rw [Set.indicator_of_notMem hxTA]
        exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
          (fun hiA ↦ hxTA ⟨branchInv V i.1 x, hiA, circleMapOfCoeff_branchInv hV i.1 x⟩) _
    simp_rw [heq_sum]; rw [← hlim_ind]; exact tendsto_finsetSum Finset.univ fun i _ ↦ hx i
  have hid_k (k : ℕ) : ∫ y, J y * ψ k y ∂μ = ∫ x, transferOp hT 0 (ψ k) x ∂μ := by
    let u : C(UnitAddCircle, ℝ) :=
      ⟨fun y ↦ h (T y) * Real.exp (-f y) * ψ k y, ((h.continuous.comp hT_cont).mul
        (Real.continuous_exp.comp f.continuous.neg)).mul (ψ k).continuous⟩
    have hu_eq : (fun y ↦ h y * (J y * ψ k y)) = fun y ↦ χ * u y := funext fun y ↦ by
      dsimp [J, u]; have hhy := (hh_pos y).ne'; field_simp [hhy]
    have hLu_eq : transferOp hT f u = ⟨fun x ↦ h x * transferOp hT 0 (ψ k) x,
        h.continuous.mul (transferOp hT 0 (ψ k)).continuous⟩ := by
      ext x; dsimp only [ContinuousMap.coe_mk]
      rw [transferOp_apply, transferOp_apply, transferOpFun_eq_sum hV,
        transferOpFun_eq_sum hV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [u, ContinuousMap.coe_mk, T]
      rw [circleMapOfCoeff_branchInv hV i.1 x, ContinuousMap.zero_apply, Real.exp_zero, one_mul,
        Real.exp_neg]
      have hpos := (Real.exp_pos (f (branchInv V i.1 x))).ne'; field_simp [hpos]
    have hν_int_u : χ * ∫ y, u y ∂ν₀ = ∫ x, transferOp hT f u x ∂ν₀ := by
      rw [← integral_transferDualMeasure hT f ν₀ u, hν_eig, integral_smul_measure,
        ENNReal.toReal_ofReal hχ_pos.le, smul_eq_mul]
    rw [integral_eigenEquilibriumMeasure ν hh_nn, hu_eq, integral_const_mul, hν_int_u, hLu_eq]
    exact (integral_eigenEquilibriumMeasure ν hh_nn (fun x ↦ transferOp hT 0 (ψ k) x)).symm
  have hlhs_tend : Tendsto (fun k ↦ ∫ y, J y * ψ k y ∂μ) atTop (𝓝 (∫ y in A, J y ∂μ)) := by
    rw [← integral_indicator hA_meas, ← show (fun y ↦ J y * A.indicator (fun _ ↦ (1 : ℝ)) y) =
        A.indicator J from funext fun y ↦ by by_cases hy : y ∈ A <;> simp [hy]]
    refine tendsto_integral_of_dominated_convergence J
      (fun k ↦ (hJ_cont.mul (ψ k).continuous).aestronglyMeasurable) hJ_int
      (fun k ↦ Eventually.of_forall fun y ↦ ?_)
      (hψ_ae_μ.mono fun _ hy ↦ tendsto_const_nhds.mul hy)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hJ_nn y) (hψ_bounds k y).1)]
    exact mul_le_of_le_one_right (hJ_nn y) (hψ_bounds k y).2
  have hrhs_tend : Tendsto (fun k ↦ ∫ x, transferOp hT 0 (ψ k) x ∂μ) atTop
      (𝓝 (μ.real (T '' A))) := by
    have hTA_meas : MeasurableSet (T '' A) := by
      rw [show A = ⋃ i : Fin (branchCount V), A ∩ branchPartition V i from by
          ext y; simp [(isMeasurablePartition_branchPartition hV).exists_mem y], Set.image_iUnion]
      exact MeasurableSet.iUnion fun i ↦ measurableSet_image_subset_atom
        (hasMeasurableInverseBranches_branchPartition hV) (hA_meas.inter
          ((isMeasurablePartition_branchPartition hV).measurableSet i)) Set.inter_subset_right
    rw [← show ∫ x, (T '' A).indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real (T '' A) by
        rw [integral_indicator hTA_meas, setIntegral_const, smul_eq_mul, mul_one]]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (branchCount V : ℝ))
      (fun k ↦ (transferOp hT 0 (ψ k)).continuous.aestronglyMeasurable) (integrable_const _)
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) hLψ_tend_μ
    rw [transferOp_apply, transferOpFun_eq_sum hV, Real.norm_eq_abs, abs_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hψ_bounds k _).1)]
    exact (Finset.sum_le_sum fun i _ ↦ by simpa using (hψ_bounds k _).2).trans_eq (by simp)
  have hofReal := congrArg ENNReal.ofReal
    (tendsto_nhds_unique hrhs_tend (hlhs_tend.congr fun k ↦ hid_k k))
  rw [ofReal_integral_eq_lintegral_ofReal hJ_int.integrableOn (Eventually.of_forall hJ_nn),
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ (T '' A))] at hofReal
  dsimp only [T, μ, J] at hofReal; exact hofReal

/-- Lemma 4 (`lem: lem 4`, `main.tex:755-794`): the measure $\mu := h\nu$ is a $T$-invariant
probability measure assigning zero mass to `0` and all its preimages $a_i$, and its Jacobian
is $J_\mu(T) = \chi \frac{h \circ T}{h} e^{-f}$. -/
theorem lemma_4_eigenmeasure_jacobian {V : ℝ → ℝ} {σ : ℝ}
    (hV : IsIndifferentExpandingCoeff V σ) {hT : InFamilyF (circleMapOfCoeff V)}
    {f h : C(UnitAddCircle, ℝ)} {ν : ProbabilityMeasure UnitAddCircle} {χ : ℝ}
    (hχ_pos : 0 < χ) (hh_pos : ∀ x, 0 < h x)
    (hh_int : ∫ x, h x ∂(ν : Measure UnitAddCircle) = 1)
    (hν_eig : transferDualMeasure hT f (ν : Measure UnitAddCircle) =
      ENNReal.ofReal χ • (ν : Measure UnitAddCircle))
    (hh_eig : transferOp hT f h = χ • h) :
    let T := circleMapOfCoeff V
    let μ := eigenEquilibriumMeasure ν h
    IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ μ {0} = 0 ∧
      (∀ i : Fin (branchCount V), μ {branchInv V i.1 0} = 0) ∧
      IsJacobian T μ (fun y ↦ χ * (h (T y) / h y) * Real.exp (-f y)) :=
  let ⟨hμ0, hμa⟩ :=
    eigenEquilibriumMeasure_null_zero_preimages hV hχ_pos hh_pos hh_int hν_eig hh_eig
  ⟨isProbabilityMeasure_eigenEquilibriumMeasure (fun x ↦ (hh_pos x).le) hh_int,
    measurePreserving_eigenEquilibriumMeasure hV hχ_pos hh_pos hh_int hν_eig hh_eig,
    hμ0, hμa, eigenEquilibriumMeasure_isJacobian hV hχ_pos hh_pos hh_int hν_eig⟩

end Papers.arxiv_2111_12882

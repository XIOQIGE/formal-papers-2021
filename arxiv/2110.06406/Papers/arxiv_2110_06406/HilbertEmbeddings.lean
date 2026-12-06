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

public import Papers.arxiv_2110_06406.PartitionSpaces
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Embeddings and Equivalence of Norms for Cracked-Beam Hilbert Spaces

Completes Section 3 of S. Gutman, J. Ha, and S. Shon,
*Variational setting for cracked beams and shallow arches* (arXiv:2110.06406v1), building on
`Papers.arxiv-2110.06406.PartitionSpaces`.

## Main declarations

* `Papers.arxiv_2110_06406.VSpace.valL2`, `VSpace.deriv1L2`, `VSpace.deriv2L2`: global
  `L²(0, π)` views of `u`, `u'`, and `u''`.
* `Papers.arxiv_2110_06406.VSpace.integral_deriv2_eq_evalDeriv1_sub_sum_jump`,
  `VSpace.abs_evalDeriv1_sub_le_integral_add_sum`, `VSpace.abs_evalDeriv1_sub_le`: piecewise
  FTC `\eqref{hilbert:eq50}` and derivative oscillation bound `\eqref{hilbert:eq52}`.
* `Papers.arxiv_2110_06406.VSpace.supNormVal`, `VSpace.supNormDeriv1`,
  `VSpace.supNormDeriv1_eq_iSup_norm_repDeriv1L`, `VSpace.norm_deriv2H_le`,
  `VSpace.deriv1SupConst`, `VSpace.supNormDeriv1_le_deriv1SupConst_mul`,
  `VSpace.supNormDeriv1_le_mul_norm`, `VSpace.norm_deriv1H_le_mul_norm`,
  `VSpace.lipschitzOnWith_evalVal`, `VSpace.supNormVal_le_mul_norm`,
  `VSpace.norm_valH_le_mul_norm`, `VSpace.cubicSlopeWitness`: supremum norms, Sobolev
  bounds `\eqref{hilbert:eq40}`–`\eqref{hilbert:eq47}`, and omitted-constant witness.
* `Papers.arxiv_2110_06406.VSpace.normN1`, `VSpace.normN2`, `VSpace.norm_equiv_normN2`,
  `VSpace.norm_equiv_normN1`, `VSpace.normN1_equiv_normN2`, `VSpace.toSubmoduleCLE`,
  `VSpace.instCompleteSpace`: equivalence of norms and completeness of `VSpace P`.
* `Papers.arxiv_2110_06406.IntervalOpen0Pi`, `embedW1p0`, `embedH`, `isCompactOperator_embedW1p0`,
  `isCompactOperator_embedH`, `denseRange_embedW1p0`, `denseRange_embedH`,
  `not_finiteDimensional_hSpace`, `embedDualH`, `embedDualH_injective`, `denseRange_embedDualH`:
  compact dense embeddings and Gelfand triple `V ↪ H ↪ V'`.

## Source correspondence

* `g37ar.tex`: `\label{hilbert:eq50}`, `\label{hilbert:lemma12}`
  (`\label{hilbert:eq40}`–`\label{hilbert:eq47}`),
  `\label{hilbert:lemma16}` (i), (iii), and Gelfand triple
  `V ⊂ H ⊂ V'`.

## Formalization Notes

* `g37ar.tex` (`arXiv:2110.06406v1`):
  the second inequality omits the constant factor `c` established in `\eqref{hilbert:eq52}`;
  `VSpace.cubicSlopeWitness` violates `supNormDeriv1 ≤ ‖u‖` for every `m : ℕ` and
  `P : CrackPartition m`, while `VSpace.supNormDeriv1_le_mul_norm` proves the repaired bound
  with constant factor `√(π + m)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Real Topology

namespace Papers.arxiv_2110_06406

open TauCeti

private local instance instFactOneLeTwoEmb : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

private local instance instFiniteIoo0PiEmb :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private local instance instFiniteSubinterval {m : ℕ} (P : CrackPartition m)
    (i : Fin (m + 1)) : IsFiniteMeasure (volume.restrict (P.subinterval i)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private local instance instFiniteSubintervalOpens {m : ℕ} (P : CrackPartition m)
    (i : Fin (m + 1)) :
    IsFiniteMeasure (volume.restrict ((P.subintervalOpens i : Opens ℝ) : Set ℝ)) :=
  ⟨by simp [CrackPartition.subintervalOpens]⟩

/-! ### Section 1: Global `L²(0, π)` Derivative Views, Piecewise FTC, and Oscillation Bound -/

namespace VSpace

section GlobalViewsAndFTC

variable {m : ℕ} {P : CrackPartition m}
private theorem repValL_eq_intervalRep (i : Fin (m + 1)) (u : PiecewiseH2 P) :
    repValL P i u = TauCeti.W1p.intervalRepresentativeL (p := 2) (P.node_lt_succ i)
      (TauCeti.Wkp.lowerOrder 1 (u i).wkp) := by
  change TauCeti.W1p.intervalRepresentativeL (p := 2) (P.node_lt_succ i)
    (TauCeti.Wkp.lowerOrderL 1 (u i).wkp) = _
  exact congrArg (TauCeti.W1p.intervalRepresentativeL (p := 2) (P.node_lt_succ i))
    (TauCeti.Wkp.lowerOrderL_apply 1 (u i).wkp)
private theorem repDeriv1L_eq_derivIntervalRep (i : Fin (m + 1)) (u : PiecewiseH2 P) :
    repDeriv1L P i u = TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) (P.node_lt_succ i)
      (u i).wkp := rfl
private lemma intervalIntegral_congr_ae_subinterval {i : Fin (m + 1)} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (P.subinterval i)] g) {s t : ℝ}
    (hs : s ∈ P.closedSubinterval i) (ht : t ∈ P.closedSubinterval i) :
    ∫ x in s..t, f x = ∫ x in s..t, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hfg,
    volume.ae_ne (P.node i.castSucc), volume.ae_ne (P.node i.succ)] with x hx hne1 hne2 hxu
  have hxIcc := (uIoc_subset_uIcc.trans (ordConnected_Icc.uIcc_subset hs ht)) hxu
  exact hx ⟨lt_of_le_of_ne hxIcc.1 hne1.symm, lt_of_le_of_ne hxIcc.2 hne2⟩
private lemma integral_deriv1H_subinterval_eq (u : VSpace P) {i : Fin (m + 1)} {s t : ℝ}
    (hs : s ∈ P.closedSubinterval i) (ht : t ∈ P.closedSubinterval i) :
    ∫ x in s..t, (u.deriv1H i : ℝ → ℝ) x =
      repValL P i u.toPiecewiseH2 ⟨t, ht⟩ - repValL P i u.toPiecewiseH2 ⟨s, hs⟩ := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2)
    (P.node_lt_succ i) (TauCeti.Wkp.lowerOrder 1 (u.toPiecewiseH2 i).wkp) ⟨s, hs⟩ ⟨t, ht⟩
  rwa [← repValL_eq_intervalRep, ← SubintervalH2.deriv1_def, ← deriv1H_apply,
    ← VSpace.deriv1H_def] at hftc
private lemma integral_deriv2H_subinterval_eq (u : VSpace P) {i : Fin (m + 1)} {s t : ℝ}
    (hs : s ∈ P.closedSubinterval i) (ht : t ∈ P.closedSubinterval i) :
    ∫ x in s..t, (u.deriv2H i : ℝ → ℝ) x =
      repDeriv1L P i u.toPiecewiseH2 ⟨t, ht⟩ - repDeriv1L P i u.toPiecewiseH2 ⟨s, hs⟩ := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2)
    (P.node_lt_succ i)
    (TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (u.toPiecewiseH2 i).wkp)
    ⟨s, hs⟩ ⟨t, ht⟩
  rw [← TauCeti.Wkp.derivIntervalRepresentativeL_def, ← repDeriv1L_eq_derivIntervalRep] at hftc
  have hae : (u.deriv2H i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2
        (u.toPiecewiseH2 i).wkp) : ℝ → ℝ) := by
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae (p := 2) (a := P.node i.castSucc)
        (b := P.node i.succ) (u.toPiecewiseH2 i).wkp,
      SubintervalH2.evalOneCLM.coeFn_compLpL (μ := volume.restrict (P.subinterval i)) (p := 2)
        (TauCeti.Wkp.iteratedGradient 1 (u.toPiecewiseH2 i).wkp)] with x hxg hxc
    rw [VSpace.deriv2H_def, deriv2H_apply, SubintervalH2.deriv2_def, hxc, hxg]; rfl
  exact (intervalIntegral_congr_ae_subinterval hae hs ht).trans hftc
private lemma intervalIntegrable_lp_Ioo (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IntervalIntegrable (f : ℝ → ℝ) volume a b := by
  have hint : IntervalIntegrable (f : ℝ → ℝ) volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).2
      ((Lp.memLp f).integrable one_le_two)
  refine hint.mono_set ?_
  rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le hab]; exact Icc_subset_Icc ha hb
private lemma sum_intervalIntegral_fin {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∀ (n : ℕ) (c : Fin (n + 2) → ℝ), (∀ k, c k ∈ Set.Icc a b) →
      ∑ i : Fin (n + 1), ∫ x in c i.castSucc..c i.succ, f x =
        ∫ x in c 0..c (Fin.last (n + 1)), f x
  | 0, c, _ => by simp
  | n + 1, c, hc => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_intervalIntegral_fin hf n (fun k ↦ c k.castSucc) (fun k ↦ hc k.castSucc)
    simp only [Fin.castSucc_zero, Fin.succ_castSucc] at ih ⊢; rw [ih]
    have hint : ∀ s t, s ∈ Set.Icc a b → t ∈ Set.Icc a b → IntervalIntegrable f volume s t :=
      fun s t hs ht ↦ hf.mono_set
        (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hs) (Set.Icc_subset_uIcc ht))
    exact intervalIntegral.integral_add_adjacent_intervals
      (hint _ _ (hc 0) (hc (Fin.last (n + 1)).castSucc))
      (hint _ _ (hc (Fin.last (n + 1)).castSucc) (hc (Fin.last (n + 2))))
private lemma clamped_nodes_mem_closedSubinterval {a b : ℝ} (hab : a ≤ b) (i : Fin (m + 1))
    (hlt : max a (min b (P.node i.castSucc)) < max a (min b (P.node i.succ))) :
    a < P.node i.succ ∧ P.node i.castSucc < b ∧
      max a (min b (P.node i.castSucc)) ∈ P.closedSubinterval i ∧
      max a (min b (P.node i.succ)) ∈ P.closedSubinterval i := by
  have ha_lt : a < P.node i.succ := by
    by_contra hnot
    linarith [max_eq_left ((min_le_right b (P.node i.succ)).trans (not_lt.1 hnot)),
      le_max_left a (min b (P.node i.castSucc))]
  have hlt_b : P.node i.castSucc < b := by
    by_contra hnot
    have h1 : max a (min b (P.node i.castSucc)) = b := by
      rw [min_eq_left (not_lt.1 hnot), max_eq_right hab]
    linarith [max_le hab (min_le_left b (P.node i.succ))]
  exact ⟨ha_lt, hlt_b,
    ⟨le_max_of_le_right (le_min hlt_b.le le_rfl),
      max_le ha_lt.le ((min_le_right b _).trans (P.node_lt_succ i).le)⟩,
    ⟨(le_max_of_le_right (le_min hlt_b.le le_rfl)).trans hlt.le,
      max_le ha_lt.le (min_le_right b _)⟩⟩
private lemma integral_abs_lp_Ioo_le (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi))) :
    ∫ t in Set.Ioo 0 Real.pi, |f t| ≤ Real.sqrt Real.pi * ‖f‖ := by
  have h := Lp.integral_norm_le_mul_norm f
  simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofNat,
    Real.norm_eq_abs] at h
  have hcoe : (ENNReal.ofReal Real.pi ^ (1 - 1 / (2 : ℝ))).toReal = Real.sqrt Real.pi := by
    rw [show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal Real.pi_pos.le, Real.sqrt_eq_rpow]
  rwa [hcoe] at h

/-- Global `L²(0, π)` view of the value component of `u : VSpace P`. -/
@[expose] def valL2 (u : VSpace P) : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi)) :=
  (l2IntervalEquiv P).symm u.valH
/-- Global `L²(0, π)` view of the weak first derivative of `u : VSpace P`. -/
@[expose] def deriv1L2 (u : VSpace P) : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi)) :=
  (l2IntervalEquiv P).symm u.deriv1H
/-- Global `L²(0, π)` view of the weak second derivative of `u : VSpace P`. -/
@[expose] def deriv2L2 (u : VSpace P) : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi)) :=
  (l2IntervalEquiv P).symm u.deriv2H

theorem valL2_def (u : VSpace P) : u.valL2 = (l2IntervalEquiv P).symm u.valH := rfl
theorem deriv1L2_def (u : VSpace P) : u.deriv1L2 = (l2IntervalEquiv P).symm u.deriv1H := rfl
theorem deriv2L2_def (u : VSpace P) : u.deriv2L2 = (l2IntervalEquiv P).symm u.deriv2H := rfl
@[simp] theorem valL2_zero : (0 : VSpace P).valL2 = 0 := by simp [valL2_def]
@[simp] theorem valL2_add (u v : VSpace P) : (u + v).valL2 = u.valL2 + v.valL2 := by
  simp [valL2_def]
@[simp] theorem valL2_neg (u : VSpace P) : (-u).valL2 = -u.valL2 := by simp [valL2_def]
@[simp] theorem valL2_sub (u v : VSpace P) : (u - v).valL2 = u.valL2 - v.valL2 := by
  simp [valL2_def]
@[simp] theorem valL2_smul (c : ℝ) (u : VSpace P) : (c • u).valL2 = c • u.valL2 := by
  simp [valL2_def]
@[simp] theorem deriv1L2_zero : (0 : VSpace P).deriv1L2 = 0 := by simp [deriv1L2_def]
@[simp] theorem deriv1L2_add (u v : VSpace P) : (u + v).deriv1L2 = u.deriv1L2 + v.deriv1L2 := by
  simp [deriv1L2_def]
@[simp] theorem deriv1L2_neg (u : VSpace P) : (-u).deriv1L2 = -u.deriv1L2 := by
  simp [deriv1L2_def]
@[simp] theorem deriv1L2_sub (u v : VSpace P) : (u - v).deriv1L2 = u.deriv1L2 - v.deriv1L2 := by
  simp [deriv1L2_def]
@[simp] theorem deriv1L2_smul (c : ℝ) (u : VSpace P) : (c • u).deriv1L2 = c • u.deriv1L2 := by
  simp [deriv1L2_def]
@[simp] theorem deriv2L2_zero : (0 : VSpace P).deriv2L2 = 0 := by simp [deriv2L2_def]
@[simp] theorem deriv2L2_add (u v : VSpace P) : (u + v).deriv2L2 = u.deriv2L2 + v.deriv2L2 := by
  simp [deriv2L2_def]
@[simp] theorem deriv2L2_neg (u : VSpace P) : (-u).deriv2L2 = -u.deriv2L2 := by
  simp [deriv2L2_def]
@[simp] theorem deriv2L2_sub (u v : VSpace P) : (u - v).deriv2L2 = u.deriv2L2 - v.deriv2L2 := by
  simp [deriv2L2_def]
@[simp] theorem deriv2L2_smul (c : ℝ) (u : VSpace P) : (c • u).deriv2L2 = c • u.deriv2L2 := by
  simp [deriv2L2_def]
@[simp] theorem norm_valL2 (u : VSpace P) : ‖u.valL2‖ = ‖u.valH‖ :=
  (l2IntervalEquiv P).symm.norm_map u.valH
@[simp] theorem norm_deriv1L2 (u : VSpace P) : ‖u.deriv1L2‖ = ‖u.deriv1H‖ :=
  (l2IntervalEquiv P).symm.norm_map u.deriv1H
@[simp] theorem norm_deriv2L2 (u : VSpace P) : ‖u.deriv2L2‖ = ‖u.deriv2H‖ :=
  (l2IntervalEquiv P).symm.norm_map u.deriv2H

/-- Almost everywhere on each subinterval `lᵢ`, `u.valL2` agrees with `u.valH i`. -/
theorem valL2_ae_eq_subinterval (u : VSpace P) (i : Fin (m + 1)) :
    (u.valL2 : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] u.valH i :=
  l2IntervalEquiv_symm_apply_ae P u.valH i
/-- Almost everywhere on each subinterval `lᵢ`, `u.deriv1L2` agrees with `u.deriv1H i`. -/
theorem deriv1L2_ae_eq_subinterval (u : VSpace P) (i : Fin (m + 1)) :
    (u.deriv1L2 : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] u.deriv1H i :=
  l2IntervalEquiv_symm_apply_ae P u.deriv1H i
/-- Almost everywhere on each subinterval `lᵢ`, `u.deriv2L2` agrees with `u.deriv2H i`. -/
theorem deriv2L2_ae_eq_subinterval (u : VSpace P) (i : Fin (m + 1)) :
    (u.deriv2L2 : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] u.deriv2H i :=
  l2IntervalEquiv_symm_apply_ae P u.deriv2H i

/-- Almost everywhere on `(0, π)`, `u.valL2` agrees with `u.evalVal`. -/
theorem valL2_ae_eq_evalVal (u : VSpace P) :
    (u.valL2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] u.evalVal := by
  have h1 : (fun x ↦ (u.valL2 : ℝ → ℝ) x) =ᵐ[volume.restrict (⋃ i : Fin (m + 1), P.subinterval i)]
      u.evalVal := by
    rw [EventuallyEq, ae_restrict_iUnion_iff]
    intro i
    filter_upwards [u.valL2_ae_eq_subinterval i, repValL_ae_eq P i u.toPiecewiseH2,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (P.subinterval i))] with x hx1 hx2 hxi
    rw [hx1, valH_def, hx2, projIcc_of_mem (P.node_lt_succ i).le (Set.Ioo_subset_Icc_self hxi),
      evalVal_def, piecewiseEvalVal_eq_of_mem_Ico P _ ⟨hxi.1.le, hxi.2⟩]
  have hvol := P.volume_restrict_iUnion_subinterval; rw [hvol] at h1; exact h1

/-- Almost everywhere on `(0, π)`, `u.deriv1L2` agrees with `u.evalDeriv1`. -/
theorem deriv1L2_ae_eq_evalDeriv1 (u : VSpace P) :
    (u.deriv1L2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] u.evalDeriv1 := by
  have h1 : (fun x ↦ (u.deriv1L2 : ℝ → ℝ) x) =ᵐ[
      volume.restrict (⋃ i : Fin (m + 1), P.subinterval i)] u.evalDeriv1 := by
    rw [EventuallyEq, ae_restrict_iUnion_iff]
    intro i
    filter_upwards [u.deriv1L2_ae_eq_subinterval i, repDeriv1L_ae_eq P i u.toPiecewiseH2,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (P.subinterval i))] with x hx1 hx2 hxi
    rw [hx1, deriv1H_def, hx2, projIcc_of_mem (P.node_lt_succ i).le (Set.Ioo_subset_Icc_self hxi),
      evalDeriv1_def, piecewiseEvalDeriv1_eq_of_mem_Ico P _ ⟨hxi.1.le, hxi.2⟩]
  have hvol := P.volume_restrict_iUnion_subinterval; rw [hvol] at h1; exact h1
private lemma sum_clamped_subinterval_telescoping (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi)))
    (g : ℝ → ℝ) (jTerm : Fin (m + 1) → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi) (hj : ∀ i : Fin (m + 1),
      ∫ x in max a (min b (P.node i.castSucc))..max a (min b (P.node i.succ)), (f : ℝ → ℝ) x =
        g (max a (min b (P.node i.succ))) - g (max a (min b (P.node i.castSucc))) - jTerm i) :
    ∫ x in a..b, (f : ℝ → ℝ) x = g b - g a - ∑ i : Fin (m + 1), jTerm i := by
  let c : Fin (m + 2) → ℝ := fun k ↦ max a (min b (P.node k))
  have hc0 : c 0 = a := by simp only [c, P.node_zero, min_eq_right (ha.trans hab), max_eq_left ha]
  have hclast : c (Fin.last (m + 1)) = b := by
    simp only [c, P.node_last, min_eq_left hb, max_eq_right hab]
  have hsum := sum_intervalIntegral_fin (intervalIntegrable_lp_Ioo f ha hab hb) m c
    fun k ↦ ⟨le_max_left a _, max_le hab (min_le_left b _)⟩
  rw [hc0, hclast] at hsum; rw [← hsum]
  simp_rw [show ∀ i : Fin (m + 1),
      ∫ x in c i.castSucc..c i.succ, (f : ℝ → ℝ) x =
        g (c i.succ) - g (c i.castSucc) - jTerm i from hj, Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ (fun k ↦ g (c k))
  have h2 := Fin.sum_univ_castSucc (fun k ↦ g (c k))
  rw [hc0] at h1; rw [hclast] at h2; linarith

/-- Global fundamental theorem of calculus for the first derivative on `[a, b] ⊆ [0, π]`:
`∫ x in a..b, u'(x) dx = u(b) - u(a)`. -/
theorem integral_deriv1_eq_evalVal_sub (u : VSpace P) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    ∫ x in a..b, ((l2IntervalEquiv P).symm u.deriv1H : ℝ → ℝ) x = u.evalVal b - u.evalVal a := by
  have h := sum_clamped_subinterval_telescoping (P := P) ((l2IntervalEquiv P).symm u.deriv1H)
    u.evalVal (fun _ ↦ 0) ha hab hb fun i ↦ by
    rw [sub_zero]
    rcases le_or_gt (max a (min b (P.node i.succ))) (max a (min b (P.node i.castSucc))) with
      hle | hlt_i
    · have heq : max a (min b (P.node i.castSucc)) = max a (min b (P.node i.succ)) :=
        le_antisymm (max_le_max_left a (min_le_min_left b (P.node_lt_succ i).le)) hle
      rw [heq, intervalIntegral.integral_same, sub_self]
    · obtain ⟨_, _, hs, ht⟩ := clamped_nodes_mem_closedSubinterval hab i hlt_i
      have hcongr := intervalIntegral_congr_ae_subinterval (u.deriv1L2_ae_eq_subinterval i) hs ht
      rw [deriv1L2_def] at hcongr
      rw [hcongr, integral_deriv1H_subinterval_eq u hs ht, u.evalVal_eq_repValL i ht,
        u.evalVal_eq_repValL i hs]
  simpa using h
private lemma evalDeriv1_subinterval_right_eq (u : VSpace P) {a b : ℝ} (hab : a ≤ b)
    (i : Fin (m + 1)) (hlt_i : max a (min b (P.node i.castSucc)) < max a (min b (P.node i.succ)))
    (ha_lt : a < P.node i.succ) (ht : max a (min b (P.node i.succ)) ∈ P.closedSubinterval i) :
    repDeriv1L P i u.toPiecewiseH2 ⟨max a (min b (P.node i.succ)), ht⟩ =
      u.evalDeriv1 (max a (min b (P.node i.succ))) -
        Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin m ↦
          if a < P.crackPoint j ∧ P.crackPoint j ≤ b then u.jumpDeriv1 j else 0) 0 i := by
  let c : Fin (m + 2) → ℝ := fun k ↦ max a (min b (P.node k))
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · rcases lt_or_eq_of_le ht.2 with hlt_node | heq_node
    · have hnot_le : ¬ (P.crackPoint j ≤ b) := fun hjb ↦ by
        have haj' : a < P.node j.succ.castSucc := by simpa only [Fin.succ_castSucc] using ha_lt
        have hjb' : P.node j.succ.castSucc ≤ b := by rwa [← CrackPartition.crackPoint_def]
        have hc_eq : c j.castSucc.succ = P.node j.succ.castSucc := by
          simp only [c, Fin.succ_castSucc, min_eq_right hjb', max_eq_right haj'.le]
        rw [Fin.succ_castSucc] at hlt_node; exact hlt_node.ne hc_eq
      rw [evalDeriv1_def, piecewiseEvalDeriv1_eq_of_mem_Ico P _ ⟨ht.1, hlt_node⟩]
      simp [hnot_le]
    · have hcp : P.node j.castSucc.succ = P.crackPoint j := by rw [Fin.succ_castSucc]; rfl
      have haj : a < P.crackPoint j := by
        simpa only [CrackPartition.crackPoint_def, Fin.succ_castSucc] using ha_lt
      have hjb : P.crackPoint j ≤ b := by
        rw [← hcp, ← heq_node]; exact max_le hab (min_le_left b _)
      have hxIco : P.crackPoint j ∈ Set.Ico (P.node j.succ.castSucc) (P.node j.succ.succ) :=
        ⟨by rw [CrackPartition.crackPoint_def],
          by simpa only [CrackPartition.crackPoint_def] using P.node_lt_succ j.succ⟩
      have heval_cp : u.evalDeriv1 (P.crackPoint j) = repDeriv1L P j.succ u.toPiecewiseH2
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ := by
        rw [evalDeriv1_def, piecewiseEvalDeriv1_eq_of_mem_Ico P _ hxIco]
      have hc_cp : c j.castSucc.succ = P.crackPoint j := heq_node.trans hcp
      have h1 : repDeriv1L P j.castSucc u.toPiecewiseH2 ⟨c j.castSucc.succ, ht⟩ =
          repDeriv1L P j.castSucc u.toPiecewiseH2
            ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ :=
        congrArg (repDeriv1L P j.castSucc u.toPiecewiseH2) (Subtype.ext hc_cp)
      rw [h1, show c j.castSucc.succ = max a (min b (P.node j.castSucc.succ)) from rfl] at *
      change repDeriv1L P j.castSucc u.toPiecewiseH2
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ = _
      simp only [Fin.snoc_castSucc, haj, hjb, and_self, ↓reduceIte, hc_cp, heval_cp,
        jumpDeriv1_def, jumpDeriv1L_apply]
      ring
  · rw [Fin.snoc_last, sub_zero]
    rcases eq_or_lt_of_le ht.2 with heq_pi | hlt_pi
    · have heq_pi' : c (Fin.last m).succ = Real.pi :=
        heq_pi.trans (by rw [Fin.succ_last, P.node_last])
      calc repDeriv1L P (Fin.last m) u.toPiecewiseH2 ⟨c (Fin.last m).succ, ht⟩
          = repDeriv1L P (Fin.last m) u.toPiecewiseH2
              ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ := congrArg _ (Subtype.ext heq_pi')
        _ = u.evalDeriv1 Real.pi := by rw [evalDeriv1_def, piecewiseEvalDeriv1_pi]
        _ = u.evalDeriv1 (c (Fin.last m).succ) := by rw [heq_pi']
    · rw [evalDeriv1_def, piecewiseEvalDeriv1_eq_of_mem_Ico P _ ⟨ht.1, hlt_pi⟩]

/-- **Piecewise fundamental theorem of calculus**: for `u : VSpace P` and `0 ≤ a ≤ b ≤ π`,
`∫ x in a..b, u''(x) dx = u'(b) - u'(a) - ∑_{a < xⱼ ≤ b} J[u'](xⱼ)`
using the right-continuous representative `u.evalDeriv1` on `[0, π)` (and `u'(π⁻)` at `π`). -/
theorem integral_deriv2_eq_evalDeriv1_sub_sum_jump (u : VSpace P) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    ∫ x in a..b, ((l2IntervalEquiv P).symm u.deriv2H : ℝ → ℝ) x =
      u.evalDeriv1 b - u.evalDeriv1 a -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ a < P.crackPoint j ∧ P.crackPoint j ≤ b),
          u.jumpDeriv1 j := by
  let jumpTerm : Fin (m + 1) → ℝ := Fin.snoc
    (fun j : Fin m ↦ if a < P.crackPoint j ∧ P.crackPoint j ≤ b then u.jumpDeriv1 j else 0) 0
  have hjump_sum : ∑ i : Fin (m + 1), jumpTerm i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ a < P.crackPoint j ∧ P.crackPoint j ≤ b),
        u.jumpDeriv1 j := by
    rw [Fin.sum_univ_castSucc]
    simp only [jumpTerm, Fin.snoc_castSucc, Fin.snoc_last, add_zero, Finset.sum_filter]
  rw [← hjump_sum]
  refine sum_clamped_subinterval_telescoping (P := P) ((l2IntervalEquiv P).symm u.deriv2H)
    u.evalDeriv1 jumpTerm ha hab hb fun i ↦ ?_
  rcases le_or_gt (max a (min b (P.node i.succ))) (max a (min b (P.node i.castSucc))) with
    hle | hlt_i
  · have heq : max a (min b (P.node i.castSucc)) = max a (min b (P.node i.succ)) :=
      le_antisymm (max_le_max_left a (min_le_min_left b (P.node_lt_succ i).le)) hle
    rw [heq, intervalIntegral.integral_same, sub_self]
    have hj0 : jumpTerm i = 0 := by
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp only [jumpTerm, Fin.snoc_castSucc, ite_eq_right_iff]
        rintro ⟨haj, hjb⟩
        have haj' : a < P.node j.succ.castSucc := by rwa [← CrackPartition.crackPoint_def]
        have hjb' : P.node j.succ.castSucc ≤ b := by rwa [← CrackPartition.crackPoint_def]
        have hcs : max a (min b (P.node j.castSucc.succ)) = P.node j.succ.castSucc := by
          simp only [Fin.succ_castSucc, min_eq_right hjb', max_eq_right haj'.le]
        have hlt_cs : max a (min b (P.node j.castSucc.castSucc)) < P.node j.succ.castSucc :=
          max_lt haj' (lt_of_le_of_lt (min_le_right b _)
            (by simpa only [Fin.succ_castSucc] using P.node_lt_succ j.castSucc))
        linarith [hle, hcs, hlt_cs]
      · simp [jumpTerm]
    rw [hj0, sub_zero]
  · obtain ⟨ha_lt, _, hs, ht⟩ := clamped_nodes_mem_closedSubinterval hab i hlt_i
    have hcongr := intervalIntegral_congr_ae_subinterval (u.deriv2L2_ae_eq_subinterval i) hs ht
    rw [deriv2L2_def] at hcongr
    have hleft_eq : u.evalDeriv1 (max a (min b (P.node i.castSucc))) =
        repDeriv1L P i u.toPiecewiseH2 ⟨max a (min b (P.node i.castSucc)), hs⟩ := by
      rw [evalDeriv1_def, piecewiseEvalDeriv1_eq_of_mem_Ico P _ ⟨hs.1, hlt_i.trans_le ht.2⟩]
    rw [hcongr, integral_deriv2H_subinterval_eq u hs ht,
      u.evalDeriv1_subinterval_right_eq hab i hlt_i ha_lt ht, ← hleft_eq]
    change u.evalDeriv1 (max a (min b (P.node i.succ))) - jumpTerm i -
        u.evalDeriv1 (max a (min b (P.node i.castSucc))) = _
    ring
private lemma abs_evalDeriv1_sub_le_of_le (u : VSpace P) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    |u.evalDeriv1 b - u.evalDeriv1 a| ≤
      (∫ t in Set.Ioo 0 Real.pi, |((l2IntervalEquiv P).symm u.deriv2H : ℝ → ℝ) t|) +
        ∑ j : Fin m, |u.jumpDeriv1 j| := by
  let f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi)) := (l2IntervalEquiv P).symm u.deriv2H
  let S := Finset.univ.filter (fun j : Fin m ↦ a < P.crackPoint j ∧ P.crackPoint j ≤ b)
  have hsub : u.evalDeriv1 b - u.evalDeriv1 a =
      (∫ x in a..b, (f : ℝ → ℝ) x) + ∑ j ∈ S, u.jumpDeriv1 j := by
    linarith [u.integral_deriv2_eq_evalDeriv1_sub_sum_jump ha hab hb]
  have hint_Icc : IntegrableOn (fun t ↦ |(f : ℝ → ℝ) t|) (Set.Icc 0 Real.pi) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioo).2 ((Lp.memLp f).integrable one_le_two).norm
  have h1 : |∫ x in a..b, (f : ℝ → ℝ) x| ≤ ∫ t in Set.Ioo 0 Real.pi, |(f : ℝ → ℝ) t| := by
    calc |∫ x in a..b, (f : ℝ → ℝ) x|
        = ‖∫ x in a..b, (f : ℝ → ℝ) x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in Ι a b, ‖(f : ℝ → ℝ) x‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ x in Set.Icc 0 Real.pi, |(f : ℝ → ℝ) x| := by
          simp_rw [Real.norm_eq_abs]
          refine setIntegral_mono_set hint_Icc (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun x hx ↦ ?_)
          rw [uIoc_of_le hab] at hx; exact ⟨ha.trans hx.1.le, hx.2.trans hb⟩
      _ = ∫ t in Set.Ioo 0 Real.pi, |(f : ℝ → ℝ) t| := integral_Icc_eq_integral_Ioo
  have h2 : |∑ j ∈ S, u.jumpDeriv1 j| ≤ ∑ j : Fin m, |u.jumpDeriv1 j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _)
  rw [hsub]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- First-derivative oscillation bound on `[0, π]` in `L¹ + ℓ¹` form. -/
theorem abs_evalDeriv1_sub_le_integral_add_sum (u : VSpace P) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 Real.pi) (hy : y ∈ Set.Icc 0 Real.pi) :
    |u.evalDeriv1 y - u.evalDeriv1 x| ≤
      (∫ t in Set.Ioo 0 Real.pi, |((l2IntervalEquiv P).symm u.deriv2H : ℝ → ℝ) t|) +
        ∑ j : Fin m, |u.jumpDeriv1 j| := by
  rcases le_total x y with hxy | hyx
  · exact u.abs_evalDeriv1_sub_le_of_le hx.1 hxy hy.2
  · rw [abs_sub_comm]; exact u.abs_evalDeriv1_sub_le_of_le hy.1 hyx hx.2

/-- **First-derivative oscillation bound**: for `x, y ∈ [0, π]`,
`|u'(y) - u'(x)| ≤ √(π + m) * ‖u‖`. -/
theorem abs_evalDeriv1_sub_le (u : VSpace P) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 Real.pi) (hy : y ∈ Set.Icc 0 Real.pi) :
    |u.evalDeriv1 y - u.evalDeriv1 x| ≤ Real.sqrt (Real.pi + m) * ‖u‖ := by
  have hint := integral_abs_lp_Ioo_le ((l2IntervalEquiv P).symm u.deriv2H)
  rw [(l2IntervalEquiv P).symm.norm_map u.deriv2H] at hint
  have hsum_le : ∑ j : Fin m, |u.jumpDeriv1 j| ≤
      Real.sqrt m * Real.sqrt (∑ j : Fin m, (u.jumpDeriv1 j) ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
    refine Real.le_sqrt_of_sq_le ?_
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |u.jumpDeriv1 j|)
  have hcomb : (Real.sqrt Real.pi * ‖u.deriv2H‖ +
      Real.sqrt m * Real.sqrt (∑ j : Fin m, (u.jumpDeriv1 j) ^ 2)) ^ 2 ≤
      (Real.pi + m) * ‖u‖ ^ 2 := by
    have hnorm := VSpace.norm_sq_eq u
    change ‖u‖ ^ 2 = ‖u.deriv2H‖ ^ 2 + ∑ j : Fin m, (u.jumpDeriv1 j) ^ 2 at hnorm
    have hsq_s : Real.sqrt (∑ j : Fin m, (u.jumpDeriv1 j) ^ 2) ^ 2 =
        ∑ j : Fin m, (u.jumpDeriv1 j) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [hnorm, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (Nat.cast_nonneg m), hsq_s,
      sq_nonneg (Real.sqrt Real.pi * Real.sqrt (∑ j : Fin m, (u.jumpDeriv1 j) ^ 2) -
        Real.sqrt m * ‖u.deriv2H‖)]
  calc |u.evalDeriv1 y - u.evalDeriv1 x|
      ≤ (∫ t in Set.Ioo 0 Real.pi, |((l2IntervalEquiv P).symm u.deriv2H : ℝ → ℝ) t|) +
          ∑ j : Fin m, |u.jumpDeriv1 j| := u.abs_evalDeriv1_sub_le_integral_add_sum hx hy
    _ ≤ Real.sqrt Real.pi * ‖u.deriv2H‖ +
          Real.sqrt m * Real.sqrt (∑ j : Fin m, (u.jumpDeriv1 j) ^ 2) := add_le_add hint hsum_le
    _ ≤ Real.sqrt ((Real.pi + m) * ‖u‖ ^ 2) := Real.le_sqrt_of_sq_le hcomb
    _ = Real.sqrt (Real.pi + m) * ‖u‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)]

end GlobalViewsAndFTC

/-! ### Section 2: Supremum Norms, Sobolev Bounds, and Omitted-Constant Witness -/

section SupremumAndBounds

variable {m : ℕ} {P : CrackPartition m}

/-- Supremum norm `sup_{x ∈ [0, π]} |u(x)|` on `[0, π]`. -/
@[expose] def supNormVal (u : VSpace P) : ℝ :=
  sSup ((fun x ↦ |u.evalVal x|) '' Set.Icc 0 Real.pi)
/-- Supremum norm `sup_{x ∈ [0, π]} |u'(x)|` on `[0, π]`. -/
@[expose] def supNormDeriv1 (u : VSpace P) : ℝ :=
  sSup ((fun x ↦ |u.evalDeriv1 x|) '' Set.Icc 0 Real.pi)

theorem supNormVal_def (u : VSpace P) :
    u.supNormVal = sSup ((fun x ↦ |u.evalVal x|) '' Set.Icc 0 Real.pi) := rfl
theorem supNormDeriv1_def (u : VSpace P) :
    u.supNormDeriv1 = sSup ((fun x ↦ |u.evalDeriv1 x|) '' Set.Icc 0 Real.pi) := rfl

/-- Boundedness above of `|u|` on `[0, π]`. -/
theorem bddAbove_abs_evalVal_image (u : VSpace P) :
    BddAbove ((fun x ↦ |u.evalVal x|) '' Set.Icc 0 Real.pi) :=
  (isCompact_Icc.image_of_continuousOn u.continuousOn_evalVal.abs).bddAbove
/-- Boundedness above of `|u'|` on `[0, π]`. -/
theorem bddAbove_abs_evalDeriv1_image (u : VSpace P) :
    BddAbove ((fun x ↦ |u.evalDeriv1 x|) '' Set.Icc 0 Real.pi) := by
  obtain ⟨M, hM⟩ := bddAbove_abs_piecewiseEvalDeriv1 P u.toPiecewiseH2
  exact ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM ⟨⟨x, hx⟩, rfl⟩⟩

theorem supNormVal_nonneg (u : VSpace P) : 0 ≤ u.supNormVal :=
  (abs_nonneg _).trans (le_csSup (bddAbove_abs_evalVal_image u)
    ⟨0, Set.left_mem_Icc.2 Real.pi_pos.le, rfl⟩)
theorem supNormDeriv1_nonneg (u : VSpace P) : 0 ≤ u.supNormDeriv1 :=
  (abs_nonneg _).trans (le_csSup (bddAbove_abs_evalDeriv1_image u)
    ⟨0, Set.left_mem_Icc.2 Real.pi_pos.le, rfl⟩)
/-- Pointwise bound `|u(x)| ≤ u.supNormVal` on `[0, π]`. -/
theorem abs_evalVal_le_supNormVal (u : VSpace P) {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    |u.evalVal x| ≤ u.supNormVal := le_csSup (bddAbove_abs_evalVal_image u) ⟨x, hx, rfl⟩
/-- Pointwise bound `|u'(x)| ≤ u.supNormDeriv1` on `[0, π]`. -/
theorem abs_evalDeriv1_le_supNormDeriv1 (u : VSpace P) {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    |u.evalDeriv1 x| ≤ u.supNormDeriv1 := le_csSup (bddAbove_abs_evalDeriv1_image u) ⟨x, hx, rfl⟩
/-- Attainment of `u.supNormVal` as a maximum on `[0, π]`. -/
theorem exists_abs_evalVal_eq_supNormVal (u : VSpace P) :
    ∃ x ∈ Set.Icc 0 Real.pi, |u.evalVal x| = u.supNormVal := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 Real.pi_pos.le) u.continuousOn_evalVal.abs
  exact ⟨x, hx, le_antisymm (u.abs_evalVal_le_supNormVal hx)
    (csSup_le ((Set.nonempty_Icc.2 Real.pi_pos.le).image _)
      (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))⟩
/-- The supremum of `|u'|` on `[0, π]` equals the maximum of the subinterval suprema
`‖repDeriv1L P i u.toPiecewiseH2‖`. -/
theorem supNormDeriv1_eq_iSup_norm_repDeriv1L (u : VSpace P) :
    u.supNormDeriv1 = ⨆ i : Fin (m + 1), ‖repDeriv1L P i u.toPiecewiseH2‖ := by
  rw [supNormDeriv1_def, ← iSup_abs_piecewiseEvalDeriv1_eq P u.toPiecewiseH2]
  have : Nonempty (Set.Icc (0 : ℝ) Real.pi) := ⟨⟨0, Set.left_mem_Icc.2 Real.pi_pos.le⟩⟩
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.2 Real.pi_pos.le).image _) ?_) (ciSup_le ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact le_ciSup (bddAbove_abs_piecewiseEvalDeriv1 P u.toPiecewiseH2) ⟨x, hx⟩
  · rintro ⟨x, hx⟩; exact le_csSup (bddAbove_abs_evalDeriv1_image u) ⟨x, hx, rfl⟩
@[simp] theorem supNormVal_zero : (0 : VSpace P).supNormVal = 0 := le_antisymm
  (csSup_le ((Set.nonempty_Icc.2 Real.pi_pos.le).image _) (by rintro _ ⟨x, _, rfl⟩; simp))
  (supNormVal_nonneg 0)
@[simp] theorem supNormDeriv1_zero : (0 : VSpace P).supNormDeriv1 = 0 := le_antisymm
  (csSup_le ((Set.nonempty_Icc.2 Real.pi_pos.le).image _) (by rintro _ ⟨x, _, rfl⟩; simp))
  (supNormDeriv1_nonneg 0)
/-- **Norm bound for `u''`**: `‖u.deriv2H‖ ≤ ‖u‖`. -/
theorem norm_deriv2H_le (u : VSpace P) : ‖u.deriv2H‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    have hnorm := VSpace.norm_sq_eq u
    change ‖u‖ ^ 2 = ‖u.deriv2H‖ ^ 2 + ∑ j : Fin m, (u.jumpDeriv1 j) ^ 2 at hnorm
    linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg (u.jumpDeriv1 j), hnorm]

/-- Explicit positive constant depending only on the partition `P` in the subinterval
first-derivative supremum estimate. -/
@[expose] def deriv1SupConst (P : CrackPartition m) : ℝ :=
  (⨆ i : Fin (m + 1), (Real.sqrt (P.subintervalLength i))⁻¹) + Real.sqrt Real.pi

theorem deriv1SupConst_def (P : CrackPartition m) :
    deriv1SupConst P =
      (⨆ i : Fin (m + 1), (Real.sqrt (P.subintervalLength i))⁻¹) + Real.sqrt Real.pi := rfl

/-- Positivity of `deriv1SupConst P`. -/
theorem deriv1SupConst_pos (P : CrackPartition m) : 0 < deriv1SupConst P := by
  have h1 : 0 ≤ ⨆ i : Fin (m + 1), (Real.sqrt (P.subintervalLength i))⁻¹ :=
    le_trans (by positivity) (le_ciSup (f := fun j ↦ (Real.sqrt (P.subintervalLength j))⁻¹)
      (Set.Finite.bddAbove (Set.finite_range _)) (0 : Fin (m + 1)))
  linarith [deriv1SupConst_def P, Real.sqrt_pos.2 Real.pi_pos]
private lemma integral_norm_subinterval_le (i : Fin (m + 1)) (f : SubintervalL2 P i) :
    ∫ s in P.subinterval i, ‖f s‖ ≤ Real.sqrt (P.subintervalLength i) * ‖f‖ := by
  have h := Lp.integral_norm_le_mul_norm f
  have hcoe : (volume.restrict (P.subinterval i) Set.univ ^
      (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt (P.subintervalLength i) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ← CrackPartition.subintervalLength_def,
      ENNReal.toReal_ofNat, show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (P.subintervalLength_pos i).le, Real.sqrt_eq_rpow]
  rwa [hcoe] at h
private lemma l1_norm_le_sqrt_subinterval (i : Fin (m + 1))
    {f : Lp ℝ 1 (volume.restrict ((P.subintervalOpens i : Opens ℝ) : Set ℝ))} {g : HSpace P}
    (hae : (f : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] (g i : ℝ → ℝ)) :
    ‖f‖ ≤ Real.sqrt (P.subintervalLength i) * ‖g‖ := by
  rw [L1.norm_eq_integral_norm]
  have hint_eq : ∫ s in ((P.subintervalOpens i : Opens ℝ) : Set ℝ), ‖f s‖ =
      ∫ s in P.subinterval i, ‖(g i : ℝ → ℝ) s‖ :=
    integral_congr_ae (hae.mono fun s hs ↦ by dsimp only; rw [hs])
  rw [hint_eq]
  exact (integral_norm_subinterval_le i (g i)).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le g i) (Real.sqrt_nonneg _))

/-- **Explicit subinterval bound for `u'`**:
`u.supNormDeriv1 ≤ deriv1SupConst P * (‖u.deriv1H‖ + ‖u.deriv2H‖)`. -/
theorem supNormDeriv1_le_deriv1SupConst_mul (u : VSpace P) :
    u.supNormDeriv1 ≤ deriv1SupConst P * (‖u.deriv1H‖ + ‖u.deriv2H‖) := by
  rw [supNormDeriv1_eq_iSup_norm_repDeriv1L]
  refine ciSup_le fun i ↦ ?_
  have hnonneg : 0 ≤ deriv1SupConst P * (‖u.deriv1H‖ + ‖u.deriv2H‖) :=
    mul_nonneg (deriv1SupConst_pos P).le (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (ContinuousMap.norm_le _ hnonneg).2 fun t ↦ ?_
  rw [Real.norm_eq_abs]
  let w : TauCeti.W1p volume (P.subintervalOpens i) 2 :=
    TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (u.toPiecewiseH2 i).wkp
  let w₁ : TauCeti.W1p volume (P.subintervalOpens i) 1 :=
    TauCeti.W1p.ofExponentLE (p := 1) (q := 2) (by norm_num) w
  have hw_rep : repDeriv1L P i u.toPiecewiseH2 =
      TauCeti.W1p.intervalRepresentativeL (p := 1) (P.node_lt_succ i) w₁ := by
    rw [repDeriv1L_eq_derivIntervalRep, TauCeti.Wkp.derivIntervalRepresentativeL_def]
    refine ((TauCeti.W1p.intervalRepresentativeL_eq_iff (p := 1) (P.node_lt_succ i) w₁ _).2 ?_).symm
    simpa only [w₁, TauCeti.W1p.coeFn_value_ofExponentLE] using
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL (p := 2) (P.node_lt_succ i) w
  rw [hw_rep]
  have habs := TauCeti.W1p.abs_intervalRepresentativeL_le_one (P.node_lt_succ i) w₁ t
  have hL_pos : 0 < P.subintervalLength i := P.subintervalLength_pos i
  have hL_le_pi : P.subintervalLength i ≤ Real.pi := by
    rw [CrackPartition.subintervalLength_def]
    linarith [P.node_nonneg i.castSucc, P.node_le_pi i.succ]
  have hv1 : ‖TauCeti.W1p.value w₁‖ ≤ Real.sqrt (P.subintervalLength i) * ‖u.deriv1H‖ := by
    refine l1_norm_le_sqrt_subinterval i (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [show TauCeti.W1p.value w₁ s = TauCeti.W1p.value w s from
      congrFun (TauCeti.W1p.coeFn_value_ofExponentLE _ w) s,
      TauCeti.Wkp.value_derivW1pL, ← SubintervalH2.deriv1_def, ← deriv1H_apply,
      ← VSpace.deriv1H_def]
  have hg1 : ‖TauCeti.W1p.gradient w₁‖ ≤ Real.sqrt (P.subintervalLength i) * ‖u.deriv2H‖ := by
    refine l1_norm_le_sqrt_subinterval i ?_
    filter_upwards [TauCeti.Wkp.gradient_derivW1pL_ae (p := 2)
        (a := P.node i.castSucc) (b := P.node i.succ) (u.toPiecewiseH2 i).wkp,
      SubintervalH2.evalOneCLM.coeFn_compLpL (μ := volume.restrict (P.subinterval i)) (p := 2)
        (TauCeti.Wkp.iteratedGradient 1 (u.toPiecewiseH2 i).wkp)] with s hs2 hs3
    rw [show TauCeti.W1p.gradient w₁ s = TauCeti.W1p.gradient w s from
      congrFun (TauCeti.W1p.coeFn_gradient_ofExponentLE _ w) s,
      hs2, VSpace.deriv2H_def, deriv2H_apply, SubintervalH2.deriv2_def, hs3]; rfl
  have hinv_sqrt : (P.node i.succ - P.node i.castSucc)⁻¹ * Real.sqrt (P.subintervalLength i) =
      (Real.sqrt (P.subintervalLength i))⁻¹ := by
    have hL : P.subintervalLength i =
        Real.sqrt (P.subintervalLength i) * Real.sqrt (P.subintervalLength i) :=
      (Real.mul_self_sqrt hL_pos.le).symm
    have hs_pos : 0 < Real.sqrt (P.subintervalLength i) := Real.sqrt_pos.2 hL_pos
    rw [← CrackPartition.subintervalLength_def]
    conv_lhs => lhs; rw [hL]
    field_simp
  have hc1 : (Real.sqrt (P.subintervalLength i))⁻¹ ≤ deriv1SupConst P :=
    le_add_of_le_of_nonneg (le_ciSup (f := fun j ↦ (Real.sqrt (P.subintervalLength j))⁻¹)
      (Set.Finite.bddAbove (Set.finite_range _)) i) (Real.sqrt_nonneg _)
  have hc2 : Real.sqrt (P.subintervalLength i) ≤ deriv1SupConst P :=
    le_add_of_nonneg_of_le (le_trans (by positivity) (le_ciSup
      (f := fun j ↦ (Real.sqrt (P.subintervalLength j))⁻¹)
      (Set.Finite.bddAbove (Set.finite_range _)) (0 : Fin (m + 1)))) (Real.sqrt_le_sqrt hL_le_pi)
  have hinv_nn : 0 ≤ (P.node i.succ - P.node i.castSucc)⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (P.node_lt_succ i).le)
  calc |TauCeti.W1p.intervalRepresentativeL (P.node_lt_succ i) w₁ t|
      ≤ (P.node i.succ - P.node i.castSucc)⁻¹ * ‖TauCeti.W1p.value w₁‖ +
          ‖TauCeti.W1p.gradient w₁‖ := habs
    _ ≤ (P.node i.succ - P.node i.castSucc)⁻¹ * (Real.sqrt (P.subintervalLength i) * ‖u.deriv1H‖) +
          Real.sqrt (P.subintervalLength i) * ‖u.deriv2H‖ := by gcongr
    _ = (Real.sqrt (P.subintervalLength i))⁻¹ * ‖u.deriv1H‖ +
          Real.sqrt (P.subintervalLength i) * ‖u.deriv2H‖ := by rw [← mul_assoc, hinv_sqrt]
    _ ≤ deriv1SupConst P * ‖u.deriv1H‖ + deriv1SupConst P * ‖u.deriv2H‖ := by gcongr
    _ = deriv1SupConst P * (‖u.deriv1H‖ + ‖u.deriv2H‖) := by ring

/-- Existential form of the subinterval first-derivative supremum estimate. -/
theorem exists_supNormDeriv1_le (P : CrackPartition m) :
    ∃ c > 0, ∀ u : VSpace P, u.supNormDeriv1 ≤ c * (‖u.deriv1H‖ + ‖u.deriv2H‖) :=
  ⟨deriv1SupConst P, deriv1SupConst_pos P, fun u ↦ u.supNormDeriv1_le_deriv1SupConst_mul⟩
private lemma integral_evalDeriv1_eq_zero (u : VSpace P) :
    ∫ t in (0 : ℝ)..Real.pi, u.evalDeriv1 t = 0 := by
  have hint : ∫ t in (0 : ℝ)..Real.pi, u.evalDeriv1 t =
      ∫ t in (0 : ℝ)..Real.pi, ((l2IntervalEquiv P).symm u.deriv1H : ℝ → ℝ) t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 u.deriv1L2_ae_eq_evalDeriv1,
      volume.ae_ne Real.pi] with t ht hne htu
    rw [uIoc_of_le Real.pi_pos.le] at htu
    exact (ht ⟨htu.1, lt_of_le_of_ne htu.2 hne⟩).symm
  rw [hint, u.integral_deriv1_eq_evalVal_sub le_rfl Real.pi_pos.le le_rfl,
    u.evalVal_pi, u.evalVal_zero_point, sub_zero]
private lemma exists_mem_Icc_nonpos_of_integral_eq_zero {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo 0 Real.pi) volume) (h0 : ∫ t in Set.Ioo 0 Real.pi, f t = 0) :
    ∃ a ∈ Set.Icc 0 Real.pi, f a ≤ 0 := by
  by_contra hnot; push Not at hnot
  have hint_pos : 0 < ∫ t in Set.Ioo 0 Real.pi, f t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hf).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hnot t (Ioo_subset_Icc_self ht)).le
    · rw [Set.inter_eq_right.2 fun t ht ↦ (hnot t (Ioo_subset_Icc_self ht)).ne',
        Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.2 Real.pi_pos
  linarith

/-- **Supremum bound for `u'`**: `u.supNormDeriv1 ≤ √(π + m) * ‖u‖`. -/
theorem supNormDeriv1_le_mul_norm (u : VSpace P) :
    u.supNormDeriv1 ≤ Real.sqrt (Real.pi + m) * ‖u‖ := by
  have hint_l2 : IntegrableOn u.evalDeriv1 (Set.Ioo 0 Real.pi) volume :=
    ((Lp.memLp u.deriv1L2).integrable one_le_two).congr u.deriv1L2_ae_eq_evalDeriv1
  have hIoo0 : ∫ t in Set.Ioo 0 Real.pi, u.evalDeriv1 t = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    exact u.integral_evalDeriv1_eq_zero
  obtain ⟨a₁, ha₁, hle⟩ := exists_mem_Icc_nonpos_of_integral_eq_zero hint_l2 hIoo0
  obtain ⟨a₂, ha₂, hge_neg⟩ := exists_mem_Icc_nonpos_of_integral_eq_zero hint_l2.neg
    (by simp_rw [Pi.neg_apply, MeasureTheory.integral_neg, hIoo0, neg_zero])
  have hge : 0 ≤ u.evalDeriv1 a₂ := neg_nonpos.1 hge_neg
  rw [supNormDeriv1_def]; refine csSup_le ((Set.nonempty_Icc.2 Real.pi_pos.le).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hup : u.evalDeriv1 y ≤ Real.sqrt (Real.pi + m) * ‖u‖ := by
    linarith [le_abs_self (u.evalDeriv1 y - u.evalDeriv1 a₁), hle, u.abs_evalDeriv1_sub_le ha₁ hy]
  have hlo : -(Real.sqrt (Real.pi + m) * ‖u‖) ≤ u.evalDeriv1 y := by
    linarith [le_abs_self (u.evalDeriv1 a₂ - u.evalDeriv1 y), hge, u.abs_evalDeriv1_sub_le hy ha₂]
  exact abs_le.2 ⟨hlo, hup⟩

/-- Existential form of the `VSpace P` supremum bound on `u'`. -/
theorem exists_supNormDeriv1_le_mul_norm (P : CrackPartition m) :
    ∃ c > 0, ∀ u : VSpace P, u.supNormDeriv1 ≤ c * ‖u‖ :=
  ⟨Real.sqrt (Real.pi + m), Real.sqrt_pos.2 (by positivity), fun u ↦ u.supNormDeriv1_le_mul_norm⟩
private lemma norm_hSpace_le_sqrt_pi_mul_sup {f : HSpace P} {M : ℝ} (hM : 0 ≤ M)
    (hsub : ∀ i : Fin (m + 1), ∀ᵐ x ∂volume.restrict (P.subinterval i), |(f i : ℝ → ℝ) x| ≤ M) :
    ‖f‖ ≤ Real.sqrt Real.pi * M := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).1 ?_
  rw [HSpace.norm_sq_eq_sum]
  have hpiece : ∀ i : Fin (m + 1), ‖f i‖ ^ 2 ≤ P.subintervalLength i * M ^ 2 := fun i ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; simp_rw [Real.norm_eq_abs, sq_abs]
    have hfin_i : volume (P.subinterval i) ≠ ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    calc ∫ x in P.subinterval i, (f i x) ^ 2
        ≤ ∫ _x in P.subinterval i, M ^ 2 := by
          refine integral_mono_ae ((Lp.memLp (f i)).norm.integrable_sq.congr
            (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs]))
            (integrableOn_const hfin_i) ?_
          filter_upwards [hsub i] with x hx
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
      _ = P.subintervalLength i * M ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
            ← CrackPartition.subintervalLength_def,
            ENNReal.toReal_ofReal (P.subintervalLength_pos i).le]
  have hsum_len : ∑ i : Fin (m + 1), P.subintervalLength i = Real.pi := by
    simp_rw [CrackPartition.subintervalLength_def]
    have h1 := Fin.sum_univ_succ P.node; have h2 := Fin.sum_univ_castSucc P.node
    rw [Finset.sum_sub_distrib, P.node_last, P.node_zero] at *; linarith
  calc ∑ i : Fin (m + 1), ‖f i‖ ^ 2
      ≤ ∑ i : Fin (m + 1), P.subintervalLength i * M ^ 2 := Finset.sum_le_sum fun i _ ↦ hpiece i
    _ = Real.pi * M ^ 2 := by rw [← Finset.sum_mul, hsum_len]
    _ = (Real.sqrt Real.pi * M) ^ 2 := by rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]

/-- **`L²` first-derivative bound**: `‖u.deriv1H‖ ≤ √(π * (π + m)) * ‖u‖`. -/
theorem norm_deriv1H_le_mul_norm (u : VSpace P) :
    ‖u.deriv1H‖ ≤ Real.sqrt (Real.pi * (Real.pi + m)) * ‖u‖ := by
  have h1 : ‖u.deriv1H‖ ≤ Real.sqrt Real.pi * u.supNormDeriv1 := by
    refine norm_hSpace_le_sqrt_pi_mul_sup u.supNormDeriv1_nonneg fun i ↦ ?_
    filter_upwards [repDeriv1L_ae_eq P i u.toPiecewiseH2,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (P.subinterval i))] with x hx hxi
    rw [deriv1H_def, hx, projIcc_of_mem (P.node_lt_succ i).le (Set.Ioo_subset_Icc_self hxi),
      ← piecewiseEvalDeriv1_eq_of_mem_Ico P _ ⟨hxi.1.le, hxi.2⟩, ← evalDeriv1_def]
    exact u.abs_evalDeriv1_le_supNormDeriv1
      (P.closedSubinterval_subset_Icc i (Set.Ioo_subset_Icc_self hxi))
  calc ‖u.deriv1H‖ ≤ Real.sqrt Real.pi * u.supNormDeriv1 := h1
    _ ≤ Real.sqrt Real.pi * (Real.sqrt (Real.pi + m) * ‖u‖) :=
        mul_le_mul_of_nonneg_left u.supNormDeriv1_le_mul_norm (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.pi * (Real.pi + m)) * ‖u‖ := by
        rw [← mul_assoc, ← Real.sqrt_mul Real.pi_pos.le]

/-- Existential form of the `L²` bound on `u'`. -/
theorem exists_norm_deriv1H_le_mul_norm (P : CrackPartition m) :
    ∃ c > 0, ∀ u : VSpace P, ‖u.deriv1H‖ ≤ c * ‖u‖ :=
  ⟨Real.sqrt (Real.pi * (Real.pi + m)), Real.sqrt_pos.2 (by positivity),
    fun u ↦ u.norm_deriv1H_le_mul_norm⟩

/-! #### Omitted-constant counterexample for the first-derivative supremum bound -/
private def cubicSlopeFn (x : ℝ) : ℝ := x * (Real.pi - x) * (2 * Real.pi - x)
private theorem contDiff_cubicSlopeFn : ContDiff ℝ 2 cubicSlopeFn := by
  unfold cubicSlopeFn
  exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul (contDiff_const.sub contDiff_id)
private theorem cubicSlopeFn_zero : cubicSlopeFn 0 = 0 := by simp [cubicSlopeFn]
private theorem cubicSlopeFn_pi : cubicSlopeFn Real.pi = 0 := by simp [cubicSlopeFn]
private theorem deriv_cubicSlopeFn (x : ℝ) :
    deriv cubicSlopeFn x = 2 * Real.pi ^ 2 - 6 * Real.pi * x + 3 * x ^ 2 := by
  have hd : HasDerivAt cubicSlopeFn
      ((1 * (Real.pi - x) + x * -1) * (2 * Real.pi - x) + x * (Real.pi - x) * -1) x :=
    (((hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub Real.pi)).mul
      ((hasDerivAt_id x).const_sub (2 * Real.pi)))
  rw [hd.deriv]; ring
private theorem deriv2_cubicSlopeFn (x : ℝ) :
    deriv (deriv cubicSlopeFn) x = 6 * (x - Real.pi) := by
  rw [show deriv cubicSlopeFn = fun t ↦ 2 * Real.pi ^ 2 - 6 * Real.pi * t + 3 * (t * t) from
    funext fun t ↦ by rw [deriv_cubicSlopeFn]; ring]
  have hd : HasDerivAt (fun t ↦ 2 * Real.pi ^ 2 - 6 * Real.pi * t + 3 * (t * t))
      (0 - 6 * Real.pi * 1 + 3 * (1 * x + x * 1)) x :=
    ((hasDerivAt_const x (2 * Real.pi ^ 2)).sub ((hasDerivAt_id x).const_mul (6 * Real.pi))).add
      (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul 3)
  rw [hd.deriv]; ring

/-- Smooth cubic witness `x ↦ x(π - x)(2π - x)` in `VSpace P` showing that a constant factor
`c > 1` is required in `supNormDeriv1 ≤ c * ‖u‖`: for every partition `P`,
`‖u‖² = 12 π³ < 4 π⁴ = |u'(0)|²`. -/
def cubicSlopeWitness (P : CrackPartition m) : VSpace P :=
  ofContDiffOn P contDiff_cubicSlopeFn.contDiffOn cubicSlopeFn_zero cubicSlopeFn_pi

/-- Exact squared `V`-norm `‖cubicSlopeWitness P‖² = 12 π³`. -/
theorem norm_cubicSlopeWitness_sq (P : CrackPartition m) :
    ‖cubicSlopeWitness P‖ ^ 2 = 12 * Real.pi ^ 3 := by
  rw [VSpace.norm_sq_eq]
  have hJ : ∀ j : Fin m, jumpDeriv1L P j (cubicSlopeWitness P).toPiecewiseH2 = 0 := fun j ↦ by
    rw [← jumpDeriv1_def]
    exact jumpDeriv1_ofContDiffOn P contDiff_cubicSlopeFn.contDiffOn
      cubicSlopeFn_zero cubicSlopeFn_pi j
  simp only [hJ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    add_zero]
  change ‖(cubicSlopeWitness P).deriv2H‖ ^ 2 = 12 * Real.pi ^ 3
  rw [HSpace.norm_sq_eq_sum]
  have hsub : ∀ i : Fin (m + 1),
      ‖(cubicSlopeWitness P).deriv2H i‖ ^ 2 =
        ∫ x in P.subinterval i, (6 * (x - Real.pi)) ^ 2 := fun i ↦ by
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    have hae := deriv2H_ofContDiffOn_ae P contDiff_cubicSlopeFn.contDiffOn
      cubicSlopeFn_zero cubicSlopeFn_pi i
    change ((cubicSlopeWitness P).deriv2H i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] _ at hae
    filter_upwards [hae] with x hx; rw [hx, deriv2_cubicSlopeFn, Real.norm_eq_abs, sq_abs]
  simp_rw [hsub]
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ (6 * (x - Real.pi)) ^ 2) (Set.Ioo 0 Real.pi) volume :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2
      ).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hbi : ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        ∫ x in P.subinterval i, (6 * (x - Real.pi)) ^ 2 =
      ∫ x in (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), P.subinterval i),
        (6 * (x - Real.pi)) ^ 2 :=
    (integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioo)
      (fun _ _ _ _ hik ↦ P.pairwise_disjoint_subinterval hik) fun i _ ↦
      hint_Ioo.mono_set (P.subinterval_subset_Ioo i)).symm
  rw [hbi, show (⋃ i ∈ (Finset.univ : Finset (Fin (m + 1))), P.subinterval i) =
      ⋃ i : Fin (m + 1), P.subinterval i by simp,
    P.volume_restrict_iUnion_subinterval, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  let F : ℝ → ℝ := fun x ↦ 12 * (x - Real.pi) * (x - Real.pi) * (x - Real.pi)
  have hF_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F ((6 * (x - Real.pi)) ^ 2) x :=
    fun x _ ↦ by
      have hd1 : HasDerivAt (fun t ↦ t - Real.pi) 1 x := (hasDerivAt_id x).sub_const Real.pi
      have hd3 := ((hd1.const_mul 12).mul hd1).mul hd1
      refine hd3.congr_deriv ?_; dsimp only [Pi.mul_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (((continuous_const.mul (continuous_id.sub continuous_const)).pow 2
      ).intervalIntegrable 0 Real.pi)]
  dsimp [F]; ring

/-- Nonvanishing of `cubicSlopeWitness P`. -/
theorem cubicSlopeWitness_ne_zero (P : CrackPartition m) : cubicSlopeWitness P ≠ 0 := fun h ↦ by
  have hsq := norm_cubicSlopeWitness_sq P
  rw [h, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
  linarith [show (0 : ℝ) < 12 * Real.pi ^ 3 by positivity]

/-- Initial slope `(cubicSlopeWitness P).evalDeriv1 0 = 2 π²`. -/
theorem evalDeriv1_cubicSlopeWitness_zero (P : CrackPartition m) :
    (cubicSlopeWitness P).evalDeriv1 0 = 2 * Real.pi ^ 2 := by
  rw [cubicSlopeWitness, evalDeriv1_ofContDiffOn_of_contDiff P contDiff_cubicSlopeFn
    cubicSlopeFn_zero cubicSlopeFn_pi ⟨le_rfl, Real.pi_pos.le⟩, deriv_cubicSlopeFn]
  ring

/-- `‖cubicSlopeWitness P‖ < |(cubicSlopeWitness P).evalDeriv1 0|` for every `m` and `P`. -/
theorem norm_cubicSlopeWitness_lt_abs_evalDeriv1_zero (P : CrackPartition m) :
    ‖cubicSlopeWitness P‖ < |(cubicSlopeWitness P).evalDeriv1 0| := by
  refine (sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
  rw [norm_cubicSlopeWitness_sq, evalDeriv1_cubicSlopeWitness_zero, sq_abs]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_cube : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
  nlinarith [show (2 * Real.pi ^ 2) ^ 2 - 12 * Real.pi ^ 3 =
    4 * Real.pi ^ 3 * (Real.pi - 3) by ring]

/-- `‖cubicSlopeWitness P‖ < ‖repDeriv1L P 0 (cubicSlopeWitness P).toPiecewiseH2‖` for every
`m` and `P`. -/
theorem norm_cubicSlopeWitness_lt_norm_repDeriv1L_zero (P : CrackPartition m) :
    ‖cubicSlopeWitness P‖ < ‖repDeriv1L P 0 (cubicSlopeWitness P).toPiecewiseH2‖ := by
  refine (norm_cubicSlopeWitness_lt_abs_evalDeriv1_zero P).trans_le ?_
  have h00 : P.node (0 : Fin (m + 1)).castSucc = 0 := by rw [Fin.castSucc_zero, P.node_zero]
  have h01 : (0 : ℝ) < P.node (0 : Fin (m + 1)).succ := by
    rw [← h00]; exact P.node_lt_succ 0
  have hev : (cubicSlopeWitness P).evalDeriv1 0 =
      repDeriv1L P 0 (cubicSlopeWitness P).toPiecewiseH2
        ⟨0, P.zero_mem_closedSubinterval_zero⟩ := by
    rw [evalDeriv1_def, piecewiseEvalDeriv1_eq_of_mem_Ico P _ ⟨le_of_eq h00, h01⟩]
  rw [hev]
  exact (repDeriv1L P 0 (cubicSlopeWitness P).toPiecewiseH2).norm_coe_le_norm
    ⟨0, P.zero_mem_closedSubinterval_zero⟩

/-- `‖cubicSlopeWitness P‖ < (cubicSlopeWitness P).supNormDeriv1` for every `m` and `P`. -/
theorem norm_cubicSlopeWitness_lt_supNormDeriv1 (P : CrackPartition m) :
    ‖cubicSlopeWitness P‖ < (cubicSlopeWitness P).supNormDeriv1 :=
  (norm_cubicSlopeWitness_lt_abs_evalDeriv1_zero P).trans_le
    ((cubicSlopeWitness P).abs_evalDeriv1_le_supNormDeriv1 (Set.left_mem_Icc.2 Real.pi_pos.le))

/-! #### Lemma 3.1(iii): Lipschitz continuity, `\eqref{hilbert:eq44}`, and `\eqref{hilbert:eq47}` -/
private lemma abs_evalVal_sub_le_of_le (u : VSpace P) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi) :
    |u.evalVal y - u.evalVal x| ≤ Real.sqrt (Real.pi + m) * ‖u‖ * (y - x) := by
  rw [← u.integral_deriv1_eq_evalVal_sub hx hxy hy]
  have hae : ∀ᵐ t ∂volume, t ∈ Ι x y →
      ((l2IntervalEquiv P).symm u.deriv1H : ℝ → ℝ) t = u.evalDeriv1 t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 u.deriv1L2_ae_eq_evalDeriv1,
      volume.ae_ne y] with t ht hne htu
    rw [uIoc_of_le hxy] at htu
    exact ht ⟨hx.trans_lt htu.1, (lt_of_le_of_ne htu.2 hne).trans_le hy⟩
  rw [intervalIntegral.integral_congr_ae hae]
  have h1 : |∫ t in x..y, u.evalDeriv1 t| ≤ ∫ t in x..y, |u.evalDeriv1 t| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f := u.evalDeriv1) hxy
  have hint_ev : IntervalIntegrable (fun t ↦ |u.evalDeriv1 t|) volume x y := by
    refine (intervalIntegrable_lp_Ioo ((l2IntervalEquiv P).symm u.deriv1H)
      hx hxy hy).norm.congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_uIoc] with t ht htu
    rw [Real.norm_eq_abs, ht htu]
  have h2 : ∫ t in x..y, |u.evalDeriv1 t| ≤ ∫ _t in x..y, Real.sqrt (Real.pi + m) * ‖u‖ :=
    intervalIntegral.integral_mono_on hxy hint_ev intervalIntegrable_const fun t ht ↦
      (u.abs_evalDeriv1_le_supNormDeriv1 ⟨hx.trans ht.1, ht.2.trans hy⟩).trans
        u.supNormDeriv1_le_mul_norm
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h2
  exact h1.trans h2

/-- Lipschitz estimate for `u.evalVal` on `[0, π]`:
`|u(y) - u(x)| ≤ √(π + m) * ‖u‖ * |y - x|`. -/
theorem abs_evalVal_sub_le (u : VSpace P) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 Real.pi) (hy : y ∈ Set.Icc 0 Real.pi) :
    |u.evalVal y - u.evalVal x| ≤ Real.sqrt (Real.pi + m) * ‖u‖ * |y - x| := by
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.2 hxy)]; exact u.abs_evalVal_sub_le_of_le hx.1 hxy hy.2
  · rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (sub_nonneg.2 hyx)]
    exact u.abs_evalVal_sub_le_of_le hy.1 hyx hx.2

/-- **Lipschitz continuity of `u ∈ VSpace P`** on `[0, π]` with Lipschitz constant
`√(π + m) * ‖u‖`. -/
theorem lipschitzOnWith_evalVal (u : VSpace P) :
    LipschitzOnWith (Real.toNNReal (Real.sqrt (Real.pi + m) * ‖u‖)) u.evalVal
      (Set.Icc 0 Real.pi) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq,
    Real.coe_toNNReal _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    abs_sub_comm x y, abs_sub_comm (u.evalVal x) (u.evalVal y)]
  exact u.abs_evalVal_sub_le hx hy

/-- **Supremum bound for `u`**: `u.supNormVal ≤ π * √(π + m) * ‖u‖`. -/
theorem supNormVal_le_mul_norm (u : VSpace P) :
    u.supNormVal ≤ Real.pi * Real.sqrt (Real.pi + m) * ‖u‖ := by
  rw [supNormVal_def]; refine csSup_le ((Set.nonempty_Icc.2 Real.pi_pos.le).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 := u.abs_evalVal_sub_le (Set.left_mem_Icc.2 Real.pi_pos.le) hx
  rw [u.evalVal_zero_point, sub_zero, sub_zero, abs_of_nonneg hx.1] at h1
  calc |u.evalVal x| ≤ Real.sqrt (Real.pi + m) * ‖u‖ * x := h1
    _ ≤ Real.sqrt (Real.pi + m) * ‖u‖ * Real.pi :=
        mul_le_mul_of_nonneg_left hx.2 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    _ = Real.pi * Real.sqrt (Real.pi + m) * ‖u‖ := by ring

/-- Existential form of the supremum bound on `u`. -/
theorem exists_supNormVal_le_mul_norm (P : CrackPartition m) :
    ∃ c > 0, ∀ u : VSpace P, u.supNormVal ≤ c * ‖u‖ :=
  ⟨Real.pi * Real.sqrt (Real.pi + m), mul_pos Real.pi_pos (Real.sqrt_pos.2 (by positivity)),
    fun u ↦ u.supNormVal_le_mul_norm⟩

/-- **`L²` bound for `u`**: `‖u.valH‖ ≤ π * √(π * (π + m)) * ‖u‖`. -/
theorem norm_valH_le_mul_norm (u : VSpace P) :
    ‖u.valH‖ ≤ Real.pi * Real.sqrt (Real.pi * (Real.pi + m)) * ‖u‖ := by
  have h1 : ‖u.valH‖ ≤ Real.sqrt Real.pi * u.supNormVal := by
    refine norm_hSpace_le_sqrt_pi_mul_sup u.supNormVal_nonneg fun i ↦ ?_
    filter_upwards [repValL_ae_eq P i u.toPiecewiseH2,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (P.subinterval i))] with x hx hxi
    rw [valH_def, hx, projIcc_of_mem (P.node_lt_succ i).le (Set.Ioo_subset_Icc_self hxi),
      ← u.evalVal_eq_repValL i (Set.Ioo_subset_Icc_self hxi)]
    exact u.abs_evalVal_le_supNormVal
      (P.closedSubinterval_subset_Icc i (Set.Ioo_subset_Icc_self hxi))
  calc ‖u.valH‖ ≤ Real.sqrt Real.pi * u.supNormVal := h1
    _ ≤ Real.sqrt Real.pi * (Real.pi * Real.sqrt (Real.pi + m) * ‖u‖) :=
        mul_le_mul_of_nonneg_left u.supNormVal_le_mul_norm (Real.sqrt_nonneg _)
    _ = Real.pi * Real.sqrt (Real.pi * (Real.pi + m)) * ‖u‖ := by
        rw [show Real.sqrt Real.pi * (Real.pi * Real.sqrt (Real.pi + m) * ‖u‖) =
          Real.pi * (Real.sqrt Real.pi * Real.sqrt (Real.pi + m)) * ‖u‖ by ring,
          ← Real.sqrt_mul Real.pi_pos.le]

/-- Existential form of the `L²` bound on `u`. -/
theorem exists_norm_valH_le_mul_norm (P : CrackPartition m) :
    ∃ c > 0, ∀ u : VSpace P, ‖u.valH‖ ≤ c * ‖u‖ :=
  ⟨Real.pi * Real.sqrt (Real.pi * (Real.pi + m)),
    mul_pos Real.pi_pos (Real.sqrt_pos.2 (by positivity)), fun u ↦ u.norm_valH_le_mul_norm⟩

end SupremumAndBounds

/-! ### Section 3: Equivalence of Norms and Completeness of `V` -/

section EquivalenceAndCompleteness

variable {m : ℕ} {P : CrackPartition m}

/-- Ambient `H²` norm `N₁(u) = √(|u|_H² + |u'|_H² + |u''|_H²)` on `VSpace P`. -/
@[expose] def normN1 (u : VSpace P) : ℝ :=
  Real.sqrt (‖u.valH‖ ^ 2 + ‖u.deriv1H‖ ^ 2 + ‖u.deriv2H‖ ^ 2)

/-- Reduced `H²` norm `N₂(u) = √(|u'|_H² + |u''|_H²)` on `VSpace P`. -/
@[expose] def normN2 (u : VSpace P) : ℝ :=
  Real.sqrt (‖u.deriv1H‖ ^ 2 + ‖u.deriv2H‖ ^ 2)

theorem normN1_def (u : VSpace P) :
    u.normN1 = Real.sqrt (‖u.valH‖ ^ 2 + ‖u.deriv1H‖ ^ 2 + ‖u.deriv2H‖ ^ 2) := rfl
theorem normN2_def (u : VSpace P) :
    u.normN2 = Real.sqrt (‖u.deriv1H‖ ^ 2 + ‖u.deriv2H‖ ^ 2) := rfl
theorem normN1_nonneg (u : VSpace P) : 0 ≤ u.normN1 := Real.sqrt_nonneg _
theorem normN2_nonneg (u : VSpace P) : 0 ≤ u.normN2 := Real.sqrt_nonneg _
theorem normN1_sq (u : VSpace P) :
    u.normN1 ^ 2 = ‖u.valH‖ ^ 2 + ‖u.deriv1H‖ ^ 2 + ‖u.deriv2H‖ ^ 2 := Real.sq_sqrt (by positivity)
theorem normN2_sq (u : VSpace P) :
    u.normN2 ^ 2 = ‖u.deriv1H‖ ^ 2 + ‖u.deriv2H‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- `u.normN1` agrees with the ambient Hilbert norm `‖u.toPiecewiseH2‖` in `PiecewiseH2 P`. -/
theorem normN1_eq_norm_toPiecewiseH2 (u : VSpace P) : u.normN1 = ‖u.toPiecewiseH2‖ := by
  rw [normN1_def, valH_def, deriv1H_def, deriv2H_def, ← PiecewiseH2.norm_sq_eq,
    Real.sqrt_sq (norm_nonneg _)]
private lemma norm_valH_sq_le (u : VSpace P) :
    ‖u.valH‖ ^ 2 ≤ Real.pi ^ 2 * (Real.pi * (Real.pi + m)) * ‖u‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) u.norm_valH_le_mul_norm 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h; linarith
private lemma norm_deriv1H_sq_le (u : VSpace P) :
    ‖u.deriv1H‖ ^ 2 ≤ Real.pi * (Real.pi + m) * ‖u‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) u.norm_deriv1H_le_mul_norm 2
  rwa [mul_pow, Real.sq_sqrt (by positivity)] at h
private lemma norm_le_const_mul_normN2 (u : VSpace P) :
    ‖u‖ ≤ Real.sqrt (1 + 8 * m * deriv1SupConst P ^ 2) * u.normN2 := by
  have hrep_le : ∀ (k : Fin (m + 1)) (t : P.closedSubinterval k),
      |repDeriv1L P k u.toPiecewiseH2 t| ≤ u.supNormDeriv1 := fun k t ↦
    ((repDeriv1L P k u.toPiecewiseH2).norm_coe_le_norm t).trans <| by
      rw [supNormDeriv1_eq_iSup_norm_repDeriv1L]
      exact le_ciSup (f := fun j : Fin (m + 1) ↦ ‖repDeriv1L P j u.toPiecewiseH2‖)
        (Set.Finite.bddAbove (Set.finite_range _)) k
  have hsum_sq : (‖u.deriv1H‖ + ‖u.deriv2H‖) ^ 2 ≤ 2 * u.normN2 ^ 2 := by
    rw [normN2_sq]; nlinarith [sq_nonneg (‖u.deriv1H‖ - ‖u.deriv2H‖)]
  have hjump_sq : ∀ j : Fin m, (u.jumpDeriv1 j) ^ 2 ≤ 8 * deriv1SupConst P ^ 2 * u.normN2 ^ 2 :=
    fun j ↦ by
    have hj0 : |u.jumpDeriv1 j| ≤ 2 * u.supNormDeriv1 := by
      rw [jumpDeriv1_def, jumpDeriv1L_apply]
      have h1 := hrep_le j.succ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩
      have h2 := hrep_le j.castSucc ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩
      exact (abs_sub _ _).trans (by linarith)
    have hj1 : |u.jumpDeriv1 j| ≤ 2 * deriv1SupConst P * (‖u.deriv1H‖ + ‖u.deriv2H‖) :=
      hj0.trans (by linarith [u.supNormDeriv1_le_deriv1SupConst_mul])
    have hj2 : (u.jumpDeriv1 j) ^ 2 ≤ (2 * deriv1SupConst P * (‖u.deriv1H‖ + ‖u.deriv2H‖)) ^ 2 :=
      by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj1 2
    nlinarith [sq_nonneg (deriv1SupConst P)]
  have hnorm_sq : ‖u‖ ^ 2 ≤ (1 + 8 * m * deriv1SupConst P ^ 2) * u.normN2 ^ 2 := by
    have hnorm := VSpace.norm_sq_eq u
    change ‖u‖ ^ 2 = ‖u.deriv2H‖ ^ 2 + ∑ j : Fin m, (u.jumpDeriv1 j) ^ 2 at hnorm
    have hd2 : ‖u.deriv2H‖ ^ 2 ≤ u.normN2 ^ 2 := by rw [normN2_sq]; linarith [sq_nonneg ‖u.deriv1H‖]
    have hs : ∑ j : Fin m, (u.jumpDeriv1 j) ^ 2 ≤ 8 * m * deriv1SupConst P ^ 2 * u.normN2 ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ hjump_sq j).trans_eq (by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
    linarith
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _)
    u.normN2_nonneg), mul_pow, Real.sq_sqrt (by positivity)]; exact Real.sqrt_le_sqrt hnorm_sq

/-- Equivalence between `‖·‖` and `normN2` on `VSpace P`. -/
theorem norm_equiv_normN2 (P : CrackPartition m) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : VSpace P, c₁ * u.normN2 ≤ ‖u‖ ∧ ‖u‖ ≤ c₂ * u.normN2 := by
  let A : ℝ := Real.sqrt (Real.pi * (Real.pi + m) + 1)
  have hA : 0 < A := Real.sqrt_pos.2 (by positivity)
  refine ⟨A⁻¹, inv_pos.2 hA, Real.sqrt (1 + 8 * m * deriv1SupConst P ^ 2),
    Real.sqrt_pos.2 (by positivity), fun u ↦ ⟨?_, u.norm_le_const_mul_normN2⟩⟩
  have hup : u.normN2 ≤ A * ‖u‖ := by
    rw [normN2_def, ← Real.sqrt_sq (mul_nonneg hA.le (norm_nonneg u)), mul_pow,
      Real.sq_sqrt (by positivity)]
    exact Real.sqrt_le_sqrt
      (by linarith [u.norm_deriv1H_sq_le, pow_le_pow_left₀ (norm_nonneg _) u.norm_deriv2H_le 2])
  calc A⁻¹ * u.normN2 ≤ A⁻¹ * (A * ‖u‖) := by gcongr
    _ = ‖u‖ := by field_simp

/-- Equivalence between `‖·‖` and `normN1` on `VSpace P`. -/
theorem norm_equiv_normN1 (P : CrackPartition m) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : VSpace P, c₁ * u.normN1 ≤ ‖u‖ ∧ ‖u‖ ≤ c₂ * u.normN1 := by
  obtain ⟨_, _, d₂, hd₂, heq⟩ := norm_equiv_normN2 P
  let K : ℝ := Real.sqrt (Real.pi ^ 2 * (Real.pi * (Real.pi + m)) + Real.pi * (Real.pi + m) + 1)
  have hK : 0 < K := Real.sqrt_pos.2 (by positivity)
  refine ⟨K⁻¹, inv_pos.2 hK, d₂, hd₂, fun u ↦ ⟨?_, ?_⟩⟩
  · have hup : u.normN1 ≤ K * ‖u‖ := by
      rw [normN1_def, ← Real.sqrt_sq (mul_nonneg hK.le (norm_nonneg u)), mul_pow,
        Real.sq_sqrt (by positivity)]
      have hd2 := pow_le_pow_left₀ (norm_nonneg _) u.norm_deriv2H_le 2
      exact Real.sqrt_le_sqrt (by linarith [u.norm_valH_sq_le, u.norm_deriv1H_sq_le, hd2])
    calc K⁻¹ * u.normN1 ≤ K⁻¹ * (K * ‖u‖) := by gcongr
      _ = ‖u‖ := by field_simp
  · exact (heq u).2.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖u.valH‖])) hd₂.le)

/-- Equivalence between `normN1` and `normN2` on `VSpace P`. -/
theorem normN1_equiv_normN2 (P : CrackPartition m) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : VSpace P, c₁ * u.normN2 ≤ u.normN1 ∧ u.normN1 ≤ c₂ * u.normN2 := by
  obtain ⟨c₁, hc₁, _, _, h1⟩ := norm_equiv_normN1 P
  obtain ⟨_, _, d₂, hd₂, h2⟩ := norm_equiv_normN2 P
  refine ⟨1, one_pos, c₁⁻¹ * d₂, mul_pos (inv_pos.2 hc₁) hd₂, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [one_mul, normN2_def, normN1_def]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖u.valH‖])
  · calc u.normN1 = c₁⁻¹ * (c₁ * u.normN1) := by field_simp
      _ ≤ c₁⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left (h1 u).1 (inv_nonneg.2 hc₁.le)
      _ ≤ c₁⁻¹ * (d₂ * u.normN2) := mul_le_mul_of_nonneg_left (h2 u).2 (inv_nonneg.2 hc₁.le)
      _ = (c₁⁻¹ * d₂) * u.normN2 := (mul_assoc _ _ _).symm

/-- Canonical continuous linear equivalence `VSpace P ≃L[ℝ] vSubmodule P` between the
`‖·‖_V`-normed space `VSpace P` and the closed subspace `vSubmodule P` with the `N₁` norm. -/
@[expose] def toSubmoduleCLE (P : CrackPartition m) : VSpace P ≃L[ℝ] vSubmodule P :=
  let h := norm_equiv_normN1 P; let c₁ := h.choose; let hc₁ := h.choose_spec.1
  let c₂ := h.choose_spec.2.choose; let hbound := h.choose_spec.2.choose_spec.2
  toSubmoduleLinearEquiv.toContinuousLinearEquivOfBounds c₁⁻¹ c₂
    (fun u ↦ by
      have hle : c₁ * u.normN1 ≤ ‖u‖ := (hbound u).1
      rw [toSubmoduleLinearEquiv_apply, ← Submodule.norm_coe]
      change ‖u.toPiecewiseH2‖ ≤ c₁⁻¹ * ‖u‖
      rw [← u.normN1_eq_norm_toPiecewiseH2]
      calc u.normN1 = c₁⁻¹ * (c₁ * u.normN1) := (inv_mul_cancel_left₀ hc₁.ne' u.normN1).symm
        _ ≤ c₁⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hc₁.le))
    (fun w ↦ by
      let u : VSpace P := toSubmoduleLinearEquiv.symm w
      change ‖u‖ ≤ c₂ * ‖w‖
      exact (hbound u).2.trans_eq
        (by rw [u.normN1_eq_norm_toPiecewiseH2, show u.toPiecewiseH2 = w.1 from rfl,
          ← Submodule.norm_coe]))
@[simp] theorem toSubmoduleCLE_apply (u : VSpace P) :
    toSubmoduleCLE P u = u.toSubmodule := rfl
@[simp] theorem toSubmoduleCLE_symm_apply (w : vSubmodule P) :
    (toSubmoduleCLE P).symm w = ⟨w⟩ := rfl

/-- **`VSpace P` is a complete real Hilbert space**. -/
instance instCompleteSpace (P : CrackPartition m) : CompleteSpace (VSpace P) :=
  (completeSpace_iff_isComplete_range
    ((toSubmoduleCLE P).antilipschitzWith.isUniformInducing
      ((toSubmoduleCLE P : VSpace P →L[ℝ] vSubmodule P).uniformContinuous))).2
    (by rw [(toSubmoduleCLE P).surjective.range_eq]; exact isComplete_univ)

end EquivalenceAndCompleteness

end VSpace

/-! ### Section 4: Compact Dense Embeddings and Gelfand Triple `V ↪ H ↪ V'` -/

section EmbeddingsAndGelfandTriple

variable {m : ℕ} (P : CrackPartition m)

/-- The open interval `(0, π)` bundled as an open subset `Opens ℝ`. -/
abbrev IntervalOpen0Pi : Opens ℝ := ⟨Set.Ioo 0 Real.pi, isOpen_Ioo⟩
private lemma hasWeakFDerivOn_valL2 (u : VSpace P) :
    HasWeakFDerivOn volume IntervalOpen0Pi u.valL2 (fun x ↦ innerSL ℝ (u.deriv1L2 x)) := by
  have ht₀ : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hloc : LocallyIntegrableOn (u.deriv1L2 : ℝ → ℝ) (Set.Ioo 0 Real.pi) volume :=
    Lp.locallyIntegrableOn u.deriv1L2 (by simp)
  have hae : (u.valL2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      fun t ↦ u.evalVal (Real.pi / 2) + ∫ s in Real.pi / 2..t, (u.deriv1L2 : ℝ → ℝ) s := by
    filter_upwards [u.valL2_ae_eq_evalVal,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 Real.pi))] with t ht htm
    rw [ht]
    have hftc1 := u.integral_deriv1_eq_evalVal_sub le_rfl ht₀.1.le ht₀.2.le
    have hftc2 := u.integral_deriv1_eq_evalVal_sub le_rfl htm.1.le htm.2.le
    rw [VSpace.evalVal_zero_point, sub_zero, ← VSpace.deriv1L2_def] at hftc1 hftc2
    have hi0 := VSpace.intervalIntegrable_lp_Ioo u.deriv1L2 le_rfl Real.pi_pos.le le_rfl
    have hsub := intervalIntegral.integral_interval_sub_left
      (hi0.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.Icc_subset_uIcc ⟨htm.1.le, htm.2.le⟩)))
      (hi0.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.Icc_subset_uIcc ⟨ht₀.1.le, ht₀.2.le⟩)))
    linarith [hftc1, hftc2, hsub]
  refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hsmul := ((hasWeakLineDerivOn_Ioo_iff_exists_ae_eq_add_intervalIntegral hloc ht₀).2
    ⟨u.evalVal (Real.pi / 2), hae⟩).smul_direction v
  simp only [smul_eq_mul, mul_one] at hsmul
  refine hsmul.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
private def embedW1pFun (u : VSpace P) : TauCeti.W1p volume IntervalOpen0Pi 2 :=
  TauCeti.W1p.mk u.valL2 u.deriv1L2 (hasWeakFDerivOn_valL2 P u)
private theorem value_embedW1pFun (u : VSpace P) : TauCeti.W1p.value (embedW1pFun P u) = u.valL2 :=
  TauCeti.W1p.value_mk _ _ _
private theorem gradient_embedW1pFun (u : VSpace P) :
    TauCeti.W1p.gradient (embedW1pFun P u) = u.deriv1L2 := TauCeti.W1p.gradient_mk _ _ _
private lemma embedW1pFun_mem (u : VSpace P) :
    embedW1pFun P u ∈ TauCeti.w1p0Submodule volume IntervalOpen0Pi 2 := by
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) Real.pi_pos]
  let w : C(Set.Icc (0 : ℝ) Real.pi, ℝ) := ⟨fun t ↦ u.evalVal t.1,
    u.continuousOn_evalVal.comp_continuous continuous_subtype_val fun ht ↦ ht.2⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL Real.pi_pos (embedW1pFun P u) = w := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff Real.pi_pos _ _).2
    rw [value_embedW1pFun]
    filter_upwards [u.valL2_ae_eq_evalVal,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 Real.pi))] with t ht htm
    rw [ht, projIcc_of_mem Real.pi_pos.le (Set.Ioo_subset_Icc_self htm)]; rfl
  rw [TauCeti.W1p.intervalTraceL_apply, hrep]
  exact Prod.ext u.evalVal_zero_point u.evalVal_pi
private theorem embedW1pFun_add (u v : VSpace P) :
    embedW1pFun P (u + v) = embedW1pFun P u + embedW1pFun P v :=
  TauCeti.W1p.ext_value <| by
    rw [value_embedW1pFun, VSpace.valL2_add, ← value_embedW1pFun P u, ← value_embedW1pFun P v,
      ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, map_add]
private theorem embedW1pFun_smul (c : ℝ) (u : VSpace P) :
    embedW1pFun P (c • u) = c • embedW1pFun P u :=
  TauCeti.W1p.ext_value <| by
    rw [value_embedW1pFun, VSpace.valL2_smul, ← value_embedW1pFun P u,
      ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, map_smul]

/-- Continuous linear embedding `VSpace P →L[ℝ] H₀¹(0, π)`. -/
def embedW1p0 : VSpace P →L[ℝ] TauCeti.W1p0 volume IntervalOpen0Pi 2 :=
  LinearMap.mkContinuous
    { toFun u := ⟨embedW1pFun P u, embedW1pFun_mem P u⟩
      map_add' u v := Subtype.ext (embedW1pFun_add P u v)
      map_smul' c u := Subtype.ext (embedW1pFun_smul P c u) }
    (Real.pi * Real.sqrt (Real.pi * (Real.pi + m)) + Real.sqrt (Real.pi * (Real.pi + m)))
    fun u ↦ by
      change ‖embedW1pFun P u‖ ≤ _ * ‖u‖
      have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (embedW1pFun P u)
      rw [value_embedW1pFun, gradient_embedW1pFun, VSpace.norm_valL2, VSpace.norm_deriv1L2] at hle
      nlinarith [u.norm_valH_le_mul_norm, u.norm_deriv1H_le_mul_norm]

/-- The `L²(0, π)` value of `embedW1p0 P u` is `(l2IntervalEquiv P).symm u.valH`. -/
theorem value_embedW1p0 (u : VSpace P) :
    TauCeti.W1p.value (embedW1p0 P u : TauCeti.W1p volume IntervalOpen0Pi 2) =
      (l2IntervalEquiv P).symm u.valH := by
  change TauCeti.W1p.value (embedW1pFun P u) = _
  rw [value_embedW1pFun, VSpace.valL2_def]

/-- Applying `W1p0.valueL` to `embedW1p0 P u` recovers `(l2IntervalEquiv P).symm u.valH`. -/
theorem valueL_embedW1p0 (u : VSpace P) :
    TauCeti.W1p0.valueL (embedW1p0 P u) = (l2IntervalEquiv P).symm u.valH := by
  rw [TauCeti.W1p0.valueL_apply, value_embedW1p0]

/-- The `L²(0, π)` weak gradient of `embedW1p0 P u` is `(l2IntervalEquiv P).symm u.deriv1H`. -/
theorem gradient_embedW1p0 (u : VSpace P) :
    TauCeti.W1p.gradient (embedW1p0 P u).1 = (l2IntervalEquiv P).symm u.deriv1H := by
  change TauCeti.W1p.gradient (embedW1pFun P u) = _
  rw [gradient_embedW1pFun, VSpace.deriv1L2_def]

/-- Continuous linear embedding `VSpace P →L[ℝ] HSpace P` sending `u` to `u.valH`. -/
@[expose] def embedH : VSpace P →L[ℝ] HSpace P :=
  ((l2IntervalEquiv P).toLinearIsometry.toContinuousLinearMap.comp TauCeti.W1p0.valueL).comp
    (embedW1p0 P)
@[simp] theorem embedH_apply (u : VSpace P) : embedH P u = u.valH := by
  rw [embedH, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, valueL_embedW1p0]
  exact (l2IntervalEquiv P).apply_symm_apply u.valH

/-- Factorization of `embedH P` through `embedW1p0 P` and `TauCeti.W1p0.valueL`. -/
theorem embedH_eq_comp_embedW1p0 :
    embedH P =
      ((l2IntervalEquiv P).toLinearIsometry.toContinuousLinearMap.comp TauCeti.W1p0.valueL).comp
        (embedW1p0 P) := rfl

/-- Injectivity of `embedH P`. -/
theorem embedH_injective : Function.Injective (embedH P) := fun u v huv ↦ by
  simp only [embedH_apply, VSpace.valH_def] at huv
  exact VSpace.toPiecewiseH2_injective (valH_injective P huv)

/-- Injectivity of `embedW1p0 P`. -/
theorem embedW1p0_injective : Function.Injective (embedW1p0 P) := fun u v huv ↦ by
  apply embedH_injective P
  calc embedH P u = (l2IntervalEquiv P) (TauCeti.W1p0.valueL (embedW1p0 P u)) := rfl
    _ = (l2IntervalEquiv P) (TauCeti.W1p0.valueL (embedW1p0 P v)) := by rw [huv]
    _ = embedH P v := rfl
private def subintervalIncl (i : Fin (m + 1)) : SubintervalL2 P i →L[ℝ] HSpace P :=
  LinearMap.mkContinuous
    { toFun := PiLp.single 2 i
      map_add' := fun _ _ ↦ PiLp.single_add 2 i
      map_smul' := fun c x ↦ by
        ext1 k; by_cases hk : k = i
        · subst hk; simp
        · simp [hk] }
    1 fun x ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [HSpace.norm_sq_eq_sum, Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
private theorem subintervalIncl_apply_self (i : Fin (m + 1)) (x : SubintervalL2 P i) :
    subintervalIncl P i x i = x := by
  change (PiLp.single 2 i x : HSpace P) i = x; simp
private theorem subintervalIncl_apply_ne {i k : Fin (m + 1)} (h : k ≠ i)
    (x : SubintervalL2 P i) : subintervalIncl P i x k = 0 := by
  change (PiLp.single 2 i x : HSpace P) k = 0; simp [h]
private lemma sum_subintervalIncl_apply
    (T : ∀ i : Fin (m + 1), VSpace P →L[ℝ] SubintervalL2 P i)
    (u : VSpace P) (k : Fin (m + 1)) :
    (∑ i : Fin (m + 1), (subintervalIncl P i).comp (T i)) u k = T k u := by
  rw [sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k
    (fun i _ hik ↦ by
      rw [ContinuousLinearMap.comp_apply]; exact subintervalIncl_apply_ne P hik.symm _)
    (fun hk ↦ False.elim (hk (Finset.mem_univ k))),
    ContinuousLinearMap.comp_apply, subintervalIncl_apply_self]

/-- **Compactness of `V ↪ H₀¹(0, π)`**. -/
theorem isCompactOperator_embedW1p0 : IsCompactOperator (embedW1p0 P) := by
  let subW22ToW12 : ∀ i : Fin (m + 1),
      VSpace P →L[ℝ] TauCeti.W1p volume (P.subintervalOpens i) 2 := fun i ↦
    (TauCeti.Wkp.lowerOrderL 1).comp
      ((SubintervalH2.wkpEquiv P i).toLinearIsometry.toContinuousLinearMap.comp
        ((PiLp.proj 2 _ i).comp ((vSubmodule P).subtypeL.comp
          (VSpace.toSubmoduleCLE P).toContinuousLinearMap)))
  have hcomp_sub : ∀ i : Fin (m + 1), IsCompactOperator (subW22ToW12 i) := fun i ↦
    (TauCeti.Wkp.isCompactOperator_lowerOrderL_interval (by norm_num) (P.node_lt_succ i) 1).comp_clm
      _
  have hsub_eq : ∀ u k, (subW22ToW12 k u : TauCeti.W1p volume (P.subintervalOpens k) 2) =
      TauCeti.Wkp.lowerOrder 1 (u.toPiecewiseH2 k).wkp := fun u k ↦ by
    change (TauCeti.Wkp.lowerOrderL 1 (u.toPiecewiseH2 k).wkp :
        TauCeti.W1p volume (P.subintervalOpens k) 2) = _
    exact TauCeti.Wkp.lowerOrderL_apply 1 (u.toPiecewiseH2 k).wkp
  have hval_eq : ∀ u k, TauCeti.W1p.valueL (subW22ToW12 k u) = u.valH k := fun u k ↦ by
    rw [TauCeti.W1p.valueL_apply, hsub_eq, TauCeti.Wkp.value_lowerOrder_one,
      VSpace.valH_def, valH_apply, SubintervalH2.val_def]
  have hderiv_eq : ∀ u k, TauCeti.W1p.gradientL (subW22ToW12 k u) = u.deriv1H k := fun u k ↦ by
    rw [TauCeti.W1p.gradientL_apply, hsub_eq, VSpace.deriv1H_def, deriv1H_apply,
      SubintervalH2.deriv1_def]
  have hcomp_val : IsCompactOperator (embedH P) := by
    have heq : embedH P = ∑ i : Fin (m + 1),
        (subintervalIncl P i).comp (TauCeti.W1p.valueL.comp (subW22ToW12 i)) := by
      ext1 u; ext1 k
      rw [embedH_apply, sum_subintervalIncl_apply, ContinuousLinearMap.comp_apply, hval_eq]
    rw [heq]
    exact (compactOperator (RingHom.id ℝ) (VSpace P) (HSpace P)).sum_mem fun i _ ↦
      ((hcomp_sub i).clm_comp TauCeti.W1p.valueL).clm_comp (subintervalIncl P i)
  let deriv1Map : VSpace P →L[ℝ] HSpace P :=
    ∑ i : Fin (m + 1), (subintervalIncl P i).comp (TauCeti.W1p.gradientL.comp (subW22ToW12 i))
  have hderiv1_apply : ∀ u : VSpace P, deriv1Map u = u.deriv1H := fun u ↦ by
    ext1 k; rw [sum_subintervalIncl_apply, ContinuousLinearMap.comp_apply, hderiv_eq]
  have hcomp_deriv1 : IsCompactOperator deriv1Map :=
    (compactOperator (RingHom.id ℝ) (VSpace P) (HSpace P)).sum_mem fun i _ ↦
      ((hcomp_sub i).clm_comp TauCeti.W1p.gradientL).clm_comp (subintervalIncl P i)
  let J : TauCeti.W1p0 volume IntervalOpen0Pi 2 →L[ℝ] HSpace P × HSpace P :=
    ((l2IntervalEquiv P).toLinearIsometry.toContinuousLinearMap.comp TauCeti.W1p0.valueL).prod
      ((l2IntervalEquiv P).toLinearIsometry.toContinuousLinearMap.comp
        (TauCeti.W1p.gradientL.comp
          (TauCeti.w1p0Submodule volume IntervalOpen0Pi 2).toSubmodule.subtypeL))
  have hJ_anti : AntilipschitzWith 2 J := J.antilipschitz_of_bound fun w ↦ by
    have hnorm := TauCeti.W1p.norm_le_norm_value_add_norm_gradient
      (w : TauCeti.W1p volume IntervalOpen0Pi 2)
    have h1 : ‖TauCeti.W1p.value (w : TauCeti.W1p volume IntervalOpen0Pi 2)‖ ≤ ‖J w‖ := by
      have hle : ‖(J w).1‖ ≤ ‖J w‖ := le_max_left _ _
      change ‖(l2IntervalEquiv P) (TauCeti.W1p0.valueL w)‖ ≤ ‖J w‖ at hle
      rwa [(l2IntervalEquiv P).norm_map, TauCeti.W1p0.valueL_apply] at hle
    have h2 : ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume IntervalOpen0Pi 2)‖ ≤ ‖J w‖ := by
      have hle : ‖(J w).2‖ ≤ ‖J w‖ := le_max_right _ _
      change ‖(l2IntervalEquiv P)
        (TauCeti.W1p.gradientL (w : TauCeti.W1p volume IntervalOpen0Pi 2))‖ ≤ ‖J w‖ at hle
      rwa [(l2IntervalEquiv P).norm_map, TauCeti.W1p.gradientL_apply] at hle
    norm_num only [NNReal.coe_ofNat]
    change ‖(w : TauCeti.W1p volume IntervalOpen0Pi 2)‖ ≤ 2 * ‖J w‖; linarith
  have hcomp_J : IsCompactOperator (J.comp (embedW1p0 P)) := by
    have heq : J.comp (embedW1p0 P) =
        (ContinuousLinearMap.inl ℝ (HSpace P) (HSpace P)).comp (embedH P) +
          (ContinuousLinearMap.inr ℝ (HSpace P) (HSpace P)).comp deriv1Map := by
      ext1 u; refine Prod.ext ?_ ?_
      · simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.inr_apply, Prod.fst_add, add_zero]
        change (l2IntervalEquiv P) (TauCeti.W1p0.valueL (embedW1p0 P u)) = embedH P u
        rw [embedH_apply, valueL_embedW1p0, (l2IntervalEquiv P).apply_symm_apply]
      · simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.inr_apply, Prod.snd_add, zero_add]
        change (l2IntervalEquiv P) (TauCeti.W1p.gradientL (embedW1p0 P u).1) = deriv1Map u
        rw [TauCeti.W1p.gradientL_apply, gradient_embedW1p0,
          (l2IntervalEquiv P).apply_symm_apply, hderiv1_apply]
    rw [heq]
    change IsCompactOperator (⇑((ContinuousLinearMap.inl ℝ (HSpace P) (HSpace P)).comp (embedH P)) +
      ⇑((ContinuousLinearMap.inr ℝ (HSpace P) (HSpace P)).comp deriv1Map))
    exact (hcomp_val.clm_comp (ContinuousLinearMap.inl ℝ (HSpace P) (HSpace P))).add
      (hcomp_deriv1.clm_comp (ContinuousLinearMap.inr ℝ (HSpace P) (HSpace P)))
  refine (isCompactOperator_iff_totallyBounded_image_closedBall _ zero_lt_one).mpr ?_
  refine (totallyBounded_image_iff (hJ_anti.isUniformInducing J.uniformContinuous)).mp ?_
  rw [Set.image_image]
  exact hcomp_J.totallyBounded_image_closedBall 1

/-- **Compactness of `V ↪ H`**. -/
theorem isCompactOperator_embedH : IsCompactOperator (embedH P) := by
  rw [embedH_eq_comp_embedW1p0]
  exact (isCompactOperator_embedW1p0 P).clm_comp
    ((l2IntervalEquiv P).toLinearIsometry.toContinuousLinearMap.comp TauCeti.W1p0.valueL)

/-- **Density of `V ↪ H₀¹(0, π)`**. -/
theorem denseRange_embedW1p0 : DenseRange (embedW1p0 P) := by
  rw [Metric.denseRange_iff]
  intro w ε hε
  have hw_mem : (w : TauCeti.W1p volume IntervalOpen0Pi 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume IntervalOpen0Pi 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact w.2
  obtain ⟨y, ⟨φ, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 hw_mem ε hε
  have h0 : (φ : ℝ → ℝ) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(φ.tsupport_subset h).1]
  have hpi : (φ : ℝ → ℝ) Real.pi = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(φ.tsupport_subset h).2]
  have hφ : ContDiffOn ℝ 2 (φ : ℝ → ℝ) (Set.Icc 0 Real.pi) :=
    (φ.contDiff.of_le (by simp)).contDiffOn
  refine ⟨VSpace.ofContDiffOn P hφ h0 hpi, ?_⟩
  have heq : (embedW1p0 P (VSpace.ofContDiffOn P hφ h0 hpi) :
      TauCeti.W1p volume IntervalOpen0Pi 2) =
      TauCeti.W1p.ofTestFunctionₗ volume IntervalOpen0Pi 2 φ := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    rw [value_embedW1p0, TauCeti.W1p.value_ofTestFunctionₗ]
    filter_upwards [(VSpace.ofContDiffOn P hφ h0 hpi).valL2_ae_eq_evalVal,
      TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := IntervalOpen0Pi) 2 φ,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 Real.pi))] with x hx1 hx2 hxi
    rw [VSpace.valL2_def] at hx1
    rw [hx1, hx2, VSpace.evalVal_ofContDiffOn P hφ h0 hpi (Ioo_subset_Icc_self hxi)]
  change dist (w : TauCeti.W1p volume IntervalOpen0Pi 2)
      (embedW1p0 P (VSpace.ofContDiffOn P hφ h0 hpi) :
        TauCeti.W1p volume IntervalOpen0Pi 2) < ε
  rwa [heq]

/-- **Density of `V ↪ H`**. -/
theorem denseRange_embedH : DenseRange (embedH P) := by
  rw [embedH_eq_comp_embedW1p0]
  have hd_val : DenseRange
      (((l2IntervalEquiv P).toLinearIsometry.toContinuousLinearMap).comp
        (TauCeti.W1p0.valueL (mu := volume) (Omega := IntervalOpen0Pi) (p := 2))) :=
    (l2IntervalEquiv P).surjective.denseRange.comp
      TauCeti.W1p0.denseRange_valueL_two (l2IntervalEquiv P).continuous
  exact hd_val.comp (denseRange_embedW1p0 P) (ContinuousLinearMap.continuous _)

/-- The ambient Hilbert space `HSpace P` is infinite-dimensional. -/
theorem not_finiteDimensional_hSpace : ¬ FiniteDimensional ℝ (HSpace P) := fun _ ↦
  MeasureTheory.L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) volume isOpen_Ioo
    ⟨Real.pi / 2, by positivity, by linarith [Real.pi_pos]⟩
    (Module.Finite.equiv (l2IntervalEquiv P).symm.toLinearEquiv)

/-- Gelfand triple dual embedding `H →L[ℝ] V'` extending the inner product of `H`. -/
@[expose] def embedDualH : HSpace P →L[ℝ] StrongDual ℝ (VSpace P) :=
  (embedH P).gelfandDual
@[simp] theorem embedDualH_apply (f : HSpace P) (v : VSpace P) :
    embedDualH P f v = ⟪f, embedH P v⟫_ℝ :=
  (embedH P).gelfandDual_apply f v

/-- Injectivity of the dual embedding `H ↪ V'` in the Gelfand triple `V ↪ H ↪ V'`. -/
theorem embedDualH_injective : Function.Injective (embedDualH P) :=
  (embedH P).gelfandDual_injective (denseRange_embedH P)

/-- Density of the dual embedding `H ↪ V'` in the Gelfand triple `V ↪ H ↪ V'`. -/
theorem denseRange_embedDualH : DenseRange (embedDualH P) := by
  let e := (InnerProductSpace.toDual ℝ (VSpace P)).symm
  let R : StrongDual ℝ (VSpace P) ≃L[ℝ] VSpace P :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
      map_add' := e.map_add, map_smul' := fun c x ↦ by simp [e]
      continuous_toFun := e.continuous, continuous_invFun := e.symm.continuous }
  have hcomp : DenseRange (R.toContinuousLinearMap.comp (embedDualH P)) := by
    let S : Submodule ℝ (VSpace P) :=
      LinearMap.range ((R.toContinuousLinearMap.comp (embedDualH P) : HSpace P →ₗ[ℝ] VSpace P))
    change Dense (S : Set (VSpace P))
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro v₀ hv₀
    have horth : ∀ f : HSpace P, ⟪f, embedH P v₀⟫_ℝ = 0 := fun f ↦ by
      have h0 : ⟪R (embedDualH P f), v₀⟫_ℝ = 0 := by
        simpa only [real_inner_comm] using hv₀ (R (embedDualH P f)) ⟨f, rfl⟩
      change ⟪e (embedDualH P f), v₀⟫_ℝ = 0 at h0
      rwa [InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v₀) (y := embedDualH P f),
        embedDualH_apply] at h0
    have hself := horth (embedH P v₀); rw [inner_self_eq_zero] at hself
    exact embedH_injective P (hself.trans (map_zero (embedH P)).symm)
  have hfull : DenseRange
      (R.symm.toContinuousLinearMap.comp (R.toContinuousLinearMap.comp (embedDualH P))) :=
    R.symm.surjective.denseRange.comp hcomp R.symm.continuous
  simpa only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_def,
    ContinuousLinearEquiv.symm_apply_apply] using hfull

end EmbeddingsAndGelfandTriple

end Papers.arxiv_2110_06406

end

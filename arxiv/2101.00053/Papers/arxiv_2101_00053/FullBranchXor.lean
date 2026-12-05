module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rezki Chemlal, "A note on combining chaotic
   dynamical systems using the fuzzy logic XOR operator", arXiv:2101.00053,
   https://arxiv.org/abs/2101.00053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Papers.arxiv_2101_00053.Defs

import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import PaperLib.Dynamics.Interval.UnimodalMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Full-Branch Interval Maps, Bounded Distortion, and Mirror Symmetry

This module formalizes Section 3.3 of Chemlal's paper on combining chaotic interval maps via
fuzzy logic XOR under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Piecewise affine zero-distortion theorem**: `iterated_affine_on_piece`,
  `hasBoundedIterateDistortion_of_isPiecewiseAffineFullBranchWith`,
  `hasBoundedDerivDistortion_one_of_isPiecewiseAffineFullBranchWith`.
- **Canonical full-branch examples and distortion results (Example 7)**:
  - `twoBranchPartition` and full-branch / zero-distortion theorems for `Dynamics.tentMap` and
    `Dynamics.betaMap 2`.
  - `isPiecewiseC2FullBranchWith_fullLogisticMap`, `hasFullBranchCount_fullLogisticMap`, and
    partition-independent refutations
    `not_hasBoundedDerivDistortion_fullLogisticMap_of_isFullBranchWith` and
    `not_hasBoundedIterateDistortion_fullLogisticMap_of_isFullBranchWith`.
  - `threeBranchPartition`, `isPiecewiseC2FullBranchWith_cubicMap`, `hasFullBranchCount_cubicMap`,
    and partition-independent refutations
    `not_hasBoundedDerivDistortion_cubicMap_of_isFullBranchWith` and
    `not_hasBoundedIterateDistortion_cubicMap_of_isFullBranchWith`.
- **Mirror symmetry, branch-count uniqueness, and branch doubling (Proposition 8)**:
  `hasFullBranchCount_mirrorMap`, `hasFullBranchCount_eq_ncard_halfPreimage`,
  `hasFullBranchCount_unique`, `prop2_piecewiseContinuous_mapXor`,
  `prop2_fullBranchCount_mapXor`.
-/

public section

namespace Papers.arxiv_2101_00053

open Filter Function Set
open scoped Topology

/-! ### 1. Piecewise affine full-branch maps have zero iterate distortion -/

section PiecewiseAffineDistortion

private lemma isOpen_affine_image {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} (ha : a ≠ 0) :
    IsOpen ((fun x : ℝ ↦ a * x + b) '' U) := by
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun x ↦ a * x + b
      invFun := fun y ↦ (y - b) / a
      left_inv := fun x ↦ by field_simp; ring
      right_inv := fun y ↦ by field_simp; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  simpa [e] using e.isOpenMap U hU

private lemma iterated_affine_prefix {f : ℝ → ℝ} {I : Set ℝ} {P : IntervalPartition I}
    (hf : IsPiecewiseAffineFullBranchWith f I P) {n : ℕ} {w : Fin n → Set ℝ}
    (hw : ∀ i, w i ∈ P.pieces) :
    ∀ k (hk : k < n), ∃ A B : ℝ, A ≠ 0 ∧
      ∀ x ∈ interior (iteratedPartitionPiece f n w),
        f^[k] x ∈ interior (w ⟨k, hk⟩) ∧ f^[k] x = A * x + B := by
  let U : Set ℝ := interior (iteratedPartitionPiece f n w)
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨1, 0, one_ne_zero, fun x hx ↦ ⟨?_, by simp⟩⟩
    exact interior_maximal (interior_subset.trans fun y hy ↦
      (mem_iteratedPartitionPiece_iff.mp hy) ⟨0, hk⟩) isOpen_interior hx
  | succ k ih =>
    intro hk
    obtain ⟨A, B, hA, hprev⟩ := ih (Nat.lt_of_succ_lt hk)
    obtain ⟨_, a, b, ha, haff⟩ := (isPiecewiseAffineFullBranchWith_iff.mp hf)
      (w ⟨k, Nat.lt_of_succ_lt hk⟩) (hw ⟨k, Nat.lt_of_succ_lt hk⟩)
    have hA' : a * A ≠ 0 := mul_ne_zero ha hA
    have heq : ∀ x ∈ U, f^[k + 1] x = (a * A) * x + (a * B + b) := fun x hx ↦ by
      obtain ⟨hx_int, hxk⟩ := hprev x hx
      rw [Function.iterate_succ_apply', haff _ hx_int, hxk]; ring
    have himg : f^[k + 1] '' U = (fun x : ℝ ↦ (a * A) * x + (a * B + b)) '' U :=
      image_congr heq
    have himg_open : IsOpen (f^[k + 1] '' U) :=
      himg ▸ isOpen_affine_image isOpen_interior hA'
    have himg_sub : f^[k + 1] '' U ⊆ w ⟨k + 1, hk⟩ := by
      rintro _ ⟨x, hx, rfl⟩
      exact (mem_iteratedPartitionPiece_iff.mp (interior_subset hx)) ⟨k + 1, hk⟩
    exact ⟨a * A, a * B + b, hA', fun x hx ↦
      ⟨interior_maximal himg_sub himg_open ⟨x, hx, rfl⟩, heq x hx⟩⟩

/-- On the interior of every $n$-cylinder piece, a piecewise affine full-branch map's $n$-th
iterate agrees with a nonconstant affine function $x \mapsto ax + b$ ($a \ne 0$). -/
theorem iterated_affine_on_piece {f : ℝ → ℝ} {I : Set ℝ} {P : IntervalPartition I}
    (hf : IsPiecewiseAffineFullBranchWith f I P) {n : ℕ} {w : Fin n → Set ℝ}
    (hw : ∀ i, w i ∈ P.pieces) :
    ∃ a b : ℝ, a ≠ 0 ∧
      ∀ x ∈ interior (iteratedPartitionPiece f n w), f^[n] x = a * x + b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 0, one_ne_zero, fun x _ ↦ by simp⟩
  · have hm : n - 1 < n := Nat.sub_lt hn zero_lt_one
    obtain ⟨A, B, hA, hprev⟩ := iterated_affine_prefix hf hw (n - 1) hm
    obtain ⟨_, a, b, ha, haff⟩ := (isPiecewiseAffineFullBranchWith_iff.mp hf)
      (w ⟨n - 1, hm⟩) (hw ⟨n - 1, hm⟩)
    refine ⟨a * A, a * B + b, mul_ne_zero ha hA, fun x hx ↦ ?_⟩
    obtain ⟨hx_int, hxm⟩ := hprev x hx
    rw [(Nat.sub_add_cancel hn).symm, Function.iterate_succ_apply', haff _ hx_int, hxm]; ring

private lemma hasDerivAt_iterated_of_affine {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {n : ℕ} {a b : ℝ} (heq : ∀ x ∈ U, f^[n] x = a * x + b) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (f^[n]) a x :=
  (by simpa using ((hasDerivAt_id x).const_mul a).add_const b :
    HasDerivAt (fun t : ℝ ↦ a * t + b) a x).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU.mem_nhds hx) heq)

/-- Every piecewise affine full-branch map has bounded iterate distortion with distortion constant
$C = 0$. -/
theorem hasBoundedIterateDistortion_of_isPiecewiseAffineFullBranchWith {f : ℝ → ℝ} {I : Set ℝ}
    {P : IntervalPartition I} (hf : IsPiecewiseAffineFullBranchWith f I P) :
    HasBoundedIterateDistortion f I P := by
  rw [hasBoundedIterateDistortion_iff]
  refine ⟨0, fun n _ w hw x hx y hy ↦ ?_⟩
  obtain ⟨a, b, ha, heq⟩ := iterated_affine_on_piece hf hw
  have hdx := hasDerivAt_iterated_of_affine isOpen_interior heq hx
  have hdy := hasDerivAt_iterated_of_affine isOpen_interior heq hy
  exact ⟨hdx.differentiableAt, hdx.deriv ▸ ha, hdy.differentiableAt, hdy.deriv ▸ ha,
    by rw [hdx.deriv, hdy.deriv, div_self ha, abs_one, Real.log_one]⟩

/-- At order $n = 1$, a piecewise affine full-branch map satisfies the first-derivative zero
distortion bound on every $1$-cylinder interior. -/
theorem hasBoundedDerivDistortion_one_of_isPiecewiseAffineFullBranchWith {f : ℝ → ℝ}
    {I : Set ℝ} {P : IntervalPartition I} (hf : IsPiecewiseAffineFullBranchWith f I P)
    (w : Fin 1 → Set ℝ) (hw : ∀ i, w i ∈ P.pieces)
    {x y : ℝ} (hx : x ∈ interior (iteratedPartitionPiece f 1 w))
    (hy : y ∈ interior (iteratedPartitionPiece f 1 w)) :
    iteratedDeriv 1 f x ≠ 0 ∧ iteratedDeriv 1 f y ≠ 0 ∧
      Real.log |iteratedDeriv 1 f x / iteratedDeriv 1 f y| ≤ 0 := by
  obtain ⟨a, b, ha, heq⟩ := iterated_affine_on_piece hf hw
  have hdx := hasDerivAt_iterated_of_affine isOpen_interior heq hx
  have hdy := hasDerivAt_iterated_of_affine isOpen_interior heq hy
  rw [Function.iterate_one] at hdx hdy
  rw [iteratedDeriv_one, hdx.deriv, hdy.deriv]
  exact ⟨ha, ha, by rw [div_self ha, abs_one, Real.log_one]⟩

end PiecewiseAffineDistortion

/-! ### 2. Canonical full-branch examples and distortion bounds -/

section ExamplesAndDistortion

private lemma bijOn_Ioo_of_affine {f : ℝ → ℝ} {u v a b : ℝ} (huv : u < v)
    (haff : ∀ x ∈ Ioo u v, f x = a * x + b)
    (hend : (a * u + b = 0 ∧ a * v + b = 1) ∨ (a * u + b = 1 ∧ a * v + b = 0)) :
    BijOn f (Ioo u v) (Ioo 0 1) := by
  rcases hend with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hpos : 0 < a := by nlinarith
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [haff x hx]; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    · rw [haff x hx, haff y hy] at hxy; exact mul_left_cancel₀ hpos.ne' (by linarith)
    · have hm : (y - b) / a ∈ Ioo u v :=
        ⟨(lt_div_iff₀ hpos).mpr (by linarith [hy.1, hu]),
          (div_lt_iff₀ hpos).mpr (by linarith [hy.2, hv])⟩
      exact ⟨(y - b) / a, hm, by rw [haff _ hm]; field_simp [hpos.ne']; ring⟩
  · have hneg : a < 0 := by nlinarith
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [haff x hx]; exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
    · rw [haff x hx, haff y hy] at hxy; exact mul_left_cancel₀ hneg.ne (by linarith)
    · have hm : (y - b) / a ∈ Ioo u v :=
        ⟨(lt_div_iff_of_neg hneg).mpr (by linarith [hy.2, hu]),
          (div_lt_iff_of_neg hneg).mpr (by linarith [hy.1, hv])⟩
      exact ⟨(y - b) / a, hm, by rw [haff _ hm]; field_simp [hneg.ne]; ring⟩

private lemma isHomeomorphOn_of_bijOn_strictMonoOn {f : ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hbij : BijOn f U V) (hmono : StrictMonoOn f U) :
    IsHomeomorphOn f U V := by
  classical
  obtain ⟨e, he_val⟩ : ∃ e : ↥U ≃o ↥V, ∀ x : ↥U, (e x : ℝ) = f x.1 :=
    ⟨StrictMono.orderIsoOfSurjective (fun x : ↥U ↦ (⟨f x.1, hbij.mapsTo x.2⟩ : ↥V))
      (fun x y hxy ↦ hmono x.2 y.2 hxy)
      fun y ↦ let ⟨x, hx, hfx⟩ := hbij.surjOn y.2; ⟨⟨x, hx⟩, Subtype.ext hfx⟩,
     fun _ ↦ rfl⟩
  have hf_cont : Continuous fun x : ↥U ↦ e x := by
    have hf_val : Continuous fun x : ↥U ↦ f x.1 := continuous_iff_continuousAt.mpr fun x ↦
      (hmono.continuousAt_of_image_mem_nhds (hU.mem_nhds x.2)
        (hbij.image_eq ▸ hV.mem_nhds (hbij.mapsTo x.2))).comp
        continuous_subtype_val.continuousAt
    have hfun : (fun x : ↥U ↦ (e x : ℝ)) = fun x ↦ f x.1 := funext he_val
    exact (hfun ▸ hf_val).subtype_mk _
  have hg_cont : Continuous fun y : ↥V ↦ e.symm y := by
    let g : ℝ → ℝ := fun y ↦ if hy : y ∈ V then (e.symm ⟨y, hy⟩ : ℝ) else 0
    have hg_eq : ∀ y : ↥V, (e.symm y : ℝ) = g y.1 := fun y ↦ by
      dsimp [g]; split_ifs with h
      · rfl
      · exact absurd y.2 h
    have hg_mono : StrictMonoOn g V := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
      rw [← hg_eq ⟨y₁, hy₁⟩, ← hg_eq ⟨y₂, hy₂⟩]
      exact e.symm.strictMono (show (⟨y₁, hy₁⟩ : ↥V) < ⟨y₂, hy₂⟩ from hlt)
    have hg_img : g '' V = U := by
      ext x; refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨y, hy, rfl⟩; rw [← hg_eq ⟨y, hy⟩]; exact (e.symm ⟨y, hy⟩).2
      · refine ⟨f x, hbij.mapsTo hx, ?_⟩
        rw [← hg_eq ⟨f x, hbij.mapsTo hx⟩,
          show (⟨f x, hbij.mapsTo hx⟩ : ↥V) = e ⟨x, hx⟩ from Subtype.ext (he_val ⟨x, hx⟩).symm]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    have hg_val : Continuous fun y : ↥V ↦ g y.1 := continuous_iff_continuousAt.mpr fun y ↦
      (hg_mono.continuousAt_of_image_mem_nhds (hV.mem_nhds y.2)
        (hg_img ▸ (hg_eq y ▸ hU.mem_nhds (e.symm y).2))).comp
        continuous_subtype_val.continuousAt
    have hfun : (fun y : ↥V ↦ (e.symm y : ℝ)) = fun y ↦ g y.1 := funext hg_eq
    exact (hfun ▸ hg_val).subtype_mk _
  rw [isHomeomorphOn_iff]
  exact ⟨⟨e.toEquiv, hf_cont, hg_cont⟩, he_val⟩

private lemma isHomeomorphOn_of_bijOn_strictAntiOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hbij : BijOn f U (Ioo (0 : ℝ) 1)) (hanti : StrictAntiOn f U) :
    IsHomeomorphOn f U (Ioo 0 1) := by
  let g : ℝ → ℝ := fun x ↦ 1 - f x
  have hbij_g : BijOn g U (Ioo (0 : ℝ) 1) :=
    ⟨fun x hx ↦ ⟨by linarith [(hbij.mapsTo hx).2], by linarith [(hbij.mapsTo hx).1]⟩,
     fun x hx y hy hxy ↦ hbij.injOn hx hy (by dsimp [g] at hxy; linarith),
     fun y hy ↦
       let ⟨x, hx, hfx⟩ := hbij.surjOn (show 1 - y ∈ Ioo (0 : ℝ) 1 from
         ⟨by linarith [hy.2], by linarith [hy.1]⟩)
       ⟨x, hx, by dsimp [g]; linarith⟩⟩
  obtain ⟨eg, heg⟩ := isHomeomorphOn_iff.mp (isHomeomorphOn_of_bijOn_strictMonoOn hU isOpen_Ioo
    hbij_g fun x hx y hy hxy ↦ by dsimp [g]; linarith [hanti hx hy hxy])
  let ref : ↥(Ioo (0 : ℝ) 1) ≃ₜ ↥(Ioo (0 : ℝ) 1) :=
    { toFun := fun y ↦ ⟨1 - y.1, by linarith [y.2.2], by linarith [y.2.1]⟩
      invFun := fun y ↦ ⟨1 - y.1, by linarith [y.2.2], by linarith [y.2.1]⟩
      left_inv := fun y ↦ Subtype.ext (by ring)
      right_inv := fun y ↦ Subtype.ext (by ring)
      continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _ }
  rw [isHomeomorphOn_iff]
  refine ⟨eg.trans ref, fun x ↦ ?_⟩
  change 1 - (eg x : ℝ) = f x.1
  rw [heg x]; dsimp [g]; ring

private lemma isHomeomorphOn_of_strictMonoOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b))
    (hfa : f a = 0) (hfb : f b = 1) : IsHomeomorphOn f (Ioo a b) (Ioo 0 1) :=
  isHomeomorphOn_of_bijOn_strictMonoOn isOpen_Ioo isOpen_Ioo
    ⟨fun _ hx ↦ ⟨hfa ▸ hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1,
        hfb ▸ hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2⟩,
      hmono.injOn.mono Ioo_subset_Icc_self,
      fun y hy ↦ intermediate_value_Ioo hab.le hf_cont (by simpa [hfa, hfb] using hy)⟩
    (hmono.mono Ioo_subset_Icc_self)

private lemma isHomeomorphOn_of_strictAntiOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b))
    (hfa : f a = 1) (hfb : f b = 0) : IsHomeomorphOn f (Ioo a b) (Ioo 0 1) :=
  isHomeomorphOn_of_bijOn_strictAntiOn isOpen_Ioo
    ⟨fun _ hx ↦ ⟨hfb ▸ hanti (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2,
        hfa ▸ hanti (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1⟩,
      hanti.injOn.mono Ioo_subset_Icc_self,
      fun y hy ↦ intermediate_value_Ioo' hab.le hf_cont (by simpa [hfa, hfb] using hy)⟩
    (hanti.mono Ioo_subset_Icc_self)

private lemma isDiffeomorphOn_two_of_isHomeomorphOn {f : ℝ → ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hhom : IsHomeomorphOn f U V)
    (hcd : ContDiffOn ℝ 2 f U) (hd : ∀ x ∈ U, deriv f x ≠ 0) :
    IsDiffeomorphOn 2 f U V := by
  classical
  obtain ⟨e, he⟩ := isHomeomorphOn_iff.mp hhom
  let g : ℝ → ℝ := fun y ↦ if hy : y ∈ V then (e.symm ⟨y, hy⟩ : ℝ) else 0
  have hfg : ∀ x ∈ U, f x ∈ V ∧ g (f x) = x := fun x hx ↦ by
    have hfx : f x = (e ⟨x, hx⟩ : ℝ) := (he ⟨x, hx⟩).symm
    have hmem : f x ∈ V := hfx ▸ (e ⟨x, hx⟩).2
    refine ⟨hmem, ?_⟩
    dsimp [g]; rw [dite_eq_left hmem, show (⟨f x, hmem⟩ : ↥V) = e ⟨x, hx⟩ from Subtype.ext hfx,
      e.symm_apply_apply]
  have hgf : ∀ y ∈ V, g y ∈ U ∧ f (g y) = y := fun y hy ↦ by
    have hgy : g y = (e.symm ⟨y, hy⟩ : ℝ) := by dsimp [g]; rw [dite_eq_left hy]
    refine ⟨hgy ▸ (e.symm ⟨y, hy⟩).2, ?_⟩
    rw [hgy, (he (e.symm ⟨y, hy⟩)).symm, e.apply_symm_apply]
  have hg_cd : ContDiffOn ℝ 2 g V := fun y hy ↦ by
    let x : ℝ := g y
    have hx : x ∈ U := (hgf y hy).1
    have hxy : f x = y := (hgf y hy).2
    have hcd_at : ContDiffAt ℝ 2 f x := hcd.contDiffAt (hU.mem_nhds hx)
    let f' : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f x) (hd x hx))
    have hf' : HasFDerivAt f (f' : ℝ →L[ℝ] ℝ) x := by
      convert (hcd_at.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt using 1
      exact ContinuousLinearMap.ext_ring (by simp [f'])
    have hloc := hcd_at.to_localInverse hf' (by norm_num)
    have hleft := (hcd_at.hasStrictFDerivAt hf' (by norm_num)).eventually_left_inverse
    have hg_cont : ContinuousAt g y := by
      rw [← hV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, hy⟩)]
      have hcomp : g ∘ (Subtype.val : ↥V → ℝ) = fun v : ↥V ↦ (e.symm v : ℝ) := by
        funext v; dsimp [g]; exact dite_eq_left v.2
      rw [hcomp]; exact (continuous_subtype_val.comp e.symm.continuous).continuousAt
    have hev : g =ᶠ[𝓝 y] hcd_at.localInverse hf' (by norm_num) := by
      filter_upwards [hV.mem_nhds hy, hg_cont.tendsto.eventually hleft] with v hv hfv
      rw [← hfv, (hgf v hv).2]; rfl
    exact ((hxy ▸ hloc).congr_of_eventuallyEq hev).contDiffWithinAt
  rw [isDiffeomorphOn_iff]
  exact ⟨g, hfg, hgf, hcd, hg_cd⟩

private lemma exists_near_interior_of_notMem {w : Set ℝ} (hw : w.OrdConnected)
    {x₀ c ε : ℝ} (hx₀ : x₀ ∈ interior w) (hc : c ∈ w) (hc_not : c ∉ interior w) (hε : 0 < ε) :
    ∃ y ∈ interior w, y ≠ c ∧ |y - c| ≤ ε := by
  have hne : x₀ ≠ c := fun h ↦ hc_not (h ▸ hx₀)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let t : ℝ := min ((c - x₀) / 2) ε
    have ht0 : 0 < t := lt_min (half_pos (sub_pos.mpr hlt)) hε
    have hsub : Ioo x₀ c ⊆ interior w :=
      interior_maximal (Ioo_subset_Icc_self.trans (hw.out (interior_subset hx₀) hc)) isOpen_Ioo
    refine ⟨c - t, hsub ⟨?_, by linarith⟩, by linarith, ?_⟩
    · have : t < c - x₀ := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hlt))
      linarith
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht0]; exact min_le_right _ _
  · let t : ℝ := min ((x₀ - c) / 2) ε
    have ht0 : 0 < t := lt_min (half_pos (sub_pos.mpr hgt)) hε
    have hsub : Ioo c x₀ ⊆ interior w :=
      interior_maximal (Ioo_subset_Icc_self.trans (hw.out hc (interior_subset hx₀))) isOpen_Ioo
    refine ⟨c + t, hsub ⟨by linarith, ?_⟩, by linarith, ?_⟩
    · have : t < x₀ - c := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hgt))
      linarith
    · rw [add_sub_cancel_left, abs_of_pos ht0]; exact min_le_right _ _

private lemma not_bounded_of_unbounded_ratio {f : ℝ → ℝ}
    {P : IntervalPartition (Icc (0 : ℝ) 1)}
    (h : ∀ C : ℝ, ∃ w ∈ P.pieces, ∃ x ∈ interior w, ∃ y ∈ interior w,
      C < Real.log |deriv f x / deriv f y|) :
    ¬ HasBoundedDerivDistortion f (Icc 0 1) P ∧
      ¬ HasBoundedIterateDistortion f (Icc 0 1) P := by
  refine ⟨fun hd ↦ ?_, fun hi ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hasBoundedDerivDistortion_iff.mp hd
    obtain ⟨w0, hw0, x, hx, y, hy, hlt⟩ := h C
    have hpiece : iteratedPartitionPiece f 1 (fun _ ↦ w0) = w0 := by ext z; simp
    have hx' : x ∈ interior (iteratedPartitionPiece f 1 fun _ ↦ w0) := by rw [hpiece]; exact hx
    have hy' : y ∈ interior (iteratedPartitionPiece f 1 fun _ ↦ w0) := by rw [hpiece]; exact hy
    have hbound := (hC 1 (by simp) (fun _ ↦ w0) (fun _ ↦ hw0) x hx' y hy').2.2
    rw [iteratedDeriv_one] at hbound; linarith
  · obtain ⟨C, hC⟩ := hasBoundedIterateDistortion_iff.mp hi
    obtain ⟨w0, hw0, x, hx, y, hy, hlt⟩ := h C
    have hpiece : iteratedPartitionPiece f 1 (fun _ ↦ w0) = w0 := by ext z; simp
    have hx' : x ∈ interior (iteratedPartitionPiece f 1 fun _ ↦ w0) := by rw [hpiece]; exact hx
    have hy' : y ∈ interior (iteratedPartitionPiece f 1 fun _ ↦ w0) := by rw [hpiece]; exact hy
    have hbound := (hC 1 le_rfl (fun _ ↦ w0) (fun _ ↦ hw0) x hx' y hy').2.2.2.2
    rw [Function.iterate_one] at hbound; linarith

private lemma unbounded_ratio_of_deriv_vanish_at_bdry {f : ℝ → ℝ}
    {P : IntervalPartition (Icc (0 : ℝ) 1)} {w : Set ℝ} (hw : w ∈ P.pieces)
    {c x₀ δ₀ K C : ℝ} (hc_mem : c ∈ w) (hc_not : c ∉ interior w)
    (hx₀ : x₀ ∈ interior w) (hd_x₀ : deriv f x₀ ≠ 0) (hδ₀ : 0 < δ₀) (hK : 0 < K)
    (hbound : ∀ y : ℝ, y ≠ c → |y - c| ≤ δ₀ → deriv f y ≠ 0 ∧ |deriv f y| ≤ K * |y - c|) :
    ∃ x ∈ interior w, ∃ y ∈ interior w, C < Real.log |deriv f x / deriv f y| := by
  let ε : ℝ := min δ₀ (|deriv f x₀| / (K * (Real.exp C + 1)))
  have hε : 0 < ε := lt_min hδ₀ (div_pos (abs_pos.mpr hd_x₀) (by positivity))
  obtain ⟨y, hy_int, hy_ne, hy_le⟩ :=
    exists_near_interior_of_notMem (P.ordConnected w hw) hx₀ hc_mem hc_not hε
  obtain ⟨hd_y, hy_K⟩ := hbound y hy_ne (hy_le.trans (min_le_left _ _))
  have hy_abs_pos : 0 < |deriv f y| := abs_pos.mpr hd_y
  have hy_abs_le : |deriv f y| ≤ |deriv f x₀| / (Real.exp C + 1) := by
    calc |deriv f y| ≤ K * |y - c| := hy_K
      _ ≤ K * (|deriv f x₀| / (K * (Real.exp C + 1))) :=
          mul_le_mul_of_nonneg_left (hy_le.trans (min_le_right _ _)) hK.le
      _ = |deriv f x₀| / (Real.exp C + 1) := by
          have hne : K ≠ 0 := hK.ne'
          have hne2 : Real.exp C + 1 ≠ 0 := by positivity
          field_simp [hne, hne2]
  have hratio : Real.exp C < |deriv f x₀ / deriv f y| := by
    rw [abs_div]
    have h1 : Real.exp C + 1 ≤ |deriv f x₀| / |deriv f y| := (le_div_iff₀ hy_abs_pos).mpr (by
      have hmul := mul_le_mul_of_nonneg_left hy_abs_le (by positivity : 0 ≤ Real.exp C + 1)
      rwa [mul_div_cancel₀ _ (by positivity)] at hmul)
    linarith
  exact ⟨x₀, hx₀, y, hy_int, (Real.log_exp C).symm ▸ Real.log_lt_log (Real.exp_pos C) hratio⟩

/-- Canonical two-piece interval partition $\{[0, 1 / 2), [1 / 2, 1]\}$ of $[0, 1]$. -/
noncomputable def twoBranchPartition : IntervalPartition (Icc (0 : ℝ) 1) where
  pieces := {Ico (0 : ℝ) (1 / 2), Icc (1 / 2) 1}
  countable := (countable_singleton _).insert _
  nonempty w hw := by
    rcases hw with rfl | rfl
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1 / 2, by norm_num, by norm_num⟩
  ordConnected w hw := by
    rcases hw with rfl | rfl <;> [exact ordConnected_Ico; exact ordConnected_Icc]
  subset w hw := by
    rcases hw with rfl | rfl
    · exact Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num))
    · exact Icc_subset_Icc (by norm_num) le_rfl
  pairwiseDisjoint := by
    intro u hu v hv hne
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (hne rfl).elim
    · exact disjoint_left.mpr fun _ hx hy ↦ by linarith [hx.2, hy.1]
    · exact disjoint_left.mpr fun _ hx hy ↦ by linarith [hx.1, hy.2]
    · exact (hne rfl).elim
  sUnion_eq := by
    rw [sUnion_insert, sUnion_singleton]; exact Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)

/-- Definitional unfolding of `twoBranchPartition`. -/
theorem twoBranchPartition_def :
    twoBranchPartition.pieces = {Ico (0 : ℝ) (1 / 2), Icc (1 / 2) 1} := by rfl

/-- Piece set of `twoBranchPartition`. -/
@[simp, grind =]
theorem twoBranchPartition_pieces :
    twoBranchPartition.pieces = {Ico (0 : ℝ) (1 / 2), Icc (1 / 2) 1} := by rfl

/-- `twoBranchPartition.pieces` is finite. -/
theorem twoBranchPartition_pieces_finite : twoBranchPartition.pieces.Finite :=
  (finite_singleton _).insert _

/-- `twoBranchPartition` has exactly $2$ pieces. -/
theorem twoBranchPartition_pieces_ncard : twoBranchPartition.pieces.ncard = 2 := by
  rw [twoBranchPartition_pieces, ncard_insert_of_notMem _ (finite_singleton _), ncard_singleton]
  intro hmem
  have h0 : (0 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := (mem_singleton_iff.mp hmem) ▸ ⟨by norm_num, by norm_num⟩
  norm_num at h0

/-- The tent map is piecewise affine full-branch on $[0, 1]$ with respect to
`twoBranchPartition`. -/
theorem isPiecewiseAffineFullBranchWith_tentMap :
    IsPiecewiseAffineFullBranchWith Dynamics.tentMap (Icc 0 1) twoBranchPartition := by
  rw [isPiecewiseAffineFullBranchWith_iff]
  intro w hw
  rw [twoBranchPartition_pieces, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · rw [interior_Ico, interior_Icc]
    have haff : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), Dynamics.tentMap x = 2 * x + 0 := fun x hx ↦ by
      rw [Dynamics.tentMap_of_le_half hx.2.le, add_zero]
    exact ⟨bijOn_Ioo_of_affine (by norm_num) haff (Or.inl ⟨by norm_num, by norm_num⟩),
      2, 0, by norm_num, haff⟩
  · rw [interior_Icc, interior_Icc]
    have haff : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, Dynamics.tentMap x = (-2) * x + 2 := fun x hx ↦ by
      rw [Dynamics.tentMap_of_half_le hx.1.le]; ring
    exact ⟨bijOn_Ioo_of_affine (by norm_num) haff (Or.inr ⟨by norm_num, by norm_num⟩),
      -2, 2, by norm_num, haff⟩

/-- The tent map has $2$ full branches on $[0, 1]$. -/
theorem hasFullBranchCount_tentMap : HasFullBranchCount Dynamics.tentMap (Icc 0 1) 2 :=
  hasFullBranchCount_iff.mpr ⟨twoBranchPartition, twoBranchPartition_pieces_finite,
    twoBranchPartition_pieces_ncard, isPiecewiseAffineFullBranchWith_tentMap.isFullBranchWith⟩

/-- The tent map has bounded iterate distortion on $[0, 1]$ with respect to `twoBranchPartition`
(with distortion constant $C = 0$). -/
theorem hasBoundedIterateDistortion_tentMap :
    HasBoundedIterateDistortion Dynamics.tentMap (Icc 0 1) twoBranchPartition :=
  hasBoundedIterateDistortion_of_isPiecewiseAffineFullBranchWith
    isPiecewiseAffineFullBranchWith_tentMap

/-- The literal printed $n \in \{1, 2\}$ derivative distortion condition fails for
`Dynamics.tentMap` on `twoBranchPartition` because the second derivative vanishes on affine
branches, confirming that the printed notation refers to $n$-th iterates. -/
theorem not_hasBoundedDerivDistortion_tentMap :
    ¬ HasBoundedDerivDistortion Dynamics.tentMap (Icc 0 1) twoBranchPartition := by
  rw [hasBoundedDerivDistortion_iff]
  rintro ⟨C, hC⟩
  let w : Fin 2 → Set ℝ := fun _ ↦ Ico (0 : ℝ) (1 / 2)
  have hw : ∀ i, w i ∈ twoBranchPartition.pieces := fun _ ↦ by
    rw [twoBranchPartition_pieces]; exact mem_insert _ _
  have hsub : Ioo (0 : ℝ) (1 / 4) ⊆ iteratedPartitionPiece Dynamics.tentMap 2 w := fun x hx ↦ by
    rw [mem_iteratedPartitionPiece_iff]
    intro i; fin_cases i
    · exact ⟨hx.1.le, hx.2.trans (by norm_num)⟩
    · dsimp [w]
      rw [abs_of_neg (by linarith [hx.2]), show (1 : ℝ) - -(2 * x - 1) = 2 * x by ring]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx_int : (1 / 8 : ℝ) ∈ interior (iteratedPartitionPiece Dynamics.tentMap 2 w) :=
    interior_maximal hsub isOpen_Ioo ⟨by norm_num, by norm_num⟩
  have hev : Dynamics.tentMap =ᶠ[𝓝 (1 / 8 : ℝ)] fun t : ℝ ↦ 2 * t := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (1 / 8 : ℝ) ∈ Ioo 0 (1 / 2))]
      with t ht
    exact Dynamics.tentMap_of_le_half ht.2.le
  have h2 : iteratedDeriv 2 Dynamics.tentMap (1 / 8) = 0 := by
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fun t : ℝ ↦ (2 : ℝ) * t) = fun _ ↦ 2 := funext fun t ↦
      ((hasDerivAt_id t).const_mul (2 : ℝ)).deriv.trans (by ring)
    rw [hd, deriv_const']
  exact (hC 2 (by simp) w hw (1 / 8) hx_int (1 / 8) hx_int).1 h2

/-- The doubling map `Dynamics.betaMap 2` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_doublingMap_unitIcc : MapsTo (Dynamics.betaMap 2) (Icc 0 1) (Icc 0 1) :=
  fun x _ ↦ Ico_subset_Icc_self (Dynamics.betaMap_mem_Ico 2 x)

/-- The doubling map `Dynamics.betaMap 2` is piecewise affine full-branch on $[0, 1]$ with respect
to `twoBranchPartition`. -/
theorem isPiecewiseAffineFullBranchWith_doublingMap :
    IsPiecewiseAffineFullBranchWith (Dynamics.betaMap 2) (Icc 0 1) twoBranchPartition := by
  rw [isPiecewiseAffineFullBranchWith_iff]
  intro w hw
  rw [twoBranchPartition_pieces, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · rw [interior_Ico, interior_Icc]
    have haff : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), Dynamics.betaMap 2 x = 2 * x + 0 := fun x hx ↦ by
      rw [Dynamics.betaMap_apply, add_zero, Int.fract_eq_iff]
      exact ⟨by linarith [hx.1], by linarith [hx.2], 0, by norm_num⟩
    exact ⟨bijOn_Ioo_of_affine (by norm_num) haff (Or.inl ⟨by norm_num, by norm_num⟩),
      2, 0, by norm_num, haff⟩
  · rw [interior_Icc, interior_Icc]
    have haff : ∀ x ∈ Ioo (1 / 2 : ℝ) 1, Dynamics.betaMap 2 x = 2 * x + (-1) := fun x hx ↦ by
      rw [Dynamics.betaMap_apply, Int.fract_eq_iff]
      exact ⟨by linarith [hx.1], by linarith [hx.2], 1, by push_cast; ring⟩
    exact ⟨bijOn_Ioo_of_affine (by norm_num) haff (Or.inl ⟨by norm_num, by norm_num⟩),
      2, -1, by norm_num, haff⟩

/-- The doubling map `Dynamics.betaMap 2` has $2$ full branches on $[0, 1]$. -/
theorem hasFullBranchCount_doublingMap : HasFullBranchCount (Dynamics.betaMap 2) (Icc 0 1) 2 :=
  hasFullBranchCount_iff.mpr ⟨twoBranchPartition, twoBranchPartition_pieces_finite,
    twoBranchPartition_pieces_ncard, isPiecewiseAffineFullBranchWith_doublingMap.isFullBranchWith⟩

/-- The doubling map `Dynamics.betaMap 2` has bounded iterate distortion on $[0, 1]$ with respect
to `twoBranchPartition` (with distortion constant $C = 0$). -/
theorem hasBoundedIterateDistortion_doublingMap :
    HasBoundedIterateDistortion (Dynamics.betaMap 2) (Icc 0 1) twoBranchPartition :=
  hasBoundedIterateDistortion_of_isPiecewiseAffineFullBranchWith
    isPiecewiseAffineFullBranchWith_doublingMap

private lemma contDiff_fullLogisticMap : ContDiff ℝ 2 Dynamics.fullLogisticMap := by
  rw [show Dynamics.fullLogisticMap = fun x : ℝ ↦ 4 * x * (1 - x) from
    funext Dynamics.fullLogisticMap_apply]
  exact (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)

/-- The full logistic map `Dynamics.fullLogisticMap` is piecewise $C^2$ full-branch on $[0, 1]$
with respect to `twoBranchPartition`. -/
theorem isPiecewiseC2FullBranchWith_fullLogisticMap :
    IsPiecewiseC2FullBranchWith Dynamics.fullLogisticMap (Icc 0 1) twoBranchPartition := by
  rw [isPiecewiseC2FullBranchWith_iff]
  intro w hw
  rw [twoBranchPartition_pieces, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · rw [interior_Ico, interior_Icc]
    have hb := Dynamics.isStrictMonoFullBranch_fullLogisticMap_left
    refine isDiffeomorphOn_two_of_isHomeomorphOn isOpen_Ioo isOpen_Ioo
      (isHomeomorphOn_of_strictMonoOn_Icc (by norm_num) hb.2.2.1 hb.2.2.2.1
        hb.2.2.2.2.1 hb.2.2.2.2.2)
      contDiff_fullLogisticMap.contDiffOn fun x hx ↦ by
        rw [Dynamics.fullLogisticMap_def, Dynamics.deriv_logisticMap]; linarith [hx.2]
  · rw [interior_Icc, interior_Icc]
    have hb := Dynamics.isStrictAntiFullBranch_fullLogisticMap_right
    refine isDiffeomorphOn_two_of_isHomeomorphOn isOpen_Ioo isOpen_Ioo
      (isHomeomorphOn_of_strictAntiOn_Icc (by norm_num) hb.2.2.1 hb.2.2.2.1
        hb.2.2.2.2.1 hb.2.2.2.2.2)
      contDiff_fullLogisticMap.contDiffOn fun x hx ↦ by
        rw [Dynamics.fullLogisticMap_def, Dynamics.deriv_logisticMap]; linarith [hx.1]

/-- The full logistic map `Dynamics.fullLogisticMap` has $2$ full branches on $[0, 1]$. -/
theorem hasFullBranchCount_fullLogisticMap :
    HasFullBranchCount Dynamics.fullLogisticMap (Icc 0 1) 2 :=
  hasFullBranchCount_iff.mpr ⟨twoBranchPartition, twoBranchPartition_pieces_finite,
    twoBranchPartition_pieces_ncard,
    isPiecewiseC2FullBranchWith_fullLogisticMap.isPiecewiseC1FullBranchWith
      |>.isPiecewiseContinuousFullBranchWith.isFullBranchWith⟩

private lemma fullLogisticMap_unbounded_ratio {P : IntervalPartition (Icc (0 : ℝ) 1)}
    (hP : IsFullBranchWith Dynamics.fullLogisticMap (Icc 0 1) P) (C : ℝ) :
    ∃ w ∈ P.pieces, ∃ x ∈ interior w, ∃ y ∈ interior w,
      C < Real.log |deriv Dynamics.fullLogisticMap x / deriv Dynamics.fullLogisticMap y| := by
  obtain ⟨w, hw, hw_mem⟩ := mem_sUnion.mp (P.sUnion_eq ▸ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1))
  have hbij := (isFullBranchWith_iff.mp hP) w hw
  obtain ⟨x₀, hx₀, _⟩ := hbij.surjOn (by rw [interior_Icc]; norm_num : (1 / 2 : ℝ) ∈ _)
  have hhalf_not_int : (1 / 2 : ℝ) ∉ interior w := fun hmem ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (1 / 2) hmem
    have hm : 1 / 2 - ε / 2 ∈ interior w := hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    have hp : 1 / 2 + ε / 2 ∈ interior w := hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    have heq : Dynamics.fullLogisticMap (1 / 2 - ε / 2) =
        Dynamics.fullLogisticMap (1 / 2 + ε / 2) := by
      rw [← Dynamics.fullLogisticMap_one_sub (1 / 2 - ε / 2), show 1 - (1 / 2 - ε / 2) =
        1 / 2 + ε / 2 by ring]
    linarith [hbij.injOn hm hp heq]
  have hx₀_ne : x₀ ≠ 1 / 2 := fun h ↦ hhalf_not_int (h ▸ hx₀)
  have hd_x₀_ne : deriv Dynamics.fullLogisticMap x₀ ≠ 0 := by
    rw [Dynamics.fullLogisticMap_def, Dynamics.deriv_logisticMap]
    exact mul_ne_zero (by norm_num) (by intro h; exact hx₀_ne (by linarith))
  obtain ⟨x, hx, y, hy, hlt⟩ := unbounded_ratio_of_deriv_vanish_at_bdry hw hw_mem hhalf_not_int hx₀
    hd_x₀_ne (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 8) (C := C) fun y hy_ne _ ↦ by
      rw [Dynamics.fullLogisticMap_def, Dynamics.deriv_logisticMap,
        show (4 : ℝ) * (1 - 2 * y) = (-8) * (y - 1 / 2) by ring, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      exact ⟨mul_ne_zero (by norm_num) (sub_ne_zero.mpr hy_ne), le_rfl⟩
  exact ⟨w, hw, x, hx, y, hy, hlt⟩

/-- For **every** full-branch interval partition $P$ of $[0, 1]$ for `Dynamics.fullLogisticMap`,
`HasBoundedDerivDistortion Dynamics.fullLogisticMap (Icc 0 1) P` fails near the critical point
$1 / 2$. -/
theorem not_hasBoundedDerivDistortion_fullLogisticMap_of_isFullBranchWith
    {P : IntervalPartition (Icc (0 : ℝ) 1)}
    (hP : IsFullBranchWith Dynamics.fullLogisticMap (Icc 0 1) P) :
    ¬ HasBoundedDerivDistortion Dynamics.fullLogisticMap (Icc 0 1) P :=
  (not_bounded_of_unbounded_ratio (fullLogisticMap_unbounded_ratio hP)).1

/-- For **every** full-branch interval partition $P$ of $[0, 1]$ for `Dynamics.fullLogisticMap`,
`HasBoundedIterateDistortion Dynamics.fullLogisticMap (Icc 0 1) P` fails near the critical point
$1 / 2$. -/
theorem not_hasBoundedIterateDistortion_fullLogisticMap_of_isFullBranchWith
    {P : IntervalPartition (Icc (0 : ℝ) 1)}
    (hP : IsFullBranchWith Dynamics.fullLogisticMap (Icc 0 1) P) :
    ¬ HasBoundedIterateDistortion Dynamics.fullLogisticMap (Icc 0 1) P :=
  (not_bounded_of_unbounded_ratio (fullLogisticMap_unbounded_ratio hP)).2

/-- `Dynamics.fullLogisticMap` fails `HasBoundedDerivDistortion` on `twoBranchPartition`. -/
theorem not_hasBoundedDerivDistortion_fullLogisticMap :
    ¬ HasBoundedDerivDistortion Dynamics.fullLogisticMap (Icc 0 1) twoBranchPartition :=
  not_hasBoundedDerivDistortion_fullLogisticMap_of_isFullBranchWith
    (isPiecewiseC2FullBranchWith_fullLogisticMap.isPiecewiseC1FullBranchWith
      |>.isPiecewiseContinuousFullBranchWith.isFullBranchWith)

/-- `Dynamics.fullLogisticMap` fails `HasBoundedIterateDistortion` on `twoBranchPartition`. -/
theorem not_hasBoundedIterateDistortion_fullLogisticMap :
    ¬ HasBoundedIterateDistortion Dynamics.fullLogisticMap (Icc 0 1) twoBranchPartition :=
  not_hasBoundedIterateDistortion_fullLogisticMap_of_isFullBranchWith
    (isPiecewiseC2FullBranchWith_fullLogisticMap.isPiecewiseC1FullBranchWith
      |>.isPiecewiseContinuousFullBranchWith.isFullBranchWith)

/-- Canonical three-piece interval partition $\{[0, 1 / 4), [1 / 4, 3 / 4), [3 / 4, 1]\}$ of
$[0, 1]$. -/
noncomputable def threeBranchPartition : IntervalPartition (Icc (0 : ℝ) 1) where
  pieces := {Ico (0 : ℝ) (1 / 4), Ico (1 / 4) (3 / 4), Icc (3 / 4) 1}
  countable := ((countable_singleton _).insert _).insert _
  nonempty w hw := by
    rcases hw with rfl | rfl | rfl <;>
      [exact ⟨0, by norm_num, by norm_num⟩; exact ⟨1 / 4, by norm_num, by norm_num⟩;
       exact ⟨3 / 4, by norm_num, by norm_num⟩]
  ordConnected w hw := by
    rcases hw with rfl | rfl | rfl <;> [exact ordConnected_Ico; exact ordConnected_Ico;
      exact ordConnected_Icc]
  subset w hw := by
    rcases hw with rfl | rfl | rfl
    · exact Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by norm_num))
    · exact Ico_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))
    · exact Icc_subset_Icc (by norm_num) le_rfl
  pairwiseDisjoint := by
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) hne <;> first
      | exact (hne rfl).elim
      | exact disjoint_left.mpr fun _ hx hy ↦ by linarith [hx.1, hx.2, hy.1, hy.2]
  sUnion_eq := by
    rw [sUnion_insert, sUnion_insert, sUnion_singleton,
      Ico_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)]

/-- Definitional unfolding of `threeBranchPartition`. -/
theorem threeBranchPartition_def :
    threeBranchPartition.pieces = {Ico (0 : ℝ) (1 / 4), Ico (1 / 4) (3 / 4), Icc (3 / 4) 1} := by
  rfl

/-- Piece set of `threeBranchPartition`. -/
@[simp, grind =]
theorem threeBranchPartition_pieces :
    threeBranchPartition.pieces = {Ico (0 : ℝ) (1 / 4), Ico (1 / 4) (3 / 4), Icc (3 / 4) 1} := by
  rfl

/-- `threeBranchPartition.pieces` is finite. -/
theorem threeBranchPartition_pieces_finite : threeBranchPartition.pieces.Finite :=
  ((finite_singleton _).insert _).insert _

/-- `threeBranchPartition` has exactly $3$ pieces. -/
theorem threeBranchPartition_pieces_ncard : threeBranchPartition.pieces.ncard = 3 := by
  rw [threeBranchPartition_pieces, ncard_insert_of_notMem _ ((finite_singleton _).insert _),
    ncard_insert_of_notMem _ (finite_singleton _), ncard_singleton]
  · intro h
    have : (1 / 4 : ℝ) ∈ Icc (3 / 4 : ℝ) 1 := (mem_singleton_iff.mp h) ▸ ⟨by norm_num, by norm_num⟩
    norm_num at this
  · rintro (h | h)
    · have : (0 : ℝ) ∈ Ico (1 / 4 : ℝ) (3 / 4) := h ▸ ⟨by norm_num, by norm_num⟩
      norm_num at this
    · have : (0 : ℝ) ∈ Icc (3 / 4 : ℝ) 1 := h ▸ ⟨by norm_num, by norm_num⟩
      norm_num at this

private lemma deriv_cubicMap_factored (x : ℝ) :
    deriv cubicMap x = 48 * (x - 1 / 4) * (x - 3 / 4) := by
  rw [deriv_cubicMap]; ring

/-- `cubicMap` is strictly increasing on $[0, 1 / 4]$. -/
theorem strictMonoOn_cubicMap_left : StrictMonoOn cubicMap (Icc 0 (1 / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 4)) continuous_cubicMap.continuousOn ?_
  intro x hx; rw [interior_Icc] at hx; rw [deriv_cubicMap_factored]
  have h1 : x - 1 / 4 < 0 := by linarith [hx.2]
  have h2 : x - 3 / 4 < 0 := by linarith [hx.2]
  nlinarith

/-- `cubicMap` is strictly decreasing on $[1 / 4, 3 / 4]$. -/
theorem strictAntiOn_cubicMap_mid : StrictAntiOn cubicMap (Icc (1 / 4) (3 / 4)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 4) (3 / 4)) continuous_cubicMap.continuousOn ?_
  intro x hx; rw [interior_Icc] at hx; rw [deriv_cubicMap_factored]
  have h1 : 0 < x - 1 / 4 := by linarith [hx.1]
  have h2 : x - 3 / 4 < 0 := by linarith [hx.2]
  nlinarith

/-- `cubicMap` is strictly increasing on $[3 / 4, 1]$. -/
theorem strictMonoOn_cubicMap_right : StrictMonoOn cubicMap (Icc (3 / 4) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (3 / 4) 1) continuous_cubicMap.continuousOn ?_
  intro x hx; rw [interior_Icc] at hx; rw [deriv_cubicMap_factored]
  have h1 : 0 < x - 1 / 4 := by linarith [hx.1]
  have h2 : 0 < x - 3 / 4 := by linarith [hx.1]
  nlinarith

private lemma contDiff_cubicMap : ContDiff ℝ 2 cubicMap := by
  rw [show cubicMap = fun x : ℝ ↦ 16 * x ^ 3 - 24 * x ^ 2 + 9 * x from funext cubicMap_apply]
  exact (((contDiff_const.mul (contDiff_id.pow 3)).sub
    (contDiff_const.mul (contDiff_id.pow 2))).add (contDiff_const.mul contDiff_id))

/-- `cubicMap` is piecewise $C^2$ full-branch on $[0, 1]$ with respect to
`threeBranchPartition`. -/
theorem isPiecewiseC2FullBranchWith_cubicMap :
    IsPiecewiseC2FullBranchWith cubicMap (Icc 0 1) threeBranchPartition := by
  rw [isPiecewiseC2FullBranchWith_iff]
  intro w hw
  rw [threeBranchPartition_pieces, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · rw [interior_Ico, interior_Icc]
    refine isDiffeomorphOn_two_of_isHomeomorphOn isOpen_Ioo isOpen_Ioo
      (isHomeomorphOn_of_strictMonoOn_Icc (by norm_num) continuous_cubicMap.continuousOn
        strictMonoOn_cubicMap_left cubicMap_zero cubicMap_quarter)
      contDiff_cubicMap.contDiffOn fun x hx ↦ by
        rw [deriv_cubicMap_factored]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith [hx.2])) (by linarith [hx.2])
  · rw [interior_Ico, interior_Icc]
    refine isDiffeomorphOn_two_of_isHomeomorphOn isOpen_Ioo isOpen_Ioo
      (isHomeomorphOn_of_strictAntiOn_Icc (by norm_num) continuous_cubicMap.continuousOn
        strictAntiOn_cubicMap_mid cubicMap_quarter cubicMap_three_quarters)
      contDiff_cubicMap.contDiffOn fun x hx ↦ by
        rw [deriv_cubicMap_factored]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith [hx.1])) (by linarith [hx.2])
  · rw [interior_Icc, interior_Icc]
    refine isDiffeomorphOn_two_of_isHomeomorphOn isOpen_Ioo isOpen_Ioo
      (isHomeomorphOn_of_strictMonoOn_Icc (by norm_num) continuous_cubicMap.continuousOn
        strictMonoOn_cubicMap_right cubicMap_three_quarters cubicMap_one)
      contDiff_cubicMap.contDiffOn fun x hx ↦ by
        rw [deriv_cubicMap_factored]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith [hx.1])) (by linarith [hx.1])

/-- `cubicMap` is piecewise continuous full-branch on $[0, 1]$ with respect to
`threeBranchPartition`. -/
theorem isPiecewiseContinuousFullBranchWith_cubicMap :
    IsPiecewiseContinuousFullBranchWith cubicMap (Icc 0 1) threeBranchPartition :=
  isPiecewiseC2FullBranchWith_cubicMap.isPiecewiseC1FullBranchWith
    |>.isPiecewiseContinuousFullBranchWith

/-- `cubicMap` has $3$ full branches on $[0, 1]$. -/
theorem hasFullBranchCount_cubicMap : HasFullBranchCount cubicMap (Icc 0 1) 3 :=
  hasFullBranchCount_iff.mpr ⟨threeBranchPartition, threeBranchPartition_pieces_finite,
    threeBranchPartition_pieces_ncard,
    isPiecewiseContinuousFullBranchWith_cubicMap.isFullBranchWith⟩

private lemma cubicMap_unbounded_ratio {P : IntervalPartition (Icc (0 : ℝ) 1)}
    (hP : IsFullBranchWith cubicMap (Icc 0 1) P) (C : ℝ) :
    ∃ w ∈ P.pieces, ∃ x ∈ interior w, ∃ y ∈ interior w,
      C < Real.log |deriv cubicMap x / deriv cubicMap y| := by
  obtain ⟨w, hw, hw_mem⟩ := mem_sUnion.mp (P.sUnion_eq ▸ (by norm_num : (1 / 4 : ℝ) ∈ Icc 0 1))
  have hbij := (isFullBranchWith_iff.mp hP) w hw
  obtain ⟨x₀, hx₀, hfx₀⟩ := hbij.surjOn (by rw [interior_Icc]; norm_num : (1 / 2 : ℝ) ∈ _)
  have hq_not_int : (1 / 4 : ℝ) ∉ interior w := fun hmem ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (1 / 4) hmem
    let t : ℝ := min (ε / 2) (1 / 8)
    have ht0 : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht_lt : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have ht_le : t ≤ 1 / 8 := min_le_right _ _
    have hL0 : cubicMap (1 / 4 - t) < cubicMap (1 / 4) :=
      strictMonoOn_cubicMap_left ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
    have hR0 : cubicMap (1 / 4 + t) < cubicMap (1 / 4) :=
      strictAntiOn_cubicMap_mid ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hL : cubicMap (1 / 4 - t) < 1 := by linarith [cubicMap_quarter]
    have hR : cubicMap (1 / 4 + t) < 1 := by linarith [cubicMap_quarter]
    let v : ℝ := (max (cubicMap (1 / 4 - t)) (cubicMap (1 / 4 + t)) + 1) / 2
    have hvL : v ∈ Ioo (cubicMap (1 / 4 - t)) (cubicMap (1 / 4)) := by
      have h1 : cubicMap (1 / 4 - t) < v := by
        dsimp [v]
        linarith [le_max_left (cubicMap (1 / 4 - t)) (cubicMap (1 / 4 + t)), max_lt hL hR]
      have h2 : v < 1 := by dsimp [v]; linarith [max_lt hL hR]
      exact ⟨h1, by linarith [cubicMap_quarter]⟩
    have hvR : v ∈ Ioo (cubicMap (1 / 4 + t)) (cubicMap (1 / 4)) := by
      have h1 : cubicMap (1 / 4 + t) < v := by
        dsimp [v]
        linarith [le_max_right (cubicMap (1 / 4 - t)) (cubicMap (1 / 4 + t)), max_lt hL hR]
      have h2 : v < 1 := by dsimp [v]; linarith [max_lt hL hR]
      exact ⟨h1, by linarith [cubicMap_quarter]⟩
    obtain ⟨u₁, hu₁, hfu₁⟩ := intermediate_value_Ioo (by linarith : 1 / 4 - t ≤ 1 / 4)
      continuous_cubicMap.continuousOn hvL
    obtain ⟨u₂, hu₂, hfu₂⟩ := intermediate_value_Ioo' (by linarith : 1 / 4 ≤ 1 / 4 + t)
      continuous_cubicMap.continuousOn hvR
    have hu₁_int : u₁ ∈ interior w := hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩))
    have hu₂_int : u₂ ∈ interior w := hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu₂.1], by linarith [hu₂.2]⟩))
    linarith [hbij.injOn hu₁_int hu₂_int (hfu₁.trans hfu₂.symm), hu₁.2, hu₂.1]
  have hx₀_ne1 : x₀ ≠ 1 / 4 := fun h ↦ by rw [h, cubicMap_quarter] at hfx₀; norm_num at hfx₀
  have hx₀_ne3 : x₀ ≠ 3 / 4 := fun h ↦ by
    rw [h, cubicMap_three_quarters] at hfx₀; norm_num at hfx₀
  have hd_x₀_ne : deriv cubicMap x₀ ≠ 0 := by
    rw [deriv_cubicMap_factored]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx₀_ne1))
      (sub_ne_zero.mpr hx₀_ne3)
  obtain ⟨x, hx, y, hy, hlt⟩ := unbounded_ratio_of_deriv_vanish_at_bdry hw hw_mem hq_not_int hx₀
    hd_x₀_ne (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (0 : ℝ) < 36) (C := C)
    fun y hy_ne hy_18 ↦ by
      rw [abs_le] at hy_18
      rw [deriv_cubicMap_factored, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48)]
      have hy3_le : |y - 3 / 4| ≤ 3 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hy_ne)) (by linarith), ?_⟩
      calc 48 * |y - 1 / 4| * |y - 3 / 4| ≤ 48 * |y - 1 / 4| * (3 / 4) := by
            nlinarith [abs_nonneg (y - 1 / 4)]
        _ = 36 * |y - 1 / 4| := by ring
  exact ⟨w, hw, x, hx, y, hy, hlt⟩

/-- For **every** full-branch interval partition $P$ of $[0, 1]$ for `cubicMap`,
`HasBoundedDerivDistortion cubicMap (Icc 0 1) P` fails near the critical point $1 / 4$. -/
theorem not_hasBoundedDerivDistortion_cubicMap_of_isFullBranchWith
    {P : IntervalPartition (Icc (0 : ℝ) 1)} (hP : IsFullBranchWith cubicMap (Icc 0 1) P) :
    ¬ HasBoundedDerivDistortion cubicMap (Icc 0 1) P :=
  (not_bounded_of_unbounded_ratio (cubicMap_unbounded_ratio hP)).1

/-- For **every** full-branch interval partition $P$ of $[0, 1]$ for `cubicMap`,
`HasBoundedIterateDistortion cubicMap (Icc 0 1) P` fails near the critical point $1 / 4$. -/
theorem not_hasBoundedIterateDistortion_cubicMap_of_isFullBranchWith
    {P : IntervalPartition (Icc (0 : ℝ) 1)} (hP : IsFullBranchWith cubicMap (Icc 0 1) P) :
    ¬ HasBoundedIterateDistortion cubicMap (Icc 0 1) P :=
  (not_bounded_of_unbounded_ratio (cubicMap_unbounded_ratio hP)).2

/-- `cubicMap` fails `HasBoundedDerivDistortion` on `threeBranchPartition`. -/
theorem not_hasBoundedDerivDistortion_cubicMap :
    ¬ HasBoundedDerivDistortion cubicMap (Icc 0 1) threeBranchPartition :=
  not_hasBoundedDerivDistortion_cubicMap_of_isFullBranchWith
    isPiecewiseContinuousFullBranchWith_cubicMap.isFullBranchWith

/-- `cubicMap` fails `HasBoundedIterateDistortion` on `threeBranchPartition`. -/
theorem not_hasBoundedIterateDistortion_cubicMap :
    ¬ HasBoundedIterateDistortion cubicMap (Icc 0 1) threeBranchPartition :=
  not_hasBoundedIterateDistortion_cubicMap_of_isFullBranchWith
    isPiecewiseContinuousFullBranchWith_cubicMap.isFullBranchWith

end ExamplesAndDistortion

/-! ### 3. Mirror symmetry, branch-count uniqueness, and branch doubling -/

section MirrorSymmetryAndBranchDoubling

/-- Mirror symmetry preserves `IsFullBranchWith` on $[0, 1]$. -/
theorem isFullBranchWith_of_isMirrorSymmetric {f g : ℝ → ℝ}
    {P : IntervalPartition (Icc (0 : ℝ) 1)}
    (hfg : IsMirrorSymmetric f g (Icc 0 1)) (hf : IsFullBranchWith f (Icc 0 1) P) :
    IsFullBranchWith g (Icc 0 1) P := by
  rw [isFullBranchWith_iff] at hf ⊢
  intro w hw
  have hbij := hf w hw
  have hgw : ∀ x ∈ interior w, g x = 1 - f x := fun x hx ↦
    (isMirrorSymmetric_iff.mp hfg) x (P.subset w hw (interior_subset hx))
  rw [interior_Icc] at hbij ⊢
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hgw x hx]; exact ⟨by linarith [(hbij.mapsTo hx).2], by linarith [(hbij.mapsTo hx).1]⟩
  · rw [hgw x hx, hgw y hy] at hxy; exact hbij.injOn hx hy (by linarith)
  · obtain ⟨x, hx, hfx⟩ := hbij.surjOn (show 1 - y ∈ Ioo (0 : ℝ) 1 from
      ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    exact ⟨x, hx, by rw [hgw x hx, hfx]; ring⟩

/-- Mirror symmetry preserves `IsPiecewiseContinuousFullBranchWith` on $[0, 1]$. -/
theorem isPiecewiseContinuousFullBranchWith_of_isMirrorSymmetric {f g : ℝ → ℝ}
    {P : IntervalPartition (Icc (0 : ℝ) 1)} (hfg : IsMirrorSymmetric f g (Icc 0 1))
    (hf : IsPiecewiseContinuousFullBranchWith f (Icc 0 1) P) :
    IsPiecewiseContinuousFullBranchWith g (Icc 0 1) P := by
  rw [isPiecewiseContinuousFullBranchWith_iff] at hf ⊢
  intro w hw
  obtain ⟨e, he⟩ := isHomeomorphOn_iff.mp (hf w hw)
  rw [isHomeomorphOn_iff]
  have mem_int : ∀ y : ↥(interior (Icc (0 : ℝ) 1)), 1 - y.1 ∈ interior (Icc (0 : ℝ) 1) := by
    rintro ⟨y, hy⟩
    dsimp only
    rw [interior_Icc] at hy ⊢
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  let ref : ↥(interior (Icc (0 : ℝ) 1)) ≃ₜ ↥(interior (Icc (0 : ℝ) 1)) :=
    { toFun := fun y ↦ ⟨1 - y.1, mem_int y⟩
      invFun := fun y ↦ ⟨1 - y.1, mem_int y⟩
      left_inv := fun y ↦ Subtype.ext (by ring)
      right_inv := fun y ↦ Subtype.ext (by ring)
      continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _ }
  refine ⟨e.trans ref, fun x ↦ ?_⟩
  change 1 - (e x : ℝ) = g x.1
  rw [he x, (isMirrorSymmetric_iff.mp hfg) x.1 (P.subset w hw (interior_subset x.2))]

/-- Under mirror symmetry $g = 1 - f$ on $[0, 1]$, `g` has the same full branch count $k$ as
`f`. -/
theorem hasFullBranchCount_mirrorMap {f g : ℝ → ℝ} {k : ℕ}
    (hfg : IsMirrorSymmetric f g (Icc 0 1)) (hf : HasFullBranchCount f (Icc 0 1) k) :
    HasFullBranchCount g (Icc 0 1) k := by
  obtain ⟨P, hP_fin, hP_card, hP⟩ := hasFullBranchCount_iff.mp hf
  exact hasFullBranchCount_iff.mpr
    ⟨P, hP_fin, hP_card, isFullBranchWith_of_isMirrorSymmetric hfg hP⟩

private lemma interior_eq_Ioo_sInf_sSup {w : Set ℝ} (hne : w.Nonempty) (hord : w.OrdConnected)
    (hbddL : BddBelow w) (hbddU : BddAbove w) : interior w = Ioo (sInf w) (sSup w) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hxL : x - ε / 2 ∈ w := interior_subset (hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)))
    have hxU : x + ε / 2 ∈ w := interior_subset (hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)))
    exact ⟨(csInf_le hbddL hxL).trans_lt (by linarith),
      (by linarith : x < x + ε / 2).trans_le (le_csSup hbddU hxU)⟩
  · obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup hne hx.2
    exact interior_maximal (Ioo_subset_Icc_self.trans (hord.out hu hv)) isOpen_Ioo ⟨hux, hxv⟩

private lemma endpoints_eq_zero_one_of_strictMonoOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg_maps : MapsTo g (Icc a b) (Icc 0 1)) (hmono : StrictMonoOn g (Icc a b))
    (hsurj : SurjOn g (Ioo a b) (Ioo 0 1)) : g a = 0 ∧ g b = 1 := by
  refine ⟨le_antisymm ?_ (hg_maps (left_mem_Icc.mpr hab.le)).1,
    le_antisymm (hg_maps (right_mem_Icc.mpr hab.le)).2 ?_⟩
  · by_contra! hpos
    let y : ℝ := min (g a / 2) (1 / 2)
    obtain ⟨x, hx, hgx⟩ := hsurj (show y ∈ Ioo (0 : ℝ) 1 from
      ⟨lt_min (half_pos hpos) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩)
    have hlt := hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1
    linarith [min_le_left (g a / 2) (1 / 2), hgx]
  · by_contra! hlt1
    let y : ℝ := max ((g b + 1) / 2) (1 / 2)
    obtain ⟨x, hx, hgx⟩ := hsurj (show y ∈ Ioo (0 : ℝ) 1 from
      ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _),
        max_lt (by linarith) (by norm_num)⟩)
    have hlt := hmono (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2
    linarith [le_max_left ((g b + 1) / 2) (1 / 2), hgx]

private lemma strictMonoOn_Icc_of_strictMonoOn_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmono : StrictMonoOn f (Ioo a b)) (hf_cont : ContinuousOn f (Icc a b)) :
    StrictMonoOn f (Icc a b) := by
  have hlt_a : ∀ {y : ℝ}, y ∈ Ioo a b → f a < f y := fun {y} hy ↦ by
    let m : ℝ := (a + y) / 2
    have ham : a < m := by dsimp only [m]; linarith [hy.1]
    have hmy : m < y := by dsimp only [m]; linarith [hy.1]
    have hmb : m < b := hmy.trans hy.2
    have hne : (𝓝[Ioo a m] a).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ham.ne]
      exact left_mem_Icc.mpr ham.le
    have hfa_le : f a ≤ f m := le_of_tendsto
      ((hf_cont a (left_mem_Icc.mpr hab.le)).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hmb.le)))
      (eventually_nhdsWithin_of_forall fun t ht ↦
        (hmono ⟨ht.1, ht.2.trans hmb⟩ ⟨ham, hmb⟩ ht.2).le)
    exact hfa_le.trans_lt (hmono ⟨ham, hmb⟩ hy hmy)
  have hlt_b : ∀ {x : ℝ}, x ∈ Ioo a b → f x < f b := fun {x} hx ↦ by
    let m : ℝ := (x + b) / 2
    have hxm : x < m := by dsimp only [m]; linarith [hx.2]
    have hmb : m < b := by dsimp only [m]; linarith [hx.2]
    have ham : a < m := hx.1.trans hxm
    have hne : (𝓝[Ioo m b] b).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hmb.ne]
      exact right_mem_Icc.mpr hmb.le
    have hfm_le : f m ≤ f b := ge_of_tendsto
      ((hf_cont b (right_mem_Icc.mpr hab.le)).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ham.le)))
      (eventually_nhdsWithin_of_forall fun t ht ↦
        (hmono ⟨ham, hmb⟩ ⟨ham.trans ht.1, ht.2⟩ ht.1).le)
    exact (hmono hx ⟨ham, hmb⟩ hxm).trans_le hfm_le
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with hax | hax
  · rcases eq_or_lt_of_le hy.2 with hyb | hyb
    · let m : ℝ := (a + b) / 2
      have hm : m ∈ Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
      rw [← hax, hyb]
      exact (hlt_a hm).trans (hlt_b hm)
    · rw [← hax]
      exact hlt_a ⟨hax ▸ hxy, hyb⟩
  · rcases eq_or_lt_of_le hy.2 with hyb | hyb
    · rw [hyb]
      exact hlt_b ⟨hax, hyb ▸ hxy⟩
    · exact hmono ⟨hax, hxy.trans hyb⟩ ⟨hax.trans hxy, hyb⟩ hxy

private lemma strictAntiOn_Icc_of_strictAntiOn_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hanti : StrictAntiOn f (Ioo a b)) (hf_cont : ContinuousOn f (Icc a b)) :
    StrictAntiOn f (Icc a b) := by
  have hmono : StrictMonoOn (fun t ↦ -f t) (Icc a b) :=
    strictMonoOn_Icc_of_strictMonoOn_Ioo hab
      (fun _ hx _ hy hlt ↦ neg_lt_neg (hanti hx hy hlt)) hf_cont.neg
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp (hmono hx hy hxy)

private lemma piece_endpoints_and_monotonicity {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {P : IntervalPartition (Icc (0 : ℝ) 1)} (hP : IsFullBranchWith f (Icc 0 1) P)
    {w : Set ℝ} (hw : w ∈ P.pieces) :
    0 ≤ sInf w ∧ sInf w < sSup w ∧ sSup w ≤ 1 ∧ interior w = Ioo (sInf w) (sSup w) ∧
      w ⊆ Icc (sInf w) (sSup w) ∧
      ((StrictMonoOn f (Icc (sInf w) (sSup w)) ∧ f (sInf w) = 0 ∧ f (sSup w) = 1) ∨
       (StrictAntiOn f (Icc (sInf w) (sSup w)) ∧ f (sInf w) = 1 ∧ f (sSup w) = 0)) := by
  let a : ℝ := sInf w
  let b : ℝ := sSup w
  have hne : w.Nonempty := P.nonempty w hw
  have hsub : w ⊆ Icc 0 1 := P.subset w hw
  have hbddL : BddBelow w := ⟨0, fun _ hx ↦ (hsub hx).1⟩
  have hbddU : BddAbove w := ⟨1, fun _ hx ↦ (hsub hx).2⟩
  have ha0 : 0 ≤ a := le_csInf hne fun _ hx ↦ (hsub hx).1
  have hb1 : b ≤ 1 := csSup_le hne fun _ hx ↦ (hsub hx).2
  have hint : interior w = Ioo a b :=
    interior_eq_Ioo_sInf_sSup hne (P.ordConnected w hw) hbddL hbddU
  have hbij := (isFullBranchWith_iff.mp hP) w hw
  obtain ⟨x₀, hx₀, _⟩ := hbij.surjOn (by rw [interior_Icc]; norm_num : (1 / 2 : ℝ) ∈ _)
  have hab : a < b := (hint ▸ hx₀).1.trans (hint ▸ hx₀).2
  have hw_sub : w ⊆ Icc a b := fun _ hx ↦ ⟨csInf_le hbddL hx, le_csSup hbddU hx⟩
  have hIcc_sub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha0 hb1
  have hf_cont_ab : ContinuousOn f (Icc a b) := hf_cont.mono hIcc_sub
  rw [hint, interior_Icc] at hbij
  refine ⟨ha0, hab, hb1, hint, hw_sub, ?_⟩
  rcases (hf_cont_ab.mono Ioo_subset_Icc_self).strictMonoOn_of_injOn_Ioo hab hbij.injOn with
      hmono_oo | hanti_oo
  · have hmono : StrictMonoOn f (Icc a b) :=
      strictMonoOn_Icc_of_strictMonoOn_Ioo hab hmono_oo hf_cont_ab
    obtain ⟨hfa, hfb⟩ := endpoints_eq_zero_one_of_strictMonoOn hab (hf_maps.mono_left hIcc_sub)
      hmono hbij.surjOn
    exact Or.inl ⟨hmono, hfa, hfb⟩
  · have hanti : StrictAntiOn f (Icc a b) :=
      strictAntiOn_Icc_of_strictAntiOn_Ioo hab hanti_oo hf_cont_ab
    have hsurj_neg : SurjOn (fun x ↦ 1 - f x) (Ioo a b) (Ioo 0 1) := fun y hy ↦
      let ⟨x, hx, hfx⟩ := hbij.surjOn (show 1 - y ∈ Ioo (0 : ℝ) 1 from
        ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      ⟨x, hx, by linarith⟩
    have hmaps_neg : MapsTo (fun x ↦ 1 - f x) (Icc a b) (Icc 0 1) := fun x hx ↦
      ⟨by linarith [(hf_maps (hIcc_sub hx)).2], by linarith [(hf_maps (hIcc_sub hx)).1]⟩
    obtain ⟨hga, hgb⟩ := endpoints_eq_zero_one_of_strictMonoOn hab hmaps_neg
      (fun _ hx _ hy hxy ↦ sub_lt_sub_left (hanti hx hy hxy) 1) hsurj_neg
    exact Or.inr ⟨hanti, by linarith, by linarith⟩

/-- Every continuous full-branch self-map of $[0, 1]$ is automatically piecewise continuous
full-branch (homeomorphic on each piece interior). -/
theorem isPiecewiseContinuousFullBranchWith_of_isFullBranchWith {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {P : IntervalPartition (Icc (0 : ℝ) 1)} (hP : IsFullBranchWith f (Icc 0 1) P) :
    IsPiecewiseContinuousFullBranchWith f (Icc 0 1) P := by
  rw [isPiecewiseContinuousFullBranchWith_iff]
  intro w hw
  obtain ⟨ha0, hab, hb1, hint, _, hmon⟩ := piece_endpoints_and_monotonicity hf_cont hf_maps hP hw
  rw [hint, interior_Icc]
  have hf_ab : ContinuousOn f (Icc (sInf w) (sSup w)) := hf_cont.mono (Icc_subset_Icc ha0 hb1)
  rcases hmon with ⟨hmono, hfa, hfb⟩ | ⟨hanti, hfa, hfb⟩
  · exact isHomeomorphOn_of_strictMonoOn_Icc hab hf_ab hmono hfa hfb
  · exact isHomeomorphOn_of_strictAntiOn_Icc hab hf_ab hanti hfa hfb

private lemma existsUnique_half_mem_piece {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) {P : IntervalPartition (Icc (0 : ℝ) 1)}
    (hP : IsFullBranchWith f (Icc 0 1) P) {w : Set ℝ} (hw : w ∈ P.pieces) :
    ∃! c : ℝ, c ∈ w ∧ f c = 1 / 2 := by
  obtain ⟨_, _, _, hint, hw_sub, hmon⟩ := piece_endpoints_and_monotonicity hf_cont hf_maps hP hw
  have hbij := (isFullBranchWith_iff.mp hP) w hw
  obtain ⟨c, hc_int, hfc⟩ := hbij.surjOn (by rw [interior_Icc]; norm_num : (1 / 2 : ℝ) ∈ _)
  refine ⟨c, ⟨interior_subset hc_int, hfc⟩, fun x ⟨hxw, hfx⟩ ↦ ?_⟩
  have hne_end : x ≠ sInf w ∧ x ≠ sSup w := by
    rcases hmon with ⟨_, hfa, hfb⟩ | ⟨_, hfa, hfb⟩ <;>
      exact ⟨fun h ↦ by rw [h, hfa] at hfx; norm_num at hfx,
        fun h ↦ by rw [h, hfb] at hfx; norm_num at hfx⟩
  exact hbij.injOn (hint ▸ ⟨lt_of_le_of_ne (hw_sub hxw).1 hne_end.1.symm,
    lt_of_le_of_ne (hw_sub hxw).2 hne_end.2⟩) hc_int (hfx.trans hfc.symm)

/-- For any continuous full-branch map $f : [0, 1] \to [0, 1]$ and any full-branch partition $P$,
the number of pieces equals the cardinality of the preimage $f^{-1}(1 / 2) \cap [0, 1]$. -/
theorem hasFullBranchCount_eq_ncard_halfPreimage {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {P : IntervalPartition (Icc (0 : ℝ) 1)} (hP : IsFullBranchWith f (Icc 0 1) P) :
    P.pieces.ncard = ((f ⁻¹' {1 / 2}) ∩ Icc 0 1).ncard := by
  classical
  have hex_c : ∀ w ∈ P.pieces, ∃ c ∈ interior w, f c = 1 / 2 := fun w hw ↦
    (isFullBranchWith_iff.mp hP w hw).surjOn (by rw [interior_Icc]; norm_num)
  let toHalf : ↥P.pieces → ↥((f ⁻¹' {1 / 2}) ∩ Icc 0 1) := fun w ↦
    ⟨Classical.choose (hex_c w.1 w.2), ⟨(Classical.choose_spec (hex_c w.1 w.2)).2,
      P.subset w.1 w.2 (interior_subset (Classical.choose_spec (hex_c w.1 w.2)).1)⟩⟩
  have hex_w : ∀ x ∈ (f ⁻¹' {1 / 2}) ∩ Icc 0 1, ∃ w ∈ P.pieces, x ∈ w := fun x hx ↦
    mem_sUnion.mp (P.sUnion_eq.symm ▸ hx.2)
  let toPiece : ↥((f ⁻¹' {1 / 2}) ∩ Icc 0 1) → ↥P.pieces := fun x ↦
    ⟨Classical.choose (hex_w x.1 x.2), (Classical.choose_spec (hex_w x.1 x.2)).1⟩
  have hleft : LeftInverse toPiece toHalf := fun w ↦ Subtype.ext <| by_contra fun hne ↦
    disjoint_left.mp (P.pairwiseDisjoint (toPiece (toHalf w)).2 w.2 hne)
      (Classical.choose_spec (hex_w (toHalf w).1 (toHalf w).2)).2
      (interior_subset (Classical.choose_spec (hex_c w.1 w.2)).1)
  have hright : RightInverse toPiece toHalf := fun x ↦ Subtype.ext <|
    (existsUnique_half_mem_piece hf_cont hf_maps hP (toPiece x).2).unique
      ⟨interior_subset (Classical.choose_spec (hex_c (toPiece x).1 (toPiece x).2)).1,
        (Classical.choose_spec (hex_c (toPiece x).1 (toPiece x).2)).2⟩
      ⟨(Classical.choose_spec (hex_w x.1 x.2)).2, x.2.1⟩
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr ⟨toHalf, toPiece, hleft, hright⟩

/-- The full branch count of a continuous self-map of $[0, 1]$ is uniquely determined. -/
theorem hasFullBranchCount_unique {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) {k₁ k₂ : ℕ}
    (hk₁ : HasFullBranchCount f (Icc 0 1) k₁) (hk₂ : HasFullBranchCount f (Icc 0 1) k₂) :
    k₁ = k₂ := by
  obtain ⟨P₁, _, hcard₁, hP₁⟩ := hasFullBranchCount_iff.mp hk₁
  obtain ⟨P₂, _, hcard₂, hP₂⟩ := hasFullBranchCount_iff.mp hk₂
  rw [← hcard₁, hasFullBranchCount_eq_ncard_halfPreimage hf_cont hf_maps hP₁,
    ← hasFullBranchCount_eq_ncard_halfPreimage hf_cont hf_maps hP₂, hcard₂]

private lemma mapXor_halves_of_strictMono {φ H : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hH_cont : ContinuousOn H (Icc a b)) (hH_eq : ∀ x ∈ Icc a b, H x = 2 * |φ x - 1 / 2|)
    (hmono : StrictMonoOn φ (Icc a b)) (hφa : φ a = 0) (hφc : φ c = 1 / 2) (hφb : φ b = 1) :
    IsHomeomorphOn H (Ioo a c) (Ioo 0 1) ∧ IsHomeomorphOn H (Ioo c b) (Ioo 0 1) := by
  have hc_mem : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
  refine ⟨isHomeomorphOn_of_strictAntiOn_Icc hac (hH_cont.mono (Icc_subset_Icc_right hcb.le))
      (fun x hx y hy hxy ↦ ?_)
      (by rw [hH_eq a (left_mem_Icc.mpr (hac.le.trans hcb.le)), hφa]; norm_num)
      (by rw [hH_eq c hc_mem, hφc]; norm_num),
    isHomeomorphOn_of_strictMonoOn_Icc hcb (hH_cont.mono (Icc_subset_Icc_left hac.le))
      (fun x hx y hy hxy ↦ ?_) (by rw [hH_eq c hc_mem, hφc]; norm_num)
      (by rw [hH_eq b (right_mem_Icc.mpr (hac.le.trans hcb.le)), hφb]; norm_num)⟩
  · have hfx : φ x < 1 / 2 :=
      hφc ▸ hmono (Icc_subset_Icc_right hcb.le hx) hc_mem (hxy.trans_le hy.2)
    have hfy : φ y ≤ 1 / 2 :=
      hφc ▸ hmono.monotoneOn (Icc_subset_Icc_right hcb.le hy) hc_mem hy.2
    rw [hH_eq x (Icc_subset_Icc_right hcb.le hx), hH_eq y (Icc_subset_Icc_right hcb.le hy),
      abs_of_neg (sub_neg.mpr hfx), abs_of_nonpos (sub_nonpos.mpr hfy)]
    linarith [hmono (Icc_subset_Icc_right hcb.le hx) (Icc_subset_Icc_right hcb.le hy) hxy]
  · have hfx : 1 / 2 ≤ φ x := hφc ▸ hmono.monotoneOn hc_mem (Icc_subset_Icc_left hac.le hx) hx.1
    have hfy : 1 / 2 < φ y := hφc ▸ hmono hc_mem (Icc_subset_Icc_left hac.le hy) (hx.1.trans_lt hxy)
    rw [hH_eq x (Icc_subset_Icc_left hac.le hx), hH_eq y (Icc_subset_Icc_left hac.le hy),
      abs_of_nonneg (sub_nonneg.mpr hfx), abs_of_pos (sub_pos.mpr hfy)]
    linarith [hmono (Icc_subset_Icc_left hac.le hx) (Icc_subset_Icc_left hac.le hy) hxy]

private lemma mapXor_piece_halves {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hfg : IsMirrorSymmetric f g (Icc 0 1))
    {P : IntervalPartition (Icc (0 : ℝ) 1)} (hP : IsFullBranchWith f (Icc 0 1) P)
    {w : Set ℝ} (hw : w ∈ P.pieces) {c : ℝ} (hc_int : c ∈ interior w) (hfc : f c = 1 / 2) :
    (w ∩ Iic c).Nonempty ∧ (w ∩ Ioi c).Nonempty ∧
      IsHomeomorphOn (mapXor f g) (interior (w ∩ Iic c)) (interior (Icc 0 1)) ∧
      IsHomeomorphOn (mapXor f g) (interior (w ∩ Ioi c)) (interior (Icc 0 1)) := by
  obtain ⟨ha0, hab, hb1, hint, _, hmon⟩ := piece_endpoints_and_monotonicity hf_cont hf_maps hP hw
  have hc_oo : c ∈ Ioo (sInf w) (sSup w) := hint ▸ hc_int
  have hneL : (w ∩ Iic c).Nonempty := ⟨c, interior_subset hc_int, le_rfl⟩
  have hmR : (c + sSup w) / 2 ∈ interior w := by
    rw [hint]; exact ⟨by linarith [hc_oo.1, hc_oo.2], by linarith [hc_oo.2]⟩
  have hneR : (w ∩ Ioi c).Nonempty :=
    ⟨(c + sSup w) / 2, interior_subset hmR, Set.mem_Ioi.mpr (by linarith [hc_oo.2])⟩
  have hintL : interior (w ∩ Iic c) = Ioo (sInf w) c := by
    rw [interior_inter, hint, interior_Iic]
    exact Set.ext fun x ↦ ⟨fun ⟨hx, h⟩ ↦ ⟨hx.1, h⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hc_oo.2⟩, h2⟩⟩
  have hintR : interior (w ∩ Ioi c) = Ioo c (sSup w) := by
    rw [interior_inter, hint, interior_Ioi]
    exact Set.ext fun x ↦ ⟨fun ⟨hx, h⟩ ↦ ⟨h, hx.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hc_oo.1.trans h1, h2⟩, h1⟩⟩
  have hfg_cont : ContinuousOn (mapXor f g) (Icc (sInf w) (sSup w)) :=
    (continuousOn_mapXor hf_cont ((continuousOn_const.sub hf_cont).congr fun x hx ↦
      (isMirrorSymmetric_iff.mp hfg) x hx)).mono (Icc_subset_Icc ha0 hb1)
  have hxor : ∀ x ∈ Icc (sInf w) (sSup w), mapXor f g x = 2 * |f x - 1 / 2| := fun x hx ↦
    mapXor_eq_of_isMirrorSymmetric hfg x (Icc_subset_Icc ha0 hb1 hx)
  rw [hintL, hintR, interior_Icc]
  rcases hmon with ⟨hmono, hfa, hfb⟩ | ⟨hanti, hfa, hfb⟩
  · have hpair := mapXor_halves_of_strictMono hc_oo.1 hc_oo.2 hfg_cont hxor hmono hfa hfc hfb
    exact ⟨hneL, hneR, hpair.1, hpair.2⟩
  · have hmono' : StrictMonoOn (fun x ↦ 1 - f x) (Icc (sInf w) (sSup w)) :=
      fun _ hx _ hy hxy ↦ sub_lt_sub_left (hanti hx hy hxy) 1
    have hxor' : ∀ x ∈ Icc (sInf w) (sSup w), mapXor f g x = 2 * |(1 - f x) - 1 / 2| :=
      fun x hx ↦ by
        rw [hxor x hx, show (1 - f x) - 1 / 2 = -(f x - 1 / 2) by ring, abs_neg]
    have hpair := mapXor_halves_of_strictMono hc_oo.1 hc_oo.2 hfg_cont hxor' hmono'
      (by linarith) (by linarith) (by linarith)
    exact ⟨hneL, hneR, hpair.1, hpair.2⟩

private lemma exists_doubled_partition_of_isFullBranchWith {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hfg : IsMirrorSymmetric f g (Icc 0 1)) {P : IntervalPartition (Icc (0 : ℝ) 1)}
    (hP_fin : P.pieces.Finite) (hP : IsFullBranchWith f (Icc 0 1) P) :
    ∃ Q : IntervalPartition (Icc (0 : ℝ) 1),
      Q.pieces.Finite ∧ Q.pieces.ncard = 2 * P.pieces.ncard ∧
        IsPiecewiseContinuousFullBranchWith (mapXor f g) (Icc 0 1) Q := by
  classical
  have hex_c : ∀ w, ∃ c : ℝ, w ∈ P.pieces → c ∈ interior w ∧ f c = 1 / 2 := fun w ↦ by
    by_cases hw : w ∈ P.pieces
    · obtain ⟨c, hc, hfc⟩ := (isFullBranchWith_iff.mp hP w hw).surjOn
        (show (1 / 2 : ℝ) ∈ interior (Icc (0 : ℝ) 1) from by rw [interior_Icc]; norm_num)
      exact ⟨c, fun _ ↦ ⟨hc, hfc⟩⟩
    · exact ⟨0, fun h ↦ (hw h).elim⟩
  let c : Set ℝ → ℝ := fun w ↦ Classical.choose (hex_c w)
  have hc_spec : ∀ {w}, w ∈ P.pieces → c w ∈ interior w ∧ f (c w) = 1 / 2 := fun hw ↦
    Classical.choose_spec (hex_c _) hw
  let leftHalf : Set ℝ → Set ℝ := fun w ↦ w ∩ Iic (c w)
  let rightHalf : Set ℝ → Set ℝ := fun w ↦ w ∩ Ioi (c w)
  let Qpieces : Set (Set ℝ) := (leftHalf '' P.pieces) ∪ (rightHalf '' P.pieces)
  have hQ_fin : Qpieces.Finite := (hP_fin.image leftHalf).union (hP_fin.image rightHalf)
  have hQ_ne : ∀ u ∈ Qpieces, u.Nonempty := by
    rintro u (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact (mapXor_piece_halves hf_cont hf_maps hfg hP hw (hc_spec hw).1 (hc_spec hw).2).1
    · exact (mapXor_piece_halves hf_cont hf_maps hfg hP hw (hc_spec hw).1 (hc_spec hw).2).2.1
  have hpiece_eq : ∀ {w₁ w₂}, w₁ ∈ P.pieces → w₂ ∈ P.pieces →
      ∀ {u₁ u₂ : Set ℝ}, u₁ ⊆ w₁ → u₂ ⊆ w₂ → (u₁ ∩ u₂).Nonempty → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ u₁ u₂ hu₁ hu₂ ⟨x, hx₁, hx₂⟩
    by_contra hne
    exact disjoint_left.mp (P.pairwiseDisjoint hw₁ hw₂ hne) (hu₁ hx₁) (hu₂ hx₂)
  let Q : IntervalPartition (Icc (0 : ℝ) 1) :=
    { pieces := Qpieces
      countable := hQ_fin.countable
      nonempty := hQ_ne
      ordConnected := by
        rintro u (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact (P.ordConnected w hw).inter ordConnected_Iic
        · exact (P.ordConnected w hw).inter ordConnected_Ioi
      subset := by
        rintro u (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> exact inter_subset_left.trans (P.subset w hw)
      pairwiseDisjoint := by
        intro u₁ hu₁ u₂ hu₂ hne
        rcases hu₁ with ⟨w₁, hw₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩ <;>
          rcases hu₂ with ⟨w₂, hw₂, rfl⟩ | ⟨w₂, hw₂, rfl⟩
        · exact disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (congrArg leftHalf
            (hpiece_eq hw₁ hw₂ inter_subset_left inter_subset_left ⟨x, hx₁, hx₂⟩))
        · exact disjoint_left.mpr fun x hx₁ hx₂ ↦ by
            have := hpiece_eq hw₁ hw₂ inter_subset_left inter_subset_left ⟨x, hx₁, hx₂⟩
            subst this; exact not_lt_of_ge hx₁.2 hx₂.2
        · exact disjoint_left.mpr fun x hx₁ hx₂ ↦ by
            have := hpiece_eq hw₁ hw₂ inter_subset_left inter_subset_left ⟨x, hx₁, hx₂⟩
            subst this; exact not_lt_of_ge hx₂.2 hx₁.2
        · exact disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (congrArg rightHalf
            (hpiece_eq hw₁ hw₂ inter_subset_left inter_subset_left ⟨x, hx₁, hx₂⟩))
      sUnion_eq := by
        rw [← P.sUnion_eq]; ext x; simp only [mem_sUnion, Qpieces, mem_union, mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨u, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, hx⟩ <;> exact ⟨w, hw, hx.1⟩
        · rintro ⟨w, hw, hxw⟩
          rcases le_or_gt x (c w) with hle | hgt
          · exact ⟨leftHalf w, Or.inl ⟨w, hw, rfl⟩, hxw, hle⟩
          · exact ⟨rightHalf w, Or.inr ⟨w, hw, rfl⟩, hxw, hgt⟩ }
  have hdisj_LR : Disjoint (leftHalf '' P.pieces) (rightHalf '' P.pieces) := by
    rw [disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    obtain ⟨x, hx⟩ := hQ_ne (leftHalf w₁) (Or.inl ⟨w₁, hw₁, rfl⟩)
    have hw_eq := hpiece_eq hw₁ hw₂ inter_subset_left inter_subset_left ⟨x, hx, heq ▸ hx⟩
    subst hw_eq; exact not_lt_of_ge hx.2 (heq ▸ hx).2
  have hinj_L : InjOn leftHalf P.pieces := fun w₁ hw₁ w₂ hw₂ heq ↦
    let ⟨x, hx⟩ := hQ_ne (leftHalf w₁) (Or.inl ⟨w₁, hw₁, rfl⟩)
    hpiece_eq hw₁ hw₂ inter_subset_left inter_subset_left ⟨x, hx, heq ▸ hx⟩
  have hinj_R : InjOn rightHalf P.pieces := fun w₁ hw₁ w₂ hw₂ heq ↦
    let ⟨x, hx⟩ := hQ_ne (rightHalf w₁) (Or.inr ⟨w₁, hw₁, rfl⟩)
    hpiece_eq hw₁ hw₂ inter_subset_left inter_subset_left ⟨x, hx, heq ▸ hx⟩
  have hQ_card : Q.pieces.ncard = 2 * P.pieces.ncard := by
    change Qpieces.ncard = 2 * P.pieces.ncard
    rw [ncard_union_eq hdisj_LR (hP_fin.image leftHalf) (hP_fin.image rightHalf),
      hinj_L.ncard_image, hinj_R.ncard_image, two_mul]
  have hQ_cont : IsPiecewiseContinuousFullBranchWith (mapXor f g) (Icc 0 1) Q := by
    rw [isPiecewiseContinuousFullBranchWith_iff]
    rintro u (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact (mapXor_piece_halves hf_cont hf_maps hfg hP hw (hc_spec hw).1 (hc_spec hw).2).2.2.1
    · exact (mapXor_piece_halves hf_cont hf_maps hfg hP hw (hc_spec hw).1 (hc_spec hw).2).2.2.2
  exact ⟨Q, hQ_fin, hQ_card, hQ_cont⟩

/-- If $f$ is piecewise continuous full-branch on $[0, 1]$ with $k$ pieces and mirror-symmetric to
$g$ across $y = 1 / 2$, then `mapXor f g` admits a finite interval partition of $[0, 1]$ with
$2k$ pieces on whose interiors `mapXor f g` restricts to a homeomorphism onto $(0, 1)$. -/
theorem prop2_piecewiseContinuous_mapXor {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hfg : IsMirrorSymmetric f g (Icc 0 1)) {P : IntervalPartition (Icc (0 : ℝ) 1)}
    (hP_fin : P.pieces.Finite) {k : ℕ} (hP_card : P.pieces.ncard = k)
    (hP : IsPiecewiseContinuousFullBranchWith f (Icc 0 1) P) :
    ∃ Q : IntervalPartition (Icc (0 : ℝ) 1),
      Q.pieces.Finite ∧ Q.pieces.ncard = 2 * k ∧
        IsPiecewiseContinuousFullBranchWith (mapXor f g) (Icc 0 1) Q := by
  simpa [hP_card] using
    exists_doubled_partition_of_isFullBranchWith hf_cont hf_maps hfg hP_fin hP.isFullBranchWith

/-- Under mirror symmetry $g = 1 - f$ on $[0, 1]$, if a continuous self-map $f$ of $[0, 1]$ has
$k$ full branches, then `mapXor f g` has $2k$ full branches on $[0, 1]$. -/
theorem prop2_fullBranchCount_mapXor {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hfg : IsMirrorSymmetric f g (Icc 0 1)) {k : ℕ}
    (hf_count : HasFullBranchCount f (Icc 0 1) k) :
    HasFullBranchCount (mapXor f g) (Icc 0 1) (2 * k) := by
  obtain ⟨P, hP_fin, hP_card, hP⟩ := hasFullBranchCount_iff.mp hf_count
  obtain ⟨Q, hQ_fin, hQ_card, hQ⟩ :=
    exists_doubled_partition_of_isFullBranchWith hf_cont hf_maps hfg hP_fin hP
  exact hasFullBranchCount_iff.mpr ⟨Q, hQ_fin, hQ_card.trans (by rw [hP_card]), hQ.isFullBranchWith⟩

end MirrorSymmetryAndBranchDoubling

end Papers.arxiv_2101_00053

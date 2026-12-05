module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Chung, Justin Krueger, Honghu Liu,
   "Least-Squares Finite Element Method for Ordinary Differential Equations", arXiv:2109.15133,
   https://arxiv.org/abs/2109.15133. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.IntervalEnergy.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2109_15133.Formulation
public import Papers.arxiv_2109_15133.OperatorForm

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Smoothness, Fréchet Derivative, and Compact Factorization of the Nonlinear Operator

This module verifies Conditions `(C2)` and `(C3)` and establishes the explicit Fréchet derivative
formulas for the nonlinear operator `opG F f g : EnergySpace d T → OpY d T` arising in the
least-squares finite element method (`lsfem`) for first-order nonlinear ODE systems on `[0, T]`,
all proved under standard Lean axioms.

## Main declarations

* Condition `(C2)` smoothness and boundedness of `D²`: `contDiff_one_opG`, `contDiff_two_opG`,
  `isBounded_fderiv2_opG_image`.
* Explicit Fréchet derivative and strong-solution simplification: `jacL2CLM`, `linResidCLM`,
  `adjJacobianResidDeriv`, `opGDeriv`, `hasFDerivAt_opG`, `fderiv_opG_eq`,
  `fderiv_opG_fst_of_isStrongSolution`, `fderiv_opG_fst_of_isStrongSolution_ae_eq`,
  `fderiv_opG_snd_of_isStrongSolution`, `weakDerivL_opT_fderiv_opG_of_isStrongSolution`,
  `weakDerivL_opT_fderiv_opG_of_isStrongSolution_ae_eq`,
  `evalLeftL_opT_fderiv_opG_of_isStrongSolution`,
  `evalLeftL_opT_fderiv_opG_of_isStrongSolution_eq_integral`,
  `evalAtL_opT_fderiv_opG_of_isStrongSolution`.
* Condition `(C3)` factorization through `OpZ d T`: `jacActionH1`, `opGDerivZ`,
  `fderiv_opG_eq_embZY_comp`, `exists_fderiv_opG_comp_embZY`.

## Source correspondence

`lsfem_arXiv.tex` (`arXiv:2109.15133v1`):
* Appendix A (`\label{Sect_conv_thm_proof}`, lines 1026–1077): explicit formula for
  `w = \mathcal{T} \circ \mathrm{D}\mathcal{G}(y_*) v` at a strong solution `y_*` (lines
  1038–1041), Condition `(C2)` (`C²` smoothness and boundedness of `\mathrm{D}²\mathcal{G}` on
  bounded sets for `C³` vector fields `F`, lines 1026 and 1072), and Condition `(C3)` (range of
  `\mathrm{D}\mathcal{G}(u)` in `Z = H¹(0, T; ℝ^d) × ℝ^d` for `C²` vector fields `F`, lines 1027
  and 1075).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral FiniteElement
  FiniteElement.IntervalEnergySpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2109_15133

/-! ### 1. Generic `C¹`/`C²` Nemytskii Composition on `C(K, E)` -/

section NemytskiiCont

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
variable {E F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

private def nemytskiiCont (Φ : E → F') (hΦ : Continuous Φ) (u : C(K, E)) : C(K, F') :=
  ContinuousMap.comp ⟨Φ, hΦ⟩ u

omit [CompactSpace K] [NormedSpace ℝ E] [NormedSpace ℝ F'] in
private lemma nemytskiiCont_apply (Φ : E → F') (hΦ : Continuous Φ) (u : C(K, E)) (t : K) :
    nemytskiiCont Φ hΦ u t = Φ (u t) := rfl

private lemma norm_evalCont_le (A : C(K, E →L[ℝ] F')) (v : C(K, E)) :
    ‖(⟨fun t ↦ A t (v t), (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F')).continuous.comp
      (A.continuous.prodMk v.continuous)⟩ : C(K, F'))‖ ≤ ‖A‖ * ‖v‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg v))).2 fun t ↦ ?_
  calc ‖A t (v t)‖ ≤ ‖A t‖ * ‖v t‖ := (A t).le_opNorm (v t)
    _ ≤ ‖A‖ * ‖v‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm A t)
        (ContinuousMap.norm_coe_le_norm v t) (norm_nonneg _) (norm_nonneg A)

private def evalContCLMAux (A : C(K, E →L[ℝ] F')) : C(K, E) →L[ℝ] C(K, F') :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun t ↦ A t (v t),
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F')).continuous.comp
          (A.continuous.prodMk v.continuous)⟩
      map_add' := fun v₁ v₂ ↦ by ext t; exact map_add (A t) (v₁ t) (v₂ t)
      map_smul' := fun c v ↦ by ext t; exact map_smul (A t) c (v t) }
    ‖A‖ (norm_evalCont_le A)

private def evalContCLM : C(K, E →L[ℝ] F') →L[ℝ] (C(K, E) →L[ℝ] C(K, F')) :=
  LinearMap.mkContinuous
    { toFun := evalContCLMAux
      map_add' := fun A B ↦ by ext v t; rfl
      map_smul' := fun c A ↦ by ext v t; rfl }
    1 (fun A ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (norm_evalCont_le A))

private def nemytskiiDerivCLM (Φ : E → F') (hΦ : ContDiff ℝ 1 Φ) (u : C(K, E)) :
    C(K, E) →L[ℝ] C(K, F') :=
  evalContCLM (nemytskiiCont (fderiv ℝ Φ) (hΦ.continuous_fderiv one_ne_zero) u)

private lemma nemytskiiDerivCLM_apply (Φ : E → F') (hΦ : ContDiff ℝ 1 Φ) (u v : C(K, E)) (t : K) :
    nemytskiiDerivCLM Φ hΦ u v t = fderiv ℝ Φ (u t) (v t) := rfl

omit [NormedSpace ℝ F'] in
private lemma isBounded_nemytskiiCont_image [FiniteDimensional ℝ E] {Φ : E → F'}
    (hΦ : Continuous Φ) {s : Set C(K, E)} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (nemytskiiCont (K := K) Φ hΦ '' s) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) (max R 0)).exists_bound_of_continuousOn
    hΦ.continuousOn
  refine isBounded_iff_forall_norm_le.mpr ⟨max M 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine (ContinuousMap.norm_le _ (le_max_right M 0)).2 fun t ↦ ?_
  have hut : u t ∈ closedBall (0 : E) (max R 0) := by
    rw [mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_coe_le_norm u t).trans ((hR u hu).trans (le_max_left R 0))
  exact (hM (u t) hut).trans (le_max_left M 0)

omit [NormedSpace ℝ F'] in
private lemma continuous_nemytskiiCont [FiniteDimensional ℝ E] {Φ : E → F'}
    (hΦ : Continuous Φ) : Continuous (nemytskiiCont (K := K) Φ hΦ) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let B : Set E := closedBall 0 (‖u‖ + 1)
  have huc : UniformContinuousOn Φ B :=
    (isCompact_closedBall (0 : E) (‖u‖ + 1)).uniformContinuousOn_of_continuous hΦ.continuousOn
  obtain ⟨δ₁, hδ₁, hΦ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁, fun v hv ↦ ?_⟩
  have hv_dist : ‖v - u‖ < min 1 δ₁ := by simpa only [dist_eq_norm] using hv
  have hv1 : ‖v - u‖ < 1 := hv_dist.trans_le (min_le_left _ _)
  have hvδ : ‖v - u‖ < δ₁ := hv_dist.trans_le (min_le_right _ _)
  have hv_norm : ‖v‖ ≤ ‖u‖ + 1 := by
    calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
      _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ ‖u‖ + 1 := by linarith
  have hle : ‖nemytskiiCont Φ hΦ v - nemytskiiCont Φ hΦ u‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (half_pos hε).le).2 fun t ↦ ?_
    have huB : u t ∈ B := by
      rw [mem_closedBall, dist_zero_right]
      exact (ContinuousMap.norm_coe_le_norm u t).trans (by linarith)
    have hvB : v t ∈ B := by
      rw [mem_closedBall, dist_zero_right]
      exact (ContinuousMap.norm_coe_le_norm v t).trans hv_norm
    have hdiff : dist (v t) (u t) < δ₁ := by
      rw [dist_eq_norm]; exact (ContinuousMap.norm_coe_le_norm (v - u) t).trans_lt hvδ
    have hlt : ‖Φ (v t) - Φ (u t)‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hΦ_unif (v t) hvB (u t) huB hdiff
    exact hlt.le
  rw [dist_eq_norm]; linarith

private lemma hasFDerivAt_nemytskiiCont [FiniteDimensional ℝ E] {Φ : E → F'}
    (hΦ : ContDiff ℝ 1 Φ) (u : C(K, E)) :
    HasFDerivAt (nemytskiiCont (K := K) Φ hΦ.continuous) (nemytskiiDerivCLM Φ hΦ u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let B : Set E := closedBall 0 (‖u‖ + 1)
  have huc : UniformContinuousOn (fderiv ℝ Φ) B :=
    (isCompact_closedBall (0 : E) (‖u‖ + 1)).uniformContinuousOn_of_continuous
      (hΦ.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨δ₁, hδ₁, hDF_unif⟩ := Metric.uniformContinuousOn_iff.mp huc c hc
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : C(K, E)) (lt_min zero_lt_one hδ₁))
    fun h hh ↦ ?_
  have hh_norm : ‖h‖ < min 1 δ₁ := by simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hh1 : ‖h‖ < 1 := hh_norm.trans_le (min_le_left _ _)
  have hhδ : ‖h‖ < δ₁ := hh_norm.trans_le (min_le_right _ _)
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg h))).2 fun t ↦ ?_
  have huB : u t ∈ B := by
    rw [mem_closedBall, dist_zero_right]
    exact (ContinuousMap.norm_coe_le_norm u t).trans (by linarith)
  have hbound : ∀ x ∈ closedBall (u t) ‖h‖, ‖fderiv ℝ Φ x - fderiv ℝ Φ (u t)‖ ≤ c := fun x hx ↦ by
    have hdist : dist x (u t) < δ₁ := (mem_closedBall.mp hx).trans_lt hhδ
    have hxB : x ∈ B := by
      rw [mem_closedBall, dist_zero_right]
      calc ‖x‖ = ‖(x - u t) + u t‖ := by abel_nf
        _ ≤ ‖x - u t‖ + ‖u t‖ := norm_add_le _ _
        _ ≤ ‖h‖ + ‖u‖ := add_le_add (by simpa only [dist_eq_norm] using mem_closedBall.mp hx)
            (ContinuousMap.norm_coe_le_norm u t)
        _ ≤ ‖u‖ + 1 := by linarith
    have hlt : ‖fderiv ℝ Φ x - fderiv ℝ Φ (u t)‖ < c := by
      simpa only [dist_eq_norm] using hDF_unif x hxB (u t) huB hdist
    exact hlt.le
  have hmem : u t + h t ∈ closedBall (u t) ‖h‖ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact ContinuousMap.norm_coe_le_norm h t
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ ↦ hΦ.differentiable one_ne_zero x) hbound (convex_closedBall (u t) ‖h‖)
    (mem_closedBall_self (norm_nonneg h)) hmem
  rw [add_sub_cancel_left] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm h t) hc.le)

private lemma fderiv_nemytskiiCont [FiniteDimensional ℝ E] {Φ : E → F'}
    (hΦ : ContDiff ℝ 1 Φ) (u : C(K, E)) :
    fderiv ℝ (nemytskiiCont (K := K) Φ hΦ.continuous) u = nemytskiiDerivCLM Φ hΦ u :=
  (hasFDerivAt_nemytskiiCont hΦ u).fderiv

private lemma contDiff_one_nemytskiiCont [FiniteDimensional ℝ E] {Φ : E → F'}
    (hΦ : ContDiff ℝ 1 Φ) : ContDiff ℝ 1 (nemytskiiCont (K := K) Φ hΦ.continuous) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_nemytskiiCont hΦ u).differentiableAt, ?_⟩
  have heq : fderiv ℝ (nemytskiiCont (K := K) Φ hΦ.continuous) =
      fun u ↦ evalContCLM (nemytskiiCont (fderiv ℝ Φ) (hΦ.continuous_fderiv one_ne_zero) u) :=
    funext (fderiv_nemytskiiCont hΦ)
  rw [heq]
  exact evalContCLM.continuous.comp (continuous_nemytskiiCont (hΦ.continuous_fderiv one_ne_zero))

private lemma isBounded_fderiv_nemytskiiCont_image [FiniteDimensional ℝ E] {Φ : E → F'}
    (hΦ : ContDiff ℝ 1 Φ) {s : Set C(K, E)} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded ((fderiv ℝ (nemytskiiCont (K := K) Φ hΦ.continuous)) '' s) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_nemytskiiCont_image (K := K) (hΦ.continuous_fderiv one_ne_zero) hs)
  let B := ‖evalContCLM (K := K) (E := E) (F' := F')‖ * max M 0
  refine isBounded_iff_forall_norm_le.mpr ⟨B, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [fderiv_nemytskiiCont hΦ u]
  exact (evalContCLM.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((hM _ ⟨u, hu, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _))

end NemytskiiCont

/-! ### 2. `C¹`/`C²` Bounded-Derivative Calculus Combinators -/

section BoundedCalculus

variable {Y X E E₁ E₂ F' : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

private structure HasC1Bounded (g : X → E) : Prop where
  contDiff : ContDiff ℝ 1 g
  bdd0 : ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded (g '' s)
  bdd1 : ∀ s : Set X, Bornology.IsBounded s → Bornology.IsBounded ((fderiv ℝ g) '' s)

private structure HasC2Bounded (g : X → E) : Prop where
  c1 : HasC1Bounded g
  c1_fderiv : HasC1Bounded (fderiv ℝ g)

private lemma HasC2Bounded.contDiff_two {g : X → E} (hg : HasC2Bounded g) : ContDiff ℝ 2 g := by
  have h2 : (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 := by norm_num
  rw [h2, contDiff_succ_iff_fderiv]
  exact ⟨hg.c1.contDiff.differentiable one_ne_zero, by simp, hg.c1_fderiv.contDiff⟩

private lemma HasC2Bounded.bdd2 {g : X → E} (hg : HasC2Bounded g)
    {s : Set X} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded ((fun x ↦ fderiv ℝ (fderiv ℝ g) x) '' s) :=
  hg.c1_fderiv.bdd1 s hs

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ E] in
private lemma isBounded_image_of_norm_le {f : X → E} {s : Set X} {C : ℝ}
    (h : ∀ x ∈ s, ‖f x‖ ≤ C) : Bornology.IsBounded (f '' s) :=
  isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩

private lemma hasC1Bounded_const (c : E) : HasC1Bounded (fun _ : X ↦ c) where
  contDiff := contDiff_const
  bdd0 := fun _ _ ↦ isBounded_image_of_norm_le (C := ‖c‖) fun _ _ ↦ le_rfl
  bdd1 := fun _ _ ↦ isBounded_image_of_norm_le (C := 0) fun x _ ↦ by
    rw [(hasFDerivAt_const c x).fderiv]; simp

private lemma hasC2Bounded_const (c : E) : HasC2Bounded (fun _ : X ↦ c) where
  c1 := hasC1Bounded_const c
  c1_fderiv := by
    have heq : fderiv ℝ (fun _ : X ↦ c) = fun _ ↦ (0 : X →L[ℝ] E) :=
      funext fun x ↦ (hasFDerivAt_const c x).fderiv
    rw [heq]; exact hasC1Bounded_const 0

private lemma hasC1Bounded_clm (L : X →L[ℝ] E) : HasC1Bounded (fun x : X ↦ L x) where
  contDiff := L.contDiff
  bdd0 := fun s hs ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
    exact isBounded_image_of_norm_le (C := ‖L‖ * max R 0) fun x hx ↦
      (L.le_opNorm x).trans
        (mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left R 0)) (norm_nonneg L))
  bdd1 := fun _ _ ↦ isBounded_image_of_norm_le (C := ‖L‖) fun _ _ ↦ by rw [L.fderiv]

private lemma hasC2Bounded_clm (L : X →L[ℝ] E) : HasC2Bounded (fun x : X ↦ L x) where
  c1 := hasC1Bounded_clm L
  c1_fderiv := by
    have heq : fderiv ℝ (fun x : X ↦ L x) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [heq]; exact hasC1Bounded_const L

private lemma HasC1Bounded.clm_comp (L : E →L[ℝ] F') {g : X → E} (hg : HasC1Bounded g) :
    HasC1Bounded (fun x ↦ L (g x)) where
  contDiff := L.contDiff.comp hg.contDiff
  bdd0 := fun s hs ↦ by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hg.bdd0 s hs)
    exact isBounded_image_of_norm_le (C := ‖L‖ * max M 0) fun x hx ↦
      (L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((hM _ ⟨x, hx, rfl⟩).trans (le_max_left M 0)) (norm_nonneg L))
  bdd1 := fun s hs ↦ by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hg.bdd1 s hs)
    refine isBounded_image_of_norm_le (C := ‖L‖ * max M 0) fun x hx ↦ ?_
    have hf : fderiv ℝ (fun x ↦ L (g x)) x = L.comp (fderiv ℝ g x) :=
      (L.hasFDerivAt.comp x (hg.contDiff.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hf]
    exact (L.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left ((hM _ ⟨x, hx, rfl⟩).trans (le_max_left M 0)) (norm_nonneg L))

private lemma HasC2Bounded.clm_comp (L : E →L[ℝ] F') {g : X → E} (hg : HasC2Bounded g) :
    HasC2Bounded (fun x ↦ L (g x)) where
  c1 := hg.c1.clm_comp L
  c1_fderiv := by
    have heq : fderiv ℝ (fun x ↦ L (g x)) =
        fun x ↦ (ContinuousLinearMap.compL ℝ X E F' L) (fderiv ℝ g x) :=
      funext fun x ↦
        (L.hasFDerivAt.comp x (hg.c1.contDiff.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [heq]; exact hg.c1_fderiv.clm_comp (ContinuousLinearMap.compL ℝ X E F' L)

private lemma HasC1Bounded.comp_clm {g : X → E} (hg : HasC1Bounded g) (R : Y →L[ℝ] X) :
    HasC1Bounded (fun y ↦ g (R y)) where
  contDiff := hg.contDiff.comp R.contDiff
  bdd0 := fun s hs ↦ by
    have hRs := (hasC1Bounded_clm R).bdd0 s hs
    have himg : (fun y ↦ g (R y)) '' s = g '' (R '' s) := Set.image_comp g R s
    rw [himg]; exact hg.bdd0 (R '' s) hRs
  bdd1 := fun s hs ↦ by
    have hRs := (hasC1Bounded_clm R).bdd0 s hs
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hg.bdd1 (R '' s) hRs)
    refine isBounded_image_of_norm_le (C := max M 0 * ‖R‖) fun y hy ↦ ?_
    have hf : fderiv ℝ (fun y ↦ g (R y)) y = (fderiv ℝ g (R y)).comp R :=
      ((hg.contDiff.differentiable one_ne_zero (R y)).hasFDerivAt.comp y R.hasFDerivAt).fderiv
    rw [hf]
    exact (ContinuousLinearMap.opNorm_comp_le _ R).trans
      (mul_le_mul_of_nonneg_right
        ((hM _ ⟨R y, ⟨y, hy, rfl⟩, rfl⟩).trans (le_max_left M 0)) (norm_nonneg R))

private lemma HasC2Bounded.comp_clm {g : X → E} (hg : HasC2Bounded g) (R : Y →L[ℝ] X) :
    HasC2Bounded (fun y ↦ g (R y)) where
  c1 := hg.c1.comp_clm R
  c1_fderiv := by
    have heq : fderiv ℝ (fun y ↦ g (R y)) =
        fun y ↦ ((ContinuousLinearMap.compL ℝ Y X E).flip R) (fderiv ℝ g (R y)) :=
      funext fun y ↦
        ((hg.c1.contDiff.differentiable one_ne_zero (R y)).hasFDerivAt.comp y R.hasFDerivAt).fderiv
    rw [heq]
    exact (hg.c1_fderiv.comp_clm R).clm_comp ((ContinuousLinearMap.compL ℝ Y X E).flip R)

private lemma HasC1Bounded.add {g₁ g₂ : X → E} (hg₁ : HasC1Bounded g₁) (hg₂ : HasC1Bounded g₂) :
    HasC1Bounded (fun x ↦ g₁ x + g₂ x) where
  contDiff := hg₁.contDiff.add hg₂.contDiff
  bdd0 := fun s hs ↦ by
    obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp (hg₁.bdd0 s hs)
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.mp (hg₂.bdd0 s hs)
    exact isBounded_image_of_norm_le (C := M₁ + M₂) fun x hx ↦
      (norm_add_le _ _).trans (add_le_add (hM₁ _ ⟨x, hx, rfl⟩) (hM₂ _ ⟨x, hx, rfl⟩))
  bdd1 := fun s hs ↦ by
    obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp (hg₁.bdd1 s hs)
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.mp (hg₂.bdd1 s hs)
    refine isBounded_image_of_norm_le (C := M₁ + M₂) fun x hx ↦ ?_
    rw [((hg₁.contDiff.differentiable one_ne_zero x).hasFDerivAt.fun_add
      (hg₂.contDiff.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    exact (norm_add_le _ _).trans (add_le_add (hM₁ _ ⟨x, hx, rfl⟩) (hM₂ _ ⟨x, hx, rfl⟩))

private lemma HasC2Bounded.add {g₁ g₂ : X → E} (hg₁ : HasC2Bounded g₁) (hg₂ : HasC2Bounded g₂) :
    HasC2Bounded (fun x ↦ g₁ x + g₂ x) where
  c1 := hg₁.c1.add hg₂.c1
  c1_fderiv := by
    have heq : fderiv ℝ (fun x ↦ g₁ x + g₂ x) = fun x ↦ fderiv ℝ g₁ x + fderiv ℝ g₂ x :=
      funext fun x ↦ ((hg₁.c1.contDiff.differentiable one_ne_zero x).hasFDerivAt.fun_add
        (hg₂.c1.contDiff.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [heq]; exact hg₁.c1_fderiv.add hg₂.c1_fderiv

private lemma HasC2Bounded.neg {g : X → E} (hg : HasC2Bounded g) : HasC2Bounded (fun x ↦ -g x) :=
  hg.clm_comp (-ContinuousLinearMap.id ℝ E)

private lemma HasC2Bounded.sub {g₁ g₂ : X → E} (hg₁ : HasC2Bounded g₁) (hg₂ : HasC2Bounded g₂) :
    HasC2Bounded (fun x ↦ g₁ x - g₂ x) := by
  simpa only [sub_eq_add_neg] using hg₁.add hg₂.neg

private lemma HasC1Bounded.clm_apply {c : X → E₁ →L[ℝ] E₂} {v : X → E₁}
    (hc : HasC1Bounded c) (hv : HasC1Bounded v) :
    HasC1Bounded (fun x ↦ (c x) (v x)) where
  contDiff := hc.contDiff.clm_apply hv.contDiff
  bdd0 := fun s hs ↦ by
    obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp (hc.bdd0 s hs)
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.mp (hv.bdd0 s hs)
    exact isBounded_image_of_norm_le (C := max M₁ 0 * max M₂ 0) fun x hx ↦
      ((c x).le_opNorm (v x)).trans
        (mul_le_mul ((hM₁ _ ⟨x, hx, rfl⟩).trans (le_max_left M₁ 0))
          ((hM₂ _ ⟨x, hx, rfl⟩).trans (le_max_left M₂ 0)) (norm_nonneg _) (le_max_right M₁ 0))
  bdd1 := fun s hs ↦ by
    obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp (hc.bdd0 s hs)
    obtain ⟨M₂, hM₂⟩ := isBounded_iff_forall_norm_le.mp (hv.bdd0 s hs)
    obtain ⟨D₁, hD₁⟩ := isBounded_iff_forall_norm_le.mp (hc.bdd1 s hs)
    obtain ⟨D₂, hD₂⟩ := isBounded_iff_forall_norm_le.mp (hv.bdd1 s hs)
    refine isBounded_image_of_norm_le
      (C := max M₁ 0 * max D₂ 0 + max D₁ 0 * max M₂ 0) fun x hx ↦ ?_
    rw [((hc.contDiff.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hv.contDiff.differentiable one_ne_zero x).hasFDerivAt).fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((c x).opNorm_comp_le _).trans
        (mul_le_mul ((hM₁ _ ⟨x, hx, rfl⟩).trans (le_max_left M₁ 0))
          ((hD₂ _ ⟨x, hx, rfl⟩).trans (le_max_left D₂ 0)) (norm_nonneg _) (le_max_right M₁ 0))
    · have hflip : ‖(fderiv ℝ c x).flip (v x)‖ ≤ ‖fderiv ℝ c x‖ * ‖v x‖ := by
        calc ‖(fderiv ℝ c x).flip (v x)‖ ≤ ‖(fderiv ℝ c x).flip‖ * ‖v x‖ :=
              (fderiv ℝ c x).flip.le_opNorm _
          _ = ‖fderiv ℝ c x‖ * ‖v x‖ := by rw [ContinuousLinearMap.opNorm_flip]
      exact hflip.trans
        (mul_le_mul ((hD₁ _ ⟨x, hx, rfl⟩).trans (le_max_left D₁ 0))
          ((hM₂ _ ⟨x, hx, rfl⟩).trans (le_max_left M₂ 0)) (norm_nonneg _) (le_max_right D₁ 0))

private lemma HasC2Bounded.clm_apply {c : X → E₁ →L[ℝ] E₂} {v : X → E₁}
    (hc : HasC2Bounded c) (hv : HasC2Bounded v) :
    HasC2Bounded (fun x ↦ (c x) (v x)) where
  c1 := hc.c1.clm_apply hv.c1
  c1_fderiv := by
    let flipCLM : (X →L[ℝ] E₁ →L[ℝ] E₂) →L[ℝ] (E₁ →L[ℝ] X →L[ℝ] E₂) :=
      (ContinuousLinearMap.flipₗᵢ ℝ X E₁ E₂).toLinearIsometry.toContinuousLinearMap
    have heq : fderiv ℝ (fun x ↦ (c x) (v x)) =
        fun x ↦ (ContinuousLinearMap.compL ℝ X E₁ E₂ (c x)) (fderiv ℝ v x) +
          (flipCLM (fderiv ℝ c x)) (v x) :=
      funext fun x ↦
        ((hc.c1.contDiff.differentiable one_ne_zero x).hasFDerivAt.clm_apply
          (hv.c1.contDiff.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [heq]
    exact ((hc.c1.clm_comp (ContinuousLinearMap.compL ℝ X E₁ E₂)).clm_apply hv.c1_fderiv).add
      ((hc.c1_fderiv.clm_comp flipCLM).clm_apply hv.c1)

private lemma hasC1Bounded_nemytskiiCont {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [FiniteDimensional ℝ E] {Φ : E → F'} (hΦ : ContDiff ℝ 1 Φ) :
    HasC1Bounded (nemytskiiCont (K := K) Φ hΦ.continuous) where
  contDiff := contDiff_one_nemytskiiCont hΦ
  bdd0 := fun _ hs ↦ isBounded_nemytskiiCont_image hΦ.continuous hs
  bdd1 := fun _ hs ↦ isBounded_fderiv_nemytskiiCont_image hΦ hs

private lemma hasC2Bounded_nemytskiiCont {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [FiniteDimensional ℝ E] {Φ : E → F'} (hΦ : ContDiff ℝ 2 Φ) :
    HasC2Bounded (nemytskiiCont (K := K) Φ hΦ.continuous) := by
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hDΦ1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
  refine ⟨hasC1Bounded_nemytskiiCont hΦ1, ?_⟩
  have heq : fderiv ℝ (nemytskiiCont (K := K) Φ hΦ.continuous) =
      fun u ↦ evalContCLM (nemytskiiCont (fderiv ℝ Φ) hDΦ1.continuous u) :=
    funext (fderiv_nemytskiiCont hΦ1)
  rw [heq]
  exact (hasC1Bounded_nemytskiiCont (K := K) hDΦ1).clm_comp
    (evalContCLM (K := K) (E := E) (F' := F'))

end BoundedCalculus

/-! ### 3. Condition `(C2)` Smoothness and Boundedness of `D²` for `opG` -/

section ConditionC2

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

private def adjointCLM (d : ℕ) : (State d →L[ℝ] State d) →L[ℝ] (State d →L[ℝ] State d) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := State d)
    (F := State d)).toLinearIsometry.toContinuousLinearMap

private lemma contDiff_one_adjFDeriv {F : State d → State d} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun z ↦ ContinuousLinearMap.adjoint (fderiv ℝ F z)) :=
  (adjointCLM d).contDiff.comp (hF.fderiv_right (by norm_num))

private lemma contDiff_two_adjFDeriv {F : State d → State d} (hF : ContDiff ℝ 3 F) :
    ContDiff ℝ 2 (fun z ↦ ContinuousLinearMap.adjoint (fderiv ℝ F z)) :=
  (adjointCLM d).contDiff.comp (hF.fderiv_right (by norm_num))

private lemma composeL2_eq_contToL2CLM_nemytskii {F : State d → State d} (hF : Continuous F)
    (u : EnergySpace d T) :
    composeL2 F u = contToL2CLM d T (nemytskiiCont F hF (toContinuousMapL u)) := by
  apply Lp.ext
  filter_upwards [composeL2_ae_eq hF u,
    contToL2CLM_ae_eq (nemytskiiCont F hF (toContinuousMapL u))] with t h1 h2
  rw [h1, h2, nemytskiiCont_apply, evalExt_def, evalAtL_eq_toContinuousMapL_apply]

private lemma adjJacobianCont_eq_nemytskii {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (u : EnergySpace d T) :
    adjJacobianCont F hF u =
      nemytskiiCont (fun z ↦ ContinuousLinearMap.adjoint (fderiv ℝ F z))
        (ContinuousLinearMap.adjoint.continuous.comp (hF.continuous_fderiv one_ne_zero))
        (toContinuousMapL u) :=
  ContinuousMap.ext fun t ↦ by rw [adjJacobianCont_apply]; rfl

/-- `C¹` smoothness of `opG F f g : EnergySpace d T → OpY d T` for `C²` vector fields `F`. -/
theorem contDiff_one_opG {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (g : State d) :
    ContDiff ℝ 1 (opG (d := d) (T := T) F f g) := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hcomp : ContDiff ℝ 1 (composeL2 (d := d) (T := T) F) := by
    rw [show composeL2 (d := d) (T := T) F =
        fun u ↦ contToL2CLM d T (nemytskiiCont F hF1.continuous (toContinuousMapL u)) from
      funext (composeL2_eq_contToL2CLM_nemytskii hF1.continuous)]
    exact (contToL2CLM d T).contDiff.comp ((contDiff_one_nemytskiiCont hF1).comp
      (toContinuousMapL (H := State d) (a := (0 : ℝ)) (b := T)).contDiff)
  have hres : ContDiff ℝ 1 (residualL2 (d := d) (T := T) F f) := by
    rw [show residualL2 (d := d) (T := T) F f = fun u ↦ weakDerivL u - composeL2 F u - f from
      funext (residualL2_def F f)]
    exact (weakDerivL.contDiff.sub hcomp).sub contDiff_const
  have hadj : ContDiff ℝ 1 (adjJacobianCont (d := d) (T := T) F hF1) := by
    rw [show adjJacobianCont (d := d) (T := T) F hF1 =
        fun u ↦ nemytskiiCont (fun z ↦ ContinuousLinearMap.adjoint (fderiv ℝ F z))
          (contDiff_one_adjFDeriv hF).continuous (toContinuousMapL u) from
      funext (adjJacobianCont_eq_nemytskii hF1)]
    exact (contDiff_one_nemytskiiCont (contDiff_one_adjFDeriv hF)).comp
      (toContinuousMapL (H := State d) (a := (0 : ℝ)) (b := T)).contDiff
  have hq : ContDiff ℝ 1 (adjJacobianResid (d := d) (T := T) F f) := by
    rw [show adjJacobianResid (d := d) (T := T) F f =
        fun u ↦ (mulContOpL2 d T (adjJacobianCont F hF1 u)) (residualL2 F f u) from
      funext (adjJacobianResid_eq_mulContOpL2 hF1 f)]
    exact ((mulContOpL2 d T).contDiff.comp hadj).clm_apply hres
  have hopGF : ContDiff ℝ 1 (opGF (d := d) (T := T) F f) := by
    rw [show opGF (d := d) (T := T) F f =
        fun u ↦ -composeL2 F u - f - toL2L (tailIntegralCLM d T (adjJacobianResid F f u)) from
      funext (opGF_def F f)]
    exact (hcomp.neg.sub contDiff_const).sub
      ((toL2L.comp (tailIntegralCLM d T)).contDiff.comp hq)
  have hopGg : ContDiff ℝ 1 (opGg (d := d) (T := T) F f g) := by
    rw [show opGg (d := d) (T := T) F f g =
        fun u ↦ -g - evalLeftL (tailIntegralCLM d T (adjJacobianResid F f u)) from
      funext (opGg_def F f g)]
    exact contDiff_const.sub ((evalLeftL.comp (tailIntegralCLM d T)).contDiff.comp hq)
  rw [show opG (d := d) (T := T) F f g =
      fun u ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T) (State d)).symm
        (opGF F f u, opGg F f g u) from funext (opG_def F f g)]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T)
    (State d)).symm.toContinuousLinearMap.contDiff.comp (hopGF.prodMk hopGg)

private lemma hasC2Bounded_opG {F : State d → State d} (hF : ContDiff ℝ 3 F)
    (f : StateL2 d T) (g : State d) :
    HasC2Bounded (opG (d := d) (T := T) F f g) := by
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hcomp : HasC2Bounded (composeL2 (d := d) (T := T) F) := by
    rw [show composeL2 (d := d) (T := T) F =
        fun u ↦ contToL2CLM d T (nemytskiiCont F hF2.continuous (toContinuousMapL u)) from
      funext (composeL2_eq_contToL2CLM_nemytskii hF2.continuous)]
    exact ((hasC2Bounded_nemytskiiCont hF2).comp_clm toContinuousMapL).clm_comp (contToL2CLM d T)
  have hres : HasC2Bounded (residualL2 (d := d) (T := T) F f) := by
    rw [show residualL2 (d := d) (T := T) F f = fun u ↦ weakDerivL u - composeL2 F u - f from
      funext (residualL2_def F f)]
    exact ((hasC2Bounded_clm weakDerivL).sub hcomp).sub (hasC2Bounded_const f)
  have hadj : HasC2Bounded (adjJacobianCont (d := d) (T := T) F hF1) := by
    rw [show adjJacobianCont (d := d) (T := T) F hF1 =
        fun u ↦ nemytskiiCont (fun z ↦ ContinuousLinearMap.adjoint (fderiv ℝ F z))
          (contDiff_two_adjFDeriv hF).continuous (toContinuousMapL u) from
      funext (adjJacobianCont_eq_nemytskii hF1)]
    exact (hasC2Bounded_nemytskiiCont (contDiff_two_adjFDeriv hF)).comp_clm toContinuousMapL
  have hq : HasC2Bounded (adjJacobianResid (d := d) (T := T) F f) := by
    rw [show adjJacobianResid (d := d) (T := T) F f =
        fun u ↦ (mulContOpL2 d T (adjJacobianCont F hF1 u)) (residualL2 F f u) from
      funext (adjJacobianResid_eq_mulContOpL2 hF1 f)]
    exact (hadj.clm_comp (mulContOpL2 d T)).clm_apply hres
  have hopGF : HasC2Bounded (opGF (d := d) (T := T) F f) := by
    rw [show opGF (d := d) (T := T) F f =
        fun u ↦ -composeL2 F u - f - toL2L (tailIntegralCLM d T (adjJacobianResid F f u)) from
      funext (opGF_def F f)]
    exact (hcomp.neg.sub (hasC2Bounded_const f)).sub
      (hq.clm_comp (toL2L.comp (tailIntegralCLM d T)))
  have hopGg : HasC2Bounded (opGg (d := d) (T := T) F f g) := by
    rw [show opGg (d := d) (T := T) F f g =
        fun u ↦ -g - evalLeftL (tailIntegralCLM d T (adjJacobianResid F f u)) from
      funext (opGg_def F f g)]
    exact (hasC2Bounded_const (-g)).sub (hq.clm_comp (evalLeftL.comp (tailIntegralCLM d T)))
  let eY : StateL2 d T × State d →L[ℝ] OpY d T :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T) (State d)).symm.toContinuousLinearMap
  let inlY : StateL2 d T →L[ℝ] OpY d T :=
    eY.comp (ContinuousLinearMap.inl ℝ (StateL2 d T) (State d))
  let inrY : State d →L[ℝ] OpY d T :=
    eY.comp (ContinuousLinearMap.inr ℝ (StateL2 d T) (State d))
  rw [show opG (d := d) (T := T) F f g = fun u ↦ inlY (opGF F f u) + inrY (opGg F f g u) by
    ext1 u; apply WithLp.ofLp_injective; ext1 <;> simp [inlY, inrY, eY]]
  exact (hopGF.clm_comp inlY).add (hopGg.clm_comp inrY)

/-- Condition `(C2)` part 1: `C²` smoothness of `opG F f g : EnergySpace d T → OpY d T` for `C³`
vector fields `F`. -/
theorem contDiff_two_opG {F : State d → State d} (hF : ContDiff ℝ 3 F)
    (f : StateL2 d T) (g : State d) :
    ContDiff ℝ 2 (opG (d := d) (T := T) F f g) :=
  (hasC2Bounded_opG hF f g).contDiff_two

/-- Condition `(C2)` part 2: boundedness of the second Fréchet derivative `D² (opG F f g)` on every
bounded subset of `EnergySpace d T` for `C³` vector fields `F`. -/
theorem isBounded_fderiv2_opG_image {F : State d → State d} (hF : ContDiff ℝ 3 F)
    (f : StateL2 d T) (g : State d) (s : Set (EnergySpace d T)) (hs : Bornology.IsBounded s) :
    Bornology.IsBounded ((fun u ↦ fderiv ℝ (fderiv ℝ (opG (d := d) (T := T) F f g)) u) '' s) :=
  (hasC2Bounded_opG hF f g).bdd2 hs

end ConditionC2

/-! ### 4. Explicit Fréchet Derivative and Strong-Solution Simplification -/

section ExplicitDerivative

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Linearized Nemytskii operator `v ↦ (t ↦ DF(u(t))(v(t)))` from `EnergySpace d T` to
`StateL2 d T`. -/
def jacL2CLM (F : State d → State d) (hF : ContDiff ℝ 1 F) (u : EnergySpace d T) :
    EnergySpace d T →L[ℝ] StateL2 d T :=
  (contToL2CLM d T).comp ((nemytskiiDerivCLM F hF (toContinuousMapL u)).comp toContinuousMapL)

/-- Almost-everywhere evaluation of `jacL2CLM F hF u v` on `(0, T)`. -/
theorem jacL2CLM_ae_eq {F : State d → State d} (hF : ContDiff ℝ 1 F) (u v : EnergySpace d T) :
    (jacL2CLM F hF u v : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ fderiv ℝ F (evalExt u t) (evalExt v t) := by
  filter_upwards [contToL2CLM_ae_eq
    (nemytskiiDerivCLM F hF (toContinuousMapL u) (toContinuousMapL v))] with t ht
  change (contToL2CLM d T
    (nemytskiiDerivCLM F hF (toContinuousMapL u) (toContinuousMapL v)) : ℝ → State d) t = _
  rw [ht, nemytskiiDerivCLM_apply, evalExt_def, evalExt_def,
    evalAtL_eq_toContinuousMapL_apply, evalAtL_eq_toContinuousMapL_apply]

/-- Linearized differential residual operator `v ↦ v' - DF(u)(v)` from `EnergySpace d T` to
`StateL2 d T`. -/
def linResidCLM (F : State d → State d) (hF : ContDiff ℝ 1 F) (u : EnergySpace d T) :
    EnergySpace d T →L[ℝ] StateL2 d T :=
  weakDerivL - jacL2CLM F hF u

/-- Unfolding identity for `linResidCLM`. -/
theorem linResidCLM_def (F : State d → State d) (hF : ContDiff ℝ 1 F) (u : EnergySpace d T) :
    linResidCLM F hF u = weakDerivL - jacL2CLM F hF u := by rfl

/-- Pointwise evaluation of `linResidCLM`. -/
@[simp]
theorem linResidCLM_apply (F : State d → State d) (hF : ContDiff ℝ 1 F)
    (u v : EnergySpace d T) :
    linResidCLM F hF u v = weakDerivL v - jacL2CLM F hF u v := by rfl

/-- Almost-everywhere evaluation of `linResidCLM F hF u v` on `(0, T)`. -/
theorem linResidCLM_ae_eq {F : State d → State d} (hF : ContDiff ℝ 1 F) (u v : EnergySpace d T) :
    (linResidCLM F hF u v : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ weakDerivL v t - fderiv ℝ F (evalExt u t) (evalExt v t) := by
  rw [linResidCLM_apply]
  filter_upwards [Lp.coeFn_sub (weakDerivL v) (jacL2CLM F hF u v), jacL2CLM_ae_eq hF u v]
    with t hsub hjac
  rw [hsub, Pi.sub_apply, hjac]

/-- Explicit Fréchet derivative of `u ↦ adjJacobianResid F f u` at `u` for `C²` vector fields
`F`. -/
def adjJacobianResidDeriv (F : State d → State d) (hF : ContDiff ℝ 2 F) (f : StateL2 d T)
    (u : EnergySpace d T) : EnergySpace d T →L[ℝ] StateL2 d T :=
  (mulContOpL2 d T (adjJacobianCont F (hF.of_le (by norm_num)) u)).comp
      (linResidCLM F (hF.of_le (by norm_num)) u) +
    ((mulContOpL2 d T).comp
      ((nemytskiiDerivCLM (fun z ↦ ContinuousLinearMap.adjoint (fderiv ℝ F z))
        (contDiff_one_adjFDeriv hF) (toContinuousMapL u)).comp toContinuousMapL)).flip
      (residualL2 F f u)

/-- Simplification of `adjJacobianResidDeriv` whenever the residual vanishes at `u`. -/
theorem adjJacobianResidDeriv_of_residualL2_eq_zero {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {u : EnergySpace d T} (hres : residualL2 F f u = 0) :
    adjJacobianResidDeriv F hF f u =
      (mulContOpL2 d T (adjJacobianCont F (hF.of_le (by norm_num)) u)).comp
        (linResidCLM F (hF.of_le (by norm_num)) u) := by
  change (mulContOpL2 d T (adjJacobianCont F (hF.of_le (by norm_num)) u)).comp
      (linResidCLM F (hF.of_le (by norm_num)) u) + _ = _
  rw [hres, map_zero, add_zero]

/-- Explicit Fréchet derivative of `opG F f g` at `u` for `C²` vector fields `F`. -/
def opGDeriv (F : State d → State d) (hF : ContDiff ℝ 2 F) (f : StateL2 d T)
    (u : EnergySpace d T) : EnergySpace d T →L[ℝ] OpY d T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T) (State d)).symm.toContinuousLinearMap.comp
    ((-jacL2CLM F (hF.of_le (by norm_num)) u -
        toL2L.comp ((tailIntegralCLM d T).comp (adjJacobianResidDeriv F hF f u))).prod
      (-evalLeftL.comp ((tailIntegralCLM d T).comp (adjJacobianResidDeriv F hF f u))))

/-- Unfolding identity for `opGDeriv`. -/
theorem opGDeriv_def (F : State d → State d) (hF : ContDiff ℝ 2 F) (f : StateL2 d T)
    (u : EnergySpace d T) :
    opGDeriv F hF f u =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T)
          (State d)).symm.toContinuousLinearMap.comp
        ((-jacL2CLM F (hF.of_le (by norm_num)) u -
            toL2L.comp ((tailIntegralCLM d T).comp (adjJacobianResidDeriv F hF f u))).prod
          (-evalLeftL.comp ((tailIntegralCLM d T).comp (adjJacobianResidDeriv F hF f u)))) := by
  rfl

/-- First coordinate of `opGDeriv F hF f u v`. -/
@[simp]
theorem opGDeriv_fst (F : State d → State d) (hF : ContDiff ℝ 2 F) (f : StateL2 d T)
    (u v : EnergySpace d T) :
    (opGDeriv F hF f u v).fst =
      -jacL2CLM F (hF.of_le (by norm_num)) u v -
        toL2L (tailIntegralCLM d T (adjJacobianResidDeriv F hF f u v)) := by rfl

/-- Second coordinate of `opGDeriv F hF f u v`. -/
@[simp]
theorem opGDeriv_snd (F : State d → State d) (hF : ContDiff ℝ 2 F) (f : StateL2 d T)
    (u v : EnergySpace d T) :
    (opGDeriv F hF f u v).snd =
      -evalLeftL (tailIntegralCLM d T (adjJacobianResidDeriv F hF f u v)) := by rfl

private lemma hasFDerivAt_composeL2 {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (u : EnergySpace d T) :
    HasFDerivAt (composeL2 (d := d) (T := T) F) (jacL2CLM F hF u) u := by
  rw [show composeL2 (d := d) (T := T) F =
      fun w ↦ contToL2CLM d T (nemytskiiCont F hF.continuous (toContinuousMapL w)) from
    funext (composeL2_eq_contToL2CLM_nemytskii hF.continuous)]
  exact (contToL2CLM d T).hasFDerivAt.comp u
    ((hasFDerivAt_nemytskiiCont hF (toContinuousMapL u)).comp u
      (toContinuousMapL (H := State d) (a := (0 : ℝ)) (b := T)).hasFDerivAt)

private lemma hasFDerivAt_residualL2 {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (f : StateL2 d T) (u : EnergySpace d T) :
    HasFDerivAt (residualL2 (d := d) (T := T) F f) (linResidCLM F hF u) u := by
  rw [show residualL2 (d := d) (T := T) F f = fun w ↦ weakDerivL w - composeL2 F w - f from
    funext (residualL2_def F f), linResidCLM_def]
  have h1 := ((weakDerivL (H := State d) (a := (0 : ℝ)) (b := T)).hasFDerivAt.fun_sub
    (hasFDerivAt_composeL2 hF u)).fun_sub (hasFDerivAt_const f u)
  rwa [sub_zero] at h1

private lemma hasFDerivAt_adjJacobianResid {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (u : EnergySpace d T) :
    HasFDerivAt (adjJacobianResid (d := d) (T := T) F f) (adjJacobianResidDeriv F hF f u) u := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hadj_fd : HasFDerivAt (adjJacobianCont (d := d) (T := T) F hF1)
      ((nemytskiiDerivCLM (fun z ↦ ContinuousLinearMap.adjoint (fderiv ℝ F z))
        (contDiff_one_adjFDeriv hF) (toContinuousMapL u)).comp toContinuousMapL) u := by
    rw [show adjJacobianCont (d := d) (T := T) F hF1 =
        fun w ↦ nemytskiiCont (fun z ↦ ContinuousLinearMap.adjoint (fderiv ℝ F z))
          (contDiff_one_adjFDeriv hF).continuous (toContinuousMapL w) from
      funext (adjJacobianCont_eq_nemytskii hF1)]
    exact (hasFDerivAt_nemytskiiCont (contDiff_one_adjFDeriv hF) (toContinuousMapL u)).comp u
      (toContinuousMapL (H := State d) (a := (0 : ℝ)) (b := T)).hasFDerivAt
  rw [show adjJacobianResid (d := d) (T := T) F f =
      fun w ↦ (mulContOpL2 d T (adjJacobianCont F hF1 w)) (residualL2 F f w) from
    funext (adjJacobianResid_eq_mulContOpL2 hF1 f)]
  exact ((mulContOpL2 d T).hasFDerivAt.comp u hadj_fd).clm_apply
    (hasFDerivAt_residualL2 hF1 f u)

/-- Explicit Fréchet differentiability of `opG F f g` at `u` with derivative `opGDeriv F hF f u`. -/
theorem hasFDerivAt_opG {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (g : State d) (u : EnergySpace d T) :
    HasFDerivAt (opG (d := d) (T := T) F f g) (opGDeriv F hF f u) u := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hq := hasFDerivAt_adjJacobianResid hF f u
  have hopGF : HasFDerivAt (opGF (d := d) (T := T) F f)
      (-jacL2CLM F hF1 u - toL2L.comp ((tailIntegralCLM d T).comp (adjJacobianResidDeriv F hF f u)))
      u := by
    rw [show opGF (d := d) (T := T) F f =
        fun w ↦ -composeL2 F w - f - toL2L (tailIntegralCLM d T (adjJacobianResid F f w)) from
      funext (opGF_def F f)]
    have h1 := ((hasFDerivAt_composeL2 hF1 u).fun_neg.fun_sub (hasFDerivAt_const f u)).fun_sub
      (((toL2L (H := State d) (a := (0 : ℝ)) (b := T)).comp
        (tailIntegralCLM d T)).hasFDerivAt.comp u hq)
    rwa [sub_zero, ContinuousLinearMap.comp_assoc] at h1
  have hopGg : HasFDerivAt (opGg (d := d) (T := T) F f g)
      (-evalLeftL.comp ((tailIntegralCLM d T).comp (adjJacobianResidDeriv F hF f u))) u := by
    rw [show opGg (d := d) (T := T) F f g =
        fun w ↦ -g - evalLeftL (tailIntegralCLM d T (adjJacobianResid F f w)) from
      funext (opGg_def F f g)]
    have h1 := (hasFDerivAt_const (-g) u).fun_sub
      (((evalLeftL (H := State d) (a := (0 : ℝ)) (b := T)).comp
        (tailIntegralCLM d T)).hasFDerivAt.comp u hq)
    rwa [zero_sub, ContinuousLinearMap.comp_assoc] at h1
  rw [show opG (d := d) (T := T) F f g =
      fun w ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T) (State d)).symm
        (opGF F f w, opGg F f g w) from funext (opG_def F f g)]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (StateL2 d T)
    (State d)).symm.toContinuousLinearMap.hasFDerivAt.comp u (hopGF.prodMk hopGg)

/-- Explicit formula `fderiv ℝ (opG F f g) u = opGDeriv F hF f u`. -/
theorem fderiv_opG_eq {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (g : State d) (u : EnergySpace d T) :
    fderiv ℝ (opG (d := d) (T := T) F f g) u = opGDeriv F hF f u :=
  (hasFDerivAt_opG hF f g u).fderiv

private lemma adjLinResid_ae_eq {F : State d → State d} (hF : ContDiff ℝ 1 F)
    (yStar v : EnergySpace d T) :
    (mulContOpL2 d T (adjJacobianCont F hF yStar) (linResidCLM F hF yStar v) : ℝ → State d)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun s ↦ ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt yStar s))
        (weakDerivL v s - fderiv ℝ F (evalExt yStar s) (evalExt v s)) := by
  filter_upwards [mulContOpL2_ae_eq (adjJacobianCont F hF yStar) (linResidCLM F hF yStar v),
    linResidCLM_ae_eq hF yStar v] with s hmul hlin
  rw [hmul, hlin, adjJacobianCont_apply, evalExt_def, evalAtL_eq_toContinuousMapL_apply]

omit [Fact ((0 : ℝ) < T)] in
private lemma intervalIntegral_congr_Ioo {f₁ f₂ : ℝ → State d} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (h : f₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] f₂) :
    ∫ s in a..b, f₁ s = ∫ s in a..b, f₂ s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hb) h)

/-- First coordinate of `fderiv ℝ (opG F f g) yStar v` at a strong solution `yStar`. -/
theorem fderiv_opG_fst_of_isStrongSolution {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T}
    (hy : IsStrongSolution F f g yStar) (v : EnergySpace d T) :
    (fderiv ℝ (opG (d := d) (T := T) F f g) yStar v).fst =
      -jacL2CLM F (hF.of_le (by norm_num)) yStar v -
        toL2L (tailIntegralCLM d T
          (mulContOpL2 d T (adjJacobianCont F (hF.of_le (by norm_num)) yStar)
            (linResidCLM F (hF.of_le (by norm_num)) yStar v))) := by
  have hres : residualL2 F f yStar = 0 := ((isStrongSolution_iff_residualL2 F f g yStar).mp hy).2
  rw [fderiv_opG_eq hF, opGDeriv_fst, adjJacobianResidDeriv_of_residualL2_eq_zero hF hres]
  rfl

/-- Almost-everywhere formula for the first coordinate of `fderiv ℝ (opG F f g) yStar v` at a
strong solution `yStar`. -/
theorem fderiv_opG_fst_of_isStrongSolution_ae_eq {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T}
    (hy : IsStrongSolution F f g yStar) (v : EnergySpace d T) :
    ((fderiv ℝ (opG (d := d) (T := T) F f g) yStar v).fst : ℝ → State d)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ -(fderiv ℝ F (evalExt yStar t) (evalExt v t)) -
        ∫ s in t..T, ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt yStar s))
          (weakDerivL v s - fderiv ℝ F (evalExt yStar s) (evalExt v s)) := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  let q := mulContOpL2 d T (adjJacobianCont F hF1 yStar) (linResidCLM F hF1 yStar v)
  rw [fderiv_opG_fst_of_isStrongSolution hF hy v]
  filter_upwards [Lp.coeFn_sub (-jacL2CLM F hF1 yStar v) (toL2L (tailIntegralCLM d T q)),
    Lp.coeFn_neg (jacL2CLM F hF1 yStar v), jacL2CLM_ae_eq hF1 yStar v,
    toL2L_tailIntegralCLM_ae_eq q, ae_restrict_mem measurableSet_Ioo]
    with t hsub hneg hjac htail htIoo
  rw [hsub, Pi.sub_apply, hneg, Pi.neg_apply, hjac, htail]
  exact congrArg (-(fderiv ℝ F (evalExt yStar t) (evalExt v t)) - ·)
    (intervalIntegral_congr_Ioo htIoo.1.le htIoo.2.le le_rfl (adjLinResid_ae_eq hF1 yStar v))

/-- Explicit integral formula for the second coordinate of `fderiv ℝ (opG F f g) yStar v` at a
strong solution `yStar`. -/
theorem fderiv_opG_snd_of_isStrongSolution {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T}
    (hy : IsStrongSolution F f g yStar) (v : EnergySpace d T) :
    (fderiv ℝ (opG (d := d) (T := T) F f g) yStar v).snd =
      -∫ s in (0 : ℝ)..T, ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt yStar s))
        (weakDerivL v s - fderiv ℝ F (evalExt yStar s) (evalExt v s)) := by
  have hT : (0 : ℝ) < T := Fact.out
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hres : residualL2 F f yStar = 0 := ((isStrongSolution_iff_residualL2 F f g yStar).mp hy).2
  rw [fderiv_opG_eq hF, opGDeriv_snd, adjJacobianResidDeriv_of_residualL2_eq_zero hF hres]
  change -evalLeftL (tailIntegralCLM d T
    (mulContOpL2 d T (adjJacobianCont F hF1 yStar) (linResidCLM F hF1 yStar v))) = _
  rw [evalLeftL_tailIntegralCLM]
  exact congrArg Neg.neg
    (intervalIntegral_congr_Ioo le_rfl hT.le le_rfl (adjLinResid_ae_eq hF1 yStar v))

/-- Weak derivative of `opT d T (fderiv ℝ (opG F f g) yStar v)` at a strong solution `yStar`. -/
theorem weakDerivL_opT_fderiv_opG_of_isStrongSolution {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T}
    (hy : IsStrongSolution F f g yStar) (v : EnergySpace d T) :
    weakDerivL (opT d T (fderiv ℝ (opG (d := d) (T := T) F f g) yStar v)) =
      -jacL2CLM F (hF.of_le (by norm_num)) yStar v -
        toL2L (tailIntegralCLM d T
          (mulContOpL2 d T (adjJacobianCont F (hF.of_le (by norm_num)) yStar)
            (linResidCLM F (hF.of_le (by norm_num)) yStar v))) := by
  rw [weakDerivL_opT, fderiv_opG_fst_of_isStrongSolution hF hy v]

/-- Almost-everywhere weak derivative formula for `opT d T (fderiv ℝ (opG F f g) yStar v)` at a
strong solution `yStar`. -/
theorem weakDerivL_opT_fderiv_opG_of_isStrongSolution_ae_eq {F : State d → State d}
    (hF : ContDiff ℝ 2 F) {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T}
    (hy : IsStrongSolution F f g yStar) (v : EnergySpace d T) :
    (weakDerivL (opT d T (fderiv ℝ (opG (d := d) (T := T) F f g) yStar v)) : ℝ → State d)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ -(fderiv ℝ F (evalExt yStar t) (evalExt v t)) -
        ∫ s in t..T, ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt yStar s))
          (weakDerivL v s - fderiv ℝ F (evalExt yStar s) (evalExt v s)) := by
  rw [weakDerivL_opT]
  exact fderiv_opG_fst_of_isStrongSolution_ae_eq hF hy v

/-- Left boundary value of `opT d T (fderiv ℝ (opG F f g) yStar v)` at a strong solution `yStar`
in terms of `tailIntegralCLM`. -/
theorem evalLeftL_opT_fderiv_opG_of_isStrongSolution {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T}
    (hy : IsStrongSolution F f g yStar) (v : EnergySpace d T) :
    evalLeftL (opT d T (fderiv ℝ (opG (d := d) (T := T) F f g) yStar v)) =
      -evalLeftL (tailIntegralCLM d T
        (mulContOpL2 d T (adjJacobianCont F (hF.of_le (by norm_num)) yStar)
          (linResidCLM F (hF.of_le (by norm_num)) yStar v))) := by
  have hres : residualL2 F f yStar = 0 := ((isStrongSolution_iff_residualL2 F f g yStar).mp hy).2
  rw [evalLeftL_opT, fderiv_opG_eq hF, opGDeriv_snd,
    adjJacobianResidDeriv_of_residualL2_eq_zero hF hres]
  rfl

/-- Explicit integral formula for the left boundary value of
`opT d T (fderiv ℝ (opG F f g) yStar v)` at a strong solution `yStar`. -/
theorem evalLeftL_opT_fderiv_opG_of_isStrongSolution_eq_integral {F : State d → State d}
    (hF : ContDiff ℝ 2 F) {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T}
    (hy : IsStrongSolution F f g yStar) (v : EnergySpace d T) :
    evalLeftL (opT d T (fderiv ℝ (opG (d := d) (T := T) F f g) yStar v)) =
      -∫ s in (0 : ℝ)..T, ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt yStar s))
        (weakDerivL v s - fderiv ℝ F (evalExt yStar s) (evalExt v s)) := by
  rw [evalLeftL_opT, fderiv_opG_snd_of_isStrongSolution hF hy v]

/-- Pointwise trace formula for `w = opT d T (fderiv ℝ (opG F f g) yStar v)` at a strong solution
`yStar`, matching the explicit double-integral expansion in Appendix A. -/
theorem evalAtL_opT_fderiv_opG_of_isStrongSolution {F : State d → State d} (hF : ContDiff ℝ 2 F)
    {f : StateL2 d T} {g : State d} {yStar : EnergySpace d T}
    (hy : IsStrongSolution F f g yStar) (v : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    evalAtL t (opT d T (fderiv ℝ (opG (d := d) (T := T) F f g) yStar v)) =
      -(∫ s in (0 : ℝ)..(t : ℝ), fderiv ℝ F (evalExt yStar s) (evalExt v s)) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          ∫ τ in s..T, ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt yStar τ))
            (weakDerivL v τ - fderiv ℝ F (evalExt yStar τ) (evalExt v τ))) -
        ∫ s in (0 : ℝ)..T, ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt yStar s))
          (weakDerivL v s - fderiv ℝ F (evalExt yStar s) (evalExt v s)) := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  let q := mulContOpL2 d T (adjJacobianCont F hF1 yStar) (linResidCLM F hF1 yStar v)
  let ψ := tailIntegralCLM d T q
  rw [evalAtL_opT, fderiv_opG_snd_of_isStrongSolution hF hy v]
  have hint_ae := intervalIntegral_congr_Ioo le_rfl t.2.1 t.2.2
    (fderiv_opG_fst_of_isStrongSolution_ae_eq hF hy v)
  have hint1 : IntervalIntegrable
      (fun s ↦ -(fderiv ℝ F (evalExt yStar s) (evalExt v s))) volume 0 (t : ℝ) :=
    (((hF1.continuous_fderiv_apply one_ne_zero).comp
      ((continuous_evalExt yStar).prodMk (continuous_evalExt v))).neg).intervalIntegrable 0 (t : ℝ)
  have htail_eq : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
      (∫ τ in s..T, ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt yStar τ))
        (weakDerivL v τ - fderiv ℝ F (evalExt yStar τ) (evalExt v τ))) =
      evalExt ψ s := fun s hs ↦ by
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
    rw [evalExt_of_mem ψ hsT, evalAtL_tailIntegralCLM]
    exact (intervalIntegral_congr_Ioo hsT.1 hsT.2 le_rfl (adjLinResid_ae_eq hF1 yStar v)).symm
  have hint2 : IntervalIntegrable
      (fun s ↦ ∫ τ in s..T, ContinuousLinearMap.adjoint (fderiv ℝ F (evalExt yStar τ))
        (weakDerivL v τ - fderiv ℝ F (evalExt yStar τ) (evalExt v τ))) volume 0 (t : ℝ) := by
    refine ((continuous_evalExt ψ).intervalIntegrable 0 (t : ℝ)).congr fun s hs ↦ ?_
    rw [uIoc_of_le t.2.1] at hs
    exact (htail_eq s ⟨hs.1.le, hs.2⟩).symm
  rw [hint_ae, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_neg]
  abel

end ExplicitDerivative

/-! ### 5. Condition `(C3)` Factorization through `OpZ d T` -/

section ConditionC3

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

private abbrev PairState (d : ℕ) := WithLp 2 (State d × State d)

private lemma memLp_pairWeakDeriv (u v : EnergySpace d T) :
    MemLp (fun t ↦ (WithLp.toLp 2 (weakDerivL u t, weakDerivL v t) : PairState d)) 2
      (volume.restrict (Ioo (0 : ℝ) T)) := by
  let e : State d × State d →L[ℝ] PairState d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (State d) (State d)).symm.toContinuousLinearMap
  have hmeas : AEStronglyMeasurable
      (fun t ↦ (WithLp.toLp 2 (weakDerivL u t, weakDerivL v t) : PairState d))
      (volume.restrict (Ioo (0 : ℝ) T)) :=
    e.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (weakDerivL u)).prodMk (Lp.aestronglyMeasurable (weakDerivL v)))
  refine ((Lp.memLp (weakDerivL u)).norm.add (Lp.memLp (weakDerivL v)).norm).mono' hmeas
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  have hsq : ‖(WithLp.toLp 2 (weakDerivL u t, weakDerivL v t) : PairState d)‖ ^ 2 ≤
      (‖weakDerivL u t‖ + ‖weakDerivL v t‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖weakDerivL u t‖ ^ 2 + ‖weakDerivL v t‖ ^ 2 ≤ (‖weakDerivL u t‖ + ‖weakDerivL v t‖) ^ 2
    nlinarith [norm_nonneg (weakDerivL u t), norm_nonneg (weakDerivL v t)]
  nlinarith [norm_nonneg (WithLp.toLp 2 (weakDerivL u t, weakDerivL v t) : PairState d),
    norm_nonneg (weakDerivL u t), norm_nonneg (weakDerivL v t)]

private def pairEnergy (u v : EnergySpace d T) : IntervalEnergySpace (PairState d) 0 T :=
  volterraPrimitiveLIE (WithLp.toLp 2
    ((memLp_pairWeakDeriv u v).toLp _, WithLp.toLp 2 (evalLeftL u, evalLeftL v)))

private lemma weakDerivL_pairEnergy_ae_eq (u v : EnergySpace d T) :
    (weakDerivL (pairEnergy u v) : ℝ → PairState d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ WithLp.toLp 2 (weakDerivL u t, weakDerivL v t) := by
  rw [pairEnergy, weakDerivL_volterraPrimitiveLIE]
  exact (memLp_pairWeakDeriv u v).coeFn_toLp

private lemma toContinuousMapL_pairEnergy_apply (u v : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    toContinuousMapL (pairEnergy u v) t =
      WithLp.toLp 2 (toContinuousMapL u t, toContinuousMapL v t) := by
  have hT : (0 : ℝ) < T := Fact.out
  have hInt : IntervalIntegrable ((memLp_pairWeakDeriv u v).toLp _) volume 0 (t : ℝ) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    have h0T : IntervalIntegrable ((memLp_pairWeakDeriv u v).toLp _) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2
        ((Lp.memLp ((memLp_pairWeakDeriv u v).toLp _)).integrable one_le_two)
    exact h0T.mono_set (by
      rw [uIcc_of_le hT.le]; exact Set.uIcc_subset_Icc (left_mem_Icc.mpr hT.le) t.2)
  rw [pairEnergy, toContinuousMapL_volterraPrimitiveLIE_apply]
  apply WithLp.ofLp_injective
  ext1
  · change (WithLp.fstL 2 ℝ (State d) (State d))
      (WithLp.toLp 2 (evalLeftL u, evalLeftL v) +
        ∫ s in (0 : ℝ)..(t : ℝ), ((memLp_pairWeakDeriv u v).toLp _) s) = toContinuousMapL u t
    rw [map_add, ← (WithLp.fstL 2 ℝ (State d) (State d)).intervalIntegral_comp_comm hInt]
    have hfst : ∫ s in (0 : ℝ)..(t : ℝ),
        (WithLp.fstL 2 ℝ (State d) (State d)) (((memLp_pairWeakDeriv u v).toLp _) s) =
        ∫ s in (0 : ℝ)..(t : ℝ), weakDerivL u s :=
      intervalIntegral_congr_Ioo le_rfl t.2.1 t.2.2
        ((memLp_pairWeakDeriv u v).coeFn_toLp.mono fun s hs ↦ by dsimp only; rw [hs]; rfl)
    rw [hfst, ← evalAtL_eq_toContinuousMapL_apply, evalAtL_eq_evalLeftL_add_integral]; rfl
  · change (WithLp.sndL 2 ℝ (State d) (State d))
      (WithLp.toLp 2 (evalLeftL u, evalLeftL v) +
        ∫ s in (0 : ℝ)..(t : ℝ), ((memLp_pairWeakDeriv u v).toLp _) s) = toContinuousMapL v t
    rw [map_add, ← (WithLp.sndL 2 ℝ (State d) (State d)).intervalIntegral_comp_comm hInt]
    have hsnd : ∫ s in (0 : ℝ)..(t : ℝ),
        (WithLp.sndL 2 ℝ (State d) (State d)) (((memLp_pairWeakDeriv u v).toLp _) s) =
        ∫ s in (0 : ℝ)..(t : ℝ), weakDerivL v s :=
      intervalIntegral_congr_Ioo le_rfl t.2.1 t.2.2
        ((memLp_pairWeakDeriv u v).coeFn_toLp.mono fun s hs ↦ by dsimp only; rw [hs]; rfl)
    rw [hsnd, ← evalAtL_eq_toContinuousMapL_apply, evalAtL_eq_evalLeftL_add_integral]; rfl

private lemma contDiff_one_jacEval (F : State d → State d) (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun p : PairState d ↦ fderiv ℝ F p.fst p.snd) :=
  ((hF.fderiv_right (by norm_num)).comp
    (WithLp.fstL 2 ℝ (State d) (State d)).contDiff).clm_apply
    (WithLp.sndL 2 ℝ (State d) (State d)).contDiff

private lemma fderiv_jacEval_apply (F : State d → State d) (hF : ContDiff ℝ 2 F)
    (p q : PairState d) :
    fderiv ℝ (fun r : PairState d ↦ fderiv ℝ F r.fst r.snd) p q =
      fderiv ℝ F p.fst q.snd + fderiv ℝ (fderiv ℝ F) p.fst q.fst p.snd := by
  have hc : HasFDerivAt (fun r : PairState d ↦ fderiv ℝ F r.fst)
      ((fderiv ℝ (fderiv ℝ F) p.fst).comp (WithLp.fstL 2 ℝ (State d) (State d))) p :=
    ((hF.fderiv_right (by norm_num)).differentiable one_ne_zero p.fst).hasFDerivAt.comp p
      (WithLp.fstL 2 ℝ (State d) (State d)).hasFDerivAt
  have hfd : fderiv ℝ (fun r : PairState d ↦ fderiv ℝ F r.fst r.snd) p =
      (fderiv ℝ F p.fst).comp (WithLp.sndL 2 ℝ (State d) (State d)) +
        ((fderiv ℝ (fderiv ℝ F) p.fst).comp (WithLp.fstL 2 ℝ (State d) (State d))).flip p.snd :=
    (hc.clm_apply (WithLp.sndL 2 ℝ (State d) (State d)).hasFDerivAt).fderiv
  rw [hfd]; rfl

private def jacActionH1Fun (F : State d → State d) (hF : ContDiff ℝ 2 F)
    (u v : EnergySpace d T) : EnergySpace d T :=
  compContDiff (pairEnergy u v) (contDiff_one_jacEval F hF)

private lemma toContinuousMapL_jacActionH1Fun_apply (F : State d → State d) (hF : ContDiff ℝ 2 F)
    (u v : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    toContinuousMapL (jacActionH1Fun F hF u v) t =
      fderiv ℝ F (toContinuousMapL u t) (toContinuousMapL v t) := by
  rw [jacActionH1Fun, toContinuousMapL_compContDiff_apply, toContinuousMapL_pairEnergy_apply]; rfl

private lemma norm_weakDerivL_le (u : EnergySpace d T) : ‖weakDerivL u‖ ≤ ‖u‖ := by
  have hsq : ‖weakDerivL u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]; linarith [sq_nonneg ‖evalLeftL u‖]
  nlinarith [norm_nonneg (weakDerivL u), norm_nonneg u]

private lemma norm_evalLeftL_le (u : EnergySpace d T) : ‖evalLeftL u‖ ≤ ‖u‖ := by
  have hsq : ‖evalLeftL u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq]; linarith [sq_nonneg ‖weakDerivL u‖]
  nlinarith [norm_nonneg (evalLeftL u), norm_nonneg u]

private lemma norm_jacActionH1Fun_le (F : State d → State d) (hF : ContDiff ℝ 2 F)
    (u : EnergySpace d T) :
    ∃ C : ℝ, ∀ v : EnergySpace d T, ‖jacActionH1Fun F hF u v‖ ≤ C * ‖v‖ := by
  have hT : (0 : ℝ) < T := Fact.out
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hDF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  obtain ⟨M₁₀, hM₁₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hF1.continuous_fderiv one_ne_zero).comp (continuous_evalExt u)).continuousOn
  obtain ⟨M₂₀, hM₂₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hDF1.continuous_fderiv one_ne_zero).comp (continuous_evalExt u)).continuousOn
  let M₁ : ℝ := max M₁₀ 0
  let M₂ : ℝ := max M₂₀ 0
  have hM₁ : ∀ t ∈ Icc (0 : ℝ) T, ‖fderiv ℝ F (evalExt u t)‖ ≤ M₁ :=
    fun t ht ↦ (hM₁₀ t ht).trans (le_max_left _ _)
  have hM₂ : ∀ t ∈ Icc (0 : ℝ) T, ‖fderiv ℝ (fderiv ℝ F) (evalExt u t)‖ ≤ M₂ :=
    fun t ht ↦ (hM₂₀ t ht).trans (le_max_left _ _)
  let C : ℝ := 2 * M₁ + 2 * M₂ * embContConst d T * ‖u‖
  have hC_nn : 0 ≤ C := by
    have := embContConst_nonneg (d := d) (T := T)
    have : 0 ≤ M₁ := le_max_right _ _
    have : 0 ≤ M₂ := le_max_right _ _
    positivity
  refine ⟨C, fun v ↦ ?_⟩
  have hleft_le : ‖evalLeftL (jacActionH1Fun F hF u v)‖ ≤ M₁ * ‖v‖ := by
    rw [evalLeftL_eq_toContinuousMapL_apply, toContinuousMapL_jacActionH1Fun_apply,
      ← evalLeftL_eq_toContinuousMapL_apply, ← evalLeftL_eq_toContinuousMapL_apply,
      ← evalExt_at_zero u]
    exact ((fderiv ℝ F (evalExt u 0)).le_opNorm _).trans
      (mul_le_mul (hM₁ 0 (left_mem_Icc.mpr hT.le)) (norm_evalLeftL_le v)
        (norm_nonneg _) (le_max_right _ _))
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hderiv_sq : ‖weakDerivL (jacActionH1Fun F hF u v)‖ ^ 2 ≤
      2 * M₁ ^ 2 * ‖v‖ ^ 2 + 2 * (M₂ * embContConst d T * ‖u‖) ^ 2 * ‖v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hint_lhs : Integrable (fun t ↦ ‖weakDerivL (jacActionH1Fun F hF u v) t‖ ^ 2) μ :=
      (Lp.memLp (weakDerivL (jacActionH1Fun F hF u v))).integrable_norm_pow two_ne_zero
    have hint_rhs : Integrable
        (fun t ↦ 2 * M₁ ^ 2 * ‖weakDerivL v t‖ ^ 2 +
          2 * (M₂ * embContConst d T * ‖v‖) ^ 2 * ‖weakDerivL u t‖ ^ 2) μ :=
      (((Lp.memLp (weakDerivL v)).integrable_norm_pow two_ne_zero).const_mul _).add
        (((Lp.memLp (weakDerivL u)).integrable_norm_pow two_ne_zero).const_mul _)
    have hae_le : (fun t ↦ ‖weakDerivL (jacActionH1Fun F hF u v) t‖ ^ 2) ≤ᵐ[μ]
        fun t ↦ 2 * M₁ ^ 2 * ‖weakDerivL v t‖ ^ 2 +
          2 * (M₂ * embContConst d T * ‖v‖) ^ 2 * ‖weakDerivL u t‖ ^ 2 := by
      filter_upwards [weakDerivL_compContDiff_ae_eq (pairEnergy u v) (contDiff_one_jacEval F hF),
        weakDerivL_pairEnergy_ae_eq u v, ae_restrict_mem measurableSet_Ioo]
        with t hw hpair htIoo
      have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self htIoo
      rw [jacActionH1Fun, hw, hpair, toContinuousMapL_pairEnergy_apply, fderiv_jacEval_apply F hF]
      change ‖fderiv ℝ F (toContinuousMapL u (Set.projIcc (0 : ℝ) T hT.le t)) (weakDerivL v t) +
        fderiv ℝ (fderiv ℝ F) (toContinuousMapL u (Set.projIcc (0 : ℝ) T hT.le t))
          (weakDerivL u t) (toContinuousMapL v (Set.projIcc (0 : ℝ) T hT.le t))‖ ^ 2 ≤ _
      have hu_eq : toContinuousMapL u (Set.projIcc (0 : ℝ) T hT.le t) = evalExt u t := by
        rw [evalExt_def, evalAtL_eq_toContinuousMapL_apply]
      have hv_eq : toContinuousMapL v (Set.projIcc (0 : ℝ) T hT.le t) = evalExt v t := by
        rw [evalExt_def, evalAtL_eq_toContinuousMapL_apply]
      rw [hu_eq, hv_eq]
      let a := M₁ * ‖weakDerivL v t‖
      let b := (M₂ * embContConst d T * ‖v‖) * ‖weakDerivL u t‖
      have h1 : ‖fderiv ℝ F (evalExt u t) (weakDerivL v t)‖ ≤ a :=
        ((fderiv ℝ F (evalExt u t)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hM₁ t htIcc) (norm_nonneg _))
      have h2 : ‖fderiv ℝ (fderiv ℝ F) (evalExt u t) (weakDerivL u t) (evalExt v t)‖ ≤ b := by
        calc ‖fderiv ℝ (fderiv ℝ F) (evalExt u t) (weakDerivL u t) (evalExt v t)‖
            ≤ ‖fderiv ℝ (fderiv ℝ F) (evalExt u t) (weakDerivL u t)‖ * ‖evalExt v t‖ :=
              (fderiv ℝ (fderiv ℝ F) (evalExt u t) (weakDerivL u t)).le_opNorm _
          _ ≤ (M₂ * ‖weakDerivL u t‖) * (embContConst d T * ‖v‖) :=
              mul_le_mul (((fderiv ℝ (fderiv ℝ F) (evalExt u t)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hM₂ t htIcc) (norm_nonneg _)))
                (norm_evalExt_le_embContConst v t) (norm_nonneg _)
                (mul_nonneg (le_max_right _ _) (norm_nonneg _))
          _ = b := by ring
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h1 h2)) 2
      have hab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      calc _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := hsq_le.trans hab
        _ = 2 * M₁ ^ 2 * ‖weakDerivL v t‖ ^ 2 +
              2 * (M₂ * embContConst d T * ‖v‖) ^ 2 * ‖weakDerivL u t‖ ^ 2 := by
            dsimp only [a, b]; ring
    calc ∫ t, ‖weakDerivL (jacActionH1Fun F hF u v) t‖ ^ 2 ∂μ
        ≤ ∫ t, (2 * M₁ ^ 2 * ‖weakDerivL v t‖ ^ 2 +
            2 * (M₂ * embContConst d T * ‖v‖) ^ 2 * ‖weakDerivL u t‖ ^ 2) ∂μ :=
          integral_mono_ae hint_lhs hint_rhs hae_le
      _ = 2 * M₁ ^ 2 * ‖weakDerivL v‖ ^ 2 +
            2 * (M₂ * embContConst d T * ‖v‖) ^ 2 * ‖weakDerivL u‖ ^ 2 := by
          rw [integral_add
            (((Lp.memLp (weakDerivL v)).integrable_norm_pow two_ne_zero).const_mul _)
            (((Lp.memLp (weakDerivL u)).integrable_norm_pow two_ne_zero).const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq]
      _ ≤ 2 * M₁ ^ 2 * ‖v‖ ^ 2 + 2 * (M₂ * embContConst d T * ‖v‖) ^ 2 * ‖u‖ ^ 2 := by
          have := norm_weakDerivL_le u
          have := norm_weakDerivL_le v
          gcongr
      _ = 2 * M₁ ^ 2 * ‖v‖ ^ 2 + 2 * (M₂ * embContConst d T * ‖u‖) ^ 2 * ‖v‖ ^ 2 := by ring
  have hsq_total : ‖jacActionH1Fun F hF u v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [norm_sq_eq]
    have hleft_sq : ‖evalLeftL (jacActionH1Fun F hF u v)‖ ^ 2 ≤ M₁ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hleft_le 2
    have hC_sq : 3 * M₁ ^ 2 + 2 * (M₂ * embContConst d T * ‖u‖) ^ 2 ≤ C ^ 2 := by
      have : 0 ≤ M₁ := le_max_right _ _
      have : 0 ≤ M₂ := le_max_right _ _
      have : 0 ≤ embContConst d T := embContConst_nonneg
      have hb_nn : 0 ≤ M₂ * embContConst d T * ‖u‖ := by positivity
      dsimp only [C]; nlinarith
    calc ‖weakDerivL (jacActionH1Fun F hF u v)‖ ^ 2 + ‖evalLeftL (jacActionH1Fun F hF u v)‖ ^ 2
        ≤ (3 * M₁ ^ 2 + 2 * (M₂ * embContConst d T * ‖u‖) ^ 2) * ‖v‖ ^ 2 := by linarith
      _ ≤ C ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)
      _ = (C * ‖v‖) ^ 2 := by ring
  nlinarith [norm_nonneg (jacActionH1Fun F hF u v), mul_nonneg hC_nn (norm_nonneg v)]

/-- Continuous linear lift `v ↦ (t ↦ DF(u(t))(v(t)))` from `EnergySpace d T` into
`EnergySpace d T` for `C²` vector fields `F`. -/
def jacActionH1 (F : State d → State d) (hF : ContDiff ℝ 2 F) (u : EnergySpace d T) :
    EnergySpace d T →L[ℝ] EnergySpace d T :=
  LinearMap.mkContinuous
    { toFun := jacActionH1Fun F hF u
      map_add' := fun v₁ v₂ ↦ by
        apply toContinuousMapL_injective
        refine ContinuousMap.ext fun t ↦ ?_
        rw [toContinuousMapL_jacActionH1Fun_apply, map_add, ContinuousMap.add_apply, map_add,
          map_add, ContinuousMap.add_apply, toContinuousMapL_jacActionH1Fun_apply,
          toContinuousMapL_jacActionH1Fun_apply]
      map_smul' := fun c v ↦ by
        apply toContinuousMapL_injective
        refine ContinuousMap.ext fun t ↦ ?_
        rw [toContinuousMapL_jacActionH1Fun_apply, RingHom.id_apply, map_smul,
          ContinuousMap.smul_apply, map_smul, map_smul, ContinuousMap.smul_apply,
          toContinuousMapL_jacActionH1Fun_apply] }
    (Classical.choose (norm_jacActionH1Fun_le F hF u))
    (Classical.choose_spec (norm_jacActionH1Fun_le F hF u))

/-- Pointwise trace formula for `jacActionH1 F hF u v`. -/
@[simp]
theorem toContinuousMapL_jacActionH1_apply (F : State d → State d) (hF : ContDiff ℝ 2 F)
    (u v : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    toContinuousMapL (jacActionH1 F hF u v) t =
      fderiv ℝ F (toContinuousMapL u t) (toContinuousMapL v t) :=
  toContinuousMapL_jacActionH1Fun_apply F hF u v t

/-- Pointwise `evalAtL` formula for `jacActionH1 F hF u v`. -/
theorem evalAtL_jacActionH1 (F : State d → State d) (hF : ContDiff ℝ 2 F)
    (u v : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    evalAtL t (jacActionH1 F hF u v) = fderiv ℝ F (evalAtL t u) (evalAtL t v) := by
  simp only [evalAtL_eq_toContinuousMapL_apply, toContinuousMapL_jacActionH1_apply]

/-- Left boundary value formula for `jacActionH1 F hF u v`. -/
theorem evalLeftL_jacActionH1 (F : State d → State d) (hF : ContDiff ℝ 2 F)
    (u v : EnergySpace d T) :
    evalLeftL (jacActionH1 F hF u v) = fderiv ℝ F (evalLeftL u) (evalLeftL v) := by
  simp only [evalLeftL_eq_toContinuousMapL_apply, toContinuousMapL_jacActionH1_apply]

/-- Compatibility of `jacActionH1` with `toL2L` and `jacL2CLM`. -/
theorem toL2L_jacActionH1 (F : State d → State d) (hF : ContDiff ℝ 2 F)
    (u v : EnergySpace d T) :
    toL2L (jacActionH1 F hF u v) = jacL2CLM F (hF.of_le (by norm_num)) u v := by
  apply Lp.ext
  filter_upwards [toL2L_ae_eq_toContinuousMapL (jacActionH1 F hF u v),
    jacL2CLM_ae_eq (hF.of_le (by norm_num)) u v] with t h1 h2
  rw [h1, h2, toContinuousMapL_jacActionH1_apply, evalExt_def, evalExt_def,
    evalAtL_eq_toContinuousMapL_apply, evalAtL_eq_toContinuousMapL_apply]

/-- `OpZ`-valued lift of the Fréchet derivative of `opG F f g` at `u` for `C²` vector fields
`F`. -/
def opGDerivZ (F : State d → State d) (hF : ContDiff ℝ 2 F) (f : StateL2 d T)
    (u : EnergySpace d T) : EnergySpace d T →L[ℝ] OpZ d T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EnergySpace d T) (State d)).symm.toContinuousLinearMap.comp
    ((-jacActionH1 F hF u - (tailIntegralCLM d T).comp (adjJacobianResidDeriv F hF f u)).prod
      (-evalLeftL.comp ((tailIntegralCLM d T).comp (adjJacobianResidDeriv F hF f u))))

/-- Unfolding identity for `opGDerivZ`. -/
theorem opGDerivZ_def (F : State d → State d) (hF : ContDiff ℝ 2 F) (f : StateL2 d T)
    (u : EnergySpace d T) :
    opGDerivZ F hF f u =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EnergySpace d T)
          (State d)).symm.toContinuousLinearMap.comp
        ((-jacActionH1 F hF u - (tailIntegralCLM d T).comp (adjJacobianResidDeriv F hF f u)).prod
          (-evalLeftL.comp ((tailIntegralCLM d T).comp (adjJacobianResidDeriv F hF f u)))) := by
  rfl

/-- First coordinate of `opGDerivZ F hF f u v`. -/
@[simp]
theorem opGDerivZ_fst (F : State d → State d) (hF : ContDiff ℝ 2 F) (f : StateL2 d T)
    (u v : EnergySpace d T) :
    (opGDerivZ F hF f u v).fst =
      -jacActionH1 F hF u v - tailIntegralCLM d T (adjJacobianResidDeriv F hF f u v) := by rfl

/-- Second coordinate of `opGDerivZ F hF f u v`. -/
@[simp]
theorem opGDerivZ_snd (F : State d → State d) (hF : ContDiff ℝ 2 F) (f : StateL2 d T)
    (u v : EnergySpace d T) :
    (opGDerivZ F hF f u v).snd =
      -evalLeftL (tailIntegralCLM d T (adjJacobianResidDeriv F hF f u v)) := by rfl

/-- Explicit Condition `(C3)` factorization:
`fderiv ℝ (opG F f g) u = (embZY d T).comp (opGDerivZ F hF f u)`. -/
theorem fderiv_opG_eq_embZY_comp {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (g : State d) (u : EnergySpace d T) :
    fderiv ℝ (opG (d := d) (T := T) F f g) u = (embZY d T).comp (opGDerivZ F hF f u) := by
  rw [fderiv_opG_eq hF]
  ext1 v
  apply WithLp.ofLp_injective
  ext1
  · change (opGDeriv F hF f u v).fst = ((embZY d T) (opGDerivZ F hF f u v)).fst
    rw [opGDeriv_fst, embZY_fst, opGDerivZ_fst, map_sub, map_neg, toL2L_jacActionH1]
  · change (opGDeriv F hF f u v).snd = ((embZY d T) (opGDerivZ F hF f u v)).snd
    rw [opGDeriv_snd, embZY_snd, opGDerivZ_snd]

/-- Condition `(C3)`: for every `u ∈ EnergySpace d T`, the Fréchet derivative
`fderiv ℝ (opG F f g) u` factors continuously through the compact embedding `embZY d T`. -/
theorem exists_fderiv_opG_comp_embZY {F : State d → State d} (hF : ContDiff ℝ 2 F)
    (f : StateL2 d T) (g : State d) (u : EnergySpace d T) :
    ∃ DGZ : EnergySpace d T →L[ℝ] OpZ d T,
      fderiv ℝ (opG (d := d) (T := T) F f g) u = (embZY d T).comp DGZ :=
  ⟨opGDerivZ F hF f u, fderiv_opG_eq_embZY_comp hF f g u⟩

end ConditionC3

end Papers.arxiv_2109_15133

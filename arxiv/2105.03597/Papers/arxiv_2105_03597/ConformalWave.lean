/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peibiao Zhao, Uday Chand De, Bülent Ünal,
   Krishnendu De, "Sufficient conditions for a pseudosymmetric spacetime to be a perfect fluid
   spacetime", arXiv:2105.03597 (v1), https://arxiv.org/abs/2105.03597, DOI:
   https://doi.org/10.1142/S0219887821502170. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03597.Defs

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Conformally Flat Chaki Pseudosymmetric pp-Wave Spacetime for `arXiv:2105.03597v1`

Constructs the conformally flat Chaki pseudosymmetric pp-wave metric
`g_pp(x)(u, v) = (1 / 2) * e^{4 x₀} * (x₂² + x₃²) * u₀ v₀ + u₀ v₁ + u₁ v₀ + u₂ v₂ + u₃ v₃`
on `EuclideanSpace ℝ (Fin 4)` (Theorem 2 counterexample and repaired Section 5 `(PS)_4` witness).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module QuadraticMap Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2105_03597

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
local notation "TS4" => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

/-! ### 1. Metric, Pseudo-Orthonormal Frame, Lorentzian Signature, and Time Orientation -/

private def projE4 (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i
private def ppSign4 : Fin 4 → ℝ := ![-1, 1, 1, 1]
private lemma ppSign4_sq (i : Fin 4) : ppSign4 i ^ 2 = 1 := by fin_cases i <;> norm_num [ppSign4]
private lemma hasFDerivAt_coord (i : Fin 4) (x : E4) :
    HasFDerivAt (fun y : E4 ↦ y i) (projE4 i) x := by
  simpa only [projE4, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).hasFDerivAt (x := x)

/-- Scalar pp-wave profile `H(x) = (1 / 2) * e^{4 x₀} * (x₂² + x₃²)` on `ℝ⁴`. -/
def conformalWaveProfile (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (4 * x 0) * (x 2 ^ 2 + x 3 ^ 2)
theorem conformalWaveProfile_def (x : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveProfile x = (1 / 2 : ℝ) * Real.exp (4 * x 0) * (x 2 ^ 2 + x 3 ^ 2) := by rfl
@[simp, grind =] theorem conformalWaveProfile_apply (x : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveProfile x = (1 / 2 : ℝ) * Real.exp (4 * x 0) * (x 2 ^ 2 + x 3 ^ 2) := by rfl

private def conformalWaveBilinCLM (x : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  conformalWaveProfile x • (projE4 0).smulRight (projE4 0) +
    ((projE4 0).smulRight (projE4 1) + (projE4 1).smulRight (projE4 0)) +
    (projE4 2).smulRight (projE4 2) + (projE4 3).smulRight (projE4 3)
private lemma conformalWaveBilinCLM_apply (x u v : E4) : conformalWaveBilinCLM x u v =
    conformalWaveProfile x * (u 0 * v 0) + (u 0 * v 1 + u 1 * v 0) + u 2 * v 2 + u 3 * v 3 := by
  simp [conformalWaveBilinCLM, projE4]
private lemma conformalWaveBilinCLM_isSymm (x : E4) :
    (conformalWaveBilinCLM x).toBilinForm.IsSymm := ⟨fun u v ↦ by
  simp only [ContinuousLinearMap.toBilinForm_apply, conformalWaveBilinCLM_apply]; ring⟩
private lemma conformalWaveBilinCLM_nondegenerate (x : E4) :
    (conformalWaveBilinCLM x).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : E4, (∀ v, (conformalWaveBilinCLM x).toBilinForm u v = 0) → u = 0 := by
    intro u hu; have h (i : Fin 4) := hu (EuclideanSpace.single i 1)
    simp only [ContinuousLinearMap.toBilinForm_apply, conformalWaveBilinCLM_apply,
      PiLp.single_apply] at h
    have h0 : u 0 = 0 := (by simpa using h 1)
    ext i; fin_cases i
    exacts [h0, by simpa [h0] using h 0, by simpa using h 2, by simpa using h 3]
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [(conformalWaveBilinCLM_isSymm x).eq]; exact hv u⟩
private lemma contDiff_conformalWaveProfile : ContDiff ℝ ∞ conformalWaveProfile :=
  (contDiff_const.mul ((contDiff_const.mul (projE4 0).contDiff).exp)).mul
    (((projE4 2).contDiff.pow 2).add ((projE4 3).contDiff.pow 2))
private lemma contMDiff_conformalWaveBilinCLM :
    let A : (x : E4) → TS4 x →L[ℝ] TS4 x →L[ℝ] ℝ := fun x ↦ conformalWaveBilinCLM x
    ContMDiff I4 ((I4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ) x (A x)) := by
  intro A
  refine (TauCeti.Manifold.contMDiff_hom_iff (V := TS4) (W := fun y ↦ TS4 y →L[ℝ] ℝ) A).2
    fun X hX ↦ (TauCeti.Manifold.contMDiff_hom_iff
      (V := TS4) (W := Bundle.Trivial E4 ℝ) (fun y ↦ A y (X y))).2 fun Y hY ↦ ?_
  let X' : E4 → E4 := X; let Y' : E4 → E4 := Y
  have hX' := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX
  have hY' := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hY
  have hc (W : E4 → E4) (hW : ContDiff ℝ ∞ W) (i : Fin 4) := (projE4 i).contDiff.comp hW
  have hf : ContDiff ℝ ∞ (fun x ↦ A x (X x) (Y x)) := by
    rw [show (fun x ↦ A x (X x) (Y x)) = fun x ↦ conformalWaveProfile x * (X' x 0 * Y' x 0) +
        (X' x 0 * Y' x 1 + X' x 1 * Y' x 0) + X' x 2 * Y' x 2 + X' x 3 * Y' x 3 from
      funext fun x ↦ conformalWaveBilinCLM_apply x (X' x) (Y' x)]
    exact (((contDiff_conformalWaveProfile.mul ((hc X' hX' 0).mul (hc Y' hY' 0))).add
      (((hc X' hX' 0).mul (hc Y' hY' 1)).add ((hc X' hX' 1).mul (hc Y' hY' 0)))).add
      ((hc X' hX' 2).mul (hc Y' hY' 2))).add ((hc X' hX' 3).mul (hc Y' hY' 3))
  intro x; rw [contMDiffAt_totalSpace_iff]; exact ⟨contMDiffAt_id, hf.contMDiff.contMDiffAt⟩

/-- Conformally flat pp-wave metric
`g_pp = H(x) dx₀² + 2 dx₀ dx₁ + dx₂² + dx₃²` on `EuclideanSpace ℝ (Fin 4)`. -/
def conformalWaveMetric : ContMDiffNondegenerateMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) where
  toContMDiffSection := ⟨fun x ↦ conformalWaveBilinCLM x, contMDiff_conformalWaveBilinCLM⟩
  symm x := conformalWaveBilinCLM_isSymm x
  nondegenerate x := conformalWaveBilinCLM_nondegenerate x
theorem conformalWaveMetric_def (x u v : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveMetric x u v = conformalWaveProfile x * (u 0 * v 0) +
      (u 0 * v 1 + u 1 * v 0) + u 2 * v 2 + u 3 * v 3 := conformalWaveBilinCLM_apply x u v
@[simp, grind =] theorem conformalWaveMetric_apply (x u v : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveMetric x u v = conformalWaveProfile x * (u 0 * v 0) +
      (u 0 * v 1 + u 1 * v 0) + u 2 * v 2 + u 3 * v 3 := conformalWaveBilinCLM_apply x u v

local notation "ppLC" => conformalWaveMetric.leviCivitaConnection
local notation "ppRm" => conformalWaveMetric.riemannTensor conformalWaveMetric.leviCivitaConnection

private def coordVecE (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private def coordVec (i : Fin 4) (x : E4) : TS4 x := coordVecE i
private def coordBasis (x : E4) : Module.Basis (Fin 4) ℝ (TS4 x) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
private lemma coordBasis_apply (x : E4) (i : Fin 4) : coordBasis x i = coordVec i x := by
  change (EuclideanSpace.basisFun (Fin 4) ℝ i : E4) = coordVecE i
  simp [coordVecE, EuclideanSpace.basisFun_apply]
private lemma contMDiff_coordVec (i : Fin 4) : CMDiff ∞ (T% (coordVec i)) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
private lemma mdifferentiableAt_coordVec (i : Fin 4) (x : E4) : MDiffAt (T% (coordVec i)) x :=
  (contMDiff_coordVec i x).mdifferentiableAt (by simp)
private lemma mlieBracket_coordVec (i j : Fin 4) (x : E4) :
    mlieBracket I4 (coordVec i) (coordVec j) x = 0 :=
  VectorField.mlieBracket_const_model_space _ _ x
private def conformalWaveONFrameVec (i : Fin 4) (x : E4) : E4 := match i with
  | 0 => coordVecE 0 - ((conformalWaveProfile x + 1) / 2) • coordVecE 1
  | 1 => coordVecE 0 - ((conformalWaveProfile x - 1) / 2) • coordVecE 1
  | 2 => coordVecE 2 | 3 => coordVecE 3

/-- Global smooth pseudo-orthonormal frame `(e₀, e₁, e₂, e₃)` for `conformalWaveMetric` on `ℝ⁴`. -/
def conformalWaveONFrame (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := conformalWaveONFrameVec i x
theorem conformalWaveONFrame_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveONFrame i x = match i with
      | 0 => (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) -
          ((conformalWaveProfile x + 1) / 2) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : E4)
      | 1 => (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) -
          ((conformalWaveProfile x - 1) / 2) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) : E4)
      | 2 => (EuclideanSpace.single (2 : Fin 4) (1 : ℝ) : E4)
      | 3 => (EuclideanSpace.single (3 : Fin 4) (1 : ℝ) : E4) := by fin_cases i <;> rfl

/-- Each frame field `conformalWaveONFrame i` is globally `C^∞` on `ℝ⁴`. -/
theorem contMDiff_conformalWaveONFrame (i : Fin 4) : CMDiff ∞ (T% (conformalWaveONFrame i)) := by
  refine (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 ?_; fin_cases i
  · exact contDiff_const.sub
      (((contDiff_conformalWaveProfile.add contDiff_const).div_const 2).smul contDiff_const)
  · exact contDiff_const.sub
      (((contDiff_conformalWaveProfile.sub contDiff_const).div_const 2).smul contDiff_const)
  all_goals exact contDiff_const

/-- Pseudo-orthonormality of `conformalWaveONFrame` for `conformalWaveMetric`. -/
theorem conformalWaveMetric_onFrame (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    conformalWaveMetric x (conformalWaveONFrame i x) (conformalWaveONFrame j x) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  change conformalWaveBilinCLM x (conformalWaveONFrameVec i x) (conformalWaveONFrameVec j x) = _
  rw [conformalWaveBilinCLM_apply]
  fin_cases i <;> fin_cases j <;> simp [conformalWaveONFrameVec, coordVecE] <;> ring

/-- Pointwise linear independence of `conformalWaveONFrame` at every `x ∈ ℝ⁴`. -/
theorem linearIndependent_conformalWaveONFrame (x : EuclideanSpace ℝ (Fin 4)) :
    LinearIndependent ℝ (fun i : Fin 4 ↦ conformalWaveONFrame i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hj := congrArg (fun u ↦ conformalWaveMetric x u (conformalWaveONFrame j x)) hc
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul,
    conformalWaveMetric_onFrame, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, map_zero, _root_.zero_apply] at hj
  fin_cases j <;> simp at hj ⊢ <;> linarith

/-- Pointwise basis of `TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x` by `conformalWaveONFrame`. -/
def conformalWaveONBasis (x : EuclideanSpace ℝ (Fin 4)) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_conformalWaveONFrame x)
    (by simp [TauCeti.finrank_tangentSpace])
theorem conformalWaveONBasis_def (x : EuclideanSpace ℝ (Fin 4)) : conformalWaveONBasis x =
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_conformalWaveONFrame x)
      (by simp [TauCeti.finrank_tangentSpace]) := by rfl
@[simp, grind =] theorem conformalWaveONBasis_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    conformalWaveONBasis x i = conformalWaveONFrame i x := by simp [conformalWaveONBasis_def]

/-- Metric pairing table of `conformalWaveMetric` on `conformalWaveONBasis`. -/
theorem conformalWaveMetric_onBasis (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    conformalWaveMetric x (conformalWaveONBasis x i) (conformalWaveONBasis x j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  rw [conformalWaveONBasis_apply, conformalWaveONBasis_apply, conformalWaveMetric_onFrame]
private lemma conformalWaveMetric_onBasis_ppSign4 (x : E4) (i j : Fin 4) :
    conformalWaveMetric x (conformalWaveONBasis x i) (conformalWaveONBasis x j) =
      if i = j then ppSign4 i else 0 := by
  rw [conformalWaveMetric_onBasis]; fin_cases i <;> fin_cases j <;> simp [ppSign4]

/-- `conformalWaveMetric` is a globally smooth four-dimensional Lorentzian metric of signature
`(3, 1)`. -/
theorem isLorentzianMetric_conformalWaveMetric : IsLorentzianMetric 3 conformalWaveMetric := by
  refine isLorentzianMetric_of_signature_eq (x₀ := (0 : E4)) ?_
  let b := conformalWaveONBasis (0 : E4); let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₀ : QuadraticForm ℝ ((ℝ × ℝ × ℝ) × ℝ) := (Qsq.prod (Qsq.prod Qsq)).prod (-Qsq)
  let φ : ((ℝ × ℝ × ℝ) × ℝ) ≃ₗ[ℝ] TS4 (0 : E4) :=
    { toFun := fun v ↦ v.2 • b 0 + v.1.1 • b 1 + v.1.2.1 • b 2 + v.1.2.2 • b 3
      invFun := fun u ↦ ((b.repr u 1, b.repr u 2, b.repr u 3), b.repr u 0)
      map_add' := fun v w ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; module
      map_smul' := fun c v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul]
      left_inv := fun v ↦ by simp [Fin.reduceEq]
      right_inv := fun u ↦ by conv_rhs => rw [← b.sum_repr u]; simp only [Fin.sum_univ_four] }
  have he : ((conformalWaveMetric (0 : E4)).toBilinForm.toQuadraticMap).Equivalent Q₀ := by
    refine QuadraticMap.Equivalent.symm ⟨{ toLinearEquiv := φ, map_app' := fun w ↦ ?_ }⟩
    have hm (i j : Fin 4) : conformalWaveMetric 0 (b i) (b j) =
        if i = j then (if i = 0 then -1 else 1) else 0 := conformalWaveMetric_onBasis 0 i j
    rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply]
    change conformalWaveMetric 0 (w.2 • b 0 + w.1.1 • b 1 + w.1.2.1 • b 2 + w.1.2.2 • b 3)
        (w.2 • b 0 + w.1.1 • b 1 + w.1.2.1 • b 2 + w.1.2.2 • b 3) =
      (Qsq w.1.1 + (Qsq w.1.2.1 + Qsq w.1.2.2)) + -Qsq w.2
    simp only [map_add, map_smul, _root_.add_apply, smul_apply, smul_eq_mul, hm, ↓reduceIte,
      Fin.reduceEq, Qsq, QuadraticMap.sq_apply]; ring
  have hp := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp
    (fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr)
  have hpos1 : sigPos Qsq = 1 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hp.2)
    rw [hp.1, Module.finrank_self] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, he.sigPos_eq, QuadraticForm.sigPos_prod,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, sigPos_neg, hpos1, hp.1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, he.sigNeg_eq, QuadraticForm.sigNeg_prod,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, sigNeg_neg, hpos1, hp.1]

/-- Global future time orientation on `(ℝ⁴, conformalWaveMetric)` given by
`e₀ = ∂₀ - ((H(x) + 1) / 2) ∂₁`. -/
def conformalWaveTimeOrientation : TimeOrientation conformalWaveMetric where
  timeField := ⟨conformalWaveONFrame 0, contMDiff_conformalWaveONFrame 0⟩
  timelike x := by
    change conformalWaveMetric x (conformalWaveONFrame 0 x) (conformalWaveONFrame 0 x) < 0
    rw [conformalWaveMetric_onFrame]; norm_num
@[simp, grind =] theorem conformalWaveTimeOrientation_apply (x : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveTimeOrientation x = conformalWaveONFrame 0 x := by rfl

/-! ### 2. Exact Levi-Civita Connection and Curvature on Coordinate Basis -/

private lemma eq_of_forall_coordVec_eq {x : E4} {u v : TS4 x} (h : ∀ k : Fin 4,
    conformalWaveMetric x u (coordVec k x) = conformalWaveMetric x v (coordVec k x)) : u = v := by
  rw [← sub_eq_zero]; refine (conformalWaveMetric.nondegenerate x).1 _ fun w ↦ ?_
  rw [← (coordBasis x).sum_repr w]; simp only [map_sum, map_smul, smul_eq_mul, coordBasis_apply,
    map_sub, LinearMap.sub_apply, ContinuousLinearMap.toBilinForm_apply, h, sub_self, mul_zero,
    Finset.sum_const_zero]
private lemma mvfderiv_half_exp4_coord_coordVec (k m : Fin 4) (x : E4) :
    mvfderiv I4 (fun y : E4 ↦ (1 / 2 : ℝ) * Real.exp (4 * y 0) * y k) x (coordVec m x) =
      (if m = 0 then 2 * Real.exp (4 * x 0) * x k else 0) +
        (if m = k then (1 / 2 : ℝ) * Real.exp (4 * x 0) else 0) := by
  have hf : HasFDerivAt (fun y : E4 ↦ (1 / 2 : ℝ) * Real.exp (4 * y 0) * y k) _ x :=
    (((hasFDerivAt_coord 0 x).const_mul 4).exp.const_mul (1 / 2 : ℝ)).mul (hasFDerivAt_coord k x)
  rw [TauCeti.mvfderiv_eq_fderiv_apply, hf.fderiv]; change ((1 / 2 * Real.exp (4 * x 0)) • projE4 k
    + x k • (1 / 2 : ℝ) • Real.exp (4 * x 0) • (4 : ℝ) • projE4 0) (coordVecE m) = _
  simp only [_root_.add_apply, smul_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul,
    coordVecE, PiLp.single_apply]; fin_cases m <;> fin_cases k <;> simp <;> ring
private lemma mvfderiv_conformalWaveProfile_coordVec (m : Fin 4) (x : E4) :
    mvfderiv I4 conformalWaveProfile x (coordVec m x) = match m with
      | 0 => 4 * conformalWaveProfile x | 1 => 0
      | 2 => Real.exp (4 * x 0) * x 2 | 3 => Real.exp (4 * x 0) * x 3 := by
  have hf : HasFDerivAt conformalWaveProfile _ x :=
    (((hasFDerivAt_coord 0 x).const_mul 4).exp.const_mul (1 / 2 : ℝ)).mul
      (((hasFDerivAt_coord 2 x).pow 2).add ((hasFDerivAt_coord 3 x).pow 2))
  rw [TauCeti.mvfderiv_eq_fderiv_apply, hf.fderiv]; change ((1 / 2 * Real.exp (4 * x 0)) •
    ((2 • x 2 ^ (2 - 1)) • projE4 2 + (2 • x 3 ^ (2 - 1)) • projE4 3) + (x 2 ^ 2 + x 3 ^ 2) •
    (1 / 2 : ℝ) • Real.exp (4 * x 0) • (4 : ℝ) • projE4 0) (coordVecE m) = _
  simp only [_root_.add_apply, smul_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul, coordVecE,
    PiLp.single_apply, conformalWaveProfile_apply]; fin_cases m <;> simp <;> ring
private def ppConnCoord (i j : Fin 4) (x : E4) : TS4 x := match i, j with
  | 0, 0 => (2 * conformalWaveProfile x) • coordVec 1 x - ((1 / 2 : ℝ) * Real.exp (4 * x 0) * x 2)
      • coordVec 2 x - ((1 / 2 : ℝ) * Real.exp (4 * x 0) * x 3) • coordVec 3 x
  | 0, 2 | 2, 0 => ((1 / 2 : ℝ) * Real.exp (4 * x 0) * x 2) • coordVec 1 x
  | 0, 3 | 3, 0 => ((1 / 2 : ℝ) * Real.exp (4 * x 0) * x 3) • coordVec 1 x | _, _ => 0
private lemma conformalWaveMetric_coordVec (x : E4) (i j : Fin 4) :
    conformalWaveMetric x (coordVec i x) (coordVec j x) = match i, j with
      | 0, 0 => conformalWaveProfile x | 0, 1 | 1, 0 | 2, 2 | 3, 3 => 1 | _, _ => 0 := by
  change conformalWaveBilinCLM x (coordVecE i) (coordVecE j) = _
  rw [conformalWaveBilinCLM_apply]; fin_cases i <;> fin_cases j <;> simp [coordVecE]
private lemma leviCivitaConnection_coordVec (i j : Fin 4) (x : E4) :
    ppLC (coordVec j) x (coordVec i x) = ppConnCoord i j x := by
  refine eq_of_forall_coordVec_eq fun k ↦ ?_
  have hkos := conformalWaveMetric.two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_coordVec i x) (mdifferentiableAt_coordVec j x)
    (mdifferentiableAt_coordVec k x)
  have hpair (a b c : Fin 4) : mvfderiv I4 (fun y ↦ conformalWaveMetric y (coordVec a y)
      (coordVec b y)) x (coordVec c x) =
      if a = 0 ∧ b = 0 then mvfderiv I4 conformalWaveProfile x (coordVec c x) else 0 := by
    rw [show (fun y ↦ conformalWaveMetric y (coordVec a y) (coordVec b y)) = if a = 0 ∧ b = 0
        then conformalWaveProfile else fun _ ↦ conformalWaveMetric x (coordVec a x) (coordVec b x)
      from by ext y; fin_cases a <;> fin_cases b <;> simp [conformalWaveMetric_coordVec]]
    split_ifs <;> simp
  rw [ContMDiffNondegenerateMetric.koszul_apply, hpair j k i, hpair k i j, hpair i j k] at hkos
  simp_rw [mlieBracket_coordVec, map_zero, _root_.zero_apply, sub_zero] at hkos
  suffices h2 : 2 * conformalWaveMetric x (ppLC (coordVec j) x (coordVec i x)) (coordVec k x) =
      2 * conformalWaveMetric x (ppConnCoord i j x) (coordVec k x) by linarith
  rw [hkos]; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ppConnCoord,
    mvfderiv_conformalWaveProfile_coordVec, conformalWaveMetric_coordVec, map_sub, map_smul,
    _root_.sub_apply, smul_apply, smul_eq_mul, map_zero, _root_.zero_apply, add_zero, true_and,
    false_and, ↓reduceIte] <;> ring
private lemma leviCivitaConnection_smul_coordVec (c : E4 → ℝ) (hc : ContDiff ℝ ∞ c)
    (m i : Fin 4) (x : E4) : ppLC (fun y ↦ c y • coordVec m y) x (coordVec i x) =
    mvfderiv I4 c x (coordVec i x) • coordVec m x + c x • ppConnCoord i m x := by
  have hap : ppLC (fun y ↦ c y • coordVec m y) x (coordVec i x) = _ :=
    congrArg (fun L ↦ L (coordVec i x)) ((ppLC).isCovariantDerivativeOnUniv.leibniz
      (mdifferentiableAt_coordVec m x) ((hc.contMDiff.contMDiffAt (x := x)).mdifferentiableAt
      (by simp)) trivial)
  rw [hap]; simp only [_root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    leviCivitaConnection_coordVec, add_comm]
private def ppDConnCoord (i p q : Fin 4) (x : E4) : TS4 x :=
  let c := (1 / 2 : ℝ) * Real.exp (4 * x 0)
  let d2 := (if i = 0 then 2 * Real.exp (4 * x 0) * x 2 else 0) + (if i = 2 then c else 0)
  let d3 := (if i = 0 then 2 * Real.exp (4 * x 0) * x 3 else 0) + (if i = 3 then c else 0)
  let dH := match i with
    | 0 => 4 * conformalWaveProfile x | 1 => 0
    | 2 => Real.exp (4 * x 0) * x 2 | 3 => Real.exp (4 * x 0) * x 3
  match p, q with
  | 0, 0 => (2 * dH - (if i = 0 then (1 / 4 : ℝ) * Real.exp (8 * x 0) * (x 2 ^ 2 + x 3 ^ 2)
      else 0)) • coordVec 1 x - d2 • coordVec 2 x - d3 • coordVec 3 x
  | 0, 2 | 2, 0 => d2 • coordVec 1 x | 0, 3 | 3, 0 => d3 • coordVec 1 x | _, _ => 0
private lemma leviCivitaConnection_ppConnCoord (i p q : Fin 4) (x : E4) :
    ppLC (fun y ↦ ppConnCoord p q y) x (coordVec i x) = ppDConnCoord i p q x := by
  have hc1 : ContDiff ℝ ∞ ((2 : ℝ) • conformalWaveProfile) :=
    contDiff_const.smul contDiff_conformalWaveProfile
  have hc_half (k : Fin 4) :
      ContDiff ℝ ∞ (fun y : E4 ↦ (1 / 2 : ℝ) * Real.exp (4 * y 0) * y k) :=
    (contDiff_const.mul ((contDiff_const.mul (projE4 0).contDiff).exp)).mul (projE4 k).contDiff
  have hs (c : E4 → ℝ) (hc : ContDiff ℝ ∞ c) (m : Fin 4) :
      MDiffAt (T% (fun y : E4 ↦ c y • coordVec m y)) x :=
    ((hc.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)).smul_section
      (mdifferentiableAt_coordVec m x)
  fin_cases p <;> fin_cases q <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ppConnCoord, ppDConnCoord]
  · change ppLC ((fun y : E4 ↦ ((2 : ℝ) • conformalWaveProfile) y • coordVec 1 y) -
        (fun y : E4 ↦ ((1 / 2 : ℝ) * Real.exp (4 * y 0) * y 2) • coordVec 2 y) -
        (fun y : E4 ↦ ((1 / 2 : ℝ) * Real.exp (4 * y 0) * y 3) • coordVec 3 y)) x
        (coordVec i x) = _
    have hD := (ppLC).isCovariantDerivativeOnUniv
    rw [hD.sub (mdifferentiableAt_sub_section (hs _ hc1 1) (hs _ (hc_half 2) 2))
        (hs _ (hc_half 3) 3), sub_apply, hD.sub (hs _ hc1 1) (hs _ (hc_half 2) 2), sub_apply,
      leviCivitaConnection_smul_coordVec _ hc1 1 i x,
      leviCivitaConnection_smul_coordVec _ (hc_half 2) 2 i x,
      leviCivitaConnection_smul_coordVec _ (hc_half 3) 3 i x,
      congrArg (fun L ↦ L (coordVec i x))
        (TauCeti.mvfderiv_const_smul_field conformalWaveProfile x 2),
      smul_apply, smul_eq_mul, mvfderiv_conformalWaveProfile_coordVec,
      mvfderiv_half_exp4_coord_coordVec, mvfderiv_half_exp4_coord_coordVec,
      show Real.exp (8 * x 0) = Real.exp (4 * x 0) * Real.exp (4 * x 0) from by
        rw [← Real.exp_add]; ring_nf]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ↓reduceIte, Fin.reduceEq, ppConnCoord, Pi.smul_apply, smul_eq_mul, smul_zero, add_zero,
      zero_add, smul_smul] <;> module
  all_goals first
    | (rw [show (fun _ ↦ (0 : TS4 _)) = 0 from rfl, (ppLC).zero]; rfl)
    | (rw [leviCivitaConnection_smul_coordVec _ (hc_half _) 1 i x,
        mvfderiv_half_exp4_coord_coordVec]; fin_cases i <;> simp [ppConnCoord])
private def ppCurvCoord (i j k : Fin 4) (x : E4) : TS4 x :=
  let c := (1 / 2 : ℝ) * Real.exp (4 * x 0)
  match i, j, k with
  | 0, 2, 0 => c • coordVec 2 x | 0, 2, 2 => (-c) • coordVec 1 x
  | 2, 0, 0 => (-c) • coordVec 2 x | 2, 0, 2 => c • coordVec 1 x
  | 0, 3, 0 => c • coordVec 3 x | 0, 3, 3 => (-c) • coordVec 1 x
  | 3, 0, 0 => (-c) • coordVec 3 x | 3, 0, 3 => c • coordVec 1 x | _, _, _ => 0
private lemma curvatureTensor_coordVec (i j k : Fin 4) (x : E4) : (ppLC).curvatureTensor x
    (coordVec i x) (coordVec j x) (coordVec k x) = ppCurvCoord i j k x := by
  rw [(ppLC).curvatureTensor_apply x (contMDiff_coordVec i) (contMDiff_coordVec j)
    (contMDiff_coordVec k), curvatureOperator_apply, mlieBracket_coordVec, map_zero, sub_zero]
  simp_rw [leviCivitaConnection_coordVec, leviCivitaConnection_ppConnCoord]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [ppDConnCoord, ppCurvCoord] <;> module
private def ppConstRm4 (h i j k : Fin 4) : ℝ := match h, i with
  | 0, 2 => match j, k with | 0, 2 => 1 | 2, 0 => -1 | _, _ => 0
  | 2, 0 => match j, k with | 2, 0 => 1 | 0, 2 => -1 | _, _ => 0
  | 0, 3 => match j, k with | 0, 3 => 1 | 3, 0 => -1 | _, _ => 0
  | 3, 0 => match j, k with | 3, 0 => 1 | 0, 3 => -1 | _, _ => 0
  | _, _ => 0
private lemma riemannTensor_coordVec (x : E4) (h i j k : Fin 4) :
    ppRm x (coordVec h x) (coordVec i x) (coordVec j x) (coordVec k x) =
      ((1 / 2 : ℝ) * Real.exp (4 * x 0)) * ppConstRm4 h i j k := by
  rw [ContMDiffNondegenerateMetric.riemannTensor_apply, curvatureTensor_coordVec]
  fin_cases h <;> fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue, ppCurvCoord, ppConstRm4, map_zero, _root_.zero_apply, mul_zero]
  all_goals fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    map_smul, smul_apply, smul_eq_mul, conformalWaveMetric_coordVec] <;> ring
private lemma ppConstRm4_antisymm_first (h i j k) : ppConstRm4 h i j k = -ppConstRm4 i h j k :=
  by fin_cases h <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [ppConstRm4]
private lemma ppConstRm4_swap_pairs (h i j k) : ppConstRm4 h i j k = ppConstRm4 j k h i :=
  by fin_cases h <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [ppConstRm4]
private lemma ppConstRm4_self (a j k) : ppConstRm4 a a j k = 0 := by fin_cases a <;> rfl
private lemma ppConstRm4_one_left (i j k) : ppConstRm4 1 i j k = 0 := by fin_cases i <;> rfl
private lemma ppConstRm4_one_right (h j k) : ppConstRm4 h 1 j k = 0 := by fin_cases h <;> rfl
private lemma ppConstRm4_ne_zero (a b j k : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) :
    ppConstRm4 a b j k = 0 := by fin_cases a <;> fin_cases b <;> simp_all [ppConstRm4]

/-! ### 3. Ricci Tensor, Scalar Curvature, and Conformal Flatness (`W = 0`) -/

private lemma coordBasis_repr (x : E4) (u : TS4 x) (k : Fin 4) :
    (coordBasis x).repr u k = let u' : E4 := u; u' k := by
  let u' : E4 := u; change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr u' k = u' k; simp
private lemma ricciTensor_coordVec (x : E4) (i j : Fin 4) :
    (ppLC).ricciTensor x (coordVec i x) (coordVec j x) =
      if i = 0 ∧ j = 0 then -Real.exp (4 * x 0) else 0 := by
  rw [conformalWaveMetric.ricciTensor_eq_sum_pseudoOrthonormal ppLC x (conformalWaveONBasis x)
      ppSign4 ppSign4_sq (conformalWaveMetric_onBasis_ppSign4 x), Fin.sum_univ_four]
  simp only [conformalWaveONBasis_apply, ← ContMDiffNondegenerateMetric.riemannTensor_apply,
    ppSign4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1L (a b c) : ppRm x (coordVec 1 x) (coordVec a x) (coordVec b x) (coordVec c x) = 0 := by
    rw [riemannTensor_coordVec, ppConstRm4_one_left, mul_zero]
  have h1R (a b c) : ppRm x (coordVec a x) (coordVec b x) (coordVec c x) (coordVec 1 x) = 0 := by
    rw [riemannTensor_coordVec, ppConstRm4_swap_pairs, ppConstRm4_one_right, mul_zero]
  have hon (c : ℝ) : ppRm x (coordVec 0 x - c • coordVec 1 x) (coordVec i x) (coordVec j x)
      (coordVec 0 x - c • coordVec 1 x) = ppRm x (coordVec 0 x) (coordVec i x) (coordVec j x)
      (coordVec 0 x) := by simp only [map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, h1L, h1R, mul_zero, sub_zero]
  rw [show conformalWaveONFrame 0 x = coordVec 0 x - ((conformalWaveProfile x + 1) / 2) •
      coordVec 1 x from rfl, show conformalWaveONFrame 1 x = coordVec 0 x -
      ((conformalWaveProfile x - 1) / 2) • coordVec 1 x from rfl, show conformalWaveONFrame 2 x =
      coordVec 2 x from rfl, show conformalWaveONFrame 3 x = coordVec 3 x from rfl, hon, hon]
  simp only [riemannTensor_coordVec]; fin_cases i <;> fin_cases j <;> simp [ppConstRm4]; ring

/-- Exact global Ricci tensor of `conformalWaveMetric`: `Ric_x(u, v) = -e^{4 x₀} u₀ v₀`. -/
@[simp, grind =] theorem ricciTensor_conformalWaveMetric_apply (x u v : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveMetric.leviCivitaConnection.ricciTensor x u v =
      -Real.exp (4 * x 0) * (u 0 * v 0) := by
  let u₀ : TS4 x := u; let v₀ : TS4 x := v; change (ppLC).ricciTensor x u₀ v₀ = _
  conv_lhs => rw [← (coordBasis x).sum_repr u₀, ← (coordBasis x).sum_repr v₀]
  simp only [coordBasis_apply, coordBasis_repr, Fin.sum_univ_four, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ricciTensor_coordVec,
    Fin.reduceEq, and_true, and_false, ↓reduceIte]; dsimp only [u₀, v₀]; ring

/-- `conformalWaveMetric` is globally scalar-flat (`Scal = 0` everywhere on `ℝ⁴`). -/
@[simp] theorem scalarCurvature_conformalWaveMetric (x : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveMetric.scalarCurvature conformalWaveMetric.leviCivitaConnection x = 0 := by
  rw [conformalWaveMetric.scalarCurvature_eq_sum_pseudoOrthonormal ppLC x (conformalWaveONBasis x)
      ppSign4 ppSign4_sq (conformalWaveMetric_onBasis_ppSign4 x), Fin.sum_univ_four]
  simp only [conformalWaveONBasis_apply, conformalWaveONFrame,
    ricciTensor_conformalWaveMetric_apply, ppSign4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  simp [conformalWaveONFrameVec, coordVecE]

private lemma schoutenTensor_coordVec (x : E4) (i j : Fin 4) :
    conformalWaveMetric.schoutenTensor ppLC x (coordVec i x) (coordVec j x) =
      ((1 / 2 : ℝ) * Real.exp (4 * x 0)) * (if i = 0 ∧ j = 0 then -1 else 0) := by
  rw [ContMDiffNondegenerateMetric.schoutenTensor_apply, TauCeti.finrank_tangentSpace,
    finrank_euclideanSpace_fin, ricciTensor_coordVec, scalarCurvature_conformalWaveMetric]
  split_ifs <;> norm_num
private lemma ppWeyl_alg (H : ℝ) (h i j k : Fin 4) :
    let P (a b : Fin 4) : ℝ := if a = 0 ∧ b = 0 then -1 else 0
    let G (a b : Fin 4) : ℝ := match a, b with
      | 0, 0 => H | 0, 1 | 1, 0 | 2, 2 | 3, 3 => 1 | _, _ => 0
    ppConstRm4 h i j k - (P h k * G i j + P i j * G h k - P h j * G i k - P i k * G h j) = 0 := by
  intro P G; fin_cases h <;> fin_cases i
  all_goals first | (simp [ppConstRm4, P]; done) |
    (fin_cases j <;> fin_cases k <;> simp [ppConstRm4, P, G])

/-- `conformalWaveMetric` is Weyl conformally flat (`W = 0` everywhere on `ℝ⁴`). -/
theorem isConformallyFlat_conformalWaveMetric : IsConformallyFlat conformalWaveMetric := by
  rw [isConformallyFlat_iff]; intro x; refine (coordBasis x).ext fun h ↦ (coordBasis x).ext fun i ↦
    (coordBasis x).ext fun j ↦ (coordBasis x).ext fun k ↦ ?_
  simp only [coordBasis_apply, ContMDiffNondegenerateMetric.weylTensor_apply,
    riemannTensor_coordVec, LinearMap.BilinForm.kulkarniNomizu_apply,
    ContinuousLinearMap.toBilinForm_apply, schoutenTensor_coordVec, conformalWaveMetric_coordVec,
    LinearMap.zero_apply]
  linear_combination ((1 / 2 : ℝ) * Real.exp (4 * x 0)) *
    ppWeyl_alg (conformalWaveProfile x) h i j k

/-! ### 4. Covariant Derivative of Curvature, Chaki `(PS)_4`, and Exact Covector `dx₀` -/

/-- Exact nonzero `1`-form `η = dx₀` witnessing Chaki pseudosymmetry of `conformalWaveMetric`. -/
def conformalWaveCovector (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ := projE4 0
theorem conformalWaveCovector_def (x : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveCovector x = EuclideanSpace.proj 0 := by rfl
@[simp, grind =] theorem conformalWaveCovector_apply (x u : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveCovector x u = u 0 := by rfl

/-- `conformalWaveCovector` is nonzero at every point `x ∈ ℝ⁴`. -/
theorem conformalWaveCovector_ne_zero (x : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveCovector x ≠ 0 := fun h ↦ by
  have h0 : conformalWaveCovector x (coordVecE 0) = 0 :=
    congrArg (fun L : TS4 x →L[ℝ] ℝ ↦ L (coordVec 0 x)) h
  rw [conformalWaveCovector_apply] at h0; simp [coordVecE] at h0

/-- `conformalWaveCovector` is globally exact (`η = d(x₀)`). -/
theorem isExact_conformalWaveCovector (x : EuclideanSpace ℝ (Fin 4))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) x u =
      conformalWaveCovector x u := by
  rw [TauCeti.mvfderiv_eq_fderiv_apply _ x u, (hasFDerivAt_coord 0 x).fderiv]; rfl

/-- `conformalWaveCovector` is globally closed (irrotational). -/
theorem exteriorDeriv_conformalWaveCovector_eq_zero
    {X Y : Π x : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x}
    {x : EuclideanSpace ℝ (Fin 4)} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y ↦ conformalWaveCovector y (Y y)) x (X x) -
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y ↦ conformalWaveCovector y (X y)) x (Y x) -
      conformalWaveCovector x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) X Y x) = 0 := by
  let f : E4 → ℝ := fun y ↦ y 0
  have hf : CMDiffAt ∞ f x := (projE4 0).contDiff.contMDiff.contMDiffAt
  rw [show (fun y ↦ conformalWaveCovector y (Y y)) = fun y ↦ mvfderiv _ f y (Y y) from
      funext fun y ↦ (isExact_conformalWaveCovector y (Y y)).symm,
    show (fun y ↦ conformalWaveCovector y (X y)) = fun y ↦ mvfderiv _ f y (X y) from
      funext fun y ↦ (isExact_conformalWaveCovector y (X y)).symm,
    ← isExact_conformalWaveCovector x, mvfderiv_mlieBracket hf (by simp) hX hY, sub_self]

private lemma riemann_ppConn_first_pair (x : E4) (l h i j k : Fin 4) :
    ppRm x (ppConnCoord l h x) (coordVec i x) (coordVec j x) (coordVec k x) +
      ppRm x (coordVec h x) (ppConnCoord l i x) (coordVec j x) (coordVec k x) = 0 := by
  fin_cases l <;> fin_cases h <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue, ppConnCoord, map_zero, map_sub, map_smul, LinearMap.zero_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, riemannTensor_coordVec,
    ppConstRm4_one_left, ppConstRm4_one_right, mul_zero, sub_zero, zero_sub, zero_add, add_zero]
  all_goals try simp only [ppConstRm4_self, ppConstRm4_ne_zero 2 3 j k (by decide) (by decide),
    ppConstRm4_ne_zero 3 2 j k (by decide) (by decide), mul_zero, sub_zero, neg_zero]
  · rw [ppConstRm4_antisymm_first 2 0 j k, ppConstRm4_antisymm_first 3 0 j k]; ring
private lemma riemann_ppConn_second_pair (x : E4) (l h i j k : Fin 4) :
    ppRm x (coordVec h x) (coordVec i x) (ppConnCoord l j x) (coordVec k x) +
      ppRm x (coordVec h x) (coordVec i x) (coordVec j x) (ppConnCoord l k x) = 0 := by
  have hLC := conformalWaveMetric.isLeviCivitaConnection_leviCivitaConnection
  rw [hLC.isMetricCompatible.riemannTensor_swap_pairs hLC.torsion x (coordVec h x),
    hLC.isMetricCompatible.riemannTensor_swap_pairs hLC.torsion x (coordVec h x)]
  exact riemann_ppConn_first_pair x l j k h i
private lemma derivCurvatureTensor_coordVec (x : E4) (l h i j k : Fin 4) :
    conformalWaveMetric x ((ppLC).derivCurvatureTensor ppLC x (coordVec l x) (coordVec h x)
        (coordVec i x) (coordVec j x)) (coordVec k x) =
      (if l = 0 then 2 * Real.exp (4 * x 0) else 0) * ppConstRm4 h i j k := by
  have hLC := conformalWaveMetric.isLeviCivitaConnection_leviCivitaConnection
  rw [PseudoRiemannian.Conformal.apply_derivCurvatureTensor hLC.isMetricCompatible ppLC x
    (coordVec l x) (contMDiff_coordVec h) (contMDiff_coordVec i) (contMDiff_coordVec j)
    (contMDiff_coordVec k)]
  simp only [leviCivitaConnection_coordVec, ← ContMDiffNondegenerateMetric.riemannTensor_apply]
  have hf : HasFDerivAt (fun y : E4 ↦ (1 / 2 : ℝ) * Real.exp (4 * y 0)) _ x :=
    ((hasFDerivAt_coord 0 x).const_mul 4).exp.const_mul (1 / 2 : ℝ)
  have hexp : mvfderiv I4 (fun y : E4 ↦ (1 / 2 : ℝ) * Real.exp (4 * y 0)) x (coordVec l x) =
      if l = 0 then 2 * Real.exp (4 * x 0) else 0 := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hf.fderiv]
    change ((1 / 2 : ℝ) • Real.exp (4 * x 0) • (4 : ℝ) • projE4 0) (coordVecE l) = _
    simp only [smul_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul, coordVecE,
      PiLp.single_apply]; fin_cases l <;> simp; ring
  rw [show (fun y ↦ ppRm y (coordVec h y) (coordVec i y) (coordVec j y) (coordVec k y)) =
      (fun y ↦ (1 / 2 : ℝ) * Real.exp (4 * y 0)) * fun _ ↦ ppConstRm4 h i j k from
      funext fun y ↦ riemannTensor_coordVec y h i j k,
    mvfderiv_mul hf.differentiableAt.mdifferentiableAt mdifferentiableAt_const, mvfderiv_const,
    smul_zero, zero_add, _root_.smul_apply, smul_eq_mul, hexp]
  linarith [riemann_ppConn_first_pair x l h i j k, riemann_ppConn_second_pair x l h i j k]
private lemma eta_first_pair (l h i j k : Fin 4) :
    (if h = 0 then (1 : ℝ) else 0) * ppConstRm4 l i j k +
      (if i = 0 then (1 : ℝ) else 0) * ppConstRm4 h l j k =
      (if l = 0 then (1 : ℝ) else 0) * ppConstRm4 h i j k := by
  fin_cases l <;> fin_cases h <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue, ↓reduceIte, Fin.reduceEq, one_mul, zero_mul, add_zero, zero_add,
    ppConstRm4_one_left, ppConstRm4_one_right, ppConstRm4_self,
    ppConstRm4_ne_zero 2 3 j k (by decide) (by decide),
    ppConstRm4_ne_zero 3 2 j k (by decide) (by decide)]
  all_goals rw [ppConstRm4_antisymm_first _ 0 j k]; ring
private lemma eta_second_pair (l h i j k : Fin 4) :
    (if j = 0 then (1 : ℝ) else 0) * ppConstRm4 h i l k +
      (if k = 0 then (1 : ℝ) else 0) * ppConstRm4 h i j l =
      (if l = 0 then (1 : ℝ) else 0) * ppConstRm4 h i j k := by
  rw [ppConstRm4_swap_pairs h i l k, ppConstRm4_swap_pairs h i j l, ppConstRm4_swap_pairs h i j k]
  exact eta_first_pair l j k h i
private lemma chaki_coordVec (x : E4) (l h i j k : Fin 4) :
    let Rm := ppRm x; let e := fun m ↦ coordVec m x
    conformalWaveMetric x ((ppLC).derivCurvatureTensor ppLC x (e l) (e h) (e i) (e j)) (e k) =
      2 * conformalWaveCovector x (e l) * Rm (e h) (e i) (e j) (e k) +
        conformalWaveCovector x (e h) * Rm (e l) (e i) (e j) (e k) +
        conformalWaveCovector x (e i) * Rm (e h) (e l) (e j) (e k) +
        conformalWaveCovector x (e j) * Rm (e h) (e i) (e l) (e k) +
        conformalWaveCovector x (e k) * Rm (e h) (e i) (e j) (e l) := by
  intro Rm e; rw [derivCurvatureTensor_coordVec]; simp only [Rm, e, riemannTensor_coordVec]
  have hη (m : Fin 4) : conformalWaveCovector x (coordVec m x) = if m = 0 then 1 else 0 := by
    fin_cases m <;> simp [coordVec, coordVecE]
  simp_rw [hη]; have hp1 := eta_first_pair l h i j k; have hp2 := eta_second_pair l h i j k
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
    Fin.reduceEq] at hp1 hp2 ⊢ <;>
    linear_combination -((1 / 2 : ℝ) * Real.exp (4 * x 0)) * (hp1 + hp2)
private lemma coord_lin {x : E4} (F : TS4 x → ℝ)
    (hl : ∀ (r s : ℝ) u v, F (r • u + s • v) = r * F u + s * F v)
    (hb : ∀ i : Fin 4, F (coordVec i x) = 0) (v : TS4 x) : F v = 0 := by
  rw [← (coordBasis x).sum_repr v]
  exact Finset.sum_induction _ (fun u ↦ F u = 0)
    (fun u w hu hw ↦ by simpa [hu, hw] using hl 1 1 u w) (by simpa using hl 0 0 0 0) fun i _ ↦
    by simpa [coordBasis_apply, hb i] using hl ((coordBasis x).repr v i) 0 (coordVec i x) 0

/-- `conformalWaveMetric` satisfies the Chaki pseudosymmetry equation `(PS)_4` for the exact
`1`-form `conformalWaveCovector` (`η = dx₀`). -/
theorem isChakiPseudosymmetricFor_conformalWaveMetric :
    IsChakiPseudosymmetricFor conformalWaveMetric conformalWaveCovector := by
  rw [isChakiPseudosymmetricFor_iff]; intro x l h i j k
  let Rm := ppRm x; let η := conformalWaveCovector x
  let D (a b c d e : TS4 x) : ℝ :=
    conformalWaveMetric x ((ppLC).derivCurvatureTensor ppLC x a b c d) e -
      (2 * η a * Rm b c d e + η b * Rm a c d e + η c * Rm b a d e +
        η d * Rm b c a e + η e * Rm b c d a)
  refine sub_eq_zero.mp (coord_lin (D · h i j k) ?_ (fun a ↦
    coord_lin (D (coordVec a x) · i j k) ?_ (fun b ↦
    coord_lin (D (coordVec a x) (coordVec b x) · j k) ?_ (fun c ↦
    coord_lin (D (coordVec a x) (coordVec b x) (coordVec c x) · k) ?_ (fun d ↦
    coord_lin (D (coordVec a x) (coordVec b x) (coordVec c x) (coordVec d x)) ?_
    (fun e ↦ sub_eq_zero.mpr (chaki_coordVec x a b c d e)) k) j) i) h) l)
  all_goals intro _ _ _ _; simp only [D, Rm, η, map_add, LinearMap.add_apply, _root_.add_apply,
    map_smul, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul]; ring

/-- `conformalWaveCovector` is a smooth everywhere-nonzero Chaki pseudosymmetry covector for
`conformalWaveMetric`. -/
theorem isChakiPseudosymmetricCovector_conformalWaveMetric :
    IsChakiPseudosymmetricCovector conformalWaveMetric conformalWaveCovector := by
  rw [isChakiPseudosymmetricCovector_iff]
  refine ⟨?_, ⟨0, conformalWaveCovector_ne_zero 0⟩, isChakiPseudosymmetricFor_conformalWaveMetric⟩
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (V := TS4) (W := Bundle.Trivial E4 ℝ) conformalWaveCovector).2 fun X hX x ↦ ?_
  rw [contMDiffAt_totalSpace_iff]; exact ⟨contMDiffAt_id, ((projE4 0).contDiff.comp
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX)).contMDiff.contMDiffAt⟩

/-- `conformalWaveMetric` is globally Chaki pseudosymmetric (`(PS)_4`). -/
theorem isChakiPseudosymmetric_conformalWaveMetric :
    IsChakiPseudosymmetric conformalWaveMetric :=
  (isChakiPseudosymmetric_iff _).mpr ⟨_, isChakiPseudosymmetricCovector_conformalWaveMetric⟩

/-- `conformalWaveMetric` is nowhere flat (`R ≠ 0` everywhere on `ℝ⁴`). -/
theorem curvatureTensor_conformalWaveMetric_ne_zero (x : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveMetric.leviCivitaConnection.curvatureTensor x ≠ 0 := fun h ↦ by
  have hv : ppRm x (coordVec 0 x) (coordVec 2 x) (coordVec 0 x) (coordVec 2 x) = 0 := by
    rw [ContMDiffNondegenerateMetric.riemannTensor_apply, h]; simp
  rw [riemannTensor_coordVec] at hv; simp [ppConstRm4, Real.exp_ne_zero] at hv

/-- `conformalWaveMetric` is nowhere Ricci-flat (`Ric ≠ 0` everywhere on `ℝ⁴`). -/
theorem ricciTensor_conformalWaveMetric_ne_zero (x : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveMetric.leviCivitaConnection.ricciTensor x ≠ 0 := fun h ↦ by
  have hv := congr($h (coordVec 0 x) (coordVec 0 x))
  rw [ricciTensor_coordVec] at hv; simp [Real.exp_ne_zero] at hv

/-- `conformalWaveMetric` is genuinely non-locally-symmetric (`∇R ≠ 0` everywhere on `ℝ⁴`). -/
theorem derivCurvatureTensor_conformalWaveMetric_ne_zero (x : EuclideanSpace ℝ (Fin 4)) :
    conformalWaveMetric.leviCivitaConnection.derivCurvatureTensor
      conformalWaveMetric.leviCivitaConnection x ≠ 0 := fun h ↦ by
  have hv := congrArg (fun T ↦ conformalWaveMetric x
    (T (coordVec 0 x) (coordVec 0 x) (coordVec 2 x) (coordVec 0 x)) (coordVec 2 x)) h
  rw [derivCurvatureTensor_coordVec] at hv; simp [ppConstRm4, Real.exp_ne_zero] at hv

/-! ### 5. Local and Global Obstructions (Theorem 2 Counterexample) -/

/-- `conformalWaveMetric` admits no timelike Ricci eigenvector at any point `x ∈ ℝ⁴`. -/
theorem no_timelike_ricciEigenvector_conformalWaveMetric (x : EuclideanSpace ℝ (Fin 4))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) (hu : conformalWaveMetric x u u < 0) :
    ¬ ∃ μ : ℝ, ∀ w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x,
      conformalWaveMetric.leviCivitaConnection.ricciTensor x w u =
        μ * conformalWaveMetric x w u := by
  rintro ⟨μ, hμ⟩; let u' : E4 := u
  have hu0 : u' 0 ≠ 0 := fun h0 ↦ by
    change conformalWaveMetric x u' u' < 0 at hu
    rw [conformalWaveMetric_apply, h0] at hu; nlinarith [sq_nonneg (u' 2), sq_nonneg (u' 3)]
  have h1 : 0 = μ * u' 0 := by
    have h1' := hμ (coordVec 1 x); change (ppLC).ricciTensor x (coordVecE 1) u' =
      μ * conformalWaveMetric x (coordVecE 1) u' at h1'
    simpa [coordVecE] using h1'
  have h0 : -Real.exp (4 * x 0) * u' 0 = 0 := by
    have h0' := hμ (coordVec 0 x); change (ppLC).ricciTensor x (coordVecE 0) u' =
      μ * conformalWaveMetric x (coordVecE 0) u' at h0'
    simpa [coordVecE, (mul_eq_zero.mp h1.symm).resolve_right hu0] using h0'
  exact mul_ne_zero (neg_ne_zero.mpr (Real.exp_ne_zero _)) hu0 h0
private lemma eq_zero_of_smul_sub_coordVec {x : E4} {a b : ℝ} {i j : Fin 4} (hij : i ≠ j)
    (h : a • coordVec i x - b • coordVec j x = 0) : a = 0 ∧ b = 0 := by
  have hi : (a • coordVecE i - b • coordVecE j) i = 0 := congrArg (fun w : E4 ↦ w i) h
  have hj : (a • coordVecE i - b • coordVecE j) j = 0 := congrArg (fun w : E4 ↦ w j) h
  exact ⟨by simpa [coordVecE, hij] using hi, by simpa [coordVecE, hij.symm] using hj⟩

/-- On every nonempty open subset `V ⊆ ℝ⁴`, `(V, conformalWaveMetric|_V)` admits no timelike
concircular vector field. -/
theorem not_admitsTimelikeConcircularVectorField_conformalWaveMetric_open
    (V : Opens (EuclideanSpace ℝ (Fin 4))) (hV : (V : Set (EuclideanSpace ℝ (Fin 4))).Nonempty) :
    ¬ AdmitsTimelikeConcircularVectorField (conformalWaveMetric.restrictOpenTangentSpace V) := by
  rw [admitsTimelikeConcircularVectorField_iff]; rintro ⟨v, μ, hv⟩
  let p : V := ⟨hV.some, hV.some_mem⟩; let gV := conformalWaveMetric.restrictOpenTangentSpace V
  have hiso := conformalWaveMetric.isLocalIsometry_subtype_val V
  have hv_pair := (isTimelikeConcircularVectorField_iff gV v μ).mp hv
  let Y : Fin 4 → Π q : V, TS4 q := fun i ↦ VectorField.mpullback I4 I4 Subtype.val (coordVec i)
  have hY (i : Fin 4) : CMDiff ∞ (T% (Y i)) :=
    (contMDiff_coordVec i).mpullback_vectorField hiso.contMDiff hiso.isInvertible_mfderiv le_rfl
  have hmY (i : Fin 4) : mfderiv I4 I4 Subtype.val p (Y i p) = coordVec i p.1 :=
    hiso.mfderiv_apply_mpullback (coordVec i) p
  let u : TS4 p.1 := mfderiv I4 I4 Subtype.val p (v p); let u' : E4 := u
  have hcurv_eq (i j : Fin 4) : (ppLC).curvatureTensor p.1 (coordVec i p.1) (coordVec j p.1) u =
      mvfderiv I4 μ p (Y i p) • coordVec j p.1 - mvfderiv I4 μ p (Y j p) • coordVec i p.1 := by
    have hcop := curvatureOperator_concircular hv_pair.2 ((hv.contMDiff_factor p).mdifferentiableAt
      (by simp)) ((hY i p).mdifferentiableAt (by simp)) ((hY j p).mdifferentiableAt (by simp))
    rw [← gV.leviCivitaConnection.curvatureTensor_apply p (hY i) (hY j)
      ((isConcircularVectorField_iff gV v μ).mp hv_pair.2).1] at hcop
    have hnat := mfderiv_curvatureTensor_of_isLocalIsometry hiso p (Y i p) (Y j p) (v p)
    rw [hmY i, hmY j] at hnat; rw [← hnat, hcop, map_sub, map_smul, map_smul, hmY i, hmY j]
  have hdμ1 (j : Fin 4) (hj : j ≠ 1) :
      mvfderiv I4 μ p (Y 1 p) = 0 ∧ mvfderiv I4 μ p (Y j p) = 0 := by
    have hR := hcurv_eq 1 j
    have hR0 : (ppLC).curvatureTensor p.1 (coordVec 1 p.1) (coordVec j p.1) u = 0 := by
      rw [← (coordBasis p.1).sum_repr u, map_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, coordBasis_apply, curvatureTensor_coordVec]
      fin_cases j <;> fin_cases k <;> simp [ppCurvCoord]
    rw [hR0] at hR; exact eq_zero_of_smul_sub_coordVec hj hR.symm
  have h02 := hcurv_eq 0 2
  rw [(hdμ1 0 (by decide)).2, (hdμ1 2 (by decide)).2, zero_smul, zero_smul, sub_zero] at h02
  have hexp : (ppLC).curvatureTensor p.1 (coordVec 0 p.1) (coordVec 2 p.1) u =
      ((1 / 2 : ℝ) * Real.exp (4 * p.1 0)) • (u' 0 • coordVec 2 p.1 - u' 2 • coordVec 1 p.1) := by
    conv_lhs => rw [← (coordBasis p.1).sum_repr u]
    rw [map_sum]; simp only [map_smul, coordBasis_apply, coordBasis_repr,
      curvatureTensor_coordVec, Fin.sum_univ_four, ppCurvCoord, smul_zero, add_zero]; module
  rw [hexp, smul_sub, smul_smul, smul_smul] at h02
  have hu0 : u' 0 = 0 := (mul_eq_zero.mp (eq_zero_of_smul_sub_coordVec
    (by decide : (2 : Fin 4) ≠ 1) h02).1).resolve_left (by positivity)
  have htl : conformalWaveMetric p.1 u' u' < 0 := by
    rw [show (u' : TS4 p.1) = mfderiv I4 I4 Subtype.val p (v p) from rfl, hiso.apply_mfderiv]
    exact ((isTimelikeVectorField_iff gV v).mp hv_pair.1).2 p
  rw [conformalWaveMetric_apply, hu0] at htl; nlinarith [sq_nonneg (u' 2), sq_nonneg (u' 3)]
private lemma timelikeConcircular_of_grw {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    [IsManifold I4 ∞ M] {g : ContMDiffNondegenerateMetric (I := I4) (M := M)}
    (hg : IsGRWSpacetime g) : AdmitsTimelikeConcircularVectorField g := by
  rcases (isGRWSpacetime_def g).mp hg with
    ⟨U, _, _, f, hf, hf_pos, EF, _, _, _, HF, _, JF, F, _, _, _, _, gF, φ, hφ⟩
  exact AdmitsTimelikeConcircularVectorField.of_isLocalIsometry hφ
    ((admitsTimelikeConcircularVectorField_iff _).mpr
      ⟨_, _, isTimelikeConcircularVectorField_grwCanonicalField U f hf hf_pos gF⟩)

/-- On every nonempty open subset `V ⊆ ℝ⁴`, `(V, conformalWaveMetric|_V)` is not a GRW
spacetime. -/
theorem not_isGRWSpacetime_conformalWaveMetric_open
    (V : Opens (EuclideanSpace ℝ (Fin 4))) (hV : (V : Set (EuclideanSpace ℝ (Fin 4))).Nonempty) :
    ¬ IsGRWSpacetime (conformalWaveMetric.restrictOpenTangentSpace V) := fun h ↦
  not_admitsTimelikeConcircularVectorField_conformalWaveMetric_open V hV
    (timelikeConcircular_of_grw h)
private lemma no_timelike_ricciEigenvector_open (V : Opens E4) (p : V) (u : TS4 p)
    (hu : (conformalWaveMetric.restrictOpenTangentSpace V) p u u < 0)
    (hRic : ∃ μ : ℝ, ∀ w, (conformalWaveMetric.restrictOpenTangentSpace
      V).leviCivitaConnection.ricciTensor p w u =
      μ * (conformalWaveMetric.restrictOpenTangentSpace V) p w u) : False := by
  have hiso := conformalWaveMetric.isLocalIsometry_subtype_val V; obtain ⟨μ, hμ⟩ := hRic
  refine no_timelike_ricciEigenvector_conformalWaveMetric p.1 (mfderiv I4 I4 Subtype.val p u)
    (by rwa [hiso.apply_mfderiv]) ⟨μ, fun w ↦ ?_⟩
  rcases hiso.isInvertible_mfderiv p with ⟨e, he⟩; rcases e.surjective w with ⟨w', hw'⟩
  have hw_eq : mfderiv I4 I4 Subtype.val p w' = w :=
    (congrArg (fun L : TS4 p →L[ℝ] TS4 p.1 ↦ L w') he).symm.trans hw'
  rw [← hw_eq, ricciTensor_mfderiv_of_isLocalIsometry hiso, hiso.apply_mfderiv]; exact hμ w'

/-- On every nonempty open subset `V ⊆ ℝ⁴`, `(V, conformalWaveMetric|_V)` admits no unit timelike
torse-forming Ricci eigenvector. -/
theorem not_admitsTorseFormingRicciEigenvector_conformalWaveMetric_open
    (V : Opens (EuclideanSpace ℝ (Fin 4))) (hV : (V : Set (EuclideanSpace ℝ (Fin 4))).Nonempty) :
    ¬ AdmitsTorseFormingRicciEigenvector (conformalWaveMetric.restrictOpenTangentSpace V) := by
  rw [admitsTorseFormingRicciEigenvector_iff]; rintro ⟨u, φ, μ, _, _, hunit, _, hRic⟩
  exact no_timelike_ricciEigenvector_open V ⟨hV.some, hV.some_mem⟩ (u _)
    (by rw [hunit _]; norm_num) ⟨μ _, hRic _⟩

/-- On every nonempty open subset `V ⊆ ℝ⁴`, `(V, conformalWaveMetric|_V)` is not a perfect fluid
spacetime. -/
theorem not_isPerfectFluidSpacetime_conformalWaveMetric_open
    (V : Opens (EuclideanSpace ℝ (Fin 4))) (hV : (V : Set (EuclideanSpace ℝ (Fin 4))).Nonempty) :
    ¬ IsPerfectFluidSpacetime (conformalWaveMetric.restrictOpenTangentSpace V) := by
  rw [isPerfectFluidSpacetime_iff]; rintro ⟨_, α, β, A, _, _, _, hAunit, hRic⟩
  let p : V := ⟨hV.some, hV.some_mem⟩
  exact no_timelike_ricciEigenvector_open V p (A p) (by rw [hAunit p]; norm_num)
    ⟨α p - β p, fun w ↦ by rw [hRic p w (A p),
      (conformalWaveMetric.restrictOpenTangentSpace V).apply_comm p (A p) w, hAunit p]; ring⟩

/-- Globally on `ℝ⁴`, `conformalWaveMetric` is not a GRW spacetime. -/
theorem not_isGRWSpacetime_conformalWaveMetric : ¬ IsGRWSpacetime conformalWaveMetric := fun h ↦ by
  obtain ⟨v, μ, hv⟩ :=
    (admitsTimelikeConcircularVectorField_iff _).mp (timelikeConcircular_of_grw h)
  exact not_admitsTimelikeConcircularVectorField_conformalWaveMetric_open ⊤ ⟨0, trivial⟩
    ((admitsTimelikeConcircularVectorField_iff _).mpr ⟨_, _, hv.restrictOpen ⊤⟩)

/-- Globally on `ℝ⁴`, `conformalWaveMetric` is not a perfect fluid spacetime. -/
theorem not_isPerfectFluidSpacetime_conformalWaveMetric :
    ¬ IsPerfectFluidSpacetime conformalWaveMetric := by
  rw [isPerfectFluidSpacetime_iff]; rintro ⟨_, α, β, A, _, _, _, hAunit, hRic⟩
  exact no_timelike_ricciEigenvector_conformalWaveMetric 0 (A 0) (by rw [hAunit 0]; norm_num)
    ⟨α 0 - β 0, fun w ↦ by
      rw [hRic 0 w (A 0), conformalWaveMetric.apply_comm 0 (A 0) w, hAunit 0]; ring⟩

end Papers.arxiv_2105_03597

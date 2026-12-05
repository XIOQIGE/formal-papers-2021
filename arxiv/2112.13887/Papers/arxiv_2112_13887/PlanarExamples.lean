module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Double groupoids in the
   theory of material uniformity", arXiv:2112.13887 (v1), https://arxiv.org/abs/2112.13887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13887.Misalignment
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Matrix Representation `eq200` and 3D Planar Rotation Examples

Formalizes Section 4.6 of Marcelo Epstein, *Double groupoids in the theory of material
uniformity* (`arXiv:2112.13887v1`), under standard Lean axioms (`main.tex`, lines 656–705):

* Configuration-change trivialization of component 1 (`configChange_unit_first_eq200`), operator
  and basis matrix identities `eq200` (`eq200_cle_comm_iff`, `eq200_matrix`).
* Planar `z`-axis `SO(3)` rotation symmetry (`rotZFrameField_commutingSquare_symm`) and the
  concrete `0°`, `10°`, `30°`, `40°` example (`planar_rotZ_compatible_and_noniso`).
* Non-commuting `90°` `x`/`z` rotation counterexample
  (`planar_noncommuting_rotations_counterexample`).
-/

public section

open CategoryTheory StrictDoubleCategory Manifold Module
open scoped Matrix ContDiff InnerProductSpace

namespace Papers.arxiv_2112_13887

noncomputable section

open OneJetObj hiding mk

section TrivializationEq200

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interpret a 1-jet arrow `a ⟶ b` on the model space `E` as a continuous linear equivalence
`E ≃L[ℝ] E` via `NormedSpace.fromTangentSpace`. -/
def toArchetypeCLE {a b : OneJetObj 𝓘(ℝ, E) E} (f : a ⟶ b) : E ≃L[ℝ] E :=
  (NormedSpace.fromTangentSpace a.as).symm.trans
    ((toCLE f).trans (NormedSpace.fromTangentSpace b.as))

theorem toArchetypeCLE_injective {a b : OneJetObj 𝓘(ℝ, E) E} :
    Function.Injective (toArchetypeCLE (a := a) (b := b)) := by
  intro f g h
  rw [← ofCLE_toCLE f, ← ofCLE_toCLE g]
  refine congrArg ofCLE (DFunLike.ext _ _ fun v ↦ ?_)
  have hv := congrArg (fun k : E ≃L[ℝ] E ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) b.as).symm
    (k (NormedSpace.fromTangentSpace (𝕜 := ℝ) a.as v))) h
  simpa [toArchetypeCLE] using hv

@[simp]
theorem toArchetypeCLE_refl (a : OneJetObj 𝓘(ℝ, E) E) :
    toArchetypeCLE (𝟙 a) = ContinuousLinearEquiv.refl ℝ E :=
  DFunLike.ext _ _ fun v ↦ by simp [toArchetypeCLE]

@[simp]
theorem toArchetypeCLE_comp {a b c : OneJetObj 𝓘(ℝ, E) E} (f : a ⟶ b) (g : b ⟶ c) :
    toArchetypeCLE (f ≫ g) = (toArchetypeCLE f).trans (toArchetypeCLE g) :=
  DFunLike.ext _ _ fun v ↦ by simp [toArchetypeCLE]

@[simp]
theorem toArchetypeCLE_inv {a b : OneJetObj 𝓘(ℝ, E) E} (f : a ⟶ b) :
    toArchetypeCLE (CategoryTheory.inv f) = (toArchetypeCLE f).symm :=
  DFunLike.ext _ _ fun v ↦ by simp [toArchetypeCLE]

/-- Configuration change on the model space `E` placing all points in the same local state for
component 1 (`main.tex:658–699`): every `H₁`-arrow becomes Euclidean translation (`[I]`),
`H₂`-arrows `ŝ, t̂` coincide (`[Ŝ]`), and `eq200` holds:
`sHatNew.trans pStar = qStar.trans sHatNew`. -/
theorem configChange_unit_first_eq200 {H₁ H₂ : Subgroupoid (OneJetObj 𝓘(ℝ, E) E)}
    (h₁ : IsTriclinicUniform H₁) (h₂ : IsTriclinicUniform H₂) (w₀ W X Y Z : OneJetObj 𝓘(ℝ, E) E)
    (hsq : IsCommutingSquare h₁ h₂ W X Y Z) :
    let J : ∀ z : E, TangentSpace 𝓘(ℝ, E) z ≃L[ℝ] TangentSpace 𝓘(ℝ, E) ((Equiv.refl E) z) :=
      fun z ↦ (toCLE (triclinicArrow h₁ (OneJetObj.mk z) w₀)).trans
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w₀.as).trans
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm)
    let H₁' := h₁.pushforward (Equiv.refl E) J
    let H₂' := h₂.pushforward (Equiv.refl E) J
    let sNew := toArchetypeCLE (triclinicArrow H₁' W Y)
    let tNew := toArchetypeCLE (triclinicArrow H₁' X Z)
    let sHatNew := toArchetypeCLE (triclinicArrow H₂' W X)
    let tHatNew := toArchetypeCLE (triclinicArrow H₂' Y Z)
    let qStar := toArchetypeCLE (triclinicArrow H₂' W Y)
    let pStar := toArchetypeCLE (triclinicArrow H₂' X Z)
    sNew = ContinuousLinearEquiv.refl ℝ E ∧ tNew = ContinuousLinearEquiv.refl ℝ E ∧
      sHatNew = tHatNew ∧ sHatNew.trans pStar = qStar.trans sHatNew := by
  intro J H₁' H₂' sNew tNew sHatNew tHatNew qStar pStar
  have htriv (a b : OneJetObj 𝓘(ℝ, E) E) :
      toArchetypeCLE (triclinicArrow H₁' a b) = ContinuousLinearEquiv.refl ℝ E := by
    have hp := triclinicArrow_pushforward_obj h₁ (Equiv.refl E) J a b
    change toCLE (triclinicArrow H₁' a b) = _ at hp
    rw [toArchetypeCLE, hp]; refine DFunLike.ext _ _ fun v ↦ ?_
    have hc := congrArg (fun g : a ⟶ w₀ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) w₀.as)
      (toCLE g ((toCLE (triclinicArrow h₁ a w₀)).symm
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w₀.as).symm v))))
      (triclinicArrow_comp h₁ a b w₀)
    rw [toCLE_comp] at hc
    dsimp only [J]
    have ha : OneJetObj.mk a.as = a := rfl
    have hb : OneJetObj.mk b.as = b := rfl
    rw [ha, hb]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.refl_apply] at hc ⊢
    exact hc
  have hs : sNew = ContinuousLinearEquiv.refl ℝ E := htriv W Y
  have ht : tNew = ContinuousLinearEquiv.refl ℝ E := htriv X Z
  have hsq' : IsCommutingSquare H₁' H₂' W X Y Z :=
    (isCommutingSquare_pushforward_iff h₁ h₂ (Equiv.refl E) J W X Y Z).mpr hsq
  rw [isCommutingSquare_def] at hsq'
  have hsh : sHatNew = tHatNew := by
    have hc := congrArg (fun f : W ⟶ Z ↦ toArchetypeCLE f) hsq'
    rw [toArchetypeCLE_comp, toArchetypeCLE_comp] at hc
    change sHatNew.trans tNew = sNew.trans tHatNew at hc
    rw [hs, ht] at hc
    exact DFunLike.ext _ _ fun v ↦ congrArg (fun f : E ≃L[ℝ] E ↦ f v) hc
  refine ⟨hs, ht, hsh, ?_⟩
  have h3 := congrArg (fun f : W ⟶ Z ↦ toArchetypeCLE f) (cond3 H₂' W X Y Z)
  rw [toArchetypeCLE_comp, toArchetypeCLE_comp] at h3
  change sHatNew.trans pStar = qStar.trans tHatNew at h3
  rw [← hsh] at h3; exact h3

/-- Operator form of `main.tex:701`: under `sHat.trans pStar = qStar.trans sHat`, `pStar = qStar`
iff `pStar` commutes with `sHat`. -/
theorem eq200_cle_comm_iff {sHat pStar qStar : E ≃L[ℝ] E}
    (heq : sHat.trans pStar = qStar.trans sHat) :
    pStar = qStar ↔ sHat.trans pStar = pStar.trans sHat := by
  refine ⟨fun h ↦ by rw [heq, h], fun hcomm ↦ ?_⟩
  have hq : qStar.trans sHat = pStar.trans sHat := heq.symm.trans hcomm
  refine DFunLike.ext _ _ fun v ↦ ?_
  have hv := congrArg (fun f : E ≃L[ℝ] E ↦ sHat.symm (f v)) hq
  simpa using hv.symm

end TrivializationEq200

section MatrixEq200

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Matrix form of `eq200` (`main.tex:699–701`) in a basis `b`: `[P*][Ŝ] = [Ŝ][Q*]`, and the
complementary square commutes (`[P*] = [Q*]`) iff `[P*]` commutes with `[Ŝ]`. -/
theorem eq200_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    {sHat pStar qStar : E ≃L[ℝ] E} (heq : sHat.trans pStar = qStar.trans sHat) :
    let mS := LinearMap.toMatrix b b sHat.toLinearMap
    let mP := LinearMap.toMatrix b b pStar.toLinearMap
    let mQ := LinearMap.toMatrix b b qStar.toLinearMap
    mP * mS = mS * mQ ∧ ((mP = mQ) ↔ mP * mS = mS * mP) := by
  intro mS mP mQ
  have hmul : mP * mS = mS * mQ := by
    dsimp only [mP, mS, mQ]; rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    congr 1; ext v; exact congrArg (· v) heq
  refine ⟨hmul, ⟨fun h ↦ by rw [hmul, h], fun hcomm ↦ ?_⟩⟩
  have hmul' : mS * mQ = mS * mP := hmul.symm.trans hcomm
  have hSL : LinearMap.toMatrix b b sHat.symm.toLinearMap * mS = 1 := by
    dsimp only [mS]; rw [← LinearMap.toMatrix_comp]
    have hid : sHat.symm.toLinearMap.comp sHat.toLinearMap = LinearMap.id := by ext v; simp
    rw [hid, LinearMap.toMatrix_id]
  have hmul'' := congrArg (LinearMap.toMatrix b b sHat.symm.toLinearMap * ·) hmul'
  have hmul3 : (LinearMap.toMatrix b b sHat.symm.toLinearMap * mS) * mQ =
      (LinearMap.toMatrix b b sHat.symm.toLinearMap * mS) * mP := by
    simpa only [← Matrix.mul_assoc] using hmul''
  rw [hSL, one_mul, one_mul] at hmul3; exact hmul3.symm

end MatrixEq200

section PlanarRotationExamples

private def basis3CLM (i j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  (innerSL ℝ (b j)).smulRight (b i)

private lemma basis3CLM_apply (i j : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    basis3CLM i j v k = if k = i then v j else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [basis3CLM, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private def rotZCLM (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Real.cos θ • (basis3CLM 0 0 + basis3CLM 1 1) +
    Real.sin θ • (basis3CLM 1 0 - basis3CLM 0 1) + basis3CLM 2 2

private lemma rotZCLM_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    rotZCLM θ v k = match k with
      | 0 => Real.cos θ * v 0 - Real.sin θ * v 1
      | 1 => Real.sin θ * v 0 + Real.cos θ * v 1
      | 2 => v 2 := by
  fin_cases k <;> simp [rotZCLM, basis3CLM_apply] <;> ring

private lemma rotZCLM_comp (θ₁ θ₂ : ℝ) : (rotZCLM θ₁).comp (rotZCLM θ₂) = rotZCLM (θ₁ + θ₂) := by
  ext v k; fin_cases k <;> simp [rotZCLM_apply, Real.cos_add, Real.sin_add] <;> ring

private lemma rotZCLM_zero :
    rotZCLM 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext v k; fin_cases k <;> simp [rotZCLM_apply]

/-- Rotation by angle `θ` about the `z`-axis on `EuclideanSpace ℝ (Fin 3)`. -/
def rotZCLE (θ : ℝ) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.equivOfInverse' (rotZCLM θ) (rotZCLM (-θ))
    (by rw [rotZCLM_comp, add_neg_cancel, rotZCLM_zero])
    (by rw [rotZCLM_comp, neg_add_cancel, rotZCLM_zero])

@[simp]
theorem rotZCLE_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    rotZCLE θ v k = match k with
      | 0 => Real.cos θ * v 0 - Real.sin θ * v 1
      | 1 => Real.sin θ * v 0 + Real.cos θ * v 1
      | 2 => v 2 := rotZCLM_apply θ v k

@[simp]
theorem rotZCLE_zero :
    rotZCLE 0 = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext v k; fin_cases k <;> simp [rotZCLE_apply]

@[simp]
theorem rotZCLE_symm (θ : ℝ) : (rotZCLE θ).symm = rotZCLE (-θ) := by ext v; rfl

@[simp]
theorem rotZCLE_trans (θ₁ θ₂ : ℝ) : (rotZCLE θ₁).trans (rotZCLE θ₂) = rotZCLE (θ₁ + θ₂) := by
  ext v k; change (rotZCLM θ₂ (rotZCLM θ₁ v)) k = rotZCLM (θ₁ + θ₂) v k
  rw [← ContinuousLinearMap.comp_apply, rotZCLM_comp, add_comm]

/-- `z`-axis rotation matrix in `SO(3)` (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`). -/
def rotZMatrix (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 0, 2 => 0
    | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ  | 1, 2 => 0
    | 2, 0 => 0          | 2, 1 => 0           | 2, 2 => 1, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
      · nlinarith [Real.cos_sq_add_sin_sq θ]
      · ring
      · ring
      · nlinarith [Real.cos_sq_add_sin_sq θ]
    · rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]
      linear_combination Real.cos_sq_add_sin_sq θ⟩

/-- Matrix representation of `rotZCLE θ` in the standard orthonormal basis lies in `SO(3)`. -/
theorem rotZCLE_toMatrix (θ : ℝ) :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    LinearMap.toMatrix b.toBasis b.toBasis (rotZCLE θ).toLinearMap =
      (rotZMatrix θ : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro b; ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis]
  fin_cases i <;> fin_cases j <;> simp [rotZMatrix, rotZCLE_apply, b, EuclideanSpace.basisFun_apply]

private def rotXCLM (θ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  basis3CLM 0 0 + Real.cos θ • (basis3CLM 1 1 + basis3CLM 2 2) +
    Real.sin θ • (basis3CLM 2 1 - basis3CLM 1 2)

private lemma rotXCLM_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    rotXCLM θ v k = match k with
      | 0 => v 0
      | 1 => Real.cos θ * v 1 - Real.sin θ * v 2
      | 2 => Real.sin θ * v 1 + Real.cos θ * v 2 := by
  fin_cases k <;> simp [rotXCLM, basis3CLM_apply] <;> ring

private lemma rotXCLM_comp (θ₁ θ₂ : ℝ) : (rotXCLM θ₁).comp (rotXCLM θ₂) = rotXCLM (θ₁ + θ₂) := by
  ext v k; fin_cases k <;> simp [rotXCLM_apply, Real.cos_add, Real.sin_add] <;> ring

private lemma rotXCLM_zero :
    rotXCLM 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext v k; fin_cases k <;> simp [rotXCLM_apply]

/-- Rotation by angle `θ` about the `x`-axis on `EuclideanSpace ℝ (Fin 3)`. -/
def rotXCLE (θ : ℝ) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.equivOfInverse' (rotXCLM θ) (rotXCLM (-θ))
    (by rw [rotXCLM_comp, add_neg_cancel, rotXCLM_zero])
    (by rw [rotXCLM_comp, neg_add_cancel, rotXCLM_zero])

@[simp]
theorem rotXCLE_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    rotXCLE θ v k = match k with
      | 0 => v 0
      | 1 => Real.cos θ * v 1 - Real.sin θ * v 2
      | 2 => Real.sin θ * v 1 + Real.cos θ * v 2 := rotXCLM_apply θ v k

@[simp]
theorem rotXCLE_zero :
    rotXCLE 0 = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext v k; fin_cases k <;> simp [rotXCLE_apply]

@[simp]
theorem rotXCLE_symm (θ : ℝ) : (rotXCLE θ).symm = rotXCLE (-θ) := by ext v; rfl

@[simp]
theorem rotXCLE_trans (θ₁ θ₂ : ℝ) : (rotXCLE θ₁).trans (rotXCLE θ₂) = rotXCLE (θ₁ + θ₂) := by
  ext v k; change (rotXCLM θ₂ (rotXCLM θ₁ v)) k = rotXCLM (θ₁ + θ₂) v k
  rw [← ContinuousLinearMap.comp_apply, rotXCLM_comp, add_comm]

private lemma contDiff_rotZCLM {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) ↦ rotZCLM (θ p)) :=
  (((Real.contDiff_cos.comp hθ).smul contDiff_const).add
    ((Real.contDiff_sin.comp hθ).smul contDiff_const)).add contDiff_const

private lemma contDiff_rotXCLM {θ : EuclideanSpace ℝ (Fin 3) → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) ↦ rotXCLM (θ p)) :=
  (contDiff_const.add ((Real.contDiff_cos.comp hθ).smul contDiff_const)).add
    ((Real.contDiff_sin.comp hθ).smul contDiff_const)

private lemma toArchetypeCLE_stdModelFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V : OneJetObj 𝓘(ℝ, E) E) :
    toArchetypeCLE (triclinicArrow
      (FrameField.stdModelFrame E).materialSubgroupoid_isTriclinicUniform U V) =
      ContinuousLinearEquiv.refl ℝ E := by
  rw [FrameField.triclinicArrow_materialSubgroupoid]
  refine DFunLike.ext _ _ fun v ↦ ?_
  rw [toArchetypeCLE, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    OneJetObj.toCLE_ofCLE, FrameField.materialIso_apply, NormedSpace.fromTangentSpace_apply,
    FrameField.stdModelFrame_symm_apply, NormedSpace.fromTangentSpace_symm_apply,
    FrameField.stdModelFrame_apply, ContinuousLinearEquiv.refl_apply]

private lemma toArchetypeCLE_ofModelSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E → E ≃L[ℝ] E) (hQ : ContDiff ℝ ∞ (fun p ↦ (Q p : E →L[ℝ] E)))
    (U V : OneJetObj 𝓘(ℝ, E) E) :
    toArchetypeCLE (triclinicArrow
      (FrameField.ofModelSpace Q hQ).materialSubgroupoid_isTriclinicUniform U V) =
      (Q U.as).symm.trans (Q V.as) := by
  rw [FrameField.triclinicArrow_materialSubgroupoid]
  refine DFunLike.ext _ _ fun v ↦ ?_
  rw [toArchetypeCLE, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    OneJetObj.toCLE_ofCLE, FrameField.materialIso_apply, NormedSpace.fromTangentSpace_apply,
    FrameField.ofModelSpace_symm_apply, NormedSpace.fromTangentSpace_symm_apply,
    FrameField.ofModelSpace_apply]
  rfl

/-- Smooth 3D frame field rotating by `θ p` around the `z`-axis at each point `p : ℝ³`. -/
def rotZFrameField (θ : EuclideanSpace ℝ (Fin 3) → ℝ) (hθ : ContDiff ℝ ∞ θ) :
    FrameField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  FrameField.ofModelSpace (fun p ↦ rotZCLE (θ p)) (contDiff_rotZCLM hθ)

private lemma rotZFrameField_apply (θ : EuclideanSpace ℝ (Fin 3) → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (x v : EuclideanSpace ℝ (Fin 3)) : rotZFrameField θ hθ x v = rotZCLE (θ x) v :=
  FrameField.ofModelSpace_apply (fun p ↦ rotZCLE (θ p)) (contDiff_rotZCLM hθ) x v

private lemma rotZFrameField_symm_apply (θ : EuclideanSpace ℝ (Fin 3) → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (x : EuclideanSpace ℝ (Fin 3)) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    (rotZFrameField θ hθ x).symm v = (rotZCLE (θ x)).symm v :=
  FrameField.ofModelSpace_symm_apply (fun p ↦ rotZCLE (θ p)) (contDiff_rotZCLM hθ) x v

private lemma toArchetypeCLE_rotZFrameField (θ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hθ : ContDiff ℝ ∞ θ)
    (U V : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    toArchetypeCLE (triclinicArrow (rotZFrameField θ hθ).materialSubgroupoid_isTriclinicUniform
      U V) = rotZCLE (θ V.as - θ U.as) := by
  rw [FrameField.triclinicArrow_materialSubgroupoid]
  refine DFunLike.ext _ _ fun v ↦ ?_
  rw [toArchetypeCLE, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
    OneJetObj.toCLE_ofCLE, FrameField.materialIso_apply, NormedSpace.fromTangentSpace_apply,
    rotZFrameField_symm_apply, NormedSpace.fromTangentSpace_symm_apply, rotZFrameField_apply,
    rotZCLE_symm, ← ContinuousLinearEquiv.trans_apply, rotZCLE_trans, sub_eq_neg_add]

/-- General planar `z`-axis rotation property (`main.tex:703`): whenever component 1 is constant
and component 2 varies by arbitrary smooth `z`-axis rotations `θ p`, commutativity of `rotZCLE`
implies every commuting square in `Q` has a commuting complementary square in `Qᵀ` (so all
opposite pairs are simultaneously 1- and 2-compatible). -/
theorem rotZFrameField_commutingSquare_symm (θ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hθ : ContDiff ℝ ∞ θ)
    {A B C D : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hsq : IsCommutingSquare
      (FrameField.stdModelFrame (EuclideanSpace ℝ (Fin 3))).materialSubgroupoid_isTriclinicUniform
      (rotZFrameField θ hθ).materialSubgroupoid_isTriclinicUniform A B C D) :
    IsCommutingSquare
      (rotZFrameField θ hθ).materialSubgroupoid_isTriclinicUniform
      (FrameField.stdModelFrame (EuclideanSpace ℝ (Fin 3))).materialSubgroupoid_isTriclinicUniform
      A B C D := by
  rw [isCommutingSquare_def] at hsq ⊢
  have h1 := congrArg toArchetypeCLE hsq
  rw [toArchetypeCLE_comp, toArchetypeCLE_comp, toArchetypeCLE_stdModelFrame,
    toArchetypeCLE_stdModelFrame, toArchetypeCLE_rotZFrameField,
    toArchetypeCLE_rotZFrameField] at h1
  have h1' : rotZCLE (θ B.as - θ A.as) = rotZCLE (θ D.as - θ C.as) :=
    DFunLike.ext _ _ fun v ↦ congrArg (fun f ↦ f v) h1
  have hsum : (rotZCLE (θ B.as - θ A.as)).trans (rotZCLE (θ D.as - θ B.as)) =
      (rotZCLE (θ B.as - θ A.as)).trans (rotZCLE (θ C.as - θ A.as)) := by
    calc
      (rotZCLE (θ B.as - θ A.as)).trans (rotZCLE (θ D.as - θ B.as))
        = rotZCLE ((θ C.as - θ A.as) + (θ D.as - θ C.as)) := by rw [rotZCLE_trans]; ring_nf
      _ = (rotZCLE (θ C.as - θ A.as)).trans (rotZCLE (θ D.as - θ C.as)) :=
        (rotZCLE_trans _ _).symm
      _ = (rotZCLE (θ C.as - θ A.as)).trans (rotZCLE (θ B.as - θ A.as)) := by rw [← h1']
      _ = (rotZCLE (θ B.as - θ A.as)).trans (rotZCLE (θ C.as - θ A.as)) := by
        rw [rotZCLE_trans, rotZCLE_trans, add_comm]
  have hcancel := congrArg (fun f ↦ (rotZCLE (θ B.as - θ A.as)).symm.trans f) hsum
  have hdiff : rotZCLE (θ D.as - θ B.as) = rotZCLE (θ C.as - θ A.as) :=
    DFunLike.ext _ _ fun v ↦ by
      have hv := congrArg (fun f ↦ f v) hcancel
      simp only [rotZCLE_symm, rotZCLE_trans] at hv
      rwa [show -(θ B.as - θ A.as) + (θ B.as - θ A.as + (θ D.as - θ B.as)) =
        θ D.as - θ B.as by ring,
        show -(θ B.as - θ A.as) + (θ B.as - θ A.as + (θ C.as - θ A.as)) =
        θ C.as - θ A.as by ring] at hv
  apply toArchetypeCLE_injective
  rw [toArchetypeCLE_comp, toArchetypeCLE_comp, toArchetypeCLE_stdModelFrame,
    toArchetypeCLE_stdModelFrame, toArchetypeCLE_rotZFrameField, toArchetypeCLE_rotZFrameField]
  exact DFunLike.ext _ _ fun v ↦ congrArg (fun f ↦ f v) hdiff

/-- Concrete 3D planar `z`-axis rotation example (`main.tex:703`, angles `0°, 10°, 30°, 40°`):
every commuting square in `Q` has a commuting complementary square in `Qᵀ` (so all opposite pairs
are simultaneously 1- and 2-compatible), and for planar points `W = (0,0,0), X = (1,0,0),
Y = (0,1,0), Z = (1,1,0)` with rotations `0, π/18, π/6, 2π/9`, the square commutes yet no two
distinct corners are materially isomorphic in the composite. -/
theorem planar_rotZ_compatible_and_noniso :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let θ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun p ↦ (Real.pi / 18) * ⟪b 0, p⟫_ℝ + (Real.pi / 6) * ⟪b 1, p⟫_ℝ
    have hθ : ContDiff ℝ ∞ θ :=
      (contDiff_const.mul (innerSL ℝ (b 0)).contDiff).add
        (contDiff_const.mul (innerSL ℝ (b 1)).contDiff)
    let P₁ := FrameField.stdModelFrame (EuclideanSpace ℝ (Fin 3))
    let P₂ := rotZFrameField θ hθ
    let h₁ := P₁.materialSubgroupoid_isTriclinicUniform
    let h₂ := P₂.materialSubgroupoid_isTriclinicUniform
    let W : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) := OneJetObj.mk 0
    let X : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
      OneJetObj.mk (b 0)
    let Y : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
      OneJetObj.mk (b 1)
    let Z : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
      OneJetObj.mk (b 0 + b 1)
    let pts : Fin 4 → OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
      fun i ↦ match i with | 0 => W | 1 => X | 2 => Y | 3 => Z
    (∀ A B C D : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsCommutingSquare h₁ h₂ A B C D →
        IsCommutingSquare h₂ h₁ A B C D ∧
          AreOneCompatible h₁ h₂ A C B D ∧ AreTwoCompatible h₁ h₂ A C B D ∧
          AreOneCompatible h₁ h₂ A B C D ∧ AreTwoCompatible h₁ h₂ A B C D) ∧
      W.as 2 = 0 ∧ X.as 2 = 0 ∧ Y.as 2 = 0 ∧ Z.as 2 = 0 ∧
      IsCommutingSquare h₁ h₂ W X Y Z ∧ IsCommutingSquare h₂ h₁ W X Y Z ∧
      θ W.as = 0 ∧ θ X.as = Real.pi / 18 ∧ θ Y.as = Real.pi / 6 ∧
        θ Z.as = 2 * Real.pi / 9 ∧
      (∀ i j : Fin 4, i ≠ j → misalignment h₁ h₂ (pts i) (pts j) ≠ 𝟙 (pts i)) := by
  intro b θ hθ P₁ P₂ h₁ h₂ W X Y Z pts
  have hcomm_all :
      ∀ A B C D : OneJetObj 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        IsCommutingSquare h₁ h₂ A B C D → IsCommutingSquare h₂ h₁ A B C D :=
    fun _ _ _ _ hsq ↦ rotZFrameField_commutingSquare_symm θ hθ hsq
  have hWθ : θ W.as = 0 := by simp [θ, W]
  have hXθ : θ X.as = Real.pi / 18 := by
    simp [θ, X, b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hYθ : θ Y.as = Real.pi / 6 := by
    simp [θ, Y, b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hZθ : θ Z.as = 2 * Real.pi / 9 := by
    simp only [θ, Z, b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    norm_num; ring
  have hsqW : IsCommutingSquare h₁ h₂ W X Y Z := by
    rw [isCommutingSquare_def]; apply toArchetypeCLE_injective
    rw [toArchetypeCLE_comp, toArchetypeCLE_comp, toArchetypeCLE_stdModelFrame,
      toArchetypeCLE_stdModelFrame, toArchetypeCLE_rotZFrameField,
      toArchetypeCLE_rotZFrameField, hWθ, hXθ, hYθ, hZθ]
    exact DFunLike.ext _ _ fun v ↦
      congrArg (fun f : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) ↦ f v)
        (show rotZCLE (Real.pi / 18 - 0) = rotZCLE (2 * Real.pi / 9 - Real.pi / 6) by
          congr 1; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, hsqW, hcomm_all W X Y Z hsqW, hWθ, hXθ, hYθ, hZθ, ?_⟩
  · intro A B C D hsq
    exact ⟨hcomm_all A B C D hsq, (prop_4_1_complementary_eq_transpose_iff h₁ h₂).mp
      ((prop_4_1_subset_iff_eq h₁ h₂).mp hcomm_all) A B C D hsq⟩
  · simp [W]
  · simp [X, b, EuclideanSpace.basisFun_apply]
  · simp [Y, b, EuclideanSpace.basisFun_apply]
  · simp [Z, b, EuclideanSpace.basisFun_apply]
  · intro i j hij hmis
    have hrot_mis : toArchetypeCLE (misalignment h₁ h₂ (pts i) (pts j)) =
        rotZCLE (θ (pts i).as - θ (pts j).as) := by
      rw [misalignment_def, toArchetypeCLE_comp, toArchetypeCLE_inv, toArchetypeCLE_stdModelFrame,
        toArchetypeCLE_rotZFrameField, rotZCLE_symm]
      exact DFunLike.ext _ _ fun v ↦ by simp [sub_eq_neg_add]
    have hcos : Real.cos |θ (pts i).as - θ (pts j).as| = Real.cos 0 := by
      have hid := congrArg (fun f : pts i ⟶ pts i ↦ toArchetypeCLE f (b 0) 0) hmis
      rw [hrot_mis, toArchetypeCLE_refl] at hid
      change (rotZCLE (θ (pts i).as - θ (pts j).as) (b 0)) 0 = (b 0) 0 at hid
      rw [rotZCLE_apply] at hid
      simp only [b, EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_eq_same,
        ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, mul_one, mul_zero,
        sub_zero] at hid
      rw [Real.cos_abs, hid, Real.cos_zero]
    have hθ_val (k : Fin 4) : θ (pts k).as = match k with
        | 0 => 0 | 1 => Real.pi / 18 | 2 => Real.pi / 6 | 3 => 2 * Real.pi / 9 := by
      fin_cases k <;> simp [pts, hWθ, hXθ, hYθ, hZθ]
    have hbounds (k : Fin 4) : 0 ≤ θ (pts k).as ∧ θ (pts k).as ≤ Real.pi := by
      rw [hθ_val]; fin_cases k <;> constructor <;> linarith [Real.pi_pos]
    have hPi := hbounds i; have hPj := hbounds j
    have habs_mem : |θ (pts i).as - θ (pts j).as| ∈ Set.Icc 0 Real.pi :=
      ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
    have hθeq : θ (pts i).as = θ (pts j).as := sub_eq_zero.mp (abs_eq_zero.mp
      (Real.strictAntiOn_cos.injOn habs_mem ⟨le_rfl, Real.pi_pos.le⟩ hcos))
    rw [hθ_val i, hθ_val j] at hθeq
    fin_cases i <;> fin_cases j
    all_goals first | exact hij rfl | linarith [Real.pi_pos]

/-- Concrete 3D non-commuting rotation counterexample (`main.tex:703`): for 4 planar points
`(0,0,0), (1,0,0), (0,1,0), (1,1,0)` with component 1 constant and component 2 rotated by
`(rotZ (π/2 * y)).trans (rotX (π/2 * x))`, the square commutes in `Q`, yet `A* ∉ Qᵀ`,
`(W, Y)` and `(X, Z)` fail 1-compatibility, `(W, X)` and `(Y, Z)` fail 2-compatibility, and
`[P*][Ŝ] ≠ [Ŝ][P*]`. -/
theorem planar_noncommuting_rotations_counterexample :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let Q₂ : E3 → E3 ≃L[ℝ] E3 := fun p ↦
      (rotZCLE (Real.pi / 2 * ⟪b 1, p⟫_ℝ)).trans (rotXCLE (Real.pi / 2 * ⟪b 0, p⟫_ℝ))
    have hQ₂ : ContDiff ℝ ∞ (fun p ↦ (Q₂ p : E3 →L[ℝ] E3)) := by
      have hθ₀ : ContDiff ℝ ∞ (fun p : E3 ↦ Real.pi / 2 * ⟪b 0, p⟫_ℝ) :=
        contDiff_const.mul (innerSL ℝ (b 0)).contDiff
      have hθ₁ : ContDiff ℝ ∞ (fun p : E3 ↦ Real.pi / 2 * ⟪b 1, p⟫_ℝ) :=
        contDiff_const.mul (innerSL ℝ (b 1)).contDiff
      have heq : (fun p : E3 ↦ (Q₂ p : E3 →L[ℝ] E3)) =
          fun p ↦ (rotXCLM (Real.pi / 2 * ⟪b 0, p⟫_ℝ)).comp
            (rotZCLM (Real.pi / 2 * ⟪b 1, p⟫_ℝ)) := rfl
      rw [heq]; exact (contDiff_rotXCLM hθ₀).clm_comp (contDiff_rotZCLM hθ₁)
    let P₁ := FrameField.stdModelFrame E3
    let P₂ := FrameField.ofModelSpace Q₂ hQ₂
    let h₁ := P₁.materialSubgroupoid_isTriclinicUniform
    let h₂ := P₂.materialSubgroupoid_isTriclinicUniform
    let W : OneJetObj 𝓘(ℝ, E3) E3 := OneJetObj.mk 0
    let X : OneJetObj 𝓘(ℝ, E3) E3 := OneJetObj.mk (b 0)
    let Y : OneJetObj 𝓘(ℝ, E3) E3 := OneJetObj.mk (b 1)
    let Z : OneJetObj 𝓘(ℝ, E3) E3 := OneJetObj.mk (b 0 + b 1)
    let sHat := toArchetypeCLE (triclinicArrow h₂ W X)
    let tHat := toArchetypeCLE (triclinicArrow h₂ Y Z)
    let sStar := toArchetypeCLE (triclinicArrow h₂ W Y)
    let pStar := toArchetypeCLE (triclinicArrow h₂ X Z)
    IsCommutingSquare h₁ h₂ W X Y Z ∧ sHat = tHat ∧ ¬IsCommutingSquare h₂ h₁ W X Y Z ∧
      ¬AreOneCompatible h₁ h₂ W Y X Z ∧ ¬AreTwoCompatible h₁ h₂ W X Y Z ∧
      pStar.trans sHat ≠ sHat.trans pStar ∧ sStar ≠ pStar := by
  intro E3 b Q₂ hQ₂ P₁ P₂ h₁ h₂ W X Y Z sHat tHat sStar pStar
  have hQ₂_eq (A B : OneJetObj 𝓘(ℝ, E3) E3) :
      toArchetypeCLE (triclinicArrow h₂ A B) = (Q₂ A.as).symm.trans (Q₂ B.as) :=
    toArchetypeCLE_ofModelSpace Q₂ hQ₂ A B
  have hQ_W : Q₂ W.as = ContinuousLinearEquiv.refl ℝ E3 :=
    DFunLike.ext _ _ fun v ↦ by
      simp [Q₂, W, ContinuousLinearEquiv.trans_apply]; rfl
  have hQ_X : Q₂ X.as = rotXCLE (Real.pi / 2) := DFunLike.ext _ _ fun v ↦ by
    simp [Q₂, X, b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      ContinuousLinearEquiv.trans_apply]; rfl
  have hQ_Y : Q₂ Y.as = rotZCLE (Real.pi / 2) := DFunLike.ext _ _ fun v ↦ by
    simp [Q₂, Y, b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      ContinuousLinearEquiv.trans_apply]
  have hQ_Z : Q₂ Z.as = (rotZCLE (Real.pi / 2)).trans (rotXCLE (Real.pi / 2)) :=
    DFunLike.ext _ _ fun v ↦ by
      simp [Q₂, Z, b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        ContinuousLinearEquiv.trans_apply]
  have hsHat_eq : sHat = rotXCLE (Real.pi / 2) := by
    rw [show sHat = toArchetypeCLE (triclinicArrow h₂ W X) from rfl, hQ₂_eq, hQ_W, hQ_X]
    exact DFunLike.ext _ _ fun _ ↦ rfl
  have htHat_eq : tHat = rotXCLE (Real.pi / 2) := by
    rw [show tHat = toArchetypeCLE (triclinicArrow h₂ Y Z) from rfl, hQ₂_eq, hQ_Y, hQ_Z]
    exact DFunLike.ext _ _ fun v ↦ by simp
  have hsStar_eq : sStar = rotZCLE (Real.pi / 2) := by
    rw [show sStar = toArchetypeCLE (triclinicArrow h₂ W Y) from rfl, hQ₂_eq, hQ_W, hQ_Y]
    exact DFunLike.ext _ _ fun _ ↦ rfl
  have hpStar_eq : pStar = (rotXCLE (-(Real.pi / 2))).trans
      ((rotZCLE (Real.pi / 2)).trans (rotXCLE (Real.pi / 2))) := by
    rw [show pStar = toArchetypeCLE (triclinicArrow h₂ X Z) from rfl, hQ₂_eq, hQ_X, hQ_Z,
      rotXCLE_symm]
  have hsq : IsCommutingSquare h₁ h₂ W X Y Z := by
    rw [isCommutingSquare_def]; apply toArchetypeCLE_injective
    rw [toArchetypeCLE_comp, toArchetypeCLE_comp, toArchetypeCLE_stdModelFrame,
      toArchetypeCLE_stdModelFrame]
    exact DFunLike.ext _ _ fun v ↦
      congrArg (fun f : E3 ≃L[ℝ] E3 ↦ f v) (hsHat_eq.trans htHat_eq.symm)
  have hsStar_b0 : sStar (b 0) = b 1 := by
    rw [hsStar_eq]; ext k; change (rotZCLE (Real.pi / 2) (b 0)) k = (b 1) k
    rw [rotZCLE_apply]; fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply]
  have hpStar_b0 : pStar (b 0) = b 2 := by
    rw [hpStar_eq]
    have hx_neg : rotXCLE (-(Real.pi / 2)) (b 0) = b 0 := by
      ext k; change (rotXCLE (-(Real.pi / 2)) (b 0)) k = (b 0) k
      rw [rotXCLE_apply]; fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply]
    have hz : rotZCLE (Real.pi / 2) (b 0) = b 1 := by
      ext k; change (rotZCLE (Real.pi / 2) (b 0)) k = (b 1) k
      rw [rotZCLE_apply]; fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply]
    have hx_pos : rotXCLE (Real.pi / 2) (b 1) = b 2 := by
      ext k; change (rotXCLE (Real.pi / 2) (b 1)) k = (b 2) k
      rw [rotXCLE_apply]; fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply]
    simp [hx_neg, hz, hx_pos]
  have hne_sp : sStar ≠ pStar := by
    intro h; have h2 := congrArg (fun f : E3 ≃L[ℝ] E3 ↦ f (b 0) 2) h
    rw [hsStar_b0, hpStar_b0] at h2; simp [b, EuclideanSpace.basisFun_apply] at h2
  have hnot_rev : ¬IsCommutingSquare h₂ h₁ W X Y Z := by
    intro hrev; rw [isCommutingSquare_def] at hrev; have hcle := congrArg toArchetypeCLE hrev
    rw [toArchetypeCLE_comp, toArchetypeCLE_comp, toArchetypeCLE_stdModelFrame,
      toArchetypeCLE_stdModelFrame] at hcle
    exact hne_sp (DFunLike.ext _ _ fun v ↦ (congrArg (fun f : E3 ≃L[ℝ] E3 ↦ f v) hcle).symm)
  have hnot1 : ¬AreOneCompatible h₁ h₂ W Y X Z := fun h1 ↦
    hnot_rev ((complementary_comm_iff_compatible h₁ h₂ hsq).mpr
      ⟨h1, twoCompatible_of_isCommutingSquare h₁ h₂ hsq⟩)
  have hnot2 : ¬AreTwoCompatible h₁ h₂ W X Y Z := fun h2 ↦
    hnot_rev ((complementary_comm_iff_compatible_wx_yz h₁ h₂ hsq).mpr
      ⟨oneCompatible_of_isCommutingSquare h₁ h₂ hsq, h2⟩)
  have hnot_comm : pStar.trans sHat ≠ sHat.trans pStar := by
    intro hcomm; have h2 := congrArg (fun f : E3 ≃L[ℝ] E3 ↦ f (b 0) 2) hcomm
    have hb0_fix : sHat (b 0) = b 0 := by
      rw [hsHat_eq]; ext k; change (rotXCLE (Real.pi / 2) (b 0)) k = (b 0) k
      rw [rotXCLE_apply]; fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply]
    have hb2_rot : sHat (b 2) = -b 1 := by
      rw [hsHat_eq]; ext k; change (rotXCLE (Real.pi / 2) (b 2)) k = (-b 1) k
      rw [rotXCLE_apply]; fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply]
    simp only [ContinuousLinearEquiv.trans_apply, hb0_fix, hpStar_b0, hb2_rot] at h2
    simp [b, EuclideanSpace.basisFun_apply] at h2
  exact ⟨hsq, hsHat_eq.trans htHat_eq.symm, hnot_rev, hnot1, hnot2, hnot_comm, hne_sp⟩

end PlanarRotationExamples

end

end Papers.arxiv_2112_13887

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Shi Jin, Chao-Kai Wen, Jiajia
   Guo, Michail Matthaiou, Bo Gao, "Model-based Learning Network for 3-D Localization in mmWave
   Communications", arXiv:2103.11122 (v1), https://arxiv.org/abs/2103.11122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.GeneralizedLeastSquares
public import Papers.arxiv_2103_11122.UEAlg1bAsymptotics
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# UE Forward Measurement Jacobian, CRLB Equivalence, and WLS Optimality

Formalization of the 6-D forward UE measurement map `m(x)`, its exact Fréchet derivative `D`,
Appendix B identities `(a)`–`(b)`, the relation `B₀ * D₀ = G₀`, CRLB equivalence, finite-sample
BLUE optimality, and small-noise CRLB attainment of Algorithm 1(b) (`paper.tex:755-764`, Remark 1;
Appendix B, `paper.tex:1476-1579`, eqs. `b1`, `335`–`p5`, `aa`, `bb`).

## Main declarations

* `ueForwardMeasMap`, `ueForwardMeasMap_at_true`: 6-D forward UE measurement map `m(x)`.
* `ueMeasJacobian`, `hasFDerivAt_ueForwardMeasMap`: forward Jacobian `D` and Fréchet derivative.
* `appendixB_identity_a`, `appendixB_identity_b`, `ueErrorJacobian_mul_measJacobian`,
  `ueMeasJacobian_injective_iff`, `crlbMatrix_ue_eq`: Appendix B identities and CRLB equivalence.
* `ueLinearizedWls`, `ueLinearizedWls_eq_glsEstimator`, `integral_ueLinearizedWls`,
  `integral_ueLinearizedWls_gaussian`, `cov_ueLinearizedWls_eq_crlb`,
  `cov_ueLinearizedWls_gaussian_eq_crlb`, `ueLinearizedWls_blue_optimal`: BLUE guarantees.
* `ueWlsJacobian_eq_crlb_mul`, `hasFDerivAt_ueAlg1bEstimate_crlb`: small-noise CRLB attainment for
  every `k ≥ 1` iterate of Algorithm 1(b).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2103_11122

/-! ### 1. Forward UE Measurement Map `m(x)` (`paper.tex:1485-1563`) -/

/-- Forward 6-D UE measurement map `m(x) = [r_{21}, rDot_{21}, ..., φ_1, θ_1, ...]ᵀ` as a
function of the 6-D state `x = [uᵀ, uDotᵀ]ᵀ` (`paper.tex:1485-1563`). -/
noncomputable def ueForwardMeasMap {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (φ₀ : Fin N → ℝ) (x : Fin 6 → ℝ) :
    UEMeasIdx N → ℝ
  | Sum.inl (i, k) =>
      if k = 0 then ueTdoa (statePos x) (b i.1) (b ⟨0, hN⟩)
      else ueFdoa (statePos x) (stateVel x) (b i.1) (b ⟨0, hN⟩)
  | Sum.inr (j, k) =>
      if k = 0 then azChart (φ₀ j) (statePos x - b j) else elChart (statePos x - b j)

lemma ueForwardMeasMap_def {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (φ₀ : Fin N → ℝ) (x : Fin 6 → ℝ) :
    ueForwardMeasMap hN b φ₀ x = fun idx => match idx with
      | Sum.inl (i, k) =>
          if k = 0 then ueTdoa (statePos x) (b i.1) (b ⟨0, hN⟩)
          else ueFdoa (statePos x) (stateVel x) (b i.1) (b ⟨0, hN⟩)
      | Sum.inr (j, k) =>
          if k = 0 then azChart (φ₀ j) (statePos x - b j) else elChart (statePos x - b j) := by
  rfl

@[simp] lemma ueForwardMeasMap_inl_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (φ₀ : Fin N → ℝ) (x : Fin 6 → ℝ)
    (i : {i : Fin N // i.val ≠ 0}) :
    ueForwardMeasMap hN b φ₀ x (Sum.inl (i, 0)) =
      ueTdoa (statePos x) (b i.1) (b ⟨0, hN⟩) := by rfl

@[simp] lemma ueForwardMeasMap_inl_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (φ₀ : Fin N → ℝ) (x : Fin 6 → ℝ)
    (i : {i : Fin N // i.val ≠ 0}) :
    ueForwardMeasMap hN b φ₀ x (Sum.inl (i, 1)) =
      ueFdoa (statePos x) (stateVel x) (b i.1) (b ⟨0, hN⟩) := by rfl

@[simp] lemma ueForwardMeasMap_inr_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (φ₀ : Fin N → ℝ) (x : Fin 6 → ℝ) (j : Fin N) :
    ueForwardMeasMap hN b φ₀ x (Sum.inr (j, 0)) = azChart (φ₀ j) (statePos x - b j) := by rfl

@[simp] lemma ueForwardMeasMap_inr_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (φ₀ : Fin N → ℝ) (x : Fin 6 → ℝ) (j : Fin N) :
    ueForwardMeasMap hN b φ₀ x (Sum.inr (j, 1)) = elChart (statePos x - b j) := by rfl

/-- Evaluation of `ueForwardMeasMap` at the true 6-D state `stateVec6 u uDot`. -/
theorem ueForwardMeasMap_at_true {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ₀ θ : Fin N → ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ₀ j) (θ j))
    (hθ : ∀ j : Fin N, θ j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ueForwardMeasMap hN b φ₀ (stateVec6 u uDot) = ueTrueMeasVec hN b u uDot φ₀ θ := by
  ext idx
  rcases idx with ⟨i, k⟩ | ⟨j, k⟩
  · fin_cases k <;> simp [ueForwardMeasMap_inl_zero, ueForwardMeasMap_inl_one]
  · fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp only [ueForwardMeasMap_inr_zero, statePos_stateVec6, ueTrueMeasVec_inr_zero]
      rw [hdir j]
      exact azChart_at_unitDir (ueRange_pos (hne j)) (Real.cos_pos_of_mem_Ioo (hθ j))
    · simp only [ueForwardMeasMap_inr_one, statePos_stateVec6, ueTrueMeasVec_inr_one]
      rw [hdir j]; exact elChart_at_unitDir (ueRange_pos (hne j)) (hθ j)

/-! ### 2. Forward UE Measurement Jacobian `D` (`paper.tex:1487-1563`) -/

/-- Forward UE measurement Jacobian `D = ∂m / ∂xᵀ ∈ ℝ^{(4N - 2) × 6}` (`paper.tex:1487-1563`,
eqs. `335`–`p5`). -/
noncomputable def ueMeasJacobian {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) : Matrix (UEMeasIdx N) (Fin 6) ℝ :=
  Matrix.of fun idx => match idx with
    | Sum.inl (i, k) =>
        let rᵢ := ueRange u (b i.1); let r₁ := ueRange u (b ⟨0, hN⟩)
        let rDotᵢ := ueRangeRate u uDot (b i.1); let rDot₁ := ueRangeRate u uDot (b ⟨0, hN⟩)
        if k = 0 then stateRow6 (rᵢ⁻¹ • (u - b i.1) - r₁⁻¹ • (u - b ⟨0, hN⟩)) 0
        else stateRow6 ((rDot₁ / r₁ ^ 2) • (u - b ⟨0, hN⟩) - (rDotᵢ / rᵢ ^ 2) • (u - b i.1) +
            rᵢ⁻¹ • uDot - r₁⁻¹ • uDot) (rᵢ⁻¹ • (u - b i.1) - r₁⁻¹ • (u - b ⟨0, hN⟩))
    | Sum.inr (j, k) =>
        let rⱼ := ueRange u (b j)
        if k = 0 then stateRow6 (((rⱼ * Real.cos (θ j))⁻¹) • azOrthVec (φ j)) 0
        else stateRow6 (rⱼ⁻¹ • elOrthVec (φ j) (θ j)) 0

lemma ueMeasJacobian_def {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) :
    ueMeasJacobian hN b u uDot φ θ = Matrix.of fun idx => match idx with
      | Sum.inl (i, k) =>
          let rᵢ := ueRange u (b i.1); let r₁ := ueRange u (b ⟨0, hN⟩)
          let rDotᵢ := ueRangeRate u uDot (b i.1); let rDot₁ := ueRangeRate u uDot (b ⟨0, hN⟩)
          if k = 0 then stateRow6 (rᵢ⁻¹ • (u - b i.1) - r₁⁻¹ • (u - b ⟨0, hN⟩)) 0
          else stateRow6 ((rDot₁ / r₁ ^ 2) • (u - b ⟨0, hN⟩) - (rDotᵢ / rᵢ ^ 2) • (u - b i.1) +
              rᵢ⁻¹ • uDot - r₁⁻¹ • uDot) (rᵢ⁻¹ • (u - b i.1) - r₁⁻¹ • (u - b ⟨0, hN⟩))
      | Sum.inr (j, k) =>
          let rⱼ := ueRange u (b j)
          if k = 0 then stateRow6 (((rⱼ * Real.cos (θ j))⁻¹) • azOrthVec (φ j)) 0
          else stateRow6 (rⱼ⁻¹ • elOrthVec (φ j) (θ j)) 0 := by rfl

private lemma ueMeasJacobian_mulVec_of_row {N : ℕ} {hN : 0 < N}
    {b : Fin N → EuclideanSpace ℝ (Fin 3)} {u uDot : EuclideanSpace ℝ (Fin 3)}
    {φ θ : Fin N → ℝ} {x : Fin 6 → ℝ} {idx : UEMeasIdx N} {p v : EuclideanSpace ℝ (Fin 3)}
    (hrow : ∀ c, ueMeasJacobian hN b u uDot φ θ idx c = stateRow6 p v c) :
    (ueMeasJacobian hN b u uDot φ θ *ᵥ x) idx = ⟪p, statePos x⟫ + ⟪v, stateVel x⟫ := by
  rw [Matrix.mulVec, funext hrow, stateRow6_dotProduct]

private lemma ueMeasJacobian_mulVec_of_row_zero {N : ℕ} {hN : 0 < N}
    {b : Fin N → EuclideanSpace ℝ (Fin 3)} {u uDot : EuclideanSpace ℝ (Fin 3)}
    {φ θ : Fin N → ℝ} {x : Fin 6 → ℝ} {idx : UEMeasIdx N} {p : EuclideanSpace ℝ (Fin 3)}
    (hrow : ∀ c, ueMeasJacobian hN b u uDot φ θ idx c = stateRow6 p 0 c) :
    (ueMeasJacobian hN b u uDot φ θ *ᵥ x) idx = ⟪p, statePos x⟫ := by
  rw [ueMeasJacobian_mulVec_of_row hrow, inner_zero_left, add_zero]

lemma ueMeasJacobian_mulVec_inl_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (x : Fin 6 → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    (ueMeasJacobian hN b u uDot φ θ *ᵥ x) (Sum.inl (i, 0)) =
      ⟪(ueRange u (b i.1))⁻¹ • (u - b i.1) - (ueRange u (b ⟨0, hN⟩))⁻¹ • (u - b ⟨0, hN⟩),
        statePos x⟫ :=
  ueMeasJacobian_mulVec_of_row_zero fun c => by
    simp only [ueMeasJacobian_def, Matrix.of_apply, ↓reduceIte]

lemma ueMeasJacobian_mulVec_inl_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (x : Fin 6 → ℝ) (i : {i : Fin N // i.val ≠ 0}) :
    (ueMeasJacobian hN b u uDot φ θ *ᵥ x) (Sum.inl (i, 1)) =
      ⟪(ueRangeRate u uDot (b ⟨0, hN⟩) / ueRange u (b ⟨0, hN⟩) ^ 2) • (u - b ⟨0, hN⟩) -
          (ueRangeRate u uDot (b i.1) / ueRange u (b i.1) ^ 2) • (u - b i.1) +
          (ueRange u (b i.1))⁻¹ • uDot - (ueRange u (b ⟨0, hN⟩))⁻¹ • uDot, statePos x⟫ +
        ⟪(ueRange u (b i.1))⁻¹ • (u - b i.1) - (ueRange u (b ⟨0, hN⟩))⁻¹ • (u - b ⟨0, hN⟩),
          stateVel x⟫ :=
  ueMeasJacobian_mulVec_of_row fun c => by
    simp only [ueMeasJacobian_def, Matrix.of_apply, one_ne_zero, ↓reduceIte]

lemma ueMeasJacobian_mulVec_inr_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (x : Fin 6 → ℝ) (j : Fin N) :
    (ueMeasJacobian hN b u uDot φ θ *ᵥ x) (Sum.inr (j, 0)) =
      ⟪((ueRange u (b j) * Real.cos (θ j))⁻¹) • azOrthVec (φ j), statePos x⟫ :=
  ueMeasJacobian_mulVec_of_row_zero fun c => by
    simp only [ueMeasJacobian_def, Matrix.of_apply, ↓reduceIte]

lemma ueMeasJacobian_mulVec_inr_one {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (x : Fin 6 → ℝ) (j : Fin N) :
    (ueMeasJacobian hN b u uDot φ θ *ᵥ x) (Sum.inr (j, 1)) =
      ⟪(ueRange u (b j))⁻¹ • elOrthVec (φ j) (θ j), statePos x⟫ :=
  ueMeasJacobian_mulVec_of_row_zero fun c => by
    simp only [ueMeasJacobian_def, Matrix.of_apply, one_ne_zero, ↓reduceIte]

private lemma continuous_vec3 {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous fun x => vec3 (f₀ x) (f₁ x) (f₂ x) := by
  simp_rw [vec3_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (h₀.matrixVecCons (h₁.matrixVecCons (h₂.matrixVecCons continuous_const)))

private noncomputable def statePosCLM : (Fin 6 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := statePos
    map_add' := fun x y => by ext i; fin_cases i <;> simp [statePos_def]
    map_smul' := fun c x => by ext i; fin_cases i <;> simp [statePos_def]
    cont := by
      change Continuous fun x : Fin 6 → ℝ => statePos x; simp_rw [statePos_def]
      exact continuous_vec3 (continuous_apply 0) (continuous_apply 1) (continuous_apply 2) }

private noncomputable def stateVelCLM : (Fin 6 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := stateVel
    map_add' := fun x y => by ext i; fin_cases i <;> simp [stateVel_def]
    map_smul' := fun c x => by ext i; fin_cases i <;> simp [stateVel_def]
    cont := by
      change Continuous fun x : Fin 6 → ℝ => stateVel x; simp_rw [stateVel_def]
      exact continuous_vec3 (continuous_apply 3) (continuous_apply 4) (continuous_apply 5) }

private lemma hasFDerivAt_ueRange_statePos {u uDot bⱼ : EuclideanSpace ℝ (Fin 3)}
    (hne : u ≠ bⱼ) :
    HasFDerivAt (fun x : Fin 6 → ℝ => ueRange (statePos x) bⱼ)
      ((innerSL ℝ ((ueRange u bⱼ)⁻¹ • (u - bⱼ))).comp statePosCLM) (stateVec6 u uDot) := by
  have h : HasFDerivAt norm ((innerSL ℝ) ((ueRange u bⱼ)⁻¹ • (u - bⱼ)))
      (statePos (stateVec6 u uDot) - bⱼ) := by
    rw [statePos_stateVec6, ueRange_def]; exact hasFDerivAt_norm_euclid (sub_ne_zero.mpr hne)
  exact (h.comp (stateVec6 u uDot) (statePosCLM.hasFDerivAt.sub_const bⱼ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp [ueRange_def, statePosCLM])

private lemma hasFDerivAt_ueRangeRate_state {u uDot bⱼ : EuclideanSpace ℝ (Fin 3)}
    (hne : u ≠ bⱼ) :
    let rⱼ := ueRange u bⱼ; let rDotⱼ := ueRangeRate u uDot bⱼ
    HasFDerivAt (fun x : Fin 6 → ℝ => ueRangeRate (statePos x) (stateVel x) bⱼ)
      ((innerSL ℝ (rⱼ⁻¹ • uDot - (rDotⱼ / rⱼ ^ 2) • (u - bⱼ))).comp statePosCLM +
        (innerSL ℝ (rⱼ⁻¹ • (u - bⱼ))).comp stateVelCLM) (stateVec6 u uDot) := by
  intro rⱼ rDotⱼ
  let x₀ := stateVec6 u uDot
  have hr_ne : rⱼ ≠ 0 := (ueRange_pos hne).ne'
  have hr_inv : HasFDerivAt (fun x : Fin 6 → ℝ => (ueRange (statePos x) bⱼ)⁻¹)
      ((-(rⱼ ^ 2)⁻¹) • ((innerSL ℝ (rⱼ⁻¹ • (u - bⱼ))).comp statePosCLM)) x₀ := by
    have hx0 : ueRange (statePos x₀) bⱼ = rⱼ := by dsimp only [x₀]; rw [statePos_stateVec6]
    simpa [Function.comp_def, hx0, rⱼ] using
      (hasDerivAt_inv (by rw [hx0]; exact hr_ne)).comp_hasFDerivAt x₀
        (hasFDerivAt_ueRange_statePos (uDot := uDot) hne)
  have hnum := (stateVelCLM.hasFDerivAt (x := x₀)).inner ℝ
    ((statePosCLM.hasFDerivAt (x := x₀)).sub_const bⱼ)
  refine ((hnum.mul hr_inv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    simp [ueRangeRate_def, statePosCLM, stateVelCLM, div_eq_mul_inv])).congr_fderiv ?_
  have hx0_pos : statePos x₀ = u := statePos_stateVec6 u uDot
  have hx0_vel : stateVel x₀ = uDot := stateVel_stateVec6 u uDot
  have hdot : ⟪uDot, u - bⱼ⟫ = rDotⱼ * rⱼ := by
    dsimp only [rⱼ, rDotⱼ] at hr_ne ⊢; rw [ueRangeRate_def]; field_simp [hr_ne]
  ext dx
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, statePosCLM, stateVelCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, hx0_pos, hx0_vel,
    inner_sub_left, inner_smul_left, conj_trivial]
  rw [show ueRange u bⱼ = rⱼ from rfl, real_inner_comm (u - bⱼ) (stateVel dx), inner_sub_left, hdot]
  field_simp [hr_ne]; ring

/-- Exact Fréchet derivative of the 6-D forward UE measurement map `m(x)` at the true state
`stateVec6 u uDot` equals `ueMeasJacobian` (`D`, Appendix B, eqs. `335`–`p5`). -/
theorem hasFDerivAt_ueForwardMeasMap {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ₀ θ : Fin N → ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ₀ j) (θ j))
    (hθ : ∀ j : Fin N, θ j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasFDerivAt (ueForwardMeasMap hN b φ₀)
      ((Matrix.mulVecLin (ueMeasJacobian hN b u uDot φ₀ θ)).toContinuousLinearMap)
      (stateVec6 u uDot) := by
  let x₀ := stateVec6 u uDot
  apply hasFDerivAt_pi''
  rintro (⟨i, k⟩ | ⟨j, k⟩) <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · refine (((hasFDerivAt_ueRange_statePos (uDot := uDot) (hne i.1)).sub
      (hasFDerivAt_ueRange_statePos (uDot := uDot) (hne ⟨0, hN⟩))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [ueForwardMeasMap_inl_zero, ueTdoa_def]))
      |>.congr_fderiv ?_
    ext dx; simp [LinearMap.coe_toContinuousLinearMap', ueMeasJacobian_mulVec_inl_zero,
      statePosCLM, inner_sub_left, inner_smul_left, conj_trivial]
  · refine (((hasFDerivAt_ueRangeRate_state (uDot := uDot) (hne i.1)).sub
      (hasFDerivAt_ueRangeRate_state (uDot := uDot) (hne ⟨0, hN⟩))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [ueForwardMeasMap_inl_one, ueFdoa_def]))
      |>.congr_fderiv ?_
    ext dx
    simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.proj_apply,
      Matrix.mulVecLin_apply, ueMeasJacobian_mulVec_inl_one, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, statePosCLM, stateVelCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, inner_add_left,
      inner_sub_left, inner_smul_left, conj_trivial]
    ring
  · have haz := hasFDerivAt_azChart (r := ueRange u (b j)) (φ₀ := φ₀ j) (θ₀ := θ j)
      (ueRange_pos (hne j)) (Real.cos_pos_of_mem_Ioo (hθ j))
    rw [← hdir j, ← statePos_stateVec6 u uDot] at haz
    refine ((haz.comp x₀ (statePosCLM.hasFDerivAt.sub_const (b j))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [ueForwardMeasMap_inr_zero, statePosCLM]))
      |>.congr_fderiv ?_
    ext dx; simp [LinearMap.coe_toContinuousLinearMap', ueMeasJacobian_mulVec_inr_zero,
      statePosCLM, inner_smul_left, conj_trivial]
  · have hel := hasFDerivAt_elChart (r := ueRange u (b j)) (φ₀ := φ₀ j) (θ₀ := θ j)
      (ueRange_pos (hne j)) (hθ j)
    rw [← hdir j, ← statePos_stateVec6 u uDot] at hel
    refine ((hel.comp x₀ (statePosCLM.hasFDerivAt.sub_const (b j))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [ueForwardMeasMap_inr_one, statePosCLM]))
      |>.congr_fderiv ?_
    ext dx; simp [LinearMap.coe_toContinuousLinearMap', ueMeasJacobian_mulVec_inr_one,
      statePosCLM, inner_smul_left, conj_trivial]

/-! ### 3. Appendix B Identities `(a)` & `(b)` and `B₀ * D₀ = G₀` (`paper.tex:1568-1575`) -/

/-- Appendix B key identity `(a)` (`paper.tex:1568`, eq. `aa`):
`rᵢ • (rᵢ⁻¹ • (u - bᵢ) - r₁⁻¹ • (u - b₁)) = (b₁ - bᵢ) - rᵢ₁ • a₁`. -/
theorem appendixB_identity_a {u bᵢ b₁ : EuclideanSpace ℝ (Fin 3)} {φ₁ θ₁ : ℝ}
    (hi : u ≠ bᵢ) (h1 : u ≠ b₁) (hdir₁ : u - b₁ = ueRange u b₁ • unitDir φ₁ θ₁) :
    ueRange u bᵢ • ((ueRange u bᵢ)⁻¹ • (u - bᵢ) - (ueRange u b₁)⁻¹ • (u - b₁)) =
      (b₁ - bᵢ) - ueTdoa u bᵢ b₁ • unitDir φ₁ θ₁ := by
  have hrᵢ : ueRange u bᵢ ≠ 0 := (ueRange_pos hi).ne'
  have hr₁ : ueRange u b₁ ≠ 0 := (ueRange_pos h1).ne'
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hrᵢ, one_smul, hdir₁, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ hr₁, mul_one, ueTdoa_def, sub_smul]
  rw [show u - bᵢ = (b₁ - bᵢ) + (u - b₁) by abel, hdir₁]; abel

/-- Appendix B key identity `(b)` (`paper.tex:1569-1573`, eq. `bb`), proved via the orthonormal
frame expansion `eq_frame_sum φ₁ θ₁ uDot`. -/
theorem appendixB_identity_b {u uDot bᵢ b₁ : EuclideanSpace ℝ (Fin 3)} {φ₁ θ₁ : ℝ}
    (hi : u ≠ bᵢ) (h1 : u ≠ b₁) (hcos : Real.cos θ₁ ≠ 0)
    (hdir₁ : u - b₁ = ueRange u b₁ • unitDir φ₁ θ₁) :
    let rᵢ := ueRange u bᵢ; let r₁ := ueRange u b₁
    let rDotᵢ := ueRangeRate u uDot bᵢ; let rDot₁ := ueRangeRate u uDot b₁
    let rᵢ₁ := ueTdoa u bᵢ b₁
    let φDot₁ := ⟪azOrthVec φ₁, uDot⟫ / (r₁ * Real.cos θ₁)
    let θDot₁ := ⟪elOrthVec φ₁ θ₁, uDot⟫ / r₁
    rDotᵢ • (rᵢ⁻¹ • (u - bᵢ) - r₁⁻¹ • (u - b₁)) +
        rᵢ • ((rDot₁ / r₁ ^ 2) • (u - b₁) - (rDotᵢ / rᵢ ^ 2) • (u - bᵢ) +
          rᵢ⁻¹ • uDot - r₁⁻¹ • uDot) +
        (rᵢ₁ * φDot₁ * Real.cos θ₁) • azOrthVec φ₁ + (rᵢ₁ * θDot₁) • elOrthVec φ₁ θ₁ =
      -(ueFdoa u uDot bᵢ b₁) • unitDir φ₁ θ₁ := by
  intro rᵢ r₁ rDotᵢ rDot₁ rᵢ₁ φDot₁ θDot₁
  have hrᵢ : rᵢ ≠ 0 := (ueRange_pos hi).ne'
  have hr₁ : r₁ ≠ 0 := (ueRange_pos h1).ne'
  have hrDot₁ : ⟪unitDir φ₁ θ₁, uDot⟫ = rDot₁ := by
    rw [show rDot₁ = ueRangeRate u uDot b₁ from rfl, ueRangeRate_def, hdir₁, inner_smul_right,
      real_inner_comm uDot, mul_div_cancel_left₀ _ hr₁]
  have hframe := eq_frame_sum φ₁ θ₁ uDot
  rw [hrDot₁] at hframe
  conv_lhs => rw [hdir₁, hframe]
  rw [show rᵢ₁ = rᵢ - r₁ from ueTdoa_def u bᵢ b₁,
    show ueFdoa u uDot bᵢ b₁ = rDotᵢ - rDot₁ from ueFdoa_def u uDot bᵢ b₁]
  ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp only [φDot₁, θDot₁]; field_simp [hrᵢ, hr₁, hcos]; ring

/-- Fundamental UE Jacobian identity `B₀ * D₀ = G₀` linking `ueErrorJacobian`,
`ueMeasJacobian`, and `ueDesignMat` (`paper.tex:760`, Appendix B). -/
theorem ueErrorJacobian_mul_measJacobian {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0) :
    ueErrorJacobian hN b u uDot φ θ * ueMeasJacobian hN b u uDot φ θ =
      ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ) := by
  let B₀ := ueErrorJacobian hN b u uDot φ θ; let D₀ := ueMeasJacobian hN b u uDot φ θ
  let G₀ := ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ)
  suffices hvec : ∀ x : Fin 6 → ℝ, (B₀ * D₀) *ᵥ x = G₀ *ᵥ x by
    ext r c; simpa [Matrix.mulVec_single] using congrFun (hvec (Pi.single c 1)) r
  intro x; rw [← Matrix.mulVec_mulVec]
  let p := statePos x; let v := stateVel x
  ext idx
  rcases idx with ⟨i, k⟩ | ⟨j, k⟩ <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · change (B₀ *ᵥ (D₀ *ᵥ x)) (Sum.inl (i, 0)) = (G₀ *ᵥ x) (Sum.inl (i, 0))
    rw [ueErrorJacobian_mulVec_inl_zero, ueMeasJacobian_mulVec_inl_zero,
      ueDesignMat_mulVec_inl_zero]
    simp only [ueTrueMeasVec_inl_zero, ueTrueMeasVec_inr_zero, ueTrueMeasVec_inr_one]
    have ha := congrArg (fun w => ⟪w, p⟫)
      (appendixB_identity_a (hne i.1) (hne ⟨0, hN⟩) (hdir ⟨0, hN⟩))
    rw [inner_smul_left, conj_trivial] at ha; rw [← ha]; ring
  · change (B₀ *ᵥ (D₀ *ᵥ x)) (Sum.inl (i, 1)) = (G₀ *ᵥ x) (Sum.inl (i, 1))
    rw [ueErrorJacobian_mulVec_inl_one, ueMeasJacobian_mulVec_inl_zero,
      ueMeasJacobian_mulVec_inl_one, ueMeasJacobian_mulVec_inr_zero,
      ueMeasJacobian_mulVec_inr_one, ueDesignMat_mulVec_inl_one]
    simp only [ueTrueMeasVec_inl_zero, ueTrueMeasVec_inl_one, ueTrueMeasVec_inr_zero,
      ueTrueMeasVec_inr_one]
    let r₁ := ueRange u (b ⟨0, hN⟩); let φ₁ := φ ⟨0, hN⟩; let θ₁ := θ ⟨0, hN⟩
    let rᵢ₁ := ueTdoa u (b i.1) (b ⟨0, hN⟩)
    have hr₁ : r₁ ≠ 0 := (ueRange_pos (hne ⟨0, hN⟩)).ne'
    have hc₁ : Real.cos θ₁ ≠ 0 := hcos ⟨0, hN⟩
    have ha_v := congrArg (fun w => ⟪w, v⟫)
      (appendixB_identity_a (hne i.1) (hne ⟨0, hN⟩) (hdir ⟨0, hN⟩))
    rw [inner_smul_left, conj_trivial] at ha_v
    have hb_p := congrArg (fun w => ⟪w, p⟫)
      (appendixB_identity_b (uDot := uDot) (hne i.1) (hne ⟨0, hN⟩) hc₁ (hdir ⟨0, hN⟩))
    simp only [inner_add_left, inner_smul_left, conj_trivial] at hb_p
    have hc_coeff : rᵢ₁ * Real.cos θ₁ * ⟪azOrthVec φ₁, uDot⟫ *
        ⟪(r₁ * Real.cos θ₁)⁻¹ • azOrthVec φ₁, p⟫ =
        rᵢ₁ * (⟪azOrthVec φ₁, uDot⟫ / (r₁ * Real.cos θ₁)) * Real.cos θ₁ * ⟪azOrthVec φ₁, p⟫ := by
      rw [inner_smul_left, conj_trivial]; field_simp [hr₁, hc₁]
    have hd_coeff : rᵢ₁ * ⟪elOrthVec φ₁ θ₁, uDot⟫ * ⟪r₁⁻¹ • elOrthVec φ₁ θ₁, p⟫ =
        rᵢ₁ * (⟪elOrthVec φ₁ θ₁, uDot⟫ / r₁) * ⟪elOrthVec φ₁ θ₁, p⟫ := by
      rw [inner_smul_left, conj_trivial]; field_simp [hr₁]
    dsimp only [p, v] at ha_v hb_p hc_coeff hd_coeff ⊢
    rw [← ha_v]; linear_combination hb_p + hc_coeff + hd_coeff
  · change (B₀ *ᵥ (D₀ *ᵥ x)) (Sum.inr (j, 0)) = (G₀ *ᵥ x) (Sum.inr (j, 0))
    rw [ueErrorJacobian_mulVec_inr_zero, ueMeasJacobian_mulVec_inr_zero,
      ueDesignMat_mulVec_inr_zero, ueTrueMeasVec_inr_zero, inner_smul_left, conj_trivial]
    field_simp [(ueRange_pos (hne j)).ne', hcos j]
  · change (B₀ *ᵥ (D₀ *ᵥ x)) (Sum.inr (j, 1)) = (G₀ *ᵥ x) (Sum.inr (j, 1))
    rw [ueErrorJacobian_mulVec_inr_one, ueMeasJacobian_mulVec_inr_one,
      ueDesignMat_mulVec_inr_one, ueTrueMeasVec_inr_zero, ueTrueMeasVec_inr_one,
      inner_smul_left, conj_trivial]
    field_simp [(ueRange_pos (hne j)).ne']

/-- Injectivity of `D₀` is equivalent to injectivity of `G₀` whenever `B₀` is invertible. -/
theorem ueMeasJacobian_injective_iff {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0) :
    let m₀ := ueTrueMeasVec hN b u uDot φ θ
    Function.Injective (ueMeasJacobian hN b u uDot φ θ).mulVec ↔
      Function.Injective (ueDesignMat hN b m₀).mulVec := by
  intro m₀
  let B₀ := ueErrorJacobian hN b u uDot φ θ; let D₀ := ueMeasJacobian hN b u uDot φ θ
  have hBD := ueErrorJacobian_mul_measJacobian hN b u uDot φ θ hne hdir hcos
  have hB_inj : Function.Injective B₀.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_ueErrorJacobian hN b u uDot φ θ hne hcos)
  have hcomp : (B₀ * D₀).mulVec = B₀.mulVec ∘ D₀.mulVec :=
    funext fun x => (Matrix.mulVec_mulVec x B₀ D₀).symm
  rw [← hBD, hcomp]
  exact ⟨fun h => hB_inj.comp h, fun h => h.of_comp⟩

private lemma isUnit_transpose_ue {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) : IsUnit Aᵀ := by
  simpa [Matrix.isUnit_iff_isUnit_det] using hA

private lemma inv_conj_mul_right_of_isUnit_ue {n : Type*} [Fintype n] [DecidableEq n]
    {A C Q : Matrix n n ℝ} (hA : IsUnit A) (hC : IsUnit C) :
    (A * Q * C)⁻¹ = C⁻¹ * Q⁻¹ * A⁻¹ := by
  let _ : Invertible A := hA.invertible; let _ : Invertible C := hC.invertible
  by_cases hQ : Q.det = 0
  · have hAQ_det : (A * Q * C).det = 0 := by simp [Matrix.det_mul, hQ]
    simp [Matrix.inv_def, hQ, hAQ_det]
  · have hQ_unit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hQ)
    let _ : Invertible Q := hQ_unit.invertible
    refine Matrix.inv_eq_left_inv ?_
    calc (C⁻¹ * Q⁻¹ * A⁻¹) * (A * Q * C)
        = C⁻¹ * (Q⁻¹ * ((A⁻¹ * A) * Q)) * C := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp [Matrix.inv_mul_of_invertible]

/-- Remark 1 CRLB equivalence (`paper.tex:760`, Appendix B): for any noise covariance matrix `Q`,
the GLS Gram matrix `G₀ᵀ (B₀ Q B₀ᵀ)⁻¹ G₀` equals `D₀ᵀ Q⁻¹ D₀`, and `crlbMatrix D₀ Q` coincides
with `glsDispersionMatrix (ueErrorCov B₀ Q) G₀` and `((B₀⁻¹ G₀)ᵀ Q⁻¹ (B₀⁻¹ G₀))⁻¹`. -/
theorem crlbMatrix_ue_eq {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0) (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) :
    let m₀ := ueTrueMeasVec hN b u uDot φ θ; let B₀ := ueErrorJacobian hN b u uDot φ θ
    let D₀ := ueMeasJacobian hN b u uDot φ θ; let G₀ := ueDesignMat hN b m₀
    ProbabilityTheory.glsGramMatrix (ueErrorCov B₀ Q) G₀ = D₀ᵀ * Q⁻¹ * D₀ ∧
      crlbMatrix D₀ Q = ProbabilityTheory.glsDispersionMatrix (ueErrorCov B₀ Q) G₀ ∧
      ((B₀⁻¹ * G₀)ᵀ * Q⁻¹ * (B₀⁻¹ * G₀))⁻¹ = crlbMatrix D₀ Q := by
  intro m₀ B₀ D₀ G₀
  have hBD : B₀ * D₀ = G₀ := ueErrorJacobian_mul_measJacobian hN b u uDot φ θ hne hdir hcos
  have hB : IsUnit B₀ := isUnit_ueErrorJacobian hN b u uDot φ θ hne hcos
  let _ : Invertible B₀ := hB.invertible
  let _ : Invertible B₀ᵀ := (isUnit_transpose_ue hB).invertible
  have hD_eq : B₀⁻¹ * G₀ = D₀ := by
    rw [← hBD, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hcov_inv : (ueErrorCov B₀ Q)⁻¹ = (B₀ᵀ)⁻¹ * Q⁻¹ * B₀⁻¹ := by
    rw [ueErrorCov_def]; exact inv_conj_mul_right_of_isUnit_ue hB (isUnit_transpose_ue hB)
  have hgram : G₀ᵀ * (ueErrorCov B₀ Q)⁻¹ * G₀ = D₀ᵀ * Q⁻¹ * D₀ := by
    rw [← hBD, Matrix.transpose_mul, hcov_inv]
    calc (D₀ᵀ * B₀ᵀ) * ((B₀ᵀ)⁻¹ * Q⁻¹ * B₀⁻¹) * (B₀ * D₀)
        = D₀ᵀ * ((B₀ᵀ * (B₀ᵀ)⁻¹) * Q⁻¹ * ((B₀⁻¹ * B₀) * D₀)) := by simp only [Matrix.mul_assoc]
      _ = D₀ᵀ * Q⁻¹ * D₀ := by
            simp [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.mul_assoc]
  refine ⟨by rw [ProbabilityTheory.glsGramMatrix_def, hgram], ?_, by rw [hD_eq, crlbMatrix_def]⟩
  rw [crlbMatrix_def, ProbabilityTheory.glsDispersionMatrix_def,
    ProbabilityTheory.glsGramMatrix_def, hgram]

/-! ### 4. Linearized UE WLS Guarantees (`paper.tex:755-764`, Remark 1) -/

/-- First-order linearized UE WLS estimator `x⁰ + (G₀ᵀ W G₀)⁻¹ G₀ᵀ W (B₀ Δm)`
(`paper.tex:537, 756`). -/
noncomputable def ueLinearizedWls {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (W : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (Δm : UEMeasIdx N → ℝ) : Fin 6 → ℝ :=
  let m₀ := ueTrueMeasVec hN b u uDot φ θ
  stateVec6 u uDot + wlsEstimate W (ueDesignMat hN b m₀) (ueErrorJacobian hN b u uDot φ θ *ᵥ Δm)

lemma ueLinearizedWls_def {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    (W : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) (Δm : UEMeasIdx N → ℝ) :
    ueLinearizedWls hN b u uDot φ θ W Δm =
      let m₀ := ueTrueMeasVec hN b u uDot φ θ
      stateVec6 u uDot +
        wlsEstimate W (ueDesignMat hN b m₀) (ueErrorJacobian hN b u uDot φ θ *ᵥ Δm) := by rfl

@[simp] lemma ueLinearizedWls_apply {N : ℕ} (hN : 0 < N) (b : Fin N → EuclideanSpace ℝ (Fin 3))
    (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    (W : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) (Δm : UEMeasIdx N → ℝ) (j : Fin 6) :
    ueLinearizedWls hN b u uDot φ θ W Δm j =
      let m₀ := ueTrueMeasVec hN b u uDot φ θ
      stateVec6 u uDot j +
        wlsEstimate W (ueDesignMat hN b m₀) (ueErrorJacobian hN b u uDot φ θ *ᵥ Δm) j := by rfl

private lemma glsEstimator_linear_add_ue {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] {Ω : Matrix m m ℝ} (hΩ : Ω.PosDef)
    {X : Matrix m p ℝ} (hX : Function.Injective X.mulVec) (β : p → ℝ) (ε : m → ℝ) :
    ProbabilityTheory.glsEstimator Ω X (X *ᵥ β + ε) = β + ProbabilityTheory.glsEstimator Ω X ε := by
  have hdisp : ProbabilityTheory.glsDispersionMatrix Ω X * (Xᵀ * Ω⁻¹ * X) = 1 := by
    rw [← ProbabilityTheory.glsGramMatrix_def]
    exact ProbabilityTheory.glsDispersionMatrix_mul_glsGramMatrix hΩ hX
  calc ProbabilityTheory.glsEstimator Ω X (X *ᵥ β + ε)
      = (ProbabilityTheory.glsDispersionMatrix Ω X * (Xᵀ * Ω⁻¹ * X)) *ᵥ β +
          ProbabilityTheory.glsEstimator Ω X ε := by
            simp [ProbabilityTheory.glsEstimator_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
              Matrix.mul_assoc]
    _ = β + ProbabilityTheory.glsEstimator Ω X ε := by rw [hdisp, Matrix.one_mulVec]

/-- With optimal weighting `W = (B₀ Q B₀ᵀ)⁻¹`, `ueLinearizedWls` coincides with
`ProbabilityTheory.glsEstimator (ueErrorCov B₀ Q) G₀ (G₀ *ᵥ x₀ + B₀ *ᵥ Δm)`. -/
theorem ueLinearizedWls_eq_glsEstimator {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    {Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ} (hQ : Q.PosDef) (hne : ∀ j : Fin N, u ≠ b j)
    (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0)
    (hG₀ : Function.Injective (ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ)).mulVec)
    (Δm : UEMeasIdx N → ℝ) :
    let m₀ := ueTrueMeasVec hN b u uDot φ θ; let G₀ := ueDesignMat hN b m₀
    let B₀ := ueErrorJacobian hN b u uDot φ θ
    ueLinearizedWls hN b u uDot φ θ (ueErrorCov B₀ Q)⁻¹ Δm =
      ProbabilityTheory.glsEstimator (ueErrorCov B₀ Q) G₀ (G₀ *ᵥ stateVec6 u uDot + B₀ *ᵥ Δm) := by
  intro m₀ G₀ B₀
  have hCov : (ueErrorCov B₀ Q).PosDef :=
    posDef_ueErrorCov hQ (isUnit_ueErrorJacobian hN b u uDot φ θ hne hcos)
  let _ : Invertible (ueErrorCov B₀ Q) := hCov.isUnit.invertible
  have hW_unit : IsUnit (ueErrorCov B₀ Q)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hCov.isUnit
  rw [ueLinearizedWls_def]; dsimp only
  rw [wlsEstimate_eq_glsEstimator hW_unit, Matrix.inv_inv_of_invertible,
    glsEstimator_linear_add_ue hCov hG₀]

private lemma memLp_gaussian_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun ω : EuclideanSpace ℝ ι => ω i) 2
      (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) Q) := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    (IsGaussian.memLp_two_id (μ := ProbabilityTheory.multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Q)).continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

/-- First-order unbiasedness (`paper.tex:756`): under zero-mean integrable measurement noise `Δm`,
the expectation of `ueLinearizedWls` equals the true state `stateVec6 u uDot`. -/
theorem integral_ueLinearizedWls {N : ℕ} (hN : 0 < N)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    {Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ} (hQ : Q.PosDef) (hne : ∀ j : Fin N, u ≠ b j)
    (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0)
    (hG₀ : Function.Injective (ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ)).mulVec)
    (Δm : Ω' → UEMeasIdx N → ℝ) (hΔm_int : ∀ i, Integrable (fun ω => Δm ω i) μ)
    (hΔm_mean : ∀ i, ∫ ω, Δm ω i ∂μ = 0) :
    let B₀ := ueErrorJacobian hN b u uDot φ θ
    ∀ j : Fin 6,
      ∫ ω, ueLinearizedWls hN b u uDot φ θ (ueErrorCov B₀ Q)⁻¹ (Δm ω) j ∂μ =
        stateVec6 u uDot j := by
  intro B₀ j
  let m₀ := ueTrueMeasVec hN b u uDot φ θ; let G₀ := ueDesignMat hN b m₀
  let x₀ := stateVec6 u uDot; let Ω := ueErrorCov B₀ Q
  let ε : Ω' → UEMeasIdx N → ℝ := fun ω => B₀ *ᵥ Δm ω
  let Y : Ω' → UEMeasIdx N → ℝ := fun ω => G₀ *ᵥ x₀ + ε ω
  have hCov : Ω.PosDef := posDef_ueErrorCov hQ (isUnit_ueErrorJacobian hN b u uDot φ θ hne hcos)
  have hε_int : ∀ i, Integrable (fun ω => ε ω i) μ := fun i => by
    simp only [ε, Matrix.mulVec, dotProduct]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun k _ => (hΔm_int k).const_mul (B₀ i k)
  have hε_mean : ∀ i, ∫ ω, ε ω i ∂μ = 0 := fun i => by
    simp_rw [ε, Matrix.mulVec, dotProduct]
    rw [MeasureTheory.integral_finsetSum _ fun k _ => (hΔm_int k).const_mul (B₀ i k)]
    simp [integral_const_mul, hΔm_mean]
  have hlin_eq : (fun ω => ueLinearizedWls hN b u uDot φ θ Ω⁻¹ (Δm ω) j) =
      fun ω => ProbabilityTheory.glsEstimator Ω G₀ (Y ω) j := funext fun ω =>
    congrFun (ueLinearizedWls_eq_glsEstimator hN b u uDot φ θ hQ hne hcos hG₀ (Δm ω)) j
  rw [hlin_eq]
  exact ProbabilityTheory.integral_glsEstimator Ω G₀ x₀ Y ε
    (fun _ _ => rfl) hε_int hε_mean hCov hG₀ j

/-- Gaussian instantiation of `integral_ueLinearizedWls` on `multivariateGaussian 0 Q`. -/
theorem integral_ueLinearizedWls_gaussian {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    {Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ} (hQ : Q.PosDef) (hne : ∀ j : Fin N, u ≠ b j)
    (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0)
    (hG₀ : Function.Injective (ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ)).mulVec) :
    let B₀ := ueErrorJacobian hN b u uDot φ θ
    let μ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (UEMeasIdx N)) Q
    ∀ j : Fin 6,
      ∫ ω, ueLinearizedWls hN b u uDot φ θ (ueErrorCov B₀ Q)⁻¹ ω.ofLp j ∂μ =
        stateVec6 u uDot j := by
  intro B₀ μ j
  have hint : ∀ i : UEMeasIdx N, Integrable (fun ω : EuclideanSpace ℝ (UEMeasIdx N) => ω i) μ :=
    fun i => (memLp_gaussian_coord Q i).integrable one_le_two
  have hmean : ∀ i : UEMeasIdx N, ∫ ω : EuclideanSpace ℝ (UEMeasIdx N), ω i ∂μ = 0 := fun i => by
    rw [TauCeti.Probability.integral_eval_multivariateGaussian]; rfl
  exact integral_ueLinearizedWls hN b u uDot φ θ hQ hne hcos hG₀
    (fun ω : EuclideanSpace ℝ (UEMeasIdx N) => ω.ofLp) hint hmean j

/-- Remark 1 covariance attainment (`paper.tex:760`): under `L²` noise with covariance `Q`,
`ueLinearizedWls` achieves the exact CRLB covariance matrix `crlbMatrix D₀ Q`. -/
theorem cov_ueLinearizedWls_eq_crlb {N : ℕ} (hN : 0 < N)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    {Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ} (hQ : Q.PosDef) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0)
    (hG₀ : Function.Injective (ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ)).mulVec)
    (Δm : Ω' → UEMeasIdx N → ℝ) (hΔm_mem : ∀ i, MemLp (fun ω => Δm ω i) 2 μ)
    (hΔm_cov : ∀ i i', cov[fun ω => Δm ω i, fun ω => Δm ω i'; μ] = Q i i') :
    let B₀ := ueErrorJacobian hN b u uDot φ θ; let D₀ := ueMeasJacobian hN b u uDot φ θ
    ∀ j k : Fin 6,
      cov[fun ω => ueLinearizedWls hN b u uDot φ θ (ueErrorCov B₀ Q)⁻¹ (Δm ω) j,
        fun ω => ueLinearizedWls hN b u uDot φ θ (ueErrorCov B₀ Q)⁻¹ (Δm ω) k; μ] =
        crlbMatrix D₀ Q j k := by
  intro B₀ D₀ j k
  let m₀ := ueTrueMeasVec hN b u uDot φ θ; let G₀ := ueDesignMat hN b m₀
  let x₀ := stateVec6 u uDot; let Ω := ueErrorCov B₀ Q
  let ε : Ω' → UEMeasIdx N → ℝ := fun ω => B₀ *ᵥ Δm ω
  let Y : Ω' → UEMeasIdx N → ℝ := fun ω => G₀ *ᵥ x₀ + ε ω
  have hCov : Ω.PosDef := posDef_ueErrorCov hQ (isUnit_ueErrorJacobian hN b u uDot φ θ hne hcos)
  have hε_mem : ∀ i, MemLp (fun ω => ε ω i) 2 μ := fun i => by
    simp only [ε, Matrix.mulVec, dotProduct]
    exact MeasureTheory.memLp_finsetSum Finset.univ fun r _ => (hΔm_mem r).const_mul (B₀ i r)
  have hε_cov : ∀ i i', cov[fun ω => ε ω i, fun ω => ε ω i'; μ] = Ω i i' := fun i i' => by
    have hsum : ∀ r : UEMeasIdx N, (fun ω => ε ω r) = fun ω => ∑ l : UEMeasIdx N, B₀ r l * Δm ω l :=
      fun r => funext fun ω => by simp [ε, Matrix.mulVec, dotProduct]
    rw [hsum i, hsum i', covariance_fun_sum_fun_sum
      (fun l => (hΔm_mem l).const_mul (B₀ i l)) (fun l' => (hΔm_mem l').const_mul (B₀ i' l'))]
    have hterm : ∀ l l' : UEMeasIdx N,
        cov[fun ω => B₀ i l * Δm ω l, fun ω => B₀ i' l' * Δm ω l'; μ] =
          B₀ i l * Q l l' * B₀ i' l' := fun l l' => by
      rw [covariance_const_mul_left, covariance_const_mul_right, hΔm_cov l l']; ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    simp only [Ω, ueErrorCov_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hlin_eq : ∀ r : Fin 6, (fun ω => ueLinearizedWls hN b u uDot φ θ Ω⁻¹ (Δm ω) r) =
      fun ω => ProbabilityTheory.glsEstimator Ω G₀ (Y ω) r := fun r => funext fun ω =>
    congrFun (ueLinearizedWls_eq_glsEstimator hN b u uDot φ θ hQ hne hcos hG₀ (Δm ω)) r
  rw [hlin_eq j, hlin_eq k, ProbabilityTheory.cov_glsEstimator Ω G₀ x₀ Y ε
    (fun _ _ => rfl) hε_mem hε_cov hCov hG₀ j k,
    ← (crlbMatrix_ue_eq hN b u uDot φ θ hne hdir hcos Q).2.1]

/-- Gaussian instantiation of `cov_ueLinearizedWls_eq_crlb` on `multivariateGaussian 0 Q`. -/
theorem cov_ueLinearizedWls_gaussian_eq_crlb {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    {Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ} (hQ : Q.PosDef) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0)
    (hG₀ : Function.Injective (ueDesignMat hN b (ueTrueMeasVec hN b u uDot φ θ)).mulVec) :
    let B₀ := ueErrorJacobian hN b u uDot φ θ; let D₀ := ueMeasJacobian hN b u uDot φ θ
    let μ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (UEMeasIdx N)) Q
    ∀ j k : Fin 6,
      cov[fun ω => ueLinearizedWls hN b u uDot φ θ (ueErrorCov B₀ Q)⁻¹ ω.ofLp j,
        fun ω => ueLinearizedWls hN b u uDot φ θ (ueErrorCov B₀ Q)⁻¹ ω.ofLp k; μ] =
        crlbMatrix D₀ Q j k := by
  intro B₀ D₀ μ j k
  have hcov : ∀ i i' : UEMeasIdx N,
      cov[fun ω : EuclideanSpace ℝ (UEMeasIdx N) => ω i,
        fun ω : EuclideanSpace ℝ (UEMeasIdx N) => ω i'; μ] = Q i i' := fun i i' => by
    rw [← TauCeti.covMatrix_apply μ i i',
      TauCeti.Probability.covMatrix_multivariateGaussian _ hQ.posSemidef]
  exact cov_ueLinearizedWls_eq_crlb hN b u uDot φ θ hQ hne hdir hcos hG₀
    (fun ω : EuclideanSpace ℝ (UEMeasIdx N) => ω.ofLp) (memLp_gaussian_coord Q) hcov j k

/-- Aitken BLUE optimality (`paper.tex:760`): for every linear unbiased estimator matrix
`C : Matrix (Fin 6) (UEMeasIdx N) ℝ` satisfying `C * D₀ = 1`, `C Q Cᵀ - crlbMatrix D₀ Q` is
positive semidefinite. -/
theorem ueLinearizedWls_blue_optimal {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    {Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ} (hQ : Q.PosDef) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0)
    {C : Matrix (Fin 6) (UEMeasIdx N) ℝ} (hC : C * ueMeasJacobian hN b u uDot φ θ = 1) :
    (C * Q * Cᵀ - crlbMatrix (ueMeasJacobian hN b u uDot φ θ) Q).PosSemidef := by
  let m₀ := ueTrueMeasVec hN b u uDot φ θ; let B₀ := ueErrorJacobian hN b u uDot φ θ
  let D₀ := ueMeasJacobian hN b u uDot φ θ; let G₀ := ueDesignMat hN b m₀
  have hB : IsUnit B₀ := isUnit_ueErrorJacobian hN b u uDot φ θ hne hcos
  let _ : Invertible B₀ := hB.invertible
  let _ : Invertible B₀ᵀ := (isUnit_transpose_ue hB).invertible
  have hCov : (ueErrorCov B₀ Q).PosDef := posDef_ueErrorCov hQ hB
  have hD_inj : Function.Injective D₀.mulVec := fun v₁ v₂ hv => by
    have h := congrArg (C *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hC, Matrix.one_mulVec, Matrix.one_mulVec] at h
  have hG_inj : Function.Injective G₀.mulVec :=
    (ueMeasJacobian_injective_iff hN b u uDot φ θ hne hdir hcos).mp hD_inj
  have hBD : B₀ * D₀ = G₀ := ueErrorJacobian_mul_measJacobian hN b u uDot φ θ hne hdir hcos
  have hC' : (C * B₀⁻¹) * G₀ = 1 := by
    rw [← hBD]
    calc (C * B₀⁻¹) * (B₀ * D₀) = C * (B₀⁻¹ * B₀) * D₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one, hC]
  have hblue := ProbabilityTheory.aitken_blue_cov_sub_posSemidef hCov hG_inj hC'
  have hcov_eq : (C * B₀⁻¹) * ueErrorCov B₀ Q * (C * B₀⁻¹)ᵀ = C * Q * Cᵀ := by
    rw [ueErrorCov_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    calc (C * B₀⁻¹) * (B₀ * Q * B₀ᵀ) * ((B₀ᵀ)⁻¹ * Cᵀ)
        = C * ((B₀⁻¹ * B₀) * Q * (B₀ᵀ * (B₀ᵀ)⁻¹)) * Cᵀ := by simp only [Matrix.mul_assoc]
      _ = C * Q * Cᵀ := by simp [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible]
  rwa [hcov_eq, ← (crlbMatrix_ue_eq hN b u uDot φ θ hne hdir hcos Q).2.1] at hblue

/-- At optimal covariance weight `W₀ = (B₀ Q B₀ᵀ)⁻¹` with injective `D₀`, the WLS Jacobian
`M₀ = (G₀ᵀ W₀ G₀)⁻¹ G₀ᵀ W₀ B₀` equals `crlbMatrix D₀ Q * D₀ᵀ * Q⁻¹`, satisfies
`M₀ * Q * M₀ᵀ = crlbMatrix D₀ Q`, and is left-inverse to `D₀` (`M₀ * D₀ = 1`). -/
theorem ueWlsJacobian_eq_crlb_mul {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) (hQ : Q.PosDef) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0)
    (hD₀ : Function.Injective (ueMeasJacobian hN b u uDot φ θ).mulVec) :
    let m₀ := ueTrueMeasVec hN b u uDot φ θ; let G₀ := ueDesignMat hN b m₀
    let B₀ := ueErrorJacobian hN b u uDot φ θ; let D₀ := ueMeasJacobian hN b u uDot φ θ
    let W₀ := (ueErrorCov B₀ Q)⁻¹; let M₀ := (G₀ᵀ * W₀ * G₀)⁻¹ * G₀ᵀ * W₀ * B₀
    M₀ = crlbMatrix D₀ Q * D₀ᵀ * Q⁻¹ ∧ M₀ * Q * M₀ᵀ = crlbMatrix D₀ Q ∧ M₀ * D₀ = 1 := by
  intro m₀ G₀ B₀ D₀ W₀ M₀
  have hB : IsUnit B₀ := isUnit_ueErrorJacobian hN b u uDot φ θ hne hcos
  let _ : Invertible B₀ := hB.invertible
  let _ : Invertible B₀ᵀ := (isUnit_transpose_ue hB).invertible
  have hBD : B₀ * D₀ = G₀ := ueErrorJacobian_mul_measJacobian hN b u uDot φ θ hne hdir hcos
  have hW₀ : W₀ = (B₀ᵀ)⁻¹ * Q⁻¹ * B₀⁻¹ := by
    dsimp only [W₀]; rw [ueErrorCov_def]
    exact inv_conj_mul_right_of_isUnit_ue hB (isUnit_transpose_ue hB)
  have hgram : G₀ᵀ * W₀ * G₀ = D₀ᵀ * Q⁻¹ * D₀ := by
    simpa [ProbabilityTheory.glsGramMatrix_def, W₀] using
      (crlbMatrix_ue_eq hN b u uDot φ θ hne hdir hcos Q).1
  have hrhs : G₀ᵀ * W₀ * B₀ = D₀ᵀ * Q⁻¹ := by
    rw [← hBD, Matrix.transpose_mul, hW₀]
    calc (D₀ᵀ * B₀ᵀ) * ((B₀ᵀ)⁻¹ * Q⁻¹ * B₀⁻¹) * B₀
        = D₀ᵀ * ((B₀ᵀ * (B₀ᵀ)⁻¹) * Q⁻¹ * (B₀⁻¹ * B₀)) := by simp only [Matrix.mul_assoc]
      _ = D₀ᵀ * Q⁻¹ := by simp [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible]
  have hM₀ : M₀ = crlbMatrix D₀ Q * D₀ᵀ * Q⁻¹ := by
    dsimp only [M₀]
    calc (G₀ᵀ * W₀ * G₀)⁻¹ * G₀ᵀ * W₀ * B₀
        = (G₀ᵀ * W₀ * G₀)⁻¹ * (G₀ᵀ * W₀ * B₀) := by simp only [Matrix.mul_assoc]
      _ = crlbMatrix D₀ Q * D₀ᵀ * Q⁻¹ := by
            rw [hgram, hrhs, crlbMatrix_def]; simp [Matrix.mul_assoc]
  have hGram_pd : (D₀ᵀ * Q⁻¹ * D₀).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hQ.inv.conjTranspose_mul_mul_same hD₀
  let _ : Invertible (D₀ᵀ * Q⁻¹ * D₀) := hGram_pd.isUnit.invertible
  have hQinv_symm : (Q⁻¹)ᵀ = Q⁻¹ := hQ.inv.isHermitian.isSymm.eq
  have hCrlb_symm : (crlbMatrix D₀ Q)ᵀ = crlbMatrix D₀ Q := by
    rw [crlbMatrix_def]; exact hGram_pd.inv.isHermitian.isSymm.eq
  have hQinv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ hQ.det_pos.ne'.isUnit
  refine ⟨hM₀, ?_, ?_⟩
  · rw [hM₀, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hQinv_symm, hCrlb_symm, Matrix.mul_assoc (crlbMatrix D₀ Q * D₀ᵀ) Q⁻¹ Q,
      hQinv_mul, Matrix.mul_one]
    calc crlbMatrix D₀ Q * D₀ᵀ * (Q⁻¹ * (D₀ * crlbMatrix D₀ Q))
        = (crlbMatrix D₀ Q * (D₀ᵀ * Q⁻¹ * D₀)) * crlbMatrix D₀ Q := by
            simp only [Matrix.mul_assoc]
      _ = crlbMatrix D₀ Q := by
            rw [crlbMatrix_def, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  · rw [hM₀]; calc crlbMatrix D₀ Q * D₀ᵀ * Q⁻¹ * D₀
        = (D₀ᵀ * Q⁻¹ * D₀)⁻¹ * (D₀ᵀ * Q⁻¹ * D₀) := by rw [crlbMatrix_def]; simp [Matrix.mul_assoc]
      _ = 1 := Matrix.inv_mul_of_invertible (D₀ᵀ * Q⁻¹ * D₀)

/-- Remark 1 CRLB attainment for Algorithm 1(b) (`paper.tex:755-764`): for every iteration
`k ≥ 1`, `m ↦ ueAlg1bEstimate hN b Q m k` is Fréchet differentiable at `m₀` with derivative
`crlbMatrix D₀ Q * D₀ᵀ * Q⁻¹` (whose sandwich with `Q` equals `crlbMatrix D₀ Q`). -/
theorem hasFDerivAt_ueAlg1bEstimate_crlb {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3)) (φ θ : Fin N → ℝ)
    (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) (hQ : Q.PosDef) (hne : ∀ j : Fin N, u ≠ b j)
    (hθ : ∀ j : Fin N, θ j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hD₀ : Function.Injective (ueMeasJacobian hN b u uDot φ θ).mulVec) {k : ℕ} (hk : 1 ≤ k) :
    let m₀ := ueTrueMeasVec hN b u uDot φ θ; let D₀ := ueMeasJacobian hN b u uDot φ θ
    HasFDerivAt (fun m : UEMeasIdx N → ℝ => ueAlg1bEstimate hN b Q m k)
      ((Matrix.mulVecLin (crlbMatrix D₀ Q * D₀ᵀ * Q⁻¹)).toContinuousLinearMap) m₀ := by
  intro m₀ D₀
  let G₀ := ueDesignMat hN b m₀; let B₀ := ueErrorJacobian hN b u uDot φ θ
  let W₀ := (ueErrorCov B₀ Q)⁻¹
  have hcos_pos : ∀ j : Fin N, 0 < Real.cos (θ j) := fun j => Real.cos_pos_of_mem_Ioo (hθ j)
  have hcos : ∀ j : Fin N, Real.cos (θ j) ≠ 0 := fun j => (hcos_pos j).ne'
  have hG₀_inj : Function.Injective G₀.mulVec :=
    (ueMeasJacobian_injective_iff hN b u uDot φ θ hne hdir hcos).mp hD₀
  have hG0Q : IsUnit (G₀ᵀ * Q⁻¹ * G₀) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hQ.inv.conjTranspose_mul_mul_same hG₀_inj).isUnit
  have hCov : (ueErrorCov B₀ Q).PosDef :=
    posDef_ueErrorCov hQ (isUnit_ueErrorJacobian hN b u uDot φ θ hne hcos)
  have hG0W : IsUnit (G₀ᵀ * W₀ * G₀) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hCov.inv.conjTranspose_mul_mul_same hG₀_inj).isUnit
  have hder := hasFDerivAt_ueAlg1bEstimate hN b u uDot φ θ Q hne hcos_pos hdir hG0Q hG0W hk
  have hjac := (ueWlsJacobian_eq_crlb_mul hN b u uDot φ θ Q hQ hne hdir hcos hD₀).1
  dsimp only [m₀, G₀, B₀, D₀, W₀] at hjac hder ⊢
  rwa [← hjac]

end Papers.arxiv_2103_11122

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

public import Papers.arxiv_2103_11122.ScattererModel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Scatterer Forward Measurement Jacobian and Fundamental CRLB Matrix Identity

Formalization of the 4-D collinear forward measurement map `m^s(x̃^s)`, its exact Fréchet
derivative `D^s`, and the fundamental Jacobian identity `B^s * D^s = G^s * T` from
`paper.tex` (`arXiv:2103.11122v1`).

## Main declarations

* `rowVec4`, `scattererForwardMeasMap`, `scattererForwardMeasMap_at_true`: 4-D row packager and
  exact forward scatterer measurement map `m^s`.
* `scattererMeasJacobian`, `hasFDerivAt_scattererForwardMeasMap`: forward Jacobian `D^s` and
  its exact Fréchet derivative proof.
* `scattererErrorJacobian_mul_measJacobian`: fundamental matrix identity `B^s * D^s = G^s * T`.
* `scattererMeasJacobian_injective_iff`, `injective_scattererDesignMat_mul_collinearTransform`,
  `injective_scattererMeasJacobian`: full-column-rank non-degeneracy equivalence and geometric
  criterion.
* `crlbMatrix_scatterer_eq`: exact equivalence between `(D^sᵀ Q⁻¹ D^s)⁻¹` and the GLS
  dispersion matrix `((G^s T)ᵀ (B^s Q B^sᵀ)⁻¹ (G^s T))⁻¹`.

## Source correspondence (`paper.tex`, `arXiv:2103.11122v1`)

* Section IV-B (`paper.tex:654-700`) and Section IV-C (`paper.tex:755-764`, Remark 1).
* Appendix B (`\label{D}`, `paper.tex:1476-1579`, eqs. `b1`, `335`–`p5`, `aa`, `bb`).
-/

public section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2103_11122

/-! ### 1. Scatterer Forward Map `m^s(x̃^s)` and Jacobian `D^s` -/

/-- Pack a 3-D spatial gradient `p` and scalar velocity-magnitude derivative `v` as a 4-D row
vector `[p₀, p₁, p₂, v]ᵀ`. -/
def rowVec4 (p : EuclideanSpace ℝ (Fin 3)) (v : ℝ) : Fin 4 → ℝ :=
  ![p 0, p 1, p 2, v]

lemma rowVec4_def (p : EuclideanSpace ℝ (Fin 3)) (v : ℝ) :
    rowVec4 p v = ![p 0, p 1, p 2, v] := by rfl

lemma rowVec4_dotProduct (p : EuclideanSpace ℝ (Fin 3)) (v : ℝ) (x : Fin 4 → ℝ) :
    rowVec4 p v ⬝ᵥ x = ⟪p, state4Pos x⟫ + v * state4VelMag x :=
  dotProduct_stateVec4 p v x

/-- Forward scatterer measurement map `m^s(x̃^s) = [r_{n1}^s, rDot_{n1}^s, φ^s, θ^s]ᵀ` as a
function of the 4-D collinear scatterer state `x4 = [sᵀ, sDotMag]ᵀ`. -/
noncomputable def scattererForwardMeasMap
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (φ₀ : ℝ) (x4 : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![scattererTdoa u (state4Pos x4) bₙ b₁,
    scattererFdoa u uDot (state4Pos x4) (state4VelMag x4 • n_v) bₙ b₁,
    azChart φ₀ (state4Pos x4 - bₙ),
    elChart (state4Pos x4 - bₙ)]

lemma scattererForwardMeasMap_def
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (φ₀ : ℝ) (x4 : Fin 4 → ℝ) :
    scattererForwardMeasMap u uDot bₙ b₁ n_v φ₀ x4 =
      ![scattererTdoa u (state4Pos x4) bₙ b₁,
        scattererFdoa u uDot (state4Pos x4) (state4VelMag x4 • n_v) bₙ b₁,
        azChart φ₀ (state4Pos x4 - bₙ),
        elChart (state4Pos x4 - bₙ)] := by rfl

@[simp] lemma scattererForwardMeasMap_zero
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (φ₀ : ℝ) (x4 : Fin 4 → ℝ) :
    scattererForwardMeasMap u uDot bₙ b₁ n_v φ₀ x4 0 =
      scattererTdoa u (state4Pos x4) bₙ b₁ := by rfl

@[simp] lemma scattererForwardMeasMap_one
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (φ₀ : ℝ) (x4 : Fin 4 → ℝ) :
    scattererForwardMeasMap u uDot bₙ b₁ n_v φ₀ x4 1 =
      scattererFdoa u uDot (state4Pos x4) (state4VelMag x4 • n_v) bₙ b₁ := by rfl

@[simp] lemma scattererForwardMeasMap_two
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (φ₀ : ℝ) (x4 : Fin 4 → ℝ) :
    scattererForwardMeasMap u uDot bₙ b₁ n_v φ₀ x4 2 =
      azChart φ₀ (state4Pos x4 - bₙ) := by rfl

@[simp] lemma scattererForwardMeasMap_three
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (φ₀ : ℝ) (x4 : Fin 4 → ℝ) :
    scattererForwardMeasMap u uDot bₙ b₁ n_v φ₀ x4 3 =
      elChart (state4Pos x4 - bₙ) := by rfl

/-- Evaluation of `scattererForwardMeasMap` at the true 4-D state `stateVec4 s sDotMag`. -/
theorem scattererForwardMeasMap_at_true
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ₀ θ : ℝ}
    (hsb : s ≠ bₙ) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ₀ θ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    scattererForwardMeasMap u uDot bₙ b₁ n_v φ₀ (stateVec4 s sDotMag) =
      ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ₀, θ] := by
  have hd₁ : 0 < ‖s - bₙ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsb)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    scattererForwardMeasMap_zero, scattererForwardMeasMap_one, scattererForwardMeasMap_two,
    scattererForwardMeasMap_three, state4Pos_stateVec4, state4VelMag_stateVec4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
  · rw [hdir]; exact azChart_at_unitDir hd₁ hcos
  · rw [hdir]; exact elChart_at_unitDir hd₁ hθ

/-- Forward scatterer measurement Jacobian `D^s = ∂m^s / ∂(x̃^s)ᵀ ∈ ℝ^{4 × 4}`
(`paper.tex:1487-1563`, adapted to the 4-D collinear scatterer state). -/
noncomputable def scattererMeasJacobian
    (u uDot s bₙ n_v : EuclideanSpace ℝ (Fin 3)) (sDotMag φ θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let sDot := sDotMag • n_v
  let d₁ := ‖s - bₙ‖
  let d₂ := ‖u - s‖
  let dDot₁ := ⟪sDot, s - bₙ⟫ / d₁
  let dDot₂ := ⟪uDot - sDot, u - s⟫ / d₂
  ![rowVec4 ((1 / d₂) • (s - u) + (1 / d₁) • (s - bₙ)) 0,
    rowVec4 ((1 / d₁) • (sDot - dDot₁ • unitDir φ θ) -
      (1 / d₂) • (uDot - sDot - (dDot₂ / d₂) • (u - s)))
      ⟪n_v, (1 / d₂) • (s - u) + unitDir φ θ⟫,
    rowVec4 (((d₁ * Real.cos θ)⁻¹) • azOrthVec φ) 0,
    rowVec4 (d₁⁻¹ • elOrthVec φ θ) 0]

lemma scattererMeasJacobian_def
    (u uDot s bₙ n_v : EuclideanSpace ℝ (Fin 3)) (sDotMag φ θ : ℝ) :
    scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ =
      let sDot := sDotMag • n_v
      let d₁ := ‖s - bₙ‖
      let d₂ := ‖u - s‖
      let dDot₁ := ⟪sDot, s - bₙ⟫ / d₁
      let dDot₂ := ⟪uDot - sDot, u - s⟫ / d₂
      ![rowVec4 ((1 / d₂) • (s - u) + (1 / d₁) • (s - bₙ)) 0,
        rowVec4 ((1 / d₁) • (sDot - dDot₁ • unitDir φ θ) -
          (1 / d₂) • (uDot - sDot - (dDot₂ / d₂) • (u - s)))
          ⟪n_v, (1 / d₂) • (s - u) + unitDir φ θ⟫,
        rowVec4 (((d₁ * Real.cos θ)⁻¹) • azOrthVec φ) 0,
        rowVec4 (d₁⁻¹ • elOrthVec φ θ) 0] := by rfl

lemma scattererMeasJacobian_mulVec_zero
    (u uDot s bₙ n_v : EuclideanSpace ℝ (Fin 3)) (sDotMag φ θ : ℝ) (x : Fin 4 → ℝ) :
    (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ *ᵥ x) 0 =
      ⟪(1 / ‖u - s‖) • (s - u) + (1 / ‖s - bₙ‖) • (s - bₙ), state4Pos x⟫ := by
  change (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ 0) ⬝ᵥ x = _
  rw [scattererMeasJacobian_def]; dsimp; rw [rowVec4_dotProduct, zero_mul, add_zero]

lemma scattererMeasJacobian_mulVec_one
    (u uDot s bₙ n_v : EuclideanSpace ℝ (Fin 3)) (sDotMag φ θ : ℝ) (x : Fin 4 → ℝ) :
    (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ *ᵥ x) 1 =
      let sDot := sDotMag • n_v
      let d₁ := ‖s - bₙ‖
      let d₂ := ‖u - s‖
      let dDot₁ := ⟪sDot, s - bₙ⟫ / d₁
      let dDot₂ := ⟪uDot - sDot, u - s⟫ / d₂
      ⟪(1 / d₁) • (sDot - dDot₁ • unitDir φ θ) -
          (1 / d₂) • (uDot - sDot - (dDot₂ / d₂) • (u - s)), state4Pos x⟫ +
        ⟪n_v, (1 / d₂) • (s - u) + unitDir φ θ⟫ * state4VelMag x := by
  change (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ 1) ⬝ᵥ x = _
  rw [scattererMeasJacobian_def]; dsimp; rw [rowVec4_dotProduct]

lemma scattererMeasJacobian_mulVec_two
    (u uDot s bₙ n_v : EuclideanSpace ℝ (Fin 3)) (sDotMag φ θ : ℝ) (x : Fin 4 → ℝ) :
    (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ *ᵥ x) 2 =
      ⟪((‖s - bₙ‖ * Real.cos θ)⁻¹) • azOrthVec φ, state4Pos x⟫ := by
  change (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ 2) ⬝ᵥ x = _
  rw [scattererMeasJacobian_def]; dsimp; rw [rowVec4_dotProduct, zero_mul, add_zero]

lemma scattererMeasJacobian_mulVec_three
    (u uDot s bₙ n_v : EuclideanSpace ℝ (Fin 3)) (sDotMag φ θ : ℝ) (x : Fin 4 → ℝ) :
    (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ *ᵥ x) 3 =
      ⟪‖s - bₙ‖⁻¹ • elOrthVec φ θ, state4Pos x⟫ := by
  change (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ 3) ⬝ᵥ x = _
  rw [scattererMeasJacobian_def]; dsimp; rw [rowVec4_dotProduct, zero_mul, add_zero]

private noncomputable def state4PosCLM : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := state4Pos
    map_add' := fun x y => by ext i; fin_cases i <;> simp [state4Pos_def]
    map_smul' := fun c x => by ext i; fin_cases i <;> simp [state4Pos_def]
    cont := by
      change Continuous fun x : Fin 4 → ℝ => state4Pos x
      simp_rw [state4Pos_def, vec3_def]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        ((continuous_apply 0).matrixVecCons
          ((continuous_apply 1).matrixVecCons
            ((continuous_apply 2).matrixVecCons continuous_const))) }

private noncomputable def state4VelMagCLM : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 3

private lemma hasFDerivAt_state4Pos (x₀ : Fin 4 → ℝ) :
    HasFDerivAt state4Pos state4PosCLM x₀ := state4PosCLM.hasFDerivAt

private lemma hasFDerivAt_state4VelMag (x₀ : Fin 4 → ℝ) :
    HasFDerivAt state4VelMag state4VelMagCLM x₀ :=
  state4VelMagCLM.hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => by rw [state4VelMag_def]; rfl)

/-- Exact Fréchet derivative of the 4-D forward scatterer measurement map `m^s(x̃^s)` at the true
state `stateVec4 s sDotMag` equals `scattererMeasJacobian` (`D^s`). -/
theorem hasFDerivAt_scattererForwardMeasMap
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ₀ θ : ℝ}
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ₀ θ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasFDerivAt (scattererForwardMeasMap u uDot bₙ b₁ n_v φ₀)
      ((Matrix.mulVecLin
        (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ₀ θ)).toContinuousLinearMap)
      (stateVec4 s sDotMag) := by
  let x₀ := stateVec4 s sDotMag
  let sDot := sDotMag • n_v
  let d₁ := ‖s - bₙ‖
  let d₂ := ‖u - s‖
  have hd₁_pos : 0 < d₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hsb)
  have hd₂_pos : 0 < d₂ := norm_pos_iff.mpr (sub_ne_zero.mpr hus)
  have hd₁_ne : d₁ ≠ 0 := hd₁_pos.ne'
  have hd₂_ne : d₂ ≠ 0 := hd₂_pos.ne'
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have hpos_x₀ : state4Pos x₀ = s := state4Pos_stateVec4 s sDotMag
  have hvel_x₀ : state4VelMag x₀ = sDotMag := state4VelMag_stateVec4 s sDotMag
  have hp_sb : HasFDerivAt (fun x => state4Pos x - bₙ) state4PosCLM x₀ :=
    (hasFDerivAt_state4Pos x₀).sub_const bₙ
  have hp_us : HasFDerivAt (fun x => u - state4Pos x) (-state4PosCLM) x₀ :=
    (hasFDerivAt_state4Pos x₀).const_sub u
  have hd₁_fderiv : HasFDerivAt (fun x => ‖state4Pos x - bₙ‖)
      ((innerSL ℝ (d₁⁻¹ • (s - bₙ))).comp state4PosCLM) x₀ := by
    have h : HasFDerivAt norm ((innerSL ℝ) (d₁⁻¹ • (s - bₙ))) (state4Pos x₀ - bₙ) := by
      rw [hpos_x₀]; exact hasFDerivAt_norm_euclid (sub_ne_zero.mpr hsb)
    exact h.comp x₀ hp_sb
  have hd₂_fderiv : HasFDerivAt (fun x => ‖u - state4Pos x‖)
      ((innerSL ℝ (d₂⁻¹ • (u - s))).comp (-state4PosCLM)) x₀ := by
    have h : HasFDerivAt norm ((innerSL ℝ) (d₂⁻¹ • (u - s))) (u - state4Pos x₀) := by
      rw [hpos_x₀]; exact hasFDerivAt_norm_euclid (sub_ne_zero.mpr hus)
    exact h.comp x₀ hp_us
  have hd₁_inv : HasFDerivAt (fun x => ‖state4Pos x - bₙ‖⁻¹)
      ((-(d₁ ^ 2)⁻¹) • ((innerSL ℝ (d₁⁻¹ • (s - bₙ))).comp state4PosCLM)) x₀ := by
    have h := (hasDerivAt_inv (by rw [hpos_x₀]; exact hd₁_ne)).comp_hasFDerivAt x₀ hd₁_fderiv
    simpa [Function.comp_def, hpos_x₀, d₁] using h
  have hd₂_inv : HasFDerivAt (fun x => ‖u - state4Pos x‖⁻¹)
      ((-(d₂ ^ 2)⁻¹) • ((innerSL ℝ (d₂⁻¹ • (u - s))).comp (-state4PosCLM))) x₀ := by
    have h := (hasDerivAt_inv (by rw [hpos_x₀]; exact hd₂_ne)).comp_hasFDerivAt x₀ hd₂_fderiv
    simpa [Function.comp_def, hpos_x₀, d₂] using h
  have hsDot_fderiv : HasFDerivAt (fun x => state4VelMag x • n_v)
      (state4VelMagCLM.smulRight n_v) x₀ :=
    (hasFDerivAt_state4VelMag x₀).smul_const n_v
  have husDot_fderiv : HasFDerivAt (fun x => uDot - state4VelMag x • n_v)
      (-(state4VelMagCLM.smulRight n_v)) x₀ :=
    hsDot_fderiv.const_sub uDot
  have hnum₁_fderiv : HasFDerivAt (fun x => ⟪state4VelMag x • n_v, state4Pos x - bₙ⟫)
      ((innerSL ℝ (s - bₙ)).comp (state4VelMagCLM.smulRight n_v) +
        (innerSL ℝ sDot).comp state4PosCLM) x₀ := by
    have h := hsDot_fderiv.inner ℝ hp_sb
    refine h.congr_fderiv ?_
    ext dx
    simp [hpos_x₀, hvel_x₀, sDot, inner_smul_left, inner_sub_right, conj_trivial, real_inner_comm]
    ring
  have hnum₂_fderiv : HasFDerivAt (fun x => ⟪uDot - state4VelMag x • n_v, u - state4Pos x⟫)
      ((innerSL ℝ (u - s)).comp (-(state4VelMagCLM.smulRight n_v)) +
        (innerSL ℝ (uDot - sDot)).comp (-state4PosCLM)) x₀ := by
    have h := husDot_fderiv.inner ℝ hp_us
    refine h.congr_fderiv ?_
    ext dx
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, neg_apply,
      ContinuousLinearMap.smulRight_apply, fderivInnerCLM_apply, inner_neg_right, inner_neg_left,
      map_sub, ContinuousLinearMap.comp_neg, ContinuousLinearMap.sub_comp, neg_sub, add_apply,
      sub_apply, smul_apply, map_smul, coe_innerSL_apply, smul_eq_mul, hpos_x₀, hvel_x₀, sDot,
      inner_smul_left, inner_sub_left, inner_sub_right, conj_trivial]
    rw [real_inner_comm n_v u, real_inner_comm n_v s]
    ring
  apply hasFDerivAt_pi''; intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · have hrow0 : HasFDerivAt (fun x => scattererTdoa u (state4Pos x) bₙ b₁)
        ((innerSL ℝ (d₂⁻¹ • (u - s))).comp (-state4PosCLM) +
          (innerSL ℝ (d₁⁻¹ • (s - bₙ))).comp state4PosCLM) x₀ := by
      have h := (hd₂_fderiv.add hd₁_fderiv).sub_const (ueRange u b₁)
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp [scattererTdoa_def, scattererRange_def])
    refine hrow0.congr_fderiv ?_
    ext dx
    simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.proj_apply,
      Matrix.mulVecLin_apply, scattererMeasJacobian_mulVec_zero,
      add_apply, ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply,
      state4PosCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      one_div, inner_add_left, inner_smul_left, inner_sub_left, conj_trivial, inner_neg_right]
    simp only [d₁, d₂]
    ring
  · have hterm₁ := hnum₁_fderiv.mul hd₁_inv
    have hterm₂ := hnum₂_fderiv.mul hd₂_inv
    have hrow1 := (hterm₂.add hterm₁).sub_const (ueRangeRate u uDot b₁)
    refine (hrow1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp [scattererFdoa_def, scattererRangeRate_def, div_eq_mul_inv])).congr_fderiv ?_
    ext dx
    simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.proj_apply,
      Matrix.mulVecLin_apply, scattererMeasJacobian_mulVec_one,
      add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, hpos_x₀, hvel_x₀,
      state4PosCLM, state4VelMagCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    have hsb_L : ∀ w : EuclideanSpace ℝ (Fin 3), ⟪s - bₙ, w⟫ = d₁ * ⟪unitDir φ₀ θ, w⟫ := by
      intro w; rw [hdir, inner_smul_left, conj_trivial]
    have hsb_R : ∀ w : EuclideanSpace ℝ (Fin 3), ⟪w, s - bₙ⟫ = d₁ * ⟪w, unitDir φ₀ θ⟫ := by
      intro w; rw [hdir, inner_smul_right]
    dsimp only [sDot, d₁, d₂] at *
    simp only [state4VelMag_def, one_div, inner_add_right,
      inner_smul_left, inner_smul_right, inner_neg_right, conj_trivial]
    simp_rw [hsb_L, hsb_R]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, conj_trivial]
    rw [real_inner_comm (state4Pos dx) u, real_inner_comm (state4Pos dx) s,
      real_inner_comm (state4Pos dx) uDot, real_inner_comm (state4Pos dx) n_v,
      real_inner_comm (state4Pos dx) (unitDir φ₀ θ),
      real_inner_comm n_v u, real_inner_comm n_v s, real_inner_comm n_v (unitDir φ₀ θ)]
    field_simp [hd₁_ne, hd₂_ne]
    ring
  · have haz := hasFDerivAt_azChart (r := d₁) (φ₀ := φ₀) (θ₀ := θ) hd₁_pos hcos_pos
    rw [← hdir, ← hpos_x₀] at haz
    refine (haz.comp x₀ hp_sb).congr_fderiv ?_
    ext dx
    simp [LinearMap.coe_toContinuousLinearMap', scattererMeasJacobian_mulVec_two, state4PosCLM, d₁,
      inner_smul_left, conj_trivial]
  · have hel := hasFDerivAt_elChart (r := d₁) (φ₀ := φ₀) (θ₀ := θ) hd₁_pos hθ
    rw [← hdir, ← hpos_x₀] at hel
    refine (hel.comp x₀ hp_sb).congr_fderiv ?_
    ext dx
    simp [LinearMap.coe_toContinuousLinearMap', scattererMeasJacobian_mulVec_three, state4PosCLM,
      d₁, inner_smul_left, conj_trivial]

/-! ### 2. Fundamental Matrix Identity `B^s * D^s = G^s * T` and CRLB Equivalence -/

/-- Fundamental matrix identity `B^s * D^s = G^s * T` linking the equation-error Jacobian `B^s`,
forward measurement Jacobian `D^s`, design matrix `G^s`, and collinearity transform `T`
(`paper.tex:762`, Appendix B adapted to scatterer). -/
theorem scattererErrorJacobian_mul_measJacobian
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hcos : Real.cos θ ≠ 0) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ *
      scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ =
    scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v := by
  intro m₀
  let B := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
  let D := scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ
  let G := scattererDesignMat u uDot bₙ b₁ m₀
  let T := collinearTransform n_v
  let sDot := sDotMag • n_v
  let d₁ := ‖s - bₙ‖
  let d₂ := ‖u - s‖
  have hd₁ : d₁ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsb)
  have hd₂ : d₂ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hus)
  have hm2 : m₀ 2 = φ := rfl
  have hm3 : m₀ 3 = θ := rfl
  have hsb_a : s - bₙ = d₁ • unitDir φ θ := hdir
  have hbs_a : bₙ - s = -(d₁ • unitDir φ θ) := by rw [← neg_sub s bₙ, hsb_a]
  have hr_eq : m₀ 0 + ueRange u b₁ = d₂ + d₁ := by simp [m₀, scattererRange_def, d₁, d₂]
  have hrDot_eq : m₀ 1 + ueRangeRate u uDot b₁ =
      ⟪uDot - sDot, u - s⟫ / d₂ + ⟪sDot, s - bₙ⟫ / d₁ := by
    simp [m₀, scattererRangeRate_def, sDot, d₁, d₂]
  have hgeom : bₙ - u + (m₀ 0 + ueRange u b₁) • unitDir φ θ =
      (s - u) + d₂ • unitDir φ θ := by
    have hbnu : bₙ - u = (bₙ - s) + (s - u) := by abel
    rw [hbnu, hbs_a, hr_eq, add_smul]
    abel
  have ha_sDot : ⟪sDot, s - bₙ⟫ / d₁ = ⟪unitDir φ θ, sDot⟫ := by
    rw [hsb_a, inner_smul_right, real_inner_comm]; field_simp [hd₁]
  have ha_pos : ∀ x : Fin 4 → ℝ, ⟪s - bₙ, state4Pos x⟫ / d₁ = ⟪unitDir φ θ, state4Pos x⟫ := by
    intro x; rw [hsb_a, inner_smul_left, conj_trivial]; field_simp [hd₁]
  suffices hvec : ∀ x : Fin 4 → ℝ, (B * D) *ᵥ x = (G * T) *ᵥ x by
    ext i j
    have h := congrFun (hvec (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using h
  intro x
  rw [← Matrix.mulVec_mulVec, scattererDesignMat_mul_collinearTransform_mulVec]
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · change (B *ᵥ (D *ᵥ x)) 0 = _
    have hB0 : (B *ᵥ (D *ᵥ x)) 0 = 2 * d₂ * (D *ᵥ x) 0 := by
      simp [B, scattererErrorJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, d₂]
    rw [hB0, scattererMeasJacobian_mulVec_zero, scattererDesignMat_mulVec_zero, statePos_stateVec6,
      hm2, hm3, hgeom]
    simp only [inner_add_left, inner_smul_left, conj_trivial, one_div]
    have h1 : ‖s - bₙ‖⁻¹ * ⟪s - bₙ, state4Pos x⟫ = ⟪unitDir φ θ, state4Pos x⟫ := by
      rw [← div_eq_inv_mul]; exact ha_pos x
    rw [h1]
    dsimp only [d₂] at hd₂ ⊢
    field_simp [hd₂]
  · change (B *ᵥ (D *ᵥ x)) 1 = _
    let p := state4Pos x
    let v := state4VelMag x
    have hB1 : (B *ᵥ (D *ᵥ x)) 1 =
        (⟪uDot - sDot, u - s⟫ / d₂) * (D *ᵥ x) 0 + d₂ * (D *ᵥ x) 1 -
          (d₁ + d₂) * (⟪azOrthVec φ, sDot⟫ * Real.cos θ) * (D *ᵥ x) 2 -
          (d₁ + d₂) * ⟪elOrthVec φ θ, sDot⟫ * (D *ᵥ x) 3 := by
      simp only [Matrix.mulVec, dotProduct, scattererErrorJacobian_def, Nat.succ_eq_add_one,
        Nat.reduceAdd, neg_add_rev, Fin.isValue, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Matrix.cons_val_zero, Fin.sum_univ_four, Matrix.cons_val, B]
      dsimp [sDot, d₁, d₂] at *
      field_simp [hd₁, hd₂, hcos]
      ring
    have hframe := congrArg (fun w => ⟪w, p⟫) (eq_frame_sum φ θ sDot)
    simp only [inner_add_left, inner_smul_left, conj_trivial] at hframe
    rw [hB1, scattererMeasJacobian_mulVec_zero, scattererMeasJacobian_mulVec_one,
      scattererMeasJacobian_mulVec_two, scattererMeasJacobian_mulVec_three,
      scattererDesignMat_mulVec_one, statePos_stateVec6, stateVel_stateVec6]
    dsimp only
    have hgeom' : (m₀ 0 + ueRange u b₁) • unitDir φ θ + bₙ - u =
        (s - u) + d₂ • unitDir φ θ := by
      rw [← hgeom]; abel
    rw [hm2, hm3, hgeom', hrDot_eq]
    have h0' : ⟪(1 / d₂) • (s - u) + (1 / d₁) • (s - bₙ), p⟫ =
        d₂⁻¹ * ⟪s - u, p⟫ + ⟪unitDir φ θ, p⟫ := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, one_div]
      rw [← ha_pos x]
      ring
    have h1' : ⟪(1 / d₁) • (sDot - (⟪sDot, s - bₙ⟫ / d₁) • unitDir φ θ) -
        (1 / d₂) • (uDot - sDot - (⟪uDot - sDot, u - s⟫ / d₂ / d₂) • (u - s)), p⟫ =
        d₁⁻¹ * (⟪sDot, p⟫ - (⟪sDot, s - bₙ⟫ / d₁) * ⟪unitDir φ θ, p⟫) -
          d₂⁻¹ * (⟪uDot, p⟫ - ⟪sDot, p⟫ -
            (⟪uDot - sDot, u - s⟫ / d₂ / d₂) * (-⟪s - u, p⟫)) := by
      have hsu : ⟪u - s, p⟫ = -⟪s - u, p⟫ := by rw [← neg_sub s u, inner_neg_left]
      simp only [inner_sub_left, inner_smul_left, conj_trivial, one_div, sDot, hsu]
    have h2' : ⟪((d₁ * Real.cos θ)⁻¹) • azOrthVec φ, p⟫ =
        (d₁ * Real.cos θ)⁻¹ * ⟪azOrthVec φ, p⟫ := by rw [inner_smul_left, conj_trivial]
    have h3' : ⟪d₁⁻¹ • elOrthVec φ θ, p⟫ = d₁⁻¹ * ⟪elOrthVec φ θ, p⟫ := by
      rw [inner_smul_left, conj_trivial]
    have hvel_eq : ⟪n_v, (1 / d₂) • (s - u) + unitDir φ θ⟫ =
        d₂⁻¹ * ⟪s - u + d₂ • unitDir φ θ, n_v⟫ := by
      rw [inner_add_right, inner_smul_right, one_div, inner_add_left,
        inner_smul_left, conj_trivial, real_inner_comm n_v, real_inner_comm n_v]
      field_simp [hd₂]
    have hrhs_pos : ⟪(⟪uDot - sDot, u - s⟫ / d₂ + ⟪sDot, s - bₙ⟫ / d₁) • unitDir φ θ - uDot, p⟫ =
        (⟪uDot - sDot, u - s⟫ / d₂ + ⟪sDot, s - bₙ⟫ / d₁) * ⟪unitDir φ θ, p⟫ - ⟪uDot, p⟫ := by
      rw [inner_sub_left, inner_smul_left, conj_trivial]
    have hrhs_vel : ⟪s - u + d₂ • unitDir φ θ, v • n_v⟫ =
        v * ⟪s - u + d₂ • unitDir φ θ, n_v⟫ := by rw [inner_smul_right]
    have ha_sDot' : ⟪sDot, s - bₙ⟫ = d₁ * ⟪unitDir φ θ, sDot⟫ := by
      rw [hsb_a, inner_smul_right, real_inner_comm]
    change _ = ⟪(⟪uDot - sDot, u - s⟫ / d₂ + ⟪sDot, s - bₙ⟫ / d₁) • unitDir φ θ - uDot, p⟫ +
      ⟪s - u + d₂ • unitDir φ θ, v • n_v⟫
    dsimp [sDot, d₁, d₂] at *
    rw [h0', h1', h2', h3', hvel_eq, hrhs_pos, hrhs_vel, ha_sDot']
    field_simp [hd₁, hd₂, hcos]
    linear_combination (‖u - s‖ ^ 2 * (‖s - bₙ‖ + ‖u - s‖)) * hframe
  · change (B *ᵥ (D *ᵥ x)) 2 = _
    have hB2 : (B *ᵥ (D *ᵥ x)) 2 = d₁ * Real.cos θ * (D *ᵥ x) 2 := by
      simp [B, scattererErrorJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, d₁]
    rw [hB2, scattererMeasJacobian_mulVec_two, scattererDesignMat_mulVec_two, statePos_stateVec6,
      inner_smul_left, conj_trivial]
    dsimp [m₀, d₁] at *; field_simp [hd₁, hcos]
  · change (B *ᵥ (D *ᵥ x)) 3 = _
    have hB3 : (B *ᵥ (D *ᵥ x)) 3 = d₁ * (D *ᵥ x) 3 := by
      simp [B, scattererErrorJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four, d₁]
    rw [hB3, scattererMeasJacobian_mulVec_three, scattererDesignMat_mulVec_three,
      statePos_stateVec6, inner_smul_left, conj_trivial]
    dsimp [m₀, d₁] at *; field_simp [hd₁]

/-- Injectivity of `D^s` is equivalent to injectivity of `G^s * T` whenever `B^s` is invertible. -/
theorem scattererMeasJacobian_injective_iff
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hcos : Real.cos θ ≠ 0) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    Function.Injective (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ).mulVec ↔
      Function.Injective (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVec := by
  intro m₀
  have hBD := scattererErrorJacobian_mul_measJacobian (uDot := uDot) (b₁ := b₁) (n_v := n_v)
    (sDotMag := sDotMag) hsb hus hdir hcos
  have hB : IsUnit (scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ) :=
    isUnit_scattererErrorJacobian hsb hus hcos
  have hB_inj : Function.Injective
      (scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hB
  rw [← hBD]
  have hcomp : (scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ *
      scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ).mulVec =
      (scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ).mulVec ∘
        (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ).mulVec := by
    ext x i; simp [Matrix.mulVec_mulVec]
  rw [hcomp]
  exact ⟨fun h => hB_inj.comp h, fun h => h.of_comp⟩

/-- Geometric non-degeneracy criterion for full column rank of `G^s * T`: if `s - bₙ` is along
`unitDir φ θ`, `‖u - s‖ + ⟪s - u, unitDir φ θ⟫ ≠ 0` (`s` does not lie backward along the ray
from `u` away from `bₙ`), and `⟪(s - u) + ‖u - s‖ • unitDir φ θ, n_v⟫ ≠ 0`, then
`(G^s * T).mulVec` is injective. -/
theorem injective_scattererDesignMat_mul_collinearTransform
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hcol : ‖u - s‖ + ⟪s - u, unitDir φ θ⟫ ≠ 0)
    (hvel : ⟪(s - u) + ‖u - s‖ • unitDir φ θ, n_v⟫ ≠ 0) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    Function.Injective (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVec := by
  intro m₀
  refine (injective_iff_map_eq_zero
    (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVecLin).mpr fun x hx => ?_
  change (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v) *ᵥ x = 0 at hx
  rw [scattererDesignMat_mul_collinearTransform_mulVec] at hx
  have h2 : ⟪azOrthVec φ, state4Pos x⟫ = 0 := by
    simpa [m₀] using congrFun hx 2
  have h3 : ⟪elOrthVec φ θ, state4Pos x⟫ = 0 := by
    simpa [m₀] using congrFun hx 3
  have hp_eq : state4Pos x = ⟪unitDir φ θ, state4Pos x⟫ • unitDir φ θ := by
    have hfr := eq_frame_sum φ θ (state4Pos x)
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at hfr
    exact hfr
  have hgeom : bₙ - u + (m₀ 0 + ueRange u b₁) • unitDir φ θ =
      (s - u) + ‖u - s‖ • unitDir φ θ := by
    have hbs : bₙ - s = -(‖s - bₙ‖ • unitDir φ θ) := by
      rw [← neg_sub s bₙ]; exact congrArg Neg.neg hdir
    have hr : m₀ 0 + ueRange u b₁ = ‖u - s‖ + ‖s - bₙ‖ := by simp [m₀, scattererRange_def]
    calc bₙ - u + (m₀ 0 + ueRange u b₁) • unitDir φ θ
        = (bₙ - s) + (s - u) + (‖u - s‖ + ‖s - bₙ‖) • unitDir φ θ := by rw [hr]; abel
      _ = (s - u) + ‖u - s‖ • unitDir φ θ := by rw [hbs, add_smul]; abel
  have h0 : 2 * ⟪bₙ - u + (m₀ 0 + ueRange u b₁) • unitDir φ θ, state4Pos x⟫ = 0 := by
    simpa [m₀] using congrFun hx 0
  rw [hgeom] at h0
  conv_lhs at h0 => rw [hp_eq]
  rw [inner_smul_right, inner_add_left, inner_smul_left, conj_trivial, inner_unitDir_self,
    mul_one, add_comm ⟪s - u, unitDir φ θ⟫] at h0
  have hα : ⟪unitDir φ θ, state4Pos x⟫ = 0 :=
    ((mul_eq_zero.mp h0).resolve_left two_ne_zero |> mul_eq_zero.mp).resolve_right hcol
  have hp0 : state4Pos x = 0 := by rw [hp_eq, hα, zero_smul]
  have h1 : ⟪(m₀ 1 + ueRangeRate u uDot b₁) • unitDir φ θ - uDot, state4Pos x⟫ +
      ⟪(m₀ 0 + ueRange u b₁) • unitDir φ θ + bₙ - u, state4VelMag x • n_v⟫ = 0 := by
    simpa [m₀] using congrFun hx 1
  have hgeom1 : (m₀ 0 + ueRange u b₁) • unitDir φ θ + bₙ - u =
      (s - u) + ‖u - s‖ • unitDir φ θ := by
    rw [← hgeom]; abel
  rw [hp0, inner_zero_right, zero_add, hgeom1, inner_smul_right] at h1
  have hv0 : state4VelMag x = 0 := (mul_eq_zero.mp h1).resolve_right hvel
  rw [← stateVec4_state4Pos_state4VelMag x, hp0, hv0]
  ext i; fin_cases i <;> simp

/-- Under the same non-degeneracy conditions plus `s ≠ bₙ` and `cos θ ≠ 0`, `D^s` is injective
(and hence invertible). -/
theorem injective_scattererMeasJacobian
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hcos : Real.cos θ ≠ 0) (hcol : ‖u - s‖ + ⟪s - u, unitDir φ θ⟫ ≠ 0)
    (hvel : ⟪(s - u) + ‖u - s‖ • unitDir φ θ, n_v⟫ ≠ 0) :
    Function.Injective (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ).mulVec :=
  (scattererMeasJacobian_injective_iff (b₁ := b₁) hsb hus hdir hcos).mpr
    (injective_scattererDesignMat_mul_collinearTransform hdir hcol hvel)

private lemma isUnit_transpose {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) : IsUnit Aᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det A).mp hA

private lemma inv_conj_mul_right_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A C Q : Matrix n n ℝ} (hA : IsUnit A) (hC : IsUnit C) :
    (A * Q * C)⁻¹ = C⁻¹ * Q⁻¹ * A⁻¹ := by
  let _ : Invertible A := hA.invertible
  let _ : Invertible C := hC.invertible
  by_cases hQ : Q.det = 0
  · have hAQ_det : (A * Q * C).det = 0 := by simp [Matrix.det_mul, hQ]
    have hQinv : Q⁻¹ = 0 := by rw [Matrix.inv_def, hQ, Ring.inverse_zero, zero_smul]
    have hAQinv : (A * Q * C)⁻¹ = 0 := by
      rw [Matrix.inv_def, hAQ_det, Ring.inverse_zero, zero_smul]
    rw [hAQinv, hQinv, Matrix.mul_zero, Matrix.zero_mul]
  · have hQ_unit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hQ)
    let _ : Invertible Q := hQ_unit.invertible
    refine Matrix.inv_eq_left_inv ?_
    calc (C⁻¹ * Q⁻¹ * A⁻¹) * (A * Q * C)
        = C⁻¹ * Q⁻¹ * (A⁻¹ * A) * Q * C := by simp only [Matrix.mul_assoc]
      _ = C⁻¹ * (Q⁻¹ * Q) * C := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = C⁻¹ * C := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
      _ = 1 := Matrix.inv_mul_of_invertible C

/-- Remark 1 CRLB equivalence (`paper.tex:762`, Appendix B): for any noise covariance matrix `Q`,
the CRLB matrix `(D^sᵀ Q⁻¹ D^s)⁻¹` coincides with the GLS dispersion matrix
`((G^s T)ᵀ (B^s Q B^sᵀ)⁻¹ (G^s T))⁻¹` and with `(((B^s)⁻¹ G^s T)ᵀ Q⁻¹ ((B^s)⁻¹ G^s T))⁻¹`. -/
theorem crlbMatrix_scatterer_eq
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hcos : Real.cos θ ≠ 0) (Q : Matrix (Fin 4) (Fin 4) ℝ) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
    let D₀ := scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ
    let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
    let T := collinearTransform n_v
    crlbMatrix D₀ Q = ProbabilityTheory.glsDispersionMatrix (scattererErrorCov B₀ Q) (G₀ * T) ∧
      ((B₀⁻¹ * (G₀ * T))ᵀ * Q⁻¹ * (B₀⁻¹ * (G₀ * T)))⁻¹ = crlbMatrix D₀ Q := by
  intro m₀ B₀ D₀ G₀ T
  have hBD : B₀ * D₀ = G₀ * T := scattererErrorJacobian_mul_measJacobian hsb hus hdir hcos
  have hB : IsUnit B₀ := isUnit_scattererErrorJacobian hsb hus hcos
  let _ : Invertible B₀ := hB.invertible
  let _ : Invertible B₀ᵀ := (isUnit_transpose hB).invertible
  have hD_eq : B₀⁻¹ * (G₀ * T) = D₀ := by
    rw [← hBD, ← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hcov_inv : (scattererErrorCov B₀ Q)⁻¹ = (B₀ᵀ)⁻¹ * Q⁻¹ * B₀⁻¹ := by
    rw [scattererErrorCov_def]
    exact inv_conj_mul_right_of_isUnit hB (isUnit_transpose hB)
  have hgram : (G₀ * T)ᵀ * (scattererErrorCov B₀ Q)⁻¹ * (G₀ * T) = D₀ᵀ * Q⁻¹ * D₀ := by
    rw [← hBD, Matrix.transpose_mul, hcov_inv]
    calc (D₀ᵀ * B₀ᵀ) * ((B₀ᵀ)⁻¹ * Q⁻¹ * B₀⁻¹) * (B₀ * D₀)
        = D₀ᵀ * (B₀ᵀ * (B₀ᵀ)⁻¹) * Q⁻¹ * (B₀⁻¹ * B₀) * D₀ := by simp only [Matrix.mul_assoc]
      _ = D₀ᵀ * Q⁻¹ * D₀ := by
            rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible,
              Matrix.mul_one, Matrix.mul_one]
  refine ⟨?_, ?_⟩
  · rw [crlbMatrix_def, ProbabilityTheory.glsDispersionMatrix_def,
      ProbabilityTheory.glsGramMatrix_def, hgram]
  · rw [hD_eq, crlbMatrix_def]

end Papers.arxiv_2103_11122

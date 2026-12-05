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

public import Papers.arxiv_2103_11122.ScattererLinearization

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Scatterer WLS Differentiability and Algorithm 1(c) Small-Noise Asymptotics

Formalization of Remark 1 asymptotic first-order behavior of fixed-weight scatterer WLS and
Algorithm 1(c) iterations from Section IV-C (`paper.tex:735-764`) of `arXiv:2103.11122v1`:

* `hasFDerivAt_scattererWlsStep`: fixed-weight scatterer WLS differentiability at `m₀`.
* `scattererWlsJacobian_eq_measJacobian_inv`: exact Jacobian cancellation
  `((G₀ T)ᵀ W₀ (G₀ T))⁻¹ (G₀ T)ᵀ W₀ B₀ = D₀⁻¹` at `W₀ = (B₀ Q B₀ᵀ)⁻¹`.
* `hasFDerivAt_scattererAlg1cStep`: exact Fréchet derivative `D₀⁻¹` for all `k ≥ 1` iterates of
  Algorithm 1(c).
* `tendsto_scattererAlg1cStep_smallNoise`: small-noise consistency `m₀ + Δ ↦ stateVec4 s sDotMag`
  as `Δ → 0` for every `k : ℕ`.
-/

public section

open scoped RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2103_11122

private lemma isUnit_transpose_asymp {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) : IsUnit Aᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det A).mp hA

private lemma inv_conj_mul_right_asymp {n : Type*} [Fintype n] [DecidableEq n]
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

private lemma hasFDerivAt_clm_apply_of_continuousAt_zero {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : E → (F →L[ℝ] G)} {e : E → F} {L : E →L[ℝ] F} {x₀ : E}
    (hM : ContinuousAt M x₀) (he : HasFDerivAt e L x₀) (he0 : e x₀ = 0) :
    HasFDerivAt (fun x => M x (e x)) ((M x₀).comp L) x₀ := by
  rw [hasFDerivAt_iff_isLittleO]
  have he_bigO : e =O[𝓝 x₀] (fun x => x - x₀) := by simpa [he0] using he.isBigO_sub
  have hM_sub : (fun x => ‖M x - M x₀‖) =o[𝓝 x₀] (fun _ => (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_const_iff one_ne_zero]
    have hsub : ContinuousAt (fun x => M x - M x₀) x₀ :=
      hM.sub (continuousAt_const : ContinuousAt (fun _ => M x₀) x₀)
    simpa only [sub_self, norm_zero] using hsub.norm.tendsto
  have h1 : (fun x => (M x - M x₀) (e x)) =o[𝓝 x₀] (fun x => x - x₀) := by
    have hbd : (fun x => (M x - M x₀) (e x)) =O[𝓝 x₀] (fun x => ‖M x - M x₀‖ * ‖e x‖) :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => by
        simpa [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
          (M x - M x₀).le_opNorm (e x))
    have hm : (fun x => ‖M x - M x₀‖ * ‖e x‖) =o[𝓝 x₀] (fun x => (1 : ℝ) * ‖x - x₀‖) :=
      hM_sub.mul_isBigO he_bigO.norm_norm
    simp only [one_mul, Asymptotics.isLittleO_norm_right] at hm
    exact hbd.trans_isLittleO hm
  have h2 : (fun x => (M x₀) (e x) - (M x₀) (L (x - x₀))) =o[𝓝 x₀] (fun x => x - x₀) := by
    simpa [he0] using ((M x₀).hasFDerivAt.comp x₀ he).isLittleO
  convert h1.add h2 using 1; funext x; simp [he0]

private noncomputable def mulVecCLM (p q : Type*) [Fintype q] :
    Matrix p q ℝ →ₗ[ℝ] ((q → ℝ) →L[ℝ] (p → ℝ)) where
  toFun A := (Matrix.mulVecLin A).toContinuousLinearMap
  map_add' A B := by ext v i; simp
  map_smul' c A := by ext v i; simp

private lemma hasFDerivAt_mat_mulVec_of_zero {E p q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite p] [Fintype q]
    {M : E → Matrix p q ℝ} {e : E → (q → ℝ)} {L : E →L[ℝ] (q → ℝ)} {x₀ : E}
    (hM : ContinuousAt M x₀) (he : HasFDerivAt e L x₀) (he0 : e x₀ = 0) :
    HasFDerivAt (fun x => M x *ᵥ e x)
      ((Matrix.mulVecLin (M x₀)).toContinuousLinearMap.comp L) x₀ := by
  let _ := Fintype.ofFinite p
  have _ : FiniteDimensional ℝ (Matrix p q ℝ) :=
    (Matrix.ofLinearEquiv (R := ℝ) (m := p) (n := q) (α := ℝ)).symm.finiteDimensional
  have hCLM : ContinuousAt (fun x => mulVecCLM p q (M x)) x₀ :=
    ((mulVecCLM p q).continuous_of_finiteDimensional).continuousAt.comp hM
  simpa [mulVecCLM, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using
    hasFDerivAt_clm_apply_of_continuousAt_zero hCLM he he0

private lemma continuous_vec3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => vec3 (f x) (g x) (h x)) := by
  simp_rw [vec3_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (hf.matrixVecCons (hg.matrixVecCons (hh.matrixVecCons continuous_const)))

private lemma continuousAt_vec3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} {x₀ : X}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) (hh : ContinuousAt h x₀) :
    ContinuousAt (fun x => vec3 (f x) (g x) (h x)) x₀ := by
  simp_rw [vec3_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp
    (hf.matrixVecCons (hg.matrixVecCons (hh.matrixVecCons continuousAt_const)))

private lemma continuous_euclid_coord {X : Type*} [TopologicalSpace X]
    {v : X → EuclideanSpace ℝ (Fin 3)} (hv : Continuous v) (i : Fin 3) :
    Continuous (fun x => v x i) :=
  (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp hv)

private lemma continuous_state4Pos :
    Continuous (state4Pos : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 3)) := by
  change Continuous fun x : Fin 4 → ℝ => state4Pos x
  simp_rw [state4Pos_def]
  exact continuous_vec3 (continuous_apply 0) (continuous_apply 1) (continuous_apply 2)

private lemma continuous_row6 {X : Type*} [TopologicalSpace X]
    {p v : X → EuclideanSpace ℝ (Fin 3)} (hp : Continuous p) (hv : Continuous v) :
    Continuous (fun x => ![p x 0, p x 1, p x 2, v x 0, v x 1, v x 2]) :=
  continuous_pi fun c => by
    fin_cases c <;>
      simpa using continuous_euclid_coord (by first | exact hp | exact hv) _

private lemma continuous_row6_zero {X : Type*} [TopologicalSpace X]
    {p : X → EuclideanSpace ℝ (Fin 3)} (hp : Continuous p) :
    Continuous (fun x => ![p x 0, p x 1, p x 2, 0, 0, 0]) :=
  continuous_pi fun c => by
    fin_cases c
    · exact continuous_euclid_coord hp 0
    · exact continuous_euclid_coord hp 1
    · exact continuous_euclid_coord hp 2
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const

private lemma continuous_scattererDesignMat
    (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) :
    Continuous (scattererDesignMat u uDot bₙ b₁ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 6) ℝ) := by
  refine continuous_matrix fun r c => ?_
  have hcoord : ∀ idx : Fin 4, Continuous fun m : Fin 4 → ℝ => m idx := continuous_apply
  have hr : Continuous fun m : Fin 4 → ℝ => m 0 + ueRange u b₁ :=
    (hcoord 0).add continuous_const
  have hrDot : Continuous fun m : Fin 4 → ℝ => m 1 + ueRangeRate u uDot b₁ :=
    (hcoord 1).add continuous_const
  have ha : Continuous fun m : Fin 4 → ℝ => unitDir (m 2) (m 3) := by
    have hφ := hcoord 2; have hθ := hcoord 3
    simp_rw [unitDir_def]
    exact continuous_vec3
      ((Real.continuous_cos.comp hθ).mul (Real.continuous_cos.comp hφ))
      ((Real.continuous_cos.comp hθ).mul (Real.continuous_sin.comp hφ))
      (Real.continuous_sin.comp hθ)
  have hc : Continuous fun m : Fin 4 → ℝ => azOrthVec (m 2) := by
    have hφ := hcoord 2
    simp_rw [azOrthVec_def]
    exact continuous_vec3
      (Real.continuous_sin.comp hφ).neg (Real.continuous_cos.comp hφ) continuous_const
  have hd : Continuous fun m : Fin 4 → ℝ => elOrthVec (m 2) (m 3) := by
    have hφ := hcoord 2; have hθ := hcoord 3
    simp_rw [elOrthVec_def]
    exact continuous_vec3
      ((Real.continuous_sin.comp hθ).neg.mul (Real.continuous_cos.comp hφ))
      ((Real.continuous_sin.comp hθ).neg.mul (Real.continuous_sin.comp hφ))
      (Real.continuous_cos.comp hθ)
  have hrow : ∀ r' : Fin 4,
      Continuous fun m : Fin 4 → ℝ => scattererDesignMat u uDot bₙ b₁ m r' := by
    intro r'
    fin_cases r' <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · let f0 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun m =>
        (2 : ℝ) • (bₙ - u + (m 0 + ueRange u b₁) • unitDir (m 2) (m 3))
      have hv0 : Continuous f0 :=
        (continuous_const : Continuous fun _ : Fin 4 → ℝ => (2 : ℝ)).smul
          ((continuous_const : Continuous fun _ : Fin 4 → ℝ => bₙ - u).add (hr.smul ha))
      have h0 : ∀ m, scattererDesignMat u uDot bₙ b₁ m 0 =
          ![f0 m 0, f0 m 1, f0 m 2, 0, 0, 0] := fun m => by
        rw [scattererDesignMat_def]; rfl
      simp_rw [h0]; exact continuous_row6_zero hv0
    · let f10 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun m =>
        (m 1 + ueRangeRate u uDot b₁) • unitDir (m 2) (m 3) - uDot
      let f11 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun m =>
        (m 0 + ueRange u b₁) • unitDir (m 2) (m 3) + bₙ - u
      have hv10 : Continuous f10 := (hrDot.smul ha).sub continuous_const
      have hv11 : Continuous f11 := ((hr.smul ha).add continuous_const).sub continuous_const
      have h1 : ∀ m, scattererDesignMat u uDot bₙ b₁ m 1 =
          ![f10 m 0, f10 m 1, f10 m 2, f11 m 0, f11 m 1, f11 m 2] := fun m => by
        rw [scattererDesignMat_def]; rfl
      simp_rw [h1]; exact continuous_row6 hv10 hv11
    · have h2 : ∀ m, scattererDesignMat u uDot bₙ b₁ m 2 =
          ![azOrthVec (m 2) 0, azOrthVec (m 2) 1, azOrthVec (m 2) 2, 0, 0, 0] := fun m => by
        rw [scattererDesignMat_def]; rfl
      simp_rw [h2]; exact continuous_row6_zero hc
    · have h3 : ∀ m, scattererDesignMat u uDot bₙ b₁ m 3 =
          ![elOrthVec (m 2) (m 3) 0, elOrthVec (m 2) (m 3) 1,
            elOrthVec (m 2) (m 3) 2, 0, 0, 0] := fun m => by
        rw [scattererDesignMat_def]; rfl
      simp_rw [h3]; exact continuous_row6_zero hd
  exact (continuous_apply c).comp (hrow r)

private lemma continuousAt_matrix_mul {X l m n : Type*} [TopologicalSpace X] [Fintype m]
    {A : X → Matrix l m ℝ} {B : X → Matrix m n ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀) :
    ContinuousAt (fun x => A x * B x) x₀ :=
  ((continuous_fst (X := Matrix l m ℝ) (Y := Matrix m n ℝ)).matrix_mul
    continuous_snd).continuousAt.comp (hA.prodMk hB)

private lemma continuousAt_matrix_transpose {X m n : Type*} [TopologicalSpace X]
    {A : X → Matrix m n ℝ} {x₀ : X} (hA : ContinuousAt A x₀) :
    ContinuousAt (fun x => (A x)ᵀ) x₀ :=
  (continuous_id.matrix_transpose).continuousAt.comp hA

private lemma hasFDerivAt_scattererWlsStep_varying
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    (W : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (W₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hcos : Real.cos θ ≠ 0)
    (hW_cont : ContinuousAt W
      ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ])
    (hW_eq : W
      ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ] = W₀)
    (hGWG : let m₀ := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
      IsUnit ((G₀ * collinearTransform n_v)ᵀ * W₀ * (G₀ * collinearTransform n_v))) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
    let T := collinearTransform n_v
    let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
    HasFDerivAt (fun m : Fin 4 → ℝ => scattererWlsStep u uDot bₙ b₁ n_v (W m) m)
      ((Matrix.mulVecLin
        (((G₀ * T)ᵀ * W₀ * (G₀ * T))⁻¹ * (G₀ * T)ᵀ * W₀ * B₀)).toContinuousLinearMap)
      m₀ := by
  intro m₀ G₀ T B₀
  let x₀ := stateVec4 s sDotMag
  let GT : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
    fun m => scattererDesignMat u uDot bₙ b₁ m * T
  let A : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun m => (GT m)ᵀ * W m * GT m
  let M : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := fun m => (A m)⁻¹ * (GT m)ᵀ * W m
  have hGT_cont : ContinuousAt GT m₀ :=
    continuousAt_matrix_mul (continuous_scattererDesignMat u uDot bₙ b₁).continuousAt
      continuousAt_const
  have hGTt_cont : ContinuousAt (fun m => (GT m)ᵀ) m₀ := continuousAt_matrix_transpose hGT_cont
  have hA_cont : ContinuousAt A m₀ :=
    continuousAt_matrix_mul (continuousAt_matrix_mul hGTt_cont hW_cont) hGT_cont
  have hdet₀ : (A m₀).det ≠ 0 := by
    have hA₀ : IsUnit (A m₀) := by dsimp only [A, GT, m₀]; rw [hW_eq]; exact hGWG
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hA₀).ne_zero
  have hM_cont : ContinuousAt M m₀ :=
    continuousAt_matrix_mul
      (continuousAt_matrix_mul (hA_cont.matrix_inv hdet₀) hGTt_cont) hW_cont
  have hdet_cont : Continuous (fun X : Matrix (Fin 4) (Fin 4) ℝ => X.det) :=
    (continuous_id : Continuous (fun X : Matrix (Fin 4) (Fin 4) ℝ => X)).matrix_det
  have hev_det : ∀ᶠ m in 𝓝 m₀, (A m).det ≠ 0 :=
    (hdet_cont.continuousAt.comp hA_cont).eventually_ne hdet₀
  have hev_eq : (fun m => scattererWlsStep u uDot bₙ b₁ n_v (W m) m) =ᶠ[𝓝 m₀]
      (fun m => x₀ + M m *ᵥ scattererCollinearErrorVec u uDot bₙ b₁ n_v m x₀) := by
    refine hev_det.mono fun m hdet => ?_
    have hunit : IsUnit (A m) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinv_id : (A m)⁻¹ *ᵥ (A m *ᵥ x₀) = x₀ := by
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    calc scattererWlsStep u uDot bₙ b₁ n_v (W m) m
        = (A m)⁻¹ *ᵥ ((GT m)ᵀ *ᵥ (W m *ᵥ scattererRhsVec u uDot bₙ b₁ m)) := by
            simp only [scattererWlsStep_def, wlsEstimate_def, A, GT, T]
      _ = x₀ + ((A m)⁻¹ *ᵥ ((GT m)ᵀ *ᵥ (W m *ᵥ scattererRhsVec u uDot bₙ b₁ m)) -
            (A m)⁻¹ *ᵥ ((GT m)ᵀ *ᵥ (W m *ᵥ (GT m *ᵥ x₀)))) := by
            have hA_mul : A m *ᵥ x₀ = (GT m)ᵀ *ᵥ (W m *ᵥ (GT m *ᵥ x₀)) := by
              simp only [A, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            rw [← hA_mul, hinv_id]; abel
      _ = x₀ + M m *ᵥ scattererCollinearErrorVec u uDot bₙ b₁ n_v m x₀ := by
            simp only [M, scattererCollinearErrorVec_def, GT, T, Matrix.mulVec_sub,
              Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have he := hasFDerivAt_scattererCollinearErrorVec (u := u) (uDot := uDot) (s := s)
    (bₙ := bₙ) (b₁ := b₁) (n_v := n_v) (sDotMag := sDotMag) hsb hdir hcos
  have he0 : scattererCollinearErrorVec u uDot bₙ b₁ n_v m₀ x₀ = 0 :=
    scattererCollinearErrorVec_exact_eq_zero hsb hus hdir
  have hprod := (hasFDerivAt_mat_mulVec_of_zero hM_cont he he0).const_add x₀
  refine (hprod.congr_of_eventuallyEq hev_eq).congr_fderiv ?_
  ext dm c
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, M, A, GT, G₀, T, B₀, m₀, hW_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Fixed-weight WLS differentiability: for any fixed `W` with `(G₀ T)ᵀ W (G₀ T)` invertible,
`m ↦ scattererWlsStep u uDot bₙ b₁ n_v W m` is Fréchet differentiable at `m₀` with derivative
`((G₀ T)ᵀ W (G₀ T))⁻¹ (G₀ T)ᵀ W B₀`. -/
theorem hasFDerivAt_scattererWlsStep
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    (W : Matrix (Fin 4) (Fin 4) ℝ)
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hcos : Real.cos θ ≠ 0)
    (hGWG : let m₀ := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
      IsUnit ((G₀ * collinearTransform n_v)ᵀ * W * (G₀ * collinearTransform n_v))) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
    let T := collinearTransform n_v
    let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
    HasFDerivAt (scattererWlsStep u uDot bₙ b₁ n_v W)
      ((Matrix.mulVecLin
        (((G₀ * T)ᵀ * W * (G₀ * T))⁻¹ * (G₀ * T)ᵀ * W * B₀)).toContinuousLinearMap)
      m₀ :=
  hasFDerivAt_scattererWlsStep_varying (fun _ => W) W hsb hus hdir hcos continuousAt_const rfl hGWG

private lemma wls_jacobian_eq_measJacobian_inv {n : Type*} [Fintype n] [DecidableEq n]
    {B GT D Q : Matrix n n ℝ} (hB : IsUnit B) (hD : IsUnit D) (hQ : Q.PosDef)
    (hBD : B * D = GT) :
    (GTᵀ * (B * Q * Bᵀ)⁻¹ * GT)⁻¹ * GTᵀ * (B * Q * Bᵀ)⁻¹ * B = D⁻¹ := by
  let _ : Invertible B := hB.invertible
  let _ : Invertible Bᵀ := (isUnit_transpose_asymp hB).invertible
  let _ : Invertible D := hD.invertible
  let _ : Invertible Dᵀ := (isUnit_transpose_asymp hD).invertible
  let _ : Invertible Q := hQ.isUnit.invertible
  let _ : Invertible Q⁻¹ := hQ.inv.isUnit.invertible
  have hW : (B * Q * Bᵀ)⁻¹ = (Bᵀ)⁻¹ * Q⁻¹ * B⁻¹ :=
    inv_conj_mul_right_asymp hB (isUnit_transpose_asymp hB)
  have hgram : GTᵀ * (B * Q * Bᵀ)⁻¹ * GT = Dᵀ * Q⁻¹ * D := by
    rw [← hBD, Matrix.transpose_mul, hW]
    calc (Dᵀ * Bᵀ) * ((Bᵀ)⁻¹ * Q⁻¹ * B⁻¹) * (B * D)
        = Dᵀ * (Bᵀ * (Bᵀ)⁻¹) * Q⁻¹ * (B⁻¹ * B) * D := by simp only [Matrix.mul_assoc]
      _ = Dᵀ * Q⁻¹ * D := by
            rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible,
              Matrix.mul_one, Matrix.mul_one]
  have hgram_inv : (Dᵀ * Q⁻¹ * D)⁻¹ = D⁻¹ * Q * (Dᵀ)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc (D⁻¹ * Q * (Dᵀ)⁻¹) * (Dᵀ * Q⁻¹ * D)
        = D⁻¹ * Q * ((Dᵀ)⁻¹ * Dᵀ) * Q⁻¹ * D := by simp only [Matrix.mul_assoc]
      _ = D⁻¹ * (Q * Q⁻¹) * D := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D⁻¹ * D := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = 1 := Matrix.inv_mul_of_invertible D
  have hrhs : GTᵀ * (B * Q * Bᵀ)⁻¹ * B = Dᵀ * Q⁻¹ := by
    rw [← hBD, Matrix.transpose_mul, hW]
    calc (Dᵀ * Bᵀ) * ((Bᵀ)⁻¹ * Q⁻¹ * B⁻¹) * B
        = Dᵀ * (Bᵀ * (Bᵀ)⁻¹) * Q⁻¹ * (B⁻¹ * B) := by simp only [Matrix.mul_assoc]
      _ = Dᵀ * Q⁻¹ := by
            rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible,
              Matrix.mul_one, Matrix.mul_one]
  calc (GTᵀ * (B * Q * Bᵀ)⁻¹ * GT)⁻¹ * GTᵀ * (B * Q * Bᵀ)⁻¹ * B
      = (GTᵀ * (B * Q * Bᵀ)⁻¹ * GT)⁻¹ * (GTᵀ * (B * Q * Bᵀ)⁻¹ * B) := by
          simp only [Matrix.mul_assoc]
    _ = (D⁻¹ * Q * (Dᵀ)⁻¹) * (Dᵀ * Q⁻¹) := by rw [hgram, hgram_inv, hrhs]
    _ = D⁻¹ * (Q * (((Dᵀ)⁻¹ * Dᵀ) * Q⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = D⁻¹ * (Q * Q⁻¹) := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
    _ = D⁻¹ := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]

/-- Matrix identity showing that at optimal covariance weight `W₀ = (B₀ Q B₀ᵀ)⁻¹` with
invertible `D₀`, the WLS linearized derivative `((G₀ T)ᵀ W₀ (G₀ T))⁻¹ (G₀ T)ᵀ W₀ B₀` equals
`D₀⁻¹`. -/
theorem scattererWlsJacobian_eq_measJacobian_inv
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hcos : Real.cos θ ≠ 0)
    (hD₀ : IsUnit (scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ)) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
    let T := collinearTransform n_v
    let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
    let D₀ := scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ
    let W₀ := (scattererErrorCov B₀ Q)⁻¹
    ((G₀ * T)ᵀ * W₀ * (G₀ * T))⁻¹ * (G₀ * T)ᵀ * W₀ * B₀ = D₀⁻¹ := by
  intro m₀ G₀ T B₀ D₀ W₀
  have hW₀ : W₀ = (B₀ * Q * B₀ᵀ)⁻¹ := by
    dsimp only [W₀]; rw [scattererErrorCov_def]
  rw [hW₀]
  exact wls_jacobian_eq_measJacobian_inv (isUnit_scattererErrorJacobian hsb hus hcos) hD₀ hQ
    (scattererErrorJacobian_mul_measJacobian hsb hus hdir hcos)

private lemma complex_xy_norm {p : EuclideanSpace ℝ (Fin 3)} :
    ‖(⟨p 0, p 1⟩ : ℂ)‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  have hns : Complex.normSq (⟨p 0, p 1⟩ : ℂ) = p 0 ^ 2 + p 1 ^ 2 := by
    simp [Complex.normSq_apply, sq]
  rw [Complex.norm_def, hns]

private lemma complex_xy_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hxy : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    (⟨p 0, p 1⟩ : ℂ) ≠ 0 := by
  intro hz
  have hnorm : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 0 := by rw [hz, norm_zero]
  rw [complex_xy_norm] at hnorm
  exact hxy ((Real.sqrt_eq_zero (by positivity)).mp hnorm)

private lemma azOrthVec_arg_eq_sqrt {p : EuclideanSpace ℝ (Fin 3)}
    (hxy : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    azOrthVec (Complex.arg ⟨p 0, p 1⟩) =
      vec3 (-(p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)))
        (p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2)) 0 := by
  rw [azOrthVec_def, Complex.sin_arg, Complex.cos_arg (complex_xy_ne_zero hxy), complex_xy_norm]

private lemma sin_elChart_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    Real.sin (elChart p) = p 2 / ‖p‖ := by
  have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hsq : p 2 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_eq_sum_fin3]; linarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have habs : |p 2| ≤ ‖p‖ := (sq_le_sq.mp hsq).trans_eq (abs_of_pos hnorm_pos)
  have hbd : -1 ≤ p 2 / ‖p‖ ∧ p 2 / ‖p‖ ≤ 1 := by
    rw [← abs_le, abs_div, abs_of_pos hnorm_pos]; exact (div_le_one hnorm_pos).mpr habs
  rw [elChart_def]; exact Real.sin_arcsin hbd.1 hbd.2

private lemma cos_elChart_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    Real.cos (elChart p) = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) / ‖p‖ := by
  have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  rw [elChart_def, Real.cos_arcsin]
  have hsub : 1 - (p 2 / ‖p‖) ^ 2 = (p 0 ^ 2 + p 1 ^ 2) / ‖p‖ ^ 2 := by
    have hns := norm_sq_eq_sum_fin3 p; field_simp [hnorm_pos.ne']; linarith
  rw [hsub, Real.sqrt_div (by positivity), Real.sqrt_sq hnorm_pos.le]

private lemma elOrthVec_arg_elChart_eq_sqrt {p : EuclideanSpace ℝ (Fin 3)}
    (hxy : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    let rxy := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
    elOrthVec (Complex.arg ⟨p 0, p 1⟩) (elChart p) =
      vec3 (-(p 2 / ‖p‖) * (p 0 / rxy)) (-(p 2 / ‖p‖) * (p 1 / rxy)) (rxy / ‖p‖) := by
  have hp : p ≠ 0 := fun h0 => hxy (by simp [h0])
  rw [elOrthVec_def, sin_elChart_eq hp, cos_elChart_eq hp, Complex.cos_arg (complex_xy_ne_zero hxy),
    Complex.sin_arg, complex_xy_norm]

private lemma unitDir_xy_props {p : EuclideanSpace ℝ (Fin 3)} {r φ θ : ℝ}
    (hr : 0 < r) (hcos : 0 < Real.cos θ) (hp : p = r • unitDir φ θ) :
    p 0 = r * Real.cos θ * Real.cos φ ∧ p 1 = r * Real.cos θ * Real.sin φ ∧
      Real.sqrt (p 0 ^ 2 + p 1 ^ 2) = r * Real.cos θ ∧ p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
  have hp0 : p 0 = r * Real.cos θ * Real.cos φ := by simp [hp, unitDir_def]; ring
  have hp1 : p 1 = r * Real.cos θ * Real.sin φ := by simp [hp, unitDir_def]; ring
  have hsum : p 0 ^ 2 + p 1 ^ 2 = (r * Real.cos θ) ^ 2 := by
    rw [hp0, hp1]
    calc (r * Real.cos θ * Real.cos φ) ^ 2 + (r * Real.cos θ * Real.sin φ) ^ 2
        = (r * Real.cos θ) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = (r * Real.cos θ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hrcos : 0 < r * Real.cos θ := mul_pos hr hcos
  exact ⟨hp0, hp1, by rw [hsum, Real.sqrt_sq hrcos.le],
    by rw [hsum]; exact pow_ne_zero 2 hrcos.ne'⟩

private noncomputable def scattererErrorJacobianAtState
    (u uDot bₙ n_v : EuclideanSpace ℝ (Fin 3)) (x4 : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let sHat := state4Pos x4; let sDotHat := state4VelMag x4 • n_v
  scattererErrorJacobian u uDot sHat sDotHat bₙ
    (Complex.arg ⟨(sHat - bₙ) 0, (sHat - bₙ) 1⟩) (elChart (sHat - bₙ))

private lemma scattererErrorJacobianAtState_eq
    {u uDot s bₙ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    (hsb : s ≠ bₙ) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    scattererErrorJacobianAtState u uDot bₙ n_v (stateVec4 s sDotMag) =
      scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ := by
  have hd₁ : 0 < ‖s - bₙ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsb)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  obtain ⟨hp0, hp1, hsqrt, hxy⟩ := unitDir_xy_props hd₁ hcos hdir
  have hel : elChart (s - bₙ) = θ := by rw [hdir]; exact elChart_at_unitDir hd₁ hθ
  have hcos_arg : Real.cos (Complex.arg ⟨(s - bₙ) 0, (s - bₙ) 1⟩) = Real.cos φ := by
    rw [Complex.cos_arg (complex_xy_ne_zero hxy), complex_xy_norm]
    dsimp only; rw [hsqrt, hp0]; field_simp [(mul_pos hd₁ hcos).ne']
  have hsin_arg : Real.sin (Complex.arg ⟨(s - bₙ) 0, (s - bₙ) 1⟩) = Real.sin φ := by
    rw [Complex.sin_arg, complex_xy_norm]
    dsimp only; rw [hsqrt, hp1]; field_simp [(mul_pos hd₁ hcos).ne']
  have haz : azOrthVec (Complex.arg ⟨(s - bₙ) 0, (s - bₙ) 1⟩) = azOrthVec φ := by
    rw [azOrthVec_def, azOrthVec_def, hcos_arg, hsin_arg]
  have hel_orth : elOrthVec (Complex.arg ⟨(s - bₙ) 0, (s - bₙ) 1⟩) θ = elOrthVec φ θ := by
    rw [elOrthVec_def, elOrthVec_def, hcos_arg, hsin_arg]
  simp only [scattererErrorJacobianAtState, scattererErrorJacobian_def, state4Pos_stateVec4,
    state4VelMag_stateVec4, hel, haz, hel_orth]; rfl

private lemma continuousAt_scattererErrorJacobianAtState
    (u uDot bₙ n_v : EuclideanSpace ℝ (Fin 3)) {x₀ : Fin 4 → ℝ}
    (hus : u ≠ state4Pos x₀)
    (hxy : (state4Pos x₀ - bₙ) 0 ^ 2 + (state4Pos x₀ - bₙ) 1 ^ 2 ≠ 0) :
    ContinuousAt (scattererErrorJacobianAtState u uDot bₙ n_v) x₀ := by
  let p : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun x => state4Pos x - bₙ
  have hp : Continuous p := continuous_state4Pos.sub continuous_const
  have hp0 := continuous_euclid_coord hp 0
  have hp1 := continuous_euclid_coord hp 1
  have hp2 := continuous_euclid_coord hp 2
  have hsDot : Continuous fun x : Fin 4 → ℝ => state4VelMag x • n_v := by
    simp_rw [state4VelMag_def]
    exact (continuous_apply (3 : Fin 4)).smul continuous_const
  have hd₁ : Continuous fun x => ‖p x‖ := hp.norm
  have hd₂ : Continuous fun x => ‖u - state4Pos x‖ :=
    (continuous_const.sub continuous_state4Pos).norm
  have hsb_ne : p x₀ ≠ 0 := fun h0 => hxy (by simp [p, h0])
  have hd₁_ne : ‖p x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hsb_ne
  have hd₂_ne : ‖u - state4Pos x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hus)
  let rxy : (Fin 4 → ℝ) → ℝ := fun x => Real.sqrt (p x 0 ^ 2 + p x 1 ^ 2)
  have hrxy : Continuous rxy := ((hp0.pow 2).add (hp1.pow 2)).sqrt
  have hrxy_ne : rxy x₀ ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hxy.symm)).ne'
  have hev : ∀ᶠ x in 𝓝 x₀, (p x) 0 ^ 2 + (p x) 1 ^ 2 ≠ 0 :=
    ((hp0.pow 2).add (hp1.pow 2)).continuousAt.eventually_ne hxy
  have hcos_el : ContinuousAt (fun x => Real.cos (elChart (p x))) x₀ := by
    have hfun : (fun x => Real.cos (elChart (p x))) =
        fun x => Real.cos (Real.arcsin ((p x) 2 / ‖p x‖)) := funext fun x => by rw [elChart_def]
    rw [hfun]
    exact (Real.continuous_cos.comp Real.continuous_arcsin).continuousAt.comp
      (hp2.continuousAt.div hd₁.continuousAt hd₁_ne)
  have hcos_el_ne : Real.cos (elChart (p x₀)) ≠ 0 := by
    rw [cos_elChart_eq hsb_ne]; exact div_ne_zero hrxy_ne hd₁_ne
  have hc_cont : ContinuousAt (fun x => azOrthVec (Complex.arg ⟨(p x) 0, (p x) 1⟩)) x₀ := by
    refine ContinuousAt.congr ?_ (hev.mono fun x hx => (azOrthVec_arg_eq_sqrt hx).symm)
    exact continuousAt_vec3 (hp1.continuousAt.div hrxy.continuousAt hrxy_ne).neg
      (hp0.continuousAt.div hrxy.continuousAt hrxy_ne) continuousAt_const
  have hd_cont : ContinuousAt
      (fun x => elOrthVec (Complex.arg ⟨(p x) 0, (p x) 1⟩) (elChart (p x))) x₀ := by
    refine ContinuousAt.congr ?_
      (hev.mono fun x hx => (elOrthVec_arg_elChart_eq_sqrt hx).symm)
    exact continuousAt_vec3
      ((hp2.continuousAt.div hd₁.continuousAt hd₁_ne).neg.mul
        (hp0.continuousAt.div hrxy.continuousAt hrxy_ne))
      ((hp2.continuousAt.div hd₁.continuousAt hd₁_ne).neg.mul
        (hp1.continuousAt.div hrxy.continuousAt hrxy_ne))
      (hrxy.continuousAt.div hd₁.continuousAt hd₁_ne)
  have hdDot₂_cont : ContinuousAt
      (fun x => ⟪uDot - state4VelMag x • n_v, u - state4Pos x⟫ / ‖u - state4Pos x‖) x₀ :=
    ((continuous_const.sub hsDot).continuousAt.inner
      (continuous_const.sub continuous_state4Pos).continuousAt).div hd₂.continuousAt hd₂_ne
  have hφDot_cont : ContinuousAt (fun x =>
      ⟪azOrthVec (Complex.arg ⟨(p x) 0, (p x) 1⟩), state4VelMag x • n_v⟫ /
        (‖p x‖ * Real.cos (elChart (p x)))) x₀ :=
    (hc_cont.inner hsDot.continuousAt).div
      (hd₁.continuousAt.mul hcos_el) (mul_ne_zero hd₁_ne hcos_el_ne)
  have hθDot_cont : ContinuousAt (fun x =>
      ⟪elOrthVec (Complex.arg ⟨(p x) 0, (p x) 1⟩) (elChart (p x)), state4VelMag x • n_v⟫ /
        ‖p x‖) x₀ :=
    (hd_cont.inner hsDot.continuousAt).div hd₁.continuousAt hd₁_ne
  refine continuousAt_pi.mpr fun r => continuousAt_pi.mpr fun c => ?_
  fin_cases r <;> fin_cases c <;>
    simp only [scattererErrorJacobianAtState, scattererErrorJacobian_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact continuousAt_const.mul hd₂.continuousAt
  · exact continuousAt_const
  · exact continuousAt_const
  · exact continuousAt_const
  · exact hdDot₂_cont
  · exact hd₂.continuousAt
  · exact ((((hd₁.continuousAt.add hd₂.continuousAt).neg.mul hd₁.continuousAt).mul
      hφDot_cont).mul (hcos_el.pow 2))
  · exact (((hd₁.continuousAt.add hd₂.continuousAt).neg.mul hd₁.continuousAt).mul hθDot_cont)
  · exact continuousAt_const
  · exact continuousAt_const
  · exact hd₁.continuousAt.mul hcos_el
  · exact continuousAt_const
  · exact continuousAt_const
  · exact continuousAt_const
  · exact continuousAt_const
  · exact hd₁.continuousAt

private lemma hasFDerivAt_scattererAlg1cUpdate_comp
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s)
    (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hGT : let m₀ := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVec)
    {x : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hx_cont : ContinuousAt x
      ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ])
    (hx0 : x ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ] =
      stateVec4 s sDotMag) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    let D₀ := scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ
    HasFDerivAt (fun m : Fin 4 → ℝ => scattererAlg1cUpdate u uDot bₙ b₁ n_v Q m (x m))
      ((Matrix.mulVecLin D₀⁻¹).toContinuousLinearMap) m₀ := by
  intro m₀ D₀
  let G₀ := scattererDesignMat u uDot bₙ b₁ m₀
  let T := collinearTransform n_v
  let B₀ := scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ
  let W₀ := (scattererErrorCov B₀ Q)⁻¹
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  have hcos : Real.cos θ ≠ 0 := hcos_pos.ne'
  have hd₁_pos : 0 < ‖s - bₙ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsb)
  have hxy : (state4Pos (x m₀) - bₙ) 0 ^ 2 + (state4Pos (x m₀) - bₙ) 1 ^ 2 ≠ 0 := by
    rw [hx0, state4Pos_stateVec4]
    exact (unitDir_xy_props hd₁_pos hcos_pos hdir).2.2.2
  have hus' : u ≠ state4Pos (x m₀) := by rw [hx0, state4Pos_stateVec4]; exact hus
  have hB_cont : ContinuousAt (fun m => scattererErrorJacobianAtState u uDot bₙ n_v (x m)) m₀ :=
    (continuousAt_scattererErrorJacobianAtState u uDot bₙ n_v hus' hxy).comp hx_cont
  have hCov_cont : ContinuousAt
      (fun m => scattererErrorCov (scattererErrorJacobianAtState u uDot bₙ n_v (x m)) Q) m₀ := by
    simp_rw [scattererErrorCov_def]
    exact continuousAt_matrix_mul
      (continuousAt_matrix_mul hB_cont (continuousAt_const (y := Q)))
      (continuousAt_matrix_transpose hB_cont)
  have hB_eq : scattererErrorJacobianAtState u uDot bₙ n_v (x m₀) = B₀ := by
    rw [hx0]; exact scattererErrorJacobianAtState_eq hsb hdir hθ
  have hB_unit : IsUnit B₀ := isUnit_scattererErrorJacobian hsb hus hcos
  have hCov_pd : (scattererErrorCov B₀ Q).PosDef := posDef_scattererErrorCov hQ hB_unit
  have hCov_det : (scattererErrorCov (scattererErrorJacobianAtState u uDot bₙ n_v (x m₀)) Q).det ≠
      0 := by
    rw [hB_eq]; exact hCov_pd.det_pos.ne'
  have hW_cont : ContinuousAt
      (fun m => (scattererErrorCov (scattererErrorJacobianAtState u uDot bₙ n_v (x m)) Q)⁻¹) m₀ :=
    hCov_cont.matrix_inv hCov_det
  have hW_eq : (scattererErrorCov (scattererErrorJacobianAtState u uDot bₙ n_v (x m₀)) Q)⁻¹ =
      W₀ := by rw [hB_eq]
  have hG0W : IsUnit ((G₀ * T)ᵀ * W₀ * (G₀ * T)) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hCov_pd.inv.conjTranspose_mul_mul_same hGT).isUnit
  have hD_inj : Function.Injective D₀.mulVec :=
    (scattererMeasJacobian_injective_iff hsb hus hdir hcos).mpr hGT
  have hD_unit : IsUnit D₀ := Matrix.mulVec_injective_iff_isUnit.mp hD_inj
  have hJac := scattererWlsJacobian_eq_measJacobian_inv (b₁ := b₁) hQ hsb hus hdir hcos hD_unit
  have hstep := hasFDerivAt_scattererWlsStep_varying
    (fun m => (scattererErrorCov (scattererErrorJacobianAtState u uDot bₙ n_v (x m)) Q)⁻¹) W₀
    hsb hus hdir hcos hW_cont hW_eq hG0W
  have hstep' : HasFDerivAt
      (fun m : Fin 4 → ℝ => scattererWlsStep u uDot bₙ b₁ n_v
        (scattererErrorCov (scattererErrorJacobianAtState u uDot bₙ n_v (x m)) Q)⁻¹ m)
      ((Matrix.mulVecLin D₀⁻¹).toContinuousLinearMap) m₀ := by
    dsimp only [m₀, G₀, T, B₀, D₀, W₀] at hJac ⊢
    rw [← hJac]
    exact hstep
  have heq : (fun m : Fin 4 → ℝ => scattererAlg1cUpdate u uDot bₙ b₁ n_v Q m (x m)) =
      fun m : Fin 4 → ℝ => scattererWlsStep u uDot bₙ b₁ n_v
        (scattererErrorCov (scattererErrorJacobianAtState u uDot bₙ n_v (x m)) Q)⁻¹ m :=
    funext fun m => by rw [scattererAlg1cUpdate_def]; rfl
  rw [heq]
  exact hstep'

private lemma continuousAt_scattererAlg1cStep
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s)
    (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hGT : let m₀ := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVec) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    ∀ k : ℕ, ContinuousAt (fun m => scattererAlg1cStep u uDot bₙ b₁ n_v Q m k) m₀ := by
  intro m₀ k
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hG0Q : IsUnit ((scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v)ᵀ * Q⁻¹ *
      (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v)) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hQ.inv.conjTranspose_mul_mul_same hGT).isUnit
  induction k with
  | zero =>
    simpa only [scattererAlg1cStep_zero] using
      (hasFDerivAt_scattererWlsStep Q⁻¹ hsb hus hdir hcos hG0Q).continuousAt
  | succ k ih =>
    have hexact := scattererAlg1cStep_exact hQ hsb hus hdir hcos hGT k
    simpa only [scattererAlg1cStep_succ] using
      (hasFDerivAt_scattererAlg1cUpdate_comp hQ hsb hus hdir hθ hGT ih hexact).continuousAt

/-- Exact first-order Fréchet differentiability of Algorithm 1(c) (`paper.tex:741-746, 762`):
for every iteration `k ≥ 1`, `m ↦ scattererAlg1cStep u uDot bₙ b₁ n_v Q m k` is Fréchet
differentiable at `m₀` with exact derivative `D₀⁻¹`. -/
theorem hasFDerivAt_scattererAlg1cStep
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s)
    (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hGT : let m₀ := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVec)
    {k : ℕ} (hk : 1 ≤ k) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    let D₀ := scattererMeasJacobian u uDot s bₙ n_v sDotMag φ θ
    HasFDerivAt (fun m : Fin 4 → ℝ => scattererAlg1cStep u uDot bₙ b₁ n_v Q m k)
      ((Matrix.mulVecLin D₀⁻¹).toContinuousLinearMap) m₀ := by
  intro m₀ D₀
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hcont := continuousAt_scattererAlg1cStep hQ hsb hus hdir hθ hGT k'
  have hexact := scattererAlg1cStep_exact hQ hsb hus hdir hcos hGT k'
  simpa only [scattererAlg1cStep_succ] using
    hasFDerivAt_scattererAlg1cUpdate_comp hQ hsb hus hdir hθ hGT hcont hexact

/-- Small-noise consistency of Algorithm 1(c) (`paper.tex:756, 762`): for every iteration `k : ℕ`,
as `Δ → 0`, `scattererAlg1cStep u uDot bₙ b₁ n_v Q (m₀ + Δ) k → stateVec4 s sDotMag`. -/
theorem tendsto_scattererAlg1cStep_smallNoise
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s)
    (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hGT : let m₀ := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ m₀ * collinearTransform n_v).mulVec)
    (k : ℕ) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    Filter.Tendsto (fun Δ : Fin 4 → ℝ => scattererAlg1cStep u uDot bₙ b₁ n_v Q (m₀ + Δ) k)
      (nhds 0) (nhds (stateVec4 s sDotMag)) := by
  intro m₀
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have hcont := continuousAt_scattererAlg1cStep hQ hsb hus hdir hθ hGT k
  have hexact := scattererAlg1cStep_exact hQ hsb hus hdir hcos hGT k
  rw [← hexact]
  have hadd : Filter.Tendsto (fun Δ : Fin 4 → ℝ => m₀ + Δ) (nhds 0) (nhds m₀) := by
    have hc : Continuous fun Δ : Fin 4 → ℝ => m₀ + Δ := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.continuousAt (x := (0 : Fin 4 → ℝ))).tendsto
  exact hcont.tendsto.comp hadd

end Papers.arxiv_2103_11122

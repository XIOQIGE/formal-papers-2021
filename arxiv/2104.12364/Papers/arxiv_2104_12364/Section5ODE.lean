module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Birgit Jacob, Hans Zwart, "Observability
   for port-Hamiltonian systems", arXiv:2104.12364, https://arxiv.org/abs/2104.12364. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_12364.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Analysis.ODE.Gronwall

/-!
# Spatial ODE Propagator, Duhamel Formula, and Uniform Exponential Bounds

Formalization of Lemma 5.2 from Section 5 of Jacob–Zwart
("Observability for port-Hamiltonian systems"):

1. `PortHamiltonianSystem.propagator`: spatial transition operator `Ψˢ(ζ, τ)` for the
   homogeneous ODE `s x(ζ) = (P₁ d/dζ + G₀)(H x)(ζ)` on `[0, 1]`, constructed via
   Carathéodory–Picard fundamental solutions `Y_s, Z_s` for `u = Hsmooth x`, with semigroup
   identities (`propagator_self`, `propagator_comp`), continuity, and differentiation formulas.
2. `PortHamiltonianSystem.lemma_lsgode_duhamel`: corrected Duhamel representation (with `-`
   sign on the integral term) for `W^{1,2}(0, 1; ℂⁿ)` solutions of
   `s x(ζ) = (P₁ d/dζ + G₀)(H x)(ζ) + f(ζ)`.
3. `PortHamiltonianSystem.lemma_lsgode_bounds` and
   `exists_uniform_propagator_bound_of_re_mem_Icc`: uniform two-sided exponential estimates on
   `0 ≤ τ ≤ ζ ≤ 1` via diagonalization of `Hsmooth(ζ) P₁` and the unitary factor `Φ_ω(ζ)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise NNReal Topology

namespace Papers.arxiv_2104_12364

namespace PortHamiltonianSystem

variable {n : ℕ} (sys : PortHamiltonianSystem n)

/-! ### 1. Matrix, calculus, and continuity helpers -/

private lemma isUnit_det_P₁ : IsUnit sys.P₁.det :=
  (Matrix.isUnit_iff_isUnit_det _).mp sys.hP₁_unit

private lemma isUnit_det_Hsmooth {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    IsUnit (sys.Hsmooth ζ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (sys.Hsmooth_isUnit ζ hζ)

private lemma isUnit_det_Smat {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    IsUnit (sys.Smat ζ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (sys.hSmat_unit ζ hζ)

private lemma Δ_eq_diagonal {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.Δ ζ = Matrix.diagonal (fun k ↦ sys.Δ ζ k k) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, sys.hΔ_diag ζ hζ i j hij]

private lemma Δ_inv_eq_diagonal {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    (sys.Δ ζ)⁻¹ = Matrix.diagonal (fun k ↦ (sys.Δ ζ k k)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have hΔ := sys.Δ_eq_diagonal hζ
  calc sys.Δ ζ * Matrix.diagonal (fun k ↦ (sys.Δ ζ k k)⁻¹)
      = Matrix.diagonal (fun k ↦ sys.Δ ζ k k) * Matrix.diagonal (fun k ↦ (sys.Δ ζ k k)⁻¹) := by
          conv_lhs => arg 1; rw [hΔ]
    _ = Matrix.diagonal (fun k ↦ sys.Δ ζ k k * (sys.Δ ζ k k)⁻¹) :=
          Matrix.diagonal_mul_diagonal _ _
    _ = 1 := by
          have h1 : (fun k ↦ sys.Δ ζ k k * (sys.Δ ζ k k)⁻¹) = fun _ ↦ (1 : ℂ) := by
            ext k; exact mul_inv_cancel₀ (sys.Δ_real_and_nonzero ζ hζ k).2
          rw [h1, Matrix.diagonal_one]

private lemma Δ_inv_mul_Δ {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) : (sys.Δ ζ)⁻¹ * sys.Δ ζ = 1 := by
  rw [sys.Δ_inv_eq_diagonal hζ]
  conv_lhs => arg 2; rw [sys.Δ_eq_diagonal hζ]
  rw [Matrix.diagonal_mul_diagonal]
  have h1 : (fun k ↦ (sys.Δ ζ k k)⁻¹ * sys.Δ ζ k k) = fun _ ↦ (1 : ℂ) := by
    ext k; exact inv_mul_cancel₀ (sys.Δ_real_and_nonzero ζ hζ k).2
  rw [h1, Matrix.diagonal_one]

private lemma Δ_conjTranspose {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    (sys.Δ ζ)ᴴ = sys.Δ ζ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa [Matrix.conjTranspose_apply] using
      Complex.conj_eq_iff_im.mpr (sys.Δ_real_and_nonzero ζ hζ i).1
  · simp [Matrix.conjTranspose_apply, sys.hΔ_diag ζ hζ j i (Ne.symm hij),
      sys.hΔ_diag ζ hζ i j hij]

private lemma Hsmooth_mul_P₁ {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.Hsmooth ζ * sys.P₁ = (sys.Smat ζ)ᴴ * sys.Δ ζ * ((sys.Smat ζ)⁻¹)ᴴ := by
  have h1 := congrArg Matrix.conjTranspose (sys.P₁_mul_Hsmooth ζ)
  rw [Matrix.conjTranspose_mul, (sys.Hsmooth_isHermitian ζ hζ).eq, sys.hP₁_herm.eq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, sys.Δ_conjTranspose hζ] at h1
  simpa [Matrix.mul_assoc] using h1

private lemma eq_of_hasDerivWithinAt_zero_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} (hg : ∀ ζ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Icc 0 1) ζ)
    {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) : g ζ = g 0 := by
  refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hg t ht).differentiableWithinAt) (fun t ht ↦ ?_) hζ
    (left_mem_Icc.mpr zero_le_one)
  rw [(hg t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  ext; simp

private lemma intervalIntegral_hasDerivWithinAt_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {g : ℝ → F} (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (g ζ) (Icc 0 1) ζ := by
  have : Fact (ζ ∈ Icc (0 : ℝ) 1) := ⟨hζ⟩
  have hint : IntervalIntegrable g volume 0 ζ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hζ.1).2
      (hg.integrableOn_Icc.mono_set (Icc_subset_Icc_right hζ.2))
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc ζ) (hg ζ hζ)

private def clmRLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ]
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) where
  toFun := Matrix.toEuclideanCLM (𝕜 := ℂ)
  map_add' A B := map_add _ A B
  map_smul' r A := by
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul ℂ r A,
      ← IsScalarTower.algebraMap_smul ℂ r (Matrix.toEuclideanCLM (𝕜 := ℂ) A),
      Complex.coe_algebraMap]
    exact map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (r : ℂ) A
  cont := Matrix.continuous_toEuclideanCLM

private def clmSymmRLM : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ]
    Matrix (Fin n) (Fin n) ℂ where
  toFun := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
  map_add' A B := map_add _ A B
  map_smul' r A := by
    rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul ℂ r A,
      ← IsScalarTower.algebraMap_smul ℂ r ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A),
      Complex.coe_algebraMap]
    exact map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (r : ℂ) A
  cont := Matrix.continuous_toEuclideanCLM_symm

private def conjTransposeRLM :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun A := Aᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' r A := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  cont := by fun_prop

private def diagRLM : (Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun := Matrix.diagonal
  map_add' d₁ d₂ := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' r d := by ext i j; by_cases h : i = j <;> simp [h]
  cont := show Continuous (fun (d : Fin n → ℂ) (i j : Fin n) ↦ Matrix.diagonal d i j) from
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      by_cases h : i = j
      · subst h; simpa using continuous_apply i
      · simp only [ne_eq, h, not_false_eq_true, Matrix.diagonal_apply_ne]; exact continuous_const

private def restrictScalarsRLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.mkContinuous
    ({ toFun := fun L ↦ L.restrictScalars ℝ
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (E →L[ℂ] E) →ₗ[ℝ] (E →L[ℝ] E))
    1 fun L ↦ by
      change ‖L.restrictScalars ℝ‖ ≤ 1 * ‖L‖
      rw [one_mul, ContinuousLinearMap.norm_restrictScalars]

private lemma clm_mul_eq_comp (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) A ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) B :=
  map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B

private lemma clm_one_eq_id :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))

private lemma clm_Hsmooth_inv_comp_Hsmooth {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) = 1 := by
  rw [← clm_mul_eq_comp, Matrix.nonsing_inv_mul _ (sys.isUnit_det_Hsmooth hζ), clm_one_eq_id]

private lemma clm_Hsmooth_comp_Hsmooth_inv {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) ∘L
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ = 1 := by
  rw [← clm_mul_eq_comp, Matrix.mul_nonsing_inv _ (sys.isUnit_det_Hsmooth hζ), clm_one_eq_id]

private lemma clm_P₁_inv_comp_P₁ :
    Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹ ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ = 1 := by
  rw [← clm_mul_eq_comp, Matrix.nonsing_inv_mul _ sys.isUnit_det_P₁, clm_one_eq_id]

private lemma hasDerivWithinAt_clm_of_matrix {f : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {f' : Matrix (Fin n) (Fin n) ℂ} {s : Set ℝ} {ζ : ℝ} (hf : HasDerivWithinAt f f' s ζ) :
    HasDerivWithinAt (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (f t))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) f') s ζ :=
  (clmRLM (n := n)).hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt ζ hf (mapsTo_univ _ _)

private lemma hasDerivWithinAt_clm_apply_real {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {L : ℝ → (E →L[ℂ] E)} {L' : E →L[ℂ] E} {u : ℝ → E} {u' : E} {s : Set ℝ} {x : ℝ}
    (hL : HasDerivWithinAt L L' s x) (hu : HasDerivWithinAt u u' s x) :
    HasDerivWithinAt (fun t ↦ L t (u t)) (L' (u x) + L x u') s x :=
  ((restrictScalarsRLM.hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt x hL
    (mapsTo_univ _ _)).clm_apply hu).congr_deriv rfl

private lemma exists_bound_aestronglyMeasurable_of_continuousOn {F : Type*}
    [NormedAddCommGroup F] {g : ℝ → F} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      ∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ‖g t‖ ≤ K := by
  refine ⟨(hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo, ?_⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨K, (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hK t (Ioo_subset_Icc_self ht)⟩

private lemma integrableOn_clm_apply_integrable {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L : ℝ → (E →L[ℂ] F)} (hL : ContinuousOn L (Icc (0 : ℝ) 1))
    {f : ℝ → E} (hf : IntegrableOn f (Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun τ ↦ L τ (f τ)) (Ioo (0 : ℝ) 1) := by
  obtain ⟨hLm, K, hK⟩ := exists_bound_aestronglyMeasurable_of_continuousOn hL
  refine ((hf.norm.const_mul (max K 0)).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hLm.prodMk hf.aestronglyMeasurable)) ?_)
  filter_upwards [hK, ae_restrict_mem measurableSet_Ioo] with τ hτ _
  exact (L τ).le_opNorm _ |>.trans
    (mul_le_mul_of_nonneg_right (hτ.trans (le_max_left _ _)) (norm_nonneg _))

/-! ### 2. Fundamental solutions `Y_s`, `Z_s` and spatial propagator `propagator` -/

private def odeCoeff (s : ℂ) (ζ : ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.P₁⁻¹ * (s • (sys.Hsmooth ζ)⁻¹ - sys.G₀))

private lemma odeCoeff_continuousOn (s : ℂ) :
    ContinuousOn (sys.odeCoeff s) (Icc (0 : ℝ) 1) := by
  refine Matrix.continuous_toEuclideanCLM.comp_continuousOn ?_
  exact continuousOn_const.mul
    ((sys.Hsmooth_inv_continuousOn.const_smul s).sub continuousOn_const)

private def leftMulCLM (s : ℂ) (ζ : ℝ) :
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  restrictScalarsRLM
    (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin n))
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) (sys.odeCoeff s ζ))

private def negRightMulCLM (s : ℂ) (ζ : ℝ) :
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  -(restrictScalarsRLM
    ((ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin n))
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))).flip (sys.odeCoeff s ζ)))

private lemma leftMulCLM_apply (s : ℂ) (ζ : ℝ)
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    sys.leftMulCLM s ζ A = sys.odeCoeff s ζ ∘L A := rfl

private lemma negRightMulCLM_apply (s : ℂ) (ζ : ℝ)
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    sys.negRightMulCLM s ζ A = -(A ∘L sys.odeCoeff s ζ) := rfl

private lemma leftMulCLM_continuousOn (s : ℂ) :
    ContinuousOn (sys.leftMulCLM s) (Icc (0 : ℝ) 1) :=
  restrictScalarsRLM.continuous.comp_continuousOn
    ((ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin n))
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))).continuous.comp_continuousOn
      (sys.odeCoeff_continuousOn s))

private lemma negRightMulCLM_continuousOn (s : ℂ) :
    ContinuousOn (sys.negRightMulCLM s) (Icc (0 : ℝ) 1) :=
  (restrictScalarsRLM.continuous.comp
    (ContinuousLinearMap.compL ℂ (EuclideanSpace ℂ (Fin n))
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))).flip.continuous).neg.comp_continuousOn
    (sys.odeCoeff_continuousOn s)

private lemma exists_fundamentalY (s : ℂ) :
    ∃ Y : ℝ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      ContinuousOn Y (Icc (0 : ℝ) 1) ∧ Y 0 = 1 ∧
        ∀ ζ ∈ Icc (0 : ℝ) 1, Y ζ = 1 + ∫ t in (0 : ℝ)..ζ, sys.odeCoeff s t ∘L Y t := by
  obtain ⟨hm, K, hK⟩ := exists_bound_aestronglyMeasurable_of_continuousOn
    (sys.leftMulCLM_continuousOn s)
  obtain ⟨Y, hYc, hY0, hYeq⟩ := TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard
    (a := 0) (b := 1) (F := fun _ ↦ 0) hm hK integrableOn_zero
    (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
  refine ⟨Y, hYc, hY0, fun ζ hζ ↦ ?_⟩
  simpa [ODE.picard_apply, leftMulCLM_apply] using hYeq ζ hζ

private lemma exists_fundamentalZ (s : ℂ) :
    ∃ Z : ℝ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      ContinuousOn Z (Icc (0 : ℝ) 1) ∧ Z 0 = 1 ∧
        ∀ ζ ∈ Icc (0 : ℝ) 1, Z ζ = 1 - ∫ t in (0 : ℝ)..ζ, Z t ∘L sys.odeCoeff s t := by
  obtain ⟨hm, K, hK⟩ := exists_bound_aestronglyMeasurable_of_continuousOn
    (sys.negRightMulCLM_continuousOn s)
  obtain ⟨Z, hZc, hZ0, hZeq⟩ := TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard
    (a := 0) (b := 1) (F := fun _ ↦ 0) hm hK integrableOn_zero
    (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
  refine ⟨Z, hZc, hZ0, fun ζ hζ ↦ ?_⟩
  have h1 := hZeq ζ hζ
  simp only [ODE.picard_apply, negRightMulCLM_apply] at h1
  simpa [sub_eq_add_neg] using h1

private def fundamentalY (s : ℂ) :
    ℝ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  (sys.exists_fundamentalY s).choose

private def fundamentalZ (s : ℂ) :
    ℝ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  (sys.exists_fundamentalZ s).choose

private lemma fundamentalY_continuousOn (s : ℂ) :
    ContinuousOn (sys.fundamentalY s) (Icc (0 : ℝ) 1) :=
  (sys.exists_fundamentalY s).choose_spec.1

private lemma fundamentalY_zero (s : ℂ) : sys.fundamentalY s 0 = 1 :=
  (sys.exists_fundamentalY s).choose_spec.2.1

private lemma fundamentalY_integral_eq (s : ℂ) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.fundamentalY s ζ =
      1 + ∫ t in (0 : ℝ)..ζ, sys.odeCoeff s t ∘L sys.fundamentalY s t :=
  (sys.exists_fundamentalY s).choose_spec.2.2 ζ hζ

private lemma fundamentalZ_continuousOn (s : ℂ) :
    ContinuousOn (sys.fundamentalZ s) (Icc (0 : ℝ) 1) :=
  (sys.exists_fundamentalZ s).choose_spec.1

private lemma fundamentalZ_zero (s : ℂ) : sys.fundamentalZ s 0 = 1 :=
  (sys.exists_fundamentalZ s).choose_spec.2.1

private lemma fundamentalZ_integral_eq (s : ℂ) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.fundamentalZ s ζ =
      1 - ∫ t in (0 : ℝ)..ζ, sys.fundamentalZ s t ∘L sys.odeCoeff s t :=
  (sys.exists_fundamentalZ s).choose_spec.2.2 ζ hζ

private lemma hasDerivWithinAt_fundamentalY (s : ℂ) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (sys.fundamentalY s) (sys.odeCoeff s ζ ∘L sys.fundamentalY s ζ)
      (Icc 0 1) ζ := by
  have hg : ContinuousOn (fun t ↦ sys.odeCoeff s t ∘L sys.fundamentalY s t) (Icc (0 : ℝ) 1) :=
    (sys.odeCoeff_continuousOn s).mul (sys.fundamentalY_continuousOn s)
  have hderiv := intervalIntegral_hasDerivWithinAt_Icc hg hζ
  exact (((hasDerivWithinAt_const ζ (Icc 0 1) (1 : _)).add hderiv).congr
    (fun t ht ↦ sys.fundamentalY_integral_eq s ht) (sys.fundamentalY_integral_eq s hζ)).congr_deriv
    (zero_add _)

private lemma hasDerivWithinAt_fundamentalZ (s : ℂ) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (sys.fundamentalZ s) (-(sys.fundamentalZ s ζ ∘L sys.odeCoeff s ζ))
      (Icc 0 1) ζ := by
  have hg : ContinuousOn (fun t ↦ sys.fundamentalZ s t ∘L sys.odeCoeff s t) (Icc (0 : ℝ) 1) :=
    (sys.fundamentalZ_continuousOn s).mul (sys.odeCoeff_continuousOn s)
  have hderiv := intervalIntegral_hasDerivWithinAt_Icc hg hζ
  exact (((hasDerivWithinAt_const ζ (Icc 0 1) (1 : _)).sub hderiv).congr
    (fun t ht ↦ sys.fundamentalZ_integral_eq s ht) (sys.fundamentalZ_integral_eq s hζ)).congr_deriv
    (zero_sub _)

private lemma fundamentalZ_comp_fundamentalY (s : ℂ) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.fundamentalZ s ζ ∘L sys.fundamentalY s ζ = 1 := by
  have hprod : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x ↦ sys.fundamentalZ s x * sys.fundamentalY s x) 0 (Icc 0 1) t := by
    intro t ht
    have hd := (sys.hasDerivWithinAt_fundamentalZ s ht).mul
      (sys.hasDerivWithinAt_fundamentalY s ht)
    convert hd using 1
    simp only [← ContinuousLinearMap.mul_def]
    rw [neg_mul, mul_assoc, neg_add_cancel]
  exact (eq_of_hasDerivWithinAt_zero_Icc hprod hζ).trans (by
    rw [sys.fundamentalZ_zero s, sys.fundamentalY_zero s, mul_one])

private lemma fundamentalY_comp_fundamentalZ (s : ℂ) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.fundamentalY s ζ ∘L sys.fundamentalZ s ζ = 1 := by
  let e := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hZY : e.symm (sys.fundamentalZ s ζ) * e.symm (sys.fundamentalY s ζ) = 1 := by
    rw [← map_mul e.symm]
    exact (congrArg e.symm (sys.fundamentalZ_comp_fundamentalY s hζ)).trans (map_one e.symm)
  have hYZ : e.symm (sys.fundamentalY s ζ) * e.symm (sys.fundamentalZ s ζ) = 1 :=
    mul_eq_one_comm.mp hZY
  simpa [e, ContinuousLinearMap.mul_def] using congrArg e hYZ

/-- Spatial transition operator `Ψˢ(ζ, τ)` for the homogeneous port-Hamiltonian ODE
`s x(ζ) = (P₁ d/dζ + G₀)(H x)(ζ)` on `[0, 1]`. -/
def propagator (s : ℂ) (ζ τ : ℝ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ ∘L
    (sys.fundamentalY s ζ ∘L sys.fundamentalZ s τ) ∘L
    Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth τ)

/-- At equal spatial coordinates `ζ = τ ∈ [0, 1]`, the propagator equals the identity. -/
theorem propagator_self (s : ℂ) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.propagator s ζ ζ = 1 := by
  rw [propagator]
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ *
    ((sys.fundamentalY s ζ ∘L sys.fundamentalZ s ζ) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)) = 1
  rw [sys.fundamentalY_comp_fundamentalZ s hζ, one_mul]
  exact sys.clm_Hsmooth_inv_comp_Hsmooth hζ

/-- Semigroup/cocycle composition identity for the spatial propagator on `[0, 1]`. -/
theorem propagator_comp (s : ℂ) {ζ ρ τ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    sys.propagator s ζ ρ ∘L sys.propagator s ρ τ = sys.propagator s ζ τ := by
  simp only [propagator, ← ContinuousLinearMap.mul_def]
  have hHρ : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ρ) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ρ)⁻¹ = 1 := by
    simpa [ContinuousLinearMap.mul_def] using sys.clm_Hsmooth_comp_Hsmooth_inv hρ
  have hZY : sys.fundamentalZ s ρ * sys.fundamentalY s ρ = 1 := by
    simpa [ContinuousLinearMap.mul_def] using sys.fundamentalZ_comp_fundamentalY s hρ
  calc _ = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ *
          (sys.fundamentalY s ζ * ((sys.fundamentalZ s ρ *
            ((Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ρ) *
              Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ρ)⁻¹) *
              sys.fundamentalY s ρ)) * sys.fundamentalZ s τ) *
            Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth τ)) := by simp only [mul_assoc]
    _ = _ := by rw [hHρ, one_mul, hZY, one_mul]

/-- Joint continuity of `(ζ, τ) ↦ sys.propagator s ζ τ` on `[0, 1] × [0, 1]`. -/
theorem propagator_continuousOn (s : ℂ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ sys.propagator s p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth p.1)⁻¹)
      (Icc 0 1 ×ˢ Icc 0 1) :=
    Matrix.continuous_toEuclideanCLM.comp_continuousOn
      (sys.Hsmooth_inv_continuousOn.comp continuousOn_fst fun _ hp ↦ hp.1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ sys.fundamentalY s p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    (sys.fundamentalY_continuousOn s).comp continuousOn_fst fun _ hp ↦ hp.1
  have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ sys.fundamentalZ s p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    (sys.fundamentalZ_continuousOn s).comp continuousOn_snd fun _ hp ↦ hp.2
  have h4 : ContinuousOn (fun p : ℝ × ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth p.2))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    Matrix.continuous_toEuclideanCLM.comp_continuousOn
      (sys.Hsmooth_continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2)
  exact h1.mul (h2.mul (h3.mul h4))

private lemma clm_Hsmooth_comp_propagator (s : ℂ) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) ∘L sys.propagator s ζ τ =
      sys.fundamentalY s ζ ∘L sys.fundamentalZ s τ ∘L
        Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth τ) := by
  simp only [propagator, ← ContinuousLinearMap.mul_def]
  have hid : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ = 1 := by
    simpa [ContinuousLinearMap.mul_def] using sys.clm_Hsmooth_comp_Hsmooth_inv hζ
  rw [← mul_assoc (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)), hid, one_mul, mul_assoc]

/-- `ζ ↦ clm (Hsmooth ζ) ∘L sys.propagator s ζ τ` satisfies the homogeneous `u`-ODE
on `[0, 1]`. -/
theorem hasDerivWithinAt_Hsmooth_comp_propagator (s : ℂ) {ζ τ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth t) ∘L sys.propagator s t τ)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.P₁⁻¹ * (s • (sys.Hsmooth ζ)⁻¹ - sys.G₀)) ∘L
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) ∘L sys.propagator s ζ τ))
      (Icc 0 1) ζ := by
  let R := sys.fundamentalZ s τ ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth τ)
  have hd := (sys.hasDerivWithinAt_fundamentalY s hζ).mul_const R
  refine (hd.congr
    (fun t ht ↦ by
      simpa only [R, ContinuousLinearMap.mul_def] using
        sys.clm_Hsmooth_comp_propagator s ht τ)
    (by
      simpa only [R, ContinuousLinearMap.mul_def] using
        sys.clm_Hsmooth_comp_propagator s hζ τ)).congr_deriv ?_
  simp only [← ContinuousLinearMap.mul_def, mul_assoc]
  rw [show sys.fundamentalY s ζ * R =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) * sys.propagator s ζ τ from by
        simpa only [R, ContinuousLinearMap.mul_def] using
          (sys.clm_Hsmooth_comp_propagator s hζ τ).symm, odeCoeff]

private lemma HsmoothInv_contDiffOn :
    ContDiffOn ℝ 1 (fun ζ ↦ (sys.Hsmooth ζ)⁻¹) (Icc (0 : ℝ) 1) := by
  have h1 : ContDiffOn ℝ 1 (fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ))
      (Icc (0 : ℝ) 1) :=
    (clmRLM (n := n)).contDiff.comp_contDiffOn sys.Hsmooth_contDiffOn
  have hinv : ContDiffOn ℝ 1
      (fun ζ ↦ Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ))) (Icc (0 : ℝ) 1) :=
    fun ζ hζ ↦ by
      let u : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ :=
        ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ),
         Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹,
         sys.clm_Hsmooth_comp_Hsmooth_inv hζ, sys.clm_Hsmooth_inv_comp_Hsmooth hζ⟩
      have hring : ContDiffAt ℝ 1 Ring.inverse
          (u : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
        contDiffAt_ringInverse ℝ (n := 1) u
      exact hring.comp_contDiffWithinAt ζ (h1 ζ hζ)
  have hsymm : ContDiffOn ℝ 1
      (fun ζ ↦ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (Ring.inverse (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)))) (Icc (0 : ℝ) 1) :=
    (clmSymmRLM (n := n)).contDiff.comp_contDiffOn hinv
  refine hsymm.congr fun ζ hζ ↦ ?_
  let u : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))ˣ :=
    ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ),
     Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹,
     sys.clm_Hsmooth_comp_Hsmooth_inv hζ, sys.clm_Hsmooth_inv_comp_Hsmooth hζ⟩
  symm
  change (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Ring.inverse ↑u) = (sys.Hsmooth ζ)⁻¹
  rw [Ring.inverse_unit]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm_apply_apply _

/-- Differentiability of `ζ ↦ sys.propagator s ζ τ` on `[0, 1]`. -/
theorem hasDerivWithinAt_propagator (s : ℂ) {ζ τ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ sys.propagator s t τ)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) ((sys.Hsmooth ζ)⁻¹ *
          (sys.P₁⁻¹ * (s • 1 - sys.G₀ * sys.Hsmooth ζ) - derivWithin sys.Hsmooth (Icc 0 1) ζ)) ∘L
        sys.propagator s ζ τ) (Icc 0 1) ζ := by
  let H' := derivWithin sys.Hsmooth (Icc 0 1) ζ
  let Hinv' := derivWithin (fun t ↦ (sys.Hsmooth t)⁻¹) (Icc 0 1) ζ
  have hdH : HasDerivWithinAt sys.Hsmooth H' (Icc 0 1) ζ :=
    ((sys.Hsmooth_contDiffOn.differentiableOn one_ne_zero) ζ hζ).hasDerivWithinAt
  have hdHinv : HasDerivWithinAt (fun t ↦ (sys.Hsmooth t)⁻¹) Hinv' (Icc 0 1) ζ :=
    ((sys.HsmoothInv_contDiffOn.differentiableOn one_ne_zero) ζ hζ).hasDerivWithinAt
  have hprod0 : HasDerivWithinAt
      (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth t)⁻¹ *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth t))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) Hinv' * Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) +
        Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℂ) H')
      (Icc 0 1) ζ :=
    (hasDerivWithinAt_clm_of_matrix hdHinv).mul (hasDerivWithinAt_clm_of_matrix hdH)
  have hprod1 : HasDerivWithinAt
      (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth t)⁻¹ *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth t))
      0 (Icc 0 1) ζ :=
    (hasDerivWithinAt_const ζ (Icc 0 1) (1 : _)).congr
      (fun t ht ↦ by
        simpa [ContinuousLinearMap.mul_def] using sys.clm_Hsmooth_inv_comp_Hsmooth ht)
      (by simpa [ContinuousLinearMap.mul_def] using sys.clm_Hsmooth_inv_comp_Hsmooth hζ)
  have hzero : Matrix.toEuclideanCLM (𝕜 := ℂ) Hinv' *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℂ) H' = 0 :=
    (hprod0.derivWithin ((uniqueDiffOn_Icc zero_lt_one) ζ hζ)).symm.trans
      (hprod1.derivWithin ((uniqueDiffOn_Icc zero_lt_one) ζ hζ))
  let R := sys.fundamentalZ s τ ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth τ)
  have hRY : HasDerivWithinAt (fun t ↦ sys.fundamentalY s t * R)
      ((sys.odeCoeff s ζ * sys.fundamentalY s ζ) * R) (Icc 0 1) ζ :=
    (sys.hasDerivWithinAt_fundamentalY s hζ).mul_const R
  have hd_prop : HasDerivWithinAt
      (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth t)⁻¹ * (sys.fundamentalY s t * R))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) Hinv' * (sys.fundamentalY s ζ * R) +
        Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ *
          ((sys.odeCoeff s ζ * sys.fundamentalY s ζ) * R)) (Icc 0 1) ζ :=
    (hasDerivWithinAt_clm_of_matrix hdHinv).mul hRY
  refine (hd_prop.congr
    (fun t _ ↦ by
      simp only [propagator, R, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc])
    (by
      simp only [propagator, R, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_assoc])).congr_deriv ?_
  have hHinv_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) Hinv' *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) =
      -(Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ *
        Matrix.toEuclideanCLM (𝕜 := ℂ) H') :=
    eq_neg_of_add_eq_zero_left hzero
  have hYR : sys.fundamentalY s ζ * R =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) * sys.propagator s ζ τ := by
    simpa only [R, ContinuousLinearMap.mul_def] using
      (sys.clm_Hsmooth_comp_propagator s hζ τ).symm
  have hcoeff : Matrix.toEuclideanCLM (𝕜 := ℂ) ((sys.Hsmooth ζ)⁻¹ *
        (sys.P₁⁻¹ * (s • 1 - sys.G₀ * sys.Hsmooth ζ) - H')) =
      -(Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ *
          Matrix.toEuclideanCLM (𝕜 := ℂ) H') +
        Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ * sys.odeCoeff s ζ *
          Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) := by
    rw [odeCoeff]
    simp only [map_mul, map_sub, map_smul, map_one]
    have hH_mul : s • (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ *
            Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) =
        (s • Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ -
          Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀) *
          Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) := by
      have hid : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ *
          Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ) = 1 := by
        simpa [ContinuousLinearMap.mul_def] using sys.clm_Hsmooth_inv_comp_Hsmooth hζ
      rw [sub_mul, smul_mul_assoc, hid]
    rw [hH_mul, ← mul_assoc (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹),
      mul_sub (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹),
      ← mul_assoc (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹),
      sub_eq_add_neg, add_comm]
  rw [mul_assoc (sys.odeCoeff s ζ), hYR]
  simp only [← ContinuousLinearMap.mul_def]
  rw [← mul_assoc (Matrix.toEuclideanCLM (𝕜 := ℂ) Hinv'),
    ← mul_assoc (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹),
    ← mul_assoc (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ * sys.odeCoeff s ζ),
    ← add_mul, hHinv_eq, ← hcoeff]

/-! ### 3. Corrected Duhamel representation (Lemma 5.2, integral formula) -/

/-- Interval integrability of the Duhamel integrand on `[0, ζ]` for `f ∈ L²(0, 1; ℂⁿ)`. -/
theorem intervalIntegrable_propagator_duhamel (s : ℂ) {f : ℝ → EuclideanSpace ℂ (Fin n)}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun τ ↦ sys.propagator s ζ τ
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth τ)⁻¹
        (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹ (f τ)))) volume 0 ζ := by
  let L : ℝ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    fun τ ↦ sys.propagator s ζ τ *
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth τ)⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹)
  have hL : ContinuousOn L (Icc (0 : ℝ) 1) :=
    ((sys.propagator_continuousOn s).comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hζ, hτ⟩).mul
      ((Matrix.continuous_toEuclideanCLM.comp_continuousOn sys.Hsmooth_inv_continuousOn).mul
        continuousOn_const)
  have hIoo := integrableOn_clm_apply_integrable hL (hf.integrable one_le_two)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hζ.1]
  exact ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hIoo).mono_set (Icc_subset_Icc_right hζ.2)

/-- Corrected Duhamel representation (Lemma 5.2 of Jacob–Zwart): if `u ∈ W^{1,2}(0, 1; ℂⁿ)`
and `f ∈ L²(0, 1; ℂⁿ)` satisfy `s (Hsmooth⁻¹ u) = P₁ u' + G₀ u + f` a.e. on `(0, 1)`, then
`x(ζ) = Ψˢ(ζ, 0) x(0) - ∫₀^ζ Ψˢ(ζ, τ) Hsmooth(τ)⁻¹ P₁⁻¹ f(τ) dτ` on `[0, 1]`. -/
theorem lemma_lsgode_duhamel (s : ℂ) {u u' f : ℝ → EuclideanSpace ℂ (Fin n)}
    (hu : SemigroupTheory.IsW1pInterval 2 1 u u')
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hode : ∀ᵐ ζ ∂volume.restrict (Ioo (0 : ℝ) 1),
      s • (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ (u ζ)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' ζ) +
          Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u ζ) + f ζ) :
    ∀ ζ ∈ Icc (0 : ℝ) 1,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹ (u ζ) =
        sys.propagator s ζ 0 (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth 0)⁻¹ (u 0)) -
          ∫ τ in (0 : ℝ)..ζ, sys.propagator s ζ τ
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth τ)⁻¹
              (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹ (f τ))) := by
  let g : ℝ → EuclideanSpace ℂ (Fin n) :=
    fun τ ↦ sys.fundamentalZ s τ (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹ (f τ))
  let F : ℝ → EuclideanSpace ℂ (Fin n) :=
    fun τ ↦ -(Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹ (f τ))
  have hg_L : ContinuousOn
      (fun τ ↦ sys.fundamentalZ s τ * Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹) (Icc (0 : ℝ) 1) :=
    (sys.fundamentalZ_continuousOn s).mul continuousOn_const
  have hg_Ioo : IntegrableOn g (Ioo (0 : ℝ) 1) :=
    integrableOn_clm_apply_integrable hg_L (hf.integrable one_le_two)
  have hg_Icc : IntegrableOn g (Icc (0 : ℝ) 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr hg_Ioo
  have hg_int : ∀ {ζ : ℝ}, ζ ∈ Icc (0 : ℝ) 1 → IntervalIntegrable g volume 0 ζ := fun hζ ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hζ.1).2
      (hg_Icc.mono_set (Icc_subset_Icc_right hζ.2))
  have hF_Ioo : IntegrableOn F (Ioo (0 : ℝ) 1) :=
    integrableOn_clm_apply_integrable
      (continuousOn_const (c := -(Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹)))
      (hf.integrable one_le_two)
  have hF_Icc : IntegrableOn F (Icc (0 : ℝ) 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr hF_Ioo
  have hu_picard : ∀ ζ ∈ Icc (0 : ℝ) 1,
      u ζ = ODE.picard (fun t z ↦ (sys.odeCoeff s t).restrictScalars ℝ z + F t) 0 (u 0) u ζ := by
    intro ζ hζ
    rw [ODE.picard_apply]
    have hsub := hu.integral_eq_sub one_le_two (left_mem_Icc.mpr zero_le_one) hζ
    have hae : (fun t ↦ u' t) =ᵐ[volume.restrict (uIoc 0 ζ)]
        (fun t ↦ sys.odeCoeff s t (u t) + F t) := by
      have hsubIoc : uIoc 0 ζ ⊆ Ioc 0 1 := by
        rw [uIoc_of_le hζ.1]
        exact Ioc_subset_Ioc_right hζ.2
      have hsubIoc_ae : volume.restrict (uIoc 0 ζ) ≤ volume.restrict (Ioo (0 : ℝ) 1) :=
        (Measure.restrict_mono_set (μ := volume) hsubIoc).trans_eq
          (Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm)
      filter_upwards [hode.filter_mono (MeasureTheory.ae_mono hsubIoc_ae)] with t ht
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' t) =
          s • Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth t)⁻¹ (u t) -
            Matrix.toEuclideanCLM (𝕜 := ℂ) sys.G₀ (u t) - f t := by
        rw [ht]; abel
      have h2 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹) h1
      have hP1 : Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁ (u' t)) = u' t := by
        rw [← ContinuousLinearMap.comp_apply, sys.clm_P₁_inv_comp_P₁, one_apply_eq_self]
      rw [hP1] at h2
      rw [h2]
      simp only [odeCoeff, F, map_mul, map_sub, map_smul, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, sub_apply, smul_apply]
      abel
    change u ζ = u 0 + ∫ t in (0 : ℝ)..ζ, (sys.odeCoeff s t (u t) + F t)
    rw [← intervalIntegral.integral_congr_ae_restrict hae, hsub]; abel
  let w : ℝ → EuclideanSpace ℂ (Fin n) :=
    fun ζ ↦ sys.fundamentalY s ζ (u 0 - ∫ τ in (0 : ℝ)..ζ, g τ)
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := by
    have hp : ContinuousOn (fun ζ ↦ ∫ τ in (0 : ℝ)..ζ, g τ) (Icc (0 : ℝ) 1) := by
      have h0 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rwa [uIcc_of_le zero_le_one] : IntegrableOn g (uIcc 0 1))
      rwa [uIcc_of_le zero_le_one] at h0
    exact (isBoundedBilinearMap_apply.continuous.comp_continuousOn
      ((sys.fundamentalY_continuousOn s).prodMk (continuousOn_const.sub hp)))
  have hw_picard : ∀ ζ ∈ Icc (0 : ℝ) 1,
      w ζ = ODE.picard (fun t z ↦ (sys.odeCoeff s t).restrictScalars ℝ z + F t) 0 (u 0) w ζ := by
    intro ζ hζ
    rw [ODE.picard_apply]
    let MY : ℝ → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
      fun t ↦ sys.odeCoeff s t ∘L sys.fundamentalY s t
    have hMY_cont : ContinuousOn MY (Icc (0 : ℝ) 1) :=
      (sys.odeCoeff_continuousOn s).mul (sys.fundamentalY_continuousOn s)
    have hMY_int : ∀ {c : ℝ}, c ∈ Icc 0 1 → IntervalIntegrable MY volume 0 c := fun hc ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le (f := MY) hc.1).2
        (hMY_cont.integrableOn_Icc.mono_set (Icc_subset_Icc_right hc.2))
    have hMY_eq : ∀ {a b : ℝ}, a ∈ Icc 0 1 → b ∈ Icc 0 1 →
        ∫ t in a..b, MY t = sys.fundamentalY s b - sys.fundamentalY s a := fun ha hb ↦ by
      have h0a := sys.fundamentalY_integral_eq s ha
      have h0b := sys.fundamentalY_integral_eq s hb
      have hsplit := intervalIntegral.integral_interval_sub_left (hMY_int hb) (hMY_int ha)
      rw [← hsplit]; rw [h0a, h0b]; abel
    have hw_eval : ∀ t ∈ Icc (0 : ℝ) 1,
        sys.odeCoeff s t (w t) = MY t (u 0) - MY t (∫ τ in (0 : ℝ)..t, g τ) := fun t _ ↦ by
      simp [w, MY, map_sub]
    have hswap : ∫ t in (0 : ℝ)..ζ, MY t (∫ τ in (0 : ℝ)..t, g τ) =
        ∫ τ in (0 : ℝ)..ζ, (sys.fundamentalY s ζ - sys.fundamentalY s τ) (g τ) := by
      let μ := volume.restrict (Ioc (0 : ℝ) ζ)
      have hμ_fin : IsFiniteMeasure μ := by infer_instance
      let H : ℝ → ℝ → EuclideanSpace ℂ (Fin n) :=
        fun t τ ↦ if τ ≤ t then MY t (g τ) else 0
      have hMY_aesm : AEStronglyMeasurable MY μ :=
        (hMY_cont.mono
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hζ.2))).aestronglyMeasurable
          measurableSet_Ioc
      have hg_μ : Integrable g μ :=
        hg_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hζ.2))
      obtain ⟨K_MY, hK_MY⟩ := isCompact_Icc.exists_bound_of_continuousOn hMY_cont
      have hH_int : Integrable (Function.uncurry H) (μ.prod μ) := by
        have haesm_app : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ MY p.1 (g p.2)) (μ.prod μ) :=
          isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
            (hMY_aesm.comp_fst.prodMk hg_μ.aestronglyMeasurable.comp_snd)
        have haesm_H : AEStronglyMeasurable (Function.uncurry H) (μ.prod μ) := by
          have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
            isClosed_le continuous_snd continuous_fst |>.measurableSet
          exact (haesm_app.indicator hmeas).congr
            (Filter.Eventually.of_forall fun p ↦ by simp [Function.uncurry, H, Set.indicator_apply])
        have hdom : Integrable (fun p : ℝ × ℝ ↦ max K_MY 0 * ‖g p.2‖) (μ.prod μ) :=
          (hg_μ.norm.const_mul (max K_MY 0)).comp_snd (μ := μ)
        refine hdom.mono' haesm_H ?_
        have hfst : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ioc (0 : ℝ) ζ :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hfst] with p hp1
        dsimp [Function.uncurry, H]
        split_ifs
        · refine ((MY p.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (hK_MY p.1 ⟨hp1.1.le, hp1.2.trans hζ.2⟩).trans (le_max_left _ _)
        · rw [norm_zero]; positivity
      have hLHS : ∫ t in (0 : ℝ)..ζ, MY t (∫ τ in (0 : ℝ)..t, g τ) =
          ∫ t, ∫ τ, H t τ ∂μ ∂μ := by
        rw [intervalIntegral.integral_of_le hζ.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [← ContinuousLinearMap.intervalIntegral_comp_comm (MY t)
          (hg_int ⟨ht.1.le, ht.2.trans hζ.2⟩), intervalIntegral.integral_of_le ht.1.le]
        change ∫ τ in Ioc 0 t, MY t (g τ) = ∫ τ in Ioc 0 ζ, H t τ
        rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1; funext τ
        by_cases hτ : τ ∈ Ioc 0 ζ
        · rw [Set.indicator_of_mem hτ]
          dsimp only [H]
          split_ifs with hle
          · rw [Set.indicator_of_mem (s := Ioc 0 t) (mem_Ioc.mpr ⟨(mem_Ioc.mp hτ).1, hle⟩)]
          · rw [Set.indicator_of_notMem (s := Ioc 0 t) fun hx ↦ hle (mem_Ioc.mp hx).2]
        · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem (s := Ioc 0 t) fun hx ↦
            hτ (mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2.trans ht.2⟩)]
      have hRHS : ∫ τ, ∫ t, H t τ ∂μ ∂μ =
          ∫ τ in (0 : ℝ)..ζ, (sys.fundamentalY s ζ - sys.fundamentalY s τ) (g τ) := by
        rw [intervalIntegral.integral_of_le hζ.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
        have hτIcc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.trans hζ.2⟩
        have hIoc_eq : ∫ t, H t τ ∂μ = ∫ t in Ioc τ ζ, MY t (g τ) := by
          change ∫ t in Ioc 0 ζ, H t τ = ∫ t in Ioc τ ζ, MY t (g τ)
          rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
            ← MeasureTheory.integral_indicator measurableSet_Ioc]
          refine integral_congr_ae ?_
          have hne : ∀ᵐ t : ℝ, t ≠ τ := compl_mem_ae_iff.mpr (measure_singleton τ)
          filter_upwards [hne] with t hne_t
          by_cases ht : t ∈ Ioc 0 ζ
          · rw [Set.indicator_of_mem ht]
            dsimp only [H]
            split_ifs with hle
            · rw [Set.indicator_of_mem (s := Ioc τ ζ)
                (mem_Ioc.mpr ⟨lt_of_le_of_ne hle hne_t.symm, (mem_Ioc.mp ht).2⟩)]
            · rw [Set.indicator_of_notMem (s := Ioc τ ζ) fun hx ↦ hle (mem_Ioc.mp hx).1.le]
          · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (s := Ioc τ ζ) fun hx ↦
              ht (mem_Ioc.mpr ⟨hτ.1.trans (mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2⟩)]
        rw [hIoc_eq, ← intervalIntegral.integral_of_le hτ.2]
        have hMY_sub_int : IntervalIntegrable MY volume τ ζ := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ.2]
          exact hMY_cont.integrableOn_Icc.mono_set (Icc_subset_Icc hτ.1.le hζ.2)
        rw [← ContinuousLinearMap.intervalIntegral_apply hMY_sub_int (g τ), hMY_eq hτIcc hζ]
      rw [hLHS, integral_integral_swap hH_int, hRHS]
    have hu0_term : ∫ t in (0 : ℝ)..ζ, MY t (u 0) = sys.fundamentalY s ζ (u 0) - u 0 := by
      have hMY0_int : IntervalIntegrable MY volume 0 ζ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hζ.1]
        exact hMY_cont.integrableOn_Icc.mono_set (Icc_subset_Icc_right hζ.2)
      have h0ζ := hMY_eq (left_mem_Icc.mpr zero_le_one) hζ
      rw [sys.fundamentalY_zero s] at h0ζ
      rw [← ContinuousLinearMap.intervalIntegral_apply hMY0_int (u 0), h0ζ, sub_apply,
        one_apply_eq_self]
    have h1_int : IntervalIntegrable (fun t ↦ MY t (u 0)) volume 0 ζ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hζ.1]
      exact ((isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (hMY_cont.prodMk continuousOn_const)).integrableOn_Icc.mono_set
        (Icc_subset_Icc_right hζ.2))
    have h2_int : IntervalIntegrable (fun t ↦ MY t (∫ τ in (0 : ℝ)..t, g τ)) volume 0 ζ := by
      have hp : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) (Icc (0 : ℝ) 1) := by
        have h0 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
          (by rwa [uIcc_of_le zero_le_one] : IntegrableOn g (uIcc 0 1))
        rwa [uIcc_of_le zero_le_one] at h0
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hζ.1]
      exact ((isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (hMY_cont.prodMk hp)).integrableOn_Icc.mono_set (Icc_subset_Icc_right hζ.2))
    have hF_int : IntervalIntegrable F volume 0 ζ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hζ.1]
      exact hF_Icc.mono_set (Icc_subset_Icc_right hζ.2)
    have hYg_int : IntervalIntegrable (fun τ ↦ sys.fundamentalY s ζ (g τ)) volume 0 ζ :=
      ⟨(sys.fundamentalY s ζ).integrable_comp (hg_int hζ).1,
       (sys.fundamentalY s ζ).integrable_comp (hg_int hζ).2⟩
    have hYτ_int : IntervalIntegrable (fun τ ↦ sys.fundamentalY s τ (g τ)) volume 0 ζ := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hζ.1]
      have hae : IntegrableOn (fun τ ↦ sys.fundamentalY s τ (g τ)) (Ioo 0 1) :=
        integrableOn_clm_apply_integrable (sys.fundamentalY_continuousOn s) hg_Ioo
      exact ((integrableOn_Icc_iff_integrableOn_Ioo).mpr hae).mono_set (Icc_subset_Icc_right hζ.2)
    have hYτ_eq : ∫ τ in (0 : ℝ)..ζ, sys.fundamentalY s τ (g τ) =
        -(∫ t in (0 : ℝ)..ζ, F t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτIcc : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hζ hτ
      change sys.fundamentalY s τ (sys.fundamentalZ s τ _) = _
      rw [← ContinuousLinearMap.comp_apply, sys.fundamentalY_comp_fundamentalZ s hτIcc,
        one_apply_eq_self]
      simp [F]
    have hw_int : IntervalIntegrable (fun t ↦ sys.odeCoeff s t (w t)) volume 0 ζ := by
      refine IntervalIntegrable.congr (fun t ht ↦ ?_) (h1_int.sub h2_int)
      have htIcc : t ∈ Icc (0 : ℝ) 1 :=
        uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hζ (uIoc_subset_uIcc ht)
      exact (hw_eval t htIcc).symm
    have hw_split : ∫ t in (0 : ℝ)..ζ, (sys.odeCoeff s t (w t) + F t) =
        (∫ t in (0 : ℝ)..ζ, (MY t (u 0) - MY t (∫ τ in (0 : ℝ)..t, g τ))) +
          ∫ t in (0 : ℝ)..ζ, F t := by
      rw [intervalIntegral.integral_add hw_int hF_int]
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      exact hw_eval t (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hζ ht)
    change w ζ = u 0 + ∫ t in (0 : ℝ)..ζ, (sys.odeCoeff s t (w t) + F t)
    rw [hw_split, intervalIntegral.integral_sub h1_int h2_int, hu0_term, hswap,
      intervalIntegral.integral_congr fun τ _ ↦ sub_apply _ _ _,
      intervalIntegral.integral_sub hYg_int hYτ_int, hYτ_eq]
    have hpull : sys.fundamentalY s ζ (∫ τ in (0 : ℝ)..ζ, g τ) =
        ∫ τ in (0 : ℝ)..ζ, sys.fundamentalY s ζ (g τ) :=
      (ContinuousLinearMap.intervalIntegral_comp_comm (sys.fundamentalY s ζ) (hg_int hζ)).symm
    simp only [w, map_sub, hpull]
    abel
  obtain ⟨hm_M, K_M, hK_M⟩ := exists_bound_aestronglyMeasurable_of_continuousOn
    ((restrictScalarsRLM (E := EuclideanSpace ℂ (Fin n))).continuous.comp_continuousOn
      (sys.odeCoeff_continuousOn s))
  have hueq := TauCeti.eqOn_of_forall_mem_Icc_eq_picard hm_M hK_M hF_Ioo
    hu.continuousOn hw_cont hu_picard hw_picard
  intro ζ hζ
  have hζ_eq := hueq hζ
  dsimp only [w] at hζ_eq
  have h1 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹) hζ_eq
  have hpull1 : sys.fundamentalY s ζ (u 0 - ∫ τ in (0 : ℝ)..ζ, g τ) =
      sys.fundamentalY s ζ (u 0) -
        ∫ τ in (0 : ℝ)..ζ, sys.fundamentalY s ζ (g τ) := by
    rw [map_sub,
      ContinuousLinearMap.intervalIntegral_comp_comm (sys.fundamentalY s ζ) (hg_int hζ)]
  rw [hpull1, map_sub] at h1
  have hu0_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹
      (sys.fundamentalY s ζ (u 0)) =
      sys.propagator s ζ 0 (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth 0)⁻¹ (u 0)) := by
    rw [propagator]
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹
        (sys.fundamentalY s ζ (u 0)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹
        (sys.fundamentalY s ζ (sys.fundamentalZ s 0
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth 0)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth 0)⁻¹ (u 0)))))
    have hH0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth 0)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth 0)⁻¹ (u 0)) = u 0 := by
      rw [← ContinuousLinearMap.comp_apply,
        sys.clm_Hsmooth_comp_Hsmooth_inv (left_mem_Icc.mpr zero_le_one), one_apply_eq_self]
    rw [hH0, sys.fundamentalZ_zero s, one_apply_eq_self]
  have hint_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹
        (∫ τ in (0 : ℝ)..ζ, sys.fundamentalY s ζ (g τ)) =
      ∫ τ in (0 : ℝ)..ζ, sys.propagator s ζ τ
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth τ)⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹ (f τ))) := by
    have hYg_int : IntervalIntegrable (fun τ ↦ sys.fundamentalY s ζ (g τ)) volume 0 ζ :=
      ⟨(sys.fundamentalY s ζ).integrable_comp (hg_int hζ).1,
       (sys.fundamentalY s ζ).integrable_comp (hg_int hζ).2⟩
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth ζ)⁻¹) hYg_int]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτIcc : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hζ hτ
    have hZ : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth τ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth τ)⁻¹
          (Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹ (f τ))) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) sys.P₁⁻¹ (f τ) := by
      rw [← ContinuousLinearMap.comp_apply, sys.clm_Hsmooth_comp_Hsmooth_inv hτIcc,
        one_apply_eq_self]
    simp only [propagator, g, ContinuousLinearMap.comp_apply, hZ]
  rw [h1, hu0_eq, hint_eq]

/-! ### 4. Uniform exponential bounds via diagonalization and `Φ_ω` (Lemma 5.2) -/

private def SinvH (ζ : ℝ) : Matrix (Fin n) (Fin n) ℂ := ((sys.Smat ζ)⁻¹)ᴴ

private def SinvH' (ζ : ℝ) : Matrix (Fin n) (Fin n) ℂ := derivWithin sys.SinvH (Icc 0 1) ζ

private lemma SinvH_contDiffOn : ContDiffOn ℝ 1 sys.SinvH (Icc (0 : ℝ) 1) :=
  (conjTransposeRLM (n := n)).contDiff.comp_contDiffOn sys.hSmatInv_c1

private lemma SinvH_continuousOn : ContinuousOn sys.SinvH (Icc (0 : ℝ) 1) :=
  sys.SinvH_contDiffOn.continuousOn

private lemma SinvH'_continuousOn : ContinuousOn sys.SinvH' (Icc (0 : ℝ) 1) :=
  sys.SinvH_contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

private lemma hasDerivWithinAt_SinvH {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt sys.SinvH (sys.SinvH' ζ) (Icc 0 1) ζ :=
  ((sys.SinvH_contDiffOn.differentiableOn one_ne_zero) ζ hζ).hasDerivWithinAt

private lemma SmatH_mul_SinvH {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    (sys.Smat ζ)ᴴ * sys.SinvH ζ = 1 := by
  rw [SinvH, ← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ (sys.isUnit_det_Smat hζ),
    Matrix.conjTranspose_one]

private lemma SinvH_mul_SmatH {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.SinvH ζ * (sys.Smat ζ)ᴴ = 1 := by
  rw [SinvH, ← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ (sys.isUnit_det_Smat hζ),
    Matrix.conjTranspose_one]

private def realInvDiag (t : ℝ) (k : Fin n) : ℝ := ((sys.Δ t k k).re)⁻¹

private lemma realInvDiag_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin n) :
    (sys.realInvDiag t k : ℂ) = (sys.Δ t k k)⁻¹ := by
  have hre : ((sys.Δ t k k).re : ℂ) = sys.Δ t k k :=
    Complex.ext rfl (sys.Δ_real_and_nonzero t ht k).1.symm
  rw [realInvDiag, Complex.ofReal_inv, hre]

private lemma realInvDiag_continuousOn (k : Fin n) :
    ContinuousOn (fun t ↦ sys.realInvDiag t k) (Icc (0 : ℝ) 1) := by
  refine ContinuousOn.inv₀ ?_ fun t ht ↦ ?_
  · exact Complex.reCLM.continuous.comp_continuousOn
      ((continuous_apply k).comp_continuousOn
        ((continuous_apply k).comp_continuousOn sys.hΔ_c1.continuousOn))
  · intro h0
    apply (sys.Δ_real_and_nonzero t ht k).2
    exact Complex.ext h0 (sys.Δ_real_and_nonzero t ht k).1

private lemma Δ_inv_continuousOn : ContinuousOn (fun ζ ↦ (sys.Δ ζ)⁻¹) (Icc (0 : ℝ) 1) := by
  have hdiag : ContinuousOn
      (fun ζ ↦ Matrix.diagonal fun k ↦ (sys.realInvDiag ζ k : ℂ)) (Icc (0 : ℝ) 1) := by
    refine (diagRLM (n := n)).continuous.comp_continuousOn ?_
    rw [continuousOn_pi]
    intro k
    exact Complex.ofRealCLM.continuous.comp_continuousOn (sys.realInvDiag_continuousOn k)
  refine hdiag.congr fun ζ hζ ↦ ?_
  rw [sys.Δ_inv_eq_diagonal hζ]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [sys.realInvDiag_eq hζ i]
  · simp [hij]

private def Qmat (ζ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  -((sys.Δ ζ)⁻¹ * sys.SinvH ζ * sys.Hsmooth ζ * sys.G₀ * (sys.Smat ζ)ᴴ) +
    sys.SinvH' ζ * (sys.Smat ζ)ᴴ

private lemma Qmat_continuousOn : ContinuousOn sys.Qmat (Icc (0 : ℝ) 1) := by
  have hSH : ContinuousOn (fun ζ ↦ (sys.Smat ζ)ᴴ) (Icc (0 : ℝ) 1) :=
    (conjTransposeRLM (n := n)).continuous.comp_continuousOn sys.hSmat_c1.continuousOn
  exact ((((sys.Δ_inv_continuousOn.mul sys.SinvH_continuousOn).mul sys.Hsmooth_continuousOn).mul
    continuousOn_const).mul hSH).neg.add (sys.SinvH'_continuousOn.mul hSH)

private def phiOmega (ω ζ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun k ↦
    Complex.exp (((-ω * ∫ t in (0 : ℝ)..ζ, sys.realInvDiag t k : ℝ) : ℂ) * Complex.I)

private lemma phiOmega_norm_apply (ω ζ : ℝ) (w : EuclideanSpace ℂ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.phiOmega ω ζ) w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  simp only [phiOmega, Matrix.mulVec_diagonal]
  change ‖Complex.exp
      (((-ω * ∫ t in (0 : ℝ)..ζ, sys.realInvDiag t k : ℝ) : ℂ) * Complex.I) * w.ofLp k‖ ^ 2 =
    ‖w.ofLp k‖ ^ 2
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma phiOmega_opNorm_le (ω ζ : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.phiOmega ω ζ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    rw [sys.phiOmega_norm_apply, one_mul]

private lemma phiOmega_inv_eq_conjTranspose (ω ζ : ℝ) :
    (sys.phiOmega ω ζ)⁻¹ = (sys.phiOmega ω ζ)ᴴ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [phiOmega, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  · simp [hij]

private lemma phiOmega_inv_opNorm_le (ω ζ : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.phiOmega ω ζ)⁻¹‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [sys.phiOmega_inv_eq_conjTranspose, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  have hk : ((sys.phiOmega ω ζ)ᴴ *ᵥ w.ofLp) k =
      star (Complex.exp
        (((-ω * ∫ t in (0 : ℝ)..ζ, sys.realInvDiag t k : ℝ) : ℂ) * Complex.I)) *
          w.ofLp k := by
    rw [phiOmega, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]
    rfl
  change ‖((sys.phiOmega ω ζ)ᴴ *ᵥ w.ofLp) k‖ ^ 2 ≤ ‖w.ofLp k‖ ^ 2
  rw [hk, norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma phiOmega_inv_mul_phiOmega (ω ζ : ℝ) :
    (sys.phiOmega ω ζ)⁻¹ * sys.phiOmega ω ζ = 1 := by
  rw [sys.phiOmega_inv_eq_conjTranspose, phiOmega, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  · simp [hij]

private lemma phiOmega_mul_Δ_inv (ω : ℝ) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    sys.phiOmega ω ζ * (sys.Δ ζ)⁻¹ = (sys.Δ ζ)⁻¹ * sys.phiOmega ω ζ := by
  rw [sys.Δ_inv_eq_diagonal hζ, phiOmega, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext k; exact mul_comm _ _

private lemma hasDerivWithinAt_phiOmega (ω : ℝ) {ζ : ℝ} (hζ : ζ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (sys.phiOmega ω)
      (-((ω : ℂ) * Complex.I) • ((sys.Δ ζ)⁻¹ * sys.phiOmega ω ζ)) (Icc 0 1) ζ := by
  have hcomp : ∀ k : Fin n, HasDerivWithinAt
      (fun t ↦ Complex.exp
        (((-ω * ∫ s in (0 : ℝ)..t, sys.realInvDiag s k : ℝ) : ℂ) * Complex.I))
      (-((ω : ℂ) * Complex.I) * (sys.Δ ζ k k)⁻¹ *
        Complex.exp (((-ω * ∫ s in (0 : ℝ)..ζ, sys.realInvDiag s k : ℝ) : ℂ) * Complex.I))
      (Icc 0 1) ζ := fun k ↦ by
    have hd_int := intervalIntegral_hasDerivWithinAt_Icc (sys.realInvDiag_continuousOn k) hζ
    have hd_real : HasDerivWithinAt
        (fun t ↦ -ω * ∫ s in (0 : ℝ)..t, sys.realInvDiag s k)
        (-ω * sys.realInvDiag ζ k) (Icc 0 1) ζ :=
      hd_int.const_mul (-ω)
    have hd_cx : HasDerivWithinAt
        (fun t ↦ (((-ω * ∫ s in (0 : ℝ)..t, sys.realInvDiag s k : ℝ) : ℂ) * Complex.I))
        ((-((ω : ℂ) * Complex.I)) * (sys.Δ ζ k k)⁻¹) (Icc 0 1) ζ := by
      have hd1 := (Complex.ofRealCLM.hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt ζ
        hd_real (mapsTo_univ _ _)).mul_const Complex.I
      refine hd1.congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_neg,
        sys.realInvDiag_eq hζ k]
      ring
    exact hd_cx.cexp.congr_deriv (mul_comm _ _)
  have hpi : HasDerivWithinAt
      (fun t k ↦ Complex.exp
        (((-ω * ∫ s in (0 : ℝ)..t, sys.realInvDiag s k : ℝ) : ℂ) * Complex.I))
      (fun k ↦ -((ω : ℂ) * Complex.I) * (sys.Δ ζ k k)⁻¹ *
        Complex.exp
          (((-ω * ∫ s in (0 : ℝ)..ζ, sys.realInvDiag s k : ℝ) : ℂ) * Complex.I))
      (Icc 0 1) ζ := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt,
      show ContinuousLinearMap.toSpanSingleton ℝ
          (fun k ↦ -((ω : ℂ) * Complex.I) * (sys.Δ ζ k k)⁻¹ *
            Complex.exp
              (((-ω * ∫ s in (0 : ℝ)..ζ, sys.realInvDiag s k : ℝ) : ℂ) * Complex.I)) =
        ContinuousLinearMap.pi (fun k ↦ ContinuousLinearMap.toSpanSingleton ℝ
          (-((ω : ℂ) * Complex.I) * (sys.Δ ζ k k)⁻¹ *
            Complex.exp
              (((-ω * ∫ s in (0 : ℝ)..ζ, sys.realInvDiag s k : ℝ) : ℂ) * Complex.I)))
        from ContinuousLinearMap.ext fun x ↦ funext fun k ↦ by simp]
    exact hasFDerivWithinAt_pi.mpr fun k ↦ (hcomp k).hasFDerivWithinAt
  have hdiag := (diagRLM (n := n)).hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt ζ
    hpi (mapsTo_univ _ _)
  refine hdiag.congr_deriv ?_
  ext i j
  change (Matrix.diagonal fun k ↦ -((ω : ℂ) * Complex.I) * (sys.Δ ζ k k)⁻¹ *
    Complex.exp
      (((-ω * ∫ s in (0 : ℝ)..ζ, sys.realInvDiag s k : ℝ) : ℂ) * Complex.I)) i j = _
  rw [sys.Δ_inv_eq_diagonal hζ]
  by_cases hij : i = j
  · subst hij
    simp [phiOmega, Matrix.diagonal_mul_diagonal, mul_assoc]
  · simp [phiOmega, Matrix.diagonal_mul_diagonal, hij]

/-- Uniform two-sided exponential bounds (Lemma 5.2 of Jacob–Zwart) for `0 ≤ τ ≤ ζ ≤ 1`. -/
theorem lemma_lsgode_bounds :
    ∃ M M_low c₀ c_low : ℝ, 0 < M ∧ 0 < M_low ∧ 0 ≤ c₀ ∧ 0 ≤ c_low ∧
      ∀ (s : ℂ) (ζ τ : ℝ), 0 ≤ τ → τ ≤ ζ → ζ ≤ 1 →
        ∀ v : EuclideanSpace ℂ (Fin n),
          M_low * Real.exp (-|s.re| * c_low * (ζ - τ)) * ‖v‖ ≤ ‖sys.propagator s ζ τ v‖ ∧
          ‖sys.propagator s ζ τ v‖ ≤ M * Real.exp (|s.re| * c₀ * (ζ - τ)) * ‖v‖ := by
  obtain ⟨c_Δ0, hc_Δ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Matrix.continuous_toEuclideanCLM.comp_continuousOn sys.Δ_inv_continuousOn)
  obtain ⟨c_Q0, hc_Q0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Matrix.continuous_toEuclideanCLM.comp_continuousOn sys.Qmat_continuousOn)
  have hT_cont : ContinuousOn
      (fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH ζ * sys.Hsmooth ζ)) (Icc (0 : ℝ) 1) :=
    Matrix.continuous_toEuclideanCLM.comp_continuousOn
      (sys.SinvH_continuousOn.mul sys.Hsmooth_continuousOn)
  have hTinv_cont : ContinuousOn
      (fun ζ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) ((sys.Hsmooth ζ)⁻¹ * (sys.Smat ζ)ᴴ))
      (Icc (0 : ℝ) 1) :=
    Matrix.continuous_toEuclideanCLM.comp_continuousOn
      (sys.Hsmooth_inv_continuousOn.mul
        ((conjTransposeRLM (n := n)).continuous.comp_continuousOn sys.hSmat_c1.continuousOn))
  obtain ⟨C_T0, hC_T0⟩ := isCompact_Icc.exists_bound_of_continuousOn hT_cont
  obtain ⟨C_Tinv0, hC_Tinv0⟩ := isCompact_Icc.exists_bound_of_continuousOn hTinv_cont
  let c_Δ := max c_Δ0 0
  let c_Q := max c_Q0 0
  let C_T := max C_T0 1
  let C_Tinv := max C_Tinv0 1
  have hc_Δ : 0 ≤ c_Δ := le_max_right _ _
  have hc_Q : 0 ≤ c_Q := le_max_right _ _
  have hC_T : 0 < C_T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_Tinv : 0 < C_Tinv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C_Tinv * C_T * Real.exp c_Q, C_T⁻¹ * C_Tinv⁻¹ * Real.exp (-c_Q), c_Δ, c_Δ,
    by positivity, by positivity, hc_Δ, hc_Δ, fun s ζ τ hτ0 hτζ hζ1 v ↦ ?_⟩
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ0, hτζ.trans hζ1⟩
  have hζ : ζ ∈ Icc (0 : ℝ) 1 := ⟨hτ0.trans hτζ, hζ1⟩
  let r := s.re
  let ω := s.im
  let x : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦ sys.propagator s t τ v
  let u : ℝ → EuclideanSpace ℂ (Fin n) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Hsmooth t) (x t)
  let z : ℝ → EuclideanSpace ℂ (Fin n) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH t) (u t)
  let y : ℝ → EuclideanSpace ℂ (Fin n) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.phiOmega ω t) (z t)
  let y' : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦
    Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((r : ℂ) • (sys.Δ t)⁻¹ + sys.phiOmega ω t * sys.Qmat t * (sys.phiOmega ω t)⁻¹) (y t)
  have hu_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u (sys.odeCoeff s t (u t)) (Icc 0 1) t := fun t ht ↦ by
    have hd := hasDerivWithinAt_clm_apply_real
      (sys.hasDerivWithinAt_Hsmooth_comp_propagator s (τ := τ) ht)
      (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) v)
    simpa [u, x, odeCoeff] using hd
  have hz_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt z
        (((ω : ℂ) * Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ t)⁻¹ (z t) +
          Matrix.toEuclideanCLM (𝕜 := ℂ) ((r : ℂ) • (sys.Δ t)⁻¹ + sys.Qmat t) (z t))
        (Icc 0 1) t := fun t ht ↦ by
    have hS_clm : HasDerivWithinAt (fun q ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH q))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH' t)) (Icc 0 1) t :=
      hasDerivWithinAt_clm_of_matrix (sys.hasDerivWithinAt_SinvH ht)
    have hzd := hasDerivWithinAt_clm_apply_real hS_clm (hu_deriv t ht)
    refine hzd.congr_deriv ?_
    have hinv_alg : sys.SinvH t * sys.P₁⁻¹ =
        (sys.Δ t)⁻¹ * sys.SinvH t * sys.Hsmooth t := by
      have h1 : ((sys.Δ t)⁻¹ * sys.SinvH t * sys.Hsmooth t) * sys.P₁ = sys.SinvH t := by
        calc ((sys.Δ t)⁻¹ * sys.SinvH t * sys.Hsmooth t) * sys.P₁
            = (sys.Δ t)⁻¹ * sys.SinvH t * (sys.Hsmooth t * sys.P₁) := by
                simp only [Matrix.mul_assoc]
          _ = (sys.Δ t)⁻¹ * (sys.SinvH t * (sys.Smat t)ᴴ) * sys.Δ t * ((sys.Smat t)⁻¹)ᴴ := by
                rw [sys.Hsmooth_mul_P₁ ht]; simp only [Matrix.mul_assoc]
          _ = (sys.Δ t)⁻¹ * sys.Δ t * sys.SinvH t := by
                rw [sys.SinvH_mul_SmatH ht, Matrix.mul_one, ← SinvH, Matrix.mul_assoc]
          _ = sys.SinvH t := by rw [sys.Δ_inv_mul_Δ ht, Matrix.one_mul]
      calc sys.SinvH t * sys.P₁⁻¹
          = (((sys.Δ t)⁻¹ * sys.SinvH t * sys.Hsmooth t) * sys.P₁) * sys.P₁⁻¹ := by rw [h1]
        _ = (sys.Δ t)⁻¹ * sys.SinvH t * sys.Hsmooth t := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ sys.isUnit_det_P₁, Matrix.mul_one]
    have hmat_eq : (((ω : ℂ) * Complex.I) • (sys.Δ t)⁻¹ +
          ((r : ℂ) • (sys.Δ t)⁻¹ + sys.Qmat t)) * sys.SinvH t =
        sys.SinvH' t + sys.SinvH t * (sys.P₁⁻¹ * (s • (sys.Hsmooth t)⁻¹ - sys.G₀)) := by
      have hs_split : (r : ℂ) + (ω : ℂ) * Complex.I = s := Complex.re_add_im s
      have h_cancel : (sys.Δ t)⁻¹ * sys.SinvH t * sys.Hsmooth t * (sys.Hsmooth t)⁻¹ =
          (sys.Δ t)⁻¹ * sys.SinvH t := by
        rw [Matrix.mul_assoc ((sys.Δ t)⁻¹ * sys.SinvH t),
          Matrix.mul_nonsing_inv _ (sys.isUnit_det_Hsmooth ht), Matrix.mul_one]
      have hQ : sys.Qmat t * sys.SinvH t =
          -((sys.Δ t)⁻¹ * sys.SinvH t * sys.Hsmooth t * sys.G₀) + sys.SinvH' t := by
        simp only [Qmat, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc,
          sys.SmatH_mul_SinvH ht, Matrix.mul_one]
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hQ,
        ← Matrix.mul_assoc (sys.SinvH t), hinv_alg, Matrix.mul_sub, Matrix.mul_smul,
        h_cancel, ← add_assoc, ← add_smul, add_comm ((ω : ℂ) * Complex.I) (r : ℂ), hs_split]
      abel
    have hL : Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH' t) (u t) +
          Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH t) (sys.odeCoeff s t (u t)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          (sys.SinvH' t + sys.SinvH t * (sys.P₁⁻¹ * (s • (sys.Hsmooth t)⁻¹ - sys.G₀)))
          (u t) := by
      rw [odeCoeff, ← ContinuousLinearMap.comp_apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH t)),
        ← clm_mul_eq_comp (sys.SinvH t), ← add_apply, ← map_add (Matrix.toEuclideanCLM (𝕜 := ℂ))]
    have hR : ((ω : ℂ) * Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ t)⁻¹ (z t) +
          Matrix.toEuclideanCLM (𝕜 := ℂ) ((r : ℂ) • (sys.Δ t)⁻¹ + sys.Qmat t) (z t) =
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((((ω : ℂ) * Complex.I) • (sys.Δ t)⁻¹ +
            ((r : ℂ) • (sys.Δ t)⁻¹ + sys.Qmat t)) * sys.SinvH t) (u t) := by
      simp only [z, ← ContinuousLinearMap.comp_apply, ← clm_mul_eq_comp, Matrix.add_mul,
        Matrix.smul_mul, map_add, add_apply]
      rw [map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) ((ω : ℂ) * Complex.I),
        map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (r : ℂ)]
      simp only [smul_apply]
    rw [hL, hR, hmat_eq]
  have hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Icc 0 1) t := fun t ht ↦ by
    have hPhi_clm : HasDerivWithinAt (fun q ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.phiOmega ω q))
        (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (-((ω : ℂ) * Complex.I) • ((sys.Δ t)⁻¹ * sys.phiOmega ω t))) (Icc 0 1) t :=
      hasDerivWithinAt_clm_of_matrix (sys.hasDerivWithinAt_phiOmega ω ht)
    have hyd := hasDerivWithinAt_clm_apply_real hPhi_clm (hz_deriv t ht)
    refine hyd.congr_deriv ?_
    have hmat_y :
        -((ω : ℂ) * Complex.I) • ((sys.Δ t)⁻¹ * sys.phiOmega ω t) +
          sys.phiOmega ω t *
            (((ω : ℂ) * Complex.I) • (sys.Δ t)⁻¹ + ((r : ℂ) • (sys.Δ t)⁻¹ + sys.Qmat t)) =
        ((r : ℂ) • (sys.Δ t)⁻¹ + sys.phiOmega ω t * sys.Qmat t * (sys.phiOmega ω t)⁻¹) *
          sys.phiOmega ω t := by
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        sys.phiOmega_mul_Δ_inv ω ht, neg_smul, ← add_assoc, neg_add_cancel, zero_add,
        Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc (sys.phiOmega ω t * sys.Qmat t),
        sys.phiOmega_inv_mul_phiOmega ω t, Matrix.mul_one]
    have hL : Matrix.toEuclideanCLM (𝕜 := ℂ)
            (-((ω : ℂ) * Complex.I) • ((sys.Δ t)⁻¹ * sys.phiOmega ω t)) (z t) +
          Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.phiOmega ω t)
            (((ω : ℂ) * Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ t)⁻¹ (z t) +
              Matrix.toEuclideanCLM (𝕜 := ℂ) ((r : ℂ) • (sys.Δ t)⁻¹ + sys.Qmat t) (z t)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          (-((ω : ℂ) * Complex.I) • ((sys.Δ t)⁻¹ * sys.phiOmega ω t) +
            sys.phiOmega ω t *
              (((ω : ℂ) * Complex.I) • (sys.Δ t)⁻¹ + ((r : ℂ) • (sys.Δ t)⁻¹ + sys.Qmat t)))
          (z t) := by
      simp only [map_add, clm_mul_eq_comp, add_apply, ContinuousLinearMap.comp_apply]
      rw [map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (-((ω : ℂ) * Complex.I)),
        map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) ((ω : ℂ) * Complex.I),
        map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (r : ℂ)]
      simp only [smul_apply]
    have hR : y' t = Matrix.toEuclideanCLM (𝕜 := ℂ)
        (((r : ℂ) • (sys.Δ t)⁻¹ + sys.phiOmega ω t * sys.Qmat t * (sys.phiOmega ω t)⁻¹) *
          sys.phiOmega ω t) (z t) := by
      simp only [y', y, clm_mul_eq_comp, ContinuousLinearMap.comp_apply]
    rw [hL, hR, hmat_y]
  have hy_cont : ContinuousOn y (Icc (0 : ℝ) 1) := fun t ht ↦
    (hy_deriv t ht).continuousWithinAt
  have hy_interior : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (y' t) t := fun t ht ↦
    (hy_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hy_bd : ∀ t ∈ Ioo (0 : ℝ) 1, ‖y' t‖ ≤ (|r| * c_Δ + c_Q) * ‖y t‖ + 0 := fun t ht ↦ by
    have htIcc := Ioo_subset_Icc_self ht
    rw [add_zero]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    change ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((r : ℂ) • (sys.Δ t)⁻¹ + sys.phiOmega ω t * sys.Qmat t * (sys.phiOmega ω t)⁻¹)‖ ≤ _
    rw [map_add, map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (r : ℂ), clm_mul_eq_comp,
      clm_mul_eq_comp]
    have h1 : ‖(r : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Δ t)⁻¹‖ ≤ |r| * c_Δ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hc_Δ0 t htIcc).trans (le_max_left _ _)) (abs_nonneg _)
    have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.phiOmega ω t) ∘L
          Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Qmat t) ∘L
          Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.phiOmega ω t)⁻¹‖ ≤ c_Q := by
      calc _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.phiOmega ω t)‖ *
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Qmat t) ∘L
                Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.phiOmega ω t)⁻¹‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.Qmat t)‖ *
              ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.phiOmega ω t)⁻¹‖) := by
            gcongr
            · exact sys.phiOmega_opNorm_le ω t
            · exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (c_Q * 1) := by
            gcongr
            · exact (hc_Q0 t htIcc).trans (le_max_left _ _)
            · exact sys.phiOmega_inv_opNorm_le ω t
        _ = c_Q := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hy_up := TauCeti.norm_le_gronwallBound_of_norm_deriv_le hτ hy_cont hy_interior le_rfl hy_bd
    ζ hζ
  have hy_low := TauCeti.norm_le_gronwallBound_of_norm_deriv_le hζ hy_cont hy_interior le_rfl
    hy_bd τ hτ
  rw [gronwallBound_ε0, abs_of_nonneg (sub_nonneg.mpr hτζ)] at hy_up
  rw [gronwallBound_ε0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτζ)] at hy_low
  have hnorm_eq : ∀ t : ℝ, ‖y t‖ = ‖z t‖ := fun t ↦ sys.phiOmega_norm_apply ω t (z t)
  have hz_le_x : ∀ t ∈ Icc (0 : ℝ) 1, ‖z t‖ ≤ C_T * ‖x t‖ := fun t ht ↦ by
    have hzx : z t = Matrix.toEuclideanCLM (𝕜 := ℂ) (sys.SinvH t * sys.Hsmooth t) (x t) := by
      simp [z, u, clm_mul_eq_comp]
    rw [hzx]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hC_T0 t ht).trans (le_max_left _ _)) (norm_nonneg _))
  have hx_le_z : ∀ t ∈ Icc (0 : ℝ) 1, ‖x t‖ ≤ C_Tinv * ‖z t‖ := fun t ht ↦ by
    have hxz :
        x t = Matrix.toEuclideanCLM (𝕜 := ℂ) ((sys.Hsmooth t)⁻¹ * (sys.Smat t)ᴴ) (z t) := by
      simp only [z, u, ← ContinuousLinearMap.comp_apply, ← clm_mul_eq_comp]
      have hid : ((sys.Hsmooth t)⁻¹ * (sys.Smat t)ᴴ) * (sys.SinvH t * sys.Hsmooth t) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (sys.Smat t)ᴴ, sys.SmatH_mul_SinvH ht,
          Matrix.one_mul, Matrix.nonsing_inv_mul _ (sys.isUnit_det_Hsmooth ht)]
      rw [hid, clm_one_eq_id, one_apply_eq_self]
    rw [hxz]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      ((hC_Tinv0 t ht).trans (le_max_left _ _)) (norm_nonneg _))
  have hxτ : x τ = v := by simp [x, sys.propagator_self s hτ]
  have hexp_up : Real.exp ((|r| * c_Δ + c_Q) * (ζ - τ)) ≤
      Real.exp c_Q * Real.exp (|r| * c_Δ * (ζ - τ)) := by
    rw [add_mul, mul_comm (|r| * c_Δ), mul_comm c_Q, Real.exp_add, mul_comm (Real.exp c_Q)]
    gcongr
    nlinarith [sub_nonneg.mpr hτζ, sub_le_sub hζ1 hτ0]
  have hexp_low : Real.exp (-c_Q) * Real.exp (-|r| * c_Δ * (ζ - τ)) ≤
      (Real.exp ((|r| * c_Δ + c_Q) * (ζ - τ)))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sub_nonneg.mpr hτζ, sub_le_sub hζ1 hτ0]
  constructor
  · have hy_ge : ‖y τ‖ * (Real.exp ((|r| * c_Δ + c_Q) * (ζ - τ)))⁻¹ ≤ ‖y ζ‖ := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      exact hy_low
    calc C_T⁻¹ * C_Tinv⁻¹ * Real.exp (-c_Q) * Real.exp (-|r| * c_Δ * (ζ - τ)) * ‖v‖
        = C_T⁻¹ * ((Real.exp (-c_Q) * Real.exp (-|r| * c_Δ * (ζ - τ))) *
            (C_Tinv⁻¹ * ‖x τ‖)) := by
            rw [hxτ]; ring
      _ ≤ C_T⁻¹ * ((Real.exp ((|r| * c_Δ + c_Q) * (ζ - τ)))⁻¹ * ‖z τ‖) := by
            gcongr
            rw [inv_mul_le_iff₀ hC_Tinv]
            exact hx_le_z τ hτ
      _ ≤ C_T⁻¹ * ‖z ζ‖ := by
            gcongr
            simpa [hnorm_eq, mul_comm] using hy_ge
      _ ≤ ‖x ζ‖ := by
            rw [inv_mul_le_iff₀ hC_T]
            exact hz_le_x ζ hζ
  · calc ‖x ζ‖ ≤ C_Tinv * ‖z ζ‖ := hx_le_z ζ hζ
      _ = C_Tinv * ‖y ζ‖ := by rw [hnorm_eq]
      _ ≤ C_Tinv * (‖y τ‖ * Real.exp ((|r| * c_Δ + c_Q) * (ζ - τ))) := by gcongr
      _ ≤ C_Tinv * ((C_T * ‖x τ‖) * (Real.exp c_Q * Real.exp (|r| * c_Δ * (ζ - τ)))) := by
            gcongr
            rw [hnorm_eq]; exact hz_le_x τ hτ
      _ = (C_Tinv * C_T * Real.exp c_Q) * Real.exp (|r| * c_Δ * (ζ - τ)) * ‖v‖ := by
            rw [hxτ]; ring

/-- Uniform operator-norm bound for `sys.propagator s ζ τ` when `s.re ∈ [a, b]` and
`0 ≤ τ ≤ ζ ≤ 1`. -/
theorem exists_uniform_propagator_bound_of_re_mem_Icc (a b : ℝ) :
    ∃ C > (0 : ℝ), ∀ (s : ℂ), s.re ∈ Icc a b → ∀ (ζ τ : ℝ), 0 ≤ τ → τ ≤ ζ → ζ ≤ 1 →
      ‖sys.propagator s ζ τ‖ ≤ C := by
  obtain ⟨M, _, c₀, _, hM, _, hc₀, _, hbd⟩ := sys.lemma_lsgode_bounds
  let R := max |a| |b|
  refine ⟨M * Real.exp (R * c₀), by positivity, fun s hs ζ τ hτ0 hτζ hζ1 ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (hbd s ζ τ hτ0 hτζ hζ1 v).2.trans ?_
  have hre : |s.re| ≤ R := abs_le.mpr
    ⟨by linarith [hs.1, neg_le_abs a, le_max_left |a| |b|],
     by linarith [hs.2, le_abs_self b, le_max_right |a| |b|]⟩
  have hexp : |s.re| * c₀ * (ζ - τ) ≤ R * c₀ := by
    have h1 : |s.re| * c₀ ≤ R * c₀ := mul_le_mul_of_nonneg_right hre hc₀
    have h2 : 0 ≤ R * c₀ := mul_nonneg (le_trans (abs_nonneg a) (le_max_left _ _)) hc₀
    nlinarith [sub_nonneg.mpr hτζ, sub_le_sub hζ1 hτ0]
  have hM_nn : 0 ≤ M := hM.le
  gcongr

end PortHamiltonianSystem

end Papers.arxiv_2104_12364

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, "Generalized
   Continuation Newton Methods and the Trust-Region Updating Strategy for the Underdetermined
   System", arXiv:2103.05829, https://arxiv.org/abs/2103.05829, DOI:
   https://doi.org/10.1007/s10915-021-01566-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.SubspaceUpdate
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2103_05829.Defs

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear-Algebraic, Analytic, and Predicted-Reduction Foundations

Foundational Moore--Penrose normal equations, singular-value bounds, minimum-norm linear
constraint characterization, Lemma 3.1 predicted-reduction identity, thin QR step equivalence,
quadratic Taylor remainder bounds, trust-ratio approximation estimates, descent-direction identity,
and finite-difference Jacobian convergence from Sections 2.2--2.4 and Lemma 3.1 of Xin-long Luo
and Hang Xiao, *Generalized Continuation Newton Methods and the Trust-Region Updating Strategy for
the Underdetermined System* (`arXiv:2103.05829`), under standard Lean axioms.

## Main declarations

* Pseudoinverse normal equations and singular-value bounds:
  `Papers.«arxiv-2103.05829».clmMoorePenrose_eq_adjoint_comp_inv`,
  `Papers.«arxiv-2103.05829».surjective_of_rowMinSingularValue_ge`,
  `Papers.«arxiv-2103.05829».bijective_of_rowMinSingularValue_ge_square`,
  `Papers.«arxiv-2103.05829».dim_le_of_rowMinSingularValue_ge`,
  `Papers.«arxiv-2103.05829».norm_clmMoorePenrose_apply_le`,
  `Papers.«arxiv-2103.05829».opNorm_clmMoorePenrose_le`.
* Constrained shortest-distance problem, predicted reduction, and trust-ratio identities:
  `Papers.«arxiv-2103.05829».existsUnique_min_norm_sq_linear_constraint`,
  `Papers.«arxiv-2103.05829».predicted_residual_eq`,
  `Papers.«arxiv-2103.05829».predicted_reduction_eq`,
  `Papers.«arxiv-2103.05829».predicted_reduction_seq_eq`,
  `Papers.«arxiv-2103.05829».norm_gcnmStep_le`,
  `Papers.«arxiv-2103.05829».modelTrustRatio_eq_trustRatio`,
  `Papers.«arxiv-2103.05829».effectiveTrustRatio_eq_trustRatio`.
* Thin QR equivalence and existence:
  `Papers.«arxiv-2103.05829».qr_newtonStep_eq`,
  `Papers.«arxiv-2103.05829».exists_thin_qr_of_surjective`.
* Taylor bounds, trust-ratio error bounds, descent direction, and finite-difference Jacobian:
  `Papers.«arxiv-2103.05829».norm_sub_fderiv_le_of_lipschitzOn`,
  `Papers.«arxiv-2103.05829».abs_one_sub_effectiveTrustRatio_le`,
  `Papers.«arxiv-2103.05829».abs_one_sub_effectiveTrustRatio_self_le`,
  `Papers.«arxiv-2103.05829».hasGradientAt_residualNorm`,
  `Papers.«arxiv-2103.05829».inner_gradient_residualNorm_newtonStep`,
  `Papers.«arxiv-2103.05829».tendsto_finiteDiffJacobian`,
  `Papers.«arxiv-2103.05829».norm_finiteDiffJacobian_sub_fderiv_le`.

## Source correspondence

`ptctrunle_R1.tex` (Sections 2.2--2.4, Lemma 3.1):
* `\label{CSDP}`, `\label{SMEDAE}`, `\label{GICNM}`: `existsUnique_min_norm_sq_linear_constraint`,
  `clmMoorePenrose_eq_adjoint_comp_inv`.
* `\label{SKJTQR}`: `qr_newtonStep_eq`, `exists_thin_qr_of_surjective`.
* `\label{DESD}`: `hasGradientAt_residualNorm`, `inner_scaled_adjoint_newtonStep`,
  `inner_gradient_residualNorm_newtonStep`.
* `\label{NUMHESS}`: `tendsto_finiteDiffJacobian`, `norm_finiteDiffJacobian_sub_fderiv_le`.
* `\label{SVD}`, `\label{UBINVJ}`, `\label{GINVJK}`, `\label{INJACUPB}`, `\label{ESTSK}`:
  `surjective_of_rowMinSingularValue_ge`, `opNorm_clmMoorePenrose_le`, `norm_gcnmStep_le`.
* `\label{LEMESTPRED}`, `\label{PREMFK1}`, `\label{PRERED}`, `\label{RHOKO}`, `\label{RHOK}`:
  `predicted_residual_eq`, `predicted_reduction_eq`, `predicted_reduction_seq_eq`,
  `modelTrustRatio_eq_trustRatio`, `effectiveTrustRatio_eq_trustRatio`.
* `\label{LIPAPUB}`, `\label{LINAPUPB}`, `\label{ESTRHO}`, `\label{UNESTRHOEN}`,
  `\label{RHOKNALE}`: `norm_sub_fderiv_le_of_lipschitzOn`,
  `abs_one_sub_effectiveTrustRatio_le`, `abs_one_sub_effectiveTrustRatio_self_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_05829

open Filter InnerProductSpace Module
open scoped InnerProductSpace Matrix Topology

/-! ### Moore--Penrose Normal Equations and Smallest Singular Value Bounds -/

section MoorePenroseAndSingularValues

section AbstractInnerProduct

variable {E G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- When `J` is surjective, `clmMoorePenrose J` is a right inverse of `J`. -/
theorem apply_clmMoorePenrose_of_surjective {J : E →L[ℝ] G}
    (hJ : Function.Surjective J) (y : G) :
    J (clmMoorePenrose J y) = y := by
  rw [clmMoorePenrose_apply]
  exact LinearMap.congr_fun (J.toLinearMap.comp_moorePenroseInverse_of_surjective hJ) y

/-- When `J` is bijective, `clmMoorePenrose J` is a left inverse of `J`. -/
theorem clmMoorePenrose_apply_self_of_bijective {J : E →L[ℝ] G}
    (hJ : Function.Bijective J) (x : E) :
    clmMoorePenrose J (J x) = x :=
  hJ.injective (apply_clmMoorePenrose_of_surjective hJ.surjective (J x))

/-- If `J : E →L[ℝ] G` is surjective between finite-dimensional real inner product spaces, then
`J ∘L J.adjoint` is bijective. -/
theorem bijective_comp_adjoint_of_surjective {J : E →L[ℝ] G} (hJ : Function.Surjective J) :
    Function.Bijective (J ∘L J.adjoint) := by
  have hinj : Function.Injective (J ∘L J.adjoint).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hinner : ⟪J.adjoint y, J.adjoint y⟫_ℝ = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, inner_zero_right]
        using congrArg (fun z ↦ ⟪y, z⟫_ℝ) hy
    obtain ⟨x, rfl⟩ := hJ y
    exact inner_self_eq_zero.mp (by
      rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero.mp hinner,
        inner_zero_right])
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Normal-equation representation of `clmMoorePenrose J` for a surjective operator `J`:
`J⁺ = J† ∘L (J ∘L J†)⁻¹`. -/
theorem clmMoorePenrose_eq_adjoint_comp_inv {J : E →L[ℝ] G} (hJ : Function.Surjective J) :
    clmMoorePenrose J =
      J.adjoint ∘L
        (LinearEquiv.ofBijective (J ∘L J.adjoint).toLinearMap
          (bijective_comp_adjoint_of_surjective hJ)).symm.toContinuousLinearMap := by
  let e := LinearEquiv.ofBijective (J ∘L J.adjoint).toLinearMap
    (bijective_comp_adjoint_of_surjective hJ)
  let S : G →L[ℝ] G := e.symm.toContinuousLinearMap
  let B : G →L[ℝ] E := J.adjoint ∘L S
  have hJS : (J ∘L J.adjoint) ∘L S = 1 := ContinuousLinearMap.ext e.apply_symm_apply
  have hSJ : S ∘L (J ∘L J.adjoint) = 1 := ContinuousLinearMap.ext e.symm_apply_apply
  have hJB_apply : ∀ y : G, J (B y) = y := fun y ↦ DFunLike.congr_fun
    (by dsimp only [B]; rw [← ContinuousLinearMap.comp_assoc, hJS] : J ∘L B = 1) y
  have hS_adj : S.adjoint = S := by
    have h1 : (J ∘L J.adjoint) ∘L S.adjoint = 1 := by
      have hJJ_adj : (J ∘L J.adjoint).adjoint = J ∘L J.adjoint := by
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
      calc
        (J ∘L J.adjoint) ∘L S.adjoint
            = (S ∘L (J ∘L J.adjoint).adjoint).adjoint := by
              rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
        _ = (S ∘L (J ∘L J.adjoint)).adjoint := by rw [hJJ_adj]
        _ = 1 := by rw [hSJ]; exact ContinuousLinearMap.adjoint_id
    calc
      S.adjoint = (S ∘L (J ∘L J.adjoint)) ∘L S.adjoint := by rw [hSJ]; rfl
      _ = S ∘L ((J ∘L J.adjoint) ∘L S.adjoint) := ContinuousLinearMap.comp_assoc _ _ _
      _ = S := by rw [h1]; rfl
  have hBJ_adj : (B ∘L J).adjoint = B ∘L J := by
    calc
      (B ∘L J).adjoint = J.adjoint ∘L (S.adjoint ∘L J.adjoint.adjoint) := by
        simp only [B, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
      _ = B ∘L J := by
        rw [hS_adj, ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_assoc]
  have hmp : LinearMap.IsMoorePenroseInverse J.toLinearMap B.toLinearMap :=
    { comp_comp_self := LinearMap.ext fun x ↦ hJB_apply (J x)
      comp_comp_self' := LinearMap.ext fun y ↦ congrArg B (hJB_apply y)
      isSymmetric_comp := fun x y ↦ by
        change ⟪J (B x), y⟫_ℝ = ⟪x, J (B y)⟫_ℝ
        rw [hJB_apply x, hJB_apply y]
      isSymmetric_comp' := fun x y ↦ by
        change ⟪(B ∘L J) x, y⟫_ℝ = ⟪x, (B ∘L J) y⟫_ℝ
        rw [← ContinuousLinearMap.adjoint_inner_right, hBJ_adj] }
  ext y
  rw [clmMoorePenrose_apply]
  exact (LinearMap.congr_fun
    ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse J.toLinearMap).mp hmp) y).symm

end AbstractInnerProduct

private theorem dim_pos_and_finrank_range_eq {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J) :
    0 < m ∧ Module.finrank ℝ (LinearMap.range J.toLinearMap) = m := by
  have hpos : 0 < J.toLinearMap.singularValues (m - 1) := by
    rw [← rowMinSingularValue_def]
    exact lt_of_lt_of_le hc hσ
  have hlt : m - 1 < Module.finrank ℝ (LinearMap.range J.toLinearMap) :=
    J.toLinearMap.singularValues_pos_iff_lt_finrank_range.mp hpos
  have hle : Module.finrank ℝ (LinearMap.range J.toLinearMap) ≤ m := by
    simpa [finrank_euclideanSpace_fin] using (Submodule.finrank_le (LinearMap.range J.toLinearMap))
  omega

/-- A positive lower bound `0 < cσ ≤ rowMinSingularValue J` implies `0 < m`. -/
theorem dim_pos_of_rowMinSingularValue_ge {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J) :
    0 < m :=
  (dim_pos_and_finrank_range_eq hc hσ).1

/-- A positive lower bound `0 < cσ ≤ rowMinSingularValue J` implies surjectivity of `J`. -/
theorem surjective_of_rowMinSingularValue_ge {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J) :
    Function.Surjective J := by
  have hrank := (dim_pos_and_finrank_range_eq hc hσ).2
  have htop : LinearMap.range J.toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [finrank_euclideanSpace_fin] using hrank)
  simpa [LinearMap.range_eq_top] using htop

/-- On a square Euclidean space `EuclideanSpace ℝ (Fin n)`, a positive lower bound
`0 < cσ ≤ rowMinSingularValue J` implies `J` is bijective. -/
theorem bijective_of_rowMinSingularValue_ge_square {n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J) :
    Function.Bijective J := by
  have hsurj : Function.Surjective J := surjective_of_rowMinSingularValue_ge hc hσ
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- A positive lower bound `0 < cσ ≤ rowMinSingularValue J` implies `m ≤ n`. -/
theorem dim_le_of_rowMinSingularValue_ge {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J) :
    m ≤ n := by
  have hrank := (dim_pos_and_finrank_range_eq hc hσ).2
  simpa [hrank, finrank_euclideanSpace_fin] using J.toLinearMap.finrank_range_le

private theorem smallestNonzeroSingularValue_eq_rowMinSingularValue {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J) :
    J.smallestNonzeroSingularValue = rowMinSingularValue J := by
  obtain ⟨hm, hrank⟩ := dim_pos_and_finrank_range_eq hc hσ
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_def, hrank, ite_eq_right hm.ne',
    rowMinSingularValue_def]

/-- Under `0 < cσ ≤ rowMinSingularValue J`, `clmMoorePenrose J` is a right inverse of `J`. -/
theorem apply_clmMoorePenrose_of_rowMinSingularValue_ge {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J)
    (y : EuclideanSpace ℝ (Fin m)) :
    J (clmMoorePenrose J y) = y :=
  apply_clmMoorePenrose_of_surjective (surjective_of_rowMinSingularValue_ge hc hσ) y

/-- Pointwise norm bound `‖clmMoorePenrose J y‖ ≤ cσ⁻¹ * ‖y‖` under
`0 < cσ ≤ rowMinSingularValue J`. -/
theorem norm_clmMoorePenrose_apply_le {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖clmMoorePenrose J y‖ ≤ cσ⁻¹ * ‖y‖ := by
  have hcoerc := J.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal
    (J.moorePenroseInverse_mem_ker_orthogonal y)
  rw [← clmMoorePenrose_apply, smallestNonzeroSingularValue_eq_rowMinSingularValue hc hσ,
    apply_clmMoorePenrose_of_rowMinSingularValue_ge hc hσ y] at hcoerc
  have hc_le : cσ * ‖clmMoorePenrose J y‖ ≤ ‖y‖ :=
    (mul_le_mul_of_nonneg_right hσ (norm_nonneg _)).trans hcoerc
  exact (le_inv_mul_iff₀ hc).mpr hc_le

/-- Operator norm bound `‖clmMoorePenrose J‖ ≤ cσ⁻¹` under `0 < cσ ≤ rowMinSingularValue J`. -/
theorem opNorm_clmMoorePenrose_le {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J) :
    ‖clmMoorePenrose J‖ ≤ cσ⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
    (norm_clmMoorePenrose_apply_le hc hσ)

/-- For `0 < n` and `0 ≤ c`, the smallest row singular value of `c • id` on
`EuclideanSpace ℝ (Fin n)` equals `c`. -/
theorem rowMinSingularValue_smul_id {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    rowMinSingularValue (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) = c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rw [zero_smul, rowMinSingularValue_def]
    simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.singularValues_zero,
      Finsupp.coe_zero, Pi.zero_apply]
  · set idCLM := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
    have hid_ne : idCLM ≠ 0 := fun h ↦ by
      have h1 := DFunLike.congr_fun h (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))
      simp only [idCLM, ContinuousLinearMap.id_apply, zero_apply] at h1
      have h0 := congrFun (congrArg WithLp.ofLp h1) ⟨0, hn⟩
      simp only [EuclideanSpace.single, PiLp.single_apply, ite_true, PiLp.zero_apply,
        one_ne_zero] at h0
    obtain ⟨v, _, hv_norm, hv_eq⟩ :=
      ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hid_ne
    have hid_sv : idCLM.smallestNonzeroSingularValue = 1 := by
      simpa only [idCLM, ContinuousLinearMap.id_apply, hv_norm] using hv_eq.symm
    have hrange : LinearMap.range (c • idCLM).toLinearMap = ⊤ := LinearMap.range_eq_top.mpr
      fun y ↦ ⟨c⁻¹ • y, by
        change (c • idCLM) (c⁻¹ • y) = y
        rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hc_pos.ne',
          one_smul]⟩
    have hrank : Module.finrank ℝ (LinearMap.range (c • idCLM).toLinearMap) = n := by
      rw [hrange, finrank_top, finrank_euclideanSpace_fin]
    have hsmv : (c • idCLM).smallestNonzeroSingularValue = rowMinSingularValue (c • idCLM) := by
      rw [ContinuousLinearMap.smallestNonzeroSingularValue_def, hrank, ite_eq_right hn.ne',
        rowMinSingularValue_def]
    rw [← hsmv, ContinuousLinearMap.smallestNonzeroSingularValue_smul, hid_sv,
      Real.norm_of_nonneg hc, mul_one]

/-- For nonzero `c`, the Moore--Penrose pseudoinverse of `c • id` acts by `c⁻¹ • ·`. -/
theorem clmMoorePenrose_smul_id {n : ℕ} {c : ℝ} (hc : c ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    clmMoorePenrose (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y = c⁻¹ • y := by
  set idCLM := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have happly : ∀ z : EuclideanSpace ℝ (Fin n), (c • idCLM) (c⁻¹ • z) = z := fun z ↦ by
    rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hbij : Function.Bijective (c • idCLM) := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun z ↦ ⟨c⁻¹ • z, happly z⟩⟩
    have h1 := congrArg (c⁻¹ • ·) hx
    simpa only [smul_apply, idCLM, ContinuousLinearMap.id_apply, smul_smul, inv_mul_cancel₀ hc,
      one_smul] using h1
  simpa only [happly y] using clmMoorePenrose_apply_self_of_bijective hbij (c⁻¹ • y)

end MoorePenroseAndSingularValues

/-! ### Minimum-Norm Step, Predicted Reduction, and Trust-Ratio Identities -/

section StepsAndReduction

/-- When `J` is surjective, `newtonStep J Fx` satisfies `J (newtonStep J Fx) = -Fx`. -/
theorem apply_newtonStep_of_surjective {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Surjective J) (Fx : EuclideanSpace ℝ (Fin m)) :
    J (newtonStep J Fx) = -Fx := by
  rw [newtonStep_def, map_neg, apply_clmMoorePenrose_of_surjective hJ]

/-- Every `s` satisfying `J s = -Fx` has squared norm at least `‖newtonStep J Fx‖ ^ 2`. -/
theorem norm_sq_newtonStep_le {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (Fx : EuclideanSpace ℝ (Fin m))
    {s : EuclideanSpace ℝ (Fin n)} (hs : J s = -Fx) :
    ‖newtonStep J Fx‖ ^ 2 ≤ ‖s‖ ^ 2 := by
  have hls : J.IsLeastSquaresSol (-Fx) s := fun z ↦ by
    rw [hs, sub_self, norm_zero]
    exact norm_nonneg _
  have hpyth := J.norm_sq_eq_norm_moorePenroseInverse_sq_add_of_isLeastSquaresSol hls
  rw [← clmMoorePenrose_apply, map_neg, ← newtonStep_def] at hpyth
  linarith [sq_nonneg ‖s - newtonStep J Fx‖]

/-- Constrained shortest-distance characterization: when `J` is surjective, `newtonStep J Fx` is
the unique minimizer of `‖s‖ ^ 2` subject to `J s = -Fx`. -/
theorem existsUnique_min_norm_sq_linear_constraint {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Surjective J) (Fx : EuclideanSpace ℝ (Fin m)) :
    ∃! s : EuclideanSpace ℝ (Fin n),
      J s = -Fx ∧ ∀ s' : EuclideanSpace ℝ (Fin n), J s' = -Fx → ‖s‖ ^ 2 ≤ ‖s'‖ ^ 2 := by
  refine ⟨newtonStep J Fx,
    ⟨apply_newtonStep_of_surjective hJ Fx, fun _ hs' ↦ norm_sq_newtonStep_le Fx hs'⟩, ?_⟩
  rintro s ⟨hs, hmin⟩
  have hls : J.IsLeastSquaresSol (-Fx) s := fun z ↦ by
    rw [hs, sub_self, norm_zero]
    exact norm_nonneg _
  have hle_norm : ‖s‖ ≤ ‖J.toLinearMap.moorePenroseInverse (-Fx)‖ := by
    rw [← clmMoorePenrose_apply, map_neg, ← newtonStep_def]
    have hsq := hmin (newtonStep J Fx) (apply_newtonStep_of_surjective hJ Fx)
    nlinarith [norm_nonneg s, norm_nonneg (newtonStep J Fx)]
  have heq := J.eq_moorePenroseInverse_of_isLeastSquaresSol_of_norm_le hls hle_norm
  rwa [← clmMoorePenrose_apply, map_neg, ← newtonStep_def] at heq

/-- Linear model residual identity: for surjective `J` and `1 + dt ≠ 0`,
`Fx + J (gcnmStep dt J Fx) = (1 / (1 + dt)) • Fx`. -/
theorem predicted_residual_eq {m n : ℕ} {dt : ℝ} (hdt : 1 + dt ≠ 0)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Surjective J) (Fx : EuclideanSpace ℝ (Fin m)) :
    Fx + J (gcnmStep dt J Fx) = (1 / (1 + dt)) • Fx := by
  rw [gcnmStep_def, map_smul, apply_newtonStep_of_surjective hJ, smul_neg]
  calc
    Fx + -((dt / (1 + dt)) • Fx)
        = (1 : ℝ) • Fx + (-(dt / (1 + dt))) • Fx := by rw [one_smul, neg_smul]
    _ = (1 + -(dt / (1 + dt))) • Fx := (add_smul _ _ _).symm
    _ = (1 / (1 + dt)) • Fx := by congr 1; field_simp [hdt]; ring

/-- Predicted residual norm reduction for surjective `J` and `0 ≤ dt`:
`‖Fx‖ - ‖Fx + J (gcnmStep dt J Fx)‖ = (dt / (1 + dt)) * ‖Fx‖`. -/
theorem predicted_reduction_eq_of_surjective {m n : ℕ} {dt : ℝ} (hdt : 0 ≤ dt)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Surjective J) (Fx : EuclideanSpace ℝ (Fin m)) :
    ‖Fx‖ - ‖Fx + J (gcnmStep dt J Fx)‖ = (dt / (1 + dt)) * ‖Fx‖ := by
  have hpos : 0 < 1 + dt := by linarith
  rw [predicted_residual_eq hpos.ne' hJ Fx, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [hpos.ne']
  ring

/-- Predicted residual norm reduction under `0 < cσ ≤ rowMinSingularValue J` and `0 ≤ dt`. -/
theorem predicted_reduction_eq {m n : ℕ} {dt : ℝ} (hdt : 0 ≤ dt)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J)
    (Fx : EuclideanSpace ℝ (Fin m)) :
    ‖Fx‖ - ‖Fx + J (gcnmStep dt J Fx)‖ = (dt / (1 + dt)) * ‖Fx‖ :=
  predicted_reduction_eq_of_surjective hdt (surjective_of_rowMinSingularValue_ge hc hσ) Fx

/-- Sequence form of the predicted reduction identity for a sequence `(J k, dt k, Fx k)` satisfying
`0 < cσ ≤ rowMinSingularValue (J k)` and `0 ≤ dt k`. -/
theorem predicted_reduction_seq_eq {m n : ℕ} {cσ : ℝ} (hc : 0 < cσ)
    (J : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Fx : ℕ → EuclideanSpace ℝ (Fin m)) (dt : ℕ → ℝ)
    (hσ : ∀ k, cσ ≤ rowMinSingularValue (J k)) (hdt : ∀ k, 0 ≤ dt k) (k : ℕ) :
    ‖Fx k‖ - ‖Fx k + J k (gcnmStep (dt k) (J k) (Fx k))‖ =
      (dt k / (1 + dt k)) * ‖Fx k‖ :=
  predicted_reduction_eq (hdt k) hc (hσ k) (Fx k)

/-- Step-norm upper bound `‖gcnmStep dt J Fx‖ ≤ (dt / (cσ * (1 + dt))) * ‖Fx‖`. -/
theorem norm_gcnmStep_le {m n : ℕ} {dt : ℝ} (hdt : 0 ≤ dt)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J)
    (Fx : EuclideanSpace ℝ (Fin m)) :
    ‖gcnmStep dt J Fx‖ ≤ (dt / (cσ * (1 + dt))) * ‖Fx‖ := by
  have hpos : 0 < 1 + dt := by linarith
  have hnonneg : 0 ≤ dt / (1 + dt) := div_nonneg hdt hpos.le
  rw [gcnmStep_def, norm_smul, Real.norm_of_nonneg hnonneg, newtonStep_def, norm_neg]
  exact (mul_le_mul_of_nonneg_left (norm_clmMoorePenrose_apply_le hc hσ Fx) hnonneg).trans_eq
    (by field_simp [hc.ne', hpos.ne'])

/-- When `J` is surjective, `0 ≤ dt`, and `s = gcnmStep dt J (F x)`, `modelTrustRatio` equals
`trustRatio`. -/
theorem modelTrustRatio_eq_trustRatio {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Surjective J) (x : EuclideanSpace ℝ (Fin n)) {dt : ℝ} (hdt : 0 ≤ dt)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s = gcnmStep dt J (F x)) :
    modelTrustRatio F J x s = trustRatio F x dt J := by
  subst hs
  rw [modelTrustRatio_def, trustRatio_def, predicted_reduction_eq_of_surjective hdt hJ (F x)]

/-- When `J` is surjective and `0 ≤ dt`, the linear model residual never exceeds `‖F x‖`, so
`effectiveTrustRatio` equals `trustRatio`. -/
theorem effectiveTrustRatio_eq_trustRatio_of_surjective {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {dt : ℝ} (hdt : 0 ≤ dt)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Surjective J) :
    effectiveTrustRatio F x dt J = trustRatio F x dt J := by
  have hpred := predicted_reduction_eq_of_surjective hdt hJ (F x)
  have hnonneg : 0 ≤ (dt / (1 + dt)) * ‖F x‖ :=
    mul_nonneg (div_nonneg hdt (by linarith)) (norm_nonneg _)
  have hle : ‖F x + J (gcnmStep dt J (F x))‖ ≤ ‖F x‖ := by linarith
  rw [effectiveTrustRatio_def, ite_eq_right (not_lt.mpr hle)]

/-- Under `0 < cσ ≤ rowMinSingularValue J` and `0 ≤ dt`, `effectiveTrustRatio` equals
`trustRatio`. -/
theorem effectiveTrustRatio_eq_trustRatio {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {dt : ℝ} (hdt : 0 ≤ dt)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J) :
    effectiveTrustRatio F x dt J = trustRatio F x dt J :=
  effectiveTrustRatio_eq_trustRatio_of_surjective F x hdt
    (surjective_of_rowMinSingularValue_ge hc hσ)

end StepsAndReduction

/-! ### Thin QR Equivalence and Existence -/

section ThinQR

private lemma toEuclideanLin_transpose_eq_adjoint {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.toEuclideanLin Jᵀ = (Matrix.toEuclideanLin J).adjoint := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint J

/-- Solving the thin-QR triangular system `Rᵀ d = -Fx` and lifting `Q d` yields the exact
minimum-norm Newton step `newtonStep J Fx`. -/
theorem qr_newtonStep_eq {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ)
    (hqr : Jᵀ = Q * R) (hQ : Optimization.HasOrthonormalCols Q) (hR : IsUnit R)
    (d Fx : EuclideanSpace ℝ (Fin m)) (hd : Matrix.toEuclideanLin Rᵀ d = -Fx) :
    Matrix.toEuclideanLin Q d =
      newtonStep (Matrix.toEuclideanLin J).toContinuousLinearMap Fx := by
  let Jclm := (Matrix.toEuclideanLin J).toContinuousLinearMap
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hJQ : J * Q = Rᵀ := by
    calc
      J * Q = (Q * R)ᵀ * Q := by rw [← hqr, Matrix.transpose_transpose]
      _ = Rᵀ * (Qᵀ * Q) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ := by rw [(Optimization.hasOrthonormalCols_iff Q).mp hQ, Matrix.mul_one]
  have hJQd : Jclm (Matrix.toEuclideanLin Q d) = -Fx := by
    change Matrix.toEuclideanLin J (Matrix.toEuclideanLin Q d) = -Fx
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hJQ, hd]
  have hls : Jclm.IsLeastSquaresSol (-Fx) (Matrix.toEuclideanLin Q d) := fun z ↦ by
    rw [hJQd, sub_self, norm_zero]
    exact norm_nonneg _
  have hQRinv : Q = Jᵀ * R⁻¹ := by
    rw [hqr, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hRdet, Matrix.mul_one]
  have horth : Matrix.toEuclideanLin Q d ∈ (LinearMap.ker Jclm.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hQd : Matrix.toEuclideanLin Q d =
        Jclm.toLinearMap.adjoint (Matrix.toEuclideanLin R⁻¹ d) := by
      have hadj : Jclm.toLinearMap.adjoint = Matrix.toEuclideanLin Jᵀ :=
        (toEuclideanLin_transpose_eq_adjoint J).symm
      rw [hadj, hQRinv, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hQd, LinearMap.adjoint_inner_right, LinearMap.mem_ker.mp hu, inner_zero_left]
  have heq := Jclm.eq_moorePenroseInverse_of_isLeastSquaresSol_of_mem_ker_orthogonal hls horth
  rwa [← clmMoorePenrose_apply, map_neg, ← newtonStep_def] at heq

/-- Every surjective `Matrix.toEuclideanLin J` admits a thin QR factorization `Jᵀ = Q * R` with
orthonormal columns `Q`, invertible upper-triangular `R`, and strictly positive diagonal
entries. -/
theorem exists_thin_qr_of_surjective {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (hJ : Function.Surjective (Matrix.toEuclideanLin J)) :
    ∃ (Q : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ),
      Optimization.HasOrthonormalCols Q ∧ R.IsUpperTriangular ∧ IsUnit R ∧
        (∀ j : Fin m, 0 < R j j) ∧ Jᵀ = Q * R := by
  have hmul_surj : J.mulVec.Surjective := fun v ↦ by
    obtain ⟨x, hx⟩ := hJ (WithLp.toLp 2 v)
    exact ⟨WithLp.ofLp x, by simpa only [Matrix.toLpLin_apply] using congrArg WithLp.ofLp hx⟩
  have hJ_rank : J.rank = m :=
    (Matrix.mulVec_surjective_iff_rank_eq_card.mp hmul_surj).trans (Fintype.card_fin m)
  have hmn : m ≤ n := hJ_rank ▸ J.rank_le_width
  obtain ⟨Q, R, hQ, hR_tri, -, hqr, hR_pos⟩ := Matrix.exists_thin_qr_factorization hmn Jᵀ
  have hR_pos' : ∀ j : Fin m, 0 < R j j := hR_pos ((Matrix.rank_transpose J).trans hJ_rank)
  have hQ_orth : Optimization.HasOrthonormalCols Q := by
    rw [Optimization.hasOrthonormalCols_iff, ← Matrix.conjTranspose_eq_transpose_of_trivial Q,
      ← Matrix.isUnitaryCols_iff]
    exact hQ
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hR_tri]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos' j).ne'
  exact ⟨Q, R, hQ_orth, hR_tri, hR_unit, hR_pos', hqr⟩

end ThinQR

/-! ### Taylor Bounds, Trust-Ratio Estimates, Descent Direction, and Finite-Difference Jacobian -/

section TaylorDescentAndFiniteDiff

/-- Quadratic Taylor bound on a convex set `U` when `fderiv ℝ F` is `L`-Lipschitz on `U`. -/
theorem norm_sub_fderiv_le_of_lipschitzOn {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    (hF : ∀ u ∈ U, DifferentiableAt ℝ F u)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ u ∈ U, ∀ v ∈ U, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * ‖u - v‖)
    {x s z : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hxs : x + s ∈ U) (hz : z ∈ U) :
    ‖F (x + s) - F x - fderiv ℝ F z s‖ ≤ L * (‖x - z‖ * ‖s‖ + (1 / 2) * ‖s‖ ^ 2) := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • s ∈ U := fun t ht ↦ by
    convert hU hx hxs (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t) using 1
    module
  let φ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ F (x + t • s) - t • fderiv ℝ F z s
  let φ' : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ (fderiv ℝ F (x + t • s) - fderiv ℝ F z) s
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := (Set.uIcc_of_le (α := ℝ) zero_le_one) ▸ ht
    have hγ : HasDerivAt (fun u : ℝ ↦ x + u • s) s t := by
      simpa using ((hasDerivAt_id t).smul_const s).const_add x
    have hlin : HasDerivAt (fun u : ℝ ↦ u • fderiv ℝ F z s) (fderiv ℝ F z s) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ F z s)
    exact ((hF _ (hseg t ht')).hasFDerivAt.comp_hasDerivAt t hγ).sub hlin
  have hcont : ContinuousOn φ' (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro t₁ ht₁ ε hε
    have hLip_t : ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        ‖φ' t₂ - φ' t₁‖ ≤ (L * ‖s‖ ^ 2) * |t₂ - t₁| := fun t₂ ht₂ ↦ by
      have hdiff : φ' t₂ - φ' t₁ = (fderiv ℝ F (x + t₂ • s) - fderiv ℝ F (x + t₁ • s)) s := by
        simp only [φ', sub_apply]; abel
      have h2 := hLip _ (hseg t₂ ht₂) _ (hseg t₁ ht₁)
      have hsub : x + t₂ • s - (x + t₁ • s) = (t₂ - t₁) • s := by module
      rw [hsub, norm_smul, Real.norm_eq_abs] at h2
      rw [hdiff]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right h2 (norm_nonneg s)).trans_eq (by ring))
    refine ⟨ε / (L * ‖s‖ ^ 2 + 1), by positivity, fun t₂ ht₂ hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have hpos : 0 < L * ‖s‖ ^ 2 + 1 := by positivity
    calc
      ‖φ' t₂ - φ' t₁‖ ≤ (L * ‖s‖ ^ 2) * |t₂ - t₁| := hLip_t t₂ ht₂
      _ ≤ (L * ‖s‖ ^ 2 + 1) * |t₂ - t₁| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L * ‖s‖ ^ 2 + 1) * (ε / (L * ‖s‖ ^ 2 + 1)) := by
        gcongr; simpa only [Real.norm_eq_abs] using hdist
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  have hint : IntervalIntegrable φ' MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, φ' t = F (x + s) - F x - fderiv ℝ F z s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [φ, one_smul, zero_smul, add_zero, sub_zero]; abel
  let g : ℝ → ℝ := fun t ↦ L * ‖x - z‖ * ‖s‖ + (L * ‖s‖ ^ 2) * t
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖φ' t‖ ≤ g t := fun t ht ↦ by
    have h2 := hLip _ (hseg t ⟨ht.1.le, ht.2⟩) _ hz
    have htri : ‖x + t • s - z‖ ≤ ‖x - z‖ + t * ‖s‖ := by
      calc
        ‖x + t • s - z‖ = ‖(x - z) + t • s‖ := by congr 1; module
        _ ≤ ‖x - z‖ + ‖t • s‖ := norm_add_le _ _
        _ = ‖x - z‖ + t * ‖s‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    calc
      ‖φ' t‖ ≤ ‖fderiv ℝ F (x + t • s) - fderiv ℝ F z‖ * ‖s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖x + t • s - z‖) * ‖s‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg s)
      _ ≤ (L * (‖x - z‖ + t * ‖s‖)) * ‖s‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htri hL0) (norm_nonneg s)
      _ = g t := by simp only [g]; ring
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc zero_le_one
  have hint_id : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := fun t _ ↦ by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Continuous.continuousOn continuous_id).intervalIntegrable_of_Icc zero_le_one)]
    norm_num
  have hint_g : ∫ t in (0 : ℝ)..1, g t = L * (‖x - z‖ * ‖s‖ + (1 / 2) * ‖s‖ ^ 2) := by
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (L * ‖s‖ ^ 2) * t) MeasureTheory.volume 0 1 :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc zero_le_one
    change ∫ t in (0 : ℝ)..1, (L * ‖x - z‖ * ‖s‖ + (L * ‖s‖ ^ 2) * t) = _
    rw [intervalIntegral.integral_add intervalIntegrable_const h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hint_id]
    norm_num; ring
  rw [← hftc]
  exact (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (MeasureTheory.ae_of_all _ hbound) hg_int).trans_eq hint_g

/-- Specialized quadratic Taylor bound at `z = x` on a convex set `U`. -/
theorem norm_sub_fderiv_self_le_of_lipschitzOn {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    (hF : ∀ u ∈ U, DifferentiableAt ℝ F u)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ u ∈ U, ∀ v ∈ U, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * ‖u - v‖)
    {x s : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hxs : x + s ∈ U) :
    ‖F (x + s) - F x - fderiv ℝ F x s‖ ≤ (1 / 2) * L * ‖s‖ ^ 2 := by
  have h := norm_sub_fderiv_le_of_lipschitzOn hU hF hL0 hLip hx hxs hx
  simpa only [sub_self, norm_zero, zero_mul, zero_add, mul_left_comm, mul_assoc] using h

/-- Difference form of the quadratic Taylor bound on a convex set `U`, written in terms of `x`,
`y`, and `z` rather than `s = y - x`. -/
theorem norm_F_sub_F_sub_fderiv_le_of_lipschitzOn {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    (hF : ∀ u ∈ U, DifferentiableAt ℝ F u)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ u ∈ U, ∀ v ∈ U, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * ‖u - v‖)
    {x y z : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    ‖F y - F x - fderiv ℝ F z (y - x)‖ ≤ L * (‖x - z‖ * ‖y - x‖ + (1 / 2) * ‖y - x‖ ^ 2) := by
  have hxy : x + (y - x) = y := add_sub_cancel x y
  have h := norm_sub_fderiv_le_of_lipschitzOn hU hF hL0 hLip hx (hxy.symm ▸ hy) hz
  rwa [hxy] at h

/-- Unified trust-ratio approximation bound on a convex set `U` when `J = fderiv ℝ F z` satisfies
`0 < cσ ≤ rowMinSingularValue J`, `0 < dt`, and `F x ≠ 0`:
`|1 - effectiveTrustRatio F x dt J|` is bounded by
`(L / cσ) * (‖x - z‖ + (1 / (2 * cσ)) * (dt / (1 + dt)) * ‖F x‖)`. -/
theorem abs_one_sub_effectiveTrustRatio_le {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    (hF : ∀ u ∈ U, DifferentiableAt ℝ F u)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ u ∈ U, ∀ v ∈ U, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * ‖u - v‖)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {cσ : ℝ} (hc : 0 < cσ) (hσ : cσ ≤ rowMinSingularValue J)
    {x z : EuclideanSpace ℝ (Fin n)} {dt : ℝ} (hdt : 0 < dt) (hFx : F x ≠ 0)
    (hx : x ∈ U) (hxs : x + gcnmStep dt J (F x) ∈ U) (hz : z ∈ U)
    (hJ : J = fderiv ℝ F z) :
    |1 - effectiveTrustRatio F x dt J| ≤
      (L / cσ) * (‖x - z‖ + (1 / (2 * cσ)) * (dt / (1 + dt)) * ‖F x‖) := by
  let s := gcnmStep dt J (F x)
  let den := (dt / (1 + dt)) * ‖F x‖
  have h1dt : 0 < 1 + dt := by linarith
  have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx
  have hden_pos : 0 < den := mul_pos (div_pos hdt h1dt) hFx_pos
  have hpred : ‖F x‖ - ‖F x + J s‖ = den := predicted_reduction_eq hdt.le hc hσ (F x)
  rw [effectiveTrustRatio_eq_trustRatio F x hdt.le hc hσ, trustRatio_def]
  change |1 - (‖F x‖ - ‖F (x + s)‖) / den| ≤ _
  have hsub_eq : 1 - (‖F x‖ - ‖F (x + s)‖) / den = (‖F (x + s)‖ - ‖F x + J s‖) / den := by
    rw [one_sub_div hden_pos.ne']
    congr 1
    linarith [hpred]
  rw [hsub_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hrev : |‖F (x + s)‖ - ‖F x + J s‖| ≤ ‖F (x + s) - F x - fderiv ℝ F z s‖ := by
    have h1 := abs_norm_sub_norm_le (F (x + s)) (F x + J s)
    have h2 : F (x + s) - (F x + J s) = F (x + s) - F x - fderiv ℝ F z s := by
      rw [← hJ]; abel
    rwa [h2] at h1
  have htaylor := norm_sub_fderiv_le_of_lipschitzOn hU hF hL0 hLip hx hxs hz
  have hs_le : ‖s‖ ≤ cσ⁻¹ * den := by
    refine (norm_gcnmStep_le hdt.le hc hσ (F x)).trans_eq ?_
    dsimp [den]
    field_simp [hc.ne', h1dt.ne']
  have hs_sq : ‖s‖ ^ 2 ≤ (cσ⁻¹ * den) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg s) hs_le 2
  have hquad : ‖x - z‖ * ‖s‖ + (1 / 2) * ‖s‖ ^ 2 ≤
      ‖x - z‖ * (cσ⁻¹ * den) + (1 / 2) * (cσ⁻¹ * den) ^ 2 := by
    nlinarith [norm_nonneg (x - z), hs_le, hs_sq]
  calc
    |‖F (x + s)‖ - ‖F x + J s‖| ≤ ‖F (x + s) - F x - fderiv ℝ F z s‖ := hrev
    _ ≤ L * (‖x - z‖ * ‖s‖ + (1 / 2) * ‖s‖ ^ 2) := htaylor
    _ ≤ L * (‖x - z‖ * (cσ⁻¹ * den) + (1 / 2) * (cσ⁻¹ * den) ^ 2) :=
      mul_le_mul_of_nonneg_left hquad hL0
    _ = (L / cσ) * (‖x - z‖ + (1 / (2 * cσ)) * (dt / (1 + dt)) * ‖F x‖) * den := by
      dsimp [den]
      field_simp [hc.ne', h1dt.ne']

/-- Specialized trust-ratio approximation bound at `J = fderiv ℝ F x` on a convex set `U`:
`|1 - effectiveTrustRatio F x dt (fderiv ℝ F x)| ≤ (L / (2 * cσ ^ 2)) * (dt / (1 + dt)) * ‖F x‖`.
-/
theorem abs_one_sub_effectiveTrustRatio_self_le {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : Convex ℝ U)
    (hF : ∀ u ∈ U, DifferentiableAt ℝ F u)
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ u ∈ U, ∀ v ∈ U, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * ‖u - v‖)
    {x : EuclideanSpace ℝ (Fin n)} {cσ : ℝ} (hc : 0 < cσ)
    (hσ : cσ ≤ rowMinSingularValue (fderiv ℝ F x))
    {dt : ℝ} (hdt : 0 < dt) (hFx : F x ≠ 0)
    (hx : x ∈ U) (hxs : x + gcnmStep dt (fderiv ℝ F x) (F x) ∈ U) :
    |1 - effectiveTrustRatio F x dt (fderiv ℝ F x)| ≤
      (L / (2 * cσ ^ 2)) * (dt / (1 + dt)) * ‖F x‖ := by
  have h := abs_one_sub_effectiveTrustRatio_le hU hF hL0 hLip hc hσ hdt hFx hx hxs hx rfl
  refine h.trans_eq ?_
  rw [sub_self, norm_zero, zero_add]
  field_simp [hc.ne']

/-- At any `x` with `HasFDerivAt F J x` and `F x ≠ 0`, the residual norm `x ↦ ‖F x‖` has
gradient `‖F x‖⁻¹ • J† (F x)`. -/
theorem hasGradientAt_residualNorm {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {F : E → G} {J : E →L[ℝ] G} {x : E} (hF : HasFDerivAt F J x) (hFx : F x ≠ 0) :
    HasGradientAt (residualNorm F) (‖F x‖⁻¹ • J.adjoint (F x)) x := by
  have hsqrt := (hF.norm_sq).sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hFx))
  have hcongr : (fun y ↦ √(‖F y‖ ^ 2)) = residualNorm F := funext fun y ↦ by
    rw [residualNorm_def, Real.sqrt_sq (norm_nonneg _)]
  have hderiv :
      ((1 / (2 * √(‖F x‖ ^ 2))) • (2 • (innerSL ℝ (F x)).comp J)) =
        toDual ℝ E (‖F x‖⁻¹ • J.adjoint (F x)) := by
    ext v
    have hleft :
        ((1 / (2 * √(‖F x‖ ^ 2))) • (2 • (innerSL ℝ (F x)).comp J)) v =
          (1 / (2 * ‖F x‖)) * (2 * ⟪F x, J v⟫_ℝ) := by
      simp [Real.sqrt_sq (norm_nonneg _), smul_eq_mul]
    have hright :
        toDual ℝ E (‖F x‖⁻¹ • J.adjoint (F x)) v = ‖F x‖⁻¹ * ⟪F x, J v⟫_ℝ := by
      rw [toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
        ContinuousLinearMap.adjoint_inner_left]
    rw [hleft, hright]
    have hn : ‖F x‖ ≠ 0 := norm_ne_zero_iff.mpr hFx
    field_simp [hn]
  rw [hasGradientAt_iff_hasFDerivAt, ← hderiv, ← hcongr]
  exact hsqrt

/-- The scaled adjoint gradient `‖y‖⁻¹ • J† y` has inner product `-‖y‖` with `newtonStep J y`
when `J` is surjective and `y ≠ 0`. -/
theorem inner_scaled_adjoint_newtonStep {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Surjective J) {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    ⟪‖y‖⁻¹ • J.adjoint y, newtonStep J y⟫_ℝ = -‖y‖ := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [inner_smul_left, RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left,
    apply_newtonStep_of_surjective hJ y, inner_neg_right, real_inner_self_eq_norm_sq]
  field_simp [hn]

/-- Strict negativity of `⟪‖y‖⁻¹ • J† y, newtonStep J y⟫_ℝ` for surjective `J` and `y ≠ 0`. -/
theorem inner_scaled_adjoint_newtonStep_neg {m n : ℕ}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hJ : Function.Surjective J) {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    ⟪‖y‖⁻¹ • J.adjoint y, newtonStep J y⟫_ℝ < 0 := by
  rw [inner_scaled_adjoint_newtonStep hJ hy]
  exact neg_lt_zero.mpr (norm_pos_iff.mpr hy)

/-- `newtonStep J (F x)` is a strict descent direction for `residualNorm F` at `x`:
`⟪∇ (residualNorm F) x, newtonStep J (F x)⟫_ℝ = -‖F x‖`. -/
theorem inner_gradient_residualNorm_newtonStep {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hF : HasFDerivAt F J x) (hFx : F x ≠ 0) (hJ : Function.Surjective J) :
    ⟪gradient (residualNorm F) x, newtonStep J (F x)⟫_ℝ = -‖F x‖ := by
  rw [(hasGradientAt_residualNorm hF hFx).gradient]
  exact inner_scaled_adjoint_newtonStep hJ hFx

/-- Strict descent inequality `⟪∇ (residualNorm F) x, newtonStep J (F x)⟫_ℝ < 0`. -/
theorem inner_gradient_residualNorm_newtonStep_neg {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hF : HasFDerivAt F J x) (hFx : F x ≠ 0) (hJ : Function.Surjective J) :
    ⟪gradient (residualNorm F) x, newtonStep J (F x)⟫_ℝ < 0 := by
  rw [inner_gradient_residualNorm_newtonStep hF hFx hJ]
  exact neg_lt_zero.mpr (norm_pos_iff.mpr hFx)

private lemma finiteDiffJacobian_sub_norm_apply_le {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (eps : ℝ)
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖(finiteDiffJacobian F x eps - J) v‖ ≤ ∑ i : Fin n,
      |v i| * ‖finiteDiffJacobian F x eps (EuclideanSpace.single i (1 : ℝ)) -
        J (EuclideanSpace.single i (1 : ℝ))‖ := by
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  have hv_sum : (finiteDiffJacobian F x eps - J) v =
      ∑ i : Fin n, v i • (finiteDiffJacobian F x eps (EuclideanSpace.single i (1 : ℝ)) -
        J (EuclideanSpace.single i (1 : ℝ))) := by
    conv_lhs => rw [hv]
    simp only [sub_apply, map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]
  rw [hv_sum]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]

/-- Convergence of the finite-difference Jacobian to `J` as `eps → 0`, `eps ≠ 0`, when
`HasFDerivAt F J x`. -/
theorem tendsto_finiteDiffJacobian {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : HasFDerivAt F J x) :
    Tendsto (finiteDiffJacobian F x) (nhdsWithin 0 {0}ᶜ) (nhds J) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcol : ∀ i : Fin n,
      Tendsto (fun eps : ℝ ↦
          ‖finiteDiffJacobian F x eps (EuclideanSpace.single i (1 : ℝ)) -
            J (EuclideanSpace.single i (1 : ℝ))‖)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := fun i ↦ by
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
    have hFx0 : HasFDerivAt F J (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by simpa using hF
    have hd := (hFx0.comp_hasDerivAt (0 : ℝ) hγ).tendsto_slope_zero
    have hslope : Tendsto
        (fun eps : ℝ ↦ finiteDiffJacobian F x eps (EuclideanSpace.single i (1 : ℝ)))
        (nhdsWithin 0 {0}ᶜ) (nhds (J (EuclideanSpace.single i (1 : ℝ)))) := by
      simpa only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul,
        ← finiteDiffJacobian_single] using hd
    simpa only [sub_self, norm_zero] using
      (hslope.sub (tendsto_const_nhds (x := J (EuclideanSpace.single i (1 : ℝ))))).norm
  have hsum : Tendsto
      (fun eps : ℝ ↦ ∑ i : Fin n,
          ‖finiteDiffJacobian F x eps (EuclideanSpace.single i (1 : ℝ)) -
            J (EuclideanSpace.single i (1 : ℝ))‖)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
    | @insert a s ha ih => simpa only [Finset.sum_insert ha, zero_add] using (hcol a).add ih
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ norm_nonneg _) fun eps ↦ ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦
    (finiteDiffJacobian_sub_norm_apply_le F x eps J v).trans <|
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (norm_nonneg _)).trans_eq
        (by rw [← Finset.mul_sum, mul_comm])

/-- Quantitative operator-norm error bound for `finiteDiffJacobian` under global `L`-Lipschitz
continuity of `fderiv ℝ F`: `‖finiteDiffJacobian F x eps - fderiv ℝ F x‖ ≤ (√n / 2) * L * |eps|`.
-/
theorem norm_finiteDiffJacobian_sub_fderiv_le {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hF : Differentiable ℝ F) {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ u v, ‖fderiv ℝ F u - fderiv ℝ F v‖ ≤ L * ‖u - v‖)
    (x : EuclideanSpace ℝ (Fin n)) {eps : ℝ} (heps : eps ≠ 0) :
    ‖finiteDiffJacobian F x eps - fderiv ℝ F x‖ ≤ (Real.sqrt n / 2) * L * |eps| := by
  have hcol : ∀ i : Fin n,
      ‖finiteDiffJacobian F x eps (EuclideanSpace.single i (1 : ℝ)) -
          fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))‖ ≤ (L / 2) * |eps| := fun i ↦ by
    let eᵢ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
    have heᵢ_norm : ‖eᵢ‖ = 1 := by simp [eᵢ]
    have htaylor := norm_sub_fderiv_self_le_of_lipschitzOn convex_univ (fun u _ ↦ hF u) hL0
      (fun u _ v _ ↦ hLip u v) (Set.mem_univ x) (Set.mem_univ (x + eps • eᵢ))
    rw [norm_smul, Real.norm_eq_abs, heᵢ_norm, mul_one] at htaylor
    have hdiff : finiteDiffJacobian F x eps eᵢ - fderiv ℝ F x eᵢ =
        eps⁻¹ • (F (x + eps • eᵢ) - F x - fderiv ℝ F x (eps • eᵢ)) := by
      dsimp only [eᵢ]
      rw [finiteDiffJacobian_single, map_smul]
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ heps, one_smul]
    have habs_pos : 0 < |eps| := abs_pos.mpr heps
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv]
    exact (mul_le_mul_of_nonneg_left htaylor (inv_nonneg.mpr habs_pos.le)).trans_eq
      (by field_simp [habs_pos.ne'])
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hcs_sq : (∑ i : Fin n, |v i|) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
    have hnorm_sq : ∑ i : Fin n, |v i| ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]
    simpa only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, one_mul, hnorm_sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)
  have hcs : ∑ i : Fin n, |v i| ≤ Real.sqrt n * ‖v‖ := by
    have hrhs : (Real.sqrt n * ‖v‖) ^ 2 = (n : ℝ) * ‖v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).mp
      (hrhs ▸ hcs_sq)
  calc
    ‖(finiteDiffJacobian F x eps - fderiv ℝ F x) v‖
        ≤ ∑ i : Fin n, |v i| * ‖finiteDiffJacobian F x eps (EuclideanSpace.single i (1 : ℝ)) -
            fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))‖ :=
          finiteDiffJacobian_sub_norm_apply_le F x eps (fderiv ℝ F x) v
    _ ≤ ∑ i : Fin n, |v i| * ((L / 2) * |eps|) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcol i) (abs_nonneg _)
    _ = ((L / 2) * |eps|) * ∑ i : Fin n, |v i| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ ((L / 2) * |eps|) * (Real.sqrt n * ‖v‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((Real.sqrt n / 2) * L * |eps|) * ‖v‖ := by ring

end TaylorDescentAndFiniteDiff

end Papers.arxiv_2103_05829

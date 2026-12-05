module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

import TauCeti.Analysis.Matrix.EuclideanLin
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky

/-!
# Core Definitions for Regularized Semi-Discrete OT and Stochastic Gauss-Newton

Core mathematical definitions and basic identities for *A stochastic Gauss-Newton algorithm for
regularized semi-discrete optimal transport* (`arXiv:2107.05291`):

1. Canonical subspace `vJOrth J = ⟨v_J⟩ᗮ`, orthogonal projection `projJ J = I_J - v_J v_Jᵀ`,
   and Rayleigh spectral extrema `orthLambdaMin`, `eigMin`, `eigMax`.
2. Primal regularized optimal transport cost `primalOTCost` via `TauCeti.entropicTransportCost`,
   Gibbs weights `gibbsWeight` (`π(x, v)`), semi-dual integrand `hEps`, objective `HEps`,
   gradients `gradhEps`/`gradHEps`, Hessians `hesshEps`/`hessHEps`, gradient covariance
   `gradCov` (`G_ε`), preconditioned operator `gammaMatrix` (`Γ_ε`), whitened objective
   `hTilde`, and Lyapunov function `lyapPhi`.
3. General preconditioned stochastic recursion `precondSeq`, regularized stochastic Gauss-Newton
   (SGN) trajectory `(sgnV, sgnS, sgnSBar, sgnW)`, deterministic regularization matrix
   `sgnRegMatrix` (`R_n`), and stochastic Newton (SN) matrices `snS`, `snH`.

## Main declarations

* `Papers.arxiv_2107_05291.vJ`, `vJOrth`, `projJ`, `orthLambdaMin`, `eigMin`, `eigMax`.
* `Papers.arxiv_2107_05291.targetMeasure`, `primalOTCost`, `gibbsWeight`, `hEps`, `HEps`,
  `gradhEps`, `hesshEps`, `gradHEps`, `hessHEps`, `gradCov`, `gammaMatrix`, `hTilde`, `lyapPhi`.
* `Papers.arxiv_2107_05291.sgnEll`, `sgnZ`, `sgnRegTerm`, `sgnRegMatrix`, `precondNext`,
  `precondSeq`, `sgnPair`, `sgnV`, `sgnS`, `sgnSBar`, `sgnW`, `snS`, `snH`.

## Source correspondence

* Section 2.1 (``, ``, ``, ``):
  `targetMeasure`, `primalOTCost`, `hEps`, `HEps`, `vJ`, `vJOrth`.
* Section 2.2 (``, ``, ``):
  `projJ`, `precondNext`, `precondSeq`, `sgnW`, `snS`.
* Section 2.3 (``): `sgnEll`, `sgnZ`, `sgnRegTerm`, `sgnRegMatrix`, `sgnPair`,
  `sgnV`, `sgnS`.
* Section 3 (``, ``), Section 4 (``,
  ``, ``), Section 6.4 (`H̃_ε`, `Φ`).

## Formalization Notes

None in the definitions themselves; discrepancies in derived statements are proven in
`MatrixRecursions.lean` and `Errata.lean`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2107_05291

/-! ### 1. Canonical Subspace `vJOrth`, Projection `projJ`, and Rayleigh Extrema -/

section SubspaceProjection

variable (J : ℕ)

/-- Unit vector `v_J = J^(-1/2) 1_J` in `EuclideanSpace ℝ (Fin J)`. -/
noncomputable def vJ : EuclideanSpace ℝ (Fin J) :=
  WithLp.toLp 2 fun _ ↦ (Real.sqrt J)⁻¹

/-- Orthogonal complement `⟨v_J⟩ᗮ` of `ℝ ∙ v_J` in `EuclideanSpace ℝ (Fin J)`. -/
noncomputable def vJOrth : Submodule ℝ (EuclideanSpace ℝ (Fin J)) :=
  (Submodule.span ℝ {vJ J})ᗮ

/-- Orthogonal projection matrix `P_J = I_J - v_J v_Jᵀ` onto `⟨v_J⟩ᗮ`. -/
noncomputable def projJ : Matrix (Fin J) (Fin J) ℝ :=
  1 - Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp

theorem vJ_def : vJ J = WithLp.toLp 2 fun _ ↦ (Real.sqrt J)⁻¹ := rfl

theorem vJOrth_def : vJOrth J = (Submodule.span ℝ {vJ J})ᗮ := rfl

theorem projJ_def : projJ J = 1 - Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp := rfl

@[simp]
theorem vJ_ofLp_apply (i : Fin J) : (vJ J).ofLp i = (Real.sqrt J)⁻¹ := rfl

variable {J}

theorem norm_sq_vJ (hJ : 0 < J) : ‖vJ J‖ ^ 2 = 1 := by
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  rw [EuclideanSpace.norm_sq_eq]
  simp [vJ_def, inv_pow, Real.sq_sqrt hJpos.le, mul_inv_cancel₀ hJpos.ne']

theorem norm_vJ (hJ : 0 < J) : ‖vJ J‖ = 1 := by
  have h1 : ‖vJ J‖ ^ 2 = 1 ^ 2 := by simpa using norm_sq_vJ hJ
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1

theorem inner_vJ_self (hJ : 0 < J) : ⟪vJ J, vJ J⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sq_vJ hJ]

theorem inner_vJ_left (v : EuclideanSpace ℝ (Fin J)) :
    ⟪vJ J, v⟫_ℝ = (Real.sqrt J)⁻¹ * ∑ j : Fin J, v.ofLp j := by
  simp only [PiLp.inner_apply, vJ_ofLp_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_mul, mul_comm]

theorem mem_vJOrth_iff_inner (v : EuclideanSpace ℝ (Fin J)) :
    v ∈ vJOrth J ↔ ⟪vJ J, v⟫_ℝ = 0 := by
  rw [vJOrth_def, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]

theorem mem_vJOrth_iff (hJ : 0 < J) (v : EuclideanSpace ℝ (Fin J)) :
    v ∈ vJOrth J ↔ ∑ j : Fin J, v.ofLp j = 0 := by
  have hsqrt : (Real.sqrt J)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hJ))
  rw [mem_vJOrth_iff_inner, inner_vJ_left, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hsqrt, fun h ↦ Or.inr h⟩

theorem projJ_apply (i k : Fin J) :
    projJ J i k = (if i = k then 1 else 0) - (J : ℝ)⁻¹ := by
  rw [projJ_def, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, vJ_ofLp_apply,
    vJ_ofLp_apply, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg J)]

theorem projJ_transpose : (projJ J)ᵀ = projJ J := by
  rw [projJ_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_vecMulVec]

theorem isHermitian_projJ : (projJ J).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, projJ_transpose]

private lemma mulVec_vecMulVec_eq (u w x : Fin J → ℝ) :
    (Matrix.vecMulVec u w).mulVec x = (w ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem projJ_mulVec (v : EuclideanSpace ℝ (Fin J)) :
    (projJ J).toEuclideanLin v = v - ⟪vJ J, v⟫_ℝ • vJ J := by
  ext i
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, projJ_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    WithLp.ofLp_sub, Pi.sub_apply, mulVec_vecMulVec_eq]
  simp only [Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  congr 1
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem projJ_toEuclideanLin_apply (hJ : 0 < J) (v : EuclideanSpace ℝ (Fin J)) :
    (projJ J).toEuclideanLin v = (vJOrth J).starProjection v := by
  have h1 : (projJ J).toEuclideanLin v = v - (ℝ ∙ vJ J).starProjection v := by
    rw [projJ_mulVec, Submodule.starProjection_unit_singleton ℝ (norm_vJ hJ) v]
  rw [h1, vJOrth_def, Submodule.starProjection_orthogonal_val]

theorem posSemidef_projJ (hJ : 0 < J) : (projJ J).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg isHermitian_projJ fun x ↦ ?_
  let v : EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ (projJ J).mulVec x = ⟪v, (vJOrth J).starProjection v⟫_ℝ := by
    rw [← projJ_toEuclideanLin_apply hJ, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.inner_apply]
    simp [v, dotProduct, mul_comm]
  have h2 : ⟪v, (vJOrth J).starProjection v⟫_ℝ =
      ⟪(vJOrth J).starProjection v, (vJOrth J).starProjection v⟫_ℝ := by
    have hperp := (vJOrth J).starProjection_inner_eq_zero v ((vJOrth J).starProjection v)
      ((vJOrth J).starProjection_apply_mem v)
    have hsplit : v = (v - (vJOrth J).starProjection v) + (vJOrth J).starProjection v := by abel
    nth_rw 1 [hsplit]
    rw [inner_add_left, hperp, zero_add]
  rw [h1, h2]
  exact real_inner_self_nonneg

theorem projJ_mul_projJ (hJ : 0 < J) : projJ J * projJ J = projJ J := by
  apply Matrix.toEuclideanLin.injective
  ext v i
  have hcomp : ((projJ J * projJ J).toEuclideanLin v) =
      (projJ J).toEuclideanLin ((projJ J).toEuclideanLin v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, projJ_toEuclideanLin_apply hJ, projJ_toEuclideanLin_apply hJ,
    (vJOrth J).starProjection_eq_self_iff.mpr ((vJOrth J).starProjection_apply_mem v)]

theorem projJ_mul_vJ_vecMulVec (hJ : 0 < J) :
    projJ J * Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp = 0 := by
  have hdot : (vJ J).ofLp ⬝ᵥ (vJ J).ofLp = 1 := by
    simp only [dotProduct, vJ_ofLp_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg J)]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hJ.ne')
  rw [projJ_def, Matrix.sub_mul, Matrix.one_mul, Matrix.vecMulVec_mul_vecMulVec, hdot, one_smul,
    sub_self]

theorem vJ_vecMulVec_mul_projJ (hJ : 0 < J) :
    Matrix.vecMulVec (vJ J).ofLp (vJ J).ofLp * projJ J = 0 := by
  have hdot : (vJ J).ofLp ⬝ᵥ (vJ J).ofLp = 1 := by
    simp only [dotProduct, vJ_ofLp_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg J)]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hJ.ne')
  rw [projJ_def, Matrix.mul_sub, Matrix.mul_one, Matrix.vecMulVec_mul_vecMulVec, hdot, one_smul,
    sub_self]

theorem projJ_mulVec_vJ (hJ : 0 < J) : (projJ J).mulVec (vJ J).ofLp = 0 := by
  have h := congrArg WithLp.ofLp (show (projJ J).toEuclideanLin (vJ J) = 0 by
    rw [projJ_mulVec, inner_vJ_self hJ, one_smul, sub_self])
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h

theorem projJ_mulVec_eq_self_iff (hJ : 0 < J) (v : EuclideanSpace ℝ (Fin J)) :
    (projJ J).toEuclideanLin v = v ↔ v ∈ vJOrth J := by
  rw [projJ_toEuclideanLin_apply hJ, Submodule.starProjection_eq_self_iff]

theorem projJ_mem_vJOrth (hJ : 0 < J) (v : EuclideanSpace ℝ (Fin J)) :
    (projJ J).toEuclideanLin v ∈ vJOrth J := by
  rw [projJ_toEuclideanLin_apply hJ]
  exact Submodule.starProjection_apply_mem _ _

theorem rank_projJ (hJ : 1 ≤ J) : (projJ J).rank = J - 1 := by
  have hJpos : 0 < J := hJ
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hrange : LinearMap.range (projJ J).toEuclideanLin = vJOrth J := by
    ext x
    simp only [LinearMap.mem_range]
    refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ projJ_mem_vJOrth hJpos y,
      fun hx ↦ ⟨x, (projJ_mulVec_eq_self_iff hJpos x).mpr hx⟩⟩
  rw [hrange, vJOrth_def]
  have hdim := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {vJ J})
  have hspan : Module.finrank ℝ (Submodule.span ℝ {vJ J}) = 1 := by
    refine finrank_span_singleton (fun h0 ↦ ?_)
    have hv := norm_vJ hJpos
    rw [h0, norm_zero] at hv
    exact one_ne_zero hv.symm
  rw [hspan, finrank_euclideanSpace_fin] at hdim
  omega

/-- Smallest eigenvalue of a matrix restricted to the subspace `⟨v_J⟩ᗮ`, defined via the
Rayleigh quotient infimum over nonzero vectors in `vJOrth J`. -/
noncomputable def orthLambdaMin {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) : ℝ :=
  sInf ((fun v : EuclideanSpace ℝ (Fin J) ↦ ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2) ''
    {v : EuclideanSpace ℝ (Fin J) | v ∈ vJOrth J ∧ v ≠ 0})

/-- Smallest eigenvalue of a matrix on `EuclideanSpace ℝ (Fin J)` via Rayleigh quotient infimum. -/
noncomputable def eigMin {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) : ℝ :=
  sInf ((fun v : EuclideanSpace ℝ (Fin J) ↦ ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2) ''
    {v : EuclideanSpace ℝ (Fin J) | v ≠ 0})

/-- Largest eigenvalue of a matrix on `EuclideanSpace ℝ (Fin J)` via Rayleigh quotient supremum. -/
noncomputable def eigMax {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) : ℝ :=
  sSup ((fun v : EuclideanSpace ℝ (Fin J) ↦ ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2) ''
    {v : EuclideanSpace ℝ (Fin J) | v ≠ 0})

theorem orthLambdaMin_def {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) :
    orthLambdaMin A = sInf ((fun v : EuclideanSpace ℝ (Fin J) ↦
      ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2) '' {v : EuclideanSpace ℝ (Fin J) | v ∈ vJOrth J ∧
        v ≠ 0}) := rfl

theorem eigMin_def {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) :
    eigMin A = sInf ((fun v : EuclideanSpace ℝ (Fin J) ↦
      ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2) '' {v : EuclideanSpace ℝ (Fin J) | v ≠ 0}) := rfl

theorem eigMax_def {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) :
    eigMax A = sSup ((fun v : EuclideanSpace ℝ (Fin J) ↦
      ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2) '' {v : EuclideanSpace ℝ (Fin J) | v ≠ 0}) := rfl

private lemma rayleigh_abs_le (A : Matrix (Fin J) (Fin J) ℝ)
    {v : EuclideanSpace ℝ (Fin J)} (hv : v ≠ 0) :
    |⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2| ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  rw [abs_div, abs_of_pos hvpos, div_le_iff₀ hvpos]
  calc |⟪v, A.toEuclideanLin v⟫_ℝ|
      ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖) := by
        gcongr
        exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm v
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ ^ 2 := by ring

private lemma bddBelow_rayleigh_image (A : Matrix (Fin J) (Fin J) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin J))) (hS : ∀ v ∈ S, v ≠ 0) :
    BddBelow ((fun v : EuclideanSpace ℝ (Fin J) ↦ ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2) '' S) := by
  refine ⟨-‖A.toEuclideanLin.toContinuousLinearMap‖, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (abs_le.mp (rayleigh_abs_le A (hS v hv))).1

private lemma bddAbove_rayleigh_image (A : Matrix (Fin J) (Fin J) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin J))) (hS : ∀ v ∈ S, v ≠ 0) :
    BddAbove ((fun v : EuclideanSpace ℝ (Fin J) ↦ ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2) '' S) := by
  refine ⟨‖A.toEuclideanLin.toContinuousLinearMap‖, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (abs_le.mp (rayleigh_abs_le A (hS v hv))).2

theorem exists_nonzero_vJOrth (hJ : 2 ≤ J) :
    ∃ v : EuclideanSpace ℝ (Fin J), v ∈ vJOrth J ∧ v ≠ 0 := by
  let i0 : Fin J := ⟨0, by omega⟩
  let i1 : Fin J := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  let v : EuclideanSpace ℝ (Fin J) := EuclideanSpace.single i0 1 - EuclideanSpace.single i1 1
  refine ⟨v, (mem_vJOrth_iff (by omega) v).mpr ?_, ?_⟩
  · simp [v, PiLp.single_apply]
  · intro h0
    have h0i := congrArg (fun x : EuclideanSpace ℝ (Fin J) ↦ x.ofLp i0) h0
    simp [v, hne] at h0i

theorem orthLambdaMin_le_rayleigh (A : Matrix (Fin J) (Fin J) ℝ)
    {v : EuclideanSpace ℝ (Fin J)} (hv : v ∈ vJOrth J) (hv0 : v ≠ 0) :
    orthLambdaMin A ≤ ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2 :=
  csInf_le (bddBelow_rayleigh_image A _ fun _ h ↦ h.2) ⟨v, ⟨hv, hv0⟩, rfl⟩

theorem orthLambdaMin_mul_norm_sq_le (A : Matrix (Fin J) (Fin J) ℝ)
    {v : EuclideanSpace ℝ (Fin J)} (hv : v ∈ vJOrth J) :
    orthLambdaMin A * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  · exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv0))).mp
      (orthLambdaMin_le_rayleigh A hv hv0)

theorem exists_unit_mem_vJOrth_eq_orthLambdaMin (hJ : 2 ≤ J) (A : Matrix (Fin J) (Fin J) ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin J), v ∈ vJOrth J ∧ ‖v‖ = 1 ∧
      ⟪v, A.toEuclideanLin v⟫_ℝ = orthLambdaMin A := by
  let S : Set (EuclideanSpace ℝ (Fin J)) := {v | v ∈ vJOrth J} ∩ Metric.sphere 0 1
  have hSne : S.Nonempty := by
    obtain ⟨w, hw, hw0⟩ := exists_nonzero_vJOrth hJ
    refine ⟨‖w‖⁻¹ • w, (vJOrth J).smul_mem _ hw, ?_⟩
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hScomp : IsCompact S := by
    have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin J) | v ∈ vJOrth J} :=
      Submodule.isClosed_of_finiteDimensional _
    have hsph : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin J)) 1) :=
      isCompact_sphere 0 1
    exact hsph.of_isClosed_subset (hclosed.inter hsph.isClosed) Set.inter_subset_right
  let f : EuclideanSpace ℝ (Fin J) → ℝ := fun v ↦ ⟪v, A.toEuclideanLin v⟫_ℝ
  have hfcont : Continuous f :=
    Continuous.inner continuous_id A.toEuclideanLin.toContinuousLinearMap.continuous
  obtain ⟨v, hvS, hvmin⟩ := hScomp.exists_isMinOn hSne hfcont.continuousOn
  have hv1 : ‖v‖ = 1 := by simpa using hvS.2
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv1
  have hle : orthLambdaMin A ≤ f v := by
    have h1 := orthLambdaMin_le_rayleigh A hvS.1 hv0
    simpa [f, hv1] using h1
  have hge : f v ≤ orthLambdaMin A := by
    refine le_csInf ?_ ?_
    · obtain ⟨w, hw, hw0⟩ := exists_nonzero_vJOrth hJ
      exact ⟨_, ⟨w, ⟨hw, hw0⟩, rfl⟩⟩
    · rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
      let u : EuclideanSpace ℝ (Fin J) := ‖w‖⁻¹ • w
      have huS : u ∈ S := ⟨(vJOrth J).smul_mem _ hw, by
        simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]⟩
      have hfu : f u = ⟪w, A.toEuclideanLin w⟫_ℝ / ‖w‖ ^ 2 := by
        simp [f, u, inner_smul_left, inner_smul_right, div_eq_mul_inv]; ring
      dsimp only
      rw [← hfu]
      exact hvmin huS
  exact ⟨v, hvS.1, hv1, le_antisymm hge hle⟩

theorem le_orthLambdaMin_of_forall_vJOrth (hJ : 2 ≤ J) (A : Matrix (Fin J) (Fin J) ℝ)
    {c : ℝ} (hc : ∀ v ∈ vJOrth J, c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ) :
    c ≤ orthLambdaMin A := by
  obtain ⟨v, hv, hv1, hveq⟩ := exists_unit_mem_vJOrth_eq_orthLambdaMin hJ A
  simpa [hv1, hveq] using hc v hv

theorem orthLambdaMin_pos_iff (hJ : 2 ≤ J) (A : Matrix (Fin J) (Fin J) ℝ) :
    0 < orthLambdaMin A ↔ ∀ v ∈ vJOrth J, v ≠ 0 → 0 < ⟪v, A.toEuclideanLin v⟫_ℝ := by
  constructor
  · intro hpos v hv hv0
    have hle := orthLambdaMin_mul_norm_sq_le A hv
    have hvsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    exact lt_of_lt_of_le (mul_pos hpos hvsq) hle
  · intro hpos
    obtain ⟨v, hv, hv1, hveq⟩ := exists_unit_mem_vJOrth_eq_orthLambdaMin hJ A
    have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv1
    exact hveq ▸ hpos v hv hv0

theorem eigMin_mul_norm_sq_le (A : Matrix (Fin J) (Fin J) ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    eigMin A * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  · exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv0))).mp
      (csInf_le (bddBelow_rayleigh_image A _ fun _ h ↦ h) ⟨v, hv0, rfl⟩)

theorem rayleigh_le_eigMax (A : Matrix (Fin J) (Fin J) ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    ⟪v, A.toEuclideanLin v⟫_ℝ ≤ eigMax A * ‖v‖ ^ 2 := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  · exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv0))).mp
      (le_csSup (bddAbove_rayleigh_image A _ fun _ h ↦ h) ⟨v, hv0, rfl⟩)

theorem exists_unit_eq_eigMin (hJ : 0 < J) (A : Matrix (Fin J) (Fin J) ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin J), ‖v‖ = 1 ∧ ⟪v, A.toEuclideanLin v⟫_ℝ = eigMin A := by
  let S : Set (EuclideanSpace ℝ (Fin J)) := Metric.sphere 0 1
  have hSne : S.Nonempty := by
    let e : EuclideanSpace ℝ (Fin J) := EuclideanSpace.single ⟨0, hJ⟩ 1
    exact ⟨e, by simp [S, e]⟩
  have hScomp : IsCompact S := isCompact_sphere 0 1
  let f : EuclideanSpace ℝ (Fin J) → ℝ := fun v ↦ ⟪v, A.toEuclideanLin v⟫_ℝ
  have hfcont : Continuous f :=
    Continuous.inner continuous_id A.toEuclideanLin.toContinuousLinearMap.continuous
  obtain ⟨v, hvS, hvmin⟩ := hScomp.exists_isMinOn hSne hfcont.continuousOn
  have hv1 : ‖v‖ = 1 := by simpa [S] using hvS
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv1
  have hle : eigMin A ≤ f v := calc
    eigMin A ≤ ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2 :=
      csInf_le (bddBelow_rayleigh_image A _ fun _ h ↦ h) ⟨v, Set.mem_ofPred.mpr hv0, rfl⟩
    _ = f v := by simp [f, hv1]
  have hge : f v ≤ eigMin A := by
    refine le_csInf ⟨_, ⟨v, Set.mem_ofPred.mpr hv0, rfl⟩⟩ ?_
    rintro _ ⟨w, hw0, rfl⟩
    let u : EuclideanSpace ℝ (Fin J) := ‖w‖⁻¹ • w
    have huS : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    have hfu : f u = ⟪w, A.toEuclideanLin w⟫_ℝ / ‖w‖ ^ 2 := by
      simp [f, u, inner_smul_left, inner_smul_right, div_eq_mul_inv]; ring
    dsimp only
    rw [← hfu]
    exact hvmin huS
  exact ⟨v, hv1, le_antisymm hge hle⟩

theorem exists_unit_eq_eigMax (hJ : 0 < J) (A : Matrix (Fin J) (Fin J) ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin J), ‖v‖ = 1 ∧ ⟪v, A.toEuclideanLin v⟫_ℝ = eigMax A := by
  let S : Set (EuclideanSpace ℝ (Fin J)) := Metric.sphere 0 1
  have hSne : S.Nonempty := by
    let e : EuclideanSpace ℝ (Fin J) := EuclideanSpace.single ⟨0, hJ⟩ 1
    exact ⟨e, by simp [S, e]⟩
  have hScomp : IsCompact S := isCompact_sphere 0 1
  let f : EuclideanSpace ℝ (Fin J) → ℝ := fun v ↦ ⟪v, A.toEuclideanLin v⟫_ℝ
  have hfcont : Continuous f :=
    Continuous.inner continuous_id A.toEuclideanLin.toContinuousLinearMap.continuous
  obtain ⟨v, hvS, hvmax⟩ := hScomp.exists_isMaxOn hSne hfcont.continuousOn
  have hv1 : ‖v‖ = 1 := by simpa [S] using hvS
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv1
  have hge : f v ≤ eigMax A := calc
    f v = ⟪v, A.toEuclideanLin v⟫_ℝ / ‖v‖ ^ 2 := by simp [f, hv1]
    _ ≤ eigMax A :=
      le_csSup (bddAbove_rayleigh_image A _ fun _ h ↦ h) ⟨v, Set.mem_ofPred.mpr hv0, rfl⟩
  have hle : eigMax A ≤ f v := by
    refine csSup_le ⟨_, ⟨v, Set.mem_ofPred.mpr hv0, rfl⟩⟩ ?_
    rintro _ ⟨w, hw0, rfl⟩
    let u : EuclideanSpace ℝ (Fin J) := ‖w‖⁻¹ • w
    have huS : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    have hfu : f u = ⟪w, A.toEuclideanLin w⟫_ℝ / ‖w‖ ^ 2 := by
      simp [f, u, inner_smul_left, inner_smul_right, div_eq_mul_inv]; ring
    dsimp only
    rw [← hfu]
    exact hvmax huS
  exact ⟨v, hv1, le_antisymm hge hle⟩

theorem le_eigMin_of_forall (hJ : 0 < J) (A : Matrix (Fin J) (Fin J) ℝ) {c : ℝ}
    (hc : ∀ v : EuclideanSpace ℝ (Fin J), c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ) :
    c ≤ eigMin A := by
  obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMin hJ A
  simpa [hv1, hveq] using hc v

theorem eigMax_le_of_forall (hJ : 0 < J) (A : Matrix (Fin J) (Fin J) ℝ) {c : ℝ}
    (hc : ∀ v : EuclideanSpace ℝ (Fin J), ⟪v, A.toEuclideanLin v⟫_ℝ ≤ c * ‖v‖ ^ 2) :
    eigMax A ≤ c := by
  obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMax hJ A
  simpa [hv1, hveq] using hc v

private lemma posDef_quad_pos {A : Matrix (Fin J) (Fin J) ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ (Fin J)} (hv1 : ‖v‖ = 1) :
    0 < ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have hv0 : v.ofLp ≠ 0 := fun h ↦ by
    have : v = 0 := by ext i; exact congrFun h i
    simp [this] at hv1
  have hdot := hA.re_dotProduct_pos hv0
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
    using hdot

theorem eigMin_pos_inv_eigMax (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ} (hA : A.PosDef) :
    eigMax A⁻¹ = (eigMin A)⁻¹ := by
  have hmin_pos : 0 < eigMin A := by
    obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMin hJ A
    exact hveq ▸ posDef_quad_pos hA hv1
  have hle : eigMax A⁻¹ ≤ (eigMin A)⁻¹ := by
    refine eigMax_le_of_forall hJ A⁻¹ fun v ↦ ?_
    let w : EuclideanSpace ℝ (Fin J) := A⁻¹.toEuclideanLin v
    have hvw : A.toEuclideanLin w = v := by
      have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
      ext i
      have hvec : (A * A⁻¹).toEuclideanLin v = v := by simp [hmul]
      simpa [w, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using congrArg (·.ofLp i) hvec
    have hmin_w : eigMin A * ‖w‖ ^ 2 ≤ ⟪w, A.toEuclideanLin w⟫_ℝ := eigMin_mul_norm_sq_le A w
    have hnorm : eigMin A * ‖w‖ ≤ ‖v‖ := by
      by_cases hw0 : ‖w‖ = 0
      · simp [hw0, norm_nonneg]
      · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        have hmul_le : (eigMin A * ‖w‖) * ‖w‖ ≤ ‖v‖ * ‖w‖ := by
          calc (eigMin A * ‖w‖) * ‖w‖ = eigMin A * ‖w‖ ^ 2 := by ring
            _ ≤ ⟪w, A.toEuclideanLin w⟫_ℝ := hmin_w
            _ = ⟪v, w⟫_ℝ := by rw [hvw, real_inner_comm]
            _ ≤ ‖v‖ * ‖w‖ := le_trans (le_abs_self _) (abs_real_inner_le_norm v w)
        exact le_of_mul_le_mul_right hmul_le hwpos
    have hw_le : ‖w‖ ≤ (eigMin A)⁻¹ * ‖v‖ := by
      refine le_of_mul_le_mul_left ?_ hmin_pos
      calc eigMin A * ‖w‖ ≤ ‖v‖ := hnorm
        _ = eigMin A * ((eigMin A)⁻¹ * ‖v‖) := by field_simp [hmin_pos.ne']
    calc ⟪v, A⁻¹.toEuclideanLin v⟫_ℝ ≤ ‖v‖ * ‖w‖ := le_trans (le_abs_self _)
          (abs_real_inner_le_norm v (A⁻¹.toEuclideanLin v))
      _ ≤ ‖v‖ * ((eigMin A)⁻¹ * ‖v‖) := by gcongr
      _ = (eigMin A)⁻¹ * ‖v‖ ^ 2 := by ring
  have hge : (eigMin A)⁻¹ ≤ eigMax A⁻¹ := by
    obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMin hJ A
    let u : EuclideanSpace ℝ (Fin J) := (CFC.sqrt A).toEuclideanLin v
    have hsqrt : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    have hsqrt_pd : (CFC.sqrt A).PosDef := Matrix.PosDef.posDef_cfc_sqrt hA
    have hsym : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hsqrt_pd.isHermitian.eq]
    have hu_norm : ‖u‖ ^ 2 = eigMin A := by
      have h1 : ‖u‖ ^ 2 =
          ⟪(CFC.sqrt A).toEuclideanLin v, (1 : Matrix (Fin J) (Fin J) ℝ).toEuclideanLin
            ((CFC.sqrt A).toEuclideanLin v)⟫_ℝ := by
        simp [u]
      rw [h1, Matrix.inner_toEuclideanLin_toEuclideanLin]
      have hconj : (CFC.sqrt A)ᴴ * 1 * CFC.sqrt A = A := by
        rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hsym, hsqrt]
      rw [hconj, hveq]
    have hquad_u : ⟪u, A⁻¹.toEuclideanLin u⟫_ℝ = 1 := by
      have hconj : (CFC.sqrt A)ᴴ * A⁻¹ * CFC.sqrt A = 1 := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsym, Matrix.mul_assoc,
          Matrix.PosDef.inv_mul_cfc_sqrt hA, Matrix.PosDef.cfc_sqrt_mul_inv_cfc_sqrt hA]
      rw [show u = (CFC.sqrt A).toEuclideanLin v from rfl,
        Matrix.inner_toEuclideanLin_toEuclideanLin, hconj]
      simp [hv1]
    have hup : ⟪u, A⁻¹.toEuclideanLin u⟫_ℝ ≤ eigMax A⁻¹ * ‖u‖ ^ 2 := rayleigh_le_eigMax A⁻¹ u
    rw [hquad_u, hu_norm, mul_comm] at hup
    exact (inv_le_iff_one_le_mul₀' hmin_pos).mpr hup
  exact le_antisymm hle hge

theorem eigMin_pos_inv_eigMax' (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ} (hA : A.PosDef) :
    eigMin A⁻¹ = (eigMax A)⁻¹ := by
  have hmax_pos : 0 < eigMax A := by
    obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMax hJ A
    exact hveq ▸ posDef_quad_pos hA hv1
  have hinv : A⁻¹⁻¹ = A := Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have h := eigMin_pos_inv_eigMax hJ hA.inv
  rw [hinv] at h
  have hmul : eigMin A⁻¹ * eigMax A = 1 := by
    have hne : eigMin A⁻¹ ≠ 0 := fun h0 ↦ by rw [h0, _root_.inv_zero] at h; exact hmax_pos.ne' h
    rw [h, mul_inv_cancel₀ hne]
  exact eq_inv_of_mul_eq_one_left hmul

end SubspaceProjection

/-! ### 2. Primal OT, Gibbs Weights, Semi-Dual Objective, and Gradients/Hessians -/

section EntropicOT

/-- Discrete target probability measure `∑ j, ν j • δ_j` on `Fin J`. -/
noncomputable def targetMeasure {J : ℕ} (ν : Fin J → ℝ) : Measure (Fin J) :=
  ∑ j : Fin J, ENNReal.ofReal (ν j) • Measure.dirac j

theorem targetMeasure_def {J : ℕ} (ν : Fin J → ℝ) :
    targetMeasure ν = ∑ j : Fin J, ENNReal.ofReal (ν j) • Measure.dirac j := rfl

theorem isProbabilityMeasure_targetMeasure {J : ℕ} {ν : Fin J → ℝ}
    (hν_nonneg : ∀ j, 0 ≤ ν j) (hν_sum : ∑ j, ν j = 1) :
    IsProbabilityMeasure (targetMeasure ν) := by
  refine ⟨?_⟩
  rw [targetMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hν_nonneg j), hν_sum, ENNReal.ofReal_one]

/-- Paper's entropically regularized primal OT cost `W_ε(μ, ν) = entropicTransportCost - ε`,
accounting for the paper's `KL(π | ξ) = ∫ (log(dπ/dξ) - 1) dπ` convention. -/
noncomputable def primalOTCost {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) : ℝ :=
  (TauCeti.entropicTransportCost (fun z : X × Fin J ↦ ENNReal.ofReal (c z.1 z.2))
    ε.toNNReal μ (targetMeasure ν)).toReal - ε

theorem primalOTCost_def {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) :
    primalOTCost c ε μ ν =
      (TauCeti.entropicTransportCost (fun z : X × Fin J ↦ ENNReal.ofReal (c z.1 z.2))
        ε.toNNReal μ (targetMeasure ν)).toReal - ε := rfl

/-- Gibbs weight vector `π(x, v) ∈ ℝ^J` in the semi-dual regularized OT problem. -/
noncomputable def gibbsWeight {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (v : EuclideanSpace ℝ (Fin J)) : EuclideanSpace ℝ (Fin J) :=
  WithLp.toLp 2 fun j ↦
    ν j * Real.exp ((v.ofLp j - c x j) / ε) /
      ∑ k : Fin J, ν k * Real.exp ((v.ofLp k - c x k) / ε)

theorem gibbsWeight_apply {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (v : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    (gibbsWeight c ε ν x v).ofLp j =
      ν j * Real.exp ((v.ofLp j - c x j) / ε) /
        ∑ k : Fin J, ν k * Real.exp ((v.ofLp k - c x k) / ε) := rfl

theorem gibbsWeight_eq_softmax {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X) (v : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    (gibbsWeight c ε ν x v).ofLp j =
      Finset.univ.softmax (fun k ↦ (v.ofLp k - c x k) / ε + Real.log (ν k)) j := by
  simp only [gibbsWeight_apply, Finset.softmax_apply, Real.exp_add, Real.exp_log (hν _), mul_comm]

theorem gibbsWeight_pos {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ) (hJ : 0 < J)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X) (v : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    0 < (gibbsWeight c ε ν x v).ofLp j := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  rw [gibbsWeight_eq_softmax c ε hν]
  exact Finset.softmax_pos Finset.univ_nonempty _ j

theorem gibbsWeight_sum_eq_one {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ) (hJ : 0 < J)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X) (v : EuclideanSpace ℝ (Fin J)) :
    ∑ j : Fin J, (gibbsWeight c ε ν x v).ofLp j = 1 := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  simp_rw [gibbsWeight_eq_softmax c ε hν]
  exact Finset.sum_softmax Finset.univ_nonempty _

theorem gibbsWeight_le_one {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X) (v : EuclideanSpace ℝ (Fin J)) (j : Fin J) :
    (gibbsWeight c ε ν x v).ofLp j ≤ 1 := by
  rw [gibbsWeight_eq_softmax c ε hν]
  exact Finset.softmax_le_one _ (Finset.mem_univ j)

/-- Semi-dual integrand `h_ε(x, v) = ε + ε log(∑ ν_j exp((v_j - c(x, j))/ε)) - ∑ v_j ν_j`. -/
noncomputable def hEps {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (v : EuclideanSpace ℝ (Fin J)) : ℝ :=
  ε + ε * Real.log (∑ j : Fin J, ν j * Real.exp ((v.ofLp j - c x j) / ε)) -
    ∑ j : Fin J, v.ofLp j * ν j

theorem hEps_def {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (v : EuclideanSpace ℝ (Fin J)) :
    hEps c ε ν x v =
      ε + ε * Real.log (∑ j : Fin J, ν j * Real.exp ((v.ofLp j - c x j) / ε)) -
        ∑ j : Fin J, v.ofLp j * ν j := rfl

theorem hEps_eq_logSumExp {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (x : X) (v : EuclideanSpace ℝ (Fin J)) :
    hEps c ε ν x v =
      ε + ε * Finset.univ.logSumExp (fun j ↦ (v.ofLp j - c x j) / ε + Real.log (ν j)) -
        ∑ j : Fin J, v.ofLp j * ν j := by
  simp only [hEps_def, Finset.logSumExp_def, Real.exp_add, Real.exp_log (hν _), mul_comm]

theorem hEps_shift {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) (t : ℝ) :
    hEps c ε ν x (v + WithLp.toLp 2 fun _ ↦ t) = hEps c ε ν x v := by
  have hJ : 0 < J := by
    by_contra h0
    have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
    simp at hν_sum
  have hsum_pos : 0 < ∑ j : Fin J, ν j * Real.exp ((v.ofLp j - c x j) / ε) :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hν j) (Real.exp_pos _)) ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  have hfac : (∑ j : Fin J, ν j * Real.exp ((v.ofLp j + t - c x j) / ε)) =
      Real.exp (t / ε) * ∑ j : Fin J, ν j * Real.exp ((v.ofLp j - c x j) / ε) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (v.ofLp j + t - c x j) / ε = (v.ofLp j - c x j) / ε + t / ε by ring, Real.exp_add]
    ring
  have hlinear : ∑ j : Fin J, (v.ofLp j + t) * ν j = ∑ j : Fin J, v.ofLp j * ν j + t := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hν_sum, mul_one]
  simp only [hEps_def, WithLp.ofLp_add, Pi.add_apply]
  rw [hfac, Real.log_mul (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp, hlinear, mul_add,
    mul_div_cancel₀ _ hε.ne']
  ring

/-- Population semi-dual objective function `H_ε(v) = ∫ h_ε(x, v) dμ(x)`. -/
noncomputable def HEps {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) : ℝ :=
  ∫ x, hEps c ε ν x v ∂μ

theorem HEps_def {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    HEps c ε μ ν v = ∫ x, hEps c ε ν x v ∂μ := rfl

/-- Gradient `∇_v h_ε(x, v) = π(x, v) - ν` of `h_ε` with respect to `v`. -/
noncomputable def gradhEps {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (v : EuclideanSpace ℝ (Fin J)) : EuclideanSpace ℝ (Fin J) :=
  gibbsWeight c ε ν x v - WithLp.toLp 2 ν

theorem gradhEps_def {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (v : EuclideanSpace ℝ (Fin J)) :
    gradhEps c ε ν x v = gibbsWeight c ε ν x v - WithLp.toLp 2 ν := rfl

theorem gradhEps_mem_vJOrth {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ) (hJ : 0 < J)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) : gradhEps c ε ν x v ∈ vJOrth J := by
  rw [mem_vJOrth_iff hJ, gradhEps_def]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, Finset.sum_sub_distrib,
    gibbsWeight_sum_eq_one c ε hJ hν x v, hν_sum, sub_self]

/-- Hessian `∇²_v h_ε(x, v) = ε⁻¹ (diag(π(x, v)) - π(x, v) π(x, v)ᵀ)`. -/
noncomputable def hesshEps {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (v : EuclideanSpace ℝ (Fin J)) : Matrix (Fin J) (Fin J) ℝ :=
  ε⁻¹ • (Matrix.diagonal (gibbsWeight c ε ν x v).ofLp -
    Matrix.vecMulVec (gibbsWeight c ε ν x v).ofLp (gibbsWeight c ε ν x v).ofLp)

theorem hesshEps_def {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (v : EuclideanSpace ℝ (Fin J)) :
    hesshEps c ε ν x v =
      ε⁻¹ • (Matrix.diagonal (gibbsWeight c ε ν x v).ofLp -
        Matrix.vecMulVec (gibbsWeight c ε ν x v).ofLp (gibbsWeight c ε ν x v).ofLp) := rfl

/-- Gradient `∇ H_ε(v) = ∫ (π(x, v) - ν) dμ(x)`. -/
noncomputable def gradHEps {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    EuclideanSpace ℝ (Fin J) :=
  ∫ x, gradhEps c ε ν x v ∂μ

theorem gradHEps_def {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    gradHEps c ε μ ν v = ∫ x, gradhEps c ε ν x v ∂μ := rfl

/-- Hessian `∇² H_ε(v) = ∫ ∇²_v h_ε(x, v) dμ(x)`, defined entrywise independently of matrix norm.
-/
noncomputable def hessHEps {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun i j ↦ ∫ x, hesshEps c ε ν x v i j ∂μ

theorem hessHEps_apply {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) (i j : Fin J) :
    hessHEps c ε μ ν v i j = ∫ x, hesshEps c ε ν x v i j ∂μ := rfl

/-- Gradient covariance matrix `G_ε(v) = E[∇_v h_ε(X, v) ∇_v h_ε(X, v)ᵀ]`, defined entrywise. -/
noncomputable def gradCov {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) :
    Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun i j ↦ ∫ x, (gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j ∂μ

theorem gradCov_apply {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (v : EuclideanSpace ℝ (Fin J)) (i j : Fin J) :
    gradCov c ε μ ν v i j =
      ∫ x, (gradhEps c ε ν x v).ofLp i * (gradhEps c ε ν x v).ofLp j ∂μ := rfl

/-- Preconditioned Hessian `Γ(G, H) = G⁻^{1/2} H G⁻^{1/2}`. -/
noncomputable def gammaMatrix {J : ℕ} (G H : Matrix (Fin J) (Fin J) ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  CFC.sqrt G.covariancePseudoInverse * H * CFC.sqrt G.covariancePseudoInverse

theorem gammaMatrix_def {J : ℕ} (G H : Matrix (Fin J) (Fin J) ℝ) :
    gammaMatrix G H =
      CFC.sqrt G.covariancePseudoInverse * H * CFC.sqrt G.covariancePseudoInverse := rfl

/-- Whitened objective `H̃_ε(u) = H_ε(G_*⁻^{1/2} u) - H_ε(v^*)`. -/
noncomputable def hTilde {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) : ℝ :=
  HEps c ε μ ν ((CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin u) -
    HEps c ε μ ν vStar

theorem hTilde_def {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    hTilde c ε μ ν vStar u =
      HEps c ε μ ν ((CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse).toEuclideanLin u) -
        HEps c ε μ ν vStar := rfl

/-- Lyapunov function `Φ(u) = f(u) exp(f(u))`. -/
noncomputable def lyapPhi {E : Type*} (f : E → ℝ) (u : E) : ℝ :=
  f u * Real.exp (f u)

theorem lyapPhi_def {E : Type*} (f : E → ℝ) (u : E) :
    lyapPhi f u = f u * Real.exp (f u) := rfl

end EntropicOT

/-! ### 3. Preconditioned, SGN, and Stochastic Newton Recursions -/

section Algorithms

/-- Cyclic coordinate index `ℓ_k = 1 + (k - 1) mod J` in `Fin J` (`0`-indexed). -/
def sgnEll (J k : ℕ) (hJ : 0 < J) : Fin J :=
  ⟨(k - 1) % J, Nat.mod_lt _ hJ⟩

/-- Deterministic basis vector `Z_k = √(ν_{ℓ_k}) e_{ℓ_k}` in `EuclideanSpace ℝ (Fin J)`. -/
noncomputable def sgnZ (J : ℕ) (ν : Fin J → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin J) :=
  if hJ : 0 < J then Real.sqrt (ν (sgnEll J k hJ)) • EuclideanSpace.single (sgnEll J k hJ) 1
  else 0

/-- Rank-one regularization matrix term `γ (1 + ⌊k/J⌋)^(-β) Z_k Z_kᵀ`. -/
noncomputable def sgnRegTerm (J : ℕ) (ν : Fin J → ℝ) (γ β : ℝ) (k : ℕ) :
    Matrix (Fin J) (Fin J) ℝ :=
  (γ * (1 + ((k / J : ℕ) : ℝ)) ^ (-β)) • Matrix.vecMulVec (sgnZ J ν k).ofLp (sgnZ J ν k).ofLp

/-- Cumulative deterministic regularization matrix `R_n = ∑_{k=1}^n sgnRegTerm k`. -/
noncomputable def sgnRegMatrix (J : ℕ) (ν : Fin J → ℝ) (γ β : ℝ) (n : ℕ) :
    Matrix (Fin J) (Fin J) ℝ :=
  ∑ k ∈ Finset.Icc 1 n, sgnRegTerm J ν γ β k

/-- Single step of the projected preconditioned stochastic algorithm `\eqref{eq:SNgen}`. -/
noncomputable def precondNext {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (V : EuclideanSpace ℝ (Fin J)) (α : ℝ)
    (S : Matrix (Fin J) (Fin J) ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin J) :=
  (projJ J).toEuclideanLin (V - ((n : ℝ) ^ α) • S⁻¹.toEuclideanLin (gradhEps c ε ν x V))

/-- General preconditioned stochastic sequence `(V̂_n)` for given matrices `(S_n)`. -/
noncomputable def precondSeq {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ)
    (Sseq : ℕ → Ω → Matrix (Fin J) (Fin J) ℝ) : ℕ → Ω → EuclideanSpace ℝ (Fin J)
  | 0, ω => V₀ ω
  | n + 1, ω => precondNext c ε ν (Xseq (n + 1) ω) (precondSeq c ε ν Xseq V₀ α Sseq n ω) α
      (Sseq n ω) n

/-- Joint state `(V̂_n, S_n)` of the Stochastic Gauss-Newton (SGN) algorithm. -/
noncomputable def sgnPair {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin J) × Matrix (Fin J) (Fin J) ℝ
  | 0, ω => (V₀ ω, 1)
  | n + 1, ω =>
      let prev := sgnPair c ε ν Xseq V₀ α γ β n ω
      let g := gradhEps c ε ν (Xseq (n + 1) ω) prev.1
      (precondNext c ε ν (Xseq (n + 1) ω) prev.1 α prev.2 n,
        prev.2 + Matrix.vecMulVec g.ofLp g.ofLp + sgnRegTerm J ν γ β (n + 1))

/-- SGN dual potential iterate `V̂_n`. -/
noncomputable def sgnV {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin J) :=
  (sgnPair c ε ν Xseq V₀ α γ β n ω).1

/-- SGN unnormalized preconditioning matrix `S_n`. -/
noncomputable def sgnS {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ :=
  (sgnPair c ε ν Xseq V₀ α γ β n ω).2

/-- Normalized SGN matrix `S̄_n = n⁻¹ S_n`. -/
noncomputable def sgnSBar {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ :=
  (n : ℝ)⁻¹ • sgnS c ε ν Xseq V₀ α γ β n ω

/-- Running recursive estimator `Ŵ_n = -n⁻¹ ∑_{k=1}^n h_ε(X_k, V̂_{k-1})` of `W_ε(μ, ν)`. -/
noncomputable def sgnW {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  -((n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, hEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω))

/-- Stochastic Newton (SN) matrix `𝕊_n = I_J + ∑_{k=1}^n ∇²_v h_ε(X_k, V_{k-1})`. -/
noncomputable def snS {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V : ℕ → Ω → EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ :=
  1 + ∑ k ∈ Finset.Icc 1 n, hesshEps c ε ν (Xseq k ω) (V (k - 1) ω)

/-- Projected Stochastic Newton matrix `ℍ_n = P_J + ∑_{k=1}^n ∇²_v h_ε(X_k, V_{k-1})`. -/
noncomputable def snH {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V : ℕ → Ω → EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ :=
  projJ J + ∑ k ∈ Finset.Icc 1 n, hesshEps c ε ν (Xseq k ω) (V (k - 1) ω)

theorem sgnEll_def (J k : ℕ) (hJ : 0 < J) :
    sgnEll J k hJ = ⟨(k - 1) % J, Nat.mod_lt _ hJ⟩ := rfl

theorem sgnZ_def (J : ℕ) (ν : Fin J → ℝ) (k : ℕ) :
    sgnZ J ν k = if hJ : 0 < J then
      Real.sqrt (ν (sgnEll J k hJ)) • EuclideanSpace.single (sgnEll J k hJ) 1 else 0 := rfl

theorem sgnRegTerm_def (J : ℕ) (ν : Fin J → ℝ) (γ β : ℝ) (k : ℕ) :
    sgnRegTerm J ν γ β k = (γ * (1 + ((k / J : ℕ) : ℝ)) ^ (-β)) •
      Matrix.vecMulVec (sgnZ J ν k).ofLp (sgnZ J ν k).ofLp := rfl

theorem sgnRegMatrix_def (J : ℕ) (ν : Fin J → ℝ) (γ β : ℝ) (n : ℕ) :
    sgnRegMatrix J ν γ β n = ∑ k ∈ Finset.Icc 1 n, sgnRegTerm J ν γ β k := rfl

theorem precondNext_def {X : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (x : X) (V : EuclideanSpace ℝ (Fin J)) (α : ℝ)
    (S : Matrix (Fin J) (Fin J) ℝ) (n : ℕ) :
    precondNext c ε ν x V α S n =
      (projJ J).toEuclideanLin (V - ((n : ℝ) ^ α) • S⁻¹.toEuclideanLin (gradhEps c ε ν x V)) :=
  rfl

@[simp]
theorem precondSeq_zero {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ)
    (Sseq : ℕ → Ω → Matrix (Fin J) (Fin J) ℝ) (ω : Ω) :
    precondSeq c ε ν Xseq V₀ α Sseq 0 ω = V₀ ω := rfl

theorem precondSeq_succ {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ)
    (Sseq : ℕ → Ω → Matrix (Fin J) (Fin J) ℝ) (n : ℕ) (ω : Ω) :
    precondSeq c ε ν Xseq V₀ α Sseq (n + 1) ω =
      precondNext c ε ν (Xseq (n + 1) ω) (precondSeq c ε ν Xseq V₀ α Sseq n ω) α
        (Sseq n ω) n := rfl

theorem snS_def {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V : ℕ → Ω → EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) :
    snS c ε ν Xseq V n ω =
      1 + ∑ k ∈ Finset.Icc 1 n, hesshEps c ε ν (Xseq k ω) (V (k - 1) ω) := rfl

theorem snH_def {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V : ℕ → Ω → EuclideanSpace ℝ (Fin J))
    (n : ℕ) (ω : Ω) :
    snH c ε ν Xseq V n ω =
      projJ J + ∑ k ∈ Finset.Icc 1 n, hesshEps c ε ν (Xseq k ω) (V (k - 1) ω) := rfl

@[simp]
theorem sgnV_zero {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ) (ω : Ω) :
    sgnV c ε ν Xseq V₀ α γ β 0 ω = V₀ ω := rfl

@[simp]
theorem sgnS_zero {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ) (ω : Ω) :
    sgnS c ε ν Xseq V₀ α γ β 0 ω = 1 := rfl

theorem sgnV_succ {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) :
    sgnV c ε ν Xseq V₀ α γ β (n + 1) ω =
      precondNext c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω) α
        (sgnS c ε ν Xseq V₀ α γ β n ω) n := rfl

theorem sgnS_succ {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) :
    sgnS c ε ν Xseq V₀ α γ β (n + 1) ω =
      sgnS c ε ν Xseq V₀ α γ β n ω +
        Matrix.vecMulVec (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp
          (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)).ofLp +
        sgnRegTerm J ν γ β (n + 1) := rfl

theorem sgnSBar_def {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) :
    sgnSBar c ε ν Xseq V₀ α γ β n ω = (n : ℝ)⁻¹ • sgnS c ε ν Xseq V₀ α γ β n ω := rfl

theorem sgnW_def {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) :
    sgnW c ε ν Xseq V₀ α γ β n ω =
      -((n : ℝ)⁻¹ *
        ∑ k ∈ Finset.Icc 1 n, hEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)) := rfl

theorem sgnS_eq_one_add_sum {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (n : ℕ) (ω : Ω) :
    sgnS c ε ν Xseq V₀ α γ β n ω =
      1 + (∑ k ∈ Finset.Icc 1 n,
        Matrix.vecMulVec (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
          (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp) +
        sgnRegMatrix J ν γ β n := by
  induction n with
  | zero => simp [sgnRegMatrix]
  | succ n ih =>
    have hIcc : ∀ f : ℕ → Matrix (Fin J) (Fin J) ℝ,
        ∑ k ∈ Finset.Icc 1 (n + 1), f k = (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) :=
      fun f ↦ Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega) f
    rw [sgnS_succ, ih, hIcc]
    simp only [sgnRegMatrix]
    rw [hIcc]
    simp only [Nat.add_sub_cancel]
    abel

theorem sgnV_mem_vJOrth {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hV0 : ∀ ω, V₀ ω ∈ vJOrth J) (n : ℕ) (ω : Ω) :
    sgnV c ε ν Xseq V₀ α γ β n ω ∈ vJOrth J := by
  cases n with
  | zero => simpa using hV0 ω
  | succ n => exact projJ_mem_vJOrth hJ _

theorem sgnRegTerm_posSemidef (J : ℕ) {ν : Fin J → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) (k : ℕ) :
    (sgnRegTerm J ν γ β k).PosSemidef := by
  rw [sgnRegTerm]
  refine (Matrix.posSemidef_vecMulVec_self_star _).smul ?_
  exact mul_nonneg hγ (Real.rpow_nonneg (by positivity) (-β))

theorem sgnRegMatrix_posSemidef (J : ℕ) {ν : Fin J → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) (n : ℕ) :
    (sgnRegMatrix J ν γ β n).PosSemidef := by
  rw [sgnRegMatrix]
  induction n with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    exact ih.add (sgnRegTerm_posSemidef J hγ β (n + 1))

theorem sgnS_posDef {X Ω : Type*} {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) (n : ℕ) (ω : Ω) :
    (sgnS c ε ν Xseq V₀ α γ β n ω).PosDef := by
  rw [sgnS_eq_one_add_sum]
  refine Matrix.PosDef.add_posSemidef ?_ (sgnRegMatrix_posSemidef J hγ β n)
  refine Matrix.PosDef.one.add_posSemidef ?_
  induction n with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    exact ih.add (Matrix.posSemidef_vecMulVec_self_star _)

theorem sgnV_succ_eq_sub_projJ {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ)
    (hV0 : ∀ ω, V₀ ω ∈ vJOrth J) (n : ℕ) (ω : Ω) :
    sgnV c ε ν Xseq V₀ α γ β (n + 1) ω =
      sgnV c ε ν Xseq V₀ α γ β n ω - ((n : ℝ) ^ α) •
        (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J).toEuclideanLin
          (gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)) := by
  rw [sgnV_succ, precondNext]
  set Vn := sgnV c ε ν Xseq V₀ α γ β n ω
  set Sn := sgnS c ε ν Xseq V₀ α γ β n ω
  set g := gradhEps c ε ν (Xseq (n + 1) ω) Vn
  have hVn_mem : Vn ∈ vJOrth J := sgnV_mem_vJOrth hJ c ε ν Xseq V₀ α γ β hV0 n ω
  have hg_mem : g ∈ vJOrth J := gradhEps_mem_vJOrth c ε hJ hν hν_sum _ _
  have hPVn : (projJ J).toEuclideanLin Vn = Vn := (projJ_mulVec_eq_self_iff hJ Vn).mpr hVn_mem
  have hPg : (projJ J).toEuclideanLin g = g := (projJ_mulVec_eq_self_iff hJ g).mpr hg_mem
  rw [map_sub, map_smul, hPVn]
  congr 2
  calc (projJ J).toEuclideanLin (Sn⁻¹.toEuclideanLin g)
      = (projJ J).toEuclideanLin (Sn⁻¹.toEuclideanLin ((projJ J).toEuclideanLin g)) := by
        rw [hPg]
    _ = (projJ J * Sn⁻¹ * projJ J).toEuclideanLin g := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

end Algorithms

end Papers.arxiv_2107_05291

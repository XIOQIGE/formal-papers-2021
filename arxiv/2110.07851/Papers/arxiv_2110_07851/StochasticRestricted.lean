module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew David Pearce, Armin Hatefi,
   "Multiple Observers Ranked Set Samples for Shrinkage Estimators", arXiv:2110.07851 (v1),
   https://arxiv.org/abs/2110.07851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07851.CovarianceMoments
public import Papers.arxiv_2110_07851.MultiObserverRSS
public import Papers.arxiv_2110_07851.LinearShrinkage
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Probability.Independence.Basic

/-!
# Stochastic Restricted Shrinkage Estimators and Moments

Formalizes stochastic restricted regression estimators and their finite-sample moment laws from
Pearce and Hatefi (*Multiple Observers Ranked Set Samples for Shrinkage Estimators*,
`arXiv:2110.07851v1`, Subsections 3.1, 4.1, and Appendix), under standard Lean axioms.

## Main declarations

* `woodbury_inv_eq_sub`, `posDef_woodbury_inv_eq_sub`: ring-general and positive-definite Woodbury /
  Rao matrix inversion identities.
* `mixedCoeffMatrix`, `mixedCapacMatrix`, `mixedCoeffMatrix_eq_woodbury`,
  `mixedCoeffMatrix_mul_restriction`: mixed precision and capacitance matrices with uniform
  Woodbury decomposition valid for `0 ≤ v`.
* `shrinkageMixed`, `meanVec_shrinkageMixed`, `covMatrixVec_shrinkageMixed`: unified
  stochastic-restricted shrinkage framework and its finite-sample moment laws.
* `mixedPenalizedObjective`, `weightedMixedEstimate`, `isMinOn_mixedPenalizedObjective_iff`,
  `weightedMixedEstimate_eq_ls_add`, `moments_mixed_rss`, `moments_mixed_mrs`,
  `moments_mixed_mrsConcomitant`, `moments_mixed_mmrConcomitant`: penalized least-squares
  variational characterization, residual-update decomposition, and RSS/MRS/MMR moments.
* `mixedLiuEstimate`, `mixedRidgeEstimate`, `srlEstimate`, `moments_srl_rss`, `moments_srl_mrs`,
  `moments_srl_mrsConcomitant`, `moments_srl_mmrConcomitant`, `srrEstimate`, `moments_srr_rss`,
  `moments_srr_mrs`, `moments_srr_mrsConcomitant`, `moments_srr_mmrConcomitant`: mixed Liu, mixed
  ridge, stochastic restricted Liu (SRL), and stochastic restricted ridge (SRR) estimators and
  moments.
* `exists_stochasticRestricted_joint_witness`: finite joint non-vacuity witness on
  `Fin 3 × Fin 2 × Fin 1` under independent Rademacher noise.

## Source correspondence

* `arXiv:2110.07851v1` (`shrinkage_oct5.tex`, ``, ``, and
  Appendix): stochastic restriction model `\eqref{reg_sto}`, weighted mixed estimator
  `\eqref{mixed}` / `\eqref{mixed_rss}`, mixed Liu `\eqref{mixed_liu}` / `\eqref{mixed_liu_rss}`,
  SRL `\eqref{srl}` / `\eqref{srl_rss}`, mixed ridge `\eqref{mixed_ridge}`, SRR `\eqref{srr}` /
  `\eqref{srr_rss}`, Woodbury identity ``, Lemma 5 (``,
  `\eqref{q_me}`), Lemma 6 (``, `\eqref{srl_mrs_2}`), and Lemma 7
  (``, `\eqref{srr_mrs_2}`).

## Formalization notes

* `` (`shrinkage_oct5.tex:555--560`) prints `C` in place of `D` inside
  `C⁻¹ + D A⁻¹ B` and omits the inverse on the middle capacitance factor; see
  `Papers/arxiv_2110_07851/README.md` (`## Formalization Notes`) and `Errata.lean` for the
  counterexample, with the repaired identities given by `woodbury_inv_eq_sub` and
  `posDef_woodbury_inv_eq_sub`.
* Minor subscript typos occur in the source at line 380 (`MXL` for `MXR`), lines 640--646 and
  1562--1571 (`MSR` for `MRS`), and Appendix Woodbury displays at lines 1466--1557 (`Ω⁻¹` / `MMR`
  in place of `S_MRS⁻¹`); all formalized estimators and identities use the consistent formulas.
  See `Papers/arxiv_2110_07851/README.md` (`## Formalization Notes`) for details.
-/

public section

namespace Papers.arxiv_2110_07851

open MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

private lemma posDef_det_isUnit {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : M.PosDef) : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit

/-! ### 1. Woodbury / Rao Matrix Inversion Identities -/

section LemmaRao

/-- Woodbury matrix inversion formula over a commutative ring `R`. -/
theorem woodbury_inv_eq_sub {ι κ R : Type*} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Matrix ι ι R} {B : Matrix ι κ R} {C : Matrix κ κ R} {D : Matrix κ ι R}
    (hA : IsUnit A) (hC : IsUnit C) (hM : IsUnit (A + B * C * D)) :
    (A + B * C * D)⁻¹ = A⁻¹ - A⁻¹ * B * (C⁻¹ + D * A⁻¹ * B)⁻¹ * D * A⁻¹ :=
  Matrix.woodbury_inv_eq_sub_of_isUnit hA hC hM

/-- Positive-definite Woodbury / Rao inversion formula over `ℝ`. -/
theorem posDef_woodbury_inv_eq_sub {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {C : Matrix κ κ ℝ} (hA : A.PosDef) (hC : C.PosDef)
    (B : Matrix ι κ ℝ) :
    (A + B * C * Bᵀ)⁻¹ = A⁻¹ - A⁻¹ * B * (C⁻¹ + Bᵀ * A⁻¹ * B)⁻¹ * Bᵀ * A⁻¹ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.woodbury_inv_eq_sub' hC B

end LemmaRao

/-! ### 2. Stochastic Restricted Matrices and Positive Definiteness -/

section StochasticRestrictedMatrices

variable {ι κ τ : Type*}

/-- Positive definiteness of `gramMatrix X + v • (Rᵀ * Ω⁻¹ * R)` for `0 ≤ v`. -/
theorem gramMatrix_add_restriction_posDef [Fintype ι] [Finite κ] [Fintype τ] [DecidableEq τ]
    {X : Matrix ι κ ℝ} (hX : (gramMatrix X).PosDef) {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ}
    (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) : (gramMatrix X + v • (Rᵀ * Ω⁻¹ * R)).PosDef :=
  hX.add_posSemidef ((by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΩ.inv.posSemidef.conjTranspose_mul_mul_same R : (Rᵀ * Ω⁻¹ * R).PosSemidef).smul hv)

/-- Positive definiteness of `Ω + v • (R * (gramMatrix X)⁻¹ * Rᵀ)` for `0 ≤ v`. -/
theorem mixedCapac_inner_posDef [Fintype ι] [Fintype κ] [DecidableEq κ] [Finite τ]
    {X : Matrix ι κ ℝ} (hX : (gramMatrix X).PosDef) {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ}
    (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) : (Ω + v • (R * (gramMatrix X)⁻¹ * Rᵀ)).PosDef :=
  hΩ.add_posSemidef ((by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hX.inv.posSemidef.mul_mul_conjTranspose_same R :
      (R * (gramMatrix X)⁻¹ * Rᵀ).PosSemidef).smul hv)

section MatrixIdentities

variable [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

/-- Stochastic restricted mixed coefficient matrix `(Xᵀ * X + v • (Rᵀ * Ω⁻¹ * R))⁻¹`. -/
noncomputable def mixedCoeffMatrix (X : Matrix ι κ ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ)
    (v : ℝ) : Matrix κ κ ℝ := (gramMatrix X + v • (Rᵀ * Ω⁻¹ * R))⁻¹

theorem mixedCoeffMatrix_def (X : Matrix ι κ ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ) (v : ℝ) :
    mixedCoeffMatrix X R Ω v = (gramMatrix X + v • (Rᵀ * Ω⁻¹ * R))⁻¹ := by rfl

/-- Stochastic restricted capacitance matrix `(Ω + v • (R * (Xᵀ * X)⁻¹ * Rᵀ))⁻¹`. -/
noncomputable def mixedCapacMatrix (X : Matrix ι κ ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ)
    (v : ℝ) : Matrix τ τ ℝ := (Ω + v • (R * (gramMatrix X)⁻¹ * Rᵀ))⁻¹

theorem mixedCapacMatrix_def (X : Matrix ι κ ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ) (v : ℝ) :
    mixedCapacMatrix X R Ω v = (Ω + v • (R * (gramMatrix X)⁻¹ * Rᵀ))⁻¹ := by rfl

/-- `mixedCoeffMatrix X R Ω v` is symmetric whenever `Ω` is symmetric. -/
theorem mixedCoeffMatrix_isSymm (X : Matrix ι κ ℝ) (R : Matrix τ κ ℝ) {Ω : Matrix τ τ ℝ}
    (hΩ : Ω.IsSymm) (v : ℝ) : (mixedCoeffMatrix X R Ω v).IsSymm := by
  rw [Matrix.IsSymm, mixedCoeffMatrix_def, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
    gramMatrix_transpose, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hΩ.eq, Matrix.mul_assoc]

/-- `mixedCoeffMatrix X R Ω v` is positive definite under `(gramMatrix X).PosDef`, `Ω.PosDef`,
and `0 ≤ v`. -/
theorem mixedCoeffMatrix_posDef {X : Matrix ι κ ℝ} (hX : (gramMatrix X).PosDef) {R : Matrix τ κ ℝ}
    {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) :
    (mixedCoeffMatrix X R Ω v).PosDef := (gramMatrix_add_restriction_posDef hX hΩ hv).inv

/-- `mixedCapacMatrix X R Ω v` is positive definite under `(gramMatrix X).PosDef`, `Ω.PosDef`,
and `0 ≤ v`. -/
theorem mixedCapacMatrix_posDef {X : Matrix ι κ ℝ} (hX : (gramMatrix X).PosDef) {R : Matrix τ κ ℝ}
    {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) :
    (mixedCapacMatrix X R Ω v).PosDef := (mixedCapac_inner_posDef hX hΩ hv).inv

/-- Uniform Woodbury decomposition of `mixedCoeffMatrix X R Ω v` valid for all `0 ≤ v`. -/
theorem mixedCoeffMatrix_eq_woodbury {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (R : Matrix τ κ ℝ) {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) :
    mixedCoeffMatrix X R Ω v = (gramMatrix X)⁻¹ -
      v • ((gramMatrix X)⁻¹ * Rᵀ * mixedCapacMatrix X R Ω v * R * (gramMatrix X)⁻¹) := by
  let S := gramMatrix X; let C := mixedCapacMatrix X R Ω v
  have hS := (posDef_gramMatrix_iff_injective X).mpr hX
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (posDef_det_isUnit hS)
  have hΩΩ : Ω⁻¹ * Ω = 1 := Matrix.nonsing_inv_mul Ω (posDef_det_isUnit hΩ)
  have hCC : (Ω + v • (R * S⁻¹ * Rᵀ)) * C = 1 :=
    Matrix.mul_nonsing_inv _ (posDef_det_isUnit (mixedCapac_inner_posDef hS hΩ hv))
  have hC : (1 : Matrix τ τ ℝ) - (v • (R * S⁻¹ * Rᵀ)) * C = Ω * C := by
    rw [← hCC, Matrix.add_mul]; abel
  have hmid :
      Rᵀ * Ω⁻¹ * R * S⁻¹ - v • (Rᵀ * Ω⁻¹ * R * S⁻¹ * Rᵀ * C * R * S⁻¹) = Rᵀ * C * R * S⁻¹ := by
    calc Rᵀ * Ω⁻¹ * R * S⁻¹ - v • (Rᵀ * Ω⁻¹ * R * S⁻¹ * Rᵀ * C * R * S⁻¹)
        = Rᵀ * Ω⁻¹ * ((1 : Matrix τ τ ℝ) - (v • (R * S⁻¹ * Rᵀ)) * C) * R * S⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_assoc]
      _ = Rᵀ * C * R * S⁻¹ := by
          rw [hC]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Ω⁻¹ Ω, hΩΩ, Matrix.one_mul]
  rw [mixedCoeffMatrix_def]; refine Matrix.inv_eq_right_inv ?_
  calc (S + v • (Rᵀ * Ω⁻¹ * R)) * (S⁻¹ - v • (S⁻¹ * Rᵀ * C * R * S⁻¹))
      = S * S⁻¹ - v • (S * S⁻¹ * Rᵀ * C * R * S⁻¹) +
          v • (Rᵀ * Ω⁻¹ * R * S⁻¹ - v • (Rᵀ * Ω⁻¹ * R * S⁻¹ * Rᵀ * C * R * S⁻¹)) := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_add,
          smul_sub, Matrix.mul_assoc]; abel
    _ = 1 := by rw [hSS, Matrix.one_mul, hmid]; abel

/-- Push-through identity `mixedCoeffMatrix * (v • (Rᵀ * Ω⁻¹)) = v • (S⁻¹ * Rᵀ * mixedCapacMatrix)`
valid uniformly for all `0 ≤ v`. -/
theorem mixedCoeffMatrix_mul_restriction {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (R : Matrix τ κ ℝ) {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) :
    mixedCoeffMatrix X R Ω v * (v • (Rᵀ * Ω⁻¹)) =
      v • ((gramMatrix X)⁻¹ * Rᵀ * mixedCapacMatrix X R Ω v) := by
  let S := gramMatrix X; let C := mixedCapacMatrix X R Ω v
  have hS := (posDef_gramMatrix_iff_injective X).mpr hX
  have hΩΩ : Ω * Ω⁻¹ = 1 := Matrix.mul_nonsing_inv Ω (posDef_det_isUnit hΩ)
  have hCC : C * (Ω + v • (R * S⁻¹ * Rᵀ)) = 1 :=
    Matrix.nonsing_inv_mul _ (posDef_det_isUnit (mixedCapac_inner_posDef hS hΩ hv))
  have hC : (1 : Matrix τ τ ℝ) - C * (v • (R * S⁻¹ * Rᵀ)) = C * Ω := by
    rw [← hCC, Matrix.mul_add]; abel
  calc mixedCoeffMatrix X R Ω v * (v • (Rᵀ * Ω⁻¹))
      = (S⁻¹ - v • (S⁻¹ * Rᵀ * C * R * S⁻¹)) * (v • (Rᵀ * Ω⁻¹)) := by
        rw [mixedCoeffMatrix_eq_woodbury hX R hΩ hv]
    _ = v • (S⁻¹ * Rᵀ * (((1 : Matrix τ τ ℝ) - C * (v • (R * S⁻¹ * Rᵀ))) * Ω⁻¹)) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_assoc]
    _ = v • (S⁻¹ * Rᵀ * C) := by rw [hC, Matrix.mul_assoc C Ω, hΩΩ, Matrix.mul_one]

end MatrixIdentities

end StochasticRestrictedMatrices

/-! ### 3. Unified Shrinkage-Mixed Helper and Moments -/

section ShrinkageMixedHelper

variable {Ω₀ ι κ τ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

/-- Unified stochastic restricted shrinkage expression `G *ᵥ βLS + v • S⁻¹ *ᵥ Rᵀ *ᵥ C *ᵥ
(r - R *ᵥ (G *ᵥ βLS))` for any shrinkage matrix `G`. -/
noncomputable def shrinkageMixed (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) (G : Matrix κ κ ℝ) : κ → ℝ :=
  G *ᵥ lsEstimate X y + v • ((gramMatrix X)⁻¹ *ᵥ
    (Rᵀ *ᵥ (mixedCapacMatrix X R Ω v *ᵥ (r - R *ᵥ (G *ᵥ lsEstimate X y)))))

theorem shrinkageMixed_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ)
    (v : ℝ) (r : τ → ℝ) (G : Matrix κ κ ℝ) : shrinkageMixed X y R Ω v r G =
      G *ᵥ lsEstimate X y + v • ((gramMatrix X)⁻¹ *ᵥ
        (Rᵀ *ᵥ (mixedCapacMatrix X R Ω v *ᵥ (r - R *ᵥ (G *ᵥ lsEstimate X y))))) := by rfl

@[simp] theorem shrinkageMixed_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) (G : Matrix κ κ ℝ) (j : κ) :
    shrinkageMixed X y R Ω v r G j = (G *ᵥ lsEstimate X y + v • ((gramMatrix X)⁻¹ *ᵥ
      (Rᵀ *ᵥ (mixedCapacMatrix X R Ω v *ᵥ (r - R *ᵥ (G *ᵥ lsEstimate X y)))))) j := by rfl

/-- When `G` commutes with `(gramMatrix X)⁻¹`, `shrinkageMixed` equals
`mixedCoeffMatrix X R Ω v *ᵥ (G *ᵥ (Xᵀ *ᵥ y) + v • (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r)))`. -/
theorem shrinkageMixed_eq_mixedCoeff_mulVec {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : ι → ℝ) (R : Matrix τ κ ℝ) {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v)
    (r : τ → ℝ) {G : Matrix κ κ ℝ} (hG : G * (gramMatrix X)⁻¹ = (gramMatrix X)⁻¹ * G) :
    shrinkageMixed X y R Ω v r G =
      mixedCoeffMatrix X R Ω v *ᵥ (G *ᵥ (Xᵀ *ᵥ y) + v • (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r))) := by
  let S := gramMatrix X; let C := mixedCapacMatrix X R Ω v; let z := G *ᵥ (Xᵀ *ᵥ y)
  have hGLS : G *ᵥ lsEstimate X y = S⁻¹ *ᵥ z := by
    rw [lsEstimate_def, multipleOlsEstimate_def, Matrix.mulVec_mulVec, hG, ← Matrix.mulVec_mulVec]
  rw [shrinkageMixed_def, hGLS]
  calc S⁻¹ *ᵥ z + v • (S⁻¹ *ᵥ (Rᵀ *ᵥ (C *ᵥ (r - R *ᵥ (S⁻¹ *ᵥ z)))))
      = (S⁻¹ - v • (S⁻¹ * Rᵀ * C * R * S⁻¹)) *ᵥ z + (v • (S⁻¹ * Rᵀ * C)) *ᵥ r := by
        simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, smul_sub]; abel
    _ = mixedCoeffMatrix X R Ω v *ᵥ z +
          (mixedCoeffMatrix X R Ω v * (v • (Rᵀ * Ω⁻¹))) *ᵥ r := by
        rw [← mixedCoeffMatrix_eq_woodbury hX R hΩ hv,
          ← mixedCoeffMatrix_mul_restriction hX R hΩ hv]
    _ = mixedCoeffMatrix X R Ω v *ᵥ (z + v • (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r))) := by
        simp only [Matrix.mulVec_add, Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec]

private lemma shrinkageMixed_fun_eq {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : Ω₀ → ι → ℝ) (R : Matrix τ κ ℝ) {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v)
    (r : Ω₀ → τ → ℝ) {G : Matrix κ κ ℝ} (hG : G * (gramMatrix X)⁻¹ = (gramMatrix X)⁻¹ * G) :
    (fun ω ↦ shrinkageMixed X (y ω) R Ω v (r ω) G) = fun ω ↦
      (mixedCoeffMatrix X R Ω v * G * Xᵀ) *ᵥ y ω +
        (v • (mixedCoeffMatrix X R Ω v * Rᵀ * Ω⁻¹)) *ᵥ r ω := by
  ext ω j; rw [shrinkageMixed_eq_mixedCoeff_mulVec hX (y ω) R hΩ hv (r ω) hG, Matrix.mulVec_add]
  simp [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma memLp_shrinkageMixed_of_mat [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (X : Matrix ι κ ℝ) {y : Ω₀ → ι → ℝ} (hy : ∀ i, MemLp (fun ω ↦ y ω i) 2 P)
    (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ) (v : ℝ) {r : Ω₀ → τ → ℝ}
    (hr : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (M : Matrix κ ι ℝ) (j : κ) :
    MemLp (fun ω ↦ (M *ᵥ y ω + v • ((gramMatrix X)⁻¹ *ᵥ (Rᵀ *ᵥ
      (mixedCapacMatrix X R Ω v *ᵥ (r ω - R *ᵥ (M *ᵥ y ω)))))) j) 2 P := by
  let K := v • ((gramMatrix X)⁻¹ * Rᵀ * mixedCapacMatrix X R Ω v)
  have heq : (fun ω ↦ (M *ᵥ y ω + v • ((gramMatrix X)⁻¹ *ᵥ (Rᵀ *ᵥ
      (mixedCapacMatrix X R Ω v *ᵥ (r ω - R *ᵥ (M *ᵥ y ω)))))) j) =
      fun ω ↦ ((M - K * R * M) *ᵥ y ω) j + (K *ᵥ r ω) j := by
    ext ω; simp only [K, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.smul_mul,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  rw [heq]; exact (memLp_mulVec_coord _ hy j).add (memLp_mulVec_coord _ hr j)

/-- Coordinatewise `L²(P)` membership of `shrinkageMixed`. -/
theorem memLp_shrinkageMixed [MeasurableSpace Ω₀] {P : Measure Ω₀} (X : Matrix ι κ ℝ)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) {r : Ω₀ → τ → ℝ} (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P)
    (G : Matrix κ κ ℝ) (j : κ) : MemLp (fun ω ↦ shrinkageMixed X (y ω) R Ω v (r ω) G j) 2 P := by
  simpa only [shrinkageMixed_def, lsEstimate_def, multipleOlsEstimate_def, Matrix.mulVec_mulVec]
    using memLp_shrinkageMixed_of_mat X h_y_mem R Ω v h_r_mem (G * ((gramMatrix X)⁻¹ * Xᵀ)) j

/-- Mean vector of `shrinkageMixed` when `G` commutes with `(gramMatrix X)⁻¹`. -/
theorem meanVec_shrinkageMixed [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {y : Ω₀ → ι → ℝ}
    (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ} (h_y_mean : meanVec P y = X *ᵥ β)
    {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_mean : meanVec P r = R *ᵥ β)
    {G : Matrix κ κ ℝ} (hG : G * (gramMatrix X)⁻¹ = (gramMatrix X)⁻¹ * G) :
    meanVec P (fun ω ↦ shrinkageMixed X (y ω) R Ω v (r ω) G) =
      β + mixedCoeffMatrix X R Ω v *ᵥ ((G - 1) *ᵥ (gramMatrix X *ᵥ β)) := by
  let S := gramMatrix X; let A := mixedCoeffMatrix X R Ω v
  have hM := posDef_det_isUnit
    (gramMatrix_add_restriction_posDef (R := R) ((posDef_gramMatrix_iff_injective X).mpr hX) hΩ hv)
  rw [shrinkageMixed_fun_eq hX y R hΩ hv r hG,
    meanVec_add (integrable_mulVec_coord _ fun i ↦ (h_y_mem i).integrable one_le_two)
      (integrable_mulVec_coord _ fun t ↦ (h_r_mem t).integrable one_le_two),
    meanVec_mulVec _ (fun i ↦ (h_y_mem i).integrable one_le_two),
    meanVec_mulVec _ (fun t ↦ (h_r_mem t).integrable one_le_two), h_y_mean, h_r_mean]
  have hβ : β = A *ᵥ (S *ᵥ β) + A *ᵥ ((v • (Rᵀ * Ω⁻¹ * R)) *ᵥ β) := by
    calc β = (A * (S + v • (Rᵀ * Ω⁻¹ * R))) *ᵥ β := by
          dsimp only [A]; rw [mixedCoeffMatrix_def, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
      _ = A *ᵥ (S *ᵥ β) + A *ᵥ ((v • (Rᵀ * Ω⁻¹ * R)) *ᵥ β) := by
          rw [Matrix.mul_add, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  calc (A * G * Xᵀ) *ᵥ (X *ᵥ β) + (v • (A * Rᵀ * Ω⁻¹)) *ᵥ (R *ᵥ β)
      = A *ᵥ (G *ᵥ (S *ᵥ β)) + A *ᵥ ((v • (Rᵀ * Ω⁻¹ * R)) *ᵥ β) := by
        simp only [S, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, gramMatrix_def]
    _ = (A *ᵥ (S *ᵥ β) + A *ᵥ ((v • (Rᵀ * Ω⁻¹ * R)) *ᵥ β)) + A *ᵥ (G *ᵥ (S *ᵥ β) - S *ᵥ β) := by
        rw [Matrix.mulVec_sub]; abel
    _ = β + A *ᵥ ((G - 1) *ᵥ (S *ᵥ β)) := by rw [← hβ, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- Covariance matrix of `shrinkageMixed` for independent `y` and `r` when `G` commutes with
`(gramMatrix X)⁻¹`. -/
theorem covMatrixVec_shrinkageMixed [MeasurableSpace Ω₀] [DecidableEq ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {σ : ℝ}
    (h_y_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) {R : Matrix τ κ ℝ}
    {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_cov : covMatrixVec P r = (σ ^ 2) • Ω)
    (h_indep : y ⟂ᵢ[P] r) {G : Matrix κ κ ℝ}
    (hG : G * (gramMatrix X)⁻¹ = (gramMatrix X)⁻¹ * G) :
    covMatrixVec P (fun ω ↦ shrinkageMixed X (y ω) R Ω v (r ω) G) =
      (σ ^ 2) • (mixedCoeffMatrix X R Ω v *
        (G * gramMatrix X * Gᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) * mixedCoeffMatrix X R Ω v) := by
  let A := mixedCoeffMatrix X R Ω v
  have hA : Aᵀ = A := (mixedCoeffMatrix_isSymm X R hΩ.isHermitian v).eq
  have hΩ_symm : Ωᵀ = Ω := hΩ.isHermitian.eq
  have hΩΩ : Ω⁻¹ * Ω = 1 := Matrix.nonsing_inv_mul Ω (posDef_det_isUnit hΩ)
  rw [shrinkageMixed_fun_eq hX y R hΩ hv r hG,
    covMatrixVec_mulVec_add_mulVec_of_indep _ _ h_indep h_y_mem h_r_mem, h_y_cov, h_r_cov]
  have h1 : (A * G * Xᵀ) * ((σ ^ 2) • (1 : Matrix ι ι ℝ)) * (A * G * Xᵀ)ᵀ =
      (σ ^ 2) • (A * (G * gramMatrix X * Gᵀ) * A) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA, Matrix.mul_assoc, gramMatrix_def]
  have h2 : (v • (A * Rᵀ * Ω⁻¹)) * ((σ ^ 2) • Ω) * (v • (A * Rᵀ * Ω⁻¹))ᵀ =
      (σ ^ 2) • (A * (v ^ 2 • (Rᵀ * Ω⁻¹ * R)) * A) := by
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, hΩ_symm, hA, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      smul_smul]
    rw [← Matrix.mul_assoc Ω⁻¹ Ω, hΩΩ, Matrix.one_mul]; congr 1; ring
  rw [h1, h2, ← smul_add]; simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

end ShrinkageMixedHelper

/-! ### 4. Weighted Mixed Estimator, Penalized Objective, and Moments -/

section WeightedMixed

variable {Ω₀ ι κ τ : Type*}

/-- Penalized stochastic-restriction least-squares objective `Q_MRS`. -/
noncomputable def mixedPenalizedObjective [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ)
    (hΩ : Ω.PosDef) (β : κ → ℝ) : ℝ :=
  olsObjective X y β + v * ((hΩ.invSqrt *ᵥ (r - R *ᵥ β)) ⬝ᵥ (hΩ.invSqrt *ᵥ (r - R *ᵥ β)))

theorem mixedPenalizedObjective_def [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ)
    (hΩ : Ω.PosDef) (β : κ → ℝ) : mixedPenalizedObjective X y R Ω v r hΩ β =
      olsObjective X y β + v * ((hΩ.invSqrt *ᵥ (r - R *ᵥ β)) ⬝ᵥ (hΩ.invSqrt *ᵥ (r - R *ᵥ β))) :=
  by rfl

/-- Reformulation of `mixedPenalizedObjective` in terms of `Ω⁻¹`. -/
theorem mixedPenalizedObjective_eq_inv [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq τ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ)
    (hΩ : Ω.PosDef) (β : κ → ℝ) : mixedPenalizedObjective X y R Ω v r hΩ β =
      olsObjective X y β + v * ((r - R *ᵥ β) ⬝ᵥ (Ω⁻¹ *ᵥ (r - R *ᵥ β))) := by
  rw [mixedPenalizedObjective_def]; congr 2
  conv_lhs => arg 1; rw [← Matrix.vecMul_transpose]
  rw [← Matrix.dotProduct_mulVec, hΩ.isSymm_invSqrt.eq, Matrix.mulVec_mulVec,
    hΩ.invSqrt_mul_invSqrt]

private lemma mixedPenalizedObjective_add_perturbation [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq τ] (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ)
    (v : ℝ) (r : τ → ℝ) (hΩ : Ω.PosDef) (β₀ δ : κ → ℝ) :
    mixedPenalizedObjective X y R Ω v r hΩ (β₀ + δ) = mixedPenalizedObjective X y R Ω v r hΩ β₀ +
      δ ⬝ᵥ ((gramMatrix X + v • (Rᵀ * Ω⁻¹ * R)) *ᵥ δ) +
      2 * (δ ⬝ᵥ ((gramMatrix X + v • (Rᵀ * Ω⁻¹ * R)) *ᵥ β₀ -
        (Xᵀ *ᵥ y + v • (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r))))) := by
  have hols : olsObjective X y (β₀ + δ) = olsObjective X y β₀ + (∑ i : ι, (X *ᵥ δ) i ^ 2) +
      2 * (δ ⬝ᵥ (gramMatrix X *ᵥ β₀ - Xᵀ *ᵥ y)) := by
    have ht (i : ι) : (y i - (X *ᵥ (β₀ + δ)) i) ^ 2 = (y i - (X *ᵥ β₀) i) ^ 2 +
        (X *ᵥ δ) i ^ 2 + 2 * ((X *ᵥ δ) i * ((X *ᵥ β₀) i - y i)) := by
      rw [Matrix.mulVec_add, Pi.add_apply]; ring
    simp_rw [olsObjective_def, ht, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 2
    rw [show (∑ i : ι, (X *ᵥ δ) i * ((X *ᵥ β₀) i - y i)) = (X *ᵥ δ) ⬝ᵥ (X *ᵥ β₀ - y) from rfl,
      ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, ← gramMatrix_def]
  let u := r - R *ᵥ β₀; let w := R *ᵥ δ
  have hsym : u ⬝ᵥ (Ω⁻¹ *ᵥ w) = w ⬝ᵥ (Ω⁻¹ *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hΩ.inv.isHermitian.isSymm.eq,
      dotProduct_comm]
  have hwu : w ⬝ᵥ (Ω⁻¹ *ᵥ u) = δ ⬝ᵥ (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r) - (Rᵀ * Ω⁻¹ * R) *ᵥ β₀) := by
    dsimp only [w]; conv_lhs => arg 1; rw [← Matrix.vecMul_transpose]
    rw [← Matrix.dotProduct_mulVec]
    simp [u, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hww : w ⬝ᵥ (Ω⁻¹ *ᵥ w) = δ ⬝ᵥ ((Rᵀ * Ω⁻¹ * R) *ᵥ δ) := by
    dsimp only [w]; conv_lhs => arg 1; rw [← Matrix.vecMul_transpose]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hpen : (r - R *ᵥ (β₀ + δ)) ⬝ᵥ (Ω⁻¹ *ᵥ (r - R *ᵥ (β₀ + δ))) = u ⬝ᵥ (Ω⁻¹ *ᵥ u) +
      δ ⬝ᵥ ((Rᵀ * Ω⁻¹ * R) *ᵥ δ) + 2 * (δ ⬝ᵥ ((Rᵀ * Ω⁻¹ * R) *ᵥ β₀ - Rᵀ *ᵥ (Ω⁻¹ *ᵥ r))) := by
    rw [show r - R *ᵥ (β₀ + δ) = u - w from by dsimp only [u, w]; rw [Matrix.mulVec_add]; abel,
      sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, hsym, hwu, hww,
      show δ ⬝ᵥ ((Rᵀ * Ω⁻¹ * R) *ᵥ β₀ - Rᵀ *ᵥ (Ω⁻¹ *ᵥ r)) =
        -(δ ⬝ᵥ (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r) - (Rᵀ * Ω⁻¹ * R) *ᵥ β₀)) by rw [← dotProduct_neg, neg_sub]]
    ring
  have hq : (∑ i : ι, (X *ᵥ δ) i ^ 2) + v * (δ ⬝ᵥ ((Rᵀ * Ω⁻¹ * R) *ᵥ δ)) =
      δ ⬝ᵥ ((gramMatrix X + v • (Rᵀ * Ω⁻¹ * R)) *ᵥ δ) := by
    rw [← dotProduct_gramMatrix_mulVec, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hl : (gramMatrix X *ᵥ β₀ - Xᵀ *ᵥ y) + v • ((Rᵀ * Ω⁻¹ * R) *ᵥ β₀ - Rᵀ *ᵥ (Ω⁻¹ *ᵥ r)) =
      (gramMatrix X + v • (Rᵀ * Ω⁻¹ * R)) *ᵥ β₀ - (Xᵀ *ᵥ y + v • (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r))) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, smul_sub]; abel
  rw [mixedPenalizedObjective_eq_inv, mixedPenalizedObjective_eq_inv, hols, hpen, ← hl,
    dotProduct_add]
  simp only [dotProduct_smul, smul_eq_mul]; linear_combination hq

section

variable [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

/-- Weighted mixed estimator
`(Xᵀ * X + v • Rᵀ * Ω⁻¹ * R)⁻¹ *ᵥ (Xᵀ *ᵥ y + v • Rᵀ *ᵥ Ω⁻¹ *ᵥ r)`. -/
noncomputable def weightedMixedEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) : κ → ℝ :=
  mixedCoeffMatrix X R Ω v *ᵥ (Xᵀ *ᵥ y + v • (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r)))

theorem weightedMixedEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) : weightedMixedEstimate X y R Ω v r =
      mixedCoeffMatrix X R Ω v *ᵥ (Xᵀ *ᵥ y + v • (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r))) := by rfl

@[simp] theorem weightedMixedEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) (j : κ) : weightedMixedEstimate X y R Ω v r j =
      (mixedCoeffMatrix X R Ω v *ᵥ (Xᵀ *ᵥ y + v • (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r)))) j := by rfl

/-- Under full column rank, `Ω.PosDef`, and `0 ≤ v`, `weightedMixedEstimate` is the unique global
minimizer of `mixedPenalizedObjective`. -/
theorem isMinOn_mixedPenalizedObjective_iff {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : ι → ℝ) (R : Matrix τ κ ℝ) {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v)
    (r : τ → ℝ) (β₀ : κ → ℝ) : IsMinOn (mixedPenalizedObjective X y R Ω v r hΩ) Set.univ β₀ ↔
      β₀ = weightedMixedEstimate X y R Ω v r := by
  have hpd := gramMatrix_add_restriction_posDef (R := R)
    ((posDef_gramMatrix_iff_injective X).mpr hX) hΩ hv
  have hnorm : (gramMatrix X + v • (Rᵀ * Ω⁻¹ * R)) *ᵥ weightedMixedEstimate X y R Ω v r =
      Xᵀ *ᵥ y + v • (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r)) := by
    rw [weightedMixedEstimate_def, mixedCoeffMatrix_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (posDef_det_isUnit hpd), Matrix.one_mulVec]
  have hexcess (β' : κ → ℝ) : mixedPenalizedObjective X y R Ω v r hΩ β' =
      mixedPenalizedObjective X y R Ω v r hΩ (weightedMixedEstimate X y R Ω v r) +
        (β' - weightedMixedEstimate X y R Ω v r) ⬝ᵥ
          ((gramMatrix X + v • (Rᵀ * Ω⁻¹ * R)) *ᵥ (β' - weightedMixedEstimate X y R Ω v r)) := by
    conv_lhs => rw [show β' = weightedMixedEstimate X y R Ω v r +
      (β' - weightedMixedEstimate X y R Ω v r) from (add_sub_cancel _ _).symm]
    rw [mixedPenalizedObjective_add_perturbation, hnorm, sub_self, dotProduct_zero, mul_zero,
      add_zero]
  refine ⟨fun hmin ↦ by_contra fun hne ↦ ?_, fun hβ β' _ ↦ ?_⟩
  · have hpos : 0 < (β₀ - weightedMixedEstimate X y R Ω v r) ⬝ᵥ
        ((gramMatrix X + v • (Rᵀ * Ω⁻¹ * R)) *ᵥ (β₀ - weightedMixedEstimate X y R Ω v r)) := by
      simpa using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith [hexcess β₀, show mixedPenalizedObjective X y R Ω v r hΩ β₀ ≤
      mixedPenalizedObjective X y R Ω v r hΩ (weightedMixedEstimate X y R Ω v r) from
      hmin (Set.mem_univ _)]
  · change mixedPenalizedObjective X y R Ω v r hΩ β₀ ≤ mixedPenalizedObjective X y R Ω v r hΩ β'
    rw [hβ, hexcess β']
    refine le_add_of_nonneg_right ?_
    simpa [star_trivial] using
      hpd.posSemidef.dotProduct_mulVec_nonneg (β' - weightedMixedEstimate X y R Ω v r)

/-- Residual-update identity expressing `weightedMixedEstimate` in terms of `lsEstimate`. -/
theorem weightedMixedEstimate_eq_ls_add {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : ι → ℝ) (R : Matrix τ κ ℝ) {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v)
    (r : τ → ℝ) : weightedMixedEstimate X y R Ω v r = lsEstimate X y +
      v • ((gramMatrix X)⁻¹ *ᵥ (Rᵀ *ᵥ (mixedCapacMatrix X R Ω v *ᵥ (r - R *ᵥ lsEstimate X y)))) :=
  by simpa only [shrinkageMixed_def, Matrix.one_mulVec, weightedMixedEstimate_def] using
    (shrinkageMixed_eq_mixedCoeff_mulVec hX y R hΩ hv r (G := 1) (by simp)).symm

/-- Coordinatewise `L²(P)` membership of `weightedMixedEstimate`. -/
theorem memLp_weightedMixedEstimate [MeasurableSpace Ω₀] {P : Measure Ω₀} (X : Matrix ι κ ℝ)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) {r : Ω₀ → τ → ℝ} (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P)
    (j : κ) : MemLp (fun ω ↦ weightedMixedEstimate X (y ω) R Ω v (r ω) j) 2 P := by
  have heq : (fun ω ↦ weightedMixedEstimate X (y ω) R Ω v (r ω) j) = fun ω ↦
      ((mixedCoeffMatrix X R Ω v * Xᵀ) *ᵥ y ω) j +
        ((v • (mixedCoeffMatrix X R Ω v * Rᵀ * Ω⁻¹)) *ᵥ r ω) j := by
    ext ω; simp [weightedMixedEstimate_apply, Matrix.mulVec_add, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [heq]; exact (memLp_mulVec_coord _ h_y_mem j).add (memLp_mulVec_coord _ h_r_mem j)

private lemma weightedMixed_fun_eq_shrinkageMixed_one {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (y : Ω₀ → ι → ℝ) (R : Matrix τ κ ℝ) {Ω : Matrix τ τ ℝ}
    (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) (r : Ω₀ → τ → ℝ) :
    (fun ω ↦ weightedMixedEstimate X (y ω) R Ω v (r ω)) =
      fun ω ↦ shrinkageMixed X (y ω) R Ω v (r ω) 1 := funext fun ω ↦ by
  rw [weightedMixedEstimate_eq_ls_add hX (y ω) R hΩ hv (r ω), shrinkageMixed_def, Matrix.one_mulVec]

/-- Unbiasedness of `weightedMixedEstimate`: `meanVec P (weightedMixedEstimate ...) = β`. -/
theorem meanVec_weightedMixedEstimate [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ}
    (h_y_mean : meanVec P y = X *ᵥ β) {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef)
    {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ} (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P)
    (h_r_mean : meanVec P r = R *ᵥ β) :
    meanVec P (fun ω ↦ weightedMixedEstimate X (y ω) R Ω v (r ω)) = β := by
  rw [weightedMixed_fun_eq_shrinkageMixed_one hX y R hΩ hv r,
    meanVec_shrinkageMixed hX h_y_mem h_y_mean hΩ hv h_r_mem h_r_mean (G := 1) (by simp),
    sub_self, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero]

/-- Covariance matrix of `weightedMixedEstimate` for independent `y` and `r`. -/
theorem covMatrixVec_weightedMixedEstimate [MeasurableSpace Ω₀] [DecidableEq ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {σ : ℝ}
    (h_y_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) {R : Matrix τ κ ℝ}
    {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_cov : covMatrixVec P r = (σ ^ 2) • Ω)
    (h_indep : y ⟂ᵢ[P] r) : covMatrixVec P (fun ω ↦ weightedMixedEstimate X (y ω) R Ω v (r ω)) =
      (σ ^ 2) • (mixedCoeffMatrix X R Ω v * (gramMatrix X + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
        mixedCoeffMatrix X R Ω v) := by
  rw [weightedMixed_fun_eq_shrinkageMixed_one hX y R hΩ hv r,
    covMatrixVec_shrinkageMixed (R := R) hX h_y_mem h_y_cov hΩ hv h_r_mem h_r_cov h_indep
      (G := 1) (by simp),
    Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]

/-- Combined mean vector and covariance matrix of `weightedMixedEstimate` for independent `y` and
`r`. -/
theorem moments_mixed_rss [MeasurableSpace Ω₀] [DecidableEq ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ}
    (h_y_mean : meanVec P y = X *ᵥ β) {σ : ℝ}
    (h_y_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) {R : Matrix τ κ ℝ}
    {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_mean : meanVec P r = R *ᵥ β)
    (h_r_cov : covMatrixVec P r = (σ ^ 2) • Ω) (h_indep : y ⟂ᵢ[P] r) :
    meanVec P (fun ω ↦ weightedMixedEstimate X (y ω) R Ω v (r ω)) = β ∧
      covMatrixVec P (fun ω ↦ weightedMixedEstimate X (y ω) R Ω v (r ω)) =
        (σ ^ 2) • (mixedCoeffMatrix X R Ω v * (gramMatrix X + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
          mixedCoeffMatrix X R Ω v) :=
  ⟨meanVec_weightedMixedEstimate hX h_y_mem h_y_mean hΩ hv h_r_mem h_r_mean,
    covMatrixVec_weightedMixedEstimate hX h_y_mem h_y_cov hΩ hv h_r_mem h_r_cov h_indep⟩

end

end WeightedMixed

/-! ### 5. Mixed Liu and Mixed Ridge Estimators -/

section MixedLiuAndRidge

variable {Ω₀ ι κ τ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

/-- Mixed Liu estimator `liuOneMatrix X d *ᵥ weightedMixedEstimate X y R Ω v r`. -/
noncomputable def mixedLiuEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) (d : ℝ) : κ → ℝ :=
  liuOneMatrix X d *ᵥ weightedMixedEstimate X y R Ω v r

theorem mixedLiuEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ)
    (v : ℝ) (r : τ → ℝ) (d : ℝ) : mixedLiuEstimate X y R Ω v r d =
      liuOneMatrix X d *ᵥ weightedMixedEstimate X y R Ω v r := by rfl

@[simp] theorem mixedLiuEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) (d : ℝ) (j : κ) : mixedLiuEstimate X y R Ω v r d j =
      (liuOneMatrix X d *ᵥ weightedMixedEstimate X y R Ω v r) j := by rfl

/-- Mixed ridge estimator `ridgeShrinkageMatrix X k *ᵥ weightedMixedEstimate X y R Ω v r`. -/
noncomputable def mixedRidgeEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) (k : ℝ) : κ → ℝ :=
  ridgeShrinkageMatrix X k *ᵥ weightedMixedEstimate X y R Ω v r

theorem mixedRidgeEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) (k : ℝ) : mixedRidgeEstimate X y R Ω v r k =
      ridgeShrinkageMatrix X k *ᵥ weightedMixedEstimate X y R Ω v r := by rfl

@[simp] theorem mixedRidgeEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) (k : ℝ) (j : κ) : mixedRidgeEstimate X y R Ω v r k j =
      (ridgeShrinkageMatrix X k *ᵥ weightedMixedEstimate X y R Ω v r) j := by rfl

/-- Mean vector of `mixedLiuEstimate`. -/
theorem meanVec_mixedLiuEstimate [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {y : Ω₀ → ι → ℝ}
    (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ} (h_y_mean : meanVec P y = X *ᵥ β)
    {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_mean : meanVec P r = R *ᵥ β) (d : ℝ) :
    meanVec P (fun ω ↦ mixedLiuEstimate X (y ω) R Ω v (r ω) d) = liuOneMatrix X d *ᵥ β := by
  rw [show (fun ω ↦ mixedLiuEstimate X (y ω) R Ω v (r ω) d) =
      fun ω ↦ liuOneMatrix X d *ᵥ weightedMixedEstimate X (y ω) R Ω v (r ω) from rfl,
    meanVec_mulVec _ fun j ↦
      (memLp_weightedMixedEstimate X h_y_mem R Ω v h_r_mem j).integrable one_le_two,
    meanVec_weightedMixedEstimate hX h_y_mem h_y_mean hΩ hv h_r_mem h_r_mean]

/-- Covariance matrix of `mixedLiuEstimate` for independent `y` and `r`. -/
theorem covMatrixVec_mixedLiuEstimate [MeasurableSpace Ω₀] [DecidableEq ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {σ : ℝ}
    (h_y_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) {R : Matrix τ κ ℝ}
    {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_cov : covMatrixVec P r = (σ ^ 2) • Ω)
    (h_indep : y ⟂ᵢ[P] r) (d : ℝ) :
    covMatrixVec P (fun ω ↦ mixedLiuEstimate X (y ω) R Ω v (r ω) d) =
      (σ ^ 2) • (liuOneMatrix X d * (mixedCoeffMatrix X R Ω v *
        (gramMatrix X + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) * mixedCoeffMatrix X R Ω v) *
        (liuOneMatrix X d)ᵀ) := by
  rw [show (fun ω ↦ mixedLiuEstimate X (y ω) R Ω v (r ω) d) =
      fun ω ↦ liuOneMatrix X d *ᵥ weightedMixedEstimate X (y ω) R Ω v (r ω) from rfl,
    covMatrixVec_mulVec _ (memLp_weightedMixedEstimate X h_y_mem R Ω v h_r_mem),
    covMatrixVec_weightedMixedEstimate hX h_y_mem h_y_cov hΩ hv h_r_mem h_r_cov h_indep,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Mean vector of `mixedRidgeEstimate`. -/
theorem meanVec_mixedRidgeEstimate [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {y : Ω₀ → ι → ℝ}
    (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ} (h_y_mean : meanVec P y = X *ᵥ β)
    {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_mean : meanVec P r = R *ᵥ β) (k : ℝ) :
    meanVec P (fun ω ↦ mixedRidgeEstimate X (y ω) R Ω v (r ω) k) =
      ridgeShrinkageMatrix X k *ᵥ β := by
  rw [show (fun ω ↦ mixedRidgeEstimate X (y ω) R Ω v (r ω) k) =
      fun ω ↦ ridgeShrinkageMatrix X k *ᵥ weightedMixedEstimate X (y ω) R Ω v (r ω) from rfl,
    meanVec_mulVec _ fun j ↦
      (memLp_weightedMixedEstimate X h_y_mem R Ω v h_r_mem j).integrable one_le_two,
    meanVec_weightedMixedEstimate hX h_y_mem h_y_mean hΩ hv h_r_mem h_r_mean]

/-- Covariance matrix of `mixedRidgeEstimate` for independent `y` and `r`. -/
theorem covMatrixVec_mixedRidgeEstimate [MeasurableSpace Ω₀] [DecidableEq ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {σ : ℝ}
    (h_y_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) {R : Matrix τ κ ℝ}
    {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_cov : covMatrixVec P r = (σ ^ 2) • Ω)
    (h_indep : y ⟂ᵢ[P] r) (k : ℝ) :
    covMatrixVec P (fun ω ↦ mixedRidgeEstimate X (y ω) R Ω v (r ω) k) =
      (σ ^ 2) • (ridgeShrinkageMatrix X k * (mixedCoeffMatrix X R Ω v *
        (gramMatrix X + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) * mixedCoeffMatrix X R Ω v) *
        (ridgeShrinkageMatrix X k)ᵀ) := by
  rw [show (fun ω ↦ mixedRidgeEstimate X (y ω) R Ω v (r ω) k) =
      fun ω ↦ ridgeShrinkageMatrix X k *ᵥ weightedMixedEstimate X (y ω) R Ω v (r ω) from rfl,
    covMatrixVec_mulVec _ (memLp_weightedMixedEstimate X h_y_mem R Ω v h_r_mem),
    covMatrixVec_weightedMixedEstimate hX h_y_mem h_y_cov hΩ hv h_r_mem h_r_cov h_indep,
    Matrix.mul_smul, Matrix.smul_mul]

end MixedLiuAndRidge

/-! ### 6. MRS Helpers, SRL Estimator, and SRR Estimator -/

section MRSHelpers

variable {Ω₀ κ τ : Type*} [MeasurableSpace Ω₀]

private lemma memLp_mrsResponse [Fintype κ] {n H : ℕ} {P : Measure Ω₀} [IsFiniteMeasure P]
    {sel : (Fin n × Fin H) → Ω₀ → Fin H} {ε_pool : (Fin n × Fin H) → Fin H → Ω₀ → ℝ}
    {X_mrs : Matrix (Fin n × Fin H) κ ℝ} {β : κ → ℝ} {y_mrs : Ω₀ → (Fin n × Fin H) → ℝ}
    (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s + selectedError sel ε_pool ω s)
    (h_sel_meas : ∀ s, Measurable (sel s)) (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P)
    (s : Fin n × Fin H) : MemLp (fun ω ↦ y_mrs ω s) 2 P := by
  rw [show (fun ω ↦ y_mrs ω s) = (fun _ ↦ (X_mrs *ᵥ β) s) + fun ω ↦
      selectedError sel ε_pool ω s from funext fun ω ↦ h_model ω s]
  exact (memLp_const _).add (memLp_selectedError h_sel_meas h_memLp s)

private lemma memLp_restrictionResponse [Fintype κ] {P : Measure Ω₀} [IsFiniteMeasure P]
    {R : Matrix τ κ ℝ} {β : κ → ℝ} {e r : Ω₀ → τ → ℝ} (h_r_model : ∀ ω, r ω = R *ᵥ β + e ω)
    (h_e_mem : ∀ t, MemLp (fun ω ↦ e ω t) 2 P) (t : τ) : MemLp (fun ω ↦ r ω t) 2 P := by
  rw [show (fun ω ↦ r ω t) = (fun _ ↦ (R *ᵥ β) t) + fun ω ↦ e ω t from
    funext fun ω ↦ congrFun (h_r_model ω) t]
  exact (memLp_const _).add (h_e_mem t)

private lemma indepFun_mrsResponse_restriction [Fintype κ] {n H : ℕ} {P : Measure Ω₀}
    {sel : (Fin n × Fin H) → Ω₀ → Fin H} {ε_pool : (Fin n × Fin H) → Fin H → Ω₀ → ℝ}
    {X_mrs : Matrix (Fin n × Fin H) κ ℝ} {R : Matrix τ κ ℝ} {β : κ → ℝ}
    {y_mrs : Ω₀ → (Fin n × Fin H) → ℝ} {e r : Ω₀ → τ → ℝ}
    (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s + selectedError sel ε_pool ω s)
    (h_r_model : ∀ ω, r ω = R *ᵥ β + e ω)
    (h_indep_e : (fun ω ↦ (fun s ↦ sel s ω, fun s l ↦ ε_pool s l ω)) ⟂ᵢ[P] e) :
    y_mrs ⟂ᵢ[P] r := by
  let φ : (((Fin n × Fin H) → Fin H) × ((Fin n × Fin H) → Fin H → ℝ)) →
      ((Fin n × Fin H) → ℝ) := fun p s ↦ (X_mrs *ᵥ β) s + p.2 s (p.1 s)
  have hφ : Measurable φ := Measurable.of_eval fun s ↦ measurable_const.add <| by
    rw [show (fun p : (((Fin n × Fin H) → Fin H) × ((Fin n × Fin H) → Fin H → ℝ)) ↦
        p.2 s (p.1 s)) = fun p ↦ ∑ l : Fin H, (if p.1 s = l then (1 : ℝ) else 0) * p.2 s l from
      funext fun p ↦ by simp]
    exact Finset.measurable_sum Finset.univ fun l _ ↦
      (Measurable.ite (MeasurableSet.preimage (measurableSet_singleton l)
        ((measurable_pi_apply s).comp measurable_fst)) measurable_const measurable_const).mul
        ((measurable_pi_apply l).comp ((measurable_pi_apply s).comp measurable_snd))
  have hψ : Measurable (fun z : τ → ℝ ↦ R *ᵥ β + z) :=
    Measurable.of_eval fun t ↦ measurable_const.add (measurable_pi_apply t)
  rw [show y_mrs = φ ∘ fun ω ↦ (fun s ↦ sel s ω, fun s l ↦ ε_pool s l ω) from
      funext fun ω ↦ funext fun s ↦ by rw [h_model ω s, selectedError_apply]; rfl,
    show r = (fun z : τ → ℝ ↦ R *ᵥ β + z) ∘ e from funext h_r_model]
  exact h_indep_e.comp hφ hψ

private lemma moments_shrinkageMixed_mrs [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    {n H : ℕ} {P : Measure Ω₀} [IsProbabilityMeasure P] {sel : (Fin n × Fin H) → Ω₀ → Fin H}
    {ε_pool : (Fin n × Fin H) → Fin H → Ω₀ → ℝ} {σ : ℝ}
    {X_mrs : Matrix (Fin n × Fin H) κ ℝ} {β : κ → ℝ} {y_mrs : Ω₀ → (Fin n × Fin H) → ℝ}
    (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s + selectedError sel ε_pool ω s)
    (h_sel_meas : ∀ s, Measurable (sel s))
    (h_indep_sel : (fun ω s ↦ sel s ω) ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
    (h_indep_eps : iIndepFun (fun p : (Fin n × Fin H) × Fin H ↦ ε_pool p.1 p.2) P)
    (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P) (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0)
    (h_var : ∀ s l, Var[ε_pool s l; P] = σ ^ 2) {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ} {v : ℝ}
    {e r : Ω₀ → τ → ℝ} (h_r_model : ∀ ω, r ω = R *ᵥ β + e ω)
    (h_e_mem : ∀ t, MemLp (fun ω ↦ e ω t) 2 P) (h_e_mean : meanVec P e = 0)
    (h_e_cov : covMatrixVec P e = (σ ^ 2) • Ω)
    (h_indep_e : (fun ω ↦ (fun s ↦ sel s ω, fun s l ↦ ε_pool s l ω)) ⟂ᵢ[P] e)
    (hX : Function.Injective X_mrs.mulVec) (hΩ : Ω.PosDef) (hv : 0 ≤ v) {G : Matrix κ κ ℝ}
    (hG : G * (gramMatrix X_mrs)⁻¹ = (gramMatrix X_mrs)⁻¹ * G) :
    meanVec P (fun ω ↦ shrinkageMixed X_mrs (y_mrs ω) R Ω v (r ω) G) =
        β + mixedCoeffMatrix X_mrs R Ω v *ᵥ ((G - 1) *ᵥ (gramMatrix X_mrs *ᵥ β)) ∧
      covMatrixVec P (fun ω ↦ shrinkageMixed X_mrs (y_mrs ω) R Ω v (r ω) G) =
        (σ ^ 2) • (mixedCoeffMatrix X_mrs R Ω v *
          (G * gramMatrix X_mrs * Gᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
          mixedCoeffMatrix X_mrs R Ω v) := by
  have hr_mean : meanVec P r = R *ᵥ β := by
    rw [funext h_r_model, meanVec_const_add (fun t ↦ (h_e_mem t).integrable one_le_two),
      h_e_mean, add_zero]
  have hr_cov : covMatrixVec P r = (σ ^ 2) • Ω := by
    rw [funext h_r_model, covMatrixVec_const_add h_e_mem, h_e_cov]
  exact ⟨meanVec_shrinkageMixed hX (memLp_mrsResponse h_model h_sel_meas h_memLp)
      (meanVec_rssResponse_of_selectedError h_model h_sel_meas h_indep_sel h_memLp h_mean)
      hΩ hv (memLp_restrictionResponse h_r_model h_e_mem) hr_mean hG,
    covMatrixVec_shrinkageMixed hX (memLp_mrsResponse h_model h_sel_meas h_memLp)
      (covMatrixVec_rssResponse_of_selectedError h_model h_sel_meas h_indep_sel h_indep_eps
        h_memLp h_mean h_var) hΩ hv (memLp_restrictionResponse h_r_model h_e_mem) hr_cov
      (indepFun_mrsResponse_restriction h_model h_r_model h_indep_e) hG⟩

end MRSHelpers

section SRL

variable {Ω₀ ι κ τ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

/-- Stochastic restricted Liu estimator
`liuOneEstimate X y d + v • S⁻¹ *ᵥ (Rᵀ *ᵥ (C *ᵥ (r - R *ᵥ liuOneEstimate X y d)))`. -/
noncomputable def srlEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ)
    (v : ℝ) (r : τ → ℝ) (d : ℝ) : κ → ℝ :=
  liuOneEstimate X y d + v • ((gramMatrix X)⁻¹ *ᵥ
    (Rᵀ *ᵥ (mixedCapacMatrix X R Ω v *ᵥ (r - R *ᵥ liuOneEstimate X y d))))

theorem srlEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ)
    (v : ℝ) (r : τ → ℝ) (d : ℝ) : srlEstimate X y R Ω v r d =
      liuOneEstimate X y d + v • ((gramMatrix X)⁻¹ *ᵥ
        (Rᵀ *ᵥ (mixedCapacMatrix X R Ω v *ᵥ (r - R *ᵥ liuOneEstimate X y d)))) := by rfl

@[simp] theorem srlEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) (d : ℝ) (j : κ) : srlEstimate X y R Ω v r d j =
      (liuOneEstimate X y d + v • ((gramMatrix X)⁻¹ *ᵥ
        (Rᵀ *ᵥ (mixedCapacMatrix X R Ω v *ᵥ (r - R *ᵥ liuOneEstimate X y d))))) j := by rfl

/-- Alternative matrix-coefficient factorization of `srlEstimate` using `mixedCoeffMatrix`. -/
theorem srlEstimate_eq_mixedCoeff_mulVec {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : ι → ℝ) (R : Matrix τ κ ℝ) {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v)
    (r : τ → ℝ) (d : ℝ) : srlEstimate X y R Ω v r d =
      mixedCoeffMatrix X R Ω v *ᵥ (liuOneMatrix X d *ᵥ (Xᵀ *ᵥ y) + v • (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r))) := by
  rw [srlEstimate_def, liuOneEstimate_def, ← shrinkageMixed_def]
  exact shrinkageMixed_eq_mixedCoeff_mulVec hX y R hΩ hv r (commute_liuOneMatrix_gram_inv hX d).eq

/-- Coordinatewise `L²(P)` membership of `srlEstimate`. -/
theorem memLp_srlEstimate [MeasurableSpace Ω₀] {P : Measure Ω₀} (X : Matrix ι κ ℝ)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) {r : Ω₀ → τ → ℝ} (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P)
    (d : ℝ) (j : κ) : MemLp (fun ω ↦ srlEstimate X (y ω) R Ω v (r ω) d j) 2 P := by
  simpa only [srlEstimate_def, liuOneEstimate_def, lsEstimate_def, multipleOlsEstimate_def,
    Matrix.mulVec_mulVec] using memLp_shrinkageMixed_of_mat X h_y_mem R Ω v h_r_mem
    (liuOneMatrix X d * ((gramMatrix X)⁻¹ * Xᵀ)) j

/-- Mean vector of `srlEstimate` under full column rank and compatible stochastic
restrictions. -/
theorem meanVec_srlEstimate [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {y : Ω₀ → ι → ℝ}
    (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ} (h_y_mean : meanVec P y = X *ᵥ β)
    {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_mean : meanVec P r = R *ᵥ β) (d : ℝ) :
    meanVec P (fun ω ↦ srlEstimate X (y ω) R Ω v (r ω) d) =
      β + mixedCoeffMatrix X R Ω v *ᵥ ((liuOneMatrix X d - 1) *ᵥ (gramMatrix X *ᵥ β)) := by
  simp_rw [srlEstimate_def, liuOneEstimate_def, ← shrinkageMixed_def]
  exact meanVec_shrinkageMixed hX h_y_mem h_y_mean hΩ hv h_r_mem h_r_mean
    (commute_liuOneMatrix_gram_inv hX d).eq

/-- Covariance matrix of `srlEstimate` for independent `y` and `r`. -/
theorem covMatrixVec_srlEstimate [MeasurableSpace Ω₀] [DecidableEq ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {σ : ℝ}
    (h_y_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) {R : Matrix τ κ ℝ}
    {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_cov : covMatrixVec P r = (σ ^ 2) • Ω)
    (h_indep : y ⟂ᵢ[P] r) (d : ℝ) : covMatrixVec P (fun ω ↦ srlEstimate X (y ω) R Ω v (r ω) d) =
      (σ ^ 2) • (mixedCoeffMatrix X R Ω v * (liuOneMatrix X d * gramMatrix X *
        (liuOneMatrix X d)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) * mixedCoeffMatrix X R Ω v) := by
  simp_rw [srlEstimate_def, liuOneEstimate_def, ← shrinkageMixed_def]
  exact covMatrixVec_shrinkageMixed hX h_y_mem h_y_cov hΩ hv h_r_mem h_r_cov h_indep
    (commute_liuOneMatrix_gram_inv hX d).eq

/-- Mean vector and covariance matrix of `srlEstimate` for independent `y` and `r`. -/
theorem moments_srl_rss [MeasurableSpace Ω₀] [DecidableEq ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ}
    (h_y_mean : meanVec P y = X *ᵥ β) {σ : ℝ}
    (h_y_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) {R : Matrix τ κ ℝ}
    {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_mean : meanVec P r = R *ᵥ β)
    (h_r_cov : covMatrixVec P r = (σ ^ 2) • Ω) (h_indep : y ⟂ᵢ[P] r) (d : ℝ) :
    meanVec P (fun ω ↦ srlEstimate X (y ω) R Ω v (r ω) d) =
        β + mixedCoeffMatrix X R Ω v *ᵥ ((liuOneMatrix X d - 1) *ᵥ (gramMatrix X *ᵥ β)) ∧
      covMatrixVec P (fun ω ↦ srlEstimate X (y ω) R Ω v (r ω) d) =
        (σ ^ 2) • (mixedCoeffMatrix X R Ω v * (liuOneMatrix X d * gramMatrix X *
          (liuOneMatrix X d)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) * mixedCoeffMatrix X R Ω v) :=
  ⟨meanVec_srlEstimate hX h_y_mem h_y_mean hΩ hv h_r_mem h_r_mean d,
    covMatrixVec_srlEstimate hX h_y_mem h_y_cov hΩ hv h_r_mem h_r_cov h_indep d⟩

end SRL

/-! ### 7. SRR Estimator and Finite-Sample Moments -/

section SRR

variable {Ω₀ ι κ τ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

/-- Stochastic restricted ridge estimator
`ridgeEstimate X y k + v • S⁻¹ *ᵥ (Rᵀ *ᵥ (C *ᵥ (r - R *ᵥ ridgeEstimate X y k)))`. -/
noncomputable def srrEstimate (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ)
    (v : ℝ) (r : τ → ℝ) (k : ℝ) : κ → ℝ :=
  ridgeEstimate X y k + v • ((gramMatrix X)⁻¹ *ᵥ
    (Rᵀ *ᵥ (mixedCapacMatrix X R Ω v *ᵥ (r - R *ᵥ ridgeEstimate X y k))))

theorem srrEstimate_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ) (Ω : Matrix τ τ ℝ)
    (v : ℝ) (r : τ → ℝ) (k : ℝ) : srrEstimate X y R Ω v r k =
      ridgeEstimate X y k + v • ((gramMatrix X)⁻¹ *ᵥ
        (Rᵀ *ᵥ (mixedCapacMatrix X R Ω v *ᵥ (r - R *ᵥ ridgeEstimate X y k)))) := by rfl

@[simp] theorem srrEstimate_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) (r : τ → ℝ) (k : ℝ) (j : κ) : srrEstimate X y R Ω v r k j =
      (ridgeEstimate X y k + v • ((gramMatrix X)⁻¹ *ᵥ
        (Rᵀ *ᵥ (mixedCapacMatrix X R Ω v *ᵥ (r - R *ᵥ ridgeEstimate X y k))))) j := by rfl

/-- Alternative matrix-coefficient factorization of `srrEstimate` using `mixedCoeffMatrix`. -/
theorem srrEstimate_eq_mixedCoeff_mulVec {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : ι → ℝ) (R : Matrix τ κ ℝ) {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v)
    (r : τ → ℝ) {k : ℝ} (hk : 0 ≤ k) : srrEstimate X y R Ω v r k = mixedCoeffMatrix X R Ω v *ᵥ
      (ridgeShrinkageMatrix X k *ᵥ (Xᵀ *ᵥ y) + v • (Rᵀ *ᵥ (Ω⁻¹ *ᵥ r))) := by
  rw [srrEstimate_def, ridgeEstimate_eq_shrinkage_mulVec hX y hk, ← shrinkageMixed_def]
  exact shrinkageMixed_eq_mixedCoeff_mulVec hX y R hΩ hv r
    (commute_ridgeShrinkageMatrix_gram_inv hX hk).eq

/-- Coordinatewise `L²(P)` membership of `srrEstimate`. -/
theorem memLp_srrEstimate [MeasurableSpace Ω₀] {P : Measure Ω₀} (X : Matrix ι κ ℝ)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) (R : Matrix τ κ ℝ)
    (Ω : Matrix τ τ ℝ) (v : ℝ) {r : Ω₀ → τ → ℝ} (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P)
    (k : ℝ) (j : κ) : MemLp (fun ω ↦ srrEstimate X (y ω) R Ω v (r ω) k j) 2 P := by
  simpa only [srrEstimate_def, ridgeEstimate_def, Matrix.mulVec_mulVec] using
    memLp_shrinkageMixed_of_mat X h_y_mem R Ω v h_r_mem ((gramMatrix X + k • 1)⁻¹ * Xᵀ) j

/-- Mean vector of `srrEstimate` under full column rank and compatible stochastic restrictions. -/
theorem meanVec_srrEstimate [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) {y : Ω₀ → ι → ℝ}
    (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ} (h_y_mean : meanVec P y = X *ᵥ β)
    {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_mean : meanVec P r = R *ᵥ β) {k : ℝ}
    (hk : 0 ≤ k) : meanVec P (fun ω ↦ srrEstimate X (y ω) R Ω v (r ω) k) =
      β + mixedCoeffMatrix X R Ω v *ᵥ ((ridgeShrinkageMatrix X k - 1) *ᵥ (gramMatrix X *ᵥ β)) := by
  simp_rw [srrEstimate_def, ridgeEstimate_eq_shrinkage_mulVec hX _ hk, ← shrinkageMixed_def]
  exact meanVec_shrinkageMixed hX h_y_mem h_y_mean hΩ hv h_r_mem h_r_mean
    (commute_ridgeShrinkageMatrix_gram_inv hX hk).eq

/-- Covariance matrix of `srrEstimate` for independent `y` and `r`. -/
theorem covMatrixVec_srrEstimate [MeasurableSpace Ω₀] [DecidableEq ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {σ : ℝ}
    (h_y_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) {R : Matrix τ κ ℝ}
    {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_cov : covMatrixVec P r = (σ ^ 2) • Ω)
    (h_indep : y ⟂ᵢ[P] r) {k : ℝ} (hk : 0 ≤ k) :
    covMatrixVec P (fun ω ↦ srrEstimate X (y ω) R Ω v (r ω) k) =
      (σ ^ 2) • (mixedCoeffMatrix X R Ω v * (ridgeShrinkageMatrix X k * gramMatrix X *
        (ridgeShrinkageMatrix X k)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) * mixedCoeffMatrix X R Ω v) := by
  simp_rw [srrEstimate_def, ridgeEstimate_eq_shrinkage_mulVec hX _ hk, ← shrinkageMixed_def]
  exact covMatrixVec_shrinkageMixed hX h_y_mem h_y_cov hΩ hv h_r_mem h_r_cov h_indep
    (commute_ridgeShrinkageMatrix_gram_inv hX hk).eq

/-- Mean vector and covariance matrix of `srrEstimate` for independent `y` and `r`. -/
theorem moments_srr_rss [MeasurableSpace Ω₀] [DecidableEq ι] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    {y : Ω₀ → ι → ℝ} (h_y_mem : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) {β : κ → ℝ}
    (h_y_mean : meanVec P y = X *ᵥ β) {σ : ℝ}
    (h_y_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix ι ι ℝ)) {R : Matrix τ κ ℝ}
    {Ω : Matrix τ τ ℝ} (hΩ : Ω.PosDef) {v : ℝ} (hv : 0 ≤ v) {r : Ω₀ → τ → ℝ}
    (h_r_mem : ∀ t, MemLp (fun ω ↦ r ω t) 2 P) (h_r_mean : meanVec P r = R *ᵥ β)
    (h_r_cov : covMatrixVec P r = (σ ^ 2) • Ω) (h_indep : y ⟂ᵢ[P] r) {k : ℝ} (hk : 0 ≤ k) :
    meanVec P (fun ω ↦ srrEstimate X (y ω) R Ω v (r ω) k) = β + mixedCoeffMatrix X R Ω v *ᵥ
          ((ridgeShrinkageMatrix X k - 1) *ᵥ (gramMatrix X *ᵥ β)) ∧
      covMatrixVec P (fun ω ↦ srrEstimate X (y ω) R Ω v (r ω) k) =
        (σ ^ 2) • (mixedCoeffMatrix X R Ω v * (ridgeShrinkageMatrix X k * gramMatrix X *
          (ridgeShrinkageMatrix X k)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) * mixedCoeffMatrix X R Ω v) :=
  ⟨meanVec_srrEstimate hX h_y_mem h_y_mean hΩ hv h_r_mem h_r_mean hk,
    covMatrixVec_srrEstimate hX h_y_mem h_y_cov hΩ hv h_r_mem h_r_cov h_indep hk⟩

end SRR

section MRSRestrictedMoments

variable {Ω₀ κ τ : Type*} [MeasurableSpace Ω₀] [Fintype κ] [DecidableEq κ] [Fintype τ]
  [DecidableEq τ] {n H : ℕ} {P : Measure Ω₀} [IsProbabilityMeasure P]
  {sel : (Fin n × Fin H) → Ω₀ → Fin H} {ε_pool : (Fin n × Fin H) → Fin H → Ω₀ → ℝ} {σ : ℝ}
  {X_mrs : Matrix (Fin n × Fin H) κ ℝ} {β : κ → ℝ} {y_mrs : Ω₀ → (Fin n × Fin H) → ℝ}
  (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s + selectedError sel ε_pool ω s)
  (h_sel_meas : ∀ s, Measurable (sel s))
  (h_indep_sel : (fun ω s ↦ sel s ω) ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
  (h_indep_eps : iIndepFun (fun p : (Fin n × Fin H) × Fin H ↦ ε_pool p.1 p.2) P)
  (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P) (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0)
  (h_var : ∀ s l, Var[ε_pool s l; P] = σ ^ 2) {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ} {v : ℝ}
  {e r : Ω₀ → τ → ℝ} (h_r_model : ∀ ω, r ω = R *ᵥ β + e ω)
  (h_e_mem : ∀ t, MemLp (fun ω ↦ e ω t) 2 P) (h_e_mean : meanVec P e = 0)
  (h_e_cov : covMatrixVec P e = (σ ^ 2) • Ω)
  (h_indep_e : (fun ω ↦ (fun s ↦ sel s ω, fun s l ↦ ε_pool s l ω)) ⟂ᵢ[P] e)
  (hX : Function.Injective X_mrs.mulVec) (hΩ : Ω.PosDef) (hv : 0 ≤ v)

include h_model h_sel_meas h_indep_sel h_indep_eps h_memLp h_mean h_var h_r_model h_e_mem
  h_e_mean h_e_cov h_indep_e hX hΩ hv

/-- MRS/MMR concomitant unbiasedness and covariance matrix of `weightedMixedEstimate`. -/
theorem moments_mixed_mrs :
    meanVec P (fun ω ↦ weightedMixedEstimate X_mrs (y_mrs ω) R Ω v (r ω)) = β ∧
      covMatrixVec P (fun ω ↦ weightedMixedEstimate X_mrs (y_mrs ω) R Ω v (r ω)) =
        (σ ^ 2) • (mixedCoeffMatrix X_mrs R Ω v *
          (gramMatrix X_mrs + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
          mixedCoeffMatrix X_mrs R Ω v) := by
  have h := moments_shrinkageMixed_mrs h_model h_sel_meas h_indep_sel h_indep_eps h_memLp
    h_mean h_var h_r_model h_e_mem h_e_mean h_e_cov h_indep_e hX hΩ hv (G := 1) (by simp)
  rw [← weightedMixed_fun_eq_shrinkageMixed_one hX y_mrs R hΩ hv r, sub_self,
    Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one] at h
  exact h

/-- MRS/MMR concomitant specialization of `moments_srl_rss`. -/
theorem moments_srl_mrs (d : ℝ) :
    meanVec P (fun ω ↦ srlEstimate X_mrs (y_mrs ω) R Ω v (r ω) d) =
        β + mixedCoeffMatrix X_mrs R Ω v *ᵥ
          ((liuOneMatrix X_mrs d - 1) *ᵥ (gramMatrix X_mrs *ᵥ β)) ∧
      covMatrixVec P (fun ω ↦ srlEstimate X_mrs (y_mrs ω) R Ω v (r ω) d) =
        (σ ^ 2) • (mixedCoeffMatrix X_mrs R Ω v * (liuOneMatrix X_mrs d * gramMatrix X_mrs *
          (liuOneMatrix X_mrs d)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
          mixedCoeffMatrix X_mrs R Ω v) := by
  simp_rw [srlEstimate_def, liuOneEstimate_def, ← shrinkageMixed_def]
  exact moments_shrinkageMixed_mrs h_model h_sel_meas h_indep_sel h_indep_eps h_memLp h_mean h_var
    h_r_model h_e_mem h_e_mean h_e_cov h_indep_e hX hΩ hv (commute_liuOneMatrix_gram_inv hX d).eq

/-- MRS/MMR concomitant specialization of `moments_srr_rss`. -/
theorem moments_srr_mrs {k : ℝ} (hk : 0 ≤ k) :
    meanVec P (fun ω ↦ srrEstimate X_mrs (y_mrs ω) R Ω v (r ω) k) =
        β + mixedCoeffMatrix X_mrs R Ω v *ᵥ
          ((ridgeShrinkageMatrix X_mrs k - 1) *ᵥ (gramMatrix X_mrs *ᵥ β)) ∧
      covMatrixVec P (fun ω ↦ srrEstimate X_mrs (y_mrs ω) R Ω v (r ω) k) =
        (σ ^ 2) • (mixedCoeffMatrix X_mrs R Ω v * (ridgeShrinkageMatrix X_mrs k * gramMatrix X_mrs *
          (ridgeShrinkageMatrix X_mrs k)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
          mixedCoeffMatrix X_mrs R Ω v) := by
  simp_rw [srrEstimate_def, ridgeEstimate_eq_shrinkage_mulVec hX _ hk, ← shrinkageMixed_def]
  exact moments_shrinkageMixed_mrs h_model h_sel_meas h_indep_sel h_indep_eps h_memLp h_mean h_var
    h_r_model h_e_mem h_e_mean h_e_cov h_indep_e hX hΩ hv
    (commute_ridgeShrinkageMatrix_gram_inv hX hk).eq

end MRSRestrictedMoments

section MRSConcomitantRestrictedMoments

variable {Ω₀ κ τ : Type*} [MeasurableSpace Ω₀] [Fintype κ] [DecidableEq κ] [Fintype τ]
  [DecidableEq τ] {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ) {P : Measure Ω₀}
  [IsProbabilityMeasure P] {R₀ : Ω₀ → Fin n → Fin H → Fin K → Fin H → ℝ}
  {ε_pool : (Fin n × Fin H) → Fin H → Ω₀ → ℝ} {σ : ℝ} {X_mrs : Matrix (Fin n × Fin H) κ ℝ}
  {β : κ → ℝ} {y_mrs : Ω₀ → (Fin n × Fin H) → ℝ}
  (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s +
    selectedError (fun s ω ↦ mrsConcomitantSelection c η (R₀ ω) s.1 s.2) ε_pool ω s)
  (hR₀ : ∀ j r k l, Measurable (fun ω ↦ R₀ ω j r k l))
  (h_indep_R₀ : R₀ ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
  (h_indep_eps : iIndepFun (fun p : (Fin n × Fin H) × Fin H ↦ ε_pool p.1 p.2) P)
  (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P) (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0)
  (h_var : ∀ s l, Var[ε_pool s l; P] = σ ^ 2) {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ} {v : ℝ}
  {e r : Ω₀ → τ → ℝ} (h_r_model : ∀ ω, r ω = R *ᵥ β + e ω)
  (h_e_mem : ∀ t, MemLp (fun ω ↦ e ω t) 2 P) (h_e_mean : meanVec P e = 0)
  (h_e_cov : covMatrixVec P e = (σ ^ 2) • Ω)
  (h_indep_e : (fun ω ↦ (R₀ ω, fun s l ↦ ε_pool s l ω)) ⟂ᵢ[P] e)
  (hX : Function.Injective X_mrs.mulVec) (hΩ : Ω.PosDef) (hv : 0 ≤ v)

include h_model hR₀ h_indep_R₀ h_indep_eps h_memLp h_mean h_var h_r_model h_e_mem h_e_mean
  h_e_cov h_indep_e hX hΩ hv

/-- End-to-end unbiasedness and covariance matrix of `weightedMixedEstimate` under concrete DPS
MRS concomitant selection. -/
theorem moments_mixed_mrsConcomitant :
    meanVec P (fun ω ↦ weightedMixedEstimate X_mrs (y_mrs ω) R Ω v (r ω)) = β ∧
      covMatrixVec P (fun ω ↦ weightedMixedEstimate X_mrs (y_mrs ω) R Ω v (r ω)) =
        (σ ^ 2) • (mixedCoeffMatrix X_mrs R Ω v *
          (gramMatrix X_mrs + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
          mixedCoeffMatrix X_mrs R Ω v) :=
  moments_mixed_mrs h_model (measurable_mrsConcomitantSelection c η hR₀)
    (indepFun_mrsConcomitantSelection c η h_indep_R₀) h_indep_eps h_memLp h_mean h_var h_r_model
    h_e_mem h_e_mean h_e_cov (indepFun_mrsConcomitantSelection_prod c η h_indep_e) hX hΩ hv

/-- End-to-end mean vector and covariance matrix of `srlEstimate` under concrete DPS MRS
concomitant selection. -/
theorem moments_srl_mrsConcomitant (d : ℝ) :
    meanVec P (fun ω ↦ srlEstimate X_mrs (y_mrs ω) R Ω v (r ω) d) =
        β + mixedCoeffMatrix X_mrs R Ω v *ᵥ
          ((liuOneMatrix X_mrs d - 1) *ᵥ (gramMatrix X_mrs *ᵥ β)) ∧
      covMatrixVec P (fun ω ↦ srlEstimate X_mrs (y_mrs ω) R Ω v (r ω) d) =
        (σ ^ 2) • (mixedCoeffMatrix X_mrs R Ω v * (liuOneMatrix X_mrs d * gramMatrix X_mrs *
          (liuOneMatrix X_mrs d)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
          mixedCoeffMatrix X_mrs R Ω v) :=
  moments_srl_mrs h_model (measurable_mrsConcomitantSelection c η hR₀)
    (indepFun_mrsConcomitantSelection c η h_indep_R₀) h_indep_eps h_memLp h_mean h_var h_r_model
    h_e_mem h_e_mean h_e_cov (indepFun_mrsConcomitantSelection_prod c η h_indep_e) hX hΩ hv d

/-- End-to-end mean vector and covariance matrix of `srrEstimate` under concrete DPS MRS
concomitant selection. -/
theorem moments_srr_mrsConcomitant {k : ℝ} (hk : 0 ≤ k) :
    meanVec P (fun ω ↦ srrEstimate X_mrs (y_mrs ω) R Ω v (r ω) k) =
        β + mixedCoeffMatrix X_mrs R Ω v *ᵥ
          ((ridgeShrinkageMatrix X_mrs k - 1) *ᵥ (gramMatrix X_mrs *ᵥ β)) ∧
      covMatrixVec P (fun ω ↦ srrEstimate X_mrs (y_mrs ω) R Ω v (r ω) k) =
        (σ ^ 2) • (mixedCoeffMatrix X_mrs R Ω v * (ridgeShrinkageMatrix X_mrs k * gramMatrix X_mrs *
          (ridgeShrinkageMatrix X_mrs k)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
          mixedCoeffMatrix X_mrs R Ω v) :=
  moments_srr_mrs h_model (measurable_mrsConcomitantSelection c η hR₀)
    (indepFun_mrsConcomitantSelection c η h_indep_R₀) h_indep_eps h_memLp h_mean h_var h_r_model
    h_e_mem h_e_mean h_e_cov (indepFun_mrsConcomitantSelection_prod c η h_indep_e) hX hΩ hv hk

end MRSConcomitantRestrictedMoments

section MMRConcomitantRestrictedMoments

variable {Ω₀ κ τ : Type*} [MeasurableSpace Ω₀] [Fintype κ] [DecidableEq κ] [Fintype τ]
  [DecidableEq τ] {n H K : ℕ} [NeZero H] (c : ℝ) (η : Fin K → ℝ) {P : Measure Ω₀}
  [IsProbabilityMeasure P] {R₀ : Ω₀ → Fin n → Fin H → Fin K → Fin H → ℝ}
  {ε_pool : (Fin n × Fin H) → Fin H → Ω₀ → ℝ} {σ : ℝ} {X_mrs : Matrix (Fin n × Fin H) κ ℝ}
  {β : κ → ℝ} {y_mrs : Ω₀ → (Fin n × Fin H) → ℝ}
  (h_model : ∀ ω s, y_mrs ω s = (X_mrs *ᵥ β) s +
    selectedError (fun s ω ↦ mmrConcomitantSelection c η (R₀ ω) s.1 s.2) ε_pool ω s)
  (hR₀ : ∀ j r k l, Measurable (fun ω ↦ R₀ ω j r k l))
  (h_indep_R₀ : R₀ ⟂ᵢ[P] (fun ω s l ↦ ε_pool s l ω))
  (h_indep_eps : iIndepFun (fun p : (Fin n × Fin H) × Fin H ↦ ε_pool p.1 p.2) P)
  (h_memLp : ∀ s l, MemLp (ε_pool s l) 2 P) (h_mean : ∀ s l, ∫ ω, ε_pool s l ω ∂P = 0)
  (h_var : ∀ s l, Var[ε_pool s l; P] = σ ^ 2) {R : Matrix τ κ ℝ} {Ω : Matrix τ τ ℝ} {v : ℝ}
  {e r : Ω₀ → τ → ℝ} (h_r_model : ∀ ω, r ω = R *ᵥ β + e ω)
  (h_e_mem : ∀ t, MemLp (fun ω ↦ e ω t) 2 P) (h_e_mean : meanVec P e = 0)
  (h_e_cov : covMatrixVec P e = (σ ^ 2) • Ω)
  (h_indep_e : (fun ω ↦ (R₀ ω, fun s l ↦ ε_pool s l ω)) ⟂ᵢ[P] e)
  (hX : Function.Injective X_mrs.mulVec) (hΩ : Ω.PosDef) (hv : 0 ≤ v)

include h_model hR₀ h_indep_R₀ h_indep_eps h_memLp h_mean h_var h_r_model h_e_mem h_e_mean
  h_e_cov h_indep_e hX hΩ hv

/-- End-to-end unbiasedness and covariance matrix of `weightedMixedEstimate` under concrete DPS
MMR concomitant selection. -/
theorem moments_mixed_mmrConcomitant :
    meanVec P (fun ω ↦ weightedMixedEstimate X_mrs (y_mrs ω) R Ω v (r ω)) = β ∧
      covMatrixVec P (fun ω ↦ weightedMixedEstimate X_mrs (y_mrs ω) R Ω v (r ω)) =
        (σ ^ 2) • (mixedCoeffMatrix X_mrs R Ω v *
          (gramMatrix X_mrs + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
          mixedCoeffMatrix X_mrs R Ω v) :=
  moments_mixed_mrs h_model (measurable_mmrConcomitantSelection c η hR₀)
    (indepFun_mmrConcomitantSelection c η h_indep_R₀) h_indep_eps h_memLp h_mean h_var h_r_model
    h_e_mem h_e_mean h_e_cov (indepFun_mmrConcomitantSelection_prod c η h_indep_e) hX hΩ hv

/-- End-to-end mean vector and covariance matrix of `srlEstimate` under concrete DPS MMR
concomitant selection. -/
theorem moments_srl_mmrConcomitant (d : ℝ) :
    meanVec P (fun ω ↦ srlEstimate X_mrs (y_mrs ω) R Ω v (r ω) d) =
        β + mixedCoeffMatrix X_mrs R Ω v *ᵥ
          ((liuOneMatrix X_mrs d - 1) *ᵥ (gramMatrix X_mrs *ᵥ β)) ∧
      covMatrixVec P (fun ω ↦ srlEstimate X_mrs (y_mrs ω) R Ω v (r ω) d) =
        (σ ^ 2) • (mixedCoeffMatrix X_mrs R Ω v * (liuOneMatrix X_mrs d * gramMatrix X_mrs *
          (liuOneMatrix X_mrs d)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
          mixedCoeffMatrix X_mrs R Ω v) :=
  moments_srl_mrs h_model (measurable_mmrConcomitantSelection c η hR₀)
    (indepFun_mmrConcomitantSelection c η h_indep_R₀) h_indep_eps h_memLp h_mean h_var h_r_model
    h_e_mem h_e_mean h_e_cov (indepFun_mmrConcomitantSelection_prod c η h_indep_e) hX hΩ hv d

/-- End-to-end mean vector and covariance matrix of `srrEstimate` under concrete DPS MMR
concomitant selection. -/
theorem moments_srr_mmrConcomitant {k : ℝ} (hk : 0 ≤ k) :
    meanVec P (fun ω ↦ srrEstimate X_mrs (y_mrs ω) R Ω v (r ω) k) =
        β + mixedCoeffMatrix X_mrs R Ω v *ᵥ
          ((ridgeShrinkageMatrix X_mrs k - 1) *ᵥ (gramMatrix X_mrs *ᵥ β)) ∧
      covMatrixVec P (fun ω ↦ srrEstimate X_mrs (y_mrs ω) R Ω v (r ω) k) =
        (σ ^ 2) • (mixedCoeffMatrix X_mrs R Ω v * (ridgeShrinkageMatrix X_mrs k * gramMatrix X_mrs *
          (ridgeShrinkageMatrix X_mrs k)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
          mixedCoeffMatrix X_mrs R Ω v) :=
  moments_srr_mrs h_model (measurable_mmrConcomitantSelection c η hR₀)
    (indepFun_mmrConcomitantSelection c η h_indep_R₀) h_indep_eps h_memLp h_mean h_var h_r_model
    h_e_mem h_e_mean h_e_cov (indepFun_mmrConcomitantSelection_prod c η h_indep_e) hX hΩ hv hk

end MMRConcomitantRestrictedMoments

/-! ### 8. Joint Non-Vacuity Witness -/

section JointWitness

/-- Joint non-vacuity witness on `ι = Fin 3`, `κ = Fin 2`, `τ = Fin 1` under
`P = (Measure.pi fun _ : Fin 3 ↦ fairBoolMeasure).prod fairBoolMeasure`, inhabiting all standing
hypotheses and verifying the weighted mixed, SRL, and SRR moment identities jointly. -/
theorem exists_stochasticRestricted_joint_witness :
    let P : Measure ((Fin 3 → Bool) × Bool) :=
      (Measure.pi fun _ : Fin 3 ↦ fairBoolMeasure).prod fairBoolMeasure
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1], ![1, 2]]
    let R : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, -2]]
    let Ω : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let v : ℝ := 1 / 2; let σ : ℝ := 1; let k : ℝ := 1; let d : ℝ := 1 / 2
    let β : Fin 2 → ℝ := ![1, 2]
    let y : (Fin 3 → Bool) × Bool → Fin 3 → ℝ := fun ω i ↦ (X *ᵥ β) i + rademacherBool (ω.1 i)
    let r : (Fin 3 → Bool) × Bool → Fin 1 → ℝ :=
      fun ω t ↦ (R *ᵥ β) t + Real.sqrt 2 * rademacherBool ω.2
    Function.Injective X.mulVec ∧ Ω.PosDef ∧ (0 < v ∧ v ≤ 1) ∧ 0 ≤ k ∧ y ⟂ᵢ[P] r ∧
      meanVec P y = X *ᵥ β ∧ covMatrixVec P y = (σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
      meanVec P r = R *ᵥ β ∧ covMatrixVec P r = (σ ^ 2) • Ω ∧
      (∀ ω β₀, IsMinOn (mixedPenalizedObjective X (y ω) R Ω v (r ω) (by
        have h : Ω = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          ext i j; fin_cases i; fin_cases j; simp [Ω]
        rw [h]; exact Matrix.PosDef.one.smul (by norm_num))) Set.univ β₀ ↔
        β₀ = weightedMixedEstimate X (y ω) R Ω v (r ω)) ∧
      (meanVec P (fun ω ↦ weightedMixedEstimate X (y ω) R Ω v (r ω)) = β ∧
        covMatrixVec P (fun ω ↦ weightedMixedEstimate X (y ω) R Ω v (r ω)) =
          (σ ^ 2) • (mixedCoeffMatrix X R Ω v * (gramMatrix X + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
            mixedCoeffMatrix X R Ω v)) ∧
      (meanVec P (fun ω ↦ srlEstimate X (y ω) R Ω v (r ω) d) =
        β + mixedCoeffMatrix X R Ω v *ᵥ ((liuOneMatrix X d - 1) *ᵥ (gramMatrix X *ᵥ β)) ∧
        covMatrixVec P (fun ω ↦ srlEstimate X (y ω) R Ω v (r ω) d) =
          (σ ^ 2) • (mixedCoeffMatrix X R Ω v * (liuOneMatrix X d * gramMatrix X *
            (liuOneMatrix X d)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) * mixedCoeffMatrix X R Ω v)) ∧
      (meanVec P (fun ω ↦ srrEstimate X (y ω) R Ω v (r ω) k) =
        β + mixedCoeffMatrix X R Ω v *ᵥ ((ridgeShrinkageMatrix X k - 1) *ᵥ (gramMatrix X *ᵥ β)) ∧
        covMatrixVec P (fun ω ↦ srrEstimate X (y ω) R Ω v (r ω) k) =
          (σ ^ 2) • (mixedCoeffMatrix X R Ω v * (ridgeShrinkageMatrix X k * gramMatrix X *
            (ridgeShrinkageMatrix X k)ᵀ + v ^ 2 • (Rᵀ * Ω⁻¹ * R)) *
            mixedCoeffMatrix X R Ω v)) := by
  intro P X R Ω v σ k d β y r
  have hX : Function.Injective X.mulVec := fun a b hab ↦ by
    have h0 := congrFun hab 0; have h1 := congrFun hab 1
    simp only [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext j; fin_cases j <;> (dsimp; linarith)
  have hΩ_eq : Ω = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Ω]
  have hΩ : Ω.PosDef := by rw [hΩ_eq]; exact Matrix.PosDef.one.smul (by norm_num)
  have hv_pos : 0 < v ∧ v ≤ 1 := by norm_num [v]
  have hk : 0 ≤ k := by norm_num [k]
  let P₁ : Measure (Fin 3 → Bool) := Measure.pi fun _ ↦ fairBoolMeasure
  have hfst : MeasurePreserving Prod.fst P P₁ := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd P fairBoolMeasure := measurePreserving_snd
  have hmp (i : Fin 3) : MeasurePreserving (fun ω : (Fin 3 → Bool) × Bool ↦ ω.1 i) P
      fairBoolMeasure := (measurePreserving_eval (fun _ ↦ fairBoolMeasure) i).comp hfst
  let u : Fin 3 → (Fin 3 → Bool) × Bool → ℝ := fun i ω ↦ rademacherBool (ω.1 i)
  have hu_mem (i : Fin 3) : MemLp (u i) 2 P := memLp_rademacherBool.comp_measurePreserving (hmp i)
  have hu_mean (i : Fin 3) : ∫ ω, u i ω ∂P = 0 := by
    have h := integral_rademacherBool
    rwa [← (hmp i).map_eq, integral_map (hmp i).measurable.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable] at h
  have hu_var (i : Fin 3) : Var[u i; P] = 1 := by
    rw [show u i = fun ω ↦ rademacherBool (ω.1 i) from rfl,
      (hmp i).variance_fun_comp Measurable.of_discrete.aemeasurable, variance_rademacherBool]
  have hu_ind : iIndepFun u P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    have hu₁ : iIndepFun (fun (i : Fin 3) (x : Fin 3 → Bool) ↦ rademacherBool (x i)) P₁ :=
      iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable
    have hm (i : Fin 3) (hi : i ∈ S) :
        MeasurableSet ((fun x : Fin 3 → Bool ↦ rademacherBool (x i)) ⁻¹' sets i) :=
      (Measurable.of_discrete.comp (measurable_pi_apply i)) (hsets i hi)
    rw [show (⋂ i ∈ S, u i ⁻¹' sets i) = Prod.fst ⁻¹'
        (⋂ i ∈ S, (fun x : Fin 3 → Bool ↦ rademacherBool (x i)) ⁻¹' sets i) by ext ω; simp [u],
      hfst.measure_preimage (MeasurableSet.iInter fun i ↦
        MeasurableSet.iInter fun hi ↦ hm i hi).nullMeasurableSet,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hu₁) S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simpa [u, Set.preimage_preimage] using (hfst.measure_preimage (hm i hi).nullMeasurableSet).symm
  have hy_mem (i : Fin 3) : MemLp (fun ω ↦ y ω i) 2 P := (memLp_const _).add (hu_mem i)
  have hy_mean : meanVec P y = X *ᵥ β := by
    rw [show y = fun ω ↦ X *ᵥ β + fun i ↦ u i ω from rfl,
      meanVec_const_add (fun i ↦ (hu_mem i).integrable one_le_two),
      show meanVec P (fun ω i ↦ u i ω) = 0 from by ext i; simp [hu_mean], add_zero]
  have hy_cov : covMatrixVec P y = (σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [show y = fun ω ↦ X *ᵥ β + fun i ↦ u i ω from rfl, covMatrixVec_const_add hu_mem]
    ext i j; rw [covMatrixVec_apply hu_mem i j, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, mul_one, covariance_self (hu_mem i).aemeasurable,
        hu_var i]; norm_num [σ]
    · rw [Matrix.one_apply_ne hij, mul_zero]
      exact (hu_ind.indepFun hij).covariance_eq_zero (hu_mem i) (hu_mem j)
  let e₀ : (Fin 3 → Bool) × Bool → ℝ := fun ω ↦ Real.sqrt 2 * rademacherBool ω.2
  have he₀_mem : MemLp e₀ 2 P :=
    (memLp_rademacherBool.comp_measurePreserving hsnd).const_mul (Real.sqrt 2)
  have he₀_mean : ∫ ω, e₀ ω ∂P = 0 := by
    have h := integral_rademacherBool
    rw [← hsnd.map_eq, integral_map hsnd.measurable.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable] at h
    simp only [e₀, integral_const_mul, h, mul_zero]
  have hr_mem (t : Fin 1) : MemLp (fun ω ↦ r ω t) 2 P := (memLp_const _).add he₀_mem
  have hr_mean : meanVec P r = R *ᵥ β := by
    rw [show r = fun ω ↦ R *ᵥ β + fun _ ↦ e₀ ω from rfl,
      meanVec_const_add (fun _ ↦ he₀_mem.integrable one_le_two),
      show meanVec P (fun ω _ ↦ e₀ ω) = 0 from by ext t; simp [he₀_mean], add_zero]
  have hr_cov : covMatrixVec P r = (σ ^ 2) • Ω := by
    have he₀_var : Var[e₀; P] = 2 := by
      rw [show e₀ = Real.sqrt 2 • (fun ω : (Fin 3 → Bool) × Bool ↦ rademacherBool ω.2) from rfl,
        variance_smul, hsnd.variance_fun_comp Measurable.of_discrete.aemeasurable,
        variance_rademacherBool, mul_one, Real.sq_sqrt (by norm_num)]
    have h0 : covMatrixVec P (fun ω (_ : Fin 1) ↦ e₀ ω) 0 0 = 2 := by
      rw [covMatrixVec_apply (fun _ ↦ he₀_mem) 0 0, covariance_self he₀_mem.aemeasurable, he₀_var]
    rw [show r = fun ω ↦ R *ᵥ β + fun _ ↦ e₀ ω from rfl, covMatrixVec_const_add fun _ ↦ he₀_mem]
    ext i j; fin_cases i; fin_cases j
    change covMatrixVec P (fun ω _ ↦ e₀ ω) 0 0 = (σ ^ 2 • Ω) 0 0; rw [h0, hΩ_eq]; simp [σ]
  have hind : y ⟂ᵢ[P] r := indepFun_prod
    (Measurable.of_eval fun i ↦ measurable_const.add
      (Measurable.of_discrete.comp (measurable_pi_apply i)))
    (Measurable.of_eval fun _ ↦ measurable_const.add (Measurable.of_discrete.const_mul _))
  exact ⟨hX, hΩ, hv_pos, hk, hind, hy_mean, hy_cov, hr_mean, hr_cov,
    fun ω β₀ ↦ isMinOn_mixedPenalizedObjective_iff hX (y ω) R _ hv_pos.1.le (r ω) β₀,
    moments_mixed_rss hX hy_mem hy_mean hy_cov hΩ hv_pos.1.le hr_mem hr_mean hr_cov hind,
    moments_srl_rss hX hy_mem hy_mean hy_cov hΩ hv_pos.1.le hr_mem hr_mean hr_cov hind d,
    moments_srr_rss hX hy_mem hy_mean hy_cov hΩ hv_pos.1.le hr_mem hr_mean hr_cov hind hk⟩

end JointWitness

end Papers.arxiv_2110_07851

end

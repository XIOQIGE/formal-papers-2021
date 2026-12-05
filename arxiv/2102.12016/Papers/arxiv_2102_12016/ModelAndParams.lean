module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.CauchyReduction
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.TrustRegion.QuadraticModel
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Random Subspace Model-Based DFO: Models, Parameters, and Constants

Formalization of the reduced subspace quadratic model, `Q`-full linearity, algorithm parameters,
standing optimization assumptions, complexity constants, and canonical Cauchy-point witness from
Sections 2.1–2.2 (``) of Cartis and Roberts, *Scalable Subspace Methods for
Derivative-Free Nonlinear Least-Squares Optimization* (`arXiv:2102.12016`).

## Main declarations

- **Subspace & reduced model**: `inner_toEuclideanLin_eq_transpose`, `norm_toEuclideanLin_le`,
  `norm_transpose_l2Op`, `hasGradientAt_comp_toEuclideanLin`, `gradient_comp_toEuclideanLin`,
  `ReducedQuadModel`, `ReducedQuadModel.eval`, `ReducedQuadModel.hasGradientAt_eval`,
  `ReducedQuadModel.gradient_eval`, `IsQFullyLinear`.
- **Parameters & assumptions**: `RSDFOParams`, `RSDFOParams.γmax`, `RSDFOParams.γmin`,
  `RSDFOParams.IsAdmissible`, `extendedLevelSet`, `IsSmoothObjective`, `IsCauchyStep`,
  `IsWellAligned`.
- **Complexity constants & Cauchy witness**: `c2Const`, `c0Const`, `epsG`, `deltaStar`,
  `isCauchyStep_cauchyPoint`.

## Source correspondence

`dfbgn.tex` (``, Sections 2.1–2.2, lines 266–505):
``–`` (`ReducedQuadModel`),
`` (`IsQFullyLinear`), `` parameter block
(`RSDFOParams`), `` (`extendedLevelSet`, `IsSmoothObjective`),
`` (`κH`), `` (`IsCauchyStep`,
`isCauchyStep_cauchyPoint`), `` (`c2Const`),
`` (`c0Const`), `` (`IsWellAligned`),
`` (`epsG`), and `` (`deltaStar`).

## Formalization Notes

None for the reduced model, parameter, and assumption definitions (note `alg_rsdfo` line 327
assumes only `β_F > 0` without `β_F < 1`, matching `RSDFOParams.IsAdmissible`, while
`` and downstream complexity results explicitly assume
`P.βF ≤ c2Const P`, which implies `P.βF < 1`; Algorithm 1 transition discrepancies are
documented in `RSDFOAlgorithm`).
-/

open scoped Gradient InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

/-! ### Linear-Algebra and Subspace Gradient Helpers -/

section SubspaceHelpers
public section

/-- Inner product adjointness for `Q.toEuclideanLin`: `⟪u, Q v⟫ = ⟪Qᵀ u, v⟫`. -/
theorem inner_toEuclideanLin_eq_transpose {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, Q.toEuclideanLin v⟫_ℝ = ⟪Q.transpose.toEuclideanLin u, v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Operator 2-norm bound for rectangular matrices acting via `toEuclideanLin`. -/
theorem norm_toEuclideanLin_le {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : ‖Q.toEuclideanLin v‖ ≤ ‖Q‖ * ‖v‖ := by
  simpa [Matrix.toLpLin_apply] using Q.l2_opNorm_mulVec v
/-- Transpose preserves the operator 2-norm over `ℝ`. -/
theorem norm_transpose_l2Op {n p : ℕ} (Q : Matrix (Fin n) (Fin p) ℝ) : ‖Q.transpose‖ = ‖Q‖ := by
  simpa using Matrix.l2_opNorm_conjTranspose Q
private lemma toEuclideanCLM_isSymmetric_of_isSymm {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.IsSymm) : (Matrix.toEuclideanCLM (𝕜 := ℝ) H :
      EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)).IsSymmetric := by
  intro u v; rw [real_inner_comm]
  change ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) H u⟫_ℝ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) H v⟫_ℝ
  rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]; exact hH.dotProduct_mulVec_comm
/-- Subspace chain rule for `HasGradientAt`: `s ↦ f (x + Q s)` has gradient
`Qᵀ (∇ f (x + Q sHat))` at `sHat`. -/
theorem hasGradientAt_comp_toEuclideanLin {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (Q : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (sHat : EuclideanSpace ℝ (Fin p)) (hf : DifferentiableAt ℝ f (x + Q.toEuclideanLin sHat)) :
    HasGradientAt (fun s ↦ f (x + Q.toEuclideanLin s))
      (Q.transpose.toEuclideanLin (gradient f (x + Q.toEuclideanLin sHat))) sHat := by
  rw [hasGradientAt_iff_hasFDerivAt]; let T := Q.toEuclideanLin.toContinuousLinearMap
  refine (hf.hasGradientAt.hasFDerivAt.comp sHat (T.hasFDerivAt.const_add x)).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    LinearMap.coe_toContinuousLinearMap', T]
  exact inner_toEuclideanLin_eq_transpose Q (gradient f (x + Q.toEuclideanLin sHat)) v
/-- Subspace gradient formula `∇ (fun s ↦ f (x + Q s)) sHat = Qᵀ (∇ f (x + Q sHat))`. -/
theorem gradient_comp_toEuclideanLin {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (Q : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (sHat : EuclideanSpace ℝ (Fin p)) (hf : DifferentiableAt ℝ f (x + Q.toEuclideanLin sHat)) :
    gradient (fun s ↦ f (x + Q.toEuclideanLin s)) sHat =
      Q.transpose.toEuclideanLin (gradient f (x + Q.toEuclideanLin sHat)) :=
  (hasGradientAt_comp_toEuclideanLin Q x sHat hf).gradient

end
end SubspaceHelpers

/-! ### Reduced Quadratic Model and Q-Full Linearity -/

section ReducedModel
@[expose] public section

/-- Reduced subspace quadratic model in `ℝᵖ`. -/
@[ext]
structure ReducedQuadModel (p : ℕ) where
  /-- Constant term `mHat(0) = f(x_k)`. -/
  constVal : ℝ
  /-- Reduced model gradient `gHat_k ∈ ℝᵖ`. -/
  gradHat : EuclideanSpace ℝ (Fin p)
  /-- Reduced model Hessian `HHat_k ∈ ℝ^{p × p}`. -/
  hessHat : Matrix (Fin p) (Fin p) ℝ

/-- Evaluation of a reduced quadratic model `mHat` at `sHat ∈ ℝᵖ`. -/
noncomputable def ReducedQuadModel.eval {p : ℕ} (mHat : ReducedQuadModel p)
    (sHat : EuclideanSpace ℝ (Fin p)) : ℝ :=
  mHat.constVal + ⟪mHat.gradHat, sHat⟫_ℝ + (1 / 2 : ℝ) * ⟪sHat, mHat.hessHat.toEuclideanLin sHat⟫_ℝ
theorem ReducedQuadModel.eval_def {p : ℕ} (mHat : ReducedQuadModel p)
    (sHat : EuclideanSpace ℝ (Fin p)) : mHat.eval sHat = mHat.constVal + ⟪mHat.gradHat, sHat⟫_ℝ +
      (1 / 2 : ℝ) * ⟪sHat, mHat.hessHat.toEuclideanLin sHat⟫_ℝ := rfl
@[simp, grind =] theorem ReducedQuadModel.eval_zero {p : ℕ} (mHat : ReducedQuadModel p) :
    mHat.eval 0 = mHat.constVal := by simp [ReducedQuadModel.eval_def]
theorem ReducedQuadModel.eval_zero_sub {p : ℕ} (mHat : ReducedQuadModel p)
    (sHat : EuclideanSpace ℝ (Fin p)) : mHat.eval 0 - mHat.eval sHat =
      -⟪mHat.gradHat, sHat⟫_ℝ - (1 / 2 : ℝ) * ⟪sHat, mHat.hessHat.toEuclideanLin sHat⟫_ℝ := by
  rw [ReducedQuadModel.eval_zero, ReducedQuadModel.eval_def]; ring
private lemma ReducedQuadModel.eval_eq_quadraticModel {p : ℕ} (mHat : ReducedQuadModel p) :
    mHat.eval = Optimization.quadraticModel mHat.constVal mHat.gradHat
      (Matrix.toEuclideanCLM (𝕜 := ℝ) mHat.hessHat) 0 := by
  funext sHat; rw [ReducedQuadModel.eval_def, Optimization.quadraticModel_def, sub_zero,
    Matrix.toEuclideanCLM_apply]
/-- Exact gradient of `mHat.eval` when `mHat.hessHat` is symmetric. -/
theorem ReducedQuadModel.hasGradientAt_eval {p : ℕ} (mHat : ReducedQuadModel p)
    (hSymm : mHat.hessHat.IsSymm) (sHat : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt mHat.eval (mHat.gradHat + mHat.hessHat.toEuclideanLin sHat) sHat := by
  rw [mHat.eval_eq_quadraticModel]; simpa only [sub_zero, Matrix.toEuclideanCLM_apply] using
    Optimization.hasGradientAt_quadraticModel mHat.constVal mHat.gradHat
      (toEuclideanCLM_isSymmetric_of_isSymm hSymm) 0 sHat
/-- Formula for `∇ (mHat.eval) sHat` when `mHat.hessHat` is symmetric. -/
theorem ReducedQuadModel.gradient_eval {p : ℕ} (mHat : ReducedQuadModel p)
    (hSymm : mHat.hessHat.IsSymm) (sHat : EuclideanSpace ℝ (Fin p)) :
    gradient mHat.eval sHat = mHat.gradHat + mHat.hessHat.toEuclideanLin sHat :=
  (mHat.hasGradientAt_eval hSymm sHat).gradient
@[simp] theorem ReducedQuadModel.gradient_eval_zero {p : ℕ} (mHat : ReducedQuadModel p)
    (hSymm : mHat.hessHat.IsSymm) : gradient mHat.eval 0 = mHat.gradHat := by
  simp [mHat.gradient_eval hSymm 0]

/-- `Q`-full linearity (`def_reduced_fully_linear`) on the `p`-ball of radius `Δ`. -/
def IsQFullyLinear {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ κef κeg : ℝ)
    (mHat : ReducedQuadModel p) : Prop :=
  ∀ sHat : EuclideanSpace ℝ (Fin p), ‖sHat‖ ≤ Δ →
    |f (x + Q.toEuclideanLin sHat) - mHat.eval sHat| ≤ κef * Δ ^ 2 ∧
      ‖Q.transpose.toEuclideanLin (gradient f (x + Q.toEuclideanLin sHat)) -
        (mHat.gradHat + mHat.hessHat.toEuclideanLin sHat)‖ ≤ κeg * Δ
@[simp, grind =] theorem isQFullyLinear_iff {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ κef κeg : ℝ)
    (mHat : ReducedQuadModel p) : IsQFullyLinear f Q x Δ κef κeg mHat ↔
      ∀ sHat : EuclideanSpace ℝ (Fin p), ‖sHat‖ ≤ Δ →
        |f (x + Q.toEuclideanLin sHat) - mHat.eval sHat| ≤ κef * Δ ^ 2 ∧
          ‖Q.transpose.toEuclideanLin (gradient f (x + Q.toEuclideanLin sHat)) -
            (mHat.gradHat + mHat.hessHat.toEuclideanLin sHat)‖ ≤ κeg * Δ := Iff.rfl
theorem isQFullyLinear_def {n p : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ κef κeg : ℝ)
    (mHat : ReducedQuadModel p) : IsQFullyLinear f Q x Δ κef κeg mHat =
      (∀ sHat : EuclideanSpace ℝ (Fin p), ‖sHat‖ ≤ Δ →
        |f (x + Q.toEuclideanLin sHat) - mHat.eval sHat| ≤ κef * Δ ^ 2 ∧
          ‖Q.transpose.toEuclideanLin (gradient f (x + Q.toEuclideanLin sHat)) -
            (mHat.gradHat + mHat.hessHat.toEuclideanLin sHat)‖ ≤ κeg * Δ) := rfl
theorem IsQFullyLinear.abs_sub_eval_le {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin p) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ κef κeg : ℝ}
    {mHat : ReducedQuadModel p} (h : IsQFullyLinear f Q x Δ κef κeg mHat)
    {sHat : EuclideanSpace ℝ (Fin p)} (hs : ‖sHat‖ ≤ Δ) :
    |f (x + Q.toEuclideanLin sHat) - mHat.eval sHat| ≤ κef * Δ ^ 2 := (h sHat hs).1
theorem IsQFullyLinear.norm_transpose_grad_sub_le {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin p) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ κef κeg : ℝ}
    {mHat : ReducedQuadModel p} (h : IsQFullyLinear f Q x Δ κef κeg mHat)
    {sHat : EuclideanSpace ℝ (Fin p)} (hs : ‖sHat‖ ≤ Δ) :
    ‖Q.transpose.toEuclideanLin (gradient f (x + Q.toEuclideanLin sHat)) -
      (mHat.gradHat + mHat.hessHat.toEuclideanLin sHat)‖ ≤ κeg * Δ := (h sHat hs).2
theorem IsQFullyLinear.abs_sub_eval_zero_le {n p : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin p) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ κef κeg : ℝ}
    {mHat : ReducedQuadModel p} (h : IsQFullyLinear f Q x Δ κef κeg mHat) (hΔ : 0 ≤ Δ) :
    |f x - mHat.eval 0| ≤ κef * Δ ^ 2 := by simpa using h.abs_sub_eval_le (sHat := 0) (by simpa)
theorem IsQFullyLinear.norm_transpose_grad_sub_gradHat_le {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Q : Matrix (Fin n) (Fin p) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {Δ κef κeg : ℝ} {mHat : ReducedQuadModel p}
    (h : IsQFullyLinear f Q x Δ κef κeg mHat) (hΔ : 0 ≤ Δ) :
    ‖Q.transpose.toEuclideanLin (gradient f x) - mHat.gradHat‖ ≤ κeg * Δ := by
  simpa using h.norm_transpose_grad_sub_le (sHat := 0) (by simpa)

end
end ReducedModel

/-! ### Parameters and Standing Optimization Assumptions -/

section ParamsAndAssumptions
@[expose] public section

/-- Hyperparameters of RSDFO (`alg_rsdfo`) and model/alignment assumptions. -/
@[ext]
structure RSDFOParams where
  /-- Initial trust-region radius `Δ₀ > 0`. -/
  Δ₀ : ℝ
  /-- Maximum trust-region radius `Δmax ≥ Δ₀`. -/
  Δmax : ℝ
  /-- Unsuccessful trust-region contraction factor `γdec ∈ (0, 1)`. -/
  γdec : ℝ
  /-- Very-successful trust-region expansion factor `γinc > 1`. -/
  γinc : ℝ
  /-- Upper trust-region expansion factor `γincBar ≥ γinc`. -/
  γincBar : ℝ
  /-- Criticality gradient threshold `εC > 0`. -/
  εC : ℝ
  /-- Criticality radius-to-gradient ratio `μ > 0`. -/
  μ : ℝ
  /-- Criticality step contraction factor `γC ∈ (0, 1)`. -/
  γC : ℝ
  /-- Safety step threshold `βF > 0`. -/
  βF : ℝ
  /-- Safety step contraction factor `γF ∈ (0, 1)`. -/
  γF : ℝ
  /-- Successful step acceptance threshold `η₁ ∈ (0, η₂]`. -/
  η₁ : ℝ
  /-- Very-successful step threshold `η₂ ∈ [η₁, 1)`. -/
  η₂ : ℝ
  /-- `Q`-full-linearity objective error constant `κef > 0`. -/
  κef : ℝ
  /-- `Q`-full-linearity gradient error constant `κeg ≥ 0`. -/
  κeg : ℝ
  /-- Uniform upper bound on model Hessian norms `κH ≥ 1`. -/
  κH : ℝ
  /-- Cauchy decrease fraction `c₁ ∈ [1 / 2, 1]`. -/
  c₁ : ℝ
  /-- Well-alignment parameter `αQ ∈ (0, 1)`. -/
  αQ : ℝ

/-- Maximum contraction factor across criticality, safety, and unsuccessful steps. -/
def RSDFOParams.γmax (P : RSDFOParams) : ℝ := max P.γC (max P.γF P.γdec)
theorem RSDFOParams.γmax_def (P : RSDFOParams) : P.γmax = max P.γC (max P.γF P.γdec) := rfl
/-- Minimum contraction factor across criticality, safety, unsuccessful, and safety threshold. -/
def RSDFOParams.γmin (P : RSDFOParams) : ℝ := min P.γC (min P.γF (min P.γdec P.βF))
theorem RSDFOParams.γmin_def (P : RSDFOParams) :
    P.γmin = min P.γC (min P.γF (min P.γdec P.βF)) := rfl

/-- Admissibility of RSDFO algorithm, model, and subspace-alignment parameters. -/
def RSDFOParams.IsAdmissible (P : RSDFOParams) : Prop :=
  0 < P.Δ₀ ∧ P.Δ₀ ≤ P.Δmax ∧ 0 < P.γdec ∧ P.γdec < 1 ∧ 1 < P.γinc ∧ P.γinc ≤ P.γincBar ∧
    0 < P.εC ∧ 0 < P.μ ∧ 0 < P.γC ∧ P.γC < 1 ∧ 0 < P.βF ∧ 0 < P.γF ∧ P.γF < 1 ∧
    0 < P.η₁ ∧ P.η₁ ≤ P.η₂ ∧ P.η₂ < 1 ∧ 0 < P.κef ∧ 0 ≤ P.κeg ∧ 1 ≤ P.κH ∧
    1 / 2 ≤ P.c₁ ∧ P.c₁ ≤ 1 ∧ 0 < P.αQ ∧ P.αQ < 1
@[simp, grind =] theorem RSDFOParams.isAdmissible_iff (P : RSDFOParams) : P.IsAdmissible ↔
    0 < P.Δ₀ ∧ P.Δ₀ ≤ P.Δmax ∧ 0 < P.γdec ∧ P.γdec < 1 ∧ 1 < P.γinc ∧ P.γinc ≤ P.γincBar ∧
      0 < P.εC ∧ 0 < P.μ ∧ 0 < P.γC ∧ P.γC < 1 ∧ 0 < P.βF ∧ 0 < P.γF ∧ P.γF < 1 ∧
      0 < P.η₁ ∧ P.η₁ ≤ P.η₂ ∧ P.η₂ < 1 ∧ 0 < P.κef ∧ 0 ≤ P.κeg ∧ 1 ≤ P.κH ∧
      1 / 2 ≤ P.c₁ ∧ P.c₁ ≤ 1 ∧ 0 < P.αQ ∧ P.αQ < 1 := Iff.rfl
theorem RSDFOParams.isAdmissible_def (P : RSDFOParams) : P.IsAdmissible =
    (0 < P.Δ₀ ∧ P.Δ₀ ≤ P.Δmax ∧ 0 < P.γdec ∧ P.γdec < 1 ∧ 1 < P.γinc ∧ P.γinc ≤ P.γincBar ∧
      0 < P.εC ∧ 0 < P.μ ∧ 0 < P.γC ∧ P.γC < 1 ∧ 0 < P.βF ∧ 0 < P.γF ∧ P.γF < 1 ∧
      0 < P.η₁ ∧ P.η₁ ≤ P.η₂ ∧ P.η₂ < 1 ∧ 0 < P.κef ∧ 0 ≤ P.κeg ∧ 1 ≤ P.κH ∧
      1 / 2 ≤ P.c₁ ∧ P.c₁ ≤ 1 ∧ 0 < P.αQ ∧ P.αQ < 1) := rfl

section AdmissibleHelpers
variable {P : RSDFOParams} (hP : P.IsAdmissible)
include hP
theorem RSDFOParams.IsAdmissible.Δ₀_pos : 0 < P.Δ₀ := hP.1
theorem RSDFOParams.IsAdmissible.Δ₀_le_Δmax : P.Δ₀ ≤ P.Δmax := hP.2.1
theorem RSDFOParams.IsAdmissible.Δmax_pos : 0 < P.Δmax := lt_of_lt_of_le hP.1 hP.2.1
theorem RSDFOParams.IsAdmissible.γdec_pos : 0 < P.γdec := hP.2.2.1
theorem RSDFOParams.IsAdmissible.γdec_lt_one : P.γdec < 1 := hP.2.2.2.1
theorem RSDFOParams.IsAdmissible.one_lt_γinc : 1 < P.γinc := hP.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.γinc_pos : 0 < P.γinc := lt_trans zero_lt_one hP.one_lt_γinc
theorem RSDFOParams.IsAdmissible.γinc_le_γincBar : P.γinc ≤ P.γincBar := hP.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.one_lt_γincBar : 1 < P.γincBar :=
  lt_of_lt_of_le hP.one_lt_γinc hP.γinc_le_γincBar
theorem RSDFOParams.IsAdmissible.γincBar_pos : 0 < P.γincBar :=
  lt_trans zero_lt_one hP.one_lt_γincBar
theorem RSDFOParams.IsAdmissible.εC_pos : 0 < P.εC := hP.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.μ_pos : 0 < P.μ := hP.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.γC_pos : 0 < P.γC := hP.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.γC_lt_one : P.γC < 1 := hP.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.βF_pos : 0 < P.βF := hP.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.γF_pos : 0 < P.γF := hP.2.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.γF_lt_one : P.γF < 1 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.η₁_pos : 0 < P.η₁ := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.η₁_le_η₂ : P.η₁ ≤ P.η₂ :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.η₂_lt_one : P.η₂ < 1 :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.η₁_lt_one : P.η₁ < 1 :=
  lt_of_le_of_lt hP.η₁_le_η₂ hP.η₂_lt_one
theorem RSDFOParams.IsAdmissible.η₂_pos : 0 < P.η₂ := lt_of_lt_of_le hP.η₁_pos hP.η₁_le_η₂
theorem RSDFOParams.IsAdmissible.κef_pos : 0 < P.κef :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.κeg_nonneg : 0 ≤ P.κeg :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.one_le_κH : 1 ≤ P.κH :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.κH_pos : 0 < P.κH := lt_of_lt_of_le zero_lt_one hP.one_le_κH
theorem RSDFOParams.IsAdmissible.half_le_c₁ : 1 / 2 ≤ P.c₁ :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.c₁_pos : 0 < P.c₁ := by linarith [hP.half_le_c₁]
theorem RSDFOParams.IsAdmissible.c₁_le_one : P.c₁ ≤ 1 :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.αQ_pos : 0 < P.αQ :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem RSDFOParams.IsAdmissible.αQ_lt_one : P.αQ < 1 :=
  hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem RSDFOParams.IsAdmissible.γmax_pos : 0 < P.γmax := lt_max_of_lt_left hP.γC_pos
theorem RSDFOParams.IsAdmissible.γmax_lt_one : P.γmax < 1 :=
  max_lt hP.γC_lt_one (max_lt hP.γF_lt_one hP.γdec_lt_one)
theorem RSDFOParams.IsAdmissible.γmin_pos : 0 < P.γmin :=
  lt_min hP.γC_pos (lt_min hP.γF_pos (lt_min hP.γdec_pos hP.βF_pos))
theorem RSDFOParams.IsAdmissible.γmin_lt_one : P.γmin < 1 :=
  lt_of_le_of_lt (min_le_left _ _) hP.γC_lt_one
end AdmissibleHelpers

theorem RSDFOParams.γC_le_γmax (P : RSDFOParams) : P.γC ≤ P.γmax := le_max_left _ _
theorem RSDFOParams.γF_le_γmax (P : RSDFOParams) : P.γF ≤ P.γmax :=
  le_trans (le_max_left _ _) (le_max_right _ _)
theorem RSDFOParams.γdec_le_γmax (P : RSDFOParams) : P.γdec ≤ P.γmax :=
  le_trans (le_max_right _ _) (le_max_right _ _)
theorem RSDFOParams.γmin_le_γC (P : RSDFOParams) : P.γmin ≤ P.γC := min_le_left _ _
theorem RSDFOParams.γmin_le_γF (P : RSDFOParams) : P.γmin ≤ P.γF :=
  le_trans (min_le_right _ _) (min_le_left _ _)
theorem RSDFOParams.γmin_le_γdec (P : RSDFOParams) : P.γmin ≤ P.γdec :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
theorem RSDFOParams.γmin_le_βF (P : RSDFOParams) : P.γmin ≤ P.βF :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

/-- Extended sublevel set `{y ∈ ℝⁿ | ∃ x, f x ≤ f x₀ ∧ ‖y - x‖ ≤ Δmax}` (`ass_smoothness`). -/
def extendedLevelSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δmax : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ x, f x ≤ f x₀ ∧ ‖y - x‖ ≤ Δmax}
theorem extendedLevelSet_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δmax : ℝ) :
    extendedLevelSet f x₀ Δmax = {y | ∃ x, f x ≤ f x₀ ∧ ‖y - x‖ ≤ Δmax} := rfl
@[simp, grind =] theorem mem_extendedLevelSet_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δmax : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ extendedLevelSet f x₀ Δmax ↔ ∃ x, f x ≤ f x₀ ∧ ‖y - x‖ ≤ Δmax := Iff.rfl
theorem mem_extendedLevelSet_of_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ x y : EuclideanSpace ℝ (Fin n)} {Δmax : ℝ} (hx : f x ≤ f x₀) (hy : ‖y - x‖ ≤ Δmax) :
    y ∈ extendedLevelSet f x₀ Δmax := ⟨x, hx, hy⟩
theorem self_mem_extendedLevelSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {Δmax : ℝ} (hΔ : 0 ≤ Δmax) :
    x₀ ∈ extendedLevelSet f x₀ Δmax := ⟨x₀, le_rfl, by simpa using hΔ⟩
theorem closedBall_subset_extendedLevelSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} {Δ Δmax : ℝ} (hx : f x ≤ f x₀) (hΔ : Δ ≤ Δmax) :
    Metric.closedBall x Δ ⊆ extendedLevelSet f x₀ Δmax := fun _ hy ↦
  ⟨x, hx, (by simpa [dist_eq_norm] using hy : ‖_ - x‖ ≤ Δ).trans hΔ⟩

/-- Smoothness assumption (`ass_smoothness`): `f` is bounded below by `flow`, `C¹`, and
`∇ f` is `Lgrad`-Lipschitz on the extended level set. -/
def IsSmoothObjective {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δmax flow Lgrad : ℝ) : Prop :=
  (∀ x, flow ≤ f x) ∧ Differentiable ℝ f ∧ ContDiff ℝ 1 f ∧ 0 < Lgrad ∧
    LipschitzOnWith (Real.toNNReal Lgrad) (gradient f) (extendedLevelSet f x₀ Δmax)
@[simp, grind =] theorem isSmoothObjective_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δmax flow Lgrad : ℝ) :
    IsSmoothObjective f x₀ Δmax flow Lgrad ↔ (∀ x, flow ≤ f x) ∧ Differentiable ℝ f ∧
      ContDiff ℝ 1 f ∧ 0 < Lgrad ∧
      LipschitzOnWith (Real.toNNReal Lgrad) (gradient f) (extendedLevelSet f x₀ Δmax) := Iff.rfl
theorem isSmoothObjective_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (Δmax flow Lgrad : ℝ) :
    IsSmoothObjective f x₀ Δmax flow Lgrad = ((∀ x, flow ≤ f x) ∧ Differentiable ℝ f ∧
      ContDiff ℝ 1 f ∧ 0 < Lgrad ∧
      LipschitzOnWith (Real.toNNReal Lgrad) (gradient f) (extendedLevelSet f x₀ Δmax)) := rfl

section SmoothAccessors
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
  {Δmax flow Lgrad : ℝ} (hf : IsSmoothObjective f x₀ Δmax flow Lgrad)
include hf
theorem IsSmoothObjective.flow_le (x : EuclideanSpace ℝ (Fin n)) : flow ≤ f x := hf.1 x
theorem IsSmoothObjective.differentiable : Differentiable ℝ f := hf.2.1
theorem IsSmoothObjective.contDiff : ContDiff ℝ 1 f := hf.2.2.1
theorem IsSmoothObjective.Lgrad_pos : 0 < Lgrad := hf.2.2.2.1
theorem IsSmoothObjective.lipschitzOnWith :
    LipschitzOnWith (Real.toNNReal Lgrad) (gradient f) (extendedLevelSet f x₀ Δmax) := hf.2.2.2.2
theorem IsSmoothObjective.continuous_gradient : Continuous (gradient f) :=
  hf.contDiff.continuous_gradient one_ne_zero
end SmoothAccessors

/-- Cauchy sufficient decrease condition (`ass_cauchy_decrease`) on `sHat ∈ ℝᵖ`. -/
def IsCauchyStep {p : ℕ} (P : RSDFOParams) (mHat : ReducedQuadModel p) (Δ : ℝ)
    (sHat : EuclideanSpace ℝ (Fin p)) : Prop :=
  ‖sHat‖ ≤ Δ ∧
    P.c₁ * ‖mHat.gradHat‖ * min Δ (‖mHat.gradHat‖ / max ‖mHat.hessHat‖ 1) ≤
      mHat.eval 0 - mHat.eval sHat
@[simp, grind =] theorem isCauchyStep_iff {p : ℕ} (P : RSDFOParams) (mHat : ReducedQuadModel p)
    (Δ : ℝ) (sHat : EuclideanSpace ℝ (Fin p)) : IsCauchyStep P mHat Δ sHat ↔ ‖sHat‖ ≤ Δ ∧
      P.c₁ * ‖mHat.gradHat‖ * min Δ (‖mHat.gradHat‖ / max ‖mHat.hessHat‖ 1) ≤
        mHat.eval 0 - mHat.eval sHat := Iff.rfl
theorem isCauchyStep_def {p : ℕ} (P : RSDFOParams) (mHat : ReducedQuadModel p) (Δ : ℝ)
    (sHat : EuclideanSpace ℝ (Fin p)) : IsCauchyStep P mHat Δ sHat = (‖sHat‖ ≤ Δ ∧
      P.c₁ * ‖mHat.gradHat‖ * min Δ (‖mHat.gradHat‖ / max ‖mHat.hessHat‖ 1) ≤
        mHat.eval 0 - mHat.eval sHat) := rfl
theorem IsCauchyStep.norm_le {p : ℕ} {P : RSDFOParams} {mHat : ReducedQuadModel p} {Δ : ℝ}
    {sHat : EuclideanSpace ℝ (Fin p)} (hc : IsCauchyStep P mHat Δ sHat) : ‖sHat‖ ≤ Δ := hc.1
theorem IsCauchyStep.reduction_ge {p : ℕ} {P : RSDFOParams} {mHat : ReducedQuadModel p} {Δ : ℝ}
    {sHat : EuclideanSpace ℝ (Fin p)} (hc : IsCauchyStep P mHat Δ sHat) :
    P.c₁ * ‖mHat.gradHat‖ * min Δ (‖mHat.gradHat‖ / max ‖mHat.hessHat‖ 1) ≤
      mHat.eval 0 - mHat.eval sHat := hc.2
theorem IsCauchyStep.nonneg_radius {p : ℕ} {P : RSDFOParams} {mHat : ReducedQuadModel p} {Δ : ℝ}
    {sHat : EuclideanSpace ℝ (Fin p)} (hc : IsCauchyStep P mHat Δ sHat) : 0 ≤ Δ :=
  le_trans (norm_nonneg sHat) hc.1
theorem IsCauchyStep.reduction_nonneg {p : ℕ} {P : RSDFOParams} {mHat : ReducedQuadModel p}
    {Δ : ℝ} {sHat : EuclideanSpace ℝ (Fin p)} (hc : IsCauchyStep P mHat Δ sHat)
    (hc₁ : 0 ≤ P.c₁) : 0 ≤ mHat.eval 0 - mHat.eval sHat :=
  le_trans (mul_nonneg (mul_nonneg hc₁ (norm_nonneg _)) (le_min hc.nonneg_radius
    (div_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))))) hc.2

/-- Well-aligned subspace predicate (`def_well_aligned`): `αQ * ‖∇ f x‖ ≤ ‖Qᵀ ∇ f x‖`. -/
def IsWellAligned {n p : ℕ} (αQ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  αQ * ‖gradient f x‖ ≤ ‖Q.transpose.toEuclideanLin (gradient f x)‖
@[simp, grind =] theorem isWellAligned_iff {n p : ℕ} (αQ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n)) : IsWellAligned αQ f Q x ↔
      αQ * ‖gradient f x‖ ≤ ‖Q.transpose.toEuclideanLin (gradient f x)‖ := Iff.rfl
theorem isWellAligned_def {n p : ℕ} (αQ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Q : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin n)) : IsWellAligned αQ f Q x =
      (αQ * ‖gradient f x‖ ≤ ‖Q.transpose.toEuclideanLin (gradient f x)‖) := rfl
theorem IsWellAligned.le {n p : ℕ} {αQ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin p) ℝ} {x : EuclideanSpace ℝ (Fin n)} (h : IsWellAligned αQ f Q x) :
    αQ * ‖gradient f x‖ ≤ ‖Q.transpose.toEuclideanLin (gradient f x)‖ := h

end
end ParamsAndAssumptions

/-! ### Preliminary Complexity Constants -/

section ComplexityConstants
@[expose] public section

/-- Constant `c₂ := 2 c₁ / (1 + √(1 + 2 c₁))` (``). -/
noncomputable def c2Const (P : RSDFOParams) : ℝ := 2 * P.c₁ / (1 + Real.sqrt (1 + 2 * P.c₁))
theorem c2Const_def (P : RSDFOParams) :
    c2Const P = 2 * P.c₁ / (1 + Real.sqrt (1 + 2 * P.c₁)) := rfl
theorem c2Const_eq_sqrt_sub_one {P : RSDFOParams} (hc₁ : 0 ≤ P.c₁) :
    c2Const P = Real.sqrt (1 + 2 * P.c₁) - 1 := by
  have hpos : 0 < 1 + Real.sqrt (1 + 2 * P.c₁) := by positivity
  rw [c2Const_def, div_eq_iff hpos.ne']
  have hsq : (Real.sqrt (1 + 2 * P.c₁)) ^ 2 = 1 + 2 * P.c₁ := Real.sq_sqrt (by linarith)
  linarith [show (Real.sqrt (1 + 2 * P.c₁) - 1) * (1 + Real.sqrt (1 + 2 * P.c₁)) =
    (Real.sqrt (1 + 2 * P.c₁)) ^ 2 - 1 by ring]
theorem c2Const_pos {P : RSDFOParams} (hc₁ : 0 < P.c₁) : 0 < c2Const P := by
  rw [c2Const_def]; positivity
theorem c2Const_nonneg {P : RSDFOParams} (hc₁ : 0 ≤ P.c₁) : 0 ≤ c2Const P := by
  rw [c2Const_def]; positivity
theorem c2Const_lt_one {P : RSDFOParams} (hP : P.IsAdmissible) : c2Const P < 1 := by
  rw [c2Const_eq_sqrt_sub_one hP.c₁_pos.le]
  have hsq : Real.sqrt (1 + 2 * P.c₁) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [hP.c₁_le_one]
  linarith
theorem sqrt_two_sub_one_le_c2Const {P : RSDFOParams} (hP : P.IsAdmissible) :
    Real.sqrt 2 - 1 ≤ c2Const P := by
  rw [c2Const_eq_sqrt_sub_one hP.c₁_pos.le]
  linarith [Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 1 + 2 * P.c₁ by linarith [hP.half_le_c₁])]

/-- Constant `c₀ := min μ (min (1 / κH) (c₁ (1 - η₂) / (2 κef)))`
(``). -/
noncomputable def c0Const (P : RSDFOParams) : ℝ :=
  min P.μ (min (1 / P.κH) (P.c₁ * (1 - P.η₂) / (2 * P.κef)))
theorem c0Const_def (P : RSDFOParams) :
    c0Const P = min P.μ (min (1 / P.κH) (P.c₁ * (1 - P.η₂) / (2 * P.κef))) := rfl
theorem c0Const_pos {P : RSDFOParams} (hP : P.IsAdmissible) : 0 < c0Const P :=
  lt_min hP.μ_pos (lt_min (div_pos one_pos hP.κH_pos)
    (div_pos (mul_pos hP.c₁_pos (sub_pos.mpr hP.η₂_lt_one)) (mul_pos two_pos hP.κef_pos)))
theorem c0Const_le_μ (P : RSDFOParams) : c0Const P ≤ P.μ := min_le_left _ _
theorem c0Const_le_inv_κH (P : RSDFOParams) : c0Const P ≤ 1 / P.κH :=
  le_trans (min_le_right _ _) (min_le_left _ _)
theorem c0Const_le_error_ratio (P : RSDFOParams) :
    c0Const P ≤ P.c₁ * (1 - P.η₂) / (2 * P.κef) := le_trans (min_le_right _ _) (min_le_right _ _)

/-- Constant `ε_g(ε) := min εC (αQ ε / (κeg μ + 1))` (``). -/
noncomputable def epsG (P : RSDFOParams) (ε : ℝ) : ℝ := min P.εC (P.αQ * ε / (P.κeg * P.μ + 1))
theorem epsG_def (P : RSDFOParams) (ε : ℝ) :
    epsG P ε = min P.εC (P.αQ * ε / (P.κeg * P.μ + 1)) := rfl
theorem epsG_pos {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ} (hε : 0 < ε) : 0 < epsG P ε :=
  lt_min hP.εC_pos (div_pos (mul_pos hP.αQ_pos hε)
    (add_pos_of_nonneg_of_pos (mul_nonneg hP.κeg_nonneg hP.μ_pos.le) zero_lt_one))
theorem epsG_nonneg {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ epsG P ε :=
  le_min hP.εC_pos.le (div_nonneg (mul_nonneg hP.αQ_pos.le hε)
    (add_nonneg (mul_nonneg hP.κeg_nonneg hP.μ_pos.le) zero_le_one))
theorem epsG_mono {P : RSDFOParams} (hP : P.IsAdmissible) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    epsG P ε₁ ≤ epsG P ε₂ := min_le_min le_rfl (div_le_div_of_nonneg_right
  (mul_le_mul_of_nonneg_left hε hP.αQ_pos.le)
  (add_nonneg (mul_nonneg hP.κeg_nonneg hP.μ_pos.le) zero_le_one))
theorem epsG_le_εC (P : RSDFOParams) (ε : ℝ) : epsG P ε ≤ P.εC := min_le_left _ _
theorem epsG_le_aligned (P : RSDFOParams) (ε : ℝ) :
    epsG P ε ≤ P.αQ * ε / (P.κeg * P.μ + 1) := min_le_right _ _

/-- Threshold radius `Δ*(ε) := min (c₀ ε_g(ε)) (αQ ε / (κeg + μ⁻¹))`
(``). -/
noncomputable def deltaStar (P : RSDFOParams) (ε : ℝ) : ℝ :=
  min (c0Const P * epsG P ε) (P.αQ * ε / (P.κeg + P.μ⁻¹))
theorem deltaStar_def (P : RSDFOParams) (ε : ℝ) :
    deltaStar P ε = min (c0Const P * epsG P ε) (P.αQ * ε / (P.κeg + P.μ⁻¹)) := rfl
theorem deltaStar_pos {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ} (hε : 0 < ε) :
    0 < deltaStar P ε := lt_min (mul_pos (c0Const_pos hP) (epsG_pos hP hε))
  (div_pos (mul_pos hP.αQ_pos hε) (add_pos_of_nonneg_of_pos hP.κeg_nonneg (inv_pos.mpr hP.μ_pos)))
theorem deltaStar_mono {P : RSDFOParams} (hP : P.IsAdmissible) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    deltaStar P ε₁ ≤ deltaStar P ε₂ := min_le_min
  (mul_le_mul_of_nonneg_left (epsG_mono hP hε) (c0Const_pos hP).le)
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε hP.αQ_pos.le)
    (add_nonneg hP.κeg_nonneg (inv_pos.mpr hP.μ_pos).le))
theorem deltaStar_le_c0_mul_epsG (P : RSDFOParams) (ε : ℝ) :
    deltaStar P ε ≤ c0Const P * epsG P ε := min_le_left _ _
theorem deltaStar_le_aligned (P : RSDFOParams) (ε : ℝ) :
    deltaStar P ε ≤ P.αQ * ε / (P.κeg + P.μ⁻¹) := min_le_right _ _

end
end ComplexityConstants

/-! ### Cauchy-Point Witness -/

section Witnesses
public section

/-- Canonical `Optimization.cauchyPoint` satisfies `IsCauchyStep` when `0 ≤ P.c₁ ≤ 1 / 2` and
`0 ≤ Δ`. -/
theorem isCauchyStep_cauchyPoint {p : ℕ} {P : RSDFOParams} (hc₁_nonneg : 0 ≤ P.c₁)
    (hc₁_le : P.c₁ ≤ 1 / 2) (mHat : ReducedQuadModel p) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsCauchyStep P mHat Δ
      (Optimization.cauchyPoint (Matrix.toEuclideanCLM (𝕜 := ℝ) mHat.hessHat) mHat.gradHat Δ) := by
  set B := Matrix.toEuclideanCLM (𝕜 := ℝ) mHat.hessHat; set g := mHat.gradHat
  set sHat := Optimization.cauchyPoint B g Δ
  refine ⟨Optimization.norm_cauchyPoint_le B g hΔ, ?_⟩
  set M := max ‖mHat.hessHat‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  by_cases h0 : Δ = 0 ∨ g = 0
  · rcases h0 with rfl | hg
    · rw [show sHat = 0 from Optimization.cauchyPoint_zero_radius B g, sub_self]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc₁_nonneg (norm_nonneg g)) (min_le_left _ _)
    · rw [show sHat = 0 by simp [sHat, hg], sub_self, show mHat.gradHat = 0 from hg, norm_zero,
        mul_zero, zero_mul]
  · rw [not_or] at h0; have hΔ_pos := lt_of_le_of_ne hΔ (Ne.symm h0.1)
    have hg_ne := h0.2; have hg_pos := norm_pos_iff.mpr hg_ne
    have hcurv_le : ⟪g, B g⟫_ℝ ≤ M * ‖g‖ ^ 2 :=
      (le_abs_self _).trans ((abs_real_inner_le_norm g (B g)).trans
        ((mul_le_mul_of_nonneg_left ((B.le_opNorm g).trans (mul_le_mul_of_nonneg_right
          ((Matrix.l2_opNorm_toEuclideanCLM _).trans_le (le_max_left _ _)) hg_pos.le))
          hg_pos.le).trans_eq (by ring)))
    have heval_smul : ∀ t : ℝ,
        mHat.eval 0 - mHat.eval ((-t) • g) = t * ‖g‖ ^ 2 - (1 / 2 : ℝ) * t ^ 2 * ⟪g, B g⟫_ℝ := by
      intro t; rw [mHat.eval_zero_sub, ← Matrix.toEuclideanCLM_apply mHat.hessHat]
      change -⟪g, (-t) • g⟫_ℝ - (1 / 2 : ℝ) * ⟪(-t) • g, B ((-t) • g)⟫_ℝ = _
      rw [inner_smul_right, real_inner_self_eq_norm_sq, map_smul, inner_smul_left, inner_smul_right,
        conj_trivial]; ring
    by_cases hcurv : ‖g‖ ^ 3 ≤ Δ * ⟪g, B g⟫_ℝ
    · have hκ_pos := pos_of_mul_pos_right (lt_of_lt_of_le (pow_pos hg_pos 3) hcurv) hΔ_pos.le
      rw [show mHat.eval 0 - mHat.eval sHat = ‖g‖ ^ 4 / (2 * ⟪g, B g⟫_ℝ) by
        rw [show sHat = -(‖g‖ ^ 2 / ⟪g, B g⟫_ℝ) • g from
          Optimization.cauchyPoint_of_le hΔ_pos hg_ne hcurv, neg_smul, ← neg_smul, heval_smul]
        field_simp [hκ_pos.ne']; ring]
      have h1 : P.c₁ * ‖g‖ * min Δ (‖g‖ / M) ≤ (1 / 2 : ℝ) * ‖g‖ * (‖g‖ / M) :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hc₁_nonneg hg_pos.le)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁_le hg_pos.le)
            (div_nonneg hg_pos.le hM_pos.le))
      exact h1.trans ((by field_simp [hg_pos.ne', hM_pos.ne'] :
          (1 / 2 : ℝ) * ‖g‖ * (‖g‖ / M) = ‖g‖ ^ 4 / (2 * (M * ‖g‖ ^ 2))) ▸
        div_le_div_of_nonneg_left (by positivity) (mul_pos two_pos hκ_pos)
          (mul_le_mul_of_nonneg_left hcurv_le two_pos.le))
    · have hcurv_lt := lt_of_not_ge hcurv
      rw [show mHat.eval 0 - mHat.eval sHat =
          Δ * ‖g‖ - (1 / 2 : ℝ) * (Δ / ‖g‖) ^ 2 * ⟪g, B g⟫_ℝ by
        rw [show sHat = -(Δ / ‖g‖) • g from Optimization.cauchyPoint_of_lt hΔ_pos hg_ne hcurv_lt,
          neg_smul, ← neg_smul, heval_smul]; field_simp [hg_pos.ne']]
      have hquad : (Δ / ‖g‖) ^ 2 * ⟪g, B g⟫_ℝ ≤ Δ * ‖g‖ := by
        have hmul : Δ ^ 2 * ⟪g, B g⟫_ℝ ≤ Δ * ‖g‖ ^ 3 :=
          (by ring : Δ ^ 2 * ⟪g, B g⟫_ℝ = Δ * (Δ * ⟪g, B g⟫_ℝ)).symm ▸
            mul_le_mul_of_nonneg_left hcurv_lt.le hΔ
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hg_pos)]; nlinarith [hmul]
      have h2 : P.c₁ * ‖g‖ * min Δ (‖g‖ / M) ≤ (1 / 2 : ℝ) * ‖g‖ * Δ :=
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hc₁_nonneg hg_pos.le)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁_le hg_pos.le) hΔ)
      linarith

end
end Witnesses

end Papers.arxiv_2102_12016

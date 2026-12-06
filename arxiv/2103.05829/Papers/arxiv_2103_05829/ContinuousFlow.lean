module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, "Generalized
   Continuation Newton Methods and the Trust-Region Updating Strategy for the Underdetermined
   System", arXiv:2103.05829v2, https://arxiv.org/abs/2103.05829, DOI:
   https://doi.org/10.1007/s10915-021-01566-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Generalized Continuous Newton Flow and Merit-Function Motivation

Formalization of the merit-function early-stopping illustration (Section 1) and the generalized
continuous Newton flow properties (Section 2.1, Property 1, and linear ODE example) from
Xin-long Luo and Hang Xiao, *Generalized Continuation Newton Methods and the Trust-Region Updating
Strategy for the Underdetermined System* (`arXiv:2103.05829v2`), under standard Lean axioms.

## Main declarations

* Merit function and early-stopping illustration: `Papers.arxiv_2103_05829.meritFn`,
  `Papers.arxiv_2103_05829.meritFn_def`, `Papers.arxiv_2103_05829.hasGradientAt_meritFn`,
  `Papers.arxiv_2103_05829.tinyExaMatrix`, `Papers.arxiv_2103_05829.tinyExaMap`,
  `Papers.arxiv_2103_05829.tinyExa_unique_zero`,
  `Papers.arxiv_2103_05829.tinyExa_gradient_norm_eq`,
  `Papers.arxiv_2103_05829.tinyExa_gradient_norm_lt`.
* Generalized continuous Newton flow: `Papers.arxiv_2103_05829.IsContinuousNewtonFlowSol`,
  `Papers.arxiv_2103_05829.isContinuousNewtonFlowSol_def`,
  `Papers.arxiv_2103_05829.isContinuousNewtonFlowSol_iff`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_eval_eq`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_eval_eq_zero`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_coord_eq`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_tendsto_coord_zero`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_norm_sq_eq`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_tendsto_zero`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_tendsto_norm_sq_zero`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_tendsto_meritFn_zero`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_eq_zero_of_mapClusterPt`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_exists_zero_of_mapsTo_compact`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_ne_zero_of_mem_Icc`,
  `Papers.arxiv_2103_05829.continuousNewtonFlow_not_tendsto_zero_finite_time`.
* Linear ODE example: `Papers.arxiv_2103_05829.linearNewtonFlowSol`,
  `Papers.arxiv_2103_05829.linearNewtonFlowSol_zero`,
  `Papers.arxiv_2103_05829.linearNewtonFlowSol_isSol`,
  `Papers.arxiv_2103_05829.linearNewtonFlowSol_tendsto_zero`.

## Source correspondence

`ptctrunle_R1.tex` (Section 1, lines 198--233; Section 2.1, lines 290--404):
* Eq. (5) (`ptctrunle_R1.tex:198`): `meritFn`, `meritFn_def`.
* Eq. (6) (`ptctrunle_R1.tex:217`): `hasGradientAt_meritFn`.
* Eq. (7) (`ptctrunle_R1.tex:222--227`): `tinyExaMatrix`, `tinyExaMap`, `tinyExa_unique_zero`,
  `tinyExa_gradient_norm_eq`, `tinyExa_gradient_norm_lt`.
* Section 2.1, Eq. (11) (`ptctrunle_R1.tex:290,311`): `IsContinuousNewtonFlowSol`,
  `isContinuousNewtonFlowSol_def`, `isContinuousNewtonFlowSol_iff`.
* Property 1, Eqs. (12)--(13) (`ptctrunle_R1.tex:328--376`): `continuousNewtonFlow_eval_eq`,
  `continuousNewtonFlow_eval_eq_zero`, `continuousNewtonFlow_coord_eq`,
  `continuousNewtonFlow_tendsto_coord_zero`, `continuousNewtonFlow_norm_sq_eq`,
  `continuousNewtonFlow_tendsto_zero`, `continuousNewtonFlow_tendsto_norm_sq_zero`,
  `continuousNewtonFlow_tendsto_meritFn_zero`,
  `continuousNewtonFlow_eq_zero_of_mapClusterPt`,
  `continuousNewtonFlow_exists_zero_of_mapsTo_compact`,
  `continuousNewtonFlow_ne_zero_of_mem_Icc`,
  `continuousNewtonFlow_not_tendsto_zero_finite_time`.
* Eqs. (14)--(15) (`ptctrunle_R1.tex:395--399`): `linearNewtonFlowSol`, `linearNewtonFlowSol_zero`,
  `linearNewtonFlowSol_isSol`, `linearNewtonFlowSol_tendsto_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_05829

open Filter InnerProductSpace
open scoped InnerProductSpace Matrix Topology

/-! ### Merit Function and Early-Stopping Illustration -/

section MeritFunction

/-- Least-squares merit function `(1 / 2) * ‖F x‖ ^ 2` for solving `F x = 0`. -/
noncomputable def meritFn {E G : Type*} [Norm G] (F : E → G) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖F x‖ ^ 2

/-- Definitional unfolding of `meritFn`. -/
theorem meritFn_def {E G : Type*} [Norm G] (F : E → G) (x : E) :
    meritFn F x = (1 / 2 : ℝ) * ‖F x‖ ^ 2 := by
  rfl

/-- At any `x` with `HasFDerivAt F J x`, the merit function `meritFn F` has gradient
`J† (F x)`. -/
theorem hasGradientAt_meritFn {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {F : E → G} {J : E →L[ℝ] G} {x : E} (hF : HasFDerivAt F J x) :
    HasGradientAt (meritFn F) (J.adjoint (F x)) x := by
  have hsq : HasFDerivAt (fun y ↦ ‖F y‖ ^ 2) (2 • (innerSL ℝ (F x)).comp J) x :=
    hF.norm_sq
  have hhalf := hsq.const_mul (1 / 2 : ℝ)
  have hcongr : (fun y ↦ (1 / 2 : ℝ) * ‖F y‖ ^ 2) = meritFn F := rfl
  have hderiv :
      (1 / 2 : ℝ) • (2 • (innerSL ℝ (F x)).comp J) = toDual ℝ E (J.adjoint (F x)) := by
    ext v
    have hleft :
        ((1 / 2 : ℝ) • (2 • (innerSL ℝ (F x)).comp J)) v = ⟪F x, J v⟫_ℝ := by
      simp [smul_eq_mul]
    have hright : toDual ℝ E (J.adjoint (F x)) v = ⟪F x, J v⟫_ℝ := by
      rw [toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [hleft, hright]
  rw [hasGradientAt_iff_hasFDerivAt, ← hderiv, ← hcongr]
  exact hhalf

/-- Diagonal matrix `diag(1, 10⁻⁶)` from the early-stopping example. -/
noncomputable def tinyExaMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, (10 : ℝ) ^ (-6 : ℤ)]

/-- Continuous linear map on `ℝ²` induced by `tinyExaMatrix`. -/
noncomputable def tinyExaMap :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin tinyExaMatrix).toContinuousLinearMap

private lemma tinyExaMap_apply_coord (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    tinyExaMap x i = tinyExaMatrix i i * x i := by
  change (Matrix.toEuclideanLin tinyExaMatrix x) i = _
  rw [Matrix.toLpLin_apply]
  simp [tinyExaMatrix, Matrix.mulVec_diagonal]

private lemma tinyExaMap_adjoint_eq :
    tinyExaMap.adjoint = tinyExaMap := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, tinyExaMap_apply_coord]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The linear system `tinyExaMap x = 0` has the unique solution `x = 0`. -/
theorem tinyExa_unique_zero : ∀ x, tinyExaMap x = 0 ↔ x = 0 := by
  intro x
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ map_zero tinyExaMap⟩
  ext i
  have hci : (tinyExaMap x) i = (0 : EuclideanSpace ℝ (Fin 2)) i :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hx
  rw [tinyExaMap_apply_coord] at hci
  fin_cases i <;> simp [tinyExaMatrix] at hci ⊢ <;> linarith

/-- Along the second coordinate axis `x = (0, c)`, the gradient of `meritFn tinyExaMap` has
Euclidean norm `10⁻¹² * |c|`. -/
theorem tinyExa_gradient_norm_eq (c : ℝ) :
    ‖gradient (meritFn tinyExaMap) (WithLp.toLp 2 ![0, c])‖ =
      (10 : ℝ) ^ (-12 : ℤ) * |c| := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, c]
  have hgrad : gradient (meritFn tinyExaMap) x = tinyExaMap.adjoint (tinyExaMap x) :=
    (hasGradientAt_meritFn tinyExaMap.hasFDerivAt).gradient
  rw [hgrad, tinyExaMap_adjoint_eq]
  have hval : tinyExaMap (tinyExaMap x) =
      WithLp.toLp 2 ![0, (10 : ℝ) ^ (-12 : ℤ) * c] := by
    ext i
    rw [tinyExaMap_apply_coord, tinyExaMap_apply_coord]
    fin_cases i
    · simp [x, tinyExaMatrix]
    · simp only [tinyExaMatrix, Matrix.diagonal_apply_eq, x]
      norm_num [← mul_assoc]
  rw [hval]
  have hnorm_sq : ‖(WithLp.toLp 2 ![0, (10 : ℝ) ^ (-12 : ℤ) * c] :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ((10 : ℝ) ^ (-12 : ℤ) * |c|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [zero_pow two_ne_zero, zero_add, mul_pow, mul_pow, sq_abs]
  have hpos : 0 ≤ (10 : ℝ) ^ (-12 : ℤ) * |c| := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_sq hpos]

/-- Early-stop illustration: for `x = (0, c)` with `|c| < 10⁶`, `‖∇ (meritFn tinyExaMap) x‖` is
already strictly below `10⁻⁶`. -/
theorem tinyExa_gradient_norm_lt {c : ℝ} (hc : |c| < (10 : ℝ) ^ (6 : ℤ)) :
    ‖gradient (meritFn tinyExaMap) (WithLp.toLp 2 ![0, c])‖ < (10 : ℝ) ^ (-6 : ℤ) := by
  rw [tinyExa_gradient_norm_eq c]
  have hmul : (10 : ℝ) ^ (-12 : ℤ) * |c| < (10 : ℝ) ^ (-12 : ℤ) * (10 : ℝ) ^ (6 : ℤ) :=
    mul_lt_mul_of_pos_left hc (by positivity)
  refine hmul.trans_eq ?_
  norm_num

end MeritFunction

/-! ### Generalized Continuous Newton Flow -/

section ContinuousNewtonFlow

/-- A trajectory `x : ℝ → ℝⁿ` is a solution of the generalized continuous Newton flow for
`F : ℝⁿ → ℝᵐ` on a time set `I : Set ℝ` if at every `t ∈ I`, `F` is differentiable at `x t`,
`x` is differentiable at `t`, and `-J(x t) (dx/dt)(t) = F (x t)`. -/
def IsContinuousNewtonFlowSol {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ F (x t) ∧ DifferentiableAt ℝ x t ∧
    -(fderiv ℝ F (x t) (deriv x t)) = F (x t)

/-- Definitional unfolding of `IsContinuousNewtonFlowSol`. -/
theorem isContinuousNewtonFlowSol_def {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsContinuousNewtonFlowSol F x I ↔
      ∀ t ∈ I, DifferentiableAt ℝ F (x t) ∧ DifferentiableAt ℝ x t ∧
        -(fderiv ℝ F (x t) (deriv x t)) = F (x t) := by
  rfl

/-- Characterization of `IsContinuousNewtonFlowSol` matching `-J(x(t)) x'(t) = F(x(t))`. -/
@[simp, grind =]
theorem isContinuousNewtonFlowSol_iff {m n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsContinuousNewtonFlowSol F x I ↔
      ∀ t ∈ I, DifferentiableAt ℝ F (x t) ∧ DifferentiableAt ℝ x t ∧
        -(fderiv ℝ F (x t) (deriv x t)) = F (x t) := by
  rfl

private lemma continuousNewtonFlow_exp_smul_deriv_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hsol : IsContinuousNewtonFlowSol F x I) :
    ∀ t ∈ I, HasDerivAt (fun s ↦ Real.exp s • F (x s)) 0 t := by
  intro t ht
  obtain ⟨hFt, hxt, hode⟩ := hsol t ht
  have hcomp : HasDerivAt (fun s ↦ F (x s)) (fderiv ℝ F (x t) (deriv x t)) t :=
    hFt.hasFDerivAt.comp_hasDerivAt t hxt.hasDerivAt
  have hexp : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have hprod := HasDerivAt.fun_smul hexp hcomp
  have hzero : Real.exp t • fderiv ℝ F (x t) (deriv x t) + Real.exp t • F (x t) = 0 := by
    have hneg : fderiv ℝ F (x t) (deriv x t) = -F (x t) := neg_eq_iff_eq_neg.mp hode
    rw [hneg, smul_neg, neg_add_cancel]
  simpa [hzero] using hprod

/-- Exponential residual law along the continuous Newton flow on any convex time set `I`:
`F (x t) = exp (-(t - t0)) • F (x t0)` for all `t0, t ∈ I`. -/
theorem continuousNewtonFlow_eval_eq {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsContinuousNewtonFlowSol F x I)
    {t0 t : ℝ} (ht0 : t0 ∈ I) (ht : t ∈ I) :
    F (x t) = Real.exp (-(t - t0)) • F (x t0) := by
  let g : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ Real.exp s • F (x s)
  have hg : ∀ s ∈ I, HasDerivWithinAt g 0 I s := fun s hs ↦
    (continuousNewtonFlow_exp_smul_deriv_zero hsol s hs).hasDerivWithinAt
  have hnorm : ∀ s ∈ I, ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ 0 := fun _ _ ↦ norm_zero.le
  have hdiff_zero := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hg hnorm ht0 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdiff_zero
  have hscale : Real.exp (-t) • g t = Real.exp (-t) • g t0 :=
    congrArg (Real.exp (-t) • ·) hdiff_zero
  dsimp [g] at hscale
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
    smul_smul, ← Real.exp_add, show -t + t0 = -(t - t0) by ring] at hscale
  exact hscale

/-- Exponential residual law anchored at `t0 = 0`: `F (x t) = exp (-t) • F (x 0)`. -/
theorem continuousNewtonFlow_eval_eq_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsContinuousNewtonFlowSol F x I)
    (h0 : (0 : ℝ) ∈ I) {t : ℝ} (ht : t ∈ I) :
    F (x t) = Real.exp (-t) • F (x 0) := by
  simpa using continuousNewtonFlow_eval_eq hI hsol h0 ht

/-- Coordinatewise exponential residual law: every component `F (x t) i` decays as
`exp (-(t - t0)) * F (x t0) i`. -/
theorem continuousNewtonFlow_coord_eq {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsContinuousNewtonFlowSol F x I)
    {t0 t : ℝ} (ht0 : t0 ∈ I) (ht : t ∈ I) (i : Fin m) :
    F (x t) i = Real.exp (-(t - t0)) * F (x t0) i := by
  rw [continuousNewtonFlow_eval_eq hI hsol ht0 ht, PiLp.smul_apply, smul_eq_mul]

/-- Every coordinate component `F (x t) i` converges to `0` as `t → ∞`. -/
theorem continuousNewtonFlow_tendsto_coord_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t0 : ℝ}
    (hsol : IsContinuousNewtonFlowSol F x (Set.Ici t0)) (i : Fin m) :
    Tendsto (fun t ↦ F (x t) i) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-(t - t0)) * F (x t0) i) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t - t0))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_atTop_add_const_right atTop (-t0) tendsto_id)
    simpa using hexp.mul_const (F (x t0) i)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop t0] with t ht
  exact (continuousNewtonFlow_coord_eq (convex_Ici t0) hsol Set.self_mem_Ici ht i).symm

/-- Squared Euclidean norm identity along the continuous Newton flow:
`‖F (x t)‖ ^ 2 = exp (-2 * (t - t0)) * ‖F (x t0)‖ ^ 2`. -/
theorem continuousNewtonFlow_norm_sq_eq {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ}
    (hI : Convex ℝ I) (hsol : IsContinuousNewtonFlowSol F x I)
    {t0 t : ℝ} (ht0 : t0 ∈ I) (ht : t ∈ I) :
    ‖F (x t)‖ ^ 2 = Real.exp (-2 * (t - t0)) * ‖F (x t0)‖ ^ 2 := by
  rw [continuousNewtonFlow_eval_eq hI hsol ht0 ht, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

/-- The residual vector `F (x t)` converges to `0` as `t → ∞`. -/
theorem continuousNewtonFlow_tendsto_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t0 : ℝ}
    (hsol : IsContinuousNewtonFlowSol F x (Set.Ici t0)) :
    Tendsto (fun t ↦ F (x t)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-(t - t0)) • F (x t0)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t - t0))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_atTop_add_const_right atTop (-t0) tendsto_id)
    simpa using hexp.smul_const (F (x t0))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop t0] with t ht
  exact (continuousNewtonFlow_eval_eq (convex_Ici t0) hsol Set.self_mem_Ici ht).symm

/-- The squared residual norm `‖F (x t)‖ ^ 2` converges to `0` as `t → ∞`. -/
theorem continuousNewtonFlow_tendsto_norm_sq_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t0 : ℝ}
    (hsol : IsContinuousNewtonFlowSol F x (Set.Ici t0)) :
    Tendsto (fun t ↦ ‖F (x t)‖ ^ 2) atTop (𝓝 0) := by
  simpa using ((continuousNewtonFlow_tendsto_zero hsol).norm).pow 2

/-- The least-squares merit function `meritFn F (x t)` converges to `0` as `t → ∞`. -/
theorem continuousNewtonFlow_tendsto_meritFn_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t0 : ℝ}
    (hsol : IsContinuousNewtonFlowSol F x (Set.Ici t0)) :
    Tendsto (fun t ↦ meritFn F (x t)) atTop (𝓝 0) := by
  have hfn : (fun t ↦ meritFn F (x t)) = fun t ↦ (1 / 2 : ℝ) * ‖F (x t)‖ ^ 2 :=
    funext fun t ↦ meritFn_def F (x t)
  rw [hfn]
  simpa using (continuousNewtonFlow_tendsto_norm_sq_zero hsol).const_mul (1 / 2 : ℝ)

/-- Every cluster point `xStar` of a continuous Newton flow trajectory as `t → ∞` at which `F` is
continuous satisfies `F xStar = 0`. -/
theorem continuousNewtonFlow_eq_zero_of_mapClusterPt {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t0 : ℝ}
    (hsol : IsContinuousNewtonFlowSol F x (Set.Ici t0))
    {xStar : EuclideanSpace ℝ (Fin n)} (hcl : MapClusterPt xStar atTop x)
    (hcont : ContinuousAt F xStar) : F xStar = 0 := by
  have hcl_F : ClusterPt (F xStar) (Filter.map (F ∘ x) atTop) :=
    hcl.continuousAt_comp hcont
  have htend : Filter.map (F ∘ x) atTop ≤ 𝓝 (0 : EuclideanSpace ℝ (Fin m)) :=
    continuousNewtonFlow_tendsto_zero hsol
  have hcl_zero : ClusterPt (F xStar) (𝓝 (0 : EuclideanSpace ℝ (Fin m))) :=
    hcl_F.mono htend
  by_contra hne_zero
  exact hcl_zero.neBot.ne ((disjoint_nhds_nhds.mpr hne_zero).eq_bot)

/-- If a continuous Newton flow trajectory stays inside a compact set `K` on `[t0, ∞)` where `F`
is continuous on `K`, then `x` admits a cluster point `xStar ∈ K` with `F xStar = 0`. -/
theorem continuousNewtonFlow_exists_zero_of_mapsTo_compact {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t0 : ℝ}
    (hsol : IsContinuousNewtonFlowSol F x (Set.Ici t0))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hmaps : Set.MapsTo x (Set.Ici t0) K) (hcont : ContinuousOn F K) :
    ∃ xStar ∈ K, MapClusterPt xStar atTop x ∧ F xStar = 0 := by
  have hle : Filter.map x atTop ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    filter_upwards [eventually_ge_atTop t0] with t ht
    exact hmaps ht
  obtain ⟨xStar, hxStar_mem, hxStar_cl⟩ := hK.exists_mapClusterPt hle
  refine ⟨xStar, hxStar_mem, hxStar_cl, ?_⟩
  have hcont_within : Tendsto F (𝓝[K] xStar) (𝓝 (F xStar)) := hcont.continuousWithinAt hxStar_mem
  have hcl_within : (𝓝[K] xStar ⊓ Filter.map x atTop).NeBot := by
    have hinf_le : 𝓝 xStar ⊓ Filter.map x atTop ≤ 𝓝[K] xStar ⊓ Filter.map x atTop := by
      rw [nhdsWithin, inf_assoc]
      exact le_inf inf_le_left (le_inf (le_trans inf_le_right hle) inf_le_right)
    exact hxStar_cl.neBot.mono hinf_le
  have hcl_F : ClusterPt (F xStar) (Filter.map (F ∘ x) atTop) := by
    have h1 : Tendsto F (𝓝[K] xStar ⊓ Filter.map x atTop) (𝓝 (F xStar)) :=
      hcont_within.mono_left inf_le_left
    have h2 : Tendsto F (𝓝[K] xStar ⊓ Filter.map x atTop) (Filter.map (F ∘ x) atTop) := by
      rw [Filter.tendsto_iff_comap]
      exact inf_le_right.trans (Filter.le_comap_map)
    exact (tendsto_inf.2 ⟨h1, h2⟩).neBot (hx := hcl_within)
  have htend : Filter.map (F ∘ x) atTop ≤ 𝓝 (0 : EuclideanSpace ℝ (Fin m)) :=
    continuousNewtonFlow_tendsto_zero hsol
  have hcl_zero : ClusterPt (F xStar) (𝓝 (0 : EuclideanSpace ℝ (Fin m))) :=
    hcl_F.mono htend
  by_contra hne_zero
  exact hcl_zero.neBot.ne ((disjoint_nhds_nhds.mpr hne_zero).eq_bot)

/-- Along any closed finite time interval `[t0, T]` with `F (x t0) ≠ 0`, `F (x t)` never
vanishes. -/
theorem continuousNewtonFlow_ne_zero_of_mem_Icc {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t0 T : ℝ}
    (hsol : IsContinuousNewtonFlowSol F x (Set.Icc t0 T)) (ht0T : t0 ≤ T)
    (hinit : F (x t0) ≠ 0) : ∀ t ∈ Set.Icc t0 T, F (x t) ≠ 0 := by
  intro t ht
  rw [continuousNewtonFlow_eval_eq (convex_Icc t0 T) hsol ⟨le_rfl, ht0T⟩ ht]
  exact smul_ne_zero (Real.exp_ne_zero _) hinit

/-- Non-convergence to a zero in finite time: if `t0 < T`, `x` solves the continuous Newton
flow on `[t0, T)`, `F (x t0) ≠ 0`, `x t → xStar` as `t → T⁻`, and `F` is continuous at `xStar`,
then `F xStar = exp (-(T - t0)) • F (x t0)` and `F xStar ≠ 0`. -/
theorem continuousNewtonFlow_not_tendsto_zero_finite_time {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t0 T : ℝ} (ht0T : t0 < T)
    (hsol : IsContinuousNewtonFlowSol F x (Set.Ico t0 T)) (hinit : F (x t0) ≠ 0)
    {xStar : EuclideanSpace ℝ (Fin n)} (hx_lim : Tendsto x (𝓝[<] T) (𝓝 xStar))
    (hcont : ContinuousAt F xStar) :
    F xStar = Real.exp (-(T - t0)) • F (x t0) ∧ F xStar ≠ 0 := by
  have h1 : Tendsto (fun t ↦ F (x t)) (𝓝[<] T) (𝓝 (F xStar)) := hcont.tendsto.comp hx_lim
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-(t - t0)) • F (x t0)) (𝓝[<] T)
      (𝓝 (Real.exp (-(T - t0)) • F (x t0))) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t - t0))) (𝓝[<] T)
        (𝓝 (Real.exp (-(T - t0)))) := by
      have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (-(t - t0))) := by fun_prop
      exact hcont_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hexp.smul_const (F (x t0))
  have h1' : Tendsto (fun t : ℝ ↦ Real.exp (-(t - t0)) • F (x t0)) (𝓝[<] T) (𝓝 (F xStar)) := by
    refine h1.congr' ?_
    filter_upwards [Ico_mem_nhdsLT ht0T] with t ht
    exact continuousNewtonFlow_eval_eq (convex_Ico t0 T) hsol ⟨le_rfl, ht0T⟩ ht
  have hne_lt : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨t0, ht0T⟩
  have hEq : F xStar = Real.exp (-(T - t0)) • F (x t0) := tendsto_nhds_unique' hne_lt h1' h2
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact smul_ne_zero (Real.exp_ne_zero _) hinit

end ContinuousNewtonFlow

/-! ### Linear Continuous Newton Flow Example -/

section LinearExample

/-- Explicit trajectory `t ↦ exp (-t) • x0` solving the linear Newton flow `A (dx/dt) = -A x`. -/
noncomputable def linearNewtonFlowSol {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Real.exp (-t) • x0

/-- Definitional unfolding of `linearNewtonFlowSol`. -/
theorem linearNewtonFlowSol_def {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    linearNewtonFlowSol x0 t = Real.exp (-t) • x0 := by
  rfl

/-- At `t = 0`, `linearNewtonFlowSol x0 0 = x0`. -/
@[simp, grind =]
theorem linearNewtonFlowSol_zero {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n)) :
    linearNewtonFlowSol x0 0 = x0 := by
  simp [linearNewtonFlowSol]

/-- For every continuous linear operator `A : ℝⁿ →L[ℝ] ℝᵐ` and initial vector `x0`,
`linearNewtonFlowSol x0` solves the continuous Newton flow for `A` on all of `ℝ`. -/
theorem linearNewtonFlowSol_isSol {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x0 : EuclideanSpace ℝ (Fin n)) :
    IsContinuousNewtonFlowSol A (linearNewtonFlowSol x0) Set.univ := by
  intro t _
  have hfn : linearNewtonFlowSol x0 = fun s : ℝ ↦ Real.exp (-s) • x0 := rfl
  have hx_has : HasDerivAt (linearNewtonFlowSol x0) (-Real.exp (-t) • x0) t := by
    rw [hfn]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using h
    simpa [neg_smul] using hexp.smul_const x0
  refine ⟨A.differentiableAt, hx_has.differentiableAt, ?_⟩
  rw [A.fderiv, hx_has.deriv, map_smul, neg_smul, neg_neg, ← map_smul, linearNewtonFlowSol]

/-- As `t → ∞`, `linearNewtonFlowSol x0 t` converges to `0`. -/
theorem linearNewtonFlowSol_tendsto_zero {n : ℕ} (x0 : EuclideanSpace ℝ (Fin n)) :
    Tendsto (linearNewtonFlowSol x0) atTop (𝓝 0) := by
  have hfn : linearNewtonFlowSol x0 = fun s : ℝ ↦ Real.exp (-s) • x0 := rfl
  rw [hfn]
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const x0

end LinearExample

end Papers.arxiv_2103_05829

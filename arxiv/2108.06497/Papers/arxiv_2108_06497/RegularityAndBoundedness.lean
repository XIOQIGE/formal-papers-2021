module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, A. K. Das, R. Jana, "Bounded
   Homotopy Path Approach to Find the Solution of Linear Complementarity Problems",
   arXiv:2108.06497 (v2), https://arxiv.org/abs/2108.06497. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.ParametricTransversality
public import PaperLib.Geometry.Manifold.RegularLevelTrajectory
public import Papers.arxiv_2108_06497.HomotopySystem
public import Papers.arxiv_2108_06497.PathBoundedness

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Regularity and Limiting Convergence of the KKT Homotopy Path

This module formalizes the Jacobian nondegeneracy, smooth trajectory existence (Theorem 3.1),
and limiting-system convergence (Theorem 3.5) of Dutta, Das, and Jana
(`arXiv:2108.06497` v2, `homotopy.tex:311-437`), while re-exporting the boundedness theorems of
`Papers.arxiv_2108_06497.PathBoundedness`:

1. **Jacobian nondegeneracy**: bijectivity of the parameter Jacobian `∂H/∂y⁽⁰⁾` for `y⁽⁰⁾ ∈ ℱ₁`
   and `λ > 0` (`fderiv_kktHomotopy_param_bijective`), surjectivity of the joint Jacobian
   (`fderiv_kktHomotopy_joint_surjective`), and bijectivity of the state Jacobian `∂H/∂y` at
   `λ = 1` (`fderiv_kktHomotopyAt_one_bijective`).
2. **Existence and smoothness of the homotopy path (Theorem 3.1, ``)**: for almost
   every (and a dense set of) `y⁽⁰⁾ ∈ ℱ₁`, `0` is a regular value of `(y, λ) ↦ H(y, y⁽⁰⁾, λ)` on
   `ℱ₁ × (0, ∞)` and there exists a unit-speed smooth trajectory starting at `(y⁽⁰⁾, 1)` with
   strictly negative initial `λ`-velocity (`ae_isRegularValue_kktHomotopy`,
   `dense_isRegularValue_kktHomotopy`, `exists_smoothCurve_kktHomotopy`).
3. **Convergence to the limiting system as `λ → 0` (Theorem 3.5, ``)**: combining
   boundedness of `homotopyZeroSet A q y₀` (`isBounded_homotopyZeroSet`) with the trajectory from
   Theorem 3.1, `exists_limit_point_limitingSystem_of_isBounded_homotopyZeroSet` and
   `exists_limit_point_limitingSystem` show that the trajectory accumulates at `ℱ̄₁ × {0}` and
   every cluster point as `s → sMax⁻` lies in `ℱ̄₁ × {0}` and solves the limiting KKT system
   (see also `limitingSystem_of_mem_closure_homotopyZeroSet`), witnessed by
   `exists_limit_point_limitingSystem_witness`.

## Main declarations

- `Papers.arxiv_2108_06497.fderiv_kktHomotopy_param_bijective`,
  `Papers.arxiv_2108_06497.fderiv_kktHomotopy_param_surjective`,
  `Papers.arxiv_2108_06497.fderiv_kktHomotopy_joint_surjective`,
  `Papers.arxiv_2108_06497.fderiv_kktHomotopyAt_one_bijective`.
- `Papers.arxiv_2108_06497.ae_isRegularValue_kktHomotopy`,
  `Papers.arxiv_2108_06497.dense_isRegularValue_kktHomotopy`,
  `Papers.arxiv_2108_06497.exists_smoothCurve_kktHomotopy`.
- `Papers.arxiv_2108_06497.exists_limit_point_limitingSystem_of_isBounded_homotopyZeroSet`,
  `Papers.arxiv_2108_06497.exists_limit_point_limitingSystem`,
  `Papers.arxiv_2108_06497.limitingSystem_of_mem_closure_homotopyZeroSet`,
  `Papers.arxiv_2108_06497.exists_limit_point_limitingSystem_witness`.

## Source correspondence

Read against `homotopy.tex` (v2):

- Theorem 3.1 (``) and Jacobian wrt `y⁽⁰⁾` (`homotopy.tex:311-325`):
  `fderiv_kktHomotopy_param_bijective`, `fderiv_kktHomotopy_param_surjective`,
  `fderiv_kktHomotopy_joint_surjective`, `ae_isRegularValue_kktHomotopy`,
  `dense_isRegularValue_kktHomotopy`, `exists_smoothCurve_kktHomotopy`.
- Jacobian wrt `y` at `λ = 1` (`homotopy.tex:325, 602-622`):
  `fderiv_kktHomotopyAt_one_bijective`.
- Theorem 3.5 (``, `homotopy.tex:417-437`):
  `exists_limit_point_limitingSystem_of_isBounded_homotopyZeroSet`,
  `exists_limit_point_limitingSystem`, `limitingSystem_of_mem_closure_homotopyZeroSet`,
  `exists_limit_point_limitingSystem_witness`.
-/

public section

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2108_06497

/-! ### Jacobians with respect to `y⁽⁰⁾` and `y` -/

section Jacobians

private noncomputable def paramDerivCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (y₀ : ExtPoint n) (lam : ℝ) : ExtPoint n →L[ℝ] ExtPoint n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dy ↦
        ((-lam) • dy.1,
         (-lam) • (Matrix.diagonal y₀.2.1 *ᵥ dy.1 + Matrix.diagonal y₀.1 *ᵥ dy.2.1),
         (-lam) • (Matrix.diagonal y₀.2.2 *ᵥ (A *ᵥ dy.1) +
           Matrix.diagonal (A *ᵥ y₀.1 + q) *ᵥ dy.2.2))
      map_add' := fun u v ↦ by ext i <;> simp [mulVec_add, mul_add] <;> ring
      map_smul' := fun c u ↦ by ext i <;> simp [mulVec_smul] <;> ring }

private lemma hasFDerivAt_kktHomotopy_param {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (y₀ y : ExtPoint n) (lam : ℝ) :
    HasFDerivAt (fun y₀' ↦ kktHomotopy A q y₀' y lam) (paramDerivCLM A q y₀ lam) y₀ := by
  let π₁ : ExtPoint n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin n → ℝ))
  let π₂ : ExtPoint n →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
    ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin n → ℝ))
  let π₂₁ : ExtPoint n →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).comp π₂
  let π₂₂ : ExtPoint n →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).comp π₂
  let LA : ExtPoint n →L[ℝ] (Fin n → ℝ) := A.mulVecLin.toContinuousLinearMap.comp π₁
  have h1 : HasFDerivAt (fun y₀' : ExtPoint n ↦ (kktHomotopy A q y₀' y lam).1)
      ((-lam) • π₁) y₀ := by
    have heq : (fun y₀' : ExtPoint n ↦ (kktHomotopy A q y₀' y lam).1) =
        fun y₀' ↦ (1 - lam) • ((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2) +
          lam • (y.1 - y₀'.1) := by
      ext y₀' i; simp [kktHomotopy_fst_apply]
    rw [heq]
    have hd := (hasFDerivAt_const
      ((1 - lam) • ((A + Aᵀ) *ᵥ y.1 + q - y.2.1 - Aᵀ *ᵥ y.2.2)) y₀).add
      (((hasFDerivAt_const y.1 y₀).sub π₁.hasFDerivAt).const_smul lam)
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
    ext i; simp [π₁, smul_eq_mul]
  have h21 : HasFDerivAt (fun y₀' : ExtPoint n ↦ (kktHomotopy A q y₀' y lam).2.1)
      (ContinuousLinearMap.pi fun i : Fin n ↦ (-lam) •
        (y₀.2.1 i • ((ContinuousLinearMap.proj i).comp π₁) +
          y₀.1 i • ((ContinuousLinearMap.proj i).comp π₂₁))) y₀ := by
    have heq : (fun y₀' : ExtPoint n ↦ (kktHomotopy A q y₀' y lam).2.1) =
        fun y₀' i ↦ y.2.1 i * y.1 i - lam * (y₀'.2.1 i * y₀'.1 i) := by
      ext y₀' i; simp [kktHomotopy_snd_fst_apply]
    rw [heq, hasFDerivAt_pi]
    intro i
    let c₁ : ExtPoint n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp π₁
    let c₂₁ : ExtPoint n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp π₂₁
    have hd := (hasFDerivAt_const (y.2.1 i * y.1 i) y₀).sub
      ((c₂₁.hasFDerivAt.mul c₁.hasFDerivAt).const_mul lam)
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, smul_add, zero_sub,
      neg_add_rev, add_apply, neg_apply, smul_apply, smul_eq_mul, neg_smul, c₂₁, π₂₁, π₂, c₁, π₁]
    ring
  have h22 : HasFDerivAt (fun y₀' : ExtPoint n ↦ (kktHomotopy A q y₀' y lam).2.2)
      (ContinuousLinearMap.pi fun i : Fin n ↦ (-lam) •
        (y₀.2.2 i • ((ContinuousLinearMap.proj i).comp LA) +
          (A *ᵥ y₀.1 + q) i • ((ContinuousLinearMap.proj i).comp π₂₂))) y₀ := by
    have heq : (fun y₀' : ExtPoint n ↦ (kktHomotopy A q y₀' y lam).2.2) =
        fun y₀' i ↦ y.2.2 i * (A *ᵥ y.1 + q) i -
          lam * (y₀'.2.2 i * (A *ᵥ y₀'.1 + q) i) := by
      ext y₀' i; simp [kktHomotopy_snd_snd_apply]
    rw [heq, hasFDerivAt_pi]
    intro i
    let cA : ExtPoint n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp LA
    let c₂₂ : ExtPoint n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp π₂₂
    have hd := (hasFDerivAt_const (y.2.2 i * (A *ᵥ y.1 + q) i) y₀).sub
      ((c₂₂.hasFDerivAt.mul (cA.hasFDerivAt.add (hasFDerivAt_const (q i) y₀))).const_mul lam)
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
    have hLA : (LA dy) i = (A *ᵥ dy.1) i := rfl
    have hLA0 : (LA y₀) i = (A *ᵥ y₀.1) i := rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, add_zero, Pi.add_apply, hLA0, smul_add, zero_sub,
      neg_add_rev, add_apply, neg_apply, smul_apply, smul_eq_mul, hLA, neg_smul, c₂₂, π₂₂, π₂,
      cA]
    ring
  refine (h1.prodMk (h21.prodMk h22)).congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
  ext i
  · simp [paramDerivCLM, π₁, smul_eq_mul]
  · simp [paramDerivCLM, π₁, π₂₁, π₂, mulVec_diagonal, smul_eq_mul]
  · simp [paramDerivCLM, π₁, π₂₂, π₂, LA, -Matrix.mulVec_mulVec, mulVec_diagonal, smul_eq_mul]

/-- For `y₀ ∈ extendedFeasibleSet A q` and `0 < lam`, the partial derivative of `kktHomotopy`
with respect to `y₀` is bijective (Theorem 3.1, `homotopy.tex:318-322`). -/
theorem fderiv_kktHomotopy_param_bijective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) (y : ExtPoint n)
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Bijective (fderiv ℝ (fun y₀' ↦ kktHomotopy A q y₀' y lam) y₀) := by
  rw [(hasFDerivAt_kktHomotopy_param A q y₀ y lam).fderiv]
  obtain ⟨hfeas, _, _⟩ := mem_extendedFeasibleSet.1 hy₀
  obtain ⟨hx₀, hAx₀⟩ := mem_feasibleSet.1 hfeas
  have hneg : -lam ≠ 0 := neg_ne_zero.2 hlam.ne'
  have hinj : Function.Injective (paramDerivCLM A q y₀ lam).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro dy hdy
    rw [LinearMap.mem_ker] at hdy
    have h1 : dy.1 = 0 := by
      ext i
      have hi := congrFun (congrArg Prod.fst hdy) i
      simp only [ContinuousLinearMap.coe_coe, paramDerivCLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Prod.fst_zero, Pi.zero_apply,
        mul_eq_zero, hneg, false_or] at hi
      exact hi
    have h21 : dy.2.1 = 0 := by
      ext i
      have hi := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.1) hdy) i
      simp only [ContinuousLinearMap.coe_coe, paramDerivCLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.add_apply, mulVec_diagonal,
        smul_eq_mul, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, h1, mul_zero, zero_add,
        mul_eq_zero, hneg, false_or, (hx₀ i).ne'] at hi
      exact hi
    have h22 : dy.2.2 = 0 := by
      ext i
      have hi := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.2) hdy) i
      simp only [ContinuousLinearMap.coe_coe, paramDerivCLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.add_apply, mulVec_diagonal,
        smul_eq_mul, Prod.snd_zero, Pi.zero_apply, h1, mulVec_zero, zero_add,
        mul_eq_zero, hneg, false_or] at hi
      exact hi.resolve_left (hAx₀ i).ne'
    exact Prod.ext h1 (Prod.ext h21 h22)
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- For `y₀ ∈ extendedFeasibleSet A q` and `0 < lam`, the partial derivative of `kktHomotopy`
with respect to `y₀` is surjective (Theorem 3.1, `homotopy.tex:318-322`). -/
theorem fderiv_kktHomotopy_param_surjective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) (y : ExtPoint n)
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective (fderiv ℝ (fun y₀' ↦ kktHomotopy A q y₀' y lam) y₀) :=
  (fderiv_kktHomotopy_param_bijective hy₀ y hlam).2

/-- For `y₀ ∈ extendedFeasibleSet A q` and `0 < lam`, the joint Fréchet derivative of
`(y₀, (y, lam)) ↦ kktHomotopy A q y₀ y lam` is surjective
(Theorem 3.1, `homotopy.tex:316-323`). -/
theorem fderiv_kktHomotopy_joint_surjective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) (y : ExtPoint n)
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective
      (fderiv ℝ (fun p : ExtPoint n × (ExtPoint n × ℝ) ↦ kktHomotopy A q p.1 p.2.1 p.2.2)
        (y₀, (y, lam))) := by
  intro target
  obtain ⟨dy₀, hdy₀⟩ := fderiv_kktHomotopy_param_surjective hy₀ y hlam target
  refine ⟨(dy₀, 0), ?_⟩
  have hcomp : (fun y₀' : ExtPoint n ↦ kktHomotopy A q y₀' y lam) =
      (fun p : ExtPoint n × (ExtPoint n × ℝ) ↦ kktHomotopy A q p.1 p.2.1 p.2.2) ∘
        fun y₀' ↦ (y₀', (y, lam)) := rfl
  have hdiff : DifferentiableAt ℝ
      (fun p : ExtPoint n × (ExtPoint n × ℝ) ↦ kktHomotopy A q p.1 p.2.1 p.2.2)
      (y₀, (y, lam)) := by
    have hswap : (fun p : ExtPoint n × (ExtPoint n × ℝ) ↦ kktHomotopy A q p.1 p.2.1 p.2.2) =
        (fun q' : ExtPoint n × ExtPoint n × ℝ ↦ kktHomotopy A q q'.2.1 q'.1 q'.2.2) ∘
          fun p ↦ (p.2.1, p.1, p.2.2) := rfl
    rw [hswap]
    exact ((contDiff_kktHomotopy A q).differentiable WithTop.top_ne_zero).differentiableAt.comp _
      (by fun_prop)
  have hins : HasFDerivAt (fun y₀' : ExtPoint n ↦ (y₀', (y, lam)))
      ((ContinuousLinearMap.id ℝ (ExtPoint n)).prod 0) y₀ :=
    (hasFDerivAt_id y₀).prodMk (hasFDerivAt_const (y, lam) y₀)
  rw [hcomp, fderiv_comp y₀ hdiff hins.differentiableAt, hins.fderiv] at hdy₀
  simpa using hdy₀

private noncomputable def stateDerivAtOneCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (y₀ : ExtPoint n) : ExtPoint n →L[ℝ] ExtPoint n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dy ↦
        (dy.1,
         Matrix.diagonal y₀.2.1 *ᵥ dy.1 + Matrix.diagonal y₀.1 *ᵥ dy.2.1,
         Matrix.diagonal y₀.2.2 *ᵥ (A *ᵥ dy.1) + Matrix.diagonal (A *ᵥ y₀.1 + q) *ᵥ dy.2.2)
      map_add' := fun u v ↦ by
        ext i
        · rfl
        · simp [mulVec_add]; ring
        · simp [mulVec_add]; ring
      map_smul' := fun c u ↦ by ext i <;> simp [mulVec_smul] }

private lemma hasFDerivAt_kktHomotopy_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (y₀ : ExtPoint n) :
    HasFDerivAt (fun y ↦ kktHomotopy A q y₀ y 1) (stateDerivAtOneCLM A q y₀) y₀ := by
  let π₁ : ExtPoint n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin n → ℝ))
  let π₂ : ExtPoint n →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
    ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin n → ℝ))
  let π₂₁ : ExtPoint n →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).comp π₂
  let π₂₂ : ExtPoint n →L[ℝ] (Fin n → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).comp π₂
  let LA : ExtPoint n →L[ℝ] (Fin n → ℝ) := A.mulVecLin.toContinuousLinearMap.comp π₁
  have h1 : HasFDerivAt (fun y : ExtPoint n ↦ (kktHomotopy A q y₀ y 1).1) π₁ y₀ := by
    have heq : (fun y : ExtPoint n ↦ (kktHomotopy A q y₀ y 1).1) = fun y ↦ y.1 - y₀.1 := by
      ext y i; simp [kktHomotopy_fst_apply]
    rw [heq]
    exact π₁.hasFDerivAt.sub_const y₀.1
  have h21 : HasFDerivAt (fun y : ExtPoint n ↦ (kktHomotopy A q y₀ y 1).2.1)
      (ContinuousLinearMap.pi fun i : Fin n ↦
        y₀.2.1 i • ((ContinuousLinearMap.proj i).comp π₁) +
          y₀.1 i • ((ContinuousLinearMap.proj i).comp π₂₁)) y₀ := by
    have heq : (fun y : ExtPoint n ↦ (kktHomotopy A q y₀ y 1).2.1) =
        fun y i ↦ y.2.1 i * y.1 i - 1 * (y₀.2.1 i * y₀.1 i) := by
      ext y i; simp [kktHomotopy_snd_fst_apply]
    rw [heq, hasFDerivAt_pi]
    intro i
    let c₁ : ExtPoint n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp π₁
    let c₂₁ : ExtPoint n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp π₂₁
    have hd := (c₂₁.hasFDerivAt.mul c₁.hasFDerivAt).sub
      (hasFDerivAt_const (1 * (y₀.2.1 i * y₀.1 i)) y₀)
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
    simp [c₁, c₂₁, π₁, π₂₁, π₂, smul_eq_mul]
  have h22 : HasFDerivAt (fun y : ExtPoint n ↦ (kktHomotopy A q y₀ y 1).2.2)
      (ContinuousLinearMap.pi fun i : Fin n ↦
        y₀.2.2 i • ((ContinuousLinearMap.proj i).comp LA) +
          (A *ᵥ y₀.1 + q) i • ((ContinuousLinearMap.proj i).comp π₂₂)) y₀ := by
    have heq : (fun y : ExtPoint n ↦ (kktHomotopy A q y₀ y 1).2.2) =
        fun y i ↦ y.2.2 i * (A *ᵥ y.1 + q) i -
          1 * (y₀.2.2 i * (A *ᵥ y₀.1 + q) i) := by
      ext y i; simp [kktHomotopy_snd_snd_apply]
    rw [heq, hasFDerivAt_pi]
    intro i
    let cA : ExtPoint n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp LA
    let c₂₂ : ExtPoint n →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp π₂₂
    have hd := (c₂₂.hasFDerivAt.mul (cA.hasFDerivAt.add (hasFDerivAt_const (q i) y₀))).sub
      (hasFDerivAt_const (1 * (y₀.2.2 i * (A *ᵥ y₀.1 + q) i)) y₀)
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
    have hLA : (LA dy) i = (A *ᵥ dy.1) i := rfl
    have hLA0 : (LA y₀) i = (A *ᵥ y₀.1) i := rfl
    simp [cA, c₂₂, π₂₂, π₂, hLA, hLA0, smul_eq_mul]
  refine (h1.prodMk (h21.prodMk h22)).congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
  ext i
  · simp [stateDerivAtOneCLM, π₁]
  · simp [stateDerivAtOneCLM, π₁, π₂₁, π₂, mulVec_diagonal, smul_eq_mul]
  · simp [stateDerivAtOneCLM, π₁, π₂₂, π₂, LA, -Matrix.mulVec_mulVec, mulVec_diagonal, smul_eq_mul]

/-- For `y₀ ∈ extendedFeasibleSet A q`, the state Jacobian `∂H/∂y(y₀, y₀, 1)` is bijective
(`homotopy.tex:325, 602-622`). -/
theorem fderiv_kktHomotopyAt_one_bijective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q) :
    Function.Bijective (fderiv ℝ (fun y ↦ kktHomotopy A q y₀ y 1) y₀) := by
  rw [(hasFDerivAt_kktHomotopy_one A q y₀).fderiv]
  obtain ⟨hfeas, _, _⟩ := mem_extendedFeasibleSet.1 hy₀
  obtain ⟨hx₀, hAx₀⟩ := mem_feasibleSet.1 hfeas
  have hinj : Function.Injective (stateDerivAtOneCLM A q y₀).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro dy hdy
    rw [LinearMap.mem_ker] at hdy
    have h1 : dy.1 = 0 := congrArg Prod.fst hdy
    have h21 : dy.2.1 = 0 := by
      ext i
      have hi := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.1) hdy) i
      simp only [ContinuousLinearMap.coe_coe, stateDerivAtOneCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
        mulVec_diagonal, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, h1, mul_zero, zero_add,
        mul_eq_zero, (hx₀ i).ne', false_or] at hi
      exact hi
    have h22 : dy.2.2 = 0 := by
      ext i
      have hi := congrFun (congrArg (fun p : ExtPoint n ↦ p.2.2) hdy) i
      simp only [ContinuousLinearMap.coe_coe, stateDerivAtOneCLM,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
        mulVec_diagonal, Prod.snd_zero, Pi.zero_apply, h1, mulVec_zero, zero_add,
        mul_eq_zero] at hi
      exact hi.resolve_left (hAx₀ i).ne'
    exact Prod.ext h1 (Prod.ext h21 h22)
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

end Jacobians

/-! ### Theorem 3.1: Regularity and smooth homotopy trajectory -/

section Theorem3_1

private def extIdxEquiv (n : ℕ) : Fin n ⊕ (Fin n ⊕ Fin n) ≃ Fin (3 * n) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

private noncomputable def extPointEquiv (n : ℕ) : ExtPoint n ≃L[ℝ] (Fin (3 * n) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y k ↦
        match (extIdxEquiv n).symm k with
        | .inl i => y.1 i
        | .inr (.inl i) => y.2.1 i
        | .inr (.inr i) => y.2.2 i
      invFun := fun v ↦
        (fun i ↦ v (extIdxEquiv n (.inl i)),
         fun i ↦ v (extIdxEquiv n (.inr (.inl i))),
         fun i ↦ v (extIdxEquiv n (.inr (.inr i))))
      left_inv := fun y ↦ by ext i <;> simp
      right_inv := fun v ↦ by
        ext k
        rcases h : (extIdxEquiv n).symm k with i | (i | i) <;>
          simp [(Equiv.symm_apply_eq _).1 h]
      map_add' := fun u v ↦ by
        ext k
        rcases h : (extIdxEquiv n).symm k with i | (i | i) <;> simp [h]
      map_smul' := fun c u ↦ by
        ext k
        rcases h : (extIdxEquiv n).symm k with i | (i | i) <;> simp [h] }

private noncomputable def extProdEquiv (n : ℕ) :
    (ExtPoint n × ℝ) ≃L[ℝ] ((Fin (3 * n) → ℝ) × ℝ) :=
  (extPointEquiv n).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

private lemma extProdEquiv_apply (n : ℕ) (y : ExtPoint n) (t : ℝ) :
    extProdEquiv n (y, t) = (extPointEquiv n y, t) := rfl

private lemma extProdEquiv_symm_apply (n : ℕ) (v : Fin (3 * n) → ℝ) (t : ℝ) :
    (extProdEquiv n).symm (v, t) = ((extPointEquiv n).symm v, t) := rfl

private lemma extPointEquiv_sum_sq (n : ℕ) (y : ExtPoint n) :
    (∑ k : Fin (3 * n), (extPointEquiv n y k) ^ 2) =
      (∑ i : Fin n, (y.1 i) ^ 2) +
        (∑ i : Fin n, (y.2.1 i) ^ 2) +
        (∑ i : Fin n, (y.2.2 i) ^ 2) := by
  have h1 : (∑ k : Fin (3 * n), (extPointEquiv n y k) ^ 2) =
      ∑ s : Fin n ⊕ (Fin n ⊕ Fin n),
        (match s with
         | .inl i => y.1 i
         | .inr (.inl i) => y.2.1 i
         | .inr (.inr i) => y.2.2 i) ^ 2 :=
    Fintype.sum_equiv (extIdxEquiv n).symm _ _ fun _ ↦ rfl
  rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]

private lemma contDiff_kktHomotopy_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) (y₀ : ExtPoint n) :
    ContDiff ℝ ⊤ (fun p : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p.1 p.2) :=
  (contDiff_kktHomotopy A q).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

private lemma contDiff_kktHomotopy_uncurry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    ContDiff ℝ ⊤
      (Function.uncurry fun y₀ (p : ExtPoint n × ℝ) ↦ kktHomotopy A q y₀ p.1 p.2) := by
  have hunc : Function.uncurry
      (fun y₀ (p : ExtPoint n × ℝ) ↦ kktHomotopy A q y₀ p.1 p.2) =
      (fun q' : ExtPoint n × ExtPoint n × ℝ ↦ kktHomotopy A q q'.2.1 q'.1 q'.2.2) ∘
        fun p : ExtPoint n × (ExtPoint n × ℝ) ↦ (p.2.1, p.1, p.2.2) := rfl
  rw [hunc]
  exact (contDiff_kktHomotopy A q).comp
    ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))

/-- **Theorem 3.1 (almost everywhere regularity, `homotopy.tex:311-325`)**: For Lebesgue-almost
every `y₀ ∈ extendedFeasibleSet A q`, `0` is a regular value of `(y, λ) ↦ H(y, y₀, λ)` on
`extendedFeasibleSet A q ×ˢ Set.Ioi (0 : ℝ)`. -/
theorem ae_isRegularValue_kktHomotopy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    ∀ᵐ y₀ ∂volume.restrict (extendedFeasibleSet A q),
      ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
        kktHomotopy A q y₀ p.1 p.2 = 0 →
          Function.Surjective
            (fderiv ℝ (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p) := by
  let e₁ : (Fin n ⊕ (Fin n ⊕ Fin n) → ℝ) ≃ᵐ ExtPoint n :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ (Fin n ⊕ Fin n) ↦ ℝ)).trans
      ((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)))
  have he₁ : MeasurePreserving e₁ volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ (Fin n ⊕ Fin n) ↦ ℝ)).trans
      ((MeasurePreserving.id volume).prod
        (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)))
  have he₂ : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (3 * n) ↦ ℝ) (extIdxEquiv n)) volume volume :=
    measurePreserving_piCongrLeft (fun _ : Fin (3 * n) ↦ (volume : Measure ℝ)) (extIdxEquiv n)
  have he_eq : (extPointEquiv n : ExtPoint n → (Fin (3 * n) → ℝ)) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (3 * n) ↦ ℝ) (extIdxEquiv n)) ∘ e₁.symm := by
    ext y k
    obtain ⟨s, rfl⟩ := (extIdxEquiv n).surjective k
    rcases s with i | i | i <;>
      (simp [extPointEquiv, e₁, MeasurableEquiv.piCongrLeft_apply_apply,
        MeasurableEquiv.sumPiEquivProdPi]; rfl)
  have hmp : MeasurePreserving (extPointEquiv n) volume volume := by
    rw [he_eq]; exact he₂.comp he₁.symm
  have hmap_symm : Measure.map (extPointEquiv n).symm (volume : Measure (Fin (3 * n) → ℝ)) =
      (volume : Measure (ExtPoint n)) := by
    rw [← hmp.map_eq, Measure.map_map (extPointEquiv n).symm.continuous.measurable
      (extPointEquiv n).continuous.measurable]
    have hcomp : ((extPointEquiv n).symm ∘ (extPointEquiv n)) = id := by ext y <;> simp
    rw [hcomp, Measure.map_id]
  have hhaar : (volume : Measure (ExtPoint n)).IsAddHaarMeasure := by
    rw [← hmap_symm]
    exact (extPointEquiv n).symm.toAddEquiv.isAddHaarMeasure_map volume
      (extPointEquiv n).symm.continuous (extPointEquiv n).continuous
  exact MeasureTheory.ae_isRegularValue_param (isOpen_extendedFeasibleSet A q)
    ((isOpen_extendedFeasibleSet A q).prod isOpen_Ioi)
    (contDiff_kktHomotopy_uncurry A q).contDiffOn
    fun _ hy₀ p hp _ ↦ fderiv_kktHomotopy_joint_surjective hy₀ p.1 hp.2

/-- **Theorem 3.1 (density of regular starting points, `homotopy.tex:311-325`)**: The set of
`y₀ ∈ extendedFeasibleSet A q` for which `0` is a regular value of `(y, λ) ↦ H(y, y₀, λ)` on
`extendedFeasibleSet A q ×ˢ Set.Ioi (0 : ℝ)` is dense in `extendedFeasibleSet A q`. -/
theorem dense_isRegularValue_kktHomotopy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    extendedFeasibleSet A q ⊆
      closure {y₀ ∈ extendedFeasibleSet A q |
        ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
          kktHomotopy A q y₀ p.1 p.2 = 0 →
            Function.Surjective
              (fderiv ℝ (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p)} :=
  ContMDiff.dense_isRegularValue_param (isOpen_extendedFeasibleSet A q)
    ((isOpen_extendedFeasibleSet A q).prod isOpen_Ioi)
    (contDiff_kktHomotopy_uncurry A q).contDiffOn
    fun _ hy₀ p hp _ ↦ fderiv_kktHomotopy_joint_surjective hy₀ p.1 hp.2

/-- **Theorem 3.1 (existence of smooth homotopy path, `homotopy.tex:311-325`)**: Whenever
`y₀ ∈ extendedFeasibleSet A q` and `0` is a regular value of `(y, λ) ↦ H(y, y₀, λ)` on
`extendedFeasibleSet A q ×ˢ Set.Ioi (0 : ℝ)`, there exists a maximal forward unit-speed smooth
curve `γ : [0, sMax) → extendedFeasibleSet A q ×ˢ Set.Ioi (0 : ℝ)` in the zero set with
`γ 0 = (y₀, 1)`, `(deriv γ 0).2 < 0`, and no cluster point in
`extendedFeasibleSet A q ×ˢ Set.Ioi (0 : ℝ)` when `sMax < ⊤`. -/
theorem exists_smoothCurve_kktHomotopy {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q)
    (hreg : ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
      kktHomotopy A q y₀ p.1 p.2 = 0 →
        Function.Surjective
          (fderiv ℝ (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p)) :
    ∃ (sMax : WithTop ℝ) (γ : ℝ → ExtPoint n × ℝ),
      0 < sMax ∧
      γ 0 = (y₀, 1) ∧
      (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
        γ s ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ) ∧
        kktHomotopy A q y₀ (γ s).1 (γ s).2 = 0 ∧
        DifferentiableAt ℝ γ s ∧
        Real.sqrt ((∑ i : Fin n, ((deriv γ s).1.1 i) ^ 2) +
          (∑ i : Fin n, ((deriv γ s).1.2.1 i) ^ 2) +
          (∑ i : Fin n, ((deriv γ s).1.2.2 i) ^ 2) +
          (deriv γ s).2 ^ 2) = 1) ∧
      (deriv γ 0).2 < 0 ∧
      Set.InjOn γ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax} ∧
      (∀ b : ℝ, sMax = (b : WithTop ℝ) →
        0 < b ∧ ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ), ¬ MapClusterPt p (𝓝[<] b) γ) := by
  let U0 : Set (ExtPoint n × ℝ) := extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ)
  let U : Set ((Fin (3 * n) → ℝ) × ℝ) := (extProdEquiv n : ExtPoint n × ℝ → _) '' U0
  let f : (Fin (3 * n) → ℝ) × ℝ → (Fin (3 * n) → ℝ) :=
    fun q' ↦ extPointEquiv n
      (kktHomotopy A q y₀ ((extProdEquiv n).symm q').1 ((extProdEquiv n).symm q').2)
  have hU_open : IsOpen U :=
    (extProdEquiv n).toHomeomorph.isOpen_image.2 ((isOpen_extendedFeasibleSet A q).prod isOpen_Ioi)
  have hf_smooth : ContDiffOn ℝ ⊤ f U :=
    ((extPointEquiv n).contDiff.comp
      ((contDiff_kktHomotopy_pair A q y₀).comp (extProdEquiv n).symm.contDiff)).contDiffOn
  have hy₀_U : (extPointEquiv n y₀, 1) ∈ U := ⟨(y₀, 1), ⟨hy₀, zero_lt_one⟩, rfl⟩
  have hy₀_f : f (extPointEquiv n y₀, 1) = 0 := by
    simp [f, extProdEquiv_symm_apply]
  have hreg_f : ∀ q' ∈ U, f q' = 0 → Function.Surjective (fderiv ℝ f q') := by
    rintro _ ⟨p, hpU, rfl⟩ hfp
    have hkp : kktHomotopy A q y₀ p.1 p.2 = 0 := by
      apply (extPointEquiv n).injective
      simpa [f] using hfp
    have hsurj := hreg p hpU hkp
    have hdiff_k : DifferentiableAt ℝ (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2)
        ((extProdEquiv n).symm (extProdEquiv n p)) :=
      ((contDiff_kktHomotopy_pair A q y₀).differentiable WithTop.top_ne_zero).differentiableAt
    have hcomp : f =
        ((extPointEquiv n) ∘ (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2)) ∘
          (extProdEquiv n).symm := rfl
    rw [hcomp, fderiv_comp _ ((extPointEquiv n).differentiableAt.comp _ hdiff_k)
      (extProdEquiv n).symm.differentiableAt,
      fderiv_comp _ (extPointEquiv n).differentiableAt hdiff_k]
    simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.coe_comp,
      ContinuousLinearEquiv.symm_apply_apply]
    exact (extPointEquiv n).surjective.comp (hsurj.comp (extProdEquiv n).symm.surjective)
  have hbij_f : Function.Bijective (fderiv ℝ (fun z ↦ f (z, 1)) (extPointEquiv n y₀)) := by
    have hcomp : (fun z : Fin (3 * n) → ℝ ↦ f (z, 1)) =
        ((extPointEquiv n) ∘ (fun y : ExtPoint n ↦ kktHomotopy A q y₀ y 1)) ∘
          (extPointEquiv n).symm := rfl
    have hdiff_y : DifferentiableAt ℝ (fun y : ExtPoint n ↦ kktHomotopy A q y₀ y 1)
        ((extPointEquiv n).symm (extPointEquiv n y₀)) :=
      ((contDiff_kktHomotopy_pair A q y₀).differentiable WithTop.top_ne_zero).differentiableAt.comp
        _ ((differentiable_id).prodMk (differentiable_const 1)).differentiableAt
    rw [hcomp, fderiv_comp _ ((extPointEquiv n).differentiableAt.comp _ hdiff_y)
      (extPointEquiv n).symm.differentiableAt,
      fderiv_comp _ (extPointEquiv n).differentiableAt hdiff_y]
    simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.coe_comp,
      ContinuousLinearEquiv.symm_apply_apply]
    exact (extPointEquiv n).bijective.comp
      ((fderiv_kktHomotopyAt_one_bijective hy₀).comp (extPointEquiv n).symm.bijective)
  have huniq_f : ∀ q' ∈ U, f q' = 0 → q'.2 = 1 → q' = (extPointEquiv n y₀, 1) := by
    rintro _ ⟨p, _, rfl⟩ hfp hq2
    have hp2 : p.2 = 1 := hq2
    have hkp : kktHomotopy A q y₀ p.1 1 = 0 := by
      apply (extPointEquiv n).injective
      have h0 : extPointEquiv n (kktHomotopy A q y₀ p.1 p.2) = 0 := by simpa [f] using hfp
      simpa [hp2] using h0
    have hp1 : p.1 = y₀ := (kktHomotopy_one_eq_zero_iff hy₀ p.1).1 hkp
    have hp_eq : p = (y₀, 1) := Prod.ext hp1 hp2
    rw [hp_eq]
    rfl
  obtain ⟨sMax, γ_fin, hsMax, hγ0_fin, hγ_props_fin, hderiv0_fin, hinj_fin, hfin_fin⟩ :=
    Manifold.exists_smoothCurve_through_regularPoint hU_open hf_smooth hy₀_U hy₀_f
      hreg_f hbij_f huniq_f
  let γ : ℝ → ExtPoint n × ℝ := fun s ↦ (extProdEquiv n).symm (γ_fin s)
  have hderiv_eq : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
      DifferentiableAt ℝ γ s ∧ deriv γ s = (extProdEquiv n).symm (deriv γ_fin s) := by
    intro s hs0 hsb
    obtain ⟨_, _, hd_fin, _⟩ := hγ_props_fin s hs0 hsb
    have hd : HasDerivAt γ ((extProdEquiv n).symm (deriv γ_fin s)) s := by
      rw [hd_fin.deriv]; exact (extProdEquiv n).symm.hasFDerivAt.comp_hasDerivAt s hd_fin
    exact ⟨hd.differentiableAt, hd.deriv⟩
  refine ⟨sMax, γ, hsMax, ?_, ?_, ?_, ?_, ?_⟩
  · simp [γ, hγ0_fin, extProdEquiv_symm_apply]
  · intro s hs0 hsb
    obtain ⟨hmem_fin, hf_zero, _, hnorm_fin⟩ := hγ_props_fin s hs0 hsb
    obtain ⟨hd, hder⟩ := hderiv_eq s hs0 hsb
    refine ⟨?_, ?_, hd, ?_⟩
    · rcases hmem_fin with ⟨p, hpU, hp_eq⟩
      have hpe : γ s = p := by simp only [γ, ← hp_eq, ContinuousLinearEquiv.symm_apply_apply]
      rwa [hpe]
    · apply (extPointEquiv n).injective
      have h0 : f (γ_fin s) = 0 := hf_zero
      simpa [f, γ] using h0
    · have hsq_eq : (∑ i : Fin n, ((deriv γ s).1.1 i) ^ 2) +
          (∑ i : Fin n, ((deriv γ s).1.2.1 i) ^ 2) +
          (∑ i : Fin n, ((deriv γ s).1.2.2 i) ^ 2) =
          ∑ k : Fin (3 * n), ((deriv γ_fin s).1 k) ^ 2 := by
        have h1 : (deriv γ s).1 = (extPointEquiv n).symm (deriv γ_fin s).1 := by rw [hder]; rfl
        rw [h1, ← extPointEquiv_sum_sq n ((extPointEquiv n).symm (deriv γ_fin s).1),
          (extPointEquiv n).apply_symm_apply]
      have hsnd_eq : (deriv γ s).2 = (deriv γ_fin s).2 := by rw [hder]; rfl
      rw [hsq_eq, hsnd_eq]
      exact hnorm_fin
  · obtain ⟨_, hder0⟩ := hderiv_eq 0 le_rfl hsMax
    rw [hder0]
    exact hderiv0_fin
  · intro s₁ hs₁ s₂ hs₂ hEq
    exact hinj_fin hs₁ hs₂ ((extProdEquiv n).symm.injective hEq)
  · intro b hb
    obtain ⟨hb_pos, hno_fin⟩ := hfin_fin b hb
    refine ⟨hb_pos, fun p hpU hcl ↦ ?_⟩
    apply hno_fin (extProdEquiv n p) ⟨p, hpU, rfl⟩
    have hcl_img : MapClusterPt (extProdEquiv n p) (𝓝[<] b) ((extProdEquiv n) ∘ γ) :=
      (extProdEquiv n).continuous.continuousAt.mapClusterPt hcl
    have hcomp_eq : (extProdEquiv n) ∘ γ = γ_fin := by ext s <;> simp [γ]
    rwa [hcomp_eq] at hcl_img

end Theorem3_1

/-! ### Theorem 3.5: Convergence to a solution of the limiting system as `λ → 0` -/

section Theorem3_5

private lemma not_mapClusterPt_atTop_of_surjective_in_open {n : ℕ}
    {U : Set (ExtPoint n × ℝ)}
    {f : ExtPoint n × ℝ → ExtPoint n} (hf : ContDiff ℝ ⊤ f)
    {γ : ℝ → ExtPoint n × ℝ}
    (hγ_mem : ∀ s : ℝ, 0 ≤ s → γ s ∈ U ∧ f (γ s) = 0 ∧ DifferentiableAt ℝ γ s ∧
      Real.sqrt ((∑ i : Fin n, ((deriv γ s).1.1 i) ^ 2) +
        (∑ i : Fin n, ((deriv γ s).1.2.1 i) ^ 2) +
        (∑ i : Fin n, ((deriv γ s).1.2.2 i) ^ 2) +
        (deriv γ s).2 ^ 2) = 1)
    (hinj : Set.InjOn γ (Ici 0))
    (hreg : ∀ p ∈ U, f p = 0 → Function.Surjective (fderiv ℝ f p))
    {pstar : ExtPoint n × ℝ} (hpstar_U : pstar ∈ U) :
    ¬ MapClusterPt pstar atTop γ := by
  intro hcl
  have hfpstar : f pstar = 0 :=
    (isClosed_singleton.preimage hf.continuous).mem_of_mapClusterPt hcl (by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
      exact (hγ_mem s hs).2.1)
  let e := extPointEquiv n
  let eProd := extProdEquiv n
  let fFin : (Fin (3 * n) → ℝ) × ℝ → (Fin (3 * n) → ℝ) := fun q' ↦ e (f (eProd.symm q'))
  let qstar : (Fin (3 * n) → ℝ) × ℝ := eProd pstar
  have hfFin_fderiv : ∀ (p w : ExtPoint n × ℝ),
      fderiv ℝ fFin (eProd p) (eProd w) = e (fderiv ℝ f p w) := by
    intro p w
    have hcomp : fFin = (e ∘ f) ∘ eProd.symm := rfl
    have hdiff_f : DifferentiableAt ℝ f (eProd.symm (eProd p)) :=
      (hf.differentiable WithTop.top_ne_zero).differentiableAt
    rw [hcomp, fderiv_comp _ (e.differentiableAt.comp _ hdiff_f) eProd.symm.differentiableAt,
      fderiv_comp _ e.differentiableAt hdiff_f]
    simp [ContinuousLinearEquiv.fderiv]
  have hsurj_qstar : Function.Surjective (fderiv ℝ fFin qstar) := by
    intro y
    obtain ⟨v, hv⟩ := hreg pstar hpstar_U hfpstar (e.symm y)
    exact ⟨eProd v, by rw [hfFin_fderiv, hv, e.apply_symm_apply]⟩
  let rkf := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ fFin qstar).toLinearMap
  have hrg : LinearMap.range (fderiv ℝ fFin qstar).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.2 hsurj_qstar
  rw [hrg, finrank_top, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
    Module.finrank_self] at rkf
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (fderiv ℝ fFin qstar).toLinearMap) := by
    omega
  have : Nontrivial (LinearMap.ker (fderiv ℝ fFin qstar).toLinearMap) :=
    Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨w₀, hw₀_ker⟩, hw₀_ne⟩ := exists_ne (0 : LinearMap.ker (fderiv ℝ fFin qstar).toLinearMap)
  have hw₀_ne0 : w₀ ≠ 0 := fun h ↦ hw₀_ne (Subtype.ext h)
  let Tstar : ExtPoint n × ℝ := eProd.symm w₀
  have hTstar_ne : Tstar ≠ 0 := fun h ↦ hw₀_ne0 (eProd.symm.injective (by simpa [Tstar] using h))
  have hTf : fderiv ℝ f pstar Tstar = 0 := by
    apply e.injective
    rw [← hfFin_fderiv, eProd.apply_symm_apply, map_zero]
    exact hw₀_ker
  let Tfin : (Fin (3 * n) → ℝ) × ℝ := eProd Tstar
  let L : (ExtPoint n × ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (Tfin.1 ⬝ᵥ (eProd v).1) + Tfin.2 * (eProd v).2
        map_add' := fun u v ↦ by
          simp only [map_add, Prod.fst_add, Prod.snd_add, dotProduct_add, mul_add]; ring
        map_smul' := fun c u ↦ by
          simp only [map_smul, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul,
            RingHom.id_apply]; ring }
  have hL_apply : ∀ v : ExtPoint n × ℝ, L v = (Tfin.1 ⬝ᵥ (eProd v).1) + Tfin.2 * (eProd v).2 :=
    fun _ ↦ rfl
  have hLT_pos : 0 < L Tstar := by
    rw [hL_apply]
    change 0 < (∑ k : Fin (3 * n), Tfin.1 k * Tfin.1 k) + Tfin.2 * Tfin.2
    have hnn : 0 ≤ (∑ k : Fin (3 * n), Tfin.1 k * Tfin.1 k) + Tfin.2 * Tfin.2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (mul_self_nonneg _)
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hTstar_ne ?_)
    have hs1 : ∑ k : Fin (3 * n), Tfin.1 k * Tfin.1 k = 0 :=
      le_antisymm (by linarith [mul_self_nonneg Tfin.2])
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    refine eProd.injective ?_
    ext k <;> simp only [map_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    · exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).1
        hs1 k (Finset.mem_univ k))
    · exact mul_self_eq_zero.1 (by linarith)
  let DΦ : (ExtPoint n × ℝ) →L[ℝ] (ExtPoint n × ℝ) := (fderiv ℝ f pstar).prod L
  have hDΦ_inj : Function.Injective DΦ.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hker_eq : Submodule.span ℝ ({Tstar} : Set (ExtPoint n × ℝ)) =
        LinearMap.ker (fderiv ℝ f pstar).toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem Tstar _).2 (LinearMap.mem_ker.2 hTf)) ?_
      rw [finrank_span_singleton hTstar_ne]
      have hrk := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ f pstar).toLinearMap
      rw [LinearMap.range_eq_top.2 (hreg pstar hpstar_U hfpstar), finrank_top] at hrk
      repeat rw [Module.finrank_prod] at hrk
      rw [Module.finrank_self] at hrk
      omega
    have hv_span : v ∈ Submodule.span ℝ ({Tstar} : Set (ExtPoint n × ℝ)) := by
      rw [hker_eq, LinearMap.mem_ker]; exact congrArg Prod.fst hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv_span
    have hLv : L (c • Tstar) = 0 := congrArg Prod.snd hv
    rw [map_smul, smul_eq_mul, mul_eq_zero] at hLv
    rcases hLv with rfl | h0
    · simp
    · exact absurd h0 hLT_pos.ne'
  let DΦ_equiv : (ExtPoint n × ℝ) ≃L[ℝ] (ExtPoint n × ℝ) :=
    (LinearEquiv.ofBijective DΦ.toLinearMap
      ⟨hDΦ_inj, LinearMap.injective_iff_surjective.1 hDΦ_inj⟩).toContinuousLinearEquiv
  let Φ : ExtPoint n × ℝ → ExtPoint n × ℝ := fun p ↦ (f p, L (p - pstar))
  have hΦ_strict :
      HasStrictFDerivAt Φ (DΦ_equiv : (ExtPoint n × ℝ) →L[ℝ] (ExtPoint n × ℝ)) pstar :=
    (hf.hasStrictFDerivAt WithTop.top_ne_zero).prodMk
      (by simpa using L.hasStrictFDerivAt.comp pstar ((hasStrictFDerivAt_id pstar).sub_const pstar))
  let Φ_homeo := hΦ_strict.toOpenPartialHomeomorph Φ
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.eventually_nhds_iff.1
    (Φ_homeo.open_source.mem_nhds hΦ_strict.mem_toOpenPartialHomeomorph_source)
  have hf_fderiv_cont : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := ⊤) le_top).continuous
  let Cinv : ℝ := ‖(DΦ_equiv.symm : (ExtPoint n × ℝ) →L[ℝ] (ExtPoint n × ℝ))‖ + 1
  have hCinv_pos : 0 < Cinv := by positivity
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.eventually_nhds_iff.1
    ((tendsto_iff_norm_sub_tendsto_zero.1 (hf_fderiv_cont.tendsto pstar))
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * Cinv))))
  set r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hnorm_v : ∀ p ∈ Metric.ball pstar r, ∀ v : ExtPoint n × ℝ,
      fderiv ℝ f p v = 0 → ‖v‖ ≤ 2 * Cinv * |L v| := by
    intro p hp v hfv
    have hop : ‖fderiv ℝ f p - fderiv ℝ f pstar‖ < 1 / (2 * Cinv) :=
      hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hp)
    have hDΦv : ‖DΦ v‖ ≤ (1 / (2 * Cinv)) * ‖v‖ + |L v| := by
      rw [Prod.norm_def]
      refine max_le ?_
        (by change |L v| ≤ _; exact le_add_of_nonneg_of_le (by positivity) le_rfl)
      have hsub_eq : fderiv ℝ f pstar v = -(fderiv ℝ f p - fderiv ℝ f pstar) v := by simp [hfv]
      change ‖fderiv ℝ f pstar v‖ ≤ _
      rw [hsub_eq, norm_neg]
      exact le_add_of_le_of_nonneg
        (le_trans ((fderiv ℝ f p - fderiv ℝ f pstar).le_opNorm v)
          (mul_le_mul_of_nonneg_right hop.le (norm_nonneg v))) (abs_nonneg _)
    have hv_le1 : ‖v‖ ≤ Cinv * ‖DΦ v‖ := by
      calc ‖v‖ = ‖DΦ_equiv.symm (DΦ v)‖ := congrArg norm (DΦ_equiv.symm_apply_apply v).symm
        _ ≤ ‖(DΦ_equiv.symm : (ExtPoint n × ℝ) →L[ℝ] (ExtPoint n × ℝ))‖ * ‖DΦ v‖ :=
            (DΦ_equiv.symm : (ExtPoint n × ℝ) →L[ℝ] (ExtPoint n × ℝ)).le_opNorm _
        _ ≤ Cinv * ‖DΦ v‖ := by dsimp only [Cinv]; nlinarith [norm_nonneg (DΦ v)]
    have hv_le2 : ‖v‖ ≤ (1 / 2) * ‖v‖ + Cinv * |L v| := by
      calc ‖v‖ ≤ Cinv * ((1 / (2 * Cinv)) * ‖v‖ + |L v|) :=
            le_trans hv_le1 (mul_le_mul_of_nonneg_left hDΦv hCinv_pos.le)
        _ = (1 / 2) * ‖v‖ + Cinv * |L v| := by field_simp [hCinv_pos.ne']
    linarith
  let Ce : ℝ := ‖(eProd : (ExtPoint n × ℝ) →L[ℝ] ((Fin (3 * n) → ℝ) × ℝ))‖ + 1
  let CeInv : ℝ := ‖(eProd.symm : ((Fin (3 * n) → ℝ) × ℝ) →L[ℝ] (ExtPoint n × ℝ))‖ + 1
  have hCe_pos : 0 < Ce := by positivity
  have hCeInv_pos : 0 < CeInv := by positivity
  have heProd_sq : ∀ s : ℝ, 0 ≤ s →
      (∑ k : Fin (3 * n), ((eProd (deriv γ s)).1 k) ^ 2) + ((eProd (deriv γ s)).2) ^ 2 = 1 := by
    intro s hs
    have hsq := congrArg (· ^ 2) (hγ_mem s hs).2.2.2
    rw [Real.sq_sqrt (by positivity), one_pow] at hsq
    have he1 : (eProd (deriv γ s)).1 = e (deriv γ s).1 := rfl
    rw [he1, extPointEquiv_sum_sq]; exact hsq
  have hunit_lb : ∀ s : ℝ, 0 ≤ s → 1 / ((3 * (n : ℝ) + 1) * Ce) ≤ ‖deriv γ s‖ := by
    intro s hs
    have hsq1 := heProd_sq s hs
    have hfin_ge : 1 / (3 * (n : ℝ) + 1) ≤ ‖eProd (deriv γ s)‖ := by
      by_contra hlt
      push Not at hlt
      have hden_ge1 : (1 : ℝ) ≤ 3 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlt1 : ‖eProd (deriv γ s)‖ < 1 :=
        lt_of_lt_of_le hlt ((div_le_one (by positivity)).2 hden_ge1)
      have hsq_lt : ∀ x : ℝ, |x| ≤ ‖eProd (deriv γ s)‖ → x ^ 2 < 1 / (3 * (n : ℝ) + 1) := by
        intro x hx
        have h1 : x ^ 2 ≤ ‖eProd (deriv γ s)‖ ^ 2 := by
          nlinarith [abs_nonneg x, sq_abs x, norm_nonneg (eProd (deriv γ s))]
        have h2 : ‖eProd (deriv γ s)‖ ^ 2 ≤ ‖eProd (deriv γ s)‖ * 1 := by
          nlinarith [norm_nonneg (eProd (deriv γ s))]
        linarith
      have hs1 : ∑ k : Fin (3 * n), ((eProd (deriv γ s)).1 k) ^ 2 ≤
          (3 * (n : ℝ)) * (1 / (3 * (n : ℝ) + 1)) := by
        simpa [Nat.cast_mul] using Finset.sum_le_card_nsmul Finset.univ _
          (1 / (3 * (n : ℝ) + 1)) fun k _ ↦ (hsq_lt _
            (le_trans (norm_le_pi_norm (eProd (deriv γ s)).1 k) (le_max_left _ _))).le
      have hs2 : ((eProd (deriv γ s)).2) ^ 2 < 1 / (3 * (n : ℝ) + 1) :=
        hsq_lt _ (le_max_right _ _)
      have hsum_lt : (3 * (n : ℝ)) * (1 / (3 * (n : ℝ) + 1)) + 1 / (3 * (n : ℝ) + 1) = 1 := by
        field_simp [show (3 * (n : ℝ) + 1) ≠ 0 by positivity]
      linarith
    have hce_le : ‖eProd (deriv γ s)‖ ≤ Ce * ‖deriv γ s‖ := by
      calc ‖eProd (deriv γ s)‖ ≤
            ‖(eProd : (ExtPoint n × ℝ) →L[ℝ] ((Fin (3 * n) → ℝ) × ℝ))‖ * ‖deriv γ s‖ :=
          (eProd : (ExtPoint n × ℝ) →L[ℝ] ((Fin (3 * n) → ℝ) × ℝ)).le_opNorm _
        _ ≤ Ce * ‖deriv γ s‖ := by dsimp only [Ce]; nlinarith [norm_nonneg (deriv γ s)]
    rw [div_le_iff₀ (by positivity)] at hfin_ge ⊢
    nlinarith
  have hderiv_le : ∀ s : ℝ, 0 ≤ s → ‖deriv γ s‖ ≤ CeInv := by
    intro s hs
    have hsq1 := heProd_sq s hs
    have hfin_le1 : ‖eProd (deriv γ s)‖ ≤ 1 := by
      refine max_le (pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun k ↦ ?_) ?_
      · have hk_sq : ((eProd (deriv γ s)).1 k) ^ 2 ≤ 1 := by
          have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦
            sq_nonneg ((eProd (deriv γ s)).1 j)) (Finset.mem_univ k)
          linarith [sq_nonneg (eProd (deriv γ s)).2]
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg ((eProd (deriv γ s)).1 k), sq_abs ((eProd (deriv γ s)).1 k)]
      · rw [Real.norm_eq_abs]
        have hk_sq : ((eProd (deriv γ s)).2) ^ 2 ≤ 1 := by
          linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
            sq_nonneg ((eProd (deriv γ s)).1 j)]
        nlinarith [abs_nonneg ((eProd (deriv γ s)).2), sq_abs ((eProd (deriv γ s)).2)]
    calc ‖deriv γ s‖ = ‖eProd.symm (eProd (deriv γ s))‖ := by simp
      _ ≤ ‖(eProd.symm : ((Fin (3 * n) → ℝ) × ℝ) →L[ℝ] (ExtPoint n × ℝ))‖ *
            ‖eProd (deriv γ s)‖ :=
          (eProd.symm : ((Fin (3 * n) → ℝ) × ℝ) →L[ℝ] (ExtPoint n × ℝ)).le_opNorm _
      _ ≤ CeInv * 1 := by dsimp only [CeInv]; nlinarith [norm_nonneg (eProd (deriv γ s))]
      _ = CeInv := mul_one _
  set dt : ℝ := r / (2 * CeInv)
  have hdt_pos : 0 < dt := by positivity
  set δL : ℝ := dt / (2 * Cinv * ((3 * (n : ℝ) + 1) * Ce))
  have hδL_pos : 0 < δL := by positivity
  set r₀ : ℝ := min (r / 4) (δL / (4 * (‖L‖ + 1)))
  have hr₀_pos : 0 < r₀ := by positivity
  have hL_bound : ∀ p ∈ Metric.ball pstar r₀, |L (p - pstar)| < δL / 4 := by
    intro p hp
    have hdist : ‖p - pstar‖ < r₀ := by simpa [dist_eq_norm] using Metric.mem_ball.1 hp
    have hmul : ‖L‖ * ‖p - pstar‖ ≤ ‖L‖ * (δL / (4 * (‖L‖ + 1))) :=
      mul_le_mul_of_nonneg_left (le_trans hdist.le (min_le_right _ _)) (norm_nonneg L)
    have hlt2 : ‖L‖ * (δL / (4 * (‖L‖ + 1))) < δL / 4 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg L]
    exact lt_of_le_of_lt (le_trans (L.le_opNorm (p - pstar)) hmul) hlt2
  let g : ℝ → ℝ := fun s ↦ L (γ s - pstar)
  have hg_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt g (L (deriv γ s)) s := fun s hs ↦
    L.hasFDerivAt.comp_hasDerivAt s ((hγ_mem s hs).2.2.1.hasDerivAt.sub_const pstar)
  have hseg_ball : ∀ (a : ℝ), 0 ≤ a → γ a ∈ Metric.ball pstar r₀ →
      ∀ s ∈ Icc a (a + dt), γ s ∈ Metric.ball pstar r := by
    intro a ha0 ha_ball s hs
    have hlip := (convex_Icc a (a + dt)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u (hu : u ∈ Icc a (a + dt)) ↦
        (hγ_mem u (le_trans ha0 hu.1)).2.2.1.hasDerivAt.hasDerivWithinAt)
      (fun u (hu : u ∈ Icc a (a + dt)) ↦ hderiv_le u (le_trans ha0 hu.1))
      (left_mem_Icc.2 (by linarith)) hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.1)] at hlip
    have ha_r4 : dist (γ a) pstar < r / 4 :=
      Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_left _ _) ha_ball)
    have hdist1 : dist (γ s) (γ a) ≤ r / 2 := by
      rw [dist_eq_norm]
      have hmul : CeInv * (s - a) ≤ CeInv * dt :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) hCeInv_pos.le
      have hce_dt : CeInv * dt = r / 2 := by dsimp only [dt]; field_simp [hCeInv_pos.ne']
      linarith
    rw [Metric.mem_ball]
    linarith [dist_triangle (γ s) (γ a) pstar]
  have hseg_hit : ∀ (a : ℝ), 0 ≤ a → γ a ∈ Metric.ball pstar r₀ →
      (∃ t ∈ Icc a (a + dt), g t = δL / 2) ∨ (∃ t ∈ Icc a (a + dt), g t = -(δL / 2)) := by
    intro a ha0 ha_ball
    obtain ⟨c, hc_mem, hc_slope⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ L (deriv γ s))
      (by linarith : a < a + dt)
      (fun s hs ↦ (hg_deriv s (le_trans ha0 hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg_deriv s (le_trans ha0 hs.1.le))
    have hc_0 : 0 ≤ c := le_trans ha0 hc_mem.1.le
    have hfc_zero : fderiv ℝ f (γ c) (deriv γ c) = 0 := by
      have hcomp_zero : (f ∘ γ) =ᶠ[𝓝 c] fun _ ↦ (0 : ExtPoint n) := by
        filter_upwards [Ioi_mem_nhds hc_mem.1] with s hs
        exact (hγ_mem s (le_trans ha0 (le_of_lt hs))).2.1
      have hd1 : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ c) (deriv γ c)) c :=
        ((hf.differentiable WithTop.top_ne_zero).differentiableAt).hasFDerivAt.comp_hasDerivAt c
          (hγ_mem c hc_0).2.2.1.hasDerivAt
      exact hd1.unique ((hasDerivAt_const c (0 : ExtPoint n)).congr_of_eventuallyEq hcomp_zero)
    have hLc_ge : δL / dt ≤ |L (deriv γ c)| := by
      have h3 : 1 / ((3 * (n : ℝ) + 1) * Ce) ≤ 2 * Cinv * |L (deriv γ c)| :=
        le_trans (hunit_lb c hc_0)
          (hnorm_v (γ c) (hseg_ball a ha0 ha_ball c (Ioo_subset_Icc_self hc_mem))
            (deriv γ c) hfc_zero)
      rw [div_le_iff₀ (by positivity)] at h3
      dsimp only [δL]
      rw [div_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hgap : δL ≤ |g (a + dt) - g a| := by
      have habs_sl : |L (deriv γ c)| = |g (a + dt) - g a| / dt := by
        rw [hc_slope, add_sub_cancel_left, abs_div, abs_of_pos hdt_pos]
      rw [habs_sl, div_le_div_iff_of_pos_right hdt_pos] at hLc_ge
      exact hLc_ge
    have ha_g : -(δL / 4) < g a ∧ g a < δL / 4 := abs_lt.1 (hL_bound (γ a) ha_ball)
    have hcont_g : ContinuousOn g (Icc a (a + dt)) :=
      fun s hs ↦ (hg_deriv s (le_trans ha0 hs.1)).continuousAt.continuousWithinAt
    rcases le_or_gt (g a) (g (a + dt)) with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hgap
      exact Or.inl (intermediate_value_Icc (by linarith) hcont_g ⟨by linarith, by linarith⟩)
    · rw [abs_of_neg (sub_neg.2 hgt)] at hgap
      exact Or.inr (intermediate_value_Icc' (by linarith : a ≤ a + dt) hcont_g
        ⟨by linarith, by linarith⟩)
  have hcollide_seg : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + dt < b →
      γ a ∈ Metric.ball pstar r₀ → γ b ∈ Metric.ball pstar r₀ → ∀ (v : ℝ),
      (∃ t ∈ Icc a (a + dt), g t = v) → (∃ t ∈ Icc b (b + dt), g t = v) → False := by
    intro a b ha0 hb0 hab ha_ball hb_ball v ⟨t₁, ht₁, hgt₁⟩ ⟨t₂, ht₂, hgt₂⟩
    have ht₁0 : 0 ≤ t₁ := le_trans ha0 ht₁.1
    have ht₂0 : 0 ≤ t₂ := le_trans hb0 ht₂.1
    have hΦ_eq : Φ (γ t₁) = Φ (γ t₂) :=
      Prod.ext ((hγ_mem t₁ ht₁0).2.1.trans (hγ_mem t₂ ht₂0).2.1.symm) (hgt₁.trans hgt₂.symm)
    have hγ_eq : γ t₁ = γ t₂ := Φ_homeo.injOn
      (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) (hseg_ball a ha0 ha_ball t₁ ht₁)))
      (hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) (hseg_ball b hb0 hb_ball t₂ ht₂)))
      hΦ_eq
    linarith [ht₁.2, ht₂.1, hinj ht₁0 ht₂0 hγ_eq]
  have hcl_ball : ∀ R > 0, ∃ᶠ s in atTop, γ s ∈ Metric.ball pstar R :=
    fun R hR ↦ hcl.frequently (Metric.ball_mem_nhds pstar hR)
  simp only [Filter.frequently_atTop] at hcl_ball
  obtain ⟨s₁, hs₁_ge, hs₁_ball⟩ := hcl_ball r₀ hr₀_pos (0 : ℝ)
  obtain ⟨s₂, hs₂_ge, hs₂_ball⟩ := hcl_ball r₀ hr₀_pos (s₁ + dt + 1)
  obtain ⟨s₃, hs₃_ge, hs₃_ball⟩ := hcl_ball r₀ hr₀_pos (s₂ + dt + 1)
  have hs₁_0 : 0 ≤ s₁ := hs₁_ge
  have hs₂_0 : 0 ≤ s₂ := by linarith
  have hs₃_0 : 0 ≤ s₃ := by linarith
  rcases hseg_hit s₁ hs₁_0 hs₁_ball with h1 | h1 <;>
    rcases hseg_hit s₂ hs₂_0 hs₂_ball with h2 | h2 <;>
    rcases hseg_hit s₃ hs₃_0 hs₃_ball with h3 | h3
  · exact hcollide_seg s₁ s₂ hs₁_0 hs₂_0 (by linarith) hs₁_ball hs₂_ball _ h1 h2
  · exact hcollide_seg s₁ s₂ hs₁_0 hs₂_0 (by linarith) hs₁_ball hs₂_ball _ h1 h2
  · exact hcollide_seg s₁ s₃ hs₁_0 hs₃_0 (by linarith) hs₁_ball hs₃_ball _ h1 h3
  · exact hcollide_seg s₂ s₃ hs₂_0 hs₃_0 (by linarith) hs₂_ball hs₃_ball _ h2 h3
  · exact hcollide_seg s₂ s₃ hs₂_0 hs₃_0 (by linarith) hs₂_ball hs₃_ball _ h2 h3
  · exact hcollide_seg s₁ s₃ hs₁_0 hs₃_0 (by linarith) hs₁_ball hs₃_ball _ h1 h3
  · exact hcollide_seg s₁ s₂ hs₁_0 hs₂_0 (by linarith) hs₁_ball hs₂_ball _ h1 h2
  · exact hcollide_seg s₁ s₂ hs₁_0 hs₂_0 (by linarith) hs₁_ball hs₂_ball _ h1 h2

/-- **Theorem 3.5 (conditional on bounded `homotopyZeroSet`, ``,
`homotopy.tex:417-437`)**: Suppose `y₀ ∈ extendedFeasibleSet A q`, `0` is a regular value of
`(y, λ) ↦ H(y, y₀, λ)` on `extendedFeasibleSet A q ×ˢ Set.Ioi (0 : ℝ)`, and
`homotopyZeroSet A q y₀` is bounded. Then the unit-speed homotopy trajectory `γ` starting at
`(y₀, 1)` accumulates at some `(yBar, 0)` with `yBar ∈ clExtendedFeasibleSet A q` solving
`limitingSystem A q yBar`, and every cluster point `p` of `γ` as `s → sMax⁻` satisfies
`p.2 = 0`, `p.1 ∈ clExtendedFeasibleSet A q`, and `limitingSystem A q p.1`. -/
theorem exists_limit_point_limitingSystem_of_isBounded_homotopyZeroSet {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} {y₀ : ExtPoint n}
    (hy₀ : y₀ ∈ extendedFeasibleSet A q)
    (hreg : ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
      kktHomotopy A q y₀ p.1 p.2 = 0 →
        Function.Surjective
          (fderiv ℝ (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p))
    (hbdd : Bornology.IsBounded (homotopyZeroSet A q y₀)) :
    ∃ (sMax : WithTop ℝ) (γ : ℝ → ExtPoint n × ℝ) (yBar : ExtPoint n),
      0 < sMax ∧
      γ 0 = (y₀, 1) ∧
      (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
        γ s ∈ extendedFeasibleSet A q ×ˢ Ioc (0 : ℝ) 1 ∧
        kktHomotopy A q y₀ (γ s).1 (γ s).2 = 0 ∧
        DifferentiableAt ℝ γ s ∧
        Real.sqrt ((∑ i : Fin n, ((deriv γ s).1.1 i) ^ 2) +
          (∑ i : Fin n, ((deriv γ s).1.2.1 i) ^ 2) +
          (∑ i : Fin n, ((deriv γ s).1.2.2 i) ^ 2) +
          (deriv γ s).2 ^ 2) = 1) ∧
      (deriv γ 0).2 < 0 ∧
      Set.InjOn γ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax} ∧
      yBar ∈ clExtendedFeasibleSet A q ∧
      limitingSystem A q yBar ∧
      (∀ b : ℝ, sMax = (b : WithTop ℝ) → MapClusterPt (yBar, (0 : ℝ)) (𝓝[<] b) γ) ∧
      (sMax = ⊤ → MapClusterPt (yBar, (0 : ℝ)) Filter.atTop γ) ∧
      (∀ b : ℝ, sMax = (b : WithTop ℝ) → ∀ p : ExtPoint n × ℝ,
        MapClusterPt p (𝓝[<] b) γ →
        p.2 = 0 ∧ p.1 ∈ clExtendedFeasibleSet A q ∧ limitingSystem A q p.1) ∧
      (sMax = ⊤ → ∀ p : ExtPoint n × ℝ,
        MapClusterPt p Filter.atTop γ →
        p.2 = 0 ∧ p.1 ∈ clExtendedFeasibleSet A q ∧ limitingSystem A q p.1) := by
  obtain ⟨hfeas, hz₁₀, hz₂₀⟩ := mem_extendedFeasibleSet.1 hy₀
  obtain ⟨hx₀, hAx₀⟩ := mem_feasibleSet.1 hfeas
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.1 hbdd
  let R : ℝ := max R₀ ‖(y₀, (1 : ℝ))‖ + 1
  let U : Set (ExtPoint n × ℝ) :=
    (extendedFeasibleSet A q ×ˢ Ioo (0 : ℝ) 1) ∩ Metric.ball (0 : ExtPoint n × ℝ) R
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset inter_subset_right
  obtain ⟨sMax, γ, hsMax, hγ0, hγ_props, hderiv0, hinj, hfin⟩ :=
    exists_smoothCurve_kktHomotopy hy₀ hreg
  have hlam_lt_one : ∀ s : ℝ, 0 < s → (s : WithTop ℝ) < sMax → (γ s).2 < 1 := by
    have hno_one : ∀ s : ℝ, 0 < s → (s : WithTop ℝ) < sMax → (γ s).2 ≠ 1 := by
      intro s hs0 hsb hlam1
      have hkp : kktHomotopy A q y₀ (γ s).1 1 = 0 := by
        simpa [hlam1] using (hγ_props s hs0.le hsb).2.1
      have hy1 : (γ s).1 = y₀ := (kktHomotopy_one_eq_zero_iff hy₀ (γ s).1).1 hkp
      exact hs0.ne' (hinj ⟨hs0.le, hsb⟩ ⟨le_rfl, hsMax⟩ ((Prod.ext hy1 hlam1).trans hγ0.symm))
    have h0_has : HasDerivAt (fun s ↦ (γ s).2) (deriv γ 0).2 0 :=
      (ContinuousLinearMap.snd ℝ (ExtPoint n) ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hγ_props 0 le_rfl hsMax).2.2.1.hasDerivAt
    have hev_lt : ∀ᶠ s in 𝓝[>] (0 : ℝ), (γ s).2 < 1 := by
      have hneg := (h0_has.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ)))
        (Iio_mem_nhds hderiv0)
      filter_upwards [hneg, self_mem_nhdsWithin] with s hs_sl (hs_pos : 0 < s)
      simp only [hγ0, zero_add, smul_eq_mul] at hs_sl
      have hmul := mul_lt_mul_of_pos_left hs_sl hs_pos
      rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
      linarith
    intro s hs0 hsb
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact hno_one s hs0 hsb heq.symm
    · obtain ⟨s₁, hs₁_lt, hs₁_mem⟩ := (hev_lt.and (Ioo_mem_nhdsGT hs0)).exists
      have hcont : ContinuousOn (fun t ↦ (γ t).2) (Icc s₁ s) := fun t ht ↦
        (continuous_snd.continuousAt.comp (hγ_props t (le_trans hs₁_mem.1.le ht.1)
          (lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hsb)).2.2.1.continuousAt).continuousWithinAt
      obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := intermediate_value_Icc hs₁_mem.2.le hcont ⟨hs₁_lt.le, hgt.le⟩
      exact hno_one s₂ (lt_of_lt_of_le hs₁_mem.1 hs₂_mem.1)
        (lt_of_le_of_lt (WithTop.coe_le_coe.2 hs₂_mem.2) hsb) hs₂_eq
  have hγ_hz : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax → γ s ∈ homotopyZeroSet A q y₀ := by
    intro s hs0 hsb
    obtain ⟨hmem0, hzero, _, _⟩ := hγ_props s hs0 hsb
    have hlam_le1 : (γ s).2 ≤ 1 := by
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp [hγ0]
      · exact (hlam_lt_one s hs_pos hsb).le
    exact mem_homotopyZeroSet.mpr ⟨hmem0.1, ⟨hmem0.2, hlam_le1⟩, hzero⟩
  have hγ_U : ∀ s : ℝ, 0 < s → (s : WithTop ℝ) < sMax → γ s ∈ U := by
    intro s hs0 hsb
    refine ⟨⟨(hγ_props s hs0.le hsb).1.1, (hγ_props s hs0.le hsb).1.2, hlam_lt_one s hs0 hsb⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hR₀ (γ s) (hγ_hz s hs0.le hsb), le_max_left R₀ ‖(y₀, (1 : ℝ))‖]
  have hcomp_clo : IsCompact (closure U) := hU_bdd.isCompact_closure
  have hex_frontier : ∃ pBar ∈ frontier U,
      (∀ b : ℝ, sMax = (b : WithTop ℝ) → MapClusterPt pBar (𝓝[<] b) γ) ∧
      (sMax = ⊤ → MapClusterPt pBar atTop γ) := by
    cases sMax with
    | top =>
      have hmaps : ∀ k : ℕ, γ ((k : ℝ) + 1) ∈ closure U := fun k ↦
        subset_closure (hγ_U ((k : ℝ) + 1) (by positivity) (WithTop.coe_lt_top _))
      obtain ⟨pBar, hpBar_clo, ψ, hψ_mono, hψ_lim⟩ := hcomp_clo.tendsto_subseq hmaps
      have hcomp_top : Tendsto (fun k : ℕ ↦ (ψ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have hcl_top : MapClusterPt pBar atTop γ :=
        (ClusterPt.of_le_nhds hψ_lim).mono (Filter.map_mono hcomp_top)
      have hinj_top : Set.InjOn γ (Ici 0) :=
        hinj.mono fun s (hs : 0 ≤ s) ↦ (⟨hs, WithTop.coe_lt_top s⟩ : 0 ≤ s ∧ (s : WithTop ℝ) < ⊤)
      have hpBar_notU : pBar ∉ U := fun hpBar_U ↦
        not_mapClusterPt_atTop_of_surjective_in_open (contDiff_kktHomotopy_pair A q y₀)
          (fun s hs ↦ hγ_props s hs (WithTop.coe_lt_top s)) hinj_top
          hreg ⟨hpBar_U.1.1, hpBar_U.1.2.1⟩ hcl_top
      exact ⟨pBar, ⟨hpBar_clo, fun hp ↦ hpBar_notU (interior_subset hp)⟩,
        fun _ h ↦ absurd h.symm WithTop.coe_ne_top, fun _ ↦ hcl_top⟩
    | coe b =>
      obtain ⟨hb_pos, hno_cl⟩ := hfin b rfl
      have hfreq : ∃ᶠ s in 𝓝[<] b, γ s ∈ closure U :=
        Filter.Eventually.frequently (by
          filter_upwards [Ico_mem_nhdsLT (half_lt_self hb_pos)] with s hs
          exact subset_closure (hγ_U s (lt_of_lt_of_le (half_pos hb_pos) hs.1)
            (WithTop.coe_lt_coe.2 hs.2)))
      obtain ⟨pBar, hpBar_clo, hpBar_cl⟩ := hcomp_clo.exists_mapClusterPt_of_frequently hfreq
      have hpBar_notU : pBar ∉ U :=
        fun hpBar_U ↦ hno_cl pBar ⟨hpBar_U.1.1, hpBar_U.1.2.1⟩ hpBar_cl
      refine ⟨pBar, ⟨hpBar_clo, fun hp ↦ hpBar_notU (interior_subset hp)⟩, ?_,
        fun h ↦ absurd h WithTop.coe_ne_top⟩
      intro b' hb'
      obtain rfl : b = b' := WithTop.coe_inj.1 hb'
      exact hpBar_cl
  obtain ⟨pBar, _, hpBar_fin, hpBar_top⟩ := hex_frontier
  have hcluster : ∀ p : ExtPoint n × ℝ,
      (∀ b : ℝ, sMax = (b : WithTop ℝ) → MapClusterPt p (𝓝[<] b) γ) →
      (sMax = ⊤ → MapClusterPt p atTop γ) →
      p.2 = 0 ∧ p.1 ∈ clExtendedFeasibleSet A q ∧ limitingSystem A q p.1 := by
    intro p hp_fin hp_top
    have hp_notU : p ∉ U := by
      cases sMax with
      | top =>
        intro hp_U
        have hinj_top : Set.InjOn γ (Ici 0) :=
          hinj.mono fun s (hs : 0 ≤ s) ↦
            (⟨hs, WithTop.coe_lt_top s⟩ : 0 ≤ s ∧ (s : WithTop ℝ) < ⊤)
        exact not_mapClusterPt_atTop_of_surjective_in_open (contDiff_kktHomotopy_pair A q y₀)
          (fun s hs ↦ hγ_props s hs (WithTop.coe_lt_top s)) hinj_top
          hreg ⟨hp_U.1.1, hp_U.1.2.1⟩ (hp_top rfl)
      | coe b =>
        intro hp_U
        exact (hfin b rfl).2 p ⟨hp_U.1.1, hp_U.1.2.1⟩ (hp_fin b rfl)
    have hmem_of_cl : ∀ {S : Set (ExtPoint n × ℝ)}, IsClosed S →
        (∀ s : ℝ, 0 < s → (s : WithTop ℝ) < sMax → γ s ∈ S) → p ∈ S := by
      intro S hS hγS
      cases sMax with
      | top =>
        exact hS.mem_of_mapClusterPt (hp_top rfl)
          (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
              exact hγS s hs (WithTop.coe_lt_top s))
      | coe b =>
        obtain ⟨hb_pos, _⟩ := hfin b rfl
        exact hS.mem_of_mapClusterPt (hp_fin b rfl)
          (by filter_upwards [Ico_mem_nhdsLT (half_lt_self hb_pos)] with s hs
              exact hγS s (lt_of_lt_of_le (half_pos hb_pos) hs.1) (WithTop.coe_lt_coe.2 hs.2))
    have hp_cl : p.1 ∈ clExtendedFeasibleSet A q :=
      hmem_of_cl ((isClosed_clExtendedFeasibleSet A q).preimage continuous_fst)
        fun s hs hsb ↦ extendedFeasibleSet_subset_clExtendedFeasibleSet A q
          (hγ_props s hs.le hsb).1.1
    have hlam_ge0 : 0 ≤ p.2 :=
      hmem_of_cl (isClosed_Ici.preimage continuous_snd)
        fun s hs hsb ↦ (hγ_props s hs.le hsb).1.2.le
    have hzero_p : kktHomotopy A q y₀ p.1 p.2 = 0 :=
      hmem_of_cl (isClosed_singleton.preimage (contDiff_kktHomotopy_pair A q y₀).continuous)
        fun s hs hsb ↦ (hγ_props s hs.le hsb).2.1
    have hp_in_ball : p ∈ Metric.ball (0 : ExtPoint n × ℝ) R := by
      have hmem_cb := hmem_of_cl Metric.isClosed_closedBall fun s hs hsb ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hR₀ (γ s) (hγ_hz s hs.le hsb)
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hmem_cb
      linarith [le_max_left R₀ ‖(y₀, (1 : ℝ))‖]
    have hlam_le1 : p.2 ≤ 1 :=
      hmem_of_cl (isClosed_Iic.preimage continuous_snd) fun s hs hsb ↦
        (mem_homotopyZeroSet.mp (hγ_hz s hs.le hsb)).2.1.2
    obtain ⟨hfeas_p, hz₁_p, hz₂_p⟩ := mem_clExtendedFeasibleSet.1 hp_cl
    obtain ⟨hx_p, hAx_p⟩ := mem_clFeasibleSet.1 hfeas_p
    have hlam_zero : p.2 = 0 := by
      refine le_antisymm ?_ hlam_ge0
      by_contra hpos
      push Not at hpos
      have hp_ext : p.1 ∈ extendedFeasibleSet A q := by
        rw [mem_extendedFeasibleSet, mem_feasibleSet]
        have h21_i : ∀ i, p.1.2.1 i * p.1.1 i = p.2 * (y₀.2.1 i * y₀.1 i) := fun i ↦ by
          have hi := congrFun (congrArg (fun q' : ExtPoint n ↦ q'.2.1) hzero_p) i
          simp only [kktHomotopy_snd_fst_apply, Prod.snd_zero, Prod.fst_zero,
            Pi.zero_apply, sub_eq_zero] at hi
          exact hi
        have h22_i : ∀ i, p.1.2.2 i * (A *ᵥ p.1.1 + q) i =
            p.2 * (y₀.2.2 i * (A *ᵥ y₀.1 + q) i) := fun i ↦ by
          have hi := congrFun (congrArg (fun q' : ExtPoint n ↦ q'.2.2) hzero_p) i
          simp only [kktHomotopy_snd_snd_apply, Prod.snd_zero, Pi.zero_apply, sub_eq_zero] at hi
          exact hi
        refine ⟨⟨fun i ↦ (hx_p i).lt_of_ne' fun h0 ↦ ?_,
          fun i ↦ (hAx_p i).lt_of_ne' fun h0 ↦ ?_⟩,
          fun i ↦ (hz₁_p i).lt_of_ne' fun h0 ↦ ?_,
          fun i ↦ (hz₂_p i).lt_of_ne' fun h0 ↦ ?_⟩
        · have := h21_i i; rw [h0, mul_zero] at this
          linarith [mul_pos hpos (mul_pos (hz₁₀ i) (hx₀ i))]
        · have := h22_i i; rw [h0, mul_zero] at this
          linarith [mul_pos hpos (mul_pos (hz₂₀ i) (hAx₀ i))]
        · have := h21_i i; rw [h0, zero_mul] at this
          linarith [mul_pos hpos (mul_pos (hz₁₀ i) (hx₀ i))]
        · have := h22_i i; rw [h0, zero_mul] at this
          linarith [mul_pos hpos (mul_pos (hz₂₀ i) (hAx₀ i))]
      rcases eq_or_lt_of_le hlam_le1 with hp1 | hp_lt1
      · have hkp1 : kktHomotopy A q y₀ p.1 1 = 0 := hp1 ▸ hzero_p
        have hy1 : p.1 = y₀ := (kktHomotopy_one_eq_zero_iff hy₀ p.1).1 hkp1
        have hp_eq_y0 : p = (y₀, 1) := Prod.ext hy1 hp1
        cases sMax with
        | top =>
          have hinj_top : Set.InjOn γ (Ici 0) :=
            hinj.mono fun s (hs : 0 ≤ s) ↦
              (⟨hs, WithTop.coe_lt_top s⟩ : 0 ≤ s ∧ (s : WithTop ℝ) < ⊤)
          exact not_mapClusterPt_atTop_of_surjective_in_open (contDiff_kktHomotopy_pair A q y₀)
            (fun s hs ↦ hγ_props s hs (WithTop.coe_lt_top s)) hinj_top
            hreg ⟨hy₀, zero_lt_one⟩ (hp_eq_y0 ▸ hp_top rfl)
        | coe b =>
          exact (hfin b rfl).2 (y₀, 1) ⟨hy₀, zero_lt_one⟩ (hp_eq_y0 ▸ hp_fin b rfl)
      · exact hp_notU ⟨⟨hp_ext, hpos, hp_lt1⟩, hp_in_ball⟩
    have hlim_sys : limitingSystem A q p.1 := by
      rw [← kktHomotopy_zero_eq_zero_iff A q y₀ p.1]
      simpa [hlam_zero] using hzero_p
    exact ⟨hlam_zero, hp_cl, hlim_sys⟩
  obtain ⟨hlamBar_zero, hyBar_cl, hlim_sys⟩ := hcluster pBar hpBar_fin hpBar_top
  have hpBar_eq : pBar = (pBar.1, (0 : ℝ)) := Prod.ext rfl hlamBar_zero
  refine ⟨sMax, γ, pBar.1, hsMax, hγ0, ?_, hderiv0, hinj, hyBar_cl, hlim_sys, ?_, ?_, ?_, ?_⟩
  · intro s hs0 hsb
    obtain ⟨_, hzero, hd, hnorm⟩ := hγ_props s hs0 hsb
    have hmem_hz := mem_homotopyZeroSet.mp (hγ_hz s hs0 hsb)
    exact ⟨⟨hmem_hz.1, hmem_hz.2.1⟩, hzero, hd, hnorm⟩
  · intro b hb; rw [← hpBar_eq]; exact hpBar_fin b hb
  · intro htop; rw [← hpBar_eq]; exact hpBar_top htop
  · intro b hb p hp
    refine hcluster p (fun b' hb' ↦ ?_) (fun htop ↦ absurd (hb.symm.trans htop) WithTop.coe_ne_top)
    obtain rfl : b = b' := WithTop.coe_inj.1 (hb.symm.trans hb')
    exact hp
  · intro htop p hp
    exact hcluster p (fun b hb ↦ absurd (hb.symm.trans htop) WithTop.coe_ne_top) (fun _ ↦ hp)

/-- **Theorem 3.5 (``, `homotopy.tex:417-437`)**: Suppose
`y₀ ∈ extendedFeasibleSet A q` and `0` is a regular value of `(y, λ) ↦ H(y, y₀, λ)` on
`extendedFeasibleSet A q ×ˢ Set.Ioi (0 : ℝ)`. Then the unit-speed homotopy trajectory `γ`
starting at `(y₀, 1)` accumulates at some `(yBar, 0)` with `yBar ∈ clExtendedFeasibleSet A q`
solving `limitingSystem A q yBar`, and every cluster point `p` of `γ` as `s → sMax⁻` satisfies
`p.2 = 0`, `p.1 ∈ clExtendedFeasibleSet A q`, and `limitingSystem A q p.1`. -/
theorem exists_limit_point_limitingSystem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ}
    {y₀ : ExtPoint n} (hy₀ : y₀ ∈ extendedFeasibleSet A q)
    (hreg : ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
      kktHomotopy A q y₀ p.1 p.2 = 0 →
        Function.Surjective
          (fderiv ℝ (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p)) :
    ∃ (sMax : WithTop ℝ) (γ : ℝ → ExtPoint n × ℝ) (yBar : ExtPoint n),
      0 < sMax ∧
      γ 0 = (y₀, 1) ∧
      (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
        γ s ∈ extendedFeasibleSet A q ×ˢ Ioc (0 : ℝ) 1 ∧
        kktHomotopy A q y₀ (γ s).1 (γ s).2 = 0 ∧
        DifferentiableAt ℝ γ s ∧
        Real.sqrt ((∑ i : Fin n, ((deriv γ s).1.1 i) ^ 2) +
          (∑ i : Fin n, ((deriv γ s).1.2.1 i) ^ 2) +
          (∑ i : Fin n, ((deriv γ s).1.2.2 i) ^ 2) +
          (deriv γ s).2 ^ 2) = 1) ∧
      (deriv γ 0).2 < 0 ∧
      Set.InjOn γ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax} ∧
      yBar ∈ clExtendedFeasibleSet A q ∧
      limitingSystem A q yBar ∧
      (∀ b : ℝ, sMax = (b : WithTop ℝ) → MapClusterPt (yBar, (0 : ℝ)) (𝓝[<] b) γ) ∧
      (sMax = ⊤ → MapClusterPt (yBar, (0 : ℝ)) Filter.atTop γ) ∧
      (∀ b : ℝ, sMax = (b : WithTop ℝ) → ∀ p : ExtPoint n × ℝ,
        MapClusterPt p (𝓝[<] b) γ →
        p.2 = 0 ∧ p.1 ∈ clExtendedFeasibleSet A q ∧ limitingSystem A q p.1) ∧
      (sMax = ⊤ → ∀ p : ExtPoint n × ℝ,
        MapClusterPt p Filter.atTop γ →
        p.2 = 0 ∧ p.1 ∈ clExtendedFeasibleSet A q ∧ limitingSystem A q p.1) :=
  exists_limit_point_limitingSystem_of_isBounded_homotopyZeroSet hy₀ hreg
    (isBounded_homotopyZeroSet hy₀)

/-- Every point `(y, 0)` in the closure of `homotopyZeroSet A q y₀` lies in
`clExtendedFeasibleSet A q` and solves `limitingSystem A q y` (Theorem 3.5, ``,
`homotopy.tex:417-437`). -/
theorem limitingSystem_of_mem_closure_homotopyZeroSet {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {q : Fin n → ℝ} {y₀ : ExtPoint n}
    {p : ExtPoint n × ℝ} (hp : p ∈ closure (homotopyZeroSet A q y₀)) (hp0 : p.2 = 0) :
    p.1 ∈ clExtendedFeasibleSet A q ∧ limitingSystem A q p.1 := by
  have hsub₁ : homotopyZeroSet A q y₀ ⊆ Prod.fst ⁻¹' clExtendedFeasibleSet A q :=
    fun _ hp' ↦ extendedFeasibleSet_subset_clExtendedFeasibleSet A q (mem_homotopyZeroSet.mp hp').1
  have hp1 : p.1 ∈ clExtendedFeasibleSet A q :=
    closure_minimal hsub₁ ((isClosed_clExtendedFeasibleSet A q).preimage continuous_fst) hp
  have hsub₂ : homotopyZeroSet A q y₀ ⊆
      (fun p' : ExtPoint n × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) ⁻¹' {0} :=
    fun _ hp' ↦ (mem_homotopyZeroSet.mp hp').2.2
  have hpz : kktHomotopy A q y₀ p.1 p.2 = 0 :=
    closure_minimal hsub₂
      (isClosed_singleton.preimage (contDiff_kktHomotopy_pair A q y₀).continuous) hp
  rw [hp0, kktHomotopy_zero_eq_zero_iff] at hpz
  exact ⟨hp1, hpz⟩

/-- Non-vacuity witness for `exists_limit_point_limitingSystem`: for `A = !![(1 : ℝ)]` and
`q = ![(0 : ℝ)]`, there exists a regular starting point `y₀ ∈ extendedFeasibleSet A q`
satisfying all hypotheses and conclusions of `exists_limit_point_limitingSystem`. -/
theorem exists_limit_point_limitingSystem_witness :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (q : Fin 1 → ℝ) (y₀ : ExtPoint 1),
      y₀ ∈ extendedFeasibleSet A q ∧
      (∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
        kktHomotopy A q y₀ p.1 p.2 = 0 →
          Function.Surjective
            (fderiv ℝ (fun p' : ExtPoint 1 × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p)) ∧
      ∃ (sMax : WithTop ℝ) (γ : ℝ → ExtPoint 1 × ℝ) (yBar : ExtPoint 1),
        0 < sMax ∧
        γ 0 = (y₀, 1) ∧
        (∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < sMax →
          γ s ∈ extendedFeasibleSet A q ×ˢ Ioc (0 : ℝ) 1 ∧
          kktHomotopy A q y₀ (γ s).1 (γ s).2 = 0 ∧
          DifferentiableAt ℝ γ s ∧
          Real.sqrt ((∑ i : Fin 1, ((deriv γ s).1.1 i) ^ 2) +
            (∑ i : Fin 1, ((deriv γ s).1.2.1 i) ^ 2) +
            (∑ i : Fin 1, ((deriv γ s).1.2.2 i) ^ 2) +
            (deriv γ s).2 ^ 2) = 1) ∧
        (deriv γ 0).2 < 0 ∧
        Set.InjOn γ {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < sMax} ∧
        yBar ∈ clExtendedFeasibleSet A q ∧
        limitingSystem A q yBar ∧
        (∀ b : ℝ, sMax = (b : WithTop ℝ) → MapClusterPt (yBar, (0 : ℝ)) (𝓝[<] b) γ) ∧
        (sMax = ⊤ → MapClusterPt (yBar, (0 : ℝ)) Filter.atTop γ) ∧
        (∀ b : ℝ, sMax = (b : WithTop ℝ) → ∀ p : ExtPoint 1 × ℝ,
          MapClusterPt p (𝓝[<] b) γ →
          p.2 = 0 ∧ p.1 ∈ clExtendedFeasibleSet A q ∧ limitingSystem A q p.1) ∧
        (sMax = ⊤ → ∀ p : ExtPoint 1 × ℝ,
          MapClusterPt p Filter.atTop γ →
          p.2 = 0 ∧ p.1 ∈ clExtendedFeasibleSet A q ∧ limitingSystem A q p.1) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let q : Fin 1 → ℝ := ![0]
  let yInit : ExtPoint 1 := (![1], ![1], ![1])
  have hyInit : yInit ∈ extendedFeasibleSet A q := by
    rw [mem_extendedFeasibleSet, mem_feasibleSet]
    refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i; simp [yInit]
    · fin_cases i; simp [A, q, yInit]
    · fin_cases i; simp [yInit]
    · fin_cases i; simp [yInit]
  have hclo : yInit ∈ closure {y₀ ∈ extendedFeasibleSet A q |
      ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
        kktHomotopy A q y₀ p.1 p.2 = 0 →
          Function.Surjective
            (fderiv ℝ (fun p' : ExtPoint 1 × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p)} :=
    dense_isRegularValue_kktHomotopy A q hyInit
  have hne : ({y₀ ∈ extendedFeasibleSet A q |
      ∀ p ∈ extendedFeasibleSet A q ×ˢ Ioi (0 : ℝ),
        kktHomotopy A q y₀ p.1 p.2 = 0 →
          Function.Surjective
            (fderiv ℝ (fun p' : ExtPoint 1 × ℝ ↦ kktHomotopy A q y₀ p'.1 p'.2) p)}).Nonempty :=
    closure_nonempty_iff.mp ⟨yInit, hclo⟩
  obtain ⟨y₀, hy₀, hreg⟩ := hne
  exact ⟨A, q, y₀, hy₀, hreg, exists_limit_point_limitingSystem hy₀ hreg⟩

end Theorem3_5

end Papers.arxiv_2108_06497

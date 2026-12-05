module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05680.ErrataLower

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Source Erratum Counterexample: Cross-Derivative Block Sign and Transpose

Formalizes a concrete `C^∞` Euclidean minimax counterexample (with positive dimensions
`(2, 2, 1, 1, 1, 1)` satisfying `IsLocalMinimax`, `HasLowerJUC`, and `HasUpperJUC`) showing
that the reduced Schur Hessian built from `crossBlock` matches `\nabla^2 \varphi(x^*)`, whereas
the literal block `crossBlockLiteral` from `\label{Nx}` (L231-238 of `arXiv:2111.05680v1`, with
untransposed `\nabla^2_{xy} L` and `+J_x g_A`) disagrees.
-/

public section

open Filter Set Matrix
open scoped BigOperators Topology

namespace Papers.arxiv_2111_05680

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev proj {k : ℕ} (i : Fin k) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := EuclideanSpace.proj (𝕜 := ℝ) i

/-- Literal cross-derivative block matrix `N_\alpha(x)` from `\label{Nx}` (L231-238, with
untransposed `\nabla^2_{xy} L` when `m = n` and positive `+J_x g_A`), retained solely to
formalize the source erratum counterexample. -/
@[expose] noncomputable def ConstrainedMinimax.crossBlockLiteral {n : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      ιH ιG ιh ιg)
    (A : Finset ιg) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))
    (μ : ιh → ℝ) (lam : ιg → ℝ) :
    Matrix (Fin n ⊕ (ιh ⊕ A)) (Fin n) ℝ :=
  Matrix.fromRows (P.crossHessian x y μ lam)
    (Matrix.fromRows (jacobianMatrix (fun x' i ↦ P.lowerEq i x' y) x)
      (jacobianMatrix (fun x' (j : A) ↦ P.lowerIneq j.1 x' y) x))

/-- Definitional unfolding of `ConstrainedMinimax.crossBlockLiteral`. -/
theorem ConstrainedMinimax.crossBlockLiteral_def {n : ℕ} {ιH ιG ιh ιg : Type*}
    [Fintype ιh] [Fintype ιg]
    (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
      ιH ιG ιh ιg)
    (A : Finset ιg) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))
    (μ : ιh → ℝ) (lam : ιg → ℝ) :
    P.crossBlockLiteral A x y μ lam =
      Matrix.fromRows (P.crossHessian x y μ lam)
        (Matrix.fromRows (jacobianMatrix (fun x' i ↦ P.lowerEq i x' y) x)
          (jacobianMatrix (fun x' (j : A) ↦ P.lowerIneq j.1 x' y) x)) := rfl

private noncomputable def nxProblem :
    ConstrainedMinimax E2 E2 (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
  ⟨fun x y ↦ 2 * (x 0) ^ 2 + x 0 + y 0 - (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2) +
      x 0 * y 0 + 2 * x 0 * y 1,
    fun _ x ↦ x 1, fun _ _ ↦ -1, fun _ _ y ↦ y 1, fun _ x y ↦ x 0 + y 0⟩

private def nxK4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![-1, 0, 0, -1], ![0, -1, 1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]]

private def nxKinv4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, -1], ![0, 0, 1, 0], ![0, 1, 1, 0], ![-1, 0, 0, 1]]

private def nxN4 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![2, 0], ![0, 0], ![-1, 0]]

private def nxNL4 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 2], ![0, 0], ![0, 0], ![1, 0]]

/-- Counterexample to `\label{Nx}` (L231-238): on a `C^∞` constrained minimax problem with
positive dimensions `(2, 2, 1, 1, 1, 1)` satisfying `IsLocalMinimax`, `HasLowerJUC`, and
`HasUpperJUC`, the reduced Schur Hessian built from `crossBlock` equals
`\nabla^2 \varphi(x^*) = \mathrm{diag}(1, 0)`, whereas the literal formula using
`crossBlockLiteral` disagrees at both `(0, 0)` and `(0, 1)`. -/
theorem erratum_Nx_sign_transpose :
    ∃ (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2)) (uStar vStar : Fin 1 → ℝ)
      (yStar : EuclideanSpace ℝ (Fin 2)) (μStar lamStar : Fin 1 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ P.obj p.1 p.2) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (P.upperEq j)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (P.upperIneq i)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ P.lowerEq i p.1 p.2)) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ P.lowerIneq j p.1 p.2)) ∧
      P.IsLocalMinimax xStar yStar ∧
      P.HasLowerJUC xStar yStar μStar lamStar ∧
      P.HasUpperJUC xStar uStar vStar yStar μStar lamStar ∧
      ∃ (y : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (μ lam : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ),
        y xStar = yStar ∧ μ xStar = μStar ∧ lam xStar = lamStar ∧
        (∀ x ∈ Metric.ball xStar (1 / 2),
          P.HasLowerJUC x (y x) (μ x) (lam x) ∧
            ∀ z ∈ P.lowerSet x, P.obj x z ≤ P.obj x (y x)) ∧
        let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ P.obj x (y x)
        let A := P.lowerActiveFinset xStar yStar
        let schurLiteral : Matrix (Fin 2) (Fin 2) ℝ :=
          Optimization.hessianMatrix (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar +
            (∑ j : Fin 1, uStar j • Optimization.hessianMatrix (P.upperEq j) xStar) +
            (∑ i : Fin 1, vStar i • Optimization.hessianMatrix (P.upperIneq i) xStar) -
            (P.crossBlockLiteral A xStar yStar μStar lamStar)ᵀ *
              (P.kktMatrix A xStar yStar μStar lamStar)⁻¹ *
              (P.crossBlockLiteral A xStar yStar μStar lamStar)
        Optimization.hessianMatrix φ xStar =
          P.schurReducedHessian A xStar uStar vStar yStar μStar lamStar ∧
        Optimization.hessianMatrix φ xStar ≠ schurLiteral ∧
        Optimization.hessianMatrix φ xStar 0 0 ≠ schurLiteral 0 0 ∧
        Optimization.hessianMatrix φ xStar 0 1 ≠ schurLiteral 0 1 ∧
        P.crossBlock A xStar yStar μStar lamStar ≠
          P.crossBlockLiteral A xStar yStar μStar lamStar := by
  let P := nxProblem
  let xStar : E2 := 0; let yStar : E2 := 0; let uStar : Fin 1 → ℝ := 0
  let vStar : Fin 1 → ℝ := 0; let μStar : Fin 1 → ℝ := 0; let lamStar : Fin 1 → ℝ := fun _ ↦ 1
  have hobj_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : E2 × E2 ↦ P.obj p.1 p.2) := by
    have hx0 := contDiff_proj_fst_euclid (k := 2) (l := 2) (n := (⊤ : ℕ∞)) 0
    have hy0 := contDiff_proj_snd_euclid (k := 2) (l := 2) (n := (⊤ : ℕ∞)) 0
    exact ((((((ContDiff.mul contDiff_const (hx0.pow 2)).add hx0).add hy0).sub
      (ContDiff.mul contDiff_const ((hy0.pow 2).add ((contDiff_proj_snd_euclid 1).pow 2)))).add
      (hx0.mul hy0)).add ((ContDiff.mul contDiff_const hx0).mul (contDiff_proj_snd_euclid 1)))
  have hLy_fderiv : ∀ x y μ lam, fderiv ℝ (fun y' ↦ P.lagrangian x y' μ lam) y =
      (-y 0 + 1 + x 0 - lam 0) • proj 0 + (-y 1 + 2 * x 0 + μ 0) • proj 1 := fun x y μ lam ↦ by
    rw [show (fun y' ↦ P.lagrangian x y' μ lam) = fun y' ↦ -(1 / 2 : ℝ) * (y' 0) ^ 2 +
        -(1 / 2 : ℝ) * (y' 1) ^ 2 + (1 + x 0 - lam 0) * y' 0 + (2 * x 0 + μ 0) * y' 1 +
        (2 * (x 0) ^ 2 + x 0 - lam 0 * x 0) from
      funext fun y' ↦ by rw [P.lagrangian_apply]; simp [P, nxProblem]; ring,
      fderiv_quad2_euclid]
    ext v; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
  have hLx_fderiv : ∀ x y μ lam, fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x =
      (4 * x 0 + 1 + y 0 + 2 * y 1 - lam 0) • proj 0 := fun x y μ lam ↦ by
    rw [show (fun x' ↦ P.lagrangian x' y μ lam) = fun x' ↦ 2 * (x' 0) ^ 2 + 0 * (x' 1) ^ 2 +
        (1 + y 0 + 2 * y 1 - lam 0) * x' 0 + 0 * x' 1 +
        (y 0 - (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2) + μ 0 * y 1 - lam 0 * y 0) from
      funext fun x' ↦ by rw [P.lagrangian_apply]; simp [P, nxProblem]; ring,
      fderiv_quad2_euclid]
    ext v; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]; ring
  have hLy_fderiv2 : ∀ x y μ lam,
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') y =
        ((-1 : ℝ) • proj 0).smulRight (proj 0) + ((-1 : ℝ) • proj 1).smulRight (proj 1) :=
    fun x y μ lam ↦ by
      rw [show (fun y' : E2 ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μ lam) y') =
        fun y' ↦ (-1 * y' 0 + (1 + x 0 - lam 0)) • proj 0 + (-1 * y' 1 + (2 * x 0 + μ 0)) • proj 1
        from funext fun y' ↦ by
          rw [hLy_fderiv]; ext v; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
          ring, fderiv2_linear2_euclid]
  let yFun : E2 → E2 := fun x ↦ WithLp.toLp 2 ![-(x 0), 0]
  let μFun : E2 → Fin 1 → ℝ := fun x _ ↦ -2 * x 0
  let lamFun : E2 → Fin 1 → ℝ := fun x _ ↦ 1 + 2 * x 0
  have hy_at0 : yFun xStar = yStar := by ext i; fin_cases i <;> simp [yFun, xStar, yStar]
  have hlow_ball : ∀ x ∈ Metric.ball xStar (1 / 2),
      P.HasLowerJUC x (yFun x) (μFun x) (lamFun x) ∧
        ∀ z ∈ P.lowerSet x, P.obj x z ≤ P.obj x (yFun x) := by
    intro x hx
    have hx0 : |x 0| < 1 / 2 := (abs_coord_le_norm_euclid x 0).trans_lt
      (by simpa [xStar, dist_zero_right] using Metric.mem_ball.1 hx)
    have hlam_pos : 0 < lamFun x 0 := by linarith [(abs_lt.1 hx0).1]
    have hdg : fderiv ℝ (P.lowerIneq 0 x) (yFun x) = proj 0 := by
      rw [show P.lowerIneq 0 x = fun z : E2 ↦ x 0 + z 0 from rfl]
      simpa using ((hasFDerivAt_const (x 0) (yFun x)).fun_add
        (hasFDerivAt_coord_euclid (k := 2) 0 (yFun x))).fderiv
    have hobj_y : fderiv ℝ (P.obj x) (yFun x) =
        (1 + 2 * x 0) • proj 0 + (2 * x 0) • proj 1 := by
      rw [show P.obj x = fun z ↦ -(1 / 2 : ℝ) * (z 0) ^ 2 + -(1 / 2 : ℝ) * (z 1) ^ 2 +
          (1 + x 0) * z 0 + (2 * x 0) * z 1 + (2 * (x 0) ^ 2 + x 0) from
        funext fun z ↦ by simp [P, nxProblem]; ring, fderiv_quad2_euclid]
      ext v; simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, yFun,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    refine ⟨⟨⟨⟨fun _ ↦ by simp [P, nxProblem, yFun], fun _ ↦ by simp [P, nxProblem, yFun]⟩,
        fun _ ↦ hlam_pos.le, fun _ ↦ by simp [P, nxProblem, yFun], by
          rw [hLy_fderiv]; ext v
          simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply, zero_apply, yFun, μFun,
            lamFun, Matrix.cons_val_zero, Matrix.cons_val_one]; ring⟩, ?_, ?_, ?_⟩, fun z hz ↦ ?_⟩
    · rw [P.hasLowerLICQ_iff, show (fun i : Fin 1 ↦ fderiv ℝ (P.lowerEq i x) (yFun x)) =
          fun _ ↦ proj 1 from funext fun _ ↦ fderiv_coord_euclid 1 (yFun x)]
      exact linIndep_fin1_pair (by decide : (1 : Fin 2) ≠ 0) _ fun _ ↦ hdg
    · rw [P.hasLowerStrictCompl_iff]; intro j
      rw [Fin.eq_zero j]
      dsimp only [P, nxProblem, yFun]
      simp only [Matrix.cons_val_zero, add_neg_cancel, sub_zero]
      exact hlam_pos
    · rw [P.hasLowerSSOSC_iff]; intro d hd hne; rw [P.mem_lowerCriticalCone_iff] at hd
      have hd1 : d 1 = 0 := by simpa [P, nxProblem, fderiv_coord_euclid] using hd.1 0
      have hd0_le : d 0 ≤ 0 := by
        have := hd.2.1 0 (by simp [P, nxProblem, yFun]); rwa [hdg] at this
      have hd0_ge : 0 ≤ d 0 := by
        have := hd.2.2; rw [hobj_y] at this
        simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply] at this
        rw [hd1, mul_zero, add_zero] at this
        exact nonneg_of_mul_nonneg_right this hlam_pos
      exact absurd (by ext i; fin_cases i <;> [exact le_antisymm hd0_le hd0_ge; exact hd1]) hne
    · have hz1 : z 1 = 0 := (P.mem_lowerSet_iff.1 hz).1 0
      have hz0 : x 0 + z 0 ≤ 0 := (P.mem_lowerSet_iff.1 hz).2 0
      have hdiff : P.obj x (yFun x) - P.obj x z =
          (1 / 2 : ℝ) * (z 0 + x 0) ^ 2 - (1 + 2 * x 0) * (x 0 + z 0) := by
        simp only [P, nxProblem, yFun, hz1, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      nlinarith [sq_nonneg (z 0 + x 0),
        mul_nonneg_of_nonpos_of_nonpos (show -(1 + 2 * x 0) ≤ 0 by linarith) hz0]
  have hlow_juc : P.HasLowerJUC xStar yStar μStar lamStar := by
    simpa [hy_at0, show μFun xStar = μStar from funext fun _ ↦ by simp [μFun, μStar, xStar],
      show lamFun xStar = lamStar from funext fun _ ↦ by simp [lamFun, lamStar, xStar]] using
      (hlow_ball xStar (Metric.mem_ball_self (by norm_num))).1
  have hminimax : P.IsLocalMinimax xStar yStar := by
    rw [P.isLocalMinimax_iff]
    refine ⟨⟨fun _ ↦ by simp [P, nxProblem, xStar], fun _ ↦ by simp [P, nxProblem]⟩,
      ⟨fun _ ↦ by simp [P, nxProblem, yStar], fun _ ↦ by simp [P, nxProblem, xStar, yStar]⟩,
      1 / 4, by norm_num, fun δ ↦ δ, fun _ hδ ↦ hδ.1.le,
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      fun _ _ y ⟨hyS, _⟩ ↦ by simpa [hy_at0] using
        (hlow_ball xStar (Metric.mem_ball_self (by norm_num))).2 y (by simpa [xStar] using hyS),
      fun δ hδ x ⟨_, hxb⟩ ↦ ?_⟩
    have hxball : x ∈ Metric.ball xStar (1 / 2) :=
      Metric.mem_ball.2 ((Metric.mem_closedBall.1 hxb).trans_lt (by linarith [hδ.2]))
    have hy_ball : yFun x ∈ Metric.closedBall yStar δ := by
      rw [Metric.mem_closedBall, dist_zero_right, show ‖yFun x‖ = |x 0| by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [yFun, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]]
      exact (abs_coord_le_norm_euclid x 0).trans (by simpa [xStar, dist_zero_right] using hxb)
    exact ⟨yFun x, ⟨(hlow_ball x hxball).1.1.1, hy_ball⟩, by
      rw [show P.obj xStar yStar = 0 by simp [P, nxProblem, xStar, yStar],
        show P.obj x (yFun x) = (1 / 2 : ℝ) * (x 0) ^ 2 by simp [P, nxProblem, yFun]; ring]
      positivity⟩
  let A := P.lowerActiveFinset xStar yStar
  let idx0 : A := ⟨0, by simp [A, P, nxProblem, xStar, yStar]⟩
  let e4 : Fin 2 ⊕ (Fin 1 ⊕ A) ≃ Fin 4 :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 3))
      invFun := ![.inl 0, .inl 1, .inr (.inl 0), .inr (.inr idx0)]
      left_inv := fun a ↦ by
        rcases a with i | (i | i)
        · fin_cases i <;> rfl
        · rw [Fin.eq_zero i]; rfl
        · exact congrArg (Sum.inr ∘ Sum.inr)
            (Subtype.ext (Fin.ext (by simp [idx0, Fin.eq_zero i.1])))
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hK_eq : P.kktMatrix A xStar yStar μStar lamStar = nxK4.submatrix e4 e4 := by
    have hLyy : Optimization.hessianMatrix (fun y' ↦ P.lagrangian xStar y' μStar lamStar) yStar =
        Matrix.diagonal ![-1, -1] := by
      ext i j; rw [Optimization.hessianMatrix_apply, hLy_fderiv2]
      fin_cases i <;> fin_cases j <;> simp
    have hJh : ∀ (i : Fin 1) (j : Fin 2), ConstrainedMinimax.jacobianMatrix
        (fun y' (i : Fin 1) ↦ P.lowerEq i xStar y') yStar i j = if j = 1 then 1 else 0 :=
      fun _ j ↦ by
        rw [ConstrainedMinimax.jacobianMatrix_apply,
          show (fun z : E2 ↦ P.lowerEq _ xStar z) = fun z ↦ z 1 from rfl, fderiv_coord_euclid]
        fin_cases j <;> simp
    have hJg : ∀ (i : A) (j : Fin 2), (-ConstrainedMinimax.jacobianMatrix
        (fun y' (k : A) ↦ P.lowerIneq k.1 xStar y') yStar) i j = if j = 0 then -1 else 0 :=
      fun i j ↦ by
        rw [Matrix.neg_apply, ConstrainedMinimax.jacobianMatrix_apply,
          show (fun z : E2 ↦ P.lowerIneq i.1 xStar z) = fun z ↦ xStar 0 + z 0 from rfl,
          ((hasFDerivAt_const (xStar 0) yStar).fun_add
            (hasFDerivAt_coord_euclid (k := 2) 0 yStar)).fderiv]
        fin_cases j <;> simp
    ext a b; rw [P.kktMatrix_def]
    rcases a with i | (i | i) <;> rcases b with j | (j | j)
    · rw [Matrix.fromBlocks_apply₁₁, hLyy]; fin_cases i <;> fin_cases j <;> simp [e4, nxK4]
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, Matrix.fromRows_apply_inl, hJh]
      fin_cases i <;> simp [Fin.eq_zero j, e4, nxK4]
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, Matrix.fromRows_apply_inr, hJg]
      fin_cases i <;> simp [e4, nxK4]
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.fromRows_apply_inl, hJh]
      fin_cases j <;> simp [Fin.eq_zero i, e4, nxK4]
    · rw [Matrix.fromBlocks_apply₂₂]; simp [Fin.eq_zero i, Fin.eq_zero j, e4, nxK4]
    · rw [Matrix.fromBlocks_apply₂₂]; simp [Fin.eq_zero i, e4, nxK4]
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.fromRows_apply_inr, hJg]
      fin_cases j <;> simp [e4, nxK4]
    · rw [Matrix.fromBlocks_apply₂₂]; simp [Fin.eq_zero j, e4, nxK4]
    · rw [Matrix.fromBlocks_apply₂₂]; simp [e4, nxK4]
  have hKinv : (P.kktMatrix A xStar yStar μStar lamStar)⁻¹ = nxKinv4.submatrix e4 e4 := by
    rw [hK_eq]; refine Matrix.inv_eq_right_inv ?_; ext a b; rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv e4 _ (fun k ↦ nxK4 (e4 a) k * nxKinv4 k (e4 b)) fun _ ↦ rfl]
    have hmul : nxK4 * nxKinv4 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, nxK4, nxKinv4]
    simpa [Matrix.mul_apply, Matrix.one_apply, e4.apply_eq_iff_eq] using
      congr_fun (congr_fun hmul (e4 a)) (e4 b)
  have hcrossH : P.crossHessian xStar yStar μStar lamStar = Matrix.of ![![1, 2], ![0, 0]] := by
    ext i j; rw [P.crossHessian_apply]
    fin_cases j <;> dsimp
    · rw [show (fun x' : E2 ↦ fderiv ℝ (fun y' ↦ P.obj x' y' + ∑ i, μStar i * P.lowerEq i x' y' -
            ∑ j, lamStar j * P.lowerIneq j x' y') yStar (EuclideanSpace.single 0 1)) =
          fun x' ↦ x' 0 from funext fun x' ↦ by
        rw [show (fun y' ↦ P.obj x' y' + ∑ i, μStar i * P.lowerEq i x' y' -
            ∑ j, lamStar j * P.lowerIneq j x' y') = fun y' ↦ P.lagrangian x' y' μStar lamStar from
          funext fun y' ↦ (P.lagrangian_apply x' y' μStar lamStar).symm, hLy_fderiv]
        simp [yStar, μStar, lamStar, EuclideanSpace.single], fderiv_coord_euclid]
      fin_cases i <;> simp [EuclideanSpace.single]
    · rw [show (fun x' : E2 ↦ fderiv ℝ (fun y' ↦ P.obj x' y' + ∑ i, μStar i * P.lowerEq i x' y' -
            ∑ j, lamStar j * P.lowerIneq j x' y') yStar (EuclideanSpace.single 1 1)) =
          fun x' ↦ 2 * x' 0 from funext fun x' ↦ by
        rw [show (fun y' ↦ P.obj x' y' + ∑ i, μStar i * P.lowerEq i x' y' -
            ∑ j, lamStar j * P.lowerIneq j x' y') = fun y' ↦ P.lagrangian x' y' μStar lamStar from
          funext fun y' ↦ (P.lagrangian_apply x' y' μStar lamStar).symm, hLy_fderiv]
        simp [yStar, μStar, lamStar, EuclideanSpace.single],
        show (fun x' : E2 ↦ 2 * x'.ofLp 0) = ((2 : ℝ) • fun y : E2 ↦ y.ofLp 0) from rfl,
        ((hasFDerivAt_coord_euclid (k := 2) 0 xStar).const_smul (2 : ℝ)).fderiv]
      fin_cases i <;> simp [EuclideanSpace.single]
  have hg_x : ∀ (i : A), fderiv ℝ (fun x' : E2 ↦ P.lowerIneq i.1 x' yStar) xStar = proj 0 :=
    fun i ↦ by
      rw [show (fun x' : E2 ↦ P.lowerIneq i.1 x' yStar) = fun x' ↦ x' 0 + yStar 0 from rfl]
      simpa using ((hasFDerivAt_coord_euclid (k := 2) 0 xStar).fun_add
        (hasFDerivAt_const (yStar 0) xStar)).fderiv
  have hh_x : ∀ (i : Fin 1), fderiv ℝ (fun x' : E2 ↦ P.lowerEq i x' yStar) xStar = 0 :=
    fun _ ↦ (hasFDerivAt_const (yStar 1) xStar).fderiv
  have hN_eq : P.crossBlock A xStar yStar μStar lamStar = nxN4.submatrix e4 id := by
    ext a j; rw [P.crossBlock_def]; rcases a with i | (i | i)
    · rw [Matrix.fromRows_apply_inl, Matrix.transpose_apply, hcrossH]
      fin_cases i <;> fin_cases j <;> simp [e4, nxN4]
    · rw [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl,
        ConstrainedMinimax.jacobianMatrix_apply, hh_x]
      fin_cases j <;> simp [Fin.eq_zero i, e4, nxN4]
    · rw [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inr, Matrix.neg_apply,
        ConstrainedMinimax.jacobianMatrix_apply, hg_x]
      fin_cases j <;> simp [e4, nxN4]
  have hNL_eq : P.crossBlockLiteral A xStar yStar μStar lamStar = nxNL4.submatrix e4 id := by
    ext a j; rw [P.crossBlockLiteral_def]; rcases a with i | (i | i)
    · rw [Matrix.fromRows_apply_inl, hcrossH]; fin_cases i <;> fin_cases j <;> simp [e4, nxNL4]
    · rw [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl,
        ConstrainedMinimax.jacobianMatrix_apply, hh_x]
      fin_cases j <;> simp [Fin.eq_zero i, e4, nxNL4]
    · rw [Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inr,
        ConstrainedMinimax.jacobianMatrix_apply, hg_x]
      fin_cases j <;> simp [e4, nxNL4]
  have hLxx : Optimization.hessianMatrix (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar =
      Matrix.of ![![4, 0], ![0, 0]] :=
    hessianMatrix_linear2_euclid _ 4 0 0 0 (fun x' ↦ by
      rw [hLx_fderiv]; ext v; simp [yStar, lamStar]) xStar
  have hH0 : ∀ j : Fin 1, Optimization.hessianMatrix (P.upperEq j) xStar = 0 := fun _ ↦
    hessianMatrix_linear_euclid _ (proj 1) (fun x ↦ fderiv_coord_euclid 1 x) xStar
  have hG0 : ∀ i : Fin 1, Optimization.hessianMatrix (P.upperIneq i) xStar = 0 := fun _ ↦
    hessianMatrix_linear_euclid _ 0 (fun x ↦ (hasFDerivAt_const (-1 : ℝ) x).fderiv) xStar
  have hschur_of (M : Matrix (Fin 4) (Fin 2) ℝ) {B : Matrix (Fin 2 ⊕ (Fin 1 ⊕ A)) (Fin 2) ℝ}
      (hB : B = M.submatrix e4 id) :
      Optimization.hessianMatrix (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar +
        (∑ j : Fin 1, uStar j • Optimization.hessianMatrix (P.upperEq j) xStar) +
        (∑ i : Fin 1, vStar i • Optimization.hessianMatrix (P.upperIneq i) xStar) -
        Bᵀ * (P.kktMatrix A xStar yStar μStar lamStar)⁻¹ * B =
      Matrix.of ![![4, 0], ![0, 0]] - Mᵀ * nxKinv4 * M := by
    have hprod : (M.submatrix e4 id)ᵀ * (nxKinv4.submatrix e4 e4) * (M.submatrix e4 id) =
        Mᵀ * nxKinv4 * M := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      rw [Fintype.sum_equiv e4 _ (fun x ↦ (∑ k, M (e4 k) i * nxKinv4 (e4 k) x) * M x j)
        fun _ ↦ rfl]
      exact Finset.sum_congr rfl fun x _ ↦
        congrArg (· * M x j) (Fintype.sum_equiv e4 _ (fun k ↦ M k i * nxKinv4 k x) fun _ ↦ rfl)
    rw [hLxx, hKinv, hB, hprod]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, hH0,
      hG0, uStar, vStar, Pi.zero_apply, zero_smul, add_zero]
  have hschur : P.schurReducedHessian A xStar uStar vStar yStar μStar lamStar =
      Matrix.of ![![1, 0], ![0, 0]] := by
    rw [P.schurReducedHessian_def, hschur_of nxN4 hN_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, nxN4, nxKinv4]
    norm_num
  have hschur_lit : (Optimization.hessianMatrix
      (fun x' ↦ P.lagrangian x' yStar μStar lamStar) xStar +
        (∑ j : Fin 1, uStar j • Optimization.hessianMatrix (P.upperEq j) xStar) +
        (∑ i : Fin 1, vStar i • Optimization.hessianMatrix (P.upperIneq i) xStar) -
        (P.crossBlockLiteral A xStar yStar μStar lamStar)ᵀ *
          (P.kktMatrix A xStar yStar μStar lamStar)⁻¹ *
          (P.crossBlockLiteral A xStar yStar μStar lamStar)) =
      Matrix.of ![![5, 2], ![2, 0]] := by
    rw [hschur_of nxNL4 hNL_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, nxNL4, nxKinv4]
    norm_num
  have hup_juc : P.HasUpperJUC xStar uStar vStar yStar μStar lamStar := by
    rw [P.hasUpperJUC_iff]; refine ⟨?_, ?_, ?_, hlow_juc, fun d hd hne ↦ ?_⟩
    · refine ⟨⟨fun _ ↦ by simp [P, nxProblem, xStar], fun _ ↦ by simp [P, nxProblem]⟩,
        fun _ ↦ le_rfl, fun _ ↦ by simp [vStar],
        by rw [hLx_fderiv]; simp [xStar, yStar, lamStar, uStar, vStar]⟩
    · rw [P.hasUpperLICQ_iff, show (fun j : Fin 1 ↦ fderiv ℝ (P.upperEq j) xStar) =
          fun _ ↦ proj 1 from funext fun _ ↦ fderiv_coord_euclid 1 xStar]
      exact linIndep_fin1_empty (proj_euclid_ne_zero 1) (by ext i; simp [P, nxProblem]) _
    · rw [P.hasUpperStrictCompl_iff]; intro i hi; simp [P, nxProblem] at hi
    · rw [P.mem_upperCriticalCone_iff] at hd
      have hd1 : d 1 = 0 := by simpa [P, nxProblem, fderiv_coord_euclid] using hd.1 0
      have hd0 : d 0 ≠ 0 := fun h0 ↦ hne (by ext i; fin_cases i <;> [exact h0; exact hd1])
      change 0 < d.ofLp ⬝ᵥ
        (P.schurReducedHessian A xStar uStar vStar yStar μStar lamStar *ᵥ d.ofLp)
      rw [hschur]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [sq_pos_of_ne_zero hd0]
  have hφ_hess : Optimization.hessianMatrix (fun x ↦ P.obj x (yFun x)) xStar =
      Matrix.of ![![1, 0], ![0, 0]] := by
    rw [show (fun x ↦ P.obj x (yFun x)) = fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + 0 * (x 1) ^ 2 +
        0 * x 0 + 0 * x 1 + 0 from funext fun x ↦ by simp [P, nxProblem, yFun]; ring]
    exact hessianMatrix_linear2_euclid _ 1 0 0 0
      (fun x ↦ by rw [fderiv_quad2_euclid]; ext v; simp) xStar
  refine ⟨P, xStar, uStar, vStar, yStar, μStar, lamStar, hobj_cd,
    fun _ ↦ (proj (k := 2) 1).contDiff, fun _ ↦ contDiff_const,
    fun _ ↦ contDiff_proj_snd_euclid 1,
    fun _ ↦ (contDiff_proj_fst_euclid (k := 2) (l := 2) (n := (⊤ : ℕ∞)) 0).add
      (contDiff_proj_snd_euclid 0), hminimax, hlow_juc,
    hup_juc, yFun, μFun, lamFun, hy_at0, funext fun _ ↦ by simp [μFun, μStar, xStar],
    funext fun _ ↦ by simp [lamFun, lamStar, xStar], hlow_ball, hφ_hess.trans hschur.symm, ?_,
    by rw [hφ_hess, hschur_lit]; norm_num, by rw [hφ_hess, hschur_lit]; norm_num, ?_⟩
  · intro heq; have := congr_fun (congr_fun heq 0) 0
    rw [hφ_hess, hschur_lit] at this; norm_num at this
  · intro heq; have := congr_fun (congr_fun heq (Sum.inl 1)) 0
    rw [hN_eq, hNL_eq] at this; simp [e4, nxN4, nxNL4] at this

end Papers.arxiv_2111_05680

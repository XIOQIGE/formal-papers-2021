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

public import Papers.arxiv_2111_05680.UpperDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Formalization Notes Counterexamples: Lower Critical Cone and Implicit Trajectory

Formalizes concrete Euclidean counterexamples (with positive dimensions `n, m, n₁, n₂, m₁, m₂ ≥ 1`
satisfying all standing assumptions of Dai and Zhang, 2021, `arXiv:2111.05680v1`) for:

1. `\label{def:Jac}` (L167, L173): `erratum_defJac_literal` — literal lower critical cone sign
   and inclusion of `0`.
2. `\label{lem:imp}` (L183): `erratum_lemImp_not_C2` — under `$C^2$` data, the lower KKT
   trajectory is `$C^1$` but need not be twice differentiable (`$C^2$` holds under `$C^3$`).
Shared Euclidean calculus helpers include `abs_coord_le_norm_euclid`.
-/

public section

open Filter Set Matrix
open scoped BigOperators Topology

namespace Papers.arxiv_2111_05680

/-! ### 1. Shared Euclidean Calculus Helpers -/

private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable abbrev proj {k : ℕ} (i : Fin k) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin k)) := EuclideanSpace.proj (𝕜 := ℝ) i

/-- Fréchet derivative of the `i`-th coordinate projection on `EuclideanSpace ℝ (Fin k)`. -/
theorem hasFDerivAt_coord_euclid {k : ℕ} (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- `fderiv` of the `i`-th coordinate projection on `EuclideanSpace ℝ (Fin k)`. -/
theorem fderiv_coord_euclid {k : ℕ} (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin k) ↦ y i) x = EuclideanSpace.proj (𝕜 := ℝ) i :=
  (hasFDerivAt_coord_euclid i x).fderiv

/-- Fréchet derivative of `(y i)^2` on `EuclideanSpace ℝ (Fin k)`. -/
theorem hasFDerivAt_coord_sq_euclid {k : ℕ} (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) ↦ (y i) ^ 2)
      ((2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  simpa [pow_one, mul_comm] using (hasFDerivAt_coord_euclid i x).pow 2

/-- Fréchet derivative of a separable quadratic function on `EuclideanSpace ℝ (Fin 2)`. -/
theorem fderiv_quad2_euclid (a0 a1 b0 b1 c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        a0 * (z 0) ^ 2 + a1 * (z 1) ^ 2 + b0 * z 0 + b1 * z 1 + c) x =
      (2 * a0 * x 0 + b0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * a1 * x 1 + b1) • EuclideanSpace.proj (𝕜 := ℝ) 1 := by
  have hd := (((((hasFDerivAt_coord_sq_euclid 0 x).const_mul a0).fun_add
    ((hasFDerivAt_coord_sq_euclid 1 x).const_mul a1)).fun_add
    ((hasFDerivAt_coord_euclid 0 x).const_mul b0)).fun_add
    ((hasFDerivAt_coord_euclid 1 x).const_mul b1)).fun_add (hasFDerivAt_const c x)
  rw [hd.fderiv]; ext v; simp; ring

/-- Second derivative of an affine `StrongDual`-valued map on `EuclideanSpace ℝ (Fin 2)`. -/
theorem fderiv2_linear2_euclid (a0 a1 b0 b1 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (a0 * z 0 + b0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (a1 * z 1 + b1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x =
      (a0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (a1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
  have h0 := (((hasFDerivAt_coord_euclid (k := 2) 0 x).const_mul a0).fun_add
    (hasFDerivAt_const b0 x)).smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have h1 := (((hasFDerivAt_coord_euclid (k := 2) 1 x).const_mul a1).fun_add
    (hasFDerivAt_const b1 x)).smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  exact (h0.fun_add h1).fderiv.trans (by ext u v; simp)

/-- Diagonal Hessian matrix on `EuclideanSpace ℝ (Fin 2)` from linear gradient formula. -/
theorem hessianMatrix_linear2_euclid (f : EuclideanSpace ℝ (Fin 2) → ℝ) (a0 a1 b0 b1 : ℝ)
    (hf : ∀ x, fderiv ℝ f x = (a0 * x 0 + b0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
      (a1 * x 1 + b1) • EuclideanSpace.proj (𝕜 := ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMatrix f x = Matrix.of ![![a0, 0], ![0, a1]] := by
  have h2 : fderiv ℝ (fderiv ℝ f) x =
      (a0 • EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
        (a1 • EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) := by
    rw [show fderiv ℝ f = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (a0 * z 0 + b0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (a1 * z 1 + b1) • EuclideanSpace.proj (𝕜 := ℝ) 1 from funext hf]
    exact fderiv2_linear2_euclid a0 a1 b0 b1 x
  refine Matrix.ext fun i j ↦ ?_
  rw [Optimization.hessianMatrix_apply, h2]
  fin_cases i <;> fin_cases j <;> simp

/-- Vanishing Hessian matrix for an affine map on `EuclideanSpace ℝ (Fin k)`. -/
theorem hessianMatrix_linear_euclid {k : ℕ} (f : EuclideanSpace ℝ (Fin k) → ℝ)
    (L : StrongDual ℝ (EuclideanSpace ℝ (Fin k)))
    (hf : ∀ x, fderiv ℝ f x = L) (x : EuclideanSpace ℝ (Fin k)) :
    Optimization.hessianMatrix f x = 0 := by
  ext a b
  rw [Optimization.hessianMatrix_apply, show fderiv ℝ f = fun _ ↦ L from funext hf]
  simp

/-- Coordinate norm bound `|x i| ≤ ‖x‖` in `EuclideanSpace ℝ (Fin k)`. -/
theorem abs_coord_le_norm_euclid {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Smoothness of the first-factor coordinate map on `E_k × E_l`. -/
theorem contDiff_proj_fst_euclid {k l : ℕ} (i : Fin k) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) ↦ p.1 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst

/-- Smoothness of the second-factor coordinate map on `E_k × E_l`. -/
theorem contDiff_proj_snd_euclid {k l : ℕ} (i : Fin l) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) ↦ p.2 i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd

/-- Nonvanishing of standard coordinate projections on `EuclideanSpace ℝ (Fin k)`. -/
theorem proj_euclid_ne_zero {k : ℕ} (i : Fin k) :
    (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (EuclideanSpace ℝ (Fin k))) ≠ 0 := fun h ↦ by
  have := congr_arg (fun L : StrongDual ℝ _ ↦ L (EuclideanSpace.single i 1)) h
  simp [EuclideanSpace.single] at this

/-- Linear independence for one equality constraint and empty active inequality set. -/
theorem linIndep_fin1_empty {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : StrongDual ℝ E} (hL : L ≠ 0) {S : Set α} (hS : S = ∅)
    (g : {a : α // a ∈ S} → StrongDual ℝ E) :
    LinearIndependent ℝ (Sum.elim (fun _ : Fin 1 ↦ L) g) := by
  subst hS; rw [linearIndependent_iff']; intro s c hc x hx
  rcases x with i | ⟨_, ha⟩
  · rw [Fin.eq_zero i] at hx ⊢
    have hsum : ∑ y ∈ s, c y • Sum.elim (fun _ : Fin 1 ↦ L) g y = c (Sum.inl 0) • L :=
      Finset.sum_eq_single (Sum.inl 0) (fun y _ hy ↦ by
        cases y with
        | inl j => exact absurd (congrArg Sum.inl (Fin.eq_zero j)) hy
        | inr z => exact absurd z.2 id) (fun h ↦ absurd hx h)
    exact (smul_eq_zero.1 (hsum.symm.trans hc)).resolve_right hL
  · exact absurd ha id

/-- Linear independence for one equality projection and one distinct inequality projection. -/
theorem linIndep_fin1_pair {k : ℕ} {a b : Fin k} (hab : a ≠ b) {A : Set (Fin 1)}
    (g : {j : Fin 1 // j ∈ A} → StrongDual ℝ (EuclideanSpace ℝ (Fin k)))
    (hg : ∀ j, g j = EuclideanSpace.proj (𝕜 := ℝ) b) :
    LinearIndependent ℝ (Sum.elim (fun _ : Fin 1 ↦ EuclideanSpace.proj (𝕜 := ℝ) a) g) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hval (v : EuclideanSpace ℝ (Fin k)) := congr_arg (fun L : StrongDual ℝ _ ↦ L v) hc
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, hg,
    add_apply, zero_apply] at hval
  have ha0 : c (.inl 0) = 0 := by
    simpa [EuclideanSpace.single, hab.symm] using hval (EuclideanSpace.single a 1)
  rintro (i | ⟨j, hj⟩)
  · rwa [Fin.eq_zero i]
  · have hb := hval (EuclideanSpace.single b 1)
    simp only [ha0, zero_smul, zero_apply, zero_add, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply] at hb
    simp only [EuclideanSpace.single] at hb
    rw [Finset.sum_eq_single ⟨j, hj⟩ (fun s _ hs ↦ absurd (Subtype.ext (Fin.ext (by
      simp [Fin.eq_zero s.1, Fin.eq_zero j]))) hs) (fun h ↦ absurd (Finset.mem_univ _) h)] at hb
    simpa using hb

/-- Positive definiteness of a positive `2 × 2` diagonal matrix on `EuclideanSpace ℝ (Fin 2)`. -/
theorem pos_diag2_euclid {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0) :
    0 < d.ofLp ⬝ᵥ (Matrix.of ![![a, 0], ![0, b]] *ᵥ d.ofLp) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h0 : d 0 = 0
  · have h1 : d 1 ≠ 0 := fun h1 ↦ hd (by ext i; fin_cases i <;> [exact h0; exact h1])
    rw [h0]; nlinarith [mul_pos hb (sq_pos_of_ne_zero h1)]
  · nlinarith [mul_pos ha (sq_pos_of_ne_zero h0), mul_nonneg hb.le (sq_nonneg (d 1))]

/-! ### 2. Erratum 1: Literal Lower Critical Cone (`\label{def:Jac}` L167, L173) -/

/-- Counterexample to `\label{def:Jac}` (L167, L173): on a `C^∞` constrained minimax problem
with positive dimensions `(n, m, n₁, n₂, m₁, m₂) = (2, 3, 1, 1, 1, 1)` satisfying
`IsLocalMinimax`, `HasLowerJUC`, and `HasUpperJUC`, `(a)` `0 ∈ lowerCriticalConeLiteral` violates
strict negativity of the lower Lagrangian Hessian, and `(b)` a nonzero direction
`d ∈ lowerCriticalConeLiteral` also has zero lower Lagrangian curvature (so
`lowerCriticalConeLiteral ≠ lowerCriticalCone`). -/
theorem erratum_defJac_literal :
    ∃ (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))
        (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2)) (uStar vStar : Fin 1 → ℝ)
      (yStar : EuclideanSpace ℝ (Fin 3)) (μStar lamStar : Fin 1 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦ P.obj p.1 p.2) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (P.upperEq j)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (P.upperIneq i)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦ P.lowerEq i p.1 p.2)) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3) ↦ P.lowerIneq j p.1 p.2)) ∧
      P.IsLocalMinimax xStar yStar ∧
      P.HasLowerJUC xStar yStar μStar lamStar ∧
      P.HasUpperJUC xStar uStar vStar yStar μStar lamStar ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ P.lowerCriticalConeLiteral xStar yStar ∧
      ¬ (fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian xStar z μStar lamStar) y')
          yStar 0 0 < 0) ∧
      P.lowerCriticalConeLiteral xStar yStar ≠ P.lowerCriticalCone xStar yStar ∧
      ∃ d ∈ P.lowerCriticalConeLiteral xStar yStar, d ≠ 0 ∧
        ¬ (fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian xStar z μStar lamStar) y')
            yStar d d < 0) := by
  let P : ConstrainedMinimax E2 E3 (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    ⟨fun x y ↦ (x 0) ^ 2 + (x 1) ^ 2 + y 0 - (y 1) ^ 2,
      fun _ x ↦ x 0, fun _ x ↦ x 1 - 1, fun _ _ y ↦ y 2, fun _ _ y ↦ y 0⟩
  let xStar : E2 := 0; let yStar : E3 := 0; let uStar : Fin 1 → ℝ := 0
  let vStar : Fin 1 → ℝ := 0; let μStar : Fin 1 → ℝ := 0; let lamStar : Fin 1 → ℝ := fun _ ↦ 1
  have hminimax : P.IsLocalMinimax xStar yStar := by
    rw [P.isLocalMinimax_iff]
    refine ⟨by simp [P, xStar], by simp [P, yStar], 1, zero_lt_one, fun _ ↦ 0,
      fun _ _ ↦ le_rfl, tendsto_const_nhds, fun _ _ y ⟨hyS, _⟩ ↦ ?_, fun _ _ x _ ↦
        ⟨0, ⟨by simp [P], Metric.mem_closedBall_self le_rfl⟩,
          by simp only [P, xStar, yStar, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero, sub_zero]; positivity⟩⟩
    have hy0 : y 0 ≤ 0 := (P.mem_lowerSet_iff.1 hyS).2 0
    simp only [P, xStar, yStar, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, sub_zero]; nlinarith [sq_nonneg (y 1)]
  have hLy_fd : ∀ x y, fderiv ℝ (fun y' ↦ P.lagrangian x y' μStar lamStar) y =
      (-2 * y 1) • proj 1 := fun x y ↦ by
    rw [show (fun y' ↦ P.lagrangian x y' μStar lamStar) =
        fun y' ↦ (x 0) ^ 2 + (x 1) ^ 2 - (y' 1) ^ 2 from
      funext fun y' ↦ by rw [P.lagrangian_apply]; simp [P, μStar, lamStar]; ring]
    simpa [neg_smul, neg_mul] using
      ((hasFDerivAt_const ((x 0) ^ 2 + (x 1) ^ 2) y).fun_sub
        (hasFDerivAt_coord_sq_euclid 1 y)).fderiv
  have hLy_fd2 : ∀ x y,
      fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μStar lamStar) y') y =
        ((-2 : ℝ) • proj 1).smulRight (proj 1) := fun x y ↦ by
    rw [show (fun y' : E3 ↦ fderiv ℝ (fun z ↦ P.lagrangian x z μStar lamStar) y') =
      fun y' ↦ (-2 * y' 1) • proj 1 from funext (hLy_fd x)]
    exact (((hasFDerivAt_coord_euclid (k := 3) 1 y).const_mul (-2 : ℝ)).smul_const
      (proj 1)).fderiv
  have hobj_y : fderiv ℝ (P.obj xStar) yStar = proj 0 := by
    rw [show P.obj xStar = fun y ↦ y 0 - (y 1) ^ 2 by ext y; simp [P, xStar]]
    simpa [yStar] using
      ((hasFDerivAt_coord_euclid 0 yStar).fun_sub (hasFDerivAt_coord_sq_euclid 1 yStar)).fderiv
  have hlow_juc : P.HasLowerJUC xStar yStar μStar lamStar := by
    refine ⟨⟨⟨fun _ ↦ by simp [P, yStar], fun _ ↦ by simp [P, yStar]⟩, fun _ ↦ zero_le_one,
        fun _ ↦ by simp [P, yStar], by rw [hLy_fd]; simp [yStar]⟩, ?_, ?_, ?_⟩
    · rw [P.hasLowerLICQ_iff, show (fun i : Fin 1 ↦ fderiv ℝ (P.lowerEq i xStar) yStar) =
          fun _ ↦ proj 2 from funext fun _ ↦ fderiv_coord_euclid 2 yStar]
      exact linIndep_fin1_pair (by decide : (2 : Fin 3) ≠ 0) _
        fun _ ↦ fderiv_coord_euclid 0 yStar
    · rw [P.hasLowerStrictCompl_iff]; intro _; simp [P, yStar, lamStar]
    · rw [P.hasLowerSSOSC_iff]; intro d hd hne; rw [P.mem_lowerCriticalCone_iff] at hd
      have hd2 : d 2 = 0 := by simpa [P, fderiv_coord_euclid] using hd.1 0
      have hd0 : d 0 = 0 := le_antisymm
        (by simpa [P, fderiv_coord_euclid] using hd.2.1 0 (by simp [P, yStar]))
        (by simpa [hobj_y] using hd.2.2)
      have hd1 : d 1 ≠ 0 :=
        fun h1 ↦ hne (by ext i; fin_cases i <;> [exact hd0; exact h1; exact hd2])
      rw [hLy_fd2]; simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        PiLp.proj_apply]; nlinarith [sq_pos_of_ne_zero hd1]
  have hLx_fd : ∀ y μ lam x, fderiv ℝ (fun x' ↦ P.lagrangian x' y μ lam) x =
      (2 * x 0 + 0) • proj 0 + (2 * x 1 + 0) • proj 1 := fun y μ lam x ↦ by
    rw [show (fun x' ↦ P.lagrangian x' y μ lam) = fun x' ↦ 1 * (x' 0) ^ 2 + 1 * (x' 1) ^ 2 +
        0 * x' 0 + 0 * x' 1 + (y 0 - (y 1) ^ 2 + μ 0 * y 2 - lam 0 * y 0) from
      funext fun x' ↦ by rw [P.lagrangian_apply]; simp [P]; ring,
      fderiv_quad2_euclid 1 1 0 0 (y 0 - (y 1) ^ 2 + μ 0 * y 2 - lam 0 * y 0) x]
    ext v; simp
  have hcross0 : P.crossBlock (P.lowerActiveFinset xStar yStar) xStar yStar μStar lamStar = 0 := by
    rw [P.crossBlock_def]; ext a b; rcases a with i | (i | j)
    · rw [Matrix.fromRows_apply_inl, Matrix.transpose_apply, P.crossHessian_apply]
      simp_rw [hLy_fd]; simp [yStar]
    · simp [ConstrainedMinimax.jacobianMatrix_apply, P]
    · simp [ConstrainedMinimax.jacobianMatrix_apply, P]
  have hschur : P.schurReducedHessian (P.lowerActiveFinset xStar yStar)
      xStar uStar vStar yStar μStar lamStar = Matrix.of ![![2, 0], ![0, 2]] := by
    rw [P.schurReducedHessian_def, hcross0]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, uStar, vStar, Pi.zero_apply,
      zero_smul, add_zero]
    exact hessianMatrix_linear2_euclid _ 2 2 0 0 (hLx_fd yStar μStar lamStar) xStar
  have hup_juc : P.HasUpperJUC xStar uStar vStar yStar μStar lamStar := by
    rw [P.hasUpperJUC_iff]; refine ⟨?_, ?_, ?_, hlow_juc, fun d _ hd ↦ ?_⟩
    · refine ⟨⟨fun _ ↦ by simp [P, xStar], fun _ ↦ by simp [P, xStar]⟩, fun _ ↦ le_rfl,
        fun _ ↦ by simp [vStar], by rw [hLx_fd]; simp [xStar, uStar, vStar]⟩
    · rw [P.hasUpperLICQ_iff, show (fun j : Fin 1 ↦ fderiv ℝ (P.upperEq j) xStar) =
          fun _ ↦ proj 0 from funext fun _ ↦ fderiv_coord_euclid 0 xStar]
      exact linIndep_fin1_empty (proj_euclid_ne_zero 0) (by ext i; simp [P, xStar]) _
    · rw [P.hasUpperStrictCompl_iff]; intro i hi; simp [P, xStar] at hi
    · rw [hschur]; exact pos_diag2_euclid two_pos two_pos hd
  let d : E3 := WithLp.toLp 2 ![-1, 0, 0]
  have hd_lit : d ∈ P.lowerCriticalConeLiteral xStar yStar := by
    rw [P.mem_lowerCriticalConeLiteral_iff]
    exact ⟨fun _ ↦ by simp [P, fderiv_coord_euclid, d],
      fun _ _ ↦ by simp [P, fderiv_coord_euclid, d], by rw [hobj_y]; simp [d]⟩
  have hd_not : d ∉ P.lowerCriticalCone xStar yStar := by
    rw [P.mem_lowerCriticalCone_iff, hobj_y]; simp [d]
  have hd_ne : d ≠ 0 := fun h ↦ by
    have : (-1 : ℝ) = 0 := congr_arg (fun v : E3 ↦ v 0) h; norm_num at this
  exact ⟨P, xStar, uStar, vStar, yStar, μStar, lamStar,
    ((((contDiff_proj_fst_euclid 0).pow 2).add ((contDiff_proj_fst_euclid 1).pow 2)).add
      (contDiff_proj_snd_euclid 0)).sub ((contDiff_proj_snd_euclid 1).pow 2),
    fun _ ↦ (proj 0).contDiff, fun _ ↦ (proj 1).contDiff.sub contDiff_const,
    fun _ ↦ contDiff_proj_snd_euclid 2, fun _ ↦ contDiff_proj_snd_euclid 0,
    hminimax, hlow_juc, hup_juc, by rw [P.mem_lowerCriticalConeLiteral_iff]; simp, by simp,
    fun heq ↦ hd_not (heq ▸ hd_lit), d, hd_lit, hd_ne, by rw [hLy_fd2]; simp [d]⟩

/-! ### 3. Erratum 2: Regularity of Lower KKT Solution Trajectory (`\label{lem:imp}` L183) -/

private noncomputable def phi2 (t : ℝ) : ℝ := t * |t| / 2
private noncomputable def phi3 (t : ℝ) : ℝ := t ^ 2 * |t| / 6

private lemma hasDerivAt_phi2 (t : ℝ) : HasDerivAt phi2 |t| t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact ((HasDerivAt.neg (HasDerivAt.div_const (hasDerivAt_pow 2 t) 2)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by
        simp [phi2, abs_of_neg hs]; ring)).congr_deriv (by simp [abs_of_neg ht])
  · have hsl : (fun s : ℝ ↦ |s| / 2) =ᶠ[𝓝[≠] 0] slope phi2 0 :=
      eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) ↦ by simp [slope, phi2]; field_simp
    simpa using hasDerivAt_iff_tendsto_slope.2 ((((continuousAt_id (x := (0 : ℝ))).abs.div_const
      2).tendsto.mono_left nhdsWithin_le_nhds).congr' (by simpa using hsl))
  · exact ((HasDerivAt.div_const (hasDerivAt_pow 2 t) 2).congr_of_eventuallyEq (eventually_of_mem
      (Ioi_mem_nhds ht) fun s hs ↦ by simp [phi2, abs_of_pos hs]; ring)).congr_deriv
      (by simp [abs_of_pos ht])

private lemma hasDerivAt_phi3 (t : ℝ) : HasDerivAt phi3 (phi2 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact ((HasDerivAt.neg (HasDerivAt.div_const (hasDerivAt_pow 3 t) 6)).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by
        simp [phi3, abs_of_neg hs]; ring)).congr_deriv (by simp [phi2, abs_of_neg ht]; ring)
  · have hsl : (fun s : ℝ ↦ s * |s| / 6) =ᶠ[𝓝[≠] 0] slope phi3 0 :=
      eventually_nhdsWithin_of_forall fun s (hs : s ≠ 0) ↦ by simp [slope, phi3]; field_simp
    simpa [phi2] using hasDerivAt_iff_tendsto_slope.2 (((((continuousAt_id (x := (0 : ℝ))).mul
      continuousAt_id.abs).div_const 6).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (by simpa using hsl))
  · exact ((HasDerivAt.div_const (hasDerivAt_pow 3 t) 6).congr_of_eventuallyEq (eventually_of_mem
      (Ioi_mem_nhds ht) fun s hs ↦ by simp [phi3, abs_of_pos hs]; ring)).congr_deriv
      (by simp [phi2, abs_of_pos ht]; ring)

private lemma contDiff_phi3 : ContDiff ℝ 2 phi3 := by
  have h1 : ContDiff ℝ 1 phi2 := contDiff_one_iff_deriv.2
    ⟨fun t ↦ (hasDerivAt_phi2 t).differentiableAt, by
      rw [show deriv phi2 = abs from funext fun t ↦ (hasDerivAt_phi2 t).deriv]
      exact continuous_abs⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_phi3 t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rwa [show deriv phi3 = phi2 from funext fun t ↦ (hasDerivAt_phi3 t).deriv]

private noncomputable def gInv (s : ℝ) : ℝ :=
  if 0 ≤ s then 1 - Real.sqrt (1 - 2 * s) else Real.sqrt (1 + 2 * s) - 1

private noncomputable def dInv (s : ℝ) : ℝ := (Real.sqrt (1 - 2 * |s|))⁻¹

private lemma hasDerivAt_gInv {s : ℝ} (hs : |s| < 1 / 2) : HasDerivAt gInv (dInv s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · exact (((HasDerivAt.const_add 1 (HasDerivAt.const_mul 2 (hasDerivAt_id s))).sqrt
      (by simp; linarith [(abs_lt.1 hs).1])).sub_const 1).congr_of_eventuallyEq (eventually_of_mem
      (Iio_mem_nhds hs0) fun t ht ↦ by simp [gInv, not_le_of_gt ht]) |>.congr_deriv
      (by simp [dInv, abs_of_neg hs0]; field_simp)
  · have hsl : (fun t : ℝ ↦ 2 / (1 + Real.sqrt (1 - 2 * |t|))) =ᶠ[𝓝[≠] 0] slope gInv 0 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num :
          (0 : ℝ) < 1 / 2)), self_mem_nhdsWithin] with t ht (htne : t ≠ 0)
      have htb : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
      rw [slope, show gInv 0 = 0 by simp [gInv], vsub_eq_sub, sub_zero, smul_eq_mul]
      rcases le_or_gt 0 t with hle | hlt
      · have hsq := Real.sq_sqrt (by linarith [(abs_lt.1 htb).2] : 0 ≤ 1 - 2 * t)
        have hpos : 0 < 1 + Real.sqrt (1 - 2 * t) := by positivity
        rw [show gInv t = 1 - Real.sqrt (1 - 2 * t) by simp [gInv, hle], abs_of_nonneg hle]
        field_simp; nlinarith
      · have hsq := Real.sq_sqrt (by linarith [(abs_lt.1 htb).1] : 0 ≤ 1 + 2 * t)
        have hpos : 0 < 1 + Real.sqrt (1 + 2 * t) := by positivity
        rw [show gInv t = Real.sqrt (1 + 2 * t) - 1 by simp [gInv, not_le_of_gt hlt],
          abs_of_neg hlt, show 1 - 2 * -t = 1 + 2 * t by ring]; field_simp; nlinarith
    have hc : ContinuousAt (fun t : ℝ ↦ 2 / (1 + Real.sqrt (1 - 2 * |t|))) 0 :=
      continuousAt_const.div (continuousAt_const.add
        ((continuousAt_const.sub (continuousAt_const.mul continuous_abs.continuousAt)).sqrt))
        (by norm_num)
    have ht1 : Tendsto (fun t : ℝ ↦ 2 / (1 + Real.sqrt (1 - 2 * |t|))) (𝓝[≠] 0) (𝓝 1) := by
      convert hc.tendsto.mono_left nhdsWithin_le_nhds; norm_num
    simpa [dInv] using hasDerivAt_iff_tendsto_slope.2 (ht1.congr' hsl)
  · exact (((HasDerivAt.const_sub 1 (HasDerivAt.const_mul 2 (hasDerivAt_id s))).sqrt
      (by simp; linarith [(abs_lt.1 hs).2])).const_sub 1).congr_of_eventuallyEq (eventually_of_mem
      (Ioi_mem_nhds hs0) fun t ht ↦ by simp [gInv, ht.le]) |>.congr_deriv
      (by simp [dInv, abs_of_pos hs0]; field_simp)

private lemma not_differentiableAt_dInv_zero : ¬ DifferentiableAt ℝ dInv 0 := by
  intro hd; have hc := hd.hasDerivAt
  have hneg : HasDerivAt dInv (-(deriv dInv 0)) 0 := by
    have h1 := (by simpa using hc : HasDerivAt dInv (deriv dInv 0) (-0)).comp 0 (hasDerivAt_neg 0)
    rw [show dInv ∘ Neg.neg = dInv from funext fun t ↦ by simp [dInv, abs_neg]] at h1
    simpa using h1
  have hc0 : deriv dInv 0 = 0 := by linarith [hc.unique hneg]
  have hsl : Tendsto (slope dInv 0) (𝓝[>] 0) (𝓝 0) := by
    simpa [hc0] using (hasDerivAt_iff_tendsto_slope.1 hc).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ h ↦ ne_of_gt h)
  have hslope : (fun t : ℝ ↦
      2 / (Real.sqrt (1 - 2 * t) * (1 + Real.sqrt (1 - 2 * t)))) =ᶠ[𝓝[>] 0] slope dInv 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ⟨ht0, ht4⟩
    have hr : 0 < 1 - 2 * t := by linarith
    have hs1 : 0 < Real.sqrt (1 - 2 * t) := Real.sqrt_pos.2 hr
    have hs2 : 0 < 1 + Real.sqrt (1 - 2 * t) := by positivity
    have hsq := Real.sq_sqrt hr.le
    simp only [slope, dInv, abs_zero, mul_zero, sub_zero, Real.sqrt_one, inv_one,
      abs_of_pos ht0, vsub_eq_sub, smul_eq_mul]; field_simp; nlinarith
  have hc1 : ContinuousAt (fun t : ℝ ↦
      2 / (Real.sqrt (1 - 2 * t) * (1 + Real.sqrt (1 - 2 * t)))) 0 :=
    continuousAt_const.div ((continuousAt_const.sub (continuousAt_const.mul
      continuousAt_id)).sqrt.mul (continuousAt_const.add (continuousAt_const.sub
        (continuousAt_const.mul continuousAt_id)).sqrt)) (by norm_num)
  have ht1 : Tendsto (fun t : ℝ ↦
      2 / (Real.sqrt (1 - 2 * t) * (1 + Real.sqrt (1 - 2 * t)))) (𝓝[>] 0) (𝓝 1) := by
    convert hc1.tendsto.mono_left nhdsWithin_le_nhds; norm_num
  exact absurd (tendsto_nhds_unique (ht1.congr' hslope) hsl) one_ne_zero

/-- Counterexample to `\label{lem:imp}` (L183): on a `C^2` constrained minimax problem with
positive dimensions `(1, 2, 1, 1, 1, 1)` satisfying `IsLocalMinimax`, `HasLowerJUC`, and
`HasUpperJUC`, any continuous local lower KKT solution trajectory `(y, μ, λ)` starting at
`yStar` is `C^1` at `xStar` with `fderiv ℝ y xStar e₀ = e₀`, yet is not twice differentiable
(and hence not `C^2`) at `xStar`. -/
theorem erratum_lemImp_not_C2 :
    ∃ (P : ConstrainedMinimax (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))
        (Fin 1) (Fin 1) (Fin 1) (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 1)) (uStar vStar : Fin 1 → ℝ)
      (yStar : EuclideanSpace ℝ (Fin 2)) (μStar lamStar : Fin 1 → ℝ),
      ContDiff ℝ 2
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ P.obj p.1 p.2) ∧
      (∀ j, ContDiff ℝ 2 (P.upperEq j)) ∧
      (∀ i, ContDiff ℝ 2 (P.upperIneq i)) ∧
      (∀ i, ContDiff ℝ 2
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ P.lowerEq i p.1 p.2)) ∧
      (∀ j, ContDiff ℝ 2
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦ P.lowerIneq j p.1 p.2)) ∧
      P.IsLocalMinimax xStar yStar ∧
      P.HasLowerJUC xStar yStar μStar lamStar ∧
      P.HasUpperJUC xStar uStar vStar yStar μStar lamStar ∧
      ∀ (y : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
        (μ : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ)
        (lam : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ),
        y xStar = yStar → ContinuousAt y xStar →
        (∀ᶠ x in 𝓝 xStar, P.HasLowerKKT x (y x) (μ x) (lam x)) →
        ContDiffAt ℝ 1 y xStar ∧
          fderiv ℝ y xStar (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 ∧
          ¬ DifferentiableAt ℝ (fderiv ℝ y) xStar ∧
          ¬ ContDiffAt ℝ 2 y xStar := by
  let P : ConstrainedMinimax E1 E2 (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
    ⟨fun x y ↦ -(1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2) + phi3 (y 0) + x 0 * y 0,
      fun _ x ↦ x 0, fun _ _ ↦ -1, fun _ _ y ↦ y 1, fun _ _ _ ↦ -1⟩
  let xStar : E1 := 0; let yStar : E2 := 0; let uStar : Fin 1 → ℝ := 0
  let vStar : Fin 1 → ℝ := 0; let μStar : Fin 1 → ℝ := 0; let lamStar : Fin 1 → ℝ := 0
  have hobj_cd : ContDiff ℝ 2 (fun p : E1 × E2 ↦ P.obj p.1 p.2) :=
    ((contDiff_const.mul (((contDiff_proj_snd_euclid (k := 1) (l := 2) (n := 2) 0).pow 2).add
      ((contDiff_proj_snd_euclid (k := 1) (l := 2) (n := 2) 1).pow 2))).add
      (contDiff_phi3.comp (contDiff_proj_snd_euclid 0))).add
      ((contDiff_proj_fst_euclid 0).mul (contDiff_proj_snd_euclid 0))
  have hminimax : P.IsLocalMinimax xStar yStar := by
    rw [P.isLocalMinimax_iff]
    refine ⟨⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩, ⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩,
      1, zero_lt_one, fun _ ↦ 0, fun _ _ ↦ le_rfl, tendsto_const_nhds, ?_,
      fun _ _ x _ ↦ ⟨0, ⟨⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩,
        Metric.mem_closedBall_self le_rfl⟩, by simp [P, xStar, yStar, phi3]⟩⟩
    intro δ hδ y ⟨hyS, hyb⟩
    have hy1 : y 1 = 0 := (P.mem_lowerSet_iff.1 hyS).1 0
    have hy0b : |y 0| ≤ 1 := (abs_coord_le_norm_euclid y 0).trans
      ((by simpa [yStar] using hyb : ‖y‖ ≤ δ).trans hδ.2)
    simp only [P, xStar, yStar, PiLp.zero_apply, hy1, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, zero_mul, phi3]
    nlinarith [mul_le_of_le_one_right (sq_nonneg (y 0)) hy0b]
  have hLy_fderiv : ∀ x y μ lam, fderiv ℝ (fun y' ↦ P.lagrangian x y' μ lam) y =
      (-y 0 + phi2 (y 0) + x 0) • proj 0 + (-y 1 + μ 0) • proj 1 := fun x y μ lam ↦ by
    have ha := (((hasFDerivAt_coord_sq_euclid 0 y).fun_add
      (hasFDerivAt_coord_sq_euclid 1 y)).const_mul (-(1 / 2 : ℝ))).fun_add
      ((hasDerivAt_phi3 (y 0)).comp_hasFDerivAt y (hasFDerivAt_coord_euclid 0 y))
    have hb := (((hasFDerivAt_coord_euclid 0 y).const_mul (x 0)).fun_add
      ((hasFDerivAt_coord_euclid 1 y).const_mul (μ 0))).fun_add (hasFDerivAt_const (lam 0) y)
    have hd : HasFDerivAt (fun y' ↦ P.lagrangian x y' μ lam)
        ((-y 0 + phi2 (y 0) + x 0) • proj 0 + (-y 1 + μ 0) • proj 1) y := by
      convert ha.fun_add hb using 1
      · ext y'; rw [P.lagrangian_apply]; simp [P]; ring
      · ext v; simp; ring
    exact hd.fderiv
  have hLy_fd2 : fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ P.lagrangian 0 z 0 0) y') 0 =
      ((-1 : ℝ) • proj 0).smulRight (proj 0) + ((-1 : ℝ) • proj 1).smulRight (proj 1) := by
    have hd0 : HasDerivAt (fun t ↦ -t + phi2 t) (-1) 0 := by
      simpa [abs_zero] using (HasDerivAt.neg (hasDerivAt_id (0 : ℝ))).fun_add (hasDerivAt_phi2 0)
    have h0 := (hd0.comp_hasFDerivAt (0 : E2) (hasFDerivAt_coord_euclid (k := 2) 0 0)).smul_const
      (proj (k := 2) 0)
    have h1 := ((hasFDerivAt_coord_euclid (k := 2) 1 (0 : E2)).neg).smul_const (proj (k := 2) 1)
    have hd : HasFDerivAt (fun y' : E2 ↦ fderiv ℝ (fun z ↦ P.lagrangian 0 z 0 0) y')
        (((-1 : ℝ) • proj 0).smulRight (proj 0) + ((-1 : ℝ) • proj 1).smulRight (proj 1)) 0 := by
      convert h0.fun_add h1 using 1
      · ext y'; rw [hLy_fderiv]; simp
      · ext u v; simp
    exact hd.fderiv
  have hlow_juc : P.HasLowerJUC xStar yStar μStar lamStar := by
    refine ⟨⟨⟨fun _ ↦ by simp [P, yStar], fun _ ↦ by norm_num⟩, fun _ ↦ le_rfl,
        fun _ ↦ by simp [lamStar], by rw [hLy_fderiv]; simp [xStar, yStar, μStar, phi2]⟩,
      ?_, ?_, ?_⟩
    · rw [P.hasLowerLICQ_iff, show (fun i : Fin 1 ↦ fderiv ℝ (P.lowerEq i xStar) yStar) =
          fun _ ↦ proj 1 from funext fun _ ↦ fderiv_coord_euclid 1 yStar]
      exact linIndep_fin1_empty (proj_euclid_ne_zero 1) (by ext i; simp [P]) _
    · rw [P.hasLowerStrictCompl_iff]; intro _; simp [P, lamStar]
    · rw [P.hasLowerSSOSC_iff]; intro d hd hne; rw [P.mem_lowerCriticalCone_iff] at hd
      have hd1 : d 1 = 0 := by simpa [P, fderiv_coord_euclid] using hd.1 0
      have hd0 : d 0 ≠ 0 := fun h0 ↦ hne (by ext i; fin_cases i <;> [exact h0; exact hd1])
      rw [hLy_fd2]; simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        smul_eq_mul, PiLp.proj_apply]; nlinarith [sq_pos_of_ne_zero hd0]
  have hup_juc : P.HasUpperJUC xStar uStar vStar yStar μStar lamStar := by
    rw [P.hasUpperJUC_iff]; refine ⟨?_, ?_, ?_, hlow_juc, fun d hd hne ↦ ?_⟩
    · refine ⟨⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩, fun _ ↦ le_rfl, fun _ ↦ by simp [vStar], ?_⟩
      rw [show (fun x' ↦ P.lagrangian x' yStar μStar lamStar) = fun _ ↦ 0 from
          funext fun x' ↦ by rw [P.lagrangian_apply]; simp [P, yStar, μStar, lamStar, phi3],
        (hasFDerivAt_const 0 xStar).fderiv]; simp [uStar, vStar]
    · rw [P.hasUpperLICQ_iff, show (fun j : Fin 1 ↦ fderiv ℝ (P.upperEq j) xStar) =
          fun _ ↦ proj 0 from funext fun _ ↦ fderiv_coord_euclid 0 xStar]
      exact linIndep_fin1_empty (proj_euclid_ne_zero 0) (by ext i; simp [P]) _
    · rw [P.hasUpperStrictCompl_iff]; intro i hi; simp [P] at hi
    · rw [P.mem_upperCriticalCone_iff] at hd
      exact absurd (by ext i; rw [Fin.eq_zero i]; simpa [P, fderiv_coord_euclid] using hd.1 0) hne
  refine ⟨P, xStar, uStar, vStar, yStar, μStar, lamStar, hobj_cd, fun _ ↦ (proj 0).contDiff,
    fun _ ↦ contDiff_const, fun _ ↦ contDiff_proj_snd_euclid 1, fun _ ↦ contDiff_const,
    hminimax, hlow_juc, hup_juc, fun y μ lam hy0 hy_cont hkkt ↦ ?_⟩
  let e0 : E2 := EuclideanSpace.single 0 (1 : ℝ); let e1x : E1 := EuclideanSpace.single 0 (1 : ℝ)
  let gFun : E1 → E2 := fun x ↦ gInv (x 0) • e0
  have hy_ev : y =ᶠ[𝓝 xStar] gFun := by
    filter_upwards [hkkt, Metric.ball_mem_nhds xStar (by norm_num : (0 : ℝ) < 1 / 2),
      hy_cont.eventually (hy0 ▸ Metric.ball_mem_nhds yStar one_pos)] with x hkx _ hyball
    have hyt : |(y x) 0| < 1 := (abs_coord_le_norm_euclid (y x) 0).trans_lt
      (by simpa [hy0, yStar, dist_zero_right] using Metric.mem_ball.1 hyball)
    have hy1 : (y x) 1 = 0 := (P.hasLowerKKT_iff.1 hkx).1.1 0
    have hgrad := congr_arg (fun L : StrongDual ℝ E2 ↦ L e0) (P.hasLowerKKT_iff.1 hkx).2.2.2
    rw [hLy_fderiv] at hgrad
    have hxeq : x 0 = (y x) 0 - (y x) 0 * |(y x) 0| / 2 := by
      have : -(y x 0) + phi2 (y x 0) + x 0 = 0 := by simpa [e0, EuclideanSpace.single] using hgrad
      simp only [phi2] at this; linarith
    have hpos : 0 < 1 - |(y x) 0| / 2 := by linarith
    have hy0_eq : (y x) 0 = gInv (x 0) := by
      rcases le_or_gt 0 (x 0) with hle | hlt
      · have htnn : 0 ≤ (y x) 0 :=
          nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (y x) 0 * (1 - |(y x) 0| / 2)) hpos
        have hsq : (1 - (y x) 0) ^ 2 = 1 - 2 * x 0 := by rw [abs_of_nonneg htnn] at hxeq; linarith
        have := Real.sqrt_sq (by linarith [(abs_lt.1 hyt).2] : 0 ≤ 1 - (y x) 0)
        simp [gInv, hle]; linarith [hsq ▸ this]
      · have htneg : (y x) 0 < 0 :=
          neg_of_mul_neg_left (by linarith : (y x) 0 * (1 - |(y x) 0| / 2) < 0) hpos.le
        have hsq : (1 + (y x) 0) ^ 2 = 1 + 2 * x 0 := by rw [abs_of_neg htneg] at hxeq; linarith
        have := Real.sqrt_sq (by linarith [(abs_lt.1 hyt).1] : 0 ≤ 1 + (y x) 0)
        simp [gInv, not_le_of_gt hlt]; linarith [hsq ▸ this]
    ext i; fin_cases i <;> simp [gFun, e0, EuclideanSpace.single, hy0_eq, hy1]
  have hg_cd1 : ContDiffAt ℝ 1 gFun xStar := by
    have hg_cd1_s : ContDiffAt ℝ 1 gInv 0 := by
      rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
        contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun s ↦ dInv s • ContinuousLinearMap.id ℝ ℝ, ⟨Metric.ball 0 (1 / 2),
        Metric.ball_mem_nhds 0 (by norm_num), fun s hs ↦ by
          convert (hasDerivAt_gInv (by simpa [Real.dist_eq] using hs)).hasFDerivAt using 1
          ext; simp⟩, ?_⟩
      rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffAt_zero]
      exact ⟨Metric.ball 0 (1 / 2), Metric.ball_mem_nhds 0 (by norm_num),
        (ContinuousOn.inv₀ ((continuous_const.sub (continuous_const.mul
          continuous_abs)).sqrt).continuousOn fun s hs ↦ (Real.sqrt_pos.2 (by
            have hsb : |s| < 1 / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.1 hs
            change 0 < 1 - 2 * |s|
            linarith [(abs_lt.1 hsb).2])).ne').smul continuousOn_const⟩
    have hcoord : ContDiffAt ℝ 1 (fun x : E1 ↦ x 0) xStar :=
      (proj (k := 1) 0).contDiff.contDiffAt
    have hcomp : ContDiffAt ℝ 1 (fun x : E1 ↦ gInv (x 0)) xStar :=
      ContDiffAt.fun_comp xStar (by simpa [xStar] using hg_cd1_s) hcoord
    exact hcomp.smul contDiffAt_const
  have hg_fderiv : ∀ x ∈ Metric.ball xStar (1 / 2),
      fderiv ℝ gFun x = (dInv (x 0) • proj 0).smulRight e0 := fun x hx ↦ by
    have hs : |x 0| < 1 / 2 := (abs_coord_le_norm_euclid x 0).trans_lt
      (by simpa [xStar, dist_zero_right] using Metric.mem_ball.1 hx)
    exact (((hasDerivAt_gInv hs).comp_hasFDerivAt x
      (hasFDerivAt_coord_euclid 0 x)).smul_const e0).fderiv
  have hy_not_diff2 : ¬ DifferentiableAt ℝ (fderiv ℝ y) xStar := fun hdiff ↦ by
    have hfd_ev : fderiv ℝ y =ᶠ[𝓝 xStar] fun x ↦ (dInv (x 0) • proj 0).smulRight e0 := by
      filter_upwards [hy_ev.eventuallyEq_nhds.mono fun _ h ↦ (h.fderiv_eq : fderiv ℝ y _ = _),
        Metric.ball_mem_nhds xStar (by norm_num : (0 : ℝ) < 1 / 2)] with x hx1 hx2
      exact hx1.trans (hg_fderiv x hx2)
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ fderiv ℝ y (t • e1x)) 0 :=
      (by simpa [xStar] using hdiff : DifferentiableAt ℝ (fderiv ℝ y) ((0 : ℝ) • e1x)).comp 0
        (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) e1x).differentiableAt
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ (fderiv ℝ y (t • e1x) e1x) 0) 0 :=
      (proj (k := 2) 0).differentiableAt.comp 0
        ((ContinuousLinearMap.apply ℝ E2 e1x).differentiableAt.comp 0 h1)
    have hev : (fun t : ℝ ↦ (fderiv ℝ y (t • e1x) e1x) 0) =ᶠ[𝓝 (0 : ℝ)] dInv := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t • e1x) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have hfd_ev0 : fderiv ℝ y =ᶠ[𝓝 ((0 : ℝ) • e1x)]
          fun x ↦ (dInv (x 0) • proj 0).smulRight e0 := by simpa [xStar] using hfd_ev
      filter_upwards [hcont.tendsto.eventually hfd_ev0] with t hft
      simp [hft, e0, e1x, EuclideanSpace.single]
    exact not_differentiableAt_dInv_zero (hline.congr_of_eventuallyEq hev.symm)
  have hy_not_cd2 : ¬ ContDiffAt ℝ 2 y xStar := fun hcd2 ↦ by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiffAt_succ_iff_hasFDerivAt] at hcd2
    obtain ⟨f', ⟨u, hu, huf⟩, hfc1⟩ := hcd2
    exact hy_not_diff2 ((hfc1.differentiableAt one_ne_zero).congr_of_eventuallyEq
      (Filter.mem_of_superset hu fun x hx ↦ (huf x hx).fderiv))
  exact ⟨hg_cd1.congr_of_eventuallyEq hy_ev,
    by rw [hy_ev.fderiv_eq, hg_fderiv xStar (Metric.mem_ball_self (by norm_num))]
       simp [xStar, dInv, e0, EuclideanSpace.single], hy_not_diff2, hy_not_cd2⟩

end Papers.arxiv_2111_05680

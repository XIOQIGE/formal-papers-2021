module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.BoltzmannBGK
public import Papers.arxiv_2111_03709.DGPolyBasis
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact, Manufactured, and Initial Solutions for HyQMOM and HyQMOM–BGK

Formalizes Sections 6 and 8 (`examples.tex`, `examples_bgk.tex`) of Johnson, Rossmanith, and
Vaughan (`arXiv:2111.03709`):
1. Smooth exact periodic HyQMOM solution (`§6.1`, `examples.tex:14-22, 42-58`), 20-point
   Gauss–Legendre modal projection `(6.4)`, approximate relative `L^2` error `(6.3)`, and
   convergence order logarithm `(6.5)`.
2. Collisionless Riemann shock-tube and double-rarefaction vacuum initial data (`§§6.2-6.4`,
   `examples.tex:133-140, 184-190, 237-243`) with strict primitive and conservative realizability.
3. Manufactured HyQMOM–BGK solution (`§8.1`, `examples_bgk.tex:12-61`), strict realizability,
   non-equilibrium property, and verification of both conservative and primitive PDEs.
4. BGK Sod shock tube initial data (`§8.2`, `examples_bgk.tex:103-109`), realizability, and
   Maxwell–Boltzmann equilibrium.
-/

public section

noncomputable section

open Finset Real
open scoped Matrix

namespace Papers.arxiv_2111_03709

/-! ### Private Helpers -/

private lemma fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

private lemma hasFDerivAt_fin5 {f : ℝ → Fin 5 → ℝ} {v : Fin 5 → ℝ} {z : ℝ}
    (hf : ∀ i : Fin 5, HasDerivAt (fun w ↦ f w i) (v i) z) :
    HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) z := by
  refine hasFDerivAt_pi'.mpr fun i ↦ (hf i).hasFDerivAt.congr_fderiv ?_
  ext
  simp [ContinuousLinearMap.smulRight_apply]

private lemma hasDerivAt_fin5 {f : ℝ → Fin 5 → ℝ} {v : Fin 5 → ℝ} {z : ℝ}
    (hf : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) z) :
    HasDerivAt f v z := by
  simpa [ContinuousLinearMap.smulRight_apply] using hf.hasDerivAt

private lemma hasFDerivAt_primToCons_comp {α : ℝ → Fin 5 → ℝ} {v : Fin 5 → ℝ} {z : ℝ}
    (hρ : α z 0 ≠ 0) (hp : α z 2 ≠ 0)
    (hα : HasFDerivAt α (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) z) :
    HasFDerivAt (fun w ↦ primToCons (α w))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (hyqmomPrimToConsJac (α z) *ᵥ v)) z := by
  refine ((hasFDerivAt_primToCons hρ hp).comp z hα).congr_fderiv ?_
  ext i
  simp [Matrix.toLin'_apply, ContinuousLinearMap.smulRight_apply]

private lemma hasFDerivAt_hyqmomFlux_primToCons_comp {α : ℝ → Fin 5 → ℝ} {v : Fin 5 → ℝ} {z : ℝ}
    (hρ : α z 0 ≠ 0) (hp : α z 2 ≠ 0)
    (hα : HasFDerivAt α (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) z) :
    HasFDerivAt (fun w ↦ hyqmomFlux (primToCons (α w)))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (hyqmomPrimToConsJac (α z) *ᵥ (hyqmomPrimMatrix (α z) *ᵥ v))) z := by
  have hq0 : primToCons (α z) 0 ≠ 0 := by simpa [primToCons_apply] using hρ
  have hqp : pressureOfCons (primToCons (α z)) ≠ 0 := by
    have h2 := congrFun (consToPrim_primToCons hρ hp) 2
    have h2' : pressureOfCons (primToCons (α z)) = α z 2 := by simpa [consToPrim_def] using h2
    rw [h2']
    exact hp
  have hcomp := (hasFDerivAt_hyqmomFlux hq0 hqp).comp z (hasFDerivAt_primToCons_comp hρ hp hα)
  refine hcomp.congr_fderiv ?_
  ext i
  simp [Matrix.toLin'_apply, ContinuousLinearMap.smulRight_apply, Matrix.mulVec_mulVec,
    hyqmomFluxJac_mul_primToConsJac hρ hp]

private lemma inv_mulVec_cancel_hyqmomPrimToConsJac {α : Fin 5 → ℝ} (hρ : α 0 ≠ 0)
    (v : Fin 5 → ℝ) :
    (hyqmomPrimToConsJac α)⁻¹ *ᵥ (hyqmomPrimToConsJac α *ᵥ v) = v := by
  have hdet : IsUnit (hyqmomPrimToConsJac α).det :=
    (Matrix.isUnit_iff_isUnit_det (hyqmomPrimToConsJac α)).mp (isUnit_hyqmomPrimToConsJac hρ)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-! ### 1. Smooth Exact Periodic HyQMOM Solution (§6.1) -/

section SmoothPeriodicSolution

/-- Exact periodic primitive solution `(6.1)` (`examples.tex:18-20`). -/
def exactPeriodicPrim (t x : ℝ) : Fin 5 → ℝ :=
  ![2 + Real.sin (2 * Real.pi * (x - t)), 1, 2, 4,
    8 - 4 / (2 + Real.sin (2 * Real.pi * (x - t)))]

theorem exactPeriodicPrim_def (t x : ℝ) :
    exactPeriodicPrim t x =
      ![2 + Real.sin (2 * Real.pi * (x - t)), 1, 2, 4,
        8 - 4 / (2 + Real.sin (2 * Real.pi * (x - t)))] := by rfl

@[simp, grind =] theorem exactPeriodicPrim_apply (t x : ℝ) (i : Fin 5) :
    exactPeriodicPrim t x i =
      ![2 + Real.sin (2 * Real.pi * (x - t)), 1, 2, 4,
        8 - 4 / (2 + Real.sin (2 * Real.pi * (x - t)))] i := by rfl

/-- Exact periodic conservative solution corresponding to `exactPeriodicPrim`. -/
def exactPeriodicCons (t x : ℝ) : Fin 5 → ℝ := primToCons (exactPeriodicPrim t x)

theorem exactPeriodicCons_def (t x : ℝ) :
    exactPeriodicCons t x = primToCons (exactPeriodicPrim t x) := by rfl

theorem exactPeriodicCons_apply (t x : ℝ) (i : Fin 5) :
    exactPeriodicCons t x i = primToCons (exactPeriodicPrim t x) i := by rfl

/-- Sharp bounds on the density and modified kurtosis of `exactPeriodicPrim`. -/
theorem exactPeriodicPrim_bounds (t x : ℝ) :
    1 ≤ exactPeriodicPrim t x 0 ∧ exactPeriodicPrim t x 0 ≤ 3 ∧ 4 ≤ exactPeriodicPrim t x 4 := by
  have hsin : -1 ≤ Real.sin (2 * Real.pi * (x - t)) ∧ Real.sin (2 * Real.pi * (x - t)) ≤ 1 :=
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hρ1 : 1 ≤ 2 + Real.sin (2 * Real.pi * (x - t)) := by linarith
  have hρ3 : 2 + Real.sin (2 * Real.pi * (x - t)) ≤ 3 := by linarith
  have hdiv : 4 / (2 + Real.sin (2 * Real.pi * (x - t))) ≤ 4 :=
    div_le_self (by norm_num) hρ1
  exact ⟨hρ1, hρ3, by simp only [exactPeriodicPrim_apply, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]; linarith⟩

/-- `exactPeriodicPrim t x` is strictly primitive-realizable everywhere. -/
theorem isRealizablePrim_exactPeriodicPrim (t x : ℝ) :
    IsRealizablePrim (exactPeriodicPrim t x) := by
  obtain ⟨h0, -, h4⟩ := exactPeriodicPrim_bounds t x
  rw [isRealizablePrim_iff]
  refine ⟨by linarith, by simp [exactPeriodicPrim_apply], by linarith⟩

/-- `exactPeriodicCons t x` is strictly conservative-realizable everywhere. -/
theorem isRealizableCons_exactPeriodicCons (t x : ℝ) :
    IsRealizableCons (exactPeriodicCons t x) := by
  rw [exactPeriodicCons_def, isRealizableCons_primToCons_iff]
  exact isRealizablePrim_exactPeriodicPrim t x

/-- Unit-periodicity of `exactPeriodicPrim` in both `x` and `t` (hence period `2` on `[-1, 1]`). -/
theorem exactPeriodicPrim_periodic (t x : ℝ) :
    exactPeriodicPrim t (x + 1) = exactPeriodicPrim t x ∧
      exactPeriodicPrim (t + 1) x = exactPeriodicPrim t x := by
  have hx : Real.sin (2 * Real.pi * (x + 1 - t)) = Real.sin (2 * Real.pi * (x - t)) := by
    rw [show 2 * Real.pi * (x + 1 - t) = 2 * Real.pi * (x - t) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  have ht : Real.sin (2 * Real.pi * (x - (t + 1))) = Real.sin (2 * Real.pi * (x - t)) := by
    rw [show 2 * Real.pi * (x - (t + 1)) = 2 * Real.pi * (x - t) - 2 * Real.pi by ring,
      Real.sin_sub_two_pi]
  exact ⟨by ext i; simp [exactPeriodicPrim_apply, hx],
    by ext i; simp [exactPeriodicPrim_apply, ht]⟩

/-- Unit-periodicity of `exactPeriodicCons` in both `x` and `t`. -/
theorem exactPeriodicCons_periodic (t x : ℝ) :
    exactPeriodicCons t (x + 1) = exactPeriodicCons t x ∧
      exactPeriodicCons (t + 1) x = exactPeriodicCons t x := by
  obtain ⟨hx, ht⟩ := exactPeriodicPrim_periodic t x
  exact ⟨by rw [exactPeriodicCons_def, exactPeriodicCons_def, hx],
    by rw [exactPeriodicCons_def, exactPeriodicCons_def, ht]⟩

private lemma hasFDerivAt_exactPeriodicPrim_t (t x : ℝ) :
    HasFDerivAt (fun s ↦ exactPeriodicPrim s x)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ![-(2 * Real.pi * Real.cos (2 * Real.pi * (x - t))), 0, 0, 0,
          -(4 * (2 * Real.pi * Real.cos (2 * Real.pi * (x - t)))) /
            (2 + Real.sin (2 * Real.pi * (x - t))) ^ 2]) t := by
  have hρ1 : 1 ≤ 2 + Real.sin (2 * Real.pi * (x - t)) := by
    have h := (exactPeriodicPrim_bounds t x).1
    simpa [exactPeriodicPrim_apply] using h
  have hρ_pos : 0 < 2 + Real.sin (2 * Real.pi * (x - t)) := by linarith
  have hθ : HasDerivAt (fun s ↦ 2 * Real.pi * (x - s)) (-(2 * Real.pi)) t := by
    simpa [mul_neg_one] using ((hasDerivAt_id t).const_sub x).const_mul (2 * Real.pi)
  have hρ : HasDerivAt (fun s ↦ 2 + Real.sin (2 * Real.pi * (x - s)))
      (-(2 * Real.pi * Real.cos (2 * Real.pi * (x - t)))) t := by
    simpa [mul_comm, mul_neg] using ((Real.hasDerivAt_sin _).comp t hθ).const_add 2
  have hk : HasDerivAt (fun s ↦ 8 - 4 / (2 + Real.sin (2 * Real.pi * (x - s))))
      (-(4 * (2 * Real.pi * Real.cos (2 * Real.pi * (x - t)))) /
        (2 + Real.sin (2 * Real.pi * (x - t))) ^ 2) t := by
    have hdiv := ((hasDerivAt_const t (4 : ℝ)).div hρ hρ_pos.ne').const_sub 8
    refine hdiv.congr_deriv ?_; field_simp [hρ_pos.ne']; ring
  refine hasFDerivAt_fin5 fun i ↦ ?_
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · simpa [exactPeriodicPrim_apply] using hρ
  · simpa [exactPeriodicPrim_apply] using hasDerivAt_const t (1 : ℝ)
  · simpa [exactPeriodicPrim_apply] using hasDerivAt_const t (2 : ℝ)
  · simpa [exactPeriodicPrim_apply] using hasDerivAt_const t (4 : ℝ)
  · simpa [exactPeriodicPrim_apply] using hk

private lemma hasFDerivAt_exactPeriodicPrim_x (t x : ℝ) :
    HasFDerivAt (fun y ↦ exactPeriodicPrim t y)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ![2 * Real.pi * Real.cos (2 * Real.pi * (x - t)), 0, 0, 0,
          4 * (2 * Real.pi * Real.cos (2 * Real.pi * (x - t))) /
            (2 + Real.sin (2 * Real.pi * (x - t))) ^ 2]) x := by
  have hρ1 : 1 ≤ 2 + Real.sin (2 * Real.pi * (x - t)) := by
    have h := (exactPeriodicPrim_bounds t x).1
    simpa [exactPeriodicPrim_apply] using h
  have hρ_pos : 0 < 2 + Real.sin (2 * Real.pi * (x - t)) := by linarith
  have hθ : HasDerivAt (fun y ↦ 2 * Real.pi * (y - t)) (2 * Real.pi) x := by
    simpa using ((hasDerivAt_id x).sub_const t).const_mul (2 * Real.pi)
  have hρ : HasDerivAt (fun y ↦ 2 + Real.sin (2 * Real.pi * (y - t)))
      (2 * Real.pi * Real.cos (2 * Real.pi * (x - t))) x := by
    simpa [mul_comm] using ((Real.hasDerivAt_sin _).comp x hθ).const_add 2
  have hk : HasDerivAt (fun y ↦ 8 - 4 / (2 + Real.sin (2 * Real.pi * (y - t))))
      (4 * (2 * Real.pi * Real.cos (2 * Real.pi * (x - t))) /
        (2 + Real.sin (2 * Real.pi * (x - t))) ^ 2) x := by
    have hdiv := ((hasDerivAt_const x (4 : ℝ)).div hρ hρ_pos.ne').const_sub 8
    refine hdiv.congr_deriv ?_; field_simp [hρ_pos.ne']; ring
  refine hasFDerivAt_fin5 fun i ↦ ?_
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · simpa [exactPeriodicPrim_apply] using hρ
  · simpa [exactPeriodicPrim_apply] using hasDerivAt_const x (1 : ℝ)
  · simpa [exactPeriodicPrim_apply] using hasDerivAt_const x (2 : ℝ)
  · simpa [exactPeriodicPrim_apply] using hasDerivAt_const x (4 : ℝ)
  · simpa [exactPeriodicPrim_apply] using hk

/-- `exactPeriodicPrim` solves the collisionless 1D HyQMOM system in primitive form `(3.16)`. -/
theorem exactPeriodicPrim_solves_pde (t x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ exactPeriodicPrim s x) t ∧
      DifferentiableAt ℝ (fun y ↦ exactPeriodicPrim t y) x ∧
      deriv (fun s ↦ exactPeriodicPrim s x) t +
        hyqmomPrimMatrix (exactPeriodicPrim t x) *ᵥ
          deriv (fun y ↦ exactPeriodicPrim t y) x = 0 := by
  have hdt := hasFDerivAt_exactPeriodicPrim_t t x
  have hdx := hasFDerivAt_exactPeriodicPrim_x t x
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [(hasDerivAt_fin5 hdt).deriv, (hasDerivAt_fin5 hdx).deriv]
  have hρ1 : 1 ≤ 2 + Real.sin (2 * Real.pi * (x - t)) := by
    have h := (exactPeriodicPrim_bounds t x).1
    simpa [exactPeriodicPrim_apply] using h
  have hρ_ne : 2 + Real.sin (2 * Real.pi * (x - t)) ≠ 0 := by linarith
  ext i
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      hyqmomPrimMatrix_apply, exactPeriodicPrim_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
  · ring
  · ring
  · ring
  · field_simp [hρ_ne]; ring
  · field_simp [hρ_ne]; ring

/-- `exactPeriodicCons` solves the collisionless 1D HyQMOM system in conservative form `(3.16)`. -/
theorem exactPeriodicCons_solves_pde (t x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ exactPeriodicCons s x) t ∧
      DifferentiableAt ℝ (fun y ↦ hyqmomFlux (exactPeriodicCons t y)) x ∧
      deriv (fun s ↦ exactPeriodicCons s x) t +
        deriv (fun y ↦ hyqmomFlux (exactPeriodicCons t y)) x = 0 := by
  have hreal := isRealizablePrim_exactPeriodicPrim t x
  have hρ : exactPeriodicPrim t x 0 ≠ 0 := hreal.1.ne'
  have hp : exactPeriodicPrim t x 2 ≠ 0 := hreal.2.1.ne'
  have hdt := hasFDerivAt_primToCons_comp (α := fun s ↦ exactPeriodicPrim s x) hρ hp
    (hasFDerivAt_exactPeriodicPrim_t t x)
  have hdx := hasFDerivAt_hyqmomFlux_primToCons_comp (α := fun y ↦ exactPeriodicPrim t y) hρ hp
    (hasFDerivAt_exactPeriodicPrim_x t x)
  have heq_t : (fun s ↦ exactPeriodicCons s x) = fun s ↦ primToCons (exactPeriodicPrim s x) :=
    funext fun s ↦ exactPeriodicCons_def s x
  have heq_x : (fun y ↦ hyqmomFlux (exactPeriodicCons t y)) =
      fun y ↦ hyqmomFlux (primToCons (exactPeriodicPrim t y)) :=
    funext fun y ↦ by rw [exactPeriodicCons_def]
  rw [heq_t, heq_x]
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [(hasDerivAt_fin5 hdt).deriv, (hasDerivAt_fin5 hdx).deriv, ← Matrix.mulVec_add,
    ← (hasDerivAt_fin5 (hasFDerivAt_exactPeriodicPrim_t t x)).deriv,
    ← (hasDerivAt_fin5 (hasFDerivAt_exactPeriodicPrim_x t x)).deriv,
    (exactPeriodicPrim_solves_pde t x).2.2, Matrix.mulVec_zero]

/-- 20-point Gauss–Legendre exact-solution modal projection `(6.4)` (`examples.tex:48`). -/
def exactQuadProj {M_eqn : ℕ} (xLow xHigh : ℝ) (N : ℕ) (qExact : ℝ → Fin M_eqn → ℝ)
    (i : Fin N) (k : ℕ) (l : Fin M_eqn) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin 20, glWeight 20 a * dgBasisFun k (glNode 20 a) *
    qExact (dgLocalToPhys xLow xHigh N i (glNode 20 a)) l

theorem exactQuadProj_def {M_eqn : ℕ} (xLow xHigh : ℝ) (N : ℕ) (qExact : ℝ → Fin M_eqn → ℝ)
    (i : Fin N) (k : ℕ) (l : Fin M_eqn) :
    exactQuadProj xLow xHigh N qExact i k l =
      (1 / 2 : ℝ) * ∑ a : Fin 20, glWeight 20 a * dgBasisFun k (glNode 20 a) *
        qExact (dgLocalToPhys xLow xHigh N i (glNode 20 a)) l := by rfl

/-- On a spatially constant state `c`, the zeroth 20-point GL mode recovers `c`. -/
theorem exactQuadProj_const_zero {M_eqn : ℕ} (xLow xHigh : ℝ) (N : ℕ) (c : Fin M_eqn → ℝ)
    (i : Fin N) (l : Fin M_eqn) :
    exactQuadProj xLow xHigh N (fun _ ↦ c) i 0 l = c l := by
  rw [exactQuadProj_def]
  simp_rw [dgBasisFun_zero, mul_one]
  rw [← Finset.sum_mul, sum_glWeight (by decide)]
  ring

/-- Approximate relative `L^2` error measure `(6.3)` (`examples.tex:44`). -/
def approxRelL2Error (N M_C M_eqn : ℕ)
    (Q : Fin N → Fin M_C → Fin M_eqn → ℝ)
    (QStar : Fin N → Fin (M_C + 1) → Fin M_eqn → ℝ) : ℝ :=
  ∑ l : Fin M_eqn, Real.sqrt
    ((∑ i : Fin N, ((∑ j : Fin M_C, (Q i j l - QStar i j.castSucc l) ^ 2) +
        QStar i (Fin.last M_C) l ^ 2)) /
      (∑ i : Fin N, ∑ j : Fin (M_C + 1), QStar i j l ^ 2))

theorem approxRelL2Error_def (N M_C M_eqn : ℕ)
    (Q : Fin N → Fin M_C → Fin M_eqn → ℝ)
    (QStar : Fin N → Fin (M_C + 1) → Fin M_eqn → ℝ) :
    approxRelL2Error N M_C M_eqn Q QStar =
      ∑ l : Fin M_eqn, Real.sqrt
        ((∑ i : Fin N, ((∑ j : Fin M_C, (Q i j l - QStar i j.castSucc l) ^ 2) +
            QStar i (Fin.last M_C) l ^ 2)) /
          (∑ i : Fin N, ∑ j : Fin (M_C + 1), QStar i j l ^ 2)) := by rfl

/-- Nonnegativity of `approxRelL2Error`. -/
theorem approxRelL2Error_nonneg (N M_C M_eqn : ℕ)
    (Q : Fin N → Fin M_C → Fin M_eqn → ℝ)
    (QStar : Fin N → Fin (M_C + 1) → Fin M_eqn → ℝ) :
    0 ≤ approxRelL2Error N M_C M_eqn Q QStar := by
  rw [approxRelL2Error_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Base-2 logarithmic error-ratio order formula `(6.5)` (`examples.tex:54-58`). -/
theorem error_ratio_logb {N : ℝ} (hN : 0 < N) (M_O : ℕ) :
    Real.logb 2 ((N / 2 : ℝ) ^ (-(M_O : ℤ)) / (N : ℝ) ^ (-(M_O : ℤ))) = (M_O : ℝ) := by
  have hdiv : (N / 2 : ℝ) ^ (-(M_O : ℤ)) / (N : ℝ) ^ (-(M_O : ℤ)) = (2 : ℝ) ^ M_O := by
    rw [← div_zpow, show (N / 2 : ℝ) / N = (2 : ℝ)⁻¹ by field_simp [hN.ne'],
      inv_zpow', neg_neg, zpow_natCast]
  rw [hdiv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end SmoothPeriodicSolution

/-! ### 2. Collisionless Riemann Initial Data (§§6.2–6.4) -/

section CollisionlessRiemannData

/-- Shock tube #1 initial primitive state `(6.6)` (`examples.tex:137-138`). -/
def shock1InitPrim (x : ℝ) : Fin 5 → ℝ :=
  if x < 0 then ![3 / 2, -1 / 2, 3 / 2, 1, 7 / 3] else ![1, -1 / 2, 1, 1 / 2, 7 / 4]

theorem shock1InitPrim_def (x : ℝ) :
    shock1InitPrim x =
      if x < 0 then ![3 / 2, -1 / 2, 3 / 2, 1, 7 / 3] else ![1, -1 / 2, 1, 1 / 2, 7 / 4] := by
  rfl

@[simp, grind =] theorem shock1InitPrim_apply (x : ℝ) (i : Fin 5) :
    shock1InitPrim x i =
      if x < 0 then ![3 / 2, -1 / 2, 3 / 2, 1, 7 / 3] i else ![1, -1 / 2, 1, 1 / 2, 7 / 4] i := by
  rw [shock1InitPrim_def]; split_ifs <;> rfl

/-- Strict primitive realizability of `shock1InitPrim x` for all `x : ℝ`. -/
theorem isRealizablePrim_shock1InitPrim (x : ℝ) : IsRealizablePrim (shock1InitPrim x) := by
  rw [isRealizablePrim_iff, shock1InitPrim_apply, shock1InitPrim_apply, shock1InitPrim_apply]
  split_ifs <;> norm_num

/-- Strict conservative realizability of `primToCons (shock1InitPrim x)` for all `x : ℝ`. -/
theorem isRealizableCons_shock1InitPrim (x : ℝ) :
    IsRealizableCons (primToCons (shock1InitPrim x)) :=
  (isRealizableCons_primToCons_iff _).mpr (isRealizablePrim_shock1InitPrim x)

/-- Shock tube #1 initial data is out of Maxwell–Boltzmann equilibrium for all `x : ℝ`. -/
theorem shock1InitPrim_noneq (x : ℝ) : bgkPrimSource (shock1InitPrim x) ≠ 0 := by
  intro h0
  have h3 := congrFun h0 3
  rw [bgkPrimSource_apply, shock1InitPrim_apply] at h3
  split_ifs at h3 <;> norm_num at h3

/-- Shock tube #2 initial primitive state `(6.7)` (`examples.tex:187-188`). -/
def shock2InitPrim (x : ℝ) : Fin 5 → ℝ :=
  if x < 0 then ![1, -7 / 10, 3 / 2, 3 / 2, 7 / 4] else ![1 / 2, -9 / 10, 1, 1, 1]

theorem shock2InitPrim_def (x : ℝ) :
    shock2InitPrim x =
      if x < 0 then ![1, -7 / 10, 3 / 2, 3 / 2, 7 / 4] else ![1 / 2, -9 / 10, 1, 1, 1] := by
  rfl

@[simp, grind =] theorem shock2InitPrim_apply (x : ℝ) (i : Fin 5) :
    shock2InitPrim x i =
      if x < 0 then ![1, -7 / 10, 3 / 2, 3 / 2, 7 / 4] i else ![1 / 2, -9 / 10, 1, 1, 1] i := by
  rw [shock2InitPrim_def]; split_ifs <;> rfl

/-- Strict primitive realizability of `shock2InitPrim x` for all `x : ℝ`. -/
theorem isRealizablePrim_shock2InitPrim (x : ℝ) : IsRealizablePrim (shock2InitPrim x) := by
  rw [isRealizablePrim_iff, shock2InitPrim_apply, shock2InitPrim_apply, shock2InitPrim_apply]
  split_ifs <;> norm_num

/-- Strict conservative realizability of `primToCons (shock2InitPrim x)` for all `x : ℝ`. -/
theorem isRealizableCons_shock2InitPrim (x : ℝ) :
    IsRealizableCons (primToCons (shock2InitPrim x)) :=
  (isRealizableCons_primToCons_iff _).mpr (isRealizablePrim_shock2InitPrim x)

/-- Double-rarefaction vacuum initial primitive state `(6.8)` (`examples.tex:240-241`). -/
def vacuumInitPrim (x : ℝ) : Fin 5 → ℝ :=
  if x < 0 then ![1, -2, 1, 0, 2] else ![1, 2, 1, 0, 2]

theorem vacuumInitPrim_def (x : ℝ) :
    vacuumInitPrim x = if x < 0 then ![1, -2, 1, 0, 2] else ![1, 2, 1, 0, 2] := by rfl

@[simp, grind =] theorem vacuumInitPrim_apply (x : ℝ) (i : Fin 5) :
    vacuumInitPrim x i =
      if x < 0 then ![1, -2, 1, 0, 2] i else ![1, 2, 1, 0, 2] i := by
  rw [vacuumInitPrim_def]; split_ifs <;> rfl

/-- Strict primitive realizability of `vacuumInitPrim x` for all `x : ℝ`. -/
theorem isRealizablePrim_vacuumInitPrim (x : ℝ) : IsRealizablePrim (vacuumInitPrim x) := by
  rw [isRealizablePrim_iff, vacuumInitPrim_apply, vacuumInitPrim_apply, vacuumInitPrim_apply]
  split_ifs <;> norm_num

/-- Strict conservative realizability of `primToCons (vacuumInitPrim x)` for all `x : ℝ`. -/
theorem isRealizableCons_vacuumInitPrim (x : ℝ) :
    IsRealizableCons (primToCons (vacuumInitPrim x)) :=
  (isRealizableCons_primToCons_iff _).mpr (isRealizablePrim_vacuumInitPrim x)

/-- Double-rarefaction vacuum initial data lies in Maxwell–Boltzmann equilibrium everywhere. -/
theorem vacuumInitPrim_equilibrium (x : ℝ) : bgkPrimSource (vacuumInitPrim x) = 0 := by
  rw [bgkPrimSource_eq_zero_iff, vacuumInitPrim_apply, vacuumInitPrim_apply, vacuumInitPrim_apply,
    vacuumInitPrim_apply]
  split_ifs <;> norm_num

end CollisionlessRiemannData

/-! ### 3. Manufactured HyQMOM–BGK Solution (§8.1) -/

section ManufacturedBGKSolution

/-- Knudsen-dependent density factor `ρ_ε` (`examples_bgk.tex:23`). -/
def bgkMsRho (ε : ℝ) : ℝ := (1 + 2 * ε) / (2 + 2 * ε)

theorem bgkMsRho_def (ε : ℝ) : bgkMsRho ε = (1 + 2 * ε) / (2 + 2 * ε) := by rfl

/-- Knudsen-dependent pressure factor `p_ε` (`examples_bgk.tex:24`). -/
def bgkMsPress (ε : ℝ) : ℝ := (2 + 33 * (ε + ε ^ 2)) / (32 * (1 + ε) * (1 + 2 * ε))

theorem bgkMsPress_def (ε : ℝ) :
    bgkMsPress ε = (2 + 33 * (ε + ε ^ 2)) / (32 * (1 + ε) * (1 + 2 * ε)) := by rfl

/-- Knudsen-dependent heat-flux factor `h_ε` (`examples_bgk.tex:25`). -/
def bgkMsHeat (ε : ℝ) : ℝ := -(125 * ε) / (128 * (1 + 2 * ε) ^ 2)

theorem bgkMsHeat_def (ε : ℝ) : bgkMsHeat ε = -(125 * ε) / (128 * (1 + 2 * ε) ^ 2) := by rfl

/-- Knudsen-dependent fourth central moment factor `r_ε` (`examples_bgk.tex:26`). -/
def bgkMsFourth (ε : ℝ) : ℝ :=
  (12 + (ε + ε ^ 2) * (1021 + 2017 * (ε + ε ^ 2))) / (512 * (1 + ε) * (1 + 2 * ε) ^ 3)

theorem bgkMsFourth_def (ε : ℝ) :
    bgkMsFourth ε =
      (12 + (ε + ε ^ 2) * (1021 + 2017 * (ε + ε ^ 2))) / (512 * (1 + ε) * (1 + 2 * ε) ^ 3) := by
  rfl

/-- Knudsen-dependent modified kurtosis factor `k_ε` (`examples_bgk.tex:27`). -/
def bgkMsKurt (ε : ℝ) : ℝ :=
  bgkMsFourth ε - bgkMsPress ε ^ 2 / bgkMsRho ε - bgkMsHeat ε ^ 2 / bgkMsPress ε

theorem bgkMsKurt_def (ε : ℝ) :
    bgkMsKurt ε =
      bgkMsFourth ε - bgkMsPress ε ^ 2 / bgkMsRho ε - bgkMsHeat ε ^ 2 / bgkMsPress ε := by rfl

/-- Manufactured macroscopic velocity `u^{ms}` (`examples_bgk.tex:17`). -/
def bgkMsVel (ε : ℝ) : ℝ := (1 - 3 * ε) / (4 + 8 * ε)

theorem bgkMsVel_def (ε : ℝ) : bgkMsVel ε = (1 - 3 * ε) / (4 + 8 * ε) := by rfl

/-- Spatial-temporal wave envelope `√π (2 - cos(2π(t - x)))` (`examples_bgk.tex:16`). -/
def bgkMsWave (t x : ℝ) : ℝ := Real.sqrt Real.pi * (2 - Real.cos (2 * Real.pi * (t - x)))

theorem bgkMsWave_def (t x : ℝ) :
    bgkMsWave t x = Real.sqrt Real.pi * (2 - Real.cos (2 * Real.pi * (t - x))) := by rfl

/-- Manufactured HyQMOM–BGK primitive solution `α^{ms}(t, x)` (`examples_bgk.tex:14-18`). -/
def bgkMsPrim (ε t x : ℝ) : Fin 5 → ℝ :=
  ![bgkMsRho ε * bgkMsWave t x, bgkMsVel ε, bgkMsPress ε * bgkMsWave t x,
    bgkMsHeat ε * bgkMsWave t x, bgkMsKurt ε * bgkMsWave t x]

theorem bgkMsPrim_def (ε t x : ℝ) :
    bgkMsPrim ε t x =
      ![bgkMsRho ε * bgkMsWave t x, bgkMsVel ε, bgkMsPress ε * bgkMsWave t x,
        bgkMsHeat ε * bgkMsWave t x, bgkMsKurt ε * bgkMsWave t x] := by rfl

@[simp, grind =] theorem bgkMsPrim_apply (ε t x : ℝ) (i : Fin 5) :
    bgkMsPrim ε t x i =
      ![bgkMsRho ε * bgkMsWave t x, bgkMsVel ε, bgkMsPress ε * bgkMsWave t x,
        bgkMsHeat ε * bgkMsWave t x, bgkMsKurt ε * bgkMsWave t x] i := by rfl

/-- Manufactured HyQMOM–BGK conservative solution `q^{ms}(t, x) = q(α^{ms}(t, x))`. -/
def bgkMsCons (ε t x : ℝ) : Fin 5 → ℝ := primToCons (bgkMsPrim ε t x)

theorem bgkMsCons_def (ε t x : ℝ) : bgkMsCons ε t x = primToCons (bgkMsPrim ε t x) := by rfl

theorem bgkMsCons_apply (ε t x : ℝ) (i : Fin 5) :
    bgkMsCons ε t x i = primToCons (bgkMsPrim ε t x) i := by rfl

/-- Manufactured source coefficient `A_1` (`examples_bgk.tex:53`). -/
def bgkMsA1 (ε : ℝ) : ℝ := (3 + 11 * ε) / (4 * (1 + ε))

theorem bgkMsA1_def (ε : ℝ) : bgkMsA1 ε = (3 + 11 * ε) / (4 * (1 + ε)) := by rfl

/-- Manufactured source coefficient `A_2` (`examples_bgk.tex:54`). -/
def bgkMsA2 (ε : ℝ) : ℝ := (1 - 33 * ε) / (16 * (1 + ε))

theorem bgkMsA2_def (ε : ℝ) : bgkMsA2 ε = (1 - 33 * ε) / (16 * (1 + ε)) := by rfl

/-- Manufactured source coefficient `A_3` (`examples_bgk.tex:55`). -/
def bgkMsA3 (ε : ℝ) : ℝ := 5 * (1 + 33 * ε) / (64 * (1 + ε))

theorem bgkMsA3_def (ε : ℝ) : bgkMsA3 ε = 5 * (1 + 33 * ε) / (64 * (1 + ε)) := by rfl

/-- Manufactured source coefficient `A_4` (`examples_bgk.tex:56`). -/
def bgkMsA4 (ε : ℝ) : ℝ := (3 - 809 * ε) / (256 * (1 + ε))

theorem bgkMsA4_def (ε : ℝ) : bgkMsA4 ε = (3 - 809 * ε) / (256 * (1 + ε)) := by rfl

/-- Manufactured source coefficient `A_5` (`examples_bgk.tex:57`). -/
def bgkMsA5 (ε : ℝ) : ℝ := -125 / (128 * (1 + 2 * ε) ^ 2)

theorem bgkMsA5_def (ε : ℝ) : bgkMsA5 ε = -125 / (128 * (1 + 2 * ε) ^ 2) := by rfl

/-- Manufactured source coefficient `A_6` (`examples_bgk.tex:58`). -/
def bgkMsA6 (ε : ℝ) : ℝ := 125 * (1 + 2 * ε - 10 * ε ^ 2) / (512 * (1 + 2 * ε) ^ 3)

theorem bgkMsA6_def (ε : ℝ) :
    bgkMsA6 ε = 125 * (1 + 2 * ε - 10 * ε ^ 2) / (512 * (1 + 2 * ε) ^ 3) := by rfl

/-- Manufactured source coefficient `A_7` (`examples_bgk.tex:59`). -/
def bgkMsA7 (ε : ℝ) : ℝ :=
  (76 + 3620 * ε + 521895 * ε ^ 2 + 5285445 * ε ^ 3 + 9544425 * ε ^ 4 + 4794867 * ε ^ 5) /
    (1024 * (1 + ε) * (2 + 33 * ε * (1 + ε)) ^ 2)

theorem bgkMsA7_def (ε : ℝ) :
    bgkMsA7 ε =
      (76 + 3620 * ε + 521895 * ε ^ 2 + 5285445 * ε ^ 3 + 9544425 * ε ^ 4 +
        4794867 * ε ^ 5) / (1024 * (1 + ε) * (2 + 33 * ε * (1 + ε)) ^ 2) := by rfl

/-- Additional conservative manufactured-solution source `s_q(t, x)` (`examples_bgk.tex:42-45`). -/
def bgkMsSource (ε t x : ℝ) : Fin 5 → ℝ :=
  (Real.pi ^ (3 / 2 : ℝ) * Real.sin (2 * Real.pi * (t - x))) •
      ![bgkMsA1 ε, bgkMsA2 ε, bgkMsA3 ε, bgkMsA4 ε, bgkMsA7 ε] +
    bgkMsWave t x • ![0, 0, 0, bgkMsA5 ε, bgkMsA6 ε]

theorem bgkMsSource_def (ε t x : ℝ) :
    bgkMsSource ε t x =
      (Real.pi ^ (3 / 2 : ℝ) * Real.sin (2 * Real.pi * (t - x))) •
          ![bgkMsA1 ε, bgkMsA2 ε, bgkMsA3 ε, bgkMsA4 ε, bgkMsA7 ε] +
        bgkMsWave t x • ![0, 0, 0, bgkMsA5 ε, bgkMsA6 ε] := by rfl

private lemma pi_rpow_three_halves :
    Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

@[simp, grind =] theorem bgkMsSource_apply (ε t x : ℝ) (i : Fin 5) :
    bgkMsSource ε t x i =
      let c1 := Real.pi * Real.sqrt Real.pi * Real.sin (2 * Real.pi * (t - x))
      let c2 := bgkMsWave t x
      ![c1 * bgkMsA1 ε, c1 * bgkMsA2 ε, c1 * bgkMsA3 ε,
        c1 * bgkMsA4 ε + c2 * bgkMsA5 ε, c1 * bgkMsA7 ε + c2 * bgkMsA6 ε] i := by
  rw [bgkMsSource_def, pi_rpow_three_halves]
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp [Pi.add_apply, smul_eq_mul]

/-- Closed-form simplified rational expression for `bgkMsKurt ε` when `0 < ε`. -/
theorem bgkMsKurt_eq {ε : ℝ} (hε : 0 < ε) :
    bgkMsKurt ε =
      (2 * ε + 1) * (957 * ε ^ 2 + 957 * ε + 8) /
        (256 * (ε + 1) * (33 * ε ^ 2 + 33 * ε + 2)) := by
  have h1 : 1 + ε ≠ 0 := by linarith
  have h2 : 1 + 2 * ε ≠ 0 := by linarith
  have h3 : 2 + 33 * (ε + ε ^ 2) ≠ 0 := by positivity
  have h4 : 33 * ε ^ 2 + 33 * ε + 2 ≠ 0 := by positivity
  rw [bgkMsKurt_def, bgkMsFourth_def, bgkMsPress_def, bgkMsRho_def, bgkMsHeat_def]
  field_simp [h1, h2, h3, h4]
  ring

private lemma bgkMsWave_pos (t x : ℝ) : 0 < bgkMsWave t x := by
  rw [bgkMsWave_def]
  have hcos : 0 < 2 - Real.cos (2 * Real.pi * (t - x)) := by
    linarith [Real.cos_le_one (2 * Real.pi * (t - x))]
  exact mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hcos

private lemma bgkMsRho_pos {ε : ℝ} (hε : 0 < ε) : 0 < bgkMsRho ε := by
  rw [bgkMsRho_def]; positivity

private lemma bgkMsPress_pos {ε : ℝ} (hε : 0 < ε) : 0 < bgkMsPress ε := by
  rw [bgkMsPress_def]; positivity

private lemma bgkMsKurt_pos {ε : ℝ} (hε : 0 < ε) : 0 < bgkMsKurt ε := by
  rw [bgkMsKurt_eq hε]; positivity

/-- Strict primitive realizability of `bgkMsPrim ε t x` for all `0 < ε` and `t, x : ℝ`. -/
theorem bgkMsPrim_isRealizablePrim {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    IsRealizablePrim (bgkMsPrim ε t x) := by
  rw [isRealizablePrim_iff]
  have hw := bgkMsWave_pos t x
  refine ⟨mul_pos (bgkMsRho_pos hε) hw, mul_pos (bgkMsPress_pos hε) hw,
    mul_pos (bgkMsKurt_pos hε) hw⟩

/-- Strict conservative realizability of `bgkMsCons ε t x` for all `0 < ε` and `t, x : ℝ`. -/
theorem bgkMsCons_isRealizableCons {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    IsRealizableCons (bgkMsCons ε t x) := by
  rw [bgkMsCons_def, isRealizableCons_primToCons_iff]
  exact bgkMsPrim_isRealizablePrim hε t x

/-- For `0 < ε`, the manufactured solution is everywhere out of Maxwell–Boltzmann equilibrium. -/
theorem bgkMsPrim_noneq {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    bgkPrimSource (bgkMsPrim ε t x) ≠ 0 := by
  intro h0
  have h3 := congrFun h0 3
  simp only [bgkPrimSource_apply, bgkMsPrim_apply, Pi.zero_apply, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, neg_eq_zero, mul_eq_zero] at h3
  rcases h3 with hh | hw
  · rw [bgkMsHeat_def, div_eq_zero_iff] at hh
    rcases hh with hnum | hden
    · linarith
    · have : 0 < 128 * (1 + 2 * ε) ^ 2 := by positivity
      linarith
  · exact (bgkMsWave_pos t x).ne' hw

/-- Fourth central moment of `bgkMsPrim ε t x` equals `bgkMsFourth ε * bgkMsWave t x`. -/
theorem bgkMsFourth_identity {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    fourthCentralOfPrim (bgkMsPrim ε t x) = bgkMsFourth ε * bgkMsWave t x := by
  have hρ := (bgkMsRho_pos hε).ne'
  have hp := (bgkMsPress_pos hε).ne'
  have hw := (bgkMsWave_pos t x).ne'
  rw [fourthCentralOfPrim_apply]
  simp only [bgkMsPrim_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  rw [bgkMsKurt_def]
  field_simp [hρ, hp, hw]
  ring

private lemma hasDerivAt_bgkMsWave_t (t x : ℝ) :
    HasDerivAt (fun s ↦ bgkMsWave s x)
      (2 * Real.pi * Real.sqrt Real.pi * Real.sin (2 * Real.pi * (t - x))) t := by
  have hθ : HasDerivAt (fun s ↦ 2 * Real.pi * (s - x)) (2 * Real.pi) t := by
    simpa using ((hasDerivAt_id t).sub_const x).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun s ↦ 2 - Real.cos (2 * Real.pi * (s - x)))
      (2 * Real.pi * Real.sin (2 * Real.pi * (t - x))) t := by
    have hd := ((Real.hasDerivAt_cos _).comp t hθ).const_sub 2
    refine hd.congr_deriv ?_; ring
  refine (hcos.const_mul (Real.sqrt Real.pi)).congr_deriv ?_
  ring

private lemma hasDerivAt_bgkMsWave_x (t x : ℝ) :
    HasDerivAt (fun y ↦ bgkMsWave t y)
      (-(2 * Real.pi * Real.sqrt Real.pi * Real.sin (2 * Real.pi * (t - x)))) x := by
  have hθ : HasDerivAt (fun y ↦ 2 * Real.pi * (t - y)) (-(2 * Real.pi)) x := by
    simpa [mul_neg_one] using ((hasDerivAt_id x).const_sub t).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun y ↦ 2 - Real.cos (2 * Real.pi * (t - y)))
      (-(2 * Real.pi * Real.sin (2 * Real.pi * (t - x)))) x := by
    have hd := ((Real.hasDerivAt_cos _).comp x hθ).const_sub 2
    refine hd.congr_deriv ?_; ring
  refine (hcos.const_mul (Real.sqrt Real.pi)).congr_deriv ?_
  ring

private lemma primToCons_scale {ρ u p h k r φ : ℝ} (hρ : ρ ≠ 0) (hp : p ≠ 0) (hφ : φ ≠ 0)
    (hr : r = p ^ 2 / ρ + h ^ 2 / p + k) (i : Fin 5) :
    primToCons ![ρ * φ, u, p * φ, h * φ, k * φ] i =
      ![ρ, ρ * u, ρ * u ^ 2 + p, ρ * u ^ 3 + 3 * p * u + h,
        ρ * u ^ 4 + 6 * p * u ^ 2 + 4 * h * u + r] i * φ := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [primToCons_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  · ring
  · ring
  · ring
  · rw [hr]; field_simp [hρ, hp, hφ]

private lemma hyqmomFlux_primToCons_scale {ρ u p h k r φ : ℝ} (hρ : ρ ≠ 0) (hp : p ≠ 0)
    (hφ : φ ≠ 0) (hr : r = p ^ 2 / ρ + h ^ 2 / p + k) (i : Fin 5) :
    hyqmomFlux (primToCons ![ρ * φ, u, p * φ, h * φ, k * φ]) i =
      ![ρ * u, ρ * u ^ 2 + p, ρ * u ^ 3 + 3 * p * u + h,
        ρ * u ^ 4 + 6 * p * u ^ 2 + 4 * h * u + r,
        ρ * u ^ 5 + 10 * p * u ^ 3 + 10 * h * u ^ 2 + 5 * r * u +
          2 * h * r / p - h ^ 3 / p ^ 2] i * φ := by
  have hρ' : ![ρ * φ, u, p * φ, h * φ, k * φ] 0 ≠ 0 := mul_ne_zero hρ hφ
  have hp' : ![ρ * φ, u, p * φ, h * φ, k * φ] 2 ≠ 0 := mul_ne_zero hp hφ
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · exact primToCons_scale hρ hp hφ hr 1
  · exact primToCons_scale hρ hp hφ hr 2
  · exact primToCons_scale hρ hp hφ hr 3
  · exact primToCons_scale hρ hp hφ hr 4
  · rw [hyqmomFlux_apply]
    simp only [Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    rw [hyqmomClosureM5Cons_primToCons hρ' hp', hyqmomClosureM5Prim_def, fourthCentralOfPrim_apply]
    have hr' : (p * φ) ^ 2 / (ρ * φ) + (h * φ) ^ 2 / (p * φ) + k * φ = r * φ := by
      rw [hr]; field_simp [hρ, hp, hφ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    rw [hr']
    field_simp [hp, hφ]

private lemma bgkConsSource_primToCons_scale {ρ u p h k r φ : ℝ} (hρ : ρ ≠ 0) (hp : p ≠ 0)
    (hφ : φ ≠ 0) (hr : r = p ^ 2 / ρ + h ^ 2 / p + k) (i : Fin 5) :
    bgkConsSource (primToCons ![ρ * φ, u, p * φ, h * φ, k * φ]) i =
      ![0, 0, 0, -h, -r + 3 * p ^ 2 / ρ - 4 * u * h] i * φ := by
  have hρ' : ![ρ * φ, u, p * φ, h * φ, k * φ] 0 ≠ 0 := mul_ne_zero hρ hφ
  have hp' : ![ρ * φ, u, p * φ, h * φ, k * φ] 2 ≠ 0 := mul_ne_zero hp hφ
  rw [bgkConsSource_primToCons hρ' hp']
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [bgkConsSourceOfPrim_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
  · ring
  · ring
  · ring
  · ring
  · have hk : k = r - p ^ 2 / ρ - h ^ 2 / p := by linarith [hr]
    rw [hk]; field_simp [hρ, hp, hφ]; ring

private lemma bgkMs_coeff_adv_eq {ε : ℝ} (hε : 0 < ε) (i : Fin 5) :
    let ρ := bgkMsRho ε; let u := bgkMsVel ε; let p := bgkMsPress ε
    let h := bgkMsHeat ε; let r := bgkMsFourth ε
    2 * (![ρ, ρ * u, ρ * u ^ 2 + p, ρ * u ^ 3 + 3 * p * u + h,
        ρ * u ^ 4 + 6 * p * u ^ 2 + 4 * h * u + r] i -
      ![ρ * u, ρ * u ^ 2 + p, ρ * u ^ 3 + 3 * p * u + h,
        ρ * u ^ 4 + 6 * p * u ^ 2 + 4 * h * u + r,
        ρ * u ^ 5 + 10 * p * u ^ 3 + 10 * h * u ^ 2 + 5 * r * u +
          2 * h * r / p - h ^ 3 / p ^ 2] i) =
      ![bgkMsA1 ε, bgkMsA2 ε, bgkMsA3 ε, bgkMsA4 ε, bgkMsA7 ε] i := by
  have h1 : 1 + ε ≠ 0 := by linarith
  have h2 : 1 + 2 * ε ≠ 0 := by linarith
  have h4 : 4 + 8 * ε ≠ 0 := by linarith
  have h33 : 2 + 33 * (ε + ε ^ 2) ≠ 0 := by positivity
  have h33' : 2 + 33 * ε * (1 + ε) ≠ 0 := by positivity
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [bgkMsRho_def, bgkMsVel_def, bgkMsPress_def, bgkMsHeat_def, bgkMsFourth_def,
      bgkMsA1_def, bgkMsA2_def, bgkMsA3_def, bgkMsA4_def, bgkMsA7_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons] <;>
    field_simp [h1, h2, h4, h33, h33'] <;> ring

private lemma bgkMs_coeff_src_eq {ε : ℝ} (hε : 0 < ε) (i : Fin 5) :
    let ρ := bgkMsRho ε; let u := bgkMsVel ε; let p := bgkMsPress ε
    let h := bgkMsHeat ε; let r := bgkMsFourth ε
    (1 / ε) * ![0, 0, 0, -h, -r + 3 * p ^ 2 / ρ - 4 * u * h] i +
      ![0, 0, 0, bgkMsA5 ε, bgkMsA6 ε] i = 0 := by
  have h1 : 1 + ε ≠ 0 := by linarith
  have h2 : 1 + 2 * ε ≠ 0 := by linarith
  have h4 : 4 + 8 * ε ≠ 0 := by linarith
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [bgkMsRho_def, bgkMsVel_def, bgkMsPress_def, bgkMsHeat_def, bgkMsFourth_def,
      bgkMsA5_def, bgkMsA6_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  · simp
  · simp
  · simp
  · field_simp [hε.ne', h2]; ring
  · field_simp [hε.ne', h1, h2, h4]; ring

/-- `bgkMsCons` solves the augmented conservative HyQMOM–BGK PDE for all `0 < ε`. -/
theorem bgkMsCons_solves_pde {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ bgkMsCons ε s x) t ∧
      DifferentiableAt ℝ (fun y ↦ hyqmomFlux (bgkMsCons ε t y)) x ∧
      deriv (fun s ↦ bgkMsCons ε s x) t +
        deriv (fun y ↦ hyqmomFlux (bgkMsCons ε t y)) x =
        (1 / ε) • bgkConsSource (bgkMsCons ε t x) + bgkMsSource ε t x := by
  have hρ := (bgkMsRho_pos hε).ne'
  have hp := (bgkMsPress_pos hε).ne'
  have hr : bgkMsFourth ε =
      bgkMsPress ε ^ 2 / bgkMsRho ε + bgkMsHeat ε ^ 2 / bgkMsPress ε + bgkMsKurt ε := by
    rw [bgkMsKurt_def]; ring
  let qC : Fin 5 → ℝ := ![bgkMsRho ε, bgkMsRho ε * bgkMsVel ε,
    bgkMsRho ε * bgkMsVel ε ^ 2 + bgkMsPress ε,
    bgkMsRho ε * bgkMsVel ε ^ 3 + 3 * bgkMsPress ε * bgkMsVel ε + bgkMsHeat ε,
    bgkMsRho ε * bgkMsVel ε ^ 4 + 6 * bgkMsPress ε * bgkMsVel ε ^ 2 +
      4 * bgkMsHeat ε * bgkMsVel ε + bgkMsFourth ε]
  let fC : Fin 5 → ℝ := ![bgkMsRho ε * bgkMsVel ε,
    bgkMsRho ε * bgkMsVel ε ^ 2 + bgkMsPress ε,
    bgkMsRho ε * bgkMsVel ε ^ 3 + 3 * bgkMsPress ε * bgkMsVel ε + bgkMsHeat ε,
    bgkMsRho ε * bgkMsVel ε ^ 4 + 6 * bgkMsPress ε * bgkMsVel ε ^ 2 +
      4 * bgkMsHeat ε * bgkMsVel ε + bgkMsFourth ε,
    bgkMsRho ε * bgkMsVel ε ^ 5 + 10 * bgkMsPress ε * bgkMsVel ε ^ 3 +
      10 * bgkMsHeat ε * bgkMsVel ε ^ 2 + 5 * bgkMsFourth ε * bgkMsVel ε +
      2 * bgkMsHeat ε * bgkMsFourth ε / bgkMsPress ε - bgkMsHeat ε ^ 3 / bgkMsPress ε ^ 2]
  have hq_eq : ∀ s y : ℝ, bgkMsCons ε s y = fun i ↦ qC i * bgkMsWave s y := fun s y ↦ by
    ext i; rw [bgkMsCons_def, bgkMsPrim_def]
    exact primToCons_scale hρ hp (bgkMsWave_pos s y).ne' hr i
  have hf_eq : ∀ s y : ℝ, hyqmomFlux (bgkMsCons ε s y) = fun i ↦ fC i * bgkMsWave s y :=
    fun s y ↦ by
      ext i; rw [bgkMsCons_def, bgkMsPrim_def]
      exact hyqmomFlux_primToCons_scale hρ hp (bgkMsWave_pos s y).ne' hr i
  have hdt : HasFDerivAt (fun s ↦ bgkMsCons ε s x) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (fun i ↦ qC i * (2 * Real.pi * Real.sqrt Real.pi * Real.sin (2 * Real.pi * (t - x)))))
      t := by
    rw [show (fun s ↦ bgkMsCons ε s x) = fun s i ↦ qC i * bgkMsWave s x from
      funext fun s ↦ hq_eq s x]
    exact hasFDerivAt_fin5 fun i ↦ (hasDerivAt_bgkMsWave_t t x).const_mul (qC i)
  have hdx : HasFDerivAt (fun y ↦ hyqmomFlux (bgkMsCons ε t y))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fun i ↦
        fC i * (-(2 * Real.pi * Real.sqrt Real.pi * Real.sin (2 * Real.pi * (t - x)))))) x := by
    rw [show (fun y ↦ hyqmomFlux (bgkMsCons ε t y)) = fun y i ↦ fC i * bgkMsWave t y from
      funext fun y ↦ hf_eq t y]
    exact hasFDerivAt_fin5 fun i ↦ (hasDerivAt_bgkMsWave_x t x).const_mul (fC i)
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [(hasDerivAt_fin5 hdt).deriv, (hasDerivAt_fin5 hdx).deriv]
  ext i
  have hs : bgkConsSource (bgkMsCons ε t x) i =
      ![0, 0, 0, -bgkMsHeat ε,
        -bgkMsFourth ε + 3 * bgkMsPress ε ^ 2 / bgkMsRho ε -
          4 * bgkMsVel ε * bgkMsHeat ε] i * bgkMsWave t x := by
    rw [bgkMsCons_def, bgkMsPrim_def]
    exact bgkConsSource_primToCons_scale hρ hp (bgkMsWave_pos t x).ne' hr i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs, bgkMsSource_apply]
  have hadv := bgkMs_coeff_adv_eq hε i
  have hsrc := bgkMs_coeff_src_eq hε i
  dsimp only at hadv hsrc
  have hlhs : qC i * (2 * Real.pi * Real.sqrt Real.pi * Real.sin (2 * Real.pi * (t - x))) +
      fC i * -(2 * Real.pi * Real.sqrt Real.pi * Real.sin (2 * Real.pi * (t - x))) =
      (2 * (qC i - fC i)) * (Real.pi * Real.sqrt Real.pi * Real.sin (2 * Real.pi * (t - x))) := by
    ring
  rw [hlhs, hadv]
  have hrhs_coeff : (1 / ε) * (![0, 0, 0, -bgkMsHeat ε,
      -bgkMsFourth ε + 3 * bgkMsPress ε ^ 2 / bgkMsRho ε - 4 * bgkMsVel ε * bgkMsHeat ε] i *
      bgkMsWave t x) + bgkMsWave t x * ![0, 0, 0, bgkMsA5 ε, bgkMsA6 ε] i = 0 := by
    calc _ = ((1 / ε) * ![0, 0, 0, -bgkMsHeat ε,
            -bgkMsFourth ε + 3 * bgkMsPress ε ^ 2 / bgkMsRho ε -
              4 * bgkMsVel ε * bgkMsHeat ε] i +
          ![0, 0, 0, bgkMsA5 ε, bgkMsA6 ε] i) * bgkMsWave t x := by ring
      _ = 0 := by rw [hsrc, zero_mul]
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons] at hrhs_coeff ⊢
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

private lemma hasFDerivAt_bgkMsPrim_t {ε : ℝ} (t x : ℝ) :
    HasFDerivAt (fun s ↦ bgkMsPrim ε s x)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (fun i ↦ ![bgkMsRho ε, 0, bgkMsPress ε, bgkMsHeat ε, bgkMsKurt ε] i *
          (2 * Real.pi * Real.sqrt Real.pi * Real.sin (2 * Real.pi * (t - x))))) t := by
  refine hasFDerivAt_fin5 fun i ↦ ?_
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · simpa [bgkMsPrim_apply] using (hasDerivAt_bgkMsWave_t t x).const_mul (bgkMsRho ε)
  · simpa [bgkMsPrim_apply] using hasDerivAt_const t (bgkMsVel ε)
  · simpa [bgkMsPrim_apply] using (hasDerivAt_bgkMsWave_t t x).const_mul (bgkMsPress ε)
  · simpa [bgkMsPrim_apply] using (hasDerivAt_bgkMsWave_t t x).const_mul (bgkMsHeat ε)
  · simpa [bgkMsPrim_apply] using (hasDerivAt_bgkMsWave_t t x).const_mul (bgkMsKurt ε)

private lemma hasFDerivAt_bgkMsPrim_x {ε : ℝ} (t x : ℝ) :
    HasFDerivAt (fun y ↦ bgkMsPrim ε t y)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (fun i ↦ ![bgkMsRho ε, 0, bgkMsPress ε, bgkMsHeat ε, bgkMsKurt ε] i *
          (-(2 * Real.pi * Real.sqrt Real.pi * Real.sin (2 * Real.pi * (t - x)))))) x := by
  refine hasFDerivAt_fin5 fun i ↦ ?_
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · simpa [bgkMsPrim_apply] using (hasDerivAt_bgkMsWave_x t x).const_mul (bgkMsRho ε)
  · simpa [bgkMsPrim_apply] using hasDerivAt_const x (bgkMsVel ε)
  · simpa [bgkMsPrim_apply] using (hasDerivAt_bgkMsWave_x t x).const_mul (bgkMsPress ε)
  · simpa [bgkMsPrim_apply] using (hasDerivAt_bgkMsWave_x t x).const_mul (bgkMsHeat ε)
  · simpa [bgkMsPrim_apply] using (hasDerivAt_bgkMsWave_x t x).const_mul (bgkMsKurt ε)

/-- `bgkMsPrim` solves the augmented primitive HyQMOM–BGK PDE for all `0 < ε`, deduced from
`bgkMsCons_solves_pde` via the similarity and source-similarity identities. -/
theorem bgkMsPrim_solves_pde {ε : ℝ} (hε : 0 < ε) (t x : ℝ) :
    DifferentiableAt ℝ (fun s ↦ bgkMsPrim ε s x) t ∧
      DifferentiableAt ℝ (fun y ↦ bgkMsPrim ε t y) x ∧
      deriv (fun s ↦ bgkMsPrim ε s x) t +
        hyqmomPrimMatrix (bgkMsPrim ε t x) *ᵥ deriv (fun y ↦ bgkMsPrim ε t y) x =
        (1 / ε) • bgkPrimSource (bgkMsPrim ε t x) +
          (hyqmomPrimToConsJac (bgkMsPrim ε t x))⁻¹ *ᵥ bgkMsSource ε t x := by
  have hreal := bgkMsPrim_isRealizablePrim hε t x
  have hρ : bgkMsPrim ε t x 0 ≠ 0 := hreal.1.ne'
  have hp : bgkMsPrim ε t x 2 ≠ 0 := hreal.2.1.ne'
  have hpt := hasFDerivAt_bgkMsPrim_t (ε := ε) t x
  have hpx := hasFDerivAt_bgkMsPrim_x (ε := ε) t x
  refine ⟨hpt.differentiableAt, hpx.differentiableAt, ?_⟩
  have hct := (hasDerivAt_fin5
    (hasFDerivAt_primToCons_comp (α := fun s ↦ bgkMsPrim ε s x) hρ hp hpt)).deriv
  have hcx := (hasDerivAt_fin5
    (hasFDerivAt_hyqmomFlux_primToCons_comp (α := fun y ↦ bgkMsPrim ε t y) hρ hp hpx)).deriv
  rw [← (hasDerivAt_fin5 hpt).deriv] at hct
  rw [← (hasDerivAt_fin5 hpx).deriv] at hcx
  have hpde := (bgkMsCons_solves_pde hε t x).2.2
  simp only [bgkMsCons_def] at hpde
  rw [hct, hcx, ← Matrix.mulVec_add,
    ← hyqmomPrimToConsJac_mulVec_bgkPrimSource hρ hp] at hpde
  have hinv := congrArg (fun v ↦ (hyqmomPrimToConsJac (bgkMsPrim ε t x))⁻¹ *ᵥ v) hpde
  rw [inv_mulVec_cancel_hyqmomPrimToConsJac hρ, Matrix.mulVec_add, Matrix.mulVec_smul,
    inv_mulVec_cancel_hyqmomPrimToConsJac hρ] at hinv
  exact hinv

end ManufacturedBGKSolution

/-! ### 4. BGK Sod Shock Tube Initial Data (§8.2) -/

section BGKSodShockData

/-- BGK Sod shock tube initial primitive state `(8.4)` (`examples_bgk.tex:104-108`). -/
def bgkShockInitPrim (x : ℝ) : Fin 5 → ℝ :=
  if x < 0 then ![1, 0, 1, 0, 2] else ![1 / 8, 0, 1 / 10, 0, 4 / 25]

theorem bgkShockInitPrim_def (x : ℝ) :
    bgkShockInitPrim x =
      if x < 0 then ![1, 0, 1, 0, 2] else ![1 / 8, 0, 1 / 10, 0, 4 / 25] := by rfl

@[simp, grind =] theorem bgkShockInitPrim_apply (x : ℝ) (i : Fin 5) :
    bgkShockInitPrim x i =
      if x < 0 then ![1, 0, 1, 0, 2] i else ![1 / 8, 0, 1 / 10, 0, 4 / 25] i := by
  rw [bgkShockInitPrim_def]; split_ifs <;> rfl

/-- Strict primitive and conservative realizability of `bgkShockInitPrim x` for all `x : ℝ`. -/
theorem bgkShockInitPrim_isRealizable (x : ℝ) :
    IsRealizablePrim (bgkShockInitPrim x) ∧
      IsRealizableCons (primToCons (bgkShockInitPrim x)) := by
  have hprim : IsRealizablePrim (bgkShockInitPrim x) := by
    rw [isRealizablePrim_iff, bgkShockInitPrim_apply, bgkShockInitPrim_apply,
      bgkShockInitPrim_apply]
    split_ifs <;> norm_num
  exact ⟨hprim, (isRealizableCons_primToCons_iff _).mpr hprim⟩

/-- BGK Sod shock tube initial data lies in Maxwell–Boltzmann equilibrium everywhere. -/
theorem bgkShockInitPrim_equilibrium (x : ℝ) :
    bgkPrimSource (bgkShockInitPrim x) = 0 ∧
      bgkConsSource (primToCons (bgkShockInitPrim x)) = 0 := by
  have hreal := (bgkShockInitPrim_isRealizable x).1
  have hprim : bgkPrimSource (bgkShockInitPrim x) = 0 := by
    rw [bgkPrimSource_eq_zero_iff, bgkShockInitPrim_apply, bgkShockInitPrim_apply,
      bgkShockInitPrim_apply, bgkShockInitPrim_apply]
    split_ifs <;> norm_num
  have hcons : bgkConsSource (primToCons (bgkShockInitPrim x)) = 0 := by
    rw [← hyqmomPrimToConsJac_mulVec_bgkPrimSource hreal.1.ne' hreal.2.1.ne', hprim,
      Matrix.mulVec_zero]
  exact ⟨hprim, hcons⟩

end BGKSodShockData

end Papers.arxiv_2111_03709

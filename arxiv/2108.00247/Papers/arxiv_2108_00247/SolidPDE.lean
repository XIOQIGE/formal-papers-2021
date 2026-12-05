module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00247.SolidStructure

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Differential Equation, Reproducing Kernel, and Projections on the Solid Paraboloid

This module formalizes Proposition 4.2 (`\label{eq:diff-eqnVV}`, `main.tex:1148--1206`) and
the reproducing, partial-sum, and orthogonal projection kernels (`main.tex:1208--1215, 1246--1253,
1279--1281, 1304--1318`) of Yuan Xu, *Fourier orthogonal series on a paraboloid*
(`arXiv:2108.00247v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_00247.solidParaboloidPolyDiffOp`,
  `Papers.arxiv_2108_00247.solidParaboloidSmoothDiffOp`, and
  `Papers.arxiv_2108_00247.eval_solidParaboloidPolyDiffOp_eq_smooth`: algebraic and smooth
  second-order differential operators on `ℝ^d × ℝ` and their polynomial evaluation bridge.
* `Papers.arxiv_2108_00247.solidEigenvalue`,
  `Papers.arxiv_2108_00247.solidBasis_pde`, and
  `Papers.arxiv_2108_00247.solidBasisFun_smooth_pde`: eigenfunction differential equation for
  `solidBasisPoly d 0 γ μ m n P` when `β = 0`, `1 ≤ d`, `-1 < γ`, `-1 / 2 < μ`, `m ≤ n`, and
  `P ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m`.
* `Papers.arxiv_2108_00247.solidEigenvalue_ne_of_ne` and
  `Papers.arxiv_2108_00247.exists_mem_solidOrthSubmodule_not_eigenfunction`: distinctness of
  eigenvalues across `m` and non-eigenfunction witness inside `solidOrthSubmodule d 0 γ μ n`.
* `Papers.arxiv_2108_00247.solidReprodKernel`, `solidReprodKernel_eq_sum_basis`,
  `continuous_solidReprodKernel`, `solidReprodKernel_eq_integral_zonalGegenbauerPoly`,
  `solidReprodKernel_zero_mu_eq_sum_zonalGegenbauerPoly`, `solidSumKernel`,
  `continuous_solidSumKernel`, `solidProj`, `solidProj_solidBasisFun`, and
  `integral_mul_solidSumKernel_eq_of_mem_solidPolyLeSubmodule`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_00247

open Finset MeasureTheory Metric Set
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

/-! ## Second-Order Differential Equation on the Solid Paraboloid (Proposition 4.2) -/

/-- Algebraic second-order differential operator of Proposition 4.2 (`main.tex:1151-1156`) on
`MvPolynomial (Fin d ⊕ Unit) ℝ`. -/
def solidParaboloidPolyDiffOp (d : ℕ) (γ μ : ℝ) :
    MvPolynomial (Fin d ⊕ Unit) ℝ →ₗ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
  let T : MvPolynomial (Fin d ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
  let dT : MvPolynomial (Fin d ⊕ Unit) ℝ →ₗ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
    (MvPolynomial.pderiv (Sum.inr ()) :
      Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ) (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap
  let eulerX : MvPolynomial (Fin d ⊕ Unit) ℝ →ₗ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
    ∑ i : Fin d, LinearMap.mulLeft ℝ (MvPolynomial.X (Sum.inl i)) ∘ₗ
      (MvPolynomial.pderiv (Sum.inl i) :
        Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ) (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap
  let lapX : MvPolynomial (Fin d ⊕ Unit) ℝ →ₗ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
    ∑ i : Fin d,
      (MvPolynomial.pderiv (Sum.inl i) :
        Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ)
          (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap ∘ₗ
      (MvPolynomial.pderiv (Sum.inl i) :
        Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ) (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap
  LinearMap.mulLeft ℝ (T * (1 - T)) ∘ₗ dT ∘ₗ dT +
    LinearMap.mulLeft ℝ (1 - T) ∘ₗ eulerX ∘ₗ dT +
    ((1 / 4 : ℝ) • LinearMap.mulLeft ℝ (1 - T)) ∘ₗ lapX +
    ((μ + ((d : ℝ) + 1) / 2) • LinearMap.mulLeft ℝ (1 - T)) ∘ₗ dT -
    ((γ + 1) / 2) • ((2 : ℝ) • LinearMap.mulLeft ℝ T ∘ₗ dT + eulerX)

/-- Definitional unfolding of `solidParaboloidPolyDiffOp`. -/
theorem solidParaboloidPolyDiffOp_def (d : ℕ) (γ μ : ℝ) :
    solidParaboloidPolyDiffOp d γ μ =
      let T : MvPolynomial (Fin d ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())
      let dT : MvPolynomial (Fin d ⊕ Unit) ℝ →ₗ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
        (MvPolynomial.pderiv (Sum.inr ()) :
          Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ)
            (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap
      let eulerX : MvPolynomial (Fin d ⊕ Unit) ℝ →ₗ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
        ∑ i : Fin d, LinearMap.mulLeft ℝ (MvPolynomial.X (Sum.inl i)) ∘ₗ
          (MvPolynomial.pderiv (Sum.inl i) :
            Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ)
              (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap
      let lapX : MvPolynomial (Fin d ⊕ Unit) ℝ →ₗ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
        ∑ i : Fin d,
          (MvPolynomial.pderiv (Sum.inl i) :
            Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ)
              (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap ∘ₗ
          (MvPolynomial.pderiv (Sum.inl i) :
            Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ)
              (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap
      LinearMap.mulLeft ℝ (T * (1 - T)) ∘ₗ dT ∘ₗ dT +
        LinearMap.mulLeft ℝ (1 - T) ∘ₗ eulerX ∘ₗ dT +
        ((1 / 4 : ℝ) • LinearMap.mulLeft ℝ (1 - T)) ∘ₗ lapX +
        ((μ + ((d : ℝ) + 1) / 2) • LinearMap.mulLeft ℝ (1 - T)) ∘ₗ dT -
        ((γ + 1) / 2) • ((2 : ℝ) • LinearMap.mulLeft ℝ T ∘ₗ dT + eulerX) := by
  rfl

/-- Application formula for `solidParaboloidPolyDiffOp`. -/
theorem solidParaboloidPolyDiffOp_apply (d : ℕ) (γ μ : ℝ)
    (u : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    solidParaboloidPolyDiffOp d γ μ u =
      MvPolynomial.X (Sum.inr ()) * (1 - MvPolynomial.X (Sum.inr ())) *
          MvPolynomial.pderiv (Sum.inr ()) (MvPolynomial.pderiv (Sum.inr ()) u) +
        (1 - MvPolynomial.X (Sum.inr ())) *
          ∑ i : Fin d, MvPolynomial.X (Sum.inl i) *
            MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inr ()) u) +
        (1 / 4 : ℝ) • ((1 - MvPolynomial.X (Sum.inr ())) *
          ∑ i : Fin d, MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inl i) u)) +
        (μ + ((d : ℝ) + 1) / 2) •
          ((1 - MvPolynomial.X (Sum.inr ())) * MvPolynomial.pderiv (Sum.inr ()) u) -
        ((γ + 1) / 2) •
          ((2 : ℝ) • (MvPolynomial.X (Sum.inr ()) * MvPolynomial.pderiv (Sum.inr ()) u) +
            ∑ i : Fin d, MvPolynomial.X (Sum.inl i) * MvPolynomial.pderiv (Sum.inl i) u) := by
  rw [solidParaboloidPolyDiffOp_def]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.mulLeft_apply, LinearMap.sum_apply, Derivation.coeFn_coe, mul_assoc]

/-- Smooth second-order differential operator of Proposition 4.2 (`main.tex:1151-1156`) on
`EuclideanSpace ℝ (Fin d) × ℝ`. -/
def solidParaboloidSmoothDiffOp (d : ℕ) (γ μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  p.2 * (1 - p.2) * deriv (fun s ↦ deriv (fun r ↦ u (p.1, r)) s) p.2 +
    (1 - p.2) * fderiv ℝ (fun y ↦ deriv (fun s ↦ u (y, s)) p.2) p.1 p.1 +
    (1 / 4 : ℝ) * (1 - p.2) * Laplacian.laplacian (fun y ↦ u (y, p.2)) p.1 +
    (μ + ((d : ℝ) + 1) / 2) * (1 - p.2) * deriv (fun s ↦ u (p.1, s)) p.2 -
    ((γ + 1) / 2) * (2 * p.2 * deriv (fun s ↦ u (p.1, s)) p.2 +
      fderiv ℝ (fun y ↦ u (y, p.2)) p.1 p.1)

/-- Unapplied definitional unfolding of `solidParaboloidSmoothDiffOp`. -/
theorem solidParaboloidSmoothDiffOp_def (d : ℕ) (γ μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    solidParaboloidSmoothDiffOp d γ μ u = fun p ↦
      p.2 * (1 - p.2) * deriv (fun s ↦ deriv (fun r ↦ u (p.1, r)) s) p.2 +
        (1 - p.2) * fderiv ℝ (fun y ↦ deriv (fun s ↦ u (y, s)) p.2) p.1 p.1 +
        (1 / 4 : ℝ) * (1 - p.2) * Laplacian.laplacian (fun y ↦ u (y, p.2)) p.1 +
        (μ + ((d : ℝ) + 1) / 2) * (1 - p.2) * deriv (fun s ↦ u (p.1, s)) p.2 -
        ((γ + 1) / 2) * (2 * p.2 * deriv (fun s ↦ u (p.1, s)) p.2 +
          fderiv ℝ (fun y ↦ u (y, p.2)) p.1 p.1) := by
  rfl

/-- Application formula for `solidParaboloidSmoothDiffOp`. -/
theorem solidParaboloidSmoothDiffOp_apply (d : ℕ) (γ μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    solidParaboloidSmoothDiffOp d γ μ u p =
      p.2 * (1 - p.2) * deriv (fun s ↦ deriv (fun r ↦ u (p.1, r)) s) p.2 +
        (1 - p.2) * fderiv ℝ (fun y ↦ deriv (fun s ↦ u (y, s)) p.2) p.1 p.1 +
        (1 / 4 : ℝ) * (1 - p.2) * Laplacian.laplacian (fun y ↦ u (y, p.2)) p.1 +
        (μ + ((d : ℝ) + 1) / 2) * (1 - p.2) * deriv (fun s ↦ u (p.1, s)) p.2 -
        ((γ + 1) / 2) * (2 * p.2 * deriv (fun s ↦ u (p.1, s)) p.2 +
          fderiv ℝ (fun y ↦ u (y, p.2)) p.1 p.1) := by
  rfl

private def toPolyT {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial (Fin d ⊕ Unit) ℝ →ₐ[ℝ] ℝ[X] :=
  MvPolynomial.aeval (Sum.elim (fun i ↦ Polynomial.C (x i)) (fun _ ↦ Polynomial.X))

private lemma eval_toPolyT {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (P : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    (toPolyT x P).eval s = MvPolynomial.eval (Sum.elim (⇑x) (fun _ ↦ s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [toPolyT]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.eval_mul, hp, MvPolynomial.eval_mul]
    cases j with
    | inl i => simp [toPolyT]
    | inr u => simp [toPolyT]

private lemma derivative_toPolyT {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (P : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    (toPolyT x P).derivative = toPolyT x (MvPolynomial.pderiv (Sum.inr ()) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [toPolyT]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, MvPolynomial.pderiv_mul, map_add, map_mul,
      map_mul]
    cases j with
    | inl i => simp [toPolyT, MvPolynomial.pderiv_X]
    | inr u =>
      simp only [toPolyT, MvPolynomial.aeval_X, Sum.elim_inr, Polynomial.derivative_X, mul_one,
        MvPolynomial.pderiv_X, Pi.single_apply, ite_true, map_one]

private lemma deriv_eval_solid {d : ℕ} (P : MvPolynomial (Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    deriv (fun s : ℝ ↦ MvPolynomial.eval (Sum.elim (⇑x) (fun _ ↦ s)) P) t =
      MvPolynomial.eval (Sum.elim (⇑x) (fun _ ↦ t)) (MvPolynomial.pderiv (Sum.inr ()) P) := by
  have hfun : (fun s : ℝ ↦ MvPolynomial.eval (Sum.elim (⇑x) (fun _ ↦ s)) P) =
      fun s ↦ (toPolyT x P).eval s := funext fun s ↦ (eval_toPolyT x s P).symm
  rw [hfun, (toPolyT x P).hasDerivAt t |>.deriv, derivative_toPolyT, eval_toPolyT]

private def toPolyX {d : ℕ} (t : ℝ) :
    MvPolynomial (Fin d ⊕ Unit) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  MvPolynomial.aeval (Sum.elim (fun i ↦ MvPolynomial.X i) (fun _ ↦ MvPolynomial.C t))

private lemma eval_toPolyX {d : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (P : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    MvPolynomial.eval (⇑y) (toPolyX t P) = MvPolynomial.eval (Sum.elim (⇑y) (fun _ ↦ t)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [toPolyX]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp]
    cases j with
    | inl i => simp [toPolyX]
    | inr u => simp [toPolyX]

private lemma pderiv_toPolyX {d : ℕ} (t : ℝ) (i : Fin d)
    (P : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    MvPolynomial.pderiv i (toPolyX t P) = toPolyX t (MvPolynomial.pderiv (Sum.inl i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [toPolyX]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp]
    cases j with
    | inl k =>
      by_cases hki : k = i <;>
        simp [toPolyX, MvPolynomial.pderiv_X, hki]
    | inr u => simp [toPolyX, MvPolynomial.pderiv_X]

private lemma fderiv_eval_solid {d : ℕ} (P : MvPolynomial (Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
        MvPolynomial.eval (Sum.elim (⇑y) (fun _ ↦ t)) P) x x =
      MvPolynomial.eval (Sum.elim (⇑x) (fun _ ↦ t))
        (∑ i : Fin d, MvPolynomial.X (Sum.inl i) * MvPolynomial.pderiv (Sum.inl i) P) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        MvPolynomial.eval (Sum.elim (⇑y) (fun _ ↦ t)) P) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (⇑y) (toPolyX t P) :=
    funext fun y ↦ (eval_toPolyX t y P).symm
  rw [hfun, UnitBallJacobi.fderiv_eval_euclidean_self_eq_eulerDeriv,
    UnitBallJacobi.eulerDeriv_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, pderiv_toPolyX, eval_toPolyX, MvPolynomial.eval_X, MvPolynomial.eval_X,
    Sum.elim_inl]

private lemma laplacian_eval_solid {d : ℕ} (P : MvPolynomial (Fin d ⊕ Unit) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦
        MvPolynomial.eval (Sum.elim (⇑y) (fun _ ↦ t)) P) x =
      MvPolynomial.eval (Sum.elim (⇑x) (fun _ ↦ t))
        (∑ i : Fin d, MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inl i) P)) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        MvPolynomial.eval (Sum.elim (⇑y) (fun _ ↦ t)) P) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (⇑y) (toPolyX t P) :=
    funext fun y ↦ (eval_toPolyX t y P).symm
  rw [hfun, MvPolynomial.laplacian_eval_euclidean]
  dsimp only
  rw [MvPolynomial.laplacian_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_toPolyX, pderiv_toPolyX, eval_toPolyX]

/-- Bridge equating polynomial evaluation of `solidParaboloidPolyDiffOp d γ μ u` to
`solidParaboloidSmoothDiffOp d γ μ` of the evaluation function on `EuclideanSpace ℝ (Fin d) × ℝ`.
-/
theorem eval_solidParaboloidPolyDiffOp_eq_smooth (d : ℕ) (γ μ : ℝ)
    (u : MvPolynomial (Fin d ⊕ Unit) ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    MvPolynomial.eval (Sum.elim (⇑p.1) (fun _ ↦ p.2)) (solidParaboloidPolyDiffOp d γ μ u) =
      solidParaboloidSmoothDiffOp d γ μ
        (fun q ↦ MvPolynomial.eval (Sum.elim (⇑q.1) (fun _ ↦ q.2)) u) p := by
  have hd2 : deriv (fun s ↦ deriv (fun r ↦
        MvPolynomial.eval (Sum.elim (⇑p.1) (fun _ ↦ r)) u) s) p.2 =
      MvPolynomial.eval (Sum.elim (⇑p.1) (fun _ ↦ p.2))
        (MvPolynomial.pderiv (Sum.inr ()) (MvPolynomial.pderiv (Sum.inr ()) u)) := by
    have hfun : (fun s ↦ deriv (fun r ↦ MvPolynomial.eval (Sum.elim (⇑p.1) (fun _ ↦ r)) u) s) =
        fun s ↦ MvPolynomial.eval (Sum.elim (⇑p.1) (fun _ ↦ s))
          (MvPolynomial.pderiv (Sum.inr ()) u) :=
      funext fun s ↦ deriv_eval_solid u p.1 s
    rw [hfun]; exact deriv_eval_solid _ p.1 p.2
  have hedt : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦
        MvPolynomial.eval (Sum.elim (⇑y) (fun _ ↦ s)) u) p.2) p.1 p.1 =
      MvPolynomial.eval (Sum.elim (⇑p.1) (fun _ ↦ p.2))
        (∑ i : Fin d, MvPolynomial.X (Sum.inl i) *
          MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inr ()) u)) := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦
          MvPolynomial.eval (Sum.elim (⇑y) (fun _ ↦ s)) u) p.2) =
        fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (Sum.elim (⇑y) (fun _ ↦ p.2))
          (MvPolynomial.pderiv (Sum.inr ()) u) :=
      funext fun y ↦ deriv_eval_solid u y p.2
    rw [hfun]; exact fderiv_eval_solid _ p.1 p.2
  rw [solidParaboloidPolyDiffOp_apply, solidParaboloidSmoothDiffOp_apply, hd2, hedt,
    deriv_eval_solid u p.1 p.2, fderiv_eval_solid u p.1 p.2, laplacian_eval_solid u p.1 p.2]
  simp only [map_sub, map_add, map_mul, map_one, MvPolynomial.smul_eval, MvPolynomial.eval_X,
    Sum.elim_inr]
  ring

/-- Eigenvalue `- (n (n + μ + γ + (d + 1)/2) - m (n + μ + (γ + d)/2))` of Proposition 4.2
(`main.tex:1156`). -/
def solidEigenvalue (d : ℕ) (γ μ : ℝ) (n m : ℕ) : ℝ :=
  -((n : ℝ) * ((n : ℝ) + μ + γ + ((d : ℝ) + 1) / 2) -
    (m : ℝ) * ((n : ℝ) + μ + (γ + (d : ℝ)) / 2))

/-- Definitional unfolding of `solidEigenvalue`. -/
theorem solidEigenvalue_def (d : ℕ) (γ μ : ℝ) (n m : ℕ) :
    solidEigenvalue d γ μ n m =
      -((n : ℝ) * ((n : ℝ) + μ + γ + ((d : ℝ) + 1) / 2) -
        (m : ℝ) * ((n : ℝ) + μ + (γ + (d : ℝ)) / 2)) := by
  rfl

@[simp]
theorem solidEigenvalue_apply (d : ℕ) (γ μ : ℝ) (n m : ℕ) :
    solidEigenvalue d γ μ n m =
      -((n : ℝ) * ((n : ℝ) + μ + γ + ((d : ℝ) + 1) / 2) -
        (m : ℝ) * ((n : ℝ) + μ + (γ + (d : ℝ)) / 2)) := by
  rfl

private def solidT {d : ℕ} : MvPolynomial (Fin d ⊕ Unit) ℝ := MvPolynomial.X (Sum.inr ())

private def solidDT (d : ℕ) :
    MvPolynomial (Fin d ⊕ Unit) ℝ →ₗ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
  (MvPolynomial.pderiv (Sum.inr ()) :
    Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ) (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap

private def solidEX (d : ℕ) :
    MvPolynomial (Fin d ⊕ Unit) ℝ →ₗ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
  ∑ i : Fin d, LinearMap.mulLeft ℝ (MvPolynomial.X (Sum.inl i)) ∘ₗ
    (MvPolynomial.pderiv (Sum.inl i) :
      Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ) (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap

private def solidLX (d : ℕ) :
    MvPolynomial (Fin d ⊕ Unit) ℝ →ₗ[ℝ] MvPolynomial (Fin d ⊕ Unit) ℝ :=
  ∑ i : Fin d,
    (MvPolynomial.pderiv (Sum.inl i) :
      Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ) (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap ∘ₗ
    (MvPolynomial.pderiv (Sum.inl i) :
      Derivation ℝ (MvPolynomial (Fin d ⊕ Unit) ℝ) (MvPolynomial (Fin d ⊕ Unit) ℝ)).toLinearMap

private lemma solidDT_apply (d : ℕ) (P : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    solidDT d P = MvPolynomial.pderiv (Sum.inr ()) P := rfl

private lemma solidEX_apply (d : ℕ) (P : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    solidEX d P =
      ∑ i : Fin d, MvPolynomial.X (Sum.inl i) * MvPolynomial.pderiv (Sum.inl i) P := by
  simp [solidEX]

private lemma solidLX_apply (d : ℕ) (P : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    solidLX d P =
      ∑ i : Fin d, MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inl i) P) := by
  simp [solidLX]

private lemma solidParaboloidPolyDiffOp_apply_ops (d : ℕ) (γ μ : ℝ)
    (u : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    solidParaboloidPolyDiffOp d γ μ u =
      solidT * (1 - solidT) * solidDT d (solidDT d u) +
        (1 - solidT) * solidEX d (solidDT d u) +
        (1 / 4 : ℝ) • ((1 - solidT) * solidLX d u) +
        (μ + ((d : ℝ) + 1) / 2) • ((1 - solidT) * solidDT d u) -
        ((γ + 1) / 2) • ((2 : ℝ) • (solidT * solidDT d u) + solidEX d u) := by
  rw [solidParaboloidPolyDiffOp_apply]
  simp only [solidT, solidDT_apply, solidEX_apply, solidLX_apply]

private lemma pderiv_solid_comm {d : ℕ} (s t : Fin d ⊕ Unit) (P : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    MvPolynomial.pderiv s (MvPolynomial.pderiv t P) =
      MvPolynomial.pderiv t (MvPolynomial.pderiv s P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, hp]
    split_ifs <;> simp_all

private lemma solidDT_solidEX_comm {d : ℕ} (P : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    solidDT d (solidEX d P) = solidEX d (solidDT d P) := by
  simp only [solidDT_apply, solidEX_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
    ite_eq_right_iff.mpr (by simp), zero_mul, zero_add, pderiv_solid_comm]

private lemma solidDT_aeval_T_pow {d : ℕ} (k : ℕ) :
    solidDT d ((1 - 2 * solidT (d := d)) ^ k) =
      (-2 : ℝ) • ((k : ℝ) • (1 - 2 * solidT (d := d)) ^ (k - 1)) := by
  have hderiv : MvPolynomial.pderiv (Sum.inr () : Fin d ⊕ Unit) (1 - 2 * solidT (d := d)) =
      -2 := by
    rw [← map_ofNat MvPolynomial.C 2]; simp [solidT, MvPolynomial.pderiv_X]
  induction k with
  | zero => simp [solidDT_apply]
  | succ k ih =>
    rw [pow_succ, solidDT_apply, MvPolynomial.pderiv_mul, ← solidDT_apply, ih, hderiv]
    cases k with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_smul, smul_zero, zero_mul, zero_add,
        Nat.sub_self, Nat.cast_one, one_smul, one_mul]
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg, map_ofNat, mul_one]
    | succ m =>
      rw [Nat.add_sub_cancel, show m + 1 + 1 - 1 = m + 1 by omega, pow_succ]
      simp only [Nat.cast_add, Nat.cast_one, Algebra.smul_def, MvPolynomial.algebraMap_eq,
        map_add, map_natCast, map_one, map_neg, map_ofNat]
      ring

private lemma solidDT_aeval_T {d : ℕ} (Q : ℝ[X]) :
    solidDT d (Polynomial.aeval (1 - 2 * solidT (d := d)) Q) =
      (-2 : ℝ) • Polynomial.aeval (1 - 2 * solidT (d := d)) Q.derivative := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow, map_sum, map_sum]
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
    Polynomial.derivative_C_mul_X_pow, ← MvPolynomial.smul_eq_C_mul, map_smul,
    solidDT_aeval_T_pow]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg, map_ofNat, map_natCast]
  ring

private lemma pderiv_inl_aeval_T_pow {d : ℕ} (i : Fin d) (k : ℕ) :
    MvPolynomial.pderiv (Sum.inl i) ((1 - 2 * solidT (d := d)) ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, MvPolynomial.pderiv_mul, ih, zero_mul, zero_add]
    have h0 : MvPolynomial.pderiv (Sum.inl i) (1 - 2 * solidT (d := d)) = 0 := by
      rw [← map_ofNat MvPolynomial.C 2]; simp [solidT, MvPolynomial.pderiv_X]
    rw [h0, mul_zero]

private lemma pderiv_inl_aeval_T {d : ℕ} (i : Fin d) (Q : ℝ[X]) :
    MvPolynomial.pderiv (Sum.inl i) (Polynomial.aeval (1 - 2 * solidT (d := d)) Q) = 0 := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, pderiv_inl_aeval_T_pow,
    mul_zero]

private lemma solidEX_mul_aeval_T {d : ℕ} (Q : ℝ[X]) (P : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    solidEX d (Polynomial.aeval (1 - 2 * solidT (d := d)) Q * P) =
      Polynomial.aeval (1 - 2 * solidT (d := d)) Q * solidEX d P := by
  simp only [solidEX_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, pderiv_inl_aeval_T, zero_mul, zero_add]; ring

private lemma solidLX_mul_aeval_T {d : ℕ} (Q : ℝ[X]) (P : MvPolynomial (Fin d ⊕ Unit) ℝ) :
    solidLX d (Polynomial.aeval (1 - 2 * solidT (d := d)) Q * P) =
      Polynomial.aeval (1 - 2 * solidT (d := d)) Q * solidLX d P := by
  simp only [solidLX_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, pderiv_inl_aeval_T, zero_mul, zero_add,
    MvPolynomial.pderiv_mul, pderiv_inl_aeval_T, zero_mul, zero_add]

private lemma pderiv_X_pow {σ : Type*} [DecidableEq σ] (j s : σ) (k : ℕ) :
    MvPolynomial.pderiv s (MvPolynomial.X j ^ k : MvPolynomial σ ℝ) =
      if j = s then (k : ℝ) • (MvPolynomial.X j : MvPolynomial σ ℝ) ^ (k - 1) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases h : j = s
    · subst h; simp only [ite_true]
      cases k with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, pow_succ, Algebra.smul_def, Algebra.smul_def,
          MvPolynomial.algebraMap_eq]
        push_cast
        simp only [map_add, map_natCast, map_one]
        ring
    · simp [h]

private lemma solidStep1_lift {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (m : ℕ) :
    2 * solidT * solidDT d (UnitBallJacobi.paraboloidBallLift P m) +
        solidEX d (UnitBallJacobi.paraboloidBallLift P m) =
      (m : ℝ) • UnitBallJacobi.paraboloidBallLift P m := by
  rw [UnitBallJacobi.paraboloidBallLift_def, map_sum, map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨r, hr⟩ := hk.2
  set Qk := MvPolynomial.homogeneousComponent k P
  have hk_eq : k + 2 * ((m - k) / 2) = m := by omega
  have hdt_ren : MvPolynomial.pderiv (Sum.inr () : Fin d ⊕ Unit)
      (MvPolynomial.rename Sum.inl Qk) = 0 := by
    induction Qk using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp, MvPolynomial.pderiv_X]
  have hdt_term : solidT * solidDT d (MvPolynomial.rename Sum.inl Qk * solidT ^ ((m - k) / 2)) =
      (((m - k) / 2 : ℕ) : ℝ) • (MvPolynomial.rename Sum.inl Qk * solidT ^ ((m - k) / 2)) := by
    rw [solidDT_apply, MvPolynomial.pderiv_mul, hdt_ren, zero_mul, zero_add, solidT,
      pderiv_X_pow (Sum.inr ()) (Sum.inr ()) ((m - k) / 2), ite_eq_left_iff.mpr (by simp)]
    cases hq : (m - k) / 2 with
    | zero => simp
    | succ s =>
      rw [Nat.add_sub_cancel, pow_succ]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring
  have hex_term : solidEX d (MvPolynomial.rename Sum.inl Qk * solidT ^ ((m - k) / 2)) =
      (k : ℝ) • (MvPolynomial.rename Sum.inl Qk * solidT ^ ((m - k) / 2)) := by
    have hpow_z : ∀ i : Fin d,
        MvPolynomial.pderiv (Sum.inl i) (solidT (d := d) ^ ((m - k) / 2)) = 0 := fun i ↦ by
      rw [solidT, pderiv_X_pow (Sum.inr ()) (Sum.inl i) ((m - k) / 2),
        ite_eq_right_iff.mpr (by simp)]
    have hren_p : ∀ i : Fin d,
        MvPolynomial.pderiv (Sum.inl i)
            (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit) Qk) =
          MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Unit) (MvPolynomial.pderiv i Qk) :=
      fun i ↦ by
        induction Qk using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p j hp =>
          by_cases hji : j = i <;>
            simp [map_mul, hp, MvPolynomial.pderiv_X, hji]
    rw [solidEX_apply]
    have hcon : ∑ i : Fin d, MvPolynomial.X (Sum.inl i) *
          MvPolynomial.pderiv (Sum.inl i)
            (MvPolynomial.rename Sum.inl Qk * solidT ^ ((m - k) / 2)) =
        (MvPolynomial.rename Sum.inl (UnitBallJacobi.eulerDeriv d Qk)) *
          solidT ^ ((m - k) / 2) := by
      rw [UnitBallJacobi.eulerDeriv_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MvPolynomial.pderiv_mul, hpow_z, mul_zero, add_zero, hren_p, map_mul,
        MvPolynomial.rename_X]
      ring
    rw [hcon, UnitBallJacobi.eulerDeriv_of_isHomogeneous
      (MvPolynomial.homogeneousComponent_isHomogeneous k P), map_smul, smul_mul_assoc]
  rw [mul_assoc 2 solidT _,
    show (MvPolynomial.X (Sum.inr () : Fin d ⊕ Unit) : MvPolynomial (Fin d ⊕ Unit) ℝ) =
      solidT from rfl,
    hdt_term, hex_term, ← map_ofNat MvPolynomial.C 2, ← MvPolynomial.smul_eq_C_mul, smul_smul,
    ← add_smul]
  congr 1
  linarith [show (k : ℝ) + 2 * (((m - k) / 2 : ℕ) : ℝ) = m by exact_mod_cast hk_eq]

private lemma solidStep2_lift {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (m : ℕ) :
    2 * solidT * solidDT d (solidDT d (UnitBallJacobi.paraboloidBallLift P m)) +
        solidEX d (solidDT d (UnitBallJacobi.paraboloidBallLift P m)) =
      ((m : ℝ) - 2) • solidDT d (UnitBallJacobi.paraboloidBallLift P m) := by
  set H := UnitBallJacobi.paraboloidBallLift P m
  have h1 := congrArg (solidDT d) (solidStep1_lift P m)
  rw [map_add, map_smul, solidDT_solidEX_comm, solidDT_apply,
    show 2 * solidT * solidDT d H = (MvPolynomial.C (2 : ℝ) * solidT) * solidDT d H by
      rw [← map_ofNat MvPolynomial.C 2, mul_assoc],
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
    show solidT (d := d) = MvPolynomial.X (Sum.inr ()) from rfl,
    MvPolynomial.pderiv_X, Pi.single_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    mul_one] at h1
  have h2 : (2 : ℝ) • solidDT d H + 2 * solidT * solidDT d (solidDT d H) +
      solidEX d (solidDT d H) = (m : ℝ) • solidDT d H := by
    change _ = _ at h1
    simpa [solidDT_apply, solidT, mul_assoc, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_ofNat] using h1
  rw [sub_smul]; linear_combination h2

private def scaleMvPoly {d : ℕ} (c : ℝ) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.C c * MvPolynomial.X i)

private lemma eval_scaleMvPoly {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d) ℝ) (y : Fin d → ℝ) :
    MvPolynomial.eval y (scaleMvPoly c P) = MvPolynomial.eval (c • y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [scaleMvPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp]; simp [scaleMvPoly]

private lemma pderiv_scaleMvPoly {d : ℕ} (c : ℝ) (i : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv i (scaleMvPoly c P) = c • scaleMvPoly c (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [scaleMvPoly]
  | add p q hp hq => simp [map_add, hp, hq, smul_add]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp]
    by_cases hji : j = i <;>
      simp [scaleMvPoly, MvPolynomial.pderiv_X, hji, Algebra.smul_def] <;> ring

private lemma eulerDeriv_scaleMvPoly {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    UnitBallJacobi.eulerDeriv d (scaleMvPoly c P) =
      scaleMvPoly c (UnitBallJacobi.eulerDeriv d P) := by
  simp only [UnitBallJacobi.eulerDeriv_apply, map_sum, pderiv_scaleMvPoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, show scaleMvPoly c (MvPolynomial.X i) = MvPolynomial.C c * MvPolynomial.X i by
    simp [scaleMvPoly], Algebra.smul_def, MvPolynomial.algebraMap_eq]; ring

private lemma laplacian_scaleMvPoly {d : ℕ} (c : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.laplacian (scaleMvPoly c P) =
      (c ^ 2) • scaleMvPoly c (MvPolynomial.laplacian P) := by
  simp only [MvPolynomial.laplacian_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pderiv_scaleMvPoly,
    show MvPolynomial.pderiv i (c • scaleMvPoly c (MvPolynomial.pderiv i P)) =
      c • MvPolynomial.pderiv i (scaleMvPoly c (MvPolynomial.pderiv i P)) from
      (MvPolynomial.pderiv i).toLinearMap.map_smul _ _,
    pderiv_scaleMvPoly, smul_smul, sq]

private lemma solidStep3_lift {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : -1 / 2 < μ) {m : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m) :
    solidT * solidLX d (UnitBallJacobi.paraboloidBallLift P m) -
        solidEX d (solidEX d (UnitBallJacobi.paraboloidBallLift P m)) -
        (2 * μ + (d : ℝ) - 1) • solidEX d (UnitBallJacobi.paraboloidBallLift P m) =
      -((m : ℝ) * ((m : ℝ) + 2 * μ + (d : ℝ) - 1)) •
        UnitBallJacobi.paraboloidBallLift P m := by
  set H := UnitBallJacobi.paraboloidBallLift P m
  set LHS : MvPolynomial (Fin d ⊕ Unit) ℝ :=
    solidT * solidLX d H - solidEX d (solidEX d H) - (2 * μ + (d : ℝ) - 1) • solidEX d H
  set RHS : MvPolynomial (Fin d ⊕ Unit) ℝ :=
    -((m : ℝ) * ((m : ℝ) + 2 * μ + (d : ℝ) - 1)) • H
  have hpos : ∀ (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}, 0 < t →
      MvPolynomial.eval (Sum.elim (⇑x) (fun _ ↦ t)) LHS =
        MvPolynomial.eval (Sum.elim (⇑x) (fun _ ↦ t)) RHS := by
    intro x t ht
    set c : ℝ := (Real.sqrt t)⁻¹
    have hc2 : c ^ 2 = t⁻¹ := by rw [inv_pow, Real.sq_sqrt ht.le]
    have htoX : toPolyX t H = (t ^ ((m : ℝ) / 2)) • scaleMvPoly c P := by
      apply MvPolynomial.funext; intro y
      let yE : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
      have hyE : (⇑yE : Fin d → ℝ) = y := rfl
      rw [← hyE, eval_toPolyX, UnitBallJacobi.eval_paraboloidBallLift hμ hP yE ht,
        MvPolynomial.smul_eval, eval_scaleMvPoly]; rfl
    have htoEX : toPolyX t (solidEX d H) = UnitBallJacobi.eulerDeriv d (toPolyX t H) := by
      rw [solidEX_apply, UnitBallJacobi.eulerDeriv_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, pderiv_toPolyX]; simp [toPolyX]
    have htoEX2 : toPolyX t (solidEX d (solidEX d H)) =
        UnitBallJacobi.eulerDeriv d (UnitBallJacobi.eulerDeriv d (toPolyX t H)) := by
      rw [← htoEX, solidEX_apply, UnitBallJacobi.eulerDeriv_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, pderiv_toPolyX]; simp [toPolyX]
    have htoLX : toPolyX t (solidLX d H) = MvPolynomial.laplacian (toPolyX t H) := by
      rw [solidLX_apply, MvPolynomial.laplacian_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pderiv_toPolyX, pderiv_toPolyX]
    have hLHS_toX : toPolyX t LHS =
        (t ^ ((m : ℝ) / 2)) • scaleMvPoly c (UnitBallJacobi.ballJacobiPolyDiffOp d μ P) := by
      dsimp only [LHS]
      rw [map_sub, map_sub, map_mul, map_smul, show toPolyX t solidT = MvPolynomial.C t by
          simp [toPolyX, solidT], htoLX, htoEX2, htoEX, htoX,
        map_smul MvPolynomial.laplacian, map_smul (UnitBallJacobi.eulerDeriv d),
        map_smul (UnitBallJacobi.eulerDeriv d), laplacian_scaleMvPoly, eulerDeriv_scaleMvPoly,
        eulerDeriv_scaleMvPoly, hc2, ← MvPolynomial.smul_eq_C_mul, smul_smul, smul_smul,
        mul_right_comm t (t ^ ((m : ℝ) / 2)) t⁻¹, mul_inv_cancel₀ ht.ne', one_mul]
      rw [UnitBallJacobi.ballJacobiPolyDiffOp_apply, map_sub, map_sub, map_smul,
        smul_sub, smul_sub, smul_smul]; module
    have hRHS_toX : toPolyX t RHS =
        -((m : ℝ) * ((m : ℝ) + 2 * μ + (d : ℝ) - 1)) •
          ((t ^ ((m : ℝ) / 2)) • scaleMvPoly c P) := by
      dsimp only [RHS]; rw [map_smul, htoX]
    rw [← eval_toPolyX, ← eval_toPolyX, hLHS_toX, hRHS_toX,
      UnitBallJacobi.ballJacobiPolyDiffOp_eq_neg_eig hd hμ hP, map_smul (scaleMvPoly c),
      MvPolynomial.smul_eval, MvPolynomial.smul_eval, MvPolynomial.smul_eval,
      MvPolynomial.smul_eval]; ring
  apply solidPolyEval_injective d; ext p
  rw [solidPolyEval_apply, solidPolyEval_apply]
  rcases eq_or_lt_of_le (paraboloidSolid_snd_nonneg d p) with hp0 | hp_pos
  · have hx0 : p.1.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (hp0 ▸ paraboloidSolid_norm_sq_le d p) (sq_nonneg _)))
    have hp_zero : p.1 = (0, 0) := Prod.ext hx0 hp0.symm
    let seq : ℕ → EuclideanSpace ℝ (Fin d) × ℝ := fun k ↦ (0, ((k : ℝ) + 2)⁻¹)
    have hlim : Filter.Tendsto seq Filter.atTop (nhds p.1) := by
      rw [hp_zero, nhds_prod_eq]
      exact (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin d)))).prodMk
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hcont (Q : MvPolynomial (Fin d ⊕ Unit) ℝ) : Continuous (fun q :
        EuclideanSpace ℝ (Fin d) × ℝ ↦ MvPolynomial.eval (Sum.elim (⇑q.1) (fun _ ↦ q.2)) Q) := by
      have heq : (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
            MvPolynomial.eval (Sum.elim (⇑q.1) (fun _ ↦ q.2)) Q) =
          fun q ↦ ∑ s ∈ Q.support, Q.coeff s *
            (∏ i : Fin d, q.1 i ^ s (Sum.inl i)) * q.2 ^ s (Sum.inr ()) := by
        ext q; conv_lhs => rw [Q.as_sum]
        rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fintype.prod_sum_type, mul_assoc]
      rw [heq]; fun_prop
    exact tendsto_nhds_unique ((hcont LHS).continuousAt.tendsto.comp hlim)
      (((hcont RHS).continuousAt.tendsto.comp hlim).congr'
        (Filter.Eventually.of_forall fun k ↦ (hpos 0 (by positivity)).symm))
  · exact hpos p.1.1 hp_pos

/-- **Proposition 4.2** (`\label{eq:diff-eqnVV}`, `main.tex:1148-1206`): for `β = 0`, `1 ≤ d`,
`-1 / 2 < μ`, `m ≤ n`, and `P ∈ ballOrthogonalSubmodule d μ m`, `solidBasisPoly d 0 γ μ m n P`
is an eigenfunction of `solidParaboloidPolyDiffOp d γ μ` with eigenvalue
`solidEigenvalue d γ μ n m`. -/
theorem solidBasis_pde {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) {μ : ℝ} (hμ : -1 / 2 < μ)
    {m n : ℕ} (hmn : m ≤ n) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m) :
    solidParaboloidPolyDiffOp d γ μ (solidBasisPoly d 0 γ μ m n P) =
      solidEigenvalue d γ μ n m • solidBasisPoly d 0 γ μ m n P := by
  set α : ℝ := μ + ((d : ℝ) - 1) / 2
  set gPoly : ℝ[X] := Polynomial.jacobiPoly ℝ ((m : ℝ) + α) γ (n - m)
  set G : MvPolynomial (Fin d ⊕ Unit) ℝ := Polynomial.aeval (1 - 2 * solidT) gPoly
  set H : MvPolynomial (Fin d ⊕ Unit) ℝ := UnitBallJacobi.paraboloidBallLift P m
  have hbasis_eq : solidBasisPoly d 0 γ μ m n P = G * H := by
    rw [solidBasisPoly_def, show (m : ℝ) + 0 + μ + ((d : ℝ) - 1) / 2 = (m : ℝ) + α by
        dsimp only [α]; ring,
      show MvPolynomial.C (2 : ℝ) * MvPolynomial.X (Sum.inr ()) = 2 * solidT by
        rw [map_ofNat MvPolynomial.C 2]; rfl]
  set G1 : MvPolynomial (Fin d ⊕ Unit) ℝ := Polynomial.aeval (1 - 2 * solidT) gPoly.derivative
  set G2 : MvPolynomial (Fin d ⊕ Unit) ℝ :=
    Polynomial.aeval (1 - 2 * solidT) gPoly.derivative.derivative
  have hdG : solidDT d G = (-2 : ℝ) • G1 := solidDT_aeval_T gPoly
  have hd2G : solidDT d (solidDT d G) = (4 : ℝ) • G2 := by
    rw [hdG, map_smul, solidDT_aeval_T, smul_smul]; norm_num; rfl
  have hT_ne : solidT (d := d) ≠ 0 := MvPolynomial.X_ne_zero _
  have hH_block : solidT * solidDT d (solidDT d H) + solidEX d (solidDT d H) +
      (1 + α) • solidDT d H + (1 / 4 : ℝ) • solidLX d H = 0 := by
    have hs1 : 2 * solidT * solidDT d H + solidEX d H = (m : ℝ) • H := solidStep1_lift P m
    have hs2 : 2 * solidT * solidDT d (solidDT d H) + solidEX d (solidDT d H) =
        ((m : ℝ) - 2) • solidDT d H := solidStep2_lift P m
    have hs3 : solidT * solidLX d H - solidEX d (solidEX d H) -
        (2 * μ + (d : ℝ) - 1) • solidEX d H =
        -((m : ℝ) * ((m : ℝ) + 2 * μ + (d : ℝ) - 1)) • H := solidStep3_lift hd hμ hP
    have hE_comm :
        solidEX d (2 * solidT * solidDT d H) = 2 * solidT * solidEX d (solidDT d H) := by
      simp only [solidEX_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show 2 * solidT * solidDT d H = (2 * solidT) * solidDT d H by ring,
        MvPolynomial.pderiv_mul,
        show MvPolynomial.pderiv (Sum.inl i) (2 * solidT (d := d)) = 0 by
          rw [← map_ofNat MvPolynomial.C 2]; simp [solidT, MvPolynomial.pderiv_X],
        zero_mul, zero_add]
      ring
    have hmul : solidT * ((4 : ℝ) • (solidT * solidDT d (solidDT d H) + solidEX d (solidDT d H) +
        (1 + α) • solidDT d H + (1 / 4 : ℝ) • solidLX d H)) = 0 := by
      have h4 : (4 : ℝ) • (solidT * (solidT * solidDT d (solidDT d H) + solidEX d (solidDT d H) +
          (1 + α) • solidDT d H + (1 / 4 : ℝ) • solidLX d H)) =
          2 * solidT * (2 * solidT * solidDT d (solidDT d H) + solidEX d (solidDT d H) +
            (2 + 2 * α) • solidDT d H) + 2 * solidT * solidEX d (solidDT d H) +
            solidT * solidLX d H := by
        simp only [smul_add, mul_add, mul_smul_comm, smul_smul]
        norm_num
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul, map_ofNat]
        ring
      have hα2 : 2 * α = 2 * μ + (d : ℝ) - 1 := by dsimp only [α]; ring
      have hzero : 2 * solidT * (((m : ℝ) - 2) • solidDT d H + (2 + 2 * α) • solidDT d H) =
          (m + 2 * α) • (2 * solidT * solidDT d H) := by
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul, map_sub,
          map_ofNat]; ring
      rw [mul_smul_comm, h4, hs2, ← hE_comm, hzero, eq_sub_of_add_eq hs1, map_sub, map_smul, hα2]
      have hfin : (m + (2 * μ + (d : ℝ) - 1)) • ((m : ℝ) • H - solidEX d H) +
          ((m : ℝ) • solidEX d H - solidEX d (solidEX d H)) + solidT * solidLX d H =
          (solidT * solidLX d H - solidEX d (solidEX d H) - (2 * μ + (d : ℝ) - 1) • solidEX d H) +
            ((m : ℝ) * ((m : ℝ) + 2 * μ + (d : ℝ) - 1)) • H := by
        simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_sub, map_mul,
          map_ofNat, map_one]; ring
      rw [hfin, hs3, neg_smul, neg_add_cancel]
    have h4ne := (mul_eq_zero.mp hmul).resolve_left hT_ne
    have h4c : (MvPolynomial.C (4 : ℝ) : MvPolynomial (Fin d ⊕ Unit) ℝ) ≠ 0 := by simp
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_ofNat] at h4ne
    exact (mul_eq_zero.mp h4ne).resolve_left h4c
  have hode := congrArg (Polynomial.aeval (1 - 2 * solidT (d := d)))
    (Polynomial.jacobiPoly_ode ℝ ((m : ℝ) + α) γ (n - m))
  simp only [map_zero, map_add, map_sub, map_mul, map_one, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_natCast] at hode
  have hG_ode : solidT * (1 - solidT) * solidDT d (solidDT d G) +
      ((m + α + 1) • (1 : MvPolynomial (Fin d ⊕ Unit) ℝ) - (m + α + γ + 2) • solidT) *
        solidDT d G +
      (((n - m : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) + (m : ℝ) + α + γ + 1)) • G = 0 := by
    rw [hd2G, hdG]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul, map_neg,
      map_ofNat, map_natCast, map_one] at hode ⊢
    linear_combination hode
  have hGH : solidParaboloidPolyDiffOp d γ μ (G * H) =
      (solidT * (1 - solidT) * solidDT d (solidDT d G) +
        ((m + α + 1) • 1 - (m + α + γ + 2) • solidT) * solidDT d G -
        (((γ + 1) / 2) * (m : ℝ)) • G) * H +
      (1 - solidT) * G * (solidT * solidDT d (solidDT d H) + solidEX d (solidDT d H) +
        (1 + α) • solidDT d H + (1 / 4 : ℝ) • solidLX d H) := by
    rw [solidParaboloidPolyDiffOp_apply_ops]
    have hdt1 : solidDT d (G * H) = solidDT d G * H + G * solidDT d H := by
      simp only [solidDT_apply, Derivation.leibniz, smul_eq_mul]; ring
    have hdt2 : solidDT d (solidDT d (G * H)) =
        solidDT d (solidDT d G) * H + 2 * solidDT d G * solidDT d H +
          G * solidDT d (solidDT d H) := by
      rw [hdt1, map_add]
      simp only [solidDT_apply, Derivation.leibniz, smul_eq_mul]; ring
    have hex_dt : solidEX d (solidDT d (G * H)) =
        solidDT d G * solidEX d H + G * solidEX d (solidDT d H) := by
      rw [hdt1, map_add, hdG, smul_mul_assoc, map_smul]
      dsimp only [G, G1]
      rw [solidEX_mul_aeval_T, solidEX_mul_aeval_T, ← smul_mul_assoc]
    have hex0 : solidEX d (G * H) = G * solidEX d H := solidEX_mul_aeval_T gPoly H
    have hlx0 : solidLX d (G * H) = G * solidLX d H := solidLX_mul_aeval_T gPoly H
    have hα_eq : μ + ((d : ℝ) + 1) / 2 = 1 + α := by dsimp only [α]; ring
    rw [hdt2, hex_dt, hlx0, hdt1, hex0, hα_eq]
    have h_step1_sub : 2 * solidT * solidDT d H + solidEX d H = (m : ℝ) • H := solidStep1_lift P m
    have hγ2 : MvPolynomial.C ((γ + 1) / 2 : ℝ) *
        (2 : MvPolynomial (Fin d ⊕ Unit) ℝ) = MvPolynomial.C γ + 1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul, show (γ + 1) / 2 * 2 = γ + 1 by ring,
        map_add, map_one]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul,
      map_ofNat, map_one, map_natCast] at h_step1_sub ⊢
    linear_combination (1 - solidT) * solidDT d G * h_step1_sub -
      MvPolynomial.C ((γ + 1) / 2) * G * h_step1_sub - solidT * H * solidDT d G * hγ2
  rw [hbasis_eq, hGH, hH_block, mul_zero, add_zero]
  have hG_part : solidT * (1 - solidT) * solidDT d (solidDT d G) +
      ((m + α + 1) • 1 - (m + α + γ + 2) • solidT) * solidDT d G =
      -(((n - m : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) + (m : ℝ) + α + γ + 1)) • G := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hG_ode
  rw [hG_part, ← sub_smul, ← smul_mul_assoc]
  congr 1
  rw [Nat.cast_sub hmn, solidEigenvalue_apply]
  dsimp only [α]; ring

/-- Smooth-operator formulation of Proposition 4.2 on `EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem solidBasisFun_smooth_pde {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) {μ : ℝ} (hμ : -1 / 2 < μ)
    {m n : ℕ} (hmn : m ≤ n) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    solidParaboloidSmoothDiffOp d γ μ
        (fun q ↦ MvPolynomial.eval (Sum.elim (⇑q.1) (fun _ ↦ q.2))
          (solidBasisPoly d 0 γ μ m n P)) p =
      solidEigenvalue d γ μ n m *
        MvPolynomial.eval (Sum.elim (⇑p.1) (fun _ ↦ p.2)) (solidBasisPoly d 0 γ μ m n P) := by
  rw [← eval_solidParaboloidPolyDiffOp_eq_smooth, solidBasis_pde hd γ hμ hmn hP,
    MvPolynomial.smul_eval]

/-- Distinct `m₁ ≠ m₂` produce strictly distinct eigenvalues in Proposition 4.2 for `1 ≤ d`,
`1 ≤ n`, `-1 < γ`, and `-1 / 2 < μ`. -/
theorem solidEigenvalue_ne_of_ne {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {γ μ : ℝ}
    (hγ : -1 < γ) (hμ : -1 / 2 < μ) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    solidEigenvalue d γ μ n m₁ ≠ solidEigenvalue d γ μ n m₂ := by
  intro heq
  have hden : (0 : ℝ) < (n : ℝ) + μ + (γ + (d : ℝ)) / 2 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hdiff : ((m₁ : ℝ) - m₂) * ((n : ℝ) + μ + (γ + (d : ℝ)) / 2) = 0 := by
    have hsub := sub_eq_zero.mpr heq
    simp only [solidEigenvalue_apply] at hsub; linarith
  exact hne (Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hden.ne')))

/-- For `1 ≤ d`, `1 ≤ n`, `-1 < γ`, and `-1 / 2 < μ`, `solidOrthSubmodule d 0 γ μ n` contains
an element whose polynomial lift is not an eigenfunction of `solidParaboloidPolyDiffOp d γ μ`. -/
theorem exists_mem_solidOrthSubmodule_not_eigenfunction {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {γ μ : ℝ} (hγ : -1 < γ) (hμ : -1 / 2 < μ) :
    ∃ P : MvPolynomial (Fin d ⊕ Unit) ℝ,
      solidPolyEval d P ∈ solidOrthSubmodule d 0 γ μ n ∧
        ¬ ∃ c : ℝ, solidParaboloidPolyDiffOp d γ μ P = c • P := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hβμ : -(((d : ℝ) + 1) / 2) < (0 : ℝ) + μ := by linarith
  let P₀ : MvPolynomial (Fin d) ℝ := 1
  let P₁ : MvPolynomial (Fin d) ℝ := MvPolynomial.X ⟨0, hd⟩
  have hP₀ : P₀ ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ 0 := by
    rw [UnitBallJacobi.ballOrthogonalSubmodule_zero, UnitBallJacobi.mem_polyLeSubmodule]
    simp [P₀]
  have hP₁ : P₁ ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ 1 := by
    rw [UnitBallJacobi.mem_ballOrthogonalSubmodule_iff hμ]
    refine ⟨UnitBallJacobi.mem_polyLeSubmodule.mpr (by simp [P₁]), fun q hq _ ↦ ?_⟩
    rw [Nat.sub_self, UnitBallJacobi.mem_polyLeSubmodule, Nat.le_zero,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hq
    rw [hq]
    simp only [MvPolynomial.eval_C]
    have hmp := UnitBallJacobi.measurePreserving_linearIsometryEquiv_ballJacobiMeasure μ
      (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    have hemb := (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] _).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hint := hmp.integral_comp hemb
      (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (⇑x) P₁ * q.coeff 0)
    have hneg : (∫ x : EuclideanSpace ℝ (Fin d),
        MvPolynomial.eval (⇑(-x)) P₁ * q.coeff 0 ∂(UnitBallJacobi.ballJacobiMeasure d μ)) =
        -(∫ x : EuclideanSpace ℝ (Fin d),
          MvPolynomial.eval (⇑x) P₁ * q.coeff 0 ∂(UnitBallJacobi.ballJacobiMeasure d μ)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [P₁]
    have hev : (∫ x : EuclideanSpace ℝ (Fin d),
        MvPolynomial.eval (⇑(-x)) P₁ * q.coeff 0 ∂(UnitBallJacobi.ballJacobiMeasure d μ)) =
        ∫ x : EuclideanSpace ℝ (Fin d),
          MvPolynomial.eval (⇑x) P₁ * q.coeff 0 ∂(UnitBallJacobi.ballJacobiMeasure d μ) := hint
    linarith [hneg, hev]
  let Q₀ := solidBasisPoly d 0 γ μ 0 n P₀
  let Q₁ := solidBasisPoly d 0 γ μ 1 n P₁
  refine ⟨Q₀ + Q₁, ?_, ?_⟩
  · rw [map_add, ← solidBasisFun_def, ← solidBasisFun_def]
    exact Submodule.add_mem _
      (solidBasisFun_mem_solidOrthSubmodule hd hβμ hγ hμ (Nat.zero_le n) hP₀)
      (solidBasisFun_mem_solidOrthSubmodule hd hβμ hγ hμ hn hP₁)
  · rintro ⟨c, hc⟩
    have hpde := congrArg (solidPolyEval d) hc
    rw [map_add, solidBasis_pde hd γ hμ (Nat.zero_le n) hP₀,
      solidBasis_pde hd γ hμ hn hP₁, map_add, map_smul, map_smul, map_smul, map_add,
      smul_add, ← solidBasisFun_def, ← solidBasisFun_def] at hpde
    set f₀ := solidBasisFun d 0 γ μ 0 n P₀
    set f₁ := solidBasisFun d 0 γ μ 1 n P₁
    have hP0_ne : P₀ ≠ 0 := fun h0 ↦ by
      have := congrArg (MvPolynomial.eval (fun _ : Fin d ↦ (1 : ℝ))) h0
      simp [P₀] at this
    have hP1_ne : P₁ ≠ 0 := fun h0 ↦ by
      have := congrArg (MvPolynomial.eval (fun _ : Fin d ↦ (1 : ℝ))) h0
      simp [P₁] at this
    have hnorm (P : MvPolynomial (Fin d) ℝ) (hP_ne : P ≠ 0) :
        0 < ‖UnitBallJacobi.toBallLp d μ P‖ ^ 2 := by
      have hpos : 0 < ∫ x, (MvPolynomial.eval (⇑x) P) ^ 2
          ∂(UnitBallJacobi.ballJacobiMeasure d μ) :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
          (Ne.symm ((UnitBallJacobi.integral_eval_sq_ballJacobiMeasure_eq_zero_iff hμ P).not.mpr
            hP_ne))
      rw [← real_inner_self_eq_norm_sq, UnitBallJacobi.inner_toBallLp_eq_integral hμ]
      simpa only [sq] using hpos
    have hnorm0 : 0 < ‖UnitBallJacobi.toBallLp d μ P₀‖ ^ 2 := hnorm P₀ hP0_ne
    have hnorm1 : 0 < ‖UnitBallJacobi.toBallLp d μ P₁‖ ^ 2 := hnorm P₁ hP1_ne
    have hzero : (solidEigenvalue d γ μ n 0 - c) • f₀ +
        (solidEigenvalue d γ μ n 1 - c) • f₁ = 0 := by
      ext p
      have h := DFunLike.congr_fun hpde p
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.zero_apply,
        smul_eq_mul] at h ⊢
      linarith
    have : IsProbabilityMeasure (paraboloidSolidMeasure d 0 γ μ) :=
      isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ hμ
    have hi00 : ∫ p, f₀ p * f₀ p ∂(paraboloidSolidMeasure d 0 γ μ) =
        solidBasisNormSq d 0 γ μ 0 n * ‖UnitBallJacobi.toBallLp d μ P₀‖ ^ 2 := by
      rw [integral_solidBasisFun_mul hd hβμ hγ hμ (Nat.zero_le n) (Nat.zero_le n) hP₀ hP₀,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), real_inner_self_eq_norm_sq]
    have hi10 : ∫ p, f₁ p * f₀ p ∂(paraboloidSolidMeasure d 0 γ μ) = 0 := by
      rw [integral_solidBasisFun_mul hd hβμ hγ hμ hn (Nat.zero_le n) hP₁ hP₀]
      simp
    have hi11 : ∫ p, f₁ p * f₁ p ∂(paraboloidSolidMeasure d 0 γ μ) =
        solidBasisNormSq d 0 γ μ 1 n * ‖UnitBallJacobi.toBallLp d μ P₁‖ ^ 2 := by
      rw [integral_solidBasisFun_mul hd hβμ hγ hμ hn hn hP₁ hP₁,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), real_inner_self_eq_norm_sq]
    have hi01 : ∫ p, f₀ p * f₁ p ∂(paraboloidSolidMeasure d 0 γ μ) = 0 := by
      rw [integral_solidBasisFun_mul hd hβμ hγ hμ (Nat.zero_le n) hn hP₀ hP₁]
      simp
    have hc0 : solidEigenvalue d γ μ n 0 - c = 0 := by
      have hint_diff : ∫ p, ((solidEigenvalue d γ μ n 0 - c) • f₀ +
          (solidEigenvalue d γ μ n 1 - c) • f₁) p * f₀ p
            ∂(paraboloidSolidMeasure d 0 γ μ) = 0 := by
        rw [hzero]; simp
      have hadd : (fun p : paraboloidSolid d ↦
          ((solidEigenvalue d γ μ n 0 - c) • f₀ +
            (solidEigenvalue d γ μ n 1 - c) • f₁) p * f₀ p) =
          fun p ↦ (solidEigenvalue d γ μ n 0 - c) * (f₀ * f₀) p +
            (solidEigenvalue d γ μ n 1 - c) * (f₁ * f₀) p := by
        ext p; simp; ring
      rw [hadd, integral_add
        ((f₀ * f₀).continuous.integrable_of_hasCompactSupport
          (.of_compactSpace _) |>.const_mul _)
        ((f₁ * f₀).continuous.integrable_of_hasCompactSupport
          (.of_compactSpace _) |>.const_mul _),
        integral_const_mul, integral_const_mul] at hint_diff
      change (solidEigenvalue d γ μ n 0 - c) * ∫ p, f₀ p * f₀ p ∂_ +
        (solidEigenvalue d γ μ n 1 - c) * ∫ p, f₁ p * f₀ p ∂_ = 0 at hint_diff
      rw [hi00, hi10, mul_zero, add_zero] at hint_diff
      exact (mul_eq_zero.mp hint_diff).resolve_right
        (mul_pos (solidBasisNormSq_pos hβμ hγ 0 n) hnorm0).ne'
    have hc1 : solidEigenvalue d γ μ n 1 - c = 0 := by
      have hint_diff : ∫ p, ((solidEigenvalue d γ μ n 0 - c) • f₀ +
          (solidEigenvalue d γ μ n 1 - c) • f₁) p * f₁ p
            ∂(paraboloidSolidMeasure d 0 γ μ) = 0 := by
        rw [hzero]; simp
      have hadd : (fun p : paraboloidSolid d ↦
          ((solidEigenvalue d γ μ n 0 - c) • f₀ +
            (solidEigenvalue d γ μ n 1 - c) • f₁) p * f₁ p) =
          fun p ↦ (solidEigenvalue d γ μ n 0 - c) * (f₀ * f₁) p +
            (solidEigenvalue d γ μ n 1 - c) * (f₁ * f₁) p := by
        ext p; simp; ring
      rw [hadd, integral_add
        ((f₀ * f₁).continuous.integrable_of_hasCompactSupport
          (.of_compactSpace _) |>.const_mul _)
        ((f₁ * f₁).continuous.integrable_of_hasCompactSupport
          (.of_compactSpace _) |>.const_mul _),
        integral_const_mul, integral_const_mul] at hint_diff
      change (solidEigenvalue d γ μ n 0 - c) * ∫ p, f₀ p * f₁ p ∂_ +
        (solidEigenvalue d γ μ n 1 - c) * ∫ p, f₁ p * f₁ p ∂_ = 0 at hint_diff
      rw [hi01, hi11, mul_zero, zero_add] at hint_diff
      exact (mul_eq_zero.mp hint_diff).resolve_right
        (mul_pos (solidBasisNormSq_pos hβμ hγ 1 n) hnorm1).ne'
    exact solidEigenvalue_ne_of_ne hd hn hγ hμ Nat.zero_ne_one (by linarith)

/-! ## Reproducing, Partial-Sum, and Projection Kernels -/

private lemma intervalIntegrable_mul_one_sub_sq_pde {μ : ℝ} (hμ : 0 < μ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun u : ℝ ↦ f u * (1 - u ^ 2) ^ (μ - 1)) volume (-1) 1 := by
  refine (Polynomial.intervalIntegrable_jacobiWeight_mul (α := μ - 1) (β := μ - 1)
    (by linarith) (by linarith) hf).congr fun u hu ↦ ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
  rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring,
    Real.mul_rpow (sub_nonneg.mpr hu.2) (by linarith [hu.1]), mul_comm]

/-- Exact-degree reproducing kernel `P_n(W_{β, γ, μ}; p, q)` on `paraboloidSolid d`. -/
def solidReprodKernel (d : ℕ) (β γ μ : ℝ) (n : ℕ) (p q : paraboloidSolid d) : ℝ :=
  ∑ m ∈ Finset.range (n + 1),
    ((Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * p.1.2) *
        (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * q.1.2) / solidBasisNormSq d β γ μ m n) *
      p.1.2 ^ ((m : ℝ) / 2) * q.1.2 ^ ((m : ℝ) / 2) *
      UnitBallJacobi.ballReprodKernel d μ m (solidScaledPoint d p) (solidScaledPoint d q)

/-- Definitional unfolding of `solidReprodKernel`. -/
theorem solidReprodKernel_def (d : ℕ) (β γ μ : ℝ) (n : ℕ) (p q : paraboloidSolid d) :
    solidReprodKernel d β γ μ n p q =
      ∑ m ∈ Finset.range (n + 1),
        ((Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
              (1 - 2 * p.1.2) *
            (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
              (1 - 2 * q.1.2) / solidBasisNormSq d β γ μ m n) *
          p.1.2 ^ ((m : ℝ) / 2) * q.1.2 ^ ((m : ℝ) / 2) *
          UnitBallJacobi.ballReprodKernel d μ m (solidScaledPoint d p)
            (solidScaledPoint d q) := by
  rfl

/-- Orthonormal-basis expansion `(1211)-(1212)` of `solidReprodKernel` for any family `b` of
unit-ball orthonormal bases (`-1 / 2 < μ`). -/
theorem solidReprodKernel_eq_sum_basis {d : ℕ} {β γ μ : ℝ} (hμ : -1 / 2 < μ)
    {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
    (b : ∀ m, OrthonormalBasis (ι m) ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m))
    (n : ℕ) (p q : paraboloidSolid d) :
    solidReprodKernel d β γ μ n p q =
      ∑ m ∈ Finset.range (n + 1), ∑ l : ι m,
        solidBasisFun d β γ μ m n
            (((UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm (b m l) :
              UnitBallJacobi.ballOrthogonalSubmodule d μ m) : MvPolynomial (Fin d) ℝ) p *
          solidBasisFun d β γ μ m n
            (((UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm (b m l) :
              UnitBallJacobi.ballOrthogonalSubmodule d μ m) : MvPolynomial (Fin d) ℝ) q /
          solidBasisNormSq d β γ μ m n := by
  rw [solidReprodKernel_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [UnitBallJacobi.ballReprodKernel_eq_sum_orthonormalBasis hμ m (b m), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hP := ((UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm (b m l)).2
  rw [solidBasisFun_apply_scaledPoint hμ hP n p, solidBasisFun_apply_scaledPoint hμ hP n q]
  ring

/-- Symmetry `solidReprodKernel d β γ μ n p q = solidReprodKernel d β γ μ n q p`. -/
theorem solidReprodKernel_symm (d : ℕ) (β γ μ : ℝ) (n : ℕ) (p q : paraboloidSolid d) :
    solidReprodKernel d β γ μ n p q = solidReprodKernel d β γ μ n q p := by
  rw [solidReprodKernel_def, solidReprodKernel_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [UnitBallJacobi.ballReprodKernel_symm]; ring

@[simp]
theorem solidReprodKernel_zero {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (p q : paraboloidSolid d) :
    solidReprodKernel d β γ μ 0 p q = 1 := by
  rw [solidReprodKernel_def, Finset.sum_range_one, UnitBallJacobi.ballReprodKernel_zero hμ]
  simp [solidBasisNormSq_zero hβμ hγ]

/-- Joint continuity of `solidReprodKernel d β γ μ n` on
`paraboloidSolid d × paraboloidSolid d`. -/
theorem continuous_solidReprodKernel (d : ℕ) (β γ μ : ℝ) (n : ℕ) :
    Continuous (Function.uncurry (solidReprodKernel d β γ μ n)) := by
  by_cases hμ : -1 / 2 < μ
  · let b := fun m ↦ stdOrthonormalBasis ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m)
    let Pb (m : ℕ) (l : _) : MvPolynomial (Fin d) ℝ :=
      ((UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm (b m l) :
        UnitBallJacobi.ballOrthogonalSubmodule d μ m)
    have heq : Function.uncurry (solidReprodKernel d β γ μ n) =
        fun pq : paraboloidSolid d × paraboloidSolid d ↦ ∑ m ∈ Finset.range (n + 1), ∑ l,
          solidBasisFun d β γ μ m n (Pb m l) pq.1 *
            solidBasisFun d β γ μ m n (Pb m l) pq.2 / solidBasisNormSq d β γ μ m n :=
      funext fun pq ↦ solidReprodKernel_eq_sum_basis hμ b n pq.1 pq.2
    rw [heq]
    exact continuous_finsetSum _ fun m _ ↦ continuous_finsetSum _ fun l _ ↦
      (((solidBasisFun d β γ μ m n (Pb m l)).continuous.comp continuous_fst).mul
        ((solidBasisFun d β γ μ m n (Pb m l)).continuous.comp continuous_snd)).div_const _
  · have hzero : Function.uncurry (solidReprodKernel d β γ μ n) = fun _ ↦ 0 := funext fun pq ↦ by
      change solidReprodKernel d β γ μ n pq.1 pq.2 = 0
      rw [solidReprodKernel_def]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hb0 : UnitBallJacobi.ballReprodKernel d μ m (solidScaledPoint d pq.1)
          (solidScaledPoint d pq.2) = 0 := by
        rw [UnitBallJacobi.ballReprodKernel_apply, UnitBallJacobi.ballReprodKernelPoly_def]
        split_ifs
        simp
      rw [hb0, mul_zero]
    rw [hzero]; exact continuous_const

/-- Intermediate ball-addition formula `(1249)-(1252)` for `1 ≤ d` and `0 < μ`. -/
theorem solidReprodKernel_eq_integral_zonalGegenbauerPoly {d : ℕ} (hd : 1 ≤ d)
    (β γ : ℝ) {μ : ℝ} (hμ : 0 < μ) (n : ℕ) (p q : paraboloidSolid d) :
    solidReprodKernel d β γ μ n p q =
      Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
        ∫ u in (-1 : ℝ)..1,
          (∑ m ∈ Finset.range (n + 1),
            ((Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
                  (1 - 2 * p.1.2) *
                (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
                  (1 - 2 * q.1.2) /
              solidBasisNormSq d β γ μ m n) *
              p.1.2 ^ ((m : ℝ) / 2) * q.1.2 ^ ((m : ℝ) / 2) *
              (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) m).eval
                (solidXi0 d p q u)) *
            (1 - u ^ 2) ^ (μ - 1) := by
  let coeff (m : ℕ) : ℝ :=
    ((Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * p.1.2) *
        (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
          (1 - 2 * q.1.2) / solidBasisNormSq d β γ μ m n) *
      p.1.2 ^ ((m : ℝ) / 2) * q.1.2 ^ ((m : ℝ) / 2)
  let term (m : ℕ) (u : ℝ) : ℝ :=
    coeff m * (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) m).eval (solidXi0 d p q u) *
      (1 - u ^ 2) ^ (μ - 1)
  have hxi : Continuous (fun u : ℝ ↦ solidXi0 d p q u) := by
    simp only [solidXi0_apply]; fun_prop
  have hint (m : ℕ) : IntervalIntegrable (term m) volume (-1) 1 := by
    have hc : Continuous fun u ↦ coeff m *
        (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) m).eval (solidXi0 d p q u) :=
      continuous_const.mul ((Polynomial.continuous _).comp hxi)
    exact intervalIntegrable_mul_one_sub_sq_pde hμ hc.continuousOn
  have hsum : (fun u : ℝ ↦ (∑ m ∈ Finset.range (n + 1), coeff m *
        (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) m).eval (solidXi0 d p q u)) *
        (1 - u ^ 2) ^ (μ - 1)) = fun u ↦ ∑ m ∈ Finset.range (n + 1), term m u := by
    ext u; rw [Finset.sum_mul]
  rw [hsum, intervalIntegral.integral_finsetSum fun m _ ↦ hint m, Finset.mul_sum,
    solidReprodKernel_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [UnitBallJacobi.ballReprodKernel_eq_integral hd hμ m
    (solidScaledPoint_mem_closedBall d p) (solidScaledPoint_mem_closedBall d q)]
  dsimp only [term, coeff]; simp only [solidXi0_apply]
  have hpull : (∫ u in (-1 : ℝ)..1,
      ((Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
            (1 - 2 * p.1.2) *
          (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + μ + ((d : ℝ) - 1) / 2) γ (n - m)).eval
            (1 - 2 * q.1.2) / solidBasisNormSq d β γ μ m n) *
        p.1.2 ^ ((m : ℝ) / 2) * q.1.2 ^ ((m : ℝ) / 2) *
        (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) m).eval
          (⟪solidScaledPoint d p, solidScaledPoint d q⟫ +
            u * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2) *
              Real.sqrt (1 - ‖solidScaledPoint d q‖ ^ 2)) *
        (1 - u ^ 2) ^ (μ - 1)) =
      coeff m * ∫ u in (-1 : ℝ)..1,
        (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) m).eval
          (⟪solidScaledPoint d p, solidScaledPoint d q⟫ +
            u * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2) *
              Real.sqrt (1 - ‖solidScaledPoint d q‖ ^ 2)) *
          (1 - u ^ 2) ^ (μ - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [coeff]; ring
  rw [hpull]; dsimp only [coeff]; ring

/-- Boundary ball-addition formula (`μ = 0`, `1 ≤ d`) for `solidReprodKernel`. -/
theorem solidReprodKernel_zero_mu_eq_sum_zonalGegenbauerPoly {d : ℕ} (hd : 1 ≤ d)
    (β γ : ℝ) (n : ℕ) (p q : paraboloidSolid d) :
    let S : ℝ → ℝ := fun u ↦ ∑ m ∈ Finset.range (n + 1),
      ((Polynomial.jacobiPoly ℝ ((m : ℝ) + β + ((d : ℝ) - 1) / 2) γ (n - m)).eval
            (1 - 2 * p.1.2) *
          (Polynomial.jacobiPoly ℝ ((m : ℝ) + β + ((d : ℝ) - 1) / 2) γ (n - m)).eval
            (1 - 2 * q.1.2) /
        solidBasisNormSq d β γ 0 m n) *
        p.1.2 ^ ((m : ℝ) / 2) * q.1.2 ^ ((m : ℝ) / 2) *
        (Polynomial.zonalGegenbauerPoly (((d : ℝ) - 1) / 2) m).eval (solidXi0 d p q u)
    solidReprodKernel d β γ 0 n p q = (S 1 + S (-1)) / 2 := by
  intro S
  rw [solidReprodKernel_def]; dsimp only [S]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [UnitBallJacobi.ballReprodKernel_zero_eq hd m
    (solidScaledPoint_mem_closedBall d p) (solidScaledPoint_mem_closedBall d q)]
  simp only [solidXi0_apply, add_zero, one_mul, neg_one_mul]; ring

/-- Partial-sum kernel `K_n(W_{β, γ, μ}; p, q) = ∑ m ≤ n, P_m(W_{β, γ, μ}; p, q)`. -/
def solidSumKernel (d : ℕ) (β γ μ : ℝ) (n : ℕ) (p q : paraboloidSolid d) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), solidReprodKernel d β γ μ m p q

/-- Definitional unfolding of `solidSumKernel`. -/
theorem solidSumKernel_def (d : ℕ) (β γ μ : ℝ) (n : ℕ) (p q : paraboloidSolid d) :
    solidSumKernel d β γ μ n p q =
      ∑ m ∈ Finset.range (n + 1), solidReprodKernel d β γ μ m p q := by rfl

/-- Symmetry `solidSumKernel d β γ μ n p q = solidSumKernel d β γ μ n q p`. -/
theorem solidSumKernel_symm (d : ℕ) (β γ μ : ℝ) (n : ℕ) (p q : paraboloidSolid d) :
    solidSumKernel d β γ μ n p q = solidSumKernel d β γ μ n q p := by
  rw [solidSumKernel_def, solidSumKernel_def]
  exact Finset.sum_congr rfl fun m _ ↦ solidReprodKernel_symm d β γ μ m p q

/-- Joint continuity of `solidSumKernel d β γ μ n` on `paraboloidSolid d × paraboloidSolid d`. -/
theorem continuous_solidSumKernel (d : ℕ) (β γ μ : ℝ) (n : ℕ) :
    Continuous (Function.uncurry (solidSumKernel d β γ μ n)) := by
  have h : Function.uncurry (solidSumKernel d β γ μ n) = fun pq ↦
      ∑ m ∈ Finset.range (n + 1), Function.uncurry (solidReprodKernel d β γ μ m) pq :=
    funext fun _ ↦ rfl
  rw [h]; exact continuous_finsetSum _ fun m _ ↦ continuous_solidReprodKernel d β γ μ m

@[simp]
theorem solidSumKernel_zero {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (p q : paraboloidSolid d) :
    solidSumKernel d β γ μ 0 p q = 1 := by
  rw [solidSumKernel_def, Finset.sum_range_one, solidReprodKernel_zero hβμ hγ hμ]

/-- Orthogonal projection `proj_n(W_{β, γ, μ}; f)` onto `solidOrthSubmodule d β γ μ n`. -/
def solidProj (d : ℕ) (β γ μ : ℝ) (n : ℕ) (f : paraboloidSolid d → ℝ)
    (p : paraboloidSolid d) : ℝ :=
  ∫ q, f q * solidReprodKernel d β γ μ n p q ∂(paraboloidSolidMeasure d β γ μ)

/-- Definitional unfolding of `solidProj`. -/
theorem solidProj_def (d : ℕ) (β γ μ : ℝ) (n : ℕ) (f : paraboloidSolid d → ℝ)
    (p : paraboloidSolid d) :
    solidProj d β γ μ n f p =
      ∫ q, f q * solidReprodKernel d β γ μ n p q ∂(paraboloidSolidMeasure d β γ μ) := by rfl

/-- Action of `solidProj d β γ μ n` on any basis element `solidBasisFun d β γ μ m' n' P'`. -/
theorem solidProj_solidBasisFun {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (n : ℕ) {m' n' : ℕ} (hm'n' : m' ≤ n') {P' : MvPolynomial (Fin d) ℝ}
    (hP' : P' ∈ UnitBallJacobi.ballOrthogonalSubmodule d μ m') (p : paraboloidSolid d) :
    solidProj d β γ μ n (solidBasisFun d β γ μ m' n' P') p =
      if n = n' then solidBasisFun d β γ μ m' n' P' p else 0 := by
  have : IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) :=
    isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ hμ
  let b := fun m ↦ stdOrthonormalBasis ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m)
  let Pl (m : ℕ) (l : _) : MvPolynomial (Fin d) ℝ :=
    ((UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm (b m l) :
      UnitBallJacobi.ballOrthogonalSubmodule d μ m)
  let term (m : ℕ) (l : _) (q : paraboloidSolid d) : ℝ :=
    (solidBasisFun d β γ μ m n (Pl m l) p / solidBasisNormSq d β γ μ m n) *
      (solidBasisFun d β γ μ m' n' P' q * solidBasisFun d β γ μ m n (Pl m l) q)
  have hint_l (m : ℕ) (l : _) : Integrable (term m l) (paraboloidSolidMeasure d β γ μ) :=
    ((solidBasisFun d β γ μ m' n' P' *
      solidBasisFun d β γ μ m n (Pl m l)).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _
  have hcon : (fun q ↦ solidBasisFun d β γ μ m' n' P' q * solidReprodKernel d β γ μ n p q) =
      fun q ↦ ∑ m ∈ Finset.range (n + 1), ∑ l, term m l q := by
    ext q; rw [solidReprodKernel_eq_sum_basis hμ b n p q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [term, Pl]; ring
  rw [solidProj_def, hcon, MeasureTheory.integral_finsetSum (Finset.range (n + 1)) fun m _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint_l m l]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (∫ q, ∑ l, term m l q ∂(paraboloidSolidMeasure d β γ μ)) =
        if h : m = m' ∧ n = n' then
          ∑ l, ⟪b m' l, UnitBallJacobi.ballOrthogonalEquivLp hμ m' ⟨P', hP'⟩⟫ *
            solidBasisFun d β γ μ m' n' (Pl m' l) p
        else 0 := fun m hm ↦ by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ hint_l m l]
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases hcond : m = m' ∧ n = n'
    · obtain ⟨rfl, rfl⟩ := hcond; simp only [↓reduceDIte, and_self]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [term]
      rw [integral_const_mul, integral_solidBasisFun_mul hd hβμ hγ hμ hm'n' hmn hP'
        ((UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm (b m l)).2,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      have hinn : ⟪UnitBallJacobi.toBallLp d μ P', UnitBallJacobi.toBallLp d μ (Pl m l)⟫ =
          ⟪b m l, UnitBallJacobi.ballOrthogonalEquivLp hμ m ⟨P', hP'⟩⟫ := by
        dsimp only [Pl]
        rw [← UnitBallJacobi.coe_ballOrthogonalEquivLp_apply hμ m ⟨P', hP'⟩,
          ← UnitBallJacobi.coe_ballOrthogonalEquivLp_apply hμ m
            ((UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm (b m l)),
          LinearEquiv.apply_symm_apply, Submodule.coe_inner, real_inner_comm]
      rw [hinn]; field_simp [solidBasisNormSq_ne_zero hβμ hγ m n]
    · have hzero (l : _) : ∫ q, term m l q ∂(paraboloidSolidMeasure d β γ μ) = 0 := by
        dsimp only [term]
        rw [integral_const_mul, integral_solidBasisFun_mul hd hβμ hγ hμ hm'n' hmn hP'
          ((UnitBallJacobi.ballOrthogonalEquivLp hμ m).symm (b m l)).2]
        by_cases hmm : m' = m
        · subst hmm; simp [show n' ≠ n from fun h ↦ hcond ⟨rfl, h.symm⟩]
        · simp [hmm]
      simp only [hzero, Finset.sum_const_zero, dite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
  rw [Finset.sum_congr rfl hterm]
  by_cases hnn' : n = n'
  · subst hnn'; rw [Finset.sum_eq_single m']
    · simp only [and_self, ↓reduceDIte, ite_true]
      have hrepr := congrArg (UnitBallJacobi.ballOrthogonalEquivLp hμ m').symm
        ((b m').sum_repr' (UnitBallJacobi.ballOrthogonalEquivLp hμ m' ⟨P', hP'⟩))
      rw [LinearEquiv.symm_apply_apply, map_sum] at hrepr
      have h2 := congrArg (fun Z : UnitBallJacobi.ballOrthogonalSubmodule d μ m' ↦
        MvPolynomial.eval (solidScaledPoint d p) (Z : MvPolynomial (Fin d) ℝ)) hrepr
      simp only [Submodule.coe_sum, map_sum, map_smul, Submodule.coe_smul_of_tower,
        MvPolynomial.smul_eval] at h2
      rw [solidBasisFun_apply_scaledPoint hμ hP' n p, ← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [solidBasisFun_apply_scaledPoint hμ
        ((UnitBallJacobi.ballOrthogonalEquivLp hμ m').symm (b m' l)).2 n p]; ring
    · intro m _ hmm; exact dite_eq_right_iff.mpr fun h ↦ absurd h.1 hmm
    · intro hm'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm'n')) hm'
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hnn' h).elim)]
    exact Finset.sum_eq_zero fun _ _ ↦ dite_eq_right_iff.mpr fun h ↦ absurd h.2 hnn'

/-- Reproducing property of `solidSumKernel d β γ μ n` on `solidPolyLeSubmodule d n`. -/
theorem integral_mul_solidSumKernel_eq_of_mem_solidPolyLeSubmodule {d : ℕ} (hd : 1 ≤ d)
    {β γ μ : ℝ} (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (n : ℕ) {Q : C(paraboloidSolid d, ℝ)} (hQ : Q ∈ solidPolyLeSubmodule d n)
    (p : paraboloidSolid d) :
    ∫ q, Q q * solidSumKernel d β γ μ n p q ∂(paraboloidSolidMeasure d β γ μ) = Q p := by
  have : IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) :=
    isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ hμ
  have hcontK : Continuous (fun q ↦ solidSumKernel d β γ μ n p q) :=
    (continuous_solidSumKernel d β γ μ n).comp₂ continuous_const continuous_id
  have hint_Q (R : C(paraboloidSolid d, ℝ)) :
      Integrable (fun q ↦ R q * solidSumKernel d β γ μ n p q)
        (paraboloidSolidMeasure d β γ μ) :=
    (R.continuous.mul hcontK).integrable_of_hasCompactSupport (.of_compactSpace _)
  let b := fun m ↦ stdOrthonormalBasis ℝ (UnitBallJacobi.ballOrthogonalLpSubmodule d μ m)
  let S : Submodule ℝ C(paraboloidSolid d, ℝ) :=
    { carrier := {R | ∫ q, R q * solidSumKernel d β γ μ n p q ∂(paraboloidSolidMeasure d β γ μ) =
        R p}
      zero_mem' := by simp
      add_mem' := fun {R₁ R₂} h₁ h₂ ↦ by
        dsimp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        simp only [ContinuousMap.add_apply, add_mul]
        rw [integral_add (hint_Q R₁) (hint_Q R₂), h₁, h₂]
      smul_mem' := fun c {R} hR ↦ by
        dsimp only [Set.mem_ofPred_eq] at hR ⊢
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, hR] }
  have hle : solidPolyLeSubmodule d n ≤ S := by
    rw [solidPolyLeSubmodule_eq_biSup_solidOrthSubmodule hd hβμ hγ hμ n]
    refine iSup₂_le fun k hk R hR ↦ ?_
    let hbasis_k := solidOrthBasis hd hβμ hγ hμ b k
    have hR_sum : R = ∑ idx, (hbasis_k.repr ⟨R, hR⟩ idx) •
        ((hbasis_k idx : solidOrthSubmodule d β γ μ k) : C(paraboloidSolid d, ℝ)) := by
      conv_lhs =>
        rw [show R = ((⟨R, hR⟩ : solidOrthSubmodule d β γ μ k) : C(paraboloidSolid d, ℝ))
            from rfl,
          ← hbasis_k.sum_repr ⟨R, hR⟩, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hR_sum]
    refine Submodule.sum_mem S fun idx _ ↦ Submodule.smul_mem S _ ?_
    dsimp only [hbasis_k]; rw [coe_solidOrthBasis_apply]
    let Pidx : MvPolynomial (Fin d) ℝ :=
      ((UnitBallJacobi.ballOrthogonalEquivLp hμ idx.1.1).symm (b idx.1.1 idx.2) :
        UnitBallJacobi.ballOrthogonalSubmodule d μ idx.1.1)
    change ∫ q, solidBasisFun d β γ μ idx.1.1 k Pidx q * solidSumKernel d β γ μ n p q
      ∂(paraboloidSolidMeasure d β γ μ) = solidBasisFun d β γ μ idx.1.1 k Pidx p
    have hsum_fn : (fun q ↦ solidBasisFun d β γ μ idx.1.1 k Pidx q *
          solidSumKernel d β γ μ n p q) =
        fun q ↦ ∑ m ∈ Finset.range (n + 1),
          solidBasisFun d β γ μ idx.1.1 k Pidx q * solidReprodKernel d β γ μ m p q := by
      ext q; rw [solidSumKernel_def, Finset.mul_sum]
    have hint_m (m : ℕ) : Integrable
        (fun q ↦ solidBasisFun d β γ μ idx.1.1 k Pidx q * solidReprodKernel d β γ μ m p q)
        (paraboloidSolidMeasure d β γ μ) :=
      ((solidBasisFun d β γ μ idx.1.1 k Pidx).continuous.mul
        ((continuous_solidReprodKernel d β γ μ m).comp₂ continuous_const continuous_id))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hsum_fn, MeasureTheory.integral_finsetSum (Finset.range (n + 1)) fun m _ ↦ hint_m m]
    have hterm (m : ℕ) : (∫ q, solidBasisFun d β γ μ idx.1.1 k Pidx q *
          solidReprodKernel d β γ μ m p q ∂(paraboloidSolidMeasure d β γ μ)) =
        if m = k then solidBasisFun d β γ μ idx.1.1 k Pidx p else 0 := by
      rw [← solidProj_def]
      exact solidProj_solidBasisFun hd hβμ hγ hμ m (Nat.lt_succ_iff.mp idx.1.2)
        ((UnitBallJacobi.ballOrthogonalEquivLp hμ idx.1.1).symm (b idx.1.1 idx.2)).2 p
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [hmk]
    · intro hk_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_not
  exact hle hQ

end Papers.arxiv_2108_00247


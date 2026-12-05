module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Double Sphere Model and Complete Aggregation

This module formalizes Section 2.1 of Seung-Yeal Ha, Dohyun Kim, and Hansol Park,
*An algebraic approach for the weak coupling of multiple Lohe tensor models*
(`arXiv:2112.14272v1`, `main.tex`), covering the decoupled and
weakly coupled double sphere models, unit-sphere invariance, global existence and uniqueness,
and exponential complete aggregation for homogeneous ensembles with positively correlated initial
data.

## Main declarations

- `Papers.arxiv_2112_14272.inner_toEuclideanLin_skew_add`,
  `Papers.arxiv_2112_14272.inner_toEuclideanLin_skew_self`:
  antisymmetry and vanishing quadratic form for real skew-symmetric matrices acting on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2112_14272.IsDecoupledDoubleSphereSol`,
  `Papers.arxiv_2112_14272.isDecoupledDoubleSphereSol_iff`:
  global Cauchy-problem solution predicate for the decoupled pair of swarm sphere models.
- `Papers.arxiv_2112_14272.IsDoubleSphereSol`,
  `Papers.arxiv_2112_14272.isDoubleSphereSol_iff`:
  global Cauchy-problem solution predicate for the weakly coupled double sphere model on
  $\mathbb{S}^{d_1 - 1} \times \mathbb{S}^{d_2 - 1}$.
- `Papers.arxiv_2112_14272.IsDoubleSphereSol.norm_eq_one`,
  `Papers.arxiv_2112_14272.IsDecoupledDoubleSphereSol.norm_eq_one`:
  unit-sphere invariance on $\mathbb{R}$.
- `Papers.arxiv_2112_14272.existsUnique_doubleSphereSol`:
  global existence and uniqueness on $\mathbb{R}$ for the double sphere Cauchy problem when $N > 0$.
- `Papers.arxiv_2112_14272.doubleSphere_complete_aggregation`:
  exponential complete aggregation and convergence of ensemble diameters to zero for homogeneous
  skew-symmetric free flows and positively correlated initial configurations.
- `Papers.arxiv_2112_14272.doubleSphere_complete_aggregation_witness`:
  concrete non-degenerate witness with $N = 2$, $d_1 = 2$, $d_2 = 3$, nonzero $\Omega, \Lambda$,
  and distinct initial vectors.

## Source correspondence

- `main.tex`, Section 2.1:
  - Eq. `\eqref{B-0}` (lines 215–224):
    `Papers.arxiv_2112_14272.IsDecoupledDoubleSphereSol`,
    `Papers.arxiv_2112_14272.IsDecoupledDoubleSphereSol.norm_eq_one`.
  - Eq. `\eqref{B-1}` (lines 232–238):
    `Papers.arxiv_2112_14272.IsDoubleSphereSol`,
    `Papers.arxiv_2112_14272.IsDoubleSphereSol.norm_eq_one`,
    `Papers.arxiv_2112_14272.existsUnique_doubleSphereSol`.
  - Proposition 2.1 (`\label{P2.1}`, lines 244–254):
    `Papers.arxiv_2112_14272.doubleSphere_complete_aggregation`,
    `Papers.arxiv_2112_14272.doubleSphere_complete_aggregation_witness`.

## Source discrepancy notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Skew-Symmetric Matrices on Euclidean Space -/

section SkewSymmetric

/-- A real skew-symmetric matrix `Ω` (`Ωᵀ = -Ω`) acts antisymmetrically with respect to the
Euclidean inner product: `⟪x, Ω.toEuclideanLin y⟫_ℝ + ⟪Ω.toEuclideanLin x, y⟫_ℝ = 0`. -/
theorem inner_toEuclideanLin_skew_add {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, Ω.toEuclideanLin y⟫_ℝ + ⟪Ω.toEuclideanLin x, y⟫_ℝ = 0 := by
  have hadj : Ω.toEuclideanLin.adjoint = -Ω.toEuclideanLin := by
    calc
      Ω.toEuclideanLin.adjoint = Ωᴴ.toEuclideanLin :=
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint Ω).symm
      _ = Ωᵀ.toEuclideanLin := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = (-Ω).toEuclideanLin := by rw [hΩ]
      _ = -Ω.toEuclideanLin := map_neg _ _
  have hinner : ⟪Ω.toEuclideanLin x, y⟫_ℝ = -⟪x, Ω.toEuclideanLin y⟫_ℝ := by
    calc
      ⟪Ω.toEuclideanLin x, y⟫_ℝ = ⟪x, Ω.toEuclideanLin.adjoint y⟫_ℝ :=
        (LinearMap.adjoint_inner_right Ω.toEuclideanLin x y).symm
      _ = ⟪x, -Ω.toEuclideanLin y⟫_ℝ := by rw [hadj, LinearMap.neg_apply]
      _ = -⟪x, Ω.toEuclideanLin y⟫_ℝ := inner_neg_right _ _
  linarith

/-- A real skew-symmetric matrix `Ω` (`Ωᵀ = -Ω`) has vanishing quadratic form on
`EuclideanSpace ℝ (Fin d)`. -/
theorem inner_toEuclideanLin_skew_self {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, Ω.toEuclideanLin x⟫_ℝ = 0 := by
  have h := inner_toEuclideanLin_skew_add hΩ x x
  have hc : ⟪Ω.toEuclideanLin x, x⟫_ℝ = ⟪x, Ω.toEuclideanLin x⟫_ℝ := real_inner_comm _ _
  linarith

end SkewSymmetric

/-! ### 2. Decoupled and Coupled Double Sphere Models -/

section Models

/-- Global Cauchy-problem solution predicate for the decoupled pair of swarm sphere models on
`EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)` with natural-frequency matrices `Ω, Λ`
and coupling strength `κ`. -/
def IsDecoupledDoubleSphereSol {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ)
    (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (u₀ : Fin N → EuclideanSpace ℝ (Fin d₁))
    (v₀ : Fin N → EuclideanSpace ℝ (Fin d₂))
    (u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁))
    (v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)) : Prop :=
  (∀ j, u 0 j = u₀ j) ∧
  (∀ j, v 0 j = v₀ j) ∧
  (∀ j, ‖u₀ j‖ = 1) ∧
  (∀ j, ‖v₀ j‖ = 1) ∧
  (∀ t j, HasDerivAt (fun s ↦ u s j)
    ((Ω j).toEuclideanLin (u t j) +
      (1 / (N : ℝ)) • ∑ k : Fin N, κ • (u t k - ⟪u t k, u t j⟫_ℝ • u t j)) t) ∧
  (∀ t j, HasDerivAt (fun s ↦ v s j)
    ((Λ j).toEuclideanLin (v t j) +
      (1 / (N : ℝ)) • ∑ k : Fin N, κ • (v t k - ⟪v t k, v t j⟫_ℝ • v t j)) t)

/-- Definitional characterization of
`Papers.arxiv_2112_14272.IsDecoupledDoubleSphereSol`. -/
@[simp, grind =]
theorem isDecoupledDoubleSphereSol_iff {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ)
    (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (u₀ : Fin N → EuclideanSpace ℝ (Fin d₁))
    (v₀ : Fin N → EuclideanSpace ℝ (Fin d₂))
    (u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁))
    (v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)) :
    IsDecoupledDoubleSphereSol κ Ω Λ u₀ v₀ u v ↔
      (∀ j, u 0 j = u₀ j) ∧ (∀ j, v 0 j = v₀ j) ∧
      (∀ j, ‖u₀ j‖ = 1) ∧ (∀ j, ‖v₀ j‖ = 1) ∧
      (∀ t j, HasDerivAt (fun s ↦ u s j)
        ((Ω j).toEuclideanLin (u t j) +
          (1 / (N : ℝ)) • ∑ k : Fin N, κ • (u t k - ⟪u t k, u t j⟫_ℝ • u t j)) t) ∧
      (∀ t j, HasDerivAt (fun s ↦ v s j)
        ((Λ j).toEuclideanLin (v t j) +
          (1 / (N : ℝ)) • ∑ k : Fin N, κ • (v t k - ⟪v t k, v t j⟫_ℝ • v t j)) t) :=
  Iff.rfl

/-- Global Cauchy-problem solution predicate for the weakly coupled double sphere model on
`EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)` with natural-frequency matrices `Ω, Λ`
and coupling strength `κ`. -/
def IsDoubleSphereSol {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ)
    (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (u₀ : Fin N → EuclideanSpace ℝ (Fin d₁))
    (v₀ : Fin N → EuclideanSpace ℝ (Fin d₂))
    (u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁))
    (v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)) : Prop :=
  (∀ j, u 0 j = u₀ j) ∧
  (∀ j, v 0 j = v₀ j) ∧
  (∀ j, ‖u₀ j‖ = 1) ∧
  (∀ j, ‖v₀ j‖ = 1) ∧
  (∀ t j, HasDerivAt (fun s ↦ u s j)
    ((Ω j).toEuclideanLin (u t j) +
      (1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪v t j, v t k⟫_ℝ) • (u t k - ⟪u t k, u t j⟫_ℝ • u t j)) t) ∧
  (∀ t j, HasDerivAt (fun s ↦ v s j)
    ((Λ j).toEuclideanLin (v t j) +
      (1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪u t j, u t k⟫_ℝ) • (v t k - ⟪v t k, v t j⟫_ℝ • v t j)) t)

/-- Definitional characterization of `Papers.arxiv_2112_14272.IsDoubleSphereSol`. -/
@[simp, grind =]
theorem isDoubleSphereSol_iff {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ)
    (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (u₀ : Fin N → EuclideanSpace ℝ (Fin d₁))
    (v₀ : Fin N → EuclideanSpace ℝ (Fin d₂))
    (u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁))
    (v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)) :
    IsDoubleSphereSol κ Ω Λ u₀ v₀ u v ↔
      (∀ j, u 0 j = u₀ j) ∧ (∀ j, v 0 j = v₀ j) ∧
      (∀ j, ‖u₀ j‖ = 1) ∧ (∀ j, ‖v₀ j‖ = 1) ∧
      (∀ t j, HasDerivAt (fun s ↦ u s j)
        ((Ω j).toEuclideanLin (u t j) +
          (1 / (N : ℝ)) • ∑ k : Fin N,
            (κ * ⟪v t j, v t k⟫_ℝ) • (u t k - ⟪u t k, u t j⟫_ℝ • u t j)) t) ∧
      (∀ t j, HasDerivAt (fun s ↦ v s j)
        ((Λ j).toEuclideanLin (v t j) +
          (1 / (N : ℝ)) • ∑ k : Fin N,
            (κ * ⟪u t j, u t k⟫_ℝ) • (v t k - ⟪v t k, v t j⟫_ℝ • v t j)) t) :=
  Iff.rfl

section Accessors

variable {N d₁ d₂ : ℕ} {κ : ℝ}
  {Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
  {u₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {v₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
  {u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}

/-- Initial value of the first ensemble in a decoupled double sphere solution. -/
lemma IsDecoupledDoubleSphereSol.init_u (hsol : IsDecoupledDoubleSphereSol κ Ω Λ u₀ v₀ u v)
    (j : Fin N) : u 0 j = u₀ j := hsol.1 j

/-- Initial value of the second ensemble in a decoupled double sphere solution. -/
lemma IsDecoupledDoubleSphereSol.init_v (hsol : IsDecoupledDoubleSphereSol κ Ω Λ u₀ v₀ u v)
    (j : Fin N) : v 0 j = v₀ j := hsol.2.1 j

/-- Unit-norm condition on initial data for the first ensemble in a decoupled solution. -/
lemma IsDecoupledDoubleSphereSol.norm_init_u (hsol : IsDecoupledDoubleSphereSol κ Ω Λ u₀ v₀ u v)
    (j : Fin N) : ‖u₀ j‖ = 1 := hsol.2.2.1 j

/-- Unit-norm condition on initial data for the second ensemble in a decoupled solution. -/
lemma IsDecoupledDoubleSphereSol.norm_init_v (hsol : IsDecoupledDoubleSphereSol κ Ω Λ u₀ v₀ u v)
    (j : Fin N) : ‖v₀ j‖ = 1 := hsol.2.2.2.1 j

/-- Differential equation for the first ensemble in a decoupled double sphere solution. -/
lemma IsDecoupledDoubleSphereSol.hasDerivAt_u (hsol : IsDecoupledDoubleSphereSol κ Ω Λ u₀ v₀ u v)
    (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s ↦ u s j) ((Ω j).toEuclideanLin (u t j) +
      (1 / (N : ℝ)) • ∑ k : Fin N, κ • (u t k - ⟪u t k, u t j⟫_ℝ • u t j)) t :=
  hsol.2.2.2.2.1 t j

/-- Differential equation for the second ensemble in a decoupled double sphere solution. -/
lemma IsDecoupledDoubleSphereSol.hasDerivAt_v (hsol : IsDecoupledDoubleSphereSol κ Ω Λ u₀ v₀ u v)
    (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s ↦ v s j) ((Λ j).toEuclideanLin (v t j) +
      (1 / (N : ℝ)) • ∑ k : Fin N, κ • (v t k - ⟪v t k, v t j⟫_ℝ • v t j)) t :=
  hsol.2.2.2.2.2 t j

/-- Initial value of the first ensemble in a double sphere solution. -/
lemma IsDoubleSphereSol.init_u (hsol : IsDoubleSphereSol κ Ω Λ u₀ v₀ u v) (j : Fin N) :
    u 0 j = u₀ j := hsol.1 j

/-- Initial value of the second ensemble in a double sphere solution. -/
lemma IsDoubleSphereSol.init_v (hsol : IsDoubleSphereSol κ Ω Λ u₀ v₀ u v) (j : Fin N) :
    v 0 j = v₀ j := hsol.2.1 j

/-- Unit-norm condition on initial data for the first ensemble in a double sphere solution. -/
lemma IsDoubleSphereSol.norm_init_u (hsol : IsDoubleSphereSol κ Ω Λ u₀ v₀ u v) (j : Fin N) :
    ‖u₀ j‖ = 1 := hsol.2.2.1 j

/-- Unit-norm condition on initial data for the second ensemble in a double sphere solution. -/
lemma IsDoubleSphereSol.norm_init_v (hsol : IsDoubleSphereSol κ Ω Λ u₀ v₀ u v) (j : Fin N) :
    ‖v₀ j‖ = 1 := hsol.2.2.2.1 j

/-- Differential equation for the first ensemble in a double sphere solution. -/
lemma IsDoubleSphereSol.hasDerivAt_u (hsol : IsDoubleSphereSol κ Ω Λ u₀ v₀ u v)
    (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s ↦ u s j) ((Ω j).toEuclideanLin (u t j) +
      (1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪v t j, v t k⟫_ℝ) • (u t k - ⟪u t k, u t j⟫_ℝ • u t j)) t :=
  hsol.2.2.2.2.1 t j

/-- Differential equation for the second ensemble in a double sphere solution. -/
lemma IsDoubleSphereSol.hasDerivAt_v (hsol : IsDoubleSphereSol κ Ω Λ u₀ v₀ u v)
    (t : ℝ) (j : Fin N) :
    HasDerivAt (fun s ↦ v s j) ((Λ j).toEuclideanLin (v t j) +
      (1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪u t j, u t k⟫_ℝ) • (v t k - ⟪v t k, v t j⟫_ℝ • v t j)) t :=
  hsol.2.2.2.2.2 t j

end Accessors

end Models

/-! ### 3. Unit-Sphere Invariance -/

section SphereInvariance

private lemma inner_swarm_rhs_self {N d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) (w : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    ⟪x j, Ω.toEuclideanLin (x j) +
      (1 / (N : ℝ)) • ∑ k : Fin N, w k • (x k - ⟪x k, x j⟫_ℝ • x j)⟫_ℝ =
      -((1 / (N : ℝ)) * ∑ k : Fin N, w k * ⟪x k, x j⟫_ℝ) * (‖x j‖ ^ 2 - 1) := by
  have hskew := inner_toEuclideanLin_skew_self hΩ (x j)
  rw [inner_add_right, hskew, zero_add, inner_smul_right, inner_sum]
  have hterm : ∀ k : Fin N,
      ⟪x j, w k • (x k - ⟪x k, x j⟫_ℝ • x j)⟫_ℝ =
        -(w k * ⟪x k, x j⟫_ℝ) * (‖x j‖ ^ 2 - 1) := fun k ↦ by
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (x j) (x k)]
    ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]
  ring

private lemma eq_one_on_Icc_of_hasDerivAt_mul_sub_one {T : ℝ} {g α : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 T)) (hg0 : g 0 = 1)
    (hg_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt g (α t * (g t - 1)) t)
    (hα_cont : ContinuousOn α (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, g t = 1 := by
  let E : ℝ → ℝ := fun t ↦ (g t - 1) ^ 2
  have hE_cont : ContinuousOn E (Icc 0 T) := (hg_cont.sub continuousOn_const).pow 2
  have hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E (2 * α t * E t) t := fun t ht ↦ by
    refine (((hg_deriv t ht).sub_const 1).pow 2).congr_deriv ?_
    simp only [E, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
    (continuousOn_const.mul hα_cont)).bddAbove
  have hE_le : ∀ t ∈ Ioo 0 T, deriv E t ≤ C * E t := fun t ht ↦ by
    rw [(hE_deriv t ht).deriv]
    exact mul_le_mul_of_nonneg_right (hC ⟨t, Ioo_subset_Icc_self ht, rfl⟩) (sq_nonneg _)
  have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) (by simp [E, hg0]) (fun _ _ ↦ sq_nonneg _) hE_le
  intro t ht
  linarith [sq_eq_zero_iff.1 (hzero ht)]

private lemma norm_eq_one_on_Icc_of_hasDerivAt {N d : ℕ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) {T : ℝ}
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {w : ℝ → Fin N → Fin N → ℝ}
    (hu_cont : ∀ j, ContinuousOn (fun s ↦ u s j) (Icc 0 T))
    (hw_cont : ∀ j k, ContinuousOn (fun s ↦ w s j k) (Icc 0 T))
    (hu0 : ∀ j, ‖u 0 j‖ = 1)
    (hu_deriv : ∀ t ∈ Ioo 0 T, ∀ j, HasDerivAt (fun s ↦ u s j)
      ((Ω j).toEuclideanLin (u t j) +
        (1 / (N : ℝ)) • ∑ k : Fin N, w t j k • (u t k - ⟪u t k, u t j⟫_ℝ • u t j)) t) :
    ∀ t ∈ Icc 0 T, ∀ j, ‖u t j‖ = 1 := by
  intro t ht j
  let g : ℝ → ℝ := fun s ↦ ‖u s j‖ ^ 2
  let α : ℝ → ℝ := fun s ↦ -2 * ((1 / (N : ℝ)) * ∑ k : Fin N, w s j k * ⟪u s k, u s j⟫_ℝ)
  have hα_cont : ContinuousOn α (Icc 0 T) := fun s hs ↦
    ((tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_finsetSum _ fun k _ ↦
      ((hw_cont j k s hs).mul (((hu_cont k).inner (hu_cont j)) s hs))))))
  have hg_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt g (α s * (g s - 1)) s := fun s hs ↦ by
    refine (hu_deriv s hs j).norm_sq.congr_deriv ?_
    rw [inner_swarm_rhs_self (hΩ j) (w s j) (u s) j]
    simp only [g, α]; ring
  have hgt := eq_one_on_Icc_of_hasDerivAt_mul_sub_one ((hu_cont j).norm.pow 2)
    (by simp [hu0 j]) hg_deriv hα_cont t ht
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa [g] using hgt)

private lemma norm_eq_one_all_of_hasDerivAt {N d : ℕ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} (hΩ : ∀ j, (Ω j)ᵀ = -Ω j)
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {w : ℝ → Fin N → Fin N → ℝ}
    (hw_cont : ∀ j k, Continuous (fun s ↦ w s j k)) (hu0 : ∀ j, ‖u 0 j‖ = 1)
    (hu_deriv : ∀ t j, HasDerivAt (fun s ↦ u s j)
      ((Ω j).toEuclideanLin (u t j) +
        (1 / (N : ℝ)) • ∑ k : Fin N, w t j k • (u t k - ⟪u t k, u t j⟫_ℝ • u t j)) t) :
    ∀ t j, ‖u t j‖ = 1 := by
  have hu_cont : ∀ j, Continuous (fun s ↦ u s j) := fun j ↦
    continuous_iff_continuousAt.2 fun s ↦ (hu_deriv s j).continuousAt
  intro t j
  rcases le_total 0 t with ht | ht
  · exact norm_eq_one_on_Icc_of_hasDerivAt hΩ (fun k ↦ (hu_cont k).continuousOn)
      (fun a b ↦ (hw_cont a b).continuousOn) hu0 (fun s _ k ↦ hu_deriv s k) t ⟨ht, le_rfl⟩ j
  · have hrev := norm_eq_one_on_Icc_of_hasDerivAt (N := N) (d := d)
      (Ω := fun k ↦ -Ω k) (fun k ↦ by rw [Matrix.transpose_neg, hΩ k, neg_neg])
      (u := fun s k ↦ u (-s) k) (w := fun s a b ↦ -w (-s) a b)
      (fun k ↦ ((hu_cont k).comp continuous_neg).continuousOn)
      (fun a b ↦ ((hw_cont a b).comp continuous_neg).neg.continuousOn)
      (fun k ↦ by simpa using hu0 k)
      (fun s _ k ↦ by
        have hcomp : HasDerivAt (fun r ↦ u (-r) k) (-((Ω k).toEuclideanLin (u (-s) k) +
            (1 / (N : ℝ)) • ∑ m : Fin N,
              w (-s) k m • (u (-s) m - ⟪u (-s) m, u (-s) k⟫_ℝ • u (-s) k))) s := by
          simpa only [Function.comp_def, neg_one_smul] using
            (hu_deriv (-s) k).scomp s (hasDerivAt_neg s)
        refine hcomp.congr_deriv ?_
        simp only [map_neg, LinearMap.neg_apply, neg_smul, Finset.sum_neg_distrib, smul_neg]
        abel)
      (-t) ⟨neg_nonneg.2 ht, le_rfl⟩ j
    simpa only [neg_neg] using hrev

/-- Every global solution of the coupled double sphere system `\eqref{B-1}` with skew-symmetric
natural frequencies remains on the product of unit spheres `‖u t j‖ = 1` and `‖v t j‖ = 1` for
all `t : ℝ` and all `j : Fin N`. -/
theorem IsDoubleSphereSol.norm_eq_one {N d₁ d₂ : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {u₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {v₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (hΛ : ∀ j, (Λ j)ᵀ = -Λ j)
    (hsol : IsDoubleSphereSol κ Ω Λ u₀ v₀ u v) :
    ∀ t j, ‖u t j‖ = 1 ∧ ‖v t j‖ = 1 := by
  have hu_cont : ∀ j, Continuous (fun s ↦ u s j) := fun j ↦
    continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_u s j).continuousAt
  have hv_cont : ∀ j, Continuous (fun s ↦ v s j) := fun j ↦
    continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_v s j).continuousAt
  have hu_all := norm_eq_one_all_of_hasDerivAt hΩ (w := fun s j k ↦ κ * ⟪v s j, v s k⟫_ℝ)
    (fun j k ↦ continuous_const.mul ((hv_cont j).inner (hv_cont k)))
    (fun j ↦ by rw [hsol.init_u j, hsol.norm_init_u j]) hsol.hasDerivAt_u
  have hv_all := norm_eq_one_all_of_hasDerivAt hΛ (w := fun s j k ↦ κ * ⟪u s j, u s k⟫_ℝ)
    (fun j k ↦ continuous_const.mul ((hu_cont j).inner (hu_cont k)))
    (fun j ↦ by rw [hsol.init_v j, hsol.norm_init_v j]) hsol.hasDerivAt_v
  exact fun t j ↦ ⟨hu_all t j, hv_all t j⟩

/-- Every global solution of the decoupled double sphere system `\eqref{B-0}` with skew-symmetric
natural frequencies remains on the product of unit spheres `‖u t j‖ = 1` and `‖v t j‖ = 1` for
all `t : ℝ` and all `j : Fin N`. -/
theorem IsDecoupledDoubleSphereSol.norm_eq_one {N d₁ d₂ : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    {u₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {v₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (hΛ : ∀ j, (Λ j)ᵀ = -Λ j)
    (hsol : IsDecoupledDoubleSphereSol κ Ω Λ u₀ v₀ u v) :
    ∀ t j, ‖u t j‖ = 1 ∧ ‖v t j‖ = 1 := by
  have hu_all := norm_eq_one_all_of_hasDerivAt hΩ (w := fun _ _ _ ↦ κ)
    (fun _ _ ↦ continuous_const) (fun j ↦ by rw [hsol.init_u j, hsol.norm_init_u j])
    hsol.hasDerivAt_u
  have hv_all := norm_eq_one_all_of_hasDerivAt hΛ (w := fun _ _ _ ↦ κ)
    (fun _ _ ↦ continuous_const) (fun j ↦ by rw [hsol.init_v j, hsol.norm_init_v j])
    hsol.hasDerivAt_v
  exact fun t j ↦ ⟨hu_all t j, hv_all t j⟩

end SphereInvariance

/-! ### 4. Global Existence and Uniqueness -/

section WellPosedness

private abbrev DoubleSphereState (N d₁ d₂ : ℕ) :=
  (Fin N → EuclideanSpace ℝ (Fin d₁)) × (Fin N → EuclideanSpace ℝ (Fin d₂))

private def doubleSphereField {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (x : DoubleSphereState N d₁ d₂) : DoubleSphereState N d₁ d₂ :=
  (fun j ↦ (Ω j).toEuclideanLin (x.1 j) + (1 / (N : ℝ)) • ∑ k : Fin N,
    (κ * ⟪x.2 j, x.2 k⟫_ℝ) • (x.1 k - ⟪x.1 k, x.1 j⟫_ℝ • x.1 j),
   fun j ↦ (Λ j).toEuclideanLin (x.2 j) + (1 / (N : ℝ)) • ∑ k : Fin N,
    (κ * ⟪x.1 j, x.1 k⟫_ℝ) • (x.2 k - ⟪x.2 k, x.2 j⟫_ℝ • x.2 j))

private lemma doubleSphereField_zero {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ) :
    doubleSphereField κ Ω Λ 0 = 0 := by
  ext j i <;> simp [doubleSphereField]

private lemma neg_doubleSphereField {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (x : DoubleSphereState N d₁ d₂) :
    -doubleSphereField κ Ω Λ x = doubleSphereField (-κ) (-Ω) (-Λ) x := by
  ext j i <;> simp [doubleSphereField] <;> ring

private lemma abs_inner_sub_inner_le {d : ℕ} {a a' b b' : EuclideanSpace ℝ (Fin d)}
    (ha : ‖a‖ ≤ 2) (hb' : ‖b'‖ ≤ 2) {δ : ℝ}
    (hda : ‖a - a'‖ ≤ δ) (hdb : ‖b - b'‖ ≤ δ) :
    |⟪b, a⟫_ℝ - ⟪b', a'⟫_ℝ| ≤ 4 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg (a - a')).trans hda
  have heq : ⟪b, a⟫_ℝ - ⟪b', a'⟫_ℝ = ⟪b - b', a⟫_ℝ + ⟪b', a - a'⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  calc |⟪b, a⟫_ℝ - ⟪b', a'⟫_ℝ| ≤ |⟪b - b', a⟫_ℝ| + |⟪b', a - a'⟫_ℝ| := heq ▸ abs_add_le _ _
    _ ≤ ‖b - b'‖ * ‖a‖ + ‖b'‖ * ‖a - a'‖ := by gcongr <;> exact abs_real_inner_le_norm _ _
    _ ≤ δ * 2 + 2 * δ := by gcongr
    _ = 4 * δ := by ring

private lemma norm_doubleSphereField_term_sub_le {d₁ d₂ : ℕ} (κ : ℝ)
    {u u' w w' : EuclideanSpace ℝ (Fin d₁)} {v₁ v₁' v₂ v₂' : EuclideanSpace ℝ (Fin d₂)}
    (hu : ‖u‖ ≤ 2) (hu' : ‖u'‖ ≤ 2) (hw : ‖w‖ ≤ 2) (hw' : ‖w'‖ ≤ 2)
    (hv₁' : ‖v₁'‖ ≤ 2) (hv₂ : ‖v₂‖ ≤ 2) (hv₂' : ‖v₂'‖ ≤ 2)
    {δ : ℝ} (hdu : ‖u - u'‖ ≤ δ) (hdw : ‖w - w'‖ ≤ δ)
    (hdv₁ : ‖v₁ - v₁'‖ ≤ δ) (hdv₂ : ‖v₂ - v₂'‖ ≤ δ) :
    ‖(κ * ⟪v₁, v₂⟫_ℝ) • (w - ⟪w, u⟫_ℝ • u) -
      (κ * ⟪v₁', v₂'⟫_ℝ) • (w' - ⟪w', u'⟫_ℝ • u')‖ ≤ 92 * |κ| * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg (u - u')).trans hdu
  have hwu : |⟪w, u⟫_ℝ| ≤ 4 :=
    (abs_real_inner_le_norm w u).trans (by nlinarith [norm_nonneg w, norm_nonneg u])
  have h1 : ‖w - ⟪w, u⟫_ℝ • u‖ ≤ 10 := by
    calc ‖w - ⟪w, u⟫_ℝ • u‖ ≤ ‖w‖ + |⟪w, u⟫_ℝ| * ‖u‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using norm_sub_le w (⟪w, u⟫_ℝ • u)
      _ ≤ 2 + 4 * 2 := by gcongr
      _ = 10 := by norm_num
  have h2 : |⟪v₁, v₂⟫_ℝ - ⟪v₁', v₂'⟫_ℝ| ≤ 4 * δ :=
    abs_inner_sub_inner_le hv₂ hv₁' hdv₂ hdv₁
  have h3 : |⟪v₁', v₂'⟫_ℝ| ≤ 4 :=
    (abs_real_inner_le_norm v₁' v₂').trans (by nlinarith [norm_nonneg v₁', norm_nonneg v₂'])
  have h4 : |⟪w, u⟫_ℝ - ⟪w', u'⟫_ℝ| ≤ 4 * δ :=
    abs_inner_sub_inner_le hu hw' hdu hdw
  have h5 : |⟪w', u'⟫_ℝ| ≤ 4 :=
    (abs_real_inner_le_norm w' u').trans (by nlinarith [norm_nonneg w', norm_nonneg u'])
  have h6 : ‖⟪w, u⟫_ℝ • u - ⟪w', u'⟫_ℝ • u'‖ ≤ 12 * δ := by
    have heq : ⟪w, u⟫_ℝ • u - ⟪w', u'⟫_ℝ • u' =
        (⟪w, u⟫_ℝ - ⟪w', u'⟫_ℝ) • u + ⟪w', u'⟫_ℝ • (u - u') := by rw [sub_smul, smul_sub]; abel
    calc ‖⟪w, u⟫_ℝ • u - ⟪w', u'⟫_ℝ • u'‖
        ≤ ‖(⟪w, u⟫_ℝ - ⟪w', u'⟫_ℝ) • u‖ + ‖⟪w', u'⟫_ℝ • (u - u')‖ :=
          heq ▸ norm_add_le _ _
      _ = |⟪w, u⟫_ℝ - ⟪w', u'⟫_ℝ| * ‖u‖ + |⟪w', u'⟫_ℝ| * ‖u - u'‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (4 * δ) * 2 + 4 * δ := by gcongr
      _ = 12 * δ := by ring
  have h7 : ‖(w - ⟪w, u⟫_ℝ • u) - (w' - ⟪w', u'⟫_ℝ • u')‖ ≤ 13 * δ := by
    have heq : (w - ⟪w, u⟫_ℝ • u) - (w' - ⟪w', u'⟫_ℝ • u') =
        (w - w') - (⟪w, u⟫_ℝ • u - ⟪w', u'⟫_ℝ • u') := by abel
    have hsub := norm_sub_le (w - w') (⟪w, u⟫_ℝ • u - ⟪w', u'⟫_ℝ • u')
    rw [← heq] at hsub
    linarith
  have hsplit : (κ * ⟪v₁, v₂⟫_ℝ) • (w - ⟪w, u⟫_ℝ • u) -
      (κ * ⟪v₁', v₂'⟫_ℝ) • (w' - ⟪w', u'⟫_ℝ • u') =
      (κ * (⟪v₁, v₂⟫_ℝ - ⟪v₁', v₂'⟫_ℝ)) • (w - ⟪w, u⟫_ℝ • u) +
      (κ * ⟪v₁', v₂'⟫_ℝ) • ((w - ⟪w, u⟫_ℝ • u) - (w' - ⟪w', u'⟫_ℝ • u')) := by
    simp only [sub_smul, smul_sub, mul_sub]; abel
  calc ‖(κ * ⟪v₁, v₂⟫_ℝ) • (w - ⟪w, u⟫_ℝ • u) -
        (κ * ⟪v₁', v₂'⟫_ℝ) • (w' - ⟪w', u'⟫_ℝ • u')‖
      ≤ ‖(κ * (⟪v₁, v₂⟫_ℝ - ⟪v₁', v₂'⟫_ℝ)) • (w - ⟪w, u⟫_ℝ • u)‖ +
        ‖(κ * ⟪v₁', v₂'⟫_ℝ) • ((w - ⟪w, u⟫_ℝ • u) - (w' - ⟪w', u'⟫_ℝ • u'))‖ :=
          hsplit ▸ norm_add_le _ _
    _ = |κ| * |⟪v₁, v₂⟫_ℝ - ⟪v₁', v₂'⟫_ℝ| * ‖w - ⟪w, u⟫_ℝ • u‖ +
        |κ| * |⟪v₁', v₂'⟫_ℝ| * ‖(w - ⟪w, u⟫_ℝ • u) - (w' - ⟪w', u'⟫_ℝ • u')‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_mul]
    _ ≤ |κ| * (4 * δ) * 10 + |κ| * 4 * (13 * δ) := by gcongr
    _ = 92 * |κ| * δ := by ring

private lemma norm_doubleSphereComp_sub_le {N d₁ d₂ : ℕ} (hN : 0 < N) (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ)
    {u u' : Fin N → EuclideanSpace ℝ (Fin d₁)} {v v' : Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hu : ∀ j, ‖u j‖ ≤ 2) (hu' : ∀ j, ‖u' j‖ ≤ 2)
    (hv : ∀ j, ‖v j‖ ≤ 2) (hv' : ∀ j, ‖v' j‖ ≤ 2)
    {δ : ℝ} (hdu : ∀ j, ‖u j - u' j‖ ≤ δ) (hdv : ∀ j, ‖v j - v' j‖ ≤ δ) (j : Fin N) :
    ‖((Ω j).toEuclideanLin (u j) + (1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪v j, v k⟫_ℝ) • (u k - ⟪u k, u j⟫_ℝ • u j)) -
      ((Ω j).toEuclideanLin (u' j) + (1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪v' j, v' k⟫_ℝ) • (u' k - ⟪u' k, u' j⟫_ℝ • u' j))‖ ≤
      (((Finset.univ.sup fun k ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Ω k) :
        EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁))‖₊ : ℝ≥0) : ℝ) +
        92 * |κ|) * δ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let cΩ : ℝ≥0 := Finset.univ.sup fun k ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Ω k) :
    EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁))‖₊
  have hlin : ‖(Ω j).toEuclideanLin (u j) - (Ω j).toEuclideanLin (u' j)‖ ≤ (cΩ : ℝ) * δ := by
    let T : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Ω j)
    have heq : (Ω j).toEuclideanLin (u j) - (Ω j).toEuclideanLin (u' j) = T (u j - u' j) := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (Ω j), ← map_sub]; rfl
    rw [heq]
    calc ‖T (u j - u' j)‖ ≤ ‖T‖ * ‖u j - u' j‖ := T.le_opNorm _
      _ ≤ (cΩ : ℝ) * δ := by
          gcongr
          · exact_mod_cast (Finset.le_sup (f := fun k ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Ω k) :
              EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁))‖₊) (Finset.mem_univ j))
          · exact hdu j
  have hsum : ‖(1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪v j, v k⟫_ℝ) • (u k - ⟪u k, u j⟫_ℝ • u j) -
      (1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪v' j, v' k⟫_ℝ) • (u' k - ⟪u' k, u' j⟫_ℝ • u' j)‖ ≤ 92 * |κ| * δ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hN_pos),
      ← Finset.sum_sub_distrib]
    calc (1 / (N : ℝ)) * ‖∑ k : Fin N,
          ((κ * ⟪v j, v k⟫_ℝ) • (u k - ⟪u k, u j⟫_ℝ • u j) -
           (κ * ⟪v' j, v' k⟫_ℝ) • (u' k - ⟪u' k, u' j⟫_ℝ • u' j))‖
        ≤ (1 / (N : ℝ)) * ∑ k : Fin N,
          ‖(κ * ⟪v j, v k⟫_ℝ) • (u k - ⟪u k, u j⟫_ℝ • u j) -
           (κ * ⟪v' j, v' k⟫_ℝ) • (u' k - ⟪u' k, u' j⟫_ℝ • u' j)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (1 / (N : ℝ)) * ∑ _k : Fin N, (92 * |κ| * δ) := by
          gcongr with k _
          exact norm_doubleSphereField_term_sub_le κ (hu j) (hu' j) (hu k) (hu' k)
            (hv' j) (hv k) (hv' k) (hdu j) (hdu k) (hdv j) (hdv k)
      _ = 92 * |κ| * δ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
  have hsplit : ((Ω j).toEuclideanLin (u j) + (1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪v j, v k⟫_ℝ) • (u k - ⟪u k, u j⟫_ℝ • u j)) -
      ((Ω j).toEuclideanLin (u' j) + (1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪v' j, v' k⟫_ℝ) • (u' k - ⟪u' k, u' j⟫_ℝ • u' j)) =
      ((Ω j).toEuclideanLin (u j) - (Ω j).toEuclideanLin (u' j)) +
      ((1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪v j, v k⟫_ℝ) • (u k - ⟪u k, u j⟫_ℝ • u j) -
       (1 / (N : ℝ)) • ∑ k : Fin N,
        (κ * ⟪v' j, v' k⟫_ℝ) • (u' k - ⟪u' k, u' j⟫_ℝ • u' j)) := by abel
  calc ‖((Ω j).toEuclideanLin (u j) + (1 / (N : ℝ)) • ∑ k : Fin N,
          (κ * ⟪v j, v k⟫_ℝ) • (u k - ⟪u k, u j⟫_ℝ • u j)) -
        ((Ω j).toEuclideanLin (u' j) + (1 / (N : ℝ)) • ∑ k : Fin N,
          (κ * ⟪v' j, v' k⟫_ℝ) • (u' k - ⟪u' k, u' j⟫_ℝ • u' j))‖
      ≤ ‖(Ω j).toEuclideanLin (u j) - (Ω j).toEuclideanLin (u' j)‖ +
        ‖(1 / (N : ℝ)) • ∑ k : Fin N,
          (κ * ⟪v j, v k⟫_ℝ) • (u k - ⟪u k, u j⟫_ℝ • u j) -
         (1 / (N : ℝ)) • ∑ k : Fin N,
          (κ * ⟪v' j, v' k⟫_ℝ) • (u' k - ⟪u' k, u' j⟫_ℝ • u' j)‖ :=
          hsplit ▸ norm_add_le _ _
    _ ≤ (cΩ : ℝ) * δ + 92 * |κ| * δ := add_le_add hlin hsum
    _ = ((cΩ : ℝ) + 92 * |κ|) * δ := by ring

private lemma lipschitzOnWith_doubleSphereField_closedBall {N d₁ d₂ : ℕ} (hN : 0 < N) (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (doubleSphereField κ Ω Λ)
      (Metric.closedBall (0 : DoubleSphereState N d₁ d₂) 2) := by
  let cΩ : ℝ≥0 := Finset.univ.sup fun k ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Ω k) :
    EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₁))‖₊
  let cΛ : ℝ≥0 := Finset.univ.sup fun k ↦ ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (Λ k) :
    EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₂))‖₊
  let L : ℝ≥0 := max cΩ cΛ + ⟨92 * |κ|, by positivity⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at hx hy
  have hx1 : ∀ j, ‖x.1 j‖ ≤ 2 := fun j ↦ (norm_le_pi_norm x.1 j).trans ((norm_fst_le x).trans hx)
  have hx2 : ∀ j, ‖x.2 j‖ ≤ 2 := fun j ↦ (norm_le_pi_norm x.2 j).trans ((norm_snd_le x).trans hx)
  have hy1 : ∀ j, ‖y.1 j‖ ≤ 2 := fun j ↦ (norm_le_pi_norm y.1 j).trans ((norm_fst_le y).trans hy)
  have hy2 : ∀ j, ‖y.2 j‖ ≤ 2 := fun j ↦ (norm_le_pi_norm y.2 j).trans ((norm_snd_le y).trans hy)
  have hd1 : ∀ j, ‖x.1 j - y.1 j‖ ≤ dist x y := fun j ↦
    dist_eq_norm x y ▸ (norm_le_pi_norm (x.1 - y.1) j).trans (norm_fst_le (x - y))
  have hd2 : ∀ j, ‖x.2 j - y.2 j‖ ≤ dist x y := fun j ↦
    dist_eq_norm x y ▸ (norm_le_pi_norm (x.2 - y.2) j).trans (norm_snd_le (x - y))
  rw [dist_eq_norm, Prod.norm_def, max_le_iff]
  constructor
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)).2 fun j ↦ ?_
    refine (norm_doubleSphereComp_sub_le hN κ Ω hx1 hy1 hx2 hy2 hd1 hd2 j).trans ?_
    exact mul_le_mul_of_nonneg_right
      (by change (cΩ : ℝ) + 92 * |κ| ≤ max (cΩ : ℝ) (cΛ : ℝ) + 92 * |κ|
          gcongr; exact le_max_left _ _) dist_nonneg
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)).2 fun j ↦ ?_
    refine (norm_doubleSphereComp_sub_le hN κ Λ hx2 hy2 hx1 hy1 hd2 hd1 j).trans ?_
    exact mul_le_mul_of_nonneg_right
      (by change (cΛ : ℝ) + 92 * |κ| ≤ max (cΩ : ℝ) (cΛ : ℝ) + 92 * |κ|
          gcongr; exact le_max_right _ _) dist_nonneg

private lemma norm_le_three_halves_on_Ici {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (hΛ : ∀ j, (Λ j)ᵀ = -Λ j)
    {η : ℝ → DoubleSphereState N d₁ d₂} (hη_cont : Continuous η)
    (hη0 : ∀ j, ‖(η 0).1 j‖ = 1 ∧ ‖(η 0).2 j‖ = 1)
    (hη_deriv : ∀ t ≥ 0, ‖η t‖ ≤ 2 → HasDerivAt η (doubleSphereField κ Ω Λ (η t)) t) :
    ∀ t ≥ 0, ‖η t‖ ≤ 3 / 2 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨tbad, htbad0, htbad⟩ := hnot
  let B : Set ℝ := {t : ℝ | 0 ≤ t ∧ 3 / 2 ≤ ‖η t‖}
  have hB_closed : IsClosed B := isClosed_Ici.inter (isClosed_le continuous_const hη_cont.norm)
  have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1⟩
  let t₁ : ℝ := sInf B
  have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem ⟨tbad, htbad0, htbad.le⟩ hB_bdd
  have hη0_norm : ‖η 0‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ (hη0 j).1.le,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ (hη0 j).2.le⟩
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁_mem.1 (Ne.symm fun h0 ↦ ?_)
    have hge := ht₁_mem.2; rw [h0] at hge; linarith
  have hbelow : ∀ s ∈ Ico 0 t₁, ‖η s‖ < 3 / 2 := fun s hs ↦ by
    by_contra hge
    exact hs.2.not_ge (csInf_le hB_bdd ⟨hs.1, not_lt.1 hge⟩)
  have hIcc_le : ∀ s ∈ Icc 0 t₁, ‖η s‖ ≤ 2 := fun s hs ↦ by
    have h32 : ‖η s‖ ≤ 3 / 2 := by
      have hev : ∀ᶠ r in 𝓝[<] t₁, ‖η r‖ ≤ 3 / 2 :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun r hr ↦ (hbelow r ⟨hr.1.le, hr.2⟩).le
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_of_tendsto (hη_cont.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
      · exact (hbelow s ⟨hs.1, hlt⟩).le
    linarith
  have hη_deriv_Icc : ∀ s ∈ Ioo 0 t₁,
      (∀ j, HasDerivAt (fun r ↦ (η r).1 j) ((Ω j).toEuclideanLin ((η s).1 j) +
        (1 / (N : ℝ)) • ∑ k : Fin N, (κ * ⟪(η s).2 j, (η s).2 k⟫_ℝ) •
          ((η s).1 k - ⟪(η s).1 k, (η s).1 j⟫_ℝ • (η s).1 j)) s) ∧
      (∀ j, HasDerivAt (fun r ↦ (η r).2 j) ((Λ j).toEuclideanLin ((η s).2 j) +
        (1 / (N : ℝ)) • ∑ k : Fin N, (κ * ⟪(η s).1 j, (η s).1 k⟫_ℝ) •
          ((η s).2 k - ⟪(η s).2 k, (η s).2 j⟫_ℝ • (η s).2 j)) s) := fun s hs ↦ by
    have hd := hη_deriv s hs.1.le (hIcc_le s (Ioo_subset_Icc_self hs))
    exact ⟨fun j ↦ (hasDerivAt_pi.1 hd.fst) j, fun j ↦ (hasDerivAt_pi.1 hd.snd) j⟩
  have hcont1 : ∀ j, ContinuousOn (fun s ↦ (η s).1 j) (Icc 0 t₁) := fun j ↦
    ((continuous_apply j).comp (continuous_fst.comp hη_cont)).continuousOn
  have hcont2 : ∀ j, ContinuousOn (fun s ↦ (η s).2 j) (Icc 0 t₁) := fun j ↦
    ((continuous_apply j).comp (continuous_snd.comp hη_cont)).continuousOn
  have hnorm1 : ∀ j, ‖(η t₁).1 j‖ = 1 := fun j ↦
    norm_eq_one_on_Icc_of_hasDerivAt hΩ hcont1
      (fun a b ↦ continuousOn_const.mul ((hcont2 a).inner (hcont2 b)))
      (fun k ↦ (hη0 k).1) (fun s hs k ↦ (hη_deriv_Icc s hs).1 k) t₁ ⟨ht₁_mem.1, le_rfl⟩ j
  have hnorm2 : ∀ j, ‖(η t₁).2 j‖ = 1 := fun j ↦
    norm_eq_one_on_Icc_of_hasDerivAt hΛ hcont2
      (fun a b ↦ continuousOn_const.mul ((hcont1 a).inner (hcont1 b)))
      (fun k ↦ (hη0 k).2) (fun s hs k ↦ (hη_deriv_Icc s hs).2 k) t₁ ⟨ht₁_mem.1, le_rfl⟩ j
  have hle1 : ‖η t₁‖ ≤ 1 := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ (hnorm1 j).le,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ (hnorm2 j).le⟩
  linarith [ht₁_mem.2]

/-- Global existence and uniqueness on `ℝ` for the weakly coupled double sphere Cauchy problem
`\eqref{B-1}` when `0 < N` and `Ω, Λ` are skew-symmetric. -/
theorem existsUnique_doubleSphereSol {N d₁ d₂ : ℕ} (hN : 0 < N) (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (hΛ : ∀ j, (Λ j)ᵀ = -Λ j)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {v₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hu₀ : ∀ j, ‖u₀ j‖ = 1) (hv₀ : ∀ j, ‖v₀ j‖ = 1) :
    ∃! p : (ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)) ×
        (ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)),
      IsDoubleSphereSol κ Ω Λ u₀ v₀ p.1 p.2 := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_doubleSphereField_closedBall hN κ Ω Λ
  let vCut : DoubleSphereState N d₁ d₂ → DoubleSphereState N d₁ d₂ :=
    doubleSphereField κ Ω Λ ∘ TauCeti.centeredRadialRetraction 0 2
  have hvCut_eq : ∀ x : DoubleSphereState N d₁ d₂, ‖x‖ ≤ 2 →
      vCut x = doubleSphereField κ Ω Λ x := fun x hx ↦ by
    dsimp [vCut]
    rw [TauCeti.centeredRadialRetraction_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)]
  have hvCut_glip : LipschitzWith (L * 2) vCut :=
    hL.comp_centeredRadialRetraction zero_le_two
  have hvCut_lip : ∀ x, ∃ r > 0, ∃ L' : ℝ≥0, LipschitzOnWith L' vCut (Metric.ball x r) :=
    fun x ↦ ⟨1, zero_lt_one, L * 2, hvCut_glip.lipschitzOnWith⟩
  have hvCut_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖vCut x‖ ≤ M := by
    refine ⟨(L : ℝ) * 2, by positivity, fun x ↦ ?_⟩
    have hmem := TauCeti.centeredRadialRetraction_mem_closedBall
      (x₀ := (0 : DoubleSphereState N d₁ d₂)) zero_le_two x
    have hdist := hL.dist_le_mul _ hmem _ (mem_closedBall_self zero_le_two)
    rw [dist_eq_norm, doubleSphereField_zero, sub_zero, dist_zero_right] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hmem) L.coe_nonneg)
  let γ : ℝ → DoubleSphereState N d₁ d₂ :=
    ODE.boundedLipschitzFlow vCut hvCut_lip hvCut_bdd (u₀, v₀)
  have hγ0 : γ 0 = (u₀, v₀) := ODE.boundedLipschitzFlow_zero vCut hvCut_lip hvCut_bdd (u₀, v₀)
  have hγ_deriv : ∀ t, HasDerivAt γ (vCut (γ t)) t :=
    ODE.hasDerivAt_boundedLipschitzFlow vCut hvCut_lip hvCut_bdd (u₀, v₀)
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.2 fun t ↦ (hγ_deriv t).continuousAt
  have hγ_fwd : ∀ t ≥ 0, ‖γ t‖ ≤ 3 / 2 :=
    norm_le_three_halves_on_Ici κ Ω Λ hΩ hΛ hγ_cont
      (fun j ↦ by rw [hγ0]; exact ⟨hu₀ j, hv₀ j⟩)
      (fun t _ hle ↦ hvCut_eq (γ t) hle ▸ hγ_deriv t)
  have hγ_bwd : ∀ t ≥ 0, ‖γ (-t)‖ ≤ 3 / 2 :=
    norm_le_three_halves_on_Ici (-κ) (-Ω) (-Λ)
      (fun j ↦ by rw [Pi.neg_apply, Matrix.transpose_neg, hΩ j, neg_neg])
      (fun j ↦ by rw [Pi.neg_apply, Matrix.transpose_neg, hΛ j, neg_neg])
      (hγ_cont.comp continuous_neg)
      (fun j ↦ by simp only [neg_zero, hγ0]; exact ⟨hu₀ j, hv₀ j⟩)
      (fun t _ hle ↦ by
        have hcomp : HasDerivAt (fun s ↦ γ (-s)) (-vCut (γ (-t))) t := by
          simpa only [Function.comp_def, neg_one_smul] using
            (hγ_deriv (-t)).scomp t (hasDerivAt_neg t)
        rwa [hvCut_eq (γ (-t)) hle, neg_doubleSphereField] at hcomp)
  have hγ_le : ∀ t : ℝ, ‖γ t‖ ≤ 2 := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact (hγ_fwd t ht).trans (by norm_num)
    · have h := hγ_bwd (-t) (neg_nonneg.2 ht); rw [neg_neg] at h; exact h.trans (by norm_num)
  have hγ_sol : IsDoubleSphereSol κ Ω Λ u₀ v₀ (fun t ↦ (γ t).1) (fun t ↦ (γ t).2) := by
    refine ⟨fun j ↦ by simp [hγ0], fun j ↦ by simp [hγ0], hu₀, hv₀, ?_, ?_⟩
    · intro t j; have hd := hγ_deriv t; rw [hvCut_eq (γ t) (hγ_le t)] at hd
      exact (hasDerivAt_pi.1 hd.fst) j
    · intro t j; have hd := hγ_deriv t; rw [hvCut_eq (γ t) (hγ_le t)] at hd
      exact (hasDerivAt_pi.1 hd.snd) j
  refine ⟨(fun t ↦ (γ t).1, fun t ↦ (γ t).2), hγ_sol, ?_⟩
  rintro ⟨u', v'⟩ hsol'
  have hnorm' := hsol'.norm_eq_one hΩ hΛ
  let γ' : ℝ → DoubleSphereState N d₁ d₂ := fun t ↦ (u' t, v' t)
  have hγ'0 : γ' 0 = (u₀, v₀) := by
    ext j i <;> [exact congrFun (congrArg WithLp.ofLp (hsol'.init_u j)) i;
      exact congrFun (congrArg WithLp.ofLp (hsol'.init_v j)) i]
  have hγ'_deriv : ∀ t, HasDerivAt γ' (vCut (γ' t)) t := by
    intro t
    have hle : ‖γ' t‖ ≤ 2 := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨(pi_norm_le_iff_of_nonneg zero_le_two).2 fun j ↦ by linarith [(hnorm' t j).1],
        (pi_norm_le_iff_of_nonneg zero_le_two).2 fun j ↦ by linarith [(hnorm' t j).2]⟩
    rw [hvCut_eq (γ' t) hle]
    exact (hasDerivAt_pi.2 (hsol'.hasDerivAt_u t)).prodMk (hasDerivAt_pi.2 (hsol'.hasDerivAt_v t))
  have heq := ODE.eq_boundedLipschitzFlow vCut hvCut_lip hvCut_bdd hγ'_deriv
  rw [hγ'0] at heq
  ext t j i
  · exact congrFun (congrArg WithLp.ofLp (congrFun (congrArg Prod.fst (congrFun heq t)) j)) i
  · exact congrFun (congrArg WithLp.ofLp (congrFun (congrArg Prod.snd (congrFun heq t)) j)) i

end WellPosedness

/-! ### 5. Gauge Reduction and Proposition 2.1 (Complete Aggregation) -/

section CompleteAggregation

private lemma local_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' tStar : ℝ}
    (htStar : 0 < tStar) (hf : HasDerivAt f f' tStar) (hf' : 0 < f') :
    ∃ s ∈ Ioo 0 tStar, f s < f tStar := by
  have h1 : ∀ᶠ s in 𝓝[<] tStar, 0 < slope f tStar s :=
    (hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE tStar)).eventually (Ioi_mem_nhds hf')
  obtain ⟨s, hs_slope, hs_mem⟩ := (h1.and (Ioo_mem_nhdsLT htStar)).exists
  rw [slope_def_field] at hs_slope
  have hneg : s - tStar < 0 := sub_neg.2 hs_mem.2
  have hdiff : f s - f tStar < 0 := by
    by_contra hge
    have hnonpos : (f s - f tStar) / (s - tStar) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (not_lt.1 hge) hneg.le
    linarith
  exact ⟨s, hs_mem, sub_neg.1 hdiff⟩

private lemma local_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' tStar : ℝ}
    (htStar : 0 < tStar) (hf : HasDerivAt f f' tStar) (hf' : f' < 0) :
    ∃ s ∈ Ioo 0 tStar, f tStar < f s := by
  obtain ⟨s, hs_mem, hlt⟩ := local_lt_of_hasDerivAt_pos htStar hf.neg (neg_pos.2 hf')
  rw [Pi.neg_apply, Pi.neg_apply] at hlt
  exact ⟨s, hs_mem, by linarith⟩

private def gaugeOp {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  NormedSpace.exp ((-t) • Matrix.toEuclideanCLM (𝕜 := ℝ) Ω)

private lemma gaugeOp_zero {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) :
    gaugeOp Ω 0 = 1 := by simp [gaugeOp]

private lemma gaugeOp_inner {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪gaugeOp Ω t x, gaugeOp Ω t y⟫_ℝ = ⟪x, y⟫_ℝ := by
  let _ : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) Ω
  have hstarT : star T = -T := by
    calc
      star T = Matrix.toEuclideanCLM (𝕜 := ℝ) (star Ω) := (map_star _ _).symm
      _ = Matrix.toEuclideanCLM (𝕜 := ℝ) Ωᵀ := by
          rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = Matrix.toEuclideanCLM (𝕜 := ℝ) (-Ω) := by rw [hΩ]
      _ = -T := map_neg _ _
  have hskew : (-t) • T ∈
      skewAdjoint (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
    rw [skewAdjoint.mem_iff, star_smul, star_trivial, hstarT, smul_neg]
  have hmem := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew
  have hcomp : ContinuousLinearMap.adjoint (gaugeOp Ω t) ∘L gaugeOp Ω t = 1 := by
    have hmul : star (gaugeOp Ω t) * gaugeOp Ω t = 1 := Unitary.star_mul_self_of_mem hmem
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using hmul
  calc
    ⟪gaugeOp Ω t x, gaugeOp Ω t y⟫_ℝ =
        ⟪x, ContinuousLinearMap.adjoint (gaugeOp Ω t) (gaugeOp Ω t y)⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right (gaugeOp Ω t) x (gaugeOp Ω t y)).symm
    _ = ⟪x, (ContinuousLinearMap.adjoint (gaugeOp Ω t) ∘L gaugeOp Ω t) y⟫_ℝ := rfl
    _ = ⟪x, y⟫_ℝ := by rw [hcomp]; rfl

private lemma gaugeOp_norm {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ‖gaugeOp Ω t x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, gaugeOp_inner hΩ]

private lemma hasDerivAt_gaugeOp_apply {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ gaugeOp Ω s (f s)) (gaugeOp Ω t (f' - Ω.toEuclideanLin (f t))) t := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) Ω
  have hQ := ((hasDerivAt_exp_smul_const T (-t)).scomp t (hasDerivAt_neg t)).clm_apply hf
  refine hQ.congr_deriv ?_
  have hT : T (f t) = Ω.toEuclideanLin (f t) := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin Ω]; rfl
  simp only [gaugeOp, Function.comp_def, neg_smul, one_smul, neg_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hT, map_sub]
  dsimp only [T]
  exact add_comm _ _

private lemma doubleSphere_gauge_reduction {N d₁ d₂ : ℕ} {κ : ℝ}
    {Ω : Matrix (Fin d₁) (Fin d₁) ℝ} {Λ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hΩ : Ωᵀ = -Ω) (hΛ : Λᵀ = -Λ)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {v₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hsol : IsDoubleSphereSol κ (fun _ ↦ Ω) (fun _ ↦ Λ) u₀ v₀ u v) :
    let uTilde : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁) := fun t j ↦ gaugeOp Ω t (u t j)
    let vTilde : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂) := fun t j ↦ gaugeOp Λ t (v t j)
    IsDoubleSphereSol κ (fun _ ↦ 0) (fun _ ↦ 0) u₀ v₀ uTilde vTilde ∧
      (∀ t i j, ‖u t i - u t j‖ = ‖uTilde t i - uTilde t j‖) ∧
      (∀ t i j, ‖v t i - v t j‖ = ‖vTilde t i - vTilde t j‖) := by
  intro uTilde vTilde
  refine ⟨⟨fun j ↦ by simp [uTilde, gaugeOp_zero, hsol.init_u j],
    fun j ↦ by simp [vTilde, gaugeOp_zero, hsol.init_v j],
    hsol.norm_init_u, hsol.norm_init_v, ?_, ?_⟩, ?_, ?_⟩
  · intro t j
    refine (hasDerivAt_gaugeOp_apply Ω (hsol.hasDerivAt_u t j)).congr_deriv ?_
    simp only [add_sub_cancel_left, map_zero, LinearMap.zero_apply, zero_add, map_smul, map_sum,
      map_sub, uTilde, vTilde, gaugeOp_inner hΩ, gaugeOp_inner hΛ]
  · intro t j
    refine (hasDerivAt_gaugeOp_apply Λ (hsol.hasDerivAt_v t j)).congr_deriv ?_
    simp only [add_sub_cancel_left, map_zero, LinearMap.zero_apply, zero_add, map_smul, map_sum,
      map_sub, uTilde, vTilde, gaugeOp_inner hΩ, gaugeOp_inner hΛ]
  · intro t i j; rw [← map_sub (gaugeOp Ω t), gaugeOp_norm hΩ]
  · intro t i j; rw [← map_sub (gaugeOp Λ t), gaugeOp_norm hΛ]

private def doubleSphereInnerSum {N d₁ d₂ : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin d₁)) (v : Fin N → EuclideanSpace ℝ (Fin d₂))
    (i j : Fin N) : ℝ :=
  ∑ k : Fin N,
    (⟪v i, v k⟫_ℝ * (⟪u k, u j⟫_ℝ - ⟪u k, u i⟫_ℝ * ⟪u i, u j⟫_ℝ) +
     ⟪v j, v k⟫_ℝ * (⟪u i, u k⟫_ℝ - ⟪u k, u j⟫_ℝ * ⟪u i, u j⟫_ℝ))

private lemma hasDerivAt_inner_of_zero_drift {N d₁ d₂ : ℕ} {κ : ℝ}
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hu : ∀ t j, HasDerivAt (fun s ↦ u s j)
      ((0 : Matrix (Fin d₁) (Fin d₁) ℝ).toEuclideanLin (u t j) +
        (1 / (N : ℝ)) • ∑ k : Fin N,
          (κ * ⟪v t j, v t k⟫_ℝ) • (u t k - ⟪u t k, u t j⟫_ℝ • u t j)) t)
    (t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ ⟪u s i, u s j⟫_ℝ)
      ((κ / (N : ℝ)) * doubleSphereInnerSum (u t) (v t) i j) t := by
  refine ((hu t i).inner ℝ (hu t j)).congr_deriv ?_
  simp only [map_zero, LinearMap.zero_apply, zero_add, inner_smul_left, inner_smul_right,
    inner_sum, sum_inner, inner_sub_left, inner_sub_right, conj_trivial, doubleSphereInnerSum]
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm (u t j) (u t i), real_inner_comm (u t k) (u t i)]
  ring

private lemma doubleSphereInnerSum_term_nonneg {N d₁ d₂ : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin d₁)} {v : Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hu_norm : ∀ p, ‖u p‖ = 1) {mu mv : ℝ} (hmu_pos : 0 < mu) (hmv_pos : 0 < mv)
    (hv_ge : ∀ p q, mv ≤ ⟪v p, v q⟫_ℝ) {i j : Fin N}
    (hij_pos : mu ≤ ⟪u i, u j⟫_ℝ) (hij_min : ∀ p q, ⟪u i, u j⟫_ℝ ≤ ⟪u p, u q⟫_ℝ)
    (k : Fin N) :
    0 ≤ ⟪v i, v k⟫_ℝ * (⟪u k, u j⟫_ℝ - ⟪u k, u i⟫_ℝ * ⟪u i, u j⟫_ℝ) +
        ⟪v j, v k⟫_ℝ * (⟪u i, u k⟫_ℝ - ⟪u k, u j⟫_ℝ * ⟪u i, u j⟫_ℝ) := by
  have huki : ⟪u k, u i⟫_ℝ ≤ 1 :=
    (real_inner_le_norm _ _).trans (by rw [hu_norm k, hu_norm i, mul_one])
  have hukj : ⟪u k, u j⟫_ℝ ≤ 1 :=
    (real_inner_le_norm _ _).trans (by rw [hu_norm k, hu_norm j, mul_one])
  have hij_p : 0 < ⟪u i, u j⟫_ℝ := hmu_pos.trans_le hij_pos
  have h1 : 0 ≤ ⟪u k, u j⟫_ℝ - ⟪u k, u i⟫_ℝ * ⟪u i, u j⟫_ℝ := by
    nlinarith [hij_min k j]
  have h2 : 0 ≤ ⟪u i, u k⟫_ℝ - ⟪u k, u j⟫_ℝ * ⟪u i, u j⟫_ℝ := by
    nlinarith [hij_min i k]
  exact add_nonneg (mul_nonneg (hmv_pos.le.trans (hv_ge i k)) h1)
    (mul_nonneg (hmv_pos.le.trans (hv_ge j k)) h2)

private lemma deriv_inner_pos_at_min {N d₁ d₂ : ℕ} (hN : 0 < N) {κ : ℝ} (hκ : 0 < κ)
    {u : Fin N → EuclideanSpace ℝ (Fin d₁)} {v : Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hu_norm : ∀ p, ‖u p‖ = 1) {mu mv : ℝ} (hmu_pos : 0 < mu) (hmu_lt : mu < 1)
    (hmv_pos : 0 < mv) (hu_ge : ∀ p q, mu ≤ ⟪u p, u q⟫_ℝ) (hv_ge : ∀ p q, mv ≤ ⟪v p, v q⟫_ℝ)
    {i j : Fin N} (hij : ⟪u i, u j⟫_ℝ = mu) :
    0 < (κ / (N : ℝ)) * doubleSphereInnerSum u v i j := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hj_pos :
      0 < ⟪v i, v j⟫_ℝ * (⟪u j, u j⟫_ℝ - ⟪u j, u i⟫_ℝ * ⟪u i, u j⟫_ℝ) +
          ⟪v j, v j⟫_ℝ * (⟪u i, u j⟫_ℝ - ⟪u j, u j⟫_ℝ * ⟪u i, u j⟫_ℝ) := by
    have hujj : ⟪u j, u j⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm j, one_pow]
    have huji : ⟪u j, u i⟫_ℝ = mu := by rw [real_inner_comm, hij]
    have hfirst : 0 < ⟪v i, v j⟫_ℝ * (⟪u j, u j⟫_ℝ - ⟪u j, u i⟫_ℝ * ⟪u i, u j⟫_ℝ) := by
      rw [hujj, huji, hij]; exact mul_pos (hmv_pos.trans_le (hv_ge i j)) (by nlinarith)
    have hsecond : 0 ≤ ⟪v j, v j⟫_ℝ * (⟪u i, u j⟫_ℝ - ⟪u j, u j⟫_ℝ * ⟪u i, u j⟫_ℝ) := by
      rw [hujj, hij]; ring_nf; exact le_rfl
    linarith
  have hsum_pos : 0 < doubleSphereInnerSum u v i j :=
    Finset.sum_pos' (fun k _ ↦ doubleSphereInnerSum_term_nonneg hu_norm hmu_pos hmv_pos hv_ge
      hij.ge (fun p q ↦ hij.symm ▸ hu_ge p q) k) ⟨j, Finset.mem_univ j, hj_pos⟩
  exact mul_pos (div_pos hκ hN_pos) hsum_pos

private lemma exists_first_exit_Ici {B : Set ℝ} (hB_closed : IsClosed B)
    (hB_sub : B ⊆ Ici 0) (hB_ne : B.Nonempty) (h0 : (0 : ℝ) ∉ B) :
    ∃ tStar ∈ B, 0 < tStar ∧ ∀ s ∈ Ico 0 tStar, s ∉ B := by
  have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ hB_sub ht⟩
  let tStar := sInf B
  have htStar_mem : tStar ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
  have htStar_pos : 0 < tStar :=
    lt_of_le_of_ne (hB_sub htStar_mem) (fun h ↦ h0 (h ▸ htStar_mem))
  exact ⟨tStar, htStar_mem, htStar_pos, fun s hs hsB ↦ hs.2.not_ge (csInf_le hB_bdd hsB)⟩

private lemma doubleSphere_inner_barrier_zero {N d₁ d₂ : ℕ} (hN : 0 < N) {κ : ℝ} (hκ : 0 < κ)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {v₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hu₀_pos : ∀ i j, 0 < ⟪u₀ i, u₀ j⟫_ℝ) (hv₀_pos : ∀ i j, 0 < ⟪v₀ i, v₀ j⟫_ℝ)
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hsol : IsDoubleSphereSol κ (fun _ ↦ 0) (fun _ ↦ 0) u₀ v₀ u v) :
    let p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
    let m_u0 : ℝ := (Finset.univ : Finset (Fin N × Fin N)).inf' ⟨p₀, Finset.mem_univ p₀⟩
      fun p ↦ ⟪u₀ p.1, u₀ p.2⟫_ℝ
    let m_v0 : ℝ := (Finset.univ : Finset (Fin N × Fin N)).inf' ⟨p₀, Finset.mem_univ p₀⟩
      fun p ↦ ⟪v₀ p.1, v₀ p.2⟫_ℝ
    ∀ t ≥ 0, ∀ i j, m_u0 ≤ ⟪u t i, u t j⟫_ℝ ∧ m_v0 ≤ ⟪v t i, v t j⟫_ℝ := by
  intro p₀ m_u0 m_v0
  have hnorm := hsol.norm_eq_one (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hmu0_pos : 0 < m_u0 := (Finset.lt_inf'_iff _).2 fun p _ ↦ hu₀_pos p.1 p.2
  have hmv0_pos : 0 < m_v0 := (Finset.lt_inf'_iff _).2 fun p _ ↦ hv₀_pos p.1 p.2
  have hmu0_le1 : m_u0 ≤ 1 := by
    have h := Finset.inf'_le (f := fun p : Fin N × Fin N ↦ ⟪u₀ p.1, u₀ p.2⟫_ℝ)
      (Finset.mem_univ p₀)
    rwa [real_inner_self_eq_norm_sq, hsol.norm_init_u p₀.1, one_pow] at h
  have hmv0_le1 : m_v0 ≤ 1 := by
    have h := Finset.inf'_le (f := fun p : Fin N × Fin N ↦ ⟪v₀ p.1, v₀ p.2⟫_ℝ)
      (Finset.mem_univ p₀)
    rwa [real_inner_self_eq_norm_sq, hsol.norm_init_v p₀.1, one_pow] at h
  have hu_cont : ∀ j, Continuous (fun s ↦ u s j) := fun j ↦
    continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_u s j).continuousAt
  have hv_cont : ∀ j, Continuous (fun s ↦ v s j) := fun j ↦
    continuous_iff_continuousAt.2 fun s ↦ (hsol.hasDerivAt_v s j).continuousAt
  have heps : ∀ ε : ℝ, 0 < ε → ε < min m_u0 m_v0 →
      ∀ t ≥ 0, ∀ i j, m_u0 - ε < ⟪u t i, u t j⟫_ℝ ∧ m_v0 - ε < ⟪v t i, v t j⟫_ℝ := by
    intro ε hε hε_lt
    let mu := m_u0 - ε
    let mv := m_v0 - ε
    have hmu_pos : 0 < mu := by linarith [min_le_left m_u0 m_v0]
    have hmv_pos : 0 < mv := by linarith [min_le_right m_u0 m_v0]
    by_contra hnot
    push Not at hnot
    obtain ⟨tbad, htbad0, ibad, jbad, hbad⟩ := hnot
    let B : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ p : Fin N × Fin N,
      ⟪u t p.1, u t p.2⟫_ℝ ≤ mu ∨ ⟪v t p.1, v t p.2⟫_ℝ ≤ mv}
    have hB_closed : IsClosed B := by
      have hU : B = Ici 0 ∩ ⋃ p ∈ (Finset.univ : Finset (Fin N × Fin N)),
          ({t : ℝ | ⟪u t p.1, u t p.2⟫_ℝ ≤ mu} ∪ {t : ℝ | ⟪v t p.1, v t p.2⟫_ℝ ≤ mv}) := by
        ext t; simp [B]
      rw [hU]
      exact isClosed_Ici.inter (isClosed_biUnion_finset fun p _ ↦
        (isClosed_le ((hu_cont p.1).inner (hu_cont p.2)) continuous_const).union
          (isClosed_le ((hv_cont p.1).inner (hv_cont p.2)) continuous_const))
    have h0_not : (0 : ℝ) ∉ B := by
      rintro ⟨_, p, hp | hp⟩
      · have := Finset.inf'_le (f := fun q : Fin N × Fin N ↦ ⟪u₀ q.1, u₀ q.2⟫_ℝ)
          (Finset.mem_univ p)
        rw [hsol.init_u p.1, hsol.init_u p.2] at hp; linarith
      · have := Finset.inf'_le (f := fun q : Fin N × Fin N ↦ ⟪v₀ q.1, v₀ q.2⟫_ℝ)
          (Finset.mem_univ p)
        rw [hsol.init_v p.1, hsol.init_v p.2] at hp; linarith
    obtain ⟨tStar, htStar_mem, htStar_pos, hnotB⟩ := exists_first_exit_Ici hB_closed
      (fun _ h ↦ h.1) ⟨tbad, htbad0, (ibad, jbad),
        if hu_bad : mu < ⟪u tbad ibad, u tbad jbad⟫_ℝ then Or.inr (hbad hu_bad)
        else Or.inl (not_lt.1 hu_bad)⟩ h0_not
    have habove : ∀ s ∈ Ico 0 tStar, ∀ p q,
        mu < ⟪u s p, u s q⟫_ℝ ∧ mv < ⟪v s p, v s q⟫_ℝ := fun s hs p q ↦ by
      by_contra hle; push Not at hle
      exact hnotB s hs ⟨hs.1, (p, q),
        if h1 : mu < ⟪u s p, u s q⟫_ℝ then Or.inr (hle h1) else Or.inl (not_lt.1 h1)⟩
    have hge_tStar : ∀ p q, mu ≤ ⟪u tStar p, u tStar q⟫_ℝ ∧ mv ≤ ⟪v tStar p, v tStar q⟫_ℝ :=
      fun p q ↦
      ⟨ge_of_tendsto (((hu_cont p).inner (hu_cont q)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) (Filter.mem_of_superset (Ioo_mem_nhdsLT htStar_pos) fun s hs ↦
          (habove s ⟨hs.1.le, hs.2⟩ p q).1.le),
        ge_of_tendsto (((hv_cont p).inner (hv_cont q)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) (Filter.mem_of_superset (Ioo_mem_nhdsLT htStar_pos) fun s hs ↦
          (habove s ⟨hs.1.le, hs.2⟩ p q).2.le)⟩
    obtain ⟨⟨i, j⟩, hij_u | hij_v⟩ := htStar_mem.2
    · obtain ⟨s, hs_mem, hlt⟩ := local_lt_of_hasDerivAt_pos htStar_pos
        (hasDerivAt_inner_of_zero_drift hsol.hasDerivAt_u tStar i j)
        (deriv_inner_pos_at_min hN hκ (fun p ↦ (hnorm tStar p).1) hmu_pos (by linarith) hmv_pos
          (fun p q ↦ (hge_tStar p q).1) (fun p q ↦ (hge_tStar p q).2)
          (le_antisymm hij_u (hge_tStar i j).1))
      linarith [(habove s ⟨hs_mem.1.le, hs_mem.2⟩ i j).1]
    · obtain ⟨s, hs_mem, hlt⟩ := local_lt_of_hasDerivAt_pos htStar_pos
        (hasDerivAt_inner_of_zero_drift hsol.hasDerivAt_v tStar i j)
        (deriv_inner_pos_at_min hN hκ (fun p ↦ (hnorm tStar p).2) hmv_pos (by linarith) hmu_pos
          (fun p q ↦ (hge_tStar p q).2) (fun p q ↦ (hge_tStar p q).1)
          (le_antisymm hij_v (hge_tStar i j).2))
      linarith [(habove s ⟨hs_mem.1.le, hs_mem.2⟩ i j).2]
  intro t ht i j
  refine ⟨?_, ?_⟩ <;> by_contra hlt <;> push Not at hlt
  · let ε := min ((m_u0 - ⟪u t i, u t j⟫_ℝ) / 2) (min m_u0 m_v0 / 2)
    have hε : 0 < ε := lt_min (by linarith) (by positivity)
    have hε_lt : ε < min m_u0 m_v0 :=
      (min_le_right _ _).trans_lt (half_lt_self (lt_min hmu0_pos hmv0_pos))
    linarith [(heps ε hε hε_lt t ht i j).1, min_le_left ((m_u0 - ⟪u t i, u t j⟫_ℝ) / 2)
      (min m_u0 m_v0 / 2)]
  · let ε := min ((m_v0 - ⟪v t i, v t j⟫_ℝ) / 2) (min m_u0 m_v0 / 2)
    have hε : 0 < ε := lt_min (by linarith) (by positivity)
    have hε_lt : ε < min m_u0 m_v0 :=
      (min_le_right _ _).trans_lt (half_lt_self (lt_min hmu0_pos hmv0_pos))
    linarith [(heps ε hε hε_lt t ht i j).2, min_le_left ((m_v0 - ⟪v t i, v t j⟫_ℝ) / 2)
      (min m_u0 m_v0 / 2)]

private lemma doubleSphereInnerSum_ge_of_max {N d₁ d₂ : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin d₁)} {v : Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hu_norm : ∀ p, ‖u p‖ = 1) {mu mv : ℝ} (hmu_pos : 0 < mu) (hmv_pos : 0 < mv)
    {i j : Fin N} (hne : i ≠ j) (hij_ge : mu ≤ ⟪u i, u j⟫_ℝ)
    (hij_pos : 0 < 1 - ⟪u i, u j⟫_ℝ) (hij_min : ∀ p q, ⟪u i, u j⟫_ℝ ≤ ⟪u p, u q⟫_ℝ)
    (hv_ge : ∀ p q, mv ≤ ⟪v p, v q⟫_ℝ) :
    2 * mv * (1 - ⟪u i, u j⟫_ℝ) ≤ doubleSphereInnerSum u v i j := by
  let term : Fin N → ℝ := fun k ↦
    ⟪v i, v k⟫_ℝ * (⟪u k, u j⟫_ℝ - ⟪u k, u i⟫_ℝ * ⟪u i, u j⟫_ℝ) +
    ⟪v j, v k⟫_ℝ * (⟪u i, u k⟫_ℝ - ⟪u k, u j⟫_ℝ * ⟪u i, u j⟫_ℝ)
  have hsum_pair : ∑ k ∈ ({i, j} : Finset (Fin N)), term k ≤ doubleSphereInnerSum u v i j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
      doubleSphereInnerSum_term_nonneg hu_norm hmu_pos hmv_pos hv_ge hij_ge hij_min k
  rw [Finset.sum_pair hne] at hsum_pair
  have huii : ⟪u i, u i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm i, one_pow]
  have hujj : ⟪u j, u j⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm j, one_pow]
  have hji : ⟪u j, u i⟫_ℝ = ⟪u i, u j⟫_ℝ := real_inner_comm _ _
  have hsq_ge : 1 - ⟪u i, u j⟫_ℝ ≤ 1 - ⟪u i, u j⟫_ℝ ^ 2 := by
    have hnn : 0 ≤ ⟪u i, u j⟫_ℝ := (hmu_pos.trans_le hij_ge).le
    nlinarith
  have hti : mv * (1 - ⟪u i, u j⟫_ℝ) ≤ term i := by
    have hsub : term i = ⟪v j, v i⟫_ℝ * (1 - ⟪u i, u j⟫_ℝ ^ 2) := by
      dsimp [term]; rw [huii]; ring
    rw [hsub]
    exact (mul_le_mul_of_nonneg_left hsq_ge hmv_pos.le).trans
      (mul_le_mul_of_nonneg_right (hv_ge j i) (by linarith))
  have htj : mv * (1 - ⟪u i, u j⟫_ℝ) ≤ term j := by
    have hsub : term j = ⟪v i, v j⟫_ℝ * (1 - ⟪u i, u j⟫_ℝ ^ 2) := by
      dsimp [term]; rw [hujj, hji]; ring
    rw [hsub]
    exact (mul_le_mul_of_nonneg_left hsq_ge hmv_pos.le).trans
      (mul_le_mul_of_nonneg_right (hv_ge i j) (by linarith))
  linarith

private lemma exp_decay_one_sub_inner_of_barrier {N d₁ d₂ : ℕ} (hN : 0 < N) {κ : ℝ} (hκ : 0 < κ)
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hu_norm : ∀ t j, ‖u t j‖ = 1) {mu mv : ℝ} (hmu_pos : 0 < mu) (hmv_pos : 0 < mv)
    (hu_ge : ∀ t ≥ 0, ∀ i j, mu ≤ ⟪u t i, u t j⟫_ℝ)
    (hv_ge : ∀ t ≥ 0, ∀ i j, mv ≤ ⟪v t i, v t j⟫_ℝ)
    (hu_deriv : ∀ t j, HasDerivAt (fun s ↦ u s j)
      ((0 : Matrix (Fin d₁) (Fin d₁) ℝ).toEuclideanLin (u t j) +
        (1 / (N : ℝ)) • ∑ k : Fin N,
          (κ * ⟪v t j, v t k⟫_ℝ) • (u t k - ⟪u t k, u t j⟫_ℝ • u t j)) t) :
    let p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
    let M0 : ℝ := (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨p₀, Finset.mem_univ p₀⟩
      fun p ↦ 1 - ⟪u 0 p.1, u 0 p.2⟫_ℝ
    ∀ t ≥ 0, ∀ i j, 1 - ⟪u t i, u t j⟫_ℝ ≤ M0 * Real.exp (-(κ * mv / (N : ℝ)) * t) := by
  intro p₀ M0
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let lam : ℝ := κ * mv / (N : ℝ)
  have hlam : 0 < lam := div_pos (mul_pos hκ hmv_pos) hN_pos
  have hM0_nn : 0 ≤ M0 := by
    have h0 := Finset.le_sup' (f := fun p : Fin N × Fin N ↦ 1 - ⟪u 0 p.1, u 0 p.2⟫_ℝ)
      (Finset.mem_univ p₀)
    have hdiag : 1 - ⟪u 0 p₀.1, u 0 p₀.2⟫_ℝ = 0 := by
      rw [real_inner_self_eq_norm_sq, hu_norm 0 p₀.1]; norm_num
    linarith
  have hu_cont : ∀ j, Continuous (fun s ↦ u s j) := fun j ↦
    continuous_iff_continuousAt.2 fun s ↦ (hu_deriv s j).continuousAt
  have heps : ∀ ε : ℝ, 0 < ε → ∀ t ≥ 0, ∀ i j,
      Real.exp (lam * t) * (1 - ⟪u t i, u t j⟫_ℝ) < M0 + ε := by
    intro ε hε
    let w : Fin N × Fin N → ℝ → ℝ := fun p t ↦ Real.exp (lam * t) * (1 - ⟪u t p.1, u t p.2⟫_ℝ)
    have hw_cont : ∀ p, Continuous (w p) := fun p ↦
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
        (continuous_const.sub ((hu_cont p.1).inner (hu_cont p.2)))
    by_contra hnot
    push Not at hnot
    obtain ⟨tbad, htbad0, ibad, jbad, hbad⟩ := hnot
    let B : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ p : Fin N × Fin N, M0 + ε ≤ w p t}
    have hB_closed : IsClosed B := by
      have hU : B = Ici 0 ∩ ⋃ p ∈ (Finset.univ : Finset (Fin N × Fin N)),
          {t : ℝ | M0 + ε ≤ w p t} := by ext t; simp [B]
      rw [hU]
      exact isClosed_Ici.inter (isClosed_biUnion_finset fun p _ ↦
        isClosed_le continuous_const (hw_cont p))
    have h0_not : (0 : ℝ) ∉ B := by
      rintro ⟨_, p, hp⟩
      have hle0 : w p 0 ≤ M0 := by
        simpa [w] using Finset.le_sup'
          (f := fun q : Fin N × Fin N ↦ 1 - ⟪u 0 q.1, u 0 q.2⟫_ℝ) (Finset.mem_univ p)
      linarith
    obtain ⟨tStar, htStar_mem, htStar_pos, hnotB⟩ :=
      exists_first_exit_Ici hB_closed (fun _ h ↦ h.1) ⟨tbad, htbad0, (ibad, jbad), hbad⟩ h0_not
    have hbelow : ∀ s ∈ Ico 0 tStar, ∀ p, w p s < M0 + ε := fun s hs p ↦ by
      by_contra hge; exact hnotB s hs ⟨hs.1, p, not_lt.1 hge⟩
    have hle_tStar : ∀ p, w p tStar ≤ M0 + ε := fun p ↦
      le_of_tendsto ((hw_cont p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset (Ioo_mem_nhdsLT htStar_pos) fun s hs ↦
          (hbelow s ⟨hs.1.le, hs.2⟩ p).le)
    obtain ⟨⟨i, j⟩, hij_ge⟩ := htStar_mem.2
    have hij_eq : w (i, j) tStar = M0 + ε := le_antisymm (hle_tStar (i, j)) hij_ge
    have hij_min : ∀ p q, ⟪u tStar i, u tStar j⟫_ℝ ≤ ⟪u tStar p, u tStar q⟫_ℝ := fun p q ↦ by
      have hwp : w (p, q) tStar ≤ w (i, j) tStar := (hle_tStar (p, q)).trans hij_eq.symm.le
      dsimp [w] at hwp
      linarith [le_of_mul_le_mul_left hwp (Real.exp_pos (lam * tStar))]
    have hij_pos : 0 < 1 - ⟪u tStar i, u tStar j⟫_ℝ := by
      have hwpos : 0 < w (i, j) tStar := by linarith
      dsimp [w] at hwpos
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 hwpos
    have hne : i ≠ j := by
      rintro rfl
      rw [real_inner_self_eq_norm_sq, hu_norm tStar i, one_pow, sub_self] at hij_pos
      exact lt_irrefl 0 hij_pos
    have hsum_ge := doubleSphereInnerSum_ge_of_max (hu_norm tStar) hmu_pos hmv_pos hne
      (hu_ge tStar htStar_pos.le i j) hij_pos hij_min (hv_ge tStar htStar_pos.le)
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (lam * s)) (Real.exp (lam * tStar) * lam) tStar := by
      simpa [mul_one] using ((hasDerivAt_id tStar).const_mul lam).exp
    have hw_deriv := hexp_d.mul
      ((hasDerivAt_const tStar (1 : ℝ)).sub (hasDerivAt_inner_of_zero_drift hu_deriv tStar i j))
    let dStar : ℝ := 1 - ⟪u tStar i, u tStar j⟫_ℝ
    let S : ℝ := doubleSphereInnerSum (u tStar) (v tStar) i j
    have hmul_le : 2 * lam * dStar ≤ (κ / (N : ℝ)) * S := by
      rw [show 2 * lam * dStar = (κ / (N : ℝ)) * (2 * mv * dStar) by dsimp [lam]; ring]
      exact mul_le_mul_of_nonneg_left hsum_ge (div_pos hκ hN_pos).le
    have hderiv_neg :
        Real.exp (lam * tStar) * lam * dStar +
          Real.exp (lam * tStar) * (0 - (κ / (N : ℝ)) * S) < 0 := by
      have hexp_pos : 0 < Real.exp (lam * tStar) := Real.exp_pos _
      calc
        Real.exp (lam * tStar) * lam * dStar +
            Real.exp (lam * tStar) * (0 - (κ / (N : ℝ)) * S)
            = Real.exp (lam * tStar) * (lam * dStar - (κ / (N : ℝ)) * S) := by ring
        _ ≤ Real.exp (lam * tStar) * (-lam * dStar) :=
            mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
        _ < 0 := mul_neg_of_pos_of_neg hexp_pos (by nlinarith [hlam, hij_pos])
    obtain ⟨s, hs_mem, hgt⟩ := local_gt_of_hasDerivAt_neg htStar_pos hw_deriv hderiv_neg
    have hlt := hbelow s ⟨hs_mem.1.le, hs_mem.2⟩ (i, j)
    have hgt' : w (i, j) tStar < w (i, j) s := hgt
    linarith
  intro t ht i j
  have hle : Real.exp (lam * t) * (1 - ⟪u t i, u t j⟫_ℝ) ≤ M0 := by
    by_contra hgt
    push Not at hgt
    let ε := (Real.exp (lam * t) * (1 - ⟪u t i, u t j⟫_ℝ) - M0) / 2
    have hε : 0 < ε := half_pos (sub_pos.2 hgt)
    have hlt := heps ε hε t ht i j
    dsimp only [ε] at hlt
    linarith
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith [mul_comm (Real.exp (lam * t)) (1 - ⟪u t i, u t j⟫_ℝ)]

private lemma norm_sub_le_two_exp_of_one_sub_inner_le {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (lam_x lam : ℝ) {t : ℝ} (ht : 0 ≤ t) (hlam : 2 * lam ≤ lam_x)
    (hdec : 1 - ⟪x, y⟫_ℝ ≤ Real.exp (-lam_x * t)) :
    ‖x - y‖ ≤ 2 * Real.exp (-lam * t) := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hsq : ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫_ℝ) := by
    rw [norm_sub_sq_real, hx, hy]; ring
  have hexp_le : Real.exp (-lam_x * t) ≤ Real.exp (-(2 * lam) * t) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hpow : (2 * Real.exp (-lam * t)) ^ 2 = 4 * Real.exp (-(2 * lam) * t) := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
  have h4 : 2 * Real.exp (-(2 * lam) * t) ≤ 4 * Real.exp (-(2 * lam) * t) := by
    linarith [Real.exp_pos (-(2 * lam) * t)]
  linarith

private lemma tendsto_sup_norm_sub_zero {N d : ℕ} (hN : 0 < N)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {C lam : ℝ} (hlam : 0 < lam)
    (hbound : ∀ t ≥ 0, ∀ i j, ‖x t i - x t j‖ ≤ C * Real.exp (-lam * t)) :
    Tendsto (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ ‖x t p.1 - x t p.2‖) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ C * Real.exp (-lam * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def, id_eq] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hlam)))
  refine squeeze_zero' (Eventually.of_forall fun t ↦ (norm_nonneg _).trans
    (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖x t p.1 - x t p.2‖)
      (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact Finset.sup'_le _ _ fun p _ ↦ hbound t ht p.1 p.2

/-- **Complete aggregation for the double sphere model** (Proposition 2.1 `\label{P2.1}`):
for `0 < N`, `0 < κ`, homogeneous skew-symmetric natural frequencies `Ω, Λ`, positively
correlated initial data `∀ i j, 0 < ⟪u₀ i, u₀ j⟫_ℝ` and `∀ i j, 0 < ⟪v₀ i, v₀ j⟫_ℝ`, and any
global solution `(u, v)` of `\eqref{B-1}`, all pairwise distances decay exponentially as `t → ∞`
and the ensemble diameters tend to `0` as `t → atTop`. -/
theorem doubleSphere_complete_aggregation {N d₁ d₂ : ℕ} (hN : 0 < N) {κ : ℝ} (hκ : 0 < κ)
    {Ω : Matrix (Fin d₁) (Fin d₁) ℝ} {Λ : Matrix (Fin d₂) (Fin d₂) ℝ}
    (hΩ : Ωᵀ = -Ω) (hΛ : Λᵀ = -Λ)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {v₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hu₀_pos : ∀ i j, 0 < ⟪u₀ i, u₀ j⟫_ℝ) (hv₀_pos : ∀ i j, 0 < ⟪v₀ i, v₀ j⟫_ℝ)
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hsol : IsDoubleSphereSol κ (fun _ ↦ Ω) (fun _ ↦ Λ) u₀ v₀ u v) :
    (∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ∀ i j,
      ‖u t i - u t j‖ ≤ C * Real.exp (-lam * t) ∧
      ‖v t i - v t j‖ ≤ C * Real.exp (-lam * t)) ∧
    Tendsto (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ ‖u t p.1 - u t p.2‖) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ ‖v t p.1 - v t p.2‖) atTop (𝓝 0) := by
  let uTilde : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁) := fun t j ↦ gaugeOp Ω t (u t j)
  let vTilde : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂) := fun t j ↦ gaugeOp Λ t (v t j)
  obtain ⟨hsol0, hu_dist, hv_dist⟩ := doubleSphere_gauge_reduction hΩ hΛ hsol
  have hnorm0 := hsol0.norm_eq_one (fun _ ↦ by simp) (fun _ ↦ by simp)
  let p₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  let m_u0 : ℝ := (Finset.univ : Finset (Fin N × Fin N)).inf' ⟨p₀, Finset.mem_univ p₀⟩
    fun p ↦ ⟪u₀ p.1, u₀ p.2⟫_ℝ
  let m_v0 : ℝ := (Finset.univ : Finset (Fin N × Fin N)).inf' ⟨p₀, Finset.mem_univ p₀⟩
    fun p ↦ ⟪v₀ p.1, v₀ p.2⟫_ℝ
  have hmu0_pos : 0 < m_u0 := (Finset.lt_inf'_iff _).2 fun p _ ↦ hu₀_pos p.1 p.2
  have hmv0_pos : 0 < m_v0 := (Finset.lt_inf'_iff _).2 fun p _ ↦ hv₀_pos p.1 p.2
  have hbar := doubleSphere_inner_barrier_zero hN hκ hu₀_pos hv₀_pos hsol0
  have hdec_u := exp_decay_one_sub_inner_of_barrier hN hκ (fun t j ↦ (hnorm0 t j).1)
    hmu0_pos hmv0_pos (fun t ht i j ↦ (hbar t ht i j).1) (fun t ht i j ↦ (hbar t ht i j).2)
    hsol0.hasDerivAt_u
  have hdec_v := exp_decay_one_sub_inner_of_barrier hN hκ (fun t j ↦ (hnorm0 t j).2)
    hmv0_pos hmu0_pos (fun t ht i j ↦ (hbar t ht i j).2) (fun t ht i j ↦ (hbar t ht i j).1)
    hsol0.hasDerivAt_v
  let lam_u : ℝ := κ * m_v0 / (N : ℝ)
  let lam_v : ℝ := κ * m_u0 / (N : ℝ)
  let lam : ℝ := min lam_u lam_v / 2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hlam : 0 < lam := half_pos (lt_min (div_pos (mul_pos hκ hmv0_pos) hN_pos)
    (div_pos (mul_pos hκ hmu0_pos) hN_pos))
  have hMu_le1 : ((Finset.univ : Finset (Fin N × Fin N)).sup' ⟨p₀, Finset.mem_univ p₀⟩
      fun p ↦ 1 - ⟪uTilde 0 p.1, uTilde 0 p.2⟫_ℝ) ≤ 1 := Finset.sup'_le _ _ fun p _ ↦ by
    dsimp only [uTilde]; rw [hsol0.init_u p.1, hsol0.init_u p.2]; linarith [hu₀_pos p.1 p.2]
  have hMv_le1 : ((Finset.univ : Finset (Fin N × Fin N)).sup' ⟨p₀, Finset.mem_univ p₀⟩
      fun p ↦ 1 - ⟪vTilde 0 p.1, vTilde 0 p.2⟫_ℝ) ≤ 1 := Finset.sup'_le _ _ fun p _ ↦ by
    dsimp only [vTilde]; rw [hsol0.init_v p.1, hsol0.init_v p.2]; linarith [hv₀_pos p.1 p.2]
  have hexp_bound : ∀ t ≥ 0, ∀ i j,
      ‖u t i - u t j‖ ≤ 2 * Real.exp (-lam * t) ∧
      ‖v t i - v t j‖ ≤ 2 * Real.exp (-lam * t) := fun t ht i j ↦
    ⟨hu_dist t i j ▸ norm_sub_le_two_exp_of_one_sub_inner_le (hnorm0 t i).1 (hnorm0 t j).1
        lam_u lam ht (by dsimp only [lam]; linarith [min_le_left lam_u lam_v])
        ((hdec_u t ht i j).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hMu_le1 (Real.exp_pos _).le)),
      hv_dist t i j ▸ norm_sub_le_two_exp_of_one_sub_inner_le (hnorm0 t i).2 (hnorm0 t j).2
        lam_v lam ht (by dsimp only [lam]; linarith [min_le_right lam_u lam_v])
        ((hdec_v t ht i j).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hMv_le1 (Real.exp_pos _).le))⟩
  exact ⟨⟨2, zero_lt_two, lam, hlam, hexp_bound⟩,
    tendsto_sup_norm_sub_zero hN hlam fun t ht i j ↦ (hexp_bound t ht i j).1,
    tendsto_sup_norm_sub_zero hN hlam fun t ht i j ↦ (hexp_bound t ht i j).2⟩

end CompleteAggregation

/-! ### 6. Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete non-degenerate intended-domain witness (`N = 2`, `d₁ = 2`, `d₂ = 3`, `κ = 1`,
nonzero skew-symmetric `Ω` and `Λ`, and distinct unit initial vectors in the open positive
hemisphere) satisfying every hypothesis and conclusion of
`Papers.arxiv_2112_14272.doubleSphere_complete_aggregation`. -/
theorem doubleSphere_complete_aggregation_witness :
    ∃ (Ω : Matrix (Fin 2) (Fin 2) ℝ) (Λ : Matrix (Fin 3) (Fin 3) ℝ)
      (u₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (v₀ : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (u : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)) (v : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 3)),
      Ωᵀ = -Ω ∧ Ω ≠ 0 ∧ Λᵀ = -Λ ∧ Λ ≠ 0 ∧
      u₀ 0 ≠ u₀ 1 ∧ v₀ 0 ≠ v₀ 1 ∧
      (∀ i, ‖u₀ i‖ = 1 ∧ ‖v₀ i‖ = 1) ∧
      (∀ i j, 0 < ⟪u₀ i, u₀ j⟫_ℝ) ∧ (∀ i j, 0 < ⟪v₀ i, v₀ j⟫_ℝ) ∧
      IsDoubleSphereSol 1 (fun _ ↦ Ω) (fun _ ↦ Λ) u₀ v₀ u v ∧
      (∃ C > 0, ∃ lam > 0, ∀ t ≥ 0, ∀ i j,
        ‖u t i - u t j‖ ≤ C * Real.exp (-lam * t) ∧
        ‖v t i - v t j‖ ≤ C * Real.exp (-lam * t)) ∧
      Tendsto (fun t ↦ (Finset.univ : Finset (Fin 2 × Fin 2)).sup'
        ⟨(0, 0), Finset.mem_univ _⟩ fun p ↦ ‖u t p.1 - u t p.2‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (Finset.univ : Finset (Fin 2 × Fin 2)).sup'
        ⟨(0, 0), Finset.mem_univ _⟩ fun p ↦ ‖v t p.1 - v t p.2‖) atTop (𝓝 0) := by
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
  let Λ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -1 | 1, 0 => 1 | 0, 2 => 2 | 2, 0 => -2 | 1, 2 => -1 | 2, 1 => 1 | _, _ => 0
  let u₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then 1 else 0)
    else WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then (3 / 5 : ℝ) else 4 / 5)
  let v₀ : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    if i = 0 then WithLp.toLp 2 (fun k : Fin 3 ↦ if k = 0 then 1 else 0)
    else WithLp.toLp 2 (fun k : Fin 3 ↦ if k = 0 then (1 / 3 : ℝ) else 2 / 3)
  have hΩ : Ωᵀ = -Ω := by ext i j; fin_cases i <;> fin_cases j <;> simp [Ω]
  have hΩ_ne : Ω ≠ 0 := by
    intro h
    have h10 : Ω 1 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := congrFun (congrFun h 1) 0
    norm_num [Ω] at h10
  have hΛ : Λᵀ = -Λ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Λ]
  have hΛ_ne : Λ ≠ 0 := by
    intro h
    have h10 : Λ 1 0 = (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 := congrFun (congrFun h 1) 0
    norm_num [Λ] at h10
  have hu₀_ne : u₀ 0 ≠ u₀ 1 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num [u₀] at h0
  have hv₀_ne : v₀ 0 ≠ v₀ 1 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; norm_num [v₀] at h0
  have hu₀_norm : ∀ i, ‖u₀ i‖ = 1 := fun i ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> norm_num [u₀]
  have hv₀_norm : ∀ i, ‖v₀ i‖ = 1 := fun i ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> norm_num [v₀]
  have hu₀_pos : ∀ i j, 0 < ⟪u₀ i, u₀ j⟫_ℝ := fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [u₀]
  have hv₀_pos : ∀ i j, 0 < ⟪v₀ i, v₀ j⟫_ℝ := fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> norm_num [v₀]
  obtain ⟨⟨u, v⟩, hsol, -⟩ := existsUnique_doubleSphereSol (N := 2) zero_lt_two 1
    (fun _ ↦ Ω) (fun _ ↦ Λ) (fun _ ↦ hΩ) (fun _ ↦ hΛ) hu₀_norm hv₀_norm
  obtain ⟨hexp, hlim_u, hlim_v⟩ := doubleSphere_complete_aggregation zero_lt_two zero_lt_one
    hΩ hΛ hu₀_pos hv₀_pos hsol
  exact ⟨Ω, Λ, u₀, v₀, u, v, hΩ, hΩ_ne, hΛ, hΛ_ne, hu₀_ne, hv₀_ne,
    fun i ↦ ⟨hu₀_norm i, hv₀_norm i⟩, hu₀_pos, hv₀_pos, hsol, hexp, hlim_u, hlim_v⟩

end Witness

end Papers.arxiv_2112_14272

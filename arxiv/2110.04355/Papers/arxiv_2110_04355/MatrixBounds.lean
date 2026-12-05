module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Figen Oztoprak, Richard Byrd, Jorge
   Nocedal, "Constrained Optimization in the Presence of Noise", arXiv:2110.04355,
   https://arxiv.org/abs/2110.04355, DOI: https://doi.org/10.1137/21m1450999. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Matrix, Projection, and Step-Decomposition Bounds for Noisy SQP

Foundational vector norms, induced $(1,2)$ operator norms, smallest singular value coercivity,
Stewart-type orthogonal projection perturbation bounds, and the KKT / orthogonal step decomposition
for the noise-tolerant equality-constrained SQP algorithm of Oztoprak, Byrd, and Nocedal
(`arXiv:2110.04355`).

## Main declarations

- **Vector and `(1, 2)` matrix norms**: `l1Norm`, `l2Norm`, `linfNorm`, `opNorm12`, together with
  triangle, scaling, comparison, Cauchy--Schwarz, Hölder, and operator-norm bounds
  (`l2_opNorm_le_opNorm12`, `l1Norm_mulVec_le_opNorm12`, `l2Norm_mulVec_le_opNorm12`).
- **Smallest singular value**: `sigmaMin`, bidirectional coercivity characterizations
  (`gamma_mul_l2Norm_le_transpose_of_sigmaMin_ge`, `sigmaMin_ge_of_forall_l2Norm_transpose_ge`),
  and full-row-rank Gram consequences (`injective_transpose_mulVec_of_sigmaMin_ge`,
  `posDef_mul_transpose_of_sigmaMin_ge`, `isUnit_mul_transpose_of_sigmaMin_ge`).
- **Null-space projector and right-inverse perturbation bounds**: `tangentialProj`, `rightInverse`,
  identification with `Optimization.kerProjector`, right-inverse norm bound
  `l2_opNorm_rightInverse_perturbed_le`, and Stewart's projection perturbation bound
  `l2_opNorm_tangentialProj_sub_le`.
- **SQP subproblem, orthogonal decomposition, and projected-gradient lower bound**:
  `leastSquaresMultiplier`, `normalStep`, `tangentialStep`, `sqpStep`, orthogonality
  `normalStep_dotProduct_tangentialStep`, KKT and unique QP optimality (`sqpStep_satisfies_kkt`,
  `sqpStep_isUnique_qpMinimizer`), and `l2Norm_tangentialProj_le_perturbed_add`.

## Source correspondence

Anchored to `ConDFO.tex` (`arXiv:2110.04355`):
- Section 3 (`\eqref{singv}`): `sigmaMin`, `gamma_mul_l2Norm_le_transpose_of_sigmaMin_ge`,
  `sigmaMin_ge_of_forall_l2Norm_transpose_ge`.
- Section 3 (`\eqref{mudef}`, `\eqref{projection}`, `\eqref{marina}`): `rightInverse`,
  `tangentialProj`, `l2_opNorm_rightInverse_perturbed_le`, `l2_opNorm_tangentialProj_sub_le`.
- Sections 1--3 (`\eqref{kkt}`--`\eqref{lincons}`, `\eqref{linden}`, `\eqref{kkt-qp}`,
  `\eqref{ddecomp}`, `\eqref{uv}`): `leastSquaresMultiplier`, `normalStep`, `tangentialStep`,
  `sqpStep`, `sqpStep_satisfies_kkt`, `sqpStep_isUnique_qpMinimizer`,
  `l2Norm_tangentialProj_le_perturbed_add`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2110_04355

/-! ### 1. Vector and `(1, 2)` Matrix Norms -/

section Norms

/-- The $\ell_1$ vector norm on `Fin k → ℝ`: `∑ i, |v i|`. -/
noncomputable def l1Norm {k : ℕ} (v : Fin k → ℝ) : ℝ := ∑ i, |v i|

/-- The $\ell_2$ Euclidean vector norm on `Fin k → ℝ`. -/
noncomputable def l2Norm {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖

/-- The $\ell_\infty$ sup vector norm on `Fin k → ℝ`. -/
noncomputable def linfNorm {k : ℕ} (v : Fin k → ℝ) : ℝ := ‖v‖

/-- The matrix norm induced by $\ell_2$ on `Fin n → ℝ` and $\ell_1$ on `Fin m → ℝ`. -/
noncomputable def opNorm12 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 1 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
      (A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap))‖

private noncomputable def mulVecLp12 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ) :=
  (WithLp.linearEquiv 1 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    (A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)

private lemma mulVecLp12_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : mulVecLp12 A x = WithLp.toLp 1 (A *ᵥ x.ofLp) := rfl

private lemma mulVecLp12_zero {m n : ℕ} : mulVecLp12 (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext x i; simp [mulVecLp12_apply]

private lemma mulVecLp12_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    mulVecLp12 (-A) = -mulVecLp12 A := by
  ext x i; simp [mulVecLp12_apply, Matrix.neg_mulVec]

private lemma mulVecLp12_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    mulVecLp12 (c • A) = c • mulVecLp12 A := by
  ext x i; simp [mulVecLp12_apply, Matrix.smul_mulVec]

private lemma mulVecLp12_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    mulVecLp12 (A + B) = mulVecLp12 A + mulVecLp12 B := by
  ext x i; simp [mulVecLp12_apply, Matrix.add_mulVec]

theorem l1Norm_def {k : ℕ} (v : Fin k → ℝ) : l1Norm v = ∑ i, |v i| := rfl
theorem l2Norm_def {k : ℕ} (v : Fin k → ℝ) :
    l2Norm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ := rfl
theorem linfNorm_def {k : ℕ} (v : Fin k → ℝ) : linfNorm v = ‖v‖ := rfl
theorem opNorm12_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    opNorm12 A = ‖LinearMap.toContinuousLinearMap
      ((WithLp.linearEquiv 1 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
        (A.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap))‖ := rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ l2Norm v := norm_nonneg _
/-- Nonnegativity of `linfNorm`. -/
theorem linfNorm_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ linfNorm v := norm_nonneg _
/-- Nonnegativity of `opNorm12`. -/
theorem opNorm12_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ opNorm12 A := norm_nonneg _

@[simp, grind =] theorem l1Norm_zero {k : ℕ} : l1Norm (0 : Fin k → ℝ) = 0 := by simp [l1Norm_def]
@[simp, grind =] theorem l1Norm_neg {k : ℕ} (v : Fin k → ℝ) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm_def]
@[simp, grind =] theorem l1Norm_smul {k : ℕ} (c : ℝ) (v : Fin k → ℝ) :
    l1Norm (c • v) = |c| * l1Norm v := by simp [l1Norm_def, abs_mul, Finset.mul_sum]
@[simp, grind =] theorem l1Norm_eq_zero_iff {k : ℕ} (v : Fin k → ℝ) : l1Norm v = 0 ↔ v = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [funext_iff]

@[simp, grind =] theorem l2Norm_zero {k : ℕ} : l2Norm (0 : Fin k → ℝ) = 0 := by simp [l2Norm_def]
@[simp, grind =] theorem l2Norm_neg {k : ℕ} (v : Fin k → ℝ) : l2Norm (-v) = l2Norm v := by
  rw [l2Norm_def, l2Norm_def, WithLp.toLp_neg, norm_neg]
@[simp, grind =] theorem l2Norm_smul {k : ℕ} (c : ℝ) (v : Fin k → ℝ) :
    l2Norm (c • v) = |c| * l2Norm v := by
  rw [l2Norm_def, l2Norm_def, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
@[simp, grind =] theorem l2Norm_eq_zero_iff {k : ℕ} (v : Fin k → ℝ) : l2Norm v = 0 ↔ v = 0 := by
  rw [l2Norm_def, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by subst h; rfl⟩

@[simp, grind =] theorem linfNorm_zero {k : ℕ} : linfNorm (0 : Fin k → ℝ) = 0 := by
  simp [linfNorm_def]
@[simp, grind =] theorem linfNorm_neg {k : ℕ} (v : Fin k → ℝ) : linfNorm (-v) = linfNorm v := by
  simp [linfNorm_def]
@[simp, grind =] theorem linfNorm_smul {k : ℕ} (c : ℝ) (v : Fin k → ℝ) :
    linfNorm (c • v) = |c| * linfNorm v := by
  rw [linfNorm_def, linfNorm_def, norm_smul, Real.norm_eq_abs]
@[simp, grind =] theorem linfNorm_eq_zero_iff {k : ℕ} (v : Fin k → ℝ) :
    linfNorm v = 0 ↔ v = 0 := by simp [linfNorm_def]

@[simp, grind =] theorem opNorm12_zero {m n : ℕ} :
    opNorm12 (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  change ‖LinearMap.toContinuousLinearMap (mulVecLp12 (0 : Matrix (Fin m) (Fin n) ℝ))‖ = 0
  rw [mulVecLp12_zero, map_zero, norm_zero]
@[simp, grind =] theorem opNorm12_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    opNorm12 (-A) = opNorm12 A := by
  change ‖LinearMap.toContinuousLinearMap (mulVecLp12 (-A))‖ =
    ‖LinearMap.toContinuousLinearMap (mulVecLp12 A)‖
  rw [mulVecLp12_neg, map_neg, norm_neg]
@[simp, grind =] theorem opNorm12_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    opNorm12 (c • A) = |c| * opNorm12 A := by
  change ‖LinearMap.toContinuousLinearMap (mulVecLp12 (c • A))‖ =
    |c| * ‖LinearMap.toContinuousLinearMap (mulVecLp12 A)‖
  rw [mulVecLp12_smul, map_smul, norm_smul, Real.norm_eq_abs]
@[simp, grind =] theorem opNorm12_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    opNorm12 A = 0 ↔ A = 0 := by
  change ‖LinearMap.toContinuousLinearMap (mulVecLp12 A)‖ = 0 ↔ A = 0
  rw [norm_eq_zero]
  constructor
  · intro h
    ext i j
    have hx := congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] PiLp 1 (fun _ : Fin m ↦ ℝ) ↦
      (f (EuclideanSpace.single j (1 : ℝ))).ofLp i) h
    simpa [mulVecLp12_apply, Matrix.mulVec_single] using hx
  · rintro rfl
    rw [mulVecLp12_zero, map_zero]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {k : ℕ} (u v : Fin k → ℝ) : l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  simp only [l1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _

/-- Subtraction triangle inequality for `l1Norm`. -/
theorem l1Norm_sub_le {k : ℕ} (u v : Fin k → ℝ) : l1Norm (u - v) ≤ l1Norm u + l1Norm v := by
  simpa only [sub_eq_add_neg, l1Norm_neg] using l1Norm_add_le u (-v)

/-- Reverse triangle inequality for `l1Norm`. -/
theorem abs_l1Norm_sub_le {k : ℕ} (u v : Fin k → ℝ) : |l1Norm u - l1Norm v| ≤ l1Norm (u - v) := by
  rw [abs_le]
  have h1 : l1Norm u ≤ l1Norm (u - v) + l1Norm v := by
    simpa [sub_add_cancel] using l1Norm_add_le (u - v) v
  have h2 := l1Norm_sub_le u (u - v)
  rw [sub_sub_cancel] at h2
  exact ⟨by linarith, by linarith⟩

/-- Triangle inequality for `l2Norm`. -/
theorem l2Norm_add_le {k : ℕ} (u v : Fin k → ℝ) : l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  rw [l2Norm_def, l2Norm_def, l2Norm_def, WithLp.toLp_add]
  exact norm_add_le _ _

/-- Subtraction triangle inequality for `l2Norm`. -/
theorem l2Norm_sub_le {k : ℕ} (u v : Fin k → ℝ) : l2Norm (u - v) ≤ l2Norm u + l2Norm v := by
  simpa only [sub_eq_add_neg, l2Norm_neg] using l2Norm_add_le u (-v)

/-- Reverse triangle inequality for `l2Norm`. -/
theorem abs_l2Norm_sub_le {k : ℕ} (u v : Fin k → ℝ) : |l2Norm u - l2Norm v| ≤ l2Norm (u - v) := by
  rw [abs_le]
  have h1 : l2Norm u ≤ l2Norm (u - v) + l2Norm v := by
    simpa [sub_add_cancel] using l2Norm_add_le (u - v) v
  have h2 := l2Norm_sub_le u (u - v)
  rw [sub_sub_cancel] at h2
  exact ⟨by linarith, by linarith⟩

/-- Triangle inequality for `linfNorm`. -/
theorem linfNorm_add_le {k : ℕ} (u v : Fin k → ℝ) : linfNorm (u + v) ≤ linfNorm u + linfNorm v :=
  norm_add_le u v

/-- Subtraction triangle inequality for `linfNorm`. -/
theorem linfNorm_sub_le {k : ℕ} (u v : Fin k → ℝ) : linfNorm (u - v) ≤ linfNorm u + linfNorm v :=
  norm_sub_le u v

/-- Triangle inequality for `opNorm12`. -/
theorem opNorm12_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    opNorm12 (A + B) ≤ opNorm12 A + opNorm12 B := by
  change ‖LinearMap.toContinuousLinearMap (mulVecLp12 (A + B))‖ ≤
    ‖LinearMap.toContinuousLinearMap (mulVecLp12 A)‖ +
      ‖LinearMap.toContinuousLinearMap (mulVecLp12 B)‖
  rw [mulVecLp12_add, map_add]
  exact norm_add_le _ _

/-- Subtraction triangle inequality for `opNorm12`. -/
theorem opNorm12_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    opNorm12 (A - B) ≤ opNorm12 A + opNorm12 B := by
  simpa only [sub_eq_add_neg, opNorm12_neg] using opNorm12_add_le A (-B)

/-- The squared Euclidean norm equals the self dot product. -/
theorem l2Norm_sq_eq_dotProduct {k : ℕ} (v : Fin k → ℝ) : l2Norm v ^ 2 = v ⬝ᵥ v := by
  rw [l2Norm_def, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Comparison between the $\ell_2$ and $\ell_1$ vector norms: `l2Norm v ≤ l1Norm v`. -/
theorem l2Norm_le_l1Norm {k : ℕ} (v : Fin k → ℝ) : l2Norm v ≤ l1Norm v := by
  have hsq : l2Norm v ^ 2 ≤ l1Norm v ^ 2 := by
    rw [l2Norm_sq_eq_dotProduct, l1Norm_def, sq]
    simp only [dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← abs_mul_abs_self (v i)]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg (v i))
  exact (sq_le_sq₀ (l2Norm_nonneg v) (l1Norm_nonneg v)).mp hsq

/-- Entrywise bound by the $\ell_\infty$ norm: `|v i| ≤ linfNorm v`. -/
theorem abs_apply_le_linfNorm {k : ℕ} (v : Fin k → ℝ) (i : Fin k) : |v i| ≤ linfNorm v := by
  rw [linfNorm_def]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

/-- Hölder inequality for `linfNorm` and `l1Norm`: `|u ⬝ᵥ v| ≤ linfNorm u * l1Norm v`. -/
theorem abs_dotProduct_le_linfNorm_mul_l1Norm {k : ℕ} (u v : Fin k → ℝ) :
    |u ⬝ᵥ v| ≤ linfNorm u * l1Norm v := by
  rw [dotProduct, l1Norm_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_apply_le_linfNorm u i) (abs_nonneg (v i))

/-- Cauchy--Schwarz inequality for `l2Norm`: `|u ⬝ᵥ v| ≤ l2Norm u * l2Norm v`. -/
theorem abs_dotProduct_le_l2Norm_mul_l2Norm {k : ℕ} (u v : Fin k → ℝ) :
    |u ⬝ᵥ v| ≤ l2Norm u * l2Norm v := by
  have h : u ⬝ᵥ v = ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin k)),
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [h, l2Norm_def, l2Norm_def]
  simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ)
    (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin k)) (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))

/-- Comparison between the $\ell_\infty$ and $\ell_2$ vector norms: `linfNorm v ≤ l2Norm v`. -/
theorem linfNorm_le_l2Norm {k : ℕ} (v : Fin k → ℝ) : linfNorm v ≤ l2Norm v := by
  rw [linfNorm_def]
  refine (pi_norm_le_iff_of_nonneg (l2Norm_nonneg v)).mpr fun i ↦ ?_
  rw [l2Norm_def]
  exact PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k)) i

/-- Induced $(1, 2)$ operator-norm action bound: `l1Norm (A *ᵥ d) ≤ opNorm12 A * l2Norm d`. -/
theorem l1Norm_mulVec_le_opNorm12 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    l1Norm (A *ᵥ d) ≤ opNorm12 A * l2Norm d := by
  have hlhs : l1Norm (A *ᵥ d) =
      ‖LinearMap.toContinuousLinearMap (mulVecLp12 A) (WithLp.toLp 2 d)‖ := by
    rw [LinearMap.coe_toContinuousLinearMap', mulVecLp12_apply, PiLp.norm_eq_of_L1]
    simp [l1Norm_def, Real.norm_eq_abs]
  rw [hlhs, opNorm12, l2Norm_def]
  exact (LinearMap.toContinuousLinearMap (mulVecLp12 A)).le_opNorm (WithLp.toLp 2 d)

/-- Matrix $\ell_2$ operator-action bound: `l2Norm (A *ᵥ d) ≤ ‖A‖ * l2Norm d`. -/
theorem l2Norm_mulVec_le_l2_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    l2Norm (A *ᵥ d) ≤ ‖A‖ * l2Norm d := by
  rw [l2Norm_def, l2Norm_def]
  exact A.l2_opNorm_mulVec (WithLp.toLp 2 d)

/-- Domination of the $\ell_2$ operator norm by the $(1, 2)$ operator norm: `‖A‖ ≤ opNorm12 A`. -/
theorem l2_opNorm_le_opNorm12 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ‖A‖ ≤ opNorm12 A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (opNorm12_nonneg A) fun x ↦ ?_
  change l2Norm (A *ᵥ x.ofLp) ≤ opNorm12 A * l2Norm x.ofLp
  exact (l2Norm_le_l1Norm (A *ᵥ x.ofLp)).trans (l1Norm_mulVec_le_opNorm12 A x.ofLp)

/-- Action bound `l2Norm (A *ᵥ d) ≤ opNorm12 A * l2Norm d`. -/
theorem l2Norm_mulVec_le_opNorm12 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    l2Norm (A *ᵥ d) ≤ opNorm12 A * l2Norm d :=
  (l2Norm_le_l1Norm (A *ᵥ d)).trans (l1Norm_mulVec_le_opNorm12 A d)

end Norms

/-! ### 2. Smallest Singular Value `sigmaMin` -/

section SingularValues

/-- Smallest singular value $\sigma_{\min}(J)$ of an $m \times n$ matrix ($0$ when $m = 0$). -/
noncomputable def sigmaMin {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if 0 < m then J.toEuclideanLin.singularValues (m - 1) else 0

theorem sigmaMin_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    sigmaMin J = if 0 < m then J.toEuclideanLin.singularValues (m - 1) else 0 := rfl

/-- Nonnegativity of `sigmaMin`. -/
theorem sigmaMin_nonneg {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ sigmaMin J := by
  rw [sigmaMin_def]
  split_ifs
  · exact LinearMap.singularValues_nonneg _ _
  · exact le_rfl

@[simp, grind =] theorem sigmaMin_zero {m n : ℕ} :
    sigmaMin (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [sigmaMin_def]
@[simp, grind =] theorem sigmaMin_zero_rows {n : ℕ} (J : Matrix (Fin 0) (Fin n) ℝ) :
    sigmaMin J = 0 := by simp [sigmaMin_def]
@[simp, grind =] theorem sigmaMin_smul {m n : ℕ} (c : ℝ) (J : Matrix (Fin m) (Fin n) ℝ) :
    sigmaMin (c • J) = |c| * sigmaMin J := by
  rw [sigmaMin_def, sigmaMin_def]
  split_ifs with hm
  · rw [map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul,
      Real.norm_eq_abs]
  · simp
@[simp, grind =] theorem sigmaMin_neg {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    sigmaMin (-J) = sigmaMin J := by simpa using sigmaMin_smul (-1) J

private lemma singularValues_transpose_toEuclideanLin {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    Jᵀ.toEuclideanLin.singularValues = J.toEuclideanLin.singularValues := by
  have hT : Jᵀ.toEuclideanLin = LinearMap.adjoint J.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hT, LinearMap.singularValues_adjoint]

private lemma inner_adjoint_comp_self_toEuclideanLin {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ⟪(LinearMap.adjoint Jᵀ.toEuclideanLin ∘ₗ Jᵀ.toEuclideanLin) x, x⟫_ℝ =
      l2Norm (Jᵀ *ᵥ x.ofLp) ^ 2 := by
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq, l2Norm_def]
  rfl

private lemma injective_transpose_mulVec_of_coercive {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {c : ℝ} (hc : 0 < c) (h : ∀ u : Fin m → ℝ, c * l2Norm u ≤ l2Norm (Jᵀ *ᵥ u)) :
    Function.Injective Jᵀ.mulVec := by
  intro u₁ u₂ heq
  have hdiff : Jᵀ *ᵥ (u₁ - u₂) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
  have hle : c * l2Norm (u₁ - u₂) ≤ 0 := by simpa [hdiff] using h (u₁ - u₂)
  have h0 : l2Norm (u₁ - u₂) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle hc) (l2Norm_nonneg _)
  exact sub_eq_zero.mp ((l2Norm_eq_zero_iff (u₁ - u₂)).mp h0)

/-- **Coercivity from smallest singular value**: if `0 < γ` and `γ ≤ sigmaMin J`, then
`γ * l2Norm u ≤ l2Norm (Jᵀ *ᵥ u)` for every `u : Fin m → ℝ`. -/
theorem gamma_mul_l2Norm_le_transpose_of_sigmaMin_ge {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ} (hγ : 0 < γ) (hσ : γ ≤ sigmaMin J) (u : Fin m → ℝ) :
    γ * l2Norm u ≤ l2Norm (Jᵀ *ᵥ u) := by
  by_cases hm : 0 < m
  · have hm_rank : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
    let T := Jᵀ.toEuclideanLin
    let S := T.isSymmetric_adjoint_comp_self
    let b := S.eigenvectorBasis hm_rank
    let kLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    have hσ_eq : sigmaMin J = T.singularValues (m - 1) := by
      simp [sigmaMin_def, hm, singularValues_transpose_toEuclideanLin, T]
    have hσ_sq : sigmaMin J ^ 2 = S.eigenvalues hm_rank kLast := by
      rw [hσ_eq]; exact T.sq_singularValues_fin hm_rank kLast
    let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
    have hparseval : ∑ i : Fin m, ‖b.repr x i‖ ^ 2 = l2Norm u ^ 2 := by
      simpa only [b.repr_apply_apply, l2Norm_def] using b.sum_sq_norm_inner_right x
    have hquad : l2Norm (Jᵀ *ᵥ u) ^ 2 =
        ∑ i : Fin m, S.eigenvalues hm_rank i * ‖b.repr x i‖ ^ 2 := by
      rw [← inner_adjoint_comp_self_toEuclideanLin J x]
      simpa only [RCLike.re_to_real] using
        S.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hm_rank x
    have hle_sum : sigmaMin J ^ 2 * l2Norm u ^ 2 ≤ l2Norm (Jᵀ *ᵥ u) ^ 2 := by
      rw [hquad, ← hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_le : i ≤ kLast := by rw [Fin.le_def]; exact Nat.le_pred_of_lt i.isLt
      exact mul_le_mul_of_nonneg_right (hσ_sq ▸ S.eigenvalues_antitone hm_rank hi_le) (sq_nonneg _)
    have hγ_sq : (γ * l2Norm u) ^ 2 ≤ l2Norm (Jᵀ *ᵥ u) ^ 2 := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ.le hσ 2) (sq_nonneg _)).trans hle_sum
    exact (sq_le_sq₀ (mul_nonneg hγ.le (l2Norm_nonneg u)) (l2Norm_nonneg _)).mp hγ_sq
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    have hu : u = 0 := Subsingleton.elim u 0
    rw [hu, l2Norm_zero, Matrix.mulVec_zero, l2Norm_zero, mul_zero]

/-- **Converse smallest singular value characterization**: if `0 < m`, `0 ≤ γ`, and
`γ * l2Norm u ≤ l2Norm (Jᵀ *ᵥ u)` for all `u : Fin m → ℝ`, then `γ ≤ sigmaMin J`. -/
theorem sigmaMin_ge_of_forall_l2Norm_transpose_ge {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ)
    (h : ∀ u : Fin m → ℝ, γ * l2Norm u ≤ l2Norm (Jᵀ *ᵥ u)) :
    γ ≤ sigmaMin J := by
  have hm_rank : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  let T := Jᵀ.toEuclideanLin
  let S := T.isSymmetric_adjoint_comp_self
  let kLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  let v : EuclideanSpace ℝ (Fin m) := S.eigenvectorBasis hm_rank kLast
  have hv_norm : l2Norm v.ofLp = 1 := by
    rw [l2Norm_def, WithLp.toLp_ofLp]; exact (S.eigenvectorBasis hm_rank).norm_eq_one kLast
  have hσ_eq : sigmaMin J = T.singularValues (m - 1) := by
    simp [sigmaMin_def, hm, singularValues_transpose_toEuclideanLin, T]
  have heig : (LinearMap.adjoint T ∘ₗ T) v = (sigmaMin J ^ 2) • v := by
    rw [hσ_eq, T.sq_singularValues_fin hm_rank kLast]
    exact S.apply_eigenvectorBasis hm_rank kLast
  have hv_apply_sq : l2Norm (Jᵀ *ᵥ v.ofLp) ^ 2 = sigmaMin J ^ 2 := by
    rw [← inner_adjoint_comp_self_toEuclideanLin J v, heig, inner_smul_left,
      real_inner_self_eq_norm_sq, (S.eigenvectorBasis hm_rank).norm_eq_one kLast]
    simp
  have h1 : γ ^ 2 ≤ sigmaMin J ^ 2 := by
    rw [← hv_apply_sq]
    have hle := h v.ofLp
    rw [hv_norm, mul_one] at hle
    exact pow_le_pow_left₀ hγ hle 2
  exact (sq_le_sq₀ hγ (sigmaMin_nonneg J)).mp h1

/-- If `0 < γ ≤ sigmaMin J`, then `Jᵀ.mulVec` is injective. -/
theorem injective_transpose_mulVec_of_sigmaMin_ge {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ} (hγ : 0 < γ) (hσ : γ ≤ sigmaMin J) : Function.Injective Jᵀ.mulVec :=
  injective_transpose_mulVec_of_coercive hγ (gamma_mul_l2Norm_le_transpose_of_sigmaMin_ge hγ hσ)

/-- If `0 < γ ≤ sigmaMin J`, then `J * Jᵀ` is positive definite. -/
theorem posDef_mul_transpose_of_sigmaMin_ge {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ} (hγ : 0 < γ) (hσ : γ ≤ sigmaMin J) : (J * Jᵀ).PosDef :=
  Optimization.posDef_mul_transpose_of_injective (injective_transpose_mulVec_of_sigmaMin_ge hγ hσ)

/-- If `0 < γ ≤ sigmaMin J`, then `J * Jᵀ` is invertible (`IsUnit`). -/
theorem isUnit_mul_transpose_of_sigmaMin_ge {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ} (hγ : 0 < γ) (hσ : γ ≤ sigmaMin J) : IsUnit (J * Jᵀ) :=
  (posDef_mul_transpose_of_sigmaMin_ge hγ hσ).isUnit

end SingularValues

/-! ### 3. Null-Space Projector, Right Inverse, and Stewart Perturbation Bounds -/

section ProjectionAndPerturbation

/-- Orthogonal projector $P = I - J^\top (J J^\top)^{-1} J$ onto $\ker(J)$. -/
noncomputable def tangentialProj {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - Jᵀ * (J * Jᵀ)⁻¹ * J

/-- Minimum-norm right inverse $J^\top (J J^\top)^{-1}$ of a full-row-rank matrix $J$. -/
noncomputable def rightInverse {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Jᵀ * (J * Jᵀ)⁻¹

theorem tangentialProj_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    tangentialProj J = 1 - Jᵀ * (J * Jᵀ)⁻¹ * J := rfl
theorem rightInverse_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    rightInverse J = Jᵀ * (J * Jᵀ)⁻¹ := rfl

@[simp, grind =] theorem tangentialProj_zero {m n : ℕ} :
    tangentialProj (0 : Matrix (Fin m) (Fin n) ℝ) = 1 := by simp [tangentialProj_def]
@[simp, grind =] theorem tangentialProj_neg {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    tangentialProj (-J) = tangentialProj J := by simp [tangentialProj_def]
@[simp, grind =] theorem tangentialProj_zero_rows {n : ℕ} (J : Matrix (Fin 0) (Fin n) ℝ) :
    tangentialProj J = 1 := by
  rw [tangentialProj_def]
  have h0 : Jᵀ * (J * Jᵀ)⁻¹ * J = 0 := by ext i j; simp [Matrix.mul_apply]
  rw [h0, sub_zero]
@[simp, grind =] theorem rightInverse_zero {m n : ℕ} :
    rightInverse (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [rightInverse_def]
@[simp, grind =] theorem rightInverse_neg {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    rightInverse (-J) = -rightInverse J := by simp [rightInverse_def]

/-- Right-inverse identity `J * rightInverse J = 1` when `Jᵀ.mulVec` is injective. -/
theorem mul_rightInverse_eq_one {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : Function.Injective Jᵀ.mulVec) : J * rightInverse J = 1 := by
  rw [rightInverse_def]; exact Optimization.mul_rightInverse_eq_one hJ

/-- Identification of `tangentialProj J` with `Optimization.kerProjector J`. -/
theorem tangentialProj_eq_kerProjector {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : Function.Injective Jᵀ.mulVec) : tangentialProj J = Optimization.kerProjector J := by
  rw [tangentialProj_def]
  exact (Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul hJ).symm

/-- Symmetry of `tangentialProj J` when `Jᵀ.mulVec` is injective. -/
theorem tangentialProj_isSymm {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : Function.Injective Jᵀ.mulVec) : (tangentialProj J)ᵀ = tangentialProj J := by
  rw [tangentialProj_eq_kerProjector hJ]
  exact (Matrix.isHermitian_iff_isSymm.mp (Optimization.isHermitian_kerProjector J)).eq

/-- Idempotency of `tangentialProj J` when `Jᵀ.mulVec` is injective. -/
theorem tangentialProj_mul_self {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : Function.Injective Jᵀ.mulVec) :
    tangentialProj J * tangentialProj J = tangentialProj J := by
  rw [tangentialProj_eq_kerProjector hJ]; exact Optimization.kerProjector_mul_self J

/-- Annihilation `J * tangentialProj J = 0` when `Jᵀ.mulVec` is injective. -/
theorem mul_tangentialProj_eq_zero {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : Function.Injective Jᵀ.mulVec) : J * tangentialProj J = 0 := by
  rw [tangentialProj_eq_kerProjector hJ]; exact Optimization.mul_kerProjector J

/-- Annihilation `tangentialProj J * Jᵀ = 0` when `Jᵀ.mulVec` is injective. -/
theorem tangentialProj_mul_transpose_eq_zero {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : Function.Injective Jᵀ.mulVec) : tangentialProj J * Jᵀ = 0 := by
  rw [tangentialProj_eq_kerProjector hJ]; exact Optimization.kerProjector_mul_transpose J

/-- Euclidean operator-norm contractivity `‖tangentialProj J‖ ≤ 1`. -/
theorem l2_opNorm_tangentialProj_le_one {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : Function.Injective Jᵀ.mulVec) : ‖tangentialProj J‖ ≤ 1 := by
  rw [tangentialProj_eq_kerProjector hJ]; exact Optimization.l2_opNorm_kerProjector_le_one J

/-- Euclidean vector-norm contractivity `l2Norm (tangentialProj J *ᵥ g) ≤ l2Norm g`. -/
theorem l2Norm_tangentialProj_mulVec_le {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : Function.Injective Jᵀ.mulVec) (g : Fin n → ℝ) :
    l2Norm (tangentialProj J *ᵥ g) ≤ l2Norm g :=
  (l2Norm_mulVec_le_l2_opNorm _ g).trans
    ((mul_le_mul_of_nonneg_right (l2_opNorm_tangentialProj_le_one hJ) (l2Norm_nonneg g)).trans_eq
      (one_mul _))

/-- Quadratic-form identity `g ⬝ᵥ (tangentialProj J *ᵥ g) = l2Norm (tangentialProj J *ᵥ g) ^ 2`. -/
theorem dotProduct_tangentialProj_eq_l2Norm_sq {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hJ : Function.Injective Jᵀ.mulVec) (g : Fin n → ℝ) :
    g ⬝ᵥ (tangentialProj J *ᵥ g) = l2Norm (tangentialProj J *ᵥ g) ^ 2 := by
  calc g ⬝ᵥ (tangentialProj J *ᵥ g)
      = g ⬝ᵥ ((tangentialProj J * tangentialProj J) *ᵥ g) := by
          rw [tangentialProj_mul_self hJ]
    _ = g ⬝ᵥ ((tangentialProj J)ᵀ *ᵥ (tangentialProj J *ᵥ g)) := by
          rw [← Matrix.mulVec_mulVec, tangentialProj_isSymm hJ]
    _ = (tangentialProj J *ᵥ g) ⬝ᵥ (tangentialProj J *ᵥ g) := by
          rw [dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = l2Norm (tangentialProj J *ᵥ g) ^ 2 := (l2Norm_sq_eq_dotProduct _).symm

/-- **Perturbed transpose coercivity**: `(γ - ε_J) * l2Norm u ≤ l2Norm (Jtildeᵀ *ᵥ u)`. -/
theorem perturbed_l2Norm_transpose_ge {m n : ℕ} {J Jtilde : Matrix (Fin m) (Fin n) ℝ}
    {γ ε_J : ℝ} (hγ : 0 < γ) (hσ : γ ≤ sigmaMin J) (hJ : opNorm12 (Jtilde - J) ≤ ε_J)
    (u : Fin m → ℝ) : (γ - ε_J) * l2Norm u ≤ l2Norm (Jtildeᵀ *ᵥ u) := by
  have hexact : γ * l2Norm u ≤ l2Norm (Jᵀ *ᵥ u) :=
    gamma_mul_l2Norm_le_transpose_of_sigmaMin_ge hγ hσ u
  have hsplit : Jᵀ *ᵥ u = Jtildeᵀ *ᵥ u - (Jtilde - J)ᵀ *ᵥ u := by
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, sub_sub_cancel]
  have hpert_op : ‖(Jtilde - J)ᵀ‖ ≤ ε_J := by
    have htr : ‖(Jtilde - J)ᵀ‖ = ‖Jtilde - J‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose (Jtilde - J)
    rw [htr]
    exact (l2_opNorm_le_opNorm12 (Jtilde - J)).trans hJ
  have hpert : l2Norm ((Jtilde - J)ᵀ *ᵥ u) ≤ ε_J * l2Norm u :=
    (l2Norm_mulVec_le_l2_opNorm (Jtilde - J)ᵀ u).trans
      (mul_le_mul_of_nonneg_right hpert_op (l2Norm_nonneg u))
  have htri : l2Norm (Jᵀ *ᵥ u) ≤ l2Norm (Jtildeᵀ *ᵥ u) + l2Norm ((Jtilde - J)ᵀ *ᵥ u) := by
    rw [hsplit]; exact l2Norm_sub_le _ _
  linarith

/-- **Perturbed smallest singular value bound**: for `0 < m`, `γ - ε_J ≤ sigmaMin Jtilde`. -/
theorem sigmaMin_perturbed_ge {m n : ℕ} {J Jtilde : Matrix (Fin m) (Fin n) ℝ}
    {γ ε_J : ℝ} (hm : 0 < m) (hγ : 0 < γ) (hεJ_lt : ε_J < γ) (hσ : γ ≤ sigmaMin J)
    (hJ : opNorm12 (Jtilde - J) ≤ ε_J) : γ - ε_J ≤ sigmaMin Jtilde :=
  sigmaMin_ge_of_forall_l2Norm_transpose_ge hm (sub_pos.mpr hεJ_lt).le
    (perturbed_l2Norm_transpose_ge hγ hσ hJ)

/-- **Perturbed full-row-rank injectivity**: `Jtildeᵀ.mulVec` is injective when `ε_J < γ`. -/
theorem injective_perturbed_transpose_mulVec {m n : ℕ} {J Jtilde : Matrix (Fin m) (Fin n) ℝ}
    {γ ε_J : ℝ} (hγ : 0 < γ) (hεJ_lt : ε_J < γ) (hσ : γ ≤ sigmaMin J)
    (hJ : opNorm12 (Jtilde - J) ≤ ε_J) : Function.Injective Jtildeᵀ.mulVec :=
  injective_transpose_mulVec_of_coercive (sub_pos.mpr hεJ_lt)
    (perturbed_l2Norm_transpose_ge hγ hσ hJ)

/-- **Perturbed Gram invertibility**: `IsUnit (Jtilde * Jtildeᵀ)` when `ε_J < γ`. -/
theorem isUnit_perturbed_mul_transpose {m n : ℕ} {J Jtilde : Matrix (Fin m) (Fin n) ℝ}
    {γ ε_J : ℝ} (hγ : 0 < γ) (hεJ_lt : ε_J < γ) (hσ : γ ≤ sigmaMin J)
    (hJ : opNorm12 (Jtilde - J) ≤ ε_J) : IsUnit (Jtilde * Jtildeᵀ) :=
  Optimization.isUnit_mul_transpose_of_injective
    (injective_perturbed_transpose_mulVec hγ hεJ_lt hσ hJ)

/-- **Perturbed right-inverse $\ell_2$ vector bound**:
`l2Norm (rightInverse Jtilde *ᵥ c) ≤ (1 / (γ - ε_J)) * l2Norm c`. -/
theorem l2Norm_rightInverse_mulVec_perturbed_le {m n : ℕ} {J Jtilde : Matrix (Fin m) (Fin n) ℝ}
    {γ ε_J : ℝ} (hγ : 0 < γ) (hεJ_lt : ε_J < γ) (hσ : γ ≤ sigmaMin J)
    (hJ : opNorm12 (Jtilde - J) ≤ ε_J) (c : Fin m → ℝ) :
    l2Norm (rightInverse Jtilde *ᵥ c) ≤ (1 / (γ - ε_J)) * l2Norm c := by
  have hinj := injective_perturbed_transpose_mulVec hγ hεJ_lt hσ hJ
  have hpos : 0 < γ - ε_J := sub_pos.mpr hεJ_lt
  let y : Fin m → ℝ := (Jtilde * Jtildeᵀ)⁻¹ *ᵥ c
  let v : Fin n → ℝ := rightInverse Jtilde *ᵥ c
  have hv_eq : v = Jtildeᵀ *ᵥ y := by dsimp only [v, y]; rw [rightInverse_def, Matrix.mulVec_mulVec]
  have hJv : Jtilde *ᵥ v = c := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, mul_rightInverse_eq_one hinj, Matrix.one_mulVec]
  have hv_sq : l2Norm v ^ 2 = y ⬝ᵥ c := by
    calc l2Norm v ^ 2 = v ⬝ᵥ v := l2Norm_sq_eq_dotProduct v
      _ = v ⬝ᵥ (Jtildeᵀ *ᵥ y) := by rw [hv_eq]
      _ = (v ᵥ* Jtildeᵀ) ⬝ᵥ y := dotProduct_mulVec _ _ _
      _ = (Jtilde *ᵥ v) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
      _ = y ⬝ᵥ c := by rw [hJv, dotProduct_comm]
  have hcs : y ⬝ᵥ c ≤ l2Norm y * l2Norm c :=
    (le_abs_self _).trans (abs_dotProduct_le_l2Norm_mul_l2Norm y c)
  have hy_le : (γ - ε_J) * l2Norm y ≤ l2Norm v := by
    rw [hv_eq]; exact perturbed_l2Norm_transpose_ge hγ hσ hJ y
  have hprod : l2Norm v * ((γ - ε_J) * l2Norm v) ≤ l2Norm v * l2Norm c := by
    calc l2Norm v * ((γ - ε_J) * l2Norm v) = (γ - ε_J) * l2Norm v ^ 2 := by ring
      _ = (γ - ε_J) * (y ⬝ᵥ c) := by rw [hv_sq]
      _ ≤ (γ - ε_J) * (l2Norm y * l2Norm c) := mul_le_mul_of_nonneg_left hcs hpos.le
      _ = ((γ - ε_J) * l2Norm y) * l2Norm c := by ring
      _ ≤ l2Norm v * l2Norm c := mul_le_mul_of_nonneg_right hy_le (l2Norm_nonneg c)
  rcases (l2Norm_nonneg v).eq_or_lt with hv0 | hvpos
  · rw [← hv0]; exact mul_nonneg (one_div_nonneg.mpr hpos.le) (l2Norm_nonneg c)
  · have hlin := le_of_mul_le_mul_left hprod hvpos
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
    linarith

/-- **Perturbed right-inverse operator-norm bound**:
`‖rightInverse Jtilde‖ ≤ 1 / (γ - ε_J)`. -/
theorem l2_opNorm_rightInverse_perturbed_le {m n : ℕ} {J Jtilde : Matrix (Fin m) (Fin n) ℝ}
    {γ ε_J : ℝ} (hγ : 0 < γ) (hεJ_lt : ε_J < γ) (hσ : γ ≤ sigmaMin J)
    (hJ : opNorm12 (Jtilde - J) ≤ ε_J) :
    ‖rightInverse Jtilde‖ ≤ 1 / (γ - ε_J) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (one_div_nonneg.mpr (sub_pos.mpr hεJ_lt).le)
    fun c ↦ ?_
  change l2Norm (rightInverse Jtilde *ᵥ c.ofLp) ≤ (1 / (γ - ε_J)) * l2Norm c.ofLp
  exact l2Norm_rightInverse_mulVec_perturbed_le hγ hεJ_lt hσ hJ c.ofLp

/-- **Perturbed right-inverse $\ell_1$-to-$\ell_2$ bound**:
`l2Norm (rightInverse Jtilde *ᵥ c) ≤ (1 / (γ - ε_J)) * l1Norm c`. -/
theorem l2Norm_rightInverse_mulVec_perturbed_le_l1 {m n : ℕ} {J Jtilde : Matrix (Fin m) (Fin n) ℝ}
    {γ ε_J : ℝ} (hγ : 0 < γ) (hεJ_lt : ε_J < γ) (hσ : γ ≤ sigmaMin J)
    (hJ : opNorm12 (Jtilde - J) ≤ ε_J) (c : Fin m → ℝ) :
    l2Norm (rightInverse Jtilde *ᵥ c) ≤ (1 / (γ - ε_J)) * l1Norm c :=
  (l2Norm_rightInverse_mulVec_perturbed_le hγ hεJ_lt hσ hJ c).trans
    (mul_le_mul_of_nonneg_left (l2Norm_le_l1Norm c) (one_div_nonneg.mpr (sub_pos.mpr hεJ_lt).le))

private lemma surjective_toEuclideanLin_of_injective_transpose {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective Aᵀ.mulVec) :
    Function.Surjective A.toEuclideanLin := by
  have hs := (Optimization.injective_transpose_mulVec_iff_surjective_mulVec A).mp hA
  intro y; obtain ⟨x, hx⟩ := hs y.ofLp; exact ⟨WithLp.toLp 2 x, WithLp.ofLp_injective 2 hx⟩

/-- **Stewart (1977) projection perturbation bound**:
`‖tangentialProj Jtilde - tangentialProj J‖ ≤ ε_J / γ`. -/
theorem l2_opNorm_tangentialProj_sub_le {m n : ℕ} {J Jtilde : Matrix (Fin m) (Fin n) ℝ}
    {γ ε_J : ℝ} (hγ : 0 < γ) (hεJ : 0 ≤ ε_J) (hεJ_lt : ε_J < γ) (hσ : γ ≤ sigmaMin J)
    (hJ : opNorm12 (Jtilde - J) ≤ ε_J) :
    ‖tangentialProj Jtilde - tangentialProj J‖ ≤ ε_J / γ := by
  have hinj : Function.Injective Jᵀ.mulVec := injective_transpose_mulVec_of_sigmaMin_ge hγ hσ
  have hinj' : Function.Injective Jtildeᵀ.mulVec :=
    injective_perturbed_transpose_mulVec hγ hεJ_lt hσ hJ
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker J.toEuclideanLin
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker Jtilde.toEuclideanLin
  have hfinrank : Module.finrank ℝ V = Module.finrank ℝ U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker J.toEuclideanLin
    have h2 := LinearMap.finrank_range_add_finrank_ker Jtilde.toEuclideanLin
    rw [LinearMap.range_eq_top.mpr (surjective_toEuclideanLin_of_injective_transpose hinj),
      finrank_top] at h1
    rw [LinearMap.range_eq_top.mpr (surjective_toEuclideanLin_of_injective_transpose hinj'),
      finrank_top] at h2
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + Module.finrank ℝ U =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at h1
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + Module.finrank ℝ V =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at h2
    omega
  have hnorm_gap : ‖tangentialProj Jtilde - tangentialProj J‖ = Submodule.projectionGap V U := by
    rw [tangentialProj_eq_kerProjector hinj', tangentialProj_eq_kerProjector hinj,
      Matrix.l2_opNorm_def, Submodule.projectionGap_def]
    refine congrArg norm (ContinuousLinearMap.ext fun x ↦ ?_)
    change ((Optimization.kerProjector Jtilde - Optimization.kerProjector J).toEuclideanLin) x =
      (V.starProjection - U.starProjection) x
    rw [map_sub, LinearMap.sub_apply, Optimization.toEuclideanLin_kerProjector_apply,
      Optimization.toEuclideanLin_kerProjector_apply]
    rfl
  rw [hnorm_gap, Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq V U hfinrank,
    Submodule.directedProjectionGap_le_iff V U (div_nonneg hεJ hγ.le)]
  intro v hv
  have hJv_zero : Jtilde *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hv)
  have hU_orth : (Uᗮ.starProjection v).ofLp = rightInverse J *ᵥ ((J - Jtilde) *ᵥ v.ofLp) := by
    rw [Submodule.starProjection_orthogonal_val, WithLp.ofLp_sub]
    have hPv : (U.starProjection v).ofLp = tangentialProj J *ᵥ v.ofLp := by
      rw [← Optimization.toEuclideanLin_kerProjector_apply, ← tangentialProj_eq_kerProjector hinj]
      rfl
    rw [hPv, tangentialProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel,
      ← rightInverse_def, Matrix.sub_mulVec, hJv_zero, sub_zero, Matrix.mulVec_mulVec]
  have hright := l2Norm_rightInverse_mulVec_perturbed_le (J := J) (Jtilde := J) (ε_J := 0)
    hγ hγ (by simpa using hσ) (by simp) ((J - Jtilde) *ᵥ v.ofLp)
  have hdiff_norm : l2Norm ((J - Jtilde) *ᵥ v.ofLp) ≤ ε_J * ‖v‖ := by
    have hop : opNorm12 (J - Jtilde) ≤ ε_J := by
      simpa only [← neg_sub Jtilde J, opNorm12_neg] using hJ
    exact (l2Norm_mulVec_le_opNorm12 (J - Jtilde) v.ofLp).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg v))
  calc ‖Uᗮ.starProjection v‖
      = l2Norm (rightInverse J *ᵥ ((J - Jtilde) *ᵥ v.ofLp)) := by
          rw [l2Norm_def, ← hU_orth, WithLp.toLp_ofLp]
    _ ≤ (1 / (γ - 0)) * l2Norm ((J - Jtilde) *ᵥ v.ofLp) := hright
    _ = (1 / γ) * l2Norm ((J - Jtilde) *ᵥ v.ofLp) := by rw [sub_zero]
    _ ≤ (1 / γ) * (ε_J * ‖v‖) := mul_le_mul_of_nonneg_left hdiff_norm (one_div_nonneg.mpr hγ.le)
    _ = (ε_J / γ) * ‖v‖ := by ring

end ProjectionAndPerturbation

/-! ### 4. SQP Subproblem, KKT Optimality, and Tangential Lower Bound -/

section SQPSubproblem

/-- Least-squares Lagrange multiplier estimate $(\tilde J \tilde J^\top)^{-1} \tilde J \tilde g$. -/
noncomputable def leastSquaresMultiplier {m n : ℕ} (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (gtilde : Fin n → ℝ) : Fin m → ℝ :=
  (Jtilde * Jtildeᵀ)⁻¹ *ᵥ (Jtilde *ᵥ gtilde)

/-- Normal step $-\tilde J^\top (\tilde J \tilde J^\top)^{-1} \tilde c$. -/
noncomputable def normalStep {m n : ℕ} (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (ctilde : Fin m → ℝ) : Fin n → ℝ :=
  -(rightInverse Jtilde *ᵥ ctilde)

/-- Tangential (projected-gradient) step $-\beta^{-1} \tilde P \tilde g$. -/
noncomputable def tangentialStep {m n : ℕ} (β : ℝ) (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (gtilde : Fin n → ℝ) : Fin n → ℝ :=
  -(1 / β) • (tangentialProj Jtilde *ᵥ gtilde)

/-- Full SQP step $d = v + u$ decomposing into normal and tangential components. -/
noncomputable def sqpStep {m n : ℕ} (β : ℝ) (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (gtilde : Fin n → ℝ) (ctilde : Fin m → ℝ) : Fin n → ℝ :=
  normalStep Jtilde ctilde + tangentialStep β Jtilde gtilde

theorem leastSquaresMultiplier_def {m n : ℕ} (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (gtilde : Fin n → ℝ) :
    leastSquaresMultiplier Jtilde gtilde = (Jtilde * Jtildeᵀ)⁻¹ *ᵥ (Jtilde *ᵥ gtilde) := rfl
theorem normalStep_def {m n : ℕ} (Jtilde : Matrix (Fin m) (Fin n) ℝ) (ctilde : Fin m → ℝ) :
    normalStep Jtilde ctilde = -(rightInverse Jtilde *ᵥ ctilde) := rfl
theorem tangentialStep_def {m n : ℕ} (β : ℝ) (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (gtilde : Fin n → ℝ) :
    tangentialStep β Jtilde gtilde = -(1 / β) • (tangentialProj Jtilde *ᵥ gtilde) := rfl
theorem sqpStep_def {m n : ℕ} (β : ℝ) (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (gtilde : Fin n → ℝ) (ctilde : Fin m → ℝ) :
    sqpStep β Jtilde gtilde ctilde =
      normalStep Jtilde ctilde + tangentialStep β Jtilde gtilde := rfl

@[simp, grind =] theorem leastSquaresMultiplier_zero {m n : ℕ} (Jtilde : Matrix (Fin m) (Fin n) ℝ) :
    leastSquaresMultiplier Jtilde 0 = 0 := by simp [leastSquaresMultiplier_def]
@[simp, grind =] theorem leastSquaresMultiplier_neg {m n : ℕ} (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (gtilde : Fin n → ℝ) :
    leastSquaresMultiplier Jtilde (-gtilde) = -leastSquaresMultiplier Jtilde gtilde := by
  simp [leastSquaresMultiplier_def, Matrix.mulVec_neg]
@[simp, grind =] theorem leastSquaresMultiplier_smul {m n : ℕ} (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (gtilde : Fin n → ℝ) :
    leastSquaresMultiplier Jtilde (c • gtilde) = c • leastSquaresMultiplier Jtilde gtilde := by
  simp [leastSquaresMultiplier_def, Matrix.mulVec_smul]

@[simp, grind =] theorem normalStep_zero {m n : ℕ} (Jtilde : Matrix (Fin m) (Fin n) ℝ) :
    normalStep Jtilde 0 = 0 := by simp [normalStep_def]
@[simp, grind =] theorem normalStep_neg {m n : ℕ} (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (ctilde : Fin m → ℝ) : normalStep Jtilde (-ctilde) = -normalStep Jtilde ctilde := by
  simp [normalStep_def, Matrix.mulVec_neg]
@[simp, grind =] theorem normalStep_smul {m n : ℕ} (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (a : ℝ) (ctilde : Fin m → ℝ) : normalStep Jtilde (a • ctilde) = a • normalStep Jtilde ctilde :=
  by simp [normalStep_def, Matrix.mulVec_smul]

@[simp, grind =] theorem tangentialStep_zero_grad {m n : ℕ} (β : ℝ)
    (Jtilde : Matrix (Fin m) (Fin n) ℝ) : tangentialStep β Jtilde 0 = 0 := by
  simp [tangentialStep_def]
@[simp, grind =] theorem tangentialStep_zero_beta {m n : ℕ} (Jtilde : Matrix (Fin m) (Fin n) ℝ)
    (gtilde : Fin n → ℝ) : tangentialStep 0 Jtilde gtilde = 0 := by simp [tangentialStep_def]
@[simp, grind =] theorem tangentialStep_neg_grad {m n : ℕ} (β : ℝ)
    (Jtilde : Matrix (Fin m) (Fin n) ℝ) (gtilde : Fin n → ℝ) :
    tangentialStep β Jtilde (-gtilde) = -tangentialStep β Jtilde gtilde := by
  simp [tangentialStep_def, Matrix.mulVec_neg]
@[simp, grind =] theorem sqpStep_zero {m n : ℕ} (β : ℝ) (Jtilde : Matrix (Fin m) (Fin n) ℝ) :
    sqpStep β Jtilde 0 0 = 0 := by simp [sqpStep_def]

/-- **Orthogonality of step decomposition**: `normalStep` and `tangentialStep` are orthogonal
whenever `Jtildeᵀ.mulVec` is injective. -/
theorem normalStep_dotProduct_tangentialStep {m n : ℕ} {β : ℝ}
    {Jtilde : Matrix (Fin m) (Fin n) ℝ} (hJ : Function.Injective Jtildeᵀ.mulVec)
    (gtilde : Fin n → ℝ) (ctilde : Fin m → ℝ) :
    normalStep Jtilde ctilde ⬝ᵥ tangentialStep β Jtilde gtilde = 0 := by
  rw [normalStep_def, tangentialStep_def, rightInverse_def, ← Matrix.mulVec_mulVec,
    neg_dotProduct, dotProduct_smul, dotProduct_comm _ (tangentialProj Jtilde *ᵥ gtilde),
    dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    mul_tangentialProj_eq_zero hJ, Matrix.zero_mulVec, zero_dotProduct, smul_zero, neg_zero]

/-- **Pythagorean decomposition of SQP step norm**:
`l2Norm (sqpStep β Jtilde gtilde ctilde) ^ 2` equals the sum of squared norms of the
normal and tangential components. -/
theorem l2Norm_sqpStep_sq {m n : ℕ} {β : ℝ} {Jtilde : Matrix (Fin m) (Fin n) ℝ}
    (hJ : Function.Injective Jtildeᵀ.mulVec) (gtilde : Fin n → ℝ) (ctilde : Fin m → ℝ) :
    l2Norm (sqpStep β Jtilde gtilde ctilde) ^ 2 =
      l2Norm (normalStep Jtilde ctilde) ^ 2 + l2Norm (tangentialStep β Jtilde gtilde) ^ 2 := by
  rw [sqpStep_def, l2Norm_sq_eq_dotProduct, l2Norm_sq_eq_dotProduct, l2Norm_sq_eq_dotProduct,
    dotProduct_add, add_dotProduct, add_dotProduct,
    normalStep_dotProduct_tangentialStep hJ gtilde ctilde,
    dotProduct_comm (tangentialStep β Jtilde gtilde) (normalStep Jtilde ctilde),
    normalStep_dotProduct_tangentialStep hJ gtilde ctilde]
  ring

/-- **Linearized feasibility of the SQP step**:
`ctilde + Jtilde *ᵥ sqpStep β Jtilde gtilde ctilde = 0`. -/
theorem mulVec_sqpStep_add_eq_zero {m n : ℕ} {β : ℝ} {Jtilde : Matrix (Fin m) (Fin n) ℝ}
    (hJ : Function.Injective Jtildeᵀ.mulVec) (gtilde : Fin n → ℝ) (ctilde : Fin m → ℝ) :
    ctilde + Jtilde *ᵥ sqpStep β Jtilde gtilde ctilde = 0 := by
  rw [sqpStep_def, Matrix.mulVec_add, normalStep_def, tangentialStep_def, Matrix.mulVec_neg,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_rightInverse_eq_one hJ, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, mul_tangentialProj_eq_zero hJ, Matrix.zero_mulVec, smul_zero,
    add_zero, add_neg_cancel]

/-- **First-order KKT condition for the SQP quadratic subproblem**: when `β ≠ 0` and
`Jtildeᵀ.mulVec` is injective, `sqpStep β Jtilde gtilde ctilde` satisfies the KKT system. -/
theorem sqpStep_satisfies_kkt {m n : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {Jtilde : Matrix (Fin m) (Fin n) ℝ} (hJ : Function.Injective Jtildeᵀ.mulVec)
    (gtilde : Fin n → ℝ) (ctilde : Fin m → ℝ) :
    ∃ y : Fin m → ℝ,
      β • sqpStep β Jtilde gtilde ctilde + Jtildeᵀ *ᵥ y = -gtilde ∧
        ctilde + Jtilde *ᵥ sqpStep β Jtilde gtilde ctilde = 0 := by
  refine ⟨β • ((Jtilde * Jtildeᵀ)⁻¹ *ᵥ ctilde) - leastSquaresMultiplier Jtilde gtilde, ?_,
    mulVec_sqpStep_add_eq_zero hJ gtilde ctilde⟩
  have h1 : β • sqpStep β Jtilde gtilde ctilde =
      -(β • (rightInverse Jtilde *ᵥ ctilde)) - tangentialProj Jtilde *ᵥ gtilde := by
    rw [sqpStep_def, normalStep_def, tangentialStep_def, smul_add, smul_neg, smul_smul,
      mul_neg, one_div, mul_inv_cancel₀ hβ, neg_one_smul, sub_eq_add_neg]
  have h2 : Jtildeᵀ *ᵥ (β • ((Jtilde * Jtildeᵀ)⁻¹ *ᵥ ctilde) -
      leastSquaresMultiplier Jtilde gtilde) =
      β • (rightInverse Jtilde *ᵥ ctilde) -
        (Jtildeᵀ * (Jtilde * Jtildeᵀ)⁻¹ * Jtilde) *ᵥ gtilde := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, rightInverse_def, leastSquaresMultiplier_def,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hproj : tangentialProj Jtilde *ᵥ gtilde +
      (Jtildeᵀ * (Jtilde * Jtildeᵀ)⁻¹ * Jtilde) *ᵥ gtilde = gtilde := by
    rw [← Matrix.add_mulVec, tangentialProj_def, sub_add_cancel, Matrix.one_mulVec]
  rw [h1, h2]
  have hres : -(β • (rightInverse Jtilde *ᵥ ctilde)) - tangentialProj Jtilde *ᵥ gtilde +
      (β • (rightInverse Jtilde *ᵥ ctilde) -
        (Jtildeᵀ * (Jtilde * Jtildeᵀ)⁻¹ * Jtilde) *ᵥ gtilde) =
      -(tangentialProj Jtilde *ᵥ gtilde +
        (Jtildeᵀ * (Jtilde * Jtildeᵀ)⁻¹ * Jtilde) *ᵥ gtilde) := by abel
  rw [hres, hproj]

/-- **Unique global optimality for the SQP quadratic subproblem**: for `0 < β` and injective
`Jtildeᵀ.mulVec`, `sqpStep β Jtilde gtilde ctilde` is the unique minimizer of
`d ↦ (1 / 2) * β * (d ⬝ᵥ d) + gtilde ⬝ᵥ d` over `{d | ctilde + Jtilde *ᵥ d = 0}`. -/
theorem sqpStep_isUnique_qpMinimizer {m n : ℕ} {β : ℝ} (hβ : 0 < β)
    {Jtilde : Matrix (Fin m) (Fin n) ℝ} (hJ : Function.Injective Jtildeᵀ.mulVec)
    (gtilde : Fin n → ℝ) (ctilde : Fin m → ℝ) :
    ctilde + Jtilde *ᵥ sqpStep β Jtilde gtilde ctilde = 0 ∧
      IsMinOn (fun d : Fin n → ℝ ↦ (1 / 2 : ℝ) * β * (d ⬝ᵥ d) + gtilde ⬝ᵥ d)
        {d | ctilde + Jtilde *ᵥ d = 0} (sqpStep β Jtilde gtilde ctilde) ∧
      ∀ d : Fin n → ℝ, ctilde + Jtilde *ᵥ d = 0 →
        (1 / 2 : ℝ) * β * (d ⬝ᵥ d) + gtilde ⬝ᵥ d ≤
          (1 / 2 : ℝ) * β * (sqpStep β Jtilde gtilde ctilde ⬝ᵥ sqpStep β Jtilde gtilde ctilde) +
            gtilde ⬝ᵥ sqpStep β Jtilde gtilde ctilde →
        d = sqpStep β Jtilde gtilde ctilde := by
  obtain ⟨y, hkkt, hfeas⟩ := sqpStep_satisfies_kkt hβ.ne' hJ gtilde ctilde
  let dStar := sqpStep β Jtilde gtilde ctilde
  have hdiff_id : ∀ d : Fin n → ℝ, ctilde + Jtilde *ᵥ d = 0 →
      ((1 / 2 : ℝ) * β * (d ⬝ᵥ d) + gtilde ⬝ᵥ d) -
        ((1 / 2 : ℝ) * β * (dStar ⬝ᵥ dStar) + gtilde ⬝ᵥ dStar) =
        (1 / 2 : ℝ) * β * ((d - dStar) ⬝ᵥ (d - dStar)) := by
    intro d hd
    let δ : Fin n → ℝ := d - dStar
    have hJδ : Jtilde *ᵥ δ = 0 := by
      dsimp only [δ]
      rw [Matrix.mulVec_sub, eq_neg_of_add_eq_zero_right hd, eq_neg_of_add_eq_zero_right hfeas,
        sub_self]
    have hstat : (β • dStar + gtilde) ⬝ᵥ δ = 0 := by
      have h1 : β • dStar + gtilde = -(Jtildeᵀ *ᵥ y) := by
        calc β • dStar + gtilde = (β • dStar + Jtildeᵀ *ᵥ y) + gtilde - Jtildeᵀ *ᵥ y := by abel
          _ = -gtilde + gtilde - Jtildeᵀ *ᵥ y := by rw [hkkt]
          _ = -(Jtildeᵀ *ᵥ y) := by abel
      rw [h1, neg_dotProduct, dotProduct_comm _ δ, dotProduct_mulVec, Matrix.vecMul_transpose,
        hJδ, zero_dotProduct, neg_zero]
    have hquad : d ⬝ᵥ d - dStar ⬝ᵥ dStar = (2 : ℝ) * (dStar ⬝ᵥ δ) + δ ⬝ᵥ δ := by
      have hd_split : d = dStar + δ := by dsimp only [δ]; abel
      rw [hd_split, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm δ dStar]
      ring
    have hgrad : gtilde ⬝ᵥ d - gtilde ⬝ᵥ dStar = gtilde ⬝ᵥ δ := by rw [← dotProduct_sub]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at hstat
    calc ((1 / 2 : ℝ) * β * (d ⬝ᵥ d) + gtilde ⬝ᵥ d) -
          ((1 / 2 : ℝ) * β * (dStar ⬝ᵥ dStar) + gtilde ⬝ᵥ dStar)
        = (1 / 2 : ℝ) * β * (d ⬝ᵥ d - dStar ⬝ᵥ dStar) + (gtilde ⬝ᵥ d - gtilde ⬝ᵥ dStar) := by
          ring
      _ = (β * (dStar ⬝ᵥ δ) + gtilde ⬝ᵥ δ) + (1 / 2 : ℝ) * β * (δ ⬝ᵥ δ) := by
          rw [hquad, hgrad]; ring
      _ = (1 / 2 : ℝ) * β * (δ ⬝ᵥ δ) := by rw [hstat, zero_add]
  refine ⟨hfeas, fun d hd ↦ ?_, fun d hd hle ↦ ?_⟩
  · have hsub : 0 ≤ ((1 / 2 : ℝ) * β * (d ⬝ᵥ d) + gtilde ⬝ᵥ d) -
        ((1 / 2 : ℝ) * β * (dStar ⬝ᵥ dStar) + gtilde ⬝ᵥ dStar) := by
      rw [hdiff_id d hd, ← l2Norm_sq_eq_dotProduct (d - dStar)]; positivity
    exact sub_nonneg.mp hsub
  · have hdiff := hdiff_id d hd
    rw [← l2Norm_sq_eq_dotProduct (d - dStar)] at hdiff
    have hle0 : (1 / 2 : ℝ) * β * l2Norm (d - dStar) ^ 2 ≤ 0 := by
      rw [← hdiff]
      exact sub_nonpos.mpr hle
    have hsq0 : l2Norm (d - dStar) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle0 (by positivity)
    have h0 : l2Norm (d - dStar) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact sub_eq_zero.mp ((l2Norm_eq_zero_iff (d - dStar)).mp h0)

/-- **Key tangential lower bound**: relates `l2Norm (tangentialProj J *ᵥ g)` to
`l2Norm (tangentialProj Jtilde *ᵥ gtilde)` and the multiplier bound `M`. -/
theorem l2Norm_tangentialProj_le_perturbed_add {m n : ℕ}
    {J Jtilde : Matrix (Fin m) (Fin n) ℝ} {g gtilde : Fin n → ℝ} {γ ε_J ε_g M : ℝ}
    (hγ : 0 < γ) (hεJ : 0 ≤ ε_J) (hσ : γ ≤ sigmaMin J) (hJ : opNorm12 (Jtilde - J) ≤ ε_J)
    (hg : l2Norm (gtilde - g) ≤ ε_g) (hM0 : 0 ≤ M)
    (hM : linfNorm (leastSquaresMultiplier Jtilde gtilde) ≤ M) :
    l2Norm (tangentialProj J *ᵥ g) ≤
      l2Norm (tangentialProj Jtilde *ᵥ gtilde) + M * ε_J + ε_g := by
  have hinj : Function.Injective Jᵀ.mulVec := injective_transpose_mulVec_of_sigmaMin_ge hγ hσ
  let lam : Fin m → ℝ := leastSquaresMultiplier Jtilde gtilde
  have hPtilde_eq : tangentialProj Jtilde *ᵥ gtilde = gtilde - Jtildeᵀ *ᵥ lam := by
    dsimp only [lam]
    rw [tangentialProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, leastSquaresMultiplier_def]
  have hsplit : g - Jᵀ *ᵥ lam =
      tangentialProj Jtilde *ᵥ gtilde + (Jtilde - J)ᵀ *ᵥ lam - (gtilde - g) := by
    rw [hPtilde_eq, Matrix.transpose_sub, Matrix.sub_mulVec]; abel
  have hP_ann : tangentialProj J *ᵥ (Jᵀ *ᵥ lam) = 0 := by
    rw [Matrix.mulVec_mulVec, tangentialProj_mul_transpose_eq_zero hinj, Matrix.zero_mulVec]
  have hPg : tangentialProj J *ᵥ g = tangentialProj J *ᵥ (g - Jᵀ *ᵥ lam) := by
    rw [Matrix.mulVec_sub, hP_ann, sub_zero]
  let v : Fin n → ℝ := (Jtilde - J)ᵀ *ᵥ lam
  have hv_le : l2Norm v ≤ M * ε_J := by
    have hv_sq : l2Norm v ^ 2 ≤ (M * ε_J) * l2Norm v := by
      calc l2Norm v ^ 2 = v ⬝ᵥ v := l2Norm_sq_eq_dotProduct v
        _ = v ⬝ᵥ ((Jtilde - J)ᵀ *ᵥ lam) := rfl
        _ = lam ⬝ᵥ ((Jtilde - J) *ᵥ v) := by
            rw [dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
        _ ≤ |lam ⬝ᵥ ((Jtilde - J) *ᵥ v)| := le_abs_self _
        _ ≤ linfNorm lam * l1Norm ((Jtilde - J) *ᵥ v) :=
            abs_dotProduct_le_linfNorm_mul_l1Norm lam _
        _ ≤ linfNorm lam * (opNorm12 (Jtilde - J) * l2Norm v) :=
            mul_le_mul_of_nonneg_left (l1Norm_mulVec_le_opNorm12 (Jtilde - J) v)
              (linfNorm_nonneg lam)
        _ ≤ M * (ε_J * l2Norm v) :=
            mul_le_mul hM (mul_le_mul_of_nonneg_right hJ (l2Norm_nonneg v))
              (mul_nonneg (opNorm12_nonneg _) (l2Norm_nonneg v)) hM0
        _ = (M * ε_J) * l2Norm v := by ring
    rcases (l2Norm_nonneg v).eq_or_lt with hv0 | hvpos
    · rw [← hv0]; exact mul_nonneg hM0 hεJ
    · exact le_of_mul_le_mul_right (by simpa [sq] using hv_sq) hvpos
  calc l2Norm (tangentialProj J *ᵥ g)
      = l2Norm (tangentialProj J *ᵥ (g - Jᵀ *ᵥ lam)) := by rw [hPg]
    _ ≤ l2Norm (g - Jᵀ *ᵥ lam) := l2Norm_tangentialProj_mulVec_le hinj _
    _ = l2Norm (tangentialProj Jtilde *ᵥ gtilde + v - (gtilde - g)) := by rw [hsplit]
    _ ≤ l2Norm (tangentialProj Jtilde *ᵥ gtilde + v) + l2Norm (gtilde - g) := l2Norm_sub_le _ _
    _ ≤ (l2Norm (tangentialProj Jtilde *ᵥ gtilde) + l2Norm v) + l2Norm (gtilde - g) :=
        add_le_add (l2Norm_add_le _ _) le_rfl
    _ ≤ l2Norm (tangentialProj Jtilde *ᵥ gtilde) + M * ε_J + ε_g := by linarith

end SQPSubproblem

end Papers.arxiv_2110_04355

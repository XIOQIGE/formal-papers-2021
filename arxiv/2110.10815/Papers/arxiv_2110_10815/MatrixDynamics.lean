module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Girotti, Ioannis Mitliagkas,
   Gauthier Gidel, "Convergence Analysis and Implicit Regularization of Feedback Alignment for
   Deep Linear Networks", arXiv:2110.10815 (v1), https://arxiv.org/abs/2110.10815. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10815.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Population Matrix Dynamics, Spectral Change of Variables, and Diagonal Decoupling

This module formalizes the continuous-time matrix Feedback Alignment (FA) equations of motion,
population mean-squared-error directional derivatives, left-orthogonal spectral change of
variables, and decoupling of diagonal trajectories into independent scalar FA systems for 2-layer
and `L`-layer deep linear networks from `arXiv:2110.10815v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_10815.hasFiniteSecondMoments`,
  `Papers.arxiv_2110_10815.hasFiniteSecondMoments_dirac`,
  `Papers.arxiv_2110_10815.hasFiniteSecondMoments_finset_sum_dirac`,
  `Papers.arxiv_2110_10815.matrixExpectation`: second-moment integrability condition (holding
  in particular on all finite empirical dataset distributions) and entrywise matrix expectation.
- `Papers.arxiv_2110_10815.mseLossTwoLayer_hasDerivAt_W₁`,
  `Papers.arxiv_2110_10815.mseLossTwoLayer_hasDerivAt_W₂`,
  `Papers.arxiv_2110_10815.prop_fa_dyn`,
  `Papers.arxiv_2110_10815.isTwoLayerMatrixFASol`: 2-layer population MSE directional
  derivatives and expected FA dynamics.
- `Papers.arxiv_2110_10815.twoLayer_svd_change_of_vars`,
  `Papers.arxiv_2110_10815.fAsystem_whitening_exponent_counterexample`,
  `Papers.arxiv_2110_10815.twoLayer_diag_decoupling_isotropic`,
  `Papers.arxiv_2110_10815.twoLayer_diag_decoupling`: 2-layer left-orthogonal SVD reduction,
  counterexample to the negative-half-power whitening formula, and diagonal decoupling into
  independent scalar FA systems.
- `Papers.arxiv_2110_10815.prefixMatrix_mul_suffixMatrix`,
  `Papers.arxiv_2110_10815.mseLossMulti_hasDerivAt`,
  `Papers.arxiv_2110_10815.prop_fa_dyn_multi`,
  `Papers.arxiv_2110_10815.isMultiLayerMatrixFASol`,
  `Papers.arxiv_2110_10815.multiLayer_svd_change_of_vars`,
  `Papers.arxiv_2110_10815.multiLayer_diag_decoupling_isotropic`,
  `Papers.arxiv_2110_10815.multiLayer_diag_decoupling`: `L`-layer MSE directional derivatives,
  expected FA dynamics, left-orthogonal SVD reduction, and exact `↔` diagonal decoupling into
  independent scalar FA systems and extra-diagonal mode equations.

## Source correspondence

- `scalar.tex` (`arXiv:2110.10815v1`, ``,
  ``, ``, ``) and
  `app_discreteProp.tex` (``):
  `mseLossTwoLayer_hasDerivAt_W₁`, `mseLossTwoLayer_hasDerivAt_W₂`, `prop_fa_dyn`,
  `twoLayer_svd_change_of_vars`, `twoLayer_diag_decoupling_isotropic`,
  `twoLayer_diag_decoupling`.
- `highdim.tex` (`arXiv:2110.10815v1`, ``,
  ``) and `app_FAconv_Prop.tex`:
  `mseLossMulti_hasDerivAt`, `prop_fa_dyn_multi`, `multiLayer_svd_change_of_vars`,
  `multiLayer_diag_decoupling_isotropic`, `multiLayer_diag_decoupling`.

## Formalization Notes

In `scalar.tex:59-65` (``) and `highdim.tex:41` (`arXiv:2110.10815v1`), the
whitening substitution multiplying the outer weight factors by `Λ_xx^{-1/2}` instead of
`Λ_xx^{1/2}` does not cancel the factor `Λ_xx` in `W₂ W₁ Λ_xx` (see
`fAsystem_whitening_exponent_counterexample`). Rescaling the diagonal modes by `√(σ_i)` on the
first and last layers (with `d'_0 = √(σ_i) d_0` and `d'_ℓ = d_ℓ / √(σ_i)` for intermediate
layers) yields the decoupled scalar FA systems (`twoLayer_diag_decoupling`,
`multiLayer_diag_decoupling`).
-/

public section

namespace Papers.arxiv_2110_10815

open MeasureTheory Matrix Set
open scoped BigOperators NNReal ENNReal

/-! ### 1. Second-Moment Integrability and Matrix Expectation -/

/-- Second-moment integrability condition requiring every input coordinate `p.1 i` and output
coordinate `p.2 j` to belong to `L²(μ)`. -/
@[expose] def hasFiniteSecondMoments {d o : ℕ} (μ : Measure (SamplePair d o)) : Prop :=
  (∀ i : Fin d, MemLp (fun p ↦ p.1 i) 2 μ) ∧ (∀ j : Fin o, MemLp (fun p ↦ p.2 j) 2 μ)

/-- Every Dirac point-mass distribution on `SamplePair d o` has finite second moments. -/
theorem hasFiniteSecondMoments_dirac {d o : ℕ} (pt : SamplePair d o) :
    hasFiniteSecondMoments (Measure.dirac pt) :=
  ⟨fun _ ↦ memLp_dirac (by simp), fun _ ↦ memLp_dirac (by simp)⟩

/-- Finite second moments are preserved under addition of measures. -/
theorem hasFiniteSecondMoments_add {d o : ℕ} {μ ν : Measure (SamplePair d o)}
    (hμ : hasFiniteSecondMoments μ) (hν : hasFiniteSecondMoments ν) :
    hasFiniteSecondMoments (μ + ν) :=
  ⟨fun i ↦ (hμ.1 i).add_measure (hν.1 i), fun j ↦ (hμ.2 j).add_measure (hν.2 j)⟩

/-- Finite second moments are preserved under `ℝ≥0`-scalar multiplication of measures. -/
theorem hasFiniteSecondMoments_smul_nnreal {d o : ℕ} {μ : Measure (SamplePair d o)}
    (c : ℝ≥0) (hμ : hasFiniteSecondMoments μ) :
    hasFiniteSecondMoments (c • μ) :=
  ⟨fun i ↦ (hμ.1 i).smul_measure_nnreal, fun j ↦ (hμ.2 j).smul_measure_nnreal⟩

/-- The zero measure trivially has finite second moments. -/
theorem hasFiniteSecondMoments_zero (d o : ℕ) :
    hasFiniteSecondMoments (0 : Measure (SamplePair d o)) := by
  rw [← zero_smul ℝ≥0 (Measure.dirac (0 : SamplePair d o))]
  exact hasFiniteSecondMoments_smul_nnreal 0 (hasFiniteSecondMoments_dirac 0)

/-- Every finite empirical dataset distribution `∑ k ∈ s, c k • δ_{pts k}` has finite second
moments. -/
theorem hasFiniteSecondMoments_finset_sum_dirac {ι : Type*} {d o : ℕ}
    (s : Finset ι) (c : ι → ℝ≥0) (pts : ι → SamplePair d o) :
    hasFiniteSecondMoments (∑ k ∈ s, c k • Measure.dirac (pts k)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using hasFiniteSecondMoments_zero d o
  | @insert a u ha ih =>
      rw [Finset.sum_insert ha]
      exact hasFiniteSecondMoments_add
        (hasFiniteSecondMoments_smul_nnreal (c a) (hasFiniteSecondMoments_dirac (pts a))) ih

/-- Entrywise Bochner integral `E_μ[F]` of a matrix-valued random variable `F`. -/
noncomputable def matrixExpectation {α : Type*} [MeasurableSpace α] (μ : Measure α) {m n : ℕ}
    (F : α → Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ x, F x i j ∂μ

@[simp]
lemma matrixExpectation_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) {m n : ℕ}
    (F : α → Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    matrixExpectation μ F i j = ∫ x, F x i j ∂μ := by rfl

/-- Pairwise products of input coordinates are integrable under `hasFiniteSecondMoments`. -/
theorem integrable_fst_mul {d o : ℕ} {μ : Measure (SamplePair d o)}
    (hμ : hasFiniteSecondMoments μ) (i j : Fin d) :
    Integrable (fun p ↦ p.1 i * p.1 j) μ :=
  (hμ.1 i).integrable_mul (hμ.1 j)

/-- Pairwise products of output and input coordinates are integrable under
`hasFiniteSecondMoments`. -/
theorem integrable_snd_fst_mul {d o : ℕ} {μ : Measure (SamplePair d o)}
    (hμ : hasFiniteSecondMoments μ) (i : Fin o) (j : Fin d) :
    Integrable (fun p ↦ p.2 i * p.1 j) μ :=
  (hμ.2 i).integrable_mul (hμ.1 j)

/-- Pairwise products of output coordinates are integrable under `hasFiniteSecondMoments`. -/
theorem integrable_snd_mul {d o : ℕ} {μ : Measure (SamplePair d o)}
    (hμ : hasFiniteSecondMoments μ) (i j : Fin o) :
    Integrable (fun p ↦ p.2 i * p.2 j) μ :=
  (hμ.2 i).integrable_mul (hμ.2 j)

/-! ### 2. Linear MSE Gradients and 2-Layer Expected Feedback Alignment Dynamics -/

private lemma memLp_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ k ∈ s, MemLp (f k) 2 μ) :
    MemLp (fun x ↦ ∑ k ∈ s, f k x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemLp.zero'
  | @insert a v ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a v)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, f k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact integrable_zero α ℝ μ
  | @insert a v ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a v)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    (∫ x, ∑ k ∈ s, f k x ∂μ) = ∑ k ∈ s, ∫ x, f k x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, integral_zero]
  | @insert a v ha ih =>
      have ha' := hf a (Finset.mem_insert_self a v)
      have hv' := integrable_sum_finset v fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add ha' hv', ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma residual_cross_integrable {d o : ℕ} {μ : Measure (SamplePair d o)}
    (hμ : hasFiniteSecondMoments μ) (C : Matrix (Fin o) (Fin d) ℝ) (i : Fin o) (j : Fin d) :
    Integrable (fun p ↦ p.2 i * p.1 j - ∑ s : Fin d, C i s * (p.1 s * p.1 j)) μ :=
  (integrable_snd_fst_mul hμ i j).sub
    (integrable_sum_finset Finset.univ fun s _ ↦ (integrable_fst_mul hμ s j).const_mul (C i s))

private lemma integral_residual_cross {d o : ℕ} {μ : Measure (SamplePair d o)}
    (hμ : hasFiniteSecondMoments μ) (C : Matrix (Fin o) (Fin d) ℝ) (i : Fin o) (j : Fin d) :
    (∫ p, p.2 i * p.1 j - ∑ s : Fin d, C i s * (p.1 s * p.1 j) ∂μ) =
      (sigmaXY μ - C * sigmaXX μ) i j := by
  have hsum : Integrable (fun p ↦ ∑ s : Fin d, C i s * (p.1 s * p.1 j)) μ :=
    integrable_sum_finset Finset.univ fun s _ ↦ (integrable_fst_mul hμ s j).const_mul (C i s)
  rw [integral_sub (integrable_snd_fst_mul hμ i j) hsum,
    integral_sum_finset Finset.univ fun s _ ↦ (integrable_fst_mul hμ s j).const_mul (C i s)]
  simp only [integral_const_mul, Matrix.sub_apply, Matrix.mul_apply, sigmaXY_apply, sigmaXX_apply]

private lemma hasDerivAt_quad_at_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (c₀ - 2 * t * c₁ + t ^ 2 * c₂)) (-c₁) 0 := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ c₀) 0 0 := hasDerivAt_const 0 c₀
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t * c₁) (2 * 1 * c₁) 0 :=
    ((hasDerivAt_id 0).const_mul 2).mul_const c₁
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c₂) ((2 * (0 : ℝ) ^ (2 - 1) * 1) * c₂) 0 :=
    ((hasDerivAt_id 0).pow 2).mul_const c₂
  exact (((h0.sub h1).add h2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

private lemma sum_mul_eq_trace_transpose_mul {d o : ℕ} (E B : Matrix (Fin o) (Fin d) ℝ) :
    (∑ j : Fin d, ∑ i : Fin o, E i j * B i j) = (Eᵀ * B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

private lemma linearMSE_hasDerivAt {d o : ℕ} {μ : Measure (SamplePair d o)}
    (hμ : hasFiniteSecondMoments μ) (A₀ B : Matrix (Fin o) (Fin d) ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        (1 / 2 : ℝ) * ∫ p, ‖p.2 - WithLp.toLp 2 ((A₀ + t • B).mulVec p.1.ofLp)‖ ^ 2 ∂μ)
      (-(((sigmaXY μ - A₀ * sigmaXX μ)ᵀ * B).trace)) 0 := by
  let r : Fin o → SamplePair d o → ℝ := fun i p ↦ p.2 i - ∑ j : Fin d, A₀ i j * p.1 j
  let q : Fin o → SamplePair d o → ℝ := fun i p ↦ ∑ j : Fin d, B i j * p.1 j
  have hq : ∀ i : Fin o, MemLp (q i) 2 μ := fun i ↦
    memLp_sum_finset Finset.univ fun j _ ↦ (hμ.1 j).const_mul (B i j)
  have hr : ∀ i : Fin o, MemLp (r i) 2 μ := fun i ↦
    (hμ.2 i).sub (memLp_sum_finset Finset.univ fun j _ ↦ (hμ.1 j).const_mul (A₀ i j))
  have hrq : ∀ i : Fin o, Integrable (fun p ↦ r i p * q i p) μ :=
    fun i ↦ (hr i).integrable_mul (hq i)
  have hc₀ : Integrable (fun p ↦ ∑ i : Fin o, r i p ^ 2) μ :=
    integrable_sum_finset Finset.univ fun i _ ↦
      ((hr i).integrable_mul (hr i)).congr (Filter.Eventually.of_forall fun p ↦ (sq (r i p)).symm)
  have hc₁ : Integrable (fun p ↦ ∑ i : Fin o, r i p * q i p) μ :=
    integrable_sum_finset Finset.univ fun i _ ↦ hrq i
  have hc₂ : Integrable (fun p ↦ ∑ i : Fin o, q i p ^ 2) μ :=
    integrable_sum_finset Finset.univ fun i _ ↦
      ((hq i).integrable_mul (hq i)).congr (Filter.Eventually.of_forall fun p ↦ (sq (q i p)).symm)
  have hnorm : ∀ (t : ℝ) (p : SamplePair d o),
      ‖p.2 - WithLp.toLp 2 ((A₀ + t • B).mulVec p.1.ofLp)‖ ^ 2 =
        (∑ i : Fin o, r i p ^ 2) - 2 * t * (∑ i : Fin o, r i p * q i p) +
          t ^ 2 * (∑ i : Fin o, q i p ^ 2) := by
    intro t p
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin o,
        ‖(p.2 - WithLp.toLp 2 ((A₀ + t • B).mulVec p.1.ofLp)) i‖ ^ 2 =
          r i p ^ 2 - 2 * t * (r i p * q i p) + t ^ 2 * q i p ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      change (p.2 i - ∑ j : Fin d, (A₀ i j + t * B i j) * p.1 j) ^ 2 = _
      have hlin : ∑ j : Fin d, (A₀ i j + t * B i j) * p.1 j =
          (∑ j : Fin d, A₀ i j * p.1 j) + t * (∑ j : Fin d, B i j * p.1 j) := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin]
      dsimp only [r, q]
      ring
    simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hfun : (fun t : ℝ ↦
        (1 / 2 : ℝ) * ∫ p, ‖p.2 - WithLp.toLp 2 ((A₀ + t • B).mulVec p.1.ofLp)‖ ^ 2 ∂μ) =
      fun t : ℝ ↦
        (1 / 2 : ℝ) * ((∫ p, ∑ i : Fin o, r i p ^ 2 ∂μ) -
          2 * t * (∫ p, ∑ i : Fin o, r i p * q i p ∂μ) +
          t ^ 2 * (∫ p, ∑ i : Fin o, q i p ^ 2 ∂μ)) := by
    ext t
    congr 1
    simp_rw [hnorm t]
    have ht₁ : Integrable (fun p ↦ 2 * t * ∑ i : Fin o, r i p * q i p) μ :=
      hc₁.const_mul (2 * t)
    have hsub : Integrable
        (fun p ↦ (∑ i : Fin o, r i p ^ 2) - 2 * t * ∑ i : Fin o, r i p * q i p) μ :=
      hc₀.sub ht₁
    have ht₂ : Integrable (fun p ↦ t ^ 2 * ∑ i : Fin o, q i p ^ 2) μ :=
      hc₂.const_mul (t ^ 2)
    rw [integral_add hsub ht₂, integral_sub hc₀ ht₁, integral_const_mul, integral_const_mul]
  have hcross : (∫ p, ∑ i : Fin o, r i p * q i p ∂μ) =
      ((sigmaXY μ - A₀ * sigmaXX μ)ᵀ * B).trace := by
    rw [integral_sum_finset Finset.univ fun i _ ↦ hrq i]
    have hterm : ∀ i : Fin o,
        (∫ p, r i p * q i p ∂μ) =
          ∑ j : Fin d, (sigmaXY μ - A₀ * sigmaXX μ) i j * B i j := by
      intro i
      have hexp : (fun p ↦ r i p * q i p) =
          fun p ↦ ∑ j : Fin d, B i j *
            (p.2 i * p.1 j - ∑ k : Fin d, A₀ i k * (p.1 k * p.1 j)) := by
        ext p
        dsimp only [r, q]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_mul, Finset.sum_mul]
        have hsum : (∑ k : Fin d, A₀ i k * p.1 k * (B i j * p.1 j)) =
            B i j * ∑ k : Fin d, A₀ i k * (p.1 k * p.1 j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsum]
        ring
      rw [hexp, integral_sum_finset Finset.univ fun j _ ↦
        (residual_cross_integrable hμ A₀ i j).const_mul (B i j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_residual_cross hμ A₀ i j, mul_comm]
    simp_rw [hterm]
    rw [Finset.sum_comm, sum_mul_eq_trace_transpose_mul]
  rw [hfun, ← hcross]
  exact hasDerivAt_quad_at_zero _ _ _

private lemma matrixExpectation_neg_mul_vecMulVec {d o m n : ℕ}
    {μ : Measure (SamplePair d o)} (hμ : hasFiniteSecondMoments μ)
    (A : Matrix (Fin m) (Fin o) ℝ) (C : Matrix (Fin o) (Fin d) ℝ)
    (P : Matrix (Fin n) (Fin d) ℝ) :
    matrixExpectation μ
        (fun p ↦ -(A * Matrix.vecMulVec (C.mulVec p.1.ofLp - p.2.ofLp) (P.mulVec p.1.ofLp))) =
      A * (sigmaXY μ - C * sigmaXX μ) * Pᵀ := by
  ext i j
  rw [matrixExpectation_apply]
  have hentry :
      (fun p : SamplePair d o ↦
        (-(A * Matrix.vecMulVec (C.mulVec p.1.ofLp - p.2.ofLp) (P.mulVec p.1.ofLp))) i j) =
      fun p ↦ ∑ r : Fin o, A i r * ∑ k : Fin d,
        (p.2 r * p.1 k - ∑ s : Fin d, C r s * (p.1 s * p.1 k)) * P j k := by
    ext p
    simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
      Matrix.mulVec, dotProduct]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcomm : (∑ k : Fin d, P j k * p.1 k) = ∑ k : Fin d, p.1 k * P j k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hsub : -(A i r * ((∑ s : Fin d, C r s * p.1 s - p.2 r) * ∑ k : Fin d, P j k * p.1 k)) =
        A i r * ((p.2 r - ∑ s : Fin d, C r s * p.1 s) * ∑ k : Fin d, p.1 k * P j k) := by
      rw [hcomm]
      ring
    rw [hsub]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum : (∑ s : Fin d, C r s * p.1 s) * (p.1 k * P j k) =
        (∑ s : Fin d, C r s * (p.1 s * p.1 k)) * P j k := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [sub_mul, hsum]
    ring
  rw [hentry, integral_sum_finset Finset.univ fun r _ ↦
    (integrable_sum_finset Finset.univ fun k _ ↦
      (residual_cross_integrable hμ C r k).mul_const (P j k)).const_mul (A i r)]
  have hinner : ∀ r : Fin o,
      (∫ p, A i r * ∑ k : Fin d,
          (p.2 r * p.1 k - ∑ s : Fin d, C r s * (p.1 s * p.1 k)) * P j k ∂μ) =
        A i r * ∑ k : Fin d, (sigmaXY μ - C * sigmaXX μ) r k * P j k := by
    intro r
    rw [integral_const_mul, integral_sum_finset Finset.univ fun k _ ↦
      (residual_cross_integrable hμ C r k).mul_const (P j k)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_mul_const, integral_residual_cross hμ C r k]
  simp_rw [hinner, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

/-- Directional derivative of the 2-layer population MSE loss with respect to a perturbation
`ΔW₁` of the first-layer weight matrix `W₁`. -/
theorem mseLossTwoLayer_hasDerivAt_W₁ {d h o : ℕ} {μ : Measure (SamplePair d o)}
    (hμ : hasFiniteSecondMoments μ)
    (W₁ ΔW₁ : Matrix (Fin h) (Fin d) ℝ) (W₂ : Matrix (Fin o) (Fin h) ℝ) :
    HasDerivAt (fun t : ℝ ↦ mseLossTwoLayer μ (W₁ + t • ΔW₁) W₂)
      (-((W₂ᵀ * (sigmaXY μ - W₂ * W₁ * sigmaXX μ))ᵀ * ΔW₁).trace) 0 := by
  have hbase := linearMSE_hasDerivAt hμ (W₂ * W₁) (W₂ * ΔW₁)
  have hfun : (fun t : ℝ ↦ mseLossTwoLayer μ (W₁ + t • ΔW₁) W₂) =
      fun t : ℝ ↦
        (1 / 2 : ℝ) * ∫ p,
          ‖p.2 - WithLp.toLp 2 ((W₂ * W₁ + t • (W₂ * ΔW₁)).mulVec p.1.ofLp)‖ ^ 2 ∂μ := by
    ext t
    simp only [mseLossTwoLayer_def, twoLayerPredict_def, Matrix.mul_add, Matrix.mul_smul]
  have htr : ((sigmaXY μ - W₂ * W₁ * sigmaXX μ)ᵀ * (W₂ * ΔW₁)).trace =
      ((W₂ᵀ * (sigmaXY μ - W₂ * W₁ * sigmaXX μ))ᵀ * ΔW₁).trace := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hfun, ← htr]
  exact hbase

/-- Directional derivative of the 2-layer population MSE loss with respect to a perturbation
`ΔW₂` of the second-layer weight matrix `W₂`. -/
theorem mseLossTwoLayer_hasDerivAt_W₂ {d h o : ℕ} {μ : Measure (SamplePair d o)}
    (hμ : hasFiniteSecondMoments μ)
    (W₁ : Matrix (Fin h) (Fin d) ℝ) (W₂ ΔW₂ : Matrix (Fin o) (Fin h) ℝ) :
    HasDerivAt (fun t : ℝ ↦ mseLossTwoLayer μ W₁ (W₂ + t • ΔW₂))
      (-(((sigmaXY μ - W₂ * W₁ * sigmaXX μ) * W₁ᵀ)ᵀ * ΔW₂).trace) 0 := by
  have hbase := linearMSE_hasDerivAt hμ (W₂ * W₁) (ΔW₂ * W₁)
  have hfun : (fun t : ℝ ↦ mseLossTwoLayer μ W₁ (W₂ + t • ΔW₂)) =
      fun t : ℝ ↦
        (1 / 2 : ℝ) * ∫ p,
          ‖p.2 - WithLp.toLp 2 ((W₂ * W₁ + t • (ΔW₂ * W₁)).mulVec p.1.ofLp)‖ ^ 2 ∂μ := by
    ext t
    simp only [mseLossTwoLayer_def, twoLayerPredict_def, Matrix.add_mul, Matrix.smul_mul]
  have htr : ((sigmaXY μ - W₂ * W₁ * sigmaXX μ)ᵀ * (ΔW₂ * W₁)).trace =
      (((sigmaXY μ - W₂ * W₁ * sigmaXX μ) * W₁ᵀ)ᵀ * ΔW₂).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hfun, ← htr]
  exact hbase

/-- Expected single-sample Feedback Alignment drift on a 2-layer linear network equals
`M (Σ_xy - W₂ W₁ Σ_xx)` for the first layer and `(Σ_xy - W₂ W₁ Σ_xx) W₁ᵀ` for the second
layer. -/
theorem prop_fa_dyn {d h o : ℕ} {μ : Measure (SamplePair d o)}
    (hμ : hasFiniteSecondMoments μ) (M : Matrix (Fin h) (Fin o) ℝ)
    (W₁ : Matrix (Fin h) (Fin d) ℝ) (W₂ : Matrix (Fin o) (Fin h) ℝ) :
    matrixExpectation μ (faSampleDrift₁ M W₁ W₂) =
        M * (sigmaXY μ - W₂ * W₁ * sigmaXX μ) ∧
      matrixExpectation μ (faSampleDrift₂ W₁ W₂) =
        (sigmaXY μ - W₂ * W₁ * sigmaXX μ) * W₁ᵀ := by
  refine ⟨?_, ?_⟩
  · have h₁ := matrixExpectation_neg_mul_vecMulVec hμ M (W₂ * W₁) (1 : Matrix (Fin d) (Fin d) ℝ)
    have hfun : faSampleDrift₁ M W₁ W₂ =
        fun p ↦ -(M * Matrix.vecMulVec
          ((W₂ * W₁).mulVec p.1.ofLp - p.2.ofLp)
          ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec p.1.ofLp)) := by
      ext p i j
      simp only [faSampleDrift₁_def, twoLayerPredict_def, Matrix.one_mulVec]
      rfl
    rw [hfun, h₁, Matrix.transpose_one, Matrix.mul_one]
  · have h₂ := matrixExpectation_neg_mul_vecMulVec hμ
      (1 : Matrix (Fin o) (Fin o) ℝ) (W₂ * W₁) W₁
    have hfun : faSampleDrift₂ W₁ W₂ =
        fun p ↦ -((1 : Matrix (Fin o) (Fin o) ℝ) * Matrix.vecMulVec
          ((W₂ * W₁).mulVec p.1.ofLp - p.2.ofLp) (W₁.mulVec p.1.ofLp)) := by
      ext p i j
      simp only [faSampleDrift₂_def, twoLayerPredict_def, Matrix.one_mul]
      rfl
    rw [hfun, h₂, Matrix.one_mul]

/-- Solution predicate for the continuous-time 2-layer matrix Feedback Alignment ODE system on
`[0, ∞)`: `W₁'(t) = M (Σ_xy - W₂(t) W₁(t) Σ_xx)` and
`W₂'(t) = (Σ_xy - W₂(t) W₁(t) Σ_xx) W₁(t)ᵀ`. -/
@[expose] def isTwoLayerMatrixFASol {d h o : ℕ} (Sigma_xx : Matrix (Fin d) (Fin d) ℝ)
    (Sigma_xy : Matrix (Fin o) (Fin d) ℝ) (M : Matrix (Fin h) (Fin o) ℝ)
    (W₁ : ℝ → Matrix (Fin h) (Fin d) ℝ) (W₂ : ℝ → Matrix (Fin o) (Fin h) ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    hasMatrixDerivWithinAt W₁ (M * (Sigma_xy - W₂ t * W₁ t * Sigma_xx)) (Ici 0) t ∧
      hasMatrixDerivWithinAt W₂ ((Sigma_xy - W₂ t * W₁ t * Sigma_xx) * (W₁ t)ᵀ) (Ici 0) t

/-! ### 3. 2-Layer Left-Orthogonal SVD Change of Variables and Diagonal Decoupling -/

private lemma hasDerivWithinAt_finset_sum {ι : Type*} (u : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) (s : Set ℝ) (t : ℝ)
    (hf : ∀ k ∈ u, HasDerivWithinAt (f k) (f' k) s t) :
    HasDerivWithinAt (fun τ ↦ ∑ k ∈ u, f k τ) (∑ k ∈ u, f' k) s t := by
  classical
  induction u using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact hasDerivWithinAt_const t s 0
  | @insert a v ha ih =>
      have ha' := hf a (Finset.mem_insert_self a v)
      have hv' := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      exact ((ha'.add hv').congr
        (fun _ _ ↦ Finset.sum_insert ha) (Finset.sum_insert ha)).congr_deriv
        (Finset.sum_insert ha).symm

private lemma hasMatrixDerivWithinAt_const_mul {m' m n : ℕ}
    (L : Matrix (Fin m') (Fin m) ℝ) {W : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {W' : Matrix (Fin m) (Fin n) ℝ} {s : Set ℝ} {t : ℝ}
    (hW : hasMatrixDerivWithinAt W W' s t) :
    hasMatrixDerivWithinAt (fun τ ↦ L * W τ) (L * W') s t := by
  rw [hasMatrixDerivWithinAt_def] at hW ⊢
  intro i j
  exact (hasDerivWithinAt_finset_sum Finset.univ
    (fun k τ ↦ L i k * W τ k j) (fun k ↦ L i k * W' k j) s t
    fun k _ ↦ (hW k j).const_mul (L i k)).congr (fun _ _ ↦ rfl)
    (by simp only [Matrix.mul_apply])

private lemma hasMatrixDerivWithinAt_mul_const {m n n' : ℕ}
    {W : ℝ → Matrix (Fin m) (Fin n) ℝ} {W' : Matrix (Fin m) (Fin n) ℝ}
    (Q : Matrix (Fin n) (Fin n') ℝ) {s : Set ℝ} {t : ℝ}
    (hW : hasMatrixDerivWithinAt W W' s t) :
    hasMatrixDerivWithinAt (fun τ ↦ W τ * Q) (W' * Q) s t := by
  rw [hasMatrixDerivWithinAt_def] at hW ⊢
  intro i j
  exact (hasDerivWithinAt_finset_sum Finset.univ
    (fun k τ ↦ W τ i k * Q k j) (fun k ↦ W' i k * Q k j) s t
    fun k _ ↦ (hW i k).mul_const (Q k j)).congr (fun _ _ ↦ rfl)
    (by simp only [Matrix.mul_apply])

private lemma sandwich_mul {a b c d e f : ℕ} {P : Matrix (Fin c) (Fin d) ℝ}
    (hP : Pᵀ * P = 1) (A : Matrix (Fin a) (Fin b) ℝ) (X : Matrix (Fin b) (Fin d) ℝ)
    (Y : Matrix (Fin d) (Fin e) ℝ) (B : Matrix (Fin f) (Fin e) ℝ) :
    (A * X * Pᵀ) * (P * Y * Bᵀ) = A * (X * Y) * Bᵀ := by
  calc (A * X * Pᵀ) * (P * Y * Bᵀ)
      = A * X * (Pᵀ * P) * Y * Bᵀ := by simp only [Matrix.mul_assoc]
    _ = A * (X * Y) * Bᵀ := by
        rw [hP, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

private lemma left_orth_sandwich {m m' n n' : ℕ}
    {P : Matrix (Fin m) (Fin m') ℝ} {Q : Matrix (Fin n) (Fin n') ℝ}
    (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) (X : Matrix (Fin m') (Fin n') ℝ) :
    Pᵀ * (P * X * Qᵀ) * Q = X := by
  calc Pᵀ * (P * X * Qᵀ) * Q
      = (Pᵀ * P) * X * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hP, hQ, Matrix.one_mul, Matrix.mul_one]

private lemma hasMatrixDerivWithinAt_left_orth_iff {m m' n n' : ℕ}
    {P : Matrix (Fin m) (Fin m') ℝ} {Q : Matrix (Fin n) (Fin n') ℝ}
    (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    {W : ℝ → Matrix (Fin m) (Fin n) ℝ} {Wt : ℝ → Matrix (Fin m') (Fin n') ℝ}
    {Wt' : Matrix (Fin m') (Fin n') ℝ} {s : Set ℝ} {t : ℝ}
    (hW : ∀ τ, W τ = P * Wt τ * Qᵀ) :
    hasMatrixDerivWithinAt W (P * Wt' * Qᵀ) s t ↔
      hasMatrixDerivWithinAt Wt Wt' s t := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · have hmul := hasMatrixDerivWithinAt_mul_const Q (hasMatrixDerivWithinAt_const_mul Pᵀ hd)
    have hfun : Wt = fun τ ↦ Pᵀ * W τ * Q := by
      ext τ i j
      rw [hW τ, left_orth_sandwich hP hQ]
    rw [hfun, ← left_orth_sandwich hP hQ Wt']
    exact hmul
  · rw [funext hW]
    exact hasMatrixDerivWithinAt_mul_const Qᵀ (hasMatrixDerivWithinAt_const_mul P hd)

/-- Left-orthogonal spectral change of variables for the 2-layer matrix FA ODE: under
`Rᵀ R = I`, `Uᵀ U = I`, `Vᵀ V = I` and `Σ_xx = V Λ_xx Vᵀ`, `Σ_xy = U Λ_xy Vᵀ`,
`M = R D Uᵀ`, `W₁(t) = R W̃₁(t) Vᵀ`, `W₂(t) = U W̃₂(t) Rᵀ`, the trajectory `(W₁, W₂)` solves
the original FA system if and only if `(W̃₁, W̃₂)` solves the reduced FA system. -/
theorem twoLayer_svd_change_of_vars {d d' h h' o o' : ℕ}
    {R : Matrix (Fin h) (Fin h') ℝ} {U : Matrix (Fin o) (Fin o') ℝ}
    {V : Matrix (Fin d) (Fin d') ℝ}
    (hR : Rᵀ * R = 1) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {Sigma_xx : Matrix (Fin d) (Fin d) ℝ} {Lambda_xx : Matrix (Fin d') (Fin d') ℝ}
    {Sigma_xy : Matrix (Fin o) (Fin d) ℝ} {Lambda_xy : Matrix (Fin o') (Fin d') ℝ}
    {M : Matrix (Fin h) (Fin o) ℝ} {D : Matrix (Fin h') (Fin o') ℝ}
    {W₁ : ℝ → Matrix (Fin h) (Fin d) ℝ} {Wt₁ : ℝ → Matrix (Fin h') (Fin d') ℝ}
    {W₂ : ℝ → Matrix (Fin o) (Fin h) ℝ} {Wt₂ : ℝ → Matrix (Fin o') (Fin h') ℝ}
    (hSxx : Sigma_xx = V * Lambda_xx * Vᵀ) (hSxy : Sigma_xy = U * Lambda_xy * Vᵀ)
    (hM : M = R * D * Uᵀ)
    (hW₁ : ∀ t, W₁ t = R * Wt₁ t * Vᵀ) (hW₂ : ∀ t, W₂ t = U * Wt₂ t * Rᵀ) :
    isTwoLayerMatrixFASol Sigma_xx Sigma_xy M W₁ W₂ ↔
      isTwoLayerMatrixFASol Lambda_xx Lambda_xy D Wt₁ Wt₂ := by
  have herr : ∀ t, Sigma_xy - W₂ t * W₁ t * Sigma_xx =
      U * (Lambda_xy - Wt₂ t * Wt₁ t * Lambda_xx) * Vᵀ := by
    intro t
    rw [hSxy, hW₂ t, hW₁ t, hSxx, sandwich_mul hR U (Wt₂ t) (Wt₁ t) V,
      sandwich_mul hV U (Wt₂ t * Wt₁ t) Lambda_xx V, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hrhs₁ : ∀ t, M * (Sigma_xy - W₂ t * W₁ t * Sigma_xx) =
      R * (D * (Lambda_xy - Wt₂ t * Wt₁ t * Lambda_xx)) * Vᵀ := by
    intro t
    rw [hM, herr t, sandwich_mul hU R D _ V]
  have hrhs₂ : ∀ t, (Sigma_xy - W₂ t * W₁ t * Sigma_xx) * (W₁ t)ᵀ =
      U * ((Lambda_xy - Wt₂ t * Wt₁ t * Lambda_xx) * (Wt₁ t)ᵀ) * Rᵀ := by
    intro t
    rw [herr t, hW₁ t]
    have htr : (R * Wt₁ t * Vᵀ)ᵀ = V * (Wt₁ t)ᵀ * Rᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [htr, sandwich_mul hV U _ (Wt₁ t)ᵀ R]
  dsimp only [isTwoLayerMatrixFASol]
  refine forall₂_congr fun t _ ↦ ?_
  rw [hrhs₁ t, hrhs₂ t,
    hasMatrixDerivWithinAt_left_orth_iff hR hV hW₁,
    hasMatrixDerivWithinAt_left_orth_iff hU hR hW₂]

/-- Concrete `1 × 1` genuine-carrier counterexample showing that for `Λ_xx = [4]`, `Λ_xy = [1]`,
and `D = [1]` (arising from a Dirac empirical distribution with positive-definite `Σ_xx`), a
smooth global solution `(W̃₁, W̃₂)` of `isTwoLayerMatrixFASol Λ_xx Λ_xy D W̃₁ W̃₂` transformed by
`W₁'(t) = W̃₁(t) Λ_xx^{-1/2}`, `W₂'(t) = Λ_xx^{-1/2} W̃₂(t)`, and `D' = D Λ_xx^{-1/2}` fails to
solve the whitened ODE with `Σ_xx = I` and cross-covariance `Λ_xx^{1/2} Λ_xy Λ_xx^{-1/2}`. -/
theorem fAsystem_whitening_exponent_counterexample :
    let pt : SamplePair 1 1 := (WithLp.toLp 2 ![2], WithLp.toLp 2 ![1 / 2])
    let μ : Measure (SamplePair 1 1) := Measure.dirac pt
    let Lambda_xx : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 4
    let Lambda_sqrt : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let Lambda_inv_sqrt : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let Lambda_xy : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Wt₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Wt₂ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
    hasFiniteSecondMoments μ ∧
      sigmaXX μ = Lambda_xx ∧
      sigmaXY μ = Lambda_xy ∧
      Lambda_sqrt * Lambda_sqrt = Lambda_xx ∧
      Lambda_sqrt * Lambda_inv_sqrt = 1 ∧
      isTwoLayerMatrixFASol Lambda_xx Lambda_xy D Wt₁ Wt₂ ∧
      ¬ isTwoLayerMatrixFASol 1 (Lambda_sqrt * Lambda_xy * Lambda_inv_sqrt)
          (D * Lambda_inv_sqrt)
          (fun t ↦ Wt₁ t * Lambda_inv_sqrt) (fun t ↦ Lambda_inv_sqrt * Wt₂ t) := by
  intro pt μ Lambda_xx Lambda_sqrt Lambda_inv_sqrt Lambda_xy D Wt₁ Wt₂
  refine ⟨hasFiniteSecondMoments_dirac pt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [μ, pt, Lambda_xx, sigmaXX_apply, integral_dirac, Matrix.of_apply,
      Matrix.cons_val_zero]
    norm_num
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [μ, pt, Lambda_xy, integral_dirac]
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Lambda_sqrt, Lambda_xx, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
    norm_num
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Lambda_sqrt, Lambda_inv_sqrt, Matrix.mul_apply]
  · dsimp only [isTwoLayerMatrixFASol]
    intro t _
    refine ⟨?_, ?_⟩ <;> rw [hasMatrixDerivWithinAt_def] <;> intro i j <;>
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    · have hrhs : (D * (Lambda_xy - Wt₂ t * Wt₁ t * Lambda_xx)) 0 0 = 0 := by
        simp [D, Lambda_xy, Wt₁, Wt₂, Lambda_xx, Matrix.mul_apply]
      rw [hrhs]
      exact hasDerivWithinAt_const t (Ici 0) _
    · have hrhs : ((Lambda_xy - Wt₂ t * Wt₁ t * Lambda_xx) * (Wt₁ t)ᵀ) 0 0 = 0 := by
        simp [Lambda_xy, Wt₁, Wt₂, Lambda_xx, Matrix.mul_apply]
      rw [hrhs]
      exact hasDerivWithinAt_const t (Ici 0) _
  · intro hbad
    dsimp only [isTwoLayerMatrixFASol] at hbad
    have h0 := (hbad 0 (le_rfl : (0 : ℝ) ≤ 0)).1
    rw [hasMatrixDerivWithinAt_def] at h0
    have hd := h0 0 0
    have hconst : HasDerivWithinAt
        (fun τ : ℝ ↦ ((fun t ↦ Wt₁ t * Lambda_inv_sqrt) τ) 0 0) 0 (Ici 0) 0 :=
      hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) ((Wt₁ 0 * Lambda_inv_sqrt) 0 0)
    have heq := (uniqueDiffOn_Ici 0 0 (le_rfl : (0 : ℝ) ≤ 0)).eq_deriv (Ici 0) hd hconst
    have hval : ((D * Lambda_inv_sqrt) *
        ((Lambda_sqrt * Lambda_xy * Lambda_inv_sqrt) -
          (Lambda_inv_sqrt * Wt₂ 0) * (Wt₁ 0 * Lambda_inv_sqrt) *
            (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 0 = (15 / 32 : ℝ) := by
      simp only [D, Lambda_sqrt, Lambda_inv_sqrt, Lambda_xy, Wt₁, Wt₂, Matrix.one_mul,
        Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
      norm_num
    rw [hval] at heq
    norm_num at heq

/-- Transpose of a rectangular diagonal matrix reverses dimensions while preserving the diagonal
profile. -/
@[simp]
lemma rectDiag_transpose (m n : ℕ) (θ : ℕ → ℝ) :
    (rectDiag m n θ)ᵀ = rectDiag n m θ := by
  ext i j
  simp only [Matrix.transpose_apply, rectDiag_apply]
  by_cases h : (i : ℕ) = (j : ℕ)
  · simp only [h, ↓reduceIte]
  · have h' : (j : ℕ) ≠ (i : ℕ) := fun heq ↦ h heq.symm
    simp only [h, h', ↓reduceIte]

/-- Product of two rectangular diagonal matrices is a rectangular diagonal matrix truncated to the
inner dimension. -/
lemma rectDiag_mul_rectDiag (m k n : ℕ) (α β : ℕ → ℝ) :
    rectDiag m k α * rectDiag k n β =
      rectDiag m n (fun i ↦ if i < k then α i * β i else 0) := by
  ext i j
  simp only [Matrix.mul_apply, rectDiag_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · simp only [hij, ↓reduceIte]
    by_cases hik : (j : ℕ) < k
    · simp only [hik, ↓reduceIte]
      let r₀ : Fin k := ⟨j.val, hik⟩
      rw [Finset.sum_eq_single r₀]
      · simp only [r₀, ↓reduceIte]
      · intro r _ hr
        have hne : (j : ℕ) ≠ (r : ℕ) := fun heq ↦ hr (Fin.ext heq.symm)
        simp only [hne, ↓reduceIte, zero_mul]
      · intro habs
        exact False.elim (habs (Finset.mem_univ r₀))
    · simp only [hik, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : (j : ℕ) ≠ (r : ℕ) := by
        have hr := r.isLt
        omega
      simp only [hne, ↓reduceIte, zero_mul]
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hir : (i : ℕ) = (r : ℕ)
    · have hrj : (r : ℕ) ≠ (j : ℕ) := fun hrj ↦ hij (hir.trans hrj)
      simp only [hir, hrj, ↓reduceIte, mul_zero]
    · simp only [hir, ↓reduceIte, zero_mul]

/-- Difference of two rectangular diagonal matrices of the same shape. -/
lemma rectDiag_sub_rectDiag (m n : ℕ) (α β : ℕ → ℝ) :
    rectDiag m n α - rectDiag m n β = rectDiag m n (fun i ↦ α i - β i) := by
  ext i j
  simp only [Matrix.sub_apply, rectDiag_apply]
  split_ifs
  · rfl
  · ring

/-- The square identity matrix equals `rectDiag n n (fun _ ↦ 1)`. -/
lemma rectDiag_one (n : ℕ) :
    rectDiag n n (fun _ ↦ 1) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  simp only [rectDiag_apply, Matrix.one_apply, Fin.ext_iff]

/-- Entrywise derivative of a rectangular diagonal trajectory reduces to scalar derivatives along
the `min m n` diagonal entries. -/
lemma hasMatrixDerivWithinAt_rectDiag_iff {m n : ℕ} (f : ℕ → ℝ → ℝ) (g : ℕ → ℝ)
    (s : Set ℝ) (t : ℝ) :
    hasMatrixDerivWithinAt (fun τ ↦ rectDiag m n (fun k ↦ f k τ)) (rectDiag m n g) s t ↔
      ∀ i < min m n, HasDerivWithinAt (f i) (g i) s t := by
  rw [hasMatrixDerivWithinAt_def]
  refine ⟨fun h i hi ↦ ?_, fun h a b ↦ ?_⟩
  · have him : i < m := lt_of_lt_of_le hi (Nat.min_le_left m n)
    have hin : i < n := lt_of_lt_of_le hi (Nat.min_le_right m n)
    have hd := h ⟨i, him⟩ ⟨i, hin⟩
    simp only [rectDiag_apply, ↓reduceIte] at hd
    exact hd
  · by_cases hab : (a : ℕ) = (b : ℕ)
    · have hmin : (a : ℕ) < min m n := Nat.lt_min.mpr ⟨a.isLt, hab ▸ b.isLt⟩
      have hd := h a.val hmin
      simp only [rectDiag_apply, hab, ↓reduceIte]
      rw [← hab]
      exact hd
    · simp only [rectDiag_apply, hab, ↓reduceIte]
      exact hasDerivWithinAt_const t s 0

private lemma twoLayer_diag_ode_iff {d h o : ℕ}
    (σ lam d₀ : ℕ → ℝ) (θt₁ θt₂ : ℕ → ℝ → ℝ)
    {Wt₁ : ℝ → Matrix (Fin h) (Fin d) ℝ} {Wt₂ : ℝ → Matrix (Fin o) (Fin h) ℝ}
    (hW₁ : ∀ t, Wt₁ t = rectDiag h d (fun i ↦ θt₁ i t))
    (hW₂ : ∀ t, Wt₂ t = rectDiag o h (fun i ↦ θt₂ i t)) :
    isTwoLayerMatrixFASol (rectDiag d d σ) (rectDiag o d lam) (rectDiag h o d₀) Wt₁ Wt₂ ↔
      (∀ i < min d (min h o), ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (θt₁ i) (d₀ i * (lam i - θt₂ i t * θt₁ i t * σ i)) (Ici 0) t ∧
          HasDerivWithinAt (θt₂ i) ((lam i - θt₂ i t * θt₁ i t * σ i) * θt₁ i t) (Ici 0) t) ∧
      (∀ i, min d (min h o) ≤ i → i < min h d → ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (θt₁ i) 0 (Ici 0) t) ∧
      (∀ i, min d (min h o) ≤ i → i < min o h → ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (θt₂ i) 0 (Ici 0) t) := by
  have step1 :
      isTwoLayerMatrixFASol (rectDiag d d σ) (rectDiag o d lam) (rectDiag h o d₀) Wt₁ Wt₂ ↔
        ∀ t ∈ Ici (0 : ℝ),
          (∀ i < min h d, HasDerivWithinAt (θt₁ i)
            (if i < o then d₀ i * (lam i - θt₂ i t * θt₁ i t * σ i) else 0) (Ici 0) t) ∧
          (∀ i < min o h, HasDerivWithinAt (θt₂ i)
            (if i < d then (lam i - θt₂ i t * θt₁ i t * σ i) * θt₁ i t else 0) (Ici 0) t) := by
    dsimp only [isTwoLayerMatrixFASol]
    rw [funext hW₁, funext hW₂]
    refine forall₂_congr fun t _ ↦ ?_
    simp only [rectDiag_transpose, rectDiag_mul_rectDiag, rectDiag_sub_rectDiag,
      hasMatrixDerivWithinAt_rectDiag_iff]
    refine and_congr (forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_)
      (forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_)
    · have hih : i < h := lt_of_lt_of_le hi (Nat.min_le_left h d)
      have hid : i < d := lt_of_lt_of_le hi (Nat.min_le_right h d)
      simp only [hih, hid, ↓reduceIte]
    · have hih : i < h := lt_of_lt_of_le hi (Nat.min_le_right o h)
      refine ⟨fun hd ↦ hd.congr_deriv ?_, fun hd ↦ hd.congr_deriv ?_⟩ <;>
        · by_cases hid : i < d <;> simp only [hid, hih, ↓reduceIte]
  rw [step1]
  refine ⟨fun hsol ↦ ⟨?_, ?_, ?_⟩, fun ⟨hmain, hex₁, hex₂⟩ t ht ↦ ⟨?_, ?_⟩⟩
  · intro i hi t ht
    have hid : i < d := by omega
    have hih : i < h := by omega
    have hio : i < o := by omega
    have h₁ := (hsol t ht).1 i (Nat.lt_min.mpr ⟨hih, hid⟩)
    have h₂ := (hsol t ht).2 i (Nat.lt_min.mpr ⟨hio, hih⟩)
    simp only [hio, ↓reduceIte] at h₁
    simp only [hid, ↓reduceIte] at h₂
    exact ⟨h₁, h₂⟩
  · intro i _ hlt t ht
    have hno : ¬ i < o := by omega
    have h₁ := (hsol t ht).1 i hlt
    simp only [hno, ↓reduceIte] at h₁
    exact h₁
  · intro i _ hlt t ht
    have hnd : ¬ i < d := by omega
    have h₂ := (hsol t ht).2 i hlt
    simp only [hnd, ↓reduceIte] at h₂
    exact h₂
  · intro i hlt
    by_cases hi : i < min d (min h o)
    · have hio : i < o := by omega
      simp only [hio, ↓reduceIte]
      exact (hmain i hi t ht).1
    · have hno : ¬ i < o := by omega
      simp only [hno, ↓reduceIte]
      exact hex₁ i (Nat.not_lt.mp hi) hlt t ht
  · intro i hlt
    by_cases hi : i < min d (min h o)
    · have hid : i < d := by omega
      simp only [hid, ↓reduceIte]
      exact (hmain i hi t ht).2
    · have hnd : ¬ i < d := by omega
      simp only [hnd, ↓reduceIte]
      exact hex₂ i (Nat.not_lt.mp hi) hlt t ht

/-- Diagonal decoupling of the isotropic (`Λ_xx = I`) 2-layer matrix FA ODE: diagonal weight
trajectories `(W̃₁, W̃₂)` solve the matrix FA ODE if and only if the first `min d (min h o)`
diagonal modes each satisfy the scalar FA ODE and all remaining diagonal entries have zero
derivative on `[0, ∞)`. -/
theorem twoLayer_diag_decoupling_isotropic {d h o : ℕ}
    (lam d₀ : ℕ → ℝ) (θt₁ θt₂ : ℕ → ℝ → ℝ)
    {Wt₁ : ℝ → Matrix (Fin h) (Fin d) ℝ} {Wt₂ : ℝ → Matrix (Fin o) (Fin h) ℝ}
    (hW₁ : ∀ t, Wt₁ t = rectDiag h d (fun i ↦ θt₁ i t))
    (hW₂ : ∀ t, Wt₂ t = rectDiag o h (fun i ↦ θt₂ i t)) :
    isTwoLayerMatrixFASol 1 (rectDiag o d lam) (rectDiag h o d₀) Wt₁ Wt₂ ↔
      (∀ i < min d (min h o), isScalarFASol (d₀ i) (lam i) (θt₁ i) (θt₂ i)) ∧
      (∀ i, min d (min h o) ≤ i → i < min h d → ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (θt₁ i) 0 (Ici 0) t) ∧
      (∀ i, min d (min h o) ≤ i → i < min o h → ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (θt₂ i) 0 (Ici 0) t) := by
  rw [← rectDiag_one d, twoLayer_diag_ode_iff (fun _ ↦ 1) lam d₀ θt₁ θt₂ hW₁ hW₂]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  rw [isScalarFASol_def]
  refine forall₂_congr fun t _ ↦ ?_
  simp only [mul_one]

/-- Diagonal decoupling of the 2-layer matrix FA ODE for positive-diagonal input covariance
`Λ_xx = rectDiag d d σ`: rescaling `θ₁^i = √(σ_i) θ̃₁^i` and `θ₂^i = √(σ_i) θ̃₂^i` gives an
exact equivalence with `min d (min h o)` independent scalar FA systems of effective FA constant
`√(σ_i) d₀^i`, satisfying `θ₂^i(t) θ₁^i(t) = σ_i θ̃₂^i(t) θ̃₁^i(t)`. -/
theorem twoLayer_diag_decoupling {d h o : ℕ}
    {σ : ℕ → ℝ} (hσ : ∀ i < min d (min h o), 0 < σ i)
    (lam d₀ : ℕ → ℝ) (θt₁ θt₂ : ℕ → ℝ → ℝ)
    {Wt₁ : ℝ → Matrix (Fin h) (Fin d) ℝ} {Wt₂ : ℝ → Matrix (Fin o) (Fin h) ℝ}
    (hW₁ : ∀ t, Wt₁ t = rectDiag h d (fun i ↦ θt₁ i t))
    (hW₂ : ∀ t, Wt₂ t = rectDiag o h (fun i ↦ θt₂ i t)) :
    (isTwoLayerMatrixFASol (rectDiag d d σ) (rectDiag o d lam) (rectDiag h o d₀) Wt₁ Wt₂ ↔
      (∀ i < min d (min h o),
        isScalarFASol (Real.sqrt (σ i) * d₀ i) (lam i)
          (fun t ↦ Real.sqrt (σ i) * θt₁ i t) (fun t ↦ Real.sqrt (σ i) * θt₂ i t)) ∧
      (∀ i, min d (min h o) ≤ i → i < min h d → ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (θt₁ i) 0 (Ici 0) t) ∧
      (∀ i, min d (min h o) ≤ i → i < min o h → ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (θt₂ i) 0 (Ici 0) t)) ∧
    (∀ i < min d (min h o), ∀ t,
      (Real.sqrt (σ i) * θt₂ i t) * (Real.sqrt (σ i) * θt₁ i t) =
        σ i * (θt₂ i t * θt₁ i t)) := by
  have hprod : ∀ i < min d (min h o), ∀ t,
      (Real.sqrt (σ i) * θt₂ i t) * (Real.sqrt (σ i) * θt₁ i t) =
        σ i * (θt₂ i t * θt₁ i t) := by
    intro i hi t
    have hsq : Real.sqrt (σ i) * Real.sqrt (σ i) = σ i :=
      Real.mul_self_sqrt (le_of_lt (hσ i hi))
    calc (Real.sqrt (σ i) * θt₂ i t) * (Real.sqrt (σ i) * θt₁ i t)
        = (Real.sqrt (σ i) * Real.sqrt (σ i)) * (θt₂ i t * θt₁ i t) := by ring
      _ = σ i * (θt₂ i t * θt₁ i t) := by rw [hsq]
  refine ⟨?_, hprod⟩
  rw [twoLayer_diag_ode_iff σ lam d₀ θt₁ θt₂ hW₁ hW₂]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  rw [isScalarFASol_def]
  have hs_ne : Real.sqrt (σ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hσ i hi))
  refine forall₂_congr fun t _ ↦ ⟨fun ⟨hd₁, hd₂⟩ ↦ ?_, fun ⟨hd₁, hd₂⟩ ↦ ?_⟩
  · exact ⟨(hd₁.const_mul (Real.sqrt (σ i))).congr_deriv (by rw [hprod i hi t]; ring),
      (hd₂.const_mul (Real.sqrt (σ i))).congr_deriv (by rw [hprod i hi t]; ring)⟩
  · have hf₁ : θt₁ i = fun τ ↦ (Real.sqrt (σ i))⁻¹ * (Real.sqrt (σ i) * θt₁ i τ) :=
      funext fun τ ↦ (inv_mul_cancel_left₀ hs_ne (θt₁ i τ)).symm
    have hf₂ : θt₂ i = fun τ ↦ (Real.sqrt (σ i))⁻¹ * (Real.sqrt (σ i) * θt₂ i τ) :=
      funext fun τ ↦ (inv_mul_cancel_left₀ hs_ne (θt₂ i τ)).symm
    refine ⟨?_, ?_⟩
    · rw [hf₁]
      exact (hd₁.const_mul (Real.sqrt (σ i))⁻¹).congr_deriv
        (by rw [hprod i hi t]; field_simp [hs_ne])
    · rw [hf₂]
      exact (hd₂.const_mul (Real.sqrt (σ i))⁻¹).congr_deriv
        (by rw [hprod i hi t]; field_simp [hs_ne])

/-! ### 4. Multi-Layer MSE Gradients, Expected Dynamics, and Diagonal Decoupling -/

private lemma suffixMatrix_of_lt {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k ≤ L) (hlt : k < L) :
    suffixMatrix W k hk = suffixMatrix W (k + 1) hlt * W ⟨k, hlt⟩ := by
  with_unfolding_all
    refine (WellFounded.Nat.fix_eq
      (motive := fun x : (n : ℕ) ×' n ≤ L ↦ Matrix (Fin (dims L)) (Fin (dims x.1)) ℝ)
      _ _ ⟨k, hk⟩).trans ?_
    exact dite_eq_left hlt

private lemma suffixMatrix_self {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) (hk : L ≤ L) :
    suffixMatrix W L hk = 1 := by
  with_unfolding_all
    refine (WellFounded.Nat.fix_eq
      (motive := fun x : (n : ℕ) ×' n ≤ L ↦ Matrix (Fin (dims L)) (Fin (dims x.1)) ℝ)
      _ _ ⟨L, hk⟩).trans ?_
    exact dite_eq_right (lt_irrefl L)

private lemma multiLayerPredict_eq_toLp {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    multiLayerPredict W x = WithLp.toLp 2 ((netMatrix W).mulVec x.ofLp) := by
  ext i
  exact multiLayerPredict_apply W x i

/-- Factoring the end-to-end linear network matrix `W_{[1:L]}` into suffix and prefix products
`W_{[k+1:L]} W_{[1:k]}` at any split index `k ≤ L`. -/
theorem prefixMatrix_mul_suffixMatrix {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k ≤ L) :
    suffixMatrix W k hk * prefixMatrix W k hk = netMatrix W := by
  by_cases hlt : k < L
  · rw [suffixMatrix_of_lt W k hk hlt, Matrix.mul_assoc]
    have hpref : W ⟨k, hlt⟩ * prefixMatrix W k hk = prefixMatrix W (k + 1) hlt := rfl
    rw [hpref]
    exact prefixMatrix_mul_suffixMatrix W (k + 1) hlt
  · have heq : k = L := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
    subst heq
    rw [suffixMatrix_self W hk, Matrix.one_mul, netMatrix_def]
termination_by L - k

private lemma prefixMatrix_update_of_le {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ r : Fin L, Matrix (Fin (dims (r.val + 1))) (Fin (dims r.val)) ℝ)
    (ℓ : Fin L) (M' : Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k ≤ L) (hkℓ : k ≤ ℓ.val) :
    prefixMatrix (Function.update W ℓ M') k hk = prefixMatrix W k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [prefixMatrix_succ]
      have hne : (⟨k, Nat.lt_of_succ_le hk⟩ : Fin L) ≠ ℓ := by
        intro heq
        have : k = ℓ.val := congrArg Fin.val heq
        omega
      rw [Function.update_of_ne hne, ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkℓ)]

private lemma suffixMatrix_update_of_gt {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ r : Fin L, Matrix (Fin (dims (r.val + 1))) (Fin (dims r.val)) ℝ)
    (ℓ : Fin L) (M' : Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k ≤ L) (hℓk : ℓ.val < k) :
    suffixMatrix (Function.update W ℓ M') k hk = suffixMatrix W k hk := by
  by_cases hlt : k < L
  · have hne : (⟨k, hlt⟩ : Fin L) ≠ ℓ := by
      intro heq
      have : k = ℓ.val := congrArg Fin.val heq
      omega
    rw [suffixMatrix_of_lt _ k hk hlt, suffixMatrix_of_lt W k hk hlt, Function.update_of_ne hne,
      suffixMatrix_update_of_gt W ℓ M' (k + 1) hlt (Nat.lt_succ_of_lt hℓk)]
  · have heq : k = L := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
    subst heq
    rw [suffixMatrix_self _ hk, suffixMatrix_self W hk]
termination_by L - k

private lemma netMatrix_update {L : ℕ} {dims : ℕ → ℕ}
    (W : ∀ r : Fin L, Matrix (Fin (dims (r.val + 1))) (Fin (dims r.val)) ℝ)
    (ℓ : Fin L) (M' : Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    netMatrix (Function.update W ℓ M') =
      suffixMatrix W (ℓ.val + 1) ℓ.isLt * M' * prefixMatrix W ℓ.val ℓ.isLt.le := by
  rw [← prefixMatrix_mul_suffixMatrix (Function.update W ℓ M') (ℓ.val + 1) ℓ.isLt,
    suffixMatrix_update_of_gt W ℓ M' (ℓ.val + 1) ℓ.isLt (Nat.lt_succ_self ℓ.val),
    prefixMatrix_succ]
  have hval : Function.update W ℓ M' ⟨ℓ.val, Nat.lt_of_succ_le ℓ.isLt⟩ = M' :=
    Function.update_self ℓ M' W
  rw [hval, prefixMatrix_update_of_le W ℓ M' ℓ.val ℓ.isLt.le le_rfl, ← Matrix.mul_assoc]

/-- Directional derivative of the `L`-layer population MSE loss with respect to a perturbation
`ΔW` of layer `ℓ`. -/
theorem mseLossMulti_hasDerivAt {L : ℕ} {dims : ℕ → ℕ}
    {μ : Measure (SamplePair (dims 0) (dims L))}
    (hμ : hasFiniteSecondMoments μ)
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (ℓ : Fin L) (ΔW : Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    HasDerivAt (fun t : ℝ ↦ mseLossMulti μ (Function.update W ℓ (W ℓ + t • ΔW)))
      (-((((suffixMatrix W (ℓ.val + 1) ℓ.isLt)ᵀ *
          (sigmaXY μ - netMatrix W * sigmaXX μ) *
          (prefixMatrix W ℓ.val ℓ.isLt.le)ᵀ)ᵀ * ΔW).trace)) 0 := by
  let S := suffixMatrix W (ℓ.val + 1) ℓ.isLt
  let P := prefixMatrix W ℓ.val ℓ.isLt.le
  have hbase := linearMSE_hasDerivAt hμ (netMatrix W) (S * ΔW * P)
  have hnet₀ : netMatrix W = S * W ℓ * P := by
    have hself := netMatrix_update W ℓ (W ℓ)
    rw [Function.update_eq_self] at hself
    exact hself
  have hfun : (fun t : ℝ ↦ mseLossMulti μ (Function.update W ℓ (W ℓ + t • ΔW))) =
      fun t : ℝ ↦
        (1 / 2 : ℝ) * ∫ p,
          ‖p.2 - WithLp.toLp 2 ((netMatrix W + t • (S * ΔW * P)).mulVec p.1.ofLp)‖ ^ 2 ∂μ := by
    ext t
    simp only [mseLossMulti_def, multiLayerPredict_eq_toLp]
    have hupd : netMatrix (Function.update W ℓ (W ℓ + t • ΔW)) =
        netMatrix W + t • (S * ΔW * P) := by
      rw [netMatrix_update, hnet₀]
      change S * (W ℓ + t • ΔW) * P = S * W ℓ * P + t • (S * ΔW * P)
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hupd]
  have htr : ((sigmaXY μ - netMatrix W * sigmaXX μ)ᵀ * (S * ΔW * P)).trace =
      (((Sᵀ * (sigmaXY μ - netMatrix W * sigmaXX μ) * Pᵀ)ᵀ * ΔW).trace) := by
    let E := sigmaXY μ - netMatrix W * sigmaXX μ
    calc (Eᵀ * (S * ΔW * P)).trace
        = ((Eᵀ * S * ΔW) * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * (Eᵀ * S * ΔW)).trace := Matrix.trace_mul_comm _ _
      _ = (((Sᵀ * E * Pᵀ)ᵀ) * ΔW).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hfun, ← htr]
  exact hbase

/-- Expected single-sample Feedback Alignment drift for layer `ℓ` of an `L`-layer linear network
equals `M_ℓ (Σ_xy - W_{[1:L]} Σ_xx) W_{[1:ℓ-1]}ᵀ`. -/
theorem prop_fa_dyn_multi {L : ℕ} {dims : ℕ → ℕ}
    {μ : Measure (SamplePair (dims 0) (dims L))}
    (hμ : hasFiniteSecondMoments μ)
    (M : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims L)) ℝ)
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (ℓ : Fin L) :
    matrixExpectation μ (faSampleDriftMulti M W ℓ) =
      M ℓ * (sigmaXY μ - netMatrix W * sigmaXX μ) *
        (prefixMatrix W ℓ.val ℓ.isLt.le)ᵀ := by
  have h := matrixExpectation_neg_mul_vecMulVec hμ (M ℓ) (netMatrix W)
    (prefixMatrix W ℓ.val ℓ.isLt.le)
  have hfun : faSampleDriftMulti M W ℓ =
      fun p ↦ -(M ℓ * Matrix.vecMulVec
        ((netMatrix W).mulVec p.1.ofLp - p.2.ofLp)
        ((prefixMatrix W ℓ.val ℓ.isLt.le).mulVec p.1.ofLp)) := by
    ext p i j
    simp only [faSampleDriftMulti_def, multiLayerPredict_eq_toLp]
    rfl
  rw [hfun, h]

/-- Solution predicate for the continuous-time `L`-layer matrix Feedback Alignment ODE system on
`[0, ∞)`: `W_ℓ'(t) = M_ℓ (Σ_xy - W_{[1:L]}(t) Σ_xx) W_{[1:ℓ-1]}(t)ᵀ` for every layer `ℓ`. -/
@[expose] def isMultiLayerMatrixFASol {L : ℕ} {dims : ℕ → ℕ}
    (Sigma_xx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (Sigma_xy : Matrix (Fin (dims L)) (Fin (dims 0)) ℝ)
    (M : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims L)) ℝ)
    (W : ∀ ℓ : Fin L, ℝ → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    Prop :=
  ∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L,
    hasMatrixDerivWithinAt (W ℓ)
      (M ℓ * (Sigma_xy - netMatrix (fun r ↦ W r t) * Sigma_xx) *
        (prefixMatrix (fun r ↦ W r t) ℓ.val ℓ.isLt.le)ᵀ)
      (Ici 0) t

private lemma prefixMatrix_svd_pos {L : ℕ} {dims dims' : ℕ → ℕ}
    (R : ∀ k, Matrix (Fin (dims k)) (Fin (dims' k)) ℝ)
    (hR : ∀ k ≤ L, (R k)ᵀ * R k = 1)
    (W : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (Wt : ∀ ℓ : Fin L, Matrix (Fin (dims' (ℓ.val + 1))) (Fin (dims' ℓ.val)) ℝ)
    (hW : ∀ ℓ : Fin L, W ℓ = R (ℓ.val + 1) * Wt ℓ * (R ℓ.val)ᵀ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    prefixMatrix W k hkL = R k * prefixMatrix Wt k hkL * (R 0)ᵀ := by
  induction k with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          simp only [prefixMatrix_succ, prefixMatrix_zero, Matrix.mul_one]
          exact hW ⟨0, hkL⟩
      | succ n =>
          rw [prefixMatrix_succ W, prefixMatrix_succ Wt, hW ⟨n + 1, hkL⟩,
            ih (Nat.succ_pos n) (Nat.le_of_succ_le hkL)]
          exact sandwich_mul (hR (n + 1) (Nat.le_of_succ_le hkL)) (R (n + 2))
            (Wt ⟨n + 1, hkL⟩) (prefixMatrix Wt (n + 1) (Nat.le_of_succ_le hkL)) (R 0)

/-- Left-orthogonal spectral change of variables for the `L`-layer matrix FA ODE: under
`R_kᵀ R_k = I` for `0 ≤ k ≤ L`, `Σ_xx = R_0 Λ_xx R_0ᵀ`, `Σ_xy = R_L Λ_xy R_0ᵀ`,
`M_ℓ = R_{ℓ+1} D_ℓ R_Lᵀ`, and `W_ℓ(t) = R_{ℓ+1} W̃_ℓ(t) R_ℓᵀ`, the trajectory `W` solves the
original `L`-layer FA system if and only if `W̃` solves the reduced `L`-layer FA system. -/
theorem multiLayer_svd_change_of_vars {L : ℕ} {dims dims' : ℕ → ℕ}
    (R : ∀ k, Matrix (Fin (dims k)) (Fin (dims' k)) ℝ)
    (hR : ∀ k ≤ L, (R k)ᵀ * R k = 1)
    {Sigma_xx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ}
    {Lambda_xx : Matrix (Fin (dims' 0)) (Fin (dims' 0)) ℝ}
    {Sigma_xy : Matrix (Fin (dims L)) (Fin (dims 0)) ℝ}
    {Lambda_xy : Matrix (Fin (dims' L)) (Fin (dims' 0)) ℝ}
    {M : ∀ ℓ : Fin L, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims L)) ℝ}
    {D : ∀ ℓ : Fin L, Matrix (Fin (dims' (ℓ.val + 1))) (Fin (dims' L)) ℝ}
    {W : ∀ ℓ : Fin L, ℝ → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ}
    {Wt : ∀ ℓ : Fin L, ℝ → Matrix (Fin (dims' (ℓ.val + 1))) (Fin (dims' ℓ.val)) ℝ}
    (hSxx : Sigma_xx = R 0 * Lambda_xx * (R 0)ᵀ)
    (hSxy : Sigma_xy = R L * Lambda_xy * (R 0)ᵀ)
    (hM : ∀ ℓ : Fin L, M ℓ = R (ℓ.val + 1) * D ℓ * (R L)ᵀ)
    (hW : ∀ ℓ : Fin L, ∀ t, W ℓ t = R (ℓ.val + 1) * Wt ℓ t * (R ℓ.val)ᵀ) :
    isMultiLayerMatrixFASol Sigma_xx Sigma_xy M W ↔
      isMultiLayerMatrixFASol Lambda_xx Lambda_xy D Wt := by
  dsimp only [isMultiLayerMatrixFASol]
  cases L with
  | zero =>
      exact ⟨fun _ _ _ ℓ ↦ Fin.elim0 ℓ, fun _ _ _ ℓ ↦ Fin.elim0 ℓ⟩
  | succ m =>
      have herr : ∀ t,
          Sigma_xy - netMatrix (fun r ↦ W r t) * Sigma_xx =
            R (m + 1) * (Lambda_xy - netMatrix (fun r ↦ Wt r t) * Lambda_xx) * (R 0)ᵀ := by
        intro t
        have hnet : netMatrix (fun r ↦ W r t) =
            R (m + 1) * netMatrix (fun r ↦ Wt r t) * (R 0)ᵀ := by
          rw [netMatrix_def, netMatrix_def]
          exact prefixMatrix_svd_pos R hR (fun r ↦ W r t) (fun r ↦ Wt r t)
            (fun r ↦ hW r t) (Nat.succ_pos m) le_rfl
        rw [hSxy, hnet, hSxx, sandwich_mul (hR 0 (Nat.zero_le (m + 1))) (R (m + 1))
          (netMatrix (fun r ↦ Wt r t)) Lambda_xx (R 0), ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hrhs : ∀ (t : ℝ) (ℓ : Fin (m + 1)),
          M ℓ * (Sigma_xy - netMatrix (fun r ↦ W r t) * Sigma_xx) *
              (prefixMatrix (fun r ↦ W r t) ℓ.val ℓ.isLt.le)ᵀ =
            R (ℓ.val + 1) *
              (D ℓ * (Lambda_xy - netMatrix (fun r ↦ Wt r t) * Lambda_xx) *
                (prefixMatrix (fun r ↦ Wt r t) ℓ.val ℓ.isLt.le)ᵀ) *
              (R ℓ.val)ᵀ := by
        intro t ℓ
        have hleft : M ℓ * (Sigma_xy - netMatrix (fun r ↦ W r t) * Sigma_xx) =
            R (ℓ.val + 1) * (D ℓ * (Lambda_xy - netMatrix (fun r ↦ Wt r t) * Lambda_xx)) *
              (R 0)ᵀ := by
          rw [hM ℓ, herr t]
          exact sandwich_mul (hR (m + 1) le_rfl) (R (ℓ.val + 1)) (D ℓ) _ (R 0)
        rw [hleft]
        rcases ℓ with ⟨k, hk⟩
        cases k with
        | zero =>
            simp only [prefixMatrix_zero, Matrix.transpose_one, Matrix.mul_one]
        | succ j =>
            have hp := prefixMatrix_svd_pos R hR (fun r ↦ W r t) (fun r ↦ Wt r t)
              (fun r ↦ hW r t) (Nat.succ_pos j) hk.le
            have htr : (prefixMatrix (fun r ↦ W r t) (j + 1) hk.le)ᵀ =
                R 0 * (prefixMatrix (fun r ↦ Wt r t) (j + 1) hk.le)ᵀ * (R (j + 1))ᵀ := by
              rw [hp]
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
            rw [htr]
            exact sandwich_mul (hR 0 (Nat.zero_le (m + 1))) (R (j + 2))
              (D ⟨j + 1, hk⟩ * (Lambda_xy - netMatrix (fun r ↦ Wt r t) * Lambda_xx))
              (prefixMatrix (fun r ↦ Wt r t) (j + 1) hk.le)ᵀ (R (j + 1))
      refine forall₂_congr fun t _ ↦ forall_congr' fun ℓ ↦ ?_
      rw [hrhs t ℓ,
        hasMatrixDerivWithinAt_left_orth_iff (hR (ℓ.val + 1) ℓ.isLt) (hR ℓ.val ℓ.isLt.le) (hW ℓ)]

/-- Minimum width `min_{0 ≤ r ≤ L} dims r` across all input, hidden, and output layers of an
`L`-layer linear network. -/
def minLayerDim (L : ℕ) (dims : ℕ → ℕ) : ℕ :=
  (Finset.range (L + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L)⟩ dims

lemma lt_minLayerDim_iff {L : ℕ} {dims : ℕ → ℕ} {i : ℕ} :
    i < minLayerDim L dims ↔ ∀ r ≤ L, i < dims r := by
  refine (Finset.lt_inf'_iff ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L)⟩).trans ?_
  exact ⟨fun h r hr ↦ h r (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)),
    fun h r hr ↦ h r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))⟩

private lemma prefixMatrix_rectDiag {L : ℕ} {dims : ℕ → ℕ}
    (θ : ℕ → Fin L → ℝ) (k : ℕ) (hk : k ≤ L) :
    prefixMatrix
        (fun r : Fin L ↦ rectDiag (dims (r.val + 1)) (dims r.val) (fun i ↦ θ i r)) k hk =
      rectDiag (dims k) (dims 0) (fun i ↦
        if i < minLayerDim k dims then
          ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.val < k), θ i j
        else 0) := by
  induction k with
  | zero =>
      ext a b
      simp only [prefixMatrix_zero, Matrix.one_apply, rectDiag_apply, Fin.ext_iff]
      by_cases hab : (a : ℕ) = (b : ℕ)
      · have hb0 : (b : ℕ) < minLayerDim 0 dims :=
          lt_minLayerDim_iff.mpr fun r hr ↦ (Nat.le_zero.mp hr) ▸ b.isLt
        have hemp : Finset.univ.filter (fun j : Fin L ↦ j.val < 0) = ∅ := by
          ext j
          simp
        simp only [hab, hb0, hemp, Finset.prod_empty, ↓reduceIte]
      · simp only [hab, ↓reduceIte]
  | succ m ih =>
      simp only [prefixMatrix_succ]
      rw [ih (Nat.le_of_succ_le hk), rectDiag_mul_rectDiag]
      ext a b
      simp only [rectDiag_apply]
      by_cases hab : (a : ℕ) = (b : ℕ)
      · simp only [hab, ↓reduceIte]
        by_cases hbm : (b : ℕ) < minLayerDim (m + 1) dims
        · have hall := lt_minLayerDim_iff.mp hbm
          have ham : (b : ℕ) < dims m := hall m (Nat.le_succ m)
          have hbm' : (b : ℕ) < minLayerDim m dims :=
            lt_minLayerDim_iff.mpr fun r hr ↦ hall r (Nat.le_succ_of_le hr)
          simp only [ham, hbm', hbm, ↓reduceIte]
          let j₀ : Fin L := ⟨m, Nat.lt_of_succ_le hk⟩
          have hfilt : Finset.univ.filter (fun j : Fin L ↦ j.val < m + 1) =
              insert j₀ (Finset.univ.filter (fun j : Fin L ↦ j.val < m)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
            · by_cases hjm : j.val = m
              · exact Or.inl (Fin.ext hjm)
              · exact Or.inr (by omega)
            · rcases hj with rfl | hjm
              · exact Nat.lt_succ_self m
              · exact Nat.lt_succ_of_lt hjm
          have hnotmem : j₀ ∉ Finset.univ.filter (fun j : Fin L ↦ j.val < m) := by simp [j₀]
          rw [hfilt, Finset.prod_insert hnotmem]
        · simp only [hbm, ↓reduceIte]
          by_cases ham : (b : ℕ) < dims m
          · have hnbm : ¬ (b : ℕ) < minLayerDim m dims := by
              intro hm
              apply hbm
              rw [lt_minLayerDim_iff] at hm ⊢
              intro r hr
              rcases Nat.of_le_succ hr with hrm | rfl
              · exact hm r hrm
              · exact hab ▸ a.isLt
            simp only [ham, hnbm, ↓reduceIte, mul_zero]
          · simp only [ham, ↓reduceIte]
      · simp only [hab, ↓reduceIte]

private lemma multiLayer_diag_ode_iff {L : ℕ} {dims : ℕ → ℕ}
    (σ lam : ℕ → ℝ) (d₀ : ℕ → Fin (L - 1) → ℝ) (θt : ℕ → Fin L → ℝ → ℝ)
    {Wt : ∀ ℓ : Fin L, ℝ → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ}
    (hW : ∀ ℓ : Fin L, ∀ t, Wt ℓ t =
      rectDiag (dims (ℓ.val + 1)) (dims ℓ.val) (fun i ↦ θt i ℓ t)) :
    isMultiLayerMatrixFASol (rectDiag (dims 0) (dims 0) σ)
      (rectDiag (dims L) (dims 0) lam)
      (fun ℓ ↦ rectDiag (dims (ℓ.val + 1)) (dims L) (fun i ↦ faLayerConst (d₀ i) ℓ)) Wt ↔
      (∀ i < minLayerDim L dims, ∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L,
        HasDerivWithinAt (θt i ℓ)
          (faLayerConst (d₀ i) ℓ * (lam i - (∏ j : Fin L, θt i j t) * σ i) *
            ∏ j ∈ Finset.univ.filter (· < ℓ), θt i j t)
          (Ici 0) t) ∧
      (∀ ℓ : Fin L, ∀ i, minLayerDim L dims ≤ i → i < min (dims (ℓ.val + 1)) (dims ℓ.val) →
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt (θt i ℓ)
            (if i < dims L ∧ i < minLayerDim ℓ.val dims then
              faLayerConst (d₀ i) ℓ * lam i * ∏ j ∈ Finset.univ.filter (· < ℓ), θt i j t
            else 0)
            (Ici 0) t) := by
  have hW' (ℓ : Fin L) :
      Wt ℓ = fun t ↦ rectDiag (dims (ℓ.val + 1)) (dims ℓ.val) (fun i ↦ θt i ℓ t) :=
    funext (hW ℓ)
  have hrhs : ∀ (t : ℝ) (ℓ : Fin L),
      rectDiag (dims (ℓ.val + 1)) (dims L) (fun i ↦ faLayerConst (d₀ i) ℓ) *
          (rectDiag (dims L) (dims 0) lam -
            netMatrix (fun r ↦ Wt r t) * rectDiag (dims 0) (dims 0) σ) *
          (prefixMatrix (fun r ↦ Wt r t) ℓ.val ℓ.isLt.le)ᵀ =
        rectDiag (dims (ℓ.val + 1)) (dims ℓ.val) (fun i ↦
          if i < minLayerDim L dims then
            faLayerConst (d₀ i) ℓ * (lam i - (∏ j : Fin L, θt i j t) * σ i) *
              ∏ j ∈ Finset.univ.filter (· < ℓ), θt i j t
          else if i < dims L ∧ i < minLayerDim ℓ.val dims then
            faLayerConst (d₀ i) ℓ * lam i * ∏ j ∈ Finset.univ.filter (· < ℓ), θt i j t
          else 0) := by
    intro t ℓ
    have hfilt : Finset.univ.filter (fun j : Fin L ↦ j.val < L) = Finset.univ := by ext j; simp
    have hfun : (fun r : Fin L ↦ Wt r t) = fun r ↦
        rectDiag (dims (r.val + 1)) (dims r.val) (fun i ↦ θt i r t) := funext fun r ↦ hW r t
    rw [netMatrix_def, hfun, prefixMatrix_rectDiag (fun k r ↦ θt k r t) L le_rfl,
      prefixMatrix_rectDiag (fun k r ↦ θt k r t) ℓ.val ℓ.isLt.le, hfilt, rectDiag_transpose,
      rectDiag_mul_rectDiag, rectDiag_sub_rectDiag, rectDiag_mul_rectDiag, rectDiag_mul_rectDiag]
    congr 1; ext i
    by_cases hiL : i < minLayerDim L dims
    · have hi0 := lt_minLayerDim_iff.mp hiL 0 (Nat.zero_le L)
      have hidL := lt_minLayerDim_iff.mp hiL L le_rfl
      have hiℓ : i < minLayerDim ℓ.val dims :=
        lt_minLayerDim_iff.mpr fun r hr ↦ lt_minLayerDim_iff.mp hiL r (hr.trans ℓ.isLt.le)
      simp only [hiL, hi0, hidL, hiℓ, ↓reduceIte]; rfl
    · by_cases hiℓ : i < minLayerDim ℓ.val dims
      · have hi0 := lt_minLayerDim_iff.mp hiℓ 0 (Nat.zero_le ℓ.val)
        by_cases hidL : i < dims L <;> simp [hiL, hi0, hiℓ, hidL]
      · simp [hiL, hiℓ]
  dsimp only [isMultiLayerMatrixFASol]
  simp_rw [hrhs, hW', hasMatrixDerivWithinAt_rectDiag_iff]
  refine ⟨fun hsol ↦ ⟨fun i hi t ht ℓ ↦ ?_, fun ℓ i hge hlt t ht ↦ ?_⟩,
      fun ⟨hmain, hex⟩ t ht ℓ i hlt ↦ ?_⟩
  · have hd := hsol t ht ℓ i (Nat.lt_min.mpr
      ⟨lt_minLayerDim_iff.mp hi _ ℓ.isLt, lt_minLayerDim_iff.mp hi _ ℓ.isLt.le⟩)
    simp only [hi, ↓reduceIte] at hd; exact hd
  · have hd := hsol t ht ℓ i hlt
    simp only [Nat.not_lt.mpr hge, ↓reduceIte] at hd; exact hd
  · by_cases hi : i < minLayerDim L dims
    · simp only [hi, ↓reduceIte]; exact hmain i hi t ht ℓ
    · simp only [hi, ↓reduceIte]; exact hex ℓ i (Nat.not_lt.mp hi) hlt t ht

/-- Diagonal decoupling of the isotropic (`Λ_xx = I`) `L`-layer matrix FA ODE: diagonal weight
trajectories `W̃` solve the matrix FA ODE if and only if the first `minLayerDim L dims` diagonal
modes each satisfy the `L`-layer scalar FA system `isMultiLayerFASol (d₀ i) (lam i) (θ̃ i)` and
all remaining diagonal entries satisfy their decoupled (linear or zero) ODEs on `[0, ∞)`. -/
theorem multiLayer_diag_decoupling_isotropic {L : ℕ} {dims : ℕ → ℕ}
    (lam : ℕ → ℝ) (d₀ : ℕ → Fin (L - 1) → ℝ) (θt : ℕ → Fin L → ℝ → ℝ)
    {Wt : ∀ ℓ : Fin L, ℝ → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ}
    (hW : ∀ ℓ : Fin L, ∀ t, Wt ℓ t =
      rectDiag (dims (ℓ.val + 1)) (dims ℓ.val) (fun i ↦ θt i ℓ t)) :
    isMultiLayerMatrixFASol 1 (rectDiag (dims L) (dims 0) lam)
      (fun ℓ ↦ rectDiag (dims (ℓ.val + 1)) (dims L) (fun i ↦ faLayerConst (d₀ i) ℓ)) Wt ↔
      (∀ i < minLayerDim L dims, isMultiLayerFASol (d₀ i) (lam i) (θt i)) ∧
      (∀ ℓ : Fin L, ∀ i, minLayerDim L dims ≤ i → i < min (dims (ℓ.val + 1)) (dims ℓ.val) →
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt (θt i ℓ)
            (if i < dims L ∧ i < minLayerDim ℓ.val dims then
              faLayerConst (d₀ i) ℓ * lam i * ∏ j ∈ Finset.univ.filter (· < ℓ), θt i j t
            else 0)
            (Ici 0) t) := by
  rw [← rectDiag_one (dims 0), multiLayer_diag_ode_iff (fun _ ↦ 1) lam d₀ θt hW]
  refine and_congr (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_) Iff.rfl
  rw [isMultiLayerFASol_def]
  simp only [mul_one]

/-- Rescaled layerwise scalar trajectory `θ_ℓ` for positive input variance `σ > 0` (`2 ≤ L`),
multiplying the first layer `ℓ = 0` and top layer `ℓ = L - 1` by `√σ` while keeping intermediate
layers unchanged. -/
noncomputable def rescaledLayerTrajectory {L : ℕ} (σ : ℝ) (θt : Fin L → ℝ → ℝ) :
    Fin L → ℝ → ℝ :=
  fun ℓ t ↦ if ℓ.val = 0 ∨ ℓ.val = L - 1 then Real.sqrt σ * θt ℓ t else θt ℓ t

/-- Entrywise evaluation of `rescaledLayerTrajectory`. -/
lemma rescaledLayerTrajectory_apply {L : ℕ} (σ : ℝ) (θt : Fin L → ℝ → ℝ) (ℓ : Fin L) (t : ℝ) :
    rescaledLayerTrajectory σ θt ℓ t =
      if ℓ.val = 0 ∨ ℓ.val = L - 1 then Real.sqrt σ * θt ℓ t else θt ℓ t := by
  rfl

/-- First-layer (`ℓ = 0`) value of `rescaledLayerTrajectory`. -/
lemma rescaledLayerTrajectory_zero {L : ℕ} (σ : ℝ) (θt : Fin L → ℝ → ℝ) {ℓ : Fin L}
    (h : ℓ.val = 0) (t : ℝ) :
    rescaledLayerTrajectory σ θt ℓ t = Real.sqrt σ * θt ℓ t := by
  simp [rescaledLayerTrajectory_apply, h]

/-- Top-layer (`ℓ = L - 1`) value of `rescaledLayerTrajectory`. -/
lemma rescaledLayerTrajectory_last {L : ℕ} (σ : ℝ) (θt : Fin L → ℝ → ℝ) {ℓ : Fin L}
    (h : ℓ.val = L - 1) (t : ℝ) :
    rescaledLayerTrajectory σ θt ℓ t = Real.sqrt σ * θt ℓ t := by
  simp [rescaledLayerTrajectory_apply, h]

/-- Intermediate-layer (`0 < ℓ < L - 1`) value of `rescaledLayerTrajectory`. -/
lemma rescaledLayerTrajectory_mid {L : ℕ} (σ : ℝ) (θt : Fin L → ℝ → ℝ) {ℓ : Fin L}
    (h0 : ℓ.val ≠ 0) (hL : ℓ.val ≠ L - 1) (t : ℝ) :
    rescaledLayerTrajectory σ θt ℓ t = θt ℓ t := by
  simp [rescaledLayerTrajectory_apply, h0, hL]

/-- Rescaled hidden-layer FA constants `d'_ℓ` (`ℓ < L - 1`) for positive input variance `σ > 0`,
given by `d'_0 = √σ d_0` and `d'_ℓ = d_ℓ / √σ` for `1 ≤ ℓ < L - 1`. -/
noncomputable def rescaledLayerFAConst {L : ℕ} (σ : ℝ) (d₀ : Fin (L - 1) → ℝ) :
    Fin (L - 1) → ℝ :=
  fun r ↦ if r.val = 0 then Real.sqrt σ * d₀ r else d₀ r / Real.sqrt σ

/-- Entrywise evaluation of `rescaledLayerFAConst`. -/
lemma rescaledLayerFAConst_apply {L : ℕ} (σ : ℝ) (d₀ : Fin (L - 1) → ℝ) (r : Fin (L - 1)) :
    rescaledLayerFAConst σ d₀ r =
      if r.val = 0 then Real.sqrt σ * d₀ r else d₀ r / Real.sqrt σ := by
  rfl

/-- First-layer (`r = 0`) value of `rescaledLayerFAConst`. -/
lemma rescaledLayerFAConst_zero {L : ℕ} (σ : ℝ) (d₀ : Fin (L - 1) → ℝ) {r : Fin (L - 1)}
    (h : r.val = 0) :
    rescaledLayerFAConst σ d₀ r = Real.sqrt σ * d₀ r := by
  simp [rescaledLayerFAConst_apply, h]

/-- Higher hidden-layer (`r ≠ 0`) value of `rescaledLayerFAConst`. -/
lemma rescaledLayerFAConst_of_ne_zero {L : ℕ} (σ : ℝ) (d₀ : Fin (L - 1) → ℝ) {r : Fin (L - 1)}
    (h : r.val ≠ 0) :
    rescaledLayerFAConst σ d₀ r = d₀ r / Real.sqrt σ := by
  simp [rescaledLayerFAConst_apply, h]

private lemma rescaledLayerTrajectory_prod {L : ℕ} (hL : 2 ≤ L) {σ : ℝ} (hσ : 0 < σ)
    (θ : Fin L → ℝ → ℝ) (t : ℝ) :
    (∏ j : Fin L, rescaledLayerTrajectory σ θ j t) = σ * ∏ j : Fin L, θ j t := by
  let j₀ : Fin L := ⟨0, by omega⟩
  let jL : Fin L := ⟨L - 1, by omega⟩
  have hjne : jL ∈ (Finset.univ : Finset (Fin L)).erase j₀ :=
    Finset.mem_erase.mpr ⟨fun h ↦ by simp only [Fin.ext_iff, jL, j₀] at h; omega,
      Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), ← Finset.mul_prod_erase _ _ hjne,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ θ j t) (Finset.mem_univ j₀),
    ← Finset.mul_prod_erase _ (fun j ↦ θ j t) hjne]
  have hrest : (∏ j ∈ (Finset.univ.erase j₀).erase jL, rescaledLayerTrajectory σ θ j t) =
      ∏ j ∈ (Finset.univ.erase j₀).erase jL, θ j t :=
    Finset.prod_congr rfl fun j hj ↦ by
      have h1 : j.val ≠ 0 :=
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
      have h2 : j.val ≠ L - 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp only [rescaledLayerTrajectory_apply, h1, h2, or_self, ↓reduceIte]
  rw [hrest]
  simp only [rescaledLayerTrajectory_apply, j₀, jL, true_or, or_true, ↓reduceIte]
  have hsq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt (le_of_lt hσ)
  linear_combination (θ j₀ t * (θ jL t * ∏ j ∈ (Finset.univ.erase j₀).erase jL, θ j t)) * hsq

private lemma rescaledLayerTrajectory_prefix_prod {L : ℕ} (hL : 2 ≤ L) (σ : ℝ)
    (θ : Fin L → ℝ → ℝ) (t : ℝ) {k : Fin L} (hk0 : 0 < k.val) :
    (∏ j ∈ Finset.univ.filter (· < k), rescaledLayerTrajectory σ θ j t) =
      Real.sqrt σ * ∏ j ∈ Finset.univ.filter (· < k), θ j t := by
  let j₀ : Fin L := ⟨0, by omega⟩
  have hj₀_mem : j₀ ∈ Finset.univ.filter (· < k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩
  have hrest : (∏ j ∈ (Finset.univ.filter (· < k)).erase j₀,
        rescaledLayerTrajectory σ θ j t) =
      ∏ j ∈ (Finset.univ.filter (· < k)).erase j₀, θ j t :=
    Finset.prod_congr rfl fun j hj ↦ by
      have h1 : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      have h2 : j.val ≠ L - 1 := by
        have := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2; have := k.isLt; omega
      simp only [rescaledLayerTrajectory_apply, h1, h2, or_self, ↓reduceIte]
  rw [← Finset.mul_prod_erase _ _ hj₀_mem, hrest, mul_comm,
    ← Finset.mul_prod_erase _ (fun j ↦ θ j t) hj₀_mem]
  simp only [rescaledLayerTrajectory_apply, j₀, true_or, ↓reduceIte]; ring

private lemma hasDerivWithinAt_const_mul_iff {c : ℝ} (hc : c ≠ 0) {f g : ℝ → ℝ}
    (hg : ∀ τ, g τ = c * f τ) {a b : ℝ} (hab : b = c * a) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt f a s t ↔ HasDerivWithinAt g b s t := by
  subst hab; rw [funext hg]
  refine ⟨fun hd ↦ hd.const_mul c, fun hd ↦ ?_⟩
  have hf : f = fun τ ↦ c⁻¹ * (c * f τ) := funext fun τ ↦ (inv_mul_cancel_left₀ hc (f τ)).symm
  exact hf ▸ (hd.const_mul c⁻¹).congr_deriv (inv_mul_cancel_left₀ hc a)

private lemma rescaledLayerTrajectory_isMultiLayerFASol_iff {L : ℕ} (hL : 2 ≤ L) {σ : ℝ}
    (hσ : 0 < σ) (lam : ℝ) (d₀ : Fin (L - 1) → ℝ) (θ : Fin L → ℝ → ℝ) :
    (∀ t ∈ Ici (0 : ℝ), ∀ ℓ : Fin L,
      HasDerivWithinAt (θ ℓ)
        (faLayerConst d₀ ℓ * (lam - (∏ j : Fin L, θ j t) * σ) *
          ∏ j ∈ Finset.univ.filter (· < ℓ), θ j t)
        (Ici 0) t) ↔
      isMultiLayerFASol (rescaledLayerFAConst σ d₀) lam (rescaledLayerTrajectory σ θ) := by
  rw [isMultiLayerFASol_def]
  refine forall₂_congr fun t _ ↦ forall_congr' fun ℓ ↦ ?_
  have hs_ne : Real.sqrt σ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hσ)
  have hprod := rescaledLayerTrajectory_prod hL hσ θ t
  by_cases h0 : ℓ.val = 0
  · have hlt : ℓ.val < L - 1 := by omega
    have hemp : Finset.univ.filter (· < ℓ) = ∅ := by ext j; simp [Fin.lt_def, h0]
    refine hasDerivWithinAt_const_mul_iff hs_ne
      (fun τ ↦ by simp only [rescaledLayerTrajectory_apply, h0, true_or, ↓reduceIte]) ?_ (Ici 0) t
    simp only [hemp, Finset.prod_empty, mul_one, hprod, faLayerConst_of_lt _ ℓ hlt,
      rescaledLayerFAConst_apply, h0, ↓reduceIte]; ring
  · have hpref := rescaledLayerTrajectory_prefix_prod hL σ θ t (Nat.pos_of_ne_zero h0)
    by_cases hlt : ℓ.val < L - 1
    · rw [show rescaledLayerTrajectory σ θ ℓ = θ ℓ from funext fun τ ↦ by
          simp only [rescaledLayerTrajectory_apply, h0, ne_of_lt hlt, or_self, ↓reduceIte],
        show faLayerConst (rescaledLayerFAConst σ d₀) ℓ *
          (lam - ∏ j : Fin L, rescaledLayerTrajectory σ θ j t) *
          ∏ j ∈ Finset.univ.filter (· < ℓ), rescaledLayerTrajectory σ θ j t =
        faLayerConst d₀ ℓ * (lam - (∏ j : Fin L, θ j t) * σ) *
          ∏ j ∈ Finset.univ.filter (· < ℓ), θ j t from by
        simp only [hpref, hprod, faLayerConst_of_lt _ ℓ hlt, rescaledLayerFAConst_apply,
          h0, ↓reduceIte]
        field_simp [hs_ne]]
    · have heqL : ℓ.val = L - 1 := by have := ℓ.isLt; omega
      refine hasDerivWithinAt_const_mul_iff hs_ne
        (fun τ ↦ by simp only [rescaledLayerTrajectory_apply, heqL, or_true, ↓reduceIte])
        ?_ (Ici 0) t
      simp only [hpref, hprod, faLayerConst_last _ ℓ hlt]; ring

/-- Diagonal decoupling of the `L`-layer (`2 ≤ L`) matrix FA ODE for positive-diagonal input
covariance `Λ_xx = rectDiag (dims 0) (dims 0) σ`: diagonal weight trajectories `W̃` solve the
matrix FA ODE if and only if for every `i < minLayerDim L dims` the rescaled trajectory
`rescaledLayerTrajectory (σ i) (θ̃ i)` satisfies `isMultiLayerFASol` with effective FA constants
`rescaledLayerFAConst (σ i) (d₀ i)` and every remaining diagonal entry satisfies its decoupled
(linear or zero) ODE on `[0, ∞)`, with end-to-end product `∏_j θ_j^i(t) = σ_i ∏_j θ̃_j^i(t)`. -/
theorem multiLayer_diag_decoupling {L : ℕ} (hL : 2 ≤ L) {dims : ℕ → ℕ}
    {σ : ℕ → ℝ} (hσ : ∀ i < minLayerDim L dims, 0 < σ i)
    (lam : ℕ → ℝ) (d₀ : ℕ → Fin (L - 1) → ℝ) (θt : ℕ → Fin L → ℝ → ℝ)
    {Wt : ∀ ℓ : Fin L, ℝ → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ}
    (hW : ∀ ℓ : Fin L, ∀ t, Wt ℓ t =
      rectDiag (dims (ℓ.val + 1)) (dims ℓ.val) (fun i ↦ θt i ℓ t)) :
    (isMultiLayerMatrixFASol (rectDiag (dims 0) (dims 0) σ)
        (rectDiag (dims L) (dims 0) lam)
        (fun ℓ ↦ rectDiag (dims (ℓ.val + 1)) (dims L) (fun i ↦ faLayerConst (d₀ i) ℓ)) Wt ↔
      (∀ i < minLayerDim L dims,
        isMultiLayerFASol (rescaledLayerFAConst (σ i) (d₀ i)) (lam i)
          (rescaledLayerTrajectory (σ i) (θt i))) ∧
      (∀ ℓ : Fin L, ∀ i, minLayerDim L dims ≤ i → i < min (dims (ℓ.val + 1)) (dims ℓ.val) →
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt (θt i ℓ)
            (if i < dims L ∧ i < minLayerDim ℓ.val dims then
              faLayerConst (d₀ i) ℓ * lam i * ∏ j ∈ Finset.univ.filter (· < ℓ), θt i j t
            else 0)
            (Ici 0) t)) ∧
    (∀ i < minLayerDim L dims, ∀ t,
      (∏ j : Fin L, rescaledLayerTrajectory (σ i) (θt i) j t) =
        σ i * ∏ j : Fin L, θt i j t) := by
  refine ⟨?_, fun i hi t ↦ rescaledLayerTrajectory_prod hL (hσ i hi) (θt i) t⟩
  rw [multiLayer_diag_ode_iff σ lam d₀ θt hW]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  exact rescaledLayerTrajectory_isMultiLayerFASol_iff hL (hσ i hi) (lam i) (d₀ i) (θt i)

end Papers.arxiv_2110_10815

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Kindyl King, Uli Walther,
   "The shape of a Gaussian mixture is characterized by the probability density of the distance
   between two samples", arXiv:2111.10834, https://arxiv.org/abs/2111.10834. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Kindyl King, Uli Walther,
"The shape of a Gaussian mixture is characterized by the probability density of the distance
between two samples", arXiv:2111.10834, https://arxiv.org/abs/2111.10834. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Papers.arxiv_2111_10834.EuclideanIdentifiability
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identifiability of Bilinear Gaussian Mixtures and Sharpness Counterexamples

This module formalizes Theorem 4.3 of Boutin, King, and Walther (`arXiv:2111.10834`, Section 4)
for Gaussian mixtures defined with respect to a positive-definite symmetric bilinear form $B$ on
$\mathbb{R}^d$, together with a joint non-vacuity witness for Theorem 4.1 and three explicit
counterexamples documenting boundary conditions in `main.tex`
(see `README.md#formalization-notes`):

- **Bilinear Gaussian mixtures & Theorem 4.3**: `bilinearGramMatrix`,
  `bilinearGramMatrix_posDef`, `bilinearGaussianPDFReal`, `bilinearGaussianMixturePDFReal`,
  `bilinearGaussianMixtureMeasure`, `bilinearSquaredDistanceLaw`,
  `pairwiseBilinearDistanceMultiset`, `HasDistinctBilinearDistances`,
  `IsBilinearDistanceReconstructible`, and `thm_bilinear_gaussian_mixture`.
- **Joint non-vacuity witness**: `exists_nonvacuous_mixture_identifiability_witness`.
- **Boundary-condition counterexamples (`README.md#formalization-notes`)**:
  `exists_bilinear_nonposdef_nonintegrable`, `exists_bilinear_translation_needed`, and
  `exists_three_component_nonidentifiable_equilateral`.
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2111_10834

section BilinearGaussianMixtures

/-- The Gram matrix of a bilinear form `B` on `EuclideanSpace ℝ (Fin d)` with respect to the
standard orthonormal basis `EuclideanSpace.single i 1`. -/
def bilinearGramMatrix {d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦ B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Defining formula for `bilinearGramMatrix`. -/
theorem bilinearGramMatrix_apply {d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    bilinearGramMatrix B i j = B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

private theorem euclideanSpace_eq_sum_single {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ i : Fin d, x i • EuclideanSpace.single i 1 := by
  ext a
  simp [Pi.single_apply]

private theorem bilinForm_eq_dotProduct_mulVec {d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))) (x y : EuclideanSpace ℝ (Fin d)) :
    B x y = dotProduct x.ofLp ((bilinearGramMatrix B) *ᵥ y.ofLp) := by
  conv_lhs => rw [euclideanSpace_eq_sum_single x, euclideanSpace_eq_sum_single y]
  simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec, bilinearGramMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Gram matrix of a symmetric positive-definite bilinear form on `EuclideanSpace ℝ (Fin d)`
is positive definite. -/
theorem bilinearGramMatrix_posDef {d : ℕ}
    {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))}
    (hBsymm : B.IsSymm) (hBpos : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → 0 < B x x) :
    (bilinearGramMatrix B).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, bilinearGramMatrix_apply]
    exact (hBsymm.eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).symm
  · intro v hv
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ v i)
    have hx : x ≠ 0 := by
      intro h0
      apply hv
      ext i
      exact congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i) h0
    simp only [star_trivial]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hinner_sum : (∑ i : Fin d, v.sum fun j xj ↦ v i * bilinearGramMatrix B i j * xj) =
        ∑ i : Fin d, ∑ j : Fin d, v i * bilinearGramMatrix B i j * v j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rw [hinner_sum]
    have hval : B x x =
        ∑ i : Fin d, ∑ j : Fin d, v i * bilinearGramMatrix B i j * v j := by
      rw [bilinForm_eq_dotProduct_mulVec]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [x, WithLp.ofLp_toLp]
      ring
    rw [← hval]
    exact hBpos x hx

/-- The normalized probability density of a single $B$-Gaussian component with mean `μ` on
`EuclideanSpace ℝ (Fin d)` for a positive-definite symmetric bilinear form `B`,
equal to $\sqrt{\det M_B} (2\pi)^{-d/2} \exp(-\frac{1}{2} B(x-\mu, x-\mu))$. -/
def bilinearGaussianPDFReal {d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (μ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (bilinearGramMatrix B).det * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
    Real.exp (-B (x - μ) (x - μ) / 2)

/-- Defining formula for `bilinearGaussianPDFReal`. -/
theorem bilinearGaussianPDFReal_def {d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (μ x : EuclideanSpace ℝ (Fin d)) :
    bilinearGaussianPDFReal B μ x =
      Real.sqrt (bilinearGramMatrix B).det * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        Real.exp (-B (x - μ) (x - μ) / 2) := rfl

/-- The probability density of a finite $B$-Gaussian mixture with simplex weights `p` and
means `m`. -/
def bilinearGaussianMixturePDFReal {k d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (p : StdSimplex ℝ≥0 (Fin k)) (m : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin k, (p.weights i : ℝ) * bilinearGaussianPDFReal B (m i) x

/-- Defining formula for `bilinearGaussianMixturePDFReal`. -/
theorem bilinearGaussianMixturePDFReal_def {k d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (p : StdSimplex ℝ≥0 (Fin k)) (m : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    bilinearGaussianMixturePDFReal B p m x =
      ∑ i : Fin k, (p.weights i : ℝ) * bilinearGaussianPDFReal B (m i) x := rfl

/-- The probability measure on `EuclideanSpace ℝ (Fin d)` with Lebesgue density
`bilinearGaussianMixturePDFReal B p m`. -/
def bilinearGaussianMixtureMeasure {k d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (p : StdSimplex ℝ≥0 (Fin k)) (m : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (bilinearGaussianMixturePDFReal B p m x)

/-- Defining formula for `bilinearGaussianMixtureMeasure`. -/
theorem bilinearGaussianMixtureMeasure_def {k d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (p : StdSimplex ℝ≥0 (Fin k)) (m : Fin k → EuclideanSpace ℝ (Fin d)) :
    bilinearGaussianMixtureMeasure B p m =
      volume.withDensity fun x ↦ ENNReal.ofReal (bilinearGaussianMixturePDFReal B p m x) := rfl

/-- The probability distribution of the squared $B$-distance $\Delta = B(x_1 - x_2, x_1 - x_2)$
for two independent samples drawn from `μ`. -/
def bilinearSquaredDistanceLaw {d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Measure ℝ :=
  (μ.prod μ).map fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    B (q.1 - q.2) (q.1 - q.2)

/-- Defining formula for `bilinearSquaredDistanceLaw`. -/
theorem bilinearSquaredDistanceLaw_def {d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    bilinearSquaredDistanceLaw B μ =
      (μ.prod μ).map fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B (q.1 - q.2) (q.1 - q.2) := rfl

/-- The multiset of unordered pairwise $B$-distances $\sqrt{B(\mu_i - \mu_j, \mu_i - \mu_j)}$
(`i < j`) of a finite point configuration `m : Fin k → EuclideanSpace ℝ (Fin d)`. -/
def pairwiseBilinearDistanceMultiset {k d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (m : Fin k → EuclideanSpace ℝ (Fin d)) : Multiset ℝ :=
  (strictPairs k).val.map fun ij : Fin k × Fin k ↦ Real.sqrt (B (m ij.1 - m ij.2) (m ij.1 - m ij.2))

/-- A point configuration `m` has pairwise distinct $B$-distances if the map
`(i, j) ↦ Real.sqrt (B (m i - m j) (m i - m j))` is injective on `i < j`. -/
def HasDistinctBilinearDistances {k d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (m : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  Set.InjOn (fun ij : Fin k × Fin k ↦ Real.sqrt (B (m ij.1 - m ij.2) (m ij.1 - m ij.2)))
    (strictPairs k : Set (Fin k × Fin k))

/-- A point configuration `m` is reconstructible from its multiset of pairwise $B$-distances if any
configuration `m'` with the same multiset of pairwise $B$-distances is related to `m` by an affine
$B$-isometry `x ↦ g x + v` (`g : B.IsometryEquiv B`, `v : EuclideanSpace ℝ (Fin d)`) and a
permutation `σ : Equiv.Perm (Fin k)`. -/
def IsBilinearDistanceReconstructible {k d : ℕ}
    (B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (m : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ m' : Fin k → EuclideanSpace ℝ (Fin d),
    pairwiseBilinearDistanceMultiset B m = pairwiseBilinearDistanceMultiset B m' →
      ∃ (g : B.IsometryEquiv B) (v : EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin k)),
        ∀ i : Fin k, g (m i) + v = m' (σ i)

private theorem exists_cholesky_coord_equiv {d : ℕ}
    {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))}
    (hBsymm : B.IsSymm) (hBpos : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → 0 < B x x) :
    ∃ (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0),
      |A.det| = Real.sqrt (bilinearGramMatrix B).det ∧
      ∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪Matrix.toEuclideanCLE A hA x, Matrix.toEuclideanCLE A hA y⟫ = B x y := by
  have hMB : (bilinearGramMatrix B).PosDef := bilinearGramMatrix_posDef hBsymm hBpos
  obtain ⟨C, hC⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq hMB
  let A : Matrix (Fin d) (Fin d) ℝ := (C : Matrix (Fin d) (Fin d) ℝ)ᵀ
  have hAtA : Aᵀ * A = bilinearGramMatrix B := by
    dsimp only [A]
    rw [Matrix.transpose_transpose]
    exact hC
  have hAdet_sq : A.det ^ 2 = (bilinearGramMatrix B).det := by
    calc
      A.det ^ 2 = Aᵀ.det * A.det := by rw [sq, Matrix.det_transpose A]
      _ = (Aᵀ * A).det := (Matrix.det_mul Aᵀ A).symm
      _ = (bilinearGramMatrix B).det := by rw [hAtA]
  have hAdet_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hAdet_sq
    exact (ne_of_gt hMB.det_pos) hAdet_sq.symm
  refine ⟨A, hAdet_ne, ?_, ?_⟩
  · rw [← Real.sqrt_sq_eq_abs, hAdet_sq]
  · intro x y
    rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply]
    have hinner_mat :
        ⟪Matrix.toEuclideanLin A x, Matrix.toEuclideanLin A y⟫ =
          ⟪x, Matrix.toEuclideanLin (Aᵀ * A) y⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change ∑ i : Fin d, (A *ᵥ y.ofLp) i * (A *ᵥ x.ofLp) i =
        ∑ i : Fin d, ((Aᵀ * A) *ᵥ y.ofLp) i * x.ofLp i
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))
        (t := (Finset.univ : Finset (Fin d)))]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.transpose_apply]
      ring
    rw [hinner_mat, hAtA, bilinForm_eq_dotProduct_mulVec]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change ∑ i : Fin d, ((bilinearGramMatrix B) *ᵥ y.ofLp) i * x.ofLp i =
      ∑ i : Fin d, x.ofLp i * ((bilinearGramMatrix B) *ᵥ y.ofLp) i
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Theorem 4.3** (Boutin–King–Walther, positive-definite symmetric bilinear form): let $B$ be
a symmetric positive-definite bilinear form on $\mathbb{R}^d$, and let $\rho, \bar{\rho}$ be
normalized $B$-Gaussian mixtures with strictly positive weights $\pi_i, \bar{\pi}_i > 0$. Suppose
that the means $\mu_1, \dots, \mu_k$ have pairwise distinct $B$-distances (`i < j`) and are
reconstructible up to affine $B$-isometries from their multiset of pairwise $B$-distances. If
$\rho$ and $\bar{\rho}$ induce the same squared-$B$-distance distribution, then there exist a
linear $B$-isometry $g \in O(V, B)$ and a translation $v \in V$ such that
$\rho(x) = \bar{\rho}(g(x) + v)$ and $(x \mapsto g(x) + v)_* \mu = \bar{\mu}$. -/
theorem thm_bilinear_gaussian_mixture {k d : ℕ}
    {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))}
    (hBsymm : B.IsSymm) (hBpos : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → 0 < B x x)
    {p p' : StdSimplex ℝ≥0 (Fin k)} {m m' : Fin k → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ i : Fin k, 0 < p.weights i)
    (hp' : ∀ i : Fin k, 0 < p'.weights i)
    (hdist : HasDistinctBilinearDistances B m)
    (hm : IsBilinearDistanceReconstructible B m)
    (hlaw : bilinearSquaredDistanceLaw B (bilinearGaussianMixtureMeasure B p m) =
      bilinearSquaredDistanceLaw B (bilinearGaussianMixtureMeasure B p' m')) :
    ∃ (g : B.IsometryEquiv B) (v : EuclideanSpace ℝ (Fin d)),
      (∀ x : EuclideanSpace ℝ (Fin d),
        bilinearGaussianMixturePDFReal B p m x =
          bilinearGaussianMixturePDFReal B p' m' (g x + v)) ∧
      (bilinearGaussianMixtureMeasure B p m).map (fun x ↦ g x + v) =
        bilinearGaussianMixtureMeasure B p' m' := by
  obtain ⟨A, hAdet, hAdet_abs, hAinner⟩ := exists_cholesky_coord_equiv hBsymm hBpos
  let T : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLE A hAdet
  have hB_norm : ∀ x y : EuclideanSpace ℝ (Fin d), B (x - y) (x - y) = ‖T x - T y‖ ^ 2 := by
    intro x y
    rw [← map_sub, ← real_inner_self_eq_norm_sq, hAinner]
  have hB_sqrt : ∀ x y : EuclideanSpace ℝ (Fin d),
      Real.sqrt (B (x - y) (x - y)) = ‖T x - T y‖ := by
    intro x y
    rw [hB_norm, Real.sqrt_sq (norm_nonneg _)]
  have hdetT : |(LinearMap.det (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))| =
      Real.sqrt (bilinearGramMatrix B).det := by
    rw [Matrix.det_toEuclideanCLE, hAdet_abs]
  have hT_push : ∀ (q : StdSimplex ℝ≥0 (Fin k)) (μ₀ : Fin k → EuclideanSpace ℝ (Fin d)),
      (bilinearGaussianMixtureMeasure B q μ₀).map T =
        TauCeti.Probability.multivariateGaussianMixtureMeasure q (fun i ↦ T (μ₀ i))
          (fun _ ↦ 1) := by
    intro q μ₀
    have hpos1 : ∀ _ : Fin k, (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := fun _ ↦ Matrix.PosDef.one
    rw [bilinearGaussianMixtureMeasure_def,
      TauCeti.Probability.multivariateGaussianMixtureMeasure_eq_withDensity (fun i _ ↦ hpos1 i)]
    have hmap0 : (volume.withDensity fun x ↦
        ENNReal.ofReal (bilinearGaussianMixturePDFReal B q μ₀ x)).map T =
        (volume.withDensity fun x ↦
          ENNReal.ofReal (bilinearGaussianMixturePDFReal B q μ₀ x)).map
          (fun x ↦ (0 : EuclideanSpace ℝ (Fin d)) + T x) := by
      simp
    rw [hmap0, Measure.map_affine_withDensity]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [TauCeti.Probability.multivariateGaussianMixturePDF_eq_ofReal,
      TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef
        (fun i _ ↦ hpos1 i)]
    simp only [sub_zero, abs_inv, hdetT]
    have hdet_pos : 0 < Real.sqrt (bilinearGramMatrix B).det :=
      Real.sqrt_pos.mpr (bilinearGramMatrix_posDef hBsymm hBpos).det_pos
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hdet_pos))]
    congr 1
    rw [bilinearGaussianMixturePDFReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [bilinearGaussianPDFReal_def, TauCeti.Probability.multivariateGaussianPDFReal_def,
      Matrix.det_one, Fintype.card_fin]
    have h1 : ⟪y - T (μ₀ i), ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹).toEuclideanLin (y - T (μ₀ i))⟫ =
        ‖y - T (μ₀ i)‖ ^ 2 := by
      simp
    have h2 : B (T.symm y - μ₀ i) (T.symm y - μ₀ i) = ‖y - T (μ₀ i)‖ ^ 2 := by
      rw [hB_norm, ContinuousLinearEquiv.apply_symm_apply]
    rw [h1, h2]
    have hcancel : (Real.sqrt (bilinearGramMatrix B).det)⁻¹ *
        Real.sqrt (bilinearGramMatrix B).det = 1 :=
      inv_mul_cancel₀ (ne_of_gt hdet_pos)
    calc
      (Real.sqrt (bilinearGramMatrix B).det)⁻¹ *
          ((q.weights i : ℝ) *
            (Real.sqrt (bilinearGramMatrix B).det * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖y - T (μ₀ i)‖ ^ 2 / 2))) =
          ((Real.sqrt (bilinearGramMatrix B).det)⁻¹ * Real.sqrt (bilinearGramMatrix B).det) *
            ((q.weights i : ℝ) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖y - T (μ₀ i)‖ ^ 2 / 2))) := by ring
      _ = (q.weights i : ℝ) * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * 1 ^ (-(1 : ℝ) / 2) *
            Real.exp (-‖y - T (μ₀ i)‖ ^ 2 / 2)) := by
          rw [hcancel]
          ring
  have hprob_B : ∀ (q : StdSimplex ℝ≥0 (Fin k)) (μ₀ : Fin k → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure (bilinearGaussianMixtureMeasure B q μ₀) := by
    intro q μ₀
    refine ⟨?_⟩
    have huniv : (bilinearGaussianMixtureMeasure B q μ₀) Set.univ =
        ((bilinearGaussianMixtureMeasure B q μ₀).map T) Set.univ := by
      rw [Measure.map_apply T.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [huniv, hT_push q μ₀, measure_univ]
  have hlaw_euc :
      squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure p (fun i ↦ T (m i))
          (fun _ ↦ 1)) =
      squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure p' (fun i ↦ T (m' i))
          (fun _ ↦ 1)) := by
    have hrew : ∀ (q : StdSimplex ℝ≥0 (Fin k)) (μ₀ : Fin k → EuclideanSpace ℝ (Fin d)),
        squaredDistanceLaw
          (TauCeti.Probability.multivariateGaussianMixtureMeasure q (fun i ↦ T (μ₀ i))
            (fun _ ↦ 1)) =
          bilinearSquaredDistanceLaw B (bilinearGaussianMixtureMeasure B q μ₀) := by
      intro q μ₀
      have : IsProbabilityMeasure (bilinearGaussianMixtureMeasure B q μ₀) := hprob_B q μ₀
      rw [← hT_push q μ₀, squaredDistanceLaw_def, bilinearSquaredDistanceLaw_def,
        Measure.map_prod_map _ _ T.continuous.measurable T.continuous.measurable,
        Measure.map_map (by fun_prop) (T.continuous.measurable.prodMap T.continuous.measurable)]
      congr 1
      ext ⟨x₁, x₂⟩
      exact (hB_norm x₁ x₂).symm
    rw [hrew p m, hrew p' m', hlaw]
  have hdist_euc : HasDistinctPairwiseDistances (fun i ↦ T (m i)) := by
    intro ij₁ hij₁ ij₂ hij₂ heq
    apply hdist hij₁ hij₂
    dsimp only
    rw [hB_sqrt, hB_sqrt]
    exact heq
  have hm_euc : IsDistanceReconstructible (fun i ↦ T (m i)) := by
    intro y' hmult_y
    let μ' : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ T.symm (y' i)
    have hmult_B :
        pairwiseBilinearDistanceMultiset B m = pairwiseBilinearDistanceMultiset B μ' := by
      unfold pairwiseBilinearDistanceMultiset
      have h1 : ((strictPairs k).val.map fun ij : Fin k × Fin k ↦
          Real.sqrt (B (m ij.1 - m ij.2) (m ij.1 - m ij.2))) =
          pairwiseDistanceMultiset (fun i ↦ T (m i)) := by
        rw [pairwiseDistanceMultiset_def]
        refine Multiset.map_congr rfl fun ij _ ↦ hB_sqrt _ _
      have h2 : ((strictPairs k).val.map fun ij : Fin k × Fin k ↦
          Real.sqrt (B (μ' ij.1 - μ' ij.2) (μ' ij.1 - μ' ij.2))) =
          pairwiseDistanceMultiset y' := by
        rw [pairwiseDistanceMultiset_def]
        refine Multiset.map_congr rfl fun ij _ ↦ ?_
        dsimp only [μ']
        rw [hB_sqrt, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]
      rw [h1, h2, hmult_y]
    obtain ⟨gB, v, σ, hσ⟩ := hm μ' hmult_B
    let L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { (T.symm.toLinearEquiv.trans (gB.toLinearEquiv.trans T.toLinearEquiv)) with
        norm_map' := fun u ↦ by
          change ‖T (gB (T.symm u))‖ = ‖u‖
          have hsq : ‖T (gB (T.symm u))‖ ^ 2 = ‖u‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hAinner,
              gB.map_app, ← hAinner, ContinuousLinearEquiv.apply_symm_apply]
          have h1 := congrArg Real.sqrt hsq
          simpa only [Real.sqrt_sq (norm_nonneg _)] using h1 }
    let g_euc : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
      L.toAffineIsometryEquiv.trans
        (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (T v))
    refine ⟨g_euc, σ, fun i ↦ ?_⟩
    have hstep : g_euc (T (m i)) = T (gB (m i) + v) := by
      have h1 : g_euc (T (m i)) = T v + T (gB (m i)) := by
        simp only [g_euc, L, AffineIsometryEquiv.coe_trans,
          LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd,
          Function.comp_apply, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
          ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.symm_apply_apply,
          vadd_eq_add]
        rfl
      rw [h1, map_add, add_comm]
    rw [hstep, hσ i]
    dsimp only [μ']
    exact ContinuousLinearEquiv.apply_symm_apply T (y' (σ i))
  obtain ⟨g_euc, hpdf_euc, hmeas_euc⟩ :=
    thm_weighted_gaussian_mixture hp hp' hdist_euc hm_euc hlaw_euc
  let L_euc : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    g_euc.linearIsometryEquiv
  let gB : B.IsometryEquiv B :=
    { T.toLinearEquiv.trans (L_euc.toLinearEquiv.trans T.symm.toLinearEquiv) with
      map_app' := fun x y ↦ by
        change B (T.symm (L_euc (T x))) (T.symm (L_euc (T y))) = B x y
        rw [← hAinner, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply, L_euc.inner_map_map, hAinner] }
  let v : EuclideanSpace ℝ (Fin d) := T.symm (g_euc 0)
  have hT_aff : ∀ x : EuclideanSpace ℝ (Fin d), T (gB x + v) = g_euc (T x) := by
    intro x
    have hmap0 : g_euc (T x +ᵥ (0 : EuclideanSpace ℝ (Fin d))) = L_euc (T x) +ᵥ g_euc 0 :=
      AffineIsometryEquiv.map_vadd g_euc (0 : EuclideanSpace ℝ (Fin d)) (T x)
    simp only [vadd_eq_add, add_zero] at hmap0
    have hgBx : gB x = T.symm (L_euc (T x)) := rfl
    rw [hgBx, map_add, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, hmap0]
  have hpdf_rel : ∀ (q : StdSimplex ℝ≥0 (Fin k)) (μ₀ : Fin k → EuclideanSpace ℝ (Fin d))
      (x : EuclideanSpace ℝ (Fin d)),
      bilinearGaussianMixturePDFReal B q μ₀ x =
        Real.sqrt (bilinearGramMatrix B).det *
          TauCeti.Probability.multivariateGaussianMixturePDFReal q (fun i ↦ T (μ₀ i))
            (fun _ ↦ 1) (T x) := by
    intro q μ₀ x
    have hpos1 : ∀ _ : Fin k, (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := fun _ ↦ Matrix.PosDef.one
    rw [bilinearGaussianMixturePDFReal_def,
      TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef
        (fun i _ ↦ hpos1 i),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [bilinearGaussianPDFReal_def, TauCeti.Probability.multivariateGaussianPDFReal_def,
      Matrix.det_one, Fintype.card_fin]
    have h1 : ⟪T x - T (μ₀ i),
        ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹).toEuclideanLin (T x - T (μ₀ i))⟫ =
        ‖T x - T (μ₀ i)‖ ^ 2 := by
      simp
    rw [h1, hB_norm]
    ring
  refine ⟨gB, v, fun x ↦ ?_, ?_⟩
  · rw [hpdf_rel p m x, hpdf_rel p' m' (gB x + v), hT_aff x, hpdf_euc (T x)]
  · let mapT : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ν ↦ ν.map T
    have hmapT_inj : Function.Injective mapT := by
      intro ν₁ ν₂ h
      calc
        ν₁ = (ν₁.map T).map T.symm := by
          rw [Measure.map_map T.symm.continuous.measurable T.continuous.measurable]
          simp
        _ = (ν₂.map T).map T.symm := congrArg (Measure.map T.symm) h
        _ = ν₂ := by
          rw [Measure.map_map T.symm.continuous.measurable T.continuous.measurable]
          simp
    apply hmapT_inj
    dsimp only [mapT]
    have haff_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ gB x + v) := by
      have hgB_eq : (gB : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
          fun x ↦ T.symm (L_euc (T x)) := rfl
      rw [hgB_eq]
      exact (T.symm.continuous.comp (L_euc.continuous.comp T.continuous)).measurable.add_const v
    rw [Measure.map_map T.continuous.measurable haff_meas, hT_push p' m']
    have hcomp : (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∘
        (fun x ↦ gB x + v) = (g_euc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ∘ T :=
      funext hT_aff
    rw [hcomp, ← Measure.map_map g_euc.continuous.measurable T.continuous.measurable,
      hT_push p m, hmeas_euc]

end BilinearGaussianMixtures

section NonVacuityAndErrata

private noncomputable def nonvacuousMeans : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]]

private noncomputable def nonvacuousWeights : StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.onFinset Finset.univ ![(1 / 2 : ℝ≥0), (1 / 3 : ℝ≥0), (1 / 6 : ℝ≥0)]
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply Subtype.ext
    push_cast
    simp [Fin.sum_univ_three]
    norm_num

/-- **Joint non-vacuity witness for Theorem 4.1**: a 3-component isotropic Gaussian mixture in
$\mathbb{R}^2$ with positive weights $(1/2, 1/3, 1/6)$ and non-equilateral triangle means
$(0, 0), (1, 0), (0, 2)$ (squared pairwise distances $1, 4, 5$) simultaneously satisfies every
hypothesis of `thm_weighted_gaussian_mixture`. -/
theorem exists_nonvacuous_mixture_identifiability_witness :
    ∃ (p : StdSimplex ℝ≥0 (Fin 3)) (m : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 3, 0 < p.weights i) ∧
      HasDistinctPairwiseDistances m ∧
      IsDistanceReconstructible m := by
  refine ⟨nonvacuousWeights, nonvacuousMeans, ?_, ?_,
    isDistanceReconstructible_of_le_three (by decide) _⟩
  · intro i
    fin_cases i <;> simp [nonvacuousWeights]
  · intro ij₁ hij₁ ij₂ hij₂ heq
    dsimp only at heq
    have hstrict3 : strictPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [Finset.mem_coe, hstrict3] at hij₁ hij₂
    have hsq : ‖nonvacuousMeans ij₁.1 - nonvacuousMeans ij₁.2‖ ^ 2 =
        ‖nonvacuousMeans ij₂.1 - nonvacuousMeans ij₂.2‖ ^ 2 := by
      rw [heq]
    have hd01 : ‖nonvacuousMeans 0 - nonvacuousMeans 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [nonvacuousMeans, PiLp.sub_apply]
    have hd02 : ‖nonvacuousMeans 0 - nonvacuousMeans 2‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [nonvacuousMeans, PiLp.sub_apply]
      norm_num
    have hd12 : ‖nonvacuousMeans 1 - nonvacuousMeans 2‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [nonvacuousMeans, PiLp.sub_apply]
      norm_num
    simp only [Finset.mem_insert, Finset.mem_singleton] at hij₁ hij₂
    rcases hij₁ with rfl | rfl | rfl <;> rcases hij₂ with rfl | rfl | rfl <;>
      first | rfl | (rw [hd01, hd02] at hsq; norm_num at hsq) |
      (rw [hd01, hd12] at hsq; norm_num at hsq) |
      (rw [hd02, hd12] at hsq; norm_num at hsq)

/-- **Errata Witness 1 (`README.md#formalization-notes` Item 1)**: in `main.tex` lines 330–332
(Theorem 4.3), the
hypothesis on the symmetric bilinear form is stated only as "non-degenerate" rather than
positive definite. In $d = 1$, the bilinear form $B(x, y) = -x_0 y_0$ is symmetric and
non-degenerate, yet $x \mapsto \exp(-\frac{1}{2} B(x, x)) = \exp(\frac{1}{2} x_0^2)$ is not
integrable with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem exists_bilinear_nonposdef_nonintegrable :
    ∃ B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 1)),
      B.IsSymm ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), (∀ y : EuclideanSpace ℝ (Fin 1), B x y = 0) → x = 0) ∧
      ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-B x x / 2)) volume := by
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 1)) :=
    LinearMap.mk₂ ℝ (fun x y : EuclideanSpace ℝ (Fin 1) ↦ -(x 0 * y 0))
      (fun x₁ x₂ y ↦ by simp; ring)
      (fun c x y ↦ by simp; ring)
      (fun x y₁ y₂ ↦ by simp; ring)
      (fun c x y ↦ by simp; ring)
  refine ⟨B, ⟨fun x y ↦ by simp only [B, LinearMap.mk₂_apply]; ring⟩, ?_, ?_⟩
  · intro x hx
    have h0 := hx (EuclideanSpace.single 0 1)
    have hsingle : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
      simp [EuclideanSpace.single]
    simp only [B, LinearMap.mk₂_apply, hsingle, mul_one, neg_eq_zero] at h0
    ext i
    fin_cases i
    exact h0
  · intro hint
    have hge1 : ∀ x : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ≤ Real.exp (-B x x / 2) := by
      intro x
      simp only [B, LinearMap.mk₂_apply, neg_neg]
      have hsq : 0 ≤ (x 0) ^ 2 := sq_nonneg _
      exact Real.one_le_exp (by linarith)
    have htop : ∫⁻ x : EuclideanSpace ℝ (Fin 1), ‖Real.exp (-B x x / 2)‖ₑ ∂volume = ⊤ := by
      have hle : ∫⁻ _ : EuclideanSpace ℝ (Fin 1), (1 : ℝ≥0∞) ∂volume ≤
          ∫⁻ x : EuclideanSpace ℝ (Fin 1), ‖Real.exp (-B x x / 2)‖ₑ ∂volume := by
        refine lintegral_mono fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
        exact ENNReal.one_le_ofReal.mpr (hge1 x)
      have huniv : ∫⁻ _ : EuclideanSpace ℝ (Fin 1), (1 : ℝ≥0∞) ∂volume = ⊤ := by
        simp
      exact eq_top_iff.mpr (huniv ▸ hle)
    have hfin : (∫⁻ x : EuclideanSpace ℝ (Fin 1), ‖Real.exp (-B x x / 2)‖ₑ ∂volume) < ⊤ :=
      hint.hasFiniteIntegral
    rw [htop] at hfin
    exact lt_irrefl ⊤ hfin

/-- **Errata Witness 2 (`README.md#formalization-notes` Item 2)**: in `main.tex` line 338 (Theorem
4.3), uniqueness is
stated only up to a linear $g \in O(V)$, omitting translations $v \in V$. For $k = 1, d = 1$ with
the standard Euclidean bilinear form, $\mu_1 = 0$ and $\bar{\mu}_1 = 1$ have identical
squared-distance laws, yet no linear $g \in B.\mathrm{IsometryEquiv}\ B$ maps $\mu_1$ to
$\bar{\mu}_1$ (since $g(0) = 0 \neq 1$). -/
theorem exists_bilinear_translation_needed :
    let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 1)) :=
      LinearMap.mk₂ ℝ (fun x y ↦ ⟪x, y⟫)
        (fun x₁ x₂ y ↦ inner_add_left _ _ _)
        (fun c x y ↦ real_inner_smul_left _ _ _)
        (fun x y₁ y₂ ↦ inner_add_right _ _ _)
        (fun c x y ↦ real_inner_smul_right _ _ _)
    let m : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let m' : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let p := equalSimplexWeights 1 (by decide)
    bilinearSquaredDistanceLaw B (bilinearGaussianMixtureMeasure B p m) =
      bilinearSquaredDistanceLaw B (bilinearGaussianMixtureMeasure B p m') ∧
    ¬ ∃ g : B.IsometryEquiv B, g (m 0) = m' 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hB_eq : ∀ x y : EuclideanSpace ℝ (Fin 1),
        (LinearMap.mk₂ ℝ (fun u v : EuclideanSpace ℝ (Fin 1) ↦ ⟪u, v⟫)
          (fun x₁ x₂ y ↦ inner_add_left _ _ _)
          (fun c x y ↦ real_inner_smul_left _ _ _)
          (fun x y₁ y₂ ↦ inner_add_right _ _ _)
          (fun c x y ↦ real_inner_smul_right _ _ _)) (x - y) (x - y) = ‖x - y‖ ^ 2 := by
      intro x y
      simp only [LinearMap.mk₂_apply, real_inner_self_eq_norm_sq]
    have hMB1 : bilinearGramMatrix (LinearMap.mk₂ ℝ
        (fun u v : EuclideanSpace ℝ (Fin 1) ↦ ⟪u, v⟫)
        (fun x₁ x₂ y ↦ inner_add_left _ _ _)
        (fun c x y ↦ real_inner_smul_left _ _ _)
        (fun x y₁ y₂ ↦ inner_add_right _ _ _)
        (fun c x y ↦ real_inner_smul_right _ _ _)) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [bilinearGramMatrix_apply]
    have hlaw_euc :
        squaredDistanceLaw
          (TauCeti.Probability.multivariateGaussianMixtureMeasure
            (equalSimplexWeights 1 (by decide))
            (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
            (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
        squaredDistanceLaw
          (TauCeti.Probability.multivariateGaussianMixtureMeasure
            (equalSimplexWeights 1 (by decide))
            (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
      let g := AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      have hm0 : ∀ i : Fin 1, g ((fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) i) =
          (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
            ((1 : Equiv.Perm (Fin 1)) i) := by
        intro i; fin_cases i; simp [g, vadd_eq_add]
      have hpush := multivariateGaussianMixtureMeasure_map_affineIsometryEquiv
        (p := equalSimplexWeights 1 (by decide)) (p' := equalSimplexWeights 1 (by decide))
        (m := fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (m' := fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        g 1 (fun _ ↦ rfl) hm0
      rw [← hpush, squaredDistanceLaw_def, squaredDistanceLaw_def,
        Measure.map_prod_map _ _ g.continuous.measurable g.continuous.measurable,
        Measure.map_map (by fun_prop) (g.continuous.measurable.prodMap g.continuous.measurable)]
      congr 1
      ext ⟨x₁, x₂⟩
      simp only [Function.comp_apply, Prod.map_apply]
      rw [← dist_eq_norm, ← dist_eq_norm, g.isometry.dist_eq]
    have hmeas_eq : ∀ μ₀ : Fin 1 → EuclideanSpace ℝ (Fin 1),
        bilinearGaussianMixtureMeasure
          (LinearMap.mk₂ ℝ (fun u v : EuclideanSpace ℝ (Fin 1) ↦ ⟪u, v⟫)
            (fun x₁ x₂ y ↦ inner_add_left _ _ _)
            (fun c x y ↦ real_inner_smul_left _ _ _)
            (fun x y₁ y₂ ↦ inner_add_right _ _ _)
            (fun c x y ↦ real_inner_smul_right _ _ _))
          (equalSimplexWeights 1 (by decide)) μ₀ =
        TauCeti.Probability.multivariateGaussianMixtureMeasure
          (equalSimplexWeights 1 (by decide)) μ₀ (fun _ ↦ 1) := by
      intro μ₀
      have hpos1 : ∀ _ : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := fun _ ↦ Matrix.PosDef.one
      rw [bilinearGaussianMixtureMeasure_def,
        TauCeti.Probability.multivariateGaussianMixtureMeasure_eq_withDensity (fun i _ ↦ hpos1 i)]
      refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [TauCeti.Probability.multivariateGaussianMixturePDF_eq_ofReal,
        TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef
          (fun i _ ↦ hpos1 i)]
      simp only [bilinearGaussianMixturePDFReal_def, bilinearGaussianPDFReal_def, hMB1,
        Matrix.det_one, Real.sqrt_one, one_mul, TauCeti.Probability.multivariateGaussianPDFReal_def,
        Fintype.card_fin, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [hB_eq]
      simp
    rw [hmeas_eq, hmeas_eq, bilinearSquaredDistanceLaw_def, bilinearSquaredDistanceLaw_def]
    simp_rw [hB_eq]
    exact hlaw_euc
  · rintro ⟨g, hg⟩
    rw [map_zero] at hg
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hg
    have hsingle :
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
      simp [EuclideanSpace.single]
    change (0 : EuclideanSpace ℝ (Fin 1)) 0 =
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 at h0
    rw [PiLp.zero_apply, hsingle] at h0
    norm_num at h0

private noncomputable def equilateralMeans : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]]

private noncomputable def equilateralWeightsA : StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.onFinset Finset.univ ![(17 / 30 : ℝ≥0), (10 / 30 : ℝ≥0), (3 / 30 : ℝ≥0)]
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply Subtype.ext
    push_cast
    simp [Fin.sum_univ_three]
    norm_num

private noncomputable def equilateralWeightsB : StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.onFinset Finset.univ ![(15 / 30 : ℝ≥0), (13 / 30 : ℝ≥0), (2 / 30 : ℝ≥0)]
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply Subtype.ext
    push_cast
    simp [Fin.sum_univ_three]
    norm_num

/-- **Errata Witness 3 (`README.md#formalization-notes` Item 3)**: in `main.tex` lines 212 and 344,
the remarks state
that unequal-weight Gaussian mixtures are identifiable for $k = 3$ "without any assumption on the
positions of the means". When the $3$ means form an equilateral triangle in $\mathbb{R}^2$, the
distinct positive simplex weight vectors $(17/30, 10/30, 3/30)$ and $(15/30, 13/30, 2/30)$
induce identical squared-distance distributions (both have $\sum \pi_i^2 = 398/900$ and
$2 \sum_{i < j} \pi_i \pi_j = 502/900$), yet no rigid motion $g \in E(2)$ relates their mixture
densities. -/
theorem exists_three_component_nonidentifiable_equilateral :
    ∃ (p p' : StdSimplex ℝ≥0 (Fin 3)) (m : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 3, 0 < p.weights i) ∧
      (∀ i : Fin 3, 0 < p'.weights i) ∧
      squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure p m (fun _ ↦ 1)) =
      squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure p' m (fun _ ↦ 1)) ∧
      ¬ ∃ g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
        ∀ x : EuclideanSpace ℝ (Fin 2),
          TauCeti.Probability.multivariateGaussianMixturePDFReal p m (fun _ ↦ 1) x =
            TauCeti.Probability.multivariateGaussianMixturePDFReal p' m (fun _ ↦ 1) (g x) := by
  refine ⟨equilateralWeightsA, equilateralWeightsB, equilateralMeans, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [equilateralWeightsA]
  · intro i; fin_cases i <;> simp [equilateralWeightsB]
  · have hpair_law : ∀ (u₁ u₂ v₁ v₂ : EuclideanSpace ℝ (Fin 2)),
        ‖u₁ - u₂‖ = ‖v₁ - v₂‖ →
        ((multivariateGaussian u₁ (1 : Matrix (Fin 2) (Fin 2) ℝ)).prod
          (multivariateGaussian u₂ 1)).map (fun q ↦ ‖q.1 - q.2‖ ^ 2) =
        ((multivariateGaussian v₁ (1 : Matrix (Fin 2) (Fin 2) ℝ)).prod
          (multivariateGaussian v₂ 1)).map (fun q ↦ ‖q.1 - q.2‖ ^ 2) := by
      intro u₁ u₂ v₁ v₂ hnorm
      let f1 : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![u₁, u₂]
      let f2 : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![v₁, v₂]
      have hdist_f : ∀ i j : Fin 2, ‖f1 i - f1 j‖ = ‖f2 ((1 : Equiv.Perm (Fin 2)) i) -
          f2 ((1 : Equiv.Perm (Fin 2)) j)‖ := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [f1, f2, norm_sub_rev, hnorm]
      let g := affineIsometryOfGram f1 f2 0 1 hdist_f
      have hg0 : g u₁ = v₁ := by
        simpa [f1, f2] using affineIsometryOfGram_apply f1 f2 0 1 hdist_f 0
      have hg1 : g u₂ = v₂ := by
        simpa [f1, f2] using affineIsometryOfGram_apply f1 f2 0 1 hdist_f 1
      rw [← hg0, ← hg1, ← multivariateGaussian_map_affineIsometryEquiv u₁ g,
        ← multivariateGaussian_map_affineIsometryEquiv u₂ g,
        Measure.map_prod_map _ _ g.continuous.measurable g.continuous.measurable,
        Measure.map_map (by fun_prop) (g.continuous.measurable.prodMap g.continuous.measurable)]
      congr 1
      ext ⟨x₁, x₂⟩
      simp only [Function.comp_apply, Prod.map_apply]
      rw [← dist_eq_norm, ← dist_eq_norm, g.isometry.dist_eq]
    have hdiag_norm : ∀ i : Fin 3, ‖equilateralMeans i - equilateralMeans i‖ = 0 := fun i ↦ by
      simp
    have hoff_norm : ∀ i j : Fin 3, i ≠ j → ‖equilateralMeans i - equilateralMeans j‖ = 1 := by
      have h01 : ‖equilateralMeans 0 - equilateralMeans 1‖ = 1 := by
        have hsq : ‖equilateralMeans 0 - equilateralMeans 1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [equilateralMeans, PiLp.sub_apply]
        have h1 := congrArg Real.sqrt hsq
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using h1
      have h02 : ‖equilateralMeans 0 - equilateralMeans 2‖ = 1 := by
        have hsq : ‖equilateralMeans 0 - equilateralMeans 2‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [equilateralMeans, PiLp.sub_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
            Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
            Real.norm_eq_abs, sq_abs]
          have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          ring_nf
          linarith
        have h1 := congrArg Real.sqrt hsq
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using h1
      have h12 : ‖equilateralMeans 1 - equilateralMeans 2‖ = 1 := by
        have hsq : ‖equilateralMeans 1 - equilateralMeans 2‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [equilateralMeans, PiLp.sub_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
            Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
            Real.norm_eq_abs, sq_abs]
          have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          ring_nf
          linarith
        have h1 := congrArg Real.sqrt hsq
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using h1
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h01
      · exact h02
      · rw [norm_sub_rev]; exact h01
      · exact absurd rfl hij
      · exact h12
      · rw [norm_sub_rev]; exact h02
      · rw [norm_sub_rev]; exact h12
      · exact absurd rfl hij
    let L₀ := ((multivariateGaussian (equilateralMeans 0) (1 : Matrix (Fin 2) (Fin 2) ℝ)).prod
      (multivariateGaussian (equilateralMeans 0) 1)).map (fun q ↦ ‖q.1 - q.2‖ ^ 2)
    let L₁ := ((multivariateGaussian (equilateralMeans 0) (1 : Matrix (Fin 2) (Fin 2) ℝ)).prod
      (multivariateGaussian (equilateralMeans 1) 1)).map (fun q ↦ ‖q.1 - q.2‖ ^ 2)
    have hexpand : ∀ q : StdSimplex ℝ≥0 (Fin 3),
        squaredDistanceLaw
          (TauCeti.Probability.multivariateGaussianMixtureMeasure q equilateralMeans
            (fun _ ↦ 1)) =
          (∑ i : Fin 3, q.weights i * q.weights i : ℝ≥0∞) • L₀ +
            (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≠ i),
              (q.weights i : ℝ≥0∞) * (q.weights j : ℝ≥0∞)) • L₁ := by
      intro q
      rw [squaredDistanceLaw_def, TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
      ext E hE
      have hmeas_sq : Measurable
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.1 - p.2‖ ^ 2) := by
        fun_prop
      have hpreE : MeasurableSet
          ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ‖p.1 - p.2‖ ^ 2) ⁻¹' E) :=
        hmeas_sq hE
      have hfin_mix : IsFiniteMeasure
          (∑ j : Fin 3, (q.weights j : ℝ≥0∞) •
            multivariateGaussian (equilateralMeans j) (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        rw [Fin.sum_univ_three]
        refine ⟨?_⟩
        simp [ENNReal.add_lt_top]
      have : SFinite
          (∑ j : Fin 3, (q.weights j : ℝ≥0∞) •
            multivariateGaussian (equilateralMeans j) (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
        inferInstance
      rw [Measure.map_apply hmeas_sq hE, Measure.prod_apply hpreE]
      have hinner_sum : ∀ x : EuclideanSpace ℝ (Fin 2),
          (∑ j : Fin 3, (q.weights j : ℝ≥0∞) •
            multivariateGaussian (equilateralMeans j) (1 : Matrix (Fin 2) (Fin 2) ℝ))
            (Prod.mk x ⁻¹'
              ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                ‖p.1 - p.2‖ ^ 2) ⁻¹' E)) =
          ∑ j : Fin 3, (q.weights j : ℝ≥0∞) *
            (multivariateGaussian (equilateralMeans j) (1 : Matrix (Fin 2) (Fin 2) ℝ))
              (Prod.mk x ⁻¹'
                ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                  ‖p.1 - p.2‖ ^ 2) ⁻¹' E)) := by
        intro x
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [add_apply, smul_apply, smul_eq_mul]
      simp_rw [hinner_sum]
      rw [Fin.sum_univ_three, lintegral_add_measure, lintegral_add_measure,
        lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure]
      have hrow_lint : ∀ i : Fin 3,
          ∫⁻ x,
            (∑ j : Fin 3, (q.weights j : ℝ≥0∞) *
              (multivariateGaussian (equilateralMeans j) (1 : Matrix (Fin 2) (Fin 2) ℝ))
                (Prod.mk x ⁻¹'
                  ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                    ‖p.1 - p.2‖ ^ 2) ⁻¹' E)))
            ∂multivariateGaussian (equilateralMeans i) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          ∑ j : Fin 3, (q.weights j : ℝ≥0∞) *
            ((multivariateGaussian (equilateralMeans i) (1 : Matrix (Fin 2) (Fin 2) ℝ)).prod
              (multivariateGaussian (equilateralMeans j) 1))
              ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                ‖p.1 - p.2‖ ^ 2) ⁻¹' E) := by
        intro i
        simp_rw [Fin.sum_univ_three]
        have hm0 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
            (q.weights 0 : ℝ≥0∞) *
              (multivariateGaussian (equilateralMeans 0) (1 : Matrix (Fin 2) (Fin 2) ℝ))
                (Prod.mk x ⁻¹'
                  ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                    ‖p.1 - p.2‖ ^ 2) ⁻¹' E)) :=
          (measurable_measure_prodMk_left hpreE).const_mul _
        have hm1 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
            (q.weights 1 : ℝ≥0∞) *
              (multivariateGaussian (equilateralMeans 1) (1 : Matrix (Fin 2) (Fin 2) ℝ))
                (Prod.mk x ⁻¹'
                  ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                    ‖p.1 - p.2‖ ^ 2) ⁻¹' E)) :=
          (measurable_measure_prodMk_left hpreE).const_mul _
        have hm01 : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
            (q.weights 0 : ℝ≥0∞) *
              (multivariateGaussian (equilateralMeans 0) (1 : Matrix (Fin 2) (Fin 2) ℝ))
                (Prod.mk x ⁻¹'
                  ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                    ‖p.1 - p.2‖ ^ 2) ⁻¹' E)) +
            (q.weights 1 : ℝ≥0∞) *
              (multivariateGaussian (equilateralMeans 1) (1 : Matrix (Fin 2) (Fin 2) ℝ))
                (Prod.mk x ⁻¹'
                  ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                    ‖p.1 - p.2‖ ^ 2) ⁻¹' E)) :=
          hm0.add hm1
        rw [lintegral_add_left hm01, lintegral_add_left hm0,
          lintegral_const_mul _ (measurable_measure_prodMk_left hpreE),
          lintegral_const_mul _ (measurable_measure_prodMk_left hpreE),
          lintegral_const_mul _ (measurable_measure_prodMk_left hpreE),
          ← Measure.prod_apply hpreE, ← Measure.prod_apply hpreE, ← Measure.prod_apply hpreE]
      rw [hrow_lint 0, hrow_lint 1, hrow_lint 2]
      have hterm : ∀ i j : Fin 3,
          ((multivariateGaussian (equilateralMeans i) (1 : Matrix (Fin 2) (Fin 2) ℝ)).prod
            (multivariateGaussian (equilateralMeans j) 1))
            ((fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              ‖p.1 - p.2‖ ^ 2) ⁻¹' E) =
            if i = j then L₀ E else L₁ E := by
        intro i j
        split_ifs with hij
        · subst hij
          rw [← Measure.map_apply hmeas_sq hE]
          exact congrArg (fun ν : Measure ℝ ↦ ν E)
            (hpair_law _ _ _ _ ((hdiag_norm i).trans (hdiag_norm 0).symm))
        · rw [← Measure.map_apply hmeas_sq hE]
          exact congrArg (fun ν : Measure ℝ ↦ ν E)
            (hpair_law _ _ _ _ ((hoff_norm i j hij).trans (hoff_norm 0 1 (by decide)).symm))
      simp_rw [hterm]
      simp only [Fin.sum_univ_three, Finset.sum_filter, add_apply, smul_apply, smul_eq_mul,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, ne_eq, not_true_eq_false, not_false_eq_true,
        zero_add, add_zero]
      ring
    rw [hexpand equilateralWeightsA, hexpand equilateralWeightsB]
    congr 2
    · have hnn :
          (∑ i : Fin 3, equilateralWeightsA.weights i * equilateralWeightsA.weights i) =
          (∑ i : Fin 3, equilateralWeightsB.weights i * equilateralWeightsB.weights i) := by
        simp [equilateralWeightsA, equilateralWeightsB, Fin.sum_univ_three]
        norm_num
      exact congrArg ENNReal.ofNNReal hnn
    · have hnn :
          (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≠ i),
            equilateralWeightsA.weights i * equilateralWeightsA.weights j) =
          (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≠ i),
            equilateralWeightsB.weights i * equilateralWeightsB.weights j) := by
        simp [equilateralWeightsA, equilateralWeightsB, Fin.sum_univ_three, Finset.sum_filter]
        norm_num
      exact congrArg ENNReal.ofNNReal hnn
  · rintro ⟨g, hg⟩
    have hpos1 : ∀ _ : Fin 3, (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := fun _ ↦ Matrix.PosDef.one
    let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := g.linearIsometryEquiv
    have hg_aff : ∀ x : EuclideanSpace ℝ (Fin 2), g x = g 0 + L x := by
      intro x
      have hmap := AffineIsometryEquiv.map_vadd g (0 : EuclideanSpace ℝ (Fin 2)) x
      simp only [vadd_eq_add, add_zero] at hmap
      rw [hmap, add_comm]
    have hmp_g : MeasurePreserving g volume volume := by
      have hcomp : (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ g 0 + y) ∘ L :=
        funext hg_aff
      rw [hcomp]
      exact (measurePreserving_add_left volume (g 0)).comp L.measurePreserving
    have hmeas_eq :
        (TauCeti.Probability.multivariateGaussianMixtureMeasure equilateralWeightsA
          equilateralMeans (fun _ ↦ 1)).map g =
        TauCeti.Probability.multivariateGaussianMixtureMeasure equilateralWeightsB
          equilateralMeans (fun _ ↦ 1) := by
      rw [TauCeti.Probability.multivariateGaussianMixtureMeasure_eq_withDensity
          (fun i _ ↦ hpos1 i),
        TauCeti.Probability.multivariateGaussianMixtureMeasure_eq_withDensity
          (fun i _ ↦ hpos1 i)]
      ext E hE
      rw [Measure.map_apply g.continuous.measurable hE,
        withDensity_apply _ (g.continuous.measurable hE),
        withDensity_apply _ hE,
        ← lintegral_indicator (g.continuous.measurable hE),
        ← lintegral_indicator hE]
      conv_rhs => rw [← hmp_g.lintegral_comp_emb g.toHomeomorph.measurableEmbedding]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : g x ∈ E
      · have hx' : x ∈ g ⁻¹' E := hx
        rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx,
          TauCeti.Probability.multivariateGaussianMixturePDF_eq_ofReal, hg x,
          ← TauCeti.Probability.multivariateGaussianMixturePDF_eq_ofReal]
      · have hx' : x ∉ g ⁻¹' E := hx
        rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let ξ' : EuclideanSpace ℝ (Fin 2) := L ξ
    have hchar_eq : ∀ t : ℝ,
        charFun
          (TauCeti.Probability.multivariateGaussianMixtureMeasure equilateralWeightsA
            equilateralMeans (fun _ ↦ 1)) (t • ξ) =
        Complex.exp (-Complex.I * (t : ℂ) * (⟪g 0, ξ'⟫ : ℂ)) *
          charFun
            (TauCeti.Probability.multivariateGaussianMixtureMeasure equilateralWeightsB
              equilateralMeans (fun _ ↦ 1)) (t • ξ') := by
      intro t
      rw [← hmeas_eq, charFun_apply, charFun_apply,
        integral_map g.continuous.aemeasurable (by fun_prop), ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hinner : ⟪g x, t • ξ'⟫ = t * ⟪g 0, ξ'⟫ + ⟪x, t • ξ⟫ := by
        rw [hg_aff x, inner_add_left, inner_smul_right, inner_smul_right, L.inner_map_map,
          inner_smul_right]
      rw [hinner]
      push_cast
      rw [← Complex.exp_add]
      congr 1
      ring
    have hchar_mix : ∀ (q : StdSimplex ℝ≥0 (Fin 3)) (v₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        charFun
          (TauCeti.Probability.multivariateGaussianMixtureMeasure q equilateralMeans
            (fun _ ↦ 1)) (t • v₀) =
        Complex.exp (-(t : ℂ) ^ 2 * (‖v₀‖ : ℂ) ^ 2 / 2) *
          ∑ i : Fin 3, (q.weights i : ℂ) *
            Complex.exp (Complex.I * (⟪equilateralMeans i, v₀⟫ : ℂ) * (t : ℂ)) := by
      intro q v₀ t
      rw [charFun_apply, TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
      have hint_cexp : ∀ (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure ν],
          Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
            Complex.exp ((⟪x, t • v₀⟫ : ℂ) * Complex.I)) ν := by
        intro ν _
        refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [Complex.norm_exp_ofReal_mul_I]
      have hint_sum : ∀ s : Finset (Fin 3),
          ∫ x, Complex.exp ((⟪x, t • v₀⟫ : ℂ) * Complex.I)
            ∂(∑ i ∈ s, (q.weights i : ℝ≥0∞) •
              multivariateGaussian (equilateralMeans i) (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          ∑ i ∈ s, (q.weights i : ℂ) *
            charFun (multivariateGaussian (equilateralMeans i) (1 : Matrix (Fin 2) (Fin 2) ℝ))
              (t • v₀) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have hfs : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
              Complex.exp ((⟪x, t • v₀⟫ : ℂ) * Complex.I))
              (∑ i ∈ s, (q.weights i : ℝ≥0∞) •
                multivariateGaussian (equilateralMeans i) (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
            clear ha ih
            induction s using Finset.induction_on with
            | empty => simp [integrable_zero_measure]
            | insert b s' hb ihs =>
              rw [Finset.sum_insert hb]
              exact ((hint_cexp _).smul_measure ENNReal.coe_ne_top).add_measure ihs
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            integral_add_measure ((hint_cexp _).smul_measure ENNReal.coe_ne_top) hfs,
            integral_smul_measure, ENNReal.coe_toReal, Complex.real_smul, ih, charFun_apply]
      rw [hint_sum]
      simp_rw [charFun_multivariateGaussian Matrix.PosSemidef.one]
      have hdot : (t • v₀).ofLp ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (t • v₀).ofLp =
          t ^ 2 * ‖v₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [dotProduct, Fin.sum_univ_two]
        ring
      simp_rw [hdot]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp1 : Complex.exp (-(t : ℂ) ^ 2 * (‖v₀‖ : ℂ) ^ 2 / 2) =
          Complex.exp (-((t : ℂ) ^ 2 * (‖v₀‖ : ℂ) ^ 2 / 2)) := by
        congr 1
        ring
      have hexp2 : Complex.exp ((t : ℂ) * (⟪v₀, equilateralMeans i⟫ : ℂ) * Complex.I) =
          Complex.exp (Complex.I * (⟪equilateralMeans i, v₀⟫ : ℂ) * (t : ℂ)) := by
        rw [real_inner_comm]
        congr 1
        ring
      rw [inner_smul_left, RCLike.conj_to_real, sub_eq_add_neg]
      push_cast
      rw [Complex.exp_add, ← hexp1, hexp2]
      ring
    have hsum_cexp : ∀ t : ℝ,
        ∑ i : Fin 3, (equilateralWeightsA.weights i : ℂ) *
          Complex.exp ((Complex.I * (⟪equilateralMeans i, ξ⟫ : ℂ)) * (t : ℂ)) =
        ∑ i : Fin 3, (equilateralWeightsB.weights i : ℂ) *
          Complex.exp ((Complex.I * ((⟪equilateralMeans i, ξ'⟫ : ℂ) - (⟪g 0, ξ'⟫ : ℂ))) *
            (t : ℂ)) := by
      intro t
      have h := hchar_eq t
      rw [hchar_mix equilateralWeightsA ξ t, hchar_mix equilateralWeightsB ξ' t] at h
      have hnorm_ξ : (‖ξ'‖ : ℂ) ^ 2 = (‖ξ‖ : ℂ) ^ 2 := by
        dsimp only [ξ']
        rw [L.norm_map]
      rw [hnorm_ξ] at h
      have hpre_ne : Complex.exp (-(t : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / 2) ≠ 0 := Complex.exp_ne_zero _
      have hrew_rhs :
          Complex.exp (-Complex.I * (t : ℂ) * (⟪g 0, ξ'⟫ : ℂ)) *
            (Complex.exp (-(t : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / 2) *
              ∑ i : Fin 3, (equilateralWeightsB.weights i : ℂ) *
                Complex.exp (Complex.I * (⟪equilateralMeans i, ξ'⟫ : ℂ) * (t : ℂ))) =
          Complex.exp (-(t : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / 2) *
            ∑ i : Fin 3, (equilateralWeightsB.weights i : ℂ) *
              Complex.exp ((Complex.I * ((⟪equilateralMeans i, ξ'⟫ : ℂ) - (⟪g 0, ξ'⟫ : ℂ))) *
                (t : ℂ)) := by
        rw [← mul_assoc, mul_comm (Complex.exp (-Complex.I * (t : ℂ) * (⟪g 0, ξ'⟫ : ℂ))),
          mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, mul_comm (Complex.exp (-Complex.I * (t : ℂ) * (⟪g 0, ξ'⟫ : ℂ))),
          mul_assoc, ← Complex.exp_add]
        congr 2
        ring
      rw [hrew_rhs] at h
      exact mul_left_cancel₀ hpre_ne h
    have hiter_cexp : ∀ (c : ℂ) (n : ℕ),
        iteratedDeriv n (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) 0 = c ^ n := by
      intro c n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iteratedDeriv_succ']
        have hderiv_fun : deriv (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) =
            fun t : ℝ ↦ c * Complex.exp (c * (t : ℂ)) := by
          ext t
          have hd1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
          simpa [mul_comm] using (HasDerivAt.cexp hd1).deriv
        rw [hderiv_fun, iteratedDeriv_const_mul_field, ih, pow_succ']
    have hpow_eq : ∀ n : ℕ,
        weightedPowerSum (fun i : Fin 3 ↦ (equilateralWeightsA.weights i : ℂ))
          (fun i : Fin 3 ↦ Complex.I * (⟪equilateralMeans i, ξ⟫ : ℂ)) n =
        weightedPowerSum (fun i : Fin 3 ↦ (equilateralWeightsB.weights i : ℂ))
          (fun i : Fin 3 ↦ Complex.I * ((⟪equilateralMeans i, ξ'⟫ : ℂ) - (⟪g 0, ξ'⟫ : ℂ))) n := by
      intro n
      have hderiv := congrArg (fun f : ℝ → ℂ ↦ iteratedDeriv n f 0) (funext hsum_cexp)
      have hsmooth : ∀ (w c : Fin 3 → ℂ),
          iteratedDeriv n (fun t : ℝ ↦ ∑ i : Fin 3, w i * Complex.exp (c i * (t : ℂ))) 0 =
            weightedPowerSum w c n := by
        intro w c
        have hfun : (fun t : ℝ ↦ ∑ i : Fin 3, w i * Complex.exp (c i * (t : ℂ))) =
            ∑ i : Fin 3, fun t : ℝ ↦ w i * Complex.exp (c i * (t : ℂ)) := by
          ext t
          simp
        have hcd : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
            ContDiffAt ℝ n (fun t : ℝ ↦ w i * Complex.exp (c i * (t : ℂ))) 0 := fun i _ ↦
          (contDiff_const.mul (Complex.contDiff_exp.comp
            (contDiff_const.mul Complex.ofRealCLM.contDiff))).contDiffAt
        rw [hfun, iteratedDeriv_sum hcd, weightedPowerSum_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedDeriv_const_mul_field, hiter_cexp]
      rw [hsmooth, hsmooth] at hderiv
      exact hderiv
    have ha_ne : ∀ i : Fin 3, (equilateralWeightsA.weights i : ℂ) ≠ 0 := by
      intro i
      fin_cases i <;> simp [equilateralWeightsA]
    have hx_inj :
        Function.Injective (fun i : Fin 3 ↦ Complex.I * (⟪equilateralMeans i, ξ⟫ : ℂ)) := by
      have hi0 : ⟪equilateralMeans 0, ξ⟫ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [equilateralMeans, ξ, Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
        norm_num
      have hi1 : ⟪equilateralMeans 1, ξ⟫ = 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [equilateralMeans, ξ, Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
        norm_num
      have hi2 : ⟪equilateralMeans 2, ξ⟫ = 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [equilateralMeans, ξ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.toLp_apply,
          RCLike.inner_apply, conj_trivial]
        norm_num
      intro i j hij
      have hij' : (⟪equilateralMeans i, ξ⟫ : ℂ) = (⟪equilateralMeans j, ξ⟫ : ℂ) :=
        mul_left_cancel₀ Complex.I_ne_zero hij
      have hij_real : ⟪equilateralMeans i, ξ⟫ = ⟪equilateralMeans j, ξ⟫ :=
        Complex.ofReal_injective hij'
      have hvals : ∀ l : Fin 3, ⟪equilateralMeans l, ξ⟫ = (![(0 : ℝ), 2, 1]) l := by
        intro l
        fin_cases l
        · exact hi0
        · exact hi1
        · exact hi2
      rw [hvals i, hvals j] at hij_real
      fin_cases i <;> fin_cases j <;> simp at hij_real ⊢
    obtain ⟨σ, hσ, _⟩ := existsUnique_perm_of_weightedPowerSum_eq ha_ne hx_inj
      (fun n _ ↦ hpow_eq n)
    have h0 := congrArg Complex.re (hσ 0).1
    simp only [Complex.ofReal_re, equilateralWeightsA, equilateralWeightsB, Finsupp.onFinset_apply,
      Matrix.cons_val_zero, NNReal.coe_div, NNReal.coe_ofNat] at h0
    rcases hσ0 : σ 0 with ⟨val, hlt⟩
    rw [hσ0] at h0
    interval_cases val <;> norm_num at h0

end NonVacuityAndErrata

end Papers.arxiv_2111_10834

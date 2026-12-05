module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Jingkang Yang, Fangshuo
   Liao, Arindam Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis,
   "GIST: Distributed Training for Large-Scale Graph Convolutional Networks", ICML 2022 /
   arXiv:2102.10424 (updated 2022-03-14), https://arxiv.org/abs/2102.10424. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Papers.arxiv_2102_10424.GraphAndFeatures

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Infinite-Width NTK and GIST-K Spectrum

This module establishes the symmetry, positive semidefiniteness, strict positive definiteness, and
two-sided minimum eigenvalue bounds for the infinite-width Gram matrix `hInf` (`\mathbf{H}^\infty`)
and the `GIST-K` kernel `gistKInf` (`\mathbf{G}^\infty = \bar{\mathbf{A}} \mathbf{H}^\infty
\bar{\mathbf{A}}`) from ICML 2022 / `arXiv:2102.10424`.

## Main declarations

- **Kernel integral representation, symmetry, and positive semidefiniteness**:
  `hInf_apply_eq_integral`, `dotProduct_hInf_mulVec_eq`, `isSymm_hInf`, `isHermitian_hInf`,
  `posSemidef_hInf`, `isHermitian_gistKInf`, `posSemidef_gistKInf`.
- **Gaussian open-positivity, hyperplane avoidance, and `hInf` positive definiteness**:
  `isOpenPosMeasure_stdGaussian`, `nonParallel_kernel_avoidance`, `posDef_hInf`,
  `posDef_hInf_of_nontrivial`, `minEigenvalue_hInf_pos`.
- **`GIST-K` positive definiteness and two-sided spectral bounds on `λ₀`**:
  `posDef_gistKInf`, `posDef_gistKInf_of_nontrivial`, `minEigenvalue_gistKInf_pos`,
  `minEigenvalue_hInf_mul_sq_le_minEigenvalue_gistKInf`, `hInf_entry_le`, `hInf_diag_eq`,
  `hInf_trace_le`, `trace_gistKInf_le_four_mul_trace_hInf`, `minEigenvalue_gistKInf_le_two_div_m`.

## Source correspondence

Corresponds to `example_paper.tex` (ICML 2022 / `arXiv:2102.10424`, updated 2022-03-14):
- Appendix C.4 (`\mathbf{H}^\infty`, `\mathbf{G}^\infty`, `example_paper.tex:1204-1213`):
  positive semidefiniteness of `hInf` and `gistKInf`, Du et al. (2019) proof of
  `\lambda_{\min}(\mathbf{H}^\infty) > 0` under Property 2, strict positivity of
  `\lambda_0 = \lambda_{\min}(\mathbf{G}^\infty)` under Assumption 2, the exact congruence
  lower bound `\lambda_{\min}(\mathbf{H}^\infty) \lambda_{\min}(\bar{\mathbf{A}})^2 \le \lambda_0`
  (supplying the omitted square on `\lambda_{\min}(\bar{\mathbf{A}})` at
  `example_paper.tex:1212`), and the upper bound `\lambda_0 \le 2 / m`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10424

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Kernel Integral Representation, Symmetry, and Positive Semidefiniteness -/

section KernelPSD

private lemma measurable_inner_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x : E) :
    Measurable (fun θ : E ↦ if 0 ≤ ⟪x, θ⟫_ℝ then (1 : ℝ) else 0) :=
  Measurable.ite (isClosed_le continuous_const (innerSL ℝ x).continuous).measurableSet
    measurable_const measurable_const

private lemma measurable_inner_nonneg_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (x y : E) :
    Measurable (fun θ : E ↦ if 0 ≤ ⟪x, θ⟫_ℝ ∧ 0 ≤ ⟪y, θ⟫_ℝ then (1 : ℝ) else 0) := by
  have hset : MeasurableSet {θ : E | 0 ≤ ⟪x, θ⟫_ℝ ∧ 0 ≤ ⟪y, θ⟫_ℝ} :=
    (isClosed_le continuous_const (innerSL ℝ x).continuous).measurableSet.inter
      (isClosed_le continuous_const (innerSL ℝ y).continuous).measurableSet
  exact Measurable.ite hset measurable_const measurable_const

private lemma integrable_inner_nonneg_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x y : E) :
    Integrable (fun θ : E ↦ if 0 ≤ ⟪x, θ⟫_ℝ ∧ 0 ≤ ⟪y, θ⟫_ℝ then (1 : ℝ) else 0)
      (stdGaussian E) := by
  refine Integrable.of_bound (measurable_inner_nonneg_pair x y).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs <;> norm_num

private lemma integrable_ntkFeature_norm_sq {V : Type*} [Fintype V] {d : ℕ}
    (v : V → EuclideanSpace ℝ (Fin d)) (c : V → ℝ) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦
      ‖∑ i : V, (c i * if 0 ≤ ⟪v i, θ⟫_ℝ then (1 : ℝ) else 0) • v i‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hm : Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦
      ‖∑ i : V, (c i * if 0 ≤ ⟪v i, θ⟫_ℝ then (1 : ℝ) else 0) • v i‖ ^ 2) := by
    refine (Finset.measurable_sum _ fun i _ ↦ ?_).norm.pow_const 2
    exact (measurable_const.mul (measurable_inner_nonneg (v i))).smul_const (v i)
  let B : ℝ := ∑ i : V, |c i| * ‖v i‖
  refine Integrable.of_bound hm.aestronglyMeasurable (B ^ 2)
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hnorm_le :
      ‖∑ i : V, (c i * if 0 ≤ ⟪v i, θ⟫_ℝ then (1 : ℝ) else 0) • v i‖ ≤ B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) ?_) (norm_nonneg _)
    split_ifs <;> norm_num
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- Entry `(i, j)` of `hInf` as a Gaussian integral of the active-neuron Gram product. -/
theorem hInf_apply_eq_integral {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d)) (i j : V) :
    hInf G m X i j =
      (m : ℝ)⁻¹ *
        ∫ θ : EuclideanSpace ℝ (Fin d),
          (if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ ∧
              0 ≤ ⟪transformedFeature G X j, θ⟫_ℝ then
            ⟪transformedFeature G X i, transformedFeature G X j⟫_ℝ
          else 0)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [hInf_apply, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  split_ifs <;> simp only [mul_one, mul_zero]

/-- Quadratic-form integral representation `cᵀ H^∞ c = m⁻¹ E[‖∑ i, c_i I{⟪x̂_i, θ⟫ ≥ 0} x̂_i‖²]`. -/
theorem dotProduct_hInf_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d)) (c : V → ℝ) :
    c ⬝ᵥ (hInf G m X *ᵥ c) =
      (m : ℝ)⁻¹ *
        ∫ θ : EuclideanSpace ℝ (Fin d),
          ‖∑ i : V,
              (c i * if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ then (1 : ℝ) else 0) •
                transformedFeature G X i‖ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let φ : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun i θ ↦
    (c i * if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ then (1 : ℝ) else 0) •
      transformedFeature G X i
  have hpair_eq : ∀ i j : V,
      (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪φ i θ, φ j θ⟫_ℝ) =
        fun θ ↦ (c i * c j * ⟪transformedFeature G X i, transformedFeature G X j⟫_ℝ) *
          (if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ ∧
              0 ≤ ⟪transformedFeature G X j, θ⟫_ℝ then (1 : ℝ) else 0) := fun i j ↦ by
    funext θ
    dsimp only [φ]
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hi : 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ <;>
      by_cases hj : 0 ≤ ⟪transformedFeature G X j, θ⟫_ℝ <;>
      simp only [hi, hj, ↓reduceIte, and_self, and_true, and_false, mul_one, mul_zero, zero_mul]
    ring
  have hint_pair : ∀ i j : V,
      Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪φ i θ, φ j θ⟫_ℝ)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun i j ↦ by
    rw [hpair_eq i j]
    exact (integrable_inner_nonneg_pair _ _).const_mul _
  have hnorm_sq : ∀ θ : EuclideanSpace ℝ (Fin d),
      ∑ i : V, ∑ j : V, ⟪φ i θ, φ j θ⟫_ℝ = ‖∑ i : V, φ i θ‖ ^ 2 := fun θ ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact (Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _).symm
  calc
    c ⬝ᵥ (hInf G m X *ᵥ c)
      = ∑ i : V, ∑ j : V, c i * (hInf G m X i j * c j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ i : V, ∑ j : V,
          (m : ℝ)⁻¹ * ∫ θ : EuclideanSpace ℝ (Fin d), ⟪φ i θ, φ j θ⟫_ℝ
            ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hInf_apply, hpair_eq i j, integral_const_mul]; ring
    _ = (m : ℝ)⁻¹ * ∑ i : V,
          ∫ θ : EuclideanSpace ℝ (Fin d), (∑ j : V, ⟪φ i θ, φ j θ⟫_ℝ)
            ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
          simp_rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_pair i j).symm
    _ = (m : ℝ)⁻¹ *
          ∫ θ : EuclideanSpace ℝ (Fin d), ‖∑ i : V, φ i θ‖ ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
          congr 1
          rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_pair i j]
          simp_rw [hnorm_sq]

/-- Symmetry (`IsSymm`) of the infinite-width Gram matrix `hInf`. -/
theorem isSymm_hInf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d)) :
    (hInf G m X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hInf_apply]
  rw [real_inner_comm (transformedFeature G X j) (transformedFeature G X i)]
  simp_rw [and_comm (a := 0 ≤ ⟪transformedFeature G X j, _⟫_ℝ)]

/-- Real symmetry (`IsHermitian`) of the infinite-width Gram matrix `hInf`. -/
theorem isHermitian_hInf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d)) :
    (hInf G m X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hInf G m X)

/-- Positive semidefiniteness of the infinite-width Gram matrix `hInf`. -/
theorem posSemidef_hInf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d)) :
    (hInf G m X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_hInf G m X) fun c ↦ ?_
  rw [star_trivial, dotProduct_hInf_mulVec_eq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Positive semidefiniteness of the infinite-width `GIST-K` matrix `gistKInf`. -/
theorem posSemidef_gistKInf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d)) :
    (gistKInf G m X).PosSemidef := by
  rw [gistKInf_def]
  have hA : (aggMatrix G)ᴴ = aggMatrix G := (isHermitian_aggMatrix G).eq
  have h := (posSemidef_hInf G m X).conjTranspose_mul_mul_same (aggMatrix G)
  rwa [hA] at h

/-- Real symmetry (`IsHermitian`) of the infinite-width `GIST-K` matrix `gistKInf`. -/
theorem isHermitian_gistKInf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d)) :
    (gistKInf G m X).IsHermitian :=
  (posSemidef_gistKInf G m X).isHermitian

end KernelPSD

/-! ### 2. Gaussian Open-Positivity, Hyperplane Avoidance, and `hInf` Positive Definiteness -/

section DuEtAlPosDef

/-- The standard Gaussian measure `stdGaussian (EuclideanSpace ℝ (Fin d))` assigns strictly
positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_stdGaussian (d : ℕ) :
    Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [← map_pi_eq_stdGaussian]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).isOpenPosMeasure_map
    (WithLp.equiv 2 (Fin d → ℝ)).symm.surjective

private lemma exists_inner_zero_and_inner_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : u ≠ 0) (hnp : NonParallel u v) :
    ∃ w : E, ⟪u, w⟫_ℝ = 0 ∧ ⟪v, w⟫_ℝ ≠ 0 := by
  by_contra h
  push Not at h
  let c : ℝ := ⟪u, v⟫_ℝ / ‖u‖ ^ 2
  let w : E := v - c • u
  have huw : ⟪u, w⟫_ℝ = 0 := by
    dsimp only [w, c]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    field_simp [hnu]
    ring
  have hvw : ⟪v, w⟫_ℝ = 0 := h w huw
  have hww : ‖w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      ⟪w, w⟫_ℝ = ⟪v - c • u, w⟫_ℝ := rfl
      _ = ⟪v, w⟫_ℝ - c * ⟪u, w⟫_ℝ := by rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [hvw, huw, mul_zero, sub_zero]
  have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hww)
  have hv_eq : v = c • u := sub_eq_zero.mp hw0
  exact ((nonParallel_iff u v).mp hnp c).2 hv_eq

private lemma nonParallel_kernel_avoidance_finset {V E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : V → E)
    (hv_ne : ∀ i, v i ≠ 0) (hv_np : ∀ i j, i ≠ j → NonParallel (v i) (v j))
    (i₀ : V) (S : Finset V) (hi₀ : i₀ ∉ S) :
    ∃ w₀ : E, ⟪v i₀, w₀⟫_ℝ = 0 ∧ ∀ j ∈ S, ⟪v j, w₀⟫_ℝ ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, inner_zero_right _, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a S ha ih =>
      have hai₀ : a ≠ i₀ := fun h ↦ hi₀ (h ▸ Finset.mem_insert_self a S)
      have hi₀S : i₀ ∉ S := fun h ↦ hi₀ (Finset.mem_insert_of_mem h)
      obtain ⟨w, hw0, hwS⟩ := ih hi₀S
      by_cases hwa : ⟪v a, w⟫_ℝ ≠ 0
      · refine ⟨w, hw0, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact hwa
        · exact hwS j hjS
      · push Not at hwa
        obtain ⟨u, hu0, hua⟩ :=
          exists_inner_zero_and_inner_ne_zero (hv_ne i₀) (hv_np i₀ a hai₀.symm)
        let bad : Finset ℝ := insert 0 (S.image fun j ↦ -⟪v j, w⟫_ℝ / ⟪v j, u⟫_ℝ)
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
        have ht0 : t ≠ 0 := fun h ↦ ht (h ▸ Finset.mem_insert_self 0 _)
        refine ⟨w + t • u, ?_, fun j hj ↦ ?_⟩
        · rw [inner_add_right, real_inner_smul_right, hw0, hu0, mul_zero, add_zero]
        · rcases Finset.mem_insert.mp hj with rfl | hjS
          · rw [inner_add_right, real_inner_smul_right, hwa, zero_add]
            exact mul_ne_zero ht0 hua
          · rw [inner_add_right, real_inner_smul_right]
            intro hzero
            by_cases hju : ⟪v j, u⟫_ℝ = 0
            · rw [hju, mul_zero, add_zero] at hzero
              exact hwS j hjS hzero
            · have ht_eq : t = -⟪v j, w⟫_ℝ / ⟪v j, u⟫_ℝ := by
                have hmul : t * ⟪v j, u⟫_ℝ = -⟪v j, w⟫_ℝ := eq_neg_of_add_eq_zero_right hzero
                exact eq_div_of_mul_eq hju hmul
              exact ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hjS, ht_eq.symm⟩))

/-- Hyperplane avoidance for pairwise non-parallel nonzero vectors (Du et al., 2019): for any
index `i₀`, there exists a vector `w₀` orthogonal to `v i₀` and non-orthogonal to every
`v j` (`j ≠ i₀`). -/
theorem nonParallel_kernel_avoidance {V E : Type*} [Finite V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : V → E)
    (hv_ne : ∀ i, v i ≠ 0) (hv_np : ∀ i j, i ≠ j → NonParallel (v i) (v j)) (i₀ : V) :
    ∃ w₀ : E, ⟪v i₀, w₀⟫_ℝ = 0 ∧ ∀ j, j ≠ i₀ → ⟪v j, w₀⟫_ℝ ≠ 0 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨w₀, hw0, hS⟩ := nonParallel_kernel_avoidance_finset v hv_ne hv_np i₀
    (Finset.univ.erase i₀) (Finset.notMem_erase i₀ Finset.univ)
  exact ⟨w₀, hw0, fun j hj ↦ hS j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)⟩

/-- **Du et al. (2019) positive definiteness of `H^∞`**: whenever `0 < m`, all transformed node
features `\hat{x}_i` are nonzero, and distinct nodes have non-parallel transformed features
(`\label{none-parallel}`), the infinite-width NTK matrix `hInf G m X` is positive definite. -/
theorem posDef_hInf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} {m : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hnp : TransformedNonParallel G X)
    (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0) :
    (hInf G m X).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_hInf G m X) fun c hc ↦ ?_
  have hnonneg : 0 ≤ c ⬝ᵥ (hInf G m X *ᵥ c) := by
    simpa only [star_trivial] using (posSemidef_hInf G m X).dotProduct_mulVec_nonneg c
  rw [star_trivial]
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_inv_ne : (m : ℝ)⁻¹ ≠ 0 := (inv_pos.mpr hm_pos).ne'
  rw [dotProduct_hInf_mulVec_eq] at hzero
  have hint0 :
      ∫ θ : EuclideanSpace ℝ (Fin d),
        ‖∑ i : V,
            (c i * if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ then (1 : ℝ) else 0) •
              transformedFeature G X i‖ ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 :=
    (mul_eq_zero.mp hzero.symm).resolve_left hm_inv_ne
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun θ ↦
    ∑ i : V, (c i * if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ then (1 : ℝ) else 0) •
      transformedFeature G X i
  have hae_sq : (fun θ ↦ ‖F θ‖ ^ 2) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_ntkFeature_norm_sq (transformedFeature G X) c)).mp hint0
  have hae_F : ∀ᵐ θ ∂stdGaussian (EuclideanSpace ℝ (Fin d)), F θ = 0 := by
    filter_upwards [hae_sq] with θ hθ
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hθ))
  have hc_zero : ∀ i₀ : V, c i₀ = 0 := fun i₀ ↦ by
    obtain ⟨w₀, hw0, hw_ne⟩ := nonParallel_kernel_avoidance (transformedFeature G X)
      hxhat_ne (transformedNonParallel_iff G X |>.mp hnp) i₀
    let W₀ : Set (EuclideanSpace ℝ (Fin d)) :=
      ⋂ j ∈ Finset.univ.erase i₀,
        if 0 < ⟪transformedFeature G X j, w₀⟫_ℝ then
          {θ | 0 < ⟪transformedFeature G X j, θ⟫_ℝ}
        else {θ | ⟪transformedFeature G X j, θ⟫_ℝ < 0}
    have hW₀_open : IsOpen W₀ := by
      refine isOpen_biInter_finset fun j _ ↦ ?_
      split_ifs
      · exact isOpen_lt continuous_const (innerSL ℝ (transformedFeature G X j)).continuous
      · exact isOpen_lt (innerSL ℝ (transformedFeature G X j)).continuous continuous_const
    have hw₀_mem : w₀ ∈ W₀ := by
      rw [mem_iInter₂]
      intro j hj
      have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      split_ifs with hpos
      · exact hpos
      · exact lt_of_le_of_ne (not_lt.mp hpos) (hw_ne j hj_ne)
    have hcont_line : Continuous (fun t : ℝ ↦ w₀ + t • transformedFeature G X i₀) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hpre_open : IsOpen ((fun t : ℝ ↦ w₀ + t • transformedFeature G X i₀) ⁻¹' W₀) :=
      hW₀_open.preimage hcont_line
    have h0_mem : (0 : ℝ) ∈ (fun t : ℝ ↦ w₀ + t • transformedFeature G X i₀) ⁻¹' W₀ := by
      simpa using hw₀_mem
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
    have hplus_mem : w₀ + (δ / 2) • transformedFeature G X i₀ ∈ W₀ :=
      hball (by
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
          abs_of_pos hδ_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith)
    have hminus_mem : w₀ + (-(δ / 2)) • transformedFeature G X i₀ ∈ W₀ :=
      hball (by
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_div,
          abs_of_pos hδ_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith)
    let Uplus : Set (EuclideanSpace ℝ (Fin d)) :=
      W₀ ∩ {θ | 0 < ⟪transformedFeature G X i₀, θ⟫_ℝ}
    let Uminus : Set (EuclideanSpace ℝ (Fin d)) :=
      W₀ ∩ {θ | ⟪transformedFeature G X i₀, θ⟫_ℝ < 0}
    have hUplus_open : IsOpen Uplus :=
      hW₀_open.inter (isOpen_lt continuous_const (innerSL ℝ (transformedFeature G X i₀)).continuous)
    have hUminus_open : IsOpen Uminus :=
      hW₀_open.inter (isOpen_lt (innerSL ℝ (transformedFeature G X i₀)).continuous continuous_const)
    have hxi0_sq_pos : 0 < ‖transformedFeature G X i₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hxhat_ne i₀))
    have hUplus_ne : Uplus.Nonempty := by
      refine ⟨w₀ + (δ / 2) • transformedFeature G X i₀, hplus_mem, ?_⟩
      rw [mem_ofPred_eq, inner_add_right, real_inner_smul_right, hw0, zero_add,
        real_inner_self_eq_norm_sq]
      exact mul_pos (half_pos hδ_pos) hxi0_sq_pos
    have hUminus_ne : Uminus.Nonempty := by
      refine ⟨w₀ + (-(δ / 2)) • transformedFeature G X i₀, hminus_mem, ?_⟩
      rw [mem_ofPred_eq, inner_add_right, real_inner_smul_right, hw0, zero_add,
        real_inner_self_eq_norm_sq]
      nlinarith
    have hopenPos : Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      isOpenPosMeasure_stdGaussian d
    have hnull : stdGaussian (EuclideanSpace ℝ (Fin d)) {θ | F θ ≠ 0} = 0 := ae_iff.mp hae_F
    have exists_zero_on : ∀ (U : Set (EuclideanSpace ℝ (Fin d))),
        IsOpen U → U.Nonempty → ∃ θ ∈ U, F θ = 0 := fun U hUo hUne ↦ by
      by_contra hno
      push Not at hno
      have hsub : U ⊆ {θ | F θ ≠ 0} := fun θ hθ ↦ hno θ hθ
      exact hUo.measure_ne_zero (stdGaussian (EuclideanSpace ℝ (Fin d))) hUne
        (measure_mono_null hsub hnull)
    obtain ⟨θ₁, ⟨hθ₁_W, hθ₁_pos⟩, hF₁_zero⟩ := exists_zero_on Uplus hUplus_open hUplus_ne
    obtain ⟨θ₂, ⟨hθ₂_W, hθ₂_neg⟩, hF₂_zero⟩ := exists_zero_on Uminus hUminus_open hUminus_ne
    have h_other_eq : ∀ j ∈ Finset.univ.erase i₀,
        (if 0 ≤ ⟪transformedFeature G X j, θ₁⟫_ℝ then (1 : ℝ) else 0) =
          if 0 ≤ ⟪transformedFeature G X j, θ₂⟫_ℝ then (1 : ℝ) else 0 := fun j hj ↦ by
      have hm₁ := (mem_iInter₂.mp hθ₁_W) j hj
      have hm₂ := (mem_iInter₂.mp hθ₂_W) j hj
      split_ifs at hm₁ hm₂ with hpos
      · rw [mem_ofPred_eq] at hm₁ hm₂
        simp only [hm₁.le, hm₂.le, ↓reduceIte]
      · rw [mem_ofPred_eq] at hm₁ hm₂
        simp only [hm₁.not_ge, hm₂.not_ge, ↓reduceIte]
    have hF₁ : F θ₁ =
        c i₀ • transformedFeature G X i₀ +
          ∑ j ∈ Finset.univ.erase i₀,
            (c j * if 0 ≤ ⟪transformedFeature G X j, θ₁⟫_ℝ then (1 : ℝ) else 0) •
              transformedFeature G X j := by
      dsimp only [F]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₁ : 0 ≤ ⟪transformedFeature G X i₀, θ₁⟫_ℝ := (mem_ofPred_eq.mp hθ₁_pos).le
      simp only [hi₁, ↓reduceIte, mul_one]
    have hF₂ : F θ₂ =
        ∑ j ∈ Finset.univ.erase i₀,
          (c j * if 0 ≤ ⟪transformedFeature G X j, θ₂⟫_ℝ then (1 : ℝ) else 0) •
            transformedFeature G X j := by
      dsimp only [F]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hi₂ : ¬ 0 ≤ ⟪transformedFeature G X i₀, θ₂⟫_ℝ := (mem_ofPred_eq.mp hθ₂_neg).not_ge
      simp only [hi₂, ↓reduceIte, mul_zero, zero_smul, zero_add]
    have hsum_eq :
        (∑ j ∈ Finset.univ.erase i₀,
            (c j * if 0 ≤ ⟪transformedFeature G X j, θ₁⟫_ℝ then (1 : ℝ) else 0) •
              transformedFeature G X j) =
          ∑ j ∈ Finset.univ.erase i₀,
            (c j * if 0 ≤ ⟪transformedFeature G X j, θ₂⟫_ℝ then (1 : ℝ) else 0) •
              transformedFeature G X j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [h_other_eq j hj]
    have hsmul0 : c i₀ • transformedFeature G X i₀ = 0 := by
      calc
        c i₀ • transformedFeature G X i₀
          = (c i₀ • transformedFeature G X i₀ +
              ∑ j ∈ Finset.univ.erase i₀,
                (c j * if 0 ≤ ⟪transformedFeature G X j, θ₁⟫_ℝ then (1 : ℝ) else 0) •
                  transformedFeature G X j) -
              ∑ j ∈ Finset.univ.erase i₀,
                (c j * if 0 ≤ ⟪transformedFeature G X j, θ₂⟫_ℝ then (1 : ℝ) else 0) •
                  transformedFeature G X j := by
              rw [hsum_eq, add_sub_cancel_right]
        _ = F θ₁ - F θ₂ := by rw [hF₁, hF₂]
        _ = 0 := by rw [hF₁_zero, hF₂_zero, sub_zero]
    exact (smul_eq_zero.mp hsmul0).resolve_right (hxhat_ne i₀)
  exact hc (funext hc_zero)

/-- On any graph with at least two vertices, `TransformedNonParallel G X` automatically supplies
nonzero transformed features, making `hInf G m X` positive definite for `0 < m`. -/
theorem posDef_hInf_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {m : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hnp : TransformedNonParallel G X) :
    (hInf G m X).PosDef :=
  posDef_hInf G hm X hnp (transformedFeature_ne_zero_of_nonParallel G hnp)

/-- On a nonempty vertex set, the minimum eigenvalue of `hInf G m X` is strictly positive under
`0 < m`, `TransformedNonParallel G X`, and nonzero transformed features. -/
theorem minEigenvalue_hInf_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {m : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hnp : TransformedNonParallel G X)
    (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0) :
    0 < (isHermitian_hInf G m X).minEigenvalue :=
  (isHermitian_hInf G m X).posDef_iff_minEigenvalue_pos.mp (posDef_hInf G hm X hnp hxhat_ne)

end DuEtAlPosDef

/-! ### 3. `GIST-K` Positive Definiteness and Spectral Congruence Lower Bound -/

section GistKSpectrum

/-- Under `AggMatrixNonzeroMinEig G`, `0 < m`, `TransformedNonParallel G X`, and nonzero
transformed features, the infinite-width `GIST-K` matrix `gistKInf G m X` is positive definite. -/
theorem posDef_gistKInf {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {m : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hagg : AggMatrixNonzeroMinEig G)
    (hnp : TransformedNonParallel G X) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0) :
    (gistKInf G m X).PosDef := by
  rw [gistKInf_def]
  have hA_pd : (aggMatrix G).PosDef := posDef_aggMatrix_of_aggMatrixNonzeroMinEig G hagg
  have hH_pd : (hInf G m X).PosDef := posDef_hInf G hm X hnp hxhat_ne
  have hA_herm : (aggMatrix G)ᴴ = aggMatrix G := (isHermitian_aggMatrix G).eq
  have h := hH_pd.conjTranspose_mul_mul_same hA_pd.mulVec_injective
  rwa [hA_herm] at h

/-- On a graph with at least two vertices, `AggMatrixNonzeroMinEig G`, `0 < m`, and
`TransformedNonParallel G X` imply `(gistKInf G m X).PosDef`. -/
theorem posDef_gistKInf_of_nontrivial {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {m : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hagg : AggMatrixNonzeroMinEig G)
    (hnp : TransformedNonParallel G X) :
    (gistKInf G m X).PosDef :=
  posDef_gistKInf G hm X hagg hnp (transformedFeature_ne_zero_of_nonParallel G hnp)

/-- Strictly positive minimum eigenvalue `λ₀ = (isHermitian_gistKInf G m X).minEigenvalue > 0`
under `AggMatrixNonzeroMinEig G`, `0 < m`, `TransformedNonParallel G X`, and nonzero transformed
features. -/
theorem minEigenvalue_gistKInf_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {m : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hagg : AggMatrixNonzeroMinEig G)
    (hnp : TransformedNonParallel G X) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0) :
    0 < (isHermitian_gistKInf G m X).minEigenvalue :=
  (isHermitian_gistKInf G m X).posDef_iff_minEigenvalue_pos.mp
    (posDef_gistKInf G hm X hagg hnp hxhat_ne)

/-- **Exact spectral congruence lower bound**:
`\lambda_{\min}(\mathbf{H}^\infty) \lambda_{\min}(\bar{\mathbf{A}})^2 \le`
`\lambda_{\min}(\mathbf{G}^\infty)`. Note that `example_paper.tex:1212` states this inequality with
`\lambda_{\min}(\bar{\mathbf{A}})` in place of `\lambda_{\min}(\bar{\mathbf{A}})^2`, omitting the
square from the congruence `\bar{\mathbf{A}} \mathbf{H}^\infty \bar{\mathbf{A}}`. -/
theorem minEigenvalue_hInf_mul_sq_le_minEigenvalue_gistKInf {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) :
    (isHermitian_hInf G m X).minEigenvalue * (isHermitian_aggMatrix G).minEigenvalue ^ 2 ≤
      (isHermitian_gistKInf G m X).minEigenvalue := by
  obtain ⟨i, hi⟩ := (isHermitian_gistKInf G m X).isLeast_range_eigenvalues_minEigenvalue.1
  let u : EuclideanSpace ℝ V := (isHermitian_gistKInf G m X).eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := (isHermitian_gistKInf G m X).eigenvectorBasis.orthonormal.1 i
  have hu_eig : (gistKInf G m X).toEuclideanLin u =
      (isHermitian_gistKInf G m X).minEigenvalue • u := by
    apply WithLp.ofLp_injective 2
    change (gistKInf G m X) *ᵥ ⇑u = ((isHermitian_gistKInf G m X).minEigenvalue • u).ofLp
    rw [(isHermitian_gistKInf G m X).mulVec_eigenvectorBasis i, hi]
    rfl
  have hu_quad : ⟪u, (gistKInf G m X).toEuclideanLin u⟫_ℝ =
      (isHermitian_gistKInf G m X).minEigenvalue := by
    rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have hcongr : ⟪u, (gistKInf G m X).toEuclideanLin u⟫_ℝ =
      ⟪(aggMatrix G).toEuclideanLin u,
        (hInf G m X).toEuclideanLin ((aggMatrix G).toEuclideanLin u)⟫_ℝ := by
    rw [gistKInf_def, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial]
    change ((aggMatrix G * hInf G m X * aggMatrix G) *ᵥ u.ofLp) ⬝ᵥ u.ofLp =
      (hInf G m X *ᵥ (aggMatrix G *ᵥ u.ofLp)) ⬝ᵥ (aggMatrix G *ᵥ u.ofLp)
    rw [dotProduct_comm ((aggMatrix G * hInf G m X * aggMatrix G) *ᵥ u.ofLp),
      dotProduct_comm (hInf G m X *ᵥ (aggMatrix G *ᵥ u.ofLp)),
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isHermitian_aggMatrix G).isSymm.eq]
  have h_inf_rayleigh :
      (isHermitian_hInf G m X).minEigenvalue * ‖(aggMatrix G).toEuclideanLin u‖ ^ 2 ≤
        ⟪(aggMatrix G).toEuclideanLin u,
          (hInf G m X).toEuclideanLin ((aggMatrix G).toEuclideanLin u)⟫_ℝ := by
    simpa only [RCLike.re_to_real] using
      (isHermitian_hInf G m X).minEigenvalue_mul_norm_sq_le_re_inner
        ((aggMatrix G).toEuclideanLin u)
  have hA_norm : (isHermitian_aggMatrix G).minEigenvalue * ‖u‖ ≤
      ‖(aggMatrix G).toEuclideanLin u‖ := by
    have h := (posSemidef_aggMatrix G).eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin u
    rwa [← (isHermitian_aggMatrix G).minEigenvalue_eq_eigenvalues₀_last] at h
  have hA_sq : (isHermitian_aggMatrix G).minEigenvalue ^ 2 ≤
      ‖(aggMatrix G).toEuclideanLin u‖ ^ 2 := by
    have hmin_nn : 0 ≤ (isHermitian_aggMatrix G).minEigenvalue := minEigenvalue_aggMatrix_nonneg G
    rw [hu_norm, mul_one] at hA_norm
    exact pow_le_pow_left₀ hmin_nn hA_norm 2
  have hH_nn : 0 ≤ (isHermitian_hInf G m X).minEigenvalue :=
    (isHermitian_hInf G m X).posSemidef_iff_minEigenvalue_nonneg.mp (posSemidef_hInf G m X)
  calc
    (isHermitian_hInf G m X).minEigenvalue * (isHermitian_aggMatrix G).minEigenvalue ^ 2
      ≤ (isHermitian_hInf G m X).minEigenvalue * ‖(aggMatrix G).toEuclideanLin u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hA_sq hH_nn
    _ ≤ ⟪(aggMatrix G).toEuclideanLin u,
          (hInf G m X).toEuclideanLin ((aggMatrix G).toEuclideanLin u)⟫_ℝ := h_inf_rayleigh
    _ = (isHermitian_gistKInf G m X).minEigenvalue := by rw [← hcongr, hu_quad]

end GistKSpectrum

/-! ### 4. Entrywise, Diagonal, Trace, and `2 / m` Upper Bounds on `λ₀` -/

section UpperBound

/-- Entrywise bound `|H^∞_{ij}| ≤ 1 / m` when all transformed features satisfy `‖x̂_i‖ ≤ 1`. -/
theorem hInf_entry_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d))
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) (i j : V) :
    |hInf G m X i j| ≤ (m : ℝ)⁻¹ := by
  rw [hInf_apply, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  have hint_nn : 0 ≤ ∫ θ : EuclideanSpace ℝ (Fin d),
      (if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ ∧
          0 ≤ ⟪transformedFeature G X j, θ⟫_ℝ then (1 : ℝ) else 0)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    integral_nonneg fun _ ↦ by split_ifs <;> norm_num
  have hint_le : ∫ θ : EuclideanSpace ℝ (Fin d),
      (if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ ∧
          0 ≤ ⟪transformedFeature G X j, θ⟫_ℝ then (1 : ℝ) else 0)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ 1 := by
    calc
      ∫ θ : EuclideanSpace ℝ (Fin d),
          (if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ ∧
              0 ≤ ⟪transformedFeature G X j, θ⟫_ℝ then (1 : ℝ) else 0)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))
        ≤ ∫ _θ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
            integral_mono (integrable_inner_nonneg_pair _ _) (integrable_const 1) fun _ ↦ by
              split_ifs <;> norm_num
      _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hinner_le : |⟪transformedFeature G X i, transformedFeature G X j⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hxhat_le i) (hxhat_le j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hm_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  rw [abs_of_nonneg hint_nn]
  calc
    (m : ℝ)⁻¹ * |⟪transformedFeature G X i, transformedFeature G X j⟫_ℝ| *
        ∫ θ : EuclideanSpace ℝ (Fin d),
          (if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ ∧
              0 ≤ ⟪transformedFeature G X j, θ⟫_ℝ then (1 : ℝ) else 0)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))
      ≤ (m : ℝ)⁻¹ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinner_le hm_nn) hint_le hint_nn (by positivity)
    _ = (m : ℝ)⁻¹ := by ring

private lemma integral_indicator_inner_nonneg_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x : E} (hx : x ≠ 0) :
    ∫ θ : E, (if 0 ≤ ⟪x, θ⟫_ℝ then (1 : ℝ) else 0) ∂stdGaussian E = 1 / 2 := by
  have hae : (fun θ : E ↦ if 0 ≤ ⟪x, θ⟫_ℝ then (1 : ℝ) else 0) =ᵐ[stdGaussian E]
      fun θ ↦ (1 + Real.sign ⟪x, θ⟫_ℝ) / 2 := by
    filter_upwards [ae_inner_ne_zero_stdGaussian hx] with θ hθ
    rcases lt_or_gt_of_ne hθ with hneg | hpos
    · simp only [hneg.not_ge, ↓reduceIte, Real.sign_of_neg hneg]; ring
    · simp only [hpos.le, ↓reduceIte, Real.sign_of_pos hpos]; ring
  rw [integral_congr_ae hae]
  have hdiv : (fun θ : E ↦ (1 + Real.sign ⟪x, θ⟫_ℝ) / 2) =
      fun θ ↦ (1 / 2 : ℝ) * ((1 : ℝ) + Real.sign ⟪x, θ⟫_ℝ) := funext fun _ ↦ by ring
  rw [hdiv, integral_const_mul,
    integral_add (integrable_const 1) (integrable_sign_inner_stdGaussian x),
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_sign_inner_stdGaussian x, add_zero, mul_one]

/-- Exact diagonal entry formula `H^∞_{ii} = ‖x̂_i‖² / (2 m)` whenever `x̂_i ≠ 0`. -/
theorem hInf_diag_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d)) {i : V}
    (hxhat_ne : transformedFeature G X i ≠ 0) :
    hInf G m X i i = ‖transformedFeature G X i‖ ^ 2 / (2 * (m : ℝ)) := by
  rw [hInf_apply, real_inner_self_eq_norm_sq]
  have hsimp : (fun θ : EuclideanSpace ℝ (Fin d) ↦
      if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ ∧
          0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ then (1 : ℝ) else 0) =
      fun θ ↦ if 0 ≤ ⟪transformedFeature G X i, θ⟫_ℝ then (1 : ℝ) else 0 := by
    funext θ
    simp only [and_self]
  rw [hsimp, integral_indicator_inner_nonneg_stdGaussian hxhat_ne]
  ring

/-- Trace upper bound `tr(H^∞) ≤ n / (2 m)` when `∀ i, x̂_i ≠ 0` and `∀ i, ‖x̂_i‖ ≤ 1`. -/
theorem hInf_trace_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (m : ℕ) (X : V → EuclideanSpace ℝ (Fin d))
    (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) :
    (hInf G m X).trace ≤ (Fintype.card V : ℝ) / (2 * (m : ℝ)) := by
  rw [Matrix.trace]
  calc
    ∑ i : V, Matrix.diag (hInf G m X) i
      = ∑ i : V, ‖transformedFeature G X i‖ ^ 2 / (2 * (m : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ hInf_diag_eq G m X (hxhat_ne i)
    _ ≤ ∑ _i : V, 1 / (2 * (m : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right ?_ (by positivity)
          simpa using pow_le_pow_left₀ (norm_nonneg _) (hxhat_le i) 2
    _ = (Fintype.card V : ℝ) / (2 * (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

private lemma posSemidef_four_smul_one_sub_aggMatrix_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((4 : ℝ) • (1 : Matrix V V ℝ) - aggMatrix G * aggMatrix G).PosSemidef := by
  have hA_herm : (aggMatrix G).IsHermitian := isHermitian_aggMatrix G
  have hAA_herm : (aggMatrix G * aggMatrix G).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA_herm.eq]
  have hM_herm : ((4 : ℝ) • (1 : Matrix V V ℝ) - aggMatrix G * aggMatrix G).IsHermitian :=
    (Matrix.isHermitian_one.smul (by simp : IsSelfAdjoint (4 : ℝ))).sub hAA_herm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_herm.isSymm.eq]
  let xLp : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hxx : x ⬝ᵥ x = ‖xLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hAx : (aggMatrix G *ᵥ x) ⬝ᵥ (aggMatrix G *ᵥ x) =
      ‖(aggMatrix G).toEuclideanLin xLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; rfl
  have hnorm : ‖(aggMatrix G).toEuclideanLin xLp‖ ≤ 2 * ‖xLp‖ :=
    (Matrix.l2_opNorm_mulVec (aggMatrix G) xLp).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_aggMatrix_le_two G) (norm_nonneg _))
  have hsq : ‖(aggMatrix G).toEuclideanLin xLp‖ ^ 2 ≤ 4 * ‖xLp‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)
  rw [hxx, hAx]
  linarith

private lemma trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {P Q : Matrix ι ι ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  classical
  let U : Matrix ι ι ℝ := hQ.isHermitian.eigenvectorUnitary
  have hQ_spec : Q = U * Matrix.diagonal hQ.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hQ.isHermitian.spectral_theorem
  have htr : (P * Q).trace =
      ((Uᴴ * P * U) * Matrix.diagonal hQ.isHermitian.eigenvalues).trace := by
    calc
      (P * Q).trace
        = (P * (U * Matrix.diagonal hQ.isHermitian.eigenvalues * Uᴴ)).trace :=
            congrArg (fun M ↦ (P * M).trace) hQ_spec
      _ = ((P * U) * Matrix.diagonal hQ.isHermitian.eigenvalues * Uᴴ).trace := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = (Uᴴ * (P * U) * Matrix.diagonal hQ.isHermitian.eigenvalues).trace :=
            Matrix.trace_mul_cycle (P * U) (Matrix.diagonal hQ.isHermitian.eigenvalues) Uᴴ
      _ = ((Uᴴ * P * U) * Matrix.diagonal hQ.isHermitian.eigenvalues).trace := by
            rw [Matrix.mul_assoc Uᴴ P U]
  rw [htr]
  have hPU : (Uᴴ * P * U).PosSemidef := hP.conjTranspose_mul_mul_same U
  have hdiag_sum :
      ((Uᴴ * P * U) * Matrix.diagonal hQ.isHermitian.eigenvalues).trace =
        ∑ i : ι, (Uᴴ * P * U) i i * hQ.isHermitian.eigenvalues i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [hdiag_sum]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hPU.diag_nonneg (hQ.eigenvalues_nonneg i)

/-- Trace bound `tr(\bar{A} H^∞ \bar{A}) ≤ 4 tr(H^∞)` via eigenbasis PSD trace nonnegativity. -/
theorem trace_gistKInf_le_four_mul_trace_hInf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) :
    (gistKInf G m X).trace ≤ 4 * (hInf G m X).trace := by
  have hnonneg := trace_mul_nonneg_of_posSemidef
    (posSemidef_four_smul_one_sub_aggMatrix_sq G) (posSemidef_hInf G m X)
  have htr_comm : (aggMatrix G * aggMatrix G * hInf G m X).trace = (gistKInf G m X).trace := by
    rw [gistKInf_def, Matrix.mul_assoc, Matrix.trace_mul_comm]
  have htr_sub :
      (((4 : ℝ) • (1 : Matrix V V ℝ) - aggMatrix G * aggMatrix G) * hInf G m X).trace =
        4 * (hInf G m X).trace - (gistKInf G m X).trace := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, htr_comm]
  linarith

/-- Spectral upper bound `λ₀ = λ_min(G^∞) ≤ 2 / m` for normalized transformed features
(`‖x̂_i‖ ≤ 1`, `x̂_i ≠ 0`) on a nonempty graph with `0 < m`. -/
theorem minEigenvalue_gistKInf_le_two_div_m {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {m : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) :
    (isHermitian_gistKInf G m X).minEigenvalue ≤ 2 / (m : ℝ) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmin_trace :
      (Fintype.card V : ℝ) * (isHermitian_gistKInf G m X).minEigenvalue ≤
        (gistKInf G m X).trace := by
    rw [(isHermitian_gistKInf G m X).trace_eq_sum_eigenvalues]
    calc
      (Fintype.card V : ℝ) * (isHermitian_gistKInf G m X).minEigenvalue
        = ∑ _i : V, (isHermitian_gistKInf G m X).minEigenvalue := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : V, (isHermitian_gistKInf G m X).eigenvalues i :=
          Finset.sum_le_sum fun i _ ↦ (isHermitian_gistKInf G m X).minEigenvalue_le_eigenvalues i
  have hle_mul :
      (Fintype.card V : ℝ) * (isHermitian_gistKInf G m X).minEigenvalue ≤
        (Fintype.card V : ℝ) * (2 / (m : ℝ)) := by
    calc
      (Fintype.card V : ℝ) * (isHermitian_gistKInf G m X).minEigenvalue
        ≤ (gistKInf G m X).trace := hmin_trace
      _ ≤ 4 * (hInf G m X).trace := trace_gistKInf_le_four_mul_trace_hInf G m X
      _ ≤ 4 * ((Fintype.card V : ℝ) / (2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (hInf_trace_le G m X hxhat_ne hxhat_le) (by norm_num)
      _ = (Fintype.card V : ℝ) * (2 / (m : ℝ)) := by
          field_simp [hm_pos.ne']
          ring
  exact le_of_mul_le_mul_left hle_mul hn_pos

end UpperBound

end Papers.arxiv_2102_10424

end

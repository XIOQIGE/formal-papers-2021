module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Shchegolev, "On rate of
   convergence estimates for homogeneous discrete-time nonlinear Markov chains",
   arXiv:2105.09677, https://arxiv.org/abs/2105.09677. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09677.MainTheorems
public import TauCeti.Probability.Kernel.Matrix.Basic

import PaperLib.Probability.Coupling.PseudoMinorization
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Concrete Four-State Nonlinear Markov Chain Examples

Formalization of the two four-state nonlinear Markov chain examples in Section 3 of Shchegolev
(`arXiv:2105.09677`):

1. **Section 3.1 (`example1Kernel`, `0 < γ < 1/4`)**: one-step constants are `α = 0.004` (`1/250`)
   and sharp Lipschitz constant `λ = 2 * γ` (corrected from `λ = γ`), so the one-step condition
   `λ ≤ α` holds only for `γ ≤ 0.002`; meanwhile the two-step kernel satisfies `α₂ = 0.503992`
   (`62999 / 125000`) and `λ₂ ≤ γ < α₂`, guaranteeing existence and uniqueness of the invariant
   measure and exponential convergence for all `0 < γ < 1/4`.
2. **Section 3.2 (`example2Kernel`, `0 < γ < 1/2`)**: one-step constants have `α = 0` and
   `λ = γ > α`, so the one-step result is inapplicable; meanwhile the two-step kernel satisfies
   `α₂ = 1/2` and `λ₂ = γ / 2 < α₂`, guaranteeing existence and uniqueness of the invariant
   measure and exponential convergence for all `0 < γ < 1/2`.

## Main declarations

* `Papers.arxiv_2105_09677.ofMatrixFamily`: constructor for finite-state nonlinear Markov
  kernels from row-stochastic matrix families.
* `Papers.arxiv_2105_09677.tvDist_fin_eq_sum`: total variation distance on `Fin n` as the `ℓ¹`
  sum of singleton mass differences.
* `Papers.arxiv_2105_09677.example1Kernel`, `example1_twoStepKernel_entries`,
  `example1_oneStep_alpha`, `example1_oneStep_lambda`, `example1_twoStep_alpha₂`,
  `example1_twoStep_lambda₂`, `example1_converges`: Section 3.1 nonlinear Markov chain.
* `Papers.arxiv_2105_09677.example2Kernel`, `example2_twoStepKernel_entries`,
  `example2_not_oneStep_alpha_pos`, `example2_oneStep_lambda`, `example2_twoStep_alpha₂`,
  `example2_twoStep_lambda₂`, `example2_converges`: Section 3.2 nonlinear Markov chain.

## Source correspondence

* `main.tex` (`arXiv:2105.09677`, Section 3):
  * Subsection 3.1 (lines 296–353): `example1Kernel` and `example1_*`.
  * Subsection 3.2 (lines 354–387): `example2Kernel` and `example2_*`.

## Formalization Notes

* Section 3.1 (line 316): the sharp one-step Lipschitz constant under the paper's normalization
  `‖μ - ν‖_TV = ∑ |μᵢ - νᵢ|` is `λ = 2 * γ` (not `λ = γ`), so `λ ≤ α = 0.004` holds for
  `γ ≤ 0.002` rather than `γ ≤ 0.004`.
* Section 3.1 (lines 338–339): in the displayed matrix for `P_{μ₂}`, entries `(1, 3)` and
  `(1, 4)` (0-indexed `(0, 2)` and `(0, 3)`) appear with `+ ζ(γ, μ, -0.499)` instead of
  `- ζ(γ, μ, -0.499)`; `example1_twoStepKernel_entries` records the exact two-step matrix.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2105_09677

section FiniteMatrixHelper

/-- Construct a `NonlinearMarkovKernel (Fin n)` from a family of row-stochastic real matrices. -/
noncomputable def ofMatrixFamily {n : ℕ}
    (M : ProbabilityMeasure (Fin n) → Fin n → Fin n → ℝ)
    (hnonneg : ∀ μ i j, 0 ≤ M μ i j)
    (hsum : ∀ μ i, ∑ j : Fin n, M μ i j = 1) :
    NonlinearMarkovKernel (Fin n) where
  step μ := Matrix.rowStochastic.toKernel
    ⟨fun i j ↦ NNReal.mk (M μ i j) (hnonneg μ i j),
      Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun i ↦
        NNReal.eq (by simp only [NNReal.coe_sum, NNReal.coe_mk, NNReal.coe_one, hsum μ i])⟩⟩
  isMarkov _ := inferInstance

/-- Definitional unfolding of `ofMatrixFamily`. -/
theorem ofMatrixFamily_def {n : ℕ}
    (M : ProbabilityMeasure (Fin n) → Fin n → Fin n → ℝ)
    (hnonneg : ∀ μ i j, 0 ≤ M μ i j)
    (hsum : ∀ μ i, ∑ j : Fin n, M μ i j = 1) :
    ofMatrixFamily M hnonneg hsum =
      ⟨fun μ ↦ Matrix.rowStochastic.toKernel
        ⟨fun i j ↦ NNReal.mk (M μ i j) (hnonneg μ i j),
          Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun i ↦
            NNReal.eq (by
              simp only [NNReal.coe_sum, NNReal.coe_mk, NNReal.coe_one, hsum μ i])⟩⟩,
        fun _ ↦ inferInstance⟩ :=
  rfl

/-- Row-entry evaluation of `ofMatrixFamily`. -/
@[simp]
theorem ofMatrixFamily_real_apply_singleton {n : ℕ}
    (M : ProbabilityMeasure (Fin n) → Fin n → Fin n → ℝ)
    (hnonneg : ∀ μ i j, 0 ≤ M μ i j)
    (hsum : ∀ μ i, ∑ j : Fin n, M μ i j = 1)
    (μ : ProbabilityMeasure (Fin n)) (i j : Fin n) :
    ((ofMatrixFamily M hnonneg hsum μ) i).real {j} = M μ i j := by
  rw [ofMatrixFamily, measureReal_def, Matrix.rowStochastic.toKernel_apply_singleton]
  simp only [ENNReal.coe_toReal, NNReal.coe_mk]

/-- One-step distribution masses for `ofMatrixFamily`. -/
theorem oneStepLaw_ofMatrixFamily_real_singleton {n : ℕ}
    (M : ProbabilityMeasure (Fin n) → Fin n → Fin n → ℝ)
    (hnonneg : ∀ μ i j, 0 ≤ M μ i j)
    (hsum : ∀ μ i, ∑ j : Fin n, M μ i j = 1)
    (μ : ProbabilityMeasure (Fin n)) (j : Fin n) :
    (oneStepLaw (ofMatrixFamily M hnonneg hsum) μ : Measure (Fin n)).real {j} =
      ∑ i : Fin n, (μ : Measure (Fin n)).real {i} * M μ i j := by
  have h := Kernel.comp_apply_singleton_eq_vecMul
    (ofMatrixFamily M hnonneg hsum μ) (μ : Measure (Fin n)) j
  have hcoe := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
  simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul] at hcoe
  change (oneStepLaw (ofMatrixFamily M hnonneg hsum) μ : Measure (Fin n)).real {j} =
    ∑ i : Fin n, ((μ : Measure (Fin n)) {i}).toNNReal *
      (((ofMatrixFamily M hnonneg hsum μ).toMatrix i j : ℝ≥0) : ℝ) at hcoe
  rw [hcoe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hμi : (((μ : Measure (Fin n)) {i}).toNNReal : ℝ) = (μ : Measure (Fin n)).real {i} := rfl
  have hMij : ((ofMatrixFamily M hnonneg hsum μ).toMatrix i j : ℝ) = M μ i j := by
    rw [← ofMatrixFamily_real_apply_singleton M hnonneg hsum μ i j, Kernel.toMatrix_apply,
      measureReal_def]
    rfl
  rw [hμi, hMij]

/-- Two-step kernel entry evaluation for `ofMatrixFamily`. -/
theorem twoStepKernel_ofMatrixFamily_real_singleton {n : ℕ}
    (M : ProbabilityMeasure (Fin n) → Fin n → Fin n → ℝ)
    (hnonneg : ∀ μ i j, 0 ≤ M μ i j)
    (hsum : ∀ μ i, ∑ j : Fin n, M μ i j = 1)
    (μ : ProbabilityMeasure (Fin n)) (i j : Fin n) :
    (twoStepKernel (ofMatrixFamily M hnonneg hsum) μ i).real {j} =
      ∑ k : Fin n, M μ i k * M (oneStepLaw (ofMatrixFamily M hnonneg hsum) μ) k j := by
  have h := Kernel.toMatrix_comp (ofMatrixFamily M hnonneg hsum μ)
    (ofMatrixFamily M hnonneg hsum (oneStepLaw (ofMatrixFamily M hnonneg hsum) μ))
  have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ≥0 ↦ (A i j : ℝ)) h
  simp only [Matrix.mul_apply, NNReal.coe_sum, NNReal.coe_mul] at hij
  rw [← twoStepKernel_def] at hij
  have hleft : (((twoStepKernel (ofMatrixFamily M hnonneg hsum) μ i) {j}).toNNReal : ℝ) =
      (twoStepKernel (ofMatrixFamily M hnonneg hsum) μ i).real {j} := rfl
  simp only [Kernel.toMatrix_apply, hleft] at hij
  rw [hij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : (((ofMatrixFamily M hnonneg hsum μ i) {k}).toNNReal : ℝ) = M μ i k :=
    ofMatrixFamily_real_apply_singleton M hnonneg hsum μ i k
  have hk2 : (((ofMatrixFamily M hnonneg hsum (oneStepLaw (ofMatrixFamily M hnonneg hsum) μ) k)
      {j}).toNNReal : ℝ) = M (oneStepLaw (ofMatrixFamily M hnonneg hsum) μ) k j :=
    ofMatrixFamily_real_apply_singleton M hnonneg hsum
      (oneStepLaw (ofMatrixFamily M hnonneg hsum) μ) k j
  rw [hk1, hk2]

/-- Total variation distance on `Fin n` is the `ℓ¹` sum of singleton mass differences. -/
theorem tvDist_fin_eq_sum {n : ℕ} (μ ν : Measure (Fin n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν = ∑ j : Fin n, |μ.real {j} - ν.real {j}| := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]

private lemma sum_abs_sub_eq_two_sub_two_sum_min {n : ℕ} {p q : Fin n → ℝ}
    (hp : ∑ j, p j = 1) (hq : ∑ j, q j = 1) :
    ∑ j : Fin n, |p j - q j| = 2 - 2 * ∑ j : Fin n, min (p j) (q j) := by
  have hpt : ∀ j : Fin n, |p j - q j| = p j + q j - 2 * min (p j) (q j) := fun j ↦ by
    rcases le_total (p j) (q j) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq]
  ring

private lemma prob_fin_real_singleton_mem_Icc {n : ℕ} (μ : ProbabilityMeasure (Fin n)) (i : Fin n) :
    0 ≤ (μ : Measure (Fin n)).real {i} ∧ (μ : Measure (Fin n)).real {i} ≤ 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

private lemma prob_fin_real_singleton_sum {n : ℕ} (μ : ProbabilityMeasure (Fin n)) :
    ∑ i : Fin n, (μ : Measure (Fin n)).real {i} = 1 := by
  have h1 : (∑ i ∈ Finset.univ, ((μ : Measure (Fin n)) {i})) =
      (μ : Measure (Fin n)) Set.univ := by
    rw [← measure_biUnion_finset (s := Finset.univ)
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ measurableSet_singleton a)]
    congr 1; ext x; simp
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _), ← measureReal_def, probReal_univ] at h2
  exact h2

private lemma prob_fin_twoStep_row_sum {n : ℕ} (P : NonlinearMarkovKernel (Fin n))
    (μ : ProbabilityMeasure (Fin n)) (x : Fin n) :
    ∑ j : Fin n, (twoStepKernel P μ x).real {j} = 1 := by
  have h1 : (∑ j ∈ Finset.univ, ((twoStepKernel P μ x) {j})) =
      (twoStepKernel P μ x) Set.univ := by
    rw [← measure_biUnion_finset (s := Finset.univ)
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ measurableSet_singleton a)]
    congr 1; ext z; simp
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_sum (fun j _ ↦ measure_ne_top _ _), ← measureReal_def, probReal_univ] at h2
  exact h2

private lemma abs_sum_four_gamma_affine {c γ : ℝ} (hc : 0 ≤ c) (hc_le : 4 * c * (501 / 1000) ≤ 1)
    (hγ : 0 ≤ γ) (b0 b1 b2 b3 x y tv : ℝ)
    (hxy : γ * |x - y| ≤ (501 / 1000 : ℝ) * (γ * tv)) (htv : 0 ≤ γ * tv) :
    |(c * γ * x + b0) - (c * γ * y + b0)| + |(c * γ * x + b1) - (c * γ * y + b1)| +
      |(-c * γ * x + b2) - (-c * γ * y + b2)| + |(-c * γ * x + b3) - (-c * γ * y + b3)| ≤
      γ * tv := by
  have h1 : |(c * γ * x + b0) - (c * γ * y + b0)| = c * (γ * |x - y|) := by
    rw [show (c * γ * x + b0) - (c * γ * y + b0) = c * (γ * (x - y)) by ring,
      abs_mul, abs_of_nonneg hc, abs_mul, abs_of_nonneg hγ]
  have h2 : |(c * γ * x + b1) - (c * γ * y + b1)| = c * (γ * |x - y|) := by
    rw [show (c * γ * x + b1) - (c * γ * y + b1) = c * (γ * (x - y)) by ring,
      abs_mul, abs_of_nonneg hc, abs_mul, abs_of_nonneg hγ]
  have h3 : |(-c * γ * x + b2) - (-c * γ * y + b2)| = c * (γ * |x - y|) := by
    rw [show (-c * γ * x + b2) - (-c * γ * y + b2) = -(c * (γ * (x - y))) by ring,
      abs_neg, abs_mul, abs_of_nonneg hc, abs_mul, abs_of_nonneg hγ]
  have h4 : |(-c * γ * x + b3) - (-c * γ * y + b3)| = c * (γ * |x - y|) := by
    rw [show (-c * γ * x + b3) - (-c * γ * y + b3) = -(c * (γ * (x - y))) by ring,
      abs_neg, abs_mul, abs_of_nonneg hc, abs_mul, abs_of_nonneg hγ]
  rw [h1, h2, h3, h4]
  calc
    c * (γ * |x - y|) + c * (γ * |x - y|) + c * (γ * |x - y|) + c * (γ * |x - y|)
      = (4 * c) * (γ * |x - y|) := by ring
    _ ≤ (4 * c) * ((501 / 1000 : ℝ) * (γ * tv)) := by
        exact mul_le_mul_of_nonneg_left hxy (by positivity)
    _ = (4 * c * (501 / 1000)) * (γ * tv) := by ring
    _ ≤ 1 * (γ * tv) := mul_le_mul_of_nonneg_right hc_le htv
    _ = γ * tv := one_mul _

private lemma abs_symm_gamma_affine_sub {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (b1 b2 x y : ℝ) :
    |(c * γ * x + b1) - (c * γ * y + b1)| + |(-c * γ * x + b2) - (-c * γ * y + b2)| =
      (2 * c) * (γ * |x - y|) := by
  rw [show (c * γ * x + b1) - (c * γ * y + b1) = c * (γ * (x - y)) by ring,
    show (-c * γ * x + b2) - (-c * γ * y + b2) = -(c * (γ * (x - y))) by ring,
    abs_neg, abs_mul, abs_of_nonneg hc, abs_mul, abs_of_nonneg hγ]
  ring

end FiniteMatrixHelper

section Section31Example

/-- Four-state transition probability matrix depending on the current law `μ` and parameter `γ`,
indexed on `Fin 4`. -/
noncomputable def example1Matrix (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) : ℝ :=
  let m0 : ℝ := (μ : Measure (Fin 4)).real {0}
  match i, j with
  | 0, 0 => 1 / 1000 + γ * m0
  | 0, 1 => 1 / 1000 + γ * m0
  | 0, 2 => 499 / 1000 - γ * m0
  | 0, 3 => 499 / 1000 - γ * m0
  | 1, 0 => 499 / 1000
  | 1, 1 => 499 / 1000
  | 1, 2 => 1 / 1000
  | 1, 3 => 1 / 1000
  | 2, 0 => 499 / 1000
  | 2, 1 => 1 / 1000
  | 2, 2 => 499 / 1000
  | 2, 3 => 1 / 1000
  | 3, 0 => 1 / 1000
  | 3, 1 => 499 / 1000
  | 3, 2 => 1 / 1000
  | 3, 3 => 499 / 1000

/-- Definitional unfolding of `example1Matrix`. -/
theorem example1Matrix_def (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) :
    example1Matrix γ μ i j =
      let m0 : ℝ := (μ : Measure (Fin 4)).real {0}
      match i, j with
      | 0, 0 => 1 / 1000 + γ * m0
      | 0, 1 => 1 / 1000 + γ * m0
      | 0, 2 => 499 / 1000 - γ * m0
      | 0, 3 => 499 / 1000 - γ * m0
      | 1, 0 => 499 / 1000
      | 1, 1 => 499 / 1000
      | 1, 2 => 1 / 1000
      | 1, 3 => 1 / 1000
      | 2, 0 => 499 / 1000
      | 2, 1 => 1 / 1000
      | 2, 2 => 499 / 1000
      | 2, 3 => 1 / 1000
      | 3, 0 => 1 / 1000
      | 3, 1 => 499 / 1000
      | 3, 2 => 1 / 1000
      | 3, 3 => 499 / 1000 :=
  rfl

/-- Nonnegativity of every entry of `example1Matrix` for `0 < γ < 1 / 4`. -/
lemma example1Matrix_nonneg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) : 0 ≤ example1Matrix γ μ i j := by
  have hm := prob_fin_real_singleton_mem_Icc μ 0
  fin_cases i <;> fin_cases j <;> dsimp [example1Matrix] <;> nlinarith

/-- Row sums of `example1Matrix` equal `1`. -/
lemma example1Matrix_sum {γ : ℝ} (μ : ProbabilityMeasure (Fin 4)) (i : Fin 4) :
    ∑ j : Fin 4, example1Matrix γ μ i j = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_four, example1Matrix] <;> ring

/-- Four-state nonlinear Markov kernel induced by `example1Matrix` for `0 < γ < 1 / 4`. -/
noncomputable def example1Kernel (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4) :
    NonlinearMarkovKernel (Fin 4) :=
  ofMatrixFamily (example1Matrix γ) (example1Matrix_nonneg hγ0 hγ1) example1Matrix_sum

/-- Definitional unfolding of `example1Kernel`. -/
theorem example1Kernel_def (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4) :
    example1Kernel γ hγ0 hγ1 =
      ofMatrixFamily (example1Matrix γ) (example1Matrix_nonneg hγ0 hγ1) example1Matrix_sum :=
  rfl

/-- Auxiliary scalar `ξ(γ, μ)` giving the one-step probability mass at state `0` under
`example1Matrix`. -/
noncomputable def example1Xi (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) : ℝ :=
  let m : Fin 4 → ℝ := fun i ↦ (μ : Measure (Fin 4)).real {i}
  m 0 * (γ * m 0 + 1 / 1000) + 499 / 1000 * m 1 + 499 / 1000 * m 2 + 1 / 1000 * m 3

/-- Definitional unfolding of `example1Xi`. -/
theorem example1Xi_def (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) :
    example1Xi γ μ =
      (μ : Measure (Fin 4)).real {0} * (γ * (μ : Measure (Fin 4)).real {0} + 1 / 1000) +
        499 / 1000 * (μ : Measure (Fin 4)).real {1} +
        499 / 1000 * (μ : Measure (Fin 4)).real {2} +
        1 / 1000 * (μ : Measure (Fin 4)).real {3} :=
  rfl

/-- Identification of `example1Xi γ μ` with the one-step probability mass at state `0` of
`example1Kernel γ hγ0 hγ1`. -/
theorem example1Xi_eq_oneStepLaw (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (μ : ProbabilityMeasure (Fin 4)) :
    (oneStepLaw (example1Kernel γ hγ0 hγ1) μ : Measure (Fin 4)).real {0} =
      example1Xi γ μ := by
  rw [example1Kernel, oneStepLaw_ofMatrixFamily_real_singleton, Fin.sum_univ_four]
  simp only [Fin.isValue, example1Matrix, example1Xi]
  ring

/-- Uniform bounds `1 / 1000 ≤ example1Xi γ μ ≤ 499 / 1000` for `0 < γ < 1 / 4`. -/
theorem example1Xi_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (μ : ProbabilityMeasure (Fin 4)) :
    1 / 1000 ≤ example1Xi γ μ ∧ example1Xi γ μ ≤ 499 / 1000 := by
  have hsum := prob_fin_real_singleton_sum μ
  rw [Fin.sum_univ_four] at hsum
  have hm0 := prob_fin_real_singleton_mem_Icc μ 0
  have hm1 := prob_fin_real_singleton_mem_Icc μ 1
  have hm2 := prob_fin_real_singleton_mem_Icc μ 2
  have hm3 := prob_fin_real_singleton_mem_Icc μ 3
  have hgm0 : 0 ≤ γ * (μ : Measure (Fin 4)).real {0} := mul_nonneg hγ0.le hm0.1
  have hgm1 : γ * (μ : Measure (Fin 4)).real {0} ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hm0.2 hγ0.le).trans (by linarith)
  have hprod0 : 0 ≤ (μ : Measure (Fin 4)).real {0} * (γ * (μ : Measure (Fin 4)).real {0}) :=
    mul_nonneg hm0.1 hgm0
  have hprod1 : (μ : Measure (Fin 4)).real {0} * (γ * (μ : Measure (Fin 4)).real {0}) ≤
      (μ : Measure (Fin 4)).real {0} * (1 / 4) :=
    mul_le_mul_of_nonneg_left hgm1 hm0.1
  dsimp [example1Xi]
  constructor <;> linarith

/-- Auxiliary quadratic combination `(γ * μ{0} + 1 / 1000) * (γ * example1Xi γ μ + x)`. -/
noncomputable def example1Zeta (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (x : ℝ) : ℝ :=
  (γ * (μ : Measure (Fin 4)).real {0} + 1 / 1000) * (γ * example1Xi γ μ + x)

/-- Definitional unfolding of `example1Zeta`. -/
theorem example1Zeta_def (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (x : ℝ) :
    example1Zeta γ μ x =
      (γ * (μ : Measure (Fin 4)).real {0} + 1 / 1000) * (γ * example1Xi γ μ + x) :=
  rfl

/-- Auxiliary linear-quadratic combination `y * γ * μ{0} + example1Zeta γ μ x`. -/
noncomputable def example1Delta (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (x y : ℝ) : ℝ :=
  y * γ * (μ : Measure (Fin 4)).real {0} + example1Zeta γ μ x

/-- Definitional unfolding of `example1Delta`. -/
theorem example1Delta_def (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (x y : ℝ) :
    example1Delta γ μ x y =
      y * γ * (μ : Measure (Fin 4)).real {0} + example1Zeta γ μ x :=
  rfl

/-- Closed-form matrix of the two-step transition probabilities for `example1Kernel` (with the
corrected `-example1Zeta` terms in columns `2` and `3` of row `0`). -/
noncomputable def example1TwoStepMatrix (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) :
    ℝ :=
  let xi := example1Xi γ μ
  match i, j with
  | 0, 0 => example1Delta γ μ (1 / 1000) (-(1 / 1000)) + 249999 / 1000000
  | 0, 1 => example1Delta γ μ (1 / 1000) (-(1 / 1000)) + 249999 / 1000000
  | 0, 2 => -(example1Zeta γ μ (-(499 / 1000))) - 499 / 1000 * γ *
      (μ : Measure (Fin 4)).real {0} + 249501 / 1000000
  | 0, 3 => -(example1Zeta γ μ (-(499 / 1000))) - 499 / 1000 * γ *
      (μ : Measure (Fin 4)).real {0} + 249501 / 1000000
  | 1, 0 => 499 / 1000 * γ * xi + 1 / 4
  | 1, 1 => 499 / 1000 * γ * xi + 1 / 4
  | 1, 2 => -(499 / 1000) * γ * xi + 1 / 4
  | 1, 3 => -(499 / 1000) * γ * xi + 1 / 4
  | 2, 0 => 499 / 1000 * γ * xi + 1 / 4
  | 2, 1 => 499 / 1000 * γ * xi + 1996 / 1000000
  | 2, 2 => -(499 / 1000) * γ * xi + 498004 / 1000000
  | 2, 3 => -(499 / 1000) * γ * xi + 1 / 4
  | 3, 0 => 1 / 1000 * γ * xi + 1 / 4
  | 3, 1 => 1 / 1000 * γ * xi + 498004 / 1000000
  | 3, 2 => -(1 / 1000) * γ * xi + 1996 / 1000000
  | 3, 3 => -(1 / 1000) * γ * xi + 1 / 4

/-- Definitional unfolding of `example1TwoStepMatrix`. -/
theorem example1TwoStepMatrix_def (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) :
    example1TwoStepMatrix γ μ i j =
      let xi := example1Xi γ μ
      match i, j with
      | 0, 0 => example1Delta γ μ (1 / 1000) (-(1 / 1000)) + 249999 / 1000000
      | 0, 1 => example1Delta γ μ (1 / 1000) (-(1 / 1000)) + 249999 / 1000000
      | 0, 2 => -(example1Zeta γ μ (-(499 / 1000))) - 499 / 1000 * γ *
          (μ : Measure (Fin 4)).real {0} + 249501 / 1000000
      | 0, 3 => -(example1Zeta γ μ (-(499 / 1000))) - 499 / 1000 * γ *
          (μ : Measure (Fin 4)).real {0} + 249501 / 1000000
      | 1, 0 => 499 / 1000 * γ * xi + 1 / 4
      | 1, 1 => 499 / 1000 * γ * xi + 1 / 4
      | 1, 2 => -(499 / 1000) * γ * xi + 1 / 4
      | 1, 3 => -(499 / 1000) * γ * xi + 1 / 4
      | 2, 0 => 499 / 1000 * γ * xi + 1 / 4
      | 2, 1 => 499 / 1000 * γ * xi + 1996 / 1000000
      | 2, 2 => -(499 / 1000) * γ * xi + 498004 / 1000000
      | 2, 3 => -(499 / 1000) * γ * xi + 1 / 4
      | 3, 0 => 1 / 1000 * γ * xi + 1 / 4
      | 3, 1 => 1 / 1000 * γ * xi + 498004 / 1000000
      | 3, 2 => -(1 / 1000) * γ * xi + 1996 / 1000000
      | 3, 3 => -(1 / 1000) * γ * xi + 1 / 4 :=
  rfl

/-- Row-0 evaluation of `example1TwoStepMatrix`. -/
theorem example1TwoStepMatrix_apply_0_0 (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) :
    example1TwoStepMatrix γ μ 0 0 =
      example1Delta γ μ (1 / 1000) (-(1 / 1000)) + 249999 / 1000000 :=
  rfl

/-- Row-0, column-2 evaluation of `example1TwoStepMatrix`. -/
theorem example1TwoStepMatrix_apply_0_2 (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) :
    example1TwoStepMatrix γ μ 0 2 =
      -(example1Zeta γ μ (-(499 / 1000))) - 499 / 1000 * γ *
        (μ : Measure (Fin 4)).real {0} + 249501 / 1000000 :=
  rfl

/-- Exact entrywise identification of `twoStepKernel (example1Kernel γ hγ0 hγ1) μ`. -/
theorem example1_twoStepKernel_entries (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) :
    (twoStepKernel (example1Kernel γ hγ0 hγ1) μ i).real {j} =
      example1TwoStepMatrix γ μ i j := by
  rw [example1Kernel, twoStepKernel_ofMatrixFamily_real_singleton, Fin.sum_univ_four]
  have hxi : (oneStepLaw (example1Kernel γ hγ0 hγ1) μ : Measure (Fin 4)).real {0} =
      example1Xi γ μ := example1Xi_eq_oneStepLaw γ hγ0 hγ1 μ
  simp only [example1Kernel] at hxi
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, example1Matrix, example1TwoStepMatrix, example1Delta,
      example1Zeta, hxi] <;> ring

/-- One-step Dobrushin minorization bound for `example1Kernel`: `α = 1 / 250`,
attained at `(2, 3)`. -/
theorem example1_oneStep_alpha (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4) :
    (∀ (x y : Fin 4) (μ ν : ProbabilityMeasure (Fin 4)),
      tvDist (example1Kernel γ hγ0 hγ1 μ x) (example1Kernel γ hγ0 hγ1 ν y) ≤
        2 * (1 - (1 / 250 : ℝ))) ∧
    (∀ μ ν : ProbabilityMeasure (Fin 4),
      tvDist (example1Kernel γ hγ0 hγ1 μ 2) (example1Kernel γ hγ0 hγ1 ν 3) =
        2 * (1 - (1 / 250 : ℝ))) := by
  have hge : ∀ (μ : ProbabilityMeasure (Fin 4)) (x j : Fin 4),
      1 / 1000 ≤ (example1Kernel γ hγ0 hγ1 μ x).real {j} := fun μ x j ↦ by
    rw [example1Kernel, ofMatrixFamily_real_apply_singleton]
    have hm := prob_fin_real_singleton_mem_Icc μ 0
    fin_cases x <;> fin_cases j <;> dsimp [example1Matrix] <;> nlinarith
  constructor
  · intro x y μ ν
    have hx : ∑ j : Fin 4, (example1Kernel γ hγ0 hγ1 μ x).real {j} = 1 := by
      simp_rw [example1Kernel, ofMatrixFamily_real_apply_singleton]
      exact example1Matrix_sum μ x
    have hy : ∑ j : Fin 4, (example1Kernel γ hγ0 hγ1 ν y).real {j} = 1 := by
      simp_rw [example1Kernel, ofMatrixFamily_real_apply_singleton]
      exact example1Matrix_sum ν y
    rw [tvDist_fin_eq_sum, sum_abs_sub_eq_two_sub_two_sum_min hx hy]
    have hmin_sum : 4 * (1 / 1000 : ℝ) ≤
        ∑ j : Fin 4, min ((example1Kernel γ hγ0 hγ1 μ x).real {j})
          ((example1Kernel γ hγ0 hγ1 ν y).real {j}) := by
      have h1 : ∀ j : Fin 4, (1 / 1000 : ℝ) ≤
          min ((example1Kernel γ hγ0 hγ1 μ x).real {j})
            ((example1Kernel γ hγ0 hγ1 ν y).real {j}) :=
        fun j ↦ le_min (hge μ x j) (hge ν y j)
      simpa using Finset.sum_le_sum (fun j (_ : j ∈ univ) ↦ h1 j)
    linarith
  · intro μ ν
    rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
    simp only [Fin.isValue, example1Kernel, ofMatrixFamily_real_apply_singleton, example1Matrix]
    norm_num

private lemma tvDist_dirac_zero_one_fin4 :
    tvDist (Measure.dirac (0 : Fin 4)) (Measure.dirac (1 : Fin 4)) = 2 := by
  rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
  simp [measureReal_def]
  norm_num

/-- Sharp one-step Lipschitz constant for `example1Kernel`: `λ = 2 * γ` (attained at `x = 0`,
`μ = dirac 0`, `ν = dirac 1`). -/
theorem example1_oneStep_lambda (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4) :
    (∀ (x : Fin 4) (μ ν : ProbabilityMeasure (Fin 4)),
      tvDist (example1Kernel γ hγ0 hγ1 μ x) (example1Kernel γ hγ0 hγ1 ν x) ≤
        (2 * γ) * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4))) ∧
    tvDist (example1Kernel γ hγ0 hγ1 ⟨Measure.dirac 0, inferInstance⟩ 0)
        (example1Kernel γ hγ0 hγ1 ⟨Measure.dirac 1, inferInstance⟩ 0) =
      (2 * γ) * tvDist (Measure.dirac (0 : Fin 4)) (Measure.dirac (1 : Fin 4)) := by
  constructor
  · intro x μ ν
    rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
    simp only [Fin.isValue, example1Kernel, ofMatrixFamily_real_apply_singleton]
    have h0 : |(μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}| ≤
        tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) / 2 :=
      abs_measureReal_sub_le_tvDist_div_two (by simp) (measurableSet_singleton 0)
    fin_cases x <;> dsimp [example1Matrix]
    · have hdiff : |1 / 1000 + γ * (μ : Measure (Fin 4)).real {0} -
          (1 / 1000 + γ * (ν : Measure (Fin 4)).real {0})| =
          γ * |(μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}| := by
        rw [show 1 / 1000 + γ * (μ : Measure (Fin 4)).real {0} -
            (1 / 1000 + γ * (ν : Measure (Fin 4)).real {0}) =
            γ * ((μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}) by ring,
          abs_mul, abs_of_pos hγ0]
      have hdiff2 : |499 / 1000 - γ * (μ : Measure (Fin 4)).real {0} -
          (499 / 1000 - γ * (ν : Measure (Fin 4)).real {0})| =
          γ * |(μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}| := by
        rw [show 499 / 1000 - γ * (μ : Measure (Fin 4)).real {0} -
            (499 / 1000 - γ * (ν : Measure (Fin 4)).real {0}) =
            -(γ * ((μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0})) by ring,
          abs_neg, abs_mul, abs_of_pos hγ0]
      rw [hdiff, hdiff2]
      nlinarith
    · simp only [sub_self, abs_zero, add_zero]
      exact mul_nonneg (by positivity) tvDist_nonneg
    · simp only [sub_self, abs_zero, add_zero]
      exact mul_nonneg (by positivity) tvDist_nonneg
    · simp only [sub_self, abs_zero, add_zero]
      exact mul_nonneg (by positivity) tvDist_nonneg
  · let δ0 : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac 0, inferInstance⟩
    let δ1 : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac 1, inferInstance⟩
    have hleft : tvDist (example1Kernel γ hγ0 hγ1 δ0 0) (example1Kernel γ hγ0 hγ1 δ1 0) =
        4 * γ := by
      rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
      simp_rw [example1Kernel, ofMatrixFamily_real_apply_singleton, example1Matrix]
      have hd0 : (δ0 : Measure (Fin 4)).real {0} = 1 := by simp [δ0, measureReal_def]
      have hd1 : (δ1 : Measure (Fin 4)).real {0} = 0 := by simp [δ1, measureReal_def]
      rw [hd0, hd1]; norm_num [abs_of_pos hγ0]; ring
    change tvDist (example1Kernel γ hγ0 hγ1 δ0 0) (example1Kernel γ hγ0 hγ1 δ1 0) = _
    rw [hleft, tvDist_dirac_zero_one_fin4]; ring

private noncomputable def example1RowLow (i j : Fin 4) : ℝ :=
  match i, j with
  | 0, 0 => 25 / 100
  | 0, 1 => 25 / 100
  | 0, 2 => 21 / 100
  | 0, 3 => 21 / 100
  | 1, 0 => 25 / 100
  | 1, 1 => 25 / 100
  | 1, 2 => 18 / 100
  | 1, 3 => 18 / 100
  | 2, 0 => 25 / 100
  | 2, 1 => 1996 / 1000000
  | 2, 2 => 43 / 100
  | 2, 3 => 18 / 100
  | 3, 0 => 25 / 100
  | 3, 1 => 498004 / 1000000
  | 3, 2 => 18 / 10000
  | 3, 3 => 24 / 100

private lemma example1RowLow_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) :
    example1RowLow i j ≤ example1TwoStepMatrix γ μ i j := by
  have hm0 := prob_fin_real_singleton_mem_Icc μ 0
  have hxi := example1Xi_bounds hγ0 hγ1 μ
  have hprod1 : 0 ≤ γ * example1Xi γ μ ∧ γ * example1Xi γ μ ≤ 1 / 8 :=
    ⟨by nlinarith, by nlinarith⟩
  have hprod2 : 0 ≤ γ * (μ : Measure (Fin 4)).real {0} ∧
      γ * (μ : Measure (Fin 4)).real {0} ≤ 1 / 4 :=
    ⟨by nlinarith, by nlinarith⟩
  have hprod3 : 0 ≤ γ * (μ : Measure (Fin 4)).real {0} * (γ * example1Xi γ μ) ∧
      γ * (μ : Measure (Fin 4)).real {0} * (γ * example1Xi γ μ) ≤ 1 / 32 :=
    ⟨by nlinarith, by nlinarith⟩
  fin_cases i <;> fin_cases j <;>
    dsimp [example1RowLow, example1TwoStepMatrix, example1Delta, example1Zeta] <;> nlinarith

/-- Two-step Dobrushin minorization bound for `example1Kernel`: `α₂ = 62999 / 125000`, attained
identically at `(2, 3)`. -/
theorem example1_twoStep_alpha₂ (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4) :
    (∀ (x y : Fin 4) (μ ν : ProbabilityMeasure (Fin 4)),
      tvDist (twoStepKernel (example1Kernel γ hγ0 hγ1) μ x)
          (twoStepKernel (example1Kernel γ hγ0 hγ1) ν y) ≤
        2 * (1 - (62999 / 125000 : ℝ))) ∧
    (∀ μ ν : ProbabilityMeasure (Fin 4),
      tvDist (twoStepKernel (example1Kernel γ hγ0 hγ1) μ 2)
          (twoStepKernel (example1Kernel γ hγ0 hγ1) ν 3) =
        2 * (1 - (62999 / 125000 : ℝ))) := by
  have h23 : ∀ μ ν : ProbabilityMeasure (Fin 4),
      tvDist (twoStepKernel (example1Kernel γ hγ0 hγ1) μ 2)
          (twoStepKernel (example1Kernel γ hγ0 hγ1) ν 3) =
        2 * (1 - (62999 / 125000 : ℝ)) := fun μ ν ↦ by
    rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
    simp_rw [example1_twoStepKernel_entries]
    have hxiμ := example1Xi_bounds hγ0 hγ1 μ
    have hxiν := example1Xi_bounds hγ0 hγ1 ν
    have d0 : 0 ≤ example1TwoStepMatrix γ μ 2 0 - example1TwoStepMatrix γ ν 3 0 := by
      dsimp [example1TwoStepMatrix]; nlinarith
    have d1 : example1TwoStepMatrix γ μ 2 1 - example1TwoStepMatrix γ ν 3 1 ≤ 0 := by
      dsimp [example1TwoStepMatrix]; nlinarith
    have d2 : 0 ≤ example1TwoStepMatrix γ μ 2 2 - example1TwoStepMatrix γ ν 3 2 := by
      dsimp [example1TwoStepMatrix]; nlinarith
    have d3 : example1TwoStepMatrix γ μ 2 3 - example1TwoStepMatrix γ ν 3 3 ≤ 0 := by
      dsimp [example1TwoStepMatrix]; nlinarith
    rw [abs_of_nonneg d0, abs_of_nonpos d1, abs_of_nonneg d2, abs_of_nonpos d3]
    dsimp [example1TwoStepMatrix]
    ring
  refine ⟨fun x y μ ν ↦ ?_, h23⟩
  by_cases hpair23 : x = 2 ∧ y = 3
  · rcases hpair23 with ⟨rfl, rfl⟩; exact (h23 μ ν).le
  by_cases hpair32 : x = 3 ∧ y = 2
  · rcases hpair32 with ⟨rfl, rfl⟩; rw [tvDist_comm]; exact (h23 ν μ).le
  rw [tvDist_fin_eq_sum, sum_abs_sub_eq_two_sub_two_sum_min
    (prob_fin_twoStep_row_sum _ μ x) (prob_fin_twoStep_row_sum _ ν y)]
  suffices hmin : (62999 / 125000 : ℝ) ≤
      ∑ j : Fin 4, min (example1RowLow x j) (example1RowLow y j) by
    have hle : ∑ j : Fin 4, min (example1RowLow x j) (example1RowLow y j) ≤
        ∑ j : Fin 4, min ((twoStepKernel (example1Kernel γ hγ0 hγ1) μ x).real {j})
          ((twoStepKernel (example1Kernel γ hγ0 hγ1) ν y).real {j}) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [example1_twoStepKernel_entries, example1_twoStepKernel_entries]
      exact min_le_min (example1RowLow_le hγ0 hγ1 μ x j) (example1RowLow_le hγ0 hγ1 ν y j)
    linarith
  fin_cases x <;> fin_cases y <;>
    first
    | exact absurd ⟨rfl, rfl⟩ hpair23
    | exact absurd ⟨rfl, rfl⟩ hpair32
    | (simp only [Fin.sum_univ_four, example1RowLow]; norm_num)

private lemma example1Xi_sub_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (μ ν : ProbabilityMeasure (Fin 4)) :
    |example1Xi γ μ - example1Xi γ ν| ≤
      (501 / 1000 : ℝ) * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) := by
  have hm0 := prob_fin_real_singleton_mem_Icc μ 0
  have hn0 := prob_fin_real_singleton_mem_Icc ν 0
  have htv_eq : tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) =
      |(μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}| +
      |(μ : Measure (Fin 4)).real {1} - (ν : Measure (Fin 4)).real {1}| +
      |(μ : Measure (Fin 4)).real {2} - (ν : Measure (Fin 4)).real {2}| +
      |(μ : Measure (Fin 4)).real {3} - (ν : Measure (Fin 4)).real {3}| := by
    rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
  set d0 := (μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}
  set d1 := (μ : Measure (Fin 4)).real {1} - (ν : Measure (Fin 4)).real {1}
  set d2 := (μ : Measure (Fin 4)).real {2} - (ν : Measure (Fin 4)).real {2}
  set d3 := (μ : Measure (Fin 4)).real {3} - (ν : Measure (Fin 4)).real {3}
  have hsub : example1Xi γ μ - example1Xi γ ν =
      (γ * ((μ : Measure (Fin 4)).real {0} + (ν : Measure (Fin 4)).real {0}) + 1 / 1000) * d0 +
        499 / 1000 * d1 + 499 / 1000 * d2 + 1 / 1000 * d3 := by
    dsimp [example1Xi, d0, d1, d2, d3]; ring
  set c0 := γ * ((μ : Measure (Fin 4)).real {0} + (ν : Measure (Fin 4)).real {0}) + 1 / 1000
  have hc0 : |c0| ≤ 501 / 1000 := by
    dsimp [c0]; rw [abs_of_nonneg (by nlinarith)]; nlinarith
  have htri : |c0 * d0 + 499 / 1000 * d1 + 499 / 1000 * d2 + 1 / 1000 * d3| ≤
      |c0 * d0| + |499 / 1000 * d1| + |499 / 1000 * d2| + |1 / 1000 * d3| := by
    have h1 := abs_add_le (c0 * d0 + 499 / 1000 * d1 + 499 / 1000 * d2) (1 / 1000 * d3)
    have h2 := abs_add_le (c0 * d0 + 499 / 1000 * d1) (499 / 1000 * d2)
    have h3 := abs_add_le (c0 * d0) (499 / 1000 * d1)
    linarith
  calc
    |example1Xi γ μ - example1Xi γ ν|
      ≤ |c0 * d0| + |499 / 1000 * d1| + |499 / 1000 * d2| + |1 / 1000 * d3| := by
          rw [hsub]; exact htri
    _ = |c0| * |d0| + 499 / 1000 * |d1| + 499 / 1000 * |d2| + 1 / 1000 * |d3| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 499 / 1000),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
    _ ≤ 501 / 1000 * |d0| + 499 / 1000 * |d1| + 499 / 1000 * |d2| + 1 / 1000 * |d3| := by
          gcongr
    _ ≤ 501 / 1000 * (|d0| + |d1| + |d2| + |d3|) := by
          have ha0 : 0 ≤ |d0| := abs_nonneg _
          have ha1 : 0 ≤ |d1| := abs_nonneg _
          have ha2 : 0 ≤ |d2| := abs_nonneg _
          have ha3 : 0 ≤ |d3| := abs_nonneg _
          linarith
    _ = (501 / 1000 : ℝ) * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) := by
          rw [htv_eq]

/-- Two-step Lipschitz bound for `example1Kernel`: `λ₂ ≤ γ`. -/
theorem example1_twoStep_lambda₂ (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4) :
    ∀ (x : Fin 4) (μ ν : ProbabilityMeasure (Fin 4)),
      tvDist (twoStepKernel (example1Kernel γ hγ0 hγ1) μ x)
          (twoStepKernel (example1Kernel γ hγ0 hγ1) ν x) ≤
        γ * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) := by
  intro x μ ν
  have hm0 := prob_fin_real_singleton_mem_Icc μ 0
  have hxiν := example1Xi_bounds hγ0 hγ1 ν
  have hxi_diff := example1Xi_sub_le hγ0 hγ1 μ ν
  rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
  simp_rw [example1_twoStepKernel_entries]
  fin_cases x
  · dsimp [example1TwoStepMatrix, example1Delta, example1Zeta]
    set aμ := (γ * (μ : Measure (Fin 4)).real {0} + 1 / 1000) * (γ * example1Xi γ μ + 1 / 1000) -
        1 / 1000 * γ * (μ : Measure (Fin 4)).real {0} + 249999 / 1000000
    set aν := (γ * (ν : Measure (Fin 4)).real {0} + 1 / 1000) * (γ * example1Xi γ ν + 1 / 1000) -
        1 / 1000 * γ * (ν : Measure (Fin 4)).real {0} + 249999 / 1000000
    have hc2_eq : ∀ (ρ : ProbabilityMeasure (Fin 4)),
        -((γ * (ρ : Measure (Fin 4)).real {0} + 1 / 1000) * (γ * example1Xi γ ρ + -(499 / 1000))) -
            499 / 1000 * γ * (ρ : Measure (Fin 4)).real {0} + 249501 / 1000000 =
          1 / 2 - ((γ * (ρ : Measure (Fin 4)).real {0} + 1 / 1000) *
            (γ * example1Xi γ ρ + 1 / 1000) - 1 / 1000 * γ * (ρ : Measure (Fin 4)).real {0} +
            249999 / 1000000) := fun ρ ↦ by ring
    rw [hc2_eq μ, hc2_eq ν]
    have ha_diff : aμ - aν =
        γ * (γ * ((μ : Measure (Fin 4)).real {0} * (example1Xi γ μ - example1Xi γ ν) +
          ((μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}) * example1Xi γ ν) +
          1 / 1000 * (example1Xi γ μ - example1Xi γ ν)) := by
      dsimp [aμ, aν]; ring
    have h0_diff :
        (-(1 / 1000) * γ * (μ : Measure (Fin 4)).real {0} +
          (γ * (μ : Measure (Fin 4)).real {0} + 1 / 1000) * (γ * example1Xi γ μ + 1 / 1000) +
          249999 / 1000000) -
        (-(1 / 1000) * γ * (ν : Measure (Fin 4)).real {0} +
          (γ * (ν : Measure (Fin 4)).real {0} + 1 / 1000) * (γ * example1Xi γ ν + 1 / 1000) +
          249999 / 1000000) = aμ - aν := by
      dsimp [aμ, aν]; ring
    have h0_bd : |(μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}| ≤
        tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) / 2 :=
      abs_measureReal_sub_le_tvDist_div_two (by simp) (measurableSet_singleton 0)
    have hprod_bd : |(μ : Measure (Fin 4)).real {0} * (example1Xi γ μ - example1Xi γ ν) +
        ((μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}) * example1Xi γ ν| ≤
        |example1Xi γ μ - example1Xi γ ν| +
          499 / 1000 * (tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) / 2) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hm0.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hm0.2
      · rw [abs_mul, abs_of_nonneg (by linarith [hxiν.1] : 0 ≤ example1Xi γ ν), mul_comm]
        exact mul_le_mul hxiν.2 h0_bd (abs_nonneg _) (by positivity)
    have htv0 : 0 ≤ tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) := tvDist_nonneg
    have hterm1 : |γ * ((μ : Measure (Fin 4)).real {0} * (example1Xi γ μ - example1Xi γ ν) +
        ((μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}) * example1Xi γ ν)| ≤
        (1 / 4) * ((501 / 1000 : ℝ) * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) +
          499 / 1000 * (tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) / 2)) := by
      rw [abs_mul, abs_of_pos hγ0]
      exact mul_le_mul hγ1.le (hprod_bd.trans (add_le_add hxi_diff le_rfl))
        (abs_nonneg _) (by positivity)
    have hterm2 : |1 / 1000 * (example1Xi γ μ - example1Xi γ ν)| ≤
        1 / 1000 * ((501 / 1000 : ℝ) * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4))) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
      exact mul_le_mul_of_nonneg_left hxi_diff (by norm_num)
    have ha_abs : |aμ - aν| ≤
        γ * (1 / 4 * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4))) := by
      rw [ha_diff, abs_mul, abs_of_pos hγ0]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hγ0.le
      linarith
    rw [h0_diff, show 1 / 2 - aμ - (1 / 2 - aν) = -(aμ - aν) by ring, abs_neg]
    linarith
  · dsimp [example1TwoStepMatrix]
    have hγxi : γ * |example1Xi γ μ - example1Xi γ ν| ≤
        501 / 1000 * (γ * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4))) := by
      simpa [mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hxi_diff hγ0.le
    exact abs_sum_four_gamma_affine (c := 499 / 1000) (by norm_num) (by norm_num) hγ0.le
      (1 / 4) (1 / 4) (1 / 4) (1 / 4) _ _ _ hγxi (mul_nonneg hγ0.le tvDist_nonneg)
  · dsimp [example1TwoStepMatrix]
    have hγxi : γ * |example1Xi γ μ - example1Xi γ ν| ≤
        501 / 1000 * (γ * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4))) := by
      simpa [mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hxi_diff hγ0.le
    exact abs_sum_four_gamma_affine (c := 499 / 1000) (by norm_num) (by norm_num) hγ0.le
      (1 / 4) (1996 / 1000000) (498004 / 1000000) (1 / 4) _ _ _ hγxi
      (mul_nonneg hγ0.le tvDist_nonneg)
  · dsimp [example1TwoStepMatrix]
    have hγxi : γ * |example1Xi γ μ - example1Xi γ ν| ≤
        501 / 1000 * (γ * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4))) := by
      simpa [mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hxi_diff hγ0.le
    exact abs_sum_four_gamma_affine (c := 1 / 1000) (by norm_num) (by norm_num) hγ0.le
      (1 / 4) (498004 / 1000000) (1996 / 1000000) (1 / 4) _ _ _ hγxi
      (mul_nonneg hγ0.le tvDist_nonneg)

/-- Exponential convergence for `example1Kernel`: for every `0 < γ < 1 / 4`, `example1Kernel`
admits a unique invariant probability measure `π` and converges exponentially at rate
`1 - 62999 / 125000 + γ < 1`. -/
theorem example1_converges (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4) :
    (∃! π : ProbabilityMeasure (Fin 4), IsInvariant (example1Kernel γ hγ0 hγ1) π) ∧
      ∀ π : ProbabilityMeasure (Fin 4), IsInvariant (example1Kernel γ hγ0 hγ1) π →
        ∀ (μ : ProbabilityMeasure (Fin 4)) (n : ℕ),
          tvDist (chainLaw (example1Kernel γ hγ0 hγ1) μ n : Measure (Fin 4)) (π : Measure (Fin 4)) ≤
            tvDist (μ : Measure (Fin 4)) (π : Measure (Fin 4)) *
              (1 - 62999 / 125000 + γ) ^ (n / 2) * oddStepFactor (2 * γ) n := by
  have hth := theorem1_existsUnique_invariant_and_rate (example1Kernel γ hγ0 hγ1)
    (α₂ := 62999 / 125000) (lam₂ := γ) (lam₁ := 2 * γ)
    (by norm_num) (by norm_num) hγ0.le (by linarith)
    (example1_twoStep_alpha₂ γ hγ0 hγ1).1 (example1_twoStep_lambda₂ γ hγ0 hγ1)
    (example1_oneStep_lambda γ hγ0 hγ1).1
  exact ⟨hth.1, fun π hπ μ n ↦ (hth.2 π hπ μ).1 (by linarith) n⟩

end Section31Example

section Section32Example

/-- Four-state transition probability matrix depending on the current law `μ` and parameter `γ`,
indexed on `Fin 4`, with degenerate one-step minorization. -/
noncomputable def example2Matrix (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) : ℝ :=
  let m0 : ℝ := (μ : Measure (Fin 4)).real {0}
  match i, j with
  | 0, 0 => 0
  | 0, 1 => γ * m0
  | 0, 2 => 1 / 2 - γ * m0
  | 0, 3 => 1 / 2
  | 1, 0 => 1 / 2
  | 1, 1 => 1 / 2
  | 1, 2 => 0
  | 1, 3 => 0
  | 2, 0 => 1 / 2
  | 2, 1 => 0
  | 2, 2 => 1 / 2
  | 2, 3 => 0
  | 3, 0 => 0
  | 3, 1 => 1 / 2
  | 3, 2 => 0
  | 3, 3 => 1 / 2

/-- Definitional unfolding of `example2Matrix`. -/
theorem example2Matrix_def (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) :
    example2Matrix γ μ i j =
      let m0 : ℝ := (μ : Measure (Fin 4)).real {0}
      match i, j with
      | 0, 0 => 0
      | 0, 1 => γ * m0
      | 0, 2 => 1 / 2 - γ * m0
      | 0, 3 => 1 / 2
      | 1, 0 => 1 / 2
      | 1, 1 => 1 / 2
      | 1, 2 => 0
      | 1, 3 => 0
      | 2, 0 => 1 / 2
      | 2, 1 => 0
      | 2, 2 => 1 / 2
      | 2, 3 => 0
      | 3, 0 => 0
      | 3, 1 => 1 / 2
      | 3, 2 => 0
      | 3, 3 => 1 / 2 :=
  rfl

/-- Nonnegativity of every entry of `example2Matrix` for `0 < γ < 1 / 2`. -/
lemma example2Matrix_nonneg {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) : 0 ≤ example2Matrix γ μ i j := by
  have hm := prob_fin_real_singleton_mem_Icc μ 0
  fin_cases i <;> fin_cases j <;> dsimp [example2Matrix] <;> nlinarith

/-- Row sums of `example2Matrix` equal `1`. -/
lemma example2Matrix_sum {γ : ℝ} (μ : ProbabilityMeasure (Fin 4)) (i : Fin 4) :
    ∑ j : Fin 4, example2Matrix γ μ i j = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_four, example2Matrix] <;> ring

/-- Four-state nonlinear Markov kernel induced by `example2Matrix` for `0 < γ < 1 / 2`. -/
noncomputable def example2Kernel (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    NonlinearMarkovKernel (Fin 4) :=
  ofMatrixFamily (example2Matrix γ) (example2Matrix_nonneg hγ0 hγ1) example2Matrix_sum

/-- Definitional unfolding of `example2Kernel`. -/
theorem example2Kernel_def (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    example2Kernel γ hγ0 hγ1 =
      ofMatrixFamily (example2Matrix γ) (example2Matrix_nonneg hγ0 hγ1) example2Matrix_sum :=
  rfl

/-- Closed-form matrix of the two-step transition probabilities for `example2Kernel`. -/
noncomputable def example2TwoStepMatrix (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) :
    ℝ :=
  let m0 : ℝ := (μ : Measure (Fin 4)).real {0}
  let m12 : ℝ := (μ : Measure (Fin 4)).real {1} + (μ : Measure (Fin 4)).real {2}
  match i, j with
  | 0, 0 => 1 / 4
  | 0, 1 => 1 / 2 * γ * m0 + 1 / 4
  | 0, 2 => -(1 / 2) * γ * m0 + 1 / 4
  | 0, 3 => 1 / 4
  | 1, 0 => 1 / 4
  | 1, 1 => 1 / 4 * γ * m12 + 1 / 4
  | 1, 2 => -(1 / 4) * γ * m12 + 1 / 4
  | 1, 3 => 1 / 4
  | 2, 0 => 1 / 4
  | 2, 1 => 1 / 4 * γ * m12
  | 2, 2 => -(1 / 4) * γ * m12 + 1 / 2
  | 2, 3 => 1 / 4
  | 3, 0 => 1 / 4
  | 3, 1 => 1 / 2
  | 3, 2 => 0
  | 3, 3 => 1 / 4

/-- Definitional unfolding of `example2TwoStepMatrix`. -/
theorem example2TwoStepMatrix_def (γ : ℝ) (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) :
    example2TwoStepMatrix γ μ i j =
      let m0 : ℝ := (μ : Measure (Fin 4)).real {0}
      let m12 : ℝ := (μ : Measure (Fin 4)).real {1} + (μ : Measure (Fin 4)).real {2}
      match i, j with
      | 0, 0 => 1 / 4
      | 0, 1 => 1 / 2 * γ * m0 + 1 / 4
      | 0, 2 => -(1 / 2) * γ * m0 + 1 / 4
      | 0, 3 => 1 / 4
      | 1, 0 => 1 / 4
      | 1, 1 => 1 / 4 * γ * m12 + 1 / 4
      | 1, 2 => -(1 / 4) * γ * m12 + 1 / 4
      | 1, 3 => 1 / 4
      | 2, 0 => 1 / 4
      | 2, 1 => 1 / 4 * γ * m12
      | 2, 2 => -(1 / 4) * γ * m12 + 1 / 2
      | 2, 3 => 1 / 4
      | 3, 0 => 1 / 4
      | 3, 1 => 1 / 2
      | 3, 2 => 0
      | 3, 3 => 1 / 4 :=
  rfl

/-- Exact entrywise identification of `twoStepKernel (example2Kernel γ hγ0 hγ1) μ`. -/
theorem example2_twoStepKernel_entries (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (μ : ProbabilityMeasure (Fin 4)) (i j : Fin 4) :
    (twoStepKernel (example2Kernel γ hγ0 hγ1) μ i).real {j} =
      example2TwoStepMatrix γ μ i j := by
  rw [example2Kernel, twoStepKernel_ofMatrixFamily_real_singleton, Fin.sum_univ_four]
  have hone : (oneStepLaw (ofMatrixFamily (example2Matrix γ)
      (example2Matrix_nonneg hγ0 hγ1) example2Matrix_sum) μ : Measure (Fin 4)).real {0} =
      1 / 2 * ((μ : Measure (Fin 4)).real {1} + (μ : Measure (Fin 4)).real {2}) := by
    rw [oneStepLaw_ofMatrixFamily_real_singleton, Fin.sum_univ_four]
    simp only [Fin.isValue, example2Matrix]
    ring
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, example2Matrix, example2TwoStepMatrix, hone] <;> ring

/-- Failure of any positive one-step Dobrushin minorization for `example2Kernel`: rows `0` and
`1` at `μ = dirac 1` have disjoint supports and total variation distance `2`. -/
theorem example2_not_oneStep_alpha_pos (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (∀ (x y : Fin 4) (μ ν : ProbabilityMeasure (Fin 4)),
      tvDist (example2Kernel γ hγ0 hγ1 μ x) (example2Kernel γ hγ0 hγ1 ν y) ≤ 2 * (1 - (0 : ℝ))) ∧
    ∀ α : ℝ, 0 < α → ¬ (∀ (x y : Fin 4) (μ ν : ProbabilityMeasure (Fin 4)),
      tvDist (example2Kernel γ hγ0 hγ1 μ x) (example2Kernel γ hγ0 hγ1 ν y) ≤ 2 * (1 - α)) := by
  refine ⟨fun x y μ ν ↦ ?_, fun α hα hforall ↦ ?_⟩
  · simpa using (tvDist_le_add (μ := (example2Kernel γ hγ0 hγ1 μ x))
      (ν := (example2Kernel γ hγ0 hγ1 ν y))).trans_eq
      (by simp [Measure.real, measure_univ]; norm_num)
  · let δ1 : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac 1, inferInstance⟩
    have h2 : tvDist (example2Kernel γ hγ0 hγ1 δ1 0) (example2Kernel γ hγ0 hγ1 δ1 1) = 2 := by
      rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
      simp_rw [example2Kernel, ofMatrixFamily_real_apply_singleton, example2Matrix]
      have hd1 : (δ1 : Measure (Fin 4)).real {0} = 0 := by simp [δ1, measureReal_def]
      rw [hd1]
      norm_num
    have hle := hforall 0 1 δ1 δ1
    linarith

/-- Sharp one-step Lipschitz constant for `example2Kernel`: `λ = γ` (attained at `x = 0`,
`μ = dirac 0`, `ν = dirac 1`). -/
theorem example2_oneStep_lambda (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (∀ (x : Fin 4) (μ ν : ProbabilityMeasure (Fin 4)),
      tvDist (example2Kernel γ hγ0 hγ1 μ x) (example2Kernel γ hγ0 hγ1 ν x) ≤
        γ * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4))) ∧
    tvDist (example2Kernel γ hγ0 hγ1 ⟨Measure.dirac 0, inferInstance⟩ 0)
        (example2Kernel γ hγ0 hγ1 ⟨Measure.dirac 1, inferInstance⟩ 0) =
      γ * tvDist (Measure.dirac (0 : Fin 4)) (Measure.dirac (1 : Fin 4)) := by
  constructor
  · intro x μ ν
    rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
    simp only [Fin.isValue, example2Kernel, ofMatrixFamily_real_apply_singleton]
    have h0 : |(μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}| ≤
        tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) / 2 :=
      abs_measureReal_sub_le_tvDist_div_two (by simp) (measurableSet_singleton 0)
    fin_cases x <;> dsimp [example2Matrix]
    · have h1 : |γ * (μ : Measure (Fin 4)).real {0} - γ * (ν : Measure (Fin 4)).real {0}| =
          γ * |(μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}| := by
        rw [← mul_sub, abs_mul, abs_of_pos hγ0]
      have h2 : |1 / 2 - γ * (μ : Measure (Fin 4)).real {0} -
          (1 / 2 - γ * (ν : Measure (Fin 4)).real {0})| =
          γ * |(μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}| := by
        rw [show 1 / 2 - γ * (μ : Measure (Fin 4)).real {0} -
            (1 / 2 - γ * (ν : Measure (Fin 4)).real {0}) =
            -(γ * ((μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0})) by ring,
          abs_neg, abs_mul, abs_of_pos hγ0]
      simp only [sub_self, abs_zero, zero_add, add_zero]
      rw [h1, h2]
      have hγ0_mul := mul_le_mul_of_nonneg_left h0 hγ0.le
      linarith
    · simp only [sub_self, abs_zero, add_zero]
      exact mul_nonneg hγ0.le tvDist_nonneg
    · simp only [sub_self, abs_zero, add_zero]
      exact mul_nonneg hγ0.le tvDist_nonneg
    · simp only [sub_self, abs_zero, add_zero]
      exact mul_nonneg hγ0.le tvDist_nonneg
  · let δ0 : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac 0, inferInstance⟩
    let δ1 : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac 1, inferInstance⟩
    have hleft : tvDist (example2Kernel γ hγ0 hγ1 δ0 0) (example2Kernel γ hγ0 hγ1 δ1 0) =
        2 * γ := by
      rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
      simp_rw [example2Kernel, ofMatrixFamily_real_apply_singleton, example2Matrix]
      have hd0 : (δ0 : Measure (Fin 4)).real {0} = 1 := by simp [δ0, measureReal_def]
      have hd1 : (δ1 : Measure (Fin 4)).real {0} = 0 := by simp [δ1, measureReal_def]
      rw [hd0, hd1]; norm_num [abs_of_pos hγ0]; ring
    change tvDist (example2Kernel γ hγ0 hγ1 δ0 0) (example2Kernel γ hγ0 hγ1 δ1 0) = _
    rw [hleft, tvDist_dirac_zero_one_fin4]; ring

/-- Two-step Dobrushin minorization bound for `example2Kernel`: `α₂ = 1 / 2`, attained at states
`(2, 3)` when `μ{1} + μ{2} = 0` (and `1 - tvDist (Q μ 2) (Q μ 3) / 2 ∈ [1/2, 1/2 + γ/4]`). -/
theorem example2_twoStep_alpha₂ (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (∀ (x y : Fin 4) (μ ν : ProbabilityMeasure (Fin 4)),
      tvDist (twoStepKernel (example2Kernel γ hγ0 hγ1) μ x)
          (twoStepKernel (example2Kernel γ hγ0 hγ1) ν y) ≤
        2 * (1 - (1 / 2 : ℝ))) ∧
    (∀ μ ν : ProbabilityMeasure (Fin 4),
      1 - tvDist (twoStepKernel (example2Kernel γ hγ0 hγ1) μ 2)
          (twoStepKernel (example2Kernel γ hγ0 hγ1) ν 3) / 2 ∈
        Set.Icc (1 / 2 : ℝ) (1 / 2 + γ / 4)) ∧
    tvDist (twoStepKernel (example2Kernel γ hγ0 hγ1) ⟨Measure.dirac 0, inferInstance⟩ 2)
        (twoStepKernel (example2Kernel γ hγ0 hγ1) ⟨Measure.dirac 0, inferInstance⟩ 3) =
      2 * (1 - (1 / 2 : ℝ)) := by
  have hcol1_range : ∀ (μ : ProbabilityMeasure (Fin 4)) (x : Fin 4),
      0 ≤ example2TwoStepMatrix γ μ x 1 ∧ example2TwoStepMatrix γ μ x 1 ≤ 1 / 2 := fun μ x ↦ by
    have hm0 := prob_fin_real_singleton_mem_Icc μ 0
    have hm1 := prob_fin_real_singleton_mem_Icc μ 1
    have hm2 := prob_fin_real_singleton_mem_Icc μ 2
    have hm3 := prob_fin_real_singleton_mem_Icc μ 3
    have hsum := prob_fin_real_singleton_sum μ
    rw [Fin.sum_univ_four] at hsum
    fin_cases x <;> dsimp [example2TwoStepMatrix] <;> constructor <;> nlinarith
  have hcol12_sum : ∀ (μ : ProbabilityMeasure (Fin 4)) (x : Fin 4),
      example2TwoStepMatrix γ μ x 1 + example2TwoStepMatrix γ μ x 2 = 1 / 2 := fun μ x ↦ by
    fin_cases x <;> dsimp [example2TwoStepMatrix] <;> ring
  have hcol0_eq : ∀ (μ : ProbabilityMeasure (Fin 4)) (x : Fin 4),
      example2TwoStepMatrix γ μ x 0 = 1 / 4 := fun μ x ↦ by
    fin_cases x <;> rfl
  have hcol3_eq : ∀ (μ : ProbabilityMeasure (Fin 4)) (x : Fin 4),
      example2TwoStepMatrix γ μ x 3 = 1 / 4 := fun μ x ↦ by
    fin_cases x <;> rfl
  refine ⟨fun x y μ ν ↦ ?_, fun μ _ ↦ ?_, ?_⟩
  · rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
    simp_rw [example2_twoStepKernel_entries, hcol0_eq, hcol3_eq, sub_self, abs_zero, zero_add,
      add_zero]
    have h2 : example2TwoStepMatrix γ μ x 2 - example2TwoStepMatrix γ ν y 2 =
        -(example2TwoStepMatrix γ μ x 1 - example2TwoStepMatrix γ ν y 1) := by
      linarith [hcol12_sum μ x, hcol12_sum ν y]
    rw [h2, abs_neg]
    have hr1 := hcol1_range μ x
    have hr2 := hcol1_range ν y
    have habs : |example2TwoStepMatrix γ μ x 1 - example2TwoStepMatrix γ ν y 1| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
    simp_rw [example2_twoStepKernel_entries]
    dsimp [example2TwoStepMatrix]
    have hm1 := prob_fin_real_singleton_mem_Icc μ 1
    have hm2 := prob_fin_real_singleton_mem_Icc μ 2
    have hsum := prob_fin_real_singleton_sum μ
    rw [Fin.sum_univ_four] at hsum
    have hm0 := prob_fin_real_singleton_mem_Icc μ 0
    have hm3 := prob_fin_real_singleton_mem_Icc μ 3
    have hle1 : 1 / 4 * γ * ((μ : Measure (Fin 4)).real {1} + (μ : Measure (Fin 4)).real {2}) -
        1 / 2 ≤ 0 := by nlinarith
    have hge0 : 0 ≤ -(1 / 4) * γ *
        ((μ : Measure (Fin 4)).real {1} + (μ : Measure (Fin 4)).real {2}) + 1 / 2 := by
      nlinarith
    simp only [sub_self, abs_zero, zero_add, add_zero, sub_zero]
    rw [abs_of_nonpos hle1, abs_of_nonneg hge0]
    constructor <;> nlinarith
  · let δ0 : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac 0, inferInstance⟩
    rw [show (⟨Measure.dirac (0 : Fin 4), inferInstance⟩ : ProbabilityMeasure (Fin 4)) = δ0
        from rfl,
      tvDist_fin_eq_sum, Fin.sum_univ_four]
    simp_rw [example2_twoStepKernel_entries]
    simp [example2TwoStepMatrix, δ0, measureReal_def]
    norm_num

/-- Sharp two-step Lipschitz constant for `example2Kernel`: `λ₂ = γ / 2` (attained at `x = 0`,
`μ = dirac 0`, `ν = dirac 1`). -/
theorem example2_twoStep_lambda₂ (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (∀ (x : Fin 4) (μ ν : ProbabilityMeasure (Fin 4)),
      tvDist (twoStepKernel (example2Kernel γ hγ0 hγ1) μ x)
          (twoStepKernel (example2Kernel γ hγ0 hγ1) ν x) ≤
        (γ / 2) * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4))) ∧
    tvDist (twoStepKernel (example2Kernel γ hγ0 hγ1) ⟨Measure.dirac 0, inferInstance⟩ 0)
        (twoStepKernel (example2Kernel γ hγ0 hγ1) ⟨Measure.dirac 1, inferInstance⟩ 0) =
      (γ / 2) * tvDist (Measure.dirac (0 : Fin 4)) (Measure.dirac (1 : Fin 4)) := by
  constructor
  · intro x μ ν
    rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
    simp_rw [example2_twoStepKernel_entries]
    have h0 : |(μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}| ≤
        tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) / 2 :=
      abs_measureReal_sub_le_tvDist_div_two (by simp) (measurableSet_singleton 0)
    have h12 : |((μ : Measure (Fin 4)).real {1} + (μ : Measure (Fin 4)).real {2}) -
        ((ν : Measure (Fin 4)).real {1} + (ν : Measure (Fin 4)).real {2})| ≤
        tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) / 2 := by
      have hset : MeasurableSet ({1, 2} : Set (Fin 4)) := by simp
      have hsub := abs_measureReal_sub_le_tvDist_div_two
        (μ := (μ : Measure (Fin 4))) (ν := (ν : Measure (Fin 4))) (by simp) hset
      have heq : ∀ ρ : ProbabilityMeasure (Fin 4),
          (ρ : Measure (Fin 4)).real {1, 2} =
            (ρ : Measure (Fin 4)).real {1} + (ρ : Measure (Fin 4)).real {2} := fun ρ ↦ by
        rw [show ({1, 2} : Set (Fin 4)) = {1} ∪ {2} from rfl,
          measureReal_union (h₁ := measure_ne_top _ _) (h₂ := measure_ne_top _ _)
            (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton 2)]
      rwa [heq μ, heq ν] at hsub
    fin_cases x <;> dsimp [example2TwoStepMatrix]
    · simp only [sub_self, abs_zero, zero_add, add_zero]
      rw [abs_symm_gamma_affine_sub (c := 1 / 2) (by norm_num) hγ0.le (1 / 4) (1 / 4)]
      calc
        2 * (1 / 2) * (γ * |(μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}|)
          = γ * |(μ : Measure (Fin 4)).real {0} - (ν : Measure (Fin 4)).real {0}| := by ring
        _ ≤ γ * (tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) / 2) :=
            mul_le_mul_of_nonneg_left h0 hγ0.le
        _ = γ / 2 * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) := by ring
    · simp only [sub_self, abs_zero, zero_add, add_zero]
      rw [abs_symm_gamma_affine_sub (c := 1 / 4) (by norm_num) hγ0.le (1 / 4) (1 / 4)]
      calc
        2 * (1 / 4) *
            (γ * |((μ : Measure (Fin 4)).real {1} + (μ : Measure (Fin 4)).real {2}) -
              ((ν : Measure (Fin 4)).real {1} + (ν : Measure (Fin 4)).real {2})|)
          ≤ 2 * (1 / 4) * (γ * (tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) / 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 hγ0.le) (by norm_num)
        _ ≤ γ / 2 * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) := by
            have hγtv : 0 ≤ γ * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) :=
              mul_nonneg hγ0.le tvDist_nonneg
            linarith
    · simp only [sub_self, abs_zero, zero_add, add_zero]
      have hpair := abs_symm_gamma_affine_sub (c := 1 / 4) (by norm_num) hγ0.le 0 (1 / 2)
        ((μ : Measure (Fin 4)).real {1} + (μ : Measure (Fin 4)).real {2})
        ((ν : Measure (Fin 4)).real {1} + (ν : Measure (Fin 4)).real {2})
      simp only [add_zero] at hpair
      rw [hpair]
      calc
        2 * (1 / 4) *
            (γ * |((μ : Measure (Fin 4)).real {1} + (μ : Measure (Fin 4)).real {2}) -
              ((ν : Measure (Fin 4)).real {1} + (ν : Measure (Fin 4)).real {2})|)
          ≤ 2 * (1 / 4) * (γ * (tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) / 2)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 hγ0.le) (by norm_num)
        _ ≤ γ / 2 * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) := by
            have hγtv : 0 ≤ γ * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) :=
              mul_nonneg hγ0.le tvDist_nonneg
            linarith
    · simp only [sub_self, abs_zero, add_zero]
      exact mul_nonneg (by positivity) tvDist_nonneg
  · let δ0 : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac 0, inferInstance⟩
    let δ1 : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac 1, inferInstance⟩
    have hleft : tvDist (twoStepKernel (example2Kernel γ hγ0 hγ1) δ0 0)
        (twoStepKernel (example2Kernel γ hγ0 hγ1) δ1 0) = γ := by
      rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
      simp_rw [example2_twoStepKernel_entries]
      simp [example2TwoStepMatrix, δ0, δ1, measureReal_def]
      norm_num [abs_of_pos hγ0]; ring
    change tvDist (twoStepKernel (example2Kernel γ hγ0 hγ1) δ0 0)
      (twoStepKernel (example2Kernel γ hγ0 hγ1) δ1 0) = _
    rw [hleft, tvDist_dirac_zero_one_fin4]; ring

/-- Exponential convergence for `example2Kernel`: for every `0 < γ < 1 / 2`, `example2Kernel`
admits a unique invariant probability measure `π` and converges exponentially at rate
`1 / 2 + γ / 2 < 1`, even though the one-step Dobrushin coefficient vanishes (`α = 0 < λ`). -/
theorem example2_converges (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (∃! π : ProbabilityMeasure (Fin 4), IsInvariant (example2Kernel γ hγ0 hγ1) π) ∧
      ∀ π : ProbabilityMeasure (Fin 4), IsInvariant (example2Kernel γ hγ0 hγ1) π →
        ∀ (μ : ProbabilityMeasure (Fin 4)) (n : ℕ),
          tvDist (chainLaw (example2Kernel γ hγ0 hγ1) μ n : Measure (Fin 4)) (π : Measure (Fin 4)) ≤
            tvDist (μ : Measure (Fin 4)) (π : Measure (Fin 4)) *
              (1 - 1 / 2 + γ / 2) ^ (n / 2) * oddStepFactor γ n := by
  have hth := theorem1_existsUnique_invariant_and_rate (example2Kernel γ hγ0 hγ1)
    (α₂ := 1 / 2) (lam₂ := γ / 2) (lam₁ := γ)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
    (example2_twoStep_alpha₂ γ hγ0 hγ1).1 (example2_twoStep_lambda₂ γ hγ0 hγ1).1
    (example2_oneStep_lambda γ hγ0 hγ1).1
  exact ⟨hth.1, fun π hπ μ n ↦ (hth.2 π hπ μ).1 (by linarith) n⟩

end Section32Example

end Papers.arxiv_2105_09677

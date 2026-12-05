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

public import Papers.arxiv_2105_09677.Examples

/-!
# Counterexamples for Source Discrepancies

Compiling Lean counterexamples on genuine `NonlinearMarkovKernel` instances satisfying all standing
and local hypotheses of `main.tex` (`arXiv:2105.09677`):

1. **Critical-case denominator in Theorem 1 (`\eqref{pi_lambda=alpha}`) and Theorem 2
   (`\eqref{lambda=alpha}`)**: a two-state nonlinear Markov kernel `erratumCriticalKernel` on
   `Fin 2` with `α₂ = λ₂ = 24/49 ∈ (0, 1)` and `λ₁ = 4/7` has unique invariant measure `π = δ₁`,
   and starting from `μ₀ = δ₀` gives `tvDist (chainLaw P μ₀ 2) π = 50/49 > 98/97`, refuting the
   literal printed denominator `1 + (λ₂ * n / 2) * ‖μ₀ - π‖_TV` at `n = 2`.
2. **One-step Lipschitz constant in Section 3.1 (line 316)**: for `example1Kernel` with
   `γ = 3/1000 ≤ 0.004`, `tvDist (P δ₀ 0) (P δ₁ 0) = 3/250 > 0.004 * tvDist δ₀ δ₁`, showing
   the sharp one-step Lipschitz constant is `λ = 2γ` rather than `λ = γ`.
3. **Matrix entry sign in Section 3.1 (lines 338–339)**: the literal displayed formula
   `example1Delta γ μ (-499/1000) (-499/1000) + 249501/1000000` differs from
   `(twoStepKernel (example1Kernel γ ...) μ 0).real {2}` (causing the printed first row to sum
   to `454457/500000 ≠ 1` at uniform `μ` and `γ = 1/5`).

## Main declarations

* `Papers.arxiv_2105_09677.erratumCriticalKernel`: two-state counterexample kernel with
  `α₂ = λ₂ = 24 / 49`.
* `Papers.arxiv_2105_09677.erratum_th1_th2_lambda_eq_alpha_counterexample`: disproof of the
  printed `\eqref{pi_lambda=alpha}` and `\eqref{lambda=alpha}` bound at `n = 2`.
* `Papers.arxiv_2105_09677.erratum_sec31_oneStep_lambda_counterexample`: disproof of `λ = γ`
  and `λ ≤ α = 0.004` for `γ = 3/1000` in Section 3.1.
* `Papers.arxiv_2105_09677.erratum_sec31_matrix_sign_counterexample`: disproof of the
  printed `P_{μ₂}(1, 3)` formula and row-sum `1` in Section 3.1.

## Source correspondence

* `README.md#formalization-notes` and `main.tex`
  (`arXiv:2105.09677`, lines 95, 112, 258, 268, 316, 338–339).

## Formalization Notes

All three items are documented in `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2105_09677

section Erratum1Counterexample

/-- Two-state transition matrix on `Fin 2` with `c = 1/7`, `r = 4/7`:
row `0` is `(1/7 + 4/7 * μ{0}, 6/7 - 4/7 * μ{0})` and row `1` is `(4/7 * μ{0}, 1 - 4/7 * μ{0})`. -/
noncomputable def erratumCriticalMatrix (μ : ProbabilityMeasure (Fin 2)) (i j : Fin 2) : ℝ :=
  let p : ℝ := (μ : Measure (Fin 2)).real {0}
  match i, j with
  | 0, 0 => 1 / 7 + 4 / 7 * p
  | 0, 1 => 6 / 7 - 4 / 7 * p
  | 1, 0 => 4 / 7 * p
  | 1, 1 => 1 - 4 / 7 * p

/-- Definitional unfolding of `erratumCriticalMatrix`. -/
theorem erratumCriticalMatrix_def (μ : ProbabilityMeasure (Fin 2)) (i j : Fin 2) :
    erratumCriticalMatrix μ i j =
      let p : ℝ := (μ : Measure (Fin 2)).real {0}
      match i, j with
      | 0, 0 => 1 / 7 + 4 / 7 * p
      | 0, 1 => 6 / 7 - 4 / 7 * p
      | 1, 0 => 4 / 7 * p
      | 1, 1 => 1 - 4 / 7 * p :=
  rfl

/-- Nonnegativity of every entry of `erratumCriticalMatrix`. -/
lemma erratumCriticalMatrix_nonneg (μ : ProbabilityMeasure (Fin 2)) (i j : Fin 2) :
    0 ≤ erratumCriticalMatrix μ i j := by
  have hp0 : 0 ≤ (μ : Measure (Fin 2)).real {0} := measureReal_nonneg
  have hp1 : (μ : Measure (Fin 2)).real {0} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  fin_cases i <;> fin_cases j <;> dsimp [erratumCriticalMatrix] <;> linarith

/-- Row sums of `erratumCriticalMatrix` equal `1`. -/
lemma erratumCriticalMatrix_sum (μ : ProbabilityMeasure (Fin 2)) (i : Fin 2) :
    ∑ j : Fin 2, erratumCriticalMatrix μ i j = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_two, erratumCriticalMatrix]
  ring

/-- Two-state nonlinear Markov kernel with `α₂ = λ₂ = 24 / 49` and `λ₁ = 4 / 7`. -/
noncomputable def erratumCriticalKernel : NonlinearMarkovKernel (Fin 2) :=
  ofMatrixFamily erratumCriticalMatrix erratumCriticalMatrix_nonneg erratumCriticalMatrix_sum

/-- Definitional unfolding of `erratumCriticalKernel`. -/
theorem erratumCriticalKernel_def :
    erratumCriticalKernel =
      ofMatrixFamily erratumCriticalMatrix erratumCriticalMatrix_nonneg
        erratumCriticalMatrix_sum :=
  rfl

private lemma erratumCritical_oneStep_singleton (μ : ProbabilityMeasure (Fin 2)) :
    (oneStepLaw erratumCriticalKernel μ : Measure (Fin 2)).real {0} =
      5 / 7 * (μ : Measure (Fin 2)).real {0} := by
  rw [erratumCriticalKernel, oneStepLaw_ofMatrixFamily_real_singleton, Fin.sum_univ_two]
  have h1 : (μ : Measure (Fin 2)).real {0} + (μ : Measure (Fin 2)).real {1} = 1 := by
    have hu : (({0} : Set (Fin 2)) ∪ {1}) = Set.univ := by ext x; fin_cases x <;> simp
    have hdisj : Disjoint ({0} : Set (Fin 2)) {1} := Set.disjoint_singleton.mpr (by decide)
    rw [← measureReal_union (h₁ := measure_ne_top _ _) (h₂ := measure_ne_top _ _) hdisj
      (measurableSet_singleton 1), hu, probReal_univ]
  have hm1 : (μ : Measure (Fin 2)).real {1} = 1 - (μ : Measure (Fin 2)).real {0} := by linarith
  simp only [Fin.isValue, erratumCriticalMatrix, hm1]
  ring

private lemma erratumCritical_twoStep_entries (μ : ProbabilityMeasure (Fin 2)) (i j : Fin 2) :
    (twoStepKernel erratumCriticalKernel μ i).real {j} =
      match i, j with
      | 0, 0 => 1 / 49 + 24 / 49 * (μ : Measure (Fin 2)).real {0}
      | 0, 1 => 48 / 49 - 24 / 49 * (μ : Measure (Fin 2)).real {0}
      | 1, 0 => 24 / 49 * (μ : Measure (Fin 2)).real {0}
      | 1, 1 => 1 - 24 / 49 * (μ : Measure (Fin 2)).real {0} := by
  rw [erratumCriticalKernel, twoStepKernel_ofMatrixFamily_real_singleton, Fin.sum_univ_two]
  have hone : (oneStepLaw (ofMatrixFamily erratumCriticalMatrix erratumCriticalMatrix_nonneg
      erratumCriticalMatrix_sum) μ : Measure (Fin 2)).real {0} =
      5 / 7 * (μ : Measure (Fin 2)).real {0} := erratumCritical_oneStep_singleton μ
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, erratumCriticalMatrix, hone] <;> ring

/-- Counterexample showing necessity of the `1 / 2` factor in the critical denominator:
`erratumCriticalKernel` satisfies the two-step Dobrushin and Lipschitz bounds with
`α₂ = λ₂ = 24 / 49 ∈ (0, 1)` and one-step Lipschitz bound `λ₁ = 4 / 7`, has invariant measure
`π = δ₁`, and for `μ₀ = δ₀` at `n = 2` gives `tvDist (chainLaw P μ₀ 2) π = 50 / 49`, strictly
exceeding `2 / (1 + (24 / 49) * 2) = 98 / 97`. -/
theorem erratum_th1_th2_lambda_eq_alpha_counterexample :
    (∀ (x y : Fin 2) (μ ν : ProbabilityMeasure (Fin 2)),
      tvDist (twoStepKernel erratumCriticalKernel μ x)
          (twoStepKernel erratumCriticalKernel ν y) ≤ 2 * (1 - (24 / 49 : ℝ))) ∧
    (∀ (x : Fin 2) (μ ν : ProbabilityMeasure (Fin 2)),
      tvDist (twoStepKernel erratumCriticalKernel μ x)
          (twoStepKernel erratumCriticalKernel ν x) ≤
        (24 / 49 : ℝ) * tvDist (μ : Measure (Fin 2)) (ν : Measure (Fin 2))) ∧
    (∀ (x : Fin 2) (μ ν : ProbabilityMeasure (Fin 2)),
      tvDist (erratumCriticalKernel μ x) (erratumCriticalKernel ν x) ≤
        (4 / 7 : ℝ) * tvDist (μ : Measure (Fin 2)) (ν : Measure (Fin 2))) ∧
    IsInvariant erratumCriticalKernel
      (⟨Measure.dirac 1, inferInstance⟩ : ProbabilityMeasure (Fin 2)) ∧
    (let μ₀ : ProbabilityMeasure (Fin 2) := ⟨Measure.dirac 0, inferInstance⟩
     let π : ProbabilityMeasure (Fin 2) := ⟨Measure.dirac 1, inferInstance⟩
     tvDist (chainLaw erratumCriticalKernel μ₀ 2 : Measure (Fin 2)) (π : Measure (Fin 2)) >
       (tvDist (μ₀ : Measure (Fin 2)) (π : Measure (Fin 2)) /
         (1 + ((24 / 49 : ℝ) * 2 / 2) *
           tvDist (μ₀ : Measure (Fin 2)) (π : Measure (Fin 2)))) *
         oddStepFactor (4 / 7) 2) := by
  have htv2 : ∀ (p q : Measure (Fin 2)) [IsProbabilityMeasure p] [IsProbabilityMeasure q],
      tvDist p q = 2 * |p.real {0} - q.real {0}| := fun p q _ _ ↦ by
    have hsum : ∀ (r : Measure (Fin 2)) [IsProbabilityMeasure r],
        r.real {0} + r.real {1} = 1 := fun r _ ↦ by
      have hu : (({0} : Set (Fin 2)) ∪ {1}) = Set.univ := by ext x; fin_cases x <;> simp
      have hdisj : Disjoint ({0} : Set (Fin 2)) {1} := Set.disjoint_singleton.mpr (by decide)
      rw [← measureReal_union (h₁ := measure_ne_top _ _) (h₂ := measure_ne_top _ _) hdisj
        (measurableSet_singleton 1), hu, probReal_univ]
    rw [tvDist_fin_eq_sum, Fin.sum_univ_two]
    have h1 : p.real {1} - q.real {1} = -(p.real {0} - q.real {0}) := by
      linarith [hsum p, hsum q]
    rw [h1, abs_neg, two_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y μ ν
    rw [htv2, erratumCritical_twoStep_entries, erratumCritical_twoStep_entries]
    have hp0 : 0 ≤ (μ : Measure (Fin 2)).real {0} ∧ (μ : Measure (Fin 2)).real {0} ≤ 1 :=
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have hq0 : 0 ≤ (ν : Measure (Fin 2)).real {0} ∧ (ν : Measure (Fin 2)).real {0} ≤ 1 :=
      ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
    have hmul : ∀ d : ℝ, 2 * d ≤ 2 * (1 - (24 / 49 : ℝ)) ↔ d ≤ 25 / 49 := fun d ↦ by
      constructor <;> intro h <;> linarith
    fin_cases x <;> fin_cases y <;> dsimp only <;> rw [hmul, abs_le] <;>
      constructor <;> linarith
  · intro x μ ν
    rw [htv2, htv2 (μ : Measure (Fin 2)) (ν : Measure (Fin 2)),
      erratumCritical_twoStep_entries, erratumCritical_twoStep_entries]
    fin_cases x <;> dsimp only
    · rw [show 1 / 49 + 24 / 49 * (μ : Measure (Fin 2)).real {0} -
          (1 / 49 + 24 / 49 * (ν : Measure (Fin 2)).real {0}) =
          24 / 49 * ((μ : Measure (Fin 2)).real {0} - (ν : Measure (Fin 2)).real {0}) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24 / 49)]
      linarith
    · rw [show 24 / 49 * (μ : Measure (Fin 2)).real {0} -
          24 / 49 * (ν : Measure (Fin 2)).real {0} =
          24 / 49 * ((μ : Measure (Fin 2)).real {0} - (ν : Measure (Fin 2)).real {0}) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24 / 49)]
      linarith
  · intro x μ ν
    rw [htv2, htv2 (μ : Measure (Fin 2)) (ν : Measure (Fin 2))]
    simp only [erratumCriticalKernel, ofMatrixFamily_real_apply_singleton]
    fin_cases x <;> dsimp [erratumCriticalMatrix]
    · rw [show 1 / 7 + 4 / 7 * (μ : Measure (Fin 2)).real {0} -
          (1 / 7 + 4 / 7 * (ν : Measure (Fin 2)).real {0}) =
          4 / 7 * ((μ : Measure (Fin 2)).real {0} - (ν : Measure (Fin 2)).real {0}) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 7)]
      linarith
    · rw [show 4 / 7 * (μ : Measure (Fin 2)).real {0} -
          4 / 7 * (ν : Measure (Fin 2)).real {0} =
          4 / 7 * ((μ : Measure (Fin 2)).real {0} - (ν : Measure (Fin 2)).real {0}) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 7)]
      linarith
  · let δ1 : ProbabilityMeasure (Fin 2) := ⟨Measure.dirac 1, inferInstance⟩
    change IsInvariant erratumCriticalKernel δ1
    rw [isInvariant_def]
    apply Subtype.ext
    apply Measure.ext_iff_singleton.mpr
    intro b
    have h0 : (oneStepLaw erratumCriticalKernel δ1 : Measure (Fin 2)).real {0} = 0 := by
      rw [erratumCritical_oneStep_singleton]
      simp [δ1, measureReal_def]
    have h1 : (oneStepLaw erratumCriticalKernel δ1 : Measure (Fin 2)).real {1} = 1 := by
      have hsum : (oneStepLaw erratumCriticalKernel δ1 : Measure (Fin 2)).real {0} +
          (oneStepLaw erratumCriticalKernel δ1 : Measure (Fin 2)).real {1} = 1 := by
        have hu : (({0} : Set (Fin 2)) ∪ {1}) = Set.univ := by ext x; fin_cases x <;> simp
        have hdisj : Disjoint ({0} : Set (Fin 2)) {1} := Set.disjoint_singleton.mpr (by decide)
        rw [← measureReal_union (h₁ := measure_ne_top _ _) (h₂ := measure_ne_top _ _) hdisj
          (measurableSet_singleton 1), hu, probReal_univ]
      linarith
    fin_cases b
    · have := congrArg ENNReal.ofReal h0
      simpa [δ1, measureReal_def] using this
    · have := congrArg ENNReal.ofReal h1
      simpa [δ1, measureReal_def] using this
  · dsimp only
    set μ₀ : ProbabilityMeasure (Fin 2) := ⟨Measure.dirac 0, inferInstance⟩
    set π : ProbabilityMeasure (Fin 2) := ⟨Measure.dirac 1, inferInstance⟩
    have h1 : (chainLaw erratumCriticalKernel μ₀ 1 : Measure (Fin 2)).real {0} = 5 / 7 := by
      rw [chainLaw_succ, chainLaw_zero, erratumCritical_oneStep_singleton]
      simp [μ₀, measureReal_def]
    have h2 : (chainLaw erratumCriticalKernel μ₀ 2 : Measure (Fin 2)).real {0} = 25 / 49 := by
      have hstep : chainLaw erratumCriticalKernel μ₀ 2 =
          oneStepLaw erratumCriticalKernel (chainLaw erratumCriticalKernel μ₀ 1) :=
        chainLaw_succ erratumCriticalKernel μ₀ 1
      rw [hstep, erratumCritical_oneStep_singleton, h1]
      ring
    have hπ0 : (π : Measure (Fin 2)).real {0} = 0 := by simp [π, measureReal_def]
    have hμ0 : (μ₀ : Measure (Fin 2)).real {0} = 1 := by simp [μ₀, measureReal_def]
    have hlhs : tvDist (chainLaw erratumCriticalKernel μ₀ 2 : Measure (Fin 2))
        (π : Measure (Fin 2)) = 50 / 49 := by
      rw [htv2, h2, hπ0]; norm_num
    have htv0 : tvDist (μ₀ : Measure (Fin 2)) (π : Measure (Fin 2)) = 2 := by
      rw [htv2, hμ0, hπ0]; norm_num
    have hodd : oddStepFactor (4 / 7) 2 = 1 := oddStepFactor_even (n := 2) (by decide)
    rw [hlhs, htv0, hodd]
    norm_num

end Erratum1Counterexample

section Section31ErrataCounterexamples

/-- Counterexample showing that for `example1Kernel` with `γ = 3 / 1000 ≤ 1 / 250`, the one-step
Lipschitz bound fails with constant `γ` and with constant `1 / 250` on `μ = δ₀` and `ν = δ₁`. -/
theorem erratum_sec31_oneStep_lambda_counterexample :
    let γ : ℝ := 3 / 1000
    let P := example1Kernel γ (by norm_num) (by norm_num)
    let μ : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac 0, inferInstance⟩
    let ν : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac 1, inferInstance⟩
    tvDist (P μ 0) (P ν 0) > (1 / 250 : ℝ) * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) ∧
    tvDist (P μ 0) (P ν 0) > γ * tvDist (μ : Measure (Fin 4)) (ν : Measure (Fin 4)) := by
  dsimp only
  have h1 := (example1_oneStep_lambda (3 / 1000) (by norm_num) (by norm_num)).2
  have htv : tvDist (Measure.dirac (0 : Fin 4)) (Measure.dirac (1 : Fin 4)) = 2 := by
    rw [tvDist_fin_eq_sum, Fin.sum_univ_four]
    simp [measureReal_def]; norm_num
  have hleft : tvDist (example1Kernel (3 / 1000) (by norm_num) (by norm_num)
        ⟨Measure.dirac 0, inferInstance⟩ 0)
      (example1Kernel (3 / 1000) (by norm_num) (by norm_num)
        ⟨Measure.dirac 1, inferInstance⟩ 0) = 3 / 250 := by
    rw [h1, htv]
    norm_num
  rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk, hleft, htv]
  constructor <;> norm_num

/-- Uniform probability measure on `Fin 4`. -/
noncomputable def unifFin4 : ProbabilityMeasure (Fin 4) :=
  ⟨(1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3),
    ⟨by
      simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
        measure_univ, smul_eq_mul]
      norm_num
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩⟩

/-- Definitional unfolding of `unifFin4`. -/
theorem unifFin4_def :
    unifFin4 =
      ⟨(1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3),
        unifFin4.2⟩ :=
  rfl

/-- Counterexample at `γ = 1 / 5` and uniform `μ = unifFin4`: the expression
`example1Delta γ μ (-499 / 1000) (-499 / 1000) + 249501 / 1000000` disagrees with the true `(0, 2)`
two-step transition probability and makes row `0` sum to `454457 / 500000 ≠ 1`. -/
theorem erratum_sec31_matrix_sign_counterexample :
    let γ : ℝ := 1 / 5
    let μ : ProbabilityMeasure (Fin 4) := unifFin4
    let printedEntry02 : ℝ :=
      example1Delta γ μ (-(499 / 1000)) (-(499 / 1000)) + 249501 / 1000000
    let trueEntry00 : ℝ :=
      (twoStepKernel (example1Kernel γ (by norm_num) (by norm_num)) μ 0).real {0}
    printedEntry02 ≠ (twoStepKernel (example1Kernel γ (by norm_num) (by norm_num)) μ 0).real {2} ∧
    trueEntry00 + trueEntry00 + printedEntry02 + printedEntry02 = 454457 / 500000 := by
  dsimp only
  have hm0 : ∀ i : Fin 4, (unifFin4 : Measure (Fin 4)).real {i} = 1 / 4 := fun i ↦ by
    fin_cases i <;> simp [unifFin4, measureReal_def]
  rw [example1_twoStepKernel_entries, example1_twoStepKernel_entries,
    example1TwoStepMatrix_apply_0_0, example1TwoStepMatrix_apply_0_2]
  simp_rw [example1Delta_def, example1Zeta_def, example1Xi_def, hm0]
  constructor <;> norm_num

end Section31ErrataCounterexamples

end Papers.arxiv_2105_09677

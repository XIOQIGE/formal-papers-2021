module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Zirui Zhou, Anthony
   Man-Cho So, "Optimal Non-Convex Exact Recovery in Stochastic Block Model via Projected Power
   Method", arXiv:2106.05644, https://arxiv.org/abs/2106.05644. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05644.Defs
public import Papers.arxiv_2106_05644.ContractionAndTail
public import PaperLib.Probability.RandomMatrix.SparseBernoulliNorm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Spectral-Norm Deviation Bound and High-Probability Good Event in the Symmetric SBM

This module formalizes Lemma `lem:spectral-norm-Delta` from Section 3.1 of `arXiv:2106.05644v1`
(Wang–Liu–Zhou–So) under
standard Lean axioms, and packages the joint high-probability realization event (`ppmGoodEvent`)
combining binary symmetry, spectral concentration of `Δ = A - E[A]`, and the community block-gap
condition of Lemma `lem:block-gap`:

- **Explicit spectral deviation constant (`ppmC₁`)**: sets
  `ppmC₁ α = √α * Matrix.leiRinaldoConst α 3`, depending solely on `α` (`> 0` whenever `α > 0`).
- **Spectral-norm tail and high-probability bounds (`spectralNorm_sub_expected_tail_le`,
  `spectralNorm_sub_expected_prob_ge`)**: specializes the Lei–Rinaldo sparse Bernoulli spectral
  concentration theorem (`Matrix.measureReal_spectralNorm_sub_gt_of_bernoulli`,
  `Matrix.measureReal_spectralNorm_sub_le`) to `IsSymmetricSBM` in the logarithmic degree regime
  `p = α log n / n`, `q = β log n / n` (`β ≤ α`, `0 < α`), establishing
  `P(spectralNorm (A - E[A]) > c₁ √(log n)) ≤ n⁻³` and complement probability `≥ 1 - n⁻³`.
- **Combined PPM good event (`ppmGoodEvent`, `ppmGoodEvent_fail_le`, `ppmGoodEvent_prob_ge`)**:
  combines `{0, 1}` symmetry of `A ω`, `spectralNorm (A ω - E[A]) ≤ c₁ √(log n)`, and the
  simultaneous block-gap bound `(A ω * H*)_{ik} - (A ω * H*)_{il} ≥ γ log n` with probability at
  least `1 - n⁻³ - K n^{-c₂}`.

## Main declarations

- `Papers.arxiv_2106_05644.ppmC₁`, `Papers.arxiv_2106_05644.ppmC₁_def`,
  `Papers.arxiv_2106_05644.ppmC₁_pos`
- `Papers.arxiv_2106_05644.spectralNorm_sub_expected_tail_le`,
  `Papers.arxiv_2106_05644.spectralNorm_sub_expected_prob_ge`
- `Papers.arxiv_2106_05644.ppmGoodEvent`, `Papers.arxiv_2106_05644.ppmGoodEvent_def`,
  `Papers.arxiv_2106_05644.ppmGoodEvent_iff`
- `Papers.arxiv_2106_05644.ppmGoodEvent_fail_le`,
  `Papers.arxiv_2106_05644.ppmGoodEvent_prob_ge`

## Source correspondence

- `PPM.tex`, and the joint union-bound setup in the proofs of
  `\label{prop:contra-PGM}` and `\label{thm-2}`.

## Formalization Notes

None in Lemma `lem:spectral-norm-Delta`.
-/

public section

namespace Papers.arxiv_2106_05644

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix.Norms.Frobenius ProbabilityTheory

/-! ### Explicit Spectral-Norm Constant and Expectation Bounds -/

section SpectralNormDelta

/-- Explicit constant `c₁ = √α * Matrix.leiRinaldoConst α 3` in Lemma `lem:spectral-norm-Delta`. -/
noncomputable def ppmC₁ (α : ℝ) : ℝ :=
  Real.sqrt α * Matrix.leiRinaldoConst α 3

/-- Definitional unfolding of `ppmC₁`. -/
theorem ppmC₁_def (α : ℝ) :
    ppmC₁ α = Real.sqrt α * Matrix.leiRinaldoConst α 3 := by
  rfl

/-- Whenever `0 < α`, the spectral-norm constant `ppmC₁ α` is strictly positive. -/
theorem ppmC₁_pos {α : ℝ} (hα : 0 < α) : 0 < ppmC₁ α := by
  rw [ppmC₁_def]
  exact mul_pos (Real.sqrt_pos.mpr hα) (Matrix.leiRinaldoConst_pos hα (by norm_num))

/-- Scale identity relating `ppmC₁ α * √(log n)` to `Matrix.leiRinaldoConst α 3 * √(α * log n)`. -/
theorem ppmC₁_mul_sqrt_log {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    ppmC₁ α * Real.sqrt (Real.log n) =
      Matrix.leiRinaldoConst α 3 * Real.sqrt (α * Real.log n) := by
  rw [ppmC₁_def, Real.sqrt_mul hα]
  ring

private theorem expectedSbmMatrix_mem_Icc_of_sbm {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q : ℝ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (h : IsSymmetricSBM P p q Hstar A) (i j : Fin n) :
    expectedSbmMatrix p q Hstar i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [expectedSbmMatrix_apply_eq_ite p q h.Hstar_mem i j]
  split_ifs
  · exact h.p_mem_Icc
  · exact h.q_mem_Icc

private theorem expectedSbmMatrix_le_of_le {n K : ℕ} {p q : ℝ} (hq_le_p : q ≤ p)
    {Hstar : Matrix (Fin n) (Fin K) ℝ} (hH : Hstar ∈ balancedClusteringMatrices n K)
    (i j : Fin n) :
    expectedSbmMatrix p q Hstar i j ≤ p := by
  rw [expectedSbmMatrix_apply_eq_ite p q hH i j]
  split_ifs
  · exact le_rfl
  · exact hq_le_p

private theorem hasLaw_entry_expectedSbmMatrix {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q : ℝ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (h : IsSymmetricSBM P p q Hstar A) (i j : Fin n) :
    HasLaw (fun ω ↦ A ω i j)
      Ber((1 : ℝ), 0, ⟨expectedSbmMatrix p q Hstar i j,
        expectedSbmMatrix_mem_Icc_of_sbm h i j⟩) P := by
  have hl := h.hasLaw_entry i j
  have heq := expectedSbmMatrix_apply_eq_ite p q h.Hstar_mem i j
  by_cases h1 : (Hstar * Hstarᵀ) i j = 1
  · simp only [h1, ↓reduceIte] at hl heq
    convert hl using 2
    exact Subtype.ext heq
  · simp only [h1, ↓reduceIte] at hl heq
    convert hl using 2
    exact Subtype.ext heq

/-- **Spectral-norm deviation upper tail (`lem:spectral-norm-Delta`)**: under `IsSymmetricSBM`
with `p = α log n / n`, `q = β log n / n`, `0 < α`, and `β ≤ α`, the spectral norm of
`Δ = A - E[A]` exceeds `ppmC₁ α * √(log n)` with probability at most `n⁻³`. -/
theorem spectralNorm_sub_expected_tail_le {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hα : 0 < α) (hβα : β ≤ α)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n) :
    P.real {ω | ppmC₁ α * Real.sqrt (Real.log n) <
        Matrix.spectralNorm (A ω - expectedSbmMatrix p q Hstar)} ≤
      (n : ℝ) ^ (-(3 : ℝ)) := by
  have hn : 2 ≤ n := h.two_le_n
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hq_le_p : q ≤ p := by
    rw [hp_eq, hq_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβα hlog_nn) (Nat.cast_nonneg n)
  have hPd : ∀ i j, expectedSbmMatrix p q Hstar i j ≤ (α * Real.log n) / n := fun i j ↦
    (expectedSbmMatrix_le_of_le hq_le_p h.Hstar_mem i j).trans_eq hp_eq
  have htail := Matrix.measureReal_spectralNorm_sub_gt_of_bernoulli
    (μ := P) hn (c₀ := α) (r := 3) (d := α * Real.log n) hα (by norm_num) le_rfl
    h.isSymm (expectedSbmMatrix_mem_Icc_of_sbm h) hPd h.iIndepFun_upper
    (hasLaw_entry_expectedSbmMatrix h)
  rwa [← ppmC₁_mul_sqrt_log hα.le n] at htail

/-- **High-probability form of Lemma `lem:spectral-norm-Delta`**: under `IsSymmetricSBM` with
`p = α log n / n`, `q = β log n / n`, `0 < α`, and `β ≤ α`,
`spectralNorm (A - E[A]) ≤ ppmC₁ α * √(log n)` holds with probability at least `1 - n⁻³`. -/
theorem spectralNorm_sub_expected_prob_ge {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hα : 0 < α) (hβα : β ≤ α)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n) :
    1 - (n : ℝ) ^ (-(3 : ℝ)) ≤
      P.real {ω | Matrix.spectralNorm (A ω - expectedSbmMatrix p q Hstar) ≤
        ppmC₁ α * Real.sqrt (Real.log n)} := by
  have hn : 2 ≤ n := h.two_le_n
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hq_le_p : q ≤ p := by
    rw [hp_eq, hq_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hβα hlog_nn) (Nat.cast_nonneg n)
  have hPd : ∀ i j, expectedSbmMatrix p q Hstar i j ≤ (α * Real.log n) / n := fun i j ↦
    (expectedSbmMatrix_le_of_le hq_le_p h.Hstar_mem i j).trans_eq hp_eq
  have hprob := Matrix.measureReal_spectralNorm_sub_le
    (μ := P) hn (c₀ := α) (r := 3) (d := α * Real.log n) hα (by norm_num) le_rfl
    h.isSymm (expectedSbmMatrix_mem_Icc_of_sbm h) hPd h.iIndepFun_upper
    (hasLaw_entry_expectedSbmMatrix h)
  rwa [← ppmC₁_mul_sqrt_log hα.le n] at hprob

/-- **Unrestricted form of Lemma `lem:spectral-norm-Delta`**: for `0 < α` and any `β : ℝ`
(in particular for arbitrary `0 < α` and `0 < β` without assuming `β ≤ α`), setting
`c₁ = ppmC₁ (max α β) > 0` (depending solely on `α` and `β`), every symmetric SBM with
`p = α log n / n` and `q = β log n / n` satisfies `spectralNorm (A - E[A]) ≤ c₁ * √(log n)`
with probability at least `1 - n⁻³`. -/
theorem spectralNorm_sub_expected_prob_ge_max {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hα : 0 < α)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n) :
    0 < ppmC₁ (max α β) ∧
      1 - (n : ℝ) ^ (-(3 : ℝ)) ≤
        P.real {ω | Matrix.spectralNorm (A ω - expectedSbmMatrix p q Hstar) ≤
          ppmC₁ (max α β) * Real.sqrt (Real.log n)} := by
  have hm_pos : 0 < max α β := lt_of_lt_of_le hα (le_max_left α β)
  refine ⟨ppmC₁_pos hm_pos, ?_⟩
  have hn : 2 ≤ n := h.two_le_n
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hp_le : p ≤ (max α β * Real.log n) / n := by
    rw [hp_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left α β) hlog_nn) (Nat.cast_nonneg n)
  have hq_le : q ≤ (max α β * Real.log n) / n := by
    rw [hq_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right α β) hlog_nn) (Nat.cast_nonneg n)
  have hPd : ∀ i j, expectedSbmMatrix p q Hstar i j ≤ (max α β * Real.log n) / n := fun i j ↦ by
    rw [expectedSbmMatrix_apply_eq_ite p q h.Hstar_mem i j]
    split_ifs
    · exact hp_le
    · exact hq_le
  have hprob := Matrix.measureReal_spectralNorm_sub_le
    (μ := P) hn (c₀ := max α β) (r := 3) (d := max α β * Real.log n) hm_pos (by norm_num) le_rfl
    h.isSymm (expectedSbmMatrix_mem_Icc_of_sbm h) hPd h.iIndepFun_upper
    (hasLaw_entry_expectedSbmMatrix h)
  rwa [← ppmC₁_mul_sqrt_log hm_pos.le n] at hprob

end SpectralNormDelta

/-! ### Combined High-Probability Good Event for PPM Analysis -/

section GoodEvent

/-- Deterministic good-realization predicate for the adjacency matrix `A` relative to ground-truth
partition `H*` and SBM parameters `(p, q, α, β)`:
1. `A` is symmetric and `{0, 1}`-valued;
2. `spectralNorm (A - E[A]) ≤ ppmC₁ α * √(log n)`; and
3. `(A H*)_{ik} - (A H*)_{il} ≥ ppmGamma K α β * log n` for all `k ≠ l` and
   `i ∈ clusterPartition H* k`. -/
def ppmGoodEvent {n K : ℕ} (p q α β : ℝ) (Hstar : Matrix (Fin n) (Fin K) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar) ≤ ppmC₁ α * Real.sqrt (Real.log n) ∧
    (∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k,
      ppmGamma K α β * Real.log n ≤ (A * Hstar) i k - (A * Hstar) i l)

/-- Definitional unfolding of `ppmGoodEvent`. -/
theorem ppmGoodEvent_def {n K : ℕ} (p q α β : ℝ) (Hstar : Matrix (Fin n) (Fin K) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ppmGoodEvent p q α β Hstar A =
      (A.IsSymm ∧
        (∀ i j, A i j = 0 ∨ A i j = 1) ∧
        Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar) ≤
          ppmC₁ α * Real.sqrt (Real.log n) ∧
        (∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k,
          ppmGamma K α β * Real.log n ≤ (A * Hstar) i k - (A * Hstar) i l)) := by
  rfl

/-- Characterization of `ppmGoodEvent`. -/
@[simp, grind =]
theorem ppmGoodEvent_iff {n K : ℕ} {p q α β : ℝ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    ppmGoodEvent p q α β Hstar A ↔
      A.IsSymm ∧
        (∀ i j, A i j = 0 ∨ A i j = 1) ∧
        Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar) ≤
          ppmC₁ α * Real.sqrt (Real.log n) ∧
        (∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k,
          ppmGamma K α β * Real.log n ≤ (A * Hstar) i k - (A * Hstar) i l) := by
  rfl

private theorem continuous_spectralNorm_sub_const {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ Matrix.spectralNorm (M - M₀) := by
  refine continuous_iff_continuousAt.mpr fun A ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {B} hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist
  rw [Real.dist_eq]
  have h1 : Matrix.spectralNorm (B - M₀) ≤
      Matrix.spectralNorm (A - M₀) + Matrix.spectralNorm (B - A) := by
    rw [show B - M₀ = (A - M₀) + (B - A) by abel]
    exact Matrix.spectralNorm_add_le _ _
  have h2 : Matrix.spectralNorm (A - M₀) ≤
      Matrix.spectralNorm (B - M₀) + Matrix.spectralNorm (B - A) := by
    rw [show A - M₀ = (B - M₀) - (B - A) by abel]
    exact Matrix.spectralNorm_sub_le _ _
  have hle : |Matrix.spectralNorm (B - M₀) - Matrix.spectralNorm (A - M₀)| ≤
      Matrix.spectralNorm (B - A) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  exact hle.trans_lt ((Matrix.spectralNorm_le_frobenius_norm (B - A)).trans_lt hdist)

/-- Union-bound upper tail on the complement `{ω | ¬ ppmGoodEvent p q α β H* (A ω)}` under
`IsSymmetricSBM` above the information-theoretic threshold `√K < √α - √β`. -/
theorem ppmGoodEvent_fail_le {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n) :
    P.real {ω | ¬ ppmGoodEvent p q α β Hstar (A ω)} ≤
      (n : ℝ) ^ (-(3 : ℝ)) + (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hK_pos : 0 < K := lt_of_lt_of_le (by decide) h.two_le_K
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK_pos)
  have hβα : β < α := (Real.sqrt_lt_sqrt_iff hβ.le).mp (by linarith)
  have hα : 0 < α := hβ.trans hβα
  let E01 : Set Ω := {ω | ¬ ∀ i j : Fin n, A ω i j = 0 ∨ A ω i j = 1}
  let Espec : Set Ω :=
    {ω | ppmC₁ α * Real.sqrt (Real.log n) <
      Matrix.spectralNorm (A ω - expectedSbmMatrix p q Hstar)}
  let Egap : Set Ω :=
    {ω | ∃ k l : Fin K, k ≠ l ∧ ∃ i ∈ clusterPartition Hstar k,
      (A ω * Hstar) i k - (A ω * Hstar) i l < ppmGamma K α β * Real.log n}
  have hsub : {ω | ¬ ppmGoodEvent p q α β Hstar (A ω)} ⊆ E01 ∪ (Espec ∪ Egap) := by
    intro ω hω
    rw [Set.mem_ofPred_eq, ppmGoodEvent_iff] at hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hn01, hnspec, hngap⟩
    simp only [E01, Espec, Egap, Set.mem_ofPred_eq, not_not, not_lt, not_exists, not_and]
      at hn01 hnspec hngap
    exact hω ⟨h.isSymm ω, hn01, hnspec, fun k l hkl i hi ↦ hngap k l hkl i hi⟩
  have hE01_zero : P.real E01 = 0 := by
    have hae : ∀ᵐ ω ∂P, ∀ i j : Fin n, A ω i j = 0 ∨ A ω i j = 1 := by
      have hae_prod : ∀ u ∈ (Finset.univ : Finset (Fin n × Fin n)),
          ∀ᵐ ω ∂P, A ω u.1 u.2 = 0 ∨ A ω u.1 u.2 = 1 := fun u _ ↦ h.ae_zero_or_one u.1 u.2
      filter_upwards [(Filter.eventually_all_finset _).mpr hae_prod] with ω hω i j
      exact hω (i, j) (Finset.mem_univ _)
    rw [measureReal_eq_zero_iff]
    exact ae_iff.1 hae
  have hEspec := spectralNorm_sub_expected_tail_le h hα hβα.le hp_eq hq_eq
  have hEgap := block_gap_tail_le h hβ hthr hp_eq hq_eq
  calc
    P.real {ω | ¬ ppmGoodEvent p q α β Hstar (A ω)}
        ≤ P.real (E01 ∪ (Espec ∪ Egap)) := measureReal_mono hsub
    _ ≤ P.real E01 + (P.real Espec + P.real Egap) :=
      (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))
    _ ≤ 0 + ((n : ℝ) ^ (-(3 : ℝ)) + (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β)) := by
      rw [hE01_zero]
      exact add_le_add le_rfl (add_le_add hEspec hEgap)
    _ = (n : ℝ) ^ (-(3 : ℝ)) + (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) := zero_add _

/-- **Combined high-probability bound (`ppmGoodEvent_prob_ge`)**: under `IsSymmetricSBM` with
`p = α log n / n`, `q = β log n / n`, `0 < β`, and `√K < √α - √β`, `ppmGoodEvent` holds with
probability at least `1 - n⁻³ - K n^{-ppmC₂ K α β}`. -/
theorem ppmGoodEvent_prob_ge {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n) :
    1 - (n : ℝ) ^ (-(3 : ℝ)) - (K : ℝ) * (n : ℝ) ^ (-ppmC₂ K α β) ≤
      P.real {ω | ppmGoodEvent p q α β Hstar (A ω)} := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hA_meas : Measurable A := Matrix.measurable_iff.mpr h.measurable_entry
  have hmeas_symm : MeasurableSet {ω | (A ω).IsSymm} := by
    have heq : {ω | (A ω).IsSymm} = Set.univ := Set.eq_univ_of_forall h.isSymm
    rw [heq]
    exact MeasurableSet.univ
  have hmeas_01 : MeasurableSet {ω | ∀ i j : Fin n, A ω i j = 0 ∨ A ω i j = 1} := by
    have heq : {ω | ∀ i j : Fin n, A ω i j = 0 ∨ A ω i j = 1} =
        ⋂ (i : Fin n) (j : Fin n), ({ω | A ω i j = 0} ∪ {ω | A ω i j = 1}) := by
      ext ω
      simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    exact (measurableSet_eq_fun (h.measurable_entry i j) measurable_const).union
      (measurableSet_eq_fun (h.measurable_entry i j) measurable_const)
  have hmeas_spec : MeasurableSet
      {ω | Matrix.spectralNorm (A ω - expectedSbmMatrix p q Hstar) ≤
        ppmC₁ α * Real.sqrt (Real.log n)} :=
    measurableSet_le
      ((continuous_spectralNorm_sub_const (expectedSbmMatrix p q Hstar)).measurable.comp hA_meas)
      measurable_const
  have hmeas_entry : ∀ i k, Measurable fun ω ↦ (A ω * Hstar) i k := fun i k ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (h.measurable_entry i j).mul measurable_const
  have hmeas_gap : MeasurableSet
      {ω | ∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k,
        ppmGamma K α β * Real.log n ≤ (A ω * Hstar) i k - (A ω * Hstar) i l} := by
    have heq : {ω | ∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k,
        ppmGamma K α β * Real.log n ≤ (A ω * Hstar) i k - (A ω * Hstar) i l} =
        ⋂ (k : Fin K) (l : {l : Fin K // k ≠ l})
          (i : {i : Fin n // i ∈ clusterPartition Hstar k}),
          {ω | ppmGamma K α β * Real.log n ≤ (A ω * Hstar) i.1 k - (A ω * Hstar) i.1 l.1} := by
      ext ω
      simp
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦
      MeasurableSet.iInter fun i ↦ ?_
    exact measurableSet_le measurable_const ((hmeas_entry i.1 k).sub (hmeas_entry i.1 l.1))
  have hgood_meas : MeasurableSet {ω | ppmGoodEvent p q α β Hstar (A ω)} := by
    have heq : {ω | ppmGoodEvent p q α β Hstar (A ω)} =
        {ω | (A ω).IsSymm} ∩
          {ω | ∀ i j : Fin n, A ω i j = 0 ∨ A ω i j = 1} ∩
          {ω | Matrix.spectralNorm (A ω - expectedSbmMatrix p q Hstar) ≤
            ppmC₁ α * Real.sqrt (Real.log n)} ∩
          {ω | ∀ k l : Fin K, k ≠ l → ∀ i ∈ clusterPartition Hstar k,
            ppmGamma K α β * Real.log n ≤ (A ω * Hstar) i k - (A ω * Hstar) i l} := by
      ext ω
      simp [ppmGoodEvent_iff, and_assoc]
    rw [heq]
    exact ((hmeas_symm.inter hmeas_01).inter hmeas_spec).inter hmeas_gap
  have hcompl : {ω | ppmGoodEvent p q α β Hstar (A ω)}ᶜ =
      {ω | ¬ ppmGoodEvent p q α β Hstar (A ω)} := by
    ext ω
    simp
  have hfail := ppmGoodEvent_fail_le h hβ hthr hp_eq hq_eq
  rw [← hcompl, measureReal_compl hgood_meas, probReal_univ] at hfail
  linarith

end GoodEvent

end Papers.arxiv_2106_05644

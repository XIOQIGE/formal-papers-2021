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
public import Papers.arxiv_2106_05644.Projection
public import PaperLib.Probability.Concentration.Bennett
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Moments.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Matrix-Multiplication Concentration and Projected-Power Time-Complexity Solver

This module formalizes the sparse adjacency-list representation, Bernstein column-degree and
total-nonzeros concentration, and constructive sparse projected-power solver underlying
`\label{coro:time}` (`PPM.tex`, lines 382–386 and 1162–1184) of
`arXiv:2106.05644v1` (Wang–Liu–Zhou–So) under standard Lean axioms:

- **Nonzero entry counts (`colNnzCard`, `matrixNnzCard`)**: column-wise and total nonzero entry
  cardinalities of an `n × n` real matrix, together with `matrixNnzCard_eq_sum_colNnzCard`.
- **Bernstein column-degree and total-`nnz` concentration (`colNnzCard_tail_le`,
  `matrixNnzCard_tail_le`, `matrixNnzCard_prob_ge`, `one_sub_avgDeg_lt_zero`)**: applies
  Bennett's inequality (and its zero-variance companion) from
  `PaperLib.Probability.Concentration.Bennett` together with the Bennett–Bernstein rate
  domination to bound column degrees and total `nnz(A)` in the logarithmic symmetric SBM regime
  `p = α log n / n`, `q = β log n / n`.
- **Adjacency-list sparse matrix product (`adjOfMatrix`, `sparseMulAdjWithCost`)**: builds a
  row-indexed adjacency list with total length `matrixNnzCard A` and performs row-wise
  accumulation `sparseMulAdjWithCost adj H` in `n + K * ∑ i, (adj i).length` arithmetic
  operations (yielding `n + K * matrixNnzCard A` with no `n^2` term), matching `A * H` when `A`
  is `{0, 1}`-valued.
- **Constructive PPM solver (`runPpmSolver`, `runPpmSolver_spec`)**: executes the initialization
  projection `solvePpmProjection hK H₀` followed by `N` sparse multiplication–projection
  iterations, certifying exact agreement with an `IsPpmTrajectory A H₀ traj` at iterate `N + 1`
  and total step count at most
  `(N + 1) * (32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) + n + K * matrixNnzCard A)`.

## Main declarations

- `Papers.arxiv_2106_05644.colNnzCard`, `Papers.arxiv_2106_05644.matrixNnzCard`,
  `Papers.arxiv_2106_05644.matrixNnzCard_eq_sum_colNnzCard`
- `Papers.arxiv_2106_05644.colNnzCard_tail_le`,
  `Papers.arxiv_2106_05644.matrixNnzCard_tail_le`,
  `Papers.arxiv_2106_05644.matrixNnzCard_prob_ge`,
  `Papers.arxiv_2106_05644.one_sub_avgDeg_lt_zero`
- `Papers.arxiv_2106_05644.adjOfMatrix`, `Papers.arxiv_2106_05644.sum_length_adjOfMatrix`
- `Papers.arxiv_2106_05644.sparseMulAdjWithCost`,
  `Papers.arxiv_2106_05644.sparseMulAdjWithCost_eq_mul`,
  `Papers.arxiv_2106_05644.sparseMulAdjWithCost_cost_le`
- `Papers.arxiv_2106_05644.runPpmSolver`, `Papers.arxiv_2106_05644.runPpmSolver_spec`

## Source correspondence

- `PPM.tex`, and Appendix A.2 (`\label{eq1:pf-coro-time}`, lines 1162–1184).

## Formalization Notes

None in the complexity analysis or sparse-solver results formalized in this module.
-/

public section

namespace Papers.arxiv_2106_05644

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators

/-! ### Column and Total Nonzero Entry Counts -/

section NonzeroCounts

/-- Number of nonzero entries in column `j` of a real matrix `A`. -/
noncomputable def colNnzCard {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0).card

/-- Definitional unfolding of `colNnzCard`. -/
theorem colNnzCard_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    colNnzCard A j = (Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0).card := by
  rfl

/-- Total number of nonzero entries in a real square matrix `A`. -/
noncomputable def matrixNnzCard {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ 0).card

/-- Definitional unfolding of `matrixNnzCard`. -/
theorem matrixNnzCard_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixNnzCard A = (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ 0).card := by
  rfl

/-- Total nonzero entry count equals the sum of column nonzero counts. -/
theorem matrixNnzCard_eq_sum_colNnzCard {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixNnzCard A = ∑ j : Fin n, colNnzCard A j := by
  rw [matrixNnzCard_def, Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colNnzCard_def, Finset.card_filter]

end NonzeroCounts

/-! ### Bernstein Column-Degree and Total-Nonzeros Concentration -/

section SparseConcentration

private theorem colNnzCard_cast_eq_sum_of_zero_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {j : Fin n} (h01 : ∀ i : Fin n, A i j = 0 ∨ A i j = 1) :
    (colNnzCard A j : ℝ) = ∑ i : Fin n, A i j := by
  rw [colNnzCard_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases h01 i with hi | hi
  · simp [hi]
  · simp [hi]

private theorem col_iIndepFun_of_isSymmetricSBM {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q : ℝ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (h : IsSymmetricSBM P p q Hstar A) (j : Fin n) :
    iIndepFun (fun i ω ↦ A ω i j) P := by
  let e : Fin n → {u : Fin n × Fin n // u.1 ≤ u.2} := fun i ↦
    if hij : i ≤ j then ⟨(i, j), hij⟩ else ⟨(j, i), le_of_not_ge hij⟩
  have he : Function.Injective e := by
    intro i₁ i₂ heq
    dsimp [e] at heq
    by_cases h1 : i₁ ≤ j <;> by_cases h2 : i₂ ≤ j
    · simp only [h1, h2, dite_true] at heq
      exact congrArg (fun u ↦ u.1.1) heq
    · simp only [h1, h2, dite_true, dite_false] at heq
      have hj : j = i₂ := congrArg (fun u ↦ u.1.2) heq
      exact False.elim (h2 (le_of_eq hj.symm))
    · simp only [h1, h2, dite_true, dite_false] at heq
      have hj : i₁ = j := congrArg (fun u ↦ u.1.2) heq
      exact False.elim (h1 (le_of_eq hj))
    · simp only [h1, h2, dite_false] at heq
      exact congrArg (fun u ↦ u.1.2) heq
  refine (h.iIndepFun_upper.precomp he).congr fun i ↦ Filter.EventuallyEq.of_eq ?_
  ext ω
  dsimp [Function.comp_def, e]
  split_ifs with hij
  · rfl
  · exact h.apply_symm ω i j

private theorem expectedSbmMatrix_col_sum {n K : ℕ} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} (hH : Hstar ∈ balancedClusteringMatrices n K)
    (hn : 2 ≤ n) (hK : 2 ≤ K) (hp_eq : p = α * Real.log n / n)
    (hq_eq : q = β * Real.log n / n) (j : Fin n) :
    ∑ i : Fin n, expectedSbmMatrix p q Hstar i j =
      ((α + (K - 1) * β) / K) * Real.log n := by
  obtain ⟨I, hdisj, hunion, hcard, hIk⟩ := mem_balancedClusteringMatrices_iff.mp hH
  obtain ⟨k₀, _, hj⟩ := Finset.mem_biUnion.mp (hunion ▸ Finset.mem_univ j)
  have hcol_entry : ∀ i : Fin n,
      expectedSbmMatrix p q Hstar i j = if i ∈ I k₀ then p else q := fun i ↦ by
    rw [expectedSbmMatrix_apply_eq_ite p q hH i j]
    by_cases hi : i ∈ I k₀
    · have hdot : (Hstar * Hstarᵀ) i j = 1 := by
        rw [Matrix.mul_apply]
        refine (Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_)
          (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))).trans ?_
        · have hnot : i ∉ I k := fun hik ↦
            (Finset.disjoint_left.mp (hdisj k₀ k hk.symm)) hi hik
          rw [Matrix.transpose_apply, hIk i k, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
            zero_mul]
        · rw [Matrix.transpose_apply, hIk i k₀, hIk j k₀, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
            ite_eq_left_iff.mpr fun h ↦ absurd hj h, mul_one]
      simp [hi, hdot]
    · have hdot : (Hstar * Hstarᵀ) i j = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k = k₀
        · subst hk
          rw [Matrix.transpose_apply, hIk i k, ite_eq_right_iff.mpr fun h ↦ absurd h hi,
            zero_mul]
        · have hnot : j ∉ I k := fun hjk ↦
            (Finset.disjoint_left.mp (hdisj k₀ k (Ne.symm hk))) hj hjk
          rw [Matrix.transpose_apply, hIk j k, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
            mul_zero]
      simp [hi, hdot]
  have hcompl_card : (Finset.univ \ I k₀).card = (K - 1) * (n / K) := by
    have hdvd : K ∣ n := dvd_of_mem_balancedClusteringMatrices hH
    have hsub : I k₀ ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hcard k₀]
    have hmul : K * (n / K) = n := Nat.mul_div_cancel' hdvd
    calc
      n - n / K = K * (n / K) - 1 * (n / K) := by rw [hmul, one_mul]
      _ = (K - 1) * (n / K) := (Nat.sub_mul K 1 (n / K)).symm
  have hsum_ite : ∑ i : Fin n, (if i ∈ I k₀ then p else q) =
      ((n / K : ℕ) : ℝ) * p + (((K - 1) * (n / K) : ℕ) : ℝ) * q := by
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ i ∉ I k₀) = Finset.univ \ I k₀ := by
      ext i
      simp [Finset.mem_sdiff]
    rw [hfilt, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      hcard k₀, hcompl_card]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hm_eq : ((n / K : ℕ) : ℝ) * (K : ℝ) = (n : ℝ) :=
    div_mul_cast_eq_of_mem_balancedClusteringMatrices hH
  have hm_div : ((n / K : ℕ) : ℝ) / (n : ℝ) = 1 / (K : ℝ) := by
    field_simp [hn_pos.ne', hK_pos.ne']
    linarith
  have hK1_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  simp_rw [hcol_entry]
  rw [hsum_ite, hp_eq, hq_eq, Nat.cast_mul, hK1_cast]
  calc
    ((n / K : ℕ) : ℝ) * (α * Real.log n / n) +
        ((K : ℝ) - 1) * ((n / K : ℕ) : ℝ) * (β * Real.log n / n)
        = (α * (((n / K : ℕ) : ℝ) / (n : ℝ)) +
            ((K : ℝ) - 1) * β * (((n / K : ℕ) : ℝ) / (n : ℝ))) * Real.log n := by ring
    _ = ((α + ((K : ℝ) - 1) * β) / (K : ℝ)) * Real.log n := by
        rw [hm_div]
        ring

private theorem expectedSbmMatrix_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q : ℝ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (h : IsSymmetricSBM P p q Hstar A) (i j : Fin n) :
    expectedSbmMatrix p q Hstar i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [expectedSbmMatrix_apply_eq_ite p q h.Hstar_mem i j]
  split_ifs
  · exact h.p_mem_Icc
  · exact h.q_mem_Icc

private theorem integral_sub_expected_sq_le {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q : ℝ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (h : IsSymmetricSBM P p q Hstar A) (i j : Fin n) :
    ∫ ω, (A ω i j - expectedSbmMatrix p q Hstar i j) ^ 2 ∂P ≤
      expectedSbmMatrix p q Hstar i j := by
  have heq := expectedSbmMatrix_apply_eq_ite p q h.Hstar_mem i j
  have hl := h.hasLaw_entry i j
  have hber_sq : ∀ (r : unitInterval) (Y : Ω → ℝ),
      HasLaw Y Ber((1 : ℝ), 0, r) P →
      ∫ ω, (Y ω - (r : ℝ)) ^ 2 ∂P = (r : ℝ) * (1 - (r : ℝ)) := fun r Y hY ↦ by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x - (r : ℝ)) ^ 2) Ber((1 : ℝ), 0, r) := by
      fun_prop
    have hcomp := hY.integral_comp hmeas
    change ∫ ω, (Y ω - (r : ℝ)) ^ 2 ∂P = _ at hcomp
    rw [hcomp, integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    ring
  by_cases h1 : (Hstar * Hstarᵀ) i j = 1
  · simp only [h1, ↓reduceIte] at heq hl
    rw [heq, hber_sq ⟨p, h.p_mem_Icc⟩ _ hl]
    nlinarith [h.p_mem_Icc.1, h.p_mem_Icc.2]
  · simp only [h1, ↓reduceIte] at heq hl
    rw [heq, hber_sq ⟨q, h.q_mem_Icc⟩ _ hl]
    nlinarith [h.q_mem_Icc.1, h.q_mem_Icc.2]

/-- **Column-degree upper-tail concentration (`\label{coro:time}`, Appendix A.2)**: for each fixed
column `j : Fin n` of a logarithmic-degree symmetric SBM (`p = α log n / n`, `q = β log n / n`,
`0 < α`, `0 < β`), `colNnzCard (A ω) j` is at least `3 * ((α + (K - 1) * β) / K * log n)` with
probability at most `2 * n ^ (-((α + (K - 1) * β) / K))`. -/
theorem colNnzCard_tail_le {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hα : 0 < α) (hβ : 0 < β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n) (j : Fin n) :
    P.real {ω | 3 * ((α + (K - 1) * β) / K * Real.log n) ≤ (colNnzCard (A ω) j : ℝ)} ≤
      2 * (n : ℝ) ^ (-((α + (K - 1) * β) / K)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hn : 2 ≤ n := h.two_le_n
  have hK : 2 ≤ K := h.two_le_K
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hK1_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    linarith
  set μ : ℝ := ((α + (K - 1) * β) / K) * Real.log n
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    positivity
  have hsum_exp : ∑ i : Fin n, expectedSbmMatrix p q Hstar i j = μ :=
    expectedSbmMatrix_col_sum h.Hstar_mem hn hK hp_eq hq_eq j
  let X : Fin n → Ω → ℝ := fun i ω ↦ A ω i j - expectedSbmMatrix p q Hstar i j
  have hindepX : iIndepFun X P := by
    let g : Fin n → ℝ → ℝ := fun i x ↦ x - expectedSbmMatrix p q Hstar i j
    have hg : ∀ i, Measurable (g i) := fun _ ↦ measurable_id.sub measurable_const
    exact ((col_iIndepFun_of_isSymmetricSBM h j).comp g hg).congr fun _ ↦
      Filter.EventuallyEq.of_eq rfl
  have hX_meas : ∀ i : Fin n, Measurable (X i) := fun i ↦
    (h.measurable_entry i j).sub measurable_const
  have hX_ae_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X i) P :=
    fun i _ ↦ (hX_meas i).aemeasurable
  have hX_bound : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, |X i ω| ≤ 1 := by
    intro i _
    have hc := expectedSbmMatrix_mem_Icc h i j
    filter_upwards [h.ae_mem_Icc i j] with ω hω
    dsimp [X]
    exact abs_le.mpr ⟨by linarith [hω.1, hc.2], by linarith [hω.2, hc.1]⟩
  have hX_L2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (X i) 2 P := fun i hi ↦
    MemLp.of_bound (hX_meas i).aestronglyMeasurable 1 (by simpa using hX_bound i hi)
  have hX_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), P[X i] = 0 := by
    intro i hi
    have hA_int : Integrable (fun ω ↦ A ω i j) P := by
      have hA_L2 : MemLp (fun ω ↦ A ω i j) 2 P :=
        MemLp.of_bound (h.measurable_entry i j).aestronglyMeasurable 1 (by
          filter_upwards [h.ae_mem_Icc i j] with ω hω
          simpa [Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩)
      exact hA_L2.integrable one_le_two
    have hc_int : Integrable (fun _ : Ω ↦ expectedSbmMatrix p q Hstar i j) P :=
      integrable_const _
    dsimp [X]
    rw [integral_sub hA_int hc_int, h.integral_entry_eq_expectedSbmMatrix i j, integral_const,
      probReal_univ, one_smul, sub_self]
  let E_good01 : Set Ω := {ω | ∀ i : Fin n, A ω i j = 0 ∨ A ω i j = 1}
  have hE01_ae : ∀ᵐ ω ∂P, ω ∈ E_good01 := by
    have hae : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ ω ∂P, A ω i j = 0 ∨ A ω i j = 1 :=
      fun i _ ↦ h.ae_zero_or_one i j
    filter_upwards [(Filter.eventually_all_finset _).mpr hae] with ω hω i
    exact hω i (Finset.mem_univ i)
  have hN01_zero : P.real E_good01ᶜ = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.1 hE01_ae
  have hsub_sum : {ω | 3 * ((α + (K - 1) * β) / K * Real.log n) ≤ (colNnzCard (A ω) j : ℝ)} ⊆
      {ω | 2 * μ ≤ ∑ i : Fin n, X i ω} ∪ E_good01ᶜ := by
    intro ω hω
    by_cases h01 : ω ∈ E_good01
    · left
      have hcol_eq : (colNnzCard (A ω) j : ℝ) = ∑ i : Fin n, A ω i j :=
        colNnzCard_cast_eq_sum_of_zero_one h01
      have hsum_X : ∑ i : Fin n, X i ω = (colNnzCard (A ω) j : ℝ) - μ := by
        simp only [X, Finset.sum_sub_distrib, hcol_eq, hsum_exp]
      change 2 * μ ≤ ∑ i : Fin n, X i ω
      rw [hsum_X]
      change 3 * ((α + (K - 1) * β) / K * Real.log n) ≤ (colNnzCard (A ω) j : ℝ) at hω
      have h3μ : 3 * μ = 3 * ((α + (K - 1) * β) / K * Real.log n) := rfl
      linarith
    · exact Or.inr h01
  have hprob_le :
      P.real {ω | 3 * ((α + (K - 1) * β) / K * Real.log n) ≤ (colNnzCard (A ω) j : ℝ)} ≤
        P.real {ω | 2 * μ ≤ ∑ i : Fin n, X i ω} := by
    calc
      P.real {ω | 3 * ((α + (K - 1) * β) / K * Real.log n) ≤ (colNnzCard (A ω) j : ℝ)}
          ≤ P.real ({ω | 2 * μ ≤ ∑ i : Fin n, X i ω} ∪ E_good01ᶜ) :=
        measureReal_mono hsub_sum
      _ ≤ P.real {ω | 2 * μ ≤ ∑ i : Fin n, X i ω} + P.real E_good01ᶜ :=
        measureReal_union_le _ _
      _ = P.real {ω | 2 * μ ≤ ∑ i : Fin n, X i ω} := by rw [hN01_zero, add_zero]
  set v : ℝ := ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_le : v ≤ μ := by
    calc
      v ≤ ∑ i : Fin n, expectedSbmMatrix p q Hstar i j :=
        Finset.sum_le_sum fun i _ ↦ integral_sub_expected_sq_le h i j
      _ = μ := hsum_exp
  have htail_sum : P.real {ω | 2 * μ ≤ ∑ i : Fin n, X i ω} ≤
      2 * (n : ℝ) ^ (-((α + (K - 1) * β) / K)) := by
    rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
    · have hzero := hindepX.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        hX_L2 hv0.symm (by linarith : 0 < 2 * μ)
      rw [hzero]
      positivity
    · have hsub_abs : {ω | 2 * μ ≤ ∑ i : Fin n, X i ω} ⊆ {ω | 2 * μ ≤ |∑ i : Fin n, X i ω|} := by
        intro ω hω
        rw [Set.mem_ofPred_eq] at hω ⊢
        exact hω.trans (le_abs_self _)
      have hben := hindepX.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
        hX_ae_meas hX_mean hX_bound one_pos hv_pos (by linarith : 0 ≤ 2 * μ)
      have hbern := ProbabilityTheory.exp_neg_bennettRate_le_exp_neg_bernstein
        one_pos hv_pos (by linarith : 0 ≤ 2 * μ)
      have hden_pos : 0 < 2 * (v + 1 * (2 * μ) / 3) := by positivity
      have hexp_le : -(2 * μ) ^ 2 / (2 * (v + 1 * (2 * μ) / 3)) ≤ -μ := by
        have hpos : μ ≤ (2 * μ) ^ 2 / (2 * (v + 1 * (2 * μ) / 3)) := by
          rw [le_div_iff₀ hden_pos]
          nlinarith
        rw [neg_div]
        exact neg_le_neg hpos
      have hexp_eq : Real.exp (-μ) = (n : ℝ) ^ (-((α + (K - 1) * β) / K)) := by
        rw [Real.rpow_def_of_pos hn_pos]
        congr 1
        dsimp [μ]
        ring
      calc
        P.real {ω | 2 * μ ≤ ∑ i : Fin n, X i ω}
            ≤ P.real {ω | 2 * μ ≤ |∑ i : Fin n, X i ω|} := measureReal_mono hsub_abs
        _ ≤ 2 * Real.exp (-(v / 1 ^ 2) * bennettRate (1 * (2 * μ) / v)) := hben
        _ ≤ 2 * Real.exp (-(2 * μ) ^ 2 / (2 * (v + 1 * (2 * μ) / 3))) := by gcongr
        _ ≤ 2 * Real.exp (-μ) := by gcongr
        _ = 2 * (n : ℝ) ^ (-((α + (K - 1) * β) / K)) := by rw [hexp_eq]
  exact hprob_le.trans htail_sum

/-- **Total nonzero entries upper-tail bound (`\label{coro:time}`, Appendix A.2)**: by a union
bound over all `n` columns, `matrixNnzCard (A ω)` exceeds
`((3 * α + 3 * (K - 1) * β) / K) * n * log n` with probability at most
`2 * n ^ (1 - (α + (K - 1) * β) / K)`. -/
theorem matrixNnzCard_tail_le {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hα : 0 < α) (hβ : 0 < β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n) :
    P.real {ω | ((3 * α + 3 * (K - 1) * β) / K) * n * Real.log n ≤
        (matrixNnzCard (A ω) : ℝ)} ≤
      2 * (n : ℝ) ^ (1 - (α + (K - 1) * β) / K) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hn : 2 ≤ n := h.two_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let threshCol : ℝ := 3 * ((α + (K - 1) * β) / K * Real.log n)
  let threshTot : ℝ := ((3 * α + 3 * (K - 1) * β) / K) * n * Real.log n
  have hsub : {ω | threshTot ≤ (matrixNnzCard (A ω) : ℝ)} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin n)), {ω | threshCol ≤ (colNnzCard (A ω) j : ℝ)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt : ∑ j : Fin n, (colNnzCard (A ω) j : ℝ) < ∑ _j : Fin n, threshCol :=
      Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hnot j trivial
    have htot_eq : (matrixNnzCard (A ω) : ℝ) = ∑ j : Fin n, (colNnzCard (A ω) j : ℝ) := by
      rw [matrixNnzCard_eq_sum_colNnzCard, Nat.cast_sum]
    have hrhs_eq : ∑ _j : Fin n, threshCol = threshTot := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, threshCol, threshTot]
      ring
    change threshTot ≤ (matrixNnzCard (A ω) : ℝ) at hω
    linarith
  have hrpow : (n : ℝ) * (2 * (n : ℝ) ^ (-((α + (K - 1) * β) / K))) =
      2 * (n : ℝ) ^ (1 - (α + (K - 1) * β) / K) := by
    calc
      (n : ℝ) * (2 * (n : ℝ) ^ (-((α + (K - 1) * β) / K)))
          = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((α + (K - 1) * β) / K))) := by
        rw [Real.rpow_one]
        ring
      _ = 2 * (n : ℝ) ^ (1 - (α + (K - 1) * β) / K) := by
        rw [← Real.rpow_add hn_pos]
        rfl
  calc
    P.real {ω | threshTot ≤ (matrixNnzCard (A ω) : ℝ)}
        ≤ P.real (⋃ j ∈ (Finset.univ : Finset (Fin n)),
            {ω | threshCol ≤ (colNnzCard (A ω) j : ℝ)}) :=
          measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)),
          P.real {ω | threshCol ≤ (colNnzCard (A ω) j : ℝ)} :=
      measureReal_biUnion_finset_le Finset.univ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin n)),
          2 * (n : ℝ) ^ (-((α + (K - 1) * β) / K)) :=
      Finset.sum_le_sum fun j _ ↦ colNnzCard_tail_le h hα hβ hp_eq hq_eq j
    _ = 2 * (n : ℝ) ^ (1 - (α + (K - 1) * β) / K) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact hrpow

/-- **High-probability sparsity bound (`\label{coro:time}`, Appendix A.2)**: in the logarithmic
symmetric SBM, `matrixNnzCard (A ω) < ((3 * α + 3 * (K - 1) * β) / K) * n * log n` holds with
probability at least `1 - 2 * n ^ (1 - (α + (K - 1) * β) / K)`. -/
theorem matrixNnzCard_prob_ge {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q α β : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (hα : 0 < α) (hβ : 0 < β)
    (hp_eq : p = α * Real.log n / n) (hq_eq : q = β * Real.log n / n) :
    1 - 2 * (n : ℝ) ^ (1 - (α + (K - 1) * β) / K) ≤
      P.real {ω | (matrixNnzCard (A ω) : ℝ) <
        ((3 * α + 3 * (K - 1) * β) / K) * n * Real.log n} := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let threshTot : ℝ := ((3 * α + 3 * (K - 1) * β) / K) * n * Real.log n
  have hmeas_nnz : Measurable fun ω ↦ (matrixNnzCard (A ω) : ℝ) := by
    have heq : (fun ω ↦ (matrixNnzCard (A ω) : ℝ)) =
        fun ω ↦ ∑ u : Fin n × Fin n, if A ω u.1 u.2 ≠ 0 then (1 : ℝ) else 0 := by
      ext ω
      rw [matrixNnzCard_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      split_ifs <;> simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun u _ ↦ ?_
    have hne : MeasurableSet {ω | A ω u.1 u.2 ≠ 0} :=
      (measurableSet_eq_fun (h.measurable_entry u.1 u.2) measurable_const).compl
    exact Measurable.ite hne measurable_const measurable_const
  have hmeas_tail : MeasurableSet {ω | threshTot ≤ (matrixNnzCard (A ω) : ℝ)} :=
    measurableSet_le measurable_const hmeas_nnz
  have hcompl : {ω | threshTot ≤ (matrixNnzCard (A ω) : ℝ)}ᶜ =
      {ω | (matrixNnzCard (A ω) : ℝ) < threshTot} := by
    ext ω
    simp
  have htail := matrixNnzCard_tail_le h hα hβ hp_eq hq_eq
  change P.real {ω | threshTot ≤ (matrixNnzCard (A ω) : ℝ)} ≤ _ at htail
  have hcompl_prob : P.real {ω | (matrixNnzCard (A ω) : ℝ) < threshTot} =
      1 - P.real {ω | threshTot ≤ (matrixNnzCard (A ω) : ℝ)} := by
    rw [← hcompl, measureReal_compl hmeas_tail, probReal_univ]
  change 1 - 2 * (n : ℝ) ^ (1 - (α + (K - 1) * β) / K) ≤
    P.real {ω | (matrixNnzCard (A ω) : ℝ) < threshTot}
  rw [hcompl_prob]
  linarith

/-- **Negative sparsity tail exponent (`\label{coro:time}`, Appendix A.2)**: whenever `2 ≤ K`,
`0 < β`, and `√K < √α - √β`, the exponent `1 - (α + (K - 1) * β) / K` is strictly negative. -/
theorem one_sub_avgDeg_lt_zero {K : ℕ} {α β : ℝ} (hK : 2 ≤ K) (hβ : 0 < β)
    (hthr : Real.sqrt K < Real.sqrt α - Real.sqrt β) :
    1 - (α + (K - 1) * β) / K < 0 := by
  have hK_pos : 0 < K := by omega
  have hKR_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKR_pos
  have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hlt_sqrt : Real.sqrt K + Real.sqrt β < Real.sqrt α := by linarith
  have hsqrtα_pos : 0 < Real.sqrt α := by linarith
  have hα_pos : 0 < α := by
    by_contra hle
    push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hsqrtα_pos
    exact hsqrtα_pos.false
  have hsq : (Real.sqrt K + Real.sqrt β) ^ 2 < (Real.sqrt α) ^ 2 :=
    pow_lt_pow_left₀ hlt_sqrt (by positivity) two_ne_zero
  rw [Real.sq_sqrt hα_pos.le] at hsq
  have hsq_lhs : (Real.sqrt K + Real.sqrt β) ^ 2 =
      (K : ℝ) + 2 * (Real.sqrt K * Real.sqrt β) + β := by
    calc
      (Real.sqrt K + Real.sqrt β) ^ 2 =
          (Real.sqrt K) ^ 2 + 2 * (Real.sqrt K * Real.sqrt β) + (Real.sqrt β) ^ 2 := by ring
      _ = (K : ℝ) + 2 * (Real.sqrt K * Real.sqrt β) + β := by
        rw [Real.sq_sqrt hKR_pos.le, Real.sq_sqrt hβ.le]
  rw [hsq_lhs] at hsq
  have hK_lt_α : (K : ℝ) < α := by
    have hterm : 0 < 2 * (Real.sqrt K * Real.sqrt β) := by positivity
    linarith
  have hK1_nn : (0 : ℝ) ≤ ((K : ℝ) - 1) * β := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    exact mul_nonneg (sub_nonneg.mpr hK1) hβ.le
  have hnum : (K : ℝ) < α + ((K : ℝ) - 1) * β := by linarith
  have hdiv : 1 < (α + ((K : ℝ) - 1) * β) / (K : ℝ) :=
    (one_lt_div hKR_pos).mpr hnum
  linarith

end SparseConcentration

/-! ### Constructive Adjacency-List Sparse Multiplication and PPM Solver -/

section SparseSolverSection

/-- Row-wise adjacency list of nonzero column indices of a real matrix `A`. -/
noncomputable def adjOfMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → List (Fin n) :=
  fun i ↦ (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).toList

/-- Definitional unfolding of `adjOfMatrix`. -/
theorem adjOfMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    adjOfMatrix A = fun i ↦ (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).toList := by
  rfl

/-- Membership characterization for `adjOfMatrix`. -/
@[simp, grind =]
theorem mem_adjOfMatrix_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n} :
    j ∈ adjOfMatrix A i ↔ A i j ≠ 0 := by
  simp [adjOfMatrix_def]

/-- Membership characterization for `adjOfMatrix` on a `{0, 1}`-valued matrix. -/
theorem mem_adjOfMatrix_iff_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) {i j : Fin n} :
    j ∈ adjOfMatrix A i ↔ A i j = 1 := by
  rw [mem_adjOfMatrix_iff]
  rcases hA i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every adjacency list produced by `adjOfMatrix` is duplicate-free. -/
@[simp]
theorem nodup_adjOfMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (adjOfMatrix A i).Nodup := by
  rw [adjOfMatrix_def]
  exact Finset.nodup_toList _

/-- Length of row `i`'s adjacency list equals the number of nonzero entries in row `i`. -/
theorem length_adjOfMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (adjOfMatrix A i).length = (Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card := by
  rw [adjOfMatrix_def]
  exact Finset.length_toList _

/-- The sum of adjacency-list lengths across all rows equals `matrixNnzCard A`. -/
theorem sum_length_adjOfMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i : Fin n, (adjOfMatrix A i).length = matrixNnzCard A := by
  simp_rw [length_adjOfMatrix, Finset.card_filter]
  rw [matrixNnzCard_def, Finset.card_filter, Fintype.sum_prod_type]

/-- Row-wise sparse matrix multiplication `A * H` using adjacency lists
`adj : Fin n → List (Fin n)`, accumulating row `i` over `j ∈ adj i` while charging `1` step per
row plus `K` steps per list entry `(i, j)` (total cost `n + K * ∑ i, (adj i).length`). -/
def sparseMulAdjWithCost {n K : ℕ} (adj : Fin n → List (Fin n))
    (H : Matrix (Fin n) (Fin K) ℝ) : Matrix (Fin n) (Fin K) ℝ × ℕ :=
  (Matrix.of fun i k ↦
      ((adj i).foldl (fun (st : (Fin K → ℝ) × ℕ) (j : Fin n) ↦
        (fun r ↦ st.1 r + H j r, st.2 + K)) (fun _ ↦ 0, 1)).1 k,
    ∑ i : Fin n,
      ((adj i).foldl (fun (st : (Fin K → ℝ) × ℕ) (j : Fin n) ↦
        (fun r ↦ st.1 r + H j r, st.2 + K)) (fun _ ↦ 0, 1)).2)

/-- Definitional unfolding of `sparseMulAdjWithCost`. -/
theorem sparseMulAdjWithCost_def {n K : ℕ} (adj : Fin n → List (Fin n))
    (H : Matrix (Fin n) (Fin K) ℝ) :
    sparseMulAdjWithCost adj H =
      (Matrix.of fun i k ↦
          ((adj i).foldl (fun (st : (Fin K → ℝ) × ℕ) (j : Fin n) ↦
            (fun r ↦ st.1 r + H j r, st.2 + K)) (fun _ ↦ 0, 1)).1 k,
        ∑ i : Fin n,
          ((adj i).foldl (fun (st : (Fin K → ℝ) × ℕ) (j : Fin n) ↦
            (fun r ↦ st.1 r + H j r, st.2 + K)) (fun _ ↦ 0, 1)).2) := by
  rfl

private theorem foldl_rowAccum_spec {n K : ℕ} (H : Matrix (Fin n) (Fin K) ℝ)
    (js : List (Fin n)) (acc : Fin K → ℝ) (c : ℕ) :
    let res := js.foldl (fun (st : (Fin K → ℝ) × ℕ) (j : Fin n) ↦
      (fun r ↦ st.1 r + H j r, st.2 + K)) (acc, c)
    (∀ k, res.1 k = acc k + (js.map fun j ↦ H j k).sum) ∧ res.2 = c + K * js.length := by
  induction js generalizing acc c with
  | nil => simp
  | cons j js ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun r ↦ acc r + H j r) (c + K)
    refine ⟨fun k ↦ ?_, ?_⟩
    · simpa [List.foldl_cons, add_assoc] using ih1 k
    · simp only [List.foldl_cons, List.length_cons] at ih2 ⊢
      rw [ih2]
      ring

/-- Exact step count of `sparseMulAdjWithCost` for arbitrary adjacency lists `adj`. -/
theorem sparseMulAdjWithCost_cost_eq {n K : ℕ} (adj : Fin n → List (Fin n))
    (H : Matrix (Fin n) (Fin K) ℝ) :
    (sparseMulAdjWithCost adj H).2 = n + K * ∑ i : Fin n, (adj i).length := by
  rw [sparseMulAdjWithCost_def]
  have hrow : ∀ i : Fin n,
      ((adj i).foldl (fun (st : (Fin K → ℝ) × ℕ) (j : Fin n) ↦
        (fun r ↦ st.1 r + H j r, st.2 + K)) (fun _ ↦ 0, 1)).2 = 1 + K * (adj i).length :=
    fun i ↦ (foldl_rowAccum_spec H (adj i) (fun _ ↦ 0) 1).2
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    mul_one, ← Finset.mul_sum]

/-- When `A` is `{0, 1}`-valued, `(sparseMulAdjWithCost (adjOfMatrix A) H).1` equals `A * H`. -/
theorem sparseMulAdjWithCost_eq_mul {n K : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) (H : Matrix (Fin n) (Fin K) ℝ) :
    (sparseMulAdjWithCost (adjOfMatrix A) H).1 = A * H := by
  rw [sparseMulAdjWithCost_def]
  ext i k
  simp only [Matrix.of_apply, Matrix.mul_apply]
  have hval := (foldl_rowAccum_spec H (adjOfMatrix A i) (fun _ ↦ 0) 1).1 k
  rw [hval, zero_add, adjOfMatrix_def]
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0
  have hsum_list : (s.toList.map fun j ↦ H j k).sum = ∑ j ∈ s, H j k := by
    change (Multiset.map (fun j ↦ H j k) ↑s.toList).sum = ∑ j ∈ s, H j k
    rw [Finset.coe_toList]
    rfl
  rw [hsum_list, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hA i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Step-count bound for `sparseMulAdjWithCost` on `adjOfMatrix A`. -/
theorem sparseMulAdjWithCost_cost_le {n K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n) (Fin K) ℝ) :
    (sparseMulAdjWithCost (adjOfMatrix A) H).2 ≤ n + K * matrixNnzCard A := by
  rw [sparseMulAdjWithCost_cost_eq, sum_length_adjOfMatrix]

/-- Constructive Projected Power Method solver: computes initial projection
`H₁ = solvePpmProjection hK H₀` at `N = 0`, and runs `N` iterations of
`sparseMulAdjWithCost` followed by `solvePpmProjection hK`, returning `(H_{N+1}, totalCost)`. -/
noncomputable def runPpmSolver {n K : ℕ} (hK : 0 < K) (adj : Fin n → List (Fin n))
    (H₀ : Matrix (Fin n) (Fin K) ℝ) : ℕ → Matrix (Fin n) (Fin K) ℝ × ℕ
  | 0 =>
    let init := solvePpmProjection hK H₀
    (init.1, init.2.2)
  | N + 1 =>
    let prev := runPpmSolver hK adj H₀ N
    let mulRes := sparseMulAdjWithCost adj prev.1
    let projRes := solvePpmProjection hK mulRes.1
    (projRes.1, prev.2 + mulRes.2 + projRes.2.2)

/-- Base-case unfolding of `runPpmSolver` at `N = 0`. -/
theorem runPpmSolver_zero {n K : ℕ} (hK : 0 < K) (adj : Fin n → List (Fin n))
    (H₀ : Matrix (Fin n) (Fin K) ℝ) :
    runPpmSolver hK adj H₀ 0 =
      ((solvePpmProjection hK H₀).1, (solvePpmProjection hK H₀).2.2) := by
  rfl

/-- Step unfolding of `runPpmSolver` at `N + 1`. -/
theorem runPpmSolver_succ {n K : ℕ} (hK : 0 < K) (adj : Fin n → List (Fin n))
    (H₀ : Matrix (Fin n) (Fin K) ℝ) (N : ℕ) :
    runPpmSolver hK adj H₀ (N + 1) =
      let prev := runPpmSolver hK adj H₀ N
      let mulRes := sparseMulAdjWithCost adj prev.1
      let projRes := solvePpmProjection hK mulRes.1
      (projRes.1, prev.2 + mulRes.2 + projRes.2.2) := by
  rfl

/-- Correctness and explicit step-count guarantee for `runPpmSolver`: when `0 < K`, `K ∣ n`, and
`A` is `{0, 1}`-valued,
`(runPpmSolver hK (adjOfMatrix A) H₀ N).1` equals `traj (N + 1)` for a valid
`IsPpmTrajectory A H₀ traj`, with total step count at most
`(N + 1) * (32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) + n + K * matrixNnzCard A)`. -/
theorem runPpmSolver_spec {n K : ℕ} (hK : 0 < K) (hdvd : K ∣ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (H₀ : Matrix (Fin n) (Fin K) ℝ) (N : ℕ) :
    ∃ traj : ℕ → Matrix (Fin n) (Fin K) ℝ,
      IsPpmTrajectory A H₀ traj ∧
      (runPpmSolver hK (adjOfMatrix A) H₀ N).1 = traj (N + 1) ∧
      (runPpmSolver hK (adjOfMatrix A) H₀ N).2 ≤
        (N + 1) * (32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) + n + K * matrixNnzCard A) := by
  let traj : ℕ → Matrix (Fin n) (Fin K) ℝ
    | 0 => H₀
    | k + 1 => (runPpmSolver hK (adjOfMatrix A) H₀ k).1
  have htraj : IsPpmTrajectory A H₀ traj := by
    rw [isPpmTrajectory_iff]
    refine ⟨rfl, ?_, fun k hk ↦ ?_⟩
    · have h0 := (solvePpmProjection_spec hK hdvd H₀).1
      simpa [traj, runPpmSolver_zero] using h0
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
      have hmul : (sparseMulAdjWithCost (adjOfMatrix A) (traj (m + 1))).1 = A * traj (m + 1) :=
        sparseMulAdjWithCost_eq_mul hA (traj (m + 1))
      have hspec := (solvePpmProjection_spec hK hdvd (A * traj (m + 1))).1
      simpa [traj, runPpmSolver_succ, hmul] using hspec
  have hcost : ∀ k : ℕ, (runPpmSolver hK (adjOfMatrix A) H₀ k).2 ≤
      (k + 1) * (32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) + n + K * matrixNnzCard A) := by
    intro k
    induction k with
    | zero =>
      rw [runPpmSolver_zero]
      have hproj := (solvePpmProjection_spec hK hdvd H₀).2
      dsimp only
      omega
    | succ m ih =>
      rw [runPpmSolver_succ]
      dsimp only
      set prev := runPpmSolver hK (adjOfMatrix A) H₀ m
      set mulRes := sparseMulAdjWithCost (adjOfMatrix A) prev.1
      have hmul_cost : mulRes.2 ≤ n + K * matrixNnzCard A :=
        sparseMulAdjWithCost_cost_le A prev.1
      have hproj_cost : (solvePpmProjection hK mulRes.1).2.2 ≤
          32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) :=
        (solvePpmProjection_spec hK hdvd mulRes.1).2
      calc
        prev.2 + mulRes.2 + (solvePpmProjection hK mulRes.1).2.2
            ≤ (m + 1) * (32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) + n + K * matrixNnzCard A) +
                (n + K * matrixNnzCard A) +
                32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) := by omega
        _ = (m + 1 + 1) *
              (32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) + n + K * matrixNnzCard A) := by ring
  exact ⟨traj, htraj, rfl, hcost N⟩

end SparseSolverSection

end Papers.arxiv_2106_05644

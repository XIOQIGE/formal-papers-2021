module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Michael Lingzhi Li,
   "Stochastic Cutting Planes for Data-Driven Optimization", arXiv:2103.02506,
   https://arxiv.org/abs/2103.02506. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Probability.Concentration.MatrixChernoff
public import PaperLib.Probability.Concentration.Serfling
public import Papers.arxiv_2103_02506.Defs
public import Papers.arxiv_2103_02506.WithoutReplacementVector

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.UniformOn

/-!
# Concentration Inequalities and Appendix A / Section 2.1 Analysis

Formalizes the sound concentration bounds, repaired versions, and standard-Lean-axioms disproofs
of literally misstated lemmas in Section 2.1 and Appendix A of
`Stochastic_Cutting_Planes.tex` (`arXiv:2103.02506`).

## Main declarations

* `Papers.«arxiv-2103.02506».hoeffding_withoutReplacement_serfling` &
  `Papers.«arxiv-2103.02506».hoeffding_withoutReplacement`: repaired Proposition
  `\label{prop:hoeffding}` (via `ProbabilityTheory.powersetCard_serfling_tail`), correcting the
  population-size typo `1 ≤ i ≤ n` -> `1 ≤ i ≤ N`, plus its high-probability inversion
  `hoeffding_withoutReplacement_highProb`.
* `Papers.«arxiv-2103.02506».matrix_inv_perturbation_bound`: Lemma `\label{lem:matrix_inv}`
  (`‖A⁻¹ - B⁻¹‖ ≤ ‖A⁻¹‖ * ‖B⁻¹‖ * ‖A - B‖`).
* `Papers.«arxiv-2103.02506».frechet_intersection_prob_ge` (and 2/4-event corollaries):
  Fréchet intersection inequality (`Stochastic_Cutting_Planes.tex`, L961).
* `Papers.«arxiv-2103.02506».matvec_concentration_scalar_repaired`,
  `Papers.«arxiv-2103.02506».matvec_concentration_vec_repaired`,
  `Papers.«arxiv-2103.02506».riskmin_concentration_repaired`: repaired `lem:matvecconcentration`
  and `lem:riskmin` (yielding `AssRandomRepaired` without requiring convexity of the loss `ℓ`).
* `Papers.«arxiv-2103.02506».not_lem_riskmin_literal`, `not_lem_riskmin_unbounded_constants`,
  `not_lem_matvecconcentration_literal`, `not_lem_matrix_chernoff_literal_le`,
  `not_lem_matrix_chernoff_literal_tail`, `not_lem_matrix_ineq_literal`,
  `not_lem_matrix_ineq_unbounded_N`, `not_lem_matrix_ineq_full_rank`: disproofs under standard
  Lean axioms.

## Source correspondence

* `Stochastic_Cutting_Planes.tex`, Section 2.1 (`\label{lem:riskmin}`) and Remark (L286–289).
* `Stochastic_Cutting_Planes.tex`, Appendix A (`\label{lem:matvecconcentration}`,
  `\label{prop:hoeffding}`, `\label{lem:matrix_ineq}`, `\label{lem:matrix_chernoff}`,
  `\label{lem:matrix_inv}`, Fréchet inequality at L961).

## Formalization notes

* `\label{prop:hoeffding}` misprints `N` as `n` in `\mathcal{X}=(x_1,\ldots,x_n)` and
  `\min/\max_{1 \le i \le n}`.
* `\label{lem:riskmin}` and `\label{lem:matvecconcentration}` omit loss/gradient boundedness and
  use `log (1 / ε)` instead of `log (2 / ε)`.
* `\label{lem:matrix_chernoff}` writes `≤ (1 + δ) μ_max` instead of `≥`, and the quadratic
  exponent `-δ² μ_max / (4D)` is false for large `δ ≥ 0` (contradicted at `N = 100, ℓ = 2,
  k = 1, D = 1, δ = 49`).
* `\label{lem:matrix_ineq}` fails as stated even for `V = 0` (`n = 1, N = 2` and unbounded `N`),
  since `(I_k / (nγ))⁻¹ - (I_k / (Nγ))⁻¹ = (n - N)γ I_k` has norm `(N - n)γ`, and also for
  full-column-rank `V : Fin N × Fin 1` (`V _ _ = N⁻¹`) as `N → ∞`.
-/

public section

namespace Papers.arxiv_2103_02506

open Finset MeasureTheory ProbabilityTheory
open scoped Gradient Matrix MatrixOrder Matrix.Norms.L2Operator

section Helpers

private lemma uniformSubsetMeasure_mono_on_support {N n : ℕ} (hnN : n ≤ N)
    {s t : Set (Finset (Fin N))}
    (hsub : s ∩ ((Finset.univ : Finset (Fin N)).powersetCard n : Set (Finset (Fin N))) ⊆ t) :
    (uniformSubsetMeasure (Fin N) n).real s ≤ (uniformSubsetMeasure (Fin N) n).real t := by
  have := isProbabilityMeasure_uniformSubsetMeasure (U := Fin N) (by simpa using hnN)
  simp only [Measure.real_def, uniformSubsetMeasure_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [← uniformOn_inter_self ((Finset.univ : Finset (Fin N)).powersetCard n).finite_toSet,
    Set.inter_comm]
  exact measure_mono hsub

private lemma uniformSubsetMeasure_real_singleton {N n : ℕ}
    {S₀ : Finset (Fin N)} (hS₀ : S₀ ∈ (Finset.univ : Finset (Fin N)).powersetCard n) :
    (uniformSubsetMeasure (Fin N) n).real {S₀} = (N.choose n : ℝ)⁻¹ := by
  have hS₀_inter : (Finset.univ : Finset (Fin N)).powersetCard n ∩ {S₀} = {S₀} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hS₀)
  rw [Measure.real_def, uniformSubsetMeasure_def, ← Finset.coe_singleton S₀,
    uniformOn_apply_finset, hS₀_inter, Finset.card_singleton, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  simp only [Nat.cast_one, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma uniformSubsetMeasure_empty_on_support_zero {N n : ℕ} (hnN : n ≤ N)
    {s : Set (Finset (Fin N))}
    (hdisj : s ∩ ((Finset.univ : Finset (Fin N)).powersetCard n : Set (Finset (Fin N))) = ∅) :
    (uniformSubsetMeasure (Fin N) n).real s = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  calc (uniformSubsetMeasure (Fin N) n).real s
      ≤ (uniformSubsetMeasure (Fin N) n).real ∅ :=
        uniformSubsetMeasure_mono_on_support hnN (by rw [hdisj])
    _ = 0 := measureReal_empty

private lemma uniformSubsetMeasure_two_one_zero_of {p : Finset (Fin 2) → Prop}
    (h : ∀ i : Fin 2, ¬ p {i}) :
    (uniformSubsetMeasure (Fin 2) 1).real {S | p S} = 0 := by
  refine uniformSubsetMeasure_empty_on_support_zero (by decide) ?_
  ext S
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hp hS
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
  exact h i hp

end Helpers

/-! ### Hoeffding Without Replacement (Repaired `prop:hoeffding`) -/

section HoeffdingWithoutReplacement

/-- **Serfling's finite-population inequality under `uniformSubsetMeasure (Fin N) n`**:
for `1 ≤ n ≤ N`, `x : Fin N → ℝ` with `∀ i, a ≤ x i ≤ b`, and `r ≥ 0`, the tail probability
of `|(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j, x j| ≥ r` is at most
`2 * exp (-2 * n * r² / ((b - a)² * (1 - (n - 1) / N)))`. -/
theorem hoeffding_withoutReplacement_serfling {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (x : Fin N → ℝ) {a b r : ℝ} (hab : a ≤ b) (hx : ∀ i : Fin N, a ≤ x i ∧ x i ≤ b)
    (hr : 0 ≤ r) :
    (uniformSubsetMeasure (Fin N) n).real
        {S | r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j|} ≤
      2 * Real.exp (-2 * (n : ℝ) * r ^ 2 /
        ((b - a) ^ 2 * (1 - ((n : ℝ) - 1) / (N : ℝ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn1 hnN)
  have ht := ProbabilityTheory.powersetCard_serfling_tail
    (A := (Finset.univ : Finset (Fin N))) hn1 (by simpa using hnN) hab (fun i _ ↦ hx i)
    (mul_nonneg (Nat.cast_nonneg n) hr)
  simp only [Finset.card_univ, Fintype.card_fin] at ht
  have heq : {S : Finset (Fin N) |
      r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j|} =
      {S : Finset (Fin N) | (n : ℝ) * r ≤
        |(∑ i ∈ S, x i) - (n : ℝ) * ((∑ j : Fin N, x j) / (N : ℝ))|} := by
    ext S
    simp only [Set.mem_ofPred_eq]
    have hmul : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j) =
        (∑ i ∈ S, x i) - (n : ℝ) * ((∑ j : Fin N, x j) / (N : ℝ)) := by
      field_simp [hn_pos.ne', hN_pos.ne']
    calc r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j|
        ↔ (n : ℝ) * r ≤
          (n : ℝ) * |(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j| :=
          (mul_le_mul_iff_right₀ hn_pos).symm
      _ ↔ (n : ℝ) * r ≤
          |(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j)| := by
          rw [abs_mul, abs_of_pos hn_pos]
      _ ↔ (n : ℝ) * r ≤ |(∑ i ∈ S, x i) - (n : ℝ) * ((∑ j : Fin N, x j) / (N : ℝ))| := by
          rw [hmul]
  rw [uniformSubsetMeasure_def, heq]
  refine ht.trans_eq ?_
  congr 2
  rw [show -2 * ((n : ℝ) * r) ^ 2 = (n : ℝ) * (-2 * (n : ℝ) * r ^ 2) by ring,
    show (n : ℝ) * (b - a) ^ 2 * (1 - ((n : ℝ) - 1) / (N : ℝ)) =
      (n : ℝ) * ((b - a) ^ 2 * (1 - ((n : ℝ) - 1) / (N : ℝ))) by ring,
    mul_div_mul_left _ _ hn_pos.ne']

/-- **Hoeffding's inequality for sampling without replacement** (`\label{prop:hoeffding}`, repaired
with `[a, b]` bounds over all `N` population items):
for `1 ≤ n ≤ N`, `a ≤ x i ≤ b` for all `i : Fin N`, and `r ≥ 0`,
`(uniformSubsetMeasure (Fin N) n).real {S | r ≤ |n⁻¹ ∑_{i ∈ S} x_i - N⁻¹ ∑_j x_j|} ≤
  2 * exp (-2 * n * r² / (b - a)²)`. -/
theorem hoeffding_withoutReplacement {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (x : Fin N → ℝ) {a b r : ℝ} (hab : a ≤ b) (hx : ∀ i : Fin N, a ≤ x i ∧ x i ≤ b)
    (hr : 0 ≤ r) :
    (uniformSubsetMeasure (Fin N) n).real
        {S | r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j|} ≤
      2 * Real.exp (-2 * (n : ℝ) * r ^ 2 / (b - a) ^ 2) := by
  refine (hoeffding_withoutReplacement_serfling hn1 hnN x hab hx hr).trans ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hn1 hnN)
  have hn_le : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  have hfac_pos : 0 < 1 - ((n : ℝ) - 1) / (N : ℝ) := by
    rw [sub_pos, div_lt_one hN_pos]; linarith
  have hfac_le : 1 - ((n : ℝ) - 1) / (N : ℝ) ≤ 1 := by
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hnn : 0 ≤ ((n : ℝ) - 1) / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
    linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hden_pos : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlt)
    have hnum_nn : 0 ≤ 2 * (n : ℝ) * r ^ 2 := by positivity
    have hdiv_le : 2 * (n : ℝ) * r ^ 2 / (b - a) ^ 2 ≤
        2 * (n : ℝ) * r ^ 2 / ((b - a) ^ 2 * (1 - ((n : ℝ) - 1) / (N : ℝ))) :=
      div_le_div_of_nonneg_left hnum_nn (mul_pos hden_pos hfac_pos)
        (mul_le_of_le_one_right hden_pos.le hfac_le)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    simpa only [neg_div, neg_mul] using neg_le_neg hdiv_le

/-- Exact `min` / `max` population range specialization of `hoeffding_withoutReplacement`
(fixing the `1 ≤ i ≤ n` index typo in `\label{prop:hoeffding}` to `1 ≤ i ≤ N`). -/
theorem hoeffding_withoutReplacement_min_max {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (x : Fin N → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, lt_of_lt_of_le hn1 hnN⟩, Finset.mem_univ _⟩
    let a := (Finset.univ : Finset (Fin N)).inf' hne x
    let b := (Finset.univ : Finset (Fin N)).sup' hne x
    (uniformSubsetMeasure (Fin N) n).real
        {S | r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j|} ≤
      2 * Real.exp (-2 * (n : ℝ) * r ^ 2 / (b - a) ^ 2) := by
  intro hne a b
  have hi₀ : ⟨0, lt_of_lt_of_le hn1 hnN⟩ ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hab : a ≤ b :=
    (Finset.inf'_le x hi₀).trans (Finset.le_sup' x hi₀)
  exact hoeffding_withoutReplacement hn1 hnN x hab
    (fun i ↦ ⟨Finset.inf'_le x (Finset.mem_univ i), Finset.le_sup' x (Finset.mem_univ i)⟩) hr

/-- **High-probability scalar Hoeffding bound for sampling without replacement**:
for `1 ≤ n ≤ N`, `a ≤ x i ≤ b`, and `0 < ε ≤ 1`,
`1 - ε ≤ (uniformSubsetMeasure (Fin N) n).real {S | |n⁻¹ ∑_{i ∈ S} x_i - N⁻¹ ∑_j x_j| ≤
  (b - a) * √(log (2 / ε) / (2 * n))}`. -/
theorem hoeffding_withoutReplacement_highProb {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (x : Fin N → ℝ) {a b ε : ℝ} (hab : a ≤ b) (hx : ∀ i : Fin N, a ≤ x i ∧ x i ≤ b)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ (uniformSubsetMeasure (Fin N) n).real
      {S | |(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j| ≤
        (b - a) * Real.sqrt (Real.log (2 / ε) / (2 * (n : ℝ)))} := by
  have := isProbabilityMeasure_uniformSubsetMeasure (U := Fin N) (by simpa using hnN)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hconst : ∀ i : Fin N, x i = a := fun i ↦ le_antisymm (hx i).2 (hx i).1
    have heq : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard n,
        (n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j = 0 := fun S hS ↦ by
      have hSc : S.card = n := (Finset.mem_powersetCard.mp hS).2
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [hconst, Finset.sum_const, hSc, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne, hN_ne]; ring
    have hsub : ((Finset.univ : Finset (Fin N)).powersetCard n : Set (Finset (Fin N))) ⊆
        {S | |(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j| ≤
          (a - a) * Real.sqrt (Real.log (2 / ε) / (2 * (n : ℝ)))} := fun S hS ↦ by
      simp only [Set.mem_ofPred_eq, heq S hS, abs_zero, sub_self, zero_mul, le_refl]
    have h1 : (1 : ℝ) ≤ (uniformSubsetMeasure (Fin N) n).real
        {S | |(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j| ≤
          (a - a) * Real.sqrt (Real.log (2 / ε) / (2 * (n : ℝ)))} := by
      calc (1 : ℝ) = (uniformSubsetMeasure (Fin N) n).real Set.univ := probReal_univ.symm
        _ = (uniformSubsetMeasure (Fin N) n).real
            ((Finset.univ : Finset (Fin N)).powersetCard n : Set (Finset (Fin N))) := by
          rw [← uniformSubsetMeasure_mono_on_support hnN (fun S hS ↦ hS.2) |> le_antisymm <|
            measureReal_mono (Set.subset_univ _)]
        _ ≤ _ := measureReal_mono hsub
    linarith
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog_nn : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
    let r : ℝ := (b - a) * Real.sqrt (Real.log (2 / ε) / (2 * (n : ℝ)))
    have hr_nn : 0 ≤ r := mul_nonneg (sub_nonneg.mpr hab) (Real.sqrt_nonneg _)
    let A : Set (Finset (Fin N)) :=
      {S | |(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j| ≤ r}
    have hsub : Aᶜ ⊆ {S | r ≤ |(n : ℝ)⁻¹ * ∑ i ∈ S, x i - (N : ℝ)⁻¹ * ∑ j : Fin N, x j|} :=
      fun S hS ↦ by simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hS ⊢; exact hS.le
    have htail := (measureReal_mono hsub).trans
      (hoeffding_withoutReplacement hn1 hnN x hab hx hr_nn)
    have hba_ne : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
    have hexp : 2 * Real.exp (-2 * (n : ℝ) * r ^ 2 / (b - a) ^ 2) = ε := by
      have hr_sq : r ^ 2 = (b - a) ^ 2 * (Real.log (2 / ε) / (2 * (n : ℝ))) := by
        dsimp only [r]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
      have harg : -2 * (n : ℝ) * r ^ 2 / (b - a) ^ 2 = -Real.log (2 / ε) := by
        rw [hr_sq]
        field_simp [hn_pos.ne', hba_ne]
      rw [harg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hε0), inv_div]
      field_simp
    have huniv : (1 : ℝ) ≤ (uniformSubsetMeasure (Fin N) n).real A +
        (uniformSubsetMeasure (Fin N) n).real Aᶜ := by
      calc (1 : ℝ) = (uniformSubsetMeasure (Fin N) n).real Set.univ := probReal_univ.symm
        _ = (uniformSubsetMeasure (Fin N) n).real (A ∪ Aᶜ) := by rw [Set.union_compl_self]
        _ ≤ (uniformSubsetMeasure (Fin N) n).real A +
            (uniformSubsetMeasure (Fin N) n).real Aᶜ :=
            measureReal_union_le A Aᶜ
    have hAc : (uniformSubsetMeasure (Fin N) n).real Aᶜ ≤ ε := htail.trans_eq hexp
    linarith

end HoeffdingWithoutReplacement

/-! ### Matrix Inversion Perturbation and Fréchet Inequalities -/

section MatrixInvAndFrechet

/-- **Matrix inverse perturbation bound (`\label{lem:matrix_inv}`)**:
for invertible matrices `A, B : Matrix n n 𝕜`, `‖A⁻¹ - B⁻¹‖ ≤ ‖A⁻¹‖ * ‖B⁻¹‖ * ‖A - B‖`. -/
theorem matrix_inv_perturbation_bound {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : IsUnit A) (hB : IsUnit B) :
    ‖A⁻¹ - B⁻¹‖ ≤ ‖A⁻¹‖ * ‖B⁻¹‖ * ‖A - B‖ := by
  have h := Matrix.l2_opNorm_inv_sub_inv_le hA hB
  rw [norm_sub_rev B⁻¹ A⁻¹] at h
  refine h.trans_eq ?_
  ring

/-- **Fréchet intersection inequality** (`Stochastic_Cutting_Planes.tex`, L961):
for any probability measure `μ`, finite index set `s`, and measurable events `A i` (`i ∈ s`),
`(∑ i ∈ s, μ.real (A i)) - (s.card - 1) ≤ μ.real (⋂ i ∈ s, A i)`. -/
theorem frechet_intersection_prob_ge {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (∑ i ∈ s, μ.real (A i)) - ((s.card : ℝ) - 1) ≤ μ.real (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [probReal_univ]
  | @insert a s' ha ih =>
    have hA_a : MeasurableSet (A a) := hA a (Finset.mem_insert_self a s')
    have hA_s' : ∀ i ∈ s', MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have ih' := ih hA_s'
    have hmeas_s' : MeasurableSet (⋂ i ∈ s', A i) :=
      MeasurableSet.biInter s'.countable_toSet hA_s'
    have hinter_eq : (⋂ i ∈ insert a s', A i) = A a ∩ (⋂ i ∈ s', A i) := by
      ext x; simp [Finset.mem_insert]
    have hcompl : (A a ∩ (⋂ i ∈ s', A i))ᶜ = (A a)ᶜ ∪ (⋂ i ∈ s', A i)ᶜ :=
      Set.compl_inter _ _
    have hunion : μ.real ((A a)ᶜ ∪ (⋂ i ∈ s', A i)ᶜ) ≤
        μ.real (A a)ᶜ + μ.real (⋂ i ∈ s', A i)ᶜ :=
      measureReal_union_le _ _
    have hleft : μ.real (A a ∩ ⋂ i ∈ s', A i) =
        1 - μ.real ((A a)ᶜ ∪ (⋂ i ∈ s', A i)ᶜ) := by
      rw [← hcompl, probReal_compl_eq_one_sub (hA_a.inter hmeas_s')]
      ring
    rw [hinter_eq, hleft, probReal_compl_eq_one_sub hA_a,
      probReal_compl_eq_one_sub hmeas_s'] at *
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith

/-- Two-event Fréchet intersection bound: `μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B)`. -/
theorem frechet_inter_two_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real A + μ.real B - 1 ≤ μ.real (A ∩ B) := by
  have h1 := frechet_intersection_prob_ge (μ := μ) (Finset.univ : Finset (Fin 2))
    (fun i ↦ if i = 0 then A else B) (fun i _ ↦ by fin_cases i <;> assumption)
  have hinter : (⋂ i ∈ (Finset.univ : Finset (Fin 2)), if i = 0 then A else B) = A ∩ B := by
    ext x; simp [Fin.forall_fin_two]
  rw [hinter, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin] at h1
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Nat.cast_ofNat] at h1
  linarith

/-- Four-event Fréchet intersection bound used in `Stochastic_Cutting_Planes.tex`, L964. -/
theorem frechet_inter_four_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B C D : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hD : MeasurableSet D) :
    μ.real A + μ.real B + μ.real C + μ.real D - 3 ≤ μ.real (A ∩ B ∩ C ∩ D) := by
  have h1 := frechet_inter_two_ge (μ := μ) hA hB
  have h2 := frechet_inter_two_ge (μ := μ) (hA.inter hB) hC
  have h3 := frechet_inter_two_ge (μ := μ) ((hA.inter hB).inter hC) hD
  linarith

end MatrixInvAndFrechet

/-! ### Repaired `lem:matvecconcentration` and `lem:riskmin` -/

section RepairedConcentration

/-- **Repaired scalar quadratic concentration (`\label{lem:matvecconcentration}`, Eq. (A.10))**:
replacing `log (1 / ε)` by `log (2 / ε)` and supplying `∀ i, |y i| ≤ B`, for `1 ≤ n ≤ N` and
`0 < ε ≤ 1`:
`1 - ε ≤ P(|n⁻¹ ∑_{i ∈ S} y_i² - N⁻¹ ∑_j y_j²| ≤ B² * √(log (2 / ε) / (2 * n)))`. -/
theorem matvec_concentration_scalar_repaired {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (y : Fin N → ℝ) {B ε : ℝ} (hy : ∀ i : Fin N, |y i| ≤ B)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ (uniformSubsetMeasure (Fin N) n).real
      {S | |(n : ℝ)⁻¹ * ∑ i ∈ S, (y i) ^ 2 - (N : ℝ)⁻¹ * ∑ j : Fin N, (y j) ^ 2| ≤
        B ^ 2 * Real.sqrt (Real.log (2 / ε) / (2 * (n : ℝ)))} := by
  have hbd : ∀ i : Fin N, 0 ≤ (y i) ^ 2 ∧ (y i) ^ 2 ≤ B ^ 2 := fun i ↦ by
    refine ⟨sq_nonneg _, ?_⟩
    rw [← sq_abs (y i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
  have h := hoeffding_withoutReplacement_highProb hn1 hnN (fun i ↦ (y i) ^ 2)
    (a := 0) (b := B ^ 2) (sq_nonneg B) hbd hε0 hε1
  simpa only [sub_zero] using h

/-- **Repaired matrix-vector concentration (`\label{lem:matvecconcentration}`, Eq. (A.11))**:
replacing `log (1 / ε)` by `log (2 / ε)` and supplying `∀ i, ‖y_i • v_i‖ ≤ B`, for `1 ≤ n ≤ N`
and `0 < ε ≤ 1`:
`1 - ε ≤ P(‖n⁻¹ ∑_{i ∈ S} y_i v_i - N⁻¹ ∑_j y_j v_j‖ ≤ 24 * B * √(log (2 / ε) / n))`. -/
theorem matvec_concentration_vec_repaired {N n k : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (y : Fin N → ℝ) (v : Fin N → EuclideanSpace ℝ (Fin k)) {B ε : ℝ} (hB : 0 ≤ B)
    (hyv : ∀ i : Fin N, ‖y i • v i‖ ≤ B) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ (uniformSubsetMeasure (Fin N) n).real
      {S | ‖(n : ℝ)⁻¹ • ∑ i ∈ S, y i • v i - (N : ℝ)⁻¹ • ∑ j : Fin N, y j • v j‖ ≤
        24 * B * Real.sqrt (Real.log (2 / ε) / (n : ℝ))} :=
  uniformSubsetMeasure_norm_avg_le_of_norm_le hn1 hnN (fun i ↦ y i • v i) hB hyv hε0 hε1

private lemma hasFDerivAt_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ) (f' : ι → E →L[ℝ] ℝ) (x : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using hasFDerivAt_const (0 : ℝ) x
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma gradient_const_mul_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (ℓ : ι → EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hdiff : ∀ i ∈ s, Differentiable ℝ (ℓ i)) :
    ∇ (fun y ↦ c * ∑ i ∈ s, ℓ i y) x = c • ∑ i ∈ s, ∇ (ℓ i) x := by
  have hsum := hasFDerivAt_sum s ℓ (fun i ↦ InnerProductSpace.toDual ℝ _ (∇ (ℓ i) x)) x
    fun i hi ↦ ((hdiff i hi x).hasGradientAt).hasFDerivAt
  have hsmul : HasFDerivAt (fun y ↦ c * ∑ i ∈ s, ℓ i y)
      (InnerProductSpace.toDual ℝ _ (c • ∑ i ∈ s, ∇ (ℓ i) x)) x := by
    simpa only [Pi.smul_def, smul_eq_mul, map_smul, map_sum] using hsum.const_smul c
  exact hsmul.hasGradientAt.gradient.trans ((InnerProductSpace.toDual ℝ _).symm_apply_apply _)

/-- **Repaired empirical risk minimization concentration (`\label{lem:riskmin}` + Remark
L286–289)**: without requiring convexity of `ℓ`, if each loss `ℓ i` is differentiable and uniformly
bounded on `P.Z × P.Theta` by `|ℓ i (joinState z θ)| ≤ B` and `‖∇ (ℓ i) (joinState z θ)‖ ≤ B'`,
with `1 ≤ P.n ≤ N`, then `P` satisfies `AssRandomRepaired P (√2 * B) (24 * B')`. -/
theorem riskmin_concentration_repaired {p₁ p₂ N m : ℕ} (P : DataDrivenMINLO p₁ p₂ N m)
    (ℓ : Fin N → EuclideanSpace ℝ (Fin (p₁ + p₂)) → ℝ)
    (hn1 : 1 ≤ P.n) (hnN : P.n ≤ N) (hdiff : ∀ i : Fin N, Differentiable ℝ (ℓ i))
    (hf : ∀ S x, P.f S x = (S.card : ℝ)⁻¹ * ∑ i ∈ S, ℓ i x)
    {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hbound : ∀ i : Fin N, ∀ z ∈ P.Z, ∀ θ ∈ P.Theta,
      |ℓ i (joinState z θ)| ≤ B ∧ ‖∇ (ℓ i) (joinState z θ)‖ ≤ B') :
    AssRandomRepaired P (Real.sqrt 2 * B) (24 * B') := by
  rw [assRandomRepaired_iff]
  intro z hz θ hθ ε hε0 hε1
  have hN_card : (Finset.univ : Finset (Fin N)).card = N := Fintype.card_fin N
  have hx_bd : ∀ i : Fin N, -B ≤ ℓ i (joinState z θ) ∧ ℓ i (joinState z θ) ≤ B := fun i ↦
    abs_le.mp (hbound i z hz θ hθ).1
  have hval_base := hoeffding_withoutReplacement_highProb hn1 hnN
    (fun i ↦ ℓ i (joinState z θ)) (a := -B) (b := B) (by linarith) hx_bd hε0 hε1
  have hrad_eq : (B - -B) * Real.sqrt (Real.log (2 / ε) / (2 * (P.n : ℝ))) =
      Real.sqrt 2 * B * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
    have hn_nn : (0 : ℝ) ≤ (P.n : ℝ) := Nat.cast_nonneg _
    have hsqrt : 2 * Real.sqrt (Real.log (2 / ε) / (2 * (P.n : ℝ))) =
        Real.sqrt 2 * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ)) := by
      have hsq : (2 * Real.sqrt (Real.log (2 / ε) / (2 * (P.n : ℝ)))) ^ 2 =
          (Real.sqrt 2 * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity)),
          Real.sq_sqrt (by norm_num), Real.sq_sqrt (div_nonneg hlog_nn hn_nn)]
        ring
      have hnn1 : 0 ≤ 2 * Real.sqrt (Real.log (2 / ε) / (2 * (P.n : ℝ))) := by positivity
      have hnn2 : 0 ≤ Real.sqrt 2 * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ)) := by positivity
      nlinarith
    calc (B - -B) * Real.sqrt (Real.log (2 / ε) / (2 * (P.n : ℝ)))
        = B * (2 * Real.sqrt (Real.log (2 / ε) / (2 * (P.n : ℝ)))) := by ring
      _ = B * (Real.sqrt 2 * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ))) := by rw [hsqrt]
      _ = Real.sqrt 2 * B * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ)) := by ring
  have hval : 1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
      {S | |P.f S (joinState z θ) - P.f Finset.univ (joinState z θ)| ≤
        Real.sqrt 2 * B * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ))} := by
    refine hval_base.trans (uniformSubsetMeasure_mono_on_support hnN ?_)
    intro S ⟨hS1, hS2⟩
    have hSc : S.card = P.n := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS2)).2
    simp only [Set.mem_ofPred_eq] at hS1 ⊢
    rw [hf S, hf Finset.univ, hSc, hN_card, ← hrad_eq]
    exact hS1
  have hgrad : 1 - ε ≤ (uniformSubsetMeasure (Fin N) P.n).real
      {S | ‖∇ (P.f S) (joinState z θ) - ∇ (P.f Finset.univ) (joinState z θ)‖ ≤
        24 * B' * Real.sqrt (((p₁ : ℝ) + (p₂ : ℝ)) * Real.log (2 / ε) / (P.n : ℝ))} := by
    by_cases hdim : p₁ + p₂ = 0
    · have := isProbabilityMeasure_uniformSubsetMeasure (U := Fin N) (by simpa using hnN)
      have huniv : {S : Finset (Fin N) |
          ‖∇ (P.f S) (joinState z θ) - ∇ (P.f Finset.univ) (joinState z θ)‖ ≤
            24 * B' * Real.sqrt (((p₁ : ℝ) + (p₂ : ℝ)) * Real.log (2 / ε) / (P.n : ℝ))} =
          Set.univ := by
        ext S
        have h0 : ∇ (P.f S) (joinState z θ) - ∇ (P.f Finset.univ) (joinState z θ) = 0 := by
          have : IsEmpty (Fin (p₁ + p₂)) := by rw [hdim]; exact Fin.isEmpty
          exact Subsingleton.elim _ _
        simp only [Set.mem_ofPred_eq, h0, norm_zero, Set.mem_univ, iff_true]
        positivity
      rw [huniv, probReal_univ]
      linarith
    · have hdim1 : (1 : ℝ) ≤ (p₁ : ℝ) + (p₂ : ℝ) := by
        have hnat : 1 ≤ p₁ + p₂ := Nat.pos_of_ne_zero hdim
        exact_mod_cast hnat
      have hg_base := uniformSubsetMeasure_norm_avg_le_of_norm_le hn1 hnN
        (fun i ↦ ∇ (ℓ i) (joinState z θ)) hB' (fun i ↦ (hbound i z hz θ hθ).2) hε0 hε1
      refine hg_base.trans (uniformSubsetMeasure_mono_on_support hnN ?_)
      intro S ⟨hS1, hS2⟩
      have hSc : S.card = P.n := (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS2)).2
      simp only [Set.mem_ofPred_eq] at hS1 ⊢
      have hgrad_S : ∇ (P.f S) (joinState z θ) =
          (P.n : ℝ)⁻¹ • ∑ i ∈ S, ∇ (ℓ i) (joinState z θ) := by
        rw [show P.f S = fun y ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, ℓ i y from funext (hf S),
          gradient_const_mul_sum S ℓ (S.card : ℝ)⁻¹ (joinState z θ) (fun i _ ↦ hdiff i), hSc]
      have hgrad_N : ∇ (P.f Finset.univ) (joinState z θ) =
          (N : ℝ)⁻¹ • ∑ j : Fin N, ∇ (ℓ j) (joinState z θ) := by
        rw [show P.f Finset.univ = fun y ↦
            ((Finset.univ : Finset (Fin N)).card : ℝ)⁻¹ * ∑ j : Fin N, ℓ j y from
            funext (hf Finset.univ),
          gradient_const_mul_sum Finset.univ ℓ _ (joinState z θ) (fun j _ ↦ hdiff j), hN_card]
      rw [hgrad_S, hgrad_N]
      have hlog_nn : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
      have hrad_le : 24 * B' * Real.sqrt (Real.log (2 / ε) / (P.n : ℝ)) ≤
          24 * B' * Real.sqrt (((p₁ : ℝ) + (p₂ : ℝ)) * Real.log (2 / ε) / (P.n : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact le_mul_of_one_le_left hlog_nn hdim1
      exact hS1.trans hrad_le
  exact ⟨hval, hgrad⟩

end RepairedConcentration

/-! ### Standard-Lean-Axioms Disproofs of Literal Section 2.1 / Appendix A Statements -/

section Refutations

/-- **Disproof of literal Lemma `\label{lem:riskmin}`** (`Stochastic_Cutting_Planes.tex:282-298`):
even for a smooth convex empirical risk objective `f(z, θ; S) = |S|⁻¹ ∑_{i ∈ S} ℓ_i(z, θ)` with
`p₁ = 0, p₂ = 1, N = 2, n = 1, Z = {0}, Θ = {0}`, literal `AssRandom P M M'` fails for every
pair `(M, M') : ℝ × ℝ` as `ε → 1⁻` because `log (1 / ε) → 0`. -/
theorem not_lem_riskmin_literal :
    ∃ (P : DataDrivenMINLO 0 1 2 0) (ℓ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ),
      (∀ i, Differentiable ℝ (ℓ i)) ∧ (∀ i, ConvexOn ℝ Set.univ (ℓ i)) ∧
      (∀ S x, P.f S x = (S.card : ℝ)⁻¹ * ∑ i ∈ S, ℓ i x) ∧
      AssConvexity P ∧ AssCompact P ∧ Convex ℝ P.Theta ∧
      P.n = 1 ∧ ∀ M M' : ℝ, ¬ AssRandom P M M' := by
  let ℓ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i _ ↦ if i = 0 then 0 else 1
  let P : DataDrivenMINLO 0 1 2 0 :=
    { Z := {0}
      Theta := {0}
      f := fun S x ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, ℓ i x
      g := fun j _ ↦ Fin.elim0 j
      n := 1 }
  have hℓ_diff : ∀ i, Differentiable ℝ (ℓ i) := fun i ↦ by
    dsimp only [ℓ]; split_ifs <;> exact differentiable_const _
  have hℓ_conv : ∀ i, ConvexOn ℝ Set.univ (ℓ i) := fun i ↦ by
    dsimp only [ℓ]; split_ifs <;> exact convexOn_const _ convex_univ
  have hf_conv : ConvexOn ℝ Set.univ (P.f Finset.univ) := by
    have hfun : P.f Finset.univ = fun _ ↦ (1 / 2 : ℝ) := by
      ext x; simp [P, ℓ, Fin.sum_univ_two]
    rw [hfun]; exact convexOn_const _ convex_univ
  have hf_diff : Differentiable ℝ (P.f Finset.univ) := by
    have hfun : P.f Finset.univ = fun _ ↦ (1 / 2 : ℝ) := by
      ext x; simp [P, ℓ, Fin.sum_univ_two]
    rw [hfun]; exact differentiable_const _
  refine ⟨P, ℓ, hℓ_diff, hℓ_conv, fun _ _ ↦ rfl,
    assConvexity_iff.mpr ⟨hf_diff, hf_conv, fun j ↦ Fin.elim0 j⟩,
    assCompact_iff.mpr isCompact_singleton, convex_singleton _, rfl, ?_⟩
  intro M M' hAss
  let ε : ℝ := Real.exp (-(1 / (8 * (M ^ 2 + 1))))
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  obtain ⟨h1, _⟩ := assRandom_iff.mp hAss 0 (Finset.mem_singleton_self _) 0 (Set.mem_singleton _)
    ε hε0 hε1
  have hlog : Real.log (1 / ε) = 1 / (8 * (M ^ 2 + 1)) := by
    rw [one_div, Real.log_inv, Real.log_exp]; ring
  have hrad_lt : M * Real.sqrt (Real.log (1 / ε) / (P.n : ℝ)) < 1 / 2 := by
    have hn1 : (P.n : ℝ) = 1 := by simp [P]
    rw [hn1, div_one, hlog]
    have hsq : (|M| * Real.sqrt (1 / (8 * (M ^ 2 + 1)))) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      have hpos : 0 < 8 * (M ^ 2 + 1) := by positivity
      rw [mul_one_div, div_lt_iff₀ hpos]
      nlinarith
    have hle : M * Real.sqrt (1 / (8 * (M ^ 2 + 1))) ≤
        |M| * Real.sqrt (1 / (8 * (M ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) (Real.sqrt_nonneg _)
    have hlt' : |M| * Real.sqrt (1 / (8 * (M ^ 2 + 1))) < 1 / 2 := by nlinarith
    exact hle.trans_lt hlt'
  have hzero : (uniformSubsetMeasure (Fin 2) P.n).real
      {S | |P.f S (joinState 0 0) - P.f Finset.univ (joinState 0 0)| ≤
        M * Real.sqrt (Real.log (1 / ε) / (P.n : ℝ))} = 0 := by
    rw [show P.n = 1 from rfl]
    refine uniformSubsetMeasure_two_one_zero_of fun i hle ↦ ?_
    have hfu : P.f Finset.univ (joinState (0 : Fin 0 → ℤ) (0 : EuclideanSpace ℝ (Fin 1))) =
        1 / 2 := by
      simp [P, ℓ, Fin.sum_univ_two]
    have hfs : |P.f {i} (joinState (0 : Fin 0 → ℤ) (0 : EuclideanSpace ℝ (Fin 1))) -
        (1 / 2 : ℝ)| = 1 / 2 := by
      fin_cases i <;> simp [P, ℓ]; norm_num
    rw [hfu, hfs] at hle
    linarith
  rw [hzero] at h1
  linarith

/-- **Unbounded-constants refutation for `\label{lem:riskmin}`**: even after repairing `log (1/ε)`
to `log (2/ε)` (`AssRandomRepaired`), no universal constants `M, M'` independent of the loss `ℓ`
hold across all differentiable convex risk minimization instances on compact `Θ = {0}`. -/
theorem not_lem_riskmin_unbounded_constants :
    ∀ M M' : ℝ, ∃ (P : DataDrivenMINLO 0 1 2 0) (ℓ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ),
      (∀ i, Differentiable ℝ (ℓ i)) ∧ (∀ i, ConvexOn ℝ Set.univ (ℓ i)) ∧
      (∀ S x, P.f S x = (S.card : ℝ)⁻¹ * ∑ i ∈ S, ℓ i x) ∧
      AssConvexity P ∧ AssCompact P ∧ Convex ℝ P.Theta ∧
      P.n = 1 ∧ ¬ AssRandomRepaired P M M' := by
  intro M M'
  let c : ℝ := 4 * (|M| + 1) + 4
  have hc_pos : 0 < c := by positivity
  let ℓ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i _ ↦ if i = 0 then 0 else c
  let P : DataDrivenMINLO 0 1 2 0 :=
    { Z := {0}
      Theta := {0}
      f := fun S x ↦ (S.card : ℝ)⁻¹ * ∑ i ∈ S, ℓ i x
      g := fun j _ ↦ Fin.elim0 j
      n := 1 }
  have hf_univ : P.f Finset.univ = fun _ ↦ c / 2 := by
    ext x; simp [P, ℓ, Fin.sum_univ_two, div_eq_inv_mul]
  refine ⟨P, ℓ,
    fun i ↦ by dsimp only [ℓ]; split_ifs <;> exact differentiable_const _,
    fun i ↦ by dsimp only [ℓ]; split_ifs <;> exact convexOn_const _ convex_univ,
    fun _ _ ↦ rfl,
    assConvexity_iff.mpr
      ⟨by rw [hf_univ]; exact differentiable_const _,
       by rw [hf_univ]; exact convexOn_const _ convex_univ, fun j ↦ Fin.elim0 j⟩,
    assCompact_iff.mpr isCompact_singleton, convex_singleton _, rfl, ?_⟩
  intro hAss
  obtain ⟨h1, _⟩ := assRandomRepaired_iff.mp hAss 0 (Finset.mem_singleton_self _) 0
    (Set.mem_singleton _) (1 / 2) (by norm_num) (by norm_num)
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
    have h4 : (2 / (1 / 2 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp zero_lt_two]
      exact Real.exp_one_gt_two
    rw [h4, Real.log_pow]
    norm_num; linarith
  have hrad_lt : M * Real.sqrt (Real.log (2 / (1 / 2 : ℝ)) / (P.n : ℝ)) < c / 2 := by
    have hn1 : (P.n : ℝ) = 1 := by simp [P]
    rw [hn1, div_one]
    have hsq : Real.sqrt (Real.log (2 / (1 / 2 : ℝ))) < 2 := by
      have hsq' : Real.sqrt (Real.log (2 / (1 / 2 : ℝ))) ^ 2 < 2 ^ 2 := by
        rw [Real.sq_sqrt (Real.log_nonneg (by norm_num))]
        linarith
      nlinarith [Real.sqrt_nonneg (Real.log (2 / (1 / 2 : ℝ)))]
    calc M * Real.sqrt (Real.log (2 / (1 / 2 : ℝ)))
        ≤ |M| * Real.sqrt (Real.log (2 / (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_abs_self M) (Real.sqrt_nonneg _)
      _ ≤ (|M| + 1) * 2 :=
          mul_le_mul (by linarith [abs_nonneg M]) hsq.le (Real.sqrt_nonneg _) (by positivity)
      _ < c / 2 := by dsimp only [c]; linarith
  have hzero : (uniformSubsetMeasure (Fin 2) P.n).real
      {S | |P.f S (joinState 0 0) - P.f Finset.univ (joinState 0 0)| ≤
        M * Real.sqrt (Real.log (2 / (1 / 2 : ℝ)) / (P.n : ℝ))} = 0 := by
    rw [show P.n = 1 from rfl]
    refine uniformSubsetMeasure_two_one_zero_of fun i hle ↦ ?_
    have hfu : P.f Finset.univ (joinState (0 : Fin 0 → ℤ) (0 : EuclideanSpace ℝ (Fin 1))) =
        c / 2 := by
      rw [hf_univ]
    have hfs : |P.f {i} (joinState (0 : Fin 0 → ℤ) (0 : EuclideanSpace ℝ (Fin 1))) -
        c / 2| = c / 2 := by
      fin_cases i
      · simp [P, ℓ, abs_of_pos (half_pos hc_pos)]
      · simp only [P, Finset.card_singleton, Nat.cast_one, inv_one, one_mul, Finset.sum_singleton]
        dsimp only [ℓ]
        simp [show c - c / 2 = c / 2 by ring, abs_of_pos (half_pos hc_pos)]
    rw [hfu, hfs] at hle
    linarith
  rw [hzero] at h1
  linarith

/-- **Disproof of literal Lemma `\label{lem:matvecconcentration}`**
(`Stochastic_Cutting_Planes.tex:857-863`): at `N = 2, n = 1, k = 1`, `y = ![0, 1]`, and
`v = ![0, e₀]`, both literal `log (1 / ε)` bounds fail for all `A, B : ℝ` as `ε → 1⁻`. -/
theorem not_lem_matvecconcentration_literal :
    let y : Fin 2 → ℝ := ![0, 1]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 (fun _ ↦ y i)
    (∀ A : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (uniformSubsetMeasure (Fin 2) 1).real
        {S | |(1 : ℝ)⁻¹ * ∑ i ∈ S, (y i) ^ 2 - (2 : ℝ)⁻¹ * ∑ j : Fin 2, (y j) ^ 2| ≤
          Real.sqrt (A * Real.log (1 / ε) / (1 : ℝ))} < 1 - ε) ∧
    (∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (uniformSubsetMeasure (Fin 2) 1).real
        {S | ‖(1 : ℝ)⁻¹ • ∑ i ∈ S, y i • v i - (2 : ℝ)⁻¹ • ∑ j : Fin 2, y j • v j‖ ≤
          Real.sqrt (B * Real.log (1 / ε) / (1 : ℝ))} < 1 - ε) := by
  intro y v
  refine ⟨fun A ↦ ?_, fun B ↦ ?_⟩
  · let ε : ℝ := Real.exp (-(1 / (8 * (|A| + 1))))
    have hε0 : 0 < ε := Real.exp_pos _
    have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    refine ⟨ε, hε0, hε1, ?_⟩
    have hrad : Real.sqrt (A * Real.log (1 / ε) / (1 : ℝ)) < 1 / 2 := by
      have hlog : Real.log (1 / ε) = 1 / (8 * (|A| + 1)) := by
        rw [one_div, Real.log_inv, Real.log_exp]; ring
      rw [div_one, hlog]
      have hle : A * (1 / (8 * (|A| + 1))) ≤ |A| / (8 * (|A| + 1)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (le_abs_self A) (by positivity)
      have hlt : |A| / (8 * (|A| + 1)) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg A]
      exact Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
    have hzero : (uniformSubsetMeasure (Fin 2) 1).real
        {S | |(1 : ℝ)⁻¹ * ∑ i ∈ S, (y i) ^ 2 - (2 : ℝ)⁻¹ * ∑ j : Fin 2, (y j) ^ 2| ≤
          Real.sqrt (A * Real.log (1 / ε) / (1 : ℝ))} = 0 := by
      refine uniformSubsetMeasure_two_one_zero_of fun i hle ↦ ?_
      have hdiff : |(1 : ℝ)⁻¹ * ∑ t ∈ ({i} : Finset (Fin 2)), (y t) ^ 2 -
          (2 : ℝ)⁻¹ * ∑ j : Fin 2, (y j) ^ 2| = 1 / 2 := by
        fin_cases i <;> simp [y, Fin.sum_univ_two]; norm_num
      rw [hdiff] at hle
      linarith
    rw [hzero]
    linarith
  · let ε : ℝ := Real.exp (-(1 / (8 * (|B| + 1))))
    have hε0 : 0 < ε := Real.exp_pos _
    have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    refine ⟨ε, hε0, hε1, ?_⟩
    have hrad : Real.sqrt (B * Real.log (1 / ε) / (1 : ℝ)) < 1 / 2 := by
      have hlog : Real.log (1 / ε) = 1 / (8 * (|B| + 1)) := by
        rw [one_div, Real.log_inv, Real.log_exp]; ring
      rw [div_one, hlog]
      have hle : B * (1 / (8 * (|B| + 1))) ≤ |B| / (8 * (|B| + 1)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (le_abs_self B) (by positivity)
      have hlt : |B| / (8 * (|B| + 1)) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg B]
      exact Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
    have hzero : (uniformSubsetMeasure (Fin 2) 1).real
        {S | ‖(1 : ℝ)⁻¹ • ∑ i ∈ S, y i • v i - (2 : ℝ)⁻¹ • ∑ j : Fin 2, y j • v j‖ ≤
          Real.sqrt (B * Real.log (1 / ε) / (1 : ℝ))} = 0 := by
      refine uniformSubsetMeasure_two_one_zero_of fun i hle ↦ ?_
      have hmean : (2 : ℝ)⁻¹ • ∑ j : Fin 2, y j • v j = (1 / 2 : ℝ) • v 1 := by
        simp [y, v, Fin.sum_univ_two, one_div]
      have hnorm_v1 : ‖v 1‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [v, y]
      have hdiff : ‖(1 : ℝ)⁻¹ • ∑ t ∈ ({i} : Finset (Fin 2)), y t • v t -
          (2 : ℝ)⁻¹ • ∑ j : Fin 2, y j • v j‖ = 1 / 2 := by
        rw [hmean]
        fin_cases i
        · simp only [Finset.sum_singleton, inv_one, one_smul, Fin.zero_eta, Matrix.cons_val_zero,
            zero_smul, zero_sub, norm_neg, norm_smul,
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hnorm_v1, mul_one, y]
        · simp only [Finset.sum_singleton, inv_one, one_smul, Fin.mk_one, Matrix.cons_val_one,
            Matrix.cons_val_zero, y]
          rw [show v 1 - (1 / 2 : ℝ) • v 1 = (1 / 2 : ℝ) • v 1 by module,
            norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hnorm_v1, mul_one]
      rw [hdiff] at hle
      linarith
    rw [hzero]
    linarith

/-- **Disproof of literal upper-tail Matrix Chernoff (`\label{lem:matrix_chernoff}`, L901 `≤`
typo)**: at `N = 1, ℓ = 1, k = 1, X _ = 1, D = 1, δ = 3`, the literal inequality
`P(λ_max(∑ X_j) ≤ (1+δ) μ_max) ≤ k * exp(-δ² μ_max / (4D))` evaluates to `1 ≤ exp(-9 / 4)`, which
is false. -/
theorem not_lem_matrix_chernoff_literal_le :
    ∃ (X : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ i, (X i).PosSemidef) ∧ (∀ i, (X i).lambdaMax ≤ (1 : ℝ)) ∧
      let μ_max : ℝ := (1 : ℝ) * ((1 : ℝ)⁻¹ • ∑ i : Fin 1, X i).lambdaMax
      (0 : ℝ) ≤ 3 ∧
      (1 : ℝ) * Real.exp (-(3 : ℝ) ^ 2 * μ_max / (4 * 1)) <
        (uniformSubsetMeasure (Fin 1) 1).real
          {S | (∑ i ∈ S, X i).lambdaMax ≤ (1 + 3) * μ_max} := by
  let X : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hpsd : ∀ i, (X i).PosSemidef := fun _ ↦ Matrix.PosDef.one.posSemidef
  have hlmax : ∀ i, (X i).lambdaMax ≤ (1 : ℝ) := fun _ ↦ by simp [X]
  refine ⟨X, hpsd, hlmax, by norm_num, ?_⟩
  have hμ : (1 : ℝ) * ((1 : ℝ)⁻¹ • ∑ i : Fin 1, X i).lambdaMax = 1 := by
    simp [X]
  rw [hμ]
  have hprob : (uniformSubsetMeasure (Fin 1) 1).real
      {S | (∑ i ∈ S, X i).lambdaMax ≤ (1 + 3) * 1} = 1 := by
    have hsing := uniformSubsetMeasure_real_singleton (N := 1) (n := 1) (S₀ := {0}) (by decide)
    have hmem : ({0} : Finset (Fin 1)) ∈
        {S | (∑ i ∈ S, X i).lambdaMax ≤ (1 + 3) * 1} := by
      simp only [Set.mem_ofPred_eq, Finset.sum_singleton, X, Matrix.lambdaMax_one]
      norm_num
    have hle1 : (1 : ℝ) ≤ (uniformSubsetMeasure (Fin 1) 1).real
        {S | (∑ i ∈ S, X i).lambdaMax ≤ (1 + 3) * 1} := by
      calc (1 : ℝ) = ((1 : ℕ).choose 1 : ℝ)⁻¹ := by norm_num
        _ = (uniformSubsetMeasure (Fin 1) 1).real {({0} : Finset (Fin 1))} := hsing.symm
        _ ≤ _ := by
          have := isProbabilityMeasure_uniformSubsetMeasure
            (U := Fin 1) (by decide : 1 ≤ Fintype.card (Fin 1))
          exact measureReal_mono (Set.singleton_subset_iff.mpr hmem)
    have := isProbabilityMeasure_uniformSubsetMeasure
      (U := Fin 1) (by decide : 1 ≤ Fintype.card (Fin 1))
    exact le_antisymm measureReal_le_one hle1
  rw [hprob]
  have hexp : Real.exp (-(3 : ℝ) ^ 2 * 1 / (4 * 1)) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- **Disproof of `lem:matrix_chernoff` quadratic exponent for `δ ≥ 0` even after fixing `≤` to
`≥`**: at `N = 100, ℓ = 2, k = 1, D = 1, δ = 49` with `X i = 1` for `i < 2` and `0` otherwise
(`μ_max = 1/25`), `S = {0, 1}` gives probability `≥ 1 / 4950`, whereas
`k * exp (-δ² μ_max / (4D)) = exp (-2401 / 100) < 1 / 4950`. -/
theorem not_lem_matrix_chernoff_literal_tail :
    ∃ (X : Fin 100 → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ i, (X i).PosSemidef) ∧ (∀ i, (X i).lambdaMax ≤ (1 : ℝ)) ∧
      let μ_max : ℝ := (2 : ℝ) * ((100 : ℝ)⁻¹ • ∑ i : Fin 100, X i).lambdaMax
      (0 : ℝ) ≤ (49 : ℝ) ∧
      (1 : ℝ) * Real.exp (-(49 : ℝ) ^ 2 * μ_max / (4 * 1)) <
        (uniformSubsetMeasure (Fin 100) 2).real
          {S | (1 + (49 : ℝ)) * μ_max ≤ (∑ i ∈ S, X i).lambdaMax} := by
  let X : Fin 100 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i.1 < 2 then 1 else 0
  have hpsd : ∀ i, (X i).PosSemidef := fun i ↦ by
    dsimp only [X]; split_ifs
    · exact Matrix.PosDef.one.posSemidef
    · exact Matrix.PosSemidef.zero
  have hlmax : ∀ i, (X i).lambdaMax ≤ (1 : ℝ) := fun i ↦ by
    dsimp only [X]; split_ifs <;> simp
  have hsumX : ∑ i : Fin 100, X i = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hflt : (Finset.univ.filter fun i : Fin 100 ↦ i.1 < 2) = {0, 1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      change i.1 < 2 ↔ i.1 = 0 ∨ i.1 = 1
      omega
    have hsum : ∑ i : Fin 100, X i =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin 100 ↦ i.1 < 2), (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [X]
      rw [← Finset.sum_filter]
    rw [hsum, hflt, Finset.sum_pair (by decide), two_smul]
  have hμ : (2 : ℝ) * ((100 : ℝ)⁻¹ • ∑ i : Fin 100, X i).lambdaMax = 1 / 25 := by
    rw [hsumX, smul_smul]
    have hsm : (((100 : ℝ)⁻¹ * 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).lambdaMax = 1 / 50 := by
      rw [Matrix.isSymm_one.lambdaMax_smul (by norm_num), Matrix.lambdaMax_one]
      norm_num
    rw [hsm]; norm_num
  refine ⟨X, hpsd, hlmax, by norm_num, ?_⟩
  rw [hμ]
  let S₀ : Finset (Fin 100) := {0, 1}
  have hS₀_supp : S₀ ∈ (Finset.univ : Finset (Fin 100)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (by decide)⟩
  have hS₀_mem : S₀ ∈ {S | (1 + (49 : ℝ)) * (1 / 25) ≤ (∑ i ∈ S, X i).lambdaMax} := by
    simp only [Set.mem_ofPred_eq, S₀, Finset.sum_pair (by decide : (0 : Fin 100) ≠ 1)]
    have hx0 : X 0 = 1 := by simp [X]
    have hx1 : X 1 = 1 := by simp [X]
    rw [hx0, hx1, ← two_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ),
      Matrix.isSymm_one.lambdaMax_smul (by norm_num), Matrix.lambdaMax_one]
    norm_num
  have hprob_ge : (1 / 4950 : ℝ) ≤ (uniformSubsetMeasure (Fin 100) 2).real
      {S | (1 + (49 : ℝ)) * (1 / 25) ≤ (∑ i ∈ S, X i).lambdaMax} := by
    have hsing := uniformSubsetMeasure_real_singleton (N := 100) (n := 2) hS₀_supp
    have hch : (Nat.choose 100 2 : ℝ) = 4950 := by norm_num [Nat.choose]
    have hmon := uniformSubsetMeasure_mono_on_support (N := 100) (n := 2) (by decide)
      (s := {S₀}) (t := {S | (1 + (49 : ℝ)) * (1 / 25) ≤ (∑ i ∈ S, X i).lambdaMax})
      (fun S ⟨h1, _⟩ ↦ by rcases Set.mem_singleton_iff.mp h1; exact hS₀_mem)
    rw [hsing, hch, ← one_div (4950 : ℝ)] at hmon
    exact hmon
  have hexp_lt : (1 : ℝ) * Real.exp (-(49 : ℝ) ^ 2 * (1 / 25) / (4 * 1)) < 1 / 4950 := by
    rw [one_mul, show -(49 : ℝ) ^ 2 * (1 / 25) / (4 * 1) = -(2401 / 100 : ℝ) by norm_num,
      Real.exp_neg, one_div (4950 : ℝ), inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
    have h2e : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hpow : (4950 : ℝ) < (Real.exp 1) ^ 13 := by
      have h8192 : (4950 : ℝ) < (2 : ℝ) ^ 13 := by norm_num
      exact h8192.trans (pow_lt_pow_left₀ h2e (by norm_num) (by norm_num))
    rw [← Real.exp_nat_mul] at hpow
    exact hpow.trans_le (Real.exp_le_exp.mpr (by norm_num))
  exact hexp_lt.trans_le hprob_ge

/-- **Disproof of literal Lemma `\label{lem:matrix_ineq}`**
(`Stochastic_Cutting_Planes.tex:885-890`): for `N = 2, n = 1, k = 1, γ = 1` and `V = 0`, the
deterministic regularization difference `(I_1 / (nγ))⁻¹ - (I_1 / (Nγ))⁻¹ = -I_1` has norm `1` on
every subset `S`, violating the `√(H log(1/ε) / n)` bound for every `H : ℝ` as `ε → 1⁻`. -/
theorem not_lem_matrix_ineq_literal :
    let V : Matrix (Fin 2) (Fin 1) ℝ := 0
    ∀ H : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (uniformSubsetMeasure (Fin 2) 1).real
        {S | ‖(((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
              (1 : ℝ)⁻¹ • ∑ i ∈ S, Matrix.vecMulVec (V i) (V i))⁻¹ -
            (((2 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
              (2 : ℝ)⁻¹ • ∑ j : Fin 2, Matrix.vecMulVec (V j) (V j))⁻¹‖ ≤
          Real.sqrt (H * Real.log (1 / ε) / (1 : ℝ))} < 1 - ε := by
  intro V H
  let ε : ℝ := Real.exp (-(1 / (2 * (|H| + 1))))
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  refine ⟨ε, hε0, hε1, ?_⟩
  have hrad : Real.sqrt (H * Real.log (1 / ε) / (1 : ℝ)) < 1 := by
    have hlog : Real.log (1 / ε) = 1 / (2 * (|H| + 1)) := by
      rw [one_div, Real.log_inv, Real.log_exp]; ring
    rw [div_one, hlog]
    have hle : H * (1 / (2 * (|H| + 1))) ≤ |H| / (2 * (|H| + 1)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_abs_self H) (by positivity)
    have hlt : |H| / (2 * (|H| + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [abs_nonneg H]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
  have hinv_one : (((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = 1 := by simp
  have hinv_two : (((2 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
      show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, one_smul]
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [Matrix.PosDef.one.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact Matrix.IsHermitian.maxEigenvalue_one
  have hdiff_norm : ∀ S : Finset (Fin 2),
      ‖(((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          (1 : ℝ)⁻¹ • ∑ i ∈ S, Matrix.vecMulVec (V i) (V i))⁻¹ -
        (((2 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          (2 : ℝ)⁻¹ • ∑ j : Fin 2, Matrix.vecMulVec (V j) (V j))⁻¹‖ = 1 := fun S ↦ by
    have hV0 : ∀ i : Fin 2, Matrix.vecMulVec (V i) (V i) = 0 := fun i ↦ by
      ext a b; simp [V, Matrix.vecMulVec]
    simp only [hV0, Finset.sum_const_zero, smul_zero, add_zero, hinv_one, hinv_two,
      show (1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 : ℝ) • 1 = -(1 : Matrix (Fin 1) (Fin 1) ℝ) by
        rw [two_smul]; abel,
      norm_neg, hnorm1]
  have hzero : (uniformSubsetMeasure (Fin 2) 1).real
      {S | ‖(((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
            (1 : ℝ)⁻¹ • ∑ i ∈ S, Matrix.vecMulVec (V i) (V i))⁻¹ -
          (((2 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
            (2 : ℝ)⁻¹ • ∑ j : Fin 2, Matrix.vecMulVec (V j) (V j))⁻¹‖ ≤
        Real.sqrt (H * Real.log (1 / ε) / (1 : ℝ))} = 0 := by
    refine uniformSubsetMeasure_two_one_zero_of fun i hle ↦ ?_
    rw [hdiff_norm {i}] at hle
    linarith
  rw [hzero]
  linarith

/-- **Unbounded-`N` refutation of `\label{lem:matrix_ineq}` even with `log (2 / ε)`**:
for `V = 0, k = 1, γ = 1, n = 1` and varying `N`, the norm of the regularization mismatch equals
`N - 1`, so no constant `H` independent of `N` can satisfy the bound even at `ε = 1 / 2`. -/
theorem not_lem_matrix_ineq_unbounded_N :
    ∀ H : ℝ, ∃ N : ℕ, 1 ≤ N ∧
      let V : Matrix (Fin N) (Fin 1) ℝ := 0
      (uniformSubsetMeasure (Fin N) 1).real
        {S | ‖(((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
              (1 : ℝ)⁻¹ • ∑ i ∈ S, Matrix.vecMulVec (V i) (V i))⁻¹ -
            (((N : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
              (N : ℝ)⁻¹ • ∑ j : Fin N, Matrix.vecMulVec (V j) (V j))⁻¹‖ ≤
          Real.sqrt (H * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℝ))} < 1 - (1 / 2 : ℝ) := by
  intro H
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (Real.sqrt (H * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℝ)) + 2)
  have hN1 : 1 ≤ N := by
    have hnn : 0 ≤ Real.sqrt (H * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℝ)) := Real.sqrt_nonneg _
    have hgt : (2 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hgt.le.trans' (by norm_num : (1 : ℝ) ≤ 2)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨N, hN1, ?_⟩
  intro V
  have hinv_one : (((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = 1 := by simp
  have hinv_N : (((N : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (N : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
      inv_mul_cancel₀ hN_ne, one_smul]
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [Matrix.PosDef.one.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact Matrix.IsHermitian.maxEigenvalue_one
  have hdiff_norm : ∀ S : Finset (Fin N),
      ‖(((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          (1 : ℝ)⁻¹ • ∑ i ∈ S, Matrix.vecMulVec (V i) (V i))⁻¹ -
        (((N : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          (N : ℝ)⁻¹ • ∑ j : Fin N, Matrix.vecMulVec (V j) (V j))⁻¹‖ = (N : ℝ) - 1 := fun S ↦ by
    have hV0 : ∀ i : Fin N, Matrix.vecMulVec (V i) (V i) = 0 := fun i ↦ by
      ext a b; simp [V, Matrix.vecMulVec]
    simp only [hV0, Finset.sum_const_zero, smul_zero, add_zero, hinv_one, hinv_N]
    have hsub : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (N : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        -((N : ℝ) - 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [neg_smul, sub_smul, one_smul]; abel
    have hN1_r : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hN1_r, hnorm1, mul_one]
  have hdisj : {S : Finset (Fin N) |
      ‖(((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
            (1 : ℝ)⁻¹ • ∑ i ∈ S, Matrix.vecMulVec (V i) (V i))⁻¹ -
          (((N : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
            (N : ℝ)⁻¹ • ∑ j : Fin N, Matrix.vecMulVec (V j) (V j))⁻¹‖ ≤
        Real.sqrt (H * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℝ))} ∩
      ((Finset.univ : Finset (Fin N)).powersetCard 1 : Set (Finset (Fin N))) = ∅ := by
    ext S
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hdiff_norm S, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hle _
    linarith
  rw [uniformSubsetMeasure_empty_on_support_zero hN1 hdisj]
  norm_num

/-- **Full-rank refutation of `\label{lem:matrix_ineq}` even with `log (2 / ε)`**:
for `k = 1, γ = 1, n = 1` and `V : Matrix (Fin N) (Fin 1) ℝ := fun _ _ ↦ (N : ℝ)⁻¹` (which has
full column rank `1`, i.e., `Vᵀ * V ≠ 0` and `(Vᵀ * V).PosDef`, with bounded entries
`∀ i j, |V i j| ≤ 1`), `Vᵀ * V / N = (N : ℝ)⁻² • 1` and `V_Sᵀ * V_S / 1 = (N : ℝ)⁻² • 1` on
every singleton `S`, so the difference of inverses has norm `N² / (N + 1) - N² / (N² + 1) ≥
N / 2 - 1` (`N ≥ 2`), contradicting any `N`-independent `H` at `ε = 1 / 2`. -/
theorem not_lem_matrix_ineq_full_rank :
    ∀ H : ℝ, ∃ N : ℕ, 1 ≤ N ∧
      let V : Matrix (Fin N) (Fin 1) ℝ := fun _ _ ↦ (N : ℝ)⁻¹
      Vᵀ * V ≠ 0 ∧ (Vᵀ * V).PosDef ∧ (∀ i j, |V i j| ≤ 1) ∧
        (uniformSubsetMeasure (Fin N) 1).real
          {S | ‖(((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
                (1 : ℝ)⁻¹ • ∑ i ∈ S, Matrix.vecMulVec (V i) (V i))⁻¹ -
              (((N : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
                (N : ℝ)⁻¹ • ∑ j : Fin N, Matrix.vecMulVec (V j) (V j))⁻¹‖ ≤
            Real.sqrt (H * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℝ))} < 1 - (1 / 2 : ℝ) := by
  intro H
  let R : ℝ := Real.sqrt (H * Real.log (2 / (1 / 2 : ℝ)) / (1 : ℝ))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * R + 4)
  have hN2 : 2 ≤ N := by
    have hgt : (2 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hgt.le
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  refine ⟨N, hN1, ?_⟩
  intro V
  have hVV : Vᵀ * V = (N : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b
    fin_cases a; fin_cases b
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp only [V, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    field_simp [hN_ne]
  have hVV_ne : Vᵀ * V ≠ 0 := by
    rw [hVV]
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [hN_ne] at h00
  have hVV_pd : (Vᵀ * V).PosDef := by
    rw [hVV]
    exact Matrix.PosDef.one.smul (inv_pos.mpr hN_pos)
  have hV_bd : ∀ i j, |V i j| ≤ 1 := fun _ _ ↦ by
    simp only [V, abs_of_pos (inv_pos.mpr hN_pos)]
    exact inv_le_one_of_one_le₀ (by linarith)
  refine ⟨hVV_ne, hVV_pd, hV_bd, ?_⟩
  have hvmv : ∀ i : Fin N,
      Matrix.vecMulVec (V i) (V i) = ((N : ℝ)⁻¹ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro i; ext a b; fin_cases a; fin_cases b
    simp [V, Matrix.vecMulVec, sq]
  have hinv_smul : ∀ {c : ℝ}, c ≠ 0 →
      (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro c hc
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, mul_inv_cancel₀ hc, one_smul]
  let a : ℝ := 1 + (N : ℝ)⁻¹ ^ 2
  let b : ℝ := (N : ℝ)⁻¹ + (N : ℝ)⁻¹ ^ 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hpop : ((N : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      (N : ℝ)⁻¹ • ∑ j : Fin N, Matrix.vecMulVec (V j) (V j) =
      b • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp only [hvmv, ← Finset.sum_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, smul_smul, mul_one, ← add_smul]
    congr 1
    dsimp only [b]
    field_simp [hN_ne]
  have hsamp : ∀ i₀ : Fin N,
      ((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        (1 : ℝ)⁻¹ • ∑ i ∈ ({i₀} : Finset (Fin N)), Matrix.vecMulVec (V i) (V i) =
      a • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun i₀ ↦ by
    simp only [mul_one, inv_one, Finset.sum_singleton, hvmv, one_smul]
    rw [show a = 1 + (N : ℝ)⁻¹ ^ 2 from rfl, add_smul, one_smul]
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [Matrix.PosDef.one.posSemidef.l2_opNorm_eq_maxEigenvalue]
    exact Matrix.IsHermitian.maxEigenvalue_one
  have hab_lt : b < a := by
    have hinv_lt : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    dsimp only [a, b]
    linarith
  have hdiff_pos : 0 < b⁻¹ - a⁻¹ := sub_pos.mpr (inv_strictAnti₀ hb_pos hab_lt)
  have hdiff_norm : ∀ i₀ : Fin N,
      ‖(((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          (1 : ℝ)⁻¹ • ∑ i ∈ ({i₀} : Finset (Fin N)), Matrix.vecMulVec (V i) (V i))⁻¹ -
        (((N : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          (N : ℝ)⁻¹ • ∑ j : Fin N, Matrix.vecMulVec (V j) (V j))⁻¹‖ = b⁻¹ - a⁻¹ := fun i₀ ↦ by
    rw [hsamp i₀, hpop, hinv_smul ha_pos.ne', hinv_smul hb_pos.ne', ← sub_smul, norm_smul,
      Real.norm_eq_abs, hnorm1, mul_one, abs_sub_comm, abs_of_pos hdiff_pos]
  have hb_inv_eq : b⁻¹ = (N : ℝ) ^ 2 / ((N : ℝ) + 1) := by
    dsimp only [b]
    field_simp [hN_ne]
  have ha_inv_eq : a⁻¹ = (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 + 1) := by
    dsimp only [a]
    field_simp [hN_ne]
  have hb_ge : (N : ℝ) / 2 ≤ b⁻¹ := by
    rw [hb_inv_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have ha_le : a⁻¹ ≤ 1 := by
    rw [ha_inv_eq, div_le_one (by positivity)]
    linarith
  have hR_lt : R < b⁻¹ - a⁻¹ := by linarith
  have hdisj : {S : Finset (Fin N) |
      ‖(((1 : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
            (1 : ℝ)⁻¹ • ∑ i ∈ S, Matrix.vecMulVec (V i) (V i))⁻¹ -
          (((N : ℝ) * 1)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
            (N : ℝ)⁻¹ • ∑ j : Fin N, Matrix.vecMulVec (V j) (V j))⁻¹‖ ≤
        R} ∩
      ((Finset.univ : Finset (Fin N)).powersetCard 1 : Set (Finset (Fin N))) = ∅ := by
    ext S
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hle hS
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
    rw [hdiff_norm i₀] at hle
    linarith
  rw [uniformSubsetMeasure_empty_on_support_zero hN1 hdisj]
  norm_num

end Refutations

end Papers.arxiv_2103_02506

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Yuan Huang, Richard Kueng, John
   Preskill, "Efficient estimation of Pauli observables by derandomization", arXiv:2103.07510,
   https://arxiv.org/abs/2103.07510, DOI: https://doi.org/10.1103/PhysRevLett.127.030503.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07510.Concentration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Pauli Measurements and Sample Complexity (Section 3, Theorem 1)

This module formalizes Section 3 (`\label{sec:random}`) of Huang, Kueng, and Preskill,
*Efficient estimation of Pauli observables by derandomization* (`arXiv:2103.07510`), including
the hitting probability `Pr_p[o ⊳ p] = 1 / 3^{w(o)}`, expected hitting count
`𝔼_P[h(o; P)] = M / 3^{w(o)}`, the exact expected confidence bound formula (Eq. (5),
`\label{eq:expected-confidence-bound}`), and Theorem 1 (`\label{thm:randomized}`).

## Main definitions

* `Papers.«arxiv-2103.07510».uniformMeasurementDist`: uniform distribution over the `3^n`
  single-shot $n$-qubit Pauli measurements.
* `Papers.«arxiv-2103.07510».uniformProtocolDist`: uniform distribution over `M` independent
  $n$-qubit Pauli measurements.
* `Papers.«arxiv-2103.07510».expectedConfBound`: expected confidence bound
  `𝔼_P[Conf_ε(O; P)]` over uniformly random Pauli measurements `P`.
* `Papers.«arxiv-2103.07510».randomizedExperiment`: joint PMF of drawing `M` uniformly random
  Pauli measurements `P` and collecting the `M` quantum measurement outcome strings `Q` on `ρ`.

## Main results

* `Papers.«arxiv-2103.07510».prob_uniform_hits`: `Pr_p[o ⊳ p] = 3^{-w(o)}` (Section 3, line 187).
* `Papers.«arxiv-2103.07510».expect_hittingCount_uniform`: `𝔼_P[h(o; P)] = M / 3^{w(o)}`
  (Section 3, line 189).
* `Papers.«arxiv-2103.07510».expectedConfBound_eq`:
  `𝔼_P[Conf_ε(O; P)] = ∑_ℓ (1 - ν / 3^{w(o_ℓ)})^M` (Eq. (5),
  `\label{eq:expected-confidence-bound}`).
* `Papers.«arxiv-2103.07510».expectedConfBound_le_mul_exp` and
  `Papers.«arxiv-2103.07510».expectedConfBound_le_half_delta`: exponential upper bound and
  measurement-budget threshold `M ≥ 4 log(2L / δ) max_ℓ 3^{w(o_ℓ)} / ε²`.
* `Papers.«arxiv-2103.07510».randomized_pauli_estimation_guarantee`: Theorem 1
  (`\label{thm:randomized}`), proving that `M ≥ 4 log(2L / δ) max_ℓ 3^{w(o_ℓ)} / ε²` randomized
  Pauli measurements jointly estimate all `L` Pauli expectation values to additive error `ε` with
  probability at least `1 - δ`.
-/

public section

namespace Papers.arxiv_2103_07510

open Finset Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators

/-! ### Uniform random Pauli measurement distributions -/

/-- Uniform distribution over the `3^n` $n$-qubit Pauli measurements `{X, Y, Z}^n`. -/
noncomputable def uniformMeasurementDist (n : ℕ) : PMF (PauliMeasurement n) :=
  uniformOfFintype (PauliMeasurement n)

/-- Uniform distribution over `M` independent $n$-qubit Pauli measurements
`Fin M → {X, Y, Z}^n`. -/
noncomputable def uniformProtocolDist (n M : ℕ) : PMF (Fin M → PauliMeasurement n) :=
  uniformOfFintype (Fin M → PauliMeasurement n)

theorem uniformMeasurementDist_toReal (n : ℕ) (p : PauliMeasurement n) :
    (uniformMeasurementDist n p).toReal = ((3 : ℝ) ^ n)⁻¹ := by
  simp [uniformMeasurementDist, uniformOfFintype_apply]

theorem uniformProtocolDist_toReal (n M : ℕ) (P : Fin M → PauliMeasurement n) :
    (uniformProtocolDist n M P).toReal = (((3 : ℝ) ^ n)⁻¹) ^ M := by
  simp [uniformProtocolDist, uniformOfFintype_apply, inv_pow]

theorem uniformProtocolDist_eq_pi (n M : ℕ) :
    uniformProtocolDist n M = pi (fun _ : Fin M ↦ uniformMeasurementDist n) := by
  rw [uniformProtocolDist, uniformMeasurementDist, pi_uniformOfFintype]

theorem mem_support_uniformProtocolDist (n M : ℕ) (P : Fin M → PauliMeasurement n) :
    P ∈ (uniformProtocolDist n M).support := by
  simp [uniformProtocolDist, PMF.mem_support_iff, uniformOfFintype_apply]

/-! ### Hitting probability, expected hitting count, and expected confidence bound -/

/-- Sum of `1{o ⊳ p}` over all `3^n` Pauli measurements divided by `3^n` equals `3^{-w(o)}`. -/
theorem expect_hitIndicator_uniform {n : ℕ} (o : PauliObservable n) :
    ∑ p : PauliMeasurement n, (uniformMeasurementDist n p).toReal * o.hitIndicator p =
      ((3 : ℝ) ^ o.weight)⁻¹ := by
  simp_rw [uniformMeasurementDist_toReal, PauliObservable.hitIndicator_eq_prod]
  have hinv : ((3 : ℝ) ^ n)⁻¹ = ∏ _j : Fin n, (3 : ℝ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  simp_rw [hinv, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (j : Fin n) (b : PauliBasis) ↦ (3 : ℝ)⁻¹ * (o j).hitIndicator b]
  have hfactor : ∀ j : Fin n,
      ∑ b : PauliBasis, (3 : ℝ)⁻¹ * (o j).hitIndicator b =
        if o j ≠ .I then (3 : ℝ)⁻¹ else 1 := by
    intro j
    rw [← Finset.mul_sum, SinglePauli.sum_hitIndicator]
    by_cases h : o j = .I <;> simp [h]
  simp_rw [hfactor, ← Finset.prod_filter, ← PauliObservable.support_eq_filter,
    Finset.prod_const, inv_pow, ← PauliObservable.weight_eq_card_support]

/-- **Single-measurement hitting probability** (Section 3, line 187):
`Pr_p[o ⊳ p] = 1 / 3^{w(o)}`. -/
theorem prob_uniform_hits {n : ℕ} (o : PauliObservable n) :
    ((uniformMeasurementDist n).toOuterMeasure {p | o.hits p}).toReal =
      ((3 : ℝ) ^ o.weight)⁻¹ := by
  rw [toOuterMeasure_toReal_eq_sum_ite]
  simpa only [Set.mem_ofPred_eq, ← PauliObservable.hitIndicator_eq_ite] using
    expect_hitIndicator_uniform o

/-- **Expected hitting count** (Section 3, line 189):
`𝔼_P[h(o; P)] = M / 3^{w(o)}`. -/
theorem expect_hittingCount_uniform {n M : ℕ} (o : PauliObservable n) :
    ∑ P : Fin M → PauliMeasurement n,
        (uniformProtocolDist n M P).toReal * (hittingCount o P : ℝ) =
      (M : ℝ) / (3 : ℝ) ^ o.weight := by
  simp_rw [natCast_hittingCount]
  rw [uniformProtocolDist_eq_pi, sum_pi_mul_sum]
  simp_rw [expect_hitIndicator_uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_eq_mul_inv]

/-- Expected confidence bound `𝔼_P[Conf_ε(O; P)]` over `M` independent uniformly random
$n$-qubit Pauli measurements. -/
noncomputable def expectedConfBound {n L : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n)
    (M : ℕ) : ℝ :=
  ∑ P : Fin M → PauliMeasurement n, (uniformProtocolDist n M P).toReal * confBound ε O P

theorem expectedConfBound_eq_sum {n L : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n) (M : ℕ) :
    expectedConfBound ε O M =
      ∑ P : Fin M → PauliMeasurement n, (uniformProtocolDist n M P).toReal * confBound ε O P := by
  rfl

/-- **Expected confidence bound formula** (Section 3, Eq. (5),
`\label{eq:expected-confidence-bound}`):
`𝔼_P[Conf_ε(O; P)] = ∑_{ℓ=1}^L (1 - ν / 3^{w(o_ℓ)})^M`, where `ν = 1 - exp(-ε² / 2)`. -/
theorem expectedConfBound_eq {n L : ℕ} (ε : ℝ) (O : Fin L → PauliObservable n) (M : ℕ) :
    expectedConfBound ε O M =
      ∑ l : Fin L, (1 - nuParam ε / (3 : ℝ) ^ (O l).weight) ^ M := by
  rw [expectedConfBound_eq_sum]
  simp_rw [confBound_eq_sum_prod_one_sub_nu, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hprod : ∀ P : Fin M → PauliMeasurement n,
      (uniformProtocolDist n M P).toReal *
          ∏ m : Fin M, (1 - nuParam ε * (O l).hitIndicator (P m)) =
        ∏ m : Fin M,
          (uniformMeasurementDist n (P m)).toReal *
            (1 - nuParam ε * (O l).hitIndicator (P m)) := by
    intro P
    rw [uniformProtocolDist_toReal, Finset.prod_mul_distrib]
    congr 1
    simp_rw [uniformMeasurementDist_toReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (_ : Fin M) (p : PauliMeasurement n) ↦
    (uniformMeasurementDist n p).toReal * (1 - nuParam ε * (O l).hitIndicator p)]
  have hsingle :
      ∑ p : PauliMeasurement n,
          (uniformMeasurementDist n p).toReal * (1 - nuParam ε * (O l).hitIndicator p) =
        1 - nuParam ε / (3 : ℝ) ^ (O l).weight := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal, ← mul_assoc,
      mul_comm _ (nuParam ε), mul_assoc, ← Finset.mul_sum, expect_hitIndicator_uniform,
      div_eq_mul_inv]
  simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exponential upper bound on the expected confidence bound (Section 3, line 194, and
Appendix A.1, line 532): for `ε² ≤ 2` (in particular all `ε ∈ (0, 1]`),
`𝔼_P[Conf_ε(O; P)] ≤ L exp(-ε² M / (4 * 3^{max_ℓ w(o_ℓ)}))`. -/
theorem expectedConfBound_le_mul_exp {n L : ℕ} {ε : ℝ} (hε : ε ^ 2 ≤ 2)
    (O : Fin L → PauliObservable n) (M : ℕ) :
    expectedConfBound ε O M ≤
      (L : ℝ) * Real.exp (-(ε ^ 2 * (M : ℝ)) / (4 * (3 : ℝ) ^ maxWeight O)) := by
  rw [expectedConfBound_eq]
  calc
    ∑ l : Fin L, (1 - nuParam ε / (3 : ℝ) ^ (O l).weight) ^ M
      ≤ ∑ _l : Fin L, Real.exp (-(ε ^ 2 * (M : ℝ)) / (4 * (3 : ℝ) ^ maxWeight O)) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (O l).weight := by positivity
        have h3_ge_one : (1 : ℝ) ≤ (3 : ℝ) ^ (O l).weight :=
          one_le_pow₀ (by norm_num)
        have h3_le : (3 : ℝ) ^ (O l).weight ≤ (3 : ℝ) ^ maxWeight O :=
          pow_le_pow_right₀ (by norm_num) (weight_le_maxWeight O l)
        have hbase_nonneg : 0 ≤ 1 - nuParam ε / (3 : ℝ) ^ (O l).weight := by
          have hdiv_le : nuParam ε / (3 : ℝ) ^ (O l).weight ≤ 1 := by
            rw [div_le_one h3_pos]
            exact (nuParam_lt_one ε).le.trans h3_ge_one
          linarith
        have hstep :
            ε ^ 2 / (4 * (3 : ℝ) ^ maxWeight O) ≤ nuParam ε / (3 : ℝ) ^ (O l).weight := by
          calc
            ε ^ 2 / (4 * (3 : ℝ) ^ maxWeight O)
              = (ε ^ 2 / 4) / (3 : ℝ) ^ maxWeight O := by ring
            _ ≤ nuParam ε / (3 : ℝ) ^ maxWeight O := by
                gcongr
                exact quarter_sq_le_nuParam hε
            _ ≤ nuParam ε / (3 : ℝ) ^ (O l).weight := by
                gcongr
                exact nuParam_nonneg ε
        have hbase_le :
            1 - nuParam ε / (3 : ℝ) ^ (O l).weight ≤
              Real.exp (-(ε ^ 2 / (4 * (3 : ℝ) ^ maxWeight O))) := by
          have hexp := Real.add_one_le_exp (-(ε ^ 2 / (4 * (3 : ℝ) ^ maxWeight O)))
          linarith
        calc
          (1 - nuParam ε / (3 : ℝ) ^ (O l).weight) ^ M
            ≤ (Real.exp (-(ε ^ 2 / (4 * (3 : ℝ) ^ maxWeight O)))) ^ M :=
              pow_le_pow_left₀ hbase_nonneg hbase_le M
          _ = Real.exp ((M : ℝ) * -(ε ^ 2 / (4 * (3 : ℝ) ^ maxWeight O))) :=
              (Real.exp_nat_mul _ M).symm
          _ = Real.exp (-(ε ^ 2 * (M : ℝ)) / (4 * (3 : ℝ) ^ maxWeight O)) := by
              congr 1; ring
    _ = (L : ℝ) * Real.exp (-(ε ^ 2 * (M : ℝ)) / (4 * (3 : ℝ) ^ maxWeight O)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Measurement budget threshold (Appendix A.1, line 532): if `L ≥ 1`, `0 < ε`, `ε² ≤ 2`,
`0 < δ`, and `M ≥ 4 log(2L / δ) * 3^{max_ℓ w(o_ℓ)} / ε²`, then `𝔼_P[Conf_ε(O; P)] ≤ δ / 2`. -/
theorem expectedConfBound_le_half_delta {n L M : ℕ} (hL : 0 < L)
    (O : Fin L → PauliObservable n) {ε δ : ℝ} (hε0 : 0 < ε) (hε2 : ε ^ 2 ≤ 2) (hδ : 0 < δ)
    (hM : 4 * Real.log (2 * (L : ℝ) / δ) * (3 : ℝ) ^ maxWeight O / ε ^ 2 ≤ (M : ℝ)) :
    expectedConfBound ε O M ≤ δ / 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hden_pos : (0 : ℝ) < 4 * (3 : ℝ) ^ maxWeight O := by positivity
  have hεsq_pos : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε0
  have hexp_le :
      Real.log (2 * (L : ℝ) / δ) ≤ ε ^ 2 * (M : ℝ) / (4 * (3 : ℝ) ^ maxWeight O) := by
    rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hM hεsq_pos.le
    rw [mul_div_cancel₀ _ hεsq_pos.ne'] at hmul
    linarith
  have hneg : -(ε ^ 2 * (M : ℝ)) / (4 * (3 : ℝ) ^ maxWeight O) ≤
      -Real.log (2 * (L : ℝ) / δ) := by
    have : -(ε ^ 2 * (M : ℝ)) / (4 * (3 : ℝ) ^ maxWeight O) =
        -(ε ^ 2 * (M : ℝ) / (4 * (3 : ℝ) ^ maxWeight O)) := by ring
    linarith
  calc
    expectedConfBound ε O M
      ≤ (L : ℝ) * Real.exp (-(ε ^ 2 * (M : ℝ)) / (4 * (3 : ℝ) ^ maxWeight O)) :=
        expectedConfBound_le_mul_exp hε2 O M
    _ ≤ (L : ℝ) * Real.exp (-Real.log (2 * (L : ℝ) / δ)) := by
        gcongr
    _ = (L : ℝ) * (2 * (L : ℝ) / δ)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = δ / 2 := by
        field_simp

/-! ### Joint randomized Pauli measurement experiment and Theorem 1 -/

/-- Joint outcome distribution of the randomized Pauli measurement protocol: sample `M`
independent uniformly random $n$-qubit Pauli measurements `P`, then perform them on `M`
independent copies of the density matrix `ρ` to obtain outcome strings `Q`. -/
noncomputable def randomizedExperiment {n : ℕ} (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (M : ℕ) : PMF ((Fin M → PauliMeasurement n) × (Fin M → Fin n → Bool)) :=
  (uniformProtocolDist n M).bind fun P ↦ (measurementDist ρ hρ P).map (P, ·)

/-- General success-probability lower bound for the randomized measurement protocol:
`Pr_{P, Q}[∀ ℓ, |ω̂_ℓ(P, Q) - tr(O_{o_ℓ} ρ)| ≤ ε] ≥ 1 - 2 𝔼_P[Conf_ε(O; P)]`. -/
theorem randomized_pauli_estimation_prob_ge {n L M : ℕ} (ρ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) (O : Fin L → PauliObservable n) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - 2 * expectedConfBound ε O M ≤
      ((randomizedExperiment ρ hρ M).toOuterMeasure
        {PQ | ∀ l : Fin L,
          |empiricalMean (O l) PQ.1 PQ.2 - pauliExpectation (O l) ρ| ≤ ε}).toReal := by
  let good : Set ((Fin M → PauliMeasurement n) × (Fin M → Fin n → Bool)) :=
    {PQ | ∀ l : Fin L, |empiricalMean (O l) PQ.1 PQ.2 - pauliExpectation (O l) ρ| ≤ ε}
  let bad : Set ((Fin M → PauliMeasurement n) × (Fin M → Fin n → Bool)) :=
    {PQ | ∃ l : Fin L, ε ≤ |empiricalMean (O l) PQ.1 PQ.2 - pauliExpectation (O l) ρ|}
  have hsub : goodᶜ ⊆ bad := by
    intro PQ hPQ
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hPQ
    obtain ⟨l, hl⟩ := hPQ
    exact ⟨l, hl.le⟩
  have hbad_le : ((randomizedExperiment ρ hρ M).toOuterMeasure bad).toReal ≤
      2 * expectedConfBound ε O M := by
    rw [randomizedExperiment, toOuterMeasure_bind_toReal, expectedConfBound_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ ↦ ?_
    have hmap : ((measurementDist ρ hρ P).map (P, ·)).toOuterMeasure bad =
        (measurementDist ρ hρ P).toOuterMeasure
          {Q | ∃ l : Fin L, ε ≤ |empiricalMean (O l) P Q - pauliExpectation (O l) ρ|} := by
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmap, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (prob_exists_abs_empiricalMean_sub_ge_le ρ hρ O P hε)
      ENNReal.toReal_nonneg
  have hcompl_le : ((randomizedExperiment ρ hρ M).toOuterMeasure goodᶜ).toReal ≤
      ((randomizedExperiment ρ hρ M).toOuterMeasure bad).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := (randomizedExperiment ρ hρ M).toOuterMeasure) hsub)
  have hsum := toOuterMeasure_toReal_add_compl (randomizedExperiment ρ hρ M) good
  linarith

/-- **Theorem 1 (Randomized Pauli measurements)** (`\label{thm:randomized}`, Section 3,
lines 202–204, citing Evans et al. 2019, Theorem 3):
given `L ≥ 1` Pauli observables, accuracy `ε` with `0 < ε` and `ε² ≤ 2` (in particular
`ε ∈ (0, 1)`), confidence parameter `δ > 0`, and measurement budget
`M ≥ 4 log(2L / δ) max_ℓ 3^{w(o_ℓ)} / ε²`, the empirical averages obtained from `M` uniformly
random Pauli measurements jointly estimate all `L` Pauli expectation values `tr(O_{o_ℓ} ρ)`
within additive error `ε` with probability at least `1 - δ`. -/
theorem randomized_pauli_estimation_guarantee {n L M : ℕ} (hL : 0 < L) (ρ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) (O : Fin L → PauliObservable n) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε2 : ε ^ 2 ≤ 2) (hδ : 0 < δ)
    (hM : 4 * Real.log (2 * (L : ℝ) / δ) * (3 : ℝ) ^ maxWeight O / ε ^ 2 ≤ (M : ℝ)) :
    1 - δ ≤ ((randomizedExperiment ρ hρ M).toOuterMeasure
      {PQ | ∀ l : Fin L,
        |empiricalMean (O l) PQ.1 PQ.2 - pauliExpectation (O l) ρ| ≤ ε}).toReal := by
  have h1 := randomized_pauli_estimation_prob_ge (M := M) ρ hρ O hε0.le
  have h2 := expectedConfBound_le_half_delta hL O hε0 hε2 hδ hM
  linarith

end Papers.arxiv_2103_07510

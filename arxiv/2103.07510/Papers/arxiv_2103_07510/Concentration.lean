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

public import Papers.arxiv_2103_07510.Measurement

import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Inequalities and Confidence Bound (Lemma 1 & Appendix B.1)

This module proves the Hoeffding concentration inequality and confidence bound of Huang, Kueng,
and Preskill, *Efficient estimation of Pauli observables by derandomization* (`arXiv:2103.07510`),
Section 2 (Lemma 1, `\label{lem:statistics}`, Eq. (3)–(4)) and Appendix B.1 (Eq. (601)–(629)).

## Main results

* `Papers.«arxiv-2103.07510».prob_abs_empiricalMean_sub_ge_le`: single-observable Hoeffding tail
  bound `Pr[|ω̂ - ω(ρ)| ≥ ε] ≤ 2 exp(-ε²/2 * h(o; P))` (Appendix B.1, Eq. (624), including
  the zero-hit case `h(o; P) = 0`).
* `Papers.«arxiv-2103.07510».prob_exists_abs_empiricalMean_sub_ge_le` and
  `Papers.«arxiv-2103.07510».prob_max_abs_empiricalMean_sub_ge_le`: Appendix B.1 Lemma
  (lines 601–607), `Pr[max_ℓ |ω̂_ℓ - ω_ℓ(ρ)| ≥ ε] ≤ 2 Conf_ε(O; P)`.
* `Papers.«arxiv-2103.07510».confidence_bound_guarantee`: Lemma 1 (`\label{lem:statistics}`),
  if `Conf_ε(O; P) ≤ δ / 2` then `Pr[∀ ℓ, |ω̂_ℓ - ω_ℓ(ρ)| ≤ ε] ≥ 1 - δ`.
* `Papers.«arxiv-2103.07510».hittingCount_pos_of_confBound_le`: whenever `Conf_ε(O; P) ≤ δ / 2`
  with `δ < 2`, every target observable is hit at least once (`h(o_ℓ; P) ≥ 1`).
-/

public section

namespace Papers.arxiv_2103_07510

open Finset Cslib.Quantum Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

private theorem toOuterMeasure_toReal_le_one {α : Type*} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal ≤ 1 := by
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one p s)

private theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤ ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    have hle := MeasureTheory.measure_union_le (μ := p.toOuterMeasure) (E a) (⋃ i ∈ t, E i)
    have htr := ENNReal.toReal_le_add hle (toOuterMeasure_ne_top p _) (toOuterMeasure_ne_top p _)
    linarith

/-- **Single-observable Hoeffding inequality** (Appendix B.1, Eq. (624) and line 627):
for any Pauli observable `o`, any measurement schedule `P`, any density matrix `ρ`, and any
`ε ≥ 0`, `Pr[|ω̂(o; P, Q) - tr(O_o ρ)| ≥ ε] ≤ 2 exp(-ε² / 2 * h(o; P))`. This holds uniformly
including the zero-hit case `h(o; P) = 0`. -/
theorem prob_abs_empiricalMean_sub_ge_le {n M : ℕ} (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (o : PauliObservable n) (P : Fin M → PauliMeasurement n) {ε : ℝ} (hε : 0 ≤ ε) :
    ((measurementDist ρ hρ P).toOuterMeasure
      {Q | ε ≤ |empiricalMean o P Q - pauliExpectation o ρ|}).toReal ≤
      2 * Real.exp (-(ε ^ 2 / 2) * (hittingCount o P : ℝ)) := by
  rcases Nat.eq_zero_or_pos (hittingCount o P) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    linarith [toOuterMeasure_toReal_le_one (measurementDist ρ hρ P)
      {Q | ε ≤ |empiricalMean o P Q - pauliExpectation o ρ|}]
  · let score : Fin M → (Fin n → Bool) → ℝ := fun m q ↦
      if o.hits (P m) then marginalSign o q else 0
    let c : Fin M → ℝ := fun m ↦ if o.hits (P m) then 2 else 0
    have hbd : HasBoundedDifferences
        (fun Q : Fin M → Fin n → Bool ↦ ∑ m : Fin M, score m (Q m)) c :=
      hasBoundedDifferences_sum fun m a b ↦ by
        dsimp only [score, c]
        by_cases hm : o.hits (P m)
        · simp only [hm, ite_true]
          calc |marginalSign o a - marginalSign o b|
              ≤ |marginalSign o a| + |marginalSign o b| := abs_sub _ _
            _ = 2 := by rw [abs_marginalSign, abs_marginalSign]; norm_num
        · simp [hm]
    have hmean :
        ∑ Q : Fin M → Fin n → Bool,
            (measurementDist ρ hρ P Q).toReal * (∑ m : Fin M, score m (Q m)) =
          (hittingCount o P : ℝ) * pauliExpectation o ρ := by
      rw [measurementDist_eq_pi, sum_pi_mul_sum (score := score)]
      have hterm : ∀ m : Fin M,
          ∑ q : Fin n → Bool, (singleMeasurementDist ρ hρ (P m) q).toReal * score m q =
            if o.hits (P m) then pauliExpectation o ρ else 0 := by
        intro m
        dsimp only [score]
        by_cases hm : o.hits (P m)
        · simp only [hm, ite_true]
          exact expect_marginalSign_of_hits ρ hρ hm
        · simp [hm]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← hittingCount_eq_card_filter]
    have hcsq : ∑ m : Fin M, c m ^ 2 = 4 * (hittingCount o P : ℝ) := by
      have hsq : ∀ m : Fin M, c m ^ 2 = if o.hits (P m) then (4 : ℝ) else 0 := fun m ↦ by
        dsimp only [c]
        by_cases hm : o.hits (P m)
        · simp [hm]; norm_num
        · simp [hm]
      simp_rw [hsq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← hittingCount_eq_card_filter]
      ring
    have hhR : (0 : ℝ) < (hittingCount o P : ℝ) := Nat.cast_pos.mpr hpos
    have hne : (hittingCount o P : ℝ) ≠ 0 := hhR.ne'
    have hevent :
        {Q : Fin M → Fin n → Bool | ε ≤ |empiricalMean o P Q - pauliExpectation o ρ|} =
          {Q | (hittingCount o P : ℝ) * ε ≤
            |(∑ m : Fin M, score m (Q m)) -
              ∑ y, (measurementDist ρ hρ P y).toReal * ∑ m : Fin M, score m (y m)|} := by
      ext Q
      simp only [Set.mem_ofPred_eq, hmean]
      have hsum : ∑ m : Fin M, score m (Q m) =
          ∑ m ∈ Finset.univ.filter (fun m ↦ o.hits (P m)), marginalSign o (Q m) := by
        simp [score, Finset.sum_filter]
      have hdiff :
          (∑ m : Fin M, score m (Q m)) - (hittingCount o P : ℝ) * pauliExpectation o ρ =
            (hittingCount o P : ℝ) * (empiricalMean o P Q - pauliExpectation o ρ) := by
        rw [empiricalMean_of_hittingCount_pos hpos, hsum]
        field_simp
      rw [hdiff, abs_mul, abs_of_pos hhR]
      exact (mul_le_mul_iff_right₀ hhR).symm
    have hmc := hbd.pi_abs_sub_mean_ge (fun m : Fin M ↦ singleMeasurementDist ρ hρ (P m))
      (ε := (hittingCount o P : ℝ) * ε) (by positivity)
    rw [hevent, measurementDist_eq_pi]
    refine hmc.trans_eq ?_
    rw [hcsq]
    congr 2
    field_simp
    ring

/-- **Appendix B.1 Lemma (union-bound concentration inequality)** (lines 601–607):
for any `M` Pauli measurements `P`, any `L` Pauli observables `O`, any $n$-qubit density
matrix `ρ`, and any `ε ≥ 0`,
`Pr[∃ ℓ, |ω̂_ℓ - ω_ℓ(ρ)| ≥ ε] ≤ 2 Conf_ε(O; P)`. -/
theorem prob_exists_abs_empiricalMean_sub_ge_le {n L M : ℕ} (ρ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) (O : Fin L → PauliObservable n) (P : Fin M → PauliMeasurement n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((measurementDist ρ hρ P).toOuterMeasure
      {Q | ∃ l : Fin L, ε ≤ |empiricalMean (O l) P Q - pauliExpectation (O l) ρ|}).toReal ≤
      2 * confBound ε O P := by
  have hunion :
      {Q : Fin M → Fin n → Bool |
          ∃ l : Fin L, ε ≤ |empiricalMean (O l) P Q - pauliExpectation (O l) ρ|} =
        ⋃ l ∈ (Finset.univ : Finset (Fin L)),
          {Q | ε ≤ |empiricalMean (O l) P Q - pauliExpectation (O l) ρ|} := by
    ext Q
    simp
  rw [hunion, confBound_eq_sum_exp, Finset.mul_sum]
  calc
    ((measurementDist ρ hρ P).toOuterMeasure
        (⋃ l ∈ (Finset.univ : Finset (Fin L)),
          {Q | ε ≤ |empiricalMean (O l) P Q - pauliExpectation (O l) ρ|})).toReal
      ≤ ∑ l : Fin L, ((measurementDist ρ hρ P).toOuterMeasure
          {Q | ε ≤ |empiricalMean (O l) P Q - pauliExpectation (O l) ρ|}).toReal :=
        toOuterMeasure_biUnion_toReal_le (measurementDist ρ hρ P) Finset.univ _
    _ ≤ ∑ l : Fin L, 2 * Real.exp (-(ε ^ 2 / 2) * (hittingCount (O l) P : ℝ)) :=
        Finset.sum_le_sum fun l _ ↦ prob_abs_empiricalMean_sub_ge_le ρ hρ (O l) P hε

/-- **Appendix B.1 Lemma (`max` formulation)** (lines 601–607): for `L > 0` (`[NeZero L]`),
`Pr[max_{1 ≤ ℓ ≤ L} |ω̂_ℓ - ω_ℓ(ρ)| ≥ ε] ≤ 2 Conf_ε(O; P)`. -/
theorem prob_max_abs_empiricalMean_sub_ge_le {n L M : ℕ} [NeZero L] (ρ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) (O : Fin L → PauliObservable n) (P : Fin M → PauliMeasurement n)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((measurementDist ρ hρ P).toOuterMeasure
      {Q | ε ≤ Finset.univ.sup' Finset.univ_nonempty
        fun l : Fin L ↦ |empiricalMean (O l) P Q - pauliExpectation (O l) ρ|}).toReal ≤
      2 * confBound ε O P := by
  have heq :
      {Q : Fin M → Fin n → Bool | ε ≤ Finset.univ.sup' Finset.univ_nonempty
          fun l : Fin L ↦ |empiricalMean (O l) P Q - pauliExpectation (O l) ρ|} =
        {Q | ∃ l : Fin L, ε ≤ |empiricalMean (O l) P Q - pauliExpectation (O l) ρ|} := by
    ext Q
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_univ, true_and]
  rw [heq]
  exact prob_exists_abs_empiricalMean_sub_ge_le ρ hρ O P hε

/-- **Lemma 1 (Confidence bound)** (`\label{lem:statistics}`, Section 2, lines 157–173):
if `Conf_ε(O; P) ≤ δ / 2` (for `ε ≥ 0`), then for every $n$-qubit density matrix `ρ`,
all `L` empirical averages simultaneously satisfy `|ω̂_ℓ - tr(O_{o_ℓ} ρ)| ≤ ε` with probability
at least `1 - δ`. (Generalizes `ε ∈ (0, 1)` and `1 - δ ∈ (0, 1)` to all `ε ≥ 0` and `δ : ℝ`.) -/
theorem confidence_bound_guarantee {n L M : ℕ} (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (O : Fin L → PauliObservable n) (P : Fin M → PauliMeasurement n)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hconf : confBound ε O P ≤ δ / 2) :
    1 - δ ≤ ((measurementDist ρ hρ P).toOuterMeasure
      {Q | ∀ l : Fin L, |empiricalMean (O l) P Q - pauliExpectation (O l) ρ| ≤ ε}).toReal := by
  let good : Set (Fin M → Fin n → Bool) :=
    {Q | ∀ l : Fin L, |empiricalMean (O l) P Q - pauliExpectation (O l) ρ| ≤ ε}
  let bad : Set (Fin M → Fin n → Bool) :=
    {Q | ∃ l : Fin L, ε ≤ |empiricalMean (O l) P Q - pauliExpectation (O l) ρ|}
  have hsub : goodᶜ ⊆ bad := by
    intro Q hQ
    simp only [good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hQ
    obtain ⟨l, hl⟩ := hQ
    exact ⟨l, hl.le⟩
  have hcompl_le : ((measurementDist ρ hρ P).toOuterMeasure goodᶜ).toReal ≤
      ((measurementDist ρ hρ P).toOuterMeasure bad).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := (measurementDist ρ hρ P).toOuterMeasure) hsub)
  have hbad : ((measurementDist ρ hρ P).toOuterMeasure bad).toReal ≤ δ := by
    linarith [prob_exists_abs_empiricalMean_sub_ge_le ρ hρ O P hε]
  have hsum := toOuterMeasure_toReal_add_compl (measurementDist ρ hρ P) good
  linarith

/-- Whenever `Conf_ε(O; P) ≤ δ / 2` with `δ < 2`, every target observable `O l` is hit at least
once (`h(O l; P) ≥ 1`). -/
theorem hittingCount_pos_of_confBound_le {n L M : ℕ} {O : Fin L → PauliObservable n}
    {P : Fin M → PauliMeasurement n} {ε δ : ℝ}
    (hconf : confBound ε O P ≤ δ / 2) (hδ : δ < 2) (l : Fin L) :
    0 < hittingCount (O l) P := by
  by_contra h
  have h0 : hittingCount (O l) P = 0 := Nat.eq_zero_of_not_pos h
  have hle : Real.exp (-(ε ^ 2 / 2) * (hittingCount (O l) P : ℝ)) ≤ confBound ε O P := by
    rw [confBound_eq_sum_exp]
    exact Finset.single_le_sum
      (f := fun l' ↦ Real.exp (-(ε ^ 2 / 2) * (hittingCount (O l') P : ℝ)))
      (fun l' _ ↦ (Real.exp_pos _).le) (Finset.mem_univ l)
  rw [h0] at hle
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero] at hle
  linarith

end Papers.arxiv_2103_07510

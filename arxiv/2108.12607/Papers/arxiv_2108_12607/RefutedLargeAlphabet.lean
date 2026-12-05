module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hüseyin Afşer, "Statistical Classification
   via Robust Hypothesis Testing: Non-Asymptotic and Simple Bounds", arXiv:2108.12607 (v1),
   https://arxiv.org/abs/2108.12607, DOI: https://doi.org/10.1109/LSP.2021.3119230. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12607.LargeAlphabet

import PaperLib.Probability.Coupling.ProductTV

/-!
# Case-2 Refutations of Large-Alphabet Empirical-Constant Bounds (`arXiv:2108.12607v1`)

This module formalizes standing-hypothesis large-alphabet non-vacuity and complete
standard-Lean-axiom counterexample disproofs for the Section III-B compiled claims of Hüseyin
Afşer, *Statistical Classification via Robust Hypothesis Testing: Non-Asymptotic and Simple Bounds*
(`arXiv:2108.12607v1`), that treat random empirical distributions
$T_i = \hat{T}_i(\omega_{\mathrm{train}})$ as deterministic constants inside Hoeffding and
unquantified upper bounds even in the strictly large-alphabet regime $n < |\mathcal{X}|$:

1. **Large-alphabet counterexample model and non-vacuity ($n = 100 < 101 = |\mathcal{X}|$)**:
   - Full-support, pairwise separated distributions `refutedLargeBinaryDist` on
     $\mathcal{X} = \mathrm{Fin}\,101$ with $M = 2$, perturbation $\eta = 10^{-11}$
     (`minPairwiseTvDist = 2 * 10^{-11}`), uniform prior $\pi = (1/2, 1/2)$, $n = 100 < 101$, and
     $N = 10^8$ ($\alpha = 10^6$, $\sqrt{\alpha} = 1000$).
   - Public non-vacuity theorem `largeAlphabet_standing_hypotheses_nonvacuous` verifying that all
     standing and local paper hypotheses plus $n < |\mathcal{X}|$ are jointly satisfied.
   - Le Cam two-point lower bound `9 / 20 ≤ bayesianPlugInError` (and conditionally at
     $\omega_0 = \mathrm{refLargeOmega0}$) together with `2 / 5 ≤ μ_train.real (phiEvent ...)^c`
     at $\Delta = 1/2$.
2. **Formal Case-2 disproofs for Section III-B** (proved BOTH with $n < |\mathcal{X}|$ assumed and
   as unguarded corollaries, under all standing hypotheses in almost-everywhere, pointwise,
   expectation, and conditional interpretations):
   - Proposition 3 (`\eqref{eq:phi_bound_2}`, `Afser2020.tex:290–294`, Appendix C):
     `proposition3_largeAlphabet_ae_refuted`, `proposition3_ae_refuted`,
     `proposition3_refuted`, `proposition3_expectation_refuted`.
   - Two-term large-alphabet bound (`\eqref{eq:phi_upper_bound_2}`, `Afser2020.tex:297–298`):
     `twoTermLargeAlphabet_largeAlphabet_ae_refuted`, `twoTermLargeAlphabet_ae_refuted`,
     `twoTermLargeAlphabet_refuted`, `twoTermLargeAlphabet_expectation_refuted`.
   - Theorem 2 (`\label{thm:thm_2}`, `\eqref{eq:upper_bound_3}`, `Afser2020.tex:314–319`):
     `theorem2_largeAlphabet_ae_refuted`, `theorem2_ae_refuted`, `theorem2_refuted`,
     `theorem2_conditional_refuted`.

## Main declarations

- `Papers.arxiv_2108_12607.refutedLargeBinaryDist`,
  `Papers.arxiv_2108_12607.isProbDist_refutedLargeBinaryDist`,
  `Papers.arxiv_2108_12607.minPairwiseTvDist_refutedLargeBinaryDist_eq`,
  `Papers.arxiv_2108_12607.largeAlphabet_standing_hypotheses_nonvacuous`
- `Papers.arxiv_2108_12607.proposition3_largeAlphabet_ae_refuted`,
  `Papers.arxiv_2108_12607.proposition3_ae_refuted`,
  `Papers.arxiv_2108_12607.proposition3_refuted`,
  `Papers.arxiv_2108_12607.proposition3_expectation_refuted`
- `Papers.arxiv_2108_12607.twoTermLargeAlphabet_largeAlphabet_ae_refuted`,
  `Papers.arxiv_2108_12607.twoTermLargeAlphabet_ae_refuted`,
  `Papers.arxiv_2108_12607.twoTermLargeAlphabet_refuted`,
  `Papers.arxiv_2108_12607.twoTermLargeAlphabet_expectation_refuted`
- `Papers.arxiv_2108_12607.theorem2_largeAlphabet_ae_refuted`,
  `Papers.arxiv_2108_12607.theorem2_ae_refuted`,
  `Papers.arxiv_2108_12607.theorem2_refuted`,
  `Papers.arxiv_2108_12607.theorem2_conditional_refuted`

## Source correspondence

- Counterexamples and refutations for Section III-B (`\eqref{eq:phi_bound_2}`,
  `\eqref{eq:phi_upper_bound_2}`, `\eqref{eq:upper_bound_3}`, Appendix C)
  in `Afser2020.tex`.

## Formalization Notes

- Detailed analysis and line-by-line documentation appear in `README.md#formalization-notes`.
- Note that Corollary 2 is proved unconditionally without using the refuted
  intermediate claims in `Papers.arxiv_2108_12607.LargeAlphabet`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2108_12607

/-! ### 1. Large-Alphabet Counterexample Family ($n = 100 < 101 = |\mathcal{X}|$) -/

section LargeCounterexampleModel

/-- Large-alphabet binary-hypothesis source distributions on `Fin 101`: uniform `1 / 101`
perturbed by `± 10^{-11}` on symbols `0` and `1`. -/
def refutedLargeBinaryDist (i : Fin 2) (a : Fin 101) : ℝ :=
  (1 / 101 : ℝ) +
    if i = 0 then
      (if a = 0 then 1 / 100000000000 else if a = 1 then -(1 / 100000000000) else 0)
    else
      (if a = 0 then -(1 / 100000000000) else if a = 1 then 1 / 100000000000 else 0)

/-- Unfolding formula for `refutedLargeBinaryDist`. -/
lemma refutedLargeBinaryDist_def (i : Fin 2) (a : Fin 101) :
    refutedLargeBinaryDist i a =
      (1 / 101 : ℝ) +
        if i = 0 then
          (if a = 0 then 1 / 100000000000 else if a = 1 then -(1 / 100000000000) else 0)
        else
          (if a = 0 then -(1 / 100000000000) else if a = 1 then 1 / 100000000000 else 0) := by
  unfold refutedLargeBinaryDist; rfl

private lemma sum_fin101_two_support {f : Fin 101 → ℝ}
    (hf : ∀ a : Fin 101, a ≠ 0 → a ≠ 1 → f a = 0) :
    ∑ a : Fin 101, f a = f 0 + f 1 := by
  have h0 : (0 : Fin 101) ∈ (Finset.univ : Finset (Fin 101)) := Finset.mem_univ 0
  have h1 : (1 : Fin 101) ∈ (Finset.univ.erase (0 : Fin 101)) :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 1⟩
  rw [← Finset.add_sum_erase _ f h0, ← Finset.add_sum_erase _ f h1]
  have hrest : ∑ a ∈ (Finset.univ.erase (0 : Fin 101)).erase 1, f a = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have ha1 : a ≠ 1 := (Finset.mem_erase.mp ha).1
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    exact hf a ha0 ha1
  rw [hrest]
  ring

/-- Every entry of `refutedLargeBinaryDist` is strictly positive. -/
lemma refutedLargeBinaryDist_pos (i : Fin 2) (a : Fin 101) :
    0 < refutedLargeBinaryDist i a := by
  rw [refutedLargeBinaryDist_def]
  have hlow : -(1 / 100000000000 : ℝ) ≤
      if i = 0 then
        (if a = 0 then 1 / 100000000000 else if a = 1 then -(1 / 100000000000) else 0)
      else
        (if a = 0 then -(1 / 100000000000) else if a = 1 then 1 / 100000000000 else 0) := by
    split_ifs <;> norm_num
  linarith

/-- Each `refutedLargeBinaryDist i` is a valid probability distribution on `Fin 101`. -/
theorem isProbDist_refutedLargeBinaryDist (i : Fin 2) :
    IsProbDist (refutedLargeBinaryDist i) := by
  constructor
  · intro a
    exact (refutedLargeBinaryDist_pos i a).le
  · simp only [refutedLargeBinaryDist_def, Finset.sum_add_distrib]
    have hconst : ∑ _a : Fin 101, (1 / 101 : ℝ) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hpert :
        ∑ a : Fin 101,
          (if i = 0 then
            (if a = 0 then (1 / 100000000000 : ℝ) else if a = 1 then -(1 / 100000000000) else 0)
          else
            (if a = 0 then -(1 / 100000000000) else if a = 1 then 1 / 100000000000 else 0)) =
          0 := by
      rw [sum_fin101_two_support]
      · fin_cases i <;> norm_num
      · intro a ha0 ha1
        fin_cases i <;> simp [ha0, ha1]
    rw [hconst, hpert, add_zero]

/-- Pairwise total variation distance between `refutedLargeBinaryDist 0` and
`refutedLargeBinaryDist 1` is `2 * 10^{-11}` (`1 / 50000000000`). -/
lemma finTvDist_refutedLargeBinaryDist_eq {i j : Fin 2} (hij : i ≠ j) :
    finTvDist (refutedLargeBinaryDist i) (refutedLargeBinaryDist j) = 1 / 50000000000 := by
  rw [finTvDist_apply]
  have hpair : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  have hsum :
      ∑ a : Fin 101, |refutedLargeBinaryDist i a - refutedLargeBinaryDist j a| =
        |refutedLargeBinaryDist i 0 - refutedLargeBinaryDist j 0| +
          |refutedLargeBinaryDist i 1 - refutedLargeBinaryDist j 1| := by
    refine sum_fin101_two_support fun a ha0 ha1 ↦ ?_
    rcases hpair i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [refutedLargeBinaryDist_def, ha0, ha1]
  rw [hsum]
  rcases hpair i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp [refutedLargeBinaryDist_def]; norm_num

/-- Minimum pairwise total variation distance of `refutedLargeBinaryDist` is
`1 / 50000000000 > 0`. -/
theorem minPairwiseTvDist_refutedLargeBinaryDist_eq :
    minPairwiseTvDist (by decide : 2 ≤ 2) refutedLargeBinaryDist = 1 / 50000000000 := by
  apply le_antisymm
  · exact (minPairwiseTvDist_le (by decide : 2 ≤ 2) refutedLargeBinaryDist
      (by decide : (0 : Fin 2) ≠ 1)).trans_eq (finTvDist_refutedLargeBinaryDist_eq (by decide))
  · rw [le_minPairwiseTvDist_iff]
    intro i j hij
    exact (finTvDist_refutedLargeBinaryDist_eq hij).ge

private abbrev refLargeNTrain : ℕ := 100000000
private abbrev refLargeNTest : ℕ := 100
private abbrev refLargeTrainSpace : Type := Fin 2 × Fin refLargeNTrain → Fin 101
private abbrev refLargeTestSpace : Type := Fin refLargeNTest → Fin 101

private def refLargePi : Fin 2 → ℝ := fun _ ↦ 1 / 2

private lemma isProbDist_refLargePi : IsProbDist refLargePi :=
  ⟨fun _ ↦ by norm_num [refLargePi], by norm_num [refLargePi]⟩

private lemma refLargePi_pos (i : Fin 2) : 0 < refLargePi i := by norm_num [refLargePi]

private def refLargePMeas (i : Fin 2) : Measure (Fin 101) :=
  (isProbDist_refutedLargeBinaryDist i).toPMF.toMeasure

private instance instIsProbMeasureRefLargePMeas (i : Fin 2) :
    IsProbabilityMeasure (refLargePMeas i) := by
  unfold refLargePMeas
  infer_instance

private def refLargeMuTrain : Measure refLargeTrainSpace :=
  Measure.pi fun p : Fin 2 × Fin refLargeNTrain ↦ refLargePMeas p.1

private instance instIsProbMeasureRefLargeMuTrain :
    IsProbabilityMeasure refLargeMuTrain := by
  unfold refLargeMuTrain
  infer_instance

private def refLargeMuTest (i : Fin 2) : Measure refLargeTestSpace :=
  Measure.pi fun _ : Fin refLargeNTest ↦ refLargePMeas i

private instance instIsProbMeasureRefLargeMuTest (i : Fin 2) :
    IsProbabilityMeasure (refLargeMuTest i) := by
  unfold refLargeMuTest
  infer_instance

private def refLargeYTrain (i : Fin 2) (k : Fin refLargeNTrain)
    (ω : refLargeTrainSpace) : Fin 101 :=
  ω (i, k)

private def refLargeXSeq (_i : Fin 2) (k : Fin refLargeNTest)
    (ω : refLargeTestSpace) : Fin 101 :=
  ω k

private lemma refLargeYTrain_meas (i : Fin 2) (k : Fin refLargeNTrain) :
    Measurable (refLargeYTrain i k) :=
  measurable_pi_apply (i, k)

private lemma refLargeYTrain_full_indep :
    iIndepFun (fun p : Fin 2 × Fin refLargeNTrain ↦ refLargeYTrain p.1 p.2) refLargeMuTrain :=
  ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

private lemma refLargeYTrain_indep (i : Fin 2) :
    iIndepFun (refLargeYTrain i) refLargeMuTrain := by
  unfold refLargeYTrain
  exact refLargeYTrain_full_indep.precomp fun _ _ h ↦ (Prod.mk.inj h).2

private lemma refLargeYTrain_dist (i : Fin 2) (k : Fin refLargeNTrain) (x : Fin 101) :
    refLargeMuTrain.real {ω | refLargeYTrain i k ω = x} = refutedLargeBinaryDist i x := by
  have hmap :=
    (MeasureTheory.measurePreserving_eval
      (fun p : Fin 2 × Fin refLargeNTrain ↦ refLargePMeas p.1) (i, k)).map_eq
  have hset : {ω : refLargeTrainSpace | refLargeYTrain i k ω = x} =
      refLargeYTrain i k ⁻¹' {x} := rfl
  rw [measureReal_def, hset,
    ← Measure.map_apply (refLargeYTrain_meas i k) (measurableSet_singleton x)]
  have heval : refLargeYTrain i k = Function.eval (i, k) := rfl
  rw [heval, show refLargeMuTrain = Measure.pi fun p : Fin 2 × Fin refLargeNTrain ↦
      refLargePMeas p.1 from rfl, hmap]
  simp only [refLargePMeas]
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    (isProbDist_refutedLargeBinaryDist i).toReal_toPMF_apply]

private lemma refLargeXSeq_meas (i : Fin 2) (k : Fin refLargeNTest) :
    Measurable (refLargeXSeq i k) :=
  measurable_pi_apply k

private lemma refLargeXSeq_indep (i : Fin 2) :
    iIndepFun (refLargeXSeq i) (refLargeMuTest i) :=
  ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

private lemma refLargeXSeq_dist (i : Fin 2) (k : Fin refLargeNTest) (x : Fin 101) :
    (refLargeMuTest i).real {ω | refLargeXSeq i k ω = x} = refutedLargeBinaryDist i x := by
  have hmap :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin refLargeNTest ↦ refLargePMeas i) k).map_eq
  have hset : {ω : refLargeTestSpace | refLargeXSeq i k ω = x} = refLargeXSeq i k ⁻¹' {x} := rfl
  rw [measureReal_def, hset,
    ← Measure.map_apply (refLargeXSeq_meas i k) (measurableSet_singleton x)]
  have heval : refLargeXSeq i k = Function.eval k := rfl
  rw [heval, show refLargeMuTest i =
      Measure.pi fun _ : Fin refLargeNTest ↦ refLargePMeas i from rfl, hmap]
  simp only [refLargePMeas]
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    (isProbDist_refutedLargeBinaryDist i).toReal_toPMF_apply]

private lemma probTvDist_toPMF_toMeasure_large {Q₁ Q₂ : Fin 101 → ℝ}
    (hQ₁ : IsProbDist Q₁) (hQ₂ : IsProbDist Q₂) :
    probTvDist hQ₁.toPMF.toMeasure hQ₂.toPMF.toMeasure = finTvDist Q₁ Q₂ := by
  rw [probTvDist_def, ← finTvDist_toProbDist_eq_half_tvDist,
    hQ₁.toProbDist_toPMF, hQ₂.toProbDist_toPMF]

private lemma refLarge_probTvDist_muTest_le :
    probTvDist (refLargeMuTest 1) (refLargeMuTest 0) ≤ 1 / 10 := by
  unfold refLargeMuTest
  have hsum := probTvDist_pi_le_sum_probTvDist
    (fun _ : Fin refLargeNTest ↦ refLargePMeas 1)
    (fun _ : Fin refLargeNTest ↦ refLargePMeas 0)
  have hcoord : probTvDist (refLargePMeas 1) (refLargePMeas 0) = 1 / 50000000000 := by
    unfold refLargePMeas
    rw [probTvDist_toPMF_toMeasure_large (isProbDist_refutedLargeBinaryDist 1)
      (isProbDist_refutedLargeBinaryDist 0), finTvDist_refutedLargeBinaryDist_eq (by decide)]
  have hsum_le :
      (∑ _ : Fin refLargeNTest, probTvDist (refLargePMeas 1) (refLargePMeas 0)) ≤ 1 / 10 := by
    simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [refLargeNTest]
  exact hsum.trans hsum_le

private lemma refLarge_leCam_lower_of_set (T : Fin 2 → Fin 101 → ℝ) :
    (9 / 20 : ℝ) ≤
      ∑ i : Fin 2, refLargePi i *
        (refLargeMuTest i).real {ω_test : refLargeTestSpace |
          dglDecision (by decide : 2 ≤ 2) T (refLargeXSeq i) ω_test ≠ i} := by
  let E : Set refLargeTestSpace :=
    {ω_test | dglDecision (by decide : 2 ≤ 2) T (refLargeXSeq 0) ω_test ≠ 0}
  have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
  have hE0 :
      {ω_test : refLargeTestSpace |
        dglDecision (by decide : 2 ≤ 2) T (refLargeXSeq 0) ω_test ≠ 0} = E :=
    rfl
  have hE1 :
      {ω_test : refLargeTestSpace |
        dglDecision (by decide : 2 ≤ 2) T (refLargeXSeq 1) ω_test ≠ 1} = Eᶜ := by
    ext ω_test
    change dglDecision (by decide : 2 ≤ 2) T (refLargeXSeq 1) ω_test ≠ 1 ↔
      ¬ (dglDecision (by decide : 2 ≤ 2) T (refLargeXSeq 0) ω_test ≠ 0)
    have hX : refLargeXSeq 1 = refLargeXSeq 0 := rfl
    rw [hX, not_not]
    have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
    rcases hfin2 (dglDecision (by decide : 2 ≤ 2) T (refLargeXSeq 0) ω_test) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Fin.sum_univ_two, hE0, hE1, probReal_compl_eq_one_sub hE_meas]
  have hdiff :
      (refLargeMuTest 1).real E - (refLargeMuTest 0).real E ≤
        probTvDist (refLargeMuTest 1) (refLargeMuTest 0) :=
    (le_abs_self _).trans
      (abs_measureReal_sub_le_probTvDist (refLargeMuTest 1) (refLargeMuTest 0) hE_meas)
  have htv := refLarge_probTvDist_muTest_le
  have hpi0 : refLargePi 0 = 1 / 2 := rfl
  have hpi1 : refLargePi 1 = 1 / 2 := rfl
  rw [hpi0, hpi1]
  linarith

private lemma refLarge_bayesianPlugInError_ge :
    (9 / 20 : ℝ) ≤
      bayesianPlugInError (by decide : 2 ≤ 2) refLargeMuTrain refLargeMuTest refLargePi
        refLargeYTrain refLargeXSeq := by
  rw [bayesianPlugInError_def]
  let E : Set (refLargeTrainSpace × refLargeTestSpace) :=
    {p | dglDecision (by decide : 2 ≤ 2) (empiricalNominalDist refLargeYTrain p.1)
      (refLargeXSeq 0) p.2 ≠ 0}
  have hE_meas : MeasurableSet E :=
    measurableSet_dglDecision_plugIn_ne (by decide : 2 ≤ 2) refLargeYTrain_meas
      (refLargeXSeq_meas 0) 0
  have hE0 :
      {p : refLargeTrainSpace × refLargeTestSpace |
        dglDecision (by decide : 2 ≤ 2) (empiricalNominalDist refLargeYTrain p.1)
          (refLargeXSeq 0) p.2 ≠ 0} = E :=
    rfl
  have hE1 :
      {p : refLargeTrainSpace × refLargeTestSpace |
        dglDecision (by decide : 2 ≤ 2) (empiricalNominalDist refLargeYTrain p.1)
          (refLargeXSeq 1) p.2 ≠ 1} = Eᶜ := by
    ext p
    change dglDecision (by decide : 2 ≤ 2)
        (empiricalNominalDist refLargeYTrain p.1) (refLargeXSeq 1) p.2 ≠ 1 ↔
      ¬ (dglDecision (by decide : 2 ≤ 2)
        (empiricalNominalDist refLargeYTrain p.1) (refLargeXSeq 0) p.2 ≠ 0)
    have hX : refLargeXSeq 1 = refLargeXSeq 0 := rfl
    rw [hX, not_not]
    have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
    rcases hfin2 (dglDecision (by decide : 2 ≤ 2)
        (empiricalNominalDist refLargeYTrain p.1) (refLargeXSeq 0) p.2) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Fin.sum_univ_two, hE0, hE1, probReal_compl_eq_one_sub hE_meas]
  have htv_prod :
      probTvDist (refLargeMuTrain.prod (refLargeMuTest 1))
          (refLargeMuTrain.prod (refLargeMuTest 0)) ≤
        probTvDist (refLargeMuTest 1) (refLargeMuTest 0) := by
    have hbin := probTvDist_prod_le refLargeMuTrain refLargeMuTrain
      (refLargeMuTest 1) (refLargeMuTest 0)
    rw [probTvDist_self, zero_add, zero_mul, sub_zero] at hbin
    exact hbin
  have hdiff :
      (refLargeMuTrain.prod (refLargeMuTest 1)).real E -
          (refLargeMuTrain.prod (refLargeMuTest 0)).real E ≤
        probTvDist (refLargeMuTrain.prod (refLargeMuTest 1))
          (refLargeMuTrain.prod (refLargeMuTest 0)) :=
    (le_abs_self _).trans
      (abs_measureReal_sub_le_probTvDist
        (refLargeMuTrain.prod (refLargeMuTest 1))
        (refLargeMuTrain.prod (refLargeMuTest 0)) hE_meas)
  have htv := refLarge_probTvDist_muTest_le
  have hpi0 : refLargePi 0 = 1 / 2 := rfl
  have hpi1 : refLargePi 1 = 1 / 2 := rfl
  rw [hpi0, hpi1]
  linarith

private lemma minPairwiseTvDist_finTwo_large (T : Fin 2 → Fin 101 → ℝ) :
    minPairwiseTvDist (by decide : 2 ≤ 2) T = finTvDist (T 0) (T 1) := by
  apply le_antisymm
  · exact minPairwiseTvDist_le (by decide : 2 ≤ 2) T (by decide : (0 : Fin 2) ≠ 1)
  · rw [le_minPairwiseTvDist_iff]
    intro i j hij
    have hpair : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases hpair i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_rfl
    · rw [finTvDist_comm]

private lemma minPairwiseTvDistFrom_finTwo_zero_large (T : Fin 2 → Fin 101 → ℝ) :
    minPairwiseTvDistFrom (by decide : 2 ≤ 2) T 0 = finTvDist (T 0) (T 1) := by
  apply le_antisymm
  · exact minPairwiseTvDistFrom_le (by decide : 2 ≤ 2) T (by decide : (1 : Fin 2) ≠ 0)
  · rw [le_minPairwiseTvDistFrom_iff]
    intro j hj
    fin_cases j
    · contradiction
    · exact le_rfl

private def refLargeGoodSet : Set refLargeTrainSpace :=
  {ω | ∀ (i : Fin 2) (a : Fin 101),
    |empiricalNominalDist refLargeYTrain ω i a - refutedLargeBinaryDist i a| < 1 / 500}

private lemma exp_neg_twenty_lt : Real.exp (-20) < 1 / 1048576 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num at h
    exact h
  have he20 : (1048576 : ℝ) < Real.exp 20 := by
    calc (1048576 : ℝ) = (2 : ℝ) ^ 20 := by norm_num
      _ < (Real.exp 1) ^ 20 := by gcongr
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]
  norm_num
  exact he20

private lemma exp_neg_twentyfive_lt : Real.exp (-25) < 1 / 33554432 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num at h
    exact h
  have he25 : (33554432 : ℝ) < Real.exp 25 := by
    calc (33554432 : ℝ) = (2 : ℝ) ^ 25 := by norm_num
      _ < (Real.exp 1) ^ 25 := by gcongr
      _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]
  norm_num
  exact he25

private lemma exp_neg_twelve_large_lt : Real.exp (-12) < 1 / 4096 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num at h
    exact h
  have he12 : (4096 : ℝ) < Real.exp 12 := by
    calc (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
      _ < (Real.exp 1) ^ 12 := by gcongr
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]
  norm_num
  exact he12

private lemma refLargeGoodSet_compl_lt :
    refLargeMuTrain.real refLargeGoodSetᶜ < 1 / 80000 := by
  have hsub :
      refLargeGoodSetᶜ ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin 2)),
          ⋃ a ∈ (Finset.univ : Finset (Fin 101)),
            {ω : refLargeTrainSpace | (1 / 500 : ℝ) ≤
              |subsetMass (refutedLargeBinaryDist i) ({a} : Finset (Fin 101)) -
                empiricalSubsetFreq (refLargeYTrain i) ω ({a} : Finset (Fin 101))|} := by
    intro ω hω
    simp only [refLargeGoodSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨i, a, hia⟩ := hω
    rw [empiricalNominalDist_eq_empiricalSubsetFreq_singleton,
      ← subsetMass_singleton (refutedLargeBinaryDist i) a, abs_sub_comm] at hia
    exact Set.mem_biUnion (Finset.mem_univ i) (Set.mem_biUnion (Finset.mem_univ a) hia)
  have h1 :
      refLargeMuTrain.real refLargeGoodSetᶜ ≤
        ∑ i ∈ (Finset.univ : Finset (Fin 2)),
          ∑ a ∈ (Finset.univ : Finset (Fin 101)),
            refLargeMuTrain.real {ω : refLargeTrainSpace | (1 / 500 : ℝ) ≤
              |subsetMass (refutedLargeBinaryDist i) ({a} : Finset (Fin 101)) -
                empiricalSubsetFreq (refLargeYTrain i) ω ({a} : Finset (Fin 101))|} := by
    refine (measureReal_mono hsub (measure_ne_top refLargeMuTrain _)).trans ?_
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    exact Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le _ _
  have h2 :
      ∑ i ∈ (Finset.univ : Finset (Fin 2)),
          ∑ a ∈ (Finset.univ : Finset (Fin 101)),
            refLargeMuTrain.real {ω : refLargeTrainSpace | (1 / 500 : ℝ) ≤
              |subsetMass (refutedLargeBinaryDist i) ({a} : Finset (Fin 101)) -
                empiricalSubsetFreq (refLargeYTrain i) ω ({a} : Finset (Fin 101))|} ≤
        ∑ _i ∈ (Finset.univ : Finset (Fin 2)),
          ∑ _a ∈ (Finset.univ : Finset (Fin 101)),
            2 * Real.exp (-2 * (refLargeNTrain : ℝ) * (1 / 500 : ℝ) ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦
      measureReal_abs_empiricalSubsetFreq_sub_ge_le (by decide : 0 < refLargeNTrain)
        (fun k ↦ (refLargeYTrain_meas i k).aemeasurable) (refLargeYTrain_indep i)
        (refLargeYTrain_dist i) ({a} : Finset (Fin 101)) (by norm_num : (0 : ℝ) ≤ 1 / 500)
  have hconst :
      ∑ _i ∈ (Finset.univ : Finset (Fin 2)),
          ∑ _a ∈ (Finset.univ : Finset (Fin 101)),
            2 * Real.exp (-2 * (refLargeNTrain : ℝ) * (1 / 500 : ℝ) ^ 2) =
        404 * Real.exp (-800) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have harg : -2 * (refLargeNTrain : ℝ) * (1 / 500 : ℝ) ^ 2 = -800 := by
      norm_num [refLargeNTrain]
    rw [harg]
    ring
  have hexp800 : Real.exp (-800) ≤ Real.exp (-25) := Real.exp_le_exp.mpr (by norm_num)
  have h3 := (h1.trans h2).trans_eq hconst
  linarith [exp_neg_twentyfive_lt]

private lemma refLarge_minTv_lt_of_mem_good {ω : refLargeTrainSpace}
    (hω : ω ∈ refLargeGoodSet) :
    minPairwiseTvDist (by decide : 2 ≤ 2) (empiricalNominalDist refLargeYTrain ω) < 1 / 4 := by
  rw [minPairwiseTvDist_finTwo_large]
  have h0 : finTvDist (empiricalNominalDist refLargeYTrain ω 0) (refutedLargeBinaryDist 0) <
      101 / 1000 := by
    rw [finTvDist_apply]
    have hlt :
        ∑ a : Fin 101, |empiricalNominalDist refLargeYTrain ω 0 a - refutedLargeBinaryDist 0 a| <
          ∑ _a : Fin 101, (1 / 500 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hω 0 a
    have hsum : ∑ _a : Fin 101, (1 / 500 : ℝ) = 101 / 500 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    linarith
  have h1 : finTvDist (empiricalNominalDist refLargeYTrain ω 1) (refutedLargeBinaryDist 1) <
      101 / 1000 := by
    rw [finTvDist_apply]
    have hlt :
        ∑ a : Fin 101, |empiricalNominalDist refLargeYTrain ω 1 a - refutedLargeBinaryDist 1 a| <
          ∑ _a : Fin 101, (1 / 500 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hω 1 a
    have hsum : ∑ _a : Fin 101, (1 / 500 : ℝ) = 101 / 500 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    linarith
  have hP01 : finTvDist (refutedLargeBinaryDist 0) (refutedLargeBinaryDist 1) =
      1 / 50000000000 :=
    finTvDist_refutedLargeBinaryDist_eq (by decide)
  have htri1 := finTvDist_triangle (empiricalNominalDist refLargeYTrain ω 0)
    (refutedLargeBinaryDist 0) (empiricalNominalDist refLargeYTrain ω 1)
  have htri2 := finTvDist_triangle (refutedLargeBinaryDist 0) (refutedLargeBinaryDist 1)
    (empiricalNominalDist refLargeYTrain ω 1)
  rw [finTvDist_comm (refutedLargeBinaryDist 1)] at htri2
  linarith

private lemma refLarge_phiEvent_compl_ge :
    (2 / 5 : ℝ) ≤
      refLargeMuTrain.real
        (phiEvent (by decide : 2 ≤ 2) refutedLargeBinaryDist (1 / 2) refLargeYTrain)ᶜ := by
  have hsub :
      refLargeGoodSet ⊆
        (phiEvent (by decide : 2 ≤ 2) refutedLargeBinaryDist (1 / 2) refLargeYTrain)ᶜ := by
    intro ω hω hPhi
    rw [mem_phiEvent_iff] at hPhi
    have h0 := hPhi 0
    rw [minPairwiseTvDistFrom_finTwo_zero_large] at h0
    have htv_nn : 0 ≤ finTvDist (empiricalNominalDist refLargeYTrain ω 0)
        (refutedLargeBinaryDist 0) :=
      finTvDist_nonneg _ _
    have htv_lt : finTvDist (empiricalNominalDist refLargeYTrain ω 0)
        (empiricalNominalDist refLargeYTrain ω 1) < 1 / 4 := by
      simpa [minPairwiseTvDist_finTwo_large] using refLarge_minTv_lt_of_mem_good hω
    linarith
  have hG_meas : MeasurableSet refLargeGoodSet := (Set.toFinite refLargeGoodSet).measurableSet
  have hG_ge : (2 / 5 : ℝ) ≤ refLargeMuTrain.real refLargeGoodSet := by
    have hcompl := probReal_compl_eq_one_sub hG_meas (μ := refLargeMuTrain)
    linarith [refLargeGoodSet_compl_lt]
  exact hG_ge.trans (measureReal_mono hsub (measure_ne_top _ _))

private def refLargeOmega0 : refLargeTrainSpace := fun p ↦ ⟨p.1.val, by omega⟩

private lemma refLargeOmega0_pos : 0 < refLargeMuTrain.real {refLargeOmega0} := by
  have hsing : refLargeMuTrain {refLargeOmega0} =
      ∏ p : Fin 2 × Fin refLargeNTrain, refLargePMeas p.1 {refLargeOmega0 p} := by
    unfold refLargeMuTrain
    exact Measure.pi_singleton (fun p : Fin 2 × Fin refLargeNTrain ↦ refLargePMeas p.1)
      refLargeOmega0
  have hprod_ne :
      (∏ p : Fin 2 × Fin refLargeNTrain, refLargePMeas p.1 {refLargeOmega0 p}) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_
    unfold refLargePMeas
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsProbDist.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact refutedLargeBinaryDist_pos p.1 (refLargeOmega0 p)
  have hne_top :
      (∏ p : Fin 2 × Fin refLargeNTrain, refLargePMeas p.1 {refLargeOmega0 p}) ≠ ⊤ :=
    hsing ▸ measure_ne_top refLargeMuTrain {refLargeOmega0}
  rw [measureReal_def, hsing]
  exact ENNReal.toReal_pos hprod_ne hne_top

private lemma minPairwiseTvDist_refLargeOmega0_eq :
    minPairwiseTvDist (by decide : 2 ≤ 2)
      (empiricalNominalDist refLargeYTrain refLargeOmega0) = 1 := by
  rw [minPairwiseTvDist_finTwo_large, finTvDist_apply]
  have hval :
      ∀ (i : Fin 2) (a : Fin 101),
        empiricalNominalDist refLargeYTrain refLargeOmega0 i a =
          if a = ⟨i.val, by omega⟩ then 1 else 0 := by
    intro i a
    rw [empiricalNominalDist_eq_seq, empiricalNominalDistSeq_def]
    simp only [refLargeYTrain, refLargeOmega0]
    by_cases ha : a = ⟨i.val, by omega⟩
    · subst ha
      simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      exact inv_mul_cancel₀ (by norm_num [refLargeNTrain])
    · have hne : (⟨i.val, by omega⟩ : Fin 101) ≠ a := fun h ↦ ha h.symm
      simp only [hne, ha, ite_false, Finset.sum_const_zero, mul_zero]
  have hsum :
      ∑ a : Fin 101,
          |empiricalNominalDist refLargeYTrain refLargeOmega0 0 a -
            empiricalNominalDist refLargeYTrain refLargeOmega0 1 a| =
        |empiricalNominalDist refLargeYTrain refLargeOmega0 0 0 -
            empiricalNominalDist refLargeYTrain refLargeOmega0 1 0| +
          |empiricalNominalDist refLargeYTrain refLargeOmega0 0 1 -
            empiricalNominalDist refLargeYTrain refLargeOmega0 1 1| := by
    refine sum_fin101_two_support fun a ha0 ha1 ↦ ?_
    rw [hval 0 a, hval 1 a]
    simp [ha0, ha1]
  rw [hsum, hval 0 0, hval 1 0, hval 0 1, hval 1 1]
  norm_num

private lemma refLarge_prop3_integrand_eq (ω : refLargeTrainSpace) :
    2 * (2 : ℝ) * Real.exp (-(refLargeNTest : ℝ) *
        (2 * trainingTestRatio refLargeNTrain refLargeNTest *
          ((minPairwiseTvDist (by decide : 2 ≤ 2)
              (empiricalNominalDist refLargeYTrain ω) - 1 / 2) /
            (Fintype.card (Fin 101) : ℝ)) ^ 2 -
          Real.log (Fintype.card (Fin 101) : ℝ) / (refLargeNTest : ℝ))) =
      404 * Real.exp (-(200000000 / 10201 : ℝ) *
        (minPairwiseTvDist (by decide : 2 ≤ 2)
          (empiricalNominalDist refLargeYTrain ω) - 1 / 2) ^ 2) := by
  have hα : trainingTestRatio refLargeNTrain refLargeNTest = 1000000 := by
    rw [trainingTestRatio_def]; norm_num [refLargeNTrain, refLargeNTest]
  have hcard : (Fintype.card (Fin 101) : ℝ) = 101 := by simp
  have hn : (refLargeNTest : ℝ) = 100 := by norm_num [refLargeNTest]
  rw [hα, hcard, hn]
  have hexp_eq :
      -(100 : ℝ) *
          (2 * 1000000 *
              ((minPairwiseTvDist (by decide : 2 ≤ 2)
                (empiricalNominalDist refLargeYTrain ω) - 1 / 2) / 101) ^ 2 -
            Real.log 101 / 100) =
        -(200000000 / 10201 : ℝ) *
            (minPairwiseTvDist (by decide : 2 ≤ 2)
              (empiricalNominalDist refLargeYTrain ω) - 1 / 2) ^ 2 +
          Real.log 101 := by
    ring
  rw [hexp_eq, Real.exp_add, Real.exp_log (by norm_num)]
  ring

private lemma refLarge_prop3_rhs_omega0_lt :
    2 * (2 : ℝ) * Real.exp (-(refLargeNTest : ℝ) *
        (2 * trainingTestRatio refLargeNTrain refLargeNTest *
          ((minPairwiseTvDist (by decide : 2 ≤ 2)
              (empiricalNominalDist refLargeYTrain refLargeOmega0) - 1 / 2) /
            (Fintype.card (Fin 101) : ℝ)) ^ 2 -
          Real.log (Fintype.card (Fin 101) : ℝ) / (refLargeNTest : ℝ))) <
      1 / 50 := by
  rw [refLarge_prop3_integrand_eq refLargeOmega0, minPairwiseTvDist_refLargeOmega0_eq]
  have harg : -(200000000 / 10201 : ℝ) * (1 - 1 / 2) ^ 2 ≤ -20 := by norm_num
  have hexp := (Real.exp_le_exp.mpr harg).trans_lt exp_neg_twenty_lt
  linarith

private lemma refLarge_integral_prop3_lt :
    (∫ ω : refLargeTrainSpace,
        2 * (2 : ℝ) * Real.exp (-(refLargeNTest : ℝ) *
          (2 * trainingTestRatio refLargeNTrain refLargeNTest *
            ((minPairwiseTvDist (by decide : 2 ≤ 2)
                (empiricalNominalDist refLargeYTrain ω) - 1 / 2) /
              (Fintype.card (Fin 101) : ℝ)) ^ 2 -
            Real.log (Fintype.card (Fin 101) : ℝ) / (refLargeNTest : ℝ))) ∂refLargeMuTrain) <
      1 / 50 := by
  simp_rw [refLarge_prop3_integrand_eq]
  have hG_meas : MeasurableSet refLargeGoodSet := (Set.toFinite refLargeGoodSet).measurableSet
  let f : refLargeTrainSpace → ℝ := fun ω ↦
    404 * Real.exp (-(200000000 / 10201 : ℝ) *
      (minPairwiseTvDist (by decide : 2 ≤ 2)
        (empiricalNominalDist refLargeYTrain ω) - 1 / 2) ^ 2)
  let g : refLargeTrainSpace → ℝ := fun ω ↦
    404 / 1048576 + 404 * refLargeGoodSetᶜ.indicator (1 : refLargeTrainSpace → ℝ) ω
  have hfg : f ≤ g := fun ω ↦ by
    dsimp only [f, g]
    by_cases hωG : ω ∈ refLargeGoodSet
    · have hT_nn := minPairwiseTvDist_nonneg (by decide : 2 ≤ 2)
        (empiricalNominalDist refLargeYTrain ω)
      have hT_lt := refLarge_minTv_lt_of_mem_good hωG
      have hsq :
          (1 / 16 : ℝ) ≤
            (minPairwiseTvDist (by decide : 2 ≤ 2)
              (empiricalNominalDist refLargeYTrain ω) - 1 / 2) ^ 2 := by
        nlinarith
      have harg_le :
          -(200000000 / 10201 : ℝ) *
              (minPairwiseTvDist (by decide : 2 ≤ 2)
                (empiricalNominalDist refLargeYTrain ω) - 1 / 2) ^ 2 ≤
            -20 := by
        nlinarith
      have hexp_le := (Real.exp_le_exp.mpr harg_le).trans exp_neg_twenty_lt.le
      have hnot : ω ∉ refLargeGoodSetᶜ := fun h ↦ h hωG
      rw [Set.indicator_of_notMem hnot]
      linarith
    · have harg_le :
          -(200000000 / 10201 : ℝ) *
              (minPairwiseTvDist (by decide : 2 ≤ 2)
                (empiricalNominalDist refLargeYTrain ω) - 1 / 2) ^ 2 ≤
            0 := by
        nlinarith [sq_nonneg
          (minPairwiseTvDist (by decide : 2 ≤ 2)
            (empiricalNominalDist refLargeYTrain ω) - 1 / 2)]
      have hexp_le :
          Real.exp (-(200000000 / 10201 : ℝ) *
            (minPairwiseTvDist (by decide : 2 ≤ 2)
              (empiricalNominalDist refLargeYTrain ω) - 1 / 2) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr harg_le
      have hmem : ω ∈ refLargeGoodSetᶜ := hωG
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      linarith
  have hint_le : ∫ ω, f ω ∂refLargeMuTrain ≤ ∫ ω, g ω ∂refLargeMuTrain :=
    integral_mono Integrable.of_finite Integrable.of_finite hfg
  have hint_g :
      ∫ ω, g ω ∂refLargeMuTrain = 404 / 1048576 + 404 * refLargeMuTrain.real refLargeGoodSetᶜ := by
    dsimp only [g]
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul, integral_indicator_one hG_meas.compl]
  have hGc := refLargeGoodSet_compl_lt
  linarith

private lemma refLarge_first_term_lt :
    2 * (2 : ℝ) * Real.exp (-(refLargeNTest : ℝ) *
        ((1 / 2 : ℝ) ^ 2 / 2 - 2 * Real.log ((2 : ℝ) - 1) / (refLargeNTest : ℝ))) <
      1 / 100 := by
  have harg :
      -(refLargeNTest : ℝ) *
          ((1 / 2 : ℝ) ^ 2 / 2 - 2 * Real.log ((2 : ℝ) - 1) / (refLargeNTest : ℝ)) ≤
        -12 := by
    norm_num [refLargeNTest]
  have hexp := (Real.exp_le_exp.mpr harg).trans_lt exp_neg_twelve_large_lt
  linarith

private lemma refLarge_thm2_rhs_omega0_lt :
    2 * (2 : ℝ) * Real.exp (-(refLargeNTest : ℝ) *
        (2 * trainingTestRatio refLargeNTrain refLargeNTest *
            minPairwiseTvDist (by decide : 2 ≤ 2)
              (empiricalNominalDist refLargeYTrain refLargeOmega0) ^ 2 /
            ((Fintype.card (Fin 101) : ℝ) +
              2 * Real.sqrt (trainingTestRatio refLargeNTrain refLargeNTest)) ^ 2 -
          max (2 * Real.log ((2 : ℝ) - 1) / (refLargeNTest : ℝ))
            (Real.log (Fintype.card (Fin 101) : ℝ) / (refLargeNTest : ℝ)))) <
      9 / 20 := by
  have hα : trainingTestRatio refLargeNTrain refLargeNTest = 1000000 := by
    rw [trainingTestRatio_def]; norm_num [refLargeNTrain, refLargeNTest]
  have hsqrt : Real.sqrt (trainingTestRatio refLargeNTrain refLargeNTest) = 1000 := by
    rw [hα, show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcard : (Fintype.card (Fin 101) : ℝ) = 101 := by simp
  have hn : (refLargeNTest : ℝ) = 100 := by norm_num [refLargeNTest]
  rw [minPairwiseTvDist_refLargeOmega0_eq, hsqrt, hα, hcard, hn]
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num at h
    exact h
  have hlog101_lt : Real.log 101 < 7 := by
    have he7 : (101 : ℝ) < Real.exp 7 := by
      calc (101 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
        _ < (Real.exp 1) ^ 7 := by gcongr
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log 101 < Real.log (Real.exp 7) := Real.log_lt_log (by norm_num) he7
      _ = 7 := Real.log_exp 7
  have hmax_lt :
      max (2 * Real.log ((2 : ℝ) - 1) / 100) (Real.log 101 / 100) < 7 / 100 := by
    rw [max_lt_iff]
    refine ⟨?_, ?_⟩
    · norm_num
    · linarith
  have harg :
      -(100 : ℝ) *
          (2 * 1000000 * 1 ^ 2 / (101 + 2 * 1000) ^ 2 -
            max (2 * Real.log ((2 : ℝ) - 1) / 100) (Real.log 101 / 100)) <
        -12 := by
    linarith
  have hexp := (Real.exp_lt_exp.mpr harg).trans exp_neg_twelve_large_lt
  linarith

/-- **Large-alphabet standing-hypothesis non-vacuity witness ($n = 100 < 101 = |\mathcal{X}|$).**
All standing and local assumptions of `arXiv:2108.12607v1` — together with the strict
large-alphabet regime condition $n < |\mathcal{X}|$ — are jointly inhabited by
`refutedLargeBinaryDist` on $\mathrm{Fin}\,101$ with $M = 2$, $n = 100$, and $N = 10^8$. -/
theorem largeAlphabet_standing_hypotheses_nonvacuous :
    ∃ (M N n : ℕ) (X Ω_train : Type) (Ω_test : Fin M → Type)
      (_ : Fintype X) (_ : Nonempty X) (_ : DecidableEq X)
      (_ : MeasurableSpace X) (_ : MeasurableSingletonClass X)
      (_ : MeasurableSpace Ω_train) (μ_train : Measure Ω_train)
      (_ : IsProbabilityMeasure μ_train)
      (_ : ∀ i, MeasurableSpace (Ω_test i)) (μ_test : ∀ i, Measure (Ω_test i))
      (_ : ∀ i, IsProbabilityMeasure (μ_test i))
      (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n) (_ : n < Fintype.card X)
      (π : Fin M → ℝ) (_ : IsProbDist π) (_ : ∀ i, 0 < π i)
      (P : Fin M → X → ℝ) (_ : ∀ i, IsProbDist (P i))
      (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
      (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
      (Y_train : Fin M → Fin N → Ω_train → X)
      (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
      (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
      (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
      (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
      (X_seq : ∀ i, Fin n → Ω_test i → X)
      (_ : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
      (_ : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i)),
      ∀ (i : Fin M) (k : Fin n) (x : X),
        (μ_test i).real {ω | X_seq i k ω = x} = P i x :=
  ⟨2, refLargeNTrain, refLargeNTest, Fin 101, refLargeTrainSpace, fun _ ↦ refLargeTestSpace,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, refLargeMuTrain, instIsProbMeasureRefLargeMuTrain,
    fun _ ↦ inferInstance, refLargeMuTest, instIsProbMeasureRefLargeMuTest,
    by decide, by decide, by decide, by decide,
    refLargePi, isProbDist_refLargePi, refLargePi_pos,
    refutedLargeBinaryDist, isProbDist_refutedLargeBinaryDist, refutedLargeBinaryDist_pos,
    by rw [minPairwiseTvDist_refutedLargeBinaryDist_eq]; norm_num,
    fun i j hij ↦ by rw [finTvDist_refutedLargeBinaryDist_eq hij]; norm_num,
    refLargeYTrain, refLargeYTrain_meas, refLargeYTrain_full_indep, refLargeYTrain_indep,
    refLargeYTrain_dist, refLargeXSeq, refLargeXSeq_meas, refLargeXSeq_indep, refLargeXSeq_dist⟩

end LargeCounterexampleModel

/-! ### 2. Case-2 Disproofs of Section III-B Empirical-Constant Claims -/

section LargeDisproofs

private lemma refLarge_eval_at_omega0_of_ae {Q : refLargeTrainSpace → Prop}
    (hae : ∀ᵐ ω ∂refLargeMuTrain, Q ω) : Q refLargeOmega0 := by
  by_contra hnot
  have hzero : refLargeMuTrain {ω : refLargeTrainSpace | ¬ Q ω} = 0 := ae_iff.mp hae
  have hle : refLargeMuTrain {refLargeOmega0} ≤ 0 := by
    rw [← hzero]
    exact measure_mono (Set.singleton_subset_iff.mpr hnot)
  have hreal : refLargeMuTrain.real {refLargeOmega0} ≤ 0 := by
    have : refLargeMuTrain {refLargeOmega0} = 0 := le_antisymm hle bot_le
    simp [measureReal_def, this]
  linarith [refLargeOmega0_pos]

/-- **Case-2 Refutation of Proposition 3 (`\eqref{eq:phi_bound_2}`, `Afser2020.tex:290–294`,
Appendix C `Afser2020.tex:378–386`), large-alphabet ($n < |\mathcal{X}|$) almost-everywhere form.**
Even under the large-alphabet restriction $n < |\mathcal{X}|$ together with all standing and local
paper hypotheses, the claim that Proposition 3 holds $\mu_{\mathrm{train}}$-almost everywhere is
false (witnessed on `refutedLargeBinaryDist` with $n = 100 < 101 = |\mathcal{X}|$ at
$\omega_0 = \mathrm{refLargeOmega0}$ and $\Delta = 1/2$). -/
theorem proposition3_largeAlphabet_ae_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n) (_ : n < Fintype.card X)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {Δ : ℝ} (_ : 0 < Δ),
        ∀ᵐ ω_train ∂μ_train,
          μ_train.real (phiEvent hM P Δ Y_train)ᶜ ≤
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (2 * trainingTestRatio N n *
                ((minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) /
                  (Fintype.card X : ℝ)) ^ 2 -
                Real.log (Fintype.card X : ℝ) / (n : ℝ)))) := by
  intro hClaim
  have hae := hClaim refLargeMuTrain (by decide : 2 ≤ 2) (by decide : 0 < refLargeNTrain)
    (by decide : 0 < refLargeNTest) (by decide : refLargeNTest < Fintype.card (Fin 101))
    isProbDist_refutedLargeBinaryDist refutedLargeBinaryDist_pos
    (by rw [minPairwiseTvDist_refutedLargeBinaryDist_eq]; norm_num)
    (fun i j hij ↦ by rw [finTvDist_refutedLargeBinaryDist_eq hij]; norm_num)
    refLargeYTrain_meas refLargeYTrain_full_indep refLargeYTrain_indep refLargeYTrain_dist
    (Δ := (1 / 2 : ℝ)) (by norm_num)
  have hmem := refLarge_eval_at_omega0_of_ae hae
  have hPhi := refLarge_phiEvent_compl_ge
  have hrhs := refLarge_prop3_rhs_omega0_lt
  linarith

/-- **Case-2 Refutation of Proposition 3 (`\eqref{eq:phi_bound_2}`, `Afser2020.tex:290–294`),
almost-everywhere form (without restricting $n < |\mathcal{X}|$).** -/
theorem proposition3_ae_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {Δ : ℝ} (_ : 0 < Δ),
        ∀ᵐ ω_train ∂μ_train,
          μ_train.real (phiEvent hM P Δ Y_train)ᶜ ≤
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (2 * trainingTestRatio N n *
                ((minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) /
                  (Fintype.card X : ℝ)) ^ 2 -
                Real.log (Fintype.card X : ℝ) / (n : ℝ)))) := by
  intro hClaim
  apply proposition3_largeAlphabet_ae_refuted
  intro M N n X Ω_train _ _ _ _ _ _ μ_train _ hM hN hn _ P hP hP_pos hP_sep hP_nonorth
    Y_train hY_meas hY_full hY_indep hY_dist Δ hΔ
  exact hClaim μ_train hM hN hn hP hP_pos hP_sep hP_nonorth
    hY_meas hY_full hY_indep hY_dist hΔ

/-- **Case-2 Refutation of Proposition 3 (`\eqref{eq:phi_bound_2}`, `Afser2020.tex:290–294`),
pointwise empirical-constant form (with $n < |\mathcal{X}|$).** -/
theorem proposition3_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n) (_ : n < Fintype.card X)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {Δ : ℝ} (_ : 0 < Δ) (ω_train : Ω_train),
        μ_train.real (phiEvent hM P Δ Y_train)ᶜ ≤
          2 * (M : ℝ) * Real.exp (-(n : ℝ) *
            (2 * trainingTestRatio N n *
              ((minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) /
                (Fintype.card X : ℝ)) ^ 2 -
              Real.log (Fintype.card X : ℝ) / (n : ℝ)))) := by
  intro hClaim
  apply proposition3_largeAlphabet_ae_refuted
  intro M N n X Ω_train _ _ _ _ _ _ μ_train _ hM hN hn hLarge P hP hP_pos hP_sep hP_nonorth
    Y_train hY_meas hY_full hY_indep hY_dist Δ hΔ
  exact ae_of_all μ_train fun ω_train ↦
    hClaim μ_train hM hN hn hLarge hP hP_pos hP_sep hP_nonorth
      hY_meas hY_full hY_indep hY_dist hΔ ω_train

/-- **Case-2 Refutation of Proposition 3 (`\eqref{eq:phi_bound_2}`, `Afser2020.tex:290–294`),
expectation form (with $n < |\mathcal{X}|$).** -/
theorem proposition3_expectation_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n) (_ : n < Fintype.card X)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {Δ : ℝ} (_ : 0 < Δ),
        μ_train.real (phiEvent hM P Δ Y_train)ᶜ ≤
          ∫ ω_train : Ω_train,
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (2 * trainingTestRatio N n *
                ((minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) /
                  (Fintype.card X : ℝ)) ^ 2 -
                Real.log (Fintype.card X : ℝ) / (n : ℝ))) ∂μ_train) := by
  intro hClaim
  have hexp := hClaim refLargeMuTrain (by decide : 2 ≤ 2) (by decide : 0 < refLargeNTrain)
    (by decide : 0 < refLargeNTest) (by decide : refLargeNTest < Fintype.card (Fin 101))
    isProbDist_refutedLargeBinaryDist refutedLargeBinaryDist_pos
    (by rw [minPairwiseTvDist_refutedLargeBinaryDist_eq]; norm_num)
    (fun i j hij ↦ by rw [finTvDist_refutedLargeBinaryDist_eq hij]; norm_num)
    refLargeYTrain_meas refLargeYTrain_full_indep refLargeYTrain_indep refLargeYTrain_dist
    (Δ := (1 / 2 : ℝ)) (by norm_num)
  have hPhi := refLarge_phiEvent_compl_ge
  have hint := refLarge_integral_prop3_lt
  linarith

private lemma refLarge_inst_bayesian
    {Q : ∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
        [∀ i, IsProbabilityMeasure (μ_test i)]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n) (_ : n < Fintype.card X)
        {π : Fin M → ℝ} (_ : IsProbDist π) (_ : ∀ i, 0 < π i)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {X_seq : ∀ i, Fin n → Ω_test i → X}
        (_ : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
        (_ : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
        (_ : ∀ (i : Fin M) (k : Fin n) (x : X), (μ_test i).real {ω | X_seq i k ω = x} = P i x),
        Prop}
    (hQ : ∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
        [∀ i, IsProbabilityMeasure (μ_test i)]
        (hM : 2 ≤ M) (hN : 0 < N) (hn : 0 < n) (hLarge : n < Fintype.card X)
        {π : Fin M → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
        {P : Fin M → X → ℝ} (hP : ∀ i, IsProbDist (P i))
        (hP_pos : ∀ i a, 0 < P i a) (hP_sep : 0 < minPairwiseTvDist hM P)
        (hP_nonorth : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (hY_meas : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (hY_full : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (hY_indep : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (hY_dist : ∀ (i : Fin M) (k : Fin N) (x : X),
          μ_train.real {ω | Y_train i k ω = x} = P i x)
        {X_seq : ∀ i, Fin n → Ω_test i → X}
        (hX_meas : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
        (hX_indep : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
        (hX_dist : ∀ (i : Fin M) (k : Fin n) (x : X),
          (μ_test i).real {ω | X_seq i k ω = x} = P i x),
        Q μ_train μ_test hM hN hn hLarge hπ hπ_pos hP hP_pos hP_sep hP_nonorth
          hY_meas hY_full hY_indep hY_dist hX_meas hX_indep hX_dist) :
    Q refLargeMuTrain refLargeMuTest (by decide : 2 ≤ 2)
      (by decide : 0 < refLargeNTrain) (by decide : 0 < refLargeNTest)
      (by decide : refLargeNTest < Fintype.card (Fin 101))
      isProbDist_refLargePi refLargePi_pos isProbDist_refutedLargeBinaryDist
      refutedLargeBinaryDist_pos (by rw [minPairwiseTvDist_refutedLargeBinaryDist_eq]; norm_num)
      (fun i j hij ↦ by rw [finTvDist_refutedLargeBinaryDist_eq hij]; norm_num)
      refLargeYTrain_meas refLargeYTrain_full_indep refLargeYTrain_indep refLargeYTrain_dist
      refLargeXSeq_meas refLargeXSeq_indep refLargeXSeq_dist :=
  hQ refLargeMuTrain refLargeMuTest (by decide : 2 ≤ 2)
    (by decide : 0 < refLargeNTrain) (by decide : 0 < refLargeNTest)
    (by decide : refLargeNTest < Fintype.card (Fin 101))
    isProbDist_refLargePi refLargePi_pos isProbDist_refutedLargeBinaryDist
    refutedLargeBinaryDist_pos (by rw [minPairwiseTvDist_refutedLargeBinaryDist_eq]; norm_num)
    (fun i j hij ↦ by rw [finTvDist_refutedLargeBinaryDist_eq hij]; norm_num)
    refLargeYTrain_meas refLargeYTrain_full_indep refLargeYTrain_indep refLargeYTrain_dist
    refLargeXSeq_meas refLargeXSeq_indep refLargeXSeq_dist

/-- **Case-2 Refutation of the Section III-B two-term large-alphabet bound
(`\eqref{eq:phi_upper_bound_2}`, `Afser2020.tex:297–298`), large-alphabet ($n < |\mathcal{X}|$)
almost-everywhere form.** -/
theorem twoTermLargeAlphabet_largeAlphabet_ae_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
        [∀ i, IsProbabilityMeasure (μ_test i)]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n) (_ : n < Fintype.card X)
        {π : Fin M → ℝ} (_ : IsProbDist π) (_ : ∀ i, 0 < π i)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {X_seq : ∀ i, Fin n → Ω_test i → X}
        (_ : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
        (_ : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
        (_ : ∀ (i : Fin M) (k : Fin n) (x : X), (μ_test i).real {ω | X_seq i k ω = x} = P i x)
        {Δ : ℝ} (_ : 0 < Δ),
        ∀ᵐ ω_train ∂μ_train,
          bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
                (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) +
              2 * (M : ℝ) * Real.exp (-(n : ℝ) *
                (2 * trainingTestRatio N n *
                  ((minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) /
                    (Fintype.card X : ℝ)) ^ 2 -
                  Real.log (Fintype.card X : ℝ) / (n : ℝ)))) := by
  intro hClaim
  have hae := refLarge_inst_bayesian hClaim (Δ := (1 / 2 : ℝ)) (by norm_num)
  have hmem := refLarge_eval_at_omega0_of_ae hae
  have herr := refLarge_bayesianPlugInError_ge
  have h1 := refLarge_first_term_lt
  have h2 := refLarge_prop3_rhs_omega0_lt
  linarith

/-- **Case-2 Refutation of the Section III-B two-term large-alphabet bound
(`\eqref{eq:phi_upper_bound_2}`, `Afser2020.tex:297–298`), almost-everywhere form.** -/
theorem twoTermLargeAlphabet_ae_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
        [∀ i, IsProbabilityMeasure (μ_test i)]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n)
        {π : Fin M → ℝ} (_ : IsProbDist π) (_ : ∀ i, 0 < π i)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {X_seq : ∀ i, Fin n → Ω_test i → X}
        (_ : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
        (_ : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
        (_ : ∀ (i : Fin M) (k : Fin n) (x : X), (μ_test i).real {ω | X_seq i k ω = x} = P i x)
        {Δ : ℝ} (_ : 0 < Δ),
        ∀ᵐ ω_train ∂μ_train,
          bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
                (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) +
              2 * (M : ℝ) * Real.exp (-(n : ℝ) *
                (2 * trainingTestRatio N n *
                  ((minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) /
                    (Fintype.card X : ℝ)) ^ 2 -
                  Real.log (Fintype.card X : ℝ) / (n : ℝ)))) := by
  intro hClaim
  apply twoTermLargeAlphabet_largeAlphabet_ae_refuted
  intro M N n X Ω_train Ω_test _ _ _ _ _ _ μ_train _ _ μ_test _ hM hN hn _ π hπ hπ_pos P hP
    hP_pos hP_sep hP_nonorth Y_train hY_meas hY_full hY_indep hY_dist X_seq hX_meas hX_indep hX_dist
    Δ hΔ
  exact hClaim μ_train μ_test hM hN hn hπ hπ_pos hP hP_pos hP_sep hP_nonorth
    hY_meas hY_full hY_indep hY_dist hX_meas hX_indep hX_dist hΔ

/-- **Case-2 Refutation of the Section III-B two-term large-alphabet bound
(`\eqref{eq:phi_upper_bound_2}`, `Afser2020.tex:297–298`), pointwise form
(with $n < |\mathcal{X}|$).** -/
theorem twoTermLargeAlphabet_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
        [∀ i, IsProbabilityMeasure (μ_test i)]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n) (_ : n < Fintype.card X)
        {π : Fin M → ℝ} (_ : IsProbDist π) (_ : ∀ i, 0 < π i)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {X_seq : ∀ i, Fin n → Ω_test i → X}
        (_ : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
        (_ : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
        (_ : ∀ (i : Fin M) (k : Fin n) (x : X), (μ_test i).real {ω | X_seq i k ω = x} = P i x)
        {Δ : ℝ} (_ : 0 < Δ) (ω_train : Ω_train),
        bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
          2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) +
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (2 * trainingTestRatio N n *
                ((minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) /
                  (Fintype.card X : ℝ)) ^ 2 -
                Real.log (Fintype.card X : ℝ) / (n : ℝ)))) := by
  intro hClaim
  apply twoTermLargeAlphabet_largeAlphabet_ae_refuted
  intro M N n X Ω_train Ω_test _ _ _ _ _ _ μ_train _ _ μ_test _ hM hN hn hLarge π hπ hπ_pos
    P hP hP_pos hP_sep hP_nonorth Y_train hY_meas hY_full hY_indep hY_dist X_seq hX_meas hX_indep
    hX_dist Δ hΔ
  exact ae_of_all μ_train fun ω_train ↦
    hClaim μ_train μ_test hM hN hn hLarge hπ hπ_pos hP hP_pos hP_sep hP_nonorth
      hY_meas hY_full hY_indep hY_dist hX_meas hX_indep hX_dist hΔ ω_train

/-- **Case-2 Refutation of the Section III-B two-term large-alphabet bound
(`\eqref{eq:phi_upper_bound_2}`, `Afser2020.tex:297–298`), expectation form
(with $n < |\mathcal{X}|$).** -/
theorem twoTermLargeAlphabet_expectation_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
        [∀ i, IsProbabilityMeasure (μ_test i)]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n) (_ : n < Fintype.card X)
        {π : Fin M → ℝ} (_ : IsProbDist π) (_ : ∀ i, 0 < π i)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {X_seq : ∀ i, Fin n → Ω_test i → X}
        (_ : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
        (_ : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
        (_ : ∀ (i : Fin M) (k : Fin n) (x : X), (μ_test i).real {ω | X_seq i k ω = x} = P i x)
        {Δ : ℝ} (_ : 0 < Δ),
        bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
          ∫ ω_train : Ω_train,
            (2 * (M : ℝ) * Real.exp (-(n : ℝ) *
                (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) +
              2 * (M : ℝ) * Real.exp (-(n : ℝ) *
                (2 * trainingTestRatio N n *
                  ((minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) /
                    (Fintype.card X : ℝ)) ^ 2 -
                  Real.log (Fintype.card X : ℝ) / (n : ℝ)))) ∂μ_train) := by
  intro hClaim
  have hexp := refLarge_inst_bayesian hClaim (Δ := (1 / 2 : ℝ)) (by norm_num)
  have hint_add :
      (∫ ω_train : refLargeTrainSpace,
          (2 * (2 : ℝ) * Real.exp (-(refLargeNTest : ℝ) *
              ((1 / 2 : ℝ) ^ 2 / 2 - 2 * Real.log ((2 : ℝ) - 1) / (refLargeNTest : ℝ))) +
            2 * (2 : ℝ) * Real.exp (-(refLargeNTest : ℝ) *
              (2 * trainingTestRatio refLargeNTrain refLargeNTest *
                ((minPairwiseTvDist (by decide : 2 ≤ 2)
                    (empiricalNominalDist refLargeYTrain ω_train) - 1 / 2) /
                  (Fintype.card (Fin 101) : ℝ)) ^ 2 -
                Real.log (Fintype.card (Fin 101) : ℝ) / (refLargeNTest : ℝ))))
            ∂refLargeMuTrain) =
        2 * (2 : ℝ) * Real.exp (-(refLargeNTest : ℝ) *
            ((1 / 2 : ℝ) ^ 2 / 2 - 2 * Real.log ((2 : ℝ) - 1) / (refLargeNTest : ℝ))) +
          ∫ ω_train : refLargeTrainSpace,
            2 * (2 : ℝ) * Real.exp (-(refLargeNTest : ℝ) *
              (2 * trainingTestRatio refLargeNTrain refLargeNTest *
                ((minPairwiseTvDist (by decide : 2 ≤ 2)
                    (empiricalNominalDist refLargeYTrain ω_train) - 1 / 2) /
                  (Fintype.card (Fin 101) : ℝ)) ^ 2 -
                Real.log (Fintype.card (Fin 101) : ℝ) / (refLargeNTest : ℝ)))
            ∂refLargeMuTrain := by
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  simp only [Nat.cast_ofNat] at hexp hint_add
  rw [hint_add] at hexp
  have herr := refLarge_bayesianPlugInError_ge
  have h1 := refLarge_first_term_lt
  have h2 := refLarge_integral_prop3_lt
  linarith

/-- **Case-2 Refutation of Theorem 2 (`\label{thm:thm_2}`, `\eqref{eq:upper_bound_3}`,
`Afser2020.tex:314–319`), large-alphabet ($n < |\mathcal{X}|$) almost-everywhere form.**
Even under the strict large-alphabet condition $n < |\mathcal{X}|$ and with $\Delta$ chosen via
the paper's optimal formula `\eqref{eq:delta_2}`, the claim that `bayesianPlugInError` is bounded
$\mu_{\mathrm{train}}$-almost everywhere by the empirical-separation formula of Theorem 2 is false
(witnessed on `refutedLargeBinaryDist` with $n = 100 < 101 = |\mathcal{X}|$ at
$\omega_0 = \mathrm{refLargeOmega0}$ with $\mu_{\mathrm{train}}(\{\omega_0\}) > 0$). -/
theorem theorem2_largeAlphabet_ae_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
        [∀ i, IsProbabilityMeasure (μ_test i)]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n) (_ : n < Fintype.card X)
        {π : Fin M → ℝ} (_ : IsProbDist π) (_ : ∀ i, 0 < π i)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {X_seq : ∀ i, Fin n → Ω_test i → X}
        (_ : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
        (_ : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
        (_ : ∀ (i : Fin M) (k : Fin n) (x : X), (μ_test i).real {ω | X_seq i k ω = x} = P i x),
        ∀ᵐ ω_train ∂μ_train,
          bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (2 * trainingTestRatio N n *
                  minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) ^ 2 /
                  ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2 -
                max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
                  (Real.log (Fintype.card X : ℝ) / (n : ℝ))))) := by
  intro hClaim
  have hae := refLarge_inst_bayesian hClaim
  have hmem := refLarge_eval_at_omega0_of_ae hae
  have herr := refLarge_bayesianPlugInError_ge
  have hrhs := refLarge_thm2_rhs_omega0_lt
  linarith

/-- **Case-2 Refutation of Theorem 2 (`\label{thm:thm_2}`, `\eqref{eq:upper_bound_3}`,
`Afser2020.tex:314–319`), almost-everywhere form (without restricting $n < |\mathcal{X}|$).** -/
theorem theorem2_ae_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
        [∀ i, IsProbabilityMeasure (μ_test i)]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n)
        {π : Fin M → ℝ} (_ : IsProbDist π) (_ : ∀ i, 0 < π i)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {X_seq : ∀ i, Fin n → Ω_test i → X}
        (_ : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
        (_ : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
        (_ : ∀ (i : Fin M) (k : Fin n) (x : X), (μ_test i).real {ω | X_seq i k ω = x} = P i x),
        ∀ᵐ ω_train ∂μ_train,
          bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (2 * trainingTestRatio N n *
                  minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) ^ 2 /
                  ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2 -
                max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
                  (Real.log (Fintype.card X : ℝ) / (n : ℝ))))) := by
  intro hClaim
  apply theorem2_largeAlphabet_ae_refuted
  intro M N n X Ω_train Ω_test _ _ _ _ _ _ μ_train _ _ μ_test _ hM hN hn _ π hπ hπ_pos P hP
    hP_pos hP_sep hP_nonorth Y_train hY_meas hY_full hY_indep hY_dist X_seq hX_meas hX_indep hX_dist
  exact hClaim μ_train μ_test hM hN hn hπ hπ_pos hP hP_pos hP_sep hP_nonorth
    hY_meas hY_full hY_indep hY_dist hX_meas hX_indep hX_dist

/-- **Case-2 Refutation of Theorem 2 (`\label{thm:thm_2}`, `\eqref{eq:upper_bound_3}`,
`Afser2020.tex:314–319`), pointwise empirical-constant form (with $n < |\mathcal{X}|$).** -/
theorem theorem2_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
        [∀ i, IsProbabilityMeasure (μ_test i)]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n) (_ : n < Fintype.card X)
        {π : Fin M → ℝ} (_ : IsProbDist π) (_ : ∀ i, 0 < π i)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {X_seq : ∀ i, Fin n → Ω_test i → X}
        (_ : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
        (_ : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
        (_ : ∀ (i : Fin M) (k : Fin n) (x : X), (μ_test i).real {ω | X_seq i k ω = x} = P i x)
        (ω_train : Ω_train),
        bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
          2 * (M : ℝ) * Real.exp (-(n : ℝ) *
            (2 * trainingTestRatio N n *
                minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) ^ 2 /
                ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2 -
              max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
                (Real.log (Fintype.card X : ℝ) / (n : ℝ))))) := by
  intro hClaim
  apply theorem2_largeAlphabet_ae_refuted
  intro M N n X Ω_train Ω_test _ _ _ _ _ _ μ_train _ _ μ_test _ hM hN hn hLarge π hπ hπ_pos
    P hP hP_pos hP_sep hP_nonorth Y_train hY_meas hY_full hY_indep hY_dist X_seq hX_meas hX_indep
    hX_dist
  exact ae_of_all μ_train fun ω_train ↦
    hClaim μ_train μ_test hM hN hn hLarge hπ hπ_pos hP hP_pos hP_sep hP_nonorth
      hY_meas hY_full hY_indep hY_dist hX_meas hX_indep hX_dist ω_train

/-- **Case-2 Refutation of Theorem 2 (`\label{thm:thm_2}`, `\eqref{eq:upper_bound_3}`,
`Afser2020.tex:314–319`), conditional-on-training-sample form (with $n < |\mathcal{X}|$).**
Even when interpreted as the conditional Bayesian test error given a fixed training outcome
$\omega_{\mathrm{train}}$, the bound fails $\mu_{\mathrm{train}}$-almost everywhere (witnessed at
$\omega_0 = \mathrm{refLargeOmega0}$ with $n = 100 < 101 = |\mathcal{X}|$). -/
theorem theorem2_conditional_refuted :
    ¬ (∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
        [∀ i, IsProbabilityMeasure (μ_test i)]
        (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n) (_ : n < Fintype.card X)
        {π : Fin M → ℝ} (_ : IsProbDist π) (_ : ∀ i, 0 < π i)
        {P : Fin M → X → ℝ} (_ : ∀ i, IsProbDist (P i))
        (_ : ∀ i a, 0 < P i a) (_ : 0 < minPairwiseTvDist hM P)
        (_ : ∀ i j : Fin M, i ≠ j → finTvDist (P i) (P j) < 1)
        {Y_train : Fin M → Fin N → Ω_train → X}
        (_ : ∀ (i : Fin M) (k : Fin N), Measurable (Y_train i k))
        (_ : iIndepFun (fun p : Fin M × Fin N ↦ Y_train p.1 p.2) μ_train)
        (_ : ∀ i : Fin M, iIndepFun (Y_train i) μ_train)
        (_ : ∀ (i : Fin M) (k : Fin N) (x : X), μ_train.real {ω | Y_train i k ω = x} = P i x)
        {X_seq : ∀ i, Fin n → Ω_test i → X}
        (_ : ∀ (i : Fin M) (k : Fin n), Measurable (X_seq i k))
        (_ : ∀ i : Fin M, iIndepFun (X_seq i) (μ_test i))
        (_ : ∀ (i : Fin M) (k : Fin n) (x : X), (μ_test i).real {ω | X_seq i k ω = x} = P i x),
        ∀ᵐ ω_train ∂μ_train,
          (∑ i : Fin M, π i *
            (μ_test i).real {ω_test : Ω_test i |
              dglDecision hM (empiricalNominalDist Y_train ω_train) (X_seq i) ω_test ≠ i}) ≤
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (2 * trainingTestRatio N n *
                  minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) ^ 2 /
                  ((Fintype.card X : ℝ) + 2 * Real.sqrt (trainingTestRatio N n)) ^ 2 -
                max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
                  (Real.log (Fintype.card X : ℝ) / (n : ℝ))))) := by
  intro hClaim
  have hae := refLarge_inst_bayesian hClaim
  have hmem := refLarge_eval_at_omega0_of_ae hae
  have hlecam := refLarge_leCam_lower_of_set (empiricalNominalDist refLargeYTrain refLargeOmega0)
  have hrhs := refLarge_thm2_rhs_omega0_lt
  linarith

end LargeDisproofs

end Papers.arxiv_2108_12607

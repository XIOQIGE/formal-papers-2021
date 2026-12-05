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
# Case-2 Refutations of Small-Alphabet Empirical-Constant Bounds (`arXiv:2108.12607v1`)

This module formalizes standing-hypothesis non-vacuity and complete standard-Lean-axiom
counterexample disproofs for the Section III-A compiled claims of Hüseyin Afşer, *Statistical
Classification via Robust Hypothesis Testing: Non-Asymptotic and Simple Bounds*
(`arXiv:2108.12607v1`), that treat random empirical distributions
$T_i = \hat{T}_i(\omega_{\mathrm{train}})$ as deterministic constants inside Hoeffding and
unquantified upper bounds (Section III-B large-alphabet refutations appear in
`Papers.arxiv_2108_12607.RefutedLargeAlphabet`):

1. **Counterexample model and standing-hypothesis non-vacuity**:
   - Full-support, pairwise separated binary distributions `refutedBinaryDist` on
     $\mathcal{X} = \mathrm{Fin}\,2$ with bias $\eta = 10^{-5}$ (`minPairwiseTvDist = 1 / 50000`),
     uniform prior $\pi = (1/2, 1/2)$, and $N = n = 5000$ ($\alpha = 1$).
   - Public non-vacuity theorem `standing_hypotheses_nonvacuous` verifying that all standing and
     local paper hypotheses (finite nonempty alphabet, strictly positive prior, full-support
     strictly separated non-orthogonal source distributions, mutually independent training
     sequences, i.i.d. test sequences) are jointly satisfied.
   - Le Cam two-point lower bound `9 / 20 ≤ bayesianPlugInError` (and even conditionally on
     the extremal sample $\omega_0$) together with `2 / 5 ≤ μ_train.real (phiEvent hM P Δ Y_train)ᶜ`
     for every margin $\Delta \ge 0$.
2. **Formal Case-2 disproofs for Section III-A** (under ALL standing and local paper hypotheses,
   in pointwise, almost-everywhere, expectation, and conditional interpretations):
   - Proposition 1 (`\label{thm:prop_1}`, `\eqref{eq:phi_bound}`, `Afser2020.tex:215, 360`):
     `proposition1_ae_refuted`, `proposition1_refuted`, `proposition1_expectation_refuted`.
   - Two-term small-alphabet bound (`\eqref{eq:phi_upper_bound}`, `Afser2020.tex:220–222`):
     `twoTermSubset_ae_refuted`, `twoTermSubset_refuted`, `twoTermSubset_expectation_refuted`.
   - Theorem 1 (`\label{thm:thm_1}`, `Afser2020.tex:232`):
     `theorem1_ae_refuted`, `theorem1_refuted`, `theorem1_conditional_refuted`.

## Main declarations

- `Papers.arxiv_2108_12607.refutedBinaryDist`,
  `Papers.arxiv_2108_12607.isProbDist_refutedBinaryDist`,
  `Papers.arxiv_2108_12607.minPairwiseTvDist_refutedBinaryDist_eq`,
  `Papers.arxiv_2108_12607.standing_hypotheses_nonvacuous`
- `Papers.arxiv_2108_12607.proposition1_ae_refuted`,
  `Papers.arxiv_2108_12607.proposition1_refuted`,
  `Papers.arxiv_2108_12607.proposition1_expectation_refuted`
- `Papers.arxiv_2108_12607.twoTermSubset_ae_refuted`,
  `Papers.arxiv_2108_12607.twoTermSubset_refuted`,
  `Papers.arxiv_2108_12607.twoTermSubset_expectation_refuted`
- `Papers.arxiv_2108_12607.theorem1_ae_refuted`,
  `Papers.arxiv_2108_12607.theorem1_refuted`,
  `Papers.arxiv_2108_12607.theorem1_conditional_refuted`

## Source correspondence

- Counterexamples and refutations for Section III-A (`\label{thm:prop_1}`, `\eqref{eq:phi_bound}`,
  `\eqref{eq:phi_upper_bound}`, Appendix A) in
  `Afser2020.tex`.

## Formalization Notes

- Detailed analysis and line-by-line documentation appear in `README.md#formalization-notes`.
- Note that Corollary 1 and Corollary 2 are proved
  unconditionally without using the refuted intermediate claims in
  `Papers.arxiv_2108_12607.ClassificationBounds` and
  `Papers.arxiv_2108_12607.LargeAlphabet`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2108_12607

/-! ### 1. Binary Counterexample Family and Standing-Hypothesis Non-Vacuity -/

section CounterexampleModel

/-- Binary counterexample source distributions on `Fin 2`:
$P_0 = (1/2 + 10^{-5}, 1/2 - 10^{-5})$ and $P_1 = (1/2 - 10^{-5}, 1/2 + 10^{-5})$. -/
def refutedBinaryDist (i a : Fin 2) : ℝ :=
  if i = a then 1 / 2 + 1 / 100000 else 1 / 2 - 1 / 100000

/-- Unfolding formula for `refutedBinaryDist`. -/
lemma refutedBinaryDist_def (i a : Fin 2) :
    refutedBinaryDist i a =
      if i = a then 1 / 2 + 1 / 100000 else 1 / 2 - 1 / 100000 := by
  unfold refutedBinaryDist; rfl

/-- Every entry of `refutedBinaryDist` is strictly positive. -/
lemma refutedBinaryDist_pos (i a : Fin 2) : 0 < refutedBinaryDist i a := by
  rw [refutedBinaryDist_def]
  fin_cases i <;> fin_cases a <;> norm_num

/-- Each `refutedBinaryDist i` is a valid probability distribution on `Fin 2`. -/
theorem isProbDist_refutedBinaryDist (i : Fin 2) :
    IsProbDist (refutedBinaryDist i) := by
  constructor
  · intro a
    exact (refutedBinaryDist_pos i a).le
  · rw [Fin.sum_univ_two]
    fin_cases i <;> norm_num [refutedBinaryDist_def]

/-- Pairwise total variation distance between `refutedBinaryDist 0` and `refutedBinaryDist 1` is
$1 / 50000$. -/
lemma finTvDist_refutedBinaryDist_eq {i j : Fin 2} (hij : i ≠ j) :
    finTvDist (refutedBinaryDist i) (refutedBinaryDist j) = 1 / 50000 := by
  rw [finTvDist_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    first
    | contradiction
    | (simp [refutedBinaryDist_def]; norm_num)

/-- Minimum pairwise total variation distance of `refutedBinaryDist` is $1 / 50000 > 0$. -/
theorem minPairwiseTvDist_refutedBinaryDist_eq :
    minPairwiseTvDist (by decide : 2 ≤ 2) refutedBinaryDist = 1 / 50000 := by
  apply le_antisymm
  · exact (minPairwiseTvDist_le (by decide : 2 ≤ 2) refutedBinaryDist (by decide : (0 : Fin 2) ≠ 1)
      ).trans_eq (finTvDist_refutedBinaryDist_eq (by decide))
  · rw [le_minPairwiseTvDist_iff]
    intro i j hij
    exact (finTvDist_refutedBinaryDist_eq hij).ge

private abbrev refN : ℕ := 5000
private abbrev refTrainSpace : Type := Fin 2 × Fin refN → Fin 2
private abbrev refTestSpace : Type := Fin refN → Fin 2

private def refPi : Fin 2 → ℝ := fun _ ↦ 1 / 2

private lemma isProbDist_refPi : IsProbDist refPi :=
  ⟨fun _ ↦ by norm_num [refPi], by norm_num [refPi]⟩

private lemma refPi_pos (i : Fin 2) : 0 < refPi i := by norm_num [refPi]

private def refPMeas (i : Fin 2) : Measure (Fin 2) :=
  (isProbDist_refutedBinaryDist i).toPMF.toMeasure

private instance instIsProbMeasureRefPMeas (i : Fin 2) : IsProbabilityMeasure (refPMeas i) := by
  unfold refPMeas
  infer_instance

private def refMuTrain : Measure refTrainSpace :=
  Measure.pi fun p : Fin 2 × Fin refN ↦ refPMeas p.1

private instance instIsProbMeasureRefMuTrain : IsProbabilityMeasure refMuTrain := by
  unfold refMuTrain
  infer_instance

private def refMuTest (i : Fin 2) : Measure refTestSpace :=
  Measure.pi fun _ : Fin refN ↦ refPMeas i

private instance instIsProbMeasureRefMuTest (i : Fin 2) : IsProbabilityMeasure (refMuTest i) := by
  unfold refMuTest
  infer_instance

private def refYTrain (i : Fin 2) (k : Fin refN) (ω : refTrainSpace) : Fin 2 := ω (i, k)
private def refXSeq (_i : Fin 2) (k : Fin refN) (ω : refTestSpace) : Fin 2 := ω k

private lemma refYTrain_meas (i : Fin 2) (k : Fin refN) : Measurable (refYTrain i k) :=
  measurable_pi_apply (i, k)

private lemma refYTrain_full_indep :
    iIndepFun (fun p : Fin 2 × Fin refN ↦ refYTrain p.1 p.2) refMuTrain :=
  ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

private lemma refYTrain_indep (i : Fin 2) : iIndepFun (refYTrain i) refMuTrain := by
  unfold refYTrain
  exact refYTrain_full_indep.precomp fun _ _ h ↦ (Prod.mk.inj h).2

private lemma refYTrain_dist (i : Fin 2) (k : Fin refN) (x : Fin 2) :
    refMuTrain.real {ω | refYTrain i k ω = x} = refutedBinaryDist i x := by
  have hmap :=
    (MeasureTheory.measurePreserving_eval (fun p : Fin 2 × Fin refN ↦ refPMeas p.1) (i, k)).map_eq
  have hset : {ω : refTrainSpace | refYTrain i k ω = x} = refYTrain i k ⁻¹' {x} := rfl
  rw [measureReal_def, hset, ← Measure.map_apply (refYTrain_meas i k) (measurableSet_singleton x)]
  have heval : refYTrain i k = Function.eval (i, k) := rfl
  rw [heval, show refMuTrain = Measure.pi fun p : Fin 2 × Fin refN ↦ refPMeas p.1 from rfl, hmap]
  simp only [refPMeas]
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    (isProbDist_refutedBinaryDist i).toReal_toPMF_apply]

private lemma refXSeq_meas (i : Fin 2) (k : Fin refN) : Measurable (refXSeq i k) :=
  measurable_pi_apply k

private lemma refXSeq_indep (i : Fin 2) : iIndepFun (refXSeq i) (refMuTest i) :=
  ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

private lemma refXSeq_dist (i : Fin 2) (k : Fin refN) (x : Fin 2) :
    (refMuTest i).real {ω | refXSeq i k ω = x} = refutedBinaryDist i x := by
  have hmap :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin refN ↦ refPMeas i) k).map_eq
  have hset : {ω : refTestSpace | refXSeq i k ω = x} = refXSeq i k ⁻¹' {x} := rfl
  rw [measureReal_def, hset, ← Measure.map_apply (refXSeq_meas i k) (measurableSet_singleton x)]
  have heval : refXSeq i k = Function.eval k := rfl
  rw [heval, show refMuTest i = Measure.pi fun _ : Fin refN ↦ refPMeas i from rfl, hmap]
  simp only [refPMeas]
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    (isProbDist_refutedBinaryDist i).toReal_toPMF_apply]

private lemma probTvDist_toPMF_toMeasure {Q₁ Q₂ : Fin 2 → ℝ}
    (hQ₁ : IsProbDist Q₁) (hQ₂ : IsProbDist Q₂) :
    probTvDist hQ₁.toPMF.toMeasure hQ₂.toPMF.toMeasure = finTvDist Q₁ Q₂ := by
  rw [probTvDist_def, ← finTvDist_toProbDist_eq_half_tvDist,
    hQ₁.toProbDist_toPMF, hQ₂.toProbDist_toPMF]

private lemma ref_probTvDist_muTest_le :
    probTvDist (refMuTest 1) (refMuTest 0) ≤ 1 / 10 := by
  unfold refMuTest
  have hsum := probTvDist_pi_le_sum_probTvDist
    (fun _ : Fin refN ↦ refPMeas 1) (fun _ : Fin refN ↦ refPMeas 0)
  have hcoord : probTvDist (refPMeas 1) (refPMeas 0) = 1 / 50000 := by
    unfold refPMeas
    rw [probTvDist_toPMF_toMeasure
        (isProbDist_refutedBinaryDist 1) (isProbDist_refutedBinaryDist 0),
      finTvDist_refutedBinaryDist_eq (by decide)]
  refine hsum.trans_eq ?_
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num [refN]

private lemma ref_leCam_lower_of_set (T : Fin 2 → Fin 2 → ℝ) :
    (9 / 20 : ℝ) ≤
      ∑ i : Fin 2, refPi i *
        (refMuTest i).real {ω_test : refTestSpace | dglDecision (by decide : 2 ≤ 2) T
          (refXSeq i) ω_test ≠ i} := by
  let E : Set refTestSpace :=
    {ω_test | dglDecision (by decide : 2 ≤ 2) T (refXSeq 0) ω_test ≠ 0}
  have hE_meas : MeasurableSet E := (Set.toFinite E).measurableSet
  have hE0 :
      {ω_test : refTestSpace | dglDecision (by decide : 2 ≤ 2) T (refXSeq 0) ω_test ≠ 0} = E :=
    rfl
  have hE1 :
      {ω_test : refTestSpace | dglDecision (by decide : 2 ≤ 2) T (refXSeq 1) ω_test ≠ 1} = Eᶜ := by
    ext ω_test
    change dglDecision (by decide : 2 ≤ 2) T (refXSeq 1) ω_test ≠ 1 ↔
      ¬ (dglDecision (by decide : 2 ≤ 2) T (refXSeq 0) ω_test ≠ 0)
    have hX : refXSeq 1 = refXSeq 0 := rfl
    rw [hX, not_not]
    have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
    rcases hfin2 (dglDecision (by decide : 2 ≤ 2) T (refXSeq 0) ω_test) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Fin.sum_univ_two, hE0, hE1, probReal_compl_eq_one_sub hE_meas]
  have hdiff :
      (refMuTest 1).real E - (refMuTest 0).real E ≤ probTvDist (refMuTest 1) (refMuTest 0) :=
    (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist (refMuTest 1) (refMuTest 0) hE_meas)
  have htv := ref_probTvDist_muTest_le
  have hpi0 : refPi 0 = 1 / 2 := rfl
  have hpi1 : refPi 1 = 1 / 2 := rfl
  rw [hpi0, hpi1]
  linarith

private lemma ref_bayesianPlugInError_ge :
    (9 / 20 : ℝ) ≤
      bayesianPlugInError (by decide : 2 ≤ 2) refMuTrain refMuTest refPi refYTrain refXSeq := by
  rw [bayesianPlugInError_def]
  let E : Set (refTrainSpace × refTestSpace) :=
    {p | dglDecision (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain p.1) (refXSeq 0) p.2 ≠ 0}
  have hE_meas : MeasurableSet E :=
    measurableSet_dglDecision_plugIn_ne (by decide : 2 ≤ 2) refYTrain_meas (refXSeq_meas 0) 0
  have hE0 :
      {p : refTrainSpace × refTestSpace |
        dglDecision (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain p.1) (refXSeq 0) p.2 ≠ 0} =
        E := rfl
  have hE1 :
      {p : refTrainSpace × refTestSpace |
        dglDecision (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain p.1) (refXSeq 1) p.2 ≠ 1} =
        Eᶜ := by
    ext p
    change dglDecision (by decide : 2 ≤ 2)
        (empiricalNominalDist refYTrain p.1) (refXSeq 1) p.2 ≠ 1 ↔
      ¬ (dglDecision (by decide : 2 ≤ 2)
        (empiricalNominalDist refYTrain p.1) (refXSeq 0) p.2 ≠ 0)
    have hX : refXSeq 1 = refXSeq 0 := rfl
    rw [hX, not_not]
    have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
    rcases hfin2 (dglDecision (by decide : 2 ≤ 2)
        (empiricalNominalDist refYTrain p.1) (refXSeq 0) p.2) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Fin.sum_univ_two, hE0, hE1, probReal_compl_eq_one_sub hE_meas]
  have htv_prod :
      probTvDist (refMuTrain.prod (refMuTest 1)) (refMuTrain.prod (refMuTest 0)) ≤
        probTvDist (refMuTest 1) (refMuTest 0) := by
    have hbin := probTvDist_prod_le refMuTrain refMuTrain (refMuTest 1) (refMuTest 0)
    rw [probTvDist_self, zero_add, zero_mul, sub_zero] at hbin
    exact hbin
  have hdiff :
      (refMuTrain.prod (refMuTest 1)).real E - (refMuTrain.prod (refMuTest 0)).real E ≤
        probTvDist (refMuTrain.prod (refMuTest 1)) (refMuTrain.prod (refMuTest 0)) :=
    (le_abs_self _).trans
      (abs_measureReal_sub_le_probTvDist
        (refMuTrain.prod (refMuTest 1)) (refMuTrain.prod (refMuTest 0)) hE_meas)
  have htv := ref_probTvDist_muTest_le
  have hpi0 : refPi 0 = 1 / 2 := rfl
  have hpi1 : refPi 1 = 1 / 2 := rfl
  rw [hpi0, hpi1]
  linarith

private lemma finTvDist_finTwo_eq_abs_zero {Q R : Fin 2 → ℝ}
    (hQ : IsProbDist Q) (hR : IsProbDist R) :
    finTvDist Q R = |Q 0 - R 0| := by
  rw [finTvDist_apply, Fin.sum_univ_two]
  have hQsum : Q 0 + Q 1 = 1 := by simpa [Fin.sum_univ_two] using hQ.sum_eq_one
  have hRsum : R 0 + R 1 = 1 := by simpa [Fin.sum_univ_two] using hR.sum_eq_one
  have hdiff : Q 1 - R 1 = -(Q 0 - R 0) := by linarith
  rw [hdiff, abs_neg]
  ring

private lemma minPairwiseTvDist_finTwo_eq (T : Fin 2 → Fin 2 → ℝ) :
    minPairwiseTvDist (by decide : 2 ≤ 2) T = finTvDist (T 0) (T 1) := by
  apply le_antisymm
  · exact minPairwiseTvDist_le (by decide : 2 ≤ 2) T (by decide : (0 : Fin 2) ≠ 1)
  · rw [le_minPairwiseTvDist_iff]
    intro i j hij
    have hpair : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases hpair i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_rfl
    · rw [finTvDist_comm]

private lemma minPairwiseTvDistFrom_finTwo_zero (T : Fin 2 → Fin 2 → ℝ) :
    minPairwiseTvDistFrom (by decide : 2 ≤ 2) T 0 = finTvDist (T 0) (T 1) := by
  apply le_antisymm
  · exact minPairwiseTvDistFrom_le (by decide : 2 ≤ 2) T (by decide : (1 : Fin 2) ≠ 0)
  · rw [le_minPairwiseTvDistFrom_iff]
    intro j hj
    have hj1 : j = 1 := by omega
    subst hj1
    exact le_rfl

private lemma minPairwiseTvDistFrom_finTwo_one (T : Fin 2 → Fin 2 → ℝ) :
    minPairwiseTvDistFrom (by decide : 2 ≤ 2) T 1 = finTvDist (T 1) (T 0) := by
  apply le_antisymm
  · exact minPairwiseTvDistFrom_le (by decide : 2 ≤ 2) T (by decide : (0 : Fin 2) ≠ 1)
  · rw [le_minPairwiseTvDistFrom_iff]
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact le_rfl

private lemma offDiag_sub_sq_finTwo_eq (T : Fin 2 → Fin 2 → ℝ) (Δ : ℝ) :
    (offDiagPairs 2).inf' (offDiagPairs_nonempty (by decide : 2 ≤ 2))
        (fun p ↦ (finTvDist (T p.1) (T p.2) - Δ) ^ 2) =
      (minPairwiseTvDist (by decide : 2 ≤ 2) T - Δ) ^ 2 := by
  rw [minPairwiseTvDist_finTwo_eq]
  apply le_antisymm
  · exact Finset.inf'_le (f := fun p : Fin 2 × Fin 2 ↦ (finTvDist (T p.1) (T p.2) - Δ) ^ 2)
      (mem_offDiagPairs_iff (p := (0, 1)).mpr (by decide : (0 : Fin 2) ≠ 1))
  · rw [Finset.le_inf'_iff]
    rintro ⟨i, j⟩ hij
    have hne : i ≠ j := mem_offDiagPairs_iff.mp hij
    have hpair : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases hpair i j hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_rfl
    · rw [finTvDist_comm (T 1) (T 0)]

private lemma ref_phiEvent_compl_ge {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (2 / 5 : ℝ) ≤
      refMuTrain.real
        (phiEvent (by decide : 2 ≤ 2) refutedBinaryDist Δ refYTrain)ᶜ := by
  let B : Set refTrainSpace :=
    {ω | empiricalNominalDist refYTrain ω 0 0 ≤ empiricalNominalDist refYTrain ω 1 0}
  let B' : Set refTrainSpace :=
    {ω | empiricalNominalDist refYTrain ω 1 0 ≤ empiricalNominalDist refYTrain ω 0 0}
  have hB_sub :
      B ⊆ (phiEvent (by decide : 2 ≤ 2) refutedBinaryDist Δ refYTrain)ᶜ := by
    intro ω hωB hωPhi
    rw [mem_phiEvent_iff] at hωPhi
    have h0 := hωPhi 0
    have h1 := hωPhi 1
    have hT0_prob := isProbDist_empiricalNominalDist (by decide : 0 < refN) refYTrain ω 0
    have hT1_prob := isProbDist_empiricalNominalDist (by decide : 0 < refN) refYTrain ω 1
    have hP0_prob := isProbDist_refutedBinaryDist 0
    have hP1_prob := isProbDist_refutedBinaryDist 1
    rw [minPairwiseTvDistFrom_finTwo_zero, finTvDist_finTwo_eq_abs_zero hT0_prob hT1_prob,
      finTvDist_finTwo_eq_abs_zero hT0_prob hP0_prob] at h0
    rw [minPairwiseTvDistFrom_finTwo_one, finTvDist_finTwo_eq_abs_zero hT1_prob hT0_prob,
      finTvDist_finTwo_eq_abs_zero hT1_prob hP1_prob] at h1
    have hle : empiricalNominalDist refYTrain ω 0 0 ≤ empiricalNominalDist refYTrain ω 1 0 := hωB
    rw [abs_sub_comm (empiricalNominalDist refYTrain ω 0 0)
      (empiricalNominalDist refYTrain ω 1 0)] at h0
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h0 h1
    have hp0 : refutedBinaryDist 0 0 = 1 / 2 + 1 / 100000 := by
      simp [refutedBinaryDist_def]
    have hp1 : refutedBinaryDist 1 0 = 1 / 2 - 1 / 100000 := by
      simp [refutedBinaryDist_def]
    have ha0 : refutedBinaryDist 0 0 - empiricalNominalDist refYTrain ω 0 0 ≤
        |empiricalNominalDist refYTrain ω 0 0 - refutedBinaryDist 0 0| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have ha1 : empiricalNominalDist refYTrain ω 1 0 - refutedBinaryDist 1 0 ≤
        |empiricalNominalDist refYTrain ω 1 0 - refutedBinaryDist 1 0| :=
      le_abs_self _
    linarith
  have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
  let unifDist : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hunif_prob : IsProbDist unifDist := ⟨fun _ ↦ by norm_num [unifDist], by norm_num [unifDist]⟩
  let unifMeas : Measure (Fin 2) := hunif_prob.toPMF.toMeasure
  have : IsProbabilityMeasure unifMeas := by unfold unifMeas; infer_instance
  let μ_unif : Measure refTrainSpace := Measure.pi fun _ : Fin 2 × Fin refN ↦ unifMeas
  have : IsProbabilityMeasure μ_unif := by unfold μ_unif; infer_instance
  let eIdx : Fin 2 × Fin refN ≃ Fin 2 × Fin refN :=
    Equiv.prodCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin refN))
  let em : refTrainSpace ≃ᵐ refTrainSpace :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × Fin refN ↦ Fin 2) eIdx
  have hem_map : μ_unif.map em = μ_unif := by
    simpa [μ_unif] using Measure.pi_map_piCongrLeft eIdx (fun _ : Fin 2 × Fin refN ↦ unifMeas)
  have hem_apply : ∀ (ω : refTrainSpace) (i : Fin 2) (k : Fin refN),
      em ω (i, k) = ω (Equiv.swap (0 : Fin 2) 1 i, k) := by
    intro ω i k
    have h1 : em ω (i, k) = ω (eIdx.symm (i, k)) := by
      change (Equiv.piCongrLeft (fun _ : Fin 2 × Fin refN ↦ Fin 2) eIdx ω) (i, k) = _
      rw [Equiv.piCongrLeft_apply_eq_cast (P := fun _ ↦ Fin 2) ω (i, k)]
      rfl
    rw [h1]
    have h2 : eIdx.symm (i, k) = (Equiv.swap (0 : Fin 2) 1 i, k) := by
      simp [eIdx]
    rw [h2]
  have hpre : em ⁻¹' B = B' := by
    ext ω
    change empiricalNominalDist refYTrain (em ω) 0 0 ≤ empiricalNominalDist refYTrain (em ω) 1 0 ↔
      empiricalNominalDist refYTrain ω 1 0 ≤ empiricalNominalDist refYTrain ω 0 0
    simp only [empiricalNominalDist_eq_seq, empiricalNominalDistSeq_def, refYTrain, hem_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hB'_eq : μ_unif.real B' = μ_unif.real B := by
    rw [← hpre, measureReal_def, ← Measure.map_apply em.measurable hB_meas, hem_map,
      ← measureReal_def]
  have huniv : B ∪ B' = Set.univ := by
    ext ω
    simp only [B, B', Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total _ _
  have hunif_half : (1 / 2 : ℝ) ≤ μ_unif.real B := by
    have h1 : (1 : ℝ) = μ_unif.real (B ∪ B') := by rw [huniv, probReal_univ]
    have h2 := measureReal_union_le (μ := μ_unif) B B'
    linarith [hB'_eq]
  have htv_unif : probTvDist μ_unif refMuTrain ≤ 1 / 10 := by
    unfold μ_unif refMuTrain
    have hsum := probTvDist_pi_le_sum_probTvDist
      (fun _ : Fin 2 × Fin refN ↦ unifMeas) (fun p : Fin 2 × Fin refN ↦ refPMeas p.1)
    have hcoord : ∀ p : Fin 2 × Fin refN,
        probTvDist unifMeas (refPMeas p.1) = 1 / 100000 := fun p ↦ by
      unfold unifMeas refPMeas
      rw [probTvDist_toPMF_toMeasure hunif_prob (isProbDist_refutedBinaryDist p.1),
        finTvDist_apply, Fin.sum_univ_two]
      have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
      rcases hfin2 p.1 with h0 | h1
      · simp [h0, unifDist, refutedBinaryDist_def]; norm_num
      · simp [h1, unifDist, refutedBinaryDist_def]; norm_num
    refine hsum.trans_eq ?_
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num [refN]
  have hdiff : μ_unif.real B - refMuTrain.real B ≤ probTvDist μ_unif refMuTrain :=
    (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist μ_unif refMuTrain hB_meas)
  have hB_le : refMuTrain.real B ≤
      refMuTrain.real (phiEvent (by decide : 2 ≤ 2) refutedBinaryDist Δ refYTrain)ᶜ :=
    measureReal_mono hB_sub (measure_ne_top _ _)
  linarith

private def refOmega0 : refTrainSpace := fun p ↦ p.1

private lemma refOmega0_pos : 0 < refMuTrain.real {refOmega0} := by
  have hsing : refMuTrain {refOmega0} =
      ∏ p : Fin 2 × Fin refN, refPMeas p.1 {refOmega0 p} := by
    unfold refMuTrain
    exact Measure.pi_singleton (fun p : Fin 2 × Fin refN ↦ refPMeas p.1) refOmega0
  have hprod_ne : (∏ p : Fin 2 × Fin refN, refPMeas p.1 {refOmega0 p}) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_
    unfold refPMeas
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsProbDist.toPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact refutedBinaryDist_pos p.1 (refOmega0 p)
  have hne_top : (∏ p : Fin 2 × Fin refN, refPMeas p.1 {refOmega0 p}) ≠ ⊤ :=
    hsing ▸ measure_ne_top refMuTrain {refOmega0}
  rw [measureReal_def, hsing]
  exact ENNReal.toReal_pos hprod_ne hne_top

private lemma minPairwiseTvDist_refOmega0_eq :
    minPairwiseTvDist (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain refOmega0) = 1 := by
  rw [minPairwiseTvDist_finTwo_eq]
  have h0_prob := isProbDist_empiricalNominalDist (by decide : 0 < refN) refYTrain refOmega0 0
  have h1_prob := isProbDist_empiricalNominalDist (by decide : 0 < refN) refYTrain refOmega0 1
  rw [finTvDist_finTwo_eq_abs_zero h0_prob h1_prob,
    empiricalNominalDist_eq_seq, empiricalNominalDist_eq_seq,
    empiricalNominalDistSeq_def, empiricalNominalDistSeq_def]
  have h00 :
      (refN : ℝ)⁻¹ * ∑ _k : Fin refN, (if refYTrain 0 _k refOmega0 = 0 then (1 : ℝ) else 0) =
        1 := by
    simp [refYTrain, refOmega0, refN]
  have h10 :
      (refN : ℝ)⁻¹ * ∑ _k : Fin refN, (if refYTrain 1 _k refOmega0 = 0 then (1 : ℝ) else 0) =
        0 := by
    simp [refYTrain, refOmega0]
  rw [h00, h10]
  norm_num

private lemma exp_neg_twelve_lt : Real.exp (-12) < 1 / 4096 := by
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

private lemma exp_neg_thirteen_lt : Real.exp (-13) < 1 / 8192 := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num at h
    exact h
  have he13 : (8192 : ℝ) < Real.exp 13 := by
    calc (8192 : ℝ) = (2 : ℝ) ^ 13 := by norm_num
      _ < (Real.exp 1) ^ 13 := by gcongr
      _ = Real.exp 13 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]
  norm_num
  exact he13

private lemma ref_prop1_integrand_eq (ω : refTrainSpace) :
    2 * (2 : ℝ) * Real.exp (-(refN : ℝ) *
        (trainingTestRatio refN refN *
          (minPairwiseTvDist (by decide : 2 ≤ 2)
            (empiricalNominalDist refYTrain ω) - 1 / 2) ^ 2 / 2 -
          (Fintype.card (Fin 2) : ℝ) * Real.log 2 / (refN : ℝ))) =
      16 * Real.exp (-2500 *
        (minPairwiseTvDist (by decide : 2 ≤ 2)
          (empiricalNominalDist refYTrain ω) - 1 / 2) ^ 2) := by
  have hα : trainingTestRatio refN refN = 1 := by
    rw [trainingTestRatio_def]; norm_num [refN]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hn : (refN : ℝ) = 5000 := by norm_num [refN]
  rw [hα, hcard, hn]
  have hexp_eq :
      -(5000 : ℝ) *
          (1 * (minPairwiseTvDist (by decide : 2 ≤ 2)
              (empiricalNominalDist refYTrain ω) - 1 / 2) ^ 2 / 2 -
            2 * Real.log 2 / 5000) =
        -2500 *
            (minPairwiseTvDist (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain ω) - 1 / 2) ^ 2 +
          Real.log ((2 : ℝ) ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hexp_eq, Real.exp_add, Real.exp_log (by norm_num)]
  ring

private lemma ref_integral_prop1_lt :
    (∫ ω : refTrainSpace,
        2 * (2 : ℝ) * Real.exp (-(refN : ℝ) *
          (trainingTestRatio refN refN *
            (minPairwiseTvDist (by decide : 2 ≤ 2)
              (empiricalNominalDist refYTrain ω) - 1 / 2) ^ 2 / 2 -
            (Fintype.card (Fin 2) : ℝ) * Real.log 2 / (refN : ℝ))) ∂refMuTrain) <
      1 / 50 := by
  simp_rw [ref_prop1_integrand_eq]
  let G : Set refTrainSpace :=
    {ω | |empiricalNominalDist refYTrain ω 0 0 - refutedBinaryDist 0 0| < 1 / 20 ∧
      |empiricalNominalDist refYTrain ω 1 0 - refutedBinaryDist 1 0| < 1 / 20}
  have hG_meas : MeasurableSet G := (Set.toFinite G).measurableSet
  have hGc_sub : Gᶜ ⊆
      {ω : refTrainSpace | (1 / 20 : ℝ) ≤
        |subsetMass (refutedBinaryDist 0) ({0} : Finset (Fin 2)) -
          empiricalSubsetFreq (refYTrain 0) ω ({0} : Finset (Fin 2))|} ∪
      {ω : refTrainSpace | (1 / 20 : ℝ) ≤
        |subsetMass (refutedBinaryDist 1) ({0} : Finset (Fin 2)) -
          empiricalSubsetFreq (refYTrain 1) ω ({0} : Finset (Fin 2))|} := by
    intro ω hω
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_lt] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, subsetMass_singleton,
      ← empiricalNominalDist_eq_empiricalSubsetFreq_singleton]
    rw [abs_sub_comm (refutedBinaryDist 0 0), abs_sub_comm (refutedBinaryDist 1 0)]
    exact hω
  have h0_tail := measureReal_abs_empiricalSubsetFreq_sub_ge_le (μ := refMuTrain)
    (by decide : 0 < refN) (fun k ↦ (refYTrain_meas 0 k).aemeasurable) (refYTrain_indep 0)
    (refYTrain_dist 0) ({0} : Finset (Fin 2)) (by norm_num : (0 : ℝ) ≤ 1 / 20)
  have h1_tail := measureReal_abs_empiricalSubsetFreq_sub_ge_le (μ := refMuTrain)
    (by decide : 0 < refN) (fun k ↦ (refYTrain_meas 1 k).aemeasurable) (refYTrain_indep 1)
    (refYTrain_dist 1) ({0} : Finset (Fin 2)) (by norm_num : (0 : ℝ) ≤ 1 / 20)
  have hhex : -2 * (refN : ℝ) * (1 / 20 : ℝ) ^ 2 = -25 := by norm_num [refN]
  rw [hhex] at h0_tail h1_tail
  have hGc_le : refMuTrain.real Gᶜ ≤ 4 * Real.exp (-25) := by
    calc refMuTrain.real Gᶜ
        ≤ refMuTrain.real ({ω | (1 / 20 : ℝ) ≤
            |subsetMass (refutedBinaryDist 0) ({0} : Finset (Fin 2)) -
              empiricalSubsetFreq (refYTrain 0) ω ({0} : Finset (Fin 2))|} ∪
            {ω | (1 / 20 : ℝ) ≤
              |subsetMass (refutedBinaryDist 1) ({0} : Finset (Fin 2)) -
                empiricalSubsetFreq (refYTrain 1) ω ({0} : Finset (Fin 2))|}) :=
          measureReal_mono hGc_sub (measure_ne_top _ _)
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-25) + 2 * Real.exp (-25) := add_le_add h0_tail h1_tail
      _ = 4 * Real.exp (-25) := by ring
  have hGc_num : refMuTrain.real Gᶜ < 1 / 2048 := by
    have hexp25 : Real.exp (-25) ≤ Real.exp (-13) := Real.exp_le_exp.mpr (by norm_num)
    linarith [exp_neg_thirteen_lt]
  let f : refTrainSpace → ℝ := fun ω ↦
    16 * Real.exp (-2500 *
      (minPairwiseTvDist (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain ω) - 1 / 2) ^ 2)
  let g : refTrainSpace → ℝ := fun ω ↦ 16 / 4096 + 16 * Gᶜ.indicator (1 : refTrainSpace → ℝ) ω
  have hfg : f ≤ g := fun ω ↦ by
    dsimp only [f, g]
    by_cases hωG : ω ∈ G
    · have h0_prob := isProbDist_empiricalNominalDist (by decide : 0 < refN) refYTrain ω 0
      have h1_prob := isProbDist_empiricalNominalDist (by decide : 0 < refN) refYTrain ω 1
      have htv : minPairwiseTvDist (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain ω) =
          |empiricalNominalDist refYTrain ω 0 0 - empiricalNominalDist refYTrain ω 1 0| := by
        rw [minPairwiseTvDist_finTwo_eq, finTvDist_finTwo_eq_abs_zero h0_prob h1_prob]
      have hp_diff : |refutedBinaryDist 0 0 - refutedBinaryDist 1 0| = 1 / 50000 := by
        simp [refutedBinaryDist_def]; norm_num
      have hT_lt :
          minPairwiseTvDist (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain ω) < 3 / 20 := by
        rw [htv]
        have h1 : |empiricalNominalDist refYTrain ω 0 0 - empiricalNominalDist refYTrain ω 1 0| ≤
            |empiricalNominalDist refYTrain ω 0 0 - refutedBinaryDist 0 0| +
              |refutedBinaryDist 0 0 - refutedBinaryDist 1 0| +
              |empiricalNominalDist refYTrain ω 1 0 - refutedBinaryDist 1 0| := by
          have := abs_sub_le (empiricalNominalDist refYTrain ω 0 0) (refutedBinaryDist 0 0)
            (empiricalNominalDist refYTrain ω 1 0)
          have := abs_sub_le (refutedBinaryDist 0 0) (refutedBinaryDist 1 0)
            (empiricalNominalDist refYTrain ω 1 0)
          rw [abs_sub_comm (refutedBinaryDist 1 0) (empiricalNominalDist refYTrain ω 1 0)] at this
          linarith
        linarith [hωG.1, hωG.2, hp_diff]
      have hT_nn := minPairwiseTvDist_nonneg (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain ω)
      have harg_le :
          -2500 *
              (minPairwiseTvDist (by decide : 2 ≤ 2)
                (empiricalNominalDist refYTrain ω) - 1 / 2) ^ 2 ≤
            -12 := by
        nlinarith
      have hexp_le := (Real.exp_le_exp.mpr harg_le).trans exp_neg_twelve_lt.le
      have hnot : ω ∉ Gᶜ := fun h ↦ h hωG
      rw [Set.indicator_of_notMem hnot]
      linarith
    · have harg_le :
          -2500 *
              (minPairwiseTvDist (by decide : 2 ≤ 2)
                (empiricalNominalDist refYTrain ω) - 1 / 2) ^ 2 ≤
            0 := by
        nlinarith [sq_nonneg
          (minPairwiseTvDist (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain ω) - 1 / 2)]
      have hexp_le : Real.exp (-2500 *
            (minPairwiseTvDist (by decide : 2 ≤ 2)
              (empiricalNominalDist refYTrain ω) - 1 / 2) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr harg_le
      have hmem : ω ∈ Gᶜ := hωG
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      linarith
  have hint_le : ∫ ω, f ω ∂refMuTrain ≤ ∫ ω, g ω ∂refMuTrain :=
    integral_mono Integrable.of_finite Integrable.of_finite hfg
  have hint_g : ∫ ω, g ω ∂refMuTrain = 16 / 4096 + 16 * refMuTrain.real Gᶜ := by
    dsimp only [g]
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul, integral_indicator_one hG_meas.compl]
  linarith

private lemma ref_first_term_lt :
    2 * (2 : ℝ) * Real.exp (-(refN : ℝ) *
        ((1 / 2 : ℝ) ^ 2 / 2 - 2 * Real.log ((2 : ℝ) - 1) / (refN : ℝ))) <
      1 / 100 := by
  have harg :
      -(refN : ℝ) * ((1 / 2 : ℝ) ^ 2 / 2 - 2 * Real.log ((2 : ℝ) - 1) / (refN : ℝ)) ≤ -12 := by
    norm_num [refN]
  have hexp := (Real.exp_le_exp.mpr harg).trans_lt exp_neg_twelve_lt
  linarith

private lemma ref_thm1_rhs_omega0_lt :
    2 * (2 : ℝ) * Real.exp (-(refN : ℝ) *
        (trainingTestRatio refN refN *
          minPairwiseTvDist (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain refOmega0) ^ 2 /
            (2 * (1 + Real.sqrt (trainingTestRatio refN refN)) ^ 2) -
          max (2 * Real.log ((2 : ℝ) - 1) / (refN : ℝ))
            ((Fintype.card (Fin 2) : ℝ) * Real.log 2 / (refN : ℝ)))) <
      9 / 20 := by
  have hα : trainingTestRatio refN refN = 1 := by
    rw [trainingTestRatio_def]; norm_num [refN]
  have hsqrt : Real.sqrt (trainingTestRatio refN refN) = 1 := by rw [hα, Real.sqrt_one]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hn : (refN : ℝ) = 5000 := by norm_num [refN]
  rw [minPairwiseTvDist_refOmega0_eq, hsqrt, hα, hcard, hn]
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      norm_num at h
      exact h
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hmax_lt :
      max (2 * Real.log ((2 : ℝ) - 1) / 5000) (2 * Real.log 2 / 5000) < 2 / 5000 := by
    rw [max_lt_iff]
    refine ⟨?_, ?_⟩
    · norm_num
    · linarith
  have harg :
      -(5000 : ℝ) *
          (1 * 1 ^ 2 / (2 * (1 + 1) ^ 2) -
            max (2 * Real.log ((2 : ℝ) - 1) / 5000) (2 * Real.log 2 / 5000)) <
        -12 := by
    linarith
  have hexp := (Real.exp_lt_exp.mpr harg).trans exp_neg_twelve_lt
  linarith

/-- **Standing-hypothesis non-vacuity witness.** All standing and local assumptions of
`arXiv:2108.12607v1` — finite nonempty discrete alphabet $X$, positive sample sizes $N, n > 0$,
$M \ge 2$ hypotheses, strictly positive prior $\pi$, full-support strictly separated source
distributions $P_1, \dots, P_M$ ($\min_{i \ne j} V(P_i, P_j) > 0$ and $V(P_i, P_j) < 1$),
mutually independent training coordinates $Y_{\mathrm{train}}$, and i.i.d. test sequences
$X_{\mathrm{seq}}$ — are jointly inhabited by `refutedBinaryDist` on $\mathrm{Fin}\,2$ with
$M = 2$, $N = n = 5000$. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (M N n : ℕ) (X Ω_train : Type) (Ω_test : Fin M → Type)
      (_ : Fintype X) (_ : Nonempty X) (_ : DecidableEq X)
      (_ : MeasurableSpace X) (_ : MeasurableSingletonClass X)
      (_ : MeasurableSpace Ω_train) (μ_train : Measure Ω_train)
      (_ : IsProbabilityMeasure μ_train)
      (_ : ∀ i, MeasurableSpace (Ω_test i)) (μ_test : ∀ i, Measure (Ω_test i))
      (_ : ∀ i, IsProbabilityMeasure (μ_test i))
      (hM : 2 ≤ M) (_ : 0 < N) (_ : 0 < n)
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
  ⟨2, refN, refN, Fin 2, refTrainSpace, fun _ ↦ refTestSpace,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, refMuTrain, instIsProbMeasureRefMuTrain,
    fun _ ↦ inferInstance, refMuTest, instIsProbMeasureRefMuTest,
    by decide, by decide, by decide,
    refPi, isProbDist_refPi, refPi_pos,
    refutedBinaryDist, isProbDist_refutedBinaryDist, refutedBinaryDist_pos,
    by rw [minPairwiseTvDist_refutedBinaryDist_eq]; norm_num,
    fun i j hij ↦ by rw [finTvDist_refutedBinaryDist_eq hij]; norm_num,
    refYTrain, refYTrain_meas, refYTrain_full_indep, refYTrain_indep, refYTrain_dist,
    refXSeq, refXSeq_meas, refXSeq_indep, refXSeq_dist⟩

end CounterexampleModel

/-! ### 2. Case-2 Disproofs of Section III-A Empirical-Constant Claims -/

section Disproofs

private lemma ref_eval_at_omega0_of_ae {Q : refTrainSpace → Prop}
    (hae : ∀ᵐ ω ∂refMuTrain, Q ω) : Q refOmega0 := by
  by_contra hnot
  have hzero : refMuTrain {ω : refTrainSpace | ¬ Q ω} = 0 := ae_iff.mp hae
  have hle : refMuTrain {refOmega0} ≤ 0 := by
    rw [← hzero]
    exact measure_mono (Set.singleton_subset_iff.mpr hnot)
  have hreal : refMuTrain.real {refOmega0} ≤ 0 := by
    have : refMuTrain {refOmega0} = 0 := le_antisymm hle bot_le
    simp [measureReal_def, this]
  linarith [refOmega0_pos]

private lemma ref_prop1_rhs_omega0_lt :
    2 * (2 : ℝ) * Real.exp (-(refN : ℝ) *
        (trainingTestRatio refN refN *
          (minPairwiseTvDist (by decide : 2 ≤ 2) (empiricalNominalDist refYTrain refOmega0) -
            1 / 2) ^ 2 / 2 -
          (Fintype.card (Fin 2) : ℝ) * Real.log 2 / (refN : ℝ))) <
      1 / 50 := by
  rw [ref_prop1_integrand_eq refOmega0, minPairwiseTvDist_refOmega0_eq]
  have harg : (-2500 : ℝ) * (1 - 1 / 2) ^ 2 ≤ -12 := by norm_num
  have hexp := (Real.exp_le_exp.mpr harg).trans_lt exp_neg_twelve_lt
  linarith

/-- **Case-2 Refutation of Proposition 1 (`\label{thm:prop_1}`, `\eqref{eq:phi_bound}`,
`Afser2020.tex:213–217`, Appendix A `Afser2020.tex:360`), almost-everywhere form.**
Under all standing and local paper hypotheses ($M \ge 2$, $N, n > 0$, full-support strictly
separated non-orthogonal source distributions $P_i$, independent training samples
$Y_{\mathrm{train}}$, and any $\Delta > 0$), the claim that
$$\mu_{\mathrm{train}}(\Phi(\Delta)^c) \le
  2 M \exp\left(-n \left(\frac{\alpha (\min_{i \ne j} V(\hat{T}_i(\omega_{\mathrm{train}}),
  \hat{T}_j(\omega_{\mathrm{train}})) - \Delta)^2}{2} -
  \frac{|\mathcal{X}| \ln 2}{n}\right)\right)$$
holds $\mu_{\mathrm{train}}$-almost everywhere is false (witnessed on `refutedBinaryDist`
at $\omega_0 = \mathrm{refOmega0}$ with $\mu_{\mathrm{train}}(\{\omega_0\}) > 0$ and
$\Delta = 1/2$). -/
theorem proposition1_ae_refuted :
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
              (trainingTestRatio N n *
                (minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) ^ 2 / 2 -
                (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ)))) := by
  intro hClaim
  have hae := hClaim refMuTrain (by decide : 2 ≤ 2) (by decide : 0 < refN)
    (by decide : 0 < refN) isProbDist_refutedBinaryDist refutedBinaryDist_pos
    (by rw [minPairwiseTvDist_refutedBinaryDist_eq]; norm_num)
    (fun i j hij ↦ by rw [finTvDist_refutedBinaryDist_eq hij]; norm_num)
    refYTrain_meas refYTrain_full_indep refYTrain_indep refYTrain_dist
    (Δ := (1 / 2 : ℝ)) (by norm_num)
  have hmem := ref_eval_at_omega0_of_ae hae
  have hPhi := ref_phiEvent_compl_ge (Δ := (1 / 2 : ℝ)) (by norm_num)
  have hrhs := ref_prop1_rhs_omega0_lt
  linarith

/-- **Case-2 Refutation of Proposition 1 (`\label{thm:prop_1}`, `\eqref{eq:phi_bound}`,
`Afser2020.tex:213–217`), pointwise empirical-constant form (including literal
`\min_{i \ne j} (V(T_i, T_j) - \Delta)^2`).** -/
theorem proposition1_refuted :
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
        {Δ : ℝ} (_ : 0 < Δ) (ω_train : Ω_train),
        μ_train.real (phiEvent hM P Δ Y_train)ᶜ ≤
          2 * (M : ℝ) * Real.exp (-(n : ℝ) *
            (trainingTestRatio N n *
              ((offDiagPairs M).inf' (offDiagPairs_nonempty hM)
                (fun p ↦ (finTvDist (empiricalNominalDist Y_train ω_train p.1)
                  (empiricalNominalDist Y_train ω_train p.2) - Δ) ^ 2)) / 2 -
              (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ)))) := by
  intro hClaim
  have hpt := hClaim refMuTrain (by decide : 2 ≤ 2) (by decide : 0 < refN)
    (by decide : 0 < refN) isProbDist_refutedBinaryDist refutedBinaryDist_pos
    (by rw [minPairwiseTvDist_refutedBinaryDist_eq]; norm_num)
    (fun i j hij ↦ by rw [finTvDist_refutedBinaryDist_eq hij]; norm_num)
    refYTrain_meas refYTrain_full_indep refYTrain_indep refYTrain_dist
    (Δ := (1 / 2 : ℝ)) (by norm_num) refOmega0
  rw [offDiag_sub_sq_finTwo_eq] at hpt
  have hPhi := ref_phiEvent_compl_ge (Δ := (1 / 2 : ℝ)) (by norm_num)
  have hrhs := ref_prop1_rhs_omega0_lt
  linarith

/-- **Case-2 Refutation of Proposition 1 (`\label{thm:prop_1}`, `\eqref{eq:phi_bound}`,
`Afser2020.tex:213–217`), expectation form.**
Even after taking expectation over $\omega_{\mathrm{train}} \sim \mu_{\mathrm{train}}$, the bound
fails (`ref_phiEvent_compl_ge` gives `2 / 5 ≤ μ_train(Φ^c)` while `ref_integral_prop1_lt` gives
`∫ rhs ∂refMuTrain < 1 / 50`). -/
theorem proposition1_expectation_refuted :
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
        μ_train.real (phiEvent hM P Δ Y_train)ᶜ ≤
          ∫ ω_train : Ω_train,
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (trainingTestRatio N n *
                (minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) ^ 2 / 2 -
                (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ))) ∂μ_train) := by
  intro hClaim
  have hexp := hClaim refMuTrain (by decide : 2 ≤ 2) (by decide : 0 < refN)
    (by decide : 0 < refN) isProbDist_refutedBinaryDist refutedBinaryDist_pos
    (by rw [minPairwiseTvDist_refutedBinaryDist_eq]; norm_num)
    (fun i j hij ↦ by rw [finTvDist_refutedBinaryDist_eq hij]; norm_num)
    refYTrain_meas refYTrain_full_indep refYTrain_indep refYTrain_dist
    (Δ := (1 / 2 : ℝ)) (by norm_num)
  have hPhi := ref_phiEvent_compl_ge (Δ := (1 / 2 : ℝ)) (by norm_num)
  have hint := ref_integral_prop1_lt
  linarith

private lemma ref_inst_bayesian
    {Q : ∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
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
        Prop}
    (hQ : ∀ {M N n : ℕ} {X Ω_train : Type} {Ω_test : Fin M → Type}
        [Fintype X] [Nonempty X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
        [MeasurableSpace Ω_train] (μ_train : Measure Ω_train) [IsProbabilityMeasure μ_train]
        [∀ i, MeasurableSpace (Ω_test i)] (μ_test : ∀ i, Measure (Ω_test i))
        [∀ i, IsProbabilityMeasure (μ_test i)]
        (hM : 2 ≤ M) (hN : 0 < N) (hn : 0 < n)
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
        Q μ_train μ_test hM hN hn hπ hπ_pos hP hP_pos hP_sep hP_nonorth
          hY_meas hY_full hY_indep hY_dist hX_meas hX_indep hX_dist) :
    Q refMuTrain refMuTest (by decide : 2 ≤ 2) (by decide : 0 < refN)
      (by decide : 0 < refN) isProbDist_refPi refPi_pos isProbDist_refutedBinaryDist
      refutedBinaryDist_pos (by rw [minPairwiseTvDist_refutedBinaryDist_eq]; norm_num)
      (fun i j hij ↦ by rw [finTvDist_refutedBinaryDist_eq hij]; norm_num)
      refYTrain_meas refYTrain_full_indep refYTrain_indep refYTrain_dist
      refXSeq_meas refXSeq_indep refXSeq_dist :=
  hQ refMuTrain refMuTest (by decide : 2 ≤ 2) (by decide : 0 < refN)
    (by decide : 0 < refN) isProbDist_refPi refPi_pos isProbDist_refutedBinaryDist
    refutedBinaryDist_pos (by rw [minPairwiseTvDist_refutedBinaryDist_eq]; norm_num)
    (fun i j hij ↦ by rw [finTvDist_refutedBinaryDist_eq hij]; norm_num)
    refYTrain_meas refYTrain_full_indep refYTrain_indep refYTrain_dist
    refXSeq_meas refXSeq_indep refXSeq_dist

/-- **Case-2 Refutation of the Section III-A two-term small-alphabet bound
(`\eqref{eq:phi_upper_bound}`, `Afser2020.tex:220–222`), almost-everywhere form.** -/
theorem twoTermSubset_ae_refuted :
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
                (trainingTestRatio N n *
                  (minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) ^ 2 / 2 -
                  (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ)))) := by
  intro hClaim
  have hae := ref_inst_bayesian hClaim (Δ := (1 / 2 : ℝ)) (by norm_num)
  have hmem := ref_eval_at_omega0_of_ae hae
  have herr := ref_bayesianPlugInError_ge
  have h1 := ref_first_term_lt
  have h2 := ref_prop1_rhs_omega0_lt
  linarith

/-- **Case-2 Refutation of the Section III-A two-term small-alphabet bound
(`\eqref{eq:phi_upper_bound}`, `Afser2020.tex:220–222`), pointwise empirical-constant form
(with literal `\min_{i \ne j} (V(T_i, T_j) - \Delta)^2`).** -/
theorem twoTermSubset_refuted :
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
        {Δ : ℝ} (_ : 0 < Δ) (ω_train : Ω_train),
        bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
          2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) +
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (trainingTestRatio N n *
                ((offDiagPairs M).inf' (offDiagPairs_nonempty hM)
                  (fun p ↦ (finTvDist (empiricalNominalDist Y_train ω_train p.1)
                    (empiricalNominalDist Y_train ω_train p.2) - Δ) ^ 2)) / 2 -
                (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ)))) := by
  intro hClaim
  have hpt := ref_inst_bayesian hClaim (Δ := (1 / 2 : ℝ)) (by norm_num) refOmega0
  rw [offDiag_sub_sq_finTwo_eq] at hpt
  have herr := ref_bayesianPlugInError_ge
  have h1 := ref_first_term_lt
  have h2 := ref_prop1_rhs_omega0_lt
  linarith

/-- **Case-2 Refutation of the Section III-A two-term small-alphabet bound
(`\eqref{eq:phi_upper_bound}`, `Afser2020.tex:220–222`), expectation form.** -/
theorem twoTermSubset_expectation_refuted :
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
        bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
          ∫ ω_train : Ω_train,
            (2 * (M : ℝ) * Real.exp (-(n : ℝ) *
                (Δ ^ 2 / 2 - 2 * Real.log ((M : ℝ) - 1) / (n : ℝ))) +
              2 * (M : ℝ) * Real.exp (-(n : ℝ) *
                (trainingTestRatio N n *
                  (minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) - Δ) ^ 2 / 2 -
                  (Fintype.card X : ℝ) * Real.log 2 / (n : ℝ)))) ∂μ_train) := by
  intro hClaim
  have hexp := ref_inst_bayesian hClaim (Δ := (1 / 2 : ℝ)) (by norm_num)
  have hint_add :
      (∫ ω_train : refTrainSpace,
          (2 * (2 : ℝ) * Real.exp (-(refN : ℝ) *
              ((1 / 2 : ℝ) ^ 2 / 2 - 2 * Real.log ((2 : ℝ) - 1) / (refN : ℝ))) +
            2 * (2 : ℝ) * Real.exp (-(refN : ℝ) *
              (trainingTestRatio refN refN *
                (minPairwiseTvDist (by decide : 2 ≤ 2)
                  (empiricalNominalDist refYTrain ω_train) - 1 / 2) ^ 2 / 2 -
                (Fintype.card (Fin 2) : ℝ) * Real.log 2 / (refN : ℝ)))) ∂refMuTrain) =
        2 * (2 : ℝ) * Real.exp (-(refN : ℝ) *
            ((1 / 2 : ℝ) ^ 2 / 2 - 2 * Real.log ((2 : ℝ) - 1) / (refN : ℝ))) +
          ∫ ω_train : refTrainSpace,
            2 * (2 : ℝ) * Real.exp (-(refN : ℝ) *
              (trainingTestRatio refN refN *
                (minPairwiseTvDist (by decide : 2 ≤ 2)
                  (empiricalNominalDist refYTrain ω_train) - 1 / 2) ^ 2 / 2 -
                (Fintype.card (Fin 2) : ℝ) * Real.log 2 / (refN : ℝ))) ∂refMuTrain := by
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  simp only [Nat.cast_ofNat] at hexp hint_add
  rw [hint_add] at hexp
  have herr := ref_bayesianPlugInError_ge
  have h1 := ref_first_term_lt
  have h2 := ref_integral_prop1_lt
  linarith

/-- **Case-2 Refutation of Theorem 1 (`\label{thm:thm_1}`, `Afser2020.tex:230–235`),
almost-everywhere form.**
Even with $\Delta$ chosen via the paper's optimal formula `\eqref{eq:delta}`, the claim that the
Bayesian plug-in error `bayesianPlugInError` is bounded $\mu_{\mathrm{train}}$-almost everywhere by
the empirical-separation formula of Theorem 1 is false (witnessed on `refutedBinaryDist` at
$\omega_0 = \mathrm{refOmega0}$ with $\mu_{\mathrm{train}}(\{\omega_0\}) > 0$). -/
theorem theorem1_ae_refuted :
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
              (trainingTestRatio N n *
                minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) ^ 2 /
                  (2 * (1 + Real.sqrt (trainingTestRatio N n)) ^ 2) -
                max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
                  ((Fintype.card X : ℝ) * Real.log 2 / (n : ℝ))))) := by
  intro hClaim
  have hae := ref_inst_bayesian hClaim
  have hmem := ref_eval_at_omega0_of_ae hae
  have herr := ref_bayesianPlugInError_ge
  have hrhs := ref_thm1_rhs_omega0_lt
  linarith

/-- **Case-2 Refutation of Theorem 1 (`\label{thm:thm_1}`, `Afser2020.tex:230–235`),
pointwise empirical-constant form.** -/
theorem theorem1_refuted :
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
        (ω_train : Ω_train),
        bayesianPlugInError hM μ_train μ_test π Y_train X_seq ≤
          2 * (M : ℝ) * Real.exp (-(n : ℝ) *
            (trainingTestRatio N n *
              minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) ^ 2 /
                (2 * (1 + Real.sqrt (trainingTestRatio N n)) ^ 2) -
              max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
                ((Fintype.card X : ℝ) * Real.log 2 / (n : ℝ))))) := by
  intro hClaim
  apply theorem1_ae_refuted
  intro M N n X Ω_train Ω_test _ _ _ _ _ _ μ_train _ _ μ_test _ hM hN hn π hπ hπ_pos P hP
    hP_pos hP_sep hP_nonorth Y_train hY_meas hY_full hY_indep hY_dist X_seq hX_meas hX_indep hX_dist
  exact ae_of_all μ_train fun ω_train ↦
    hClaim μ_train μ_test hM hN hn hπ hπ_pos hP hP_pos hP_sep hP_nonorth
      hY_meas hY_full hY_indep hY_dist hX_meas hX_indep hX_dist ω_train

/-- **Case-2 Refutation of Theorem 1 (`\label{thm:thm_1}`, `Afser2020.tex:230–235`),
conditional-on-training-sample form.**
Even when the left-hand side is interpreted as the conditional Bayesian test error given a fixed
training outcome $\omega_{\mathrm{train}}$, the bound fails $\mu_{\mathrm{train}}$-almost
everywhere (witnessed at $\omega_0 = \mathrm{refOmega0}$, where the Le Cam two-point bound gives
$\ge 9 / 20$ for any empirical classifier $\hat{T}(\omega_0)$ while the Theorem 1 bound is
$< 9 / 20$). -/
theorem theorem1_conditional_refuted :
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
          (∑ i : Fin M, π i *
            (μ_test i).real {ω_test : Ω_test i |
              dglDecision hM (empiricalNominalDist Y_train ω_train) (X_seq i) ω_test ≠ i}) ≤
            2 * (M : ℝ) * Real.exp (-(n : ℝ) *
              (trainingTestRatio N n *
                minPairwiseTvDist hM (empiricalNominalDist Y_train ω_train) ^ 2 /
                  (2 * (1 + Real.sqrt (trainingTestRatio N n)) ^ 2) -
                max (2 * Real.log ((M : ℝ) - 1) / (n : ℝ))
                  ((Fintype.card X : ℝ) * Real.log 2 / (n : ℝ))))) := by
  intro hClaim
  have hae := ref_inst_bayesian hClaim
  have hmem := ref_eval_at_omega0_of_ae hae
  have hlecam := ref_leCam_lower_of_set (empiricalNominalDist refYTrain refOmega0)
  have hrhs := ref_thm1_rhs_omega0_lt
  linarith

end Disproofs

end Papers.arxiv_2108_12607

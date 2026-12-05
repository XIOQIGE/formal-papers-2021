module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989v2,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09989.LowerBoundLemmas

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Universal Information-Theoretic Lower Bounds and Theorem 5.1

Formalizes the non-asymptotic `ℝ≥0∞` lower bounds on `optimalExpectedTimeENNReal` and the
universal asymptotic lower bounds of Theorem 5.1 for Aristomenis
Tsopelakos and Georgios Fellouris, *Sequential anomaly detection under sampling constraints*
(`arXiv:2111.09989v2`), under standard Lean axioms.

## Main declarations

* **Non-asymptotic universal lower bounds**: `nonasymp_lowerBound_eq`,
  `nonasymp_lowerBound_interior`, `nonasymp_lowerBound_null`, `nonasymp_lowerBound_card_eq_l_le`,
  `nonasymp_lowerBound_card_eq_l_gt`, `nonasymp_lowerBound_anom`,
  `nonasymp_lowerBound_card_eq_u_ge`, `nonasymp_lowerBound_card_eq_u_lt`.
* **Asymptotic Theorem 5.1**: `asympNumer`, `asympNumer_def`,
  `theorem_5_1_i`, `theorem_5_1_ii_interior`, `asympEq_interior_bounds`,
  `theorem_5_1_ii_card_eq_l_le`, `theorem_5_1_ii_card_eq_l_gt_sharp`,
  `theorem_5_1_ii_card_eq_l_gt_paper`, `theorem_5_1_ii_card_eq_u_ge`,
  `theorem_5_1_ii_card_eq_u_lt_sharp`, `theorem_5_1_ii_card_eq_u_lt_paper`, `theorem_5_1_sharp`.

## Source correspondence

* `arxiv.tex`: Theorem 5.1 (`\label{theo:lowerbound}`, equations
  `(31)`–`(39)`, lines 473–602) and Appendix C (`\label{app:lower_bound}`, lines 1661–1845).

## Formalization Notes

* In Theorem 5.1 equations `(35)`–`(36)` (`|A| = \ell > 0, r > 1`) and `(38)`–`(39)`
  (`|A| = u < M, r < 1`), the universal lower bound holds unconditionally with the sharp
  repaired parameters `(xOptSharp, yOptSharp)` (`theorem_5_1_ii_card_eq_l_gt_sharp`,
  `theorem_5_1_ii_card_eq_u_lt_sharp`, `theorem_5_1_sharp`), and specializes to the paper's
  `(xOpt, yOpt)` formulas under the corresponding slope conditions
  (`theorem_5_1_ii_card_eq_l_gt_paper`, `theorem_5_1_ii_card_eq_u_lt_paper`).
-/

public section

namespace Papers.arxiv_2111_09989

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Non-asymptotic universal `ℝ≥0∞` lower bounds -/

section NonAsymptoticLowerBounds

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma stoppedSampleCount_le_toENNReal' {M : ℕ} (R : ℕ → Ω → Finset (Fin M))
    (i : Fin M) (T : Ω → WithTop ℕ) (ω : Ω) :
    stoppedSampleCount R i T ω ≤ ENat.toENNReal (T ω) := by
  by_cases h : T ω = ⊤
  · rw [(congrArg ENat.toENNReal h).trans ENat.toENNReal_top]; exact le_top
  · rw [stoppedSampleCount_of_ne_top R i h]
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h
    rw [show (T ω).untopA = k by rw [← hk]; rfl,
      (congrArg ENat.toENNReal hk.symm).trans (ENat.toENNReal_coe k)]
    exact Nat.cast_le.mpr (sampleCount_le R i k ω)

private lemma policy_to_reducedBudget (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {K : ℝ} (hK : 0 < K)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T)
    (hsamp : SatisfiesSamplingConstraint prob S R T K)
    (hT_fin : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) < ⊤) :
    let t := (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal
    0 < t ∧ ∃ p ∈ reducedBudget (anomBudget prob.anomKL A) (nullBudget prob.nullKL A) K,
      (A.Nonempty → ∀ i ∈ A,
        t * (p.1 * minAnomKL prob.anomKL A) ≤
          prob.anomKL i * (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal) ∧
      (Aᶜ.Nonempty → ∀ j ∉ A,
        t * (p.2 * minNullKL prob.nullKL A) ≤
          prob.nullKL j * (∫⁻ ω, stoppedSampleCount R j T ω ∂(S.meas A)).toReal) ∧
      (A.Nonempty → ∃ i ∈ A,
        prob.anomKL i * (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal =
          t * (p.1 * minAnomKL prob.anomKL A)) ∧
      (Aᶜ.Nonempty → ∃ j ∉ A,
        prob.nullKL j * (∫⁻ ω, stoppedSampleCount R j T ω ∂(S.meas A)).toReal =
          t * (p.2 * minNullKL prob.nullKL A)) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  set ET := ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)
  set t := ET.toReal
  have hET_ge1 : (1 : ℝ≥0∞) ≤ ET := by
    calc (1 : ℝ≥0∞) = ∫⁻ _ω, (1 : ℝ≥0∞) ∂(S.meas A) := by simp
      _ ≤ ET := lintegral_mono fun ω ↦ by
          have h1 := hT.2 ω
          by_cases htop : T ω = ⊤
          · rw [(congrArg ENat.toENNReal htop).trans ENat.toENNReal_top]; exact le_top
          · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
            have hk1 : 1 ≤ k := WithTop.coe_le_coe.mp (hk ▸ h1)
            rw [(congrArg ENat.toENNReal hk.symm).trans (ENat.toENNReal_coe k)]
            exact_mod_cast hk1
  have ht_pos : 0 < t := by
    have h1 : (1 : ℝ) ≤ t := by
      simpa using ENNReal.toReal_mono hT_fin.ne hET_ge1
    linarith
  let c : Fin prob.M → ℝ := fun i ↦
    (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal / t
  have hcnt_le : ∀ i, ∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A) ≤ ET := fun i ↦
    lintegral_mono (stoppedSampleCount_le_toENNReal' R i T)
  have hcnt_ne : ∀ i, ∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A) ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top hT_fin.ne (hcnt_le i)
  have hc_mem : c ∈ budgetSimplex prob.M K := by
    rw [mem_budgetSimplex_iff]
    refine ⟨fun i ↦ ⟨div_nonneg ENNReal.toReal_nonneg ht_pos.le,
      (div_le_one ht_pos).mpr (ENNReal.toReal_mono hT_fin.ne (hcnt_le i))⟩, ?_⟩
    have hsum_enn := hsamp A hA
    have hsum_real : ∑ i : Fin prob.M, (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal ≤
        K * t := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_fin.ne) hsum_enn
      rw [ENNReal.toReal_sum (fun i _ ↦ hcnt_ne i), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hK.le] at h1
      exact h1
    calc ∑ i : Fin prob.M, c i =
          (∑ i : Fin prob.M, (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal) / t := by
            simp only [c, Finset.sum_div]
      _ ≤ (K * t) / t := div_le_div_of_nonneg_right hsum_real ht_pos.le
      _ = K := mul_div_cancel_right₀ K ht_pos.ne'
  obtain ⟨p, hp_mem, hpA, hpAc⟩ :=
    budgetSimplex_to_reducedBudget A prob.anomKL_pos prob.nullKL_pos hc_mem
  have hci : ∀ i, t * (c i * prob.anomKL i) =
      prob.anomKL i * (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal := fun i ↦ by
    dsimp [c]; field_simp [ht_pos.ne']
  have hcj : ∀ j, t * (c j * prob.nullKL j) =
      prob.nullKL j * (∫⁻ ω, stoppedSampleCount R j T ω ∂(S.meas A)).toReal := fun j ↦ by
    dsimp [c]; field_simp [ht_pos.ne']
  refine ⟨ht_pos, p, hp_mem, ?_, ?_, ?_, ?_⟩
  · intro hAne i hi
    rw [hpA hAne, ← hci i]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le (fun k ↦ c k * prob.anomKL k) hi) ht_pos.le
  · intro hAc j hj
    rw [hpAc hAc, ← hcj j]
    exact mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun k ↦ c k * prob.nullKL k) (Finset.mem_compl.mpr hj)) ht_pos.le
  · intro hAne
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hAne (fun k ↦ c k * prob.anomKL k)
    exact ⟨i, hi, by rw [hpA hAne, heq, hci i]⟩
  · intro hAc
    obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' hAc (fun k ↦ c k * prob.nullKL k)
    exact ⟨j, Finset.mem_compl.mp hj, by rw [hpAc hAc, heq, hcj j]⟩

private lemma ofReal_le_optimalExpectedTimeENNReal (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) (A : Finset (Fin prob.M)) {α β K B : ℝ}
    (h : ∀ (R : ℕ → Ω → Finset (Fin prob.M)) (hR : IsSamplingRule prob S R)
      (T : Ω → WithTop ℕ) (_hT : IsStoppingRule prob S R hR T)
      (Δ : ℕ → Ω → Finset (Fin prob.M)) (_hΔ : IsDecisionRule prob S R Δ)
      (_herr : SatisfiesErrorConstraints prob S T Δ α β)
      (_hsamp : SatisfiesSamplingConstraint prob S R T K),
      ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) < ⊤ →
        B ≤ (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal) :
    ENNReal.ofReal B ≤ optimalExpectedTimeENNReal prob S A α β K := by
  rw [optimalExpectedTimeENNReal_def]
  refine le_iInf fun R ↦ le_iInf fun hR ↦ le_iInf fun T ↦ le_iInf fun hT ↦
    le_iInf fun Δ ↦ le_iInf fun hΔ ↦ le_iInf fun herr ↦ le_iInf fun hsamp ↦ ?_
  by_cases hfin : ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) < ⊤
  · calc ENNReal.ofReal B ≤ ENNReal.ofReal (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal :=
          ENNReal.ofReal_le_ofReal (h R hR T hT Δ hΔ herr hsamp hfin)
      _ = ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) := ENNReal.ofReal_toReal hfin.ne
  · rw [not_lt, top_le_iff] at hfin; rw [hfin]; exact le_top

private lemma card_compl_add_eq {M : ℕ} (A : Finset (Fin M)) : A.card + Aᶜ.card = M := by
  rw [Finset.card_compl, Fintype.card_fin,
    Nat.add_sub_cancel' (by simpa using Finset.card_le_univ A)]

private lemma klPos_of_card_bounds (prob : AnomalyProblem 𝕊) {A : Finset (Fin prob.M)}
    (hpos : 0 < A.card) (hlt : A.card < prob.M) :
    A.Nonempty ∧ Aᶜ.Nonempty ∧ 0 < anomBudget prob.anomKL A ∧ 0 < nullBudget prob.nullKL A ∧
      0 < minAnomKL prob.anomKL A ∧ 0 < minNullKL prob.nullKL A := by
  have hc := card_compl_add_eq A
  have hAne : A.Nonempty := Finset.card_pos.mp hpos
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨hAne, hAc, anomBudget_pos hAne prob.anomKL_pos, nullBudget_pos hAc prob.nullKL_pos,
    minAnomKL_pos hAne prob.anomKL_pos, minNullKL_pos hAc prob.nullKL_pos⟩

private lemma reducedBudget_pos_witness {Ka Kc K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hK : 0 < K) :
    (min (K / (2 * Ka)) 1, min (K / (2 * Kc)) 1) ∈ reducedBudget Ka Kc K ∧
      0 < min (K / (2 * Ka)) 1 ∧ 0 < min (K / (2 * Kc)) 1 := by
  have h1 : 0 < min (K / (2 * Ka)) 1 := lt_min (by positivity) zero_lt_one
  have h2 : 0 < min (K / (2 * Kc)) 1 := lt_min (by positivity) zero_lt_one
  refine ⟨⟨h1.le, min_le_right _ _, h2.le, min_le_right _ _, ?_⟩, h1, h2⟩
  have hm1 : min (K / (2 * Ka)) 1 * Ka ≤ K / 2 := by
    calc min (K / (2 * Ka)) 1 * Ka ≤ (K / (2 * Ka)) * Ka :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hKa.le
      _ = K / 2 := by field_simp [hKa.ne']
  have hm2 : min (K / (2 * Kc)) 1 * Kc ≤ K / 2 := by
    calc min (K / (2 * Kc)) 1 * Kc ≤ (K / (2 * Kc)) * Kc :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hKc.le
      _ = K / 2 := by field_simp [hKc.ne']
  linarith

private lemma linObj_linMaxPair_pos {Ka Kc Ia Ja K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hK : 0 < K) :
    0 < linObj Ia Ja (linMaxPair Ka Kc Ia Ja K) := by
  obtain ⟨hw, hp1, hp2⟩ := reducedBudget_pos_witness hKa hKc hK
  exact lt_of_lt_of_le (by rw [linObj_def]; positivity)
    ((linMax_attained hKa hKc hIa hJa hK.le).2 _ hw)

private lemma intOptVal_pos {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 0 < r') (hK : 0 < K) :
    0 < intOptVal Ka Kc Ia Ja r' K := by
  obtain ⟨hw, hp1, hp2⟩ := reducedBudget_pos_witness hKa hKc hK
  exact lt_of_lt_of_le (by rw [intObj_def]; exact lt_min (by positivity) (by positivity))
    ((intMax_attained hKa hKc hIa hJa hr hK.le).2 _ hw)

private lemma lowerOptVal_pos {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 0 < r') (hK : 0 < K) :
    0 < lowerOptVal Ka Kc Ia Ja r' K := by
  obtain ⟨hw, hp1, hp2⟩ := reducedBudget_pos_witness hKa hKc hK
  exact lt_of_lt_of_le (by rw [lowerObj_def]; exact lt_min (by positivity) (by positivity))
    ((lowerMaxPair_attained hKa hKc hIa hJa hr hK.le).2 _ hw)

private lemma upperOptVal_pos {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 0 < r') (hK : 0 < K) :
    0 < upperOptVal Ka Kc Ia Ja r' K := by
  obtain ⟨hw, hp1, hp2⟩ := reducedBudget_pos_witness hKa hKc hK
  exact lt_of_lt_of_le (by rw [upperObj_def]; exact lt_min (by positivity) (by positivity))
    ((upperMaxPair_attained hKa hKc hIa hJa hr hK.le).2 _ hw)

private lemma nonasymp_lowerBound_of_two_sided (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hAne : A.Nonempty)
    (hAc : Aᶜ.Nonempty) {α β K num den : ℝ} (hK : 0 < K) (hden : 0 < den)
    (hbound : ∀ (R : ℕ → Ω → Finset (Fin prob.M)) (hR : IsSamplingRule prob S R)
      (T : Ω → WithTop ℕ) (_hT : IsStoppingRule prob S R hR T)
      (Δ : ℕ → Ω → Finset (Fin prob.M)) (_hΔ : IsDecisionRule prob S R Δ),
      SatisfiesErrorConstraints prob S T Δ α β →
      ∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A) < ⊤ →
      ∀ (p : ℝ × ℝ), p ∈ reducedBudget (anomBudget prob.anomKL A) (nullBudget prob.nullKL A) K →
      ∀ i ∈ A, ∀ j ∉ A,
      prob.anomKL i * (∫⁻ ω, stoppedSampleCount R i T ω ∂(S.meas A)).toReal =
        (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal * (p.1 * minAnomKL prob.anomKL A) →
      prob.nullKL j * (∫⁻ ω, stoppedSampleCount R j T ω ∂(S.meas A)).toReal =
        (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal * (p.2 * minNullKL prob.nullKL A) →
      num ≤ (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal * den) :
    ENNReal.ofReal (num / den) ≤ optimalExpectedTimeENNReal prob S A α β K := by
  refine ofReal_le_optimalExpectedTimeENNReal prob S A fun R hR T hT Δ hΔ herr hsamp hT_fin ↦ ?_
  obtain ⟨_, p, hp_mem, _, _, hexA, hexAc⟩ :=
    policy_to_reducedBudget prob S hA hK hR hT hsamp hT_fin
  obtain ⟨i, hi, hti⟩ := hexA hAne
  obtain ⟨j, hj, htj⟩ := hexAc hAc
  rw [div_le_iff₀ hden]
  exact hbound R hR T hT Δ hΔ herr hT_fin p hp_mem i hi j hj hti htj

/-- **Non-asymptotic universal lower bound (case `l = u`)**:
`ENNReal.ofReal (binKLSym (min α β) / (x_A I_A^* + y_A J_A^*)) ≤ 𝒥_A(α, β, K)`. -/
theorem nonasymp_lowerBound_eq (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l = prob.u) {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {α β r K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hK : 0 < K) :
    ENNReal.ofReal (binKLSym (min α β) /
      (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
       yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A)) ≤
      optimalExpectedTimeENNReal prob S A α β K := by
  have hlu_pos := prob.hl_eq hlu
  have hc := card_compl_add_eq A
  have hAne : A.Nonempty := Finset.card_pos.mp (by have := hA.1; omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := hA.2; omega)
  have hKa := anomBudget_pos hAne prob.anomKL_pos
  have hKc := nullBudget_pos hAc prob.nullKL_pos
  have hIa := minAnomKL_pos hAne prob.anomKL_pos
  have hJa := minNullKL_pos hAc prob.nullKL_pos
  have hpair : (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K,
      yOpt prob.l prob.u prob.anomKL prob.nullKL A r K) =
      linMaxPair (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) K := by
    by_cases hslope : anomBudget prob.anomKL A ≤
        klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A
    · ext
      · rw [xOpt_eq_of_eq_le hlu hslope, linMaxPair_def, ← klRatio_def, ite_eq_left_iff.mpr
          fun h ↦ absurd hslope h]
      · rw [yOpt_eq_of_eq_le hlu hslope, linMaxPair_def, ← klRatio_def, ite_eq_left_iff.mpr
          fun h ↦ absurd hslope h]
    · have hgt := lt_of_not_ge hslope
      ext
      · rw [xOpt_eq_of_eq_gt hlu hgt, linMaxPair_def, ← klRatio_def, ite_eq_right_iff.mpr
          fun h ↦ absurd h hslope]
      · rw [yOpt_eq_of_eq_gt hlu hgt, linMaxPair_def, ← klRatio_def, ite_eq_right_iff.mpr
          fun h ↦ absurd h hslope]
  have hden_eq : xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
      yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A =
      linObj (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A)
        (linMaxPair (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
          (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) K) := by
    rw [← hpair, linObj_def]
  have hden_pos : 0 < xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
      yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A := by
    rw [hden_eq]; exact linObj_linMaxPair_pos hKa hKc hIa hJa hK
  refine nonasymp_lowerBound_of_two_sided prob S hA hAne hAc hK hden_pos
    fun R hR T hT Δ hΔ herr hT_fin p hp_mem i hi j hj hti htj ↦ ?_
  have hC2 := lemma_C2_iii_eq prob S hlu hR hA hT hΔ hα hβ hαβ herr hT_fin i hi j hj
  rw [hti, htj, ← mul_add] at hC2
  have hle : p.1 * minAnomKL prob.anomKL A + p.2 * minNullKL prob.nullKL A ≤
      xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
      yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A := by
    rw [hden_eq]; exact (linMax_attained hKa hKc hIa hJa hK.le).2 p hp_mem
  exact hC2.trans (mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg)

/-- **Non-asymptotic universal lower bound (interior case `l < |A| < u`)**:
`ENNReal.ofReal (binKL β α / intOptVal Ka Kc Ia Ja (binKL β α / binKL α β) K) ≤ 𝒥_A(α, β, K)`. -/
theorem nonasymp_lowerBound_interior (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hlA : prob.l < A.card) (hAu : A.card < prob.u)
    {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hK : 0 < K) :
    ENNReal.ofReal (binKL β α /
      intOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) (binKL β α / binKL α β) K) ≤
      optimalExpectedTimeENNReal prob S A α β K := by
  have hA : A ∈ prob.admissibleSets := ⟨hlA.le, hAu.le⟩
  obtain ⟨hAne, hAc, hKa, hKc, hIa, hJa⟩ :=
    klPos_of_card_bounds prob (by omega) (hAu.trans_le prob.hu_le)
  have hkl1 : 0 < binKL α β := binKL_pos ⟨hα, by linarith⟩ ⟨hβ, by linarith⟩ hαβ
  have hkl2 : 0 < binKL β α := binKL_pos ⟨hβ, by linarith⟩ ⟨hα, by linarith⟩ (by linarith)
  set r' := binKL β α / binKL α β
  have hr' : 0 < r' := div_pos hkl2 hkl1
  have hden_pos := intOptVal_pos hKa hKc hIa hJa hr' hK
  refine nonasymp_lowerBound_of_two_sided prob S hA hAne hAc hK hden_pos
    fun R hR T hT Δ hΔ herr hT_fin p hp_mem i hi j hj hti htj ↦ ?_
  have h1 := lemma_C2_ii prob S hR hA hlA hT hΔ hα hβ hαβ herr hT_fin i hi
  have h2 := lemma_C2_i prob S hR hA hAu hT hΔ hα hβ hαβ herr hT_fin j hj
  rw [hti] at h1
  rw [htj] at h2
  have h2' : binKL β α ≤ (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal *
      (r' * (p.2 * minNullKL prob.nullKL A)) := by
    calc binKL β α = r' * binKL α β := by simp only [r']; field_simp [hkl1.ne']
      _ ≤ r' * ((∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal *
            (p.2 * minNullKL prob.nullKL A)) := mul_le_mul_of_nonneg_left h2 hr'.le
      _ = _ := by ring
  have hmin : binKL β α ≤ (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal *
      intObj (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r' p := by
    rw [intObj_def, mul_min_of_nonneg _ _ ENNReal.toReal_nonneg]
    exact le_min h1 h2'
  exact hmin.trans (mul_le_mul_of_nonneg_left
    ((intMax_attained hKa hKc hIa hJa hr' hK.le).2 p hp_mem) ENNReal.toReal_nonneg)

/-- **Non-asymptotic universal lower bound (null-only bound for `|A| < u`)**:
`ENNReal.ofReal (binKL α β / (min (K / Ǩ_A) 1 * J_A^*)) ≤ 𝒥_A(α, β, K)`. -/
theorem nonasymp_lowerBound_null (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hAu : A.card < prob.u)
    {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hK : 0 < K) :
    ENNReal.ofReal (binKL α β / (min (K / nullBudget prob.nullKL A) 1 * minNullKL prob.nullKL A)) ≤
      optimalExpectedTimeENNReal prob S A α β K := by
  have hc := card_compl_add_eq A
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := prob.hu_le; omega)
  have hKa := anomBudget_nonneg (A := A) prob.anomKL_pos
  have hKc := nullBudget_pos hAc prob.nullKL_pos
  have hJa := minNullKL_pos hAc prob.nullKL_pos
  have hden_pos : 0 < min (K / nullBudget prob.nullKL A) 1 * minNullKL prob.nullKL A :=
    mul_pos (lt_min (div_pos hK hKc) zero_lt_one) hJa
  refine ofReal_le_optimalExpectedTimeENNReal prob S A fun R hR T hT Δ hΔ herr hsamp hT_fin ↦ ?_
  obtain ⟨ht_pos, p, hp_mem, _, _, _, hexAc⟩ :=
    policy_to_reducedBudget prob S hA hK hR hT hsamp hT_fin
  obtain ⟨j, hj, htj⟩ := hexAc hAc
  have h2 := lemma_C2_i prob S hR hA hAu hT hΔ hα hβ hαβ herr hT_fin j hj
  rw [htj] at h2
  rw [div_le_iff₀ hden_pos]
  exact h2.trans (mul_le_mul_of_nonneg_left
    ((nullMax_attained hKa hKc hJa.le hK.le).2 p hp_mem) ht_pos.le)

/-- **Non-asymptotic universal lower bound (`|A| = l`, `l = 0 ∨ r ≤ 1`)**:
`ENNReal.ofReal (binKL α β / (y_A J_A^*)) ≤ 𝒥_A(α, β, K)`. -/
theorem nonasymp_lowerBound_card_eq_l_le (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hAl : A.card = prob.l)
    {α β r K : ℝ} (h0r : prob.l = 0 ∨ r ≤ 1)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hK : 0 < K) :
    ENNReal.ofReal (binKL α β /
      (yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A)) ≤
      optimalExpectedTimeENNReal prob S A α β K := by
  rw [yOpt_eq_of_card_eq_l_le hlu hAl h0r]
  exact nonasymp_lowerBound_null prob S ⟨hAl.ge, hAl ▸ hlu.le⟩ (hAl ▸ hlu) hα hβ hαβ hK

/-- **Non-asymptotic universal lower bound (`|A| = l > 0`, `l < u`)**:
`ENNReal.ofReal (binKL β α / lowerOptVal Ka Kc Ia Ja (binKL β α / binKL α β) K) ≤ 𝒥_A(α, β, K)`. -/
theorem nonasymp_lowerBound_card_eq_l_gt (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hAl : A.card = prob.l) (hl0 : 0 < prob.l)
    {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hK : 0 < K) :
    ENNReal.ofReal (binKL β α /
      lowerOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) (binKL β α / binKL α β) K) ≤
      optimalExpectedTimeENNReal prob S A α β K := by
  have hA : A ∈ prob.admissibleSets := ⟨hAl.ge, hAl ▸ hlu.le⟩
  have hAu : A.card < prob.u := hAl ▸ hlu
  obtain ⟨hAne, hAc, hKa, hKc, hIa, hJa⟩ :=
    klPos_of_card_bounds prob (by omega) (hAu.trans_le prob.hu_le)
  have hkl1 : 0 < binKL α β := binKL_pos ⟨hα, by linarith⟩ ⟨hβ, by linarith⟩ hαβ
  have hkl2 : 0 < binKL β α := binKL_pos ⟨hβ, by linarith⟩ ⟨hα, by linarith⟩ (by linarith)
  set r' := binKL β α / binKL α β
  have hr' : 0 < r' := div_pos hkl2 hkl1
  have hden_pos := lowerOptVal_pos hKa hKc hIa hJa hr' hK
  refine nonasymp_lowerBound_of_two_sided prob S hA hAne hAc hK hden_pos
    fun R hR T hT Δ hΔ herr hT_fin p hp_mem i hi j hj hti htj ↦ ?_
  have h1 := lemma_C2_i prob S hR hA hAu hT hΔ hα hβ hαβ herr hT_fin j hj
  have h3 := (le_max_right (binKL α β) (binKL β α)).trans
    (lemma_C2_iii_sharp prob S hR hA hT hΔ hα hβ hαβ herr hT_fin i hi j hj)
  rw [htj] at h1
  rw [hti, htj, ← mul_add] at h3
  have h1' : binKL β α ≤ (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal *
      (r' * (p.2 * minNullKL prob.nullKL A)) := by
    calc binKL β α = r' * binKL α β := by simp only [r']; field_simp [hkl1.ne']
      _ ≤ r' * ((∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal *
            (p.2 * minNullKL prob.nullKL A)) := mul_le_mul_of_nonneg_left h1 hr'.le
      _ = _ := by ring
  have hmin : binKL β α ≤ (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal *
      lowerObj (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r' p := by
    rw [lowerObj_def, mul_min_of_nonneg _ _ ENNReal.toReal_nonneg]
    exact le_min h1' h3
  exact hmin.trans (mul_le_mul_of_nonneg_left
    ((lowerMaxPair_attained hKa hKc hIa hJa hr' hK.le).2 p hp_mem) ENNReal.toReal_nonneg)

/-- **Non-asymptotic universal lower bound (anomalous-only bound for `l < |A|`)**:
`ENNReal.ofReal (binKL β α / (min (K / K̂_A) 1 * I_A^*)) ≤ 𝒥_A(α, β, K)`. -/
theorem nonasymp_lowerBound_anom (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hlA : prob.l < A.card)
    {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hK : 0 < K) :
    ENNReal.ofReal (binKL β α / (min (K / anomBudget prob.anomKL A) 1 * minAnomKL prob.anomKL A)) ≤
      optimalExpectedTimeENNReal prob S A α β K := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hKa := anomBudget_pos hAne prob.anomKL_pos
  have hKc := nullBudget_nonneg (A := A) prob.nullKL_pos
  have hIa := minAnomKL_pos hAne prob.anomKL_pos
  have hden_pos : 0 < min (K / anomBudget prob.anomKL A) 1 * minAnomKL prob.anomKL A :=
    mul_pos (lt_min (div_pos hK hKa) zero_lt_one) hIa
  refine ofReal_le_optimalExpectedTimeENNReal prob S A fun R hR T hT Δ hΔ herr hsamp hT_fin ↦ ?_
  obtain ⟨ht_pos, p, hp_mem, _, _, hexA, _⟩ :=
    policy_to_reducedBudget prob S hA hK hR hT hsamp hT_fin
  obtain ⟨i, hi, hti⟩ := hexA hAne
  have h1 := lemma_C2_ii prob S hR hA hlA hT hΔ hα hβ hαβ herr hT_fin i hi
  rw [hti] at h1
  rw [div_le_iff₀ hden_pos]
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((anomMax_attained hKa hKc hIa.le hK.le).2 p hp_mem) ht_pos.le)

/-- **Non-asymptotic universal lower bound (`|A| = u`, `u = M ∨ 1 ≤ r`)**:
`ENNReal.ofReal (binKL β α / (x_A I_A^*)) ≤ 𝒥_A(α, β, K)`. -/
theorem nonasymp_lowerBound_card_eq_u_ge (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hAu : A.card = prob.u)
    {α β r K : ℝ} (huMr : prob.u = prob.M ∨ 1 ≤ r)
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hK : 0 < K) :
    ENNReal.ofReal (binKL β α /
      (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A)) ≤
      optimalExpectedTimeENNReal prob S A α β K := by
  rw [xOpt_eq_of_card_eq_u_ge hlu hAu huMr]
  exact nonasymp_lowerBound_anom prob S ⟨hAu ▸ hlu.le, hAu.le⟩ (hAu ▸ hlu) hα hβ hαβ hK

/-- **Non-asymptotic universal lower bound (`|A| = u < M`, `l < u`)**:
`ENNReal.ofReal (binKL β α / upperOptVal Ka Kc Ia Ja (binKL β α / binKL α β) K) ≤ 𝒥_A(α, β, K)`. -/
theorem nonasymp_lowerBound_card_eq_u_lt (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hAu : A.card = prob.u)
    (huM : prob.u < prob.M) {α β K : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hK : 0 < K) :
    ENNReal.ofReal (binKL β α /
      upperOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) (binKL β α / binKL α β) K) ≤
      optimalExpectedTimeENNReal prob S A α β K := by
  have hA : A ∈ prob.admissibleSets := ⟨hAu ▸ hlu.le, hAu.le⟩
  have hlA : prob.l < A.card := hAu ▸ hlu
  have hc := card_compl_add_eq A
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hKa := anomBudget_pos hAne prob.anomKL_pos
  have hKc := nullBudget_pos hAc prob.nullKL_pos
  have hIa := minAnomKL_pos hAne prob.anomKL_pos
  have hJa := minNullKL_pos hAc prob.nullKL_pos
  have hkl1 : 0 < binKL α β := binKL_pos ⟨hα, by linarith⟩ ⟨hβ, by linarith⟩ hαβ
  have hkl2 : 0 < binKL β α := binKL_pos ⟨hβ, by linarith⟩ ⟨hα, by linarith⟩ (by linarith)
  set r' := binKL β α / binKL α β
  have hr' : 0 < r' := div_pos hkl2 hkl1
  have hden_pos := upperOptVal_pos hKa hKc hIa hJa hr' hK
  refine nonasymp_lowerBound_of_two_sided prob S hA hAne hAc hK hden_pos
    fun R hR T hT Δ hΔ herr hT_fin p hp_mem i hi j hj hti htj ↦ ?_
  have h2 := lemma_C2_ii prob S hR hA hlA hT hΔ hα hβ hαβ herr hT_fin i hi
  have h3 := (le_max_left (binKL α β) (binKL β α)).trans
    (lemma_C2_iii_sharp prob S hR hA hT hΔ hα hβ hαβ herr hT_fin i hi j hj)
  rw [hti] at h2
  rw [hti, htj, ← mul_add] at h3
  have h3' : binKL β α ≤ (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal *
      (r' * (p.1 * minAnomKL prob.anomKL A + p.2 * minNullKL prob.nullKL A)) := by
    calc binKL β α = r' * binKL α β := by simp only [r']; field_simp [hkl1.ne']
      _ ≤ r' * ((∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal *
            (p.1 * minAnomKL prob.anomKL A + p.2 * minNullKL prob.nullKL A)) :=
          mul_le_mul_of_nonneg_left h3 hr'.le
      _ = _ := by ring
  have hmin : binKL β α ≤ (∫⁻ ω, ENat.toENNReal (T ω) ∂(S.meas A)).toReal *
      upperObj (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r' p := by
    rw [upperObj_def, mul_min_of_nonneg _ _ ENNReal.toReal_nonneg]
    exact le_min h2 h3'
  exact hmin.trans (mul_le_mul_of_nonneg_left
    ((upperMaxPair_attained hKa hKc hIa hJa hr' hK.le).2 p hp_mem) ENNReal.toReal_nonneg)

end NonAsymptoticLowerBounds

/-! ### Universal asymptotic lower bounds: Theorem 5.1 -/

section Theorem51

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma asympEq_div_of_tendsto {num₁ num₂ den : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)} {d : ℝ}
    (hnum : AsympEq num₁ num₂ F) (hden : Tendsto den F (𝓝 d)) (hd : 0 < d) :
    AsympEq (fun p ↦ num₁ p / den p) (fun p ↦ num₂ p / d) F := by
  rw [asympEq_def] at hnum ⊢
  have hratio : Tendsto (fun p ↦ d / den p) F (𝓝 1) := by
    simpa [div_eq_mul_inv, mul_inv_cancel₀ hd.ne'] using
      (hden.inv₀ hd.ne').const_mul d
  have hprod : Tendsto (fun p ↦ (num₁ p / num₂ p) * (d / den p)) F (𝓝 1) := by
    simpa using hnum.mul hratio
  refine hprod.congr' ?_
  filter_upwards [hnum (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hden (Ioi_mem_nhds hd)] with p hp1 hp2
  have hn2 : num₂ p ≠ 0 := fun h0 ↦ by
    simp only [Set.mem_preimage, Set.mem_Ioi, h0, div_zero] at hp1; norm_num at hp1
  have hdp : den p ≠ 0 := hp2.ne'
  field_simp [hn2, hdp, hd.ne']

private lemma asympGe_of_eventually_le_of_asympEq {f g h : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)}
    (hfg : ∀ᶠ p in F, g p ≤ f p) (hgh : AsympEq g h F) (hh : ∀ᶠ p in F, 0 ≤ h p) :
    AsympGe f h F := by
  intro ε hε
  filter_upwards [hfg, hgh.asympGe hh ε hε] with p h1 h2
  exact h2.trans h1

private lemma eventually_small_pairs {F : Filter (ℝ × ℝ)} (hF : F ≤ arbitraryAsympFilter) :
    ∀ᶠ p : ℝ × ℝ in F, 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 := by
  have h1 : ∀ᶠ p : ℝ × ℝ in arbitraryAsympFilter, p.1 ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    tendsto_fst (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
  have h2 : ∀ᶠ p : ℝ × ℝ in arbitraryAsympFilter, p.2 ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    tendsto_snd (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
  exact (h1.and h2).mono (fun p ⟨hp1, hp2⟩ ↦ ⟨hp1.1, hp2.1, by linarith [hp1.2, hp2.2]⟩)
    |>.filter_mono hF

private lemma asympEq_abs_log_fst_mul_snd {r : ℝ} (hr : 0 < r) :
    AsympEq (fun p : ℝ × ℝ ↦ |Real.log p.1|) (fun p : ℝ × ℝ ↦ r * |Real.log p.2|)
      (asympFilter r) := by
  rw [asympEq_def]
  have hrat : Tendsto (fun p : ℝ × ℝ ↦ |Real.log p.1| / |Real.log p.2|) (asympFilter r) (𝓝 r) :=
    tendsto_comap.mono_left inf_le_right
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ (|Real.log p.1| / |Real.log p.2|) / r)
      (asympFilter r) (𝓝 1) := by
    simpa [div_self hr.ne'] using hrat.div_const r
  refine hlim.congr' ?_
  filter_upwards [eventually_small_pairs (asympFilter_le_arbitraryAsympFilter r)] with p hp
  rw [div_div, mul_comm]

/-- Numerator matching the normalization of `asympDenomSharp` in `OptimizationSharp.lean`:
`|\log(\alpha \wedge \beta)|` when `l = u` and `|\log \beta|` when `l < u`. -/
noncomputable def asympNumer (l u : ℕ) (α β : ℝ) : ℝ :=
  if l = u then |Real.log (min α β)| else |Real.log β|

/-- Definitional unfolding of `asympNumer`. -/
theorem asympNumer_def (l u : ℕ) (α β : ℝ) :
    asympNumer l u α β = if l = u then |Real.log (min α β)| else |Real.log β| := by rfl

/-- **Theorem 5.1(i)** (`\label{LB_gap}`, equation `(31)`): when `l = u`,
`\mathcal{J}_A(\alpha, \beta, K) \gtrsim |\log(\alpha \wedge \beta)| / (x_A I_A^* + y_A J_A^*)`
as `\alpha, \beta \to 0+` arbitrarily. -/
theorem theorem_5_1_i (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l = prob.u) {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {r K : ℝ} (hK : 0 < K)
    (hfin : ∀ᶠ p in arbitraryAsympFilter, optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤) :
    AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ |Real.log (min p.1 p.2)| /
        (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
         yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A))
      arbitraryAsympFilter := by
  have hlu_pos := prob.hl_eq hlu
  have hc := card_compl_add_eq A
  have hAne : A.Nonempty := Finset.card_pos.mp (by have := hA.1; omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := hA.2; omega)
  have hKa := anomBudget_pos hAne prob.anomKL_pos
  have hKc := nullBudget_pos hAc prob.nullKL_pos
  have hIa := minAnomKL_pos hAne prob.anomKL_pos
  have hJa := minNullKL_pos hAc prob.nullKL_pos
  set d := xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
    yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A
  have hd_pos : 0 < d := by
    have hpair : (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K,
        yOpt prob.l prob.u prob.anomKL prob.nullKL A r K) =
        linMaxPair (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
          (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) K := by
      by_cases hslope : anomBudget prob.anomKL A ≤
          klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A
      · ext
        · rw [xOpt_eq_of_eq_le hlu hslope, linMaxPair_def, ← klRatio_def,
            ite_eq_left_iff.mpr fun h ↦ absurd hslope h]
        · rw [yOpt_eq_of_eq_le hlu hslope, linMaxPair_def, ← klRatio_def,
            ite_eq_left_iff.mpr fun h ↦ absurd hslope h]
      · ext
        · rw [xOpt_eq_of_eq_gt hlu (lt_of_not_ge hslope), linMaxPair_def, ← klRatio_def,
            ite_eq_right_iff.mpr fun h ↦ absurd h hslope]
        · rw [yOpt_eq_of_eq_gt hlu (lt_of_not_ge hslope), linMaxPair_def, ← klRatio_def,
            ite_eq_right_iff.mpr fun h ↦ absurd h hslope]
    have : d = linObj (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A)
        (linMaxPair (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
          (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) K) := by
      rw [← hpair, linObj_def]
    rw [this]; exact linObj_linMaxPair_pos hKa hKc hIa hJa hK
  refine asympGe_of_eventually_le_of_asympEq (g := fun p ↦ binKLSym (min p.1 p.2) / d) ?_
    (asympEq_div_of_tendsto asympEq_binKLSym_min_abs_log tendsto_const_nhds hd_pos)
    (Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) hd_pos.le)
  filter_upwards [eventually_small_pairs le_rfl, hfin] with p ⟨h1, h2, h12⟩ hp_fin
  have hnb := nonasymp_lowerBound_eq prob S hlu hA (r := r) h1 h2 h12 hK
  have hnn : 0 ≤ binKLSym (min p.1 p.2) / d := by
    rw [binKLSym_def]
    exact div_nonneg (binKL_nonneg ⟨lt_min h1 h2, by linarith [min_le_left p.1 p.2]⟩
      ⟨lt_min h1 h2, by linarith [min_le_left p.1 p.2]⟩) hd_pos.le
  rw [optimalExpectedTime_def]
  simpa [d, ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hp_fin.ne hnb

/-- Asymptotic equivalence `|\log \alpha| / (x_A I_A^*) \sim |\log \beta| / (y_A J_A^*)` in
Theorem 5.1(ii) equation `(33)`. -/
theorem asympEq_interior_bounds (prob : AnomalyProblem 𝕊) (hlu : prob.l < prob.u)
    {A : Finset (Fin prob.M)} (hlA : prob.l < A.card) (hAu : A.card < prob.u)
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    AsympEq
      (fun p ↦ |Real.log p.1| /
        (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A))
      (fun p ↦ |Real.log p.2| /
        (yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A))
      (asympFilter r) := by
  obtain ⟨_, _, hKa, hKc, hIa, hJa⟩ :=
    klPos_of_card_bounds prob (by omega) (hAu.trans_le prob.hu_le)
  have hxy : (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K,
      yOpt prob.l prob.u prob.anomKL prob.nullKL A r K) =
      intMaxPair (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r K := by
    ext
    · simp only [xOpt_eq_of_lt_lt hlu hlA hAu, intMaxPair_def, ← klRatio_def, inv_div]
    · simp only [yOpt_eq_of_lt_lt hlu hlA hAu, intMaxPair_def, ← klRatio_def, inv_div]
  have hrat_eq : xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A =
      r * (yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A) := by
    have := intMaxPair_ratio_eq (Ka := anomBudget prob.anomKL A) (Kc := nullBudget prob.nullKL A)
      hIa hJa hr (K := K)
    simpa [← hxy] using this
  have hden_pos :
      0 < yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A := by
    have hp := intOptVal_pos hKa hKc hIa hJa hr hK
    rw [intOptVal_def, intObj_def, ← hxy, hrat_eq, min_self] at hp
    exact (mul_pos_iff_of_pos_left hr).mp hp
  have heq : (fun p : ℝ × ℝ ↦ |Real.log p.1| /
      (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A)) =
      fun p ↦ |Real.log p.1| /
        (r * (yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A)) := by
    ext p; rw [hrat_eq]
  rw [heq]
  have h1 := asympEq_div_of_tendsto (asympEq_abs_log_fst_mul_snd hr)
    (tendsto_const_nhds (x := r * (yOpt prob.l prob.u prob.anomKL prob.nullKL A r K *
      minNullKL prob.nullKL A))) (mul_pos hr hden_pos)
  refine h1.congr' (Eventually.of_forall fun p ↦ ?_)
  have hrne := hr.ne'
  have hdne := hden_pos.ne'
  simp only
  rw [mul_div_mul_left _ _ hrne]

/-- **Theorem 5.1(ii) (interior case `l < |A| < u`, equation `(33)`)**:
`\mathcal{J}_A(\alpha, \beta, K) \gtrsim |\log \alpha| / (x_A I_A^*)`. -/
theorem theorem_5_1_ii_interior (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hlA : prob.l < A.card)
    (hAu : A.card < prob.u) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hfin : ∀ᶠ p in asympFilter r, optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤) :
    AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ |Real.log p.1| /
        (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A))
      (asympFilter r) := by
  obtain ⟨_, _, hKa, hKc, hIa, hJa⟩ :=
    klPos_of_card_bounds prob (by omega) (hAu.trans_le prob.hu_le)
  have hxy : (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K,
      yOpt prob.l prob.u prob.anomKL prob.nullKL A r K) =
      intMaxPair (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r K := by
    ext
    · simp only [xOpt_eq_of_lt_lt hlu hlA hAu, intMaxPair_def, ← klRatio_def, inv_div]
    · simp only [yOpt_eq_of_lt_lt hlu hlA hAu, intMaxPair_def, ← klRatio_def, inv_div]
  have hval_eq : intOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
      (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r K =
      xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A := by
    rw [intOptVal_def, intObj_def, ← intMaxPair_ratio_eq hIa hJa hr, min_self, ← hxy]
  have hd_pos : 0 < xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A := by
    rw [← hval_eq]; exact intOptVal_pos hKa hKc hIa hJa hr hK
  have hten : Tendsto (fun p : ℝ × ℝ ↦
      intOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) (binKL p.2 p.1 / binKL p.1 p.2) K)
      (asympFilter r)
      (𝓝 (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A)) := by
    rw [← hval_eq]
    exact tendsto_intOptVal hKa hKc hIa hJa hr hK.le (tendsto_binKL_ratio_asympFilter r)
  refine asympGe_of_eventually_le_of_asympEq ?_
    (asympEq_div_of_tendsto (asympEq_binKL_swap_abs_log r) hten hd_pos)
    (Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) hd_pos.le)
  filter_upwards [eventually_small_pairs (asympFilter_le_arbitraryAsympFilter r), hfin] with
    p ⟨h1, h2, h12⟩ hp_fin
  have hnb := nonasymp_lowerBound_interior prob S hlA hAu h1 h2 h12 hK
  have hkl1 := binKL_pos ⟨h1, by linarith⟩ ⟨h2, by linarith⟩ h12
  have hkl2 := binKL_pos ⟨h2, by linarith⟩ ⟨h1, by linarith⟩ (by linarith)
  have hnn : 0 ≤ binKL p.2 p.1 /
      intOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) (binKL p.2 p.1 / binKL p.1 p.2) K :=
    div_nonneg hkl2.le (intOptVal_pos hKa hKc hIa hJa (div_pos hkl2 hkl1) hK).le
  rw [optimalExpectedTime_def]
  simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hp_fin.ne hnb

/-- **Theorem 5.1(ii) (`|A| = l`, `l = 0 ∨ r ≤ 1`, equation `(34)`)**:
`\mathcal{J}_A(\alpha, \beta, K) \gtrsim |\log \beta| / (y_A J_A^*)`. -/
theorem theorem_5_1_ii_card_eq_l_le (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hAl : A.card = prob.l)
    {r K : ℝ} (h0r : prob.l = 0 ∨ r ≤ 1) (hK : 0 < K)
    (hfin : ∀ᶠ p in asympFilter r, optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤) :
    AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ |Real.log p.2| /
        (yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A))
      (asympFilter r) := by
  have hc := card_compl_add_eq A
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := prob.hu_le; omega)
  have hKc := nullBudget_pos hAc prob.nullKL_pos
  have hJa := minNullKL_pos hAc prob.nullKL_pos
  have hd_pos : 0 < yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A := by
    rw [yOpt_eq_of_card_eq_l_le hlu hAl h0r]
    exact mul_pos (lt_min (div_pos hK hKc) zero_lt_one) hJa
  refine asympGe_of_eventually_le_of_asympEq ?_
    (asympEq_div_of_tendsto (asympEq_binKL_abs_log r) tendsto_const_nhds hd_pos)
    (Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) hd_pos.le)
  filter_upwards [eventually_small_pairs (asympFilter_le_arbitraryAsympFilter r), hfin] with
    p ⟨h1, h2, h12⟩ hp_fin
  have hnb := nonasymp_lowerBound_card_eq_l_le prob S hlu hAl h0r h1 h2 h12 hK
  have hnn : 0 ≤ binKL p.1 p.2 /
      (yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A) :=
    div_nonneg (binKL_nonneg ⟨h1, by linarith⟩ ⟨h2, by linarith⟩) hd_pos.le
  rw [optimalExpectedTime_def]
  simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hp_fin.ne hnb

/-- **Theorem 5.1(ii) (`|A| = l > 0, r > 1`, sharp repaired universal lower bound)**:
`\mathcal{J}_A(\alpha, \beta, K) \gtrsim |\log \alpha| / (x_A^{*,\mathrm{sharp}} I_A^* +
y_A^{*,\mathrm{sharp}} J_A^*)`. -/
theorem theorem_5_1_ii_card_eq_l_gt_sharp (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hAl : A.card = prob.l) (hl0 : 0 < prob.l)
    {r K : ℝ} (hr : 1 < r) (hK : 0 < K)
    (hfin : ∀ᶠ p in asympFilter r, optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤) :
    AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ |Real.log p.1| /
        (xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
         yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A))
      (asympFilter r) := by
  have hc := card_compl_add_eq A
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := prob.hu_le; omega)
  have hKa := anomBudget_pos hAne prob.anomKL_pos
  have hKc := nullBudget_pos hAc prob.nullKL_pos
  have hIa := minAnomKL_pos hAne prob.anomKL_pos
  have hJa := minNullKL_pos hAc prob.nullKL_pos
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hsharp := lowerMax_attained_sharp hlu prob.hu_le hAl hl0 hr prob.anomKL_pos prob.nullKL_pos
    hK.le
  have hnot : ¬ (prob.l < A.card ∧ A.card < prob.u) := by omega
  have hnot0r : ¬ (prob.l = 0 ∨ r ≤ 1) := not_or.mpr ⟨hl0.ne', not_le.mpr hr⟩
  have hval_eq : lowerOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
      (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r K =
      xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
      yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A := by
    rw [hsharp.2.2, asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr fun h ↦ absurd hAl h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot0r]
    field_simp [hr0.ne']
  have hd_pos :
      0 < xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
        yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A := by
    rw [← hval_eq]; exact lowerOptVal_pos hKa hKc hIa hJa hr0 hK
  have hten : Tendsto (fun p : ℝ × ℝ ↦
      lowerOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) (binKL p.2 p.1 / binKL p.1 p.2) K)
      (asympFilter r)
      (𝓝 (xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
          yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A)) := by
    rw [← hval_eq]
    exact tendsto_lowerOptVal hKa hKc hIa hJa hr0 hK.le (tendsto_binKL_ratio_asympFilter r)
  refine asympGe_of_eventually_le_of_asympEq ?_
    (asympEq_div_of_tendsto (asympEq_binKL_swap_abs_log r) hten hd_pos)
    (Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) hd_pos.le)
  filter_upwards [eventually_small_pairs (asympFilter_le_arbitraryAsympFilter r), hfin] with
    p ⟨h1, h2, h12⟩ hp_fin
  have hnb := nonasymp_lowerBound_card_eq_l_gt prob S hlu hAl hl0 h1 h2 h12 hK
  have hkl1 := binKL_pos ⟨h1, by linarith⟩ ⟨h2, by linarith⟩ h12
  have hkl2 := binKL_pos ⟨h2, by linarith⟩ ⟨h1, by linarith⟩ (by linarith)
  have hnn : 0 ≤ binKL p.2 p.1 /
      lowerOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) (binKL p.2 p.1 / binKL p.1 p.2) K :=
    div_nonneg hkl2.le (lowerOptVal_pos hKa hKc hIa hJa (div_pos hkl2 hkl1) hK).le
  rw [optimalExpectedTime_def]
  simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hp_fin.ne hnb

/-- **Theorem 5.1(ii) (`|A| = l > 0, r > 1`, paper equations `(35)`–`(36)` under slope condition)**:
under `\hat{K}_A \le \theta_A \check{K}_A`, the sharp bound coincides with `(x_A, y_A)`. -/
theorem theorem_5_1_ii_card_eq_l_gt_paper (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hAl : A.card = prob.l) (hl0 : 0 < prob.l)
    {r K : ℝ} (hr : 1 < r) (hK : 0 < K)
    (hslope :
      anomBudget prob.anomKL A ≤ klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A)
    (hfin : ∀ᶠ p in asympFilter r, optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤) :
    AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ |Real.log p.1| /
        (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
         yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A))
      (asympFilter r) := by
  have hagree := xyOptSharp_eq_xyOpt_of_card_eq_l prob.hu_le hlu hAl prob.anomKL_pos prob.nullKL_pos
    (r := r) (K := K) (Or.inr (Or.inr (Or.inl hslope)))
  simpa [hagree.1, hagree.2] using
    theorem_5_1_ii_card_eq_l_gt_sharp prob S hlu hAl hl0 hr hK hfin

/-- **Theorem 5.1(ii) (`|A| = u`, `u = M ∨ 1 ≤ r`, equation `(37)`)**:
`\mathcal{J}_A(\alpha, \beta, K) \gtrsim |\log \alpha| / (x_A I_A^*)`. -/
theorem theorem_5_1_ii_card_eq_u_ge (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hAu : A.card = prob.u)
    {r K : ℝ} (huMr : prob.u = prob.M ∨ 1 ≤ r) (hK : 0 < K)
    (hfin : ∀ᶠ p in asympFilter r, optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤) :
    AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ |Real.log p.1| /
        (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A))
      (asympFilter r) := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hKa := anomBudget_pos hAne prob.anomKL_pos
  have hIa := minAnomKL_pos hAne prob.anomKL_pos
  have hd_pos : 0 < xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A := by
    rw [xOpt_eq_of_card_eq_u_ge hlu hAu huMr]
    exact mul_pos (lt_min (div_pos hK hKa) zero_lt_one) hIa
  refine asympGe_of_eventually_le_of_asympEq ?_
    (asympEq_div_of_tendsto (asympEq_binKL_swap_abs_log r) tendsto_const_nhds hd_pos)
    (Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) hd_pos.le)
  filter_upwards [eventually_small_pairs (asympFilter_le_arbitraryAsympFilter r), hfin] with
    p ⟨h1, h2, h12⟩ hp_fin
  have hnb := nonasymp_lowerBound_card_eq_u_ge prob S hlu hAu huMr h1 h2 h12 hK
  have hnn : 0 ≤ binKL p.2 p.1 /
      (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A) :=
    div_nonneg (binKL_nonneg ⟨h2, by linarith⟩ ⟨h1, by linarith⟩) hd_pos.le
  rw [optimalExpectedTime_def]
  simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hp_fin.ne hnb

/-- **Theorem 5.1(ii) (`|A| = u < M, r < 1`, sharp repaired universal lower bound)**:
`\mathcal{J}_A(\alpha, \beta, K) \gtrsim |\log \beta| / (x_A^{*,\mathrm{sharp}} I_A^* +
y_A^{*,\mathrm{sharp}} J_A^*)`. -/
theorem theorem_5_1_ii_card_eq_u_lt_sharp (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hAu : A.card = prob.u)
    (huM : prob.u < prob.M) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hK : 0 < K)
    (hfin : ∀ᶠ p in asympFilter r, optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤) :
    AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ |Real.log p.2| /
        (xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
         yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A))
      (asympFilter r) := by
  have hc := card_compl_add_eq A
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hKa := anomBudget_pos hAne prob.anomKL_pos
  have hKc := nullBudget_pos hAc prob.nullKL_pos
  have hIa := minAnomKL_pos hAne prob.anomKL_pos
  have hJa := minNullKL_pos hAc prob.nullKL_pos
  have hsharp := upperMax_attained_sharp hlu hAu huM hr0 hr1 prob.anomKL_pos prob.nullKL_pos hK.le
  have hnot1 : ¬ (prob.l < A.card ∧ A.card < prob.u) := by omega
  have hnot2 : A.card ≠ prob.l := by omega
  have hnotu : ¬ (prob.u = prob.M ∨ 1 ≤ r) := not_or.mpr ⟨huM.ne, not_le.mpr hr1⟩
  set d := xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
    yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A
  have hval_eq : upperOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
      (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r K = r * d := by
    rw [hsharp.2.2, asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot1, ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
      ite_eq_left_iff.mpr fun h ↦ absurd hAu h, ite_eq_right_iff.mpr fun h ↦ absurd h hnotu]
  have hrd_pos : 0 < r * d := by
    rw [← hval_eq]; exact upperOptVal_pos hKa hKc hIa hJa hr0 hK
  have hd_pos : 0 < d := (mul_pos_iff_of_pos_left hr0).mp hrd_pos
  have hten : Tendsto (fun p : ℝ × ℝ ↦
      upperOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) (binKL p.2 p.1 / binKL p.1 p.2) K)
      (asympFilter r) (𝓝 (r * d)) := by
    rw [← hval_eq]
    exact tendsto_upperOptVal hKa hKc hIa hJa hr0 hK.le (tendsto_binKL_ratio_asympFilter r)
  have hnum : AsympEq (fun p : ℝ × ℝ ↦ binKL p.2 p.1) (fun p : ℝ × ℝ ↦ r * |Real.log p.2|)
      (asympFilter r) :=
    (asympEq_binKL_swap_abs_log r).trans (asympEq_abs_log_fst_mul_snd hr0)
  have heq_quot : AsympEq (fun p : ℝ × ℝ ↦ binKL p.2 p.1 /
      upperOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) (binKL p.2 p.1 / binKL p.1 p.2) K)
      (fun p : ℝ × ℝ ↦ |Real.log p.2| / d) (asympFilter r) := by
    refine (asympEq_div_of_tendsto hnum hten hrd_pos).congr' (Eventually.of_forall fun p ↦ ?_)
    simp only
    rw [mul_div_mul_left _ _ hr0.ne']
  refine asympGe_of_eventually_le_of_asympEq ?_ heq_quot
    (Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) hd_pos.le)
  filter_upwards [eventually_small_pairs (asympFilter_le_arbitraryAsympFilter r), hfin] with
    p ⟨h1, h2, h12⟩ hp_fin
  have hnb := nonasymp_lowerBound_card_eq_u_lt prob S hlu hAu huM h1 h2 h12 hK
  have hkl1 := binKL_pos ⟨h1, by linarith⟩ ⟨h2, by linarith⟩ h12
  have hkl2 := binKL_pos ⟨h2, by linarith⟩ ⟨h1, by linarith⟩ (by linarith)
  have hnn : 0 ≤ binKL p.2 p.1 /
      upperOptVal (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
        (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) (binKL p.2 p.1 / binKL p.1 p.2) K :=
    div_nonneg hkl2.le (upperOptVal_pos hKa hKc hIa hJa (div_pos hkl2 hkl1) hK).le
  rw [optimalExpectedTime_def]
  simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hp_fin.ne hnb

/-- **Theorem 5.1(ii) (`|A| = u < M, r < 1`, paper equations `(38)`–`(39)` under slope condition)**:
under `\theta_A \check{K}_A \le \hat{K}_A`, the sharp bound coincides with `(x_A, y_A)`. -/
theorem theorem_5_1_ii_card_eq_u_lt_paper (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (hlu : prob.l < prob.u) {A : Finset (Fin prob.M)} (hAu : A.card = prob.u)
    (huM : prob.u < prob.M) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hK : 0 < K)
    (hslope :
      klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A ≤ anomBudget prob.anomKL A)
    (hfin : ∀ᶠ p in asympFilter r, optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤) :
    AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ |Real.log p.2| /
        (xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
         yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A))
      (asympFilter r) := by
  have hagree := xyOptSharp_eq_xyOpt_of_card_eq_u prob.hu_le hlu hAu prob.anomKL_pos prob.nullKL_pos
    hr0 (K := K) (Or.inr (Or.inr (Or.inl hslope)))
  simpa [hagree.1, hagree.2] using
    theorem_5_1_ii_card_eq_u_lt_sharp prob S hlu hAu huM hr0 hr1 hK hfin

/-- **Unified sharp Theorem 5.1**: for every admissible `A ∈ 𝒫_{l, u}`, budget `K > 0`, and
log-error ratio `r > 0`, `\mathcal{J}_A(\alpha, \beta, K) \gtrsim \mathrm{asympNumer} /
\mathrm{asympDenomSharp}` along `asympRateFilter l u r`. -/
theorem theorem_5_1_sharp (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hfin : ∀ᶠ p in asympRateFilter prob.l prob.u r,
      optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤) :
    AsympGe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
      (asympRateFilter prob.l prob.u r) := by
  rcases eq_or_lt_of_le prob.hl_le with hlu | hlu
  · rw [asympRateFilter_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h] at hfin ⊢
    have hnum : ∀ p : ℝ × ℝ, asympNumer prob.l prob.u p.1 p.2 = |Real.log (min p.1 p.2)| :=
      fun p ↦ by rw [asympNumer_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h]
    have hden : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K =
        xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
        yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A := by
      rw [asympDenomSharp_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h,
        xOptSharp_eq_xOpt_of_eq hlu, yOptSharp_eq_yOpt_of_eq hlu]
    simp_rw [hnum, hden]
    exact theorem_5_1_i prob S hlu hA hK hfin
  · rw [asympRateFilter_of_ne hlu.ne] at hfin ⊢
    have hnum : ∀ p : ℝ × ℝ, asympNumer prob.l prob.u p.1 p.2 = |Real.log p.2| := fun p ↦ by
      rw [asympNumer_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne]
    simp_rw [hnum]
    by_cases hmid : prob.l < A.card ∧ A.card < prob.u
    · have hden : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K =
          yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A := by
        rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
          ite_eq_left_iff.mpr fun h ↦ absurd hmid h, yOptSharp_eq_yOpt_of_lt_lt hlu hmid.1 hmid.2]
      rw [hden]
      have h1 := theorem_5_1_ii_interior prob S hlu hmid.1 hmid.2 hr hK hfin
      have heq := asympEq_interior_bounds prob hlu hmid.1 hmid.2 hr hK
      have hc := card_compl_add_eq A
      have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := prob.hu_le; omega)
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hy_nn : 0 ≤ yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A :=
        mul_nonneg (yOpt_mem_Icc prob.hl_le prob.hu_le prob.hl_eq hA prob.anomKL_pos prob.nullKL_pos
          hr hK.le).1 (minNullKL_pos hAc prob.nullKL_pos).le
      exact h1.trans (heq.asympGe (Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) hy_nn))
        (Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) hy_nn)
    · rcases (by have := hA.1; have := hA.2; omega : A.card = prob.l ∨ A.card = prob.u) with
        hAl | hAu
      · by_cases h0r : prob.l = 0 ∨ r ≤ 1
        · have hden : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K =
              yOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A := by
            rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
              ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
              ite_eq_left_iff.mpr fun h ↦ absurd hAl h,
              ite_eq_left_iff.mpr fun h ↦ absurd h0r h,
              (xyOptSharp_eq_xyOpt_of_card_eq_l prob.hu_le hlu hAl prob.anomKL_pos prob.nullKL_pos
                (h0r.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))).2]
          rw [hden]
          exact theorem_5_1_ii_card_eq_l_le prob S hlu hAl h0r hK hfin
        · push Not at h0r
          have hl0 : 0 < prob.l := Nat.pos_of_ne_zero h0r.1
          have hnot0r : ¬ (prob.l = 0 ∨ r ≤ 1) := not_or.mpr ⟨h0r.1, not_le.mpr h0r.2⟩
          set d := xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
            yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A
          have hden : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K = d / r := by
            rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
              ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
              ite_eq_left_iff.mpr fun h ↦ absurd hAl h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnot0r]
          rw [hden]
          have h1 := theorem_5_1_ii_card_eq_l_gt_sharp prob S hlu hAl hl0 h0r.2 hK hfin
          have hc := card_compl_add_eq A
          have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
          have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := prob.hu_le; omega)
          have hsharp := lowerMax_attained_sharp hlu prob.hu_le hAl hl0 h0r.2 prob.anomKL_pos
            prob.nullKL_pos hK.le
          have hd_pos : 0 < d := by
            have hlpos := lowerOptVal_pos (anomBudget_pos hAne prob.anomKL_pos)
              (nullBudget_pos hAc prob.nullKL_pos) (minAnomKL_pos hAne prob.anomKL_pos)
              (minNullKL_pos hAc prob.nullKL_pos) hr hK
            rw [hsharp.2.2, hden] at hlpos
            have : r * (d / r) = d := mul_div_cancel₀ d hr.ne'
            linarith
          have heq : AsympEq (fun p : ℝ × ℝ ↦ |Real.log p.1| / d)
              (fun p : ℝ × ℝ ↦ |Real.log p.2| / (d / r)) (asympFilter r) := by
            refine (asympEq_div_of_tendsto (asympEq_abs_log_fst_mul_snd hr)
              (tendsto_const_nhds (x := d)) hd_pos).congr' (Eventually.of_forall fun p ↦ ?_)
            simp only [div_div_eq_mul_div, mul_comm (|Real.log p.2|) r]
          have hnn : ∀ᶠ p : ℝ × ℝ in asympFilter r, 0 ≤ |Real.log p.2| / (d / r) :=
            Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) (div_pos hd_pos hr).le
          exact h1.trans (heq.asympGe hnn) hnn
      · have hnot2 : A.card ≠ prob.l := by omega
        by_cases huMr : prob.u = prob.M ∨ 1 ≤ r
        · set d := xOpt prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A
          have hden : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K = d / r := by
            rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
              ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
              ite_eq_left_iff.mpr fun h ↦ absurd hAu h,
              ite_eq_left_iff.mpr fun h ↦ absurd huMr h,
              (xyOptSharp_eq_xyOpt_of_card_eq_u prob.hu_le hlu hAu prob.anomKL_pos prob.nullKL_pos
                hr (huMr.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))).1]
          rw [hden]
          have h1 := theorem_5_1_ii_card_eq_u_ge prob S hlu hAu huMr hK hfin
          have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
          have hd_pos : 0 < d := by
            simp only [d, xOpt_eq_of_card_eq_u_ge hlu hAu huMr]
            exact mul_pos (lt_min (div_pos hK (anomBudget_pos hAne prob.anomKL_pos)) zero_lt_one)
              (minAnomKL_pos hAne prob.anomKL_pos)
          have heq : AsympEq (fun p : ℝ × ℝ ↦ |Real.log p.1| / d)
              (fun p : ℝ × ℝ ↦ |Real.log p.2| / (d / r)) (asympFilter r) := by
            refine (asympEq_div_of_tendsto (asympEq_abs_log_fst_mul_snd hr)
              (tendsto_const_nhds (x := d)) hd_pos).congr' (Eventually.of_forall fun p ↦ ?_)
            simp only [div_div_eq_mul_div, mul_comm (|Real.log p.2|) r]
          have hnn : ∀ᶠ p : ℝ × ℝ in asympFilter r, 0 ≤ |Real.log p.2| / (d / r) :=
            Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) (div_pos hd_pos hr).le
          exact h1.trans (heq.asympGe hnn) hnn
        · push Not at huMr
          have huM : prob.u < prob.M := lt_of_le_of_ne prob.hu_le huMr.1
          have hnotu : ¬ (prob.u = prob.M ∨ 1 ≤ r) := not_or.mpr ⟨huMr.1, not_le.mpr huMr.2⟩
          have hden : asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K =
              xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minAnomKL prob.anomKL A +
              yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K * minNullKL prob.nullKL A := by
            rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
              ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
              ite_eq_left_iff.mpr fun h ↦ absurd hAu h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnotu]
          rw [hden]
          exact theorem_5_1_ii_card_eq_u_lt_sharp prob S hlu hAu huM hr huMr.2 hK hfin

end Theorem51

end Papers.arxiv_2111_09989

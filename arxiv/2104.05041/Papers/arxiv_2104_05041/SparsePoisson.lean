module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rukuang Huang, "A Phase Transition
   Phenomenon for Ruin Probabilities in a Network of Agents and Objects", arXiv:2104.05041,
   https://arxiv.org/abs/2104.05041. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2104_05041.PhaseTransition
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sparse-Network Mixed-Poisson Approximation and Asymptotic Non-Vacuity

Formalizes Remark 3.4 (`Bernoulli_example.tex`, lines 65–93) of Rukuang Huang, *A Phase Transition
Phenomenon for Ruin Probabilities in a Network of Agents and Objects* (`arXiv:2104.05041`),
together with concrete non-degenerate witnesses certifying non-vacuity of all four asymptotic
theorems of the paper (Corollary 3.2 Parts 1–2, Example 3.3, and Remark 3.4) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2104_05041.groupEdgeVec`, `Papers.arxiv_2104_05041.mixedPoissonGroupEdgeLaw`:
  `{0, 1}`-valued group-edge indicator vector `I ∈ ℕ^d` and mixed independent Poisson law `ℒ(J)`.
* `Papers.arxiv_2104_05041.sparse_poisson_tv_div_two_le`,
  `Papers.arxiv_2104_05041.tendsto_sparse_poisson_tv_zero`: finite-sample total variation bound
  and sparse `p_{kl} = O(d^{-1})` asymptotic vanishing (Remark 3.4).
* `Papers.arxiv_2104_05041.asymptotic_main_theorems_nonvacuous`: non-degenerate parameter
  sequences satisfying all hypotheses and conclusions of all four asymptotic theorems.

## Source correspondence

* `Bernoulli_example.tex`: Remark 3.4 (lines 65–93).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_05041

/-! ### 1. Total Variation Helpers -/

section TotalVariationHelpers

private def bernMeasure (p : ℝ) : Measure ℕ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0

private lemma isProbabilityMeasure_bernMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernMeasure p) := by
  constructor
  simp only [bernMeasure, add_apply, smul_apply, Measure.dirac_apply' _ .univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private lemma bernMeasure_singleton_of_bool {p : ℝ} (b : Bool) :
    bernMeasure p {if b then 1 else 0} = ENNReal.ofReal (bernWeight p b) := by
  cases b <;> simp [bernMeasure, bernWeight_def]

private lemma bernMeasure_singleton_of_ne {p : ℝ} {n : ℕ} (h0 : n ≠ 0) (h1 : n ≠ 1) :
    bernMeasure p {n} = 0 := by
  simp [bernMeasure, h0.symm, h1.symm]

private lemma bernMeasure_le_poissonMeasure_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Set ℕ) :
    bernMeasure p S ≤
      ProbabilityTheory.poissonMeasure (Real.toNNReal p) S + ENNReal.ofReal (p ^ 2) := by
  have hr : (Real.toNNReal p : ℝ) = p := Real.coe_toNNReal p hp0
  have hpo0 : ProbabilityTheory.poissonMeasure (Real.toNNReal p) {0} =
      ENNReal.ofReal (Real.exp (-p)) := by
    rw [ProbabilityTheory.poissonMeasure_singleton, hr]; simp
  have hpo1 : ProbabilityTheory.poissonMeasure (Real.toNNReal p) {1} =
      ENNReal.ofReal (Real.exp (-p) * p) := by
    rw [ProbabilityTheory.poissonMeasure_singleton, hr]; simp
  have hexp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hexp_nn : 0 ≤ Real.exp (-p) := (Real.exp_pos (-p)).le
  by_cases h0 : (0 : ℕ) ∈ S <;> by_cases h1 : (1 : ℕ) ∈ S
  · have hbern : bernMeasure p S = ENNReal.ofReal 1 := by
      simp only [bernMeasure, add_apply, smul_apply,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem h0,
        Set.indicator_of_mem h1, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel]
    have hpo01 : ENNReal.ofReal (Real.exp (-p) + Real.exp (-p) * p) ≤
        ProbabilityTheory.poissonMeasure (Real.toNNReal p) S := by
      rw [ENNReal.ofReal_add hexp_nn (mul_nonneg hexp_nn hp0), ← hpo0, ← hpo1,
        ← measure_union (by simp : Disjoint ({0} : Set ℕ) {1}) (measurableSet_singleton 1)]
      exact measure_mono (Set.union_subset (Set.singleton_subset_iff.mpr h0)
        (Set.singleton_subset_iff.mpr h1))
    rw [hbern]
    calc ENNReal.ofReal 1
        ≤ ENNReal.ofReal (Real.exp (-p) + Real.exp (-p) * p + p ^ 2) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ENNReal.ofReal (Real.exp (-p) + Real.exp (-p) * p) + ENNReal.ofReal (p ^ 2) :=
          ENNReal.ofReal_add (add_nonneg hexp_nn (mul_nonneg hexp_nn hp0)) (sq_nonneg p)
      _ ≤ _ := by gcongr
  · rw [show bernMeasure p S = ENNReal.ofReal (1 - p) by
      simp [bernMeasure, Measure.dirac_apply' _ MeasurableSet.of_discrete, h0, h1]]
    calc ENNReal.ofReal (1 - p) ≤ ENNReal.ofReal (Real.exp (-p)) := ENNReal.ofReal_le_ofReal hexp
      _ = ProbabilityTheory.poissonMeasure (Real.toNNReal p) {0} := hpo0.symm
      _ ≤ ProbabilityTheory.poissonMeasure (Real.toNNReal p) S :=
          measure_mono (Set.singleton_subset_iff.mpr h0)
      _ ≤ _ := le_self_add
  · rw [show bernMeasure p S = ENNReal.ofReal p by
      simp [bernMeasure, Measure.dirac_apply' _ MeasurableSet.of_discrete, h0, h1]]
    calc ENNReal.ofReal p
        ≤ ENNReal.ofReal (Real.exp (-p) * p + p ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ProbabilityTheory.poissonMeasure (Real.toNNReal p) {1} + ENNReal.ofReal (p ^ 2) := by
          rw [ENNReal.ofReal_add (mul_nonneg hexp_nn hp0) (sq_nonneg p), hpo1]
      _ ≤ _ := by gcongr; exact Set.singleton_subset_iff.mpr h1
  · simp [bernMeasure, Measure.dirac_apply' _ MeasurableSet.of_discrete, h0, h1]

private lemma measure_pi_le_add_sum :
    ∀ {d : ℕ} (μ ν : Fin d → Measure ℕ)
      [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
      (r : Fin d → ℝ≥0∞),
      (∀ j (S : Set ℕ), μ j S ≤ ν j S + r j) →
      ∀ (A : Set (Fin d → ℕ)), MeasurableSet A →
        Measure.pi μ A ≤ Measure.pi ν A + ∑ j : Fin d, r j
  | 0, μ, ν, _, _, r, _, A, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
      · simp
      · have hA : A = Set.univ := Set.eq_univ_of_forall fun y ↦ by rwa [Subsingleton.elim y x]
        rw [hA, measure_univ, measure_univ]
  | d + 1, μ, ν, _, _, r, h, A, hA => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℕ) 0
      let B : Set (ℕ × (Fin d → ℕ)) := e.symm ⁻¹' A
      have hB : MeasurableSet B := e.symm.measurable hA
      let μ' : Measure (Fin d → ℕ) := Measure.pi (fun j : Fin d ↦ μ j.succ)
      let ν' : Measure (Fin d → ℕ) := Measure.pi (fun j : Fin d ↦ ν j.succ)
      have hmp_μ := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
      have hmp_ν := MeasureTheory.measurePreserving_piFinSuccAbove ν 0
      have hμA : Measure.pi μ A = ((μ 0).prod μ') B := by
        simpa [e, B, μ', hmp_μ.map_eq] using hmp_μ.measure_preimage_equiv B
      have hνA : Measure.pi ν A = ((ν 0).prod ν') B := by
        simpa [e, B, ν', hmp_ν.map_eq] using hmp_ν.measure_preimage_equiv B
      have hstep1 : ((μ 0).prod μ') B ≤ ((μ 0).prod ν') B + ∑ j : Fin d, r j.succ := by
        rw [Measure.prod_apply hB, Measure.prod_apply hB]
        calc ∫⁻ x, μ' (Prod.mk x ⁻¹' B) ∂μ 0
            ≤ ∫⁻ x, (ν' (Prod.mk x ⁻¹' B) + ∑ j : Fin d, r j.succ) ∂μ 0 :=
              lintegral_mono fun x ↦ measure_pi_le_add_sum (fun j ↦ μ j.succ) (fun j ↦ ν j.succ)
                (fun j ↦ r j.succ) (fun j S ↦ h j.succ S)
                (Prod.mk x ⁻¹' B) (hB.preimage measurable_prodMk_left)
          _ = (∫⁻ x, ν' (Prod.mk x ⁻¹' B) ∂μ 0) + ∑ j : Fin d, r j.succ := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      have hstep2 : ((μ 0).prod ν') B ≤ ((ν 0).prod ν') B + r 0 := by
        rw [Measure.prod_apply_symm hB, Measure.prod_apply_symm hB]
        calc ∫⁻ y, μ 0 ((fun x ↦ (x, y)) ⁻¹' B) ∂ν'
            ≤ ∫⁻ y, (ν 0 ((fun x ↦ (x, y)) ⁻¹' B) + r 0) ∂ν' :=
              lintegral_mono fun y ↦ h 0 ((fun x ↦ (x, y)) ⁻¹' B)
          _ = (∫⁻ y, ν 0 ((fun x ↦ (x, y)) ⁻¹' B) ∂ν') + r 0 := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rw [hμA, hνA, Fin.sum_univ_succ]
      calc ((μ 0).prod μ') B
          ≤ ((μ 0).prod ν') B + ∑ j : Fin d, r j.succ := hstep1
        _ ≤ (((ν 0).prod ν') B + r 0) + ∑ j : Fin d, r j.succ := by gcongr
        _ = ((ν 0).prod ν') B + (r 0 + ∑ j : Fin d, r j.succ) := add_assoc _ _ _

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma tvDist_div_two_le_of_forall_le_add {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ A, MeasurableSet A → μ A ≤ ν A + ENNReal.ofReal R) :
    MeasureTheory.tvDist μ ν / 2 ≤ R := by
  have hetv : MeasureTheory.etvDist μ ν ≤ 2 * ENNReal.ofReal R :=
    (MeasureTheory.etvDist_le_two_mul_iff (by rw [measure_univ, measure_univ])).mpr h
  have htv : MeasureTheory.tvDist μ ν ≤ 2 * R := by
    rw [MeasureTheory.tvDist]
    calc (MeasureTheory.etvDist μ ν).toReal
        ≤ (2 * ENNReal.ofReal R).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hetv
      _ = 2 * R := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR]; norm_num
  linarith

end TotalVariationHelpers

/-! ### 2. Remark 3.4: Sparse-Network Mixed-Poisson Approximation -/

section Remark34

/-- Vector of `{0, 1}`-valued group-edge indicators `I = (I_1, …, I_d) ∈ ℕ^d` on `SBMOmega params`
(`Bernoulli_example.tex`, lines 68–70). -/
def groupEdgeVec (params : RiskParams) (Q : Finset (Fin params.q)) (ω : SBMOmega params) :
    Fin params.d → ℕ :=
  fun j ↦ if groupEdgeInd Q ω.2.2 j = 1 then 1 else 0

theorem groupEdgeVec_def (params : RiskParams) (Q : Finset (Fin params.q))
    (ω : SBMOmega params) :
    groupEdgeVec params Q ω = fun j ↦ if groupEdgeInd Q ω.2.2 j = 1 then 1 else 0 := by rfl

@[simp]
theorem groupEdgeVec_apply (params : RiskParams) (Q : Finset (Fin params.q))
    (ω : SBMOmega params) (j : Fin params.d) :
    groupEdgeVec params Q ω j = if groupEdgeInd Q ω.2.2 j = 1 then 1 else 0 := by rfl

/-- Canonical mixed-Poisson approximating law `ℒ(J)` on `ℕ^d`: conditional on `C^Q = c`, the
coordinates `J_1(c_1), …, J_d(c_d)` are independent `Poisson(p(c_j))` random variables, mixed over
`C^Q` with weights `ℙ(C^Q = c)` (`Bernoulli_example.tex`, lines 68–73). -/
def mixedPoissonGroupEdgeLaw (params : RiskParams) (Q : Finset (Fin params.q)) :
    Measure (Fin params.d → ℕ) :=
  ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
    ENNReal.ofReal (typeConfigQProb params Q c) •
      Measure.pi fun j : Fin params.d ↦
        ProbabilityTheory.poissonMeasure (Real.toNNReal (condGroupEdgeProb params Q c j))

theorem mixedPoissonGroupEdgeLaw_def (params : RiskParams) (Q : Finset (Fin params.q)) :
    mixedPoissonGroupEdgeLaw params Q =
      ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        ENNReal.ofReal (typeConfigQProb params Q c) •
          Measure.pi fun j : Fin params.d ↦
            ProbabilityTheory.poissonMeasure (Real.toNNReal (condGroupEdgeProb params Q c j)) := by
  rfl

instance isProbabilityMeasure_mixedPoissonGroupEdgeLaw (params : RiskParams)
    (Q : Finset (Fin params.q)) :
    IsProbabilityMeasure (mixedPoissonGroupEdgeLaw params Q) := by
  constructor
  rw [mixedPoissonGroupEdgeLaw, finset_sum_measure_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ typeConfigQProb_nonneg params Q c),
    sum_typeConfigQProb, ENNReal.ofReal_one]

private def mixedBernGroupEdgeLaw (params : RiskParams) (Q : Finset (Fin params.q)) :
    Measure (Fin params.d → ℕ) :=
  ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
    ENNReal.ofReal (typeConfigQProb params Q c) •
      Measure.pi fun j : Fin params.d ↦ bernMeasure (condGroupEdgeProb params Q c j)

private lemma map_groupEdgeVec_eq_mixedBern (params : RiskParams) (Q : Finset (Fin params.q)) :
    (sbmJointMeasure params).map (groupEdgeVec params Q) = mixedBernGroupEdgeLaw params Q := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hmap : ((sbmJointMeasure params).map (groupEdgeVec params Q)) {x} =
      sbmJointMeasure params (groupEdgeVec params Q ⁻¹' {x}) :=
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton x)
  have hpi : ∀ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
      (Measure.pi fun j : Fin params.d ↦ bernMeasure (condGroupEdgeProb params Q c j)) {x} =
        ∏ j : Fin params.d, bernMeasure (condGroupEdgeProb params Q c j) {x j} := fun c ↦ by
    have : ∀ j : Fin params.d,
        IsProbabilityMeasure (bernMeasure (condGroupEdgeProb params Q c j)) := fun j ↦
      isProbabilityMeasure_bernMeasure (condGroupEdgeProb_nonneg params Q c j)
        (condGroupEdgeProb_le_one params Q c j)
    have hsing : ({x} : Set (Fin params.d → ℕ)) = Set.univ.pi (fun j ↦ {x j}) := by
      ext y; simp [funext_iff]
    rw [hsing, Measure.pi_pi]
  by_cases hbin : ∀ j : Fin params.d, x j = 0 ∨ x j = 1
  · let b : Fin params.d → Bool := fun j ↦ decide (x j = 1)
    have hx_eq : ∀ j : Fin params.d, x j = if b j then 1 else 0 := fun j ↦ by
      rcases hbin j with h | h <;> simp [b, h]
    let E : Set (SBMOmega params) :=
      {ω : SBMOmega params | ∀ j, (∃ i ∈ Q, ω.2.2 i j = true) ↔ b j = true}
    have hpre : groupEdgeVec params Q ⁻¹' {x} = E := by
      ext ω
      simp only [E, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff,
        groupEdgeVec_apply]
      refine forall_congr' fun j ↦ ?_
      rw [hx_eq j]
      by_cases h1 : groupEdgeInd Q ω.2.2 j = 1
      · have hex := (groupEdgeInd_eq_one_iff Q ω.2.2 j).mp h1
        cases b j <;> simp [h1, hex]
      · have hno : ¬∃ i ∈ Q, ω.2.2 i j = true := fun hex ↦
          h1 ((groupEdgeInd_eq_one_iff Q ω.2.2 j).mpr hex)
        cases b j <;> simp [h1, hno]
    have hreal : (sbmJointMeasure params).real E =
        ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
          typeConfigQProb params Q c *
            ∏ j : Fin params.d, bernWeight (condGroupEdgeProb params Q c j) (b j) := by
      have hpart : (sbmJointMeasure params).real E =
          ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
            (sbmJointMeasure params).real
              {ω : SBMOmega params |
                typeConfigQ Q ω = c ∧ ∀ j, (∃ i ∈ Q, ω.2.2 i j = true) ↔ b j = true} := by
        simp_rw [E, sbmJointMeasure_real_apply, Set.indicator_apply, Set.mem_ofPred_eq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hω : ∀ j, (∃ i ∈ Q, ω.2.2 i j = true) ↔ b j = true
        · simp only [hω]
          rw [Finset.sum_eq_single (typeConfigQ Q ω)]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp [hω]
      rw [hpart]
      exact Finset.sum_congr rfl fun c _ ↦ sbm_prob_typeConfigQ_and_groupEdges params Q c b
    have hmeas_eq : sbmJointMeasure params E =
      ENNReal.ofReal ((sbmJointMeasure params).real E) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hbw_nn : ∀ c j, 0 ≤ bernWeight (condGroupEdgeProb params Q c j) (b j) := fun c j ↦
      bernWeight_nonneg (condGroupEdgeProb_nonneg params Q c j)
        (condGroupEdgeProb_le_one params Q c j) (b j)
    rw [hmap, hpre, hmeas_eq, hreal, mixedBernGroupEdgeLaw, finset_sum_measure_apply,
      ENNReal.ofReal_sum_of_nonneg fun c _ ↦
        mul_nonneg (typeConfigQProb_nonneg params Q c) (Finset.prod_nonneg fun j _ ↦ hbw_nn c j)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, hpi c]
    rw [ENNReal.ofReal_mul (typeConfigQProb_nonneg params Q c)]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hbw_nn c j]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hx_eq j, bernMeasure_singleton_of_bool]
  · push Not at hbin
    obtain ⟨j₀, h0, h1⟩ := hbin
    have hempty : groupEdgeVec params Q ⁻¹' {x} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro heq
      have hj := congr_fun heq j₀
      simp only [groupEdgeVec_apply] at hj
      split_ifs at hj <;> omega
    rw [hmap, hempty, measure_empty, mixedBernGroupEdgeLaw, finset_sum_measure_apply]
    symm
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, hpi c]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (bernMeasure_singleton_of_ne h0 h1), mul_zero]

/-- **Remark 3.4, finite-sample bound (`Bernoulli_example.tex`, lines 65–82)**:
the total variation distance (normalized by `1 / 2`, i.e. `sup_A |ℙ(I ∈ A) - ℙ(J ∈ A)|`) between
the SBM group-edge indicator vector `I = (I_1, …, I_d)` and the mixed independent Poisson vector
`J` is bounded by `∑_c ℙ(C^Q = c) ∑_{j=1}^d p(c_j)^2`. -/
theorem sparse_poisson_tv_div_two_le (params : RiskParams) (Q : Finset (Fin params.q)) :
    MeasureTheory.tvDist ((sbmJointMeasure params).map (groupEdgeVec params Q))
        (mixedPoissonGroupEdgeLaw params Q) / 2 ≤
      ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
        typeConfigQProb params Q c * ∑ j : Fin params.d, condGroupEdgeProb params Q c j ^ 2 := by
  have : IsProbabilityMeasure ((sbmJointMeasure params).map (groupEdgeVec params Q)) :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete .univ, Set.preimage_univ, measure_univ]⟩
  have hR_nn : 0 ≤ ∑ c : (Q → Fin params.K) × (Fin params.d → Fin params.L),
      typeConfigQProb params Q c * ∑ j : Fin params.d, condGroupEdgeProb params Q c j ^ 2 :=
    Finset.sum_nonneg fun c _ ↦
      mul_nonneg (typeConfigQProb_nonneg params Q c) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  refine tvDist_div_two_le_of_forall_le_add _ _ hR_nn fun A hA ↦ ?_
  let μB := fun c : (Q → Fin params.K) × (Fin params.d → Fin params.L) ↦
    Measure.pi fun j : Fin params.d ↦ bernMeasure (condGroupEdgeProb params Q c j)
  let μP := fun c : (Q → Fin params.K) × (Fin params.d → Fin params.L) ↦
    Measure.pi fun j : Fin params.d ↦
      ProbabilityTheory.poissonMeasure (Real.toNNReal (condGroupEdgeProb params Q c j))
  rw [map_groupEdgeVec_eq_mixedBern, mixedBernGroupEdgeLaw, mixedPoissonGroupEdgeLaw,
    finset_sum_measure_apply, finset_sum_measure_apply]
  have hterm : ∀ c, (ENNReal.ofReal (typeConfigQProb params Q c) • μB c) A ≤
      (ENNReal.ofReal (typeConfigQProb params Q c) • μP c) A +
      ENNReal.ofReal (typeConfigQProb params Q c *
        ∑ j : Fin params.d, condGroupEdgeProb params Q c j ^ 2) := fun c ↦ by
    have : ∀ j : Fin params.d,
        IsProbabilityMeasure (bernMeasure (condGroupEdgeProb params Q c j)) := fun j ↦
      isProbabilityMeasure_bernMeasure (condGroupEdgeProb_nonneg params Q c j)
        (condGroupEdgeProb_le_one params Q c j)
    simp only [smul_apply, smul_eq_mul]
    have hpi : μB c A ≤
        μP c A + ∑ j : Fin params.d, ENNReal.ofReal (condGroupEdgeProb params Q c j ^ 2) :=
      measure_pi_le_add_sum _ _ _ (fun j S ↦ bernMeasure_le_poissonMeasure_add
        (condGroupEdgeProb_nonneg params Q c j) (condGroupEdgeProb_le_one params Q c j) S) A hA
    calc ENNReal.ofReal (typeConfigQProb params Q c) * μB c A
        ≤ ENNReal.ofReal (typeConfigQProb params Q c) *
            (μP c A + ∑ j : Fin params.d, ENNReal.ofReal (condGroupEdgeProb params Q c j ^ 2)) := by
          gcongr
      _ = ENNReal.ofReal (typeConfigQProb params Q c) * μP c A +
          ENNReal.ofReal (typeConfigQProb params Q c *
            ∑ j : Fin params.d, condGroupEdgeProb params Q c j ^ 2) := by
          rw [mul_add, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ sq_nonneg _),
            ← ENNReal.ofReal_mul (typeConfigQProb_nonneg params Q c)]
  calc ∑ c, (ENNReal.ofReal (typeConfigQProb params Q c) • μB c) A
      ≤ ∑ c, ((ENNReal.ofReal (typeConfigQProb params Q c) • μP c) A +
          ENNReal.ofReal (typeConfigQProb params Q c *
            ∑ j : Fin params.d, condGroupEdgeProb params Q c j ^ 2)) :=
        Finset.sum_le_sum fun c _ ↦ hterm c
    _ = (∑ c, (ENNReal.ofReal (typeConfigQProb params Q c) • μP c) A) +
        ENNReal.ofReal (∑ c, typeConfigQProb params Q c *
          ∑ j : Fin params.d, condGroupEdgeProb params Q c j ^ 2) := by
        rw [Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun c _ ↦
          mul_nonneg (typeConfigQProb_nonneg params Q c) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)]

/-- **Remark 3.4, sparse asymptotic convergence (`Bernoulli_example.tex`, lines 83–86)**:
when `(params d).d = d`, `|Q(d)| ≤ Q_max`, and `p_{kl}(d) ≤ B d^{-1}` for all `k, l`, the total
variation distance `d_TV(ℒ(I), ℒ(J)) / 2` converges to `0` as `d → ∞`. -/
theorem tendsto_sparse_poisson_tv_zero
    (params : ℕ → RiskParams) (Q : ∀ d, Finset (Fin (params d).q))
    (hd_eq : ∀ᶠ d : ℕ in atTop, (params d).d = d)
    {Q_max : ℕ} (hQ_le : ∀ d, (Q d).card ≤ Q_max)
    {B : ℝ} (hB : 0 ≤ B)
    (hp_hi : ∀ᶠ d : ℕ in atTop, ∀ k l, (params d).p k l ≤ B * (d : ℝ)⁻¹) :
    Tendsto (fun d : ℕ ↦
      MeasureTheory.tvDist
        ((sbmJointMeasure (params d)).map (groupEdgeVec (params d) (Q d)))
        (mixedPoissonGroupEdgeLaw (params d) (Q d)) / 2) atTop (𝓝 0) := by
  have hinv : Tendsto (fun d : ℕ ↦ ((Q_max : ℝ) * B) ^ 2 * (d : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ((Q_max : ℝ) * B) ^ 2)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun d ↦ div_nonneg MeasureTheory.tvDist_nonneg (by norm_num)) ?_
  filter_upwards [eventually_ge_atTop 1, hd_eq, hp_hi] with d hd1 hdeq hphi
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  refine (sparse_poisson_tv_div_two_le (params d) (Q d)).trans ?_
  have hcfg_le : ∀ c : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L),
      ∑ j : Fin (params d).d, condGroupEdgeProb (params d) (Q d) c j ^ 2 ≤
        ((Q_max : ℝ) * B) ^ 2 * (d : ℝ)⁻¹ := fun c ↦ by
    have hpj : ∀ j : Fin (params d).d,
        condGroupEdgeProb (params d) (Q d) c j ≤ (Q_max : ℝ) * B * (d : ℝ)⁻¹ := fun j ↦ by
      calc condGroupEdgeProb (params d) (Q d) c j
          ≤ ∑ i : Q d, (params d).p (c.1 i) (c.2 j) :=
            condGroupEdgeProb_le_sum (params d) (Q d) c j
        _ ≤ ∑ _i : Q d, B * (d : ℝ)⁻¹ := Finset.sum_le_sum fun _ _ ↦ hphi _ _
        _ = ((Q d).card : ℝ) * (B * (d : ℝ)⁻¹) := by simp
        _ ≤ (Q_max : ℝ) * B * (d : ℝ)⁻¹ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hQ_le d)) (by positivity)
    calc ∑ j : Fin (params d).d, condGroupEdgeProb (params d) (Q d) c j ^ 2
        ≤ ∑ _j : Fin (params d).d, ((Q_max : ℝ) * B * (d : ℝ)⁻¹) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (condGroupEdgeProb_nonneg (params d) (Q d) c j) (hpj j) 2
      _ = ((params d).d : ℝ) * (((Q_max : ℝ) * B * (d : ℝ)⁻¹) ^ 2) := by simp
      _ = ((Q_max : ℝ) * B) ^ 2 * (d : ℝ)⁻¹ := by rw [hdeq]; field_simp [hd_ne]
  calc ∑ c : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L),
        typeConfigQProb (params d) (Q d) c *
          ∑ j : Fin (params d).d, condGroupEdgeProb (params d) (Q d) c j ^ 2
      ≤ ∑ c : (Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L),
        typeConfigQProb (params d) (Q d) c * (((Q_max : ℝ) * B) ^ 2 * (d : ℝ)⁻¹) :=
        Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left (hcfg_le c) (typeConfigQProb_nonneg (params d) (Q d) c)
    _ = ((Q_max : ℝ) * B) ^ 2 * (d : ℝ)⁻¹ := by
        rw [← Finset.sum_mul, sum_typeConfigQProb, one_mul]

end Remark34

/-! ### 3. Asymptotic Non-Vacuity Certification -/

section AsymptoticNonVacuity

private def hetBlockCoeff (k l : Fin 2) : ℝ :=
  if k = 0 ∧ l = 0 then 1 / 4 else if l = 0 then 1 / 2 else 1

private lemma hetBlockCoeff_ge (k l : Fin 2) : (1 / 4 : ℝ) ≤ hetBlockCoeff k l := by
  fin_cases k <;> fin_cases l <;> norm_num [hetBlockCoeff]

private lemma hetBlockCoeff_le (k l : Fin 2) : hetBlockCoeff k l ≤ 1 := by
  fin_cases k <;> fin_cases l <;> norm_num [hetBlockCoeff]

private def mkTwoBlockParams (d : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : RiskParams :=
  { q := 2, d := max d 1, K := 2, L := 2
    hq := ⟨by decide⟩, hd := ⟨by omega⟩, hK := ⟨by decide⟩, hL := ⟨by decide⟩
    lam := 1, hlam := by norm_num, c := fun _ ↦ 2, hc := fun _ ↦ by norm_num
    mu := fun _ ↦ 1, hmu := fun _ ↦ by norm_num
    w := fun _ ↦ 1 / 2, hw_nonneg := fun _ ↦ by norm_num, hw_sum := by simp
    v := fun _ ↦ 1 / 2, hv_nonneg := fun _ ↦ by norm_num, hv_sum := by simp
    p := fun k l ↦ hetBlockCoeff k l * s
    hp_nonneg := fun k l ↦ mul_nonneg (by linarith [hetBlockCoeff_ge k l]) hs0
    hp_le_one := fun k l ↦
      (mul_le_mul (hetBlockCoeff_le k l) hs1 hs0 zero_le_one).trans_eq (mul_one 1) }

private def hetSBMParams (d : ℕ) : RiskParams :=
  mkTwoBlockParams d (((max d 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast le_max_right d 1) (by norm_num))

private def sparseSeqParams (d : ℕ) : RiskParams :=
  mkTwoBlockParams d (((max d 1 : ℕ) : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast le_max_right d 1))

private def bernSeqParams (d : ℕ) : RiskParams :=
  { q := 1, d := max d 1, K := 1, L := 1
    hq := ⟨by decide⟩, hd := ⟨by omega⟩, hK := ⟨by decide⟩, hL := ⟨by decide⟩
    lam := 1, hlam := by norm_num, c := fun _ ↦ 2, hc := fun _ ↦ by norm_num
    mu := fun _ ↦ 1, hmu := fun _ ↦ by norm_num
    w := fun _ ↦ 1, hw_nonneg := fun _ ↦ by norm_num, hw_sum := by simp
    v := fun _ ↦ 1, hv_nonneg := fun _ ↦ by norm_num, hv_sum := by simp
    p := fun _ _ ↦ ((max d 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
    hp_nonneg := fun _ _ ↦ by positivity
    hp_le_one := fun _ _ ↦
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast le_max_right d 1) (by norm_num) }

/-- **Asymptotic non-vacuity certification**: there exist explicit non-degenerate sequences of
`RiskParams` — a heterogeneous `K = 2, L = 2, q = 2, Q = {0, 1}` stochastic block model with
`p_{00} ≠ p_{01}` for Corollary 3.2 Parts 1–2, a `K = 1, L = 1` Bernoulli network with `E = 1 > 0`
for Example 3.3, and a sparse `p = O(d^{-1})` network for Remark 3.4 — satisfying all hypotheses
and conclusions of the four asymptotic theorems of the paper. -/
theorem asymptotic_main_theorems_nonvacuous :
    (∃ (params : ℕ → RiskParams) (Q : ∀ d, Finset (Fin (params d).q))
        (μ_lim : ∀ d, ((Q d → Fin (params d).K) × (Fin (params d).d → Fin (params d).L)) → ℝ),
      (∀ d, (params d).K = 2 ∧ (params d).L = 2 ∧ (params d).q = 2 ∧ (Q d).card = 2) ∧
      (∀ d, 1 ≤ d → (params d).d = d) ∧
      (∀ d (hL : 1 < (params d).L), (params d).p ⟨0, NeZero.pos _⟩ ⟨0, NeZero.pos _⟩ ≠
        (params d).p ⟨0, NeZero.pos _⟩ ⟨1, hL⟩) ∧
      Tendsto (fun d : ℕ ↦
        |(sbmJointMeasure (params d)).real
            {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1} -
          normalMixturePosProb (params d) (Q d)|) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ ↦
        |(sbmJointMeasure (params d)).real
            {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1} -
          (sbmJointMeasure (params d)).real
            {ω : SBMOmega (params d) | 0 < μ_lim d (typeConfigQ (Q d) ω)}|) atTop (𝓝 0)) ∧
    (∃ (params : ℕ → RiskParams) (Q : ∀ d, Finset (Fin (params d).q)),
      (∀ d, (params d).K = 1 ∧ (params d).L = 1 ∧ (Q d).card = 1) ∧
      (∀ d, 1 ≤ d → (params d).d = d) ∧
      Tendsto (fun d : ℕ ↦
        (sbmJointMeasure (params d)).real
          {ω : SBMOmega (params d) | networkPKParam (params d) (Q d) ω.2.2 < 1}) atTop (𝓝 1)) ∧
    (∃ (params : ℕ → RiskParams) (Q : ∀ d, Finset (Fin (params d).q)),
      (∀ d, (params d).K = 2 ∧ (params d).L = 2 ∧ (params d).q = 2 ∧ (Q d).card = 2) ∧
      (∀ d, 1 ≤ d → (params d).d = d) ∧
      Tendsto (fun d : ℕ ↦
        MeasureTheory.tvDist
          ((sbmJointMeasure (params d)).map (groupEdgeVec (params d) (Q d)))
          (mixedPoissonGroupEdgeLaw (params d) (Q d)) / 2) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · let Q : ∀ d, Finset (Fin (hetSBMParams d).q) := fun _ ↦ Finset.univ
    let i0 : ∀ d, Q d := fun d ↦ ⟨⟨0, by simp [hetSBMParams, mkTwoBlockParams]⟩, Finset.mem_univ _⟩
    let i1 : ∀ d, Q d := fun d ↦ ⟨⟨1, by simp [hetSBMParams, mkTwoBlockParams]⟩, Finset.mem_univ _⟩
    let μ_lim : ∀ d,
        ((Q d → Fin (hetSBMParams d).K) × (Fin (hetSBMParams d).d → Fin (hetSBMParams d).L)) →
        ℝ := fun d c ↦
      ((hetSBMParams d).d : ℝ)⁻¹ * ∑ j : Fin (hetSBMParams d).d,
        (hetBlockCoeff (c.1 (i0 d)) (c.2 j) + hetBlockCoeff (c.1 (i1 d)) (c.2 j))
    have hd_eq : ∀ᶠ d : ℕ in atTop, (hetSBMParams d).d = d :=
      (eventually_ge_atTop 1).mono fun _ hd ↦ Nat.max_eq_left hd
    have hQ_card : ∀ d, (Q d).card = 2 := fun _ ↦ by rw [Finset.card_univ, Fintype.card_fin]; rfl
    have hp_lo : ∀ᶠ d : ℕ in atTop, ∀ k l,
        (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (hetSBMParams d).p k l :=
      (eventually_ge_atTop 1).mono fun d hd k l ↦ by
        change (1 / 4 : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          hetBlockCoeff k l * ((max d 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
        rw [Nat.max_eq_left hd]; exact mul_le_mul_of_nonneg_right (hetBlockCoeff_ge k l)
          (by positivity)
    have hp_hi : ∀ᶠ d : ℕ in atTop, ∀ k l,
        (hetSBMParams d).p k l ≤ 1 * (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
      (eventually_ge_atTop 1).mono fun d hd k l ↦ by
        change hetBlockCoeff k l * ((max d 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          1 * (d : ℝ) ^ (-(1 / 2 : ℝ))
        rw [Nat.max_eq_left hd]; exact mul_le_mul_of_nonneg_right (hetBlockCoeff_le k l)
          (by positivity)
    have hξ_eq : ∀ d j, invObjectLoadRatio (hetSBMParams d) j = 2 := fun d j ↦ by
      rw [invObjectLoadRatio_def]; simp [hetSBMParams, mkTwoBlockParams]
    have hξ_lo : ∀ᶠ d : ℕ in atTop, ∀ j, (1 : ℝ) ≤ |invObjectLoadRatio (hetSBMParams d) j - 1| :=
      Eventually.of_forall fun d j ↦ by rw [hξ_eq]; norm_num
    have hξ_hi : ∀ᶠ d : ℕ in atTop, ∀ j, |invObjectLoadRatio (hetSBMParams d) j - 1| ≤ 1 :=
      Eventually.of_forall fun d j ↦ by rw [hξ_eq]; norm_num
    have hμ_gap : ∀ d c, μ_lim d c < -(1 / 4 : ℝ) ∨ (1 / 4 : ℝ) < μ_lim d c := fun d c ↦ by
      right
      have hd_pos : (0 : ℝ) < (hetSBMParams d).d := Nat.cast_pos.mpr (NeZero.pos _)
      have hsum : ((hetSBMParams d).d : ℝ) * (1 / 2 : ℝ) ≤ ∑ j : Fin (hetSBMParams d).d,
          (hetBlockCoeff (c.1 (i0 d)) (c.2 j) + hetBlockCoeff (c.1 (i1 d)) (c.2 j)) :=
        (by simp : ((hetSBMParams d).d : ℝ) * (1 / 2 : ℝ) =
          ∑ _j : Fin (hetSBMParams d).d, (1 / 2 : ℝ)).trans_le <| Finset.sum_le_sum fun j _ ↦ by
            linarith [hetBlockCoeff_ge (c.1 (i0 d)) (c.2 j), hetBlockCoeff_ge (c.1 (i1 d)) (c.2 j)]
      have hge : (1 / 2 : ℝ) ≤ μ_lim d c := by
        dsimp only [μ_lim]; rw [← div_eq_inv_mul, le_div_iff₀ hd_pos]; linarith
      linarith
    have hμ_unif : Tendsto (fun d : ℕ ↦
        Finset.univ.sup' Finset.univ_nonempty fun c ↦
          |(d : ℝ) ^ ((1 / 2 : ℝ) - 1) * configMean (hetSBMParams d) (Q d) c - μ_lim d c|)
        atTop (𝓝 0) := by
      have hbound_lim : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
        (Eventually.of_forall fun d ↦
          let c0 : (Q d → Fin (hetSBMParams d).K) ×
              (Fin (hetSBMParams d).d → Fin (hetSBMParams d).L) :=
            (fun _ ↦ ⟨0, NeZero.pos _⟩, fun _ ↦ ⟨0, NeZero.pos _⟩)
          le_trans (abs_nonneg _)
            (Finset.le_sup' (f := fun c ↦
              |(d : ℝ) ^ ((1 / 2 : ℝ) - 1) * configMean (hetSBMParams d) (Q d) c - μ_lim d c|)
              (Finset.mem_univ c0))) ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      have hd_cast : ((hetSBMParams d).d : ℝ) = (d : ℝ) := by
        change ((max d 1 : ℕ) : ℝ) = (d : ℝ); rw [Nat.max_eq_left hd]
      have hsq : (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) = (d : ℝ)⁻¹ := by
        rw [← Real.rpow_add hd_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
      have huniv : (Finset.univ : Finset (Q d)) = {i0 d, i1 d} := by
        ext ⟨⟨k, hk⟩, _⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          Fin.mk.injEq, true_iff, i0, i1]
        change k < 2 at hk; omega
      have hp_eval : ∀ k l,
          (hetSBMParams d).p k l = hetBlockCoeff k l * (d : ℝ) ^ (-(1 / 2 : ℝ)) := fun k l ↦ by
        change hetBlockCoeff k l * ((max d 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = _
        rw [Nat.max_eq_left hd]
      refine Finset.sup'_le _ _ fun c _ ↦ ?_
      let a0 : Fin (hetSBMParams d).d → ℝ := fun j ↦ hetBlockCoeff (c.1 (i0 d)) (c.2 j)
      let a1 : Fin (hetSBMParams d).d → ℝ := fun j ↦ hetBlockCoeff (c.1 (i1 d)) (c.2 j)
      have hprodQ : ∀ j, condGroupEdgeProb (hetSBMParams d) (Q d) c j =
          (a0 j + a1 j) * (d : ℝ) ^ (-(1 / 2 : ℝ)) - (a0 j * a1 j) * (d : ℝ)⁻¹ := fun j ↦ by
        rw [condGroupEdgeProb_def, huniv, Finset.prod_pair (by intro h; simp [i0, i1] at h),
          hp_eval, hp_eval]
        calc 1 - (1 - a0 j * (d : ℝ) ^ (-(1 / 2 : ℝ))) * (1 - a1 j * (d : ℝ) ^ (-(1 / 2 : ℝ)))
            = (a0 j + a1 j) * (d : ℝ) ^ (-(1 / 2 : ℝ)) -
                (a0 j * a1 j) * ((d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
          _ = _ := by rw [hsq]
      have hdiff_eq : (d : ℝ) ^ ((1 / 2 : ℝ) - 1) * configMean (hetSBMParams d) (Q d) c -
            μ_lim d c =
          -((d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ)⁻¹ * ∑ j, a0 j * a1 j) := by
        rw [configMean_def]
        simp_rw [hξ_eq, show (2 : ℝ) - 1 = 1 by norm_num, one_mul, hprodQ]
        dsimp only [μ_lim]
        rw [hd_cast, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, mul_sub]
        have hfirst : (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((∑ j, (a0 j + a1 j)) * (d : ℝ) ^ (-(1 / 2 : ℝ))) =
            (d : ℝ)⁻¹ * ∑ j, (a0 j + a1 j) := by
          rw [← mul_assoc, mul_comm ((d : ℝ) ^ (-(1 / 2 : ℝ))), mul_assoc, hsq, mul_comm]
        change _ = -((d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ)⁻¹ * ∑ j, a0 j * a1 j)
        rw [hfirst]; ring
      have ha_nn : ∀ j, 0 ≤ a0 j * a1 j := fun j ↦ mul_nonneg
        (by linarith [hetBlockCoeff_ge (c.1 (i0 d)) (c.2 j)])
        (by linarith [hetBlockCoeff_ge (c.1 (i1 d)) (c.2 j)])
      rw [hdiff_eq, abs_neg, abs_of_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (Finset.sum_nonneg fun j _ ↦ ha_nn j))]
      have hsum_le : ∑ j, a0 j * a1 j ≤ (d : ℝ) := by
        calc ∑ j, a0 j * a1 j
            ≤ ∑ _j : Fin (hetSBMParams d).d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
              (mul_le_mul (hetBlockCoeff_le _ _) (hetBlockCoeff_le _ _)
                (by linarith [hetBlockCoeff_ge (c.1 (i1 d)) (c.2 j)]) zero_le_one).trans_eq
                (mul_one 1)
          _ = (d : ℝ) := by simp [hd_cast]
      calc (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ)⁻¹ * ∑ j, a0 j * a1 j
          ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ)⁻¹ * (d : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by field_simp [hd_pos.ne']
    refine ⟨hetSBMParams, Q, μ_lim, fun d ↦ ⟨rfl, rfl, rfl, hQ_card d⟩,
      fun _ hd ↦ Nat.max_eq_left hd, ?_,
      tendsto_abs_prob_networkPKParam_lt_one_sub_normalMixture_zero
        hetSBMParams Q hd_eq (fun _ ↦ Finset.univ_nonempty) (fun d ↦ (hQ_card d).le)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) < 1) hp_lo hp_hi hξ_lo hξ_hi,
      tendsto_abs_prob_networkPKParam_lt_one_sub_prob_mu_pos_zero
        hetSBMParams Q hd_eq (fun _ ↦ Finset.univ_nonempty) (fun d ↦ (hQ_card d).le)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
        (by norm_num : -(1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4)
        hp_hi hξ_lo hξ_hi μ_lim hμ_gap hμ_unif⟩
    intro d _ heq
    have hpos : (0 : ℝ) < ((max d 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    have h14 : (1 / 4 : ℝ) * ((max d 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
        1 * ((max d 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      simpa [hetSBMParams, mkTwoBlockParams, hetBlockCoeff] using heq
    nlinarith
  · let Q : ∀ d, Finset (Fin (bernSeqParams d).q) := fun _ ↦ Finset.univ
    have hd_eq : ∀ᶠ d : ℕ in atTop, (bernSeqParams d).d = d :=
      (eventually_ge_atTop 1).mono fun _ hd ↦ Nat.max_eq_left hd
    have hQ_card : ∀ d, (Q d).card = 1 := fun _ ↦ by
      rw [Finset.card_univ, Fintype.card_fin]; rfl
    have hp_lim : Tendsto (fun d : ℕ ↦
        (bernSeqParams d).p ⟨0, NeZero.pos _⟩ ⟨0, NeZero.pos _⟩ * (d : ℝ) ^ (1 / 2 : ℝ))
        atTop (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      change (1 : ℝ) = ((max d 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 2 : ℝ)
      rw [Nat.max_eq_left hd, ← Real.rpow_add hd_pos]; norm_num
    have hξ_eq : ∀ d j, invObjectLoadRatio (bernSeqParams d) j = 2 := fun d j ↦ by
      rw [invObjectLoadRatio_def]; simp [bernSeqParams]
    have hξ_mean : Tendsto (fun d : ℕ ↦
        (d : ℝ)⁻¹ * ∑ j : Fin (bernSeqParams d).d, (invObjectLoadRatio (bernSeqParams d) j - 1))
        atTop (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      have hd_cast : ((bernSeqParams d).d : ℝ) = (d : ℝ) := by
        change ((max d 1 : ℕ) : ℝ) = (d : ℝ); rw [Nat.max_eq_left hd]
      simp_rw [hξ_eq, show (2 : ℝ) - 1 = 1 by norm_num]
      simp [hd_cast, hd_ne]
    have hbern := bipartite_bernoulli_phase_transition bernSeqParams Q hd_eq
      (fun _ ↦ rfl) (fun _ ↦ rfl) (le_refl 1) hQ_card (D₂ := 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≠ 0)
      hp_lim (Eventually.of_forall fun d j ↦ by rw [hξ_eq]; norm_num)
      (Eventually.of_forall fun d j ↦ by rw [hξ_eq]; norm_num) hξ_mean
    exact ⟨bernSeqParams, Q, fun d ↦ ⟨rfl, rfl, hQ_card d⟩,
      fun _ hd ↦ Nat.max_eq_left hd, by simpa using hbern⟩
  · let Q : ∀ d, Finset (Fin (sparseSeqParams d).q) := fun _ ↦ Finset.univ
    have hd_eq : ∀ᶠ d : ℕ in atTop, (sparseSeqParams d).d = d :=
      (eventually_ge_atTop 1).mono fun _ hd ↦ Nat.max_eq_left hd
    have hQ_card : ∀ d, (Q d).card = 2 := fun _ ↦ by
      rw [Finset.card_univ, Fintype.card_fin]; rfl
    have hp_hi : ∀ᶠ d : ℕ in atTop, ∀ k l, (sparseSeqParams d).p k l ≤ 1 * (d : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with d hd k l
      change hetBlockCoeff k l * ((max d 1 : ℕ) : ℝ)⁻¹ ≤ 1 * (d : ℝ)⁻¹
      rw [Nat.max_eq_left hd]
      exact mul_le_mul_of_nonneg_right (hetBlockCoeff_le k l) (by positivity)
    have hsparse := tendsto_sparse_poisson_tv_zero sparseSeqParams Q hd_eq
      (Q_max := 2) (fun d ↦ (hQ_card d).le) (by norm_num : (0 : ℝ) ≤ 1) hp_hi
    exact ⟨sparseSeqParams, Q, fun d ↦ ⟨rfl, rfl, rfl, hQ_card d⟩,
      fun _ hd ↦ Nat.max_eq_left hd, hsparse⟩

end AsymptoticNonVacuity

end Papers.arxiv_2104_05041

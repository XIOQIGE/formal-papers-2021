module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Dario Paccagnan, Maximilian
   Schiffer, Marco Pavone, "Online Traffic Routing: Deterministic Limits and Data-driven
   Enhancements", arXiv:2109.08706 (v1), https://arxiv.org/abs/2109.08706. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2109_08706.DataDrivenProgram
public import Papers.arxiv_2109_08706.ScenarioOptimization

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.Compact

/-!
# Finite-Menu Degeneracy and Corollary 1 Counterexample for Data-Driven Online Traffic Routing

Formalizes under standard Lean axioms the non-uniqueness and finite-menu degeneracy of the
data-driven offline traffic routing scenario programs from `arXiv:2109.08706v1` (Section 4.4
`\label{cor:scenario-cor}`, lines 436--449, and Remark 1, lines 456--463): empty-subsample ties,
finite-profile non-degeneracy equivalence, and the `M = T = n = 2` counterexample at `K = 4,
β = 1 / 4` (`errata_cor1_otr_counterexample`, two-sided event probability `≤ 5 / 9 < 3 / 4`).
-/
public section
namespace Papers.arxiv_2109_08706
open Finset MeasureTheory

/-! ### Section 1: Empty-Subsample Non-Uniqueness Without Tie-Breaking -/
private lemma not_unique_of_constArc_ties {M T n : ℕ} (hT : 0 < T) (hM : 2 ≤ M)
    (P : ScenarioConvexProgram (T * (M - 1) + 1) (TypedInputSequence T n))
    (hcost : ∀ π, dotProduct P.cost π = extractAlpha π)
    (hmem : ∀ a : Fin M, packTimeIndepPolicy (constArcPolicy a : TimeIndepPolicy T M) 1 ∈
      sampleFeasibleSet P Fin.elim0)
    (hge : ∀ π ∈ sampleFeasibleSet P Fin.elim0, 1 ≤ extractAlpha π) :
    ¬ HasUniqueSubsampleMinimizers P := by
  have : NeZero M := ⟨by omega⟩
  intro hU; obtain ⟨x, hx⟩ := (hasUniqueSubsampleMinimizers_def P).mp hU 0 Fin.elim0 Finset.univ
  rw [isUniqueSubsampleMinimizer_iff] at hx
  have heq (a : Fin M) : packTimeIndepPolicy (constArcPolicy a : TimeIndepPolicy T M) 1 = x :=
    hx.2.2 _ (hmem a) (by rw [hcost, hcost, extractAlpha_packTimeIndepPolicy]; exact hge x hx.1)
  have hpol := congr_arg (fun π ↦ extractTimeIndepPolicy π ⟨0, hT⟩ 0)
    ((heq 0).trans (heq ⟨1, by omega⟩).symm)
  rw [extractTimeIndepPolicy_packTimeIndepPolicy (isSimplexPolicy_constArcPolicy 0),
    extractTimeIndepPolicy_packTimeIndepPolicy (isSimplexPolicy_constArcPolicy ⟨1, by omega⟩)]
    at hpol
  have hne : (0 : Fin M) ≠ ⟨1, by omega⟩ := fun h ↦ by simpa using congr_arg Fin.val h
  simp [constArcPolicy_apply, hne] at hpol
/-- Non-uniqueness of subsample minimizers for `timeIndepScenarioProgram` when `0 < T, 2 ≤ M`. -/
theorem not_hasUniqueSubsampleMinimizers_timeIndepScenarioProgram {M T : ℕ} (hT : 0 < T)
    (hM : 2 ≤ M) (S : ParallelNetwork M) (Θ : VotMenu T) (n : ℕ) :
    ¬ HasUniqueSubsampleMinimizers (timeIndepScenarioProgram S Θ n) := by
  have : NeZero M := ⟨by omega⟩
  refine not_unique_of_constArc_ties hT hM _ (dotProduct_cost_timeIndepScenarioProgram S Θ n)
    (fun a ↦ ?_) fun π hπ ↦
      ((mem_sampleFeasibleSet_timeIndepScenarioProgram_iff S Θ Fin.elim0 π).mp hπ).2
  rw [mem_sampleFeasibleSet_timeIndepScenarioProgram_iff,
    extractTimeIndepPolicy_packTimeIndepPolicy (isSimplexPolicy_constArcPolicy a),
    extractAlpha_packTimeIndepPolicy, isTimeIndepLPFeasible_iff]
  exact ⟨⟨isSimplexPolicy_constArcPolicy a, fun k ↦ Fin.elim0 k⟩, le_rfl⟩
/-- Non-uniqueness for `timeIndepCompactScenarioProgram` when `0 < T`, `2 ≤ M`, `1 ≤ αMax`. -/
theorem not_hasUniqueSubsampleMinimizers_timeIndepCompactScenarioProgram {M T : ℕ} (hT : 0 < T)
    (hM : 2 ≤ M) {αMax : ℝ} (hα : 1 ≤ αMax) (S : ParallelNetwork M) (Θ : VotMenu T) (n : ℕ) :
    ¬ HasUniqueSubsampleMinimizers (timeIndepCompactScenarioProgram S Θ n αMax) := by
  have : NeZero M := ⟨by omega⟩
  refine not_unique_of_constArc_ties hT hM _
    (dotProduct_cost_timeIndepCompactScenarioProgram S Θ n αMax) (fun a ↦ ?_) fun π hπ ↦
      ((mem_sampleFeasibleSet_timeIndepCompactScenarioProgram_iff S Θ αMax Fin.elim0 π).mp hπ).2.1
  rw [mem_sampleFeasibleSet_timeIndepCompactScenarioProgram_iff,
    extractTimeIndepPolicy_packTimeIndepPolicy (isSimplexPolicy_constArcPolicy a),
    extractAlpha_packTimeIndepPolicy, isTimeIndepLPFeasible_iff]
  exact ⟨⟨isSimplexPolicy_constArcPolicy a, fun k ↦ Fin.elim0 k⟩, le_rfl, hα⟩
private lemma not_unique_of_constArc_ties_timeDep {q M T n : ℕ} [NeZero q] (hT : 0 < T)
    (hM : 2 ≤ M) (P : ScenarioConvexProgram (q * T * (M - 1) + 1) (TypedInputSequence T n))
    (hcost : ∀ π, dotProduct P.cost π = extractAlpha π)
    (hmem : ∀ a : Fin M, packTimeDepPolicy (embedTimeIndep q (constArcPolicy a :
      TimeIndepPolicy T M)) 1 ∈ sampleFeasibleSet P Fin.elim0)
    (hge : ∀ π ∈ sampleFeasibleSet P Fin.elim0, 1 ≤ extractAlpha π) :
    ¬ HasUniqueSubsampleMinimizers P := by
  have : NeZero M := ⟨by omega⟩
  intro hU; obtain ⟨x, hx⟩ := (hasUniqueSubsampleMinimizers_def P).mp hU 0 Fin.elim0 Finset.univ
  rw [isUniqueSubsampleMinimizer_iff] at hx
  have heq (a : Fin M) : packTimeDepPolicy (embedTimeIndep q (constArcPolicy a :
      TimeIndepPolicy T M)) 1 = x :=
    hx.2.2 _ (hmem a) (by rw [hcost, hcost, extractAlpha_packTimeDepPolicy]; exact hge x hx.1)
  have hpol := congr_arg (fun π ↦ extractTimeDepPolicy π 0 ⟨0, hT⟩ 0)
    ((heq 0).trans (heq ⟨1, by omega⟩).symm)
  rw [extractTimeDepPolicy_packTimeDepPolicy
      ((isTimeDepSimplexPolicy_embedTimeIndep _).mpr (isSimplexPolicy_constArcPolicy 0)),
    extractTimeDepPolicy_packTimeDepPolicy ((isTimeDepSimplexPolicy_embedTimeIndep _).mpr
      (isSimplexPolicy_constArcPolicy ⟨1, by omega⟩))] at hpol
  have hne : (0 : Fin M) ≠ ⟨1, by omega⟩ := fun h ↦ by simpa using congr_arg Fin.val h
  simp [constArcPolicy_apply, hne] at hpol
/-- Non-uniqueness of subsample minimizers for `timeDepScenarioProgram` when `[NeZero q]`,
`0 < T`, and `2 ≤ M`. -/
theorem not_hasUniqueSubsampleMinimizers_timeDepScenarioProgram {q M T : ℕ} [NeZero q] (hT : 0 < T)
    (hM : 2 ≤ M) (S : ParallelNetwork M) (Θ : VotMenu T) (P_time : TimePartition q) (n : ℕ) :
    ¬ HasUniqueSubsampleMinimizers (timeDepScenarioProgram S Θ P_time n) := by
  have : NeZero M := ⟨by omega⟩
  refine not_unique_of_constArc_ties_timeDep hT hM _
    (dotProduct_cost_timeDepScenarioProgram S Θ P_time n) (fun a ↦ ?_) fun π hπ ↦
      ((mem_sampleFeasibleSet_timeDepScenarioProgram_iff S Θ P_time Fin.elim0 π).mp hπ).2
  rw [mem_sampleFeasibleSet_timeDepScenarioProgram_iff,
    extractTimeDepPolicy_packTimeDepPolicy
      ((isTimeDepSimplexPolicy_embedTimeIndep _).mpr (isSimplexPolicy_constArcPolicy a)),
    extractAlpha_packTimeDepPolicy, isTimeDepLPFeasible_embedTimeIndep_iff,
    isTimeIndepLPFeasible_iff]
  exact ⟨⟨isSimplexPolicy_constArcPolicy a, fun k ↦ Fin.elim0 k⟩, le_rfl⟩
/-- Non-uniqueness for `timeDepCompactScenarioProgram` when `[NeZero q]`, `0 < T`, `2 ≤ M`,
and `1 ≤ αMax`. -/
theorem not_hasUniqueSubsampleMinimizers_timeDepCompactScenarioProgram {q M T : ℕ} [NeZero q]
    (hT : 0 < T) (hM : 2 ≤ M) {αMax : ℝ} (hα : 1 ≤ αMax) (S : ParallelNetwork M) (Θ : VotMenu T)
    (P_time : TimePartition q) (n : ℕ) :
    ¬ HasUniqueSubsampleMinimizers (timeDepCompactScenarioProgram S Θ P_time n αMax) := by
  have : NeZero M := ⟨by omega⟩
  refine not_unique_of_constArc_ties_timeDep hT hM _
    (dotProduct_cost_timeDepCompactScenarioProgram S Θ P_time n αMax) (fun a ↦ ?_) fun π hπ ↦
      ((mem_sampleFeasibleSet_timeDepCompactScenarioProgram_iff S Θ P_time αMax Fin.elim0 π).mp
        hπ).2.1
  rw [mem_sampleFeasibleSet_timeDepCompactScenarioProgram_iff,
    extractTimeDepPolicy_packTimeDepPolicy
      ((isTimeDepSimplexPolicy_embedTimeIndep _).mpr (isSimplexPolicy_constArcPolicy a)),
    extractAlpha_packTimeDepPolicy, isTimeDepLPFeasible_embedTimeIndep_iff,
    isTimeIndepLPFeasible_iff]
  exact ⟨⟨isSimplexPolicy_constArcPolicy a, fun k ↦ Fin.elim0 k⟩, le_rfl, hα⟩

/-! ### Section 2: Finite-Menu Non-Degeneracy Equivalence -/
private lemma subsampleMinimizer_empty_eq {d : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) {m : ℕ}
    (ω : Fin m → Δ) : subsampleMinimizer P hU ω ∅ = subsampleMinimizer P hU Fin.elim0 ∅ := by
  have hf : subsampleFeasibleSet P ω ∅ = subsampleFeasibleSet P Fin.elim0 ∅ := by ext; simp
  rw [subsampleMinimizer_eq_iff, isUniqueSubsampleMinimizer_def, hf]
  exact (isUniqueSubsampleMinimizer_def _ _ _ _).mp (subsampleMinimizer_spec P hU Fin.elim0 ∅)
/-- **Finite-Profile Non-Degeneracy Equivalence**: If `P.constraint` factors through a measurable
map `prof : Δ → Ξ` into a finite discrete space `Ξ`, then `P` is Garatti--Campi non-degenerate
under `ℙ` if and only if the unconstrained domain minimizer already has zero violation risk. -/
theorem isNonDegenerate_iff_risk_zero_of_finite_profile {d : ℕ} {Δ Ξ : Type*}
    [MeasurableSpace Δ] [Finite Ξ] [MeasurableSpace Ξ] [DiscreteMeasurableSpace Ξ]
    (P : ScenarioConvexProgram d Δ) (hU : HasUniqueSubsampleMinimizers P) (ℙ : Measure Δ)
    [IsProbabilityMeasure ℙ] {prof : Δ → Ξ} (hprof_meas : Measurable prof)
    (hprof : ∀ (π : Fin d → ℝ) (δ₁ δ₂ : Δ), prof δ₁ = prof δ₂ →
      P.constraint π δ₁ = P.constraint π δ₂) :
    IsNonDegenerate P hU ℙ ↔ scenarioRisk P ℙ (subsampleMinimizer P hU Fin.elim0 ∅) = 0 := by
  let π₀ := subsampleMinimizer P hU Fin.elim0 ∅
  refine ⟨fun hND ↦ ?_, fun hrisk ↦ ?_⟩
  · cases nonempty_fintype Ξ; by_contra hne
    have hV_ne : ℙ {δ | 0 < P.constraint π₀ δ} ≠ 0 :=
      fun hz ↦ hne (by rw [scenarioRisk_def, Measure.real, hz, ENNReal.toReal_zero])
    let part (ξ : Ξ) : Set Δ := {δ | 0 < P.constraint π₀ δ} ∩ prof ⁻¹' {ξ}
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Ξ) : Set Ξ) part :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
    have hex_ξ : ∃ ξ₀ : Ξ, ℙ (part ξ₀) ≠ 0 := by
      by_contra hall; push Not at hall; apply hV_ne
      have hunion : {δ | 0 < P.constraint π₀ δ} = ⋃ ξ ∈ Finset.univ, part ξ := by ext; simp [part]
      rw [hunion, measure_biUnion_finset hdisj fun _ _ ↦
        (measurableSet_violation P π₀).inter (hprof_meas MeasurableSet.of_discrete)]; simp [hall]
    rcases hex_ξ with ⟨ξ₀, hA_ne⟩
    let B : Set (Fin 2 → Δ) := Set.pi Set.univ (fun _ : Fin 2 ↦ part ξ₀)
    have hB_pos : (Measure.pi fun _ : Fin 2 ↦ ℙ) B ≠ 0 := by
      rw [Measure.pi_pi, Fin.prod_univ_two]; exact mul_ne_zero hA_ne hA_ne
    have hB_sub : B ⊆ {ω : Fin 2 → Δ |
        subsampleMinimizer P hU ω (supportConstraintSet P hU ω) ≠ scenarioMinimizer P hU ω} := by
      intro ω hω; rw [Set.mem_ofPred_eq]
      have hω0 := hω 0 (Set.mem_univ 0); have hω1 := hω 1 (Set.mem_univ 1)
      have hcon01 (π : Fin d → ℝ) := hprof π (ω 0) (ω 1) (hω0.2.trans hω1.2.symm)
      have hsupp_empty : supportConstraintSet P hU ω = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        simp_rw [mem_supportConstraintSet_iff, isSupportConstraint_iff_pos, not_lt]
        rw [Fin.forall_fin_two]; exact
          ⟨hcon01 _ ▸ ((mem_subsampleFeasibleSet_iff P ω _ _).mp
            (subsampleMinimizer_mem P hU ω (Finset.univ.erase 0))).2 1 (by decide),
           (hcon01 _).symm ▸ ((mem_subsampleFeasibleSet_iff P ω _ _).mp
            (subsampleMinimizer_mem P hU ω (Finset.univ.erase 1))).2 0 (by decide)⟩
      rw [hsupp_empty, subsampleMinimizer_empty_eq]; intro heq
      change π₀ = subsampleMinimizer P hU ω Finset.univ at heq
      have hle := ((mem_subsampleFeasibleSet_iff P ω Finset.univ _).mp
        (subsampleMinimizer_mem P hU ω Finset.univ)).2 0 (Finset.mem_univ 0)
      rw [← heq] at hle; exact not_lt_of_ge hle hω0.1
    exact hB_pos (measure_mono_null hB_sub (ae_iff.mp ((isNonDegenerate_def P hU ℙ).mp hND 2)))
  · have hV_zero : ℙ {δ | 0 < P.constraint π₀ δ} = 0 := by
      rw [scenarioRisk_def, Measure.real, ENNReal.toReal_eq_zero_iff] at hrisk
      exact hrisk.resolve_right (measure_ne_top ℙ _)
    rw [isNonDegenerate_def]; intro m
    have hae_all : ∀ᵐ ω ∂Measure.pi (fun _ : Fin m ↦ ℙ), ∀ i, P.constraint π₀ (ω i) ≤ 0 := by
      rw [ae_all_iff]; intro i; rw [ae_iff]; simp only [not_le]
      exact ((measurePreserving_eval (fun _ : Fin m ↦ ℙ) i).measure_preimage
        (measurableSet_violation P π₀).nullMeasurableSet).trans hV_zero
    filter_upwards [hae_all] with ω hω
    have hmem_univ : subsampleMinimizer P hU ω ∅ ∈ subsampleFeasibleSet P ω Finset.univ := by
      rw [subsampleMinimizer_empty_eq, mem_subsampleFeasibleSet_iff]
      exact ⟨((mem_subsampleFeasibleSet_iff P Fin.elim0 ∅ π₀).mp
        (subsampleMinimizer_mem P hU Fin.elim0 ∅)).1, fun i _ ↦ hω i⟩
    exact ((subsampleMinimizer_eq_iff_mem_of_subset P hU ω
      (Finset.empty_subset (supportConstraintSet P hU ω))).mpr
        (subsampleFeasibleSet_anti P ω (Finset.subset_univ _) hmem_univ)).symm.trans
      ((subsampleMinimizer_eq_iff_mem_of_subset P hU ω (Finset.empty_subset _)).mpr hmem_univ)
/-- Non-degeneracy equivalence for any scenario program with time-independent OTR constraint. -/
theorem isNonDegenerate_otr_timeIndep_iff_risk_zero {M T n : ℕ} (S : ParallelNetwork M)
    (Θ : VotMenu T) (P : ScenarioConvexProgram (T * (M - 1) + 1) (TypedInputSequence T n))
    (hcon : P.constraint = (timeIndepScenarioProgram S Θ n).constraint)
    (hU : HasUniqueSubsampleMinimizers P) (ℙ : Measure (TypedInputSequence T n))
    [IsProbabilityMeasure ℙ] :
    IsNonDegenerate P hU ℙ ↔ scenarioRisk P ℙ (subsampleMinimizer P hU Fin.elim0 ∅) = 0 :=
  isNonDegenerate_iff_risk_zero_of_finite_profile P hU ℙ (measurable_otrConstraintProfile S)
    fun π _ _ h ↦ hcon ▸ constraint_timeIndepScenarioProgram_eq_of_otrConstraintProfile_eq S Θ π h
/-- Non-degeneracy equivalence for any scenario program with time-dependent OTR constraint. -/
theorem isNonDegenerate_otr_timeDep_iff_risk_zero {M q T n : ℕ} [NeZero q] (S : ParallelNetwork M)
    (Θ : VotMenu T) (P_time : TimePartition q)
    (P : ScenarioConvexProgram (q * T * (M - 1) + 1) (TypedInputSequence T n))
    (hcon : P.constraint = (timeDepScenarioProgram S Θ P_time n).constraint)
    (hU : HasUniqueSubsampleMinimizers P) (ℙ : Measure (TypedInputSequence T n))
    [IsProbabilityMeasure ℙ] :
    IsNonDegenerate P hU ℙ ↔ scenarioRisk P ℙ (subsampleMinimizer P hU Fin.elim0 ∅) = 0 :=
  isNonDegenerate_iff_risk_zero_of_finite_profile P hU ℙ
    (measurable_timeDepConstraintProfile S P_time) fun π _ _ h ↦
      hcon ▸ constraint_timeDepScenarioProgram_eq_of_timeDepConstraintProfile_eq S Θ P_time π h

/-! ### Section 3: Concrete OTR Counterexample to Naive Corollary 1 -/
private lemma mk_strictMono {x : ℝ} (hx : 0 < x) : StrictMono (![0, x] : Fin 2 → ℝ) :=
  fun a b ↦ by revert a b; rw [Fin.forall_fin_two]; simp [Fin.forall_fin_two, hx]
/-- Two-arc parallel network (`capacity = ![1, 2]`, `travelTime = ![1, 2]`). -/
def otrCounterNet : ParallelNetwork 2 :=
  ⟨![1, 2], ![1, 2], Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
    fun a b ↦ by revert a b; rw [Fin.forall_fin_two]; simp [Fin.forall_fin_two]⟩
/-- Two-type value-of-time menu (`vot = ![1, 2]`). -/
def otrCounterMenu : VotMenu 2 :=
  ⟨![1, 2], Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
    fun a b ↦ by revert a b; rw [Fin.forall_fin_two]; simp [Fin.forall_fin_two]⟩
/-- Three concrete 2-user typed arrival sequences for the OTR degeneracy counterexample. -/
noncomputable def otrCounterSeq : Fin 3 → TypedInputSequence 2 2
  | 0 => ⟨![0, 0], ![0, 1 / 2], mk_strictMono (by norm_num), fun _ ↦ rfl⟩
  | 1 => ⟨![1, 1], ![0, 1 / 2], mk_strictMono (by norm_num), fun _ ↦ rfl⟩
  | 2 => ⟨![0, 1], ![0, 2], mk_strictMono (by norm_num), fun _ ↦ rfl⟩
private def twoRowMat (z₀ z₁ : ℝ) (i a : Fin 2) : ℝ :=
  if a = 0 then (if i = 0 then z₀ else z₁) else 1 - (if i = 0 then z₀ else z₁)
private lemma otrCounter_row_cap (I : TypedInputSequence 2 2) {x : Fin 2 → Fin 2 → ℝ}
    (hx : ∀ i a, x i a ∈ Set.Icc 0 1) :
    (∀ a l : Fin 2, (∑ i, if I.arrivalTime l ∈
        Set.Icc (I.arrivalTime i) (I.arrivalTime i + otrCounterNet.travelTime a)
        then x i a else 0) ≤ otrCounterNet.capacity a) ↔
      (I.arrivalTime 1 ≤ 1 → x 0 0 + x 1 0 ≤ 1) := by
  have hτ0 : I.arrivalTime 0 = 0 := I.arrivalTime_zero (by decide)
  have hτ1 : 0 < I.arrivalTime 1 := hτ0 ▸ I.arrivalTime_strictMono (by decide : (0 : Fin 2) < 1)
  refine ⟨fun hcap hle ↦ ?_, fun hcap ↦ ?_⟩
  · have hw0 : I.arrivalTime 1 ∈ Set.Icc (I.arrivalTime 0) (I.arrivalTime 0 + 1) :=
      ⟨by linarith, by linarith⟩
    simpa only [Fin.sum_univ_two, otrCounterNet, Matrix.cons_val_zero, Nat.cast_one, hw0,
      show I.arrivalTime 1 ∈ Set.Icc (I.arrivalTime 1) (I.arrivalTime 1 + 1) from
        ⟨le_rfl, by linarith⟩, ↓reduceIte] using hcap 0 1
  · rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;>
      simp only [Fin.sum_univ_two, otrCounterNet, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.cast_one, Nat.cast_ofNat, hτ0, Set.mem_Icc]
    · refine ⟨?_, ?_⟩
      · have hnot : ¬ (I.arrivalTime 1 ≤ 0 ∧ 0 ≤ I.arrivalTime 1 + 1) := fun h ↦ by linarith
        simp only [hnot, ↓reduceIte]; split_ifs <;> linarith [(hx 0 0).1, (hx 0 0).2]
      · by_cases hle : I.arrivalTime 1 ≤ 1
        · have hc := hcap hle; split_ifs <;> linarith [(hx 0 0).1, (hx 1 0).1, (hx 1 0).2]
        · have hnot : ¬ (0 ≤ I.arrivalTime 1 ∧ I.arrivalTime 1 ≤ 0 + 1) := fun h ↦ by linarith
          simp only [hnot, ↓reduceIte]; split_ifs <;> linarith [(hx 1 0).1, (hx 1 0).2]
    · constructor <;> (split_ifs <;> linarith [(hx 0 1).1, (hx 0 1).2, (hx 1 1).1, (hx 1 1).2])
private lemma optFracCost_otrCounter_eq (I : TypedInputSequence 2 2) :
    optFracCost otrCounterNet (I.toInputSequence otrCounterMenu) =
      if I.arrivalTime 1 ≤ 1 then
        2 * otrCounterMenu.vot (I.typeIdx 0) + 2 * otrCounterMenu.vot (I.typeIdx 1) -
          max (otrCounterMenu.vot (I.typeIdx 0)) (otrCounterMenu.vot (I.typeIdx 1))
      else otrCounterMenu.vot (I.typeIdx 0) + otrCounterMenu.vot (I.typeIdx 1) := by
  let v₀ := otrCounterMenu.vot (I.typeIdx 0); let v₁ := otrCounterMenu.vot (I.typeIdx 1)
  have hv₀ : 0 < v₀ := otrCounterMenu.vot_pos _; have hv₁ : 0 < v₁ := otrCounterMenu.vot_pos _
  have hmat_cost (x : Fin 2 → Fin 2 → ℝ) (hs0 : x 0 0 + x 0 1 = 1) (hs1 : x 1 0 + x 1 1 = 1) :
      matrixCost otrCounterNet (I.toInputSequence otrCounterMenu) x =
        2 * v₀ + 2 * v₁ - v₀ * x 0 0 - v₁ * x 1 0 := by
    rw [matrixCost_def]
    simp only [Fin.sum_univ_two, TypedInputSequence.toInputSequence_valueOfTime, otrCounterNet,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      show x 0 1 = 1 - x 0 0 by linarith, show x 1 1 = 1 - x 1 0 by linarith]; ring
  have ht0 (a b : ℝ) : twoRowMat a b 0 0 = a ∧ twoRowMat a b 1 0 = b := by simp [twoRowMat]
  let z₀ : ℝ := if I.arrivalTime 1 ≤ 1 then (if v₁ ≤ v₀ then 1 else 0) else 1
  let z₁ : ℝ := if I.arrivalTime 1 ≤ 1 then (if v₁ ≤ v₀ then 0 else 1) else 1
  have hb (i a : Fin 2) : twoRowMat z₀ z₁ i a ∈ Set.Icc 0 1 := by
    dsimp [twoRowMat, z₀, z₁]; split_ifs <;> constructor <;> norm_num
  have hx : IsFeasibleFractional otrCounterNet (I.toInputSequence otrCounterMenu)
      (twoRowMat z₀ z₁) := by
    rw [isFeasibleFractional_iff]; refine ⟨Fin.forall_fin_two.mpr
      (by simp [Fin.sum_univ_two, twoRowMat]), fun i a ↦ (hb i a).1, ?_⟩
    simpa only [TypedInputSequence.toInputSequence_arrivalTime] using
      (otrCounter_row_cap I hb).mpr fun hle ↦ by
        rw [(ht0 z₀ z₁).1, (ht0 z₀ z₁).2]; dsimp [z₀, z₁]; simp [hle]; split_ifs <;> norm_num
  refine le_antisymm ((optFracCost_le_matrixCost hx).trans_eq ?_)
    ((le_optFracCost_iff ((isFractionalFeasible_iff _ _).mpr ⟨_, hx⟩)).mpr fun x hx' ↦ ?_)
  · rw [hmat_cost _ (by simp [twoRowMat]) (by simp [twoRowMat]), (ht0 z₀ z₁).1, (ht0 z₀ z₁).2]
    dsimp only [z₀, z₁]; split_ifs with hle hge
    · dsimp only [v₀, v₁] at hge ⊢; rw [max_eq_left hge]; ring
    · dsimp only [v₀, v₁] at hge ⊢; rw [max_eq_right (not_le.mp hge).le]; ring
    · dsimp only [v₀, v₁]; ring
  · rw [isFeasibleFractional_iff] at hx'; rcases hx' with ⟨hsum, hnn, hcap⟩
    have hs0 : x 0 0 + x 0 1 = 1 := by simpa [Fin.sum_univ_two] using hsum 0
    have hs1 : x 1 0 + x 1 1 = 1 := by simpa [Fin.sum_univ_two] using hsum 1
    rw [hmat_cost x hs0 hs1]; split_ifs with hle
    · have hb' (i a : Fin 2) : x i a ∈ Set.Icc 0 1 := ⟨hnn i a, by
        have hi := hsum i; simp [Fin.sum_univ_two] at hi
        revert a; rw [Fin.forall_fin_two]; constructor <;> linarith [hnn i 0, hnn i 1]⟩
      have hc := (otrCounter_row_cap I hb').mp
        (by simpa only [TypedInputSequence.toInputSequence_arrivalTime] using hcap) hle
      by_cases hge : v₁ ≤ v₀
      · rw [max_eq_left hge]; nlinarith [hnn 0 0, hnn 1 0]
      · rw [max_eq_right (not_le.mp hge).le]; nlinarith [hnn 0 0, hnn 1 0]
    · nlinarith [hnn 0 1, hnn 1 1]
private def pCoord (p₀ p₁ : ℝ) (t : Fin 2) : ℝ := if t = 0 then p₀ else p₁
private noncomputable def piece7 : Fin 7 → ℝ → ℝ → ℝ
  | 0 => fun _ _ ↦ 1
  | 1 => fun p₀ _ ↦ (4 - 2 * p₀) / 3
  | 2 => fun p₀ _ ↦ 2 - p₀
  | 3 => fun _ p₁ ↦ (4 - 2 * p₁) / 3
  | 4 => fun _ p₁ ↦ 2 - p₁
  | 5 => fun p₀ p₁ ↦ (6 - p₀ - 2 * p₁) / 4
  | 6 => fun p₀ p₁ ↦ (6 - p₀ - 2 * p₁) / 3
private noncomputable def crPieceIdx (I : TypedInputSequence 2 2) : Fin 7 :=
  if I.typeIdx 0 = 0 ∧ I.typeIdx 1 = 0 then (if I.arrivalTime 1 ≤ 1 then 1 else 2)
  else if I.typeIdx 0 = 1 ∧ I.typeIdx 1 = 1 then (if I.arrivalTime 1 ≤ 1 then 3 else 4)
  else if I.arrivalTime 1 ≤ 1 then 5 else 6
private lemma isTimeIndepInstanceFeasible_otrCounter_iff {I : TypedInputSequence 2 2}
    {p : TimeIndepPolicy 2 2} (hp : IsSimplexPolicy p) {α : ℝ} :
    IsTimeIndepInstanceFeasible otrCounterNet otrCounterMenu I p α ↔
      piece7 (crPieceIdx I) (p 0 0) (p 1 0) ≤ α ∧
        (I.arrivalTime 1 ≤ 1 → pCoord (p 0 0) (p 1 0) (I.typeIdx 0) +
          pCoord (p 0 0) (p 1 0) (I.typeIdx 1) ≤ 1) := by
  have hp_iff := isSimplexPolicy_iff.mp hp
  have hs0 : p 0 0 + p 0 1 = 1 := by simpa [Fin.sum_univ_two] using hp_iff.2 0
  have hs1 : p 1 0 + p 1 1 = 1 := by simpa [Fin.sum_univ_two] using hp_iff.2 1
  have hpc (t : Fin 2) : p t 0 = pCoord (p 0 0) (p 1 0) t := by
    revert t; rw [Fin.forall_fin_two]; simp [pCoord]
  rw [isTimeIndepInstanceFeasible_iff]; refine and_congr ?_ ?_
  · rw [timeIndepCost_def, optFracCost_otrCounter_eq]; simp only [crPieceIdx, Fin.sum_univ_two]
    generalize I.typeIdx 0 = t₀; generalize I.typeIdx 1 = t₁
    revert t₀ t₁; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;>
      constructor <;> (by_cases hle : I.arrivalTime 1 ≤ 1 <;> constructor <;> intro h <;>
        (norm_num [piece7, hle, otrCounterMenu, otrCounterNet] at h ⊢; linarith))
  · have hcap := otrCounter_row_cap (x := fun i a ↦ p (I.typeIdx i) a) I
      fun _ _ ↦ ⟨hp_iff.1 _ _, hp.le_one _ _⟩
    rwa [hpc (I.typeIdx 0), hpc (I.typeIdx 1)] at hcap
/-- Strict uniqueness of `(p^* = 1 / 2, α^* = 3 / 2)` for the unperturbed OTR LP on surjective
samples `ω : Fin m → Fin 3`. -/
theorem unique_opt_otrCounter_of_surjective {m : ℕ} {ω : Fin m → Fin 3}
    (hsurj : Function.Surjective ω) :
    IsTimeIndepLPFeasible otrCounterNet otrCounterMenu (otrCounterSeq ∘ ω)
      (fun _ _ ↦ (1 / 2 : ℝ)) (3 / 2) ∧
    timeIndepOptAlpha otrCounterNet otrCounterMenu (otrCounterSeq ∘ ω) = 3 / 2 ∧
    ∀ (p : TimeIndepPolicy 2 2) (α : ℝ),
      IsTimeIndepLPFeasible otrCounterNet otrCounterMenu (otrCounterSeq ∘ ω) p α →
      3 / 2 ≤ α ∧ (α ≤ 3 / 2 → p = (fun _ _ ↦ (1 / 2 : ℝ)) ∧ α = 3 / 2) := by
  have hsimp_half : IsSimplexPolicy (fun _ _ ↦ (1 / 2 : ℝ) : TimeIndepPolicy 2 2) :=
    isSimplexPolicy_iff.mpr ⟨fun _ _ ↦ by norm_num, fun _ ↦ by norm_num [Fin.sum_univ_two]⟩
  have hfeas : IsTimeIndepLPFeasible otrCounterNet otrCounterMenu (otrCounterSeq ∘ ω)
      (fun _ _ ↦ (1 / 2 : ℝ)) (3 / 2) := isTimeIndepLPFeasible_iff.mpr ⟨hsimp_half, fun k ↦ by
    dsimp only [Function.comp_apply]; rw [isTimeIndepInstanceFeasible_otrCounter_iff hsimp_half]
    generalize ω k = j; fin_cases j <;> simp [otrCounterSeq, crPieceIdx, piece7, pCoord] <;>
      norm_num⟩
  have huniq (p : TimeIndepPolicy 2 2) (α : ℝ)
      (hLP : IsTimeIndepLPFeasible otrCounterNet otrCounterMenu (otrCounterSeq ∘ ω) p α) :
      3 / 2 ≤ α ∧ (α ≤ 3 / 2 → p = (fun _ _ ↦ (1 / 2 : ℝ)) ∧ α = 3 / 2) := by
    rw [isTimeIndepLPFeasible_iff] at hLP; rcases hLP with ⟨hp, hk⟩
    obtain ⟨k₀, hk₀⟩ := hsurj 0; obtain ⟨k₁, hk₁⟩ := hsurj 1; obtain ⟨k₂, hk₂⟩ := hsurj 2
    have f₀ := (isTimeIndepInstanceFeasible_otrCounter_iff hp).mp (by simpa [hk₀] using hk k₀)
    have f₁ := (isTimeIndepInstanceFeasible_otrCounter_iff hp).mp (by simpa [hk₁] using hk k₁)
    have f₂ := (isTimeIndepInstanceFeasible_otrCounter_iff hp).mp (by simpa [hk₂] using hk k₂)
    norm_num [otrCounterSeq, crPieceIdx, piece7, pCoord] at f₀ f₁ f₂
    refine ⟨by linarith [f₀.2, f₁.2, f₂], fun hle ↦ ⟨?_, by linarith [f₀.2, f₁.2, f₂]⟩⟩
    have hs := isSimplexPolicy_iff.mp hp
    have hs0 : p 0 0 + p 0 1 = 1 := by simpa [Fin.sum_univ_two] using hs.2 0
    have hs1 : p 1 0 + p 1 1 = 1 := by simpa [Fin.sum_univ_two] using hs.2 1
    ext t a; revert t a; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;>
      constructor <;> linarith [f₀.2, f₁.2, f₂]
  exact ⟨hfeas, (timeIndepOptAlpha_def _ _ _) ▸
    IsLeast.csInf_eq ⟨⟨_, hfeas⟩, fun α ⟨p, hp⟩ ↦ (huniq p α hp).1⟩, huniq⟩
private lemma compactDomain_subset_tiDomain :
    (timeIndepCompactScenarioProgram otrCounterNet otrCounterMenu 2 2).domain ⊆
      (timeIndepScenarioProgram otrCounterNet otrCounterMenu 2).domain := fun π hπ ↦ by
  have h1 := (mem_sampleFeasibleSet_timeIndepCompactScenarioProgram_iff otrCounterNet
    otrCounterMenu 2 Fin.elim0 π).mp ((mem_subsampleFeasibleSet_iff _ _ _ _).mpr
      ⟨hπ, fun i _ ↦ Fin.elim0 i⟩)
  exact ((mem_subsampleFeasibleSet_iff _ _ _ _).mp
    ((mem_sampleFeasibleSet_timeIndepScenarioProgram_iff _ _ _ _).mpr ⟨h1.1, h1.2.1⟩)).1
/-- Linearly tie-broken compact-domain OTR scenario convex program in dimension `d = 3`. -/
noncomputable def otrCounterTieProgram : ScenarioConvexProgram 3 (TypedInputSequence 2 2) :=
  let P_c := timeIndepCompactScenarioProgram otrCounterNet otrCounterMenu 2 2
  let P_u := timeIndepScenarioProgram otrCounterNet otrCounterMenu 2
  ⟨P_c.domain, P_c.domain_closed, P_c.domain_convex, ![-1 / 100, -1 / 300, 1], P_u.constraint,
    P_u.constraint_continuous,
    fun I ↦ (P_u.constraint_convex I).subset compactDomain_subset_tiDomain P_c.domain_convex,
    P_u.constraint_measurable⟩
private lemma extractTimeIndepPolicy_dim3 (π : Fin 3 → ℝ) (t a : Fin 2) :
    extractTimeIndepPolicy (T := 2) (M := 2) π t a =
      if a = 0 then pCoord (π 0) (π 1) t else 1 - pCoord (π 0) (π 1) t := by
  have h0 : (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1))).castSucc = (0 : Fin 3) := by decide
  have h1 : (finProdFinEquiv ((1 : Fin 2), (0 : Fin 1))).castSucc = (1 : Fin 3) := by decide
  revert t a; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
    simp [extractTimeIndepPolicy_def, liftReducedSimplex_apply, extractReduced_apply, pCoord,
      h0, h1]
private lemma isSimplexPolicy_extract_dim3_iff (π : Fin 3 → ℝ) :
    IsSimplexPolicy (extractTimeIndepPolicy (T := 2) (M := 2) π) ↔
      π 0 ∈ Set.Icc 0 1 ∧ π 1 ∈ Set.Icc 0 1 := by
  rw [isSimplexPolicy_iff]
  refine ⟨fun ⟨hnn, _⟩ ↦ ⟨⟨by simpa [extractTimeIndepPolicy_dim3, pCoord] using hnn 0 0,
    by simpa [extractTimeIndepPolicy_dim3, pCoord] using hnn 0 1⟩,
    ⟨by simpa [extractTimeIndepPolicy_dim3, pCoord] using hnn 1 0,
      by simpa [extractTimeIndepPolicy_dim3, pCoord] using hnn 1 1⟩⟩,
    fun ⟨h0, h1⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;>
      simp [extractTimeIndepPolicy_dim3, pCoord, h0.1, h0.2, h1.1, h1.2]
  · rw [Fin.forall_fin_two]; simp [Fin.sum_univ_two, extractTimeIndepPolicy_dim3, pCoord]
private lemma mem_domain_otrCounterTieProgram_iff (π : Fin 3 → ℝ) :
    π ∈ otrCounterTieProgram.domain ↔
      π 0 ∈ Set.Icc 0 1 ∧ π 1 ∈ Set.Icc 0 1 ∧ π 2 ∈ Set.Icc 1 2 := by
  have hmem : π ∈ otrCounterTieProgram.domain ↔ π ∈ sampleFeasibleSet
      (timeIndepCompactScenarioProgram otrCounterNet otrCounterMenu 2 2) Fin.elim0 :=
    ⟨fun h ↦ (mem_subsampleFeasibleSet_iff _ _ _ _).mpr ⟨h, fun i _ ↦ Fin.elim0 i⟩,
      fun h ↦ ((mem_subsampleFeasibleSet_iff _ _ _ _).mp h).1⟩
  rw [hmem, mem_sampleFeasibleSet_timeIndepCompactScenarioProgram_iff, isTimeIndepLPFeasible_iff,
    isSimplexPolicy_extract_dim3_iff, extractAlpha_def]
  exact ⟨fun ⟨⟨h, _⟩, hα⟩ ↦ ⟨h.1, h.2, hα⟩, fun ⟨h0, h1, hα⟩ ↦ ⟨⟨⟨h0, h1⟩, fun k ↦ k.elim0⟩, hα⟩⟩
private def p2DFeas {m : ℕ} (ω : Fin m → TypedInputSequence 2 2) (S : Finset (Fin m))
    (p₀ p₁ : ℝ) : Prop := p₀ ∈ Set.Icc 0 1 ∧ p₁ ∈ Set.Icc 0 1 ∧ ∀ i ∈ S,
  (ω i).arrivalTime 1 ≤ 1 → pCoord p₀ p₁ ((ω i).typeIdx 0) + pCoord p₀ p₁ ((ω i).typeIdx 1) ≤ 1
private noncomputable def activePieces {m : ℕ} (ω : Fin m → TypedInputSequence 2 2)
    (S : Finset (Fin m)) : Finset (Fin 7) := insert 0 (S.image fun i ↦ crPieceIdx (ω i))
private noncomputable def alphaMin {m : ℕ} (ω : Fin m → TypedInputSequence 2 2)
    (S : Finset (Fin m)) (p₀ p₁ : ℝ) : ℝ :=
  (activePieces ω S).sup' (insert_nonempty _ _) fun r ↦ piece7 r p₀ p₁
private lemma le_alphaMin_of_mem {m : ℕ} (ω : Fin m → TypedInputSequence 2 2) (S : Finset (Fin m))
    {r : Fin 7} (hr : r ∈ activePieces ω S) (p₀ p₁ : ℝ) : piece7 r p₀ p₁ ≤ alphaMin ω S p₀ p₁ :=
  le_sup' (f := fun r' ↦ piece7 r' p₀ p₁) hr
private lemma alphaMin_bounds {m : ℕ} (ω : Fin m → TypedInputSequence 2 2) (S : Finset (Fin m))
    {p₀ p₁ : ℝ} (h0 : p₀ ∈ Set.Icc 0 1) (h1 : p₁ ∈ Set.Icc 0 1) :
    alphaMin ω S p₀ p₁ ∈ Set.Icc 1 2 :=
  ⟨(by simp [piece7] : (1 : ℝ) ≤ piece7 0 p₀ p₁).trans
    (le_alphaMin_of_mem ω S (mem_insert_self _ _) p₀ p₁), sup'_le _ _ fun r _ ↦ by
      fin_cases r <;> dsimp [piece7] <;> linarith [h0.1, h0.2, h1.1, h1.2]⟩
private lemma alphaMin_anti {m : ℕ} (ω : Fin m → TypedInputSequence 2 2) (S : Finset (Fin m))
    {p₀ p₁ q₀ q₁ : ℝ} (h0 : p₀ ≤ q₀) (h1 : p₁ ≤ q₁) : alphaMin ω S q₀ q₁ ≤ alphaMin ω S p₀ p₁ :=
  sup'_le _ _ fun r hr ↦ (by fin_cases r <;> dsimp [piece7] <;> linarith :
    piece7 r q₀ q₁ ≤ piece7 r p₀ p₁).trans (le_alphaMin_of_mem ω S hr p₀ p₁)
private lemma mem_subsampleFeasibleSet_otrCounterTieProgram_iff {m : ℕ}
    (ω : Fin m → TypedInputSequence 2 2) (S : Finset (Fin m)) (π : Fin 3 → ℝ) :
    π ∈ subsampleFeasibleSet otrCounterTieProgram ω S ↔
      p2DFeas ω S (π 0) (π 1) ∧ π 2 ≤ 2 ∧ alphaMin ω S (π 0) (π 1) ≤ π 2 := by
  rw [mem_subsampleFeasibleSet_iff, mem_domain_otrCounterTieProgram_iff]
  have hcon (i : Fin m) (hdom : π 0 ∈ Set.Icc 0 1 ∧ π 1 ∈ Set.Icc 0 1) :
      otrCounterTieProgram.constraint π (ω i) ≤ 0 ↔ piece7 (crPieceIdx (ω i)) (π 0) (π 1) ≤ π 2 ∧
        ((ω i).arrivalTime 1 ≤ 1 → pCoord (π 0) (π 1) ((ω i).typeIdx 0) +
          pCoord (π 0) (π 1) ((ω i).typeIdx 1) ≤ 1) := by
    change (timeIndepScenarioProgram otrCounterNet otrCounterMenu 2).constraint π (ω i) ≤ 0 ↔ _
    rw [constraint_timeIndepScenarioProgram_le_zero_iff,
      isTimeIndepInstanceFeasible_otrCounter_iff ((isSimplexPolicy_extract_dim3_iff π).mpr hdom),
      extractAlpha_def]; simp [extractTimeIndepPolicy_dim3, pCoord]
  refine ⟨fun ⟨⟨h0, h1, h2⟩, hall⟩ ↦ ⟨⟨h0, h1, fun i hi ↦ ((hcon i ⟨h0, h1⟩).mp (hall i hi)).2⟩,
    h2.2, sup'_le _ _ fun r hr ↦ ?_⟩,
    fun ⟨⟨h0, h1, hcap⟩, h2_hi, hα⟩ ↦ ⟨⟨h0, h1, ⟨?_, h2_hi⟩⟩, fun i hi ↦ ?_⟩⟩
  · rcases mem_insert.mp hr with rfl | hr'
    · dsimp [piece7]; exact h2.1
    · rcases mem_image.mp hr' with ⟨i, hi, rfl⟩; exact ((hcon i ⟨h0, h1⟩).mp (hall i hi)).1
  · exact ((by simp [piece7] : (1 : ℝ) ≤ piece7 0 (π 0) (π 1)).trans
      (le_alphaMin_of_mem ω S (mem_insert_self 0 _) _ _)).trans hα
  · exact (hcon i ⟨h0, h1⟩).mpr ⟨(le_alphaMin_of_mem ω S
      (mem_insert_of_mem (mem_image_of_mem _ hi)) _ _).trans hα, hcap i hi⟩
private lemma dotProduct_otrCounterTieProgram (π : Fin 3 → ℝ) :
    dotProduct otrCounterTieProgram.cost π = -1 / 100 * π 0 - 1 / 300 * π 1 + π 2 := by
  simp [otrCounterTieProgram, dotProduct, Fin.sum_univ_three]; ring
private lemma not_p2DFeas_of_improve {m : ℕ} {ω : Fin m → TypedInputSequence 2 2}
    {S : Finset (Fin m)} {z : Fin 3 → ℝ} (hz : z ∈ subsampleFeasibleSet otrCounterTieProgram ω S)
    (hzmin : ∀ w ∈ subsampleFeasibleSet otrCounterTieProgram ω S,
      dotProduct otrCounterTieProgram.cost z ≤ dotProduct otrCounterTieProgram.cost w)
    {q₀ q₁ : ℝ} (h0 : z 0 ≤ q₀) (h1 : z 1 ≤ q₁) (hstrict : z 0 < q₀ ∨ z 1 < q₁) :
    ¬ p2DFeas ω S q₀ q₁ := fun hq ↦ by
  have hzF := (mem_subsampleFeasibleSet_otrCounterTieProgram_iff ω S z).mp hz
  let w : Fin 3 → ℝ := ![q₀, q₁, alphaMin ω S q₀ q₁]
  have hle := hzmin w ((mem_subsampleFeasibleSet_otrCounterTieProgram_iff ω S w).mpr
    ⟨hq, (alphaMin_bounds ω S hq.1 hq.2.1).2, le_rfl⟩)
  rw [dotProduct_otrCounterTieProgram, dotProduct_otrCounterTieProgram] at hle
  have hanti := (alphaMin_anti ω S h0 h1).trans hzF.2.2
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hle; rcases hstrict with hs | hs <;> linarith
private lemma diag_eq_one_of_lt {m : ℕ} {ω : Fin m → TypedInputSequence 2 2} {S : Finset (Fin m)}
    {x y : Fin 3 → ℝ} (hx : x ∈ subsampleFeasibleSet otrCounterTieProgram ω S)
    (hy : y ∈ subsampleFeasibleSet otrCounterTieProgram ω S)
    (hxmin : ∀ z ∈ subsampleFeasibleSet otrCounterTieProgram ω S,
      dotProduct otrCounterTieProgram.cost x ≤ dotProduct otrCounterTieProgram.cost z)
    (hymin : ∀ z ∈ subsampleFeasibleSet otrCounterTieProgram ω S,
      dotProduct otrCounterTieProgram.cost y ≤ dotProduct otrCounterTieProgram.cost z)
    (hlt0 : x 0 < y 0) : x 0 + x 1 = 1 ∧ y 0 + y 1 = 1 := by
  have hxF := (mem_subsampleFeasibleSet_otrCounterTieProgram_iff ω S x).mp hx
  have hyF := (mem_subsampleFeasibleSet_otrCounterTieProgram_iff ω S y).mp hy
  have hpC_mono {a₀ a₁ b₀ b₁ : ℝ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (t : Fin 2) :
      pCoord a₀ a₁ t ≤ pCoord b₀ b₁ t := by dsimp [pCoord]; split_ifs <;> assumption
  have hlt1 : y 1 < x 1 := by
    by_contra hge; push Not at hge
    exact not_p2DFeas_of_improve hx hxmin hlt0.le le_rfl (Or.inl hlt0) ⟨hyF.1.1, hxF.1.2.1,
      fun i hi hτ ↦ (add_le_add (hpC_mono le_rfl hge _) (hpC_mono le_rfl hge _)).trans
        (hyF.1.2.2 i hi hτ)⟩
  have hex_diag : ∃ i ∈ S, (ω i).arrivalTime 1 ≤ 1 ∧ (ω i).typeIdx 0 ≠ (ω i).typeIdx 1 := by
    by_contra hall; push Not at hall
    refine not_p2DFeas_of_improve hx hxmin hlt0.le le_rfl (Or.inl hlt0)
      ⟨hyF.1.1, hxF.1.2.1, fun i hi hτ ↦ ?_⟩
    have hxi := hxF.1.2.2 i hi hτ; have hyi := hyF.1.2.2 i hi hτ; rw [hall i hi hτ] at hxi hyi ⊢
    revert hxi hyi; generalize (ω i).typeIdx 1 = t₁; revert t₁
    rw [Fin.forall_fin_two]; exact ⟨fun _ hy ↦ hy, fun hx _ ↦ hx⟩
  rcases hex_diag with ⟨i_d, hi_d, hτ_d, hne_d⟩
  have hsum_le {z : Fin 3 → ℝ} (hz : p2DFeas ω S (z 0) (z 1)) : z 0 + z 1 ≤ 1 := by
    have hzi := hz.2.2 i_d hi_d hτ_d
    revert hne_d hzi; generalize (ω i_d).typeIdx 0 = t₀; generalize (ω i_d).typeIdx 1 = t₁
    revert t₀ t₁; rw [Fin.forall_fin_two]
    exact ⟨Fin.forall_fin_two.mpr ⟨fun h _ ↦ absurd rfl h, fun _ h ↦ by simpa [pCoord] using h⟩,
      Fin.forall_fin_two.mpr ⟨fun _ h ↦ by simpa [pCoord, add_comm] using h,
        fun h _ ↦ absurd rfl h⟩⟩
  have hcap_pair {a₀ a₁ : ℝ} (ha0 : a₀ ≤ y 0) (ha1 : a₁ ≤ x 1) (has : a₀ + a₁ ≤ 1) :
      ∀ i ∈ S, (ω i).arrivalTime 1 ≤ 1 →
        pCoord a₀ a₁ ((ω i).typeIdx 0) + pCoord a₀ a₁ ((ω i).typeIdx 1) ≤ 1 := by
    intro i hi hτ; have hxi := hxF.1.2.2 i hi hτ; have hyi := hyF.1.2.2 i hi hτ
    revert hxi hyi; generalize (ω i).typeIdx 0 = t₀; generalize (ω i).typeIdx 1 = t₁
    revert t₀ t₁; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;>
      constructor <;> (norm_num [pCoord]; intros; linarith)
  refine ⟨le_antisymm (hsum_le hxF.1) ?_, le_antisymm (hsum_le hyF.1) ?_⟩
  · by_contra hlt_s; push Not at hlt_s
    have hlt_p : x 0 < min (y 0) (1 - x 1) := lt_min hlt0 (by linarith)
    exact not_p2DFeas_of_improve hx hxmin hlt_p.le le_rfl (Or.inl hlt_p)
      ⟨⟨by linarith [hxF.1.1.1], (min_le_left _ _).trans hyF.1.1.2⟩, hxF.1.2.1,
        hcap_pair (min_le_left _ _) le_rfl (by linarith [min_le_right (y 0) (1 - x 1)])⟩
  · by_contra hlt_s; push Not at hlt_s
    have hlt_p : y 1 < min (x 1) (1 - y 0) := lt_min hlt1 (by linarith)
    exact not_p2DFeas_of_improve hy hymin le_rfl hlt_p.le (Or.inr hlt_p)
      ⟨hyF.1.1, ⟨by linarith [hyF.1.2.1.1], (min_le_left _ _).trans hxF.1.2.1.2⟩,
        hcap_pair le_rfl (min_le_left _ _) (by linarith [min_le_right (x 1) (1 - y 0)])⟩
/-- Every finite subsample problem of `otrCounterTieProgram` admits a unique optimal solution. -/
theorem hasUniqueSubsampleMinimizers_otrCounterTieProgram :
    HasUniqueSubsampleMinimizers otrCounterTieProgram := by
  rw [hasUniqueSubsampleMinimizers_def]; intro m ω S
  have hcomp : IsCompact (subsampleFeasibleSet otrCounterTieProgram ω S) :=
    (isCompact_domain_timeIndepCompactScenarioProgram otrCounterNet otrCounterMenu 2 2)
      |>.of_isClosed_subset (isClosed_subsampleFeasibleSet otrCounterTieProgram ω S)
      fun _ h ↦ ((mem_subsampleFeasibleSet_iff _ _ _ _).mp h).1
  have hne : (subsampleFeasibleSet otrCounterTieProgram ω S).Nonempty :=
    ⟨![0, 0, 2], (mem_subsampleFeasibleSet_otrCounterTieProgram_iff ω S _).mpr
      ⟨⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, fun _ _ _ ↦ by simp [pCoord]⟩, le_rfl,
        (alphaMin_bounds ω S ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩).2⟩⟩
  obtain ⟨x, hx, hxmin_on⟩ := hcomp.exists_isMinOn hne
    (f := fun z ↦ dotProduct otrCounterTieProgram.cost z) (Continuous.continuousOn (by fun_prop))
  have hxmin (z) (hz : z ∈ subsampleFeasibleSet otrCounterTieProgram ω S) :=
    isMinOn_iff.mp hxmin_on z hz
  refine ⟨x, (isUniqueSubsampleMinimizer_iff otrCounterTieProgram ω S x).mpr ⟨hx, hxmin, ?_⟩⟩
  intro y hy hyle; have hyeq := le_antisymm hyle (hxmin y hy)
  have hymin (z) (hz : z ∈ subsampleFeasibleSet otrCounterTieProgram ω S) := hyeq ▸ hxmin z hz
  let mid : Fin 3 → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hmid : mid ∈ subsampleFeasibleSet otrCounterTieProgram ω S :=
    convex_subsampleFeasibleSet otrCounterTieProgram ω S hx hy (by norm_num) (by norm_num)
      (by norm_num)
  have hxF := (mem_subsampleFeasibleSet_otrCounterTieProgram_iff ω S x).mp hx
  have hyF := (mem_subsampleFeasibleSet_otrCounterTieProgram_iff ω S y).mp hy
  have hmF := (mem_subsampleFeasibleSet_otrCounterTieProgram_iff ω S mid).mp hmid
  have hm_tight : mid 2 = alphaMin ω S (mid 0) (mid 1) := by
    refine le_antisymm ?_ hmF.2.2
    let w : Fin 3 → ℝ := ![mid 0, mid 1, alphaMin ω S (mid 0) (mid 1)]
    have hle := hxmin w ((mem_subsampleFeasibleSet_otrCounterTieProgram_iff ω S w).mpr
      ⟨hmF.1, (alphaMin_bounds ω S hmF.1.1 hmF.1.2.1).2, le_rfl⟩)
    rw [dotProduct_otrCounterTieProgram, dotProduct_otrCounterTieProgram] at hle
    have hcx := dotProduct_otrCounterTieProgram x; have hcy := dotProduct_otrCounterTieProgram y
    simp only [mid, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hle ⊢
    linarith
  obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty _ _)
    (fun r' ↦ piece7 r' (mid 0) (mid 1))
  have hr_mid : piece7 r (mid 0) (mid 1) = (piece7 r (x 0) (x 1) + piece7 r (y 0) (y 1)) / 2 := by
    simp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases r <;> dsimp [piece7] <;> ring
  have hrx := (le_alphaMin_of_mem ω S hr_mem _ _).trans hxF.2.2
  have hry := (le_alphaMin_of_mem ω S hr_mem _ _).trans hyF.2.2
  have hm2_eq : mid 2 = (x 2 + y 2) / 2 := by simp [mid]; ring
  dsimp [alphaMin, activePieces] at hm_tight
  have hx2_eq : x 2 = piece7 r (x 0) (x 1) := by linarith
  have hy2_eq : y 2 = piece7 r (y 0) (y 1) := by linarith
  rw [dotProduct_otrCounterTieProgram, dotProduct_otrCounterTieProgram, hx2_eq, hy2_eq] at hyeq
  rcases lt_trichotomy (x 0) (y 0) with hlt0 | heq0 | hgt0
  · rcases diag_eq_one_of_lt hx hy hxmin hymin hlt0 with ⟨hxs, hys⟩
    exfalso; fin_cases r <;> dsimp [piece7] at hyeq <;> linarith
  · by_cases heq1 : x 1 = y 1
    · ext k; fin_cases k <;> simp [heq0, heq1, hx2_eq, hy2_eq]
    · rcases lt_or_gt_of_ne heq1 with h1 | h1 <;>
        (exfalso; fin_cases r <;> dsimp [piece7] at hyeq <;> linarith)
  · rcases diag_eq_one_of_lt hy hx hymin hxmin hgt0 with ⟨hys, hxs⟩
    exfalso; fin_cases r <;> dsimp [piece7] at hyeq <;> linarith
/-- Uniform probability measure `(1 / 3) • (δ_0 + δ_1 + δ_2)` on `otrCounterSeq`. -/
noncomputable def otrCounterMeasure : Measure (TypedInputSequence 2 2) :=
  (1 / 3 : ENNReal) • (Measure.dirac (otrCounterSeq 0) + Measure.dirac (otrCounterSeq 1) +
    Measure.dirac (otrCounterSeq 2))
/-- `otrCounterMeasure` is a probability measure on `TypedInputSequence 2 2`. -/
instance instIsProbabilityMeasureOtrCounterMeasure : IsProbabilityMeasure otrCounterMeasure := ⟨by
  simp only [otrCounterMeasure, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_div]
  rw [show (1 : ENNReal) + 1 + 1 = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
private lemma otrCounterSeq_injective : Function.Injective otrCounterSeq := by
  intro j₁ j₂ h; have ht := congr_arg TypedInputSequence.typeIdx h
  fin_cases j₁ <;> fin_cases j₂ <;> first | rfl |
    (exfalso; have h0 := congr_fun ht 0; have h1 := congr_fun ht 1; simp [otrCounterSeq] at h0 h1)
private lemma measurableSet_singleton_typed (I₀ : TypedInputSequence 2 2) :
    MeasurableSet ({I₀} : Set (TypedInputSequence 2 2)) := by
  have heq : ({I₀} : Set (TypedInputSequence 2 2)) =
      (fun I : TypedInputSequence 2 2 ↦ (I.typeIdx, I.arrivalTime)) ⁻¹'
        {(I₀.typeIdx, I₀.arrivalTime)} := by
    ext I; simp only [Set.mem_singleton_iff, Set.mem_preimage, Prod.mk.injEq]
    exact ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨ht, ha⟩ ↦ by cases I; cases I₀; simp_all⟩
  exact heq ▸ (measurable_typeIdx.prodMk measurable_arrivalTime) (measurableSet_singleton _)
private lemma otrCounterMeasure_singleton (j : Fin 3) :
    otrCounterMeasure {otrCounterSeq j} = 1 / 3 := by
  simp only [otrCounterMeasure, smul_apply, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton_typed _), smul_eq_mul]
  fin_cases j <;> simp [Set.indicator, otrCounterSeq_injective.eq_iff]
private lemma optVec_mem_subsampleFeasibleSet {m : ℕ} (ω : Fin m → TypedInputSequence 2 2)
    (S : Finset (Fin m)) :
    (![1 / 2, 1 / 2, 3 / 2] : Fin 3 → ℝ) ∈ subsampleFeasibleSet otrCounterTieProgram ω S := by
  rw [mem_subsampleFeasibleSet_otrCounterTieProgram_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun _ _ _ ↦ by simp [pCoord]; norm_num⟩, by norm_num,
    Finset.sup'_le _ _ fun r _ ↦ by fin_cases r <;> dsimp [piece7] <;> norm_num⟩
private lemma subsampleMinimizer_otrCounterTieProgram_of_surj {m : ℕ} {ω₀ : Fin m → Fin 3}
    {S : Finset (Fin m)} (hsurj : ∀ j : Fin 3, ∃ i ∈ S, ω₀ i = j) :
    subsampleMinimizer otrCounterTieProgram hasUniqueSubsampleMinimizers_otrCounterTieProgram
      (otrCounterSeq ∘ ω₀) S = ![1 / 2, 1 / 2, 3 / 2] := by
  rw [subsampleMinimizer_eq_iff, isUniqueSubsampleMinimizer_def]
  refine ⟨optVec_mem_subsampleFeasibleSet _ S, fun y hy hne ↦ ?_⟩
  have hyF := (mem_subsampleFeasibleSet_otrCounterTieProgram_iff (otrCounterSeq ∘ ω₀) S y).mp hy
  obtain ⟨k₀, m₀, e₀⟩ := hsurj 0; obtain ⟨k₁, m₁, e₁⟩ := hsurj 1; obtain ⟨k₂, m₂, e₂⟩ := hsurj 2
  have hc₀ := hyF.1.2.2 k₀ m₀ (by simp [Function.comp_apply, e₀, otrCounterSeq]; norm_num)
  have hc₁ := hyF.1.2.2 k₁ m₁ (by simp [Function.comp_apply, e₁, otrCounterSeq]; norm_num)
  norm_num [Function.comp_apply, e₀, e₁, otrCounterSeq, pCoord] at hc₀ hc₁
  have hm6 : (6 : Fin 7) ∈ activePieces (otrCounterSeq ∘ ω₀) S :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k₂, m₂,
      by simp [Function.comp_apply, e₂, otrCounterSeq, crPieceIdx]⟩)
  have hcr₂ : (6 - y 0 - 2 * y 1) / 3 ≤ y 2 :=
    (le_alphaMin_of_mem (otrCounterSeq ∘ ω₀) S hm6 (y 0) (y 1)).trans hyF.2.2
  rw [dotProduct_otrCounterTieProgram, dotProduct_otrCounterTieProgram]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  by_cases h01 : y 0 = 1 / 2 ∧ y 1 = 1 / 2
  · have hy2 : y 2 ≠ 3 / 2 := fun h2 ↦ hne (by ext k; fin_cases k <;> simp [h01.1, h01.2, h2])
    linarith [lt_of_le_of_ne (by linarith [h01.1, h01.2] : (3 / 2 : ℝ) ≤ y 2) hy2.symm,
      h01.1, h01.2]
  · rcases not_and_or.mp h01 with h0 | h1
    · linarith [lt_of_le_of_ne (by linarith : y 0 ≤ 1 / 2) h0]
    · linarith [lt_of_le_of_ne (by linarith : y 1 ≤ 1 / 2) h1]
/-- Every surjective `ω₀ : Fin m → Fin 3` has `scenarioMinimizer = ![1 / 2, 1 / 2, 3 / 2]`. -/
theorem scenarioMinimizer_otrCounterTieProgram_of_surjective {m : ℕ} {ω₀ : Fin m → Fin 3}
    (hsurj : Function.Surjective ω₀) :
    scenarioMinimizer otrCounterTieProgram hasUniqueSubsampleMinimizers_otrCounterTieProgram
      (otrCounterSeq ∘ ω₀) = ![1 / 2, 1 / 2, 3 / 2] :=
  subsampleMinimizer_otrCounterTieProgram_of_surj fun j ↦
    let ⟨i, hi⟩ := hsurj j; ⟨i, Finset.mem_univ i, hi⟩
/-- `![1 / 2, 1 / 2, 3 / 2]` has zero violation risk under `otrCounterMeasure`. -/
theorem scenarioRisk_otrCounterTieProgram_opt_eq_zero :
    scenarioRisk otrCounterTieProgram otrCounterMeasure ![1 / 2, 1 / 2, 3 / 2] = 0 := by
  let πStar : Fin 3 → ℝ := ![1 / 2, 1 / 2, 3 / 2]
  have hmem := (mem_subsampleFeasibleSet_iff otrCounterTieProgram otrCounterSeq Finset.univ
    πStar).mp (optVec_mem_subsampleFeasibleSet otrCounterSeq Finset.univ)
  have hind (j : Fin 3) : ({I | 0 < otrCounterTieProgram.constraint πStar I} : Set _).indicator
      (1 : TypedInputSequence 2 2 → ENNReal) (otrCounterSeq j) = 0 :=
    Set.indicator_of_notMem (not_lt.mpr (hmem.2 j (Finset.mem_univ j))) _
  have hz : otrCounterMeasure {I | 0 < otrCounterTieProgram.constraint πStar I} = 0 := by
    rw [otrCounterMeasure]; simp only [smul_apply, add_apply,
      Measure.dirac_apply' _ (measurableSet_violation otrCounterTieProgram πStar),
      hind 0, hind 1, hind 2, add_zero, smul_zero]
  rw [scenarioRisk_def, Measure.real, hz, ENNReal.toReal_zero]
private noncomputable def dropWitness : Fin 3 → Fin 3 → ℝ
  | 0 => ![1, 1 / 2, 3 / 2]
  | 1 => ![1 / 2, 1, 3 / 2]
  | 2 => ![1 / 2, 1 / 2, 1]
private lemma dropWitness_bounds (j : Fin 3) :
    dropWitness j 0 ∈ Set.Icc 0 1 ∧ dropWitness j 1 ∈ Set.Icc 0 1 ∧
      1 ≤ dropWitness j 2 ∧ dropWitness j 2 ≤ 2 ∧
      dotProduct otrCounterTieProgram.cost (dropWitness j) <
        dotProduct otrCounterTieProgram.cost ![1 / 2, 1 / 2, 3 / 2] := by
  rw [dotProduct_otrCounterTieProgram, dotProduct_otrCounterTieProgram]
  revert j; rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  refine ⟨?_, ?_, ?_⟩ <;> (simp [dropWitness]; norm_num)
private lemma dropWitness_valid (j r : Fin 3) (hjr : r ≠ j) :
    piece7 (crPieceIdx (otrCounterSeq r)) (dropWitness j 0) (dropWitness j 1) ≤ dropWitness j 2 ∧
      ((otrCounterSeq r).arrivalTime 1 ≤ 1 →
        pCoord (dropWitness j 0) (dropWitness j 1) ((otrCounterSeq r).typeIdx 0) +
          pCoord (dropWitness j 0) (dropWitness j 1) ((otrCounterSeq r).typeIdx 1) ≤ 1) := by
  fin_cases j <;> fin_cases r <;> first | exact absurd rfl hjr |
    (simp [dropWitness, otrCounterSeq, crPieceIdx, piece7, pCoord]; norm_num)
/-- Surjective `ω₀ : Fin 4 → Fin 3` gives `2` support constraints for `otrCounterTieProgram`. -/
theorem supportConstraintCount_otrCounterTieProgram_of_surjective {ω₀ : Fin 4 → Fin 3}
    (hsurj : Function.Surjective ω₀) :
    supportConstraintCount otrCounterTieProgram hasUniqueSubsampleMinimizers_otrCounterTieProgram
      (otrCounterSeq ∘ ω₀) = 2 := by
  let P := otrCounterTieProgram; let hU := hasUniqueSubsampleMinimizers_otrCounterTieProgram
  have hcard_fib : ∀ f : Fin 4 → Fin 3, (∀ j : Fin 3, ∃ i : Fin 4, f i = j) →
      (Finset.univ.filter (fun i : Fin 4 ↦ ∀ r : Fin 4, r ≠ i → f r ≠ f i)).card = 2 := by decide
  have hsupp_eq : supportConstraintSet P hU (otrCounterSeq ∘ ω₀) =
      Finset.univ.filter (fun i : Fin 4 ↦ ∀ r : Fin 4, r ≠ i → ω₀ r ≠ ω₀ i) := by
    ext i; simp only [mem_supportConstraintSet_iff, isSupportConstraint_def, Finset.mem_filter,
      Finset.mem_univ, true_and, P, scenarioMinimizer_otrCounterTieProgram_of_surjective hsurj]
    refine ⟨fun hne r hri heq_w ↦
      hne (subsampleMinimizer_otrCounterTieProgram_of_surj fun j ↦ ?_), fun huniq heq_min ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hsurj j; rcases eq_or_ne k i with rfl | hki
      · exact ⟨r, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩, heq_w.trans hk⟩
      · exact ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, hk⟩
    · have hb := dropWitness_bounds (ω₀ i)
      have hz_mem : dropWitness (ω₀ i) ∈ subsampleFeasibleSet P (otrCounterSeq ∘ ω₀)
          (Finset.univ.erase i) := by
        rw [mem_subsampleFeasibleSet_otrCounterTieProgram_iff]
        refine ⟨⟨hb.1, hb.2.1, fun r hr hτ ↦
          (dropWitness_valid (ω₀ i) (ω₀ r) (huniq r (Finset.mem_erase.mp hr).1)).2 hτ⟩,
          hb.2.2.2.1, Finset.sup'_le _ _ fun q hq ↦ ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · dsimp [piece7]; exact hb.2.2.1
        · rcases Finset.mem_image.mp hq' with ⟨r, hr, rfl⟩
          exact (dropWitness_valid (ω₀ i) (ω₀ r) (huniq r (Finset.mem_erase.mp hr).1)).1
      have hmin_le := ((isUniqueSubsampleMinimizer_iff P (otrCounterSeq ∘ ω₀) _ _).mp
        (subsampleMinimizer_spec P hU (otrCounterSeq ∘ ω₀) (Finset.univ.erase i))).2.1 _ hz_mem
      rw [heq_min] at hmin_le; linarith [hb.2.2.2.2]
  rw [supportConstraintCount_def, hsupp_eq]; exact hcard_fib ω₀ hsurj
/-- **OTR Counterexample to Naive Two-Sided Corollary 1**: At `K = 4 > 3` and `β = 1 / 4`,
`otrCounterTieProgram` has `2` support constraints and zero risk on all `36` surjective 4-samples,
so the two-sided Garatti--Campi event holds with probability at most `5 / 9 < 3 / 4 = 1 - β`. -/
theorem errata_cor1_otr_counterexample :
    let P := otrCounterTieProgram; let hU := hasUniqueSubsampleMinimizers_otrCounterTieProgram
    (1 / 4 : ℝ) ∈ Set.Ioo 0 1 ∧ 2 * (2 - 1) + 1 < 4 ∧
    (interior P.domain).Nonempty ∧ IsCompact P.domain ∧
    (∀ ω₀ : Fin 4 → Fin 3, Function.Surjective ω₀ →
      scenarioMinimizer P hU (otrCounterSeq ∘ ω₀) = ![1 / 2, 1 / 2, 3 / 2] ∧
      supportConstraintCount P hU (otrCounterSeq ∘ ω₀) = 2) ∧
    scenarioRisk P otrCounterMeasure ![1 / 2, 1 / 2, 3 / 2] = 0 ∧
    0 < garattiCampiLowerEps 4 2 (1 / 4) ∧
    let Good := {ω : Fin 4 → TypedInputSequence 2 2 |
      garattiCampiLowerEps 4 (supportConstraintCount P hU ω) (1 / 4) ≤
        scenarioRisk P otrCounterMeasure (scenarioMinimizer P hU ω) ∧
      scenarioRisk P otrCounterMeasure (scenarioMinimizer P hU ω) ≤
        garattiCampiUpperEps 4 (supportConstraintCount P hU ω) (1 / 4)}
    (Measure.pi (fun _ : Fin 4 ↦ otrCounterMeasure)).real Good ≤ 5 / 9 ∧
      ¬ (1 - (1 / 4 : ℝ) ≤ (Measure.pi (fun _ : Fin 4 ↦ otrCounterMeasure)).real Good) := by
  intro P hU; let μ := Measure.pi (fun _ : Fin 4 ↦ otrCounterMeasure)
  let SurjFin := Finset.univ.filter fun ω₀ : Fin 4 → Fin 3 ↦ ∀ j, ∃ i, ω₀ i = j
  have hcard_surj : SurjFin.card = 36 := by decide
  let BadOTR : Set (Fin 4 → TypedInputSequence 2 2) := ⋃ ω₀ ∈ SurjFin, {otrCounterSeq ∘ ω₀}
  have hpi_eq (ω₀ : Fin 4 → Fin 3) : ({otrCounterSeq ∘ ω₀} : Set _) =
      Set.pi Set.univ (fun i : Fin 4 ↦ {otrCounterSeq (ω₀ i)}) := by ext ω; simp [funext_iff]
  have hsing_meas (ω₀ : Fin 4 → Fin 3) : MeasurableSet ({otrCounterSeq ∘ ω₀} : Set _) :=
    hpi_eq ω₀ ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton_typed _
  have hBad_meas : MeasurableSet BadOTR :=
    Finset.measurableSet_biUnion SurjFin fun ω₀ _ ↦ hsing_meas ω₀
  have hcomp_inj : Function.Injective (fun ω₀ : Fin 4 → Fin 3 ↦ otrCounterSeq ∘ ω₀) :=
    fun _ _ h ↦ funext fun i ↦ otrCounterSeq_injective (congr_fun h i)
  have hmu_bad : μ BadOTR = 36 * (1 / 3 : ENNReal) ^ 4 := by
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr (hcomp_inj.ne hne))
      fun ω₀ _ ↦ hsing_meas ω₀]
    have h1 (ω₀ : Fin 4 → Fin 3) : μ {otrCounterSeq ∘ ω₀} = (1 / 3 : ENNReal) ^ 4 := by
      dsimp only [μ]; rw [hpi_eq, Measure.pi_pi]; simp_rw [otrCounterMeasure_singleton]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [h1]; rw [Finset.sum_const, hcard_surj, nsmul_eq_mul, Nat.cast_ofNat]
  have hreal_bad : μ.real BadOTR = 4 / 9 := by
    rw [Measure.real, hmu_bad, ENNReal.toReal_mul, ENNReal.toReal_pow]; norm_num
  have hint : (interior P.domain).Nonempty :=
    ⟨![1 / 2, 1 / 2, 3 / 2], mem_interior.mpr
      ⟨Set.pi Set.univ ![Set.Ioo (0 : ℝ) 1, Set.Ioo 0 1, Set.Ioo 1 2], fun π hπ ↦
        (mem_domain_otrCounterTieProgram_iff π).mpr
          ⟨Set.Ioo_subset_Icc_self (by simpa using hπ 0 (Set.mem_univ 0)),
           Set.Ioo_subset_Icc_self (by simpa using hπ 1 (Set.mem_univ 1)),
           Set.Ioo_subset_Icc_self (by simpa using hπ 2 (Set.mem_univ 2))⟩,
        isOpen_set_pi Set.finite_univ fun k _ ↦ by fin_cases k <;> simpa using isOpen_Ioo,
        fun k _ ↦ by fin_cases k <;> simp <;> norm_num⟩⟩
  refine ⟨⟨by norm_num, by norm_num⟩, by omega, hint,
    isCompact_domain_timeIndepCompactScenarioProgram otrCounterNet otrCounterMenu 2 2,
    fun ω₀ hsurj ↦ ⟨scenarioMinimizer_otrCounterTieProgram_of_surjective hsurj,
      supportConstraintCount_otrCounterTieProgram_of_surjective hsurj⟩,
    scenarioRisk_otrCounterTieProgram_opt_eq_zero, garattiCampiLowerEps_four_two_quarter_pos, ?_⟩
  intro Good
  have hgood_sub : Good ⊆ BadOTRᶜ := fun ω hgood hbad ↦ by
    simp only [BadOTR, Set.mem_iUnion, Set.mem_singleton_iff] at hbad
    rcases hbad with ⟨ω₀, hω₀_mem, rfl⟩; have hsurj := (Finset.mem_filter.mp hω₀_mem).2
    have hle := hgood.1; rw [scenarioMinimizer_otrCounterTieProgram_of_surjective hsurj,
      supportConstraintCount_otrCounterTieProgram_of_surjective hsurj,
      scenarioRisk_otrCounterTieProgram_opt_eq_zero] at hle
    linarith [garattiCampiLowerEps_four_two_quarter_pos]
  have hGood_le : μ.real Good ≤ 5 / 9 := by
    have := measureReal_mono hgood_sub (measure_ne_top μ _)
    linarith [probReal_add_probReal_compl (μ := μ) hBad_meas]
  exact ⟨hGood_le, by linarith⟩
/-- `otrCounterTieProgram` fails Garatti--Campi non-degeneracy under `otrCounterMeasure`. -/
theorem not_isNonDegenerate_otrCounterTieProgram :
    ¬ IsNonDegenerate otrCounterTieProgram hasUniqueSubsampleMinimizers_otrCounterTieProgram
      otrCounterMeasure := fun hND ↦
  errata_cor1_otr_counterexample.2.2.2.2.2.2.2.2 <|
    garatti_campi_risk_complexity otrCounterTieProgram _ otrCounterMeasure hND (by decide)
      ⟨by norm_num, by norm_num⟩
end Papers.arxiv_2109_08706

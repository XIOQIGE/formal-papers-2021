module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Gut, Ulrich Stadtmüller, "The
   Elephant random walk with gradually increasing memory", arXiv:2110.13497v1,
   https://arxiv.org/abs/2110.13497v1. Original paper copyright (c) 2021 Allan Gut and
   Ulrich Stadtmüller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2110_13497.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite-Dimensional Law Uniqueness and Concrete Construction of ERW with Memory

This module complements `Papers.arxiv_2110_13497.Defs` with two foundational results for delayed
and undelayed elephant random walks with arbitrary deterministic memory profiles:

* `map_prefix_eq_of_isDelayedERWWithMemory`: any two delayed ERWs with identical parameters
  `(p, q, r)` and matching memory profiles on `1 ≤ k < N` induce the same finite-dimensional
  distribution on their first `N` steps, yielding distributional and moment equality for
  `partialSum` and `nonZeroCount`.
* `exists_isDelayedERWWithMemory` and `exists_isERWWithMemory`: concrete product-space
  construction via `Measure.infinitePi`, verified under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-! ## Section 1: Finite-Dimensional Law Uniqueness -/

section LawUniqueness

private noncomputable def trinarySet (N : ℕ) : Finset (Fin N → ℝ) :=
  Fintype.piFinset fun _ : Fin N ↦ ({1, -1, 0} : Finset ℝ)

private lemma mem_trinarySet_iff {N : ℕ} {v : Fin N → ℝ} :
    v ∈ trinarySet N ↔ ∀ j : Fin N, v j = 1 ∨ v j = -1 ∨ v j = 0 := by
  simp [trinarySet, Fintype.mem_piFinset]

private lemma measure_eq_of_supported_on_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (S : Finset α)
    (hμ : μ (S : Set α)ᶜ = 0) (hν : ν (S : Set α)ᶜ = 0)
    (hpt : ∀ x ∈ S, μ {x} = ν {x}) : μ = ν := by
  classical
  ext E _
  have hsplit : ∀ (ρ : Measure α), ρ (S : Set α)ᶜ = 0 →
      ρ E = ∑ x ∈ S.filter (· ∈ E), ρ {x} := by
    intro ρ hρ
    have h1 : ρ E = ρ (E ∩ (S : Set α)) := by
      rw [← measure_inter_add_sdiff E S.measurableSet]
      have h0 : ρ (E \ (S : Set α)) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hρ
      rw [h0, add_zero]
    rw [h1]
    have h2 : E ∩ (S : Set α) = ⋃ x ∈ S.filter (· ∈ E), ({x} : Set α) := by
      ext x; simp [and_comm]
    rw [h2, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
  rw [hsplit μ hμ, hsplit ν hν]
  exact Finset.sum_congr rfl fun x hx ↦ hpt x (Finset.mem_filter.mp hx).1

private lemma probReal_prefix_succ_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {p q r : ℝ} {mem : ℕ → Finset ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsDelayedERWWithMemory p q r mem ℱ X P)
    {N : ℕ} (hN : 1 ≤ N) (v : Fin (N + 1) → ℝ)
    (hv : v ∈ trinarySet (N + 1)) :
    let A : Set Ω := {ω | ∀ j : Fin N, X j.val ω = v j.castSucc}
    let s1 : ℝ := ∑ j ∈ mem N, if hj : j < N then v ⟨j, Nat.lt_succ_of_lt hj⟩ else 0
    let s2 : ℝ := ∑ j ∈ mem N, if hj : j < N then v ⟨j, Nat.lt_succ_of_lt hj⟩ ^ 2 else 0
    P.real {ω | ∀ j : Fin (N + 1), X j.val ω = v j} =
      P.real A *
        (if v (Fin.last N) = 1 then
          ((p + q) * s2 + (p - q) * s1) / (2 * ((mem N).card : ℝ))
        else if v (Fin.last N) = -1 then
          ((p + q) * s2 - (p - q) * s1) / (2 * ((mem N).card : ℝ))
        else
          1 - (p + q) * s2 / ((mem N).card : ℝ)) := by
  intro A s1 s2
  have hA_meas_F : MeasurableSet[ℱ N] A := by
    have hA_eq : A = ⋂ j : Fin N, (X j.val) ⁻¹' {v j.castSucc} := by ext ω; simp [A]
    rw [hA_eq]
    exact MeasurableSet.iInter fun j ↦
      (h.stronglyMeasurable_step_le j.isLt).measurable (measurableSet_singleton _)
  have hA_meas : MeasurableSet A := ℱ.le N A hA_meas_F
  have hset_eq : {ω | ∀ j : Fin (N + 1), X j.val ω = v j} =
      A ∩ {ω | X N ω = v (Fin.last N)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A]
    constructor
    · intro hall; exact ⟨fun j ↦ hall j.castSucc, hall (Fin.last N)⟩
    · rintro ⟨h1, h2⟩ j; refine Fin.lastCases h2 (fun i ↦ h1 i) j
  have hmeas_last : MeasurableSet {ω | X N ω = v (Fin.last N)} :=
    (h.stronglyMeasurable_step N).measurable (measurableSet_singleton _)
  have hreal : P.real (A ∩ {ω | X N ω = v (Fin.last N)}) =
      ∫ ω in A, Set.indicator {ω' | X N ω' = v (Fin.last N)} (1 : Ω → ℝ) ω ∂P := by
    rw [setIntegral_indicator hmeas_last, Set.inter_comm]
    simp
  have hsum1 : ∀ ω ∈ A, ∑ j ∈ mem N, X j ω = s1 := by
    intro ω hω
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp (h.mem_subset N hN hj)
    simp only [hjN, ↓reduceDIte]
    exact hω ⟨j, hjN⟩
  have hsum2 : ∀ ω ∈ A, ∑ j ∈ mem N, X j ω ^ 2 = s2 := by
    intro ω hω
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp (h.mem_subset N hN hj)
    simp only [hjN, ↓reduceDIte]
    rw [hω ⟨j, hjN⟩]; rfl
  have hint_X : ∫ ω in A, X N ω ∂P = P.real A * ((p - q) * s1 / ((mem N).card : ℝ)) := by
    calc ∫ ω in A, X N ω ∂P
        = ∫ ω in A, P[X N | ℱ N] ω ∂P :=
          (setIntegral_condExp (ℱ.le N) (h.integrable_step N) hA_meas_F).symm
      _ = ∫ _ω in A, ((p - q) * s1 / ((mem N).card : ℝ)) ∂P := by
          refine setIntegral_congr_ae hA_meas ?_
          filter_upwards [h.condExp_step N hN] with ω hω hωA
          rw [hω, hsum1 ω hωA]
      _ = P.real A * ((p - q) * s1 / ((mem N).card : ℝ)) := by rw [setIntegral_const, smul_eq_mul]
  have hint_X2 : ∫ ω in A, X N ω ^ 2 ∂P = P.real A * ((p + q) * s2 / ((mem N).card : ℝ)) := by
    calc ∫ ω in A, X N ω ^ 2 ∂P
        = ∫ ω in A, P[fun ω' ↦ X N ω' ^ 2 | ℱ N] ω ∂P :=
          (setIntegral_condExp (ℱ.le N) (h.integrable_step_sq N) hA_meas_F).symm
      _ = ∫ _ω in A, ((p + q) * s2 / ((mem N).card : ℝ)) ∂P := by
          refine setIntegral_congr_ae hA_meas ?_
          filter_upwards [h.condExp_step_sq N hN] with ω hω hωA
          rw [hω, hsum2 ω hωA]
      _ = P.real A * ((p + q) * s2 / ((mem N).card : ℝ)) := by rw [setIntegral_const, smul_eq_mul]
  rw [hset_eq, hreal]
  rcases mem_trinarySet_iff.mp hv (Fin.last N) with h1 | h1 | h1
  · simp only [h1, ↓reduceIte]
    rw [integral_congr_ae (ae_restrict_of_ae (h.ae_indicator_eq_one N)), integral_div,
      integral_add (h.integrable_step_sq N).integrableOn (h.integrable_step N).integrableOn,
      hint_X2, hint_X]; ring
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [h1, hne, ↓reduceIte]
    rw [integral_congr_ae (ae_restrict_of_ae (h.ae_indicator_eq_neg_one N)), integral_div,
      integral_sub (h.integrable_step_sq N).integrableOn (h.integrable_step N).integrableOn,
      hint_X2, hint_X]; ring
  · have hne1 : (0 : ℝ) ≠ 1 := by norm_num
    have hne2 : (0 : ℝ) ≠ -1 := by norm_num
    simp only [h1, hne1, hne2, ↓reduceIte]
    rw [integral_congr_ae (ae_restrict_of_ae (h.ae_indicator_eq_zero N)),
      integral_sub (integrableOn_const (measure_ne_top P A))
        (h.integrable_step_sq N).integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, hint_X2]; ring

variable {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
  {p q r : ℝ} {mem₁ mem₂ : ℕ → Finset ℕ}
  {ℱ₁ : Filtration ℕ mΩ₁} {ℱ₂ : Filtration ℕ mΩ₂}
  {X₁ : ℕ → Ω₁ → ℝ} {X₂ : ℕ → Ω₂ → ℝ}
  {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}

private lemma map_prefix_compl_trinarySet_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {mem : ℕ → Finset ℕ} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (h : IsDelayedERWWithMemory p q r mem ℱ X P) (N : ℕ) :
    (P.map (fun ω (j : Fin N) ↦ X j.val ω)) (trinarySet N : Set (Fin N → ℝ))ᶜ = 0 := by
  have hm : Measurable (fun ω (j : Fin N) ↦ X j.val ω) :=
    Measurable.of_eval fun j ↦ (h.stronglyMeasurable_step j.val).measurable
  rw [Measure.map_apply hm (trinarySet N).measurableSet.compl]
  have hae : ∀ᵐ ω ∂P, ∀ j : Fin N, X j.val ω = 1 ∨ X j.val ω = -1 ∨ X j.val ω = 0 :=
    ae_all_iff.mpr fun j ↦ h.ae_values j.val
  rw [ae_iff] at hae
  refine measure_mono_null (fun ω hω ↦ ?_) hae
  simpa [Set.mem_preimage, Set.mem_compl_iff, mem_trinarySet_iff] using hω

/-- Any two delayed elephant random walks with identical parameters `(p, q, r)` and matching memory
profiles on `1 ≤ k < N` have the exact same joint distribution on their first `N` steps. -/
theorem map_prefix_eq_of_isDelayedERWWithMemory
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : IsDelayedERWWithMemory p q r mem₁ ℱ₁ X₁ P₁)
    (h₂ : IsDelayedERWWithMemory p q r mem₂ ℱ₂ X₂ P₂)
    {N : ℕ} (hmem : ∀ k, 1 ≤ k → k < N → mem₁ k = mem₂ k) :
    P₁.map (fun ω (j : Fin N) ↦ X₁ j.val ω) = P₂.map (fun ω (j : Fin N) ↦ X₂ j.val ω) := by
  have hpt : ∀ n, n ≤ N → ∀ v ∈ trinarySet n,
      P₁.real {ω | ∀ j : Fin n, X₁ j.val ω = v j} =
        P₂.real {ω | ∀ j : Fin n, X₂ j.val ω = v j} := by
    intro n
    induction n with
    | zero =>
      intro _ v _
      have heq1 : {ω | ∀ j : Fin 0, X₁ j.val ω = v j} = Set.univ := by ext; simp
      have heq2 : {ω | ∀ j : Fin 0, X₂ j.val ω = v j} = Set.univ := by ext; simp
      rw [heq1, heq2]; simp [measureReal_def]
    | succ n ih =>
      intro hn v hv
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · have hset1 : {ω | ∀ j : Fin 1, X₁ j.val ω = v j} = {ω | X₁ 0 ω = v 0} := by
          ext ω; simp [Fin.forall_fin_one]
        have hset2 : {ω | ∀ j : Fin 1, X₂ j.val ω = v j} = {ω | X₂ 0 ω = v 0} := by
          ext ω; simp [Fin.forall_fin_one]
        rw [hset1, hset2]
        rcases mem_trinarySet_iff.mp hv 0 with h0 | h0 | h0
        · rw [h0, h₁.probReal_step_zero_eq_one, h₂.probReal_step_zero_eq_one]
        · rw [h0, h₁.probReal_step_zero_eq_neg_one, h₂.probReal_step_zero_eq_neg_one]
        · rw [h0, h₁.probReal_step_zero_eq_zero, h₂.probReal_step_zero_eq_zero]
      · have hmem_n : mem₁ n = mem₂ n := hmem n hn1 (Nat.lt_of_succ_le hn)
        have hv_init : (fun j : Fin n ↦ v j.castSucc) ∈ trinarySet n :=
          mem_trinarySet_iff.mpr fun j ↦ mem_trinarySet_iff.mp hv j.castSucc
        have hprev := ih (Nat.le_of_succ_le hn) (fun j ↦ v j.castSucc) hv_init
        rw [probReal_prefix_succ_eq h₁ hn1 v hv, probReal_prefix_succ_eq h₂ hn1 v hv,
          hprev, hmem_n]
  have hmeas₁ : Measurable (fun ω (j : Fin N) ↦ X₁ j.val ω) :=
    Measurable.of_eval fun j ↦ (h₁.stronglyMeasurable_step j.val).measurable
  have hmeas₂ : Measurable (fun ω (j : Fin N) ↦ X₂ j.val ω) :=
    Measurable.of_eval fun j ↦ (h₂.stronglyMeasurable_step j.val).measurable
  refine measure_eq_of_supported_on_finset (trinarySet N)
    (map_prefix_compl_trinarySet_eq_zero h₁ N) (map_prefix_compl_trinarySet_eq_zero h₂ N)
    fun v hv ↦ ?_
  rw [Measure.map_apply hmeas₁ (measurableSet_singleton v),
    Measure.map_apply hmeas₂ (measurableSet_singleton v)]
  have hpre₁ : (fun ω (j : Fin N) ↦ X₁ j.val ω) ⁻¹' {v} =
      {ω | ∀ j : Fin N, X₁ j.val ω = v j} := by ext ω; simp [funext_iff]
  have hpre₂ : (fun ω (j : Fin N) ↦ X₂ j.val ω) ⁻¹' {v} =
      {ω | ∀ j : Fin N, X₂ j.val ω = v j} := by ext ω; simp [funext_iff]
  rw [hpre₁, hpre₂, ← ENNReal.ofReal_toReal (measure_ne_top P₁ _),
    ← ENNReal.ofReal_toReal (measure_ne_top P₂ _)]
  exact congrArg ENNReal.ofReal (hpt N le_rfl v hv)

/-- Two delayed ERWs with the same `(p, q, r)` and matching memory on `1 ≤ k < N` have identically
distributed partial sums at time `N`. -/
theorem identDistrib_partialSum_of_eq_mem
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : IsDelayedERWWithMemory p q r mem₁ ℱ₁ X₁ P₁)
    (h₂ : IsDelayedERWWithMemory p q r mem₂ ℱ₂ X₂ P₂)
    {N : ℕ} (hmem : ∀ k, 1 ≤ k → k < N → mem₁ k = mem₂ k) :
    IdentDistrib (partialSum X₁ N) (partialSum X₂ N) P₁ P₂ := by
  have hpref : IdentDistrib (fun ω (j : Fin N) ↦ X₁ j.val ω)
      (fun ω (j : Fin N) ↦ X₂ j.val ω) P₁ P₂ :=
    ⟨(Measurable.of_eval fun (j : Fin N) ↦
        (h₁.stronglyMeasurable_step j.val).measurable).aemeasurable,
     (Measurable.of_eval fun (j : Fin N) ↦
        (h₂.stronglyMeasurable_step j.val).measurable).aemeasurable,
     map_prefix_eq_of_isDelayedERWWithMemory h₁ h₂ hmem⟩
  have hcomp := hpref.comp (u := fun v : Fin N → ℝ ↦ ∑ j : Fin N, v j)
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  have heq₁ : (fun v : Fin N → ℝ ↦ ∑ j : Fin N, v j) ∘ (fun ω (j : Fin N) ↦ X₁ j.val ω) =
      partialSum X₁ N := by
    ext ω; rw [Function.comp_apply, partialSum_def]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ X₁ k ω) N
  have heq₂ : (fun v : Fin N → ℝ ↦ ∑ j : Fin N, v j) ∘ (fun ω (j : Fin N) ↦ X₂ j.val ω) =
      partialSum X₂ N := by
    ext ω; rw [Function.comp_apply, partialSum_def]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ X₂ k ω) N
  rwa [heq₁, heq₂] at hcomp

/-- Two delayed ERWs with the same `(p, q, r)` and matching memory on `1 ≤ k < N` have identically
distributed nonzero-step counts at time `N`. -/
theorem identDistrib_nonZeroCount_of_eq_mem
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : IsDelayedERWWithMemory p q r mem₁ ℱ₁ X₁ P₁)
    (h₂ : IsDelayedERWWithMemory p q r mem₂ ℱ₂ X₂ P₂)
    {N : ℕ} (hmem : ∀ k, 1 ≤ k → k < N → mem₁ k = mem₂ k) :
    IdentDistrib (nonZeroCount X₁ N) (nonZeroCount X₂ N) P₁ P₂ := by
  have hpref : IdentDistrib (fun ω (j : Fin N) ↦ X₁ j.val ω)
      (fun ω (j : Fin N) ↦ X₂ j.val ω) P₁ P₂ :=
    ⟨(Measurable.of_eval fun (j : Fin N) ↦
        (h₁.stronglyMeasurable_step j.val).measurable).aemeasurable,
     (Measurable.of_eval fun (j : Fin N) ↦
        (h₂.stronglyMeasurable_step j.val).measurable).aemeasurable,
     map_prefix_eq_of_isDelayedERWWithMemory h₁ h₂ hmem⟩
  have hcomp := hpref.comp (u := fun v : Fin N → ℝ ↦ ∑ j : Fin N, v j ^ 2)
    (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2)
  have heq₁ : (fun v : Fin N → ℝ ↦ ∑ j : Fin N, v j ^ 2) ∘ (fun ω (j : Fin N) ↦ X₁ j.val ω) =
      nonZeroCount X₁ N := by
    ext ω; rw [Function.comp_apply, nonZeroCount_def]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ X₁ k ω ^ 2) N
  have heq₂ : (fun v : Fin N → ℝ ↦ ∑ j : Fin N, v j ^ 2) ∘ (fun ω (j : Fin N) ↦ X₂ j.val ω) =
      nonZeroCount X₂ N := by
    ext ω; rw [Function.comp_apply, nonZeroCount_def]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ X₂ k ω ^ 2) N
  rwa [heq₁, heq₂] at hcomp

lemma integral_partialSum_eq_of_eq_mem [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : IsDelayedERWWithMemory p q r mem₁ ℱ₁ X₁ P₁)
    (h₂ : IsDelayedERWWithMemory p q r mem₂ ℱ₂ X₂ P₂)
    {N : ℕ} (hmem : ∀ k, 1 ≤ k → k < N → mem₁ k = mem₂ k) :
    ∫ ω, partialSum X₁ N ω ∂P₁ = ∫ ω, partialSum X₂ N ω ∂P₂ :=
  (identDistrib_partialSum_of_eq_mem h₁ h₂ hmem).integral_eq

lemma integral_partialSum_sq_eq_of_eq_mem [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : IsDelayedERWWithMemory p q r mem₁ ℱ₁ X₁ P₁)
    (h₂ : IsDelayedERWWithMemory p q r mem₂ ℱ₂ X₂ P₂)
    {N : ℕ} (hmem : ∀ k, 1 ≤ k → k < N → mem₁ k = mem₂ k) :
    ∫ ω, partialSum X₁ N ω ^ 2 ∂P₁ = ∫ ω, partialSum X₂ N ω ^ 2 ∂P₂ :=
  ((identDistrib_partialSum_of_eq_mem h₁ h₂ hmem).comp
    (measurable_id.pow_const 2)).integral_eq

lemma variance_partialSum_eq_of_eq_mem [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : IsDelayedERWWithMemory p q r mem₁ ℱ₁ X₁ P₁)
    (h₂ : IsDelayedERWWithMemory p q r mem₂ ℱ₂ X₂ P₂)
    {N : ℕ} (hmem : ∀ k, 1 ≤ k → k < N → mem₁ k = mem₂ k) :
    Var[partialSum X₁ N; P₁] = Var[partialSum X₂ N; P₂] :=
  (identDistrib_partialSum_of_eq_mem h₁ h₂ hmem).variance_eq

lemma integral_nonZeroCount_eq_of_eq_mem [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : IsDelayedERWWithMemory p q r mem₁ ℱ₁ X₁ P₁)
    (h₂ : IsDelayedERWWithMemory p q r mem₂ ℱ₂ X₂ P₂)
    {N : ℕ} (hmem : ∀ k, 1 ≤ k → k < N → mem₁ k = mem₂ k) :
    ∫ ω, nonZeroCount X₁ N ω ∂P₁ = ∫ ω, nonZeroCount X₂ N ω ∂P₂ :=
  (identDistrib_nonZeroCount_of_eq_mem h₁ h₂ hmem).integral_eq

lemma integral_nonZeroCount_sq_eq_of_eq_mem [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : IsDelayedERWWithMemory p q r mem₁ ℱ₁ X₁ P₁)
    (h₂ : IsDelayedERWWithMemory p q r mem₂ ℱ₂ X₂ P₂)
    {N : ℕ} (hmem : ∀ k, 1 ≤ k → k < N → mem₁ k = mem₂ k) :
    ∫ ω, nonZeroCount X₁ N ω ^ 2 ∂P₁ = ∫ ω, nonZeroCount X₂ N ω ^ 2 ∂P₂ :=
  ((identDistrib_nonZeroCount_of_eq_mem h₁ h₂ hmem).comp
    (measurable_id.pow_const 2)).integral_eq

lemma variance_nonZeroCount_eq_of_eq_mem [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : IsDelayedERWWithMemory p q r mem₁ ℱ₁ X₁ P₁)
    (h₂ : IsDelayedERWWithMemory p q r mem₂ ℱ₂ X₂ P₂)
    {N : ℕ} (hmem : ∀ k, 1 ≤ k → k < N → mem₁ k = mem₂ k) :
    Var[nonZeroCount X₁ N; P₁] = Var[nonZeroCount X₂ N; P₂] :=
  (identDistrib_nonZeroCount_of_eq_mem h₁ h₂ hmem).variance_eq

end LawUniqueness

/-! ## Section 2: Canonical Concrete Product-Space Construction -/

section CanonicalConstruction

private def signVal : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 0

private def signWeight (p q r : ℝ) : Fin 3 → ℝ≥0∞
  | ⟨0, _⟩ => ENNReal.ofReal p
  | ⟨1, _⟩ => ENNReal.ofReal q
  | ⟨2, _⟩ => ENNReal.ofReal r

private noncomputable def factorMeasure (p q r : ℝ) (n : ℕ) :
    Measure (Fin 3 × Fin (max 1 n)) :=
  ∑ x : Fin 3 × Fin (max 1 n), (signWeight p q r x.1 / ((max 1 n : ℕ) : ℝ≥0∞)) • Measure.dirac x

private lemma factorMeasure_isProb (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpqr : p + q + r = 1) (n : ℕ) : IsProbabilityMeasure (factorMeasure p q r n) := by
  constructor
  have huniv : factorMeasure p q r n Set.univ =
      ∑ x : Fin 3 × Fin (max 1 n), signWeight p q r x.1 / ((max 1 n : ℕ) : ℝ≥0∞) := by
    simp [factorMeasure]
  rw [huniv, Fintype.sum_prod_type]
  have hinner : ∀ a : Fin 3,
      ∑ _b : Fin (max 1 n), signWeight p q r a / ((max 1 n : ℕ) : ℝ≥0∞) = signWeight p q r a := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : max 1 n ≠ 0 := by omega
    rw [mul_comm, ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr hpos) (ENNReal.natCast_ne_top _)]
  simp_rw [hinner]
  rw [Fin.sum_univ_three]
  simp only [signWeight]
  rw [← ENNReal.ofReal_add hp hq, ← ENNReal.ofReal_add (add_nonneg hp hq) hr, hpqr,
    ENNReal.ofReal_one]

private lemma factorMeasure_real_singleton (p q r : ℝ) (n : ℕ) (x : Fin 3 × Fin (max 1 n)) :
    (factorMeasure p q r n).real {x} = (signWeight p q r x.1).toReal / ((max 1 n : ℕ) : ℝ) := by
  have hmeas : factorMeasure p q r n {x} = signWeight p q r x.1 / ((max 1 n : ℕ) : ℝ≥0∞) := by
    have hsum : factorMeasure p q r n {x} =
        ∑ y : Fin 3 × Fin (max 1 n),
          (signWeight p q r y.1 / ((max 1 n : ℕ) : ℝ≥0∞)) *
            Set.indicator ({x} : Set _) 1 y := by
      simp [factorMeasure, Measure.dirac_apply' _ (measurableSet_singleton x)]
    rw [hsum, Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [Set.indicator, hyx]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  rw [measureReal_def, hmeas, ENNReal.toReal_div, ENNReal.toReal_natCast]

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) : P x :=
  match x with
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private noncomputable def pickMem (mem : ℕ → Finset ℕ) (k : ℕ)
    (i : Fin (max 1 (mem k).card)) : ℕ :=
  if h : 1 ≤ k ∧ (mem k).Nonempty then
    ((mem k).equivFin.symm ⟨i.val, by
      have hc : 1 ≤ (mem k).card := Finset.Nonempty.card_pos h.2
      have hmax : max 1 (mem k).card = (mem k).card := max_eq_right hc
      omega⟩).val
  else 0

private lemma pickMem_mem {mem : ℕ → Finset ℕ} {k : ℕ} (hk : 1 ≤ k) (hne : (mem k).Nonempty)
    (i : Fin (max 1 (mem k).card)) : pickMem mem k i ∈ mem k := by
  simp only [pickMem, hk, hne, and_self, ↓reduceDIte]
  exact ((mem k).equivFin.symm _).2

private lemma sum_pickMem {mem : ℕ → Finset ℕ} {k : ℕ} (hk : 1 ≤ k) (hne : (mem k).Nonempty)
    (f : ℕ → ℝ) :
    ∑ i : Fin (max 1 (mem k).card), f (pickMem mem k i) = ∑ j ∈ mem k, f j := by
  have hmax : max 1 (mem k).card = (mem k).card := max_eq_right (Finset.Nonempty.card_pos hne)
  let e : Fin (max 1 (mem k).card) ≃ (mem k) := (finCongr hmax).trans (mem k).equivFin.symm
  rw [← Finset.sum_coe_sort (mem k) f]
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  simp only [e, Equiv.trans_apply, finCongr_apply, pickMem, hk, hne, and_self, ↓reduceDIte]
  rfl

private noncomputable def canonicalWalk (mem : ℕ → Finset ℕ) :
    (k : ℕ) → ((j : ℕ) → Fin 3 × Fin (max 1 (mem j).card)) → ℝ
  | 0, ω => signVal (ω 0).1
  | k + 1, ω =>
      let j := pickMem mem (k + 1) (ω (k + 1)).2
      if _ : j < k + 1 then signVal (ω (k + 1)).1 * canonicalWalk mem j ω else 0

private lemma canonicalWalk_values (mem : ℕ → Finset ℕ) :
    ∀ k ω, canonicalWalk mem k ω = 1 ∨ canonicalWalk mem k ω = -1 ∨ canonicalWalk mem k ω = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro ω
    cases k with
    | zero =>
      simp only [canonicalWalk]
      exact fin3_cases (P := fun a ↦ signVal a = 1 ∨ signVal a = -1 ∨ signVal a = 0)
        (by simp [signVal]) (by simp [signVal]) (by simp [signVal]) (ω 0).1
    | succ k =>
      simp only [canonicalWalk]
      split_ifs with hj
      · have hprev := ih (pickMem mem (k + 1) (ω (k + 1)).2) hj ω
        have hsign : signVal (ω (k + 1)).1 = 1 ∨ signVal (ω (k + 1)).1 = -1 ∨
            signVal (ω (k + 1)).1 = 0 :=
          fin3_cases (P := fun a ↦ signVal a = 1 ∨ signVal a = -1 ∨ signVal a = 0)
            (by simp [signVal]) (by simp [signVal]) (by simp [signVal]) (ω (k + 1)).1
        rcases hsign with hs | hs | hs <;> rcases hprev with h1 | h1 | h1 <;> simp [hs, h1]
      · exact Or.inr (Or.inr rfl)

private lemma canonicalWalk_succ_eq_sum (mem : ℕ → Finset ℕ)
    (hsub : ∀ k, 1 ≤ k → mem k ⊆ Finset.range k) (hne : ∀ k, 1 ≤ k → (mem k).Nonempty)
    (k : ℕ) (ω : (j : ℕ) → Fin 3 × Fin (max 1 (mem j).card)) :
    canonicalWalk mem (k + 1) ω =
      ∑ i : Fin (max 1 (mem (k + 1)).card),
        (if (ω (k + 1)).2 = i then signVal (ω (k + 1)).1 else 0) *
          canonicalWalk mem (pickMem mem (k + 1) i) ω := by
  have hlt : pickMem mem (k + 1) (ω (k + 1)).2 < k + 1 :=
    Finset.mem_range.mp (hsub (k + 1) (Nat.succ_pos k)
      (pickMem_mem (Nat.succ_pos k) (hne (k + 1) (Nat.succ_pos k)) _))
  rw [Finset.sum_eq_single (ω (k + 1)).2]
  · simp [canonicalWalk, hlt]
  · intro i _ hi; simp [hi.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma canonicalWalk_succ_sq_eq_sum (mem : ℕ → Finset ℕ)
    (hsub : ∀ k, 1 ≤ k → mem k ⊆ Finset.range k) (hne : ∀ k, 1 ≤ k → (mem k).Nonempty)
    (k : ℕ) (ω : (j : ℕ) → Fin 3 × Fin (max 1 (mem j).card)) :
    canonicalWalk mem (k + 1) ω ^ 2 =
      ∑ i : Fin (max 1 (mem (k + 1)).card),
        (if (ω (k + 1)).2 = i then signVal (ω (k + 1)).1 ^ 2 else 0) *
          canonicalWalk mem (pickMem mem (k + 1) i) ω ^ 2 := by
  have hlt : pickMem mem (k + 1) (ω (k + 1)).2 < k + 1 :=
    Finset.mem_range.mp (hsub (k + 1) (Nat.succ_pos k)
      (pickMem_mem (Nat.succ_pos k) (hne (k + 1) (Nat.succ_pos k)) _))
  rw [Finset.sum_eq_single (ω (k + 1)).2]
  · simp [canonicalWalk, hlt, mul_pow]
  · intro i _ hi; simp [hi.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- For any valid parameters `(p, q, r)` and any memory profile `mem` with nonempty subsets of
`Finset.range k` for `k ≥ 1`, there exists a probability space, filtration, and process satisfying
`IsDelayedERWWithMemory p q r mem ℱ X P`. -/
theorem exists_isDelayedERWWithMemory (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hpqr : p + q + r = 1) (mem : ℕ → Finset ℕ)
    (hsub : ∀ k, 1 ≤ k → mem k ⊆ Finset.range k)
    (hne : ∀ k, 1 ≤ k → (mem k).Nonempty) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ),
      IsDelayedERWWithMemory p q r mem ℱ X P := by
  let α : ℕ → Type := fun k ↦ Fin 3 × Fin (max 1 (mem k).card)
  let Ω : Type := (k : ℕ) → α k
  let μ : (k : ℕ) → Measure (α k) := fun k ↦ factorMeasure p q r (mem k).card
  have hprob_μ : ∀ k, IsProbabilityMeasure (μ k) :=
    fun k ↦ factorMeasure_isProb p q r hp hq hr hpqr (mem k).card
  let P : Measure Ω := Measure.infinitePi μ
  let mCoord : ℕ → MeasurableSpace Ω :=
    fun k ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω k) inferInstance
  have hmCoord_le : ∀ k, mCoord k ≤ MeasurableSpace.pi :=
    fun k ↦ (measurable_pi_apply k).comap_le
  let ℱ : Filtration ℕ MeasurableSpace.pi :=
    { seq := fun n ↦ ⨆ k ∈ Set.Iio n, mCoord k
      mono' := fun _ _ hle ↦ biSup_mono fun _ hk ↦ lt_of_lt_of_le hk hle
      le' := fun _ ↦ iSup₂_le fun k _ ↦ hmCoord_le k }
  let X : ℕ → Ω → ℝ := canonicalWalk mem
  have hX0 : X 0 = fun ω ↦ signVal (ω 0).1 := by ext ω; simp [X, canonicalWalk]
  have h_iIndep : iIndep mCoord P :=
    iIndepFun_infinitePi (P := μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have h_indep : ∀ k, Indep (mCoord k) (ℱ k) P := fun k ↦ by
    have hdisj : Disjoint ({k} : Set ℕ) (Set.Iio k) := by simp [Set.disjoint_singleton_left]
    simpa [ℱ] using indep_iSup_of_disjoint hmCoord_le h_iIndep hdisj
  have h_sm_coord : ∀ (k : ℕ) (f : α k → ℝ),
      StronglyMeasurable[mCoord k] (fun ω : Ω ↦ f (ω k)) := fun k f ↦
    ((measurable_of_countable f).comp
      (Measurable.of_comap_le (m₁ := mCoord k) le_rfl)).stronglyMeasurable
  have h_adapted : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        rw [hX0]
        exact (h_sm_coord 0 (fun x ↦ signVal x.1)).mono
          (le_biSup mCoord (Set.mem_Iio.mpr Nat.zero_lt_one))
      | succ k =>
        have heq : X (k + 1) = ∑ i : Fin (max 1 (mem (k + 1)).card),
            fun ω ↦ (if (ω (k + 1)).2 = i then signVal (ω (k + 1)).1 else 0) *
              X (pickMem mem (k + 1) i) ω := by
          ext ω; simp only [Finset.sum_apply]; exact canonicalWalk_succ_eq_sum mem hsub hne k ω
        rw [heq]
        refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
        have h1 : StronglyMeasurable[mCoord (k + 1)]
            (fun ω : Ω ↦ if (ω (k + 1)).2 = i then signVal (ω (k + 1)).1 else 0) :=
          h_sm_coord (k + 1) (fun x ↦ if x.2 = i then signVal x.1 else 0)
        have hjlt : pickMem mem (k + 1) i < k + 1 :=
          Finset.mem_range.mp (hsub (k + 1) (Nat.succ_pos k)
            (pickMem_mem (Nat.succ_pos k) (hne (k + 1) (Nat.succ_pos k)) i))
        have h2 : StronglyMeasurable[ℱ (k + 2)] (X (pickMem mem (k + 1) i)) :=
          (ih _ hjlt).mono (ℱ.mono (by omega))
        exact (h1.mono (le_biSup mCoord (Set.mem_Iio.mpr (Nat.lt_succ_self (k + 1))))).mul h2
  have h_int_eval : ∀ (k : ℕ) (f : α k → ℝ),
      ∫ ω, f (ω k) ∂P =
        ∑ x : α k, ((signWeight p q r x.1).toReal / ((max 1 (mem k).card : ℕ) : ℝ)) * f x := by
    intro k f
    have hmap : ∫ ω, f (ω k) ∂P = ∫ x, f x ∂(μ k) := by
      rw [← Measure.infinitePi_map_eval μ k,
        integral_map (measurable_pi_apply k).aemeasurable
          (measurable_of_countable f).aestronglyMeasurable]
    rw [hmap, integral_fintype (Integrable.of_finite)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, factorMeasure_real_singleton]
  have h_int0_fn : ∀ (g : Fin 3 → ℝ),
      ∫ ω, g (ω 0).1 ∂P = p * g 0 + q * g 1 + r * g 2 := by
    intro g
    rw [h_int_eval 0 (fun x ↦ g x.1), Fintype.sum_prod_type]
    have hsum_b : ∀ a : Fin 3,
        ∑ _b : Fin (max 1 (mem 0).card),
          (signWeight p q r a).toReal / ((max 1 (mem 0).card : ℕ) : ℝ) * g a =
          (signWeight p q r a).toReal * g a := by
      intro a
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hne0 : ((max 1 (mem 0).card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hne0]
    simp_rw [hsum_b]
    rw [Fin.sum_univ_three]
    simp only [signWeight, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
      ENNReal.toReal_ofReal hr]
  have h_int0 : ∫ ω, X 0 ω ∂P = p - q := by
    rw [hX0, h_int0_fn signVal]; simp [signVal]; ring
  have h_int0_sq : ∫ ω, X 0 ω ^ 2 ∂P = p + q := by
    have h0sq : (fun ω ↦ X 0 ω ^ 2) = fun ω ↦ signVal (ω 0).1 ^ 2 := by ext ω; rw [hX0]
    rw [h0sq, h_int0_fn (fun a ↦ signVal a ^ 2)]; simp [signVal]
  have h_bdd : ∀ k ω, |X k ω| ≤ 1 := by
    intro k ω
    rcases canonicalWalk_values mem k ω with h1 | h1 | h1 <;> simp [X, h1]
  have h_memLp : ∀ k, MemLp (X k) 2 P := fun k ↦
    MemLp.of_bound ((h_adapted k).mono (ℱ.le (k + 1))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using h_bdd k ω)
  have h_ce_aux : ∀ (k : ℕ) (hk : 1 ≤ k) (g : Fin 3 → ℝ) (c : ℝ)
      (hg_sum : (p * g 0 + q * g 1 + r * g 2) = c)
      (Y : ℕ → Ω → ℝ) (hY_ad : ∀ j < k, StronglyMeasurable[ℱ k] (Y j))
      (hY_lp : ∀ j < k, MemLp (Y j) 2 P),
      P[∑ i : Fin (max 1 (mem k).card),
        fun ω ↦ (if (ω k).2 = i then g (ω k).1 else 0) * Y (pickMem mem k i) ω | ℱ k] =ᵐ[P]
        fun ω ↦ c * (∑ j ∈ mem k, Y j ω) / ((mem k).card : ℝ) := by
    intro k hk g c hg_sum Y hY_ad hY_lp
    have hmax : max 1 (mem k).card = (mem k).card :=
      max_eq_right (Finset.Nonempty.card_pos (hne k hk))
    let f : Fin (max 1 (mem k).card) → Ω → ℝ :=
      fun i ω ↦ if (ω k).2 = i then g (ω k).1 else 0
    have hf_sm : ∀ i, StronglyMeasurable[mCoord k] (f i) :=
      fun i ↦ h_sm_coord k (fun x ↦ if x.2 = i then g x.1 else 0)
    have hf_lp : ∀ i, MemLp (f i) 2 P := fun i ↦ by
      refine MemLp.of_bound ((hf_sm i).mono (hmCoord_le k)).aestronglyMeasurable
        (|g 0| + |g 1| + |g 2|) (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [f, Real.norm_eq_abs]
      split_ifs
      · refine fin3_cases (P := fun a ↦ |g a| ≤ |g 0| + |g 1| + |g 2|)
          (by linarith [abs_nonneg (g 1), abs_nonneg (g 2)])
          (by linarith [abs_nonneg (g 0), abs_nonneg (g 2)])
          (by linarith [abs_nonneg (g 0), abs_nonneg (g 1)]) (ω k).1
      · rw [abs_zero]; positivity
    have hlt : ∀ i, pickMem mem k i < k := fun i ↦
      Finset.mem_range.mp (hsub k hk (pickMem_mem hk (hne k hk) i))
    have hsum := condExp_finsetSum (s := Finset.univ)
      (f := fun i ↦ f i * Y (pickMem mem k i))
      (fun i _ ↦ (hf_lp i).integrable_mul (hY_lp _ (hlt i))) (ℱ k)
    have hterm : ∀ i : Fin (max 1 (mem k).card),
        P[f i * Y (pickMem mem k i) | ℱ k] =ᵐ[P]
          fun ω ↦ (c / ((mem k).card : ℝ)) * Y (pickMem mem k i) ω := by
      intro i
      have hmul := condExp_mul_of_stronglyMeasurable_right (hY_ad _ (hlt i))
        ((hf_lp i).integrable_mul (hY_lp _ (hlt i))) ((hf_lp i).integrable one_le_two)
      have hind := condExp_indep_eq (hmCoord_le k) (ℱ.le k) (hf_sm i) (h_indep k)
      have hint_fi : ∫ ω, f i ω ∂P = c / ((mem k).card : ℝ) := by
        have hfeq : f i = fun ω ↦ (fun x : α k ↦ if x.2 = i then g x.1 else 0) (ω k) := rfl
        rw [hfeq, h_int_eval k (fun x : α k ↦ if x.2 = i then g x.1 else 0), Fintype.sum_prod_type]
        have hinner : ∀ a : Fin 3,
            ∑ b : Fin (max 1 (mem k).card),
              (signWeight p q r a).toReal / ((max 1 (mem k).card : ℕ) : ℝ) *
                (if b = i then g a else 0) =
              (signWeight p q r a).toReal / ((mem k).card : ℝ) * g a := by
          intro a
          rw [Finset.sum_eq_single i]
          · simp [hmax]
          · intro b _ hbi; simp [hbi]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        simp_rw [hinner]
        rw [Fin.sum_univ_three]
        simp only [signWeight, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
          ENNReal.toReal_ofReal hr]
        rw [← hg_sum]; ring
      filter_upwards [hmul, hind] with ω hω1 hω2
      simp only [Pi.mul_apply] at hω1; rw [hω1, hω2, hint_fi]
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin (max 1 (mem k).card),
        P[f i * Y (pickMem mem k i) | ℱ k] ω =
          (c / ((mem k).card : ℝ)) * Y (pickMem mem k i) ω :=
      ae_all_iff.mpr hterm
    have hsum_eq : (∑ i : Fin (max 1 (mem k).card),
        fun ω ↦ (if (ω k).2 = i then g (ω k).1 else 0) * Y (pickMem mem k i) ω) =
        ∑ i, f i * Y (pickMem mem k i) := by ext ω; simp [f]
    rw [hsum_eq]
    filter_upwards [hsum, hall] with ω hω1 hω2
    rw [hω1, Finset.sum_apply, Finset.sum_congr rfl (fun i _ ↦ hω2 i),
      ← Finset.mul_sum, sum_pickMem hk (hne k hk) (fun j ↦ Y j ω), div_mul_eq_mul_div]
  refine ⟨Ω, MeasurableSpace.pi, P, inferInstance, ℱ, X,
    ⟨hp, hq, hr, hpqr, hsub, hne, h_adapted,
      fun k ↦ Filter.Eventually.of_forall (canonicalWalk_values mem k),
      h_int0, h_int0_sq, ?_, ?_⟩⟩
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have heq : X (k + 1) = ∑ i : Fin (max 1 (mem (k + 1)).card),
        fun ω ↦ (if (ω (k + 1)).2 = i then signVal (ω (k + 1)).1 else 0) *
          X (pickMem mem (k + 1) i) ω := by
      ext ω; simp only [Finset.sum_apply]; exact canonicalWalk_succ_eq_sum mem hsub hne k ω
    rw [heq]
    exact h_ce_aux (k + 1) hk signVal (p - q) (by simp [signVal]; ring) X
      (fun j hj ↦ (h_adapted j).mono (ℱ.mono (Nat.succ_le_of_lt hj)))
      (fun j _ ↦ h_memLp j)
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have heq : (fun ω ↦ X (k + 1) ω ^ 2) = ∑ i : Fin (max 1 (mem (k + 1)).card),
        fun ω ↦ (if (ω (k + 1)).2 = i then signVal (ω (k + 1)).1 ^ 2 else 0) *
          X (pickMem mem (k + 1) i) ω ^ 2 := by
      ext ω; simp only [Finset.sum_apply]; exact canonicalWalk_succ_sq_eq_sum mem hsub hne k ω
    rw [heq]
    exact h_ce_aux (k + 1) hk (fun a ↦ signVal a ^ 2) (p + q) (by simp [signVal])
      (fun j ω ↦ X j ω ^ 2)
      (fun j hj ↦ ((h_adapted j).mono (ℱ.mono (Nat.succ_le_of_lt hj))).pow 2)
      (fun j _ ↦ MemLp.of_bound
        (((h_adapted j).mono (ℱ.le (j + 1))).pow 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          nlinarith [abs_nonneg (X j ω), h_bdd j ω]))

/-- Existence of an undelayed elephant random walk with parameter `p ∈ [0, 1]` and arbitrary valid
memory profile `mem`. -/
theorem exists_isERWWithMemory (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (mem : ℕ → Finset ℕ)
    (hsub : ∀ k, 1 ≤ k → mem k ⊆ Finset.range k)
    (hne : ∀ k, 1 ≤ k → (mem k).Nonempty) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ),
      IsERWWithMemory p mem ℱ X P :=
  exists_isDelayedERWWithMemory p (1 - p) 0 hp0 (sub_nonneg.mpr hp1) le_rfl (by ring)
    mem hsub hne

end CanonicalConstruction

end Papers.arxiv_2110_13497

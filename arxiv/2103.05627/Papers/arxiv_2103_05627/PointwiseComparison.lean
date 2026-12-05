module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Basarik, Jana Borzová, Lenka
   Halčinová, "Survival functions versus conditional aggregation-based survival functions
   on discrete space", arXiv:2103.05627v2, https://arxiv.org/abs/2103.05627v2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2103_05627.MeanAndSizeFamilies
public import Papers.arxiv_2103_05627.ReducedJumpSystems

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Pointwise Comparison of Generalized and Standard Survival Functions

This module formalizes the main part of Section 3 of Basarik, Borzová, and Halčinová
(`arXiv:2103.05627v2`) under standard Lean axioms, comparing `genSurvivalFun` pointwise against
`MonotoneMeasure.survivalFun` via the jump system `psiSet`.

## Main declarations

- `Papers.«arxiv-2103.05627».genSurvivalFun_maxOn_eq_survivalFun`,
  `Papers.«arxiv-2103.05627».genSurvivalFun_maxOn_eq_survivalFun_perm`,
  `Papers.«arxiv-2103.05627».survivalFun_eq_sInf_psiSet`
- `Papers.«arxiv-2103.05627».example34Measure`, `Papers.«arxiv-2103.05627».example34Vec`,
  `Papers.«arxiv-2103.05627».genSurvivalFun_maxOn_example34`
- `Papers.«arxiv-2103.05627».condC2_maxOn`, `Papers.«arxiv-2103.05627».condC1_maxOn_of_subset`,
  `Papers.«arxiv-2103.05627».condC2_at_top`,
  `Papers.«arxiv-2103.05627».condC1_at_min_psiSet_empty_iff`,
  `Papers.«arxiv-2103.05627».condC1_at_min_psiSet_of_pos`,
  `Papers.«arxiv-2103.05627».not_condC1_at_min_psiSet_empty_witness`,
  `Papers.«arxiv-2103.05627».not_condC1_at_min_psiSet_trivial`,
  `Papers.«arxiv-2103.05627».genSurvivalFun_le_survivalFun_of_condC1`,
  `Papers.«arxiv-2103.05627».condC2_iff_survivalFun_le_genSurvivalFun`,
  `Papers.«arxiv-2103.05627».genSurvivalFun_eq_survivalFun_of_condC1_of_condC2`,
  `Papers.«arxiv-2103.05627».condC3_iff_genSurvivalFun_le_survivalFun`,
  `Papers.«arxiv-2103.05627».condC3_iff_condC4_of_condC2`,
  `Papers.«arxiv-2103.05627».condC2_and_condC3_iff_genSurvivalFun_eq_survivalFun`,
  `Papers.«arxiv-2103.05627».condC2_and_condC4_iff_genSurvivalFun_eq_survivalFun`
- `Papers.«arxiv-2103.05627».exampleSCMeasure`, `Papers.«arxiv-2103.05627».exampleSCVec`,
  `Papers.«arxiv-2103.05627».genSurvivalFun_sum_exampleSC`,
  `Papers.«arxiv-2103.05627».genSurvivalFun_sum_example38`,
  `Papers.«arxiv-2103.05627».not_condC1_sum_example38`
- `Papers.«arxiv-2103.05627».genSurvivalFun_le_survivalFun_of_permCondC1Tilde`,
  `Papers.«arxiv-2103.05627».permCondC2Tilde_iff_survivalFun_le_genSurvivalFun`,
  `Papers.«arxiv-2103.05627».genSurvivalFun_eq_survivalFun_of_permCondC1Tilde_of_permCondC2Tilde`,
  `Papers.«arxiv-2103.05627».genSurvivalFun_eq_survivalFun_of_condC1Tilde_of_condC2Tilde`,
  `Papers.«arxiv-2103.05627».permCondC2Tilde_and_permCondC3Tilde_iff_genSurvivalFun_eq_survivalFun`,
  `Papers.«arxiv-2103.05627».not_exists_unreduced_condC4_maxOn_pair_ones`

## Source correspondence

Compiled source `main_rev_clear.tex` (Section 3 & Appendix Table 2):
- `\label{LM=SLM_max}` (part ii) & `\label{formula}`: `genSurvivalFun_maxOn_eq_survivalFun`,
  `genSurvivalFun_maxOn_eq_survivalFun_perm`, `survivalFun_eq_sInf_psiSet`,
  `survivalFun_eq_genSurvivalFun_psiChain`.
- `\label{LM_collection}`: `example34Measure`, `example34Vec`, `psiSet_example34Vec`,
  `compl_upperTailSet_psiSet_example34Vec`, `example34Measure_survivalFun`,
  `genSurvivalFun_maxOn_example34_eq_survivalFun`, `genSurvivalFun_maxOn_example34`.
- Boundary remarks following `(C1)`–`(C2)` (`main_rev_clear.tex:478`): `condC2_at_top`,
  `condC1_at_min_psiSet_empty_iff`, `condC1_at_min_psiSet_of_pos`,
  `not_condC1_at_min_psiSet_empty_witness`, `not_condC1_at_min_psiSet_trivial`.
- `\label{poznamka_max}`: `maxOn_compl_upperTailSet_witness`, `condC1_maxOn_of_subset`,
  `condC2_maxOn`.
- `\label{LM<SLM}` & `\label{LM_SLM_coincide}`: `genSurvivalFun_le_survivalFun_of_condC1`,
  `condC2_iff_survivalFun_le_genSurvivalFun`, `genSurvivalFun_eq_survivalFun_of_condC1_of_condC2`.
- `\label{SC_example}` & `\label{example}`: `exampleSCMeasure`, `exampleSCVec`,
  `exampleSC_condC1_witnesses`, `condC1_sum_exampleSC`, `condC2_sum_exampleSC`,
  `genSurvivalFun_sum_exampleSC_eq_survivalFun`, `genSurvivalFun_sum_exampleSC`,
  `sum_op_compl_upperTailSet_ne_setMax_exampleSC`, `example38Measure_survivalFun`,
  `genSurvivalFun_sum_example38_eq_survivalFun`, `genSurvivalFun_sum_example38`,
  `not_condC1_sum_example38`.
- `\label{LM>SLM}` & `\label{corollary_1}`: `condC3_iff_genSurvivalFun_le_survivalFun`,
  `condC3_iff_condC4_of_condC2`, `condC2_and_condC3_iff_genSurvivalFun_eq_survivalFun`,
  `condC2_and_condC4_iff_genSurvivalFun_eq_survivalFun`.
- `\label{remark_i}` & `\label{tab:summar}` (row 1):
  `genSurvivalFun_le_survivalFun_of_permCondC1Tilde`,
  `genSurvivalFun_le_survivalFun_of_condC1Tilde`,
  `permCondC2Tilde_iff_survivalFun_le_genSurvivalFun`,
  `condC2Tilde_iff_survivalFun_le_genSurvivalFun`,
  `genSurvivalFun_eq_survivalFun_of_permCondC1Tilde_of_permCondC2Tilde`,
  `genSurvivalFun_eq_survivalFun_of_condC1Tilde_of_condC2Tilde`,
  `permCondC3Tilde_iff_genSurvivalFun_le_survivalFun`,
  `condC3Tilde_iff_genSurvivalFun_le_survivalFun`,
  `permCondC2Tilde_and_permCondC3Tilde_iff_genSurvivalFun_eq_survivalFun`,
  `condC2Tilde_and_condC3Tilde_iff_genSurvivalFun_eq_survivalFun`,
  `not_exists_unreduced_condC4_maxOn_pair_ones`.

## Formalization notes

In `main_rev_clear.tex:478` (`arXiv:2103.05627v2`), the remark
following `(C1)`–`(C2)` states that `(C1)` holds trivially at `k = min Ψ_x` with
`G_{min Ψ_x} = ∅`. When `x` has a zero coordinate, `min Ψ_x > 0` and
`upperTailSet x (min Ψ_x + 1)` is a proper subset of `Set.univ`, so `μ ∅ᶜ = μ Set.univ` need not
equal `μ (upperTailSet x (min Ψ_x + 1))` (and an arbitrary FCA need not satisfy `(C1)` at
`min Ψ_x` at all). Both counterexamples are formalized in
`not_condC1_at_min_psiSet_empty_witness` and `not_condC1_at_min_psiSet_trivial`, while the exact
necessary-and-sufficient condition and the sharp positive-coordinate repair (`∀ i, 0 < x i`) are
given in `condC1_at_min_psiSet_empty_iff` and `condC1_at_min_psiSet_of_pos`. See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05627

open PaperLib.MeasureTheory Set
open scoped NNReal ENNReal

/-! ### 1. Conditional-Maximum Coincidence and Jump-Chain Minimum Formula -/

section MaxOnCoincidence

variable {n : ℕ}

private lemma compl_permUpperSet_psiSet_eq {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) :
    {(permUpperSet σ (k + 1))ᶜ | k ∈ psiSet x} = {(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} := by
  ext E; simp only [mem_ofPred_eq]
  refine ⟨fun ⟨k, hk, hE⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, hE⟩ ↦ ⟨k, hk, ?_⟩⟩
  · rwa [← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk]
  · rwa [permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk]

private lemma ordStat_le_of_mem_psiSet_of_mem_ordInterval {x : Fin n → ℝ≥0} {k : ℕ} {α : ℝ≥0}
    (hk : k ∈ psiSet x) (hα : α ∈ ordInterval x k) : ordStat x k ≤ α := by
  have h1 := (mem_ordInterval_iff.mp hα).1
  rwa [extOrdStat_of_le x (le_of_mem_psiSet hk), ENNReal.coe_le_coe] at h1

/-- Whenever `ℰ` contains `{(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x}`, the generalized survival
function of `CondAggregationFamily.maxOn ℰ hempty` coincides pointwise with `μ.survivalFun x`. -/
theorem genSurvivalFun_maxOn_eq_survivalFun (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0)
    {ℰ : Set (Set (Fin n))} (hempty : ∅ ∈ ℰ)
    (hℰ : {(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} ⊆ ℰ) (α : ℝ≥0) :
    (CondAggregationFamily.maxOn ℰ hempty).genSurvivalFun μ x α = μ.survivalFun x α := by
  rcases mem_iUnion₂.mp (biUnion_psiSet_ordInterval x ▸ mem_univ α) with ⟨k, hk, hα⟩
  refine le_antisymm ?_ (CondAggregationFamily.survivalFun_le_genSurvivalFun_maxOn ℰ hempty μ x α)
  have hop : (CondAggregationFamily.maxOn ℰ hempty).op (upperTailSet x (k + 1))ᶜ x ≤ α := by
    rw [CondAggregationFamily.maxOn_op,
      setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiSet hk)]
    exact ordStat_le_of_mem_psiSet_of_mem_ordInterval hk hα
  calc (CondAggregationFamily.maxOn ℰ hempty).genSurvivalFun μ x α
      ≤ μ ((upperTailSet x (k + 1))ᶜ)ᶜ :=
        (CondAggregationFamily.maxOn ℰ hempty).genSurvivalFun_le_of_op_le μ (hℰ ⟨k, hk, rfl⟩) hop
    _ = μ (upperTailSet x (k + 1)) := by rw [compl_compl]
    _ = μ.survivalFun x α := (survivalFun_eq_of_mem_psiSet_of_mem_ordInterval μ hk hα).symm

/-- Sorting-permutation variant of `genSurvivalFun_maxOn_eq_survivalFun` (`Monotone (x ∘ σ)`). -/
theorem genSurvivalFun_maxOn_eq_survivalFun_perm (μ : MonotoneMeasure (Fin n)) {x : Fin n → ℝ≥0}
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) {ℰ : Set (Set (Fin n))} (hempty : ∅ ∈ ℰ)
    (hℰ : {(permUpperSet σ (k + 1))ᶜ | k ∈ psiSet x} ⊆ ℰ) (α : ℝ≥0) :
    (CondAggregationFamily.maxOn ℰ hempty).genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [compl_permUpperSet_psiSet_eq hσ] at hℰ
  exact genSurvivalFun_maxOn_eq_survivalFun μ x hempty hℰ α

/-- Dual minimum formula for `μ.survivalFun x α` over the jump-chain collection of `psiSet x`. -/
theorem survivalFun_eq_sInf_psiSet (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (α : ℝ≥0) :
    μ.survivalFun x α =
      sInf {μ Eᶜ | E ∈ {F ∈ {(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} | setMax F x ≤ α}} := by
  rcases mem_iUnion₂.mp (biUnion_psiSet_ordInterval x ▸ mem_univ α) with ⟨k, hk, hα⟩
  let S : Set ℝ≥0 :=
    {μ Eᶜ | E ∈ {F ∈ {(upperTailSet x (j + 1))ᶜ | j ∈ psiSet x} | setMax F x ≤ α}}
  have hmax : setMax (upperTailSet x (k + 1))ᶜ x ≤ α :=
    (setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiSet hk)).trans_le
      (ordStat_le_of_mem_psiSet_of_mem_ordInterval hk hα)
  have hmem : μ ((upperTailSet x (k + 1))ᶜ)ᶜ ∈ S :=
    ⟨(upperTailSet x (k + 1))ᶜ, ⟨⟨k, hk, rfl⟩, hmax⟩, rfl⟩
  refine le_antisymm ((le_csInf_iff' ⟨_, hmem⟩).mpr ?_) ?_
  · rintro _ ⟨E, ⟨_, hE⟩, rfl⟩; exact μ.survivalFun_le_apply_compl_of_setMax_le hE
  · calc sInf S ≤ μ ((upperTailSet x (k + 1))ᶜ)ᶜ := csInf_le' hmem
      _ = μ (upperTailSet x (k + 1)) := by rw [compl_compl]
      _ = μ.survivalFun x α := (survivalFun_eq_of_mem_psiSet_of_mem_ordInterval μ hk hα).symm

/-- Representation of `μ.survivalFun x α` via `maxOn` on the `insert ∅` jump-chain collection. -/
theorem survivalFun_eq_genSurvivalFun_psiChain (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0)
    (α : ℝ≥0) :
    μ.survivalFun x α =
      (CondAggregationFamily.maxOn (insert ∅ {(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x})
        (Set.mem_insert ∅ _)).genSurvivalFun μ x α :=
  (genSurvivalFun_maxOn_eq_survivalFun μ x (Set.mem_insert ∅ _) (Set.subset_insert ∅ _) α).symm

end MaxOnCoincidence

/-! ### 2. Three-Point Conditioning-Collection Benchmark for Conditional Maximum -/

private lemma survivalFun_eq_two_step {ι : Type*} (μ : MonotoneMeasure ι) (x : ι → ℝ≥0)
    {a b c : ℝ≥0} (hab : a ≤ b) (h0 : ∀ α < a, μ {i | α < x i} = 1)
    (h1 : ∀ α, a ≤ α → α < b → μ {i | α < x i} = c)
    (h2 : ∀ α, b ≤ α → {i | α < x i} = ∅) (α : ℝ≥0) :
    μ.survivalFun x α =
      (Set.Ico 0 a).indicator 1 α + c * (Set.Ico a b).indicator 1 α := by
  rw [MonotoneMeasure.survivalFun_apply]
  rcases lt_or_ge α a with hαa | haα
  · have hm0 : α ∈ Set.Ico (0 : ℝ≥0) a := ⟨zero_le, hαa⟩
    have hn1 : α ∉ Set.Ico a b := fun h ↦ not_le_of_gt hαa h.1
    rw [h0 α hαa, indicator_of_mem hm0, indicator_of_notMem hn1]; simp
  · rcases lt_or_ge α b with hαb | hbα
    · have hn0 : α ∉ Set.Ico (0 : ℝ≥0) a := fun h ↦ not_lt_of_ge haα h.2
      have hm1 : α ∈ Set.Ico a b := ⟨haα, hαb⟩
      rw [h1 α haα hαb, indicator_of_notMem hn0, indicator_of_mem hm1]; simp
    · have hn0 : α ∉ Set.Ico (0 : ℝ≥0) a := fun h ↦ not_lt_of_ge (hab.trans hbα) h.2
      have hn1 : α ∉ Set.Ico a b := fun h ↦ not_lt_of_ge hbα h.2
      rw [h2 α hbα, MonotoneMeasure.apply_empty, indicator_of_notMem hn0,
        indicator_of_notMem hn1]; simp

private lemma monotone_one_peak_swap {b : ℝ≥0} (hb : 1 ≤ b) :
    Monotone ((![1, b, 1] : Fin 3 → ℝ≥0) ∘ Equiv.swap (1 : Fin 3) 2) :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i <;> simp [Equiv.swap_apply_def, hb]

private lemma psiSet_one_peak {b : ℝ≥0} (hb : 1 < b) :
    psiSet (![1, b, 1] : Fin 3 → ℝ≥0) = ({0, 2, 3} : Finset ℕ) := by
  rw [← permPsiSet_eq_psiSet (monotone_one_peak_swap hb.le)]; ext k
  simp only [mem_permPsiSet_iff, Finset.mem_insert, Finset.mem_singleton]
  rcases k with _ | _ | _ | _ | k
  · simp [permOrdStat_def, Equiv.swap_apply_def]
  · simp [permOrdStat_def, Equiv.swap_apply_def]
  · simp [permOrdStat_def, hb]
  · simp
  · omega

section Example34

/-- Normalized monotone set measure on `Fin 3` assigning `0` to `∅, {0}, {2}`, `1 / 2` to `{1}`
and every two-element subset `{0, 1}, {0, 2}, {1, 2}`, and `1` to `Set.univ`. -/
noncomputable def example34Measure : MonotoneMeasure (Fin 3) where
  toFun S := by
    classical
    exact if S.ncard = 0 then 0
      else if S.ncard = 1 then (if (1 : Fin 3) ∈ S then 1 / 2 else 0)
      else if S.ncard = 2 then 1 / 2 else 1
  empty' := by simp
  mono' S T hST := by
    classical
    dsimp only
    have hle : S.ncard ≤ T.ncard := Set.ncard_le_ncard hST T.toFinite
    have hT3 : T.ncard ≤ 3 :=
      (Set.ncard_le_ncard (subset_univ T) Set.univ.toFinite).trans_eq (by simp)
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hST_eq : S = T := Set.eq_of_subset_of_ncard_le hST heq.ge T.toFinite
      subst hST_eq; exact le_rfl
    · split_ifs <;> first
        | omega | exact le_rfl | exact zero_le
        | exact (div_le_one (by norm_num)).mpr (by norm_num)

/-- Pointwise evaluation formula for `example34Measure`. -/
lemma example34Measure_apply (S : Set (Fin 3)) [Decidable ((1 : Fin 3) ∈ S)] :
    example34Measure S =
      if S.ncard = 0 then 0
      else if S.ncard = 1 then (if (1 : Fin 3) ∈ S then 1 / 2 else 0)
      else if S.ncard = 2 then 1 / 2 else 1 := by
  change (if S.ncard = 0 then (0 : ℝ≥0)
    else if S.ncard = 1 then @ite ℝ≥0 ((1 : Fin 3) ∈ S) (Classical.propDecidable _) (1 / 2) 0
    else if S.ncard = 2 then 1 / 2 else 1) = _
  split_ifs <;> rfl

@[simp] lemma example34Measure_univ : example34Measure Set.univ = 1 := by
  classical rw [example34Measure_apply, show (Set.univ : Set (Fin 3)).ncard = 3 by simp]; norm_num

/-- `example34Measure` is normalized (`example34Measure Set.univ = 1`). -/
theorem isNormalized_example34Measure : example34Measure.IsNormalized := by
  rw [MonotoneMeasure.isNormalized_iff, example34Measure_univ]

@[simp] lemma example34Measure_singleton_one : example34Measure {1} = 1 / 2 := by
  classical rw [example34Measure_apply]; simp

/-- Three-component input vector `![1, 2, 1] : Fin 3 → ℝ≥0` accompanying `example34Measure`. -/
def example34Vec : Fin 3 → ℝ≥0 := ![1, 2, 1]

lemma example34Vec_def : example34Vec = ![1, 2, 1] := rfl
@[simp, grind =] lemma example34Vec_zero : example34Vec 0 = 1 := rfl
@[simp, grind =] lemma example34Vec_one : example34Vec 1 = 2 := rfl
@[simp, grind =] lemma example34Vec_two : example34Vec 2 = 1 := rfl

/-- Verification that `psiSet example34Vec = {0, 2, 3}`. -/
theorem psiSet_example34Vec : psiSet example34Vec = ({0, 2, 3} : Finset ℕ) :=
  psiSet_one_peak (by norm_num)

/-- The jump-chain collection `{(upperTailSet example34Vec (k + 1))ᶜ | k ∈ psiSet example34Vec}`
equals `{∅, {0, 2}, Set.univ}`. -/
theorem compl_upperTailSet_psiSet_example34Vec :
    {(upperTailSet example34Vec (k + 1))ᶜ | k ∈ psiSet example34Vec} =
      {∅, {(0 : Fin 3), 2}, Set.univ} := by
  rw [← compl_permUpperSet_psiSet_eq (x := example34Vec) (monotone_one_peak_swap (by norm_num)),
    psiSet_example34Vec]
  have hc0 : (permUpperSet (Equiv.swap (1 : Fin 3) 2) (0 + 1))ᶜ = ∅ := by simp
  have hc2 : (permUpperSet (Equiv.swap (1 : Fin 3) 2) (2 + 1))ᶜ = {(0 : Fin 3), 2} := by
    ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have hc3 : (permUpperSet (Equiv.swap (1 : Fin 3) 2) (3 + 1))ᶜ = Set.univ := by simp
  ext E
  simp only [Finset.mem_insert, Finset.mem_singleton, mem_insert_iff, mem_singleton_iff,
    mem_ofPred_eq, exists_eq_or_imp, exists_eq_left, hc0, hc2, hc3, eq_comm]

/-- `∅` belongs to the jump-chain conditioning collection of `example34Vec`. -/
lemma empty_mem_psiChain_example34Vec :
    ∅ ∈ {(upperTailSet example34Vec (k + 1))ᶜ | k ∈ psiSet example34Vec} := by
  rw [compl_upperTailSet_psiSet_example34Vec]; simp

/-- Explicit step-function formula for `example34Measure.survivalFun example34Vec`. -/
theorem example34Measure_survivalFun (α : ℝ≥0) :
    example34Measure.survivalFun example34Vec α =
      (Set.Ico 0 1).indicator 1 α + (1 / 2 : ℝ≥0) * (Set.Ico 1 2).indicator 1 α := by
  refine survivalFun_eq_two_step example34Measure example34Vec (by norm_num) ?_ ?_ ?_ α
  · intro t ht; have ht2 : t < 2 := ht.trans (by norm_num)
    rw [show {i : Fin 3 | t < example34Vec i} = Set.univ by ext i; fin_cases i <;> simp [ht, ht2],
      example34Measure_univ]
  · intro t h1t ht2
    rw [show {i : Fin 3 | t < example34Vec i} = {1} by
      ext i; fin_cases i <;> simp [not_lt.mpr h1t, ht2], example34Measure_singleton_one]
  · intro t h2t; ext i
    fin_cases i <;> simp [not_lt.mpr ((show (1 : ℝ≥0) ≤ 2 by norm_num).trans h2t), not_lt.mpr h2t]

/-- Coincidence of `maxOn` over `{(upperTailSet example34Vec (k + 1))ᶜ | k ∈ psiSet example34Vec}`
with `example34Measure.survivalFun example34Vec`. -/
theorem genSurvivalFun_maxOn_example34_eq_survivalFun (α : ℝ≥0) :
    (CondAggregationFamily.maxOn
        {(upperTailSet example34Vec (k + 1))ᶜ | k ∈ psiSet example34Vec}
        empty_mem_psiChain_example34Vec).genSurvivalFun example34Measure example34Vec α =
      example34Measure.survivalFun example34Vec α :=
  genSurvivalFun_maxOn_eq_survivalFun example34Measure example34Vec
    empty_mem_psiChain_example34Vec Subset.rfl α

/-- Explicit step-function formula `(Ico 0 1).indicator 1 α + (1 / 2) * (Ico 1 2).indicator 1 α`
for `(CondAggregationFamily.maxOn ...).genSurvivalFun example34Measure example34Vec`. -/
theorem genSurvivalFun_maxOn_example34 (α : ℝ≥0) :
    (CondAggregationFamily.maxOn
        {(upperTailSet example34Vec (k + 1))ᶜ | k ∈ psiSet example34Vec}
        empty_mem_psiChain_example34Vec).genSurvivalFun example34Measure example34Vec α =
      (Set.Ico 0 1).indicator 1 α + (1 / 2 : ℝ≥0) * (Set.Ico 1 2).indicator 1 α :=
  (genSurvivalFun_maxOn_example34_eq_survivalFun α).trans (example34Measure_survivalFun α)

end Example34

/-! ### 3. Conditions `(C1)`–`(C4)` for Conditional Maximum and General FCAs -/

section ConditionsC1ToC4

variable {n : ℕ} {𝒜 : CondAggregationFamily (Fin n)} {μ : MonotoneMeasure (Fin n)}
  {x : Fin n → ℝ≥0}

/-- Condition `(C2)` holds unconditionally for `CondAggregationFamily.maxOn ℰ hempty`. -/
theorem condC2_maxOn (ℰ : Set (Set (Fin n))) (hempty : ∅ ∈ ℰ) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) :
    condC2 (CondAggregationFamily.maxOn ℰ hempty) μ x := by
  rw [condC2_iff]; intro k hk E _ hlt; rw [CondAggregationFamily.maxOn_op] at hlt
  have hsub := (coe_setMax_lt_extOrdStat_succ_iff_subset_compl_upperTailSet_succ hk).mp hlt
  exact μ.apply_mono fun i hi hiE ↦ hsub hiE hi

/-- For any `k ∈ psiSet x`, `G = (upperTailSet x (k + 1))ᶜ` satisfies the `(C1)` aggregate and
complement-measure equalities for `CondAggregationFamily.maxOn ℰ hempty` regardless of `μ`. -/
theorem maxOn_compl_upperTailSet_witness (ℰ : Set (Set (Fin n))) (hempty : ∅ ∈ ℰ)
    (μ : MonotoneMeasure (Fin n)) {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ∈ psiSet x) :
    (CondAggregationFamily.maxOn ℰ hempty).op (upperTailSet x (k + 1))ᶜ x = ordStat x k ∧
      μ ((upperTailSet x (k + 1))ᶜ)ᶜ = μ (upperTailSet x (k + 1)) :=
  ⟨by rw [CondAggregationFamily.maxOn_op,
        setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiSet hk)],
    by rw [compl_compl]⟩

/-- If `{(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} ⊆ ℰ`, `CondAggregationFamily.maxOn ℰ hempty`
satisfies `(C1)` witnessed by `G_k = (upperTailSet x (k + 1))ᶜ`. -/
theorem condC1_maxOn_of_subset {ℰ : Set (Set (Fin n))} (hempty : ∅ ∈ ℰ)
    (μ : MonotoneMeasure (Fin n)) {x : Fin n → ℝ≥0}
    (hℰ : {(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} ⊆ ℰ) :
    condC1 (CondAggregationFamily.maxOn ℰ hempty) μ x := by
  rw [condC1_iff]
  exact fun k hk ↦ ⟨(upperTailSet x (k + 1))ᶜ, hℰ ⟨k, hk, rfl⟩,
    maxOn_compl_upperTailSet_witness ℰ hempty μ hk⟩

/-- Condition `(C2)` holds trivially at the top jump index `k = n` since
`upperTailSet x (n + 1) = ∅`. -/
theorem condC2_at_top (𝒜 : CondAggregationFamily (Fin n)) (μ : MonotoneMeasure (Fin n))
    (x : Fin n → ℝ≥0) (E : Set (Fin n)) :
    E ∈ 𝒜.sets → (𝒜.op E x : ℝ≥0∞) < extOrdStat x (n + 1) →
      μ (upperTailSet x (n + 1)) ≤ μ Eᶜ := by
  intro _ _
  rw [upperTailSet_succ_self, MonotoneMeasure.apply_empty]
  exact zero_le

/-- At the minimal jump index `k = (psiSet x).min' (psiSet_nonempty x)`, the empty set `G = ∅`
satisfies the `(C1)` equalities for `𝒜`, `μ`, and `x` if and only if
`μ Set.univ = μ (upperTailSet x ((psiSet x).min' (psiSet_nonempty x) + 1))`. -/
theorem condC1_at_min_psiSet_empty_iff (𝒜 : CondAggregationFamily (Fin n))
    (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    (𝒜.op ∅ x = ordStat x ((psiSet x).min' (psiSet_nonempty x)) ∧
        μ (∅ : Set (Fin n))ᶜ = μ (upperTailSet x ((psiSet x).min' (psiSet_nonempty x) + 1))) ↔
      μ Set.univ = μ (upperTailSet x ((psiSet x).min' (psiSet_nonempty x) + 1)) := by
  rw [𝒜.op_empty, ordStat_min'_psiSet_eq_zero, compl_empty, eq_self_iff_true, true_and]

/-- Sharp positive-coordinate repair for `(C1)` at `k = (psiSet x).min' (psiSet_nonempty x)`:
whenever every coordinate of `x` is strictly positive, `G = ∅` witnesses `(C1)` at the minimal
jump index for every FCA `𝒜` and monotone set measure `μ`. -/
theorem condC1_at_min_psiSet_of_pos (𝒜 : CondAggregationFamily (Fin n))
    (μ : MonotoneMeasure (Fin n)) {x : Fin n → ℝ≥0} (hx : ∀ i, 0 < x i) :
    𝒜.op ∅ x = ordStat x ((psiSet x).min' (psiSet_nonempty x)) ∧
      μ (∅ : Set (Fin n))ᶜ = μ (upperTailSet x ((psiSet x).min' (psiSet_nonempty x) + 1)) := by
  rw [condC1_at_min_psiSet_empty_iff, min'_psiSet_eq_zero_iff.mpr hx, zero_add, upperTailSet_one]

/-- Counterexample showing that `G = ∅` need not witness `(C1)` at `k = min (psiSet x)` when `x`
has a zero coordinate, even for a normalized, positive, strictly monotone set measure on `Fin 2`.
-/
theorem not_condC1_at_min_psiSet_empty_witness :
    let x : Fin 2 → ℝ≥0 := ![0, 1]
    let μ : MonotoneMeasure (Fin 2) := MonotoneMeasure.normalizedBinary 2
    μ.IsNormalized ∧ μ.IsPositive ∧ μ.IsStrictlyMonotoneOn Set.univ ∧
      μ (∅ : Set (Fin 2))ᶜ ≠ μ (upperTailSet x ((psiSet x).min' (psiSet_nonempty x) + 1)) := by
  intro x μ
  have hnorm : μ.IsNormalized := MonotoneMeasure.isNormalized_normalizedBinary 2
  have hstrict : μ.IsStrictlyMonotoneOn Set.univ :=
    MonotoneMeasure.isStrictlyMonotoneOn_univ_normalizedBinary 2
  refine ⟨hnorm, hnorm.isPositive, hstrict, ?_⟩
  have hm0 : (psiSet x).min' (psiSet_nonempty x) ≠ 0 := fun h ↦
    lt_irrefl (0 : ℝ≥0) (min'_psiSet_eq_zero_iff.mp h 0)
  have hm_le : (psiSet x).min' (psiSet_nonempty x) ≤ 2 := le_of_mem_psiSet (Finset.min'_mem _ _)
  have hsub : upperTailSet x ((psiSet x).min' (psiSet_nonempty x) + 1) ⊂ Set.univ :=
    upperTailSet_one x ▸ upperTailSet_ssubset_of_lt x (Nat.pos_of_ne_zero hm0) hm_le
  rw [compl_empty]
  exact (hstrict.lt_of_ssubset (mem_univ _) (mem_univ _) hsub).ne'

/-- Counterexample showing that `(C1)` at `k = min (psiSet x)` does not hold trivially for an
arbitrary FCA on `Fin 2` when `x` has a zero coordinate. -/
theorem not_condC1_at_min_psiSet_trivial :
    let x : Fin 2 → ℝ≥0 := ![0, 1]
    let μ : MonotoneMeasure (Fin 2) := MonotoneMeasure.normalizedBinary 2
    let 𝒜 : CondAggregationFamily (Fin 2) :=
      CondAggregationFamily.maxOn ({∅, Set.univ} : Set (Set (Fin 2))) (Set.mem_insert ∅ _)
    μ.IsNormalized ∧ μ.IsPositive ∧
      ¬ ∃ G ∈ 𝒜.sets,
          𝒜.op G x = ordStat x ((psiSet x).min' (psiSet_nonempty x)) ∧
          μ Gᶜ = μ (upperTailSet x ((psiSet x).min' (psiSet_nonempty x) + 1)) := by
  intro x μ 𝒜
  rcases not_condC1_at_min_psiSet_empty_witness with ⟨hnorm, hpos, _, hne⟩
  refine ⟨hnorm, hpos, fun ⟨G, hG, hop, hmu⟩ ↦ ?_⟩
  rw [CondAggregationFamily.maxOn_sets, mem_insert_iff, mem_singleton_iff] at hG
  rcases hG with rfl | rfl
  · exact hne hmu
  · rw [CondAggregationFamily.maxOn_op, ordStat_min'_psiSet_eq_zero] at hop
    have h1 : x 1 ≤ setMax Set.univ x := le_setMax (mem_univ (1 : Fin 2))
    simp [x, hop] at h1

/-- If `(C1)` holds, then `𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α` for every `α : ℝ≥0`. -/
theorem genSurvivalFun_le_survivalFun_of_condC1 (hC1 : condC1 𝒜 μ x) (α : ℝ≥0) :
    𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α := by
  rcases mem_iUnion₂.mp (biUnion_psiSet_ordInterval x ▸ mem_univ α) with ⟨k, hk, hα⟩
  rcases condC1_iff.mp hC1 k hk with ⟨G, hG, hop, hmu⟩
  calc 𝒜.genSurvivalFun μ x α
      ≤ 𝒜.genSurvivalFun μ x (ordStat x k) :=
        𝒜.genSurvivalFun_antitone μ x (ordStat_le_of_mem_psiSet_of_mem_ordInterval hk hα)
    _ ≤ μ Gᶜ := 𝒜.genSurvivalFun_le_of_op_le μ hG hop.le
    _ = μ (upperTailSet x (k + 1)) := hmu
    _ = μ.survivalFun x α := (survivalFun_eq_of_mem_psiSet_of_mem_ordInterval μ hk hα).symm

/-- Condition `(C2)` holds iff `μ.survivalFun x α ≤ 𝒜.genSurvivalFun μ x α` for all `α : ℝ≥0`. -/
theorem condC2_iff_survivalFun_le_genSurvivalFun :
    condC2 𝒜 μ x ↔ ∀ α, μ.survivalFun x α ≤ 𝒜.genSurvivalFun μ x α := by
  rw [condC2_iff]
  refine ⟨fun hC2 α ↦ ?_, fun hle k hk E hE hlt ↦ ?_⟩
  · rcases mem_iUnion₂.mp (biUnion_psiSet_ordInterval x ▸ mem_univ α) with ⟨k, hk, hα⟩
    rw [survivalFun_eq_of_mem_psiSet_of_mem_ordInterval μ hk hα,
      CondAggregationFamily.le_genSurvivalFun_iff]
    exact fun E hE hop ↦
      hC2 k hk E hE ((ENNReal.coe_le_coe.mpr hop).trans_lt (mem_ordInterval_iff.mp hα).2)
  · let α : ℝ≥0 := max (ordStat x k) (𝒜.op E x)
    have hα : α ∈ ordInterval x k := by
      rw [mem_ordInterval_iff, extOrdStat_of_le x (le_of_mem_psiSet hk), ENNReal.coe_max]
      exact ⟨le_max_left _ _, max_lt
        (extOrdStat_of_le x (le_of_mem_psiSet hk) ▸ extOrdStat_lt_succ_of_mem_psiSet hk) hlt⟩
    calc μ (upperTailSet x (k + 1))
        = μ.survivalFun x α := (survivalFun_eq_of_mem_psiSet_of_mem_ordInterval μ hk hα).symm
      _ ≤ 𝒜.genSurvivalFun μ x α := hle α
      _ ≤ μ Eᶜ := 𝒜.genSurvivalFun_le_of_op_le μ hE (le_max_right _ _)

/-- If both `(C1)` and `(C2)` hold, then `𝒜.genSurvivalFun μ x α = μ.survivalFun x α`. -/
theorem genSurvivalFun_eq_survivalFun_of_condC1_of_condC2 (hC1 : condC1 𝒜 μ x)
    (hC2 : condC2 𝒜 μ x) (α : ℝ≥0) :
    𝒜.genSurvivalFun μ x α = μ.survivalFun x α :=
  le_antisymm (genSurvivalFun_le_survivalFun_of_condC1 hC1 α)
    (condC2_iff_survivalFun_le_genSurvivalFun.mp hC2 α)

private lemma condC3_of_condC4 (hC4 : condC4 𝒜 μ x) : condC3 𝒜 μ x := by
  rw [condC4_iff] at hC4; rw [condC3_iff]
  exact fun k hk ↦ (hC4 k hk).imp fun _ ⟨hF, hop, hmu⟩ ↦ ⟨hF, hop, hmu.le⟩

/-- Condition `(C3)` holds iff `𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α` for all `α : ℝ≥0`. -/
theorem condC3_iff_genSurvivalFun_le_survivalFun :
    condC3 𝒜 μ x ↔ ∀ α, 𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α := by
  rw [condC3_iff]
  refine ⟨fun hC3 α ↦ ?_, fun hle k hk ↦ ?_⟩
  · rcases mem_iUnion₂.mp (biUnion_psiSet_ordInterval x ▸ mem_univ α) with ⟨k, hk, hα⟩
    rcases hC3 k hk with ⟨F, hF, hop, hmu⟩
    have hα_ge : ordStat x k ≤ α := ordStat_le_of_mem_psiSet_of_mem_ordInterval hk hα
    calc 𝒜.genSurvivalFun μ x α
        ≤ μ Fᶜ := 𝒜.genSurvivalFun_le_of_op_le μ hF (hop.trans hα_ge)
      _ ≤ μ (upperTailSet x (k + 1)) := hmu
      _ = μ.survivalFun x α := (survivalFun_eq_of_mem_psiSet_of_mem_ordInterval μ hk hα).symm
  · rw [← CondAggregationFamily.genSurvivalFun_le_iff, ← survivalFun_ordStat_of_mem_psiSet μ hk]
    exact hle (ordStat x k)

/-- Under condition `(C2)`, conditions `(C3)` and `(C4)` are equivalent. -/
theorem condC3_iff_condC4_of_condC2 (hC2 : condC2 𝒜 μ x) :
    condC3 𝒜 μ x ↔ condC4 𝒜 μ x := by
  refine ⟨fun hC3 ↦ ?_, condC3_of_condC4⟩
  rw [condC2_iff] at hC2; rw [condC3_iff] at hC3; rw [condC4_iff]; intro k hk
  rcases hC3 k hk with ⟨F, hF, hop, hmu_le⟩
  have hlt : (𝒜.op F x : ℝ≥0∞) < extOrdStat x (k + 1) :=
    (ENNReal.coe_le_coe.mpr hop).trans_lt
      (extOrdStat_of_le x (le_of_mem_psiSet hk) ▸ extOrdStat_lt_succ_of_mem_psiSet hk)
  exact ⟨F, hF, hop, le_antisymm hmu_le (hC2 k hk F hF hlt)⟩

/-- Necessary and sufficient criterion for survival coincidence via `(C2)` and `(C3)`. -/
theorem condC2_and_condC3_iff_genSurvivalFun_eq_survivalFun :
    condC2 𝒜 μ x ∧ condC3 𝒜 μ x ↔ ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [condC2_iff_survivalFun_le_genSurvivalFun, condC3_iff_genSurvivalFun_le_survivalFun]
  exact ⟨fun ⟨h2, h3⟩ α ↦ le_antisymm (h3 α) (h2 α),
    fun heq ↦ ⟨fun α ↦ (heq α).ge, fun α ↦ (heq α).le⟩⟩

/-- Necessary and sufficient criterion for survival coincidence via `(C2)` and `(C4)`. -/
theorem condC2_and_condC4_iff_genSurvivalFun_eq_survivalFun :
    condC2 𝒜 μ x ∧ condC4 𝒜 μ x ↔ ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [← and_congr_right condC3_iff_condC4_of_condC2,
    condC2_and_condC3_iff_genSurvivalFun_eq_survivalFun]

end ConditionsC1ToC4

/-! ### 4. Conditional-Sum Benchmarks for Sufficiency and Non-Necessity of `(C1) ∧ (C2)` -/

section SumExamples

private lemma condC2_sum {n : ℕ} (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) :
    condC2 (CondAggregationFamily.sum (Fin n)) μ x := by
  rw [condC2_iff]; intro k hk E _ hlt
  have hmax_lt : (setMax E x : ℝ≥0∞) < extOrdStat x (k + 1) :=
    (ENNReal.coe_le_coe.mpr (CondAggregationFamily.setMax_le_sum_op E x)).trans_lt hlt
  have hsub := (coe_setMax_lt_extOrdStat_succ_iff_subset_compl_upperTailSet_succ hk).mp hmax_lt
  exact μ.apply_mono fun i hi hiE ↦ hsub hiE hi

/-- Normalized monotone set measure on `Fin 3` assigning `0` to `∅, {0}, {2}, {0, 2}`, `1 / 2` to
`{1}, {0, 1}`, `7 / 10` to `{1, 2}`, and `1` to `Set.univ`. -/
noncomputable def exampleSCMeasure : MonotoneMeasure (Fin 3) where
  toFun E := by
    classical
    exact if (1 : Fin 3) ∈ E then
      if (2 : Fin 3) ∈ E then if (0 : Fin 3) ∈ E then 1 else 7 / 10 else 1 / 2
    else 0
  empty' := by simp
  mono' E F hEF := by
    classical
    dsimp only; split_ifs with h1E h2E h0E h1F h2F h0F
    all_goals try exact False.elim (by tauto)
    all_goals try exact le_rfl
    all_goals try exact zero_le
    all_goals rw [← NNReal.coe_le_coe]; push_cast; norm_num

/-- Pointwise evaluation formula for `exampleSCMeasure`. -/
lemma exampleSCMeasure_apply (E : Set (Fin 3)) [DecidablePred (· ∈ E)] :
    exampleSCMeasure E =
      if (1 : Fin 3) ∈ E then
        if (2 : Fin 3) ∈ E then if (0 : Fin 3) ∈ E then 1 else 7 / 10 else 1 / 2
      else 0 := by
  change @ite ℝ≥0 ((1 : Fin 3) ∈ E) (Classical.propDecidable _) _ 0 = _
  refine ite_congr rfl (fun _ ↦ ?_) (fun _ ↦ rfl)
  exact ite_congr rfl (fun _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)) (fun _ ↦ rfl)

lemma exampleSCMeasure_of_notMem_one {E : Set (Fin 3)} (h : (1 : Fin 3) ∉ E) :
    exampleSCMeasure E = 0 := by classical rw [exampleSCMeasure_apply]; simp [h]

@[simp] lemma exampleSCMeasure_univ : exampleSCMeasure Set.univ = 1 := by
  classical rw [exampleSCMeasure_apply]; simp

/-- `exampleSCMeasure` is normalized (`exampleSCMeasure Set.univ = 1`). -/
theorem isNormalized_exampleSCMeasure : exampleSCMeasure.IsNormalized := by
  rw [MonotoneMeasure.isNormalized_iff, exampleSCMeasure_univ]

@[simp] lemma exampleSCMeasure_singleton_one : exampleSCMeasure {1} = 1 / 2 := by
  classical rw [exampleSCMeasure_apply]; simp
@[simp] lemma exampleSCMeasure_pair_zero_one : exampleSCMeasure {0, 1} = 1 / 2 := by
  classical rw [exampleSCMeasure_apply]; simp
@[simp] lemma exampleSCMeasure_pair_zero_two : exampleSCMeasure {0, 2} = 0 :=
  exampleSCMeasure_of_notMem_one (by decide)

/-- Three-component input vector `![1, 3, 1] : Fin 3 → ℝ≥0` accompanying `exampleSCMeasure`. -/
def exampleSCVec : Fin 3 → ℝ≥0 := ![1, 3, 1]

lemma exampleSCVec_def : exampleSCVec = ![1, 3, 1] := rfl
@[simp, grind =] lemma exampleSCVec_zero : exampleSCVec 0 = 1 := rfl
@[simp, grind =] lemma exampleSCVec_one : exampleSCVec 1 = 3 := rfl
@[simp, grind =] lemma exampleSCVec_two : exampleSCVec 2 = 1 := rfl

/-- Verification that `psiSet exampleSCVec = {0, 2, 3}`. -/
theorem psiSet_exampleSCVec : psiSet exampleSCVec = ({0, 2, 3} : Finset ℕ) :=
  psiSet_one_peak (by norm_num)

private lemma upperTailSet_three_exampleSCVec :
    upperTailSet exampleSCVec 3 = {(1 : Fin 3)} := by
  rw [← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet (x := exampleSCVec)
    (monotone_one_peak_swap (by norm_num)) (by rw [psiSet_exampleSCVec]; simp)]
  ext i; fin_cases i <;> simp [Equiv.swap_apply_def]

/-- Explicit verification of the `(C1)` witness sets `G_0 = ∅`, `G_2 = {2}`, and `G_3 = {1}` for
`CondAggregationFamily.sum (Fin 3)`, `exampleSCMeasure`, and `exampleSCVec`. -/
theorem exampleSC_condC1_witnesses :
    ((CondAggregationFamily.sum (Fin 3)).op ∅ exampleSCVec = ordStat exampleSCVec 0 ∧
        exampleSCMeasure (∅ : Set (Fin 3))ᶜ = exampleSCMeasure (upperTailSet exampleSCVec 1)) ∧
      ((CondAggregationFamily.sum (Fin 3)).op {(2 : Fin 3)} exampleSCVec =
          ordStat exampleSCVec 2 ∧
        exampleSCMeasure ({(2 : Fin 3)} : Set (Fin 3))ᶜ =
          exampleSCMeasure (upperTailSet exampleSCVec 3)) ∧
      ((CondAggregationFamily.sum (Fin 3)).op {(1 : Fin 3)} exampleSCVec =
          ordStat exampleSCVec 3 ∧
        exampleSCMeasure ({(1 : Fin 3)} : Set (Fin 3))ᶜ =
          exampleSCMeasure (upperTailSet exampleSCVec 4)) := by
  have hord2 : ordStat exampleSCVec 2 = 1 :=
    (ordStat_eq_of_monotone (x := exampleSCVec) (monotone_one_peak_swap (by norm_num))
      ⟨1, by omega⟩).trans (by simp)
  have hord3 : ordStat exampleSCVec 3 = 3 :=
    (ordStat_eq_of_monotone (x := exampleSCVec) (monotone_one_peak_swap (by norm_num))
      ⟨2, by omega⟩).trans (by simp)
  have hc2 : ({(2 : Fin 3)} : Set (Fin 3))ᶜ = {0, 1} := by ext i; fin_cases i <;> decide
  have hc1 : ({(1 : Fin 3)} : Set (Fin 3))ᶜ = {0, 2} := by ext i; fin_cases i <;> decide
  refine ⟨⟨by simp, by simp⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [CondAggregationFamily.sum_op_singleton, hord2, exampleSCVec_two]
  · rw [hc2, upperTailSet_three_exampleSCVec, exampleSCMeasure_pair_zero_one,
      exampleSCMeasure_singleton_one]
  · rw [CondAggregationFamily.sum_op_singleton, hord3, exampleSCVec_one]
  · rw [hc1, upperTailSet_succ_self, exampleSCMeasure_pair_zero_two, MonotoneMeasure.apply_empty]

/-- Condition `(C1)` holds for `CondAggregationFamily.sum (Fin 3)`, `exampleSCMeasure`, and
`exampleSCVec`. -/
theorem condC1_sum_exampleSC :
    condC1 (CondAggregationFamily.sum (Fin 3)) exampleSCMeasure exampleSCVec := by
  rcases exampleSC_condC1_witnesses with ⟨hw0, hw2, hw3⟩
  rw [condC1_iff, psiSet_exampleSCVec]; intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact ⟨∅, mem_univ _, hw0⟩
  · exact ⟨{(2 : Fin 3)}, mem_univ _, hw2⟩
  · exact ⟨{(1 : Fin 3)}, mem_univ _, hw3⟩

/-- Condition `(C2)` holds for `CondAggregationFamily.sum (Fin 3)`, `exampleSCMeasure`, and
`exampleSCVec`. -/
theorem condC2_sum_exampleSC :
    condC2 (CondAggregationFamily.sum (Fin 3)) exampleSCMeasure exampleSCVec :=
  condC2_sum exampleSCMeasure exampleSCVec

/-- Explicit step-function formula for `exampleSCMeasure.survivalFun exampleSCVec`. -/
theorem exampleSCMeasure_survivalFun (α : ℝ≥0) :
    exampleSCMeasure.survivalFun exampleSCVec α =
      (Set.Ico 0 1).indicator 1 α + (1 / 2 : ℝ≥0) * (Set.Ico 1 3).indicator 1 α := by
  refine survivalFun_eq_two_step exampleSCMeasure exampleSCVec (by norm_num) ?_ ?_ ?_ α
  · intro t ht; have ht3 : t < 3 := ht.trans (by norm_num)
    rw [show {i : Fin 3 | t < exampleSCVec i} = Set.univ by ext i; fin_cases i <;> simp [ht, ht3],
      exampleSCMeasure_univ]
  · intro t h1t ht3
    rw [show {i : Fin 3 | t < exampleSCVec i} = {1} by
      ext i; fin_cases i <;> simp [not_lt.mpr h1t, ht3], exampleSCMeasure_singleton_one]
  · intro t h3t; ext i
    fin_cases i <;> simp [not_lt.mpr ((show (1 : ℝ≥0) ≤ 3 by norm_num).trans h3t), not_lt.mpr h3t]

/-- Coincidence of `(CondAggregationFamily.sum (Fin 3)).genSurvivalFun` and `survivalFun` for
`exampleSCMeasure` and `exampleSCVec`. -/
theorem genSurvivalFun_sum_exampleSC_eq_survivalFun (α : ℝ≥0) :
    (CondAggregationFamily.sum (Fin 3)).genSurvivalFun exampleSCMeasure exampleSCVec α =
      exampleSCMeasure.survivalFun exampleSCVec α :=
  genSurvivalFun_eq_survivalFun_of_condC1_of_condC2 condC1_sum_exampleSC condC2_sum_exampleSC α

/-- Explicit step-function formula `(Ico 0 1).indicator 1 α + (1 / 2) * (Ico 1 3).indicator 1 α`
for `(CondAggregationFamily.sum (Fin 3)).genSurvivalFun exampleSCMeasure exampleSCVec`. -/
theorem genSurvivalFun_sum_exampleSC (α : ℝ≥0) :
    (CondAggregationFamily.sum (Fin 3)).genSurvivalFun exampleSCMeasure exampleSCVec α =
      (Set.Ico 0 1).indicator 1 α + (1 / 2 : ℝ≥0) * (Set.Ico 1 3).indicator 1 α :=
  (genSurvivalFun_sum_exampleSC_eq_survivalFun α).trans (exampleSCMeasure_survivalFun α)

/-- Although `(C1)` and `(C2)` hold for `exampleSCMeasure` and `exampleSCVec`, `sum` strictly
exceeds `setMax` on `(upperTailSet exampleSCVec 3)ᶜ = {0, 2}` (`2 ≠ 1`). -/
theorem sum_op_compl_upperTailSet_ne_setMax_exampleSC :
    (CondAggregationFamily.sum (Fin 3)).op (upperTailSet exampleSCVec 3)ᶜ exampleSCVec ≠
      setMax (upperTailSet exampleSCVec 3)ᶜ exampleSCVec := by
  have hc : (upperTailSet exampleSCVec 3)ᶜ = {(0 : Fin 3), 2} := by
    rw [upperTailSet_three_exampleSCVec]; ext i; fin_cases i <;> decide
  have hsum : (CondAggregationFamily.sum (Fin 3)).op {(0 : Fin 3), 2} exampleSCVec = 2 := by
    rw [CondAggregationFamily.sum_op, Fin.sum_univ_three]
    norm_num [Set.indicator_of_mem, Set.indicator_of_notMem]
  have hmax : setMax (upperTailSet exampleSCVec 3)ᶜ exampleSCVec = 1 := by
    rw [setMax_compl_upperTailSet_eq_ordStat exampleSCVec (by omega)]
    exact (ordStat_eq_of_monotone (x := exampleSCVec) (monotone_one_peak_swap (by norm_num))
      ⟨1, by omega⟩).trans (by simp)
  rw [hmax, hc, hsum]; norm_num

/-- Explicit step-function formula for `example38Measure.survivalFun example38Vec`. -/
theorem example38Measure_survivalFun (α : ℝ≥0) :
    example38Measure.survivalFun example38Vec α =
      (Set.Ico 0 2).indicator 1 α + (7 / 10 : ℝ≥0) * (Set.Ico 2 4).indicator 1 α := by
  refine survivalFun_eq_two_step example38Measure example38Vec (by norm_num) ?_ ?_ ?_ α
  · intro t ht; have ht3 : t < 3 := ht.trans (by norm_num)
    have ht4 : t < 4 := ht.trans (by norm_num)
    rw [show {i : Fin 3 | t < example38Vec i} = Set.univ by
      ext i; fin_cases i <;> simp [ht, ht3, ht4], example38Measure_univ]
  · intro t h2t ht4; rcases lt_or_ge t 3 with ht3 | h3t
    · rw [show {i : Fin 3 | t < example38Vec i} = {1, 2} by
        ext i; fin_cases i <;> simp [not_lt.mpr h2t, ht3, ht4], example38Measure_pair_one_two]
    · rw [show {i : Fin 3 | t < example38Vec i} = {2} by
        ext i; fin_cases i <;> simp [not_lt.mpr h2t, not_lt.mpr h3t, ht4],
        example38Measure_singleton_two]
  · intro t h4t; ext i
    fin_cases i <;> simp [not_lt.mpr ((show (2 : ℝ≥0) ≤ 4 by norm_num).trans h4t),
      not_lt.mpr ((show (3 : ℝ≥0) ≤ 4 by norm_num).trans h4t), not_lt.mpr h4t]

/-- For `example38Measure` and `example38Vec = ![2, 3, 4]`, `sum (Fin 3)` has generalized
survival function identical to `example38Measure.survivalFun example38Vec`. -/
theorem genSurvivalFun_sum_example38_eq_survivalFun (α : ℝ≥0) :
    (CondAggregationFamily.sum (Fin 3)).genSurvivalFun example38Measure example38Vec α =
      example38Measure.survivalFun example38Vec α := by
  refine condC2_and_condC3_iff_genSurvivalFun_eq_survivalFun.mp
    ⟨condC2_sum example38Measure example38Vec, ?_⟩ α
  rw [condC3_iff, psiSet_example38Vec]; intro k hk
  have hmono : Monotone (example38Vec ∘ Equiv.refl (Fin 3)) := monotone_example38Vec
  have hc0 : ({(0 : Fin 3)} : Set (Fin 3))ᶜ = {1, 2} := by ext i; fin_cases i <;> decide
  have hc2 : ({(2 : Fin 3)} : Set (Fin 3))ᶜ = {0, 1} := by ext i; fin_cases i <;> decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨∅, mem_univ _, by simp, by simp⟩
  · refine ⟨{0}, mem_univ _, ?_, ?_⟩
    · rw [CondAggregationFamily.sum_op_singleton, ordStat_eq_of_monotone hmono ⟨0, by omega⟩]
      exact le_rfl
    · rw [hc0, ← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hmono
        (by rw [psiSet_example38Vec]; simp), show permUpperSet (Equiv.refl (Fin 3)) 2 = {1, 2} by
          ext i; fin_cases i <;> simp]
  · refine ⟨{0}, mem_univ _, ?_, ?_⟩
    · rw [CondAggregationFamily.sum_op_singleton, ordStat_eq_of_monotone hmono ⟨1, by omega⟩]
      norm_num
    · rw [hc0, ← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hmono
        (by rw [psiSet_example38Vec]; simp),
        show permUpperSet (Equiv.refl (Fin 3)) 3 = {2} by ext i; fin_cases i <;> simp,
        example38Measure_pair_one_two, example38Measure_singleton_two]
  · refine ⟨{2}, mem_univ _, ?_, ?_⟩
    · rw [CondAggregationFamily.sum_op_singleton, ordStat_eq_of_monotone hmono ⟨2, by omega⟩]
      exact le_rfl
    · simp [hc2]

/-- Explicit step-function formula `(Ico 0 2).indicator 1 α + (7 / 10) * (Ico 2 4).indicator 1 α`
for `(CondAggregationFamily.sum (Fin 3)).genSurvivalFun example38Measure example38Vec`. -/
theorem genSurvivalFun_sum_example38 (α : ℝ≥0) :
    (CondAggregationFamily.sum (Fin 3)).genSurvivalFun example38Measure example38Vec α =
      (Set.Ico 0 2).indicator 1 α + (7 / 10 : ℝ≥0) * (Set.Ico 2 4).indicator 1 α :=
  (genSurvivalFun_sum_example38_eq_survivalFun α).trans (example38Measure_survivalFun α)

/-- Condition `(C1)` fails for `CondAggregationFamily.sum (Fin 3)`, `example38Measure`, and
`example38Vec = ![2, 3, 4]` at `k = 2`, proving that `(C1) ∧ (C2)` is not necessary. -/
theorem not_condC1_sum_example38 :
    ¬ condC1 (CondAggregationFamily.sum (Fin 3)) example38Measure example38Vec := by
  rw [condC1_iff]; intro hC1
  have hmono : Monotone (example38Vec ∘ Equiv.refl (Fin 3)) := monotone_example38Vec
  have h2_mem : 2 ∈ psiSet example38Vec := by rw [psiSet_example38Vec]; simp
  rcases hC1 2 h2_mem with ⟨G, _, hop, hmu⟩
  have hord2 : ordStat example38Vec 2 = 3 :=
    (ordStat_eq_of_monotone hmono ⟨1, by omega⟩).trans rfl
  have hu3 : upperTailSet example38Vec 3 = {(2 : Fin 3)} := by
    rw [← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hmono h2_mem]
    ext i; fin_cases i <;> simp
  rw [CondAggregationFamily.sum_op, Fin.sum_univ_three, hord2] at hop
  have hG_eq : G = {(1 : Fin 3)} := by
    by_cases h0 : (0 : Fin 3) ∈ G <;> by_cases h1 : (1 : Fin 3) ∈ G <;>
      by_cases h2 : (2 : Fin 3) ∈ G
    all_goals simp only [h0, h1, h2, not_false_eq_true, indicator_of_mem, indicator_of_notMem,
      example38Vec_zero, example38Vec_one, example38Vec_two] at hop; norm_num at hop
    ext i; fin_cases i <;> simp [h0, h1, h2]
  have hc1 : ({(1 : Fin 3)} : Set (Fin 3))ᶜ = {0, 2} := by ext i; fin_cases i <;> decide
  rw [hG_eq, hc1, hu3, example38Measure_pair_zero_two, example38Measure_singleton_two] at hmu
  exact absurd (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hmu) (by push_cast; norm_num)

end SumExamples

/-! ### 5. Unreduced Order-Statistic Conditions and Tie Sharpness -/

section UnreducedConditions

variable {n : ℕ} {𝒜 : CondAggregationFamily (Fin n)} {μ : MonotoneMeasure (Fin n)}
  {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)}

/-- Along any sorting permutation `σ` of `x`, `permCondC1Tilde σ 𝒜 μ x` implies `condC1 𝒜 μ x`. -/
theorem condC1_of_permCondC1Tilde (hσ : Monotone (x ∘ σ)) (h : permCondC1Tilde σ 𝒜 μ x) :
    condC1 𝒜 μ x := by
  rw [permCondC1Tilde_iff] at h; rw [condC1_iff]; intro k hk
  rcases h k (le_of_mem_psiSet hk) with ⟨G, hG, hop, hmu⟩
  rw [permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk] at hmu
  exact ⟨G, hG, hop, hmu⟩

/-- Along any sorting permutation `σ` of `x`, `permCondC1Tilde σ 𝒜 μ x` implies
`𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α` for every `α : ℝ≥0`. -/
theorem genSurvivalFun_le_survivalFun_of_permCondC1Tilde (hσ : Monotone (x ∘ σ))
    (h : permCondC1Tilde σ 𝒜 μ x) (α : ℝ≥0) :
    𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α :=
  genSurvivalFun_le_survivalFun_of_condC1 (condC1_of_permCondC1Tilde hσ h) α

/-- Under `condC1Tilde 𝒜 μ x`, `𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α` for all `α`. -/
theorem genSurvivalFun_le_survivalFun_of_condC1Tilde (h : condC1Tilde 𝒜 μ x) (α : ℝ≥0) :
    𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α :=
  genSurvivalFun_le_survivalFun_of_permCondC1Tilde (Tuple.monotone_sort x)
    ((condC1Tilde_def 𝒜 μ x).mp h) α

/-- Along any sorting permutation `σ` of `x`, `permCondC2Tilde σ 𝒜 μ x` holds if and only if
`μ.survivalFun x α ≤ 𝒜.genSurvivalFun μ x α` for every `α : ℝ≥0`. -/
theorem permCondC2Tilde_iff_survivalFun_le_genSurvivalFun (hσ : Monotone (x ∘ σ)) :
    permCondC2Tilde σ 𝒜 μ x ↔ ∀ α, μ.survivalFun x α ≤ 𝒜.genSurvivalFun μ x α := by
  rw [← condC2_iff_survivalFun_le_genSurvivalFun, permCondC2Tilde_iff]
  refine ⟨fun h ↦ condC2_iff.mpr fun k hk E hE hlt ↦ ?_, fun hC2 i _ E hE hlt ↦ ?_⟩
  · rw [← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk]
    exact h k (le_of_mem_psiSet hk) E hE hlt
  · have hle := condC2_iff_survivalFun_le_genSurvivalFun.mp hC2 (𝒜.op E x)
    have hsub : permUpperSet σ (i + 1) ⊆ {j : Fin n | 𝒜.op E x < x j} := by
      intro j hj; rw [permUpperSet_succ_eq, mem_ofPred_eq] at hj
      have hi_lt : i < n := hj.trans_lt (σ.symm j).isLt
      have hop_lt : 𝒜.op E x < ordStat x (i + 1) := by
        rwa [extOrdStat_of_le x hi_lt, ENNReal.coe_lt_coe] at hlt
      have hm_le : (⟨i, hi_lt⟩ : Fin n) ≤ σ.symm j := hj
      calc 𝒜.op E x < ordStat x (i + 1) := hop_lt
        _ = x (σ ⟨i, hi_lt⟩) := ordStat_eq_of_monotone hσ ⟨i, hi_lt⟩
        _ ≤ x (σ (σ.symm j)) := hσ hm_le
        _ = x j := congrArg x (σ.apply_symm_apply j)
    calc μ (permUpperSet σ (i + 1))
        ≤ μ {j : Fin n | 𝒜.op E x < x j} := μ.apply_mono hsub
      _ = μ.survivalFun x (𝒜.op E x) := (μ.survivalFun_apply x (𝒜.op E x)).symm
      _ ≤ 𝒜.genSurvivalFun μ x (𝒜.op E x) := hle
      _ ≤ μ Eᶜ := 𝒜.genSurvivalFun_le_of_op_le μ hE le_rfl

/-- Along any sorting permutation `σ` of `x`, `permCondC2Tilde σ 𝒜 μ x ↔ condC2 𝒜 μ x`. -/
theorem permCondC2Tilde_iff_condC2 (hσ : Monotone (x ∘ σ)) :
    permCondC2Tilde σ 𝒜 μ x ↔ condC2 𝒜 μ x :=
  (permCondC2Tilde_iff_survivalFun_le_genSurvivalFun hσ).trans
    condC2_iff_survivalFun_le_genSurvivalFun.symm

/-- Canonical equivalence `condC2Tilde 𝒜 μ x ↔ condC2 𝒜 μ x`. -/
theorem condC2Tilde_iff_condC2 : condC2Tilde 𝒜 μ x ↔ condC2 𝒜 μ x := by
  rw [condC2Tilde_def]; exact permCondC2Tilde_iff_condC2 (Tuple.monotone_sort x)

/-- Unreduced `(C2)` characterization of `μ.survivalFun x α ≤ 𝒜.genSurvivalFun μ x α`. -/
theorem condC2Tilde_iff_survivalFun_le_genSurvivalFun :
    condC2Tilde 𝒜 μ x ↔ ∀ α, μ.survivalFun x α ≤ 𝒜.genSurvivalFun μ x α := by
  rw [condC2Tilde_iff_condC2, condC2_iff_survivalFun_le_genSurvivalFun]

/-- Along any sorting permutation `σ` of `x`, if both `permCondC1Tilde σ 𝒜 μ x` and
`permCondC2Tilde σ 𝒜 μ x` hold, then `𝒜.genSurvivalFun μ x α = μ.survivalFun x α` for every
`α : ℝ≥0`. -/
theorem genSurvivalFun_eq_survivalFun_of_permCondC1Tilde_of_permCondC2Tilde
    (hσ : Monotone (x ∘ σ)) (h1 : permCondC1Tilde σ 𝒜 μ x) (h2 : permCondC2Tilde σ 𝒜 μ x)
    (α : ℝ≥0) :
    𝒜.genSurvivalFun μ x α = μ.survivalFun x α :=
  le_antisymm (genSurvivalFun_le_survivalFun_of_permCondC1Tilde hσ h1 α)
    ((permCondC2Tilde_iff_survivalFun_le_genSurvivalFun hσ).mp h2 α)

/-- If both canonical unreduced conditions `condC1Tilde 𝒜 μ x` and `condC2Tilde 𝒜 μ x` hold, then
`𝒜.genSurvivalFun μ x α = μ.survivalFun x α` for every `α : ℝ≥0`. -/
theorem genSurvivalFun_eq_survivalFun_of_condC1Tilde_of_condC2Tilde
    (h1 : condC1Tilde 𝒜 μ x) (h2 : condC2Tilde 𝒜 μ x) (α : ℝ≥0) :
    𝒜.genSurvivalFun μ x α = μ.survivalFun x α :=
  le_antisymm (genSurvivalFun_le_survivalFun_of_condC1Tilde h1 α)
    (condC2Tilde_iff_survivalFun_le_genSurvivalFun.mp h2 α)

/-- Along any sorting permutation `σ` of `x`, `permCondC3Tilde σ 𝒜 μ x` holds if and only if
`𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α` for every `α : ℝ≥0`. -/
theorem permCondC3Tilde_iff_genSurvivalFun_le_survivalFun (hσ : Monotone (x ∘ σ)) :
    permCondC3Tilde σ 𝒜 μ x ↔ ∀ α, 𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α := by
  rw [← condC3_iff_genSurvivalFun_le_survivalFun, permCondC3Tilde_iff]
  refine ⟨fun h ↦ condC3_iff.mpr fun k hk ↦ ?_, fun hC3 i hi ↦ ?_⟩
  · rcases h k (le_of_mem_psiSet hk) with ⟨F, hF, hop, hmu⟩
    rw [permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk] at hmu; exact ⟨F, hF, hop, hmu⟩
  · rw [← CondAggregationFamily.genSurvivalFun_le_iff]
    have hle := condC3_iff_genSurvivalFun_le_survivalFun.mp hC3 (ordStat x i)
    have hsub : {j : Fin n | ordStat x i < x j} ⊆ permUpperSet σ (i + 1) := by
      intro j hj; by_contra hnj
      have hc : j ∈ (permUpperSet σ (i + 1))ᶜ := hnj
      exact not_le_of_gt hj ((le_setMax hc).trans_eq (setMax_compl_permUpperSet_eq_ordStat hσ hi))
    exact hle.trans ((μ.survivalFun_apply x (ordStat x i)).trans_le (μ.apply_mono hsub))

/-- Along any sorting permutation `σ` of `x`, `permCondC3Tilde σ 𝒜 μ x ↔ condC3 𝒜 μ x`. -/
theorem permCondC3Tilde_iff_condC3 (hσ : Monotone (x ∘ σ)) :
    permCondC3Tilde σ 𝒜 μ x ↔ condC3 𝒜 μ x :=
  (permCondC3Tilde_iff_genSurvivalFun_le_survivalFun hσ).trans
    condC3_iff_genSurvivalFun_le_survivalFun.symm

/-- Canonical equivalence `condC3Tilde 𝒜 μ x ↔ condC3 𝒜 μ x`. -/
theorem condC3Tilde_iff_condC3 : condC3Tilde 𝒜 μ x ↔ condC3 𝒜 μ x := by
  rw [condC3Tilde_def]; exact permCondC3Tilde_iff_condC3 (Tuple.monotone_sort x)

/-- Unreduced `(C3)` characterization of `𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α`. -/
theorem condC3Tilde_iff_genSurvivalFun_le_survivalFun :
    condC3Tilde 𝒜 μ x ↔ ∀ α, 𝒜.genSurvivalFun μ x α ≤ μ.survivalFun x α := by
  rw [condC3Tilde_iff_condC3, condC3_iff_genSurvivalFun_le_survivalFun]

/-- Along any sorting permutation `σ` of `x`, `permCondC2Tilde ∧ permCondC3Tilde` holds iff
`𝒜.genSurvivalFun μ x α = μ.survivalFun x α` for every `α : ℝ≥0`. -/
theorem permCondC2Tilde_and_permCondC3Tilde_iff_genSurvivalFun_eq_survivalFun
    (hσ : Monotone (x ∘ σ)) :
    permCondC2Tilde σ 𝒜 μ x ∧ permCondC3Tilde σ 𝒜 μ x ↔
      ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [permCondC2Tilde_iff_condC2 hσ, permCondC3Tilde_iff_condC3 hσ,
    condC2_and_condC3_iff_genSurvivalFun_eq_survivalFun]

/-- Canonical unreduced necessary and sufficient criterion: `condC2Tilde ∧ condC3Tilde` holds iff
`𝒜.genSurvivalFun μ x α = μ.survivalFun x α` for every `α : ℝ≥0`. -/
theorem condC2Tilde_and_condC3Tilde_iff_genSurvivalFun_eq_survivalFun :
    condC2Tilde 𝒜 μ x ∧ condC3Tilde 𝒜 μ x ↔
      ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [condC2Tilde_iff_condC2, condC3Tilde_iff_condC3,
    condC2_and_condC3_iff_genSurvivalFun_eq_survivalFun]

/-- On `Fin 2` with tied vector `![1, 1]` and `ℰ = {∅, Set.univ}`, `maxOn ℰ` has generalized
survival function equal to `(MonotoneMeasure.binary 2).survivalFun ![1, 1]`. -/
theorem genSurvivalFun_maxOn_pair_ones (α : ℝ≥0) :
    (CondAggregationFamily.maxOn ({∅, Set.univ} : Set (Set (Fin 2)))
        (Set.mem_insert ∅ _)).genSurvivalFun (MonotoneMeasure.binary 2) ![1, 1] α =
      (MonotoneMeasure.binary 2).survivalFun ![1, 1] α := by
  refine genSurvivalFun_maxOn_eq_survivalFun (MonotoneMeasure.binary 2) ![1, 1]
    (Set.mem_insert ∅ _) ?_ α
  rintro _ ⟨k, hk, rfl⟩
  have hmono : Monotone ((![1, 1] : Fin 2 → ℝ≥0) ∘ Equiv.refl (Fin 2)) := by
    refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_; fin_cases i; norm_num
  rw [← permPsiSet_eq_psiSet hmono, mem_permPsiSet_iff] at hk
  rcases hk with ⟨_, hlt⟩ | rfl
  · rcases k with _ | _ | k
    · simp
    · simp [permOrdStat_def] at hlt
    · omega
  · simp

/-- Sharpness witness on `Fin 2`: `condC2Tilde` and `condC3Tilde` hold for `maxOn {∅, Set.univ}`,
`MonotoneMeasure.binary 2`, and `![1, 1]`, whereas the naive unreduced `(C4)` equality at `i = 1`
fails. -/
theorem not_exists_unreduced_condC4_maxOn_pair_ones :
    condC2Tilde (CondAggregationFamily.maxOn ({∅, Set.univ} : Set (Set (Fin 2)))
        (Set.mem_insert ∅ _)) (MonotoneMeasure.binary 2) ![1, 1] ∧
      condC3Tilde (CondAggregationFamily.maxOn ({∅, Set.univ} : Set (Set (Fin 2)))
        (Set.mem_insert ∅ _)) (MonotoneMeasure.binary 2) ![1, 1] ∧
      ¬ ∃ F ∈ (CondAggregationFamily.maxOn ({∅, Set.univ} : Set (Set (Fin 2)))
            (Set.mem_insert ∅ _)).sets,
          (CondAggregationFamily.maxOn ({∅, Set.univ} : Set (Set (Fin 2)))
            (Set.mem_insert ∅ _)).op F ![1, 1] ≤ ordStat (![1, 1] : Fin 2 → ℝ≥0) 1 ∧
          MonotoneMeasure.binary 2 Fᶜ =
            MonotoneMeasure.binary 2 (upperTailSet (![1, 1] : Fin 2 → ℝ≥0) 2) := by
  rcases condC2Tilde_and_condC3Tilde_iff_genSurvivalFun_eq_survivalFun.mpr
    genSurvivalFun_maxOn_pair_ones with ⟨hC2, hC3⟩
  refine ⟨hC2, hC3, fun ⟨F, hF, _, hmu⟩ ↦ ?_⟩
  have heq : Fᶜ = upperTailSet (![1, 1] : Fin 2 → ℝ≥0) 2 :=
    MonotoneMeasure.isStrictlyMonotoneOn_iff.mp
      (MonotoneMeasure.isStrictlyMonotoneOn_univ_binary 2) (mem_univ _) (mem_univ _) hmu
  have hcard_tail : (upperTailSet (![1, 1] : Fin 2 → ℝ≥0) 2).ncard = 1 :=
    ncard_upperTailSet_succ (![1, 1] : Fin 2 → ℝ≥0) (by omega)
  rw [CondAggregationFamily.maxOn_sets, mem_insert_iff, mem_singleton_iff] at hF
  rcases hF with rfl | rfl
  · rw [← heq, compl_empty, Set.ncard_univ, Nat.card_fin] at hcard_tail; omega
  · rw [← heq, compl_univ, Set.ncard_empty] at hcard_tail; omega

end UnreducedConditions

end Papers.arxiv_2103_05627

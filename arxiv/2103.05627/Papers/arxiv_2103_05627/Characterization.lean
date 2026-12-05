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

public import Papers.arxiv_2103_05627.PointwiseComparison
public import Papers.arxiv_2103_05627.ReducedComparison

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Characterization of Survival-Function Coincidence

This module formalizes Corollary `\label{corollary_2}` from the Appendix and all characterization
theorems of Section 4 of Basarik, Borzová, and Halčinová (`arXiv:2103.05627v2`) under standard Lean
axioms:

- the full equivalence chain among the seven necessary and sufficient pointwise comparison
  condition pairs together with the implication from `(C1) ∧ (C2)` (`\label{corollary_2}`);
- the fixed-vector characterization across all positive monotone set measures on `Fin n` (`n ≠ 0`)
  via the jump-chain maximum condition `IsMaxOnJumpChain` and the auxiliary rank-tail measure
  `rankTailMeasure` (`\label{thm:characterization}`), together with the remark showing strictness
  relative to `(C1) ∧ (C2)`;
- the set-monotone collapse lemma (`\label{lema_char}`) and fixed-vector characterization for
  set-monotone FCAs (`\label{thm:characterization_mon}`);
- the global characterization theorem (`\label{thm:characterization2}`): an FCA `𝒜` on `Fin n`
  (`n ≠ 0`) generates the standard survival function for every positive monotone set measure and
  every input vector if and only if `𝒜 = CondAggregationFamily.max (Fin n)`.

## Main declarations

- `Papers.«arxiv-2103.05627».condC1_and_condC2_imp_condC1Star_and_condC2Star`,
  `Papers.«arxiv-2103.05627».tfae_survivalFun_coincidence_conditions`,
  `Papers.«arxiv-2103.05627».tfae_survivalFun_coincidence_conditions_perm`
- `Papers.«arxiv-2103.05627».rankTailMeasure`,
  `Papers.«arxiv-2103.05627».isStrictlyMonotoneOn_rankTailMeasure`,
  `Papers.«arxiv-2103.05627».IsMaxOnJumpChain`,
  `Papers.«arxiv-2103.05627».tfae_characterization`,
  `Papers.«arxiv-2103.05627».tfae_characterization_perm`,
  `Papers.«arxiv-2103.05627».forall_genSurvivalFun_eq_survivalFun_iff`
- `Papers.«arxiv-2103.05627».op_eq_setMax_of_isSetMonotone`,
  `Papers.«arxiv-2103.05627».op_eq_setMax_univ_of_isSetMonotone`,
  `Papers.«arxiv-2103.05627».forall_genSurvivalFun_eq_survivalFun_iff_of_isSetMonotone`,
  `Papers.«arxiv-2103.05627».forall_genSurvivalFun_eq_survivalFun_iff_of_isSetMonotone_perm`
- `Papers.«arxiv-2103.05627».eq_max_iff_forall_genSurvivalFun_eq_survivalFun`,
  `Papers.«arxiv-2103.05627».forall_vec_genSurvivalFun_eq_survivalFun_iff_eq_max`,
  `Papers.«arxiv-2103.05627».eq_max_iff_forall_genSurvivalFun_eq_survivalFun_all_measures`

## Source correspondence

Compiled source `main_rev_clear.tex` (Section 4 & Appendix):
- `\label{corollary_2}`: `condC1_and_condC2_imp_condC1Star_and_condC2Star`,
  `tfae_survivalFun_coincidence_conditions`, `tfae_survivalFun_coincidence_conditions_perm`.
- `\label{thm:characterization}` & following Remark: `rankTailMeasure`, `IsMaxOnJumpChain`,
  `condC1_and_condC2_of_isMaxOnJumpChain`, `tfae_characterization`, `tfae_characterization_perm`,
  `forall_genSurvivalFun_eq_survivalFun_iff`,
  `forall_all_measures_genSurvivalFun_eq_survivalFun_iff`,
  `exists_condC1_and_condC2_and_not_isMaxOnJumpChain`.
- `\label{lema_char}`: `op_eq_setMax_of_isSetMonotone`, `op_eq_setMax_univ_of_isSetMonotone`.
- `\label{thm:characterization_mon}`:
  `forall_genSurvivalFun_eq_survivalFun_iff_of_isSetMonotone`,
  `forall_genSurvivalFun_eq_survivalFun_iff_of_isSetMonotone_perm`.
- `\label{thm:characterization2}`: `mem_jumpChain_of_perturbed_vec`,
  `eq_max_iff_forall_genSurvivalFun_eq_survivalFun`,
  `forall_vec_genSurvivalFun_eq_survivalFun_iff_eq_max`,
  `eq_max_iff_forall_genSurvivalFun_eq_survivalFun_all_measures`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05627

open PaperLib.MeasureTheory Set
open scoped NNReal ENNReal

/-! ### 1. Equivalence Chain of Pointwise Comparison Conditions -/

section Corollary2

variable {n : ℕ} {𝒜 : CondAggregationFamily (Fin n)} {μ : MonotoneMeasure (Fin n)}
  {x : Fin n → ℝ≥0}

/-- `(C1) ∧ (C2)` implies `(C1*) ∧ (C2*)`. -/
theorem condC1_and_condC2_imp_condC1Star_and_condC2Star
    (h : condC1 𝒜 μ x ∧ condC2 𝒜 μ x) : condC1Star 𝒜 μ x ∧ condC2Star 𝒜 μ x :=
  ⟨condC1Star_of_condC1 h.1, condC2_iff_condC2Star.mp h.2⟩

/-- The seven necessary and sufficient condition pairs for survival-function coincidence are
pairwise equivalent (along the canonical sorting permutation `Tuple.sort x`). -/
theorem tfae_survivalFun_coincidence_conditions :
    List.TFAE
      [condC1Star 𝒜 μ x ∧ condC2Star 𝒜 μ x,
       condC2 𝒜 μ x ∧ condC3 𝒜 μ x,
       condC2 𝒜 μ x ∧ condC4 𝒜 μ x,
       condC2Tilde 𝒜 μ x ∧ condC3Tilde 𝒜 μ x,
       condC2Star 𝒜 μ x ∧ condC3Star 𝒜 μ x,
       condC2Star 𝒜 μ x ∧ condC4Star 𝒜 μ x,
       condC1Star 𝒜 μ x ∧ condC2 𝒜 μ x] := by
  refine List.tfae_of_forall (b := ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact condC1Star_and_condC2Star_iff_genSurvivalFun_eq_survivalFun
  · exact condC2_and_condC3_iff_genSurvivalFun_eq_survivalFun
  · exact condC2_and_condC4_iff_genSurvivalFun_eq_survivalFun
  · exact condC2Tilde_and_condC3Tilde_iff_genSurvivalFun_eq_survivalFun
  · exact condC2Star_and_condC3Star_iff_genSurvivalFun_eq_survivalFun
  · exact condC2Star_and_condC4Star_iff_genSurvivalFun_eq_survivalFun
  · exact condC1Star_and_condC2_iff_genSurvivalFun_eq_survivalFun

/-- Sorting-permutation variant of `tfae_survivalFun_coincidence_conditions` using
`permCondC2Tilde σ` and `permCondC3Tilde σ` for any `σ` with `Monotone (x ∘ σ)`. -/
theorem tfae_survivalFun_coincidence_conditions_perm {σ : Equiv.Perm (Fin n)}
    (hσ : Monotone (x ∘ σ)) :
    List.TFAE
      [condC1Star 𝒜 μ x ∧ condC2Star 𝒜 μ x,
       condC2 𝒜 μ x ∧ condC3 𝒜 μ x,
       condC2 𝒜 μ x ∧ condC4 𝒜 μ x,
       permCondC2Tilde σ 𝒜 μ x ∧ permCondC3Tilde σ 𝒜 μ x,
       condC2Star 𝒜 μ x ∧ condC3Star 𝒜 μ x,
       condC2Star 𝒜 μ x ∧ condC4Star 𝒜 μ x,
       condC1Star 𝒜 μ x ∧ condC2 𝒜 μ x] := by
  refine List.tfae_of_forall (b := ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact condC1Star_and_condC2Star_iff_genSurvivalFun_eq_survivalFun
  · exact condC2_and_condC3_iff_genSurvivalFun_eq_survivalFun
  · exact condC2_and_condC4_iff_genSurvivalFun_eq_survivalFun
  · exact permCondC2Tilde_and_permCondC3Tilde_iff_genSurvivalFun_eq_survivalFun hσ
  · exact condC2Star_and_condC3Star_iff_genSurvivalFun_eq_survivalFun
  · exact condC2Star_and_condC4Star_iff_genSurvivalFun_eq_survivalFun
  · exact condC1Star_and_condC2_iff_genSurvivalFun_eq_survivalFun

end Corollary2

/-! ### 2. Fixed-Vector Characterization Across All Monotone Measures -/

section FixedVectorCharacterization

variable {n : ℕ}

/-- Auxiliary monotone set measure associated with a vector `x : Fin n → ℝ≥0`, assigning to `E`
the number of jump indices `j ∈ psiSet x` strictly above `setMax Eᶜ x`. It agrees with
`rankTailMeasure x (upperTailSet x (k + 1))` whenever `setMax Eᶜ x = ordStat x k` and is strictly
monotone on `{upperTailSet x (k + 1) | k ∈ psiSet x}`. -/
noncomputable def rankTailMeasure (x : Fin n → ℝ≥0) : MonotoneMeasure (Fin n) where
  toFun E := (((psiSet x).filter fun j ↦ setMax Eᶜ x < ordStat x j).card : ℝ≥0)
  empty' := by
    have hmax : setMax (Set.univ : Set (Fin n)) x = ordStat x n := by
      simpa using setMax_compl_upperTailSet_eq_ordStat x le_rfl
    rw [compl_empty, hmax, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    exact not_lt.mpr (ordStat_mono_on x (le_of_mem_psiSet hj) le_rfl)
  mono' E F hEF := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦ ?_)
    rcases Finset.mem_filter.mp hj with ⟨hj_psi, hlt⟩
    exact Finset.mem_filter.mpr
      ⟨hj_psi, (setMax_mono_set (compl_subset_compl.mpr hEF) x).trans_lt hlt⟩

/-- Pointwise evaluation formula for `rankTailMeasure`. -/
lemma rankTailMeasure_apply (x : Fin n → ℝ≥0) (E : Set (Fin n)) :
    rankTailMeasure x E =
      (((psiSet x).filter fun j ↦ setMax Eᶜ x < ordStat x j).card : ℝ≥0) := rfl

/-- On any subset `E` with `setMax Eᶜ x = ordStat x k` (`k ∈ psiSet x`), `rankTailMeasure x E`
equals `rankTailMeasure x (upperTailSet x (k + 1))`. -/
lemma rankTailMeasure_eq_upperTailSet_of_setMax_compl_eq {x : Fin n → ℝ≥0} {E : Set (Fin n)}
    {k : ℕ} (hk : k ∈ psiSet x) (hmax : setMax Eᶜ x = ordStat x k) :
    rankTailMeasure x E = rankTailMeasure x (upperTailSet x (k + 1)) := by
  rw [rankTailMeasure_apply, rankTailMeasure_apply, hmax,
    setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiSet hk)]

/-- On `upperTailSet x (k + 1)` (`k ∈ psiSet x`), `rankTailMeasure x` equals the cardinality of
`{j ∈ psiSet x | k < j}`. -/
lemma rankTailMeasure_upperTailSet {x : Fin n → ℝ≥0} {k : ℕ} (hk : k ∈ psiSet x) :
    rankTailMeasure x (upperTailSet x (k + 1)) =
      (((psiSet x).filter fun j ↦ k < j).card : ℝ≥0) := by
  rw [rankTailMeasure_apply, setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiSet hk)]
  congr 2
  ext j
  simp only [Finset.mem_filter]
  refine and_congr_right fun hj ↦ ?_
  exact ⟨fun hlt ↦ (strictMonoOn_ordStat_psiSet x).lt_iff_lt hk hj |>.mp hlt,
    fun hlt ↦ strictMonoOn_ordStat_psiSet x hk hj hlt⟩

/-- `rankTailMeasure x` is strictly monotone on the jump-chain family
`{upperTailSet x (k + 1) | k ∈ psiSet x}`. -/
theorem isStrictlyMonotoneOn_rankTailMeasure (x : Fin n → ℝ≥0) :
    (rankTailMeasure x).IsStrictlyMonotoneOn {upperTailSet x (k + 1) | k ∈ psiSet x} := by
  rw [MonotoneMeasure.isStrictlyMonotoneOn_iff]
  rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ hmu
  rw [rankTailMeasure_upperTailSet hk₁, rankTailMeasure_upperTailSet hk₂, Nat.cast_inj] at hmu
  have hlt_absurd : ∀ {a b : ℕ}, a ∈ psiSet x → b ∈ psiSet x → a < b →
      ((psiSet x).filter (b < ·)).card < ((psiSet x).filter (a < ·)).card := fun {a b} _ hb hab ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
          hab.trans (Finset.mem_filter.mp hj).2⟩,
        fun heq ↦ by
          have hb_mem : b ∈ (psiSet x).filter (a < ·) := Finset.mem_filter.mpr ⟨hb, hab⟩
          rw [← heq] at hb_mem
          exact lt_irrefl b (Finset.mem_filter.mp hb_mem).2⟩)
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd hmu (hlt_absurd hk₁ hk₂ hlt).ne'
  · rfl
  · exact absurd hmu (hlt_absurd hk₂ hk₁ hgt).ne

/-- `rankTailMeasure x` is positive whenever `x ≠ 0`. -/
lemma isPositive_rankTailMeasure_of_ne_zero {x : Fin n → ℝ≥0} (hx : x ≠ 0) :
    (rankTailMeasure x).IsPositive := by
  have hi : ∃ i : Fin n, 0 < x i := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ nonpos_iff_eq_zero.mp (h i))
  rcases hi with ⟨i, hi_pos⟩
  have hord_pos : 0 < ordStat x n := by
    have hmax : setMax Set.univ x = ordStat x n := by
      simpa using setMax_compl_upperTailSet_eq_ordStat x le_rfl
    exact hi_pos.trans_le ((le_setMax (mem_univ i)).trans_eq hmax)
  rw [MonotoneMeasure.isPositive_iff, rankTailMeasure_apply, compl_univ, setMax_empty, Nat.cast_pos,
    Finset.card_pos]
  exact ⟨n, Finset.mem_filter.mpr ⟨self_mem_psiSet x, hord_pos⟩⟩

/-- Jump-chain maximum condition on an FCA `𝒜` at input `x`: `𝒜.sets` contains every jump-chain
complement `(upperTailSet x (k + 1))ᶜ` (`k ∈ psiSet x`), `𝒜.op` agrees with `setMax` on those sets,
and `𝒜.op E x ≥ setMax E x` on every `E ∈ 𝒜.sets`. -/
def IsMaxOnJumpChain (𝒜 : CondAggregationFamily (Fin n)) (x : Fin n → ℝ≥0) : Prop :=
  {(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} ⊆ 𝒜.sets ∧
    (∀ k ∈ psiSet x, 𝒜.op (upperTailSet x (k + 1))ᶜ x = setMax (upperTailSet x (k + 1))ᶜ x) ∧
    ∀ E ∈ 𝒜.sets, setMax E x ≤ 𝒜.op E x

/-- Definitional unfolding of `IsMaxOnJumpChain`. -/
lemma isMaxOnJumpChain_def (𝒜 : CondAggregationFamily (Fin n)) (x : Fin n → ℝ≥0) :
    IsMaxOnJumpChain 𝒜 x ↔
      {(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} ⊆ 𝒜.sets ∧
        (∀ k ∈ psiSet x, 𝒜.op (upperTailSet x (k + 1))ᶜ x = setMax (upperTailSet x (k + 1))ᶜ x) ∧
        ∀ E ∈ 𝒜.sets, setMax E x ≤ 𝒜.op E x := Iff.rfl

@[simp, grind =]
lemma isMaxOnJumpChain_iff {𝒜 : CondAggregationFamily (Fin n)} {x : Fin n → ℝ≥0} :
    IsMaxOnJumpChain 𝒜 x ↔
      {(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} ⊆ 𝒜.sets ∧
        (∀ k ∈ psiSet x, 𝒜.op (upperTailSet x (k + 1))ᶜ x = setMax (upperTailSet x (k + 1))ᶜ x) ∧
        ∀ E ∈ 𝒜.sets, setMax E x ≤ 𝒜.op E x := Iff.rfl

/-- `IsMaxOnJumpChain` implies `(C1)` and `(C2)` for every monotone set measure `μ`. -/
theorem condC1_and_condC2_of_isMaxOnJumpChain {𝒜 : CondAggregationFamily (Fin n)} {x : Fin n → ℝ≥0}
    (h : IsMaxOnJumpChain 𝒜 x) (μ : MonotoneMeasure (Fin n)) :
    condC1 𝒜 μ x ∧ condC2 𝒜 μ x := by
  rcases isMaxOnJumpChain_iff.mp h with ⟨hsub, heq, hge⟩
  refine ⟨condC1_iff.mpr fun k hk ↦ ?_, condC2_iff.mpr fun k hk E hE hlt ↦ ?_⟩
  · refine ⟨(upperTailSet x (k + 1))ᶜ, hsub ⟨k, hk, rfl⟩, ?_, by rw [compl_compl]⟩
    rw [heq k hk, setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiSet hk)]
  · have hmax_lt : (setMax E x : ℝ≥0∞) < extOrdStat x (k + 1) :=
      (ENNReal.coe_le_coe.mpr (hge E hE)).trans_lt hlt
    have hEsub := (coe_setMax_lt_extOrdStat_succ_iff_subset_compl_upperTailSet_succ hk).mp hmax_lt
    exact μ.apply_mono fun i hi hiE ↦ hEsub hiE hi

/-- Fixed-vector characterization (`List.TFAE` of (i), (ii), (iii)) on `Fin n` (`n ≠ 0`),
quantifying over positive monotone set measures `μ : MonotoneMeasure (Fin n)` (`μ.IsPositive`). -/
theorem tfae_characterization [NeZero n] (𝒜 : CondAggregationFamily (Fin n)) (x : Fin n → ℝ≥0) :
    List.TFAE
      [IsMaxOnJumpChain 𝒜 x,
       ∀ μ : MonotoneMeasure (Fin n), μ.IsPositive →
         μ.IsStrictlyMonotoneOn {upperTailSet x (k + 1) | k ∈ psiSet x} →
           ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α,
       ∀ μ : MonotoneMeasure (Fin n), μ.IsPositive →
         ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α] := by
  tfae_have 1 → 3 := fun h μ _ α ↦ by
    rcases condC1_and_condC2_of_isMaxOnJumpChain h μ with ⟨h1, h2⟩
    exact genSurvivalFun_eq_survivalFun_of_condC1_of_condC2 h1 h2 α
  tfae_have 3 → 2 := fun h μ hpos _ α ↦ h μ hpos α
  tfae_have 2 → 1 := fun hstrict ↦ by
    have hbin_strict : (MonotoneMeasure.binary n).IsStrictlyMonotoneOn
        {upperTailSet x (k + 1) | k ∈ psiSet x} :=
      (MonotoneMeasure.isStrictlyMonotoneOn_univ_binary n).mono (subset_univ _)
    have hbin_eq : ∀ α, 𝒜.genSurvivalFun (MonotoneMeasure.binary n) x α =
        (MonotoneMeasure.binary n).survivalFun x α :=
      hstrict (MonotoneMeasure.binary n) (MonotoneMeasure.isPositive_binary n) hbin_strict
    have hC1_bin : condC1 𝒜 (MonotoneMeasure.binary n) x :=
      (condC1_and_condC2_iff_genSurvivalFun_eq_survivalFun_of_isStrictlyMonotoneOn hbin_strict).mpr
        hbin_eq |>.1
    have hsub_and_eq : {(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} ⊆ 𝒜.sets ∧
        ∀ k ∈ psiSet x,
          𝒜.op (upperTailSet x (k + 1))ᶜ x = setMax (upperTailSet x (k + 1))ᶜ x := by
      have hall : ∀ k ∈ psiSet x, (upperTailSet x (k + 1))ᶜ ∈ 𝒜.sets ∧
          𝒜.op (upperTailSet x (k + 1))ᶜ x = setMax (upperTailSet x (k + 1))ᶜ x := by
        intro k hk
        rcases condC1_iff.mp hC1_bin k hk with ⟨G, hG, hG_op, hG_mu⟩
        have hGc : Gᶜ = upperTailSet x (k + 1) :=
          MonotoneMeasure.isStrictlyMonotoneOn_iff.mp
            (MonotoneMeasure.isStrictlyMonotoneOn_univ_binary n) (mem_univ _) (mem_univ _) hG_mu
        have hG_eq : G = (upperTailSet x (k + 1))ᶜ := by rw [← hGc, compl_compl]
        refine ⟨hG_eq ▸ hG, ?_⟩
        rw [← hG_eq, hG_op, hG_eq, setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiSet hk)]
      exact ⟨by rintro _ ⟨k, hk, rfl⟩; exact (hall k hk).1, fun k hk ↦ (hall k hk).2⟩
    refine isMaxOnJumpChain_iff.mpr ⟨hsub_and_eq.1, hsub_and_eq.2, fun E hE ↦ ?_⟩
    rcases exists_mem_psiSet_setMax_eq x E with ⟨k, hk_psi, hmax_eq⟩
    rw [hmax_eq]
    rcases eq_or_ne k ((psiSet x).min' (psiSet_nonempty x)) with rfl | hkne
    · rw [ordStat_min'_psiSet_eq_zero]; exact zero_le
    · have hx_ne : x ≠ 0 := by
        intro hx0
        subst hx0
        rw [psiSet_zero_vec] at hk_psi
        have hk_eq : k = n := Finset.mem_singleton.mp hk_psi
        apply hkne
        have hmin : (psiSet (0 : Fin n → ℝ≥0)).min' (psiSet_nonempty 0) = n :=
          Finset.mem_singleton.mp (by rw [← psiSet_zero_vec]; exact Finset.min'_mem _ _)
        exact hk_eq.trans hmin.symm
      let μ := rankTailMeasure x
      have hμ_strict : μ.IsStrictlyMonotoneOn {upperTailSet x (j + 1) | j ∈ psiSet x} :=
        isStrictlyMonotoneOn_rankTailMeasure x
      have hμ_pos : μ.IsPositive := isPositive_rankTailMeasure_of_ne_zero hx_ne
      have hμ_eq : ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := hstrict μ hμ_pos hμ_strict
      have hC2Star : condC2Star 𝒜 μ x :=
        (condC1Star_and_condC2Star_iff_genSurvivalFun_eq_survivalFun.mpr hμ_eq).2
      have hpsi_eq : psiSet x = psiStarSet μ x :=
        psiSet_eq_psiStarSet_of_isStrictlyMonotoneOn hμ_strict
      have hk_star : k ∈ psiStarSet μ x := hpsi_eq ▸ hk_psi
      have hkne_star : k ≠ (psiStarSet μ x).min' (psiStarSet_nonempty μ x) := by
        rwa [min'_psiStarSet_eq_min'_psiSet]
      rcases exists_lt_mem_psiStarSet_ordStat_eq hk_star hkne_star with
        ⟨r, hr_star, _, _, _, hext_eq, hmu_lt⟩
      have hmu_Ec : μ Eᶜ = μ (upperTailSet x (k + 1)) := by
        have hmax_compl : setMax (Eᶜ)ᶜ x = ordStat x k := by rwa [compl_compl]
        exact rankTailMeasure_eq_upperTailSet_of_setMax_compl_eq hk_psi hmax_compl
      by_contra hlt_op
      have hop_lt : (𝒜.op E x : ℝ≥0∞) < extOrdStat x (psiBlockEnd μ x r + 1) := by
        rw [← hext_eq, extOrdStat_of_le x (le_of_mem_psiSet hk_psi), ENNReal.coe_lt_coe]
        exact not_le.mp hlt_op
      have hmu_ge : μ (upperTailSet x (psiBlockEnd μ x r + 1)) ≤ μ (upperTailSet x (k + 1)) :=
        hmu_Ec ▸ condC2Star_iff.mp hC2Star r hr_star E hE hop_lt
      exact not_lt_of_ge hmu_ge hmu_lt
  tfae_finish

/-- Sorting-permutation variant of `tfae_characterization` along any `σ` with `Monotone (x ∘ σ)`. -/
theorem tfae_characterization_perm [NeZero n] (𝒜 : CondAggregationFamily (Fin n))
    {x : Fin n → ℝ≥0} {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    List.TFAE
      [{(permUpperSet σ (k + 1))ᶜ | k ∈ psiSet x} ⊆ 𝒜.sets ∧
          (∀ k ∈ psiSet x, 𝒜.op (permUpperSet σ (k + 1))ᶜ x = setMax (permUpperSet σ (k + 1))ᶜ x) ∧
          ∀ E ∈ 𝒜.sets, setMax E x ≤ 𝒜.op E x,
       ∀ μ : MonotoneMeasure (Fin n), μ.IsPositive →
         μ.IsStrictlyMonotoneOn {permUpperSet σ (k + 1) | k ∈ psiSet x} →
           ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α,
       ∀ μ : MonotoneMeasure (Fin n), μ.IsPositive →
         ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α] := by
  have h1 : ({(permUpperSet σ (k + 1))ᶜ | k ∈ psiSet x} ⊆ 𝒜.sets ∧
      (∀ k ∈ psiSet x, 𝒜.op (permUpperSet σ (k + 1))ᶜ x = setMax (permUpperSet σ (k + 1))ᶜ x) ∧
      ∀ E ∈ 𝒜.sets, setMax E x ≤ 𝒜.op E x) ↔ IsMaxOnJumpChain 𝒜 x := by
    rw [isMaxOnJumpChain_iff]
    have hsets : {(permUpperSet σ (k + 1))ᶜ | k ∈ psiSet x} =
        {(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} := by
      ext E; simp only [mem_ofPred_eq]
      refine ⟨fun ⟨k, hk, hE⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, hE⟩ ↦ ⟨k, hk, ?_⟩⟩
      · rwa [← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk]
      · rwa [permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk]
    rw [hsets]
    refine and_congr_right fun _ ↦ and_congr_left fun _ ↦
      forall₂_congr fun k hk ↦ by rw [permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk]
  have h2 : (∀ μ : MonotoneMeasure (Fin n), μ.IsPositive →
      μ.IsStrictlyMonotoneOn {permUpperSet σ (k + 1) | k ∈ psiSet x} →
        ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α) ↔
      (∀ μ : MonotoneMeasure (Fin n), μ.IsPositive →
        μ.IsStrictlyMonotoneOn {upperTailSet x (k + 1) | k ∈ psiSet x} →
          ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α) := by
    rw [setOf_permUpperSet_psiSet_eq hσ]
  have htfae := tfae_characterization 𝒜 x
  refine List.tfae_of_forall (b := ∀ μ : MonotoneMeasure (Fin n), μ.IsPositive →
      ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h1.trans (htfae.out 1 3)
  · exact h2.trans (htfae.out 2 3)
  · exact Iff.rfl

/-- Direct equivalence between `IsMaxOnJumpChain 𝒜 x` and survival-function coincidence for every
positive monotone set measure `μ : MonotoneMeasure (Fin n)` (`n ≠ 0`). -/
theorem forall_genSurvivalFun_eq_survivalFun_iff [NeZero n] (𝒜 : CondAggregationFamily (Fin n))
    (x : Fin n → ℝ≥0) :
    (∀ μ : MonotoneMeasure (Fin n), μ.IsPositive →
        ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α) ↔ IsMaxOnJumpChain 𝒜 x :=
  ((tfae_characterization 𝒜 x).out 1 3).symm

/-- Quantification over all monotone set measures (including `μ = 0`) yields the same equivalence
because both survival functions vanish identically at `μ = 0`. -/
theorem forall_all_measures_genSurvivalFun_eq_survivalFun_iff [NeZero n]
    (𝒜 : CondAggregationFamily (Fin n)) (x : Fin n → ℝ≥0) :
    (∀ μ : MonotoneMeasure (Fin n), ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α) ↔
      IsMaxOnJumpChain 𝒜 x := by
  refine ⟨fun h ↦ (forall_genSurvivalFun_eq_survivalFun_iff 𝒜 x).mp fun μ _ ↦ h μ, fun h μ α ↦ ?_⟩
  rcases condC1_and_condC2_of_isMaxOnJumpChain h μ with ⟨h1, h2⟩
  exact genSurvivalFun_eq_survivalFun_of_condC1_of_condC2 h1 h2 α

/-- Strictness of `IsMaxOnJumpChain` relative to `(C1) ∧ (C2)`: for `exampleSCMeasure`,
`exampleSCVec = ![1, 3, 1]`, and `sum (Fin 3)`, `(C1)` and `(C2)` both hold while
`IsMaxOnJumpChain` fails. -/
theorem exists_condC1_and_condC2_and_not_isMaxOnJumpChain :
    condC1 (CondAggregationFamily.sum (Fin 3)) exampleSCMeasure exampleSCVec ∧
      condC2 (CondAggregationFamily.sum (Fin 3)) exampleSCMeasure exampleSCVec ∧
      ¬ IsMaxOnJumpChain (CondAggregationFamily.sum (Fin 3)) exampleSCVec := by
  refine ⟨condC1_sum_exampleSC, condC2_sum_exampleSC, fun h ↦ ?_⟩
  have h2 : 2 ∈ psiSet exampleSCVec := by rw [psiSet_exampleSCVec]; simp
  exact sum_op_compl_upperTailSet_ne_setMax_exampleSC ((isMaxOnJumpChain_iff.mp h).2.1 2 h2)

end FixedVectorCharacterization

/-! ### 3. Set-Monotone and Global Characterization of $\mathcal{A}^{\max}$ -/

section SetMonotoneAndGlobalCharacterization

variable {n : ℕ}

/-- Set-monotone collapse lemma: if `𝒜` is set-monotone and satisfies `IsMaxOnJumpChain 𝒜 x`, then
`𝒜.op E x = setMax E x` for every `E ∈ 𝒜.sets`. -/
theorem op_eq_setMax_of_isSetMonotone {𝒜 : CondAggregationFamily (Fin n)} (hmon : 𝒜.IsSetMonotone)
    {x : Fin n → ℝ≥0} (h : IsMaxOnJumpChain 𝒜 x) {E : Set (Fin n)} (hE : E ∈ 𝒜.sets) :
    𝒜.op E x = setMax E x := by
  rcases isMaxOnJumpChain_iff.mp h with ⟨hsub, heq, hge⟩
  rcases exists_mem_psiSet_setMax_eq x E with ⟨k, hk_psi, hmax_eq⟩
  have hE_sub : E ⊆ (upperTailSet x (k + 1))ᶜ :=
    (setMax_le_ordStat_iff_subset_compl_upperTailSet_succ hk_psi).mp hmax_eq.le
  refine le_antisymm ?_ (hge E hE)
  calc 𝒜.op E x
      ≤ 𝒜.op (upperTailSet x (k + 1))ᶜ x :=
        hmon.op_mono hE (hsub ⟨k, hk_psi, rfl⟩) hE_sub x
    _ = setMax (upperTailSet x (k + 1))ᶜ x := heq k hk_psi
    _ = ordStat x k := setMax_compl_upperTailSet_eq_ordStat x (le_of_mem_psiSet hk_psi)
    _ = setMax E x := hmax_eq.symm

/-- Full power-set specialization of `op_eq_setMax_of_isSetMonotone` (when `𝒜.sets = Set.univ`). -/
theorem op_eq_setMax_univ_of_isSetMonotone {𝒜 : CondAggregationFamily (Fin n)}
    (hsets : 𝒜.sets = Set.univ) (hmon : 𝒜.IsSetMonotone) {x : Fin n → ℝ≥0}
    (heq : ∀ k ∈ psiSet x, 𝒜.op (upperTailSet x (k + 1))ᶜ x = setMax (upperTailSet x (k + 1))ᶜ x)
    (hge : ∀ E : Set (Fin n), setMax E x ≤ 𝒜.op E x) (E : Set (Fin n)) :
    𝒜.op E x = setMax E x :=
  op_eq_setMax_of_isSetMonotone hmon
    (isMaxOnJumpChain_iff.mpr ⟨by rw [hsets]; exact subset_univ _, heq, fun F _ ↦ hge F⟩)
    (by rw [hsets]; exact mem_univ E)

/-- Fixed-vector characterization for set-monotone FCAs (`n ≠ 0`): survival-function coincidence
holds for every positive monotone set measure `μ` if and only if
`{(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} ⊆ 𝒜.sets` and `𝒜.op E x = setMax E x` for every
`E ∈ 𝒜.sets`. -/
theorem forall_genSurvivalFun_eq_survivalFun_iff_of_isSetMonotone [NeZero n]
    {𝒜 : CondAggregationFamily (Fin n)} (hmon : 𝒜.IsSetMonotone) (x : Fin n → ℝ≥0) :
    ({(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} ⊆ 𝒜.sets ∧
        ∀ E ∈ 𝒜.sets, 𝒜.op E x = setMax E x) ↔
      ∀ μ : MonotoneMeasure (Fin n), μ.IsPositive →
        ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  rw [forall_genSurvivalFun_eq_survivalFun_iff 𝒜 x]
  refine ⟨fun ⟨hsub, hop⟩ ↦ isMaxOnJumpChain_iff.mpr
      ⟨hsub, fun k hk ↦ hop _ (hsub ⟨k, hk, rfl⟩), fun E hE ↦ (hop E hE).ge⟩,
    fun h ↦ ⟨(isMaxOnJumpChain_iff.mp h).1,
      fun E hE ↦ op_eq_setMax_of_isSetMonotone hmon h hE⟩⟩

/-- Sorting-permutation variant of `forall_genSurvivalFun_eq_survivalFun_iff_of_isSetMonotone` along
any `σ` with `Monotone (x ∘ σ)`. -/
theorem forall_genSurvivalFun_eq_survivalFun_iff_of_isSetMonotone_perm [NeZero n]
    {𝒜 : CondAggregationFamily (Fin n)} (hmon : 𝒜.IsSetMonotone) {x : Fin n → ℝ≥0}
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    ({(permUpperSet σ (k + 1))ᶜ | k ∈ psiSet x} ⊆ 𝒜.sets ∧
        ∀ E ∈ 𝒜.sets, 𝒜.op E x = setMax E x) ↔
      ∀ μ : MonotoneMeasure (Fin n), μ.IsPositive →
        ∀ α, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  have hsets : {(permUpperSet σ (k + 1))ᶜ | k ∈ psiSet x} =
      {(upperTailSet x (k + 1))ᶜ | k ∈ psiSet x} := by
    ext E; simp only [mem_ofPred_eq]
    refine ⟨fun ⟨k, hk, hE⟩ ↦ ⟨k, hk, ?_⟩, fun ⟨k, hk, hE⟩ ↦ ⟨k, hk, ?_⟩⟩
    · rwa [← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk]
    · rwa [permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hσ hk]
  rw [hsets]
  exact forall_genSurvivalFun_eq_survivalFun_iff_of_isSetMonotone hmon x

/-- Auxiliary lifting lemma: for any `x : Fin n → ℝ≥0`, subset `E : Set (Fin n)`, and threshold
`a > setMax E x`, the perturbed vector `y = E.indicator x + Eᶜ.indicator (fun _ ↦ a)` places `E`
in the jump chain `{(upperTailSet y (k + 1))ᶜ | k ∈ psiSet y}`. -/
lemma mem_jumpChain_of_perturbed_vec (x : Fin n → ℝ≥0) (E : Set (Fin n)) {a : ℝ≥0}
    (ha : setMax E x < a) :
    let y : Fin n → ℝ≥0 := fun i ↦ E.indicator x i + Eᶜ.indicator (fun _ ↦ a) i
    E ∈ {(upperTailSet y (k + 1))ᶜ | k ∈ psiSet y} := by
  classical
  intro y
  rcases eq_or_ne E Set.univ with rfl | hne
  · exact ⟨n, self_mem_psiSet y, by simp⟩
  · have hE_lt : E.ncard < n := by
      have htot := Set.ncard_add_ncard_compl E
      rw [Nat.card_fin] at htot
      have hc_ne : Eᶜ.Nonempty := Set.nonempty_compl.mpr hne
      have hc_pos : 0 < Eᶜ.ncard := (Set.ncard_pos Eᶜ.toFinite).mpr hc_ne
      omega
    have hy_mem : ∀ i ∈ E, y i = x i := fun i hi ↦ by
      simp [y, indicator_of_mem hi, indicator_of_notMem (notMem_compl_iff.mpr hi)]
    have hy_notMem : ∀ i ∉ E, y i = a := fun i hi ↦ by
      simp [y, indicator_of_notMem hi, indicator_of_mem (mem_compl hi)]
    have hcard_lt : (Set.ncard {i : Fin n | y i < a}) = E.ncard := by
      have heq : {i : Fin n | y i < a} = E := by
        ext i
        by_cases hi : i ∈ E
        · simp [hi, hy_mem i hi, (le_setMax hi).trans_lt ha]
        · simp [hi, hy_notMem i hi]
      rw [heq]
    have hlt_ord : ∀ j : Fin n, y (Tuple.sort y j) < a ↔ j.val < E.ncard := by
      intro j
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
      · by_contra hge
        have hsub : (upperTailSet y (j.val + 1))ᶜ ⊆ {i : Fin n | y i < a} := by
          intro i hi
          rw [mem_compl_upperTailSet_succ_iff] at hi
          have hle : (Tuple.sort y).symm i ≤ j := Fin.le_def.mpr hi.le
          have hy_le : y i ≤ y (Tuple.sort y j) := by
            simpa using Tuple.monotone_sort y hle
          exact hy_le.trans_lt hlt
        have hnot_mem : Tuple.sort y j ∉ (upperTailSet y (j.val + 1))ᶜ := by
          rw [mem_compl_upperTailSet_succ_iff]; simp
        have hmem_s : Tuple.sort y j ∈ {i : Fin n | y i < a} := hlt
        have hss : (upperTailSet y (j.val + 1))ᶜ ⊂ {i : Fin n | y i < a} :=
          ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hnot_mem (heq ▸ hmem_s)⟩
        have hnc_lt := Set.ncard_lt_ncard hss ({i : Fin n | y i < a}).toFinite
        rw [ncard_compl_upperTailSet_succ y j.isLt.le, hcard_lt] at hnc_lt
        omega
      · by_contra hge
        have hsub : {i : Fin n | y i < a} ⊆ (upperTailSet y (j.val + 1))ᶜ := by
          intro i hi
          rw [mem_compl_upperTailSet_succ_iff]
          by_contra hnot
          have hle : j ≤ (Tuple.sort y).symm i := Fin.le_def.mpr (not_lt.mp hnot)
          have hy_ge : y (Tuple.sort y j) ≤ y i := by
            simpa using Tuple.monotone_sort y hle
          exact hge (hy_ge.trans_lt hi)
        have hnc := Set.ncard_le_ncard hsub ((upperTailSet y (j.val + 1))ᶜ).toFinite
        rw [ncard_compl_upperTailSet_succ y j.isLt.le, hcard_lt] at hnc
        omega
    have hE_eq : E = (upperTailSet y (E.ncard + 1))ᶜ := by
      ext i
      rw [mem_compl_upperTailSet_succ_iff]
      have hiff := hlt_ord ((Tuple.sort y).symm i)
      rw [Equiv.apply_symm_apply] at hiff
      rw [← hiff]
      by_cases hi : i ∈ E
      · simp [hi, hy_mem i hi, (le_setMax hi).trans_lt ha]
      · simp [hi, hy_notMem i hi]
    have hord_k_lt_a : ordStat y E.ncard < a := by
      rw [← setMax_compl_upperTailSet_eq_ordStat y hE_lt.le, ← hE_eq]
      have hmax_y : setMax E y = setMax E x := setMax_congr rfl fun i hi ↦ hy_mem i hi
      rwa [hmax_y]
    have hord_succ_eq_a : ordStat y (E.ncard + 1) = a := by
      rw [ordStat_succ_of_lt y hE_lt]
      have hge_a : a ≤ y (Tuple.sort y ⟨E.ncard, hE_lt⟩) :=
        not_lt.mp fun hlt ↦ lt_irrefl E.ncard ((hlt_ord ⟨E.ncard, hE_lt⟩).mp hlt)
      have hle_a : y (Tuple.sort y ⟨E.ncard, hE_lt⟩) ≤ a := by
        by_cases hmem : Tuple.sort y ⟨E.ncard, hE_lt⟩ ∈ E
        · rw [hy_mem _ hmem]; exact (le_setMax hmem).trans ha.le
        · rw [hy_notMem _ hmem]
      exact le_antisymm hle_a hge_a
    have hk_psi : E.ncard ∈ psiSet y :=
      mem_psiSet_iff.mpr (Or.inl ⟨hE_lt, hord_succ_eq_a ▸ hord_k_lt_a⟩)
    exact ⟨E.ncard, hk_psi, hE_eq.symm⟩

/-- Global characterization theorem on `Fin n` (`n ≠ 0`): an FCA `𝒜` satisfies
`𝒜.genSurvivalFun μ x α = μ.survivalFun x α` for every positive monotone set measure `μ`, every
input vector `x : Fin n → ℝ≥0`, and every threshold `α : ℝ≥0` if and only if
`𝒜 = CondAggregationFamily.max (Fin n)`. -/
theorem eq_max_iff_forall_genSurvivalFun_eq_survivalFun [NeZero n]
    (𝒜 : CondAggregationFamily (Fin n)) :
    𝒜 = CondAggregationFamily.max (Fin n) ↔
      ∀ (μ : MonotoneMeasure (Fin n)), μ.IsPositive →
        ∀ (x : Fin n → ℝ≥0) (α : ℝ≥0), 𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  refine ⟨fun h μ _ x α ↦ by rw [h, CondAggregationFamily.genSurvivalFun_max], fun hall ↦ ?_⟩
  have hchain : ∀ x : Fin n → ℝ≥0, IsMaxOnJumpChain 𝒜 x := fun x ↦
    (forall_genSurvivalFun_eq_survivalFun_iff 𝒜 x).mp fun μ hμ ↦ hall μ hμ x
  have hsets : 𝒜.sets = Set.univ := by
    refine eq_univ_of_forall fun E ↦ ?_
    have hmem := mem_jumpChain_of_perturbed_vec (0 : Fin n → ℝ≥0) E (a := 1) (by simp)
    exact (isMaxOnJumpChain_iff.mp (hchain _)).1 hmem
  refine CondAggregationFamily.ext hsets (funext₂ fun E x ↦ ?_)
  rw [CondAggregationFamily.max_op]
  let a : ℝ≥0 := setMax E x + 1
  have ha : setMax E x < a := lt_add_one (setMax E x)
  let y : Fin n → ℝ≥0 := fun i ↦ E.indicator x i + Eᶜ.indicator (fun _ ↦ a) i
  rcases mem_jumpChain_of_perturbed_vec x E ha with ⟨k, hk_psi, hE_eq⟩
  have hEy_op : 𝒜.op E y = setMax E y := by
    rw [← hE_eq]
    exact (isMaxOnJumpChain_iff.mp (hchain y)).2.1 k hk_psi
  have hEqOn : ∀ i ∈ E, x i = y i := fun i hi ↦ by
    simp [y, indicator_of_mem hi, indicator_of_notMem (notMem_compl_iff.mpr hi)]
  have hE_mem : E ∈ 𝒜.sets := hsets ▸ mem_univ E
  calc 𝒜.op E x
      = 𝒜.op E (E.indicator x) := (𝒜.op_indicator_self hE_mem x).symm
    _ = 𝒜.op E (E.indicator y) := 𝒜.op_congr_on hE_mem fun i hi ↦ by
        rw [indicator_of_mem hi, indicator_of_mem hi, hEqOn i hi]
    _ = 𝒜.op E y := 𝒜.op_indicator_self hE_mem y
    _ = setMax E y := hEy_op
    _ = setMax E (E.indicator y) := (setMax_indicator_self E y).symm
    _ = setMax E (E.indicator x) := setMax_congr rfl fun i hi ↦ by
        rw [indicator_of_mem hi, indicator_of_mem hi, (hEqOn i hi).symm]
    _ = setMax E x := setMax_indicator_self E x

/-- Symmetric statement of `eq_max_iff_forall_genSurvivalFun_eq_survivalFun` quantifying over `x`
first and `μ` second. -/
theorem forall_vec_genSurvivalFun_eq_survivalFun_iff_eq_max [NeZero n]
    (𝒜 : CondAggregationFamily (Fin n)) :
    (∀ (x : Fin n → ℝ≥0) (μ : MonotoneMeasure (Fin n)), μ.IsPositive →
        ∀ α : ℝ≥0, 𝒜.genSurvivalFun μ x α = μ.survivalFun x α) ↔
      𝒜 = CondAggregationFamily.max (Fin n) :=
  ⟨fun h ↦ (eq_max_iff_forall_genSurvivalFun_eq_survivalFun 𝒜).mpr fun μ hμ x ↦ h x μ hμ,
    fun h x μ hμ ↦ (eq_max_iff_forall_genSurvivalFun_eq_survivalFun 𝒜).mp h μ hμ x⟩

/-- All-measures variant of `eq_max_iff_forall_genSurvivalFun_eq_survivalFun` (including `μ = 0`).
-/
theorem eq_max_iff_forall_genSurvivalFun_eq_survivalFun_all_measures [NeZero n]
    (𝒜 : CondAggregationFamily (Fin n)) :
    𝒜 = CondAggregationFamily.max (Fin n) ↔
      ∀ (μ : MonotoneMeasure (Fin n)) (x : Fin n → ℝ≥0) (α : ℝ≥0),
        𝒜.genSurvivalFun μ x α = μ.survivalFun x α := by
  refine ⟨fun h μ x α ↦ by rw [h, CondAggregationFamily.genSurvivalFun_max], fun h ↦ ?_⟩
  exact (eq_max_iff_forall_genSurvivalFun_eq_survivalFun 𝒜).mpr fun μ _ x α ↦ h μ x α

end SetMonotoneAndGlobalCharacterization

end Papers.arxiv_2103_05627

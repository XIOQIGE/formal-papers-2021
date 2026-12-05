module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Renegar, Song Zhou, "A Different
   Perspective On The Stochastic Convex Feasibility Problem", arXiv:2108.12029,
   https://arxiv.org/abs/2108.12029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12029.Growth

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.ProductMeasure

/-!
# High-Confidence Polyak Feasibility Method

This module formalizes the high-confidence Polyak feasibility algorithm `confidentPFM` and its
probabilistic and deterministic complexity guarantees from Section 4 of Renegar and Zhou ("A
Different Perspective On The Stochastic Convex Feasibility Problem", `arXiv:2108.12029`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_12029.confidentPFMNoError`,
  `Papers.arxiv_2108_12029.confidentPFMNoError_def`,
  `Papers.arxiv_2108_12029.confidentPFMNoError_iff`: error-free trajectory predicate
  requiring `1 - Γ ≤ P.real (sublevelSet f x_m ε_m)` at every step `m : ℕ`.
* `Papers.arxiv_2108_12029.confidentPFM_step_error_prob_le`,
  `Papers.arxiv_2108_12029.one_sub_pow_confidentBatchSize_le`,
  `Papers.arxiv_2108_12029.tsum_confident_error_bound_lt`,
  `Papers.arxiv_2108_12029.confidentPFM_prob_error_lt`,
  `Papers.arxiv_2108_12029.lt_confidentPFM_prob_noError`,
  `Papers.arxiv_2108_12029.confidentPFM_prob_noError`: per-step quantile error bound,
  dynamic batch-size tail bound, telescoping series bound, and high-confidence `1 - α`
  guarantee across the infinite product measure `confidentPFMMeasure P Γ α`.
* `Papers.arxiv_2108_12029.confidentPFM_stage_steps_le`,
  `Papers.arxiv_2108_12029.confidentPFM_iter_bound`: deterministic stage-gap and global
  general iteration bounds.
* `Papers.arxiv_2108_12029.confidentPFM_growth_iter_bound`: deterministic iteration complexity
  bound on error-free trajectories under Hölderian growth (`HasHolderGrowth`).

## Source correspondence

Read against `stochastic_convex_feasibility.tex`:

* Section 4 (``, ``, ``, ``,
  ``): `confidentPFMNoError`, `confidentPFM_prob_error_lt`,
  `confidentPFM_prob_noError`, `confidentPFM_iter_bound`, and `confidentPFM_growth_iter_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Finset
open scoped ENNReal

namespace Papers.arxiv_2108_12029

/-! ### Error-free trajectories -/

section ErrorFree

/-- Error-free trajectory predicate for `confidentPFM`: at every step `m : ℕ`, the empirical
sublevel event `{ ω | f ω (x_m) ≤ ε_m }` has `P`-probability at least `1 - Γ`. -/
def confidentPFMNoError {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (f : Ω → E → ℝ) (g : Ω → E → E)
    {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) : Prop :=
  ∀ m : ℕ, 1 - Γ ≤ P.real (sublevelSet f
    (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)
    (confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m))

/-- Defining formula for `confidentPFMNoError`. -/
theorem confidentPFMNoError_def {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (f : Ω → E → ℝ) (g : Ω → E → E)
    {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) :
    confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq =
      (∀ m : ℕ, 1 - Γ ≤ P.real (sublevelSet f
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)
        (confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m))) := rfl

/-- Equivalence characterization for `confidentPFMNoError`. -/
@[simp, grind =] theorem confidentPFMNoError_iff {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (f : Ω → E → ℝ) (g : Ω → E → E)
    {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (x₀ : E) (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) :
    confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq ↔
      ∀ m : ℕ, 1 - Γ ≤ P.real (sublevelSet f
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)
        (confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)) := Iff.rfl

end ErrorFree

/-! ### High-confidence error probability bound -/

section HighConfidenceProb

private lemma sublevelSet_prob_mono {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (f : Ω → E → ℝ) (x : E) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    P.real (sublevelSet f x t₁) ≤ P.real (sublevelSet f x t₂) :=
  measureReal_mono (sublevelSet_mono f x ht) (measure_ne_top P _)

private lemma sublevelSet_prob_set_nonempty {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → E → ℝ) (x : E)
    {Γ : ℝ} (hΓ₀ : 0 < Γ) :
    { t : ℝ | 1 - Γ ≤ P.real (sublevelSet f x t) }.Nonempty := by
  let A : ℕ → Set Ω := fun n ↦ sublevelSet f x (n : ℝ)
  have hA_mono : Monotone A := fun m n hmn ↦ sublevelSet_mono f x (Nat.cast_le.2 hmn)
  have hA_univ : (⋃ n : ℕ, A n) = Set.univ := by
    ext ω
    simp only [A, Set.mem_iUnion, mem_sublevelSet_iff, Set.mem_univ, iff_true]
    exact exists_nat_ge (f ω x)
  have htend : Filter.Tendsto (fun n : ℕ ↦ P (A n)) Filter.atTop (nhds (1 : ℝ≥0∞)) := by
    simpa [Function.comp_def, hA_univ] using tendsto_measure_iUnion_atTop (μ := P) hA_mono
  have htend_real : Filter.Tendsto (fun n : ℕ ↦ P.real (A n)) Filter.atTop (nhds (1 : ℝ)) := by
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend
  obtain ⟨n, hn⟩ := (htend_real.eventually (Ioi_mem_nhds (sub_lt_self 1 hΓ₀))).exists
  exact ⟨(n : ℝ), hn.le⟩

private lemma sublevelSet_prob_set_bddBelow {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → E → ℝ) (x : E)
    (hf : Measurable (fun ω ↦ f ω x)) {Γ : ℝ} (hΓ₁ : Γ < 1) :
    BddBelow { t : ℝ | 1 - Γ ≤ P.real (sublevelSet f x t) } := by
  let B : ℕ → Set Ω := fun n ↦ sublevelSet f x (-(n : ℝ))
  have hB_anti : Antitone B := fun m n hmn ↦
    sublevelSet_mono f x (neg_le_neg (Nat.cast_le.2 hmn))
  have hB_meas : ∀ n : ℕ, NullMeasurableSet (B n) P := fun n ↦
    (measurableSet_sublevelSet hf _).nullMeasurableSet
  have hB_empty : (⋂ n : ℕ, B n) = ∅ := by
    ext ω
    simp only [B, Set.mem_iInter, mem_sublevelSet_iff, Set.mem_empty_iff_false, iff_false,
      not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-f ω x)
    exact ⟨n, by linarith⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ P (B n)) Filter.atTop (nhds (0 : ℝ≥0∞)) := by
    simpa [Function.comp_def, hB_empty] using
      tendsto_measure_iInter_atTop hB_meas hB_anti ⟨0, measure_ne_top P _⟩
  have htend_real : Filter.Tendsto (fun n : ℕ ↦ P.real (B n)) Filter.atTop (nhds (0 : ℝ)) := by
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  obtain ⟨N, hN⟩ := (htend_real.eventually (Iio_mem_nhds (sub_pos.2 hΓ₁))).exists
  refine ⟨-(N : ℝ), fun t ht ↦ ?_⟩
  by_contra! hlt
  have hle : P.real (sublevelSet f x t) ≤ P.real (B N) :=
    sublevelSet_prob_mono P f x hlt.le
  exact not_le.2 (hle.trans_lt hN) ht

private lemma sublevelSet_prob_sInf_mem {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → E → ℝ) (x : E)
    (hf : Measurable (fun ω ↦ f ω x)) (Γ : ℝ)
    (hS_ne : { t : ℝ | 1 - Γ ≤ P.real (sublevelSet f x t) }.Nonempty) :
    1 - Γ ≤ P.real (sublevelSet f x (sInf { t : ℝ | 1 - Γ ≤ P.real (sublevelSet f x t) })) := by
  set S : Set ℝ := { t : ℝ | 1 - Γ ≤ P.real (sublevelSet f x t) }
  set t₀ : ℝ := sInf S
  let C : ℕ → Set Ω := fun n ↦ sublevelSet f x (t₀ + 1 / ((n + 1 : ℕ) : ℝ))
  have hC_anti : Antitone C := by
    intro m n hmn
    refine sublevelSet_mono f x (add_le_add_right ?_ t₀)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  have hC_meas : ∀ n : ℕ, NullMeasurableSet (C n) P := fun n ↦
    (measurableSet_sublevelSet hf _).nullMeasurableSet
  have hC_inter : (⋂ n : ℕ, C n) = sublevelSet f x t₀ := by
    ext ω
    simp only [C, Set.mem_iInter, mem_sublevelSet_iff]
    constructor
    · intro h
      by_contra! hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have hle := h n
      push_cast at hle
      linarith
    · intro h n
      have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ P (C n)) Filter.atTop
      (nhds (P (sublevelSet f x t₀))) := by
    simpa [Function.comp_def, hC_inter] using
      tendsto_measure_iInter_atTop hC_meas hC_anti ⟨0, measure_ne_top P _⟩
  have htend_real : Filter.Tendsto (fun n : ℕ ↦ P.real (C n)) Filter.atTop
      (nhds (P.real (sublevelSet f x t₀))) := by
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend
  have hle_C : ∀ n : ℕ, 1 - Γ ≤ P.real (C n) := by
    intro n
    have hlt : t₀ < t₀ + 1 / ((n + 1 : ℕ) : ℝ) := lt_add_of_pos_right t₀ (by positivity)
    obtain ⟨s, hs_mem, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact hs_mem.trans (sublevelSet_prob_mono P f x hs_lt.le)
  exact ge_of_tendsto htend_real (Filter.Eventually.of_forall hle_C)

private lemma sublevelSet_prob_lt_sInf_le {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → E → ℝ) (x : E) (Γ : ℝ)
    (hS_bdd : BddBelow { t : ℝ | 1 - Γ ≤ P.real (sublevelSet f x t) }) :
    P.real { ω | f ω x < sInf { t : ℝ | 1 - Γ ≤ P.real (sublevelSet f x t) } } ≤ 1 - Γ := by
  set S : Set ℝ := { t : ℝ | 1 - Γ ≤ P.real (sublevelSet f x t) }
  set t₀ : ℝ := sInf S
  let D : ℕ → Set Ω := fun n ↦ sublevelSet f x (t₀ - 1 / ((n + 1 : ℕ) : ℝ))
  have hD_mono : Monotone D := by
    intro m n hmn
    refine sublevelSet_mono f x (sub_le_sub_left ?_ t₀)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  have hD_union : (⋃ n : ℕ, D n) = { ω | f ω x < t₀ } := by
    ext ω
    constructor
    · intro hω
      rw [Set.mem_iUnion] at hω
      obtain ⟨n, hn⟩ := hω
      rw [mem_sublevelSet_iff] at hn
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      exact lt_of_le_of_lt hn (sub_lt_self t₀ hpos)
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
      rw [Set.mem_iUnion]
      refine ⟨n, ?_⟩
      rw [mem_sublevelSet_iff, Nat.cast_add, Nat.cast_one]
      linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ P (D n)) Filter.atTop
      (nhds (P { ω | f ω x < t₀ })) := by
    simpa [Function.comp_def, hD_union] using tendsto_measure_iUnion_atTop hD_mono
  have htend_real : Filter.Tendsto (fun n : ℕ ↦ P.real (D n)) Filter.atTop
      (nhds (P.real { ω | f ω x < t₀ })) := by
    simpa [Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal (measure_ne_top P _)).comp htend
  have hle_D : ∀ n : ℕ, P.real (D n) ≤ 1 - Γ := by
    intro n
    have hlt : t₀ - 1 / ((n + 1 : ℕ) : ℝ) < t₀ := sub_lt_self t₀ (by positivity)
    have hnot : t₀ - 1 / ((n + 1 : ℕ) : ℝ) ∉ S :=
      fun h ↦ absurd (csInf_le hS_bdd h) (not_le.2 hlt)
    exact (not_le.1 hnot).le
  exact le_of_tendsto htend_real (Filter.Eventually.of_forall hle_D)

/-- Per-step quantile error bound: for any fixed `x : E` and minibatch size `L ≥ 1`, the i.i.d.
product probability that `batchMaxVal f hL w x` produces a sublevel probability strictly below
`1 - Γ` is at most `(1 - Γ) ^ L`. -/
theorem confidentPFM_step_error_prob_le
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → E → ℝ} (x : E) (hf : Measurable (fun ω ↦ f ω x))
    {Γ : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) {L : ℕ} (hL : 1 ≤ L) :
    (Measure.pi (fun _ : Fin L ↦ P)).real
      { w | P.real (sublevelSet f x (batchMaxVal f hL w x)) < 1 - Γ } ≤ (1 - Γ) ^ L := by
  set S : Set ℝ := { t : ℝ | 1 - Γ ≤ P.real (sublevelSet f x t) }
  have hS_ne : S.Nonempty := sublevelSet_prob_set_nonempty P f x hΓ₀
  have hS_bdd : BddBelow S := sublevelSet_prob_set_bddBelow P f x hf hΓ₁
  set t₀ : ℝ := sInf S
  have ht₀_mem : 1 - Γ ≤ P.real (sublevelSet f x t₀) :=
    sublevelSet_prob_sInf_mem P f x hf Γ hS_ne
  have hlt_le : P.real { ω | f ω x < t₀ } ≤ 1 - Γ :=
    sublevelSet_prob_lt_sInf_le P f x Γ hS_bdd
  have hsub : { w : Fin L → Ω | P.real (sublevelSet f x (batchMaxVal f hL w x)) < 1 - Γ } ⊆
      Set.pi Set.univ (fun _ : Fin L ↦ { ω | f ω x < t₀ }) := by
    intro w hw
    have hmax_lt : batchMaxVal f hL w x < t₀ := by
      by_contra! hle
      have hge : 1 - Γ ≤ P.real (sublevelSet f x (batchMaxVal f hL w x)) :=
        ht₀_mem.trans (sublevelSet_prob_mono P f x hle)
      exact not_le.2 hw hge
    intro ℓ _
    exact (le_batchMaxVal f hL w x ℓ).trans_lt hmax_lt
  have hmono : (Measure.pi (fun _ : Fin L ↦ P)).real
      { w : Fin L → Ω | P.real (sublevelSet f x (batchMaxVal f hL w x)) < 1 - Γ } ≤
      (Measure.pi (fun _ : Fin L ↦ P)).real
        (Set.pi Set.univ (fun _ : Fin L ↦ { ω | f ω x < t₀ })) :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hpi : (Measure.pi (fun _ : Fin L ↦ P)).real
      (Set.pi Set.univ (fun _ : Fin L ↦ { ω | f ω x < t₀ })) =
      (P.real { ω | f ω x < t₀ }) ^ L := by
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow, measureReal_def]
  exact hmono.trans (hpi ▸ pow_le_pow_left₀ measureReal_nonneg hlt_le L)

/-- Dynamic batch-size tail bound: `(1 - Γ) ^ confidentBatchSize Γ α m ≤ α / (2 * (m + 1)^2)`
for `0 < Γ < 1` and `0 < α < 1`. -/
theorem one_sub_pow_confidentBatchSize_le
    {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1) (m : ℕ) :
    (1 - Γ) ^ confidentBatchSize Γ α m ≤ α / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) := by
  set L : ℕ := confidentBatchSize Γ α m
  set c : ℝ := 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / α
  have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.succ_pos m)
  have hm2 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hm
  have hc_gt : 1 < c := by
    have hlt : α < 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact (one_lt_div hα₀).2 hlt
  have hc_pos : 0 < c := by positivity
  have hlog_pos : 0 < Real.log c := Real.log_pos hc_gt
  have hceil : (1 / Γ) * Real.log c ≤ (L : ℝ) := by
    dsimp [L]
    rw [confidentBatchSize_def]
    exact Nat.le_ceil _
  have hΓ_mul : Real.log c ≤ (L : ℝ) * Γ := by
    calc Real.log c = Γ * ((1 / Γ) * Real.log c) := by
          have hΓ_ne : Γ ≠ 0 := hΓ₀.ne'
          field_simp
      _ ≤ Γ * (L : ℝ) := mul_le_mul_of_nonneg_left hceil hΓ₀.le
      _ = (L : ℝ) * Γ := mul_comm _ _
  have hlog_one_sub : Real.log (1 - Γ) ≤ -Γ := by
    have h1 := Real.log_le_sub_one_of_pos (sub_pos.2 hΓ₁)
    linarith
  have hexp_arg : (L : ℝ) * Real.log (1 - Γ) ≤ -Real.log c := by
    calc (L : ℝ) * Real.log (1 - Γ)
        ≤ (L : ℝ) * (-Γ) := mul_le_mul_of_nonneg_left hlog_one_sub (Nat.cast_nonneg L)
      _ = -((L : ℝ) * Γ) := by ring
      _ ≤ -Real.log c := neg_le_neg hΓ_mul
  have hexp := Real.exp_le_exp.2 hexp_arg
  rw [mul_comm (L : ℝ) (Real.log (1 - Γ)), ← Real.rpow_def_of_pos (sub_pos.2 hΓ₁),
    Real.rpow_natCast] at hexp
  rw [Real.exp_neg, Real.exp_log hc_pos, inv_div] at hexp
  exact hexp

private def telescopeTerm (m : ℕ) : ℝ :=
  if m = 0 then 1 else 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))

private lemma sum_range_add_one_telescopeTerm (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), telescopeTerm m = 2 - 1 / ((N + 1 : ℕ) : ℝ) := by
  induction N with
  | zero =>
    simp [telescopeTerm]
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [telescopeTerm, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

private lemma one_div_succ_sq_le_telescopeTerm (m : ℕ) :
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ telescopeTerm m := by
  cases m with
  | zero =>
    simp [telescopeTerm]
  | succ k =>
    simp only [telescopeTerm, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    push_cast
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith

private lemma sum_range_one_div_succ_sq_le (K : ℕ) :
    ∑ m ∈ Finset.range K, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 7 / 4 := by
  rcases K with _ | _ | N
  · simp
    norm_num
  · simp
    norm_num
  · let d : ℕ → ℝ := fun m ↦ telescopeTerm m - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2
    have hd_nonneg : ∀ m ∈ Finset.range (N + 2), 0 ≤ d m := fun m _ ↦
      sub_nonneg.2 (one_div_succ_sq_le_telescopeTerm m)
    have h1_mem : 1 ∈ Finset.range (N + 2) := Finset.mem_range.2 (by omega)
    have hd1_le : d 1 ≤ ∑ m ∈ Finset.range (N + 2), d m :=
      Finset.single_le_sum hd_nonneg h1_mem
    have hd1_eq : d 1 = 1 / 4 := by
      simp [d, telescopeTerm]
      norm_num
    have hsum_sub : ∑ m ∈ Finset.range (N + 2), d m =
        (∑ m ∈ Finset.range (N + 2), telescopeTerm m) -
          ∑ m ∈ Finset.range (N + 2), (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_sub_distrib]
    have htel : ∑ m ∈ Finset.range (N + 2), telescopeTerm m ≤ 2 := by
      rw [sum_range_add_one_telescopeTerm (N + 1)]
      have hpos : (0 : ℝ) ≤ 1 / ((N + 2 : ℕ) : ℝ) := by positivity
      linarith
    linarith

private lemma summable_one_div_succ_sq :
    Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) sum_range_one_div_succ_sq_le

private lemma summable_confident_error_bound (α : ℝ) :
    Summable (fun m : ℕ ↦ α / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) := by
  have hEq : (fun m : ℕ ↦ α / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) =
      fun m : ℕ ↦ (α / 2) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    ext m
    ring
  rw [hEq]
  exact summable_one_div_succ_sq.mul_left (α / 2)

/-- Strict union-bound series inequality `∑' m : ℕ, α / (2 * (m + 1)^2) < α` for `0 < α`. -/
theorem tsum_confident_error_bound_lt {α : ℝ} (hα₀ : 0 < α) :
    ∑' m : ℕ, α / (2 * ((m + 1 : ℕ) : ℝ) ^ 2) < α := by
  have hle : ∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 7 / 4 :=
    summable_one_div_succ_sq.tsum_le_of_sum_range_le sum_range_one_div_succ_sq_le
  have hlt : ∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 < 2 := by linarith
  have hEq : (fun m : ℕ ↦ α / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) =
      fun m : ℕ ↦ (α / 2) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    ext m
    ring
  rw [hEq, tsum_mul_left]
  nlinarith

private lemma measurable_prob_sublevelSet
    {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace E]
    {f : Ω → E → ℝ} (hf_meas : Measurable (Function.uncurry f)) :
    Measurable (fun p : E × ℝ ↦ P.real (sublevelSet f p.1 p.2)) := by
  have hs : MeasurableSet { q : Ω × (E × ℝ) | f q.1 q.2.1 ≤ q.2.2 } :=
    measurableSet_le
      (hf_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (measurable_snd.comp measurable_snd)
  have hm : Measurable (fun p : E × ℝ ↦
      P ((fun ω ↦ (ω, p)) ⁻¹' { q : Ω × (E × ℝ) | f q.1 q.2.1 ≤ q.2.2 })) :=
    measurable_measure_prodMk_right hs
  have hEq : (fun p : E × ℝ ↦
      P ((fun ω ↦ (ω, p)) ⁻¹' { q : Ω × (E × ℝ) | f q.1 q.2.1 ≤ q.2.2 })) =
      fun p : E × ℝ ↦ P (sublevelSet f p.1 p.2) := by
    ext p
    rw [sublevelSet_def]
    rfl
  rw [hEq] at hm
  exact ENNReal.measurable_toReal.comp hm

private lemma confidentPFMMeasure_step_error_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E) (hg_meas : Measurable (Function.uncurry g))
    (x₀ : E) {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (m : ℕ) :
    (confidentPFMMeasure P Γ α) { ωSeq | P.real (sublevelSet f
      (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)
      (confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)) < 1 - Γ } ≤
      ENNReal.ofReal ((1 - Γ) ^ confidentBatchSize Γ α m) := by
  let L : ℕ → ℕ := confidentBatchSize Γ α
  have hL : ∀ k, 1 ≤ L k := confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁
  let X : ℕ → Type _ := fun k ↦ Fin (L k) → Ω
  let μ : ∀ k : ℕ, Measure (X k) := fun k ↦ Measure.pi fun _ : Fin (L k) ↦ P
  let ι : Type := { k : ℕ // k ≠ m }
  let e : Option ι ≃ ℕ :=
    { toFun := fun o ↦ Option.elim o m Subtype.val
      invFun := fun k ↦ if h : k = m then none else some ⟨k, h⟩
      left_inv := by
        rintro (_ | ⟨k, hk⟩)
        · simp
        · dsimp
          split_ifs with h
          · exact absurd h hk
          · rfl
      right_inv := by
        intro k
        by_cases hk : k = m
        · subst hk
          simp
        · dsimp
          split_ifs
          rfl }
  let φ : (∀ k : ℕ, X k) → X m × (∀ i : ι, X i.1) :=
    fun ωSeq ↦ (ωSeq m, fun i : ι ↦ ωSeq i.1)
  have hφ_meas : Measurable φ :=
    (measurable_pi_apply m).prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
  have hφ_map : (Measure.infinitePi μ).map φ =
      (μ m).prod (Measure.infinitePi fun i : ι ↦ μ i.1) := by
    refine Measure.ext fun s hs ↦ ?_
    have hs' : MeasurableSet (s : Set (X (e none) × (∀ i : ι, X (e (some i))))) := hs
    have hψ_meas : Measurable
        (fun y : ∀ o : Option ι, X (e o) ↦ (y none, fun i ↦ y (some i))) :=
      (measurable_pi_apply none).prodMk
        (Measurable.of_eval fun i ↦ measurable_pi_apply (some i))
    have hpre_eq : (MeasurableEquiv.piCongrLeft X e) ⁻¹' (φ ⁻¹' s) =
        (fun y : ∀ o : Option ι, X (e o) ↦ (y none, fun i ↦ y (some i))) ⁻¹'
          (s : Set (X (e none) × (∀ i : ι, X (e (some i))))) := by
      ext y
      simp only [Set.mem_preimage]
      have hpair : φ (MeasurableEquiv.piCongrLeft X e y) = (y none, fun i ↦ y (some i)) :=
        Prod.ext (MeasurableEquiv.piCongrLeft_apply_apply e y none)
          (funext fun i ↦ MeasurableEquiv.piCongrLeft_apply_apply e y (some i))
      rw [hpair]
      rfl
    rw [Measure.map_apply hφ_meas hs, ← Measure.infinitePi_map_piCongrLeft μ e,
      Measure.map_apply (MeasurableEquiv.piCongrLeft X e).measurable (hφ_meas hs),
      hpre_eq, ← Measure.map_apply hψ_meas hs',
      TauCeti.MeasureTheory.Measure.infinitePi_map_none_some (fun o : Option ι ↦ μ (e o))]
    rfl
  let reconstruct : X m × (∀ i : ι, X i.1) → (∀ k : ℕ, X k) :=
    fun p k ↦ if h : k = m then h ▸ p.1 else p.2 ⟨k, h⟩
  have hrec_meas : Measurable reconstruct := by
    refine Measurable.of_eval fun k ↦ ?_
    by_cases hk : k = m
    · subst hk
      simpa [reconstruct] using measurable_fst
    · have hfun : (fun p : X m × (∀ i : ι, X i.1) ↦ reconstruct p k) =
          (fun f : ∀ i : ι, X i.1 ↦ f ⟨k, hk⟩) ∘ Prod.snd := by
        ext p
        dsimp [reconstruct]
        split_ifs
        rfl
      rw [hfun]
      exact (measurable_pi_apply (⟨k, hk⟩ : ι)).comp measurable_snd
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  let w₀ : X m := fun _ ↦ ω₀
  let xOfRest : (∀ i : ι, X i.1) → E :=
    fun rest ↦ confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ (reconstruct (w₀, rest)) m
  have hxOfRest_meas : Measurable xOfRest :=
    (measurable_confidentPFMIter hΓ₀ hΓ₁ hα₀ hα₁ hf_meas hg_meas x₀ m).comp
      (hrec_meas.comp (measurable_const.prodMk measurable_id))
  let E_prod : Set (X m × (∀ i : ι, X i.1)) :=
    { p | P.real (sublevelSet f (xOfRest p.2) (batchMaxVal f (hL m) p.1 (xOfRest p.2))) < 1 - Γ }
  have hE_prod_meas : MeasurableSet E_prod := by
    have hpair : Measurable (fun p : X m × (∀ i : ι, X i.1) ↦
        (xOfRest p.2, batchMaxVal f (hL m) p.1 (xOfRest p.2))) :=
      (hxOfRest_meas.comp measurable_snd).prodMk
        ((measurable_batchMaxVal_prod (hL m) hf_meas).comp
          (measurable_fst.prodMk (hxOfRest_meas.comp measurable_snd)))
    exact measurableSet_lt ((measurable_prob_sublevelSet P hf_meas).comp hpair) measurable_const
  have hpre : { ωSeq : ∀ k : ℕ, X k | P.real (sublevelSet f
      (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)
      (confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)) < 1 - Γ } = φ ⁻¹' E_prod := by
    ext ωSeq
    have hx_eq : confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m =
        xOfRest (fun i : ι ↦ ωSeq i.1) := by
      refine confidentPFMIter_eq_of_eq_lt f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ fun j hj ↦ ?_
      simp [reconstruct, Nat.ne_of_lt hj]
    have heps_eq : confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m =
        batchMaxVal f (hL m) (ωSeq m) (xOfRest (fun i : ι ↦ ωSeq i.1)) := by
      rw [confidentPFMEps_def, hx_eq]
    simp only [Set.mem_preimage, E_prod]
    change P.real (sublevelSet f
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)
        (confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)) < 1 - Γ ↔
      P.real (sublevelSet f (xOfRest (fun i : ι ↦ ωSeq i.1))
        (batchMaxVal f (hL m) (ωSeq m) (xOfRest (fun i : ι ↦ ωSeq i.1)))) < 1 - Γ
    rw [hx_eq, heps_eq]
  rw [confidentPFMMeasure_def]
  change (Measure.infinitePi μ) _ ≤ ENNReal.ofReal ((1 - Γ) ^ L m)
  rw [hpre, ← Measure.map_apply hφ_meas hE_prod_meas, hφ_map,
    Measure.prod_apply_symm hE_prod_meas]
  have hslice : ∀ rest : (∀ i : ι, X i.1),
      (μ m) ((fun w ↦ (w, rest)) ⁻¹' E_prod) ≤ ENNReal.ofReal ((1 - Γ) ^ L m) := by
    intro rest
    rw [← ofReal_measureReal (measure_ne_top (μ m) _)]
    exact ENNReal.ofReal_le_ofReal
      (confidentPFM_step_error_prob_le P (xOfRest rest) hf_meas.of_uncurry_right hΓ₀ hΓ₁ (hL m))
  calc ∫⁻ rest, (μ m) ((fun w ↦ (w, rest)) ⁻¹' E_prod) ∂(Measure.infinitePi fun i : ι ↦ μ i.1)
      ≤ ∫⁻ _rest, ENNReal.ofReal ((1 - Γ) ^ L m) ∂(Measure.infinitePi fun i : ι ↦ μ i.1) :=
        lintegral_mono hslice
    _ = ENNReal.ofReal ((1 - Γ) ^ L m) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Strict error probability bound: under `confidentPFMMeasure P Γ α`, the probability that
`confidentPFM` makes at least one error (`¬ confidentPFMNoError ...`) is strictly less than `α`. -/
theorem confidentPFM_prob_error_lt
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E) (hg_meas : Measurable (Function.uncurry g))
    (x₀ : E) {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1) :
    (confidentPFMMeasure P Γ α).real
      { ωSeq | ¬ confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq } < α := by
  let errEvent : ℕ → Set ((m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) :=
    fun m ↦ { ωSeq | P.real (sublevelSet f
      (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)
      (confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)) < 1 - Γ }
  have hUnion : { ωSeq | ¬ confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq } =
      ⋃ m : ℕ, errEvent m := by
    ext ωSeq
    simp only [errEvent, confidentPFMNoError_iff, not_forall, not_le, Set.mem_iUnion]
    rfl
  have hmeas_lt : (confidentPFMMeasure P Γ α)
      { ωSeq | ¬ confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq } < ENNReal.ofReal α := by
    rw [hUnion]
    calc (confidentPFMMeasure P Γ α) (⋃ m : ℕ, errEvent m)
        ≤ ∑' m : ℕ, (confidentPFMMeasure P Γ α) (errEvent m) := measure_iUnion_le errEvent
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((1 - Γ) ^ confidentBatchSize Γ α m) :=
          tsum_le_tsum fun m ↦
            confidentPFMMeasure_step_error_le P f hf_meas g hg_meas x₀ hΓ₀ hΓ₁ hα₀ hα₁ m
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (α / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
          tsum_le_tsum fun m ↦
            ENNReal.ofReal_le_ofReal (one_sub_pow_confidentBatchSize_le hΓ₀ hΓ₁ hα₀ hα₁ m)
      _ = ENNReal.ofReal (∑' m : ℕ, α / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ div_nonneg hα₀.le (by positivity))
            (summable_confident_error_bound α)).symm
      _ < ENNReal.ofReal α :=
          (ENNReal.ofReal_lt_ofReal_iff hα₀).2 (tsum_confident_error_bound_lt hα₀)
  rw [measureReal_def]
  exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hmeas_lt).trans_eq
    (ENNReal.toReal_ofReal hα₀.le)

/-- Strict high-confidence guarantee: under `confidentPFMMeasure P Γ α`, the probability that
`confidentPFM` makes no errors is strictly greater than `1 - α`. -/
theorem lt_confidentPFM_prob_noError
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E) (hg_meas : Measurable (Function.uncurry g))
    (x₀ : E) {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1) :
    1 - α < (confidentPFMMeasure P Γ α).real
      { ωSeq | confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq } := by
  have hmeas : MeasurableSet
      { ωSeq | confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq } := by
    have hInter : { ωSeq | confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq } =
        ⋂ m : ℕ, { ωSeq | 1 - Γ ≤ P.real (sublevelSet f
          (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)
          (confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m)) } := by
      ext ωSeq
      simp [confidentPFMNoError_iff]
    rw [hInter]
    refine MeasurableSet.iInter fun m ↦ measurableSet_le measurable_const ?_
    exact (measurable_prob_sublevelSet P hf_meas).comp
      ((measurable_confidentPFMIter hΓ₀ hΓ₁ hα₀ hα₁ hf_meas hg_meas x₀ m).prodMk
        (measurable_confidentPFMEps hΓ₀ hΓ₁ hα₀ hα₁ hf_meas hg_meas x₀ m))
  have hcompl : (confidentPFMMeasure P Γ α).real
      { ωSeq | ¬ confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq } =
      1 - (confidentPFMMeasure P Γ α).real
        { ωSeq | confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq } := by
    have huniv : (confidentPFMMeasure P Γ α).real Set.univ = 1 := by
      simp [measureReal_def]
    rw [← huniv]
    exact measureReal_compl hmeas
  have herr := confidentPFM_prob_error_lt P f hf_meas g hg_meas x₀ hΓ₀ hΓ₁ hα₀ hα₁
  linarith

/-- High-confidence guarantee: under `confidentPFMMeasure P Γ α`, the probability that
`confidentPFM` makes no errors is at least `1 - α`. -/
theorem confidentPFM_prob_noError
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (g : Ω → E → E) (hg_meas : Measurable (Function.uncurry g))
    (x₀ : E) {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1) :
    1 - α ≤ (confidentPFMMeasure P Γ α).real
      { ωSeq | confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq } :=
  (lt_confidentPFM_prob_noError P f hf_meas g hg_meas x₀ hΓ₀ hΓ₁ hα₀ hα₁).le

end HighConfidenceProb

/-! ### Deterministic general iteration bound -/

section DeterministicIterBound

private lemma card_filter_lt_confidentPFMEps_shift_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω)
    (m₀ : ℕ) {e : ℝ} (he : 0 < e) (K : ℕ) :
    ((Finset.range K).filter
        (fun k ↦ e < confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k))).card ≤
      Nat.floor ((M * Metric.infDist
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m₀) (feasibleSet f) / e) ^ 2) := by
  classical
  have htel : (((Finset.range K).filter
      (fun k ↦ e < confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k))).card : ℝ) *
        (e / M) ^ 2 ≤
      Metric.infDist (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m₀) (feasibleSet f) ^ 2 -
        Metric.infDist
          (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + K)) (feasibleSet f) ^ 2 := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      have hmono : Metric.infDist
          (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + (k + 1))) (feasibleSet f) ^ 2 ≤
          Metric.infDist
            (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k)) (feasibleSet f) ^ 2 := by
        rw [show m₀ + (k + 1) = (m₀ + k) + 1 by omega, confidentPFMIter_def,
          confidentPFMIter_def]
        exact generalPolyakFMIter_infDist_sq_succ_le hf_conv hg_sub hz₀ hM_pos hLip
          (confidentBatchSize Γ α) (confidentBatchSize_pos hΓ₀ hΓ₁ hα₀ hα₁) ωSeq (m₀ + k)
      split_ifs with hk
      · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_succ, add_mul, one_mul]
        have hstep : Metric.infDist
            (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + (k + 1))) (feasibleSet f) ^ 2 ≤
            Metric.infDist
              (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k)) (feasibleSet f) ^ 2 -
              (confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k) / M) ^ 2 := by
          rw [show m₀ + (k + 1) = (m₀ + k) + 1 by omega]
          exact confidentPFMIter_infDist_sq_le hΓ₀ hΓ₁ hα₀ hα₁ hf_conv hg_sub hz₀ hM_pos
            hLip ωSeq (m₀ + k) (he.trans hk).le
        have hdiv : (e / M) ^ 2 ≤
            (confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k) / M) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg he.le hM_pos.le)
            (div_le_div_of_nonneg_right hk.le hM_pos.le) 2
        linarith
      · exact ih.trans (by linarith)
  have hle_m₀ : (((Finset.range K).filter
      (fun k ↦ e < confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k))).card : ℝ) *
        (e / M) ^ 2 ≤
      Metric.infDist
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m₀) (feasibleSet f) ^ 2 :=
    htel.trans (sub_le_self _ (sq_nonneg _))
  have hstep_pos : 0 < (e / M) ^ 2 := sq_pos_of_pos (div_pos he hM_pos)
  have hEq : (M * Metric.infDist
      (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m₀) (feasibleSet f) / e) ^ 2 =
      Metric.infDist
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m₀) (feasibleSet f) ^ 2 /
        (e / M) ^ 2 := by
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have he_ne : e ≠ 0 := he.ne'
    field_simp
  have hcard_le : (((Finset.range K).filter
      (fun k ↦ e < confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k))).card : ℝ) ≤
      (M * Metric.infDist
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m₀) (feasibleSet f) / e) ^ 2 := by
    rw [hEq, le_div_iff₀ hstep_pos]
    exact hle_m₀
  exact Nat.le_floor hcard_le

/-- Sharp stage-gap bound for `confidentPFM`: starting from any iterate `x_{m₀}`, the first
offset `Δm : ℕ` where `confidentPFMEps ... (m₀ + Δm) ≤ e` (`0 < e`) satisfies
`Δm ≤ Nat.floor ((M * Metric.infDist x_{m₀} (feasibleSet f) / e) ^ 2)`. -/
theorem confidentPFM_stage_steps_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ} (hM_pos : 0 < M)
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω)
    (m₀ : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ Δm : ℕ,
      Δm ≤ Nat.floor ((M * Metric.infDist
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m₀) (feasibleSet f) / e) ^ 2) ∧
      confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + Δm) ≤ e ∧
      ∀ k < Δm, e < confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k) := by
  classical
  set N : ℕ := Nat.floor ((M * Metric.infDist
    (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m₀) (feasibleSet f) / e) ^ 2)
  have hex : ∃ Δm : ℕ, confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + Δm) ≤ e := by
    by_contra! hgt
    have hfilt : (Finset.range (N + 1)).filter
        (fun k ↦ e < confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k)) =
        Finset.range (N + 1) :=
      Finset.filter_true_of_mem fun k _ ↦ hgt k
    have hcard := card_filter_lt_confidentPFMEps_shift_le f hf_conv g hg_sub hz₀ hM_pos hLip
      hΓ₀ hΓ₁ hα₀ hα₁ ωSeq m₀ he (N + 1)
    rw [hfilt, Finset.card_range] at hcard
    omega
  set Δm : ℕ := Nat.find hex
  have hΔm_eps : confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + Δm) ≤ e :=
    Nat.find_spec hex
  have hΔm_min : ∀ k < Δm, e < confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k) :=
    fun k hk ↦ not_le.1 (Nat.find_min hex hk)
  have hΔm_le : Δm ≤ N := by
    by_contra! hlt
    have hfilt : (Finset.range (N + 1)).filter
        (fun k ↦ e < confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k)) =
        Finset.range (N + 1) :=
      Finset.filter_true_of_mem fun k hk ↦
        hΔm_min k (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hlt)
    have hcard := card_filter_lt_confidentPFMEps_shift_le f hf_conv g hg_sub hz₀ hM_pos hLip
      hΓ₀ hΓ₁ hα₀ hα₁ ωSeq m₀ he (N + 1)
    rw [hfilt, Finset.card_range] at hcard
    omega
  exact ⟨Δm, hΔm_le, hΔm_eps, hΔm_min⟩

/-- Deterministic general iteration bound for `confidentPFM`: for any sample sequence `ωSeq` and
any `0 < ε < M * Metric.infDist x₀ (feasibleSet f)`, there exists an index `m` with
`(m + 1 : ℝ) ≤ 1 + Nat.floor ((M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2)` such that
`confidentPFMEps ... m ≤ ε`. -/
theorem confidentPFM_iter_bound
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f))
    (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω) :
    ∃ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤
        1 + (Nat.floor ((M * Metric.infDist x₀ (feasibleSet f) / ε) ^ 2) : ℝ) ∧
      confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m ≤ ε := by
  have hM_pos : 0 < M := pos_of_lt_mul_infDist hε₀ hε₁
  obtain ⟨m, hm_le, hm_eps, _⟩ := confidentPFM_stage_steps_le f hf_conv g hg_sub hz₀ hM_pos
    hLip hΓ₀ hΓ₁ hα₀ hα₁ ωSeq 0 hε₀
  rw [zero_add] at hm_eps
  rw [confidentPFMIter_zero] at hm_le
  refine ⟨m, ?_, hm_eps⟩
  rw [Nat.cast_add, Nat.cast_one, add_comm]
  exact add_le_add_right (Nat.cast_le.2 hm_le) 1

end DeterministicIterBound

/-! ### Deterministic growth iteration bound -/

section GrowthIterBound

/-- Deterministic iteration bound under Hölderian growth on error-free trajectories of
`confidentPFM`. -/
theorem confidentPFM_growth_iter_bound
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : Ω → E → ℝ) (hf_conv : ∀ ω, ConvexOn ℝ Set.univ (f ω))
    (g : Ω → E → E)
    (hg_sub : ∀ ω x, g ω x ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f ω y : EReal)) x)
    {x₀ z₀ : E} (hz₀ : z₀ ∈ VariationalAnalysis.nearestPts (feasibleSet f) x₀)
    {M : ℝ}
    (hLip : ∀ ω, ∃ U, IsOpen U ∧ Metric.closedBall z₀ ‖x₀ - z₀‖ ⊆ U ∧
      ∀ x ∈ U, ∀ y ∈ U, |f ω x - f ω y| ≤ M * ‖x - y‖)
    {Γ α : ℝ} (hΓ₀ : 0 < Γ) (hΓ₁ : Γ < 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < M * Metric.infDist x₀ (feasibleSet f))
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hf_meas : ∀ x, Measurable (fun ω ↦ f ω x))
    {μ_g d Δ : ℝ} (hgrowth : HasHolderGrowth P f z₀ x₀ μ_g d Δ) (hΓΔ : Γ < Δ)
    (ωSeq : (m : ℕ) → Fin (confidentBatchSize Γ α m) → Ω)
    (hnoerr : confidentPFMNoError P f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq) :
    ∃ m : ℕ,
      ((m + 1 : ℕ) : ℝ) ≤
        confidentGrowthIterBound M μ_g d ε (Metric.infDist x₀ (feasibleSet f)) ∧
      confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m ≤ ε ∧
      1 - Γ ≤ P.real (sublevelSet f
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m) ε) ∧
      Metric.infDist (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m) (feasibleSet f) ≤
        (ε / μ_g) ^ (1 / d) := by
  classical
  have hM_pos : 0 < M := pos_of_lt_mul_infDist hε₀ hε₁
  obtain ⟨hμ, hd, _, _, _⟩ := (hasHolderGrowth_iff P f z₀ x₀ μ_g d Δ).1 hgrowth
  have hz₀_feas : z₀ ∈ feasibleSet f := VariationalAnalysis.nearestPts_subset _ _ hz₀
  set dist₀ : ℝ := Metric.infDist x₀ (feasibleSet f)
  set I : ℕ := dyadicNumStages M dist₀ ε
  set e : ℕ → ℝ := alignedDyadicLevel M dist₀ ε
  have hstep_ex : ∀ i m₀ : ℕ, ∃ Δm : ℕ,
      Δm ≤ Nat.floor ((M * Metric.infDist
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq m₀) (feasibleSet f) / e (i + 1)) ^ 2) ∧
      confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + Δm) ≤ e (i + 1) ∧
      ∀ k < Δm, e (i + 1) < confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (m₀ + k) :=
    fun i m₀ ↦ confidentPFM_stage_steps_le f hf_conv g hg_sub hz₀ hM_pos hLip
      hΓ₀ hΓ₁ hα₀ hα₁ ωSeq m₀ (alignedDyadicLevel_pos (M := M) (dist₀ := dist₀) hε₀ (i + 1))
  let step : ℕ → ℕ → ℕ := fun i m₀ ↦ Nat.find (hstep_ex i m₀)
  let k : ℕ → ℕ := Nat.rec 0 (fun i m₀ ↦ m₀ + step i m₀)
  have hk_mono : ∀ i, k i ≤ k (i + 1) := fun i ↦ Nat.le_add_right (k i) (step i (k i))
  have hk_diff : ∀ i, k (i + 1) - k i ≤ Nat.floor ((M * Metric.infDist
      (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (k i)) (feasibleSet f) / e (i + 1)) ^ 2) := by
    intro i
    have hsub : k (i + 1) - k i = step i (k i) := by simp [k]
    rw [hsub]
    exact (Nat.find_spec (hstep_ex i (k i))).1
  have hk_eps : ∀ i, confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (k i) ≤ e i := by
    intro i
    induction i with
    | zero =>
      have hk0 : k 0 = 0 := rfl
      rw [hk0, confidentPFMEps_def, confidentPFMIter_zero, batchMaxVal_le_iff]
      intro ℓ
      have hx₀ : x₀ ∈ Metric.closedBall z₀ ‖x₀ - z₀‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm]
      exact (apply_le_mul_infDist hf_conv hz₀ hLip hx₀ (ωSeq 0 ℓ)).trans
        (mul_le_alignedDyadicLevel_zero hM_pos hε₀ hε₁)
    | succ j _ =>
      exact (Nat.find_spec (hstep_ex j (k j))).2.1
  have hk_tel : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (k i - k (i - 1)) = k n := by
    intro n
    induction n with
    | zero => simp [k]
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      simp only [Nat.add_sub_cancel]
      have hle := hk_mono m
      omega
  have hk_sum_le : k I ≤ ∑ i ∈ Finset.Icc 1 I, Nat.floor ((M * Metric.infDist
      (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (k (i - 1))) (feasibleSet f) / e i) ^ 2) := by
    rw [← hk_tel I]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact hk_diff j
  let distSeq : ℕ → ℝ := fun i ↦
    Metric.infDist (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (k i)) (feasibleSet f)
  have h0 : distSeq 0 = dist₀ := by simp [distSeq, k, dist₀]
  have hdist_stage : ∀ j : ℕ,
      0 ≤ distSeq j ∧ distSeq j ≤ (e j / μ_g) ^ (1 / d) := by
    intro j
    refine ⟨Metric.infDist_nonneg, ?_⟩
    have hxj_ball : confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (k j) ∈
        Metric.closedBall z₀ ‖x₀ - z₀‖ :=
      confidentPFMIter_mem_closedBall hΓ₀ hΓ₁ hα₀ hα₁ hg_sub x₀ ωSeq hz₀_feas (k j)
    have hsub_j : 1 - Γ ≤ P.real (sublevelSet f
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (k j)) (e j)) :=
      (hnoerr (k j)).trans (measureReal_mono (sublevelSet_mono f _ (hk_eps j)) (measure_ne_top P _))
    exact hgrowth.infDist_le hxj_ball (hf_meas _) hΓΔ (alignedDyadicLevel_pos hε₀ j).le hsub_j
  have hfloor_bound := aligned_dyadic_floor_stage_sum_le hM_pos hε₀ hε₁ hμ hd distSeq h0
    (fun i _ _ ↦ hdist_stage (i - 1))
  have hkI_real : (Nat.cast (k I) : ℝ) ≤ 4 * (1 + (M / (μ_g ^ (1 / d) * ε ^ (1 - 1 / d))) ^ 2 *
      growthMinFactor M d ε dist₀) :=
    (Nat.cast_le.2 hk_sum_le).trans hfloor_bound
  refine ⟨k I, ?_, ?_, ?_, ?_⟩
  · rw [confidentGrowthIterBound_def, Nat.cast_add, Nat.cast_one]
    linarith
  · exact (hk_eps I).trans_eq (alignedDyadicLevel_dyadicNumStages M dist₀ ε)
  · have hkI_eps : confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (k I) ≤ ε :=
      (hk_eps I).trans_eq (alignedDyadicLevel_dyadicNumStages M dist₀ ε)
    exact (hnoerr (k I)).trans
      (measureReal_mono (sublevelSet_mono f _ hkI_eps) (measure_ne_top P _))
  · have hxkI_ball : confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (k I) ∈
        Metric.closedBall z₀ ‖x₀ - z₀‖ :=
      confidentPFMIter_mem_closedBall hΓ₀ hΓ₁ hα₀ hα₁ hg_sub x₀ ωSeq hz₀_feas (k I)
    have hkI_eps : confidentPFMEps f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (k I) ≤ ε :=
      (hk_eps I).trans_eq (alignedDyadicLevel_dyadicNumStages M dist₀ ε)
    have hsub_kI : 1 - Γ ≤ P.real (sublevelSet f
        (confidentPFMIter f g hΓ₀ hΓ₁ hα₀ hα₁ x₀ ωSeq (k I)) ε) :=
      (hnoerr (k I)).trans (measureReal_mono (sublevelSet_mono f _ hkI_eps) (measure_ne_top P _))
    exact hgrowth.infDist_le hxkI_ball (hf_meas _) hΓΔ hε₀.le hsub_kI

end GrowthIterBound

end Papers.arxiv_2108_12029

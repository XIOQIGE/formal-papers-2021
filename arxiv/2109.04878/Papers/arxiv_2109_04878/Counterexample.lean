module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter F. Mascarenhas, "On the
   differentiability of interval functions", arXiv:2109.04878 (v1),
   https://arxiv.org/abs/2109.04878. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04878.Defs
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexample to the Unqualified Necessary Condition and Endpoint Continuity

This module formalizes Lemma `\ref{counter}`, the refutation of the "ONLY IF" direction of
Inaccurate Theorem `\ref{wrong}`, Lemma `\ref{lemCont}` (continuity of endpoints at a Markov
differentiable point), and the compiling counterexample for the typographical `d'_+(0) = 0`
subscript in Theorem `\ref{thm}` of Walter F. Mascarenhas, *On the differentiability of interval
functions* (`arXiv:2109.04878v1`).

## Main declarations

* `Papers.arxiv_2109_04878.counterF`, `Papers.arxiv_2109_04878.counterG`,
  `Papers.arxiv_2109_04878.counterFInterval`: the Dirichlet-type interval function
  `F(t) = [f(t), g(t)]` on `(-1, 1)` with `F'(0) = [0, 1]` whose endpoints fail to have one-sided
  derivatives at `0`.
* `Papers.arxiv_2109_04878.hasMarkovDerivAt_counterFInterval`,
  `Papers.arxiv_2109_04878.not_rightDifferentiableAt_counterF`,
  `Papers.arxiv_2109_04878.not_leftDifferentiableAt_counterF`,
  `Papers.arxiv_2109_04878.not_rightDifferentiableAt_counterG`,
  `Papers.arxiv_2109_04878.not_leftDifferentiableAt_counterG`: Lemma `\ref{counter}`.
* `Papers.arxiv_2109_04878.not_only_if_inaccurate_thm`: refutation of the "ONLY IF" claim of
  Inaccurate Theorem `\ref{wrong}`.
* `Papers.arxiv_2109_04878.continuousAt_endpoints_of_markovDifferentiableAt`,
  `Papers.arxiv_2109_04878.continuousAt_of_markovDifferentiableAt_intervalOfEndpoints`:
  Lemma `\ref{lemCont}`.
* `Papers.arxiv_2109_04878.thm_literal_zero_subscript_counterexample`: counterexample at
  `x = 1` showing that the literal `d'_+(0) = 0` subscript in Theorem `\ref{thm}` must read
  `d'_+(x) = 0`.

## Source correspondence

* `inter_deriv.tex` (`arXiv:2109.04878v1`):
  * Inaccurate Theorem `\ref{wrong}` (ONLY IF direction, `inter_deriv.tex:111-123`) ->
    `not_only_if_inaccurate_thm`
  * Lemma `\ref{counter}` (`inter_deriv.tex:128-151`, proof `281-330`) ->
    `counterF`, `counterG`, `counterFInterval`, `counterFInterval_quotient_eq`,
    `hasMarkovDerivAt_counterFInterval`, `not_rightDifferentiableAt_counterF`,
    `not_leftDifferentiableAt_counterF`, `not_rightDifferentiableAt_counterG`,
    `not_leftDifferentiableAt_counterG`
  * Lemma `\ref{lemCont}` (`inter_deriv.tex:251-254`, proof `333-342`) ->
    `continuousAt_endpoints_of_markovDifferentiableAt`,
    `continuousAt_of_markovDifferentiableAt_intervalOfEndpoints`

## Formalization Notes

* `thm_literal_zero_subscript_counterexample` verifies that `inter_deriv.tex:217, 221` contains a
  typographical subscript `d'_+(0) = 0` / `d'_-(0) = 0` instead of `d'_+(x) = 0` / `d'_-(x) = 0`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2109_04878

/-! ### Private test sequences for Lemma `\ref{counter}` -/

private noncomputable def posRatSeq (n : ℕ) : ℝ :=
  (1 : ℝ) / ((n + 2 : ℕ) : ℝ)

private noncomputable def negRatSeq (n : ℕ) : ℝ :=
  -posRatSeq n

private noncomputable def posIrratSeq (n : ℕ) : ℝ :=
  Real.sqrt 2 / ((n + 2 : ℕ) : ℝ)

private noncomputable def negIrratSeq (n : ℕ) : ℝ :=
  -posIrratSeq n

private lemma posRatSeq_pos (n : ℕ) : 0 < posRatSeq n := by
  unfold posRatSeq
  positivity

private lemma posRatSeq_lt_one (n : ℕ) : posRatSeq n < 1 := by
  unfold posRatSeq
  rw [div_lt_one (by positivity)]
  have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
  linarith

private lemma posRatSeq_mem_Ioo (n : ℕ) : posRatSeq n ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [posRatSeq_pos n], posRatSeq_lt_one n⟩

private lemma negRatSeq_neg (n : ℕ) : negRatSeq n < 0 :=
  neg_lt_zero.mpr (posRatSeq_pos n)

private lemma negRatSeq_mem_Ioo (n : ℕ) : negRatSeq n ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by unfold negRatSeq; linarith [posRatSeq_lt_one n], by linarith [negRatSeq_neg n]⟩

private lemma not_irrational_posRatSeq (n : ℕ) : ¬ Irrational (posRatSeq n) := by
  have hcast : posRatSeq n = (((1 : ℚ) / ((n + 2 : ℕ) : ℚ) : ℚ) : ℝ) := by
    unfold posRatSeq
    push_cast
    rfl
  rw [hcast]
  exact Rat.not_irrational _

private lemma not_irrational_negRatSeq (n : ℕ) : ¬ Irrational (negRatSeq n) := by
  unfold negRatSeq
  rw [irrational_neg_iff]
  exact not_irrational_posRatSeq n

private lemma posIrratSeq_pos (n : ℕ) : 0 < posIrratSeq n := by
  unfold posIrratSeq
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  positivity

private lemma posIrratSeq_lt_one (n : ℕ) : posIrratSeq n < 1 := by
  unfold posIrratSeq
  rw [div_lt_one (by positivity)]
  have hsqrt : Real.sqrt 2 < 2 := (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
  linarith

private lemma posIrratSeq_mem_Ioo (n : ℕ) : posIrratSeq n ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [posIrratSeq_pos n], posIrratSeq_lt_one n⟩

private lemma negIrratSeq_neg (n : ℕ) : negIrratSeq n < 0 :=
  neg_lt_zero.mpr (posIrratSeq_pos n)

private lemma negIrratSeq_mem_Ioo (n : ℕ) : negIrratSeq n ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by unfold negIrratSeq; linarith [posIrratSeq_lt_one n], by linarith [negIrratSeq_neg n]⟩

private lemma irrational_posIrratSeq (n : ℕ) : Irrational (posIrratSeq n) := by
  unfold posIrratSeq
  exact irrational_div_natCast_iff.mpr ⟨by omega, irrational_sqrt_two⟩

private lemma irrational_negIrratSeq (n : ℕ) : Irrational (negIrratSeq n) := by
  unfold negIrratSeq
  rw [irrational_neg_iff]
  exact irrational_posIrratSeq n

private lemma tendsto_posRatSeq_nhdsGT : Tendsto posRatSeq atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall posRatSeq_pos⟩
  exact (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)

private lemma tendsto_negRatSeq_nhdsLT : Tendsto negRatSeq atTop (𝓝[<] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall negRatSeq_neg⟩
  have h : Tendsto (fun n ↦ -posRatSeq n) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp tendsto_posRatSeq_nhdsGT).1.neg
  exact h

private lemma tendsto_posIrratSeq_nhdsGT : Tendsto posIrratSeq atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall posIrratSeq_pos⟩
  exact (tendsto_const_div_atTop_nhds_zero_nat (Real.sqrt 2)).comp (tendsto_add_atTop_nat 2)

private lemma tendsto_negIrratSeq_nhdsLT : Tendsto negIrratSeq atTop (𝓝[<] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall negIrratSeq_neg⟩
  have h : Tendsto (fun n ↦ -posIrratSeq n) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp tendsto_posIrratSeq_nhdsGT).1.neg
  exact h

/-! ### Lemma `\ref{counter}`: Dirichlet-type counterexample at `x = 0` -/

/-- Lower endpoint function `f` in Lemma `\ref{counter}` (`inter_deriv.tex:133-139`):
`f(t) = t` for rational `t ∈ (-1, 1)` and `f(t) = 0` for irrational `t ∈ (-1, 1)` (extended by
`0` outside `(-1, 1)`). -/
noncomputable def counterF (t : ℝ) : ℝ :=
  @ite _ (t ∈ Ioo (-1 : ℝ) 1) (Classical.propDecidable _)
    (@ite _ (Irrational t) (Classical.propDecidable _) (0 : ℝ) t) 0

/-- Upper endpoint function `g` in Lemma `\ref{counter}` (`inter_deriv.tex:141-147`):
`g(t) = 1` for rational `t ∈ (-1, 1)` and `g(t) = t + 1` for irrational `t ∈ (-1, 1)` (extended
by `0` outside `(-1, 1)`). -/
noncomputable def counterG (t : ℝ) : ℝ :=
  @ite _ (t ∈ Ioo (-1 : ℝ) 1) (Classical.propDecidable _)
    (@ite _ (Irrational t) (Classical.propDecidable _) (t + 1) 1) 0

/-- The interval-valued function `F(t) = [f(t), g(t)]` of Lemma `\ref{counter}`. -/
noncomputable def counterFInterval : ℝ → NonemptyInterval ℝ :=
  intervalOfEndpoints counterF counterG

theorem counterF_def :
    counterF = fun t ↦
      @ite _ (t ∈ Ioo (-1 : ℝ) 1) (Classical.propDecidable _)
        (@ite _ (Irrational t) (Classical.propDecidable _) (0 : ℝ) t) 0 := by
  unfold counterF
  rfl

theorem counterG_def :
    counterG = fun t ↦
      @ite _ (t ∈ Ioo (-1 : ℝ) 1) (Classical.propDecidable _)
        (@ite _ (Irrational t) (Classical.propDecidable _) (t + 1) 1) 0 := by
  unfold counterG
  rfl

theorem counterFInterval_def :
    counterFInterval = intervalOfEndpoints counterF counterG := by
  unfold counterFInterval
  rfl

@[simp]
theorem counterFInterval_apply (t : ℝ) :
    counterFInterval t = intervalOfEndpoints counterF counterG t := by
  unfold counterFInterval
  rfl

theorem counterF_of_mem_of_not_irrational {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hq : ¬ Irrational t) :
    counterF t = t := by
  simp [counterF, ht, hq]

theorem counterF_of_mem_of_irrational {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hq : Irrational t) :
    counterF t = 0 := by
  simp [counterF, ht, hq]

theorem counterG_of_mem_of_not_irrational {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hq : ¬ Irrational t) :
    counterG t = 1 := by
  simp [counterG, ht, hq]

theorem counterG_of_mem_of_irrational {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hq : Irrational t) :
    counterG t = t + 1 := by
  simp [counterG, ht, hq]

@[simp]
theorem counterF_zero : counterF 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  simp [counterF, h0, not_irrational_zero]

@[simp]
theorem counterG_zero : counterG 0 = 1 := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  simp [counterG, h0, not_irrational_zero]

theorem counterFInterval_zero : counterFInterval 0 = NonemptyInterval.unordered 0 1 := by
  simp [counterFInterval]

/-- For every `t ∈ (-1, 1)`, `counterF t ≤ counterG t`, so `counterFInterval t` has lower
endpoint `counterF t` and upper endpoint `counterG t`. -/
theorem counterF_le_counterG {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    counterF t ≤ counterG t := by
  by_cases hq : Irrational t
  · rw [counterF_of_mem_of_irrational ht hq, counterG_of_mem_of_irrational ht hq]
    linarith [ht.1]
  · rw [counterF_of_mem_of_not_irrational ht hq, counterG_of_mem_of_not_irrational ht hq]
    linarith [ht.2]

private lemma counterFInterval_quotient_eq_unordered_slope {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    t⁻¹ • NonemptyInterval.markovSub (counterFInterval t) (counterFInterval 0) =
      NonemptyInterval.unordered (slope counterF 0 t) (slope counterG 0 t) := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [counterFInterval_apply, counterFInterval_apply]
  simpa [sub_zero] using
    smul_inv_markovSub_intervalOfEndpoints (fun _ hs ↦ counterF_le_counterG hs) h0 ht

private lemma counterFInterval_quotient_pos_rat {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (ht0 : 0 < t) (hq : ¬ Irrational t) :
    t⁻¹ • NonemptyInterval.markovSub (counterFInterval t) (counterFInterval 0) =
      NonemptyInterval.unordered 0 1 := by
  rw [counterFInterval_quotient_eq_unordered_slope ht]
  have hsf : slope counterF 0 t = 1 := by
    rw [slope_def_field, counterF_of_mem_of_not_irrational ht hq, counterF_zero, sub_zero,
      div_self ht0.ne']
  have hsg : slope counterG 0 t = 0 := by
    rw [slope_def_field, counterG_of_mem_of_not_irrational ht hq, counterG_zero, sub_self,
      zero_div]
  rw [hsf, hsg, NonemptyInterval.unordered_comm]

private lemma counterFInterval_quotient_neg_rat {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (ht0 : t < 0) (hq : ¬ Irrational t) :
    t⁻¹ • NonemptyInterval.markovSub (counterFInterval t) (counterFInterval 0) =
      NonemptyInterval.unordered 0 1 := by
  rw [counterFInterval_quotient_eq_unordered_slope ht]
  have hsf : slope counterF 0 t = 1 := by
    rw [slope_def_field, counterF_of_mem_of_not_irrational ht hq, counterF_zero, sub_zero,
      div_self ht0.ne]
  have hsg : slope counterG 0 t = 0 := by
    rw [slope_def_field, counterG_of_mem_of_not_irrational ht hq, counterG_zero, sub_self,
      zero_div]
  rw [hsf, hsg, NonemptyInterval.unordered_comm]

private lemma counterFInterval_quotient_pos_irrat {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (ht0 : 0 < t) (hq : Irrational t) :
    t⁻¹ • NonemptyInterval.markovSub (counterFInterval t) (counterFInterval 0) =
      NonemptyInterval.unordered 0 1 := by
  rw [counterFInterval_quotient_eq_unordered_slope ht]
  have hsf : slope counterF 0 t = 0 := by
    rw [slope_def_field, counterF_of_mem_of_irrational ht hq, counterF_zero, sub_self, zero_div]
  have hsg : slope counterG 0 t = 1 := by
    rw [slope_def_field, counterG_of_mem_of_irrational ht hq, counterG_zero,
      add_sub_cancel_right, sub_zero, div_self ht0.ne']
  rw [hsf, hsg]

private lemma counterFInterval_quotient_neg_irrat {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (ht0 : t < 0) (hq : Irrational t) :
    t⁻¹ • NonemptyInterval.markovSub (counterFInterval t) (counterFInterval 0) =
      NonemptyInterval.unordered 0 1 := by
  rw [counterFInterval_quotient_eq_unordered_slope ht]
  have hsf : slope counterF 0 t = 0 := by
    rw [slope_def_field, counterF_of_mem_of_irrational ht hq, counterF_zero, sub_self, zero_div]
  have hsg : slope counterG 0 t = 1 := by
    rw [slope_def_field, counterG_of_mem_of_irrational ht hq, counterG_zero,
      add_sub_cancel_right, sub_zero, div_self ht0.ne]
  rw [hsf, hsg]

/-- **Difference quotient identity in Lemma `\ref{counter}` (`inter_deriv.tex:284-329`)**:
for every `t ∈ (-1, 1) \ {0}`, the Markov difference quotient `t⁻¹ • (F(t) ⊖ₘ F(0))` equals
`[0, 1]`. -/
theorem counterFInterval_quotient_eq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (ht0 : t ≠ 0) :
    t⁻¹ • NonemptyInterval.markovSub (counterFInterval t) (counterFInterval 0) =
      NonemptyInterval.unordered 0 1 := by
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · by_cases hq : Irrational t
    · exact counterFInterval_quotient_neg_irrat ht hneg hq
    · exact counterFInterval_quotient_neg_rat ht hneg hq
  · by_cases hq : Irrational t
    · exact counterFInterval_quotient_pos_irrat ht hpos hq
    · exact counterFInterval_quotient_pos_rat ht hpos hq

/-- **Lemma `\ref{counter}` (`inter_deriv.tex:128-151`, Markov derivative part)**:
`counterFInterval` is Markov differentiable at `0` with `F'(0) = [0, 1]`. -/
theorem hasMarkovDerivAt_counterFInterval :
    NonemptyInterval.HasMarkovDerivAt counterFInterval (NonemptyInterval.unordered 0 1) 0 := by
  rw [NonemptyInterval.hasMarkovDerivAt_iff_tendsto_nhdsNE]
  refine tendsto_const_nhds.congr' ?_
  have hIoo : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with t ht ht0
  rw [sub_zero]
  exact (counterFInterval_quotient_eq ht ht0).symm

/-- **Lemma `\ref{counter}` (`inter_deriv.tex:150`, `f'_+(0)` non-existence)**:
the lower endpoint `counterF` has no right-hand derivative at `0`. -/
theorem not_rightDifferentiableAt_counterF : ¬ RightDifferentiableAt counterF 0 := by
  rintro ⟨df, hdf⟩
  have hlim := hasRightDerivAt_iff_tendsto_slope.mp hdf
  have h1 : Tendsto (slope counterF 0 ∘ posRatSeq) atTop (𝓝 df) :=
    hlim.comp tendsto_posRatSeq_nhdsGT
  have h0 : Tendsto (slope counterF 0 ∘ posIrratSeq) atTop (𝓝 df) :=
    hlim.comp tendsto_posIrratSeq_nhdsGT
  have h1' : slope counterF 0 ∘ posRatSeq = fun _ ↦ (1 : ℝ) := by
    ext n
    simp only [Function.comp_apply, slope_def_field,
      counterF_of_mem_of_not_irrational (posRatSeq_mem_Ioo n) (not_irrational_posRatSeq n),
      counterF_zero, sub_zero]
    exact div_self (posRatSeq_pos n).ne'
  have h0' : slope counterF 0 ∘ posIrratSeq = fun _ ↦ (0 : ℝ) := by
    ext n
    simp only [Function.comp_apply, slope_def_field,
      counterF_of_mem_of_irrational (posIrratSeq_mem_Ioo n) (irrational_posIrratSeq n),
      counterF_zero, sub_self, zero_div]
  rw [h1'] at h1
  rw [h0'] at h0
  have hdf1 : df = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hdf0 : df = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
  linarith

/-- **Lemma `\ref{counter}` (`inter_deriv.tex:150`, `f'_-(0)` non-existence)**:
the lower endpoint `counterF` has no left-hand derivative at `0`. -/
theorem not_leftDifferentiableAt_counterF : ¬ LeftDifferentiableAt counterF 0 := by
  rintro ⟨df, hdf⟩
  have hlim := hasLeftDerivAt_iff_tendsto_slope.mp hdf
  have h1 : Tendsto (slope counterF 0 ∘ negRatSeq) atTop (𝓝 df) :=
    hlim.comp tendsto_negRatSeq_nhdsLT
  have h0 : Tendsto (slope counterF 0 ∘ negIrratSeq) atTop (𝓝 df) :=
    hlim.comp tendsto_negIrratSeq_nhdsLT
  have h1' : slope counterF 0 ∘ negRatSeq = fun _ ↦ (1 : ℝ) := by
    ext n
    simp only [Function.comp_apply, slope_def_field,
      counterF_of_mem_of_not_irrational (negRatSeq_mem_Ioo n) (not_irrational_negRatSeq n),
      counterF_zero, sub_zero]
    exact div_self (negRatSeq_neg n).ne
  have h0' : slope counterF 0 ∘ negIrratSeq = fun _ ↦ (0 : ℝ) := by
    ext n
    simp only [Function.comp_apply, slope_def_field,
      counterF_of_mem_of_irrational (negIrratSeq_mem_Ioo n) (irrational_negIrratSeq n),
      counterF_zero, sub_self, zero_div]
  rw [h1'] at h1
  rw [h0'] at h0
  have hdf1 : df = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hdf0 : df = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
  linarith

/-- **Lemma `\ref{counter}` (`inter_deriv.tex:150`, `g'_+(0)` non-existence)**:
the upper endpoint `counterG` has no right-hand derivative at `0`. -/
theorem not_rightDifferentiableAt_counterG : ¬ RightDifferentiableAt counterG 0 := by
  rintro ⟨dg, hdg⟩
  have hlim := hasRightDerivAt_iff_tendsto_slope.mp hdg
  have h0 : Tendsto (slope counterG 0 ∘ posRatSeq) atTop (𝓝 dg) :=
    hlim.comp tendsto_posRatSeq_nhdsGT
  have h1 : Tendsto (slope counterG 0 ∘ posIrratSeq) atTop (𝓝 dg) :=
    hlim.comp tendsto_posIrratSeq_nhdsGT
  have h0' : slope counterG 0 ∘ posRatSeq = fun _ ↦ (0 : ℝ) := by
    ext n
    simp only [Function.comp_apply, slope_def_field,
      counterG_of_mem_of_not_irrational (posRatSeq_mem_Ioo n) (not_irrational_posRatSeq n),
      counterG_zero, sub_self, zero_div]
  have h1' : slope counterG 0 ∘ posIrratSeq = fun _ ↦ (1 : ℝ) := by
    ext n
    simp only [Function.comp_apply, slope_def_field,
      counterG_of_mem_of_irrational (posIrratSeq_mem_Ioo n) (irrational_posIrratSeq n),
      counterG_zero, add_sub_cancel_right, sub_zero]
    exact div_self (posIrratSeq_pos n).ne'
  rw [h0'] at h0
  rw [h1'] at h1
  have hdg0 : dg = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
  have hdg1 : dg = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  linarith

/-- **Lemma `\ref{counter}` (`inter_deriv.tex:150`, `g'_-(0)` non-existence)**:
the upper endpoint `counterG` has no left-hand derivative at `0`. -/
theorem not_leftDifferentiableAt_counterG : ¬ LeftDifferentiableAt counterG 0 := by
  rintro ⟨dg, hdg⟩
  have hlim := hasLeftDerivAt_iff_tendsto_slope.mp hdg
  have h0 : Tendsto (slope counterG 0 ∘ negRatSeq) atTop (𝓝 dg) :=
    hlim.comp tendsto_negRatSeq_nhdsLT
  have h1 : Tendsto (slope counterG 0 ∘ negIrratSeq) atTop (𝓝 dg) :=
    hlim.comp tendsto_negIrratSeq_nhdsLT
  have h0' : slope counterG 0 ∘ negRatSeq = fun _ ↦ (0 : ℝ) := by
    ext n
    simp only [Function.comp_apply, slope_def_field,
      counterG_of_mem_of_not_irrational (negRatSeq_mem_Ioo n) (not_irrational_negRatSeq n),
      counterG_zero, sub_self, zero_div]
  have h1' : slope counterG 0 ∘ negIrratSeq = fun _ ↦ (1 : ℝ) := by
    ext n
    simp only [Function.comp_apply, slope_def_field,
      counterG_of_mem_of_irrational (negIrratSeq_mem_Ioo n) (irrational_negIrratSeq n),
      counterG_zero, add_sub_cancel_right, sub_zero]
    exact div_self (negIrratSeq_neg n).ne
  rw [h0'] at h0
  rw [h1'] at h1
  have hdg0 : dg = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
  have hdg1 : dg = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  linarith

private lemma fst_counterFInterval_eventuallyEq :
    (fun t ↦ (counterFInterval t).fst) =ᶠ[𝓝 (0 : ℝ)] counterF := by
  have hIoo : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hIoo] with t ht
  exact fst_intervalOfEndpoints_of_le (counterF_le_counterG ht)

/-- **Refutation of the "ONLY IF" direction of Inaccurate Theorem `\ref{wrong}`
(`inter_deriv.tex:111-126`)**:
`counterFInterval` is Markov differentiable at `0`, yet neither condition (a) (differentiability of
the endpoints) nor condition (b) (existence of all four one-sided endpoint derivatives satisfying
`\eqref{dpm}`) holds. -/
theorem not_only_if_inaccurate_thm :
    ¬ (∀ (F : ℝ → NonemptyInterval ℝ) (x : ℝ),
      NonemptyInterval.MarkovDifferentiableAt F x →
        (DifferentiableAt ℝ (fun t ↦ (F t).fst) x ∧
          DifferentiableAt ℝ (fun t ↦ (F t).snd) x) ∨
        (∃ dfm dfp dgm dgp,
          HasLeftDerivAt (fun t ↦ (F t).fst) dfm x ∧
          HasRightDerivAt (fun t ↦ (F t).fst) dfp x ∧
          HasLeftDerivAt (fun t ↦ (F t).snd) dgm x ∧
          HasRightDerivAt (fun t ↦ (F t).snd) dgp x ∧
          dfm = dgp ∧ dgm = dfp)) := by
  intro h
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hfst0 : (counterFInterval 0).fst = counterF 0 :=
    fst_intervalOfEndpoints_of_le (counterF_le_counterG h0)
  rcases h counterFInterval 0 hasMarkovDerivAt_counterFInterval.markovDifferentiableAt with
    ⟨hdf, _⟩ | ⟨_, dfp, _, _, _, hdfp, _, _, _, _⟩
  · have hright : HasRightDerivAt counterF (deriv (fun t ↦ (counterFInterval t).fst) 0) 0 :=
      hasRightDerivAt_congr_of_eventuallyEq
        (hasDerivAt_iff_hasRight_and_hasLeft.mp hdf.hasDerivAt).1
        (nhdsWithin_le_nhds fst_counterFInterval_eventuallyEq) hfst0
    exact not_rightDifferentiableAt_counterF ⟨_, hright⟩
  · have hright : HasRightDerivAt counterF dfp 0 :=
      hasRightDerivAt_congr_of_eventuallyEq hdfp
        (nhdsWithin_le_nhds fst_counterFInterval_eventuallyEq) hfst0
    exact not_rightDifferentiableAt_counterF ⟨dfp, hright⟩

/-! ### Lemma `\ref{lemCont}`: Endpoint continuity at a Markov differentiable point -/

/-- **Lemma `\ref{lemCont}` (`inter_deriv.tex:251-254`, proof `333-342`)**:
if `F : ℝ → NonemptyInterval ℝ` is Markov differentiable at `x`, then both endpoint functions
`t ↦ (F t).fst` and `t ↦ (F t).snd` are continuous at `x`. -/
theorem continuousAt_endpoints_of_markovDifferentiableAt
    {F : ℝ → NonemptyInterval ℝ} {x : ℝ}
    (hF : NonemptyInterval.MarkovDifferentiableAt F x) :
    ContinuousAt (fun t ↦ (F t).fst) x ∧ ContinuousAt (fun t ↦ (F t).snd) x := by
  have hcont : ContinuousAt F x := hF.hasMarkovDerivAt.continuousAt
  exact ⟨NonemptyInterval.continuous_fst.continuousAt.comp hcont,
    NonemptyInterval.continuous_snd.continuousAt.comp hcont⟩

/-- **Lemma `\ref{lemCont}` on a domain `Ω`**:
if `f, g : ℝ → ℝ` satisfy `f(t) ≤ g(t)` on `Ω` and `F(t) = [f(t), g(t)]` is Markov differentiable
at `x ∈ interior Ω`, then `f` and `g` are continuous at `x`. -/
theorem continuousAt_of_markovDifferentiableAt_intervalOfEndpoints
    {f g : ℝ → ℝ} {Ω : Set ℝ} (hfg : ∀ t ∈ Ω, f t ≤ g t) {x : ℝ}
    (hx : x ∈ interior Ω)
    (hF : NonemptyInterval.MarkovDifferentiableAt (intervalOfEndpoints f g) x) :
    ContinuousAt f x ∧ ContinuousAt g x := by
  obtain ⟨hfst, hsnd⟩ := continuousAt_endpoints_of_markovDifferentiableAt hF
  have hΩ : Ω ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hf_eq : (fun t ↦ (intervalOfEndpoints f g t).fst) =ᶠ[𝓝 x] f := by
    filter_upwards [hΩ] with t ht
    exact fst_intervalOfEndpoints_of_le (hfg t ht)
  have hg_eq : (fun t ↦ (intervalOfEndpoints f g t).snd) =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ] with t ht
    exact snd_intervalOfEndpoints_of_le (hfg t ht)
  exact ⟨hfst.congr hf_eq, hsnd.congr hg_eq⟩

/-! ### Compiling erratum counterexample for the `d'_+(0) = 0` subscript in Theorem `\ref{thm}` -/

/-- Shifted lower endpoint `f(t) = 0` for `t ≤ 1` and `counterF(t - 1)` for `t > 1`, used to
demonstrate that the literal `d'_+(0) = 0` subscript in Theorem `\ref{thm}`
(`inter_deriv.tex:217, 221`) must be `d'_+(x) = 0`. -/
noncomputable def errataShiftedF (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else counterF (t - 1)

/-- Shifted upper endpoint `g(t) = 1` for `t ≤ 1` and `counterG(t - 1)` for `t > 1`. -/
noncomputable def errataShiftedG (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else counterG (t - 1)

/-- Auxiliary function `d(t) = errataShiftedF(t)` satisfying `d(1) = 0` and `d'_+(0) = 0` while
`d'_+(1)` fails to exist. -/
noncomputable def errataShiftedD (t : ℝ) : ℝ :=
  errataShiftedF t

theorem errataShiftedF_def :
    errataShiftedF = fun t ↦ if t ≤ 1 then 0 else counterF (t - 1) := by
  unfold errataShiftedF
  rfl

theorem errataShiftedG_def :
    errataShiftedG = fun t ↦ if t ≤ 1 then 1 else counterG (t - 1) := by
  unfold errataShiftedG
  rfl

theorem errataShiftedD_def :
    errataShiftedD = errataShiftedF := by
  unfold errataShiftedD
  rfl

@[simp]
theorem errataShiftedD_apply (t : ℝ) :
    errataShiftedD t = errataShiftedF t := by
  unfold errataShiftedD
  rfl

theorem errataShiftedF_of_le {t : ℝ} (ht : t ≤ 1) : errataShiftedF t = 0 := by
  simp [errataShiftedF, ht]

theorem errataShiftedF_of_gt {t : ℝ} (ht : 1 < t) : errataShiftedF t = counterF (t - 1) := by
  simp [errataShiftedF, not_le.mpr ht]

theorem errataShiftedG_of_le {t : ℝ} (ht : t ≤ 1) : errataShiftedG t = 1 := by
  simp [errataShiftedG, ht]

theorem errataShiftedG_of_gt {t : ℝ} (ht : 1 < t) : errataShiftedG t = counterG (t - 1) := by
  simp [errataShiftedG, not_le.mpr ht]

private lemma errataShiftedF_le_errataShiftedG {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) :
    errataShiftedF t ≤ errataShiftedG t := by
  rcases le_or_gt t 1 with hle | hgt
  · rw [errataShiftedF_of_le hle, errataShiftedG_of_le hle]
    norm_num
  · rw [errataShiftedF_of_gt hgt, errataShiftedG_of_gt hgt]
    exact counterF_le_counterG ⟨by linarith, by linarith [ht.2]⟩

private lemma hasRightMarkovDerivAt_errataShifted :
    HasRightMarkovDerivAt (intervalOfEndpoints errataShiftedF errataShiftedG)
      (NonemptyInterval.unordered 0 1) 1 := by
  have hshift : NonemptyInterval.HasMarkovDerivAt (fun s ↦ counterFInterval (s - 1))
      (NonemptyInterval.unordered 0 1) 1 := by
    have h0 : (1 : ℝ) * 1 + -1 = 0 := by norm_num
    have hcomp := (h0 ▸ hasMarkovDerivAt_counterFInterval).comp_affine (a := 1) (b := -1) (t := 1)
    simpa [sub_eq_add_neg] using hcomp
  refine hasRightMarkovDerivAt_congr_of_eventuallyEq
    (hasMarkovDerivAt_hasRightMarkovDerivAt hshift) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : (1 : ℝ) < t)
    simp [counterFInterval, errataShiftedF_of_gt ht, errataShiftedG_of_gt ht]
  · simp [counterFInterval, errataShiftedF_of_le le_rfl, errataShiftedG_of_le le_rfl]

private lemma hasRightDerivAt_errataShiftedD_zero :
    HasRightDerivAt errataShiftedD 0 0 := by
  have hconst : HasRightDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
  refine hasRightDerivAt_congr_of_eventuallyEq hconst ?_ ?_
  · have hIio : Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds zero_lt_one
    filter_upwards [nhdsWithin_le_nhds hIio] with t (ht : t < 1)
    simp [errataShiftedD, errataShiftedF_of_le ht.le]
  · simp [errataShiftedD, errataShiftedF_of_le zero_le_one]

private lemma not_rightDifferentiableAt_errataShiftedF :
    ¬ RightDifferentiableAt errataShiftedF 1 := by
  rintro ⟨df, hdf⟩
  have hdf' : HasRightDerivAt (fun t ↦ counterF (t - 1)) df 1 := by
    refine hasRightDerivAt_congr_of_eventuallyEq hdf ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : (1 : ℝ) < t)
      exact errataShiftedF_of_gt ht
    · simp [errataShiftedF_of_le le_rfl]
  have hlim := hasRightDerivAt_iff_tendsto_slope.mp hdf'
  have hshift : Tendsto (fun h : ℝ ↦ h + 1) (𝓝[>] 0) (𝓝[>] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using ((continuous_add_const (1 : ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      change (1 : ℝ) < h + 1
      linarith
  have hcomp : Tendsto (slope counterF 0) (𝓝[>] 0) (𝓝 df) := by
    refine (hlim.comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (_ : 0 < h)
    simp [slope_def_field]
  exact not_rightDifferentiableAt_counterF ⟨df, hasRightDerivAt_iff_tendsto_slope.mpr hcomp⟩

private lemma not_rightDifferentiableAt_errataShiftedG :
    ¬ RightDifferentiableAt errataShiftedG 1 := by
  rintro ⟨dg, hdg⟩
  have hdg' : HasRightDerivAt (fun t ↦ counterG (t - 1)) dg 1 := by
    refine hasRightDerivAt_congr_of_eventuallyEq hdg ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : (1 : ℝ) < t)
      exact errataShiftedG_of_gt ht
    · simp [errataShiftedG_of_le le_rfl]
  have hlim := hasRightDerivAt_iff_tendsto_slope.mp hdg'
  have hshift : Tendsto (fun h : ℝ ↦ h + 1) (𝓝[>] 0) (𝓝[>] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using ((continuous_add_const (1 : ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      change (1 : ℝ) < h + 1
      linarith
  have hcomp : Tendsto (slope counterG 0) (𝓝[>] 0) (𝓝 dg) := by
    refine (hlim.comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (_ : 0 < h)
    simp [slope_def_field]
  exact not_rightDifferentiableAt_counterG ⟨dg, hasRightDerivAt_iff_tendsto_slope.mpr hcomp⟩

/-- **Compiling erratum counterexample for the `d'_+(0) = 0` subscript in Theorem `\ref{thm}`
(`inter_deriv.tex:217, 221`)**:
at `x = 1` on `Ω = (0, 2)` with `α ≡ 1`, `β ≡ 0`, `c ≡ 0`, `d = errataShiftedD`, and `μ = 1`,
every hypothesis of the literal printed `d'_+(0) = 0` statement holds, while neither
`errataShiftedF` nor `errataShiftedG` is right-differentiable at `x = 1`. -/
theorem thm_literal_zero_subscript_counterexample :
    let Ω : Set ℝ := Ioo 0 2
    let x : ℝ := 1
    let α : ℝ → ℝ := fun _ ↦ 1
    let β : ℝ → ℝ := fun _ ↦ 0
    let c : ℝ → ℝ := fun _ ↦ 0
    let d : ℝ → ℝ := errataShiftedD
    let μ : ℝ := 1
    x ∈ interior Ω ∧
    (∀ t ∈ Ω, errataShiftedF t ≤ errataShiftedG t) ∧
    0 < μ ∧
    d x = 0 ∧
    (∀ t ∈ Ω, |α t| + |β t| ≤ μ) ∧
    (∀ t ∈ Ω, 1 ≤ μ * |α t - β t|) ∧
    (∀ t ∈ Ω ∩ Ioi x, α t * errataShiftedF t + β t * errataShiftedG t = c t + d t) ∧
    ContinuousOn α (Ω ∩ Ioi x) ∧
    ContinuousOn β (Ω ∩ Ioi x) ∧
    ContinuousOn c (Ω ∩ Ioi x) ∧
    HasRightMarkovDerivAt (intervalOfEndpoints errataShiftedF errataShiftedG)
      (NonemptyInterval.unordered 0 1) x ∧
    HasRightDerivAt d 0 0 ∧
    ¬ RightDifferentiableAt errataShiftedF x ∧
    ¬ RightDifferentiableAt errataShiftedG x := by
  dsimp only
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_, ?_,
    continuousOn_const, continuousOn_const, continuousOn_const,
    hasRightMarkovDerivAt_errataShifted, hasRightDerivAt_errataShiftedD_zero,
    not_rightDifferentiableAt_errataShiftedF, not_rightDifferentiableAt_errataShiftedG⟩
  · rw [isOpen_Ioo.interior_eq]
    exact ⟨by norm_num, by norm_num⟩
  · exact fun t ht ↦ errataShiftedF_le_errataShiftedG ht
  · simp [errataShiftedD, errataShiftedF_of_le le_rfl]
  · intro t _
    norm_num
  · intro t _
    norm_num
  · intro t _
    simp [errataShiftedD]

end Papers.arxiv_2109_04878

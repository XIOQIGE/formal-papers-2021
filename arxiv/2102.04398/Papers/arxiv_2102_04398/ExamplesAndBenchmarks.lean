module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sathish Kumar, Prashant Kumar, P.
   Devaraj, "Approximation of discontinuous functions by Kantorovich exponential sampling
   series", arXiv:2102.04398 (v1), https://arxiv.org/abs/2102.04398. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04398.Defs
public import Papers.arxiv_2102_04398.JumpDiscontinuity
public import Papers.arxiv_2102_04398.SplineAndKernels

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Implementation Benchmarks and Jump-Convergence Counterexamples

This module formalizes the implementation examples and theoretical benchmark limits for the
Kantorovich exponential sampling series at jump discontinuities under standard Lean axioms,
together with concrete counterexamples on genuine carriers documenting the endpoint and $t = 1$
hypotheses of the jump-convergence characterizations.

## Main declarations

* `Papers.arxiv_2102_04398.exampleSignal`,
  `Papers.arxiv_2102_04398.isBoundedMeasurableSignal_exampleSignal`,
  `Papers.arxiv_2102_04398.hasNonRemovableJumpAt_exampleSignal_exp_neg_one`,
  `Papers.arxiv_2102_04398.hasNonRemovableJumpAt_exampleSignal_exp_one`,
  `Papers.arxiv_2102_04398.hasNonRemovableJumpAt_exampleSignal_four`: the four-branch piecewise
  discontinuous test signal $f$ with non-removable jumps at $t = e^{-1}$, $t = e$, and $t = 4$.
* `Papers.arxiv_2102_04398.chiCont`, `Papers.arxiv_2102_04398.thetaPerturb`,
  `Papers.arxiv_2102_04398.chiDisc`, `Papers.arxiv_2102_04398.isExpSamplingKernel_chiCont`,
  `Papers.arxiv_2102_04398.isExpSamplingKernel_chiDisc`,
  `Papers.arxiv_2102_04398.not_continuousOn_chiDisc`: the continuous shifted B-spline kernel
  $\chi_c$, the four-point zero-sum perturbation $\theta$, and the discontinuous kernel
  $\chi_d = \chi_c + \theta$, both vanishing on $[1, e)$ with $\psi_\chi^- = 3/5$ on $[1, e)$.
* `Papers.arxiv_2102_04398.tendsto_chiCont_exampleSignal_exp_neg_one`,
  `Papers.arxiv_2102_04398.tendsto_chiDisc_exampleSignal_exp_neg_one`,
  `Papers.arxiv_2102_04398.tendsto_chiCont_exampleSignal_exp_one`,
  `Papers.arxiv_2102_04398.tendsto_chiDisc_exampleSignal_exp_one`,
  `Papers.arxiv_2102_04398.tendsto_chiCont_exampleSignal_four`,
  `Papers.arxiv_2102_04398.tendsto_chiDisc_exampleSignal_four`: theoretical asymptotic limits
  $8/5 = 1.60$, $13/5 = 2.60$, and $39/20 = 1.95$ at $t = e^{-1}$, $t = e$, and $t = 4$.
* `Papers.arxiv_2102_04398.unitJumpAtOne`, `Papers.arxiv_2102_04398.shiftedBSpline2`,
  `Papers.arxiv_2102_04398.counterexample_theorem3_at_one`,
  `Papers.arxiv_2102_04398.subUnitTent`, `Papers.arxiv_2102_04398.chiCounterT5`,
  `Papers.arxiv_2102_04398.bSpline2StrictPrinted`: genuine-carrier counterexamples at $t = 1$
  for the non-integer lattice characterization, the pointwise divergence theorem, and the
  necessity direction of full $w \to \infty$ jump convergence, plus the strict-endpoint printed
  formula for $\bar{B}_2$.

## Source correspondence

* Section 5.3 (`Kantorovich_Sampling.tex`, lines 574–714):
  piecewise signal $f$, continuous kernel $\chi_c$, discontinuous kernel $\chi_d = \chi_c + \theta$,
  and theoretical limits in Tables 1, 2, and 3 (``, ``,
  ``).

## Formalization Notes

* Section 2 (``, ``, ``, `arXiv:2102.04398v1`): at the degenerate
  point $t = 1$ where $\log 1 = 0$, $\{w \in \mathbb{R} : w \log 1 \notin \mathbb{Z}\} = \emptyset$,
  refuting `(i) → (ii)` of `` (`counterexample_theorem3_at_one`), pointwise divergence in
  `` (`tendsto_kantorovichExpSeries_shiftedBSpline2_unitJumpAtOne_one`), and `(i) → (ii)`
  of `` even for a continuous kernel (`tendsto_chiCounterT5_unitJumpAtOne_one`,
  `not_forall_psiMinus_chiCounterT5_eq`).
* Section 5.3 (lines 598–607, `arXiv:2102.04398v1`): the piecewise display for $\bar{B}_2(x)$
  prints strict inequalities $1 < x < e$ and $e^{-1} < x < 1$, giving value $0$ rather than $1$ at
  $x = 1$ and violating the partition-of-unity sum at $u = 1$ (`tsum_bSpline2StrictPrinted_one`,
  `not_isExpSamplingKernel_bSpline2StrictPrinted`); including $x = 1$ restores exact equality with
  `mellinBSpline 2` (`mellinBSpline_two_eq_piecewise`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2102_04398

/-! ### Piecewise discontinuous test signal -/

private theorem exp_neg_one_lt_exp_one : Real.exp (-1) < Real.exp 1 :=
  Real.exp_lt_exp.mpr (by norm_num)

private theorem exp_one_lt_four : Real.exp 1 < 4 :=
  Real.exp_one_lt_d9.trans (by norm_num)

/-- Piecewise discontinuous test signal taking values $2 / (1 + e t)$ on $(0, e^{-1})$, $2$ on
$[e^{-1}, e)$, $3$ on $[e, 4)$, $10 / (4 + t)$ on $[4, \infty)$, and $0$ on $(-\infty, 0]$. -/
noncomputable def exampleSignal (t : ℝ) : ℝ :=
  if 0 < t ∧ t < Real.exp (-1) then 2 / (1 + Real.exp 1 * t)
  else if Real.exp (-1) ≤ t ∧ t < Real.exp 1 then 2
  else if Real.exp 1 ≤ t ∧ t < 4 then 3
  else if 4 ≤ t then 10 / (4 + t)
  else 0

/-- Unfolding lemma for `exampleSignal`. -/
theorem exampleSignal_def (t : ℝ) :
    exampleSignal t =
      if 0 < t ∧ t < Real.exp (-1) then 2 / (1 + Real.exp 1 * t)
      else if Real.exp (-1) ≤ t ∧ t < Real.exp 1 then 2
      else if Real.exp 1 ≤ t ∧ t < 4 then 3
      else if 4 ≤ t then 10 / (4 + t)
      else 0 := by rfl

private theorem exampleSignal_of_mem_Ioo_zero_exp_neg_one {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (Real.exp (-1))) :
    exampleSignal t = 2 / (1 + Real.exp 1 * t) := by
  rw [exampleSignal_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, ht.2⟩ h]

private theorem exampleSignal_of_mem_Ico_exp_neg_one_exp_one {t : ℝ}
    (ht : t ∈ Ico (Real.exp (-1)) (Real.exp 1)) :
    exampleSignal t = 2 := by
  have hnot1 : ¬ (0 < t ∧ t < Real.exp (-1)) := fun h ↦ ht.1.not_gt h.2
  rw [exampleSignal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, ht.2⟩ h]

private theorem exampleSignal_of_mem_Ico_exp_one_four {t : ℝ}
    (ht : t ∈ Ico (Real.exp 1) 4) :
    exampleSignal t = 3 := by
  have hgt : Real.exp (-1) < t := exp_neg_one_lt_exp_one.trans_le ht.1
  have hnot1 : ¬ (0 < t ∧ t < Real.exp (-1)) := fun h ↦ hgt.not_gt h.2
  have hnot2 : ¬ (Real.exp (-1) ≤ t ∧ t < Real.exp 1) := fun h ↦ ht.1.not_gt h.2
  rw [exampleSignal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht.1, ht.2⟩ h]

private theorem exampleSignal_of_four_le {t : ℝ} (ht : 4 ≤ t) :
    exampleSignal t = 10 / (4 + t) := by
  have hgt_e : Real.exp 1 < t := exp_one_lt_four.trans_le ht
  have hgt_em1 : Real.exp (-1) < t := exp_neg_one_lt_exp_one.trans hgt_e
  have hnot1 : ¬ (0 < t ∧ t < Real.exp (-1)) := fun h ↦ hgt_em1.not_gt h.2
  have hnot2 : ¬ (Real.exp (-1) ≤ t ∧ t < Real.exp 1) := fun h ↦ hgt_e.not_gt h.2
  have hnot3 : ¬ (Real.exp 1 ≤ t ∧ t < 4) := fun h ↦ ht.not_gt h.2
  rw [exampleSignal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot3,
    ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private theorem measurable_exampleSignal : Measurable exampleSignal := by
  have h1 : MeasurableSet {t : ℝ | 0 < t ∧ t < Real.exp (-1)} := measurableSet_Ioo
  have h2 : MeasurableSet {t : ℝ | Real.exp (-1) ≤ t ∧ t < Real.exp 1} := measurableSet_Ico
  have h3 : MeasurableSet {t : ℝ | Real.exp 1 ≤ t ∧ t < 4} := measurableSet_Ico
  have h4 : MeasurableSet {t : ℝ | (4 : ℝ) ≤ t} := measurableSet_Ici
  have hm1 : Measurable (fun t : ℝ ↦ 2 / (1 + Real.exp 1 * t)) :=
    measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))
  have hm4 : Measurable (fun t : ℝ ↦ 10 / (4 + t)) :=
    measurable_const.div (measurable_const.add measurable_id)
  rw [funext exampleSignal_def]
  exact Measurable.ite h1 hm1
    (Measurable.ite h2 measurable_const
      (Measurable.ite h3 measurable_const
        (Measurable.ite h4 hm4 measurable_const)))

/-- `exampleSignal` is a bounded Lebesgue-measurable signal on $(0, \infty)$. -/
theorem isBoundedMeasurableSignal_exampleSignal : IsBoundedMeasurableSignal exampleSignal := by
  rw [isBoundedMeasurableSignal_iff, isBoundedOnPos_iff]
  refine ⟨measurable_exampleSignal.aestronglyMeasurable, 3, fun t ht ↦ ?_⟩
  rcases lt_or_ge t (Real.exp (-1)) with h1 | h1
  · rw [exampleSignal_of_mem_Ioo_zero_exp_neg_one ⟨ht, h1⟩]
    have hden : 1 < 1 + Real.exp 1 * t := by
      have : 0 < Real.exp 1 * t := mul_pos (Real.exp_pos 1) ht
      linarith
    rw [abs_of_pos (by positivity)]
    have hle2 : 2 / (1 + Real.exp 1 * t) ≤ 2 :=
      div_le_self zero_le_two hden.le
    linarith
  · rcases lt_or_ge t (Real.exp 1) with h2 | h2
    · rw [exampleSignal_of_mem_Ico_exp_neg_one_exp_one ⟨h1, h2⟩]
      norm_num
    · rcases lt_or_ge t 4 with h3 | h3
      · rw [exampleSignal_of_mem_Ico_exp_one_four ⟨h2, h3⟩]
        norm_num
      · rw [exampleSignal_of_four_le h3, abs_of_pos (by positivity), div_le_iff₀ (by linarith)]
        linarith

private theorem tendsto_exampleSignal_left_exp_neg_one :
    Tendsto exampleSignal (𝓝[<] (Real.exp (-1))) (𝓝 1) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ 2 / (1 + Real.exp 1 * t)) (Real.exp (-1)) := by
    have hne : 1 + Real.exp 1 * Real.exp (-1) ≠ 0 := by
      rw [← Real.exp_add]
      norm_num
    exact continuousAt_const.div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hne
  have hval : (2 : ℝ) / (1 + Real.exp 1 * Real.exp (-1)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have htend : Tendsto (fun t : ℝ ↦ 2 / (1 + Real.exp 1 * t))
      (𝓝[<] (Real.exp (-1))) (𝓝 1) := by
    have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (Real.exp (-1))))
    rwa [hval] at h
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (Real.exp_pos (-1))] with t ht
  exact (exampleSignal_of_mem_Ioo_zero_exp_neg_one ht).symm

private theorem tendsto_exampleSignal_right_exp_neg_one :
    Tendsto exampleSignal (𝓝[>] (Real.exp (-1))) (𝓝 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT exp_neg_one_lt_exp_one] with t ht
  exact (exampleSignal_of_mem_Ico_exp_neg_one_exp_one ⟨ht.1.le, ht.2⟩).symm

/-- Left-hand limit $f(e^{-1} - 0) = 1$ of `exampleSignal` at $t = e^{-1}$. -/
theorem leftLim_exampleSignal_exp_neg_one : leftLim exampleSignal (Real.exp (-1)) = 1 :=
  leftLim_eq_of_tendsto tendsto_exampleSignal_left_exp_neg_one

/-- Right-hand limit $f(e^{-1} + 0) = 2$ of `exampleSignal` at $t = e^{-1}$. -/
theorem rightLim_exampleSignal_exp_neg_one : rightLim exampleSignal (Real.exp (-1)) = 2 :=
  rightLim_eq_of_tendsto tendsto_exampleSignal_right_exp_neg_one

/-- `exampleSignal` has a non-removable jump discontinuity at $t = e^{-1}$. -/
theorem hasNonRemovableJumpAt_exampleSignal_exp_neg_one :
    HasNonRemovableJumpAt exampleSignal (Real.exp (-1)) := by
  rw [hasNonRemovableJumpAt_def, hasOneSidedLimitsAt_def,
    leftLim_exampleSignal_exp_neg_one, rightLim_exampleSignal_exp_neg_one]
  exact ⟨⟨⟨1, tendsto_exampleSignal_left_exp_neg_one⟩,
    ⟨2, tendsto_exampleSignal_right_exp_neg_one⟩⟩, by norm_num⟩

private theorem tendsto_exampleSignal_left_exp_one :
    Tendsto exampleSignal (𝓝[<] (Real.exp 1)) (𝓝 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT exp_neg_one_lt_exp_one] with t ht
  exact (exampleSignal_of_mem_Ico_exp_neg_one_exp_one ⟨ht.1.le, ht.2⟩).symm

private theorem tendsto_exampleSignal_right_exp_one :
    Tendsto exampleSignal (𝓝[>] (Real.exp 1)) (𝓝 3) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT exp_one_lt_four] with t ht
  exact (exampleSignal_of_mem_Ico_exp_one_four ⟨ht.1.le, ht.2⟩).symm

/-- Left-hand limit $f(e - 0) = 2$ of `exampleSignal` at $t = e$. -/
theorem leftLim_exampleSignal_exp_one : leftLim exampleSignal (Real.exp 1) = 2 :=
  leftLim_eq_of_tendsto tendsto_exampleSignal_left_exp_one

/-- Right-hand limit $f(e + 0) = 3$ of `exampleSignal` at $t = e$. -/
theorem rightLim_exampleSignal_exp_one : rightLim exampleSignal (Real.exp 1) = 3 :=
  rightLim_eq_of_tendsto tendsto_exampleSignal_right_exp_one

/-- `exampleSignal` has a non-removable jump discontinuity at $t = e$. -/
theorem hasNonRemovableJumpAt_exampleSignal_exp_one :
    HasNonRemovableJumpAt exampleSignal (Real.exp 1) := by
  rw [hasNonRemovableJumpAt_def, hasOneSidedLimitsAt_def,
    leftLim_exampleSignal_exp_one, rightLim_exampleSignal_exp_one]
  exact ⟨⟨⟨2, tendsto_exampleSignal_left_exp_one⟩,
    ⟨3, tendsto_exampleSignal_right_exp_one⟩⟩, by norm_num⟩

private theorem tendsto_exampleSignal_left_four :
    Tendsto exampleSignal (𝓝[<] 4) (𝓝 3) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT exp_one_lt_four] with t ht
  exact (exampleSignal_of_mem_Ico_exp_one_four ⟨ht.1.le, ht.2⟩).symm

private theorem tendsto_exampleSignal_right_four :
    Tendsto exampleSignal (𝓝[>] 4) (𝓝 (5 / 4)) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ 10 / (4 + t)) 4 :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
  have htend : Tendsto (fun t : ℝ ↦ 10 / (4 + t)) (𝓝[>] 4) (𝓝 (5 / 4)) := by
    have hval : (10 : ℝ) / (4 + 4) = 5 / 4 := by norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_gt : (4 : ℝ) < t := ht
  exact (exampleSignal_of_four_le ht_gt.le).symm

/-- Left-hand limit $f(4 - 0) = 3$ of `exampleSignal` at $t = 4$. -/
theorem leftLim_exampleSignal_four : leftLim exampleSignal 4 = 3 :=
  leftLim_eq_of_tendsto tendsto_exampleSignal_left_four

/-- Right-hand limit $f(4 + 0) = 5 / 4$ of `exampleSignal` at $t = 4$. -/
theorem rightLim_exampleSignal_four : rightLim exampleSignal 4 = 5 / 4 :=
  rightLim_eq_of_tendsto tendsto_exampleSignal_right_four

/-- `exampleSignal` has a non-removable jump discontinuity at $t = 4$. -/
theorem hasNonRemovableJumpAt_exampleSignal_four :
    HasNonRemovableJumpAt exampleSignal 4 := by
  rw [hasNonRemovableJumpAt_def, hasOneSidedLimitsAt_def,
    leftLim_exampleSignal_four, rightLim_exampleSignal_four]
  exact ⟨⟨⟨3, tendsto_exampleSignal_left_four⟩,
    ⟨5 / 4, tendsto_exampleSignal_right_four⟩⟩, by norm_num⟩

/-! ### Continuous and discontinuous benchmark kernels -/

private theorem expAbsMoment_add_le (ν : ℝ) (f g : ℝ → ℝ) :
    expAbsMoment ν (fun x : ℝ ↦ f x + g x) ≤ expAbsMoment ν f + expAbsMoment ν g := by
  rw [expAbsMoment_def]
  refine iSup₂_le fun u hu ↦ ?_
  rw [expAbsMomentAt_def]
  have hterm : ∀ k : ℤ,
      ENNReal.ofReal (|f (Real.exp (-k) * u) + g (Real.exp (-k) * u)| *
          |(k : ℝ) - Real.log u| ^ ν) ≤
        ENNReal.ofReal (|f (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν) +
          ENNReal.ofReal (|g (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν) := by
    intro k
    have hle : |f (Real.exp (-k) * u) + g (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν ≤
        |f (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν +
          |g (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν :=
      (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans_eq (add_mul _ _ _)
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity))
  refine (tsum_le_tsum hterm).trans ?_
  rw [tsum_add, ← expAbsMomentAt_def, ← expAbsMomentAt_def, expAbsMoment_def, expAbsMoment_def]
  gcongr
  · exact le_biSup (expAbsMomentAt ν f) hu
  · exact le_biSup (expAbsMomentAt ν g) hu

private theorem expAbsMoment_lt_top_of_bdd_support {φ : ℝ → ℝ} {R B ν : ℝ}
    (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (hbdd : ∀ x : ℝ, |φ x| ≤ B)
    (hsupp : ∀ x : ℝ, x ∉ Icc (Real.exp (-R)) (Real.exp R) → φ x = 0) :
    expAbsMoment ν φ < ⊤ := by
  rw [expAbsMoment_eq_iSup_Ico]
  let N : ℤ := ⌈R⌉
  let S : Finset ℤ := Finset.Icc (-N) (N + 1)
  let C : ℝ := B * (R + 1) ^ ν
  refine lt_of_le_of_lt (iSup₂_le fun u hu ↦ ?_)
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top S.card) (ENNReal.ofReal_lt_top (r := C)))
  have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu.1
  have hlog1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
  rw [expAbsMomentAt_def]
  have hout : ∀ k : ℤ, k ∉ S →
      ENNReal.ofReal (|φ (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν) = 0 := by
    intro k hk
    have hnot : Real.exp (-k) * u ∉ Icc (Real.exp (-R)) (Real.exp R) := by
      rintro ⟨hlow, hhigh⟩
      have harg_pos : 0 < Real.exp (-k) * u := mul_pos (Real.exp_pos _) hu_pos
      have hlog_arg : Real.log (Real.exp (-k) * u) = Real.log u - (k : ℝ) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp]
        ring
      have hl : -R ≤ Real.log u - (k : ℝ) := by
        rw [← hlog_arg]
        exact (Real.le_log_iff_exp_le harg_pos).mpr hlow
      have hr : Real.log u - (k : ℝ) ≤ R := by
        rw [← hlog_arg]
        exact (Real.log_le_iff_le_exp harg_pos).mpr hhigh
      have hRN : R ≤ (N : ℝ) := Int.le_ceil R
      have hk_low : -(N : ℝ) ≤ (k : ℝ) := by linarith
      have hk_high : (k : ℝ) < (N : ℝ) + 1 := by linarith
      have hk1 : -N ≤ k := by exact_mod_cast hk_low
      have hk2 : k < N + 1 := by exact_mod_cast hk_high
      exact hk (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
    rw [hsupp _ hnot]
    simp
  rw [tsum_eq_sum hout]
  refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal C) fun k _ ↦ ?_).trans_eq (by simp)
  by_cases hmem : Real.exp (-k) * u ∈ Icc (Real.exp (-R)) (Real.exp R)
  · have harg_pos : 0 < Real.exp (-k) * u := mul_pos (Real.exp_pos _) hu_pos
    have hlog_arg : Real.log (Real.exp (-k) * u) = Real.log u - (k : ℝ) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp]
      ring
    have hl : -R ≤ Real.log u - (k : ℝ) := by
      rw [← hlog_arg]
      exact (Real.le_log_iff_exp_le harg_pos).mpr hmem.1
    have hr : Real.log u - (k : ℝ) ≤ R := by
      rw [← hlog_arg]
      exact (Real.log_le_iff_le_exp harg_pos).mpr hmem.2
    have habs : |(k : ℝ) - Real.log u| ≤ R + 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul (hbdd _) (Real.rpow_le_rpow (abs_nonneg _) habs hν) (by positivity) hB
  · rw [hsupp _ hmem]
    simp

/-- Continuous shifted affine B-spline kernel
$\chi_c(t) = \frac{2}{5} \bar{B}_2(t e^{-2}) + \frac{3}{5} \bar{B}_2(t e)$ attaining jump parameter
$\alpha = 3 / 5$. -/
noncomputable def chiCont (t : ℝ) : ℝ :=
  combinedKernel 1 1 (3 / 5) (mellinBSpline 2) (mellinBSpline 2) t

/-- Unfolding lemma for `chiCont`. -/
theorem chiCont_def (t : ℝ) :
    chiCont t = combinedKernel 1 1 (3 / 5) (mellinBSpline 2) (mellinBSpline 2) t := by rfl

/-- Explicit two-term B-spline representation of `chiCont`. -/
theorem chiCont_eq (t : ℝ) :
    chiCont t =
      (2 / 5 : ℝ) * mellinBSpline 2 (t * Real.exp (-2)) +
        (3 / 5 : ℝ) * mellinBSpline 2 (t * Real.exp 1) := by
  rw [chiCont_def, combinedKernel_def]
  norm_num

/-- `chiCont` is an exponential sampling kernel. -/
theorem isExpSamplingKernel_chiCont : IsExpSamplingKernel chiCont := by
  rw [funext chiCont_def]
  exact isExpSamplingKernel_combinedKernel
    (isExpSamplingKernel_mellinBSpline (by decide))
    (isExpSamplingKernel_mellinBSpline (by decide))

/-- `chiCont` is continuous on $(0, \infty)$. -/
theorem continuousOn_chiCont : ContinuousOn chiCont (Ioi 0) := by
  rw [funext chiCont_def]
  exact continuousOn_combinedKernel
    (continuousOn_mellinBSpline (by decide))
    (continuousOn_mellinBSpline (by decide))

/-- `chiCont` vanishes identically on $[1, e)$. -/
theorem chiCont_eq_zero_on_Ico : ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), chiCont u = 0 :=
  combinedKernel_eq_zero_on_Ico (continuousOn_mellinBSpline (by decide))
    tsupport_mellinBSpline_two_subset tsupport_mellinBSpline_two_subset

/-- On $[1, e)$, the lower-truncated kernel sum $\psi_{\chi_c}^-(u)$ equals $3 / 5$. -/
theorem psiMinus_chiCont_eq_on_Ico : ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), psiMinus chiCont u = 3 / 5 :=
  psiMinus_combinedKernel_eq_on_Ico (isExpSamplingKernel_mellinBSpline (by decide))
    (continuousOn_mellinBSpline (by decide))
    tsupport_mellinBSpline_two_subset tsupport_mellinBSpline_two_subset

/-- Four-point zero-sum perturbation $\theta$ taking value $1$ at $t \in \{e, e^{-1}\}$, $-1$ at
$t \in \{e^2, e^{-2}\}$, and $0$ elsewhere. -/
noncomputable def thetaPerturb (t : ℝ) : ℝ :=
  if t = Real.exp 1 ∨ t = Real.exp (-1) then 1
  else if t = Real.exp 2 ∨ t = Real.exp (-2) then -1
  else 0

/-- Unfolding lemma for `thetaPerturb`. -/
theorem thetaPerturb_def (t : ℝ) :
    thetaPerturb t =
      if t = Real.exp 1 ∨ t = Real.exp (-1) then 1
      else if t = Real.exp 2 ∨ t = Real.exp (-2) then -1
      else 0 := by rfl

/-- Discontinuous exponential sampling kernel $\chi_d(t) = \chi_c(t) + \theta(t)$. -/
noncomputable def chiDisc (t : ℝ) : ℝ :=
  chiCont t + thetaPerturb t

/-- Unfolding lemma for `chiDisc`. -/
theorem chiDisc_def (t : ℝ) :
    chiDisc t = chiCont t + thetaPerturb t := by rfl

private theorem thetaPerturb_exp (s : ℝ) :
    thetaPerturb (Real.exp s) =
      if s = 1 ∨ s = -1 then 1 else if s = 2 ∨ s = -2 then -1 else 0 := by
  rw [thetaPerturb_def]
  simp only [Real.exp_eq_exp]

private theorem thetaPerturb_of_nonpos {t : ℝ} (ht : t ≤ 0) : thetaPerturb t = 0 := by
  rw [thetaPerturb_def]
  have hne : ∀ s : ℝ, t ≠ Real.exp s := fun s h ↦ (ht.trans_lt (Real.exp_pos s)).ne h
  simp [hne 1, hne (-1), hne 2, hne (-2)]

private theorem abs_thetaPerturb_le_one (t : ℝ) : |thetaPerturb t| ≤ 1 := by
  rw [thetaPerturb_def]
  split_ifs <;> norm_num

private theorem thetaPerturb_eq_zero_of_not_int_log {v : ℝ} (hv : 0 < v)
    (hnint : ¬ ∃ m : ℤ, Real.log v = m) : thetaPerturb v = 0 := by
  rw [← Real.exp_log hv, thetaPerturb_exp]
  have hne : ∀ m : ℤ, Real.log v ≠ (m : ℝ) := fun m hm ↦ hnint ⟨m, hm⟩
  have h1 : Real.log v ≠ 1 := by simpa using hne 1
  have hm1 : Real.log v ≠ -1 := by simpa using hne (-1)
  have h2 : Real.log v ≠ 2 := by simpa using hne 2
  have hm2 : Real.log v ≠ -2 := by simpa using hne (-2)
  simp [h1, hm1, h2, hm2]

/-- For every $u > 0$, the multiplicative integer-translate series
$\sum_{k \in \mathbb{Z}} \theta(e^{-k} u)$ sums to $0$. -/
theorem hasSum_thetaPerturb_zero {u : ℝ} (hu : 0 < u) :
    HasSum (fun k : ℤ ↦ thetaPerturb (Real.exp (-k) * u)) 0 := by
  by_cases hint : ∃ m : ℤ, Real.log u = m
  · obtain ⟨m, hm⟩ := hint
    have hu_eq : u = Real.exp m := by rw [← Real.exp_log hu, hm]
    let S : Finset ℤ := {m - 2, m - 1, m + 1, m + 2}
    have hterm : ∀ k : ℤ, thetaPerturb (Real.exp (-k) * u) =
        if k = m - 1 ∨ k = m + 1 then 1 else if k = m - 2 ∨ k = m + 2 then -1 else 0 := by
      intro k
      rw [hu_eq, ← Real.exp_add, thetaPerturb_exp]
      have h1 : -(k : ℝ) + (m : ℝ) = 1 ↔ k = m - 1 := by
        constructor <;> intro h
        · exact_mod_cast (by linarith : (k : ℝ) = (m : ℝ) - 1)
        · subst h; push_cast; ring
      have hm1 : -(k : ℝ) + (m : ℝ) = -1 ↔ k = m + 1 := by
        constructor <;> intro h
        · exact_mod_cast (by linarith : (k : ℝ) = (m : ℝ) + 1)
        · subst h; push_cast; ring
      have h2 : -(k : ℝ) + (m : ℝ) = 2 ↔ k = m - 2 := by
        constructor <;> intro h
        · exact_mod_cast (by linarith : (k : ℝ) = (m : ℝ) - 2)
        · subst h; push_cast; ring
      have hm2 : -(k : ℝ) + (m : ℝ) = -2 ↔ k = m + 2 := by
        constructor <;> intro h
        · exact_mod_cast (by linarith : (k : ℝ) = (m : ℝ) + 2)
        · subst h; push_cast; ring
      simp [h1, hm1, h2, hm2]
    have hout : ∀ k : ℤ, k ∉ S → thetaPerturb (Real.exp (-k) * u) = 0 := by
      intro k hk
      rw [hterm k]
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      obtain ⟨h1, h2, h3, h4⟩ := hk
      simp [h1, h2, h3, h4]
    have hsum_S : (∑ k ∈ S, thetaPerturb (Real.exp (-k) * u)) = 0 := by
      have hd1 : m - 2 ∉ ({m - 1, m + 1, m + 2} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hd2 : m - 1 ∉ ({m + 1, m + 2} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hd3 : m + 1 ∉ ({m + 2} : Finset ℤ) := by
        simp only [Finset.mem_singleton]; omega
      dsimp [S]
      rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
        Finset.sum_singleton]
      simp only [hterm]
      have : ¬ (m - 2 = m - 1 ∨ m - 2 = m + 1) := by omega
      have : ¬ (m + 2 = m - 1 ∨ m + 2 = m + 1) := by omega
      simp_all
    rw [← hsum_S]
    exact hasSum_sum_of_ne_finset_zero hout
  · have hzero : (fun k : ℤ ↦ thetaPerturb (Real.exp (-k) * u)) = 0 := by
      ext k
      refine thetaPerturb_eq_zero_of_not_int_log (mul_pos (Real.exp_pos _) hu) ?_
      rintro ⟨n, hn⟩
      rw [Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp] at hn
      exact hint ⟨n + k, by push_cast; linarith⟩
    rw [hzero]
    exact hasSum_zero

/-- On $[1, e)$, the lower-truncated sum $\psi_\theta^-(u)$ of `thetaPerturb` vanishes identically.
-/
theorem psiMinus_thetaPerturb_eq_zero_on_Ico :
    ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), psiMinus thetaPerturb u = 0 := by
  intro u hu
  rw [psiMinus_eq_tsum_ite]
  rcases eq_or_lt_of_le hu.1 with rfl | hu1
  · rw [Real.log_one]
    let S : Finset ℤ := {1, 2}
    have hterm : ∀ k : ℤ,
        (if (0 : ℝ) < (k : ℝ) then thetaPerturb (1 * Real.exp (-k)) else 0) =
          if k = 1 then 1 else if k = 2 then -1 else 0 := by
      intro k
      rw [one_mul, thetaPerturb_exp]
      rcases lt_trichotomy k 1 with hk | rfl | hk
      · have hnp : ¬ (0 : ℝ) < (k : ℝ) := by
          have : k ≤ 0 := by omega
          have : (k : ℝ) ≤ 0 := by exact_mod_cast this
          linarith
        have h1 : k ≠ 1 := by omega
        have h2 : k ≠ 2 := by omega
        simp [hnp, h1, h2]
      · simp
      · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
        · norm_num
        · have hpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hn1 : -(k : ℝ) ≠ 1 := by exact_mod_cast (by omega : -k ≠ 1)
          have hnm1 : -(k : ℝ) ≠ -1 := by exact_mod_cast (by omega : -k ≠ -1)
          have hn2 : -(k : ℝ) ≠ 2 := by exact_mod_cast (by omega : -k ≠ 2)
          have hnm2 : -(k : ℝ) ≠ -2 := by exact_mod_cast (by omega : -k ≠ -2)
          have hk1 : k ≠ 1 := by omega
          have hk2 : k ≠ 2 := by omega
          simp [hpos, hn1, hnm1, hn2, hnm2, hk1, hk2]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := S) fun k hk ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]]
    simp [S]
  · have hu_pos : 0 < u := zero_lt_one.trans hu1
    have hnint : ¬ ∃ m : ℤ, Real.log u = m := by
      rintro ⟨m, hm⟩
      have h0 : 0 < Real.log u := Real.log_pos hu1
      have h1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
      rw [hm] at h0 h1
      have hm0 : 0 < m := Int.cast_pos.mp h0
      have hm1 : m < 1 := by exact_mod_cast h1
      omega
    have hzero : ∀ k : ℤ,
        (if Real.log u < (k : ℝ) then thetaPerturb (u * Real.exp (-k)) else 0) = 0 := by
      intro k
      split_ifs with hk
      · refine thetaPerturb_eq_zero_of_not_int_log (mul_pos hu_pos (Real.exp_pos _)) ?_
        rintro ⟨n, hn⟩
        rw [Real.log_mul hu_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hn
        exact hnint ⟨n + k, by push_cast; linarith⟩
      · rfl
    simp_rw [hzero, tsum_zero]

/-- `thetaPerturb` vanishes identically on $[1, e)$. -/
theorem thetaPerturb_eq_zero_on_Ico : ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), thetaPerturb u = 0 := by
  intro u hu
  have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu.1
  have hlog1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
  rw [← Real.exp_log hu_pos, thetaPerturb_exp]
  have h1 : Real.log u ≠ 1 := hlog1.ne
  have hm1 : Real.log u ≠ -1 := by linarith
  have h2 : Real.log u ≠ 2 := by linarith
  have hm2 : Real.log u ≠ -2 := by linarith
  simp [h1, hm1, h2, hm2]

/-- `chiDisc` is discontinuous at $t = e$. -/
theorem not_continuousAt_chiDisc_exp_one : ¬ ContinuousAt chiDisc (Real.exp 1) := by
  intro hcont_disc
  have hcont_c : ContinuousAt chiCont (Real.exp 1) :=
    continuousOn_chiCont.continuousAt (Ioi_mem_nhds (Real.exp_pos 1))
  have htheta_eq : thetaPerturb = fun t : ℝ ↦ chiDisc t - chiCont t := by
    ext t
    rw [chiDisc_def]
    ring
  have hcont_theta : ContinuousAt thetaPerturb (Real.exp 1) := by
    rw [htheta_eq]
    exact hcont_disc.sub hcont_c
  have htend1 : Tendsto thetaPerturb (𝓝[>] (Real.exp 1)) (𝓝 1) := by
    have hval : thetaPerturb (Real.exp 1) = 1 := by rw [thetaPerturb_exp]; simp
    have h := hcont_theta.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (Real.exp 1)))
    rwa [hval] at h
  have htend0 : Tendsto thetaPerturb (𝓝[>] (Real.exp 1)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_lt_exp.mpr one_lt_two)] with t ht
    have ht_pos : 0 < t := (Real.exp_pos 1).trans ht.1
    have hlog1 : 1 < Real.log t := (Real.lt_log_iff_exp_lt ht_pos).mpr ht.1
    have hlog2 : Real.log t < 2 := (Real.log_lt_iff_lt_exp ht_pos).mpr ht.2
    rw [← Real.exp_log ht_pos, thetaPerturb_exp]
    have h1 : Real.log t ≠ 1 := hlog1.ne'
    have hm1 : Real.log t ≠ -1 := by linarith
    have h2 : Real.log t ≠ 2 := hlog2.ne
    have hm2 : Real.log t ≠ -2 := by linarith
    simp [h1, hm1, h2, hm2]
  have : (𝓝[>] (Real.exp 1)).NeBot := nhdsGT_neBot (Real.exp 1)
  linarith [tendsto_nhds_unique htend1 htend0]

/-- `chiDisc` is not continuous on $(0, \infty)$. -/
theorem not_continuousOn_chiDisc : ¬ ContinuousOn chiDisc (Ioi 0) := fun h ↦
  not_continuousAt_chiDisc_exp_one (h.continuousAt (Ioi_mem_nhds (Real.exp_pos 1)))

private theorem integrableOn_thetaPerturb : IntegrableOn thetaPerturb (Ioi 0) volume := by
  let F : Set ℝ := {Real.exp 1, Real.exp (-1), Real.exp 2, Real.exp (-2)}
  have hF_fin : F.Finite := by simp [F]
  have hsub : {t : ℝ | thetaPerturb t ≠ 0} ⊆ F := by
    intro t ht
    rw [mem_ofPred_eq, thetaPerturb_def] at ht
    by_cases h1 : t = Real.exp 1 ∨ t = Real.exp (-1)
    · rcases h1 with rfl | rfl <;> simp [F]
    · by_cases h2 : t = Real.exp 2 ∨ t = Real.exp (-2)
      · rcases h2 with rfl | rfl <;> simp [F]
      · simp [h1, h2] at ht
  have hae : (0 : ℝ → ℝ) =ᵐ[volume] thetaPerturb := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun t ht ↦ hsub (Ne.symm ht)) (hF_fin.measure_zero volume)
  exact (integrable_zero ℝ ℝ volume).congr hae |>.integrableOn

private theorem expAbsMoment_thetaPerturb_lt_top {ν : ℝ} (hν : 0 ≤ ν) :
    expAbsMoment ν thetaPerturb < ⊤ :=
  expAbsMoment_lt_top_of_bdd_support (R := 2) (B := 1) zero_le_one hν
    abs_thetaPerturb_le_one fun x hx ↦ by
      rcases le_or_gt x 0 with hx0 | hx_pos
      · exact thetaPerturb_of_nonpos hx0
      · have hnot : ∀ c : ℝ, -2 ≤ c → c ≤ 2 → Real.log x ≠ c := by
          intro c hc1 hc2 hlog
          apply hx
          rw [← Real.exp_log hx_pos, hlog]
          exact ⟨Real.exp_le_exp.mpr hc1, Real.exp_le_exp.mpr hc2⟩
        rw [← Real.exp_log hx_pos, thetaPerturb_exp]
        simp [hnot 1 (by norm_num) (by norm_num), hnot (-1) (by norm_num) (by norm_num),
          hnot 2 (by norm_num) (by norm_num), hnot (-2) (by norm_num) (by norm_num)]

/-- Despite its jump discontinuities, `chiDisc` satisfies all conditions of an exponential sampling
kernel. -/
theorem isExpSamplingKernel_chiDisc : IsExpSamplingKernel chiDisc := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [funext chiDisc_def]
    exact isExpSamplingKernel_chiCont.integrable.add integrableOn_thetaPerturb
  · obtain ⟨B, hB⟩ := isExpSamplingKernel_chiCont.bddOn_fund
    refine ⟨B + 1, fun u hu ↦ ?_⟩
    rw [chiDisc_def]
    exact (abs_add_le _ _).trans (add_le_add (hB u hu) (abs_thetaPerturb_le_one u))
  · intro u hu
    simpa [chiDisc_def] using
      (isExpSamplingKernel_chiCont.hasSum_one u hu).add (hasSum_thetaPerturb_zero hu)
  · obtain ⟨ν, hν_pos, hν_lt⟩ := isExpSamplingKernel_chiCont.exists_moment_lt_top
    refine ⟨ν, hν_pos, ?_⟩
    rw [funext chiDisc_def]
    exact (expAbsMoment_add_le ν chiCont thetaPerturb).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hν_lt, expAbsMoment_thetaPerturb_lt_top hν_pos.le⟩)

/-- `chiDisc` vanishes identically on $[1, e)$. -/
theorem chiDisc_eq_zero_on_Ico : ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), chiDisc u = 0 := by
  intro u hu
  rw [chiDisc_def, chiCont_eq_zero_on_Ico u hu, thetaPerturb_eq_zero_on_Ico u hu, add_zero]

/-- On $[1, e)$, the lower-truncated sum $\psi_{\chi_d}^-(u)$ of `chiDisc` equals $3 / 5$. -/
theorem psiMinus_chiDisc_eq_on_Ico :
    ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), psiMinus chiDisc u = 3 / 5 := by
  intro u hu
  have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
  have hs_c : Summable (fun k : ℤ ↦
      if Real.log u < (k : ℝ) then chiCont (u * Real.exp (-k)) else 0) := by
    refine Summable.of_norm_bounded (isExpSamplingKernel_chiCont.summable_abs hu_pos) fun k ↦ ?_
    rw [Real.norm_eq_abs, mul_comm u]
    split_ifs
    · exact le_rfl
    · simp
  have hs_t : Summable (fun k : ℤ ↦
      if Real.log u < (k : ℝ) then thetaPerturb (u * Real.exp (-k)) else 0) := by
    refine summable_of_ne_finset_zero (s := ({1, 2} : Finset ℤ)) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    split_ifs with hgt
    · have hk_pos : 0 < k := by
        have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu.1
        exact_mod_cast hlog0.trans_lt hgt
      have hk_ge3 : 3 ≤ k := by omega
      have hlog_arg : Real.log (u * Real.exp (-k)) < -2 := by
        have hlog1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge3
        rw [Real.log_mul hu_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        linarith
      have hpos_arg : 0 < u * Real.exp (-k) := mul_pos hu_pos (Real.exp_pos _)
      rw [← Real.exp_log hpos_arg, thetaPerturb_exp]
      have h1 : Real.log (u * Real.exp (-k)) ≠ 1 := by linarith
      have hm1 : Real.log (u * Real.exp (-k)) ≠ -1 := by linarith
      have h2 : Real.log (u * Real.exp (-k)) ≠ 2 := by linarith
      have hm2 : Real.log (u * Real.exp (-k)) ≠ -2 := hlog_arg.ne
      simp [h1, hm1, h2, hm2]
    · rfl
  have hsplit : psiMinus chiDisc u = psiMinus chiCont u + psiMinus thetaPerturb u := by
    rw [psiMinus_eq_tsum_ite, psiMinus_eq_tsum_ite, psiMinus_eq_tsum_ite, ← hs_c.tsum_add hs_t]
    congr 1
    ext k
    rw [chiDisc_def]
    split_ifs <;> ring
  rw [hsplit, psiMinus_chiCont_eq_on_Ico u hu, psiMinus_thetaPerturb_eq_zero_on_Ico u hu, add_zero]

/-! ### Theoretical benchmark limits at jump discontinuities -/

private theorem tendsto_chiCont_jump {f : ℝ → ℝ} (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (hlim : HasOneSidedLimitsAt f t) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries chiCont w f t) atTop
      (𝓝 ((3 / 5 : ℝ) * rightLim f t + (1 - 3 / 5) * leftLim f t)) :=
  tendsto_kantorovichExpSeries_of_psiMinus_eq_const isExpSamplingKernel_chiCont hf ht hlim
    chiCont_eq_zero_on_Ico psiMinus_chiCont_eq_on_Ico

private theorem tendsto_chiDisc_jump {f : ℝ → ℝ} (hf : IsBoundedMeasurableSignal f)
    {t : ℝ} (ht : 0 < t) (hlim : HasOneSidedLimitsAt f t) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries chiDisc w f t) atTop
      (𝓝 ((3 / 5 : ℝ) * rightLim f t + (1 - 3 / 5) * leftLim f t)) :=
  tendsto_kantorovichExpSeries_of_psiMinus_eq_const isExpSamplingKernel_chiDisc hf ht hlim
    chiDisc_eq_zero_on_Ico psiMinus_chiDisc_eq_on_Ico

private theorem hasOneSidedLimitsAt_of_jump {f : ℝ → ℝ} {t : ℝ}
    (h : HasNonRemovableJumpAt f t) : HasOneSidedLimitsAt f t :=
  ((hasNonRemovableJumpAt_def f t).mp h).1

/-- Asymptotic jump limit $(I_w^{\chi_c} f)(e^{-1}) \to 8 / 5 = 1.60$ as $w \to \infty$ for
`exampleSignal`. -/
theorem tendsto_chiCont_exampleSignal_exp_neg_one :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries chiCont w exampleSignal (Real.exp (-1)))
      atTop (𝓝 (8 / 5)) := by
  have h := tendsto_chiCont_jump isBoundedMeasurableSignal_exampleSignal (Real.exp_pos (-1))
    (hasOneSidedLimitsAt_of_jump hasNonRemovableJumpAt_exampleSignal_exp_neg_one)
  rwa [rightLim_exampleSignal_exp_neg_one, leftLim_exampleSignal_exp_neg_one,
    show (3 / 5 : ℝ) * 2 + (1 - 3 / 5) * 1 = 8 / 5 by norm_num] at h

/-- Asymptotic jump limit $(I_w^{\chi_d} f)(e^{-1}) \to 8 / 5 = 1.60$ as $w \to \infty$ for
`exampleSignal`. -/
theorem tendsto_chiDisc_exampleSignal_exp_neg_one :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries chiDisc w exampleSignal (Real.exp (-1)))
      atTop (𝓝 (8 / 5)) := by
  have h := tendsto_chiDisc_jump isBoundedMeasurableSignal_exampleSignal (Real.exp_pos (-1))
    (hasOneSidedLimitsAt_of_jump hasNonRemovableJumpAt_exampleSignal_exp_neg_one)
  rwa [rightLim_exampleSignal_exp_neg_one, leftLim_exampleSignal_exp_neg_one,
    show (3 / 5 : ℝ) * 2 + (1 - 3 / 5) * 1 = 8 / 5 by norm_num] at h

/-- Asymptotic jump limit $(I_w^{\chi_c} f)(e) \to 13 / 5 = 2.60$ as $w \to \infty$ for
`exampleSignal`. -/
theorem tendsto_chiCont_exampleSignal_exp_one :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries chiCont w exampleSignal (Real.exp 1))
      atTop (𝓝 (13 / 5)) := by
  have h := tendsto_chiCont_jump isBoundedMeasurableSignal_exampleSignal (Real.exp_pos 1)
    (hasOneSidedLimitsAt_of_jump hasNonRemovableJumpAt_exampleSignal_exp_one)
  rwa [rightLim_exampleSignal_exp_one, leftLim_exampleSignal_exp_one,
    show (3 / 5 : ℝ) * 3 + (1 - 3 / 5) * 2 = 13 / 5 by norm_num] at h

/-- Asymptotic jump limit $(I_w^{\chi_d} f)(e) \to 13 / 5 = 2.60$ as $w \to \infty$ for
`exampleSignal`. -/
theorem tendsto_chiDisc_exampleSignal_exp_one :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries chiDisc w exampleSignal (Real.exp 1))
      atTop (𝓝 (13 / 5)) := by
  have h := tendsto_chiDisc_jump isBoundedMeasurableSignal_exampleSignal (Real.exp_pos 1)
    (hasOneSidedLimitsAt_of_jump hasNonRemovableJumpAt_exampleSignal_exp_one)
  rwa [rightLim_exampleSignal_exp_one, leftLim_exampleSignal_exp_one,
    show (3 / 5 : ℝ) * 3 + (1 - 3 / 5) * 2 = 13 / 5 by norm_num] at h

/-- Asymptotic jump limit $(I_w^{\chi_c} f)(4) \to 39 / 20 = 1.95$ as $w \to \infty$ for
`exampleSignal`. -/
theorem tendsto_chiCont_exampleSignal_four :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries chiCont w exampleSignal 4)
      atTop (𝓝 (39 / 20)) := by
  have h := tendsto_chiCont_jump isBoundedMeasurableSignal_exampleSignal
    (by norm_num : (0 : ℝ) < 4)
    (hasOneSidedLimitsAt_of_jump hasNonRemovableJumpAt_exampleSignal_four)
  rwa [rightLim_exampleSignal_four, leftLim_exampleSignal_four,
    show (3 / 5 : ℝ) * (5 / 4) + (1 - 3 / 5) * 3 = 39 / 20 by norm_num] at h

/-- Asymptotic jump limit $(I_w^{\chi_d} f)(4) \to 39 / 20 = 1.95$ as $w \to \infty$ for
`exampleSignal`. -/
theorem tendsto_chiDisc_exampleSignal_four :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries chiDisc w exampleSignal 4)
      atTop (𝓝 (39 / 20)) := by
  have h := tendsto_chiDisc_jump isBoundedMeasurableSignal_exampleSignal
    (by norm_num : (0 : ℝ) < 4)
    (hasOneSidedLimitsAt_of_jump hasNonRemovableJumpAt_exampleSignal_four)
  rwa [rightLim_exampleSignal_four, leftLim_exampleSignal_four,
    show (3 / 5 : ℝ) * (5 / 4) + (1 - 3 / 5) * 3 = 39 / 20 by norm_num] at h

/-! ### Degenerate-point ($t = 1$) and strict-endpoint errata counterexamples -/

/-- Unit-step signal jumping from $0$ on $(-\infty, 1)$ to $1$ on $[1, \infty)$. -/
noncomputable def unitJumpAtOne (x : ℝ) : ℝ :=
  if 1 ≤ x then 1 else 0

/-- Unfolding lemma for `unitJumpAtOne`. -/
theorem unitJumpAtOne_def (x : ℝ) :
    unitJumpAtOne x = if 1 ≤ x then 1 else 0 := by rfl

/-- `unitJumpAtOne` is a bounded Lebesgue-measurable signal on $(0, \infty)$. -/
theorem isBoundedMeasurableSignal_unitJumpAtOne : IsBoundedMeasurableSignal unitJumpAtOne := by
  rw [isBoundedMeasurableSignal_iff, isBoundedOnPos_iff]
  have hmeas : Measurable unitJumpAtOne := by
    rw [funext unitJumpAtOne_def]
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  refine ⟨hmeas.aestronglyMeasurable, 1, fun x _ ↦ ?_⟩
  rw [unitJumpAtOne_def]
  split_ifs <;> norm_num

private theorem tendsto_unitJumpAtOne_left : Tendsto unitJumpAtOne (𝓝[<] 1) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx_lt : x < 1 := hx
  rw [unitJumpAtOne_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx_lt.not_ge]

private theorem tendsto_unitJumpAtOne_right : Tendsto unitJumpAtOne (𝓝[>] 1) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx_gt : 1 < x := hx
  rw [unitJumpAtOne_def, ite_eq_left_iff.mpr fun h ↦ absurd hx_gt.le h]

/-- Left-hand limit of `unitJumpAtOne` at $t = 1$ equals $0$. -/
theorem leftLim_unitJumpAtOne : leftLim unitJumpAtOne 1 = 0 :=
  leftLim_eq_of_tendsto tendsto_unitJumpAtOne_left

/-- Right-hand limit of `unitJumpAtOne` at $t = 1$ equals $1$. -/
theorem rightLim_unitJumpAtOne : rightLim unitJumpAtOne 1 = 1 :=
  rightLim_eq_of_tendsto tendsto_unitJumpAtOne_right

/-- `unitJumpAtOne` has a non-removable jump discontinuity at $t = 1$. -/
theorem hasNonRemovableJumpAt_unitJumpAtOne : HasNonRemovableJumpAt unitJumpAtOne 1 := by
  rw [hasNonRemovableJumpAt_def, hasOneSidedLimitsAt_def,
    leftLim_unitJumpAtOne, rightLim_unitJumpAtOne]
  exact ⟨⟨⟨0, tendsto_unitJumpAtOne_left⟩, ⟨1, tendsto_unitJumpAtOne_right⟩⟩, one_ne_zero⟩

/-- Shifted order-$2$ Mellin B-spline kernel $\bar{B}_2(e^{-1} x)$, supported in $[1, e^2]$. -/
noncomputable def shiftedBSpline2 (x : ℝ) : ℝ :=
  mellinBSpline 2 (Real.exp (-1) * x)

/-- Unfolding lemma for `shiftedBSpline2`. -/
theorem shiftedBSpline2_def (x : ℝ) :
    shiftedBSpline2 x = mellinBSpline 2 (Real.exp (-1) * x) := by rfl

/-- `shiftedBSpline2` is an exponential sampling kernel. -/
theorem isExpSamplingKernel_shiftedBSpline2 : IsExpSamplingKernel shiftedBSpline2 := by
  have heq : shiftedBSpline2 = fun x : ℝ ↦ mellinBSpline 2 (x * Real.exp (-1)) := by
    ext x
    rw [shiftedBSpline2_def, mul_comm]
  rw [heq]
  exact (isExpSamplingKernel_mellinBSpline (by decide)).comp_mul_exp (-1)

/-- On $(1, e)$, the lower-truncated kernel sum $\psi_\chi^-(u)$ of `shiftedBSpline2` vanishes
identically. -/
theorem psiMinus_shiftedBSpline2_eq_zero_on_Ioo :
    ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), psiMinus shiftedBSpline2 u = 0 := by
  intro u hu
  rw [psiMinus_eq_tsum_ite]
  have hzero : ∀ k : ℤ,
      (if Real.log u < (k : ℝ) then shiftedBSpline2 (u * Real.exp (-k)) else 0) = 0 := by
    intro k
    split_ifs with hk
    · rw [shiftedBSpline2_def]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
        have hk_pos : 0 < k := by exact_mod_cast (Real.log_pos hu.1).trans hk
        exact_mod_cast (by omega : 1 ≤ k)
      have hlt : Real.exp (-1) * (u * Real.exp (-k)) < Real.exp (-1) := by
        calc
          Real.exp (-1) * (u * Real.exp (-k))
              < Real.exp (-1) * (Real.exp 1 * Real.exp (-k)) := by
            gcongr; exact hu.2
          _ = Real.exp (-k) := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            one_mul]
          _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      by_contra hne
      exact hlt.not_ge (tsupport_mellinBSpline_two_subset (subset_tsupport _ hne)).1
    · rfl
  simp_rw [hzero, tsum_zero]

/-- `shiftedBSpline2` is strictly nonzero at $u = e^{1/2} \in (1, e)$. -/
theorem exists_mem_Ioo_shiftedBSpline2_ne_zero :
    ∃ u ∈ Ioo (1 : ℝ) (Real.exp 1), shiftedBSpline2 u ≠ 0 := by
  refine ⟨Real.exp (1 / 2), ⟨Real.one_lt_exp_iff.mpr (by norm_num),
    Real.exp_lt_exp.mpr (by norm_num)⟩, ?_⟩
  rw [shiftedBSpline2_def, ← Real.exp_add, mellinBSpline_exp, centralBSpline_two,
    show (-1 : ℝ) + 1 / 2 = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- At $t = 1$, `(I_w^{shiftedBSpline2} unitJumpAtOne)(1) = 0` identically for every $w > 0$. -/
theorem kantorovichExpSeries_shiftedBSpline2_unitJumpAtOne_one {w : ℝ} (hw : 0 < w) :
    kantorovichExpSeries shiftedBSpline2 w unitJumpAtOne 1 = 0 := by
  rw [kantorovichExpSeries_def]
  have hzero : ∀ k : ℤ,
      shiftedBSpline2 (Real.exp (-k) * (1 : ℝ) ^ w) *
        (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), unitJumpAtOne (Real.exp u)) = 0 := by
    intro k
    rw [Real.one_rpow, mul_one]
    rcases le_or_gt 0 k with hk0 | hk_neg
    · have hk_cast : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      have hker : shiftedBSpline2 (Real.exp (-k)) = 0 := by
        rw [shiftedBSpline2_def, ← Real.exp_add, mellinBSpline_exp, centralBSpline_two,
          abs_of_neg (by linarith), max_eq_left (by linarith)]
      rw [hker, zero_mul]
    · have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : k + 1 ≤ 0)
      have hle : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w :=
        div_le_div_of_nonneg_right (by linarith) hw.le
      have hint :
          (∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), unitJumpAtOne (Real.exp u)) =
            ∫ _ in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), (0 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le hle fun u hu ↦ by
          have hu_neg : u < 0 := hu.2.trans_le ((div_nonpos_iff.mpr (Or.inr ⟨hk1, hw.le⟩)))
          have hexp_lt : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu_neg
          rw [unitJumpAtOne_def, ite_eq_right_iff.mpr fun h ↦ absurd h hexp_lt.not_ge]
      rw [hint, intervalIntegral.integral_zero, mul_zero, mul_zero]
  simp_rw [hzero, tsum_zero]

/-- Despite `shiftedBSpline2` satisfying $\psi_\chi^- = 0$ on $(1, e)$ and being nonzero on
$(1, e)$, `(I_w^{shiftedBSpline2} unitJumpAtOne)(1)` converges to $0$ as $w \to \infty$, showing
that $t \ne 1$ is indispensable for pointwise divergence. -/
theorem tendsto_kantorovichExpSeries_shiftedBSpline2_unitJumpAtOne_one :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries shiftedBSpline2 w unitJumpAtOne 1) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  exact (kantorovichExpSeries_shiftedBSpline2_unitJumpAtOne_one hw).symm

/-- At $t = 1$, `nonIntLogFilter 1 = ⊥` makes convergence along $w \log t \notin \mathbb{Z}$
vacuously true for `chiCont`, `unitJumpAtOne`, and $\alpha = 0$ even though
$\psi_{\chi_c}^-(u) = 3 / 5 \ne 0$ on $(1, e)$, showing that $t \ne 1$ is required in the
non-integer lattice characterization. -/
theorem counterexample_theorem3_at_one :
    IsExpSamplingKernel chiCont ∧
      IsBoundedMeasurableSignal unitJumpAtOne ∧
      HasNonRemovableJumpAt unitJumpAtOne 1 ∧
      (∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), chiCont u = 0) ∧
      Tendsto (fun w : ℝ ↦ kantorovichExpSeries chiCont w unitJumpAtOne 1) (nonIntLogFilter 1)
        (𝓝 ((0 : ℝ) * rightLim unitJumpAtOne 1 + (1 - 0) * leftLim unitJumpAtOne 1)) ∧
      ¬ ∀ u ∈ Ioo (1 : ℝ) (Real.exp 1), psiMinus chiCont u = 0 := by
  refine ⟨isExpSamplingKernel_chiCont, isBoundedMeasurableSignal_unitJumpAtOne,
    hasNonRemovableJumpAt_unitJumpAtOne,
    fun u hu ↦ chiCont_eq_zero_on_Ico u (Ioo_subset_Ico_self hu), ?_, ?_⟩
  · rw [nonIntLogFilter_one]
    exact tendsto_bot
  · intro h
    have hmem : Real.exp (1 / 2) ∈ Ioo (1 : ℝ) (Real.exp 1) :=
      ⟨Real.one_lt_exp_iff.mpr (by norm_num), Real.exp_lt_exp.mpr (by norm_num)⟩
    have h0 := h (Real.exp (1 / 2)) hmem
    have h35 := psiMinus_chiCont_eq_on_Ico (Real.exp (1 / 2)) (Ioo_subset_Ico_self hmem)
    linarith

/-- Continuous compactly supported tent bump on $(e^{-1}, 1)$, supported in
$[e^{-3/4}, e^{-1/4}]$ and equal to $1$ at $u = e^{-1/2}$. -/
noncomputable def subUnitTent (u : ℝ) : ℝ :=
  if 0 < u then max 0 (1 - |4 * Real.log u + 2|) else 0

/-- Unfolding lemma for `subUnitTent`. -/
theorem subUnitTent_def (u : ℝ) :
    subUnitTent u = if 0 < u then max 0 (1 - |4 * Real.log u + 2|) else 0 := by rfl

private theorem subUnitTent_nonneg (u : ℝ) : 0 ≤ subUnitTent u := by
  rw [subUnitTent_def]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

private theorem subUnitTent_le_one (u : ℝ) : subUnitTent u ≤ 1 := by
  rw [subUnitTent_def]
  split_ifs
  · exact max_le zero_le_one (sub_le_self 1 (abs_nonneg _))
  · exact zero_le_one

private theorem abs_subUnitTent_le_one (u : ℝ) : |subUnitTent u| ≤ 1 := by
  rw [abs_of_nonneg (subUnitTent_nonneg u)]
  exact subUnitTent_le_one u

private theorem subUnitTent_eq_zero_of_notMem_Ioo {u : ℝ}
    (hu : u ∉ Ioo (Real.exp (-(3 / 4 : ℝ))) (Real.exp (-(1 / 4 : ℝ)))) :
    subUnitTent u = 0 := by
  rw [subUnitTent_def]
  split_ifs with hu_pos
  · rw [max_eq_left_iff]
    by_contra! hpos
    have habs : |4 * Real.log u + 2| < 1 := by linarith
    obtain ⟨hl, hr⟩ := abs_lt.mp habs
    refine hu ⟨?_, ?_⟩
    · rw [← Real.exp_log hu_pos]
      exact Real.exp_lt_exp.mpr (by linarith)
    · rw [← Real.exp_log hu_pos]
      exact Real.exp_lt_exp.mpr (by linarith)
  · rfl

private theorem subUnitTent_exp_int (m : ℤ) : subUnitTent (Real.exp m) = 0 := by
  rw [subUnitTent_def, ite_eq_left_iff.mpr fun h ↦ absurd (Real.exp_pos m) h, Real.log_exp,
    max_eq_left_iff]
  rcases le_or_gt 0 m with hm | hm
  · have hm' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [abs_of_pos (by linarith)]
    linarith
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    rw [abs_of_neg (by linarith)]
    linarith

private theorem continuousOn_subUnitTent : ContinuousOn subUnitTent (Ioi 0) := by
  have hprof : Continuous (fun s : ℝ ↦ max (0 : ℝ) (1 - |4 * s + 2|)) := by fun_prop
  have hlog : ContinuousOn Real.log (Ioi 0) := Real.continuousOn_log.mono fun _ hx ↦ hx.ne'
  refine (hprof.comp_continuousOn hlog).congr fun u hu ↦ ?_
  rw [subUnitTent_def, ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hu) h]; rfl

private theorem measurable_subUnitTent : Measurable subUnitTent := by
  have hprof : Continuous (fun s : ℝ ↦ max (0 : ℝ) (1 - |4 * s + 2|)) := by fun_prop
  rw [funext subUnitTent_def]
  exact Measurable.ite measurableSet_Ioi
    (hprof.measurable.comp Real.measurable_log) measurable_const

private theorem integrableOn_subUnitTent : IntegrableOn subUnitTent (Ioi 0) volume := by
  let K : Set ℝ := Icc (Real.exp (-(3 / 4 : ℝ))) (Real.exp (-(1 / 4 : ℝ)))
  have hK_int : IntegrableOn subUnitTent K volume := by
    refine IntegrableOn.of_bound measure_Icc_lt_top measurable_subUnitTent.aestronglyMeasurable 1 ?_
    filter_upwards with u
    simpa using abs_subUnitTent_le_one u
  have hind : EqOn (K.indicator subUnitTent) subUnitTent (Ioi 0) := fun u _ ↦ by
    by_cases huK : u ∈ K
    · exact indicator_of_mem huK _
    · rw [indicator_of_notMem huK]
      exact (subUnitTent_eq_zero_of_notMem_Ioo fun h ↦ huK ⟨h.1.le, h.2.le⟩).symm
  exact ((integrable_indicator_iff measurableSet_Icc).mpr hK_int).integrableOn.congr_fun
    hind measurableSet_Ioi

private theorem hasSum_subUnitTent_diff {u : ℝ} (hu : 0 < u) :
    HasSum (fun k : ℤ ↦
      subUnitTent (Real.exp (-k) * u) - subUnitTent (Real.exp (-2) * (Real.exp (-k) * u))) 0 := by
  let m : ℤ := ⌊Real.log u⌋
  let S : Finset ℤ := {m, m + 1}
  have hout : ∀ k : ℤ, k ∉ S → subUnitTent (Real.exp (-k) * u) = 0 := by
    intro k hk
    refine subUnitTent_eq_zero_of_notMem_Ioo fun hmem ↦ ?_
    have harg_pos : 0 < Real.exp (-k) * u := mul_pos (Real.exp_pos _) hu
    have hlog : Real.log (Real.exp (-k) * u) = Real.log u - (k : ℝ) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hu.ne', Real.log_exp]
      ring
    have hl : -(3 / 4 : ℝ) < Real.log u - (k : ℝ) := by
      rw [← hlog]
      exact (Real.lt_log_iff_exp_lt harg_pos).mpr hmem.1
    have hr : Real.log u - (k : ℝ) < -(1 / 4 : ℝ) := by
      rw [← hlog]
      exact (Real.log_lt_iff_lt_exp harg_pos).mpr hmem.2
    have hm_le : (m : ℝ) ≤ Real.log u := Int.floor_le _
    have hm_gt : Real.log u < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hk_gt : (m : ℝ) < (k : ℝ) := by linarith
    have hk_lt : (k : ℝ) < (m : ℝ) + 2 := by linarith
    have hk1 : m < k := by exact_mod_cast hk_gt
    have hk2 : k < m + 2 := by exact_mod_cast hk_lt
    have hk_eq : k = m + 1 := by omega
    exact hk (by simp [S, hk_eq])
  have hsum1 : HasSum (fun k : ℤ ↦ subUnitTent (Real.exp (-k) * u))
      (∑ k ∈ S, subUnitTent (Real.exp (-k) * u)) :=
    hasSum_sum_of_ne_finset_zero hout
  have hshift : (fun k : ℤ ↦ subUnitTent (Real.exp (-2) * (Real.exp (-k) * u))) =
      fun k : ℤ ↦ subUnitTent (Real.exp (-(↑(k + 2) : ℝ)) * u) := by
    ext k
    congr 1
    rw [← mul_assoc, ← Real.exp_add]
    push_cast
    ring_nf
  have hsum2 : HasSum (fun k : ℤ ↦ subUnitTent (Real.exp (-2) * (Real.exp (-k) * u)))
      (∑ k ∈ S, subUnitTent (Real.exp (-k) * u)) := by
    rw [hshift]
    exact (Equiv.addRight (2 : ℤ)).hasSum_iff.mpr hsum1
  simpa using hsum1.sub hsum2

/-- Continuous exponential sampling kernel $\chi_{\mathrm{T5}}(u) = \chi_c(u) + \tau(u) -
\tau(e^{-2} u)$ vanishing on $[1, e)$ whose Kantorovich series converges at $t = 1$ with
$\alpha = 3 / 5$ while $\psi_{\chi_{\mathrm{T5}}}^-(e^{1/2}) = 8 / 5 \ne 3 / 5$. -/
noncomputable def chiCounterT5 (u : ℝ) : ℝ :=
  chiCont u + subUnitTent u - subUnitTent (Real.exp (-2) * u)

/-- Unfolding lemma for `chiCounterT5`. -/
theorem chiCounterT5_def (u : ℝ) :
    chiCounterT5 u = chiCont u + subUnitTent u - subUnitTent (Real.exp (-2) * u) := by rfl

/-- `chiCounterT5` is an exponential sampling kernel. -/
theorem isExpSamplingKernel_chiCounterT5 : IsExpSamplingKernel chiCounterT5 := by
  have hint_shift : IntegrableOn (fun u : ℝ ↦ subUnitTent (Real.exp (-2) * u)) (Ioi 0) volume := by
    have hmul := (integrableOn_Ioi_comp_mul_left_iff subUnitTent 0 (Real.exp_pos (-2))).mpr
      (by simpa using integrableOn_subUnitTent)
    exact hmul
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [funext chiCounterT5_def]
    exact (isExpSamplingKernel_chiCont.integrable.add integrableOn_subUnitTent).sub hint_shift
  · obtain ⟨B, hB⟩ := isExpSamplingKernel_chiCont.bddOn_fund
    refine ⟨B + 2, fun u hu ↦ ?_⟩
    rw [chiCounterT5_def]
    have h1 := abs_sub (chiCont u + subUnitTent u) (subUnitTent (Real.exp (-2) * u))
    have h2 := abs_add_le (chiCont u) (subUnitTent u)
    linarith [hB u hu, abs_subUnitTent_le_one u, abs_subUnitTent_le_one (Real.exp (-2) * u)]
  · intro u hu
    have heq : (fun k : ℤ ↦ chiCounterT5 (Real.exp (-k) * u)) =
        fun k : ℤ ↦ chiCont (Real.exp (-k) * u) +
          (subUnitTent (Real.exp (-k) * u) -
            subUnitTent (Real.exp (-2) * (Real.exp (-k) * u))) := by
      ext k
      rw [chiCounterT5_def]
      ring
    rw [heq]
    simpa using (isExpSamplingKernel_chiCont.hasSum_one u hu).add (hasSum_subUnitTent_diff hu)
  · obtain ⟨ν, hν_pos, hν_lt⟩ := isExpSamplingKernel_chiCont.exists_moment_lt_top
    have hM1 : expAbsMoment ν subUnitTent < ⊤ :=
      expAbsMoment_lt_top_of_bdd_support (R := 2) (B := 1) zero_le_one hν_pos.le
        abs_subUnitTent_le_one fun x hx ↦
          subUnitTent_eq_zero_of_notMem_Ioo fun h ↦ hx
            ⟨(Real.exp_le_exp.mpr (by norm_num)).trans h.1.le,
             h.2.le.trans (Real.exp_le_exp.mpr (by norm_num))⟩
    have hM2 : expAbsMoment ν (fun u : ℝ ↦ -subUnitTent (Real.exp (-2) * u)) < ⊤ :=
      expAbsMoment_lt_top_of_bdd_support (R := 2) (B := 1) zero_le_one hν_pos.le
        (fun x ↦ by rw [abs_neg]; exact abs_subUnitTent_le_one _) fun x hx ↦ by
          rw [neg_eq_zero]
          refine subUnitTent_eq_zero_of_notMem_Ioo fun h ↦ hx ?_
          have hl := mul_le_mul_of_nonneg_left h.1.le (Real.exp_pos 2).le
          have hr := mul_le_mul_of_nonneg_left h.2.le (Real.exp_pos 2).le
          rw [← Real.exp_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            one_mul] at hl hr
          exact ⟨(Real.exp_le_exp.mpr (by norm_num)).trans hl,
            hr.trans (Real.exp_le_exp.mpr (by norm_num))⟩
    refine ⟨ν, hν_pos, ?_⟩
    have hrew : chiCounterT5 = fun u : ℝ ↦
        (chiCont u + subUnitTent u) + (-subUnitTent (Real.exp (-2) * u)) := by
      ext u
      rw [chiCounterT5_def]
      ring
    rw [hrew]
    refine (expAbsMoment_add_le ν _ _).trans_lt ?_
    refine ENNReal.add_lt_top.mpr ⟨(expAbsMoment_add_le ν _ _).trans_lt ?_, hM2⟩
    exact ENNReal.add_lt_top.mpr ⟨hν_lt, hM1⟩

/-- `chiCounterT5` is continuous on $(0, \infty)$. -/
theorem continuousOn_chiCounterT5 : ContinuousOn chiCounterT5 (Ioi 0) := by
  have hshift : ContinuousOn (fun u : ℝ ↦ subUnitTent (Real.exp (-2) * u)) (Ioi 0) :=
    continuousOn_subUnitTent.comp (continuous_const.mul continuous_id).continuousOn
      fun u hu ↦ mul_pos (Real.exp_pos (-2)) (mem_Ioi.mp hu)
  rw [funext chiCounterT5_def]
  exact (continuousOn_chiCont.add continuousOn_subUnitTent).sub hshift

/-- `chiCounterT5` vanishes identically on $[1, e)$. -/
theorem chiCounterT5_eq_zero_on_Ico : ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), chiCounterT5 u = 0 := by
  intro u hu
  rw [chiCounterT5_def, chiCont_eq_zero_on_Ico u hu]
  have hz1 : subUnitTent u = 0 :=
    subUnitTent_eq_zero_of_notMem_Ioo fun h ↦ by
      have hlt1 : Real.exp (-(1 / 4 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact (hu.1.trans_lt (h.2.trans hlt1)).false
  have hz2 : subUnitTent (Real.exp (-2) * u) = 0 :=
    subUnitTent_eq_zero_of_notMem_Ioo fun h ↦ by
      have hlt : Real.exp (-2) * u < Real.exp (-1) := by
        calc
          Real.exp (-2) * u < Real.exp (-2) * Real.exp 1 :=
            mul_lt_mul_of_pos_left hu.2 (Real.exp_pos (-2))
          _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      exact (hlt.trans (Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < -(3 / 4)))).not_gt h.1
  rw [hz1, hz2]
  norm_num

private theorem psiMinus_chiCounterT5_one : psiMinus chiCounterT5 1 = 3 / 5 := by
  have h1_mem : (1 : ℝ) ∈ Ico (1 : ℝ) (Real.exp 1) :=
    ⟨le_rfl, Real.one_lt_exp_iff.mpr zero_lt_one⟩
  rw [psiMinus_eq_tsum_ite, ← psiMinus_chiCont_eq_on_Ico 1 h1_mem, psiMinus_eq_tsum_ite]
  congr 1
  ext k
  split_ifs with hk
  · rw [one_mul, chiCounterT5_def,
      show Real.exp (-(k : ℝ)) = Real.exp ((-k : ℤ) : ℝ) by push_cast; rfl,
      subUnitTent_exp_int (-k),
      show Real.exp (-2) * Real.exp ((-k : ℤ) : ℝ) = Real.exp ((-k - 2 : ℤ) : ℝ) by
        rw [← Real.exp_add]; push_cast; ring_nf,
      subUnitTent_exp_int (-k - 2)]
    ring
  · rfl

/-- At $t = 1$, `(I_w^{chiCounterT5} unitJumpAtOne)(1)` converges as $w \to \infty$ to
$\frac{3}{5} f(1+0) + \frac{2}{5} f(1-0)$ because `intLogFilter 1 = atTop` and
$\psi_{\chi_{\mathrm{T5}}}^-(1) = 3 / 5$. -/
theorem tendsto_chiCounterT5_unitJumpAtOne_one :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries chiCounterT5 w unitJumpAtOne 1) atTop
      (𝓝 ((3 / 5 : ℝ) * rightLim unitJumpAtOne 1 + (1 - 3 / 5) * leftLim unitJumpAtOne 1)) := by
  have hint_eq : intLogFilter 1 = atTop := by
    have huniv : {w : ℝ | ∃ m : ℤ, w * Real.log 1 = m} = univ := by
      ext w
      simp only [Real.log_one, mul_zero, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨0, by simp⟩
    rw [intLogFilter_def, huniv, principal_univ, inf_top_eq]
  have h := tendsto_kantorovichExpSeries_intLogFilter isExpSamplingKernel_chiCounterT5
    isBoundedMeasurableSignal_unitJumpAtOne zero_lt_one
    (hasOneSidedLimitsAt_of_jump hasNonRemovableJumpAt_unitJumpAtOne)
  have hchi1 : chiCounterT5 1 = 0 :=
    chiCounterT5_eq_zero_on_Ico 1 ⟨le_rfl, Real.one_lt_exp_iff.mpr zero_lt_one⟩
  rwa [hint_eq, hchi1, psiMinus_chiCounterT5_one, zero_add, sub_zero] at h

/-- At $u = e^{1/2} \in [1, e)$, $\psi_{\chi_{\mathrm{T5}}}^-(e^{1/2}) = 8 / 5$. -/
theorem psiMinus_chiCounterT5_exp_half : psiMinus chiCounterT5 (Real.exp (1 / 2)) = 8 / 5 := by
  let u : ℝ := Real.exp (1 / 2)
  have hu_pos : 0 < u := Real.exp_pos (1 / 2)
  have hu_mem : u ∈ Ico (1 : ℝ) (Real.exp 1) :=
    ⟨(Real.one_lt_exp_iff.mpr (by norm_num)).le, Real.exp_lt_exp.mpr (by norm_num)⟩
  have hs_c : Summable (fun k : ℤ ↦
      if Real.log u < (k : ℝ) then chiCont (u * Real.exp (-k)) else 0) := by
    refine Summable.of_norm_bounded (isExpSamplingKernel_chiCont.summable_abs hu_pos) fun k ↦ ?_
    rw [Real.norm_eq_abs, mul_comm u]
    split_ifs
    · exact le_rfl
    · simp
  have htent_term : ∀ k : ℤ,
      (if Real.log u < (k : ℝ) then
          subUnitTent (u * Real.exp (-k)) - subUnitTent (Real.exp (-2) * (u * Real.exp (-k)))
        else 0) =
      if k = 1 then 1 else 0 := by
    intro k
    have hlog_u : Real.log u = 1 / 2 := Real.log_exp (1 / 2)
    rw [hlog_u]
    by_cases hk : (1 / 2 : ℝ) < (k : ℝ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      have hk_ge1 : 1 ≤ k := by
        have hk_pos : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
        omega
      have hz_shift : subUnitTent (Real.exp (-2) * (u * Real.exp (-k))) = 0 := by
        refine subUnitTent_eq_zero_of_notMem_Ioo fun hmem ↦ ?_
        have harg : Real.exp (-2) * (u * Real.exp (-k)) = Real.exp (-(3 / 2 : ℝ) - (k : ℝ)) := by
          dsimp [u]
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
        rw [harg] at hmem
        have hlt := Real.exp_lt_exp.mp hmem.1
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
        linarith
      rw [hz_shift, sub_zero]
      rcases eq_or_lt_of_le hk_ge1 with rfl | hk_gt1
      · simp only [↓reduceIte, Int.cast_one]
        have harg : u * Real.exp (-1) = Real.exp (-(1 / 2 : ℝ)) := by
          dsimp [u]
          rw [← Real.exp_add]
          norm_num
        rw [harg, subUnitTent_def, ite_eq_left_iff.mpr fun h ↦ absurd (Real.exp_pos _) h,
          Real.log_exp]
        norm_num
      · have hk_ne1 : k ≠ 1 := hk_gt1.ne'
        simp only [hk_ne1, ↓reduceIte]
        refine subUnitTent_eq_zero_of_notMem_Ioo fun hmem ↦ ?_
        have harg : u * Real.exp (-k) = Real.exp (1 / 2 - (k : ℝ)) := by
          dsimp [u]
          rw [← Real.exp_add]
          ring_nf
        rw [harg] at hmem
        have hlt := Real.exp_lt_exp.mp hmem.1
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        linarith
    · have hk_ne1 : k ≠ 1 := by rintro rfl; norm_num at hk
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne1]
  have hs_t : Summable (fun k : ℤ ↦ if k = 1 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {1}) fun k hk ↦ by simp at hk; simp [hk]
  have hsplit : psiMinus chiCounterT5 u =
      psiMinus chiCont u + ∑' k : ℤ, (if k = 1 then (1 : ℝ) else 0) := by
    rw [psiMinus_eq_tsum_ite, psiMinus_eq_tsum_ite, ← hs_c.tsum_add hs_t]
    congr 1
    ext k
    rw [← htent_term k, chiCounterT5_def]
    split_ifs <;> ring
  rw [hsplit, psiMinus_chiCont_eq_on_Ico u hu_mem, tsum_ite_eq]
  norm_num

/-- `psiMinus chiCounterT5` is not identically equal to $3 / 5$ on $[1, e)$, refuting the
necessity direction `(i) → (ii)` of the full $w \to \infty$ jump-convergence theorem at $t = 1$
even for a continuous kernel. -/
theorem not_forall_psiMinus_chiCounterT5_eq :
    ¬ ∀ u ∈ Ico (1 : ℝ) (Real.exp 1), psiMinus chiCounterT5 u = 3 / 5 := by
  intro h
  have hmem : Real.exp (1 / 2) ∈ Ico (1 : ℝ) (Real.exp 1) :=
    ⟨(Real.one_lt_exp_iff.mpr (by norm_num)).le, Real.exp_lt_exp.mpr (by norm_num)⟩
  have h35 := h (Real.exp (1 / 2)) hmem
  rw [psiMinus_chiCounterT5_exp_half] at h35
  norm_num at h35

/-- Piecewise formula for $\bar{B}_2(x)$ with strict inequalities at $x = 1$ as printed in the
implementation section, equal to $0$ rather than $1$ at $x = 1$. -/
noncomputable def bSpline2StrictPrinted (x : ℝ) : ℝ :=
  if 1 < x ∧ x < Real.exp 1 then 1 - Real.log x
  else if Real.exp (-1) < x ∧ x < 1 then 1 + Real.log x
  else 0

/-- Unfolding lemma for `bSpline2StrictPrinted`. -/
theorem bSpline2StrictPrinted_def (x : ℝ) :
    bSpline2StrictPrinted x =
      if 1 < x ∧ x < Real.exp 1 then 1 - Real.log x
      else if Real.exp (-1) < x ∧ x < 1 then 1 + Real.log x
      else 0 := by rfl

/-- Because `bSpline2StrictPrinted` has strict inequalities at $x = 1$, its integer-translate sum
at $u = 1$ evaluates to $0$ rather than $1$. -/
theorem tsum_bSpline2StrictPrinted_one :
    (∑' k : ℤ, bSpline2StrictPrinted (Real.exp (-k) * 1)) = 0 := by
  have hzero : ∀ k : ℤ, bSpline2StrictPrinted (Real.exp (-k) * 1) = 0 := by
    intro k
    rw [mul_one, bSpline2StrictPrinted_def]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hk1 : 1 ≤ -k := by omega
      have hge : Real.exp 1 ≤ Real.exp (-k) :=
        Real.exp_le_exp.mpr (by exact_mod_cast hk1)
      have hgt1 : 1 < Real.exp (-k) := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hge
      have hnot1 : ¬ (1 < Real.exp (-k) ∧ Real.exp (-k) < Real.exp 1) := fun h ↦ hge.not_gt h.2
      have hnot2 : ¬ (Real.exp (-1) < Real.exp (-k) ∧ Real.exp (-k) < 1) :=
        fun h ↦ hgt1.not_gt h.2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
    · simp
    · have hk1 : -k ≤ -1 := by omega
      have hle : Real.exp (-k) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by exact_mod_cast hk1)
      have hlt1 : Real.exp (-k) < 1 :=
        hle.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
      have hnot1 : ¬ (1 < Real.exp (-k) ∧ Real.exp (-k) < Real.exp 1) := fun h ↦ hlt1.not_gt h.1
      have hnot2 : ¬ (Real.exp (-1) < Real.exp (-k) ∧ Real.exp (-k) < 1) := fun h ↦ hle.not_gt h.1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
  simp_rw [hzero, tsum_zero]

/-- `bSpline2StrictPrinted` fails the partition-of-unity axiom at $u = 1$ and is therefore not an
exponential sampling kernel. -/
theorem not_isExpSamplingKernel_bSpline2StrictPrinted :
    ¬ IsExpSamplingKernel bSpline2StrictPrinted := by
  intro hχ
  have h1 := hχ.tsum_eq_one zero_lt_one
  rw [tsum_bSpline2StrictPrinted_one] at h1
  exact zero_ne_one h1

/-- Including the midpoint $x = 1$ via $1 \le x < e$ repairs the piecewise formula so that it
agrees identically with `mellinBSpline 2` across $\mathbb{R}$. -/
theorem mellinBSpline_two_eq_piecewise (x : ℝ) :
    mellinBSpline 2 x =
      if 1 ≤ x ∧ x < Real.exp 1 then 1 - Real.log x
      else if Real.exp (-1) < x ∧ x < 1 then 1 + Real.log x
      else 0 := by
  rcases le_or_gt x 0 with hx0 | hx_pos
  · rw [mellinBSpline_of_nonpos 2 hx0]
    have hnot1 : ¬ (1 ≤ x ∧ x < Real.exp 1) := fun h ↦ (hx0.trans_lt zero_lt_one).not_ge h.1
    have hnot2 : ¬ (Real.exp (-1) < x ∧ x < 1) :=
      fun h ↦ (hx0.trans_lt (Real.exp_pos (-1))).not_gt h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
  · rw [mellinBSpline_two_of_pos hx_pos]
    rcases lt_or_ge x 1 with hx_lt1 | hx_ge1
    · have hnot1 : ¬ (1 ≤ x ∧ x < Real.exp 1) := fun h ↦ hx_lt1.not_ge h.1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1]
      rcases le_or_gt x (Real.exp (-1)) with hx_le | hx_gt
      · have hnot2 : ¬ (Real.exp (-1) < x ∧ x < 1) := fun h ↦ hx_le.not_gt h.1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
        have hlog : Real.log x ≤ -1 := (Real.log_le_iff_le_exp hx_pos).mpr hx_le
        rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx_gt, hx_lt1⟩ h]
        have hlog_neg : Real.log x < 0 := Real.log_neg hx_pos hx_lt1
        have hlog_gt : -1 < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx_gt
        rw [abs_of_neg hlog_neg, sub_neg_eq_add, max_eq_right (by linarith)]
    · rcases lt_or_ge x (Real.exp 1) with hx_lt_e | hx_ge_e
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx_ge1, hx_lt_e⟩ h]
        have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
        have hlog1 : Real.log x < 1 := (Real.log_lt_iff_lt_exp hx_pos).mpr hx_lt_e
        rw [abs_of_nonneg hlog0, max_eq_right (by linarith)]
      · have hnot1 : ¬ (1 ≤ x ∧ x < Real.exp 1) := fun h ↦ hx_ge_e.not_gt h.2
        have hgt1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hx_ge_e
        have hnot2 : ¬ (Real.exp (-1) < x ∧ x < 1) := fun h ↦ hgt1.not_gt h.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]
        have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx_ge_e
        rw [abs_of_nonneg (zero_le_one.trans hlog1), max_eq_left (by linarith)]

end Papers.arxiv_2102_04398

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kupper, José Miguel Zapata, "Weakly
   maxitive set functions and their possibility distributions", arXiv:2103.15102,
   https://arxiv.org/abs/2103.15102. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2103_15102.Cramer

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Source Statement-Discrepancy Disproofs and Joint Non-Vacuity (`arXiv:2103.15102v3`)

This module formalizes standard-Lean-axioms counterexamples for the Case-1 source discrepancies in
Kupper and Zapata, *Weakly maxitive set functions and their possibility distributions*
(`arXiv:2103.15102v3`), alongside a joint non-vacuity witness for the repaired Theorem 7.9
(`thm:CramerRate`, proved in `Papers/arxiv_2103_15102/Cramer.lean`; see `README.md`
`## Formalization Notes`):

1. `disproof_literal_eq_upperCramer` (Theorem 7.9, `\eqref{eq:upperCramer}`, `main.tex:1225`):
   `\eqref{eq:upperCramer}` omits `\log`, printing
   $\limsup_{n\to\infty}\frac{1}{n}\mathbb{P}(X_n \in C) \le -\inf_{x \in C} \Lambda_+^*(x)$
   (where $\Lambda_+^*(x) = I_{\min}(x)$). Since $\frac{1}{n}\mathbb{P}(X_n \in C) \to 0$, this
   fails whenever $\inf_{x \in C} I_{\min}(x) > 0$ (witnessed by i.i.d. fair Bernoulli(1/2)
   variables in $(\mathbb{R}, [0,\infty))$ and $C = [3/4, \infty)$).
2. `disproof_literal_convexOpen_limit` (Theorem 7.9, `main.tex:1234`): the convex-open limit
   display in Theorem 7.9 likewise omits `\log`, printing
   $\lim_{n\to\infty}\frac{1}{n}\mathbb{P}(X_n \in O) = -\inf_{x \in O} \Lambda_+^*(x)$,
   falsified on the same witness with $O = (3/4, \infty)$.
3. `disproof_literal_logMgf_nonneg` (`main.tex:1212`): the codomain of $\Lambda$ is printed as
   $[0, \infty]$ rather than $[-\infty, \infty]$, which fails for bounded negative i.i.d. random
   variables in $\{-2, -1\}$ with $\mu = \mathrm{id} \in E_+^*$.
4. `disproof_literal_remark5_8_real_sublevel` (Remark 5.8, `main.tex:853`): Remark 5.8 asserts that
   on $E = \mathbb{R}$, every increasing lower semicontinuous function $I : \mathbb{R} \to
   [0,\infty)$
   satisfies $\{I \le \alpha\} = (-\infty, I(\alpha)] = {\downarrow}\{I(\alpha)\}$ and hence has
   compactly generated sublevel sets. Even for $I(x) = e^x / (1 + e^x)$ (strictly increasing and
   continuous) and $\alpha = 1$, $\{I \le 1\} = \mathbb{R}$ is not ${\downarrow}K$ for any
   compact $K \subseteq \mathbb{R}$.
5. `disproof_literal_remark5_8_formula_coercive` (Remark 5.8, `main.tex:853`): even when
   $I : \mathbb{R} \to [0, \infty)$ is increasing, continuous, finite, and coercive (e.g.
   $I(x) = \max(0, x - 1)$), the literal endpoint formula $\{I \le \alpha\} = (-\infty, I(\alpha)]$
   fails at $\alpha = 0$, where $\{I \le 0\} = (-\infty, 1] \ne (-\infty, 0] = (-\infty, I(0)]$.
6. `joint_nonvacuity_monotoneCramer`: verifies simultaneously that all hypotheses and nontrivial
   conclusions of the repaired `monotoneCramer_theorem` (Theorem 7.9) hold on the fair
   Bernoulli(1/2) witness.
-/

public section

namespace Papers.arxiv_2103_15102

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section BernoulliWitness

private noncomputable def bernoulliHalfMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac false) + ((1 / 2 : ℝ≥0∞) • Measure.dirac true)

private instance instIsProbBernoulliHalf : IsProbabilityMeasure bernoulliHalfMeasure where
  measure_univ := by
    simp only [bernoulliHalfMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1

private noncomputable def bernoulliSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliHalfMeasure)

private instance instIsProbBernoulliSeq : IsProbabilityMeasure bernoulliSeqMeasure := by
  dsimp only [bernoulliSeqMeasure]
  infer_instance

private def bernoulliRV (i : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω i then 1 else 0

private def negBernoulliRV (i : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω i then -1 else -2

private lemma measurable_bernoulliRV (i : ℕ) : Measurable (bernoulliRV i) :=
  (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (measurable_pi_apply i)

private lemma measurable_negBernoulliRV (i : ℕ) : Measurable (negBernoulliRV i) :=
  (measurable_of_countable (fun b : Bool ↦ if b then (-1 : ℝ) else -2)).comp
    (measurable_pi_apply i)

private lemma iIndepFun_bernoulliRV : iIndepFun bernoulliRV bernoulliSeqMeasure :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliHalfMeasure)
    (X := fun _ (b : Bool) ↦ if b then (1 : ℝ) else 0) (fun _ ↦ measurable_of_countable _)

private lemma iIndepFun_negBernoulliRV : iIndepFun negBernoulliRV bernoulliSeqMeasure :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliHalfMeasure)
    (X := fun _ (b : Bool) ↦ if b then (-1 : ℝ) else -2) (fun _ ↦ measurable_of_countable _)

private lemma identDistrib_bernoulliRV (i : ℕ) :
    IdentDistrib (bernoulliRV i) (bernoulliRV 0) bernoulliSeqMeasure bernoulliSeqMeasure where
  aemeasurable_fst := (measurable_bernoulliRV i).aemeasurable
  aemeasurable_snd := (measurable_bernoulliRV 0).aemeasurable
  map_eq := by
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hf : Measurable f := measurable_of_countable f
    have hcomp : ∀ k : ℕ, bernoulliRV k = f ∘ (fun ω : ℕ → Bool ↦ ω k) := fun _ ↦ rfl
    have heval : ∀ k : ℕ, bernoulliSeqMeasure.map (fun ω : ℕ → Bool ↦ ω k) =
        bernoulliHalfMeasure := fun k ↦
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ bernoulliHalfMeasure) k
    rw [hcomp i, hcomp 0, ← Measure.map_map hf (measurable_pi_apply i),
      ← Measure.map_map hf (measurable_pi_apply 0), heval i, heval 0]

private lemma identDistrib_negBernoulliRV (i : ℕ) :
    IdentDistrib (negBernoulliRV i) (negBernoulliRV 0) bernoulliSeqMeasure bernoulliSeqMeasure where
  aemeasurable_fst := (measurable_negBernoulliRV i).aemeasurable
  aemeasurable_snd := (measurable_negBernoulliRV 0).aemeasurable
  map_eq := by
    let f : Bool → ℝ := fun b ↦ if b then -1 else -2
    have hf : Measurable f := measurable_of_countable f
    have hcomp : ∀ k : ℕ, negBernoulliRV k = f ∘ (fun ω : ℕ → Bool ↦ ω k) := fun _ ↦ rfl
    have heval : ∀ k : ℕ, bernoulliSeqMeasure.map (fun ω : ℕ → Bool ↦ ω k) =
        bernoulliHalfMeasure := fun k ↦
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ bernoulliHalfMeasure) k
    rw [hcomp i, hcomp 0, ← Measure.map_map hf (measurable_pi_apply i),
      ← Measure.map_map hf (measurable_pi_apply 0), heval i, heval 0]

private lemma sampleMean_bernoulliRV_mem_Icc (n : ℕ) (ω : ℕ → Bool) :
    sampleMean bernoulliRV n ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sampleMean_def, Set.mem_Icc, smul_eq_mul]
  have hterm : ∀ i, 0 ≤ bernoulliRV i ω ∧ bernoulliRV i ω ≤ 1 := fun i ↦ by
    dsimp only [bernoulliRV]
    split_ifs <;> constructor <;> norm_num
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (n + 1), bernoulliRV i ω :=
    Finset.sum_nonneg fun i _ ↦ (hterm i).1
  have hsum_le : ∑ i ∈ Finset.range (n + 1), bernoulliRV i ω ≤ ((n + 1 : ℕ) : ℝ) := by
    calc ∑ i ∈ Finset.range (n + 1), bernoulliRV i ω
        ≤ ∑ _ ∈ Finset.range (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ (hterm i).2
      _ = ((n + 1 : ℕ) : ℝ) := by simp
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum_nonneg, ?_⟩
  calc (((n + 1 : ℕ) : ℝ)⁻¹) * ∑ i ∈ Finset.range (n + 1), bernoulliRV i ω
      ≤ (((n + 1 : ℕ) : ℝ)⁻¹) * ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    _ = 1 := inv_mul_cancel₀ hn_pos.ne'

private lemma isConvexTight_sampleMean_bernoulliRV (n : ℕ) :
    IsConvexTight bernoulliSeqMeasure (sampleMean bernoulliRV n) := by
  rw [isConvexTight_iff]
  intro ε hε
  refine ⟨Set.Icc (0 : ℝ) 1, convex_Icc 0 1, isCompact_Icc, ?_⟩
  have huniv : sampleMean bernoulliRV n ⁻¹' Set.Icc (0 : ℝ) 1 = Set.univ :=
    Set.eq_univ_of_forall (sampleMean_bernoulliRV_mem_Icc n)
  rw [huniv, measure_univ]
  exact ENNReal.ofReal_le_one.mpr (by linarith)

private lemma isConvexTight_bernoulliRV0 :
    IsConvexTight bernoulliSeqMeasure (bernoulliRV 0) := by
  have heq : sampleMean bernoulliRV 0 = bernoulliRV 0 := funext fun ω ↦ by
    simp [sampleMean_def]
  simpa only [heq] using isConvexTight_sampleMean_bernoulliRV 0

private lemma isConvexTight_negBernoulliRV0 :
    IsConvexTight bernoulliSeqMeasure (negBernoulliRV 0) := by
  rw [isConvexTight_iff]
  intro ε hε
  refine ⟨Set.Icc (-2 : ℝ) (-1), convex_Icc (-2) (-1), isCompact_Icc, ?_⟩
  have huniv : negBernoulliRV 0 ⁻¹' Set.Icc (-2 : ℝ) (-1) = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ by
      simp only [Set.mem_preimage, Set.mem_Icc, negBernoulliRV]
      split_ifs <;> constructor <;> norm_num
  rw [huniv, measure_univ]
  exact ENNReal.ofReal_le_one.mpr (by linarith)

private lemma cone_positive_real_iff (x y : ℝ) :
    x ≤ y ↔ y - x ∈ (ConvexCone.positive ℝ ℝ : Set ℝ) := by
  rw [SetLike.mem_coe, ConvexCone.mem_positive, sub_nonneg]

private lemma lintegral_bernoulli_exp (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * bernoulliRV 0 ω)) ∂bernoulliSeqMeasure =
      ENNReal.ofReal ((1 + Real.exp c) / 2) := by
  let g : Bool → ℝ≥0∞ := fun b ↦ ENNReal.ofReal (Real.exp (c * if b then (1 : ℝ) else 0))
  have hg : Measurable g := measurable_of_countable g
  have hcomp : (fun ω ↦ ENNReal.ofReal (Real.exp (c * bernoulliRV 0 ω))) =
      fun ω : ℕ → Bool ↦ g (ω 0) := rfl
  have heval : bernoulliSeqMeasure.map (fun ω : ℕ → Bool ↦ ω 0) = bernoulliHalfMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ bernoulliHalfMeasure) 0
  rw [hcomp, ← lintegral_map hg (measurable_pi_apply 0), heval]
  dsimp only [bernoulliHalfMeasure]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hg, lintegral_dirac' _ hg]
  simp only [g, ↓reduceIte, Bool.false_eq_true, mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma logMgf_bernoulli_id :
    logMgf bernoulliSeqMeasure (bernoulliRV 0) (ContinuousLinearMap.id ℝ ℝ) =
      (Real.log ((1 + Real.exp 1) / 2) : EReal) := by
  rw [logMgf_def]
  have heq : (fun ω ↦ ENNReal.ofReal (Real.exp ((ContinuousLinearMap.id ℝ ℝ) (bernoulliRV 0 ω)))) =
      fun ω ↦ ENNReal.ofReal (Real.exp (1 * bernoulliRV 0 ω)) := by
    ext ω; simp
  rw [heq, lintegral_bernoulli_exp 1]
  have hpos : 0 < (1 + Real.exp 1) / 2 := by positivity
  exact ENNReal.log_ofReal_of_pos hpos

private lemma log_bernoulli_id_pos_and_lt :
    0 < Real.log ((1 + Real.exp 1) / 2) ∧ Real.log ((1 + Real.exp 1) / 2) < 3 / 4 := by
  have h1 : 1 < (1 + Real.exp 1) / 2 := by
    have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have h2 : (1 + Real.exp 1) / 2 < 2 := by
    have hexp_lt := Real.exp_one_lt_d9
    linarith
  refine ⟨Real.log_pos h1, ?_⟩
  have hlog_lt := Real.log_lt_log (by linarith) h2
  have hlog2 := Real.log_two_lt_d9
  linarith

private lemma minimalRate_bernoulli_three_quarters_pos :
    0 < minimalRate (sampleMeanConcentration bernoulliSeqMeasure bernoulliRV measurable_bernoulliRV)
      (3 / 4 : ℝ) := by
  have hid_mem : ContinuousLinearMap.id ℝ ℝ ∈
      dualCone ℝ (ConvexCone.positive ℝ ℝ : Set ℝ) :=
    mem_dualCone_iff.mpr fun x hx ↦ by simpa [ConvexCone.mem_positive] using hx
  have hdual := minimalRate_sampleMean_eq_iSup_sub_logMgf (ConvexCone.positive ℝ ℝ)
    cone_positive_real_iff iIndepFun_bernoulliRV measurable_bernoulliRV
    identDistrib_bernoulliRV isConvexTight_bernoulliRV0 (3 / 4 : ℝ)
  have hle : (((ContinuousLinearMap.id ℝ ℝ) (3 / 4 : ℝ) : ℝ) : EReal) -
        logMgf bernoulliSeqMeasure (bernoulliRV 0) (ContinuousLinearMap.id ℝ ℝ) ≤
      ((minimalRate (sampleMeanConcentration bernoulliSeqMeasure bernoulliRV
        measurable_bernoulliRV) (3 / 4 : ℝ) : ℝ≥0∞) : EReal) := by
    rw [hdual]
    exact le_iSup_of_le (ContinuousLinearMap.id ℝ ℝ)
      (le_iSup (fun _ ↦ ((ContinuousLinearMap.id ℝ ℝ (3 / 4 : ℝ) : ℝ) : EReal) -
        logMgf bernoulliSeqMeasure (bernoulliRV 0) (ContinuousLinearMap.id ℝ ℝ)) hid_mem)
  rw [ContinuousLinearMap.id_apply, logMgf_bernoulli_id, ← EReal.coe_sub] at hle
  have hpos_diff : (0 : ℝ) < 3 / 4 - Real.log ((1 + Real.exp 1) / 2) := by
    linarith [log_bernoulli_id_pos_and_lt.2]
  have hgt0 : (0 : EReal) <
      ((minimalRate (sampleMeanConcentration bernoulliSeqMeasure bernoulliRV
        measurable_bernoulliRV) (3 / 4 : ℝ) : ℝ≥0∞) : EReal) :=
    lt_of_lt_of_le (EReal.coe_pos.mpr hpos_diff) hle
  by_contra h0
  have heq0 : minimalRate (sampleMeanConcentration bernoulliSeqMeasure bernoulliRV
      measurable_bernoulliRV) (3 / 4 : ℝ) = 0 := le_antisymm (not_lt.mp h0) bot_le
  rw [heq0, EReal.coe_ennreal_zero] at hgt0
  exact lt_irrefl (0 : EReal) hgt0

private lemma minimalRate_bernoulli_one_le_log_two :
    minimalRate (sampleMeanConcentration bernoulliSeqMeasure bernoulliRV measurable_bernoulliRV)
      (1 : ℝ) ≤ ENNReal.ofReal (Real.log 2) := by
  have hdual := minimalRate_sampleMean_eq_iSup_sub_logMgf (ConvexCone.positive ℝ ℝ)
    cone_positive_real_iff iIndepFun_bernoulliRV measurable_bernoulliRV
    identDistrib_bernoulliRV isConvexTight_bernoulliRV0 (1 : ℝ)
  have hsup_le : ((minimalRate (sampleMeanConcentration bernoulliSeqMeasure bernoulliRV
      measurable_bernoulliRV) (1 : ℝ) : ℝ≥0∞) : EReal) ≤ (Real.log 2 : EReal) := by
    rw [hdual]
    refine iSup_le fun μ ↦ iSup_le fun hμ ↦ ?_
    have hμ_eq : ∀ x : ℝ, μ x = μ 1 * x := fun x ↦ by
      calc μ x = μ (x • (1 : ℝ)) := by simp
        _ = x • μ 1 := map_smul μ x 1
        _ = μ 1 * x := by rw [smul_eq_mul, mul_comm]
    have hmgf_ge : ((μ 1 - Real.log 2 : ℝ) : EReal) ≤
        logMgf bernoulliSeqMeasure (bernoulliRV 0) μ := by
      rw [logMgf_def]
      have heq_fn : (fun ω ↦ ENNReal.ofReal (Real.exp (μ (bernoulliRV 0 ω)))) =
          fun ω ↦ ENNReal.ofReal (Real.exp (μ 1 * bernoulliRV 0 ω)) := by
        ext ω; rw [hμ_eq]
      rw [heq_fn, lintegral_bernoulli_exp (μ 1)]
      have hexp_half : Real.exp (μ 1) / 2 ≤ (1 + Real.exp (μ 1)) / 2 := by linarith
      have hlog_ge := ENNReal.log_monotone (ENNReal.ofReal_le_ofReal hexp_half)
      rw [ENNReal.log_ofReal_of_pos (by positivity),
        Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog_ge
      exact hlog_ge
    calc ((μ 1 : ℝ) : EReal) - logMgf bernoulliSeqMeasure (bernoulliRV 0) μ
        ≤ ((μ 1 : ℝ) : EReal) - ((μ 1 - Real.log 2 : ℝ) : EReal) := by
          rw [sub_eq_add_neg, sub_eq_add_neg]
          exact add_le_add_right (EReal.neg_le_neg_iff.mpr hmgf_ge) _
      _ = (Real.log 2 : EReal) := by
          rw [← EReal.coe_sub]; congr 1; ring
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  rw [← max_eq_left hlog2_nn, ← EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_le_coe_ennreal_iff] at hsup_le
  exact hsup_le

private lemma tendsto_inv_succ_mul_prob_zero (S : Set ℝ) :
    Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      (bernoulliSeqMeasure (sampleMean bernoulliRV n ⁻¹' S) : EReal)) atTop (𝓝 (0 : EReal)) := by
  have h0 : Tendsto (fun _ : ℕ ↦ (0 : EReal)) atTop (𝓝 (0 : EReal)) := tendsto_const_nhds
  have h_inv_real : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹ : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h1 : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp h_inv_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 h1 (fun n ↦ ?_) (fun n ↦ ?_)
  · exact mul_nonneg (EReal.coe_nonneg.mpr (by positivity)) (EReal.coe_ennreal_nonneg _)
  · calc ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          (bernoulliSeqMeasure (sampleMean bernoulliRV n ⁻¹' S) : EReal)
        ≤ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * (1 : EReal) :=
          mul_le_mul_of_nonneg_left
            (by exact_mod_cast (prob_le_one : bernoulliSeqMeasure _ ≤ 1))
            (EReal.coe_nonneg.mpr (by positivity))
      _ = ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) := mul_one _

end BernoulliWitness

section ErrataDisproofs

/-- **Case-1 disproof of literal `\eqref{eq:upperCramer}` (`main.tex:1225`, Theorem 7.9)**:
the source display omits `\log`, printing
`limsup_{n→∞} (1/n) * P(X_n ∈ C) ≤ -inf_{x ∈ C} Λ_+^*(x)` for every `C ∈ 𝒞_c^↑` (where
`\Lambda_+^*(x) = I_min(x)` by `\eqref{eq:mgfII}`). On the genuine i.i.d. fair Bernoulli(1/2)
witness in `(ℝ, [0, ∞))` satisfying all hypotheses of Theorem 7.9 and `C = [3/4, ∞) ∈ 𝒞_c^↑`,
the LHS is `0` whereas the RHS is strictly negative (see `README.md` `## Formalization Notes`). -/
theorem disproof_literal_eq_upperCramer :
    ∃ (Ω E : Type) (_ : MeasurableSpace Ω) (_ : AddCommGroup E) (_ : Module ℝ E)
      (_ : TopologicalSpace E) (_ : IsTopologicalAddGroup E) (_ : ContinuousSMul ℝ E)
      (_ : T2Space E) (_ : LocallyConvexSpace ℝ E) (_ : Preorder E)
      (_ : MeasurableSpace E) (_ : BorelSpace E) (_ : MeasurableAdd₂ E)
      (E_plus : ConvexCone ℝ E) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → E) (h_meas : ∀ i, Measurable (ξ i)) (C : Set E),
      (∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E)) ∧
      IsClosed (E_plus : Set E) ∧
      iIndepFun ξ P ∧
      (∀ i, IdentDistrib (ξ i) (ξ 0) P P) ∧
      IsConvexTight P (ξ 0) ∧
      (∀ n : ℕ, IsConvexTight P (sampleMean ξ n)) ∧
      IsCompactGenClosedUpper C ∧
      ¬ (limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ((P (sampleMean ξ n ⁻¹' C) : ℝ≥0∞) : EReal)) atTop ≤
        -((⨅ x ∈ C, minimalRate (sampleMeanConcentration P ξ h_meas) x : ℝ≥0∞) : EReal)) := by
  let C : Set ℝ := Set.Ici (3 / 4 : ℝ)
  have hC_eq : C = (upperClosure ({(3 / 4 : ℝ)} : Set ℝ) : Set ℝ) := by
    ext x; simp [C]
  have hC_cg : IsCompactGenClosedUpper C :=
    isCompactGenClosedUpper_iff.mpr
      ⟨isClosedUpper_iff.mpr ⟨isClosed_Ici, fun _ _ h hab ↦ hab.trans h⟩, {(3 / 4 : ℝ)},
        isCompact_singleton, hC_eq⟩
  refine ⟨ℕ → Bool, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ConvexCone.positive ℝ ℝ, bernoulliSeqMeasure, instIsProbBernoulliSeq,
    bernoulliRV, measurable_bernoulliRV, C, cone_positive_real_iff,
    by rw [ConvexCone.coe_positive]; exact isClosed_Ici, iIndepFun_bernoulliRV,
    identDistrib_bernoulliRV, isConvexTight_bernoulliRV0, isConvexTight_sampleMean_bernoulliRV,
    hC_cg, ?_⟩
  intro hfalse
  have hlim : limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ((bernoulliSeqMeasure (sampleMean bernoulliRV n ⁻¹' C) : ℝ≥0∞) : EReal)) atTop = 0 :=
    (tendsto_inv_succ_mul_prob_zero C).limsup_eq
  let J := sampleMeanConcentration bernoulliSeqMeasure bernoulliRV measurable_bernoulliRV
  have hinf_pos : 0 < ⨅ x ∈ C, minimalRate J x :=
    lt_of_lt_of_le minimalRate_bernoulli_three_quarters_pos
      (le_iInf fun x ↦ le_iInf fun hx ↦ minimalRate_monotone J hx)
  have hrhs_neg : -((⨅ x ∈ C, minimalRate J x : ℝ≥0∞) : EReal) < 0 := by
    rw [← neg_zero (G := EReal), EReal.neg_lt_neg_iff, ← EReal.coe_ennreal_zero,
      EReal.coe_ennreal_lt_coe_ennreal_iff]
    exact hinf_pos
  rw [hlim] at hfalse
  exact absurd (lt_of_le_of_lt hfalse hrhs_neg) (lt_irrefl _)

/-- **Case-1 disproof of the literal convex-open limit display (`main.tex:1234`, Theorem 7.9)**:
Theorem 7.9 prints `lim_{n→∞} (1/n) * P(X_n ∈ O) = -inf_{x ∈ O} Λ_+^*(x)` for every convex
`O ∈ 𝒪^↑` without `\log` (where `\Lambda_+^*(x) = I_min(x)` by `\eqref{eq:mgfII}`). On the fair
Bernoulli(1/2) witness in `(ℝ, [0, ∞))` and `O = (3/4, ∞)`, every hypothesis holds (including
convex tightness of all `X_n` and closedness of `E_+`), while the LHS sequence tends to `0` and
the RHS is strictly negative (see `README.md` `## Formalization Notes`). -/
theorem disproof_literal_convexOpen_limit :
    ∃ (Ω E : Type) (_ : MeasurableSpace Ω) (_ : AddCommGroup E) (_ : Module ℝ E)
      (_ : TopologicalSpace E) (_ : IsTopologicalAddGroup E) (_ : ContinuousSMul ℝ E)
      (_ : T2Space E) (_ : LocallyConvexSpace ℝ E) (_ : Preorder E)
      (_ : MeasurableSpace E) (_ : BorelSpace E) (_ : MeasurableAdd₂ E)
      (E_plus : ConvexCone ℝ E) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → E) (h_meas : ∀ i, Measurable (ξ i)) (O : Set E),
      (∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E)) ∧
      IsClosed (E_plus : Set E) ∧
      iIndepFun ξ P ∧
      (∀ i, IdentDistrib (ξ i) (ξ 0) P P) ∧
      IsConvexTight P (ξ 0) ∧
      (∀ n : ℕ, IsConvexTight P (sampleMean ξ n)) ∧
      Convex ℝ O ∧
      IsOpenUpper O ∧
      ¬ Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ((P (sampleMean ξ n ⁻¹' O) : ℝ≥0∞) : EReal)) atTop
        (𝓝 (-((⨅ x ∈ O, minimalRate (sampleMeanConcentration P ξ h_meas) x : ℝ≥0∞) : EReal))) := by
  let O : Set ℝ := Set.Ioi (3 / 4 : ℝ)
  have hO_conv : Convex ℝ O := convex_Ioi (3 / 4 : ℝ)
  have hO_ou : IsOpenUpper O := isOpenUpper_iff.mpr ⟨isOpen_Ioi, fun _ _ h hab ↦ hab.trans_le h⟩
  refine ⟨ℕ → Bool, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ConvexCone.positive ℝ ℝ, bernoulliSeqMeasure, instIsProbBernoulliSeq,
    bernoulliRV, measurable_bernoulliRV, O, cone_positive_real_iff,
    by rw [ConvexCone.coe_positive]; exact isClosed_Ici, iIndepFun_bernoulliRV,
    identDistrib_bernoulliRV, isConvexTight_bernoulliRV0, isConvexTight_sampleMean_bernoulliRV,
    hO_conv, hO_ou, ?_⟩
  intro hfalse
  have huniq := tendsto_nhds_unique (tendsto_inv_succ_mul_prob_zero O) hfalse
  let J := sampleMeanConcentration bernoulliSeqMeasure bernoulliRV measurable_bernoulliRV
  have hinf_pos : 0 < ⨅ x ∈ O, minimalRate J x :=
    lt_of_lt_of_le minimalRate_bernoulli_three_quarters_pos
      (le_iInf fun x ↦ le_iInf fun hx ↦ minimalRate_monotone J hx.le)
  have hrhs_neg : -((⨅ x ∈ O, minimalRate J x : ℝ≥0∞) : EReal) < 0 := by
    rw [← neg_zero (G := EReal), EReal.neg_lt_neg_iff, ← EReal.coe_ennreal_zero,
      EReal.coe_ennreal_lt_coe_ennreal_iff]
    exact hinf_pos
  rw [← huniq] at hrhs_neg
  exact lt_irrefl _ hrhs_neg

/-- **Case-1 disproof of the nonnegative codomain typo `\Lambda : E_+^* \to [0, \infty]`
(`main.tex:1212`, preceding Theorem 7.9)**:
for an i.i.d. bounded random variable taking values in `{-2, -1} ⊆ ℝ` with cone `[0, ∞)` and
$\mu = \mathrm{id} \in E_+^*$, we have $\Lambda(\mathrm{id}) \le -1 < 0$ (see `README.md`
`## Formalization Notes`). -/
theorem disproof_literal_logMgf_nonneg :
    ∃ (Ω E : Type) (_ : MeasurableSpace Ω) (_ : AddCommGroup E) (_ : Module ℝ E)
      (_ : TopologicalSpace E) (_ : IsTopologicalAddGroup E) (_ : ContinuousSMul ℝ E)
      (_ : T2Space E) (_ : LocallyConvexSpace ℝ E) (_ : Preorder E)
      (_ : MeasurableSpace E) (_ : BorelSpace E) (_ : MeasurableAdd₂ E)
      (E_plus : ConvexCone ℝ E) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → E),
      (∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E)) ∧
      IsClosed (E_plus : Set E) ∧
      iIndepFun ξ P ∧
      (∀ i, Measurable (ξ i)) ∧
      (∀ i, IdentDistrib (ξ i) (ξ 0) P P) ∧
      IsConvexTight P (ξ 0) ∧
      ¬ (∀ μ : E →L[ℝ] ℝ, μ ∈ dualCone E (E_plus : Set E) → (0 : EReal) ≤ logMgf P (ξ 0) μ) := by
  refine ⟨ℕ → Bool, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ConvexCone.positive ℝ ℝ, bernoulliSeqMeasure, instIsProbBernoulliSeq,
    negBernoulliRV, cone_positive_real_iff,
    by rw [ConvexCone.coe_positive]; exact isClosed_Ici,
    iIndepFun_negBernoulliRV, measurable_negBernoulliRV, identDistrib_negBernoulliRV,
    isConvexTight_negBernoulliRV0, ?_⟩
  intro hnonneg
  have hid_mem : ContinuousLinearMap.id ℝ ℝ ∈
      dualCone ℝ (ConvexCone.positive ℝ ℝ : Set ℝ) :=
    mem_dualCone_iff.mpr fun x hx ↦ by simpa [ConvexCone.mem_positive] using hx
  have hle0 := hnonneg (ContinuousLinearMap.id ℝ ℝ) hid_mem
  have h_int_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (negBernoulliRV 0 ω)) ∂bernoulliSeqMeasure ≤
      ENNReal.ofReal (Real.exp (-1)) := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (negBernoulliRV 0 ω)) ∂bernoulliSeqMeasure
        ≤ ∫⁻ _ : ℕ → Bool, ENNReal.ofReal (Real.exp (-1)) ∂bernoulliSeqMeasure := by
          refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          dsimp only [negBernoulliRV]
          split_ifs <;> norm_num
      _ = ENNReal.ofReal (Real.exp (-1)) := by rw [lintegral_const, measure_univ, mul_one]
  have hlog_le : logMgf bernoulliSeqMeasure (negBernoulliRV 0) (ContinuousLinearMap.id ℝ ℝ) ≤
      ((-1 : ℝ) : EReal) := by
    rw [logMgf_def]
    simpa only [ContinuousLinearMap.id_apply] using
      (ENNReal.log_monotone h_int_le).trans_eq
        (by rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp])
  have hbad := hle0.trans hlog_le
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hbad
  linarith

end ErrataDisproofs

section NonVacuity

/-- **Joint non-vacuity witness for Theorem 7.9 (`monotoneCramer_theorem`,
`main.tex:1217–1237`)**:
the hypotheses of all three parts of `monotoneCramer_theorem` are jointly satisfied on the
non-degenerate i.i.d. fair Bernoulli(1/2) sequence in `(ℝ, [0, ∞))`, with non-degenerate
finite positive minimal rate on `(3/4, ∞)`, strictly positive `logMgf` on `id`, and nontrivial
tail probabilities (see `README.md` `## Formalization Notes`). -/
theorem joint_nonvacuity_monotoneCramer :
    ∃ (Ω E : Type) (_ : MeasurableSpace Ω) (_ : AddCommGroup E) (_ : Module ℝ E)
      (_ : TopologicalSpace E) (_ : IsTopologicalAddGroup E) (_ : ContinuousSMul ℝ E)
      (_ : T2Space E) (_ : LocallyConvexSpace ℝ E) (_ : Preorder E)
      (_ : MeasurableSpace E) (_ : BorelSpace E) (_ : MeasurableAdd₂ E)
      (E_plus : ConvexCone ℝ E) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : ℕ → Ω → E) (h_meas : ∀ i, Measurable (ξ i)) (C O : Set E) (μ : E →L[ℝ] ℝ),
      (∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E)) ∧
      IsClosed (E_plus : Set E) ∧
      iIndepFun ξ P ∧
      (∀ i, IdentDistrib (ξ i) (ξ 0) P P) ∧
      IsConvexTight P (ξ 0) ∧
      (∀ n : ℕ, IsConvexTight P (sampleMean ξ n)) ∧
      IsCompactGenClosedUpper C ∧
      Convex ℝ O ∧
      IsOpenUpper O ∧
      μ ∈ dualCone E (E_plus : Set E) ∧
      (0 : EReal) < logMgf P (ξ 0) μ ∧
      (0 : ℝ≥0∞) < ⨅ x ∈ C, minimalRate (sampleMeanConcentration P ξ h_meas) x ∧
      (⨅ x ∈ O, minimalRate (sampleMeanConcentration P ξ h_meas) x) < ⊤ ∧
      0 < P (sampleMean ξ 0 ⁻¹' O) := by
  let C : Set ℝ := Set.Ici (3 / 4 : ℝ)
  let O : Set ℝ := Set.Ioi (3 / 4 : ℝ)
  have hC_eq : C = (upperClosure ({(3 / 4 : ℝ)} : Set ℝ) : Set ℝ) := by
    ext x; simp [C]
  have hC_cg : IsCompactGenClosedUpper C :=
    isCompactGenClosedUpper_iff.mpr
      ⟨isClosedUpper_iff.mpr ⟨isClosed_Ici, fun _ _ h hab ↦ hab.trans h⟩, {(3 / 4 : ℝ)},
        isCompact_singleton, hC_eq⟩
  have hO_conv : Convex ℝ O := convex_Ioi (3 / 4 : ℝ)
  have hO_ou : IsOpenUpper O := isOpenUpper_iff.mpr ⟨isOpen_Ioi, fun _ _ h hab ↦ hab.trans_le h⟩
  have hid_mem : ContinuousLinearMap.id ℝ ℝ ∈
      dualCone ℝ (ConvexCone.positive ℝ ℝ : Set ℝ) :=
    mem_dualCone_iff.mpr fun x hx ↦ by simpa [ConvexCone.mem_positive] using hx
  refine ⟨ℕ → Bool, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ConvexCone.positive ℝ ℝ, bernoulliSeqMeasure, instIsProbBernoulliSeq,
    bernoulliRV, measurable_bernoulliRV, C, O, ContinuousLinearMap.id ℝ ℝ, cone_positive_real_iff,
    by rw [ConvexCone.coe_positive]; exact isClosed_Ici, iIndepFun_bernoulliRV,
    identDistrib_bernoulliRV, isConvexTight_bernoulliRV0, isConvexTight_sampleMean_bernoulliRV,
    hC_cg, hO_conv, hO_ou, hid_mem, ?_, ?_, ?_, ?_⟩
  · rw [logMgf_bernoulli_id, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact log_bernoulli_id_pos_and_lt.1
  · exact lt_of_lt_of_le minimalRate_bernoulli_three_quarters_pos
      (le_iInf fun x ↦ le_iInf fun hx ↦ minimalRate_monotone _ hx)
  · have h1_mem : (1 : ℝ) ∈ O := by dsimp only [O]; norm_num
    have hinf_le : ⨅ x ∈ O,
          minimalRate (sampleMeanConcentration bernoulliSeqMeasure bernoulliRV
            measurable_bernoulliRV) x ≤
        minimalRate (sampleMeanConcentration bernoulliSeqMeasure bernoulliRV
          measurable_bernoulliRV) 1 :=
      iInf_le_of_le 1 (iInf_le _ h1_mem)
    exact lt_of_le_of_lt (hinf_le.trans minimalRate_bernoulli_one_le_log_two) ENNReal.ofReal_lt_top
  · have hsub : {ω : ℕ → Bool | ω 0 = true} ⊆ sampleMean bernoulliRV 0 ⁻¹' O := fun ω hω ↦ by
      change (3 / 4 : ℝ) < sampleMean bernoulliRV 0 ω
      simp only [sampleMean_def, Nat.zero_add, Nat.cast_one, inv_one, one_smul, Finset.range_one,
        Finset.sum_singleton]
      dsimp only [bernoulliRV]
      rw [hω]; norm_num
    have hmeas0 : bernoulliSeqMeasure {ω : ℕ → Bool | ω 0 = true} = (1 / 2 : ℝ≥0∞) := by
      have heq : {ω : ℕ → Bool | ω 0 = true} = (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' {true} := rfl
      have heval : bernoulliSeqMeasure.map (fun ω : ℕ → Bool ↦ ω 0) = bernoulliHalfMeasure :=
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ bernoulliHalfMeasure) 0
      rw [heq, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true), heval]
      simp [bernoulliHalfMeasure]
    have hpos_half : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
    exact lt_of_lt_of_le hpos_half (hmeas0 ▸ measure_mono hsub)

end NonVacuity

section Remark5_8Disproof

/-- **Case-1 disproof of the Remark 5.8 sublevel compact-generation claim (`main.tex:853`)**:
Remark 5.8 asserts that on $E = \mathbb{R}$, every increasing lower semicontinuous function
$I : \mathbb{R} \to [0, \infty)$ satisfies
$\{I \le \alpha\} = (-\infty, I(\alpha)] = {\downarrow}\{I(\alpha)\}$ and hence has compactly
generated sublevel sets. Even for the strictly increasing continuous finite function
$I(x) = e^x / (1 + e^x)$, taking $\alpha = 1$ yields $\{I \le 1\} = \mathbb{R}$, which is not
the lower closure ${\downarrow}K$ of any compact set $K \subseteq \mathbb{R}$ (see `README.md`
`## Formalization Notes`). -/
theorem disproof_literal_remark5_8_real_sublevel :
    ∃ (I : ℝ → ℝ≥0∞), StrictMono I ∧ Continuous I ∧ (∀ x, I x ≠ ⊤) ∧
      ∃ α : ℝ, ¬ ∃ K : Set ℝ, IsCompact K ∧
        {x : ℝ | (I x : EReal) ≤ (α : EReal)} = (lowerClosure K : Set ℝ) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp x / (1 + Real.exp x)
  let I : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hf_pos : ∀ x : ℝ, 0 < f x := fun x ↦ div_pos (Real.exp_pos x) (by positivity)
  have hf_lt_one : ∀ x : ℝ, f x < 1 := fun x ↦ by
    dsimp only [f]
    rw [div_lt_one (by positivity)]
    linarith
  have hf_strictMono : StrictMono f := fun x y hxy ↦ by
    dsimp only [f]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    calc Real.exp x * (1 + Real.exp y)
        = Real.exp x + Real.exp x * Real.exp y := by ring
      _ < Real.exp y + Real.exp y * Real.exp x := by
          linarith [Real.exp_strictMono hxy, mul_comm (Real.exp x) (Real.exp y)]
      _ = Real.exp y * (1 + Real.exp x) := by ring
  have hI_strictMono : StrictMono I := fun x y hxy ↦
    (ENNReal.ofReal_lt_ofReal_iff (hf_pos y)).mpr (hf_strictMono hxy)
  have hf_cont : Continuous f :=
    Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
      fun _ ↦ ne_of_gt (by positivity)
  have hI_cont : Continuous I := ENNReal.continuous_ofReal.comp hf_cont
  refine ⟨I, hI_strictMono, hI_cont, fun _ ↦ ENNReal.ofReal_ne_top, 1, ?_⟩
  rintro ⟨K, hK_comp, hK_eq⟩
  have h_univ : {x : ℝ | (I x : EReal) ≤ ((1 : ℝ) : EReal)} = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    change (I x : EReal) ≤ ((1 : ℝ) : EReal)
    have hI_le : I x ≤ 1 := ENNReal.ofReal_le_one.mpr (hf_lt_one x).le
    have hI_le' : (I x : EReal) ≤ ((1 : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr hI_le
    rw [EReal.coe_one]
    exact hI_le'.trans_eq EReal.coe_ennreal_one
  rw [h_univ] at hK_eq
  obtain ⟨M, hM⟩ := hK_comp.bddAbove
  have hmem : M + 1 ∈ (lowerClosure K : Set ℝ) := by
    rw [← hK_eq]
    exact Set.mem_univ (M + 1)
  rcases mem_lowerClosure.mp hmem with ⟨k, hkK, hMk⟩
  have hkM : k ≤ M := hM hkK
  linarith

/-- **Case-1 disproof of the literal Remark 5.8 endpoint formula (`main.tex:853`)**:
even when $I : \mathbb{R} \to [0, \infty)$ is increasing, continuous, finite, and coercive
($\forall \alpha \in \mathbb{R}, \exists b \in \mathbb{R},\, \alpha < I(b)$), the literal
sublevel formula $\{I \le \alpha\} = (-\infty, I(\alpha)]$ fails: for $I(x) = \max(0, x - 1)$
and $\alpha = 0$, we have $\{I \le 0\} = (-\infty, 1]$ whereas $(-\infty, I(0)] = (-\infty, 0]$
(see `README.md` `## Formalization Notes`). -/
theorem disproof_literal_remark5_8_formula_coercive :
    ∃ (I : ℝ → ℝ≥0∞), Monotone I ∧ Continuous I ∧ (∀ x, I x ≠ ⊤) ∧
      (∀ α : ℝ, ∃ b : ℝ, (α : EReal) < (I b : EReal)) ∧
      ∃ α : ℝ, {x : ℝ | (I x : EReal) ≤ (α : EReal)} ≠ Set.Iic (I α).toReal := by
  let f : ℝ → ℝ := fun x ↦ max 0 (x - 1)
  let I : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hf_mono : Monotone f := fun _ _ hxy ↦ max_le_max le_rfl (sub_le_sub_right hxy 1)
  have hI_mono : Monotone I := fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal (hf_mono hxy)
  have hf_cont : Continuous f := continuous_const.max (continuous_id.sub continuous_const)
  have hI_cont : Continuous I := ENNReal.continuous_ofReal.comp hf_cont
  have h_coercive : ∀ α : ℝ, ∃ b : ℝ, (α : EReal) < (I b : EReal) := by
    intro α
    let b : ℝ := max 0 α + 2
    have hfb_ge : max 0 α + 1 ≤ f b := by
      dsimp only [f, b]
      have heq : max 0 α + 2 - 1 = max 0 α + 1 := by ring
      rw [heq]
      exact le_max_right 0 (max 0 α + 1)
    have hfb_nn : 0 ≤ f b := le_max_left 0 _
    have hlt : α < f b := by linarith [le_max_right 0 α]
    refine ⟨b, ?_⟩
    have hnt : ENNReal.ofReal (f b) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hcoe : (I b : EReal) = (f b : EReal) := by
      dsimp only [I]
      rw [← EReal.coe_ennreal_toReal hnt, ENNReal.toReal_ofReal hfb_nn]
    rw [hcoe, EReal.coe_lt_coe_iff]
    exact hlt
  refine ⟨I, hI_mono, hI_cont, fun _ ↦ ENNReal.ofReal_ne_top, h_coercive, 0, ?_⟩
  intro hEq
  have hmax0 : f 0 = 0 := by dsimp only [f]; norm_num
  have hI0 : (I 0).toReal = 0 := by
    dsimp only [I]
    rw [hmax0, ENNReal.ofReal_zero, ENNReal.toReal_zero]
  have hmax1 : f 1 = 0 := by dsimp only [f]; norm_num
  have h1_mem : (1 : ℝ) ∈ {x : ℝ | (I x : EReal) ≤ ((0 : ℝ) : EReal)} := by
    change (I 1 : EReal) ≤ ((0 : ℝ) : EReal)
    refine le_of_eq ?_
    dsimp only [I]
    rw [hmax1, ENNReal.ofReal_zero, EReal.coe_ennreal_zero, EReal.coe_zero]
  rw [hEq, hI0, Set.mem_Iic] at h1_mem
  norm_num at h1_mem

end Remark5_8Disproof

end Papers.arxiv_2103_15102

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import CslibFrontier.Probability.BennettStep
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Moments.Basic

/-!
# Concentration Inequalities and Finite Product Score Tail Bounds

This module formalizes Section 2 (Preliminaries) and the finite-product score concentration bounds
of Bohdan Kivva, *"Improved upper bounds for the rigidity of Kronecker products"*
(`arXiv:2103.05631`), under standard Lean axioms, building on the one-step Bennett and Bernstein
moment-generating function estimates in `CslibFrontier.Probability.BennettStep`.

## Main definitions

* `TupleIndex`, `tupleScore`, `tupleMeanScore`, `highScoreSet`, `lowScoreSet`: index tuples on
  $\prod_{i \in [k]} [d_i]$, weighted last-coordinate scores, expected scores, and high/low-score
  deviation sets.

## Main results

* `bernstein_measureReal_sum_ge_le`, `bernstein_measureReal_sum_ge_le_variance`: **Theorem 2.1**
  (Bernstein's inequality, `\label{thm:Bernstein}`).
* `bernoulli_inv_measureReal_sum_ge_le`, `bernoulli_inv_measureReal_sum_le_le`: **Corollary 2.2**
  (upper and lower tails for sums of independent `{0, 1}` variables of mean $1 / d$,
  `0 ≤ δ < 1 / d`, `\label{cor:Bernstein-bernoulli}`).
* `sum_choose_le_exp_div_pow`: **Lemma 2.3** (binomial prefix sum bound
  $\sum_{i=0}^k \binom{n}{i} \le (e n / k)^k$ for $k \le n$, `\label{lem:binom-tail}`).
* `card_highScoreSet_le`, `card_lowScoreSet_le`, `card_highScoreSet_mul_mean_le`,
  `card_lowScoreSet_mul_mean_le`, `card_highScoreSet_uniform_le`, `card_lowScoreSet_uniform_le`:
  Bernstein counting bounds on finite product spaces.
-/

public section

namespace Papers.arxiv_2103_05631

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

/-! ### 1. Bernstein's inequality and Bernoulli sum tails (Theorem 2.1 and Corollary 2.2) -/

section Bernstein

/-- **Theorem 2.1 (Bernstein's inequality, `\label{thm:Bernstein}`)**: for mutually independent
$L^2(\mu)$ random variables $(X_i)_{i \in s}$ on a probability space satisfying
$|X_i - \mathbb{E}[X_i]| \le L$ almost everywhere ($L \ge 0$) and $\delta > 0$,
$$\mathbb{P}\!\left(\sum_{i \in s} X_i \ge \sum_{i \in s} \mathbb{E}[X_i] + \delta\right) \le
\exp\!\left(-\frac{\delta^2 / 2}{\sum_{i \in s} \mathbb{E}[(X_i - \mathbb{E}[X_i])^2] +
  L \delta / 3}\right).$$ -/
theorem bernstein_measureReal_sum_ge_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {L δ : ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω - μ[X i]| ≤ L) :
    μ.real {ω | ∑ i ∈ s, μ[X i] + δ ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(δ ^ 2 / 2) / ((∑ i ∈ s, ∫ ω, (X i ω - μ[X i]) ^ 2 ∂μ) + L * δ / 3)) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - μ[X i]
  have hY_indep : iIndepFun Y μ := by
    simpa [Y, Function.comp_def] using
      h_indep.comp (fun i x ↦ x - μ[X i]) fun _ ↦ measurable_id.sub measurable_const
  have hY_mem : ∀ i ∈ s, MemLp (Y i) 2 μ := fun i hi ↦ (hX i hi).sub (memLp_const _)
  have hY_int : ∀ i ∈ s, Integrable (Y i) μ := fun i hi ↦ (hY_mem i hi).integrable one_le_two
  have hY_int2 : ∀ i ∈ s, Integrable (fun ω ↦ Y i ω ^ 2) μ := fun i hi ↦
    (hY_mem i hi).integrable_sq
  have hY_mean : ∀ i ∈ s, μ[Y i] = 0 := fun i hi ↦ by
    dsimp only [Y]
    rw [integral_sub ((hX i hi).integrable one_le_two) (integrable_const _)]
    simp
  have hset : {ω | ∑ i ∈ s, μ[X i] + δ ≤ ∑ i ∈ s, X i ω} = {ω | δ ≤ ∑ i ∈ s, Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred, Y, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  let σ2 : ι → ℝ := fun i ↦ ∫ ω, Y i ω ^ 2 ∂μ
  set v : ℝ := ∑ i ∈ s, σ2 i
  have hσ2_nn : ∀ i ∈ s, 0 ≤ σ2 i := fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg hσ2_nn
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have hY_ae0 : ∀ i ∈ s, Y i =ᵐ[μ] 0 := by
      intro i hi
      have h0 : σ2 i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hσ2_nn).mp hv0.symm i hi
      have hsq0 : (fun ω ↦ Y i ω ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hY_int2 i hi)).mp h0
      filter_upwards [hsq0] with ω hω using sq_eq_zero_iff.mp hω
    have hsum_ae0 : ∀ᵐ ω ∂μ, ∑ i ∈ s, Y i ω = 0 := by
      have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, Y i ω = 0 :=
        (ae_ball_iff s.countable_toSet).mpr hY_ae0
      filter_upwards [hall] with ω hω using Finset.sum_eq_zero hω
    have hmeas0 : μ {ω | δ ≤ ∑ i ∈ s, Y i ω} = 0 := by
      refine measure_mono_null (s := {ω | δ ≤ ∑ i ∈ s, Y i ω}) (t := {ω | ∑ i ∈ s, Y i ω ≠ 0})
        (fun ω hω h0 ↦ hδ.not_ge (h0 ▸ hω)) ?_
      exact ae_iff.mp hsum_ae0
    rw [hset, measureReal_def, hmeas0, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · rcases hL.eq_or_lt with rfl | hL_pos
    · exfalso
      have hv_zero : v = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ integral_eq_zero_of_ae ?_
        filter_upwards [hbound i hi] with ω hω
        simp [Y, abs_nonpos_iff.mp hω]
      linarith
    · have hY_le : ∀ i ∈ s, ∀ᵐ ω ∂μ, Y i ω ≤ L := fun i hi ↦ by
        filter_upwards [hbound i hi] with ω hω using (le_abs_self _).trans hω
      have hsum_le : ∀ᵐ ω ∂μ, (∑ i ∈ s, Y i ω) ≤ (s.card : ℝ) * L := by
        have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, Y i ω ≤ L :=
          (ae_ball_iff s.countable_toSet).mpr hY_le
        filter_upwards [hall] with ω hω
        calc ∑ i ∈ s, Y i ω ≤ ∑ _i ∈ s, L := Finset.sum_le_sum hω
          _ = (s.card : ℝ) * L := by simp
      have hsum_aem : AEMeasurable (fun ω ↦ ∑ i ∈ s, Y i ω) μ :=
        Finset.aemeasurable_fun_sum s fun i hi ↦ (hY_int i hi).aemeasurable
      have hmgf_sum : ∀ t : ℝ, 0 ≤ t →
          mgf (fun ω ↦ ∑ i ∈ s, Y i ω) μ t ≤
            Real.exp ((v / L ^ 2) * (Real.exp (t * L) - 1 - t * L)) := by
        intro t ht
        have hind : mgf (fun ω ↦ ∑ i ∈ s, Y i ω) μ t = ∏ i ∈ s, mgf (Y i) μ t := by
          have hs_ind : iIndepFun (fun i : s ↦ Y i.1) μ :=
            hY_indep.precomp Subtype.val_injective
          have hsub := hs_ind.mgf_sum₀ (t := t) (fun i ↦ (hY_int i.1 i.2).aemeasurable) Finset.univ
          have hfn : (∑ i : s, Y i.1) = fun ω ↦ ∑ i ∈ s, Y i ω := by
            ext ω; simp [Finset.sum_attach s (fun i ↦ Y i ω)]
          rw [← hfn, hsub, ← Finset.prod_attach s (fun i ↦ mgf (Y i) μ t)]
          rw [Finset.univ_eq_attach]
        rw [hind]
        calc ∏ i ∈ s, mgf (Y i) μ t
            ≤ ∏ i ∈ s, Real.exp ((σ2 i / L ^ 2) * (Real.exp (t * L) - 1 - t * L)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦
                mgf_le_exp_bennett_of_le (hY_int i hi) (hY_int2 i hi) (hY_mean i hi).le
                  hL_pos (hY_le i hi) le_rfl ht
          _ = Real.exp (∑ i ∈ s, (σ2 i / L ^ 2) * (Real.exp (t * L) - 1 - t * L)) :=
              (Real.exp_sum s _).symm
          _ = Real.exp ((v / L ^ 2) * (Real.exp (t * L) - 1 - t * L)) := by
              congr 1
              dsimp only [v]
              rw [Finset.sum_div, Finset.sum_mul]
      have hbennett :=
        measure_ge_le_bennett_of_mgf_le hsum_aem hsum_le hL_pos hv_pos hδ.le hmgf_sum
      have hbern := Cslib.Probability.exp_neg_klFun_le_exp_bernstein hL_pos hv_pos hδ.le
      rw [hset]
      refine hbennett.trans (hbern.trans_eq ?_)
      congr 1
      rw [neg_div, neg_div, div_div, mul_comm 2 _]

/-- **Theorem 2.1 (Bernstein's inequality in `ProbabilityTheory.variance` form)**: equivalent
statement of `bernstein_measureReal_sum_ge_le` written directly in terms of `Var[X i; μ]`. -/
theorem bernstein_measureReal_sum_ge_le_variance
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {L δ : ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hbound : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω - μ[X i]| ≤ L) :
    μ.real {ω | ∑ i ∈ s, μ[X i] + δ ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(δ ^ 2 / 2) / ((∑ i ∈ s, variance (X i) μ) + L * δ / 3)) := by
  have hvar : ∑ i ∈ s, variance (X i) μ = ∑ i ∈ s, ∫ ω, (X i ω - μ[X i]) ^ 2 ∂μ :=
    Finset.sum_congr rfl fun i hi ↦ variance_eq_integral (hX i hi).aemeasurable
  rw [hvar]
  exact bernstein_measureReal_sum_ge_le h_indep hL hδ hX hbound

private lemma bernoulli_inv_moments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {d : ℝ} (hd : 1 < d) (hf_meas : Measurable f)
    (hf_val : ∀ᵐ ω ∂μ, f ω = 0 ∨ f ω = 1) (hf_prob : μ.real {ω | f ω = 1} = 1 / d) :
    MemLp f 2 μ ∧ μ[f] = 1 / d ∧ ∫ ω, (f ω - 1 / d) ^ 2 ∂μ = (d - 1) / d ^ 2 ∧
      ∀ᵐ ω ∂μ, |f ω - 1 / d| ≤ 1 := by
  have hd_pos : 0 < d := by linarith
  have h1d_nonneg : 0 ≤ 1 / d := by positivity
  have h1d_le_one : 1 / d ≤ 1 := by rw [div_le_one hd_pos]; linarith
  have hf_bound : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ 1 := by
    filter_upwards [hf_val] with ω hω
    rcases hω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hf_mem : MemLp f 2 μ := MemLp.of_bound hf_meas.aestronglyMeasurable 1 hf_bound
  have hf_ae_ind : f =ᵐ[μ] (f ⁻¹' {1}).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hf_val] with ω hω
    rcases hω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hf_mean : μ[f] = 1 / d := by
    rw [integral_congr_ae hf_ae_ind,
      integral_indicator_const (1 : ℝ) (hf_meas (measurableSet_singleton 1)), smul_eq_mul,
      mul_one]
    exact hf_prob
  have hf_sq_ae : (fun ω ↦ (f ω - 1 / d) ^ 2) =ᵐ[μ] fun ω ↦ (1 - 2 / d) * f ω + 1 / d ^ 2 := by
    filter_upwards [hf_val] with ω hω
    rcases hω with h0 | h1
    · simp only [h0]; ring
    · simp only [h1]; ring
  have hf_int : Integrable f μ := hf_mem.integrable one_le_two
  have hf_var : ∫ ω, (f ω - 1 / d) ^ 2 ∂μ = (d - 1) / d ^ 2 := by
    rw [integral_congr_ae hf_sq_ae,
      integral_add (hf_int.const_mul _) (integrable_const _),
      integral_const_mul, hf_mean, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    field_simp [hd_pos.ne']
    ring
  have hf_abs : ∀ᵐ ω ∂μ, |f ω - 1 / d| ≤ 1 := by
    filter_upwards [hf_val] with ω hω
    rcases hω with h0 | h1
    · rw [h0, zero_sub, abs_neg, abs_of_nonneg h1d_nonneg]; exact h1d_le_one
    · rw [h1, abs_of_nonneg (sub_nonneg.mpr h1d_le_one)]; linarith
  exact ⟨hf_mem, hf_mean, hf_var, hf_abs⟩

private lemma bernoulli_inv_exp_le {d δ : ℝ} (hd : 1 < d) (hδ0 : 0 < δ) (hδd : δ < 1 / d)
    (n : ℕ) :
    Real.exp (-((δ * n) ^ 2 / 2) / ((n : ℝ) * ((d - 1) / d ^ 2) + 1 * (δ * n) / 3)) ≤
      Real.exp (-(δ ^ 2 * d * n) / 3) := by
  have hd_pos : 0 < d := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    refine Real.exp_le_exp.mpr ?_
    have hden1 : 0 < (n : ℝ) * ((d - 1) / d ^ 2) + 1 * (δ * n) / 3 := by
      have : 0 ≤ d - 1 := by linarith
      positivity
    rw [div_le_div_iff₀ hden1 (by norm_num : (0 : ℝ) < 3)]
    have hdδ : d * δ ≤ 1 := (le_div_iff₀' hd_pos).mp hδd.le
    have hden_le : 2 * d * ((n : ℝ) * ((d - 1) / d ^ 2) + 1 * (δ * n) / 3) ≤ 3 * (n : ℝ) := by
      have hid : d * ((n : ℝ) * ((d - 1) / d ^ 2) + 1 * (δ * n) / 3) =
          (n : ℝ) * ((d - 1) / d) + (d * δ) * (n : ℝ) / 3 := by
        field_simp [hd_pos.ne']
      have hfrac : (d - 1) / d ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
      nlinarith
    have hnum_nn : 0 ≤ δ ^ 2 * (n : ℝ) := by positivity
    nlinarith

/-- **Corollary 2.2 (upper tail, `\label{cor:Bernstein-bernoulli}`)**: for $d > 1$,
$0 \le \delta < 1 / d$, and mutually independent `{0, 1}`-valued random variables
$(X_i)_{i \in s}$ with $\mathbb{P}(X_i = 1) = 1 / d$,
$$\mathbb{P}\!\left(\sum_{i \in s} X_i \ge (1 / d + \delta)|s|\right) \le
\exp\!\left(-\frac{\delta^2 d |s|}{3}\right).$$ -/
theorem bernoulli_inv_measureReal_sum_ge_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {d δ : ℝ}
    (hd : 1 < d) (hδ0 : 0 ≤ δ) (hδd : δ < 1 / d)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_val : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (hX_prob : ∀ i ∈ s, μ.real {ω | X i ω = 1} = 1 / d) :
    μ.real {ω | (1 / d + δ) * s.card ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(δ ^ 2 * d * s.card) / 3) := by
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [Measure.real]
    · have hcard_pos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
      have hmom : ∀ i ∈ s, MemLp (X i) 2 μ ∧ μ[X i] = 1 / d ∧
          ∫ ω, (X i ω - 1 / d) ^ 2 ∂μ = (d - 1) / d ^ 2 ∧ ∀ᵐ ω ∂μ, |X i ω - 1 / d| ≤ 1 :=
        fun i hi ↦ bernoulli_inv_moments hd (hX_meas i hi) (hX_val i hi) (hX_prob i hi)
      have hbern := bernstein_measureReal_sum_ge_le h_indep zero_le_one
        (mul_pos hδ_pos hcard_pos) (fun i hi ↦ (hmom i hi).1)
        (fun i hi ↦ by rw [(hmom i hi).2.1]; exact (hmom i hi).2.2.2)
      have hset : {ω | (1 / d + δ) * s.card ≤ ∑ i ∈ s, X i ω} =
          {ω | ∑ i ∈ s, μ[X i] + δ * s.card ≤ ∑ i ∈ s, X i ω} := by
        ext ω
        simp only [Set.mem_ofPred]
        have hsum_mean : ∑ i ∈ s, μ[X i] = (s.card : ℝ) * (1 / d) := by
          rw [Finset.sum_congr rfl fun i hi ↦ (hmom i hi).2.1, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_mean]
        constructor <;> intro h <;> linarith
      have hvar_sum : ∑ i ∈ s, ∫ ω, (X i ω - μ[X i]) ^ 2 ∂μ =
          (s.card : ℝ) * ((d - 1) / d ^ 2) := by
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [(hmom i hi).2.1, (hmom i hi).2.2.1],
          Finset.sum_const, nsmul_eq_mul]
      rw [hset]
      exact hbern.trans (by rw [hvar_sum]; exact bernoulli_inv_exp_le hd hδ_pos hδd s.card)

/-- **Corollary 2.2 (lower tail, `\label{cor:Bernstein-bernoulli}`)**: for $d > 1$,
$0 \le \delta < 1 / d$, and mutually independent `{0, 1}`-valued random variables
$(X_i)_{i \in s}$ with $\mathbb{P}(X_i = 1) = 1 / d$,
$$\mathbb{P}\!\left(\sum_{i \in s} X_i \le (1 / d - \delta)|s|\right) \le
\exp\!\left(-\frac{\delta^2 d |s|}{3}\right).$$ -/
theorem bernoulli_inv_measureReal_sum_le_le
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {d δ : ℝ}
    (hd : 1 < d) (hδ0 : 0 ≤ δ) (hδd : δ < 1 / d)
    (hX_meas : ∀ i ∈ s, Measurable (X i))
    (hX_val : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (hX_prob : ∀ i ∈ s, μ.real {ω | X i ω = 1} = 1 / d) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (1 / d - δ) * s.card} ≤
      Real.exp (-(δ ^ 2 * d * s.card) / 3) := by
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [Measure.real]
    · have hcard_pos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
      let Y : ι → Ω → ℝ := fun i ω ↦ -X i ω
      have hY_indep : iIndepFun Y μ := h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
      have hmom : ∀ i ∈ s, MemLp (X i) 2 μ ∧ μ[X i] = 1 / d ∧
          ∫ ω, (X i ω - 1 / d) ^ 2 ∂μ = (d - 1) / d ^ 2 ∧ ∀ᵐ ω ∂μ, |X i ω - 1 / d| ≤ 1 :=
        fun i hi ↦ bernoulli_inv_moments hd (hX_meas i hi) (hX_val i hi) (hX_prob i hi)
      have hY_mean : ∀ i ∈ s, μ[Y i] = -(1 / d) := fun i hi ↦ by
        dsimp only [Y]; rw [integral_neg, (hmom i hi).2.1]
      have hbern := bernstein_measureReal_sum_ge_le hY_indep zero_le_one
        (mul_pos hδ_pos hcard_pos) (fun i hi ↦ (hmom i hi).1.neg)
        (fun i hi ↦ by
          rw [hY_mean i hi]
          filter_upwards [(hmom i hi).2.2.2] with ω hω
          have habs : |-X i ω - -(1 / d)| = |X i ω - 1 / d| := by
            rw [← abs_neg]; congr 1; ring
          rwa [habs])
      have hset : {ω | ∑ i ∈ s, X i ω ≤ (1 / d - δ) * s.card} =
          {ω | ∑ i ∈ s, μ[Y i] + δ * s.card ≤ ∑ i ∈ s, Y i ω} := by
        ext ω
        simp only [Set.mem_ofPred, Y, Finset.sum_neg_distrib]
        have hsum_mean : ∑ i ∈ s, μ[Y i] = (s.card : ℝ) * -(1 / d) := by
          rw [Finset.sum_congr rfl hY_mean, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_mean]
        constructor <;> intro h <;> linarith
      have hvar_sum : ∑ i ∈ s, ∫ ω, (Y i ω - μ[Y i]) ^ 2 ∂μ =
          (s.card : ℝ) * ((d - 1) / d ^ 2) := by
        have hterm : ∀ i ∈ s, ∫ ω, (Y i ω - μ[Y i]) ^ 2 ∂μ = (d - 1) / d ^ 2 := fun i hi ↦ by
          rw [hY_mean i hi]
          have hsq : (fun ω ↦ (Y i ω - -(1 / d)) ^ 2) = fun ω ↦ (X i ω - 1 / d) ^ 2 := by
            ext ω; dsimp only [Y]; ring
          rw [hsq]; exact (hmom i hi).2.2.1
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      rw [hset]
      exact hbern.trans (by rw [hvar_sum]; exact bernoulli_inv_exp_le hd hδ_pos hδd s.card)

end Bernstein

/-! ### 2. Binomial prefix sum bound (Lemma 2.3) -/

section BinomialTail

private lemma pow_le_pow_of_le_one_nat {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ {i k : ℕ}, i ≤ k → p ^ k ≤ p ^ i
  | _, 0, hik => by simp [Nat.le_zero.mp hik]
  | i, k + 1, hik => by
    rcases Nat.eq_or_lt_of_le hik with rfl | hlt
    · exact le_rfl
    · calc p ^ (k + 1) = p ^ k * p := pow_succ p k
        _ ≤ p ^ k * 1 := mul_le_mul_of_nonneg_left hp1 (pow_nonneg hp0 k)
        _ = p ^ k := mul_one _
        _ ≤ p ^ i := pow_le_pow_of_le_one_nat hp0 hp1 (Nat.lt_succ_iff.mp hlt)

/-- **Lemma 2.3 (Binomial prefix sum bound, `\label{lem:binom-tail}`)**: for all `k ≤ n`,
$$\sum_{i=0}^k \binom{n}{i} \le \left(\frac{e n}{k}\right)^k.$$ -/
theorem sum_choose_le_exp_div_pow {k n : ℕ} (hk : k ≤ n) :
    (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) ≤
      (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hn_pos : 0 < n := lt_of_lt_of_le hk_pos hk
    have hk_r : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hn_r : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    set p : ℝ := (k : ℝ) / (n : ℝ)
    have hp_pos : 0 < p := div_pos hk_r hn_r
    have hp_le_one : p ≤ 1 := (div_le_one hn_r).mpr (Nat.cast_le.mpr hk)
    have hstep1 : (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) * p ^ k ≤
        ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * p ^ i := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one_nat hp_pos.le hp_le_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (Nat.cast_nonneg _)
    have hstep2 : ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * p ^ i ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * p ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
        fun _ _ _ ↦ by positivity
    have hstep3 : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * p ^ i = (p + 1) ^ n := by
      have hbin := (add_pow p 1 n).symm
      simp only [one_pow, mul_one] at hbin
      simpa [mul_comm] using hbin
    have hstep4 : (p + 1) ^ n ≤ (Real.exp 1) ^ k := by
      calc (p + 1) ^ n ≤ (Real.exp p) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp p]) n
        _ = Real.exp ((n : ℝ) * p) := (Real.exp_nat_mul p n).symm
        _ = Real.exp ((k : ℕ) * (1 : ℝ)) := by congr 1; dsimp only [p]; field_simp [hn_r.ne']
        _ = (Real.exp 1) ^ k := Real.exp_nat_mul 1 k
    have hcomb : (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) * p ^ k ≤ (Real.exp 1) ^ k :=
      hstep1.trans (hstep2.trans (hstep3 ▸ hstep4))
    calc ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)
        ≤ (Real.exp 1) ^ k / p ^ k := (le_div_iff₀ (pow_pos hp_pos k)).mpr hcomb
      _ = (Real.exp 1 / p) ^ k := (div_pow _ _ k).symm
      _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
          congr 1; dsimp only [p]; rw [div_div_eq_mul_div]

end BinomialTail

/-! ### 3. Finite product score concentration bounds -/

section ProductScore

/-- Index tuples in the finite product `∏ i : Fin k, Fin (d i)`. -/
abbrev TupleIndex {k : ℕ} (d : Fin k → ℕ) := ∀ i : Fin k, Fin (d i)

/-- Weighted last-coordinate score `s(x) = ∑ i, w(d_i) · 1[x_i = d_i - 1]` of `x : TupleIndex d`. -/
def tupleScore {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (x : TupleIndex d) : ℝ :=
  ∑ i : Fin k, if (x i).val = d i - 1 then w (d i) else 0

/-- Sum expansion of `tupleScore d w x`. -/
theorem tupleScore_eq_sum {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (x : TupleIndex d) :
    tupleScore d w x = ∑ i : Fin k, if (x i).val = d i - 1 then w (d i) else 0 := by
  unfold tupleScore; rfl

/-- Expected score `∑ i, w(d_i) / d_i` under the uniform distribution on `TupleIndex d`. -/
noncomputable def tupleMeanScore {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i : Fin k, w (d i) / (d i : ℝ)

/-- Sum expansion of `tupleMeanScore d w`. -/
theorem tupleMeanScore_eq_sum {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) :
    tupleMeanScore d w = ∑ i : Fin k, w (d i) / (d i : ℝ) := by
  unfold tupleMeanScore; rfl

/-- Set of high-score tuples `{x | tupleMeanScore d w + δ ≤ tupleScore d w x}`. -/
noncomputable def highScoreSet {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (δ : ℝ) :
    Finset (TupleIndex d) :=
  Finset.univ.filter fun x : TupleIndex d ↦ tupleMeanScore d w + δ ≤ tupleScore d w x

/-- Membership in `highScoreSet`. -/
@[simp, grind =]
theorem mem_highScoreSet_iff {k : ℕ} {d : Fin k → ℕ} {w : ℕ → ℝ} {δ : ℝ} {x : TupleIndex d} :
    x ∈ highScoreSet d w δ ↔ tupleMeanScore d w + δ ≤ tupleScore d w x := by
  simp [highScoreSet]

/-- Set of low-score tuples `{x | tupleScore d w x ≤ tupleMeanScore d w - δ}`. -/
noncomputable def lowScoreSet {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ) (δ : ℝ) :
    Finset (TupleIndex d) :=
  Finset.univ.filter fun x : TupleIndex d ↦ tupleScore d w x ≤ tupleMeanScore d w - δ

/-- Membership in `lowScoreSet`. -/
@[simp, grind =]
theorem mem_lowScoreSet_iff {k : ℕ} {d : Fin k → ℕ} {w : ℕ → ℝ} {δ : ℝ} {x : TupleIndex d} :
    x ∈ lowScoreSet d w δ ↔ tupleScore d w x ≤ tupleMeanScore d w - δ := by
  simp [lowScoreSet]

private lemma sum_fin_indicator_eq {m : ℕ} (hm : 2 ≤ m) (c : ℝ) :
    (∑ a : Fin m, if a.val = m - 1 then c else 0) = c := by
  let a₀ : Fin m := ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  rw [Finset.sum_eq_single a₀]
  · simp [a₀]
  · intro a _ ha
    have hval : a.val ≠ m - 1 := fun h ↦ ha (Fin.ext h)
    simp [hval]
  · intro h; exact absurd (Finset.mem_univ a₀) h

private lemma sum_fin_centered_indicator_sq {m : ℕ} (hm : 2 ≤ m) (c : ℝ) :
    (∑ a : Fin m, ((if a.val = m - 1 then c else 0) - c / (m : ℝ)) ^ 2) =
      (m : ℝ) * (c ^ 2 * ((m : ℝ) - 1) / (m : ℝ) ^ 2) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : ∀ a : Fin m, ((if a.val = m - 1 then c else 0) - c / (m : ℝ)) ^ 2 =
      (if a.val = m - 1 then c ^ 2 else 0) -
        (2 * c / (m : ℝ)) * (if a.val = m - 1 then c else 0) + (c / (m : ℝ)) ^ 2 := fun _ ↦ by
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_fin_indicator_eq hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_pos.ne']
  ring

private lemma card_filter_signed_score_le {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ)
    (hd : ∀ i : Fin k, 2 ≤ d i) (hw0 : ∀ i : Fin k, 0 ≤ w (d i))
    {W δ sgn : ℝ} (hW : 0 < W) (hwW : ∀ i : Fin k, w (d i) ≤ W)
    (hδ : 0 < δ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ((Finset.univ.filter (fun x : TupleIndex d ↦
        δ ≤ sgn * (tupleScore d w x - tupleMeanScore d w))).card : ℝ) ≤
      (∏ i : Fin k, (d i : ℝ)) *
        Real.exp (-(δ ^ 2 / 2) /
          ((∑ i : Fin k, w (d i) ^ 2 * ((d i : ℝ) - 1) / (d i : ℝ) ^ 2) + W * δ / 3)) := by
  let Y : ∀ i : Fin k, Fin (d i) → ℝ := fun i a ↦
    sgn * ((if a.val = d i - 1 then w (d i) else 0) - w (d i) / (d i : ℝ))
  let σ2 : Fin k → ℝ := fun i ↦ w (d i) ^ 2 * ((d i : ℝ) - 1) / (d i : ℝ) ^ 2
  set v : ℝ := ∑ i : Fin k, σ2 i
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hY_sum : ∀ i : Fin k, ∑ a : Fin (d i), Y i a = 0 := fun i ↦ by
    have hdi : 0 < (d i : ℝ) := Nat.cast_pos.mpr (by have := hd i; omega)
    dsimp only [Y]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_fin_indicator_eq (hd i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hdi.ne', sub_self, mul_zero]
  have hY_sq_sum : ∀ i : Fin k, ∑ a : Fin (d i), (Y i a) ^ 2 = (d i : ℝ) * σ2 i := fun i ↦ by
    dsimp only [Y, σ2]
    have hsq : ∀ a : Fin (d i),
        (sgn * ((if a.val = d i - 1 then w (d i) else 0) - w (d i) / (d i : ℝ))) ^ 2 =
          ((if a.val = d i - 1 then w (d i) else 0) - w (d i) / (d i : ℝ)) ^ 2 := fun a ↦ by
      calc (sgn * ((if a.val = d i - 1 then w (d i) else 0) - w (d i) / (d i : ℝ))) ^ 2
          = sgn ^ 2 * ((if a.val = d i - 1 then w (d i) else 0) - w (d i) / (d i : ℝ)) ^ 2 := by
            ring
        _ = ((if a.val = d i - 1 then w (d i) else 0) - w (d i) / (d i : ℝ)) ^ 2 := by
            rw [hsgn_sq, one_mul]
    simp_rw [hsq]
    exact sum_fin_centered_indicator_sq (hd i) (w (d i))
  have hY_le_W : ∀ i : Fin k, ∀ a : Fin (d i), Y i a ≤ W := fun i a ↦ by
    have hdi : 2 ≤ (d i : ℝ) := by exact_mod_cast hd i
    have hwi0 : 0 ≤ w (d i) := hw0 i
    have hwiW : w (d i) ≤ W := hwW i
    have hdiv_nonneg : 0 ≤ w (d i) / (d i : ℝ) := by positivity
    have hdiv_le : w (d i) / (d i : ℝ) ≤ w (d i) := div_le_self hwi0 (by linarith)
    have habs_sgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    dsimp only [Y]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, habs_sgn, one_mul, abs_le]
    split_ifs <;> constructor <;> linarith
  have hY_total : ∀ x : TupleIndex d,
      ∑ i : Fin k, Y i (x i) = sgn * (tupleScore d w x - tupleMeanScore d w) := fun x ↦ by
    dsimp only [Y, tupleScore, tupleMeanScore]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hσ2_nn : ∀ i : Fin k, 0 ≤ σ2 i := fun i ↦ by
    have hdi : 2 ≤ (d i : ℝ) := by exact_mod_cast hd i
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ hσ2_nn i
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have hfilter_empty : Finset.univ.filter (fun x : TupleIndex d ↦
        δ ≤ sgn * (tupleScore d w x - tupleMeanScore d w)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rw [← hY_total x]
      have hall0 : ∀ i : Fin k, Y i (x i) = 0 := fun i ↦ by
        have hσ0 : σ2 i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hσ2_nn j).mp hv0.symm i (Finset.mem_univ i)
        have hdi : 2 ≤ (d i : ℝ) := by exact_mod_cast hd i
        dsimp only [σ2] at hσ0
        have hnum : w (d i) ^ 2 * ((d i : ℝ) - 1) = 0 :=
          (div_eq_zero_iff.mp hσ0).resolve_right (pow_ne_zero 2 (by linarith))
        have hw_zero : w (d i) = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum).resolve_right (by linarith))
        simp [Y, hw_zero]
      simp [hall0, not_le.mpr hδ]
    rw [hfilter_empty]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Real.exp_nonneg _)
  · obtain ⟨ht, hlap⟩ := Cslib.Probability.bennett_laplace_exponent_eq hW hv_pos hδ.le
    set t : ℝ := (1 / W) * Real.log (1 + W * δ / v)
    set φt : ℝ := Real.exp (t * W) - 1 - t * W
    have hcoord_mgf : ∀ i : Fin k, ∑ a : Fin (d i), Real.exp (t * Y i a) ≤
        (d i : ℝ) * Real.exp ((φt / W ^ 2) * σ2 i) := fun i ↦ by
      have hpt : ∀ a : Fin (d i), Real.exp (t * Y i a) ≤
          1 + t * Y i a + (φt / W ^ 2) * (Y i a) ^ 2 := by
        intro a
        rcases ht.eq_or_lt with ht0 | ht_pos
        · simp [← ht0, φt]
        · have hsc := Real.exp_sub_one_sub_le_mul_sq (mul_pos ht_pos hW)
            (mul_le_mul_of_nonneg_left (hY_le_W i a) ht)
          have hrew : (t * Y i a) ^ 2 / (t * W) ^ 2 * φt = (φt / W ^ 2) * (Y i a) ^ 2 := by
            field_simp [ht_pos.ne', hW.ne']
          linarith
      calc ∑ a : Fin (d i), Real.exp (t * Y i a)
          ≤ ∑ a : Fin (d i), (1 + t * Y i a + (φt / W ^ 2) * (Y i a) ^ 2) :=
            Finset.sum_le_sum fun a _ ↦ hpt a
        _ = (d i : ℝ) * (1 + (φt / W ^ 2) * σ2 i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hY_sum i, mul_zero,
              add_zero, hY_sq_sum i]
            ring
        _ ≤ (d i : ℝ) * Real.exp ((φt / W ^ 2) * σ2 i) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((φt / W ^ 2) * σ2 i)])
              (Nat.cast_nonneg _)
    have hprod_mgf : ∑ x : TupleIndex d, Real.exp (t * ∑ i : Fin k, Y i (x i)) ≤
        (∏ i : Fin k, (d i : ℝ)) * Real.exp ((v / W ^ 2) * φt) := by
      have hprod_sum : ∏ i : Fin k, ∑ a : Fin (d i), Real.exp (t * Y i a) =
          ∑ x : TupleIndex d, ∏ i : Fin k, Real.exp (t * Y i (x i)) := by
        simpa using (Finset.prod_univ_sum (t := fun i : Fin k ↦ (Finset.univ : Finset (Fin (d i))))
          (f := fun i a ↦ Real.exp (t * Y i a)))
      have hexp_prod : ∀ x : TupleIndex d,
          Real.exp (t * ∑ i : Fin k, Y i (x i)) = ∏ i : Fin k, Real.exp (t * Y i (x i)) :=
        fun x ↦ by rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [hexp_prod]
      rw [← hprod_sum]
      calc ∏ i : Fin k, ∑ a : Fin (d i), Real.exp (t * Y i a)
          ≤ ∏ i : Fin k, ((d i : ℝ) * Real.exp ((φt / W ^ 2) * σ2 i)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
              fun i _ ↦ hcoord_mgf i
        _ = (∏ i : Fin k, (d i : ℝ)) * Real.exp (∑ i : Fin k, (φt / W ^ 2) * σ2 i) := by
            rw [Finset.prod_mul_distrib, Real.exp_sum]
        _ = (∏ i : Fin k, (d i : ℝ)) * Real.exp ((v / W ^ 2) * φt) := by
            congr 2; rw [← Finset.mul_sum]; dsimp only [v]; ring
    set S := Finset.univ.filter fun x : TupleIndex d ↦
      δ ≤ sgn * (tupleScore d w x - tupleMeanScore d w)
    have hmarkov : (S.card : ℝ) * Real.exp (t * δ) ≤
        ∑ x : TupleIndex d, Real.exp (t * ∑ i : Fin k, Y i (x i)) := by
      calc (S.card : ℝ) * Real.exp (t * δ)
          = ∑ _x ∈ S, Real.exp (t * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S, Real.exp (t * ∑ i : Fin k, Y i (x i)) :=
            Finset.sum_le_sum fun x hx ↦ Real.exp_le_exp.mpr
              (by rw [hY_total x]; exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 ht)
        _ ≤ ∑ x : TupleIndex d, Real.exp (t * ∑ i : Fin k, Y i (x i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun _ _ _ ↦ Real.exp_nonneg _
    have hbennett : (S.card : ℝ) ≤
        (∏ i : Fin k, (d i : ℝ)) *
          Real.exp (-(v / W ^ 2) * InformationTheory.klFun (1 + W * δ / v)) := by
      refine ((le_div_iff₀ (Real.exp_pos (t * δ))).mpr (hmarkov.trans hprod_mgf)).trans_eq ?_
      rw [mul_div_assoc, ← Real.exp_sub, hlap]
    refine hbennett.trans (mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
    refine (Cslib.Probability.exp_neg_klFun_le_exp_bernstein hW hv_pos hδ.le).trans_eq ?_
    congr 1
    dsimp only [v, σ2]
    rw [neg_div, neg_div, div_div, mul_comm 2 _]

/-- Weighted upper-tail counting bound on `highScoreSet d w δ`. -/
theorem card_highScoreSet_le {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ)
    (hd : ∀ i : Fin k, 2 ≤ d i) (hw0 : ∀ i : Fin k, 0 ≤ w (d i))
    {W δ : ℝ} (hW : 0 < W) (hwW : ∀ i : Fin k, w (d i) ≤ W) (hδ : 0 < δ) :
    ((highScoreSet d w δ).card : ℝ) ≤
      (∏ i : Fin k, (d i : ℝ)) *
        Real.exp (-(δ ^ 2 / 2) /
          ((∑ i : Fin k, w (d i) ^ 2 * ((d i : ℝ) - 1) / (d i : ℝ) ^ 2) + W * δ / 3)) := by
  have h := card_filter_signed_score_le d w hd hw0 hW hwW hδ (Or.inl rfl)
  have hset : Finset.univ.filter (fun x : TupleIndex d ↦
      δ ≤ (1 : ℝ) * (tupleScore d w x - tupleMeanScore d w)) = highScoreSet d w δ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul, mem_highScoreSet_iff]
    constructor <;> intro hx <;> linarith
  rwa [hset] at h

/-- Weighted lower-tail counting bound on `lowScoreSet d w δ`. -/
theorem card_lowScoreSet_le {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ)
    (hd : ∀ i : Fin k, 2 ≤ d i) (hw0 : ∀ i : Fin k, 0 ≤ w (d i))
    {W δ : ℝ} (hW : 0 < W) (hwW : ∀ i : Fin k, w (d i) ≤ W) (hδ : 0 < δ) :
    ((lowScoreSet d w δ).card : ℝ) ≤
      (∏ i : Fin k, (d i : ℝ)) *
        Real.exp (-(δ ^ 2 / 2) /
          ((∑ i : Fin k, w (d i) ^ 2 * ((d i : ℝ) - 1) / (d i : ℝ) ^ 2) + W * δ / 3)) := by
  have h := card_filter_signed_score_le d w hd hw0 hW hwW hδ (Or.inr rfl)
  have hset : Finset.univ.filter (fun x : TupleIndex d ↦
      δ ≤ (-1 : ℝ) * (tupleScore d w x - tupleMeanScore d w)) = lowScoreSet d w δ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lowScoreSet_iff]
    constructor <;> intro hx <;> linarith
  rwa [hset] at h

private lemma weighted_bernstein_mul_mean_exp_le {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ)
    (hd : ∀ i : Fin k, 2 ≤ d i) (hw0 : ∀ i : Fin k, 0 ≤ w (d i))
    {W δ : ℝ} (hW : 0 < W) (hwW : ∀ i : Fin k, w (d i) ≤ W)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm_pos : 0 < tupleMeanScore d w) :
    Real.exp (-((δ * tupleMeanScore d w) ^ 2 / 2) /
      ((∑ i : Fin k, w (d i) ^ 2 * ((d i : ℝ) - 1) / (d i : ℝ) ^ 2) +
        W * (δ * tupleMeanScore d w) / 3)) ≤
      Real.exp (-(δ ^ 2 * tupleMeanScore d w) / (3 * W)) := by
  set m : ℝ := tupleMeanScore d w
  set v : ℝ := ∑ i : Fin k, w (d i) ^ 2 * ((d i : ℝ) - 1) / (d i : ℝ) ^ 2
  have hv_le : v ≤ W * m := by
    dsimp only [v, m, tupleMeanScore]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdi : 2 ≤ (d i : ℝ) := by exact_mod_cast hd i
    have hdi_pos : 0 < (d i : ℝ) := by linarith
    have hwi0 : 0 ≤ w (d i) := hw0 i
    have hfrac_le : ((d i : ℝ) - 1) / (d i : ℝ) ^ 2 ≤ 1 / (d i : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hdi_pos) hdi_pos]; nlinarith
    calc w (d i) ^ 2 * ((d i : ℝ) - 1) / (d i : ℝ) ^ 2
        = w (d i) * (w (d i) * (((d i : ℝ) - 1) / (d i : ℝ) ^ 2)) := by ring
      _ ≤ W * (w (d i) * (1 / (d i : ℝ))) :=
          mul_le_mul (hwW i) (mul_le_mul_of_nonneg_left hfrac_le hwi0)
            (mul_nonneg hwi0 (div_nonneg (by linarith) (sq_nonneg _))) hW.le
      _ = W * (w (d i) / (d i : ℝ)) := by ring
  refine Real.exp_le_exp.mpr ?_
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ by
    have hdi : 2 ≤ (d i : ℝ) := by exact_mod_cast hd i
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
  have hden1 : 0 < v + W * (δ * m) / 3 := by positivity
  have hden2 : 0 < 3 * W := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hstep : 2 * (v + W * (δ * m) / 3) ≤ 3 * W * m := by nlinarith
  have hnum_nonneg : 0 ≤ δ ^ 2 * m := mul_nonneg (sq_nonneg δ) hm_pos.le
  nlinarith

/-- Relative-deviation upper-tail counting bound on `highScoreSet d w (δ * tupleMeanScore d w)`. -/
theorem card_highScoreSet_mul_mean_le {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ)
    (hd : ∀ i : Fin k, 2 ≤ d i) (hw0 : ∀ i : Fin k, 0 ≤ w (d i))
    {W δ : ℝ} (hW : 0 < W) (hwW : ∀ i : Fin k, w (d i) ≤ W)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm_pos : 0 < tupleMeanScore d w) :
    ((highScoreSet d w (δ * tupleMeanScore d w)).card : ℝ) ≤
      (∏ i : Fin k, (d i : ℝ)) * Real.exp (-(δ ^ 2 * tupleMeanScore d w) / (3 * W)) :=
  (card_highScoreSet_le d w hd hw0 hW hwW (mul_pos hδ0 hm_pos)).trans
    (mul_le_mul_of_nonneg_left (weighted_bernstein_mul_mean_exp_le d w hd hw0 hW hwW hδ0 hδ1 hm_pos)
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))

/-- Relative-deviation lower-tail counting bound on `lowScoreSet d w (δ * tupleMeanScore d w)`. -/
theorem card_lowScoreSet_mul_mean_le {k : ℕ} (d : Fin k → ℕ) (w : ℕ → ℝ)
    (hd : ∀ i : Fin k, 2 ≤ d i) (hw0 : ∀ i : Fin k, 0 ≤ w (d i))
    {W δ : ℝ} (hW : 0 < W) (hwW : ∀ i : Fin k, w (d i) ≤ W)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm_pos : 0 < tupleMeanScore d w) :
    ((lowScoreSet d w (δ * tupleMeanScore d w)).card : ℝ) ≤
      (∏ i : Fin k, (d i : ℝ)) * Real.exp (-(δ ^ 2 * tupleMeanScore d w) / (3 * W)) :=
  (card_lowScoreSet_le d w hd hw0 hW hwW (mul_pos hδ0 hm_pos)).trans
    (mul_le_mul_of_nonneg_left (weighted_bernstein_mul_mean_exp_le d w hd hw0 hW hwW hδ0 hδ1 hm_pos)
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))

private lemma uniform_score_bernstein_bound_eq {k d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδd : δ < 1 / (d : ℝ)) :
    (∏ _i : Fin k, (d : ℝ)) *
      Real.exp (-((δ * k) ^ 2 / 2) /
        ((∑ _i : Fin k, (1 : ℝ) ^ 2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2) + 1 * (δ * k) / 3)) ≤
      Real.exp ((Real.log d - δ ^ 2 * d / 3) * k) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hprod : (∏ _i : Fin k, (d : ℝ)) = Real.exp (Real.log d * k) := by
    calc (∏ _i : Fin k, (d : ℝ)) = (d : ℝ) ^ k := by simp [Finset.prod_const]
      _ = (Real.exp (Real.log d)) ^ k := by rw [Real.exp_log hd_pos]
      _ = Real.exp (Real.log d * k) := by rw [← Real.exp_nat_mul, mul_comm]
  have hsum : (∑ _i : Fin k, (1 : ℝ) ^ 2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2) =
      (k : ℝ) * (((d : ℝ) - 1) / (d : ℝ) ^ 2) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hprod, hsum, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := Real.exp_le_exp.mp (bernoulli_inv_exp_le (by linarith : (1 : ℝ) < d) hδ0 hδd k)
  linarith [show -(δ ^ 2 * (d : ℝ) * (k : ℝ)) / 3 = -(δ ^ 2 * (d : ℝ) / 3) * (k : ℝ) by ring]

/-- Uniform-weight upper-tail counting bound on `[d]^k` (`d ≥ 2`, `0 < δ < 1 / d`). -/
theorem card_highScoreSet_uniform_le {k d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδd : δ < 1 / (d : ℝ)) :
    ((highScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k)).card : ℝ) ≤
      Real.exp ((Real.log d - δ ^ 2 * d / 3) * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [highScoreSet, tupleMeanScore, tupleScore]
  · exact (card_highScoreSet_le (fun _ : Fin k ↦ d) (fun _ ↦ 1)
      (fun _ ↦ hd) (fun _ ↦ zero_le_one) zero_lt_one (fun _ ↦ le_rfl)
      (mul_pos hδ0 (Nat.cast_pos.mpr hk))).trans (uniform_score_bernstein_bound_eq hd hδ0 hδd)

/-- Uniform-weight lower-tail counting bound on `[d]^k` (`d ≥ 2`, `0 < δ < 1 / d`). -/
theorem card_lowScoreSet_uniform_le {k d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδd : δ < 1 / (d : ℝ)) :
    ((lowScoreSet (fun _ : Fin k ↦ d) (fun _ ↦ 1) (δ * k)).card : ℝ) ≤
      Real.exp ((Real.log d - δ ^ 2 * d / 3) * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [lowScoreSet, tupleMeanScore, tupleScore]
  · exact (card_lowScoreSet_le (fun _ : Fin k ↦ d) (fun _ ↦ 1)
      (fun _ ↦ hd) (fun _ ↦ zero_le_one) zero_lt_one (fun _ ↦ le_rfl)
      (mul_pos hδ0 (Nat.cast_pos.mpr hk))).trans (uniform_score_bernstein_bound_eq hd hδ0 hδd)

end ProductScore

end Papers.arxiv_2103_05631

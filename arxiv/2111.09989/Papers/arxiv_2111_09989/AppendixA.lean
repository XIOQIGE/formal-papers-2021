module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09989.LogLikelihood

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Appendix A: Exponential Decay and Summability Lemmas

Formalizes the exponential-moment negative-drift lemma, exponential tail bounds for centered
log-likelihood ratio processes `Λ̃_i^R(n)`, Lemma A.1, and Lemma A.2 of Aristomenis Tsopelakos
and Georgios Fellouris,
*Sequential anomaly detection under sampling constraints* (`arXiv:2111.09989`), under standard
Lean axioms.

## Main declarations

* **Exponential decay & summability helpers**: `summable_of_isExpDecaying`,
  `isExpDecaying_tsum_tail`.
* **Negative-drift exponential moment lemmas**: `exists_integral_exp_mul_lt_one`,
  `integrable_exp_neg_llrFun_anom`, `integrable_exp_llrFun_null`, `exists_mgf_anom_lt_one`,
  `exists_mgf_null_lt_one`.
* **Centered LLR exponential bounds**: `lintegral_exp_neg_mul_centeredLLR_le`,
  `lintegral_exp_mul_centeredLLR_le`, `isExpDecaying_centeredLLR_le_neg`,
  `isExpDecaying_centeredLLR_lt_neg`, `isExpDecaying_centeredLLR_ge_pos`,
  `isExpDecaying_centeredLLR_gt_pos`.
* **Lemma A.1 and unnormalized corollaries**: `lemma_A1_anom_le`,
  `lemma_A1_anom`, `lemma_A1_null_ge`, `lemma_A1_null`, `lemma_A1_pair_anom_le`,
  `lemma_A1_pair_anom`, `lemma_A1_pair_null_le`, `lemma_A1_pair_null`, `lemma_A1_pair_both_le`,
  `lemma_A1_pair_both`, `isExpDecaying_localLLR_anom_le_zero`,
  `isExpDecaying_localLLR_null_ge_zero`, `isExpDecaying_pairLLR_le_zero_of_freq_anom`,
  `isExpDecaying_pairLLR_le_zero_of_freq_null`.
* **Lemma A.2**: `lemma_A2_i_le`, `lemma_A2_i`, `lemma_A2_ii_ge`, `lemma_A2_ii`,
  `lemma_A2_iii_le`, `lemma_A2_iii`.

## Source correspondence

* `arxiv.tex`: Appendix A (`\label{appen:A}`, lines 1232–1370;
  Lemma A.1 `\label{lem:A1}`, lines 1251–1324; Lemma A.2 `\label{new}`, lines 1338–1370).

## Formalization Notes

* `arxiv.tex:1344` prints `\pi_j^R(n) < \rho_i` in Lemma A.2(iii) as a typographical error for
  `\pi_i^R(n) < \rho_i` (as used in the proof at `arxiv.tex:1366`). `lemma_A2_iii` formalizes the
  repaired statement.
-/

public section

namespace Papers.arxiv_2111_09989

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Exponential decay and summability helpers -/

section Helpers

/-- Any nonnegative exponentially decaying sequence is summable. -/
theorem summable_of_isExpDecaying {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha : IsExpDecaying a) :
    Summable a :=
  ha.summable ha0

/-- If `a : ℕ → ℝ` is nonnegative and exponentially decaying, then its tail sum
`n ↦ ∑' m, a (n + m)` is also exponentially decaying. -/
theorem isExpDecaying_tsum_tail {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha : IsExpDecaying a) :
    IsExpDecaying (fun n ↦ ∑' m : ℕ, a (n + m)) := by
  have h := ha.tsum_tail ha0 (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Ioc 0 1)
  refine h.mono fun n _ ↦ le_of_eq ?_
  congr 1; funext m
  simp [add_comm]

private lemma summable_of_nonneg_of_le_one {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hb : Summable b)
    (hle : ∀ n : ℕ, 1 ≤ n → a n ≤ b n) : Summable a := by
  refine (summable_nat_add_iff 1).mp ?_
  exact Summable.of_nonneg_of_le (fun m ↦ ha0 (m + 1))
    (fun m ↦ hle (m + 1) (Nat.le_add_left 1 m)) ((summable_nat_add_iff 1).mpr hb)

end Helpers

/-! ### Negative-drift exponential moment lemmas -/

section NegativeDrift

private lemma exp_sub_one_div_bounds {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    x ≤ (Real.exp (t * x) - 1) / t ∧ (Real.exp (t * x) - 1) / t ≤ Real.exp x - 1 := by
  have h1 : t * x ≤ Real.exp (t * x) - 1 := by linarith [Real.add_one_le_exp (t * x)]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
    (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have h2 : Real.exp (t * x) - 1 ≤ t * (Real.exp x - 1) := by linarith
  exact ⟨(le_div_iff₀ ht.1).mpr (by linarith), (div_le_iff₀ ht.1).mpr (by linarith)⟩

private lemma norm_exp_sub_one_div_le {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    ‖(Real.exp (t * x) - 1) / t‖ ≤ |x| + Real.exp x + 1 := by
  obtain ⟨hlo, hhi⟩ := exp_sub_one_div_bounds ht x
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le x, Real.exp_pos x]
  · linarith [abs_nonneg x]

private lemma exp_mul_le_one_add_exp {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    Real.exp (t * x) ≤ 1 + Real.exp x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x)
    (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  nlinarith [Real.exp_pos x, ht.1, ht.2]

/-- If a real random variable `Y` on a probability space has `Integrable Y μ`,
`Integrable (fun y ↦ exp (Y y)) μ`, and strictly negative expectation `∫ y, Y y ∂μ < 0`, then
there exists `s ∈ (0, 1)` such that `∫ y, exp (s * Y y) ∂μ < 1`. -/
theorem exists_integral_exp_mul_lt_one {𝕊 : Type*} [MeasurableSpace 𝕊] {μ : Measure 𝕊}
    [IsProbabilityMeasure μ] {Y : 𝕊 → ℝ} (hY_int : Integrable Y μ)
    (hY_exp : Integrable (fun y ↦ Real.exp (Y y)) μ) (hY_neg : ∫ y, Y y ∂μ < 0) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∫ y, Real.exp (s * Y y) ∂μ < 1 := by
  let F : ℝ → 𝕊 → ℝ := fun t y ↦ (Real.exp (t * Y y) - 1) / t
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) μ := fun t ↦ by
    have hcont : Continuous fun x : ℝ ↦ (Real.exp (t * x) - 1) / t :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).div_const t
    exact hcont.comp_aestronglyMeasurable hY_int.aestronglyMeasurable
  have hbound_int : Integrable (fun y ↦ |Y y| + Real.exp (Y y) + 1) μ :=
    (hY_int.abs.add hY_exp).add (integrable_const 1)
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂μ, ‖F t y‖ ≤ |Y y| + Real.exp (Y y) + 1 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact ae_of_all _ fun y ↦ norm_exp_sub_one_div_le ht (Y y)
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun t ↦ F t y) (𝓝[>] (0 : ℝ)) (𝓝 (Y y)) := by
    refine ae_of_all _ fun y ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * Y y)) (Y y) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (Y y)).exp
      simpa using h1
    have hslope := hd.tendsto_slope_zero_right
    refine hslope.congr fun t ↦ ?_
    simp [F, smul_eq_mul, div_eq_inv_mul]
  have htend : Tendsto (fun t ↦ ∫ y, F t y ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ y, Y y ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun y ↦ |Y y| + Real.exp (Y y) + 1)
      (Eventually.of_forall hF_meas) hbound hbound_int hlim
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∫ y, F t y ∂μ < 0 :=
    Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) (htend.eventually (gt_mem_nhds hY_neg))
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨s, hs, hlt⟩ := hev.exists
  have hExp_int : Integrable (fun y ↦ Real.exp (s * Y y)) μ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hY_exp)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        hY_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_mul_le_one_add_exp hs (Y y)
  have hEq : ∫ y, F s y ∂μ = ((∫ y, Real.exp (s * Y y) ∂μ) - 1) / s := by
    dsimp [F]
    rw [integral_div, integral_sub hExp_int (integrable_const 1), integral_const, probReal_univ,
      one_smul]
  rw [hEq, div_lt_iff₀ hs.1, zero_mul] at hlt
  exact ⟨s, hs, by linarith⟩

variable {𝕊 : Type*} [MeasurableSpace 𝕊]

/-- Under `anomMeasure i`, `exp (-g_i)` is integrable. -/
theorem integrable_exp_neg_llrFun_anom (prob : AnomalyProblem 𝕊) (i : Fin prob.M) :
    Integrable (fun x ↦ Real.exp (-prob.llrFun i x)) (prob.anomMeasure i) := by
  refine ⟨(Real.measurable_exp.comp (prob.measurable_llrFun i).neg).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← setLIntegral_univ, setLIntegral_exp_neg_llrFun_anom prob i Set.univ, measure_univ]
  exact ENNReal.one_lt_top

/-- Under `nullMeasure j`, `exp (g_j)` is integrable. -/
theorem integrable_exp_llrFun_null (prob : AnomalyProblem 𝕊) (j : Fin prob.M) :
    Integrable (fun x ↦ Real.exp (prob.llrFun j x)) (prob.nullMeasure j) := by
  refine ⟨(Real.measurable_exp.comp (prob.measurable_llrFun j)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← setLIntegral_univ, setLIntegral_exp_llrFun_null prob j Set.univ, measure_univ]
  exact ENNReal.one_lt_top

/-- Negative-drift MGF bound for an anomalous source: for any `δ > 0`, there exists `s ∈ (0, 1)`
such that `E_{1i}[exp (s * (-g_i + I_i - δ))] < 1`. -/
theorem exists_mgf_anom_lt_one (prob : AnomalyProblem 𝕊) (i : Fin prob.M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x, Real.exp (s * (-prob.llrFun i x + prob.anomKL i - δ)) ∂(prob.anomMeasure i) < 1 := by
  have hneg_int : Integrable (fun x ↦ -prob.llrFun i x) (prob.anomMeasure i) :=
    (prob.integrable_llrFun_anom i).neg
  have hadd_int : Integrable (fun x ↦ -prob.llrFun i x + prob.anomKL i) (prob.anomMeasure i) :=
    hneg_int.add (integrable_const _)
  have hY_int : Integrable (fun x ↦ -prob.llrFun i x + prob.anomKL i - δ) (prob.anomMeasure i) :=
    hadd_int.sub (integrable_const _)
  have hY_exp : Integrable (fun x ↦ Real.exp (-prob.llrFun i x + prob.anomKL i - δ))
      (prob.anomMeasure i) := by
    have heq : (fun x ↦ Real.exp (-prob.llrFun i x + prob.anomKL i - δ)) =
        fun x ↦ Real.exp (prob.anomKL i - δ) * Real.exp (-prob.llrFun i x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (integrable_exp_neg_llrFun_anom prob i).const_mul _
  have hY_neg : ∫ x, (-prob.llrFun i x + prob.anomKL i - δ) ∂(prob.anomMeasure i) < 0 := by
    rw [integral_sub hadd_int (integrable_const _), integral_add hneg_int (integrable_const _),
      integral_neg, prob.integral_llrFun_anom i, integral_const, integral_const,
      probReal_univ, one_smul, one_smul]
    linarith
  exact exists_integral_exp_mul_lt_one hY_int hY_exp hY_neg

/-- Negative-drift MGF bound for a null source: for any `δ > 0`, there exists `s ∈ (0, 1)` such
that `E_{0j}[exp (s * (g_j + J_j - δ))] < 1`. -/
theorem exists_mgf_null_lt_one (prob : AnomalyProblem 𝕊) (j : Fin prob.M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      ∫ x, Real.exp (s * (prob.llrFun j x + prob.nullKL j - δ)) ∂(prob.nullMeasure j) < 1 := by
  have hadd_int : Integrable (fun x ↦ prob.llrFun j x + prob.nullKL j) (prob.nullMeasure j) :=
    (prob.integrable_llrFun_null j).add (integrable_const _)
  have hY_int : Integrable (fun x ↦ prob.llrFun j x + prob.nullKL j - δ) (prob.nullMeasure j) :=
    hadd_int.sub (integrable_const _)
  have hY_exp : Integrable (fun x ↦ Real.exp (prob.llrFun j x + prob.nullKL j - δ))
      (prob.nullMeasure j) := by
    have heq : (fun x ↦ Real.exp (prob.llrFun j x + prob.nullKL j - δ)) =
        fun x ↦ Real.exp (prob.nullKL j - δ) * Real.exp (prob.llrFun j x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (integrable_exp_llrFun_null prob j).const_mul _
  have hY_neg : ∫ x, (prob.llrFun j x + prob.nullKL j - δ) ∂(prob.nullMeasure j) < 0 := by
    rw [integral_sub hadd_int (integrable_const _),
      integral_add (prob.integrable_llrFun_null j) (integrable_const _),
      prob.integral_llrFun_null j, integral_const, integral_const,
      probReal_univ, one_smul, one_smul]
    linarith
  exact exists_integral_exp_mul_lt_one hY_int hY_exp hY_neg

end NegativeDrift

/-! ### Exponential moment bounds and tail decay for `centeredLLR` -/

section CenteredLLRTails

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma lintegral_exp_mul_centeredLLR_le_pow (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (i : Fin prob.M) (c : ℝ)
    {M : ℝ≥0∞} (hM1 : 1 ≤ M)
    (hstep : ∫⁻ x, ENNReal.ofReal (Real.exp (c * (prob.llrFun i x - llrDrift prob A i)))
        ∂(if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) ≤ M)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * centeredLLR prob S R A i n ω)) ∂(S.meas A) ≤ M ^ n := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  induction n with
  | zero =>
    simp [centeredLLR_zero]
  | succ n ih =>
    let E : Set Ω := {ω | i ∈ R (n + 1) ω}
    have hE_pre : MeasurableSet[preObsSigma prob S R n] E := hR.measurableSet_mem n i
    have hE_amb : MeasurableSet E := preObsSigma_le prob S hR n _ hE_pre
    let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (c * centeredLLR prob S R A i n ω))
    have hf_pre : Measurable[preObsSigma prob S R n] f :=
      ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
        measurable_const.mul <| (measurable_centeredLLR prob S hR A i n).mono
          (samplingSigma_le_preObsSigma prob S R n) le_rfl
    have hf_amb : Measurable f := hf_pre.mono (preObsSigma_le prob S hR n) le_rfl
    let g : 𝕊 → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal (Real.exp (c * (prob.llrFun i x - llrDrift prob A i)))
    have hg_m : Measurable g :=
      ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
        measurable_const.mul ((prob.measurable_llrFun i).sub measurable_const)
    have hpt : (fun ω ↦ ENNReal.ofReal (Real.exp (c * centeredLLR prob S R A i (n + 1) ω))) =
        fun ω ↦ E.indicator f ω * g (S.obs i (n + 1) ω) + Eᶜ.indicator f ω := by
      ext ω
      rw [centeredLLR_succ]
      by_cases hmem : i ∈ R (n + 1) ω
      · have hE : ω ∈ E := hmem
        have hEc : ω ∉ Eᶜ := not_not.mpr hE
        simp only [hmem, ite_true, Set.indicator_of_mem hE, Set.indicator_of_notMem hEc,
          add_zero, f, g, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      · have hE : ω ∉ E := hmem
        simp only [hmem, ite_false, add_zero, Set.indicator_of_notMem hE, zero_mul, zero_add,
          Set.indicator_of_mem (show ω ∈ Eᶜ from hE), f]
    have hprod_eq :
        ∫⁻ ω, E.indicator f ω * g (S.obs i (n + 1) ω) ∂(S.meas A) =
          (∫⁻ ω, E.indicator f ω ∂(S.meas A)) *
            (∫⁻ ω, g (S.obs i (n + 1) ω) ∂(S.meas A)) :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
        (preObsSigma_le prob S hR n) (S.measurable_obs i (n + 1)).comap_le
        (indep_obs_coord_preObsSigma prob S hR hA i n)
        (hf_pre.indicator hE_pre) (hg_m.comp (comap_measurable (S.obs i (n + 1))))
    have hg_int : ∫⁻ ω, g (S.obs i (n + 1) ω) ∂(S.meas A) ≤ M := by
      rw [← lintegral_map hg_m (S.measurable_obs i (n + 1)), S.law_obs A hA i (n + 1)]
      exact hstep
    have hsum_ind :
        (∫⁻ ω, E.indicator f ω ∂(S.meas A)) + (∫⁻ ω, Eᶜ.indicator f ω ∂(S.meas A)) =
          ∫⁻ ω, f ω ∂(S.meas A) := by
      rw [← lintegral_add_left (hf_amb.indicator hE_amb)]
      congr 1; ext ω; by_cases hmem : ω ∈ E <;> simp [hmem]
    have hmeas_prod : Measurable (fun ω ↦ E.indicator f ω * g (S.obs i (n + 1) ω)) :=
      (hf_amb.indicator hE_amb).mul (hg_m.comp (S.measurable_obs i (n + 1)))
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c * centeredLLR prob S R A i (n + 1) ω)) ∂(S.meas A)
        = ∫⁻ ω, E.indicator f ω * g (S.obs i (n + 1) ω) ∂(S.meas A) +
            ∫⁻ ω, Eᶜ.indicator f ω ∂(S.meas A) := by
          rw [hpt, lintegral_add_left hmeas_prod]
      _ = (∫⁻ ω, E.indicator f ω ∂(S.meas A)) * (∫⁻ ω, g (S.obs i (n + 1) ω) ∂(S.meas A)) +
            ∫⁻ ω, Eᶜ.indicator f ω ∂(S.meas A) := by rw [hprod_eq]
      _ ≤ (∫⁻ ω, E.indicator f ω ∂(S.meas A)) * M +
            (∫⁻ ω, Eᶜ.indicator f ω ∂(S.meas A)) * M := by
          refine add_le_add (by gcongr) ?_
          simpa using (show (∫⁻ ω, Eᶜ.indicator f ω ∂(S.meas A)) * 1 ≤
            (∫⁻ ω, Eᶜ.indicator f ω ∂(S.meas A)) * M by gcongr)
      _ = ((∫⁻ ω, E.indicator f ω ∂(S.meas A)) + (∫⁻ ω, Eᶜ.indicator f ω ∂(S.meas A))) * M := by
          rw [add_mul]
      _ = (∫⁻ ω, f ω ∂(S.meas A)) * M := by rw [hsum_ind]
      _ ≤ M ^ n * M := by gcongr
      _ = M ^ (n + 1) := by rw [pow_succ]

/-- Exponential moment bound for `-s * Λ̃_i^R(n)` when `i ∈ A`. -/
theorem lintegral_exp_neg_mul_centeredLLR_le (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {i : Fin prob.M} (hi : i ∈ A)
    {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hstep : ∫⁻ x, ENNReal.ofReal (Real.exp (s * (-prob.llrFun i x + prob.anomKL i - δ)))
        ∂(prob.anomMeasure i) ≤ 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-s * centeredLLR prob S R A i n ω)) ∂(S.meas A) ≤
      ENNReal.ofReal (Real.exp (s * δ * (n : ℝ))) := by
  have hM1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (s * δ)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hs hδ))
  have hstep' : ∫⁻ x, ENNReal.ofReal (Real.exp (-s * (prob.llrFun i x - llrDrift prob A i)))
      ∂(if i ∈ A then prob.anomMeasure i else prob.nullMeasure i) ≤
      ENNReal.ofReal (Real.exp (s * δ)) := by
    simp only [hi, ite_true, llrDrift_of_mem prob hi]
    have hfun : (fun x ↦ ENNReal.ofReal (Real.exp (-s * (prob.llrFun i x - prob.anomKL i)))) =
        fun x ↦ ENNReal.ofReal (Real.exp (s * δ)) *
          ENNReal.ofReal (Real.exp (s * (-prob.llrFun i x + prob.anomKL i - δ))) := by
      ext x
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    have hm : Measurable (fun x ↦
        ENNReal.ofReal (Real.exp (s * (-prob.llrFun i x + prob.anomKL i - δ)))) :=
      ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
        measurable_const.mul (((prob.measurable_llrFun i).neg.add measurable_const).sub
          measurable_const)
    rw [hfun, lintegral_const_mul _ hm]
    simpa using (show ENNReal.ofReal (Real.exp (s * δ)) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * (-prob.llrFun i x + prob.anomKL i - δ)))
        ∂(prob.anomMeasure i) ≤ ENNReal.ofReal (Real.exp (s * δ)) * 1 by gcongr)
  have hpow := lintegral_exp_mul_centeredLLR_le_pow prob S hR hA i (-s) hM1 hstep' n
  refine hpow.trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2; ring

/-- Exponential moment bound for `s * Λ̃_j^R(n)` when `j ∉ A`. -/
theorem lintegral_exp_mul_centeredLLR_le (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {j : Fin prob.M} (hj : j ∉ A)
    {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hstep : ∫⁻ x, ENNReal.ofReal (Real.exp (s * (prob.llrFun j x + prob.nullKL j - δ)))
        ∂(prob.nullMeasure j) ≤ 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * centeredLLR prob S R A j n ω)) ∂(S.meas A) ≤
      ENNReal.ofReal (Real.exp (s * δ * (n : ℝ))) := by
  have hM1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (s * δ)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hs hδ))
  have hstep' : ∫⁻ x, ENNReal.ofReal (Real.exp (s * (prob.llrFun j x - llrDrift prob A j)))
      ∂(if j ∈ A then prob.anomMeasure j else prob.nullMeasure j) ≤
      ENNReal.ofReal (Real.exp (s * δ)) := by
    simp only [hj, ite_false, llrDrift_of_notMem prob hj, sub_neg_eq_add]
    have hfun : (fun x ↦ ENNReal.ofReal (Real.exp (s * (prob.llrFun j x + prob.nullKL j)))) =
        fun x ↦ ENNReal.ofReal (Real.exp (s * δ)) *
          ENNReal.ofReal (Real.exp (s * (prob.llrFun j x + prob.nullKL j - δ))) := by
      ext x
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    have hm : Measurable (fun x ↦
        ENNReal.ofReal (Real.exp (s * (prob.llrFun j x + prob.nullKL j - δ)))) :=
      ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
        measurable_const.mul (((prob.measurable_llrFun j).add measurable_const).sub
          measurable_const)
    rw [hfun, lintegral_const_mul _ hm]
    simpa using (show ENNReal.ofReal (Real.exp (s * δ)) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (s * (prob.llrFun j x + prob.nullKL j - δ)))
        ∂(prob.nullMeasure j) ≤ ENNReal.ofReal (Real.exp (s * δ)) * 1 by gcongr)
  have hpow := lintegral_exp_mul_centeredLLR_le_pow prob S hR hA j s hM1 hstep' n
  refine hpow.trans_eq ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2; ring

/-- Exponential decay of the lower tail `P_A(Λ̃_i^R(n) ≤ -n ε)` for an anomalous source `i ∈ A`. -/
theorem isExpDecaying_centeredLLR_le_neg (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {i : Fin prob.M} (hi : i ∈ A)
    {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real {ω | centeredLLR prob S R A i n ω ≤ -(n : ℝ) * ε}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  obtain ⟨s, hs, hlt⟩ := exists_mgf_anom_lt_one prob i (half_pos hε)
  have hExp_int : Integrable (fun x ↦ Real.exp (s * (-prob.llrFun i x + prob.anomKL i - ε / 2)))
      (prob.anomMeasure i) := by
    have h1 : Integrable (fun x ↦ Real.exp (-prob.llrFun i x + prob.anomKL i - ε / 2))
        (prob.anomMeasure i) := by
      have heq : (fun x ↦ Real.exp (-prob.llrFun i x + prob.anomKL i - ε / 2)) =
          fun x ↦ Real.exp (prob.anomKL i - ε / 2) * Real.exp (-prob.llrFun i x) := by
        ext x; rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact (integrable_exp_neg_llrFun_anom prob i).const_mul _
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add h1)
      ((Real.measurable_exp.comp <| measurable_const.mul <|
        ((prob.measurable_llrFun i).neg.add measurable_const).sub
          measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_mul_le_one_add_exp hs _
  have hstep : ∫⁻ x, ENNReal.ofReal (Real.exp (s * (-prob.llrFun i x + prob.anomKL i - ε / 2)))
      ∂(prob.anomMeasure i) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hExp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hlt.le
  refine ⟨1, one_pos, s * (ε / 2), mul_pos hs.1 (half_pos hε), fun n _ ↦ ?_⟩
  have hmgf := lintegral_exp_neg_mul_centeredLLR_le prob S hR hA hi hs.1.le (half_pos hε).le hstep n
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (-s * centeredLLR prob S R A i n ω))
  have hf_m : AEMeasurable f (S.meas A) :=
    (ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
      measurable_const.mul <| (measurable_centeredLLR prob S hR A i n).mono
        (samplingSigma_le prob S hR n) le_rfl).aemeasurable
  have hsub : {ω | centeredLLR prob S R A i n ω ≤ -(n : ℝ) * ε} ⊆
      {ω | ENNReal.ofReal (Real.exp (s * ε * (n : ℝ))) ≤ f ω} := fun ω hω ↦ by
    change centeredLLR prob S R A i n ω ≤ -(n : ℝ) * ε at hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : s * ((n : ℝ) * ε) ≤ s * (-centeredLLR prob S R A i n ω) :=
      mul_le_mul_of_nonneg_left (by linarith) hs.1.le
    linarith
  have hmarkov : ENNReal.ofReal (Real.exp (s * ε * (n : ℝ))) *
      (S.meas A) {ω | centeredLLR prob S R A i n ω ≤ -(n : ℝ) * ε} ≤
      ENNReal.ofReal (Real.exp (s * (ε / 2) * (n : ℝ))) :=
    calc ENNReal.ofReal (Real.exp (s * ε * (n : ℝ))) *
          (S.meas A) {ω | centeredLLR prob S R A i n ω ≤ -(n : ℝ) * ε}
        ≤ ENNReal.ofReal (Real.exp (s * ε * (n : ℝ))) *
            (S.meas A) {ω | ENNReal.ofReal (Real.exp (s * ε * (n : ℝ))) ≤ f ω} := by
          gcongr
      _ ≤ ∫⁻ ω, f ω ∂(S.meas A) := mul_meas_ge_le_lintegral₀ hf_m _
      _ ≤ ENNReal.ofReal (Real.exp (s * (ε / 2) * (n : ℝ))) := hmgf
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def] at hreal
  calc (S.meas A).real {ω | centeredLLR prob S R A i n ω ≤ -(n : ℝ) * ε}
      = Real.exp (-(s * ε * (n : ℝ))) *
          (Real.exp (s * ε * (n : ℝ)) *
            (S.meas A).real {ω | centeredLLR prob S R A i n ω ≤ -(n : ℝ) * ε}) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(s * ε * (n : ℝ))) * Real.exp (s * (ε / 2) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le
    _ = 1 * Real.exp (-(s * (ε / 2)) * (n : ℝ)) := by
        rw [one_mul, ← Real.exp_add]; congr 1; ring

/-- Exponential decay of the strict lower tail `P_A(Λ̃_i^R(n) < -n ε)` for `i ∈ A`. -/
theorem isExpDecaying_centeredLLR_lt_neg (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {i : Fin prob.M} (hi : i ∈ A)
    {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real {ω | centeredLLR prob S R A i n ω < -(n : ℝ) * ε}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact (isExpDecaying_centeredLLR_le_neg prob S hR hA hi hε).mono fun n _ ↦
    measureReal_mono fun _ (hω : centeredLLR prob S R A i n _ < -(n : ℝ) * ε) ↦ le_of_lt hω

/-- Exponential decay of the upper tail `P_A(n ε ≤ Λ̃_j^R(n))` for a null source `j ∉ A`. -/
theorem isExpDecaying_centeredLLR_ge_pos (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {j : Fin prob.M} (hj : j ∉ A)
    {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real {ω | (n : ℝ) * ε ≤ centeredLLR prob S R A j n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  obtain ⟨s, hs, hlt⟩ := exists_mgf_null_lt_one prob j (half_pos hε)
  have hExp_int : Integrable (fun x ↦ Real.exp (s * (prob.llrFun j x + prob.nullKL j - ε / 2)))
      (prob.nullMeasure j) := by
    have h1 : Integrable (fun x ↦ Real.exp (prob.llrFun j x + prob.nullKL j - ε / 2))
        (prob.nullMeasure j) := by
      have heq : (fun x ↦ Real.exp (prob.llrFun j x + prob.nullKL j - ε / 2)) =
          fun x ↦ Real.exp (prob.nullKL j - ε / 2) * Real.exp (prob.llrFun j x) := by
        ext x; rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact (integrable_exp_llrFun_null prob j).const_mul _
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add h1)
      ((Real.measurable_exp.comp <| measurable_const.mul <|
        ((prob.measurable_llrFun j).add measurable_const).sub
          measurable_const).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_mul_le_one_add_exp hs _
  have hstep : ∫⁻ x, ENNReal.ofReal (Real.exp (s * (prob.llrFun j x + prob.nullKL j - ε / 2)))
      ∂(prob.nullMeasure j) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hExp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hlt.le
  refine ⟨1, one_pos, s * (ε / 2), mul_pos hs.1 (half_pos hε), fun n _ ↦ ?_⟩
  have hmgf := lintegral_exp_mul_centeredLLR_le prob S hR hA hj hs.1.le (half_pos hε).le hstep n
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (s * centeredLLR prob S R A j n ω))
  have hf_m : AEMeasurable f (S.meas A) :=
    (ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
      measurable_const.mul <| (measurable_centeredLLR prob S hR A j n).mono
        (samplingSigma_le prob S hR n) le_rfl).aemeasurable
  have hsub : {ω | (n : ℝ) * ε ≤ centeredLLR prob S R A j n ω} ⊆
      {ω | ENNReal.ofReal (Real.exp (s * ε * (n : ℝ))) ≤ f ω} := fun ω hω ↦ by
    change (n : ℝ) * ε ≤ centeredLLR prob S R A j n ω at hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : s * ((n : ℝ) * ε) ≤ s * centeredLLR prob S R A j n ω :=
      mul_le_mul_of_nonneg_left hω hs.1.le
    linarith
  have hmarkov : ENNReal.ofReal (Real.exp (s * ε * (n : ℝ))) *
      (S.meas A) {ω | (n : ℝ) * ε ≤ centeredLLR prob S R A j n ω} ≤
      ENNReal.ofReal (Real.exp (s * (ε / 2) * (n : ℝ))) :=
    calc ENNReal.ofReal (Real.exp (s * ε * (n : ℝ))) *
          (S.meas A) {ω | (n : ℝ) * ε ≤ centeredLLR prob S R A j n ω}
        ≤ ENNReal.ofReal (Real.exp (s * ε * (n : ℝ))) *
            (S.meas A) {ω | ENNReal.ofReal (Real.exp (s * ε * (n : ℝ))) ≤ f ω} := by
          gcongr
      _ ≤ ∫⁻ ω, f ω ∂(S.meas A) := mul_meas_ge_le_lintegral₀ hf_m _
      _ ≤ ENNReal.ofReal (Real.exp (s * (ε / 2) * (n : ℝ))) := hmgf
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def] at hreal
  calc (S.meas A).real {ω | (n : ℝ) * ε ≤ centeredLLR prob S R A j n ω}
      = Real.exp (-(s * ε * (n : ℝ))) *
          (Real.exp (s * ε * (n : ℝ)) *
            (S.meas A).real {ω | (n : ℝ) * ε ≤ centeredLLR prob S R A j n ω}) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(s * ε * (n : ℝ))) * Real.exp (s * (ε / 2) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le
    _ = 1 * Real.exp (-(s * (ε / 2)) * (n : ℝ)) := by
        rw [one_mul, ← Real.exp_add]; congr 1; ring

/-- Exponential decay of the strict upper tail `P_A(n ε < Λ̃_j^R(n))` for `j ∉ A`. -/
theorem isExpDecaying_centeredLLR_gt_pos (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {j : Fin prob.M} (hj : j ∉ A)
    {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real {ω | (n : ℝ) * ε < centeredLLR prob S R A j n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact (isExpDecaying_centeredLLR_ge_pos prob S hR hA hj hε).mono fun n _ ↦
    measureReal_mono fun _ (hω : (n : ℝ) * ε < centeredLLR prob S R A j n _) ↦ le_of_lt hω

end CenteredLLRTails

/-! ### Lemma A.1 and unnormalized corollaries -/

section LemmaA1

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
variable (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
  {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
  {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
include hR hA

/-- Exponential decay of anomalous normalized LLR lower deviations (non-strict inequality)
intersected with a lower bound `ρ` on the empirical sampling frequency. -/
theorem lemma_A1_anom_le {i : Fin prob.M} (hi : i ∈ A) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | localLLR prob S R i n ω / (n : ℝ) ≤ ρ * prob.anomKL i - ε ∧
        ρ ≤ sampleFreq R i n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (isExpDecaying_centeredLLR_le_neg prob S hR hA hi hε).mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine measureReal_mono fun ω ⟨h1, h2⟩ ↦ ?_
  change centeredLLR prob S R A i n ω ≤ -(n : ℝ) * ε
  rw [centeredLLR_eq_anom prob S R hi]
  rw [div_le_iff₀ hn_pos] at h1
  rw [sampleFreq_def, le_div_iff₀ hn_pos] at h2
  have hI : 0 < prob.anomKL i := prob.anomKL_pos i
  nlinarith

/-- Exponential decay of anomalous normalized LLR lower deviations (strict inequality) intersected
with a lower bound `ρ` on the empirical sampling frequency. -/
theorem lemma_A1_anom {i : Fin prob.M} (hi : i ∈ A) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | localLLR prob S R i n ω / (n : ℝ) < ρ * prob.anomKL i - ε ∧
        ρ ≤ sampleFreq R i n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact (lemma_A1_anom_le prob S hR hA hi ρ hε).mono fun n _ ↦
    measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩

/-- Exponential decay of null normalized LLR upper deviations (non-strict inequality) intersected
with a lower bound `ρ` on the empirical sampling frequency. -/
theorem lemma_A1_null_ge {j : Fin prob.M} (hj : j ∉ A) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | -(ρ * prob.nullKL j) + ε ≤ localLLR prob S R j n ω / (n : ℝ) ∧
        ρ ≤ sampleFreq R j n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (isExpDecaying_centeredLLR_ge_pos prob S hR hA hj hε).mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine measureReal_mono fun ω ⟨h1, h2⟩ ↦ ?_
  change (n : ℝ) * ε ≤ centeredLLR prob S R A j n ω
  rw [centeredLLR_eq_null prob S R hj]
  rw [le_div_iff₀ hn_pos] at h1
  rw [sampleFreq_def, le_div_iff₀ hn_pos] at h2
  have hJ : 0 < prob.nullKL j := prob.nullKL_pos j
  nlinarith

/-- Exponential decay of null normalized LLR upper deviations (strict inequality) intersected with
a lower bound `ρ` on the empirical sampling frequency. -/
theorem lemma_A1_null {j : Fin prob.M} (hj : j ∉ A) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | -(ρ * prob.nullKL j) + ε < localLLR prob S R j n ω / (n : ℝ) ∧
        ρ ≤ sampleFreq R j n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact (lemma_A1_null_ge prob S hR hA hj ρ hε).mono fun n _ ↦
    measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩

/-- Joint pairwise exponential decay (non-strict): for `i ∈ A`, `j ∉ A`, and `ε > 0`,
`P_A(Λ_{ij}^R(n) / n ≤ ρ_i I_i + ρ_j J_j - ε, π_i^R(n) ≥ ρ_i, π_j^R(n) ≥ ρ_j)` is exponentially
decaying. -/
theorem lemma_A1_pair_both_le {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A) (ρᵢ ρⱼ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | pairLLR prob S R i j n ω / (n : ℝ) ≤ ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ε ∧
        ρᵢ ≤ sampleFreq R i n ω ∧ ρⱼ ≤ sampleFreq R j n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hsum := (isExpDecaying_centeredLLR_le_neg prob S hR hA hi (half_pos hε)).add
    (isExpDecaying_centeredLLR_ge_pos prob S hR hA hj (half_pos hε))
  refine hsum.mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsub : {ω | pairLLR prob S R i j n ω / (n : ℝ) ≤
        ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ε ∧
        ρᵢ ≤ sampleFreq R i n ω ∧ ρⱼ ≤ sampleFreq R j n ω} ⊆
      {ω | centeredLLR prob S R A i n ω ≤ -(n : ℝ) * (ε / 2)} ∪
      {ω | (n : ℝ) * (ε / 2) ≤ centeredLLR prob S R A j n ω} := fun ω ⟨h1, h2, h3⟩ ↦ by
    rw [div_le_iff₀ hn_pos, pairLLR_def] at h1
    rw [sampleFreq_def, le_div_iff₀ hn_pos] at h2 h3
    have hci := centeredLLR_eq_anom prob S R hi n ω
    have hcj := centeredLLR_eq_null prob S R hj n ω
    have hI : 0 < prob.anomKL i := prob.anomKL_pos i
    have hJ : 0 < prob.nullKL j := prob.nullKL_pos j
    have hdiff : centeredLLR prob S R A i n ω - centeredLLR prob S R A j n ω ≤ -(n : ℝ) * ε := by
      nlinarith
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Joint pairwise exponential decay (strict): for `i ∈ A`, `j ∉ A`, and `ε > 0`,
`P_A(Λ_{ij}^R(n) / n < ρ_i I_i + ρ_j J_j - ε, π_i^R(n) ≥ ρ_i, π_j^R(n) ≥ ρ_j)` is exponentially
decaying. -/
theorem lemma_A1_pair_both {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A) (ρᵢ ρⱼ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | pairLLR prob S R i j n ω / (n : ℝ) < ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ε ∧
        ρᵢ ≤ sampleFreq R i n ω ∧ ρⱼ ≤ sampleFreq R j n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact (lemma_A1_pair_both_le prob S hR hA hi hj ρᵢ ρⱼ hε).mono fun n _ ↦
    measureReal_mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨le_of_lt h1, h2, h3⟩

/-- Exponential decay of pairwise normalized LLR lower deviations (non-strict inequality)
intersected with a lower bound `ρ` on the anomalous source's empirical sampling frequency. -/
theorem lemma_A1_pair_anom_le {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A) (ρ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | pairLLR prob S R i j n ω / (n : ℝ) ≤ ρ * prob.anomKL i - ε ∧
        ρ ≤ sampleFreq R i n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (lemma_A1_pair_both_le prob S hR hA hi hj ρ 0 hε).mono fun n _ ↦
    measureReal_mono fun ω ⟨h1, h2⟩ ↦ ?_
  exact ⟨by simpa using h1, h2, sampleFreq_nonneg R j n ω⟩

/-- Exponential decay of pairwise normalized LLR lower deviations (strict inequality) intersected
with a lower bound `ρ` on the anomalous source's empirical sampling frequency. -/
theorem lemma_A1_pair_anom {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A) (ρ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | pairLLR prob S R i j n ω / (n : ℝ) < ρ * prob.anomKL i - ε ∧
        ρ ≤ sampleFreq R i n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact (lemma_A1_pair_anom_le prob S hR hA hi hj ρ hε).mono fun n _ ↦
    measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩

/-- Exponential decay of pairwise normalized LLR lower deviations (non-strict inequality)
intersected with a lower bound `ρ` on the null source's empirical sampling frequency. -/
theorem lemma_A1_pair_null_le {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A) (ρ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | pairLLR prob S R i j n ω / (n : ℝ) ≤ ρ * prob.nullKL j - ε ∧
        ρ ≤ sampleFreq R j n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (lemma_A1_pair_both_le prob S hR hA hi hj 0 ρ hε).mono fun n _ ↦
    measureReal_mono fun ω ⟨h1, h2⟩ ↦ ?_
  exact ⟨by simpa using h1, sampleFreq_nonneg R i n ω, h2⟩

/-- Exponential decay of pairwise normalized LLR lower deviations (strict inequality) intersected
with a lower bound `ρ` on the null source's empirical sampling frequency. -/
theorem lemma_A1_pair_null {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A) (ρ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | pairLLR prob S R i j n ω / (n : ℝ) < ρ * prob.nullKL j - ε ∧
        ρ ≤ sampleFreq R j n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact (lemma_A1_pair_null_le prob S hR hA hi hj ρ hε).mono fun n _ ↦
    measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩

/-- Unnormalized exponential decay for an anomalous source: for `i ∈ A` and `ρ > 0`,
`P_A(Λ_i^R(n) ≤ 0, π_i^R(n) ≥ ρ)` is exponentially decaying. -/
theorem isExpDecaying_localLLR_anom_le_zero {i : Fin prob.M} (hi : i ∈ A) {ρ : ℝ} (hρ : 0 < ρ) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | localLLR prob S R i n ω ≤ 0 ∧ ρ ≤ sampleFreq R i n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (lemma_A1_anom_le prob S hR hA hi ρ (mul_pos hρ (prob.anomKL_pos i))).mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine measureReal_mono fun ω ⟨h1, h2⟩ ↦ ⟨?_, h2⟩
  rw [sub_self]
  exact div_nonpos_of_nonpos_of_nonneg h1 hn_pos.le

/-- Unnormalized exponential decay for a null source: for `j ∉ A` and `ρ > 0`,
`P_A(Λ_j^R(n) ≥ 0, π_j^R(n) ≥ ρ)` is exponentially decaying. -/
theorem isExpDecaying_localLLR_null_ge_zero {j : Fin prob.M} (hj : j ∉ A) {ρ : ℝ} (hρ : 0 < ρ) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | 0 ≤ localLLR prob S R j n ω ∧ ρ ≤ sampleFreq R j n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (lemma_A1_null_ge prob S hR hA hj ρ (mul_pos hρ (prob.nullKL_pos j))).mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine measureReal_mono fun ω ⟨h1, h2⟩ ↦ ⟨?_, h2⟩
  rw [neg_add_cancel]
  exact div_nonneg h1 hn_pos.le

/-- Unnormalized exponential decay for pairwise LLRs under an anomalous frequency lower bound:
for `i ∈ A`, `j ∉ A`, and `ρ > 0`, `P_A(Λ_{ij}^R(n) ≤ 0, π_i^R(n) ≥ ρ)` is exponentially
decaying. -/
theorem isExpDecaying_pairLLR_le_zero_of_freq_anom {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | pairLLR prob S R i j n ω ≤ 0 ∧ ρ ≤ sampleFreq R i n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (lemma_A1_pair_anom_le prob S hR hA hi hj ρ (mul_pos hρ (prob.anomKL_pos i))).mono
    fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine measureReal_mono fun ω ⟨h1, h2⟩ ↦ ⟨?_, h2⟩
  rw [sub_self]
  exact div_nonpos_of_nonpos_of_nonneg h1 hn_pos.le

/-- Unnormalized exponential decay for pairwise LLRs under a null frequency lower bound:
for `i ∈ A`, `j ∉ A`, and `ρ > 0`, `P_A(Λ_{ij}^R(n) ≤ 0, π_j^R(n) ≥ ρ)` is exponentially
decaying. -/
theorem isExpDecaying_pairLLR_le_zero_of_freq_null {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A)
    {ρ : ℝ} (hρ : 0 < ρ) :
    IsExpDecaying (fun n ↦ (S.meas A).real
      {ω | pairLLR prob S R i j n ω ≤ 0 ∧ ρ ≤ sampleFreq R j n ω}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine (lemma_A1_pair_null_le prob S hR hA hi hj ρ (mul_pos hρ (prob.nullKL_pos j))).mono
    fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine measureReal_mono fun ω ⟨h1, h2⟩ ↦ ⟨?_, h2⟩
  rw [sub_self]
  exact div_nonpos_of_nonpos_of_nonneg h1 hn_pos.le

end LemmaA1

/-! ### Lemma A.2 -/

section LemmaA2

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]
variable (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
  {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
  {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
include hR hA

/-- Summability of anomalous normalized LLR lower deviations (non-strict inequality) when
empirical sampling-frequency deficits below `ρᵢ` are summable. -/
theorem lemma_A2_i_le {i : Fin prob.M} (hi : i ∈ A) (ρᵢ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hsum : Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρᵢ})) :
    Summable (fun n ↦ (S.meas A).real
      {ω | localLLR prob S R i n ω / (n : ℝ) ≤ ρᵢ * prob.anomKL i - ζ}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hdec := (lemma_A1_anom_le prob S hR hA hi ρᵢ hζ).summable fun _ ↦ measureReal_nonneg
  refine summable_of_nonneg_of_le_one (fun _ ↦ measureReal_nonneg) (hsum.add hdec) fun n _ ↦ ?_
  have hsub : {ω | localLLR prob S R i n ω / (n : ℝ) ≤ ρᵢ * prob.anomKL i - ζ} ⊆
      {ω | sampleFreq R i n ω < ρᵢ} ∪
      {ω | localLLR prob S R i n ω / (n : ℝ) ≤ ρᵢ * prob.anomKL i - ζ ∧
        ρᵢ ≤ sampleFreq R i n ω} := fun ω hω ↦ by
    by_cases hlt : sampleFreq R i n ω < ρᵢ
    · exact Or.inl hlt
    · exact Or.inr ⟨hω, not_lt.mp hlt⟩
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Summability of anomalous normalized LLR lower deviations (strict inequality) when empirical
sampling-frequency deficits below `ρᵢ` are summable. -/
theorem lemma_A2_i {i : Fin prob.M} (hi : i ∈ A) (ρᵢ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hsum : Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρᵢ})) :
    Summable (fun n ↦ (S.meas A).real
      {ω | localLLR prob S R i n ω / (n : ℝ) < ρᵢ * prob.anomKL i - ζ}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ measureReal_mono fun _ (hω : localLLR prob S R i _ _ / _ < _) ↦ le_of_lt hω)
    (lemma_A2_i_le prob S hR hA hi ρᵢ hζ hsum)

/-- Summability of null normalized LLR upper deviations (non-strict inequality) when empirical
sampling-frequency deficits below `ρⱼ` are summable. -/
theorem lemma_A2_ii_ge {j : Fin prob.M} (hj : j ∉ A) (ρⱼ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hsum : Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρⱼ})) :
    Summable (fun n ↦ (S.meas A).real
      {ω | -(ρⱼ * prob.nullKL j) + ζ ≤ localLLR prob S R j n ω / (n : ℝ)}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hdec := (lemma_A1_null_ge prob S hR hA hj ρⱼ hζ).summable fun _ ↦ measureReal_nonneg
  refine summable_of_nonneg_of_le_one (fun _ ↦ measureReal_nonneg) (hsum.add hdec) fun n _ ↦ ?_
  have hsub : {ω | -(ρⱼ * prob.nullKL j) + ζ ≤ localLLR prob S R j n ω / (n : ℝ)} ⊆
      {ω | sampleFreq R j n ω < ρⱼ} ∪
      {ω | -(ρⱼ * prob.nullKL j) + ζ ≤ localLLR prob S R j n ω / (n : ℝ) ∧
        ρⱼ ≤ sampleFreq R j n ω} := fun ω hω ↦ by
    by_cases hlt : sampleFreq R j n ω < ρⱼ
    · exact Or.inl hlt
    · exact Or.inr ⟨hω, not_lt.mp hlt⟩
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Summability of null normalized LLR upper deviations (strict inequality) when empirical
sampling-frequency deficits below `ρⱼ` are summable. -/
theorem lemma_A2_ii {j : Fin prob.M} (hj : j ∉ A) (ρⱼ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hsum : Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρⱼ})) :
    Summable (fun n ↦ (S.meas A).real
      {ω | -(ρⱼ * prob.nullKL j) + ζ < localLLR prob S R j n ω / (n : ℝ)}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ measureReal_mono fun _ (hω : _ < localLLR prob S R j _ _ / _) ↦ le_of_lt hω)
    (lemma_A2_ii_ge prob S hR hA hj ρⱼ hζ hsum)

/-- Summability of pairwise normalized LLR lower deviations (non-strict inequality, with the
repaired first-source frequency hypothesis `π_i^R(n) < ρ_i`) when empirical sampling-frequency
deficits below `ρᵢ` and `ρⱼ` are both summable. -/
theorem lemma_A2_iii_le {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A) (ρᵢ ρⱼ : ℝ)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hsum_i : Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρᵢ}))
    (hsum_j : Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρⱼ})) :
    Summable (fun n ↦ (S.meas A).real
      {ω | pairLLR prob S R i j n ω / (n : ℝ) ≤ ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hdec := (lemma_A1_pair_both_le prob S hR hA hi hj ρᵢ ρⱼ hζ).summable fun _ ↦
    measureReal_nonneg
  refine summable_of_nonneg_of_le_one (fun _ ↦ measureReal_nonneg)
    ((hsum_i.add hsum_j).add hdec) fun n _ ↦ ?_
  have hsub : {ω | pairLLR prob S R i j n ω / (n : ℝ) ≤
        ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ} ⊆
      ({ω | sampleFreq R i n ω < ρᵢ} ∪ {ω | sampleFreq R j n ω < ρⱼ}) ∪
      {ω | pairLLR prob S R i j n ω / (n : ℝ) ≤ ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ ∧
        ρᵢ ≤ sampleFreq R i n ω ∧ ρⱼ ≤ sampleFreq R j n ω} := fun ω hω ↦ by
    by_cases h1 : sampleFreq R i n ω < ρᵢ
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : sampleFreq R j n ω < ρⱼ
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨hω, not_lt.mp h1, not_lt.mp h2⟩
  calc (S.meas A).real
        {ω | pairLLR prob S R i j n ω / (n : ℝ) ≤ ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ}
      ≤ (S.meas A).real (({ω | sampleFreq R i n ω < ρᵢ} ∪ {ω | sampleFreq R j n ω < ρⱼ}) ∪
          {ω | pairLLR prob S R i j n ω / (n : ℝ) ≤ ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ ∧
            ρᵢ ≤ sampleFreq R i n ω ∧ ρⱼ ≤ sampleFreq R j n ω}) := measureReal_mono hsub
    _ ≤ (S.meas A).real ({ω | sampleFreq R i n ω < ρᵢ} ∪ {ω | sampleFreq R j n ω < ρⱼ}) +
          (S.meas A).real {ω | pairLLR prob S R i j n ω / (n : ℝ) ≤
            ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ ∧
            ρᵢ ≤ sampleFreq R i n ω ∧ ρⱼ ≤ sampleFreq R j n ω} := measureReal_union_le _ _
    _ ≤ ((S.meas A).real {ω | sampleFreq R i n ω < ρᵢ} +
          (S.meas A).real {ω | sampleFreq R j n ω < ρⱼ}) +
          (S.meas A).real {ω | pairLLR prob S R i j n ω / (n : ℝ) ≤
            ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ ∧
            ρᵢ ≤ sampleFreq R i n ω ∧ ρⱼ ≤ sampleFreq R j n ω} := by
        gcongr; exact measureReal_union_le _ _

/-- Summability of pairwise normalized LLR lower deviations (strict inequality, with the repaired
first-source frequency hypothesis `π_i^R(n) < ρ_i`) when empirical sampling-frequency deficits
below `ρᵢ` and `ρⱼ` are both summable. -/
theorem lemma_A2_iii {i j : Fin prob.M} (hi : i ∈ A) (hj : j ∉ A) (ρᵢ ρⱼ : ℝ)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hsum_i : Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρᵢ}))
    (hsum_j : Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R j n ω < ρⱼ})) :
    Summable (fun n ↦ (S.meas A).real
      {ω | pairLLR prob S R i j n ω / (n : ℝ) < ρᵢ * prob.anomKL i + ρⱼ * prob.nullKL j - ζ}) := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
    (fun _ ↦ measureReal_mono fun _ (hω : pairLLR prob S R i j _ _ / _ < _) ↦ le_of_lt hω)
    (lemma_A2_iii_le prob S hR hA hi hj ρᵢ ρⱼ hζ hsum_i hsum_j)

end LemmaA2

end Papers.arxiv_2111_09989

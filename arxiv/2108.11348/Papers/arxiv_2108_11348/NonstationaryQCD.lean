module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Non-Parametric Quickest Mean Change Detection", arXiv:2108.11348 (v1),
   https://arxiv.org/abs/2108.11348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11348.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import PaperLib.Statistics.Sequential.InformationBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Non-Stationary Minimax Robust Quickest Change Detection

Formalizes Section II (`sec:qcd-distuc`, lines 231–266) and Lemma 0.1 (Appendix,
`\label{wlln_non_stat}`, lines 849–1022) of Yuchen Liang and Venugopal V. Veeravalli,
*Non-Parametric Quickest Mean Change Detection* (`arXiv:2108.11348v1`). Lai's lower bound and
repaired Theorem 2.3 are in `LaiLowerBound.lean`.

## Main declarations & formalization notes

- `wlln_non_stat`, `wlln_non_stat_real`, `wlln_uniform_var_shift`,
  `wlln_uniform_var_shift_tendsto`: non-stationary WLLN and uniform-variance block bounds.
- `molloy_fa_ext`: false-alarm rate and pre-change ARL bounds (Lemma 2.2).
- `molloy_delay_ext_counterexample`: Case 1 erratum showing `sup_{t < n} Var(ln L) = o(n)` with
  WS-boundedness can still yield `WADD = ⊤` for CuSum at every threshold `b > 0`.
- `molloy_delay_ext`: repaired Lemma 2.1 under uniform post-change variance
  `∃ V, ∀ P₁ ∈ 𝒫₁, Var^{P₁}(llr) ≤ V`. See `README.md#formalization-notes`.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_11348

/-! ### Non-stationary weak law of large numbers (Lemma 0.1) -/

section NonstationaryWLLN
private lemma block_avg_chebyshev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hL2 : ∀ k, MemLp (Y k) 2 P) (hmean : ∀ k, ∫ ω, Y k ω ∂P = 0) (s n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    P {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Y (s + j) ω|} ≤ ENNReal.ofReal
      (((∑ j ∈ Finset.range n, variance (Y (s + j)) P) / (n : ℝ) ^ 2) / ε ^ 2) := by
  let S : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Y (s + j) ω
  have hS_eq : S = (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, Y (s + j) := by
    ext ω; simp [S, Finset.sum_apply, smul_eq_mul]
  have hS_mean : P[S] = 0 := by
    change ∫ ω, S ω ∂P = 0; simp [S, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ (hL2 (s + j)).integrable one_le_two, hmean]
  rw [show {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Y (s + j) ω|} =
    {ω | ε ≤ |S ω - P[S]|} from by ext ω; simp [S, hS_mean]]
  have hS_mem : MemLp S 2 P := hS_eq ▸
    (memLp_finsetSum' (Finset.range n) fun j _ ↦ hL2 (s + j)).const_smul (n : ℝ)⁻¹
  refine (meas_ge_le_variance_div_sq hS_mem hε).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hS_eq, variance_smul, IndepFun.variance_sum (fun j _ ↦ hL2 (s + j))
      fun i _ j _ hij ↦ hindep.indepFun (by omega),
    inv_pow, inv_mul_eq_div]

/-- **Lemma 0.1 (`wlln_non_stat`, `ℝ≥0∞` form)**: if `Y : ℕ → Ω → ℝ` are mutually
independent, zero-mean `L²` random variables with `sup_{k < n} 𝔼[Y_k^2] = o(n)`, then the
Cesàro averages `n⁻¹ ∑_{k < n} Y_k` converge to `0` in probability under `P`. -/
theorem wlln_non_stat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hL2 : ∀ k, MemLp (Y k) 2 P) (hmean : ∀ k, ∫ ω, Y k ω ∂P = 0)
    (ho : Tendsto (fun n : ℕ ↦ (⨆ k : Fin n, ∫ ω, Y k ω ^ 2 ∂P) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y k ω|})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using ho.div_const (ε ^ 2)))
    (Eventually.of_forall fun _ ↦ _root_.zero_le) (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hcheb := block_avg_chebyshev hindep hL2 hmean 0 n hε; simp only [zero_add] at hcheb
      have hsum : ∑ k ∈ Finset.range n, variance (Y k) P ≤
          (n : ℝ) * ⨆ i : Fin n, ∫ ω, Y i ω ^ 2 ∂P := by
        calc ∑ k ∈ Finset.range n, variance (Y k) P
            ≤ ∑ _k ∈ Finset.range n, ⨆ i : Fin n, ∫ ω, Y i ω ^ 2 ∂P := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [variance_of_integral_eq_zero (hL2 k).aemeasurable (hmean k)]
              exact le_ciSup (f := fun i : Fin n ↦ ∫ ω, Y i ω ^ 2 ∂P)
                (Set.finite_range _).bddAbove ⟨k, Finset.mem_range.mp hk⟩
          _ = (n : ℝ) * ⨆ i : Fin n, ∫ ω, Y i ω ^ 2 ∂P := by simp
      refine hcheb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        ((div_le_div_of_nonneg_right hsum (sq_nonneg _)).trans_eq
          (by field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'])) (sq_nonneg ε)))⟩)

/-- **Lemma 0.1 (`wlln_non_stat`, `P.real` form)**. -/
theorem wlln_non_stat_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hL2 : ∀ k, MemLp (Y k) 2 P) (hmean : ∀ k, ∫ ω, Y k ω ∂P = 0)
    (ho : Tendsto (fun n : ℕ ↦ (⨆ k : Fin n, ∫ ω, Y k ω ^ 2 ∂P) / (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y k ω|})
      atTop (𝓝 0) := by
  simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (by simp)).comp (wlln_non_stat hindep hL2 hmean ho hε)

/-- **Uniform-variance block Chebyshev bound**: for independent zero-mean `L²` variables with
uniform variance `≤ V`, the deviation probability of any shifted block average of length `n ≥ 1`
starting at `s` is at most `ENNReal.ofReal (V / (n * ε ^ 2))`, uniformly in `s`. -/
theorem wlln_uniform_var_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hL2 : ∀ k, MemLp (Y k) 2 P) (hmean : ∀ k, ∫ ω, Y k ω ∂P = 0)
    {V : ℝ} (hvar : ∀ k, variance (Y k) P ≤ V) (s : ℕ) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε : 0 < ε) :
    P {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Y (s + j) ω|} ≤
      ENNReal.ofReal (V / ((n : ℝ) * ε ^ 2)) := by
  refine (block_avg_chebyshev hindep hL2 hmean s n hε).trans (ENNReal.ofReal_le_ofReal ?_)
  have hsum : ∑ j ∈ Finset.range n, variance (Y (s + j)) P ≤ (n : ℝ) * V :=
    (Finset.sum_le_sum fun j _ ↦ hvar (s + j)).trans_eq (by simp)
  exact ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum (sq_nonneg _))
    (sq_nonneg ε)).trans_eq (by rw [div_div])).trans_eq
    (by field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'])

/-- **Uniform-variance block WLLN**: under uniform variance `≤ V`, shifted block averages
converge to `0` in probability uniformly over the starting index `s : ℕ`. -/
theorem wlln_uniform_var_shift_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hL2 : ∀ k, MemLp (Y k) 2 P) (hmean : ∀ k, ∫ ω, Y k ω ∂P = 0)
    {V : ℝ} (hvar : ∀ k, variance (Y k) P ≤ V) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ⨆ s : ℕ, P {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Y (s + j) ω|})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ _root_.zero_le) (eventually_atTop.mpr ⟨1, fun n hn ↦
      iSup_le fun s ↦ wlln_uniform_var_shift hindep hL2 hmean hvar s hn hε⟩)
  rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp (by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (Tendsto.atTop_mul_const
      (sq_pos_of_ne_zero hε.ne') tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
end NonstationaryWLLN

/-! ### False alarm rate and pre-change ARL bound (Lemma 2.2) -/

section FalseAlarmBound
/-- **Lemma 2.2 (`molloy_fa_ext`)**: under WS-boundedness `(𝒫₀, 𝒫₁)` by `(tP₀, tP₁)` with
`tP₀ ≪ tP₁` and `∀ P₀ ∈ 𝒫₀, P₀ ≪ tP₀`, for any pre-change sequence `P₀` taking values in `𝒫₀`
and any threshold `b > 0`, the CuSum rule satisfies `exp b ≤ ARL(P₀, τ)` and
`FAR(P₀, τ) ≤ exp (-b)`. -/
theorem molloy_fa_ext {𝒫₀ 𝒫₁ : Set (Measure ℝ)} {tP₀ tP₁ : Measure ℝ}
    (hws : IsWSBounded 𝒫₀ 𝒫₁ tP₀ tP₁) [IsProbabilityMeasure tP₀] [IsProbabilityMeasure tP₁]
    (ht_ac : tP₀ ≪ tP₁) (hP₀_ac : ∀ P₀ ∈ 𝒫₀, P₀ ≪ tP₀)
    (P₀ : ℕ → Measure ℝ) [∀ t, IsProbabilityMeasure (P₀ t)]
    (hP₀_mem : ∀ t, P₀ t ∈ 𝒫₀) {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal (Real.exp b) ≤ arl (preChangeMeasure P₀) (cusumRule tP₀ tP₁ b) ∧
      far P₀ (cusumRule tP₀ tP₁ b) ≤ ENNReal.ofReal (Real.exp (-b)) := by
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ llr tP₁ tP₀ (ω n); let P := preChangeMeasure P₀
  have h_exp_ae : ∀ n, (fun x ↦ Real.exp (llr tP₁ tP₀ x)) =ᵐ[P₀ n]
      fun x ↦ (tP₁.rnDeriv tP₀ x).toReal := fun n ↦
    (hP₀_ac (P₀ n) (hP₀_mem n)).ae_le (exp_llr_of_ac' tP₁ tP₀ ht_ac)
  have h_exp_int : ∀ n, Integrable (fun x ↦ Real.exp (llr tP₁ tP₀ x)) (P₀ n) ∧
      ∫ x, Real.exp (llr tP₁ tP₀ x) ∂(P₀ n) ≤ 1 := fun n ↦ by
    have h_rn : ∫⁻ x, tP₁.rnDeriv tP₀ x ∂(P₀ n) ≤ 1 :=
      let h := (isWSBounded_iff.mp hws).2.2.2 (P₀ n) (hP₀_mem n); h.1.trans_eq h.2
    have hne := (lt_of_le_of_lt h_rn ENNReal.one_lt_top).ne
    have hrn_i := integrable_toReal_of_lintegral_ne_top
      (Measure.measurable_rnDeriv tP₁ tP₀).aemeasurable hne
    refine ⟨hrn_i.congr (h_exp_ae n).symm, ?_⟩; rw [integral_congr_ae (h_exp_ae n)]
    have hof : ∫⁻ x, ENNReal.ofReal (tP₁.rnDeriv tP₀ x).toReal ∂(P₀ n) ≤ 1 :=
      (lintegral_congr_ae ((ae_lt_top (Measure.measurable_rnDeriv tP₁ tP₀) hne).mono
        fun _ hx ↦ ENNReal.ofReal_toReal hx.ne)).symm ▸ h_rn
    rw [← ofReal_integral_eq_lintegral_ofReal hrn_i
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg), ← ENNReal.ofReal_one] at hof
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hof
  have hZ_cond : ∀ n, P[fun ω ↦ Real.exp (Z n ω) | obsFiltration n] ≤ᵐ[P] 1 := fun n ↦ by
    have hce := condExp_comp_of_indep (P := P) (ℱ := obsFiltration)
      (fun k ↦ (measurable_obsFiltration_succ k).stronglyMeasurable)
      (fun k ↦ obsFiltration_def ▸
        (iIndepFun_preChangeMeasure P₀).indep_prefixFiltration measurable_pi_apply k)
      (fun x ↦ Real.exp (llr tP₁ tP₀ x))
      (Real.continuous_exp.measurable.comp (measurable_llr tP₁ tP₀)) n
    filter_upwards [hce] with ω hω
    change P[fun ω' ↦ Real.exp (Z n ω') | obsFiltration n] ω ≤ 1; rw [hω]
    have him := integral_map (μ := P) (φ := fun ω : ℕ → ℝ ↦ ω n)
      (f := fun x ↦ Real.exp (llr tP₁ tP₀ x)) (measurable_pi_apply n).aemeasurable
      (Real.continuous_exp.measurable.comp (measurable_llr tP₁ tP₀)).aestronglyMeasurable
    change ∫ ω : ℕ → ℝ, Real.exp (llr tP₁ tP₀ (ω n)) ∂P ≤ 1
    rw [← him, map_eval_preChangeMeasure]; exact (h_exp_int n).2
  have harl : ENNReal.ofReal (Real.exp b) ≤ arl P (cusumRule tP₀ tP₁ b) := by
    rw [arl_def, cusumRule_def]
    refine ofReal_exp_le_lintegral_cusumStoppingTime hb (fun n ↦
        ((measurable_llr tP₁ tP₀).comp (measurable_obsFiltration_succ n)).stronglyMeasurable)
      (fun n ↦ ?_) hZ_cond
    have hme : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (llr tP₁ tP₀ x))
        (P.map (fun ω : ℕ → ℝ ↦ ω n)) :=
      (Real.continuous_exp.measurable.comp (measurable_llr tP₁ tP₀)).aestronglyMeasurable
    have hi : Integrable (fun x : ℝ ↦ Real.exp (llr tP₁ tP₀ x))
        (P.map (fun ω : ℕ → ℝ ↦ ω n)) := by
      rw [map_eval_preChangeMeasure]; exact (h_exp_int n).1
    exact (integrable_map_measure hme (measurable_pi_apply n).aemeasurable).mp hi
  refine ⟨harl, ?_⟩; rw [far_def, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos b)]
  exact ENNReal.inv_le_inv.mpr harl
end FalseAlarmBound

/-! ### Shared KL chain-rule, Gaussian, independence, and layer-cake helpers -/

section SharedHelpers
/-- Chain rule for log-likelihood ratios along `μ ≪ ρ ≪ ν`. -/
theorem llr_chain_of_ac {μ ρ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] (hμρ : μ ≪ ρ) (hρν : ρ ≪ ν) :
    llr μ ν =ᵐ[μ] fun x ↦ llr μ ρ x + llr ρ ν x := by
  filter_upwards [hμρ.ae_le (μ.rnDeriv_mul_rnDeriv' hρν), Measure.rnDeriv_pos hμρ,
    hμρ.ae_le (μ.rnDeriv_lt_top ρ), hμρ.ae_le (Measure.rnDeriv_pos hρν),
    (hμρ.trans hρν).ae_le (ρ.rnDeriv_lt_top ν)] with x hx hp1 ht1 hp2 ht2
  rw [llr, llr, llr, show (μ.rnDeriv ν x).toReal = (μ.rnDeriv ρ x).toReal * (ρ.rnDeriv ν x).toReal
    from by rw [← hx, Pi.mul_apply, ENNReal.toReal_mul],
    Real.log_mul (ENNReal.toReal_pos hp1.ne' ht1.ne).ne' (ENNReal.toReal_pos hp2.ne' ht2.ne).ne']

private lemma gaussianReal_one_eq_withDensity (μ m : ℝ) :
    gaussianReal μ 1 = (gaussianReal m 1).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp ((μ - m) * x - (μ ^ 2 - m ^ 2) / 2))) := by
  rw [gaussianReal_of_var_ne_zero μ one_ne_zero, gaussianReal_of_var_ne_zero m one_ne_zero]
  have hm_f : Measurable fun x : ℝ ↦
      ENNReal.ofReal (Real.exp ((μ - m) * x - (μ ^ 2 - m ^ 2) / 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [← withDensity_mul volume (measurable_gaussianPDF m 1) hm_f]
  congr 1; ext x; simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m 1 x)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
  exact congrArg ENNReal.ofReal (congrArg _ (congrArg Real.exp (by ring)))

/-- Lebesgue-a.e. formula for `llr (gaussianReal μ 1) (gaussianReal m 1)`. -/
theorem llr_gaussianReal_one_ae_volume (μ m : ℝ) :
    llr (gaussianReal μ 1) (gaussianReal m 1) =ᵐ[volume]
      fun x ↦ (μ - m) * x - (μ ^ 2 - m ^ 2) / 2 := by
  have hm_f : Measurable fun x : ℝ ↦
      ENNReal.ofReal (Real.exp ((μ - m) * x - (μ ^ 2 - m ^ 2) / 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hrn : (gaussianReal μ 1).rnDeriv (gaussianReal m 1) =ᵐ[gaussianReal m 1]
      fun x ↦ ENNReal.ofReal (Real.exp ((μ - m) * x - (μ ^ 2 - m ^ 2) / 2)) := by
    conv_lhs => rw [gaussianReal_one_eq_withDensity μ m]
    exact Measure.rnDeriv_withDensity (gaussianReal m 1) hm_f
  filter_upwards [(gaussianReal_absolutelyContinuous' m one_ne_zero).ae_le hrn] with x hx
  rw [llr, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- Closed-form KL divergence between unit-variance Gaussians `gaussianReal μ 1` and
`gaussianReal m 1`. -/
theorem klDiv_gaussianReal_one (μ m : ℝ) :
    klDiv (gaussianReal μ 1) (gaussianReal m 1) = ENNReal.ofReal ((μ - m) ^ 2 / 2) := by
  have h_ae := (gaussianReal_absolutelyContinuous μ one_ne_zero).ae_le
    (llr_gaussianReal_one_ae_volume μ m)
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal μ 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h_lin : Integrable (fun x : ℝ ↦ (μ - m) * x - (μ ^ 2 - m ^ 2) / 2) (gaussianReal μ 1) :=
    (hid.const_mul (μ - m)).sub (integrable_const ((μ ^ 2 - m ^ 2) / 2))
  have h_int : Integrable (llr (gaussianReal μ 1) (gaussianReal m 1)) (gaussianReal μ 1) :=
    h_lin.congr (EventuallyEq.symm h_ae)
  rw [klDiv_of_ac_of_integrable ((gaussianReal_absolutelyContinuous μ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' m one_ne_zero)) h_int,
    probReal_univ, probReal_univ, add_sub_cancel_right, integral_congr_ae h_ae]
  congr 1; change ∫ x, (μ - m) * x - (μ ^ 2 - m ^ 2) / 2 ∂gaussianReal μ 1 = _
  rw [integral_sub (hid.const_mul (μ - m)) (integrable_const ((μ ^ 2 - m ^ 2) / 2)),
    integral_const_mul, integral_id_gaussianReal, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  ring

private lemma changePointMeasure_indep_split (P₀ P₁ : ℕ → Measure ℝ)
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)] (ν cut : ℕ) :
    Indep (⨆ i ∈ {i : ℕ | i < cut}, MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance)
      (⨆ i ∈ {i : ℕ | cut ≤ i}, MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance)
      (changePointMeasure P₀ P₁ ν) :=
  indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le)
    (iIndepFun_changePointMeasure P₀ P₁ ν).iIndep
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega)

private lemma obsFiltration_le_comap_lt (k : ℕ) :
    obsFiltration k ≤ ⨆ i ∈ {i : ℕ | i < k},
      MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance := by
  rw [obsFiltration_def, prefixFiltration_def]
  exact iSup₂_le fun i hi ↦ le_iSup₂_of_le i hi le_rfl

private lemma ennreal_le_mul_tsum_block {x : ℝ≥0∞} {m : ℕ} (hm : 1 ≤ m)
    (hx : x = ⊤ ∨ ∃ d : ℕ, x = d) :
    x ≤ (m : ℝ≥0∞) * ∑' t : ℕ, (if ((t * m : ℕ) : ℝ≥0∞) < x then (1 : ℝ≥0∞) else 0) := by
  rcases hx with rfl | ⟨d, rfl⟩
  · have hlt : ∀ t : ℕ, ((t * m : ℕ) : ℝ≥0∞) < ⊤ := fun _ ↦ ENNReal.natCast_lt_top _
    have hm_ne : (m : ℝ≥0∞) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    have h_tsum : ∑' t : ℕ, (if ((t * m : ℕ) : ℝ≥0∞) < ⊤ then (1 : ℝ≥0∞) else 0) = ⊤ := by
      have h1 : ∀ t : ℕ, (if ((t * m : ℕ) : ℝ≥0∞) < ⊤ then (1 : ℝ≥0∞) else 0) = 1 :=
        fun t ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hlt t) h
      simp_rw [h1]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [h_tsum, ENNReal.mul_top hm_ne]
  · let q : ℕ := (d + m - 1) / m
    have hd_le : d ≤ m * q := by
      have := Nat.div_add_mod (d + m - 1) m; have := Nat.mod_lt (d + m - 1) (by omega : 0 < m)
      dsimp [q]; omega
    have hlt_d : ∀ t ∈ Finset.range q, ((t * m : ℕ) : ℝ≥0∞) < d := fun t ht ↦ by
      have h1 : t * m + m ≤ m * q := by nlinarith [Finset.mem_range.mp ht]
      have h2 := Nat.mul_div_le (d + m - 1) m; dsimp [q] at *
      exact_mod_cast (by omega : t * m < d)
    refine (show (d : ℝ≥0∞) ≤ ((m * q : ℕ) : ℝ≥0∞) by exact_mod_cast hd_le).trans ?_
    rw [Nat.cast_mul, (show (q : ℝ≥0∞) = ∑ t ∈ Finset.range q,
      (if ((t * m : ℕ) : ℝ≥0∞) < d then (1 : ℝ≥0∞) else 0) from ((Finset.sum_congr rfl fun t ht ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (hlt_d t ht) h).trans (by simp)).symm)]
    exact mul_le_mul_of_nonneg_left (sum_le_tsum _) _root_.zero_le

/-- Layer-cake upper bound by blocks of size `m ≥ 1` for `ℕ∞`-valued measurable functions. -/
theorem ennreal_lintegral_le_mul_tsum_layer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) {m : ℕ} (hm : 1 ≤ m)
    (hnat : ∀ ω, f ω = ⊤ ∨ ∃ d : ℕ, f ω = d) :
    ∫⁻ ω, f ω ∂μ ≤ (m : ℝ≥0∞) * ∑' t : ℕ, μ {ω | ((t * m : ℕ) : ℝ≥0∞) < f ω} := by
  have hS : ∀ t : ℕ, MeasurableSet {ω | ((t * m : ℕ) : ℝ≥0∞) < f ω} :=
    fun _ ↦ hf measurableSet_Ioi
  have h_pt : ∀ ω, f ω ≤ (m : ℝ≥0∞) * ∑' t : ℕ,
      ({ω' | ((t * m : ℕ) : ℝ≥0∞) < f ω'}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦
    (ennreal_le_mul_tsum_block hm (hnat ω)).trans_eq
      (congrArg ((m : ℝ≥0∞) * ·) (tsum_congr fun t ↦
        (Set.indicator_apply {ω' | ((t * m : ℕ) : ℝ≥0∞) < f ω'}
          (fun _ ↦ (1 : ℝ≥0∞)) ω).symm))
  refine (lintegral_mono h_pt).trans_eq ?_
  rw [lintegral_const_mul _ (Measurable.tsum fun t ↦ measurable_const.indicator (hS t)),
    lintegral_tsum fun t ↦ (measurable_const.indicator (hS t)).aemeasurable]
  congr 1; exact tsum_congr fun t ↦ by rw [lintegral_indicator (hS t), setLIntegral_one]
end SharedHelpers

/-! ### Case 1 Erratum: Counterexample to literal Lemma 2.1 -/

section Counterexample
private noncomputable def ceEps (t : ℕ) : ℝ := 1 / (4 * Real.sqrt (t + 1))
private noncomputable def ceMeanShift (t : ℕ) : ℝ := 2 / ceEps t
private noncomputable def ceDensity (t : ℕ) (x : ℝ) : ℝ :=
  (Set.Icc (-1 : ℝ) 0).indicator (fun _ ↦ 1 - ceEps t) x +
    (Set.Icc (ceMeanShift t) (ceMeanShift t + 1)).indicator (fun _ ↦ ceEps t) x
private noncomputable def ceMeasure (t : ℕ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (ceDensity t x))

private lemma ceEps_pos (t : ℕ) : 0 < ceEps t := by dsimp [ceEps]; positivity
private lemma ceEps_le_quarter (t : ℕ) : ceEps t ≤ 1 / 4 :=
  one_div_le_one_div_of_le (by norm_num) (by
    have := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos t : (1 : ℝ) ≤ t + 1); linarith)
private lemma eight_le_ceMeanShift (t : ℕ) : 8 ≤ ceMeanShift t :=
  (le_div_iff₀ (ceEps_pos t)).mpr (by linarith [ceEps_le_quarter t])
private lemma ceIntervals_disjoint (t : ℕ) :
    Disjoint (Set.Icc (-1 : ℝ) 0) (Set.Icc (ceMeanShift t) (ceMeanShift t + 1)) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1, eight_le_ceMeanShift t]
private lemma ceDensity_nonneg (t : ℕ) (x : ℝ) : 0 ≤ ceDensity t x :=
  add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by linarith [ceEps_le_quarter t]) x)
    (Set.indicator_nonneg (fun _ _ ↦ (ceEps_pos t).le) x)
private lemma measurable_ceDensity (t : ℕ) : Measurable (ceDensity t) :=
  (measurable_const.indicator measurableSet_Icc).add (measurable_const.indicator measurableSet_Icc)

private lemma ceMeasure_ae_mem_union (t : ℕ) : ∀ᵐ x ∂ceMeasure t,
    x ∈ Set.Icc (-1 : ℝ) 0 ∪ Set.Icc (ceMeanShift t) (ceMeanShift t + 1) := by
  have hm := ((measurableSet_Icc (a := (-1 : ℝ)) (b := 0)).union
    (measurableSet_Icc (a := ceMeanShift t) (b := ceMeanShift t + 1))).compl
  rw [ae_iff]; change (ceMeasure t) _ᶜ = 0; rw [ceMeasure, withDensity_apply _ hm]
  exact setLIntegral_eq_zero hm fun x hx ↦ by
    have h1 : x ∉ Set.Icc (-1 : ℝ) 0 := fun h ↦ hx (Or.inl h)
    have h2 : x ∉ Set.Icc (ceMeanShift t) (ceMeanShift t + 1) := fun h ↦ hx (Or.inr h)
    have hd0 : ceDensity t x = 0 := by simp [ceDensity, h1, h2]
    simp [hd0]

private lemma ceMeasure_integral_eq {t : ℕ} {g : ℝ → ℝ}
    (hg1 : IntegrableOn g (Set.Icc (-1 : ℝ) 0) volume)
    (hg2 : IntegrableOn g (Set.Icc (ceMeanShift t) (ceMeanShift t + 1)) volume) :
    Integrable g (ceMeasure t) ∧ ∫ x, g x ∂ceMeasure t =
      (1 - ceEps t) * (∫ x in Set.Icc (-1 : ℝ) 0, g x) +
        ceEps t * (∫ x in Set.Icc (ceMeanShift t) (ceMeanShift t + 1), g x) := by
  let φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (ceDensity t x)
  have hφ_m : Measurable φ := ENNReal.measurable_ofReal.comp (measurable_ceDensity t)
  have hφ_lt : ∀ᵐ x ∂volume, φ x < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hprod : (fun x ↦ (φ x).toReal • g x) =
      (Set.Icc (-1 : ℝ) 0).indicator (fun x ↦ (1 - ceEps t) * g x) +
        (Set.Icc (ceMeanShift t) (ceMeanShift t + 1)).indicator (fun x ↦ ceEps t * g x) := by
    ext x; rw [smul_eq_mul, ENNReal.toReal_ofReal (ceDensity_nonneg t x)]
    by_cases h1 : x ∈ Set.Icc (-1 : ℝ) 0
    · simp [ceDensity, h1, Set.disjoint_left.mp (ceIntervals_disjoint t) h1]
    · by_cases h2 : x ∈ Set.Icc (ceMeanShift t) (ceMeanShift t + 1) <;> simp [ceDensity, h1, h2]
  have hi1 := (integrable_indicator_iff measurableSet_Icc).mpr (hg1.const_mul (1 - ceEps t))
  have hi2 := (integrable_indicator_iff measurableSet_Icc).mpr (hg2.const_mul (ceEps t))
  refine ⟨by
    change Integrable g (volume.withDensity φ)
    rw [integrable_withDensity_iff_integrable_smul' hφ_m hφ_lt, hprod]; exact hi1.add hi2, ?_⟩
  change ∫ x, g x ∂(volume.withDensity φ) = _
  rw [integral_withDensity_eq_integral_toReal_smul hφ_m hφ_lt, hprod, Pi.add_def,
    integral_add hi1 hi2, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc, integral_const_mul, integral_const_mul]

private lemma isProbabilityMeasure_ceMeasure (t : ℕ) : IsProbabilityMeasure (ceMeasure t) := by
  have h := ceMeasure_integral_eq (t := t) (g := fun _ ↦ (1 : ℝ))
    continuousOn_const.integrableOn_Icc continuousOn_const.integrableOn_Icc
  have h1 : ∫ x, (1 : ℝ) ∂ceMeasure t = 1 := by
    rw [h.2, setIntegral_const, setIntegral_const]
    simp [measureReal_def, Real.volume_Icc]
  exact ⟨by simpa [h1] using
    (ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun _ ↦ zero_le_one)).symm⟩

private lemma ceMeasure_klDiv_ne_top (t : ℕ) (μ : ℝ) :
    klDiv (ceMeasure t) (gaussianReal μ 1) ≠ ⊤ := by
  let _ : IsProbabilityMeasure (ceMeasure t) := isProbabilityMeasure_ceMeasure t
  have h_ac_vol : ceMeasure t ≪ volume := withDensity_absolutelyContinuous _ _
  refine klDiv_ne_top (h_ac_vol.trans (gaussianReal_absolutelyContinuous' μ one_ne_zero)) ?_
  have hm_d : Measurable (fun x : ℝ ↦ ENNReal.ofReal (ceDensity t x)) :=
    ENNReal.measurable_ofReal.comp (measurable_ceDensity t)
  have hrn : (ceMeasure t).rnDeriv (gaussianReal μ 1) =ᵐ[ceMeasure t]
      fun x ↦ ENNReal.ofReal (ceDensity t x) / gaussianPDF μ 1 x := by
    filter_upwards [(h_ac_vol.trans (gaussianReal_absolutelyContinuous' μ one_ne_zero)).ae_le
        (Measure.rnDeriv_eq_div h_ac_vol (gaussianReal_absolutelyContinuous μ one_ne_zero)),
      h_ac_vol.ae_le (Measure.rnDeriv_withDensity volume hm_d),
      h_ac_vol.ae_le (rnDeriv_gaussianReal μ 1)] with x hx hx1 hx2
    dsimp only [ceMeasure] at hx ⊢
    rw [hx, hx1, hx2]
  refine Integrable.of_bound (measurable_llr _ _).aestronglyMeasurable
    (|Real.log (ceEps t)| + |Real.log (Real.sqrt (2 * Real.pi))| +
      (ceMeanShift t + 1 + |μ|) ^ 2 / 2 + 1) ?_
  filter_upwards [hrn, ceMeasure_ae_mem_union t] with x hrx hx_mem
  rw [Real.norm_eq_abs, llr, hrx, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (ceDensity_nonneg t x), toReal_gaussianPDF]
  have hd_val : ceDensity t x = 1 - ceEps t ∨ ceDensity t x = ceEps t := hx_mem.elim
    (fun h1 ↦ Or.inl (by simp [ceDensity, h1, Set.disjoint_left.mp (ceIntervals_disjoint t) h1]))
    (fun h2 ↦ Or.inr (by simp [ceDensity, h2, Set.disjoint_right.mp (ceIntervals_disjoint t) h2]))
  have hε4 := ceEps_le_quarter t; have hε0 := ceEps_pos t
  have hd_ge : ceEps t ≤ ceDensity t x := hd_val.elim (fun h ↦ by linarith) (fun h ↦ h.ge)
  have hd_le : ceDensity t x ≤ 1 := hd_val.elim (fun h ↦ by linarith) (fun h ↦ by linarith)
  have hd_pos : 0 < ceDensity t x := hε0.trans_le hd_ge
  rw [Real.log_div hd_pos.ne' (gaussianPDFReal_pos μ 1 x one_ne_zero).ne']
  have hlog_d : |Real.log (ceDensity t x)| ≤ |Real.log (ceEps t)| := by
    rw [abs_le]; have := Real.log_le_log hε0 hd_ge; have := Real.log_nonpos hd_pos.le hd_le
    constructor <;> linarith [neg_abs_le (Real.log (ceEps t)), abs_nonneg (Real.log (ceEps t))]
  have hlog_g : |Real.log (gaussianPDFReal μ 1 x)| ≤
      |Real.log (Real.sqrt (2 * Real.pi))| + (ceMeanShift t + 1 + |μ|) ^ 2 / 2 := by
    have h8 := eight_le_ceMeanShift t
    have hx_le : |x| ≤ ceMeanShift t + 1 := abs_le.mpr (hx_mem.elim
      (fun h1 ↦ ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (fun h2 ↦ ⟨by linarith [h2.1], by linarith [h2.2]⟩))
    have hsq : (x - μ) ^ 2 ≤ (ceMeanShift t + 1 + |μ|) ^ 2 :=
      sq_abs (x - μ) ▸ pow_le_pow_left₀ (abs_nonneg _) ((abs_sub x μ).trans (by linarith)) 2
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    calc |Real.log ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / 2))|
        = |-Real.log (Real.sqrt (2 * Real.pi)) + -(x - μ) ^ 2 / 2| := by
            rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
              (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
      _ ≤ |-Real.log (Real.sqrt (2 * Real.pi))| + |-(x - μ) ^ 2 / 2| := abs_add_le _ _
      _ = |Real.log (Real.sqrt (2 * Real.pi))| + (x - μ) ^ 2 / 2 := by
            rw [abs_neg, neg_div, abs_neg,
              abs_of_nonneg (by positivity : 0 ≤ (x - μ) ^ 2 / 2)]
      _ ≤ |Real.log (Real.sqrt (2 * Real.pi))| + (ceMeanShift t + 1 + |μ|) ^ 2 / 2 := by gcongr
  exact (abs_sub _ _).trans (by linarith)

/-- **Case 1 Erratum (`molloy_delay_ext_counterexample`)**: WS-boundedness together with the
paper's unshifted variance growth assumption `sup_{t < n} Var^{P_{1,t}}(ln L) = o(n)` does NOT
prevent `WADD = ∞` for CuSum at every threshold `b > 0`. -/
theorem molloy_delay_ext_counterexample :
    ∃ (𝒫₀ 𝒫₁ : Set (Measure ℝ)) (tP₀ tP₁ : Measure ℝ) (P₀ P₁ : ℕ → Measure ℝ),
      IsProbabilityMeasure tP₀ ∧ IsProbabilityMeasure tP₁ ∧
      (∀ P ∈ 𝒫₀, IsProbabilityMeasure P) ∧ (∀ P ∈ 𝒫₁, IsProbabilityMeasure P) ∧
      IsWSBounded 𝒫₀ 𝒫₁ tP₀ tP₁ ∧ tP₀ ≪ tP₁ ∧ (∀ P ∈ 𝒫₀, P ≪ tP₀) ∧
      tP₀ ≪ volume ∧ tP₁ ≪ volume ∧ (∀ P ∈ 𝒫₀, P ≪ volume) ∧ (∀ P ∈ 𝒫₁, P ≪ volume) ∧
      0 < (klDiv tP₁ tP₀).toReal ∧ klDiv tP₁ tP₀ ≠ ⊤ ∧
      (∀ t, P₀ t ∈ 𝒫₀) ∧ (∀ t, P₁ t ∈ 𝒫₁) ∧ (∀ t, MemLp (llr tP₁ tP₀) 2 (P₁ t)) ∧
      Tendsto (fun n : ℕ ↦ (⨆ t : Fin n, variance (llr tP₁ tP₀) (P₁ t)) / (n : ℝ))
        atTop (𝓝 0) ∧ (∀ b : ℝ, 0 < b → wadd P₀ P₁ (cusumRule tP₀ tP₁ b) = ⊤) := by
  let tP₀ : Measure ℝ := gaussianReal 0 1; let tP₁ : Measure ℝ := gaussianReal 1 1
  let P₀ : ℕ → Measure ℝ := fun _ ↦ tP₀; let P₁ : ℕ → Measure ℝ := ceMeasure
  let 𝒫₀ : Set (Measure ℝ) := {tP₀}; let 𝒫₁ : Set (Measure ℝ) := Set.range P₁ ∪ {tP₁}
  have ht01 := (gaussianReal_absolutelyContinuous 0 one_ne_zero).trans
    (gaussianReal_absolutelyContinuous' 1 one_ne_zero)
  have ht10 := (gaussianReal_absolutelyContinuous 1 one_ne_zero).trans
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hkl_val : klDiv tP₁ tP₀ = ENNReal.ofReal (1 / 2) := by
    simpa [tP₀, tP₁] using klDiv_gaussianReal_one 1 0
  have hkl_ne_top : klDiv tP₁ tP₀ ≠ ⊤ := hkl_val ▸ ENNReal.ofReal_ne_top
  have hllr_ae : llr tP₁ tP₀ =ᵐ[volume] fun x ↦ x - 1 / 2 := by
    simpa [tP₀, tP₁] using llr_gaussianReal_one_ae_volume 1 0
  have h_ae : ∀ t, llr tP₁ tP₀ =ᵐ[P₁ t] fun x ↦ x - 1 / 2 :=
    fun _ ↦ (withDensity_absolutelyContinuous _ _).ae_le hllr_ae
  have hprob_P₁ := isProbabilityMeasure_ceMeasure
  have hm_mul : ∀ t, ceEps t * ceMeanShift t = 2 := fun t ↦ mul_div_cancel₀ 2 (ceEps_pos t).ne'
  have hP₁_mem : ∀ t, Integrable (fun x : ℝ ↦ x) (P₁ t) ∧ ∫ x, x ∂P₁ t = 3 / 2 + ceEps t := by
    intro t
    have h := ceMeasure_integral_eq (t := t) (g := fun x : ℝ ↦ x)
      continuousOn_id.integrableOn_Icc continuousOn_id.integrableOn_Icc
    refine ⟨h.1, ?_⟩
    rw [h.2, show ∫ x in Set.Icc (-1 : ℝ) 0, x = -1 / 2 by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
          integral_id]; norm_num,
      show ∫ x in Set.Icc (ceMeanShift t) (ceMeanShift t + 1), x = ceMeanShift t + 1 / 2 by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
          integral_id]; ring, mul_add, hm_mul]; ring
  have hws : IsWSBounded 𝒫₀ 𝒫₁ tP₀ tP₁ := by
    rw [isWSBounded_iff]
    refine ⟨Set.mem_singleton tP₀, Or.inr (Set.mem_singleton tP₁), fun P hP ↦ ?_, fun P hP ↦ ?_⟩
    · rcases hP with ⟨t, rfl⟩ | hP
      · have hne0 := ceMeasure_klDiv_ne_top t 0; have hne1 := ceMeasure_klDiv_ne_top t 1
        obtain ⟨h_ac0, _⟩ := klDiv_ne_top_iff.mp hne0
        obtain ⟨h_ac1, h_int1⟩ := klDiv_ne_top_iff.mp hne1
        refine ⟨hne0, hne1, ?_⟩
        rw [← ENNReal.ofReal_toReal hkl_ne_top, ← ENNReal.ofReal_toReal hne1,
          ← ENNReal.ofReal_toReal hne0, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [toReal_klDiv_of_measure_eq h_ac0 (by simp), toReal_klDiv_of_measure_eq h_ac1 (by simp),
          integral_congr_ae (llr_chain_of_ac h_ac1 ht10), integral_add h_int1
            (((hP₁_mem t).1.sub (integrable_const _)).congr (h_ae t).symm),
          hkl_val, ENNReal.toReal_ofReal (by norm_num)]
        have h_drift : 1 / 2 ≤ ∫ x, llr tP₁ tP₀ x ∂P₁ t := by
          rw [integral_congr_ae (h_ae t), integral_sub (hP₁_mem t).1 (integrable_const _),
            (hP₁_mem t).2, integral_const, probReal_univ, smul_eq_mul, one_mul]
          linarith [ceEps_pos t]
        linarith
      · rw [Set.mem_singleton_iff.mp hP, klDiv_self]; exact ⟨hkl_ne_top, by simp, by simp⟩
    · rw [Set.mem_singleton_iff.mp hP]
      exact ⟨le_rfl, (Measure.lintegral_rnDeriv ht10).trans measure_univ⟩
  have hP₁_L2 : ∀ t, MemLp (llr tP₁ tP₀) 2 (P₁ t) := fun t ↦ by
    let _ : IsProbabilityMeasure (P₁ t) := hprob_P₁ t
    refine MemLp.ae_eq (h_ae t).symm (memLp_of_bounded (a := -3 / 2) (b := ceMeanShift t + 1 / 2)
      ?_ (by fun_prop : Measurable fun x : ℝ ↦ x - 1 / 2).aestronglyMeasurable 2)
    filter_upwards [ceMeasure_ae_mem_union t] with x hx; have h8 := eight_le_ceMeanShift t
    exact hx.elim (fun h1 ↦ ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      fun h2 ↦ ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hP₁_var_le : ∀ t, variance (llr tP₁ tP₀) (P₁ t) ≤ 6 + 16 * Real.sqrt (t + 1) := fun t ↦ by
    rw [variance_congr (h_ae t), variance_sub_const measurable_id'.aestronglyMeasurable]
    refine (variance_le_expectation_sq measurable_id.aestronglyMeasurable).trans ?_
    change ∫ x, x ^ 2 ∂P₁ t ≤ _
    rw [(ceMeasure_integral_eq (continuousOn_pow 2).integrableOn_Icc
      (continuousOn_pow 2).integrableOn_Icc (t := t)).2]
    have h2m : 2 * ceMeanShift t = 16 * Real.sqrt (t + 1) := by
      dsimp [ceMeanShift, ceEps]
      field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < t + 1)).ne']; ring
    have hi1 : ∫ x in Set.Icc (-1 : ℝ) 0, x ^ 2 ≤ 1 :=
      (setIntegral_mono_on (g := fun _ ↦ (1 : ℝ)) (continuousOn_pow 2).integrableOn_Icc
        continuousOn_const.integrableOn_Icc measurableSet_Icc
        fun x hx ↦ by simpa using sq_le_sq' hx.1 (by linarith [hx.2])).trans_eq
        (by simp [measureReal_def, Real.volume_Icc])
    have hi2 : ∫ x in Set.Icc (ceMeanShift t) (ceMeanShift t + 1), x ^ 2 ≤
        (ceMeanShift t + 1) ^ 2 :=
      (setIntegral_mono_on (g := fun _ ↦ (ceMeanShift t + 1) ^ 2)
        (continuousOn_pow 2).integrableOn_Icc continuousOn_const.integrableOn_Icc
        measurableSet_Icc
        fun x hx ↦ sq_le_sq' (by linarith [hx.1, eight_le_ceMeanShift t]) hx.2).trans_eq
        (by simp [measureReal_def, Real.volume_Icc])
    have h_sum := add_le_add
      (mul_le_mul_of_nonneg_left hi1 (by linarith [ceEps_le_quarter t] : 0 ≤ 1 - ceEps t))
      (mul_le_mul_of_nonneg_left hi2 (ceEps_pos t).le)
    have h_id : (1 - ceEps t) * 1 + ceEps t * (ceMeanShift t + 1) ^ 2 =
        1 + (ceEps t * ceMeanShift t) * ceMeanShift t + 2 * (ceEps t * ceMeanShift t) := by ring
    rw [h_id, hm_mul] at h_sum; linarith
  have h_sqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ (le_max_left b 0).trans <|
        Real.le_sqrt_of_sq_le <| (Nat.le_ceil _).trans (by exact_mod_cast hn)⟩
  have ho_var : Tendsto (fun n : ℕ ↦ (⨆ t : Fin n, variance (llr tP₁ tP₀) (P₁ t)) / (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (22 : ℝ))).div_atTop h_sqrt_top)
      (eventually_atTop.mpr ⟨1, fun n _ ↦
        div_nonneg (Real.iSup_nonneg fun _ ↦ variance_nonneg _ _) (Nat.cast_nonneg n)⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have h1sq : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        refine (div_le_div_of_nonneg_right (ciSup_le fun t : Fin n ↦
          (hP₁_var_le t.1).trans (show 6 + 16 * Real.sqrt (t.1 + 1) ≤ 22 * Real.sqrt n by
            linarith [Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_of_lt t.isLt :
              ((t.1 : ℕ) + 1 : ℝ) ≤ n)])) hn_pos.le).trans_eq ?_
        field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        nlinarith [Real.mul_self_sqrt hn_pos.le]⟩)
  refine ⟨𝒫₀, 𝒫₁, tP₀, tP₁, P₀, P₁, inferInstance, inferInstance,
    fun P hP ↦ (Set.mem_singleton_iff.mp hP) ▸ inferInstance,
    fun P hP ↦ hP.elim (fun ⟨t, ht⟩ ↦ ht ▸ hprob_P₁ t)
      fun hP ↦ (Set.mem_singleton_iff.mp hP) ▸ inferInstance, hws, ht01,
    fun P hP ↦ (Set.mem_singleton_iff.mp hP).symm ▸ Measure.AbsolutelyContinuous.rfl,
    gaussianReal_absolutelyContinuous 0 one_ne_zero,
    gaussianReal_absolutelyContinuous 1 one_ne_zero,
    fun P hP ↦ (Set.mem_singleton_iff.mp hP) ▸ gaussianReal_absolutelyContinuous 0 one_ne_zero,
    fun P hP ↦ hP.elim (fun ⟨_, ht⟩ ↦ ht ▸ withDensity_absolutelyContinuous _ _)
      fun hP ↦ (Set.mem_singleton_iff.mp hP) ▸ gaussianReal_absolutelyContinuous 1 one_ne_zero,
    by rw [hkl_val, ENNReal.toReal_ofReal (by norm_num)]; norm_num, hkl_ne_top,
    fun _ ↦ Set.mem_singleton tP₀, fun t ↦ Or.inl ⟨t, rfl⟩, hP₁_L2, ho_var, fun b hb ↦ ?_⟩
  have h_all_N : ∀ N : ℕ, (N : ℝ≥0∞) ≤ wadd P₀ P₁ (cusumRule tP₀ tP₁ b) := fun N ↦ by
    let M : ℕ := max (2 * N) 1; let ν : ℕ := (4 * M) ^ 2 + 1
    let P : Measure (ℕ → ℝ) := changePointMeasure P₀ P₁ ν
    let A : Set (ℕ → ℝ) := {ω | ∀ k < ν - 1, llr tP₁ tP₀ (ω k) ≤ 0}
    let B : Set (ℕ → ℝ) := {ω | ∀ j < M, llr tP₁ tP₀ (ω (ν - 1 + j)) ≤ 0}
    have hA_meas : MeasurableSet[obsFiltration (ν - 1)] A :=
      (show A = ⋂ k ∈ Finset.range (ν - 1), {ω : ℕ → ℝ | llr tP₁ tP₀ (ω k) ≤ 0} by ext; simp [A]) ▸
        Finset.measurableSet_biInter _ fun _ hk ↦ ((measurable_llr tP₁ tP₀).comp
          (measurable_obsFiltration_of_lt (Finset.mem_range.mp hk))) measurableSet_Iic
    have hB_m : MeasurableSet[⨆ i ∈ {i : ℕ | ν - 1 ≤ i},
        MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance] B :=
      (show B = ⋂ j ∈ Finset.range M, {ω : ℕ → ℝ | llr tP₁ tP₀ (ω (ν - 1 + j)) ≤ 0} by
        ext; simp [B]) ▸ Finset.measurableSet_biInter _ fun j _ ↦ ((measurable_llr tP₁ tP₀).comp
          ((comap_measurable _).mono (le_iSup₂_of_le (ν - 1 + j) (Nat.le_add_right _ _) le_rfl)
            le_rfl)) measurableSet_Iic
    have hB_meas : MeasurableSet B := iSup₂_le (fun i _ ↦ (measurable_pi_apply i).comap_le) B hB_m
    have hAB_indep : P (A ∩ B) = P A * P B :=
      ((changePointMeasure_indep_split P₀ P₁ ν (ν - 1)).indepSet_of_measurableSet
        (obsFiltration_le_comap_lt (ν - 1) A hA_meas) hB_m).measure_inter_eq_mul
    have hA_prob : P A ≠ 0 := by
      dsimp only [P]
      rw [show A = ⋂ k ∈ Finset.range (ν - 1),
          (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' (llr tP₁ tP₀ ⁻¹' Set.Iic (0 : ℝ)) by ext; simp [A],
        (iIndepFun_changePointMeasure P₀ P₁ ν).meas_biInter (S := Finset.range (ν - 1))
          (fun _ _ ↦ ⟨_, (measurable_llr tP₁ tP₀) measurableSet_Iic, rfl⟩),
        Finset.prod_ne_zero_iff]
      intro k hk
      rw [← Measure.map_apply (measurable_pi_apply k)
          ((measurable_llr tP₁ tP₀) measurableSet_Iic), map_eval_changePointMeasure,
        ite_eq_left_iff.mpr (by have := Finset.mem_range.mp hk; omega)]
      have hm_eq : (gaussianReal 0 1) (llr tP₁ tP₀ ⁻¹' Set.Iic (0 : ℝ)) =
          (gaussianReal 0 1) (Set.Iic (1 / 2 : ℝ)) := measure_congr (by
        filter_upwards [(gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le hllr_ae]
          with x hx
        simp only [Set.mem_preimage, Set.mem_Iic, hx]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
      rw [hm_eq]
      exact fun h0 ↦ (by rw [Real.volume_Icc]; simp : volume (Set.Icc (0 : ℝ) (1 / 2)) ≠ 0)
        ((gaussianReal_absolutelyContinuous' 0 one_ne_zero) (measure_mono_null (fun _ h ↦ h.2) h0))
    have hP_pos_le : ∀ j, P {ω | 0 < llr tP₁ tP₀ (ω (ν - 1 + j))} ≤
        ENNReal.ofReal (1 / (16 * (M : ℝ))) := fun j ↦ by
      have h_eq_P : P {ω | 0 < llr tP₁ tP₀ (ω (ν - 1 + j))} =
          P₁ (ν - 1 + j) {x : ℝ | 0 < llr tP₁ tP₀ x} := by
        have hmp := Measure.map_apply (μ := changePointMeasure P₀ P₁ ν)
          (measurable_pi_apply (ν - 1 + j))
          ((measurable_llr tP₁ tP₀) (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))))
        rw [map_eval_changePointMeasure, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hmp
        exact hmp.symm
      rw [h_eq_P]
      refine (measure_mono_ae <| by
        filter_upwards [h_ae (ν - 1 + j), ceMeasure_ae_mem_union (ν - 1 + j)] with x hl hm hgt
        exact hm.elim (fun h1 ↦ absurd (show 0 < llr tP₁ tP₀ x from hgt) (by linarith [h1.2, hl]))
          id).trans ?_
      rw [show P₁ (ν - 1 + j) (Set.Icc (ceMeanShift (ν - 1 + j)) (ceMeanShift (ν - 1 + j) + 1)) =
          ENNReal.ofReal (ceEps (ν - 1 + j)) by
        rw [show P₁ (ν - 1 + j) = ceMeasure (ν - 1 + j) from rfl, ceMeasure,
          withDensity_apply _ measurableSet_Icc, setLIntegral_congr_fun measurableSet_Icc
            (g := fun _ ↦ ENNReal.ofReal (ceEps (ν - 1 + j)))
            (fun _ hx ↦ by
              simp [ceDensity, hx, Set.disjoint_right.mp (ceIntervals_disjoint _) hx]),
          setLIntegral_const, Real.volume_Icc,
          show ceMeanShift (ν - 1 + j) + 1 - ceMeanShift (ν - 1 + j) = 1 by ring,
          ENNReal.ofReal_one, mul_one]]
      exact ENNReal.ofReal_le_ofReal <| one_div_le_one_div_of_le (by positivity) <| by
        have h4M : 4 * (M : ℝ) ≤ Real.sqrt ((ν - 1 + j : ℕ) + 1) :=
          Real.le_sqrt_of_sq_le (by norm_cast; dsimp [ν]; nlinarith); linarith
    have hB_prob : (1 / 2 : ℝ≥0∞) ≤ P B := by
      have hBc_le : P Bᶜ ≤ 1 / 2 := by
        rw [show Bᶜ = ⋃ j ∈ Finset.range M, {ω : ℕ → ℝ | 0 < llr tP₁ tP₀ (ω (ν - 1 + j))} by
          ext; simp [B, not_le]]
        refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
          hP_pos_le j).trans ?_)
        have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast M,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg M),
          show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp [ENNReal.ofReal_inv_of_pos]]
        exact ENNReal.ofReal_le_ofReal (by field_simp [hM_pos.ne']; norm_num)
      have hsum_B : P Bᶜ + P B = 1 := by
        rw [← measure_union disjoint_compl_left hB_meas, Set.compl_union_self, measure_univ]
      have h1 : (1 : ℝ≥0∞) ≤ 1 / 2 + P B := calc
        (1 : ℝ≥0∞) = P Bᶜ + P B := hsum_B.symm
        _ ≤ 1 / 2 + P B := add_le_add hBc_le le_rfl
      exact (show (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 by norm_num).trans_le (tsub_le_iff_left.mpr h1)
    have hdelay_AB : ∀ ω ∈ A ∩ B, (M : ℝ≥0∞) ≤ postChangeDelay ν (cusumRule tP₀ tP₁ b) ω := by
      intro ω ⟨hωA, hωB⟩
      have hW_zero : ∀ k ≤ ν - 1 + M, cusumStat tP₀ tP₁ k ω = 0 := fun k hk ↦ by
        induction k with | zero => simp | succ m ih =>
          rw [cusumStat_succ, ih (Nat.le_of_succ_le hk), zero_add, max_eq_right
            (if hm_pre : m < ν - 1 then hωA m hm_pre else by
              simpa [show ν - 1 + (m - (ν - 1)) = m by omega] using
                hωB (m - (ν - 1)) (by omega))]
      cases hτ : cusumRule tP₀ tP₁ b ω with | top => simp [hτ] | coe k =>
        rw [postChangeDelay_coe hτ]; norm_cast; by_contra hle
        have hle' : cusumRule tP₀ tP₁ b ω ≤ ((ν - 1 + M : ℕ) : WithTop ℕ) :=
          hτ ▸ Nat.cast_le.mpr (by omega)
        rw [cusumRule_def, cusumStoppingTime_le_iff] at hle'
        obtain ⟨m, hm, hge⟩ := hle'; rw [← cusumStat_def] at hge; linarith [hW_zero m hm, hb]
    have h_int_ge : (M : ℝ≥0∞) * (1 / 2) * P A ≤
        ∫⁻ ω in A, postChangeDelay ν (cusumRule tP₀ tP₁ b) ω ∂P :=
      ((show (M : ℝ≥0∞) * (1 / 2) * P A ≤ (M : ℝ≥0∞) * P B * P A by gcongr).trans_eq
        (show (M : ℝ≥0∞) * P B * P A = ∫⁻ _ in A ∩ B, (M : ℝ≥0∞) ∂P by
          rw [setLIntegral_const, hAB_indep]; ring)).trans ((lintegral_mono_ae
          (ae_restrict_of_forall_mem ((obsFiltration.le _ A hA_meas).inter hB_meas)
            hdelay_AB)).trans (lintegral_mono_set Set.inter_subset_left))
    have hN_eq : (N : ℝ≥0∞) = ((2 * N : ℕ) : ℝ≥0∞) * (1 / 2) := calc
      (N : ℝ≥0∞) = (N : ℝ≥0∞) * (2 * 2⁻¹) := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      _ = ((2 * N : ℕ) : ℝ≥0∞) * (1 / 2) := by push_cast; rw [one_div]; ring
    exact (hN_eq.trans_le (by gcongr; exact_mod_cast (le_max_left (2 * N) 1 : 2 * N ≤ M))).trans
      (((ENNReal.le_div_iff_mul_le (Or.inl hA_prob) (Or.inl (measure_ne_top P A))).mpr
        h_int_ge).trans ((div_setLIntegral_le_condDelayEssSup hA_meas hA_prob).trans
          (condDelayEssSup_le_wadd P₀ P₁ (by dsimp [ν]; omega) _)))
  by_contra hlt; obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt; exact not_le_of_gt hN (h_all_N N)
end Counterexample

/-! ### Repaired post-change delay upper bound (Lemma 2.1) -/

section RepairedDelayBound
private lemma ws_drift_ge_klDiv {𝒫₀ 𝒫₁ : Set (Measure ℝ)} {tP₀ tP₁ P₁ : Measure ℝ}
    (hws : IsWSBounded 𝒫₀ 𝒫₁ tP₀ tP₁) [IsProbabilityMeasure tP₀] [IsProbabilityMeasure tP₁]
    (hkl_ne : klDiv tP₁ tP₀ ≠ ⊤) (hP₁ : P₁ ∈ 𝒫₁) [IsProbabilityMeasure P₁]
    (hL2 : MemLp (llr tP₁ tP₀) 2 P₁) :
    (klDiv tP₁ tP₀).toReal ≤ ∫ x, llr tP₁ tP₀ x ∂P₁ := by
  obtain ⟨hne0, hne1, hsum⟩ := (isWSBounded_iff.mp hws).2.2.1 P₁ hP₁
  obtain ⟨h_ac0, _⟩ := klDiv_ne_top_iff.mp hne0
  obtain ⟨h_ac1, h_int1⟩ := klDiv_ne_top_iff.mp hne1
  have hsum_r := (ENNReal.toReal_add hkl_ne hne1) ▸ (ENNReal.toReal_mono hne0 hsum)
  have hkl_eq : (klDiv P₁ tP₀).toReal = (klDiv P₁ tP₁).toReal + ∫ x, llr tP₁ tP₀ x ∂P₁ := by
    rw [toReal_klDiv_of_measure_eq h_ac0 (by simp),
      integral_congr_ae (llr_chain_of_ac h_ac1 (klDiv_ne_top_iff.mp hkl_ne).1),
      integral_add h_int1 (hL2.integrable one_le_two), ← toReal_klDiv_of_measure_eq h_ac1 (by simp)]
  linarith

/-- **Repaired Lemma 2.1 (`molloy_delay_ext`)**: under WS-boundedness `(𝒫₀, 𝒫₁)` by `(tP₀, tP₁)`
with `0 < (klDiv tP₁ tP₀).toReal`, `klDiv tP₁ tP₀ ≠ ⊤`, and a uniform post-change variance bound
`∃ V, ∀ P₁ ∈ 𝒫₁, MemLp (llr tP₁ tP₀) 2 P₁ ∧ variance (llr tP₁ tP₀) P₁ ≤ V`, the CuSum stopping
rule satisfies `WADD(P₀, P₁, cusumRule tP₀ tP₁ b) ≤ (1 + ε) * b / klDiv(tP₁ ‖ tP₀)` uniformly over
all non-stationary `P₀, P₁` taking values in `𝒫₀, 𝒫₁` for all sufficiently large `b`. -/
theorem molloy_delay_ext {𝒫₀ 𝒫₁ : Set (Measure ℝ)} {tP₀ tP₁ : Measure ℝ}
    (hws : IsWSBounded 𝒫₀ 𝒫₁ tP₀ tP₁) [IsProbabilityMeasure tP₀] [IsProbabilityMeasure tP₁]
    (hkl_pos : 0 < (klDiv tP₁ tP₀).toReal) (hkl_ne_top : klDiv tP₁ tP₀ ≠ ⊤)
    (hvar : ∃ V : ℝ, ∀ P₁ ∈ 𝒫₁, MemLp (llr tP₁ tP₀) 2 P₁ ∧ variance (llr tP₁ tP₀) P₁ ≤ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∀ (P₀ P₁ : ℕ → Measure ℝ) [∀ t, IsProbabilityMeasure (P₀ t)]
        [∀ t, IsProbabilityMeasure (P₁ t)], (∀ t, P₀ t ∈ 𝒫₀) → (∀ t, P₁ t ∈ 𝒫₁) →
        wadd P₀ P₁ (cusumRule tP₀ tP₁ b) ≤
          ENNReal.ofReal ((1 + ε) * b / (klDiv tP₁ tP₀).toReal) := by
  obtain ⟨V, hV⟩ := hvar
  let I : ℝ := (klDiv tP₁ tP₀).toReal; let δ : ℝ := ε / (4 + 2 * ε)
  have hI_ne : I ≠ 0 := hkl_pos.ne'; have hδ_pos : 0 < δ := (by positivity)
  have hδI : 0 < δ * I := mul_pos hδ_pos hkl_pos
  have h1δ_pos : 0 < 1 - δ :=
    sub_pos.mpr (div_lt_one (by positivity : 0 < 4 + 2 * ε) |>.mpr (by linarith))
  let b₀ : ℝ := max 1 (max ((1 - δ) * V / (δ ^ 3 * I)) (2 * I / (ε * (1 - δ))))
  have hb₀_pos : 0 < b₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨b₀, hb₀_pos, fun b hb P₀ P₁ _ _ _hP₀_mem hP₁_mem ↦ ?_⟩
  have hb_pos : 0 < b := hb₀_pos.trans_le hb
  let n_c : ℕ := Nat.ceil (b / ((1 - δ) * I))
  have hnc_pos : 1 ≤ n_c := Nat.ceil_pos.mpr (div_pos hb_pos (mul_pos h1δ_pos hkl_pos))
  have hnc_real_pos : (0 : ℝ) < n_c := Nat.cast_pos.mpr hnc_pos
  have hV_le_delta : V / ((n_c : ℝ) * (δ * I) ^ 2) ≤ δ := by
    have hV_nc : V / (δ ^ 3 * I ^ 2) ≤ n_c := ((div_le_div_iff₀ (by positivity)
      (mul_pos h1δ_pos hkl_pos)).mpr (by
        have h1 : (1 - δ) * V ≤ b * (δ ^ 3 * I) := (div_le_iff₀ (by positivity)).mp
          ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
        nlinarith [hkl_pos])).trans (Nat.le_ceil _)
    rw [div_le_iff₀ (by positivity)]
    exact ((show V = V / (δ ^ 3 * I ^ 2) * (δ ^ 3 * I ^ 2) by field_simp [hδ_pos.ne', hI_ne]
      ).trans_le (mul_le_mul_of_nonneg_right hV_nc (by positivity))).trans_eq (by ring)
  have h_delay_bound : (n_c : ℝ) / (1 - δ) ≤ (1 + ε) * b / I := by
    have h_inv_sq : ((1 - δ) ^ 2)⁻¹ ≤ 1 + ε / 2 := by
      have hδ_eq : (1 + ε / 2) * (1 - 2 * δ) = 1 := by dsimp [δ]; field_simp; ring
      exact (inv_eq_one_div ((1 - δ) ^ 2)).symm ▸
        (div_le_iff₀ (sq_pos_of_pos h1δ_pos)).mpr (by nlinarith [sq_nonneg δ, hε])
    have h1_le : 1 / (1 - δ) ≤ (ε / 2) * (b / I) := by
      have h2 : 2 * I ≤ b * (ε * (1 - δ)) := (div_le_iff₀ (mul_pos hε h1δ_pos)).mp
        ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
      rw [div_le_iff₀ h1δ_pos]; exact ((one_le_div (by positivity)).mpr h2).trans_eq (by ring)
    exact ((div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hb_pos.le
      (mul_pos h1δ_pos hkl_pos).le)).le h1δ_pos.le).trans_eq (by field_simp [h1δ_pos.ne', hI_ne])
      ).trans ((add_le_add (mul_le_mul_of_nonneg_left h_inv_sq (div_nonneg hb_pos.le hkl_pos.le))
        h1_le).trans_eq (by ring))
  have h_wadd_le : wadd P₀ P₁ (cusumRule tP₀ tP₁ b) ≤ ENNReal.ofReal ((n_c : ℝ) / (1 - δ)) := by
    rw [wadd_def]; refine iSup₂_le fun ν hν ↦ ?_; have hν1 : 1 ≤ ν := hν
    rw [condDelayEssSup_def]; refine iSup₂_le fun A hA ↦ iSup_le fun hPA ↦ ?_
    rw [ENNReal.div_le_iff hPA (measure_ne_top _ _)]
    let P : Measure (ℕ → ℝ) := changePointMeasure P₀ P₁ ν; let τ := cusumRule tP₀ tP₁ b
    let μ_shift : ℕ → ℝ := fun i ↦ ∫ x, llr tP₁ tP₀ x ∂P₁ i
    let Y_post : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ llr tP₁ tP₀ (ω (ν - 1 + j)) - μ_shift (ν - 1 + j)
    have hm_llr : Measurable (llr tP₁ tP₀) := measurable_llr tP₁ tP₀
    have hY_ind : iIndepFun Y_post P :=
      ((iIndepFun_changePointMeasure P₀ P₁ ν).precomp fun _ _ h ↦ Nat.add_left_cancel h).comp
        (fun j x ↦ llr tP₁ tP₀ x - μ_shift (ν - 1 + j)) (fun _ ↦ hm_llr.sub measurable_const)
    have hmap_post : ∀ j : ℕ, P.map (fun ω : ℕ → ℝ ↦ ω (ν - 1 + j)) = P₁ (ν - 1 + j) := fun j ↦
      by rw [map_eval_changePointMeasure, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hY_L2 : ∀ j : ℕ, MemLp (Y_post j) 2 P := fun j ↦
      ((memLp_map_measure_iff hm_llr.aestronglyMeasurable (measurable_pi_apply _).aemeasurable).mp
        (by rw [hmap_post j]; exact (hV _ (hP₁_mem (ν - 1 + j))).1)).sub (memLp_const _)
    have hY_mean : ∀ j : ℕ, ∫ ω, Y_post j ω ∂P = 0 := fun j ↦ by
      have hi : Integrable (fun ω : ℕ → ℝ ↦ llr tP₁ tP₀ (ω (ν - 1 + j))) P :=
        (integrable_map_measure hm_llr.aestronglyMeasurable
          (measurable_pi_apply _).aemeasurable).mp
          (by rw [hmap_post j]; exact (hV _ (hP₁_mem (ν - 1 + j))).1.integrable one_le_two)
      have heq_int : ∫ ω : ℕ → ℝ, llr tP₁ tP₀ (ω (ν - 1 + j)) ∂P = μ_shift (ν - 1 + j) := by
        dsimp [μ_shift]
        rw [← hmap_post j]
        exact (integral_map (measurable_pi_apply _).aemeasurable hm_llr.aestronglyMeasurable).symm
      dsimp [Y_post]
      rw [integral_sub hi (integrable_const _), heq_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self]
    have hY_var : ∀ j : ℕ, variance (Y_post j) P ≤ V := fun j ↦ by
      dsimp [Y_post]
      have hm_comp : AEStronglyMeasurable (fun ω : ℕ → ℝ ↦ llr tP₁ tP₀ (ω (ν - 1 + j))) P :=
        (hm_llr.comp (measurable_pi_apply _)).aestronglyMeasurable
      rw [variance_sub_const hm_comp]
      change variance (llr tP₁ tP₀ ∘ fun ω : ℕ → ℝ ↦ ω (ν - 1 + j)) P ≤ V
      rw [← variance_map hm_llr.aemeasurable (measurable_pi_apply _).aemeasurable,
        hmap_post j]; exact (hV _ (hP₁_mem (ν - 1 + j))).2
    let E : ℕ → Set (ℕ → ℝ) := fun s ↦ {ω | ∑ i ∈ Finset.range n_c, llr tP₁ tP₀ (ω (s + i)) < b}
    have hE_prob : ∀ s : ℕ, ν - 1 ≤ s → P (E s) ≤ ENNReal.ofReal δ := fun s hs ↦ by
      refine (measure_mono (fun ω hω ↦ ?_)).trans ((wlln_uniform_var_shift hY_ind hY_L2 hY_mean
        hY_var (s - (ν - 1)) hnc_pos hδI).trans (ENNReal.ofReal_le_ofReal hV_le_delta))
      have h_sum_ge : (n_c : ℝ) * I ≤ ∑ j ∈ Finset.range n_c, μ_shift (s + j) := by
        simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.range n_c) ↦
          ws_drift_ge_klDiv hws hkl_ne_top (hP₁_mem (s + j)) (hV _ (hP₁_mem (s + j))).1
      have hb_le : b ≤ (n_c : ℝ) * I - (n_c : ℝ) * (δ * I) :=
        ((div_le_iff₀ (mul_pos h1δ_pos hkl_pos)).mp (Nat.le_ceil _)).trans_eq (by ring)
      have h_Y_lt : ∑ j ∈ Finset.range n_c,
          Y_post ((s - (ν - 1)) + j) ω < -(n_c : ℝ) * (δ * I) := by
        have hsub : ∑ j ∈ Finset.range n_c, Y_post ((s - (ν - 1)) + j) ω =
            ∑ j ∈ Finset.range n_c, llr tP₁ tP₀ (ω (s + j)) -
              ∑ j ∈ Finset.range n_c, μ_shift (s + j) := by
          simp_rw [Y_post, show ∀ j, ν - 1 + ((s - (ν - 1)) + j) = s + j by intro j; omega,
            Finset.sum_sub_distrib]
        have : _ < b := hω; linarith
      exact (le_neg.mp ((mul_lt_mul_of_pos_left h_Y_lt (inv_pos.mpr hnc_real_pos)).trans_eq
        (by field_simp [hnc_real_pos.ne'])).le).trans (neg_le_abs _)
    let G : ℕ → Set (ℕ → ℝ) := fun t ↦ A ∩ ⋂ j ∈ Finset.range t, E (ν - 1 + j * n_c)
    have hG_prob : ∀ t : ℕ, P (G t) ≤ P A * (ENNReal.ofReal δ) ^ t := fun t ↦ by
      induction t with | zero => simp [G] | succ t ih =>
        let cut := ν - 1 + t * n_c
        let m : ℕ → MeasurableSpace (ℕ → ℝ) := fun i ↦
          MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance
        have hGt_m : MeasurableSet[⨆ i ∈ {i : ℕ | i < cut}, m i] (G t) :=
          ((obsFiltration_le_comap_lt (ν - 1)).trans (iSup₂_le fun i hi ↦ le_iSup₂_of_le i
            (by have : i < ν - 1 := hi; dsimp [cut]; omega) le_rfl) A hA).inter
            (Finset.measurableSet_biInter _ fun j hj ↦ (Finset.measurable_sum _ fun i hi ↦
              hm_llr.comp ((comap_measurable _).mono (le_iSup₂_of_le (ν - 1 + j * n_c + i)
                (by have := Nat.mul_le_mul_right n_c (Finset.mem_range.mp hj)
                    have := Finset.mem_range.mp hi; dsimp [cut]; nlinarith) le_rfl) le_rfl))
              measurableSet_Iio)
        have hEt_m : MeasurableSet[⨆ i ∈ {i : ℕ | cut ≤ i}, m i] (E cut) :=
          (Finset.measurable_sum _ fun i _ ↦ hm_llr.comp ((comap_measurable _).mono
            (le_iSup₂_of_le (cut + i) (Nat.le_add_right _ _) le_rfl) le_rfl)) measurableSet_Iio
        rw [show G (t + 1) = G t ∩ E cut by
            ext ω; simp only [G, Finset.range_add_one, Finset.mem_insert, Set.mem_inter_iff,
              Set.mem_iInter, forall_eq_or_imp, cut]; tauto,
          ((changePointMeasure_indep_split P₀ P₁ ν cut).indepSet_of_measurableSet
            hGt_m hEt_m).measure_inter_eq_mul]
        exact (mul_le_mul' ih (hE_prob cut (Nat.le_add_right _ _))).trans_eq (by ring)
    let D_gt : ℕ → Set (ℕ → ℝ) := fun t ↦ {ω | ((t * n_c : ℕ) : ℝ≥0∞) < postChangeDelay ν τ ω}
    have hD_sub : ∀ t : ℕ, A ∩ D_gt t ⊆ G t := fun t ω ⟨hωA, hωD⟩ ↦ by
      simp only [G, Set.mem_inter_iff, Set.mem_iInter]; refine ⟨hωA, fun j hj ↦ ?_⟩
      have h_tau_gt : ((ν - 1 + t * n_c : ℕ) : WithTop ℕ) < τ ω := by
        cases hτ : τ ω with | top => exact WithTop.coe_lt_top _ | coe k =>
          dsimp [D_gt] at hωD; rw [postChangeDelay_coe hτ] at hωD
          exact Nat.cast_lt.mpr (by have : t * n_c < k + 1 - ν := (by exact_mod_cast hωD); omega)
      have hW_lt : cusumStat tP₀ tP₁ (ν - 1 + j * n_c + n_c) ω < b := by
        by_contra hge; push Not at hge
        have h_end_le : ν - 1 + j * n_c + n_c ≤ ν - 1 + t * n_c := by
          have := Nat.mul_le_mul_right n_c (Finset.mem_range.mp hj); nlinarith
        exact not_le_of_gt (lt_of_le_of_lt (Nat.cast_le.mpr h_end_le) h_tau_gt) (by
          dsimp [τ]; rw [cusumRule_def, cusumStoppingTime_le_iff, ← cusumStat_def]
          exact ⟨_, le_rfl, hge⟩)
      have hsum_le : ∑ i ∈ Finset.Ico (ν - 1 + j * n_c) (ν - 1 + j * n_c + n_c),
          llr tP₁ tP₀ (ω i) ≤ cusumStat tP₀ tP₁ (ν - 1 + j * n_c + n_c) ω := by
        rw [cusumStat_def, cusumProcess_eq_sup'_sum_Ico]
        exact Finset.le_sup' (fun k ↦ ∑ i ∈ Finset.Ico k (ν - 1 + j * n_c + n_c),
          llr tP₁ tP₀ (ω i)) (Finset.mem_range.mpr (by omega))
      rw [Finset.sum_Ico_eq_sum_range] at hsum_le
      exact (by simpa using hsum_le : ∑ i ∈ Finset.range n_c,
        llr tP₁ tP₀ (ω (ν - 1 + j * n_c + i)) ≤ _).trans_lt hW_lt
    have hm_d := measurable_postChangeDelay
      (ν := ν) (isStoppingTime_cusumRule tP₀ tP₁ b).measurable'
    have h_nat : ∀ ω, postChangeDelay ν τ ω = ⊤ ∨ ∃ d : ℕ, postChangeDelay ν τ ω = d := fun ω ↦ by
      cases hτ : τ ω with
      | top => exact Or.inl (postChangeDelay_top hτ)
      | coe k => exact Or.inr ⟨k + 1 - ν, postChangeDelay_coe hτ⟩
    refine ((ennreal_lintegral_le_mul_tsum_layer (P.restrict A) hm_d hnc_pos h_nat).trans
      (mul_le_mul_of_nonneg_left (tsum_le_tsum (f := fun t ↦ (P.restrict A) (D_gt t))
        (g := fun t ↦ P A * ENNReal.ofReal δ ^ t) fun t ↦ by
          dsimp only
          rw [Measure.restrict_apply' (obsFiltration.le _ A hA), Set.inter_comm]
          exact (measure_mono (hD_sub t)).trans (hG_prob t)) _root_.zero_le)).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ← mul_assoc, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hδ_pos.le, ← ENNReal.ofReal_inv_of_pos h1δ_pos,
      ← ENNReal.ofReal_natCast n_c, mul_right_comm, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      div_eq_mul_inv]
  exact h_wadd_le.trans (ENNReal.ofReal_le_ofReal h_delay_bound)
end RepairedDelayBound

end Papers.arxiv_2108_11348

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Feng Zhu, Cunhua Pan, Hong
   Ren, Kezhi Wang, "Statistical CSI-Based Transmission Design for Reconfigurable Intelligent
   Surface-aided Massive MIMO Systems with Hardware Impairments", arXiv:2110.06439 (v1),
   https://arxiv.org/abs/2110.06439. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.RadioPropagation.Decibel
public import Papers.arxiv_2110_06439.PowerScaling
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2110_06439.ChannelMoments
import Papers.arxiv_2110_06439.HwiDerivations
import Papers.arxiv_2110_06439.InterferenceMoments

/-!
# Phase-Shift Optimization & Simulation Benchmark

Formalizes Section IV (`HWI.tex:297-311`) and Section V (`HWI.tex:333-382`) of Dai et al.,
`arXiv:2110.06439v1`:
- Sum-rate and max-min user-rate optimization problems on `[0, 2π)^N` (Section IV, compiled
  eqs. (18)–(21) ``, ``), nonnegativity, `2π`-periodicity, continuity via
  dominated convergence, and existence of global maximizers on `[0, 2π)^N` and `ℝ^N`.
- Section V simulation benchmark setup (`HWI.tex:357-360`), strict positivity of sum rate
  and pure-NLoS scaling limit, and HWI-aware vs. HWI-oblivious phase optimality.
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory InformationTheory Topology PaperLib

namespace Papers.arxiv_2110_06439

public section

/-! ### 1. Section IV Optimization Objectives & Feasibility Box (`HWI.tex:297-311`) -/

/-- Sum achievable rate `∑_{k=1}^K R_k(Θ)` (`HWI.tex`, compiled eq. (18) ``). -/
noncomputable def sumRate (sys : SystemParams) (θ : Fin sys.N → ℝ) : ℝ :=
  ∑ k : Fin sys.K, achievableRate sys θ k
/-- Definitional unfolding of `sumRate`. -/
theorem sumRate_def (sys : SystemParams) (θ : Fin sys.N → ℝ) :
    sumRate sys θ = ∑ k : Fin sys.K, achievableRate sys θ k := by unfold sumRate; rfl

/-- Minimum user achievable rate `min_k R_k(Θ)` (`HWI.tex`, compiled eq. (20) ``;
`0` when `K = 0`). -/
noncomputable def minRate (sys : SystemParams) (θ : Fin sys.N → ℝ) : ℝ :=
  if h : 0 < sys.K then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
      fun k ↦ achievableRate sys θ k
  else 0
/-- Definitional unfolding of `minRate`. -/
theorem minRate_def (sys : SystemParams) (θ : Fin sys.N → ℝ) :
    minRate sys θ = if h : 0 < sys.K then
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
          fun k ↦ achievableRate sys θ k
      else 0 := by unfold minRate; rfl
/-- Lower-bound property of `minRate`: `minRate sys θ ≤ achievableRate sys θ k` when `0 < K`. -/
theorem minRate_le (sys : SystemParams) (hK : 0 < sys.K) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    minRate sys θ ≤ achievableRate sys θ k := by
  rw [minRate_def]; split_ifs; exact Finset.inf'_le _ (Finset.mem_univ k)

/-- Feasible RIS phase-shift box `[0, 2π)^N` (`HWI.tex`, compiled eqs. (19), (21)). -/
noncomputable def phaseBox (N : ℕ) : Set (Fin N → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) (2 * Real.pi)
/-- Definitional unfolding of `phaseBox`. -/
theorem phaseBox_def (N : ℕ) :
    phaseBox N = Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) (2 * Real.pi) := by unfold phaseBox; rfl

/-! ### 2. Nonnegativity & `2π`-Periodicity -/

private lemma expSignal_nonneg (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    0 ≤ expSignal sys θ k := by rw [expSignal_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
private lemma expInterf_nonneg (sys : SystemParams) (θ : Fin sys.N → ℝ) (k i : Fin sys.K) :
    0 ≤ expInterf sys θ k i := by rw [expInterf_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
private lemma expNoise_nonneg (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    0 ≤ expNoise sys θ k := by
  rw [expNoise_def]; exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
private lemma expHwi_nonneg (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    0 ≤ expHwi sys θ k := by
  rw [expHwi_def]; exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Every user achievable rate `R_k(Θ)` is nonnegative under `SystemParams.Valid`. -/
theorem achievableRate_nonneg (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) : 0 ≤ achievableRate sys θ k := by
  rw [achievableRate_def]
  have hnum : 0 ≤ sys.p k * expSignal sys θ k :=
    mul_nonneg (hvalid.p_nonneg k) (expSignal_nonneg sys θ k)
  have hden : 0 ≤ (∑ i ∈ Finset.univ.erase k, sys.p i * expInterf sys θ k i) +
      expHwi sys θ k + sys.σSq * expNoise sys θ k :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hvalid.p_nonneg i) (expInterf_nonneg sys θ k i))
      (expHwi_nonneg sys θ k)) (mul_nonneg hvalid.σSq_nonneg (expNoise_nonneg sys θ k))
  exact Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (div_nonneg hnum hden))

/-- The sum rate objective `sumRate sys θ` is nonnegative under `SystemParams.Valid`. -/
theorem sumRate_nonneg (sys : SystemParams) (hvalid : sys.Valid) (θ : Fin sys.N → ℝ) :
    0 ≤ sumRate sys θ :=
  Finset.sum_nonneg fun k _ ↦ achievableRate_nonneg sys hvalid θ k

/-- The minimum user rate objective `minRate sys θ` is nonnegative under `SystemParams.Valid`. -/
theorem minRate_nonneg (sys : SystemParams) (hvalid : sys.Valid) (θ : Fin sys.N → ℝ) :
    0 ≤ minRate sys θ := by
  rw [minRate_def]; split_ifs with hK
  · rw [Finset.le_inf'_iff]; exact fun k _ ↦ achievableRate_nonneg sys hvalid θ k
  · exact le_rfl

private lemma cexp_add_int_mul_two_pi (x : ℝ) (m : ℤ) :
    Complex.exp (((x + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := by
  have h : (((x + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (x : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

private lemma combinedChannelVec_periodic (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (m : Fin sys.N → ℤ) :
    combinedChannelVec sys (fun n ↦ θ n + 2 * Real.pi * (m n : ℝ)) =
      combinedChannelVec sys θ := by
  funext ω₀ k m₀; simp only [combinedChannelVec_apply, add_right_comm _ (2 * Real.pi * _),
    cexp_add_int_mul_two_pi]

/-- `E^k_{signal}(Θ)` is invariant under coordinatewise `2π ℤ` shifts. -/
theorem expSignal_periodic (sys : SystemParams) (θ : Fin sys.N → ℝ) (m : Fin sys.N → ℤ)
    (k : Fin sys.K) :
    expSignal sys (fun n ↦ θ n + 2 * Real.pi * (m n : ℝ)) k = expSignal sys θ k := by
  simp only [expSignal_def, combinedChannelVec_periodic]
/-- `E^{k,i}_{interf}(Θ)` is invariant under coordinatewise `2π ℤ` shifts. -/
theorem expInterf_periodic (sys : SystemParams) (θ : Fin sys.N → ℝ) (m : Fin sys.N → ℤ)
    (k i : Fin sys.K) :
    expInterf sys (fun n ↦ θ n + 2 * Real.pi * (m n : ℝ)) k i = expInterf sys θ k i := by
  simp only [expInterf_def, combinedChannelVec_periodic]
/-- `E^k_{noise}(Θ)` is invariant under coordinatewise `2π ℤ` shifts. -/
theorem expNoise_periodic (sys : SystemParams) (θ : Fin sys.N → ℝ) (m : Fin sys.N → ℤ)
    (k : Fin sys.K) :
    expNoise sys (fun n ↦ θ n + 2 * Real.pi * (m n : ℝ)) k = expNoise sys θ k := by
  simp only [expNoise_def, combinedChannelVec_periodic]
/-- `E^k_{hwi}(Θ)` is invariant under coordinatewise `2π ℤ` shifts. -/
theorem expHwi_periodic (sys : SystemParams) (θ : Fin sys.N → ℝ) (m : Fin sys.N → ℤ)
    (k : Fin sys.K) :
    expHwi sys (fun n ↦ θ n + 2 * Real.pi * (m n : ℝ)) k = expHwi sys θ k := by
  simp only [expHwi_def, rxDistortionMeasure_def, rxDistortionVar_def,
    combinedChannelVec_periodic]
/-- `R_k(Θ)` is invariant under coordinatewise `2π ℤ` shifts. -/
theorem achievableRate_periodic (sys : SystemParams) (θ : Fin sys.N → ℝ) (m : Fin sys.N → ℤ)
    (k : Fin sys.K) :
    achievableRate sys (fun n ↦ θ n + 2 * Real.pi * (m n : ℝ)) k = achievableRate sys θ k := by
  simp only [achievableRate_def, expSignal_periodic, expInterf_periodic, expHwi_periodic,
    expNoise_periodic]
/-- `sumRate sys Θ` is invariant under coordinatewise `2π ℤ` shifts. -/
theorem sumRate_periodic (sys : SystemParams) (θ : Fin sys.N → ℝ) (m : Fin sys.N → ℤ) :
    sumRate sys (fun n ↦ θ n + 2 * Real.pi * (m n : ℝ)) = sumRate sys θ := by
  simp only [sumRate_def, achievableRate_periodic]
/-- `minRate sys Θ` is invariant under coordinatewise `2π ℤ` shifts. -/
theorem minRate_periodic (sys : SystemParams) (θ : Fin sys.N → ℝ) (m : Fin sys.N → ℤ) :
    minRate sys (fun n ↦ θ n + 2 * Real.pi * (m n : ℝ)) = minRate sys θ := by
  simp only [minRate_def, achievableRate_periodic]

/-! ### 3. Denominator Positivity, Continuity & Global Maximizer Existence -/

private lemma sinc_sq_le_one (x : ℝ) : Real.sinc x ^ 2 ≤ 1 := by
  rw [← sq_abs]; refine pow_le_one₀ (abs_nonneg _) ?_
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx, abs_div, div_le_one (abs_pos.mpr hx)]; exact Real.abs_sin_le_abs

private lemma phaseNoiseCoeff_nonneg (sys : SystemParams) (k : Fin sys.K) (θ : Fin sys.N → ℝ) :
    0 ≤ phaseNoiseCoeff sys k θ := by
  rw [phaseNoiseCoeff_def]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr (sinc_sq_le_one _)) (Nat.cast_nonneg _))

/-- Under `sys.Valid`, `0 < M`, and nondegenerate user-$k$ link (`ξ_k > 0` or `ν, μ_k, N > 0`),
`0 < E^k_{noise}(Θ)` uniformly in `Θ`. -/
theorem expNoise_pos (sys : SystemParams) (hvalid : sys.Valid) (hM : 0 < sys.M)
    {k : Fin sys.K} (hk : 0 < sys.ξ k ∨ (0 < sys.ν ∧ 0 < sys.μ k ∧ 0 < sys.N))
    (θ : Fin sys.N → ℝ) : 0 < expNoise sys θ k := by
  rw [expNoise_eq sys hvalid θ k]
  refine mul_pos (Nat.cast_pos.mpr hM) ?_
  have hre_pos : 0 < sys.ρ + sys.ε k + 1 := by linarith [hvalid.ρ_nonneg, hvalid.ε_nonneg k]
  have ha_nn : 0 ≤ channelScale sys k := by
    rw [channelScale_def]
    exact div_nonneg (mul_nonneg hvalid.ν_nonneg (hvalid.μ_nonneg k))
      (mul_nonneg (by linarith [hvalid.ρ_nonneg]) (by linarith [hvalid.ε_nonneg k]))
  have h1_nn : 0 ≤ channelScale sys k * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ :=
    mul_nonneg (mul_nonneg (mul_nonneg ha_nn hvalid.ρ_nonneg) (hvalid.ε_nonneg k))
      (phaseNoiseCoeff_nonneg sys k θ)
  rcases hk with hξ | ⟨hν, hμ, hN⟩
  · have h2_nn : 0 ≤ channelScale sys k * (sys.N : ℝ) * (sys.ρ + sys.ε k + 1) :=
      mul_nonneg (mul_nonneg ha_nn (Nat.cast_nonneg _)) hre_pos.le
    linarith
  · have ha_pos : 0 < channelScale sys k := by
      rw [channelScale_def]
      exact div_pos (mul_pos hν hμ)
        (mul_pos (by linarith [hvalid.ρ_nonneg]) (by linarith [hvalid.ε_nonneg k]))
    have h2_pos : 0 < channelScale sys k * (sys.N : ℝ) * (sys.ρ + sys.ε k + 1) :=
      mul_pos (mul_pos ha_pos (Nat.cast_pos.mpr hN)) hre_pos
    linarith [hvalid.ξ_nonneg k]

private noncomputable def gBound (sys : SystemParams) (ω₀ : BaseSample sys)
    (k : Fin sys.K) (m : Fin sys.M) : ℝ :=
  ‖directChannel sys ω₀ k m‖ +
    ∑ n : Fin sys.N, ‖risBsChannel sys ω₀ m n‖ * ‖userRisChannel sys ω₀ k n‖

private lemma gBound_nonneg (sys : SystemParams) (ω₀ : BaseSample sys)
    (k : Fin sys.K) (m : Fin sys.M) : 0 ≤ gBound sys ω₀ k m :=
  add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma norm_combinedChannelVec_le_gBound (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (k : Fin sys.K) (m : Fin sys.M) :
    ‖combinedChannelVec sys θ ω₀ k m‖ ≤ gBound sys ω₀ k m := by
  rw [combinedChannelVec_apply, gBound]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun n _ ↦ ?_)))
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma memLp_gBound (sys : SystemParams) (k : Fin sys.K) (m : Fin sys.M) :
    MemLp (fun ω₀ : BaseSample sys ↦ gBound sys ω₀ k m) 4 (baseMeasure sys) := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
  have hd : MemLp (fun ω₀ : BaseSample sys ↦ ‖directChannel sys ω₀ k m‖) 4 (baseMeasure sys) :=
    (memLp_directChannel_base sys k m 4 (by simp)).norm
  refine hd.add (memLp_finset_sum_aux Finset.univ _ fun n _ ↦ ?_)
  have hH0 : MemLp (fun q : RisSpace sys ↦ (Real.sqrt sys.ν : ℂ) *
      ((Real.sqrt (sys.ρ / (sys.ρ + 1)) : ℂ) * losRisBsChannel sys m n +
        (Real.sqrt (1 / (sys.ρ + 1)) : ℂ) * q.2.1 m n)) 8 (risMeas sys) :=
    ((memLp_const _).add ((risMeas_def sys ▸ risBsNlosMeas_def sys ▸
      memLp_comp_measurePreserving (measurePreserving_fst.comp measurePreserving_snd)
        (memLp_pi_pi_entry m n 8 (by simp))).const_mul _)).const_mul _
  have hh0 : MemLp (fun q : RisSpace sys ↦ (Real.sqrt (sys.μ k) : ℂ) *
      ((Real.sqrt (sys.ε k / (sys.ε k + 1)) : ℂ) * userRisSteeringVec sys k n +
        (Real.sqrt (1 / (sys.ε k + 1)) : ℂ) * q.2.2 k n)) 8 (risMeas sys) :=
    ((memLp_const _).add ((risMeas_def sys ▸ userRisNlosMeas_def sys ▸
      memLp_comp_measurePreserving (measurePreserving_snd.comp measurePreserving_snd)
        (memLp_pi_pi_entry k n 8 (by simp))).const_mul _)).const_mul _
  have hH := ((memLp_comp_measurePreserving (measurePreserving_ris sys) hH0).ae_eq
    (ae_of_all _ fun ω₀ ↦ (risBsChannel_apply sys ω₀ m n).symm)).norm
  have hh := ((memLp_comp_measurePreserving (measurePreserving_ris sys) hh0).ae_eq
    (ae_of_all _ fun ω₀ ↦ (userRisChannel_apply sys ω₀ k n).symm)).norm
  exact hH.mul hh

private lemma continuous_combinedChannelVec (sys : SystemParams) (ω₀ : BaseSample sys)
    (k : Fin sys.K) (m : Fin sys.M) :
    Continuous fun θ : Fin sys.N → ℝ ↦ combinedChannelVec sys θ ω₀ k m := by
  simp_rw [combinedChannelVec_apply]; fun_prop

private lemma aemeas_combinedChannelVec (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) (m : Fin sys.M) :
    AEStronglyMeasurable (fun ω₀ ↦ combinedChannelVec sys θ ω₀ k m) (baseMeasure sys) :=
  (memLp_combinedChannelVec_base sys θ k m).aestronglyMeasurable


/-- `expSignal sys θ k` is continuous in `θ : Fin sys.N → ℝ`. -/
theorem continuous_expSignal (sys : SystemParams) (k : Fin sys.K) :
    Continuous fun θ : Fin sys.N → ℝ ↦ expSignal sys θ k := by
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  have hB2 : MemLp (fun ω₀ : BaseSample sys ↦ ∑ m : Fin sys.M, gBound sys ω₀ k m ^ 2) 2
      (baseMeasure sys) := memLp_finset_sum_aux Finset.univ _ fun m _ ↦ by
    simpa [Real.norm_of_nonneg (gBound_nonneg sys _ k m)] using
      memLp_norm_sq_two_of_four (memLp_gBound sys k m)
  have hbound : Integrable (fun ω₀ ↦ (∑ m : Fin sys.M, gBound sys ω₀ k m ^ 2) ^ 2)
      (baseMeasure sys) := by
    simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
      integrable_norm_sq_of_memLp_two hB2
  simp_rw [expSignal_def]
  refine continuous_of_dominated ?_ (fun θ ↦ ae_of_all _ fun ω₀ ↦ ?_) hbound
    (ae_of_all _ fun ω₀ ↦ ?_)
  · intro θ; exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦
      (aemeas_combinedChannelVec sys θ k m).norm.fun_pow 2).fun_pow 2
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_le_sum fun m _ ↦
      by gcongr; exact norm_combinedChannelVec_le_gBound sys θ ω₀ k m) 2
  · exact (continuous_finset_sum_aux Finset.univ _ fun m _ ↦
      (continuous_combinedChannelVec sys ω₀ k m).norm.fun_pow 2).fun_pow 2

/-- `expInterf sys θ k i` is continuous in `θ : Fin sys.N → ℝ`. -/
theorem continuous_expInterf (sys : SystemParams) (k i : Fin sys.K) :
    Continuous fun θ : Fin sys.N → ℝ ↦ expInterf sys θ k i := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hB2 : MemLp (fun ω₀ : BaseSample sys ↦ ∑ m : Fin sys.M,
      gBound sys ω₀ k m * gBound sys ω₀ i m) 2 (baseMeasure sys) :=
    memLp_finset_sum_aux Finset.univ _ fun m _ ↦ (memLp_gBound sys k m).mul (memLp_gBound sys i m)
  have hbound : Integrable (fun ω₀ ↦ (∑ m : Fin sys.M, gBound sys ω₀ k m * gBound sys ω₀ i m) ^ 2)
      (baseMeasure sys) := by
    simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg
      (gBound_nonneg sys _ k m) (gBound_nonneg sys _ i m))] using
      integrable_norm_sq_of_memLp_two hB2
  simp_rw [expInterf_def]
  refine continuous_of_dominated ?_ (fun θ ↦ ae_of_all _ fun ω₀ ↦ ?_) hbound
    (ae_of_all _ fun ω₀ ↦ ?_)
  · intro θ
    exact ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦
      (continuous_star.comp_aestronglyMeasurable
        (aemeas_combinedChannelVec sys θ k m)).fun_mul
        (aemeas_combinedChannelVec sys θ i m)).norm).fun_pow 2
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hs : ‖∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
          combinedChannelVec sys θ ω₀ i m‖ ≤
        ∑ m : Fin sys.M, gBound sys ω₀ k m * gBound sys ω₀ i m := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_mul, norm_star]
      exact mul_le_mul (norm_combinedChannelVec_le_gBound sys θ ω₀ k m)
        (norm_combinedChannelVec_le_gBound sys θ ω₀ i m)
        (norm_nonneg _) (gBound_nonneg sys _ k m)
    gcongr
  · exact ((continuous_finset_sum_aux Finset.univ _ fun m _ ↦
      (continuous_star.comp (continuous_combinedChannelVec sys ω₀ k m)).fun_mul
        (continuous_combinedChannelVec sys ω₀ i m)).norm).fun_pow 2

/-- `expNoise sys θ k` is continuous in `θ : Fin sys.N → ℝ`. -/
theorem continuous_expNoise (sys : SystemParams) (k : Fin sys.K) :
    Continuous fun θ : Fin sys.N → ℝ ↦ expNoise sys θ k := by
  have hbound : Integrable (fun ω₀ ↦ ∑ m : Fin sys.M, gBound sys ω₀ k m ^ 2) (baseMeasure sys) :=
    integrable_finset_sum_aux Finset.univ _ fun m _ ↦ by
      simpa [Real.norm_of_nonneg (gBound_nonneg sys _ k m)] using
        integrable_norm_sq_of_four (memLp_gBound sys k m)
  simp_rw [expNoise_def]
  refine continuous_of_dominated ?_ (fun θ ↦ ae_of_all _ fun ω₀ ↦ ?_) hbound
    (ae_of_all _ fun ω₀ ↦ ?_)
  · intro θ; exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦
      (aemeas_combinedChannelVec sys θ k m).norm.fun_pow 2
  · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_le_sum fun m _ ↦ by
      gcongr; exact norm_combinedChannelVec_le_gBound sys θ ω₀ k m
  · exact continuous_finset_sum_aux Finset.univ _ fun m _ ↦
      (continuous_combinedChannelVec sys ω₀ k m).norm.fun_pow 2

/-- `expHwi sys θ k` is continuous in `θ : Fin sys.N → ℝ` under `SystemParams.Valid`. -/
theorem continuous_expHwi (sys : SystemParams) (hvalid : sys.Valid) (k : Fin sys.K) :
    Continuous fun θ : Fin sys.N → ℝ ↦ expHwi sys θ k := by
  simp_rw [expHwi_eq sys hvalid _ k]
  refine (continuous_const.fun_mul ((continuous_finset_sum_aux _ _ fun i _ ↦
    continuous_const.fun_mul (continuous_expInterf sys k i)).add
    (continuous_const.fun_mul (continuous_expSignal sys k)))).add
    (continuous_const.fun_mul (continuous_finset_sum_aux Finset.univ _ fun i _ ↦
      continuous_const.fun_mul (continuous_finset_sum_aux Finset.univ _ fun m _ ↦ ?_)))
  have hbound : Integrable (fun ω₀ ↦ gBound sys ω₀ i m ^ 2 * gBound sys ω₀ k m ^ 2)
      (baseMeasure sys) := by
    simpa [Real.norm_of_nonneg (gBound_nonneg sys _ _ m)] using
      integrable_norm_sq_mul_of_four (memLp_gBound sys i m) (memLp_gBound sys k m)
  refine continuous_of_dominated ?_ (fun θ ↦ ae_of_all _ fun ω₀ ↦ ?_) hbound
    (ae_of_all _ fun ω₀ ↦ ?_)
  · intro θ; exact ((aemeas_combinedChannelVec sys θ i m).norm.fun_pow 2).fun_mul
      ((aemeas_combinedChannelVec sys θ k m).norm.fun_pow 2)
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul (by gcongr; exact norm_combinedChannelVec_le_gBound sys θ ω₀ i m)
      (by gcongr; exact norm_combinedChannelVec_le_gBound sys θ ω₀ k m)
      (sq_nonneg _) (sq_nonneg _)
  · exact ((continuous_combinedChannelVec sys ω₀ i m).norm.fun_pow 2).fun_mul
      ((continuous_combinedChannelVec sys ω₀ k m).norm.fun_pow 2)

/-- Under `sys.Valid`, `0 < M`, `0 < σ^2`, and nondegenerate user-$k$ link,
`achievableRate sys θ k` is continuous in `θ : Fin sys.N → ℝ`. -/
theorem continuous_achievableRate (sys : SystemParams) (hvalid : sys.Valid)
    (hM : 0 < sys.M) (hσ : 0 < sys.σSq)
    {k : Fin sys.K} (hk : 0 < sys.ξ k ∨ (0 < sys.ν ∧ 0 < sys.μ k ∧ 0 < sys.N)) :
    Continuous fun θ : Fin sys.N → ℝ ↦ achievableRate sys θ k := by
  simp_rw [achievableRate_def, Real.logb]
  have hnum_c : Continuous fun θ : Fin sys.N → ℝ ↦ sys.p k * expSignal sys θ k :=
    continuous_const.fun_mul (continuous_expSignal sys k)
  have hden_c : Continuous fun θ : Fin sys.N → ℝ ↦
      (∑ i ∈ Finset.univ.erase k, sys.p i * expInterf sys θ k i) +
        expHwi sys θ k + sys.σSq * expNoise sys θ k :=
    ((continuous_finset_sum_aux _ _ fun i _ ↦
      continuous_const.fun_mul (continuous_expInterf sys k i)).add
      (continuous_expHwi sys hvalid k)).add (continuous_const.fun_mul (continuous_expNoise sys k))
  have hden_pos : ∀ θ, 0 < (∑ i ∈ Finset.univ.erase k, sys.p i * expInterf sys θ k i) +
      expHwi sys θ k + sys.σSq * expNoise sys θ k := fun θ ↦
    add_pos_of_nonneg_of_pos (add_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hvalid.p_nonneg i) (expInterf_nonneg sys θ k i)) (expHwi_nonneg sys θ k))
      (mul_pos hσ (expNoise_pos sys hvalid hM hk θ))
  have harg_pos : ∀ θ, 0 < 1 + (sys.p k * expSignal sys θ k) /
      ((∑ i ∈ Finset.univ.erase k, sys.p i * expInterf sys θ k i) +
        expHwi sys θ k + sys.σSq * expNoise sys θ k) := fun θ ↦
    lt_add_of_lt_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (hvalid.p_nonneg k)
      (expSignal_nonneg sys θ k)) (hden_pos θ).le)
  exact ((continuous_const.add (hnum_c.div hden_c fun θ ↦ (hden_pos θ).ne')).log
    fun θ ↦ (harg_pos θ).ne').div_const _

/-- Under `sys.Valid`, `0 < M`, `0 < σ^2`, and nondegenerate user links, `sumRate sys` is
continuous on `ℝ^N`. -/
theorem continuous_sumRate (sys : SystemParams) (hvalid : sys.Valid)
    (hM : 0 < sys.M) (hσ : 0 < sys.σSq)
    (hall : ∀ k : Fin sys.K, 0 < sys.ξ k ∨ (0 < sys.ν ∧ 0 < sys.μ k ∧ 0 < sys.N)) :
    Continuous (sumRate sys) := by
  change Continuous fun θ ↦ sumRate sys θ; simp_rw [sumRate_def]
  exact continuous_finset_sum_aux Finset.univ _ fun k _ ↦
    continuous_achievableRate sys hvalid hM hσ (hall k)

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.inf' hs (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_singleton_self a)
    · simp_rw [Finset.inf'_insert hs']
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under `sys.Valid`, `0 < M`, `0 < σ^2`, and nondegenerate user links, `minRate sys` is
continuous on `ℝ^N`. -/
theorem continuous_minRate (sys : SystemParams) (hvalid : sys.Valid)
    (hM : 0 < sys.M) (hσ : 0 < sys.σSq)
    (hall : ∀ k : Fin sys.K, 0 < sys.ξ k ∨ (0 < sys.ν ∧ 0 < sys.μ k ∧ 0 < sys.N)) :
    Continuous (minRate sys) := by
  change Continuous fun θ ↦ minRate sys θ; simp_rw [minRate_def]; split_ifs with hK
  · exact continuous_finset_inf' _ _ fun k _ ↦ continuous_achievableRate sys hvalid hM hσ (hall k)
  · exact continuous_const

private noncomputable def wrapPhase {N : ℕ} (θ : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ θ n - 2 * Real.pi * (⌊θ n / (2 * Real.pi)⌋ : ℤ)

private lemma wrapPhase_mem_phaseBox {N : ℕ} (θ : Fin N → ℝ) : wrapPhase θ ∈ phaseBox N := by
  intro n _; simp only [wrapPhase, Set.mem_Ico]
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hge : 2 * Real.pi * (⌊θ n / (2 * Real.pi)⌋ : ℤ) ≤ θ n := by
    rw [mul_comm]; exact (le_div_iff₀ h2π).mp (Int.floor_le _)
  have hlt := (div_lt_iff₀ h2π).mp (Int.lt_floor_add_one (θ n / (2 * Real.pi)))
  exact ⟨sub_nonneg.mpr hge, by linarith⟩

private lemma exists_isMaxOn_Ico_of_continuous_periodic {N : ℕ} (f : (Fin N → ℝ) → ℝ)
    (hcont : Continuous f)
    (hper : ∀ (θ : Fin N → ℝ) (m : Fin N → ℤ),
      f (fun n ↦ θ n + 2 * Real.pi * (m n : ℝ)) = f θ) :
    ∃ θ_opt ∈ phaseBox N, IsMaxOn f (phaseBox N) θ_opt ∧ IsMaxOn f Set.univ θ_opt := by
  let boxC : Set (Fin N → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hcomp : IsCompact boxC := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hne : boxC.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, by positivity⟩⟩
  obtain ⟨θ₀, _, hmax₀⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hwrap_eq : ∀ θ, f (wrapPhase θ) = f θ := fun θ ↦ by
    have h := hper (wrapPhase θ) (fun n ↦ ⌊θ n / (2 * Real.pi)⌋)
    have hid : (fun n ↦ wrapPhase θ n + 2 * Real.pi * ((⌊θ n / (2 * Real.pi)⌋ : ℤ) : ℝ)) = θ :=
      funext fun n ↦ by simp [wrapPhase]
    exact (by rwa [hid] at h : f θ = f (wrapPhase θ)).symm
  refine ⟨wrapPhase θ₀, wrapPhase_mem_phaseBox θ₀, fun θ _ ↦ ?_, fun θ _ ↦ ?_⟩
  all_goals
    have hmemC : wrapPhase θ ∈ boxC := fun n _ ↦
      Set.Ico_subset_Icc_self (wrapPhase_mem_phaseBox θ n (Set.mem_univ n))
    calc f θ = f (wrapPhase θ) := (hwrap_eq θ).symm
      _ ≤ f θ₀ := hmax₀ hmemC
      _ = f (wrapPhase θ₀) := (hwrap_eq θ₀).symm

/-- Existence of a global maximizer of `sumRate sys` on `[0, 2π)^N` and all of `ℝ^N`
(`HWI.tex`, compiled eqs. (18)–(19) ``). -/
theorem exists_isMaxOn_Ico_sumRate (sys : SystemParams) (hvalid : sys.Valid)
    (hM : 0 < sys.M) (hσ : 0 < sys.σSq)
    (hall : ∀ k : Fin sys.K, 0 < sys.ξ k ∨ (0 < sys.ν ∧ 0 < sys.μ k ∧ 0 < sys.N)) :
    ∃ θ_opt ∈ phaseBox sys.N,
      IsMaxOn (sumRate sys) (phaseBox sys.N) θ_opt ∧ IsMaxOn (sumRate sys) Set.univ θ_opt :=
  exists_isMaxOn_Ico_of_continuous_periodic (sumRate sys)
    (continuous_sumRate sys hvalid hM hσ hall) (sumRate_periodic sys)

/-- Existence of a global maximizer of `minRate sys` on `[0, 2π)^N` and all of `ℝ^N`
(`HWI.tex`, compiled eqs. (20)–(21) ``). -/
theorem exists_isMaxOn_Ico_minRate (sys : SystemParams) (hvalid : sys.Valid)
    (hM : 0 < sys.M) (hσ : 0 < sys.σSq)
    (hall : ∀ k : Fin sys.K, 0 < sys.ξ k ∨ (0 < sys.ν ∧ 0 < sys.μ k ∧ 0 < sys.N)) :
    ∃ θ_opt ∈ phaseBox sys.N,
      IsMaxOn (minRate sys) (phaseBox sys.N) θ_opt ∧ IsMaxOn (minRate sys) Set.univ θ_opt :=
  exists_isMaxOn_Ico_of_continuous_periodic (minRate sys)
    (continuous_minRate sys hvalid hM hσ hall) (minRate_periodic sys)

/-! ### 4. Section V Benchmark Configuration & HWI-Awareness (`HWI.tex:357-377`) -/

/-- Section V simulation benchmark configuration (`HWI.tex:357-360`): `M = 50`, `N = 25`, `K = 4`,
`k_r = k_u = k_b = 0.08`, `σ^2 = -104 dBm`, `p_k = 30 dBm`, `ε_k = 1`, `ρ = 10`,
`l_{rb} = 1000`, `l_{ur} = 20`, `l_{ub} = (988, 980, 980, 988)`. -/
@[expose] noncomputable def benchmarkParams : SystemParams where
  M := 50; N := 25; K := 4; wavelength := 1; spacing := 1 / 2
  ν := (10 : ℝ) ^ (-3 : ℝ) * (1000 : ℝ) ^ (-5 / 2 : ℝ); ρ := 10
  μ := fun _ ↦ (10 : ℝ) ^ (-3 : ℝ) * (20 : ℝ) ^ (-2 : ℝ); ε := fun _ ↦ 1
  ξ := fun k ↦ (10 : ℝ) ^ (-3 : ℝ) * (if k.1 = 0 ∨ k.1 = 3 then (988 : ℝ) else 980) ^ (-4 : ℝ)
  ψ_rb_a := 1 / 2; ψ_rb_e := 1; φ_rb_a := 3 / 2; φ_rb_e := 2
  ψ_kr_a := fun k ↦ ((k.1 : ℝ) + 1) / 2; ψ_kr_e := fun k ↦ ((k.1 : ℝ) + 1) / 3
  p := fun _ ↦ RadioPropagation.dBmToWatts 30
  k_r := 8 / 100; k_u := 8 / 100; k_b := 8 / 100
  σSq := RadioPropagation.dBmToWatts (-104)

/-- Definitional unfolding of `benchmarkParams`. -/
theorem benchmarkParams_def : benchmarkParams = {
    M := 50, N := 25, K := 4, wavelength := 1, spacing := 1 / 2,
    ν := (10 : ℝ) ^ (-3 : ℝ) * (1000 : ℝ) ^ (-5 / 2 : ℝ), ρ := 10,
    μ := fun _ ↦ (10 : ℝ) ^ (-3 : ℝ) * (20 : ℝ) ^ (-2 : ℝ), ε := fun _ ↦ 1,
    ξ := fun k ↦ (10 : ℝ) ^ (-3 : ℝ) *
      ((if k.1 = 0 ∨ k.1 = 3 then (988 : ℝ) else 980) ^ (-4 : ℝ)),
    ψ_rb_a := 1 / 2, ψ_rb_e := 1, φ_rb_a := 3 / 2, φ_rb_e := 2,
    ψ_kr_a := fun k ↦ ((k.1 : ℝ) + 1) / 2, ψ_kr_e := fun k ↦ ((k.1 : ℝ) + 1) / 3,
    p := fun _ ↦ RadioPropagation.dBmToWatts 30,
    k_r := 8 / 100, k_u := 8 / 100, k_b := 8 / 100,
    σSq := RadioPropagation.dBmToWatts (-104) } := rfl

/-- The Section V simulation configuration `benchmarkParams` satisfies `SystemParams.Valid`. -/
theorem benchmarkParams_valid : benchmarkParams.Valid where
  wavelength_pos := zero_lt_one
  spacing_nonneg := by dsimp only [benchmarkParams]; norm_num
  ν_nonneg := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
  ρ_nonneg := by dsimp only [benchmarkParams]; norm_num
  μ_nonneg _ := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
  ε_nonneg _ := zero_le_one
  ξ_nonneg k := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (by split_ifs <;> norm_num) _)
  p_nonneg _ := (RadioPropagation.dBmToWatts_pos 30).le
  k_r_nonneg := by dsimp only [benchmarkParams]; norm_num
  k_u_nonneg := by dsimp only [benchmarkParams]; norm_num
  k_b_nonneg := by dsimp only [benchmarkParams]; norm_num
  σSq_nonneg := (RadioPropagation.dBmToWatts_pos (-104)).le

private lemma sq_integral_le_integral_sq_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let c := ∫ x, f x ∂μ
  have h1 : Integrable f μ := hf.integrable one_le_two
  have h2 : Integrable (fun x ↦ f x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using integrable_norm_sq_of_memLp_two hf
  have h0 : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x ↦ (f x - c) ^ 2) = fun x ↦ f x ^ 2 - (2 * c) * f x + c ^ 2 :=
    funext fun _ ↦ by ring
  have hsub : Integrable (fun x ↦ f x ^ 2 - (2 * c) * f x) μ := h2.sub (h1.const_mul _)
  rw [hexp, integral_add hsub (integrable_const _), integral_sub h2 (h1.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  change 0 ≤ (∫ x, f x ^ 2 ∂μ) - 2 * c * c + c ^ 2 at h0; linarith

/-- Non-vacuity on the Section V benchmark: `sumRate benchmarkParams θ > 0` for all `θ`. -/
theorem benchmarkParams_sumRate_pos (θ : Fin benchmarkParams.N → ℝ) :
    0 < sumRate benchmarkParams θ := by
  have hpos_k : ∀ k : Fin benchmarkParams.K, 0 < achievableRate benchmarkParams θ k := by
    intro k
    have hξ : 0 < benchmarkParams.ξ k := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by split_ifs <;> norm_num) _)
    have hN_pos : 0 < expNoise benchmarkParams θ k :=
      expNoise_pos benchmarkParams benchmarkParams_valid (by decide) (Or.inl hξ) θ
    have hmem : MemLp (fun ω₀ ↦ ∑ m : Fin benchmarkParams.M,
        ‖combinedChannelVec benchmarkParams θ ω₀ k m‖ ^ 2) 2 (baseMeasure benchmarkParams) :=
      memLp_finset_sum_aux Finset.univ _ fun m _ ↦
        memLp_norm_sq_two_of_four (memLp_combinedChannelVec_base benchmarkParams θ k m)
    have hS_pos : 0 < expSignal benchmarkParams θ k := by
      rw [expSignal_def]
      exact lt_of_lt_of_le (sq_pos_of_pos hN_pos)
        (by rw [expNoise_def]; exact sq_integral_le_integral_sq_prob hmem)
    have hp_pos : 0 < benchmarkParams.p k := RadioPropagation.dBmToWatts_pos 30
    have hσ_pos : 0 < benchmarkParams.σSq := RadioPropagation.dBmToWatts_pos (-104)
    have hden_pos : 0 < (∑ i ∈ Finset.univ.erase k,
          benchmarkParams.p i * expInterf benchmarkParams θ k i) +
        expHwi benchmarkParams θ k + benchmarkParams.σSq * expNoise benchmarkParams θ k :=
      add_pos_of_nonneg_of_pos (add_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (benchmarkParams_valid.p_nonneg i) (expInterf_nonneg benchmarkParams θ k i))
        (expHwi_nonneg benchmarkParams θ k)) (mul_pos hσ_pos hN_pos)
    rw [achievableRate_def]; exact Real.logb_pos (by norm_num)
      (lt_add_of_pos_right 1 (div_pos (mul_pos hp_pos hS_pos) hden_pos))
  rw [sumRate_def]; exact Finset.sum_pos (fun k _ ↦ hpos_k k)
    ⟨⟨0, by dsimp only [benchmarkParams]; norm_num⟩, Finset.mem_univ _⟩

/-- Non-vacuity of the Section III pure-NLoS scaling limit at the Section V benchmark
(`p = 1`). -/
theorem benchmarkParams_nlos_limit_pos (k : Fin benchmarkParams.K) :
    0 < nlosAsymptoticRate benchmarkParams 1 k := by
  have hν : 0 < benchmarkParams.ν :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hμ : ∀ j, 0 < benchmarkParams.μ j := fun _ ↦
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hξ : ∀ j, 0 < benchmarkParams.ξ j := fun j ↦ mul_pos (Real.rpow_pos_of_pos
    (by norm_num) _) (Real.rpow_pos_of_pos (by split_ifs <;> norm_num) _)
  have hA1 : 0 < nlosRateLimitA1 benchmarkParams k := by
    rw [nlosRateLimitA1_def]; have := hμ k; have := hξ k; positivity
  have hA3 : 0 < nlosRateLimitA3 benchmarkParams k := by
    rw [nlosRateLimitA3_def]; have := hμ k; have := hξ k; positivity
  have hA2_nn : ∀ i, 0 ≤ nlosRateLimitA2 benchmarkParams k i := fun i ↦ by
    rw [nlosRateLimitA2_def]; have := hμ k; have := hμ i; positivity
  have hσ : 0 < benchmarkParams.σSq := RadioPropagation.dBmToWatts_pos (-104)
  have hden : 0 < 1 * (1 + benchmarkParams.k_u) *
      (∑ i ∈ Finset.univ.erase k, nlosRateLimitA2 benchmarkParams k i) +
      1 * benchmarkParams.k_u * nlosRateLimitA1 benchmarkParams k +
      nlosRateLimitA3 benchmarkParams k * benchmarkParams.σSq := by
    have hku : 0 ≤ benchmarkParams.k_u := benchmarkParams_valid.k_u_nonneg
    have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, nlosRateLimitA2 benchmarkParams k i :=
      Finset.sum_nonneg fun i _ ↦ hA2_nn i
    positivity
  exact nlosAsymptoticRate_pos benchmarkParams zero_lt_one k hA1 hden

/-- HWI-oblivious system configuration setting `k_r = k_u = k_b = 0` (`HWI.tex:377`). -/
@[expose] def withoutHwi (sys : SystemParams) : SystemParams :=
  { sys with k_r := 0, k_u := 0, k_b := 0 }

/-- Definitional unfolding of `withoutHwi`. -/
theorem withoutHwi_def (sys : SystemParams) :
    withoutHwi sys = { sys with k_r := 0, k_u := 0, k_b := 0 } := rfl

/-- `withoutHwi sys` inherits `SystemParams.Valid` from `sys`. -/
theorem withoutHwi_valid (sys : SystemParams) (hvalid : sys.Valid) : (withoutHwi sys).Valid where
  wavelength_pos := hvalid.wavelength_pos
  spacing_nonneg := hvalid.spacing_nonneg
  ν_nonneg := hvalid.ν_nonneg
  ρ_nonneg := hvalid.ρ_nonneg
  μ_nonneg := hvalid.μ_nonneg
  ε_nonneg := hvalid.ε_nonneg
  ξ_nonneg := hvalid.ξ_nonneg
  p_nonneg := hvalid.p_nonneg
  k_r_nonneg := le_rfl
  k_u_nonneg := le_rfl
  k_b_nonneg := le_rfl
  σSq_nonneg := hvalid.σSq_nonneg

/-- Joint existence of HWI-aware and HWI-oblivious global maximizers of `sumRate` and `minRate`
on `[0, 2π)^N`, where the HWI-aware maximizer achieves at least the true-system rate of the
HWI-oblivious maximizer (`HWI.tex:377`, Fig. 4). -/
theorem hwi_aware_ge_hwi_oblivious (sys : SystemParams) (hvalid : sys.Valid)
    (hM : 0 < sys.M) (hσ : 0 < sys.σSq)
    (hall : ∀ k : Fin sys.K, 0 < sys.ξ k ∨ (0 < sys.ν ∧ 0 < sys.μ k ∧ 0 < sys.N)) :
    (∃ θ_hwi ∈ phaseBox sys.N, ∃ θ_obl ∈ phaseBox (withoutHwi sys).N,
      IsMaxOn (sumRate sys) (phaseBox sys.N) θ_hwi ∧
      IsMaxOn (sumRate (withoutHwi sys)) (phaseBox (withoutHwi sys).N) θ_obl ∧
      sumRate sys θ_obl ≤ sumRate sys θ_hwi) ∧
    (∃ θ_hwi ∈ phaseBox sys.N, ∃ θ_obl ∈ phaseBox (withoutHwi sys).N,
      IsMaxOn (minRate sys) (phaseBox sys.N) θ_hwi ∧
      IsMaxOn (minRate (withoutHwi sys)) (phaseBox (withoutHwi sys).N) θ_obl ∧
      minRate sys θ_obl ≤ minRate sys θ_hwi) := by
  obtain ⟨θ_sum, hθ_sum_mem, hθ_sum_max, _⟩ := exists_isMaxOn_Ico_sumRate sys hvalid hM hσ hall
  obtain ⟨θ_sum_obl, hθ_sum_obl_mem, hθ_sum_obl_max, _⟩ :=
    exists_isMaxOn_Ico_sumRate (withoutHwi sys) (withoutHwi_valid sys hvalid) hM hσ hall
  obtain ⟨θ_min, hθ_min_mem, hθ_min_max, _⟩ := exists_isMaxOn_Ico_minRate sys hvalid hM hσ hall
  obtain ⟨θ_min_obl, hθ_min_obl_mem, hθ_min_obl_max, _⟩ :=
    exists_isMaxOn_Ico_minRate (withoutHwi sys) (withoutHwi_valid sys hvalid) hM hσ hall
  exact ⟨⟨θ_sum, hθ_sum_mem, θ_sum_obl, hθ_sum_obl_mem, hθ_sum_max, hθ_sum_obl_max,
      hθ_sum_max hθ_sum_obl_mem⟩,
    ⟨θ_min, hθ_min_mem, θ_min_obl, hθ_min_obl_mem, hθ_min_max, hθ_min_obl_max,
      hθ_min_max hθ_min_obl_mem⟩⟩

private noncomputable def hwiGapParams : SystemParams where
  M := 1; N := 2; K := 2; wavelength := 1; spacing := 0; ν := 1; ρ := 1
  μ := fun k ↦ if k.1 = 0 then 1 else 0
  ε := fun k ↦ if k.1 = 0 then 1 else 0
  ξ := fun k ↦ if k.1 = 0 then 0 else 1
  ψ_rb_a := 0; ψ_rb_e := 0; φ_rb_a := 0; φ_rb_e := 0
  ψ_kr_a := fun _ ↦ 0; ψ_kr_e := fun _ ↦ 0
  p := fun k ↦ if k.1 = 0 then 2 else 1
  k_r := 0; k_u := 1; k_b := 1; σSq := 1

private lemma hwiGapParams_valid : hwiGapParams.Valid where
  wavelength_pos := zero_lt_one; spacing_nonneg := le_rfl; ν_nonneg := zero_le_one
  ρ_nonneg := zero_le_one
  μ_nonneg k := by dsimp [hwiGapParams]; split_ifs <;> norm_num
  ε_nonneg k := by dsimp [hwiGapParams]; split_ifs <;> norm_num
  ξ_nonneg k := by dsimp [hwiGapParams]; split_ifs <;> norm_num
  p_nonneg k := by dsimp [hwiGapParams]; split_ifs <;> norm_num
  k_r_nonneg := le_rfl; k_u_nonneg := zero_le_one; k_b_nonneg := zero_le_one
  σSq_nonneg := zero_le_one

private lemma hwiGap_risBs (n : Fin hwiGapParams.N) :
    risBsSteeringVec hwiGapParams n = 1 := by
  rw [risBsSteeringVec_def, uspaSteeringVector_apply]; simp [hwiGapParams]

private lemma hwiGap_userRis (k : Fin hwiGapParams.K) (n : Fin hwiGapParams.N) :
    userRisSteeringVec hwiGapParams k n = 1 := by
  rw [userRisSteeringVec_def, uspaSteeringVector_apply]; simp [hwiGapParams]

private lemma sum_fin_eq_two {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 2)
    (f : Fin n → α) :
    (∑ i : Fin n, f i) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn
  rw [Fin.sum_univ_two]
  rfl

private lemma hwiGap_sumRate_eq (θ : Fin hwiGapParams.N → ℝ)
    (hkr_val : ∀ k, phaseNoiseFourthMoment hwiGapParams k θ =
      phaseNoiseCoeff hwiGapParams k θ ^ 2) :
    let c := phaseNoiseCoeff hwiGapParams ⟨0, by simp [hwiGapParams]⟩ θ
    let s0 := (c ^ 2 + 32 * c + 92) / 16
    let i01 := (c + 6) / 4
    let n0 := (c + 6) / 4
    let h0 := (2 * s0 + i01) + 2 * (2 * s0 + i01)
    let h1 := (2 + 2 * i01) + 2 * (2 + 2 * i01)
    sumRate hwiGapParams θ = Real.logb 2 ((1 + 2 * s0 / (i01 + h0 + n0)) *
      (1 + 2 / (2 * i01 + h1 + 1))) := by
  dsimp only
  let k0 : Fin hwiGapParams.K := ⟨0, by simp [hwiGapParams]⟩
  let k1 : Fin hwiGapParams.K := ⟨1, by simp [hwiGapParams]⟩
  let c := phaseNoiseCoeff hwiGapParams k0 θ
  have hc_nn : 0 ≤ c := phaseNoiseCoeff_nonneg _ _ _
  have hK2 : hwiGapParams.K = 2 := rfl
  have hne01 : k0 ≠ k1 := by simp [Fin.ext_iff, k0, k1]
  have hne10 : k1 ≠ k0 := hne01.symm
  have he0 : Finset.univ.erase k0 = ({k1} : Finset (Fin hwiGapParams.K)) := by
    ext x; simp [Fin.ext_iff, k0, k1]; omega
  have he1 : Finset.univ.erase k1 = ({k0} : Finset (Fin hwiGapParams.K)) := by
    ext x; simp [Fin.ext_iff, k0, k1]; omega
  have ha0 : channelScale hwiGapParams k0 = 1 / 4 := by
    rw [channelScale_def]; simp [hwiGapParams, k0]; norm_num
  have ha1 : channelScale hwiGapParams k1 = 0 := by
    rw [channelScale_def]; simp [hwiGapParams, k1]
  have hM1 : (hwiGapParams.M : ℝ) = 1 := by simp [hwiGapParams]
  have hN2 : (hwiGapParams.N : ℝ) = 2 := by simp [hwiGapParams]
  have hρ1 : hwiGapParams.ρ = 1 := rfl
  have hε0 : hwiGapParams.ε k0 = 1 := by simp [hwiGapParams, k0]
  have hε1 : hwiGapParams.ε k1 = 0 := by simp [hwiGapParams, k1]
  have hξ0 : hwiGapParams.ξ k0 = 0 := by simp [hwiGapParams, k0]
  have hξ1 : hwiGapParams.ξ k1 = 1 := by simp [hwiGapParams, k1]
  have hp0 : hwiGapParams.p k0 = 2 := by simp [hwiGapParams, k0]
  have hp1 : hwiGapParams.p k1 = 1 := by simp [hwiGapParams, k1]
  have hku : hwiGapParams.k_u = 1 := rfl
  have hkb : hwiGapParams.k_b = 1 := rfl
  have hσ : hwiGapParams.σSq = 1 := rfl
  have hS0 : closedFormSignal hwiGapParams θ k0 = (c ^ 2 + 32 * c + 92) / 16 := by
    rw [closedFormSignal_def, hkr_val k0, ha0, hM1, hN2, hρ1, hε0, hξ0]
    dsimp only [c]; ring
  have hS1 : closedFormSignal hwiGapParams θ k1 = 2 := by
    rw [closedFormSignal_def, ha1, hM1, hξ1]; ring
  have hI01 : closedFormInterf hwiGapParams θ k0 k1 = (c + 6) / 4 := by
    rw [closedFormInterf_def, ha0, ha1, hM1, hN2, hρ1, hε0, hξ0, hξ1]
    dsimp only [c]; ring
  have hI10 : closedFormInterf hwiGapParams θ k1 k0 = (c + 6) / 4 := by
    rw [closedFormInterf_def, ha0, ha1, hM1, hN2, hρ1, hε0, hξ0, hξ1]
    dsimp only [c]; ring
  have hN0 : closedFormNoise hwiGapParams θ k0 = (c + 6) / 4 := by
    rw [closedFormNoise_def, ha0, hM1, hN2, hρ1, hε0, hξ0]
    dsimp only [c]; ring
  have hN1 : closedFormNoise hwiGapParams θ k1 = 1 := by
    rw [closedFormNoise_def, ha1, hM1, hξ1]; ring
  have hEC00 : closedFormEntryCrossFourth hwiGapParams θ k0 k0 = (c ^ 2 + 32 * c + 92) / 16 := by
    rw [closedFormEntryCrossFourth_def]
    simp only [↓reduceIte]
    rw [hkr_val k0, ha0, hN2, hρ1, hε0, hξ0]
    dsimp only [c]; ring
  have hEC01 : closedFormEntryCrossFourth hwiGapParams θ k0 k1 = (c + 6) / 4 := by
    rw [closedFormEntryCrossFourth_def]
    simp only [hne10, ↓reduceIte]
    rw [ha0, ha1, hN2, hρ1, hε0, hξ0, hξ1]
    dsimp only [c]; ring
  have hEC10 : closedFormEntryCrossFourth hwiGapParams θ k1 k0 = (c + 6) / 4 := by
    rw [closedFormEntryCrossFourth_def]
    simp only [hne01, ↓reduceIte]
    rw [ha0, ha1, hN2, hρ1, hε0, hξ0, hξ1]
    dsimp only [c]; ring
  have hEC11 : closedFormEntryCrossFourth hwiGapParams θ k1 k1 = 2 := by
    rw [closedFormEntryCrossFourth_def]
    simp only [↓reduceIte]
    rw [ha1, hξ1]; ring
  have hH0 : closedFormHwi hwiGapParams θ k0 =
      (2 * closedFormSignal hwiGapParams θ k0 +
        closedFormInterf hwiGapParams θ k0 k1) +
        2 * (2 * closedFormEntryCrossFourth hwiGapParams θ k0 k0 +
          closedFormEntryCrossFourth hwiGapParams θ k0 k1) := by
    rw [closedFormHwi_def, he0, Finset.sum_singleton, sum_fin_eq_two hK2]
    change hwiGapParams.k_u * (hwiGapParams.p k1 * closedFormInterf hwiGapParams θ k0 k1 +
      hwiGapParams.p k0 * closedFormSignal hwiGapParams θ k0) +
      (1 + hwiGapParams.k_u) * hwiGapParams.k_b *
      (hwiGapParams.p k0 *
          ((hwiGapParams.M : ℝ) * closedFormEntryCrossFourth hwiGapParams θ k0 k0) +
        hwiGapParams.p k1 *
          ((hwiGapParams.M : ℝ) * closedFormEntryCrossFourth hwiGapParams θ k0 k1)) = _
    rw [hku, hkb, hM1, hp0, hp1]; ring
  have hH1 : closedFormHwi hwiGapParams θ k1 =
      (2 + 2 * closedFormInterf hwiGapParams θ k1 k0) +
        2 * (2 + 2 * closedFormEntryCrossFourth hwiGapParams θ k1 k0) := by
    rw [closedFormHwi_def, he1, Finset.sum_singleton, sum_fin_eq_two hK2, hS1, hEC11]
    change hwiGapParams.k_u * (hwiGapParams.p k0 * closedFormInterf hwiGapParams θ k1 k0 +
      hwiGapParams.p k1 * 2) + (1 + hwiGapParams.k_u) * hwiGapParams.k_b *
      (hwiGapParams.p k0 *
          ((hwiGapParams.M : ℝ) * closedFormEntryCrossFourth hwiGapParams θ k1 k0) +
        hwiGapParams.p k1 * ((hwiGapParams.M : ℝ) * 2)) = _
    rw [hku, hkb, hM1, hp0, hp1]; ring
  rw [sumRate_def, sum_fin_eq_two hK2]
  change achievableRate hwiGapParams θ k0 + achievableRate hwiGapParams θ k1 = _
  rw [achievableRate_closedForm_eq _ hwiGapParams_valid,
    achievableRate_closedForm_eq _ hwiGapParams_valid, closedFormRate_def, closedFormRate_def,
    he0, he1, Finset.sum_singleton, Finset.sum_singleton, hH0, hH1, hS0, hS1, hI01, hI10, hN0,
    hN1, hEC00, hEC01, hEC10, hp0, hp1, hσ]
  rw [← Real.logb_mul (by positivity) (by positivity)]
  congr 1; dsimp only [c, k0]; field_simp

private lemma hwiGap_obl_sumRate_eq (θ : Fin (withoutHwi hwiGapParams).N → ℝ) :
    let c := phaseNoiseCoeff (withoutHwi hwiGapParams) ⟨0, by simp [withoutHwi, hwiGapParams]⟩ θ
    sumRate (withoutHwi hwiGapParams) θ =
      Real.logb 2 ((1 + 2 * ((c ^ 2 + 32 * c + 92) / 16) / ((c + 6) / 4 + (c + 6) / 4)) *
        (1 + 2 / (2 * ((c + 6) / 4) + 1))) := by
  dsimp only
  let sys0 := withoutHwi hwiGapParams
  have hv0 : sys0.Valid := withoutHwi_valid hwiGapParams hwiGapParams_valid
  have hkr0 : sys0.k_r = 0 := rfl
  have hK2 : sys0.K = 2 := rfl
  let k0 : Fin sys0.K := ⟨0, by simp [sys0, withoutHwi, hwiGapParams]⟩
  let k1 : Fin sys0.K := ⟨1, by simp [sys0, withoutHwi, hwiGapParams]⟩
  let c := phaseNoiseCoeff sys0 k0 θ
  have hc_nn : 0 ≤ c := phaseNoiseCoeff_nonneg _ _ _
  have he0 : Finset.univ.erase k0 = ({k1} : Finset (Fin sys0.K)) := by
    ext x; simp [Fin.ext_iff, k0, k1]; omega
  have he1 : Finset.univ.erase k1 = ({k0} : Finset (Fin sys0.K)) := by
    ext x; simp [Fin.ext_iff, k0, k1]; omega
  have ha0 : channelScale sys0 k0 = 1 / 4 := by
    rw [channelScale_def]; simp [sys0, withoutHwi, hwiGapParams, k0]; norm_num
  have ha1 : channelScale sys0 k1 = 0 := by
    rw [channelScale_def]; simp [sys0, withoutHwi, hwiGapParams, k1]
  have hM1 : (sys0.M : ℝ) = 1 := by simp [sys0, withoutHwi, hwiGapParams]
  have hN2 : (sys0.N : ℝ) = 2 := by simp [sys0, withoutHwi, hwiGapParams]
  have hρ1 : sys0.ρ = 1 := rfl
  have hε0 : sys0.ε k0 = 1 := by simp [sys0, withoutHwi, hwiGapParams, k0]
  have hξ0 : sys0.ξ k0 = 0 := by simp [sys0, withoutHwi, hwiGapParams, k0]
  have hξ1 : sys0.ξ k1 = 1 := by simp [sys0, withoutHwi, hwiGapParams, k1]
  have hp0 : sys0.p k0 = 2 := by simp [sys0, withoutHwi, hwiGapParams, k0]
  have hp1 : sys0.p k1 = 1 := by simp [sys0, withoutHwi, hwiGapParams, k1]
  have hσ : sys0.σSq = 1 := rfl
  have hS0 : closedFormSignal sys0 θ k0 = (c ^ 2 + 32 * c + 92) / 16 := by
    rw [closedFormSignal_def, phaseNoiseFourthMoment_of_kr_zero sys0 hkr0, ha0,
      hM1, hN2, hρ1, hε0, hξ0]
    dsimp only [c]; ring
  have hS1 : closedFormSignal sys0 θ k1 = 2 := by
    rw [closedFormSignal_def, ha1, hM1, hξ1]; ring
  have hI01 : closedFormInterf sys0 θ k0 k1 = (c + 6) / 4 := by
    rw [closedFormInterf_def, ha0, ha1, hM1, hN2, hρ1, hε0, hξ0, hξ1]
    dsimp only [c]; ring
  have hI10 : closedFormInterf sys0 θ k1 k0 = (c + 6) / 4 := by
    rw [closedFormInterf_def, ha0, ha1, hM1, hN2, hρ1, hε0, hξ0, hξ1]
    dsimp only [c]; ring
  have hN0 : closedFormNoise sys0 θ k0 = (c + 6) / 4 := by
    rw [closedFormNoise_def, ha0, hM1, hN2, hρ1, hε0, hξ0]
    dsimp only [c]; ring
  have hN1 : closedFormNoise sys0 θ k1 = 1 := by
    rw [closedFormNoise_def, ha1, hM1, hξ1]; ring
  have hH0 : closedFormHwi sys0 θ k0 = 0 := by
    rw [closedFormHwi_def]; simp [sys0, withoutHwi]
  have hH1 : closedFormHwi sys0 θ k1 = 0 := by
    rw [closedFormHwi_def]; simp [sys0, withoutHwi]
  rw [sumRate_def, sum_fin_eq_two hK2]
  change achievableRate sys0 θ k0 + achievableRate sys0 θ k1 = _
  rw [achievableRate_closedForm_eq _ hv0, achievableRate_closedForm_eq _ hv0,
    closedFormRate_def, closedFormRate_def, he0, he1, Finset.sum_singleton,
    Finset.sum_singleton, hH0, hH1, hS0, hS1, hI01, hI10, hN0, hN1, hp0, hp1, hσ]
  rw [← Real.logb_mul (by positivity) (by positivity)]
  congr 1; dsimp only [c, sys0, k0] at hc_nn ⊢; field_simp; ring

/-- Strict HWI-aware superiority matching Fig. 4 (`HWI.tex:377`): there exists a valid
nondegenerate system (`M, N, K, σ^2, p_k, k_u, k_b > 0` and nondegenerate user channels) where
optimizing `withoutHwi sys` yields a strictly suboptimal phase `θ_obl` relative to
`sumRate sys θ_hwi`. -/
theorem exists_hwi_aware_strictly_gt_hwi_oblivious :
    ∃ (sys : SystemParams) (θ_hwi θ_obl : Fin sys.N → ℝ),
      sys.Valid ∧ 0 < sys.M ∧ 0 < sys.N ∧ 0 < sys.K ∧ 0 < sys.σSq ∧
      0 < sys.k_u ∧ 0 < sys.k_b ∧ (∀ k : Fin sys.K, 0 < sys.p k) ∧
      (∀ k : Fin sys.K, 0 < sys.ξ k ∨ (0 < sys.ν ∧ 0 < sys.μ k ∧ 0 < sys.N)) ∧
      θ_hwi ∈ phaseBox sys.N ∧ θ_obl ∈ phaseBox (withoutHwi sys).N ∧
      IsMaxOn (sumRate sys) (phaseBox sys.N) θ_hwi ∧
      IsMaxOn (sumRate (withoutHwi sys)) (phaseBox (withoutHwi sys).N) θ_obl ∧
      sumRate sys θ_obl < sumRate sys θ_hwi := by
  have hall : ∀ k : Fin hwiGapParams.K,
      0 < hwiGapParams.ξ k ∨ (0 < hwiGapParams.ν ∧ 0 < hwiGapParams.μ k ∧ 0 < hwiGapParams.N) :=
    fun k ↦ by fin_cases k <;> simp [hwiGapParams]
  obtain ⟨θ_hwi, hθ_hwi_mem, hθ_hwi_max, _⟩ :=
    exists_isMaxOn_Ico_sumRate hwiGapParams hwiGapParams_valid zero_lt_one zero_lt_one hall
  let θ_obl : Fin hwiGapParams.N → ℝ := fun _ ↦ 0
  let θ_obl0 : Fin (withoutHwi hwiGapParams).N → ℝ := fun _ ↦ 0
  let θ_alt : Fin hwiGapParams.N → ℝ := fun n ↦ if n.1 = 0 then 0 else Real.pi
  have hθ_obl_mem : θ_obl ∈ phaseBox (withoutHwi hwiGapParams).N := fun _ _ ↦
    ⟨le_rfl, by positivity⟩
  have hθ_alt_mem : θ_alt ∈ phaseBox hwiGapParams.N := fun n _ ↦ by
    dsimp only [θ_alt]
    split_ifs
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hN2 : hwiGapParams.N = 2 := rfl
  have hN2_0 : (withoutHwi hwiGapParams).N = 2 := rfl
  have hkr : hwiGapParams.k_r = 0 := rfl
  have hkr0 : (withoutHwi hwiGapParams).k_r = 0 := rfl
  have hc_obl : phaseNoiseCoeff hwiGapParams ⟨0, by simp [hwiGapParams]⟩ θ_obl = 4 := by
    rw [phaseNoiseCoeff_def, risAngleProj_risPhaseMatrix, sum_fin_eq_two hN2]
    simp_rw [hwiGap_risBs, hwiGap_userRis]
    dsimp only [θ_obl]
    rw [hkr]
    simp; norm_num
  have hc_obl0 :
      phaseNoiseCoeff (withoutHwi hwiGapParams) ⟨0, by simp [withoutHwi, hwiGapParams]⟩ θ_obl0 =
        4 := by
    rw [phaseNoiseCoeff_def, risAngleProj_risPhaseMatrix, sum_fin_eq_two hN2_0]
    simp_rw [risBsSteeringVec_def, userRisSteeringVec_def, uspaSteeringVector_apply]
    dsimp only [θ_obl0]
    rw [hkr0]
    simp [withoutHwi, hwiGapParams]; norm_num
  have hc_alt : phaseNoiseCoeff hwiGapParams ⟨0, by simp [hwiGapParams]⟩ θ_alt = 0 := by
    rw [phaseNoiseCoeff_def, risAngleProj_risPhaseMatrix, sum_fin_eq_two hN2]
    simp_rw [hwiGap_risBs, hwiGap_userRis]
    dsimp only [θ_alt]
    rw [hkr]
    simp [Complex.exp_pi_mul_I]
  have hobl_max0 : IsMaxOn (sumRate (withoutHwi hwiGapParams))
      (phaseBox (withoutHwi hwiGapParams).N) θ_obl0 := by
    intro θ _
    change sumRate (withoutHwi hwiGapParams) θ ≤ sumRate (withoutHwi hwiGapParams) θ_obl0
    rw [hwiGap_obl_sumRate_eq θ, hwiGap_obl_sumRate_eq θ_obl0, hc_obl0]
    set c := phaseNoiseCoeff (withoutHwi hwiGapParams) ⟨0, by simp [withoutHwi, hwiGapParams]⟩ θ
    have hc_nn : 0 ≤ c := phaseNoiseCoeff_nonneg _ _ _
    have hc_le : c ≤ 4 := by
      dsimp only [c]; rw [phaseNoiseCoeff_def]
      rw [hkr0, zero_mul, Real.sinc_zero, one_pow, one_mul, sub_self, zero_mul, add_zero,
        risAngleProj_risPhaseMatrix]
      have hb : ‖∑ n : Fin (withoutHwi hwiGapParams).N,
          star (risBsSteeringVec (withoutHwi hwiGapParams) n) *
            Complex.exp ((θ n : ℂ) * Complex.I) *
            userRisSteeringVec (withoutHwi hwiGapParams)
              ⟨0, by simp [withoutHwi, hwiGapParams]⟩ n‖ ≤ 2 := by
        calc _ ≤ ∑ n : Fin (withoutHwi hwiGapParams).N,
              ‖star (risBsSteeringVec (withoutHwi hwiGapParams) n) *
                Complex.exp ((θ n : ℂ) * Complex.I) *
                userRisSteeringVec (withoutHwi hwiGapParams)
                  ⟨0, by simp [withoutHwi, hwiGapParams]⟩ n‖ := norm_sum_le _ _
          _ = 2 := by
              simp [norm_risBsSteeringVec, norm_userRisSteeringVec,
                Complex.norm_exp_ofReal_mul_I, hN2_0]
      nlinarith [norm_nonneg (∑ n : Fin (withoutHwi hwiGapParams).N,
        star (risBsSteeringVec (withoutHwi hwiGapParams) n) *
          Complex.exp ((θ n : ℂ) * Complex.I) *
          userRisSteeringVec (withoutHwi hwiGapParams)
            ⟨0, by simp [withoutHwi, hwiGapParams]⟩ n)]
    have hnum_pos : 0 < (1 + 2 * ((c ^ 2 + 32 * c + 92) / 16) / ((c + 6) / 4 + (c + 6) / 4)) *
        (1 + 2 / (2 * ((c + 6) / 4) + 1)) := by positivity
    refine Real.logb_le_logb_of_le (by norm_num) hnum_pos ?_
    have hd1 : (0 : ℝ) < c + 6 := by linarith
    have hd2 : (0 : ℝ) < c + 8 := by linarith
    have hdiff : (1 + 2 * (((4 : ℝ) ^ 2 + 32 * 4 + 92) / 16) / ((4 + 6) / 4 + (4 + 6) / 4)) *
        (1 + 2 / (2 * ((4 + 6) / 4) + 1)) -
        (1 + 2 * ((c ^ 2 + 32 * c + 92) / 16) / ((c + 6) / 4 + (c + 6) / 4)) *
          (1 + 2 / (2 * ((c + 6) / 4) + 1)) =
        (4 - c) * (5 * c ^ 2 + 76 * c + 468) / (20 * (c + 6) * (c + 8)) := by
      field_simp; ring
    have hq : 0 ≤ (4 - c) * (5 * c ^ 2 + 76 * c + 468) / (20 * (c + 6) * (c + 8)) := by
      have h4c : 0 ≤ 4 - c := sub_nonneg.mpr hc_le
      have hpoly : 0 ≤ 5 * c ^ 2 + 76 * c + 468 := by positivity
      positivity
    linarith
  have hobl_max : IsMaxOn (sumRate (withoutHwi hwiGapParams))
      (phaseBox (withoutHwi hwiGapParams).N) θ_obl := hobl_max0
  have hlt_alt : sumRate hwiGapParams θ_obl < sumRate hwiGapParams θ_alt := by
    have hk4 : ∀ ψ k, phaseNoiseFourthMoment hwiGapParams k ψ =
        phaseNoiseCoeff hwiGapParams k ψ ^ 2 := fun ψ k ↦
      phaseNoiseFourthMoment_of_kr_zero hwiGapParams rfl k ψ
    rw [hwiGap_sumRate_eq θ_obl (hk4 θ_obl), hwiGap_sumRate_eq θ_alt (hk4 θ_alt), hc_obl, hc_alt]
    refine Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hp_pos : ∀ k : Fin hwiGapParams.K, 0 < hwiGapParams.p k := fun k ↦ by
    fin_cases k <;> simp [hwiGapParams]
  exact ⟨hwiGapParams, θ_hwi, θ_obl, hwiGapParams_valid, by decide, by decide, by decide,
    zero_lt_one, by simp [hwiGapParams], by simp [hwiGapParams], hp_pos, hall,
    hθ_hwi_mem, hθ_obl_mem, hθ_hwi_max, hobl_max,
    lt_of_lt_of_le hlt_alt (hθ_hwi_max hθ_alt_mem)⟩

end

end Papers.arxiv_2110_06439

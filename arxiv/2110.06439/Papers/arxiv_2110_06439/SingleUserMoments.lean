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

public import Papers.arxiv_2110_06439.Defs
public import Papers.arxiv_2110_06439.Moments
public import Papers.arxiv_2110_06439.GaussianTools
public import Papers.arxiv_2110_06439.ChannelMoments
public import Papers.arxiv_2110_06439.HwiDerivations
public import Papers.arxiv_2110_06439.GaussianFourthMoments
import Mathlib.Algebra.Order.Chebyshev

/-!
# Appendix A.1 Component Cross Projections & MRC Signal/Noise Powers

Formalizes Appendix A.1 component projections compiled eqs. (26)–(27) (``,
``), combined channel projection `gChan` on `ChanSpace`, and the MRC signal and noise
power expectations for Section III (`HWI.tex:190-214`) of Dai et al., `arXiv:2110.06439v1`.
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

private noncomputable abbrev cgPi (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi fun _ : ι ↦ complexGaussian1D 0 1

private lemma star_mul_self_eq (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma norm_exp_add_I' (x y : ℝ) : ‖Complex.exp (((x : ℂ) + y) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_add]; exact Complex.norm_exp_ofReal_mul_I _

private lemma memLp_star {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (fun x ↦ star (f x)) p μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private lemma int_pow4 {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : MemLp f 4 μ) : Integrable (fun x ↦ ‖f x‖ ^ 4) μ := by
  simpa using hf.integrable_norm_rpow (by norm_num) (by simp)

private lemma memLp_eval_cgPi {ι : Type*} [Fintype ι] (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ z i) p (cgPi ι) :=
  memLp_eval_pi (fun _ : ι ↦ complexGaussian1D 0 1) i (memLp_id_complexGaussian1D 0 1 p hp)

/-! ### 1. Appendix A.1 Component Cross Projections (Compiled Eqs. (26)–(27)) -/

private lemma integral_re_ris_mul_star_direct_sq_gen (sys : SystemParams)
    (f : RisSpace sys → ℂ) (hf : MemLp f 4 (risMeas sys)) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀ : BaseSample sys, ((f (ω₀.1, ω₀.2.1, ω₀.2.2.1) * star (ω₀.2.2.2.1 k m)).re) ^ 2
      ∂baseMeasure sys) = (1 / 2 : ℝ) * ∫ q : RisSpace sys, ‖f q‖ ^ 2 ∂risMeas sys := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hint : Integrable (fun p : ChanSpace sys ↦ ((f p.1 * star (p.2 k m)).re) ^ 2)
      (chanMeas sys) :=
    (integrable_norm_sq_of_memLp_two (Complex.reCLM.comp_memLp'
      ((chanMeas_def sys ▸ memLp_comp_measurePreserving measurePreserving_fst hf).mul
      (chanMeas_def sys ▸ directNlosMeas_def sys ▸ memLp_star (memLp_comp_measurePreserving
        measurePreserving_snd (memLp_pi_pi_entry k m 4 (by simp))))))).congr
      (ae_of_all _ fun _ ↦ by dsimp only; simp [Real.norm_eq_abs, sq_abs])
  rw [integral_baseMeasure_ris_dir sys (fun q d ↦ ((f q * star (d k m)).re) ^ 2) hint]
  simp_rw [show ∀ q : RisSpace sys, (∫ d : Fin sys.K → Fin sys.M → ℂ,
      ((f q * star (d k m)).re) ^ 2 ∂directNlosMeas sys) = (1 / 2 : ℝ) * ‖f q‖ ^ 2 from
    fun q ↦ by rw [directNlosMeas_def, integral_eval_pi_pi k m
      (fun z : ℂ ↦ ((f q * star z).re) ^ 2) (by fun_prop),
      integral_re_mul_star_sq_complexGaussian1D_zero (f q) zero_le_one], integral_const_mul]

/-- Compiled eq. (27) term 1 (``):
`E[(\mathrm{Re}(v^1_{k_m} \tilde{d}_{k_m}^*))^2] = (1/2) \rho \varepsilon_k c_k`. -/
theorem integral_re_risComp1_mul_star_direct_sq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ((risComp1 sys θ ω₀ k m * star (ω₀.2.2.2.1 k m)).re) ^ 2 ∂baseMeasure sys) =
      (1 / 2 : ℝ) * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ := by
  let f : RisSpace sys → ℂ := fun q ↦ (Real.sqrt (sys.ρ * sys.ε k) : ℂ) *
    bsSteeringVec sys m * risAngleProj sys k (noisyRisPhaseMatrix θ q.1)
  have hf : MemLp f 4 (risMeas sys) := (memLp_top_of_bound (by
      simp only [f, risAngleProj_noisyRisPhaseMatrix]; fun_prop)
    (Real.sqrt (sys.ρ * sys.ε k) * sys.N) (ae_of_all _ fun q ↦ by
      simp only [f, norm_mul, norm_bsSteeringVec, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_risAngleProj_le sys k θ q.1)
        (Real.sqrt_nonneg _))).mono_exponent (by simp)
  simp_rw [show ∀ ω₀ : BaseSample sys, risComp1 sys θ ω₀ k m = f (ω₀.1, ω₀.2.1, ω₀.2.2.1)
    from fun _ ↦ risComp1_apply _ _ _ _ _]
  rw [integral_re_ris_mul_star_direct_sq_gen sys f hf k m]
  simp_rw [show ∀ q : RisSpace sys, ‖f q‖ ^ 2 = (sys.ρ * sys.ε k) *
      ‖risAngleProj sys k (noisyRisPhaseMatrix θ q.1)‖ ^ 2 from fun _ ↦ by
    simp [f, mul_pow, Real.sq_sqrt (mul_nonneg hvalid.ρ_nonneg (hvalid.ε_nonneg k))]]
  rw [integral_const_mul, risMeas_def, integral_measurePreserving measurePreserving_fst
      (by fun_prop) (fun t ↦ ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2)
      ((continuous_risAngleProj_noisy sys θ k).norm.pow 2).aestronglyMeasurable,
    θNoiseMeas_def, integral_risAngleProj_norm_sq sys hvalid θ k]; ring

private lemma integral_re_risComp_single_sum (sys : SystemParams) (k : Fin sys.K) (m : Fin sys.M)
    (a : ℂ) (c : (Fin sys.N → ℝ) → Fin sys.N → ℂ) (hc : ∀ n, Continuous fun t ↦ c t n)
    (hcn : ∀ t n, ‖c t n‖ = 1) (proj : ((Fin sys.M → Fin sys.N → ℂ) ×
      (Fin sys.K → Fin sys.N → ℂ)) → Fin sys.N → ℂ)
    (hmp : MeasurePreserving proj ((risBsNlosMeas sys).prod (userRisNlosMeas sys))
      (cgPi (Fin sys.N)))
    (hm_p : Measurable proj)
    (hmem : ∀ n, MemLp (fun q : RisSpace sys ↦ proj q.2 n) 4 (risMeas sys))
    (hcomp : BaseSample sys → ℂ) (heq : ∀ ω₀, hcomp ω₀ = a * ∑ n, c ω₀.1 n *
      proj (ω₀.2.1, ω₀.2.2.1) n) :
    (∫ ω₀, ((hcomp ω₀ * star (ω₀.2.2.2.1 k m)).re) ^ 2 ∂baseMeasure sys) =
      (1 / 2 : ℝ) * ‖a‖ ^ 2 * (sys.N : ℝ) := by
  let _ : ENNReal.HolderTriple ⊤ 4 4 := ⟨by simp⟩
  let f : RisSpace sys → ℂ := fun q ↦ a * ∑ n, c q.1 n * proj q.2 n
  have hf : MemLp f 4 (risMeas sys) := (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
    (memLp_top_of_bound ((hc n).comp continuous_fst).aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ (hcn q.1 n).le)).mul (hmem n)).const_mul _
  simp_rw [show ∀ ω₀ : BaseSample sys, hcomp ω₀ = f (ω₀.1, ω₀.2.1, ω₀.2.2.1) from heq]
  rw [integral_re_ris_mul_star_direct_sq_gen sys f hf k m, risMeas_def,
    integral_prod _ (risMeas_def sys ▸ integrable_norm_sq_of_four hf)]
  simp_rw [show ∀ t : Fin sys.N → ℝ, (∫ r : (Fin sys.M → Fin sys.N → ℂ) ×
      (Fin sys.K → Fin sys.N → ℂ), ‖f (t, r)‖ ^ 2 ∂(risBsNlosMeas sys).prod
      (userRisNlosMeas sys)) = ‖a‖ ^ 2 * sys.N from fun t ↦ by
    rw [show (fun r : (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ) ↦ ‖f (t, r)‖ ^ 2)
        = fun r ↦ ‖a‖ ^ 2 * ‖∑ n, c t n * proj r n‖ ^ 2 from funext fun _ ↦ by simp [f, mul_pow],
      integral_const_mul, integral_measurePreserving hmp hm_p
        (fun v : Fin sys.N → ℂ ↦ ‖∑ n, c t n * v n‖ ^ 2) (by fun_prop : Continuous _
        ).aestronglyMeasurable,
      integral_norm_sq_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one)]; simp [hcn],
    integral_const, probReal_univ, one_smul]; ring

/-- Compiled eq. (27) term 2 (``):
`E[(\mathrm{Re}(v^2_{k_m} \tilde{d}_{k_m}^*))^2] = (1/2) \rho N`. -/
theorem integral_re_risComp2_mul_star_direct_sq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ((risComp2 sys θ ω₀ k m * star (ω₀.2.2.2.1 k m)).re) ^ 2 ∂baseMeasure sys) =
      (1 / 2 : ℝ) * sys.ρ * (sys.N : ℝ) := by
  simpa [norm_mul, norm_bsSteeringVec, Real.sq_sqrt hvalid.ρ_nonneg] using
    integral_re_risComp_single_sum sys k m ((Real.sqrt sys.ρ : ℂ) * bsSteeringVec sys m)
      (fun t n ↦ star (risBsSteeringVec sys n) *
        Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I))
      (fun _ ↦ by fun_prop) (fun _ _ ↦ by simp [norm_exp_add_I']) (fun r ↦ r.2 k)
      ((measurePreserving_eval (fun _ : Fin sys.K ↦ cgPi (Fin sys.N)) k).comp
        (userRisNlosMeas_def sys ▸ measurePreserving_snd))
      (by fun_prop) (fun n ↦ memLp_rish sys k n 4 (by simp))
      (fun ω₀ ↦ risComp2 sys θ ω₀ k m) (fun _ ↦ risComp2_apply _ _ _ _ _)

/-- Compiled eq. (27) term 3 (``):
`E[(\mathrm{Re}(v^3_{k_m} \tilde{d}_{k_m}^*))^2] = (1/2) \varepsilon_k N`. -/
theorem integral_re_risComp3_mul_star_direct_sq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ((risComp3 sys θ ω₀ k m * star (ω₀.2.2.2.1 k m)).re) ^ 2 ∂baseMeasure sys) =
      (1 / 2 : ℝ) * sys.ε k * (sys.N : ℝ) := by
  simpa [Real.sq_sqrt (hvalid.ε_nonneg k)] using
    integral_re_risComp_single_sum sys k m (Real.sqrt (sys.ε k) : ℂ)
      (fun t n ↦ Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I) * userRisSteeringVec sys k n)
      (fun _ ↦ by fun_prop) (fun _ _ ↦ by simp [norm_exp_add_I']) (fun r ↦ r.1 m)
      ((measurePreserving_eval (fun _ : Fin sys.M ↦ cgPi (Fin sys.N)) m).comp
        (risBsNlosMeas_def sys ▸ measurePreserving_fst))
      (by fun_prop) (fun n ↦ memLp_risH sys m n 4 (by simp))
      (fun ω₀ ↦ risComp3 sys θ ω₀ k m) (fun ω₀ ↦ by
        rw [risComp3_apply]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Compiled eq. (27) term 4 (``):
`E[(\mathrm{Re}(v^4_{k_m} \tilde{d}_{k_m}^*))^2] = (1/2) N`. -/
theorem integral_re_risComp4_mul_star_direct_sq (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ((risComp4 sys θ ω₀ k m * star (ω₀.2.2.2.1 k m)).re) ^ 2 ∂baseMeasure sys) =
      (1 / 2 : ℝ) * (sys.N : ℝ) := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
  let _ : ENNReal.HolderTriple 8 ⊤ 8 := ⟨by simp⟩
  let f : RisSpace sys → ℂ := fun q ↦
    ∑ n, q.2.1 m n * Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) * q.2.2 k n
  have hf : MemLp f 4 (risMeas sys) := memLp_finset_sum_aux Finset.univ _ fun n _ ↦
    ((memLp_risH sys m n 8 (by simp)).mul (memLp_risExp sys θ n) : MemLp _ 8 (risMeas sys)).mul
      (memLp_rish sys k n 8 (by simp))
  have hi23 : ∀ t, Integrable (fun r : (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ) ↦
      ‖f (t, r)‖ ^ 2) ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := fun t ↦
    integrable_norm_sq_of_four (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
      ((memLp_risProd_H sys m n 8 (by simp)).mul_const
        (Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I))).mul
        (memLp_risProd_h sys k n 8 (by simp)))
  simp_rw [show ∀ ω₀ : BaseSample sys, risComp4 sys θ ω₀ k m = f (ω₀.1, ω₀.2.1, ω₀.2.2.1)
    from fun _ ↦ risComp4_apply _ _ _ _ _]
  rw [integral_re_ris_mul_star_direct_sq_gen sys f hf k m,
    integral_risMeas_θHh sys _ (integrable_norm_sq_of_four hf) hi23]
  simp_rw [show ∀ t : Fin sys.N → ℝ, (∫ H, ∫ h, ‖f (t, H, h)‖ ^ 2 ∂userRisNlosMeas sys
      ∂risBsNlosMeas sys) = sys.N from fun t ↦ by
    simp_rw [show ∀ H : Fin sys.M → Fin sys.N → ℂ, (∫ h, ‖f (t, H, h)‖ ^ 2
        ∂userRisNlosMeas sys) = ∑ n : Fin sys.N, ‖H m n‖ ^ 2 from fun H ↦ by
      rw [show (fun h : Fin sys.K → Fin sys.N → ℂ ↦ ‖f (t, H, h)‖ ^ 2) = fun h ↦
          ‖∑ n, (H m n * Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) * h k n‖ ^ 2 from rfl,
        userRisNlosMeas_def, integral_eval_pi_row k (fun hk ↦
          ‖∑ n, (H m n * Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) * hk n‖ ^ 2)
          (by fun_prop),
        integral_norm_sq_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one)]; simp [norm_exp_add_I']]
    rw [risBsNlosMeas_def, integral_eval_pi_row m (fun Hm : Fin sys.N → ℂ ↦ ∑ n, ‖Hm n‖ ^ 2)
      (by fun_prop), integral_finset_sum_integrable Finset.univ _ fun n _ ↦
      integrable_eval_pi (fun _ : Fin sys.N ↦ complexGaussian1D 0 1) n
        (integrable_norm_sq_complexGaussian1D 0 1)]
    simp_rw [show ∀ n, (∫ Hm : Fin sys.N → ℂ, ‖Hm n‖ ^ 2 ∂cgPi (Fin sys.N)) = 1 from fun n ↦ by
      rw [integral_eval_pi (fun _ : Fin sys.N ↦ complexGaussian1D 0 1) n (fun w : ℂ ↦ ‖w‖ ^ 2)
        (by fun_prop), integral_norm_sq_complexGaussian1D zero_le_one]]; simp,
    integral_const, probReal_univ, one_smul]

/-- Compiled eq. (26) (``): split of `E[(\mathrm{Re}(v_{k_m} d_{k_m}^*))^2]` across
`v^1..v^4`. -/
theorem integral_re_risChannelElem_mul_star_direct_sq_eq_sum (sys : SystemParams)
    (hvalid : sys.Valid) (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ((risChannelElem sys θ ω₀ k m * star (directChannel sys ω₀ k m)).re) ^ 2
      ∂baseMeasure sys) = channelScale sys k * sys.ξ k *
        ((∫ ω₀, ((risComp1 sys θ ω₀ k m * star (ω₀.2.2.2.1 k m)).re) ^ 2 ∂baseMeasure sys) +
         (∫ ω₀, ((risComp2 sys θ ω₀ k m * star (ω₀.2.2.2.1 k m)).re) ^ 2 ∂baseMeasure sys) +
         (∫ ω₀, ((risComp3 sys θ ω₀ k m * star (ω₀.2.2.2.1 k m)).re) ^ 2 ∂baseMeasure sys) +
         (∫ ω₀, ((risComp4 sys θ ω₀ k m * star (ω₀.2.2.2.1 k m)).re) ^ 2 ∂baseMeasure sys)) := by
  rw [integral_re_risChannelElem_mul_star_direct_sq sys hvalid θ k m,
    integral_re_risComp1_mul_star_direct_sq sys hvalid θ k m,
    integral_re_risComp2_mul_star_direct_sq sys hvalid θ k m,
    integral_re_risComp3_mul_star_direct_sq sys hvalid θ k m,
    integral_re_risComp4_mul_star_direct_sq sys θ k m]; ring

/-! ### 2. `ChanSpace` Projections & MRC Signal / Noise Powers -/

/-- Combined channel vector entry `g_{k_m}` viewed as a map on `ChanSpace sys`. -/
noncomputable def gChan (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K)
    (m : Fin sys.M) (p : ChanSpace sys) : ℂ :=
  (Real.sqrt (sys.ξ k) : ℂ) * p.2 k m + risElemOnRis sys θ k m p.1

/-- Definitional unfolding lemma for `gChan`. -/
lemma gChan_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M)
    (p : ChanSpace sys) :
    gChan sys θ k m p = (Real.sqrt (sys.ξ k) : ℂ) * p.2 k m + risElemOnRis sys θ k m p.1 := by
  unfold gChan; rfl

/-- Continuity of `gChan` on `ChanSpace sys`. -/
lemma continuous_gChan (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K)
    (m : Fin sys.M) : Continuous (gChan sys θ k m) := by
  unfold gChan
  exact Continuous.add (by fun_prop) ((continuous_risElemOnRis sys θ k m).comp continuous_fst)

/-- Equivalence between `combinedChannelVec` and `gChan`. -/
lemma combinedChannelVec_eq_gChan (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K)
    (m : Fin sys.M) (ω₀ : BaseSample sys) :
    combinedChannelVec sys θ ω₀ k m =
      gChan sys θ k m ((ω₀.1, ω₀.2.1, ω₀.2.2.1), ω₀.2.2.2.1) := by
  rw [gChan_def, combinedChannelVec_eq_direct_add_ris, directChannel_apply,
    risChannelElem_eq_risElemOnRis]

/-- `MemLp` (`4`) for the combined channel entry `gChan` on `chanMeas sys`. -/
lemma memLp_gChan (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    MemLp (gChan sys θ k m) 4 (chanMeas sys) :=
  (((chanMeas_def sys ▸ directNlosMeas_def sys ▸ memLp_comp_measurePreserving
    measurePreserving_snd (memLp_pi_pi_entry k m 4 (by simp))).const_mul _).add
    (chanMeas_def sys ▸ memLp_comp_measurePreserving measurePreserving_fst
      (memLp_risElemOnRis sys θ k m))).ae_eq (ae_of_all _ fun p ↦ (gChan_def sys θ k m p).symm)

/-- Marginalization of `baseMeasure sys` to `(ChanSpace sys, tail)`. -/
lemma integral_baseMeasure_chan_tail {Y : Type*} [MeasurableSpace Y] (sys : SystemParams)
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (π : (Fin sys.K → ℂ) × (Fin sys.K → ℂ) × (Fin sys.M → ℂ) → Y)
    (hπ : MeasurePreserving π ((signalMeas sys).prod ((txDistMeas sys).prod (awgnMeas sys))) ν)
    (hm : Measurable π) (f : ChanSpace sys → Y → ℝ)
    (hf : Integrable (fun q : ChanSpace sys × Y ↦ f q.1 q.2) ((chanMeas sys).prod ν)) :
    (∫ ω₀ : BaseSample sys, f ((ω₀.1, ω₀.2.1, ω₀.2.2.1), ω₀.2.2.2.1) (π ω₀.2.2.2.2)
      ∂baseMeasure sys) = ∫ p, ∫ y, f p y ∂ν ∂chanMeas sys := by
  have hb : baseMeasure sys = (θNoiseMeas sys).prod ((risBsNlosMeas sys).prod
      ((userRisNlosMeas sys).prod ((directNlosMeas sys).prod
        ((signalMeas sys).prod ((txDistMeas sys).prod (awgnMeas sys)))))) := by
    rw [baseMeasure_def, θNoiseMeas_def, risBsNlosMeas_def, userRisNlosMeas_def,
      directNlosMeas_def, signalMeas_def, txDistMeas_def, awgnMeas_def]
  have hmp : MeasurePreserving (fun ω₀ : BaseSample sys ↦
      (((ω₀.1, ω₀.2.1, ω₀.2.2.1), ω₀.2.2.2.1), π ω₀.2.2.2.2)) (baseMeasure sys)
      ((chanMeas sys).prod ν) := by
    rw [chanMeas_def, risMeas_def]
    exact (((mp_prod_assoc_symm (θNoiseMeas sys) ((risBsNlosMeas sys).prod (userRisNlosMeas sys))
      (directNlosMeas sys)).prod (MeasurePreserving.id ν)).comp
      (((MeasurePreserving.id (θNoiseMeas sys)).prod (mp_prod_assoc_symm (risBsNlosMeas sys)
        (userRisNlosMeas sys) (directNlosMeas sys))).prod (MeasurePreserving.id ν))).comp
      ((mp_prod_assoc_symm (θNoiseMeas sys) ((risBsNlosMeas sys).prod
        ((userRisNlosMeas sys).prod (directNlosMeas sys))) ν).comp
      (((MeasurePreserving.id (θNoiseMeas sys)).prod (mp_prod_assoc_symm (risBsNlosMeas sys)
        ((userRisNlosMeas sys).prod (directNlosMeas sys)) ν)).comp
      (((MeasurePreserving.id (θNoiseMeas sys)).prod
        ((MeasurePreserving.id (risBsNlosMeas sys)).prod
        (mp_prod_assoc_symm (userRisNlosMeas sys) (directNlosMeas sys) ν))).comp
      (hb ▸ (MeasurePreserving.id (θNoiseMeas sys)).prod ((MeasurePreserving.id
        (risBsNlosMeas sys)).prod ((MeasurePreserving.id (userRisNlosMeas sys)).prod
        ((MeasurePreserving.id (directNlosMeas sys)).prod hπ)))))))
  rw [integral_measurePreserving hmp (by fun_prop) (fun q ↦ f q.1 q.2) hf.1, integral_prod _ hf]

/-- MRC Signal term expectation equals `p_k * expSignal sys θ k`
(`HWI.tex`, compiled eqs. (10)–(11)). -/
theorem integral_mrcSignal_norm_sq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    (∫ ω₀ : BaseSample sys, ‖(∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
        combinedChannelVec sys θ ω₀ k m) * (Real.sqrt (sys.p k) : ℂ) * ω₀.2.2.2.2.1 k‖ ^ 2
      ∂baseMeasure sys) = sys.p k * expSignal sys θ k := by
  have hg2 : Integrable (fun p : ChanSpace sys ↦
      (∑ m : Fin sys.M, ‖gChan sys θ k m p‖ ^ 2) ^ 2) (chanMeas sys) := by
    have hmem : MemLp (fun p : ChanSpace sys ↦ ∑ m : Fin sys.M, ‖gChan sys θ k m p‖ ^ 2) 2
        (chanMeas sys) :=
      memLp_finset_sum_aux Finset.univ _ fun m _ ↦ memLp_norm_sq_two_of_four (memLp_gChan sys θ k m)
    exact (integrable_norm_sq_of_memLp_two hmem).congr (ae_of_all _ fun p ↦ by
      dsimp only; rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
  have hx := signalMeas_def sys ▸ integrable_eval_pi (fun _ : Fin sys.K ↦ complexGaussian1D 0 1) k
    (integrable_norm_sq_complexGaussian1D 0 1)
  let F : ChanSpace sys → (Fin sys.K → ℂ) → ℝ := fun p x ↦
    ‖(∑ m : Fin sys.M, star (gChan sys θ k m p) * gChan sys θ k m p) *
      (Real.sqrt (sys.p k) : ℂ) * x k‖ ^ 2
  have hFeq : ∀ p x, F p x = (‖(Real.sqrt (sys.p k) : ℂ)‖ ^ 2 *
      (∑ m : Fin sys.M, ‖gChan sys θ k m p‖ ^ 2) ^ 2) * ‖x k‖ ^ 2 := fun p x ↦ by
    have hs : (∑ m, star (gChan sys θ k m p) * gChan sys θ k m p) =
        ((∑ m, ‖gChan sys θ k m p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ star_mul_self_eq _
    simp only [F, hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; ring
  rw [show (fun ω₀ : BaseSample sys ↦ ‖(∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
        combinedChannelVec sys θ ω₀ k m) * (Real.sqrt (sys.p k) : ℂ) * ω₀.2.2.2.2.1 k‖ ^ 2) =
      fun ω₀ ↦ F ((ω₀.1, ω₀.2.1, ω₀.2.2.1), ω₀.2.2.2.1) ω₀.2.2.2.2.1 from funext fun _ ↦ by
        simp only [F, combinedChannelVec_eq_gChan],
    integral_baseMeasure_chan_tail sys (signalMeas sys) (fun t ↦ t.1) measurePreserving_fst
      measurable_fst F (by rw [show (fun q : ChanSpace sys × (Fin sys.K → ℂ) ↦ F q.1 q.2) =
        fun q ↦ (‖(Real.sqrt (sys.p k) : ℂ)‖ ^ 2 *
          (∑ m : Fin sys.M, ‖gChan sys θ k m q.1‖ ^ 2) ^ 2) *
          ‖q.2 k‖ ^ 2 from funext fun q ↦ hFeq q.1 q.2]; exact (hg2.const_mul _).mul_prod hx)]
  simp_rw [show ∀ p : ChanSpace sys, (∫ x : Fin sys.K → ℂ, F p x ∂signalMeas sys) =
      sys.p k * (∑ m : Fin sys.M, ‖gChan sys θ k m p‖ ^ 2) ^ 2 from fun p ↦ by
    simp_rw [hFeq p, integral_const_mul, signalMeas_def, integral_eval_pi
        (fun _ : Fin sys.K ↦ complexGaussian1D 0 1) k (fun w : ℂ ↦ ‖w‖ ^ 2) (by fun_prop),
      integral_norm_sq_complexGaussian1D zero_le_one, mul_one]
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hvalid.p_nonneg k)],
    integral_const_mul, expSignal_def]
  rw [← integral_measurePreserving (measurePreserving_chan sys) (by fun_prop)
    (fun p : ChanSpace sys ↦ (∑ m : Fin sys.M, ‖gChan sys θ k m p‖ ^ 2) ^ 2)
    ((continuous_finset_sum_aux Finset.univ _ fun m _ ↦
      (continuous_gChan sys θ k m).norm.pow 2).pow 2).aestronglyMeasurable]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [combinedChannelVec_eq_gChan])

/-- MRC Noise term expectation equals `\sigma^2 * expNoise sys θ k`
(`HWI.tex`, compiled eqs. (10)–(11)). -/
theorem integral_mrcNoise_norm_sq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    (∫ ω₀ : BaseSample sys, ‖∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
        ω₀.2.2.2.2.2.2 m‖ ^ 2 ∂baseMeasure sys) = sys.σSq * expNoise sys θ k := by
  let F : ChanSpace sys → (Fin sys.M → ℂ) → ℝ := fun p n ↦
    ‖∑ m : Fin sys.M, star (gChan sys θ k m p) * n m‖ ^ 2
  have hjoint : Integrable (fun q : ChanSpace sys × (Fin sys.M → ℂ) ↦ F q.1 q.2)
      ((chanMeas sys).prod (awgnMeas sys)) := by
    have hdom := (integrable_finset_sum_aux Finset.univ _ fun m _ ↦
      (integrable_norm_sq_of_four (memLp_gChan sys θ k m)).mul_prod (awgnMeas_def sys ▸
        integrable_eval_pi (fun _ : Fin sys.M ↦ complexGaussian1D 0 sys.σSq) m
          (integrable_norm_sq_complexGaussian1D 0 sys.σSq))).const_mul (sys.M : ℝ)
    have hcont : Continuous fun q : ChanSpace sys × (Fin sys.M → ℂ) ↦ F q.1 q.2 :=
      (continuous_finset_sum_aux Finset.univ _ fun m _ ↦ (Continuous.star
        ((continuous_gChan sys θ k m).comp continuous_fst)).mul
        ((continuous_apply m).comp continuous_snd)).norm.pow 2
    refine Integrable.mono' hdom hcont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖∑ m, star (gChan sys θ k m q.1) * q.2 m‖ ^ 2
        ≤ (∑ m, ‖star (gChan sys θ k m q.1) * q.2 m‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ ≤ (sys.M : ℝ) * ∑ m, ‖star (gChan sys θ k m q.1) * q.2 m‖ ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin sys.M)))
            (f := fun m ↦ ‖star (gChan sys θ k m q.1) * q.2 m‖)
      _ = (sys.M : ℝ) * ∑ m, ‖gChan sys θ k m q.1‖ ^ 2 * ‖q.2 m‖ ^ 2 := by simp [mul_pow]
  rw [show (fun ω₀ : BaseSample sys ↦ ‖∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
        ω₀.2.2.2.2.2.2 m‖ ^ 2) =
      fun ω₀ ↦ F ((ω₀.1, ω₀.2.1, ω₀.2.2.1), ω₀.2.2.2.1) ω₀.2.2.2.2.2.2 from funext fun _ ↦ by
        simp only [F, combinedChannelVec_eq_gChan],
    integral_baseMeasure_chan_tail sys (awgnMeas sys) (fun t ↦ t.2.2)
      (measurePreserving_snd.comp measurePreserving_snd) (measurable_snd.comp measurable_snd)
      F hjoint]
  simp_rw [show ∀ p : ChanSpace sys, (∫ n : Fin sys.M → ℂ, F p n ∂awgnMeas sys) =
      sys.σSq * ∑ m : Fin sys.M, ‖gChan sys θ k m p‖ ^ 2 from fun p ↦ by
    rw [awgnMeas_def, integral_norm_sq_sum_mul_complexGaussianPi (fun _ ↦ hvalid.σSq_nonneg)]
    simp [← Finset.mul_sum], integral_const_mul, expNoise_def]
  rw [← integral_measurePreserving (measurePreserving_chan sys) (by fun_prop)
    (fun p : ChanSpace sys ↦ ∑ m : Fin sys.M, ‖gChan sys θ k m p‖ ^ 2)
    (continuous_finset_sum_aux Finset.univ _ fun m _ ↦
      (continuous_gChan sys θ k m).norm.pow 2).aestronglyMeasurable]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [combinedChannelVec_eq_gChan])

end

end Papers.arxiv_2110_06439

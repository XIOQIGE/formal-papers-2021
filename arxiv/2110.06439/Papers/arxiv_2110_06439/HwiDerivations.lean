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
import Mathlib.Algebra.Order.Chebyshev

/-!
# Appendix A Fourth-Order Identities & HWI Power Decomposition

Formalizes Section III (`HWI.tex:251-259`) and Appendix A (`HWI.tex:390-506`) of Dai et al.,
`arXiv:2110.06439v1`:
- Appendix A.1 single-user fourth-order identities (`HWI.tex:448-485`, compiled eqs. (25)–(27)).
- Appendix A.2 cross-user fourth-order decompositions (`HWI.tex:489-506`, compiled eqs. (28)–(29)).
- Exact HWI power expectation decomposition (`HWI.tex`, compiled eq. (15) ``).
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

private lemma memLp_star {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p μ) : MemLp (fun x ↦ star (f x)) p μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private lemma memLp_re {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p μ) : MemLp (fun x ↦ (f x).re) p μ :=
  Complex.reCLM.comp_memLp' hf

private lemma integrable_norm_pow_four_of_four {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f 4 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 4) μ := by
  simpa using hf.integrable_norm_rpow (by norm_num) (by simp)

private lemma sq_norm_ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) : ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]

/-! ### 1. Appendix A.1 & A.2 Identities (`HWI.tex:448-506`, compiled eqs. (25)–(29)) -/

/-- Fourth-order cross-projection expectation `E{(Re{v_{k_m} d_{k_m}^*})^2}`
(`HWI.tex`, compiled eqs. (26)–(27) ``, ``). -/
theorem integral_re_risChannelElem_mul_star_direct_sq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ((risChannelElem sys θ ω₀ k m * star (directChannel sys ω₀ k m)).re) ^ 2
      ∂baseMeasure sys) =
      (1 / 2 : ℝ) * channelScale sys k * sys.ξ k *
        (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ + sys.ρ * sys.N + sys.ε k * sys.N + sys.N) := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hmem_v : MemLp (fun p : ChanSpace sys ↦ risElemOnRis sys θ k m p.1) 4 (chanMeas sys) := by
    rw [chanMeas_def]
    exact memLp_comp_measurePreserving measurePreserving_fst (memLp_risElemOnRis sys θ k m)
  have hmem_d : MemLp (fun p : ChanSpace sys ↦ (Real.sqrt (sys.ξ k) : ℂ) * p.2 k m) 4
      (chanMeas sys) := by
    rw [chanMeas_def, directNlosMeas_def]
    exact (memLp_comp_measurePreserving measurePreserving_snd
      (memLp_pi_pi_entry k m 4 (by simp))).const_mul _
  have hmem_prod : MemLp (fun p : ChanSpace sys ↦
      (risElemOnRis sys θ k m p.1 * star ((Real.sqrt (sys.ξ k) : ℂ) * p.2 k m)).re) 2
      (chanMeas sys) :=
    memLp_re (hmem_v.mul (memLp_star hmem_d))
  have hrew : (fun ω₀ : BaseSample sys ↦
      ((risChannelElem sys θ ω₀ k m * star (directChannel sys ω₀ k m)).re) ^ 2) =
      fun ω₀ ↦ ((risElemOnRis sys θ k m (ω₀.1, ω₀.2.1, ω₀.2.2.1) *
        star ((Real.sqrt (sys.ξ k) : ℂ) * ω₀.2.2.2.1 k m)).re) ^ 2 := by
    funext ω₀; rw [directChannel_apply, risChannelElem_eq_risElemOnRis]
  have hint_prod : Integrable (fun p : ChanSpace sys ↦
      ((risElemOnRis sys θ k m p.1 * star ((Real.sqrt (sys.ξ k) : ℂ) * p.2 k m)).re) ^ 2)
      (chanMeas sys) := by
    simpa [Real.norm_eq_abs, sq_abs] using integrable_norm_sq_of_memLp_two hmem_prod
  rw [hrew, integral_baseMeasure_ris_dir sys
    (fun q d ↦ ((risElemOnRis sys θ k m q * star ((Real.sqrt (sys.ξ k) : ℂ) * d k m)).re) ^ 2)
    hint_prod]
  have hstep_d : ∀ q : RisSpace sys,
      (∫ d : Fin sys.K → Fin sys.M → ℂ,
        ((risElemOnRis sys θ k m q * star ((Real.sqrt (sys.ξ k) : ℂ) * d k m)).re) ^ 2
        ∂directNlosMeas sys) =
        (1 / 2 : ℝ) * sys.ξ k * ‖risElemOnRis sys θ k m q‖ ^ 2 := by
    intro q
    let w : ℂ := risElemOnRis sys θ k m q * (Real.sqrt (sys.ξ k) : ℂ)
    have hmul : ∀ z : ℂ,
        (risElemOnRis sys θ k m q * star ((Real.sqrt (sys.ξ k) : ℂ) * z)).re ^ 2 =
          ((w * star z).re) ^ 2 := fun z ↦ by
      congr 2; simp only [w, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    simp_rw [hmul]
    rw [directNlosMeas_def,
      integral_eval_pi_pi k m (fun z : ℂ ↦ ((w * star z).re) ^ 2) (by fun_prop),
      integral_re_mul_star_sq_complexGaussian1D_zero w zero_le_one]
    simp only [w, norm_mul, mul_pow, sq_norm_ofReal_sqrt (hvalid.ξ_nonneg k)]
    ring
  simp_rw [hstep_d]
  have hint_ris : Integrable (fun q : RisSpace sys ↦ ‖risElemOnRis sys θ k m q‖ ^ 2)
      (risMeas sys) := integrable_norm_sq_of_four (memLp_risElemOnRis sys θ k m)
  rw [integral_const_mul, ← integral_baseMeasure_ris sys _ hint_ris.1]
  simp_rw [← risChannelElem_eq_risElemOnRis]
  rw [integral_norm_sq_risChannelElem sys hvalid θ k m]
  ring

/-- Single-user fourth-order expansion `E{|g_{k_m}|^4}`
(`HWI.tex`, compiled eq. (25) ``). -/
theorem integral_norm_pow_four_combinedChannelVec_decomp (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ‖combinedChannelVec sys θ ω₀ k m‖ ^ 4 ∂baseMeasure sys) =
      2 * (sys.ξ k) ^ 2 +
      (∫ ω₀, ‖risChannelElem sys θ ω₀ k m‖ ^ 4 ∂baseMeasure sys) +
      2 * sys.ξ k * (∫ ω₀, ‖risChannelElem sys θ ω₀ k m‖ ^ 2 ∂baseMeasure sys) +
      4 * (∫ ω₀, ((risChannelElem sys θ ω₀ k m * star (directChannel sys ω₀ k m)).re) ^ 2
        ∂baseMeasure sys) := by
  have hmem_v : MemLp (fun p : ChanSpace sys ↦ risElemOnRis sys θ k m p.1) 4 (chanMeas sys) := by
    rw [chanMeas_def]
    exact memLp_comp_measurePreserving measurePreserving_fst (memLp_risElemOnRis sys θ k m)
  have hmem_d : MemLp (fun p : ChanSpace sys ↦ (Real.sqrt (sys.ξ k) : ℂ) * p.2 k m) 4
      (chanMeas sys) := by
    rw [chanMeas_def, directNlosMeas_def]
    exact (memLp_comp_measurePreserving measurePreserving_snd
      (memLp_pi_pi_entry k m 4 (by simp))).const_mul _
  have hrew : (fun ω₀ : BaseSample sys ↦ ‖combinedChannelVec sys θ ω₀ k m‖ ^ 4) =
      fun ω₀ ↦ ‖risElemOnRis sys θ k m (ω₀.1, ω₀.2.1, ω₀.2.2.1) +
        (Real.sqrt (sys.ξ k) : ℂ) * ω₀.2.2.2.1 k m‖ ^ 4 := by
    funext ω₀
    rw [combinedChannelVec_eq_direct_add_ris, directChannel_apply, risChannelElem_eq_risElemOnRis,
      add_comm]
  rw [hrew, integral_baseMeasure_ris_dir sys
    (fun q d ↦ ‖risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * d k m‖ ^ 4)
    (integrable_norm_pow_four_of_four (hmem_v.add hmem_d))]
  have hstep_d : ∀ q : RisSpace sys,
      (∫ d : Fin sys.K → Fin sys.M → ℂ,
        ‖risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * d k m‖ ^ 4 ∂directNlosMeas sys) =
        2 * (sys.ξ k) ^ 2 + ‖risElemOnRis sys θ k m q‖ ^ 4 +
          2 * sys.ξ k * ‖risElemOnRis sys θ k m q‖ ^ 2 +
          4 * ((1 / 2 : ℝ) * sys.ξ k * ‖risElemOnRis sys θ k m q‖ ^ 2) := by
    intro q
    rw [directNlosMeas_def,
      integral_eval_pi_pi k m (fun z : ℂ ↦ ‖_ + _ * z‖ ^ 4) (by fun_prop),
      integral_norm_pow_four_const_add_ofReal_mul_complexGaussian1D]
    have hs2 : Real.sqrt (sys.ξ k) ^ 2 = sys.ξ k := Real.sq_sqrt (hvalid.ξ_nonneg k)
    have hs4 : Real.sqrt (sys.ξ k) ^ 4 = (sys.ξ k) ^ 2 := by
      calc Real.sqrt (sys.ξ k) ^ 4 = (Real.sqrt (sys.ξ k) ^ 2) ^ 2 := by ring
        _ = (sys.ξ k) ^ 2 := by rw [hs2]
    rw [hs4, hs2]
    ring
  simp_rw [hstep_d]
  have hint_v4 : Integrable (fun q : RisSpace sys ↦ ‖risElemOnRis sys θ k m q‖ ^ 4)
      (risMeas sys) := integrable_norm_pow_four_of_four (memLp_risElemOnRis sys θ k m)
  have hint_v2 : Integrable (fun q : RisSpace sys ↦ ‖risElemOnRis sys θ k m q‖ ^ 2)
      (risMeas sys) := integrable_norm_sq_of_four (memLp_risElemOnRis sys θ k m)
  have hrew_sum : (fun q : RisSpace sys ↦
      2 * (sys.ξ k) ^ 2 + ‖risElemOnRis sys θ k m q‖ ^ 4 +
        2 * sys.ξ k * ‖risElemOnRis sys θ k m q‖ ^ 2 +
        4 * ((1 / 2 : ℝ) * sys.ξ k * ‖risElemOnRis sys θ k m q‖ ^ 2)) =
      fun q ↦ (2 * (sys.ξ k) ^ 2) + ‖risElemOnRis sys θ k m q‖ ^ 4 +
        (4 * sys.ξ k) * ‖risElemOnRis sys θ k m q‖ ^ 2 := by
    funext q; ring
  rw [hrew_sum]
  have hadd1 : Integrable (fun q : RisSpace sys ↦
      (2 * (sys.ξ k) ^ 2) + ‖risElemOnRis sys θ k m q‖ ^ 4) (risMeas sys) :=
    (integrable_const _).add hint_v4
  rw [integral_add hadd1 (hint_v2.const_mul _),
    integral_add (integrable_const _) hint_v4,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    ← integral_baseMeasure_ris sys _ hint_v4.1, ← integral_baseMeasure_ris sys _ hint_v2.1]
  simp_rw [← risChannelElem_eq_risElemOnRis]
  rw [integral_re_risChannelElem_mul_star_direct_sq sys hvalid θ k m,
    integral_norm_sq_risChannelElem sys hvalid θ k m]
  ring

/-- Cross-user fourth-order expansion `E{|g_{i_m}|^2 |g_{k_m}|^2}` for `i ≠ k`
(`HWI.tex`, compiled eqs. (28)–(29) ``). -/
theorem integral_norm_sq_mul_combinedChannelVec_decomp (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) {i k : Fin sys.K} (hik : i ≠ k) (m : Fin sys.M) :
    (∫ ω₀, ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 * ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2
      ∂baseMeasure sys) =
      sys.ξ i * sys.ξ k +
      sys.ξ i * (∫ ω₀, ‖risChannelElem sys θ ω₀ k m‖ ^ 2 ∂baseMeasure sys) +
      sys.ξ k * (∫ ω₀, ‖risChannelElem sys θ ω₀ i m‖ ^ 2 ∂baseMeasure sys) +
      (∫ ω₀, ‖risChannelElem sys θ ω₀ i m‖ ^ 2 * ‖risChannelElem sys θ ω₀ k m‖ ^ 2
        ∂baseMeasure sys) := by
  have hmem_c : ∀ j : Fin sys.K, MemLp (fun p : ChanSpace sys ↦
      risElemOnRis sys θ j m p.1 + (Real.sqrt (sys.ξ j) : ℂ) * p.2 j m) 4 (chanMeas sys) := by
    intro j
    have hv : MemLp (fun p : ChanSpace sys ↦ risElemOnRis sys θ j m p.1) 4 (chanMeas sys) := by
      rw [chanMeas_def]
      exact memLp_comp_measurePreserving measurePreserving_fst (memLp_risElemOnRis sys θ j m)
    have hd : MemLp (fun p : ChanSpace sys ↦ (Real.sqrt (sys.ξ j) : ℂ) * p.2 j m) 4
        (chanMeas sys) := by
      rw [chanMeas_def, directNlosMeas_def]
      exact (memLp_comp_measurePreserving measurePreserving_snd
        (memLp_pi_pi_entry j m 4 (by simp))).const_mul _
    exact hv.add hd
  have hrew : (fun ω₀ : BaseSample sys ↦
      ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 * ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2) =
      fun ω₀ ↦
        ‖risElemOnRis sys θ i m (ω₀.1, ω₀.2.1, ω₀.2.2.1) +
          (Real.sqrt (sys.ξ i) : ℂ) * ω₀.2.2.2.1 i m‖ ^ 2 *
        ‖risElemOnRis sys θ k m (ω₀.1, ω₀.2.1, ω₀.2.2.1) +
          (Real.sqrt (sys.ξ k) : ℂ) * ω₀.2.2.2.1 k m‖ ^ 2 := by
    funext ω₀
    simp only [combinedChannelVec_eq_direct_add_ris, directChannel_apply,
      risChannelElem_eq_risElemOnRis, add_comm]
  rw [hrew, integral_baseMeasure_ris_dir sys
    (fun q d ↦ ‖risElemOnRis sys θ i m q + (Real.sqrt (sys.ξ i) : ℂ) * d i m‖ ^ 2 *
      ‖risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * d k m‖ ^ 2)
    (integrable_norm_sq_mul_of_four (hmem_c i) (hmem_c k))]
  have hstep_d : ∀ q : RisSpace sys,
      (∫ d : Fin sys.K → Fin sys.M → ℂ,
        ‖risElemOnRis sys θ i m q + (Real.sqrt (sys.ξ i) : ℂ) * d i m‖ ^ 2 *
        ‖risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * d k m‖ ^ 2
        ∂directNlosMeas sys) =
        sys.ξ i * sys.ξ k + sys.ξ i * ‖risElemOnRis sys θ k m q‖ ^ 2 +
          sys.ξ k * ‖risElemOnRis sys θ i m q‖ ^ 2 +
          ‖risElemOnRis sys θ i m q‖ ^ 2 * ‖risElemOnRis sys θ k m q‖ ^ 2 := by
    intro q
    rw [directNlosMeas_def,
      integral_eval_pair_pi (fun _ : Fin sys.K ↦ Measure.pi fun _ : Fin sys.M ↦
        complexGaussian1D 0 1) hik
      (fun r : (Fin sys.M → ℂ) × (Fin sys.M → ℂ) ↦
        ‖risElemOnRis sys θ i m q + (Real.sqrt (sys.ξ i) : ℂ) * r.1 m‖ ^ 2 *
        ‖risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * r.2 m‖ ^ 2)
      (by fun_prop),
      integral_prod_mul
        (f := fun r₁ : Fin sys.M → ℂ ↦
          ‖risElemOnRis sys θ i m q + (Real.sqrt (sys.ξ i) : ℂ) * r₁ m‖ ^ 2)
        (g := fun r₂ : Fin sys.M → ℂ ↦
          ‖risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * r₂ m‖ ^ 2),
      integral_eval_pi (fun _ : Fin sys.M ↦ complexGaussian1D 0 1) m
        (fun z : ℂ ↦ ‖_ + _ * z‖ ^ 2) (by fun_prop),
      integral_eval_pi (fun _ : Fin sys.M ↦ complexGaussian1D 0 1) m
        (fun z : ℂ ↦ ‖_ + _ * z‖ ^ 2) (by fun_prop),
      integral_norm_sq_const_add_mul_complexGaussian1D _ _ zero_le_one,
      integral_norm_sq_const_add_mul_complexGaussian1D _ _ zero_le_one,
      sq_norm_ofReal_sqrt (hvalid.ξ_nonneg i), sq_norm_ofReal_sqrt (hvalid.ξ_nonneg k)]
    ring
  simp_rw [hstep_d]
  have hint_vi : Integrable (fun q : RisSpace sys ↦ ‖risElemOnRis sys θ i m q‖ ^ 2)
      (risMeas sys) := integrable_norm_sq_of_four (memLp_risElemOnRis sys θ i m)
  have hint_vk : Integrable (fun q : RisSpace sys ↦ ‖risElemOnRis sys θ k m q‖ ^ 2)
      (risMeas sys) := integrable_norm_sq_of_four (memLp_risElemOnRis sys θ k m)
  have hint_vik : Integrable (fun q : RisSpace sys ↦
      ‖risElemOnRis sys θ i m q‖ ^ 2 * ‖risElemOnRis sys θ k m q‖ ^ 2) (risMeas sys) :=
    integrable_norm_sq_mul_of_four (memLp_risElemOnRis sys θ i m) (memLp_risElemOnRis sys θ k m)
  have h1 : Integrable (fun q : RisSpace sys ↦
      sys.ξ i * sys.ξ k + sys.ξ i * ‖risElemOnRis sys θ k m q‖ ^ 2) (risMeas sys) :=
    (integrable_const _).add (hint_vk.const_mul _)
  have h2 : Integrable (fun q : RisSpace sys ↦
      sys.ξ i * sys.ξ k + sys.ξ i * ‖risElemOnRis sys θ k m q‖ ^ 2 +
        sys.ξ k * ‖risElemOnRis sys θ i m q‖ ^ 2) (risMeas sys) :=
    h1.add (hint_vi.const_mul _)
  rw [integral_add h2 hint_vik, integral_add h1 (hint_vi.const_mul _),
    integral_add (integrable_const _) (hint_vk.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    ← integral_baseMeasure_ris sys _ hint_vk.1, ← integral_baseMeasure_ris sys _ hint_vi.1,
    ← integral_baseMeasure_ris sys _ hint_vik.1]
  simp_rw [← risChannelElem_eq_risElemOnRis]

/-! ### 2. HWI Power Decomposition (`HWI.tex`, compiled eq. (15) ``) -/

private lemma continuous_sum_aux {X ι E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_sum_le_card_mul_sum_sq_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 :=
  sq_sum_le_card_mul_sum_sq

private lemma measurePreserving_projChan_projSig (sys : SystemParams) :
    MeasurePreserving
      (fun ω₀ : BaseSample sys ↦
        (((ω₀.1, ω₀.2.1, ω₀.2.2.1), ω₀.2.2.2.1), (ω₀.2.2.2.2.1, ω₀.2.2.2.2.2.1)))
      (baseMeasure sys) ((chanMeas sys).prod ((signalMeas sys).prod (txDistMeas sys))) := by
  let sigMeas := (signalMeas sys).prod (txDistMeas sys)
  have hp0 : MeasurePreserving
      (fun ω₀ : BaseSample sys ↦
        (ω₀.1, (ω₀.2.1, (ω₀.2.2.1, (ω₀.2.2.2.1, (ω₀.2.2.2.2.1, ω₀.2.2.2.2.2.1))))))
      (baseMeasure sys)
      ((θNoiseMeas sys).prod ((risBsNlosMeas sys).prod ((userRisNlosMeas sys).prod
        ((directNlosMeas sys).prod sigMeas)))) := by
    have htail : MeasurePreserving
        (fun t : (Fin sys.K → ℂ) × (Fin sys.K → ℂ) × (Fin sys.M → ℂ) ↦ (t.1, t.2.1))
        ((signalMeas sys).prod ((txDistMeas sys).prod (awgnMeas sys))) sigMeas :=
      (MeasurePreserving.id (signalMeas sys)).prod measurePreserving_fst
    have hbase : baseMeasure sys =
        (θNoiseMeas sys).prod ((risBsNlosMeas sys).prod ((userRisNlosMeas sys).prod
          ((directNlosMeas sys).prod
            ((signalMeas sys).prod ((txDistMeas sys).prod (awgnMeas sys)))))) := by
      rw [baseMeasure_def, θNoiseMeas_def, risBsNlosMeas_def, userRisNlosMeas_def,
        directNlosMeas_def, signalMeas_def, txDistMeas_def, awgnMeas_def]
    rw [hbase]
    exact (MeasurePreserving.id (θNoiseMeas sys)).prod
      ((MeasurePreserving.id (risBsNlosMeas sys)).prod
        ((MeasurePreserving.id (userRisNlosMeas sys)).prod
          ((MeasurePreserving.id (directNlosMeas sys)).prod htail)))
  have hs1 := (MeasurePreserving.id (θNoiseMeas sys)).prod
    ((MeasurePreserving.id (risBsNlosMeas sys)).prod
      (mp_prod_assoc_symm (userRisNlosMeas sys) (directNlosMeas sys) sigMeas))
  have hs2 := (MeasurePreserving.id (θNoiseMeas sys)).prod
    (mp_prod_assoc_symm (risBsNlosMeas sys)
      ((userRisNlosMeas sys).prod (directNlosMeas sys)) sigMeas)
  have hs3 := mp_prod_assoc_symm (θNoiseMeas sys)
    ((risBsNlosMeas sys).prod ((userRisNlosMeas sys).prod (directNlosMeas sys))) sigMeas
  have hs4 := ((MeasurePreserving.id (θNoiseMeas sys)).prod
    (mp_prod_assoc_symm (risBsNlosMeas sys) (userRisNlosMeas sys) (directNlosMeas sys))).prod
      (MeasurePreserving.id sigMeas)
  have hs5 := (mp_prod_assoc_symm (θNoiseMeas sys)
    ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) (directNlosMeas sys)).prod
      (MeasurePreserving.id sigMeas)
  rw [chanMeas_def, risMeas_def]
  exact hs5.comp (hs4.comp (hs3.comp (hs2.comp (hs1.comp hp0))))

/-- Exact HWI interference power decomposition `E^k_{hwi}(Θ)`
(`HWI.tex`, compiled eq. (15) ``, lines 251-259 & 392-418). -/
theorem expHwi_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    expHwi sys θ k =
      sys.k_u * ((∑ i ∈ Finset.univ.erase k, sys.p i * expInterf sys θ k i) +
        sys.p k * expSignal sys θ k) +
      (1 + sys.k_u) * sys.k_b * ∑ i : Fin sys.K, sys.p i *
        ∑ m : Fin sys.M, ∫ ω₀, ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 *
          ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2 ∂baseMeasure sys := by
  rw [expHwi_def]
  have hzr_step : ∀ ω₀ : BaseSample sys,
      (∫ zr,
        ‖(∑ i : Fin sys.K,
          (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
            combinedChannelVec sys θ ω₀ i m) * ω₀.2.2.2.2.2.1 i) +
          (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) * zr m)‖ ^ 2
        ∂rxDistortionMeasure sys θ ω₀) =
      ‖∑ i : Fin sys.K,
        (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
          combinedChannelVec sys θ ω₀ i m) * ω₀.2.2.2.2.2.1 i‖ ^ 2 +
      ∑ m : Fin sys.M, rxDistortionVar sys θ ω₀ m *
        ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2 := by
    intro ω₀
    have hv_nonneg : ∀ m : Fin sys.M, 0 ≤ rxDistortionVar sys θ ω₀ m := fun m ↦ by
      rw [rxDistortionVar_def]
      exact mul_nonneg hvalid.k_b_nonneg
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [rxDistortionMeasure_def, integral_norm_sq_add_sum_mul_complexGaussianPi hv_nonneg]
    simp only [norm_star]
  simp_rw [hzr_step]
  let projChan : BaseSample sys → ChanSpace sys :=
    fun ω₀ ↦ ((ω₀.1, ω₀.2.1, ω₀.2.2.1), ω₀.2.2.2.1)
  let projSig : BaseSample sys → (Fin sys.K → ℂ) × (Fin sys.K → ℂ) :=
    fun ω₀ ↦ (ω₀.2.2.2.2.1, ω₀.2.2.2.2.2.1)
  let sigMeas := (signalMeas sys).prod (txDistMeas sys)
  let μ_joint := (chanMeas sys).prod sigMeas
  have hp_joint : MeasurePreserving (fun ω₀ : BaseSample sys ↦ (projChan ω₀, projSig ω₀))
      (baseMeasure sys) μ_joint := measurePreserving_projChan_projSig sys
  let gChan : ChanSpace sys → Fin sys.K → Fin sys.M → ℂ := fun p j m ↦
    (Real.sqrt (sys.ξ j) : ℂ) * p.2 j m + risElemOnRis sys θ j m p.1
  let ip : ChanSpace sys → Fin sys.K → ℂ := fun p i ↦
    ∑ m : Fin sys.M, star (gChan p k m) * gChan p i m
  have hcont_ris : ∀ j m, Continuous (risElemOnRis sys θ j m) := continuous_risElemOnRis sys θ
  have hcont_g : ∀ j m, Continuous (fun p : ChanSpace sys ↦ gChan p j m) := fun j m ↦
    Continuous.add (by fun_prop) ((hcont_ris j m).comp continuous_fst)
  have hcont_ip : ∀ i, Continuous (fun p : ChanSpace sys ↦ ip p i) := fun i ↦
    continuous_sum_aux Finset.univ _ fun m _ ↦ (Continuous.star (hcont_g k m)).mul (hcont_g i m)
  have hg_eq : ∀ (ω₀ : BaseSample sys) (j : Fin sys.K) (m : Fin sys.M),
      combinedChannelVec sys θ ω₀ j m = gChan (projChan ω₀) j m := fun ω₀ j m ↦ by
    rw [combinedChannelVec_eq_direct_add_ris, directChannel_apply, risChannelElem_eq_risElemOnRis]
  have hmem_gChan : ∀ (j : Fin sys.K) (m : Fin sys.M),
      MemLp (fun p : ChanSpace sys ↦ gChan p j m) 4 (chanMeas sys) := by
    intro j m
    have hd : MemLp (fun p : ChanSpace sys ↦ (Real.sqrt (sys.ξ j) : ℂ) * p.2 j m) 4
        (chanMeas sys) := by
      rw [chanMeas_def, directNlosMeas_def]
      exact (memLp_comp_measurePreserving measurePreserving_snd
        (memLp_pi_pi_entry j m 4 (by simp))).const_mul _
    have hv : MemLp (fun p : ChanSpace sys ↦ risElemOnRis sys θ j m p.1) 4 (chanMeas sys) := by
      rw [chanMeas_def]
      exact memLp_comp_measurePreserving measurePreserving_fst (memLp_risElemOnRis sys θ j m)
    exact hd.add hv
  have hmem_ip : ∀ i : Fin sys.K, MemLp (fun p : ChanSpace sys ↦ ip p i) 2 (chanMeas sys) := by
    intro i
    let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
    exact memLp_finset_sum_aux Finset.univ _ fun m _ ↦
      (memLp_star (hmem_gChan k m)).mul (hmem_gChan i m)
  have hint_sig_sq : ∀ i : Fin sys.K,
      Integrable (fun s : (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦
        ‖(Real.sqrt (sys.p i) : ℂ) * s.1 i + s.2 i‖ ^ 2) sigMeas := by
    intro i
    have h1 : MemLp (fun s : (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦
        (Real.sqrt (sys.p i) : ℂ) * s.1 i) 2 sigMeas := by
      rw [show sigMeas = (signalMeas sys).prod (txDistMeas sys) from rfl, signalMeas_def]
      exact (memLp_comp_measurePreserving measurePreserving_fst
        (memLp_eval_pi (fun _ : Fin sys.K ↦ complexGaussian1D 0 1) i
          (memLp_id_complexGaussian1D 0 1 2 (by simp)))).const_mul _
    have h2 : MemLp (fun s : (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦ s.2 i) 2 sigMeas := by
      rw [show sigMeas = (signalMeas sys).prod (txDistMeas sys) from rfl, txDistMeas_def]
      exact memLp_comp_measurePreserving measurePreserving_snd
        (memLp_eval_pi (fun j : Fin sys.K ↦ complexGaussian1D 0 (sys.k_u * sys.p j)) i
          (memLp_id_complexGaussian1D 0 (sys.k_u * sys.p i) 2 (by simp)))
    exact integrable_norm_sq_of_memLp_two (h1.add h2)
  let F_joint : ChanSpace sys × (Fin sys.K → ℂ) × (Fin sys.K → ℂ) → ℝ := fun q ↦
    ‖∑ i : Fin sys.K, ip q.1 i * q.2.2 i‖ ^ 2 +
    ∑ m : Fin sys.M, (sys.k_b * ∑ i : Fin sys.K,
      ‖gChan q.1 i m‖ ^ 2 * ‖(Real.sqrt (sys.p i) : ℂ) * q.2.1 i + q.2.2 i‖ ^ 2) *
      ‖gChan q.1 k m‖ ^ 2
  have hcont_F : Continuous F_joint := by
    have hc1 : Continuous fun q : ChanSpace sys × (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦
        ‖∑ i : Fin sys.K, ip q.1 i * q.2.2 i‖ ^ 2 :=
      Continuous.pow (Continuous.norm (continuous_sum_aux Finset.univ _ fun i _ ↦
        ((hcont_ip i).comp continuous_fst).mul ((continuous_apply i).comp
          (continuous_snd.comp continuous_snd)))) 2
    have hc2 : Continuous fun q : ChanSpace sys × (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦
        ∑ m : Fin sys.M, (sys.k_b * ∑ i : Fin sys.K,
          ‖gChan q.1 i m‖ ^ 2 * ‖(Real.sqrt (sys.p i) : ℂ) * q.2.1 i + q.2.2 i‖ ^ 2) *
          ‖gChan q.1 k m‖ ^ 2 :=
      continuous_sum_aux Finset.univ _ fun m _ ↦
        (Continuous.mul continuous_const (continuous_sum_aux Finset.univ _ fun i _ ↦
          (((hcont_g i m).comp continuous_fst).norm.pow 2).mul
            ((Continuous.add (continuous_const.mul ((continuous_apply i).comp
              (continuous_fst.comp continuous_snd)))
              ((continuous_apply i).comp (continuous_snd.comp continuous_snd))).norm.pow 2))).mul
          (((hcont_g k m).comp continuous_fst).norm.pow 2)
    exact hc1.add hc2
  have hint_joint : Integrable F_joint μ_joint := by
    have ht1 : Integrable (fun q : ChanSpace sys × (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦
        ‖∑ i : Fin sys.K, ip q.1 i * q.2.2 i‖ ^ 2) μ_joint := by
      have hdom : Integrable (fun q : ChanSpace sys × (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦
          (sys.K : ℝ) * ∑ i : Fin sys.K, ‖ip q.1 i‖ ^ 2 * ‖q.2.2 i‖ ^ 2) μ_joint := by
        refine (integrable_finset_sum_aux Finset.univ _ fun i _ ↦ ?_).const_mul _
        have hi2 : Integrable (fun s : (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦ ‖s.2 i‖ ^ 2)
            sigMeas := by
          rw [show sigMeas = (signalMeas sys).prod (txDistMeas sys) from rfl, txDistMeas_def]
          exact measurePreserving_snd.integrable_comp_of_integrable
            (integrable_eval_pi (fun j : Fin sys.K ↦ complexGaussian1D 0 (sys.k_u * sys.p j)) i
              (integrable_norm_sq_complexGaussian1D 0 (sys.k_u * sys.p i)))
        exact (integrable_norm_sq_of_memLp_two (hmem_ip i)).mul_prod hi2
      have hae1 : AEStronglyMeasurable
          (fun q : ChanSpace sys × (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦
            ‖∑ i : Fin sys.K, ip q.1 i * q.2.2 i‖ ^ 2) μ_joint :=
        (Continuous.pow (Continuous.norm (continuous_sum_aux Finset.univ _ fun i _ ↦
          ((hcont_ip i).comp continuous_fst).mul ((continuous_apply i).comp
            (continuous_snd.comp continuous_snd)))) 2).aestronglyMeasurable
      refine Integrable.mono' hdom hae1 (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖∑ i : Fin sys.K, ip q.1 i * q.2.2 i‖ ^ 2
          ≤ (∑ i : Fin sys.K, ‖ip q.1 i * q.2.2 i‖) ^ 2 := by gcongr; exact norm_sum_le _ _
        _ ≤ ((Finset.univ : Finset (Fin sys.K)).card : ℝ) *
            ∑ i : Fin sys.K, ‖ip q.1 i * q.2.2 i‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq_aux _ _
        _ = (sys.K : ℝ) * ∑ i : Fin sys.K, ‖ip q.1 i‖ ^ 2 * ‖q.2.2 i‖ ^ 2 := by
            simp [mul_pow]
    have ht2 : Integrable (fun q : ChanSpace sys × (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦
        ∑ m : Fin sys.M, (sys.k_b * ∑ i : Fin sys.K,
          ‖gChan q.1 i m‖ ^ 2 * ‖(Real.sqrt (sys.p i) : ℂ) * q.2.1 i + q.2.2 i‖ ^ 2) *
          ‖gChan q.1 k m‖ ^ 2) μ_joint := by
      have hrew2 : (fun q : ChanSpace sys × (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦
          ∑ m : Fin sys.M, (sys.k_b * ∑ i : Fin sys.K,
            ‖gChan q.1 i m‖ ^ 2 * ‖(Real.sqrt (sys.p i) : ℂ) * q.2.1 i + q.2.2 i‖ ^ 2) *
            ‖gChan q.1 k m‖ ^ 2) =
          fun q ↦ ∑ m : Fin sys.M, ∑ i : Fin sys.K, sys.k_b *
            ((‖gChan q.1 i m‖ ^ 2 * ‖gChan q.1 k m‖ ^ 2) *
              ‖(Real.sqrt (sys.p i) : ℂ) * q.2.1 i + q.2.2 i‖ ^ 2) := by
        funext q; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hrew2]
      refine integrable_finset_sum_aux Finset.univ _ fun m _ ↦
        integrable_finset_sum_aux Finset.univ _ fun i _ ↦ ?_
      exact ((integrable_norm_sq_mul_of_four (hmem_gChan i m) (hmem_gChan k m)).mul_prod
        (hint_sig_sq i)).const_mul _
    exact ht1.add ht2
  have hrew_base : (fun ω₀ : BaseSample sys ↦
      ‖∑ i : Fin sys.K,
        (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
          combinedChannelVec sys θ ω₀ i m) * ω₀.2.2.2.2.2.1 i‖ ^ 2 +
      ∑ m : Fin sys.M, rxDistortionVar sys θ ω₀ m *
        ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2) =
      fun ω₀ ↦ F_joint (projChan ω₀, projSig ω₀) := by
    funext ω₀; simp only [F_joint, ip, hg_eq, rxDistortionVar_def, projSig]
  rw [hrew_base,
    integral_measurePreserving hp_joint (by fun_prop) F_joint hcont_F.aestronglyMeasurable]
  dsimp only [μ_joint]
  rw [integral_prod _ hint_joint]
  have hstep_sig : ∀ p : ChanSpace sys,
      (∫ s : (Fin sys.K → ℂ) × (Fin sys.K → ℂ), F_joint (p, s) ∂sigMeas) =
        sys.k_u * ((∑ i ∈ Finset.univ.erase k, sys.p i * ‖ip p i‖ ^ 2) +
          sys.p k * (∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2) ^ 2) +
        (1 + sys.k_u) * sys.k_b * ∑ i : Fin sys.K, sys.p i *
          ∑ m : Fin sys.M, ‖gChan p i m‖ ^ 2 * ‖gChan p k m‖ ^ 2 := by
    intro p
    have hint_s1 : Integrable (fun s : (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦
        ‖∑ i : Fin sys.K, ip p i * s.2 i‖ ^ 2) sigMeas := by
      have hzt_mem : MemLp (fun zt : Fin sys.K → ℂ ↦ ∑ i : Fin sys.K, ip p i * zt i) 2
          (txDistMeas sys) := by
        rw [txDistMeas_def]
        exact memLp_finset_sum_aux Finset.univ _ fun i _ ↦
          (memLp_eval_pi (fun j : Fin sys.K ↦ complexGaussian1D 0 (sys.k_u * sys.p j)) i
            (memLp_id_complexGaussian1D 0 (sys.k_u * sys.p i) 2 (by simp))).const_mul _
      exact measurePreserving_snd.integrable_comp_of_integrable
        (integrable_norm_sq_of_memLp_two hzt_mem)
    have hint_s2 : Integrable (fun s : (Fin sys.K → ℂ) × (Fin sys.K → ℂ) ↦
        ∑ m : Fin sys.M, (sys.k_b * ∑ i : Fin sys.K,
          ‖gChan p i m‖ ^ 2 * ‖(Real.sqrt (sys.p i) : ℂ) * s.1 i + s.2 i‖ ^ 2) *
          ‖gChan p k m‖ ^ 2) sigMeas := by
      refine integrable_finset_sum_aux Finset.univ _ fun m _ ↦
        (Integrable.mul_const ?_ _)
      exact (integrable_finset_sum_aux Finset.univ _ fun i _ ↦
        (hint_sig_sq i).const_mul _).const_mul _
    dsimp only [F_joint]
    rw [integral_add hint_s1 hint_s2]
    have hs1_val : (∫ s : (Fin sys.K → ℂ) × (Fin sys.K → ℂ),
        ‖∑ i : Fin sys.K, ip p i * s.2 i‖ ^ 2 ∂sigMeas) =
        sys.k_u * ((∑ i ∈ Finset.univ.erase k, sys.p i * ‖ip p i‖ ^ 2) +
          sys.p k * (∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2) ^ 2) := by
      have hcont_s1 : Continuous fun zt : Fin sys.K → ℂ ↦ ‖∑ i : Fin sys.K, ip p i * zt i‖ ^ 2 :=
        Continuous.pow (Continuous.norm (continuous_sum_aux Finset.univ _ fun i _ ↦
          continuous_const.mul (continuous_apply i))) 2
      rw [integral_measurePreserving measurePreserving_snd (by fun_prop)
        (fun zt : Fin sys.K → ℂ ↦ ‖∑ i : Fin sys.K, ip p i * zt i‖ ^ 2)
        hcont_s1.aestronglyMeasurable, txDistMeas_def,
        integral_norm_sq_sum_mul_complexGaussianPi
          (fun i ↦ mul_nonneg hvalid.k_u_nonneg (hvalid.p_nonneg i)) (ip p)]
      have hip_k : ‖ip p k‖ ^ 2 = (∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2) ^ 2 := by
        have hsum : ip p k = ((∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2 : ℝ) : ℂ) := by
          simp only [ip, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        rw [hsum, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hip_k, add_comm, mul_add,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring) (by ring)
    have hs2_val : (∫ s : (Fin sys.K → ℂ) × (Fin sys.K → ℂ),
        ∑ m : Fin sys.M, (sys.k_b * ∑ i : Fin sys.K,
          ‖gChan p i m‖ ^ 2 * ‖(Real.sqrt (sys.p i) : ℂ) * s.1 i + s.2 i‖ ^ 2) *
          ‖gChan p k m‖ ^ 2 ∂sigMeas) =
        (1 + sys.k_u) * sys.k_b * ∑ i : Fin sys.K, sys.p i *
          ∑ m : Fin sys.M, ‖gChan p i m‖ ^ 2 * ‖gChan p k m‖ ^ 2 := by
      rw [integral_finset_sum_integrable Finset.univ _ fun m _ ↦
        ((integrable_finset_sum_aux Finset.univ _ fun i _ ↦
          (hint_sig_sq i).const_mul _).const_mul _).mul_const _]
      have hsingle_i : ∀ i : Fin sys.K,
          (∫ s : (Fin sys.K → ℂ) × (Fin sys.K → ℂ),
            ‖(Real.sqrt (sys.p i) : ℂ) * s.1 i + s.2 i‖ ^ 2 ∂sigMeas) =
            (1 + sys.k_u) * sys.p i := by
        intro i
        dsimp only [sigMeas]
        rw [integral_prod _ (hint_sig_sq i)]
        have hzt : ∀ x : Fin sys.K → ℂ,
            (∫ zt : Fin sys.K → ℂ, ‖(Real.sqrt (sys.p i) : ℂ) * x i + zt i‖ ^ 2
              ∂txDistMeas sys) = sys.p i * ‖x i‖ ^ 2 + sys.k_u * sys.p i := by
          intro x
          have h1 : (fun zt : Fin sys.K → ℂ ↦ ‖(Real.sqrt (sys.p i) : ℂ) * x i + zt i‖ ^ 2) =
              fun zt ↦ ‖(Real.sqrt (sys.p i) : ℂ) * x i + 1 * zt i‖ ^ 2 := by
            funext zt; simp
          rw [h1, txDistMeas_def,
            integral_eval_pi (fun j : Fin sys.K ↦ complexGaussian1D 0 (sys.k_u * sys.p j)) i
              (fun z : ℂ ↦ ‖(Real.sqrt (sys.p i) : ℂ) * x i + 1 * z‖ ^ 2) (by fun_prop),
            integral_norm_sq_const_add_mul_complexGaussian1D _ _
              (mul_nonneg hvalid.k_u_nonneg (hvalid.p_nonneg i)),
            norm_mul, mul_pow, sq_norm_ofReal_sqrt (hvalid.p_nonneg i)]
          simp
        simp_rw [hzt]
        have hx_int : Integrable (fun x : Fin sys.K → ℂ ↦ sys.p i * ‖x i‖ ^ 2)
            (signalMeas sys) := by
          rw [signalMeas_def]
          exact (integrable_eval_pi (fun _ : Fin sys.K ↦ complexGaussian1D 0 1) i
            (integrable_norm_sq_complexGaussian1D 0 1)).const_mul _
        rw [integral_add hx_int (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul, signalMeas_def,
          integral_eval_pi (fun _ : Fin sys.K ↦ complexGaussian1D 0 1) i
            (fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop),
          integral_norm_sq_complexGaussian1D zero_le_one]
        ring
      have hm_step : ∀ m : Fin sys.M,
          (∫ s : (Fin sys.K → ℂ) × (Fin sys.K → ℂ),
            (sys.k_b * ∑ i : Fin sys.K,
              ‖gChan p i m‖ ^ 2 * ‖(Real.sqrt (sys.p i) : ℂ) * s.1 i + s.2 i‖ ^ 2) *
              ‖gChan p k m‖ ^ 2 ∂sigMeas) =
            (1 + sys.k_u) * sys.k_b * ∑ i : Fin sys.K,
              sys.p i * (‖gChan p i m‖ ^ 2 * ‖gChan p k m‖ ^ 2) := by
        intro m
        rw [integral_mul_const, integral_const_mul,
          integral_finset_sum_integrable Finset.univ _ fun i _ ↦ (hint_sig_sq i).const_mul _,
          Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul, hsingle_i]; ring
      simp_rw [hm_step, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hs1_val, hs2_val]
  simp_rw [hstep_sig]
  have hint_g4 : Integrable (fun p : ChanSpace sys ↦ (∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2) ^ 2)
      (chanMeas sys) := by
    have hsum_g : MemLp (fun p : ChanSpace sys ↦ ∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2) 2
        (chanMeas sys) :=
      memLp_finset_sum_aux Finset.univ _ fun m _ ↦ memLp_norm_sq_two_of_four (hmem_gChan k m)
    have hsq_eq : (fun p : ChanSpace sys ↦ (∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2) ^ 2) =
        fun p ↦ ‖∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2‖ ^ 2 := by
      funext p; rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hsq_eq]
    exact integrable_norm_sq_of_memLp_two hsum_g
  have hint_c1 : Integrable (fun p : ChanSpace sys ↦
      sys.k_u * ((∑ i ∈ Finset.univ.erase k, sys.p i * ‖ip p i‖ ^ 2) +
        sys.p k * (∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2) ^ 2)) (chanMeas sys) := by
    refine Integrable.const_mul (Integrable.add ?_ (hint_g4.const_mul _)) _
    exact integrable_finset_sum_aux _ _ fun i _ ↦
      (integrable_norm_sq_of_memLp_two (hmem_ip i)).const_mul _
  have hint_c2 : Integrable (fun p : ChanSpace sys ↦
      (1 + sys.k_u) * sys.k_b * ∑ i : Fin sys.K, sys.p i *
        ∑ m : Fin sys.M, ‖gChan p i m‖ ^ 2 * ‖gChan p k m‖ ^ 2) (chanMeas sys) :=
    (integrable_finset_sum_aux Finset.univ _ fun i _ ↦
      (integrable_finset_sum_aux Finset.univ _ fun m _ ↦
        integrable_norm_sq_mul_of_four (hmem_gChan i m) (hmem_gChan k m)).const_mul _).const_mul _
  rw [integral_add hint_c1 hint_c2, integral_const_mul, integral_const_mul,
    integral_add
      (integrable_finset_sum_aux _ _ fun i _ ↦
        (integrable_norm_sq_of_memLp_two (hmem_ip i)).const_mul _)
      (hint_g4.const_mul _),
    integral_finset_sum_integrable _ _ fun i _ ↦
      (integrable_norm_sq_of_memLp_two (hmem_ip i)).const_mul _,
    integral_const_mul,
    integral_finset_sum_integrable Finset.univ _ fun i _ ↦
      (integrable_finset_sum_aux Finset.univ _ fun m _ ↦
        integrable_norm_sq_mul_of_four (hmem_gChan i m) (hmem_gChan k m)).const_mul _]
  have hpull_interf : ∀ i : Fin sys.K,
      (∫ p : ChanSpace sys, sys.p i * ‖ip p i‖ ^ 2 ∂chanMeas sys) =
        sys.p i * expInterf sys θ k i := fun i ↦ by
    have hcont_ipi : Continuous fun p : ChanSpace sys ↦ ‖ip p i‖ ^ 2 :=
      (hcont_ip i).norm.pow 2
    rw [integral_const_mul, expInterf_def,
      ← integral_measurePreserving (measurePreserving_chan sys) (by fun_prop)
        (fun p : ChanSpace sys ↦ ‖ip p i‖ ^ 2) hcont_ipi.aestronglyMeasurable]
    congr 1; simp only [ip, hg_eq, projChan]
  have hpull_sig : (∫ p : ChanSpace sys, (∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2) ^ 2 ∂chanMeas sys) =
      expSignal sys θ k := by
    have hcont_sig : Continuous fun p : ChanSpace sys ↦ (∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2) ^ 2 :=
      (continuous_sum_aux Finset.univ _ fun m _ ↦ (hcont_g k m).norm.pow 2).pow 2
    rw [expSignal_def,
      ← integral_measurePreserving (measurePreserving_chan sys) (by fun_prop)
        (fun p : ChanSpace sys ↦ (∑ m : Fin sys.M, ‖gChan p k m‖ ^ 2) ^ 2)
        hcont_sig.aestronglyMeasurable]
    simp only [hg_eq, projChan]
  have hpull_gg : ∀ i : Fin sys.K,
      (∫ p : ChanSpace sys, sys.p i *
        ∑ m : Fin sys.M, ‖gChan p i m‖ ^ 2 * ‖gChan p k m‖ ^ 2 ∂chanMeas sys) =
        sys.p i * ∑ m : Fin sys.M, ∫ ω₀, ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 *
          ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2 ∂baseMeasure sys := fun i ↦ by
    rw [integral_const_mul,
      integral_finset_sum_integrable Finset.univ _ fun m _ ↦
        integrable_norm_sq_mul_of_four (hmem_gChan i m) (hmem_gChan k m)]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcont_mm : Continuous fun p : ChanSpace sys ↦ ‖gChan p i m‖ ^ 2 * ‖gChan p k m‖ ^ 2 :=
      ((hcont_g i m).norm.pow 2).mul ((hcont_g k m).norm.pow 2)
    rw [← integral_measurePreserving (measurePreserving_chan sys) (by fun_prop)
      (fun p : ChanSpace sys ↦ ‖gChan p i m‖ ^ 2 * ‖gChan p k m‖ ^ 2)
      hcont_mm.aestronglyMeasurable]
    simp only [hg_eq, projChan]
  simp_rw [hpull_interf, hpull_sig, hpull_gg]

end

end Papers.arxiv_2110_06439

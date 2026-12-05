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
public import Papers.arxiv_2110_06439.SingleUserMoments
public import Papers.arxiv_2110_06439.ClosedFormRates
public import Papers.arxiv_2110_06439.CrossMoments
public import Papers.arxiv_2110_06439.CrossFourthMoments
public import Papers.arxiv_2110_06439.InterferenceKernels
import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.Order.Chebyshev

/-!
# Repaired Compiled Eq. (13) `expInterf`, MRC Interference Power & Closed-Form Rate Assembly

Formalizes repaired compiled eq. (13) (``) `expInterf_eq`, `integral_mrcInterf_norm_sq`,
explicit closed-form rate expressions (`closedFormSignal`, `closedFormInterf`, `closedFormNoise`,
`closedFormEntryCrossFourth`, `closedFormHwi`, `closedFormRate`), and the exact identities
`expHwi_closedForm_eq` (compiled eq. (15) ``) and `achievableRate_closedForm_eq`
(compiled eq. (11) ``) of Dai et al., `arXiv:2110.06439v1`.
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

private noncomputable abbrev cgPi (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi fun _ : ι ↦ complexGaussian1D 0 1

private lemma norm_exp_add_I' (x y : ℝ) : ‖Complex.exp (((x : ℂ) + y) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_add]; exact Complex.norm_exp_ofReal_mul_I _

private lemma memLp_star {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp (fun x ↦ star (f x)) p μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

private lemma int_add {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma integral_add3 {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f₁ f₂ f₃ : α → E} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ x, f₁ x + f₂ x + f₃ x ∂μ) = (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + ∫ x, f₃ x ∂μ := by
  rw [integral_add (int_add h₁ h₂) h₃, integral_add h₁ h₂]

private lemma memLp_eval_cgPi {ι : Type*} [Fintype ι] (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ z i) p (cgPi ι) :=
  memLp_eval_pi (fun _ : ι ↦ complexGaussian1D 0 1) i (memLp_id_complexGaussian1D 0 1 p hp)

/-! ### 1. Repaired Compiled Eq. (13) `expInterf` & MRC Interference Power (`HWI.tex:231-239`) -/

/-- Repaired closed-form interference expectation `E^{k,i}_{\mathrm{interf}}(\Theta) =
E\{\|g_k^H g_i\|^2\}` for `k \neq i` (`HWI.tex`, compiled eq. (13) ``). -/
theorem expInterf_eq (sys : SystemParams) (hvalid : sys.Valid) (θ : Fin sys.N → ℝ)
    {k i : Fin sys.K} (hki : k ≠ i) :
    expInterf sys θ k i =
      (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i *
          sys.ρ ^ 2 * sys.ε k * sys.ε i * phaseNoiseCrossFourthMoment sys k i θ +
        (sys.M : ℝ) * channelScale sys k * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
          (channelScale sys i * (sys.ρ * sys.M * sys.N + sys.N * sys.ε i +
            sys.N + 2 * sys.M) + sys.ξ i) +
        (sys.M : ℝ) * channelScale sys i * sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ *
          (channelScale sys k * (sys.ρ * sys.M * sys.N + sys.N * sys.ε k +
            sys.N + 2 * sys.M) + sys.ξ k) +
        (sys.M : ℝ) * (sys.N : ℝ) ^ 2 * channelScale sys k * channelScale sys i *
          (sys.M * sys.ρ ^ 2 + sys.ρ * (sys.ε i + sys.ε k + 2) +
            (sys.ε k + 1) * (sys.ε i + 1)) +
        (sys.M : ℝ) ^ 2 * sys.N * channelScale sys k * channelScale sys i *
          (2 * sys.ρ + sys.ε k + sys.ε i + 1) +
        (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i * sys.ε k * sys.ε i *
          ‖losUserInnerProd sys k i‖ ^ 2 +
        2 * (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i * sys.ρ * sys.ε i *
          sys.ε k * phaseNoiseCrossCoeff sys k i θ +
        (sys.M : ℝ) * (channelScale sys i * sys.ξ k * sys.N * (sys.ρ + sys.ε i + 1) +
          channelScale sys k * sys.ξ i * sys.N * (sys.ρ + sys.ε k + 1) +
          sys.ξ i * sys.ξ k) := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hint_c : Integrable (fun p : ChanSpace sys ↦
      ‖∑ m : Fin sys.M, star (gChan sys θ k m p) * gChan sys θ i m p‖ ^ 2) (chanMeas sys) :=
    integrable_norm_sq_of_memLp_two (memLp_finset_sum_aux Finset.univ _ fun m _ ↦
      (memLp_star (memLp_gChan sys θ k m)).mul (memLp_gChan sys θ i m))
  rw [expInterf_def, show (fun ω₀ : BaseSample sys ↦
        ‖∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
          combinedChannelVec sys θ ω₀ i m‖ ^ 2) =
      fun ω₀ ↦ ‖∑ m : Fin sys.M,
        star (risElemOnRis sys θ k m (ω₀.1, ω₀.2.1, ω₀.2.2.1) +
          (Real.sqrt (sys.ξ k) : ℂ) * ω₀.2.2.2.1 k m) *
        (risElemOnRis sys θ i m (ω₀.1, ω₀.2.1, ω₀.2.2.1) +
          (Real.sqrt (sys.ξ i) : ℂ) * ω₀.2.2.2.1 i m)‖ ^ 2 from funext fun _ ↦ by
      simp_rw [combinedChannelVec_eq_gChan, gChan_def, add_comm],
    integral_baseMeasure_ris_dir sys (fun q d ↦ ‖∑ m : Fin sys.M,
      star (risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * d k m) *
      (risElemOnRis sys θ i m q + (Real.sqrt (sys.ξ i) : ℂ) * d i m)‖ ^ 2)
      (hint_c.congr (ae_of_all _ fun _ ↦ by simp only [gChan_def, add_comm]))]
  have hstep_d : ∀ q : RisSpace sys,
      (∫ d : Fin sys.K → Fin sys.M → ℂ, ‖∑ m : Fin sys.M,
          star (risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * d k m) *
          (risElemOnRis sys θ i m q + (Real.sqrt (sys.ξ i) : ℂ) * d i m)‖ ^ 2
          ∂directNlosMeas sys) =
        ‖∑ m : Fin sys.M, star (risElemOnRis sys θ k m q) * risElemOnRis sys θ i m q‖ ^ 2 +
          sys.ξ k * ∑ m : Fin sys.M, ‖risElemOnRis sys θ i m q‖ ^ 2 +
          sys.ξ i * ∑ m : Fin sys.M, ‖risElemOnRis sys θ k m q‖ ^ 2 +
          (sys.M : ℝ) * sys.ξ k * sys.ξ i := fun q ↦ by
    let vk := fun m ↦ risElemOnRis sys θ k m q; let vi := fun m ↦ risElemOnRis sys θ i m q
    let sk := (Real.sqrt (sys.ξ k) : ℂ); let si := (Real.sqrt (sys.ξ i) : ℂ)
    let μd := (cgPi (Fin sys.M)).prod (cgPi (Fin sys.M))
    have hm_d : Integrable (fun p : (Fin sys.M → ℂ) × (Fin sys.M → ℂ) ↦
        ‖∑ m : Fin sys.M, star (vk m + sk * p.1 m) * (vi m + si * p.2 m)‖ ^ 2) μd :=
      integrable_norm_sq_of_memLp_two (memLp_finset_sum_aux Finset.univ _ fun m _ ↦
        (memLp_star ((memLp_const _).add (memLp_comp_measurePreserving measurePreserving_fst
          ((memLp_eval_cgPi m 4 (by simp)).const_mul _)))).mul
          ((memLp_const _).add (memLp_comp_measurePreserving measurePreserving_snd
            ((memLp_eval_cgPi m 4 (by simp)).const_mul _))))
    rw [directNlosMeas_def, integral_eval_pair_pi (fun _ ↦ cgPi (Fin sys.M)) hki
        (fun p : (Fin sys.M → ℂ) × (Fin sys.M → ℂ) ↦
          ‖∑ m, star (vk m + sk * p.1 m) * (vi m + si * p.2 m)‖ ^ 2) (by fun_prop),
      integral_prod _ hm_d]
    have hi_step : ∀ dk : Fin sys.M → ℂ, (∫ di : Fin sys.M → ℂ,
          ‖∑ m, star (vk m + sk * dk m) * (vi m + si * di m)‖ ^ 2 ∂cgPi (Fin sys.M)) =
        ‖∑ m, star (vk m + sk * dk m) * vi m‖ ^ 2 +
          sys.ξ i * ∑ m, ‖vk m + sk * dk m‖ ^ 2 := fun dk ↦ by
      rw [show (fun di : Fin sys.M → ℂ ↦
            ‖∑ m, star (vk m + sk * dk m) * (vi m + si * di m)‖ ^ 2) = fun di ↦
          ‖(∑ m, star (vk m + sk * dk m) * vi m) +
            ∑ m, (star (vk m + sk * dk m) * si) * di m‖ ^ 2 from funext fun _ ↦ by
          simp only [mul_add, Finset.sum_add_distrib]
          exact congrArg (‖·‖ ^ 2) (congrArg₂ (· + ·) rfl
            (Finset.sum_congr rfl fun _ _ ↦ by ring)),
        integral_norm_sq_add_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one)]
      simp_rw [norm_mul, mul_pow, norm_star, si, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hvalid.ξ_nonneg i), one_mul, ← Finset.sum_mul]; ring
    simp_rw [hi_step]
    have hd_1 : Integrable (fun dk : Fin sys.M → ℂ ↦
        ‖∑ m, star (vk m + sk * dk m) * vi m‖ ^ 2) (cgPi (Fin sys.M)) :=
      integrable_norm_sq_of_four (memLp_finset_sum_aux Finset.univ _ fun m _ ↦
        (memLp_star ((memLp_const _).add ((memLp_eval_cgPi m 4 (by simp)).const_mul _))).mul_const
          _)
    have hd_2 : Integrable (fun dk : Fin sys.M → ℂ ↦
        sys.ξ i * ∑ m, ‖vk m + sk * dk m‖ ^ 2) (cgPi (Fin sys.M)) :=
      (integrable_finset_sum_aux Finset.univ _ fun m _ ↦ integrable_norm_sq_of_four
        ((memLp_const _).add ((memLp_eval_cgPi m 4 (by simp)).const_mul _))).const_mul _
    have hd_sum : (∫ dk : Fin sys.M → ℂ, ∑ m, ‖vk m + sk * dk m‖ ^ 2 ∂cgPi (Fin sys.M)) =
        ∑ m, ∫ dk : Fin sys.M → ℂ, ‖vk m + sk * dk m‖ ^ 2 ∂cgPi (Fin sys.M) :=
      integral_finset_sum_integrable Finset.univ _ fun m _ ↦ integrable_norm_sq_of_four
        ((memLp_const _).add ((memLp_eval_cgPi m 4 (by simp)).const_mul _))
    rw [integral_add hd_1 hd_2, integral_const_mul, hd_sum]
    have h1_val : (∫ dk : Fin sys.M → ℂ, ‖∑ m, star (vk m + sk * dk m) * vi m‖ ^ 2
        ∂cgPi (Fin sys.M)) =
        ‖∑ m, star (vk m) * vi m‖ ^ 2 + sys.ξ k * ∑ m, ‖vi m‖ ^ 2 := by
      simp_rw [← norm_star (∑ m, star (vk m + sk * _) * vi m), star_sum, star_mul, star_add,
        star_star, mul_add, Finset.sum_add_distrib, ← mul_assoc (star (vi _)) sk,
        integral_norm_sq_add_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one)]
      rw [show (∑ m, star (vi m) * vk m) = star (∑ m, star (vk m) * vi m) from by
        rw [star_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm], norm_star]
      simp_rw [norm_mul, mul_pow, norm_star, sk, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hvalid.ξ_nonneg k), one_mul, ← Finset.sum_mul]; ring
    have h2_val : ∀ m, (∫ dk : Fin sys.M → ℂ, ‖vk m + sk * dk m‖ ^ 2 ∂cgPi (Fin sys.M)) =
        ‖vk m‖ ^ 2 + sys.ξ k := fun m ↦ by
      rw [integral_eval_pi (fun _ ↦ complexGaussian1D 0 1) m (fun z ↦ ‖vk m + sk * z‖ ^ 2)
          (by fun_prop), integral_norm_sq_const_add_mul_complexGaussian1D _ _ zero_le_one]
      simp [sk, Real.sq_sqrt (hvalid.ξ_nonneg k)]
    simp_rw [h1_val, h2_val, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  simp_rw [hstep_d]
  have hi_dot : Integrable (fun q : RisSpace sys ↦
      ‖∑ m : Fin sys.M, star (risElemOnRis sys θ k m q) * risElemOnRis sys θ i m q‖ ^ 2)
      (risMeas sys) :=
    integrable_norm_sq_of_memLp_two (memLp_finset_sum_aux Finset.univ _ fun m _ ↦
      (memLp_star (memLp_risElemOnRis sys θ k m)).mul (memLp_risElemOnRis sys θ i m))
  have hi_sq : ∀ j, Integrable (fun q : RisSpace sys ↦
      ∑ m : Fin sys.M, ‖risElemOnRis sys θ j m q‖ ^ 2) (risMeas sys) := fun j ↦
    integrable_finset_sum_aux Finset.univ _ fun m _ ↦
      integrable_norm_sq_of_four (memLp_risElemOnRis sys θ j m)
  rw [integral_add (int_add (int_add hi_dot ((hi_sq i).const_mul _)) ((hi_sq k).const_mul _))
      (integrable_const _),
    integral_add (int_add hi_dot ((hi_sq i).const_mul _)) ((hi_sq k).const_mul _),
    integral_add hi_dot ((hi_sq i).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_finset_sum_integrable Finset.univ _ fun m _ ↦
      integrable_norm_sq_of_four (memLp_risElemOnRis sys θ i m),
    integral_finset_sum_integrable Finset.univ _ fun m _ ↦
      integrable_norm_sq_of_four (memLp_risElemOnRis sys θ k m)]
  have hm_sq : ∀ j (m : Fin sys.M), (∫ q : RisSpace sys, ‖risElemOnRis sys θ j m q‖ ^ 2
      ∂risMeas sys) = channelScale sys j * (sys.ρ * sys.ε j * phaseNoiseCoeff sys j θ +
        sys.ρ * sys.N + sys.ε j * sys.N + sys.N) := fun j m ↦ by
    rw [← integral_baseMeasure_ris sys _ (integrable_norm_sq_of_four
      (memLp_risElemOnRis sys θ j m)).1]
    simp_rw [← risChannelElem_eq_risElemOnRis]
    exact integral_norm_sq_risChannelElem sys hvalid θ j m
  simp_rw [hm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hi_dot_23 : ∀ t, Integrable (fun r : (Fin sys.M → Fin sys.N → ℂ) ×
      (Fin sys.K → Fin sys.N → ℂ) ↦ ‖∑ m : Fin sys.M,
        star (risElemOnRis sys θ k m (t, r.1, r.2)) * risElemOnRis sys θ i m (t, r.1, r.2)‖ ^ 2)
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := fun t ↦
    integrable_norm_sq_of_memLp_two (memLp_finset_sum_aux Finset.univ _ fun m _ ↦
      (memLp_star (memLp_risElemOnRis_23 sys θ t k m)).mul (memLp_risElemOnRis_23 sys θ t i m))
  rw [integral_risMeas_θhH sys _ hi_dot hi_dot_23]
  simp_rw [integral_risBs_dot_sq sys hvalid]
  have hh_step : ∀ t : Fin sys.N → ℝ, (∫ h : Fin sys.K → Fin sys.N → ℂ,
      channelScale sys k * channelScale sys i *
        ((sys.M : ℝ) ^ 2 * ‖star (rfA sys θ t h k) * rfA sys θ t h i +
            ∑ n, star (rfU sys θ t h k n) * rfU sys θ t h i n‖ ^ 2 +
          (sys.M : ℝ) * (‖rfA sys θ t h k‖ ^ 2 * rfS sys h i +
            ‖rfA sys θ t h i‖ ^ 2 * rfS sys h k + rfS sys h k * rfS sys h i))
      ∂userRisNlosMeas sys) =
      let fk := ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2
      let fi := ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2
      let cr := (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
        star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) * losUserInnerProd sys k i).re
      channelScale sys k * channelScale sys i *
        ((sys.M : ℝ) ^ 2 * (sys.ρ ^ 2 * sys.ε k * sys.ε i * fk * fi +
          sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 +
          2 * sys.ρ * sys.ε k * sys.ε i * cr +
          sys.ρ ^ 2 * sys.ε i * sys.N * fi + sys.ε i * sys.N + 2 * sys.ρ * sys.ε i * fi +
          sys.ρ ^ 2 * sys.ε k * sys.N * fk + sys.ε k * sys.N + 2 * sys.ρ * sys.ε k * fk +
          sys.N * (1 + 2 * sys.ρ) + (sys.N : ℝ) ^ 2 * sys.ρ ^ 2) +
          (sys.M : ℝ) * ((sys.ρ * sys.ε k * fk + sys.ρ * sys.N) * (sys.ε i * sys.N + sys.N) +
            (sys.ρ * sys.ε i * fi + sys.ρ * sys.N) * (sys.ε k * sys.N + sys.N) +
            (sys.ε k * sys.N + sys.N) * (sys.ε i * sys.N + sys.N))) := fun t ↦ by
    let fk := ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2
    let fi := ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2
    let Af (j : Fin sys.K) (z : Fin sys.N → ℂ) :=
      (Real.sqrt (sys.ρ * sys.ε j) : ℂ) * risAngleProj sys j (noisyRisPhaseMatrix θ t) +
        (Real.sqrt sys.ρ : ℂ) * ∑ n, star (risBsSteeringVec sys n) *
          Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I) * z n
    let Sf (j : Fin sys.K) (z : Fin sys.N → ℂ) :=
      ∑ n, ‖(Real.sqrt (sys.ε j) : ℂ) * userRisSteeringVec sys j n + z n‖ ^ 2
    have hA_eq : ∀ h j, rfA sys θ t h j = Af j (h j) := fun h j ↦ rfA_def sys θ t h j
    have hS_eq : ∀ h j, rfS sys h j = Sf j (h j) := fun h j ↦ rfS_def sys h j
    have hA_int : ∀ j, (∫ z : Fin sys.N → ℂ, ‖Af j z‖ ^ 2 ∂cgPi (Fin sys.N)) =
        sys.ρ * sys.ε j * ‖risAngleProj sys j (noisyRisPhaseMatrix θ t)‖ ^ 2 +
          sys.ρ * sys.N := fun j ↦ by
      have hAe : ∀ z, Af j z = (Real.sqrt (sys.ρ * sys.ε j) : ℂ) *
          risAngleProj sys j (noisyRisPhaseMatrix θ t) + ∑ n, ((Real.sqrt sys.ρ : ℂ) *
          star (risBsSteeringVec sys n) * Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)) *
          z n := fun _ ↦ by
        dsimp only [Af]; congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hAe, integral_norm_sq_add_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one)]
      simp [norm_exp_add_I', mul_pow, Real.sq_sqrt hvalid.ρ_nonneg,
        Real.sq_sqrt (mul_nonneg hvalid.ρ_nonneg (hvalid.ε_nonneg j))]; ring
    have hS_int : ∀ j, (∫ z : Fin sys.N → ℂ, Sf j z ∂cgPi (Fin sys.N)) =
        sys.ε j * sys.N + sys.N := fun j ↦ by
      have hS_sum : (∫ z : Fin sys.N → ℂ, Sf j z ∂cgPi (Fin sys.N)) =
          ∑ n, ∫ z : Fin sys.N → ℂ,
            ‖(Real.sqrt (sys.ε j) : ℂ) * userRisSteeringVec sys j n + z n‖ ^ 2
            ∂cgPi (Fin sys.N) :=
        integral_finset_sum_integrable Finset.univ _ fun n _ ↦
          integrable_norm_sq_of_four ((memLp_const _).add (memLp_eval_cgPi n 4 (by simp)))
      have h1 : ∀ n, (∫ z : Fin sys.N → ℂ,
          ‖(Real.sqrt (sys.ε j) : ℂ) * userRisSteeringVec sys j n + z n‖ ^ 2 ∂cgPi (Fin sys.N)) =
          sys.ε j + 1 := fun n ↦ by
        rw [show (fun z : Fin sys.N → ℂ ↦
            ‖(Real.sqrt (sys.ε j) : ℂ) * userRisSteeringVec sys j n + z n‖ ^ 2) = fun z ↦
            ‖(Real.sqrt (sys.ε j) : ℂ) * userRisSteeringVec sys j n + 1 * z n‖ ^ 2 from
            funext fun _ ↦ by simp,
          integral_eval_pi (fun _ ↦ complexGaussian1D 0 1) n (fun w : ℂ ↦
            ‖(Real.sqrt (sys.ε j) : ℂ) * userRisSteeringVec sys j n + 1 * w‖ ^ 2) (by fun_prop),
          integral_norm_sq_const_add_mul_complexGaussian1D _ _ zero_le_one]
        simp [Real.sq_sqrt (hvalid.ε_nonneg j)]
      rw [hS_sum]; simp_rw [h1]; simp; ring
    have hrest : (∫ h : Fin sys.K → Fin sys.N → ℂ,
        ‖rfA sys θ t h k‖ ^ 2 * rfS sys h i + ‖rfA sys θ t h i‖ ^ 2 * rfS sys h k +
          rfS sys h k * rfS sys h i ∂userRisNlosMeas sys) =
        (sys.ρ * sys.ε k * fk + sys.ρ * sys.N) * (sys.ε i * sys.N + sys.N) +
          (sys.ρ * sys.ε i * fi + sys.ρ * sys.N) * (sys.ε k * sys.N + sys.N) +
          (sys.ε k * sys.N + sys.N) * (sys.ε i * sys.N + sys.N) := by
      simp_rw [hA_eq, hS_eq]
      rw [userRisNlosMeas_def, integral_eval_pair_pi (fun _ ↦ cgPi (Fin sys.N)) hki
        (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦
          ‖Af k p.1‖ ^ 2 * Sf i p.2 + ‖Af i p.2‖ ^ 2 * Sf k p.1 + Sf k p.1 * Sf i p.2)
        (by fun_prop)]
      have iA : ∀ j, Integrable (fun z ↦ ‖Af j z‖ ^ 2) (cgPi (Fin sys.N)) := fun j ↦
        integrable_norm_sq_of_four (memLp_rfA_cgPi sys θ t j 4 (by simp))
      have iS : ∀ j, Integrable (Sf j) (cgPi (Fin sys.N)) := fun j ↦
        integrable_finset_sum_aux Finset.univ _ fun n _ ↦
          integrable_norm_sq_of_four ((memLp_const _).add (memLp_eval_cgPi n 4 (by simp)))
      rw [integral_add3 ((iA k).mul_prod (iS i)) ((iS k).mul_prod (iA i) |>.congr
          (ae_of_all _ fun _ ↦ by dsimp; ring)) ((iS k).mul_prod (iS i)),
        integral_prod_mul (f := fun z ↦ ‖Af k z‖ ^ 2) (g := Sf i),
        show (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦ ‖Af i p.2‖ ^ 2 * Sf k p.1) =
          fun p ↦ Sf k p.1 * ‖Af i p.2‖ ^ 2 from funext fun _ ↦ by ring,
        integral_prod_mul (f := Sf k) (g := fun z ↦ ‖Af i z‖ ^ 2),
        integral_prod_mul (f := Sf k) (g := Sf i), hA_int k, hA_int i, hS_int k, hS_int i]
      dsimp only [fk, fi]; ring
    have hi_d : Integrable (fun h : Fin sys.K → Fin sys.N → ℂ ↦
        ‖star (rfA sys θ t h k) * rfA sys θ t h i +
          ∑ n, star (rfU sys θ t h k n) * rfU sys θ t h i n‖ ^ 2) (userRisNlosMeas sys) := by
      have hp_int : Integrable (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦
          ‖star (Af k p.1) * Af i p.2 + ∑ n,
            (star ((Real.sqrt (sys.ε k) : ℂ) * userRisSteeringVec sys k n) + star (p.1 n)) *
              ((Real.sqrt (sys.ε i) : ℂ) * userRisSteeringVec sys i n + p.2 n)‖ ^ 2)
          ((cgPi (Fin sys.N)).prod (cgPi (Fin sys.N))) := by
        let mA : ∀ j, MemLp (Af j) 4 (cgPi (Fin sys.N)) := fun j ↦
          memLp_rfA_cgPi sys θ t j 4 (by simp)
        let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
        exact integrable_norm_sq_of_memLp_two
          ((memLp_comp_measurePreserving measurePreserving_fst (memLp_star (mA k))).mul
            (memLp_comp_measurePreserving measurePreserving_snd (mA i)) |>.add
            (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
              ((memLp_const (star ((Real.sqrt (sys.ε k) : ℂ) * userRisSteeringVec sys k n))).add
                (memLp_comp_measurePreserving measurePreserving_fst
                  (memLp_star (memLp_eval_cgPi n 4 (by simp))))).mul
                ((memLp_const ((Real.sqrt (sys.ε i) : ℂ) * userRisSteeringVec sys i n)).add
                  (memLp_comp_measurePreserving measurePreserving_snd
                    (memLp_eval_cgPi n 4 (by simp))))))
      rw [userRisNlosMeas_def]
      exact (TauCeti.measurePreserving_eval_pair (fun _ : Fin sys.K ↦ cgPi (Fin sys.N)) hki
        |>.integrable_comp_of_integrable hp_int).congr (ae_of_all _ fun h ↦ by
        dsimp only [Function.comp_def]
        exact congrArg (‖·‖ ^ 2) (congrArg₂ (· + ·) (by simp only [hA_eq])
          (Finset.sum_congr rfl fun n _ ↦ (star_rfU_mul_rfU sys θ t h k i n).symm)))
    have hi_r : Integrable (fun h : Fin sys.K → Fin sys.N → ℂ ↦
        ‖rfA sys θ t h k‖ ^ 2 * rfS sys h i + ‖rfA sys θ t h i‖ ^ 2 * rfS sys h k +
          rfS sys h k * rfS sys h i) (userRisNlosMeas sys) := by
      have hp_int : Integrable (fun p : (Fin sys.N → ℂ) × (Fin sys.N → ℂ) ↦
          ‖Af k p.1‖ ^ 2 * Sf i p.2 + ‖Af i p.2‖ ^ 2 * Sf k p.1 + Sf k p.1 * Sf i p.2)
          ((cgPi (Fin sys.N)).prod (cgPi (Fin sys.N))) := by
        have iA : ∀ j, Integrable (fun z ↦ ‖Af j z‖ ^ 2) (cgPi (Fin sys.N)) := fun j ↦
          integrable_norm_sq_of_four (memLp_rfA_cgPi sys θ t j 4 (by simp))
        have iS : ∀ j, Integrable (Sf j) (cgPi (Fin sys.N)) := fun j ↦
          integrable_finset_sum_aux Finset.univ _ fun n _ ↦
            integrable_norm_sq_of_four ((memLp_const _).add (memLp_eval_cgPi n 4 (by simp)))
        exact ((iA k).mul_prod (iS i)).add ((iS k).mul_prod (iA i) |>.congr
          (ae_of_all _ fun _ ↦ mul_comm _ _)) |>.add ((iS k).mul_prod (iS i))
      rw [userRisNlosMeas_def]
      exact (TauCeti.measurePreserving_eval_pair (fun _ : Fin sys.K ↦ cgPi (Fin sys.N)) hki
        |>.integrable_comp_of_integrable hp_int).congr (ae_of_all _ fun _ ↦ by
        dsimp only [Function.comp_def]; simp only [hA_eq, hS_eq])
    rw [integral_const_mul, integral_add (hi_d.const_mul _) (hi_r.const_mul _),
      integral_const_mul, integral_const_mul, integral_user_dot_sq sys hvalid θ t hki, hrest]
  simp_rw [hh_step]
  let fk (t : Fin sys.N → ℝ) := ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2
  let fi (t : Fin sys.N → ℝ) := ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ ^ 2
  let cr (t : Fin sys.N → ℝ) := (risAngleProj sys k (noisyRisPhaseMatrix θ t) *
    star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) * losUserInnerProd sys k i).re
  have hk_int := integrable_risAngleProj_pow sys θ k 2
  have hi_int := integrable_risAngleProj_pow sys θ i 2
  have hki_int := integrable_risAngleProj_sq_mul sys θ k i
  have hcr_int : Integrable cr (θNoiseMeas sys) := by
    refine Integrable.of_bound (Complex.continuous_re.comp (((continuous_risAngleProj_noisy sys θ
      k).mul (continuous_risAngleProj_noisy sys θ i).star).mul_const _)).aestronglyMeasurable
      ((sys.N : ℝ) ^ 2 * ‖losUserInnerProd sys k i‖) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |cr t| ≤ ‖risAngleProj sys k (noisyRisPhaseMatrix θ t) *
          star (risAngleProj sys i (noisyRisPhaseMatrix θ t)) * losUserInnerProd sys k i‖ :=
          Complex.abs_re_le_norm _
      _ = ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ *
          ‖risAngleProj sys i (noisyRisPhaseMatrix θ t)‖ * ‖losUserInnerProd sys k i‖ := by
          rw [norm_mul, norm_mul, norm_star]
      _ ≤ (sys.N : ℝ) * sys.N * ‖losUserInnerProd sys k i‖ := by
          gcongr <;> exact norm_risAngleProj_le sys _ θ t
      _ = (sys.N : ℝ) ^ 2 * ‖losUserInnerProd sys k i‖ := by ring
  let ak := channelScale sys k; let ai := channelScale sys i
  let P4 := ak * ai * (sys.M : ℝ) ^ 2 * sys.ρ ^ 2 * sys.ε k * sys.ε i
  let Pcr := ak * ai * 2 * (sys.M : ℝ) ^ 2 * sys.ρ * sys.ε k * sys.ε i
  let Pfk := ak * ai * ((sys.M : ℝ) ^ 2 * (sys.ρ ^ 2 * sys.ε k * sys.N + 2 * sys.ρ * sys.ε k) +
    sys.M * sys.ρ * sys.ε k * (sys.ε i * sys.N + sys.N))
  let Pfi := ak * ai * ((sys.M : ℝ) ^ 2 * (sys.ρ ^ 2 * sys.ε i * sys.N + 2 * sys.ρ * sys.ε i) +
    sys.M * sys.ρ * sys.ε i * (sys.ε k * sys.N + sys.N))
  let P0 := ak * ai * ((sys.M : ℝ) ^ 2 * (sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2 +
    sys.ε i * sys.N + sys.ε k * sys.N + sys.N * (1 + 2 * sys.ρ) + (sys.N : ℝ) ^ 2 * sys.ρ ^ 2) +
    (sys.M : ℝ) * (sys.ρ * sys.N * (sys.ε i * sys.N + sys.N) +
      sys.ρ * sys.N * (sys.ε k * sys.N + sys.N) +
      (sys.ε k * sys.N + sys.N) * (sys.ε i * sys.N + sys.N)))
  rw [show (fun t : Fin sys.N → ℝ ↦ ak * ai * _) = fun t ↦
      (P4 * (fk t * fi t) + Pcr * cr t + Pfk * fk t) + (Pfi * fi t + P0) from funext fun _ ↦ by
      dsimp only [P4, Pcr, Pfk, Pfi, P0, fk, fi, cr, ak, ai]; ring,
    integral_add (int_add (int_add (hki_int.const_mul _) (hcr_int.const_mul _))
      (hk_int.const_mul _)) (int_add (hi_int.const_mul _) (integrable_const _)),
    integral_add3 (hki_int.const_mul _) (hcr_int.const_mul _) (hk_int.const_mul _),
    integral_add (hi_int.const_mul _) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    show (∫ t, fk t * fi t ∂θNoiseMeas sys) = phaseNoiseCrossFourthMoment sys k i θ from
      (phaseNoiseCrossFourthMoment_def sys k i θ).symm,
    show (∫ t, cr t ∂θNoiseMeas sys) = phaseNoiseCrossCoeff sys k i θ from
      integral_phaseNoiseCrossCoeff sys hvalid θ k i,
    show (∫ t, fk t ∂θNoiseMeas sys) = phaseNoiseCoeff sys k θ from
      θNoiseMeas_def sys ▸ integral_risAngleProj_norm_sq sys hvalid θ k,
    show (∫ t, fi t ∂θNoiseMeas sys) = phaseNoiseCoeff sys i θ from
      θNoiseMeas_def sys ▸ integral_risAngleProj_norm_sq sys hvalid θ i]
  dsimp only [P4, Pcr, Pfk, Pfi, P0, ak, ai]; ring

/-- When `k_r = 0`, `expInterf_eq` collapses `phaseNoiseCrossFourthMoment` to `c_k * c_i` and
`phaseNoiseCrossCoeff` to `\mathrm{Re}(f_k(\Theta) f_i^*(\Theta) \bar{h}_k^H \bar{h}_i)`. -/
theorem expInterf_eq_of_kr_zero (sys : SystemParams) (hvalid : sys.Valid) (hkr : sys.k_r = 0)
    (θ : Fin sys.N → ℝ) {k i : Fin sys.K} (hki : k ≠ i) :
    expInterf sys θ k i =
      (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i *
          sys.ρ ^ 2 * sys.ε k * sys.ε i * (phaseNoiseCoeff sys k θ * phaseNoiseCoeff sys i θ) +
        (sys.M : ℝ) * channelScale sys k * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
          (channelScale sys i * (sys.ρ * sys.M * sys.N + sys.N * sys.ε i +
            sys.N + 2 * sys.M) + sys.ξ i) +
        (sys.M : ℝ) * channelScale sys i * sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ *
          (channelScale sys k * (sys.ρ * sys.M * sys.N + sys.N * sys.ε k +
            sys.N + 2 * sys.M) + sys.ξ k) +
        (sys.M : ℝ) * (sys.N : ℝ) ^ 2 * channelScale sys k * channelScale sys i *
          (sys.M * sys.ρ ^ 2 + sys.ρ * (sys.ε i + sys.ε k + 2) +
            (sys.ε k + 1) * (sys.ε i + 1)) +
        (sys.M : ℝ) ^ 2 * sys.N * channelScale sys k * channelScale sys i *
          (2 * sys.ρ + sys.ε k + sys.ε i + 1) +
        (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i * sys.ε k * sys.ε i *
          ‖losUserInnerProd sys k i‖ ^ 2 +
        2 * (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i * sys.ρ * sys.ε i *
          sys.ε k * (risAngleProj sys k (risPhaseMatrix θ) *
            star (risAngleProj sys i (risPhaseMatrix θ)) * losUserInnerProd sys k i).re +
        (sys.M : ℝ) * (channelScale sys i * sys.ξ k * sys.N * (sys.ρ + sys.ε i + 1) +
          channelScale sys k * sys.ξ i * sys.N * (sys.ρ + sys.ε k + 1) +
          sys.ξ i * sys.ξ k) := by
  rw [expInterf_eq sys hvalid θ hki, phaseNoiseCrossFourthMoment_of_kr_zero sys hkr k i θ,
    phaseNoiseCrossCoeff_of_kr_zero sys hkr k i θ]

/-- MRC Interference term expectation equals `∑_{i ≠ k} p_i * expInterf sys θ k i`
(`HWI.tex`, compiled eqs. (10)–(11)). -/
theorem integral_mrcInterf_norm_sq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    (∫ ω₀ : BaseSample sys, ‖∑ i ∈ Finset.univ.erase k,
        (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
          combinedChannelVec sys θ ω₀ i m) * (Real.sqrt (sys.p i) : ℂ) * ω₀.2.2.2.2.1 i‖ ^ 2
      ∂baseMeasure sys) = ∑ i ∈ Finset.univ.erase k, sys.p i * expInterf sys θ k i := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  let ip : ChanSpace sys → Fin sys.K → ℂ := fun p i ↦
    (∑ m : Fin sys.M, star (gChan sys θ k m p) * gChan sys θ i m p) * (Real.sqrt (sys.p i) : ℂ)
  let F : ChanSpace sys → (Fin sys.K → ℂ) → ℝ := fun p x ↦
    ‖∑ i ∈ Finset.univ.erase k, ip p i * x i‖ ^ 2
  have hm_ip : ∀ i, MemLp (fun p : ChanSpace sys ↦ ip p i) 2 (chanMeas sys) := fun i ↦
    (memLp_finset_sum_aux Finset.univ _ fun m _ ↦
      (memLp_star (memLp_gChan sys θ k m)).mul (memLp_gChan sys θ i m)).mul_const _
  have hc_ip : ∀ i, Continuous fun p : ChanSpace sys ↦ ip p i := fun i ↦
    (continuous_finset_sum_aux Finset.univ _ fun m _ ↦
      (continuous_gChan sys θ k m).star.mul (continuous_gChan sys θ i m)).mul_const _
  have hx_int : ∀ i, Integrable (fun x : Fin sys.K → ℂ ↦ ‖x i‖ ^ 2) (signalMeas sys) := fun i ↦
    signalMeas_def sys ▸ integrable_eval_pi (fun _ : Fin sys.K ↦ complexGaussian1D 0 1) i
      (integrable_norm_sq_complexGaussian1D 0 1)
  have hjoint : Integrable (fun q : ChanSpace sys × (Fin sys.K → ℂ) ↦ F q.1 q.2)
      ((chanMeas sys).prod (signalMeas sys)) := by
    have hdom := (integrable_finset_sum_aux (Finset.univ.erase k) _ fun i _ ↦
      (integrable_norm_sq_of_memLp_two (hm_ip i)).mul_prod (hx_int i)).const_mul
      (((Finset.univ.erase k).card : ℝ))
    have hcont : Continuous fun q : ChanSpace sys × (Fin sys.K → ℂ) ↦ F q.1 q.2 :=
      (continuous_finset_sum_aux (Finset.univ.erase k) _ fun i _ ↦
        ((hc_ip i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)).norm.pow 2
    refine Integrable.mono' hdom hcont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖∑ i ∈ Finset.univ.erase k, ip q.1 i * q.2 i‖ ^ 2
        ≤ (∑ i ∈ Finset.univ.erase k, ‖ip q.1 i * q.2 i‖) ^ 2 := by gcongr; exact norm_sum_le _ _
      _ ≤ ((Finset.univ.erase k).card : ℝ) * ∑ i ∈ Finset.univ.erase k, ‖ip q.1 i * q.2 i‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = ((Finset.univ.erase k).card : ℝ) *
            ∑ i ∈ Finset.univ.erase k, ‖ip q.1 i‖ ^ 2 * ‖q.2 i‖ ^ 2 := by simp [mul_pow]
  rw [show (fun ω₀ : BaseSample sys ↦ ‖∑ i ∈ Finset.univ.erase k,
        (∑ m : Fin sys.M, star (combinedChannelVec sys θ ω₀ k m) *
          combinedChannelVec sys θ ω₀ i m) * (Real.sqrt (sys.p i) : ℂ) * ω₀.2.2.2.2.1 i‖ ^ 2) =
      fun ω₀ ↦ F ((ω₀.1, ω₀.2.1, ω₀.2.2.1), ω₀.2.2.2.1) ω₀.2.2.2.2.1 from funext fun _ ↦ by
      simp only [F, ip, combinedChannelVec_eq_gChan, mul_assoc],
    integral_baseMeasure_chan_tail sys (signalMeas sys) (fun t ↦ t.1) measurePreserving_fst
      measurable_fst F hjoint]
  simp_rw [show ∀ p : ChanSpace sys, (∫ x : Fin sys.K → ℂ, F p x ∂signalMeas sys) =
      ∑ i ∈ Finset.univ.erase k, sys.p i * ‖∑ m : Fin sys.M,
        star (gChan sys θ k m p) * gChan sys θ i m p‖ ^ 2 from fun p ↦ by
    let c : Fin sys.K → ℂ := fun i ↦ if i = k then 0 else ip p i
    have hf : ∀ x : Fin sys.K → ℂ, F p x = ‖∑ i : Fin sys.K, c i * x i‖ ^ 2 := fun x ↦ by
      dsimp only [F]; congr 2; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [c, ↓reduceIte, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    simp_rw [hf, signalMeas_def, integral_norm_sq_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [c, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, one_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [ip, (Finset.mem_erase.mp hi).1, mul_pow, Real.sq_sqrt (hvalid.p_nonneg i)]; ring]
  rw [integral_finset_sum_integrable (Finset.univ.erase k)
    (fun i p ↦ sys.p i * ‖∑ m : Fin sys.M, star (gChan sys θ k m p) * gChan sys θ i m p‖ ^ 2)
    fun i _ ↦ (integrable_norm_sq_of_memLp_two (memLp_finset_sum_aux Finset.univ _ fun m _ ↦
      (memLp_star (memLp_gChan sys θ k m)).mul (memLp_gChan sys θ i m))).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : Continuous fun p : ChanSpace sys ↦
      ‖∑ m : Fin sys.M, star (gChan sys θ k m p) * gChan sys θ i m p‖ ^ 2 :=
    (continuous_finset_sum_aux Finset.univ _ fun m _ ↦
      (continuous_gChan sys θ k m).star.mul (continuous_gChan sys θ i m)).norm.pow 2
  rw [integral_const_mul, expInterf_def,
    ← integral_measurePreserving (measurePreserving_chan sys) (by fun_prop)
      (fun p : ChanSpace sys ↦ ‖∑ m, star (gChan sys θ k m p) * gChan sys θ i m p‖ ^ 2)
      hc.aestronglyMeasurable]
  congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [combinedChannelVec_eq_gChan])

/-! ### 2. Closed-Form HWI & Achievable Rate (``, ``) -/

/-- Closed-form signal expectation `E^k_{\mathrm{signal}}(\Theta)`
(`HWI.tex`, compiled eq. (12)). -/
noncomputable def closedFormSignal (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) : ℝ :=
  (sys.M : ℝ) ^ 2 * channelScale sys k ^ 2 * sys.ρ ^ 2 * sys.ε k ^ 2 *
      phaseNoiseFourthMoment sys k θ +
    2 * channelScale sys k * sys.M * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
      (sys.ξ k * (sys.M + 1) + channelScale sys k * (2 * sys.M + 2 * sys.M * sys.N * sys.ρ +
        sys.M * sys.N + sys.M * sys.N * sys.ε k + sys.N + sys.N * sys.ε k + 2)) +
    channelScale sys k ^ 2 * (sys.M : ℝ) ^ 2 * (sys.N : ℝ) ^ 2 *
      (2 * sys.ρ ^ 2 + sys.ε k ^ 2 + 2 * sys.ρ * sys.ε k + 2 * sys.ρ + 2 * sys.ε k + 1) +
    channelScale sys k ^ 2 * sys.M * (sys.N : ℝ) ^ 2 *
      (sys.ε k ^ 2 + 2 * sys.ρ * sys.ε k + 2 * sys.ρ + 2 * sys.ε k + 1) +
    channelScale sys k * sys.M * sys.N * (sys.M + 1) *
      (channelScale sys k * (2 * sys.ρ + 2 * sys.ε k + 1) +
        2 * sys.ξ k * (sys.ρ + sys.ε k + 1)) +
    sys.ξ k ^ 2 * ((sys.M : ℝ) ^ 2 + sys.M)

/-- Definitional unfolding lemma for `closedFormSignal`. -/
theorem closedFormSignal_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    closedFormSignal sys θ k =
      (sys.M : ℝ) ^ 2 * channelScale sys k ^ 2 * sys.ρ ^ 2 * sys.ε k ^ 2 *
          phaseNoiseFourthMoment sys k θ +
        2 * channelScale sys k * sys.M * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
          (sys.ξ k * (sys.M + 1) + channelScale sys k * (2 * sys.M + 2 * sys.M * sys.N * sys.ρ +
            sys.M * sys.N + sys.M * sys.N * sys.ε k + sys.N + sys.N * sys.ε k + 2)) +
        channelScale sys k ^ 2 * (sys.M : ℝ) ^ 2 * (sys.N : ℝ) ^ 2 *
          (2 * sys.ρ ^ 2 + sys.ε k ^ 2 + 2 * sys.ρ * sys.ε k + 2 * sys.ρ + 2 * sys.ε k + 1) +
        channelScale sys k ^ 2 * sys.M * (sys.N : ℝ) ^ 2 *
          (sys.ε k ^ 2 + 2 * sys.ρ * sys.ε k + 2 * sys.ρ + 2 * sys.ε k + 1) +
        channelScale sys k * sys.M * sys.N * (sys.M + 1) *
          (channelScale sys k * (2 * sys.ρ + 2 * sys.ε k + 1) +
            2 * sys.ξ k * (sys.ρ + sys.ε k + 1)) +
        sys.ξ k ^ 2 * ((sys.M : ℝ) ^ 2 + sys.M) := by
  unfold closedFormSignal; rfl

/-- Closed-form interference expectation `E^{k,i}_{\mathrm{interf}}(\Theta)` (`k ≠ i`)
(`HWI.tex`, compiled eq. (13)). -/
noncomputable def closedFormInterf (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k i : Fin sys.K) : ℝ :=
  (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i *
      sys.ρ ^ 2 * sys.ε k * sys.ε i * phaseNoiseCrossFourthMoment sys k i θ +
    (sys.M : ℝ) * channelScale sys k * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
      (channelScale sys i * (sys.ρ * sys.M * sys.N + sys.N * sys.ε i +
        sys.N + 2 * sys.M) + sys.ξ i) +
    (sys.M : ℝ) * channelScale sys i * sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ *
      (channelScale sys k * (sys.ρ * sys.M * sys.N + sys.N * sys.ε k +
        sys.N + 2 * sys.M) + sys.ξ k) +
    (sys.M : ℝ) * (sys.N : ℝ) ^ 2 * channelScale sys k * channelScale sys i *
      (sys.M * sys.ρ ^ 2 + sys.ρ * (sys.ε i + sys.ε k + 2) +
        (sys.ε k + 1) * (sys.ε i + 1)) +
    (sys.M : ℝ) ^ 2 * sys.N * channelScale sys k * channelScale sys i *
      (2 * sys.ρ + sys.ε k + sys.ε i + 1) +
    (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i * sys.ε k * sys.ε i *
      ‖losUserInnerProd sys k i‖ ^ 2 +
    2 * (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i * sys.ρ * sys.ε i *
      sys.ε k * phaseNoiseCrossCoeff sys k i θ +
    (sys.M : ℝ) * (channelScale sys i * sys.ξ k * sys.N * (sys.ρ + sys.ε i + 1) +
      channelScale sys k * sys.ξ i * sys.N * (sys.ρ + sys.ε k + 1) +
      sys.ξ i * sys.ξ k)

/-- Definitional unfolding lemma for `closedFormInterf`. -/
theorem closedFormInterf_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (k i : Fin sys.K) :
    closedFormInterf sys θ k i =
      (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i *
          sys.ρ ^ 2 * sys.ε k * sys.ε i * phaseNoiseCrossFourthMoment sys k i θ +
        (sys.M : ℝ) * channelScale sys k * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
          (channelScale sys i * (sys.ρ * sys.M * sys.N + sys.N * sys.ε i +
            sys.N + 2 * sys.M) + sys.ξ i) +
        (sys.M : ℝ) * channelScale sys i * sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ *
          (channelScale sys k * (sys.ρ * sys.M * sys.N + sys.N * sys.ε k +
            sys.N + 2 * sys.M) + sys.ξ k) +
        (sys.M : ℝ) * (sys.N : ℝ) ^ 2 * channelScale sys k * channelScale sys i *
          (sys.M * sys.ρ ^ 2 + sys.ρ * (sys.ε i + sys.ε k + 2) +
            (sys.ε k + 1) * (sys.ε i + 1)) +
        (sys.M : ℝ) ^ 2 * sys.N * channelScale sys k * channelScale sys i *
          (2 * sys.ρ + sys.ε k + sys.ε i + 1) +
        (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i * sys.ε k * sys.ε i *
          ‖losUserInnerProd sys k i‖ ^ 2 +
        2 * (sys.M : ℝ) ^ 2 * channelScale sys k * channelScale sys i * sys.ρ * sys.ε i *
          sys.ε k * phaseNoiseCrossCoeff sys k i θ +
        (sys.M : ℝ) * (channelScale sys i * sys.ξ k * sys.N * (sys.ρ + sys.ε i + 1) +
          channelScale sys k * sys.ξ i * sys.N * (sys.ρ + sys.ε k + 1) +
          sys.ξ i * sys.ξ k) := by
  unfold closedFormInterf; rfl

/-- Closed-form noise expectation `E^k_{\mathrm{noise}}(\Theta)` (`HWI.tex`, compiled eq. (14)). -/
noncomputable def closedFormNoise (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) : ℝ :=
  (sys.M : ℝ) * (channelScale sys k * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ +
    channelScale sys k * (sys.N : ℝ) * (sys.ρ + sys.ε k + 1) + sys.ξ k)

/-- Definitional unfolding lemma for `closedFormNoise`. -/
theorem closedFormNoise_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    closedFormNoise sys θ k =
      (sys.M : ℝ) * (channelScale sys k * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ +
        channelScale sys k * (sys.N : ℝ) * (sys.ρ + sys.ε k + 1) + sys.ξ k) := by
  unfold closedFormNoise; rfl

/-- Closed-form entrywise fourth-order cross moment `E[|g_{i_m}|^2 |g_{k_m}|^2]`
(`HWI.tex`, compiled eq. (16)). -/
noncomputable def closedFormEntryCrossFourth (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k i : Fin sys.K) : ℝ :=
  if i = k then
    channelScale sys k ^ 2 * (sys.ρ ^ 2 * sys.ε k ^ 2 * phaseNoiseFourthMoment sys k θ +
      4 * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ * ((sys.N : ℝ) * (sys.ρ + sys.ε k + 1) + 2) +
      2 * (sys.N : ℝ) ^ 2 * (sys.ρ + sys.ε k + 1) ^ 2 +
      2 * (sys.N : ℝ) * (2 * sys.ρ + 2 * sys.ε k + 1)) +
    4 * sys.ξ k * channelScale sys k *
      (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ + sys.ρ * sys.N + sys.ε k * sys.N + sys.N) +
    2 * sys.ξ k ^ 2
  else
    sys.ξ i * sys.ξ k +
      sys.ξ i * channelScale sys k *
        (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ + sys.ρ * sys.N + sys.ε k * sys.N + sys.N) +
      sys.ξ k * channelScale sys i *
        (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ + sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
      channelScale sys k * channelScale sys i *
        (sys.ρ ^ 2 * sys.ε k * sys.ε i * phaseNoiseCrossFourthMoment sys k i θ +
          2 * sys.ρ * sys.ε k * sys.ε i * phaseNoiseCrossCoeff sys k i θ +
          sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
            (sys.ρ * sys.N + sys.ε i * sys.N + sys.N + 2) +
          sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ *
            (sys.ρ * sys.N + sys.ε k * sys.N + sys.N + 2) +
          (sys.N : ℝ) ^ 2 * (sys.ρ ^ 2 + sys.ρ * (sys.ε k + sys.ε i + 2) +
            (sys.ε k + 1) * (sys.ε i + 1)) +
          sys.N * (2 * sys.ρ + sys.ε k + sys.ε i + 1) +
          sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2)

/-- Definitional unfolding lemma for `closedFormEntryCrossFourth`. -/
theorem closedFormEntryCrossFourth_def (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k i : Fin sys.K) :
    closedFormEntryCrossFourth sys θ k i =
      if i = k then
        channelScale sys k ^ 2 * (sys.ρ ^ 2 * sys.ε k ^ 2 * phaseNoiseFourthMoment sys k θ +
          4 * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
            ((sys.N : ℝ) * (sys.ρ + sys.ε k + 1) + 2) +
          2 * (sys.N : ℝ) ^ 2 * (sys.ρ + sys.ε k + 1) ^ 2 +
          2 * (sys.N : ℝ) * (2 * sys.ρ + 2 * sys.ε k + 1)) +
        4 * sys.ξ k * channelScale sys k *
          (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ + sys.ρ * sys.N + sys.ε k * sys.N + sys.N) +
        2 * sys.ξ k ^ 2
      else
        sys.ξ i * sys.ξ k +
          sys.ξ i * channelScale sys k *
            (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ +
              sys.ρ * sys.N + sys.ε k * sys.N + sys.N) +
          sys.ξ k * channelScale sys i *
            (sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ +
              sys.ρ * sys.N + sys.ε i * sys.N + sys.N) +
          channelScale sys k * channelScale sys i *
            (sys.ρ ^ 2 * sys.ε k * sys.ε i * phaseNoiseCrossFourthMoment sys k i θ +
              2 * sys.ρ * sys.ε k * sys.ε i * phaseNoiseCrossCoeff sys k i θ +
              sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
                (sys.ρ * sys.N + sys.ε i * sys.N + sys.N + 2) +
              sys.ρ * sys.ε i * phaseNoiseCoeff sys i θ *
                (sys.ρ * sys.N + sys.ε k * sys.N + sys.N + 2) +
              (sys.N : ℝ) ^ 2 * (sys.ρ ^ 2 + sys.ρ * (sys.ε k + sys.ε i + 2) +
                (sys.ε k + 1) * (sys.ε i + 1)) +
              sys.N * (2 * sys.ρ + sys.ε k + sys.ε i + 1) +
              sys.ε k * sys.ε i * ‖losUserInnerProd sys k i‖ ^ 2) := by
  unfold closedFormEntryCrossFourth; rfl

/-- Closed-form HWI power expectation `E^k_{\mathrm{hwi}}(\Theta)`
(`HWI.tex`, compiled eq. (15)). -/
noncomputable def closedFormHwi (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) : ℝ :=
  sys.k_u * ((∑ i ∈ Finset.univ.erase k, sys.p i * closedFormInterf sys θ k i) +
      sys.p k * closedFormSignal sys θ k) +
    (1 + sys.k_u) * sys.k_b *
      ∑ i : Fin sys.K, sys.p i * ((sys.M : ℝ) * closedFormEntryCrossFourth sys θ k i)

/-- Definitional unfolding lemma for `closedFormHwi`. -/
theorem closedFormHwi_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    closedFormHwi sys θ k =
      sys.k_u * ((∑ i ∈ Finset.univ.erase k, sys.p i * closedFormInterf sys θ k i) +
          sys.p k * closedFormSignal sys θ k) +
        (1 + sys.k_u) * sys.k_b *
          ∑ i : Fin sys.K, sys.p i * ((sys.M : ℝ) * closedFormEntryCrossFourth sys θ k i) := by
  unfold closedFormHwi; rfl

/-- Closed-form achievable ergodic rate `R_k(\Theta)`
(`HWI.tex`, compiled eq. (11) ``). -/
noncomputable def closedFormRate (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) : ℝ :=
  Real.logb 2 (1 + sys.p k * closedFormSignal sys θ k /
    ((∑ i ∈ Finset.univ.erase k, sys.p i * closedFormInterf sys θ k i) +
      closedFormHwi sys θ k + sys.σSq * closedFormNoise sys θ k))

/-- Definitional unfolding lemma for `closedFormRate`. -/
theorem closedFormRate_def (sys : SystemParams) (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    closedFormRate sys θ k =
      Real.logb 2 (1 + sys.p k * closedFormSignal sys θ k /
        ((∑ i ∈ Finset.univ.erase k, sys.p i * closedFormInterf sys θ k i) +
          closedFormHwi sys θ k + sys.σSq * closedFormNoise sys θ k)) := by
  unfold closedFormRate; rfl

/-- Closed-form identity for `expHwi` (`HWI.tex`, compiled eq. (15) ``). -/
theorem expHwi_closedForm_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) : expHwi sys θ k = closedFormHwi sys θ k := by
  rw [expHwi_eq sys hvalid θ k, expSignal_eq sys hvalid θ k, ← closedFormSignal_def]
  have hinterf : ∑ i ∈ Finset.univ.erase k, sys.p i * expInterf sys θ k i =
      ∑ i ∈ Finset.univ.erase k, sys.p i * closedFormInterf sys θ k i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [expInterf_eq sys hvalid θ (Finset.mem_erase.mp hi).1.symm, ← closedFormInterf_def]
  have hcross : (∑ i : Fin sys.K, sys.p i * ∑ m : Fin sys.M,
      ∫ ω₀, ‖combinedChannelVec sys θ ω₀ i m‖ ^ 2 * ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2
        ∂baseMeasure sys) =
      ∑ i : Fin sys.K, sys.p i * ((sys.M : ℝ) * closedFormEntryCrossFourth sys θ k i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [integral_norm_sq_mul_combinedChannelVec_eq sys hvalid θ k i _,
      ← closedFormEntryCrossFourth_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hinterf, hcross, closedFormHwi_def]

/-- Closed-form achievable ergodic rate identity (`HWI.tex`, compiled eq. (11) ``). -/
theorem achievableRate_closedForm_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    achievableRate sys θ k = closedFormRate sys θ k := by
  rw [achievableRate_def, expSignal_eq sys hvalid θ k, ← closedFormSignal_def,
    expNoise_eq sys hvalid θ k, ← closedFormNoise_def, expHwi_closedForm_eq sys hvalid θ k]
  have hinterf : ∑ i ∈ Finset.univ.erase k, sys.p i * expInterf sys θ k i =
      ∑ i ∈ Finset.univ.erase k, sys.p i * closedFormInterf sys θ k i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [expInterf_eq sys hvalid θ (Finset.mem_erase.mp hi).1.symm, ← closedFormInterf_def]
  rw [hinterf, closedFormRate_def]

end

end Papers.arxiv_2110_06439

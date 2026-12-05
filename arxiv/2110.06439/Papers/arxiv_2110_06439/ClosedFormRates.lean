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
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Single-User Fourth-Order Moments & Closed-Form Signal Power (`expSignal`)

Formalizes exact single-user fourth-order cascaded/combined channel moments (`E[|v_{k_m}|^4]`,
`E[|g_{k_m}|^4]`) and repaired compiled eq. (12) (``) `expSignal` for Section III
(`HWI.tex:222-229`) and Appendix A.1 (`HWI.tex:448-485`) of Dai et al., `arXiv:2110.06439v1`.
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

private noncomputable abbrev cgPi (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.pi fun _ : ι ↦ complexGaussian1D 0 1

private lemma norm_exp_add_I' (x y : ℝ) : ‖Complex.exp (((x : ℂ) + y) * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_add]; exact Complex.norm_exp_ofReal_mul_I _

private lemma memLp_eval_cgPi {ι : Type*} [Fintype ι] (i : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun z : ι → ℂ ↦ z i) p (cgPi ι) :=
  memLp_eval_pi (fun _ : ι ↦ complexGaussian1D 0 1) i (memLp_id_complexGaussian1D 0 1 p hp)

private lemma int_add {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma int_mul {α E : Type*} [MeasurableSpace α] [NormedRing E] {μ : Measure α}
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg

private lemma int_pow4 {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} (hf : MemLp f 4 μ) : Integrable (fun x ↦ ‖f x‖ ^ 4) μ := by
  simpa using hf.integrable_norm_rpow (by norm_num) (by simp)

private lemma integral_add3 {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {f₁ f₂ f₃ : α → E} (h₁ : Integrable f₁ μ)
    (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ x, f₁ x + f₂ x + f₃ x ∂μ) = (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + ∫ x, f₃ x ∂μ := by
  rw [integral_add (int_add h₁ h₂) h₃, integral_add h₁ h₂]

private lemma integrable_sq_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {S : α → ℝ} (hS : MemLp S 2 μ) (hnn : ∀ x, 0 ≤ S x) :
    Integrable (fun x ↦ S x ^ 2) μ :=
  (integrable_norm_sq_of_memLp_two hS).congr
    (ae_of_all _ fun x ↦ by dsimp only; rw [Real.norm_of_nonneg (hnn x)])

private lemma sum_mul_sum_eq {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [Semiring R]
    (f : ι₁ → R) (g : ι₂ → R) : (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _

private lemma integral_sum2 {α ι₁ ι₂ E : Type*} [MeasurableSpace α] [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (f : ι₁ → ι₂ → α → E)
    (hf : ∀ i j, Integrable (f i j) μ) :
    (∫ x, ∑ i, ∑ j, f i j x ∂μ) = ∑ i, ∑ j, ∫ x, f i j x ∂μ := by
  rw [integral_finset_sum_integrable Finset.univ _ fun i _ ↦
    integrable_finset_sum_aux Finset.univ _ fun j _ ↦ hf i j]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_finset_sum_integrable Finset.univ _ fun j _ ↦ hf i j

private lemma channelScale_nonneg (sys : SystemParams) (hvalid : sys.Valid) (k : Fin sys.K) :
    0 ≤ channelScale sys k := by
  rw [channelScale_def]
  positivity [hvalid.ν_nonneg, hvalid.μ_nonneg k, hvalid.ρ_nonneg, hvalid.ε_nonneg k]

/-! ### 1. RIS Factor Decomposition & Single-User Fourth Moments -/

private noncomputable def risFactorA (sys : SystemParams) (θ θ_hat : Fin sys.N → ℝ)
    (h : Fin sys.K → Fin sys.N → ℂ) (k : Fin sys.K) : ℂ :=
  (Real.sqrt (sys.ρ * sys.ε k) : ℂ) * risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat) +
    (Real.sqrt sys.ρ : ℂ) * ∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
      Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * h k n

private noncomputable def risFactorU (sys : SystemParams) (θ θ_hat : Fin sys.N → ℝ)
    (h : Fin sys.K → Fin sys.N → ℂ) (k : Fin sys.K) (n : Fin sys.N) : ℂ :=
  Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
    ((Real.sqrt (sys.ε k) : ℂ) * userRisSteeringVec sys k n + h k n)

private noncomputable def risFactorS (sys : SystemParams) (h : Fin sys.K → Fin sys.N → ℂ)
    (k : Fin sys.K) : ℝ :=
  ∑ n : Fin sys.N, ‖(Real.sqrt (sys.ε k) : ℂ) * userRisSteeringVec sys k n + h k n‖ ^ 2

private lemma risElemOnRis_eq_factor (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (q : RisSpace sys) (k : Fin sys.K) (m : Fin sys.M) :
    risElemOnRis sys θ k m q = (Real.sqrt (channelScale sys k) : ℂ) *
      (bsSteeringVec sys m * risFactorA sys θ q.1 q.2.2 k +
        ∑ n : Fin sys.N, risFactorU sys θ q.1 q.2.2 k n * q.2.1 m n) := by
  let ω₀ : BaseSample sys := (q.1, q.2.1, q.2.2, 0, 0, 0, 0)
  have h1 := risChannelElem_eq_risElemOnRis sys θ k m ω₀
  have h2 := risChannelElem_eq_four_terms sys hvalid θ ω₀ k m
  rw [h1] at h2; dsimp only [ω₀] at h2; rw [h2]; congr 1
  simp only [risComp1_apply, risComp2_apply, risComp3_apply, risComp4_apply,
    risFactorA, risFactorU, mul_add]
  have h2' : (Real.sqrt sys.ρ : ℂ) * bsSteeringVec sys m * ∑ n, star (risBsSteeringVec sys n) *
      Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) * q.2.2 k n =
      bsSteeringVec sys m * ((Real.sqrt sys.ρ : ℂ) * ∑ n, star (risBsSteeringVec sys n) *
        Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) * q.2.2 k n) := by ring
  rw [Finset.mul_sum (a := (Real.sqrt (sys.ε k) : ℂ)), h2',
    add_assoc (_ + _) (∑ _, _) (∑ _, _), ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma memLp_risElemOnRis_23 (sys : SystemParams) (θ θ_hat : Fin sys.N → ℝ)
    (k : Fin sys.K) (m : Fin sys.M) :
    MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ) ↦
        risElemOnRis sys θ k m (θ_hat, r.1, r.2)) 4
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four; simp_rw [risElemOnRis_def]
  exact memLp_finset_sum_aux Finset.univ _ fun n _ ↦
    (((((memLp_const _).add ((memLp_risProd_H sys m n 8 (by simp)).const_mul _)).const_mul _
      ).mul_const _).mul (((memLp_const _).add
      ((memLp_risProd_h sys k n 8 (by simp)).const_mul _)).const_mul _)).ae_eq
      (ae_of_all _ fun _ ↦ rfl)

private lemma integral_risBs_norm_pow_four (sys : SystemParams) (hvalid : sys.Valid)
    (θ θ_hat : Fin sys.N → ℝ) (h : Fin sys.K → Fin sys.N → ℂ) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ H, ‖risElemOnRis sys θ k m (θ_hat, H, h)‖ ^ 4 ∂risBsNlosMeas sys) =
      channelScale sys k ^ 2 * (‖risFactorA sys θ θ_hat h k‖ ^ 4 +
        4 * ‖risFactorA sys θ θ_hat h k‖ ^ 2 * risFactorS sys h k +
        2 * risFactorS sys h k ^ 2) := by
  have ha := channelScale_nonneg sys hvalid k
  rw [show (fun H ↦ ‖risElemOnRis sys θ k m (θ_hat, H, h)‖ ^ 4) = fun H ↦ channelScale sys k ^ 2 *
      ‖bsSteeringVec sys m * risFactorA sys θ θ_hat h k +
        ∑ n, risFactorU sys θ θ_hat h k n * H m n‖ ^ 4 from funext fun H ↦ by
      rw [risElemOnRis_eq_factor sys hvalid θ (θ_hat, H, h) k m]
      dsimp only; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        show |Real.sqrt (channelScale sys k)| ^ 4 = (|Real.sqrt (channelScale sys k)| ^ 2) ^ 2
          from by ring, sq_abs, Real.sq_sqrt ha],
    integral_const_mul, risBsNlosMeas_def,
    integral_eval_pi_row m (fun Hm ↦ ‖_ + ∑ n, risFactorU sys θ θ_hat h k n * Hm n‖ ^ 4)
      (by fun_prop), integral_norm_pow_four_const_add_sum_mul_complexGaussianPi]
  simp only [norm_mul, norm_bsSteeringVec, one_mul, risFactorU, Complex.norm_exp_ofReal_mul_I,
    risFactorS]

private lemma memLp_risFactorA (sys : SystemParams) (θ θ_hat : Fin sys.N → ℝ) (k : Fin sys.K) :
    MemLp (fun h : Fin sys.K → Fin sys.N → ℂ ↦ risFactorA sys θ θ_hat h k) 4
      (userRisNlosMeas sys) := by
  have hA : ∀ h, risFactorA sys θ θ_hat h k = (Real.sqrt (sys.ρ * sys.ε k) : ℂ) *
      risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat) + ∑ n, ((Real.sqrt sys.ρ : ℂ) *
      star (risBsSteeringVec sys n) * Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I)) *
      h k n := fun h ↦ by
    simp only [risFactorA, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hA]
  exact (memLp_const _).add (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
    (userRisNlosMeas_def sys ▸ memLp_pi_pi_entry k n 4 (by simp)).const_mul _)

private lemma memLp_risFactorS (sys : SystemParams) (k : Fin sys.K) :
    MemLp (fun h : Fin sys.K → Fin sys.N → ℂ ↦ risFactorS sys h k) 2 (userRisNlosMeas sys) :=
  memLp_finset_sum_aux Finset.univ _ fun n _ ↦ memLp_norm_sq_two_of_four
    ((memLp_const _).add (userRisNlosMeas_def sys ▸ memLp_pi_pi_entry k n 4 (by simp)))

private lemma integral_θh_quad_A_S (sys : SystemParams) (hvalid : sys.Valid) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) (c₁ c₂ c₃ : ℝ) :
    (∫ θ_hat, ∫ h, (c₁ * ‖risFactorA sys θ θ_hat h k‖ ^ 4 +
        c₂ * ‖risFactorA sys θ θ_hat h k‖ ^ 2 * risFactorS sys h k +
        c₃ * risFactorS sys h k ^ 2) ∂userRisNlosMeas sys ∂θNoiseMeas sys) =
      c₁ * (sys.ρ ^ 2 * sys.ε k ^ 2 * phaseNoiseFourthMoment sys k θ +
          4 * sys.ρ ^ 2 * sys.ε k * sys.N * phaseNoiseCoeff sys k θ +
          2 * sys.ρ ^ 2 * (sys.N : ℝ) ^ 2) +
        c₂ * (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ * (sys.ε k * sys.N + sys.N + 2) +
          sys.ρ * sys.N * (sys.ε k * sys.N + sys.N + 1)) +
        c₃ * (sys.ε k ^ 2 * (sys.N : ℝ) ^ 2 + 2 * sys.ε k * sys.N * (sys.N + 1) +
          sys.N * (sys.N + 1)) := by
  have hθ_in : ∀ t : Fin sys.N → ℝ, (∫ h, (c₁ * ‖risFactorA sys θ t h k‖ ^ 4 +
        c₂ * ‖risFactorA sys θ t h k‖ ^ 2 * risFactorS sys h k +
        c₃ * risFactorS sys h k ^ 2) ∂userRisNlosMeas sys) =
      let fk := ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2
      c₁ * (sys.ρ ^ 2 * sys.ε k ^ 2 * fk ^ 2 + 4 * sys.ρ ^ 2 * sys.ε k * sys.N * fk +
          2 * sys.ρ ^ 2 * (sys.N : ℝ) ^ 2) +
        c₂ * (sys.ρ * sys.ε k * fk * (sys.ε k * sys.N + sys.N + 2) +
          sys.ρ * sys.N * (sys.ε k * sys.N + sys.N + 1)) +
        c₃ * (sys.ε k ^ 2 * (sys.N : ℝ) ^ 2 + 2 * sys.ε k * sys.N * (sys.N + 1) +
          sys.N * (sys.N + 1)) := by
    intro t
    let c₀ := (Real.sqrt (sys.ρ * sys.ε k) : ℂ) * risAngleProj sys k (noisyRisPhaseMatrix θ t)
    let b : Fin sys.N → ℂ := fun n ↦ (Real.sqrt sys.ρ : ℂ) * star (risBsSteeringVec sys n) *
      Complex.exp (((θ n + t n : ℝ) : ℂ) * Complex.I)
    let u : Fin sys.N → ℂ := fun n ↦ (Real.sqrt (sys.ε k) : ℂ) * userRisSteeringVec sys k n
    have hA : ∀ h, risFactorA sys θ t h k = c₀ + ∑ n, b n * h k n := fun h ↦ by
      simp only [risFactorA, c₀, b, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hc0 : ‖c₀‖ ^ 2 =
        sys.ρ * sys.ε k * ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 := by
      simp [c₀, mul_pow, Real.sq_sqrt (mul_nonneg hvalid.ρ_nonneg (hvalid.ε_nonneg k))]
    have hb_norm : ∀ n, ‖b n‖ ^ 2 = sys.ρ := fun n ↦ by
      simp [b, norm_exp_add_I', sq_abs, Real.sq_sqrt hvalid.ρ_nonneg]
    have hu_norm : ∀ n, ‖u n‖ ^ 2 = sys.ε k := fun n ↦ by
      simp [u, Real.sq_sqrt (hvalid.ε_nonneg k)]
    have hbu : (∑ n, b n * u n) = c₀ := by
      simp only [c₀, b, u, risAngleProj_noisyRisPhaseMatrix, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Real.sqrt_mul hvalid.ρ_nonneg]; push_cast; ring
    have hA4 := memLp_risFactorA sys θ t k; have hS2 := memLp_risFactorS sys k
    let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
    have h1 : (∫ h, ‖risFactorA sys θ t h k‖ ^ 4 ∂userRisNlosMeas sys) =
        sys.ρ ^ 2 * sys.ε k ^ 2 * (‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2) ^ 2 +
          4 * sys.ρ ^ 2 * sys.ε k * sys.N * ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 +
          2 * sys.ρ ^ 2 * sys.N ^ 2 := by
      simp_rw [hA]; rw [userRisNlosMeas_def,
        integral_eval_pi_row k (fun hk ↦ ‖c₀ + ∑ n, b n * hk n‖ ^ 4) (by fun_prop),
        integral_norm_pow_four_const_add_sum_mul_complexGaussianPi]
      simp [show ‖c₀‖ ^ 4 = (‖c₀‖ ^ 2) ^ 2 from by ring, hc0, hb_norm]; ring
    have h2 : (∫ h, ‖risFactorA sys θ t h k‖ ^ 2 * risFactorS sys h k ∂userRisNlosMeas sys) =
        sys.ρ * sys.ε k * ‖risAngleProj sys k (noisyRisPhaseMatrix θ t)‖ ^ 2 *
          (sys.ε k * sys.N + sys.N + 2) + sys.ρ * sys.N * (sys.ε k * sys.N + sys.N + 1) := by
      simp_rw [hA, risFactorS]; rw [userRisNlosMeas_def,
        integral_eval_pi_row k (fun hk ↦ ‖c₀ + ∑ n, b n * hk n‖ ^ 2 *
          ∑ m, ‖u m + hk m‖ ^ 2) (by fun_prop),
        integral_norm_sq_const_add_sum_mul_sum_norm_sq_pi, hbu,
        show (c₀ * star c₀).re = ‖c₀‖ ^ 2 from by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]]
      simp [hc0, hb_norm, hu_norm]; ring
    have h3 : (∫ h, risFactorS sys h k ^ 2 ∂userRisNlosMeas sys) = sys.ε k ^ 2 * sys.N ^ 2 +
        2 * sys.ε k * sys.N * (sys.N + 1) + sys.N * (sys.N + 1) := by
      simp_rw [show ∀ h, risFactorS sys h k ^ 2 = (∑ n, ‖u n + (Real.sqrt 1 : ℂ) * h k n‖ ^ 2) ^ 2
        from fun _ ↦ by simp [risFactorS, u]]
      rw [userRisNlosMeas_def, integral_eval_pi_row k (fun hk ↦
          (∑ n, ‖u n + (Real.sqrt 1 : ℂ) * hk n‖ ^ 2) ^ 2) (by fun_prop),
        integral_sum_norm_sq_sq_add_smul_pi u zero_le_one]; simp [hu_norm]; ring
    rw [integral_add3 ((int_pow4 hA4).const_mul c₁)
        (by simpa [mul_assoc] using (int_mul (memLp_norm_sq_two_of_four hA4) hS2).const_mul c₂)
        ((integrable_sq_nonneg hS2 fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).const_mul c₃),
      integral_const_mul, show (∫ h, c₂ * ‖risFactorA sys θ t h k‖ ^ 2 * risFactorS sys h k
        ∂userRisNlosMeas sys) = c₂ * ∫ h, ‖risFactorA sys θ t h k‖ ^ 2 * risFactorS sys h k
        ∂userRisNlosMeas sys by simp_rw [mul_assoc, integral_const_mul],
      integral_const_mul, h1, h2, h3]
  simp_rw [hθ_in]
  let P4 := c₁ * sys.ρ ^ 2 * sys.ε k ^ 2
  let P2 := c₁ * 4 * sys.ρ ^ 2 * sys.ε k * sys.N +
    c₂ * sys.ρ * sys.ε k * (sys.ε k * sys.N + sys.N + 2)
  let P0 := c₁ * 2 * sys.ρ ^ 2 * sys.N ^ 2 + c₂ * sys.ρ * sys.N * (sys.ε k * sys.N + sys.N + 1) +
    c₃ * (sys.ε k ^ 2 * sys.N ^ 2 + 2 * sys.ε k * sys.N * (sys.N + 1) + sys.N * (sys.N + 1))
  rw [show (fun θ_hat : Fin sys.N → ℝ ↦ _) = fun θ_hat ↦
      P4 * ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 4 +
        P2 * ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2 + P0 from funext fun _ ↦ by
      dsimp only [P4, P2, P0]; ring,
    integral_add3 ((integrable_risAngleProj_pow sys θ k 4).const_mul P4)
      ((integrable_risAngleProj_pow sys θ k 2).const_mul P2) (integrable_const P0),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    ← phaseNoiseFourthMoment_def, θNoiseMeas_def, integral_risAngleProj_norm_sq sys hvalid θ k]
  dsimp only [P4, P2, P0]; ring

/-- Exact single-user fourth moment of cascaded RIS entry `E[|v_{k_m}|^4]`. -/
theorem integral_norm_pow_four_risChannelElem (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ‖risChannelElem sys θ ω₀ k m‖ ^ 4 ∂baseMeasure sys) =
      channelScale sys k ^ 2 * (sys.ρ ^ 2 * sys.ε k ^ 2 * phaseNoiseFourthMoment sys k θ +
        4 * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
          ((sys.N : ℝ) * (sys.ρ + sys.ε k + 1) + 2) +
        2 * (sys.N : ℝ) ^ 2 * (sys.ρ + sys.ε k + 1) ^ 2 +
        2 * (sys.N : ℝ) * (2 * sys.ρ + 2 * sys.ε k + 1)) := by
  have hint_ris := int_pow4 (memLp_risElemOnRis sys θ k m)
  simp_rw [risChannelElem_eq_risElemOnRis]
  rw [integral_baseMeasure_ris sys (fun q ↦ ‖risElemOnRis sys θ k m q‖ ^ 4) hint_ris.1,
    integral_risMeas_θhH sys _ hint_ris fun t ↦ int_pow4 (memLp_risElemOnRis_23 sys θ t k m)]
  simp_rw [integral_risBs_norm_pow_four sys hvalid,
    show ∀ t h, channelScale sys k ^ 2 * (‖risFactorA sys θ t h k‖ ^ 4 +
      4 * ‖risFactorA sys θ t h k‖ ^ 2 * risFactorS sys h k + 2 * risFactorS sys h k ^ 2) =
      channelScale sys k ^ 2 * (1 * ‖risFactorA sys θ t h k‖ ^ 4 +
      4 * ‖risFactorA sys θ t h k‖ ^ 2 * risFactorS sys h k + 2 * risFactorS sys h k ^ 2)
      from fun _ _ ↦ by ring,
    integral_const_mul, integral_θh_quad_A_S sys hvalid θ k 1 4 2]; ring

/-- Exact single-user fourth moment `E[|g_{k_m}|^4]`. -/
theorem integral_norm_pow_four_combinedChannelVec (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ‖combinedChannelVec sys θ ω₀ k m‖ ^ 4 ∂baseMeasure sys) =
      channelScale sys k ^ 2 * (sys.ρ ^ 2 * sys.ε k ^ 2 * phaseNoiseFourthMoment sys k θ +
        4 * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ *
          ((sys.N : ℝ) * (sys.ρ + sys.ε k + 1) + 2) +
        2 * (sys.N : ℝ) ^ 2 * (sys.ρ + sys.ε k + 1) ^ 2 +
        2 * (sys.N : ℝ) * (2 * sys.ρ + 2 * sys.ε k + 1)) +
        4 * sys.ξ k * channelScale sys k *
          (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ + sys.ρ * sys.N + sys.ε k * sys.N + sys.N) +
        2 * sys.ξ k ^ 2 := by
  rw [integral_norm_pow_four_combinedChannelVec_decomp sys hvalid θ k m,
    integral_norm_pow_four_risChannelElem sys hvalid θ k m,
    integral_norm_sq_risChannelElem sys hvalid θ k m,
    integral_re_risChannelElem_mul_star_direct_sq sys hvalid θ k m]; ring

private lemma integral_risBs_sum_norm_sq_sq (sys : SystemParams) (hvalid : sys.Valid)
    (θ θ_hat : Fin sys.N → ℝ) (h : Fin sys.K → Fin sys.N → ℂ) (k : Fin sys.K) :
    (∫ H, (∑ m : Fin sys.M, ‖risElemOnRis sys θ k m (θ_hat, H, h)‖ ^ 2) ^ 2 ∂risBsNlosMeas sys) =
      channelScale sys k ^ 2 * ((sys.M : ℝ) ^ 2 * ‖risFactorA sys θ θ_hat h k‖ ^ 4 +
        2 * sys.M * (sys.M + 1) * ‖risFactorA sys θ θ_hat h k‖ ^ 2 * risFactorS sys h k +
        sys.M * (sys.M + 1) * risFactorS sys h k ^ 2) := by
  have hmem_H : ∀ m : Fin sys.M, MemLp (fun H : Fin sys.M → Fin sys.N → ℂ ↦
      risElemOnRis sys θ k m (θ_hat, H, h)) 4 (risBsNlosMeas sys) := fun m ↦ by
    simp_rw [risElemOnRis_eq_factor sys hvalid θ (θ_hat, _, h) k m]
    exact ((memLp_const _).add (memLp_finset_sum_aux Finset.univ _ fun n _ ↦
      (risBsNlosMeas_def sys ▸ memLp_pi_pi_entry m n 4 (by simp)).const_mul _)).const_mul _
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  simp_rw [show ∀ H, (∑ m : Fin sys.M, ‖risElemOnRis sys θ k m (θ_hat, H, h)‖ ^ 2) ^ 2 =
    ∑ m₁, ∑ m₂, ‖risElemOnRis sys θ k m₁ (θ_hat, H, h)‖ ^ 2 *
      ‖risElemOnRis sys θ k m₂ (θ_hat, H, h)‖ ^ 2 from fun _ ↦ by rw [sq, sum_mul_sum_eq]]
  rw [integral_sum2 _ fun m₁ m₂ ↦
    int_mul (memLp_norm_sq_two_of_four (hmem_H m₁)) (memLp_norm_sq_two_of_four (hmem_H m₂))]
  have ha := channelScale_nonneg sys hvalid k
  have hpair : ∀ m₁ m₂ : Fin sys.M, (∫ H, ‖risElemOnRis sys θ k m₁ (θ_hat, H, h)‖ ^ 2 *
      ‖risElemOnRis sys θ k m₂ (θ_hat, H, h)‖ ^ 2 ∂risBsNlosMeas sys) =
      (channelScale sys k * (‖risFactorA sys θ θ_hat h k‖ ^ 2 + risFactorS sys h k)) ^ 2 +
      if m₁ = m₂ then channelScale sys k ^ 2 * (2 * ‖risFactorA sys θ θ_hat h k‖ ^ 2 *
        risFactorS sys h k + risFactorS sys h k ^ 2) else 0 := by
    intro m₁ m₂; by_cases hm : m₁ = m₂
    · subst hm; simp_rw [show ∀ H, ‖risElemOnRis sys θ k m₁ (θ_hat, H, h)‖ ^ 2 *
        ‖risElemOnRis sys θ k m₁ (θ_hat, H, h)‖ ^ 2 = ‖risElemOnRis sys θ k m₁ (θ_hat, H, h)‖ ^ 4
        from fun _ ↦ by ring, integral_risBs_norm_pow_four sys hvalid]; simp; ring
    · let row : Fin sys.M → (Fin sys.N → ℂ) → ℝ := fun m Hm ↦ channelScale sys k *
        ‖bsSteeringVec sys m * risFactorA sys θ θ_hat h k +
          ∑ n, risFactorU sys θ θ_hat h k n * Hm n‖ ^ 2
      have hdep : ∀ m H, ‖risElemOnRis sys θ k m (θ_hat, H, h)‖ ^ 2 = row m (H m) := fun m H ↦ by
        rw [risElemOnRis_eq_factor sys hvalid θ (θ_hat, H, h) k m, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha]
      have hrow : ∀ m, (∫ Hm, row m Hm ∂cgPi (Fin sys.N)) = channelScale sys k *
          (‖risFactorA sys θ θ_hat h k‖ ^ 2 + risFactorS sys h k) := fun m ↦ by
        rw [show row m = fun Hm ↦ channelScale sys k * ‖_ + ∑ n, _ * Hm n‖ ^ 2 from rfl,
          integral_const_mul,
          integral_norm_sq_add_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one)]
        simp only [norm_mul, norm_bsSteeringVec, one_mul, risFactorU,
          Complex.norm_exp_ofReal_mul_I, risFactorS]
      simp_rw [hdep]; rw [risBsNlosMeas_def, integral_eval_pair_pi (fun _ ↦ cgPi (Fin sys.N)) hm
          (fun p ↦ row m₁ p.1 * row m₂ p.2) (by fun_prop),
        integral_prod_mul (f := row m₁) (g := row m₂), hrow m₁, hrow m₂,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm), add_zero, ← sq]
  simp_rw [hpair, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq]; ring

/-! ### 2. Repaired Closed-Form Signal Power `expSignal` (Compiled Eq. (12) ``) -/

/-- Repaired closed-form signal expectation `E^k_{\mathrm{signal}}(\Theta) = E\{\|g_k\|^4\}`
(`HWI.tex`, compiled eq. (12) ``). -/
theorem expSignal_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    expSignal sys θ k =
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
  have hint_c : Integrable (fun p : ChanSpace sys ↦
      (∑ m : Fin sys.M, ‖gChan sys θ k m p‖ ^ 2) ^ 2) (chanMeas sys) :=
    integrable_sq_nonneg (memLp_finset_sum_aux Finset.univ _ fun m _ ↦
      memLp_norm_sq_two_of_four (memLp_gChan sys θ k m))
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [expSignal_def, show (fun ω₀ : BaseSample sys ↦
        (∑ m : Fin sys.M, ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2) ^ 2) =
      fun ω₀ ↦ (∑ m : Fin sys.M, ‖risElemOnRis sys θ k m (ω₀.1, ω₀.2.1, ω₀.2.2.1) +
        (Real.sqrt (sys.ξ k) : ℂ) * ω₀.2.2.2.1 k m‖ ^ 2) ^ 2 from funext fun _ ↦ by
      simp_rw [combinedChannelVec_eq_gChan, gChan_def, add_comm],
    integral_baseMeasure_ris_dir sys (fun q d ↦ (∑ m : Fin sys.M,
      ‖risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * d k m‖ ^ 2) ^ 2)
      (hint_c.congr (ae_of_all _ fun _ ↦ by simp only [gChan_def, add_comm]))]
  simp_rw [show ∀ q : RisSpace sys, (∫ d : Fin sys.K → Fin sys.M → ℂ, (∑ m : Fin sys.M,
        ‖risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * d k m‖ ^ 2) ^ 2
        ∂directNlosMeas sys) = (∑ m : Fin sys.M, ‖risElemOnRis sys θ k m q‖ ^ 2) ^ 2 +
        2 * ((sys.M : ℝ) + 1) * sys.ξ k * (∑ m : Fin sys.M, ‖risElemOnRis sys θ k m q‖ ^ 2) +
        ((sys.M : ℝ) ^ 2 + sys.M) * sys.ξ k ^ 2 from fun q ↦ by
    rw [directNlosMeas_def, integral_eval_pi_row k (fun dk ↦ (∑ m, ‖risElemOnRis sys θ k m q +
        (Real.sqrt (sys.ξ k) : ℂ) * dk m‖ ^ 2) ^ 2) (by fun_prop),
      integral_sum_norm_sq_sq_add_smul_pi _ (hvalid.ξ_nonneg k), Fintype.card_fin]]
  have hi_S2 : Integrable (fun q : RisSpace sys ↦
      (∑ m : Fin sys.M, ‖risElemOnRis sys θ k m q‖ ^ 2) ^ 2) (risMeas sys) :=
    integrable_sq_nonneg (memLp_finset_sum_aux Finset.univ _ fun m _ ↦
      memLp_norm_sq_two_of_four (memLp_risElemOnRis sys θ k m))
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [integral_add3 hi_S2 ((integrable_finset_sum_aux Finset.univ _ fun m _ ↦
      integrable_norm_sq_of_four (memLp_risElemOnRis sys θ k m)).const_mul
      (2 * ((sys.M : ℝ) + 1) * sys.ξ k)) (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finset_sum_integrable (Finset.univ : Finset (Fin sys.M)) _
      fun m _ ↦ integrable_norm_sq_of_four (memLp_risElemOnRis sys θ k m)]
  have hm_sq : ∀ m : Fin sys.M, (∫ q : RisSpace sys, ‖risElemOnRis sys θ k m q‖ ^ 2
      ∂risMeas sys) = channelScale sys k * (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ +
        sys.ρ * sys.N + sys.ε k * sys.N + sys.N) := fun m ↦ by
    rw [← integral_baseMeasure_ris sys _ (integrable_norm_sq_of_four
      (memLp_risElemOnRis sys θ k m)).1]
    simp_rw [← risChannelElem_eq_risElemOnRis]
    exact integral_norm_sq_risChannelElem sys hvalid θ k m
  simp_rw [hm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [integral_risMeas_θhH sys _ hi_S2 fun θ_hat ↦ integrable_sq_nonneg
    (memLp_finset_sum_aux Finset.univ _ fun m _ ↦
      memLp_norm_sq_two_of_four (memLp_risElemOnRis_23 sys θ θ_hat k m))
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp_rw [integral_risBs_sum_norm_sq_sq sys hvalid, integral_const_mul,
    integral_θh_quad_A_S sys hvalid θ k ((sys.M : ℝ) ^ 2) (2 * sys.M * (sys.M + 1))
      (sys.M * (sys.M + 1))]; ring

/-- When `k_r = 0`, `expSignal_eq` collapses `phaseNoiseFourthMoment` to `c_k^2`. -/
theorem expSignal_eq_of_kr_zero (sys : SystemParams) (hvalid : sys.Valid) (hkr : sys.k_r = 0)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    expSignal sys θ k =
      (sys.M : ℝ) ^ 2 * channelScale sys k ^ 2 * sys.ρ ^ 2 * sys.ε k ^ 2 *
          phaseNoiseCoeff sys k θ ^ 2 +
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
  rw [expSignal_eq sys hvalid θ k, phaseNoiseFourthMoment_of_kr_zero sys hkr k θ]

end

end Papers.arxiv_2110_06439

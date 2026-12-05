module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Bagherinejad1, S. Mohammad
   Razavizadeh, "Direction-Based Jamming Detection and Suppression in mmWave Massive MIMO
   Networks", arXiv:2104.01856 (v1), https://arxiv.org/abs/2104.01856, DOI:
   https://doi.org/10.1049/cmu2.12190. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2104_01856.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import PaperLib.Probability.Distributions.ExponentialThreshold
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Jamming Suppression, LMMSE Channel Estimation, and MRC SINR

Formalizes Section IV and Appendix B of Bagherinejad and Razavizadeh (`arXiv:2104.01856v1`) under
standard Lean axioms:

- **Exact Jammer Subspace Cancellation** (`\label{JAMMING_SUP}`, Eq. (27), Eq. (46)): orthonormality
  of the sampled spatial steering vectors `steeringVector M (sampledAngle M i)` implies that
  excluding the jammer's active resolvable paths (`Disjoint ΩHat_k Ω_w`) renders the LMMSE
  channel estimate `estimatedChannel` strictly orthogonal to the jammer's VCR channel
  `vcrChannelSum`.
- **LMMSE RP Gain Estimator Moments & Orthogonality** (`\label{MMSE_Gains}`,
  Eqs. (20)–(22), (38)–(40)): exact mean-square gain `ξ_k`, estimation error variance
  `σ_z^2 / (σ_z^2 + τ * p_{t,k} * μ_k)`, LMMSE orthogonality `𝔼[conj(ĝ_{k,i}^n) e_{k,i}^n] = 0`,
  and exact variance `Var[conj(ĝ_{k,i}^n) g̃_{k,i}^n] = ξ_k`.
- **MRC SINR Moment Terms & Closed-Form SINR** (`\label{SINR_MRC}`,
  Eqs. (24)–(29), (36)–(47)): exact desired signal power, exact signal gain uncertainty
  `μ_k^2 * C_{k/w} * ξ_k` (together with `errata_app2_variance_discrepancy` quantifying the
  difference from the paper's `μ_k^2 * C_{k/w} * ξ_k^2` in Eq. (25) / Eq. (41)), multiuser
  interference, zero jammer interference, noise power, and closed-form effective SINR reductions.
- **Intended-Domain Joint Witness**: joint satisfiability of the paper's system and simulation
  parameters.

## Main declarations

- `Papers.arxiv_2104_01856.complexVariance`
- `Papers.arxiv_2104_01856.estimatedChannel_inner_vcrChannelSum_eq_zero`
- `Papers.arxiv_2104_01856.estimatedChannel_inner_userChannel_eq`
- `Papers.arxiv_2104_01856.estimatedChannel_inner_otherUserChannel_eq`
- `Papers.arxiv_2104_01856.lmmseGain_second_moment`
- `Papers.arxiv_2104_01856.lmmseGain_error_second_moment`
- `Papers.arxiv_2104_01856.lmmseGain_orthogonality`
- `Papers.arxiv_2104_01856.lmmseGain_inner_true_mean`
- `Papers.arxiv_2104_01856.lmmseGain_inner_true_variance`
- `Papers.arxiv_2104_01856.mrc_desired_signal_sq`
- `Papers.arxiv_2104_01856.mrc_signal_gain_variance`
- `Papers.arxiv_2104_01856.errata_app2_variance_discrepancy`
- `Papers.arxiv_2104_01856.mrc_multiuser_interference`
- `Papers.arxiv_2104_01856.mrc_jammer_interference`
- `Papers.arxiv_2104_01856.mrc_noise_power`
- `Papers.arxiv_2104_01856.mrc_effectiveSINRExact_eq`
- `Papers.arxiv_2104_01856.mrc_effectiveSINRPaper_eq`
- `Papers.arxiv_2104_01856.exists_intended_domain_system_witness`

## Source correspondence

- `main.tex` (`arXiv:2104.01856v1`), Section IV and Appendix B (`\label{APP2}`, Eqs. (36)–(47)).

## Formalization Notes

- Appendix B Eq. (41) / Section IV Eq. (25): the paper evaluates
  `var{(ĥ_k^n)^H h_k^n}` as `μ_k^2 * C_{k/w} * ξ_k^2` by dropping the cross-term
  `-μ_k * ∑_{i ∈ Ω̂_k} conj(ĝ_{k,i}^n) * e_{k,i}^n` from Eq. (40), whereas the exact variance is
  `μ_k^2 * C_{k/w} * ξ_k`. Both the exact formula (`mrc_signal_gain_variance`,
  `mrc_effectiveSINRExact_eq`), the paper's formula (`mrc_effectiveSINRPaper_eq`), and their
  strict positive discrepancy (`errata_app2_variance_discrepancy`) are formalized below.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix ComplexOrder ENNReal

namespace Papers.arxiv_2104_01856

/-! ### Complex Scalar Variance Helper -/

/-- Scalar variance `Var[Re Z; P] + Var[Im Z; P]` of a complex-valued random variable, matching
`𝔼[‖Z - 𝔼[Z]‖²]` for `L²` random variables. -/
@[expose] noncomputable def complexVariance {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ)
    (P : Measure Ω) : ℝ :=
  ProbabilityTheory.variance (fun ω ↦ (Z ω).re) P +
    ProbabilityTheory.variance (fun ω ↦ (Z ω).im) P

theorem complexVariance_def {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (P : Measure Ω) :
    complexVariance Z P =
      ProbabilityTheory.variance (fun ω ↦ (Z ω).re) P +
        ProbabilityTheory.variance (fun ω ↦ (Z ω).im) P :=
  rfl

@[simp]
theorem complexVariance_apply {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (P : Measure Ω) :
    complexVariance Z P =
      ProbabilityTheory.variance (fun ω ↦ (Z ω).re) P +
        ProbabilityTheory.variance (fun ω ↦ (Z ω).im) P :=
  rfl

/-- For an `L²` complex random variable on a probability space, `complexVariance` equals the
centered mean-square modulus `∫ ω, ‖Z ω - ∫ ω', Z ω' ∂P‖ ^ 2 ∂P`. -/
theorem complexVariance_eq_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} (hZ : MemLp Z 2 P) :
    complexVariance Z P = ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂P‖ ^ 2 ∂P := by
  have hre_mem : MemLp (fun ω ↦ (Z ω).re) 2 P := Complex.reCLM.comp_memLp' hZ
  have him_mem : MemLp (fun ω ↦ (Z ω).im) 2 P := Complex.imCLM.comp_memLp' hZ
  have hintZ : Integrable Z P := hZ.integrable one_le_two
  have hre_int : ∫ ω, (Z ω).re ∂P = (∫ ω, Z ω ∂P).re := by
    simpa [RCLike.re_eq_complex_re] using integral_re hintZ
  have him_int : ∫ ω, (Z ω).im ∂P = (∫ ω, Z ω ∂P).im := by
    simpa [RCLike.im_eq_complex_im] using integral_im hintZ
  rw [complexVariance_apply, variance_eq_integral hre_mem.aemeasurable,
    variance_eq_integral him_mem.aemeasurable, hre_int, him_int]
  have hre_sq : Integrable (fun ω ↦ ((Z ω).re - (∫ ω', Z ω' ∂P).re) ^ 2) P :=
    (hre_mem.sub (memLp_const _)).integrable_sq
  have him_sq : Integrable (fun ω ↦ ((Z ω).im - (∫ ω', Z ω' ∂P).im) ^ 2) P :=
    (him_mem.sub (memLp_const _)).integrable_sq
  rw [← integral_add hre_sq him_sq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

private theorem measurable_starRingEnd_complex : Measurable (starRingEnd ℂ) :=
  continuous_star.measurable

private theorem integrable_finset_sum_fun {Ω₀ ι E : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω₀ → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_fun {Ω₀ ι E : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω₀ → E}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem memLp_finset_sum_fun {Ω₀ ι E : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω₀ → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section IV-A: Steering Vector Orthonormality and Exact Jammer Subspace Cancellation -/

private theorem sin_sampledAngle {M : ℕ} (hM : 0 < M) (i : Fin M) :
    Real.sin (sampledAngle M i) = sampledSine M i := by
  rw [sampledAngle_def]
  refine Real.sin_arcsin ?_ ?_
  · rw [sampledSine_def]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
    field_simp [hMpos.ne']
    nlinarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
  · rw [sampledSine_def]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hi : (i.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.isLt
    field_simp [hMpos.ne']
    nlinarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]

private theorem inner_steeringVector_sampledAngle {M : ℕ} (hM : 0 < M) (i j : Fin M) :
    inner ℂ (steeringVector M (sampledAngle M i)) (steeringVector M (sampledAngle M j)) =
      if i = j then 1 else 0 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  have hterm : ∀ m : Fin M,
      steeringVector M (sampledAngle M j) m *
        starRingEnd ℂ (steeringVector M (sampledAngle M i) m) =
      ((1 / (M : ℝ) : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((i.val : ℂ) - (j.val : ℂ)) / (M : ℂ)))) ^ m.val := by
    intro m
    simp only [steeringVector_apply, sin_sampledAngle hM, map_mul, Complex.conj_ofReal,
      ← Complex.exp_nat_mul]
    have hscale :
        ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) =
          ((1 / (M : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [one_div_mul_one_div, Real.mul_self_sqrt hMpos.le]
    have hexp :
        -Complex.I * (m.val : ℂ) * (Real.pi : ℂ) * (sampledSine M j : ℂ) +
          starRingEnd ℂ (-Complex.I * (m.val : ℂ) * (Real.pi : ℂ) * (sampledSine M i : ℂ)) =
        (m.val : ℂ) * (2 * Real.pi * Complex.I *
          (((i.val : ℂ) - (j.val : ℂ)) / (M : ℂ))) := by
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
      simp only [sampledSine_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_one]
      field_simp [hMne]
      ring
    calc
      ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (m.val : ℂ) * (Real.pi : ℂ) * (sampledSine M j : ℂ)) *
          (((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
            starRingEnd ℂ
              (Complex.exp (-Complex.I * (m.val : ℂ) * (Real.pi : ℂ) * (sampledSine M i : ℂ)))) =
        (((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * (m.val : ℂ) * (Real.pi : ℂ) * (sampledSine M j : ℂ)) *
            Complex.exp (starRingEnd ℂ
              (-Complex.I * (m.val : ℂ) * (Real.pi : ℂ) * (sampledSine M i : ℂ)))) := by
        rw [Complex.exp_conj]
        ring
      _ = ((1 / (M : ℝ) : ℝ) : ℂ) *
          Complex.exp ((m.val : ℂ) * (2 * Real.pi * Complex.I *
            (((i.val : ℂ) - (j.val : ℂ)) / (M : ℂ)))) := by
        rw [hscale, ← Complex.exp_add, hexp]
  have hsum :
      (∑ m : Fin M,
        steeringVector M (sampledAngle M j) m *
          starRingEnd ℂ (steeringVector M (sampledAngle M i) m)) =
      ((1 / (M : ℝ) : ℝ) : ℂ) *
        ∑ m ∈ Finset.range M,
          (Complex.exp (2 * Real.pi * Complex.I *
            (((i.val : ℂ) - (j.val : ℂ)) / (M : ℂ)))) ^ m := by
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  rw [hsum]
  split_ifs with hij
  · subst hij
    simp only [sub_self, zero_div, mul_zero, Complex.exp_zero, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    exact one_div_mul_cancel hMne
  · set z : ℂ :=
      Complex.exp (2 * Real.pi * Complex.I * (((i.val : ℂ) - (j.val : ℂ)) / (M : ℂ)))
    have hzM : z ^ M = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (((i.val : ℂ) - (j.val : ℂ)) / (M : ℂ))) =
          2 * Real.pi * Complex.I * ((0 : ℂ) + (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ)) := by
        push_cast
        field_simp [hMne]
        ring
      rw [harg, Complex.exp_two_pi_mul_I_mul_add_intCast]
      simp
    have hzne : z ≠ 1 := by
      intro hz1
      have hz0 : z = Complex.exp 0 := by simpa using hz1
      obtain ⟨k, hk⟩ := Complex.exists_div_two_pi_I_smul_eq_add_zsmul hz0 (1 : ℂ)
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' : ((i.val : ℂ) - (j.val : ℂ)) / (M : ℂ) = (k : ℂ) := by
        have h1 : (2 * Real.pi * Complex.I * (((i.val : ℂ) - (j.val : ℂ)) / (M : ℂ))) /
            (2 * Real.pi * Complex.I) =
            0 / (2 * Real.pi * Complex.I) + (k : ℂ) := by
          simpa [smul_eq_mul] using hk
        rw [mul_div_cancel_left₀ _ h2pi, zero_div, zero_add] at h1
        exact h1
      have hkre : ((i.val : ℝ) - (j.val : ℝ)) / (M : ℝ) = (k : ℝ) := by
        have := congrArg Complex.re hk'
        have hre_lhs : (((i.val : ℂ) - (j.val : ℂ)) / (M : ℂ)).re =
            ((i.val : ℝ) - (j.val : ℝ)) / (M : ℝ) := by
          simp
        rw [hre_lhs] at this
        simpa using this
      have hdiff : (i.val : ℝ) - (j.val : ℝ) = (k : ℝ) * (M : ℝ) := by
        rwa [div_eq_iff hMpos.ne'] at hkre
      have hi_lt : (i.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr i.isLt
      have hj_lt : (j.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr j.isLt
      have hk_ne : k ≠ 0 := by
        intro hk0
        subst hk0
        simp only [Int.cast_zero, zero_mul, sub_eq_zero, Nat.cast_inj] at hdiff
        exact hij (Fin.ext hdiff)
      rcases lt_or_gt_of_ne hk_ne with hneg | hpos
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith [show (0 : ℝ) ≤ (i.val : ℝ) by positivity]
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
        nlinarith [show (0 : ℝ) ≤ (j.val : ℝ) by positivity]
    rw [geom_sum_eq hzne, hzM, sub_self, zero_div, mul_zero]

private theorem inner_sum_steeringVector_eq {M : ℕ} (hM : 0 < M)
    (Ω₁ Ω₂ : Finset (Fin M)) (a b : Fin M → ℂ) :
    inner ℂ (∑ i ∈ Ω₁, a i • steeringVector M (sampledAngle M i))
        (∑ j ∈ Ω₂, b j • steeringVector M (sampledAngle M j)) =
      ∑ i ∈ Ω₁ ∩ Ω₂, starRingEnd ℂ (a i) * b i := by
  classical
  rw [sum_inner]
  have hterm : ∀ i ∈ Ω₁,
      inner ℂ (a i • steeringVector M (sampledAngle M i))
        (∑ j ∈ Ω₂, b j • steeringVector M (sampledAngle M j)) =
      if i ∈ Ω₂ then starRingEnd ℂ (a i) * b i else 0 := by
    intro i _
    rw [inner_sum]
    simp only [inner_smul_left, inner_smul_right, inner_steeringVector_sampledAngle hM,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

/-- **Exact Jammer Subspace Cancellation** (`\label{JAMMING_SUP}`, Eq. (27), Eq. (46)):
whenever the filtered user RP set `ΩHat_k` is disjoint from the jammer's active RP set `Ω_w`,
the estimated channel vector is strictly orthogonal to the jammer's channel vector. -/
theorem estimatedChannel_inner_vcrChannelSum_eq_zero {M : ℕ} (hM : 0 < M)
    (μ_k β_w : ℝ) (C_w : ℕ) {ΩHat_k Ω_w : Finset (Fin M)} (hdisj : Disjoint ΩHat_k Ω_w)
    (gHat g_w : Fin M → ℂ) :
    inner ℂ (estimatedChannel μ_k ΩHat_k gHat) (vcrChannelSum M β_w C_w Ω_w g_w) = 0 := by
  rw [estimatedChannel_def, vcrChannelSum_def, inner_smul_left, inner_smul_right,
    inner_sum_steeringVector_eq hM, Finset.disjoint_iff_inter_eq_empty.mp hdisj]
  simp

/-- Corollary of `estimatedChannel_inner_vcrChannelSum_eq_zero` for `ΩHat_k = filteredActiveRPSet
ΩHat_kw Q_g` when all jammer paths `Ω_w` are contained in `Q_g`. -/
theorem estimatedChannel_filtered_inner_vcrChannelSum_eq_zero {M : ℕ} (hM : 0 < M)
    (μ_k β_w : ℝ) (C_w : ℕ) (ΩHat_kw Q_g Ω_w : Finset (Fin M)) (hsub : Ω_w ⊆ Q_g)
    (gHat g_w : Fin M → ℂ) :
    inner ℂ (estimatedChannel μ_k (filteredActiveRPSet ΩHat_kw Q_g) gHat)
      (vcrChannelSum M β_w C_w Ω_w g_w) = 0 := by
  refine estimatedChannel_inner_vcrChannelSum_eq_zero hM μ_k β_w C_w ?_ gHat g_w
  rw [Finset.disjoint_left]
  intro i hi hw
  exact (mem_filteredActiveRPSet_iff.mp hi).2 (hsub hw)

/-- Inner product between the estimated channel `ĥ_k^n` and the true channel `h_k^n` of user `k`
when `ΩHat_k ⊆ Ω_k` and `μ_k = M * β_k / C_k` (`\label{APP2}`, Eq. (38)). -/
theorem estimatedChannel_inner_userChannel_eq {M : ℕ} (hM : 0 < M)
    {μ_k β_k : ℝ} {C_k : ℕ} (hβ_k : 0 ≤ β_k) (hμ_k : μ_k = (M : ℝ) * β_k / (C_k : ℝ))
    {ΩHat_k Ω_k : Finset (Fin M)} (hsub : ΩHat_k ⊆ Ω_k) (gHat g_k : Fin M → ℂ) :
    inner ℂ (estimatedChannel μ_k ΩHat_k gHat) (vcrChannelSum M β_k C_k Ω_k g_k) =
      ((μ_k : ℝ) : ℂ) * ∑ i ∈ ΩHat_k, starRingEnd ℂ (gHat i) * g_k i := by
  have hμ_nonneg : 0 ≤ μ_k := by
    rw [hμ_k]
    positivity
  rw [estimatedChannel_def, vcrChannelSum_def, inner_smul_left, inner_smul_right,
    inner_sum_steeringVector_eq hM, Finset.inter_eq_left.mpr hsub, ← hμ_k]
  simp only [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hμ_nonneg]

/-- Inner product between user `k`'s estimated channel `ĥ_k^n` and another user `l`'s channel
`h_l^n` (`\label{APP2}`, Eq. (44)). -/
theorem estimatedChannel_inner_otherUserChannel_eq {M : ℕ} (hM : 0 < M)
    {μ_k μ_l β_l : ℝ} {C_l : ℕ} (hμ_k : 0 ≤ μ_k) (hβ_l : 0 ≤ β_l)
    (hμ_l : μ_l = (M : ℝ) * β_l / (C_l : ℝ))
    (ΩHat_k Ω_l : Finset (Fin M)) (gHat g_l : Fin M → ℂ) :
    inner ℂ (estimatedChannel μ_k ΩHat_k gHat) (vcrChannelSum M β_l C_l Ω_l g_l) =
      ((Real.sqrt (μ_k * μ_l) : ℝ) : ℂ) *
        ∑ i ∈ ΩHat_k ∩ Ω_l, starRingEnd ℂ (gHat i) * g_l i := by
  have hμl_nonneg : 0 ≤ μ_l := by
    rw [hμ_l]
    positivity
  rw [estimatedChannel_def, vcrChannelSum_def, inner_smul_left, inner_smul_right,
    inner_sum_steeringVector_eq hM, ← hμ_l]
  simp only [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.sqrt_mul hμ_k]

/-! ### Section IV-A & Appendix B: LMMSE RP Gain Estimator Moments -/

/-- The LMMSE mean-square RP gain `ξ_k` is strictly positive for positive `τ, p_{t,k}, μ_k`,
and `σ_z^2`. -/
theorem lmmseGainMeanSquare_pos {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq) :
    0 < lmmseGainMeanSquare τ p_tk μ_k σ_zSq := by
  rw [lmmseGainMeanSquare_def]
  have hτ' : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  positivity

/-- The LMMSE mean-square RP gain `ξ_k` is strictly less than `1` under positive noise variance. -/
theorem lmmseGainMeanSquare_lt_one {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq) :
    lmmseGainMeanSquare τ p_tk μ_k σ_zSq < 1 := by
  rw [lmmseGainMeanSquare_def]
  have hτ' : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hnum : 0 < (τ : ℝ) * p_tk * μ_k := by positivity
  rw [div_lt_one (by linarith)]
  linarith

/-- Complement identity `1 - ξ_k = σ_z^2 / (σ_z^2 + τ * p_{t,k} * μ_k)`. -/
theorem one_sub_lmmseGainMeanSquare {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq) :
    1 - lmmseGainMeanSquare τ p_tk μ_k σ_zSq =
      σ_zSq / (σ_zSq + (τ : ℝ) * p_tk * μ_k) := by
  rw [lmmseGainMeanSquare_def]
  have hτ' : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hden : σ_zSq + (τ : ℝ) * p_tk * μ_k ≠ 0 := by positivity
  field_simp [hden]
  ring

private theorem lmmseCov_posSemidef {σ_zSq : ℝ} (hσ : 0 < σ_zSq) :
    (Matrix.diagonal (![(1 : ℂ), (σ_zSq : ℂ)])).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i
  · simp
  · simpa [Complex.zero_le_real] using hσ.le

private theorem lmmse_coord_memLp {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {σ_zSq : ℝ} {g : Ω₀ → Fin 2 → ℂ}
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P) (idx : Fin 2) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ g ω idx) p P :=
  hg.memLp_comp (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ idx p hp)

private theorem lmmsePair_moments {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {σ_zSq : ℝ} (hσ : 0 < σ_zSq) {g : Ω₀ → Fin 2 → ℂ}
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P) :
    IndepFun (fun ω ↦ g ω 0) (fun ω ↦ g ω 1) P ∧
      (∫ ω, g ω 0 ∂P = 0) ∧ (∫ ω, g ω 1 ∂P = 0) ∧
      (∫ ω, ‖g ω 0‖ ^ 2 ∂P = 1) ∧ (∫ ω, ‖g ω 1‖ ^ 2 ∂P = σ_zSq) ∧
      (ProbabilityTheory.variance (fun ω ↦ ‖g ω 0‖ ^ 2) P = 1) ∧
      (MemLp (fun ω ↦ ‖g ω 0‖ ^ 2) 2 P) ∧
      (MemLp (fun ω ↦ ‖g ω 1‖ ^ 2) 2 P) := by
  have _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, (σ_zSq : ℂ)]
  have hC : C.PosSemidef := lmmseCov_posSemidef hσ
  have hind : IndepFun (fun ω ↦ g ω 0) (fun ω ↦ g ω 1) P :=
    indepFun_eval_properComplexGaussian_of_diagonal hg hC (by simp)
  have hmean : ∀ idx : Fin 2, ∫ ω, g ω idx ∂P = 0 := by
    intro idx
    rw [← integral_map hg.aemeasurable (measurable_pi_apply idx).aestronglyMeasurable,
      hg.map_eq]
    have hid := TauCeti.Probability.integral_id_properComplexGaussianMeasure (0 : Fin 2 → ℂ) C
    have hint_coord : ∀ i : Fin 2, Integrable (fun z : Fin 2 → ℂ ↦ z i)
        (TauCeti.Probability.properComplexGaussianMeasure 0 C) := fun i ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 C i 2 (by simp)).integrable
        one_le_two
    have heval := eval_integral (μ := TauCeti.Probability.properComplexGaussianMeasure 0 C)
      (f := id) hint_coord idx
    simpa [hid] using heval.symm
  have hlaw0 : HasLaw (fun ω ↦ ‖g ω 0‖ ^ 2) (expMeasure 1) P := by
    simpa using hasLaw_normSq_properComplexGaussian hg hC 0 (by simp)
  have hlaw1 : HasLaw (fun ω ↦ ‖g ω 1‖ ^ 2) (expMeasure σ_zSq⁻¹) P := by
    simpa using hasLaw_normSq_properComplexGaussian hg hC 1 (by simpa using hσ)
  have hint0 : ∫ ω, ‖g ω 0‖ ^ 2 ∂P = 1 := by
    rw [hlaw0.integral_eq, TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one]
  have hint1 : ∫ ω, ‖g ω 1‖ ^ 2 ∂P = σ_zSq := by
    rw [hlaw1.integral_eq, TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr hσ), inv_inv]
  have hvar0 : ProbabilityTheory.variance (fun ω ↦ ‖g ω 0‖ ^ 2) P = 1 := by
    rw [hlaw0.variance_eq, TauCeti.Probability.variance_id_expMeasure zero_lt_one]
    norm_num
  have hmem0 : MemLp (fun ω ↦ ‖g ω 0‖ ^ 2) 2 P :=
    hlaw0.memLp (TauCeti.Probability.memLp_id_expMeasure zero_lt_one)
  have hmem1 : MemLp (fun ω ↦ ‖g ω 1‖ ^ 2) 2 P :=
    hlaw1.memLp (TauCeti.Probability.memLp_id_expMeasure (inv_pos.mpr hσ))
  exact ⟨hind, hmean 0, hmean 1, hint0, hint1, hvar0, hmem0, hmem1⟩

private theorem integral_weighted_sum_norm_sq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {σ_zSq : ℝ} (hσ : 0 < σ_zSq) {g : Ω₀ → Fin 2 → ℂ}
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P) (a b : ℝ) :
    ∫ ω, ‖(a : ℂ) * g ω 0 + (b : ℂ) * g ω 1‖ ^ 2 ∂P = a ^ 2 + b ^ 2 * σ_zSq := by
  have _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  obtain ⟨hind, hm0, _, hint0, hint1, _, hmem0, hmem1⟩ := lmmsePair_moments hσ hg
  have h_expand : ∀ ω : Ω₀,
      ‖(a : ℂ) * g ω 0 + (b : ℂ) * g ω 1‖ ^ 2 =
        (a ^ 2 * ‖g ω 0‖ ^ 2 + b ^ 2 * ‖g ω 1‖ ^ 2) +
          2 * a * b * (g ω 0 * starRingEnd ℂ (g ω 1)).re := by
    intro ω
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    simp only [Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, map_mul, Complex.conj_ofReal]
    have hre : (((a : ℂ) * g ω 0) * ((b : ℂ) * starRingEnd ℂ (g ω 1))).re =
        a * b * (g ω 0 * starRingEnd ℂ (g ω 1)).re := by
      have h1 : ((a : ℂ) * g ω 0) * ((b : ℂ) * starRingEnd ℂ (g ω 1)) =
          ((a * b : ℝ) : ℂ) * (g ω 0 * starRingEnd ℂ (g ω 1)) := by push_cast; ring
      rw [h1, Complex.mul_re]
      simp
    rw [hre]
    ring
  have hint_cross_c : ∫ ω, g ω 0 * starRingEnd ℂ (g ω 1) ∂P = 0 := by
    have hind' : IndepFun (fun ω ↦ g ω 0) (fun ω ↦ starRingEnd ℂ (g ω 1)) P :=
      hind.comp measurable_id measurable_starRingEnd_complex
    rw [hind'.integral_fun_mul_eq_mul_integral (hg.aemeasurable.eval 0).aestronglyMeasurable
      (measurable_starRingEnd_complex.comp_aemeasurable
        (hg.aemeasurable.eval 1)).aestronglyMeasurable, hm0, zero_mul]
  have hint_int : Integrable (fun ω ↦ g ω 0 * starRingEnd ℂ (g ω 1)) P :=
    (lmmse_coord_memLp hg 0 2 (by simp)).integrable_mul
      (lmmse_coord_memLp hg 1 2 (by simp)).star
  have hint_cross : ∫ ω, (g ω 0 * starRingEnd ℂ (g ω 1)).re ∂P = 0 := by
    have hre := integral_re hint_int
    rw [RCLike.re_eq_complex_re, hint_cross_c, Complex.zero_re] at hre
    exact hre
  have hint_sq0 : Integrable (fun ω ↦ a ^ 2 * ‖g ω 0‖ ^ 2) P :=
    (hmem0.integrable one_le_two).const_mul (a ^ 2)
  have hint_sq1 : Integrable (fun ω ↦ b ^ 2 * ‖g ω 1‖ ^ 2) P :=
    (hmem1.integrable one_le_two).const_mul (b ^ 2)
  have hint_cr : Integrable (fun ω ↦ 2 * a * b * (g ω 0 * starRingEnd ℂ (g ω 1)).re) P :=
    (Complex.reCLM.integrable_comp hint_int).const_mul (2 * a * b)
  rw [show (fun ω ↦ ‖(a : ℂ) * g ω 0 + (b : ℂ) * g ω 1‖ ^ 2) = _ from funext h_expand]
  rw [integral_add _ hint_cr, integral_add hint_sq0 hint_sq1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hint0, hint1, hint_cross]
  · ring
  · exact hint_sq0.add hint_sq1

private lemma lmmse_weight_sq_identity {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq) :
    (lmmseGainWeight τ p_tk μ_k σ_zSq * Real.sqrt ((τ : ℝ) * p_tk * μ_k)) ^ 2 +
      lmmseGainWeight τ p_tk μ_k σ_zSq ^ 2 * σ_zSq =
      lmmseGainMeanSquare τ p_tk μ_k σ_zSq := by
  have hτ' : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hsnr_nonneg : 0 ≤ (τ : ℝ) * p_tk * μ_k := by positivity
  have hden : σ_zSq + (τ : ℝ) * p_tk * μ_k ≠ 0 := by positivity
  rw [lmmseGainWeight_def, lmmseGainMeanSquare_def]
  set α : ℝ := Real.sqrt ((τ : ℝ) * p_tk * μ_k)
  have hα_sq : α ^ 2 = (τ : ℝ) * p_tk * μ_k := Real.sq_sqrt hsnr_nonneg
  calc
    (α / (σ_zSq + (τ : ℝ) * p_tk * μ_k) * α) ^ 2 +
        (α / (σ_zSq + (τ : ℝ) * p_tk * μ_k)) ^ 2 * σ_zSq =
      α ^ 2 * (α ^ 2 + σ_zSq) / (σ_zSq + (τ : ℝ) * p_tk * μ_k) ^ 2 := by
      field_simp [hden]
    _ = ((τ : ℝ) * p_tk * μ_k) * ((τ : ℝ) * p_tk * μ_k + σ_zSq) /
        (σ_zSq + (τ : ℝ) * p_tk * μ_k) ^ 2 := by
      rw [hα_sq]
    _ = ((τ : ℝ) * p_tk * μ_k) / (σ_zSq + (τ : ℝ) * p_tk * μ_k) := by
      rw [sq, add_comm ((τ : ℝ) * p_tk * μ_k) σ_zSq, mul_div_mul_right _ _ hden]

private lemma lmmse_weight_err_identity {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq) :
    (lmmseGainWeight τ p_tk μ_k σ_zSq * Real.sqrt ((τ : ℝ) * p_tk * μ_k) - 1) ^ 2 +
      lmmseGainWeight τ p_tk μ_k σ_zSq ^ 2 * σ_zSq =
      σ_zSq / (σ_zSq + (τ : ℝ) * p_tk * μ_k) := by
  have hτ' : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hsnr_nonneg : 0 ≤ (τ : ℝ) * p_tk * μ_k := by positivity
  have hden : σ_zSq + (τ : ℝ) * p_tk * μ_k ≠ 0 := by positivity
  rw [lmmseGainWeight_def]
  set α : ℝ := Real.sqrt ((τ : ℝ) * p_tk * μ_k)
  have hα_sq : α ^ 2 = (τ : ℝ) * p_tk * μ_k := Real.sq_sqrt hsnr_nonneg
  have h1 : (α / (σ_zSq + (τ : ℝ) * p_tk * μ_k) * α - 1) ^ 2 +
      (α / (σ_zSq + (τ : ℝ) * p_tk * μ_k)) ^ 2 * σ_zSq =
      ((α ^ 2 - (σ_zSq + (τ : ℝ) * p_tk * μ_k)) ^ 2 + α ^ 2 * σ_zSq) /
        (σ_zSq + (τ : ℝ) * p_tk * μ_k) ^ 2 := by
    field_simp [hden]
  rw [h1, hα_sq]
  field_simp [hden]; ring

private lemma lmmse_weight_orth_identity {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq) :
    lmmseGainWeight τ p_tk μ_k σ_zSq * Real.sqrt ((τ : ℝ) * p_tk * μ_k) *
        (lmmseGainWeight τ p_tk μ_k σ_zSq * Real.sqrt ((τ : ℝ) * p_tk * μ_k) - 1) +
      lmmseGainWeight τ p_tk μ_k σ_zSq ^ 2 * σ_zSq = 0 := by
  have hτ' : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hsnr_nonneg : 0 ≤ (τ : ℝ) * p_tk * μ_k := by positivity
  have hden : σ_zSq + (τ : ℝ) * p_tk * μ_k ≠ 0 := by positivity
  rw [lmmseGainWeight_def]
  set α : ℝ := Real.sqrt ((τ : ℝ) * p_tk * μ_k)
  have hα_sq : α ^ 2 = (τ : ℝ) * p_tk * μ_k := Real.sq_sqrt hsnr_nonneg
  have hcalc : α / (σ_zSq + (τ : ℝ) * p_tk * μ_k) * α *
        (α / (σ_zSq + (τ : ℝ) * p_tk * μ_k) * α - 1) +
      (α / (σ_zSq + (τ : ℝ) * p_tk * μ_k)) ^ 2 * σ_zSq =
      α ^ 2 * (α ^ 2 - (σ_zSq + (τ : ℝ) * p_tk * μ_k) + σ_zSq) /
        (σ_zSq + (τ : ℝ) * p_tk * μ_k) ^ 2 := by
    field_simp [hden]
  rw [hcalc, hα_sq]
  ring

/-- Mean-square of the LMMSE RP gain estimate (`\label{MS_Gain}`, Eq. (22)):
`𝔼[‖ĝ_{k,i}^n‖²] = ξ_k`. -/
theorem lmmseGain_second_moment {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq)
    {g : Ω₀ → Fin 2 → ℂ}
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P) :
    ∫ ω, ‖((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
      (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * g ω 0 + g ω 1)‖ ^ 2 ∂P =
      lmmseGainMeanSquare τ p_tk μ_k σ_zSq := by
  let α : ℝ := Real.sqrt ((τ : ℝ) * p_tk * μ_k)
  let w : ℝ := lmmseGainWeight τ p_tk μ_k σ_zSq
  have hlin : ∀ ω : Ω₀,
      (w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1) = ((w * α : ℝ) : ℂ) * g ω 0 + (w : ℂ) * g ω 1 := by
    intro ω; push_cast; ring
  rw [show (fun ω ↦ ‖(w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1)‖ ^ 2) =
      (fun ω ↦ ‖((w * α : ℝ) : ℂ) * g ω 0 + (w : ℂ) * g ω 1‖ ^ 2) by
    ext ω; rw [hlin ω]]
  rw [integral_weighted_sum_norm_sq hσ hg (w * α) w]
  exact lmmse_weight_sq_identity hτ hp hμ hσ

/-- Mean-square LMMSE RP gain estimation error (`\label{MS_Gain}`, line 270):
`𝔼[‖ĝ_{k,i}^n - g̃_{k,i}^n‖²] = σ_z^2 / (σ_z^2 + τ * p_{t,k} * μ_k)`. -/
theorem lmmseGain_error_second_moment {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq)
    {g : Ω₀ → Fin 2 → ℂ}
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P) :
    ∫ ω, ‖((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
      (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * g ω 0 + g ω 1) - g ω 0‖ ^ 2 ∂P =
      σ_zSq / (σ_zSq + (τ : ℝ) * p_tk * μ_k) := by
  let α : ℝ := Real.sqrt ((τ : ℝ) * p_tk * μ_k)
  let w : ℝ := lmmseGainWeight τ p_tk μ_k σ_zSq
  have hlin : ∀ ω : Ω₀,
      (w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1) - g ω 0 =
        ((w * α - 1 : ℝ) : ℂ) * g ω 0 + (w : ℂ) * g ω 1 := by
    intro ω; push_cast; ring
  rw [show (fun ω ↦ ‖(w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1) - g ω 0‖ ^ 2) =
      (fun ω ↦ ‖((w * α - 1 : ℝ) : ℂ) * g ω 0 + (w : ℂ) * g ω 1‖ ^ 2) by
    ext ω; rw [hlin ω]]
  rw [integral_weighted_sum_norm_sq hσ hg (w * α - 1) w]
  exact lmmse_weight_err_identity hτ hp hμ hσ

/-- LMMSE orthogonality principle (`\label{APP2}`, Eq. (39)):
`𝔼[conj(ĝ_{k,i}^n) * (ĝ_{k,i}^n - g̃_{k,i}^n)] = 0`. -/
theorem lmmseGain_orthogonality {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq)
    {g : Ω₀ → Fin 2 → ℂ}
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P) :
    ∫ ω, starRingEnd ℂ (((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
      (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * g ω 0 + g ω 1)) *
      (((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
        (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * g ω 0 + g ω 1) - g ω 0) ∂P = 0 := by
  have _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  obtain ⟨hind, hm0, hm1, hint0, hint1, _, hmem0, hmem1⟩ := lmmsePair_moments hσ hg
  let α : ℝ := Real.sqrt ((τ : ℝ) * p_tk * μ_k)
  let w : ℝ := lmmseGainWeight τ p_tk μ_k σ_zSq
  have h0_mem : MemLp (fun ω ↦ g ω 0) 2 P := lmmse_coord_memLp hg 0 2 (by simp)
  have h1_mem : MemLp (fun ω ↦ g ω 1) 2 P := lmmse_coord_memLp hg 1 2 (by simp)
  have h_expand : ∀ ω : Ω₀,
      starRingEnd ℂ ((w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1)) *
        ((w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1) - g ω 0) =
      ((((w * α * (w * α - 1) : ℝ) : ℂ) * ((‖g ω 0‖ ^ 2 : ℝ) : ℂ) +
        ((w ^ 2 : ℝ) : ℂ) * ((‖g ω 1‖ ^ 2 : ℝ) : ℂ)) +
        ((w ^ 2 * α : ℝ) : ℂ) * (starRingEnd ℂ (g ω 0) * g ω 1)) +
        ((w * (w * α - 1) : ℝ) : ℂ) * (starRingEnd ℂ (g ω 1) * g ω 0) := by
    intro ω
    have hn0 : starRingEnd ℂ (g ω 0) * g ω 0 = ((‖g ω 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn1 : starRingEnd ℂ (g ω 1) * g ω 1 = ((‖g ω 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [map_mul, map_add, Complex.conj_ofReal]
    calc
      (w : ℂ) * ((α : ℂ) * starRingEnd ℂ (g ω 0) + starRingEnd ℂ (g ω 1)) *
          ((w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1) - g ω 0) =
        ((((w * α * (w * α - 1) : ℝ) : ℂ) * (starRingEnd ℂ (g ω 0) * g ω 0) +
          ((w ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (g ω 1) * g ω 1)) +
          ((w ^ 2 * α : ℝ) : ℂ) * (starRingEnd ℂ (g ω 0) * g ω 1)) +
          ((w * (w * α - 1) : ℝ) : ℂ) * (starRingEnd ℂ (g ω 1) * g ω 0) := by
        push_cast; ring
      _ = _ := by rw [hn0, hn1]
  have hint_t1 : Integrable (fun ω ↦ ((w * α * (w * α - 1) : ℝ) : ℂ) * ((‖g ω 0‖ ^ 2 : ℝ) : ℂ)) P :=
    (Complex.ofRealCLM.integrable_comp (hmem0.integrable one_le_two)).const_mul _
  have hint_t2 : Integrable (fun ω ↦ ((w ^ 2 : ℝ) : ℂ) * ((‖g ω 1‖ ^ 2 : ℝ) : ℂ)) P :=
    (Complex.ofRealCLM.integrable_comp (hmem1.integrable one_le_two)).const_mul _
  have hint_t3 : Integrable (fun ω ↦ ((w ^ 2 * α : ℝ) : ℂ) * (starRingEnd ℂ (g ω 0) * g ω 1)) P :=
    (h0_mem.star.integrable_mul h1_mem).const_mul _
  have hint_t4 : Integrable
      (fun ω ↦ ((w * (w * α - 1) : ℝ) : ℂ) * (starRingEnd ℂ (g ω 1) * g ω 0)) P :=
    (h1_mem.star.integrable_mul h0_mem).const_mul _
  have hcross1 : ∫ ω, starRingEnd ℂ (g ω 0) * g ω 1 ∂P = 0 := by
    have hind' : IndepFun (fun ω ↦ starRingEnd ℂ (g ω 0)) (fun ω ↦ g ω 1) P :=
      hind.comp measurable_starRingEnd_complex measurable_id
    rw [hind'.integral_fun_mul_eq_mul_integral
      (measurable_starRingEnd_complex.comp_aemeasurable
        (hg.aemeasurable.eval 0)).aestronglyMeasurable
      (hg.aemeasurable.eval 1).aestronglyMeasurable, hm1, mul_zero]
  have hcross2 : ∫ ω, starRingEnd ℂ (g ω 1) * g ω 0 ∂P = 0 := by
    have hind' : IndepFun (fun ω ↦ starRingEnd ℂ (g ω 1)) (fun ω ↦ g ω 0) P :=
      hind.symm.comp measurable_starRingEnd_complex measurable_id
    rw [hind'.integral_fun_mul_eq_mul_integral
      (measurable_starRingEnd_complex.comp_aemeasurable
        (hg.aemeasurable.eval 1)).aestronglyMeasurable
      (hg.aemeasurable.eval 0).aestronglyMeasurable, hm0, mul_zero]
  rw [show (fun ω ↦ starRingEnd ℂ ((w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1)) *
      ((w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1) - g ω 0)) = _ from funext h_expand]
  rw [integral_add _ hint_t4, integral_add _ hint_t3, integral_add hint_t1 hint_t2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, hint0, hint1, hcross1, hcross2]
  · simp only [mul_zero, add_zero, Complex.ofReal_one]
    norm_cast
    rw [mul_one]
    exact lmmse_weight_orth_identity hτ hp hμ hσ
  · exact hint_t1.add hint_t2
  · exact (hint_t1.add hint_t2).add hint_t3

/-- Expectation of `conj(ĝ_{k,i}^n) * g̃_{k,i}^n` equals `ξ_k` (`\label{APP2}`, Eq. (39)). -/
theorem lmmseGain_inner_true_mean {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq)
    {g : Ω₀ → Fin 2 → ℂ}
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P) :
    ∫ ω, starRingEnd ℂ (((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
      (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * g ω 0 + g ω 1)) * g ω 0 ∂P =
      (lmmseGainMeanSquare τ p_tk μ_k σ_zSq : ℂ) := by
  let gHat : Ω₀ → ℂ := fun ω ↦ ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
    (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * g ω 0 + g ω 1)
  have h0_mem : MemLp (fun ω ↦ g ω 0) 2 P := lmmse_coord_memLp hg 0 2 (by simp)
  have h1_mem : MemLp (fun ω ↦ g ω 1) 2 P := lmmse_coord_memLp hg 1 2 (by simp)
  have hgHat_mem : MemLp gHat 2 P := ((h0_mem.const_mul _).add h1_mem).const_mul _
  have hdecomp : ∀ ω : Ω₀,
      starRingEnd ℂ (gHat ω) * g ω 0 =
        ((‖gHat ω‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ (gHat ω) * (gHat ω - g ω 0) := by
    intro ω
    have hn : starRingEnd ℂ (gHat ω) * gHat ω = ((‖gHat ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      starRingEnd ℂ (gHat ω) * g ω 0 =
          starRingEnd ℂ (gHat ω) * gHat ω - starRingEnd ℂ (gHat ω) * (gHat ω - g ω 0) := by ring
      _ = _ := by rw [hn]
  have hint1 : Integrable (fun ω ↦ ((‖gHat ω‖ ^ 2 : ℝ) : ℂ)) P :=
    Complex.ofRealCLM.integrable_comp hgHat_mem.norm.integrable_sq
  have hint2 : Integrable (fun ω ↦ starRingEnd ℂ (gHat ω) * (gHat ω - g ω 0)) P :=
    hgHat_mem.star.integrable_mul (hgHat_mem.sub h0_mem)
  rw [show (fun ω ↦ starRingEnd ℂ (gHat ω) * g ω 0) = _ from funext hdecomp]
  rw [integral_sub hint1 hint2, integral_complex_ofReal,
    lmmseGain_second_moment hτ hp hμ hσ hg,
    lmmseGain_orthogonality hτ hp hμ hσ hg, sub_zero]

/-- Exact scalar variance of `conj(ĝ_{k,i}^n) * g̃_{k,i}^n` is `ξ_k` (NOT `ξ_k ^ 2`!). -/
theorem lmmseGain_inner_true_variance {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq)
    {g : Ω₀ → Fin 2 → ℂ}
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P) :
    complexVariance (fun ω ↦ starRingEnd ℂ (((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
      (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * g ω 0 + g ω 1)) * g ω 0) P =
      lmmseGainMeanSquare τ p_tk μ_k σ_zSq := by
  have _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  obtain ⟨hind, hm0, hm1, hint0, hint1, hvar0, hmem0, _⟩ := lmmsePair_moments hσ hg
  let α : ℝ := Real.sqrt ((τ : ℝ) * p_tk * μ_k)
  let w : ℝ := lmmseGainWeight τ p_tk μ_k σ_zSq
  let U : Ω₀ → ℂ := fun ω ↦ starRingEnd ℂ (g ω 1) * g ω 0
  have h0_mem : MemLp (fun ω ↦ g ω 0) 2 P := lmmse_coord_memLp hg 0 2 (by simp)
  have h1_mem : MemLp (fun ω ↦ g ω 1) 2 P := lmmse_coord_memLp hg 1 2 (by simp)
  have hU_int : Integrable U P := h1_mem.star.integrable_mul h0_mem
  have hU_mean : ∫ ω, U ω ∂P = 0 := by
    have hind' : IndepFun (fun ω ↦ starRingEnd ℂ (g ω 1)) (fun ω ↦ g ω 0) P :=
      hind.symm.comp measurable_starRingEnd_complex measurable_id
    rw [hind'.integral_fun_mul_eq_mul_integral
      (measurable_starRingEnd_complex.comp_aemeasurable
        (hg.aemeasurable.eval 1)).aestronglyMeasurable
      (hg.aemeasurable.eval 0).aestronglyMeasurable, hm0, mul_zero]
  have hUre_mean : ∫ ω, (U ω).re ∂P = 0 := by
    have h := integral_re hU_int
    rw [RCLike.re_eq_complex_re, hU_mean, Complex.zero_re] at h
    exact h
  have hUim_mean : ∫ ω, (U ω).im ∂P = 0 := by
    have h := integral_im hU_int
    rw [RCLike.im_eq_complex_im, hU_mean, Complex.zero_im] at h
    exact h
  have hU_meas : AEStronglyMeasurable U P :=
    h1_mem.star.aestronglyMeasurable.mul h0_mem.aestronglyMeasurable
  have hU_mem : MemLp U 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hU_meas]
    have hsq : ∀ ω : Ω₀, ‖U ω‖ ^ 2 = ‖g ω 1‖ ^ 2 * ‖g ω 0‖ ^ 2 := fun ω ↦ by simp [U, mul_pow]
    simp_rw [hsq]
    have hind_sq : IndepFun (fun ω ↦ ‖g ω 1‖ ^ 2) (fun ω ↦ ‖g ω 0‖ ^ 2) P :=
      hind.symm.comp (continuous_norm.measurable.pow_const 2)
        (continuous_norm.measurable.pow_const 2)
    exact hind_sq.integrable_mul h1_mem.norm.integrable_sq h0_mem.norm.integrable_sq
  have hUre_mem : MemLp (fun ω ↦ (U ω).re) 2 P := Complex.reCLM.comp_memLp' hU_mem
  have hUim_mem : MemLp (fun ω ↦ (U ω).im) 2 P := Complex.imCLM.comp_memLp' hU_mem
  have hdecomp : ∀ ω : Ω₀,
      starRingEnd ℂ ((w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1)) * g ω 0 =
        ((w * α : ℝ) : ℂ) * ((‖g ω 0‖ ^ 2 : ℝ) : ℂ) + (w : ℂ) * U ω := by
    intro ω
    have hn0 : starRingEnd ℂ (g ω 0) * g ω 0 = ((‖g ω 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [map_mul, map_add, Complex.conj_ofReal, U]
    calc
      (w : ℂ) * ((α : ℂ) * starRingEnd ℂ (g ω 0) + starRingEnd ℂ (g ω 1)) * g ω 0 =
        ((w * α : ℝ) : ℂ) * (starRingEnd ℂ (g ω 0) * g ω 0) +
          (w : ℂ) * (starRingEnd ℂ (g ω 1) * g ω 0) := by push_cast; ring
      _ = _ := by rw [hn0]
  have hre_eq : (fun ω : Ω₀ ↦
      (starRingEnd ℂ ((w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1)) * g ω 0).re) =
      (fun ω ↦ (w * α) * ‖g ω 0‖ ^ 2) + (fun ω ↦ w * (U ω).re) := by
    ext ω
    rw [Pi.add_apply, hdecomp ω]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have him_eq : (fun ω : Ω₀ ↦
      (starRingEnd ℂ ((w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1)) * g ω 0).im) =
      (fun ω ↦ w * (U ω).im) := by
    ext ω
    rw [hdecomp ω]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcov_zero : covariance (fun ω ↦ (w * α) * ‖g ω 0‖ ^ 2) (fun ω ↦ w * (U ω).re) P = 0 := by
    rw [covariance_eq_sub (hmem0.const_mul _) (hUre_mem.const_mul _)]
    simp only [integral_const_mul, hUre_mean, mul_zero, sub_zero, Pi.mul_apply]
    have hprod_eq : ∀ ω : Ω₀,
        ((w * α) * ‖g ω 0‖ ^ 2) * (w * (U ω).re) =
          (w ^ 2 * α) * (starRingEnd ℂ (g ω 1) * (((‖g ω 0‖ ^ 2 : ℝ) : ℂ) * g ω 0)).re := by
      intro ω
      have h1 : starRingEnd ℂ (g ω 1) * (((‖g ω 0‖ ^ 2 : ℝ) : ℂ) * g ω 0) =
          ((‖g ω 0‖ ^ 2 : ℝ) : ℂ) * U ω := by dsimp only [U]; ring
      rw [h1, Complex.re_ofReal_mul]
      ring
    simp_rw [hprod_eq]
    rw [integral_const_mul]
    have hcube_meas : Measurable (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ) * z) := by fun_prop
    have hind_cube : IndepFun (fun ω ↦ starRingEnd ℂ (g ω 1))
        (fun ω ↦ ((‖g ω 0‖ ^ 2 : ℝ) : ℂ) * g ω 0) P :=
      hind.symm.comp measurable_starRingEnd_complex hcube_meas
    have hint_cube_c : ∫ ω, starRingEnd ℂ (g ω 1) * (((‖g ω 0‖ ^ 2 : ℝ) : ℂ) * g ω 0) ∂P = 0 := by
      rw [hind_cube.integral_fun_mul_eq_mul_integral
        (measurable_starRingEnd_complex.comp_aemeasurable
          (hg.aemeasurable.eval 1)).aestronglyMeasurable
        (hcube_meas.comp_aemeasurable (hg.aemeasurable.eval 0)).aestronglyMeasurable]
      have hconj_mean : ∫ ω, starRingEnd ℂ (g ω 1) ∂P = 0 := by
        simpa [hm1] using integral_conj (f := fun ω ↦ g ω 1) (μ := P)
      rw [hconj_mean, zero_mul]
    have hint_cube_int : Integrable
        (fun ω ↦ starRingEnd ℂ (g ω 1) * (((‖g ω 0‖ ^ 2 : ℝ) : ℂ) * g ω 0)) P := by
      have hcube_mem : MemLp (fun ω ↦ ((‖g ω 0‖ ^ 2 : ℝ) : ℂ) * g ω 0) 2 P := by
        rw [memLp_two_iff_integrable_sq_norm
          (f := fun ω ↦ ((‖g ω 0‖ ^ 2 : ℝ) : ℂ) * g ω 0)
          (hcube_meas.comp_aemeasurable (hg.aemeasurable.eval 0)).aestronglyMeasurable]
        have hnorm6 : ∀ ω : Ω₀,
            ‖((‖g ω 0‖ ^ 2 : ℝ) : ℂ) * g ω 0‖ ^ 2 = ‖g ω 0‖ ^ 6 := by
          intro ω
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          ring
        simp_rw [hnorm6]
        exact (lmmse_coord_memLp hg 0 6 (by simp)).integrable_norm_pow (by norm_num)
      exact h1_mem.star.integrable_mul hcube_mem
    have hre_cube := integral_re hint_cube_int
    rw [RCLike.re_eq_complex_re, hint_cube_c, Complex.zero_re] at hre_cube
    rw [hre_cube, mul_zero]
  have hvarU : ProbabilityTheory.variance (fun ω ↦ (U ω).re) P +
      ProbabilityTheory.variance (fun ω ↦ (U ω).im) P = σ_zSq := by
    rw [variance_of_integral_eq_zero hUre_mem.aemeasurable hUre_mean,
      variance_of_integral_eq_zero hUim_mem.aemeasurable hUim_mean,
      ← integral_add hUre_mem.integrable_sq hUim_mem.integrable_sq]
    have hsum_sq : ∀ ω : Ω₀, (U ω).re ^ 2 + (U ω).im ^ 2 = ‖g ω 1‖ ^ 2 * ‖g ω 0‖ ^ 2 := by
      intro ω
      have hns := Complex.normSq_apply (U ω)
      rw [Complex.normSq_eq_norm_sq] at hns
      simp only [sq] at hns ⊢
      rw [← hns]
      simp [U, mul_mul_mul_comm]
    simp_rw [hsum_sq]
    have hind_sq : IndepFun (fun ω ↦ ‖g ω 1‖ ^ 2) (fun ω ↦ ‖g ω 0‖ ^ 2) P :=
      hind.symm.comp (continuous_norm.measurable.pow_const 2)
        (continuous_norm.measurable.pow_const 2)
    rw [hind_sq.integral_fun_mul_eq_mul_integral
      ((continuous_norm.measurable.pow_const 2).comp_aemeasurable
        (hg.aemeasurable.eval 1)).aestronglyMeasurable
      ((continuous_norm.measurable.pow_const 2).comp_aemeasurable
        (hg.aemeasurable.eval 0)).aestronglyMeasurable, hint1, hint0, mul_one]
  change complexVariance (fun ω ↦ starRingEnd ℂ ((w : ℂ) * ((α : ℂ) * g ω 0 + g ω 1)) * g ω 0) P =
    lmmseGainMeanSquare τ p_tk μ_k σ_zSq
  rw [complexVariance_apply, hre_eq, him_eq,
    variance_add (hmem0.const_mul _) (hUre_mem.const_mul _),
    hcov_zero, variance_const_mul, variance_const_mul, variance_const_mul, hvar0]
  have hcomb : (w * α) ^ 2 * 1 + 2 * 0 + w ^ 2 * ProbabilityTheory.variance (fun ω ↦ (U ω).re) P +
      w ^ 2 * ProbabilityTheory.variance (fun ω ↦ (U ω).im) P =
      (w * α) ^ 2 + w ^ 2 * (ProbabilityTheory.variance (fun ω ↦ (U ω).re) P +
        ProbabilityTheory.variance (fun ω ↦ (U ω).im) P) := by ring
  rw [hcomb, hvarU]
  exact lmmse_weight_sq_identity hτ hp hμ hσ

/-! ### Section IV-B & Appendix B: All 5 MRC SINR Terms & Closed-Form SINR -/

/-- **MRC Desired Signal Power** (`\label{SINR_MRC}` Eq. (24), `\label{APP2}` Eq. (40)):
`|𝔼[(ĥ_k^n)^H h_k^n]|² = μ_k² * C_{k/w}² * ξ_k²`. -/
theorem mrc_desired_signal_sq {M : ℕ} (hM : 0 < M)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {τ C_k : ℕ} {p_tk β_k μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hβ_k : 0 ≤ β_k) (hμ_k : 0 < μ_k) (hσ : 0 < σ_zSq)
    (hμ_eq : μ_k = (M : ℝ) * β_k / (C_k : ℝ))
    {ΩHat_k Ω_k : Finset (Fin M)} (hsub : ΩHat_k ⊆ Ω_k)
    {gPair : Fin M → Ω₀ → Fin 2 → ℂ}
    (hg : ∀ i : Fin M, HasLaw (gPair i) (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P) :
    ‖∫ ω, inner ℂ
      (estimatedChannel μ_k ΩHat_k fun i ↦ ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
        (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * gPair i ω 0 + gPair i ω 1))
      (vcrChannelSum M β_k C_k Ω_k fun i ↦ gPair i ω 0) ∂P‖ ^ 2 =
      μ_k ^ 2 * (ΩHat_k.card : ℝ) ^ 2 * (lmmseGainMeanSquare τ p_tk μ_k σ_zSq) ^ 2 := by
  let gHat : Fin M → Ω₀ → ℂ := fun i ω ↦ ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
    (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * gPair i ω 0 + gPair i ω 1)
  have hinner : ∀ ω : Ω₀,
      inner ℂ (estimatedChannel μ_k ΩHat_k fun i ↦ gHat i ω)
        (vcrChannelSum M β_k C_k Ω_k fun i ↦ gPair i ω 0) =
      ((μ_k : ℝ) : ℂ) * ∑ i ∈ ΩHat_k, starRingEnd ℂ (gHat i ω) * gPair i ω 0 := fun ω ↦
    estimatedChannel_inner_userChannel_eq hM hβ_k hμ_eq hsub (fun i ↦ gHat i ω)
      (fun i ↦ gPair i ω 0)
  have hint_term : ∀ i : Fin M, Integrable (fun ω ↦ starRingEnd ℂ (gHat i ω) * gPair i ω 0) P := by
    intro i
    have h0 := lmmse_coord_memLp (hg i) 0 2 (by simp)
    have h1 := lmmse_coord_memLp (hg i) 1 2 (by simp)
    exact (((h0.const_mul _).add h1).const_mul _).star.integrable_mul h0
  rw [show (fun ω ↦ inner ℂ (estimatedChannel μ_k ΩHat_k fun i ↦ gHat i ω)
      (vcrChannelSum M β_k C_k Ω_k fun i ↦ gPair i ω 0)) = _ from funext hinner]
  rw [integral_const_mul, integral_finset_sum_fun _ fun i _ ↦ hint_term i]
  have hterm_eq : ∀ i ∈ ΩHat_k,
      ∫ ω, starRingEnd ℂ (gHat i ω) * gPair i ω 0 ∂P =
        (lmmseGainMeanSquare τ p_tk μ_k σ_zSq : ℂ) := fun i _ ↦
    lmmseGain_inner_true_mean hτ hp hμ_k hσ (hg i)
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg]
  · ring
  · have hξ := (lmmseGainMeanSquare_pos hτ hp hμ_k hσ).le
    positivity

/-- **Exact MRC Signal Gain Uncertainty** (repaired `\label{SINR_MRC}` Eq. (25) / `\label{APP2}`
Eq. (41)): `complexVariance ((ĥ_k^n)^H h_k^n) = μ_k² * C_{k/w} * ξ_k`. -/
theorem mrc_signal_gain_variance {M : ℕ} (hM : 0 < M)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {τ C_k : ℕ} {p_tk β_k μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hβ_k : 0 ≤ β_k) (hμ_k : 0 < μ_k) (hσ : 0 < σ_zSq)
    (hμ_eq : μ_k = (M : ℝ) * β_k / (C_k : ℝ))
    {ΩHat_k Ω_k : Finset (Fin M)} (hsub : ΩHat_k ⊆ Ω_k)
    {gPair : Fin M → Ω₀ → Fin 2 → ℂ}
    (hindep : iIndepFun gPair P)
    (hg : ∀ i : Fin M, HasLaw (gPair i) (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P) :
    complexVariance (fun ω ↦ inner ℂ
      (estimatedChannel μ_k ΩHat_k fun i ↦ ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
        (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * gPair i ω 0 + gPair i ω 1))
      (vcrChannelSum M β_k C_k Ω_k fun i ↦ gPair i ω 0)) P =
      μ_k ^ 2 * (ΩHat_k.card : ℝ) * lmmseGainMeanSquare τ p_tk μ_k σ_zSq := by
  let gHat : Fin M → Ω₀ → ℂ := fun i ω ↦ ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
    (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * gPair i ω 0 + gPair i ω 1)
  let T : Fin M → Ω₀ → ℂ := fun i ω ↦ starRingEnd ℂ (gHat i ω) * gPair i ω 0
  have hT_meas : ∀ i : Fin M, Measurable (fun z : Fin 2 → ℂ ↦
      starRingEnd ℂ (((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
        (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * z 0 + z 1)) * z 0) := by
    fun_prop
  have hT_mem : ∀ i : Fin M, MemLp (T i) 2 P := by
    intro i
    have hTi_meas : AEStronglyMeasurable (T i) P :=
      ((hT_meas i).comp_aemeasurable (hg i).aemeasurable).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hTi_meas]
    have h0_mem4 := lmmse_coord_memLp (hg i) 0 4 (by simp)
    have h1_mem4 := lmmse_coord_memLp (hg i) 1 4 (by simp)
    have hgH_mem4 : MemLp (gHat i) 4 P := ((h0_mem4.const_mul _).add h1_mem4).const_mul _
    have hnorm : ∀ ω : Ω₀, ‖T i ω‖ ^ 2 ≤ ‖gHat i ω‖ ^ 4 + ‖gPair i ω 0‖ ^ 4 := by
      intro ω
      have hsq : ‖T i ω‖ ^ 2 = ‖gHat i ω‖ ^ 2 * ‖gPair i ω 0‖ ^ 2 := by simp [T, mul_pow]
      rw [hsq]
      nlinarith [sq_nonneg (‖gHat i ω‖ ^ 2 - ‖gPair i ω 0‖ ^ 2)]
    exact ((hgH_mem4.integrable_norm_pow (by norm_num)).add
      (h0_mem4.integrable_norm_pow (by norm_num))).mono'
      (hTi_meas.norm.pow 2 : AEStronglyMeasurable (fun ω ↦ ‖T i ω‖ ^ 2) P)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hnorm ω)
  have hinner_re :
      (fun ω : Ω₀ ↦ (inner ℂ (estimatedChannel μ_k ΩHat_k fun i ↦ gHat i ω)
        (vcrChannelSum M β_k C_k Ω_k fun i ↦ gPair i ω 0)).re) =
      (fun ω ↦ μ_k * ∑ i ∈ ΩHat_k, (T i ω).re) := by
    ext ω
    rw [estimatedChannel_inner_userChannel_eq hM hβ_k hμ_eq hsub (fun i ↦ gHat i ω)
      (fun i ↦ gPair i ω 0)]
    simp [T, Complex.mul_re]
  have hinner_im :
      (fun ω : Ω₀ ↦ (inner ℂ (estimatedChannel μ_k ΩHat_k fun i ↦ gHat i ω)
        (vcrChannelSum M β_k C_k Ω_k fun i ↦ gPair i ω 0)).im) =
      (fun ω ↦ μ_k * ∑ i ∈ ΩHat_k, (T i ω).im) := by
    ext ω
    rw [estimatedChannel_inner_userChannel_eq hM hβ_k hμ_eq hsub (fun i ↦ gHat i ω)
      (fun i ↦ gPair i ω 0)]
    simp [T, Complex.mul_im]
  have hind_re : Set.Pairwise (ΩHat_k : Set (Fin M))
      fun i j ↦ IndepFun (fun ω ↦ (T i ω).re) (fun ω ↦ (T j ω).re) P := fun i _ j _ hij ↦
    (hindep.indepFun hij).comp (Complex.continuous_re.measurable.comp (hT_meas i))
      (Complex.continuous_re.measurable.comp (hT_meas j))
  have hind_im : Set.Pairwise (ΩHat_k : Set (Fin M))
      fun i j ↦ IndepFun (fun ω ↦ (T i ω).im) (fun ω ↦ (T j ω).im) P := fun i _ j _ hij ↦
    (hindep.indepFun hij).comp (Complex.continuous_im.measurable.comp (hT_meas i))
      (Complex.continuous_im.measurable.comp (hT_meas j))
  have hsum_re_eq : (fun ω : Ω₀ ↦ ∑ i ∈ ΩHat_k, (T i ω).re) =
      ∑ i ∈ ΩHat_k, fun ω ↦ (T i ω).re := by ext ω; simp
  have hsum_im_eq : (fun ω : Ω₀ ↦ ∑ i ∈ ΩHat_k, (T i ω).im) =
      ∑ i ∈ ΩHat_k, fun ω ↦ (T i ω).im := by ext ω; simp
  rw [complexVariance_apply, hinner_re, hinner_im, variance_const_mul, variance_const_mul,
    hsum_re_eq, hsum_im_eq,
    IndepFun.variance_sum (X := fun i ω ↦ (T i ω).re)
      (fun i _ ↦ Complex.reCLM.comp_memLp' (hT_mem i)) hind_re,
    IndepFun.variance_sum (X := fun i ω ↦ (T i ω).im)
      (fun i _ ↦ Complex.imCLM.comp_memLp' (hT_mem i)) hind_im,
    ← mul_add, ← Finset.sum_add_distrib]
  have hsum_var : ∑ i ∈ ΩHat_k,
      (ProbabilityTheory.variance (fun ω ↦ (T i ω).re) P +
        ProbabilityTheory.variance (fun ω ↦ (T i ω).im) P) =
      (ΩHat_k.card : ℝ) * lmmseGainMeanSquare τ p_tk μ_k σ_zSq := by
    have hterm : ∀ i ∈ ΩHat_k,
        ProbabilityTheory.variance (fun ω ↦ (T i ω).re) P +
          ProbabilityTheory.variance (fun ω ↦ (T i ω).im) P =
        lmmseGainMeanSquare τ p_tk μ_k σ_zSq := fun i _ ↦
      lmmseGain_inner_true_variance hτ hp hμ_k hσ (hg i)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_var]
  ring

/-- **Appendix B Eq. (41) Variance Discrepancy**:
for `1 ≤ C_{k/w}` and positive `τ, p_{t,k}, μ_k, σ_z^2`, the exact signal-gain variance
`μ_k^2 * C_{k/w} * ξ_k` strictly exceeds the paper's formula `μ_k^2 * C_{k/w} * ξ_k^2` by
`μ_k^2 * C_{k/w} * ξ_k * (1 - ξ_k) > 0`. -/
theorem errata_app2_variance_discrepancy {C_kw τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hC : 1 ≤ C_kw) (hτ : 0 < τ) (hp : 0 < p_tk) (hμ : 0 < μ_k) (hσ : 0 < σ_zSq) :
    let ξ_k := lmmseGainMeanSquare τ p_tk μ_k σ_zSq
    μ_k ^ 2 * (C_kw : ℝ) * ξ_k - μ_k ^ 2 * (C_kw : ℝ) * ξ_k ^ 2 =
      μ_k ^ 2 * (C_kw : ℝ) * ξ_k * (1 - ξ_k) ∧
    0 < μ_k ^ 2 * (C_kw : ℝ) * ξ_k - μ_k ^ 2 * (C_kw : ℝ) * ξ_k ^ 2 := by
  dsimp only
  set ξ_k := lmmseGainMeanSquare τ p_tk μ_k σ_zSq
  have hξ_pos : 0 < ξ_k := lmmseGainMeanSquare_pos hτ hp hμ hσ
  have hξ_lt : ξ_k < 1 := lmmseGainMeanSquare_lt_one hτ hp hμ hσ
  have hC' : (0 : ℝ) < (C_kw : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hC)
  have h_id : μ_k ^ 2 * (C_kw : ℝ) * ξ_k - μ_k ^ 2 * (C_kw : ℝ) * ξ_k ^ 2 =
      μ_k ^ 2 * (C_kw : ℝ) * ξ_k * (1 - ξ_k) := by ring
  refine ⟨h_id, ?_⟩
  rw [h_id]
  have h1 : 0 < 1 - ξ_k := sub_pos.mpr hξ_lt
  positivity

private theorem integral_indep_properComplex_gaussian_bilinear {M : ℕ}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {A : Ω₀ → Fin M → ℂ} {Z : Ω₀ → Fin M → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hA_mem : ∀ i : Fin M, MemLp (fun ω ↦ A ω i) 2 P)
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0
      ((c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    (hind : IndepFun A Z P) (S : Finset (Fin M)) :
    ∫ ω, ‖∑ i ∈ S, A ω i * Z ω i‖ ^ 2 ∂P = c * ∑ i ∈ S, ∫ ω, ‖A ω i‖ ^ 2 ∂P := by
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let C : Matrix (Fin M) (Fin M) ℂ := (c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)
  have hC : C.PosSemidef := by
    have h1 : (1 : Matrix (Fin M) (Fin M) ℂ).PosSemidef := Matrix.PosSemidef.one
    simpa [C] using h1.smul hc
  have hZ_mem : ∀ i : Fin M, MemLp (fun ω ↦ Z ω i) 2 P := fun i ↦
    hZ.memLp_comp (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ i 2 (by simp))
  have hmeas_pair : ∀ i j : Fin M, Measurable (fun v : Fin M → ℂ ↦ v i * starRingEnd ℂ (v j)) :=
    fun i j ↦ (measurable_pi_apply i).mul
      (measurable_starRingEnd_complex.comp (measurable_pi_apply j))
  have hZ_cov : ∀ i j : Fin M, ∫ ω, Z ω i * starRingEnd ℂ (Z ω j) ∂P = C i j := by
    intro i j
    rw [← integral_map hZ.aemeasurable (hmeas_pair i j).aestronglyMeasurable, hZ.map_eq]
    simpa [C, RCLike.star_def] using
      TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hC i j
  have hind_ij : ∀ i j : Fin M, IndepFun (fun ω ↦ A ω i * starRingEnd ℂ (A ω j))
      (fun ω ↦ Z ω i * starRingEnd ℂ (Z ω j)) P := fun i j ↦
    hind.comp (hmeas_pair i j) (hmeas_pair i j)
  have hAA_int : ∀ i j : Fin M, Integrable (fun ω ↦ A ω i * starRingEnd ℂ (A ω j)) P :=
    fun i j ↦ (hA_mem i).integrable_mul (hA_mem j).star
  have hZZ_int : ∀ i j : Fin M, Integrable (fun ω ↦ Z ω i * starRingEnd ℂ (Z ω j)) P :=
    fun i j ↦ (hZ_mem i).integrable_mul (hZ_mem j).star
  have hint_prod_c : ∀ i j : Fin M,
      Integrable (fun ω ↦ (A ω i * starRingEnd ℂ (A ω j)) * (Z ω i * starRingEnd ℂ (Z ω j))) P :=
    fun i j ↦ (hind_ij i j).integrable_mul (hAA_int i j) (hZZ_int i j)
  have hint_pair : ∀ i j : Fin M,
      Integrable (fun ω ↦
        ((A ω i * starRingEnd ℂ (A ω j)) * (Z ω i * starRingEnd ℂ (Z ω j))).re) P := fun i j ↦
    Complex.reCLM.integrable_comp (hint_prod_c i j)
  have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
    intro z
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h_expand : ∀ ω : Ω₀,
      ‖∑ i ∈ S, A ω i * Z ω i‖ ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S,
          ((A ω i * starRingEnd ℂ (A ω j)) * (Z ω i * starRingEnd ℂ (Z ω j))).re := by
    intro ω
    rw [hns, Finset.sum_mul]
    simp only [map_sum, map_mul, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ring
  simp_rw [h_expand]
  rw [integral_finset_sum_fun _ fun i _ ↦ integrable_finset_sum_fun _ fun j _ ↦ hint_pair i j]
  have hterm : ∀ i ∈ S,
      (∫ ω, ∑ j ∈ S,
        ((A ω i * starRingEnd ℂ (A ω j)) * (Z ω i * starRingEnd ℂ (Z ω j))).re ∂P) =
      c * ∫ ω, ‖A ω i‖ ^ 2 ∂P := by
    intro i hi
    rw [integral_finset_sum_fun _ fun j _ ↦ hint_pair i j]
    have hinner_term : ∀ j ∈ S,
        (∫ ω, ((A ω i * starRingEnd ℂ (A ω j)) * (Z ω i * starRingEnd ℂ (Z ω j))).re ∂P) =
        if i = j then c * ∫ ω, ‖A ω i‖ ^ 2 ∂P else 0 := by
      intro j _
      have hre := integral_re (hint_prod_c i j)
      rw [RCLike.re_eq_complex_re,
        (hind_ij i j).integral_fun_mul_eq_mul_integral (hAA_int i j).aestronglyMeasurable
          (hZZ_int i j).aestronglyMeasurable, hZ_cov i j] at hre
      rw [hre]
      rcases eq_or_ne i j with rfl | hij
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hn : ∀ ω : Ω₀, A ω i * starRingEnd ℂ (A ω i) = ((‖A ω i‖ ^ 2 : ℝ) : ℂ) := by
          intro ω; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [hn]
        dsimp only [C]
        rw [integral_complex_ofReal]
        simp [mul_comm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        dsimp only [C]
        simp [Matrix.one_apply_ne hij]
    rw [Finset.sum_congr rfl hinner_term, Finset.sum_ite_eq S i,
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- **MRC Multiuser Interference Power** (`\label{SINR_MRC}` Eq. (26), `\label{APP2}` Eq. (45)):
for `l ≠ k` with `g_l ~ CN(0, I_M)` independent of `gHat`,
`𝔼[|(ĥ_k^n)^H h_l^n|²] = C_{k,l} * ξ_k * μ_k * μ_l`. -/
theorem mrc_multiuser_interference {M : ℕ} (hM : 0 < M)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {τ C_l : ℕ} {p_tk μ_k β_l μ_l σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ_k : 0 < μ_k) (hβ_l : 0 ≤ β_l) (hσ : 0 < σ_zSq)
    (hμl_eq : μ_l = (M : ℝ) * β_l / (C_l : ℝ))
    (ΩHat_k Ω_l : Finset (Fin M))
    {gPair : Fin M → Ω₀ → Fin 2 → ℂ}
    (hg : ∀ i : Fin M, HasLaw (gPair i) (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P)
    {g_l : Ω₀ → Fin M → ℂ}
    (hgl : HasLaw g_l (TauCeti.Probability.properComplexGaussianMeasure 0
      (1 : Matrix (Fin M) (Fin M) ℂ)) P)
    (hind : IndepFun
      (fun ω (i : Fin M) ↦ ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
        (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * gPair i ω 0 + gPair i ω 1))
      g_l P) :
    ∫ ω, ‖inner ℂ
      (estimatedChannel μ_k ΩHat_k fun i ↦ ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
        (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * gPair i ω 0 + gPair i ω 1))
      (vcrChannelSum M β_l C_l Ω_l (g_l ω))‖ ^ 2 ∂P =
      ((ΩHat_k ∩ Ω_l).card : ℝ) * lmmseGainMeanSquare τ p_tk μ_k σ_zSq * μ_k * μ_l := by
  let gHat : Ω₀ → Fin M → ℂ := fun ω i ↦ ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
    (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * gPair i ω 0 + gPair i ω 1)
  have hμl_nonneg : 0 ≤ μ_l := by
    rw [hμl_eq]
    positivity
  have hA_mem : ∀ i : Fin M, MemLp (fun ω ↦ starRingEnd ℂ (gHat ω i)) 2 P := by
    intro i
    have h0 := lmmse_coord_memLp (hg i) 0 2 (by simp)
    have h1 := lmmse_coord_memLp (hg i) 1 2 (by simp)
    exact (((h0.const_mul _).add h1).const_mul _).star
  have hind_star : IndepFun (fun ω (i : Fin M) ↦ starRingEnd ℂ (gHat ω i)) g_l P :=
    hind.comp (Measurable.of_eval fun i ↦
      measurable_starRingEnd_complex.comp (measurable_pi_apply i)) measurable_id
  have hgl' : HasLaw g_l (TauCeti.Probability.properComplexGaussianMeasure 0
      (((1 : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P := by
    simpa using hgl
  have hinner : ∀ ω : Ω₀,
      ‖inner ℂ (estimatedChannel μ_k ΩHat_k (gHat ω))
        (vcrChannelSum M β_l C_l Ω_l (g_l ω))‖ ^ 2 =
      (μ_k * μ_l) * ‖∑ i ∈ ΩHat_k ∩ Ω_l, starRingEnd ℂ (gHat ω i) * g_l ω i‖ ^ 2 := by
    intro ω
    rw [estimatedChannel_inner_otherUserChannel_eq hM hμ_k.le hβ_l hμl_eq ΩHat_k Ω_l
      (gHat ω) (g_l ω), norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (mul_nonneg hμ_k.le hμl_nonneg)]
  change ∫ ω, ‖inner ℂ (estimatedChannel μ_k ΩHat_k (gHat ω))
    (vcrChannelSum M β_l C_l Ω_l (g_l ω))‖ ^ 2 ∂P = _
  simp_rw [hinner]
  rw [integral_const_mul,
    integral_indep_properComplex_gaussian_bilinear zero_le_one hA_mem hgl' hind_star (ΩHat_k ∩ Ω_l),
    one_mul]
  have hterm : ∀ i ∈ ΩHat_k ∩ Ω_l,
      ∫ ω, ‖starRingEnd ℂ (gHat ω i)‖ ^ 2 ∂P = lmmseGainMeanSquare τ p_tk μ_k σ_zSq := by
    intro i _
    simp only [Complex.norm_conj]
    exact lmmseGain_second_moment hτ hp hμ_k hσ (hg i)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **MRC Jammer Interference Power** (`\label{SINR_MRC}` Eq. (27), `\label{APP2}` Eq. (46)):
when `Disjoint ΩHat_k Ω_w`, `𝔼[|(ĥ_k^n)^H h_w^n|²] = 0`. -/
theorem mrc_jammer_interference {M : ℕ} (hM : 0 < M)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (μ_k β_w : ℝ) (C_w : ℕ) {ΩHat_k Ω_w : Finset (Fin M)} (hdisj : Disjoint ΩHat_k Ω_w)
    (gHat g_w : Ω₀ → Fin M → ℂ) :
    ∫ ω, ‖inner ℂ (estimatedChannel μ_k ΩHat_k (gHat ω))
      (vcrChannelSum M β_w C_w Ω_w (g_w ω))‖ ^ 2 ∂P = 0 := by
  simp [estimatedChannel_inner_vcrChannelSum_eq_zero hM μ_k β_w C_w hdisj]

/-- **MRC Additive Noise Power** (`\label{SINR_MRC}` Eq. (28), `\label{APP2}` Eq. (47)):
for `z_d^n ~ CN(0, σ_z^2 I_M)` independent of `ĥ_k^n`,
`𝔼[|(ĥ_k^n)^H z_d^n|²] = μ_k * C_{k/w} * ξ_k * σ_z^2`. -/
theorem mrc_noise_power {M : ℕ} (hM : 0 < M)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {τ : ℕ} {p_tk μ_k σ_zSq : ℝ}
    (hτ : 0 < τ) (hp : 0 < p_tk) (hμ_k : 0 < μ_k) (hσ : 0 < σ_zSq)
    (ΩHat_k : Finset (Fin M))
    {gPair : Fin M → Ω₀ → Fin 2 → ℂ}
    (hg : ∀ i : Fin M, HasLaw (gPair i) (TauCeti.Probability.properComplexGaussianMeasure 0
      (Matrix.diagonal ![1, (σ_zSq : ℂ)])) P)
    {z_d : Ω₀ → Fin M → ℂ}
    (hzd : HasLaw z_d (TauCeti.Probability.properComplexGaussianMeasure 0
      ((σ_zSq : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    (hind : IndepFun
      (fun ω ↦ estimatedChannel μ_k ΩHat_k fun i ↦ ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
        (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * gPair i ω 0 + gPair i ω 1))
      z_d P) :
    ∫ ω, ‖inner ℂ
      (estimatedChannel μ_k ΩHat_k fun i ↦ ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
        (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * gPair i ω 0 + gPair i ω 1))
      (WithLp.toLp 2 (z_d ω))‖ ^ 2 ∂P =
      μ_k * (ΩHat_k.card : ℝ) * lmmseGainMeanSquare τ p_tk μ_k σ_zSq * σ_zSq := by
  let gHat : Ω₀ → Fin M → ℂ := fun ω i ↦ ((lmmseGainWeight τ p_tk μ_k σ_zSq : ℝ) : ℂ) *
    (((Real.sqrt ((τ : ℝ) * p_tk * μ_k) : ℝ) : ℂ) * gPair i ω 0 + gPair i ω 1)
  let hHat : Ω₀ → EuclideanSpace ℂ (Fin M) := fun ω ↦ estimatedChannel μ_k ΩHat_k (gHat ω)
  have hg_mem : ∀ i : Fin M, MemLp (fun ω ↦ gHat ω i) 2 P := by
    intro i
    have h0 := lmmse_coord_memLp (hg i) 0 2 (by simp)
    have h1 := lmmse_coord_memLp (hg i) 1 2 (by simp)
    exact ((h0.const_mul _).add h1).const_mul _
  have hA_mem : ∀ m : Fin M, MemLp (fun ω ↦ starRingEnd ℂ (hHat ω m)) 2 P := by
    intro m
    have hsum_mem : MemLp (fun ω ↦ ∑ i ∈ ΩHat_k,
        gHat ω i * steeringVector M (sampledAngle M i) m) 2 P :=
      memLp_finset_sum_fun ΩHat_k fun i _ ↦ (hg_mem i).mul_const _
    have hm_eq : (fun ω ↦ starRingEnd ℂ (hHat ω m)) =
        (fun ω ↦ starRingEnd ℂ (((Real.sqrt μ_k : ℝ) : ℂ) *
          ∑ i ∈ ΩHat_k, gHat ω i * steeringVector M (sampledAngle M i) m)) := by
      ext ω; simp [hHat, estimatedChannel_apply]
    rw [hm_eq]
    exact (hsum_mem.const_mul _).star
  have hind_star : IndepFun (fun ω (m : Fin M) ↦ starRingEnd ℂ (hHat ω m)) z_d P :=
    hind.comp (Measurable.of_eval fun m ↦
      measurable_starRingEnd_complex.comp (EuclideanSpace.proj m).continuous.measurable)
      measurable_id
  have hinner_eq : ∀ ω : Ω₀,
      inner ℂ (hHat ω) (WithLp.toLp 2 (z_d ω)) =
        ∑ m ∈ Finset.univ, starRingEnd ℂ (hHat ω m) * z_d ω m := by
    intro ω
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply, mul_comm]
  have hnorm_hHat : ∀ ω : Ω₀,
      ∑ m ∈ Finset.univ, ‖starRingEnd ℂ (hHat ω m)‖ ^ 2 =
        μ_k * ∑ i ∈ ΩHat_k, ‖gHat ω i‖ ^ 2 := by
    intro ω
    have hself : ((∑ m ∈ Finset.univ, ‖starRingEnd ℂ (hHat ω m)‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (hHat ω) (hHat ω) := by
      rw [PiLp.inner_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Complex.norm_conj, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hself2 : inner ℂ (hHat ω) (hHat ω) =
        ((μ_k * ∑ i ∈ ΩHat_k, ‖gHat ω i‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [hHat]
      rw [estimatedChannel_def, inner_smul_left, inner_smul_right,
        inner_sum_steeringVector_eq hM, Finset.inter_self]
      simp only [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hμ_k.le]
      rw [Complex.ofReal_mul, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_injective (hself.trans hself2)
  change ∫ ω, ‖inner ℂ (hHat ω) (WithLp.toLp 2 (z_d ω))‖ ^ 2 ∂P = _
  simp_rw [hinner_eq]
  rw [integral_indep_properComplex_gaussian_bilinear hσ.le hA_mem hzd hind_star Finset.univ]
  have hsum_norm : (fun ω : Ω₀ ↦ ∑ m ∈ Finset.univ, ‖starRingEnd ℂ (hHat ω m)‖ ^ 2) =
      (fun ω : Ω₀ ↦ μ_k * ∑ i ∈ ΩHat_k, ‖gHat ω i‖ ^ 2) := funext hnorm_hHat
  rw [← integral_finset_sum_fun _ fun i _ ↦ (hA_mem i).norm.integrable_sq,
    hsum_norm, integral_const_mul,
    integral_finset_sum_fun _ fun i _ ↦ (hg_mem i).norm.integrable_sq]
  have hterm : ∀ i ∈ ΩHat_k, ∫ ω, ‖gHat ω i‖ ^ 2 ∂P = lmmseGainMeanSquare τ p_tk μ_k σ_zSq :=
    fun i _ ↦ lmmseGain_second_moment hτ hp hμ_k hσ (hg i)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Exact Closed-Form MRC SINR Reduction**:
substituting the 5 exact MRC moment terms into `effectiveSINR` and dividing numerator and
denominator by `μ k * ξ k > 0` yields `mrcEffectiveSINRExact`. -/
theorem mrc_effectiveSINRExact_eq {K : ℕ} (k : Fin K) (p_d μ ξ : Fin K → ℝ) (q_d : ℝ)
    (C_kw : ℕ) (C_kl : Fin K → ℕ) (σ_zSq : ℝ)
    (hμ : μ k ≠ 0) (hξ : ξ k ≠ 0) :
    effectiveSINR k p_d q_d
      (μ k ^ 2 * (C_kw : ℝ) ^ 2 * ξ k ^ 2)
      (μ k ^ 2 * (C_kw : ℝ) * ξ k)
      (fun l ↦ (C_kl l : ℝ) * ξ k * μ k * μ l)
      0
      (μ k * (C_kw : ℝ) * ξ k * σ_zSq) =
    mrcEffectiveSINRExact k p_d μ ξ C_kw C_kl σ_zSq := by
  rw [effectiveSINR_def, mrcEffectiveSINRExact_def]
  have hnum : p_d k * (μ k ^ 2 * (C_kw : ℝ) ^ 2 * ξ k ^ 2) =
      (μ k * ξ k) * (p_d k * μ k * (C_kw : ℝ) ^ 2 * ξ k) := by ring
  have hden : p_d k * (μ k ^ 2 * (C_kw : ℝ) * ξ k) +
      ∑ l ∈ Finset.univ.erase k, p_d l * ((C_kl l : ℝ) * ξ k * μ k * μ l) +
      q_d * 0 + μ k * (C_kw : ℝ) * ξ k * σ_zSq =
      (μ k * ξ k) * (p_d k * μ k * (C_kw : ℝ) +
        ∑ l ∈ Finset.univ.erase k, p_d l * μ l * (C_kl l : ℝ) + (C_kw : ℝ) * σ_zSq) := by
    have hsum : ∑ l ∈ Finset.univ.erase k, p_d l * ((C_kl l : ℝ) * ξ k * μ k * μ l) =
        (μ k * ξ k) * ∑ l ∈ Finset.univ.erase k, p_d l * μ l * (C_kl l : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hμ hξ)]

/-- **Paper Closed-Form MRC SINR Reduction** (`\label{SINR_MRC}`, Eq. (29)):
substituting the paper's variance term `μ k ^ 2 * (C_kw : ℝ) * ξ k ^ 2` into `effectiveSINR` and
dividing numerator and denominator by `μ k * ξ k > 0` yields `mrcEffectiveSINRPaper`. -/
theorem mrc_effectiveSINRPaper_eq {K : ℕ} (k : Fin K) (p_d μ ξ : Fin K → ℝ) (q_d : ℝ)
    (C_kw : ℕ) (C_kl : Fin K → ℕ) (σ_zSq : ℝ)
    (hμ : μ k ≠ 0) (hξ : ξ k ≠ 0) :
    effectiveSINR k p_d q_d
      (μ k ^ 2 * (C_kw : ℝ) ^ 2 * ξ k ^ 2)
      (μ k ^ 2 * (C_kw : ℝ) * ξ k ^ 2)
      (fun l ↦ (C_kl l : ℝ) * ξ k * μ k * μ l)
      0
      (μ k * (C_kw : ℝ) * ξ k * σ_zSq) =
    mrcEffectiveSINRPaper k p_d μ ξ C_kw C_kl σ_zSq := by
  rw [effectiveSINR_def, mrcEffectiveSINRPaper_def]
  have hnum : p_d k * (μ k ^ 2 * (C_kw : ℝ) ^ 2 * ξ k ^ 2) =
      (μ k * ξ k) * (p_d k * μ k * (C_kw : ℝ) ^ 2 * ξ k) := by ring
  have hden : p_d k * (μ k ^ 2 * (C_kw : ℝ) * ξ k ^ 2) +
      ∑ l ∈ Finset.univ.erase k, p_d l * ((C_kl l : ℝ) * ξ k * μ k * μ l) +
      q_d * 0 + μ k * (C_kw : ℝ) * ξ k * σ_zSq =
      (μ k * ξ k) * (p_d k * μ k * (C_kw : ℝ) * ξ k +
        ∑ l ∈ Finset.univ.erase k, p_d l * μ l * (C_kl l : ℝ) + (C_kw : ℝ) * σ_zSq) := by
    have hsum : ∑ l ∈ Finset.univ.erase k, p_d l * ((C_kl l : ℝ) * ξ k * μ k * μ l) =
        (μ k * ξ k) * ∑ l ∈ Finset.univ.erase k, p_d l * μ l * (C_kl l : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hμ hξ)]

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

/-- **Intended-Domain Joint Witness**: the paper's simulation parameters (`M = 200`, `K = 10`,
`τ = 10`, `T = 200`, `g = 6`, `N_d = 20`, `Δ = π / 18`, `p_{t,k} = 1`, `σ_z^2 = 1 / 316`) jointly
satisfy all structural, angular-spread, and LMMSE non-degeneracy hypotheses. -/
theorem exists_intended_domain_system_witness :
    ∃ (M K τ T g N_d : ℕ) (Δ p_tk μ_k σ_zSq : ℝ),
      0 < M ∧ 0 < K ∧ τ = K ∧ τ < T ∧ 2 ≤ g ∧ g ≤ K ∧ 0 < N_d ∧
      0 < Δ ∧ Δ ≤ Real.pi / 2 ∧
      0 < p_tk ∧ 0 < μ_k ∧ 0 < σ_zSq ∧
      0 < lmmseGainMeanSquare τ p_tk μ_k σ_zSq ∧
      lmmseGainMeanSquare τ p_tk μ_k σ_zSq < 1 := by
  refine ⟨200, 10, 10, 200, 6, 20, Real.pi / 18, 1, 200 / 3, 1 / 316, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hξ_pos : 0 < lmmseGainMeanSquare 10 1 (200 / 3) (1 / 316) :=
    lmmseGainMeanSquare_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hξ_lt : lmmseGainMeanSquare 10 1 (200 / 3) (1 / 316) < 1 :=
    lmmseGainMeanSquare_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith, by norm_num, by norm_num, by norm_num, hξ_pos, hξ_lt⟩

end Papers.arxiv_2104_01856

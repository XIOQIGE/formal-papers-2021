module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W Symes, "Error bounds for extended
   source inversion applied to an acoustic transmission inverse problem", arXiv:2110.15494,
   https://arxiv.org/abs/2110.15494, DOI: https://doi.org/10.1088/1361-6420/ac8cac. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15494.NoiseFree
public import Papers.arxiv_2110_15494.Rayleigh

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Noisy Gradient Perturbation and Stationary-Point Slowness Bounds (`arXiv:2110.15494`)

Formalization of the high-`α` `α_max` corollary (`\label{eqn:elimit}`, ll. 858–863) and Section 5
noisy-data analysis (`paper.ltx`, ll. 870–959) of William W.
Symes, *Error Bounds for Extended Source Inversion applied to an Acoustic Transmission Inverse
Problem* (`arXiv:2110.15494`).

## Source correspondence (`paper.ltx`)

- `\label{eqn:elimit}` (ll. 858–863): `exists_alphaMax_uniform_Icc_of_relError_le`,
  `exists_alphaMax_of_relError_le`, disproof `elimit_alphaMax_unnormalized_false`.
- `\label{eqn:defdatanoisy}` (ll. 871–879): `exists_noisy_normalSol_not_mem_waveletSuppSubmodule`,
  `normalSol_not_mem_waveletSuppSubmodule_of_noisy`.
- `\label{eqn:gradlip}` (ll. 910–926): `gradMultFun`, `gradMultLInfty`, `gradMultOp`,
  `deriv_vpmObj_ramp_eq_rayleigh`, `abs_deriv_vpmObj_ramp_sub_le`, `gradlip_symes_bound_false`.
- `\label{thm:mnoise}` (ll. 892–941): `abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy`,
  `abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_mem_Icc`,
  `abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_small_alpha`,
  `abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_small_alpha_Icc`, `mnoise_symes_false`.
- `\label{thm:mnoisecor}` (ll. 943–958): `abs_sub_le_mnoisecor`,
  `abs_sub_le_mnoisecor_small_alpha`, `mnoisecor_symes_false`, `noisyBounds_intendedWitness`.

## Formalization Notes

- ll. 858–863: states `e[m, w_α[m; d]; d] ≤ ½ ε² ‖d‖²` instead of `≤ ½ ε²`
  (`elimit_alphaMax_unnormalized_false`).
- `\label{eqn:gradlip}` (ll. 913–926): omits `r` in `b`, distinct denominators `‖d‖² ≠ ‖d_*‖²`,
  and uses `η(1 + η)` vs `2η` (`gradlip_symes_bound_false`).
- `\label{thm:mnoise}`, `\label{thm:mnoisecor}` (ll. 892–958): omit domain-width dependence in
  `(1 + (4πrα((mMax - mMin) r + μ))²)²` and use `η(1 + η)` / `(1 + η) / (64πr²)` vs
  `2η` / `3√3 / (32πr²)` (`mnoise_symes_false`, `mnoisecor_symes_false`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15494

open MeasureTheory
open scoped ENNReal Topology Interval InnerProductSpace

/-! ### Shared Indicator and Integral Helpers -/

private lemma norm_indicatorConstLp_Icc {a b c : ℝ} (hab : a ≤ b)
    (hμ : (volume : Measure ℝ) (Set.Icc a b) ≠ ∞) :
    ‖indicatorConstLp 2 measurableSet_Icc hμ c‖ = |c| * (b - a) ^ (1 / 2 : ℝ) := by
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Real.norm_eq_abs,
    ENNReal.toReal_ofNat, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma indicatorConstLp_symm_props {mu c : ℝ} (hmu : 0 < mu) (hc : c ≠ 0)
    (hμ : (volume : Measure ℝ) (Set.Icc (-mu) mu) ≠ ∞) :
    let w : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμ c
    ‖w‖ = |c| * (2 * mu) ^ (1 / 2 : ℝ) ∧ w ≠ 0 ∧ w ∈ waveletSuppSubmodule mu := by
  let w : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμ c
  have hnorm : ‖w‖ = |c| * (2 * mu) ^ (1 / 2 : ℝ) := by
    rw [norm_indicatorConstLp_Icc (by linarith) hμ, sub_neg_eq_add, two_mul]
  exact ⟨hnorm, fun h0 ↦ by
    have hw0 : w = 0 := h0; rw [hw0, norm_zero] at hnorm
    exact (mul_pos (abs_pos.mpr hc) (Real.rpow_pos_of_pos (by linarith) _)).ne hnorm,
    mem_waveletSuppSubmodule_indicatorConstLp measurableSet_Icc hμ (Set.Subset.refl _) c⟩

private lemma norm_sq_indicatorConstLp_restrict_Icc {tMin tMax a b c : ℝ}
    (hsub : Set.Icc a b ⊆ Set.Icc tMin tMax) (hab : a ≤ b)
    (hμ : ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) (Set.Icc a b) ≠ ∞) :
    ‖indicatorConstLp 2 measurableSet_Icc hμ c‖ ^ 2 = c ^ 2 * (b - a) := by
  have hsq : ((b - a) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = b - a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hab)]; norm_num
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Real.norm_eq_abs,
    ENNReal.toReal_ofNat, measureReal_def, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr hsub, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    mul_pow, sq_abs, hsq]

private lemma norm_forwardOp_eq_of_fullRecordCondition
    {tMin tMax r mMin mMax lamMax lam m : ℝ}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hm : m ∈ Set.Ioo mMin mMax)
    {w : Lp ℝ 2 (volume : Measure ℝ)} (hw : w ∈ waveletSuppSubmodule lam) :
    ‖forwardOp tMin tMax r m w‖ = (4 * Real.pi * r)⁻¹ * ‖w‖ := by
  have h := norm_restrictedForwardOp_eq_of_fullRecordCondition hrec hr hlam hm ⟨w, hw⟩
  rw [restrictedForwardOp_apply] at h; exact h

private lemma coeFn_forwardOp_indicatorConstLp_symm {tMin tMax r mu m₀ c : ℝ}
    (hμ : (volume : Measure ℝ) (Set.Icc (-mu) mu) ≠ ∞) :
    (forwardOp tMin tMax r m₀ (indicatorConstLp 2 measurableSet_Icc hμ c) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Icc tMin tMax)]
      (Set.Icc (m₀ * r - mu) (m₀ * r + mu)).indicator (fun _ ↦ (4 * Real.pi * r)⁻¹ * c) := by
  have hae : (fun t ↦ (indicatorConstLp 2 measurableSet_Icc hμ c : ℝ → ℝ) (t - m₀ * r)) =ᵐ[
        volume]
      fun t ↦ (Set.Icc (-mu) mu).indicator (fun _ ↦ c) (t - m₀ * r) := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_right (volume : Measure ℝ)
        (-(m₀ * r))).quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμ) (c := c))
  filter_upwards [coeFn_forwardOp tMin tMax r m₀ (indicatorConstLp 2 measurableSet_Icc hμ c),
    ae_restrict_of_ae hae] with t hf hw
  rw [hf, hw]
  by_cases hmem : t - m₀ * r ∈ Set.Icc (-mu) mu
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem
      (⟨by linarith [hmem.1], by linarith [hmem.2]⟩ : t ∈ Set.Icc (m₀ * r - mu) (m₀ * r + mu))]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem
      (fun h ↦ hmem ⟨by linarith [h.1], by linarith [h.2]⟩), mul_zero]

private lemma const_mul_le_intervalIntegral_of_Icc {a b c : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Continuous g) (hpt : ∀ t ∈ Set.Icc a b, c ≤ g t) : c * (b - a) ≤ ∫ t in a..b, g t := by
  have h := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hab
    intervalIntegrable_const (hg.intervalIntegrable a b) hpt
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h

private lemma intervalIntegral_le_const_mul_of_Icc {a b c : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Continuous g) (hpt : ∀ t ∈ Set.Icc a b, g t ≤ c) : ∫ t in a..b, g t ≤ c * (b - a) := by
  have h := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hab
    (hg.intervalIntegrable a b) intervalIntegrable_const hpt
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h

/-! ### 1. High-`α` Penalty Bound and Erratum -/

private lemma relError_normalSol_le_half {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d ≤ 1 / 2 := by
  have h1 : relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d ≤
      extObj tMin tMax r (multOp a) alpha m (normalSol tMin tMax r a alpha m d) d := by
    rw [extObj_def]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg alpha) (extPenalty_nonneg _ _ d))
  refine (h1.trans (extObj_normalSol_le hr a alpha m 0 hd)).trans_eq ?_
  rw [extObj_def, relError_def, extPenalty_def, map_zero, map_zero, zero_sub, norm_neg, norm_zero]
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  field_simp [hd_pos.ne']; ring

private lemma continuous_forwardOp_apply (tMin tMax r : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    Continuous fun m : ℝ ↦ forwardOp tMin tMax r m w := by
  let op := (4 * Real.pi * r)⁻¹ •
    LpToLpRestrictCLM ℝ ℝ ℝ (volume : Measure ℝ) 2 (Set.Icc tMin tMax)
  rw [show (fun m : ℝ ↦ forwardOp tMin tMax r m w) =
      fun m : ℝ ↦ op (Measure.translateLp (volume : Measure ℝ) 2 (-(m * r)) w) from
    funext fun m ↦ by rw [forwardOp_def]; rfl]
  exact op.continuous.comp ((Measure.continuous_translateLp (by norm_num) w).comp
    (continuous_id.mul continuous_const).neg)

private lemma continuous_relError_normalSol_slowness (tMin tMax r : ℝ)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    Continuous fun m : ℝ ↦ relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d := by
  have hF : Continuous fun m : ℝ ↦
      forwardOp tMin tMax r m (normalSol tMin tMax r a alpha m d) := by
    rw [continuous_iff_continuousAt]; intro m₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hu₁ := (tendsto_iff_norm_sub_tendsto_zero.mp
      ((continuous_normalSol_slowness tMin tMax r a alpha d).continuousAt
        (x := m₀))).const_mul |(4 * Real.pi * r)⁻¹|
    have hu₂ := tendsto_iff_norm_sub_tendsto_zero.mp
      ((continuous_forwardOp_apply tMin tMax r
        (normalSol tMin tMax r a alpha m₀ d)).continuousAt (x := m₀))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero, add_zero] using hu₁.add hu₂)
    rw [← sub_add_sub_cancel _
      (forwardOp tMin tMax r m (normalSol tMin tMax r a alpha m₀ d))]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [← map_sub]; exact norm_forwardOp_apply_le _ _ _ _ _
  simp_rw [relError_def]
  exact (((hF.sub continuous_const).norm.pow 2).const_mul (1 / 2)).div_const (‖d‖ ^ 2)

private lemma relError_normalSol_mono_of_abs_le {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0)
    {alpha₁ alpha₂ : ℝ} (hα : |alpha₁| ≤ |alpha₂|) :
    relError tMin tMax r m (normalSol tMin tMax r a alpha₁ m d) d ≤
      relError tMin tMax r m (normalSol tMin tMax r a alpha₂ m d) d := by
  rw [relError_normalSol_eq hr a alpha₁ m hd, relError_normalSol_eq hr a alpha₂ m hd]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [intervalIntegral.integral_of_le (tMin_lt_tMax_of_data_ne_zero hd).le,
    intervalIntegral.integral_of_le (tMin_lt_tMax_of_data_ne_zero hd).le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  refine integral_mono_ae (integrableOn_relError_normalSol tMin tMax r a alpha₁ m d)
    (integrableOn_relError_normalSol tMin tMax r a alpha₂ m d)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  let y₁ := 4 * Real.pi * r * alpha₁ * a (t - m * r)
  let y₂ := 4 * Real.pi * r * alpha₂ * a (t - m * r)
  have hy_sq : y₁ ^ 2 ≤ y₂ ^ 2 := sq_le_sq.mpr (by
    dsimp only [y₁, y₂]; simp only [abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi * r)]
    gcongr)
  have hrat : y₁ ^ 2 / (1 + y₁ ^ 2) ≤ y₂ ^ 2 / (1 + y₂ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact mul_le_mul_of_nonneg_right (by
    simpa only [div_pow, ← pow_mul] using
      pow_le_pow_left₀ (by positivity : 0 ≤ y₁ ^ 2 / (1 + y₁ ^ 2)) hrat 2) (sq_nonneg _)

/-- Uniform high-`α` penalty bound over `m ∈ [mMin, mMax]`: for any `r > 0`, `a ≠ 0` a.e.,
`d ≠ 0`, and `ε ∈ [0, 1)`, there exists `α_max` such that `e[m, w_α[m; d]; d] ≤ (1/2) ε²`
implies `α ≤ α_max` for all `m ∈ [mMin, mMax]`. -/
theorem exists_alphaMax_uniform_Icc_of_relError_le {tMin tMax r mMin mMax : ℝ} (hr : 0 < r)
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} (ha_nz : ∀ᵐ u ∂volume, a u ≠ 0)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0)
    {eps : ℝ} (hε0 : 0 ≤ eps) (hε1 : eps < 1) :
    ∃ alphaMax : ℝ, ∀ m ∈ Set.Icc mMin mMax, ∀ alpha : ℝ,
      relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d ≤ (1 / 2) * eps ^ 2 →
        alpha ≤ alphaMax := by
  let f : ℝ → ℝ → ℝ := fun alpha m ↦
    relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d
  let eta : ℝ := ((1 / 2) * eps ^ 2 + 1 / 2) / 2
  have heta_lt : eta < 1 / 2 := by dsimp only [eta]; nlinarith
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun n : ℕ ↦ {m : ℝ | eta < f n m})
    (fun n ↦ isOpen_lt continuous_const
      (continuous_relError_normalSol_slowness tMin tMax r a n d))
    (fun m _ ↦ by
      obtain ⟨A, hA⟩ := Filter.eventually_atTop.1
        ((tendsto_order.1 (tendsto_relError_normalSol_atTop hr ha_nz m hd)).1 eta heta_lt)
      obtain ⟨n, hn⟩ := exists_nat_ge A
      exact Set.mem_iUnion.2 ⟨n, hA (n : ℝ) hn⟩)
  let N : ℕ := s.sup id
  refine ⟨(N : ℝ), fun m hm alpha hrel ↦ ?_⟩
  obtain ⟨n, hn_s, hn_mem⟩ := Set.mem_iUnion₂.1 (hs hm)
  have hN_gt : eta < f (N : ℝ) m := hn_mem.trans_le (relError_normalSol_mono_of_abs_le hr a m hd
    (by
      have := Nat.cast_le (α := ℝ).2 (Finset.le_sup (f := id) hn_s)
      rwa [abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (Nat.cast_nonneg N)]))
  by_contra hlt
  have hN_abs : |(N : ℝ)| ≤ |alpha| := by
    rw [abs_of_nonneg (Nat.cast_nonneg N),
      abs_of_pos ((Nat.cast_nonneg N).trans_lt (not_le.1 hlt))]
    exact (not_le.1 hlt).le
  have h_le : f (N : ℝ) m ≤ (1 / 2) * eps ^ 2 :=
    (relError_normalSol_mono_of_abs_le hr a m hd hN_abs).trans hrel
  dsimp only [eta] at hN_gt h_le; nlinarith

/-- Pointwise high-`α` penalty bound: for any `r > 0`, `a ≠ 0` a.e.,
`d ≠ 0`, `m : ℝ`, and `ε ∈ [0, 1)`, there exists `α_max` such that `e[m, w_α[m; d]; d] ≤ (1/2) ε²`
implies `α ≤ α_max`. -/
theorem exists_alphaMax_of_relError_le {tMin tMax r : ℝ} (hr : 0 < r)
    {a : Lp ℝ ⊤ (volume : Measure ℝ)} (ha_nz : ∀ᵐ u ∂volume, a u ≠ 0) (m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0)
    {eps : ℝ} (hε0 : 0 ≤ eps) (hε1 : eps < 1) :
    ∃ alphaMax : ℝ, ∀ alpha : ℝ,
      relError tMin tMax r m (normalSol tMin tMax r a alpha m d) d ≤ (1 / 2) * eps ^ 2 →
        alpha ≤ alphaMax := by
  obtain ⟨alphaMax, hmax⟩ := exists_alphaMax_uniform_Icc_of_relError_le
    (mMin := m) (mMax := m) hr ha_nz hd hε0 hε1
  exact ⟨alphaMax, hmax m (Set.left_mem_Icc.2 le_rfl)⟩

/-- Compiling erratum disproof for the unnormalized `α_max` implication following
`\label{eqn:elimit}`: since `e[m, w_α[m; d]; d] ≤ 1/2` holds unconditionally, the unnormalized
condition `e[m, w_α[m; d]; d] ≤ (1/2) ε² ‖d‖²` holds for every `α : ℝ` whenever `ε ‖d‖ ≥ 1`. -/
theorem elimit_alphaMax_unnormalized_false :
    ¬ ∀ (tMin tMax r mMin mMax lamMax lam mStar m eps : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ)),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → lam ∈ Set.Ioc 0 lamMax → mStar ∈ Set.Ioo mMin mMax →
        m ∈ Set.Ioo mMin mMax → 0 < eps → eps < 1 →
        wStar ∈ waveletSuppSubmodule lam → wStar ≠ 0 →
        let tau := tauCutoff tMin tMax r mMin mMax
        let d := forwardOp tMin tMax r mStar wStar
        ∃ alphaMax : ℝ, ∀ alpha : ℝ,
          relError tMin tMax r m (normalSol tMin tMax r (rampLInfty tau) alpha m d) d ≤
            (1 / 2) * eps ^ 2 * ‖d‖ ^ 2 →
            alpha ≤ alphaMax := by
  intro hclaim
  have hμw : (volume : Measure ℝ) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ≠ ∞ := by
    simp [Real.volume_Icc]
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (40 : ℝ)
  obtain ⟨hw_norm, hw_ne, hw_mem0⟩ := indicatorConstLp_symm_props
    (mu := 1 / 2) (c := 40) (by norm_num) (by norm_num) hμw
  have hw_mem := waveletSuppSubmodule_mono (by norm_num : (1 / 2 : ℝ) ≤ 1) hw_mem0
  have hrec : FullRecordCondition (-2) 6 1 1 5 1 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  let d := forwardOp (-2) 6 1 2 wStar
  have hd_gt : (2 : ℝ) < ‖d‖ := by
    have hinv : (1 / 16 : ℝ) < (4 * Real.pi)⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ (by positivity) (by linarith [Real.pi_lt_four])
    rw [norm_forwardOp_eq_of_fullRecordCondition hrec (by norm_num)
      ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩ hw_mem, hw_norm]
    norm_num at *; linarith
  have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hd_gt; linarith
  obtain ⟨alphaMax, hmax⟩ := hclaim (-2) 6 1 1 5 1 1 2 2 (1 / 2) wStar hrec
    (by norm_num) (by norm_num) ⟨by norm_num, le_rfl⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) hw_mem hw_ne
  let tau := tauCutoff (-2) 6 1 1 5
  have hrel_le : relError (-2) 6 1 2
      (normalSol (-2) 6 1 (rampLInfty tau) (max alphaMax 0 + 1) 2 d) d ≤
      (1 / 2) * (1 / 2 : ℝ) ^ 2 * ‖d‖ ^ 2 :=
    (relError_normalSol_le_half (by norm_num) (rampLInfty tau) _ 2 hd_ne).trans
      (by nlinarith [show (4 : ℝ) ≤ ‖d‖ ^ 2 by nlinarith])
  linarith [hmax (max alphaMax 0 + 1) hrel_le, le_max_left alphaMax 0]

/-! ### 2. Noisy Data Setup and Generic Support Failure -/

private lemma exists_small_outside_normalSol_witness
    {tMin tMax r mMin mMax lamMax lam m alpha : ℝ} (a : Lp ℝ ⊤ (volume : Measure ℝ))
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam_pos : 0 < lam) (hlam_max : lam ≤ lamMax)
    (hm : m ∈ Set.Ioo mMin mMax) {B : ℝ} (hB : 0 < B) :
    ∃ n₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)),
      n₀ ≠ 0 ∧ ‖n₀‖ ≤ B ∧ normalSol tMin tMax r a alpha m n₀ ∉ waveletSuppSubmodule lam := by
  have hm_lt : m * r < mMax * r := mul_lt_mul_of_pos_right hm.2 hr
  have hmin_lt : mMin * r < m * r := mul_lt_mul_of_pos_right hm.1 hr
  have hrec_le := (fullRecordCondition_iff_le (by linarith)).1 hrec
  let a₀ : ℝ := lam + (tMax - m * r - lam) / 3
  let b₀ : ℝ := lam + 2 * (tMax - m * r - lam) / 3
  have ha₀_gt : lam < a₀ := by dsimp only [a₀]; linarith
  have hab_lt : a₀ < b₀ := by dsimp only [a₀, b₀]; linarith
  have hb₀_lt : b₀ < tMax - m * r := by dsimp only [b₀]; linarith
  have hsub_shift : Set.Icc a₀ b₀ ⊆ Set.Icc (tMin - m * r) (tMax - m * r) :=
    Set.Icc_subset_Icc (by linarith) hb₀_lt.le
  have hsub_data : Set.Icc (a₀ + m * r) (b₀ + m * r) ⊆ Set.Icc tMin tMax :=
    Set.Icc_subset_Icc (by linarith [(hsub_shift ⟨le_rfl, hab_lt.le⟩).1]) (by linarith)
  have hμu : (volume : Measure ℝ) (Set.Icc a₀ b₀) ≠ ∞ := by simp [Real.volume_Icc]
  let c₀ : ℝ := B / (2 * (4 * Real.pi * r)⁻¹ * (b₀ - a₀) ^ (1 / 2 : ℝ))
  have hc₀_pos : 0 < c₀ := by
    have := Real.rpow_pos_of_pos (sub_pos.mpr hab_lt) (1 / 2 : ℝ); dsimp only [c₀]; positivity
  let u : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμu c₀
  let n₀ := forwardOp tMin tMax r m u
  have hn₀_norm_le : ‖n₀‖ ≤ B := by
    have h1 := norm_forwardOp_apply_le tMin tMax r m u
    rw [abs_of_pos (by positivity), norm_indicatorConstLp_Icc hab_lt.le hμu,
      abs_of_pos hc₀_pos] at h1
    have heq : (4 * Real.pi * r)⁻¹ * (c₀ * (b₀ - a₀) ^ (1 / 2 : ℝ)) = B / 2 := by
      have := Real.rpow_pos_of_pos (sub_pos.mpr hab_lt) (1 / 2 : ℝ)
      dsimp only [c₀]; field_simp
    linarith
  have hw₀_pos_ae : ∀ᵐ t ∂volume.restrict (Set.Icc a₀ b₀),
      0 < (normalSol tMin tMax r a alpha m n₀ : ℝ → ℝ) t := by
    have hu_shift : ∀ᵐ t ∂volume,
        u (t + m * r - m * r) = (Set.Icc a₀ b₀).indicator (fun _ ↦ c₀) t := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμu)
        (c := c₀)] with t ht; simpa only [add_sub_cancel_right] using ht
    have hn₀_shift : ∀ᵐ t ∂volume, t + m * r ∈ Set.Icc tMin tMax →
        (n₀ : ℝ → ℝ) (t + m * r) = (4 * Real.pi * r)⁻¹ * u (t + m * r - m * r) :=
      (measurePreserving_add_right (volume : Measure ℝ)
        (m * r)).quasiMeasurePreserving.tendsto_ae.eventually
        ((ae_restrict_iff' measurableSet_Icc).mp (coeFn_forwardOp tMin tMax r m u))
    filter_upwards [ae_restrict_of_ae (coeFn_normalSol (tMin := tMin) (tMax := tMax) hr a alpha m
        n₀),
      ae_restrict_of_ae hn₀_shift, ae_restrict_of_ae hu_shift,
      ae_restrict_mem measurableSet_Icc] with t hsol hn_s hu_s ht
    rw [hsol, ite_eq_left_iff.mpr (fun hnot ↦ absurd (hsub_shift ht) hnot),
      hn_s (hsub_data ⟨by linarith [ht.1], by linarith [ht.2]⟩), hu_s, Set.indicator_of_mem ht]
    have hden : 0 < (4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a t ^ 2 :=
      add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    positivity
  have hw₀_not_mem : normalSol tMin tMax r a alpha m n₀ ∉ waveletSuppSubmodule lam := by
    intro hmem; rw [mem_waveletSuppSubmodule_iff] at hmem
    have hfalse : ∀ᵐ t ∂volume.restrict (Set.Icc a₀ b₀), False := by
      filter_upwards [hw₀_pos_ae, ae_restrict_of_ae hmem,
        ae_restrict_mem measurableSet_Icc] with t hpos h0 ht
      exact hpos.ne' (h0 fun hlam ↦ by linarith [ht.1, hlam.2, ha₀_gt])
    have hvol0 : (volume : Measure ℝ) (Set.Icc a₀ b₀) = 0 := by
      rw [← Measure.restrict_apply_univ]
      exact measure_mono_null (fun _ _ ↦ not_false) (ae_iff.mp hfalse)
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol0; linarith
  exact ⟨n₀, fun h0 ↦ hw₀_not_mem (by rw [h0, normalSol_zero]; exact
    (waveletSuppSubmodule lam).zero_mem), hn₀_norm_le, hw₀_not_mem⟩

/-- Generic failure of wavelet support containment for noisy data:
for any valid noise-free trace `d_* = F[m_*] w_*` with `w_* ≠ 0`, there exist arbitrarily small
nonzero noise traces `n` (`‖n‖ < ‖d_*‖`) such that `w_α[m; d_* + n] ∉ W_λ`. -/
theorem exists_noisy_normalSol_not_mem_waveletSuppSubmodule
    {tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ}
    (a : Lp ℝ ⊤ (volume : Measure ℝ))
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : 0 < mu) (hlam_gt : mu < lam) (hlam_max : lam ≤ lamMax)
    (hmStar : mStar ∈ Set.Ioo mMin mMax) (hm : m ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hdStar : dStar = forwardOp tMin tMax r mStar wStar) :
    ∃ n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)),
      n ≠ 0 ∧ ‖n‖ < ‖dStar‖ ∧
      normalSol tMin tMax r a alpha m (dStar + n) ∉ waveletSuppSubmodule lam := by
  have hd_pos : 0 < ‖dStar‖ := by
    rw [hdStar, norm_forwardOp_eq_of_fullRecordCondition hrec hr
      ⟨hmu, hlam_gt.le.trans hlam_max⟩ hmStar hwStar]
    exact mul_pos (inv_pos.mpr (by positivity)) (norm_pos_iff.mpr hwStar_ne)
  obtain ⟨n₀, hn₀_ne, hn₀_le, hw₀_not_mem⟩ := exists_small_outside_normalSol_witness
    a hrec hr (hmu.trans hlam_gt) hlam_max hm (half_pos (half_pos hd_pos))
  by_cases h1 : normalSol tMin tMax r a alpha m (dStar + n₀) ∈ waveletSuppSubmodule lam
  · refine ⟨(2 : ℝ) • n₀, smul_ne_zero two_ne_zero hn₀_ne, ?_, fun h2 ↦ ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    · have hsub := (waveletSuppSubmodule lam).sub_mem h2 h1
      rw [show normalSol tMin tMax r a alpha m (dStar + (2 : ℝ) • n₀) -
          normalSol tMin tMax r a alpha m (dStar + n₀) = normalSol tMin tMax r a alpha m n₀ by
        rw [normalSol_add, normalSol_add, normalSol_smul]; module] at hsub
      exact hw₀_not_mem hsub
  · exact ⟨n₀, hn₀_ne, by linarith, h1⟩

/-- Concrete instance on the paper's domain showing `d = F[m_*] w_* + n` with `0 < ‖n‖ < ‖d_*‖`
need not yield `w_α[m; d] ∈ W_λ` for the ramp annihilator. -/
theorem normalSol_not_mem_waveletSuppSubmodule_of_noisy :
    ∃ (tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ)
      (wStar : Lp ℝ 2 (volume : Measure ℝ))
      (n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
      FullRecordCondition tMin tMax r mMin mMax lamMax ∧
      0 < r ∧ 0 < mMin ∧ mStar ∈ Set.Ioo mMin mMax ∧ m ∈ Set.Ioo mMin mMax ∧
      0 < mu ∧ mu < lam ∧ lam ≤ lamMax ∧
      wStar ∈ waveletSuppSubmodule mu ∧ wStar ≠ 0 ∧ 0 < alpha ∧
      n ≠ 0 ∧ ‖n‖ < ‖forwardOp tMin tMax r mStar wStar‖ ∧
      normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m
        (forwardOp tMin tMax r mStar wStar + n) ∉ waveletSuppSubmodule lam := by
  have hμw : (volume : Measure ℝ) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ≠ ∞ := by
    simp [Real.volume_Icc]
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ)
  obtain ⟨_, hw_ne, hw_mem⟩ := indicatorConstLp_symm_props
    (mu := 1 / 2) (c := 1) (by norm_num) (by norm_num) hμw
  have hrec : FullRecordCondition (-5) 10 1 1 5 2 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  obtain ⟨n, hn_ne, hn_lt, hnot⟩ := exists_noisy_normalSol_not_mem_waveletSuppSubmodule
    (tMin := -5) (tMax := 10) (r := 1) (mMin := 1) (mMax := 5) (lamMax := 2)
    (lam := 1) (mu := 1 / 2) (mStar := 2) (m := 2) (alpha := 1)
    (rampLInfty (tauCutoff (-5) 10 1 1 5)) hrec (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hw_mem hw_ne rfl
  exact ⟨-5, 10, 1, 1, 5, 2, 1, 1 / 2, 2, 2, 1, wStar, n,
    hrec, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, hw_mem, hw_ne, by norm_num, hn_ne, hn_lt, hnot⟩

/-! ### 3. Rayleigh Gradient Perturbation and Disproof -/

/-- Gradient multiplier function `b(t; m, α) = -r (4πrα)² (t - mr) / (1 + (4πrα (t - mr))²)²`
(including the chain-rule factor `r` omitted in `\label{eqn:gradlip}`). -/
def gradMultFun (r alpha m t : ℝ) : ℝ :=
  -r * (4 * Real.pi * r * alpha) ^ 2 * (t - m * r) /
    (1 + (4 * Real.pi * r * alpha * (t - m * r)) ^ 2) ^ 2

theorem gradMultFun_def (r alpha m t : ℝ) :
    gradMultFun r alpha m t =
      -r * (4 * Real.pi * r * alpha) ^ 2 * (t - m * r) /
        (1 + (4 * Real.pi * r * alpha * (t - m * r)) ^ 2) ^ 2 := by rfl

private lemma abs_gradMultFun_le_abs (r alpha m t : ℝ) :
    |gradMultFun r alpha m t| ≤ (3 * Real.sqrt 3 / 16) * |r| * (4 * Real.pi * |r| * |alpha|) := by
  let y : ℝ := 4 * Real.pi * r * alpha * (t - m * r)
  have hid : gradMultFun r alpha m t =
      (-r * (4 * Real.pi * r * alpha)) * (y / (1 + y ^ 2) ^ 2) := by
    rw [gradMultFun_def]; dsimp only [y]; ring
  have hfac : |-r * (4 * Real.pi * r * alpha)| = |r| * (4 * Real.pi * |r| * |alpha|) := by
    simp only [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  rw [hid, abs_mul, hfac, abs_div, abs_of_pos (by positivity : 0 < (1 + y ^ 2) ^ 2)]
  calc |r| * (4 * Real.pi * |r| * |alpha|) * (|y| / (1 + y ^ 2) ^ 2) ≤
        |r| * (4 * Real.pi * |r| * |alpha|) * (3 * Real.sqrt 3 / 16) :=
      mul_le_mul_of_nonneg_left (abs_div_one_add_sq_sq_le y) (by positivity)
    _ = (3 * Real.sqrt 3 / 16) * |r| * (4 * Real.pi * |r| * |alpha|) := by ring

/-- Sharp uniform bound `|gradMultFun r alpha m t| ≤ (3√3 / 16) r (4πr |α|)` for `0 ≤ r`. -/
theorem abs_gradMultFun_le {r : ℝ} (hr : 0 ≤ r) (alpha m t : ℝ) :
    |gradMultFun r alpha m t| ≤ (3 * Real.sqrt 3 / 16) * r * (4 * Real.pi * r * |alpha|) := by
  simpa only [abs_of_nonneg hr] using abs_gradMultFun_le_abs r alpha m t

private lemma continuous_gradMultFun (r alpha m : ℝ) : Continuous (gradMultFun r alpha m) := by
  rw [show gradMultFun r alpha m = fun t ↦ -r * (4 * Real.pi * r * alpha) ^ 2 * (t - m * r) /
      (1 + (4 * Real.pi * r * alpha * (t - m * r)) ^ 2) ^ 2 from
    funext (gradMultFun_def r alpha m)]
  have hlin : Continuous fun t : ℝ ↦ t - m * r := continuous_id.sub continuous_const
  exact (continuous_const.mul hlin).div
    ((continuous_const.add ((continuous_const.mul hlin).pow 2)).pow 2) fun _ ↦ by positivity

/-- `gradMultFun r alpha m` belongs to `L∞([tMin, tMax])`. -/
theorem memLp_gradMultFun (tMin tMax r alpha m : ℝ) :
    MemLp (gradMultFun r alpha m) ⊤ ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) := by
  refine memLp_top_of_bound (continuous_gradMultFun r alpha m).aestronglyMeasurable
    ((3 * Real.sqrt 3 / 16) * |r| * (4 * Real.pi * |r| * |alpha|))
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_gradMultFun_le_abs r alpha m t

/-- The gradient multiplier `gradMultFun r alpha m` as an element of `L∞([tMin, tMax])`. -/
def gradMultLInfty (tMin tMax r alpha m : ℝ) :
    Lp ℝ ⊤ ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) :=
  (memLp_gradMultFun tMin tMax r alpha m).toLp (gradMultFun r alpha m)

theorem gradMultLInfty_def (tMin tMax r alpha m : ℝ) :
    gradMultLInfty tMin tMax r alpha m =
      (memLp_gradMultFun tMin tMax r alpha m).toLp (gradMultFun r alpha m) := by rfl

theorem coeFn_gradMultLInfty (tMin tMax r alpha m : ℝ) :
    (gradMultLInfty tMin tMax r alpha m : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc tMin tMax)]
      gradMultFun r alpha m :=
  (memLp_gradMultFun tMin tMax r alpha m).coeFn_toLp

/-- Symmetric multiplication operator `B` by `gradMultFun r alpha m` on `D = L²([tMin, tMax])`. -/
def gradMultOp (tMin tMax r alpha m : ℝ) :
    Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL
    ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) ⊤ 2 2
    (gradMultLInfty tMin tMax r alpha m)

theorem gradMultOp_def (tMin tMax r alpha m : ℝ) :
    gradMultOp tMin tMax r alpha m =
      (ContinuousLinearMap.mul ℝ ℝ).holderL
        ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) ⊤ 2 2
        (gradMultLInfty tMin tMax r alpha m) := by rfl

theorem coeFn_gradMultOp (tMin tMax r alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    (gradMultOp tMin tMax r alpha m d : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc tMin tMax)]
      fun t ↦ gradMultFun r alpha m t * d t := by
  have h1 : (gradMultOp tMin tMax r alpha m d : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Icc tMin tMax)]
      fun t ↦ (gradMultLInfty tMin tMax r alpha m : ℝ → ℝ) t * d t := by
    simpa only [gradMultOp_def, ContinuousLinearMap.holderL_apply_apply,
      ContinuousLinearMap.mul_apply'] using
      (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
        (gradMultLInfty tMin tMax r alpha m) d
  filter_upwards [h1, coeFn_gradMultLInfty tMin tMax r alpha m] with t ht hg
  rw [ht, hg]

/-- Symmetry of `gradMultOp` with respect to the `L²([tMin, tMax])` inner product. -/
theorem inner_gradMultOp_left_eq_right (tMin tMax r alpha m : ℝ)
    (u v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    ⟪gradMultOp tMin tMax r alpha m u, v⟫_ℝ = ⟪u, gradMultOp tMin tMax r alpha m v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_gradMultOp tMin tMax r alpha m u,
    coeFn_gradMultOp tMin tMax r alpha m v] with t hu hv
  simp only [RCLike.inner_apply, conj_trivial, hu, hv]; ring

@[simp]
theorem adjoint_gradMultOp (tMin tMax r alpha m : ℝ) :
    ContinuousLinearMap.adjoint (gradMultOp tMin tMax r alpha m) =
      gradMultOp tMin tMax r alpha m :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v ↦
    inner_gradMultOp_left_eq_right tMin tMax r alpha m u v).symm

/-- Quadratic-form integral representation of `⟪d, gradMultOp tMin tMax r alpha m d⟫_ℝ`. -/
theorem inner_gradMultOp_self (tMin tMax r alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    ⟪d, gradMultOp tMin tMax r alpha m d⟫_ℝ =
      ∫ t in Set.Icc tMin tMax, gradMultFun r alpha m t * d t ^ 2 := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_gradMultOp tMin tMax r alpha m d] with t ht
  simp only [RCLike.inner_apply, conj_trivial, ht]; ring

/-- Quadratic-form norm bound `|⟪d, gradMultOp tMin tMax r alpha m d⟫_ℝ| ≤ M ‖d‖²` for `0 ≤ r`. -/
theorem abs_inner_gradMultOp_self_le {tMin tMax r : ℝ} (hr : 0 ≤ r) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    |⟪d, gradMultOp tMin tMax r alpha m d⟫_ℝ| ≤
      (3 * Real.sqrt 3 / 16) * r * (4 * Real.pi * r * |alpha|) * ‖d‖ ^ 2 := by
  let M : ℝ := (3 * Real.sqrt 3 / 16) * r * (4 * Real.pi * r * |alpha|)
  have hint_d : IntegrableOn (fun t ↦ d t ^ 2) (Set.Icc tMin tMax) volume :=
    ((Lp.memLp d).integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Filter.Eventually.of_forall fun t ↦ by simp [Real.norm_eq_abs])
  have hint_prod : IntegrableOn (fun t ↦ gradMultFun r alpha m t * d t ^ 2)
      (Set.Icc tMin tMax) volume :=
    hint_d.bdd_mul (c := M) (continuous_gradMultFun r alpha m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; exact abs_gradMultFun_le hr alpha m t)
  have hd_norm : ∫ t in Set.Icc tMin tMax, d t ^ 2 = ‖d‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq d]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by simp [Real.norm_eq_abs])
  rw [inner_gradMultOp_self, ← Real.norm_eq_abs]
  calc ‖∫ t in Set.Icc tMin tMax, gradMultFun r alpha m t * d t ^ 2‖ ≤
        ∫ t in Set.Icc tMin tMax, ‖gradMultFun r alpha m t * d t ^ 2‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Icc tMin tMax, M * d t ^ 2 := by
      refine integral_mono_ae hint_prod.norm (hint_d.const_mul M)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (d t))]
      exact mul_le_mul_of_nonneg_right (abs_gradMultFun_le hr alpha m t) (sq_nonneg _)
    _ = M * ‖d‖ ^ 2 := by rw [integral_const_mul, hd_norm]

/-- Exact Rayleigh-quotient formula for `d/dm \tilde{J}_α[m; d]` on `m ∈ [mMin, mMax]` for any
nonzero data trace `d`:
`d/dm \tilde{J}_α[m; d] = ⟪d, gradMultOp tMin tMax r alpha m d⟫_ℝ / ‖d‖²`. -/
theorem deriv_vpmObj_ramp_eq_rayleigh {tMin tMax r mMin mMax alpha m : ℝ}
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    deriv (fun m' ↦
      vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m =
      ⟪d, gradMultOp tMin tMax r alpha m d⟫_ℝ / ‖d‖ ^ 2 := by
  let tau := tauCutoff tMin tMax r mMin mMax
  rw [(hasDerivAt_vpmObj hr (memW1InftyLoc_rampLInfty tau) alpha m hd).deriv,
    inner_gradMultOp_self, intervalIntegral.integral_of_le (tMin_lt_tMax_of_data_ne_zero hd).le,
    ← integral_Icc_eq_integral_Ioc, div_mul_eq_mul_div, ← integral_const_mul]
  congr 1; refine integral_congr_ae ?_
  have ha_shift :
      ∀ᵐ t ∂volume, (rampLInfty tau : ℝ → ℝ) (t - m * r) = rampFun tau (t - m * r) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ)
        (-(m * r))).quasiMeasurePreserving.tendsto_ae.eventually (coeFn_rampLInfty tau)
  have hne_pm : ∀ᵐ t ∂volume, t ∉ ({m * r - tau, m * r + tau} : Set ℝ) := by
    rw [ae_iff]; exact measure_mono_null (fun _ h ↦ not_not.mp h)
      ((by simp : ({m * r - tau, m * r + tau} : Set ℝ).Finite).measure_zero volume)
  filter_upwards [ae_restrict_of_ae ha_shift, ae_restrict_of_ae hne_pm,
    ae_restrict_mem measurableSet_Icc] with t ha_eq hne ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  have habs_le : |t - m * r| ≤ tau := abs_le.2 (Icc_shift_subset_neg_tauCutoff_tauCutoff hm
    ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hlt : |t - m * r| < tau := lt_of_le_of_ne habs_le fun heq ↦ by
    rcases (abs_eq (tauCutoff_nonneg tMin tMax r mMin mMax)).1 heq with h1 | h2
    · exact hne.2 (by linarith)
    · exact hne.1 (by linarith)
  have hmul : rampFun tau (t - m * r) * rampDerivFun tau (t - m * r) = t - m * r := by
    rw [rampFun_mul_rampDerivFun, ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]
  have hsq : rampFun tau (t - m * r) ^ 2 = (t - m * r) ^ 2 := by
    rw [rampFun_eq_abs_of_abs_le habs_le, sq_abs]
  rw [ha_eq, hmul, show (4 * Real.pi * r * alpha * rampFun tau (t - m * r)) ^ 2 =
    (4 * Real.pi * r * alpha) ^ 2 * rampFun tau (t - m * r) ^ 2 by ring, hsq, gradMultFun_def]
  ring

/-- Repaired gradient perturbation bound: for `0 < r`, `0 ≤ α`,
`m ∈ [mMin, mMax]`, `d_* ≠ 0`, `‖n‖ < ‖d_*‖`, and `d = d_* + n`,
`|d/dm \tilde{J}_α[m; d] - d/dm \tilde{J}_α[m; d_*]| ≤ (3√3 / 8) r (4πrα) (‖n‖ / ‖d_*‖)`. -/
theorem abs_deriv_vpmObj_ramp_sub_le {tMin tMax r mMin mMax alpha m : ℝ}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hr : 0 < r) (halpha : 0 ≤ alpha) (hm : m ∈ Set.Icc mMin mMax)
    (hdStar : dStar ≠ 0) (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) :
    |deriv (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m -
      deriv (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m'
          dStar) m| ≤
      (3 * Real.sqrt 3 / 8) * r * (4 * Real.pi * r * alpha) * (‖n‖ / ‖dStar‖) := by
  have hd_ne : dStar + n ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at hη; exact lt_irrefl _ hη
  rw [hd, deriv_vpmObj_ramp_eq_rayleigh hr hm hd_ne, deriv_vpmObj_ramp_eq_rayleigh hr hm hdStar]
  let M : ℝ := (3 * Real.sqrt 3 / 16) * r * (4 * Real.pi * r * alpha)
  have hray := abs_rayleigh_sub_rayleigh_le (gradMultOp tMin tMax r alpha m)
    (fun x y ↦ (inner_gradMultOp_left_eq_right tMin tMax r alpha m x y).symm)
    (M := M) (fun x hx ↦ ?_) hdStar hη
  · refine hray.trans_eq ?_; dsimp only [M]; ring
  · have h := abs_inner_gradMultOp_self_le hr.le alpha m x
    rwa [hx, one_pow, mul_one, abs_of_nonneg halpha] at h

private lemma inner_gradMultOp_of_ae_indicator_sq {tMin tMax r alpha m a₁ b₁ a₂ b₂ k₁ k₂ : ℝ}
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)))
    (hsub₁ : Set.Icc a₁ b₁ ⊆ Set.Icc tMin tMax) (hab₁ : a₁ ≤ b₁)
    (hsub₂ : Set.Icc a₂ b₂ ⊆ Set.Icc tMin tMax) (hab₂ : a₂ ≤ b₂)
    (hd : ∀ᵐ t ∂volume.restrict (Set.Icc tMin tMax),
      (d : ℝ → ℝ) t ^ 2 =
        (Set.Icc a₁ b₁).indicator (fun _ ↦ k₁) t + (Set.Icc a₂ b₂).indicator (fun _ ↦ k₂) t) :
    ⟪d, gradMultOp tMin tMax r alpha m d⟫_ℝ =
      k₁ * (∫ t in a₁..b₁, gradMultFun r alpha m t) +
        k₂ * (∫ t in a₂..b₂, gradMultFun r alpha m t) := by
  rw [inner_gradMultOp_self, ← integral_indicator measurableSet_Icc]
  let f₁ : ℝ → ℝ := (Set.Icc a₁ b₁).indicator (fun t ↦ k₁ * gradMultFun r alpha m t)
  let f₂ : ℝ → ℝ := (Set.Icc a₂ b₂).indicator (fun t ↦ k₂ * gradMultFun r alpha m t)
  have hae : (Set.Icc tMin tMax).indicator
      (fun t ↦ gradMultFun r alpha m t * (d : ℝ → ℝ) t ^ 2) =ᵐ[volume] fun t ↦ f₁ t + f₂ t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd] with t ht
    by_cases htm : t ∈ Set.Icc tMin tMax
    · rw [Set.indicator_of_mem htm, ht htm]; dsimp only [f₁, f₂]
      by_cases h1 : t ∈ Set.Icc a₁ b₁ <;> by_cases h2 : t ∈ Set.Icc a₂ b₂ <;>
        simp [h1, h2] <;> ring
    · have h1 : t ∉ Set.Icc a₁ b₁ := fun h ↦ htm (hsub₁ h)
      have h2 : t ∉ Set.Icc a₂ b₂ := fun h ↦ htm (hsub₂ h)
      simp [htm, f₁, f₂, h1, h2]
  have hint_fn : ∀ k a b : ℝ,
      Integrable ((Set.Icc a b).indicator (fun t ↦ k * gradMultFun r alpha m t)) volume :=
    fun k _ _ ↦ (continuous_const.mul
      (continuous_gradMultFun r alpha m)).integrableOn_Icc.integrable_indicator measurableSet_Icc
  rw [integral_congr_ae hae, integral_add (hint_fn k₁ a₁ b₁) (hint_fn k₂ a₂ b₂),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab₁, ← intervalIntegral.integral_of_le hab₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma ae_sq_disjoint_combo {tMin tMax a₁ b₁ a₂ b₂ : ℝ} {μ₀ : Measure ℝ}
    (hμ : μ₀ = (volume : Measure ℝ).restrict (Set.Icc tMin tMax))
    (hdisj : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂))
    {d u₁ u₂ : Lp ℝ 2 μ₀} {c₁ c₂ k₁ k₂ : ℝ} (hd : d = k₁ • u₁ + k₂ • u₂)
    (hu₁ : (u₁ : ℝ → ℝ) =ᵐ[μ₀] (Set.Icc a₁ b₁).indicator (fun _ ↦ c₁))
    (hu₂ : (u₂ : ℝ → ℝ) =ᵐ[μ₀] (Set.Icc a₂ b₂).indicator (fun _ ↦ c₂)) :
    ∀ᵐ t ∂μ₀, (d : ℝ → ℝ) t ^ 2 =
      (Set.Icc a₁ b₁).indicator (fun _ ↦ (k₁ * c₁) ^ 2) t +
        (Set.Icc a₂ b₂).indicator (fun _ ↦ (k₂ * c₂) ^ 2) t := by
  subst hμ; subst hd
  filter_upwards [Lp.coeFn_add (k₁ • u₁) (k₂ • u₂), Lp.coeFn_smul k₁ u₁,
    Lp.coeFn_smul k₂ u₂, hu₁, hu₂] with t hadd hs1 hs2 h1 h2
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, h1, h2]
  by_cases hmem1 : t ∈ Set.Icc a₁ b₁
  · simp [hmem1, Set.disjoint_left.1 hdisj hmem1]
  · by_cases hmem2 : t ∈ Set.Icc a₂ b₂ <;> simp [hmem1, hmem2]

/-- Compiling erratum disproof for `\label{eqn:gradlip}`: under `FullRecordCondition`, `0 < mMin`,
and forward-modeled `d_* = F[m_*] w_*` on `[tMin, tMax] = [-2, 10]`, `[mMin, mMax] = [1, 5]`,
`r = 1`, `α = 1`, `m_* = m = 2`, `w_* = 4π (1_{[-1/20, -1/24]} + 1_{[1/24, 1/20]})`, and
`n = (1/10)(1_{[39/20, 47/24]} - 1_{[49/24, 41/20]})`, both the normalized `M η (1 + η)` and
unnormalized `M η (1 + η) ‖d_*‖²` Rayleigh perturbation bounds fail. -/
theorem gradlip_symes_bound_false :
    (¬ ∀ (tMin tMax r mMin mMax lamMax mu mStar m alpha : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ))
        (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → 0 < lamMax → mu ∈ Set.Ioc 0 lamMax →
        mStar ∈ Set.Ioo mMin mMax → m ∈ Set.Ioo mMin mMax → 0 < alpha →
        wStar ∈ waveletSuppSubmodule mu → wStar ≠ 0 →
        dStar = forwardOp tMin tMax r mStar wStar → ‖n‖ < ‖dStar‖ →
        let tau := tauCutoff tMin tMax r mMin mMax
        let M := (3 * Real.sqrt 3 / 16) * r * (4 * Real.pi * r * alpha)
        let eta := ‖n‖ / ‖dStar‖
        |deriv (fun m' ↦ vpmObj tMin tMax r (multOp (rampLInfty tau)) alpha m' (dStar + n)) m -
          deriv (fun m' ↦ vpmObj tMin tMax r (multOp (rampLInfty tau)) alpha m' dStar) m| ≤
          M * eta * (1 + eta)) ∧
    (¬ ∀ (tMin tMax r mMin mMax lamMax mu mStar m alpha : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ))
        (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → 0 < lamMax → mu ∈ Set.Ioc 0 lamMax →
        mStar ∈ Set.Ioo mMin mMax → m ∈ Set.Ioo mMin mMax → 0 < alpha →
        wStar ∈ waveletSuppSubmodule mu → wStar ≠ 0 →
        dStar = forwardOp tMin tMax r mStar wStar → ‖n‖ < ‖dStar‖ →
        let tau := tauCutoff tMin tMax r mMin mMax
        let M := (3 * Real.sqrt 3 / 16) * r * (4 * Real.pi * r * alpha)
        let eta := ‖n‖ / ‖dStar‖
        |deriv (fun m' ↦ vpmObj tMin tMax r (multOp (rampLInfty tau)) alpha m' (dStar + n)) m -
          deriv (fun m' ↦ vpmObj tMin tMax r (multOp (rampLInfty tau)) alpha m' dStar) m| ≤
          M * eta * (1 + eta) * ‖dStar‖ ^ 2) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) 10)
  have hμ_fin : ∀ a b : ℝ, μ₀ (Set.Icc a b) ≠ ∞ := fun _ _ ↦ by
    rw [Measure.restrict_apply measurableSet_Icc]
    exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono Set.inter_subset_left)
  have hμw_pos : (volume : Measure ℝ) (Set.Icc (-1 / 20 : ℝ) (-1 / 24)) ≠ ∞ := by simp
  have hμw_neg : (volume : Measure ℝ) (Set.Icc (1 / 24 : ℝ) (1 / 20)) ≠ ∞ := by simp
  let w_pos : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw_pos (1 : ℝ)
  let w_neg : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw_neg (1 : ℝ)
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := (4 * Real.pi) • (w_pos + w_neg)
  have hw_mem : wStar ∈ waveletSuppSubmodule 1 := Submodule.smul_mem _ _ (Submodule.add_mem _
    (mem_waveletSuppSubmodule_indicatorConstLp measurableSet_Icc hμw_pos
      (Set.Icc_subset_Icc (by norm_num) (by norm_num)) 1)
    (mem_waveletSuppSubmodule_indicatorConstLp measurableSet_Icc hμw_neg
      (Set.Icc_subset_Icc (by norm_num) (by norm_num)) 1))
  have hμ_pos := hμ_fin (39 / 20) (47 / 24); have hμ_neg := hμ_fin (49 / 24) (41 / 20)
  let u_pos : Lp ℝ 2 μ₀ := indicatorConstLp 2 measurableSet_Icc hμ_pos (1 : ℝ)
  let u_neg : Lp ℝ 2 μ₀ := indicatorConstLp 2 measurableSet_Icc hμ_neg (1 : ℝ)
  have hsub_pos : Set.Icc (39 / 20 : ℝ) (47 / 24) ⊆ Set.Icc (-2) 10 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hsub_neg : Set.Icc (49 / 24 : ℝ) (41 / 20) ⊆ Set.Icc (-2) 10 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hdisj : Disjoint (Set.Icc (39 / 20 : ℝ) (47 / 24)) (Set.Icc (49 / 24) (41 / 20)) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hu_pos_sq : ‖u_pos‖ ^ 2 = 1 / 120 := by
    rw [norm_sq_indicatorConstLp_restrict_Icc hsub_pos (by norm_num) hμ_pos]; norm_num
  have hu_neg_sq : ‖u_neg‖ ^ 2 = 1 / 120 := by
    rw [norm_sq_indicatorConstLp_restrict_Icc hsub_neg (by norm_num) hμ_neg]; norm_num
  have horth : ⟪u_pos, u_neg⟫_ℝ = 0 := by
    rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμ_pos)
        (c := (1 : ℝ)), indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc)
        (hμs := hμ_neg) (c := (1 : ℝ))] with t h1 h2
    simp only [RCLike.inner_apply, conj_trivial, Pi.zero_apply]; rw [h2, h1]
    by_cases ht1 : t ∈ Set.Icc (39 / 20 : ℝ) (47 / 24)
    · rw [Set.indicator_of_notMem (Set.disjoint_left.1 hdisj ht1), zero_mul]
    · rw [Set.indicator_of_notMem ht1, mul_zero]
  let dStar : Lp ℝ 2 μ₀ := forwardOp (-2) 10 1 2 wStar
  have hdStar_eq : dStar = u_pos + u_neg := by
    refine Lp.ext ?_
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) (-2 : ℝ)).quasiMeasurePreserving
    have hshift : ∀ {a b : ℝ} (hμ : (volume : Measure ℝ) (Set.Icc a b) ≠ ∞),
        ∀ᵐ t ∂volume, (indicatorConstLp 2 measurableSet_Icc hμ (1 : ℝ) : ℝ → ℝ) (t + (-2)) =
          (Set.Icc (a + 2) (b + 2)).indicator (fun _ ↦ (1 : ℝ)) t := fun {a b} hμ ↦ by
      filter_upwards [hmp.tendsto_ae.eventually (indicatorConstLp_coeFn (p := 2)
        (hs := measurableSet_Icc) (hμs := hμ) (c := (1 : ℝ)))] with t ht
      rw [ht]; by_cases h : t ∈ Set.Icc (a + 2) (b + 2)
      · rw [Set.indicator_of_mem h,
          Set.indicator_of_mem (⟨by linarith [h.1], by linarith [h.2]⟩ : t + (-2) ∈ Set.Icc a b)]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (fun h' : t + (-2) ∈ Set.Icc a b ↦
            h ⟨by linarith [h'.1], by linarith [h'.2]⟩)]
    have hw_ae : ∀ᵐ t ∂volume, (wStar : ℝ → ℝ) (t - 2 * 1) = (4 * Real.pi) *
        ((Set.Icc (39 / 20 : ℝ) (47 / 24)).indicator (fun _ ↦ (1 : ℝ)) t +
          (Set.Icc (49 / 24 : ℝ) (41 / 20)).indicator (fun _ ↦ (1 : ℝ)) t) := by
      filter_upwards [hmp.tendsto_ae.eventually (Lp.coeFn_smul (4 * Real.pi) (w_pos + w_neg)),
        hmp.tendsto_ae.eventually (Lp.coeFn_add w_pos w_neg), hshift hμw_pos, hshift hμw_neg]
        with t h1 h2 h3 h4
      rw [show t - 2 * 1 = t + (-2) by ring, h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply,
        h3, h4]; norm_num
    filter_upwards [coeFn_forwardOp (-2) 10 1 2 wStar, ae_restrict_of_ae hw_ae,
      Lp.coeFn_add u_pos u_neg,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμ_pos) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμ_neg) (c := (1 : ℝ))]
      with t hF hw hadd hp hn
    rw [hF, hw, hadd, Pi.add_apply, hp, hn, mul_one, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  let n : Lp ℝ 2 μ₀ := (1 / 10 : ℝ) • (u_pos - u_neg)
  have hdStar_sq : ‖dStar‖ ^ 2 = 1 / 60 := by
    rw [hdStar_eq, norm_add_sq_real, horth, hu_pos_sq, hu_neg_sq]; norm_num
  have hdStar_ne : dStar ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hdStar_sq; norm_num at hdStar_sq
  have hwStar_ne : wStar ≠ 0 := fun h0 ↦ hdStar_ne (by simp [dStar, h0])
  have hn_sq : ‖n‖ ^ 2 = 1 / 6000 := by
    dsimp only [n]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mul_pow,
      norm_sub_sq_real, horth, hu_pos_sq, hu_neg_sq]; norm_num
  have hη_eq : ‖n‖ / ‖dStar‖ = 1 / 10 := (sq_eq_sq₀ (div_nonneg (norm_nonneg n) (norm_nonneg _))
    (by norm_num)).1 (by rw [div_pow, hn_sq, hdStar_sq]; norm_num)
  have hη_lt : ‖n‖ < ‖dStar‖ :=
    (div_lt_one (norm_pos_iff.mpr hdStar_ne)).1 (hη_eq.trans_lt (by norm_num))
  have hdn_eq : dStar + n = (11 / 10 : ℝ) • u_pos + (9 / 10 : ℝ) • u_neg := by
    rw [hdStar_eq]; dsimp only [n]; module
  have hdn_sq : ‖dStar + n‖ ^ 2 = 101 / 6000 := by
    rw [hdn_eq, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num),
      abs_of_pos (by norm_num), mul_pow, mul_pow, hu_pos_sq, hu_neg_sq]; norm_num
  have hdn_ne : dStar + n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hdn_sq; norm_num at hdn_sq
  let J : ℝ := ∫ t in (1 / 24 : ℝ)..(1 / 20), (-gradMultFun 1 1 0 t)
  have hshift_gm : ∀ t : ℝ, gradMultFun 1 1 2 (t + 2) = gradMultFun 1 1 0 t := fun t ↦ by
    rw [gradMultFun_def, gradMultFun_def]; ring_nf
  have hint_pos : ∫ t in (39 / 20 : ℝ)..(47 / 24), gradMultFun 1 1 2 t = J := by
    have htr := intervalIntegral.integral_comp_add_right (gradMultFun 1 1 2) (2 : ℝ)
      (a := (-1 / 20 : ℝ)) (b := (-1 / 24 : ℝ))
    have hcomp := intervalIntegral.integral_comp_neg (gradMultFun 1 1 0) (a := (-1 / 20 : ℝ))
      (b := (-1 / 24 : ℝ))
    have hodd : ∀ t : ℝ, gradMultFun 1 1 0 (-t) = -gradMultFun 1 1 0 t := fun t ↦ by
      rw [gradMultFun_def, gradMultFun_def]; ring
    simp_rw [hshift_gm] at htr; simp_rw [hodd, intervalIntegral.integral_neg] at hcomp
    norm_num at htr hcomp; dsimp only [J]; rw [← htr, intervalIntegral.integral_neg]; linarith
  have hint_neg : ∫ t in (49 / 24 : ℝ)..(41 / 20), gradMultFun 1 1 2 t = -J := by
    have htr := intervalIntegral.integral_comp_add_right (gradMultFun 1 1 2) (2 : ℝ)
      (a := (1 / 24 : ℝ)) (b := (1 / 20 : ℝ))
    simp_rw [hshift_gm] at htr; norm_num at htr
    dsimp only [J]; rw [← htr, intervalIntegral.integral_neg, neg_neg]
  have hq_of : ∀ {d₀ : Lp ℝ 2 μ₀} {k₁ k₂ : ℝ}, d₀ = k₁ • u_pos + k₂ • u_neg →
      ⟪d₀, gradMultOp (-2) 10 1 1 2 d₀⟫_ℝ = (k₁ ^ 2 - k₂ ^ 2) * J := fun {d₀ k₁ k₂} hd₀ ↦ by
    have hae := ae_sq_disjoint_combo rfl hdisj hd₀
      (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμ_pos) (c := (1 : ℝ)))
      (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμ_neg) (c := (1 : ℝ)))
    rw [inner_gradMultOp_of_ae_indicator_sq d₀ hsub_pos (by norm_num) hsub_neg (by norm_num) hae,
      hint_pos, hint_neg]; ring
  have hdStar_ray : ⟪dStar, gradMultOp (-2) 10 1 1 2 dStar⟫_ℝ = 0 := by
    rw [hq_of (by rw [hdStar_eq, one_smul, one_smul])]; ring
  have hdn_ray : ⟪dStar + n, gradMultOp (-2) 10 1 1 2 (dStar + n)⟫_ℝ = (2 / 5) * J := by
    rw [hq_of hdn_eq]; ring
  have hJ_lb : (1 / 120) * (4 * Real.pi) * (625 / 3362) ≤ J := by
    refine (const_mul_le_intervalIntegral_of_Icc (by norm_num : (1 / 24 : ℝ) ≤ 1 / 20)
      (continuous_gradMultFun 1 1 0).neg (c := (4 * Real.pi) * (625 / 3362)) fun t ht ↦
        ?_).trans_eq' (by ring)
    have hpi_lo := Real.pi_gt_three; have hpi_hi := Real.pi_lt_four
    have hy_hi : 4 * Real.pi * t ≤ 4 / 5 := by nlinarith [ht.2]
    have hden_le : (1 + (4 * Real.pi * t) ^ 2) ^ 2 ≤ (41 / 25) ^ 2 := by
      have h1 : 1 + (4 * Real.pi * t) ^ 2 ≤ 41 / 25 := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * Real.pi) (by linarith [ht.1] : 0 ≤ t)]
      nlinarith
    rw [show (-gradMultFun 1 1 0) t = ((4 * Real.pi) ^ 2 * t) / (1 + (4 * Real.pi * t) ^ 2) ^ 2 by
      change -gradMultFun 1 1 0 t = _; rw [gradMultFun_def]; ring]
    exact ((div_le_div_of_nonneg_right (by nlinarith [ht.1] : (4 * Real.pi) * (1 / 2) ≤ _)
      (by positivity)).trans (div_le_div_of_nonneg_left
        (by have := ht.1; positivity) (by positivity) hden_le)).trans_eq' (by ring)
  have hm2 : (2 : ℝ) ∈ Set.Ioo (1 : ℝ) 5 := ⟨by norm_num, by norm_num⟩
  have hrec : FullRecordCondition (-2) 10 1 1 5 1 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  have hdiff_gt : ((3 * Real.sqrt 3 / 16) * 1 * (4 * Real.pi * 1 * 1)) * (‖n‖ / ‖dStar‖) *
        (1 + ‖n‖ / ‖dStar‖) <
      |deriv (fun m' ↦ vpmObj (-2) 10 1 (multOp (rampLInfty (tauCutoff (-2) 10 1 1 5))) 1 m'
          (dStar + n)) 2 -
        deriv (fun m' ↦ vpmObj (-2) 10 1 (multOp (rampLInfty (tauCutoff (-2) 10 1 1 5))) 1 m'
          dStar) 2| := by
    have hJ_pos : 0 < J := lt_of_lt_of_le (by positivity) hJ_lb
    rw [deriv_vpmObj_ramp_eq_rayleigh (by norm_num) (Set.Ioo_subset_Icc_self hm2) hdn_ne,
      deriv_vpmObj_ramp_eq_rayleigh (by norm_num) (Set.Ioo_subset_Icc_self hm2) hdStar_ne,
      hdn_ray, hdn_sq, hdStar_ray, zero_div, sub_zero,
      show (2 / 5) * J / (101 / 6000) = (2400 / 101) * J by ring,
      abs_of_pos (mul_pos (by norm_num) hJ_pos), hη_eq]
    have hnum_cmp : (33 * Real.sqrt 3 / 1600 : ℝ) < 6250 / 169781 := (sq_lt_sq₀
      (by positivity) (by norm_num)).1 (by rw [div_pow, div_pow, mul_pow,
        Real.sq_sqrt (by norm_num), div_lt_div_iff₀ (by norm_num) (by norm_num)]; norm_num)
    calc (3 * Real.sqrt 3 / 16) * 1 * (4 * Real.pi * 1 * 1) * (1 / 10) * (1 + 1 / 10) =
          (33 * Real.sqrt 3 / 1600) * (4 * Real.pi) := by ring
      _ < (6250 / 169781) * (4 * Real.pi) := mul_lt_mul_of_pos_right hnum_cmp (by positivity)
      _ ≤ (2400 / 101) * J := by
        linarith [mul_le_mul_of_nonneg_left hJ_lb (by norm_num : (0 : ℝ) ≤ 2400 / 101)]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have h_wrong := h1 (-2) 10 1 1 5 1 1 2 2 1 wStar dStar n hrec one_pos one_pos one_pos
      ⟨one_pos, le_rfl⟩ hm2 hm2 one_pos hw_mem hwStar_ne rfl hη_lt
    dsimp only at h_wrong; linarith
  · have h_wrong := h2 (-2) 10 1 1 5 1 1 2 2 1 wStar dStar n hrec one_pos one_pos one_pos
      ⟨one_pos, le_rfl⟩ hm2 hm2 one_pos hw_mem hwStar_ne rfl hη_lt
    dsimp only at h_wrong
    nlinarith [show ‖dStar‖ ^ 2 ≤ 1 by rw [hdStar_sq]; norm_num,
      show 0 ≤ ((3 * Real.sqrt 3 / 16) * 1 * (4 * Real.pi * 1 * 1)) *
        (‖n‖ / ‖dStar‖) * (1 + ‖n‖ / ‖dStar‖) by positivity]

/-! ### 4. Noisy Stationary-Point Slowness Bound and Disproofs -/

private lemma noisy_stationary_grad_lower_bound
    {tMin tMax r mMin mMax lamMax mu mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu)
    (hwStar_ne : wStar ≠ 0) (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (halpha : 0 < alpha)
    (hstat : deriv (fun m' ↦
      vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      m = 0)
    {B : ℝ}
    (hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) * (4 * Real.pi * r * alpha * B)) :
    |deriv (fun m' ↦
      vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' dStar)
      m| ≤ r * (4 * Real.pi * r * alpha) ^ 2 * B := by
  have hdStar_ne : dStar ≠ 0 := norm_pos_iff.mp (by
    rw [hdStar, norm_forwardOp_eq_of_fullRecordCondition hrec hr hmu hmStar hwStar]
    exact mul_pos (inv_pos.mpr (by positivity)) (norm_pos_iff.mpr hwStar_ne))
  have hpert := abs_deriv_vpmObj_ramp_sub_le hr halpha.le hm hdStar_ne hη hd
  rw [hstat, zero_sub, abs_neg] at hpert
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hbnd
    (by positivity : 0 ≤ (3 * Real.sqrt 3 / 16) * r * (4 * Real.pi * r * alpha))
  rw [show ((3 * Real.sqrt 3 / 16) * r * (4 * Real.pi * r * alpha)) * (2 * (‖n‖ / ‖dStar‖)) =
      (3 * Real.sqrt 3 / 8) * r * (4 * Real.pi * r * alpha) * (‖n‖ / ‖dStar‖) by ring,
    show ((3 * Real.sqrt 3 / 16) * r * (4 * Real.pi * r * alpha)) *
        ((16 / (3 * Real.sqrt 3)) * (4 * Real.pi * r * alpha * B)) =
      r * (4 * Real.pi * r * alpha) ^ 2 * B by field_simp [hsqrt.ne'] ] at hmul
  exact hpert.trans hmul

private lemma abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_of_gt
    {tMin tMax r mMin mMax lamMax lam mu mStar m alpha B : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu)
    (hwStar_ne : wStar ≠ 0) (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (halpha : 0 < alpha)
    (hstat : deriv (fun m' ↦
      vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      m = 0)
    (hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) * (4 * Real.pi * r * alpha * B))
    (hgt_of : lam < |m - mStar| * r → r * (4 * Real.pi * r * alpha) ^ 2 * B <
      |deriv (fun m' ↦ vpmObj tMin tMax r
        (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' dStar) m|) :
    |m - mStar| ≤ lam / r := by
  by_contra hlt
  linarith [noisy_stationary_grad_lower_bound hrec hr hmu hmStar hm hwStar hwStar_ne hdStar hη
    hd halpha hstat hbnd, hgt_of ((div_lt_iff₀ hr).1 (not_le.mp hlt))]

/-- Repaired Proposition `\label{thm:mnoise}` with pointwise-distance denominator
`(|m - m_*| r + μ)²`: if `m ∈ [mMin, mMax]` is a stationary point of `\tilde{J}_α[·; d]` for
`d = F[m_*] w_* + n` with `w_* ≠ 0`, `‖n‖ < ‖d_*‖`, and
`2 η ≤ (16 / (3√3)) · 4πrα (λ - μ) / (1 + (4πrα (|m - m_*| r + μ))²)²`,
then `|m - m_*| ≤ λ / r`. -/
theorem abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy
    {tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hlam : mu ≤ lam)
    (hmStar : mStar ∈ Set.Ioo mMin mMax) (hm : m ∈ Set.Icc mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (halpha : 0 < alpha)
    (hstat : deriv (fun m' ↦ vpmObj tMin tMax r
      (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m = 0)
    (hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * (lam - mu) /
        (1 + (4 * Real.pi * r * alpha * (|m - mStar| * r + mu)) ^ 2) ^ 2)) :
    |m - mStar| ≤ lam / r :=
  abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_of_gt hrec hr hmu hmStar hm hwStar
    hwStar_ne hdStar hη hd halpha hstat (hbnd.trans_eq (by rw [mul_div_assoc])) fun hsep ↦ by
      have hgt :=
        abs_deriv_vpmObj_ramp_gt hrec hr hmu hlam hmStar hm hwStar hwStar_ne hdStar halpha hsep
      rwa [mul_div_assoc] at hgt

/-- Uniform slowness-domain noisy stationary-point bound with denominator
`((mMax - mMin) r + μ)²` independent of `m ∈ [mMin, mMax]`. -/
theorem abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_mem_Icc
    {tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hlam : mu ≤ lam)
    (hmStar : mStar ∈ Set.Ioo mMin mMax) (hm : m ∈ Set.Icc mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (halpha : 0 < alpha)
    (hstat : deriv (fun m' ↦ vpmObj tMin tMax r
      (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m = 0)
    (hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * (lam - mu) /
        (1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2) ^ 2)) :
    |m - mStar| ≤ lam / r := by
  have hdist : |m - mStar| ≤ mMax - mMin :=
    abs_le.2 ⟨by linarith [hm.1, hmStar.2], by linarith [hm.2, hmStar.1]⟩
  have hden_le : (1 + (4 * Real.pi * r * alpha * (|m - mStar| * r + mu)) ^ 2) ^ 2 ≤
      (1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2) ^ 2 := by
    have : 0 ≤ mu := hmu.1.le; gcongr
  refine abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy hrec hr hmu hlam hmStar hm hwStar hwStar_ne
    hdStar hη hd halpha hstat (hbnd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have : 0 ≤ lam - mu := sub_nonneg.mpr hlam
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

/-- Small-`α` validation of Symes's `(λ + μ)²` denominator in `\label{thm:mnoise}` /
`\label{eqn:mnoisebnd}` under `4πrα (|m - m_*| r + μ) ≤ 1 / √3` (with `2 η` on the left). -/
theorem abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_small_alpha
    {tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hlam : mu ≤ lam)
    (hmStar : mStar ∈ Set.Ioo mMin mMax) (hm : m ∈ Set.Icc mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (halpha : 0 < alpha)
    (hstat : deriv (fun m' ↦ vpmObj tMin tMax r
      (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m = 0)
    (hsmall : 4 * Real.pi * r * alpha * (|m - mStar| * r + mu) ≤ 1 / Real.sqrt 3)
    (hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * (lam - mu) /
        (1 + (4 * Real.pi * r * alpha * (lam + mu)) ^ 2) ^ 2)) :
    |m - mStar| ≤ lam / r :=
  abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_of_gt hrec hr hmu hmStar hm hwStar
    hwStar_ne hdStar hη hd halpha hstat (hbnd.trans_eq (by rw [mul_div_assoc])) fun hsep ↦ by
      have hgt := abs_deriv_vpmObj_ramp_symes_denom_of_small_alpha hrec hr hmu hlam hmStar hm
        hwStar hwStar_ne hdStar halpha hsep hsmall
      rwa [mul_div_assoc] at hgt

/-- Uniform-in-`m` small-`α` validation of Symes's `(λ + μ)²` denominator in `\label{thm:mnoise}`
under `4πrα ((mMax - mMin) r + μ) ≤ 1 / √3`. -/
theorem abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_small_alpha_Icc
    {tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hlam : mu ≤ lam)
    (hmStar : mStar ∈ Set.Ioo mMin mMax) (hm : m ∈ Set.Icc mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (halpha : 0 < alpha)
    (hstat : deriv (fun m' ↦ vpmObj tMin tMax r
      (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m = 0)
    (hsmall : 4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu) ≤ 1 / Real.sqrt 3)
    (hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * (lam - mu) /
        (1 + (4 * Real.pi * r * alpha * (lam + mu)) ^ 2) ^ 2)) :
    |m - mStar| ≤ lam / r := by
  have hdist : |m - mStar| ≤ mMax - mMin :=
    abs_le.2 ⟨by linarith [hm.1, hmStar.2], by linarith [hm.2, hmStar.1]⟩
  exact abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_small_alpha hrec hr hmu hlam hmStar hm
    hwStar hwStar_ne hdStar hη hd halpha hstat
    ((mul_le_mul_of_nonneg_left (by gcongr) (by positivity)).trans hsmall) hbnd

private lemma integral_gradMultFun_symm_eq_zero (r alpha m delta : ℝ) :
    ∫ t in (m * r - delta)..(m * r + delta), gradMultFun r alpha m t = 0 := by
  let f : ℝ → ℝ := fun u ↦ gradMultFun r alpha m (u + m * r)
  have hshift := intervalIntegral.integral_comp_add_right (gradMultFun r alpha m) (m * r)
    (a := -delta) (b := delta)
  have hodd : ∀ u : ℝ, f (-u) = -f u := fun u ↦ by
    dsimp only [f]; rw [gradMultFun_def, gradMultFun_def]; ring
  have hneg := intervalIntegral.integral_comp_neg f (a := -delta) (b := delta)
  simp only [neg_neg] at hneg; simp_rw [hodd, intervalIntegral.integral_neg] at hneg
  simpa only [f, neg_add_eq_sub, add_comm delta (m * r)] using
    hshift.symm.trans (by linarith : ∫ u in (-delta)..delta, f u = 0)

private lemma exists_wide_domain_noisy_stationary :
    ∃ (m : ℝ) (wStar : Lp ℝ 2 (volume : Measure ℝ))
      (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (-5 : ℝ) 1005))),
      FullRecordCondition (-5) 1005 1 1 1002 2 ∧
      m ∈ Set.Ioo (1 : ℝ) 1002 ∧ wStar ∈ waveletSuppSubmodule (1 / 4) ∧ wStar ≠ 0 ∧
      dStar = forwardOp (-5) 1005 1 2 wStar ∧ ‖n‖ = (1 / 10) * ‖dStar‖ ∧ ‖n‖ < ‖dStar‖ ∧
      deriv (fun m' ↦
        vpmObj (-5) 1005 1 (multOp (rampLInfty (tauCutoff (-5) 1005 1 1 1002))) (1 / 20) m'
          (dStar + n)) m = 0 ∧
      (1 / 10 : ℝ) * (1 + 1 / 10) ≤
        (16 / (3 * Real.sqrt 3)) *
          (4 * Real.pi * 1 * (1 / 20) * (3 / 2 - 1 / 4) /
            (1 + (4 * Real.pi * 1 * (1 / 20) * (3 / 2 + 1 / 4)) ^ 2) ^ 2) ∧
      2 * (1 / 10 : ℝ) ≤
        (16 / (3 * Real.sqrt 3)) *
          (4 * Real.pi * 1 * (1 / 20) * (3 / 2 - 1 / 4) /
            (1 + (4 * Real.pi * 1 * (1 / 20) * (3 / 2 + 1 / 4)) ^ 2) ^ 2) ∧
      (997 : ℝ) ≤ |m - 2| := by
  have hμw : (volume : Measure ℝ) (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) ≠ ∞ := by simp
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ)
  obtain ⟨_, hw_ne, hw_mem⟩ := indicatorConstLp_symm_props
    (mu := 1 / 4) (c := 1) (by norm_num) (by norm_num) hμw
  have hrec : FullRecordCondition (-5) 1005 1 1 1002 2 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  let dStar := forwardOp (-5) 1005 1 2 wStar
  let dFar := forwardOp (-5) 1005 1 1000 wStar
  let n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (-5 : ℝ) 1005)) := (1 / 10 : ℝ) • dFar
  have hnorm_eq : ∀ m₀ ∈ Set.Ioo (1 : ℝ) 1002,
      ‖forwardOp (-5) 1005 1 m₀ wStar‖ = (4 * Real.pi * 1)⁻¹ * ‖wStar‖ := fun _ hm₀ ↦
    norm_forwardOp_eq_of_fullRecordCondition hrec one_pos ⟨by norm_num, by norm_num⟩ hm₀ hw_mem
  have hdStar_norm := hnorm_eq 2 ⟨by norm_num, by norm_num⟩
  have hn_norm : ‖n‖ = (1 / 10) * ‖dStar‖ := by
    dsimp only [n]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      hnorm_eq 1000 ⟨by norm_num, by norm_num⟩, hdStar_norm]
  have hn_lt : ‖n‖ < ‖dStar‖ := by
    have : 0 < ‖dStar‖ :=
      hdStar_norm.symm ▸ mul_pos (inv_pos.mpr (by positivity)) (norm_pos_iff.mpr hw_ne)
    rw [hn_norm]; linarith
  have hd_ne : dStar + n ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at hn_lt; exact lt_irrefl _ hn_lt
  have hsub₁ : Set.Icc (7 / 4 : ℝ) (9 / 4) ⊆ Set.Icc (-5) 1005 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hsub₂ : Set.Icc (3999 / 4 : ℝ) (4001 / 4) ⊆ Set.Icc (-5) 1005 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hdisj : Disjoint (Set.Icc (7 / 4 : ℝ) (9 / 4)) (Set.Icc (3999 / 4 : ℝ) (4001 / 4)) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hshift_ae : ∀ (m₀ : ℝ),
      (forwardOp (-5) 1005 1 m₀ wStar : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-5 : ℝ) 1005)]
        (Set.Icc (m₀ - 1 / 4) (m₀ + 1 / 4)).indicator (fun _ ↦ (4 * Real.pi)⁻¹) := fun m₀ ↦
    (coeFn_forwardOp_indicatorConstLp_symm hμw).mono fun _ ht ↦ by rw [ht]; simp only [mul_one]
  have hd_ae : (dStar : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-5 : ℝ) 1005)]
      (Set.Icc (7 / 4 : ℝ) (9 / 4)).indicator (fun _ ↦ (4 * Real.pi)⁻¹) := by
    convert hshift_ae 2 using 2; norm_num
  have hf_ae : (dFar : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-5 : ℝ) 1005)]
      (Set.Icc (3999 / 4 : ℝ) (4001 / 4)).indicator (fun _ ↦ (4 * Real.pi)⁻¹) := by
    convert hshift_ae 1000 using 2; norm_num
  have h_ray_eq : ∀ m : ℝ,
      ⟪dStar + n, gradMultOp (-5) 1005 1 (1 / 20) m (dStar + n)⟫_ℝ =
        (4 * Real.pi)⁻¹ ^ 2 * (∫ t in (7 / 4 : ℝ)..(9 / 4), gradMultFun 1 (1 / 20) m t) +
          ((1 / 10) * (4 * Real.pi)⁻¹) ^ 2 *
            (∫ t in (3999 / 4 : ℝ)..(4001 / 4), gradMultFun 1 (1 / 20) m t) := fun m ↦ by
    have hae := ae_sq_disjoint_combo (tMin := -5) (tMax := 1005) rfl hdisj
      (show dStar + n = (1 : ℝ) • dStar + (1 / 10 : ℝ) • dFar by simp [n]) hd_ae hf_ae
    rw [inner_gradMultOp_of_ae_indicator_sq (r := 1) (alpha := 1 / 20) (m := m) (dStar + n)
      hsub₁ (by norm_num) hsub₂ (by norm_num) hae]; ring
  let g : ℝ → ℝ := fun m' ↦ deriv (fun m'' ↦
    vpmObj (-5) 1005 1 (multOp (rampLInfty (tauCutoff (-5) 1005 1 1 1002))) (1 / 20) m''
      (dStar + n)) m'
  let c : ℝ := 4 * Real.pi * 1 * (1 / 20)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_lo : (3 / 5 : ℝ) < c := by dsimp only [c]; linarith [Real.pi_gt_three]
  have hc_hi : c < 4 / 5 := by dsimp only [c]; linarith [Real.pi_lt_four]
  have hg_1000 : 0 < g 1000 := by
    have hfar0 : ∫ t in (3999 / 4 : ℝ)..(4001 / 4), gradMultFun 1 (1 / 20) 1000 t = 0 := by
      simpa only [mul_one, show (1000 : ℝ) - 1 / 4 = 3999 / 4 by norm_num,
        show (1000 : ℝ) + 1 / 4 = 4001 / 4 by norm_num] using
        integral_gradMultFun_symm_eq_zero 1 (1 / 20) 1000 (1 / 4)
    have hnear_pos : 0 < ∫ t in (7 / 4 : ℝ)..(9 / 4), gradMultFun 1 (1 / 20) 1000 t := by
      refine lt_of_lt_of_le (by positivity :
          0 < (c ^ 2 * 997) / (1 + (c * 1000) ^ 2) ^ 2 * (9 / 4 - 7 / 4))
        (const_mul_le_intervalIntegral_of_Icc (by norm_num : (7 / 4 : ℝ) ≤ 9 / 4)
          (continuous_gradMultFun 1 (1 / 20) 1000) fun t ht ↦ ?_)
      have hden_le : (1 + (c * (1000 - t)) ^ 2) ^ 2 ≤ (1 + (c * 1000) ^ 2) ^ 2 := by
        have h1 : 1 + (c * (1000 - t)) ^ 2 ≤ 1 + (c * 1000) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left (by linarith [ht.1] : 1000 - t ≤ 1000) hc_pos.le,
            mul_nonneg hc_pos.le (by linarith [ht.2] : 0 ≤ 1000 - t)]
        nlinarith [show 0 ≤ 1 + (c * (1000 - t)) ^ 2 by positivity]
      rw [show gradMultFun 1 (1 / 20) 1000 t =
        (c ^ 2 * (1000 - t)) / (1 + (c * (1000 - t)) ^ 2) ^ 2 by
        rw [gradMultFun_def]; dsimp only [c]; ring]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (sq_nonneg c)) (by positivity)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg c) (by linarith [ht.2]))
          (by positivity) hden_le)
    dsimp only [g]
    rw [deriv_vpmObj_ramp_eq_rayleigh (by norm_num) ⟨by norm_num, by norm_num⟩ hd_ne,
      h_ray_eq 1000, hfar0, mul_zero, add_zero]
    exact div_pos (mul_pos (sq_pos_of_pos (by positivity)) hnear_pos)
      (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
  have hg_999 : g 999 < 0 := by
    have h999 : ∀ t, gradMultFun 1 (1 / 20) 999 t =
        -(c ^ 2 * (t - 999)) / (1 + (c * (t - 999)) ^ 2) ^ 2 := fun t ↦ by
      rw [gradMultFun_def]; dsimp only [c]; ring
    have hnear_ub : ∫ t in (7 / 4 : ℝ)..(9 / 4), gradMultFun 1 (1 / 20) 999 t ≤
        (1 / 2) * (c ^ 2 / 62500000) := by
      refine (intervalIntegral_le_const_mul_of_Icc (by norm_num : (7 / 4 : ℝ) ≤ 9 / 4)
        (continuous_gradMultFun 1 (1 / 20) 999) (c := c ^ 2 / 62500000) fun t ht ↦ ?_).trans_eq
        (by ring)
      have h_abs_ge : (500 : ℝ) ≤ |c * (t - 999)| := by
        rw [abs_mul, abs_of_pos hc_pos, abs_of_neg (by linarith [ht.2])]; nlinarith [ht.2]
      have hden_ge : (62500000000 : ℝ) ≤ (1 + (c * (t - 999)) ^ 2) ^ 2 := by
        have hsq : (250000 : ℝ) ≤ (c * (t - 999)) ^ 2 := by rw [← sq_abs]; nlinarith
        nlinarith [show 0 ≤ 1 + (c * (t - 999)) ^ 2 by positivity]
      rw [h999, show -(c ^ 2 * (t - 999)) / (1 + (c * (t - 999)) ^ 2) ^ 2 =
        (c ^ 2 * (999 - t)) / (1 + (c * (t - 999)) ^ 2) ^ 2 by ring]
      exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by linarith [ht.1] : 999 - t ≤ 1000) (sq_nonneg c)) (by positivity)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg c) (by norm_num))
          (by positivity) hden_ge)).trans_eq (by ring)
    have hfar_ub : ∫ t in (3999 / 4 : ℝ)..(4001 / 4), gradMultFun 1 (1 / 20) 999 t ≤
        -(3 * c ^ 2 / 32) := by
      refine (intervalIntegral_le_const_mul_of_Icc (by norm_num : (3999 / 4 : ℝ) ≤ 4001 / 4)
        (continuous_gradMultFun 1 (1 / 20) 999) (c := -(3 * c ^ 2 / 16)) fun t ht ↦ ?_).trans_eq
        (by ring)
      have hden_le : (1 + (c * (t - 999)) ^ 2) ^ 2 ≤ 4 := by
        have h1 : c * (t - 999) ≤ 1 := by nlinarith [ht.2]
        have h2 : 1 + (c * (t - 999)) ^ 2 ≤ 2 := by
          nlinarith [mul_nonneg hc_pos.le (by linarith [ht.1] : 0 ≤ t - 999)]
        nlinarith
      have hneg_ge : (3 * c ^ 2 / 16) ≤
          (c ^ 2 * (t - 999)) / (1 + (c * (t - 999)) ^ 2) ^ 2 :=
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by linarith [ht.1] : (3 / 4 : ℝ) ≤ t - 999) (sq_nonneg c)) (by norm_num)).trans
          (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg c) (by linarith [ht.1]))
            (by positivity) hden_le)).trans_eq' (by ring)
      rw [h999, neg_div]; linarith
    have hnum_neg : ⟪dStar + n, gradMultOp (-5) 1005 1 (1 / 20) 999 (dStar + n)⟫_ℝ < 0 := by
      rw [h_ray_eq 999]
      have hcomb : (4 * Real.pi)⁻¹ ^ 2 * ((1 / 2) * (c ^ 2 / 62500000)) +
          ((1 / 10) * (4 * Real.pi)⁻¹) ^ 2 * (-(3 * c ^ 2 / 32)) < 0 := by
        nlinarith [show (0 : ℝ) < (4 * Real.pi)⁻¹ ^ 2 * c ^ 2 by positivity]
      linarith [mul_le_mul_of_nonneg_left hnear_ub (sq_nonneg (4 * Real.pi)⁻¹),
        mul_le_mul_of_nonneg_left hfar_ub (sq_nonneg ((1 / 10) * (4 * Real.pi)⁻¹))]
    dsimp only [g]
    rw [deriv_vpmObj_ramp_eq_rayleigh (by norm_num) ⟨by norm_num, by norm_num⟩ hd_ne]
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
  obtain ⟨m, hm_icc, hm_zero⟩ := intermediate_value_Icc (a := (999 : ℝ)) (b := 1000) (by norm_num)
    (continuous_deriv_vpmObj (by norm_num) (memW1InftyLoc_rampLInfty _) (1 / 20)
      hd_ne).continuousOn ⟨hg_999.le, hg_1000.le⟩
  have hrhs_gt : (2 / 9 : ℝ) < (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * 1 * (1 / 20) * (3 / 2 - 1 / 4) /
        (1 + (4 * Real.pi * 1 * (1 / 20) * (3 / 2 + 1 / 4)) ^ 2) ^ 2) := by
    have hsqrt_le : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    have hfac1 : (8 / 3 : ℝ) ≤ 16 / (3 * Real.sqrt 3) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    have hden_lt : (1 + (c * (3 / 2 + 1 / 4)) ^ 2) ^ 2 < 9 := by
      have h1 : c * (3 / 2 + 1 / 4) < 7 / 5 := by linarith
      have h2 : 1 + (c * (3 / 2 + 1 / 4)) ^ 2 < 3 := by nlinarith [hc_pos]
      nlinarith [show 0 ≤ 1 + (c * (3 / 2 + 1 / 4)) ^ 2 by positivity]
    have hfrac_gt : (1 / 12 : ℝ) < c * (3 / 2 - 1 / 4) / (1 + (c * (3 / 2 + 1 / 4)) ^ 2) ^ 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    dsimp only [c] at hfrac_gt
    nlinarith [mul_le_mul hfac1 hfrac_gt.le (by norm_num) (by positivity)]
  exact ⟨m, wStar, dStar, n, hrec, ⟨by linarith [hm_icc.1], by linarith [hm_icc.2]⟩,
    hw_mem, hw_ne, rfl, hn_norm, hn_lt, hm_zero, by linarith, by linarith,
    by rw [abs_of_pos (by linarith [hm_icc.1])]; linarith [hm_icc.1]⟩

/-- Compiling erratum disproof for Symes's unguarded Proposition `\label{thm:mnoise}`: even with
`w_* ≠ 0`, `0 < mMin`, `0 < α`, `‖n‖ < ‖d_*‖`, and
`2 η ≤ RHS`, the `(λ + μ)²` denominator fails on a wide slowness domain (`n = (1/10) F[1000] w_*`
produces a stationary point `m ∈ [999, 1000]` with `|m - m_*| ≥ 997 > λ / r = 3/2`). -/
theorem mnoise_symes_false :
    ¬ ∀ (tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ))
        (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → mStar ∈ Set.Ioo mMin mMax → m ∈ Set.Ioo mMin mMax →
        0 < mu → mu ≤ lam → lam ≤ lamMax →
        wStar ∈ waveletSuppSubmodule mu → wStar ≠ 0 →
        dStar = forwardOp tMin tMax r mStar wStar →
        ‖n‖ < ‖dStar‖ → 0 < alpha →
        deriv (fun m' ↦
          vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax)))
            alpha m' (dStar + n)) m = 0 →
        (‖n‖ / ‖dStar‖) * (1 + ‖n‖ / ‖dStar‖) ≤
          (16 / (3 * Real.sqrt 3)) *
            (4 * Real.pi * r * alpha * (lam - mu) /
              (1 + (4 * Real.pi * r * alpha * (lam + mu)) ^ 2) ^ 2) →
        |m - mStar| ≤ lam / r := by
  intro hclaim
  obtain ⟨m, wStar, dStar, n, hrec, hm_ioo, hw_mem, hw_ne, hdStar, hn_norm, hn_lt, hstat,
    hbnd1, _, hm_dist⟩ := exists_wide_domain_noisy_stationary
  have hd_pos : 0 < ‖dStar‖ :=
    norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hn_lt; linarith [norm_nonneg n]
  have h_wrong := hclaim (-5) 1005 1 1 1002 2 (3 / 2) (1 / 4) 2 m (1 / 20) wStar dStar n
    hrec (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hm_ioo (by norm_num) (by norm_num)
    (by norm_num) hw_mem hw_ne hdStar hn_lt (by norm_num) hstat
    (by rwa [hn_norm, mul_div_cancel_right₀ _ hd_pos.ne'])
  linarith

/-! ### 5. Explicit `α⁻¹` Slowness Corollary and Witness -/

private lemma mnoisecor_aux {r alpha mu eta D : ℝ}
    (hr : 0 < r) (halpha : 0 < alpha) (hD : 0 < D) :
    let lam := mu + eta * (3 * Real.sqrt 3 / (32 * Real.pi * r * alpha)) * D ^ 2
    2 * eta = (16 / (3 * Real.sqrt 3)) * (4 * Real.pi * r * alpha * (lam - mu) / D ^ 2) ∧
      lam / r = mu / r + (eta / alpha) *
        ((3 * Real.sqrt 3 / (32 * Real.pi * r ^ 2)) * D ^ 2) := by
  dsimp only; have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨by field_simp [hsqrt.ne', Real.pi_ne_zero, hr.ne', halpha.ne', hD.ne']; ring,
    by field_simp [hr.ne', halpha.ne']⟩

/-- Repaired Corollary `\label{thm:mnoisecor}` on any slowness domain `[mMin, mMax]` without
requiring small `α` or small noise:
`|m - m_*| ≤ μ / r + (η / α) · (3√3 / (32π r²)) (1 + (4πrα ((mMax - mMin) r + μ))²)²`. -/
theorem abs_sub_le_mnoisecor {tMin tMax r mMin mMax lamMax mu mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax)
    (hmStar : mStar ∈ Set.Ioo mMin mMax) (hm : m ∈ Set.Icc mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (halpha : 0 < alpha)
    (hstat : deriv
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      m = 0) :
    |m - mStar| ≤
      mu / r + ((‖n‖ / ‖dStar‖) / alpha) *
        ((3 * Real.sqrt 3 / (32 * Real.pi * r ^ 2)) *
          (1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2) ^ 2) := by
  let D : ℝ := 1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2
  have hD : 0 < D := by dsimp only [D]; positivity
  let lam : ℝ := mu + (‖n‖ / ‖dStar‖) * (3 * Real.sqrt 3 / (32 * Real.pi * r * alpha)) * D ^ 2
  obtain ⟨hbnd_eq, hdiv_eq⟩ := mnoisecor_aux (mu := mu) (eta := ‖n‖ / ‖dStar‖) hr halpha hD
  exact (abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_mem_Icc hrec hr hmu
    (le_add_of_nonneg_right (by positivity)) hmStar hm hwStar hwStar_ne hdStar hη hd halpha
    hstat (le_of_eq hbnd_eq)).trans_eq hdiv_eq

/-- Small-`α`, small-noise validation of Symes's `(8πrα λ_max)²` factor in `\label{eqn:mnoisecor}`
(with the repaired `3√3 / (32π r²)` constant): under `4πrα ((mMax - mMin) r + μ) ≤ 1 / √3` and
`μ + η · (3√3 / (32πrα)) (1 + (8πrα λ_max)²)² ≤ λ_max`,
`|m - m_*| ≤ μ / r + (η / α) · (3√3 / (32π r²)) (1 + (8πrα λ_max)²)²`. -/
theorem abs_sub_le_mnoisecor_small_alpha
    {tMin tMax r mMin mMax lamMax mu mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax)
    (hmStar : mStar ∈ Set.Ioo mMin mMax) (hm : m ∈ Set.Icc mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (halpha : 0 < alpha)
    (hstat : deriv
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      m = 0)
    (hsmall : 4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu) ≤ 1 / Real.sqrt 3)
    (hnoise :
      mu + (‖n‖ / ‖dStar‖) * (3 * Real.sqrt 3 / (32 * Real.pi * r * alpha)) *
        (1 + (8 * Real.pi * r * alpha * lamMax) ^ 2) ^ 2 ≤ lamMax) :
    |m - mStar| ≤
      mu / r + ((‖n‖ / ‖dStar‖) / alpha) *
        ((3 * Real.sqrt 3 / (32 * Real.pi * r ^ 2)) *
          (1 + (8 * Real.pi * r * alpha * lamMax) ^ 2) ^ 2) := by
  let D : ℝ := 1 + (8 * Real.pi * r * alpha * lamMax) ^ 2
  have hD : 0 < D := by dsimp only [D]; positivity
  let lam : ℝ := mu + (‖n‖ / ‖dStar‖) * (3 * Real.sqrt 3 / (32 * Real.pi * r * alpha)) * D ^ 2
  have hlam : mu ≤ lam := le_add_of_nonneg_right (by positivity)
  obtain ⟨hbnd_eq, hdiv_eq⟩ := mnoisecor_aux (mu := mu) (eta := ‖n‖ / ‖dStar‖) hr halpha hD
  have hden_le : (1 + (4 * Real.pi * r * alpha * (lam + mu)) ^ 2) ^ 2 ≤ D ^ 2 := by
    have hsum_nn : 0 ≤ lam + mu := by linarith [hmu.1]
    have harg_le : 4 * Real.pi * r * alpha * (lam + mu) ≤ 8 * Real.pi * r * alpha * lamMax :=
      (mul_le_mul_of_nonneg_left (by linarith [hmu.2] : lam + mu ≤ 2 * lamMax)
        (by positivity)).trans_eq (by ring)
    dsimp only [D]; gcongr
  have hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * (lam - mu) /
        (1 + (4 * Real.pi * r * alpha * (lam + mu)) ^ 2) ^ 2) := by
    rw [hbnd_eq]; have : 0 ≤ lam - mu := sub_nonneg.mpr hlam
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le) (by positivity)
  exact (abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_small_alpha_Icc hrec hr hmu hlam
    hmStar hm hwStar hwStar_ne hdStar hη hd halpha hstat hsmall hbnd).trans_eq hdiv_eq

/-- Compiling erratum disproof for Symes's unguarded Corollary `\label{thm:mnoisecor}`: even
when `w_* ≠ 0`, `0 < mMin`, `0 < α`, `‖n‖ < ‖d_*‖`, and
`2 η ≤ RHS` of `\label{eqn:mnoisebnd}` all hold, the `(8πrα λ_max)²` bound fails on a wide
slowness domain (`|m - m_*| ≥ 997`, whereas the right-hand side of `\label{eqn:mnoisecor}` is
strictly less than `20`). -/
theorem mnoisecor_symes_false :
    ¬ ∀ (tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ))
        (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → mStar ∈ Set.Ioo mMin mMax → m ∈ Set.Ioo mMin mMax →
        0 < mu → mu ≤ lam → lam ≤ lamMax →
        wStar ∈ waveletSuppSubmodule mu → wStar ≠ 0 →
        dStar = forwardOp tMin tMax r mStar wStar →
        ‖n‖ < ‖dStar‖ → 0 < alpha →
        deriv (fun m' ↦
          vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax)))
            alpha m' (dStar + n)) m = 0 →
        2 * (‖n‖ / ‖dStar‖) ≤
          (16 / (3 * Real.sqrt 3)) *
            (4 * Real.pi * r * alpha * (lam - mu) /
              (1 + (4 * Real.pi * r * alpha * (lam + mu)) ^ 2) ^ 2) →
        |m - mStar| ≤
          mu / r + ((‖n‖ / ‖dStar‖) / alpha) *
            ((3 * Real.sqrt 3 * (1 + ‖n‖ / ‖dStar‖) / (64 * Real.pi * r ^ 2)) *
              (1 + (8 * Real.pi * r * alpha * lamMax) ^ 2) ^ 2) := by
  intro hclaim
  obtain ⟨m, wStar, dStar, n, hrec, hm_ioo, hw_mem, hw_ne, hdStar, hn_norm, hn_lt, hstat,
    _, hbnd2, hm_dist⟩ := exists_wide_domain_noisy_stationary
  have hd_pos : 0 < ‖dStar‖ :=
    norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hn_lt; linarith [norm_nonneg n]
  have hη_eq : ‖n‖ / ‖dStar‖ = 1 / 10 := by rw [hn_norm, mul_div_cancel_right₀ _ hd_pos.ne']
  have h_wrong := hclaim (-5) 1005 1 1 1002 2 (3 / 2) (1 / 4) 2 m (1 / 20) wStar dStar n
    hrec (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hm_ioo (by norm_num) (by norm_num)
    (by norm_num) hw_mem hw_ne hdStar hn_lt (by norm_num) hstat (by rwa [hη_eq])
  rw [hη_eq, show ((1 / 10 : ℝ) / (1 / 20)) = 2 by norm_num] at h_wrong
  have hsqrt_le : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hfac1 : 3 * Real.sqrt 3 * (1 + 1 / 10) / (64 * Real.pi * 1 ^ 2) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
  have hfac2 : (1 + (8 * Real.pi * 1 * (1 / 20) * 2) ^ 2) ^ 2 ≤ 144 := by
    have h1 : 8 * Real.pi * 1 * (1 / 20) * 2 ≤ 16 / 5 := by linarith [Real.pi_lt_four]
    have h2 : 1 + (8 * Real.pi * 1 * (1 / 20) * 2) ^ 2 ≤ 12 := by nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg (8 * Real.pi * 1 * (1 / 20) * 2)]
  linarith [mul_le_mul hfac1 hfac2 (by positivity) (by norm_num)]

/-- Joint intended-domain non-vacuity witness on `0 < mMin`, `0 < r`, `0 < μ ≤ λ ≤ λ_max`,
`0 < α`, `w_* ≠ 0`, `n ≠ 0`, `‖n‖ < ‖d_*‖`, and `FullRecordCondition`, simultaneously satisfying
stationarity `d/dm \tilde{J}_α[m; d_* + n] = 0`, the small-`α` and small-noise conditions, and
the localization bounds `abs_sub_le_mnoisecor` and `abs_sub_le_mnoisecor_small_alpha`. -/
theorem noisyBounds_intendedWitness :
    ∃ (tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ)
      (wStar : Lp ℝ 2 (volume : Measure ℝ))
      (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
      FullRecordCondition tMin tMax r mMin mMax lamMax ∧
      0 < r ∧ 0 < mMin ∧ mStar ∈ Set.Ioo mMin mMax ∧ m ∈ Set.Ioo mMin mMax ∧
      mu ∈ Set.Ioc 0 lamMax ∧ mu ≤ lam ∧ lam ≤ lamMax ∧ lam / r < mMax - mMin ∧
      wStar ∈ waveletSuppSubmodule mu ∧ wStar ≠ 0 ∧
      dStar = forwardOp tMin tMax r mStar wStar ∧
      n ≠ 0 ∧ ‖n‖ < ‖dStar‖ ∧ 0 < alpha ∧
      deriv (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m'
          (dStar + n)) m = 0 ∧
      4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu) ≤ 1 / Real.sqrt 3 ∧
      (mu + (‖n‖ / ‖dStar‖) * (3 * Real.sqrt 3 / (32 * Real.pi * r * alpha)) *
        (1 + (8 * Real.pi * r * alpha * lamMax) ^ 2) ^ 2 ≤ lamMax) ∧
      |m - mStar| ≤ lam / r ∧
      |m - mStar| ≤
        mu / r + ((‖n‖ / ‖dStar‖) / alpha) *
          ((3 * Real.sqrt 3 / (32 * Real.pi * r ^ 2)) *
            (1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2) ^ 2) ∧
      |m - mStar| ≤
        mu / r + ((‖n‖ / ‖dStar‖) / alpha) *
          ((3 * Real.sqrt 3 / (32 * Real.pi * r ^ 2)) *
            (1 + (8 * Real.pi * r * alpha * lamMax) ^ 2) ^ 2) := by
  have hμw : (volume : Measure ℝ) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ≠ ∞ := by simp
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ)
  obtain ⟨_, hw_ne, hw_mem⟩ := indicatorConstLp_symm_props
    (mu := 1 / 2) (c := 1) (by norm_num) one_ne_zero hμw
  have hrec : FullRecordCondition (-5) 10 1 1 5 2 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  let dStar := forwardOp (-5) 10 1 2 wStar
  let n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (-5 : ℝ) 10)) := (1 / 10000 : ℝ) • dStar
  have hdStar_pos : 0 < ‖dStar‖ := by
    rw [norm_forwardOp_eq_of_fullRecordCondition hrec one_pos
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hw_mem]
    exact mul_pos (inv_pos.mpr (by positivity)) (norm_pos_iff.mpr hw_ne)
  have hdStar_ne : dStar ≠ 0 := norm_pos_iff.mp hdStar_pos
  have hn_norm : ‖n‖ = (1 / 10000) * ‖dStar‖ := by
    dsimp only [n]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hn_lt : ‖n‖ < ‖dStar‖ := by rw [hn_norm]; linarith
  have hdn_eq : dStar + n = (10001 / 10000 : ℝ) • dStar := by dsimp only [n]; module
  have hd_ne : dStar + n ≠ 0 := by rw [hdn_eq]; exact smul_ne_zero (by norm_num) hdStar_ne
  have hstat : deriv (fun m' ↦ vpmObj (-5) 10 1
      (multOp (rampLInfty (tauCutoff (-5) 10 1 1 5))) (1 / 200) m' (dStar + n)) 2 = 0 := by
    rw [deriv_vpmObj_ramp_eq_rayleigh one_pos ⟨by norm_num, by norm_num⟩ hd_ne, div_eq_zero_iff]
    left
    have hae_sq : ∀ᵐ t ∂volume.restrict (Set.Icc (-5 : ℝ) 10),
        ((dStar + n : Lp ℝ 2 _) : ℝ → ℝ) t ^ 2 =
          (Set.Icc (3 / 2 : ℝ) (5 / 2)).indicator
            (fun _ ↦ ((10001 / 10000 : ℝ) * (4 * Real.pi)⁻¹) ^ 2) t +
          (Set.Icc (3 / 2 : ℝ) (3 / 2)).indicator (fun _ ↦ (0 : ℝ)) t := by
      rw [hdn_eq]
      filter_upwards [Lp.coeFn_smul (10001 / 10000 : ℝ) dStar,
        coeFn_forwardOp_indicatorConstLp_symm (tMin := -5) (tMax := 10) (r := 1) (mu := 1 / 2)
          (m₀ := 2) (c := 1) hμw] with t hs hd_t
      rw [hs, Pi.smul_apply, smul_eq_mul, hd_t, show (2 : ℝ) * 1 - 1 / 2 = 3 / 2 by norm_num,
        show (2 : ℝ) * 1 + 1 / 2 = 5 / 2 by norm_num, mul_one, mul_one]
      by_cases hmem : t ∈ Set.Icc (3 / 2 : ℝ) (5 / 2) <;> simp [hmem, mul_pow]
    have hint0 : ∫ t in (3 / 2 : ℝ)..(5 / 2), gradMultFun 1 (1 / 200) 2 t = 0 := by
      simpa only [mul_one, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
        show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num] using
        integral_gradMultFun_symm_eq_zero 1 (1 / 200) 2 (1 / 2)
    rw [inner_gradMultOp_of_ae_indicator_sq (dStar + n)
      (Set.Icc_subset_Icc (by norm_num) (by norm_num)) (by norm_num)
      (Set.Icc_subset_Icc (by norm_num) (by norm_num)) (by norm_num) hae_sq, hint0]; ring
  have hsqrt_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hsmall : 4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2) ≤ 1 / Real.sqrt 3 :=
    (by linarith [Real.pi_lt_four] : _ ≤ (1 / 2 : ℝ)).trans
      (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hsqrt_lt).le
  have hnoise : 1 / 2 + (‖n‖ / ‖dStar‖) * (3 * Real.sqrt 3 / (32 * Real.pi * 1 * (1 / 200))) *
      (1 + (8 * Real.pi * 1 * (1 / 200) * 2) ^ 2) ^ 2 ≤ 2 := by
    rw [hn_norm, mul_div_cancel_right₀ _ hdStar_pos.ne']
    have hfac1 : 3 * Real.sqrt 3 / (32 * Real.pi * 1 * (1 / 200)) ≤ 25 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
    have hfac2 : (1 + (8 * Real.pi * 1 * (1 / 200) * 2) ^ 2) ^ 2 ≤ 2 := by
      have ha : 8 * Real.pi * 1 * (1 / 200) * 2 ≤ 8 / 25 := by linarith [Real.pi_lt_four]
      have hb : 1 + (8 * Real.pi * 1 * (1 / 200) * 2) ^ 2 ≤ 6 / 5 := by nlinarith [Real.pi_pos]
      nlinarith [sq_nonneg (8 * Real.pi * 1 * (1 / 200) * 2)]
    linarith [mul_le_mul hfac1 hfac2 (by positivity) (by norm_num)]
  have hm_ioo : (2 : ℝ) ∈ Set.Ioo (1 : ℝ) 5 := ⟨by norm_num, by norm_num⟩
  have hm_icc : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 5 := ⟨by norm_num, by norm_num⟩
  have hmu_ioc : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  exact ⟨-5, 10, 1, 1, 5, 2, 1, 1 / 2, 2, 2, 1 / 200, wStar, dStar, n, hrec, one_pos, one_pos,
    hm_ioo, hm_ioo, hmu_ioc, by norm_num, by norm_num, by norm_num, hw_mem, hw_ne, rfl,
    smul_ne_zero (by norm_num) hdStar_ne, hn_lt, by norm_num, hstat, hsmall, hnoise, by norm_num,
    abs_sub_le_mnoisecor hrec one_pos hmu_ioc hm_ioo hm_icc hw_mem hw_ne rfl hn_lt rfl
      (by norm_num) hstat,
    abs_sub_le_mnoisecor_small_alpha hrec one_pos hmu_ioc hm_ioo hm_icc hw_mem hw_ne rfl hn_lt rfl
      (by norm_num) hstat hsmall hnoise⟩

end Papers.arxiv_2110_15494

end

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

public import Papers.arxiv_2110_15494.Differentiability

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Integral

/-!
# Noise-Free Stationary Points and Inverse Problem Bounds (`arXiv:2110.15494`)

Formalization of Section 5 (`paper.ltx`, lines 715–837) of
William W. Symes, *Error Bounds for Extended Source Inversion applied to an Acoustic Transmission
Inverse Problem* (`arXiv:2110.15494`):
- strict interiority `|t - (m - m_*) r| < τ` on `[-λ, λ]` under `FullRecordCondition` and the
  resulting exact ramp-annihilator derivative formula `\label{eqn:gradfinal}`
  (`hasDerivAt_vpmObj_ramp_noiseFree`, `gradfinal_ramp_eq`) over `ℝ`, `(-λ)..λ`, and shifted
  intervals;
- gradient lower bounds `\label{thm:rampgood}` / `\label{eqn:gradbndnonoise}`:
  pointwise-distance lower bound (`abs_deriv_vpmObj_ramp_gt`), uniform domain lower bound
  (`abs_deriv_vpmObj_ramp_gt_of_mem_Icc`), small-`α` validation of the `(λ + μ)²` denominator
  (`abs_deriv_vpmObj_ramp_symes_denom_of_small_alpha`), and compiling disproof
  (`rampgood_symes_false`);
- strict stationary-point slowness localization `\label{thm:rampreallygood}`
  (`abs_sub_lt_of_deriv_vpmObj_ramp_eq_zero`, `isLocalMinOn_vpmObj_imp_abs_sub_lt`) including the
  boundary case `|(m - m_*) r| = λ`;
- noise-free inverse-problem sufficiency `\label{thm:ipnonoisesuf}` / `\label{eqn:estresidnorm}`
  (`waveletCutoffL_normalSol_eq_of_stationary`, `relError_normalSol_cutoff_le_of_stationary`,
  `norm_forwardOp_normalSol_cutoff_sub_le_of_stationary`,
  `isInverseProblemSolution_of_stationary_vpmObj_ramp`,
  `isInverseProblemSolution_of_isLocalMinOn_vpmObj_ramp`) plus `ipnonoisesuf_zero_alpha_false` and
  joint intended-domain non-vacuity checks (`noiseFree_intendedWitness`,
  `rampgood_intendedWitness`).

## Main declarations

- **Exact ramp gradient**: `abs_sub_mul_lt_tauCutoff`,
  `hasDerivAt_vpmObj_ramp_noiseFree_intervalIntegral`, `hasDerivAt_vpmObj_ramp_noiseFree`,
  `gradfinal_ramp_eq`, `gradfinal_ramp_eq_intervalIntegral`,
  `gradfinal_ramp_eq_shifted_intervalIntegral`.
- **Gradient lower bounds & errata**:
  `abs_deriv_vpmObj_ramp_gt_of_mu_lt`, `abs_deriv_vpmObj_ramp_gt`,
  `abs_deriv_vpmObj_ramp_gt_of_mem_Icc`, `abs_deriv_vpmObj_ramp_symes_denom_of_small_alpha`,
  `rampgood_symes_false`.
- **Stationary-point slowness bound**:
  `abs_sub_lt_of_deriv_vpmObj_ramp_eq_zero`, `isLocalMinOn_vpmObj_imp_abs_sub_lt`.
- **Inverse-problem sufficiency & witnesses**:
  `normalSol_mem_waveletSuppSubmodule_of_stationary`, `waveletCutoffL_normalSol_eq_of_stationary`,
  `relError_normalSol_cutoff_le_of_stationary`,
  `norm_forwardOp_normalSol_cutoff_sub_le_of_stationary`,
  `isInverseProblemSolution_of_stationary_vpmObj_ramp`,
  `isInverseProblemSolution_of_isLocalMinOn_vpmObj_ramp`, `ipnonoisesuf_zero_alpha_false`,
  `noiseFree_intendedWitness`, `rampgood_intendedWitness`.

## Source correspondence

`paper.ltx`:
- `\label{eqn:gradfinal}` (lines 744–756): `hasDerivAt_vpmObj_ramp_noiseFree`,
  `hasDerivAt_vpmObj_ramp_noiseFree_intervalIntegral`, `gradfinal_ramp_eq`,
  `gradfinal_ramp_eq_intervalIntegral`, `gradfinal_ramp_eq_shifted_intervalIntegral`.
- `\label{thm:rampgood}`, `\label{eqn:gradbndnonoise}` (lines 717–766):
  `abs_deriv_vpmObj_ramp_gt_of_mu_lt`, `abs_deriv_vpmObj_ramp_gt`,
  `abs_deriv_vpmObj_ramp_gt_of_mem_Icc`, `abs_deriv_vpmObj_ramp_symes_denom_of_small_alpha`.
- `\label{thm:rampreallygood}` (lines 768–785):
  `abs_sub_lt_of_deriv_vpmObj_ramp_eq_zero`, `isLocalMinOn_vpmObj_imp_abs_sub_lt`.
- `\label{thm:ipnonoisesuf}`, `\label{eqn:estresidnorm}` (lines 800–836):
  `normalSol_mem_waveletSuppSubmodule_of_stationary`,
  `waveletCutoffL_normalSol_eq_of_stationary`, `relError_normalSol_cutoff_le_of_stationary`,
  `norm_forwardOp_normalSol_cutoff_sub_le_of_stationary`,
  `isInverseProblemSolution_of_stationary_vpmObj_ramp`,
  `isInverseProblemSolution_of_isLocalMinOn_vpmObj_ramp`.

## Formalization Notes

- `paper.ltx`, line 748: omits the factor
  `r` inside `w_*(t + (m - m_*) r)²`, printing `w_*(t + (m - m_*))²` (contrast lines 750 and 755).
  Formalized with the factor `r` in `hasDerivAt_vpmObj_ramp_noiseFree` and `gradfinal_ramp_eq`.
- `paper.ltx`, lines 717–766: line 759 falsely deduces `-μ - λ < t` from
  `t + (m - m_*) r ∈ supp w_*` and `m > m_* + λ / r`; in reality
  `|t| ≤ |m - m_*| r + μ ≤ (mMax - mMin) r + μ`, which exceeds `λ + μ`. Hence the `(λ + μ)²`
  denominator in `\label{eqn:gradbndnonoise}` is false for large `|m - m_*| r` or large `α`
  (`rampgood_symes_false`), repaired by `abs_deriv_vpmObj_ramp_gt` and
  `abs_deriv_vpmObj_ramp_gt_of_mem_Icc`, and validated under the small-`α` regime
  `4πrα (|m - m_*| r + μ) ≤ 1 / √3` (`abs_deriv_vpmObj_ramp_symes_denom_of_small_alpha`). Also
  `μ ∈ (0, λ_max]` suffices without needing `λ ≤ λ_max` (and standing `w_* ≠ 0` is kept explicit).
- `paper.ltx`, lines 768–785: the
  proof appeals only to `\label{thm:rampgood}`, which gives `|m - m_*| ≤ λ / r` rather than strict
  `<`; `abs_sub_lt_of_deriv_vpmObj_ramp_eq_zero` handles the boundary `|(m - m_*) r| = λ` via a.e.
  strict positivity on `[-λ, λ]`.
- `paper.ltx`, lines 800–836:
  1. Omits `> 0` after `α` on line 802 (while appealing to `\label{thm:rampreallygood}`); at
     `α = 0`, `vpmObj` vanishes identically so any `m ∈ M` with `|(m - m_*) r| > 3 μ` is
     stationary while both `w_0[m; d]` and `E_λ w_0[m; d]` fail `IsInverseProblemSolution`
     (`ipnonoisesuf_zero_alpha_false`). Formalized with `0 < α` (generalized to `m ∈ [mMin, mMax]`
     for the residual bounds and without unused upper bounds `λ ≤ λ_max` or `ε < 1`).
  2. Lines 824–835 write `8π²r²α⁴` (missing `(4πr)² / ‖w_*‖²`) and an extra `‖d‖²` factor on the
     upper bound for normalized `e[m, w_α[m; d]; d]`; repaired in
     `relError_normalSol_cutoff_le_of_stationary`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15494

open MeasureTheory
open scoped ENNReal Interval

/-! ### 1. Strict Interiority and Exact Ramp Gradient -/

private lemma integrable_lp2_sq_local {μ : Measure ℝ} (d : Lp ℝ 2 μ) :
    Integrable (fun t ↦ d t ^ 2) μ := by
  refine ((Lp.memLp d).integrable_norm_rpow (by norm_num) (by norm_num)).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma integral_sq_waveletSupp_eq {lam : ℝ} (hlam : 0 < lam)
    {wStar : Lp ℝ 2 (volume : Measure ℝ)} (hwStar : wStar ∈ waveletSuppSubmodule lam) :
    ∫ t in (-lam)..lam, wStar t ^ 2 = ‖wStar‖ ^ 2 := by
  have hnorm : ∫ t : ℝ, wStar t ^ 2 = ‖wStar‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq wStar]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]
  rw [← hnorm, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine (integral_congr_ae ?_).symm
  rw [mem_waveletSuppSubmodule_iff] at hwStar
  filter_upwards [hwStar] with t ht
  by_cases hmem : t ∈ Set.Icc (-lam) lam <;> simp [hmem, ht]

private lemma integrableOn_grad_integrand {lam c s : ℝ} (wStar : Lp ℝ 2 (volume : Measure ℝ)) :
    IntegrableOn (fun t ↦ (t - s) / (1 + (c * (t - s)) ^ 2) ^ 2 * wStar t ^ 2)
      (Set.Icc (-lam) lam) volume := by
  have hcont : Continuous (fun t ↦ (t - s) / (1 + (c * (t - s)) ^ 2) ^ 2) := by
    refine (continuous_id.sub continuous_const).div ?_ (fun t ↦ by positivity)
    exact (continuous_const.add
      ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2)).pow 2
  refine (integrable_lp2_sq_local wStar).integrableOn.bdd_mul (c := lam + |s|)
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hden : 1 ≤ (1 + (c * (t - s)) ^ 2) ^ 2 := by
    have h1 : 1 ≤ 1 + (c * (t - s)) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    nlinarith
  have hts : |t - s| ≤ lam + |s| := by
    have ht_abs : |t| ≤ lam := abs_le.2 ht
    calc |t - s| ≤ |t| + |s| := abs_sub t s
      _ ≤ lam + |s| := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden)]
  exact (div_le_self (abs_nonneg _) hden).trans hts

private lemma integral_pos_of_ae_pos_on_Icc {lam : ℝ} (hlam : 0 < lam)
    {wStar : Lp ℝ 2 (volume : Measure ℝ)} (hwStar : wStar ∈ waveletSuppSubmodule lam)
    (hwStar_ne : wStar ≠ 0) {g : ℝ → ℝ}
    (hg_int : IntegrableOn (fun t ↦ g t * wStar t ^ 2) (Set.Icc (-lam) lam) volume)
    (hg_pos : ∀ᵐ t ∂volume.restrict (Set.Icc (-lam) lam), 0 < g t) :
    0 < ∫ t in (-lam)..lam, g t * wStar t ^ 2 := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-lam) lam)] fun t ↦ g t * wStar t ^ 2 :=
    hg_pos.mono fun t ht ↦ mul_nonneg ht.le (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun heq ↦ ?_
  have hzero_on := (integral_eq_zero_iff_of_nonneg_ae hnn hg_int).1 heq.symm
  have hw_on : ∀ᵐ t ∂volume, t ∈ Set.Icc (-lam) lam → wStar t = 0 := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hzero_on, hg_pos] with t h0 hgt
    exact sq_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left hgt.ne')
  rw [mem_waveletSuppSubmodule_iff] at hwStar
  have hw_ae : (wStar : ℝ → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [hw_on, hwStar] with t h1 h2
    exact if hmem : t ∈ Set.Icc (-lam) lam then h1 hmem else h2 hmem
  exact hwStar_ne (Lp.ext (hw_ae.trans (Lp.coeFn_zero ℝ 2 volume).symm))

private lemma indicator_symm_Icc_props {lam : ℝ} (hlam : 0 < lam)
    (hμ : (volume : Measure ℝ) (Set.Icc (-lam) lam) ≠ ∞) :
    let w : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμ (1 : ℝ)
    ‖w‖ = (2 * lam) ^ (1 / 2 : ℝ) ∧ w ≠ 0 ∧ w ∈ waveletSuppSubmodule lam := by
  let w : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμ (1 : ℝ)
  have hnorm : ‖w‖ = (2 * lam) ^ (1 / 2 : ℝ) := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      ENNReal.toReal_ofNat, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring_nf
  have hne : w ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm
    exact (Real.rpow_pos_of_pos (by linarith) _).ne hnorm
  exact ⟨hnorm, hne, mem_waveletSuppSubmodule_indicatorConstLp measurableSet_Icc hμ
    (Set.Subset.refl _) 1⟩

/-- Strict interiority `|t - (m - m_*) r| < τ` for all `t ∈ [-λ_max, λ_max]` whenever
`0 < r`, `m_* ∈ (mMin, mMax)`, `m ∈ [mMin, mMax]`, and `FullRecordCondition` holds. -/
theorem abs_sub_mul_lt_tauCutoff {tMin tMax r mMin mMax lamMax mStar m t : ℝ}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmStar : mStar ∈ Set.Ioo mMin mMax) (hm : m ∈ Set.Icc mMin mMax)
    (ht : t ∈ Set.Icc (-lamMax) lamMax) :
    |t - (m - mStar) * r| < tauCutoff tMin tMax r mMin mMax := by
  have hlam_nonneg : 0 ≤ lamMax := by linarith [ht.1, ht.2]
  have hm_lt : mMin * r < mStar * r ∧ mStar * r < mMax * r :=
    ⟨mul_lt_mul_of_pos_right hmStar.1 hr, mul_lt_mul_of_pos_right hmStar.2 hr⟩
  have hne : mMin * r - lamMax ≤ mMax * r + lamMax := by linarith [hm_lt.1, hm_lt.2, hlam_nonneg]
  have hle := (fullRecordCondition_iff_le hne).1 hrec
  have ht_lo : tMin - m * r < t - (m - mStar) * r := by linarith [ht.1, hm_lt.1, hle.1]
  have ht_hi : t - (m - mStar) * r < tMax - m * r := by linarith [ht.2, hm_lt.2, hle.2]
  have hsub := Icc_shift_subset_neg_tauCutoff_tauCutoff (tMin := tMin) (tMax := tMax) (r := r) hm
  exact abs_lt.2 ⟨lt_of_le_of_lt (hsub ⟨le_rfl, by linarith [ht_lo, ht_hi]⟩).1 ht_lo,
    lt_of_lt_of_le ht_hi (hsub ⟨by linarith [ht_lo, ht_hi], le_rfl⟩).2⟩

/-- Exact noise-free ramp derivative formula over `(-λ)..λ` under the full-record condition. -/
theorem hasDerivAt_vpmObj_ramp_noiseFree_intervalIntegral
    {tMin tMax r mMin mMax lamMax lam mStar m : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (alpha : ℝ) :
    HasDerivAt
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      ((-r * (4 * Real.pi * r * alpha) ^ 2 / ‖wStar‖ ^ 2) *
        ∫ t in (-lam)..lam,
          (t - (m - mStar) * r) /
            (1 + (4 * Real.pi * r * alpha * (t - (m - mStar) * r)) ^ 2) ^ 2 *
            wStar t ^ 2) m := by
  let tau := tauCutoff tMin tMax r mMin mMax
  let a := rampLInfty tau
  have hbase := hasDerivAt_vpmObj_noiseFree_intervalIntegral hrec hr hlam hmStar hwStar hwStar_ne
    hd (memW1InftyLoc_rampLInfty tau) alpha m
  refine hbase.congr_deriv ?_
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith [hlam.1]),
    intervalIntegral.integral_of_le (by linarith [hlam.1]), restrict_Ioc_eq_restrict_Icc]
  refine integral_congr_ae ?_
  have ha_shift : ∀ᵐ t ∂volume,
      (a : ℝ → ℝ) (t - (m - mStar) * r) = rampFun tau (t - (m - mStar) * r) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ)
        (-((m - mStar) * r))).quasiMeasurePreserving.tendsto_ae.eventually (coeFn_rampLInfty tau)
  filter_upwards [ae_restrict_of_ae ha_shift, ae_restrict_mem measurableSet_Icc] with t ha_eq ht
  have hlt : |t - (m - mStar) * r| < tau :=
    abs_sub_mul_lt_tauCutoff hrec hr hmStar hm (Set.Icc_subset_Icc (neg_le_neg hlam.2) hlam.2 ht)
  have hmul : rampFun tau (t - (m - mStar) * r) * rampDerivFun tau (t - (m - mStar) * r) =
      t - (m - mStar) * r := by
    rw [rampFun_mul_rampDerivFun, ite_eq_left hlt]
  have hsq : rampFun tau (t - (m - mStar) * r) ^ 2 = (t - (m - mStar) * r) ^ 2 := by
    rw [rampFun_eq_abs_of_abs_le hlt.le, sq_abs]
  have hden :
      (1 + (4 * Real.pi * r * alpha * rampFun tau (t - (m - mStar) * r)) ^ 2) ^ 2 =
        (1 + (4 * Real.pi * r * alpha * (t - (m - mStar) * r)) ^ 2) ^ 2 := by
    rw [show (4 * Real.pi * r * alpha * rampFun tau (t - (m - mStar) * r)) ^ 2 =
      (4 * Real.pi * r * alpha) ^ 2 * rampFun tau (t - (m - mStar) * r) ^ 2 by ring, hsq]; ring
  rw [ha_eq, hmul, hden]

/-- Exact noise-free ramp derivative formula over `ℝ` (`\label{eqn:gradfinal}`, with the missing
factor `r` inside `w_*(t + (m - m_*) r)²` restored). -/
theorem hasDerivAt_vpmObj_ramp_noiseFree
    {tMin tMax r mMin mMax lamMax lam mStar m : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (alpha : ℝ) :
    HasDerivAt
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      ((-r * (4 * Real.pi * r * alpha) ^ 2 / ‖wStar‖ ^ 2) *
        ∫ u : ℝ, u / (1 + (4 * Real.pi * r * alpha * u) ^ 2) ^ 2 *
          wStar (u + (m - mStar) * r) ^ 2) m := by
  refine (hasDerivAt_vpmObj_ramp_noiseFree_intervalIntegral hrec hr hlam hmStar hm hwStar
    hwStar_ne hd alpha).congr_deriv ?_
  congr 1
  have hint_eq :
      (∫ t in (-lam)..lam,
        (t - (m - mStar) * r) /
          (1 + (4 * Real.pi * r * alpha * (t - (m - mStar) * r)) ^ 2) ^ 2 * wStar t ^ 2) =
        ∫ t : ℝ, (t - (m - mStar) * r) /
          (1 + (4 * Real.pi * r * alpha * (t - (m - mStar) * r)) ^ 2) ^ 2 * wStar t ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith [hlam.1]), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    rw [mem_waveletSuppSubmodule_iff] at hwStar
    filter_upwards [hwStar] with t ht
    by_cases hmem : t ∈ Set.Icc (-lam) lam <;> simp [hmem, ht]
  rw [hint_eq, ← integral_add_right_eq_self _ ((m - mStar) * r)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp only [add_sub_cancel_right])

/-- `deriv` form of `\label{eqn:gradfinal}` over `ℝ`. -/
theorem gradfinal_ramp_eq
    {tMin tMax r mMin mMax lamMax lam mStar m : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (alpha : ℝ) :
    deriv
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m =
      (-r * (4 * Real.pi * r * alpha) ^ 2 / ‖wStar‖ ^ 2) *
        ∫ u : ℝ, u / (1 + (4 * Real.pi * r * alpha * u) ^ 2) ^ 2 *
          wStar (u + (m - mStar) * r) ^ 2 :=
  (hasDerivAt_vpmObj_ramp_noiseFree hrec hr hlam hmStar hm hwStar hwStar_ne hd alpha).deriv

/-- `deriv` form of `\label{eqn:gradfinal}` over `(-λ)..λ`. -/
theorem gradfinal_ramp_eq_intervalIntegral
    {tMin tMax r mMin mMax lamMax lam mStar m : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (alpha : ℝ) :
    deriv
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m =
      (-r * (4 * Real.pi * r * alpha) ^ 2 / ‖wStar‖ ^ 2) *
        ∫ t in (-lam)..lam,
          (t - (m - mStar) * r) /
            (1 + (4 * Real.pi * r * alpha * (t - (m - mStar) * r)) ^ 2) ^ 2 *
            wStar t ^ 2 :=
  (hasDerivAt_vpmObj_ramp_noiseFree_intervalIntegral hrec hr hlam hmStar hm hwStar hwStar_ne hd
    alpha).deriv

/-- `deriv` form of `\label{eqn:gradfinal}` over the shifted support interval
`(-(m - m_*) r - λ)..(-(m - m_*) r + λ)`. -/
theorem gradfinal_ramp_eq_shifted_intervalIntegral
    {tMin tMax r mMin mMax lamMax lam mStar m : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (alpha : ℝ) :
    deriv
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m =
      (-r * (4 * Real.pi * r * alpha) ^ 2 / ‖wStar‖ ^ 2) *
        ∫ u in (-(m - mStar) * r - lam)..(-(m - mStar) * r + lam),
          u / (1 + (4 * Real.pi * r * alpha * u) ^ 2) ^ 2 * wStar (u + (m - mStar) * r) ^ 2 := by
  rw [gradfinal_ramp_eq_intervalIntegral hrec hr hlam hmStar hm hwStar hwStar_ne hd alpha]
  congr 1
  let f : ℝ → ℝ := fun u ↦
    u / (1 + (4 * Real.pi * r * alpha * u) ^ 2) ^ 2 * wStar (u + (m - mStar) * r) ^ 2
  have hshift := intervalIntegral.integral_comp_sub_right f (a := -lam) (b := lam) ((m - mStar) * r)
  have hf_eq : (fun x ↦ f (x - (m - mStar) * r)) = fun t ↦
      (t - (m - mStar) * r) /
        (1 + (4 * Real.pi * r * alpha * (t - (m - mStar) * r)) ^ 2) ^ 2 * wStar t ^ 2 := by
    ext t; simp [f]
  rw [hf_eq, show -lam - (m - mStar) * r = -(m - mStar) * r - lam by ring,
    show lam - (m - mStar) * r = -(m - mStar) * r + lam by ring] at hshift
  exact hshift

/-! ### 2. Repaired Gradient Lower Bounds and Disproofs -/

private lemma grad_integrand_gt_of_Ioo {mu c s : ℝ} (hc : 0 < c) (hlt : mu < |s|) :
    let K := (|s| - mu) / (1 + (c * (|s| + mu)) ^ 2) ^ 2
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ t ∈ Set.Ioo (-mu) mu, K < sgn * ((t - s) / (1 + (c * (t - s)) ^ 2) ^ 2) := by
  intro K
  have hnum_pos : 0 < |s| - mu := sub_pos.mpr hlt
  have hden_lt_of : ∀ {t : ℝ}, |t - s| < |s| + mu →
      (1 + (c * (t - s)) ^ 2) ^ 2 < (1 + (c * (|s| + mu)) ^ 2) ^ 2 := by
    intro t ha1
    have hcm : c * |t - s| < c * (|s| + mu) := mul_lt_mul_of_pos_left ha1 hc
    have h0 : 0 ≤ c * |t - s| := mul_nonneg hc.le (abs_nonneg _)
    have hsq : (c * (t - s)) ^ 2 < (c * (|s| + mu)) ^ 2 := by
      rw [mul_pow, ← sq_abs (t - s), ← mul_pow]; nlinarith
    have h1 : 1 + (c * (t - s)) ^ 2 < 1 + (c * (|s| + mu)) ^ 2 := by linarith
    have h1_pos : 0 < 1 + (c * (t - s)) ^ 2 := by positivity
    nlinarith
  rcases le_or_gt 0 s with hs_nonneg | hs_neg
  · have hs_eq : |s| = s := abs_of_nonneg hs_nonneg
    refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
    have ha1 : |t - s| < |s| + mu := by
      rw [abs_of_neg (by linarith [ht.2, hs_eq])]; linarith [ht.1, hs_eq]
    have h1 := div_lt_div_of_pos_left hnum_pos (by positivity) (hden_lt_of ha1)
    have h2 := div_lt_div_of_pos_right (by linarith [ht.2, hs_eq] : |s| - mu < -(t - s))
      (by positivity : 0 < (1 + (c * (t - s)) ^ 2) ^ 2)
    simpa only [neg_one_mul, neg_div] using h1.trans h2
  · have hs_eq : |s| = -s := abs_of_neg hs_neg
    refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
    have ha1 : |t - s| < |s| + mu := by
      rw [abs_of_pos (by linarith [ht.1, hs_eq])]; linarith [ht.2, hs_eq]
    have h1 := div_lt_div_of_pos_left hnum_pos (by positivity) (hden_lt_of ha1)
    have h2 := div_lt_div_of_pos_right (by linarith [ht.1, hs_eq] : |s| - mu < t - s)
      (by positivity : 0 < (1 + (c * (t - s)) ^ 2) ^ 2)
    simpa only [one_mul] using h1.trans h2

/-- Pointwise-distance gradient lower bound for `\label{thm:rampgood}` whenever
`μ < |m - m_*| r`, without requiring `λ ≤ λ_max`. -/
theorem abs_deriv_vpmObj_ramp_gt_of_mu_lt
    {tMin tMax r mMin mMax lamMax mu mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hsep : mu < |m - mStar| * r) :
    r * (4 * Real.pi * r * alpha) ^ 2 * (|m - mStar| * r - mu) /
        (1 + (4 * Real.pi * r * alpha * (|m - mStar| * r + mu)) ^ 2) ^ 2 <
      |deriv
        (fun m' ↦
          vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
        m| := by
  let c : ℝ := 4 * Real.pi * r * alpha
  let s : ℝ := (m - mStar) * r
  let K : ℝ := (|s| - mu) / (1 + (c * (|s| + mu)) ^ 2) ^ 2
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hw_sq_pos : 0 < ‖wStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwStar_ne)
  have hs_abs : |s| = |m - mStar| * r := by rw [abs_mul, abs_of_pos hr]
  have hgrad := gradfinal_ramp_eq_intervalIntegral hrec hr hmu hmStar hm hwStar hwStar_ne hd alpha
  have h_ae_Ioo : ∀ᵐ t ∂volume.restrict (Set.Icc (-mu) mu), t ∈ Set.Ioo (-mu) mu := by
    have hae : ∀ᵐ t ∂volume, t ∉ ({-mu, mu} : Set ℝ) := by
      rw [ae_iff]
      exact measure_mono_null (fun _ h ↦ not_not.mp h)
        ((by simp : ({-mu, mu} : Set ℝ).Finite).measure_zero volume)
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t hne ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
  obtain ⟨sgn, hsgn_cases, hsgn_gt⟩ := grad_integrand_gt_of_Ioo hc_pos (hs_abs.symm ▸ hsep)
  have h_I_int := integrableOn_grad_integrand (lam := mu) (c := c) (s := s) wStar
  have h_K_int : IntegrableOn (fun t ↦ K * wStar t ^ 2) (Set.Icc (-mu) mu) volume :=
    (integrable_lp2_sq_local wStar).integrableOn.const_mul K
  have hsplit : (fun t ↦ (sgn * ((t - s) / (1 + (c * (t - s)) ^ 2) ^ 2) - K) * wStar t ^ 2) =
      fun t ↦ sgn * ((t - s) / (1 + (c * (t - s)) ^ 2) ^ 2 * wStar t ^ 2) - K * wStar t ^ 2 := by
    ext t; ring
  have hg_int :
      IntegrableOn (fun t ↦ (sgn * ((t - s) / (1 + (c * (t - s)) ^ 2) ^ 2) - K) * wStar t ^ 2)
        (Set.Icc (-mu) mu) volume := by rw [hsplit]; exact (h_I_int.const_mul sgn).sub h_K_int
  have h_pos := integral_pos_of_ae_pos_on_Icc hmu.1 hwStar hwStar_ne hg_int
    (h_ae_Ioo.mono fun t ht ↦ sub_pos.mpr (hsgn_gt t ht))
  have h_eq :
      (∫ t in (-mu)..mu, (sgn * ((t - s) / (1 + (c * (t - s)) ^ 2) ^ 2) - K) * wStar t ^ 2) =
        sgn * (∫ t in (-mu)..mu, (t - s) / (1 + (c * (t - s)) ^ 2) ^ 2 * wStar t ^ 2) -
          K * ‖wStar‖ ^ 2 := by
    rw [hsplit, intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hmu.1])).2
        (h_I_int.const_mul sgn))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hmu.1])).2 h_K_int),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sq_waveletSupp_eq hmu.1 hwStar]
  have h_abs_gt :
      K * ‖wStar‖ ^ 2 <
        |∫ t in (-mu)..mu, (t - s) / (1 + (c * (t - s)) ^ 2) ^ 2 * wStar t ^ 2| := by
    rcases hsgn_cases with rfl | rfl
    · exact (by linarith : K * ‖wStar‖ ^ 2 < _).trans_le (le_abs_self _)
    · exact (by linarith : K * ‖wStar‖ ^ 2 < -_).trans_le (neg_le_abs _)
  calc
    r * (4 * Real.pi * r * alpha) ^ 2 * (|m - mStar| * r - mu) /
        (1 + (4 * Real.pi * r * alpha * (|m - mStar| * r + mu)) ^ 2) ^ 2 =
        (r * c ^ 2 / ‖wStar‖ ^ 2) * (K * ‖wStar‖ ^ 2) := by
      dsimp only [K, c]; rw [hs_abs]; field_simp [hw_sq_pos.ne']
    _ < (r * c ^ 2 / ‖wStar‖ ^ 2) *
          |∫ t in (-mu)..mu, (t - s) / (1 + (c * (t - s)) ^ 2) ^ 2 * wStar t ^ 2| :=
        mul_lt_mul_of_pos_left h_abs_gt (by positivity)
    _ = |deriv (fun m' ↦ vpmObj tMin tMax r
          (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m| := by
        rw [hgrad, abs_mul, abs_div, neg_mul, abs_neg,
          abs_of_pos (by positivity : 0 < r * (4 * Real.pi * r * alpha) ^ 2),
          abs_of_pos hw_sq_pos]

/-- Repaired Proposition `\label{thm:rampgood}` with pointwise-distance denominator
`(|m - m_*| r + μ)²` under `μ ≤ λ < |m - m_*| r`, `w_* ∈ W_μ`, `w_* ≠ 0`, and `μ ∈ (0, λ_max]`. -/
theorem abs_deriv_vpmObj_ramp_gt
    {tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hlam : mu ≤ lam)
    (hmStar : mStar ∈ Set.Ioo mMin mMax) (hm : m ∈ Set.Icc mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hsep : lam < |m - mStar| * r) :
    r * (4 * Real.pi * r * alpha) ^ 2 * (lam - mu) /
        (1 + (4 * Real.pi * r * alpha * (|m - mStar| * r + mu)) ^ 2) ^ 2 <
      |deriv
        (fun m' ↦
          vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
        m| := by
  have hgt := abs_deriv_vpmObj_ramp_gt_of_mu_lt hrec hr hmu hmStar hm hwStar hwStar_ne hd halpha
    (hlam.trans_lt hsep)
  refine lt_of_le_of_lt ?_ hgt
  gcongr

/-- Uniform slowness-domain lower bound for `\label{thm:rampgood}` with denominator
`((mMax - mMin) r + μ)²` for all `m ∈ [mMin, mMax]`. -/
theorem abs_deriv_vpmObj_ramp_gt_of_mem_Icc
    {tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hlam : mu ≤ lam)
    (hmStar : mStar ∈ Set.Ioo mMin mMax) (hm : m ∈ Set.Icc mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hsep : lam < |m - mStar| * r) :
    r * (4 * Real.pi * r * alpha) ^ 2 * (lam - mu) /
        (1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2) ^ 2 <
      |deriv
        (fun m' ↦
          vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
        m| := by
  have hgt := abs_deriv_vpmObj_ramp_gt hrec hr hmu hlam hmStar hm hwStar hwStar_ne hd halpha hsep
  refine lt_of_le_of_lt ?_ hgt
  have hdist : |m - mStar| ≤ mMax - mMin :=
    abs_le.2 ⟨by linarith [hm.1, hmStar.2], by linarith [hm.2, hmStar.1]⟩
  have hnum : 0 ≤ r * (4 * Real.pi * r * alpha) ^ 2 * (lam - mu) := by
    have : 0 ≤ lam - mu := sub_nonneg.mpr hlam
    positivity
  have harg : 0 ≤ 4 * Real.pi * r * alpha * (|m - mStar| * r + mu) := by
    have : 0 ≤ mu := hmu.1.le
    positivity
  have harg_le : 4 * Real.pi * r * alpha * (|m - mStar| * r + mu) ≤
      4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu) := by gcongr
  have hden_le : (1 + (4 * Real.pi * r * alpha * (|m - mStar| * r + mu)) ^ 2) ^ 2 ≤
      (1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2) ^ 2 := by gcongr
  exact div_le_div_of_nonneg_left hnum (by positivity) hden_le

/-- Validation of Symes's `(λ + μ)²` denominator `\label{eqn:gradbndnonoise}` under the small-`α`
condition `4πrα (|m - m_*| r + μ) ≤ 1 / √3`. -/
theorem abs_deriv_vpmObj_ramp_symes_denom_of_small_alpha
    {tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hlam : mu ≤ lam)
    (hmStar : mStar ∈ Set.Ioo mMin mMax) (hm : m ∈ Set.Icc mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hsep : lam < |m - mStar| * r)
    (hsmall : 4 * Real.pi * r * alpha * (|m - mStar| * r + mu) ≤ 1 / Real.sqrt 3) :
    r * (4 * Real.pi * r * alpha) ^ 2 * (lam - mu) /
        (1 + (4 * Real.pi * r * alpha * (lam + mu)) ^ 2) ^ 2 <
      |deriv
        (fun m' ↦
          vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
        m| := by
  have hgt := abs_deriv_vpmObj_ramp_gt_of_mu_lt hrec hr hmu hmStar hm hwStar hwStar_ne hd halpha
    (hlam.trans_lt hsep)
  refine lt_of_le_of_lt ?_ hgt
  let c : ℝ := 4 * Real.pi * r * alpha
  let x : ℝ := |m - mStar| * r + mu
  let y : ℝ := lam + mu
  let a : ℝ := c * y
  let b : ℝ := c * x
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have ha_nonneg : 0 ≤ a := mul_nonneg hc_pos.le (by dsimp only [y]; linarith [hmu.1])
  have ha_le_b : a ≤ b := mul_le_mul_of_nonneg_left (by dsimp only [x, y]; linarith) hc_pos.le
  have hb0 : 0 ≤ b := ha_nonneg.trans ha_le_b
  have hb_sq_le : b ^ 2 ≤ 1 / 3 := by
    have hsq := (sq_le_sq₀ hb0 (one_div_nonneg.mpr (Real.sqrt_nonneg 3))).mpr hsmall
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hid :
      c * ((x - 2 * mu) * (1 + a ^ 2) ^ 2 - (y - 2 * mu) * (1 + b ^ 2) ^ 2) =
        (b - a) * (1 - 2 * a * b - a * b ^ 3 - a ^ 2 * b ^ 2 - a ^ 3 * b) +
          2 * c * mu * ((1 + b ^ 2) ^ 2 - (1 + a ^ 2) ^ 2) := by
    dsimp only [a, b]; ring
  have hab2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha_nonneg ha_le_b 2
  have h_poly_nonneg : 0 ≤ 1 - 2 * a * b - a * b ^ 3 - a ^ 2 * b ^ 2 - a ^ 3 * b := by
    have h1 : a * b ≤ b ^ 2 := by nlinarith
    have h2 : a * b ^ 3 ≤ b ^ 4 := by
      calc a * b ^ 3 ≤ b * b ^ 3 := mul_le_mul_of_nonneg_right ha_le_b (pow_nonneg hb0 3)
        _ = b ^ 4 := by ring
    have h3 : a ^ 2 * b ^ 2 ≤ b ^ 4 := by
      calc a ^ 2 * b ^ 2 ≤ b ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right hab2 (sq_nonneg b)
        _ = b ^ 4 := by ring
    have h4 : a ^ 3 * b ≤ b ^ 4 := by
      calc a ^ 3 * b ≤ b ^ 3 * b :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha_nonneg ha_le_b 3) hb0
        _ = b ^ 4 := by ring
    have hcore : 0 ≤ (1 - 3 * b ^ 2) * (1 + b ^ 2) := mul_nonneg (by linarith) (by positivity)
    linarith [show (1 - 3 * b ^ 2) * (1 + b ^ 2) = 1 - 2 * b ^ 2 - 3 * b ^ 4 by ring]
  have hmu_term : 0 ≤ 2 * c * mu * ((1 + b ^ 2) ^ 2 - (1 + a ^ 2) ^ 2) := by
    have hsq2 : (1 + a ^ 2) ^ 2 ≤ (1 + b ^ 2) ^ 2 := by gcongr
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hc_pos.le) hmu.1.le) (sub_nonneg.mpr hsq2)
  have hdiff_nonneg :
      0 ≤ (x - 2 * mu) * (1 + a ^ 2) ^ 2 - (y - 2 * mu) * (1 + b ^ 2) ^ 2 :=
    nonneg_of_mul_nonneg_right
      (hid ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr ha_le_b) h_poly_nonneg) hmu_term) hc_pos
  have hfrac :
      (lam - mu) / (1 + a ^ 2) ^ 2 ≤ (|m - mStar| * r - mu) / (1 + b ^ 2) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hx2 : x - 2 * mu = |m - mStar| * r - mu := by dsimp only [x]; ring
    have hy2 : y - 2 * mu = lam - mu := by dsimp only [y]; ring
    linarith
  calc
    r * (4 * Real.pi * r * alpha) ^ 2 * (lam - mu) /
        (1 + (4 * Real.pi * r * alpha * (lam + mu)) ^ 2) ^ 2 =
        (r * c ^ 2) * ((lam - mu) / (1 + a ^ 2) ^ 2) := by dsimp only [c, a, y]; ring
    _ ≤ (r * c ^ 2) * ((|m - mStar| * r - mu) / (1 + b ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = r * (4 * Real.pi * r * alpha) ^ 2 * (|m - mStar| * r - mu) /
          (1 + (4 * Real.pi * r * alpha * (|m - mStar| * r + mu)) ^ 2) ^ 2 := by
      dsimp only [c, b, x]; ring

/-- Compiling erratum disproof for `\label{eqn:gradbndnonoise}` (lines 717–734): even when
repaired with `w_* ≠ 0` and `0 < mMin`, the `(λ + μ)²` denominator fails for large `|m - m_*| r`
(for example at `tMin = -5`, `tMax = 25`, `r = 1`, `mMin = 1`, `mMax = 20`, `λ_max = 2`,
`λ = 1`, `μ = 1 / 2`, `m_* = 2`, `m = 10`, `α = 1`, and `w_* = 1_{[-1/2, 1/2]}`). -/
theorem rampgood_symes_false :
    ¬ ∀ (tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ)),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → mStar ∈ Set.Ioo mMin mMax → m ∈ Set.Ioo mMin mMax →
        0 < mu → mu ≤ lam → lam ≤ lamMax →
        wStar ∈ waveletSuppSubmodule mu → wStar ≠ 0 → 0 < alpha →
        lam < |m - mStar| * r →
        let d := forwardOp tMin tMax r mStar wStar
        let tau := tauCutoff tMin tMax r mMin mMax
        r * (4 * Real.pi * r * alpha) ^ 2 * (lam - mu) /
            (1 + (4 * Real.pi * r * alpha) ^ 2 * (lam + mu) ^ 2) ^ 2 <
          |deriv (fun m' ↦ vpmObj tMin tMax r (multOp (rampLInfty tau)) alpha m' d) m| := by
  intro hclaim
  have hμw : (volume : Measure ℝ) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ≠ ∞ := by
    simp [Real.volume_Icc]
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ)
  have ⟨hw_norm0, hw_ne, hw_mem⟩ :=
    indicator_symm_Icc_props (lam := (1 / 2 : ℝ)) (by norm_num) hμw
  have hw_norm : ‖wStar‖ = 1 := by simpa [wStar] using hw_norm0
  have hrec : FullRecordCondition (-5) 25 1 1 20 2 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  have h_wrong := hclaim (-5) 25 1 1 20 2 1 (1 / 2) 2 10 1 wStar hrec
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) hw_mem hw_ne (by norm_num) (by norm_num)
  dsimp only at h_wrong
  have hgrad := gradfinal_ramp_eq_intervalIntegral (lam := 1 / 2) (mStar := 2) (m := 10)
    hrec (by norm_num : (0 : ℝ) < 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ hw_mem hw_ne rfl 1
  let c : ℝ := 4 * Real.pi
  have hc_ge : (8 : ℝ) ≤ c := by dsimp only [c]; linarith [Real.two_le_pi]
  have hc_pos : 0 < c := by linarith
  let B : ℝ := (17 / 2 : ℝ) / (c ^ 2 * (15 / 2 : ℝ) ^ 2) ^ 2
  have h_int_bound :
      |∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          (t - (10 - 2) * 1) /
            (1 + (4 * Real.pi * 1 * 1 * (t - (10 - 2) * 1)) ^ 2) ^ 2 * wStar t ^ 2| ≤ B := by
    have h_pt : ∀ t ∈ Ι (-(1 / 2 : ℝ)) (1 / 2),
        ‖(t - (10 - 2) * 1) /
            (1 + (4 * Real.pi * 1 * 1 * (t - (10 - 2) * 1)) ^ 2) ^ 2 * wStar t ^ 2‖ ≤
          B * wStar t ^ 2 := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
        (Set.uIoc_subset_uIcc.trans (by rw [Set.uIcc_of_le (by norm_num)])) ht
      have hden_ge : c ^ 2 * (15 / 2 : ℝ) ^ 2 ≤
          1 + (4 * Real.pi * 1 * 1 * (t - (10 - 2) * 1)) ^ 2 := by
        have hsq : (15 / 2 : ℝ) ^ 2 ≤ (t - 8) ^ 2 := by nlinarith [ht_icc.2]
        have hc2 : c ^ 2 * (15 / 2 : ℝ) ^ 2 ≤ (4 * Real.pi * 1 * 1 * (t - (10 - 2) * 1)) ^ 2 := by
          rw [show (4 * Real.pi * 1 * 1 * (t - (10 - 2) * 1)) ^ 2 = c ^ 2 * (t - 8) ^ 2 by
            dsimp only [c]; ring]
          exact mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
        linarith
      have hden2_ge : (c ^ 2 * (15 / 2 : ℝ) ^ 2) ^ 2 ≤
          (1 + (4 * Real.pi * 1 * 1 * (t - (10 - 2) * 1)) ^ 2) ^ 2 := by
        have h0 : 0 ≤ c ^ 2 * (15 / 2 : ℝ) ^ 2 := by positivity
        nlinarith
      have hden2_pos : 0 < (1 + (4 * Real.pi * 1 * 1 * (t - (10 - 2) * 1)) ^ 2) ^ 2 := by
        positivity
      have habs_num : |t - (10 - 2) * 1| ≤ 17 / 2 := by
        rw [show t - (10 - 2) * 1 = t - 8 by ring, abs_of_neg (by linarith [ht_icc.2])]
        linarith [ht_icc.1]
      have hfrac : |t - (10 - 2) * 1| /
          (1 + (4 * Real.pi * 1 * 1 * (t - (10 - 2) * 1)) ^ 2) ^ 2 ≤ B :=
        (div_le_div_of_nonneg_right habs_num hden2_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden2_ge)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hden2_pos,
        abs_of_nonneg (sq_nonneg (wStar t))]
      exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
    have hint_B : IntervalIntegrable (fun t ↦ B * wStar t ^ 2) volume (-(1 / 2)) (1 / 2) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).2
        (integrable_lp2_sq_local wStar).integrableOn).const_mul B
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall fun t ht ↦ h_pt t (Set.Ioc_subset_uIoc ht)) hint_B
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_sq_waveletSupp_eq (by norm_num : (0 : ℝ) < 1 / 2) hw_mem, hw_norm,
      one_pow, mul_one] at hnorm_le
    simpa only [mul_one] using hnorm_le
  have h_deriv_le :
      |deriv (fun m' ↦ vpmObj (-5) 25 1
          (multOp (rampLInfty (tauCutoff (-5) 25 1 1 20))) 1 m' (forwardOp (-5) 25 1 2 wStar)) 10| ≤
        c ^ 2 * B := by
    rw [hgrad, hw_norm, abs_mul, abs_div, neg_mul, abs_neg, one_pow, abs_one, div_one,
      show |1 * (4 * Real.pi * 1 * 1) ^ 2| = c ^ 2 by
        dsimp only [c]; rw [abs_of_pos (by positivity)]; ring]
    exact mul_le_mul_of_nonneg_left h_int_bound (sq_nonneg c)
  have h_rhs_ge :
      (8 : ℝ) / (169 * c ^ 2) ≤
        1 * (4 * Real.pi * 1 * 1) ^ 2 * (1 - 1 / 2) /
          (1 + (4 * Real.pi * 1 * 1) ^ 2 * (1 + 1 / 2) ^ 2) ^ 2 := by
    have hc2_ge : (1 : ℝ) ≤ c ^ 2 := by nlinarith
    have hden2_le : (1 + c ^ 2 * (9 / 4 : ℝ)) ^ 2 ≤ (c ^ 2 * (13 / 4 : ℝ)) ^ 2 := by
      have h0 : 0 ≤ 1 + c ^ 2 * (9 / 4 : ℝ) := by positivity
      nlinarith
    rw [show 1 * (4 * Real.pi * 1 * 1) ^ 2 * (1 - 1 / 2 : ℝ) /
        (1 + (4 * Real.pi * 1 * 1) ^ 2 * (1 + 1 / 2) ^ 2) ^ 2 =
        (c ^ 2 / 2) / (1 + c ^ 2 * (9 / 4)) ^ 2 by dsimp only [c]; ring,
      ← show (c ^ 2 / 2) / (c ^ 2 * (13 / 4 : ℝ)) ^ 2 = (8 : ℝ) / (169 * c ^ 2) by
        field_simp [hc_pos.ne']; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden2_le
  have h_cmp : c ^ 2 * B < (8 : ℝ) / (169 * c ^ 2) := by
    rw [show c ^ 2 * B = (136 : ℝ) / (50625 * c ^ 2) by
        dsimp only [B]; field_simp [hc_pos.ne']; ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    linarith
  linarith

/-! ### 3. Stationary-Point Localization and Erratum -/

/-- Theorem `\label{thm:rampreallygood}` repaired with `w_* ≠ 0` and generalized to
`m ∈ [mMin, mMax]`: every stationary point of `\tilde{J}_α[·; F[m_*] w_*]` satisfies the strict
bound `|m - m_*| < λ / r` (including ruling out the boundary `|m - m_*| = λ / r`). -/
theorem abs_sub_lt_of_deriv_vpmObj_ramp_eq_zero
    {tMin tMax r mMin mMax lamMax lam mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hstat : deriv
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      m = 0) :
    |m - mStar| < lam / r := by
  by_contra hle
  have hge : lam ≤ |m - mStar| * r := (div_le_iff₀ hr).1 (not_lt.mp hle)
  let c : ℝ := 4 * Real.pi * r * alpha
  let s : ℝ := (m - mStar) * r
  have hge_s : lam ≤ |s| := by dsimp only [s]; rwa [abs_mul, abs_of_pos hr]
  have hgrad := gradfinal_ramp_eq_intervalIntegral hrec hr hlam hmStar hm hwStar hwStar_ne hd alpha
  rw [hstat] at hgrad
  have hw_sq_pos : 0 < ‖wStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwStar_ne)
  have hc_pref : -r * (4 * Real.pi * r * alpha) ^ 2 / ‖wStar‖ ^ 2 ≠ 0 := by
    intro h0
    have : 0 < r * (4 * Real.pi * r * alpha) ^ 2 / ‖wStar‖ ^ 2 := by positivity
    rw [neg_mul, neg_div, neg_eq_zero] at h0
    linarith
  have hint0 :
      ∫ t in (-lam)..lam, (t - s) / (1 + (c * (t - s)) ^ 2) ^ 2 * wStar t ^ 2 = 0 :=
    (mul_eq_zero.1 hgrad.symm).resolve_left hc_pref
  have h_ae_ne : ∀ᵐ t ∂volume.restrict (Set.Icc (-lam) lam), t ≠ s := by
    have hae : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by
      rw [ae_iff]
      exact measure_mono_null (fun _ h ↦ not_not.mp h) (measure_singleton s)
    filter_upwards [ae_restrict_of_ae hae] with t ht
    simpa only [Set.mem_singleton_iff] using ht
  have h_I_int := integrableOn_grad_integrand (lam := lam) (c := c) (s := s) wStar
  rcases le_or_gt 0 s with hs_nonneg | hs_neg
  · have hs_ge : lam ≤ s := (abs_of_nonneg hs_nonneg) ▸ hge_s
    have h_neg_int :
        0 < ∫ t in (-lam)..lam, (-(t - s) / (1 + (c * (t - s)) ^ 2) ^ 2) * wStar t ^ 2 := by
      have heq : (fun t ↦ (-(t - s) / (1 + (c * (t - s)) ^ 2) ^ 2) * wStar t ^ 2) =
          fun t ↦ -((t - s) / (1 + (c * (t - s)) ^ 2) ^ 2 * wStar t ^ 2) := by ext t; ring
      refine integral_pos_of_ae_pos_on_Icc hlam.1 hwStar hwStar_ne (heq ▸ h_I_int.neg) ?_
      filter_upwards [h_ae_ne, ae_restrict_mem measurableSet_Icc] with t hne ht
      rw [neg_div, ← neg_div, neg_sub]
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne (ht.2.trans hs_ge) hne)) (by positivity)
    have h_eq :
        ∫ t in (-lam)..lam, (-(t - s) / (1 + (c * (t - s)) ^ 2) ^ 2) * wStar t ^ 2 =
          -(∫ t in (-lam)..lam, (t - s) / (1 + (c * (t - s)) ^ 2) ^ 2 * wStar t ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ by ring)
    rw [h_eq, hint0, neg_zero] at h_neg_int
    exact lt_irrefl 0 h_neg_int
  · have hs_le : s ≤ -lam := by linarith [abs_of_neg hs_neg]
    have h_pos_int :
        0 < ∫ t in (-lam)..lam, ((t - s) / (1 + (c * (t - s)) ^ 2) ^ 2) * wStar t ^ 2 := by
      refine integral_pos_of_ae_pos_on_Icc hlam.1 hwStar hwStar_ne h_I_int ?_
      filter_upwards [h_ae_ne, ae_restrict_mem measurableSet_Icc] with t hne ht
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hs_le.trans ht.1) hne.symm)) (by positivity)
    rw [hint0] at h_pos_int
    exact lt_irrefl 0 h_pos_int

/-- Local-minimizer specialization of `\label{thm:rampreallygood}` on `(mMin, mMax)`. -/
theorem isLocalMinOn_vpmObj_imp_abs_sub_lt
    {tMin tMax r mMin mMax lamMax lam mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Ioo mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule lam) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hmin : IsLocalMinOn
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      (Set.Ioo mMin mMax) m) :
    |m - mStar| < lam / r :=
  abs_sub_lt_of_deriv_vpmObj_ramp_eq_zero hrec hr hlam hmStar (Set.Ioo_subset_Icc_self hm)
    hwStar hwStar_ne hd halpha (hmin.isLocalMin (isOpen_Ioo.mem_nhds hm)).deriv_eq_zero

/-! ### 4. Inverse-Problem Sufficiency and Witnesses -/

/-- Support preservation at a stationary point: for any `λ ≥ 2 μ`,
the normal solution `w_α[m; d]` already lies in `W_λ`. -/
theorem normalSol_mem_waveletSuppSubmodule_of_stationary
    {tMin tMax r mMin mMax lamMax mu lam mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hstat : deriv
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      m = 0)
    (hlam : 2 * mu ≤ lam) :
    normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d ∈
      waveletSuppSubmodule lam := by
  have hm_lt : |m - mStar| < mu / r :=
    abs_sub_lt_of_deriv_vpmObj_ramp_eq_zero hrec hr hmu hmStar hm hwStar hwStar_ne hd halpha hstat
  have hshift_lt : |(m - mStar) * r| < mu := by
    rw [abs_mul, abs_of_pos hr]; exact (lt_div_iff₀ hr).1 hm_lt
  have hsol_ae := coeFn_normalSol_noiseFree
    (a := rampLInfty (tauCutoff tMin tMax r mMin mMax)) hrec hr hmu hmStar hwStar alpha m
  rw [← hd] at hsol_ae
  rw [mem_waveletSuppSubmodule_iff] at hwStar ⊢
  have hw_shift : ∀ᵐ t ∂volume,
      t + (m - mStar) * r ∉ Set.Icc (-mu) mu → wStar (t + (m - mStar) * r) = 0 :=
    (measurePreserving_add_right (volume : Measure ℝ)
      ((m - mStar) * r)).quasiMeasurePreserving.tendsto_ae.eventually hwStar
  filter_upwards [hsol_ae, hw_shift] with t ht_sol ht_w hnot
  have hlam_abs : lam < |t| := not_le.1 fun hle ↦ hnot (abs_le.1 hle)
  have hmu_abs : mu < |t + (m - mStar) * r| := by
    have htri : |t| ≤ |t + (m - mStar) * r| + |(m - mStar) * r| := by
      calc |t| = |(t + (m - mStar) * r) - (m - mStar) * r| := by ring_nf
        _ ≤ |t + (m - mStar) * r| + |(m - mStar) * r| := abs_sub _ _
    linarith
  rw [ht_sol, ht_w (fun hmem ↦ hmu_abs.not_ge (abs_le.2 hmem)), mul_zero]

/-- At a stationary point, `E_λ w_α[m; d] = w_α[m; d]` for every `λ ≥ 2 μ`. -/
theorem waveletCutoffL_normalSol_eq_of_stationary
    {tMin tMax r mMin mMax lamMax mu lam mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hstat : deriv
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      m = 0)
    (hlam : 2 * mu ≤ lam) :
    waveletCutoffL lam
        (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d) =
      normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d :=
  waveletCutoffL_eq_self_of_mem
    (normalSol_mem_waveletSuppSubmodule_of_stationary hrec hr hmu hmStar hm hwStar hwStar_ne hd
      halpha hstat hlam)

/-- Tightened noise-free relative error bound (`\label{eqn:estresidnorm}`, normalized) at a
stationary point for `E_λ w_α[m; d]` (and `w_α[m; d]`). -/
theorem relError_normalSol_cutoff_le_of_stationary
    {tMin tMax r mMin mMax lamMax mu lam mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hstat : deriv
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      m = 0)
    (hlam : 2 * mu ≤ lam) :
    relError tMin tMax r m
        (waveletCutoffL lam
          (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d)) d ≤
      (1 / 2) *
        ((8 * Real.pi * r * mu * alpha) ^ 4 / (1 + (8 * Real.pi * r * mu * alpha) ^ 2) ^ 2) := by
  let tau := tauCutoff tMin tMax r mMin mMax
  let a := rampLInfty tau
  rw [waveletCutoffL_normalSol_eq_of_stationary hrec hr hmu hmStar hm hwStar hwStar_ne hd halpha
    hstat hlam, relError_normalSol_noiseFree_eq_intervalIntegral hrec hr hmu hmStar hwStar hwStar_ne
    hd alpha m]
  have hm_lt : |m - mStar| < mu / r :=
    abs_sub_lt_of_deriv_vpmObj_ramp_eq_zero hrec hr hmu hmStar hm hwStar hwStar_ne hd halpha hstat
  have hshift_lt : |(m - mStar) * r| < mu := by
    rw [abs_mul, abs_of_pos hr]; exact (lt_div_iff₀ hr).1 hm_lt
  let B : ℝ := (8 * Real.pi * r * mu * alpha) ^ 4 / (1 + (8 * Real.pi * r * mu * alpha) ^ 2) ^ 2
  have ha_shift : ∀ᵐ t ∂volume,
      (a : ℝ → ℝ) (t - (m - mStar) * r) = rampFun tau (t - (m - mStar) * r) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ)
        (-((m - mStar) * r))).quasiMeasurePreserving.tendsto_ae.eventually (coeFn_rampLInfty tau)
  have ha_ae_abs : ∀ᵐ t ∂volume.restrict (Set.Icc (-mu) mu),
      a (t - (m - mStar) * r) = |t - (m - mStar) * r| ∧ |t - (m - mStar) * r| ≤ 2 * mu := by
    filter_upwards [ae_restrict_of_ae ha_shift, ae_restrict_mem measurableSet_Icc] with t ha_eq ht
    have hlt : |t - (m - mStar) * r| < tau :=
      abs_sub_mul_lt_tauCutoff hrec hr hmStar hm (Set.Icc_subset_Icc (neg_le_neg hmu.2) hmu.2 ht)
    refine ⟨ha_eq.trans (rampFun_eq_abs_of_abs_le hlt.le), ?_⟩
    calc |t - (m - mStar) * r| ≤ |t| + |(m - mStar) * r| := abs_sub _ _
      _ ≤ mu + mu := add_le_add (abs_le.2 ht) hshift_lt.le
      _ = 2 * mu := by ring
  have h_pt :
      (fun t ↦
          a (t - (m - mStar) * r) ^ 4 /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2 * wStar t ^ 2) ≤ᵐ[
        volume.restrict (Set.Icc (-mu) mu)]
      fun t ↦ (B / (4 * Real.pi * r * alpha) ^ 4) * wStar t ^ 2 := by
    filter_upwards [ha_ae_abs] with t ⟨ha_eq, hts⟩
    rw [ha_eq]
    let y : ℝ := 4 * Real.pi * r * alpha * |t - (m - mStar) * r|
    let ymax : ℝ := 8 * Real.pi * r * mu * alpha
    have hy_le : y ≤ ymax := by
      calc y ≤ 4 * Real.pi * r * alpha * (2 * mu) := mul_le_mul_of_nonneg_left hts (by positivity)
        _ = ymax := by dsimp only [ymax]; ring
    have hy_nonneg : 0 ≤ y := by dsimp only [y]; positivity
    have hrat_le : y ^ 2 / (1 + y ^ 2) ≤ ymax ^ 2 / (1 + ymax ^ 2) := by
      have hy2_le : y ^ 2 ≤ ymax ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hrat2_le : y ^ 4 / (1 + y ^ 2) ^ 2 ≤ B := by
      have hsq : (y ^ 2 / (1 + y ^ 2)) ^ 2 ≤ (ymax ^ 2 / (1 + ymax ^ 2)) ^ 2 := by
        have : 0 ≤ y ^ 2 / (1 + y ^ 2) := by positivity
        nlinarith
      simpa only [div_pow, ← pow_mul, B, ymax] using hsq
    have hmul_eq :
        |t - (m - mStar) * r| ^ 4 /
            (1 + (4 * Real.pi * r * alpha * |t - (m - mStar) * r|) ^ 2) ^ 2 =
          (y ^ 4 / (1 + y ^ 2) ^ 2) / (4 * Real.pi * r * alpha) ^ 4 := by
      have hc : (4 * Real.pi * r * alpha) ^ 4 ≠ 0 := by positivity
      dsimp only [y]; field_simp [hc]
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hrat2_le (by positivity))
      (sq_nonneg _)
  have hintL :
      IntegrableOn
        (fun t ↦
          a (t - (m - mStar) * r) ^ 4 /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2 * wStar t ^ 2)
        (Set.Icc (-mu) mu) volume := by
    have ha_sh : AEMeasurable (fun t ↦ a (t - (m - mStar) * r))
        (volume.restrict (Set.Icc (-mu) mu)) :=
      (((Lp.aestronglyMeasurable a).comp_quasiMeasurePreserving
        (measurePreserving_add_right (volume : Measure ℝ)
          (-((m - mStar) * r))).quasiMeasurePreserving).mono_measure
        Measure.restrict_le_self).aemeasurable
    have hmeas : AEStronglyMeasurable
        (fun t ↦ a (t - (m - mStar) * r) ^ 4 /
          (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2)
        (volume.restrict (Set.Icc (-mu) mu)) :=
      (by fun_prop : AEMeasurable _ (volume.restrict (Set.Icc (-mu) mu))).aestronglyMeasurable
    refine (integrable_lp2_sq_local wStar).integrableOn.bdd_mul (c := (2 * mu) ^ 4) hmeas ?_
    filter_upwards [ha_ae_abs] with t ⟨ha_eq, hts⟩
    rw [ha_eq]
    have hden : 1 ≤ (1 + (4 * Real.pi * r * alpha * |t - (m - mStar) * r|) ^ 2) ^ 2 := by
      have h1 : 1 ≤ 1 + (4 * Real.pi * r * alpha * |t - (m - mStar) * r|) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden),
      abs_of_nonneg (pow_nonneg (abs_nonneg _) 4)]
    exact (div_le_self (by positivity) hden).trans (pow_le_pow_left₀ (abs_nonneg _) hts 4)
  have hmono :
      (∫ t in (-mu)..mu,
          a (t - (m - mStar) * r) ^ 4 /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2 * wStar t ^ 2) ≤
        ∫ t in (-mu)..mu, (B / (4 * Real.pi * r * alpha) ^ 4) * wStar t ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith [hmu.1]),
      intervalIntegral.integral_of_le (by linarith [hmu.1]), restrict_Ioc_eq_restrict_Icc]
    exact integral_mono_ae hintL ((integrable_lp2_sq_local wStar).integrableOn.const_mul _) h_pt
  rw [intervalIntegral.integral_const_mul, integral_sq_waveletSupp_eq hmu.1 hwStar] at hmono
  have hw_ne : ‖wStar‖ ≠ 0 := norm_ne_zero_iff.mpr hwStar_ne
  have hpi : 4 * Real.pi * r * alpha ≠ 0 := by positivity
  calc
    ((4 * Real.pi * r) ^ 4 * alpha ^ 4 / (2 * ‖wStar‖ ^ 2)) *
        ∫ t in (-mu)..mu,
          a (t - (m - mStar) * r) ^ 4 /
            (1 + (4 * Real.pi * r * alpha * a (t - (m - mStar) * r)) ^ 2) ^ 2 * wStar t ^ 2 ≤
        ((4 * Real.pi * r) ^ 4 * alpha ^ 4 / (2 * ‖wStar‖ ^ 2)) *
          ((B / (4 * Real.pi * r * alpha) ^ 4) * ‖wStar‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (1 / 2) * B := by field_simp [hw_ne, hpi]

/-- Relative RMS residual bound `\label{eqn:estresidnorm}` at a stationary point for
`E_λ w_α[m; d]`. -/
theorem norm_forwardOp_normalSol_cutoff_sub_le_of_stationary
    {tMin tMax r mMin mMax lamMax mu lam mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hstat : deriv
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      m = 0)
    (hlam : 2 * mu ≤ lam) :
    ‖forwardOp tMin tMax r m
        (waveletCutoffL lam
          (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d)) - d‖ ≤
      ((8 * Real.pi * r * mu * alpha) ^ 2 / (1 + (8 * Real.pi * r * mu * alpha) ^ 2)) * ‖d‖ := by
  have hrel := relError_normalSol_cutoff_le_of_stationary hrec hr hmu hmStar hm hwStar hwStar_ne hd
    halpha hstat hlam
  rw [relError_def] at hrel
  have hd_norm : ‖d‖ = (4 * Real.pi * r)⁻¹ * ‖wStar‖ := by
    rw [hd, ← restrictedForwardOp_apply tMin tMax r mu mStar ⟨wStar, hwStar⟩]
    exact norm_restrictedForwardOp_eq_of_fullRecordCondition hrec hr hmu hmStar ⟨wStar, hwStar⟩
  have hd_pos : 0 < ‖d‖ := by
    rw [hd_norm]; exact mul_pos (by positivity) (norm_pos_iff.mpr hwStar_ne)
  have hsq :
      ‖forwardOp tMin tMax r m
          (waveletCutoffL lam
            (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d)) -
          d‖ ^ 2 ≤
        (((8 * Real.pi * r * mu * alpha) ^ 2 / (1 + (8 * Real.pi * r * mu * alpha) ^ 2)) *
          ‖d‖) ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hd_pos)] at hrel
    rw [mul_pow, div_pow, ← pow_mul]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Repaired Proposition `\label{thm:ipnonoisesuf}`: at any stationary point `m ∈ (mMin, mMax)`
of `\tilde{J}_α[·; d]` with `0 < α`, `w_* ≠ 0`, `λ ≥ 2 μ`, and
`ε ≥ (8πrμα)² / (1 + (8πrμα)²)`, both `(m, w_α[m; d])` and `(m, E_λ w_α[m; d])` solve the
inverse problem `\label{eqn:probstat0}`. -/
theorem isInverseProblemSolution_of_stationary_vpmObj_ramp
    {tMin tMax r mMin mMax lamMax mu lam mStar m alpha eps : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Ioo mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hstat : deriv
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      m = 0)
    (hlam : 2 * mu ≤ lam)
    (heps : (8 * Real.pi * r * mu * alpha) ^ 2 / (1 + (8 * Real.pi * r * mu * alpha) ^ 2) ≤ eps) :
    IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m
        (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d) ∧
      IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m
        (waveletCutoffL lam
          (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d)) := by
  have hm_icc := Set.Ioo_subset_Icc_self hm
  have hmem := normalSol_mem_waveletSuppSubmodule_of_stationary hrec hr hmu hmStar hm_icc hwStar
    hwStar_ne hd halpha hstat hlam
  have hcut := waveletCutoffL_normalSol_eq_of_stationary hrec hr hmu hmStar hm_icc hwStar
    hwStar_ne hd halpha hstat hlam
  have hnorm_eps :
      ‖forwardOp tMin tMax r m
          (waveletCutoffL lam
            (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d)) -
          d‖ ≤ eps * ‖d‖ :=
    (norm_forwardOp_normalSol_cutoff_sub_le_of_stationary hrec hr hmu hmStar hm_icc
      hwStar hwStar_ne hd halpha hstat hlam).trans
      (mul_le_mul_of_nonneg_right heps (norm_nonneg d))
  rw [isInverseProblemSolution_iff, isInverseProblemSolution_iff]
  refine ⟨⟨hm, hmem, ?_⟩, ⟨hm, waveletCutoffL_mem_waveletSuppSubmodule lam _, hnorm_eps⟩⟩
  rwa [← hcut]

/-- Local-minimizer corollary of `\label{thm:ipnonoisesuf}` on `(mMin, mMax)`. -/
theorem isInverseProblemSolution_of_isLocalMinOn_vpmObj_ramp
    {tMin tMax r mMin mMax lamMax mu lam mStar m alpha eps : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Ioo mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hd : d = forwardOp tMin tMax r mStar wStar) (halpha : 0 < alpha)
    (hmin : IsLocalMinOn
      (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d)
      (Set.Ioo mMin mMax) m)
    (hlam : 2 * mu ≤ lam)
    (heps : (8 * Real.pi * r * mu * alpha) ^ 2 / (1 + (8 * Real.pi * r * mu * alpha) ^ 2) ≤ eps) :
    IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m
        (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d) ∧
      IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m
        (waveletCutoffL lam
          (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d)) :=
  isInverseProblemSolution_of_stationary_vpmObj_ramp
    hrec hr hmu hmStar hm hwStar hwStar_ne hd halpha
    (hmin.isLocalMin (isOpen_Ioo.mem_nhds hm)).deriv_eq_zero hlam heps

/-- Compiling erratum disproof for `\label{thm:ipnonoisesuf}` when `α = 0` is permitted: even
with `w_* ≠ 0`, `0 < mMin`, `λ ≤ λ_max`, and `0 < ε < 1`, both `(m, w_0[m; d])` and
`(m, E_λ w_0[m; d])` fail `IsInverseProblemSolution`. -/
theorem ipnonoisesuf_zero_alpha_false :
    (¬ ∀ (tMin tMax r mMin mMax lamMax mu lam mStar m alpha eps : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ)),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → mStar ∈ Set.Ioo mMin mMax → m ∈ Set.Ioo mMin mMax →
        mu ∈ Set.Ioc 0 lamMax → 2 * mu ≤ lam → lam ≤ lamMax →
        wStar ∈ waveletSuppSubmodule mu → wStar ≠ 0 → 0 ≤ alpha → 0 < eps → eps < 1 →
        let d := forwardOp tMin tMax r mStar wStar
        let tau := tauCutoff tMin tMax r mMin mMax
        deriv (fun m' ↦ vpmObj tMin tMax r (multOp (rampLInfty tau)) alpha m' d) m = 0 →
        (8 * Real.pi * r * mu * alpha) ^ 2 / (1 + (8 * Real.pi * r * mu * alpha) ^ 2) ≤ eps →
        IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m
          (normalSol tMin tMax r (rampLInfty tau) alpha m d)) ∧
      (¬ ∀ (tMin tMax r mMin mMax lamMax mu lam mStar m alpha eps : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ)),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → mStar ∈ Set.Ioo mMin mMax → m ∈ Set.Ioo mMin mMax →
        mu ∈ Set.Ioc 0 lamMax → 2 * mu ≤ lam → lam ≤ lamMax →
        wStar ∈ waveletSuppSubmodule mu → wStar ≠ 0 → 0 ≤ alpha → 0 < eps → eps < 1 →
        let d := forwardOp tMin tMax r mStar wStar
        let tau := tauCutoff tMin tMax r mMin mMax
        deriv (fun m' ↦ vpmObj tMin tMax r (multOp (rampLInfty tau)) alpha m' d) m = 0 →
        (8 * Real.pi * r * mu * alpha) ^ 2 / (1 + (8 * Real.pi * r * mu * alpha) ^ 2) ≤ eps →
        IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m
          (waveletCutoffL lam (normalSol tMin tMax r (rampLInfty tau) alpha m d))) := by
  have hμw : (volume : Measure ℝ) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ≠ ∞ := by
    simp [Real.volume_Icc]
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ)
  have ⟨_, hw_ne, hw_mem⟩ := indicator_symm_Icc_props (lam := (1 / 2 : ℝ)) (by norm_num) hμw
  have hrec : FullRecordCondition (-5) 10 1 (1 / 2) 5 1 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  let d := forwardOp (-5) 10 1 1 wStar
  have hd_norm : ‖d‖ = (4 * Real.pi)⁻¹ * ‖(⟨wStar, hw_mem⟩ : waveletSuppSubmodule (1 / 2))‖ := by
    have h := norm_restrictedForwardOp_eq_of_fullRecordCondition (lam := 1 / 2) (m := 1) hrec
      (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨wStar, hw_mem⟩
    rw [restrictedForwardOp_apply, mul_one] at h
    exact h
  have hd_ne : d ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hd_norm
    have hw_sub_ne : (⟨wStar, hw_mem⟩ : waveletSuppSubmodule (1 / 2)) ≠ 0 :=
      fun h ↦ hw_ne (congrArg Subtype.val h)
    have : 0 < (4 * Real.pi)⁻¹ * ‖(⟨wStar, hw_mem⟩ : waveletSuppSubmodule (1 / 2))‖ :=
      mul_pos (by positivity) (norm_pos_iff.mpr hw_sub_ne)
    linarith
  let tau := tauCutoff (-5) 10 1 (1 / 2) 5
  have hv0 : (fun m' : ℝ ↦ vpmObj (-5) 10 1 (multOp (rampLInfty tau)) 0 m' d) = fun _ ↦ 0 := by
    ext m'; rw [vpmObj_eq_integral (by norm_num) (rampLInfty tau) 0 m' hd_ne]; simp
  have hstat : deriv (fun m' : ℝ ↦ vpmObj (-5) 10 1 (multOp (rampLInfty tau)) 0 m' d) 4 = 0 := by
    rw [hv0]; simp
  have h_sol_ae := coeFn_normalSol_noiseFree (a := rampLInfty tau) (lam := 1 / 2) (mStar := 1)
    hrec (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hw_mem 0 4
  have h_w_shift :
      ∀ᵐ t ∂volume, wStar (t + (4 - 1) * 1) =
        (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) (t + 3) := by
    have hcomp := (measurePreserving_add_right (volume : Measure ℝ)
      (3 : ℝ)).quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμw) (c := (1 : ℝ)))
    filter_upwards [hcomp] with t ht
    dsimp only [wStar]
    simpa only [Function.comp_apply, show (4 - 1 : ℝ) * 1 = 3 by norm_num] using ht
  have heps_le :
      (8 * Real.pi * 1 * (1 / 2) * 0) ^ 2 / (1 + (8 * Real.pi * 1 * (1 / 2) * 0) ^ 2) ≤
        (1 / 2 : ℝ) := by norm_num
  refine ⟨fun hclaim ↦ ?_, fun hclaim ↦ ?_⟩
  · have hsol := hclaim (-5) 10 1 (1 / 2) 5 1 (1 / 2) 1 1 4 0 (1 / 2) wStar hrec
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) hw_mem hw_ne le_rfl
      (by norm_num) (by norm_num) hstat heps_le
    rw [isInverseProblemSolution_iff] at hsol
    have hmem : normalSol (-5) 10 1 (rampLInfty tau) 0 4 d ∈ waveletSuppSubmodule 1 := hsol.2.1
    rw [mem_waveletSuppSubmodule_iff] at hmem
    have hint0 :
        ∫ t in Set.Icc (-7 / 2 : ℝ) (-5 / 2),
          (normalSol (-5) 10 1 (rampLInfty tau) 0 4 d : ℝ → ℝ) t = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae hmem, ae_restrict_mem measurableSet_Icc] with t ht htm
      exact ht fun h1 ↦ by linarith [htm.2, h1.1]
    have hint1 :
        ∫ t in Set.Icc (-7 / 2 : ℝ) (-5 / 2),
          (normalSol (-5) 10 1 (rampLInfty tau) 0 4 d : ℝ → ℝ) t = 1 := by
      have hae :
          (normalSol (-5) 10 1 (rampLInfty tau) 0 4 d : ℝ → ℝ) =ᵐ[
              volume.restrict (Set.Icc (-7 / 2 : ℝ) (-5 / 2))] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_restrict_of_ae h_sol_ae, ae_restrict_of_ae h_w_shift,
          ae_restrict_mem measurableSet_Icc] with t hsol_t hw_t htm
        have htm' : t + 3 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
          ⟨by linarith [htm.1], by linarith [htm.2]⟩
        dsimp only [d] at hsol_t ⊢
        rw [hsol_t, hw_t, Set.indicator_of_mem htm']
        norm_num
      rw [integral_congr_ae hae, setIntegral_const, measureReal_def, Real.volume_Icc]
      norm_num
    linarith
  · have hsol := hclaim (-5) 10 1 (1 / 2) 5 1 (1 / 2) 1 1 4 0 (1 / 2) wStar hrec
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) hw_mem hw_ne le_rfl
      (by norm_num) (by norm_num) hstat heps_le
    rw [isInverseProblemSolution_iff] at hsol
    have hcut0 : waveletCutoffL 1 (normalSol (-5) 10 1 (rampLInfty tau) 0 4 d) = 0 := by
      refine Lp.ext ?_
      filter_upwards [coeFn_waveletCutoffL 1 (normalSol (-5) 10 1 (rampLInfty tau) 0 4 d),
        h_sol_ae, h_w_shift, Lp.coeFn_zero ℝ 2 volume] with t hc hs hw hz
      rw [hc, hz, Pi.zero_apply]
      by_cases h1 : t ∈ Set.Icc (-1 : ℝ) 1
      · have hnot : t + 3 ∉ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := fun h ↦ by linarith [h1.1, h.2]
        rw [Set.indicator_of_mem h1]; dsimp only [d] at hs ⊢
        rw [hs, hw, Set.indicator_of_notMem hnot, mul_zero]
      · exact Set.indicator_of_notMem h1 _
    have hnorm := hsol.2.2
    rw [hcut0, map_zero, zero_sub, norm_neg] at hnorm
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    linarith

/-- Non-vacuity witness on the paper's actual domain (`0 < mMin`, `0 < r`, `0 < μ < λ ≤ λ_max`,
`0 < α`, `0 < ε < 1`, `FullRecordCondition`, and non-zero symmetric wavelet `w_* = 1_{[-1, 1]}`)
jointly verifying `gradfinal_ramp_eq`, `abs_sub_lt_of_deriv_vpmObj_ramp_eq_zero`, and
`isInverseProblemSolution_of_stationary_vpmObj_ramp` at `m = m_*`. -/
theorem noiseFree_intendedWitness :
    ∃ (tMin tMax r mMin mMax lamMax lam mu mStar m alpha eps : ℝ)
      (wStar : Lp ℝ 2 (volume : Measure ℝ)),
      FullRecordCondition tMin tMax r mMin mMax lamMax ∧
      0 < r ∧ 0 < mMin ∧ mStar ∈ Set.Ioo mMin mMax ∧ m ∈ Set.Ioo mMin mMax ∧
      mu ∈ Set.Ioc 0 lamMax ∧ 2 * mu ≤ lam ∧ lam ≤ lamMax ∧
      wStar ∈ waveletSuppSubmodule mu ∧ wStar ≠ 0 ∧
      0 < alpha ∧ 0 < eps ∧ eps < 1 ∧
      ((8 * Real.pi * r * mu * alpha) ^ 2 / (1 + (8 * Real.pi * r * mu * alpha) ^ 2) ≤ eps) ∧
      deriv (fun m' ↦
        vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m'
          (forwardOp tMin tMax r mStar wStar)) m = 0 ∧
      |m - mStar| < lam / r ∧
      IsInverseProblemSolution tMin tMax r mMin mMax
        (forwardOp tMin tMax r mStar wStar) eps lam m
        (waveletCutoffL lam (normalSol tMin tMax r
          (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m
          (forwardOp tMin tMax r mStar wStar))) := by
  have hμw : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) ≠ ∞ := by simp [Real.volume_Icc]
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ)
  have ⟨_, hw_ne, hw_mem⟩ := indicator_symm_Icc_props (lam := (1 : ℝ)) (by norm_num) hμw
  have hrec : FullRecordCondition (-5) 10 1 1 5 2 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  have heps_le :
      (8 * Real.pi * 1 * 1 * (1 / 32)) ^ 2 / (1 + (8 * Real.pi * 1 * 1 * (1 / 32)) ^ 2) ≤
        (1 / 2 : ℝ) := by
    let y : ℝ := 8 * Real.pi * 1 * 1 * (1 / 32)
    have hy0 : 0 ≤ y := by dsimp only [y]; positivity
    have hy1 : y ≤ 1 := by have hpi := Real.pi_lt_four; dsimp only [y]; linarith
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; dsimp only [y] at hy2; linarith
  have hgrad := gradfinal_ramp_eq_intervalIntegral (lam := 1) (mStar := 2) (m := 2) hrec
    (by norm_num : (0 : ℝ) < 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ hw_mem hw_ne rfl (1 / 32)
  have hint0 :
      ∫ t in (-1 : ℝ)..1,
        (t - (2 - 2) * 1) /
          (1 + (4 * Real.pi * 1 * (1 / 32) * (t - (2 - 2) * 1)) ^ 2) ^ 2 * wStar t ^ 2 = 0 := by
    let g : ℝ → ℝ := fun t ↦
      t / (1 + (4 * Real.pi * 1 * (1 / 32) * t) ^ 2) ^ 2 *
        ((Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t) ^ 2
    have h_ae :
        (fun t ↦ (t - (2 - 2) * 1) /
            (1 + (4 * Real.pi * 1 * (1 / 32) * (t - (2 - 2) * 1)) ^ 2) ^ 2 * wStar t ^ 2) =ᵐ[
          volume] g := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμw)
        (c := (1 : ℝ))] with t ht
      dsimp only [g, wStar]
      rw [ht]
      simp only [sub_self, zero_mul, sub_zero]
    have h_odd : ∀ t : ℝ, g (-t) = -g t := by
      intro t
      have hind : (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) (-t) =
          (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t := by
        by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
        · simp [ht, show -t ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩]
        · have hneg : -t ∉ Set.Icc (-1 : ℝ) 1 := fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [ht, hneg]
      dsimp only [g]; rw [hind]; ring
    have hcomp := intervalIntegral.integral_comp_neg g (a := -1) (b := 1)
    simp only [neg_neg] at hcomp
    have hneg : ∫ t in (-1 : ℝ)..1, g (-t) = -(∫ t in (-1 : ℝ)..1, g t) := by
      simp_rw [h_odd, intervalIntegral.integral_neg]
    have hint_eq :
        (∫ t in (-1 : ℝ)..1,
          (t - (2 - 2) * 1) /
            (1 + (4 * Real.pi * 1 * (1 / 32) * (t - (2 - 2) * 1)) ^ 2) ^ 2 * wStar t ^ 2) =
          ∫ t in (-1 : ℝ)..1, g t :=
      intervalIntegral.integral_congr_ae (h_ae.mono fun _ h _ ↦ h)
    rw [hint_eq]
    linarith
  have hstat :
      deriv (fun m' ↦
        vpmObj (-5) 10 1 (multOp (rampLInfty (tauCutoff (-5) 10 1 1 5))) (1 / 32) m'
          (forwardOp (-5) 10 1 2 wStar)) 2 = 0 := by rw [hgrad, hint0, mul_zero]
  have h_loc := abs_sub_lt_of_deriv_vpmObj_ramp_eq_zero (lam := 2) (mStar := 2) (m := 2) hrec
    (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (waveletSuppSubmodule_mono (by norm_num : (1 : ℝ) ≤ 2) hw_mem) hw_ne rfl (by norm_num) hstat
  have h_ip := (isInverseProblemSolution_of_stationary_vpmObj_ramp (mu := 1) (lam := 2)
    (mStar := 2) (m := 2) hrec (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hw_mem hw_ne rfl (by norm_num)
    hstat (by norm_num) heps_le).2
  exact ⟨-5, 10, 1, 1, 5, 2, 2, 1, 2, 2, 1 / 32, 1 / 2, wStar,
    hrec, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hw_mem, hw_ne, by norm_num,
    by norm_num, by norm_num, heps_le, hstat, h_loc, h_ip⟩

/-- Non-vacuity witness for `abs_deriv_vpmObj_ramp_symes_denom_of_small_alpha` and
`abs_deriv_vpmObj_ramp_gt` on the paper's actual domain with `4πrα (|m - m_*| r + μ) ≤ 1 / √3`. -/
theorem rampgood_intendedWitness :
    ∃ (tMin tMax r mMin mMax lamMax lam mu mStar m alpha : ℝ)
      (wStar : Lp ℝ 2 (volume : Measure ℝ)),
      FullRecordCondition tMin tMax r mMin mMax lamMax ∧
      0 < r ∧ 0 < mMin ∧ mStar ∈ Set.Ioo mMin mMax ∧ m ∈ Set.Ioo mMin mMax ∧
      mu ∈ Set.Ioc 0 lamMax ∧ mu ≤ lam ∧ lam ≤ lamMax ∧
      wStar ∈ waveletSuppSubmodule mu ∧ wStar ≠ 0 ∧ 0 < alpha ∧
      lam < |m - mStar| * r ∧
      4 * Real.pi * r * alpha * (|m - mStar| * r + mu) ≤ 1 / Real.sqrt 3 ∧
      r * (4 * Real.pi * r * alpha) ^ 2 * (lam - mu) /
          (1 + (4 * Real.pi * r * alpha * (lam + mu)) ^ 2) ^ 2 <
        |deriv (fun m' ↦
          vpmObj tMin tMax r (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m'
            (forwardOp tMin tMax r mStar wStar)) m| := by
  have hμw : (volume : Measure ℝ) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ≠ ∞ := by
    simp [Real.volume_Icc]
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ)
  have ⟨_, hw_ne, hw_mem⟩ :=
    indicator_symm_Icc_props (lam := (1 / 2 : ℝ)) (by norm_num) hμw
  have hrec : FullRecordCondition (-5) 10 1 1 5 2 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  have hsmall : 4 * Real.pi * 1 * (1 / 100) * (|4 - 2| * 1 + 1 / 2) ≤ 1 / Real.sqrt 3 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hsqrt : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    have h1 : 4 * Real.pi * 1 * (1 / 100) * (|4 - 2| * 1 + 1 / 2) ≤ 2 / 5 := by
      rw [show |(4 : ℝ) - 2| = 2 by norm_num]; linarith
    have h2 : (2 / 5 : ℝ) ≤ 1 / Real.sqrt 3 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    exact h1.trans h2
  have hgt := abs_deriv_vpmObj_ramp_symes_denom_of_small_alpha (mu := 1 / 2) (mStar := 2) (m := 4)
    hrec (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num : (1 / 2 : ℝ) ≤ 1)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hw_mem hw_ne rfl (by norm_num)
    (by norm_num) hsmall
  exact ⟨-5, 10, 1, 1, 5, 2, 1, 1 / 2, 2, 4, 1 / 100, wStar,
    hrec, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, hw_mem, hw_ne, by norm_num,
    by norm_num, hsmall, hgt⟩

end Papers.arxiv_2110_15494

end

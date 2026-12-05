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
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Appendix: Operator Factorization and Commutator Derivation (`arXiv:2110.15494`)

Formalization of the Appendix (`paper.ltx`, lines 1250–1367) of
William W. Symes, *Error Bounds for Extended Source Inversion applied to an Acoustic Transmission
Inverse Problem* (`arXiv:2110.15494`):
- **Inner-product reduction (`\label{eqn:redsimple}`, lines 1259–1272)**:
  `extObj_normalOp_eq_sub_inner`, `extObj_eq_sub_inner_of_normalOp_eq`, `vpmObj_eq_sub_inner`
  (repaired with `1 / ‖d‖²`), and disproof `redsimple_unnormalized_false`;
- **Smoothness of `F[m] w_α[m; d]` (`\label{eqn:faw}`, lines 1283–1300)**:
  `forwardOp_normalSol_eq_normalOpEquiv`, `normalOp_isUnit_of_abs_ge`,
  `forwardOp_normalSol_eq_of_abs_ge`, `memLp_forwardOpNormalSolDeriv`, `forwardOpNormalSolDeriv`,
  `hasDerivAt_forwardOp_normalSol`, `contDiff_forwardOp_normalSol`,
  `hasDerivAt_vpmObj_of_redsimple`;
- **Factorization `D(F[m] w) δm = F[m] (Q[m] δm) w` (`\label{eqn:deriv}`,
  lines 1301–1318)**: `w1pValueL`, `w1pDerivL`, `qOp` on `H¹(ℝ) = TauCeti.W1p volume ⊤ 2`,
  skew-adjointness (`inner_w1pDerivL_eq_neg_inner_w1pDerivL`, `inner_qOp_eq_neg_inner_qOp`),
  and strong differentiability (`hasDerivAt_translateLp_of_w1p`, `hasDerivAt_forwardOp_of_w1p`,
  `forwardOp_qOp_eq_smul`, `hasFDerivAt_forwardOp_of_w1p`);
- **Commutator formula (`\label{eqn:djq}`, lines 1320–1366)**: `lpTopMul`, `w1pMult`,
  `commutatorMultOp`, `commutator_qOp_multOp_sq`, `w1p0ToDataL`, `denseRange_w1p0ToDataL`,
  `normalSolW1p`, `normalSol_mem_w1p_of_w1p0`, `hasDerivAt_normalSol_of_w1p0`,
  `deriv_vpmObj_eq_commutator_of_w1p0`, `commutator_normalSol_eq_dexpjgen`,
  `deriv_vpmObj_eq_commutator`, and `deriv_vpmObj_eq_commutator_eq_dexpjgen`.

## Formalization Notes

- `paper.ltx`, lines 1265–1271 and line
  1325: omits `1 / ‖d‖²` in `J_α` and `\tilde{J}_α` (contrast `\label{eqn:edef}`,
  `\label{eqn:jdef}` on lines 393–402), and line 1325 omits the square on
  `‖A w[m; d]‖`. Refuted in `redsimple_unnormalized_false` (`‖d‖ = 2 ≠ 1`) and repaired in
  `vpmObj_eq_sub_inner`.
- `paper.ltx`, line 1320: assumes `d ∈ H¹(ℝ)` whereas data
  `d ∈ L²([tMin, tMax])` are extended by zero outside `[tMin, tMax]` in `F[m]^T d` and
  `w_α[m; d]`; preserving `H¹(ℝ)` regularity under
  zero-extension requires `d ∈ H_0^1((tMin, tMax))` (`normalSol_mem_w1p_of_w1p0`,
  `deriv_vpmObj_eq_commutator_of_w1p0`).
- `paper.ltx`, line 1305: omits `"m ↦ F[m] w is"` before
  `"differentiable"`; line 1330 writes `D(F[m] w_α[m; d]) δm` for `(DF[m] δm) w_α[m; d]`
  (the `F[m](Dw_α δm)` term cancels against `α² ⟪A Dw_α δm, A w_α⟫` via the normal equation);
  line 1364 specializes `A^T A` to `t²` whereas `\label{eqn:dexpjgen}` holds for general `a`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15494

open MeasureTheory
open scoped ENNReal InnerProductSpace Topology Interval

/-! ### 1. Reduced Objective Inner-Product Simplification -/

/-- Algebraic inner-product identity `‖F[m] w₀ - d‖² + α² ‖A w₀‖² = ‖d‖² - ⟪d, F[m] w₀⟫` for any
solution `w₀` of the normal equation `N_α[m] w₀ = F[m]^T d`. -/
theorem extObj_normalOp_eq_sub_inner {tMin tMax r : ℝ}
    {A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)}
    {alpha m : ℝ} {w₀ : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hnorm : normalOp tMin tMax r A alpha m w₀ = forwardAdjointOp tMin tMax r m d) :
    ‖forwardOp tMin tMax r m w₀ - d‖ ^ 2 + alpha ^ 2 * ‖A w₀‖ ^ 2 =
      ‖d‖ ^ 2 - ⟪d, forwardOp tMin tMax r m w₀⟫_ℝ := by
  have hsub : ‖forwardOp tMin tMax r m w₀ - d‖ ^ 2 =
      ‖forwardOp tMin tMax r m w₀‖ ^ 2 - 2 * ⟪forwardOp tMin tMax r m w₀, d⟫_ℝ + ‖d‖ ^ 2 :=
    norm_sub_sq_real _ _
  have henergy := inner_normalOp_self tMin tMax r A alpha m w₀
  rw [hnorm, real_inner_comm, ← inner_forwardOp_eq_inner_forwardAdjointOp] at henergy
  have hcomm := real_inner_comm (forwardOp tMin tMax r m w₀) d
  linarith

/-- Normalized extended objective identity for any solution `w₀` of `N_α[m] w₀ = F[m]^T d`. -/
theorem extObj_eq_sub_inner_of_normalOp_eq {tMin tMax r : ℝ}
    {A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)}
    {alpha m : ℝ} {w₀ : Lp ℝ 2 (volume : Measure ℝ)}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hnorm : normalOp tMin tMax r A alpha m w₀ = forwardAdjointOp tMin tMax r m d) :
    extObj tMin tMax r A alpha m w₀ d =
      (1 / (2 * ‖d‖ ^ 2)) * (‖d‖ ^ 2 - ⟪d, forwardOp tMin tMax r m w₀⟫_ℝ) := by
  rw [extObj_def, relError_def, extPenalty_def, ← extObj_normalOp_eq_sub_inner hnorm]; ring

/-- Inner-product representation of the Variable Projection reduced objective
`\tilde{J}_α[m; d] = (1 / (2 ‖d‖²)) (‖d‖² - ⟪d, F[m] w_α[m; d]⟫)` (`\label{eqn:redsimple}`,
repaired with the `1 / ‖d‖²` normalization). -/
theorem vpmObj_eq_sub_inner {tMin tMax r : ℝ} (hr : 0 < r) (a : Lp ℝ ⊤ (volume : Measure ℝ))
    (alpha m : ℝ) {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    vpmObj tMin tMax r (multOp a) alpha m d =
      (1 / (2 * ‖d‖ ^ 2)) *
        (‖d‖ ^ 2 - ⟪d, forwardOp tMin tMax r m (normalSol tMin tMax r a alpha m d)⟫_ℝ) := by
  rw [vpmObj_eq_extObj_normalSol hr _ _ _ hd]
  exact extObj_eq_sub_inner_of_normalOp_eq (normalOp_normalSol_eq hr a alpha m d)

/-- Compiling erratum disproof for `\label{eqn:redsimple}` (lines 1265–1271): omitting the
`1 / ‖d‖²` normalization produces `(1/2)(‖d‖² - ⟪d, F[m] w_α[m; d]⟫) = ‖d‖² \tilde{J}_α[m; d]`,
which fails to equal `\tilde{J}_α[m; d]` whenever `‖d‖ ≠ 1` and `\tilde{J}_α[m; d] > 0`, even
under all full-record, coercivity, and `C¹` assumptions. -/
theorem redsimple_unnormalized_false :
    ¬ ∀ (tMin tMax r mMin mMax lamMax C alpha m : ℝ)
        (a : Lp ℝ ⊤ (volume : Measure ℝ))
        (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → 0 < lamMax → m ∈ Set.Ioo mMin mMax → 0 < alpha → 0 < C →
        (∀ᵐ t ∂volume, 0 ≤ a t) → (∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t) → d ≠ 0 →
        vpmObj tMin tMax r (multOp a) alpha m d =
          (1 / 2) *
            (‖d‖ ^ 2 - ⟪d, forwardOp tMin tMax r m (normalSol tMin tMax r a alpha m d)⟫_ℝ) := by
  intro hclaim
  have hμd : ((volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) 6)) (Set.Icc (3 : ℝ) 4) ≠ ∞ := by
    rw [Measure.restrict_apply measurableSet_Icc]
    exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono Set.inter_subset_left)
  let d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) 6)) :=
    indicatorConstLp 2 measurableSet_Icc hμd (2 : ℝ)
  have hd_norm : ‖d‖ = 2 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Real.norm_ofNat,
      ENNReal.toReal_ofNat, measureReal_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num)), Real.volume_Icc]
    norm_num
  have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hd_norm; norm_num at hd_norm
  have hrec : FullRecordCondition (-2) 6 1 1 5 1 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  have ha_bdd : ∀ᵐ t ∂volume, (1 : ℝ) ≤ |t| → (1 : ℝ) ≤ (rampLInfty 1 : ℝ → ℝ) t := by
    filter_upwards [coeFn_rampLInfty 1] with t ht h1; rw [ht, rampFun_def, min_eq_right h1]
  have h_wrong := hclaim (-2) 6 1 1 5 1 1 1 2 (rampLInfty 1) d hrec
    (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
    (by norm_num) ((coeFn_rampLInfty 1).mono fun t ht ↦ by
      rw [ht, rampFun_def]; exact le_min (abs_nonneg t) zero_le_one) ha_bdd hd_ne
  have h_right := vpmObj_eq_sub_inner (tMin := -2) (tMax := 6) (r := (1 : ℝ)) (by norm_num)
    (rampLInfty 1) 1 2 hd_ne
  have h_int := vpmObj_eq_integral (tMin := -2) (tMax := 6) (r := 1) (by norm_num)
    (rampLInfty 1) 1 2 hd_ne
  let c_lb : ℝ := (4 * Real.pi) ^ 2 / (1 + (4 * Real.pi) ^ 2) * 4
  let g : ℝ → ℝ := (Set.Icc (3 : ℝ) 4).indicator (fun _ ↦ c_lb)
  have hg_int : IntegrableOn g (Set.Icc (-2 : ℝ) 6) volume :=
    (integrableOn_const (by simp [Real.volume_Icc] :
      (volume : Measure ℝ) (Set.Icc (-2 : ℝ) 6) ≠ ∞)).indicator measurableSet_Icc
  have hg_val : ∫ t in Set.Icc (-2 : ℝ) 6, g t = c_lb := by
    rw [setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num)),
      setIntegral_const, measureReal_def, Real.volume_Icc]
    norm_num [c_lb]
  have hae_shift :
      ∀ᵐ t ∂volume, (rampLInfty 1 : ℝ → ℝ) (t - 2 * 1) = rampFun 1 (t - 2 * 1) := by
    simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ)
      (-(2 * (1 : ℝ)))).quasiMeasurePreserving.tendsto_ae.eventually (coeFn_rampLInfty 1)
  have hae_le : g ≤ᵐ[volume.restrict (Set.Icc (-2 : ℝ) 6)]
      fun t ↦ (4 * Real.pi * 1 * 1 * (rampLInfty 1 : ℝ → ℝ) (t - 2 * 1)) ^ 2 /
        (1 + (4 * Real.pi * 1 * 1 * (rampLInfty 1 : ℝ → ℝ) (t - 2 * 1)) ^ 2) * d t ^ 2 := by
    filter_upwards [ae_restrict_of_ae hae_shift,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμd) (c := (2 : ℝ))]
      with t ha_eq hd_eq
    rw [ha_eq, hd_eq]
    by_cases ht : t ∈ Set.Icc (3 : ℝ) 4
    · have hge1 : 1 ≤ |t - 2 * 1| := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
      rw [rampFun_def, min_eq_right hge1]
      simp only [g, Set.indicator_of_mem ht, mul_one, c_lb]; linarith
    · simp [g, ht]
  have hI_pos : 0 < ∫ t in (-2 : ℝ)..6,
      (4 * Real.pi * 1 * 1 * (rampLInfty 1 : ℝ → ℝ) (t - 2 * 1)) ^ 2 /
        (1 + (4 * Real.pi * 1 * 1 * (rampLInfty 1 : ℝ → ℝ) (t - 2 * 1)) ^ 2) * d t ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
    exact (by dsimp only [c_lb]; positivity : 0 < c_lb).trans_le (hg_val.symm.trans_le
      (integral_mono_ae hg_int (integrableOn_vpmObj_integrand (-2) 6 1 (rampLInfty 1) 1 2 d)
        hae_le))
  let X := ‖d‖ ^ 2 - ⟪d, forwardOp (-2) 6 1 2 (normalSol (-2) 6 1 (rampLInfty 1) 1 2 d)⟫_ℝ
  have h1 := h_right.symm.trans h_int
  have hrel : (1 / (2 * ‖d‖ ^ 2)) * X = (1 / 2) * X := h_right.symm.trans h_wrong
  dsimp only [X] at h1 hrel; rw [hd_norm] at h1 hrel; linarith

/-! ### 2. Representation and Differentiability of `F[m] w_α[m; d]` -/

/-- Representation `F[m] w_α[m; d] = F[m] (F[m]^T F[m] + α² A^T A)^{-1} F[m]^T d` via the
explicit continuous linear equivalence `normalOpEquiv`. -/
theorem forwardOp_normalSol_eq_normalOpEquiv {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_bdd : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ a t)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    forwardOp tMin tMax r m (normalSol tMin tMax r a alpha m d) =
      forwardOp tMin tMax r m
        ((normalOpEquiv hrec hr hm halpha hC ha_bdd).symm (forwardAdjointOp tMin tMax r m d)) :=
  congrArg (forwardOp tMin tMax r m)
    (normalOpEquiv_symm_apply_forwardAdjointOp hrec hr hm halpha hC ha_bdd d).symm

/-- Invertibility of `N_α[m]` under the signed lower bound `|a(t)| ≥ C` for `|t| ≥ λ_max`
(covering `a(t) = t` on `[-τ, τ]` and `|a(t)| ≥ τ` for `|t| ≥ τ`). -/
theorem normalOp_isUnit_of_abs_ge {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_abs : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ |a t|) :
    IsUnit (normalOp tMin tMax r (multOp a) alpha m) := by
  let absA : Lp ℝ ⊤ (volume : Measure ℝ) := (Lp.memLp a).abs.toLp (fun t ↦ |a t|)
  have habs_ae : (absA : ℝ → ℝ) =ᵐ[volume] fun t ↦ |a t| := (Lp.memLp a).abs.coeFn_toLp
  have hsq_eq : (multOp a).comp (multOp a) = (multOp absA).comp (multOp absA) := by
    ext w : 1; refine Lp.ext ?_
    filter_upwards [coeFn_multOp a (multOp a w), coeFn_multOp a w,
      coeFn_multOp absA (multOp absA w), coeFn_multOp absA w, habs_ae] with t h1 h2 h3 h4 ha
    simp only [ContinuousLinearMap.comp_apply] at *
    rw [h1, h2, h3, h4, ha, ← mul_assoc, ← mul_assoc, ← sq, ← sq, sq_abs]
  rw [show normalOp tMin tMax r (multOp a) alpha m = normalOp tMin tMax r (multOp absA) alpha m
    from by rw [normalOp_multOp_eq hr, normalOp_multOp_eq hr, hsq_eq]
  ]
  exact normalOp_isUnit hrec hr hm halpha hC (by
    filter_upwards [ha_abs, habs_ae] with t ht ha hlam; rw [ha]; exact ht hlam)

/-- `F[m] w_α[m; d] = F[m] (N_α[m])⁻¹ (F[m]^T d)` expressed via the unit inverse of `N_α[m]`
under the signed coercivity condition `|a(t)| ≥ C` for `|t| ≥ λ_max`. -/
theorem forwardOp_normalSol_eq_of_abs_ge {tMin tMax r mMin mMax lamMax C alpha m : ℝ}
    {a : Lp ℝ ⊤ (volume : Measure ℝ)}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hm : m ∈ Set.Icc mMin mMax) (halpha : 0 < alpha) (hC : 0 < C)
    (ha_abs : ∀ᵐ t ∂volume, lamMax ≤ |t| → C ≤ |a t|)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    forwardOp tMin tMax r m (normalSol tMin tMax r a alpha m d) =
      forwardOp tMin tMax r m
        ((normalOp_isUnit_of_abs_ge hrec hr hm halpha hC ha_abs).unit⁻¹.val
          (forwardAdjointOp tMin tMax r m d)) := by
  let u := (normalOp_isUnit_of_abs_ge hrec hr hm halpha hC ha_abs).unit
  have hu_val : (u : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) =
      normalOp tMin tMax r (multOp a) alpha m := rfl
  have hinv : (u.inv : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
      (forwardAdjointOp tMin tMax r m d) = normalSol tMin tMax r a alpha m d := by
    rw [← normalOp_normalSol_eq hr a alpha m d, ← hu_val]
    exact DFunLike.congr_fun u.inv_val (normalSol tMin tMax r a alpha m d)
  exact congrArg (forwardOp tMin tMax r m) hinv.symm

private lemma ae_bound_memLp_top_aux {μ : Measure ℝ} {f : ℝ → ℝ} (hf : MemLp f ⊤ μ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ u ∂μ, |f u| ≤ K := by
  have hlt : eLpNorm f ⊤ μ ≠ ⊤ := hf.eLpNorm_lt_top.ne
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hlt
  refine ⟨(eLpNormEssSup f μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with u hu
  have h := ENNReal.toReal_mono hlt hu
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h

private lemma forall_abs_le_of_continuous_memLp_top {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lp : MemLp f ⊤ (volume : Measure ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, |f u| ≤ K := by
  obtain ⟨K, hK_nonneg, hK⟩ := ae_bound_memLp_top_aux hf_lp
  refine ⟨K, hK_nonneg, fun u ↦ ?_⟩
  have hemp : {x : ℝ | K < |f x|} = ∅ :=
    (isOpen_lt continuous_const hf_cont.abs).measure_eq_zero_iff volume |>.1
      (by rw [ae_iff] at hK; simpa only [not_le] using hK)
  by_contra hlt
  exact Set.eq_empty_iff_forall_notMem.1 hemp u (not_le.mp hlt)

private lemma hasDerivAt_phiInv (c y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 + (c * x) ^ 2)⁻¹)
      (-2 * c ^ 2 * y / (1 + (c * y) ^ 2) ^ 2) y := by
  have hl : HasDerivAt (fun x : ℝ ↦ c * x) c y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul c
  have h1 : HasDerivAt (fun x : ℝ ↦ (c * x) ^ 2) (2 * c ^ 2 * y) y :=
    (hl.pow 2).congr_deriv (by ring)
  exact ((h1.const_add 1).inv (by positivity)).congr_deriv (by ring)

private lemma abs_phiInv_deriv_le (c y : ℝ) :
    |(-2 * c ^ 2 * y / (1 + (c * y) ^ 2) ^ 2)| ≤ |c| := by
  have hden : 0 < (1 + (c * y) ^ 2) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have h2cy : 2 * |c * y| ≤ (1 + (c * y) ^ 2) ^ 2 := by
    nlinarith [sq_abs (c * y), sq_nonneg (1 - |c * y|), sq_nonneg (c * y)]
  rw [show |-2 * c ^ 2 * y| = |c| * (2 * |c * y|) by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_pow, abs_mul c y]; ring]
  exact mul_le_mul_of_nonneg_left h2cy (abs_nonneg c)

private lemma abs_normalSol_kernel_deriv_le (r c u u' : ℝ) :
    |2 * r * c ^ 2 * (u * u') / (1 + (c * u) ^ 2) ^ 2| ≤ |r| * |c| * |u'| := by
  have heq : 2 * r * c ^ 2 * (u * u') / (1 + (c * u) ^ 2) ^ 2 =
      (-r) * (-2 * c ^ 2 * u / (1 + (c * u) ^ 2) ^ 2) * u' := by ring
  rw [heq, abs_mul, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_phiInv_deriv_le c u) (abs_nonneg r)) (abs_nonneg u')

/-- `MemLp` verification for the `m`-derivative of `F[m] w_α[m; d]` in `L²([tMin, tMax])`. -/
theorem memLp_forwardOpNormalSolDeriv (tMin tMax r : ℝ)
    {a0 a0' : ℝ → ℝ} (ha0 : AEStronglyMeasurable a0 (volume : Measure ℝ))
    (ha0' : MemLp a0' ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    MemLp
      (fun t ↦ 2 * r * (4 * Real.pi * r * alpha) ^ 2 * (a0 (t - m * r) * a0' (t - m * r)) /
        (1 + (4 * Real.pi * r * alpha * a0 (t - m * r)) ^ 2) ^ 2 * d t)
      2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) := by
  let c : ℝ := 4 * Real.pi * r * alpha
  let μI := (volume : Measure ℝ).restrict (Set.Icc tMin tMax)
  have hq := measurePreserving_add_right (volume : Measure ℝ) (-(m * r))
  have ha0_sh : AEStronglyMeasurable (fun t ↦ a0 (t - m * r)) μI := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (ha0.comp_quasiMeasurePreserving hq.quasiMeasurePreserving).mono_measure
        Measure.restrict_le_self
  have ha0'_sh_lp : MemLp (fun t ↦ a0' (t - m * r)) ⊤ μI :=
    MemLp.mono_measure Measure.restrict_le_self (by
      simpa only [sub_eq_add_neg, Function.comp_def] using ha0'.comp_measurePreserving hq)
  obtain ⟨K₁, _, hK₁⟩ := ae_bound_memLp_top_aux ha0'_sh_lp
  have hmult_meas : AEStronglyMeasurable
      (fun t ↦ 2 * r * c ^ 2 * (a0 (t - m * r) * a0' (t - m * r)) /
        (1 + (c * a0 (t - m * r)) ^ 2) ^ 2) μI :=
    ((aemeasurable_const.mul (ha0_sh.aemeasurable.mul
      ha0'_sh_lp.aestronglyMeasurable.aemeasurable)).div ((aemeasurable_const.add
        ((aemeasurable_const.mul ha0_sh.aemeasurable).pow_const 2)).pow_const
        2)).aestronglyMeasurable
  let M : ℝ := |r| * |c| * K₁
  have hM : 0 ≤ M := by positivity
  refine MemLp.of_le ((Lp.memLp d).const_mul M) (hmult_meas.mul (Lp.aestronglyMeasurable d)) ?_
  filter_upwards [hK₁] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right
    ((abs_normalSol_kernel_deriv_le r c _ _).trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (abs_nonneg _)

/-- The `L²([tMin, tMax])` derivative of `m ↦ F[m] w_α[m; d]` when `a` has `C¹` representative
`a0` with `a0' ∈ L∞(ℝ)`. -/
def forwardOpNormalSolDeriv (tMin tMax r : ℝ) {a0 a0' : ℝ → ℝ}
    (ha0 : AEStronglyMeasurable a0 (volume : Measure ℝ))
    (ha0' : MemLp a0' ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) :=
  (memLp_forwardOpNormalSolDeriv tMin tMax r ha0 ha0' alpha m d).toLp _

theorem forwardOpNormalSolDeriv_def (tMin tMax r : ℝ) {a0 a0' : ℝ → ℝ}
    (ha0 : AEStronglyMeasurable a0 (volume : Measure ℝ))
    (ha0' : MemLp a0' ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    forwardOpNormalSolDeriv tMin tMax r ha0 ha0' alpha m d =
      (memLp_forwardOpNormalSolDeriv tMin tMax r ha0 ha0' alpha m d).toLp _ := by rfl

theorem coeFn_forwardOpNormalSolDeriv (tMin tMax r : ℝ) {a0 a0' : ℝ → ℝ}
    (ha0 : AEStronglyMeasurable a0 (volume : Measure ℝ))
    (ha0' : MemLp a0' ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    (forwardOpNormalSolDeriv tMin tMax r ha0 ha0' alpha m d : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Icc tMin tMax)]
      fun t ↦ 2 * r * (4 * Real.pi * r * alpha) ^ 2 * (a0 (t - m * r) * a0' (t - m * r)) /
        (1 + (4 * Real.pi * r * alpha * a0 (t - m * r)) ^ 2) ^ 2 * d t :=
  (memLp_forwardOpNormalSolDeriv tMin tMax r ha0 ha0' alpha m d).coeFn_toLp

private lemma tendsto_lp_of_sq_dominated {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {μI : Measure ℝ} {F : α → Lp ℝ 2 μI} {F₀ d : Lp ℝ 2 μI} {e : α → ℝ → ℝ} {M : ℝ}
    (hF : ∀ᶠ y in l, ((F y - F₀ : Lp ℝ 2 μI) : ℝ → ℝ) =ᵐ[μI] fun t ↦ e y t * d t)
    (he_cont : ∀ᶠ y in l, Continuous (e y)) (he_bd : ∀ᶠ y in l, ∀ t : ℝ, |e y t| ≤ M)
    (he_lim : ∀ t : ℝ, Filter.Tendsto (fun y ↦ e y t) l (𝓝 0)) : Filter.Tendsto F l (𝓝 F₀) := by
  have hnorm_sq : ∀ᶠ y in l, ‖F y - F₀‖ ^ 2 = ∫ t, (e y t) ^ 2 * d t ^ 2 ∂μI := by
    filter_upwards [hF] with y hy
    rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
    filter_upwards [hy] with t ht; rw [ht, Real.norm_eq_abs, sq_abs]; ring
  have hB_int : Integrable (fun t ↦ M ^ 2 * d t ^ 2) μI :=
    (((Lp.memLp d).integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs])).const_mul _
  have he_meas : ∀ᶠ y in l, AEStronglyMeasurable (fun t ↦ (e y t) ^ 2 * d t ^ 2) μI :=
    he_cont.mono fun y hy ↦ (((hy.pow 2).aestronglyMeasurable.aemeasurable).mul
      ((Lp.aestronglyMeasurable d).aemeasurable.pow_const 2)).aestronglyMeasurable
  have h_bd : ∀ᶠ y in l, ∀ᵐ t ∂μI, ‖(e y t) ^ 2 * d t ^ 2‖ ≤ M ^ 2 * d t ^ 2 := by
    filter_upwards [he_bd] with y hy; refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      ← sq_abs (e y t)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hy t) 2) (sq_nonneg _)
  have h_lim : ∀ᵐ t ∂μI, Filter.Tendsto (fun y ↦ (e y t) ^ 2 * d t ^ 2) l (𝓝 0) :=
    Filter.Eventually.of_forall fun t ↦ by
      simpa only [zero_pow two_ne_zero, zero_mul] using ((he_lim t).pow 2).mul_const (d t ^ 2)
  have hint := tendsto_integral_filter_of_dominated_convergence (fun t ↦ M ^ 2 * d t ^ 2)
    he_meas h_bd hB_int h_lim
  rw [integral_zero] at hint
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp
      (hint.congr' (hnorm_sq.mono fun _ h ↦ h.symm))).congr
      (fun y ↦ Real.sqrt_sq (norm_nonneg _)))

/-- Differentiability (`HasDerivAt`) of `m ↦ F[m] w_α[m; d]` in `L²([tMin, tMax])` for `C¹`
multiplier `a0` with `a0, deriv a0 ∈ L∞(ℝ)`. -/
theorem hasDerivAt_forwardOp_normalSol {tMin tMax r : ℝ} (hr : 0 < r)
    {a0 : ℝ → ℝ} (ha0 : ContDiff ℝ 1 a0) (ha0_lp : MemLp a0 ⊤ (volume : Measure ℝ))
    (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    HasDerivAt
      (fun m' ↦ forwardOp tMin tMax r m' (normalSol tMin tMax r (ha0_lp.toLp a0) alpha m' d))
      (forwardOpNormalSolDeriv tMin tMax r ha0.continuous.aestronglyMeasurable ha0'_lp alpha m d)
      m := by
  let a := ha0_lp.toLp a0; let c : ℝ := 4 * Real.pi * r * alpha
  let μI := (volume : Measure ℝ).restrict (Set.Icc tMin tMax)
  let g : ℝ → ℝ := fun u ↦ (1 + (c * a0 u) ^ 2)⁻¹
  let g' : ℝ → ℝ := fun u ↦ (-2 * c ^ 2 * a0 u / (1 + (c * a0 u) ^ 2) ^ 2) * deriv a0 u
  obtain ⟨K₁, _, hK₁⟩ :=
    forall_abs_le_of_continuous_memLp_top (ha0.continuous_deriv le_rfl) ha0'_lp
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦
    (hasDerivAt_phiInv c (a0 u)).comp u (ha0.differentiable one_ne_zero u).hasDerivAt
  have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ (|c| * K₁) * |x - y| := fun x y ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ (hg_deriv u).differentiableAt) (fun u _ ↦ by
        rw [(hg_deriv u).deriv, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_phiInv_deriv_le c _) (hK₁ u) (abs_nonneg _) (abs_nonneg _))
      trivial trivial
  let F : ℝ → Lp ℝ 2 μI :=
    fun m' ↦ forwardOp tMin tMax r m' (normalSol tMin tMax r a alpha m' d)
  let DF :=
    forwardOpNormalSolDeriv tMin tMax r ha0.continuous.aestronglyMeasurable ha0'_lp alpha m d
  have hF_ae : ∀ m' : ℝ, (F m' : ℝ → ℝ) =ᵐ[μI] fun t ↦ g (t - m' * r) * d t := fun m' ↦ by
    have ha_sh : (fun t ↦ (a : ℝ → ℝ) (t - m' * r)) =ᵐ[volume] fun t ↦ a0 (t - m' * r) := by
      simpa only [sub_eq_add_neg, Function.comp_def] using (measurePreserving_add_right
        (volume : Measure ℝ) (-(m' * r))).quasiMeasurePreserving.ae_eq_comp ha0_lp.coeFn_toLp
    filter_upwards [coeFn_forwardOp_normalSol hr a alpha m' d, ae_restrict_of_ae ha_sh]
      with t h1 h2; rw [h1, h2]
  have hDF_ae : (DF : ℝ → ℝ) =ᵐ[μI] fun t ↦ (-r * g' (t - m * r)) * d t := by
    filter_upwards [coeFn_forwardOpNormalSolDeriv tMin tMax r
      ha0.continuous.aestronglyMeasurable ha0'_lp alpha m d] with t ht
    rw [ht]; dsimp only [g', c]; ring
  let e : ℝ → ℝ → ℝ :=
    fun h t ↦ h⁻¹ * (g (t - (m + h) * r) - g (t - m * r)) - (-r * g' (t - m * r))
  refine hasDerivAt_iff_tendsto_slope_zero.mpr (tendsto_lp_of_sq_dominated
    (d := d) (e := e) (M := 2 * |c| * K₁ * r) ?_ ?_ ?_ ?_)
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (F (m + h) - F m)) DF,
      Lp.coeFn_smul h⁻¹ (F (m + h) - F m), Lp.coeFn_sub (F (m + h)) (F m),
      hF_ae (m + h), hF_ae m, hDF_ae] with t h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, h6]
    dsimp only [e]; ring
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    dsimp only [e, g, g']; fun_prop (disch := exact fun _ ↦ by positivity)
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0) t
    have hq_bd : |h⁻¹ * (g (t - (m + h) * r) - g (t - m * r))| ≤ |c| * K₁ * r := by
      have hsub : |(t - (m + h) * r) - (t - m * r)| = |h| * r := by
        rw [show (t - (m + h) * r) - (t - m * r) = -(h * r) by ring, abs_neg, abs_mul,
          abs_of_pos hr]
      have h0 := abs_ne_zero.mpr hh
      rw [abs_mul, abs_inv]
      calc |h|⁻¹ * |g (t - (m + h) * r) - g (t - m * r)|
        _ ≤ |h|⁻¹ * ((|c| * K₁) * (|h| * r)) :=
          mul_le_mul_of_nonneg_left (hsub ▸ hg_lip _ _) (inv_nonneg.mpr (abs_nonneg h))
        _ = |c| * K₁ * r := by field_simp [h0]
    have hDg_bd : |-r * g' (t - m * r)| ≤ |c| * K₁ * r := by
      rw [abs_mul, abs_neg, abs_of_pos hr]
      have h1 : |g' (t - m * r)| ≤ |c| * K₁ := by
        dsimp only [g']; rw [abs_mul]
        exact mul_le_mul (abs_phiInv_deriv_le c _) (hK₁ _) (abs_nonneg _) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left h1 hr.le).trans_eq (by ring)
    exact (abs_sub _ _).trans (by linarith [hq_bd, hDg_bd])
  · intro t
    have hlin : HasDerivAt (fun h : ℝ ↦ t - (m + h) * r) (-r) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_add m).mul_const r).const_sub t
    simpa only [Function.comp_def, zero_add, add_zero, mul_zero, sub_zero, smul_eq_mul,
      mul_comm (g' (t - m * r)) (-r), sub_self] using (hasDerivAt_iff_tendsto_slope_zero.mp
        ((hg_deriv (t - m * r)).comp_of_eq 0 hlin (by ring))).sub_const (g' (t - m * r) * -r)

/-- `C¹` regularity of `m ↦ F[m] w_α[m; d]` on `ℝ` as a map into `L²([tMin, tMax])`. -/
theorem contDiff_forwardOp_normalSol {tMin tMax r : ℝ} (hr : 0 < r)
    {a0 : ℝ → ℝ} (ha0 : ContDiff ℝ 1 a0) (ha0_lp : MemLp a0 ⊤ (volume : Measure ℝ))
    (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ)) (alpha : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    ContDiff ℝ 1 (fun m' ↦
      forwardOp tMin tMax r m' (normalSol tMin tMax r (ha0_lp.toLp a0) alpha m' d)) := by
  let c : ℝ := 4 * Real.pi * r * alpha
  let DF : ℝ → Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) := fun m ↦
    forwardOpNormalSolDeriv tMin tMax r ha0.continuous.aestronglyMeasurable ha0'_lp alpha m d
  have hDF_cont : Continuous DF := by
    rw [continuous_iff_continuousAt]; intro m₀
    obtain ⟨K₁, _, hK₁⟩ :=
      forall_abs_le_of_continuous_memLp_top (ha0.continuous_deriv le_rfl) ha0'_lp
    let Dg : ℝ → ℝ → ℝ := fun m t ↦
      2 * r * c ^ 2 * (a0 (t - m * r) * deriv a0 (t - m * r)) / (1 + (c * a0 (t - m * r)) ^ 2) ^ 2
    have hDg_bd : ∀ m t : ℝ, |Dg m t| ≤ |r| * |c| * K₁ := fun m t ↦
      (abs_normalSol_kernel_deriv_le r c _ _).trans
        (mul_le_mul_of_nonneg_left (hK₁ (t - m * r)) (by positivity))
    refine tendsto_lp_of_sq_dominated (d := d) (e := fun m t ↦ Dg m t - Dg m₀ t)
      (M := 2 * (|r| * |c| * K₁)) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun m ↦ ?_
      filter_upwards [Lp.coeFn_sub (DF m) (DF m₀), coeFn_forwardOpNormalSolDeriv tMin tMax r
          ha0.continuous.aestronglyMeasurable ha0'_lp alpha m d,
        coeFn_forwardOpNormalSolDeriv tMin tMax r ha0.continuous.aestronglyMeasurable ha0'_lp
          alpha m₀ d] with t hsub hm hm0
      rw [hsub, Pi.sub_apply, hm, hm0]; dsimp only [Dg, c]; ring
    · refine Filter.Eventually.of_forall fun m ↦ ?_
      dsimp only [Dg]; fun_prop (disch := exact fun _ ↦ by positivity)
    · exact Filter.Eventually.of_forall fun m t ↦
        (abs_sub _ _).trans (by linarith [hDg_bd m t, hDg_bd m₀ t])
    · intro t
      have hcont : Continuous (fun m ↦ Dg m t) := by
        dsimp only [Dg]; fun_prop (disch := exact fun _ ↦ by positivity)
      simpa only [sub_self] using (hcont.tendsto m₀).sub_const (Dg m₀ t)
  exact contDiff_one_iff_deriv.2 ⟨fun m ↦
    (hasDerivAt_forwardOp_normalSol hr ha0 ha0_lp ha0'_lp alpha m d).differentiableAt,
    (funext fun m ↦ (hasDerivAt_forwardOp_normalSol hr ha0 ha0_lp ha0'_lp alpha m d).deriv).symm ▸
      hDF_cont⟩

/-- Derivation of `\label{eqn:dexpjgen}` directly from `\label{eqn:redsimple}`
(`vpmObj_eq_sub_inner`) and `\label{eqn:faw}` (`hasDerivAt_forwardOp_normalSol`). -/
theorem hasDerivAt_vpmObj_of_redsimple {tMin tMax r : ℝ} (hr : 0 < r)
    {a0 : ℝ → ℝ} (ha0 : ContDiff ℝ 1 a0) (ha0_lp : MemLp a0 ⊤ (volume : Measure ℝ))
    (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    HasDerivAt (fun m' ↦ vpmObj tMin tMax r (multOp (ha0_lp.toLp a0)) alpha m' d)
      ((-r * (4 * Real.pi * r * alpha) ^ 2 / ‖d‖ ^ 2) * ∫ t in tMin..tMax,
        (a0 (t - m * r) * deriv a0 (t - m * r)) /
          (1 + (4 * Real.pi * r * alpha * a0 (t - m * r)) ^ 2) ^ 2 * d t ^ 2) m := by
  rw [show (fun m' ↦ vpmObj tMin tMax r (multOp (ha0_lp.toLp a0)) alpha m' d) =
      fun m' ↦ (1 / (2 * ‖d‖ ^ 2)) *
        (‖d‖ ^ 2 - ⟪d, forwardOp tMin tMax r m'
          (normalSol tMin tMax r (ha0_lp.toLp a0) alpha m' d)⟫_ℝ) from
    funext fun m' ↦ vpmObj_eq_sub_inner hr (ha0_lp.toLp a0) alpha m' hd]
  have hinner := (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt m
    (hasDerivAt_forwardOp_normalSol hr ha0 ha0_lp ha0'_lp alpha m d)
  refine (((hasDerivAt_const m (‖d‖ ^ 2)).sub hinner).const_mul
    (1 / (2 * ‖d‖ ^ 2))).congr_deriv ?_
  have hinner_int : ⟪d, forwardOpNormalSolDeriv tMin tMax r ha0.continuous.aestronglyMeasurable
      ha0'_lp alpha m d⟫_ℝ = 2 * r * (4 * Real.pi * r * alpha) ^ 2 * ∫ t in tMin..tMax,
        (a0 (t - m * r) * deriv a0 (t - m * r)) /
          (1 + (4 * Real.pi * r * alpha * a0 (t - m * r)) ^ 2) ^ 2 * d t ^ 2 := by
    rw [L2.inner_def, intervalIntegral.integral_of_le (tMin_lt_tMax_of_data_ne_zero hd).le,
      ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_forwardOpNormalSolDeriv tMin tMax r
      ha0.continuous.aestronglyMeasurable ha0'_lp alpha m d] with t ht
    simp only [RCLike.inner_apply, conj_trivial, ht]; ring
  simp only [innerSL_apply_apply]; rw [zero_sub, hinner_int]; ring

/-! ### 3. Derivative Factorization `D(F[m] w) δm = F[m] (Q[m] δm) w` -/

private lemma volume_restrict_top :
    (volume : Measure ℝ).restrict ↑(⊤ : TopologicalSpace.Opens ℝ) = volume := by
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

/-- Bounded linear map extracting the `L²(ℝ)` value of an `H¹(ℝ)` element via
`TauCeti.castLpₗᵢ Measure.restrict_univ`. -/
def w1pValueL :
    TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ
    (μ := (volume : Measure ℝ)))).toLinearIsometry.toContinuousLinearMap.comp TauCeti.W1p.valueL

theorem w1pValueL_def :
    w1pValueL = (TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ
      (μ := (volume : Measure ℝ)))).toLinearIsometry.toContinuousLinearMap.comp
      TauCeti.W1p.valueL := by rfl

theorem w1pValueL_apply (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    w1pValueL w = TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := (volume : Measure ℝ)))
      (TauCeti.W1p.value w) := by
  rw [w1pValueL_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, TauCeti.W1p.valueL_apply]

theorem coeFn_w1pValueL
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    (w1pValueL w : ℝ → ℝ) =ᵐ[volume] TauCeti.W1p.value w := by
  rw [w1pValueL_apply]; exact Filter.Eventually.of_forall fun t ↦ TauCeti.coeFn_castLpₗᵢ _ _ t

theorem norm_w1pValueL_le
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    ‖w1pValueL w‖ ≤ ‖w‖ := by
  rw [w1pValueL_apply, LinearIsometryEquiv.norm_map]; exact TauCeti.W1p.norm_value_le w

theorem w1pValueL_injective : Function.Injective w1pValueL := fun u v huv ↦ by
  rw [w1pValueL_apply, w1pValueL_apply] at huv
  exact TauCeti.W1p.ext_value ((TauCeti.castLpₗᵢ (𝕜 := ℝ)
    (Measure.restrict_univ (μ := (volume : Measure ℝ)))).injective huv)

/-- Bounded linear map extracting the `L²(ℝ)` weak derivative `dw/dt` of an `H¹(ℝ)` element. -/
def w1pDerivL :
    TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ
    (μ := (volume : Measure ℝ)))).toLinearIsometry.toContinuousLinearMap.comp
    TauCeti.W1p.gradientL

theorem w1pDerivL_def :
    w1pDerivL = (TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ
      (μ := (volume : Measure ℝ)))).toLinearIsometry.toContinuousLinearMap.comp
      TauCeti.W1p.gradientL := by rfl

theorem w1pDerivL_apply (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    w1pDerivL w = TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := (volume : Measure ℝ)))
      (TauCeti.W1p.gradient w) := by
  rw [w1pDerivL_def, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, TauCeti.W1p.gradientL_apply]

theorem coeFn_w1pDerivL
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    (w1pDerivL w : ℝ → ℝ) =ᵐ[volume] TauCeti.W1p.gradient w := by
  rw [w1pDerivL_apply]; exact Filter.Eventually.of_forall fun t ↦ TauCeti.coeFn_castLpₗᵢ _ _ t

theorem norm_w1pDerivL_le
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    ‖w1pDerivL w‖ ≤ ‖w‖ := by
  rw [w1pDerivL_apply, LinearIsometryEquiv.norm_map]; exact TauCeti.W1p.norm_gradient_le w

/-- Order-1 differential operator `(Q[m] δm) w = -r δm (dw/dt)`, which is
independent of `m` and bounded from `H¹(ℝ)` to `L²(ℝ)`. -/
def qOp (r dm : ℝ) :
    TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) := (-r * dm) • w1pDerivL

theorem qOp_def (r dm : ℝ) : qOp r dm = (-r * dm) • w1pDerivL := by rfl

theorem qOp_apply (r dm : ℝ)
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    qOp r dm w = (-r * dm) • w1pDerivL w := by rfl

theorem coeFn_qOp (r dm : ℝ)
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    (qOp r dm w : ℝ → ℝ) =ᵐ[volume] fun t ↦ -r * dm * TauCeti.W1p.gradient w t := by
  filter_upwards [Lp.coeFn_smul (-r * dm) (w1pDerivL w), coeFn_w1pDerivL w] with t hs hg
  rw [qOp_apply, hs, Pi.smul_apply, smul_eq_mul, hg]

theorem qOp_smul_dm (r c dm : ℝ)
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    qOp r (c * dm) w = c • qOp r dm w := by rw [qOp_apply, qOp_apply, smul_smul]; ring_nf

/-- Integration-by-parts skew-symmetry `⟪dw/dt, v⟫_{L²} = -⟪w, dv/dt⟫_{L²}` for `u, v ∈ H¹(ℝ)`. -/
theorem inner_w1pDerivL_eq_neg_inner_w1pDerivL
    (u v : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    ⟪w1pDerivL u, w1pValueL v⟫_ℝ = -⟪w1pValueL u, w1pDerivL v⟫_ℝ := by
  have htest : ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤,
      ⟪w1pDerivL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ), w1pValueL v⟫_ℝ =
        -⟪w1pValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ), w1pDerivL v⟫_ℝ := by
    intro φ
    have hibp := ((TauCeti.W1p.hasWeakFDerivOn v).hasWeakLineDerivOn
      1).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hL :
        ⟪w1pDerivL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ), w1pValueL v⟫_ℝ =
          ∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (TauCeti.W1p.value v x) ∂volume := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_w1pDerivL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ),
        TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ,
        coeFn_w1pValueL v] with x h1 h2 h3
      have hdiff : DifferentiableAt ℝ (φ : ℝ → ℝ) x := (φ.contDiff.of_le
        (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero x
      have hld : lineDeriv ℝ (φ : ℝ → ℝ) x 1 = _root_.gradient (φ : ℝ → ℝ) x := by
        rw [hdiff.lineDeriv_eq_fderiv, hdiff.hasDerivAt.hasFDerivAt.fderiv,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul, gradient_eq_deriv,
          starRingEnd_apply, star_trivial]
      rw [RCLike.inner_apply, conj_trivial, h3, h1, h2, ← hld, smul_eq_mul, mul_comm]
    have hR :
        ⟪w1pValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ), w1pDerivL v⟫_ℝ =
          ∫ x : ℝ, (φ : ℝ → ℝ) x • (innerSL ℝ (TauCeti.W1p.gradient v x) (1 : ℝ)) ∂volume := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [coeFn_w1pValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ),
        TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure ℝ)) (p := 2) φ,
        coeFn_w1pDerivL v] with x h1 h2 h3
      rw [RCLike.inner_apply, conj_trivial, h1, h2, h3, innerSL_apply_apply,
        RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul, mul_comm]
    rw [hL, hR, hibp]
  exact congrFun ((TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure ℝ))
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).equalizer (w1pDerivL.continuous.inner continuous_const)
    (w1pValueL.continuous.inner continuous_const).neg (funext htest)) u

/-- Skew-adjointness of `Q[m] δm`: `⟪Q[m] δm u, v⟫_{L²} = -⟪u, Q[m] δm v⟫_{L²}` for all
`u, v ∈ H¹(ℝ)`. -/
theorem inner_qOp_eq_neg_inner_qOp (r dm : ℝ)
    (u v : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    ⟪qOp r dm u, w1pValueL v⟫_ℝ = -⟪w1pValueL u, qOp r dm v⟫_ℝ := by
  rw [qOp_apply, qOp_apply, real_inner_smul_left, real_inner_smul_right,
    inner_w1pDerivL_eq_neg_inner_w1pDerivL]; ring

private lemma norm_slope_w1p_le (δ : ℝ)
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    ‖δ⁻¹ • (Measure.translateLp (volume : Measure ℝ) 2 δ (w1pValueL w) - w1pValueL w)‖ ≤ ‖w‖ := by
  let tr := Measure.translateLp (volume : Measure ℝ) 2 δ (w1pValueL w)
  let dq := TauCeti.W1p.differenceQuotient (le_rfl : (⊤ : TopologicalSpace.Opens ℝ) ≤ ⊤)
    (1 : ℝ) δ (Set.mapsTo_univ _ _) w
  have hae : ((δ⁻¹ • (tr - w1pValueL w) : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      w1pValueL dq := by
    have hv := (TauCeti.W1p.value_differenceQuotient_ae
      (le_rfl : (⊤ : TopologicalSpace.Opens ℝ) ≤ ⊤) (1 : ℝ) δ (Set.mapsTo_univ _ _) w).filter_mono
      (congrArg ae volume_restrict_top.symm).le
    have hw_sh := (measurePreserving_add_right (volume : Measure ℝ)
      δ).quasiMeasurePreserving.ae_eq_comp (coeFn_w1pValueL w)
    filter_upwards [Lp.coeFn_smul δ⁻¹ (tr - w1pValueL w), Lp.coeFn_sub tr (w1pValueL w),
      Measure.coeFn_translateLp δ (w1pValueL w), coeFn_w1pValueL w, hw_sh, hv,
      coeFn_w1pValueL dq] with x hs hsub htr hw hw_s hdq hdq_v
    rw [hs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, htr, hw_s, Function.comp_apply,
      hw, hdq_v, hdq, smul_eq_mul, mul_one]
  rw [Lp.ext hae, w1pValueL_apply, LinearIsometryEquiv.norm_map]
  exact (TauCeti.W1p.norm_value_differenceQuotient_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (1 : ℝ) δ w).trans (by rw [norm_one, one_mul]; exact TauCeti.W1p.norm_gradient_le w)

private lemma tendsto_slope_testFunction (φ : TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤) :
    Filter.Tendsto
      (fun δ : ℝ ↦
        δ⁻¹ • (Measure.translateLp (volume : Measure ℝ) 2 δ
          (w1pValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ)) -
          w1pValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ)) -
          w1pDerivL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (𝓝 0) := by
  let w := TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ
  let φ' : ℝ → ℝ := deriv (φ : ℝ → ℝ)
  have hφ2 : ContDiff ℝ 2 (φ : ℝ → ℝ) :=
    φ.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hφ1 : ContDiff ℝ 1 φ' := (contDiff_succ_iff_deriv.1 hφ2).2.2
  have hφ_diff : Differentiable ℝ (φ : ℝ → ℝ) := hφ2.differentiable (by norm_num)
  obtain ⟨M₀, hM₀⟩ := φ.hasCompactSupport.deriv.deriv.isCompact.exists_bound_of_continuousOn
    (hφ1.continuous_deriv le_rfl).continuousOn
  let M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right _ _
  have hφ'_lip : ∀ y z : ℝ, |φ' y - φ' z| ≤ M * |y - z| := fun y z ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ hφ1.differentiable one_ne_zero u) (fun u _ ↦ by
        rw [Real.norm_eq_abs]
        by_cases hu : u ∈ tsupport (deriv φ')
        · exact (Real.norm_eq_abs _ ▸ hM₀ u hu).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hu, abs_zero]; exact hM_nn) trivial trivial
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 φ.hasCompactSupport.isCompact.isBounded
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R₀ 0]
  have hμR : (volume : Measure ℝ) (Set.Icc (-R) R) ≠ ∞ := by simp [Real.volume_Icc]
  have hbound : ∀ δ : ℝ, δ ≠ 0 → |δ| ≤ 1 →
      ‖δ⁻¹ • (Measure.translateLp (volume : Measure ℝ) 2 δ (w1pValueL w) - w1pValueL w) -
          w1pDerivL w‖ ≤ (M * |δ|) * (2 * R) ^ (2⁻¹ : ℝ) := by
    intro δ hδ hδ1
    let tr := Measure.translateLp (volume : Measure ℝ) 2 δ (w1pValueL w)
    have hnorm_rhs : ‖(indicatorConstLp 2 measurableSet_Icc hμR (M * |δ|) :
        Lp ℝ 2 (volume : Measure ℝ))‖ = (M * |δ|) * (2 * R) ^ (2⁻¹ : ℝ) := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
        Real.norm_of_nonneg (mul_nonneg hM_nn (abs_nonneg δ)), ENNReal.toReal_ofNat,
        measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring_nf
    rw [← hnorm_rhs]; refine Lp.norm_le_norm_of_ae_le ?_
    have htr : (tr : ℝ → ℝ) =ᵐ[volume] fun x ↦ φ (x + δ) :=
      (Measure.coeFn_translateLp δ (w1pValueL w)).trans
        ((measurePreserving_add_right (volume : Measure ℝ) δ).quasiMeasurePreserving.ae_eq_comp
          ((coeFn_w1pValueL w).trans (TauCeti.W1p.value_ofTestFunctionₗ_top_ae φ)))
    have hgrad : (w1pDerivL w : ℝ → ℝ) =ᵐ[volume] φ' :=
      (coeFn_w1pDerivL w).trans ((TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae φ).trans
        (Filter.Eventually.of_forall fun x ↦ by
          rw [gradient_eq_deriv, starRingEnd_apply, star_trivial]))
    filter_upwards [Lp.coeFn_sub (δ⁻¹ • (tr - w1pValueL w)) (w1pDerivL w),
      Lp.coeFn_smul δ⁻¹ (tr - w1pValueL w), Lp.coeFn_sub tr (w1pValueL w), htr,
      (coeFn_w1pValueL w).trans (TauCeti.W1p.value_ofTestFunctionₗ_top_ae φ), hgrad,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμR) (c := M * |δ|)]
      with x h1 h2 h3 htr_x hw_x hg_x hrhs
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, htr_x, hw_x, hg_x,
      hrhs, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : x ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hx, abs_of_nonneg (mul_nonneg hM_nn (abs_nonneg δ))]
      let g : ℝ → ℝ := fun s ↦ φ (x + s) - s * φ' x
      have hgd : ∀ s : ℝ, HasDerivAt g (φ' (x + s) - φ' x) s := fun s ↦
        (((hφ_diff (x + s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_add x)).congr_deriv
          (mul_one _)).sub (((hasDerivAt_id' s).mul_const (φ' x)).congr_deriv (one_mul _))
      have hseg := (convex_uIcc (0 : ℝ) δ).norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ (hgd s).differentiableAt) (fun s hs ↦ by
          rw [(hgd s).deriv, Real.norm_eq_abs]
          have hs_abs : |s| ≤ |δ| := abs_le.2 (by
            rcases Set.mem_uIcc.1 hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
            · rw [abs_of_nonneg (h0.trans h1)]; exact ⟨by linarith, h1⟩
            · rw [abs_of_nonpos (h0.trans h1)]; exact ⟨by linarith, by linarith⟩)
          exact (hφ'_lip (x + s) x).trans (by
            rw [add_sub_cancel_left]; exact mul_le_mul_of_nonneg_left hs_abs hM_nn))
        Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs, show g δ - g 0 = φ (x + δ) - φ x - δ * φ' x by
        simp only [g, add_zero, zero_mul, sub_zero]; ring, sub_zero] at hseg
      rw [show δ⁻¹ * (φ (x + δ) - φ x) - φ' x = δ⁻¹ * (φ (x + δ) - φ x - δ * φ' x) by
        field_simp [hδ], abs_mul, abs_inv]
      exact (mul_le_mul_of_nonneg_left hseg (inv_nonneg.mpr (abs_nonneg δ))).trans_eq
        (by have h0 := abs_ne_zero.mpr hδ; rw [Real.norm_eq_abs]; field_simp [h0])
    · rw [Set.indicator_of_notMem hx, abs_zero]
      have hx_gt : R < |x| := by
        rcases not_and_or.1 ((Set.mem_Icc).not.1 hx) with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact not_le.1 h
      have hout : ∀ y : ℝ, R₀ < |y| → y ∉ tsupport (φ : ℝ → ℝ) := fun y hy hm ↦ by
        have := Metric.mem_closedBall.1 (hR₀ hm); rw [Real.dist_eq, sub_zero] at this; linarith
      have hx_not := hout x (by dsimp only [R] at hx_gt; linarith [le_max_left R₀ 0])
      have htri : |x| ≤ |x + δ| + |δ| := by
        simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (x + δ) (-δ)
      have hxd_not := hout (x + δ) (by dsimp only [R] at hx_gt; linarith [le_max_left R₀ 0])
      dsimp only [φ']
      rw [image_eq_zero_of_notMem_tsupport hxd_not, image_eq_zero_of_notMem_tsupport hx_not,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx_not (tsupport_deriv_subset hm)]
      simp only [sub_zero, mul_zero, abs_zero, le_refl]
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let C := (2 * R) ^ (2⁻¹ : ℝ)
  refine ⟨min 1 (ε / (M * C + 1)),
    lt_min one_pos (div_pos hε (by positivity : 0 < M * C + 1)), fun {δ} hδ_ne hδ_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ_lt; rw [dist_zero_right]
  have hbd : ‖δ⁻¹ • (Measure.translateLp (volume : Measure ℝ) 2 δ (w1pValueL w) - w1pValueL w) -
      w1pDerivL w‖ ≤ M * |δ| * C := hbound δ (by simpa using hδ_ne) (lt_min_iff.1 hδ_lt).1.le
  have hlt := mul_lt_mul_of_pos_left (lt_min_iff.1 hδ_lt).2 (by positivity : 0 < M * C + 1)
  rw [mul_div_cancel₀ _ (by positivity)] at hlt
  have hle : M * |δ| * C ≤ (M * C + 1) * |δ| := by nlinarith [abs_nonneg δ]
  linarith

/-- Strong differentiability of `h ↦ Measure.translateLp volume 2 h (w1pValueL w)` in `L²(ℝ)`
for any `w ∈ H¹(ℝ)`. -/
theorem hasDerivAt_translateLp_of_w1p
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) (h₀ : ℝ) :
    HasDerivAt (fun h : ℝ ↦ Measure.translateLp (volume : Measure ℝ) 2 h (w1pValueL w))
      (Measure.translateLp (volume : Measure ℝ) 2 h₀ (w1pDerivL w)) h₀ := by
  let S : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 → ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun u δ ↦
    δ⁻¹ • (Measure.translateLp (volume : Measure ℝ) 2 δ (w1pValueL u) - w1pValueL u) - w1pDerivL u
  have hS_add : ∀ u₁ u₂ δ, S (u₁ + u₂) δ = S u₁ δ + S u₂ δ := fun u₁ u₂ δ ↦ by
    dsimp only [S]; simp only [map_add, add_sub_add_comm, smul_add]
  have hS_bd : ∀ u δ, ‖S u δ‖ ≤ 2 * ‖u‖ := fun u δ ↦
    (norm_sub_le _ _).trans (by linarith [norm_slope_w1p_le δ u, norm_w1pDerivL_le u])
  have h_zero : ∀ u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2,
      HasDerivAt (fun δ : ℝ ↦ Measure.translateLp (volume : Measure ℝ) 2 δ (w1pValueL u))
        (w1pDerivL u) 0 := fun u ↦ by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : Filter.Tendsto (fun δ ↦ S u δ) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (𝓝 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨φ, hφ⟩ := (Metric.denseRange_iff.1 (TauCeti.W1p.denseRange_ofTestFunctionₗ_top
        (mu := (volume : Measure ℝ)) (by norm_num : (2 : ℝ≥0∞) ≠ ∞))) u (ε / 4) (by linarith)
      obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.1 (tendsto_slope_testFunction φ)
        (ε / 2) (by linarith)
      refine ⟨η, hη, fun δ hδ_ne hδ_lt ↦ ?_⟩; rw [dist_zero_right]
      let u₀ := TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ
      have h1 : ‖u - u₀‖ < ε / 4 := by simpa only [dist_eq_norm, norm_sub_rev] using hφ
      have h2 : ‖S u₀ δ‖ < ε / 2 := by simpa only [dist_zero_right] using hη_bd hδ_ne hδ_lt
      calc ‖S u δ‖ = ‖S (u - u₀) δ + S u₀ δ‖ := by rw [← hS_add, sub_add_cancel]
        _ ≤ ‖S (u - u₀) δ‖ + ‖S u₀ δ‖ := norm_add_le _ _
        _ ≤ 2 * ‖u - u₀‖ + ‖S u₀ δ‖ := add_le_add (hS_bd (u - u₀) δ) le_rfl
        _ < ε := by linarith
    simpa only [zero_add] using
      (hslope.add (tendsto_const_nhds (x := w1pDerivL u))).congr fun δ ↦ by
        dsimp only [S]; rw [sub_add_cancel, Measure.translateLp_zero]
  let T₀ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (Measure.translateLp (volume : Measure ℝ) 2 h₀).toLinearIsometry.toContinuousLinearMap
  have hcomp := T₀.hasFDerivAt.comp_hasDerivAt 0 (h_zero w)
  have hlin : HasDerivAt (fun h : ℝ ↦ h - h₀) 1 h₀ := by
    simpa only [sub_eq_add_neg] using (hasDerivAt_id' h₀).sub_const h₀
  refine ((hcomp.scomp_of_eq h₀ hlin (sub_self h₀).symm).congr_deriv
    (one_smul _ _)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h ↦ ?_)
  dsimp only [Function.comp_def, T₀]
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add, add_sub_cancel]

/-- Derivative factorization `D(F[m] w) δm = F[m] (Q[m] δm) w` in
`HasDerivAt` form for `w ∈ H¹(ℝ)`. -/
theorem hasDerivAt_forwardOp_of_w1p (tMin tMax r m : ℝ)
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    HasDerivAt (fun m' ↦ forwardOp tMin tMax r m' (w1pValueL w))
      (forwardOp tMin tMax r m (qOp r 1 w)) m := by
  let L := (4 * Real.pi * r)⁻¹ •
    LpToLpRestrictCLM ℝ ℝ ℝ (volume : Measure ℝ) 2 (Set.Icc tMin tMax)
  have hlin : HasDerivAt (fun m' : ℝ ↦ -(m' * r)) (-r) m :=
    (((hasDerivAt_id' m).mul_const (-r)).congr_deriv (one_mul _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun m' ↦ by dsimp only; ring)
  have hcomp := L.hasFDerivAt.comp_hasDerivAt m
    ((hasDerivAt_translateLp_of_w1p w (-(m * r))).scomp_of_eq m hlin rfl)
  refine (hcomp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun m' ↦ ?_)).congr_deriv ?_ <;>
    simp only [Function.comp_def, L, forwardOp_def, smul_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      qOp_apply, mul_one, map_smul, smul_smul]

/-- Linearity of `δm ↦ F[m] (Q[m] δm) w` in `δm`. -/
theorem forwardOp_qOp_eq_smul (tMin tMax r m dm : ℝ)
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    forwardOp tMin tMax r m (qOp r dm w) = dm • forwardOp tMin tMax r m (qOp r 1 w) := by
  rw [show dm = dm * 1 from (mul_one dm).symm, qOp_smul_dm, map_smul, mul_one]

/-- Fréchet derivative factorization `D(F[m] w) δm = F[m] (Q[m] δm) w` for `w ∈ H¹(ℝ)`. -/
theorem hasFDerivAt_forwardOp_of_w1p (tMin tMax r m : ℝ)
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    HasFDerivAt (fun m' ↦ forwardOp tMin tMax r m' (w1pValueL w))
      (ContinuousLinearMap.toSpanSingleton ℝ (forwardOp tMin tMax r m (qOp r 1 w))) m :=
  (hasDerivAt_forwardOp_of_w1p tMin tMax r m w).hasFDerivAt

/-! ### 4. Commutator Identity and Extension from `H_0^1` to `L^2` -/

/-- Pointwise multiplication in `L∞(ℝ)`. -/
def lpTopMul (f g : Lp ℝ ⊤ (volume : Measure ℝ)) : Lp ℝ ⊤ (volume : Measure ℝ) :=
  ((Lp.memLp f).mul (Lp.memLp g)).toLp (fun t ↦ f t * g t)

theorem lpTopMul_def (f g : Lp ℝ ⊤ (volume : Measure ℝ)) :
    lpTopMul f g = ((Lp.memLp f).mul (Lp.memLp g)).toLp (fun t ↦ f t * g t) := by rfl

theorem coeFn_lpTopMul (f g : Lp ℝ ⊤ (volume : Measure ℝ)) :
    (lpTopMul f g : ℝ → ℝ) =ᵐ[volume] fun t ↦ f t * g t :=
  ((Lp.memLp f).mul (Lp.memLp g)).coeFn_toLp

/-- Multiplication of an `H¹(ℝ)` function by a `C¹` function `ψ` with `ψ, ψ' ∈ L∞(ℝ)`. -/
def w1pMult {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ_lp : MemLp ψ ⊤ (volume : Measure ℝ))
    (hψ'_lp : MemLp (deriv ψ) ⊤ (volume : Measure ℝ))
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2 := by
  let c₀ := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) volume_restrict_top.symm
  let m0 := multOp (hψ_lp.toLp ψ) (w1pValueL w)
  let m1 := multOp (hψ_lp.toLp ψ) (w1pDerivL w)
  let m2 := multOp (hψ'_lp.toLp (deriv ψ)) (w1pValueL w)
  let uLp := c₀ m0; let gLp := c₀ (m1 + m2)
  refine TauCeti.W1p.mk uLp gLp (TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_)
  have hleib := ((TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn 1).contDiffOn_smul_of_ne_zero
    hψ.contDiffOn one_ne_zero
  have hu_ae : (uLp : ℝ → ℝ) =ᵐ[volume.restrict ↑(⊤ : TopologicalSpace.Opens ℝ)]
      fun x ↦ ψ x • TauCeti.W1p.value w x := by
    refine Filter.EventuallyEq.filter_mono ?_ (congrArg ae volume_restrict_top).le
    have hc : (uLp : ℝ → ℝ) =ᵐ[volume] (m0 : ℝ → ℝ) :=
      Filter.Eventually.of_forall fun x ↦ TauCeti.coeFn_castLpₗᵢ volume_restrict_top.symm _ x
    filter_upwards [hc, coeFn_multOp (hψ_lp.toLp ψ) (w1pValueL w), hψ_lp.coeFn_toLp,
      coeFn_w1pValueL w] with x h1 h2 h3 h4
    dsimp only [m0] at h1; rw [h1, h2, h3, h4, smul_eq_mul]
  have hg_ae : (fun x ↦ innerSL ℝ (gLp x) (1 : ℝ)) =ᵐ[
        volume.restrict ↑(⊤ : TopologicalSpace.Opens ℝ)]
      fun x ↦ ψ x • (innerSL ℝ (TauCeti.W1p.gradient w x) (1 : ℝ)) +
        fderiv ℝ ψ x 1 • TauCeti.W1p.value w x := by
    refine Filter.EventuallyEq.filter_mono ?_ (congrArg ae volume_restrict_top).le
    have hc : (gLp : ℝ → ℝ) =ᵐ[volume] ((m1 + m2 : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) :=
      Filter.Eventually.of_forall fun x ↦ TauCeti.coeFn_castLpₗᵢ volume_restrict_top.symm _ x
    filter_upwards [hc, Lp.coeFn_add m1 m2, coeFn_multOp (hψ_lp.toLp ψ) (w1pDerivL w),
      coeFn_multOp (hψ'_lp.toLp (deriv ψ)) (w1pValueL w), hψ_lp.coeFn_toLp, hψ'_lp.coeFn_toLp,
      coeFn_w1pDerivL w, coeFn_w1pValueL w] with x h1 ha hm1 hm2 hψx hψ'x hdw hwv
    have hfd : fderiv ℝ ψ x 1 = deriv ψ x := by
      rw [(hψ.differentiable one_ne_zero x).hasDerivAt.hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    dsimp only [m1, m2] at h1 ha
    simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul, h1, ha,
      Pi.add_apply, hm1, hm2, hψx, hψ'x, hdw, hwv, hfd, smul_eq_mul]
  simpa only [smul_eq_mul, mul_one] using
    (((hleib.congr_ae hu_ae.symm).congr_ae_deriv hg_ae.symm).smul_direction v).congr_ae_deriv
      (Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply,
          conj_trivial, one_mul])

theorem w1pValueL_w1pMult {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_lp : MemLp ψ ⊤ (volume : Measure ℝ)) (hψ'_lp : MemLp (deriv ψ) ⊤ (volume : Measure ℝ))
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    w1pValueL (w1pMult hψ hψ_lp hψ'_lp w) = multOp (hψ_lp.toLp ψ) (w1pValueL w) := by
  rw [w1pValueL_apply, w1pMult, TauCeti.W1p.value_mk]
  exact Lp.ext (Filter.Eventually.of_forall fun x ↦ by
    rw [TauCeti.coeFn_castLpₗᵢ, TauCeti.coeFn_castLpₗᵢ])

theorem w1pDerivL_w1pMult {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψ_lp : MemLp ψ ⊤ (volume : Measure ℝ)) (hψ'_lp : MemLp (deriv ψ) ⊤ (volume : Measure ℝ))
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    w1pDerivL (w1pMult hψ hψ_lp hψ'_lp w) =
      multOp (hψ_lp.toLp ψ) (w1pDerivL w) + multOp (hψ'_lp.toLp (deriv ψ)) (w1pValueL w) := by
  rw [w1pDerivL_apply, w1pMult, TauCeti.W1p.gradient_mk]
  exact Lp.ext (Filter.Eventually.of_forall fun x ↦ by
    rw [TauCeti.coeFn_castLpₗᵢ, TauCeti.coeFn_castLpₗᵢ])

/-- Order-0 commutator operator `[Q[m] δm, A^T A] = multOp (-2 r δm a a')` on `L²(ℝ)`. -/
def commutatorMultOp (r dm : ℝ) (a a' : Lp ℝ ⊤ (volume : Measure ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  multOp ((-2 * r * dm) • lpTopMul a a')

theorem commutatorMultOp_def (r dm : ℝ) (a a' : Lp ℝ ⊤ (volume : Measure ℝ)) :
    commutatorMultOp r dm a a' = multOp ((-2 * r * dm) • lpTopMul a a') := by rfl

theorem coeFn_commutatorMultOp (r dm : ℝ) (a a' : Lp ℝ ⊤ (volume : Measure ℝ))
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (commutatorMultOp r dm a a' w : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ -2 * r * dm * a t * a' t * w t := by
  filter_upwards [coeFn_multOp ((-2 * r * dm) • lpTopMul a a') w,
    Lp.coeFn_smul (-2 * r * dm) (lpTopMul a a'), coeFn_lpTopMul a a'] with t hm hs hp
  rw [commutatorMultOp_def, hm, hs, Pi.smul_apply, smul_eq_mul, hp]; ring

/-- Commutator identity `[Q[m] δm, A^T A] w = -2 r δm a a' w` on `H¹(ℝ)`. -/
theorem commutator_qOp_multOp_sq (r dm : ℝ) {a0 : ℝ → ℝ} (ha0 : ContDiff ℝ 1 a0)
    (ha0_lp : MemLp a0 ⊤ (volume : Measure ℝ)) (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ))
    (w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2) :
    let a := ha0_lp.toLp a0
    let a' := ha0'_lp.toLp (deriv a0)
    let w_sq := w1pMult ha0 ha0_lp ha0'_lp (w1pMult ha0 ha0_lp ha0'_lp w)
    w1pValueL w_sq = multOp a (multOp a (w1pValueL w)) ∧
      qOp r dm w_sq - multOp a (multOp a (qOp r dm w)) =
        commutatorMultOp r dm a a' (w1pValueL w) := by
  dsimp only
  let a := ha0_lp.toLp a0; let a' := ha0'_lp.toLp (deriv a0)
  let w₁ := w1pMult ha0 ha0_lp ha0'_lp w; let w₂ := w1pMult ha0 ha0_lp ha0'_lp w₁
  refine ⟨by rw [w1pValueL_w1pMult, w1pValueL_w1pMult], Lp.ext ?_⟩
  let m₁ := multOp a (w1pDerivL w); let m₂ := multOp a' (w1pValueL w)
  let m₃ := multOp a (m₁ + m₂); let m₄ := multOp a' (multOp a (w1pValueL w))
  have h1 : w1pDerivL w₂ = m₃ + m₄ := by
    rw [w1pDerivL_w1pMult, w1pDerivL_w1pMult, w1pValueL_w1pMult]
  rw [qOp_apply, qOp_apply, h1]
  let q₀ := (-r * dm) • w1pDerivL w
  filter_upwards [Lp.coeFn_sub ((-r * dm) • (m₃ + m₄)) (multOp a (multOp a q₀)),
    Lp.coeFn_smul (-r * dm) (m₃ + m₄), Lp.coeFn_add m₃ m₄, coeFn_multOp a (m₁ + m₂),
    Lp.coeFn_add m₁ m₂, coeFn_multOp a (w1pDerivL w), coeFn_multOp a' (w1pValueL w),
    coeFn_multOp a' (multOp a (w1pValueL w)), coeFn_multOp a (w1pValueL w),
    coeFn_multOp a (multOp a q₀), coeFn_multOp a q₀, Lp.coeFn_smul (-r * dm) (w1pDerivL w),
    coeFn_commutatorMultOp r dm a a' (w1pValueL w)]
    with t hs1 hs2 ha1 hm1 ha2 hm2 hm3 hm4 hm5 hm6 hm7 hs3 hc
  rw [hs1, Pi.sub_apply, hs2, Pi.smul_apply, smul_eq_mul, ha1, Pi.add_apply, hm1, ha2,
    Pi.add_apply, hm2, hm3, hm4, hm5, hm6, hm7, hs3, Pi.smul_apply, smul_eq_mul, hc]; ring

/-- Canonical bounded linear embedding `H_0^1((tMin, tMax)) → L²([tMin, tMax])`. -/
def w1p0ToDataL (tMin tMax : ℝ) :
    TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_congr_set
    (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))))).toLinearIsometry.toContinuousLinearMap.comp
    TauCeti.W1p0.valueL

theorem w1p0ToDataL_def (tMin tMax : ℝ) :
    w1p0ToDataL tMin tMax =
      (TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_congr_set
        (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))))).toLinearIsometry.toContinuousLinearMap.comp
        TauCeti.W1p0.valueL := by rfl

theorem coeFn_w1p0ToDataL (tMin tMax : ℝ)
    (d₀ : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ 2) :
    (w1p0ToDataL tMin tMax d₀ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc tMin tMax)]
      TauCeti.W1p.value (d₀ :
        TauCeti.W1p (volume : Measure ℝ) ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ 2) := by
  have h1 : (w1p0ToDataL tMin tMax d₀ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc tMin tMax)]
      (TauCeti.W1p0.valueL d₀ : ℝ → ℝ) :=
    Filter.Eventually.of_forall fun t ↦ TauCeti.coeFn_castLpₗᵢ _ _ t
  rwa [TauCeti.W1p0.valueL_apply] at h1

/-- `H_0^1((tMin, tMax))` embeds densely into `L²([tMin, tMax])`
(`TauCeti.W1p0.denseRange_valueL_two`). -/
theorem denseRange_w1p0ToDataL (tMin tMax : ℝ) : DenseRange (w1p0ToDataL tMin tMax) := by
  let e := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (Measure.restrict_congr_set
    (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := tMin) (b := tMax)))
  exact e.surjective.denseRange.comp (TauCeti.W1p0.denseRange_valueL_two
    (mu := (volume : Measure ℝ)) (Omega := ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩)) e.continuous

private lemma contDiff_normalGainFun {r : ℝ} (hr : 0 < r) {a0 : ℝ → ℝ} (ha0 : ContDiff ℝ 1 a0)
    (alpha : ℝ) : ContDiff ℝ 1 (normalGainFun r a0 alpha) := by
  rw [show normalGainFun r a0 alpha =
      fun t ↦ (4 * Real.pi * r)⁻¹ * ((4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a0 t ^ 2)⁻¹ from
    funext fun t ↦ normalGainFun_def r a0 alpha t]
  exact contDiff_const.mul
    ((contDiff_const.add (contDiff_const.mul (ha0.pow 2))).inv (fun t ↦ by positivity))

private lemma memLp_normalGainFun_real {r : ℝ} (hr : 0 < r) {a0 : ℝ → ℝ}
    (ha0 : ContDiff ℝ 1 a0) (alpha : ℝ) :
    MemLp (normalGainFun r a0 alpha) ⊤ (volume : Measure ℝ) :=
  memLp_top_of_bound (contDiff_normalGainFun hr ha0 alpha).continuous.aestronglyMeasurable
    |4 * Real.pi * r| (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs]; exact abs_normalGainFun_le r a0 alpha t)

private lemma memLp_deriv_normalGainFun {r : ℝ} (hr : 0 < r) {a0 : ℝ → ℝ} (ha0 : ContDiff ℝ 1 a0)
    (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ)) (alpha : ℝ) :
    MemLp (deriv (normalGainFun r a0 alpha)) ⊤ (volume : Measure ℝ) := by
  let c : ℝ := 4 * Real.pi * r * alpha
  have heq : normalGainFun r a0 alpha = fun t ↦ (4 * Real.pi * r) * (1 + (c * a0 t) ^ 2)⁻¹ :=
    funext fun t ↦ by
      rw [normalGainFun_def]; have hpi : 4 * Real.pi * r ≠ 0 := by positivity
      dsimp only [c]; field_simp [hpi]
  obtain ⟨K₁, _, hK₁⟩ :=
    forall_abs_le_of_continuous_memLp_top (ha0.continuous_deriv le_rfl) ha0'_lp
  refine memLp_top_of_bound
    ((contDiff_normalGainFun hr ha0 alpha).continuous_deriv le_rfl).aestronglyMeasurable
    (4 * Real.pi * r * |c| * K₁) (Filter.Eventually.of_forall fun t ↦ ?_)
  have hd : HasDerivAt (normalGainFun r a0 alpha)
      ((4 * Real.pi * r) * ((-2 * c ^ 2 * a0 t / (1 + (c * a0 t) ^ 2) ^ 2) * deriv a0 t)) t := by
    rw [heq]; exact ((hasDerivAt_phiInv c (a0 t)).comp t
      (ha0.differentiable one_ne_zero t).hasDerivAt).const_mul (4 * Real.pi * r)
  rw [hd.deriv, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 4 * Real.pi * r), abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_phiInv_deriv_le c (a0 t)) (hK₁ t)
    (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans_eq (by ring)

private lemma coeFn_extendByZero_w1p0 (tMin tMax : ℝ)
    (d₀ : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ 2) :
    (w1pValueL ((TauCeti.W1p0.extendByZeroL (le_top :
        (⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ ⊤) d₀ :
        TauCeti.W1p0 (volume : Measure ℝ) ⊤ 2) :
        TauCeti.W1p (volume : Measure ℝ) ⊤ 2) : ℝ → ℝ) =ᵐ[volume]
      (Set.Icc tMin tMax).indicator (w1p0ToDataL tMin tMax d₀) := by
  let Ω₀ : TopologicalSpace.Opens ℝ := ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩
  let dExt : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top : Ω₀ ≤ ⊤) d₀ : TauCeti.W1p0 (volume : Measure ℝ) ⊤ 2)
  have h1 : (TauCeti.W1p.value dExt : ℝ → ℝ) =ᵐ[volume]
      (Set.Ioo tMin tMax).indicator (TauCeti.W1p.value (d₀ : TauCeti.W1p volume Ω₀ 2)) := by
    have hc := (TauCeti.coeFn_extendByZeroLpₗᵢ ℝ (μ := (volume : Measure ℝ))
      (s := Set.Ioo tMin tMax) (t := Set.univ) isOpen_Ioo.measurableSet.nullMeasurableSet
      (Set.subset_univ _) (TauCeti.W1p.value (d₀ : TauCeti.W1p volume Ω₀ 2))).filter_mono
      (congrArg ae (Measure.restrict_univ (μ := (volume : Measure ℝ))).symm).le
    filter_upwards [Filter.Eventually.of_forall (congrFun (congrArg
      (fun f : Lp ℝ 2 (volume.restrict Set.univ) ↦ (f : ℝ → ℝ))
      (TauCeti.W1p0.value_extendByZeroL (le_top : Ω₀ ≤ ⊤) d₀))), hc] with t h1t h2t
    rw [h1t, h2t]
  have hres := (coeFn_w1p0ToDataL tMin tMax d₀).filter_mono (congrArg ae
    (Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := tMin) (b := tMax)))).le
  exact (coeFn_w1pValueL dExt).trans (h1.trans (((ae_eq_restrict_iff_indicator_ae_eq
    (f := fun t ↦ (TauCeti.W1p.value (d₀ : TauCeti.W1p volume Ω₀ 2) : ℝ → ℝ) t)
    (g := (w1p0ToDataL tMin tMax d₀ : ℝ → ℝ)) isOpen_Ioo.measurableSet).1 hres.symm).trans
    (indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Icc)))

/-- Explicit `H¹(ℝ)` lift of `w_α[m; d]` when `d` lies in `H_0^1((tMin, tMax))` and `a` has
`C¹` representative `a0` with `a0, deriv a0 ∈ L∞(ℝ)`. -/
def normalSolW1p {tMin tMax r : ℝ} (hr : 0 < r) {a0 : ℝ → ℝ} (ha0 : ContDiff ℝ 1 a0)
    (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d₀ : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ 2) :
    TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2 :=
  let dExt : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top :
      (⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ ⊤) d₀ :
      TauCeti.W1p0 (volume : Measure ℝ) ⊤ 2)
  let dShift := TauCeti.W1p.compAffineIsometryEquivL
    (AffineIsometryEquiv.constVAdd ℝ ℝ (m * r)) (by simp) dExt
  w1pMult (contDiff_normalGainFun hr ha0 alpha) (memLp_normalGainFun_real hr ha0 alpha)
    (memLp_deriv_normalGainFun hr ha0 ha0'_lp alpha) dShift

theorem w1pValueL_normalSolW1p {tMin tMax r : ℝ} (hr : 0 < r) {a0 : ℝ → ℝ}
    (ha0 : ContDiff ℝ 1 a0) (ha0_lp : MemLp a0 ⊤ (volume : Measure ℝ))
    (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d₀ : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ 2) :
    w1pValueL (normalSolW1p hr ha0 ha0'_lp alpha m d₀) =
      normalSol tMin tMax r (ha0_lp.toLp a0) alpha m (w1p0ToDataL tMin tMax d₀) := by
  dsimp only [normalSolW1p]; rw [w1pValueL_w1pMult]; refine Lp.ext ?_
  let Ω₀ : TopologicalSpace.Opens ℝ := ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩
  let dExt : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top : Ω₀ ≤ ⊤) d₀ : TauCeti.W1p0 (volume : Measure ℝ) ⊤ 2)
  let dShift := TauCeti.W1p.compAffineIsometryEquivL (U := ⊤) (V := ⊤)
    (AffineIsometryEquiv.constVAdd ℝ ℝ (m * r)) (by simp) dExt
  have hsh_ae : (w1pValueL dShift : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ (Set.Icc tMin tMax).indicator (w1p0ToDataL tMin tMax d₀) (t + m * r) := by
    have hv' := (TauCeti.W1p.value_compAffineIsometryEquivL_ae (U := ⊤) (V := ⊤)
      (AffineIsometryEquiv.constVAdd ℝ ℝ (m * r)) (by simp) dExt).filter_mono
      (congrArg ae volume_restrict_top.symm).le
    have hq := (measurePreserving_add_right (volume : Measure ℝ) (m * r)).quasiMeasurePreserving
    filter_upwards [coeFn_w1pValueL dShift, hv', hq.ae_eq_comp (coeFn_w1pValueL dExt),
      hq.ae_eq_comp (coeFn_extendByZero_w1p0 tMin tMax d₀)] with t h1 h2 h3t h4
    dsimp only [Function.comp_def] at h3t h4
    rw [h1, h2, show (AffineIsometryEquiv.constVAdd ℝ ℝ (m * r)) t = t + m * r from add_comm _ _,
      ← h3t]; exact h4
  have hgain : ((memLp_normalGainFun_real hr ha0 alpha).toLp (normalGainFun r a0 alpha) :
      ℝ → ℝ) =ᵐ[volume] normalGainFun r (ha0_lp.toLp a0) alpha := by
    filter_upwards [(memLp_normalGainFun_real hr ha0 alpha).coeFn_toLp, ha0_lp.coeFn_toLp]
      with t ht ha; rw [ht, normalGainFun_def, normalGainFun_def, ha]
  filter_upwards [coeFn_multOp _ (w1pValueL dShift), hgain, hsh_ae,
    coeFn_normalSol (tMin := tMin) (tMax := tMax) hr (ha0_lp.toLp a0) alpha m
      (w1p0ToDataL tMin tMax d₀)]
    with t hm hg hs hns
  rw [hm, hg, hs, hns, normalGainFun_def]
  have hts : t + m * r ∈ Set.Icc tMin tMax ↔ t ∈ Set.Icc (tMin - m * r) (tMax - m * r) :=
    ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
     fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
  · simp only [htm, ↓reduceIte, Set.indicator_of_mem (hts.2 htm)]; ring
  · simp [htm, mt hts.1 htm]

/-- `w_α[m; d] ∈ H¹(ℝ)` whenever `d ∈ H_0^1((tMin, tMax))` and `a ∈ C¹ ∩ W^{1,∞}`. -/
theorem normalSol_mem_w1p_of_w1p0 {tMin tMax r : ℝ} (hr : 0 < r) {a0 : ℝ → ℝ}
    (ha0 : ContDiff ℝ 1 a0) (ha0_lp : MemLp a0 ⊤ (volume : Measure ℝ))
    (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d₀ : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ 2) :
    ∃ w : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2,
      w1pValueL w = normalSol tMin tMax r (ha0_lp.toLp a0) alpha m (w1p0ToDataL tMin tMax d₀) :=
  ⟨normalSolW1p hr ha0 ha0'_lp alpha m d₀,
    w1pValueL_normalSolW1p hr ha0 ha0_lp ha0'_lp alpha m d₀⟩

/-- Differentiability of `m' ↦ w_α[m'; d]` as a map `ℝ → L²(ℝ)` for `d ∈ H_0^1((tMin, tMax))`
(paper lines 1321–1323). -/
theorem hasDerivAt_normalSol_of_w1p0 {tMin tMax r : ℝ} (hr : 0 < r)
    (a : Lp ℝ ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    (d₀ : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ 2) :
    let dExt : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
      (TauCeti.W1p0.extendByZeroL (le_top :
        (⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ ⊤) d₀ :
        TauCeti.W1p0 (volume : Measure ℝ) ⊤ 2)
    HasDerivAt (fun m' ↦ normalSol tMin tMax r a alpha m' (w1p0ToDataL tMin tMax d₀))
      (multOp (normalGainLInfty r a alpha)
        (r • Measure.translateLp (volume : Measure ℝ) 2 (m * r) (w1pDerivL dExt)))
      m := by
  dsimp only
  let dExt : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top :
      (⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ ⊤) d₀ :
      TauCeti.W1p0 (volume : Measure ℝ) ⊤ 2)
  have hcomp := (multOp (normalGainLInfty r a alpha)).hasFDerivAt.comp_hasDerivAt m
    ((hasDerivAt_translateLp_of_w1p dExt (m * r)).scomp_of_eq m
      (by simpa only [one_mul] using (hasDerivAt_id' m).mul_const r) rfl)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun m' ↦ ?_)
  dsimp only [Function.comp_def]; refine Lp.ext ?_
  have hc := (measurePreserving_add_right (volume : Measure ℝ)
    (m' * r)).quasiMeasurePreserving.ae_eq_comp (coeFn_extendByZero_w1p0 tMin tMax d₀)
  filter_upwards [coeFn_normalSol (tMin := tMin) (tMax := tMax) hr a alpha m'
      (w1p0ToDataL tMin tMax d₀),
    coeFn_multOp (normalGainLInfty r a alpha)
      (Measure.translateLp (volume : Measure ℝ) 2 (m' * r) (w1pValueL dExt)),
    coeFn_normalGainLInfty r a alpha,
    Measure.coeFn_translateLp (m' * r) (w1pValueL dExt), hc] with t hns hm hg htr_t hc_t
  dsimp only [Function.comp_def] at htr_t hc_t
  rw [hns, hm, hg, normalGainFun_def, htr_t, hc_t]
  have hts : t + m' * r ∈ Set.Icc tMin tMax ↔ t ∈ Set.Icc (tMin - m' * r) (tMax - m' * r) :=
    ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
     fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  by_cases htm : t ∈ Set.Icc (tMin - m' * r) (tMax - m' * r)
  · simp only [htm, ↓reduceIte, Set.indicator_of_mem (hts.2 htm)]; ring
  · simp [htm, mt hts.1 htm]

private lemma clm_slope_split {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (F₁ F₀ : V →L[ℝ] W) (x y z q : V) (h : ℝ) :
    h⁻¹ • (F₁ x - F₀ y) - F₀ (q + z) =
      F₁ (h⁻¹ • (x - y) - z) + (F₁ z - F₀ z) + (h⁻¹ • (F₁ y - F₀ y) - F₀ q) := by
  simp only [map_sub, map_smul, map_add, smul_sub]; abel

private lemma hasDerivAt_forwardOp_comp {tMin tMax r m : ℝ}
    {u : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {u' : Lp ℝ 2 (volume : Measure ℝ)}
    (hu : HasDerivAt u u' m)
    {w₀ : TauCeti.W1p (volume : Measure ℝ) (⊤ : TopologicalSpace.Opens ℝ) 2}
    (hw₀ : u m = w1pValueL w₀) :
    HasDerivAt (fun m' ↦ forwardOp tMin tMax r m' (u m'))
      (forwardOp tMin tMax r m (qOp r 1 w₀ + u')) m := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have ht1 : Filter.Tendsto (fun h : ℝ ↦ |(4 * Real.pi * r)⁻¹| * ‖h⁻¹ • (u (m + h) - u m) - u'‖)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.1
      (hasDerivAt_iff_tendsto_slope_zero.1 hu)).const_mul |(4 * Real.pi * r)⁻¹|
  have ht2 : Filter.Tendsto
      (fun h : ℝ ↦ ‖forwardOp tMin tMax r (m + h) u' - forwardOp tMin tMax r m u'‖)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (𝓝 0) := by
    let L := (4 * Real.pi * r)⁻¹ •
      LpToLpRestrictCLM ℝ ℝ ℝ (volume : Measure ℝ) 2 (Set.Icc tMin tMax)
    have hcont : Continuous fun h : ℝ ↦ forwardOp tMin tMax r (m + h) u' := by
      simp_rw [show ∀ m' : ℝ, forwardOp tMin tMax r m' u' =
          L (Measure.translateLp (volume : Measure ℝ) 2 (-(m' * r)) u') from fun m' ↦ by
        simp only [forwardOp_def, L, smul_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      ]
      exact L.continuous.comp ((Measure.continuous_translateLp (by norm_num) u').comp
        ((continuous_const.add continuous_id).mul continuous_const).neg)
    have ht := (hcont.continuousAt (x := 0)).tendsto; rw [add_zero] at ht
    exact (tendsto_iff_norm_sub_tendsto_zero.1 ht).mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hsum := (ht1.add ht2).add (tendsto_iff_norm_sub_tendsto_zero.1
    (hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_forwardOp_of_w1p tMin tMax r m w₀)))
  rw [add_zero, add_zero] at hsum
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) hsum
  rw [clm_slope_split (forwardOp tMin tMax r (m + h)) (forwardOp tMin tMax r m)
    (u (m + h)) (u m) u' (qOp r 1 w₀) h, hw₀]
  exact norm_add₃_le.trans (add_le_add
    (add_le_add (norm_forwardOp_apply_le tMin tMax r (m + h) _) le_rfl) le_rfl)

/-- Algebraic derivation of `\label{eqn:djq}` for `d ∈ H_0^1((tMin, tMax))` via the normal
equation and skew-adjointness of `Q[m] δm` (paper lines 1327–1354). -/
theorem deriv_vpmObj_eq_commutator_of_w1p0 {tMin tMax r : ℝ} (hr : 0 < r)
    {a0 : ℝ → ℝ} (ha0 : ContDiff ℝ 1 a0) (ha0_lp : MemLp a0 ⊤ (volume : Measure ℝ))
    (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d₀ : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ 2}
    (hd : w1p0ToDataL tMin tMax d₀ ≠ 0) :
    let a := ha0_lp.toLp a0
    let a' := ha0'_lp.toLp (deriv a0)
    let d := w1p0ToDataL tMin tMax d₀
    deriv (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d) m =
      (alpha ^ 2 / (2 * ‖d‖ ^ 2)) * ⟪normalSol tMin tMax r a alpha m d,
        commutatorMultOp r 1 a a' (normalSol tMin tMax r a alpha m d)⟫_ℝ := by
  dsimp only
  let a := ha0_lp.toLp a0; let a' := ha0'_lp.toLp (deriv a0)
  let d := w1p0ToDataL tMin tMax d₀
  let w : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun m' ↦ normalSol tMin tMax r a alpha m' d
  let w₀ := normalSolW1p hr ha0 ha0'_lp alpha m d₀
  have hw₀ : w m = w1pValueL w₀ := (w1pValueL_normalSolW1p hr ha0 ha0_lp ha0'_lp alpha m d₀).symm
  let dExt : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    (TauCeti.W1p0.extendByZeroL (le_top :
      (⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ≤ ⊤) d₀ :
      TauCeti.W1p0 (volume : Measure ℝ) ⊤ 2)
  let w' : Lp ℝ 2 (volume : Measure ℝ) := multOp (normalGainLInfty r a alpha)
    (r • Measure.translateLp (volume : Measure ℝ) 2 (m * r) (w1pDerivL dExt))
  have hw' : HasDerivAt w w' m := hasDerivAt_normalSol_of_w1p0 hr a alpha m d₀
  have hFw := hasDerivAt_forwardOp_comp (tMin := tMin) (tMax := tMax) (r := r) hw' hw₀
  have hJ : HasDerivAt (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d)
      ((1 / (2 * ‖d‖ ^ 2)) * (2 * ⟪forwardOp tMin tMax r m (w m) - d,
        forwardOp tMin tMax r m (qOp r 1 w₀ + w')⟫_ℝ +
        alpha ^ 2 * (2 * ⟪multOp a (w m), multOp a w'⟫_ℝ))) m := by
    rw [show (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d) = fun m' ↦ (1 / (2 * ‖d‖ ^ 2)) *
        (‖forwardOp tMin tMax r m' (w m') - d‖ ^ 2 + alpha ^ 2 * ‖multOp a (w m')‖ ^ 2) from
      funext fun m' ↦ by
        rw [vpmObj_eq_extObj_normalSol hr _ _ _ hd, extObj_def, relError_def, extPenalty_def]
        ring]
    exact ((hFw.sub_const d).norm_sq.add
      (((multOp a).hasFDerivAt.comp_hasDerivAt m hw').norm_sq.const_mul (alpha ^ 2))).const_mul _
  have hnorm_eq : forwardAdjointOp tMin tMax r m (forwardOp tMin tMax r m (w m) - d) =
      -(alpha ^ 2 • multOp a (multOp a (w m))) := by
    have hn := normalOp_normalSol_eq hr a alpha m d
    rw [normalOp_apply, adjoint_multOp] at hn
    rw [map_sub, sub_eq_iff_eq_add, neg_add_eq_sub]; exact eq_sub_of_add_eq hn
  have hcancel : ⟪forwardOp tMin tMax r m (w m) - d, forwardOp tMin tMax r m w'⟫_ℝ +
      alpha ^ 2 * ⟪multOp a (w m), multOp a w'⟫_ℝ = 0 := by
    rw [real_inner_comm (forwardOp tMin tMax r m w') _, inner_forwardOp_eq_inner_forwardAdjointOp,
      hnorm_eq, inner_neg_right, inner_smul_right, ← inner_multOp_eq,
      real_inner_comm (multOp a w') _]; ring
  have hq : ⟪forwardOp tMin tMax r m (w m) - d, forwardOp tMin tMax r m (qOp r 1 w₀)⟫_ℝ =
      -(alpha ^ 2) * ⟪qOp r 1 w₀, multOp a (multOp a (w m))⟫_ℝ := by
    rw [real_inner_comm (forwardOp tMin tMax r m (qOp r 1 w₀)) _,
      inner_forwardOp_eq_inner_forwardAdjointOp, hnorm_eq, inner_neg_right, inner_smul_right]
    ring
  have hq2 : 2 * (-⟪qOp r 1 w₀, multOp a (multOp a (w m))⟫_ℝ) =
      ⟪w m, commutatorMultOp r 1 a a' (w m)⟫_ℝ := by
    have hcomm := commutator_qOp_multOp_sq r 1 ha0 ha0_lp ha0'_lp w₀
    let w_sq := w1pMult ha0 ha0_lp ha0'_lp (w1pMult ha0 ha0_lp ha0'_lp w₀)
    have h1 := inner_qOp_eq_neg_inner_qOp r 1 w₀ w_sq; rw [hcomm.1, ← hw₀] at h1
    have h3 : ⟪w m, qOp r 1 w_sq⟫_ℝ = ⟪w m, commutatorMultOp r 1 a a' (w m)⟫_ℝ +
        ⟪w m, multOp a (multOp a (qOp r 1 w₀))⟫_ℝ := by
      rw [eq_add_of_sub_eq hcomm.2, ← hw₀, inner_add_right]
    have h4 : ⟪w m, multOp a (multOp a (qOp r 1 w₀))⟫_ℝ =
        ⟪qOp r 1 w₀, multOp a (multOp a (w m))⟫_ℝ := by
      rw [← inner_multOp_eq, ← inner_multOp_eq, real_inner_comm]
    linarith
  rw [hJ.deriv, map_add, inner_add_right]
  have hmain : 2 * (⟪forwardOp tMin tMax r m (w m) - d, forwardOp tMin tMax r m (qOp r 1 w₀)⟫_ℝ +
        ⟪forwardOp tMin tMax r m (w m) - d, forwardOp tMin tMax r m w'⟫_ℝ) +
      alpha ^ 2 * (2 * ⟪multOp a (w m), multOp a w'⟫_ℝ) =
      alpha ^ 2 * ⟪w m, commutatorMultOp r 1 a a' (w m)⟫_ℝ := by nlinarith [hq, hcancel, hq2]
  rw [hmain]; ring

/-- Explicit integral formula for the commutator expression in `\label{eqn:djq}`
(`commutatorMultOp`) showing exact agreement with `\label{eqn:dexpjgen}` (paper lines
1363–1366). -/
theorem commutator_normalSol_eq_dexpjgen {tMin tMax r : ℝ} (hr : 0 < r)
    {a0 : ℝ → ℝ} (ha0_lp : MemLp a0 ⊤ (volume : Measure ℝ))
    (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ)) (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    let a := ha0_lp.toLp a0
    let a' := ha0'_lp.toLp (deriv a0)
    (alpha ^ 2 / (2 * ‖d‖ ^ 2)) * ⟪normalSol tMin tMax r a alpha m d,
        commutatorMultOp r 1 a a' (normalSol tMin tMax r a alpha m d)⟫_ℝ =
      (-r * (4 * Real.pi * r * alpha) ^ 2 / ‖d‖ ^ 2) * ∫ t in tMin..tMax,
        (a0 (t - m * r) * deriv a0 (t - m * r)) /
          (1 + (4 * Real.pi * r * alpha * a0 (t - m * r)) ^ 2) ^ 2 * d t ^ 2 := by
  dsimp only; let a := ha0_lp.toLp a0; let a' := ha0'_lp.toLp (deriv a0)
  have hshift :
      ∫ t : ℝ, ⟪normalSol tMin tMax r a alpha m d t,
          commutatorMultOp r 1 a a' (normalSol tMin tMax r a alpha m d) t⟫_ℝ =
        ∫ t : ℝ, (Set.Icc tMin tMax).indicator (fun u ↦ -2 * r * (4 * Real.pi * r) ^ 2 *
          ((a0 (u - m * r) * deriv a0 (u - m * r)) /
            (1 + (4 * Real.pi * r * alpha * a0 (u - m * r)) ^ 2) ^ 2 * d u ^ 2))
          (t + m * r) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_normalSol (tMin := tMin) (tMax := tMax) hr a alpha m d,
      coeFn_commutatorMultOp r 1 a a' (normalSol tMin tMax r a alpha m d),
      ha0_lp.coeFn_toLp, ha0'_lp.coeFn_toLp] with t hns hc ha ha'
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hc, hns, (ha : (a : ℝ → ℝ) t = a0 t), (ha' : (a' : ℝ → ℝ) t = deriv a0 t)]
    have hts : t + m * r ∈ Set.Icc tMin tMax ↔ t ∈ Set.Icc (tMin - m * r) (tMax - m * r) :=
      ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
       fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
    · simp only [htm, ↓reduceIte, Set.indicator_of_mem (hts.2 htm), add_sub_cancel_right]
      have hpi : 4 * Real.pi * r ≠ 0 := by positivity
      have hden1 : (4 * Real.pi * r)⁻¹ ^ 2 + alpha ^ 2 * a0 t ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (4 * Real.pi * r * alpha * a0 t) ^ 2 ≠ 0 := by positivity
      field_simp [hpi, hden1, hden2]
    · simp [htm, mt hts.1 htm]
  have hinner :
      ⟪normalSol tMin tMax r a alpha m d,
        commutatorMultOp r 1 a a' (normalSol tMin tMax r a alpha m d)⟫_ℝ =
        -2 * r * (4 * Real.pi * r) ^ 2 * ∫ t in tMin..tMax,
          (a0 (t - m * r) * deriv a0 (t - m * r)) /
            (1 + (4 * Real.pi * r * alpha * a0 (t - m * r)) ^ 2) ^ 2 * d t ^ 2 := by
    rw [L2.inner_def, hshift, integral_add_right_eq_self _ (m * r),
      integral_indicator measurableSet_Icc, integral_const_mul,
      intervalIntegral.integral_of_le (tMin_lt_tMax_of_data_ne_zero hd).le,
      ← integral_Icc_eq_integral_Ioc]
  rw [hinner]; ring

/-- Extension of `\label{eqn:djq}` by continuity from `H_0^1((tMin, tMax))` to all
`d ∈ L²([tMin, tMax])` (paper lines 1355–1361). -/
theorem deriv_vpmObj_eq_commutator {tMin tMax r : ℝ} (hr : 0 < r)
    {a0 : ℝ → ℝ} (ha0 : ContDiff ℝ 1 a0)
    (ha0_lp : MemLp a0 ⊤ (volume : Measure ℝ))
    (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ))
    (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    let a := ha0_lp.toLp a0
    let a' := ha0'_lp.toLp (deriv a0)
    deriv (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d) m =
      (alpha ^ 2 / (2 * ‖d‖ ^ 2)) *
        ⟪normalSol tMin tMax r a alpha m d,
          commutatorMultOp r 1 a a' (normalSol tMin tMax r a alpha m d)⟫_ℝ := by
  dsimp only
  let a := ha0_lp.toLp a0; let a' := ha0'_lp.toLp (deriv a0)
  let μI := (volume : Measure ℝ).restrict (Set.Icc tMin tMax)
  let g : ℝ → ℝ := fun t ↦ (a0 (t - m * r) * deriv a0 (t - m * r)) /
    (1 + (4 * Real.pi * r * alpha * a0 (t - m * r)) ^ 2) ^ 2
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := forall_abs_le_of_continuous_memLp_top ha0.continuous ha0_lp
  obtain ⟨K₁, _, hK₁⟩ :=
    forall_abs_le_of_continuous_memLp_top (ha0.continuous_deriv le_rfl) ha0'_lp
  have hg_cont : Continuous g := by
    dsimp only [g]; fun_prop (disch := exact fun _ ↦ by positivity)
  have hg_lp : MemLp g ⊤ μI := memLp_top_of_bound hg_cont.aestronglyMeasurable (K₀ * K₁)
    (Filter.Eventually.of_forall fun t ↦ by
      have hden : 1 ≤ (1 + (4 * Real.pi * r * alpha * a0 (t - m * r)) ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (4 * Real.pi * r * alpha * a0 (t - m * r))]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hden), abs_mul]
      exact (div_le_self (by positivity) hden).trans
        (mul_le_mul (hK₀ _) (hK₁ _) (abs_nonneg _) hK₀_nn))
  let g_lp := hg_lp.toLp g
  let M_op : Lp ℝ 2 μI →L[ℝ] Lp ℝ 2 μI := (ContinuousLinearMap.mul ℝ ℝ).holderL μI ⊤ 2 2 g_lp
  have hM_inner : ∀ u : Lp ℝ 2 μI,
      ⟪u, M_op u⟫_ℝ = ∫ t in Set.Icc tMin tMax, g t * u t ^ 2 := fun u ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    have hm_coe : (M_op u : ℝ → ℝ) =ᵐ[μI] fun t ↦ g_lp t * u t := by
      simpa only [M_op, ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.mul_apply']
        using (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) g_lp u
    filter_upwards [hm_coe, hg_lp.coeFn_toLp] with t hm hgt
    simp only [RCLike.inner_apply, conj_trivial]; rw [hm, (hgt : (g_lp : ℝ → ℝ) t = g t)]; ring
  let Q_L : Lp ℝ 2 μI → ℝ := fun u ↦ (-r * (4 * Real.pi * r * alpha) ^ 2) * ⟪u, M_op u⟫_ℝ
  let Q_R : Lp ℝ 2 μI → ℝ := fun u ↦ (alpha ^ 2 / 2) * ⟪normalSol tMin tMax r a alpha m u,
    commutatorMultOp r 1 a a' (normalSol tMin tMax r a alpha m u)⟫_ℝ
  have hns_cont : Continuous (normalSol tMin tMax r a alpha m) :=
    (LipschitzWith.of_dist_le_mul (K := Real.nnabs (4 * Real.pi * r)) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← normalSol_sub, Real.coe_nnabs]
      exact norm_normalSol_le tMin tMax r a alpha m (u - v)).continuous
  have hQ_L_eq : ∀ {u : Lp ℝ 2 μI}, u ≠ 0 →
      Q_L u = ‖u‖ ^ 2 * deriv (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' u) m :=
    fun {u} hu ↦ by
      have hd_u := (hasDerivAt_vpmObj_of_redsimple hr ha0 ha0_lp ha0'_lp alpha m hu).deriv
      have hM_u : ∫ t in tMin..tMax, g t * u t ^ 2 = ⟪u, M_op u⟫_ℝ := by
        rw [hM_inner u, intervalIntegral.integral_of_le (tMin_lt_tMax_of_data_ne_zero hu).le,
          integral_Icc_eq_integral_Ioc]
      rw [hM_u] at hd_u
      change deriv (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' u) m =
        (-r * (4 * Real.pi * r * alpha) ^ 2 / ‖u‖ ^ 2) * ⟪u, M_op u⟫_ℝ at hd_u
      dsimp only [Q_L]; rw [hd_u, ← mul_assoc]
      have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu); field_simp [hnorm]
  have hdense : ∀ d₀ : TauCeti.W1p0 (volume : Measure ℝ) ⟨Set.Ioo tMin tMax, isOpen_Ioo⟩ 2,
      Q_L (w1p0ToDataL tMin tMax d₀) = Q_R (w1p0ToDataL tMin tMax d₀) := fun d₀ ↦ by
    let u := w1p0ToDataL tMin tMax d₀
    by_cases hu : u = 0
    · change Q_L u = Q_R u; dsimp only [Q_L, Q_R]
      rw [hu, inner_zero_left, normalSol_zero, inner_zero_left, mul_zero, mul_zero]
    · have hdw := deriv_vpmObj_eq_commutator_of_w1p0 hr ha0 ha0_lp ha0'_lp alpha m hu
      change deriv (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' u) m =
        (alpha ^ 2 / (2 * ‖u‖ ^ 2)) * ⟪normalSol tMin tMax r a alpha m u,
          commutatorMultOp r 1 a a' (normalSol tMin tMax r a alpha m u)⟫_ℝ at hdw
      have hmul : ‖u‖ ^ 2 * (alpha ^ 2 / (2 * ‖u‖ ^ 2)) = alpha ^ 2 / 2 := by
        field_simp [norm_ne_zero_iff.mpr hu]
      rw [hQ_L_eq hu, hdw, ← mul_assoc, hmul]
  have hfull : Q_L d = Q_R d := congrFun ((denseRange_w1p0ToDataL tMin tMax).equalizer
    ((continuous_id.inner M_op.continuous).const_mul _)
    ((hns_cont.inner ((commutatorMultOp r 1 a a').continuous.comp hns_cont)).const_mul _)
    (funext hdense)) d
  have hnorm_d : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have h2 := congrArg ((‖d‖ ^ 2)⁻¹ * ·) ((hQ_L_eq hd).symm.trans hfull)
  dsimp only [Q_R] at h2; rw [← mul_assoc, inv_mul_cancel₀ hnorm_d, one_mul] at h2
  rw [h2]; ring

/-- Combined equivalence between `deriv (vpmObj · d) m`, the commutator formula `\label{eqn:djq}`,
and `\label{eqn:dexpjgen}` for all nonzero `d ∈ L²([tMin, tMax])`. -/
theorem deriv_vpmObj_eq_commutator_eq_dexpjgen {tMin tMax r : ℝ} (hr : 0 < r)
    {a0 : ℝ → ℝ} (ha0 : ContDiff ℝ 1 a0)
    (ha0_lp : MemLp a0 ⊤ (volume : Measure ℝ))
    (ha0'_lp : MemLp (deriv a0) ⊤ (volume : Measure ℝ))
    (alpha m : ℝ)
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} (hd : d ≠ 0) :
    let a := ha0_lp.toLp a0
    let a' := ha0'_lp.toLp (deriv a0)
    deriv (fun m' ↦ vpmObj tMin tMax r (multOp a) alpha m' d) m =
      (alpha ^ 2 / (2 * ‖d‖ ^ 2)) *
        ⟪normalSol tMin tMax r a alpha m d,
          commutatorMultOp r 1 a a' (normalSol tMin tMax r a alpha m d)⟫_ℝ ∧
      (alpha ^ 2 / (2 * ‖d‖ ^ 2)) *
        ⟪normalSol tMin tMax r a alpha m d,
          commutatorMultOp r 1 a a' (normalSol tMin tMax r a alpha m d)⟫_ℝ =
        (-r * (4 * Real.pi * r * alpha) ^ 2 / ‖d‖ ^ 2) *
          ∫ t in tMin..tMax,
            (a0 (t - m * r) * deriv a0 (t - m * r)) /
              (1 + (4 * Real.pi * r * alpha * a0 (t - m * r)) ^ 2) ^ 2 * d t ^ 2 :=
  ⟨deriv_vpmObj_eq_commutator hr ha0 ha0_lp ha0'_lp alpha m hd,
    commutator_normalSol_eq_dexpjgen hr ha0_lp ha0'_lp alpha m hd⟩

end Papers.arxiv_2110_15494

end

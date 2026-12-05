module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.InnerProductSpace.NilpotentNumericalRadius
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Papers.arxiv_2106_01646.EnergyInterpolation

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Modified Hilbert Transformation and Coercive Energy-Space Formulation

This module formalizes Sections 3 and 4 of Steinbach, Urzúa-Torres, and Zank
(`arXiv:2106.01646v1`):

1. **Section 3 (`lines 579–640`)**: the half-integer Fourier series expansions on `L^2(0, T)`, the
   series definition of the modified Hilbert transformation `\mathcal{H}_T` (``),
   its isometric property `H^{1/2}_{0,}(0, T) \simeq_{li} H^{1/2}_{,0}(0, T)` with
   `\langle \partial_t u, \mathcal{H}_T u \rangle_{(0, T)} = ‖u‖_{H^{1/2}_{0,}(0, T)}^2`, and
   the Cauchy–Schwarz estimate (``).
2. **Section 4 (`lines 643–951`)**: the space-time variational bilinear form
   `a_{\mathcal{H}_T}(w, v) = \langle v, \mathcal{H}_T V w \rangle_\Sigma`, its `L^2(\Sigma)`
   representation and continuity bound `|a_{\mathcal{H}_T}(w, v)| \le ‖v‖ ‖w‖`, the Fourier
   coupling coefficients `b_{k\ell}` and Gram matrices `C_m` yielding the ellipticity estimate
   (``, Eq. ``), the spectral bound and unconditional
   coercivity `\sin^2(\pi / (2(n + 1))) ‖w‖^2 \le a_{\mathcal{H}_T}(w, w)`
   (``, Eq. ``) via the Haagerup–de la Harpe
   numerical-radius inequality, and unique Lax–Milgram solvability.

## Main declarations

* `Papers.arxiv_2106_01646.halfIntSinSeries_hasSum`,
  `Papers.arxiv_2106_01646.halfIntCosSeries_hasSum`,
  `Papers.arxiv_2106_01646.halfIntSinCoeff_hasSum`,
  `Papers.arxiv_2106_01646.halfIntCosCoeff_hasSum`,
  `Papers.arxiv_2106_01646.modifiedHilbert_hasSum_coeff`: Fourier series expansions of `u` and
  `\mathcal{H}_T u` on `L^2(0, T)`.
* `Papers.arxiv_2106_01646.timeDerivHHalfInterval`,
  `Papers.arxiv_2106_01646.inner_timeDerivHHalfInterval_modifiedHilbert_self`,
  `Papers.arxiv_2106_01646.abs_inner_timeDerivHHalfInterval_modifiedHilbert_le`: half-order time
  derivative duality and Cauchy–Schwarz estimate (``).
* `Papers.arxiv_2106_01646.modifiedHilbertForm`,
  `Papers.arxiv_2106_01646.modifiedHilbertForm_eq_inner_volterraHHalf`,
  `Papers.arxiv_2106_01646.modifiedHilbertForm_l2_eq`,
  `Papers.arxiv_2106_01646.abs_modifiedHilbertForm_le`: bilinear form `a_{\mathcal{H}_T}` and
  continuity bound.
* `Papers.arxiv_2106_01646.bCoeff`, `Papers.arxiv_2106_01646.couplingGramMatrix`,
  `Papers.arxiv_2106_01646.maxEigenvalueCoupling`, `Papers.arxiv_2106_01646.lemma_hv`: Fourier
  coupling matrix `C_m` and ellipticity estimate (``).
* `Papers.arxiv_2106_01646.proposition_c_of_spectral_bound`,
  `Papers.arxiv_2106_01646.ellipticity_hv_unconditional`,
  `Papers.arxiv_2106_01646.isCoercive_modifiedHilbertForm`,
  `Papers.arxiv_2106_01646.modifiedHilbertSingleLayerCLE`,
  `Papers.arxiv_2106_01646.concrete_modifiedHilbertForm_witness`: conditional and unconditional
  coercivity (``, ``) and Lax–Milgram isomorphism.

## Source correspondence

* `paper.tex`, Section 3 (`lines 579–640`) and Section 4
  (`lines 643–951`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral
open scoped Real InnerProductSpace Interval Topology Matrix

namespace Papers.arxiv_2106_01646

/-! ### 1. Section 3: Modified Hilbert Transformation on `L^2(0, T)` and `H^{1/2}_{0,}(0, T)` -/

section ModifiedHilbertSection

/-- `L^2(0, T)` convergence of the normalized half-integer Fourier sine series of `u`. -/
theorem halfIntSinSeries_hasSum {T : ℝ} (hT : 0 < T) (u : L2Interval T) :
    HasSum (fun k ↦ (halfIntSinBasis hT).repr u k • halfIntSinLp hT k) u := by
  simpa only [halfIntSinBasis_apply] using (halfIntSinBasis hT).hasSum_repr u

/-- `L^2(0, T)` convergence of the normalized half-integer Fourier cosine series of `u`. -/
theorem halfIntCosSeries_hasSum {T : ℝ} (hT : 0 < T) (u : L2Interval T) :
    HasSum (fun k ↦ (halfIntCosBasis hT).repr u k • halfIntCosLp hT k) u := by
  simpa only [halfIntCosBasis_apply] using (halfIntCosBasis hT).hasSum_repr u

private lemma sqrt_two_div_mul_sqrt_div_two {T : ℝ} (hT : 0 < T) :
    Real.sqrt (2 / T) * Real.sqrt (T / 2) = 1 := by
  rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hT.ne', div_self two_ne_zero,
    Real.sqrt_one]

/-- `L^2(0, T)` convergence of the unnormalized half-integer Fourier sine series
`u(t) = \sum_{k=0}^\infty u_k \sin((\frac{\pi}{2} + k\pi)\frac{t}{T})`. -/
theorem halfIntSinCoeff_hasSum {T : ℝ} (hT : 0 < T) (u : L2Interval T) :
    HasSum (fun k ↦ halfIntSinCoeff T u k • ((Real.sqrt (T / 2)) • halfIntSinLp hT k)) u := by
  refine (halfIntSinSeries_hasSum hT u).congr_fun fun k ↦ ?_
  rw [halfIntSinCoeff_eq_sqrt_mul_repr hT u k, smul_smul, mul_right_comm,
    sqrt_two_div_mul_sqrt_div_two hT, one_mul]

/-- `L^2(0, T)` convergence of the unnormalized half-integer Fourier cosine series
`u(t) = \sum_{k=0}^\infty \overline{u}_k \cos((\frac{\pi}{2} + k\pi)\frac{t}{T})`. -/
theorem halfIntCosCoeff_hasSum {T : ℝ} (hT : 0 < T) (u : L2Interval T) :
    HasSum (fun k ↦ halfIntCosCoeff T u k • ((Real.sqrt (T / 2)) • halfIntCosLp hT k)) u := by
  refine (halfIntCosSeries_hasSum hT u).congr_fun fun k ↦ ?_
  rw [halfIntCosCoeff_eq_sqrt_mul_repr hT u k, smul_smul, mul_right_comm,
    sqrt_two_div_mul_sqrt_div_two hT, one_mul]

/-- Series definition of the modified Hilbert transformation (``, Eq. 3.2):
`\mathcal{H}_T u(t) = \sum_{k=0}^\infty u_k \cos((\frac{\pi}{2} + k\pi)\frac{t}{T})` in
`L^2(0, T)`. -/
theorem modifiedHilbert_hasSum_coeff {T : ℝ} (hT : 0 < T) (u : L2Interval T) :
    HasSum (fun k ↦ halfIntSinCoeff T u k • ((Real.sqrt (T / 2)) • halfIntCosLp hT k))
      (modifiedHilbert hT u) := by
  refine (hasSum_modifiedHilbert hT u).congr_fun fun k ↦ ?_
  rw [halfIntSinCoeff_eq_sqrt_mul_repr hT u k, smul_smul, mul_right_comm,
    sqrt_two_div_mul_sqrt_div_two hT, one_mul]

/-- Half-order weak time derivative `\partial_t : H^{1/2}_{0,}(0, T) \simeq_{li}
[H^{1/2}_{,0}(0, T)]'`, defined as the inverse of the isometric Volterra isomorphism
`\partial_t^{-1}`. -/
def timeDerivHHalfInterval {T : ℝ} (hT : 0 < T) :
    HHalfLeftZero hT ≃ₗᵢ[ℝ] StrongDual ℝ (HHalfRightZero hT) :=
  (volterraHHalfInterval hT).symm

/-- Definitional expansion of `timeDerivHHalfInterval`. -/
theorem timeDerivHHalfInterval_def {T : ℝ} (hT : 0 < T) :
    timeDerivHHalfInterval hT = (volterraHHalfInterval hT).symm := by
  rfl

private lemma volterraL2_eq_volterraIntCLM_interval {T : ℝ} (hT : 0 < T) (w : L2Interval T) :
    volterraL2 hT w = volterraIntCLM hT w := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_volterraL2 hT w, coeFn_volterraIntCLM hT w] with t ht1 ht2
  rw [ht1, ht2]

private lemma modifiedHilbert_volterraL2_eq_halfInvCos_sq {T : ℝ} (hT : 0 < T)
    (w : L2Interval T) :
    modifiedHilbert hT (volterraL2 hT w) = halfInvCosCLM hT (halfInvCosCLM hT w) := by
  rw [volterraL2_eq_volterraIntCLM_interval hT w]
  apply (halfIntCosBasis hT).repr.injective
  ext k
  rw [halfIntCosBasis_repr_modifiedHilbert, halfIntSinBasis_repr_volterraIntCLM hT w k,
    halfIntCosBasis_repr_halfInvCosCLM, halfIntCosBasis_repr_halfInvCosCLM, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt (halfIntFreq_pos hT k).le]

private lemma toDual_modifiedHilbertHHalfInterval_volterraHHalfInterval {T : ℝ} (hT : 0 < T)
    (ψ : StrongDual ℝ (HHalfRightZero hT)) :
    InnerProductSpace.toDual ℝ (HHalfRightZero hT)
      (modifiedHilbertHHalfInterval hT (volterraHHalfInterval hT ψ)) = ψ := by
  have hc1 : Continuous (fun φ : StrongDual ℝ (HHalfRightZero hT) ↦
      InnerProductSpace.toDual ℝ (HHalfRightZero hT)
        (modifiedHilbertHHalfInterval hT (volterraHHalfInterval hT φ))) :=
    (InnerProductSpace.toDual ℝ (HHalfRightZero hT)).continuous.comp
      ((modifiedHilbertHHalfInterval hT).continuous.comp (volterraHHalfInterval hT).continuous)
  refine (denseRange_l2ToHHalfRightZeroDual hT).induction_on ψ
    (isClosed_eq hc1 continuous_id) fun w ↦ ?_
  ext φ
  rw [InnerProductSpace.toDual_apply_apply, HHalfRightZero.inner_eq, l2ToHHalfRightZeroDual_apply,
    φ.val_eq, ← inner_halfInvCosCLM]
  congr 1
  apply halfInvCosCLM_injective hT
  have hval := (modifiedHilbertHHalfInterval hT
    (volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT w))).val_eq
  rw [← hval, modifiedHilbertHHalfInterval_val, volterraHHalfInterval_l2_val,
    modifiedHilbert_volterraL2_eq_halfInvCos_sq hT w]

/-- Duality pairing formula `\langle \partial_t u, \varphi \rangle_{(0, T)} =
\langle \mathcal{H}_T u, \varphi \rangle_{H^{1/2}_{,0}(0, T)}`. -/
@[simp]
theorem timeDerivHHalfInterval_apply {T : ℝ} (hT : 0 < T) (u : HHalfLeftZero hT)
    (φ : HHalfRightZero hT) :
    timeDerivHHalfInterval hT u φ = ⟪modifiedHilbertHHalfInterval hT u, φ⟫_ℝ := by
  have heq : timeDerivHHalfInterval hT u =
      InnerProductSpace.toDual ℝ (HHalfRightZero hT) (modifiedHilbertHHalfInterval hT u) := by
    rw [timeDerivHHalfInterval_def, LinearIsometryEquiv.symm_apply_eq]
    have h := congr_arg (volterraHHalfInterval hT)
      (toDual_modifiedHilbertHHalfInterval_volterraHHalfInterval hT
        ((volterraHHalfInterval hT).symm u))
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm
  rw [heq, InnerProductSpace.toDual_apply_apply]

/-- Isometric energy identity `\langle \partial_t u, \mathcal{H}_T u \rangle_{(0, T)} =
‖u‖_{H^{1/2}_{0,}(0, T)}^2` for all `u \in H^{1/2}_{0,}(0, T)` (Section 3, line 611). -/
theorem inner_timeDerivHHalfInterval_modifiedHilbert_self {T : ℝ} (hT : 0 < T)
    (u : HHalfLeftZero hT) :
    timeDerivHHalfInterval hT u (modifiedHilbertHHalfInterval hT u) = ‖u‖ ^ 2 := by
  rw [timeDerivHHalfInterval_apply, real_inner_self_eq_norm_sq,
    (modifiedHilbertHHalfInterval hT).norm_map]

/-- Cauchy–Schwarz inequality for `\langle \partial_t u, \mathcal{H}_T z \rangle_{(0, T)}`
(``, Eq. 3.3, lines 619–623):
`|\langle \partial_t u, \mathcal{H}_T z \rangle_{(0, T)}| \le
‖u‖_{H^{1/2}_{0,}(0, T)} ‖z‖_{H^{1/2}_{0,}(0, T)}`. -/
theorem abs_inner_timeDerivHHalfInterval_modifiedHilbert_le {T : ℝ} (hT : 0 < T)
    (u z : HHalfLeftZero hT) :
    |timeDerivHHalfInterval hT u (modifiedHilbertHHalfInterval hT z)| ≤ ‖u‖ * ‖z‖ := by
  rw [timeDerivHHalfInterval_apply]
  calc |⟪modifiedHilbertHHalfInterval hT u, modifiedHilbertHHalfInterval hT z⟫_ℝ|
      ≤ ‖modifiedHilbertHHalfInterval hT u‖ * ‖modifiedHilbertHHalfInterval hT z‖ :=
        abs_real_inner_le_norm _ _
    _ = ‖u‖ * ‖z‖ := by
        rw [(modifiedHilbertHHalfInterval hT).norm_map,
          (modifiedHilbertHHalfInterval hT).norm_map]

end ModifiedHilbertSection

/-! ### 2. Section 4: Bilinear Form `a_{\mathcal{H}_T}` and Continuity -/

section ModifiedHilbertFormSection

private lemma hHalfLeftZero_val_injective {T : ℝ} {hT : 0 < T} {u v : HHalfLeftZero hT}
    (h : u.val = v.val) : u = v :=
  HHalfLeftZero.ext h
    (halfInvSinCLM_injective hT (u.val_eq.symm.trans (h.trans v.val_eq)))

private lemma hHalfRightZero_val_injective {T : ℝ} {hT : 0 < T} {u v : HHalfRightZero hT}
    (h : u.val = v.val) : u = v :=
  HHalfRightZero.ext h
    (halfInvCosCLM_injective hT (u.val_eq.symm.trans (h.trans v.val_eq)))

private lemma volterraHHalf_l2_fst_eq {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    WithLp.fst (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w)) =
      volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.fst w)) := by
  apply hHalfLeftZero_val_injective
  rw [volterraHHalf_l2_fst_val, volterraHHalfInterval_l2_val, volterraSigma_fst]

private lemma volterraHHalf_l2_snd_eq {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    WithLp.snd (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w)) =
      volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.snd w)) := by
  apply hHalfLeftZero_val_injective
  rw [volterraHHalf_l2_snd_val, volterraHHalfInterval_l2_val, volterraSigma_snd]

private lemma toDual_modifiedHilbertHHalf_volterraHHalf {T : ℝ} (hT : 0 < T)
    (ψ : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)
      (modifiedHilbertHHalf hT (volterraHHalf hT ψ)) = ψ := by
  have hc1 : Continuous (fun φ : StrongDual ℝ (HHalfRightZeroSigma hT) ↦
      InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)
        (modifiedHilbertHHalf hT (volterraHHalf hT φ))) :=
    (InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)).continuous.comp
      ((modifiedHilbertHHalf hT).continuous.comp (volterraHHalf hT).continuous)
  refine (denseRange_l2ToHHalfRightZeroSigmaDual hT).induction_on ψ
    (isClosed_eq hc1 continuous_id) fun w ↦ ?_
  ext φ
  rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
    l2ToHHalfRightZeroSigmaDual_apply]
  have hcomp1 : WithLp.fst (modifiedHilbertHHalf hT
      (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))) =
      modifiedHilbertHHalfInterval hT
        (volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.fst w))) := by
    apply hHalfRightZero_val_injective
    rw [modifiedHilbertHHalf_fst_val, modifiedHilbertHHalfInterval_val, volterraHHalf_l2_fst_eq]
  have hcomp2 : WithLp.snd (modifiedHilbertHHalf hT
      (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))) =
      modifiedHilbertHHalfInterval hT
        (volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.snd w))) := by
    apply hHalfRightZero_val_injective
    rw [modifiedHilbertHHalf_snd_val, modifiedHilbertHHalfInterval_val, volterraHHalf_l2_snd_eq]
  change ⟪WithLp.fst (modifiedHilbertHHalf hT
        (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))), WithLp.fst φ⟫_ℝ +
      ⟪WithLp.snd (modifiedHilbertHHalf hT
        (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))), WithLp.snd φ⟫_ℝ = _
  rw [hcomp1, hcomp2, ← InnerProductSpace.toDual_apply_apply,
    ← InnerProductSpace.toDual_apply_apply,
    toDual_modifiedHilbertHHalfInterval_volterraHHalfInterval hT,
    toDual_modifiedHilbertHHalfInterval_volterraHHalfInterval hT,
    l2ToHHalfRightZeroDual_apply, l2ToHHalfRightZeroDual_apply]
  rfl

private lemma singleLayerEnergyCLE_eq_dtSingleLayerHHalfCLE_volterraHHalf {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (w : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    singleLayerEnergyCLE hL hT w = dtSingleLayerHHalfCLE hL hT (volterraHHalf hT w) := by
  have hc1 : Continuous (fun φ : StrongDual ℝ (HHalfRightZeroSigma hT) ↦
      singleLayerEnergyCLE hL hT φ) := (singleLayerEnergyCLE hL hT).continuous
  have hc2 : Continuous (fun φ : StrongDual ℝ (HHalfRightZeroSigma hT) ↦
      dtSingleLayerHHalfCLE hL hT (volterraHHalf hT φ)) :=
    (dtSingleLayerHHalfCLE hL hT).continuous.comp (volterraHHalf hT).continuous
  refine (denseRange_l2ToHHalfRightZeroSigmaDual hT).induction_on w
    (isClosed_eq hc1 hc2) fun f ↦ ?_
  apply WithLp.ofLp_injective (p := 2)
  have hw := DFunLike.congr_fun (dtSingleLayerOp_comp_volterraSigma hL hT) f
  have h1 := congr_arg WithLp.fst hw
  have h2 := congr_arg WithLp.snd hw
  simp only [ContinuousLinearMap.comp_apply, dtSingleLayerOp_fst, dtSingleLayerOp_snd] at h1 h2
  refine Prod.ext (hHalfLeftZero_val_injective ?_) (hHalfLeftZero_val_injective ?_)
  · change (WithLp.fst (singleLayerEnergyCLE hL hT (l2ToHHalfRightZeroSigmaDual hT f))).val =
      (WithLp.fst (dtSingleLayerHHalfCLE hL hT
        (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT f)))).val
    rw [singleLayerEnergyCLE_l2_fst_val, dtSingleLayerHHalfCLE_apply, dtSingleLayerHHalfOp_fst]
    change WithLp.fst (singleLayerL2Op hL hT f) = (1 / 2 : ℝ) •
      ((WithLp.fst (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT f))).val +
        (shiftDelayHHalfLeftCLM hL hT
          (WithLp.snd (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT f)))).val)
    rw [shiftDelayHHalfLeftCLM_val, volterraHHalf_l2_fst_val, volterraHHalf_l2_snd_val]
    exact h1.symm
  · change (WithLp.snd (singleLayerEnergyCLE hL hT (l2ToHHalfRightZeroSigmaDual hT f))).val =
      (WithLp.snd (dtSingleLayerHHalfCLE hL hT
        (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT f)))).val
    rw [singleLayerEnergyCLE_l2_snd_val, dtSingleLayerHHalfCLE_apply, dtSingleLayerHHalfOp_snd]
    change WithLp.snd (singleLayerL2Op hL hT f) = (1 / 2 : ℝ) •
      ((shiftDelayHHalfLeftCLM hL hT
        (WithLp.fst (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT f)))).val +
        (WithLp.snd (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT f))).val)
    rw [shiftDelayHHalfLeftCLM_val, volterraHHalf_l2_fst_val, volterraHHalf_l2_snd_val]
    exact h2.symm

private lemma dtSingleLayerHHalfOp_eq_half_one_add_offDiag {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u : HHalfLeftZeroSigma hT) :
    dtSingleLayerHHalfOp hL hT u = (1 / 2 : ℝ) • (u + offDiagShiftHHalfOp hL hT u) := by
  apply WithLp.ofLp_injective (p := 2)
  refine Prod.ext ?_ ?_
  · change WithLp.fst (dtSingleLayerHHalfOp hL hT u) = _
    rw [dtSingleLayerHHalfOp_fst]
    change (1 / 2 : ℝ) • (WithLp.fst u + shiftDelayHHalfLeftCLM hL hT (WithLp.snd u)) =
      (1 / 2 : ℝ) • (WithLp.fst u + WithLp.fst (offDiagShiftHHalfOp hL hT u))
    rw [offDiagShiftHHalfOp_fst]
  · change WithLp.snd (dtSingleLayerHHalfOp hL hT u) = _
    rw [dtSingleLayerHHalfOp_snd]
    change (1 / 2 : ℝ) • (shiftDelayHHalfLeftCLM hL hT (WithLp.fst u) + WithLp.snd u) =
      (1 / 2 : ℝ) • (WithLp.snd u + WithLp.snd (offDiagShiftHHalfOp hL hT u))
    rw [offDiagShiftHHalfOp_snd, add_comm]

private def modifiedHilbertBilinLM {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    StrongDual ℝ (HHalfRightZeroSigma hT) →ₗ[ℝ]
      StrongDual ℝ (HHalfRightZeroSigma hT) →ₗ[ℝ] ℝ where
  toFun w :=
    { toFun := fun v ↦ v (modifiedHilbertHHalf hT (singleLayerEnergyCLE hL hT w))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' w₁ w₂ := by ext v; simp [map_add]
  map_smul' r w := by ext v; simp [map_smul]

private lemma norm_modifiedHilbertBilinLM_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w v : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    ‖modifiedHilbertBilinLM hL hT w v‖ ≤
      ‖dtSingleLayerHHalfOp hL hT‖ * ‖w‖ * ‖v‖ := by
  change |v (modifiedHilbertHHalf hT (singleLayerEnergyCLE hL hT w))| ≤ _
  have h1 : |v (modifiedHilbertHHalf hT (singleLayerEnergyCLE hL hT w))| ≤
      ‖v‖ * ‖modifiedHilbertHHalf hT (singleLayerEnergyCLE hL hT w)‖ :=
    (Real.norm_eq_abs _).symm.trans_le (v.le_opNorm _)
  rw [(modifiedHilbertHHalf hT).norm_map] at h1
  have hV : singleLayerEnergyCLE hL hT w =
      dtSingleLayerHHalfOp hL hT (volterraHHalf hT w) := by
    rw [singleLayerEnergyCLE_eq_dtSingleLayerHHalfCLE_volterraHHalf, dtSingleLayerHHalfCLE_apply]
  have h2 : ‖singleLayerEnergyCLE hL hT w‖ ≤ ‖dtSingleLayerHHalfOp hL hT‖ * ‖w‖ := by
    rw [hV, ← (volterraHHalf hT).norm_map w]
    exact (dtSingleLayerHHalfOp hL hT).le_opNorm _
  calc |v (modifiedHilbertHHalf hT (singleLayerEnergyCLE hL hT w))|
      ≤ ‖v‖ * ‖singleLayerEnergyCLE hL hT w‖ := h1
    _ ≤ ‖v‖ * (‖dtSingleLayerHHalfOp hL hT‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg v)
    _ = ‖dtSingleLayerHHalfOp hL hT‖ * ‖w‖ * ‖v‖ := by ring

private lemma strongDual_topologicalSpace_eq {T : ℝ} (hT : 0 < T) :
    (inferInstance : SeminormedAddCommGroup
        (StrongDual ℝ (HHalfRightZeroSigma hT))).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (StrongDual ℝ (HHalfRightZeroSigma hT))) := by
  congr 1

private def transportDualBilin {E : Type*}
    {t₁ t₂ : TopologicalSpace E} {m₁ m₂ : AddCommMonoid E}
    {sm₁ : @Module ℝ E _ m₁} {sm₂ : @Module ℝ E _ m₂}
    {tF₁ : TopologicalSpace (@ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E t₁ m₁ ℝ _ _ sm₁ _)}
    {tF₂ : TopologicalSpace (@ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E t₂ m₂ ℝ _ _ sm₂ _)}
    (ht : t₁ = t₂) (hm : m₁ = m₂) (hsm : HEq sm₁ sm₂) (htF : HEq tF₁ tF₂)
    (f : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E t₁ m₁
      (@ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E t₁ m₁ ℝ _ _ sm₁ _) tF₁ _ sm₁ _) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E t₂ m₂
      (@ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E t₂ m₂ ℝ _ _ sm₂ _) tF₂ _ sm₂ _ := by
  subst ht hm; cases eq_of_heq hsm; cases eq_of_heq htF; exact f

private lemma transportDualBilin_apply {E : Type*}
    {t₁ t₂ : TopologicalSpace E} {m₁ m₂ : AddCommMonoid E}
    {sm₁ : @Module ℝ E _ m₁} {sm₂ : @Module ℝ E _ m₂}
    {tF₁ : TopologicalSpace (@ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E t₁ m₁ ℝ _ _ sm₁ _)}
    {tF₂ : TopologicalSpace (@ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E t₂ m₂ ℝ _ _ sm₂ _)}
    (ht : t₁ = t₂) (hm : m₁ = m₂) (hsm : HEq sm₁ sm₂) (htF : HEq tF₁ tF₂)
    (f : @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E t₁ m₁
      (@ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E t₁ m₁ ℝ _ _ sm₁ _) tF₁ _ sm₁ _)
    (x y : E) :
    transportDualBilin ht hm hsm htF f x y = f x y := by
  subst ht hm; cases eq_of_heq hsm; cases eq_of_heq htF; rfl

/-- Space-time modified Hilbert single-layer bilinear form
`a_{\mathcal{H}_T}(w, v) = \langle v, \mathcal{H}_T V w \rangle_\Sigma` on
`[H^{1/2}_{,0}(\Sigma)]'` (Section 4, Eq. 4.1, lines 656–660). -/
def modifiedHilbertForm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    StrongDual ℝ (HHalfRightZeroSigma hT) →L[ℝ]
      StrongDual ℝ (HHalfRightZeroSigma hT) →L[ℝ] ℝ :=
  transportDualBilin (strongDual_topologicalSpace_eq hT) (by rfl) (by exact HEq.rfl)
    (by congr 1)
    (LinearMap.mkContinuous₂ (modifiedHilbertBilinLM hL hT)
      ‖dtSingleLayerHHalfOp hL hT‖
      (norm_modifiedHilbertBilinLM_le hL hT))

/-- Evaluation formula `a_{\mathcal{H}_T}(w, v) = \langle v, \mathcal{H}_T V w \rangle_\Sigma`. -/
@[simp]
theorem modifiedHilbertForm_apply {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w v : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    modifiedHilbertForm hL hT w v =
      v (modifiedHilbertHHalf hT (singleLayerEnergyCLE hL hT w)) := by
  dsimp only [modifiedHilbertForm]
  rw [transportDualBilin_apply]
  exact LinearMap.mkContinuous₂_apply (modifiedHilbertBilinLM hL hT)
    (norm_modifiedHilbertBilinLM_le hL hT) w v

/-- Operator inner-product representation of `a_{\mathcal{H}_T}` in `H^{1/2}_{0,}(\Sigma)`:
`a_{\mathcal{H}_T}(w, v) = \langle \partial_t^{-1} v, (\partial_t V)(\partial_t^{-1} w)
\rangle_{H^{1/2}_{0,}(\Sigma)}`. -/
theorem modifiedHilbertForm_eq_inner_volterraHHalf {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w v : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    modifiedHilbertForm hL hT w v =
      ⟪volterraHHalf hT v, dtSingleLayerHHalfCLE hL hT (volterraHHalf hT w)⟫_ℝ := by
  calc modifiedHilbertForm hL hT w v
      = v (modifiedHilbertHHalf hT (singleLayerEnergyCLE hL hT w)) :=
          modifiedHilbertForm_apply hL hT w v
    _ = (InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)
          (modifiedHilbertHHalf hT (volterraHHalf hT v)))
          (modifiedHilbertHHalf hT (dtSingleLayerHHalfCLE hL hT (volterraHHalf hT w))) := by
          rw [toDual_modifiedHilbertHHalf_volterraHHalf hT v,
            singleLayerEnergyCLE_eq_dtSingleLayerHHalfCLE_volterraHHalf hL hT w]
    _ = ⟪modifiedHilbertHHalf hT (volterraHHalf hT v),
          modifiedHilbertHHalf hT (dtSingleLayerHHalfCLE hL hT (volterraHHalf hT w))⟫_ℝ :=
          InnerProductSpace.toDual_apply_apply
    _ = ⟪volterraHHalf hT v, dtSingleLayerHHalfCLE hL hT (volterraHHalf hT w)⟫_ℝ :=
          (modifiedHilbertHHalf hT).inner_map_map _ _

/-- Decomposition of `a_{\mathcal{H}_T}(w, v)` into the diagonal inner product and off-diagonal
causal shift `J_{1/2}`:
`a_{\mathcal{H}_T}(w, v) = \frac{1}{2} (\langle z, u \rangle + \langle z, J_{1/2} u \rangle)`
for `u = \partial_t^{-1} w` and `z = \partial_t^{-1} v`. -/
theorem modifiedHilbertForm_eq_half_inner_add_offDiag {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w v : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    modifiedHilbertForm hL hT w v =
      (1 / 2 : ℝ) * (⟪volterraHHalf hT v, volterraHHalf hT w⟫_ℝ +
        ⟪volterraHHalf hT v, offDiagShiftHHalfOp hL hT (volterraHHalf hT w)⟫_ℝ) := by
  rw [modifiedHilbertForm_eq_inner_volterraHHalf hL hT w v, dtSingleLayerHHalfCLE_apply,
    dtSingleLayerHHalfOp_eq_half_one_add_offDiag hL hT, inner_smul_right, inner_add_right]

/-- Componentwise `L^2(\Sigma)` representation of `a_{\mathcal{H}_T}(w, v)` (Section 4,
lines 670–682):
`a_{\mathcal{H}_T}(w, v) = \frac{1}{2} [\langle \partial_t u_0, \mathcal{H}_T(z_0 + S_L z_L)
\rangle_{(0, T)} + \langle \partial_t u_L, \mathcal{H}_T(S_L z_0 + z_L) \rangle_{(0, T)}]`
where `(u_0, u_L) = \partial_t^{-1} v` and `(z_0, z_L) = \partial_t^{-1} w`. -/
theorem modifiedHilbertForm_l2_eq {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (w v : L2Sigma T) :
    modifiedHilbertForm hL hT (l2ToHHalfRightZeroSigmaDual hT w)
        (l2ToHHalfRightZeroSigmaDual hT v) =
      (1 / 2 : ℝ) *
        (timeDerivHHalfInterval hT
            (volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.fst v)))
            (modifiedHilbertHHalfInterval hT
              (volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.fst w)) +
                shiftDelayHHalfLeftCLM hL hT
                  (volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.snd w))))) +
          timeDerivHHalfInterval hT
            (volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.snd v)))
            (modifiedHilbertHHalfInterval hT
              (shiftDelayHHalfLeftCLM hL hT
                  (volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.fst w))) +
                volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.snd w))))) := by
  rw [modifiedHilbertForm_eq_inner_volterraHHalf hL hT, dtSingleLayerHHalfCLE_apply,
    WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_snd,
    dtSingleLayerHHalfOp_fst, dtSingleLayerHHalfOp_snd, inner_smul_right, inner_smul_right,
    volterraHHalf_l2_fst_eq hT v, volterraHHalf_l2_fst_eq hT w,
    volterraHHalf_l2_snd_eq hT v, volterraHHalf_l2_snd_eq hT w,
    timeDerivHHalfInterval_apply, timeDerivHHalfInterval_apply,
    (modifiedHilbertHHalfInterval hT).inner_map_map,
    (modifiedHilbertHHalfInterval hT).inner_map_map]
  ring

/-- Sharp continuity bound `|a_{\mathcal{H}_T}(w, v)| \le ‖v‖_{[H^{1/2}_{,0}(\Sigma)]'}
‖w‖_{[H^{1/2}_{,0}(\Sigma)]'}` for all `v, w \in [H^{1/2}_{,0}(\Sigma)]'` (Section 4,
lines 684–705). -/
theorem abs_modifiedHilbertForm_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w v : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    |modifiedHilbertForm hL hT w v| ≤ ‖v‖ * ‖w‖ := by
  rw [modifiedHilbertForm_eq_inner_volterraHHalf hL hT w v, dtSingleLayerHHalfCLE_apply,
    WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_snd,
    dtSingleLayerHHalfOp_fst, dtSingleLayerHHalfOp_snd,
    inner_smul_right, inner_smul_right, inner_add_right, inner_add_right]
  set u₀ := WithLp.fst (volterraHHalf hT v)
  set uL := WithLp.snd (volterraHHalf hT v)
  set z₀ := WithLp.fst (volterraHHalf hT w)
  set zL := WithLp.snd (volterraHHalf hT w)
  have hS_apply : ∀ x : HHalfLeftZero hT, ‖shiftDelayHHalfLeftCLM hL hT x‖ ≤ ‖x‖ := fun x ↦
    ((shiftDelayHHalfLeftCLM hL hT).le_opNorm x).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (norm_shiftDelayHHalfLeftCLM_le_one hL hT) (norm_nonneg x))
  have h1 : |⟪u₀, z₀⟫_ℝ| ≤ ‖u₀‖ * ‖z₀‖ := abs_real_inner_le_norm u₀ z₀
  have h2 : |⟪u₀, shiftDelayHHalfLeftCLM hL hT zL⟫_ℝ| ≤ ‖u₀‖ * ‖zL‖ :=
    (abs_real_inner_le_norm u₀ _).trans
      (mul_le_mul_of_nonneg_left (hS_apply zL) (norm_nonneg u₀))
  have h3 : |⟪uL, shiftDelayHHalfLeftCLM hL hT z₀⟫_ℝ| ≤ ‖uL‖ * ‖z₀‖ :=
    (abs_real_inner_le_norm uL _).trans
      (mul_le_mul_of_nonneg_left (hS_apply z₀) (norm_nonneg uL))
  have h4 : |⟪uL, zL⟫_ℝ| ≤ ‖uL‖ * ‖zL‖ := abs_real_inner_le_norm uL zL
  have htri : |(1 / 2 : ℝ) * (⟪u₀, z₀⟫_ℝ + ⟪u₀, shiftDelayHHalfLeftCLM hL hT zL⟫_ℝ) +
      (1 / 2 : ℝ) * (⟪uL, shiftDelayHHalfLeftCLM hL hT z₀⟫_ℝ + ⟪uL, zL⟫_ℝ)| ≤
      (1 / 2 : ℝ) * (‖u₀‖ + ‖uL‖) * (‖z₀‖ + ‖zL‖) := by
    have ha := abs_add_le ⟪u₀, z₀⟫_ℝ ⟪u₀, shiftDelayHHalfLeftCLM hL hT zL⟫_ℝ
    have hb := abs_add_le ⟪uL, shiftDelayHHalfLeftCLM hL hT z₀⟫_ℝ ⟪uL, zL⟫_ℝ
    have hc : |(1 / 2 : ℝ) * (⟪u₀, z₀⟫_ℝ + ⟪u₀, shiftDelayHHalfLeftCLM hL hT zL⟫_ℝ) +
        (1 / 2 : ℝ) * (⟪uL, shiftDelayHHalfLeftCLM hL hT z₀⟫_ℝ + ⟪uL, zL⟫_ℝ)| ≤
        (1 / 2 : ℝ) * |⟪u₀, z₀⟫_ℝ + ⟪u₀, shiftDelayHHalfLeftCLM hL hT zL⟫_ℝ| +
          (1 / 2 : ℝ) * |⟪uL, shiftDelayHHalfLeftCLM hL hT z₀⟫_ℝ + ⟪uL, zL⟫_ℝ| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith
  refine htri.trans ?_
  have hsq : ((1 / 2 : ℝ) * (‖u₀‖ + ‖uL‖) * (‖z₀‖ + ‖zL‖)) ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    have hv_norm : ‖v‖ ^ 2 = ‖u₀‖ ^ 2 + ‖uL‖ ^ 2 := by
      rw [← (volterraHHalf hT).norm_map v, WithLp.prod_norm_sq_eq_of_L2]
    have hw_norm : ‖w‖ ^ 2 = ‖z₀‖ ^ 2 + ‖zL‖ ^ 2 := by
      rw [← (volterraHHalf hT).norm_map w, WithLp.prod_norm_sq_eq_of_L2]
    rw [mul_pow ‖v‖ ‖w‖, hv_norm, hw_norm]
    have hu2 : (‖u₀‖ + ‖uL‖) ^ 2 ≤ 2 * (‖u₀‖ ^ 2 + ‖uL‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u₀‖ - ‖uL‖)]
    have hz2 : (‖z₀‖ + ‖zL‖) ^ 2 ≤ 2 * (‖z₀‖ ^ 2 + ‖zL‖ ^ 2) := by
      nlinarith [sq_nonneg (‖z₀‖ - ‖zL‖)]
    have hm := mul_le_mul hu2 hz2 (sq_nonneg _) (by positivity)
    linarith
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs

end ModifiedHilbertFormSection

/-! ### 3. Section 4: Fourier Coupling Matrix and Ellipticity (``) -/

section CouplingGramMatrix

/-- Fourier coupling coefficients `b_{k\ell}` (Section 4, lines 724–736), vanishing for
`T \le L` and for odd `k - \ell`. -/
def bCoeff (L T : ℝ) (k l : ℕ) : ℝ :=
  if L < T then
    if k = l then
      2 * (1 - L / T) * Real.cos ((Real.pi / 2 + (k : ℝ) * Real.pi) * (L / T))
    else if Even (k + l) then
      (4 / Real.pi) *
        (Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (l : ℝ) + 1) /
          (((k : ℝ) + (l : ℝ) + 1) * ((k : ℝ) - (l : ℝ)))) *
        Real.cos (((k : ℝ) + (l : ℝ) + 1) * (Real.pi / 2) * (L / T)) *
        Real.sin (((l : ℝ) - (k : ℝ)) * (Real.pi / 2) * (L / T))
    else 0
  else 0

/-- For `T \le L`, all Fourier coupling coefficients `b_{k\ell}` vanish. -/
theorem bCoeff_of_le {L T : ℝ} (hTL : T ≤ L) (k l : ℕ) : bCoeff L T k l = 0 := by
  simp [bCoeff, not_lt.mpr hTL]

/-- Diagonal Fourier coupling coefficient `b_{kk}` for `L < T` (line 724). -/
theorem bCoeff_diag {L T : ℝ} (hLT : L < T) (k : ℕ) :
    bCoeff L T k k =
      2 * (1 - L / T) * Real.cos ((Real.pi / 2 + (k : ℝ) * Real.pi) * (L / T)) := by
  simp [bCoeff, hLT]

/-- Off-diagonal Fourier coupling coefficient `b_{k\ell}` for `L < T` and `k - \ell = 2j \neq 0`
(line 730). -/
theorem bCoeff_offDiag_even {L T : ℝ} (hLT : L < T) {k l : ℕ} (hne : k ≠ l)
    (heven : Even (k + l)) :
    bCoeff L T k l =
      (4 / Real.pi) *
        (Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (l : ℝ) + 1) /
          (((k : ℝ) + (l : ℝ) + 1) * ((k : ℝ) - (l : ℝ)))) *
        Real.cos (((k : ℝ) + (l : ℝ) + 1) * (Real.pi / 2) * (L / T)) *
        Real.sin (((l : ℝ) - (k : ℝ)) * (Real.pi / 2) * (L / T)) := by
  simp [bCoeff, hLT, hne, heven]

/-- Off-diagonal Fourier coupling coefficient `b_{k\ell}` vanishes when `k - \ell` is odd. -/
theorem bCoeff_offDiag_odd {L T : ℝ} (hLT : L < T) {k l : ℕ} (hodd : ¬ Even (k + l)) :
    bCoeff L T k l = 0 := by
  have hne : k ≠ l := by rintro rfl; exact hodd (Even.add_self k)
  simp [bCoeff, hLT, hne, hodd]

/-- Symmetry `b_{k\ell} = b_{\ell k}` of the Fourier coupling coefficients. -/
theorem bCoeff_symm (L T : ℝ) (k l : ℕ) : bCoeff L T k l = bCoeff L T l k := by
  by_cases hLT : L < T
  · by_cases hkl : k = l
    · subst hkl; rfl
    · have hlk : l ≠ k := Ne.symm hkl
      by_cases hev : Even (k + l)
      · have hev' : Even (l + k) := by rwa [add_comm]
        rw [bCoeff_offDiag_even hLT hkl hev, bCoeff_offDiag_even hLT hlk hev']
        have hsin : Real.sin (((k : ℝ) - (l : ℝ)) * (Real.pi / 2) * (L / T)) =
            -Real.sin (((l : ℝ) - (k : ℝ)) * (Real.pi / 2) * (L / T)) := by
          rw [← Real.sin_neg]; congr 1; ring
        have hden : (((l : ℝ) + (k : ℝ) + 1) * ((l : ℝ) - (k : ℝ))) =
            -(((k : ℝ) + (l : ℝ) + 1) * ((k : ℝ) - (l : ℝ))) := by ring
        rw [hsin, hden, div_neg, add_comm (l : ℝ) (k : ℝ),
          mul_comm (Real.sqrt (2 * (l : ℝ) + 1))]
        ring
      · have hev' : ¬ Even (l + k) := by rwa [add_comm]
        rw [bCoeff_offDiag_odd hLT hev, bCoeff_offDiag_odd hLT hev']
  · rw [bCoeff_of_le (not_lt.mp hLT), bCoeff_of_le (not_lt.mp hLT)]

private lemma halfIntSinFun_eq_local (T : ℝ) (k : ℕ) (t : ℝ) :
    halfIntSinFun T k t = Real.sqrt (2 / T) * Real.sin (halfIntFreq T k * t) := by
  let ω := halfIntFreq T k
  let c := Real.sqrt (2 / T)
  let s : ℝ → ℝ := fun x ↦ halfIntSinFun T k x - c * Real.sin (ω * x)
  let g : ℝ → ℝ := fun x ↦ halfIntCosFun T k x - c * Real.cos (ω * x)
  have hs_deriv : ∀ x : ℝ, HasDerivAt s (ω * g x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by simpa using (hasDerivAt_id x).const_mul ω
    have h2 := ((Real.hasDerivAt_sin (ω * x)).comp x h1).const_mul c
    have hs_eq : s = halfIntSinFun T k - fun y ↦ c * (Real.sin ∘ (ω * ·)) y := rfl
    rw [hs_eq]
    exact ((hasDerivAt_halfIntSinFun T k x).sub h2).congr_deriv (by dsimp only [g, ω, c]; ring)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (-(ω * s x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by simpa using (hasDerivAt_id x).const_mul ω
    have h2 := ((Real.hasDerivAt_cos (ω * x)).comp x h1).const_mul c
    have hg_eq : g = halfIntCosFun T k - fun y ↦ c * (Real.cos ∘ (ω * ·)) y := rfl
    rw [hg_eq]
    exact ((hasDerivAt_halfIntCosFun T k x).sub h2).congr_deriv (by dsimp only [s, ω, c]; ring)
  have hLyap : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ s y ^ 2 + g y ^ 2) 0 x := by
    intro x
    have hL_eq : (fun y : ℝ ↦ s y ^ 2 + g y ^ 2) = s ^ 2 + g ^ 2 := rfl
    rw [hL_eq]
    exact (((hs_deriv x).pow 2).add ((hg_deriv x).pow 2)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hLyap x).differentiableAt)
    (fun x ↦ (hLyap x).deriv) t 0
  have hs0 : s 0 = 0 := by simp [s, c]
  have hg0 : g 0 = 0 := by simp [g, c]
  have hsum0 : s t ^ 2 + g t ^ 2 = 0 := by rw [hconst, hs0, hg0]; norm_num
  have hst0 : s t = 0 := by nlinarith [sq_nonneg (s t), sq_nonneg (g t)]
  exact sub_eq_zero.mp hst0

private lemma ae_shift_of_ae_restrict_local {L T : ℝ} (hL : 0 < L) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo 0 T), P t) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), L < t → P (t - L) := by
  have hP' : ∀ᵐ s ∂volume, s ∈ Ioo 0 T → P s :=
    (ae_restrict_iff' measurableSet_Ioo).mp hP
  have hshift := (measurePreserving_sub_right volume L).quasiMeasurePreserving.ae hP'
  filter_upwards [ae_restrict_of_ae hshift, ae_restrict_mem measurableSet_Ioo] with t ht htIoo hLt
  exact ht ⟨sub_pos.mpr hLt, by linarith [htIoo.2]⟩

private lemma inner_halfIntSinLp_shiftDelayCLM {L T : ℝ} (hL : 0 < L) (hLT : L < T)
    (k l : ℕ) :
    ⟪halfIntSinLp (hL.trans hLT) k, shiftDelayCLM hL (hL.trans hLT)
        (halfIntSinLp (hL.trans hLT) l)⟫_ℝ =
      (2 / T) * ∫ t in L..T,
        Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T l * (t - L)) := by
  have hT : 0 < T := hL.trans hLT
  rw [inner_eq_intervalIntegral_L2 hT, intervalIntegral.integral_of_le hT.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hae : (fun t ↦ (halfIntSinLp hT k : ℝ → ℝ) t *
      (shiftDelayCLM hL hT (halfIntSinLp hT l) : ℝ → ℝ) t) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ if L < t then halfIntSinFun T k t * halfIntSinFun T l (t - L) else 0 := by
    filter_upwards [coeFn_halfIntSinLp hT k, coeFn_shiftDelayCLM hL hT (halfIntSinLp hT l),
      ae_shift_of_ae_restrict_local hL (coeFn_halfIntSinLp hT l)] with t htk hts htl
    rw [htk, hts]
    by_cases hLt : L < t <;> simp [hLt, htl]
  rw [integral_congr_ae hae, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hT.le]
  let g : ℝ → ℝ := fun t ↦ if L < t then halfIntSinFun T k t * halfIntSinFun T l (t - L) else 0
  have hg_cont : Continuous (fun t ↦ halfIntSinFun T k t * halfIntSinFun T l (t - L)) :=
    (continuous_halfIntSinFun T k).mul
      ((continuous_halfIntSinFun T l).comp (continuous_id.sub continuous_const))
  have hi1 : IntervalIntegrable g volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    exact (integrableOn_congr_fun (fun t ht ↦ by simp [g, not_lt.mpr ht.2.le])
      measurableSet_Ioo).mpr (integrableOn_zero (s := Ioo 0 L))
  have hi2 : IntervalIntegrable g volume L T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hLT.le]
    exact (integrableOn_congr_fun (fun t ht ↦ by simp [g, ht.1]) measurableSet_Ioo).mpr
      (hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  change ∫ t in (0 : ℝ)..T, g t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have h0L : ∫ t in (0 : ℝ)..L, g t = 0 := by
    rw [intervalIntegral.integral_of_le hL.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [g, not_lt.mpr ht.2.le]
  have hLT_eq : ∫ t in L..T, g t =
      ∫ t in L..T, (2 / T) *
        (Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T l * (t - L))) := by
    rw [intervalIntegral.integral_of_le hLT.le, intervalIntegral.integral_of_le hLT.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [g, ht.1, ↓reduceIte, halfIntSinFun_eq_local]
    calc Real.sqrt (2 / T) * Real.sin (halfIntFreq T k * t) *
          (Real.sqrt (2 / T) * Real.sin (halfIntFreq T l * (t - L)))
        = (Real.sqrt (2 / T) * Real.sqrt (2 / T)) *
          (Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T l * (t - L))) := by ring
      _ = (2 / T) * (Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T l * (t - L))) := by
          rw [Real.mul_self_sqrt (by positivity)]
  rw [h0L, zero_add, hLT_eq, intervalIntegral.integral_const_mul]

private lemma integral_cos_linear_shift {a b c d : ℝ} (hc : c ≠ 0) :
    ∫ t in a..b, Real.cos (c * t + d) =
      (Real.sin (c * b + d) - Real.sin (c * a + d)) / c := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Real.sin (c * x + d) / c) (Real.cos (c * t + d)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ c * x + d) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).add_const d
    have h2 := ((Real.hasDerivAt_sin (c * t + d)).comp t h1).div_const c
    rwa [mul_div_cancel_right₀ _ hc] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
      continuous_const)).intervalIntegrable _ _), sub_div]

private lemma sin_halfIntFreq_mul_T_sub {T : ℝ} (hT : T ≠ 0) (k : ℕ) (θ : ℝ) :
    Real.sin (halfIntFreq T k * T - θ) = (-1 : ℝ) ^ k * Real.cos θ := by
  rw [halfIntFreq_mul_self_cancel hT k,
    show ((k : ℝ) + 1 / 2) * Real.pi - θ = (Real.pi / 2 - θ) + (k : ℕ) * Real.pi by ring,
    Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub]

private lemma sin_two_mul_halfIntFreq_mul_T_sub {T : ℝ} (hT : T ≠ 0) (k : ℕ) (θ : ℝ) :
    Real.sin (2 * halfIntFreq T k * T - θ) = Real.sin θ := by
  have h2 : 2 * halfIntFreq T k * T = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by
    rw [mul_assoc, halfIntFreq_mul_self_cancel hT k]; push_cast; ring
  rw [h2, sub_eq_add_neg, add_comm, Real.sin_add_nat_mul_pi, Real.sin_neg]
  simp [pow_add, pow_mul]

private lemma sin_sum_halfIntFreq_mul_T_sub {T : ℝ} (hT : T ≠ 0) (k l : ℕ) (θ : ℝ) :
    Real.sin ((halfIntFreq T k + halfIntFreq T l) * T - θ) = (-1 : ℝ) ^ (k + l) * Real.sin θ := by
  have hkl : (halfIntFreq T k + halfIntFreq T l) * T = ((k + l + 1 : ℕ) : ℝ) * Real.pi := by
    rw [add_mul, halfIntFreq_mul_self_cancel hT k, halfIntFreq_mul_self_cancel hT l]
    push_cast; ring
  rw [hkl, sub_eq_add_neg, add_comm, Real.sin_add_nat_mul_pi, Real.sin_neg]
  simp [pow_add]

private lemma integral_sin_halfIntFreq_mul_shift_diag {L T : ℝ} (hL : 0 < L) (hLT : L < T)
    (k : ℕ) :
    ∫ t in L..T, Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T k * (t - L)) =
      ((T - L) * Real.cos (halfIntFreq T k * L)) / 2 := by
  have hT : 0 < T := hL.trans hLT
  have htrig : ∀ t : ℝ,
      Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T k * (t - L)) =
        (Real.cos (halfIntFreq T k * L) -
          Real.cos (2 * halfIntFreq T k * t + (-(halfIntFreq T k * L)))) / 2 := fun t ↦ by
    have ha : halfIntFreq T k * t - halfIntFreq T k * (t - L) = halfIntFreq T k * L := by ring
    have hb : halfIntFreq T k * t + halfIntFreq T k * (t - L) =
        2 * halfIntFreq T k * t + (-(halfIntFreq T k * L)) := by ring
    calc Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T k * (t - L))
        = (Real.cos (halfIntFreq T k * t - halfIntFreq T k * (t - L)) -
            Real.cos (halfIntFreq T k * t + halfIntFreq T k * (t - L))) / 2 := by
          rw [Real.cos_sub, Real.cos_add]; ring
      _ = _ := by rw [ha, hb]
  simp_rw [htrig, intervalIntegral.integral_div]
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ Real.cos (halfIntFreq T k * L)) volume L T :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos (2 * halfIntFreq T k * t + (-(halfIntFreq T k * L)))) volume L T :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
      continuous_const)).intervalIntegrable _ _
  have h2ω : 2 * halfIntFreq T k ≠ 0 := mul_ne_zero two_ne_zero (halfIntFreq_ne_zero hT k)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
    smul_eq_mul, integral_cos_linear_shift h2ω]
  have ha : 2 * halfIntFreq T k * T + -(halfIntFreq T k * L) =
      2 * halfIntFreq T k * T - halfIntFreq T k * L := by ring
  have hb : 2 * halfIntFreq T k * L + -(halfIntFreq T k * L) = halfIntFreq T k * L := by ring
  rw [ha, hb, sin_two_mul_halfIntFreq_mul_T_sub hT.ne' k, sub_self, zero_div, sub_zero]

private lemma integral_sin_halfIntFreq_mul_shift_offDiag {L T : ℝ} (hL : 0 < L) (hLT : L < T)
    {k l : ℕ} (hne : k ≠ l) :
    ∫ t in L..T, Real.sin (halfIntFreq T k * t) * Real.sin (halfIntFreq T l * (t - L)) =
      (halfIntFreq T l / (halfIntFreq T k ^ 2 - halfIntFreq T l ^ 2)) *
        ((-1 : ℝ) ^ (k + l) * Real.sin (halfIntFreq T l * L) -
          Real.sin (halfIntFreq T k * L)) := by
  have hT : 0 < T := hL.trans hLT
  set ωk := halfIntFreq T k
  set ωl := halfIntFreq T l
  have hc1 : ωk - ωl ≠ 0 := sub_ne_zero.mpr ((strictMono_halfIntFreq hT).injective.ne hne)
  have hc2 : ωk + ωl ≠ 0 := by
    have hk := halfIntFreq_pos hT k; have hl := halfIntFreq_pos hT l; linarith
  have htrig : ∀ t : ℝ,
      Real.sin (ωk * t) * Real.sin (ωl * (t - L)) =
        (Real.cos ((ωk - ωl) * t + ωl * L) - Real.cos ((ωk + ωl) * t + (-(ωl * L)))) / 2 :=
    fun t ↦ by
      have h1 : (ωk - ωl) * t + ωl * L = ωk * t - ωl * (t - L) := by ring
      have h2 : (ωk + ωl) * t + (-(ωl * L)) = ωk * t + ωl * (t - L) := by ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  simp_rw [htrig, intervalIntegral.integral_div]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((ωk - ωl) * t + ωl * L)) volume L T :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
      continuous_const)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((ωk + ωl) * t + (-(ωl * L)))) volume L T :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
      continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2,
    integral_cos_linear_shift hc1, integral_cos_linear_shift hc2]
  have hsin1T : Real.sin ((ωk - ωl) * T + ωl * L) =
      (-1 : ℝ) ^ (k + l) * Real.sin (ωl * L) := by
    have harg : (ωk - ωl) * T + ωl * L = ωk * T - (ωl * T - ωl * L) := by ring
    rw [harg, sin_halfIntFreq_mul_T_sub hT.ne' k]
    have harg2 : ωl * T - ωl * L = (Real.pi / 2 - ωl * L) + (l : ℕ) * Real.pi := by
      rw [halfIntFreq_mul_self_cancel hT.ne' l]; ring
    rw [harg2, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two_sub, pow_add]; ring
  have hsin1L : Real.sin ((ωk - ωl) * L + ωl * L) = Real.sin (ωk * L) := by congr 1; ring
  have hsin2T : Real.sin ((ωk + ωl) * T + (-(ωl * L))) =
      (-1 : ℝ) ^ (k + l) * Real.sin (ωl * L) := by
    have harg : (ωk + ωl) * T + (-(ωl * L)) = (ωk + ωl) * T - ωl * L := by ring
    rw [harg, sin_sum_halfIntFreq_mul_T_sub hT.ne' k l]
  have hsin2L : Real.sin ((ωk + ωl) * L + (-(ωl * L))) = Real.sin (ωk * L) := by congr 1; ring
  rw [hsin1T, hsin1L, hsin2T, hsin2L]
  have hden : ωk ^ 2 - ωl ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero hc2 hc1
  field_simp [hc1, hc2, hden]; ring

/-- Exact Fourier integral representation of `b_{k\ell}` for `0 < L < T` (Section 4,
lines 724–736 and 764–811): `b_{k\ell}` equals the `(k, \ell)` matrix element of the symmetrized
half-order causal shift in the normalized half-integer sine basis. -/
theorem bCoeff_eq_inner_shiftDelayCLM {L T : ℝ} (hL : 0 < L) (hLT : L < T) (k l : ℕ) :
    bCoeff L T k l =
      ⟪halfIntSinLp (hL.trans hLT) k,
        shiftDelayCLM hL (hL.trans hLT) (halfIntSinLp (hL.trans hLT) l)⟫_ℝ *
        Real.sqrt (halfIntFreq T k / halfIntFreq T l) +
      ⟪halfIntSinLp (hL.trans hLT) l,
        shiftDelayCLM hL (hL.trans hLT) (halfIntSinLp (hL.trans hLT) k)⟫_ℝ *
        Real.sqrt (halfIntFreq T l / halfIntFreq T k) := by
  have hT : 0 < T := hL.trans hLT
  by_cases hkl : k = l
  · subst hkl
    rw [bCoeff_diag hLT, inner_halfIntSinLp_shiftDelayCLM hL hLT,
      integral_sin_halfIntFreq_mul_shift_diag hL hLT,
      div_self (halfIntFreq_ne_zero hT k), Real.sqrt_one, mul_one]
    have harg : halfIntFreq T k * L = (Real.pi / 2 + (k : ℝ) * Real.pi) * (L / T) := by
      rw [halfIntFreq_def]; field_simp [hT.ne']; ring
    rw [harg]; field_simp [hT.ne']; ring
  · have hlk : l ≠ k := Ne.symm hkl
    rw [inner_halfIntSinLp_shiftDelayCLM hL hLT k l,
      inner_halfIntSinLp_shiftDelayCLM hL hLT l k,
      integral_sin_halfIntFreq_mul_shift_offDiag hL hLT hkl,
      integral_sin_halfIntFreq_mul_shift_offDiag hL hLT hlk]
    set ωk := halfIntFreq T k
    set ωl := halfIntFreq T l
    have hωk : 0 < ωk := halfIntFreq_pos hT k
    have hωl : 0 < ωl := halfIntFreq_pos hT l
    have hsq1 : ωl * Real.sqrt (ωk / ωl) = Real.sqrt (ωk * ωl) := by
      calc ωl * Real.sqrt (ωk / ωl)
          = Real.sqrt (ωl ^ 2) * Real.sqrt (ωk / ωl) := by rw [Real.sqrt_sq hωl.le]
        _ = Real.sqrt (ωl ^ 2 * (ωk / ωl)) := (Real.sqrt_mul (sq_nonneg ωl) _).symm
        _ = Real.sqrt (ωk * ωl) := by
          congr 1; field_simp [hωl.ne']
    have hsq2 : ωk * Real.sqrt (ωl / ωk) = Real.sqrt (ωk * ωl) := by
      calc ωk * Real.sqrt (ωl / ωk)
          = Real.sqrt (ωk ^ 2) * Real.sqrt (ωl / ωk) := by rw [Real.sqrt_sq hωk.le]
        _ = Real.sqrt (ωk ^ 2 * (ωl / ωk)) := (Real.sqrt_mul (sq_nonneg ωk) _).symm
        _ = Real.sqrt (ωk * ωl) := by
          congr 1; field_simp [hωk.ne']
    have hneg : ωl ^ 2 - ωk ^ 2 = -(ωk ^ 2 - ωl ^ 2) := by ring
    have hterm1 : (2 / T) * (ωl / (ωk ^ 2 - ωl ^ 2) *
        ((-1 : ℝ) ^ (k + l) * Real.sin (ωl * L) - Real.sin (ωk * L))) * Real.sqrt (ωk / ωl) =
        (2 / (T * (ωk ^ 2 - ωl ^ 2))) * (ωl * Real.sqrt (ωk / ωl)) *
          ((-1 : ℝ) ^ (k + l) * Real.sin (ωl * L) - Real.sin (ωk * L)) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hterm2 : (2 / T) * (ωk / (ωl ^ 2 - ωk ^ 2) *
        ((-1 : ℝ) ^ (l + k) * Real.sin (ωk * L) - Real.sin (ωl * L))) * Real.sqrt (ωl / ωk) =
        -(2 / (T * (ωk ^ 2 - ωl ^ 2))) * (ωk * Real.sqrt (ωl / ωk)) *
          ((-1 : ℝ) ^ (l + k) * Real.sin (ωk * L) - Real.sin (ωl * L)) := by
      rw [hneg]; simp only [div_eq_mul_inv, inv_neg, mul_inv]; ring
    rw [hterm1, hterm2, hsq1, hsq2, add_comm l k]
    by_cases hev : Even (k + l)
    · rw [bCoeff_offDiag_even hLT hkl hev, hev.neg_one_pow]
      have hsin_sub : Real.sin (ωl * L) - Real.sin (ωk * L) =
          2 * Real.cos (((k : ℝ) + (l : ℝ) + 1) * (Real.pi / 2) * (L / T)) *
            Real.sin (((l : ℝ) - (k : ℝ)) * (Real.pi / 2) * (L / T)) := by
        rw [Real.sin_sub_sin]
        have ha : (ωl * L - ωk * L) / 2 = ((l : ℝ) - (k : ℝ)) * (Real.pi / 2) * (L / T) := by
          dsimp only [ωk, ωl]; rw [halfIntFreq_def, halfIntFreq_def]; field_simp [hT.ne']; ring
        have hb : (ωl * L + ωk * L) / 2 =
            ((k : ℝ) + (l : ℝ) + 1) * (Real.pi / 2) * (L / T) := by
          dsimp only [ωk, ωl]; rw [halfIntFreq_def, halfIntFreq_def]; field_simp [hT.ne']; ring
        rw [ha, hb]; ring
      have hpref : 4 * Real.sqrt (ωk * ωl) / (T * (ωk ^ 2 - ωl ^ 2)) =
          (2 / Real.pi) * (Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (l : ℝ) + 1) /
            (((k : ℝ) + (l : ℝ) + 1) * ((k : ℝ) - (l : ℝ)))) := by
        have hsqrt_prod : Real.sqrt (ωk * ωl) =
            (Real.pi / (2 * T)) *
              (Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (l : ℝ) + 1)) := by
          dsimp only [ωk, ωl]
          rw [halfIntFreq_def, halfIntFreq_def,
            show ((2 * (k : ℝ) + 1) * Real.pi / (2 * T)) *
              ((2 * (l : ℝ) + 1) * Real.pi / (2 * T)) =
              (Real.pi / (2 * T)) ^ 2 * ((2 * (k : ℝ) + 1) * (2 * (l : ℝ) + 1)) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
            Real.sqrt_mul (by positivity)]
        have hdiff_sq : ωk ^ 2 - ωl ^ 2 =
            (Real.pi / T) ^ 2 * (((k : ℝ) + (l : ℝ) + 1) * ((k : ℝ) - (l : ℝ))) := by
          dsimp only [ωk, ωl]; rw [halfIntFreq_def, halfIntFreq_def]; field_simp [hT.ne']; ring
        rw [hsqrt_prod, hdiff_sq]
        have hkl_ne : ((k : ℝ) + (l : ℝ) + 1) * ((k : ℝ) - (l : ℝ)) ≠ 0 :=
          mul_ne_zero (by positivity) (sub_ne_zero.mpr (by exact_mod_cast hkl))
        field_simp [hT.ne', Real.pi_ne_zero, hkl_ne]; ring
      symm
      calc (2 / (T * (ωk ^ 2 - ωl ^ 2))) * Real.sqrt (ωk * ωl) *
            (1 * Real.sin (ωl * L) - Real.sin (ωk * L)) +
          -(2 / (T * (ωk ^ 2 - ωl ^ 2))) * Real.sqrt (ωk * ωl) *
            (1 * Real.sin (ωk * L) - Real.sin (ωl * L))
          = (4 * Real.sqrt (ωk * ωl) / (T * (ωk ^ 2 - ωl ^ 2))) *
              (Real.sin (ωl * L) - Real.sin (ωk * L)) := by ring
        _ = _ := by rw [hsin_sub, hpref]; ring
    · rw [bCoeff_offDiag_odd hLT hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
      ring

private def leftSinMode {T : ℝ} (hT : 0 < T) (k : ℕ) : HHalfLeftZero hT :=
  (HHalfLeftZero.halfOrderIso (hT := hT)).symm (halfIntSinLp hT k)

private lemma orthonormal_leftSinMode {T : ℝ} (hT : 0 < T) :
    Orthonormal ℝ (leftSinMode hT) := by
  rw [orthonormal_iff_ite]
  intro k l
  simp only [leftSinMode, HHalfLeftZero.inner_eq, HHalfLeftZero.halfOrderIso_symm_halfVal]
  exact inner_halfIntSinLp hT k l

private def symShiftLeft {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    HHalfLeftZero hT →L[ℝ] HHalfLeftZero hT :=
  shiftDelayHHalfLeftCLM hL hT + (shiftDelayHHalfLeftCLM hL hT).adjoint

private lemma inner_leftSinMode_shiftDelayHHalf {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (k l : ℕ) :
    ⟪leftSinMode hT k, shiftDelayHHalfLeftCLM hL hT (leftSinMode hT l)⟫_ℝ =
      ⟪halfIntSinLp hT k, shiftDelayCLM hL hT (halfIntSinLp hT l)⟫_ℝ *
        Real.sqrt (halfIntFreq T k / halfIntFreq T l) := by
  have h1 : ⟪leftSinMode hT k, shiftDelayHHalfLeftCLM hL hT (leftSinMode hT l)⟫_ℝ =
      (halfIntSinBasis hT).repr (shiftDelayHHalfLeftCLM hL hT (leftSinMode hT l)).halfVal k := by
    simp only [leftSinMode, HHalfLeftZero.inner_eq, HHalfLeftZero.halfOrderIso_symm_halfVal]
    rw [← halfIntSinBasis_apply hT k, HilbertBasis.repr_apply_apply]
  have h2 : (halfIntSinBasis hT).repr (shiftDelayHHalfLeftCLM hL hT (leftSinMode hT l)).val k =
      (Real.sqrt (halfIntFreq T k))⁻¹ *
        (halfIntSinBasis hT).repr (shiftDelayHHalfLeftCLM hL hT (leftSinMode hT l)).halfVal k := by
    rw [(shiftDelayHHalfLeftCLM hL hT (leftSinMode hT l)).val_eq,
      halfIntSinBasis_repr_halfInvSinCLM]
  have h3 : (halfIntSinBasis hT).repr (shiftDelayHHalfLeftCLM hL hT (leftSinMode hT l)).val k =
      (Real.sqrt (halfIntFreq T l))⁻¹ *
        ⟪halfIntSinLp hT k, shiftDelayCLM hL hT (halfIntSinLp hT l)⟫_ℝ := by
    rw [shiftDelayHHalfLeftCLM_val]
    have hval : (leftSinMode hT l).val = (Real.sqrt (halfIntFreq T l))⁻¹ • halfIntSinLp hT l := by
      dsimp only [leftSinMode]
      rw [HHalfLeftZero.halfOrderIso_symm_val]
      apply (halfIntSinBasis hT).repr.injective
      ext j
      rw [halfIntSinBasis_repr_halfInvSinCLM, map_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ← halfIntSinBasis_apply hT l, HilbertBasis.repr_self]
      by_cases hjl : j = l <;> simp [hjl]
    rw [hval, map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      ← halfIntSinBasis_apply hT k, HilbertBasis.repr_apply_apply]
  rw [h1]
  have h4 : (halfIntSinBasis hT).repr (shiftDelayHHalfLeftCLM hL hT (leftSinMode hT l)).halfVal k =
      Real.sqrt (halfIntFreq T k) *
        (halfIntSinBasis hT).repr (shiftDelayHHalfLeftCLM hL hT (leftSinMode hT l)).val k := by
    rw [h2, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (halfIntFreq_pos hT k)).ne', one_mul]
  rw [h4, h3, Real.sqrt_div (halfIntFreq_pos hT k).le]
  ring

private lemma bCoeff_eq_inner_symShiftLeft {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (k l : ℕ) :
    bCoeff L T k l = ⟪leftSinMode hT k, symShiftLeft hL hT (leftSinMode hT l)⟫_ℝ := by
  have hsym : ⟪leftSinMode hT k, symShiftLeft hL hT (leftSinMode hT l)⟫_ℝ =
      ⟪leftSinMode hT k, shiftDelayHHalfLeftCLM hL hT (leftSinMode hT l)⟫_ℝ +
        ⟪leftSinMode hT l, shiftDelayHHalfLeftCLM hL hT (leftSinMode hT k)⟫_ℝ := by
    dsimp only [symShiftLeft]
    rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (shiftDelayHHalfLeftCLM hL hT (leftSinMode hT k))]
  rw [hsym, inner_leftSinMode_shiftDelayHHalf, inner_leftSinMode_shiftDelayHHalf]
  rcases lt_or_ge L T with hLT | hTL
  · exact bCoeff_eq_inner_shiftDelayCLM hL hLT k l
  · rw [bCoeff_of_le hTL, shiftDelayCLM_eq_zero_of_le hL hT hTL, zero_apply, zero_apply,
      inner_zero_right, inner_zero_right, zero_mul, zero_mul, add_zero]

/-- Symmetric Gram matrix `C_m \in \mathbb{R}^{(m+1) \times (m+1)}` with entries
`c_{\ell i} = \sum_{k=0}^\infty b_{k\ell} b_{ki}` (Section 4, Eq. 4.3, lines 716–721). -/
def couplingGramMatrix (L T : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun l i ↦ ∑' k : ℕ, bCoeff L T k l.1 * bCoeff L T k i.1

/-- Definitional expansion of `couplingGramMatrix`. -/
theorem couplingGramMatrix_def (L T : ℝ) (m : ℕ) :
    couplingGramMatrix L T m =
      fun l i ↦ ∑' k : ℕ, bCoeff L T k l.1 * bCoeff L T k i.1 := by
  rfl

/-- Entrywise formula for `couplingGramMatrix`. -/
@[simp]
theorem couplingGramMatrix_apply (L T : ℝ) (m : ℕ) (l i : Fin (m + 1)) :
    couplingGramMatrix L T m l i = ∑' k : ℕ, bCoeff L T k l.1 * bCoeff L T k i.1 := by
  rfl

/-- Symmetry (`IsHermitian`) of the coupling Gram matrix `C_m`. -/
theorem couplingGramMatrix_isHermitian (L T : ℝ) (m : ℕ) :
    (couplingGramMatrix L T m).IsHermitian := by
  ext l i
  simp only [Matrix.conjTranspose_apply, star_trivial, couplingGramMatrix_apply]
  exact tsum_congr fun k ↦ mul_comm _ _

/-- Maximal eigenvalue `\lambda_{\max}(C_m)` of the real symmetric matrix `C_m`. -/
def maxEigenvalueCoupling (L T : ℝ) (m : ℕ) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (couplingGramMatrix_isHermitian L T m).eigenvalues

/-- When `T \le L`, the coupling Gram matrix `C_m` vanishes and `\lambda_{\max}(C_m) = 0`
(Section 4, lines 717–718). -/
theorem maxEigenvalueCoupling_eq_zero_of_le {L T : ℝ} (hTL : T ≤ L) (m : ℕ) :
    maxEigenvalueCoupling L T m = 0 := by
  have heig0 : ∀ i : Fin (m + 1), (couplingGramMatrix_isHermitian L T m).eigenvalues i = 0 := by
    intro i
    have hA0 : couplingGramMatrix L T m = 0 := by
      ext l j; simp [couplingGramMatrix_apply, bCoeff_of_le hTL]
    have hmul0 : (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).mulVec
        ((couplingGramMatrix_isHermitian L T m).eigenvectorBasis i).ofLp =
        ((couplingGramMatrix_isHermitian L T m).eigenvalues i) •
          ((couplingGramMatrix_isHermitian L T m).eigenvectorBasis i).ofLp := by
      conv_lhs => rw [← hA0]
      exact (couplingGramMatrix_isHermitian L T m).mulVec_eigenvectorBasis i
    rw [Matrix.zero_mulVec] at hmul0
    have hv_ne : ((couplingGramMatrix_isHermitian L T m).eigenvectorBasis i).ofLp ≠ 0 :=
      fun h0 ↦ (couplingGramMatrix_isHermitian L T m).eigenvectorBasis.orthonormal.ne_zero i
        ((WithLp.ofLp_injective (p := 2)) h0)
    by_contra hne
    exact hv_ne (smul_eq_zero.mp hmul0.symm |>.resolve_left hne)
  dsimp only [maxEigenvalueCoupling]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (heig0 i).le) ?_
  have hle := Finset.le_sup' (couplingGramMatrix_isHermitian L T m).eigenvalues
    (Finset.mem_univ (0 : Fin (m + 1)))
  rwa [heig0 0] at hle

private lemma couplingGramMatrix_apply_eq_inner {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (m : ℕ)
    (l i : Fin (m + 1)) :
    couplingGramMatrix L T m l i =
      ⟪symShiftLeft hL hT (leftSinMode hT l.1), symShiftLeft hL hT (leftSinMode hT i.1)⟫_ℝ := by
  rw [couplingGramMatrix_apply]
  have hparseval := (halfIntSinBasis hT).hasSum_inner_mul_inner
    (symShiftLeft hL hT (leftSinMode hT l.1)).halfVal
    (symShiftLeft hL hT (leftSinMode hT i.1)).halfVal
  have hinner_eq : ⟪(symShiftLeft hL hT (leftSinMode hT l.1)).halfVal,
      (symShiftLeft hL hT (leftSinMode hT i.1)).halfVal⟫_ℝ =
      ⟪symShiftLeft hL hT (leftSinMode hT l.1), symShiftLeft hL hT (leftSinMode hT i.1)⟫_ℝ := rfl
  rw [hinner_eq] at hparseval
  rw [← hparseval.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [bCoeff_eq_inner_symShiftLeft hL hT k l.1, bCoeff_eq_inner_symShiftLeft hL hT k i.1]
  simp only [leftSinMode, HHalfLeftZero.inner_eq, HHalfLeftZero.halfOrderIso_symm_halfVal,
    halfIntSinBasis_apply]
  rw [real_inner_comm (halfIntSinLp hT k)]

private lemma couplingGramMatrix_quadForm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪x, (couplingGramMatrix L T m).toEuclideanLin x⟫_ℝ =
      ‖symShiftLeft hL hT (∑ l : Fin (m + 1), x.ofLp l • leftSinMode hT l.1)‖ ^ 2 := by
  rw [Matrix.toLpLin_apply 2 2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, Matrix.mulVec, dotProduct, couplingGramMatrix_apply]
  rw [← real_inner_self_eq_norm_sq, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sum_inner, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    ← couplingGramMatrix_apply, couplingGramMatrix_apply_eq_inner hL hT m l i,
    real_inner_comm (symShiftLeft hL hT (leftSinMode hT l.1))]
  ring

private lemma eigenvalues_couplingGramMatrix_bounds {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (m : ℕ)
    (r : Fin (m + 1)) :
    0 ≤ (couplingGramMatrix_isHermitian L T m).eigenvalues r ∧
      (couplingGramMatrix_isHermitian L T m).eigenvalues r ≤ ‖symShiftLeft hL hT‖ ^ 2 := by
  let hA := couplingGramMatrix_isHermitian L T m
  let v : EuclideanSpace ℝ (Fin (m + 1)) := hA.eigenvectorBasis r
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 r
  have hv_eig : (couplingGramMatrix L T m).toEuclideanLin v = (hA.eigenvalues r) • v := by
    apply WithLp.ofLp_injective (p := 2)
    rw [Matrix.toLpLin_apply 2 2, WithLp.ofLp_toLp, WithLp.ofLp_smul]
    exact hA.mulVec_eigenvectorBasis r
  have hinner : ⟪v, (couplingGramMatrix L T m).toEuclideanLin v⟫_ℝ = hA.eigenvalues r := by
    rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  rw [couplingGramMatrix_quadForm hL hT m v] at hinner
  let u : HHalfLeftZero hT := ∑ l : Fin (m + 1), v.ofLp l • leftSinMode hT l.1
  have horth : Orthonormal ℝ (fun l : Fin (m + 1) ↦ leftSinMode hT l.1) :=
    (orthonormal_leftSinMode hT).comp Fin.val Fin.val_injective
  have hu_norm : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, horth.inner_sum _ _ Finset.univ]
    have h1 : ∑ l : Fin (m + 1), starRingEnd ℝ (v.ofLp l) * v.ofLp l = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [RCLike.conj_to_real, Real.norm_eq_abs, sq_abs, sq]
    rw [h1, hv_norm, one_pow]
  refine ⟨hinner ▸ sq_nonneg _, ?_⟩
  rw [← hinner]
  calc ‖symShiftLeft hL hT u‖ ^ 2
      ≤ (‖symShiftLeft hL hT‖ * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((symShiftLeft hL hT).le_opNorm u) 2
    _ = ‖symShiftLeft hL hT‖ ^ 2 := by rw [mul_pow, hu_norm, mul_one]

/-- Nonnegativity `\lambda_{\max}(C_m) \ge 0` of the maximal coupling eigenvalue. -/
theorem zero_le_maxEigenvalueCoupling {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (m : ℕ) :
    0 ≤ maxEigenvalueCoupling L T m :=
  (eigenvalues_couplingGramMatrix_bounds hL hT m 0).1.trans
    (Finset.le_sup' (couplingGramMatrix_isHermitian L T m).eigenvalues (Finset.mem_univ 0))

/-- Boundedness from above of `\{\sqrt{\lambda_{\max}(C_m)} : m \in \mathbb{N}\}`. -/
theorem bddAbove_sqrt_maxEigenvalueCoupling {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    BddAbove (Set.range fun m : ℕ ↦ Real.sqrt (maxEigenvalueCoupling L T m)) := by
  refine ⟨‖symShiftLeft hL hT‖, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hle : maxEigenvalueCoupling L T m ≤ ‖symShiftLeft hL hT‖ ^ 2 :=
    Finset.sup'_le _ _ fun r _ ↦ (eigenvalues_couplingGramMatrix_bounds hL hT m r).2
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg (symShiftLeft hL hT)))

private lemma inner_couplingGramMatrix_le_maxEigenvalue {L T : ℝ} (_hL : 0 < L) (_hT : 0 < T)
    (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪x, (couplingGramMatrix L T m).toEuclideanLin x⟫_ℝ ≤
      maxEigenvalueCoupling L T m * ‖x‖ ^ 2 := by
  let hA := couplingGramMatrix_isHermitian L T m
  let b := hA.eigenvectorBasis
  have hdiag : ⟪x, (couplingGramMatrix L T m).toEuclideanLin x⟫_ℝ =
      ∑ i : Fin (m + 1), hA.eigenvalues i * (b.repr x i) ^ 2 := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    congr 1 with i
    have heig : (couplingGramMatrix L T m).toEuclideanLin (b i) = (hA.eigenvalues i) • b i := by
      apply WithLp.ofLp_injective (p := 2)
      rw [Matrix.toLpLin_apply 2 2, WithLp.ofLp_toLp, WithLp.ofLp_smul]
      exact hA.mulVec_eigenvectorBasis i
    have hcoord : (b.repr ((couplingGramMatrix L T m).toEuclideanLin x)).ofLp i =
        hA.eigenvalues i * (b.repr x).ofLp i := by
      have hAT : (couplingGramMatrix L T m)ᵀ = couplingGramMatrix L T m := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
      change b.repr ((couplingGramMatrix L T m).toEuclideanLin x) i =
        hA.eigenvalues i * b.repr x i
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
        ← real_inner_smul_left, ← heig]
      rw [Matrix.toLpLin_apply 2 2, Matrix.toLpLin_apply 2 2,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      rw [dotProduct_comm _ (b i).ofLp, Matrix.dotProduct_mulVec, ← hAT,
        ← Matrix.mulVec_transpose, dotProduct_comm, Matrix.transpose_transpose, hAT]
    simp only [RCLike.inner_apply, conj_trivial, hcoord]; ring
  rw [hdiag, ← b.repr.norm_map x, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, ← sq]
  exact mul_le_mul_of_nonneg_right
    (Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

private lemma opNorm_offDiag_add_adjoint_eq {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ‖offDiagShiftHHalfOp hL hT + (offDiagShiftHHalfOp hL hT).adjoint‖ = ‖symShiftLeft hL hT‖ := by
  let J := offDiagShiftHHalfOp hL hT
  let A := symShiftLeft hL hT
  have hadj : ∀ v : HHalfLeftZeroSigma hT,
      WithLp.fst (J.adjoint v) = (shiftDelayHHalfLeftCLM hL hT).adjoint (WithLp.snd v) ∧
        WithLp.snd (J.adjoint v) =
          (shiftDelayHHalfLeftCLM hL hT).adjoint (WithLp.fst v) := by
    let S := shiftDelayHHalfLeftCLM hL hT
    intro v
    refine ⟨ext_inner_left ℝ fun x ↦ ?_, ext_inner_left ℝ fun x ↦ ?_⟩
    · have h1 : ⟪WithLp.toLp 2 (x, (0 : HHalfLeftZero hT)), J.adjoint v⟫_ℝ =
          ⟪J (WithLp.toLp 2 (x, (0 : HHalfLeftZero hT))), v⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_right J _ v
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h1
      change ⟪x, WithLp.fst (J.adjoint v)⟫_ℝ +
          ⟪(0 : HHalfLeftZero hT), WithLp.snd (J.adjoint v)⟫_ℝ =
        ⟪WithLp.fst (offDiagShiftHHalfOp hL hT (WithLp.toLp 2 (x, 0))), WithLp.fst v⟫_ℝ +
          ⟪WithLp.snd (offDiagShiftHHalfOp hL hT (WithLp.toLp 2 (x, 0))), WithLp.snd v⟫_ℝ at h1
      rw [inner_zero_left, add_zero, offDiagShiftHHalfOp_fst, offDiagShiftHHalfOp_snd] at h1
      change ⟪x, WithLp.fst (J.adjoint v)⟫_ℝ = ⟪S 0, WithLp.fst v⟫_ℝ + ⟪S x, WithLp.snd v⟫_ℝ
        at h1
      rw [map_zero, inner_zero_left, zero_add] at h1
      rw [ContinuousLinearMap.adjoint_inner_right, h1]
    · have h1 : ⟪WithLp.toLp 2 ((0 : HHalfLeftZero hT), x), J.adjoint v⟫_ℝ =
          ⟪J (WithLp.toLp 2 ((0 : HHalfLeftZero hT), x)), v⟫_ℝ :=
        ContinuousLinearMap.adjoint_inner_right J _ v
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h1
      change ⟪(0 : HHalfLeftZero hT), WithLp.fst (J.adjoint v)⟫_ℝ +
          ⟪x, WithLp.snd (J.adjoint v)⟫_ℝ =
        ⟪WithLp.fst (offDiagShiftHHalfOp hL hT (WithLp.toLp 2 (0, x))), WithLp.fst v⟫_ℝ +
          ⟪WithLp.snd (offDiagShiftHHalfOp hL hT (WithLp.toLp 2 (0, x))), WithLp.snd v⟫_ℝ at h1
      rw [inner_zero_left, zero_add, offDiagShiftHHalfOp_fst, offDiagShiftHHalfOp_snd] at h1
      change ⟪x, WithLp.snd (J.adjoint v)⟫_ℝ = ⟪S x, WithLp.fst v⟫_ℝ + ⟪S 0, WithLp.snd v⟫_ℝ
        at h1
      rw [map_zero, inner_zero_left, add_zero] at h1
      rw [ContinuousLinearMap.adjoint_inner_right, h1]
  have hJ_adj : ∀ u : HHalfLeftZeroSigma hT,
      WithLp.fst ((J + J.adjoint) u) = A (WithLp.snd u) ∧
        WithLp.snd ((J + J.adjoint) u) = A (WithLp.fst u) := fun u ↦
    ⟨by
      change WithLp.fst (offDiagShiftHHalfOp hL hT u) + WithLp.fst (J.adjoint u) = _
      rw [offDiagShiftHHalfOp_fst, (hadj u).1]; rfl,
     by
      change WithLp.snd (offDiagShiftHHalfOp hL hT u) + WithLp.snd (J.adjoint u) = _
      rw [offDiagShiftHHalfOp_snd, (hadj u).2]; rfl⟩
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun u ↦ ?_
    refine (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg A) (norm_nonneg u)) two_ne_zero).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    change ‖WithLp.fst ((J + J.adjoint) u)‖ ^ 2 + ‖WithLp.snd ((J + J.adjoint) u)‖ ^ 2 ≤
      ‖A‖ ^ 2 * (‖WithLp.fst u‖ ^ 2 + ‖WithLp.snd u‖ ^ 2)
    rw [(hJ_adj u).1, (hJ_adj u).2]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (WithLp.snd u)) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (WithLp.fst u)) 2
    nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (J + J.adjoint)) fun x ↦ ?_
    let u : HHalfLeftZeroSigma hT := WithLp.toLp 2 (x, 0)
    have hxu : ‖x‖ = ‖u‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [u])
    have hAx : ‖A x‖ = ‖(J + J.adjoint) u‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2, (hJ_adj u).1, (hJ_adj u).2]
      simp [u]
    rw [hAx, hxu]
    exact (J + J.adjoint).le_opNorm u

private lemma norm_sq_sum_halfIntSinBasis {T : ℝ} (hT : 0 < T) (s : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ k ∈ s, c k • halfIntSinBasis hT k‖ ^ 2 = ∑ k ∈ s, (c k) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      (halfIntSinBasis hT).orthonormal.1 a, one_pow, mul_one, inner_smul_left, inner_sum]
    have horth0 : ∑ k ∈ s, ⟪halfIntSinBasis hT a, c k • halfIntSinBasis hT k⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [inner_smul_right, (halfIntSinBasis hT).orthonormal.2 (ne_of_mem_of_not_mem hk ha).symm,
        mul_zero]
    rw [horth0, conj_trivial, mul_zero, mul_zero, add_zero, add_comm]

private lemma sSup_sqrt_maxEigenvalueCoupling_eq_opNorm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    sSup (Set.range fun m : ℕ ↦ Real.sqrt (maxEigenvalueCoupling L T m)) =
      ‖offDiagShiftHHalfOp hL hT + (offDiagShiftHHalfOp hL hT).adjoint‖ := by
  rw [opNorm_offDiag_add_adjoint_eq hL hT]
  let A := symShiftLeft hL hT
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨m, rfl⟩
    have hle : maxEigenvalueCoupling L T m ≤ ‖A‖ ^ 2 :=
      Finset.sup'_le _ _ fun r _ ↦ (eigenvalues_couplingGramMatrix_bounds hL hT m r).2
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg A))
  · set S := sSup (Set.range fun m : ℕ ↦ Real.sqrt (maxEigenvalueCoupling L T m))
    have hS_nonneg : 0 ≤ S :=
      (Real.sqrt_nonneg _).trans (le_csSup (bddAbove_sqrt_maxEigenvalueCoupling hL hT) ⟨0, rfl⟩)
    refine ContinuousLinearMap.opNorm_le_bound _ hS_nonneg fun u ↦ ?_
    let proj : ℕ → HHalfLeftZero hT := fun m ↦
      ∑ l : Fin (m + 1), (halfIntSinBasis hT).repr u.halfVal l.1 • leftSinMode hT l.1
    have hproj_halfVal : ∀ m : ℕ, (proj m).halfVal =
        ∑ k ∈ Finset.range (m + 1),
          (halfIntSinBasis hT).repr u.halfVal k • halfIntSinBasis hT k := by
      intro m
      rw [← Fin.sum_univ_eq_sum_range]
      change (HHalfLeftZero.halfLin (hT := hT)) (proj m) = _
      dsimp only [proj, leftSinMode]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul]
      change _ • ((HHalfLeftZero.halfOrderIso (hT := hT)).symm (halfIntSinLp hT l.1)).halfVal = _
      rw [HHalfLeftZero.halfOrderIso_symm_halfVal, halfIntSinBasis_apply]
    have hproj_norm : ∀ m : ℕ, ‖proj m‖ ≤ ‖u‖ := fun m ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      rw [HHalfLeftZero.norm_eq, hproj_halfVal, norm_sq_sum_halfIntSinBasis hT,
        HHalfLeftZero.norm_eq, (hasSum_sq_halfIntSinBasis_repr hT u.halfVal).tsum_eq.symm]
      exact ((hasSum_sq_halfIntSinBasis_repr hT u.halfVal).summable).sum_le_tsum
        (Finset.range (m + 1)) fun _ _ ↦ sq_nonneg _
    have hproj_bound : ∀ m : ℕ, ‖A (proj m)‖ ≤ S * ‖u‖ := by
      intro m
      let x : EuclideanSpace ℝ (Fin (m + 1)) :=
        WithLp.toLp 2 (fun l : Fin (m + 1) ↦ (halfIntSinBasis hT).repr u.halfVal l.1)
      have hx_norm : ‖x‖ = ‖proj m‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, HHalfLeftZero.norm_eq, hproj_halfVal,
          norm_sq_sum_halfIntSinBasis hT, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [x, sq]
      have hquad := couplingGramMatrix_quadForm hL hT m x
      have hle1 : ‖A (proj m)‖ ^ 2 ≤ maxEigenvalueCoupling L T m * ‖proj m‖ ^ 2 := by
        rw [← hx_norm, ← hquad]; exact inner_couplingGramMatrix_le_maxEigenvalue hL hT m x
      have hle2 : ‖A (proj m)‖ ≤ Real.sqrt (maxEigenvalueCoupling L T m) * ‖proj m‖ := by
        refine (pow_le_pow_iff_left₀ (norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).mp ?_
        rwa [mul_pow, Real.sq_sqrt (zero_le_maxEigenvalueCoupling hL hT m)]
      calc ‖A (proj m)‖
          ≤ Real.sqrt (maxEigenvalueCoupling L T m) * ‖proj m‖ := hle2
        _ ≤ S * ‖u‖ := mul_le_mul
            (le_csSup (bddAbove_sqrt_maxEigenvalueCoupling hL hT) ⟨m, rfl⟩)
            (hproj_norm m) (norm_nonneg _) hS_nonneg
    have htend : Tendsto proj atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim := ((halfIntSinBasis hT).hasSum_repr u.halfVal).tendsto_sum_nat
      have hsub_eq : ∀ m : ℕ, ‖proj m - u‖ =
          ‖(∑ k ∈ Finset.range (m + 1),
            (halfIntSinBasis hT).repr u.halfVal k • halfIntSinBasis hT k) - u.halfVal‖ := fun m ↦ by
        rw [HHalfLeftZero.norm_eq]; congr 1
        change (proj m).halfVal - u.halfVal = _; rw [hproj_halfVal]
      simp_rw [hsub_eq]
      exact tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_sub_nhds_zero_iff.mpr (hlim.comp (tendsto_add_atTop_nat 1)))
    exact le_of_tendsto ((A.continuous.norm.tendsto u).comp htend)
      (Eventually.of_forall hproj_bound)

/-- **Fourier-series ellipticity bound (``, Eq. ``,
lines 707–715)**: for all `w \in [H^{1/2}_{,0}(\Sigma)]'`,
`a_{\mathcal{H}_T}(w, w) \ge \frac{1}{2} \left(1 - \frac{1}{2} \sup_{m \in \mathbb{N}}
\sqrt{\lambda_{\max}(C_m)}\right) ‖w‖_{[H^{1/2}_{,0}(\Sigma)]'}^2`. -/
theorem lemma_hv {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) *
        sSup (Set.range fun m : ℕ ↦ Real.sqrt (maxEigenvalueCoupling L T m))) *
      ‖w‖ ^ 2 ≤ modifiedHilbertForm hL hT w w := by
  let J := offDiagShiftHHalfOp hL hT
  let u := volterraHHalf hT w
  have hu_norm : ‖u‖ = ‖w‖ := (volterraHHalf hT).norm_map w
  rw [modifiedHilbertForm_eq_half_inner_add_offDiag hL hT w w]
  change (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) *
      sSup (Set.range fun m : ℕ ↦ Real.sqrt (maxEigenvalueCoupling L T m))) *
    ‖w‖ ^ 2 ≤ (1 / 2 : ℝ) * (⟪u, u⟫_ℝ + ⟪u, J u⟫_ℝ)
  have hsym : 2 * ⟪u, J u⟫_ℝ = ⟪u, (J + J.adjoint) u⟫_ℝ := by
    rw [add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (J u) u]
    ring
  have habs : |⟪u, (J + J.adjoint) u⟫_ℝ| ≤
      sSup (Set.range fun m : ℕ ↦ Real.sqrt (maxEigenvalueCoupling L T m)) * ‖w‖ ^ 2 := by
    calc |⟪u, (J + J.adjoint) u⟫_ℝ|
        ≤ ‖u‖ * ‖(J + J.adjoint) u‖ := abs_real_inner_le_norm u _
      _ ≤ ‖u‖ * (‖J + J.adjoint‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((J + J.adjoint).le_opNorm u) (norm_nonneg u)
      _ = ‖J + J.adjoint‖ * ‖u‖ ^ 2 := by ring
      _ = sSup (Set.range fun m : ℕ ↦ Real.sqrt (maxEigenvalueCoupling L T m)) * ‖w‖ ^ 2 := by
          rw [sSup_sqrt_maxEigenvalueCoupling_eq_opNorm hL hT, hu_norm]
  have hlower := neg_le_of_abs_le habs
  rw [real_inner_self_eq_norm_sq, hu_norm]
  linarith

end CouplingGramMatrix

/-! ### 4. Section 4: Spectral Bound (``) and Unconditional Coercivity -/

section CoercivitySection

/-- Local Riesz-induced `InnerProductSpace ℝ` instance on `[H^{1/2}_{,0}(\Sigma)]'` for
applying Lax–Milgram to `modifiedHilbertForm`. -/
local instance instInnerProductSpaceStrongDualHHalfRightZeroSigma
    {T : ℝ} {hT : 0 < T} :
    InnerProductSpace ℝ (StrongDual ℝ (HHalfRightZeroSigma hT)) where
  inner φ ψ :=
    ⟪(InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)).symm φ,
      (InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)).symm ψ⟫_ℝ
  norm_sq_eq_re_inner φ := by
    rw [RCLike.re_to_real, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left _ _ _ := by
    rw [map_add, inner_add_left]
  smul_left _ _ _ := by
    rw [map_smul, inner_smul_left]

/-- **Conditional ellipticity under the spectral bound (``, Eq.
``, lines 904–920)**: whenever
`\sup_{m \in \mathbb{N}} \sqrt{\lambda_{\max}(C_m)} \le 2 - 4 \sin^2(\pi / (2(n + 1)))`
with `n = \lceil T / L \rceil`, we obtain
`a_{\mathcal{H}_T}(w, w) \ge \sin^2(\pi / (2(n + 1))) ‖w‖_{[H^{1/2}_{,0}(\Sigma)]'}^2`. -/
theorem proposition_c_of_spectral_bound {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hC : sSup (Set.range fun m : ℕ ↦ Real.sqrt (maxEigenvalueCoupling L T m)) ≤
      2 - 4 * Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2)
    (w : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 * ‖w‖ ^ 2 ≤
      modifiedHilbertForm hL hT w w := by
  have hhv := lemma_hv hL hT w
  have hfac : Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 ≤
      (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) *
        sSup (Set.range fun m : ℕ ↦ Real.sqrt (maxEigenvalueCoupling L T m))) := by
    linarith
  exact (mul_le_mul_of_nonneg_right hfac (sq_nonneg ‖w‖)).trans hhv

private lemma norm_offDiagShiftHHalfOp_le_one {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ‖offDiagShiftHHalfOp hL hT‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖WithLp.fst (offDiagShiftHHalfOp hL hT u)‖ ^ 2 +
      ‖WithLp.snd (offDiagShiftHHalfOp hL hT u)‖ ^ 2 ≤
    ‖WithLp.fst u‖ ^ 2 + ‖WithLp.snd u‖ ^ 2
  rw [offDiagShiftHHalfOp_fst, offDiagShiftHHalfOp_snd]
  have hS : ∀ x : HHalfLeftZero hT, ‖shiftDelayHHalfLeftCLM hL hT x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦ by
    have h1 := ((shiftDelayHHalfLeftCLM hL hT).le_opNorm x).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (norm_shiftDelayHHalfLeftCLM_le_one hL hT) (norm_nonneg x))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith [hS (WithLp.fst u), hS (WithLp.snd u)]

/-- **Unconditional energy-space ellipticity (``, Eq. 4.4)**:
for all `0 < L`, `0 < T`, and `w \in [H^{1/2}_{,0}(\Sigma)]'`,
`a_{\mathcal{H}_T}(w, w) \ge \sin^2(\pi / (2(n + 1))) ‖w‖_{[H^{1/2}_{,0}(\Sigma)]'}^2`
with `n = \lceil T / L \rceil`, proved unconditionally via the Haagerup–de la Harpe bound
on the nilpotent contraction `J_{1/2}`. -/
theorem ellipticity_hv_unconditional {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 * ‖w‖ ^ 2 ≤
      modifiedHilbertForm hL hT w w := by
  have hC : sSup (Set.range fun m : ℕ ↦ Real.sqrt (maxEigenvalueCoupling L T m)) ≤
      2 - 4 * Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 := by
    rw [sSup_sqrt_maxEigenvalueCoupling_eq_opNorm hL hT]
    exact ContinuousLinearMap.opNorm_add_adjoint_le_two_sub_four_sin_sq_of_pow_eq_zero
      (norm_offDiagShiftHHalfOp_le_one hL hT)
      (numTimeSlices_pos hL hT)
      (offDiagShiftHHalfOp_pow_ceil_eq_zero hL hT)
  exact proposition_c_of_spectral_bound hL hT hC w

/-- Coercivity (`IsCoercive`) of `a_{\mathcal{H}_T}` on `[H^{1/2}_{,0}(\Sigma)]'`. -/
theorem isCoercive_modifiedHilbertForm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    @IsCoercive (StrongDual ℝ (HHalfRightZeroSigma hT)) _ _ (modifiedHilbertForm hL hT) :=
  ⟨Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2, sin_sq_aimi_pos hL hT,
    fun w ↦ by simpa only [mul_assoc, ← sq] using ellipticity_hv_unconditional hL hT w⟩

private def transportDualCLE {E : Type*}
    {t₁ t₂ : TopologicalSpace E} {m₁ m₂ : AddCommMonoid E}
    {sm₁ : @Module ℝ E _ m₁} {sm₂ : @Module ℝ E _ m₂}
    (ht : t₁ = t₂) (hm : m₁ = m₂) (hsm : HEq sm₁ sm₂)
    (e : @ContinuousLinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      E t₁ m₁ E t₁ m₁ sm₁ sm₁) :
    @ContinuousLinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      E t₂ m₂ E t₂ m₂ sm₂ sm₂ := by
  subst ht hm; cases eq_of_heq hsm; exact e

private lemma transportDualCLE_apply {E : Type*}
    {t₁ t₂ : TopologicalSpace E} {m₁ m₂ : AddCommMonoid E}
    {sm₁ : @Module ℝ E _ m₁} {sm₂ : @Module ℝ E _ m₂}
    (ht : t₁ = t₂) (hm : m₁ = m₂) (hsm : HEq sm₁ sm₂)
    (e : @ContinuousLinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      E t₁ m₁ E t₁ m₁ sm₁ sm₁)
    (x : E) :
    transportDualCLE ht hm hsm e x = e x := by
  subst ht hm; cases eq_of_heq hsm; rfl

/-- Lax–Milgram topological linear isomorphism `\mathcal{H}_T V : [H^{1/2}_{,0}(\Sigma)]'
\simeq_L [H^{1/2}_{,0}(\Sigma)]'` yielding unique solvability of the variational problem
(``, Eq. 4.5, lines 952–958). -/
def modifiedHilbertSingleLayerCLE {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    StrongDual ℝ (HHalfRightZeroSigma hT) ≃L[ℝ] StrongDual ℝ (HHalfRightZeroSigma hT) :=
  transportDualCLE (strongDual_topologicalSpace_eq hT) (by rfl) (by exact HEq.rfl)
    (isCoercive_modifiedHilbertForm hL hT).continuousLinearEquivOfBilin

/-- Pointwise characterization `\langle \mathcal{H}_T V w, v \rangle = a_{\mathcal{H}_T}(w, v)`. -/
@[simp]
theorem modifiedHilbertSingleLayerCLE_apply {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w v : StrongDual ℝ (HHalfRightZeroSigma hT)) :
    modifiedHilbertSingleLayerCLE hL hT w
        ((InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)).symm v) =
      modifiedHilbertForm hL hT w v := by
  have h := (isCoercive_modifiedHilbertForm hL hT).continuousLinearEquivOfBilin_apply w v
  dsimp only [modifiedHilbertSingleLayerCLE]
  rw [transportDualCLE_apply]
  change ⟪(InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)).symm
      ((isCoercive_modifiedHilbertForm hL hT).continuousLinearEquivOfBilin w),
    (InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)).symm v⟫_ℝ = _ at h
  rwa [InnerProductSpace.toDual_symm_apply] at h

/-- Non-vacuity witness for `modifiedHilbertForm` at `L = 1`, `T = 2` (`n = 2`, coercivity
constant `1 / 4`, and a unit-norm functional `w`). -/
theorem concrete_modifiedHilbertForm_witness :
    let hL : (0 : ℝ) < 1 := by norm_num
    let hT : (0 : ℝ) < 2 := by norm_num
    let φ₀ : HHalfRightZero hT :=
      (HHalfRightZero.halfOrderIso (hT := hT)).symm (halfIntCosLp hT 0)
    let w : StrongDual ℝ (HHalfRightZeroSigma hT) :=
      InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT) (WithLp.toLp 2 (φ₀, 0))
    ‖w‖ = 1 ∧ (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ modifiedHilbertForm hL hT w w := by
  intro hL hT φ₀ w
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [(InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)).norm_map]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖φ₀‖ ^ 2 + ‖(0 : HHalfRightZero hT)‖ ^ 2 = 1 ^ 2
    rw [norm_zero, zero_pow two_ne_zero, add_zero, one_pow, HHalfRightZero.norm_eq,
      HHalfRightZero.halfOrderIso_symm_halfVal, ← real_inner_self_eq_norm_sq,
      inner_halfIntCosLp hT 0 0]
    simp
  refine ⟨hw_norm, ?_⟩
  have hcell :
      Real.sin (Real.pi / (2 * ((numTimeSlices 2 1 : ℝ) + 1))) ^ 2 * ‖w‖ ^ 2 ≤
        modifiedHilbertForm hL hT w w :=
    ellipticity_hv_unconditional hL hT w
  have hn2 : numTimeSlices 2 1 = 2 := by
    rw [numTimeSlices_def]
    norm_num
  have hsin : Real.sin (Real.pi / (2 * ((numTimeSlices 2 1 : ℝ) + 1))) ^ 2 = 1 / 4 := by
    rw [hn2]
    norm_num [show Real.pi / (2 * (((2 : ℕ) : ℝ) + 1)) = Real.pi / 6 by push_cast; ring]
  rwa [hsin] at hcell

end CoercivitySection

end Papers.arxiv_2106_01646

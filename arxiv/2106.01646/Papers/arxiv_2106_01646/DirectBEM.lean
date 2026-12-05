module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2106_01646.DirectPotential
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Direct Wave BEM Formulation (``) and Global Linear System (``)

This module lifts the direct wave boundary integral equation (``) to the
energy spaces `H^{1/2}_{0,}(\Sigma)` and `[H^{1/2}_{,0}(\Sigma)]'`, defines the componentwise
`L^2(\Sigma)`-orthogonal projection `Q_h` onto piecewise-linear continuous left-zero boundary
functions `S_h^1(\Sigma)`, formalizes the direct Galerkin BEM discretization
(``) together with a RHS consistency bound, and establishes the equivalence
with the invertible global linear system `V_h \underline{w} = \underline{g}` (``)
(`lines 986–1025`) of Steinbach, Urzúa-Torres, and Zank (`arXiv:2106.01646v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2106_01646.hhalfLeftZeroSigmaCoeL2`,
  `Papers.arxiv_2106_01646.modifiedHilbertL2Sigma`,
  `Papers.arxiv_2106_01646.modifiedHilbertForm_l2_eq_inner`: energy-to-`L^2(\Sigma)` embeddings
  and inner-product representation of `a_{\mathcal{H}_T}`.
* `Papers.arxiv_2106_01646.doubleLayerBoundaryHHalfOp`,
  `Papers.arxiv_2106_01646.halfAddDoubleLayerHHalfOp`,
  `Papers.arxiv_2106_01646.directBIE_hhalf_of_wave_eq`: double-layer operators `K` and
  `\frac{1}{2} I + K` on `H^{1/2}_{0,}(\Sigma)` and variational solution identification for smooth
  wave solutions.
* `Papers.arxiv_2106_01646.l2ProjPiecewiseLinSigmaH1`,
  `Papers.arxiv_2106_01646.l2ProjPiecewiseLinSigmaHHalf`,
  `Papers.arxiv_2106_01646.directGalerkinBEMSolutionL2`,
  `Papers.arxiv_2106_01646.existsUnique_directGalerkinBEM_l2`,
  `Papers.arxiv_2106_01646.norm_sub_directGalerkinBEM_le`: piecewise-linear projection `Q_h`,
  direct Galerkin BEM (``), and perturbation estimate.
* `Papers.arxiv_2106_01646.galerkinSystemMatrix`,
  `Papers.arxiv_2106_01646.galerkinSystemRHS`,
  `Papers.arxiv_2106_01646.isUnit_galerkinSystemMatrix_det`,
  `Papers.arxiv_2106_01646.galerkinSystemMatrix_posDef_of_le`,
  `Papers.arxiv_2106_01646.directGalerkinBEM_iff_galerkinSystem`: global linear system
  (``), strict quadratic positivity, invertibility, and equivalence with
  ``.

## Source correspondence

* `paper.tex`, Section 5 (`lines 986–1025`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace Interval Topology Matrix

namespace Papers.arxiv_2106_01646

/-! ### 1. Energy-to-`L^2(\Sigma)` Bridges and `L^2(\Sigma)` Form Identity -/

section EnergyL2Bridges

private lemma hHalfLeftZero_val_injective' {T : ℝ} {hT : 0 < T} {u v : HHalfLeftZero hT}
    (h : u.val = v.val) : u = v :=
  HHalfLeftZero.ext h
    (halfInvSinCLM_injective hT (u.val_eq.symm.trans (h.trans v.val_eq)))

/-- Continuous canonical inclusion `H^{1/2}_{0,}(\Sigma) \hookrightarrow L^2(\Sigma)`. -/
def hhalfLeftZeroSigmaCoeL2 {T : ℝ} (hT : 0 < T) :
    HHalfLeftZeroSigma hT →L[ℝ] L2Sigma T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval T) (L2Interval T)).symm.toContinuousLinearMap
    ∘L (HHalfLeftZero.coeL2.prodMap HHalfLeftZero.coeL2) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ (HHalfLeftZero hT)
      (HHalfLeftZero hT)).toContinuousLinearMap

/-- Definitional expansion of `hhalfLeftZeroSigmaCoeL2`. -/
theorem hhalfLeftZeroSigmaCoeL2_def {T : ℝ} (hT : 0 < T) :
    hhalfLeftZeroSigmaCoeL2 hT =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval T)
          (L2Interval T)).symm.toContinuousLinearMap ∘L
        (HHalfLeftZero.coeL2.prodMap HHalfLeftZero.coeL2) ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ (HHalfLeftZero hT)
          (HHalfLeftZero hT)).toContinuousLinearMap := by
  rfl

@[simp]
theorem hhalfLeftZeroSigmaCoeL2_fst {T : ℝ} (hT : 0 < T) (u : HHalfLeftZeroSigma hT) :
    WithLp.fst (hhalfLeftZeroSigmaCoeL2 hT u) = (WithLp.fst u).val := by
  rw [hhalfLeftZeroSigmaCoeL2_def]
  exact HHalfLeftZero.coeL2_apply (WithLp.fst u)

@[simp]
theorem hhalfLeftZeroSigmaCoeL2_snd {T : ℝ} (hT : 0 < T) (u : HHalfLeftZeroSigma hT) :
    WithLp.snd (hhalfLeftZeroSigmaCoeL2 hT u) = (WithLp.snd u).val := by
  rw [hhalfLeftZeroSigmaCoeL2_def]
  exact HHalfLeftZero.coeL2_apply (WithLp.snd u)

/-- Injectivity of the inclusion `hhalfLeftZeroSigmaCoeL2`. -/
theorem hhalfLeftZeroSigmaCoeL2_injective {T : ℝ} (hT : 0 < T) :
    Function.Injective (hhalfLeftZeroSigmaCoeL2 hT) := fun u v huv ↦ by
  apply WithLp.ofLp_injective (p := 2)
  refine Prod.ext (hHalfLeftZero_val_injective' ?_) (hHalfLeftZero_val_injective' ?_)
  · simpa only [WithLp.ofLp_fst, hhalfLeftZeroSigmaCoeL2_fst] using congr_arg WithLp.fst huv
  · simpa only [WithLp.ofLp_snd, hhalfLeftZeroSigmaCoeL2_snd] using congr_arg WithLp.snd huv

/-- Componentwise modified Hilbert transformation `\mathcal{H}_T : L^2(\Sigma) \simeq_{li}
L^2(\Sigma)`. -/
def modifiedHilbertL2Sigma {T : ℝ} (hT : 0 < T) : L2Sigma T ≃ₗᵢ[ℝ] L2Sigma T :=
  LinearIsometryEquiv.withLpProdCongr 2 (modifiedHilbert hT) (modifiedHilbert hT)

@[simp]
theorem modifiedHilbertL2Sigma_fst {T : ℝ} (hT : 0 < T) (u : L2Sigma T) :
    WithLp.fst (modifiedHilbertL2Sigma hT u) = modifiedHilbert hT (WithLp.fst u) := by
  rfl

@[simp]
theorem modifiedHilbertL2Sigma_snd {T : ℝ} (hT : 0 < T) (u : L2Sigma T) :
    WithLp.snd (modifiedHilbertL2Sigma hT u) = modifiedHilbert hT (WithLp.snd u) := by
  rfl

/-- Duality pairing between `l2ToHHalfRightZeroSigmaDual hT v` and
`modifiedHilbertHHalf hT g` expressed as the `L^2(\Sigma)` inner product
`\langle v, \mathcal{H}_T g \rangle_{L^2(\Sigma)}`. -/
theorem l2ToHHalfRightZeroSigmaDual_modifiedHilbertHHalf {T : ℝ} (hT : 0 < T) (v : L2Sigma T)
    (g : HHalfLeftZeroSigma hT) :
    l2ToHHalfRightZeroSigmaDual hT v (modifiedHilbertHHalf hT g) =
      ⟪v, modifiedHilbertL2Sigma hT (hhalfLeftZeroSigmaCoeL2 hT g)⟫_ℝ := by
  rw [l2ToHHalfRightZeroSigmaDual_apply, inner_l2Sigma]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, modifiedHilbertHHalf_fst_val,
    modifiedHilbertHHalf_snd_val, modifiedHilbertL2Sigma_fst, modifiedHilbertL2Sigma_snd,
    hhalfLeftZeroSigmaCoeL2_fst, hhalfLeftZeroSigmaCoeL2_snd]

/-- On `L^2(\Sigma)`, `modifiedHilbertForm hL hT` coincides with the `L^2(\Sigma)` inner product
`\langle v, \mathcal{H}_T V w \rangle_{L^2(\Sigma)}`. -/
theorem modifiedHilbertForm_l2_eq_inner {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (w v : L2Sigma T) :
    modifiedHilbertForm hL hT (l2ToHHalfRightZeroSigmaDual hT w)
        (l2ToHHalfRightZeroSigmaDual hT v) =
      ⟪v, modifiedHilbertL2Sigma hT (singleLayerL2Op hL hT w)⟫_ℝ := by
  rw [modifiedHilbertForm_apply, l2ToHHalfRightZeroSigmaDual_modifiedHilbertHHalf]
  congr 2
  apply WithLp.ofLp_injective (p := 2)
  refine Prod.ext ?_ ?_
  · change WithLp.fst (hhalfLeftZeroSigmaCoeL2 hT
        (singleLayerEnergyCLE hL hT (l2ToHHalfRightZeroSigmaDual hT w))) = _
    rw [hhalfLeftZeroSigmaCoeL2_fst, singleLayerEnergyCLE_l2_fst_val]
    rfl
  · change WithLp.snd (hhalfLeftZeroSigmaCoeL2 hT
        (singleLayerEnergyCLE hL hT (l2ToHHalfRightZeroSigmaDual hT w))) = _
    rw [hhalfLeftZeroSigmaCoeL2_snd, singleLayerEnergyCLE_l2_snd_val]
    rfl

end EnergyL2Bridges

/-! ### 2. Double-Layer Boundary Operator on `H^{1/2}_{0,}(\Sigma)` and Direct BIE Lift -/

section DirectBIEEnergy

/-- Double-layer boundary integral operator `K : H^{1/2}_{0,}(\Sigma) \to_L
H^{1/2}_{0,}(\Sigma)` given by `K = -\frac{1}{2} J_{1/2}`. -/
def doubleLayerBoundaryHHalfOp {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    HHalfLeftZeroSigma hT →L[ℝ] HHalfLeftZeroSigma hT :=
  (-(1 / 2 : ℝ)) • offDiagShiftHHalfOp hL hT

/-- Definitional expansion of `doubleLayerBoundaryHHalfOp`. -/
theorem doubleLayerBoundaryHHalfOp_def {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    doubleLayerBoundaryHHalfOp hL hT = (-(1 / 2 : ℝ)) • offDiagShiftHHalfOp hL hT := by
  rfl

@[simp]
theorem doubleLayerBoundaryHHalfOp_fst {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) :
    WithLp.fst (doubleLayerBoundaryHHalfOp hL hT g) =
      (-(1 / 2 : ℝ)) • shiftDelayHHalfLeftCLM hL hT (WithLp.snd g) := by
  rw [doubleLayerBoundaryHHalfOp_def]
  change (-(1 / 2 : ℝ)) • WithLp.fst (offDiagShiftHHalfOp hL hT g) = _
  rw [offDiagShiftHHalfOp_fst]

@[simp]
theorem doubleLayerBoundaryHHalfOp_snd {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) :
    WithLp.snd (doubleLayerBoundaryHHalfOp hL hT g) =
      (-(1 / 2 : ℝ)) • shiftDelayHHalfLeftCLM hL hT (WithLp.fst g) := by
  rw [doubleLayerBoundaryHHalfOp_def]
  change (-(1 / 2 : ℝ)) • WithLp.snd (offDiagShiftHHalfOp hL hT g) = _
  rw [offDiagShiftHHalfOp_snd]

/-- Compatibility of `doubleLayerBoundaryHHalfOp` with `doubleLayerBoundaryOp` on
`L^2(\Sigma)`. -/
@[simp]
theorem hhalfLeftZeroSigmaCoeL2_doubleLayerBoundaryHHalfOp {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) :
    hhalfLeftZeroSigmaCoeL2 hT (doubleLayerBoundaryHHalfOp hL hT g) =
      doubleLayerBoundaryOp hL hT (hhalfLeftZeroSigmaCoeL2 hT g) := by
  apply WithLp.ofLp_injective (p := 2)
  refine Prod.ext ?_ ?_
  · change WithLp.fst (hhalfLeftZeroSigmaCoeL2 hT (doubleLayerBoundaryHHalfOp hL hT g)) =
      WithLp.fst (doubleLayerBoundaryOp hL hT (hhalfLeftZeroSigmaCoeL2 hT g))
    rw [hhalfLeftZeroSigmaCoeL2_fst, doubleLayerBoundaryHHalfOp_fst, doubleLayerBoundaryOp_fst,
      hhalfLeftZeroSigmaCoeL2_snd]
    change (-(1 / 2 : ℝ)) • (shiftDelayHHalfLeftCLM hL hT (WithLp.snd g)).val = _
    rw [shiftDelayHHalfLeftCLM_val]
  · change WithLp.snd (hhalfLeftZeroSigmaCoeL2 hT (doubleLayerBoundaryHHalfOp hL hT g)) =
      WithLp.snd (doubleLayerBoundaryOp hL hT (hhalfLeftZeroSigmaCoeL2 hT g))
    rw [hhalfLeftZeroSigmaCoeL2_snd, doubleLayerBoundaryHHalfOp_snd, doubleLayerBoundaryOp_snd,
      hhalfLeftZeroSigmaCoeL2_fst]
    change (-(1 / 2 : ℝ)) • (shiftDelayHHalfLeftCLM hL hT (WithLp.fst g)).val = _
    rw [shiftDelayHHalfLeftCLM_val]

private lemma norm_offDiagShiftHHalfOp_apply_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (u : HHalfLeftZeroSigma hT) : ‖offDiagShiftHHalfOp hL hT u‖ ≤ ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have h1 : ‖shiftDelayHHalfLeftCLM hL hT (WithLp.snd u)‖ ≤ ‖WithLp.snd u‖ :=
    ((shiftDelayHHalfLeftCLM hL hT).le_opNorm _).trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (norm_shiftDelayHHalfLeftCLM_le_one hL hT) (norm_nonneg _))
  have h2 : ‖shiftDelayHHalfLeftCLM hL hT (WithLp.fst u)‖ ≤ ‖WithLp.fst u‖ :=
    ((shiftDelayHHalfLeftCLM hL hT).le_opNorm _).trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (norm_shiftDelayHHalfLeftCLM_le_one hL hT) (norm_nonneg _))
  change ‖WithLp.fst (offDiagShiftHHalfOp hL hT u)‖ ^ 2 +
      ‖WithLp.snd (offDiagShiftHHalfOp hL hT u)‖ ^ 2 ≤
    ‖WithLp.fst u‖ ^ 2 + ‖WithLp.snd u‖ ^ 2
  rw [offDiagShiftHHalfOp_fst, offDiagShiftHHalfOp_snd, add_comm (‖WithLp.fst u‖ ^ 2)]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)

/-- Contractive norm bound `‖K g‖_{H^{1/2}_{0,}(\Sigma)} \le \frac{1}{2}
‖g‖_{H^{1/2}_{0,}(\Sigma)}`. -/
theorem norm_doubleLayerBoundaryHHalfOp_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) : ‖doubleLayerBoundaryHHalfOp hL hT g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := by
  rw [doubleLayerBoundaryHHalfOp_def, FunLike.coe_smul, Pi.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_offDiagShiftHHalfOp_apply_le hL hT g) (by positivity)

/-- Direct boundary operator `\frac{1}{2} I + K : H^{1/2}_{0,}(\Sigma) \to_L
H^{1/2}_{0,}(\Sigma)`. -/
def halfAddDoubleLayerHHalfOp {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    HHalfLeftZeroSigma hT →L[ℝ] HHalfLeftZeroSigma hT :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (HHalfLeftZeroSigma hT) +
    doubleLayerBoundaryHHalfOp hL hT

/-- Definitional expansion of `halfAddDoubleLayerHHalfOp`. -/
theorem halfAddDoubleLayerHHalfOp_def {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    halfAddDoubleLayerHHalfOp hL hT =
      (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (HHalfLeftZeroSigma hT) +
        doubleLayerBoundaryHHalfOp hL hT := by
  rfl

/-- Compatibility of `halfAddDoubleLayerHHalfOp` with `halfAddDoubleLayerL2Op` on
`L^2(\Sigma)`. -/
@[simp]
theorem hhalfLeftZeroSigmaCoeL2_halfAddDoubleLayerHHalfOp {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) :
    hhalfLeftZeroSigmaCoeL2 hT (halfAddDoubleLayerHHalfOp hL hT g) =
      halfAddDoubleLayerL2Op hL hT (hhalfLeftZeroSigmaCoeL2 hT g) := by
  rw [halfAddDoubleLayerHHalfOp_def, halfAddDoubleLayerL2Op_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul,
    hhalfLeftZeroSigmaCoeL2_doubleLayerBoundaryHHalfOp]

/-- Non-expansive bound `‖(\frac{1}{2} I + K) g‖_{H^{1/2}_{0,}(\Sigma)} \le
‖g‖_{H^{1/2}_{0,}(\Sigma)}`. -/
theorem norm_halfAddDoubleLayerHHalfOp_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (g : HHalfLeftZeroSigma hT) : ‖halfAddDoubleLayerHHalfOp hL hT g‖ ≤ ‖g‖ := by
  rw [halfAddDoubleLayerHHalfOp_def, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.id_apply]
  have h1 : ‖(1 / 2 : ℝ) • g‖ = (1 / 2 : ℝ) * ‖g‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 := norm_doubleLayerBoundaryHHalfOp_le hL hT g
  calc ‖(1 / 2 : ℝ) • g + doubleLayerBoundaryHHalfOp hL hT g‖
      ≤ ‖(1 / 2 : ℝ) • g‖ + ‖doubleLayerBoundaryHHalfOp hL hT g‖ := norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * ‖g‖ + (1 / 2 : ℝ) * ‖g‖ := add_le_add h1.le h2
    _ = ‖g‖ := by ring

/-- Lifting a `C^1` function on `ℝ` vanishing at `0` into `H^1_{0,}(0, T)`. -/
def h1LeftZeroOfContDiff {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) : H1LeftZero hT where
  val := (memLp_continuousOn_Ioo (T := T) hf.continuous.continuousOn).toLp f
  derivVal :=
    (memLp_continuousOn_Ioo (T := T) (hf.continuous_deriv le_rfl).continuousOn).toLp (deriv f)
  val_eq := by
    let mf : MemLp f 2 (volume.restrict (Set.Ioo 0 T)) :=
      memLp_continuousOn_Ioo (T := T) hf.continuous.continuousOn
    let mdf : MemLp (deriv f) 2 (volume.restrict (Set.Ioo 0 T)) :=
      memLp_continuousOn_Ioo (T := T) (hf.continuous_deriv le_rfl).continuousOn
    apply Lp.ext
    filter_upwards [mf.coeFn_toLp, coeFn_volterraL2 hT (mdf.toLp (deriv f)),
      ae_restrict_mem measurableSet_Ioo] with t htf htv ht_mem
    have hdf : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt f (deriv f s) s := fun s _ ↦
      (hf.differentiable one_ne_zero s).hasDerivAt
    have hint : IntervalIntegrable (deriv f) volume 0 t :=
      (hf.continuous_deriv le_rfl).intervalIntegrable 0 t
    have hftc : ∫ s in (0 : ℝ)..t, deriv f s = f t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdf hint, hf0, sub_zero]
    have hcongr : ∫ s in (0 : ℝ)..t, (mdf.toLp (deriv f) : ℝ → ℝ) s =
        ∫ s in (0 : ℝ)..t, deriv f s := by
      rw [intervalIntegral.integral_of_le ht_mem.1.le, intervalIntegral.integral_of_le ht_mem.1.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact integral_congr_ae (ae_mono (Measure.restrict_mono
        (show Set.Ioo 0 t ⊆ Set.Ioo 0 T from fun _ hs ↦ ⟨hs.1, hs.2.trans ht_mem.2⟩)
        le_rfl) mdf.coeFn_toLp)
    exact htf.trans (hftc.symm.trans (hcongr.symm.trans htv.symm))

/-- Almost-everywhere value identification for `h1LeftZeroOfContDiff`. -/
theorem h1LeftZeroOfContDiff_val_ae {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) :
    ((h1LeftZeroOfContDiff hT hf hf0).val : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)] f := by
  dsimp only [h1LeftZeroOfContDiff]
  exact MemLp.coeFn_toLp (memLp_continuousOn_Ioo (T := T) hf.continuous.continuousOn)

/-- Almost-everywhere derivative identification for `h1LeftZeroOfContDiff`. -/
theorem h1LeftZeroOfContDiff_derivVal_ae {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) :
    ((h1LeftZeroOfContDiff hT hf hf0).derivVal : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      deriv f := by
  dsimp only [h1LeftZeroOfContDiff]
  exact MemLp.coeFn_toLp (memLp_continuousOn_Ioo (T := T) (hf.continuous_deriv le_rfl).continuousOn)

/-- Continuous representative of `h1LeftZeroOfContDiff` agrees with `f` on `[0, T]`. -/
theorem h1LeftZeroOfContDiff_contRep {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (h1LeftZeroOfContDiff hT hf hf0).contRep t = f t := by
  have hae : (h1LeftZeroOfContDiff hT hf hf0).contRep =ᵐ[volume.restrict (Set.Ioo 0 T)] f :=
    (h1LeftZeroOfContDiff hT hf hf0).contRep_ae_eq.trans (h1LeftZeroOfContDiff_val_ae hT hf hf0)
  have hsub : Set.EqOn (h1LeftZeroOfContDiff hT hf hf0).contRep f (Set.Ioo 0 T) :=
    Measure.eqOn_Ioo_of_ae_eq volume hae
      ((H1LeftZero.continuousOn_contRep _).mono Set.Ioo_subset_Icc_self)
      (hf.continuous.continuousOn.mono Set.Ioo_subset_Icc_self)
  exact hsub.of_subset_closure (H1LeftZero.continuousOn_contRep _) hf.continuous.continuousOn
    Set.Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne]) ht

/-- **Variational direct boundary integral equation (``, ``)**:
for any `C^2` solution `u` of `u_{tt} - u_{xx} = 0` on `(0, L) \times (0, T)` with zero initial
data, the boundary trace `w \in L^2(\Sigma) \subset [H^{1/2}_{,0}(\Sigma)]'` is the unique
variational solution for the direct right-hand side `(\frac{1}{2} I + K) g` with
`g \in H^1_{0,}(\Sigma) \hookrightarrow H^{1/2}_{0,}(\Sigma)`. -/
theorem directBIE_hhalf_of_wave_eq {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hwave : ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
      deriv (deriv (fun τ ↦ u x τ)) t - deriv (deriv (fun ξ ↦ u ξ t)) x = 0)
    (hu0 : ∀ x ∈ Set.Ioo 0 L, u x 0 = 0)
    (hut0 : ∀ x ∈ Set.Ioo 0 L, deriv (fun τ ↦ u x τ) 0 = 0) :
    let w₀_fn : ℝ → ℝ := fun s ↦ -deriv (fun ξ ↦ u ξ s) 0
    let wL_fn : ℝ → ℝ := fun s ↦ deriv (fun ξ ↦ u ξ s) L
    let g₀_fn : ℝ → ℝ := fun s ↦ u 0 s
    let gL_fn : ℝ → ℝ := fun s ↦ u L s
    let w : L2Sigma T := WithLp.toLp 2
      ((memLp_continuousOn_Ioo ((contDiff_partial_fst hu).continuous.comp
        (continuous_const.prodMk continuous_id)).neg.continuousOn).toLp w₀_fn,
       (memLp_continuousOn_Ioo ((contDiff_partial_fst hu).continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn).toLp wL_fn)
    have hg₀_cd : ContDiff ℝ 1 g₀_fn :=
      (hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)
    have hgL_cd : ContDiff ℝ 1 gL_fn :=
      (hu.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)
    have hcu0 : Continuous (fun y : ℝ ↦ u y 0) :=
      hu.continuous.comp (continuous_id.prodMk continuous_const)
    have hcl : closure (Set.Ioo 0 L) = Set.Icc 0 L := closure_Ioo hL.ne
    have hg₀0 : g₀_fn 0 = 0 := (hcl ▸ Set.EqOn.closure hu0 hcu0 continuous_const) ⟨le_rfl, hL.le⟩
    have hgL0 : gL_fn 0 = 0 := (hcl ▸ Set.EqOn.closure hu0 hcu0 continuous_const) ⟨hL.le, le_rfl⟩
    let g_h1 : H1LeftZeroSigma hT := WithLp.toLp 2
      (h1LeftZeroOfContDiff hT hg₀_cd hg₀0, h1LeftZeroOfContDiff hT hgL_cd hgL0)
    let g_half : HHalfLeftZeroSigma hT := h1LeftZeroSigmaToHHalf hT g_h1
    variationalSolution hL hT (halfAddDoubleLayerHHalfOp hL hT g_half) =
      l2ToHHalfRightZeroSigmaDual hT w := by
  intro w₀_fn wL_fn g₀_fn gL_fn w hg₀_cd hgL_cd hcu0 hcl hg₀0 hgL0 g_h1 g_half
  have hg_coe : hhalfLeftZeroSigmaCoeL2 hT g_half = WithLp.toLp 2
      ((memLp_continuousOn_Ioo hg₀_cd.continuous.continuousOn).toLp g₀_fn,
       (memLp_continuousOn_Ioo hgL_cd.continuous.continuousOn).toLp gL_fn) := by
    apply WithLp.ofLp_injective (p := 2)
    refine Prod.ext ?_ ?_
    · change WithLp.fst (hhalfLeftZeroSigmaCoeL2 hT g_half) = _
      rw [hhalfLeftZeroSigmaCoeL2_fst]
      dsimp only [g_half, g_h1]
      rw [h1LeftZeroSigmaToHHalf_fst, h1LeftZeroToHHalf_val]
      exact Lp.ext ((h1LeftZeroOfContDiff_val_ae hT hg₀_cd hg₀0).trans
        (MemLp.coeFn_toLp (memLp_continuousOn_Ioo (T := T) hg₀_cd.continuous.continuousOn)).symm)
    · change WithLp.snd (hhalfLeftZeroSigmaCoeL2 hT g_half) = _
      rw [hhalfLeftZeroSigmaCoeL2_snd]
      dsimp only [g_half, g_h1]
      rw [h1LeftZeroSigmaToHHalf_snd, h1LeftZeroToHHalf_val]
      exact Lp.ext ((h1LeftZeroOfContDiff_val_ae hT hgL_cd hgL0).trans
        (MemLp.coeFn_toLp (memLp_continuousOn_Ioo (T := T) hgL_cd.continuous.continuousOn)).symm)
  have hbie : singleLayerL2Op hL hT w =
      halfAddDoubleLayerL2Op hL hT (hhalfLeftZeroSigmaCoeL2 hT g_half) := by
    rw [hg_coe]
    exact directBIE_of_wave_eq hL hT hu hwave hu0 hut0
  have heq : singleLayerEnergyCLE hL hT (l2ToHHalfRightZeroSigmaDual hT w) =
      halfAddDoubleLayerHHalfOp hL hT g_half := by
    apply hhalfLeftZeroSigmaCoeL2_injective hT
    rw [hhalfLeftZeroSigmaCoeL2_halfAddDoubleLayerHHalfOp, ← hbie]
    apply WithLp.ofLp_injective (p := 2)
    refine Prod.ext ?_ ?_
    · change WithLp.fst (hhalfLeftZeroSigmaCoeL2 hT
          (singleLayerEnergyCLE hL hT (l2ToHHalfRightZeroSigmaDual hT w))) = _
      rw [hhalfLeftZeroSigmaCoeL2_fst, singleLayerEnergyCLE_l2_fst_val]
      rfl
    · change WithLp.snd (hhalfLeftZeroSigmaCoeL2 hT
          (singleLayerEnergyCLE hL hT (l2ToHHalfRightZeroSigmaDual hT w))) = _
      rw [hhalfLeftZeroSigmaCoeL2_snd, singleLayerEnergyCLE_l2_snd_val]
      rfl
  rw [variationalSolution_eq_singleLayerEnergyCLE_symm, ← heq,
    (singleLayerEnergyCLE hL hT).symm_apply_apply]

end DirectBIEEnergy

/-! ### 3. Piecewise-Linear Projection `Q_h` and Direct Galerkin BEM (``) -/

section DirectGalerkinBEM

/-- Continuous canonical inclusion `H^1_{0,}(\Sigma) \hookrightarrow L^2(\Sigma)`. -/
def h1LeftZeroSigmaCoeL2 {T : ℝ} (hT : 0 < T) : H1LeftZeroSigma hT →L[ℝ] L2Sigma T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval T) (L2Interval T)).symm.toContinuousLinearMap
    ∘L (H1LeftZero.coeL2.prodMap H1LeftZero.coeL2) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ (H1LeftZero hT) (H1LeftZero hT)).toContinuousLinearMap

@[simp]
theorem h1LeftZeroSigmaCoeL2_fst {T : ℝ} (hT : 0 < T) (u : H1LeftZeroSigma hT) :
    WithLp.fst (h1LeftZeroSigmaCoeL2 hT u) = (WithLp.fst u).val := by
  dsimp only [h1LeftZeroSigmaCoeL2]
  simp [H1LeftZero.coeL2_apply]

@[simp]
theorem h1LeftZeroSigmaCoeL2_snd {T : ℝ} (hT : 0 < T) (u : H1LeftZeroSigma hT) :
    WithLp.snd (h1LeftZeroSigmaCoeL2 hT u) = (WithLp.snd u).val := by
  dsimp only [h1LeftZeroSigmaCoeL2]
  simp [H1LeftZero.coeL2_apply]

/-- Product piecewise-linear continuous left-zero space `S_h^1(\Sigma) \subset
H^1_{0,}(\Sigma)`. -/
def piecewiseLinLeftZeroSigmaSubmoduleH1 {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) :
    Submodule ℝ (H1LeftZeroSigma hT) where
  carrier := {u | WithLp.fst u ∈ piecewiseLinLeftZeroSubmoduleH1 hT M₀ ∧
    WithLp.snd u ∈ piecewiseLinLeftZeroSubmoduleH1 hT ML}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2⟩

/-- Componentwise `L^2(\Sigma)`-orthogonal projection `Q_h : L^2(\Sigma) \to_L S_h^1(\Sigma)`
into `H^1_{0,}(\Sigma)`. -/
def l2ProjPiecewiseLinSigmaH1 {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) :
    L2Sigma T →L[ℝ] H1LeftZeroSigma hT :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (H1LeftZero hT)
      (H1LeftZero hT)).symm.toContinuousLinearMap ∘L
    ((l2ProjPiecewiseLin hT M₀).prodMap (l2ProjPiecewiseLin hT ML)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval T) (L2Interval T)).toContinuousLinearMap

@[simp]
theorem l2ProjPiecewiseLinSigmaH1_fst {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T) :
    WithLp.fst (l2ProjPiecewiseLinSigmaH1 hT M₀ ML g) =
      l2ProjPiecewiseLin hT M₀ (WithLp.fst g) := by
  rfl

@[simp]
theorem l2ProjPiecewiseLinSigmaH1_snd {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T) :
    WithLp.snd (l2ProjPiecewiseLinSigmaH1 hT M₀ ML g) =
      l2ProjPiecewiseLin hT ML (WithLp.snd g) := by
  rfl

/-- `l2ProjPiecewiseLinSigmaH1` maps into `S_h^1(\Sigma)`. -/
theorem l2ProjPiecewiseLinSigmaH1_mem {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T) :
    l2ProjPiecewiseLinSigmaH1 hT M₀ ML g ∈ piecewiseLinLeftZeroSigmaSubmoduleH1 hT M₀ ML :=
  ⟨l2ProjPiecewiseLin_mem hT M₀ _, l2ProjPiecewiseLin_mem hT ML _⟩

/-- Homogeneous initial conditions `(Q_h g)_0(0) = 0` and `(Q_h g)_L(0) = 0`. -/
theorem l2ProjPiecewiseLinSigmaH1_contRep_zero {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T) :
    (WithLp.fst (l2ProjPiecewiseLinSigmaH1 hT M₀ ML g)).contRep 0 = 0 ∧
      (WithLp.snd (l2ProjPiecewiseLinSigmaH1 hT M₀ ML g)).contRep 0 = 0 :=
  ⟨l2ProjPiecewiseLin_contRep_zero hT M₀ _, l2ProjPiecewiseLin_contRep_zero hT ML _⟩

/-- Projection identity `Q_h g_h = g_h` for `g_h \in S_h^1(\Sigma)`. -/
theorem l2ProjPiecewiseLinSigmaH1_eq_self {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) {g_h : H1LeftZeroSigma hT}
    (hg : g_h ∈ piecewiseLinLeftZeroSigmaSubmoduleH1 hT M₀ ML) :
    l2ProjPiecewiseLinSigmaH1 hT M₀ ML (h1LeftZeroSigmaCoeL2 hT g_h) = g_h := by
  apply WithLp.ofLp_injective (p := 2)
  refine Prod.ext ?_ ?_
  · change WithLp.fst (l2ProjPiecewiseLinSigmaH1 hT M₀ ML (h1LeftZeroSigmaCoeL2 hT g_h)) = _
    rw [l2ProjPiecewiseLinSigmaH1_fst, h1LeftZeroSigmaCoeL2_fst]
    exact l2ProjPiecewiseLin_eq_self hT M₀ hg.1
  · change WithLp.snd (l2ProjPiecewiseLinSigmaH1 hT M₀ ML (h1LeftZeroSigmaCoeL2 hT g_h)) = _
    rw [l2ProjPiecewiseLinSigmaH1_snd, h1LeftZeroSigmaCoeL2_snd]
    exact l2ProjPiecewiseLin_eq_self hT ML hg.2

/-- `L^2(\Sigma)`-orthogonality of `g - Q_h g` to `S_h^1(\Sigma)`. -/
theorem inner_sub_l2ProjPiecewiseLinSigma {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T)
    {v_h : H1LeftZeroSigma hT} (hv : v_h ∈ piecewiseLinLeftZeroSigmaSubmoduleH1 hT M₀ ML) :
    ⟪g - h1LeftZeroSigmaCoeL2 hT (l2ProjPiecewiseLinSigmaH1 hT M₀ ML g),
      h1LeftZeroSigmaCoeL2 hT v_h⟫_ℝ = 0 := by
  rw [inner_l2Sigma]
  change ⟪WithLp.fst g -
        WithLp.fst (h1LeftZeroSigmaCoeL2 hT (l2ProjPiecewiseLinSigmaH1 hT M₀ ML g)),
      WithLp.fst (h1LeftZeroSigmaCoeL2 hT v_h)⟫_ℝ +
    ⟪WithLp.snd g - WithLp.snd (h1LeftZeroSigmaCoeL2 hT (l2ProjPiecewiseLinSigmaH1 hT M₀ ML g)),
      WithLp.snd (h1LeftZeroSigmaCoeL2 hT v_h)⟫_ℝ = 0
  rw [h1LeftZeroSigmaCoeL2_fst, h1LeftZeroSigmaCoeL2_snd, h1LeftZeroSigmaCoeL2_fst,
    h1LeftZeroSigmaCoeL2_snd, l2ProjPiecewiseLinSigmaH1_fst, l2ProjPiecewiseLinSigmaH1_snd,
    inner_sub_l2ProjPiecewiseLin hT M₀ _ _ hv.1,
    inner_sub_l2ProjPiecewiseLin hT ML _ _ hv.2, add_zero]

/-- Componentwise `L^2(\Sigma)`-orthogonal projection `Q_h` composed with the continuous embedding
`H^1_{0,}(\Sigma) \hookrightarrow H^{1/2}_{0,}(\Sigma)`. -/
def l2ProjPiecewiseLinSigmaHHalf {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) :
    L2Sigma T →L[ℝ] HHalfLeftZeroSigma hT :=
  (h1LeftZeroSigmaToHHalf hT).comp (l2ProjPiecewiseLinSigmaH1 hT M₀ ML)

@[simp]
theorem l2ProjPiecewiseLinSigmaHHalf_fst_val {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T) :
    (WithLp.fst (l2ProjPiecewiseLinSigmaHHalf hT M₀ ML g)).val =
      (l2ProjPiecewiseLin hT M₀ (WithLp.fst g)).val := by
  dsimp only [l2ProjPiecewiseLinSigmaHHalf]
  rw [ContinuousLinearMap.comp_apply, h1LeftZeroSigmaToHHalf_fst, h1LeftZeroToHHalf_val,
    l2ProjPiecewiseLinSigmaH1_fst]

@[simp]
theorem l2ProjPiecewiseLinSigmaHHalf_snd_val {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T) :
    (WithLp.snd (l2ProjPiecewiseLinSigmaHHalf hT M₀ ML g)).val =
      (l2ProjPiecewiseLin hT ML (WithLp.snd g)).val := by
  dsimp only [l2ProjPiecewiseLinSigmaHHalf]
  rw [ContinuousLinearMap.comp_apply, h1LeftZeroSigmaToHHalf_snd, h1LeftZeroToHHalf_val,
    l2ProjPiecewiseLinSigmaH1_snd]

/-- Direct Galerkin BEM solution `w_h \in S_h^0(\Sigma) \subset [H^{1/2}_{,0}(\Sigma)]'`
for `` with RHS projection `Q_h g`. -/
def directGalerkinBEMSolution {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T) :
    piecewiseConstSpaceSigma hT M₀ ML :=
  galerkinBEMSolution hL hT (piecewiseConstSpaceSigma hT M₀ ML)
    (halfAddDoubleLayerHHalfOp hL hT (l2ProjPiecewiseLinSigmaHHalf hT M₀ ML g))

/-- Extracted `L^2(\Sigma)` representative `w_h \in S_h^0(\Sigma)` of the direct Galerkin BEM
solution (``). -/
def directGalerkinBEMSolutionL2 {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T) : L2Sigma T :=
  galerkinBEMSolutionL2 hL hT M₀ ML
    (halfAddDoubleLayerHHalfOp hL hT (l2ProjPiecewiseLinSigmaHHalf hT M₀ ML g))

/-- Membership of `directGalerkinBEMSolutionL2` in `S_h^0(\Sigma) \subset L^2(\Sigma)`. -/
theorem directGalerkinBEMSolutionL2_mem {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T) :
    directGalerkinBEMSolutionL2 hL hT M₀ ML g ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML :=
  galerkinBEMSolutionL2_mem hL hT M₀ ML _

/-- Canonical dual embedding of `directGalerkinBEMSolutionL2` equals `directGalerkinBEMSolution`. -/
@[simp]
theorem l2ToHHalfRightZeroSigmaDual_directGalerkinBEMSolutionL2 {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) {N₀ NL : ℕ} (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL)
    (g : L2Sigma T) :
    l2ToHHalfRightZeroSigmaDual hT (directGalerkinBEMSolutionL2 hL hT M₀ ML g) =
      (directGalerkinBEMSolution hL hT M₀ ML g : StrongDual ℝ (HHalfRightZeroSigma hT)) :=
  l2ToHHalfRightZeroSigmaDual_galerkinBEMSolutionL2 hL hT M₀ ML _

/-- **Unique solvability of the direct Galerkin BEM (``, lines 1005–1008)**:
there exists a unique `w_h \in S_h^0(\Sigma)` satisfying
`\langle v_h, \mathcal{H}_T V w_h \rangle_{L^2(\Sigma)} =
\langle v_h, \mathcal{H}_T (\frac{1}{2} I + K) Q_h g \rangle_{L^2(\Sigma)}`
for all `v_h \in S_h^0(\Sigma)`. -/
theorem existsUnique_directGalerkinBEM_l2 {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T) :
    ∃! w_h ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML,
      ∀ v_h ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML,
        ⟪v_h, modifiedHilbertL2Sigma hT (singleLayerL2Op hL hT w_h)⟫_ℝ =
          ⟪v_h, modifiedHilbertL2Sigma hT
            (halfAddDoubleLayerL2Op hL hT
              (hhalfLeftZeroSigmaCoeL2 hT (l2ProjPiecewiseLinSigmaHHalf hT M₀ ML g)))⟫_ℝ := by
  let rhs := halfAddDoubleLayerHHalfOp hL hT (l2ProjPiecewiseLinSigmaHHalf hT M₀ ML g)
  have hiff : ∀ w_h v_h : L2Sigma T,
      modifiedHilbertForm hL hT (l2ToHHalfRightZeroSigmaDual hT w_h)
          (l2ToHHalfRightZeroSigmaDual hT v_h) =
        l2ToHHalfRightZeroSigmaDual hT v_h (modifiedHilbertHHalf hT rhs) ↔
      ⟪v_h, modifiedHilbertL2Sigma hT (singleLayerL2Op hL hT w_h)⟫_ℝ =
        ⟪v_h, modifiedHilbertL2Sigma hT
          (halfAddDoubleLayerL2Op hL hT
            (hhalfLeftZeroSigmaCoeL2 hT (l2ProjPiecewiseLinSigmaHHalf hT M₀ ML g)))⟫_ℝ := by
    intro w_h v_h
    rw [modifiedHilbertForm_l2_eq_inner hL hT w_h v_h,
      l2ToHHalfRightZeroSigmaDual_modifiedHilbertHHalf hT v_h rhs,
      hhalfLeftZeroSigmaCoeL2_halfAddDoubleLayerHHalfOp]
  refine ⟨directGalerkinBEMSolutionL2 hL hT M₀ ML g,
    ⟨directGalerkinBEMSolutionL2_mem hL hT M₀ ML g, fun v_h hv_h ↦ ?_⟩,
    fun w_h ⟨hw_mem, hw_eq⟩ ↦ ?_⟩
  · refine (hiff _ v_h).mp ?_
    rw [l2ToHHalfRightZeroSigmaDual_directGalerkinBEMSolutionL2]
    exact apply_galerkinBEMSolution_eq hL hT (piecewiseConstSpaceSigma hT M₀ ML) rhs
      ((l2ToHHalfRightZeroSigmaDual_mem_piecewiseConstSpaceSigma_iff hT M₀ ML v_h).mpr hv_h)
  · apply l2ToHHalfRightZeroSigmaDual_injective hT
    rw [l2ToHHalfRightZeroSigmaDual_directGalerkinBEMSolutionL2]
    refine congr_arg Subtype.val (eq_galerkinBEMSolution hL hT (piecewiseConstSpaceSigma hT M₀ ML)
      rhs (w_h := ⟨l2ToHHalfRightZeroSigmaDual hT w_h,
        (l2ToHHalfRightZeroSigmaDual_mem_piecewiseConstSpaceSigma_iff hT M₀ ML w_h).mpr hw_mem⟩)
      fun d hd ↦ ?_)
    have hd_l2 : d ∈ (piecewiseConstSubmoduleSigmaL2 hT M₀ ML).map
        (l2ToHHalfRightZeroSigmaDual hT).toLinearMap := by
      rwa [← piecewiseConstSpaceSigma_eq_map hT M₀ ML]
    rcases hd_l2 with ⟨v_h, hv_h, rfl⟩
    exact (hiff w_h v_h).mpr (hw_eq v_h hv_h)

/-- Energy-norm and `L^2(\Sigma)` perturbation estimate comparing `directGalerkinBEMSolutionL2`
(with projected RHS `Q_h g`) against the exact-RHS Galerkin solution (without `Q_h`). -/
theorem norm_sub_directGalerkinBEM_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) {c_qu : ℝ}
    (hq : IsQuasiUniformSigmaMesh hT M₀ ML c_qu) (g : HHalfLeftZeroSigma hT) :
    let w_dir : L2Sigma T := directGalerkinBEMSolutionL2 hL hT M₀ ML (hhalfLeftZeroSigmaCoeL2 hT g)
    let w_ex : L2Sigma T := galerkinBEMSolutionL2 hL hT M₀ ML (halfAddDoubleLayerHHalfOp hL hT g)
    let α : ℝ := Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2
    let h : ℝ := max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT))
    ‖l2ToHHalfRightZeroSigmaDual hT (w_dir - w_ex)‖ ≤
      α⁻¹ * ‖l2ProjPiecewiseLinSigmaHHalf hT M₀ ML (hhalfLeftZeroSigmaCoeL2 hT g) - g‖ ∧
    ‖w_dir - w_ex‖ ≤
      Real.sqrt (8 / c_qu) * h ^ (-(1 / 2 : ℝ)) * α⁻¹ *
        ‖l2ProjPiecewiseLinSigmaHHalf hT M₀ ML (hhalfLeftZeroSigmaCoeL2 hT g) - g‖ := by
  intro w_dir w_ex α h
  let g_q := l2ProjPiecewiseLinSigmaHHalf hT M₀ ML (hhalfLeftZeroSigmaCoeL2 hT g)
  let d : StrongDual ℝ (HHalfRightZeroSigma hT) := l2ToHHalfRightZeroSigmaDual hT (w_dir - w_ex)
  have hd_mem : d ∈ piecewiseConstSpaceSigma hT M₀ ML := by
    rw [l2ToHHalfRightZeroSigmaDual_mem_piecewiseConstSpaceSigma_iff]
    exact Submodule.sub_mem _ (directGalerkinBEMSolutionL2_mem hL hT M₀ ML _)
      (galerkinBEMSolutionL2_mem hL hT M₀ ML _)
  have h1 : modifiedHilbertForm hL hT (l2ToHHalfRightZeroSigmaDual hT w_dir) d =
      d (modifiedHilbertHHalf hT (halfAddDoubleLayerHHalfOp hL hT g_q)) := by
    rw [l2ToHHalfRightZeroSigmaDual_directGalerkinBEMSolutionL2]
    exact apply_galerkinBEMSolution_eq hL hT (piecewiseConstSpaceSigma hT M₀ ML) _ hd_mem
  have h2 : modifiedHilbertForm hL hT (l2ToHHalfRightZeroSigmaDual hT w_ex) d =
      d (modifiedHilbertHHalf hT (halfAddDoubleLayerHHalfOp hL hT g)) := by
    rw [l2ToHHalfRightZeroSigmaDual_galerkinBEMSolutionL2]
    exact apply_galerkinBEMSolution_eq hL hT (piecewiseConstSpaceSigma hT M₀ ML) _ hd_mem
  have hform : modifiedHilbertForm hL hT d d =
      d (modifiedHilbertHHalf hT (halfAddDoubleLayerHHalfOp hL hT (g_q - g))) := by
    calc modifiedHilbertForm hL hT d d
        = modifiedHilbertForm hL hT
            (l2ToHHalfRightZeroSigmaDual hT w_dir - l2ToHHalfRightZeroSigmaDual hT w_ex) d := by
          simp only [d, map_sub]
      _ = modifiedHilbertForm hL hT (l2ToHHalfRightZeroSigmaDual hT w_dir) d -
            modifiedHilbertForm hL hT (l2ToHHalfRightZeroSigmaDual hT w_ex) d := by
          rw [map_sub, FunLike.coe_sub, Pi.sub_apply]
      _ = d (modifiedHilbertHHalf hT (halfAddDoubleLayerHHalfOp hL hT g_q)) -
            d (modifiedHilbertHHalf hT (halfAddDoubleLayerHHalfOp hL hT g)) := by
          rw [h1, h2]
      _ = d (modifiedHilbertHHalf hT (halfAddDoubleLayerHHalfOp hL hT (g_q - g))) := by
          rw [← map_sub, ← map_sub, ← map_sub]
  have hα : 0 < α := sin_sq_aimi_pos hL hT
  have hcoer : α * ‖d‖ ^ 2 ≤ ‖d‖ * ‖g_q - g‖ := by
    calc α * ‖d‖ ^ 2 ≤ modifiedHilbertForm hL hT d d := ellipticity_hv_unconditional hL hT d
      _ = d (modifiedHilbertHHalf hT (halfAddDoubleLayerHHalfOp hL hT (g_q - g))) := hform
      _ ≤ |d (modifiedHilbertHHalf hT (halfAddDoubleLayerHHalfOp hL hT (g_q - g)))| :=
          le_abs_self _
      _ ≤ ‖d‖ * ‖modifiedHilbertHHalf hT (halfAddDoubleLayerHHalfOp hL hT (g_q - g))‖ :=
          (Real.norm_eq_abs _).symm.trans_le (d.le_opNorm _)
      _ = ‖d‖ * ‖halfAddDoubleLayerHHalfOp hL hT (g_q - g)‖ := by
          rw [(modifiedHilbertHHalf hT).norm_map]
      _ ≤ ‖d‖ * ‖g_q - g‖ :=
          mul_le_mul_of_nonneg_left (norm_halfAddDoubleLayerHHalfOp_le hL hT (g_q - g))
            (norm_nonneg d)
  have hdual : ‖d‖ ≤ α⁻¹ * ‖g_q - g‖ := by
    by_cases hd0 : d = 0
    · rw [hd0, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg _)
    · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      have hmul : α * ‖d‖ ≤ ‖g_q - g‖ := by
        nlinarith [sq_nonneg ‖d‖]
      exact (le_inv_mul_iff₀ hα).mpr (by linarith)
  refine ⟨hdual, ?_⟩
  have hdiff_mem : w_dir - w_ex ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML :=
    Submodule.sub_mem _ (directGalerkinBEMSolutionL2_mem hL hT M₀ ML _)
      (galerkinBEMSolutionL2_mem hL hT M₀ ML _)
  have hinv := inverse_ineq_piecewiseConstSubmoduleSigmaL2 hT M₀ ML hq hdiff_mem
  have hc_nn : 0 ≤ Real.sqrt (8 / c_qu) * h ^ (-(1 / 2 : ℝ)) := by
    have hh : 0 < h := lt_of_lt_of_le (M₀.maxMeshSize_pos (M₀.numElem_pos hT)) (le_max_left _ _)
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hh.le _)
  calc ‖w_dir - w_ex‖ ≤ Real.sqrt (8 / c_qu) * h ^ (-(1 / 2 : ℝ)) * ‖d‖ := hinv
    _ ≤ Real.sqrt (8 / c_qu) * h ^ (-(1 / 2 : ℝ)) * (α⁻¹ * ‖g_q - g‖) :=
        mul_le_mul_of_nonneg_left hdual hc_nn
    _ = Real.sqrt (8 / c_qu) * h ^ (-(1 / 2 : ℝ)) * α⁻¹ * ‖g_q - g‖ := by ring

end DirectGalerkinBEM

/-! ### 4. Global Linear System (``) and Positive Definiteness -/

section GlobalLinearSystem

/-- Global Galerkin system matrix `V_h \in \mathbb{R}^{(N₀ + N_L) \times (N₀ + N_L)}` with
entries `(V_h)_{ij} = \langle \varphi_i, \mathcal{H}_T V \varphi_j \rangle_{L^2(\Sigma)}`
(`paper.tex:1009–1014`). -/
def galerkinSystemMatrix {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) :
    Matrix (Fin (N₀ + NL)) (Fin (N₀ + NL)) ℝ :=
  fun i j ↦
    ⟪piecewiseConstBasisSigmaL2 hT M₀ ML i,
      modifiedHilbertL2Sigma hT (singleLayerL2Op hL hT (piecewiseConstBasisSigmaL2 hT M₀ ML j))⟫_ℝ

/-- Global Galerkin right-hand side vector `\underline{g} \in \mathbb{R}^{N₀ + N_L}` with
entries `g_i = \langle \varphi_i, \mathcal{H}_T (\frac{1}{2} I + K) Q_h g \rangle_{L^2(\Sigma)}`
(`paper.tex:1009–1015`). -/
def galerkinSystemRHS {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T) :
    Fin (N₀ + NL) → ℝ :=
  fun i ↦
    ⟪piecewiseConstBasisSigmaL2 hT M₀ ML i,
      modifiedHilbertL2Sigma hT
        (halfAddDoubleLayerL2Op hL hT
          (hhalfLeftZeroSigmaCoeL2 hT (l2ProjPiecewiseLinSigmaHHalf hT M₀ ML g)))⟫_ℝ

/-- Bilinear form identity `\underline{v} \cdot (V_h \underline{w}) =
a_{\mathcal{H}_T}(w_h, v_h)` relating matrix-vector multiplication to `modifiedHilbertForm`. -/
theorem dotProduct_galerkinSystemMatrix_mulVec {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    {N₀ NL : ℕ} (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL)
    (vVec wVec : Fin (N₀ + NL) → ℝ) :
    vVec ⬝ᵥ (galerkinSystemMatrix hL hT M₀ ML).mulVec wVec =
      modifiedHilbertForm hL hT
        (l2ToHHalfRightZeroSigmaDual hT
          (∑ j : Fin (N₀ + NL), wVec j • piecewiseConstBasisSigmaL2 hT M₀ ML j))
        (l2ToHHalfRightZeroSigmaDual hT
          (∑ i : Fin (N₀ + NL), vVec i • piecewiseConstBasisSigmaL2 hT M₀ ML i)) := by
  rw [modifiedHilbertForm_l2_eq_inner hL hT, map_sum, map_sum, sum_inner]
  simp_rw [map_smul, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  simp only [dotProduct, Matrix.mulVec, galerkinSystemMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Coercive quadratic lower bound `\underline{w} \cdot (V_h \underline{w}) \ge
\sin^2(\pi / (2(n + 1))) \|w_h\|_{[H^{1/2}_{,0}(\Sigma)]'}^2`. -/
theorem galerkinSystemMatrix_quadForm_ge {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (wVec : Fin (N₀ + NL) → ℝ) :
    Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 *
        ‖l2ToHHalfRightZeroSigmaDual hT
          (∑ j : Fin (N₀ + NL), wVec j • piecewiseConstBasisSigmaL2 hT M₀ ML j)‖ ^ 2 ≤
      wVec ⬝ᵥ (galerkinSystemMatrix hL hT M₀ ML).mulVec wVec := by
  rw [dotProduct_galerkinSystemMatrix_mulVec]
  exact ellipticity_hv_unconditional hL hT _

/-- Strict positivity `\underline{w} \cdot (V_h \underline{w}) > 0` of the quadratic form for
every nonzero coefficient vector `\underline{w} \ne 0`. -/
theorem galerkinSystemMatrix_quadForm_pos {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) {wVec : Fin (N₀ + NL) → ℝ}
    (hw : wVec ≠ 0) :
    0 < wVec ⬝ᵥ (galerkinSystemMatrix hL hT M₀ ML).mulVec wVec := by
  let w_dual : StrongDual ℝ (HHalfRightZeroSigma hT) :=
    ∑ j : Fin (N₀ + NL), wVec j • piecewiseConstBasisDual hT M₀ ML j
  have hw_eq : l2ToHHalfRightZeroSigmaDual hT
      (∑ j : Fin (N₀ + NL), wVec j • piecewiseConstBasisSigmaL2 hT M₀ ML j) = w_dual := by
    simp only [w_dual, map_sum, map_smul, piecewiseConstBasisDual_def]
  have hw_ne : w_dual ≠ 0 := by
    intro h0
    apply hw
    ext j
    exact Fintype.linearIndependent_iff.mp
      (linearIndependent_piecewiseConstBasisDual hT M₀ ML) wVec (by simpa [w_dual] using h0) j
  have hpos : 0 < Real.sin (Real.pi / (2 * ((numTimeSlices T L : ℝ) + 1))) ^ 2 * ‖w_dual‖ ^ 2 :=
    mul_pos (sin_sq_aimi_pos hL hT) (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))
  exact hpos.trans_le (hw_eq ▸ galerkinSystemMatrix_quadForm_ge hL hT M₀ ML wVec)

/-- Invertibility `IsUnit V_h.det` of the global Galerkin system matrix for all `L, T > 0`. -/
theorem isUnit_galerkinSystemMatrix_det {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) :
    IsUnit (galerkinSystemMatrix hL hT M₀ ML).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := galerkinSystemMatrix_quadForm_pos hL hT M₀ ML hv_ne
  rw [hv_ker, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Unique solvability of the global linear system `V_h \underline{w} = \underline{r}` for every
right-hand side `\underline{r} \in \mathbb{R}^{N₀ + N_L}`. -/
theorem existsUnique_galerkinSystem {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (rhs : Fin (N₀ + NL) → ℝ) :
    ∃! wVec : Fin (N₀ + NL) → ℝ, (galerkinSystemMatrix hL hT M₀ ML).mulVec wVec = rhs := by
  let Vh := galerkinSystemMatrix hL hT M₀ ML
  have hunit : IsUnit Vh.det := isUnit_galerkinSystemMatrix_det hL hT M₀ ML
  refine ⟨Vh⁻¹.mulVec rhs, ?_, fun wVec hwVec ↦ ?_⟩
  · change Vh.mulVec (Vh⁻¹.mulVec rhs) = rhs
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Vh hunit, Matrix.one_mulVec]
  · calc wVec = (1 : Matrix _ _ ℝ).mulVec wVec := (Matrix.one_mulVec wVec).symm
      _ = (Vh⁻¹ * Vh).mulVec wVec := by rw [Matrix.nonsing_inv_mul Vh hunit]
      _ = Vh⁻¹.mulVec (Vh.mulVec wVec) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Vh⁻¹.mulVec rhs := by rw [hwVec]

/-- When `T \le L`, the global Galerkin system matrix `V_h` is symmetric positive definite
(`Matrix.PosDef`). -/
theorem galerkinSystemMatrix_posDef_of_le {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (hTL : T ≤ L)
    {N₀ NL : ℕ} (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) :
    (galerkinSystemMatrix hL hT M₀ ML).PosDef := by
  have hvol : volterraL2 hT = volterraIntCLM hT := by
    ext1 f; exact Lp.ext_iff.mpr ((coeFn_volterraL2 hT f).mp
      ((coeFn_volterraIntCLM hT f).mono fun _ h2 h1 ↦ h1.trans h2.symm))
  have hshift0 : shiftDelayCLM hL hT = 0 := shiftDelayCLM_eq_zero_of_le hL hT hTL
  have hsymm_pair : ∀ u v : L2Sigma T,
      ⟪u, modifiedHilbertL2Sigma hT (singleLayerL2Op hL hT v)⟫_ℝ =
        ⟪v, modifiedHilbertL2Sigma hT (singleLayerL2Op hL hT u)⟫_ℝ := fun u v ↦ by
    have hV : ∀ z : L2Sigma T,
        singleLayerL2Op hL hT z =
          (1 / 2 : ℝ) • WithLp.toLp 2
            (volterraIntCLM hT (WithLp.fst z), volterraIntCLM hT (WithLp.snd z)) := fun z ↦ by
      apply WithLp.ofLp_injective (p := 2)
      refine Prod.ext ?_ ?_ <;>
        [change WithLp.fst (singleLayerL2Op hL hT z) = _;
         change WithLp.snd (singleLayerL2Op hL hT z) = _] <;>
        simp [singleLayerL2Op_fst, singleLayerL2Op_snd, dtSingleLayerOp_fst,
          dtSingleLayerOp_snd, hshift0, hvol]
    rw [hV v, hV u, map_smul, map_smul, inner_smul_right, inner_smul_right, inner_l2Sigma,
      inner_l2Sigma]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, modifiedHilbertL2Sigma_fst,
      modifiedHilbertL2Sigma_snd]
    change (1 / 2 : ℝ) * (⟪WithLp.fst u, modifiedHilbert hT (volterraIntCLM hT (WithLp.fst v))⟫_ℝ +
        ⟪WithLp.snd u, modifiedHilbert hT (volterraIntCLM hT (WithLp.snd v))⟫_ℝ) =
      (1 / 2 : ℝ) * (⟪WithLp.fst v, modifiedHilbert hT (volterraIntCLM hT (WithLp.fst u))⟫_ℝ +
        ⟪WithLp.snd v, modifiedHilbert hT (volterraIntCLM hT (WithLp.snd u))⟫_ℝ)
    rw [inner_modifiedHilbert_volterraIntCLM_symm hT (WithLp.fst u) (WithLp.fst v),
      inner_modifiedHilbert_volterraIntCLM_symm hT (WithLp.snd u) (WithLp.snd v),
      real_inner_comm _ (WithLp.fst v), real_inner_comm _ (WithLp.snd v)]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact hsymm_pair (piecewiseConstBasisSigmaL2 hT M₀ ML j) (piecewiseConstBasisSigmaL2 hT M₀ ML i)
  · simpa only [star_trivial] using galerkinSystemMatrix_quadForm_pos hL hT M₀ ML hx

/-- **Equivalence `` `\iff` `` (`paper.tex:1005–1015`)**:
`w_h = \sum_{j} \underline{w}_j \varphi_j` solves the direct Galerkin BEM formulation if and only if
`\underline{w}` solves `V_h \underline{w} = \underline{g}`. -/
theorem directGalerkinBEM_iff_galerkinSystem {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (g : L2Sigma T)
    (wVec : Fin (N₀ + NL) → ℝ) :
    (∑ j : Fin (N₀ + NL), wVec j • piecewiseConstBasisSigmaL2 hT M₀ ML j) =
        directGalerkinBEMSolutionL2 hL hT M₀ ML g ↔
      (galerkinSystemMatrix hL hT M₀ ML).mulVec wVec = galerkinSystemRHS hL hT M₀ ML g := by
  let w_h := ∑ j : Fin (N₀ + NL), wVec j • piecewiseConstBasisSigmaL2 hT M₀ ML j
  have hw_mem : w_h ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML := by
    rw [piecewiseConstSubmoduleSigmaL2_def]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨w_ex, ⟨hw_ex_mem, hw_ex_eq⟩, hw_ex_uniq⟩ :=
    existsUnique_directGalerkinBEM_l2 hL hT M₀ ML g
  have hsol_eq : directGalerkinBEMSolutionL2 hL hT M₀ ML g = w_ex := by
    refine hw_ex_uniq _ ⟨directGalerkinBEMSolutionL2_mem hL hT M₀ ML g, fun v_h hv_h ↦ ?_⟩
    have h1 := apply_galerkinBEMSolution_eq hL hT (piecewiseConstSpaceSigma hT M₀ ML)
      (halfAddDoubleLayerHHalfOp hL hT (l2ProjPiecewiseLinSigmaHHalf hT M₀ ML g))
      ((l2ToHHalfRightZeroSigmaDual_mem_piecewiseConstSpaceSigma_iff hT M₀ ML v_h).mpr hv_h)
    rw [← l2ToHHalfRightZeroSigmaDual_galerkinBEMSolutionL2,
      modifiedHilbertForm_l2_eq_inner hL hT, l2ToHHalfRightZeroSigmaDual_modifiedHilbertHHalf,
      hhalfLeftZeroSigmaCoeL2_halfAddDoubleLayerHHalfOp] at h1
    exact h1
  have hrow : ∀ i : Fin (N₀ + NL),
      (galerkinSystemMatrix hL hT M₀ ML).mulVec wVec i =
        ⟪piecewiseConstBasisSigmaL2 hT M₀ ML i,
          modifiedHilbertL2Sigma hT (singleLayerL2Op hL hT w_h)⟫_ℝ := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, galerkinSystemMatrix, w_h, map_sum, map_smul, inner_sum,
      inner_smul_right]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  constructor
  · intro heq
    ext i
    change w_h = directGalerkinBEMSolutionL2 hL hT M₀ ML g at heq
    rw [hrow i, heq, hsol_eq]
    exact hw_ex_eq (piecewiseConstBasisSigmaL2 hT M₀ ML i)
      (by rw [piecewiseConstSubmoduleSigmaL2_def]; exact Submodule.subset_span ⟨i, rfl⟩)
  · intro hlgs
    rw [hsol_eq]
    refine hw_ex_uniq w_h ⟨hw_mem, fun v_h hv_h ↦ ?_⟩
    rw [piecewiseConstSubmoduleSigmaL2_def, Submodule.mem_span_range_iff_exists_fun] at hv_h
    rcases hv_h with ⟨c, rfl⟩
    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← hrow i]
    exact congr_fun hlgs i

end GlobalLinearSystem

end Papers.arxiv_2106_01646

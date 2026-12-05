module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Fourier.ModifiedHilbert
public import Papers.arxiv_2106_01646.SobolevDuals

/-!
# Half-Order Energy Spaces and Dual Norm Representation

This module formalizes the half-order boundary Sobolev spaces `H^{1/2}_{0,}(\Sigma)` and
`H^{1/2}_{,0}(\Sigma)`, the dual norm representation in `[H^{1/2}_{,0}(0, T)]'` (Section 3,
Eq. 3.1), and the isometric extensions of `\partial_t^{-1}` and `\mathcal{H}_T` to energy spaces
from Steinbach, Urzúa-Torres, and Zank (`arXiv:2106.01646v1`).

## Main declarations

* `Papers.arxiv_2106_01646.sinDiagCLM`, `Papers.arxiv_2106_01646.cosDiagCLM`,
  `Papers.arxiv_2106_01646.halfInvSinCLM`, `Papers.arxiv_2106_01646.halfInvCosCLM`:
  spectral multiplier operators in the half-integer sine and cosine Hilbert bases of `L^2(0, T)`.
* `Papers.arxiv_2106_01646.HHalfLeftZero`, `Papers.arxiv_2106_01646.HHalfRightZero`,
  `Papers.arxiv_2106_01646.HHalfLeftZeroSigma`, `Papers.arxiv_2106_01646.HHalfRightZeroSigma`:
  half-order boundary Sobolev Hilbert spaces.
* `Papers.arxiv_2106_01646.l2ToHHalfRightZeroDual`,
  `Papers.arxiv_2106_01646.norm_sq_l2ToHHalfRightZeroDual_eq_tsum_halfIntCosCoeff`,
  `Papers.arxiv_2106_01646.l2ToHHalfRightZeroSigmaDual`,
  `Papers.arxiv_2106_01646.denseRange_l2ToHHalfRightZeroSigmaDual`: `L^2` embedding and dual
  norm identity in `[H^{1/2}_{,0}(\Sigma)]'`.
* `Papers.arxiv_2106_01646.volterraHHalf`, `Papers.arxiv_2106_01646.modifiedHilbertHHalf`:
  isometric extensions of `\partial_t^{-1}` and `\mathcal{H}_T` to energy spaces.

## Source correspondence

* `paper.tex`, Section 2 (`lines 547–576`), Section 3
  (`lines 580–618`), and Section 4 (`line 647`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

/-! ### 1. Spectral Multipliers in the Half-Integer Sine and Cosine Bases -/

section SpectralMultipliers

private def lpDiagLM (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, |w k| ≤ C) :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x := ⟨fun k ↦ w k * x k, by
    change Memℓp (fun k ↦ w k * x k) 2
    rw [memℓp_gen_iff (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hx := Memℓp.summable (by norm_num) (lp.memℓp x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hx
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (hx.mul_left (C ^ 2))
    have hwk : (w k) ^ 2 ≤ C ^ 2 := by
      nlinarith [hw k, abs_nonneg (w k), sq_abs (w k)]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hwk (sq_nonneg _)⟩
  map_add' x y := by
    ext k
    change w k * (x + y) k = w k * x k + w k * y k
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    ext k
    change w k * (c • x) k = c * (w k * x k)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private lemma lp_norm_sq_eq_tsum (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖y‖ ^ 2 = ∑' k : ℕ, (y k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, sq]

private lemma norm_lpDiagLM_le (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, |w k| ≤ C)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖lpDiagLM w C hC hw x‖ ≤ C * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))
    two_ne_zero).mp ?_
  rw [mul_pow, lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum, ← tsum_mul_left]
  have hx : Summable (fun k : ℕ ↦ (x k) ^ 2) := by
    have h := Memℓp.summable (by norm_num) (lp.memℓp x)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hterm : ∀ k : ℕ, ((lpDiagLM w C hC hw x) k) ^ 2 ≤ C ^ 2 * (x k) ^ 2 := by
    intro k
    change (w k * x k) ^ 2 ≤ C ^ 2 * (x k) ^ 2
    have hwk : (w k) ^ 2 ≤ C ^ 2 := by
      nlinarith [hw k, abs_nonneg (w k), sq_abs (w k)]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hwk (sq_nonneg _)
  refine Summable.tsum_le_tsum hterm ?_ (hx.mul_left (C ^ 2))
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm (hx.mul_left (C ^ 2))

private def lpDiag (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, |w k| ≤ C) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (lpDiagLM w C hC hw).mkContinuous C (norm_lpDiagLM_le w C hC hw)

/-- Bounded diagonal multiplier operator on `L^2(0, T)` in the half-integer sine basis. -/
def sinDiagCLM {T : ℝ} (hT : 0 < T) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, |w k| ≤ C) :
    L2Interval T →L[ℝ] L2Interval T :=
  (halfIntSinBasis hT).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (lpDiag w C hC hw) ∘L
    (halfIntSinBasis hT).repr.toContinuousLinearEquiv.toContinuousLinearMap

/-- Bounded diagonal multiplier operator on `L^2(0, T)` in the half-integer cosine basis. -/
def cosDiagCLM {T : ℝ} (hT : 0 < T) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, |w k| ≤ C) :
    L2Interval T →L[ℝ] L2Interval T :=
  (halfIntCosBasis hT).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (lpDiag w C hC hw) ∘L
    (halfIntCosBasis hT).repr.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem halfIntSinBasis_repr_sinDiagCLM {T : ℝ} (hT : 0 < T) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ k, |w k| ≤ C) (u : L2Interval T) (k : ℕ) :
    (halfIntSinBasis hT).repr (sinDiagCLM hT w C hC hw u) k =
      w k * (halfIntSinBasis hT).repr u k := by
  simp [sinDiagCLM, lpDiag]; rfl

@[simp]
theorem halfIntCosBasis_repr_cosDiagCLM {T : ℝ} (hT : 0 < T) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ k, |w k| ≤ C) (u : L2Interval T) (k : ℕ) :
    (halfIntCosBasis hT).repr (cosDiagCLM hT w C hC hw u) k =
      w k * (halfIntCosBasis hT).repr u k := by
  simp [cosDiagCLM, lpDiag]; rfl

/-- Inverse square-root spectral operator `(-\partial_t^2)^{-1/4}` in the half-integer sine
basis, mapping `s_k \mapsto \omega_k(T)^{-1/2} s_k`. -/
def halfInvSinCLM {T : ℝ} (hT : 0 < T) : L2Interval T →L[ℝ] L2Interval T :=
  sinDiagCLM hT (fun k ↦ (Real.sqrt (halfIntFreq T k))⁻¹) (Real.sqrt (2 * T / Real.pi))
    (by positivity) fun k ↦ by
      rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (halfIntFreq_pos hT k))),
        ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (inv_halfIntFreq_le hT k)

/-- Inverse square-root spectral operator `(-\partial_t^2)^{-1/4}` in the half-integer cosine
basis, mapping `c_k \mapsto \omega_k(T)^{-1/2} c_k`. -/
def halfInvCosCLM {T : ℝ} (hT : 0 < T) : L2Interval T →L[ℝ] L2Interval T :=
  cosDiagCLM hT (fun k ↦ (Real.sqrt (halfIntFreq T k))⁻¹) (Real.sqrt (2 * T / Real.pi))
    (by positivity) fun k ↦ by
      rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (halfIntFreq_pos hT k))),
        ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (inv_halfIntFreq_le hT k)

@[simp]
theorem halfIntSinBasis_repr_halfInvSinCLM {T : ℝ} (hT : 0 < T) (u : L2Interval T) (k : ℕ) :
    (halfIntSinBasis hT).repr (halfInvSinCLM hT u) k =
      (Real.sqrt (halfIntFreq T k))⁻¹ * (halfIntSinBasis hT).repr u k :=
  halfIntSinBasis_repr_sinDiagCLM hT _ _ _ _ u k

@[simp]
theorem halfIntCosBasis_repr_halfInvCosCLM {T : ℝ} (hT : 0 < T) (u : L2Interval T) (k : ℕ) :
    (halfIntCosBasis hT).repr (halfInvCosCLM hT u) k =
      (Real.sqrt (halfIntFreq T k))⁻¹ * (halfIntCosBasis hT).repr u k :=
  halfIntCosBasis_repr_cosDiagCLM hT _ _ _ _ u k

theorem halfInvSinCLM_injective {T : ℝ} (hT : 0 < T) : Function.Injective (halfInvSinCLM hT) := by
  intro u v huv
  apply (halfIntSinBasis hT).repr.injective
  ext k
  have hk := congr_arg (fun x ↦ (halfIntSinBasis hT).repr x k) huv
  rw [halfIntSinBasis_repr_halfInvSinCLM, halfIntSinBasis_repr_halfInvSinCLM] at hk
  exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (halfIntFreq_pos hT k)).ne') hk

theorem halfInvCosCLM_injective {T : ℝ} (hT : 0 < T) : Function.Injective (halfInvCosCLM hT) := by
  intro u v huv
  apply (halfIntCosBasis hT).repr.injective
  ext k
  have hk := congr_arg (fun x ↦ (halfIntCosBasis hT).repr x k) huv
  rw [halfIntCosBasis_repr_halfInvCosCLM, halfIntCosBasis_repr_halfInvCosCLM] at hk
  exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (halfIntFreq_pos hT k)).ne') hk

theorem inner_halfInvCosCLM {T : ℝ} (hT : 0 < T) (u v : L2Interval T) :
    ⟪halfInvCosCLM hT u, v⟫_ℝ = ⟪u, halfInvCosCLM hT v⟫_ℝ := by
  rw [← (halfIntCosBasis hT).repr.inner_map_map, ← (halfIntCosBasis hT).repr.inner_map_map,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, halfIntCosBasis_repr_halfInvCosCLM]; ring

theorem denseRange_halfInvCosCLM {T : ℝ} (hT : 0 < T) : DenseRange (halfInvCosCLM hT) := by
  let K : Submodule ℝ (L2Interval T) := LinearMap.range (halfInvCosCLM hT).toLinearMap
  change Dense (K : Set (L2Interval T))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  have hv0 : halfInvCosCLM hT v = 0 := by
    refine ext_inner_left ℝ fun u ↦ ?_
    have h0 : ⟪halfInvCosCLM hT u, v⟫_ℝ = 0 := hv (halfInvCosCLM hT u) ⟨u, rfl⟩
    rw [inner_halfInvCosCLM hT u v] at h0
    rwa [inner_zero_right]
  exact halfInvCosCLM_injective hT (by rw [hv0, map_zero])

private lemma volterraL2_eq_volterraIntCLM {T : ℝ} (hT : 0 < T) (w : L2Interval T) :
    volterraL2 hT w = volterraIntCLM hT w := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_volterraL2 hT w, coeFn_volterraIntCLM hT w] with t ht1 ht2
  rw [ht1, ht2]

theorem halfInvSinCLM_modifiedHilbert_symm_halfInvCosCLM {T : ℝ} (hT : 0 < T)
    (w : L2Interval T) :
    halfInvSinCLM hT ((modifiedHilbert hT).symm (halfInvCosCLM hT w)) = volterraL2 hT w := by
  rw [volterraL2_eq_volterraIntCLM hT w]
  apply (halfIntSinBasis hT).repr.injective
  ext k
  rw [halfIntSinBasis_repr_halfInvSinCLM, halfIntSinBasis_repr_modifiedHilbert_symm,
    halfIntCosBasis_repr_halfInvCosCLM, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt (halfIntFreq_pos hT k).le]
  exact (halfIntSinBasis_repr_volterraIntCLM hT w k).symm

end SpectralMultipliers

/-! ### 2. Half-Order Sobolev Spaces `H^{1/2}_{0,}` and `H^{1/2}_{,0}` -/

section HHalfSpaces

/-- Half-order Sobolev space `H^{1/2}_{0,}(0, T) = [H^1_{0,}(0, T), L^2(0, T)]_{1/2}`, defined
spectrally by `u \in L^2(0, T)` with
`\sum_{k=0}^\infty \omega_k(T) \langle s_k, u \rangle^2 < \infty` and Hilbert norm
`‖u‖_{H^{1/2}_{0,}(0, T)}^2 = \sum_{k=0}^\infty \omega_k(T) \langle s_k, u \rangle^2`. -/
@[ext]
structure HHalfLeftZero {T : ℝ} (hT : 0 < T) : Type where
  /-- Underlying `L^2(0, T)` function. -/
  val : L2Interval T
  /-- Half-order spectral derivative in `L^2(0, T)` with sine coefficients
  `\omega_k(T)^{1/2} \langle s_k, u \rangle`. -/
  halfVal : L2Interval T
  /-- Spectral characterization `u = (-\partial_t^2)^{-1/4} (\mathrm{halfVal})`. -/
  val_eq : val = halfInvSinCLM hT halfVal

/-- Half-order Sobolev space `H^{1/2}_{,0}(0, T) = [H^1_{,0}(0, T), L^2(0, T)]_{1/2}`, defined
spectrally by `u \in L^2(0, T)` with
`\sum_{k=0}^\infty \omega_k(T) \langle c_k, u \rangle^2 < \infty` and Hilbert norm
`‖u‖_{H^{1/2}_{,0}(0, T)}^2 = \sum_{k=0}^\infty \omega_k(T) \langle c_k, u \rangle^2`. -/
@[ext]
structure HHalfRightZero {T : ℝ} (hT : 0 < T) : Type where
  /-- Underlying `L^2(0, T)` function. -/
  val : L2Interval T
  /-- Half-order spectral derivative in `L^2(0, T)` with cosine coefficients
  `\omega_k(T)^{1/2} \langle c_k, u \rangle`. -/
  halfVal : L2Interval T
  /-- Spectral characterization `u = (-\partial_t^2)^{-1/4} (\mathrm{halfVal})`. -/
  val_eq : val = halfInvCosCLM hT halfVal

section HHalfLeftZeroInstances

variable {T : ℝ} {hT : 0 < T}

theorem HHalfLeftZero.halfVal_injective :
    Function.Injective (fun u : HHalfLeftZero hT ↦ u.halfVal) :=
  fun u v h ↦
    HHalfLeftZero.ext (u.val_eq.trans (congr_arg (halfInvSinCLM hT) h) |>.trans v.val_eq.symm) h

instance : Add (HHalfLeftZero hT) :=
  ⟨fun u v ↦ ⟨u.val + v.val, u.halfVal + v.halfVal, by rw [map_add, u.val_eq, v.val_eq]⟩⟩

instance : Zero (HHalfLeftZero hT) := ⟨⟨0, 0, by simp⟩⟩

instance : Neg (HHalfLeftZero hT) :=
  ⟨fun u ↦ ⟨-u.val, -u.halfVal, by rw [map_neg, u.val_eq]⟩⟩

instance : Sub (HHalfLeftZero hT) :=
  ⟨fun u v ↦ ⟨u.val - v.val, u.halfVal - v.halfVal, by rw [map_sub, u.val_eq, v.val_eq]⟩⟩

instance : SMul ℕ (HHalfLeftZero hT) :=
  ⟨fun n u ↦ ⟨n • u.val, n • u.halfVal, by rw [map_nsmul, u.val_eq]⟩⟩

instance : SMul ℤ (HHalfLeftZero hT) :=
  ⟨fun n u ↦ ⟨n • u.val, n • u.halfVal, by rw [map_zsmul, u.val_eq]⟩⟩

instance : SMul ℝ (HHalfLeftZero hT) :=
  ⟨fun c u ↦ ⟨c • u.val, c • u.halfVal, by rw [map_smul, u.val_eq]⟩⟩

instance : AddCommGroup (HHalfLeftZero hT) :=
  (HHalfLeftZero.halfVal_injective (hT := hT)).addCommGroup _
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive-group homomorphism mapping `u \in H^{1/2}_{0,}(0, T)` to `u.halfVal`. -/
@[expose] def HHalfLeftZero.halfHom {T : ℝ} {hT : 0 < T} : HHalfLeftZero hT →+ L2Interval T where
  toFun u := u.halfVal
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℝ (HHalfLeftZero hT) :=
  (HHalfLeftZero.halfVal_injective (hT := hT)).module ℝ
    (HHalfLeftZero.halfHom (hT := hT)) (fun _ _ ↦ rfl)

/-- Linear map mapping `u \in H^{1/2}_{0,}(0, T)` to `u.halfVal`. -/
@[expose] def HHalfLeftZero.halfLin {T : ℝ} {hT : 0 < T} : HHalfLeftZero hT →ₗ[ℝ] L2Interval T where
  toFun u := u.halfVal
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : NormedAddCommGroup (HHalfLeftZero hT) :=
  NormedAddCommGroup.induced (HHalfLeftZero hT) (L2Interval T)
    (HHalfLeftZero.halfLin (hT := hT)) (HHalfLeftZero.halfVal_injective (hT := hT))

instance : InnerProductSpace ℝ (HHalfLeftZero hT) where
  norm_smul_le c u := norm_smul_le c u.halfVal
  inner u v := ⟪u.halfVal, v.halfVal⟫_ℝ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.halfVal
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left u v w := inner_add_left u.halfVal v.halfVal w.halfVal
  smul_left u v c := inner_smul_left u.halfVal v.halfVal c

@[simp]
theorem HHalfLeftZero.inner_eq (_u _v : HHalfLeftZero hT) :
    ⟪_u, _v⟫_ℝ = ⟪_u.halfVal, _v.halfVal⟫_ℝ :=
  rfl

/-- Isometric isomorphism `H^{1/2}_{0,}(0, T) \simeq_{li} L^2(0, T)`. -/
def HHalfLeftZero.halfOrderIso : HHalfLeftZero hT ≃ₗᵢ[ℝ] L2Interval T where
  toFun u := u.halfVal
  invFun f := ⟨halfInvSinCLM hT f, f, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := HHalfLeftZero.ext u.val_eq.symm rfl
  right_inv _ := rfl
  norm_map' _ := rfl

instance : CompleteSpace (HHalfLeftZero hT) :=
  (HHalfLeftZero.halfOrderIso (hT := hT)).toIsometryEquiv.completeSpace

@[simp]
theorem HHalfLeftZero.norm_eq (u : HHalfLeftZero hT) : ‖u‖ = ‖u.halfVal‖ :=
  rfl

@[simp]
theorem HHalfLeftZero.halfOrderIso_apply (u : HHalfLeftZero hT) :
    HHalfLeftZero.halfOrderIso (hT := hT) u = u.halfVal := by
  rw [HHalfLeftZero.halfOrderIso]; rfl

@[simp]
theorem HHalfLeftZero.halfOrderIso_symm_val (f : L2Interval T) :
    ((HHalfLeftZero.halfOrderIso (hT := hT)).symm f).val = halfInvSinCLM hT f := by
  rw [HHalfLeftZero.halfOrderIso]; rfl

@[simp]
theorem HHalfLeftZero.halfOrderIso_symm_halfVal (f : L2Interval T) :
    ((HHalfLeftZero.halfOrderIso (hT := hT)).symm f).halfVal = f := by
  rw [HHalfLeftZero.halfOrderIso]; rfl

/-- Continuous inclusion `H^{1/2}_{0,}(0, T) \hookrightarrow L^2(0, T)`. -/
def HHalfLeftZero.coeL2 : HHalfLeftZero hT →L[ℝ] L2Interval T :=
  (halfInvSinCLM hT).comp
    (HHalfLeftZero.halfOrderIso (hT := hT)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem HHalfLeftZero.coeL2_apply (u : HHalfLeftZero hT) : HHalfLeftZero.coeL2 u = u.val := by
  rw [HHalfLeftZero.coeL2, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    HHalfLeftZero.halfOrderIso_apply]
  exact u.val_eq.symm

/-- Spectral formula for the `H^{1/2}_{0,}(0, T)` norm squared:
`‖u‖_{H^{1/2}_{0,}(0, T)}^2 = \sum_{k=0}^\infty \omega_k(T) \langle s_k, u \rangle^2`. -/
theorem HHalfLeftZero.norm_sq_eq_tsum (u : HHalfLeftZero hT) :
    ‖u‖ ^ 2 = ∑' k, halfIntFreq T k * ((halfIntSinBasis hT).repr u.val k) ^ 2 := by
  rw [HHalfLeftZero.norm_eq, (hasSum_sq_halfIntSinBasis_repr hT u.halfVal).tsum_eq.symm]
  refine tsum_congr fun k ↦ ?_
  have hk : (halfIntSinBasis hT).repr u.val k =
      (Real.sqrt (halfIntFreq T k))⁻¹ * (halfIntSinBasis hT).repr u.halfVal k := by
    rw [u.val_eq, halfIntSinBasis_repr_halfInvSinCLM]
  rw [hk, mul_pow, inv_pow, Real.sq_sqrt (halfIntFreq_pos hT k).le]
  field_simp [(halfIntFreq_pos hT k).ne']

end HHalfLeftZeroInstances

section HHalfRightZeroInstances

variable {T : ℝ} {hT : 0 < T}

theorem HHalfRightZero.halfVal_injective :
    Function.Injective (fun u : HHalfRightZero hT ↦ u.halfVal) :=
  fun u v h ↦
    HHalfRightZero.ext (u.val_eq.trans (congr_arg (halfInvCosCLM hT) h) |>.trans v.val_eq.symm) h

instance : Add (HHalfRightZero hT) :=
  ⟨fun u v ↦ ⟨u.val + v.val, u.halfVal + v.halfVal, by rw [map_add, u.val_eq, v.val_eq]⟩⟩

instance : Zero (HHalfRightZero hT) := ⟨⟨0, 0, by simp⟩⟩

instance : Neg (HHalfRightZero hT) :=
  ⟨fun u ↦ ⟨-u.val, -u.halfVal, by rw [map_neg, u.val_eq]⟩⟩

instance : Sub (HHalfRightZero hT) :=
  ⟨fun u v ↦ ⟨u.val - v.val, u.halfVal - v.halfVal, by rw [map_sub, u.val_eq, v.val_eq]⟩⟩

instance : SMul ℕ (HHalfRightZero hT) :=
  ⟨fun n u ↦ ⟨n • u.val, n • u.halfVal, by rw [map_nsmul, u.val_eq]⟩⟩

instance : SMul ℤ (HHalfRightZero hT) :=
  ⟨fun n u ↦ ⟨n • u.val, n • u.halfVal, by rw [map_zsmul, u.val_eq]⟩⟩

instance : SMul ℝ (HHalfRightZero hT) :=
  ⟨fun c u ↦ ⟨c • u.val, c • u.halfVal, by rw [map_smul, u.val_eq]⟩⟩

instance : AddCommGroup (HHalfRightZero hT) :=
  (HHalfRightZero.halfVal_injective (hT := hT)).addCommGroup _
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive-group homomorphism mapping `u \in H^{1/2}_{,0}(0, T)` to `u.halfVal`. -/
@[expose] def HHalfRightZero.halfHom {T : ℝ} {hT : 0 < T} : HHalfRightZero hT →+ L2Interval T where
  toFun u := u.halfVal
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℝ (HHalfRightZero hT) :=
  (HHalfRightZero.halfVal_injective (hT := hT)).module ℝ
    (HHalfRightZero.halfHom (hT := hT)) (fun _ _ ↦ rfl)

/-- Linear map mapping `u \in H^{1/2}_{,0}(0, T)` to `u.halfVal`. -/
@[expose] def HHalfRightZero.halfLin {T : ℝ} {hT : 0 < T} :
    HHalfRightZero hT →ₗ[ℝ] L2Interval T where
  toFun u := u.halfVal
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : NormedAddCommGroup (HHalfRightZero hT) :=
  NormedAddCommGroup.induced (HHalfRightZero hT) (L2Interval T)
    (HHalfRightZero.halfLin (hT := hT)) (HHalfRightZero.halfVal_injective (hT := hT))

instance : InnerProductSpace ℝ (HHalfRightZero hT) where
  norm_smul_le c u := norm_smul_le c u.halfVal
  inner u v := ⟪u.halfVal, v.halfVal⟫_ℝ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.halfVal
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left u v w := inner_add_left u.halfVal v.halfVal w.halfVal
  smul_left u v c := inner_smul_left u.halfVal v.halfVal c

@[simp]
theorem HHalfRightZero.inner_eq (_u _v : HHalfRightZero hT) :
    ⟪_u, _v⟫_ℝ = ⟪_u.halfVal, _v.halfVal⟫_ℝ :=
  rfl

/-- Isometric isomorphism `H^{1/2}_{,0}(0, T) \simeq_{li} L^2(0, T)`. -/
def HHalfRightZero.halfOrderIso : HHalfRightZero hT ≃ₗᵢ[ℝ] L2Interval T where
  toFun u := u.halfVal
  invFun f := ⟨halfInvCosCLM hT f, f, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := HHalfRightZero.ext u.val_eq.symm rfl
  right_inv _ := rfl
  norm_map' _ := rfl

instance : CompleteSpace (HHalfRightZero hT) :=
  (HHalfRightZero.halfOrderIso (hT := hT)).toIsometryEquiv.completeSpace

@[simp]
theorem HHalfRightZero.norm_eq (u : HHalfRightZero hT) : ‖u‖ = ‖u.halfVal‖ :=
  rfl

@[simp]
theorem HHalfRightZero.halfOrderIso_apply (u : HHalfRightZero hT) :
    HHalfRightZero.halfOrderIso (hT := hT) u = u.halfVal := by
  rw [HHalfRightZero.halfOrderIso]; rfl

@[simp]
theorem HHalfRightZero.halfOrderIso_symm_val (f : L2Interval T) :
    ((HHalfRightZero.halfOrderIso (hT := hT)).symm f).val = halfInvCosCLM hT f := by
  rw [HHalfRightZero.halfOrderIso]; rfl

@[simp]
theorem HHalfRightZero.halfOrderIso_symm_halfVal (f : L2Interval T) :
    ((HHalfRightZero.halfOrderIso (hT := hT)).symm f).halfVal = f := by
  rw [HHalfRightZero.halfOrderIso]; rfl

/-- Continuous inclusion `H^{1/2}_{,0}(0, T) \hookrightarrow L^2(0, T)`. -/
def HHalfRightZero.coeL2 : HHalfRightZero hT →L[ℝ] L2Interval T :=
  (halfInvCosCLM hT).comp
    (HHalfRightZero.halfOrderIso (hT := hT)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem HHalfRightZero.coeL2_apply (u : HHalfRightZero hT) : HHalfRightZero.coeL2 u = u.val := by
  rw [HHalfRightZero.coeL2, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    HHalfRightZero.halfOrderIso_apply]
  exact u.val_eq.symm

/-- Spectral formula for the `H^{1/2}_{,0}(0, T)` norm squared:
`‖u‖_{H^{1/2}_{,0}(0, T)}^2 = \sum_{k=0}^\infty \omega_k(T) \langle c_k, u \rangle^2`. -/
theorem HHalfRightZero.norm_sq_eq_tsum (u : HHalfRightZero hT) :
    ‖u‖ ^ 2 = ∑' k, halfIntFreq T k * ((halfIntCosBasis hT).repr u.val k) ^ 2 := by
  rw [HHalfRightZero.norm_eq, (hasSum_sq_halfIntCosBasis_repr hT u.halfVal).tsum_eq.symm]
  refine tsum_congr fun k ↦ ?_
  have hk : (halfIntCosBasis hT).repr u.val k =
      (Real.sqrt (halfIntFreq T k))⁻¹ * (halfIntCosBasis hT).repr u.halfVal k := by
    rw [u.val_eq, halfIntCosBasis_repr_halfInvCosCLM]
  rw [hk, mul_pow, inv_pow, Real.sq_sqrt (halfIntFreq_pos hT k).le]
  field_simp [(halfIntFreq_pos hT k).ne']

end HHalfRightZeroInstances

/-- Lateral boundary energy space `H^{1/2}_{0,}(\Sigma) = H^{1/2}_{0,}(0, T) \times
H^{1/2}_{0,}(0, T)` endowed with the Hilbertian product norm (Eq. 2.11). -/
abbrev HHalfLeftZeroSigma {T : ℝ} (hT : 0 < T) : Type :=
  WithLp 2 (HHalfLeftZero hT × HHalfLeftZero hT)

/-- Lateral boundary energy space `H^{1/2}_{,0}(\Sigma) = H^{1/2}_{,0}(0, T) \times
H^{1/2}_{,0}(0, T)` endowed with the Hilbertian product norm. -/
abbrev HHalfRightZeroSigma {T : ℝ} (hT : 0 < T) : Type :=
  WithLp 2 (HHalfRightZero hT × HHalfRightZero hT)

end HHalfSpaces

/-! ### 3. Dual Space `[H^{1/2}_{,0}(\Sigma)]'` and Dual-Norm Formula (Eq. 3.1) -/

section DualEnergySpaces

/-- Canonical `L^2(0, T)` pairing embedding `L^2(0, T) \to [H^{1/2}_{,0}(0, T)]'`. -/
def l2ToHHalfRightZeroDual {T : ℝ} (hT : 0 < T) :
    L2Interval T →L[ℝ] StrongDual ℝ (HHalfRightZero hT) :=
  ((InnerProductSpace.toDual ℝ
      (HHalfRightZero hT)).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    ((HHalfRightZero.halfOrderIso
      (hT := hT)).symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    (halfInvCosCLM hT)

/-- Pointwise pairing formula `l2ToHHalfRightZeroDual hT w \phi = ⟪w, \phi.val⟫_{L^2(0, T)}`. -/
@[simp]
theorem l2ToHHalfRightZeroDual_apply {T : ℝ} (hT : 0 < T) (w : L2Interval T)
    (φ : HHalfRightZero hT) :
    l2ToHHalfRightZeroDual hT w φ = ⟪w, φ.val⟫_ℝ := by
  simp only [l2ToHHalfRightZeroDual, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    InnerProductSpace.toDual_apply_apply, HHalfRightZero.inner_eq,
    HHalfRightZero.halfOrderIso_symm_halfVal]
  rw [φ.val_eq, inner_halfInvCosCLM]

/-- **Section 3 dual-norm representation (Eq. 3.1, line 598)**:
`‖u‖_{[H^{1/2}_{,0}(0, T)]'}^2 = \frac{T^2}{2} \sum_{k=0}^\infty (\frac{\pi}{2} + k\pi)^{-1}
\overline{u}_k^2`. -/
theorem norm_sq_l2ToHHalfRightZeroDual_eq_tsum_halfIntCosCoeff {T : ℝ} (hT : 0 < T)
    (w : L2Interval T) :
    ‖l2ToHHalfRightZeroDual hT w‖ ^ 2 =
      (T ^ 2 / 2) * ∑' k : ℕ, (Real.pi / 2 + (k : ℝ) * Real.pi)⁻¹ *
        (halfIntCosCoeff T w k) ^ 2 := by
  have hnorm : ‖l2ToHHalfRightZeroDual hT w‖ = ‖halfInvCosCLM hT w‖ := by
    simp only [l2ToHHalfRightZeroDual, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.norm_map]
  rw [hnorm, (hasSum_sq_halfIntCosBasis_repr hT (halfInvCosCLM hT w)).tsum_eq.symm,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [halfIntCosBasis_repr_halfInvCosCLM, mul_pow, inv_pow,
    Real.sq_sqrt (halfIntFreq_pos hT k).le, halfIntCosCoeff_eq_sqrt_mul_repr hT w k,
    mul_pow, Real.sq_sqrt (by positivity), halfIntFreq_def]
  have hpi : (0 : ℝ) < Real.pi / 2 + (k : ℝ) * Real.pi := by positivity
  have h2k : (2 * (k : ℝ) + 1) * Real.pi / (2 * T) =
      (Real.pi / 2 + (k : ℝ) * Real.pi) / T := by ring
  rw [h2k]
  field_simp [hT.ne', hpi.ne']

private def toDualLinIso (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    H ≃ₗᵢ[ℝ] StrongDual ℝ H where
  toLinearEquiv := (InnerProductSpace.toDual ℝ H).toLinearEquiv
  norm_map' := (InnerProductSpace.toDual ℝ H).norm_map

private lemma toDualLinIso_symm_toDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : H) :
    (toDualLinIso H).symm (InnerProductSpace.toDual ℝ H x) = x :=
  (toDualLinIso H).symm_apply_apply x

private lemma toDualLinIso_apply_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (φ : StrongDual ℝ H) :
    toDualLinIso H ((InnerProductSpace.toDual ℝ H).symm φ) = φ :=
  (toDualLinIso H).apply_symm_apply φ

/-- Density of `L^2(0, T)` inside `[H^{1/2}_{,0}(0, T)]'`. -/
theorem denseRange_l2ToHHalfRightZeroDual {T : ℝ} (hT : 0 < T) :
    DenseRange (l2ToHHalfRightZeroDual hT) := by
  let e := (toDualLinIso (HHalfRightZero hT)).symm.trans (HHalfRightZero.halfOrderIso (hT := hT))
  have hcomp : ⇑(l2ToHHalfRightZeroDual hT) = fun w ↦ e.symm (halfInvCosCLM hT w) := by
    ext w; rfl
  rw [hcomp]
  exact e.symm.surjective.denseRange.comp (denseRange_halfInvCosCLM hT) e.symm.continuous

/-- Canonical `L^2(\Sigma)` pairing embedding `L^2(\Sigma) \to [H^{1/2}_{,0}(\Sigma)]'`. -/
def l2ToHHalfRightZeroSigmaDual {T : ℝ} (hT : 0 < T) :
    L2Sigma T →L[ℝ] StrongDual ℝ (HHalfRightZeroSigma hT) :=
  let eL2 := WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval T) (L2Interval T)
  let eH := WithLp.prodContinuousLinearEquiv 2 ℝ (HHalfRightZero hT) (HHalfRightZero hT)
  let dualInv := (InnerProductSpace.toDual ℝ
    (HHalfRightZero hT)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let pairH : (StrongDual ℝ (HHalfRightZero hT) × StrongDual ℝ (HHalfRightZero hT)) →L[ℝ]
      StrongDual ℝ (HHalfRightZeroSigma hT) :=
    (InnerProductSpace.toDual ℝ
      (HHalfRightZeroSigma hT)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      eH.symm.toContinuousLinearMap ∘L
      (dualInv.prodMap dualInv)
  pairH ∘L ((l2ToHHalfRightZeroDual hT).prodMap (l2ToHHalfRightZeroDual hT)) ∘L
    eL2.toContinuousLinearMap

/-- Pointwise pairing formula
`l2ToHHalfRightZeroSigmaDual hT w \phi = ⟪w_0, \phi_0⟫ + ⟪w_L, \phi_L⟫`. -/
@[simp]
theorem l2ToHHalfRightZeroSigmaDual_apply {T : ℝ} (hT : 0 < T) (w : L2Sigma T)
    (φ : HHalfRightZeroSigma hT) :
    l2ToHHalfRightZeroSigmaDual hT w φ =
      ⟪(WithLp.ofLp w).1, (WithLp.ofLp φ).1.val⟫_ℝ +
      ⟪(WithLp.ofLp w).2, (WithLp.ofLp φ).2.val⟫_ℝ := by
  simp only [l2ToHHalfRightZeroSigmaDual, ContinuousLinearMap.comp_apply,
    WithLp.prodContinuousLinearEquiv_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_apply_apply,
    WithLp.prod_inner_apply, WithLp.prodContinuousLinearEquiv_symm_apply]
  change ⟪(InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm
      (l2ToHHalfRightZeroDual hT (WithLp.ofLp w).1), (WithLp.ofLp φ).1⟫_ℝ +
    ⟪(InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm
      (l2ToHHalfRightZeroDual hT (WithLp.ofLp w).2), (WithLp.ofLp φ).2⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
    l2ToHHalfRightZeroDual_apply, l2ToHHalfRightZeroDual_apply]

/-- Density of `L^2(\Sigma)` inside `[H^{1/2}_{,0}(\Sigma)]'`. -/
theorem denseRange_l2ToHHalfRightZeroSigmaDual {T : ℝ} (hT : 0 < T) :
    DenseRange (l2ToHHalfRightZeroSigmaDual hT) := by
  let eL2 := WithLp.prodContinuousLinearEquiv 2 ℝ (L2Interval T) (L2Interval T)
  let eH := WithLp.prodContinuousLinearEquiv 2 ℝ (HHalfRightZero hT) (HHalfRightZero hT)
  let pairEquiv : (StrongDual ℝ (HHalfRightZero hT) × StrongDual ℝ (HHalfRightZero hT)) ≃L[ℝ]
      StrongDual ℝ (HHalfRightZeroSigma hT) :=
    (((InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm.toContinuousLinearEquiv).prodCongr
      ((InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm.toContinuousLinearEquiv)).trans
      (eH.symm.trans
        (InnerProductSpace.toDual ℝ (HHalfRightZeroSigma hT)).toContinuousLinearEquiv)
  have hprod : DenseRange
      (Prod.map (l2ToHHalfRightZeroDual hT) (l2ToHHalfRightZeroDual hT)) :=
    (denseRange_l2ToHHalfRightZeroDual hT).prodMap (denseRange_l2ToHHalfRightZeroDual hT)
  have hcomp : ⇑(l2ToHHalfRightZeroSigmaDual hT) = fun w ↦
      pairEquiv (Prod.map (l2ToHHalfRightZeroDual hT) (l2ToHHalfRightZeroDual hT) (eL2 w)) := by
    ext w φ; rfl
  rw [hcomp]
  exact pairEquiv.surjective.denseRange.comp
    (hprod.comp eL2.surjective.denseRange (Continuous.prodMap
      (l2ToHHalfRightZeroDual hT).continuous (l2ToHHalfRightZeroDual hT).continuous))
    pairEquiv.continuous

end DualEnergySpaces

/-! ### 4. Isometric Extensions of `\partial_t^{-1}` and `\mathcal{H}_T` -/

section IsometricExtensions

/-- Isometric extension
`\partial_t^{-1} : [H^{1/2}_{,0}(0, T)]' \simeq_{li} H^{1/2}_{0,}(0, T)`. -/
def volterraHHalfInterval {T : ℝ} (hT : 0 < T) :
    StrongDual ℝ (HHalfRightZero hT) ≃ₗᵢ[ℝ] HHalfLeftZero hT :=
  ((toDualLinIso (HHalfRightZero hT)).symm.trans (HHalfRightZero.halfOrderIso (hT := hT))).trans
    ((modifiedHilbert hT).symm.trans (HHalfLeftZero.halfOrderIso (hT := hT)).symm)

@[simp]
theorem volterraHHalfInterval_l2_val {T : ℝ} (hT : 0 < T) (w : L2Interval T) :
    (volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT w)).val = volterraL2 hT w := by
  have h1 : volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT w) =
      (HHalfLeftZero.halfOrderIso (hT := hT)).symm
        ((modifiedHilbert hT).symm (halfInvCosCLM hT w)) := by
    simp only [volterraHHalfInterval, l2ToHHalfRightZeroDual,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.trans_apply,
      toDualLinIso_symm_toDual]
    rfl
  rw [h1, HHalfLeftZero.halfOrderIso_symm_val]
  exact halfInvSinCLM_modifiedHilbert_symm_halfInvCosCLM hT w

/-- Isometric extension `\partial_t^{-1} : [H^{1/2}_{,0}(\Sigma)]' \simeq_{li}
H^{1/2}_{0,}(\Sigma)`. -/
def volterraHHalf {T : ℝ} (hT : 0 < T) :
    StrongDual ℝ (HHalfRightZeroSigma hT) ≃ₗᵢ[ℝ] HHalfLeftZeroSigma hT :=
  let eH := WithLp.prodContinuousLinearEquiv 2 ℝ (HHalfRightZero hT) (HHalfRightZero hT)
  let eL := WithLp.prodContinuousLinearEquiv 2 ℝ (HHalfLeftZero hT) (HHalfLeftZero hT)
  let isoSigma : HHalfRightZeroSigma hT ≃ₗᵢ[ℝ] HHalfLeftZeroSigma hT :=
    { toLinearEquiv := eH.toLinearEquiv.trans
        ((((toDualLinIso (HHalfRightZero hT)).toLinearEquiv.prodCongr
          (toDualLinIso (HHalfRightZero hT)).toLinearEquiv).trans
            ((volterraHHalfInterval hT).toLinearEquiv.prodCongr
              (volterraHHalfInterval hT).toLinearEquiv)).trans
          eL.symm.toLinearEquiv)
      norm_map' := fun x ↦ by
        simp only [WithLp.prod_norm_eq_of_L2]
        have h1 : ‖(WithLp.ofLp
            (eL.symm
              (((volterraHHalfInterval hT).toLinearEquiv.prodCongr
                (volterraHHalfInterval hT).toLinearEquiv)
                (((toDualLinIso (HHalfRightZero hT)).toLinearEquiv.prodCongr
                  (toDualLinIso (HHalfRightZero hT)).toLinearEquiv) (eH x))))).1‖ =
            ‖(WithLp.ofLp x).1‖ := by
          change ‖volterraHHalfInterval hT
            (toDualLinIso (HHalfRightZero hT) (WithLp.ofLp x).1)‖ = _
          rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
        have h2 : ‖(WithLp.ofLp
            (eL.symm
              (((volterraHHalfInterval hT).toLinearEquiv.prodCongr
                (volterraHHalfInterval hT).toLinearEquiv)
                (((toDualLinIso (HHalfRightZero hT)).toLinearEquiv.prodCongr
                  (toDualLinIso (HHalfRightZero hT)).toLinearEquiv) (eH x))))).2‖ =
            ‖(WithLp.ofLp x).2‖ := by
          change ‖volterraHHalfInterval hT
            (toDualLinIso (HHalfRightZero hT) (WithLp.ofLp x).2)‖ = _
          rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
        change √(‖(WithLp.ofLp
          (eL.symm
            (((volterraHHalfInterval hT).toLinearEquiv.prodCongr
              (volterraHHalfInterval hT).toLinearEquiv)
              (((toDualLinIso (HHalfRightZero hT)).toLinearEquiv.prodCongr
                (toDualLinIso (HHalfRightZero hT)).toLinearEquiv) (eH x))))).1‖ ^ 2 +
          ‖(WithLp.ofLp
            (eL.symm
              (((volterraHHalfInterval hT).toLinearEquiv.prodCongr
                (volterraHHalfInterval hT).toLinearEquiv)
                (((toDualLinIso (HHalfRightZero hT)).toLinearEquiv.prodCongr
                  (toDualLinIso (HHalfRightZero hT)).toLinearEquiv) (eH x))))).2‖ ^ 2) = _
        rw [h1, h2]; rfl }
  (toDualLinIso (HHalfRightZeroSigma hT)).symm.trans isoSigma

@[simp]
theorem volterraHHalf_l2_fst_val {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    (WithLp.fst (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))).val =
      WithLp.fst (volterraSigma hT w) := by
  have h1 : WithLp.fst (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w)) =
      volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.fst w)) := by
    simp only [volterraHHalf, l2ToHHalfRightZeroSigmaDual,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.trans_apply, toDualLinIso_symm_toDual]
    change volterraHHalfInterval hT (toDualLinIso (HHalfRightZero hT)
      ((InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm
        (l2ToHHalfRightZeroDual hT (WithLp.fst w)))) = _
    exact congr_arg _ (toDualLinIso_apply_symm _)
  rw [h1, volterraHHalfInterval_l2_val, volterraSigma_fst]

@[simp]
theorem volterraHHalf_l2_snd_val {T : ℝ} (hT : 0 < T) (w : L2Sigma T) :
    (WithLp.snd (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w))).val =
      WithLp.snd (volterraSigma hT w) := by
  have h2 : WithLp.snd (volterraHHalf hT (l2ToHHalfRightZeroSigmaDual hT w)) =
      volterraHHalfInterval hT (l2ToHHalfRightZeroDual hT (WithLp.snd w)) := by
    simp only [volterraHHalf, l2ToHHalfRightZeroSigmaDual,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.trans_apply, toDualLinIso_symm_toDual]
    change volterraHHalfInterval hT (toDualLinIso (HHalfRightZero hT)
      ((InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm
        (l2ToHHalfRightZeroDual hT (WithLp.snd w)))) = _
    exact congr_arg _ (toDualLinIso_apply_symm _)
  rw [h2, volterraHHalfInterval_l2_val, volterraSigma_snd]

/-- Isometric modified Hilbert transformation `\mathcal{H}_T : H^{1/2}_{0,}(0, T) \simeq_{li}
H^{1/2}_{,0}(0, T)` (Section 3, line 609). -/
def modifiedHilbertHHalfInterval {T : ℝ} (hT : 0 < T) :
    HHalfLeftZero hT ≃ₗᵢ[ℝ] HHalfRightZero hT :=
  ((HHalfLeftZero.halfOrderIso (hT := hT)).trans (modifiedHilbert hT)).trans
    (HHalfRightZero.halfOrderIso (hT := hT)).symm

@[simp]
theorem modifiedHilbertHHalfInterval_val {T : ℝ} (hT : 0 < T) (u : HHalfLeftZero hT) :
    (modifiedHilbertHHalfInterval hT u).val = modifiedHilbert hT u.val := by
  simp only [modifiedHilbertHHalfInterval, LinearIsometryEquiv.trans_apply,
    HHalfLeftZero.halfOrderIso_apply, HHalfRightZero.halfOrderIso_symm_val]
  apply (halfIntCosBasis hT).repr.injective
  ext k
  rw [halfIntCosBasis_repr_halfInvCosCLM, halfIntCosBasis_repr_modifiedHilbert,
    halfIntCosBasis_repr_modifiedHilbert, u.val_eq, halfIntSinBasis_repr_halfInvSinCLM]

/-- Componentwise isometric modified Hilbert transformation `\mathcal{H}_T :
H^{1/2}_{0,}(\Sigma) \simeq_{li} H^{1/2}_{,0}(\Sigma)` (Section 4, line 647). -/
def modifiedHilbertHHalf {T : ℝ} (hT : 0 < T) :
    HHalfLeftZeroSigma hT ≃ₗᵢ[ℝ] HHalfRightZeroSigma hT :=
  LinearIsometryEquiv.withLpProdCongr 2
    (modifiedHilbertHHalfInterval hT) (modifiedHilbertHHalfInterval hT)

@[simp]
theorem modifiedHilbertHHalf_fst_val {T : ℝ} (hT : 0 < T) (u : HHalfLeftZeroSigma hT) :
    (WithLp.fst (modifiedHilbertHHalf hT u)).val =
      modifiedHilbert hT (WithLp.fst u).val :=
  modifiedHilbertHHalfInterval_val hT (WithLp.fst u)

@[simp]
theorem modifiedHilbertHHalf_snd_val {T : ℝ} (hT : 0 < T) (u : HHalfLeftZeroSigma hT) :
    (WithLp.snd (modifiedHilbertHHalf hT u)).val =
      modifiedHilbert hT (WithLp.snd u).val :=
  modifiedHilbertHHalfInterval_val hT (WithLp.snd u)

end IsometricExtensions

end Papers.arxiv_2106_01646

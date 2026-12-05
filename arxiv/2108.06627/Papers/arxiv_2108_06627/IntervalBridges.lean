module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.Order.Interval.Subdivision
public import TauCeti.Analysis.Sobolev.W1p.Interval.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Interval Sobolev Bridges, Piecewise `H¹` Gluing, and `H³` API

Reusable 1D interval Sobolev infrastructure for
Baiying Dong and Zhilin Li, *A simple third order compact finite element method for 1D BVP*
(`arXiv:2108.06627v1`, Sections 1, 2, and 4):

1. **Interval Poincaré inequalities and cellwise `L²` / `H¹` gluing**: 1D Poincaré inequalities on
   `H¹₀(x_l, x_r)`, cellwise `L²` norm and integral decompositions across strict interval
   subdivisions, and piecewise `H¹(x_l, x_r)` / `H¹₀(x_l, x_r)` assembly from cellwise weak or
   classical derivatives.
2. **Coefficient regularity and `H³(x_l, x_r)` calculus**: pointwise multiplication and division
   by uniformly positive functions in `H¹(x_l, x_r)`, `L^∞` bounds for
   `q ∈ C(x_l, x_r) ∩ H¹(x_l, x_r)` and `β ∈ C¹(x_l, x_r) ∩ H²(x_l, x_r)`, and the canonical
   `C²` / weak-third-derivative API for `H³(x_l, x_r)` (`Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3`).

## Main declarations

* `norm_value_le_sub_mul_norm_gradient_of_mem_w1p0`,
  `norm_sq_le_one_add_sq_mul_norm_gradient_sq_of_mem_w1p0`: 1D Poincaré inequalities.
* `setIntegral_Ioo_eq_sum_cell_intervalIntegral`,
  `setIntegral_Ioo_eq_sum_cell_integral`,
  `norm_lp_two_sq_eq_sum_cell_intervalIntegral`,
  `norm_lp_two_sq_eq_sum_cell_integral`,
  `exists_w1p_of_subdivision_weakDeriv`,
  `exists_w1p_of_subdivision_hasDerivAt`,
  `liftSubdivisionH10`: cellwise `L²` decompositions and piecewise `H¹` / `H¹₀`
  constructors on strict interval subdivisions.
* `exists_w1p_mul`, `exists_w1p_inv_of_le`,
  `exists_w1p_div_of_le`, `memLp_top_of_continuousOn_of_exists_w1p`,
  `memLp_top_of_contDiffOn_of_exists_wkp_two`,
  `memLp_top_deriv_of_contDiffOn_of_exists_wkp_two`,
  `exists_w1p_div_of_contDiffOn_of_exists_wkp_two`,
  `exists_w1p_and_memLp_top_deriv_div_self`: `H¹` coefficient algebra and regularity.
* `wkpThreeSecondDerivW1p`, `h3Rep`, `h3Deriv1Rep`,
  `h3Deriv2Rep`, `exists_wkp_three_of_contDiffOn`: `H³(x_l, x_r)` API.

## Source correspondence

* `Third_order_1D_FEM_v1.tex` (`arXiv:2108.06627v1`),
  Sections 1, 2, and 4.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2108_06627

/-! ### Section 1: 1D Interval Sobolev Bridges and Piecewise Gluing -/

section IntervalSobolevBridges

/-- **One-dimensional Poincaré inequality on `H¹₀(x_l, x_r)`.** -/
theorem norm_value_le_sub_mul_norm_gradient_of_mem_w1p0 {xl xr : ℝ}
    {u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    ‖W1p.value u‖ ≤ (xr - xl) * ‖W1p.gradient u‖ := by
  rcases lt_or_ge xl xr with hlr | hge
  · have hL : 0 < xr - xl := sub_pos.2 hlr
    let Ω : Opens ℝ := ⟨Ioo xl xr, isOpen_Ioo⟩
    have : IsFiniteMeasure (volume.restrict (Ω : Set ℝ)) := Real.isFiniteMeasure_restrict_Ioo xl xr
    set N : ℝ := ∫ s in Ioo xl xr, ‖W1p.gradient u s‖
    have hgrad_int : IntegrableOn (fun s ↦ ‖W1p.gradient u s‖) (Ioo xl xr) volume :=
      ((Lp.memLp (W1p.gradient u)).integrable one_le_two).norm
    have hval_ae : ∀ᵐ t ∂volume.restrict (Ω : Set ℝ), ‖W1p.value u t‖ ≤ N := by
      filter_upwards [W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule hu,
        ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht, intervalIntegral.integral_of_le htI.1.le]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans (setIntegral_mono_set hgrad_int
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Ioc_subset_Ioo_right htI.2).eventuallySubset)
    have hN_le : N ≤ (xr - xl) ^ (1 - (2 : ℝ)⁻¹) * ‖W1p.gradient u‖ := by
      have h := Lp.integral_norm_le_mul_norm (W1p.gradient u)
      simp only [Measure.restrict_apply_univ, Opens.coe_mk, Real.volume_Ioo, ENNReal.toReal_ofNat,
        one_div] at h
      rwa [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le] at h
    have hmeas : (measureUnivNNReal (volume.restrict (Ω : Set ℝ)) : ℝ) = xr - xl := by
      rw [measureUnivNNReal, ENNReal.coe_toNNReal_eq_toReal, Measure.restrict_apply_univ,
        Opens.coe_mk, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le]
    have hv_le : ‖W1p.value u‖ ≤ (xr - xl) ^ (2 : ℝ)⁻¹ * N := by
      have h := Lp.norm_le_of_ae_bound (integral_nonneg fun _ ↦ norm_nonneg _) hval_ae
      rwa [hmeas, ENNReal.toReal_ofNat] at h
    calc
      ‖W1p.value u‖ ≤ (xr - xl) ^ (2 : ℝ)⁻¹ * ((xr - xl) ^ (1 - (2 : ℝ)⁻¹) * ‖W1p.gradient u‖) :=
        hv_le.trans (mul_le_mul_of_nonneg_left hN_le (by positivity))
      _ = (xr - xl) * ‖W1p.gradient u‖ := by
        rw [← mul_assoc, ← Real.rpow_add hL, add_sub_cancel, Real.rpow_one]
  · have hzero : volume.restrict (Ioo xl xr) = 0 := by simp [Ioo_eq_empty_of_le hge]
    have hv0 : ‖W1p.value u‖ = 0 := by simp [Lp.norm_def, hzero]
    have hg0 : ‖W1p.gradient u‖ = 0 := by simp [Lp.norm_def, hzero]
    rw [hv0, hg0, mul_zero]

/-- **Full `H¹` Poincaré inequality on `H¹₀(x_l, x_r)`.** -/
theorem norm_sq_le_one_add_sq_mul_norm_gradient_sq_of_mem_w1p0 {xl xr : ℝ}
    {u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    ‖u‖ ^ 2 ≤ (1 + (xr - xl) ^ 2) * ‖W1p.gradient u‖ ^ 2 := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  rcases lt_or_ge xl xr with hlr | hge
  · have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_value_le_sub_mul_norm_gradient_of_mem_w1p0 hu) 2
    nlinarith
  · have hzero : volume.restrict (Ioo xl xr) = 0 := by simp [Ioo_eq_empty_of_le hge]
    have hv0 : ‖W1p.value u‖ = 0 := by simp [Lp.norm_def, hzero]
    have hg0 : ‖W1p.gradient u‖ = 0 := by simp [Lp.norm_def, hzero]
    simp [hv0, hg0]

private lemma sum_intervalIntegral_adjacent {N : ℕ} {s : Fin (N + 2) → ℝ} {f : ℝ → ℝ}
    (hf : ∀ k : Fin (N + 1), IntervalIntegrable f volume (s k.castSucc) (s k.succ)) :
    (∫ x in s 0..s (Fin.last (N + 1)), f x) =
      ∑ k : Fin (N + 1), ∫ x in s k.castSucc..s k.succ, f x := by
  let a : ℕ → ℝ := fun k ↦ if hk : k < N + 2 then s ⟨k, hk⟩ else s (Fin.last (N + 1))
  have ha : ∀ k (hk : k < N + 2), a k = s ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := f) (n := N + 1)
    fun k hk ↦ by rw [ha k (by omega), ha (k + 1) (by omega)]; exact hf ⟨k, hk⟩
  rw [ha 0 (by omega), ha (N + 1) (by omega)] at hsum
  change (∫ x in s ⟨0, by omega⟩..s ⟨N + 1, by omega⟩, f x) = _
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ha k.val (by omega), ha (k.val + 1) (by omega)]; rfl

/-- Cellwise `intervalIntegral` decomposition across a strict interval subdivision. -/
theorem setIntegral_Ioo_eq_sum_cell_intervalIntegral {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Ioo xl xr) volume) :
    (∫ x in Ioo xl xr, h x) = ∑ k : Fin (N + 1), ∫ x in mesh k.castSucc..mesh k.succ, h x := by
  have hsub := hmesh.isIntervalSubdivision
  have hlr : xl < xr := hmesh.lt_of_pos (Nat.succ_pos N)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlr.le,
    ← hsub.apply_zero, ← hsub.apply_last]
  refine sum_intervalIntegral_adjacent fun k ↦ ?_
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hsub.apply_castSucc_le_succ k)]
  exact hh.mono_set (Ioo_subset_Ioo (hsub.mem_Icc k.castSucc).1 (hsub.mem_Icc k.succ).2)

/-- Cellwise `Ioo` set-integral decomposition across a strict interval subdivision. -/
theorem setIntegral_Ioo_eq_sum_cell_integral {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Ioo xl xr) volume) :
    (∫ x in Ioo xl xr, h x) =
      ∑ k : Fin (N + 1), ∫ x in Ioo (mesh k.castSucc) (mesh k.succ), h x := by
  rw [setIntegral_Ioo_eq_sum_cell_intervalIntegral hmesh hh]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_of_le (hmesh.isIntervalSubdivision.apply_castSucc_le_succ k),
    integral_Ioc_eq_integral_Ioo]

/-- **Cellwise `L²` norm decomposition (`intervalIntegral` form).** -/
theorem norm_lp_two_sq_eq_sum_cell_intervalIntegral {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {v : Lp ℝ 2 (volume.restrict (Ioo xl xr))} {g : ℝ → ℝ}
    (hv : (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] g) :
    ‖v‖ ^ 2 = ∑ k : Fin (N + 1), ∫ x in mesh k.castSucc..mesh k.succ, (g x) ^ 2 := by
  have hae : (fun x ↦ ‖v x‖ ^ 2) =ᵐ[volume.restrict (Ioo xl xr)] fun x ↦ (g x) ^ 2 := by
    filter_upwards [hv] with x hx using by rw [hx, Real.norm_eq_abs, sq_abs]
  rw [← Lp.integral_norm_sq_eq_norm_sq v, integral_congr_ae hae]
  exact setIntegral_Ioo_eq_sum_cell_intervalIntegral hmesh
    (((Lp.memLp v).norm.integrable_sq).congr hae)

/-- **Cellwise `L²` norm decomposition (`Ioo` set-integral form).** -/
theorem norm_lp_two_sq_eq_sum_cell_integral {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {v : Lp ℝ 2 (volume.restrict (Ioo xl xr))} {g : ℝ → ℝ}
    (hv : (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] g) :
    ‖v‖ ^ 2 = ∑ k : Fin (N + 1), ∫ x in Ioo (mesh k.castSucc) (mesh k.succ), (g x) ^ 2 := by
  rw [norm_lp_two_sq_eq_sum_cell_intervalIntegral hmesh hv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_of_le (hmesh.isIntervalSubdivision.apply_castSucc_le_succ k),
    integral_Ioc_eq_integral_Ioo]

private theorem hasWeakLineDerivOn_of_subdivision_weakDeriv {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc xl xr))
    (hg' : IntegrableOn g' (Ioo xl xr) volume)
    (hcell : ∀ k : Fin (N + 1),
      HasWeakLineDerivOn volume ⟨Ioo (mesh k.castSucc) (mesh k.succ), isOpen_Ioo⟩ g g' 1) :
    HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩ g g' 1 := by
  have hsub := hmesh.isIntervalSubdivision
  have hlr : xl < xr := hmesh.lt_of_pos (Nat.succ_pos N)
  have hI : IntervalIntegrable g' volume xl xr :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hlr.le).2 hg'
  have hftc : ∀ t ∈ Icc xl xr, g xl + ∫ r in xl..t, g' r = g t := fun t ht ↦ by
    let st : Fin (N + 2) → ℝ := fun i ↦ min (mesh i) t
    have hst_mem : ∀ i : Fin (N + 2), st i ∈ Icc xl xr := fun i ↦
      ⟨le_min (hsub.mem_Icc i).1 ht.1, (min_le_right _ _).trans ht.2⟩
    have hst0 : st 0 = xl := by simp [st, hsub.apply_zero, ht.1]
    have hst_last : st (Fin.last (N + 1)) = t := by simp [st, hsub.apply_last, ht.2]
    have hst_int : ∀ k : Fin (N + 1),
        IntervalIntegrable g' volume (st k.castSucc) (st k.succ) := fun k ↦
      hI.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hlr.le ▸ hst_mem k.castSucc) (uIcc_of_le hlr.le ▸ hst_mem k.succ))
    have hst_cell : ∀ k : Fin (N + 1),
        ∫ r in st k.castSucc..st k.succ, g' r = g (st k.succ) - g (st k.castSucc) := fun k ↦ by
      rcases le_or_gt t (mesh k.castSucc) with htk | htk
      · rw [show st k.castSucc = t from min_eq_right htk,
          show st k.succ = t from min_eq_right (htk.trans (hsub.apply_castSucc_le_succ k)),
          intervalIntegral.integral_same, sub_self]
      · exact (hcell k).integral_eq_sub
          (hg'.mono_set (Ioo_subset_Ioo (hsub.mem_Icc k.castSucc).1 (hsub.mem_Icc k.succ).2))
          (hg.mono (Icc_subset_Icc (hsub.mem_Icc k.castSucc).1 (hsub.mem_Icc k.succ).2))
          EventuallyEq.rfl
          ⟨by simp [st, min_eq_left htk.le], by
            simp [st, min_eq_left htk.le, hsub.apply_castSucc_le_succ k]⟩
          ⟨le_min (hsub.apply_castSucc_le_succ k) htk.le, min_le_left _ _⟩
    have hsum := sum_intervalIntegral_adjacent hst_int
    rw [hst0, hst_last] at hsum
    rw [hsum, Finset.sum_congr rfl fun k _ ↦ hst_cell k,
      Order.sum_sub_apply_of_endpoints g hst0 hst_last, add_sub_cancel]
  have hprim := (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo xl xr, isOpen_Ioo⟩)
    (v := (1 : ℝ)) (g xl)).add (hasWeakLineDerivOn_intervalIntegral_left hg')
  refine (hprim.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add g'))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hftc t (Ioo_subset_Icc_self ht)

/-- Construct `W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2` from `MemLp` value/derivative and
`HasWeakLineDerivOn`. -/
theorem mk_w1p_of_hasWeakLineDerivOn {a b : ℝ} {g g' : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (hg' : MemLp g' 2 (volume.restrict (Ioo a b)))
    (hw : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g' 1) :
    ∃ w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      W1p.value w =ᵐ[volume.restrict (Ioo a b)] g ∧
      W1p.gradient w =ᵐ[volume.restrict (Ioo a b)] g' := by
  have hF : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (hg.toLp g)
      (fun x ↦ innerSL ℝ (hg'.toLp g' x)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hv := hw.smul_direction v
    simp only [smul_eq_mul, mul_one] at hv
    refine (hv.congr_ae hg.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg'.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial]
  refine ⟨W1p.mk (hg.toLp g) (hg'.toLp g') hF, ?_, ?_⟩
  · rw [W1p.value_mk]; exact hg.coeFn_toLp
  · rw [W1p.gradient_mk]; exact hg'.coeFn_toLp

/-- **Piecewise `H¹` / `H¹₀` gluing from cellwise weak derivatives.** -/
theorem exists_w1p_of_subdivision_weakDeriv {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc xl xr))
    (hg' : MemLp g' 2 (volume.restrict (Ioo xl xr)))
    (hcell : ∀ k : Fin (N + 1),
      HasWeakLineDerivOn volume ⟨Ioo (mesh k.castSucc) (mesh k.succ), isOpen_Ioo⟩ g g' 1) :
    ∃ w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value w =ᵐ[volume.restrict (Ioo xl xr)] g ∧
      W1p.gradient w =ᵐ[volume.restrict (Ioo xl xr)] g' ∧
      (∀ t : Icc xl xr, W1p.intervalRepresentativeL hlr w t = g t) ∧
      (g xl = 0 → g xr = 0 → w ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
  have : IsFiniteMeasure (volume.restrict (Ioo xl xr)) := Real.isFiniteMeasure_restrict_Ioo xl xr
  have hg_lp : MemLp g 2 (volume.restrict (Ioo xl xr)) :=
    hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨w, hw_val, hw_grad⟩ := mk_w1p_of_hasWeakLineDerivOn hg_lp hg'
    (hasWeakLineDerivOn_of_subdivision_weakDeriv hmesh hg (hg'.integrable one_le_two) hcell)
  have hw_rep : W1p.intervalRepresentativeL hlr w = ⟨fun t : Icc xl xr ↦ g t, hg.domRestrict⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff hlr w _).2
    filter_upwards [hw_val, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rwa [projIcc_of_mem hlr.le (Ioo_subset_Icc_self hxI)]
  refine ⟨w, hw_val, hw_grad, fun t ↦ congrArg (fun φ : C(Icc xl xr, ℝ) ↦ φ t) hw_rep,
    fun hxl hxr ↦ ?_⟩
  rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hlr, W1p.intervalTraceL_apply,
    hw_rep]
  exact Prod.ext hxl hxr

/-- Classical cellwise differentiability on each open cell implies `HasWeakLineDerivOn`. -/
theorem hasWeakLineDerivOn_cell_of_hasDerivAt {N : ℕ} {xl xr : ℝ}
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc xl xr))
    (hg' : MemLp g' 2 (volume.restrict (Ioo xl xr)))
    (hcell : ∀ k : Fin (N + 1), ∀ x ∈ Ioo (mesh k.castSucc) (mesh k.succ), HasDerivAt g (g' x) x)
    (k : Fin (N + 1)) :
    HasWeakLineDerivOn volume ⟨Ioo (mesh k.castSucc) (mesh k.succ), isOpen_Ioo⟩ g g' 1 := by
  have hsub := hmesh.isIntervalSubdivision
  have : IsFiniteMeasure (volume.restrict (Ioo xl xr)) := Real.isFiniteMeasure_restrict_Ioo xl xr
  have hIoo_sub : Ioo (mesh k.castSucc) (mesh k.succ) ⊆ Ioo xl xr :=
    Ioo_subset_Ioo (hsub.mem_Icc k.castSucc).1 (hsub.mem_Icc k.succ).2
  have hIcc_sub : Icc (mesh k.castSucc) (mesh k.succ) ⊆ Icc xl xr :=
    Icc_subset_Icc (hsub.mem_Icc k.castSucc).1 (hsub.mem_Icc k.succ).2
  have hg'_int : IntegrableOn g' (Ioo xl xr) volume := hg'.integrable one_le_two
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    ((hg.mono (Ioo_subset_Icc_self.trans hIcc_sub)).locallyIntegrableOn measurableSet_Ioo)
    (hg'_int.mono_set hIoo_sub).locallyIntegrableOn fun x hx ↦ ?_
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hcell k x hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)

/-- **Piecewise `H¹` / `H¹₀` gluing from cellwise classical derivatives.** -/
theorem exists_w1p_of_subdivision_hasDerivAt {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc xl xr))
    (hg' : MemLp g' 2 (volume.restrict (Ioo xl xr)))
    (hcell : ∀ k : Fin (N + 1), ∀ x ∈ Ioo (mesh k.castSucc) (mesh k.succ), HasDerivAt g (g' x) x) :
    ∃ w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value w =ᵐ[volume.restrict (Ioo xl xr)] g ∧
      W1p.gradient w =ᵐ[volume.restrict (Ioo xl xr)] g' ∧
      (∀ t : Icc xl xr, W1p.intervalRepresentativeL hlr w t = g t) ∧
      (g xl = 0 → g xr = 0 → w ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :=
  exists_w1p_of_subdivision_weakDeriv hlr hmesh hg hg'
    (hasWeakLineDerivOn_cell_of_hasDerivAt hmesh hg hg' hcell)

/-- Canonical lift of a zero-boundary continuous function with cellwise weak derivative `g' ∈ L²`
on a strict subdivision `mesh` to `W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2`. -/
def liftSubdivisionH10 {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc xl xr))
    (hg' : MemLp g' 2 (volume.restrict (Ioo xl xr)))
    (hcell : ∀ k : Fin (N + 1),
      HasWeakLineDerivOn volume ⟨Ioo (mesh k.castSucc) (mesh k.succ), isOpen_Ioo⟩ g g' 1)
    (hxl : g xl = 0) (hxr : g xr = 0) :
    W1p0 volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  ⟨(exists_w1p_of_subdivision_weakDeriv hlr hmesh hg hg' hcell).choose,
    (exists_w1p_of_subdivision_weakDeriv hlr hmesh hg hg' hcell).choose_spec.2.2.2 hxl hxr⟩

/-- Value, gradient, and continuous-representative specification for `liftSubdivisionH10`. -/
theorem liftSubdivisionH10_spec {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc xl xr))
    (hg' : MemLp g' 2 (volume.restrict (Ioo xl xr)))
    (hcell : ∀ k : Fin (N + 1),
      HasWeakLineDerivOn volume ⟨Ioo (mesh k.castSucc) (mesh k.succ), isOpen_Ioo⟩ g g' 1)
    (hxl : g xl = 0) (hxr : g xr = 0) :
    W1p.value (liftSubdivisionH10 hlr hmesh hg hg' hcell hxl hxr :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)] g ∧
      W1p.gradient (liftSubdivisionH10 hlr hmesh hg hg' hcell hxl hxr :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)] g' ∧
      ∀ t : Icc xl xr,
        W1p.intervalRepresentativeL hlr
          (liftSubdivisionH10 hlr hmesh hg hg' hcell hxl hxr :
            W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) t = g t := by
  have h := (exists_w1p_of_subdivision_weakDeriv hlr hmesh hg hg' hcell).choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Almost-everywhere value formula for `liftSubdivisionH10`. -/
theorem value_liftSubdivisionH10_ae {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc xl xr))
    (hg' : MemLp g' 2 (volume.restrict (Ioo xl xr)))
    (hcell : ∀ k : Fin (N + 1),
      HasWeakLineDerivOn volume ⟨Ioo (mesh k.castSucc) (mesh k.succ), isOpen_Ioo⟩ g g' 1)
    (hxl : g xl = 0) (hxr : g xr = 0) :
    W1p.value (liftSubdivisionH10 hlr hmesh hg hg' hcell hxl hxr :
      W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)] g :=
  (liftSubdivisionH10_spec hlr hmesh hg hg' hcell hxl hxr).1

/-- Almost-everywhere weak-gradient formula for `liftSubdivisionH10`. -/
theorem gradient_liftSubdivisionH10_ae {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc xl xr))
    (hg' : MemLp g' 2 (volume.restrict (Ioo xl xr)))
    (hcell : ∀ k : Fin (N + 1),
      HasWeakLineDerivOn volume ⟨Ioo (mesh k.castSucc) (mesh k.succ), isOpen_Ioo⟩ g g' 1)
    (hxl : g xl = 0) (hxr : g xr = 0) :
    W1p.gradient (liftSubdivisionH10 hlr hmesh hg hg' hcell hxl hxr :
      W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) =ᵐ[volume.restrict (Ioo xl xr)] g' :=
  (liftSubdivisionH10_spec hlr hmesh hg hg' hcell hxl hxr).2.1

/-- Pointwise continuous representative formula for `liftSubdivisionH10`. -/
@[grind =]
theorem intervalRepresentativeL_liftSubdivisionH10 {N : ℕ} {xl xr : ℝ} (hlr : xl < xr)
    {mesh : Fin (N + 2) → ℝ} (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc xl xr))
    (hg' : MemLp g' 2 (volume.restrict (Ioo xl xr)))
    (hcell : ∀ k : Fin (N + 1),
      HasWeakLineDerivOn volume ⟨Ioo (mesh k.castSucc) (mesh k.succ), isOpen_Ioo⟩ g g' 1)
    (hxl : g xl = 0) (hxr : g xr = 0) (t : Icc xl xr) :
    W1p.intervalRepresentativeL hlr
      (liftSubdivisionH10 hlr hmesh hg hg' hcell hxl hxr :
        W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) t = g t :=
  (liftSubdivisionH10_spec hlr hmesh hg hg' hcell hxl hxr).2.2 t

end IntervalSobolevBridges

/-! ### Section 2: Coefficient Regularity and `H³(x_l, x_r)` Calculus API -/

section CoefficientRegularityAndH3

/-- Pointwise multiplication in `H¹(xl, xr)` (`xl < xr`) with the weak Leibniz rule. -/
theorem exists_w1p_mul {xl xr : ℝ} (hlr : xl < xr)
    (u v : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    ∃ w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value w =ᵐ[volume.restrict (Ioo xl xr)] (fun x ↦ W1p.value u x * W1p.value v x) ∧
      W1p.gradient w =ᵐ[volume.restrict (Ioo xl xr)]
        fun x ↦ W1p.gradient u x * W1p.value v x + W1p.value u x * W1p.gradient v x := by
  have hu_top : MemLp (W1p.value u : ℝ → ℝ) ∞ (volume.restrict (Ioo xl xr)) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable (W1p.value u))
      ‖W1p.intervalRepresentativeL hlr u‖
      ((W1p.value_ae_eq_intervalRepresentativeL hlr u).mono fun x hx ↦ by
        rw [hx]; exact (W1p.intervalRepresentativeL hlr u).norm_coe_le_norm _)
  have hv_top : MemLp (W1p.value v : ℝ → ℝ) ∞ (volume.restrict (Ioo xl xr)) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable (W1p.value v))
      ‖W1p.intervalRepresentativeL hlr v‖
      ((W1p.value_ae_eq_intervalRepresentativeL hlr v).mono fun x hx ↦ by
        rw [hx]; exact (W1p.intervalRepresentativeL hlr v).norm_coe_le_norm _)
  have hval_lp := MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hu_top (Lp.memLp (W1p.value v))
  have hgrad1_lp : MemLp (fun x ↦ W1p.gradient u x * W1p.value v x) 2
      (volume.restrict (Ioo xl xr)) := by
    simpa only [mul_comm] using
      MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hv_top (Lp.memLp (W1p.gradient u))
  have hgrad2_lp := MemLp.fun_mul (p := ∞) (q := 2) (r := 2) hu_top (Lp.memLp (W1p.gradient v))
  have hfu : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
      (W1p.value u) (W1p.gradient u) 1 := by
    simpa using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
  have hfv : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
      (W1p.value v) (W1p.gradient v) 1 := by
    simpa using (W1p.hasWeakFDerivOn v).hasWeakLineDerivOn (1 : ℝ)
  have hprod : HasWeakLineDerivOn volume ⟨Ioo xl xr, isOpen_Ioo⟩
      (fun x ↦ W1p.value u x * W1p.value v x)
      (fun x ↦ W1p.gradient u x * W1p.value v x + W1p.value u x * W1p.gradient v x) 1 := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      hfu.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2) (q := 2) (q' := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le
        ENNReal.inv_two_add_inv_two.le hfv
        (fun _ _ hK ↦ (Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hK le_rfl))
        (fun _ _ hK ↦ (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hK le_rfl))
        (fun _ _ hK ↦ (Lp.memLp (W1p.value v)).mono_measure (Measure.restrict_mono hK le_rfl))
        (fun _ _ hK ↦ (Lp.memLp (W1p.gradient v)).mono_measure (Measure.restrict_mono hK le_rfl))
  exact mk_w1p_of_hasWeakLineDerivOn hval_lp (hgrad1_lp.add hgrad2_lp) hprod

/-- Reciprocal of a uniformly positive function in `H¹(xl, xr)`. -/
theorem exists_w1p_inv_of_le {xl xr β₀ : ℝ} (hβ₀ : 0 < β₀)
    {u : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hu : ∀ᵐ x ∂volume.restrict (Ioo xl xr), β₀ ≤ W1p.value u x) :
    ∃ w : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value w =ᵐ[volume.restrict (Ioo xl xr)] (fun x ↦ (W1p.value u x)⁻¹) ∧
      W1p.gradient w =ᵐ[volume.restrict (Ioo xl xr)]
        fun x ↦ -((W1p.value u x) ^ 2)⁻¹ * W1p.gradient u x := by
  obtain ⟨w, hwv, hwg⟩ :=
    W1p.exists_value_gradient_ae_eq_rpow (p := 2) (by norm_num) hβ₀ (r := -1) (by norm_num) hu
  refine ⟨w, hwv.mono fun x hx ↦ ?_, ?_⟩
  · dsimp only at hx ⊢; rw [hx, Real.rpow_neg_one]
  · filter_upwards [hwg, hu] with x hx hux
    rw [hx, smul_eq_mul, show (-1 - 1 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg (hβ₀.trans_le hux).le, Real.rpow_two]; ring

/-- Quotient in `H¹(xl, xr)` by an `H¹` denominator bounded below by `β₀ > 0`. -/
theorem exists_w1p_div_of_le {xl xr β₀ : ℝ} (hlr : xl < xr) (hβ₀ : 0 < β₀)
    {g β : ℝ → ℝ} {G B : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hG : W1p.value G =ᵐ[volume.restrict (Ioo xl xr)] g)
    (hB : W1p.value B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x) :
    ∃ R : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value R =ᵐ[volume.restrict (Ioo xl xr)] (fun x ↦ g x / β x) ∧
      W1p.gradient R =ᵐ[volume.restrict (Ioo xl xr)]
        fun x ↦ (W1p.gradient G x * β x - g x * W1p.gradient B x) / (β x) ^ 2 := by
  have hB_ge : ∀ᵐ x ∂volume.restrict (Ioo xl xr), β₀ ≤ W1p.value B x := by
    filter_upwards [hB, ae_restrict_mem measurableSet_Ioo] with x hx hxI using hx ▸ hβ_ge x hxI
  obtain ⟨W_inv, hinv_val, hinv_grad⟩ := exists_w1p_inv_of_le hβ₀ hB_ge
  obtain ⟨R, hR_val, hR_grad⟩ := exists_w1p_mul hlr G W_inv
  refine ⟨R, ?_, ?_⟩
  · filter_upwards [hR_val, hG, hB, hinv_val] with x h1 h2 h3 h4
    rw [h1, h2, h4, h3, div_eq_mul_inv]
  · filter_upwards [hR_grad, hG, hB, hinv_val, hinv_grad, ae_restrict_mem measurableSet_Ioo]
      with x h1 h2 h3 h4 h5 hxI
    rw [h1, h2, h4, h5, h3]; field_simp [(hβ₀.trans_le (hβ_ge x hxI)).ne']; ring

/-- Agreement of continuous `q` on `(xl, xr)` with `W1p.intervalRepresentativeL`. -/
theorem eqOn_intervalRepresentativeL_of_continuousOn {xl xr : ℝ} (hlr : xl < xr)
    {q : ℝ → ℝ} (hq : ContinuousOn q (Ioo xl xr))
    {Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2}
    (hQ : W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q) :
    EqOn q (fun x ↦ W1p.intervalRepresentativeL hlr Q (projIcc xl xr hlr.le x)) (Ioo xl xr) :=
  Measure.eqOn_open_of_ae_eq
    (hQ.symm.trans (W1p.value_ae_eq_intervalRepresentativeL hlr Q)) isOpen_Ioo hq
    ((W1p.intervalRepresentativeL hlr Q).continuous.comp continuous_projIcc).continuousOn

/-- Every `q ∈ C(xl, xr) ∩ H¹(xl, xr)` is uniformly bounded on `(xl, xr)`. -/
theorem exists_abs_le_of_continuousOn_of_exists_w1p {xl xr : ℝ} (hlr : xl < xr)
    {q : ℝ → ℝ} (hq : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q) :
    ∃ M ≥ 0, ∀ x ∈ Ioo xl xr, |q x| ≤ M := by
  obtain ⟨Q, hQ⟩ := hQ
  refine ⟨‖W1p.intervalRepresentativeL hlr Q‖, norm_nonneg _, fun x hx ↦ ?_⟩
  rw [eqOn_intervalRepresentativeL_of_continuousOn hlr hq hQ hx, ← Real.norm_eq_abs]
  exact (W1p.intervalRepresentativeL hlr Q).norm_coe_le_norm _

/-- Every `q ∈ C(xl, xr) ∩ H¹(xl, xr)` belongs to `L^∞(xl, xr)`. -/
theorem memLp_top_of_continuousOn_of_exists_w1p {xl xr : ℝ} (hlr : xl < xr)
    {q : ℝ → ℝ} (hq : ContinuousOn q (Ioo xl xr))
    (hQ : ∃ Q : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value Q =ᵐ[volume.restrict (Ioo xl xr)] q) :
    MemLp q ∞ (volume.restrict (Ioo xl xr)) := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuousOn_of_exists_w1p hlr hq hQ
  refine memLp_top_of_bound (hq.aestronglyMeasurable measurableSet_Ioo) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [Real.norm_eq_abs] using hM x hx

/-- Agreement of `β ∈ C¹(xl, xr)` with `W1p.intervalRepresentativeL` of `B ∈ H²(xl, xr)`. -/
theorem eqOn_wkp_two_of_contDiffOn {xl xr : ℝ} (hlr : xl < xr)
    {β : ℝ → ℝ} (hβ : ContDiffOn ℝ 1 β (Ioo xl xr))
    {B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2}
    (hB : Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β) :
    EqOn β
      (fun x ↦ W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 B) (projIcc xl xr hlr.le x))
      (Ioo xl xr) :=
  eqOn_intervalRepresentativeL_of_continuousOn hlr hβ.continuousOn
    (by rwa [Wkp.value_lowerOrder_one])

/-- Agreement of `deriv β` on `(xl, xr)` with `Wkp.derivIntervalRepresentativeL` of `B ∈ H²`. -/
theorem eqOn_deriv_wkp_two_of_contDiffOn {xl xr : ℝ} (hlr : xl < xr)
    {β : ℝ → ℝ} (hβ : ContDiffOn ℝ 1 β (Ioo xl xr))
    {B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2}
    (hB : Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β) :
    EqOn (deriv β)
      (fun x ↦ Wkp.derivIntervalRepresentativeL hlr B (projIcc xl xr hlr.le x))
      (Ioo xl xr) := fun x hx ↦ by
  have hnhds : β =ᶠ[𝓝 x]
      fun t ↦ W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 B) (projIcc xl xr hlr.le t) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦
      eqOn_wkp_two_of_contDiffOn hlr hβ hB ht
  rw [hnhds.deriv_eq, (Wkp.hasDerivAt_intervalRepresentativeL hlr B hx).deriv]
  dsimp only
  rw [projIcc_of_mem hlr.le (Ioo_subset_Icc_self hx)]

/-- Every `β ∈ C¹(xl, xr) ∩ H²(xl, xr)` belongs to `L^∞(xl, xr)`. -/
theorem memLp_top_of_contDiffOn_of_exists_wkp_two {xl xr : ℝ} (hlr : xl < xr)
    {β : ℝ → ℝ} (hβ : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β) :
    MemLp β ∞ (volume.restrict (Ioo xl xr)) := by
  obtain ⟨B, hB⟩ := hB
  exact memLp_top_of_continuousOn_of_exists_w1p hlr hβ.continuousOn
    ⟨Wkp.lowerOrder 1 B, by rwa [Wkp.value_lowerOrder_one]⟩

/-- Uniform bound on `deriv β` for `β ∈ C¹(xl, xr) ∩ H²(xl, xr)`. -/
theorem exists_abs_deriv_le_of_contDiffOn_of_exists_wkp_two {xl xr : ℝ} (hlr : xl < xr)
    {β : ℝ → ℝ} (hβ : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β) :
    ∃ M ≥ 0, ∀ x ∈ Ioo xl xr, |deriv β x| ≤ M := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨‖Wkp.derivIntervalRepresentativeL hlr B‖, norm_nonneg _, fun x hx ↦ ?_⟩
  rw [eqOn_deriv_wkp_two_of_contDiffOn hlr hβ hB hx, ← Real.norm_eq_abs]
  exact (Wkp.derivIntervalRepresentativeL hlr B).norm_coe_le_norm _

/-- For `β ∈ C¹(xl, xr) ∩ H²(xl, xr)`, `deriv β` belongs to `L^∞(xl, xr)`. -/
theorem memLp_top_deriv_of_contDiffOn_of_exists_wkp_two {xl xr : ℝ} (hlr : xl < xr)
    {β : ℝ → ℝ} (hβ : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β) :
    MemLp (deriv β) ∞ (volume.restrict (Ioo xl xr)) := by
  obtain ⟨M, _, hM⟩ := exists_abs_deriv_le_of_contDiffOn_of_exists_wkp_two hlr hβ hB
  refine memLp_top_of_bound
    ((hβ.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).aestronglyMeasurable measurableSet_Ioo)
    M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [Real.norm_eq_abs] using hM x hx

/-- Division in `H¹(xl, xr)` by `β ∈ C¹(xl, xr) ∩ H²(xl, xr)` with `β ≥ β₀ > 0`. -/
theorem exists_w1p_div_of_contDiffOn_of_exists_wkp_two {xl xr β₀ : ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    {β g : ℝ → ℝ}
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x)
    (hG : ∃ G : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value G =ᵐ[volume.restrict (Ioo xl xr)] g) :
    ∃ R : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value R =ᵐ[volume.restrict (Ioo xl xr)] fun x ↦ g x / β x := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨G, hG⟩ := hG
  have hlow : W1p.value (Wkp.lowerOrder 1 B) =ᵐ[volume.restrict (Ioo xl xr)] β := by
    rwa [Wkp.value_lowerOrder_one]
  obtain ⟨R, hR, -⟩ := exists_w1p_div_of_le hlr hβ₀ hG hlow hβ_ge
  exact ⟨R, hR⟩

/-- `H¹(xl, xr)` and `L^∞(xl, xr)` membership of `deriv β / β` under `β ≥ β₀ > 0`. -/
theorem exists_w1p_and_memLp_top_deriv_div_self {xl xr β₀ : ℝ}
    (hlr : xl < xr) (hβ₀ : 0 < β₀)
    {β : ℝ → ℝ} (hβ : ContDiffOn ℝ 1 β (Ioo xl xr))
    (hB : ∃ B : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 B =ᵐ[volume.restrict (Ioo xl xr)] β)
    (hβ_ge : ∀ x ∈ Ioo xl xr, β₀ ≤ β x) :
    (∃ R : W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2,
      W1p.value R =ᵐ[volume.restrict (Ioo xl xr)] fun x ↦ deriv β x / β x) ∧
    MemLp (fun x ↦ deriv β x / β x) ∞ (volume.restrict (Ioo xl xr)) ∧
    ∃ M ≥ 0, ∀ x ∈ Ioo xl xr, |deriv β x / β x| ≤ M := by
  obtain ⟨Md, hMd0, hMd⟩ := exists_abs_deriv_le_of_contDiffOn_of_exists_wkp_two hlr hβ hB
  obtain ⟨B, hB_ae⟩ := hB
  have hd_eq := eqOn_deriv_wkp_two_of_contDiffOn hlr hβ hB_ae
  have hd_w1p : W1p.value (Wkp.derivW1pL xl xr 2 B) =ᵐ[volume.restrict (Ioo xl xr)] deriv β := by
    rw [Wkp.value_derivW1pL]
    filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hlr B,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI using hx.trans (hd_eq hxI).symm
  have hlow_ae : W1p.value (Wkp.lowerOrder 1 B) =ᵐ[volume.restrict (Ioo xl xr)] β := by
    rwa [Wkp.value_lowerOrder_one]
  obtain ⟨R, hR, -⟩ := exists_w1p_div_of_le hlr hβ₀ hd_w1p hlow_ae hβ_ge
  have hbnd : ∀ x ∈ Ioo xl xr, |deriv β x / β x| ≤ Md / β₀ := fun x hx ↦ by
    rw [abs_div, abs_of_pos (hβ₀.trans_le (hβ_ge x hx))]
    exact div_le_div₀ hMd0 (hMd x hx) hβ₀ (hβ_ge x hx)
  have hcont : ContinuousOn (fun x ↦ deriv β x / β x) (Ioo xl xr) :=
    (hβ.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).div hβ.continuousOn
      fun x hx ↦ (hβ₀.trans_le (hβ_ge x hx)).ne'
  refine ⟨⟨R, hR⟩, memLp_top_of_bound (hcont.aestronglyMeasurable measurableSet_Ioo) (Md / β₀) ?_,
    ⟨Md / β₀, div_nonneg hMd0 hβ₀.le, hbnd⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [Real.norm_eq_abs] using hbnd x hx

private def evalOneCLM : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)

private def evalOneTwoCLM : (ℝ →L[ℝ] (ℝ →L[ℝ] ℝ)) →L[ℝ] ℝ :=
  evalOneCLM.comp (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ))

private lemma opNorm_evalOneCLM_le : ‖evalOneCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
    rw [one_mul]; change ‖A 1‖ ≤ ‖A‖; simpa using A.le_opNorm (1 : ℝ)

private lemma opNorm_evalOneTwoCLM_le : ‖evalOneTwoCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ by
    rw [one_mul]
    exact ((B 1).le_opNorm 1).trans ((mul_le_mul_of_nonneg_right (B.le_opNorm 1)
      (norm_nonneg _)).trans_eq (by simp))

/-- The weak second derivative `u'' ∈ H¹(xl, xr)` of `u ∈ H³(xl, xr) = Wkp ... 2 3`. -/
def wkpThreeSecondDerivW1p (xl xr : ℝ) (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    W1p volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 :=
  let g₂ := evalOneCLM.compLpL 2 (volume.restrict (Ioo xl xr))
    (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 u))
  let g₃ := evalOneTwoCLM.compLpL 2 (volume.restrict (Ioo xl xr)) (Wkp.iteratedGradient 2 u)
  W1p.mk g₂ g₃ <| by
    refine (((Wkp.hasWeakFDerivOn_iteratedGradient 1 u).clm_comp evalOneCLM).congr_ae
      ?_).congr_ae_deriv ?_
    · exact (evalOneCLM.coeFn_compLpL (μ := volume.restrict (Ioo xl xr)) (p := 2)
        (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 u))).symm
    · filter_upwards [evalOneTwoCLM.coeFn_compLpL (μ := volume.restrict (Ioo xl xr)) (p := 2)
        (Wkp.iteratedGradient 2 u)] with x hx
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [hx, ContinuousLinearMap.comp_apply, innerSL_apply_apply, RCLike.inner_apply,
        conj_trivial]
      change Wkp.iteratedGradient 2 u x v 1 = v * Wkp.iteratedGradient 2 u x 1 1
      have hv : Wkp.iteratedGradient 2 u x v = v • Wkp.iteratedGradient 2 u x 1 := by
        simpa only [smul_eq_mul, mul_one] using map_smul (Wkp.iteratedGradient 2 u x) v (1 : ℝ)
      rw [hv, smul_apply, smul_eq_mul]

/-- Almost-everywhere value formula for `wkpThreeSecondDerivW1p`. -/
theorem value_wkpThreeSecondDerivW1p_ae {xl xr : ℝ}
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    (W1p.value (wkpThreeSecondDerivW1p xl xr u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 u) x 1 := by
  rw [wkpThreeSecondDerivW1p, W1p.value_mk]
  exact evalOneCLM.coeFn_compLpL (μ := volume.restrict (Ioo xl xr)) (p := 2)
    (Wkp.iteratedGradient 1 (Wkp.lowerOrder 2 u))

/-- Exact `L²` equality between `W1p.value (wkpThreeSecondDerivW1p xl xr u)` and
`W1p.gradient (Wkp.derivW1pL xl xr 2 (Wkp.lowerOrder 2 u))`. -/
theorem value_wkpThreeSecondDerivW1p_eq_gradient_derivW1pL {xl xr : ℝ}
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    W1p.value (wkpThreeSecondDerivW1p xl xr u) =
      W1p.gradient (Wkp.derivW1pL xl xr 2 (Wkp.lowerOrder 2 u)) :=
  Lp.ext ((value_wkpThreeSecondDerivW1p_ae u).trans
    (Wkp.gradient_derivW1pL_ae (Wkp.lowerOrder 2 u)).symm)

/-- Almost-everywhere weak-gradient formula for `wkpThreeSecondDerivW1p`. -/
theorem gradient_wkpThreeSecondDerivW1p_ae {xl xr : ℝ}
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    (W1p.gradient (wkpThreeSecondDerivW1p xl xr u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      fun x ↦ Wkp.iteratedGradient 2 u x 1 1 := by
  rw [wkpThreeSecondDerivW1p, W1p.gradient_mk]
  exact evalOneTwoCLM.coeFn_compLpL (μ := volume.restrict (Ioo xl xr)) (p := 2)
    (Wkp.iteratedGradient 2 u)

/-- `L²` norm bound for `W1p.gradient (wkpThreeSecondDerivW1p xl xr u)`. -/
theorem norm_gradient_wkpThreeSecondDerivW1p_le {xl xr : ℝ}
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    ‖W1p.gradient (wkpThreeSecondDerivW1p xl xr u)‖ ≤ ‖u‖ := by
  rw [wkpThreeSecondDerivW1p, W1p.gradient_mk]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans <|
    (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := volume.restrict (Ioo xl xr))
        (L := evalOneTwoCLM)).trans opNorm_evalOneTwoCLM_le) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (Wkp.norm_iteratedGradient_le 2 u)

/-- `L²` norm bound for `W1p.value (wkpThreeSecondDerivW1p xl xr u)`. -/
theorem norm_value_wkpThreeSecondDerivW1p_le {xl xr : ℝ}
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    ‖W1p.value (wkpThreeSecondDerivW1p xl xr u)‖ ≤ ‖u‖ := by
  rw [wkpThreeSecondDerivW1p, W1p.value_mk]
  exact (((ContinuousLinearMap.le_opNorm _ _).trans <|
    (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.norm_compLpL_le (p := 2) (μ := volume.restrict (Ioo xl xr))
        (L := evalOneCLM)).trans opNorm_evalOneCLM_le) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (Wkp.norm_iteratedGradient_le 1 (Wkp.lowerOrder 2 u))).trans
    (Wkp.norm_lowerOrder_le 2 u)

/-- Canonical continuous representative on `ℝ` of `u ∈ H³(xl, xr)`. -/
def h3Rep {xl xr : ℝ} (hlr : xl < xr) (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) (x : ℝ) : ℝ :=
  W1p.intervalRepresentativeL hlr (Wkp.firstOrder 2 u) (projIcc xl xr hlr.le x)

/-- Definitional formula for `h3Rep`. -/
theorem h3Rep_def {xl xr : ℝ} (hlr : xl < xr) (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (x : ℝ) : h3Rep hlr u x =
      W1p.intervalRepresentativeL hlr (Wkp.firstOrder 2 u) (projIcc xl xr hlr.le x) := by rfl

/-- Canonical continuous first-derivative representative on `ℝ` of `u ∈ H³(xl, xr)`. -/
def h3Deriv1Rep {xl xr : ℝ} (hlr : xl < xr) (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (x : ℝ) : ℝ :=
  Wkp.derivIntervalRepresentativeL hlr (Wkp.lowerOrder 2 u) (projIcc xl xr hlr.le x)

/-- Definitional formula for `h3Deriv1Rep`. -/
theorem h3Deriv1Rep_def {xl xr : ℝ} (hlr : xl < xr) (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (x : ℝ) : h3Deriv1Rep hlr u x =
      Wkp.derivIntervalRepresentativeL hlr (Wkp.lowerOrder 2 u) (projIcc xl xr hlr.le x) := by rfl

/-- Canonical continuous second-derivative representative on `ℝ` of `u ∈ H³(xl, xr)`. -/
def h3Deriv2Rep {xl xr : ℝ} (hlr : xl < xr) (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (x : ℝ) : ℝ :=
  W1p.intervalRepresentativeL hlr (wkpThreeSecondDerivW1p xl xr u) (projIcc xl xr hlr.le x)

/-- Definitional formula for `h3Deriv2Rep`. -/
theorem h3Deriv2Rep_def {xl xr : ℝ} (hlr : xl < xr) (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3)
    (x : ℝ) : h3Deriv2Rep hlr u x =
      W1p.intervalRepresentativeL hlr (wkpThreeSecondDerivW1p xl xr u)
        (projIcc xl xr hlr.le x) := by rfl

/-- Almost everywhere on `(xl, xr)`, `Wkp.value 3 u` agrees with `h3Rep hlr u`. -/
theorem value_ae_eq_h3Rep {xl xr : ℝ} (hlr : xl < xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    (Wkp.value 3 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)] h3Rep hlr u := by
  rw [← Wkp.value_firstOrder 2 u]
  exact W1p.value_ae_eq_intervalRepresentativeL hlr (Wkp.firstOrder 2 u)

/-- Almost everywhere on `(xl, xr)`, `W1p.gradient (Wkp.firstOrder 2 u)` agrees with `h3Deriv1Rep`.
-/
theorem gradient_firstOrder_ae_eq_h3Deriv1Rep {xl xr : ℝ} (hlr : xl < xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    (W1p.gradient (Wkp.firstOrder 2 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      h3Deriv1Rep hlr u := by
  rw [Wkp.firstOrder_succ, Wkp.firstOrder_one]
  exact Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hlr (Wkp.lowerOrder 2 u)

/-- Almost everywhere on `(xl, xr)`, `W1p.value (wkpThreeSecondDerivW1p xl xr u)` agrees with
`h3Deriv2Rep`. -/
theorem value_wkpThreeSecondDerivW1p_ae_eq_h3Deriv2Rep {xl xr : ℝ} (hlr : xl < xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) :
    (W1p.value (wkpThreeSecondDerivW1p xl xr u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo xl xr)]
      h3Deriv2Rep hlr u :=
  W1p.value_ae_eq_intervalRepresentativeL hlr (wkpThreeSecondDerivW1p xl xr u)

/-- Continuity of `h3Rep`. -/
theorem continuous_h3Rep {xl xr : ℝ} (hlr : xl < xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) : Continuous (h3Rep hlr u) :=
  (W1p.intervalRepresentativeL hlr (Wkp.firstOrder 2 u)).continuous.comp continuous_projIcc

/-- Continuity of `h3Deriv1Rep`. -/
theorem continuous_h3Deriv1Rep {xl xr : ℝ} (hlr : xl < xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) : Continuous (h3Deriv1Rep hlr u) :=
  (Wkp.derivIntervalRepresentativeL hlr (Wkp.lowerOrder 2 u)).continuous.comp continuous_projIcc

/-- Continuity of `h3Deriv2Rep`. -/
theorem continuous_h3Deriv2Rep {xl xr : ℝ} (hlr : xl < xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) : Continuous (h3Deriv2Rep hlr u) :=
  (W1p.intervalRepresentativeL hlr (wkpThreeSecondDerivW1p xl xr u)).continuous.comp
    continuous_projIcc

private lemma intervalIntegral_congr_of_ae_Ioo {xl xr : ℝ} {f g : ℝ → ℝ}
    (hae : f =ᵐ[volume.restrict (Ioo xl xr)] g) {s t : ℝ}
    (hs : s ∈ Icc xl xr) (ht : t ∈ Icc xl xr) :
    ∫ r in s..t, f r = ∫ r in s..t, g r := by
  have hae_Icc : f =ᵐ[volume.restrict (Icc xl xr)] g := by rwa [← restrict_Ioo_eq_restrict_Icc]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hae_Icc] with r hr hrI
  exact hr ((uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)) hrI)

/-- Fundamental theorem of calculus for `h3Rep` on `[xl, xr]`. -/
theorem h3Rep_sub_eq_intervalIntegral {xl xr : ℝ} (hlr : xl < xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) {s t : ℝ}
    (hs : s ∈ Icc xl xr) (ht : t ∈ Icc xl xr) :
    h3Rep hlr u t - h3Rep hlr u s = ∫ r in s..t, h3Deriv1Rep hlr u r := by
  rw [h3Rep_def, h3Rep_def, projIcc_of_mem hlr.le hs, projIcc_of_mem hlr.le ht,
    ← W1p.integral_gradient_eq_intervalRepresentativeL_sub hlr (Wkp.firstOrder 2 u) ⟨s, hs⟩
      ⟨t, ht⟩]
  exact intervalIntegral_congr_of_ae_Ioo (gradient_firstOrder_ae_eq_h3Deriv1Rep hlr u) hs ht

/-- Fundamental theorem of calculus for `h3Deriv1Rep` on `[xl, xr]`. -/
theorem h3Deriv1Rep_sub_eq_intervalIntegral {xl xr : ℝ} (hlr : xl < xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) {s t : ℝ}
    (hs : s ∈ Icc xl xr) (ht : t ∈ Icc xl xr) :
    h3Deriv1Rep hlr u t - h3Deriv1Rep hlr u s = ∫ r in s..t, h3Deriv2Rep hlr u r := by
  rw [h3Deriv1Rep_def, h3Deriv1Rep_def, Wkp.derivIntervalRepresentativeL_def,
    projIcc_of_mem hlr.le hs, projIcc_of_mem hlr.le ht,
    ← W1p.integral_gradient_eq_intervalRepresentativeL_sub hlr
      (Wkp.derivW1pL xl xr 2 (Wkp.lowerOrder 2 u)) ⟨s, hs⟩ ⟨t, ht⟩,
    ← value_wkpThreeSecondDerivW1p_eq_gradient_derivW1pL u]
  exact intervalIntegral_congr_of_ae_Ioo (value_wkpThreeSecondDerivW1p_ae_eq_h3Deriv2Rep hlr u)
    hs ht

/-- Fundamental theorem of calculus for `h3Deriv2Rep` on `[xl, xr]`. -/
theorem h3Deriv2Rep_sub_eq_intervalIntegral {xl xr : ℝ} (hlr : xl < xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) {s t : ℝ}
    (hs : s ∈ Icc xl xr) (ht : t ∈ Icc xl xr) :
    h3Deriv2Rep hlr u t - h3Deriv2Rep hlr u s =
      ∫ r in s..t, W1p.gradient (wkpThreeSecondDerivW1p xl xr u) r := by
  rw [h3Deriv2Rep_def, h3Deriv2Rep_def, projIcc_of_mem hlr.le hs, projIcc_of_mem hlr.le ht,
    ← W1p.integral_gradient_eq_intervalRepresentativeL_sub hlr (wkpThreeSecondDerivW1p xl xr u)
      ⟨s, hs⟩ ⟨t, ht⟩]

/-- Interior classical derivative `HasDerivAt (h3Rep hlr u) (h3Deriv1Rep hlr u x) x`. -/
theorem hasDerivAt_h3Rep {xl xr : ℝ} (hlr : xl < xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) {x : ℝ} (hx : x ∈ Ioo xl xr) :
    HasDerivAt (h3Rep hlr u) (h3Deriv1Rep hlr u x) x := by
  have hfo : Wkp.firstOrder 2 u = Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u) := by
    rw [Wkp.firstOrder_succ, Wkp.firstOrder_one]
  have hfun : h3Rep hlr u = fun t ↦
      W1p.intervalRepresentativeL hlr (Wkp.lowerOrder 1 (Wkp.lowerOrder 2 u))
        (projIcc xl xr hlr.le t) := funext fun t ↦ by rw [h3Rep_def, hfo]
  rw [hfun, h3Deriv1Rep_def, projIcc_of_mem hlr.le (Ioo_subset_Icc_self hx)]
  exact Wkp.hasDerivAt_intervalRepresentativeL hlr (Wkp.lowerOrder 2 u) hx

/-- Interior classical derivative `HasDerivAt (h3Deriv1Rep hlr u) (h3Deriv2Rep hlr u x) x`. -/
theorem hasDerivAt_h3Deriv1Rep {xl xr : ℝ} (hlr : xl < xr)
    (u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3) {x : ℝ} (hx : x ∈ Ioo xl xr) :
    HasDerivAt (h3Deriv1Rep hlr u) (h3Deriv2Rep hlr u x) x := by
  have hcont := continuous_h3Deriv2Rep hlr u
  have hprim : HasDerivAt (fun t ↦ h3Deriv1Rep hlr u xl + ∫ r in xl..t, h3Deriv2Rep hlr u r)
      (h3Deriv2Rep hlr u x) x := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable xl x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt).const_add
      (h3Deriv1Rep hlr u xl)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  linarith [h3Deriv1Rep_sub_eq_intervalIntegral hlr u (left_mem_Icc.2 hlr.le)
    (Ioo_subset_Icc_self ht)]

/-- Left-endpoint vanishing of `h3Rep hlr u` when `Wkp.firstOrder 2 u ∈ H¹₀(xl, xr)`. -/
theorem h3Rep_left_eq_zero {xl xr : ℝ} (hlr : xl < xr)
    {u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3}
    (hu : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    h3Rep hlr u xl = 0 := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr hu
  rw [W1p.intervalTraceL_apply] at htr
  rw [h3Rep_def, projIcc_of_mem hlr.le (left_mem_Icc.2 hlr.le)]
  exact (congrArg Prod.fst htr).trans rfl

/-- Right-endpoint vanishing of `h3Rep hlr u` when `Wkp.firstOrder 2 u ∈ H¹₀(xl, xr)`. -/
theorem h3Rep_right_eq_zero {xl xr : ℝ} (hlr : xl < xr)
    {u : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3}
    (hu : Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) :
    h3Rep hlr u xr = 0 := by
  have htr := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hlr hu
  rw [W1p.intervalTraceL_apply] at htr
  rw [h3Rep_def, projIcc_of_mem hlr.le (right_mem_Icc.2 hlr.le)]
  exact (congrArg Prod.snd htr).trans rfl

/-- **Classical `C³([xl, xr])` constructor for `H³(xl, xr)`.** -/
theorem exists_wkp_three_of_contDiffOn {xl xr : ℝ} (hlr : xl < xr) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 u (Icc xl xr)) :
    ∃ U : Wkp volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2 3,
      Wkp.value 3 U =ᵐ[volume.restrict (Ioo xl xr)] u ∧
      (u xl = 0 → u xr = 0 →
        Wkp.firstOrder 2 U ∈ w1p0Submodule volume ⟨Ioo xl xr, isOpen_Ioo⟩ 2) := by
  have hmem : ∀ i ≤ 3, MemLp (iteratedFDeriv ℝ i u) 2 (volume.restrict (Ioo xl xr)) :=
    fun i hi ↦ by
      refine ((hu.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) (uniqueDiffOn_Icc hlr)
        ).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hlr)
        ((hu x (Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2) |>.of_le
          (by exact_mod_cast hi))
        (Ioo_subset_Icc_self hx)
  obtain ⟨U, hU⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume)
    (Omega := ⟨Ioo xl xr, isOpen_Ioo⟩) (p := 2) 3 (hu.mono Ioo_subset_Icc_self) hmem
  refine ⟨U, hU, fun hxl hxr ↦ ?_⟩
  have hrep : W1p.intervalRepresentativeL hlr (Wkp.firstOrder 2 U) =
      ⟨fun t : Icc xl xr ↦ u t, hu.continuousOn.domRestrict⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff hlr _ _).2
    rw [Wkp.value_firstOrder]
    filter_upwards [hU, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rwa [projIcc_of_mem hlr.le (Ioo_subset_Icc_self hxI)]
  rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hlr, W1p.intervalTraceL_apply,
    hrep]
  exact Prod.ext hxl hxr

end CoefficientRegularityAndH3

end Papers.arxiv_2108_06627

end

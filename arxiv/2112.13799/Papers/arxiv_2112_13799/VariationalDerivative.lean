module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13799.Projection

import PaperLib.Analysis.Fourier.Majorant
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Conjugate-Reflection Symmetry and Gâteaux Derivative of $\|h + r z_n\|_q^q$

Provides:
* conjugate reflection `\tilde f(\theta) = \overline{f(-\theta)}`, its $L^p$ isometry, and
  preservation of real/nonnegative Fourier coefficients under `LpPowDual`
  (Section 2 L1607–1616, Section 4 L2771–2778),
* the Hardy–Littlewood variational derivative formula `\eqref{eq:HLderivative}` for
  $\phi(r) = \|h + r z_n\|_q^q$ at $r = 0$ for all $1 < q < \infty$:
  $\phi'(0) = q\,\mathrm{Re}\,\widehat{|h|^{q-1}\mathrm{sgn}(h)}(n)$
  (Section 2 L1628–1639, Section 4 L2783–2790).

## Main declarations

* `conjReflect`, `fourierCoeff_conjReflect`, `real_fourierCoeff_LpPowDual_of_real_fourierCoeff`
* `hasDerivAt_norm_add_ofReal_rpow`, `hasDerivAt_integral_norm_add_smul_fourier`,
  `hasDerivAt_eLpNorm_rpow_add_smul_fourier`

## Source correspondence

* Section 2 (L1607–1640)
* Section 4 (L2771–2822)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

/-! ### 1. Conjugate-Reflection Symmetry -/

section ConjReflect

/-- Conjugate reflection $\tilde f(\theta) = \overline{f(-\theta)}$ ( L1609,
 L2771). -/
def conjReflect {T : ℝ} (f : AddCircle T → ℂ) (x : AddCircle T) : ℂ :=
  starRingEnd ℂ (f (-x))

@[simp]
theorem conjReflect_apply {T : ℝ} (f : AddCircle T → ℂ) (x : AddCircle T) :
    conjReflect f x = starRingEnd ℂ (f (-x)) :=
  rfl

theorem LpPowDual_conjReflect {T : ℝ} (p : ℝ) (f : AddCircle T → ℂ) :
    LpPowDual p (conjReflect f) = conjReflect (LpPowDual p f) := by
  ext x
  exact powSign_conj (p - 1) (f (-x))

variable {T : ℝ} [Fact (0 < T)]

theorem fourierCoeff_conj (f : AddCircle T → ℂ) (n : ℤ) :
    fourierCoeff (fun x ↦ starRingEnd ℂ (f x)) n = starRingEnd ℂ (fourierCoeff f (-n)) := by
  simp only [fourierCoeff, smul_eq_mul]
  rw [← integral_conj]
  congr 1 with x
  simp

theorem fourierCoeff_conjReflect (f : AddCircle T → ℂ) (n : ℤ) :
    fourierCoeff (conjReflect f) n = starRingEnd ℂ (fourierCoeff f n) := by
  change fourierCoeff (fun x ↦ starRingEnd ℂ (f (-x))) n = starRingEnd ℂ (fourierCoeff f n)
  rw [fourierCoeff_conj, TauCeti.fourierCoeff_comp_neg, neg_neg]

theorem eLpNorm_conjReflect {f : AddCircle T → ℂ}
    (hf : AEStronglyMeasurable f AddCircle.haarAddCircle) (p : ℝ≥0∞) :
    eLpNorm (conjReflect f) p AddCircle.haarAddCircle =
      eLpNorm f p AddCircle.haarAddCircle := by
  have h1 : conjReflect f = star (fun x ↦ f (-x)) := rfl
  rw [h1, eLpNorm_star, AddCircle.eLpNorm_comp_neg hf]

theorem memLp_conjReflect {f : AddCircle T → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p AddCircle.haarAddCircle) :
    MemLp (conjReflect f) p AddCircle.haarAddCircle :=
  lt_of_eq_of_lt (eLpNorm_conjReflect hf.aestronglyMeasurable p) hf.eLpNorm_lt_top

theorem integrable_conjReflect {f : AddCircle T → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) :
    Integrable (conjReflect f) AddCircle.haarAddCircle :=
  memLp_one_iff_integrable.mp (memLp_conjReflect (memLp_one_iff_integrable.mpr hf))

/-- An $L^1$ function has real Fourier coefficients iff it agrees a.e. with `conjReflect f`. -/
theorem forall_im_fourierCoeff_eq_zero_iff_conjReflect_ae_eq {f : AddCircle T → ℂ}
    (hf : Integrable f AddCircle.haarAddCircle) :
    (∀ n : ℤ, (fourierCoeff f n).im = 0) ↔ conjReflect f =ᵐ[AddCircle.haarAddCircle] f := by
  constructor
  · intro h
    refine (integrable_conjReflect hf).ae_eq_of_forall_fourierCoeff_eq hf fun n ↦ ?_
    rw [fourierCoeff_conjReflect, Complex.conj_eq_iff_im]
    exact h n
  · intro hae n
    rw [← Complex.conj_eq_iff_im, ← fourierCoeff_conjReflect, fourierCoeff_congr_ae hae]

/-- If `1 < q`, `f ∈ L^q`, and every Fourier coefficient of `f` is real, then every Fourier
coefficient of `LpPowDual q f` is also real ( L1607–1616,
 L2771–2778). -/
theorem forall_im_fourierCoeff_LpPowDual_eq_zero {p q : ℝ} (hpq : Real.HolderConjugate q p)
    {f : AddCircle T → ℂ} (hf : MemLp f (ENNReal.ofReal q) AddCircle.haarAddCircle)
    (hreal : ∀ n : ℤ, (fourierCoeff f n).im = 0) :
    ∀ n : ℤ, (fourierCoeff (LpPowDual q f) n).im = 0 := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le
  have hf_int : Integrable f AddCircle.haarAddCircle := hf.integrable hq1
  have hae : conjReflect f =ᵐ[AddCircle.haarAddCircle] f :=
    (forall_im_fourierCoeff_eq_zero_iff_conjReflect_ae_eq hf_int).mp hreal
  have hdual_ae : conjReflect (LpPowDual q f) =ᵐ[AddCircle.haarAddCircle] LpPowDual q f := by
    rw [← LpPowDual_conjReflect]
    exact LpPowDual_congr_ae hae
  have hdual_int : Integrable (LpPowDual q f) AddCircle.haarAddCircle :=
    (memLp_LpPowDual hpq hf).integrable hp1
  exact (forall_im_fourierCoeff_eq_zero_iff_conjReflect_ae_eq hdual_int).mpr hdual_ae

end ConjReflect

/-! ### 2. Gâteaux Derivative of $\|h + r z_n\|_q^q$ ($1 < q < \infty$) -/

section VariationalDerivative

private lemma powSign_mul_unit {α : ℝ} (z w : ℂ) (hw : ‖w‖ = 1) :
    powSign α (z * w) = powSign α z * w := by
  rw [mul_comm z w, powSign_smul_complex, hw, Real.one_rpow, Complex.ofReal_one, one_mul]
  ring

/-- Pointwise derivative of $r \mapsto \|u + r\|^q$ for `1 < q` and any `u : ℂ`, `r₀ : ℝ`. -/
theorem hasDerivAt_norm_add_ofReal_rpow {q : ℝ} (hq : 1 < q) (u : ℂ) (r₀ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ‖u + (r : ℂ)‖ ^ q)
      (q * (powSign (q - 1) (u + (r₀ : ℂ))).re) r₀ := by
  by_cases h0 : u + (r₀ : ℂ) = 0
  · have hu : u = -((r₀ : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left h0
    have hval : (fun r : ℝ ↦ ‖u + (r : ℂ)‖ ^ q) = fun r ↦ |r - r₀| ^ q := by
      ext r
      rw [hu, show -((r₀ : ℝ) : ℂ) + (r : ℂ) = ((r - r₀ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    have hderiv0 : q * (powSign (q - 1) (u + (r₀ : ℂ))).re = 0 := by
      rw [h0, powSign_zero, Complex.zero_re, mul_zero]
    rw [hval, hderiv0, hasDerivAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hslope : ∀ᶠ r in 𝓝[≠] r₀,
        ‖slope (fun r ↦ |r - r₀| ^ q) r₀ r‖ = |r - r₀| ^ (q - 1) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hne : r - r₀ ≠ 0 := sub_ne_zero.mpr hr
      have habs : 0 < |r - r₀| := abs_pos.mpr hne
      rw [slope_def_field, sub_self, abs_zero, Real.zero_rpow (by linarith : q ≠ 0), sub_zero,
        norm_div, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs,
        Real.rpow_sub habs, Real.rpow_one, div_eq_mul_inv]
    have htend_abs : Tendsto (fun r : ℝ ↦ |r - r₀| ^ (q - 1)) (𝓝[≠] r₀) (𝓝 0) := by
      have hcont : Continuous fun r : ℝ ↦ |r - r₀| ^ (q - 1) :=
        (Real.continuous_rpow_const (sub_pos.mpr hq).le).comp
          (continuous_abs.comp (continuous_id.sub continuous_const))
      have h0_val : |r₀ - r₀| ^ (q - 1) = 0 := by
        rw [sub_self, abs_zero, Real.zero_rpow (sub_pos.mpr hq).ne']
      simpa only [h0_val] using (hcont.continuousAt (x := r₀)).tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_congr' hslope).mpr htend_abs
  · let F : ℝ → ℝ := fun r ↦ (u.re + r) ^ 2 + u.im ^ 2
    have hFeq : (fun r : ℝ ↦ ‖u + (r : ℂ)‖ ^ q) = fun r ↦ (F r) ^ (q / 2) := by
      ext r
      have hsq : ‖u + (r : ℂ)‖ ^ 2 = F r := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [F, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
          add_zero, sq]
      calc ‖u + (r : ℂ)‖ ^ q = (‖u + (r : ℂ)‖ ^ (2 : ℝ)) ^ (q / 2) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ (by norm_num)]
        _ = (F r) ^ (q / 2) := by rw [Real.rpow_two, hsq]
    have hFr₀_pos : 0 < F r₀ := by
      have hsq : ‖u + (r₀ : ℂ)‖ ^ 2 = F r₀ := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [F, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
          add_zero, sq]
      rw [← hsq]
      exact sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hF_deriv : HasDerivAt F (2 * (u.re + r₀)) r₀ := by
      have h1 : HasDerivAt (fun r : ℝ ↦ u.re + r) 1 r₀ := by
        simpa using (hasDerivAt_id r₀).const_add u.re
      have h2 : HasDerivAt (fun r : ℝ ↦ (u.re + r) ^ 2) (2 * (u.re + r₀) ^ 1 * 1) r₀ :=
        h1.pow 2
      simpa [F] using h2.add_const (u.im ^ 2)
    have hpow_deriv : HasDerivAt (fun t : ℝ ↦ t ^ (q / 2)) ((q / 2) * (F r₀) ^ (q / 2 - 1))
        (F r₀) :=
      Real.hasDerivAt_rpow_const (Or.inl hFr₀_pos.ne')
    have hcomp := hpow_deriv.comp r₀ hF_deriv
    have hderiv_eq : ((q / 2) * (F r₀) ^ (q / 2 - 1)) * (2 * (u.re + r₀)) =
        q * (powSign (q - 1) (u + (r₀ : ℂ))).re := by
      have hsq : F r₀ = ‖u + (r₀ : ℂ)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [F, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
          add_zero, sq]
      have hpow_eq : (F r₀) ^ (q / 2 - 1) = ‖u + (r₀ : ℂ)‖ ^ (q - 2) := by
        rw [hsq, ← Real.rpow_natCast ‖u + (r₀ : ℂ)‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        ring
      rw [hpow_eq, powSign_of_ne_zero h0, show q - 1 - 1 = q - 2 by ring,
        Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
      ring
    rw [hFeq]
    exact hderiv_eq ▸ hcomp

/-- Pointwise derivative of $r \mapsto \|z + r w\|^q$ when `‖w‖ = 1` and `1 < q`. -/
theorem hasDerivAt_norm_add_ofReal_mul_unit_rpow {q : ℝ} (hq : 1 < q) (z w : ℂ) (hw : ‖w‖ = 1)
    (r₀ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ‖z + (r : ℂ) * w‖ ^ q)
      (q * (powSign (q - 1) (z + (r₀ : ℂ) * w) * starRingEnd ℂ w).re) r₀ := by
  have hnorm : (fun r : ℝ ↦ ‖z + (r : ℂ) * w‖ ^ q) =
      fun r : ℝ ↦ ‖z * starRingEnd ℂ w + (r : ℂ)‖ ^ q := by
    ext r
    have heq : ‖z + (r : ℂ) * w‖ = ‖z * starRingEnd ℂ w + (r : ℂ)‖ := by
      calc ‖z + (r : ℂ) * w‖ = ‖z + (r : ℂ) * w‖ * ‖starRingEnd ℂ w‖ := by
            rw [RCLike.norm_conj, hw, mul_one]
        _ = ‖(z + (r : ℂ) * w) * starRingEnd ℂ w‖ := (norm_mul _ _).symm
        _ = ‖z * starRingEnd ℂ w + (r : ℂ) * (w * starRingEnd ℂ w)‖ := by ring_nf
        _ = ‖z * starRingEnd ℂ w + (r : ℂ)‖ := by
            simp [Complex.mul_conj', hw]
    rw [heq]
  have hderiv := hasDerivAt_norm_add_ofReal_rpow hq (z * starRingEnd ℂ w) r₀
  have hpow : powSign (q - 1) (z * starRingEnd ℂ w + (r₀ : ℂ)) =
      powSign (q - 1) (z + (r₀ : ℂ) * w) * starRingEnd ℂ w := by
    have hmul : z * starRingEnd ℂ w + (r₀ : ℂ) = (z + (r₀ : ℂ) * w) * starRingEnd ℂ w := by
      calc z * starRingEnd ℂ w + (r₀ : ℂ)
          = z * starRingEnd ℂ w + (r₀ : ℂ) * (w * starRingEnd ℂ w) := by
            simp [Complex.mul_conj', hw]
        _ = (z + (r₀ : ℂ) * w) * starRingEnd ℂ w := by ring
    rw [hmul, powSign_mul_unit _ _ (by rw [RCLike.norm_conj, hw])]
  rw [hnorm, ← hpow]
  exact hderiv

/-- Hardy–Littlewood variational derivative (`\eqref{eq:HLderivative}`, L1637, L2787–2790):
for `1 < q`, `h ∈ L^q`, and `n : ℤ`, the map $r \mapsto \int \|h + r z_n\|^q$ has derivative
$q\,\mathrm{Re}\,\widehat{\mathrm{LpPowDual}\,q\,h}(n)$ at $r = 0$. -/
theorem hasDerivAt_integral_norm_add_smul_fourier {T : ℝ} [Fact (0 < T)] {p q : ℝ}
    (hpq : Real.HolderConjugate q p) {h : AddCircle T → ℂ}
    (hh : MemLp h (ENNReal.ofReal q) AddCircle.haarAddCircle) (n : ℤ) :
    HasDerivAt
      (fun r : ℝ ↦ ∫ x, ‖h x + (r : ℂ) * fourier n x‖ ^ q ∂AddCircle.haarAddCircle)
      (q * (fourierCoeff (LpPowDual q h) n).re) 0 := by
  let F : ℝ → AddCircle T → ℝ := fun r x ↦ ‖h x + (r : ℂ) * fourier n x‖ ^ q
  let F' : ℝ → AddCircle T → ℝ :=
    fun r x ↦ q * (powSign (q - 1) (h x + (r : ℂ) * fourier n x) * starRingEnd ℂ (fourier n x)).re
  let bound : AddCircle T → ℝ := fun x ↦ q * (‖h x‖ + 1) ^ (q - 1)
  have hq : 1 < q := hpq.lt
  have hq0 : 0 < q := hpq.pos
  have hF_meas : ∀ r : ℝ, AEStronglyMeasurable (F r) AddCircle.haarAddCircle := fun r ↦ by
    have hm : AEStronglyMeasurable (fun x ↦ h x + (r : ℂ) * fourier n x) AddCircle.haarAddCircle :=
      hh.aestronglyMeasurable.add
        ((continuous_const.mul (fourier n).continuous).aestronglyMeasurable)
    exact ((Real.continuous_rpow_const hq0.le).comp continuous_norm).comp_aestronglyMeasurable hm
  have hF_int : Integrable (F 0) AddCircle.haarAddCircle := by
    have h0 : F 0 = fun x ↦ ‖h x‖ ^ q := by ext x; simp [F]
    rw [h0]
    simpa [ENNReal.toReal_ofReal hq0.le] using
      hh.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
  have hF'_meas : AEStronglyMeasurable (F' 0) AddCircle.haarAddCircle := by
    have h0 : F' 0 = fun x ↦ q * (LpPowDual q h x * starRingEnd ℂ (fourier n x)).re := by
      ext x; simp [F', LpPowDual_apply]
    rw [h0]
    have hm1 : AEStronglyMeasurable (LpPowDual q h) AddCircle.haarAddCircle :=
      aestronglyMeasurable_LpPowDual hh.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x ↦ starRingEnd ℂ (fourier (T := T) n x))
        AddCircle.haarAddCircle :=
      (Complex.continuous_conj.comp (fourier (T := T) n).continuous).aestronglyMeasurable
    exact (continuous_const.mul Complex.continuous_re).comp_aestronglyMeasurable (hm1.mul hm2)
  have h_bound : ∀ᵐ x ∂AddCircle.haarAddCircle, ∀ r ∈ Metric.ball (0 : ℝ) 1,
      ‖F' r x‖ ≤ bound x := by
    refine ae_of_all _ fun x r hr ↦ ?_
    have hr1 : ‖(r : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (mem_ball_zero_iff.mp hr).le
    have hnorm_e : ‖fourier n x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
    have hnorm_sum : ‖h x + (r : ℂ) * fourier n x‖ ≤ ‖h x‖ + 1 :=
      (norm_add_le _ _).trans (by
        rw [norm_mul, hnorm_e, mul_one]
        exact add_le_add_right hr1 _)
    have hpow_le : ‖powSign (q - 1) (h x + (r : ℂ) * fourier n x)‖ ≤ (‖h x‖ + 1) ^ (q - 1) := by
      refine (norm_powSign_le (sub_nonneg.mpr hq.le) _).trans ?_
      exact Real.rpow_le_rpow (norm_nonneg _) hnorm_sum (sub_nonneg.mpr hq.le)
    calc ‖F' r x‖
        = q * |(powSign (q - 1) (h x + (r : ℂ) * fourier n x) *
            starRingEnd ℂ (fourier n x)).re| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq0]
      _ ≤ q * ‖powSign (q - 1) (h x + (r : ℂ) * fourier n x) *
            starRingEnd ℂ (fourier n x)‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hq0.le
      _ = q * ‖powSign (q - 1) (h x + (r : ℂ) * fourier n x)‖ := by
          rw [norm_mul, RCLike.norm_conj, hnorm_e, mul_one]
      _ ≤ bound x := mul_le_mul_of_nonneg_left hpow_le hq0.le
  have h_bound_int : Integrable bound AddCircle.haarAddCircle := by
    have hm_norm1 : MemLp (fun x ↦ ‖h x‖ + 1) (ENNReal.ofReal q) AddCircle.haarAddCircle :=
      hh.norm.add (memLp_const 1)
    have h_int_q : Integrable (fun x ↦ ‖‖h x‖ + 1‖ ^ q) AddCircle.haarAddCircle := by
      simpa [ENNReal.toReal_ofReal hq0.le] using
        hm_norm1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    have h_int_q1 : Integrable (fun x ↦ ‖‖h x‖ + 1‖ ^ (q - 1)) AddCircle.haarAddCircle :=
      integrable_norm_rpow_of_le hm_norm1.aestronglyMeasurable (sub_nonneg.mpr hq.le)
        hq0.le (by linarith) h_int_q
    have heq_b : bound = fun x ↦ q * ‖‖h x‖ + 1‖ ^ (q - 1) := by
      ext x
      simp only [bound, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) zero_le_one)]
    rw [heq_b]
    exact h_int_q1.const_mul q
  have h_diff : ∀ᵐ x ∂AddCircle.haarAddCircle, ∀ r ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (F · x) (F' r x) r := by
    refine ae_of_all _ fun x r _ ↦ ?_
    exact hasDerivAt_norm_add_ofReal_mul_unit_rpow hq (h x) (fourier n x)
      (by rw [fourier_apply, Circle.norm_coe]) r
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 zero_lt_one) (Eventually.of_forall hF_meas) hF_int hF'_meas
    h_bound h_bound_int h_diff).2
  have hderiv_eq : (∫ x, F' 0 x ∂AddCircle.haarAddCircle) =
      q * (fourierCoeff (LpPowDual q h) n).re := by
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le
    have hdual_int : Integrable (LpPowDual q h) AddCircle.haarAddCircle :=
      (memLp_LpPowDual hpq hh).integrable hp1
    have hf_prod_int : Integrable (fun x ↦ LpPowDual q h x * starRingEnd ℂ (fourier n x))
        AddCircle.haarAddCircle := by
      have h1 := hdual_int.fourier_smul (-n)
      refine h1.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [smul_eq_mul, fourier_neg, mul_comm]
    have hre_comm : (∫ x, (LpPowDual q h x * starRingEnd ℂ (fourier n x)).re
          ∂AddCircle.haarAddCircle) =
        (∫ x, LpPowDual q h x * starRingEnd ℂ (fourier n x) ∂AddCircle.haarAddCircle).re := by
      simpa using Complex.reCLM.integral_comp_comm hf_prod_int
    have hcoeff : (∫ x, LpPowDual q h x * starRingEnd ℂ (fourier n x) ∂AddCircle.haarAddCircle) =
        fourierCoeff (LpPowDual q h) n := by
      simp only [fourierCoeff, smul_eq_mul]
      congr 1 with x
      rw [fourier_neg, mul_comm]
    calc ∫ x, F' 0 x ∂AddCircle.haarAddCircle
        = q * ∫ x, (LpPowDual q h x * starRingEnd ℂ (fourier n x)).re
            ∂AddCircle.haarAddCircle := by
          simp only [F', Complex.ofReal_zero, zero_mul, add_zero, LpPowDual_apply]
          exact integral_const_mul q _
      _ = q * (fourierCoeff (LpPowDual q h) n).re := by rw [hre_comm, hcoeff]
  exact hderiv_eq ▸ hmain

/-- `eLpNorm`-power form of `hasDerivAt_integral_norm_add_smul_fourier` for `1 < q` (`h ∈ L^q`). -/
theorem hasDerivAt_eLpNorm_rpow_add_smul_fourier {T : ℝ} [Fact (0 < T)] {p q : ℝ}
    (hpq : Real.HolderConjugate q p) {h : AddCircle T → ℂ}
    (hh : MemLp h (ENNReal.ofReal q) AddCircle.haarAddCircle) (n : ℤ) :
    HasDerivAt
      (fun r : ℝ ↦ (eLpNorm (fun x ↦ h x + (r : ℂ) * fourier n x) (ENNReal.ofReal q)
        AddCircle.haarAddCircle).toReal ^ q)
      (q * (fourierCoeff (LpPowDual q h) n).re) 0 := by
  have hq0 : 0 < q := hpq.pos
  have heq : (fun r : ℝ ↦ (eLpNorm (fun x ↦ h x + (r : ℂ) * fourier n x) (ENNReal.ofReal q)
        AddCircle.haarAddCircle).toReal ^ q) =
      fun r : ℝ ↦ ∫ x, ‖h x + (r : ℂ) * fourier n x‖ ^ q ∂AddCircle.haarAddCircle := by
    ext r
    have hmem : MemLp (fun x ↦ h x + (r : ℂ) * fourier n x) (ENNReal.ofReal q)
        AddCircle.haarAddCircle :=
      hh.add ((continuous_const.mul (fourier n).continuous).memLp_top_of_hasCompactSupport
        (.of_compactSpace _) _ |>.mono_exponent le_top)
    rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le]
    have hpos_int : 0 ≤ ∫ x, ‖h x + (r : ℂ) * fourier n x‖ ^ q ∂AddCircle.haarAddCircle :=
      integral_nonneg fun _ ↦ by positivity
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hpos_int _), ← Real.rpow_mul hpos_int,
      inv_mul_cancel₀ hq0.ne', Real.rpow_one]
  rw [heq]
  exact hasDerivAt_integral_norm_add_smul_fourier hpq hh n

end VariationalDerivative

end Papers.arxiv_2112_13799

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
public import PaperLib.Analysis.Fourier.Summability.Kernels

import PaperLib.Analysis.Fourier.Summability.Convergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Introductory $L^2$, $L^{2j}$, $L^\infty$, and $L^1$ Majorant Bounds and Section 1 Duality

Formalizes the introductory results of Section 1 of John J. F. Fournier and Dean Vrecko,
*"Minimal Fourier majorants in $L^p$"* (`arXiv:2112.13799`, 2021-12-24):
* lower and upper majorant inequalities at $p = 2$, $p = 2j$ ($j \ge 1$), $p = \infty$, and $p = 1$,
* $L^{2j}$ membership and norm bound from Fourier majorization alone (`memLp_and_l2j_norm_le`),
* the $L^p \to L^{p'}$ duality implication for lower/upper majorant properties (`1 < p < \infty`).

## Main declarations

* `l2_lower_majorant`, `l2_norm_le_of_isFourierMajorant`: Parseval exact majorant in $L^2$.
* `l2j_norm_le_of_isFourierMajorant`, `memLp_and_l2j_norm_le_of_isFourierMajorant`:
  upper majorant bound in $L^{2j}$ ($j \ge 1$) via Cesàro means and convergence in measure.
* `linfty_norm_le_of_isFourierMajorant`, `l1_lower_majorant`: $L^\infty$ upper majorant bound
  and $L^1 = L^2 \cdot L^2$ lower majorant factorization with constant $1$.
* `HasLowerMajorantProperty`, `HasUpperMajorantPropertyWith`,
  `hasUpperMajorantPropertyWith_of_hasLowerMajorantProperty`: Section 1 duality theorem.

## Source correspondence

* Section 1 (L158–182, L241–292)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

section IntroAndExistence

variable {T : ℝ} [Fact (0 < T)]

private lemma fourierCoeff_circleCesaroMean_eq {f : AddCircle T → ℂ} (N : ℕ) (n : ℤ) :
    fourierCoeff (AddCircle.circleCesaroMean N f) n =
      if n ∈ Finset.Ioo (-(N : ℤ)) N then
        ((1 - |(n : ℝ)| / N : ℝ) : ℂ) * fourierCoeff f n
      else 0 := by
  have hsum : AddCircle.circleCesaroMean N f =
      AddCircle.trigExpSum (Finset.Ioo (-(N : ℤ)) N)
        (fun m ↦ ((1 - |(m : ℝ)| / N : ℝ) : ℂ) * fourierCoeff f m) := by
    ext x
    rw [AddCircle.circleCesaroMean_eq_sum, AddCircle.trigExpSum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_eq_mul, smul_eq_mul]; ring
  rw [hsum, AddCircle.fourierCoeff_trigExpSum]

theorem isFourierMajorant_circleCesaroMean {f F : AddCircle T → ℂ}
    (h : AddCircle.IsFourierMajorant f F) (N : ℕ) :
    AddCircle.IsFourierMajorant (AddCircle.circleCesaroMean N f)
      (AddCircle.circleCesaroMean N F) := by
  refine ⟨(AddCircle.continuous_circleCesaroMean N f).integrable_of_hasCompactSupport
      (.of_compactSpace _),
    (AddCircle.continuous_circleCesaroMean N F).integrable_of_hasCompactSupport
      (.of_compactSpace _), fun n ↦ ?_⟩
  rw [fourierCoeff_circleCesaroMean_eq, fourierCoeff_circleCesaroMean_eq]
  split_ifs with hn
  · have hw : 0 ≤ 1 - |(n : ℝ)| / N := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp at hn
      · rw [Finset.mem_Ioo] at hn
        have : |(n : ℝ)| ≤ (N : ℝ) :=
          abs_le.mpr ⟨by exact_mod_cast hn.1.le, by exact_mod_cast hn.2.le⟩
        exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hN)).mpr this)
    rw [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      h.im_fourierCoeff_eq_zero n, zero_mul, zero_mul, add_zero, sub_zero,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    exact ⟨by simp, mul_le_mul_of_nonneg_left (h.norm_fourierCoeff_le_re n) hw⟩
  · simp

/-- Exact majorants of $L^2$ functions exist in $L^2$ with the same $L^2$ norm (Parseval's
theorem, Section 1 L245–251). -/
theorem l2_lower_majorant {f : AddCircle T → ℂ} (hf : MemLp f 2 AddCircle.haarAddCircle) :
    ∃ F : AddCircle T → ℂ, IsExactMajorant f F ∧ MemLp F 2 AddCircle.haarAddCircle ∧
      eLpNorm F 2 AddCircle.haarAddCircle = eLpNorm f 2 AddCircle.haarAddCircle := by
  let fLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) := hf.toLp f
  have hsq : Summable (fun n : ℤ ↦ ‖((‖fourierCoeff fLp n‖ : ℝ) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, norm_norm] using
      (hasSum_sq_fourierCoeff fLp).summable
  let FLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) :=
    (fourierBasis (T := T)).repr.symm
      ⟨fun n ↦ ((‖fourierCoeff fLp n‖ : ℝ) : ℂ), memℓp_gen hsq⟩
  have hF_coeff : ∀ n, fourierCoeff (⇑FLp) n = ((‖fourierCoeff (⇑fLp) n‖ : ℝ) : ℂ) := fun n ↦ by
    have hr := fourierBasis_repr (T := T) FLp n
    have hsym : (fourierBasis (T := T)).repr FLp n =
        ((‖fourierCoeff (⇑fLp) n‖ : ℝ) : ℂ) := by
      dsimp only [FLp]
      rw [LinearIsometryEquiv.apply_symm_apply]
    exact hr.symm.trans hsym
  refine ⟨FLp, ?_, Lp.memLp FLp, ?_⟩
  · refine ⟨hf.integrable one_le_two, (Lp.memLp FLp).integrable one_le_two, fun n ↦ ?_⟩
    rw [hF_coeff n, fourierCoeff_congr_ae hf.coeFn_toLp]
  · have hnorm_sq : ‖FLp‖ ^ 2 = ‖fLp‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq FLp, ← Lp.integral_norm_sq_eq_norm_sq fLp,
        ← tsum_sq_fourierCoeff FLp, ← tsum_sq_fourierCoeff fLp]
      congr 1 with n
      rw [hF_coeff n, Complex.norm_real, norm_norm]
    have hnorm_eq : ‖FLp‖ = ‖fLp‖ := by
      rw [← Real.sqrt_sq (norm_nonneg FLp), ← Real.sqrt_sq (norm_nonneg fLp), hnorm_sq]
    rw [← Lp.eNorm_def FLp, ← ofReal_norm, hnorm_eq, ofReal_norm,
      Lp.eNorm_def fLp, eLpNorm_congr_ae hf.coeFn_toLp]

/-- If $F$ majorizes $f$ and $F \in L^2$, then $f \in L^2$ and $\|f\|_2 \le \|F\|_2$
(Section 1, L158). -/
theorem l2_norm_le_of_isFourierMajorant {f F : AddCircle T → ℂ}
    (h : AddCircle.IsFourierMajorant f F) (hF : MemLp F 2 AddCircle.haarAddCircle) :
    MemLp f 2 AddCircle.haarAddCircle ∧
      eLpNorm f 2 AddCircle.haarAddCircle ≤ eLpNorm F 2 AddCircle.haarAddCircle := by
  let FLp := hF.toLp F
  have hsum_F : Summable fun n : ℤ ↦ ‖fourierCoeff F n‖ ^ 2 := by
    have hs := (hasSum_sq_fourierCoeff FLp).summable
    exact hs.congr fun n ↦ by rw [fourierCoeff_congr_ae hF.coeFn_toLp]
  have hle_fc : ∀ n : ℤ, ‖fourierCoeff f n‖ ^ 2 ≤ ‖fourierCoeff F n‖ ^ 2 := fun n ↦ by
    have h1 := h.norm_fourierCoeff_le_re n
    have h2 : (fourierCoeff F n).re ≤ ‖fourierCoeff F n‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
  have hsum_f : Summable fun n : ℤ ↦ ‖fourierCoeff f n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_fc hsum_F
  let gLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) :=
    (fourierBasis (T := T)).repr.symm
      ⟨fourierCoeff f, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum_f)⟩
  have hfc_eq : ∀ n : ℤ, fourierCoeff (⇑gLp) n = fourierCoeff f n := fun n ↦ by
    have hr := fourierBasis_repr (T := T) gLp n
    have hsym : (fourierBasis (T := T)).repr gLp n = fourierCoeff f n := by
      dsimp only [gLp]; rw [LinearIsometryEquiv.apply_symm_apply]
    exact hr.symm.trans hsym
  have hae : f =ᵐ[AddCircle.haarAddCircle] gLp :=
    h.integrable_left.ae_eq_of_forall_fourierCoeff_eq ((Lp.memLp gLp).integrable one_le_two)
      fun n ↦ (hfc_eq n).symm
  have hf2 : MemLp f 2 AddCircle.haarAddCircle := (Lp.memLp gLp).ae_eq hae.symm
  refine ⟨hf2, ?_⟩
  have hsq_le : ‖hf2.toLp f‖ ^ 2 ≤ ‖FLp‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
      ← tsum_sq_fourierCoeff, ← tsum_sq_fourierCoeff]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ ?_
    · rw [fourierCoeff_congr_ae hf2.coeFn_toLp, fourierCoeff_congr_ae hF.coeFn_toLp]
      exact hle_fc n
    · exact hsum_f.congr fun n ↦ by rw [fourierCoeff_congr_ae hf2.coeFn_toLp]
    · exact hsum_F.congr fun n ↦ by rw [fourierCoeff_congr_ae hF.coeFn_toLp]
  have hnorm_le : ‖hf2.toLp f‖ ≤ ‖FLp‖ := le_of_sq_le_sq hsq_le (norm_nonneg _)
  rw [← eLpNorm_congr_ae hf2.coeFn_toLp, ← eLpNorm_congr_ae hF.coeFn_toLp,
    ← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hnorm_le

/-- If $F$ majorizes $f$ and $F \in L^{2j}$ ($j \ge 1$), then $f \in L^{2j}$ and
$\|f\|_{2j} \le \|F\|_{2j}$ (Section 1, L158–161). -/
theorem memLp_and_l2j_norm_le_of_isFourierMajorant {j : ℕ} (hj : 1 ≤ j) {f F : AddCircle T → ℂ}
    (h : AddCircle.IsFourierMajorant f F)
    (hF : MemLp F (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle) :
    MemLp f (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle ∧
      eLpNorm f (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle ≤
        eLpNorm F (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [show (1 : ℝ) ≤ (j : ℝ) from by exact_mod_cast hj])
  have hup := AddCircle.hasUpperMajorantProperty_two_mul (T := T) hj
  have hbound : ∀ N : ℕ, eLpNorm (AddCircle.circleCesaroMean N f) (ENNReal.ofReal (2 * (j : ℝ)))
        AddCircle.haarAddCircle ≤
      eLpNorm F (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle := fun N ↦ by
    calc eLpNorm (AddCircle.circleCesaroMean N f) (ENNReal.ofReal (2 * (j : ℝ)))
            AddCircle.haarAddCircle
        ≤ eLpNorm (AddCircle.circleCesaroMean N F) (ENNReal.ofReal (2 * (j : ℝ)))
            AddCircle.haarAddCircle :=
          hup.2 _ _ (AddCircle.continuous_circleCesaroMean N f)
            (AddCircle.continuous_circleCesaroMean N F) (isFourierMajorant_circleCesaroMean h N)
      _ ≤ eLpNorm F (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
          AddCircle.eLpNorm_circleCesaroMean_le hp1 N hF
  have htend_l1 := AddCircle.tendsto_eLpNorm_circleCesaroMean_sub le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr h.integrable_left)
  have hmeas_tend : TendstoInMeasure AddCircle.haarAddCircle
      (fun N ↦ AddCircle.circleCesaroMean N f) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero htend_l1
  have hle := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbound) hmeas_tend
    fun N ↦ (AddCircle.continuous_circleCesaroMean N f).aestronglyMeasurable
  exact ⟨lt_of_le_of_lt hle hF.eLpNorm_lt_top, hle⟩

/-- Norm comparison form of `memLp_and_l2j_norm_le_of_isFourierMajorant`: if `F` majorizes `f`
and `F ∈ L^{2j}` ($j \ge 1$), then `‖f‖_{2j} ≤ ‖F‖_{2j}` (Section 1, L158–161). -/
theorem l2j_norm_le_of_isFourierMajorant {j : ℕ} (hj : 1 ≤ j) {f F : AddCircle T → ℂ}
    (hF : MemLp F (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle)
    (h : AddCircle.IsFourierMajorant f F) :
    eLpNorm f (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle ≤
      eLpNorm F (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle :=
  (memLp_and_l2j_norm_le_of_isFourierMajorant hj h hF).2

/-- If $F$ majorizes $f$ and $F \in L^\infty$, then $\|f\|_\infty \le \|F\|_\infty$
(Section 1, L162). -/
theorem linfty_norm_le_of_isFourierMajorant {f F : AddCircle T → ℂ}
    (h : AddCircle.IsFourierMajorant f F) (hF : MemLp F ⊤ AddCircle.haarAddCircle) :
    eLpNorm f ⊤ AddCircle.haarAddCircle ≤ eLpNorm F ⊤ AddCircle.haarAddCircle := by
  let M : ℝ := (eLpNorm F ⊤ AddCircle.haarAddCircle).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_eq : ENNReal.ofReal M = eLpNorm F ⊤ AddCircle.haarAddCircle :=
    ENNReal.ofReal_toReal hF.eLpNorm_ne_top
  have hae_F : ∀ᵐ y ∂AddCircle.haarAddCircle, ‖F y‖ ≤ M := by
    have hae := ae_le_lpNorm_exponent_top hF
    simpa only [← toReal_eLpNorm] using hae
  have hae_Fneg : ∀ᵐ y ∂AddCircle.haarAddCircle, ‖F (0 - y)‖ ≤ M := by
    have hmp := Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := T))
    simpa only [zero_sub] using hmp.quasiMeasurePreserving.ae hae_F
  have hces_le : ∀ N : ℕ, 0 < N → ∀ x : AddCircle T,
      ‖AddCircle.circleCesaroMean N f x‖ ≤ M := fun N hN x ↦ by
    have hw_nn : ∀ m ∈ Finset.Ioo (-(N : ℤ)) N, 0 ≤ 1 - |(m : ℝ)| / N := fun m hm ↦ by
      rw [Finset.mem_Ioo] at hm
      have hmn : |(m : ℝ)| ≤ (N : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hm.1.le, by exact_mod_cast hm.2.le⟩
      exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hN)).mpr hmn)
    have hbound1 : ‖AddCircle.circleCesaroMean N f x‖ ≤
        ∑ m ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(m : ℝ)| / N) * ‖fourierCoeff f m‖ := by
      rw [AddCircle.circleCesaroMean_eq_sum]
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw_nn m hm),
        fourier_apply, Circle.norm_coe, one_mul]
    have hbound2 : (∑ m ∈ Finset.Ioo (-(N : ℤ)) N, (1 - |(m : ℝ)| / N) * ‖fourierCoeff f m‖) ≤
        (AddCircle.circleCesaroMean N F 0).re := by
      rw [AddCircle.circleCesaroMean_eq_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [fourier_eval_zero, smul_eq_mul, one_smul, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (h.norm_fourierCoeff_le_re m) (hw_nn m hm)
    have hbound3 : (AddCircle.circleCesaroMean N F 0).re ≤
        ‖AddCircle.circleCesaroMean N F 0‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hbound4 : ‖AddCircle.circleCesaroMean N F 0‖ ≤ M := by
      rw [AddCircle.circleCesaroMean_eq_circleConv N h.integrable_right 0,
        AddCircle.circleConv_apply]
      have hint_maj : Integrable (fun y : AddCircle T ↦
          (AddCircle.circleFejerKernel N y).re * M) AddCircle.haarAddCircle :=
        ((Complex.continuous_re.comp (AddCircle.continuous_circleFejerKernel (T := T) N)).mul
          continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hnorm_ae : ∀ᵐ y ∂AddCircle.haarAddCircle,
          ‖AddCircle.circleFejerKernel N y • F (0 - y)‖ ≤
            (AddCircle.circleFejerKernel N y).re * M := by
        filter_upwards [hae_Fneg] with y hy
        rw [smul_eq_mul, norm_mul]
        have hre_nn : 0 ≤ (AddCircle.circleFejerKernel N y).re :=
          AddCircle.circleFejerKernel_re_nonneg N y
        have hk_norm : ‖AddCircle.circleFejerKernel N y‖ =
            (AddCircle.circleFejerKernel N y).re := by
          have hz : ((AddCircle.circleFejerKernel N y).re : ℂ) =
              AddCircle.circleFejerKernel N y :=
            AddCircle.ofReal_re_circleFejerKernel N y
          conv_lhs => rw [← hz]
          rw [Complex.norm_real, Real.norm_of_nonneg hre_nn]
        rw [hk_norm]
        exact mul_le_mul_of_nonneg_left hy hre_nn
      refine (norm_integral_le_of_norm_le hint_maj hnorm_ae).trans_eq ?_
      rw [integral_mul_const]
      have hk_int := AddCircle.integral_circleFejerKernel (T := T) hN
      have hre_eq : ∫ y : AddCircle T, (AddCircle.circleFejerKernel N y).re
            ∂AddCircle.haarAddCircle =
          (∫ y : AddCircle T, AddCircle.circleFejerKernel N y
            ∂AddCircle.haarAddCircle).re := by
        have hkc : Integrable (AddCircle.circleFejerKernel (T := T) N) AddCircle.haarAddCircle :=
          (AddCircle.continuous_circleFejerKernel (T := T) N).integrable_of_hasCompactSupport
            (.of_compactSpace _)
        simpa using (Complex.reCLM.integral_comp_comm hkc)
      rw [hre_eq, hk_int, Complex.one_re, one_mul]
    exact hbound1.trans (hbound2.trans (hbound3.trans hbound4))
  have hbound : ∀ᶠ N in atTop,
      eLpNorm (AddCircle.circleCesaroMean N f) ⊤ AddCircle.haarAddCircle ≤
        eLpNorm F ⊤ AddCircle.haarAddCircle := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    rw [← hM_eq]
    simpa using eLpNorm_le_of_ae_bound (p := ⊤) (μ := AddCircle.haarAddCircle)
      (AddCircle.continuous_circleCesaroMean N f).aestronglyMeasurable
      (Eventually.of_forall (hces_le N hN))
  have htend_l1 := AddCircle.tendsto_eLpNorm_circleCesaroMean_sub le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr h.integrable_left)
  exact eLpNorm_le_of_tendstoInMeasure hbound
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero htend_l1)
    fun N ↦ (AddCircle.continuous_circleCesaroMean N f).aestronglyMeasurable

/-- Exact $L^1$ lower majorant theorem with constant $L(1) = 1$: every $f \in L^1$ factors as
$f_1 f_2$ with $\|f_1\|_2 \|f_2\|_2 = \|f\|_1$, and $F = F_1 F_2$ majorizes $f$ with
$\|F\|_1 \le \|f\|_1$ (Section 1, L253–268). -/
theorem l1_lower_majorant {f : AddCircle T → ℂ} (hf : MemLp f 1 AddCircle.haarAddCircle) :
    ∃ F : AddCircle T → ℂ, AddCircle.IsFourierMajorant f F ∧ MemLp F 1 AddCircle.haarAddCircle ∧
      eLpNorm F 1 AddCircle.haarAddCircle ≤ eLpNorm f 1 AddCircle.haarAddCircle := by
  let f₁ : AddCircle T → ℂ := fun x ↦
    if f x = 0 then 0 else ((Real.sqrt ‖f x‖ : ℝ) : ℂ) * (f x / ((‖f x‖ : ℝ) : ℂ))
  let f₂ : AddCircle T → ℂ := fun x ↦ ((Real.sqrt ‖f x‖ : ℝ) : ℂ)
  have hf_prod : f₁ * f₂ = f := by
    ext x
    by_cases hx : f x = 0
    · simp [f₁, f₂, hx]
    · simp only [Pi.mul_apply, f₁, f₂, hx, ↓reduceIte]
      have hnx : (‖f x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
      calc (((Real.sqrt ‖f x‖ : ℝ) : ℂ) * (f x / ((‖f x‖ : ℝ) : ℂ))) *
              ((Real.sqrt ‖f x‖ : ℝ) : ℂ)
          = (((Real.sqrt ‖f x‖ * Real.sqrt ‖f x‖ : ℝ) : ℂ) / ((‖f x‖ : ℝ) : ℂ)) * f x := by
            push_cast; ring
        _ = f x := by
            rw [Real.mul_self_sqrt (norm_nonneg _), div_self hnx, one_mul]
  have hf₁_norm : ∀ x, ‖f₁ x‖ ^ 2 = ‖f x‖ := fun x ↦ by
    by_cases hx : f x = 0
    · simp [f₁, hx]
    · simp only [f₁, hx, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hx), mul_one, Real.sq_sqrt (norm_nonneg _)]
  have hf₂_norm : ∀ x, ‖f₂ x‖ ^ 2 = ‖f x‖ := fun x ↦ by
    simp only [f₂, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (norm_nonneg _)]
  have hm₁ : AEStronglyMeasurable f₁ AddCircle.haarAddCircle := by
    have hm := hf.aestronglyMeasurable
    have hfun : Measurable (fun z : ℂ ↦
        if z = 0 then 0 else ((Real.sqrt ‖z‖ : ℝ) : ℂ) * (z / ((‖z‖ : ℝ) : ℂ))) := by
      refine Measurable.ite
        (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
      refine (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).mul ?_
      exact measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)
    exact (hfun.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
  have hm₂ : AEStronglyMeasurable f₂ AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp continuous_norm.measurable)).comp_aemeasurable
      hf.aestronglyMeasurable.aemeasurable |>.aestronglyMeasurable
  have hf₁_l2 : MemLp f₁ 2 AddCircle.haarAddCircle := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm₁]
    simp only [ENNReal.toReal_ofNat]
    have hl := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top one_ne_zero (by norm_num)
      hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hl
    refine lt_of_le_of_lt (le_of_eq ?_) hl
    congr 1 with x
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two, hf₁_norm x]
  have hf₂_l2 : MemLp f₂ 2 AddCircle.haarAddCircle := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm₂]
    simp only [ENNReal.toReal_ofNat]
    have hl := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top one_ne_zero (by norm_num)
      hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hl
    refine lt_of_le_of_lt (le_of_eq ?_) hl
    congr 1 with x
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two, hf₂_norm x]
  obtain ⟨F₁, hF₁_ex, hF₁_l2, hF₁_norm⟩ := l2_lower_majorant hf₁_l2
  obtain ⟨F₂, hF₂_ex, hF₂_l2, hF₂_norm⟩ := l2_lower_majorant hf₂_l2
  have hprod_int : Integrable (F₁ * F₂) AddCircle.haarAddCircle := hF₁_l2.integrable_mul hF₂_l2
  refine ⟨F₁ * F₂, ?_, memLp_one_iff_integrable.mpr hprod_int, ?_⟩
  · rw [← hf_prod]
    exact hF₁_ex.isFourierMajorant.mul_of_memLp_two hf₁_l2 hF₁_l2 hf₂_l2 hF₂_l2
      hF₂_ex.isFourierMajorant
  · have hcs : eLpNorm (F₁ * F₂) 1 AddCircle.haarAddCircle ≤
        eLpNorm F₁ 2 AddCircle.haarAddCircle * eLpNorm F₂ 2 AddCircle.haarAddCircle := by
      simpa [Pi.smul_def, smul_eq_mul] using
        eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := AddCircle.haarAddCircle (T := T))
          (p := 2) (q := 2) (r := 1) (φ := F₁) (f := F₂) zero_lt_one
    have hnorm2_sq : ∀ (g : AddCircle T → ℂ), MemLp g 2 AddCircle.haarAddCircle →
        (∀ x, ‖g x‖ ^ 2 = ‖f x‖) →
        eLpNorm g 2 AddCircle.haarAddCircle ^ (2 : ℝ) = eLpNorm f 1 AddCircle.haarAddCircle :=
      fun g hg hgn ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hg.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      congr 1 with x
      rw [← ofReal_norm, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two, hgn x]
    have h1 : eLpNorm F₁ 2 AddCircle.haarAddCircle * eLpNorm F₂ 2 AddCircle.haarAddCircle =
        eLpNorm f₁ 2 AddCircle.haarAddCircle * eLpNorm f₂ 2 AddCircle.haarAddCircle := by
      rw [hF₁_norm, hF₂_norm]
    have h2 : eLpNorm f₁ 2 AddCircle.haarAddCircle * eLpNorm f₂ 2 AddCircle.haarAddCircle =
        eLpNorm f 1 AddCircle.haarAddCircle := by
      have hs1 := hnorm2_sq f₁ hf₁_l2 hf₁_norm
      have hs2 := hnorm2_sq f₂ hf₂_l2 hf₂_norm
      have hs1' : eLpNorm f₁ 2 AddCircle.haarAddCircle =
          eLpNorm f 1 AddCircle.haarAddCircle ^ (1 / 2 : ℝ) := by
        rw [← hs1, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one]
      have hs2' : eLpNorm f₂ 2 AddCircle.haarAddCircle =
          eLpNorm f 1 AddCircle.haarAddCircle ^ (1 / 2 : ℝ) := by
        rw [← hs2, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one]
      rw [hs1', hs2', ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      norm_num
    exact hcs.trans (h1.trans h2).le

end IntroAndExistence

section MajorantProperties

/-- **Lower majorant property** on `AddCircle T` at exponent `p` with constant `L`
(Section 1, \eqref{eq:lowmajor}). -/
def HasLowerMajorantProperty (T : ℝ) [Fact (0 < T)] (p L : ℝ) : Prop :=
  0 < p ∧ 0 < L ∧ ∀ f : AddCircle T → ℂ, MemLp f (ENNReal.ofReal p) AddCircle.haarAddCircle →
    ∃ F : AddCircle T → ℂ, AddCircle.IsFourierMajorant f F ∧
      MemLp F (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
      eLpNorm F (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        ENNReal.ofReal L * eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle

/-- **Upper majorant property with constant `U`** on `AddCircle T` at exponent `p`
(Section 1, \eqref{eq:upper}). -/
def HasUpperMajorantPropertyWith (T : ℝ) [Fact (0 < T)] (p U : ℝ) : Prop :=
  0 < p ∧ 0 < U ∧ ∀ f g : AddCircle T → ℂ, AddCircle.IsFourierMajorant f g →
    MemLp g (ENNReal.ofReal p) AddCircle.haarAddCircle →
    MemLp f (ENNReal.ofReal p) AddCircle.haarAddCircle ∧
      eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
        ENNReal.ofReal U * eLpNorm g (ENNReal.ofReal p) AddCircle.haarAddCircle

end MajorantProperties

section IntroDuality

variable {T : ℝ} [Fact (0 < T)]

/-- Section 1 duality implication (L285–292): if $L^p$ has the lower majorant
property with constant $L$, then its dual space $L^{p'}$ has the upper majorant property with
constant $U(p') \le L$. -/
theorem hasUpperMajorantPropertyWith_of_hasLowerMajorantProperty {p q L : ℝ}
    (hpq : Real.HolderConjugate p q) (hlow : HasLowerMajorantProperty T p L) :
    HasUpperMajorantPropertyWith T q L := by
  have hq0 : 0 < q := hpq.symm.pos
  have hp0 : 0 < p := hpq.pos
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) :=
    ennreal_holderConjugate_ofReal hpq.symm
  have h_mem_case : ∀ f g : AddCircle T → ℂ, AddCircle.IsFourierMajorant f g →
      MemLp f (ENNReal.ofReal q) AddCircle.haarAddCircle →
      MemLp g (ENNReal.ofReal q) AddCircle.haarAddCircle →
      eLpNorm f (ENNReal.ofReal q) AddCircle.haarAddCircle ≤
        ENNReal.ofReal L * eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle := by
    intro f g hmaj hf hg
    let h₀ : AddCircle T → ℂ := LpPowDual q f
    have hh₀_mem : MemLp h₀ (ENNReal.ofReal p) AddCircle.haarAddCircle :=
      memLp_LpPowDual hpq.symm hf
    obtain ⟨H, hH_maj, hH_mem, hH_norm⟩ := hlow.2.2 h₀ hh₀_mem
    have hboundN : ∀ N : ℕ, ‖∫ x, AddCircle.circleCesaroMean N f x * starRingEnd ℂ (h₀ x)
          ∂AddCircle.haarAddCircle‖ ≤
        (ENNReal.ofReal L * eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle *
          eLpNorm h₀ (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := fun N ↦ by
      let S := Finset.Ioo (-(N : ℤ)) N
      have hparseval : ∀ (u v : AddCircle T → ℂ), Integrable u AddCircle.haarAddCircle →
          Integrable v AddCircle.haarAddCircle →
          (∫ x, AddCircle.circleCesaroMean N u x * starRingEnd ℂ (v x)
            ∂AddCircle.haarAddCircle) =
            ∑ n ∈ S, ((1 - |(n : ℝ)| / N : ℝ) : ℂ) *
              fourierCoeff u n * starRingEnd ℂ (fourierCoeff v n) := fun u v _ hv ↦ by
        have heq : (fun x ↦ AddCircle.circleCesaroMean N u x * starRingEnd ℂ (v x)) =
            fun x ↦ ∑ n ∈ S, ((1 - |(n : ℝ)| / N : ℝ) : ℂ) *
              fourierCoeff u n * (fourier n x * starRingEnd ℂ (v x)) := by
          ext x
          rw [AddCircle.circleCesaroMean_eq_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [smul_eq_mul, smul_eq_mul]; ring
        rw [heq, integral_finsetSum S]
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp_rw [mul_assoc, integral_const_mul]
          congr 2
          have hconj : starRingEnd ℂ (fourierCoeff v n) =
              ∫ x, fourier n x * starRingEnd ℂ (v x) ∂AddCircle.haarAddCircle := by
            rw [fourierCoeff, ← integral_conj]
            congr 1 with x
            rw [smul_eq_mul, map_mul, ← fourier_neg, neg_neg]
          exact hconj.symm
        · intro n _
          simpa only [smul_eq_mul] using
            (((memLp_conj (memLp_one_iff_integrable.mpr hv)).integrable le_rfl).fourier_smul
              n).const_mul _
      have hterm_le : ‖∑ n ∈ S, ((1 - |(n : ℝ)| / N : ℝ) : ℂ) *
            fourierCoeff f n * starRingEnd ℂ (fourierCoeff h₀ n)‖ ≤
          (∑ n ∈ S, ((1 - |(n : ℝ)| / N : ℝ) : ℂ) *
            fourierCoeff g n * starRingEnd ℂ (fourierCoeff H n)).re := by
        rw [Complex.re_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
        have hw : 0 ≤ 1 - |(n : ℝ)| / N := by
          rcases Nat.eq_zero_or_pos N with rfl | hN
          · simp [S] at hn
          · rw [Finset.mem_Ioo] at hn
            exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hN)).mpr
              (abs_le.mpr ⟨by exact_mod_cast hn.1.le, by exact_mod_cast hn.2.le⟩))
        have hgw := hmaj.norm_fourierCoeff_le_re n
        have hHw := hH_maj.norm_fourierCoeff_le_re n
        have hgi := hmaj.im_fourierCoeff_eq_zero n
        have hHi := hH_maj.im_fourierCoeff_eq_zero n
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, RCLike.norm_conj,
          Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im, hgi, hHi]
        simp only [zero_mul, sub_zero, neg_zero]
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul hgw hHw (norm_nonneg _) (norm_nonneg _ |>.trans hgw)) hw
        linarith
      have hre_le_norm :
          (∫ x, AddCircle.circleCesaroMean N g x * starRingEnd ℂ (H x)
            ∂AddCircle.haarAddCircle).re ≤
            ‖∫ x, AddCircle.circleCesaroMean N g x * starRingEnd ℂ (H x)
              ∂AddCircle.haarAddCircle‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      have hholder : ‖∫ x, AddCircle.circleCesaroMean N g x * starRingEnd ℂ (H x)
            ∂AddCircle.haarAddCircle‖ₑ ≤
          eLpNorm (AddCircle.circleCesaroMean N g) (ENNReal.ofReal q) AddCircle.haarAddCircle *
            eLpNorm H (ENNReal.ofReal p) AddCircle.haarAddCircle := by
        have h1 := TauCeti.enorm_integral_mul_le (μ := AddCircle.haarAddCircle (T := T))
          (p := ENNReal.ofReal q) (q := ENNReal.ofReal p)
          (u := AddCircle.circleCesaroMean N g) (v := fun x ↦ starRingEnd ℂ (H x))
        rwa [show (fun x ↦ starRingEnd ℂ (H x)) = star H from rfl, eLpNorm_star] at h1
      have hprod_le :
          eLpNorm (AddCircle.circleCesaroMean N g) (ENNReal.ofReal q) AddCircle.haarAddCircle *
              eLpNorm H (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
            ENNReal.ofReal L * eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle *
              eLpNorm h₀ (ENNReal.ofReal p) AddCircle.haarAddCircle := by
        calc eLpNorm (AddCircle.circleCesaroMean N g) (ENNReal.ofReal q) AddCircle.haarAddCircle *
                eLpNorm H (ENNReal.ofReal p) AddCircle.haarAddCircle
            ≤ eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle *
                (ENNReal.ofReal L * eLpNorm h₀ (ENNReal.ofReal p) AddCircle.haarAddCircle) :=
              mul_le_mul' (AddCircle.eLpNorm_circleCesaroMean_le hq1 N hg) hH_norm
          _ = ENNReal.ofReal L * eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle *
                eLpNorm h₀ (ENNReal.ofReal p) AddCircle.haarAddCircle := by ring
      have hne_top :
          ENNReal.ofReal L * eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle *
              eLpNorm h₀ (ENNReal.ofReal p) AddCircle.haarAddCircle ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)
          hh₀_mem.eLpNorm_ne_top
      calc ‖∫ x, AddCircle.circleCesaroMean N f x * starRingEnd ℂ (h₀ x)
              ∂AddCircle.haarAddCircle‖
          = ‖∑ n ∈ S, ((1 - |(n : ℝ)| / N : ℝ) : ℂ) *
              fourierCoeff f n * starRingEnd ℂ (fourierCoeff h₀ n)‖ := by
            rw [hparseval f h₀ hmaj.integrable_left (hh₀_mem.integrable hp1)]
        _ ≤ (∑ n ∈ S, ((1 - |(n : ℝ)| / N : ℝ) : ℂ) *
              fourierCoeff g n * starRingEnd ℂ (fourierCoeff H n)).re := hterm_le
        _ = (∫ x, AddCircle.circleCesaroMean N g x * starRingEnd ℂ (H x)
              ∂AddCircle.haarAddCircle).re := by
            rw [← hparseval g H hmaj.integrable_right (hH_mem.integrable hp1)]
        _ ≤ ‖∫ x, AddCircle.circleCesaroMean N g x * starRingEnd ℂ (H x)
              ∂AddCircle.haarAddCircle‖ := hre_le_norm
        _ ≤ (ENNReal.ofReal L * eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle *
              eLpNorm h₀ (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal := by
            have hnm : ‖∫ x, AddCircle.circleCesaroMean N g x * starRingEnd ℂ (H x)
                  ∂AddCircle.haarAddCircle‖ =
                ‖∫ x, AddCircle.circleCesaroMean N g x * starRingEnd ℂ (H x)
                  ∂AddCircle.haarAddCircle‖ₑ.toReal := by
              rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
            rw [hnm]
            exact ENNReal.toReal_mono hne_top (hholder.trans hprod_le)
    have hlim_int : Tendsto (fun N : ℕ ↦ ‖∫ x, AddCircle.circleCesaroMean N f x *
          starRingEnd ℂ (h₀ x) ∂AddCircle.haarAddCircle‖) atTop
        (𝓝 ‖∫ x, f x * starRingEnd ℂ (h₀ x) ∂AddCircle.haarAddCircle‖) := by
      refine Filter.Tendsto.norm ?_
      have hdiff_l1 : Tendsto (fun N : ℕ ↦ ‖∫ x, (AddCircle.circleCesaroMean N f x - f x) *
            starRingEnd ℂ (h₀ x) ∂AddCircle.haarAddCircle‖) atTop (𝓝 0) := by
        have hbound_N : ∀ N, ‖∫ x, (AddCircle.circleCesaroMean N f x - f x) *
              starRingEnd ℂ (h₀ x) ∂AddCircle.haarAddCircle‖ ≤
            (eLpNorm (AddCircle.circleCesaroMean N f - f) (ENNReal.ofReal q)
              AddCircle.haarAddCircle * eLpNorm h₀ (ENNReal.ofReal p)
              AddCircle.haarAddCircle).toReal := fun N ↦ by
          have hnm : ‖∫ x, (AddCircle.circleCesaroMean N f x - f x) * starRingEnd ℂ (h₀ x)
                ∂AddCircle.haarAddCircle‖ =
              ‖∫ x, (AddCircle.circleCesaroMean N f x - f x) * starRingEnd ℂ (h₀ x)
                ∂AddCircle.haarAddCircle‖ₑ.toReal := by
            rw [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
          rw [hnm]
          refine ENNReal.toReal_mono (ENNReal.mul_ne_top ?_ hh₀_mem.eLpNorm_ne_top) ?_
          · exact ((AddCircle.continuous_circleCesaroMean N f).memLp_top_of_hasCompactSupport
              (.of_compactSpace _) _ |>.mono_exponent le_top |>.sub hf).eLpNorm_ne_top
          · have h1 := TauCeti.enorm_integral_mul_le (μ := AddCircle.haarAddCircle (T := T))
              (p := ENNReal.ofReal q) (q := ENNReal.ofReal p)
              (u := fun x ↦ AddCircle.circleCesaroMean N f x - f x)
              (v := fun x ↦ starRingEnd ℂ (h₀ x))
            rwa [show (fun x ↦ starRingEnd ℂ (h₀ x)) = star h₀ from rfl, eLpNorm_star] at h1
        have h0 : Tendsto (fun N : ℕ ↦ (eLpNorm (AddCircle.circleCesaroMean N f - f)
              (ENNReal.ofReal q) AddCircle.haarAddCircle *
              eLpNorm h₀ (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal) atTop (𝓝 0) := by
          have ht1 : Tendsto (fun N : ℕ ↦ (eLpNorm (AddCircle.circleCesaroMean N f - f)
                (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal) atTop (𝓝 0) := by
            simpa only [Function.comp_def, ENNReal.toReal_zero] using
              (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
                (AddCircle.tendsto_eLpNorm_circleCesaroMean_sub hq1 ENNReal.ofReal_ne_top hf)
          have ht2 := ht1.mul_const (eLpNorm h₀ (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal
          rw [zero_mul] at ht2
          exact ht2.congr fun N ↦ ENNReal.toReal_mul.symm
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun _ ↦ norm_nonneg _) hbound_N
      have heq_sub : ∀ N, ∫ x, AddCircle.circleCesaroMean N f x * starRingEnd ℂ (h₀ x)
            ∂AddCircle.haarAddCircle -
          ∫ x, f x * starRingEnd ℂ (h₀ x) ∂AddCircle.haarAddCircle =
          ∫ x, (AddCircle.circleCesaroMean N f x - f x) * starRingEnd ℂ (h₀ x)
            ∂AddCircle.haarAddCircle := fun N ↦ by
        have hi1 : Integrable (fun x ↦ AddCircle.circleCesaroMean N f x * starRingEnd ℂ (h₀ x))
            AddCircle.haarAddCircle := by
          have hmN : MemLp (AddCircle.circleCesaroMean N f) (ENNReal.ofReal q)
              AddCircle.haarAddCircle :=
            (AddCircle.continuous_circleCesaroMean N f).memLp_top_of_hasCompactSupport
              (.of_compactSpace _) _ |>.mono_exponent le_top
          simpa [Pi.mul_def] using hmN.integrable_mul (memLp_conj hh₀_mem)
        have hi2 : Integrable (fun x ↦ f x * starRingEnd ℂ (h₀ x)) AddCircle.haarAddCircle := by
          simpa [Pi.mul_def] using hf.integrable_mul (memLp_conj hh₀_mem)
        rw [← integral_sub hi1 hi2]
        congr 1 with x
        ring
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hdiff_l1.congr fun N ↦ (congrArg norm (heq_sub N)).symm
    have hnorm_pair : ‖∫ x, f x * starRingEnd ℂ (h₀ x) ∂AddCircle.haarAddCircle‖ =
        (eLpNorm f (ENNReal.ofReal q) AddCircle.haarAddCircle ^ q).toReal := by
      have hconj : (∫ x, f x * starRingEnd ℂ (h₀ x) ∂AddCircle.haarAddCircle) =
          starRingEnd ℂ (∫ x, h₀ x * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle) := by
        rw [← integral_conj]
        congr 1 with x
        simp [mul_comm]
      have h_int_eq : (∫ x, ‖f x‖ ^ q ∂AddCircle.haarAddCircle) =
          (eLpNorm f (ENNReal.ofReal q) AddCircle.haarAddCircle ^ q).toReal := by
        rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hq0.le]
        have hpos_int : 0 ≤ ∫ x, ‖f x‖ ^ q ∂AddCircle.haarAddCircle :=
          integral_nonneg fun _ ↦ by positivity
        rw [← ENNReal.toReal_rpow,
          ENNReal.toReal_ofReal (Real.rpow_nonneg hpos_int _),
          ← Real.rpow_mul hpos_int, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
      rw [hconj, RCLike.norm_conj, show h₀ = LpPowDual q f from rfl,
        integral_mul_conj_LpPowDual hpq.symm.lt f, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity), h_int_eq]
    have hle_final := le_of_tendsto hlim_int (Eventually.of_forall hboundN)
    rw [hnorm_pair] at hle_final
    rcases eq_or_ne (eLpNorm f (ENNReal.ofReal q) AddCircle.haarAddCircle) 0 with hf0 | hf_ne0
    · rw [hf0]; simp
    have hnf_pos : 0 < (eLpNorm f (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal :=
      ENNReal.toReal_pos hf_ne0 hf.eLpNorm_ne_top
    have hnu_eq : (eLpNorm h₀ (ENNReal.ofReal p) AddCircle.haarAddCircle).toReal =
        (eLpNorm f (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal ^ (q - 1) := by
      dsimp only [h₀]
      rw [eLpNorm_LpPowDual hpq.symm hf, ← ENNReal.toReal_rpow]
      congr 1
      have hinv := hpq.inv_add_inv_eq_one
      field_simp [hp0.ne', hq0.ne'] at hinv ⊢
      linarith
    have hle_real : (eLpNorm f (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal ^ q ≤
        L * (eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal *
          (eLpNorm f (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal ^ (q - 1) := by
      rwa [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hlow.2.1.le, hnu_eq] at hle_final
    have hpow_split : (eLpNorm f (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal ^ q =
        (eLpNorm f (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal *
          (eLpNorm f (ENNReal.ofReal q) AddCircle.haarAddCircle).toReal ^ (q - 1) := by
      have h1 : (1 : ℝ) + (q - 1) = q := by ring
      conv_lhs => arg 2; rw [← h1]
      rw [Real.rpow_add hnf_pos, Real.rpow_one]
    rw [hpow_split] at hle_real
    have hcancel := le_of_mul_le_mul_right hle_real
      (Real.rpow_pos_of_pos hnf_pos (q - 1))
    rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hg.eLpNorm_ne_top,
      ← ENNReal.ofReal_mul hlow.2.1.le]
    exact ENNReal.ofReal_le_ofReal hcancel
  refine ⟨hq0, hlow.2.1, fun f g hmaj hg ↦ ?_⟩
  have hbound : ∀ N : ℕ,
      eLpNorm (AddCircle.circleCesaroMean N f) (ENNReal.ofReal q) AddCircle.haarAddCircle ≤
        ENNReal.ofReal L * eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle := fun N ↦ by
    have hfN : MemLp (AddCircle.circleCesaroMean N f) (ENNReal.ofReal q) AddCircle.haarAddCircle :=
      (AddCircle.continuous_circleCesaroMean N f).memLp_top_of_hasCompactSupport
        (.of_compactSpace _) _ |>.mono_exponent le_top
    have hgN : MemLp (AddCircle.circleCesaroMean N g) (ENNReal.ofReal q) AddCircle.haarAddCircle :=
      (AddCircle.continuous_circleCesaroMean N g).memLp_top_of_hasCompactSupport
        (.of_compactSpace _) _ |>.mono_exponent le_top
    calc eLpNorm (AddCircle.circleCesaroMean N f) (ENNReal.ofReal q) AddCircle.haarAddCircle
        ≤ ENNReal.ofReal L *
            eLpNorm (AddCircle.circleCesaroMean N g) (ENNReal.ofReal q) AddCircle.haarAddCircle :=
          h_mem_case _ _ (isFourierMajorant_circleCesaroMean hmaj N) hfN hgN
      _ ≤ ENNReal.ofReal L * eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle :=
          mul_le_mul' le_rfl (AddCircle.eLpNorm_circleCesaroMean_le hq1 N hg)
  have htend_l1 := AddCircle.tendsto_eLpNorm_circleCesaroMean_sub le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr hmaj.integrable_left)
  have hmeas_tend : TendstoInMeasure AddCircle.haarAddCircle
      (fun N ↦ AddCircle.circleCesaroMean N f) atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero htend_l1
  have hle := eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall hbound) hmeas_tend
    fun N ↦ (AddCircle.continuous_circleCesaroMean N f).aestronglyMeasurable
  have htop : ENNReal.ofReal L * eLpNorm g (ENNReal.ofReal q) AddCircle.haarAddCircle < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top
  exact ⟨lt_of_le_of_lt hle htop, hle⟩

end IntroDuality

end Papers.arxiv_2112_13799

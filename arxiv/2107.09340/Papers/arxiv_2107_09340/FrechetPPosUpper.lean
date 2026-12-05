module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Mehlitz, Gerd Wachsmuth,
   "Subdifferentiation of Nonconvex Sparsity-Promoting Functionals on Lebesgue Spaces",
   arXiv:2107.09340v1, https://arxiv.org/abs/2107.09340, DOI: https://doi.org/10.1137/21m1435173.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09340.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fréchet Subdifferential Upper Bound and Sufficiency for $q_{s,p}$ ($p \in (0, 1)$)

Scalar difference estimates, the pointwise derivative upper bound, Hölder and Chebyshev
measure-decay helpers, the $p$-exponent analogue of slow decrease, and sufficiency of $L^r$
derivative regularity for membership in $\widehat{\partial} q_{s,p}(\bar u)$, formalizing the first
half of §4.1 of Patrick Mehlitz and Gerd Wachsmuth, *Subdifferentiation of nonconvex
sparsity-promoting functionals on Lebesgue spaces*
(`SubdifferentialsSparsity.tex`, `arXiv:2107.09340v1`, lines
1415–1745) on general finite measure spaces without atomlessness.

## Main declarations

- `ae_eq_mul_rpow_of_mem_lpFrechetSubdiff`, `lpFrechetSubdiff_sparsityFunctional_subset`.
- `eLpNorm_restrict_toReal_tendsto_zero`, `holder_integral_mul_le_eLpNorm`, `memLp_derivFun`,
  `memLp_rpow_sub_one_of_ae_eq`, `measure_tendsto_zero_of_lp_tendsto_zero`.
- `tendsto_setLpNorm_rpow_div_of_memLp_rpow_sub_one`.
- `zero_mem_lpFrechetSubdiff_sparsityFunctional_zero`, `liminf_support_part_nonneg`,
  `derivFun_mem_lpFrechetSubdiff_sparsityFunctional`.

## Source correspondence

- Lemma 4.1:
  `ae_eq_mul_rpow_of_mem_lpFrechetSubdiff`, `lpFrechetSubdiff_sparsityFunctional_subset`.
- Eq. (4.3): `eLpNorm_restrict_toReal_tendsto_zero`, `holder_integral_mul_le_eLpNorm`,
  `measure_tendsto_zero_of_lp_tendsto_zero`, `tendsto_setLpNorm_rpow_div_of_memLp_rpow_sub_one`.
- Lemma 4.2, Eq. (4.1): `memLp_derivFun`,
  `memLp_rpow_sub_one_of_ae_eq`, `zero_mem_lpFrechetSubdiff_sparsityFunctional_zero`,
  `liminf_support_part_nonneg`, `derivFun_mem_lpFrechetSubdiff_sparsityFunctional`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_09340

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section ScalarInequalities

private lemma hasDerivAt_abs_rpow {p y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |y| ^ (p - 2) * y) y := by
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 y] fun t ↦ (-t) ^ p :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hneg) fun t (ht : t < 0) ↦ by
        simp [abs_of_neg ht]
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) ^ p) (p * (-y) ^ (p - 1) * (-1)) y := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) y := (hasDerivAt_id y).neg
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * (-y) ^ (p - 1)) (-y) :=
        Real.hasDerivAt_rpow_const (Or.inl (neg_pos.2 hneg).ne')
      exact h2.comp y h1
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    have hny : 0 < -y := neg_pos.2 hneg
    rw [abs_of_neg hneg]
    calc p * (-y) ^ (p - 1) * -1
        = -(p * (-y) ^ ((p - 2) + 1)) := by ring_nf
      _ = -(p * ((-y) ^ (p - 2) * (-y))) := by rw [Real.rpow_add hny, Real.rpow_one]
      _ = p * (-y) ^ (p - 2) * y := by ring
  · have hev : (fun t : ℝ ↦ |t| ^ p) =ᶠ[𝓝 y] fun t ↦ t ^ p :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos) fun t (ht : 0 < t) ↦ by
        simp [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * y ^ (p - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hpos]
    calc p * y ^ (p - 1)
        = p * y ^ ((p - 2) + 1) := by ring_nf
      _ = p * (y ^ (p - 2) * y) := by rw [Real.rpow_add hpos, Real.rpow_one]
      _ = p * y ^ (p - 2) * y := by ring

private lemma abs_rpow_sub_le_of_dist_lt {p ε y h : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε) (hy : ε < |y|) (hh : |h| ≤ ε / 2) :
    |(|y + h| ^ p - |y| ^ p)| ≤ p * (ε / 2) ^ (p - 1) * |h| := by
  have hseg : ∀ z ∈ uIcc y (y + h), ε / 2 ≤ |z| := fun z hz ↦ by
    have hzy : |z - y| ≤ |h| := by
      rcases le_total y (y + h) with hle | hle
      · rw [uIcc_of_le hle] at hz
        rw [abs_of_nonneg (sub_nonneg.2 hz.1), abs_of_nonneg (by linarith)]
        linarith [hz.2]
      · rw [uIcc_of_ge hle] at hz
        rw [abs_of_nonpos (sub_nonpos.2 hz.2), abs_of_nonpos (by linarith)]
        linarith [hz.1]
    have htri : |y| - |z - y| ≤ |z| := by linarith [abs_sub_abs_le_abs_sub y z, abs_sub_comm y z]
    linarith
  have hd : ∀ z ∈ uIcc y (y + h),
      HasDerivWithinAt (fun t : ℝ ↦ |t| ^ p) (p * |z| ^ (p - 2) * z) (uIcc y (y + h)) z :=
    fun z hz ↦ (hasDerivAt_abs_rpow (abs_pos.1 (lt_of_lt_of_le (half_pos hε)
      (hseg z hz)))).hasDerivWithinAt
  have hbound : ∀ z ∈ uIcc y (y + h), ‖p * |z| ^ (p - 2) * z‖ ≤ p * (ε / 2) ^ (p - 1) := by
    intro z hz
    have hz_pos : 0 < |z| := lt_of_lt_of_le (half_pos hε) (hseg z hz)
    have hval : ‖p * |z| ^ (p - 2) * z‖ = p * |z| ^ (p - 1) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp0,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _), mul_assoc,
        ← Real.rpow_add_one hz_pos.ne']
      ring_nf
    rw [hval]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos hε) (hseg z hz) (sub_nonpos.2 hp1.le)) hp0.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound (convex_uIcc y (y + h)) left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs, add_sub_cancel_left] using hmvt

private lemma one_add_rpow_sub_ge_neg_sq {p y : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hy1 : -1 / 2 < y) (hy2 : y < 1 / 2) :
    -y ^ 2 ≤ (1 + y) ^ p - 1 - p * y := by
  let φ : ℝ → ℝ := fun t ↦ (1 + t) ^ p - 1 - p * t + t ^ 2
  let φ' : ℝ → ℝ := fun t ↦ p * (1 + t) ^ (p - 1) - p + 2 * t
  have hpos : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), 0 < 1 + t := fun t ht ↦ by linarith [ht.1]
  have hd1 : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) (p * (1 + t) ^ (p - 1)) t := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hpos t ht).ne')).comp t
        ((hasDerivAt_id t).const_add 1)
      simpa only [Function.comp_def, mul_one] using hcomp
    have h2 : HasDerivAt (fun x : ℝ ↦ p * x) p t := by simpa using (hasDerivAt_id t).const_mul p
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact ((h1.sub_const 1).sub h2).add h3
  have hd2 : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt φ' (p * (p - 1) * (1 + t) ^ (p - 2) + 2) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (p - 1))
        ((p - 1) * (1 + t) ^ (p - 2)) t := by
      have hcomp := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (hpos t ht).ne')).comp t
        ((hasDerivAt_id t).const_add 1)
      simpa only [Function.comp_def, mul_one, show p - 1 - 1 = p - 2 by ring] using hcomp
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hres := ((h1.const_mul p).sub_const p).add h2
    exact hres.congr_deriv (by ring)
  have hφ'_mono : MonotoneOn φ' (Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun t ht ↦ (hd2 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd2 t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hd2 t ht').deriv]
    have h1t : (1 / 2 : ℝ) < 1 + t := by linarith [ht'.1]
    have hrpow : (1 + t) ^ (p - 2) ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) := by
      calc (1 + t) ^ (p - 2)
          ≤ (1 / 2 : ℝ) ^ (p - 2) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h1t.le (by linarith)
        _ ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hhalf : (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    rw [hhalf] at hrpow
    have hprod : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hpos_rpow : 0 ≤ (1 + t) ^ (p - 2) := Real.rpow_nonneg (hpos t ht').le _
    nlinarith
  have hφ'_zero : φ' 0 = 0 := by simp [φ']
  have hφ_zero : φ 0 = 0 := by simp [φ]
  have hφ_nonneg : 0 ≤ φ y := by
    rcases le_total 0 y with hy0 | hy0
    · have hmono : MonotoneOn φ (Ico (0 : ℝ) (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
          (fun t ht ↦ (hd1 t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hd1 t ⟨by linarith [(interior_subset ht).1],
            (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        have ht' : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
          ⟨by linarith [(interior_subset ht).1], (interior_subset ht).2⟩
        rw [(hd1 t ht').deriv, ← hφ'_zero]
        exact hφ'_mono ⟨by norm_num, by norm_num⟩ ht' (interior_subset ht).1
      simpa [hφ_zero] using hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy2⟩ hy0
    · have hanti : AntitoneOn φ (Ioc (-1 / 2 : ℝ) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
          (fun t ht ↦ (hd1 t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hd1 t ⟨(interior_subset ht).1,
            by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        have ht' : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
          ⟨(interior_subset ht).1, by linarith [(interior_subset ht).2]⟩
        rw [(hd1 t ht').deriv, ← hφ'_zero]
        exact hφ'_mono ht' ⟨by norm_num, by norm_num⟩ (interior_subset ht).2
      simpa [hφ_zero] using hanti ⟨hy1, hy0⟩ ⟨by norm_num, le_rfl⟩ hy0
  dsimp [φ] at hφ_nonneg; linarith

private lemma abs_one_add_rpow_sub_ge_neg_two_mul_abs {p y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    -2 * |y| ≤ |1 + y| ^ p - 1 - p * y := by
  rcases le_or_gt y (-1 / 2) with hle | hgt
  · have habs : |y| = -y := abs_of_neg (by linarith)
    have hrpow : 0 ≤ |1 + y| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    rw [habs]; nlinarith
  · rcases lt_or_ge y (1 / 2) with hlt | hge
    · have h1y : 0 < 1 + y := by linarith
      rw [abs_of_pos h1y]
      have hsq := one_add_rpow_sub_ge_neg_sq hp0 hp1 hgt hlt
      have habs : |y| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have hsq_le : y ^ 2 ≤ 2 * |y| := by
        rw [← sq_abs]; nlinarith [abs_nonneg y]
      linarith
    · have h1y : 1 ≤ |1 + y| := by rw [abs_of_pos (by linarith)]; linarith
      have hrpow : 1 ≤ |1 + y| ^ p := Real.one_le_rpow h1y hp0.le
      rw [abs_of_pos (by linarith)]
      nlinarith

end ScalarInequalities

section SubderivativeUpperBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private lemma setIntegral_deriv_sub_eq_zero_of_mem_lpFrechetSubdiff {s r : ℝ≥0∞}
    [Fact (1 ≤ s)] (hs_top : s ≠ ∞) [Fact (1 ≤ r)] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {uBar : Lp ℝ s μ} {η : Lp ℝ r μ}
    (hη : η ∈ lpFrechetSubdiff μ r (sparsityFunctional μ p) uBar)
    {ε : ℝ} (hε : 0 < ε) {B : Set Ω} (hB_meas : MeasurableSet B)
    (hB_lb : ∀ᵐ x ∂μ, x ∈ B → ε < |uBar x|) :
    ∫ x in B, (p * |uBar x| ^ (p - 2) * uBar x - η x) ∂μ = 0 := by
  have hs_pos : 0 < s.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne' hs_top
  have hps : p ≤ s.toReal :=
    hp1.le.trans (by simpa using ENNReal.toReal_mono hs_top (Fact.out : 1 ≤ s))
  have hη_int : Integrable η μ :=
    memLp_one_iff_integrable.1 ((Lp.memLp η).mono_exponent (Fact.out : 1 ≤ r))
  have hside : ∀ σ : ℝ, |σ| = 1 →
      0 ≤ ∫ x in B, σ * (p * |uBar x| ^ (p - 2) * uBar x - η x) ∂μ := by
    intro σ hσ
    rcases eq_zero_or_pos (μ B) with hB0 | hB_pos
    · rw [Measure.restrict_eq_zero.2 hB0, integral_zero_measure]
    let mB : ℝ := (μ.real B) ^ (1 / s.toReal)
    have hmB_pos : 0 < mB := Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hB_pos.ne' (measure_ne_top μ B)) _
    let ind : Lp ℝ s μ := indicatorConstLp s hB_meas (measure_ne_top μ B) (1 : ℝ)
    have hind_norm : ‖ind‖ = mB := by
      simp [ind, mB, norm_indicatorConstLp (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne' hs_top]
    let t : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let h : ℕ → Lp ℝ s μ := fun k ↦ (σ * t k) • ind
    have ht_pos : ∀ k, 0 < t k := fun k ↦ inv_pos.2 (by positivity)
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hh_lim : Tendsto h atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ σ * t k) atTop (𝓝 0) := by
        simpa using ht_lim.const_mul σ
      simpa using h0.smul_const ind
    have hh_norm : ∀ k, ‖h k‖ = t k * mB := fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos (ht_pos k), hind_norm]
    let g : ℕ → Ω → ℝ := fun k x ↦
      ((k : ℝ) + 1) * (|uBar x + σ * t k| ^ p - |uBar x| ^ p) - σ * η x
    have hdiff : ∀ k : ℕ, ((k : ℝ) + 1) *
        (sparsityFunctional μ p (uBar + h k) - sparsityFunctional μ p uBar -
          ∫ x, η x * h k x ∂μ) = ∫ x in B, g k x ∂μ := by
      intro k
      have hint1 := integrable_abs_rpow_lp hs_top hp0 hps (uBar + h k)
      have hint2 := integrable_abs_rpow_lp hs_top hp0 hps uBar
      have hcoe_h : (h k : Ω → ℝ) =ᵐ[μ] B.indicator (fun _ ↦ σ * t k) := by
        filter_upwards [Lp.coeFn_smul (σ * t k) ind,
          indicatorConstLp_coeFn (p := s) (hs := hB_meas) (hμs := measure_ne_top μ B)
            (c := (1 : ℝ))] with x hsmul hind
        rw [hsmul, Pi.smul_apply, hind, smul_eq_mul]
        by_cases hx : x ∈ B <;> simp [hx]
      have hint3 : Integrable (fun x ↦ η x * h k x) μ := by
        refine (hη_int.abs.mul_const (|σ * t k|)).mono'
          ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable (h k))) ?_
        filter_upwards [hcoe_h] with x hx
        rw [Real.norm_eq_abs, hx, abs_mul]
        by_cases hxB : x ∈ B
        · simp [hxB]
        · simp only [Set.indicator_of_notMem hxB, abs_zero, mul_zero]; positivity
      have hint12 : Integrable (fun x ↦ |uBar x + h k x| ^ p - |uBar x| ^ p) μ := by
        refine (hint1.sub hint2).congr ?_
        filter_upwards [Lp.coeFn_add uBar (h k)] with x hadd
        change |((uBar + h k) : Lp ℝ s μ) x| ^ p - |uBar x| ^ p = _
        rw [hadd, Pi.add_apply]
      have hcongr12 : ∫ x, |((uBar + h k) : Lp ℝ s μ) x| ^ p - |uBar x| ^ p ∂μ =
          ∫ x, (|uBar x + h k x| ^ p - |uBar x| ^ p) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add uBar (h k)] with x hadd
        rw [hadd, Pi.add_apply]
      rw [sparsityFunctional_of_ne_zero μ hp0.ne', sparsityFunctional_of_ne_zero μ hp0.ne',
        ← integral_sub hint1 hint2, hcongr12, ← integral_sub hint12 hint3,
        ← integral_const_mul, ← integral_indicator hB_meas]
      refine integral_congr_ae ?_
      filter_upwards [hcoe_h] with x hhx
      rw [hhx]
      by_cases hxB : x ∈ B
      · simp only [Set.indicator_of_mem hxB, g, t]
        have hkn : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hkn]
      · simp [hxB]
    have hg_tendsto : Tendsto (fun k ↦ ∫ x in B, g k x ∂μ) atTop
        (𝓝 (∫ x in B, σ * (p * |uBar x| ^ (p - 2) * uBar x - η x) ∂μ)) := by
      have hdom_int : IntegrableOn (fun x ↦ p * (ε / 2) ^ (p - 1) + |η x|) B μ :=
        (integrableOn_const (measure_ne_top μ B)).add hη_int.abs.integrableOn
      have hcont_rpow : Continuous (fun y : ℝ ↦ |y| ^ p) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le
      have hg_meas : ∀ k : ℕ, AEStronglyMeasurable (g k) (μ.restrict B) := fun k ↦ by
        have h1 : AEStronglyMeasurable (fun x ↦ |uBar x + σ * t k| ^ p) (μ.restrict B) :=
          (hcont_rpow.comp_aestronglyMeasurable
            ((Lp.aestronglyMeasurable uBar).add aestronglyMeasurable_const)).restrict
        have h2 : AEStronglyMeasurable (fun x ↦ |uBar x| ^ p) (μ.restrict B) :=
          (hcont_rpow.comp_aestronglyMeasurable (Lp.aestronglyMeasurable uBar)).restrict
        exact (((h1.sub h2).const_mul _).sub
          ((Lp.aestronglyMeasurable η).const_mul σ).restrict)
      have hbound : ∀ᶠ k in atTop, ∀ᵐ x ∂μ.restrict B,
          ‖g k x‖ ≤ p * (ε / 2) ^ (p - 1) + |η x| := by
        filter_upwards [ht_lim.eventually (Iic_mem_nhds (half_pos hε))] with k hk
        filter_upwards [(ae_restrict_iff' hB_meas).2 hB_lb] with x hx
        have hst : |σ * t k| ≤ ε / 2 := by
          rw [abs_mul, hσ, one_mul, abs_of_pos (ht_pos k)]; exact hk
        have hstep := abs_rpow_sub_le_of_dist_lt hp0 hp1 hε hx hst
        have hnorm1 : |((k : ℝ) + 1) * (|uBar x + σ * t k| ^ p - |uBar x| ^ p)| ≤
            p * (ε / 2) ^ (p - 1) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
          have hsimp : ((k : ℝ) + 1) * (p * (ε / 2) ^ (p - 1) * |σ * t k|) =
              p * (ε / 2) ^ (p - 1) := by
            rw [abs_mul, hσ, one_mul, abs_of_pos (ht_pos k)]
            dsimp [t]; field_simp
          linarith
        have hnorm2 : |σ * η x| = |η x| := by rw [abs_mul, hσ, one_mul]
        rw [Real.norm_eq_abs]; dsimp [g]
        linarith [abs_sub (((k : ℝ) + 1) * (|uBar x + σ * t k| ^ p - |uBar x| ^ p)) (σ * η x)]
      have hlim_ae : ∀ᵐ x ∂μ.restrict B, Tendsto (fun k ↦ g k x) atTop
          (𝓝 (σ * (p * |uBar x| ^ (p - 2) * uBar x - η x))) := by
        filter_upwards [(ae_restrict_iff' hB_meas).2 hB_lb] with x hx
        have hne : uBar x ≠ 0 := abs_pos.1 (hε.trans hx)
        have hd := (hasDerivAt_abs_rpow (p := p) hne).tendsto_slope_zero
        have hst_lim : Tendsto (fun k ↦ σ * t k) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using ht_lim.const_mul σ)
            (Eventually.of_forall fun k ↦ mul_ne_zero (fun h0 ↦ by simp [h0] at hσ) (ht_pos k).ne')
        have hslope := (hd.comp hst_lim).const_mul σ
        have hcongr : ∀ k : ℕ, σ * ((σ * t k)⁻¹ • (|uBar x + σ * t k| ^ p - |uBar x| ^ p)) =
            ((k : ℝ) + 1) * (|uBar x + σ * t k| ^ p - |uBar x| ^ p) := fun k ↦ by
          have hσn : σ ≠ 0 := fun h0 ↦ by simp [h0] at hσ
          have hkn : ((k : ℝ) + 1) ≠ 0 := by positivity
          rw [smul_eq_mul, ← mul_assoc]
          congr 1
          dsimp [t]
          field_simp [hkn, hσn]
        rw [show σ * (p * |uBar x| ^ (p - 2) * uBar x - η x) =
            σ * (p * |uBar x| ^ (p - 2) * uBar x) - σ * η x by ring]
        exact (hslope.congr hcongr).sub tendsto_const_nhds
      exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hg_meas)
        hbound hdom_int hlim_ae
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hδ' : 0 < δ / mB := div_pos hδ hmB_pos
    have hadd_lim : Tendsto (fun k ↦ uBar + h k) atTop (𝓝 uBar) := by
      simpa using tendsto_const_nhds.add hh_lim
    have hev : ∀ᶠ k in atTop, -δ ≤ ∫ x in B, g k x ∂μ := by
      filter_upwards [hadd_lim.eventually (mem_lpFrechetSubdiff_iff.1 hη (δ / mB) hδ')] with k hk
      rw [add_sub_cancel_left, hh_norm k] at hk
      rw [← hdiff k]
      have hkn : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hcancel : ((k : ℝ) + 1) * (δ / mB * (t k * mB)) = δ := by
        dsimp [t]; field_simp [hmB_pos.ne']
      nlinarith
    have hge : -δ ≤ ∫ x in B, σ * (p * |uBar x| ^ (p - 2) * uBar x - η x) ∂μ :=
      ge_of_tendsto hg_tendsto hev
    linarith
  have h1 := hside 1 (by norm_num)
  have h2 := hside (-1) (by norm_num)
  simp only [one_mul, neg_mul, integral_neg] at h1 h2
  linarith

/-- If $\eta \in \widehat{\partial} q_{s,p}(\bar u)$ on a finite measure space ($1 \le s < \infty$,
$1 \le r \le \infty$, $0 < p < 1$), then $\eta = p |\bar u|^{p-2} \bar u$ a.e. on
$\{\bar u \neq 0\}$. -/
theorem ae_eq_mul_rpow_of_mem_lpFrechetSubdiff {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞)
    [Fact (1 ≤ r)] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {uBar : Lp ℝ s μ} {η : Lp ℝ r μ}
    (hη : η ∈ lpFrechetSubdiff μ r (sparsityFunctional μ p) uBar) :
    ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = p * |uBar x| ^ (p - 2) * uBar x := by
  let u := (Lp.aestronglyMeasurable uBar).mk uBar
  let g := (Lp.aestronglyMeasurable η).mk η
  have hu_ae : uBar =ᵐ[μ] u := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hg_ae : η =ᵐ[μ] g := (Lp.aestronglyMeasurable η).ae_eq_mk
  have hu_m : Measurable u := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  have hg_m : Measurable g := (Lp.aestronglyMeasurable η).stronglyMeasurable_mk.measurable
  have hu_abs_m : Measurable (fun x ↦ |u x|) := continuous_abs.measurable.comp hu_m
  let d : Ω → ℝ := fun x ↦ p * |u x| ^ (p - 2) * u x - g x
  have hd_m : Measurable d :=
    ((measurable_const.mul (hu_abs_m.pow_const (p - 2))).mul hu_m).sub hg_m
  have hlevel : ∀ n : ℕ, ∀ᵐ x ∂μ, ((n : ℝ) + 1)⁻¹ < |u x| → d x = 0 := by
    intro n
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := inv_pos.2 (by positivity)
    let A : Set Ω := {x | ε < |u x|}
    have hA_m : MeasurableSet A := measurableSet_lt measurable_const hu_abs_m
    have hside_zero : ∀ σ : ℝ, ∀ᵐ x ∂μ, x ∈ A → ¬ (0 < σ * d x) := fun σ ↦ by
      let B : Set Ω := A ∩ {x | 0 < σ * d x}
      have hB_m : MeasurableSet B :=
        hA_m.inter (measurableSet_lt measurable_const (measurable_const.mul hd_m))
      have hint0 := setIntegral_deriv_sub_eq_zero_of_mem_lpFrechetSubdiff hs_top hp0 hp1 hη hε
        hB_m (hu_ae.mono fun x hux hxB ↦ by rw [hux]; exact hxB.1)
      have hint_d : ∫ x in B, σ * d x ∂μ = 0 := by
        rw [integral_const_mul]
        refine mul_eq_zero_of_right σ ((setIntegral_congr_ae hB_m ?_).trans hint0)
        filter_upwards [hu_ae, hg_ae] with x hux hgx _
        simp [d, hux, hgx]
      have hd_int : IntegrableOn (fun x ↦ σ * d x) B μ := by
        have hg_int : Integrable g μ :=
          (memLp_one_iff_integrable.1 ((Lp.memLp η).mono_exponent (Fact.out : 1 ≤ r))).congr hg_ae
        have h1 : IntegrableOn (fun x ↦ p * |u x| ^ (p - 2) * u x) B μ := by
          refine Integrable.of_bound
            (((measurable_const.mul (hu_abs_m.pow_const (p - 2))).mul hu_m).aestronglyMeasurable)
            (p * ε ^ (p - 1)) ?_
          filter_upwards [ae_restrict_mem hB_m] with x hxB
          have hux_pos : 0 < |u x| := hε.trans hxB.1
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp0,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc,
            ← Real.rpow_add_one hux_pos.ne', show p - 2 + 1 = p - 1 by ring]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hε hxB.1.le (sub_nonpos.2 hp1.le)) hp0.le
        exact (h1.sub hg_int.integrableOn).const_mul σ
      have hzero_ae : ∀ᵐ x ∂μ.restrict B, σ * d x = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem hB_m).mono fun _ hx ↦ hx.2.le)
          hd_int).1 hint_d
      filter_upwards [(ae_restrict_iff' hB_m).1 hzero_ae] with x hx hA hpos
      exact hpos.ne' (hx ⟨hA, hpos⟩)
    filter_upwards [hside_zero 1, hside_zero (-1)] with x hpz hnz hA
    simp only [one_mul, neg_mul, neg_pos] at hpz hnz
    exact le_antisymm (not_lt.1 (hpz hA)) (not_lt.1 (hnz hA))
  filter_upwards [ae_all_iff.2 hlevel, hu_ae, hg_ae] with x hall hux hgx hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (hux ▸ hne))
  have hd0 : d x = 0 := hall n (by simpa [one_div] using hn)
  rw [hux, hgx]; dsimp [d] at hd0; linarith

/-- Upper bound on the Fréchet subdifferential of $q_{s,p}$ ($1 \le s < \infty$,
$1 \le r \le \infty$, $0 < p < 1$). -/
theorem lpFrechetSubdiff_sparsityFunctional_subset {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞)
    [Fact (1 ≤ r)] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (uBar : Lp ℝ s μ) :
    lpFrechetSubdiff μ r (sparsityFunctional μ p) uBar ⊆
      {η : Lp ℝ r μ | ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = p * |uBar x| ^ (p - 2) * uBar x} :=
  fun _ hη ↦ ae_eq_mul_rpow_of_mem_lpFrechetSubdiff hs_top hp0 hp1 hη

end SubderivativeUpperBound

section HolderAndConvergenceHelpers

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Absolute continuity of the $L^r$ norm for $0 < r < \infty$: if $f \in L^r(\mu)$ and
$\mu(A_k) \to 0$, then $\|f\|_{L^r(\mu\llcorner A_k)} \to 0$. -/
theorem eLpNorm_restrict_toReal_tendsto_zero {μ : Measure Ω} {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hr_top : r ≠ ∞) {f : Ω → ℝ} (hf : MemLp f r μ)
    {A : ℕ → Set Ω} (hA : Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (eLpNorm f r (μ.restrict (A k))).toReal) atTop (𝓝 0) := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hf_int : Integrable (fun x ↦ |f x| ^ r.toReal) μ := by
    simpa only [Real.norm_eq_abs] using hf.integrable_norm_rpow hr0 hr_top
  have h1 : Tendsto (fun k ↦ ∫ x in A k, |f x| ^ r.toReal ∂μ) atTop (𝓝 0) :=
    hf_int.tendsto_setIntegral_nhds_zero hA
  have h2 : Tendsto (fun k ↦ (∫ x in A k, |f x| ^ r.toReal ∂μ) ^ (1 / r.toReal)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / r.toReal)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousAt
    have hc := hcont.tendsto.comp h1
    rw [Function.comp_def, Real.zero_rpow (one_div_ne_zero hr_pos.ne')] at hc
    exact hc
  refine h2.congr fun k ↦ ?_
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hr0 hr_top
    (hf.aestronglyMeasurable.restrict)]
  simp only [Real.norm_eq_abs, one_div]

/-- Real-valued Hölder bound $\int |f g|\,d\mu \le \|f\|_{L^s(\mu)} \|g\|_{L^r(\mu)}$ for Hölder
conjugate exponents $r$ and $s$. -/
theorem holder_integral_mul_le_eLpNorm {μ : Measure Ω} {r s : ℝ≥0∞} [r.HolderConjugate s]
    {f g : Ω → ℝ} (hf : MemLp f s μ) (hg : MemLp g r μ) :
    ∫ x, |f x * g x| ∂μ ≤ (eLpNorm f s μ).toReal * (eLpNorm g r μ).toReal := by
  have hfg_prod : eLpNorm (fun x ↦ f x * g x) 1 μ ≤ eLpNorm f s μ * eLpNorm g r μ := by
    have hle := eLpNorm_le_eLpNorm_mul_eLpNorm (μ := μ) (p := s) (q := r) (r := 1)
      (fun a b : ℝ ↦ a * b) 1 continuous_mul hf.aestronglyMeasurable hg.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simp [nnNorm_mul])
    simpa using hle
  have hfin : eLpNorm f s μ * eLpNorm g r μ ≠ ∞ :=
    ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne
  have htr := ENNReal.toReal_mono hfin hfg_prod
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * g x) μ :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [ENNReal.toReal_mul, toReal_eLpNorm, lpNorm_one_eq_integral_norm hmeas] at htr
  simpa only [Real.norm_eq_abs] using htr

/-- If $|\bar u|^{p-1} \chi_{\{\bar u \neq 0\}} \in L^r(\mu)$, then the derivative function
$p |\bar u|^{p-2} \bar u \chi_{\{\bar u \neq 0\}}$ also belongs to $L^r(\mu)$. -/
theorem memLp_derivFun {μ : Measure Ω} {s r : ℝ≥0∞} {p : ℝ} {uBar : Lp ℝ s μ}
    (hmem : MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) r μ) :
    MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else p * |uBar x| ^ (p - 2) * uBar x) r μ := by
  let u := (Lp.aestronglyMeasurable uBar).mk uBar
  have hu_ae : uBar =ᵐ[μ] u := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hu_m : Measurable u := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  have hu_abs_m : Measurable (fun x ↦ |u x|) := continuous_abs.measurable.comp hu_m
  have hmeas : AEStronglyMeasurable
      (fun x ↦ if uBar x = 0 then (0 : ℝ) else p * |uBar x| ^ (p - 2) * uBar x) μ := by
    have hm : Measurable (fun x ↦ if u x = 0 then (0 : ℝ) else p * |u x| ^ (p - 2) * u x) :=
      Measurable.ite (hu_m (measurableSet_singleton 0)) measurable_const
        ((measurable_const.mul (hu_abs_m.pow_const (p - 2))).mul hu_m)
    exact hm.aestronglyMeasurable.congr (hu_ae.symm.mono fun x hx ↦ by simp [hx])
  refine (hmem.const_mul |p|).mono' hmeas ?_
  filter_upwards with x
  by_cases hx : uBar x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have habs : 0 < |uBar x| := abs_pos.2 hx
    rw [mul_assoc, ← Real.rpow_add_one habs.ne', show p - 2 + 1 = p - 1 by ring]

/-- If $\eta \in L^r(\mu)$ equals $p |\bar u|^{p-2} \bar u$ a.e. on $\{\bar u \neq 0\}$ ($p > 0$),
then $|\bar u|^{p-1} \chi_{\{\bar u \neq 0\}} \in L^r(\mu)$. -/
theorem memLp_rpow_sub_one_of_ae_eq {μ : Measure Ω} {s r : ℝ≥0∞} {p : ℝ} (hp0 : 0 < p)
    {uBar : Lp ℝ s μ} {η : Lp ℝ r μ}
    (hae : ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = p * |uBar x| ^ (p - 2) * uBar x) :
    MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) r μ := by
  let u := (Lp.aestronglyMeasurable uBar).mk uBar
  have hu_ae : uBar =ᵐ[μ] u := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hu_m : Measurable u := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  have hu_abs_m : Measurable (fun x ↦ |u x|) := continuous_abs.measurable.comp hu_m
  have hmeas : AEStronglyMeasurable
      (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) μ := by
    have hm : Measurable (fun x ↦ if u x = 0 then (0 : ℝ) else |u x| ^ (p - 1)) :=
      Measurable.ite (hu_m (measurableSet_singleton 0)) measurable_const
        (hu_abs_m.pow_const (p - 1))
    exact hm.aestronglyMeasurable.congr (hu_ae.symm.mono fun x hx ↦ by simp [hx])
  refine ((Lp.memLp η).norm.const_mul p⁻¹).mono' hmeas ?_
  filter_upwards [hae] with x hx
  by_cases hu0 : uBar x = 0
  · simp only [hu0, ↓reduceIte, norm_zero]
    exact mul_nonneg (inv_nonneg.2 hp0.le) (norm_nonneg _)
  · simp only [hu0, ↓reduceIte, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have habs : 0 < |uBar x| := abs_pos.2 hu0
    have hηx : |η x| = p * |uBar x| ^ (p - 1) := by
      rw [hx hu0, abs_mul, abs_mul, abs_of_pos hp0,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc,
        ← Real.rpow_add_one habs.ne', show p - 2 + 1 = p - 1 by ring]
    rw [hηx]
    have : p⁻¹ * (p * |uBar x| ^ (p - 1)) = |uBar x| ^ (p - 1) := by field_simp [hp0.ne']
    exact this.ge

/-- Chebyshev measure decay for a null sequence in $L^s(\mu)$ ($1 \le s < \infty$): if
$h_k \to 0$ in $L^s(\mu)$ and $c > 0$, then $\mu(\{|h_k| \ge c\}) \to 0$. -/
theorem measure_tendsto_zero_of_lp_tendsto_zero {μ : Measure Ω} {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs_top : s ≠ ∞) {h : ℕ → Lp ℝ s μ} (hh : Tendsto h atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k ↦ μ {x | c ≤ |h k x|}) atTop (𝓝 0) := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ s)).ne'
  have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
  have hnorm : Tendsto (fun k ↦ eLpNorm (h k) s μ) atTop (𝓝 0) := by
    have hn : Tendsto (fun k ↦ ‖h k‖) atTop (𝓝 0) := by
      simpa [norm_zero] using hh.norm
    have hof : Tendsto (fun k ↦ ENNReal.ofReal ‖h k‖) atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hn
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hc
    refine hof.congr fun k ↦ ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (h k))]
  have hpow : Tendsto (fun k ↦ (eLpNorm (h k) s μ) ^ s.toReal / (ENNReal.ofReal c) ^ s.toReal)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (eLpNorm (h k) s μ) ^ s.toReal) atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_rpow_const (y := s.toReal)).tendsto 0 |>.comp hnorm
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hs_pos] using hc
    have hc_pos : 0 < (ENNReal.ofReal c) ^ s.toReal :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc) ENNReal.ofReal_ne_top
    simpa [ENNReal.zero_div] using ENNReal.Tendsto.div_const h1 (Or.inr hc_pos.ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ bot_le) (fun k ↦ ?_)
  have hcheb := mul_meas_ge_le_pow_eLpNorm (μ := μ) hs0 hs_top (f := h k)
    ((ENNReal.ofReal c) ^ s.toReal)
  have hsub : {x | c ≤ |h k x|} ⊆ {x | (ENNReal.ofReal c) ^ s.toReal ≤ ‖h k x‖ₑ ^ s.toReal} :=
    fun x hx ↦ ENNReal.rpow_le_rpow
      (by simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hx) hs_pos.le
  have hc0 : (ENNReal.ofReal c) ^ s.toReal ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc) ENNReal.ofReal_ne_top).ne'
  have hc_top : (ENNReal.ofReal c) ^ s.toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hs_pos.le ENNReal.ofReal_ne_top
  exact (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc_top)).2
    (by rw [mul_comm]; exact (mul_le_mul_right (measure_mono hsub) _).trans hcheb)

private lemma measure_tendsto_zero_of_ratio_ge {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : ℝ≥0∞} [Fact (1 ≤ s)] (hs_top : s ≠ ∞) {uBar : Lp ℝ s μ}
    {h : ℕ → Lp ℝ s μ} (hh : Tendsto h atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k ↦ μ {x | uBar x ≠ 0 ∧ c * |uBar x| ≤ |h k x|}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  let u := (Lp.aestronglyMeasurable uBar).mk uBar
  have hu_ae : uBar =ᵐ[μ] u := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hu_m : Measurable u := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  have hu_abs_m : Measurable (fun x ↦ |u x|) := continuous_abs.measurable.comp hu_m
  let S : ℕ → Set Ω := fun n ↦ {x | 0 < |u x| ∧ |u x| < ((n : ℝ) + 1)⁻¹}
  have hS_anti : Antitone S := fun a b hab x hx ↦
    ⟨hx.1, hx.2.trans_le (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1))⟩
  have hS_inter : (⋂ n, S n) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
    have hpos : 0 < |u x| := (mem_iInter.1 hx 0).1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact not_lt.2 (by simpa [one_div] using hn.le) (mem_iInter.1 hx n).2
  have hS_lim : Tendsto (fun n ↦ μ (S n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (fun n ↦ ((measurableSet_lt measurable_const hu_abs_m).inter
        (measurableSet_lt hu_abs_m measurable_const)).nullMeasurableSet)
      hS_anti ⟨0, measure_ne_top μ _⟩
    change Tendsto (fun n ↦ μ (S n)) atTop (𝓝 (μ (⋂ n, S n))) at h
    simpa [hS_inter] using h
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨n, hn⟩ := ENNReal.tendsto_atTop_zero.1 hS_lim (ε / 2) hε2
  let δ : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ : 0 < δ := inv_pos.2 (by positivity)
  have hcheb := measure_tendsto_zero_of_lp_tendsto_zero hs_top hh (mul_pos hc hδ)
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hcheb (ε / 2) hε2
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsub : {x | uBar x ≠ 0 ∧ c * |uBar x| ≤ |h k x|} ≤ᵐ[μ]
      S n ∪ {x | c * δ ≤ |h k x|} := by
    filter_upwards [hu_ae] with x hux hx
    by_cases hlt : |u x| < δ
    · exact Or.inl ⟨abs_pos.2 (hux ▸ hx.1), hlt⟩
    · refine Or.inr ?_
      have hge : δ ≤ |uBar x| := hux.symm ▸ not_lt.1 hlt
      exact (mul_le_mul_of_nonneg_left hge hc.le).trans hx.2
  have hle : μ {x | uBar x ≠ 0 ∧ c * |uBar x| ≤ |h k x|} ≤
      μ (S n) + μ {x | c * δ ≤ |h k x|} :=
    (measure_mono_ae hsub).trans (measure_union_le _ _)
  exact hle.trans ((add_le_add (hn n le_rfl) (hN k hk)).trans_eq (ENNReal.add_halves ε))

end HolderAndConvergenceHelpers

section Sufficiency

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The $p$-exponent analogue of the $s$-slowly-decreasing property: if $1 < s < \infty$, $r$ is
Hölder conjugate to $s$, $0 < p < 1$, and $|\bar u|^{p-1} \chi_{\{\bar u \neq 0\}} \in L^r(\mu)$,
then for any sequence of measurable subsets $A_k \subseteq \{\bar u \neq 0\}$ of positive measure
with $\mu(A_k) \to 0$, we have $\|\bar u\|_{p, A_k}^p / \|\bar u\|_{s, A_k} \to 0$. -/
theorem tendsto_setLpNorm_rpow_div_of_memLp_rpow_sub_one {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [r.HolderConjugate s]
    {p : ℝ} (hp0 : 0 < p) {uBar : Lp ℝ s μ}
    (hmem : MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) r μ)
    {A : ℕ → Set Ω} (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_sub : ∀ k, A k ⊆ {x | uBar x ≠ 0}) (hA_pos : ∀ k, 0 < μ.real (A k))
    (hA_lim : Tendsto (fun k ↦ μ.real (A k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (setLpNorm μ p (A k) uBar) ^ p / setLpNorm μ s.toReal (A k) uBar)
      atTop (𝓝 0) := by
  have hr0 : r ≠ 0 := (ENNReal.HolderConjugate.pos r s).ne'
  have hr_top : r ≠ ∞ := (ENNReal.HolderConjugate.lt_top_iff_one_lt r s).2 hs |>.ne
  have hA_enn : Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) := by
    have hof : Tendsto (fun k ↦ ENNReal.ofReal (μ.real (A k))) atTop (𝓝 0) := by
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hA_lim
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hc
    exact hof.congr fun k ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hr_lim := eLpNorm_restrict_toReal_tendsto_zero hr0 hr_top hmem hA_enn
  refine squeeze_zero (fun k ↦ div_nonneg (Real.rpow_nonneg (setLpNorm_nonneg _ _ _ _) _)
      (setLpNorm_nonneg _ _ _ _)) (fun k ↦ ?_) hr_lim
  have hμ_pos : 0 < μ (A k) := by
    by_contra h0
    have h0' : μ (A k) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    have : μ.real (A k) = 0 := by simp [measureReal_def, h0']
    linarith [hA_pos k]
  have hden_pos : 0 < setLpNorm μ s.toReal (A k) uBar :=
    setLpNorm_pos_of_ae_ne_zero hs_top (hA_meas k) hμ_pos
      (Eventually.of_forall fun x hx ↦ hA_sub k hx)
  rw [div_le_iff₀ hden_pos, setLpNorm_def,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp0.ne', Real.rpow_one, setLpNorm_toReal_eq_eLpNorm_restrict hs_top]
  have hhold := holder_integral_mul_le_eLpNorm (μ := μ.restrict (A k)) (r := r) (s := s)
    ((Lp.memLp uBar).restrict (A k)) (hmem.restrict (A k))
  have heq : ∫ x in A k, |uBar x| ^ p ∂μ =
      ∫ x in A k, |uBar x * (if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1))| ∂μ := by
    refine setIntegral_congr_ae (hA_meas k) (Eventually.of_forall fun x hx ↦ ?_)
    have hne : uBar x ≠ 0 := hA_sub k hx
    have habs : 0 < |uBar x| := abs_pos.2 hne
    simp only [hne, ↓reduceIte, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [mul_comm, ← Real.rpow_add_one habs.ne', sub_add_cancel]
  rw [heq, mul_comm]
  exact hhold

/-- For every $1 \le s < \infty$, $1 \le r \le \infty$, and $0 < p < 1$, we have
$0 \in \widehat{\partial} q_{s,p}(0)$. -/
theorem zero_mem_lpFrechetSubdiff_sparsityFunctional_zero {μ : Measure Ω} {s r : ℝ≥0∞}
    [Fact (1 ≤ s)] {p : ℝ} (hp0 : 0 < p) :
    (0 : Lp ℝ r μ) ∈ lpFrechetSubdiff μ r (sparsityFunctional (s := s) μ p) 0 := by
  rw [mem_lpFrechetSubdiff_iff]
  intro ε hε
  refine Eventually.of_forall fun u ↦ ?_
  have hint0 : ∫ x, (0 : Lp ℝ r μ) x * (u - 0) x ∂μ = 0 := integral_eq_zero_of_ae
    ((Lp.coeFn_zero ℝ r μ).mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, zero_mul])
  rw [sparsityFunctional_apply_zero μ hp0.le, hint0, add_zero, sub_zero]
  have h1 : 0 ≤ ε * ‖u‖ := mul_nonneg hε.le (norm_nonneg u)
  have h2 : 0 ≤ sparsityFunctional μ p u := sparsityFunctional_nonneg μ p u
  linarith

/-- Support-part difference-quotient lower limit: if $1 < s < \infty$, $r$ is Hölder conjugate to
$s$, $0 < p < 1$, and $|\bar u|^{p-1} \chi_{\{\bar u \neq 0\}} \in L^r(\mu)$, then along any
nonzero null sequence $h_k \to 0$ in $L^s(\mu)$, the normalized remainder over $\{\bar u \neq 0\}$
has nonnegative lower limit. -/
theorem liminf_support_part_nonneg {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [r.HolderConjugate s]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {uBar : Lp ℝ s μ}
    (hmem : MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) r μ)
    {h : ℕ → Lp ℝ s μ} (hh_ne : ∀ k, h k ≠ 0) (hh_lim : Tendsto h atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      -ε ≤ (∫ x in {x | uBar x ≠ 0}, (|uBar x + h k x| ^ p - |uBar x| ^ p -
        p * |uBar x| ^ (p - 2) * uBar x * h k x) ∂μ) / ‖h k‖ := by
  have hr0 : r ≠ 0 := (ENNReal.HolderConjugate.pos r s).ne'
  have hr_top : r ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt r s).2 hs).ne
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hps : p ≤ s.toReal :=
    hp1.le.trans (by simpa using ENNReal.toReal_mono hs_top (Fact.out : 1 ≤ s))
  let w : Ω → ℝ := fun x ↦ if uBar x = 0 then 0 else |uBar x| ^ (p - 1)
  have hw_mem : MemLp w r μ := hmem
  let c : ℕ → Ω → ℝ := fun k x ↦ if uBar x = 0 then 0 else h k x / uBar x
  let A : ℕ → Set Ω := fun k ↦ {x | uBar x ≠ 0 ∧ (1 / 2 : ℝ) ≤ |c k x|}
  let B : ℕ → Set Ω := fun k ↦ {x | uBar x ≠ 0 ∧ |c k x| < 1 / 2}
  have hA_meas_lim : Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) := by
    refine (measure_tendsto_zero_of_ratio_ge (uBar := uBar) hs_top hh_lim
      (by norm_num : (0 : ℝ) < 1 / 2)).congr fun k ↦ ?_
    congr 1; ext x; simp only [A, c, mem_ofPred_eq]
    constructor
    · rintro ⟨hne, hle⟩; refine ⟨hne, ?_⟩
      simpa only [hne, ↓reduceIte, abs_div] using (le_div_iff₀ (abs_pos.2 hne)).2 hle
    · rintro ⟨hne, hle⟩; refine ⟨hne, ?_⟩
      simp only [hne, ↓reduceIte, abs_div] at hle
      exact (le_div_iff₀ (abs_pos.2 hne)).1 hle
  have hA_norm_lim := eLpNorm_restrict_toReal_tendsto_zero hr0 hr_top hw_mem hA_meas_lim
  let g : ℕ → Ω → ℝ := fun k x ↦ if x ∈ B k then |c k x| * w x else 0
  have hg_mem : ∀ k, MemLp (g k) r μ := fun k ↦ by
    have hgm : AEStronglyMeasurable (g k) μ := by
      let u0 := (Lp.aestronglyMeasurable uBar).mk uBar
      let h0 := (Lp.aestronglyMeasurable (h k)).mk (h k)
      have hu0 : uBar =ᵐ[μ] u0 := (Lp.aestronglyMeasurable uBar).ae_eq_mk
      have hh0 : h k =ᵐ[μ] h0 := (Lp.aestronglyMeasurable (h k)).ae_eq_mk
      have hu_m := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
      have hh_m := (Lp.aestronglyMeasurable (h k)).stronglyMeasurable_mk.measurable
      have hc0_m : Measurable (fun x ↦ if u0 x = 0 then (0 : ℝ) else h0 x / u0 x) :=
        Measurable.ite (hu_m (measurableSet_singleton 0)) measurable_const (hh_m.div hu_m)
      have hw0_m : Measurable (fun x ↦ if u0 x = 0 then (0 : ℝ) else |u0 x| ^ (p - 1)) :=
        Measurable.ite (hu_m (measurableSet_singleton 0)) measurable_const
          ((continuous_abs.measurable.comp hu_m).pow_const (p - 1))
      have hB0_m : MeasurableSet
          {x | u0 x ≠ 0 ∧ |(if u0 x = 0 then (0 : ℝ) else h0 x / u0 x)| < 1 / 2} :=
        (hu_m (measurableSet_singleton 0)).compl.inter
          (measurableSet_lt (continuous_abs.measurable.comp hc0_m) measurable_const)
      have hm : Measurable (fun x ↦
          if u0 x ≠ 0 ∧ |(if u0 x = 0 then (0 : ℝ) else h0 x / u0 x)| < 1 / 2
          then |(if u0 x = 0 then (0 : ℝ) else h0 x / u0 x)| *
            (if u0 x = 0 then (0 : ℝ) else |u0 x| ^ (p - 1))
          else 0) :=
        Measurable.ite hB0_m ((continuous_abs.measurable.comp hc0_m).mul hw0_m) measurable_const
      exact hm.aestronglyMeasurable.congr (by
        filter_upwards [hu0, hh0] with x hux hhx; simp [g, B, c, w, hux, hhx])
    refine hw_mem.norm.mono' hgm (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ B k
    · simp only [g, hx, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_abs]
      nlinarith [hx.2, abs_nonneg (w x)]
    · simp only [g, hx, ↓reduceIte, norm_zero]; exact norm_nonneg (w x)
  have hg_norm_lim : Tendsto (fun k ↦ (eLpNorm (g k) r μ).toReal) atTop (𝓝 0) := by
    have hint_w : Integrable (fun x ↦ |w x| ^ r.toReal) μ := by
      simpa only [Real.norm_eq_abs] using hw_mem.integrable_norm_rpow hr0 hr_top
    have hpow_lim : Tendsto (fun k ↦ ∫ x, |g k x| ^ r.toReal ∂μ) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      let M : ℝ := ∫ y, |w y| ^ r.toReal ∂μ + 1
      have hM_pos : 0 < M := by
        have h0 : 0 ≤ ∫ y, |w y| ^ r.toReal ∂μ :=
          integral_nonneg (μ := μ) (fun y ↦ Real.rpow_nonneg (abs_nonneg (w y)) r.toReal)
        linarith
      let δ : ℝ := (η / (2 * M)) ^ (1 / r.toReal)
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hη (by positivity)) _
      have hsub_lim := hint_w.tendsto_setIntegral_nhds_zero
        (measure_tendsto_zero_of_ratio_ge (uBar := uBar) hs_top hh_lim hδ_pos)
      have hδ_pow : δ ^ r.toReal = η / (2 * M) := by
        dsimp [δ]
        rw [← Real.rpow_mul (div_nonneg hη.le (by positivity)), one_div_mul_cancel hr_pos.ne',
          Real.rpow_one]
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hsub_lim.eventually (gt_mem_nhds (half_pos hη)))
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)]
      let u0 := (Lp.aestronglyMeasurable uBar).mk uBar
      let h0 := (Lp.aestronglyMeasurable (h k)).mk (h k)
      have hu0 : uBar =ᵐ[μ] u0 := (Lp.aestronglyMeasurable uBar).ae_eq_mk
      have hh0 : h k =ᵐ[μ] h0 := (Lp.aestronglyMeasurable (h k)).ae_eq_mk
      have hu_m := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
      have hh_m := (Lp.aestronglyMeasurable (h k)).stronglyMeasurable_mk.measurable
      let E0 : Set Ω := {x | u0 x ≠ 0 ∧ δ * |u0 x| ≤ |h0 x|}
      have hE0_m : MeasurableSet E0 := (hu_m (measurableSet_singleton 0)).compl.inter
        (measurableSet_le (measurable_const.mul (continuous_abs.measurable.comp hu_m))
          (continuous_abs.measurable.comp hh_m))
      have hEE0 : ({x | uBar x ≠ 0 ∧ δ * |uBar x| ≤ |h k x|} : Set Ω) =ᵐ[μ] E0 :=
        (hu0.and hh0).mono fun x ⟨hux, hhx⟩ ↦ by simp [E0, hux, hhx]
      have hbound : ∫ x, |g k x| ^ r.toReal ∂μ ≤
          (∫ x in E0, |w x| ^ r.toReal ∂μ) + δ ^ r.toReal * (∫ x, |w x| ^ r.toReal ∂μ) := by
        have hg_int : Integrable (fun x ↦ |g k x| ^ r.toReal) μ := by
          simpa only [Real.norm_eq_abs] using (hg_mem k).integrable_norm_rpow hr0 hr_top
        rw [← integral_indicator hE0_m, ← integral_const_mul,
          ← integral_add (hint_w.indicator hE0_m) (hint_w.const_mul _)]
        refine integral_mono_ae hg_int ((hint_w.indicator hE0_m).add (hint_w.const_mul _)) ?_
        filter_upwards [hu0, hh0] with x hux hhx
        by_cases hxB : x ∈ B k
        · have hw0 : 0 ≤ |w x| ^ r.toReal := Real.rpow_nonneg (abs_nonneg _) _
          have hg_eq : |g k x| ^ r.toReal = |c k x| ^ r.toReal * |w x| ^ r.toReal := by
            simp only [g, hxB, ↓reduceIte, abs_mul, abs_abs]
            exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
          rw [hg_eq]
          by_cases hxE : x ∈ E0
          · rw [Set.indicator_of_mem hxE]
            have hc1 : |c k x| ^ r.toReal ≤ 1 := Real.rpow_le_one (abs_nonneg _)
              (by linarith [hxB.2]) hr_pos.le
            nlinarith [mul_nonneg (Real.rpow_nonneg hδ_pos.le r.toReal) hw0]
          · rw [Set.indicator_of_notMem hxE, zero_add]
            have hlt : |c k x| < δ := by
              have hne : uBar x ≠ 0 := hxB.1
              have hnot : ¬ (δ * |u0 x| ≤ |h0 x|) := fun hle ↦ hxE ⟨hux ▸ hne, hle⟩
              simp only [c, hne, ↓reduceIte, abs_div]
              exact (div_lt_iff₀ (abs_pos.2 hne)).2 (by rw [hux, hhx]; exact lt_of_not_ge hnot)
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _) hlt.le hr_pos.le) hw0
        · simp only [g, hxB, ↓reduceIte, abs_zero, Real.zero_rpow hr_pos.ne']
          refine add_nonneg ?_ (mul_nonneg (Real.rpow_nonneg hδ_pos.le _)
            (Real.rpow_nonneg (abs_nonneg _) _))
          by_cases hxE : x ∈ E0
          · rw [Set.indicator_of_mem hxE]; exact Real.rpow_nonneg (abs_nonneg _) _
          · rw [Set.indicator_of_notMem hxE]
      have hE_eq : ∫ x in E0, |w x| ^ r.toReal ∂μ =
          ∫ x in {x | uBar x ≠ 0 ∧ δ * |uBar x| ≤ |h k x|}, |w x| ^ r.toReal ∂μ :=
        setIntegral_congr_set hEE0.symm
      have hN' : ∫ x in {x | uBar x ≠ 0 ∧ δ * |uBar x| ≤ |h k x|}, |w x| ^ r.toReal ∂μ < η / 2 :=
        hN k hk
      have h2nd : δ ^ r.toReal * (∫ x, |w x| ^ r.toReal ∂μ) < η / 2 := by
        rw [hδ_pow]
        have hlt : ∫ x, |w x| ^ r.toReal ∂μ < M := by dsimp [M]; linarith
        have h1 : η / (2 * M) * ∫ x, |w x| ^ r.toReal ∂μ < η / (2 * M) * M :=
          mul_lt_mul_of_pos_left hlt (div_pos hη (by positivity))
        have h2 : η / (2 * M) * M = η / 2 := by field_simp [hM_pos.ne']
        linarith
      linarith
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / r.toReal)) 0 :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousAt
    have h2 := hcont.tendsto.comp hpow_lim
    rw [Function.comp_def, Real.zero_rpow (one_div_ne_zero hr_pos.ne')] at h2
    refine h2.congr fun k ↦ ?_
    rw [toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hr0 hr_top (hg_mem k).aestronglyMeasurable]
    simp only [Real.norm_eq_abs, one_div]
  intro ε hε
  have hsum_lim : Tendsto
      (fun k ↦ 2 * (eLpNorm w r (μ.restrict (A k))).toReal + (eLpNorm (g k) r μ).toReal)
      atTop (𝓝 0) := by
    simpa using (hA_norm_lim.const_mul 2).add hg_norm_lim
  filter_upwards [hsum_lim.eventually (gt_mem_nhds hε)] with k hk
  have hden_pos : 0 < ‖h k‖ := norm_pos_iff.2 (hh_ne k)
  rw [le_div_iff₀ hden_pos]
  let u0 := (Lp.aestronglyMeasurable uBar).mk uBar
  let h0 := (Lp.aestronglyMeasurable (h k)).mk (h k)
  have hu0 : uBar =ᵐ[μ] u0 := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hh0 : h k =ᵐ[μ] h0 := (Lp.aestronglyMeasurable (h k)).ae_eq_mk
  have hu_m := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  have hh_m := (Lp.aestronglyMeasurable (h k)).stronglyMeasurable_mk.measurable
  let S0 : Set Ω := {x | u0 x ≠ 0}
  have hS0_m : MeasurableSet S0 := (hu_m (measurableSet_singleton 0)).compl
  have hS_eq : ({x | uBar x ≠ 0} : Set Ω) =ᵐ[μ] S0 := hu0.mono fun x hx ↦ by simp [S0, hx]
  let A0 : Set Ω := {x | u0 x ≠ 0 ∧ (1 / 2 : ℝ) * |u0 x| ≤ |h0 x|}
  have hA0_m : MeasurableSet A0 := hS0_m.inter
    (measurableSet_le (measurable_const.mul (continuous_abs.measurable.comp hu_m))
      (continuous_abs.measurable.comp hh_m))
  have hAA0 : A k =ᵐ[μ] A0 := (hu0.and hh0).mono fun x ⟨hux, hhx⟩ ↦ by
    simp only [A, A0, c, mem_ofPred_eq, hux, hhx]
    constructor
    · rintro ⟨hne, hle⟩; refine ⟨hne, ?_⟩
      simp only [hne, ↓reduceIte, abs_div] at hle
      exact (le_div_iff₀ (abs_pos.2 hne)).1 hle
    · rintro ⟨hne, hle⟩; refine ⟨hne, ?_⟩
      simpa only [hne, ↓reduceIte, abs_div] using (le_div_iff₀ (abs_pos.2 hne)).2 hle
  have hI_int : IntegrableOn (fun x ↦ |uBar x + h k x| ^ p - |uBar x| ^ p -
      p * |uBar x| ^ (p - 2) * uBar x * h k x) S0 μ := by
    have h1 : Integrable (fun x ↦ |uBar x + h k x| ^ p) μ :=
      (integrable_abs_rpow_lp hs_top hp0 hps (uBar + h k)).congr
        ((Lp.coeFn_add uBar (h k)).mono fun x hx ↦ by
          change |((uBar + h k) : Lp ℝ s μ) x| ^ p = _; rw [hx, Pi.add_apply])
    have h2 := integrable_abs_rpow_lp hs_top hp0 hps uBar
    have h3 : Integrable (fun x ↦ (if uBar x = 0 then (0 : ℝ) else
        p * |uBar x| ^ (p - 2) * uBar x) * h k x) μ :=
      (memLp_derivFun hmem).integrable_mul (Lp.memLp (h k))
    have h3_on : IntegrableOn (fun x ↦ p * |uBar x| ^ (p - 2) * uBar x * h k x) S0 μ := by
      refine h3.integrableOn.congr_fun_ae ?_
      filter_upwards [ae_restrict_of_ae hu0, ae_restrict_mem hS0_m] with x hux hxS
      have hne : uBar x ≠ 0 := hux.symm ▸ hxS
      simp [hne]
    exact (h1.sub h2).integrableOn.sub h3_on
  have hlower_int : IntegrableOn
      (fun x ↦ -(2 * (A0.indicator (fun y ↦ |h k y * w y|) x) + |h k x * g k x|)) S0 μ :=
    (((((Lp.memLp (h k)).integrable_mul hw_mem).norm.indicator hA0_m).const_mul 2).add
      ((Lp.memLp (h k)).integrable_mul (hg_mem k)).norm).neg.integrableOn
  have hpt : ∀ᵐ x ∂μ.restrict S0,
      -(2 * (A0.indicator (fun y ↦ |h k y * w y|) x) + |h k x * g k x|) ≤
        |uBar x + h k x| ^ p - |uBar x| ^ p - p * |uBar x| ^ (p - 2) * uBar x * h k x := by
    filter_upwards [ae_restrict_of_ae hu0, ae_restrict_of_ae hh0,
      ae_restrict_mem hS0_m] with x hux hhx hxS
    have hne : uBar x ≠ 0 := hux.symm ▸ hxS
    have habs : 0 < |uBar x| := abs_pos.2 hne
    have hfac : |uBar x + h k x| ^ p - |uBar x| ^ p - p * |uBar x| ^ (p - 2) * uBar x * h k x =
        (|1 + c k x| ^ p - 1 - p * c k x) * |uBar x| ^ p := by
      have hc_mul : h k x = c k x * uBar x := by simp only [c, hne, ↓reduceIte]; field_simp [hne]
      have hterm1 : |uBar x + h k x| ^ p = |1 + c k x| ^ p * |uBar x| ^ p := by
        rw [hc_mul, show uBar x + c k x * uBar x = (1 + c k x) * uBar x by ring,
          abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      have hterm3 : p * |uBar x| ^ (p - 2) * uBar x * h k x = p * c k x * |uBar x| ^ p := by
        rw [hc_mul]
        have hu2 : uBar x * uBar x = |uBar x| ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]
        calc p * |uBar x| ^ (p - 2) * uBar x * (c k x * uBar x)
            = p * c k x * (|uBar x| ^ (p - 2) * (uBar x * uBar x)) := by ring
          _ = p * c k x * (|uBar x| ^ (p - 2) * |uBar x| ^ (2 : ℝ)) := by rw [hu2]
          _ = p * c k x * |uBar x| ^ p := by
              rw [← Real.rpow_add habs, show p - 2 + 2 = p by ring]
      rw [hterm1, hterm3]; ring
    rw [hfac]
    have hup_nonneg : 0 ≤ |uBar x| ^ p := Real.rpow_nonneg (abs_nonneg _) p
    have hprod_eq : |c k x| * |uBar x| ^ p = |h k x * w x| := by
      simp only [c, w, hne, ↓reduceIte, abs_div, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hpow : |uBar x| ^ p = |uBar x| * |uBar x| ^ (p - 1) := by
        rw [mul_comm, ← Real.rpow_add_one habs.ne', sub_add_cancel]
      rw [hpow]; field_simp [habs.ne']
    by_cases hxA0 : x ∈ A0
    · rw [Set.indicator_of_mem hxA0]
      have hineq := abs_one_add_rpow_sub_ge_neg_two_mul_abs (y := c k x) hp0 hp1
      have hmul := mul_le_mul_of_nonneg_right hineq hup_nonneg
      have hmul' : -2 * |h k x * w x| ≤ (|1 + c k x| ^ p - 1 - p * c k x) * |uBar x| ^ p := by
        linarith [show -2 * |c k x| * |uBar x| ^ p = -2 * |h k x * w x| by rw [← hprod_eq]; ring]
      linarith [abs_nonneg (h k x * g k x)]
    · rw [Set.indicator_of_notMem hxA0, mul_zero, zero_add]
      have hlt : |c k x| < 1 / 2 := by
        have hnot : ¬ ((1 / 2 : ℝ) * |u0 x| ≤ |h0 x|) := fun hle ↦ hxA0 ⟨hxS, hle⟩
        simp only [c, hne, ↓reduceIte, abs_div]
        exact (div_lt_iff₀ habs).2 (by rw [hux, hhx]; exact lt_of_not_ge hnot)
      have hxB : x ∈ B k := ⟨hne, hlt⟩
      have h1c : 0 < 1 + c k x := by linarith [(abs_lt.1 hlt).1]
      rw [abs_of_pos h1c]
      have hineq := one_add_rpow_sub_ge_neg_sq hp0 hp1 (by linarith [(abs_lt.1 hlt).1])
        (abs_lt.1 hlt).2
      have hmul := mul_le_mul_of_nonneg_right hineq hup_nonneg
      have hsq_eq : (c k x) ^ 2 * |uBar x| ^ p = |h k x * g k x| := by
        simp only [g, hxB, ↓reduceIte, abs_mul, abs_abs]
        rw [← sq_abs, sq, mul_assoc, hprod_eq, abs_mul]; ring
      have hg_nonneg : 0 ≤ A0.indicator (fun y ↦ |h k y * w y|) x := by
        rw [Set.indicator_of_notMem hxA0]
      have hmul' : -|h k x * g k x| ≤ (|1 + c k x| ^ p - 1 - p * c k x) * |uBar x| ^ p := by
        rw [← hsq_eq, ← neg_mul, abs_of_pos h1c]; exact hmul
      linarith [hg_nonneg, neg_le_abs (h k x * g k x)]
  have hint_le := setIntegral_mono_ae_restrict hlower_int hI_int hpt
  rw [setIntegral_congr_set hS_eq]
  have h1_bound : ∫ x in S0, A0.indicator (fun y ↦ |h k y * w y|) x ∂μ ≤
      ‖h k‖ * (eLpNorm w r (μ.restrict (A k))).toReal := by
    have hsub : ∫ x in S0, A0.indicator (fun y ↦ |h k y * w y|) x ∂μ ≤
        ∫ x in A0, |h k x * w x| ∂μ := by
      rw [← integral_indicator hA0_m]
      exact setIntegral_le_integral (((Lp.memLp (h k)).integrable_mul hw_mem).norm.indicator hA0_m)
        (Eventually.of_forall fun x ↦ by
          change (0 : ℝ) ≤ A0.indicator (fun y ↦ |h k y * w y|) x
          by_cases hx : x ∈ A0
          · rw [Set.indicator_of_mem hx]; exact abs_nonneg _
          · rw [Set.indicator_of_notMem hx])
    have hhold := holder_integral_mul_le_eLpNorm (μ := μ.restrict A0) (r := r) (s := s)
      ((Lp.memLp (h k)).restrict A0) (hw_mem.restrict A0)
    have hnorm_le : (eLpNorm (h k) s (μ.restrict A0)).toReal ≤ ‖h k‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (h k))
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have hbd := hsub.trans
      (hhold.trans (mul_le_mul_of_nonneg_right hnorm_le ENNReal.toReal_nonneg))
    rwa [Measure.restrict_congr_set hAA0.symm] at hbd
  have h2_bound : ∫ x in S0, |h k x * g k x| ∂μ ≤ ‖h k‖ * (eLpNorm (g k) r μ).toReal := by
    have hsub : ∫ x in S0, |h k x * g k x| ∂μ ≤ ∫ x, |h k x * g k x| ∂μ :=
      setIntegral_le_integral ((Lp.memLp (h k)).integrable_mul (hg_mem k)).norm
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
    have hhold := holder_integral_mul_le_eLpNorm (μ := μ) (r := r) (s := s)
      (Lp.memLp (h k)) (hg_mem k)
    rw [← Lp.norm_def] at hhold; exact hsub.trans hhold
  have hlower_eq : ∫ x in S0, -(2 * (A0.indicator (fun y ↦ |h k y * w y|) x) +
      |h k x * g k x|) ∂μ =
      -(2 * (∫ x in S0, A0.indicator (fun y ↦ |h k y * w y|) x ∂μ) +
        ∫ x in S0, |h k x * g k x| ∂μ) := by
    have hi1 : IntegrableOn (fun x ↦ A0.indicator (fun y ↦ |h k y * w y|) x) S0 μ :=
      (((Lp.memLp (h k)).integrable_mul hw_mem).norm.indicator hA0_m).integrableOn
    have hi2 : IntegrableOn (fun x ↦ |h k x * g k x|) S0 μ :=
      ((Lp.memLp (h k)).integrable_mul (hg_mem k)).norm.integrableOn
    rw [integral_neg, integral_add (hi1.const_mul 2) hi2, integral_const_mul]
  rw [hlower_eq] at hint_le; nlinarith

/-- For $1 < s < \infty$ and $0 < p < 1$ on a finite measure space (without atomlessness), if
$|\bar u|^{p-1} \chi_{\{\bar u \neq 0\}} \in L^r(\mu)$, then
$\bar \eta := p |\bar u|^{p-2} \bar u \chi_{\{\bar u \neq 0\}}$ defines an element of
$\widehat{\partial} q_{s,p}(\bar u)$. -/
theorem derivFun_mem_lpFrechetSubdiff_sparsityFunctional {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [r.HolderConjugate s]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {uBar : Lp ℝ s μ}
    (hmem : MemLp (fun x ↦ if uBar x = 0 then (0 : ℝ) else |uBar x| ^ (p - 1)) r μ) :
    (memLp_derivFun hmem).toLp _ ∈ lpFrechetSubdiff μ r (sparsityFunctional μ p) uBar := by
  have hps : p ≤ s.toReal :=
    hp1.le.trans (by simpa using ENNReal.toReal_mono hs_top (Fact.out : 1 ≤ s))
  let ηBar : Lp ℝ r μ := (memLp_derivFun hmem).toLp _
  have hηBar_ae : (ηBar : Ω → ℝ) =ᵐ[μ]
      fun x ↦ if uBar x = 0 then (0 : ℝ) else p * |uBar x| ^ (p - 2) * uBar x :=
    MemLp.coeFn_toLp (memLp_derivFun hmem)
  rw [mem_lpFrechetSubdiff_iff]; intro ε hε; by_contra hnot
  have hfreq : ∀ n : ℕ, ∃ u : Lp ℝ s μ, ‖u - uBar‖ < ((n : ℝ) + 1)⁻¹ ∧
      sparsityFunctional μ p u < sparsityFunctional μ p uBar +
        (∫ x, ηBar x * (u - uBar) x ∂μ) - ε * ‖u - uBar‖ := fun n ↦ by
    by_contra hno; push Not at hno; apply hnot
    exact Metric.eventually_nhds_iff.2 ⟨((n : ℝ) + 1)⁻¹, inv_pos.2 (by positivity),
      fun {u} hu ↦ hno u (by simpa [dist_eq_norm] using hu)⟩
  choose u hu_dist hu_lt using hfreq
  let h : ℕ → Lp ℝ s μ := fun n ↦ u n - uBar
  have hh_ne : ∀ n, h n ≠ 0 := fun n h0 ↦ by
    have hun : u n = uBar := sub_eq_zero.1 h0
    have hint0 : ∫ x, ηBar x * (0 : Lp ℝ s μ) x ∂μ = 0 := integral_eq_zero_of_ae
      ((Lp.coeFn_zero ℝ s μ).mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, mul_zero])
    have hlt := hu_lt n
    rw [hun, sub_self, hint0, norm_zero, mul_zero, add_zero, sub_zero] at hlt
    exact lt_irrefl _ hlt
  have hh_lim : Tendsto h atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_dist n).le)
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨k, hk⟩ := (liminf_support_part_nonneg hs hs_top hp0 hp1 hmem hh_ne hh_lim ε hε).exists
  have hden_pos : 0 < ‖h k‖ := norm_pos_iff.2 (hh_ne k)
  have hdiff_ge : ∫ x in {x | uBar x ≠ 0}, (|uBar x + h k x| ^ p - |uBar x| ^ p -
        p * |uBar x| ^ (p - 2) * uBar x * h k x) ∂μ ≤
      sparsityFunctional μ p (u k) - sparsityFunctional μ p uBar - ∫ x, ηBar x * h k x ∂μ := by
    have h1 := integrable_abs_rpow_lp hs_top hp0 hps (u k)
    have h2 := integrable_abs_rpow_lp hs_top hp0 hps uBar
    have h3 : Integrable (fun x ↦ ηBar x * h k x) μ := (Lp.memLp ηBar).integrable_mul (Lp.memLp _)
    have h12 : Integrable (fun x ↦ |uBar x + h k x| ^ p - |uBar x| ^ p) μ :=
      (h1.sub h2).congr ((show u k = uBar + h k by simp [h]) ▸ Lp.coeFn_add uBar (h k) |>.mono
        fun x hx ↦ by change |u k x| ^ p - |uBar x| ^ p = _; rw [hx, Pi.add_apply])
    have hcongr : sparsityFunctional μ p (u k) - sparsityFunctional μ p uBar -
        ∫ x, ηBar x * h k x ∂μ =
        ∫ x, (|uBar x + h k x| ^ p - |uBar x| ^ p - ηBar x * h k x) ∂μ := by
      rw [sparsityFunctional_of_ne_zero μ hp0.ne', sparsityFunctional_of_ne_zero μ hp0.ne',
        ← integral_sub h1 h2]
      have hc : ∫ x, (|u k x| ^ p - |uBar x| ^ p) ∂μ =
          ∫ x, (|uBar x + h k x| ^ p - |uBar x| ^ p) ∂μ :=
        integral_congr_ae ((show u k = uBar + h k by simp [h]) ▸
          Lp.coeFn_add uBar (h k) |>.mono fun x hx ↦ by
            change |u k x| ^ p - |uBar x| ^ p = _; rw [hx, Pi.add_apply])
      rw [hc, ← integral_sub h12 h3]
    rw [hcongr]
    let u0 := (Lp.aestronglyMeasurable uBar).mk uBar
    have hu0 : uBar =ᵐ[μ] u0 := (Lp.aestronglyMeasurable uBar).ae_eq_mk
    have hS0_m : MeasurableSet {x | u0 x ≠ 0} :=
      ((Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
        (measurableSet_singleton 0)).compl
    have hS_eq : ({x | uBar x ≠ 0} : Set Ω) =ᵐ[μ] {x | u0 x ≠ 0} :=
      hu0.mono fun x hx ↦ by simp [hx]
    rw [setIntegral_congr_set hS_eq, ← integral_indicator hS0_m]
    refine integral_mono_ae ((h12.sub h3).indicator hS0_m |>.congr ?_) (h12.sub h3) ?_
    · filter_upwards [hu0, hηBar_ae] with x hux hηx
      by_cases hx0 : u0 x = 0
      · simp [hx0]
      · have hne : uBar x ≠ 0 := hux.symm ▸ hx0
        change Set.indicator {x | u0 x ≠ 0}
          (fun x ↦ (|uBar x + h k x| ^ p - |uBar x| ^ p) - ηBar x * h k x) x =
          Set.indicator {x | u0 x ≠ 0}
            (fun x ↦ |uBar x + h k x| ^ p - |uBar x| ^ p -
              p * |uBar x| ^ (p - 2) * uBar x * h k x) x
        rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hx0, hηx]
        simp [hne]
    · filter_upwards [hu0, hηBar_ae] with x hux hηx
      by_cases hx0 : u0 x = 0
      · have heq0 : uBar x = 0 := hux.trans hx0
        change Set.indicator {x | u0 x ≠ 0}
          (fun x ↦ |uBar x + h k x| ^ p - |uBar x| ^ p -
            p * |uBar x| ^ (p - 2) * uBar x * h k x) x ≤ _
        rw [Set.indicator_of_notMem (not_not.2 hx0), heq0, zero_add, abs_zero,
          Real.zero_rpow hp0.ne', sub_zero, hηx, heq0]
        simp only [↓reduceIte, zero_mul, sub_zero]
        exact Real.rpow_nonneg (abs_nonneg _) p
      · have hne : uBar x ≠ 0 := hux.symm ▸ hx0
        change Set.indicator {x | u0 x ≠ 0}
          (fun x ↦ |uBar x + h k x| ^ p - |uBar x| ^ p -
            p * |uBar x| ^ (p - 2) * uBar x * h k x) x ≤ _
        rw [Set.indicator_of_mem hx0, hηx]
        simp only [hne, ↓reduceIte, le_refl]
  have hlt := hu_lt k; have hge := (le_div_iff₀ hden_pos).1 hk; linarith

end Sufficiency

end Papers.arxiv_2107_09340

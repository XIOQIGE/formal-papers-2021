module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, Fatma Ylmaz, "Inverse
   Problem For Dirichlet Boundary Value Problems", arXiv:2110.02546,
   https://arxiv.org/abs/2110.02546. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SturmLiouville.Perturbation
public import Papers.arxiv_2110_02546.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.SturmLiouville.PruferComparison
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Spectral Asymptotics and Variational-to-ODE Bridges for `arXiv:2110.02546`

High-energy Dirichlet Sturm–Liouville asymptotics on `[0, 1]` via variation of constants, Prüfer
oscillation counting, sine Parseval identity, and variational-to-ODE `L²(0, 1)` bridges.

## Main declarations

* `Papers.arxiv_2110_02546.dirichlet_eigenvalue_lower_bound`: `-2 (∫₀¹ |q|)² ≤ λ`.
* `Papers.arxiv_2110_02546.dirichlet_variation_of_constants`: Duhamel formula for `λ = κ² > 0`.
* `Papers.arxiv_2110_02546.dirichlet_eigenvalue_ge_linear_of_normalized`:
  `mπ ≤ 1 + |λ| + ∫₀¹ |q|`.
* `Papers.arxiv_2110_02546.dirichlet_sine_parseval`: sine Parseval identity on `[0, 1]`.
* `Papers.arxiv_2110_02546.dirichlet_denominator_lower_bound`:
  `|(m - k)(m + k)| π² / 2 ≤ |λ - (kπ)²|`.
* `Papers.arxiv_2110_02546.dirichlet_eigenpair_asymptotics`: ``–`` bounds.
* `Papers.arxiv_2110_02546.eigval_isNormalizedDirichletEigenpair`,
  `Papers.arxiv_2110_02546.dirichletSpectrumL2_subset_dirichletOdeSpectrum`,
  `Papers.arxiv_2110_02546.dirichletOdeSpectrum_eq_dirichletSpectrumL2`,
  `Papers.arxiv_2110_02546.dirichlet_eigval_zero_potential_unit`: variational–ODE bridges and
  the zero-potential spectrum `((n + 1) π)²`.

## Source correspondence

Sections 2–3 (``–``) of `makale.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Real InnerProductSpace

namespace Papers.arxiv_2110_02546

/-! ### 1. Energy Identity, Lower Bound, and Variation of Constants -/

section EnergyAndVariation

private lemma integrableOn_Icc_of_Ioo {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume) : IntegrableOn q (Icc (0 : ℝ) 1) volume :=
  (integrableOn_Icc_iff_integrableOn_Ioo).mpr hq

private lemma contOn_sq {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ f x ^ 2) s := hf.pow 2

private lemma contOn_mul {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x ↦ f x * g x) s := hf.mul hg

private lemma ii_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one

private lemma intervalIntegrable_mul_cont {q f : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ q t * f t) volume a b :=
  SturmLiouville.intervalIntegrable_of_integrableOn_Icc
    (SturmLiouville.integrableOn_mul_continuousOn_Icc (integrableOn_Icc_of_Ioo hq) hf) ha hb

private lemma mem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one

private lemma mem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one

private lemma ae_hasDeriv_uIoc {f f' : ℝ → ℝ} {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (h : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt f (f' t) t) :
    ∀ᵐ t, t ∈ uIoc (0 : ℝ) b → HasDerivAt f (f' t) t := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h] with t ht hm
  rw [uIoc_of_le hb.1] at hm; exact ht ⟨hm.1.le, hm.2.trans hb.2⟩

private lemma ac_of_hasDerivAt_cont {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') :
    AbsolutelyContinuousOnInterval f 0 1 := by
  refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one hf'.continuousOn.integrableOn_Icc).mpr fun x _ ↦ ?_).1
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf t)
    (hf'.intervalIntegrable 0 x)]

private lemma dirichlet_energy_identity {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {m : ℕ}
    (h : IsNormalizedDirichletEigenpair q lam u u' m) :
    (∫ t in (0 : ℝ)..1, u' t ^ 2) + (∫ t in (0 : ℝ)..1, q t * u t ^ 2) = lam := by
  rw [isNormalizedDirichletEigenpair_iff, isDirichletEigenpair_iff] at h
  obtain ⟨⟨hsol, hu0, hu1, -⟩, hL2, -⟩ := h
  have hu_ac := SturmLiouville.isSlOdeSolOn_ac_u zero_le_one hsol
  have hu'_ac := SturmLiouville.isSlOdeSolOn_ac_u' zero_le_one hsol
  have hibp := hu_ac.1.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hu'_ac.1
    (ae_hasDeriv_uIoc mem1 hu_ac.2) (ae_hasDeriv_uIoc mem1 hu'_ac.2)
  rw [hu0, hu1, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have hi_qu := intervalIntegrable_mul_cont hsol.2.2.1 (contOn_sq hsol.1) mem0 mem1
  have hlhs : (∫ t in (0 : ℝ)..1, u t * ((q t - lam) * u t)) =
      (∫ t in (0 : ℝ)..1, q t * u t ^ 2) - lam := by
    rw [show (fun t ↦ u t * ((q t - lam) * u t)) = fun t ↦ q t * u t ^ 2 - lam * u t ^ 2 by
        ext t; ring,
      intervalIntegral.integral_sub hi_qu (ii_Icc ((contOn_sq hsol.1).const_mul lam)),
      intervalIntegral.integral_const_mul, hL2, mul_one]
  have hrhs : (∫ t in (0 : ℝ)..1, u' t * u' t) = ∫ t in (0 : ℝ)..1, u' t ^ 2 :=
    intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 1) (μ := volume) fun _ _ ↦ by ring
  linarith [hibp, hlhs, hrhs]

/-- Energy lower bound `-2 (∫₀¹ |q|)² ≤ λ` for any `L²`-normalized Dirichlet eigenpair. -/
theorem dirichlet_eigenvalue_lower_bound {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {m : ℕ}
    (h : IsNormalizedDirichletEigenpair q lam u u' m) :
    -(2 * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) ^ 2) ≤ lam := by
  have hE := dirichlet_energy_identity h
  rw [isNormalizedDirichletEigenpair_iff, isDirichletEigenpair_iff] at h
  obtain ⟨⟨hsol, hu0, -, -⟩, hL2, -⟩ := h
  have hu'_nn : 0 ≤ ∫ t in (0 : ℝ)..1, u' t ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  set M : ℝ := ∫ x in Ioo (0 : ℝ) 1, |q x|
  rcases (integral_nonneg (f := fun x ↦ |q x|) fun _ ↦ abs_nonneg _).eq_or_lt with hM0 | hM_pos
  · have hq_ae :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hsol.2.2.1.abs).mp hM0.symm
    have hqu0 : (∫ t in (0 : ℝ)..1, q t * u t ^ 2) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_eq_zero_of_ae (hq_ae.mono fun x hx ↦ by
        simp only [Pi.zero_apply, abs_eq_zero] at hx; dsimp; rw [hx, zero_mul])
    change -(2 * M ^ 2) ≤ lam; rw [show M = 0 from hM0.symm]; linarith
  · change 0 < M at hM_pos; have hM_ne : M ≠ 0 := hM_pos.ne'
    have hu_ac := SturmLiouville.isSlOdeSolOn_ac_u zero_le_one hsol
    set D : ℝ := ∫ s in (0 : ℝ)..1, u' s ^ 2
    have hu_sq : ∀ x ∈ Icc (0 : ℝ) 1, u x ^ 2 ≤ 2 * M + (2 * M)⁻¹ * D := fun x hx ↦ by
      have hsub : uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2
      have hibp := (hu_ac.1.mono hsub).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
        (hu_ac.1.mono hsub) (ae_hasDeriv_uIoc hx hu_ac.2) (ae_hasDeriv_uIoc hx hu_ac.2)
      rw [hu0, mul_zero, sub_zero, ← sq, intervalIntegral.integral_congr (a := (0 : ℝ)) (b := x)
        (μ := volume) (g := fun s ↦ u s * u' s) fun _ _ ↦ mul_comm _ _] at hibp
      have hhi1 := ii_Icc ((contOn_mul hsol.1 hsol.2.1).abs.const_mul 2)
      have hi_u2 := ii_Icc ((contOn_sq hsol.1).const_mul (2 * M))
      have hi_u'2 := ii_Icc ((contOn_sq hsol.2.1).const_mul (2 * M)⁻¹)
      have hle1 : u x ^ 2 ≤ ∫ s in (0 : ℝ)..1, 2 * |u s * u' s| := by
        have hpos : 2 * ∫ s in (0 : ℝ)..x, u s * u' s ≤ ∫ s in (0 : ℝ)..x, 2 * |u s * u' s| := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_mono_on hx.1
            ((ii_Icc ((contOn_mul hsol.1 hsol.2.1).const_mul 2)).mono_set hsub)
            (hhi1.mono_set hsub) fun s _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
        exact (by linarith : u x ^ 2 ≤ _).trans (intervalIntegral.integral_mono_interval le_rfl
          hx.1 hx.2 (Eventually.of_forall fun _ ↦ by positivity) hhi1)
      have hm := intervalIntegral.integral_mono_on zero_le_one hhi1 (hi_u2.add hi_u'2)
        fun s _ ↦ by
          have := mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * M))
            (sq_nonneg (2 * M * |u s| - |u' s|))
          have hid : (2 * M)⁻¹ * (2 * M * |u s| - |u' s|) ^ 2 =
              2 * M * u s ^ 2 + (2 * M)⁻¹ * u' s ^ 2 - 2 * |u s * u' s| := by
            rw [abs_mul, ← sq_abs (u s), ← sq_abs (u' s)]; field_simp [hM_ne]; ring
          linarith
      rw [intervalIntegral.integral_add hi_u2 hi_u'2] at hm
      simp_rw [intervalIntegral.integral_const_mul] at hle1 hm; rw [hL2, mul_one] at hm; linarith
    have hqu_abs : |∫ x in (0 : ℝ)..1, q x * u x ^ 2| ≤ 2 * M ^ 2 + (1 / 2 : ℝ) * D := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine abs_integral_le_integral_abs.trans ?_
      have hi1 := ((SturmLiouville.integrableOn_mul_continuousOn_Icc
        (integrableOn_Icc_of_Ioo hsol.2.2.1) (contOn_sq hsol.1)).mono_set Ioo_subset_Icc_self).abs
      have hmono := setIntegral_mono_on hi1 (hsol.2.2.1.abs.mul_const _) measurableSet_Ioo
        fun x hx ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (u x))]
          exact mul_le_mul_of_nonneg_left (hu_sq x (Ioo_subset_Icc_self hx)) (abs_nonneg _)
      rw [MeasureTheory.integral_mul_const] at hmono
      exact hmono.trans_eq (by field_simp [hM_ne]; ring)
    linarith [(abs_le.mp hqu_abs).1]

private lemma dirichlet_eigenpair_sin_proj_eq {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    (h : IsDirichletEigenpair q lam u u') (r : ℤ) :
    (lam - ((r : ℝ) * Real.pi) ^ 2) *
        ∫ x in (0 : ℝ)..1, u x * Real.sin ((r : ℝ) * Real.pi * x) =
      ∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((r : ℝ) * Real.pi * x) := by
  rw [isDirichletEigenpair_iff] at h; obtain ⟨hsol, hu0, hu1, -⟩ := h
  have hu_ac := SturmLiouville.isSlOdeSolOn_ac_u zero_le_one hsol
  have hu'_ac := SturmLiouville.isSlOdeSolOn_ac_u' zero_le_one hsol
  let a : ℝ := (r : ℝ) * Real.pi; let s : ℝ → ℝ := fun x ↦ Real.sin (a * x)
  let s' : ℝ → ℝ := fun x ↦ a * Real.cos (a * x)
  have hs_der : ∀ t, HasDerivAt s (s' t) t := fun t ↦
    ((Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id t).const_mul a)).congr_deriv
      (by dsimp [s']; ring)
  have hs'_der : ∀ t, HasDerivAt s' (-(a ^ 2) * s t) t := fun t ↦
    (((Real.hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id t).const_mul a)).const_mul
      a).congr_deriv (by dsimp [s]; ring)
  have hibp1 := (ac_of_hasDerivAt_cont hs_der (by fun_prop))
    |>.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hu'_ac.1
      (Eventually.of_forall fun t _ ↦ hs_der t) (ae_hasDeriv_uIoc mem1 hu'_ac.2)
  rw [show s 0 = 0 by simp [s], show s 1 = 0 by simp [s, a, Real.sin_int_mul_pi],
    zero_mul, zero_mul, sub_zero, zero_sub] at hibp1
  have hibp2 := (ac_of_hasDerivAt_cont hs'_der (by fun_prop))
    |>.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hu_ac.1
      (Eventually.of_forall fun t _ ↦ hs'_der t) (ae_hasDeriv_uIoc mem1 hu_ac.2)
  rw [hu0, hu1, mul_zero, mul_zero, sub_zero] at hibp2
  have hi_qus : IntervalIntegrable (fun t ↦ q t * u t * s t) volume 0 1 := by
    rw [show (fun t ↦ q t * u t * s t) = fun t ↦ q t * (u t * s t) by ext t; ring]
    exact intervalIntegrable_mul_cont hsol.2.2.1 (contOn_mul hsol.1 (by fun_prop)) mem0 mem1
  have hlhs1 : (∫ t in (0 : ℝ)..1, s t * ((q t - lam) * u t)) =
      (∫ t in (0 : ℝ)..1, q t * u t * s t) - lam * (∫ t in (0 : ℝ)..1, u t * s t) := by
    rw [show (fun t ↦ s t * ((q t - lam) * u t)) = fun t ↦ q t * u t * s t - lam * (u t * s t) by
        ext t; ring,
      intervalIntegral.integral_sub hi_qus
        ((ii_Icc (contOn_mul hsol.1 (by fun_prop))).const_mul lam),
      intervalIntegral.integral_const_mul]
  rw [show (fun t ↦ -(a ^ 2) * s t * u t) = fun t ↦ -(a ^ 2) * (u t * s t) by ext t; ring,
    intervalIntegral.integral_const_mul] at hibp2
  change _ * ∫ x in (0 : ℝ)..1, u x * s x = ∫ x in (0 : ℝ)..1, q x * u x * s x
  linarith [hibp1, hibp2, hlhs1]

/-- Variation-of-constants formula for a Dirichlet eigenpair `(u, u')` with `lam = κ ^ 2 > 0`. -/
theorem dirichlet_variation_of_constants {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    (h : IsDirichletEigenpair q lam u u') {κ : ℝ} (hκ : 0 < κ) (hlam : lam = κ ^ 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    u x = (u' 0 / κ) * Real.sin (κ * x) +
        κ⁻¹ * ∫ t in (0 : ℝ)..x, Real.sin (κ * (x - t)) * (q t * u t) ∧
      u' x = u' 0 * Real.cos (κ * x) +
        ∫ t in (0 : ℝ)..x, Real.cos (κ * (x - t)) * (q t * u t) := by
  rw [isDirichletEigenpair_iff] at h; obtain ⟨hsol, hu0, -, -⟩ := h
  have hu_ac := SturmLiouville.isSlOdeSolOn_ac_u zero_le_one hsol
  have hu'_ac := SturmLiouville.isSlOdeSolOn_ac_u' zero_le_one hsol
  let f : ℝ → ℝ := fun t ↦ u t * Real.cos (κ * t) - (u' t / κ) * Real.sin (κ * t)
  let g : ℝ → ℝ := fun t ↦ u t * Real.sin (κ * t) + (u' t / κ) * Real.cos (κ * t)
  let f' : ℝ → ℝ := fun t ↦ -(q t * u t / κ) * Real.sin (κ * t)
  let g' : ℝ → ℝ := fun t ↦ (q t * u t / κ) * Real.cos (κ * t)
  have hc : ∀ t, HasDerivAt (fun s ↦ Real.cos (κ * s)) (-Real.sin (κ * t) * (κ * 1)) t :=
    fun t ↦ (Real.hasDerivAt_cos (κ * t)).comp t ((hasDerivAt_id t).const_mul κ)
  have hs : ∀ t, HasDerivAt (fun s ↦ Real.sin (κ * s)) (Real.cos (κ * t) * (κ * 1)) t :=
    fun t ↦ (Real.hasDerivAt_sin (κ * t)).comp t ((hasDerivAt_id t).const_mul κ)
  have hc_ac := ac_of_hasDerivAt_cont hc (by fun_prop)
  have hs_ac := ac_of_hasDerivAt_cont hs (by fun_prop)
  have hf_ac : AbsolutelyContinuousOnInterval f 0 1 := by
    convert (hu_ac.1.mul hc_ac).sub ((hu'_ac.1.const_mul κ⁻¹).mul hs_ac); ext t; dsimp [f]; ring
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 := by
    convert (hu_ac.1.mul hs_ac).add ((hu'_ac.1.const_mul κ⁻¹).mul hc_ac); ext t; dsimp [g]; ring
  have hf_der : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt f (f' t) t := by
    filter_upwards [hu_ac.2, hu'_ac.2] with t hdu hdu'
    refine ((hdu.mul (hc t)).sub ((hdu'.div_const κ).mul (hs t))).congr_deriv ?_
    dsimp [f']; rw [hlam]; field_simp [hκ.ne']; ring
  have hg_der : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt g (g' t) t := by
    filter_upwards [hu_ac.2, hu'_ac.2] with t hdu hdu'
    refine ((hdu.mul (hs t)).add ((hdu'.div_const κ).mul (hc t))).congr_deriv ?_
    dsimp [g']; rw [hlam]; field_simp [hκ.ne']; ring
  have hf'_int : IntegrableOn f' (Icc (0 : ℝ) 1) volume :=
    (SturmLiouville.integrableOn_mul_continuousOn_Icc (integrableOn_Icc_of_Ioo hsol.2.2.1)
      ((contOn_mul hsol.1 (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn).const_mul (-κ⁻¹))).congr_fun
      (fun _ _ ↦ by dsimp [f']; ring) measurableSet_Icc
  have hg'_int : IntegrableOn g' (Icc (0 : ℝ) 1) volume :=
    (SturmLiouville.integrableOn_mul_continuousOn_Icc (integrableOn_Icc_of_Ioo hsol.2.2.1)
      ((contOn_mul hsol.1 (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn).const_mul κ⁻¹)).congr_fun
      (fun _ _ ↦ by dsimp [g']; ring) measurableSet_Icc
  have hf_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one hf'_int).mp ⟨hf_ac, hf_der⟩ x hx
  have hg_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one hg'_int).mp ⟨hg_ac, hg_der⟩ x hx
  rw [show f 0 = 0 by simp [f, hu0], zero_add] at hf_eq
  rw [show g 0 = u' 0 / κ by simp [g, hu0]] at hg_eq
  have hf'_i := SturmLiouville.intervalIntegrable_of_integrableOn_Icc hf'_int mem0 hx
  have hg'_i := SturmLiouville.intervalIntegrable_of_integrableOn_Icc hg'_int mem0 hx
  have hu_comb : u x = f x * Real.cos (κ * x) + g x * Real.sin (κ * x) := by
    dsimp [f, g]; linear_combination u x * (Real.cos_sq_add_sin_sq (κ * x)).symm
  have hu'_comb : u' x = κ * (g x * Real.cos (κ * x) - f x * Real.sin (κ * x)) := by
    dsimp [f, g]; field_simp [hκ.ne']
    linear_combination u' x * (Real.cos_sq_add_sin_sq (κ * x)).symm
  constructor
  · rw [hu_comb, hf_eq, hg_eq, add_mul, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_mul_const, ← add_assoc,
      add_comm (∫ t in (0 : ℝ)..x, f' t * Real.cos (κ * x)) _, add_assoc]
    congr 1; rw [← intervalIntegral.integral_add (hf'_i.mul_const _) (hg'_i.mul_const _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [f', g']; rw [show κ * (x - t) = κ * x - κ * t by ring, Real.sin_sub]
    field_simp [hκ.ne']; ring
  · rw [hu'_comb, hf_eq, hg_eq, add_mul, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_mul_const, add_sub_assoc, mul_add,
      show κ * (u' 0 / κ * Real.cos (κ * x)) = u' 0 * Real.cos (κ * x) by field_simp [hκ.ne']]
    congr 1; rw [← intervalIntegral.integral_sub (hg'_i.mul_const _) (hf'_i.mul_const _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [f', g']; rw [show κ * (x - t) = κ * x - κ * t by ring, Real.cos_sub]
    field_simp [hκ.ne']; ring

/-- Prüfer phase growth bound for any `L²`-normalized `m`-th Dirichlet eigenpair:
`m π ≤ 1 + |λ| + ∫₀¹ |q|`. -/
theorem dirichlet_eigenvalue_ge_linear_of_normalized {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ}
    {m : ℕ} (h : IsNormalizedDirichletEigenpair q lam u u' m) :
    (m : ℝ) * Real.pi ≤ 1 + |lam| + ∫ x in Set.Ioo (0 : ℝ) 1, |q x| := by
  rw [isNormalizedDirichletEigenpair_iff, isDirichletEigenpair_iff] at h
  obtain ⟨⟨hsol, hu0, hu1, hu'0⟩, -, hm1, hroots⟩ := h
  let σ : ℝ := if 0 < u' 0 then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  set v : ℝ → ℝ := fun t ↦ σ * u t; set v' : ℝ → ℝ := fun t ↦ σ * u' t
  have hsol_v := hsol.const_mul σ; have hv0 : v 0 = 0 := by simp [v, hu0]
  have hv'0 : 0 < v' 0 := by
    dsimp [v', σ]; split_ifs with h0; · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp h0) hu'0]
  have hne_v := SturmLiouville.sq_add_sq_ne_zero_of_isSlOdeSolOn zero_le_one hsol_v mem0
    (by simp [hu0, hσ_ne, hu'0])
  have ha_cos : v' 0 = SturmLiouville.pruferRadius v v' 0 * Real.cos 0 := by
    rw [SturmLiouville.pruferRadius_apply, hv0, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq hv'0.le, Real.cos_zero, mul_one]
  have ha_sin : v 0 = SturmLiouville.pruferRadius v v' 0 * Real.sin 0 := by simp [hv0]
  set θ := SturmLiouville.pruferAngle q lam v v' 0 0
  have hpolar := SturmLiouville.pruferAngle_polar_eq zero_le_one hsol_v hne_v ha_cos ha_sin
  have hθ0 : θ 0 = 0 := SturmLiouville.pruferAngle_self q lam v v' 0 0
  have hθ_cont := SturmLiouville.continuousOn_pruferAngle (θ₀ := 0) zero_le_one hsol_v hne_v
  have hθ1_pos : 0 < θ 1 := by
    simpa only [Int.cast_zero, zero_mul] using SturmLiouville.angle_gt_int_mul_pi hθ_cont
      (fun t ht hs ↦ SturmLiouville.hasDerivWithinAt_pruferAngle_of_sin_eq_zero zero_lt_one hsol_v
        hne_v ha_cos ha_sin ht hs) (left_mem_Ico.mpr zero_lt_one) 0
      (by change (0 : ℤ) * Real.pi ≤ θ 0; rw [Int.cast_zero, zero_mul, hθ0])
      1 (right_mem_Ioc.mpr zero_lt_one)
  have hsin1 : Real.sin (θ 1) = 0 := by
    have h1 := (hpolar 1 mem1).2.1
    change v 1 = _ at h1; rw [show v 1 = 0 by simp [v, hu1]] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left
      (SturmLiouville.pruferRadius_pos (hne_v 1 mem1)).ne'
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin1
  have hk_pos : 0 < k := Int.cast_pos.mp (pos_of_mul_pos_left (by linarith) Real.pi_pos.le)
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = (k' + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
  have hk'_eq : θ 1 = ((k' + 1 : ℕ) : ℝ) * Real.pi := by rw [← hk, hk']; push_cast; ring
  have hk'_m : k' = m - 1 := SturmLiouville.hasExactRoots_unique
    (SturmLiouville.hasExactRoots_of_pruferAngle_bounds zero_lt_one hsol_v hne_v ha_cos ha_sin
      (by change θ 0 ∈ _; rw [hθ0]; exact left_mem_Ico.mpr Real.pi_pos)
      (by change θ 1 ∈ _; rw [hk'_eq]
          exact ⟨by push_cast; linarith [Real.pi_pos], by push_cast; linarith⟩))
    (hroots.const_mul hσ_ne)
  have hθ1_eq : θ 1 = (m : ℝ) * Real.pi := by rw [hk'_eq, hk'_m, Nat.sub_add_cancel hm1]
  have hi2 := SturmLiouville.intervalIntegrable_of_integrableOn_Icc
    (integrableOn_Icc_of_Ioo hsol_v.2.2.1).abs mem0 mem1
  have hθ1_le : θ 1 ≤ ∫ s in (0 : ℝ)..1, (1 + |lam| + |q s|) := by
    change SturmLiouville.pruferAngle q lam v v' 0 0 1 ≤ _
    rw [(hpolar 1 mem1).2.2, zero_add]
    refine intervalIntegral.integral_mono_on zero_le_one
      (SturmLiouville.intervalIntegrable_of_integrableOn_Icc
        (SturmLiouville.prufer_trig_integrableOn (lam := lam) hsol_v.2.2.1 hθ_cont) mem0 mem1)
      (intervalIntegrable_const.add hi2) fun s _ ↦ ?_
    have h1 := Real.cos_sq_le_one (θ s)
    have h2 : (lam - q s) * Real.sin (θ s) ^ 2 ≤ |lam| + |q s| := (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (θ s)))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.sin_sq_le_one _)).trans (abs_sub _ _)
    linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const hi2, intervalIntegral.integral_const,
    sub_zero, one_smul, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hθ1_le
  linarith

end EnergyAndVariation

/-! ### 2. Sine Parseval Identity and Denominator Separation -/

section ParsevalAndDenominator

open Complex

private noncomputable def oddExtUnit (u : ℝ → ℝ) (x : ℝ) : ℂ :=
  if 0 < x then (u x : ℂ) else -(u (-x) : ℂ)

private lemma intervalIntegral_split_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g₁ g₂ : ℝ → E} (hg₁ : IntervalIntegrable g₁ volume (-1) 0)
    (hg₂ : IntervalIntegrable g₂ volume 0 1)
    (h1 : ∀ x ∈ uIoc (-1 : ℝ) 0, f x = g₁ x) (h2 : ∀ x ∈ uIoc (0 : ℝ) 1, f x = g₂ x) :
    ∫ x in (-1 : ℝ)..1, f x = (∫ x in (-1 : ℝ)..0, g₁ x) + ∫ x in (0 : ℝ)..1, g₂ x := by
  have hi1 := hg₁.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc
    fun x hx ↦ (h1 x hx).symm)
  have hi2 := hg₂.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc
    fun x hx ↦ (h2 x hx).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae (Eventually.of_forall h1),
    intervalIntegral.integral_congr_ae (Eventually.of_forall h2)]

private lemma integral_mul_sin_neg (u : ℝ → ℝ) (r : ℝ) :
    (∫ x in (0 : ℝ)..1, u x * Real.sin (-r * Real.pi * x)) =
      -∫ x in (0 : ℝ)..1, u x * Real.sin (r * Real.pi * x) := by
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ ↦ by rw [neg_mul, neg_mul, Real.sin_neg, mul_neg]

private lemma hasSum_sine_sq {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) :
    HasSum (fun k : ℕ ↦
        2 * (∫ x in (0 : ℝ)..1, u x * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)) ^ 2)
      (∫ x in (0 : ℝ)..1, u x ^ 2) := by
  have huC : ContinuousOn (fun x ↦ (u x : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn hu
  have huNegC : ContinuousOn (fun x ↦ -(u (-x) : ℂ)) (Icc (-1) 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (hu.comp continuousOn_neg fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩)).neg
  have hodd_mem : MemLp (oddExtUnit u) 2 (volume.restrict (Ioc (-1 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (-1 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    have hmeas : AEStronglyMeasurable (oddExtUnit u) (volume.restrict (Ioc (-1 : ℝ) 1)) := by
      rw [show oddExtUnit u = (Ioi (0 : ℝ)).piecewise (fun x ↦ (u x : ℂ))
        fun x ↦ -(u (-x) : ℂ) by ext x; by_cases hx : 0 < x <;> simp [oddExtUnit, hx]]
      refine AEStronglyMeasurable.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
      · rw [Measure.restrict_restrict measurableSet_Ioi, show Ioi (0 : ℝ) ∩ Ioc (-1) 1 = Ioc 0 1
          by ext x; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, by linarith [h.1], h.2⟩⟩]
        exact (huC.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · rw [Measure.restrict_restrict measurableSet_Ioi.compl,
          show (Ioi (0 : ℝ))ᶜ ∩ Ioc (-1) 1 = Ioc (-1) 0 by
            ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, not_lt, mem_Ioc]
            exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, by linarith [h.2]⟩⟩]
        exact (huNegC.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    refine MemLp.of_bound hmeas (max B 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    by_cases hx0 : 0 < x
    · simpa [oddExtUnit, hx0, Complex.norm_real] using
        (hB x ⟨hx0.le, hx.2⟩).trans (le_max_left B 0)
    · simpa [oddExtUnit, hx0, Complex.norm_real] using
        (hB (-x) ⟨by linarith [not_lt.mp hx0], by linarith [hx.1]⟩).trans (le_max_left B 0)
  have hpars := hasSum_sq_fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) hodd_mem
  have hcoeff : ∀ n : ℤ, ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (oddExtUnit u) n‖ ^ 2 =
      (∫ x in (0 : ℝ)..1, u x * Real.sin ((n : ℝ) * Real.pi * x)) ^ 2 := fun n ↦ by
    rw [fourierCoeffOn_eq_integral]
    let F : ℝ → ℂ := fun x ↦ fourier (-n) (x : AddCircle (1 - (-1 : ℝ)))
    have hF : Continuous F := (fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
    have hiR : IntervalIntegrable (fun x ↦ F x * (u x : ℂ)) volume 0 1 :=
      (hF.continuousOn.mul huC).intervalIntegrable_of_Icc zero_le_one
    have hiL : IntervalIntegrable (fun x ↦ F x * -(u (-x) : ℂ)) volume (-1) 0 :=
      (hF.continuousOn.mul huNegC).intervalIntegrable_of_Icc (by norm_num)
    have hiL_y : IntervalIntegrable (fun y ↦ F (-y) * -(u y : ℂ)) volume 0 1 :=
      ((hF.comp continuous_neg).continuousOn.mul huC.neg).intervalIntegrable_of_Icc zero_le_one
    have hsum : (∫ x in (-1 : ℝ)..1,
        fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) • oddExtUnit u x) =
        ∫ y in (0 : ℝ)..1, (F y - F (-y)) * (u y : ℂ) := by
      rw [intervalIntegral_split_unit hiL hiR
        (fun x hx ↦ by rw [uIoc_of_le (by norm_num), mem_Ioc] at hx
                       simp [F, oddExtUnit, not_lt.mpr hx.2, smul_eq_mul])
        (fun x hx ↦ by rw [uIoc_of_le zero_le_one, mem_Ioc] at hx
                       simp [F, oddExtUnit, hx.1, smul_eq_mul]),
        show (∫ x in (-1 : ℝ)..0, F x * -(u (-x) : ℂ)) =
          ∫ y in (0 : ℝ)..1, F (-y) * -(u y : ℂ) by
          simpa only [neg_zero, neg_neg] using intervalIntegral.integral_comp_neg
            (a := (-1 : ℝ)) (b := 0) (fun y ↦ F (-y) * -(u y : ℂ)),
        add_comm, ← intervalIntegral.integral_add hiR hiL_y]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have htrig : ∀ y : ℝ, (F y - F (-y)) * (u y : ℂ) =
        (-2 * I) * ((u y * Real.sin ((n : ℝ) * Real.pi * y) : ℝ) : ℂ) := fun y ↦ by
      change (fourier (-n) (y : AddCircle (1 - (-1 : ℝ))) -
        fourier (-n) ((-y : ℝ) : AddCircle (1 - (-1 : ℝ)))) * (u y : ℂ) = _
      rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_sin,
        Complex.sin,
        show (2 : ℂ) * ↑Real.pi * I * ↑(-n) * ↑y / ↑(1 - (-1 : ℝ)) =
          -(↑((n : ℝ) * Real.pi * y) * I) by push_cast; ring,
        show (2 : ℂ) * ↑Real.pi * I * ↑(-n) * ↑(-y) / ↑(1 - (-1 : ℝ)) =
          ↑((n : ℝ) * Real.pi * y) * I by push_cast; ring, neg_mul]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hsum]
    simp_rw [htrig, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    set Iu : ℝ := ∫ y in (0 : ℝ)..1, u y * Real.sin ((n : ℝ) * Real.pi * y)
    rw [show (1 / (1 - (-1 : ℝ))) • ((-2 * I) * (Iu : ℂ)) = (-I) * (Iu : ℂ) by
        rw [real_smul]; push_cast; ring,
      norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrhs_eq : (1 - (-1 : ℝ))⁻¹ • ∫ x in (-1 : ℝ)..1, ‖oddExtUnit u x‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, u x ^ 2 := by
    have hiL : IntervalIntegrable (fun x ↦ u (-x) ^ 2) volume (-1) 0 :=
      (contOn_sq (hu.comp continuousOn_neg fun x hx ↦
        ⟨by linarith [hx.2], by linarith [hx.1]⟩)).intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegral_split_unit hiL (ii_Icc (contOn_sq hu))
        (fun x hx ↦ by rw [uIoc_of_le (by norm_num), mem_Ioc] at hx
                       simp [oddExtUnit, not_lt.mpr hx.2, Complex.norm_real])
        (fun x hx ↦ by rw [uIoc_of_le zero_le_one, mem_Ioc] at hx
                       simp [oddExtUnit, hx.1, Complex.norm_real]),
      show (∫ x in (-1 : ℝ)..0, u (-x) ^ 2) = ∫ y in (0 : ℝ)..1, u y ^ 2 by
        simpa only [neg_zero, neg_neg] using
          intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0) (fun y ↦ u y ^ 2),
      smul_eq_mul]
    ring
  rw [hrhs_eq] at hpars
  let S : ℤ → ℝ := fun n ↦ (∫ x in (0 : ℝ)..1, u x * Real.sin ((n : ℝ) * Real.pi * x)) ^ 2
  have hpars' : HasSum S (∫ x in (0 : ℝ)..1, u x ^ 2) := hpars.congr_fun fun n ↦ (hcoeff n).symm
  let f : ℕ → ℝ := fun k ↦
    (∫ x in (0 : ℝ)..1, u x * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)) ^ 2
  obtain ⟨L, hL⟩ : Summable f :=
    hpars'.summable.comp_injective fun _ _ h ↦ Nat.succ.inj (Int.ofNat.inj h)
  let e : Unit ⊕ (ℕ ⊕ ℕ) ≃ ℤ :=
    { toFun := Sum.elim (fun _ ↦ (0 : ℤ))
        (Sum.elim (fun k ↦ ((k + 1 : ℕ) : ℤ)) fun k ↦ -((k + 1 : ℕ) : ℤ))
      invFun := fun n ↦ if 0 < n then .inr (.inl (n.toNat - 1))
        else if n < 0 then .inr (.inr ((-n).toNat - 1)) else .inl ()
      left_inv := by rintro (⟨⟩ | ⟨k | k⟩) <;> dsimp <;> split_ifs <;> simp_all <;> omega
      right_inv := by intro n; dsimp; split_ifs <;> simp <;> omega }
  have hsum_e := e.summable_iff.mpr hpars'.summable
  have hsum_s := hsum_e.comp_injective Sum.inr_injective
  have h2L : L + L = ∫ x in (0 : ℝ)..1, u x ^ 2 := by
    rw [← hpars'.tsum_eq, ← e.tsum_eq S, show ∑' c, S (e c) = ∑' c, (S ∘ e) c from rfl,
      (hsum_e.comp_injective Sum.inl_injective).tsum_sum hsum_s, tsum_fintype,
      Fintype.sum_unique, show (S ∘ e) (.inl ()) = 0 by simp [S, e], zero_add,
      show ∑' i, (S ∘ e) (.inr i) = ∑' i, ((S ∘ e) ∘ Sum.inr) i from rfl,
      (hsum_s.comp_injective Sum.inl_injective).tsum_sum
        (hsum_s.comp_injective Sum.inr_injective)]
    dsimp only [Function.comp_apply]
    rw [show (∑' k : ℕ, S (e (.inr (.inl k)))) = L by rw [← hL.tsum_eq]; rfl,
      show (∑' k : ℕ, S (e (.inr (.inr k)))) = L by
        rw [← hL.tsum_eq]
        exact tsum_congr fun k ↦ by dsimp [S, f, e]; push_cast; rw [integral_mul_sin_neg, neg_sq]]
  have h2f := hL.mul_left 2
  rwa [show 2 * L = L + L by ring, h2L] at h2f

/-- Fourier sine Parseval identity on `[0, 1]`: for continuous `u` on `[0, 1]`,
`2 ∑_{k=1}^∞ (∫₀¹ u(x) sin(kπx) dx)² = ∫₀¹ u(x)² dx`. -/
theorem dirichlet_sine_parseval {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) :
    2 * ∑' k : ℕ, (∫ x in (0 : ℝ)..1, u x * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)) ^ 2 =
      ∫ x in (0 : ℝ)..1, u x ^ 2 := by
  rw [← tsum_mul_left]; exact (hasSum_sine_sq hu).tsum_eq

/-- Quantitative denominator separation (``): if `|λ - (mπ)²| ≤ B` and `2B ≤ mπ²`,
then `|(m - k)(m + k)| π² / 2 ≤ |λ - (kπ)²|` for all `k : ℤ` with `k ≠ m` and `k ≠ -m`. -/
theorem dirichlet_denominator_lower_bound {lam B : ℝ} {m : ℕ}
    (hlam : |lam - ((m : ℝ) * Real.pi) ^ 2| ≤ B)
    (hB : 2 * B ≤ (m : ℝ) * Real.pi ^ 2) {k : ℤ} (hk1 : k ≠ m) (hk2 : k ≠ -m) :
    |((m : ℝ) - k) * ((m : ℝ) + k)| * Real.pi ^ 2 / 2 ≤ |lam - ((k : ℝ) * Real.pi) ^ 2| := by
  set a : ℤ := (m : ℤ) - k; set b : ℤ := (m : ℤ) + k
  have ha1 : (1 : ℤ) ≤ |a| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hk1))
  have hb1 : (1 : ℤ) ≤ |b| := Int.one_le_abs (fun h ↦ hk2 (by omega))
  have hsum : 2 * (m : ℤ) ≤ |a| + |b| :=
    (le_abs_self (2 * (m : ℤ))).trans (by rw [show 2 * (m : ℤ) = a + b by dsimp [a, b]; ring]
                                          exact abs_add_le a b)
  have hprod : (m : ℤ) ≤ |a * b| := by
    have := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1); rw [abs_mul]; linarith
  have hprodR : (m : ℝ) ≤ |((m : ℝ) - k) * ((m : ℝ) + k)| := by
    have h1 : ((m : ℤ) : ℝ) ≤ (|a * b| : ℝ) := by exact_mod_cast hprod
    push_cast [a, b] at h1; exact h1
  have hB_le : B ≤ |((m : ℝ) - k) * ((m : ℝ) + k)| * Real.pi ^ 2 / 2 := by
    linarith [hB.trans (mul_le_mul_of_nonneg_right hprodR (sq_nonneg Real.pi))]
  have htri : |((m : ℝ) * Real.pi) ^ 2 - ((k : ℝ) * Real.pi) ^ 2| ≤
      |lam - ((m : ℝ) * Real.pi) ^ 2| + |lam - ((k : ℝ) * Real.pi) ^ 2| := by
    rw [show ((m : ℝ) * Real.pi) ^ 2 - ((k : ℝ) * Real.pi) ^ 2 =
      -((lam - ((m : ℝ) * Real.pi) ^ 2)) + (lam - ((k : ℝ) * Real.pi) ^ 2) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  rw [show ((m : ℝ) * Real.pi) ^ 2 - ((k : ℝ) * Real.pi) ^ 2 =
    ((m : ℝ) - k) * ((m : ℝ) + k) * Real.pi ^ 2 by ring,
    abs_mul, abs_of_nonneg (sq_nonneg Real.pi)] at htri
  linarith

end ParsevalAndDenominator

/-! ### 3. High-Energy Eigenpair Asymptotics -/

section Asymptotics

private lemma kappa_large_of_normalized {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {m : ℕ}
    (h : IsNormalizedDirichletEigenpair q lam u u' m) {K : ℝ} (hK : 1 ≤ K)
    (hm : K ^ 2 + 2 * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) ^ 2 +
      (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) + 1 ≤ (m : ℝ) * Real.pi) :
    0 < lam ∧ K ≤ Real.sqrt lam := by
  set M : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, |q x|
  have hlow := dirichlet_eigenvalue_lower_bound h
  have hlin := dirichlet_eigenvalue_ge_linear_of_normalized h
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hlam_pos : 0 < lam := by
    by_contra! hle
    have : |lam| ≤ 2 * M ^ 2 := by rw [abs_of_nonpos hle]; linarith
    linarith
  rw [abs_of_pos hlam_pos] at hlin
  exact ⟨hlam_pos, Real.le_sqrt_of_sq_le (by linarith [sq_nonneg M])⟩

private lemma integral_sin_mul_sq_eq (κ : ℝ) (hκ : κ ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.sin (κ * x) ^ 2 = 1 / 2 - Real.sin (2 * κ) / (4 * κ) := by
  let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * κ * x) / (4 * κ)
  have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (κ * x) ^ 2) x := fun x _ ↦ by
    have h2 := ((Real.hasDerivAt_sin (2 * κ * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * κ))).div_const (4 * κ)
    refine (((hasDerivAt_id x).div_const 2).sub h2).congr_deriv ?_
    have hcos2 : Real.cos (2 * κ * x) = 1 - 2 * Real.sin (κ * x) ^ 2 := by
      rw [show 2 * κ * x = 2 * (κ * x) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (κ * x)]
    rw [hcos2]; field_simp [hκ]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((by fun_prop : Continuous fun x ↦ Real.sin (κ * x) ^ 2).intervalIntegrable 0 1)]
  simp [F]

private lemma voc_rem_bound {q u : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hu : ContinuousOn u (Set.Icc 0 1)) {A : ℝ} (hA : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ A)
    {g : ℝ → ℝ} (hg_c : Continuous g) (hg1 : ∀ t, |g t| ≤ 1) {κ x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |∫ t in (0 : ℝ)..x, g (κ * (x - t)) * (q t * u t)| ≤
      (∫ t in Set.Ioo (0 : ℝ) 1, |q t|) * A := by
  have hA_nn : 0 ≤ A := (abs_nonneg _).trans (hA 0 mem0)
  have hi1 : IntervalIntegrable (fun t ↦ g (κ * (x - t)) * (q t * u t)) volume 0 x := by
    rw [show (fun t ↦ g (κ * (x - t)) * (q t * u t)) = fun t ↦ q t * (u t * g (κ * (x - t))) by
      ext t; ring]
    exact intervalIntegrable_mul_cont hq (contOn_mul hu (hg_c.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn) mem0 hx
  have hqA := (integrableOn_Icc_of_Ioo hq).abs.mul_const A
  have hi2 := SturmLiouville.intervalIntegrable_of_integrableOn_Icc hqA mem0 hx
  have hi3 := SturmLiouville.intervalIntegrable_of_integrableOn_Icc hqA mem0 mem1
  have hmono :
      |∫ t in (0 : ℝ)..x, g (κ * (x - t)) * (q t * u t)| ≤ ∫ t in (0 : ℝ)..x, |q t| * A := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans
      (intervalIntegral.integral_mono_on hx.1 hi1.norm hi2 fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact (mul_le_mul (hg1 _) (mul_le_mul_of_nonneg_left
      (hA t ⟨ht.1, ht.2.trans hx.2⟩) (abs_nonneg _)) (by positivity) zero_le_one).trans_eq
      (one_mul _)
  have hM_eq : (∫ t in (0 : ℝ)..1, |q t| * A) = (∫ t in Set.Ioo (0 : ℝ) 1, |q t|) * A := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact hmono.trans (hM_eq ▸ intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
    (Eventually.of_forall fun _ ↦ by positivity) hi3)

private lemma variation_bounds_of_large_kappa {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {m : ℕ}
    (h : IsNormalizedDirichletEigenpair q lam u u' m) {κ : ℝ} (hκ8 : 8 ≤ κ)
    (hκM : 48 * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) ≤ κ) (hlam : lam = κ ^ 2) :
    let M := ∫ x in Set.Ioo (0 : ℝ) 1, |q x|
    let α := u' 0 / κ
    |α| < 2 ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ 2 * |α|) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |u x - α * Real.sin (κ * x)| ≤ (2 * M / κ) * |α|) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |u' x / κ - α * Real.cos (κ * x)| ≤ (2 * M / κ) * |α|) ∧
      |Real.sin κ| ≤ 2 * M / κ := by
  intro M α
  rw [isNormalizedDirichletEigenpair_iff, isDirichletEigenpair_iff] at h
  obtain ⟨⟨hsol, hu0, hu1, hu'0⟩, hL2, -⟩ := h
  have hdir : IsDirichletEigenpair q lam u u' :=
    (isDirichletEigenpair_iff q lam u u').mpr ⟨hsol, hu0, hu1, hu'0⟩
  have hκ_pos : 0 < κ := by linarith
  have hM_nn : 0 ≤ M := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, mem0⟩ hsol.1.abs
  set A : ℝ := |u x₀|
  have hA_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ A := fun x hx ↦ hx₀_max hx
  have hrem_u : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x - α * Real.sin (κ * x)| ≤ (M / κ) * A :=
    fun x hx ↦ by
      rw [show u x - α * Real.sin (κ * x) =
          κ⁻¹ * ∫ t in (0 : ℝ)..x, Real.sin (κ * (x - t)) * (q t * u t) by
          have := (dirichlet_variation_of_constants hdir hκ_pos hlam hx).1; dsimp [α]; linarith,
        abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
      exact (mul_le_mul_of_nonneg_left (voc_rem_bound hsol.2.2.1 hsol.1 hA_le
        Real.continuous_sin Real.abs_sin_le_one (κ := κ) hx) (inv_pos.mpr hκ_pos).le).trans_eq
        (by ring)
  have hA_bound : A ≤ 2 * |α| := by
    have h1 := abs_add_le (u x₀ - α * Real.sin (κ * x₀)) (α * Real.sin (κ * x₀))
    rw [sub_add_cancel] at h1
    have hsin : |α * Real.sin (κ * x₀)| ≤ |α| :=
      (abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    have hMA : (M / κ) * A ≤ (1 / 2) * A :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ_pos).mpr (by linarith)) (abs_nonneg _)
    linarith [hrem_u x₀ hx₀]
  have hu_err : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x - α * Real.sin (κ * x)| ≤ (2 * M / κ) * |α| :=
    fun x hx ↦ (hrem_u x hx).trans
      ((mul_le_mul_of_nonneg_left hA_bound (div_nonneg hM_nn hκ_pos.le)).trans_eq (by ring))
  have hu'_err : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u' x / κ - α * Real.cos (κ * x)| ≤ (2 * M / κ) * |α| :=
    fun x hx ↦ by
      rw [show u' x / κ - α * Real.cos (κ * x) =
          κ⁻¹ * ∫ t in (0 : ℝ)..x, Real.cos (κ * (x - t)) * (q t * u t) by
          have hvoc := (dirichlet_variation_of_constants hdir hκ_pos hlam hx).2
          dsimp [α]; rw [hvoc]; field_simp [hκ_pos.ne']; ring,
        abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
      have hb := (mul_le_mul_of_nonneg_left (voc_rem_bound hsol.2.2.1 hsol.1 hA_le
        Real.continuous_cos Real.abs_cos_le_one (κ := κ) hx) (inv_pos.mpr hκ_pos).le).trans_eq
        (by ring : κ⁻¹ * (M * A) = (M / κ) * A)
      exact hb.trans ((mul_le_mul_of_nonneg_left hA_bound
        (div_nonneg hM_nn hκ_pos.le)).trans_eq (by ring))
  have hsin_k : |Real.sin κ| ≤ 2 * M / κ := by
    have h1 := hu_err 1 mem1
    rw [hu1, zero_sub, abs_neg, mul_one, abs_mul] at h1
    exact (mul_le_mul_iff_right₀ (abs_pos.mpr (div_ne_zero hu'0 hκ_pos.ne'))).mp (by linarith)
  have hα_lt : |α| < 2 := by
    have hi_sin : IntervalIntegrable (fun x ↦ α ^ 2 * Real.sin (κ * x) ^ 2) volume 0 1 :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).const_mul
        (α ^ 2) |>.intervalIntegrable 0 1
    have hi_u := ii_Icc (contOn_sq hsol.1)
    have hint_diff : |α ^ 2 * (∫ x in (0 : ℝ)..1, Real.sin (κ * x) ^ 2) - 1| ≤
        (6 * M / κ) * α ^ 2 := by
      rw [show α ^ 2 * (∫ x in (0 : ℝ)..1, Real.sin (κ * x) ^ 2) - 1 =
          ∫ x in (0 : ℝ)..1, (α ^ 2 * Real.sin (κ * x) ^ 2 - u x ^ 2) by
          rw [intervalIntegral.integral_sub hi_sin hi_u,
            intervalIntegral.integral_const_mul, hL2],
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      simpa using intervalIntegral.integral_mono_on zero_le_one (hi_sin.sub hi_u).norm
        (intervalIntegrable_const (c := (6 * M / κ) * α ^ 2)) fun x hx ↦ by
          rw [Real.norm_eq_abs, show α ^ 2 * Real.sin (κ * x) ^ 2 - u x ^ 2 =
            -(u x - α * Real.sin (κ * x)) * (u x + α * Real.sin (κ * x)) by ring,
            abs_mul, abs_neg]
          have hsum : |u x + α * Real.sin (κ * x)| ≤ 3 * |α| := by
            have h1 : |u x| ≤ 2 * |α| := (hA_le x hx).trans hA_bound
            have h2 : |α * Real.sin (κ * x)| ≤ |α| :=
              (abs_mul _ _).trans_le
                (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
            linarith [abs_add_le (u x) (α * Real.sin (κ * x))]
          exact (mul_le_mul (hu_err x hx) hsum (abs_nonneg _) (by positivity)).trans_eq
            (by rw [← sq_abs α]; ring)
    have hJ : 15 / 32 ≤ ∫ x in (0 : ℝ)..1, Real.sin (κ * x) ^ 2 := by
      rw [integral_sin_mul_sq_eq κ hκ_pos.ne']
      have hdiv : |Real.sin (2 * κ) / (4 * κ)| ≤ 1 / 32 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 4 * κ)]
        exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)).trans
          (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
      linarith [(abs_le.mp hdiv).2]
    have hMK6 : 6 * M / κ ≤ 1 / 8 := (div_le_iff₀ hκ_pos).mpr (by linarith)
    have hα2 : α ^ 2 < 4 := by
      have : (15 / 32 : ℝ) * α ^ 2 ≤ 1 + (1 / 8 : ℝ) * α ^ 2 := by
        nlinarith [sq_nonneg α, (abs_le.mp hint_diff).2]
      linarith
    rw [← sq_abs] at hα2; nlinarith [abs_nonneg α]
  exact ⟨hα_lt, fun x hx ↦ (hA_le x hx).trans hA_bound, hu_err, hu'_err, hsin_k⟩

private lemma half_le_cos_of_abs_le {s : ℝ} (hs : |s| ≤ Real.pi / 4) : 1 / 2 ≤ Real.cos s := by
  have h1 : s ^ 2 ≤ (Real.pi / 4) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (div_nonneg Real.pi_pos.le (by norm_num))])
  have h2 : (Real.pi / 4) ^ 2 ≤ 1 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  linarith [Real.one_sub_sq_div_two_le_cos (x := s)]

private lemma half_le_abs_sin_of_le {s : ℝ} (h1 : Real.pi / 4 ≤ |s|) (h2 : |s| ≤ Real.pi / 2) :
    1 / 2 ≤ |Real.sin s| :=
  ((by field_simp [Real.pi_pos.ne']; ring : (1 / 2 : ℝ) = (2 / Real.pi) * (Real.pi / 4)).trans_le
    (mul_le_mul_of_nonneg_left h1 (by positivity))).trans (Real.mul_abs_le_abs_sin h2)

private lemma div_err_le {y α c r : ℝ} (hα : α ≠ 0) (h : |y - α * c| ≤ r * |α|) :
    |y / α - c| ≤ r := by
  have h1 := (div_le_div_of_nonneg_right h (abs_nonneg α)).trans_eq
    (mul_div_cancel_right₀ r (abs_ne_zero.mpr hα))
  rwa [← abs_div, show (y - α * c) / α = y / α - c by field_simp [hα]] at h1

private lemma hasExactRoots_sin_pert {φ φ' : ℝ → ℝ} {κ : ℝ} {k : ℕ}
    (hκ_pos : 0 < κ) (hk1 : 1 ≤ k) (hδ : |κ - (k : ℝ) * Real.pi| ≤ Real.pi / 16)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) (hφ_cont : ContinuousOn φ (Set.Icc 0 1))
    (hφ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (κ * φ' x) x)
    (hφ_err : ∀ x ∈ Set.Icc (0 : ℝ) 1, |φ x - Real.sin (κ * x)| ≤ 1 / 8)
    (hφ'_err : ∀ x ∈ Set.Icc (0 : ℝ) 1, |φ' x - Real.cos (κ * x)| ≤ 1 / 8) :
    SturmLiouville.HasExactRoots φ 0 1 (k - 1) := by
  classical
  have hmono_int : ∀ (j : ℤ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ x ∈ Set.Icc a b, |κ * x - (j : ℝ) * Real.pi| ≤ Real.pi / 4) →
      StrictMonoOn (fun x ↦ (-1 : ℝ) ^ j * φ x) (Set.Icc a b) := fun j a b ha hab hb hbox ↦ by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (continuousOn_const.mul (hφ_cont.mono (Icc_subset_Icc ha hb))) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
    rw [((hφ_deriv x hx01).const_mul _).deriv]
    have hcos := half_le_cos_of_abs_le (hbox x (Ioo_subset_Icc_self hx))
    rw [Real.cos_sub_int_mul_pi] at hcos
    have herr' : |(-1 : ℝ) ^ j * φ' x - (-1 : ℝ) ^ j * Real.cos (κ * x)| ≤ 1 / 8 := by
      rw [← mul_sub, abs_mul, abs_neg_one_zpow, one_mul]
      exact hφ'_err x (Ioo_subset_Icc_self hx01)
    nlinarith [(abs_le.mp herr').1, show (-1 : ℝ) ^ j * (κ * φ' x) = κ * ((-1 : ℝ) ^ j * φ' x) by
      ring]
  let aJ : ℕ → ℝ := fun j ↦ ((j : ℝ) * Real.pi - Real.pi / 4) / κ
  let bJ : ℕ → ℝ := fun j ↦ ((j : ℝ) * Real.pi + Real.pi / 4) / κ
  have hIJ_sub : ∀ j ∈ Finset.Icc 1 (k - 1), 0 < aJ j ∧ aJ j < bJ j ∧ bJ j < 1 := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
    have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : j + 1 ≤ k)
    have hκ_low : (k : ℝ) * Real.pi - Real.pi / 16 ≤ κ := by linarith [(abs_le.mp hδ).1]
    exact ⟨div_pos (by nlinarith [Real.pi_pos]) hκ_pos, div_lt_div_of_pos_right
      (by linarith [Real.pi_pos]) hκ_pos, (div_lt_one hκ_pos).mpr (by nlinarith [Real.pi_pos])⟩
  have hsin4 : 1 / 2 ≤ Real.sin (Real.pi / 4) := by
    have h1 := half_le_abs_sin_of_le (s := Real.pi / 4) (by rw [abs_of_pos (by positivity)])
      (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
    rwa [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))]
      at h1
  have hroot_ex : ∀ j ∈ Finset.Icc 1 (k - 1),
      ∃! r : ℝ, r ∈ Set.Icc (aJ j) (bJ j) ∧ φ r = 0 := fun j hj ↦ by
    obtain ⟨ha0, hab, hb1⟩ := hIJ_sub j hj
    have hsub := Icc_subset_Icc ha0.le hb1.le
    let ψ : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ j * φ x
    have hψ_mono : StrictMonoOn ψ (Set.Icc (aJ j) (bJ j)) := by
      simpa only [Int.cast_natCast, zpow_natCast] using
        hmono_int (j : ℤ) (aJ j) (bJ j) ha0.le hab.le hb1.le fun x hx ↦ by
          dsimp [aJ, bJ] at hx; rw [abs_le, Int.cast_natCast]
          exact ⟨by nlinarith [(div_le_iff₀ hκ_pos).mp hx.1],
            by nlinarith [(le_div_iff₀ hκ_pos).mp hx.2]⟩
    have hψ_err : ∀ p ∈ Set.Icc (aJ j) (bJ j), |ψ p - (-1 : ℝ) ^ j * Real.sin (κ * p)| ≤ 1 / 8 :=
      fun p hp ↦ by dsimp [ψ]; rw [← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
                    exact hφ_err p (hsub hp)
    have hψa : ψ (aJ j) < 0 := by
      have he := hψ_err (aJ j) (left_mem_Icc.mpr hab.le)
      rw [← Real.sin_sub_nat_mul_pi, show κ * aJ j - (j : ℝ) * Real.pi = -(Real.pi / 4) by
        dsimp [aJ]; field_simp [hκ_pos.ne']; ring, Real.sin_neg] at he
      linarith [(abs_le.mp he).2]
    have hψb : 0 < ψ (bJ j) := by
      have he := hψ_err (bJ j) (right_mem_Icc.mpr hab.le)
      rw [← Real.sin_sub_nat_mul_pi, show κ * bJ j - (j : ℝ) * Real.pi = Real.pi / 4 by
        dsimp [bJ]; field_simp [hκ_pos.ne']; ring] at he
      linarith [(abs_le.mp he).1]
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hab.le
      (continuousOn_const.mul (hφ_cont.mono hsub)) ⟨hψa.le, hψb.le⟩
    rw [Pi.mul_apply] at hr0
    exact ⟨r, ⟨hr_mem, (mul_eq_zero.mp hr0).resolve_left (pow_ne_zero j (by norm_num))⟩,
      fun r' ⟨hr'_mem, hr'0⟩ ↦ hψ_mono.injOn hr'_mem hr_mem (by simp [ψ, hr'0, hr0])⟩
  let root : ℕ → ℝ := fun j ↦
    if hj : j ∈ Finset.Icc 1 (k - 1) then (hroot_ex j hj).choose else 0
  have hroot_spec : ∀ j ∈ Finset.Icc 1 (k - 1),
      root j ∈ Set.Icc (aJ j) (bJ j) ∧ φ (root j) = 0 := fun j hj ↦ by
    simpa only [root, hj, ↓reduceDIte] using (hroot_ex j hj).choose_spec.1
  have hinj : Set.InjOn root (Finset.Icc 1 (k - 1)) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    by_contra! hne; wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this j₂ hj₂ j₁ hj₁ heq.symm hne.symm (hne.lt_or_gt.resolve_left hlt)
    have h12 : (j₁ : ℝ) + 1 ≤ j₂ := by exact_mod_cast hlt
    have hba : bJ j₁ < aJ j₂ := div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hκ_pos
    linarith [(hroot_spec j₁ hj₁).1.2, (hroot_spec j₂ hj₂).1.1]
  refine ⟨(Finset.Icc 1 (k - 1)).image root, ?_, ?_⟩
  · ext x; simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc,
      Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨j, hj, rfl⟩; have hjF := Finset.mem_Icc.mpr hj
      exact ⟨⟨(hIJ_sub j hjF).1.trans_le (hroot_spec j hjF).1.1,
        (hroot_spec j hjF).1.2.trans_lt (hIJ_sub j hjF).2.2⟩, (hroot_spec j hjF).2⟩
    · rintro ⟨hx01, hφx⟩; set j : ℤ := round (κ * x / Real.pi)
      have hbox : |κ * x - (j : ℝ) * Real.pi| ≤ Real.pi / 2 := by
        rw [show κ * x - (j : ℝ) * Real.pi = (κ * x / Real.pi - j) * Real.pi by
          field_simp [Real.pi_pos.ne'], abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [abs_sub_round (κ * x / Real.pi), Real.pi_pos]
      have hlt4 : |κ * x - (j : ℝ) * Real.pi| < Real.pi / 4 := by
        by_contra! hge4
        have hsin_lb := half_le_abs_sin_of_le hge4 hbox
        rw [Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul] at hsin_lb
        have herr := hφ_err x (Ioo_subset_Icc_self hx01); rw [hφx, zero_sub, abs_neg] at herr
        linarith
      have hj_pos : 1 ≤ j := by
        by_contra! hj0
        have hjR : (j : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one (by omega)
        have hxj : κ * x ≤ Real.pi / 4 := by nlinarith [Real.pi_pos, (abs_lt.mp hlt4).2]
        have hlt := (hmono_int 0 0 x le_rfl hx01.1.le hx01.2.le fun t ht ↦ by
          rw [Int.cast_zero, zero_mul, sub_zero, abs_of_nonneg (mul_nonneg hκ_pos.le ht.1)]
          nlinarith [ht.2, hκ_pos.le]) (left_mem_Icc.mpr hx01.1.le)
          (right_mem_Icc.mpr hx01.1.le) hx01.1
        dsimp only at hlt; rw [hφ0, hφx, mul_zero] at hlt; exact lt_irrefl 0 hlt
      have hj_lt : j < k := by
        by_contra! hjk
        have hκ_hi : κ ≤ (k : ℝ) * Real.pi + Real.pi / 16 := by linarith [(abs_le.mp hδ).2]
        have hxj_eq : j = (k : ℤ) := by
          by_contra! hne
          have hjk1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : (k : ℤ) + 1 ≤ j)
          nlinarith [Real.pi_pos, hx01.2, (abs_lt.mp hlt4).1]
        rw [hxj_eq, Int.cast_natCast] at hlt4
        have hlt := (hmono_int (k : ℤ) x 1 hx01.1.le hx01.2.le le_rfl fun t ht ↦ by
          rw [abs_le, Int.cast_natCast]
          exact ⟨by linarith [mul_le_mul_of_nonneg_left ht.1 hκ_pos.le, (abs_lt.mp hlt4).1],
            by linarith [mul_le_of_le_one_right hκ_pos.le ht.2, Real.pi_pos]⟩)
          (left_mem_Icc.mpr hx01.2.le) (right_mem_Icc.mpr hx01.2.le) hx01.2
        dsimp only at hlt; rw [hφx, hφ1, mul_zero] at hlt; exact lt_irrefl 0 hlt
      have hj_mem : j.toNat ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hj_cast : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      refine ⟨j.toNat, ⟨by omega, by omega⟩, ?_⟩
      simpa only [root, hj_mem, ↓reduceDIte] using ((hroot_ex j.toNat hj_mem).choose_spec.2 x
        ⟨⟨(div_le_iff₀ hκ_pos).mpr (by rw [hj_cast]; linarith [(abs_lt.mp hlt4).1]),
          (le_div_iff₀ hκ_pos).mpr (by rw [hj_cast]; linarith [(abs_lt.mp hlt4).2])⟩, hφx⟩).symm
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega

private lemma root_count_match_of_large_kappa {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {m : ℕ}
    (h : IsNormalizedDirichletEigenpair q lam u u' m) {κ : ℝ} (hκ8 : 8 ≤ κ)
    (hκM : 48 * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) ≤ κ) (hlam : lam = κ ^ 2)
    (hu_err : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x - (u' 0 / κ) * Real.sin (κ * x)| ≤
      (2 * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) / κ) * |u' 0 / κ|)
    (hu'_err : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u' x / κ - (u' 0 / κ) * Real.cos (κ * x)| ≤
      (2 * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) / κ) * |u' 0 / κ|)
    (hsin_k : |Real.sin κ| ≤ 2 * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) / κ) :
    |κ - (m : ℝ) * Real.pi| ≤ Real.pi * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) / κ ∧
      |lam - ((m : ℝ) * Real.pi) ^ 2| ≤ 3 * Real.pi * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) + 1 := by
  rw [isNormalizedDirichletEigenpair_iff, isDirichletEigenpair_iff] at h
  obtain ⟨⟨hsol, hu0, hu1, hu'0⟩, -, hm1, hroots⟩ := h
  set M : ℝ := ∫ x in Set.Ioo (0 : ℝ) 1, |q x|
  have hκ_pos : 0 < κ := by linarith
  have hM_nn : 0 ≤ M := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  set kZ : ℤ := round (κ / Real.pi); set δ : ℝ := κ - (kZ : ℝ) * Real.pi
  have hδ_half : |δ| ≤ Real.pi / 2 := by
    rw [show δ = (κ / Real.pi - kZ) * Real.pi by dsimp [δ]; field_simp [Real.pi_pos.ne'],
      abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [abs_sub_round (κ / Real.pi), Real.pi_pos]
  have hsin_δ : |Real.sin δ| = |Real.sin κ| := by
    rw [show κ = δ + (kZ : ℝ) * Real.pi by dsimp [δ]; ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have hδ_le : |δ| ≤ Real.pi * M / κ := by
    have h2 := mul_le_mul_of_nonneg_left
      ((Real.mul_abs_le_abs_sin hδ_half).trans (hsin_δ ▸ hsin_k))
      (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    rw [← mul_assoc, show (Real.pi / 2) * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'],
      one_mul] at h2
    exact h2.trans_eq (by ring)
  have hδ_16 : |δ| ≤ Real.pi / 16 :=
    hδ_le.trans ((div_le_div_iff₀ hκ_pos (by norm_num)).mpr (by nlinarith [Real.pi_pos]))
  have hkZ_pos : 1 ≤ kZ :=
    Int.cast_pos.mp (pos_of_mul_pos_left (by linarith [Real.pi_le_four, (abs_le.mp hδ_16).2])
      Real.pi_pos.le)
  set k : ℕ := kZ.toNat
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hδ_k : δ = κ - (k : ℝ) * Real.pi := by
    dsimp [δ]
    rw [show (k : ℝ) = (kZ : ℝ) by dsimp [k]; exact_mod_cast Int.toNat_of_nonneg (by omega)]
  set α : ℝ := u' 0 / κ; have hα_ne : α ≠ 0 := div_ne_zero hu'0 hκ_pos.ne'
  have hMK : 2 * M / κ ≤ 1 / 8 := (div_le_iff₀ hκ_pos).mpr (by linarith)
  have hφ_roots := hasExactRoots_sin_pert (φ := fun x ↦ u x / α) (φ' := fun x ↦ u' x / (κ * α))
    hκ_pos hk1 (hδ_k ▸ hδ_16) (by simp [hu0]) (by simp [hu1]) (hsol.1.div_const α)
    (fun x hx ↦ ((hsol.2.2.2.1 x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).div_const α |>.congr_deriv (by field_simp [hκ_pos.ne', hα_ne]))
    (fun x hx ↦ (div_err_le hα_ne (hu_err x hx)).trans hMK)
    (fun x hx ↦ by simpa only [div_div, mul_comm κ α] using
      (div_err_le hα_ne (hu'_err x hx)).trans hMK)
  have hkm' : k = m := by
    have := SturmLiouville.hasExactRoots_unique
      ((hφ_roots.const_mul hα_ne).congr_of_eqOn fun x _ ↦ mul_div_cancel₀ _ hα_ne) hroots
    omega
  have hdiff_m : |κ - (m : ℝ) * Real.pi| ≤ Real.pi * M / κ := by rw [← hkm', ← hδ_k]; exact hδ_le
  have hm_le : κ + (m : ℝ) * Real.pi ≤ 3 * κ := by
    linarith [(abs_le.mp (hkm' ▸ hδ_k ▸ hδ_16)).1, Real.pi_le_four]
  have hadd_nn : 0 ≤ κ + (m : ℝ) * Real.pi :=
    add_nonneg hκ_pos.le (mul_nonneg (Nat.cast_nonneg m) Real.pi_pos.le)
  refine ⟨hdiff_m, ?_⟩
  rw [hlam, show κ ^ 2 - ((m : ℝ) * Real.pi) ^ 2 =
      (κ - (m : ℝ) * Real.pi) * (κ + (m : ℝ) * Real.pi) by ring, abs_mul, abs_of_nonneg hadd_nn]
  have hb := mul_le_mul hdiff_m hm_le hadd_nn
    (div_nonneg (mul_nonneg Real.pi_pos.le hM_nn) hκ_pos.le)
  rw [show (Real.pi * M / κ) * (3 * κ) = 3 * Real.pi * M by field_simp [hκ_pos.ne']] at hb
  linarith

private lemma tail_sine_sq_sum_le {q : ℝ → ℝ} {lam : ℝ} {u u' : ℝ → ℝ} {m : ℕ}
    (h : IsNormalizedDirichletEigenpair q lam u u' m) (hm1 : 1 ≤ m)
    (hlam : |lam - ((m : ℝ) * Real.pi) ^ 2| ≤ 3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1)
    (hm_sep : 2 * (3 * Real.pi * (∫ x in Ioo (0 : ℝ) 1, |q x|) + 1) ≤ (m : ℝ) * Real.pi ^ 2)
    (hf5 : ∀ r : ℤ, |∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((r : ℝ) * Real.pi * x)| ≤
      4 * (∫ x in Ioo (0 : ℝ) 1, |q x|)) :
    let M := ∫ x in Ioo (0 : ℝ) 1, |q x|
    let S₂ := ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2
    ∑' k : ℕ, (if k + 1 = m then 0 else
      (∫ x in (0 : ℝ)..1, u x * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)) ^ 2) ≤
      (128 * M ^ 2 * S₂ / Real.pi ^ 4) / (m : ℝ) ^ 2 := by
  intro M S₂; rw [isNormalizedDirichletEigenpair_iff] at h
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let f : ℕ → ℝ := fun k ↦ if k + 1 = m then 0 else
    (∫ x in (0 : ℝ)..1, u x * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)) ^ 2
  let g : ℕ → ℝ := fun k ↦ if k + 1 = m then 0 else 1 / ((m : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2
  have hS₂_sum : Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two)).congr
      fun j ↦ by push_cast; rfl
  have hg_sum : Summable g := (summable_nat_add_iff m).mp <| hS₂_sum.congr fun j ↦ by
    dsimp [g]; split_ifs with h0; · omega
    · rw [show (m : ℝ) - ((j + m + 1 : ℕ) : ℝ) = -((j : ℝ) + 1) by push_cast; ring, neg_sq]
  have hfg : ∀ k : ℕ, f k ≤ (64 * M ^ 2 / (Real.pi ^ 4 * (m : ℝ) ^ 2)) * g k := fun k ↦ by
    dsimp [f, g]; split_ifs with hk; · simp
    · set k1 : ℝ := ((k + 1 : ℕ) : ℝ)
      have hden := dirichlet_denominator_lower_bound hlam hm_sep (k := ((k + 1 : ℕ) : ℤ))
        (by omega) (by omega)
      rw [Int.cast_natCast] at hden
      have hm_k_ne : (m : ℝ) - k1 ≠ 0 := fun h0 ↦ hk <| Nat.cast_injective
        (show ((k + 1 : ℕ) : ℝ) = m by dsimp [k1] at h0; linarith)
      have hsq_b : (lam - (k1 * Real.pi) ^ 2) ^ 2 *
          (∫ x in (0 : ℝ)..1, u x * Real.sin (k1 * Real.pi * x)) ^ 2 ≤ (4 * M) ^ 2 := by
        have heq := dirichlet_eigenpair_sin_proj_eq h.1 ((k + 1 : ℕ) : ℤ)
        rw [Int.cast_natCast] at heq; rw [← mul_pow]; dsimp [k1]; rw [heq]
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hf5 _) 2)
      have hden_sq : ((((m : ℝ) - k1) * ((m : ℝ) + k1)) * Real.pi ^ 2 / 2) ^ 2 ≤
          (lam - (k1 * Real.pi) ^ 2) ^ 2 := by
        simpa only [div_pow, mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) hden 2
      have hstep1 : (((m : ℝ) - k1) ^ 2 * (m : ℝ) ^ 2) * Real.pi ^ 4 / 4 ≤
          ((((m : ℝ) - k1) * ((m : ℝ) + k1)) * Real.pi ^ 2 / 2) ^ 2 := by
        rw [show ((((m : ℝ) - k1) * ((m : ℝ) + k1)) * Real.pi ^ 2 / 2) ^ 2 =
          (((m : ℝ) - k1) ^ 2 * ((m : ℝ) + k1) ^ 2) * Real.pi ^ 4 / 4 by ring]
        have hsum_le : (m : ℝ) ^ 2 ≤ ((m : ℝ) + k1) ^ 2 :=
          pow_le_pow_left₀ hm_pos.le (by linarith [show (0 : ℝ) ≤ k1 by positivity]) 2
        gcongr
      have hden_lb :=
        (mul_le_mul_of_nonneg_right (hstep1.trans hden_sq) (sq_nonneg _)).trans hsq_b
      rw [← le_div_iff₀' (by have := sq_pos_of_ne_zero hm_k_ne; positivity)] at hden_lb
      exact hden_lb.trans_eq (by field_simp [hm_pos.ne', Real.pi_ne_zero]; ring)
  have hf_sum : Summable f := Summable.of_nonneg_of_le
    (fun k ↦ by dsimp [f]; split_ifs <;> positivity) hfg (hg_sum.mul_left _)
  have hg_tsum : ∑' k : ℕ, g k ≤ 2 * S₂ := by
    rw [← hg_sum.sum_add_tsum_nat_add m]
    have htail : ∑' j : ℕ, g (j + m) = S₂ := tsum_congr fun j ↦ by
      dsimp [g]; split_ifs with h0; · omega
      · rw [show (m : ℝ) - ((j + m + 1 : ℕ) : ℝ) = -((j : ℝ) + 1) by push_cast; ring, neg_sq]
    have hhead : ∑ k ∈ Finset.range m, g k ≤ S₂ := by
      let rev : ℕ → ℕ := fun k ↦ m - (k + 2)
      have hfin : ∑ k ∈ Finset.range m, g k = ∑ k ∈ Finset.range (m - 1), g k := by
        conv_lhs => rw [(Nat.sub_add_cancel hm1).symm]
        rw [Finset.sum_range_succ, show g (m - 1) = 0 by simp [g, Nat.sub_add_cancel hm1],
          add_zero]
      have hsum_eq : ∑ k ∈ Finset.range (m - 1), g k =
          ∑ k ∈ Finset.range (m - 1), 1 / ((rev k : ℝ) + 1) ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk; dsimp [g]; split_ifs with h0; · omega
          · rw [show (rev k : ℝ) + 1 = (m : ℝ) - ((k + 1 : ℕ) : ℝ) by
              dsimp [rev]; rw [Nat.cast_sub (by omega : k + 2 ≤ m)]; push_cast; ring]
      have hinj : InjOn rev (Finset.range (m - 1)) := fun a ha b hb hab ↦ by
        rw [Finset.coe_range, mem_Iio] at ha hb; dsimp [rev] at hab; omega
      rw [hfin, hsum_eq, ← Finset.sum_image (f := fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) hinj]
      exact hS₂_sum.sum_le_tsum _ fun _ _ ↦ by positivity
    linarith
  exact (tsum_mul_left (f := g) .. ▸ hf_sum.tsum_le_tsum hfg (hg_sum.mul_left _)).trans
    ((mul_le_mul_of_nonneg_left hg_tsum (by positivity)).trans_eq (by ring))

private lemma abs_integral_mul_sin_le {q u : ℝ → ℝ}
    (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume) (hu : ContinuousOn u (Icc 0 1)) {B : ℝ}
    (hB_nn : 0 ≤ B) (huB : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ B) (r : ℤ) :
    |∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((r : ℝ) * Real.pi * x)| ≤
      B * (∫ x in Ioo (0 : ℝ) 1, |q x|) := by
  have hsin_c : Continuous (fun x : ℝ ↦ Real.sin ((r : ℝ) * Real.pi * x)) := by fun_prop
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine abs_integral_le_integral_abs.trans ?_
  have hi1 : IntegrableOn (fun x ↦ |q x * u x * Real.sin ((r : ℝ) * Real.pi * x)|) (Ioo 0 1)
      volume :=
    ((SturmLiouville.integrableOn_mul_continuousOn_Icc (integrableOn_Icc_of_Ioo hq)
      (contOn_mul hu hsin_c.continuousOn)).mono_set Ioo_subset_Icc_self).abs.congr
      (Eventually.of_forall fun x ↦ by dsimp; rw [← mul_assoc (q x)])
  have hmono := setIntegral_mono_on hi1 (hq.abs.mul_const B) measurableSet_Ioo fun x hx ↦ by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (huB x (Ioo_subset_Icc_self hx)) (abs_nonneg _))
      (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  rw [MeasureTheory.integral_mul_const] at hmono; linarith

private lemma unif_sine_approx_of_l2_close {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 1))
    (hL2 : ∫ x in (0 : ℝ)..1, u x ^ 2 = 1) {m : ℕ} (hm1 : 1 ≤ m) {α C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hα_lt : |α| < 2) (hu_lt4 : ∀ x ∈ Icc (0 : ℝ) 1, |u x| < 4)
    (hu_m : ∀ x ∈ Icc (0 : ℝ) 1,
      |u x - α * Real.sin ((m : ℝ) * Real.pi * x)| ≤ C₁ / (m : ℝ)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      |u x - σ * Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi * x)| ≤ 13 * C₁ / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hsin_sq : ∫ x in (0 : ℝ)..1, Real.sin ((m : ℝ) * Real.pi * x) ^ 2 = 1 / 2 := by
    rw [integral_sin_mul_sq_eq _ (mul_ne_zero hm_pos.ne' Real.pi_ne_zero),
      show 2 * ((m : ℝ) * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, zero_div, sub_zero]
  have hi1 := ii_Icc (contOn_sq hu_cont)
  have hi2 : IntervalIntegrable (fun x ↦ α ^ 2 * Real.sin ((m : ℝ) * Real.pi * x) ^ 2)
      volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).const_mul (α ^ 2)
      |>.intervalIntegrable 0 1
  have hint : |1 - α ^ 2 / 2| ≤ 6 * C₁ / (m : ℝ) := by
    rw [show 1 - α ^ 2 / 2 =
        ∫ x in (0 : ℝ)..1, (u x ^ 2 - α ^ 2 * Real.sin ((m : ℝ) * Real.pi * x) ^ 2) by
        rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
          hL2, hsin_sq]; ring, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    simpa using intervalIntegral.integral_mono_on zero_le_one (hi1.sub hi2).norm
      (intervalIntegrable_const (c := 6 * C₁ / (m : ℝ))) fun x hx ↦ by
        rw [Real.norm_eq_abs, show u x ^ 2 - α ^ 2 * Real.sin ((m : ℝ) * Real.pi * x) ^ 2 =
          (u x - α * Real.sin ((m : ℝ) * Real.pi * x)) *
            (u x + α * Real.sin ((m : ℝ) * Real.pi * x)) by ring, abs_mul]
        have hsum : |u x + α * Real.sin ((m : ℝ) * Real.pi * x)| ≤ 6 := by
          have h2 : |α * Real.sin ((m : ℝ) * Real.pi * x)| ≤ 2 :=
            (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _)
              (Real.abs_sin_le_one _)).trans hα_lt.le)
          linarith [abs_add_le (u x) (α * Real.sin ((m : ℝ) * Real.pi * x)), (hu_lt4 x hx).le]
        exact (mul_le_mul (hu_m x hx) hsum (abs_nonneg _)
          (div_nonneg hC₁_nn hm_pos.le)).trans_eq (by ring)
  have hα_sq_diff : |α ^ 2 - 2| ≤ 12 * C₁ / (m : ℝ) := by
    rw [show α ^ 2 - 2 = -(2 * (1 - α ^ 2 / 2)) by ring, abs_neg, abs_mul, abs_of_pos zero_lt_two]
    exact (mul_le_mul_of_nonneg_left hint zero_le_two).trans_eq (by ring)
  have hα_sqrt : |(|α| - Real.sqrt 2)| ≤ 12 * C₁ / (m : ℝ) := by
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hfac : |(|α| - Real.sqrt 2)| * (|α| + Real.sqrt 2) = |α ^ 2 - 2| := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ |α| + Real.sqrt 2), ← abs_mul]
      congr 1; nlinarith [sq_abs α, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith [abs_nonneg α] : 1 ≤ |α| + Real.sqrt 2)
      (abs_nonneg (|α| - Real.sqrt 2))]
  let σ : ℝ := if 0 ≤ α then 1 else -1
  have hσ_disj : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσα : σ * |α| = α := by
    dsimp [σ]; split_ifs with h0; · rw [one_mul, abs_of_nonneg h0]
    · rw [abs_of_neg (not_le.mp h0)]; ring
  refine ⟨σ, hσ_disj, fun x hx ↦ ?_⟩
  have htri := abs_add_le (u x - α * Real.sin ((m : ℝ) * Real.pi * x))
    (σ * (|α| - Real.sqrt 2) * Real.sin ((m : ℝ) * Real.pi * x))
  rw [show (u x - α * Real.sin ((m : ℝ) * Real.pi * x)) +
      σ * (|α| - Real.sqrt 2) * Real.sin ((m : ℝ) * Real.pi * x) =
      u x - σ * Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi * x) by
      linear_combination hσα * Real.sin ((m : ℝ) * Real.pi * x)] at htri
  have h2 : |σ * (|α| - Real.sqrt 2) * Real.sin ((m : ℝ) * Real.pi * x)| ≤ 12 * C₁ / (m : ℝ) := by
    rw [abs_mul, abs_mul, show |σ| = 1 by rcases hσ_disj with hσ | hσ <;> rw [hσ] <;> norm_num,
      one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hα_sqrt
  linarith [hu_m x hx, show C₁ / (m : ℝ) + 12 * C₁ / (m : ℝ) = 13 * C₁ / (m : ℝ) by ring]

private lemma abs_sub_inv_sqrt_two_le {sm C₂ mR : ℝ} (hsq_diff : |sm ^ 2 - 1 / 2| ≤ C₂ / mR ^ 2)
    (hrem5 : Real.sqrt 2 * C₂ / mR ^ 2 ≤ 1 / 5) :
    |(|sm| - 1 / Real.sqrt 2)| ≤ Real.sqrt 2 * C₂ / mR ^ 2 ∧ (1 / 2 : ℝ) ≤ |sm| := by
  have hr2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hfac : |(|sm| - 1 / Real.sqrt 2)| * (|sm| + 1 / Real.sqrt 2) = |sm ^ 2 - 1 / 2| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ |sm| + 1 / Real.sqrt 2), ← abs_mul]
    congr 1; rw [← sq_abs sm]; linear_combination -hr2
  have hmul := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg sm))
    (abs_nonneg (|sm| - 1 / Real.sqrt 2))).trans (hfac.symm ▸ hsq_diff)
  have hsm_s2 : |(|sm| - 1 / Real.sqrt 2)| ≤ Real.sqrt 2 * C₂ / mR ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg 2)
    rw [← mul_assoc, mul_comm (Real.sqrt 2) _, mul_assoc,
      mul_one_div_cancel (Real.sqrt_ne_zero'.mpr zero_lt_two), mul_one] at h1
    exact h1.trans_eq (by ring)
  have h12_ge : (7 / 10 : ℝ) ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    have : (7 / 10 * Real.sqrt 2) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨hsm_s2, by linarith [(abs_le.mp hsm_s2).1]⟩

/-- Uniform high-energy asymptotics for `L²`-normalized Dirichlet eigenpairs (``–
``): `λ_m = (mπ)² + O(1)`, `|u| ≤ 4`, `(f5)`, `(m4)`, `(f6)`, and
`|∫₀¹ u sin(mπx)| → 1 / √2`. -/
theorem dirichlet_eigenpair_asymptotics {q : ℝ → ℝ}
    (hq : IntegrableOn q (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) :
    ∃ m₀ : ℕ, ∃ C > 0, 1 ≤ m₀ ∧
      2 * (3 * Real.pi * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) + 1) ≤ (m₀ : ℝ) * Real.pi ^ 2 ∧
      ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
        IsNormalizedDirichletEigenpair q lam u u' m →
        |lam - ((m : ℝ) * Real.pi) ^ 2| ≤
            3 * Real.pi * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) + 1 ∧
          (∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ 4) ∧
          (∀ r : ℤ, |∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((r : ℝ) * Real.pi * x)| ≤
            4 * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|)) ∧
          (0 < (∫ x in Set.Ioo (0 : ℝ) 1, |q x|) →
            ∀ r : ℤ, |∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((r : ℝ) * Real.pi * x)| <
              4 * (∫ x in Set.Ioo (0 : ℝ) 1, |q x|)) ∧
          (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1,
            |u x - σ * Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi * x)| ≤ C / (m : ℝ)) ∧
          (∫ x in (0 : ℝ)..1, u x * Real.sin ((m : ℝ) * Real.pi * x)) ≠ 0 ∧
          (1 / 2 : ℝ) ≤ |∫ x in (0 : ℝ)..1, u x * Real.sin ((m : ℝ) * Real.pi * x)| ∧
          |(|∫ x in (0 : ℝ)..1, u x * Real.sin ((m : ℝ) * Real.pi * x)| - 1 / Real.sqrt 2)| ≤
            C / (m : ℝ) ^ 2 ∧
          (∑' k : ℕ, (if k + 1 = m then 0 else
            (∫ x in (0 : ℝ)..1, u x * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)) ^ 2)) ≤
            C / (m : ℝ) ^ 2 := by
  set M : ℝ := ∫ x in Ioo (0 : ℝ) 1, |q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  set K : ℝ := max 8 (48 * M); set S₂ : ℝ := ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2
  set C₁ : ℝ := (4 + 2 * Real.pi) * M; set C₂ : ℝ := 128 * M ^ 2 * S₂ / Real.pi ^ 4
  set C : ℝ := max 1 (max (13 * C₁) (max C₂ (Real.sqrt 2 * C₂)))
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  set B_m : ℝ := max (K ^ 2 + 2 * M ^ 2 + M + 1)
    (max (2 * (3 * Real.pi * M + 1)) (Real.pi ^ 2 * max 1 (5 * Real.sqrt 2 * C₂)))
  obtain ⟨m₀_raw, hm₀_raw⟩ := exists_nat_gt (B_m / Real.pi)
  set m₀ : ℕ := max 1 m₀_raw
  have hm₀_1 : 1 ≤ m₀ := le_max_left _ _
  have hm₀_pi : B_m ≤ (m₀ : ℝ) * Real.pi :=
    ((div_lt_iff₀ Real.pi_pos).mp (hm₀_raw.trans_le (by exact_mod_cast le_max_right 1 m₀_raw))).le
  have hm₀_sep : 2 * (3 * Real.pi * M + 1) ≤ (m₀ : ℝ) * Real.pi ^ 2 := by
    have h1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hm₀_pi
    have := mul_le_mul_of_nonneg_left (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi)
      (mul_nonneg (Nat.cast_nonneg m₀) Real.pi_pos.le)
    linarith [show (m₀ : ℝ) * Real.pi * Real.pi = (m₀ : ℝ) * Real.pi ^ 2 by ring]
  refine ⟨m₀, C, lt_of_lt_of_le one_pos (le_max_left _ _), hm₀_1, hm₀_sep,
    fun {m lam u u'} hmm h ↦ ?_⟩
  have hdir := h; rw [isNormalizedDirichletEigenpair_iff, isDirichletEigenpair_iff] at h
  obtain ⟨⟨hsol, -, -, -⟩, hL2, -⟩ := h
  have hm1 : 1 ≤ m := hm₀_1.trans hmm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_Bm : B_m ≤ (m : ℝ) * Real.pi :=
    hm₀_pi.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmm) Real.pi_pos.le)
  obtain ⟨hlam_pos, hK_sqrt⟩ := kappa_large_of_normalized hdir
    (le_trans (by norm_num) (le_max_left _ _)) ((le_max_left _ _).trans hm_Bm)
  set κ : ℝ := Real.sqrt lam
  have hlam_eq : lam = κ ^ 2 := (Real.sq_sqrt hlam_pos.le).symm
  have hκ8 : 8 ≤ κ := (le_max_left 8 (48 * M)).trans hK_sqrt
  have hκM : 48 * M ≤ κ := (le_max_right 8 (48 * M)).trans hK_sqrt
  obtain ⟨hα_lt, hu_2α, hu_err, hu'_err, hsin_k⟩ :=
    variation_bounds_of_large_kappa hdir hκ8 hκM hlam_eq
  obtain ⟨hκ_diff, hlam_as⟩ :=
    root_count_match_of_large_kappa hdir hκ8 hκM hlam_eq hu_err hu'_err hsin_k
  set α : ℝ := u' 0 / κ; have hκ_pos : 0 < κ := by linarith
  have hu_lt4 : ∀ x ∈ Icc (0 : ℝ) 1, |u x| < 4 := fun x hx ↦ by linarith [hu_2α x hx]
  have hf5 : ∀ r : ℤ, |∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((r : ℝ) * Real.pi * x)| ≤ 4 * M :=
    fun r ↦ abs_integral_mul_sin_le hq hsol.1 (by norm_num) (fun x hx ↦ (hu_lt4 x hx).le) r
  have hf5_strict : 0 < M → ∀ r : ℤ,
      |∫ x in (0 : ℝ)..1, q x * u x * Real.sin ((r : ℝ) * Real.pi * x)| < 4 * M := by
    intro hM_pos r
    obtain ⟨x₀, hx₀, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, mem0⟩ hsol.1.abs
    exact (abs_integral_mul_sin_le hq hsol.1 (abs_nonneg _) (fun x hx ↦ hx₀_max hx) r).trans_lt
      (mul_lt_mul_of_pos_right (hu_lt4 x₀ hx₀) hM_pos)
  have hm_le_κ : (m : ℝ) ≤ κ := by
    have hpiM := mul_le_mul_of_nonneg_left (by linarith : 16 * M ≤ κ) Real.pi_pos.le
    have h1 : |κ - (m : ℝ) * Real.pi| ≤ Real.pi / 16 :=
      hκ_diff.trans ((div_le_div_iff₀ hκ_pos (by norm_num)).mpr (by linarith))
    have := mul_le_mul_of_nonneg_left (by linarith [Real.two_le_pi] : (5 / 4 : ℝ) ≤ Real.pi)
      hm_pos.le
    linarith [hm1R, Real.pi_le_four, (abs_le.mp h1).1]
  have hu_m : ∀ x ∈ Icc (0 : ℝ) 1, |u x - α * Real.sin ((m : ℝ) * Real.pi * x)| ≤ C₁ / (m : ℝ) :=
    fun x hx ↦ by
      have h2 : |α * Real.sin (κ * x) - α * Real.sin ((m : ℝ) * Real.pi * x)| ≤
          2 * (Real.pi * M / κ) := by
        rw [← mul_sub, abs_mul]
        have hsin := Real.abs_sin_sub_sin_le (κ * x) ((m : ℝ) * Real.pi * x)
        rw [show κ * x - (m : ℝ) * Real.pi * x = (κ - (m : ℝ) * Real.pi) * x by ring, abs_mul,
          abs_of_nonneg hx.1] at hsin
        exact mul_le_mul hα_lt.le
          (hsin.trans ((mul_le_of_le_one_right (abs_nonneg _) hx.2).trans hκ_diff))
          (abs_nonneg _) zero_le_two
      have hα1 : (2 * M / κ) * |α| ≤ 4 * M / κ :=
        (mul_le_mul_of_nonneg_left hα_lt.le (by positivity)).trans_eq (by ring)
      exact ((abs_sub_le (u x) (α * Real.sin (κ * x)) _).trans
        (add_le_add (hu_err x hx) h2)).trans
        (((add_le_add hα1 le_rfl).trans_eq (by dsimp [C₁]; ring)).trans
          (div_le_div_of_nonneg_left hC₁_nn hm_pos hm_le_κ))
  obtain ⟨σ, hσ_disj, hσ_bound⟩ :=
    unif_sine_approx_of_l2_close hsol.1 hL2 hm1 hC₁_nn hα_lt hu_lt4 hu_m
  have hm4 : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      |u x - σ * Real.sqrt 2 * Real.sin ((m : ℝ) * Real.pi * x)| ≤ C / (m : ℝ) :=
    ⟨σ, hσ_disj, fun x hx ↦ (hσ_bound x hx).trans
      (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hm_pos.le)⟩
  have hm_sep : 2 * (3 * Real.pi * M + 1) ≤ (m : ℝ) * Real.pi ^ 2 :=
    hm₀_sep.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmm) (sq_nonneg _))
  have hf6_raw := tail_sine_sq_sum_le hdir hm1 hlam_as hm_sep hf5
  have hf6 : (∑' k : ℕ, (if k + 1 = m then 0 else
      (∫ x in (0 : ℝ)..1, u x * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)) ^ 2)) ≤
      C / (m : ℝ) ^ 2 := hf6_raw.trans (div_le_div_of_nonneg_right
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (sq_nonneg _))
  set sm : ℝ := ∫ x in (0 : ℝ)..1, u x * Real.sin ((m : ℝ) * Real.pi * x)
  have hpars := hasSum_sine_sq hsol.1; rw [hL2] at hpars
  have hsm_sq_eq : 2 * sm ^ 2 + 2 * (∑' k : ℕ, (if k + 1 = m then 0 else
      (∫ x in (0 : ℝ)..1, u x * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)) ^ 2)) = 1 := by
    let f : ℕ → ℝ := fun k ↦
      (∫ x in (0 : ℝ)..1, u x * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)) ^ 2
    have hsum_f : Summable f :=
      (Summable.mul_left 2⁻¹ hpars.summable).congr fun k ↦ by dsimp [f]; ring
    have hsplit := (summable_of_ne_finset_zero (s := {m - 1})
      (f := fun k ↦ if k = m - 1 then f (m - 1) else 0)
      fun b hb ↦ by simp only [Finset.mem_singleton] at hb; simp [hb]).tsum_add
      (hsum_f.of_nonneg_of_le (g := fun k ↦ if k + 1 = m then 0 else f k)
        (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]))
    rw [tsum_congr (fun k ↦ by
      split_ifs with h1 h2 <;> first | (exfalso; omega) | ((try subst h1); ring) :
      ∀ k : ℕ, (if k = m - 1 then f (m - 1) else 0) + (if k + 1 = m then 0 else f k) = f k),
      tsum_ite_eq] at hsplit
    have h2 : 2 * ∑' k : ℕ, f k = 1 := by rw [← tsum_mul_left]; exact hpars.tsum_eq
    have hfm : f (m - 1) = sm ^ 2 := by dsimp [f, sm]; rw [Nat.sub_add_cancel hm1]
    linarith
  have hsq_diff : |sm ^ 2 - 1 / 2| ≤ C₂ / (m : ℝ) ^ 2 := by
    have htail_nn : 0 ≤ ∑' k : ℕ, (if k + 1 = m then 0 else
        (∫ x in (0 : ℝ)..1, u x * Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)) ^ 2) :=
      tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith [hf6_raw]
  have hrem_5 : Real.sqrt 2 * C₂ / (m : ℝ) ^ 2 ≤ 1 / 5 := by
    have hpi2 := (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg Real.pi)).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans hm_Bm)
    have h0 := le_of_mul_le_mul_right (by linarith [show Real.pi ^ 2 * (5 * Real.sqrt 2 * C₂) =
      (Real.pi * (5 * Real.sqrt 2 * C₂)) * Real.pi by ring] :
      (Real.pi * (5 * Real.sqrt 2 * C₂)) * Real.pi ≤ (m : ℝ) * Real.pi) Real.pi_pos
    have h1 := le_mul_of_one_le_left (by positivity : 0 ≤ 5 * Real.sqrt 2 * C₂)
      (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi)
    have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      simpa only [one_mul, sq] using mul_le_mul_of_nonneg_right hm1R hm_pos.le
    exact (div_le_iff₀ (sq_pos_of_pos hm_pos)).mpr (by linarith)
  obtain ⟨hsm_s2, hsm_half⟩ := abs_sub_inv_sqrt_two_le hsq_diff hrem_5
  have hsm_diff : |(|sm| - 1 / Real.sqrt 2)| ≤ C / (m : ℝ) ^ 2 :=
    hsm_s2.trans (div_le_div_of_nonneg_right
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (sq_nonneg _))
  have hsm_ne : sm ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hsm_half; norm_num at hsm_half
  exact ⟨hlam_as, fun x hx ↦ (hu_lt4 x hx).le, hf5, hf5_strict, hm4, hsm_ne, hsm_half,
    hsm_diff, hf6⟩

end Asymptotics

/-! ### 4. Variational-to-ODE Bridges and Zero-Potential Spectrum -/

section VariationalBridges

/-- Every variational Dirichlet eigenpair `(eigval 0 0 q n, eigvec 0 0 q n)` lifts to a
normalized `(n + 1)`-th Carathéodory Dirichlet eigenpair on `[0, 1]`. -/
theorem eigval_isNormalizedDirichletEigenpair (q : SturmLiouville.IntervalL2 0 1) (n : ℕ) :
    IsNormalizedDirichletEigenpair q (SturmLiouville.eigval zero_lt_one 0 0 q n)
      (fun t ↦ SturmLiouville.energyRepL zero_lt_one 0 0
        (SturmLiouville.eigvec zero_lt_one 0 0 q n) (Set.projIcc 0 1 zero_le_one t))
      (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one
        (SturmLiouville.eigvecWkp zero_lt_one 0 0 q n) (Set.projIcc 0 1 zero_le_one t))
      (n + 1) := by
  rw [isNormalizedDirichletEigenpair_iff, isDirichletEigenpair_iff]
  let ev := SturmLiouville.eigvec zero_lt_one 0 0 q n
  let u : ℝ → ℝ :=
    fun t ↦ SturmLiouville.energyRepL zero_lt_one 0 0 ev (projIcc 0 1 zero_le_one t)
  have hsol := SturmLiouville.isSlOdeSolOn_eigvecWkp zero_lt_one 0 0 q n
  have hu0 : u 0 = 0 := by simpa [u] using SturmLiouville.left_bc_eigvecWkp zero_lt_one 0 0 q n
  have hu1 : u 1 = 0 := by simpa [u] using SturmLiouville.right_bc_eigvecWkp zero_lt_one 0 0 q n
  have hnorm : ‖SturmLiouville.energyValL zero_lt_one 0 0 ev‖ = 1 := by
    rw [← SturmLiouville.eigenBasis_apply]
    exact (SturmLiouville.eigenBasis zero_lt_one 0 0 q).orthonormal.1 n
  have hae := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
    (ev : SturmLiouville.IntervalH1 0 1)
  have hu'0 : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one
      (SturmLiouville.eigvecWkp zero_lt_one 0 0 q n) (projIcc 0 1 zero_le_one 0) ≠ 0 :=
    fun h0 ↦ by
      have hzero := SturmLiouville.eqOn_zero_of_isSlOdeSolOn_left zero_le_one hsol hu0 h0
      have hval0 : SturmLiouville.energyValL zero_lt_one 0 0 ev = 0 := by
        rw [SturmLiouville.energyValL_apply]; apply Lp.ext
        filter_upwards [hae, ae_restrict_mem measurableSet_Ioo,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx hxI hz
        rw [hx, hz, Pi.zero_apply]; exact hzero.1 (Ioo_subset_Icc_self hxI)
      rw [hval0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hL2 : ∫ x in (0 : ℝ)..1, u x ^ 2 = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hint : (∫ x in Ioo (0 : ℝ) 1, u x ^ 2) =
        ⟪SturmLiouville.energyValL zero_lt_one 0 0 ev,
          SturmLiouville.energyValL zero_lt_one 0 0 ev⟫_ℝ := by
      rw [L2.inner_def, SturmLiouville.energyValL_apply]
      refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
      dsimp only; rw [hx, RCLike.inner_apply, RCLike.conj_to_real]
      change (TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (ev : SturmLiouville.IntervalH1 0 1) _) ^ 2 = _; ring
    rw [hint, real_inner_self_eq_norm_sq, hnorm, one_pow]
  exact ⟨⟨hsol, hu0, hu1, hu'0⟩, hL2, Nat.succ_pos n,
    by simpa using SturmLiouville.sturm_oscillation zero_lt_one 0 0 q n⟩

/-- The variational Dirichlet spectrum is contained in the ODE Dirichlet spectrum. -/
theorem dirichletSpectrumL2_subset_dirichletOdeSpectrum (q : SturmLiouville.IntervalL2 0 1) :
    dirichletSpectrumL2 q ⊆ dirichletOdeSpectrum q := fun _ hmem ↦ by
  obtain ⟨n, rfl⟩ := (mem_dirichletSpectrumL2_iff q _).mp hmem
  exact (mem_dirichletOdeSpectrum_iff _ _).mpr ⟨_, _,
    ((isNormalizedDirichletEigenpair_iff _ _ _ _ _).mp
      (eigval_isNormalizedDirichletEigenpair q n)).1⟩

/-- The Carathéodory ODE Dirichlet spectrum on `[0, 1]` coincides with the variational `L²(0, 1)`
Dirichlet spectrum for every `q ∈ L²(0, 1)`. -/
theorem dirichletOdeSpectrum_eq_dirichletSpectrumL2 (q : SturmLiouville.IntervalL2 0 1) :
    dirichletOdeSpectrum q = dirichletSpectrumL2 q := by
  refine Subset.antisymm ?_ (dirichletSpectrumL2_subset_dirichletOdeSpectrum q)
  intro lam hmem; rw [mem_dirichletOdeSpectrum_iff] at hmem; obtain ⟨u, u', hdir⟩ := hmem
  rw [isDirichletEigenpair_iff] at hdir; by_contra hnot; rw [mem_dirichletSpectrumL2_iff] at hnot
  have hsol := hdir.1
  have hu_ac := SturmLiouville.isSlOdeSolOn_ac_u zero_le_one hsol
  have hu'_ac := SturmLiouville.isSlOdeSolOn_ac_u' zero_le_one hsol
  have hortho : ∀ n : ℕ, ∫ x in (0 : ℝ)..1,
      SturmLiouville.energyRepL zero_lt_one 0 0 (SturmLiouville.eigvec zero_lt_one 0 0 q n)
        (projIcc 0 1 zero_le_one x) * u x = 0 := fun n ↦ by
    have hn := eigval_isNormalizedDirichletEigenpair q n
    rw [isNormalizedDirichletEigenpair_iff, isDirichletEigenpair_iff] at hn
    let v : ℝ → ℝ := fun t ↦ SturmLiouville.energyRepL zero_lt_one 0 0
      (SturmLiouville.eigvec zero_lt_one 0 0 q n) (projIcc 0 1 zero_le_one t)
    let v' : ℝ → ℝ := fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one
      (SturmLiouville.eigvecWkp zero_lt_one 0 0 q n) (projIcc 0 1 zero_le_one t)
    have hv_ac := SturmLiouville.isSlOdeSolOn_ac_u zero_le_one hn.1.1
    have hv'_ac := SturmLiouville.isSlOdeSolOn_ac_u' zero_le_one hn.1.1
    have hW_eq :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one ((SturmLiouville.integrableOn_mul_continuousOn_Icc hn.1.1.1.integrableOn_Icc
          hsol.1).const_mul (SturmLiouville.eigval zero_lt_one 0 0 q n - lam))).mp
        ⟨(hv_ac.1.mul hu'_ac.1).sub (hv'_ac.1.mul hu_ac.1), by
          filter_upwards [hv_ac.2, hv'_ac.2, hu_ac.2, hu'_ac.2] with t hdv hdv' hdu hdu'
          exact ((hdv.mul hdu').sub (hdv'.mul hdu)).congr_deriv (by ring)⟩ 1 mem1
    change v 1 * u' 1 - v' 1 * u 1 = v 0 * u' 0 - v' 0 * u 0 + _ at hW_eq
    rw [show v 0 * u' 0 - v' 0 * u 0 = 0 by rw [show v 0 = 0 from hn.1.2.1, hdir.2.1]; ring,
      show v 1 * u' 1 - v' 1 * u 1 = 0 by rw [show v 1 = 0 from hn.1.2.2.1, hdir.2.2.1]; ring,
      zero_add, intervalIntegral.integral_const_mul] at hW_eq
    exact (mul_eq_zero.mp hW_eq.symm).resolve_left (sub_ne_zero.mpr fun heq ↦ hnot ⟨n, heq⟩)
  have := Real.isFiniteMeasure_restrict_Ioo 0 1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsol.1
  have hu_mem : MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) := MemLp.of_bound
    ((hsol.1.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) (max M 0)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      (hM x (Ioo_subset_Icc_self hx)).trans (le_max_left M 0))
  have huLp0 : hu_mem.toLp u = 0 := by
    apply (SturmLiouville.eigenBasis zero_lt_one 0 0 q).repr.injective; ext n
    let ev := SturmLiouville.eigvec zero_lt_one 0 0 q n
    rw [(SturmLiouville.eigenBasis zero_lt_one 0 0 q).repr_apply_apply _ n, map_zero,
      L2.inner_def, SturmLiouville.eigenBasis_apply, SturmLiouville.energyValL_apply]
    have hint : (∫ x in Ioo (0 : ℝ) 1,
          ⟪TauCeti.W1p.value (ev : SturmLiouville.IntervalH1 0 1) x, (hu_mem.toLp u) x⟫_ℝ) =
        ∫ x in (0 : ℝ)..1,
          SturmLiouville.energyRepL zero_lt_one 0 0 ev (projIcc 0 1 zero_le_one x) * u x := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
        (ev : SturmLiouville.IntervalH1 0 1), hu_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, SturmLiouville.energyRepL_apply, RCLike.inner_apply, RCLike.conj_to_real,
        mul_comm]
    rw [hint, hortho n]; simp
  have huae : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
    hu_mem.coeFn_toLp.symm.trans (by rw [huLp0]; exact Lp.coeFn_zero _ _ _)
  have huIcc : EqOn u 0 (Icc 0 1) :=
    (Measure.eqOn_open_of_ae_eq huae isOpen_Ioo (hsol.1.mono Ioo_subset_Icc_self)
      continuousOn_const).of_subset_closure hsol.1 continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  have hux := uniqueDiffOn_Icc zero_lt_one 0 mem0
  exact hdir.2.2.2 <| ((hsol.2.2.2.1 0 mem0).derivWithin hux).symm.trans
    (((hasDerivWithinAt_const 0 (Icc (0 : ℝ) 1) (0 : ℝ)).congr_of_eventuallyEq
      (eventuallyEq_nhdsWithin_of_eqOn huIcc) hdir.2.1).derivWithin hux)

private lemma hasExactRoots_sin_unit (n : ℕ) :
    SturmLiouville.HasExactRoots (fun x ↦ Real.sin (((n : ℝ) + 1) * Real.pi * x)) 0 1 n := by
  let g : ℕ → ℝ := fun j ↦ (j : ℝ) / ((n : ℝ) + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ Nat.cast_injective <| by
    have := congr_arg (· * ((n : ℝ) + 1)) h; dsimp [g] at this; field_simp [hn_pos.ne'] at this
    exact this
  refine ⟨(Finset.Ico 1 (n + 1)).image g, ?_, ?_⟩
  · ext x; simp only [Finset.coe_image, Finset.coe_Ico, mem_image, mem_Ico, mem_ofPred_eq,
      mem_Ioo]
    constructor
    · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩
      have hjn' : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hjn
      refine ⟨⟨by positivity, (div_lt_one hn_pos).mpr (by linarith)⟩, ?_⟩
      rw [show ((n : ℝ) + 1) * Real.pi * g j = (j : ℝ) * Real.pi by
        dsimp [g]; field_simp [hn_pos.ne'], Real.sin_nat_mul_pi j]
    · rintro ⟨⟨hx0, hx1⟩, hsin⟩; obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hk_pos : (0 : ℤ) < k := Int.cast_pos.mp
        (pos_of_mul_pos_left (by rw [hk]; positivity) Real.pi_pos.le)
      have hk_lt : k < (n : ℤ) + 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (hk ▸ (mul_lt_mul_of_pos_left hx1 (by positivity)).trans_eq (mul_one _)) Real.pi_pos.le
      refine ⟨k.toNat, ⟨by omega, by omega⟩, ?_⟩
      dsimp [g]; rw [show (k.toNat : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg hk_pos.le]
      exact (eq_div_of_mul_eq hn_pos.ne' (mul_right_cancel₀ Real.pi_pos.ne'
        (by linarith [hk] : x * ((n : ℝ) + 1) * Real.pi = (k : ℝ) * Real.pi))).symm
  · rw [Finset.card_image_of_injective _ hg_inj, Nat.card_Ico]; omega

/-- Exact zero-potential Dirichlet eigenvalues on `(0, 1)`:
`SturmLiouville.eigval zero_lt_one 0 0 0 n = ((n + 1) π)²`. -/
theorem dirichlet_eigval_zero_potential_unit (n : ℕ) :
    SturmLiouville.eigval zero_lt_one 0 0 (0 : SturmLiouville.IntervalL2 0 1) n =
      (((n : ℝ) + 1) * Real.pi) ^ 2 := by
  let q0 : SturmLiouville.IntervalL2 0 1 := 0
  let a : ℝ := ((n : ℝ) + 1) * Real.pi
  let f : ℝ → ℝ := fun x ↦ Real.sin (a * x); let f' : ℝ → ℝ := fun x ↦ a * Real.cos (a * x)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have h0_int : IntegrableOn q0 (Ioo (0 : ℝ) 1) volume := by
    have := Real.isFiniteMeasure_restrict_Ioo 0 1; exact (Lp.memLp q0).integrable one_le_two
  have hf'_int : ∀ t ∈ Icc (0 : ℝ) 1, f' t - f' 0 =
      ∫ s in (0 : ℝ)..t, (q0 s - a ^ 2) * f s := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
      (((Real.hasDerivAt_cos (a * x)).comp x ((hasDerivAt_id x).const_mul a)).const_mul
        a).congr_deriv (by dsimp [f]; ring))
      (((by fun_prop : Continuous f).const_mul (-(a ^ 2))).intervalIntegrable 0 t)
    have h0ae : (q0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 1)] 0 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
    have hcongr : (∫ s in (0 : ℝ)..t, -(a ^ 2) * f s) =
        ∫ s in (0 : ℝ)..t, (q0 s - a ^ 2) * f s := by
      refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le ht.1]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h0ae] with s hs hst
      rw [hs ⟨hst.1, hst.2.trans ht.2⟩, Pi.zero_apply, zero_sub]
    change ∫ s in (0 : ℝ)..t, -(a ^ 2) * f s = f' t - f' 0 at hftc; linarith
  have hf1 : f 1 = 0 := by
    dsimp [f, a]; rw [mul_one, show ((n : ℝ) + 1) * Real.pi = ((n + 1 : ℕ) : ℝ) * Real.pi by
      push_cast; ring]; exact Real.sin_nat_mul_pi (n + 1)
  have hpair : IsDirichletEigenpair q0 (a ^ 2) f f' :=
    (isDirichletEigenpair_iff _ _ _ _).mpr
      ⟨⟨(by fun_prop : Continuous f).continuousOn, (by fun_prop : Continuous f').continuousOn,
        h0_int, fun t _ ↦ (((Real.hasDerivAt_sin (a * t)).comp t
          ((hasDerivAt_id t).const_mul a)).congr_deriv (by dsimp [f']; ring)).hasDerivWithinAt,
        hf'_int⟩, by simp [f], hf1, by simp [f', ha_pos.ne']⟩
  have hmem : a ^ 2 ∈ dirichletSpectrumL2 q0 := by
    rw [← dirichletOdeSpectrum_eq_dirichletSpectrumL2, mem_dirichletOdeSpectrum_iff]
    exact ⟨f, f', hpair⟩
  rw [mem_dirichletSpectrumL2_iff] at hmem; obtain ⟨m, hm⟩ := hmem
  have hm_norm := eigval_isNormalizedDirichletEigenpair q0 m
  rw [isNormalizedDirichletEigenpair_iff, isDirichletEigenpair_iff] at hm_norm
  rw [isDirichletEigenpair_iff] at hpair
  have hbc := hm_norm.1.2.1; rw [projIcc_of_mem zero_le_one mem0] at hbc
  obtain ⟨c, hc, -⟩ := SturmLiouville.eq_smul_of_isSlOdeSolOn_leftBC (α := (0 : ℝ)) zero_lt_one
    hpair.1 (hm ▸ hm_norm.1.1) (by simp [f])
    (by simpa [SturmLiouville.energyRepL_apply] using hbc)
    (by rw [hm_norm.1.2.1, zero_pow two_ne_zero, zero_add]; exact pow_ne_zero 2 hm_norm.1.2.2.2)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hpt := hc (x := 1 / (2 * ((n : ℝ) + 1)))
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    have hsin1 : f (1 / (2 * ((n : ℝ) + 1))) = 1 := by
      dsimp [f, a]; rw [show ((n : ℝ) + 1) * Real.pi * (1 / (2 * ((n : ℝ) + 1))) = Real.pi / 2
        by field_simp [show (n : ℝ) + 1 ≠ 0 by positivity], Real.sin_pi_div_two]
    dsimp only at hpt; rw [hc0, zero_mul] at hpt; linarith
  have hroots_f : SturmLiouville.HasExactRoots f 0 1 m :=
    (hm_norm.2.2.2.const_mul hc_ne).congr_of_eqOn fun x hx ↦ (hc (Ioo_subset_Icc_self hx)).symm
  have hmn : m = n := by
    have := SturmLiouville.hasExactRoots_unique hroots_f (hasExactRoots_sin_unit n); omega
  rwa [hmn] at hm

end VariationalBridges

end Papers.arxiv_2110_02546

end

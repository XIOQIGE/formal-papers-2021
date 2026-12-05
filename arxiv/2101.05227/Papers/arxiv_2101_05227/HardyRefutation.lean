module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Hausdorff Operators on Some
   Spaces of Holomorphic Functions on the Unit Disc", arXiv:2101.05227,
   https://arxiv.org/abs/2101.05227. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import TauCeti.Analysis.Contour.Residue.Basic
public import Papers.arxiv_2101_05227.Defs
public import Papers.arxiv_2101_05227.HardyCorollary
public import Papers.arxiv_2101_05227.HardyCounterexample
public import Papers.arxiv_2101_05227.HardyEq4

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

import all Papers.arxiv_2101_05227.Defs

/-!
# Refutation of Theorem 3(2) for Disc Hausdorff Operators on $H^p(\mathbb{D})$ ($0 < p < 1$)

This module proves a refutation of the sufficiency direction of Theorem 3(2) from Section
2.3 of A. R. Mirotin, *Hausdorff Operators on Some Spaces of Holomorphic Functions on the Unit Disc*
(`arXiv:2101.05227`, `main.tex:314-321`) under all standing and local hypotheses (`propext`,
`Classical.choice`, `Quot.sound` only), using the equation (4) residue and kernel identities
in `Papers/arxiv-2101.05227/HardyEq4.lean`.

Specifically, for the atomic measure `muCounterexample` with $p = 1/2$ and $K \equiv 1$, all
standing hypotheses hold (`theorem3_2_counterexample_nonvacuous`, including
`muCounterexample {0} = 0`), every $g \in \widetilde{\Lambda}_{1/2}$ realizes the moment sequence
(4) as the Fourier coefficients of an explicit series $h \in \widetilde{\Lambda}_{1/2}$
(`theorem3_2_eq4_holds_for_counterexample`), while `IsBoundedHausdorffOnHardy (1 / 2)
(fun _ ↦ 1) muCounterexample` fails (`not_isBoundedHausdorffOnHardy_muCounterexample`), refuting
`not_theorem3_2_iff`.

## Main declarations

* `Papers.«arxiv-2101.05227».theorem3_2_counterexample_nonvacuous`: non-vacuity of all standing
  hypotheses of Theorem 3(2) for $p = 1/2$, $K = 1$, and $\mu = \mathrm{muCounterexample}$.
* `Papers.«arxiv-2101.05227».theorem3_2_eq4_holds_for_counterexample`: every
  $g \in \widetilde{\Lambda}_{1/2}$ satisfies condition (4) for `muCounterexample`.
* `Papers.«arxiv-2101.05227».exists_counterexample_theorem3_2_sufficiency` and
  `Papers.«arxiv-2101.05227».not_theorem3_2_iff`: direct witness and refutation of Theorem 3(2).

## Source correspondence

* `main.tex` (`arXiv:2101.05227`):
  - Theorem 3(2) eq. (4) (`main.tex:314-321`): `theorem3_2_counterexample_nonvacuous`,
    `theorem3_2_eq4_holds_for_counterexample`, `exists_counterexample_theorem3_2_sufficiency`,
    `not_theorem3_2_iff`.
-/

public section

namespace Papers.arxiv_2101_05227

open Complex MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-! ### Zygmund helpers and divided difference $\tilde{g}$ -/

private lemma diskDualLipschitzClass_half_iff {g : ℂ → ℂ} :
    g ∈ diskDualLipschitzClass (1 / 2) ↔
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
      ContinuousOn g (closedBall (0 : ℂ) 1) ∧
      IsPeriodicZygmund (fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))) := by
  have hm : Int.toNat ⌊1 / (1 / 2 : ℝ)⌋ = 2 := by
    have hfl : (⌊(1 / (1 / 2 : ℝ))⌋ : ℤ) = 2 := by norm_num
    rw [hfl]; rfl
  have hcond : 1 / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) ∧ 2 ≤ 2 := by norm_num
  have hzero : ((2 : ℕ) : WithTop ℕ∞) - 2 = (0 : ℕ) := rfl
  constructor
  · intro hg
    obtain ⟨hg_diff, hg_cont, hg_bdry⟩ := hg
    dsimp only at hg_bdry
    rw [hm, ite_eq_left_iff.mpr fun h ↦ absurd hcond h, tsub_self, iteratedDeriv_zero, hzero]
      at hg_bdry
    exact ⟨hg_diff, hg_cont, hg_bdry.2⟩
  · rintro ⟨hg_diff, hg_cont, hg_zyg⟩
    refine ⟨hg_diff, hg_cont, ?_⟩
    dsimp only
    rw [hm, ite_eq_left_iff.mpr fun h ↦ absurd hcond h, tsub_self, iteratedDeriv_zero, hzero]
    exact ⟨contDiff_zero.mpr hg_zyg.1, hg_zyg⟩

private noncomputable def cSecondDiff (φ : ℝ → ℂ) (x h : ℝ) : ℂ :=
  φ (x + h) - 2 * φ x + φ (x - h)

private lemma cSecondDiff_re (φ : ℝ → ℂ) (x h : ℝ) :
    (cSecondDiff φ x h).re = Real.secondDiff (fun t ↦ (φ t).re) x h := by
  simp only [cSecondDiff, Real.secondDiff_apply, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring

private lemma cSecondDiff_im (φ : ℝ → ℂ) (x h : ℝ) :
    (cSecondDiff φ x h).im = Real.secondDiff (fun t ↦ (φ t).im) x h := by
  simp only [cSecondDiff, Real.secondDiff_apply, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
  ring

private lemma isZygmundWith_re_of_isPeriodicZygmund {φ : ℝ → ℂ} {A : ℝ}
    (hcont : Continuous φ) (hA0 : 0 ≤ A)
    (hA : ∀ x h : ℝ, 0 < h → ‖cSecondDiff φ x h‖ ≤ A * h) :
    Real.IsZygmundWith A (fun t ↦ (φ t).re) := by
  refine Real.isZygmundWith_iff.mpr ⟨Complex.continuous_re.comp hcont, hA0, fun x h hh ↦ ?_⟩
  rw [← cSecondDiff_re]
  exact (Complex.abs_re_le_norm _).trans (hA x h hh)

private lemma isZygmundWith_im_of_isPeriodicZygmund {φ : ℝ → ℂ} {A : ℝ}
    (hcont : Continuous φ) (hA0 : 0 ≤ A)
    (hA : ∀ x h : ℝ, 0 < h → ‖cSecondDiff φ x h‖ ≤ A * h) :
    Real.IsZygmundWith A (fun t ↦ (φ t).im) := by
  refine Real.isZygmundWith_iff.mpr ⟨Complex.continuous_im.comp hcont, hA0, fun x h hh ↦ ?_⟩
  rw [← cSecondDiff_im]
  exact (Complex.abs_im_le_norm _).trans (hA x h hh)

private lemma norm_sub_le_of_isPeriodicZygmund_of_bounded {u : ℝ → ℂ} {A B : ℝ}
    (hu_cont : Continuous u) (hA0 : 0 ≤ A)
    (hA : ∀ x h : ℝ, 0 < h → ‖cSecondDiff u x h‖ ≤ A * h)
    (hB0 : 0 ≤ B) (hB : ∀ t : ℝ, ‖u t‖ ≤ B) (x : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    ‖u (x + h) - u x‖ ≤ 8 * (B + A) := by
  have hre : Real.IsZygmundWith A (fun t ↦ (u t).re) :=
    isZygmundWith_re_of_isPeriodicZygmund hu_cont hA0 hA
  have him : Real.IsZygmundWith A (fun t ↦ (u t).im) :=
    isZygmundWith_im_of_isPeriodicZygmund hu_cont hA0 hA
  have hre_bd : ∀ t, |(u t).re| ≤ B := fun t ↦ (Complex.abs_re_le_norm _).trans (hB t)
  have him_bd : ∀ t, |(u t).im| ≤ B := fun t ↦ (Complex.abs_im_le_norm _).trans (hB t)
  have hh_pos : 0 < |h| := by rwa [abs_of_pos hh0]
  have hh_le : |h| ≤ 1 / 2 := by rwa [abs_of_pos hh0]
  have h1 := Real.abs_sub_le_of_isZygmundWith_of_bounded hre hB0 hre_bd x hh_pos hh_le
  have h2 := Real.abs_sub_le_of_isZygmundWith_of_bounded him hB0 him_bd x hh_pos hh_le
  have hlog : h * (1 + Real.log (1 / h)) ≤ 1 := by
    have hle := mul_le_mul_of_nonneg_left
      (show 1 + Real.log (1 / h) ≤ 1 / h by
        linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hh0)]) hh0.le
    rwa [mul_one_div_cancel hh0.ne'] at hle
  rw [abs_of_pos hh0] at h1 h2
  have h1' : |(u (x + h) - u x).re| ≤ 4 * (B + A) := by
    rw [Complex.sub_re]
    calc
      |(u (x + h)).re - (u x).re| ≤ 4 * h * (1 + Real.log (1 / h)) * (B + A) := h1
      _ = 4 * (h * (1 + Real.log (1 / h))) * (B + A) := by ring
      _ ≤ 4 * 1 * (B + A) := by gcongr
      _ = 4 * (B + A) := by ring
  have h2' : |(u (x + h) - u x).im| ≤ 4 * (B + A) := by
    rw [Complex.sub_im]
    calc
      |(u (x + h)).im - (u x).im| ≤ 4 * h * (1 + Real.log (1 / h)) * (B + A) := h2
      _ = 4 * (h * (1 + Real.log (1 / h))) * (B + A) := by ring
      _ ≤ 4 * 1 * (B + A) := by gcongr
      _ = 4 * (B + A) := by ring
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private lemma norm_sub_neg_le_of_isPeriodicZygmund_of_bounded {u : ℝ → ℂ} {A B : ℝ}
    (hu_cont : Continuous u) (hA0 : 0 ≤ A)
    (hA : ∀ x h : ℝ, 0 < h → ‖cSecondDiff u x h‖ ≤ A * h)
    (hB0 : 0 ≤ B) (hB : ∀ t : ℝ, ‖u t‖ ≤ B) (x : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    ‖u (x - h) - u x‖ ≤ 8 * (B + A) := by
  let v : ℝ → ℂ := fun t ↦ u (-t)
  have hv_cont : Continuous v := hu_cont.comp continuous_neg
  have hv_bd : ∀ t, ‖v t‖ ≤ B := fun t ↦ hB (-t)
  have hv_A : ∀ y s : ℝ, 0 < s → ‖cSecondDiff v y s‖ ≤ A * s := fun y s hs ↦ by
    have hrew : cSecondDiff v y s = cSecondDiff u (-y) s := by
      simp only [cSecondDiff, v, neg_add, ← sub_eq_add_neg, neg_sub']
      ring
    rw [hrew]
    exact hA (-y) s hs
  have key := norm_sub_le_of_isPeriodicZygmund_of_bounded hv_cont hA0 hv_A hB0 hv_bd (-x) hh0 hh1
  have hrew : (-x + h : ℝ) = -(x - h) := by ring
  dsimp only [v] at key
  rwa [hrew, neg_neg, neg_neg] at key

private lemma norm_cSecondDiff_le_of_contDiff_two {φ : ℝ → ℂ} {C₂ : ℝ} (hφ : ContDiff ℝ 2 φ)
    (hC₂ : ∀ t, ‖deriv (deriv φ) t‖ ≤ C₂) (x h : ℝ) :
    ‖cSecondDiff φ x h‖ ≤ 2 * C₂ * h ^ 2 := by
  have hre : ContDiff ℝ 2 (fun t ↦ (φ t).re) := Complex.reCLM.contDiff.comp hφ
  have him : ContDiff ℝ 2 (fun t ↦ (φ t).im) := Complex.imCLM.contDiff.comp hφ
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) φ from hφ)).2.2
  have hd1_diff : Differentiable ℝ (deriv φ) := hd1.differentiable (by norm_num)
  have hd_re : ∀ t, deriv (fun s ↦ (φ s).re) t = (deriv φ t).re := fun t ↦ by
    have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφ1 t).hasDerivAt).deriv
    simpa [Function.comp_def] using h1
  have hd_im : ∀ t, deriv (fun s ↦ (φ s).im) t = (deriv φ t).im := fun t ↦ by
    have h1 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hφ1 t).hasDerivAt).deriv
    simpa [Function.comp_def] using h1
  have hdd_re : ∀ t, |deriv (deriv (fun s ↦ (φ s).re)) t| ≤ C₂ := fun t ↦ by
    rw [show deriv (fun s ↦ (φ s).re) = fun s ↦ (deriv φ s).re from funext hd_re]
    have hdrv : deriv (fun s ↦ (deriv φ s).re) t = (deriv (deriv φ) t).re := by
      have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd1_diff t).hasDerivAt).deriv
      simpa [Function.comp_def] using h1
    rw [hdrv]
    exact (Complex.abs_re_le_norm _).trans (hC₂ t)
  have hdd_im : ∀ t, |deriv (deriv (fun s ↦ (φ s).im)) t| ≤ C₂ := fun t ↦ by
    rw [show deriv (fun s ↦ (φ s).im) = fun s ↦ (deriv φ s).im from funext hd_im]
    have hdrv : deriv (fun s ↦ (deriv φ s).im) t = (deriv (deriv φ) t).im := by
      have h1 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd1_diff t).hasDerivAt).deriv
      simpa [Function.comp_def] using h1
    rw [hdrv]
    exact (Complex.abs_im_le_norm _).trans (hC₂ t)
  have h1 := Real.abs_secondDiff_le_of_contDiff_two hre hdd_re x h
  have h2 := Real.abs_secondDiff_le_of_contDiff_two him hdd_im x h
  rw [← cSecondDiff_re] at h1
  rw [← cSecondDiff_im] at h2
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private lemma cSecondDiff_mul_bound {φ u : ℝ → ℂ} {C₀ C₁ C₂ B A : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hC₀ : ∀ t, ‖φ t‖ ≤ C₀) (hC₁ : ∀ t, ‖deriv φ t‖ ≤ C₁)
    (hC₂ : ∀ t, ‖deriv (deriv φ) t‖ ≤ C₂)
    (hu_cont : Continuous u) (hA0 : 0 ≤ A) (hA : ∀ x h : ℝ, 0 < h → ‖cSecondDiff u x h‖ ≤ A * h)
    (hB0 : 0 ≤ B) (hB : ∀ t, ‖u t‖ ≤ B) (x h : ℝ) (hh : 0 < h) :
    ‖cSecondDiff (fun t ↦ φ t * u t) x h‖ ≤ (8 * C₀ + 16 * C₁ + 2 * C₂) * (B + A) * h := by
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have hC₂_nn : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  by_cases hh1 : h ≤ 1 / 2
  · have hsplit : cSecondDiff (fun t ↦ φ t * u t) x h =
        φ x * cSecondDiff u x h + (φ (x + h) - φ x) * (u (x + h) - u x) +
          (φ (x - h) - φ x) * (u (x - h) - u x) + u x * cSecondDiff φ x h := by
      simp only [cSecondDiff]; ring
    have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hφ_lip : ∀ a b : ℝ, ‖φ b - φ a‖ ≤ C₁ * |b - a| := fun a b ↦
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hφ_diff.differentiableAt)
        (fun t _ ↦ hC₁ t) (mem_univ a) (mem_univ b)
    have ht1 : ‖φ x * cSecondDiff u x h‖ ≤ C₀ * A * h := by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hC₀ x) (hA x h hh) (norm_nonneg _) hC₀_nn
    have ht2 : ‖(φ (x + h) - φ x) * (u (x + h) - u x)‖ ≤ 8 * C₁ * (B + A) * h := by
      rw [norm_mul]
      have hφp : ‖φ (x + h) - φ x‖ ≤ C₁ * h := by
        simpa [add_sub_cancel_left, abs_of_pos hh] using hφ_lip x (x + h)
      have hup := norm_sub_le_of_isPeriodicZygmund_of_bounded hu_cont hA0 hA hB0 hB x hh hh1
      calc
        ‖φ (x + h) - φ x‖ * ‖u (x + h) - u x‖ ≤ (C₁ * h) * (8 * (B + A)) :=
          mul_le_mul hφp hup (norm_nonneg _) (mul_nonneg hC₁_nn hh.le)
        _ = 8 * C₁ * (B + A) * h := by ring
    have ht3 : ‖(φ (x - h) - φ x) * (u (x - h) - u x)‖ ≤ 8 * C₁ * (B + A) * h := by
      rw [norm_mul]
      have hφm : ‖φ (x - h) - φ x‖ ≤ C₁ * h := by
        simpa [sub_sub_cancel_left, abs_neg, abs_of_pos hh] using hφ_lip x (x - h)
      have hum := norm_sub_neg_le_of_isPeriodicZygmund_of_bounded hu_cont hA0 hA hB0 hB x hh hh1
      calc
        ‖φ (x - h) - φ x‖ * ‖u (x - h) - u x‖ ≤ (C₁ * h) * (8 * (B + A)) :=
          mul_le_mul hφm hum (norm_nonneg _) (mul_nonneg hC₁_nn hh.le)
        _ = 8 * C₁ * (B + A) * h := by ring
    have ht4 : ‖u x * cSecondDiff φ x h‖ ≤ 2 * C₂ * B * h := by
      rw [norm_mul]
      have hφ2 : ‖cSecondDiff φ x h‖ ≤ 2 * C₂ * h := by
        calc
          ‖cSecondDiff φ x h‖ ≤ 2 * C₂ * h ^ 2 := norm_cSecondDiff_le_of_contDiff_two hφ hC₂ x h
          _ ≤ 2 * C₂ * h := by nlinarith [show h ^ 2 ≤ h by nlinarith]
      calc
        ‖u x‖ * ‖cSecondDiff φ x h‖ ≤ B * (2 * C₂ * h) :=
          mul_le_mul (hB x) hφ2 (norm_nonneg _) hB0
        _ = 2 * C₂ * B * h := by ring
    rw [hsplit]
    have htri :
        ‖φ x * cSecondDiff u x h + (φ (x + h) - φ x) * (u (x + h) - u x) +
          (φ (x - h) - φ x) * (u (x - h) - u x) + u x * cSecondDiff φ x h‖ ≤
          ‖φ x * cSecondDiff u x h‖ + ‖(φ (x + h) - φ x) * (u (x + h) - u x)‖ +
            ‖(φ (x - h) - φ x) * (u (x - h) - u x)‖ + ‖u x * cSecondDiff φ x h‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    nlinarith [mul_nonneg hC₀_nn hh.le, mul_nonneg hC₂_nn hh.le]
  · push Not at hh1
    have h4 : ‖cSecondDiff (fun t ↦ φ t * u t) x h‖ ≤ 4 * (C₀ * B) := by
      have hbd : ∀ t, ‖φ t * u t‖ ≤ C₀ * B := fun t ↦ by
        rw [norm_mul]
        exact mul_le_mul (hC₀ t) (hB t) (norm_nonneg _) hC₀_nn
      have h1 := norm_add_le (φ (x + h) * u (x + h) - 2 * (φ x * u x)) (φ (x - h) * u (x - h))
      have h2 := norm_sub_le (φ (x + h) * u (x + h)) (2 * (φ x * u x))
      have h2m : ‖(2 : ℂ) * (φ x * u x)‖ = 2 * ‖φ x * u x‖ := by simp
      dsimp only [cSecondDiff]
      linarith [hbd (x + h), hbd (x - h), hbd x]
    have h4_8 : 4 * (C₀ * B) ≤ 8 * C₀ * B * h := by nlinarith [mul_nonneg hC₀_nn hB0]
    nlinarith [mul_nonneg (mul_nonneg hC₁_nn (add_nonneg hB0 hA0)) hh.le,
      mul_nonneg (mul_nonneg hC₂_nn (add_nonneg hB0 hA0)) hh.le,
      mul_nonneg (mul_nonneg hC₀_nn hA0) hh.le]

/-- Divided difference $\tilde{g}(z) = (g(z) - g(0))/z$ for $z \ne 0$ and $g'(0)$ at $z = 0$,
realized as `dslope g 0`. -/
private noncomputable def tildeG (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  dslope g 0 z

private lemma tildeG_eq_div {g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    tildeG g z = (g z - g 0) / z := by
  simp only [tildeG, dslope_of_ne g hz, slope, sub_zero, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]

private lemma tildeG_differentiableOn {g : ℂ → ℂ} (hg : g ∈ diskDualLipschitzClass (1 / 2)) :
    DifferentiableOn ℂ (tildeG g) (ball (0 : ℂ) 1) := by
  obtain ⟨hg_diff, -, -⟩ := diskDualLipschitzClass_half_iff.mp hg
  exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
    hg_diff

private lemma tildeG_continuousOn {g : ℂ → ℂ} (hg : g ∈ diskDualLipschitzClass (1 / 2)) :
    ContinuousOn (tildeG g) (closedBall (0 : ℂ) 1) := by
  obtain ⟨hg_diff, hg_cont, -⟩ := diskDualLipschitzClass_half_iff.mp hg
  have hd0 : DifferentiableAt ℂ g 0 :=
    hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  exact (continuousOn_dslope (closedBall_mem_nhds 0 zero_lt_one)).mpr ⟨hg_cont, hd0⟩

private lemma tildeG_isPeriodicZygmund {g : ℂ → ℂ} (hg : g ∈ diskDualLipschitzClass (1 / 2)) :
    IsPeriodicZygmund (fun θ : ℝ ↦ tildeG g (Complex.exp (Complex.I * (θ : ℂ)))) := by
  obtain ⟨-, hg_cont, hg_zyg⟩ := diskDualLipschitzClass_half_iff.mp hg
  obtain ⟨hg_bcont, A₀, hA₀⟩ := hg_zyg
  let A : ℝ := max A₀ 0
  have hA0 : 0 ≤ A := le_max_right _ _
  have hA : ∀ x h : ℝ, 0 < h →
      ‖g (Complex.exp (Complex.I * ((x + h : ℝ) : ℂ))) -
        2 * g (Complex.exp (Complex.I * (x : ℂ))) +
        g (Complex.exp (Complex.I * ((x - h : ℝ) : ℂ)))‖ ≤ A * h := fun x h hh ↦
    (hA₀ x h hh).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)
  have hcomp_cont : Continuous (fun θ : ℝ ↦ tildeG g (Complex.exp (Complex.I * (θ : ℂ)))) :=
    (tildeG_continuousOn hg).comp_continuous
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      fun θ ↦ by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal]
  obtain ⟨B₀, hB₀⟩ := isCompact_closedBall (0 : ℂ) 1 |>.exists_bound_of_continuousOn hg_cont
  let B : ℝ := max B₀ 0 + ‖g 0‖
  have hB0 : 0 ≤ B := add_nonneg (le_max_right _ _) (norm_nonneg _)
  let u : ℝ → ℂ := fun θ ↦ g (Complex.exp (Complex.I * (θ : ℂ))) - g 0
  have hu_cont : Continuous u := hg_bcont.sub continuous_const
  have hu_bd : ∀ t, ‖u t‖ ≤ B := fun t ↦ by
    have ht_mem : Complex.exp (Complex.I * (t : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal]
    have h1 : ‖g (Complex.exp (Complex.I * (t : ℂ)))‖ ≤ max B₀ 0 :=
      (hB₀ _ ht_mem).trans (le_max_left _ _)
    exact (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
  have hu_A : ∀ x h : ℝ, 0 < h → ‖cSecondDiff u x h‖ ≤ A * h := fun x h hh ↦ by
    have hrew : cSecondDiff u x h = g (Complex.exp (Complex.I * ((x + h : ℝ) : ℂ))) -
        2 * g (Complex.exp (Complex.I * (x : ℂ))) +
        g (Complex.exp (Complex.I * ((x - h : ℝ) : ℂ))) := by
      simp only [cSecondDiff, u]; ring
    rw [hrew]
    exact hA x h hh
  let φ : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (θ : ℂ))
  have hφ : ContDiff ℝ 2 φ :=
    Complex.contDiff_exp.comp ((contDiff_const (𝕜 := ℝ)).mul Complex.ofRealCLM.contDiff)
  have hφ_deriv : ∀ t, deriv φ t = -Complex.I * φ t := fun t ↦ by
    have hd : HasDerivAt φ (Complex.exp (-Complex.I * (t : ℂ)) * (-Complex.I * 1)) t :=
      ((Complex.ofRealCLM.hasDerivAt).const_mul (-Complex.I)).cexp
    rw [hd.deriv]
    dsimp [φ]
    ring
  have hφ_dderiv : ∀ t, deriv (deriv φ) t = -φ t := fun t ↦ by
    rw [show deriv φ = fun s ↦ -Complex.I * φ s from funext hφ_deriv]
    have hd : HasDerivAt (fun s : ℝ ↦ -Complex.I * φ s)
        (-Complex.I * (-Complex.I * φ t)) t := by
      have h0 : HasDerivAt φ (-Complex.I * φ t) t := by
        rw [← hφ_deriv t]
        exact (hφ.differentiable (by norm_num) t).hasDerivAt
      exact h0.const_mul (-Complex.I)
    rw [hd.deriv]
    calc
      -Complex.I * (-Complex.I * φ t) = (Complex.I * Complex.I) * φ t := by ring
      _ = -φ t := by rw [Complex.I_mul_I]; ring
  have hφ_norm : ∀ t, ‖φ t‖ = 1 := fun t ↦ by
    have harg : -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
    dsimp [φ]; rw [harg, Complex.norm_exp_I_mul_ofReal]
  have hC₀ : ∀ t, ‖φ t‖ ≤ 1 := fun t ↦ (hφ_norm t).le
  have hC₁ : ∀ t, ‖deriv φ t‖ ≤ 1 := fun t ↦ by
    rw [hφ_deriv, norm_mul, norm_neg, Complex.norm_I, one_mul, hφ_norm]
  have hC₂ : ∀ t, ‖deriv (deriv φ) t‖ ≤ 1 := fun t ↦ by
    rw [hφ_dderiv, norm_neg, hφ_norm]
  have hbdry_eq : (fun θ : ℝ ↦ tildeG g (Complex.exp (Complex.I * (θ : ℂ)))) =
      fun θ : ℝ ↦ φ θ * u θ := funext fun θ ↦ by
    rw [tildeG_eq_div (Complex.exp_ne_zero _), div_eq_mul_inv, ← Complex.exp_neg]
    simp only [φ, u, neg_mul]
    ring
  refine ⟨hcomp_cont, (8 * 1 + 16 * 1 + 2 * 1) * (B + A) + 1, fun x h hh ↦ ?_⟩
  change ‖cSecondDiff (fun θ : ℝ ↦ tildeG g (Complex.exp (Complex.I * (θ : ℂ)))) x h‖ < _
  rw [hbdry_eq]
  exact (cSecondDiff_mul_bound hφ hC₀ hC₁ hC₂ hu_cont hA0 hu_A hB0 hu_bd x h hh).trans_lt
    (mul_lt_mul_of_pos_right (lt_add_one _) hh)

/-! ### Smooth circle-automorphism lift $\tau_w(\theta)$ -/

private noncomputable def tauLift (w : ℂ) (θ : ℝ) : ℝ :=
  θ + Real.pi - 2 * Real.arctan
    ((1 - w * Complex.exp (Complex.I * (θ : ℂ))).im /
      (1 - w * Complex.exp (Complex.I * (θ : ℂ))).re)

private lemma one_sub_mul_exp_re_ge_half {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) (θ : ℝ) :
    1 / 2 ≤ (1 - w * Complex.exp (Complex.I * (θ : ℂ))).re := by
  have hw_le : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hw
  have hnorm : ‖w * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hw_le
  have hre_le : (w * Complex.exp (Complex.I * (θ : ℂ))).re ≤ 1 / 2 :=
    (Complex.re_le_norm _).trans hnorm
  rw [Complex.sub_re, Complex.one_re]
  linarith

private lemma one_sub_mul_exp_norm_ge_half {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) (θ : ℝ) :
    1 / 2 ≤ ‖1 - w * Complex.exp (Complex.I * (θ : ℂ))‖ :=
  (one_sub_mul_exp_re_ge_half hw θ).trans (Complex.re_le_norm _)

private lemma one_sub_mul_exp_ne_zero_half {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2))
    (θ : ℝ) : 1 - w * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := by
  intro h0
  have h1 := one_sub_mul_exp_re_ge_half hw θ
  rw [h0, Complex.zero_re] at h1
  linarith

private lemma exp_I_mul_tauLift {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) (θ : ℝ) :
    Complex.exp (Complex.I * (tauLift w θ : ℂ)) =
      diskInvolutiveMobius (starRingEnd ℂ w) (Complex.exp (Complex.I * (θ : ℂ))) := by
  set z : ℂ := 1 - w * Complex.exp (Complex.I * (θ : ℂ))
  have hz_re : 0 < z.re := lt_of_lt_of_le (by norm_num) (one_sub_mul_exp_re_ge_half hw θ)
  have hz_ne : z ≠ 0 := one_sub_mul_exp_ne_zero_half hw θ
  set t : ℝ := z.im / z.re
  set α : ℝ := Real.arctan t
  have harg_split : Complex.I * (tauLift w θ : ℂ) =
      (Complex.I * (θ : ℂ) + Complex.I * (Real.pi : ℂ)) +
        (-2 : ℂ) * (Complex.I * (α : ℂ)) := by
    simp only [tauLift, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    change Complex.I * ((θ : ℂ) + (Real.pi : ℂ) - 2 * (α : ℂ)) = _
    ring
  have hexp_neg2 : Complex.exp ((-2 : ℂ) * (Complex.I * (α : ℂ))) =
      starRingEnd ℂ z / z := by
    have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq_r : (Real.sqrt (1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hexp_neg1 : Complex.exp (-(Complex.I * (α : ℂ))) =
        ((Real.sqrt (1 + t ^ 2) : ℂ))⁻¹ * (1 - (t : ℂ) * Complex.I) := by
      have harg : -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      simp only [α, Real.cos_arctan, Real.sin_arctan]
      push_cast
      ring
    have hpow2 : Complex.exp ((-2 : ℂ) * (Complex.I * (α : ℂ))) =
        Complex.exp (-(Complex.I * (α : ℂ))) ^ 2 := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow2, hexp_neg1, eq_div_iff hz_ne]
    have hz_eq : z = (z.re : ℂ) * (1 + (t : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [t, mul_div_cancel₀ _ hz_re.ne']
    have hzs_eq : starRingEnd ℂ z = (z.re : ℂ) * (1 - (t : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [t, mul_div_cancel₀ _ hz_re.ne']
    conv_rhs => rw [hzs_eq]
    conv_lhs => rw [hz_eq]
    rw [mul_pow, inv_pow, ← Complex.ofReal_pow, hsq_r]
    push_cast
    have h1t : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : 1 + t ^ 2 ≠ 0)
    calc
      ((1 + (t : ℂ) ^ 2)⁻¹ * (1 - (t : ℂ) * Complex.I) ^ 2) *
          ((z.re : ℂ) * (1 + (t : ℂ) * Complex.I))
        = (z.re : ℂ) * (1 - (t : ℂ) * Complex.I) *
            ((1 + (t : ℂ) ^ 2)⁻¹ * ((1 - (t : ℂ) * Complex.I) * (1 + (t : ℂ) * Complex.I))) := by
          ring
      _ = (z.re : ℂ) * (1 - (t : ℂ) * Complex.I) * ((1 + (t : ℂ) ^ 2)⁻¹ * (1 + (t : ℂ) ^ 2)) := by
          congr 2; rw [sub_mul, mul_add, mul_add]; ring_nf; simp [Complex.I_sq]
      _ = (z.re : ℂ) * (1 - (t : ℂ) * Complex.I) := by
          rw [inv_mul_cancel₀ h1t, mul_one]
  have hstar_z : starRingEnd ℂ z =
      1 - starRingEnd ℂ w * Complex.exp (-Complex.I * (θ : ℂ)) := by
    simp only [z, map_sub, map_one, map_mul]
    congr 2
    rw [← Complex.exp_conj]
    simp
  rw [harg_split, Complex.exp_add, Complex.exp_add, show Complex.I * (Real.pi : ℂ) =
      (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I, hexp_neg2,
    diskInvolutiveMobius_apply, starRingEnd_self_apply]
  change Complex.exp (Complex.I * (θ : ℂ)) * (-1) * (starRingEnd ℂ z / z) =
    (starRingEnd ℂ w - Complex.exp (Complex.I * (θ : ℂ))) / z
  rw [hstar_z, eq_div_iff hz_ne]
  have hexp_mul : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    Complex.exp (Complex.I * (θ : ℂ)) * (-1) *
        ((1 - starRingEnd ℂ w * Complex.exp (-Complex.I * (θ : ℂ))) / z) * z
      = Complex.exp (Complex.I * (θ : ℂ)) * (-1) *
          (1 - starRingEnd ℂ w * Complex.exp (-Complex.I * (θ : ℂ))) := by
        rw [mul_assoc, div_mul_cancel₀ _ hz_ne]
    _ = starRingEnd ℂ w * (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) -
          Complex.exp (Complex.I * (θ : ℂ)) := by ring
    _ = starRingEnd ℂ w - Complex.exp (Complex.I * (θ : ℂ)) := by rw [hexp_mul, mul_one]

private lemma hasDerivAt_tauLift {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) (θ : ℝ) :
    HasDerivAt (tauLift w)
      ((1 - ‖w‖ ^ 2) / Complex.normSq (1 - w * Complex.exp (Complex.I * (θ : ℂ)))) θ := by
  let u : ℝ → ℂ := fun t ↦ w * Complex.exp (Complex.I * (t : ℂ))
  let z : ℝ → ℂ := fun t ↦ 1 - u t
  let a : ℝ → ℝ := fun t ↦ (z t).re
  let b : ℝ → ℝ := fun t ↦ (z t).im
  have hu : ∀ t, HasDerivAt u (u t * Complex.I) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ)) * (Complex.I * 1)) t :=
      ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I).cexp
    simpa [u, mul_assoc] using hexp.const_mul w
  have hz : HasDerivAt z (-(u θ * Complex.I)) θ := (hu θ).const_sub (1 : ℂ)
  have ha : HasDerivAt a (u θ).im θ := by
    have h1 : HasDerivAt (fun t ↦ Complex.reCLM (z t)) (Complex.reCLM (-(u θ * Complex.I))) θ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hz
    simpa [a, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im] using h1
  have hb : HasDerivAt b (-(u θ).re) θ := by
    have h1 : HasDerivAt (fun t ↦ Complex.imCLM (z t)) (Complex.imCLM (-(u θ * Complex.I))) θ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hz
    simpa [b, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im] using h1
  have ha_pos : 0 < a θ := lt_of_lt_of_le (by norm_num) (one_sub_mul_exp_re_ge_half hw θ)
  have hdiv : HasDerivAt (fun t ↦ b t / a t)
      ((-(u θ).re * a θ - b θ * (u θ).im) / a θ ^ 2) θ := hb.div ha ha_pos.ne'
  have harc := hdiv.arctan
  have htot := ((hasDerivAt_id θ).add_const Real.pi).sub (harc.const_mul 2)
  have hns_pos : 0 < Complex.normSq (z θ) :=
    Complex.normSq_pos.mpr (one_sub_mul_exp_ne_zero_half hw θ)
  have hu_ns : Complex.normSq (u θ) = ‖w‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hz_ns : Complex.normSq (z θ) = 1 - 2 * (u θ).re + ‖w‖ ^ 2 := by
    rw [← hu_ns]
    simp only [z, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub, mul_neg, neg_mul, neg_neg]
    ring
  have hnum : -(u θ).re * a θ - b θ * (u θ).im = -(u θ).re + ‖w‖ ^ 2 := by
    have ha_eq : a θ = 1 - (u θ).re := by simp [a, z]
    have hb_eq : b θ = -(u θ).im := by simp [b, z]
    rw [ha_eq, hb_eq, ← hu_ns, Complex.normSq_apply]
    ring
  refine htot.congr_deriv ?_
  have h1ab : 1 + (b θ / a θ) ^ 2 = Complex.normSq (z θ) / a θ ^ 2 := by
    rw [div_pow, one_add_div (pow_ne_zero 2 ha_pos.ne'), Complex.normSq_apply,
      show (z θ).re * (z θ).re + (z θ).im * (z θ).im = a θ ^ 2 + b θ ^ 2 by
        simp [a, b, sq], add_comm]
  rw [h1ab, hnum, hz_ns]
  have hns_ne : 1 - 2 * (u θ).re + ‖w‖ ^ 2 ≠ 0 := by rw [← hz_ns]; exact hns_pos.ne'
  field_simp [ha_pos.ne', hns_ne]
  ring

private lemma deriv_tauLift_eq {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) (θ : ℝ) :
    deriv (tauLift w) θ =
      (1 - ‖w‖ ^ 2) / (1 - 2 * (w * Complex.exp (Complex.I * (θ : ℂ))).re + ‖w‖ ^ 2) := by
  rw [(hasDerivAt_tauLift hw θ).deriv]
  congr 1
  have hu_ns : Complex.normSq (w * Complex.exp (Complex.I * (θ : ℂ))) = ‖w‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  rw [← hu_ns]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, zero_sub, mul_neg, neg_mul, neg_neg]
  ring

private lemma hasDerivAt_deriv_tauLift {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) (θ : ℝ) :
    HasDerivAt (deriv (tauLift w))
      (-(1 - ‖w‖ ^ 2) * (2 * (w * Complex.exp (Complex.I * (θ : ℂ))).im) /
        (1 - 2 * (w * Complex.exp (Complex.I * (θ : ℂ))).re + ‖w‖ ^ 2) ^ 2) θ := by
  let u : ℝ → ℂ := fun t ↦ w * Complex.exp (Complex.I * (t : ℂ))
  let D : ℝ → ℝ := fun t ↦ 1 - 2 * (u t).re + ‖w‖ ^ 2
  have hu : HasDerivAt u (u θ * Complex.I) θ := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
        (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * 1)) θ :=
      ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I).cexp
    simpa [u, mul_assoc] using hexp.const_mul w
  have hu_re : HasDerivAt (fun t ↦ (u t).re) (-(u θ).im) θ := by
    have h1 : HasDerivAt (fun t ↦ Complex.reCLM (u t)) (Complex.reCLM (u θ * Complex.I)) θ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hu
    simpa [Complex.mul_re, Complex.I_re, Complex.I_im] using h1
  have hD : HasDerivAt D (2 * (u θ).im) θ := by
    have h2 : HasDerivAt (fun t ↦ 1 - 2 * (u t).re) (-(2 * -(u θ).im)) θ :=
      ((hu_re.const_mul 2).const_sub (1 : ℝ))
    simpa [D] using h2.add_const (‖w‖ ^ 2)
  have hD_eq : ∀ t, D t = Complex.normSq (1 - u t) := fun t ↦ by
    have hu_ns : Complex.normSq (u t) = ‖w‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    dsimp only [D]
    rw [← hu_ns]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub, mul_neg, neg_mul, neg_neg]
    ring
  have hD_ge : 1 / 4 ≤ D θ := by
    rw [hD_eq, Complex.normSq_eq_norm_sq]
    have h1 := one_sub_mul_exp_norm_ge_half hw θ
    nlinarith
  have hq : HasDerivAt (fun t ↦ (1 - ‖w‖ ^ 2) / D t)
      ((-(1 - ‖w‖ ^ 2) * (2 * (u θ).im)) / D θ ^ 2) θ :=
    ((hasDerivAt_const θ (1 - ‖w‖ ^ 2)).div hD (by linarith)).congr_deriv (by ring)
  exact hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ deriv_tauLift_eq hw t)

private lemma contDiff_two_tauLift {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) :
    ContDiff ℝ 2 (tauLift w) := by
  have hdiff1 : Differentiable ℝ (tauLift w) := fun θ ↦ (hasDerivAt_tauLift hw θ).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv (tauLift w)) :=
    fun θ ↦ (hasDerivAt_deriv_tauLift hw θ).differentiableAt
  have hcont2 : Continuous (deriv (deriv (tauLift w))) := by
    have heq : deriv (deriv (tauLift w)) = fun θ : ℝ ↦
        -(1 - ‖w‖ ^ 2) * (2 * (w * Complex.exp (Complex.I * (θ : ℂ))).im) /
          (1 - 2 * (w * Complex.exp (Complex.I * (θ : ℂ))).re + ‖w‖ ^ 2) ^ 2 :=
      funext fun θ ↦ (hasDerivAt_deriv_tauLift hw θ).deriv
    rw [heq]
    have hu_cont : Continuous (fun θ : ℝ ↦ w * Complex.exp (Complex.I * (θ : ℂ))) :=
      continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    refine Continuous.div
      (continuous_const.mul (continuous_const.mul (Complex.continuous_im.comp hu_cont)))
      (((continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp hu_cont))).add
        continuous_const).pow 2) fun θ ↦ ?_
    have hns : 1 - 2 * (w * Complex.exp (Complex.I * (θ : ℂ))).re + ‖w‖ ^ 2 =
        Complex.normSq (1 - w * Complex.exp (Complex.I * (θ : ℂ))) := by
      have hu_ns : Complex.normSq (w * Complex.exp (Complex.I * (θ : ℂ))) = ‖w‖ ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
      rw [← hu_ns]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, zero_sub, mul_neg, neg_mul, neg_neg]
      ring
    rw [hns]
    exact pow_ne_zero 2 (Complex.normSq_pos.mpr (one_sub_mul_exp_ne_zero_half hw θ)).ne'
  change ContDiff ℝ ((1 : ℕ∞) + 1) (tauLift w)
  rw [contDiff_succ_iff_deriv]
  refine ⟨hdiff1, fun h ↦ by simp at h, contDiff_one_iff_deriv.mpr ⟨hdiff2, hcont2⟩⟩

private lemma abs_deriv_tauLift_le {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) (θ : ℝ) :
    |deriv (tauLift w) θ| ≤ 4 := by
  have hw_le : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hw
  have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h1w_le : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hns : 1 / 4 ≤ Complex.normSq (1 - w * Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [Complex.normSq_eq_norm_sq]
    have h := one_sub_mul_exp_norm_ge_half hw θ
    nlinarith
  rw [(hasDerivAt_tauLift hw θ).deriv, abs_div, abs_of_nonneg h1w,
    abs_of_nonneg (by linarith : 0 ≤ Complex.normSq _)]
  calc
    (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w * Complex.exp (Complex.I * (θ : ℂ)))
      ≤ 1 / (1 / 4) := div_le_div₀ zero_le_one h1w_le (by norm_num) hns
    _ = 4 := by norm_num

private lemma abs_dderiv_tauLift_le {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) (θ : ℝ) :
    |deriv (deriv (tauLift w)) θ| ≤ 16 := by
  have hw_le : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hw
  have h1w : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h1w_le : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have him_le : |(w * Complex.exp (Complex.I * (θ : ℂ))).im| ≤ 1 / 2 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hw_le
  have hns : 1 / 4 ≤ 1 - 2 * (w * Complex.exp (Complex.I * (θ : ℂ))).re + ‖w‖ ^ 2 := by
    have hu_ns : Complex.normSq (w * Complex.exp (Complex.I * (θ : ℂ))) = ‖w‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hns_eq : 1 - 2 * (w * Complex.exp (Complex.I * (θ : ℂ))).re + ‖w‖ ^ 2 =
        Complex.normSq (1 - w * Complex.exp (Complex.I * (θ : ℂ))) := by
      rw [← hu_ns]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, zero_sub, mul_neg, neg_mul, neg_neg]
      ring
    rw [hns_eq, Complex.normSq_eq_norm_sq]
    have h := one_sub_mul_exp_norm_ge_half hw θ
    nlinarith
  rw [(hasDerivAt_deriv_tauLift hw θ).deriv, abs_div, abs_mul, abs_neg, abs_of_nonneg h1w,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow,
    abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * _ + ‖w‖ ^ 2)]
  have hnum : (1 - ‖w‖ ^ 2) * (2 * |(w * Complex.exp (Complex.I * (θ : ℂ))).im|) ≤ 1 := by
    calc
      (1 - ‖w‖ ^ 2) * (2 * |(w * Complex.exp (Complex.I * (θ : ℂ))).im|)
        ≤ 1 * (2 * (1 / 2)) :=
          mul_le_mul h1w_le (mul_le_mul_of_nonneg_left him_le (by norm_num)) (by positivity)
            zero_le_one
      _ = 1 := by norm_num
  calc
    (1 - ‖w‖ ^ 2) * (2 * |(w * Complex.exp (Complex.I * (θ : ℂ))).im|) /
        (1 - 2 * (w * Complex.exp (Complex.I * (θ : ℂ))).re + ‖w‖ ^ 2) ^ 2
      ≤ 1 / (1 / 4) ^ 2 := div_le_div₀ zero_le_one hnum (by norm_num) (by nlinarith)
    _ = 16 := by norm_num

/-! ### Zygmund composition under $C^2$ reparametrization and uniform kernel bounds -/

private lemma isZygmundWith_comp_contDiff_two {v τ : ℝ → ℝ} {A B K₁ K₂ : ℝ}
    (hv : Real.IsZygmundWith A v) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hv_bd : ∀ t, |v t| ≤ B)
    (hτ : ContDiff ℝ 2 τ) (hK₁0 : 0 ≤ K₁) (hK₁ : ∀ t, |deriv τ t| ≤ K₁)
    (hK₂0 : 0 ≤ K₂) (hK₂ : ∀ t, |deriv (deriv τ) t| ≤ K₂) :
    Real.IsZygmundWith ((K₁ + 24 * (K₂ + 1)) * (B + A)) (fun x ↦ v (τ x)) := by
  obtain ⟨hv_cont, -, hv_zyg⟩ := Real.isZygmundWith_iff.mp hv
  refine Real.isZygmundWith_iff.mpr ⟨hv_cont.comp hτ.continuous, by positivity, fun x h hh ↦ ?_⟩
  by_cases hh1 : h < 1 / (K₂ + 1)
  · have hτ_diff : Differentiable ℝ τ := hτ.differentiable (by norm_num)
    have hK₂_pos : 0 < K₂ + 1 := by linarith
    have h1_le : (1 : ℝ) ≤ K₂ + 1 := by linarith
    have hh_lt1 : h < 1 := hh1.trans_le (div_le_self zero_le_one h1_le)
    have hK₂h_lt1 : (K₂ + 1) * h < 1 := by rwa [mul_comm, ← lt_div_iff₀ hK₂_pos]
    let m : ℝ := (τ (x + h) + τ (x - h)) / 2
    let d : ℝ := (τ (x + h) - τ (x - h)) / 2
    let δ : ℝ := Real.secondDiff τ x h / 2
    have hm_eq : m = τ x + δ := by
      dsimp [m, δ]
      simp only [Real.secondDiff_apply]
      ring
    have hsplit : Real.secondDiff (fun t ↦ v (τ t)) x h =
        Real.secondDiff v m d + 2 * (v (τ x + δ) - v (τ x)) := by
      simp only [Real.secondDiff_apply]
      rw [show m + d = τ (x + h) by dsimp [m, d]; ring,
        show m - d = τ (x - h) by dsimp [m, d]; ring, ← hm_eq]
      ring
    have hd_lip : |d| ≤ K₁ * h := by
      have hmvt : |τ (x + h) - τ (x - h)| ≤ K₁ * |(x + h) - (x - h)| := by
        simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun t _ ↦ hτ_diff.differentiableAt) (fun t _ ↦ hK₁ t) (mem_univ (x - h))
          (mem_univ (x + h))
      have hdiff_abs : |(x + h) - (x - h)| = 2 * h := by
        rw [show (x + h) - (x - h) = 2 * h by ring, abs_of_pos (by linarith)]
      rw [hdiff_abs] at hmvt
      have hd_abs : |d| = |τ (x + h) - τ (x - h)| / 2 := by
        dsimp [d]; rw [abs_div]; norm_num
      linarith
    have hterm1 : |Real.secondDiff v m d| ≤ K₁ * (B + A) * h := by
      by_cases hd0 : d = 0
      · simp only [hd0, Real.secondDiff_apply, add_zero, sub_zero]
        have hzero : v m + v m - 2 * v m = 0 := by ring
        rw [hzero, abs_zero]
        positivity
      · have hsym : Real.secondDiff v m (|d|) = Real.secondDiff v m d := by
          rcases lt_or_gt_of_ne hd0 with hd_neg | hd_pos
          · rw [abs_of_neg hd_neg]
            simp only [Real.secondDiff_apply, ← sub_eq_add_neg, sub_neg_eq_add]
            ring
          · rw [abs_of_pos hd_pos]
        rw [← hsym]
        have hz := hv_zyg m (|d|) (abs_pos.mpr hd0)
        calc
          |Real.secondDiff v m (|d|)| ≤ A * |d| := hz
          _ ≤ A * (K₁ * h) := mul_le_mul_of_nonneg_left hd_lip hA0
          _ ≤ K₁ * (B + A) * h := by nlinarith [mul_nonneg hK₁0 hh.le, hB0]
    have hδ_le : |δ| ≤ (K₂ / 2) * h ^ 2 := by
      have h2 := Real.abs_secondDiff_le_of_contDiff_two hτ hK₂ x h
      have hδ_abs : |δ| = |Real.secondDiff τ x h| / 2 := by
        dsimp [δ]; rw [abs_div]; norm_num
      linarith
    have hterm2 : 2 * |v (τ x + δ) - v (τ x)| ≤ 24 * (K₂ + 1) * (B + A) * h := by
      by_cases hδ0 : δ = 0
      · simp only [hδ0, add_zero, sub_self, abs_zero, mul_zero]
        positivity
      · set s : ℝ := |δ|
        have hs_pos : 0 < s := abs_pos.mpr hδ0
        have hs_half : s ≤ 1 / 2 := by
          have hsq_le : h ^ 2 ≤ h := by nlinarith
          have hK₂h : K₂ * h ≤ 1 := by nlinarith
          calc
            s ≤ (K₂ / 2) * h ^ 2 := hδ_le
            _ ≤ (K₂ / 2) * h := mul_le_mul_of_nonneg_left hsq_le (by positivity)
            _ = (K₂ * h) / 2 := by ring
            _ ≤ 1 / 2 := by linarith
        have hsub := Real.abs_sub_le_of_isZygmundWith_of_bounded hv hB0 hv_bd (τ x) hs_pos hs_half
        have hlog : s * (1 + Real.log (1 / s)) ≤ 3 * (K₂ + 1) * h := by
          have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
          have h1s_eq : 1 / s = (1 / Real.sqrt s) ^ 2 := by
            rw [div_pow, one_pow, Real.sq_sqrt hs_pos.le]
          have hlog_le : Real.log (1 / s) ≤ 2 / Real.sqrt s := by
            rw [h1s_eq, Real.log_pow, Nat.cast_ofNat]
            have hle1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsqrt_pos)
            have hdiv_eq : 2 * (1 / Real.sqrt s) = 2 / Real.sqrt s := by ring
            linarith
          have hmul_le : s * (1 + Real.log (1 / s)) ≤ s + 2 * Real.sqrt s := by
            calc
              s * (1 + Real.log (1 / s)) ≤ s * (1 + 2 / Real.sqrt s) :=
                mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
              _ = s + 2 * ((Real.sqrt s * Real.sqrt s) / Real.sqrt s) := by
                rw [Real.mul_self_sqrt hs_pos.le]; ring
              _ = s + 2 * Real.sqrt s := by
                rw [mul_div_cancel_right₀ _ hsqrt_pos.ne']
          have hs_le_lin : s ≤ (K₂ + 1) * h := by
            have hsq_le : h ^ 2 ≤ h := by nlinarith
            calc
              s ≤ (K₂ / 2) * h ^ 2 := hδ_le
              _ ≤ (K₂ + 1) * h ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
              _ ≤ (K₂ + 1) * h := mul_le_mul_of_nonneg_left hsq_le hK₂_pos.le
          have hsqrt_le : Real.sqrt s ≤ (K₂ + 1) * h := by
            have hle_sq : s ≤ ((K₂ + 1) * h) ^ 2 := by
              have hK₂_sq : K₂ / 2 ≤ (K₂ + 1) ^ 2 := by nlinarith
              calc
                s ≤ (K₂ / 2) * h ^ 2 := hδ_le
                _ ≤ (K₂ + 1) ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_right hK₂_sq (sq_nonneg h)
                _ = ((K₂ + 1) * h) ^ 2 := by ring
            exact (Real.sqrt_le_sqrt hle_sq).trans_eq (Real.sqrt_sq (mul_nonneg hK₂_pos.le hh.le))
          linarith
        calc
          2 * |v (τ x + δ) - v (τ x)| ≤ 2 * (4 * (s * (1 + Real.log (1 / s))) * (B + A)) := by
            nlinarith [hsub]
          _ ≤ 2 * (4 * (3 * (K₂ + 1) * h) * (B + A)) := by gcongr
          _ = 24 * (K₂ + 1) * (B + A) * h := by ring
    rw [hsplit]
    calc
      |Real.secondDiff v m d + 2 * (v (τ x + δ) - v (τ x))|
        ≤ |Real.secondDiff v m d| + 2 * |v (τ x + δ) - v (τ x)| := by
          simpa [abs_mul] using abs_add_le (Real.secondDiff v m d) (2 * (v (τ x + δ) - v (τ x)))
      _ ≤ K₁ * (B + A) * h + 24 * (K₂ + 1) * (B + A) * h := add_le_add hterm1 hterm2
      _ = (K₁ + 24 * (K₂ + 1)) * (B + A) * h := by ring
  · push Not at hh1
    have hK₂_pos : 0 < K₂ + 1 := by linarith
    have h1_le : 1 ≤ (K₂ + 1) * h := by rwa [mul_comm, ← div_le_iff₀ hK₂_pos]
    have h4B : |Real.secondDiff (fun t ↦ v (τ t)) x h| ≤ 4 * B := by
      simp only [Real.secondDiff_apply]
      have h1 := abs_sub (v (τ (x + h)) + v (τ (x - h))) (2 * v (τ x))
      have h2 := abs_add_le (v (τ (x + h))) (v (τ (x - h)))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith [hv_bd (τ (x + h)), hv_bd (τ x), hv_bd (τ (x - h))]
    calc
      |Real.secondDiff (fun t ↦ v (τ t)) x h| ≤ 4 * B := h4B
      _ = 4 * 1 * B := by ring
      _ ≤ 4 * ((K₂ + 1) * h) * B := by gcongr
      _ ≤ (K₁ + 24 * (K₂ + 1)) * (B + A) * h := by
        nlinarith [mul_nonneg hK₁0 (mul_nonneg (add_nonneg hB0 hA0) hh.le),
          mul_nonneg hK₂_pos.le (mul_nonneg hA0 hh.le)]

private lemma cSecondDiff_comp_contDiff_two {u : ℝ → ℂ} {τ : ℝ → ℝ} {A B K₁ K₂ : ℝ}
    (hu_cont : Continuous u) (hA0 : 0 ≤ A)
    (hA : ∀ x h : ℝ, 0 < h → ‖cSecondDiff u x h‖ ≤ A * h)
    (hB0 : 0 ≤ B) (hB : ∀ t, ‖u t‖ ≤ B)
    (hτ : ContDiff ℝ 2 τ) (hK₁0 : 0 ≤ K₁) (hK₁ : ∀ t, |deriv τ t| ≤ K₁)
    (hK₂0 : 0 ≤ K₂) (hK₂ : ∀ t, |deriv (deriv τ) t| ≤ K₂) (x h : ℝ) (hh : 0 < h) :
    ‖cSecondDiff (fun t ↦ u (τ t)) x h‖ ≤ 2 * (K₁ + 24 * (K₂ + 1)) * (B + A) * h := by
  have hre := isZygmundWith_comp_contDiff_two (isZygmundWith_re_of_isPeriodicZygmund hu_cont hA0 hA)
    hA0 hB0 (fun t ↦ (Complex.abs_re_le_norm _).trans (hB t)) hτ hK₁0 hK₁ hK₂0 hK₂
  have him := isZygmundWith_comp_contDiff_two (isZygmundWith_im_of_isPeriodicZygmund hu_cont hA0 hA)
    hA0 hB0 (fun t ↦ (Complex.abs_im_le_norm _).trans (hB t)) hτ hK₁0 hK₁ hK₂0 hK₂
  have hre_b := (Real.isZygmundWith_iff.mp hre).2.2 x h hh
  have him_b := (Real.isZygmundWith_iff.mp him).2.2 x h hh
  rw [← cSecondDiff_re (fun t ↦ u (τ t)) x h] at hre_b
  rw [← cSecondDiff_im (fun t ↦ u (τ t)) x h] at him_b
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private noncomputable def bdryAtom (a b : ℕ) (w : ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) /
    (1 - w * Complex.exp (Complex.I * (θ : ℂ))) ^ b

private lemma contDiff_bdryAtom (a b : ℕ) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) :
    ContDiff ℝ 2 (bdryAtom a b w) := by
  have hnum : ContDiff ℝ 2 (fun θ : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ))) :=
    Complex.contDiff_exp.comp ((contDiff_const (𝕜 := ℝ)).mul Complex.ofRealCLM.contDiff)
  have hexp : ContDiff ℝ 2 (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
    Complex.contDiff_exp.comp ((contDiff_const (𝕜 := ℝ)).mul Complex.ofRealCLM.contDiff)
  have hden : ContDiff ℝ 2 (fun θ : ℝ ↦ (1 - w * Complex.exp (Complex.I * (θ : ℂ))) ^ b) :=
    ((contDiff_const (𝕜 := ℝ)).sub ((contDiff_const (𝕜 := ℝ)).mul hexp)).pow b
  have hinv := hden.inv fun θ ↦ pow_ne_zero b (one_sub_mul_exp_ne_zero_half hw θ)
  exact contDiff_iff_contDiffAt.mpr fun θ ↦
    (hnum.mul hinv).contDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
      (div_eq_mul_inv _ _).symm)

private lemma hasDerivAt_bdryAtom (a b : ℕ) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2))
    (θ : ℝ) :
    HasDerivAt (bdryAtom a b w)
      ((Complex.I * (a : ℂ)) * bdryAtom a b w θ +
        (Complex.I * (b : ℂ) * w) * bdryAtom (a + 1) (b + 1) w θ) θ := by
  have hθ : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
  have hu : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * (Complex.I * (a : ℂ) * 1)) θ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (a : ℂ) * (t : ℂ))
        (Complex.I * (a : ℂ) * 1) θ := hθ.const_mul (Complex.I * (a : ℂ))
    simpa [mul_assoc] using hlin.cexp
  have he : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * 1)) θ :=
    (hθ.const_mul Complex.I).cexp
  have hg : HasDerivAt (fun t : ℝ ↦ 1 - w * Complex.exp (Complex.I * (t : ℂ)))
      (-(w * (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * 1)))) θ :=
    (he.const_mul w).const_sub (1 : ℂ)
  have hden_ne := one_sub_mul_exp_ne_zero_half hw θ
  have hdiv := hu.fun_div (hg.fun_pow b) (pow_ne_zero b hden_ne)
  refine hdiv.congr_deriv ?_
  simp only [bdryAtom, Nat.cast_add, Nat.cast_one]
  have hexp_succ : Complex.exp (Complex.I * ((a : ℂ) + 1) * (θ : ℂ)) =
      Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rcases b with _ | b
  · simp [pow_zero]; ring
  · rw [Nat.succ_sub_one, hexp_succ]
    have hp1 : (1 - w * Complex.exp (Complex.I * (θ : ℂ))) ^ (b + 1) ≠ 0 := pow_ne_zero _ hden_ne
    have hp2 : (1 - w * Complex.exp (Complex.I * (θ : ℂ))) ^ (b + 2) ≠ 0 := pow_ne_zero _ hden_ne
    field_simp [hp1, hp2]; ring

private lemma norm_bdryAtom_le (a b : ℕ) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2)) (θ : ℝ) :
    ‖bdryAtom a b w θ‖ ≤ (2 : ℝ) ^ b := by
  have hnum : ‖Complex.exp (Complex.I * (a : ℂ) * (θ : ℂ))‖ = 1 := by
    have harg : Complex.I * (a : ℂ) * (θ : ℂ) = Complex.I * (((a : ℝ) * θ : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  have hden : (1 / 2 : ℝ) ^ b ≤ ‖1 - w * Complex.exp (Complex.I * (θ : ℂ))‖ ^ b :=
    pow_le_pow_left₀ (by norm_num) (one_sub_mul_exp_norm_ge_half hw θ) b
  rw [bdryAtom, norm_div, norm_pow, hnum]
  calc
    1 / ‖1 - w * Complex.exp (Complex.I * (θ : ℂ))‖ ^ b
      ≤ 1 / (1 / 2 : ℝ) ^ b := div_le_div_of_nonneg_left zero_le_one (by positivity) hden
    _ = (2 : ℝ) ^ b := by rw [one_div, ← inv_pow]; norm_num

private lemma norm_deriv_bdryAtom_le (a b : ℕ) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2))
    (θ : ℝ) :
    ‖deriv (bdryAtom a b w) θ‖ ≤ ((a + b : ℕ) : ℝ) * (2 : ℝ) ^ b := by
  rw [(hasDerivAt_bdryAtom a b hw θ).deriv]
  have hw_le : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hw
  have h1 : ‖(Complex.I * (a : ℂ)) * bdryAtom a b w θ‖ ≤ (a : ℝ) * (2 : ℝ) ^ b := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_bdryAtom_le a b hw θ) (Nat.cast_nonneg a)
  have h2 : ‖(Complex.I * (b : ℂ) * w) * bdryAtom (a + 1) (b + 1) w θ‖ ≤
      (b : ℝ) * (2 : ℝ) ^ b := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    calc
      (b : ℝ) * ‖w‖ * ‖bdryAtom (a + 1) (b + 1) w θ‖
        ≤ (b : ℝ) * (1 / 2) * (2 : ℝ) ^ (b + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw_le (Nat.cast_nonneg b))
            (norm_bdryAtom_le (a + 1) (b + 1) hw θ) (norm_nonneg _) (by positivity)
      _ = (b : ℝ) * (2 : ℝ) ^ b := by rw [pow_succ]; ring
  calc
    ‖(Complex.I * (a : ℂ)) * bdryAtom a b w θ +
        (Complex.I * (b : ℂ) * w) * bdryAtom (a + 1) (b + 1) w θ‖
      ≤ ‖(Complex.I * (a : ℂ)) * bdryAtom a b w θ‖ +
          ‖(Complex.I * (b : ℂ) * w) * bdryAtom (a + 1) (b + 1) w θ‖ := norm_add_le _ _
    _ ≤ (a : ℝ) * (2 : ℝ) ^ b + (b : ℝ) * (2 : ℝ) ^ b := add_le_add h1 h2
    _ = ((a + b : ℕ) : ℝ) * (2 : ℝ) ^ b := by push_cast; ring

private lemma norm_dderiv_bdryAtom_le (a b : ℕ) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (1 / 2))
    (θ : ℝ) :
    ‖deriv (deriv (bdryAtom a b w)) θ‖ ≤ ((a + b + 2 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ b := by
  have heq : deriv (bdryAtom a b w) = fun t : ℝ ↦
      (Complex.I * (a : ℂ)) * bdryAtom a b w t +
        (Complex.I * (b : ℂ) * w) * bdryAtom (a + 1) (b + 1) w t :=
    funext fun t ↦ (hasDerivAt_bdryAtom a b hw t).deriv
  have hd : HasDerivAt (deriv (bdryAtom a b w))
      ((Complex.I * (a : ℂ)) * deriv (bdryAtom a b w) θ +
        (Complex.I * (b : ℂ) * w) * deriv (bdryAtom (a + 1) (b + 1) w) θ) θ := by
    rw [heq]
    have h1 := (hasDerivAt_bdryAtom a b hw θ).const_mul (Complex.I * (a : ℂ))
    have h2 := (hasDerivAt_bdryAtom (a + 1) (b + 1) hw θ).const_mul (Complex.I * (b : ℂ) * w)
    refine (h1.add h2).congr_deriv ?_
    dsimp only
    rw [(hasDerivAt_bdryAtom (a + 1) (b + 1) hw θ).deriv]
  rw [hd.deriv]
  have hw_le : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hw
  have h1 : ‖(Complex.I * (a : ℂ)) * deriv (bdryAtom a b w) θ‖ ≤
      (a : ℝ) * ((a + b : ℕ) : ℝ) * (2 : ℝ) ^ b := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_deriv_bdryAtom_le a b hw θ) (Nat.cast_nonneg a)
  have h2 : ‖(Complex.I * (b : ℂ) * w) * deriv (bdryAtom (a + 1) (b + 1) w) θ‖ ≤
      (b : ℝ) * ((a + b + 2 : ℕ) : ℝ) * (2 : ℝ) ^ b := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    calc
      (b : ℝ) * ‖w‖ * ‖deriv (bdryAtom (a + 1) (b + 1) w) θ‖
        ≤ (b : ℝ) * (1 / 2) * (((a + 1 + (b + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (b + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw_le (Nat.cast_nonneg b))
            (norm_deriv_bdryAtom_le (a + 1) (b + 1) hw θ) (norm_nonneg _) (by positivity)
      _ = (b : ℝ) * ((a + b + 2 : ℕ) : ℝ) * (2 : ℝ) ^ b := by
          rw [pow_succ]; push_cast; ring
  have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
  have hsum_le : (a : ℝ) * ((a + b : ℕ) : ℝ) * (2 : ℝ) ^ b +
      (b : ℝ) * ((a + b + 2 : ℕ) : ℝ) * (2 : ℝ) ^ b ≤
      ((a + b + 2 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ b := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ b by positivity, Nat.cast_nonneg (α := ℝ) a,
      Nat.cast_nonneg (α := ℝ) b]
  exact htri.trans hsum_le

private lemma one_sub_mul_ne_zero_ball {w ζ : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ closedBall (0 : ℂ) 1) : 1 - w * ζ ≠ 0 := by
  simpa [starRingEnd_self_apply] using
    one_sub_star_mul_ne_zero (w := starRingEnd ℂ w) (by simpa using hw) hζ

private lemma mapsTo_diskInvolutiveMobius_closedBall {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    MapsTo (diskInvolutiveMobius (starRingEnd ℂ w)) (closedBall (0 : ℂ) 1)
      (closedBall (0 : ℂ) 1) := by
  intro ζ hζ
  have hden := one_sub_mul_ne_zero_ball hw hζ
  have hden' : 1 - starRingEnd ℂ (starRingEnd ℂ w) * ζ ≠ 0 := by
    simpa [starRingEnd_self_apply] using hden
  rw [mem_closedBall_zero_iff] at hζ ⊢
  rw [mem_ball_zero_iff] at hw
  have hnonneg : 0 ≤ 1 - ‖diskInvolutiveMobius (starRingEnd ℂ w) ζ‖ ^ 2 := by
    rw [one_sub_norm_sq_diskInvolutiveMobius hden', Complex.norm_conj]
    exact div_nonneg (mul_nonneg (by nlinarith [norm_nonneg w]) (by nlinarith [norm_nonneg ζ]))
      (sq_nonneg _)
  nlinarith [norm_nonneg (diskInvolutiveMobius (starRingEnd ℂ w) ζ)]

private lemma exists_unif_bound_eq4DualAtom {g : ℂ → ℂ}
    (hg : g ∈ diskDualLipschitzClass (1 / 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ closedBall (0 : ℂ) (1 / 2), ∀ ζ ∈ closedBall (0 : ℂ) 1,
      ‖eq4DualAtom g w ζ‖ ≤ M := by
  obtain ⟨B₀, hB₀⟩ :=
    isCompact_closedBall (0 : ℂ) 1 |>.exists_bound_of_continuousOn (tildeG_continuousOn hg)
  let B₁ : ℝ := max B₀ 0
  refine ⟨2 * ‖g 0‖ + 4 * B₁, by positivity, fun w hw ζ hζ ↦ ?_⟩
  have hw_le : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hw
  have hζ_le : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
  have hden_ge : 1 / 2 ≤ ‖1 - w * ζ‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (w * ζ)
    have hmul : ‖w * ζ‖ ≤ 1 / 2 := by
      rw [norm_mul]
      exact (mul_le_mul hw_le hζ_le (norm_nonneg ζ) (by norm_num)).trans_eq (by norm_num)
    simp only [norm_one] at h1
    linarith
  have h1_le : ‖g 0 / (1 - w * ζ)‖ ≤ 2 * ‖g 0‖ := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden_ge).trans_eq (by ring)
  have hpre_le : ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [norm_nonneg w])]
    nlinarith [norm_nonneg w]
  have h2_le : ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * ζ / (1 - w * ζ) ^ 2‖ ≤ 4 := by
    rw [norm_div, norm_mul, norm_pow]
    have hnum : ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ)‖ * ‖ζ‖ ≤ 1 :=
      (mul_le_mul hpre_le hζ_le (norm_nonneg ζ) zero_le_one).trans_eq (mul_one 1)
    exact (div_le_div₀ zero_le_one hnum (by norm_num : (0 : ℝ) < (1 / 2) ^ 2)
      (by nlinarith)).trans_eq (by norm_num)
  have hψ_mem : diskInvolutiveMobius (starRingEnd ℂ w) ζ ∈ closedBall (0 : ℂ) 1 :=
    mapsTo_diskInvolutiveMobius_closedBall
      (closedBall_subset_ball (by norm_num) hw) hζ
  have htg_le : ‖dslope g 0 (diskInvolutiveMobius (starRingEnd ℂ w) ζ)‖ ≤ B₁ :=
    (hB₀ _ hψ_mem).trans (le_max_left _ _)
  rw [eq4DualAtom_apply]
  refine (norm_add_le _ _).trans (add_le_add h1_le ?_)
  rw [norm_mul]
  exact mul_le_mul h2_le htg_le (norm_nonneg _) (by norm_num)

private lemma exists_unif_zygmund_eq4DualAtom {g : ℂ → ℂ}
    (hg : g ∈ diskDualLipschitzClass (1 / 2)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w ∈ closedBall (0 : ℂ) (1 / 2), ∀ x h : ℝ, 0 < h →
      ‖cSecondDiff (fun θ : ℝ ↦ eq4DualAtom g w (Complex.exp (Complex.I * (θ : ℂ)))) x h‖ ≤
        A * h := by
  obtain ⟨u_cont, A₀_raw, hA₀_raw⟩ := tildeG_isPeriodicZygmund hg
  let A₀ : ℝ := max A₀_raw 0
  have hA₀0 : 0 ≤ A₀ := le_max_right _ _
  have hA₀ : ∀ x h : ℝ, 0 < h →
      ‖cSecondDiff (fun θ : ℝ ↦ tildeG g (Complex.exp (Complex.I * (θ : ℂ)))) x h‖ ≤ A₀ * h :=
    fun x h hh ↦ (hA₀_raw x h hh).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)
  obtain ⟨B₀, hB₀⟩ :=
    isCompact_closedBall (0 : ℂ) 1 |>.exists_bound_of_continuousOn (tildeG_continuousOn hg)
  let B₁ : ℝ := max B₀ 0
  have hB₁0 : 0 ≤ B₁ := le_max_right _ _
  have hu_bd : ∀ t : ℝ, ‖tildeG g (Complex.exp (Complex.I * (t : ℂ)))‖ ≤ B₁ := fun t ↦
    (hB₀ _ (by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal])).trans (le_max_left _ _)
  let A_comp : ℝ := 2 * (4 + 24 * (16 + 1)) * (B₁ + A₀)
  let C₁_bd : ℝ := (8 * 2 + 16 * 2 + 2 * 18) * (‖g 0‖ + 0)
  let C₂_bd : ℝ := (8 * 4 + 16 * 12 + 2 * 100) * (B₁ + A_comp)
  refine ⟨C₁_bd + C₂_bd, by positivity, fun w hw x h hh ↦ ?_⟩
  have hsplit :
      cSecondDiff (fun θ : ℝ ↦ eq4DualAtom g w (Complex.exp (Complex.I * (θ : ℂ)))) x h =
        cSecondDiff (fun θ : ℝ ↦ bdryAtom 0 1 w θ * g 0) x h +
        cSecondDiff (fun θ : ℝ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * bdryAtom 1 2 w θ) *
          tildeG g (Complex.exp (Complex.I * (tauLift w θ : ℂ)))) x h := by
    have hfun : (fun θ : ℝ ↦ eq4DualAtom g w (Complex.exp (Complex.I * (θ : ℂ)))) =
        (fun θ : ℝ ↦ bdryAtom 0 1 w θ * g 0) +
        (fun θ : ℝ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * bdryAtom 1 2 w θ) *
          tildeG g (Complex.exp (Complex.I * (tauLift w θ : ℂ)))) := funext fun θ ↦ by
      simp only [eq4DualAtom_apply, tildeG, bdryAtom, Nat.cast_zero, mul_zero, zero_mul,
        Complex.exp_zero, pow_one, Nat.cast_one, mul_one, exp_I_mul_tauLift hw θ, Pi.add_apply]
      ring
    rw [hfun]
    simp only [cSecondDiff, Pi.add_apply]
    ring
  have ht1 : ‖cSecondDiff (fun θ : ℝ ↦ bdryAtom 0 1 w θ * g 0) x h‖ ≤ C₁_bd * h := by
    have hle := cSecondDiff_mul_bound (C₀ := 2) (C₁ := 2) (C₂ := 18) (B := ‖g 0‖) (A := 0)
      (contDiff_bdryAtom 0 1 hw)
      (fun t ↦ (norm_bdryAtom_le 0 1 hw t).trans_eq (by norm_num))
      (fun t ↦ (norm_deriv_bdryAtom_le 0 1 hw t).trans_eq (by norm_num))
      (fun t ↦ (norm_dderiv_bdryAtom_le 0 1 hw t).trans_eq (by norm_num))
      continuous_const le_rfl
      (fun y s _ ↦ by
        have hz : cSecondDiff (fun _ : ℝ ↦ g 0) y s = 0 := by simp only [cSecondDiff]; ring
        rw [hz, norm_zero, zero_mul])
      (norm_nonneg (g 0)) (fun _ ↦ le_rfl) x h hh
    simpa [C₁_bd] using hle
  have hpre_le : ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ)‖ ≤ 1 := by
    have hw_le : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hw
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [norm_nonneg w])]
    nlinarith [norm_nonneg w]
  have hφ₂_cd : ContDiff ℝ 2 (fun θ : ℝ ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * bdryAtom 1 2 w θ) :=
    (contDiff_const (𝕜 := ℝ)).mul (contDiff_bdryAtom 1 2 hw)
  have hφ₂_0 : ∀ t, ‖((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * bdryAtom 1 2 w t‖ ≤ 4 := fun t ↦ by
    rw [norm_mul]
    exact (mul_le_mul hpre_le (norm_bdryAtom_le 1 2 hw t) (norm_nonneg _) zero_le_one).trans_eq
      (by norm_num)
  have hφ₂_1 : ∀ t, ‖deriv (fun θ ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * bdryAtom 1 2 w θ) t‖ ≤ 12 :=
    fun t ↦ by
      rw [deriv_const_mul _ ((contDiff_bdryAtom 1 2 hw).differentiable (by norm_num) t), norm_mul]
      exact (mul_le_mul hpre_le (norm_deriv_bdryAtom_le 1 2 hw t) (norm_nonneg _)
        zero_le_one).trans_eq (by norm_num)
  have hφ₂_2 :
      ∀ t, ‖deriv (deriv (fun θ ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * bdryAtom 1 2 w θ)) t‖ ≤ 100 :=
    fun t ↦ by
      have hcd1 : ContDiff ℝ 1 (bdryAtom 1 2 w) := (contDiff_bdryAtom 1 2 hw).of_le (by norm_num)
      have hd_eq : deriv (fun θ ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * bdryAtom 1 2 w θ) =
          fun θ ↦ ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * deriv (bdryAtom 1 2 w) θ := funext fun θ ↦
        deriv_const_mul _ (hcd1.differentiable (by norm_num) θ)
      have hd1_diff : Differentiable ℝ (deriv (bdryAtom 1 2 w)) :=
        ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) (bdryAtom 1 2 w) from
          contDiff_bdryAtom 1 2 hw)).2.2).differentiable (by norm_num)
      rw [hd_eq, deriv_const_mul _ (hd1_diff t), norm_mul]
      exact (mul_le_mul hpre_le (norm_dderiv_bdryAtom_le 1 2 hw t) (norm_nonneg _)
        zero_le_one).trans_eq (by norm_num)
  have ht2 :
      ‖cSecondDiff (fun θ : ℝ ↦ (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * bdryAtom 1 2 w θ) *
        tildeG g (Complex.exp (Complex.I * (tauLift w θ : ℂ)))) x h‖ ≤ C₂_bd * h := by
    have hcomp_cont :
        Continuous (fun θ : ℝ ↦ tildeG g (Complex.exp (Complex.I * (tauLift w θ : ℂ)))) :=
      u_cont.comp (contDiff_two_tauLift hw).continuous
    have hcomp_zyg : ∀ y s : ℝ, 0 < s →
        ‖cSecondDiff (fun θ : ℝ ↦ tildeG g (Complex.exp (Complex.I * (tauLift w θ : ℂ)))) y s‖ ≤
          A_comp * s := fun y s hs ↦
      cSecondDiff_comp_contDiff_two u_cont hA₀0 hA₀ hB₁0 hu_bd (contDiff_two_tauLift hw)
        (by norm_num) (abs_deriv_tauLift_le hw) (by norm_num) (abs_dderiv_tauLift_le hw) y s hs
    exact cSecondDiff_mul_bound hφ₂_cd hφ₂_0 hφ₂_1 hφ₂_2 hcomp_cont (by positivity) hcomp_zyg
      hB₁0 (fun t ↦ hu_bd (tauLift w t)) x h hh
  rw [hsplit]
  exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)

/-! ### Dual series witness for `muCounterexample` -/

private noncomputable def hSeries (g : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  ∑' j : ℕ, (counterexampleWeight j : ℂ) * eq4DualAtom g (counterexampleNode j) ζ

private lemma hSeries_mem_diskDualLipschitzClass {g : ℂ → ℂ}
    (hg : g ∈ diskDualLipschitzClass (1 / 2)) :
    hSeries g ∈ diskDualLipschitzClass (1 / 2) := by
  obtain ⟨M, hM0, hM⟩ := exists_unif_bound_eq4DualAtom hg
  obtain ⟨A, hA0, hA⟩ := exists_unif_zygmund_eq4DualAtom hg
  let u : ℕ → ℝ := fun j ↦ counterexampleWeight j * M
  have hu : Summable u := summable_counterexampleWeight.mul_right M
  have hterm_le : ∀ j : ℕ, ∀ ζ ∈ closedBall (0 : ℂ) 1,
      ‖(counterexampleWeight j : ℂ) * eq4DualAtom g (counterexampleNode j) ζ‖ ≤ u j :=
    fun j ζ hζ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (counterexampleWeight_nonneg j)]
      exact mul_le_mul_of_nonneg_left
        (hM (counterexampleNode j) (counterexampleNode_mem_closedBall_half j) ζ hζ)
        (counterexampleWeight_nonneg j)
  have hdiff : DifferentiableOn ℂ (hSeries g) (ball (0 : ℂ) 1) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun j ↦ ?_) isOpen_ball
      (fun j ζ hζ ↦ hterm_le j ζ (ball_subset_closedBall hζ))
    exact (differentiableOn_eq4DualAtom hg (counterexampleNode_mem_ball j)).const_mul _
  have hcont : ContinuousOn (hSeries g) (closedBall (0 : ℂ) 1) := by
    refine continuousOn_tsum (fun j ↦ ?_) hu hterm_le
    exact continuousOn_const.mul (continuousOn_eq4DualAtom hg (counterexampleNode_mem_ball j))
  have hbcont : Continuous (fun θ : ℝ ↦ hSeries g (Complex.exp (Complex.I * (θ : ℂ)))) :=
    hcont.comp_continuous
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      fun θ ↦ by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal]
  have hzyg : IsPeriodicZygmund (fun θ : ℝ ↦ hSeries g (Complex.exp (Complex.I * (θ : ℂ)))) := by
    refine ⟨hbcont, 2 * A + 1, fun x h hh ↦ ?_⟩
    have hs : ∀ t : ℝ,
        Summable fun j : ℕ ↦ (counterexampleWeight j : ℂ) *
          eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (t : ℂ))) := fun t ↦
      Summable.of_norm_bounded hu fun j ↦ hterm_le j _ (by
        rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal])
    have hcd_sum :
        cSecondDiff (fun θ : ℝ ↦ hSeries g (Complex.exp (Complex.I * (θ : ℂ)))) x h =
          ∑' j : ℕ, (counterexampleWeight j : ℂ) *
            cSecondDiff (fun θ : ℝ ↦
              eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ)))) x h := by
      dsimp only [cSecondDiff, hSeries]
      rw [← tsum_mul_left (a := (2 : ℂ)), ← (hs (x + h)).tsum_sub ((hs x).mul_left 2),
        ← ((hs (x + h)).sub ((hs x).mul_left 2)).tsum_add (hs (x - h))]
      refine tsum_congr fun j ↦ by ring
    have hnorm_sum : Summable fun j : ℕ ↦
        ‖(counterexampleWeight j : ℂ) *
          cSecondDiff (fun θ : ℝ ↦
            eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ)))) x h‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (summable_counterexampleWeight.mul_right (A * h))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (counterexampleWeight_nonneg j)]
      exact mul_le_mul_of_nonneg_left
        (hA (counterexampleNode j) (counterexampleNode_mem_closedBall_half j) x h hh)
        (counterexampleWeight_nonneg j)
    have hsum_le : ∑' j : ℕ, ‖(counterexampleWeight j : ℂ) *
        cSecondDiff (fun θ : ℝ ↦
          eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ)))) x h‖ ≤
        ∑' j : ℕ, counterexampleWeight j * (A * h) := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_) hnorm_sum
        (summable_counterexampleWeight.mul_right (A * h))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (counterexampleWeight_nonneg j)]
      exact mul_le_mul_of_nonneg_left
        (hA (counterexampleNode j) (counterexampleNode_mem_closedBall_half j) x h hh)
        (counterexampleWeight_nonneg j)
    change ‖cSecondDiff (fun θ : ℝ ↦ hSeries g (Complex.exp (Complex.I * (θ : ℂ)))) x h‖ < _
    rw [hcd_sum]
    calc
      ‖∑' j : ℕ, (counterexampleWeight j : ℂ) *
          cSecondDiff (fun θ : ℝ ↦
            eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ)))) x h‖
        ≤ ∑' j : ℕ, ‖(counterexampleWeight j : ℂ) *
            cSecondDiff (fun θ : ℝ ↦
              eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ)))) x h‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' j : ℕ, counterexampleWeight j * (A * h) := hsum_le
      _ = (∑' j : ℕ, counterexampleWeight j) * (A * h) := tsum_mul_right
      _ ≤ 2 * (A * h) := mul_le_mul_of_nonneg_right tsum_counterexampleWeight_le (by positivity)
      _ = 2 * A * h := by ring
      _ < (2 * A + 1) * h := by rw [add_mul, one_mul]; exact lt_add_of_pos_right _ hh
  exact diskDualLipschitzClass_half_iff.mpr ⟨hdiff, hcont, hzyg⟩

private lemma diskFourierCoeff_hSeries_eq_eq4_coeff {g : ℂ → ℂ}
    (hg : g ∈ diskDualLipschitzClass (1 / 2)) (n : ℕ) :
    diskFourierCoeff (hSeries g) n =
      theorem3_2_eq4_coeff (fun _ ↦ 1) muCounterexample g n := by
  obtain ⟨M, hM0, hM⟩ := exists_unif_bound_eq4DualAtom hg
  let F : ℕ → ℝ → ℂ := fun j θ ↦
    Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
      ((counterexampleWeight j : ℂ) *
        eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ))))
  have hF_norm : ∀ j : ℕ, ∀ θ : ℝ, ‖F j θ‖ ≤ counterexampleWeight j * M := fun j θ ↦ by
    have hexp_n : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
      have harg : -Complex.I * (n : ℂ) * (θ : ℂ) = Complex.I * ((-(n : ℝ) * θ : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    have hζ_mem : Complex.exp (Complex.I * (θ : ℂ)) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal]
    dsimp only [F]
    rw [norm_mul, hexp_n, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (counterexampleWeight_nonneg j)]
    exact mul_le_mul_of_nonneg_left
      (hM (counterexampleNode j) (counterexampleNode_mem_closedBall_half j) _ hζ_mem)
      (counterexampleWeight_nonneg j)
  have hF_meas : ∀ j : ℕ,
      AEStronglyMeasurable (F j) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := fun j ↦ by
    refine Continuous.aestronglyMeasurable ?_
    have hc_atom : Continuous
        (fun θ : ℝ ↦ eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ)))) :=
      (continuousOn_eq4DualAtom hg (counterexampleNode_mem_ball j)).comp_continuous
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        fun θ ↦ by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal]
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (continuous_const.mul hc_atom)
  have hsum_F : HasSum (fun j ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F j θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          hSeries g (Complex.exp (Complex.I * (θ : ℂ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ ↦ counterexampleWeight j * M) hF_meas
      (fun j ↦ Filter.Eventually.of_forall fun θ _ ↦ hF_norm j θ)
      (Filter.Eventually.of_forall fun _ _ ↦ summable_counterexampleWeight.mul_right M)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ ↦ ?_)
    have hs : Summable fun j : ℕ ↦
        (counterexampleWeight j : ℂ) *
          eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ))) :=
      Summable.of_norm_bounded (summable_counterexampleWeight.mul_right M) fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (counterexampleWeight_nonneg j)]
        exact mul_le_mul_of_nonneg_left
          (hM (counterexampleNode j) (counterexampleNode_mem_closedBall_half j) _
            (by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal]))
          (counterexampleWeight_nonneg j)
    exact hs.hasSum.mul_left _
  have hcoeff_sum :
      diskFourierCoeff (hSeries g) n =
        ∑' j : ℕ, (counterexampleWeight j : ℂ) *
          theorem3_2_eq4_integrand (fun _ ↦ 1) g n (counterexampleNode j) := by
    rw [diskFourierCoeff_apply, ← (hsum_F.mul_left (2 * Real.pi : ℂ)⁻¹).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have hF_pull : (fun θ : ℝ ↦ F j θ) = fun θ : ℝ ↦
        (counterexampleWeight j : ℂ) * (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
          eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ)))) := by
      ext θ; dsimp only [F]; ring
    rw [hF_pull, intervalIntegral.integral_const_mul]
    calc
      (2 * Real.pi : ℂ)⁻¹ * ((counterexampleWeight j : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
              eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ))))
        = (counterexampleWeight j : ℂ) *
            diskFourierCoeff (eq4DualAtom g (counterexampleNode j)) n := by
          rw [diskFourierCoeff_apply]; ring
      _ = (counterexampleWeight j : ℂ) *
            theorem3_2_eq4_integrand (fun _ ↦ 1) g n (counterexampleNode j) := by
          rw [diskFourierCoeff_eq4DualAtom hg (counterexampleNode_mem_ball j)
            (counterexampleNode_ne_zero j) n]
  have hnorm_node : ∀ j : ℕ,
      ‖theorem3_2_eq4_integrand (fun _ ↦ 1) g n (counterexampleNode j)‖ ≤ M := fun j ↦ by
    rw [← diskFourierCoeff_eq4DualAtom hg (counterexampleNode_mem_ball j)
      (counterexampleNode_ne_zero j) n, diskFourierCoeff_apply, norm_mul]
    have h2pi_norm : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
    have hint_le :
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
            eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
          M * |2 * Real.pi - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
      have hexp_n : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
        have harg : -Complex.I * (n : ℂ) * (θ : ℂ) = Complex.I * ((-(n : ℝ) * θ : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_I_mul_ofReal]
      rw [norm_mul, hexp_n, one_mul]
      exact hM (counterexampleNode j) (counterexampleNode_mem_closedBall_half j) _
        (by rw [mem_closedBall_zero_iff, Complex.norm_exp_I_mul_ofReal])
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
    rw [h2pi_norm]
    calc
      (2 * Real.pi)⁻¹ *
          ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
              eq4DualAtom g (counterexampleNode j) (Complex.exp (Complex.I * (θ : ℂ)))‖
        ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = M := by field_simp [Real.two_pi_pos.ne']
  have hae_ball : ∀ᵐ w : ℂ ∂muCounterexample, w ∈ ball (0 : ℂ) 1 := by
    rw [MeasureTheory.ae_iff, muCounterexample_def]
    change (Measure.sum fun j : ℕ ↦
      ENNReal.ofReal (counterexampleWeight j) • Measure.dirac (counterexampleNode j))
      (ball (0 : ℂ) 1)ᶜ = 0
    rw [Measure.sum_apply _ measurableSet_ball.compl]
    have hzero_term : ∀ j : ℕ,
        (ENNReal.ofReal (counterexampleWeight j) • Measure.dirac (counterexampleNode j))
          (ball (0 : ℂ) 1)ᶜ = 0 := fun j ↦ by
      simp [smul_apply, indicator_of_notMem, counterexampleNode_mem_ball j]
    simp [hzero_term]
  have hint_sum : Integrable (theorem3_2_eq4_integrand (fun _ ↦ 1) g n) muCounterexample := by
    rw [muCounterexample_def]
    refine integrable_sum_measure
      (fun j ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((summable_counterexampleWeight.mul_right M).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_)
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (counterexampleWeight_nonneg j), smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hnorm_node j) (counterexampleWeight_nonneg j)
  rw [hcoeff_sum, theorem3_2_eq4_coeff_apply, Measure.restrict_eq_self_of_ae_mem hae_ball]
  rw [muCounterexample_def] at hint_sum ⊢
  rw [integral_sum_measure hint_sum]
  refine tsum_congr fun j ↦ ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (counterexampleWeight_nonneg j), Complex.real_smul]

/-! ### Non-vacuity and refutation of Theorem 3(2) -/

/-- All standing hypotheses of Theorem 3(2) hold simultaneously for $p = 1/2$, $K \equiv 1$,
and $\mu = \mathrm{muCounterexample}$, including `muCounterexample {0} = 0`. -/
theorem theorem3_2_counterexample_nonvacuous :
    (0 : ℝ) < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
    IsFiniteMeasure muCounterexample ∧
    IntegrableOn
      (fun w : ℂ ↦ (1 : ℂ) / (((1 - ‖w‖) ^ (1 / (1 / 2 : ℝ)) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) muCounterexample ∧
    muCounterexample ({0} : Set ℂ) = 0 :=
  ⟨by norm_num, by norm_num, isFiniteMeasure_muCounterexample, integrableOn_counterexample_weight,
    muCounterexample_zero_singleton⟩

/-- Every $g \in \widetilde{\Lambda}_{1/2}$ realizes the equation (4) moment sequence for
$K \equiv 1$ and $\mu = \mathrm{muCounterexample}$ as the Fourier coefficients of
$h \in \widetilde{\Lambda}_{1/2}$. -/
theorem theorem3_2_eq4_holds_for_counterexample :
    ∀ g ∈ diskDualLipschitzClass (1 / 2),
      ∃ h ∈ diskDualLipschitzClass (1 / 2),
        ∀ n : ℕ, diskFourierCoeff h n = theorem3_2_eq4_coeff (fun _ ↦ 1) muCounterexample g n :=
  fun g hg ↦ ⟨hSeries g, hSeries_mem_diskDualLipschitzClass hg,
    fun n ↦ diskFourierCoeff_hSeries_eq_eq4_coeff hg n⟩

/-- Explicit counterexample witnessing that the standing and equation (4) hypotheses of Theorem 3(2)
do not imply boundedness of $\mathcal{H}_{K,\mu}$ on `Complex.DiskHardySpace p`. -/
theorem exists_counterexample_theorem3_2_sufficiency :
    ∃ (p : ℝ) (K : ℂ → ℂ) (μ : Measure ℂ),
      0 < p ∧ p < 1 ∧
      IsFiniteMeasure μ ∧
      μ ({0} : Set ℂ) = 0 ∧
      IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ ∧
      (∀ g ∈ diskDualLipschitzClass p,
        ∃ h ∈ diskDualLipschitzClass p,
          ∀ n : ℕ, diskFourierCoeff h n = theorem3_2_eq4_coeff K μ g n) ∧
      ¬ IsBoundedHausdorffOnHardy p K μ :=
  ⟨1 / 2, fun _ ↦ 1, muCounterexample, by norm_num, by norm_num, isFiniteMeasure_muCounterexample,
    muCounterexample_zero_singleton, integrableOn_counterexample_weight,
    theorem3_2_eq4_holds_for_counterexample, not_isBoundedHausdorffOnHardy_muCounterexample⟩

/-- Refutation of the stated equivalence in Theorem 3(2) (`main.tex:314-321`) under all standing
and local hypotheses ($0 < p < 1$, `IsFiniteMeasure μ`, $\mu(\{0\}) = 0$, and weighted $L^1$
integrability). -/
theorem not_theorem3_2_iff :
    ¬ ∀ (p : ℝ), 0 < p → p < 1 →
      ∀ (K : ℂ → ℂ) (μ : Measure ℂ) [IsFiniteMeasure μ],
        μ {0} = 0 →
        IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ →
        (IsBoundedHausdorffOnHardy p K μ ↔
          ∀ g ∈ diskDualLipschitzClass p,
            ∃ h ∈ diskDualLipschitzClass p,
              ∀ n : ℕ, diskFourierCoeff h n = theorem3_2_eq4_coeff K μ g n) := by
  intro hforall
  obtain ⟨p, K, μ, hp0, hp1, hfin, hzero, hint, heq4, hnot⟩ :=
    exists_counterexample_theorem3_2_sufficiency
  exact hnot ((@hforall p hp0 hp1 K μ hfin hzero hint).mpr heq4)

end Papers.arxiv_2101_05227

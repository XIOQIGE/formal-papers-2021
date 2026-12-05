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
public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import PaperLib.Analysis.FunctionalSpaces.ZygmundClass
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import TauCeti.Analysis.Complex.Conformal.Moebius

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Definitions, Examples, and Bochner Evaluation for Disc Hausdorff Operators

This module formalizes the foundational definitions, preliminary remarks, and Bochner integral
evaluation lemmas from Section 1 and Section 2 of A. R. Mirotin, *Hausdorff Operators on Some
Spaces of Holomorphic Functions on the Unit Disc* (`arXiv:2101.05227`).

## Main declarations

* `Papers.«arxiv-2101.05227».diskInvolutiveMobius`: the involutive Möbius transformation
  $\varphi_w(z) = (w - z) / (1 - \overline{w} z)$ on the open unit disc $\mathbb{D}$, together
  with its involution, derivative, Schwarz–Pick distortion, and `TauCeti.unitDiscMoebius` bridge.
* `Papers.«arxiv-2101.05227».hausdorffOpVal`: the pointwise Hausdorff operator
  $(\mathcal{H}_{K,\mu} f)(z) = \int_{\mathbb{D}} K(w) f(\varphi_w(z))\, d\mu(w)$ (Definition 1).
* `Papers.«arxiv-2101.05227».discreteHausdorffOpVal` and
  `Papers.«arxiv-2101.05227».hausdorffOpVal_sum_dirac`: discrete Hausdorff operators
  $(\mathcal{H}_d f)(z) = \sum_{n=0}^\infty d_n f(\varphi_{w_n}(z))$ arising from atomic measures
  concentrated on a sequence $\{w_n\} \subset \mathbb{D}$ (Section 1 Example).
* `Papers.«arxiv-2101.05227».invariantDiskAreaMeasure`,
  `Papers.«arxiv-2101.05227».hausdorffBerezinOpVal`, and
  `Papers.«arxiv-2101.05227».not_exists_hausdorffBerezin_eq_reflection`: separation between
  Hausdorff–Berezin operators $\mathbb{K}f(z) = \int_{\mathbb{D}} K(w) f(\varphi_z(w))\, dH(w)$
  and discrete Hausdorff operators (Section 1 Remark).
* `Papers.«arxiv-2101.05227».bochner_integral_eval_of_continuous_eval` and
  `Papers.«arxiv-2101.05227».bochner_integral_eval_ae_of_weighted_l1`: pointwise and
  almost-everywhere evaluation of Bochner integrals in function spaces (repaired versions of
  Lemma 1; see `Papers.«arxiv-2101.05227».not_lemma1_bochner_integral_eval_ae` in
  `Lemma1Counterexample.lean` for a refutation of the literal unguarded statement).
* `Papers.«arxiv-2101.05227».diskDualLipschitzClass` and
  `Papers.«arxiv-2101.05227».mobius_numerator_pow_binomial`: the boundary Lipschitz–Zygmund class
  $\widetilde{\Lambda}_p$ ($0 < p < 1$) and the Laurent binomial expansion yielding the residue
  coefficient $n w^{n-1}(|w|^2 - 1)$ in Corollary 1.

## Source correspondence

* `main.tex` (`arXiv:2101.05227`):
  - Definition 1 (`main.tex:58-66`): `diskInvolutiveMobius`, `hausdorffOpVal`.
  - Example (`main.tex:70-74`): `discreteHausdorffOpVal`, `hausdorffOpVal_sum_dirac`.
  - Remark (`main.tex:78-82`): `invariantDiskAreaMeasure`, `hausdorffBerezinOpVal`,
    `not_exists_hausdorffBerezin_eq_reflection`.
  - Lemma 1 (`main.tex:93-108`, repaired evaluation statements):
    `bochner_integral_eval_of_continuous_eval`, `bochner_integral_eval_ae_of_weighted_l1`.
  - Definition of $\widetilde{\Lambda}_p$ (`main.tex:295-302`): `diskDualLipschitzClass`.
  - Corollary 1 residue formula (`main.tex:476`): `mobius_numerator_pow_binomial`.
-/

public section

namespace Papers.arxiv_2101_05227

open Complex MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-! ### Involutive Möbius transformations of the unit disc -/

/-- The involutive Möbius automorphism $\varphi_w(z) = (w - z) / (1 - \overline{w} z)$ of the
open unit disc $\mathbb{D}$ for $w \in \mathbb{D}$. -/
noncomputable def diskInvolutiveMobius (w z : ℂ) : ℂ :=
  (w - z) / (1 - starRingEnd ℂ w * z)

/-- Definitional unfolding of `diskInvolutiveMobius`. -/
theorem diskInvolutiveMobius_def (w : ℂ) :
    diskInvolutiveMobius w = fun z ↦ (w - z) / (1 - starRingEnd ℂ w * z) := by rfl

/-- Pointwise evaluation of `diskInvolutiveMobius`. -/
@[simp]
theorem diskInvolutiveMobius_apply (w z : ℂ) :
    diskInvolutiveMobius w z = (w - z) / (1 - starRingEnd ℂ w * z) := by rfl

theorem diskInvolutiveMobius_zero (z : ℂ) : diskInvolutiveMobius 0 z = -z := by
  simp [diskInvolutiveMobius_apply]

theorem diskInvolutiveMobius_self (w : ℂ) : diskInvolutiveMobius w w = 0 := by
  simp [diskInvolutiveMobius_apply]

theorem diskInvolutiveMobius_apply_zero (w : ℂ) : diskInvolutiveMobius w 0 = w := by
  simp [diskInvolutiveMobius_apply]

/-- Lower bound $\|1 - \overline{w} z\| \ge 1 - \|w\| \|z\|$. -/
theorem norm_one_sub_star_mul_ge (w z : ℂ) :
    1 - ‖w‖ * ‖z‖ ≤ ‖1 - starRingEnd ℂ w * z‖ := by
  have h1 : ‖(1 : ℂ)‖ - ‖starRingEnd ℂ w * z‖ ≤ ‖(1 : ℂ) - starRingEnd ℂ w * z‖ :=
    norm_sub_norm_le 1 (starRingEnd ℂ w * z)
  simpa [norm_mul] using h1

/-- For $w \in \mathbb{D}$ and $z \in \overline{\mathbb{D}}$, the denominator
$1 - \overline{w} z$ is nonzero. -/
theorem one_sub_star_mul_ne_zero {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - starRingEnd ℂ w * z ≠ 0 := by
  rw [mem_ball_zero_iff] at hw
  rw [mem_closedBall_zero_iff] at hz
  intro h0
  have hle := norm_one_sub_star_mul_ge w z
  rw [h0, norm_zero] at hle
  have hmul : ‖w‖ * ‖z‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg w)
  linarith

/-- Bridge to `TauCeti.unitDiscMoebius`: $\varphi_w(z) = -\text{unitDiscMoebius}(w, z)$. -/
theorem coe_unitDiscMoebius_eq_neg_diskInvolutiveMobius (w z : Complex.UnitDisc) :
    ((TauCeti.unitDiscMoebius w z : Complex.UnitDisc) : ℂ) =
      -diskInvolutiveMobius (w : ℂ) (z : ℂ) := by
  rw [TauCeti.coe_unitDiscMoebius, diskInvolutiveMobius_apply]
  ring

private lemma ofReal_norm_sq (u : ℂ) : ((‖u‖ ^ 2 : ℝ) : ℂ) = u * starRingEnd ℂ u := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- The Schwarz–Pick identity
$1 - \|\varphi_w(z)\|^2 = \frac{(1 - \|w\|^2)(1 - \|z\|^2)}{\|1 - \overline{w} z\|^2}$. -/
theorem one_sub_norm_sq_diskInvolutiveMobius {w z : ℂ}
    (hden : 1 - starRingEnd ℂ w * z ≠ 0) :
    1 - ‖diskInvolutiveMobius w z‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ w * z‖ ^ 2 := by
  have hden_norm : ‖1 - starRingEnd ℂ w * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  rw [diskInvolutiveMobius_apply, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden_norm)]
  congr 1
  rw [← Complex.ofReal_inj]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, ofReal_norm_sq,
    map_sub, map_one, map_mul, starRingEnd_self_apply]
  ring

/-- Each $\varphi_w$ ($w \in \mathbb{D}$) maps the open unit disc into itself. -/
theorem mapsTo_diskInvolutiveMobius {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    MapsTo (diskInvolutiveMobius w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz
  have hden := one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz)
  have hden_norm : ‖1 - starRingEnd ℂ w * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  rw [mem_ball_zero_iff] at hw hz ⊢
  have hpos : 0 < 1 - ‖diskInvolutiveMobius w z‖ ^ 2 := by
    rw [one_sub_norm_sq_diskInvolutiveMobius hden]
    refine div_pos (mul_pos ?_ ?_) (sq_pos_of_ne_zero hden_norm)
    · nlinarith [norm_nonneg w]
    · nlinarith [norm_nonneg z]
  nlinarith [norm_nonneg (diskInvolutiveMobius w z)]

/-- Involution property $\varphi_w(\varphi_w(z)) = z$ for $w, z \in \mathbb{D}$. -/
theorem diskInvolutiveMobius_involutive {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    diskInvolutiveMobius w (diskInvolutiveMobius w z) = z := by
  have hden1 : 1 - z * starRingEnd ℂ w ≠ 0 := by
    rw [mul_comm]
    exact one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz)
  have hden1' : 1 - starRingEnd ℂ w * z ≠ 0 :=
    one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz)
  rw [diskInvolutiveMobius_apply, diskInvolutiveMobius_apply]
  have hnum_eq : w - (w - z) / (1 - starRingEnd ℂ w * z) =
      (z * (1 - starRingEnd ℂ w * w)) / (1 - starRingEnd ℂ w * z) := by
    field_simp [hden1]
    ring
  have hden_eq : 1 - starRingEnd ℂ w * ((w - z) / (1 - starRingEnd ℂ w * z)) =
      (1 - starRingEnd ℂ w * w) / (1 - starRingEnd ℂ w * z) := by
    field_simp [hden1']
    ring
  have hww : 1 - starRingEnd ℂ w * w ≠ 0 :=
    one_sub_star_mul_ne_zero hw (ball_subset_closedBall hw)
  rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hden1', mul_div_cancel_right₀ _ hww]

/-- Pointwise complex derivative of $\varphi_w$ away from $1 - \overline{w} z = 0$. -/
theorem hasDerivAt_diskInvolutiveMobius (w p : ℂ) (hp : 1 - starRingEnd ℂ w * p ≠ 0) :
    HasDerivAt (diskInvolutiveMobius w)
      ((starRingEnd ℂ w * w - 1) / (1 - starRingEnd ℂ w * p) ^ 2) p := by
  have hnum0 : HasDerivAt (fun z : ℂ ↦ w - z) (0 - 1) p :=
    (hasDerivAt_const p w).sub (hasDerivAt_id p)
  have hnum : HasDerivAt (fun z : ℂ ↦ w - z) (-1) p := by
    rwa [zero_sub] at hnum0
  have hden0 : HasDerivAt (fun z : ℂ ↦ 1 - starRingEnd ℂ w * z) (0 - starRingEnd ℂ w * 1) p :=
    (hasDerivAt_const p (1 : ℂ)).sub ((hasDerivAt_id p).const_mul (starRingEnd ℂ w))
  have hden : HasDerivAt (fun z : ℂ ↦ 1 - starRingEnd ℂ w * z) (-starRingEnd ℂ w) p := by
    rwa [mul_one, zero_sub] at hden0
  have hq : HasDerivAt (fun z : ℂ ↦ (w - z) / (1 - starRingEnd ℂ w * z))
      ((-1 * (1 - starRingEnd ℂ w * p) - (w - p) * -starRingEnd ℂ w) /
        (1 - starRingEnd ℂ w * p) ^ 2) p := hnum.div hden hp
  have hval : (-1 * (1 - starRingEnd ℂ w * p) - (w - p) * -starRingEnd ℂ w) /
      (1 - starRingEnd ℂ w * p) ^ 2 =
        (starRingEnd ℂ w * w - 1) / (1 - starRingEnd ℂ w * p) ^ 2 := by
    field_simp [hp]
    ring
  rw [hval] at hq
  exact hq

/-- Complex derivative formula $\varphi_w'(z) = (\|w\|^2 - 1) / (1 - \overline{w} z)^2$. -/
theorem deriv_diskInvolutiveMobius {w z : ℂ} (hz : 1 - starRingEnd ℂ w * z ≠ 0) :
    deriv (diskInvolutiveMobius w) z =
      (((‖w‖ ^ 2 - 1 : ℝ) : ℂ)) / (1 - starRingEnd ℂ w * z) ^ 2 := by
  rw [(hasDerivAt_diskInvolutiveMobius w z hz).deriv]
  congr 1
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- Complex differentiability of $\varphi_w$ on $\mathbb{D}$ for $w \in \mathbb{D}$. -/
theorem differentiableOn_diskInvolutiveMobius {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (diskInvolutiveMobius w) (ball (0 : ℂ) 1) := by
  intro z hz
  have hden := one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz)
  exact (hasDerivAt_diskInvolutiveMobius w z hden).differentiableAt.differentiableWithinAt

/-- Conformal distortion identity $(1 - \|z\|^2)\|\varphi_w'(z)\| = 1 - \|\varphi_w(z)\|^2$. -/
theorem one_sub_norm_sq_mul_norm_deriv_diskInvolutiveMobius {w z : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (diskInvolutiveMobius w) z‖ =
      1 - ‖diskInvolutiveMobius w z‖ ^ 2 := by
  have hden := one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz)
  rw [deriv_diskInvolutiveMobius hden, one_sub_norm_sq_diskInvolutiveMobius hden,
    norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [mem_ball_zero_iff] at hw
  have hneg : ‖w‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg w]
  rw [abs_of_nonpos hneg]
  ring

/-- Uniform lower bound $1 - \|\varphi_w(z)\|^2 \ge \frac{1}{2}(1 - \|z\|^2)(1 - \|w\|)$
used in Theorems 2 and 3. -/
theorem one_sub_norm_sq_diskInvolutiveMobius_ge {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) * (1 - ‖z‖ ^ 2) * (1 - ‖w‖) ≤ 1 - ‖diskInvolutiveMobius w z‖ ^ 2 := by
  have hden := one_sub_star_mul_ne_zero hw (ball_subset_closedBall hz)
  have hden_norm : ‖1 - starRingEnd ℂ w * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  rw [one_sub_norm_sq_diskInvolutiveMobius hden]
  rw [mem_ball_zero_iff] at hw hz
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have hw1 : 0 < 1 - ‖w‖ := by linarith
  have hden_le : ‖1 - starRingEnd ℂ w * z‖ ≤ 1 + ‖w‖ := by
    calc
      ‖1 - starRingEnd ℂ w * z‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w * z‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ * ‖z‖ := by simp
      _ ≤ 1 + ‖w‖ * 1 := by gcongr
      _ = 1 + ‖w‖ := by ring
  have hden_sq : ‖1 - starRingEnd ℂ w * z‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
    gcongr
  have h1 : (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 + ‖w‖) ^ 2 ≤
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ w * z‖ ^ 2 :=
    div_le_div_of_nonneg_left (mul_nonneg (by nlinarith) hz2.le)
      (sq_pos_of_ne_zero hden_norm) hden_sq
  have h2 : (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 + ‖w‖) ^ 2 =
      ((1 - ‖w‖) / (1 + ‖w‖)) * (1 - ‖z‖ ^ 2) := by
    have hne : 1 + ‖w‖ ≠ 0 := by linarith
    field_simp [hne]
    ring
  have h3 : (1 / 2 : ℝ) * (1 - ‖w‖) ≤ (1 - ‖w‖) / (1 + ‖w‖) := by
    have hinv : (1 / 2 : ℝ) ≤ (1 + ‖w‖)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (by linarith) (by linarith)
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left hinv hw1.le
  nlinarith

/-! ### Definition 1, Example, and Remark -/

/-- Pointwise evaluation of the Hausdorff operator $(\mathcal{H}_{K,\mu} f)(z) =
\int_{\mathbb{D}} K(w) f(\varphi_w(z))\, d\mu(w)$ on the unit disc (Definition 1). -/
noncomputable def hausdorffOpVal (K : ℂ → ℂ) (μ : Measure ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w in ball (0 : ℂ) 1, K w * f (diskInvolutiveMobius w z) ∂μ

/-- Definitional unfolding of `hausdorffOpVal`. -/
theorem hausdorffOpVal_def (K : ℂ → ℂ) (μ : Measure ℂ) (f : ℂ → ℂ) :
    hausdorffOpVal K μ f =
      fun z ↦ ∫ w in ball (0 : ℂ) 1, K w * f (diskInvolutiveMobius w z) ∂μ := by rfl

/-- Pointwise evaluation formula for `hausdorffOpVal`. -/
@[simp]
theorem hausdorffOpVal_apply (K : ℂ → ℂ) (μ : Measure ℂ) (f : ℂ → ℂ) (z : ℂ) :
    hausdorffOpVal K μ f z =
      ∫ w in ball (0 : ℂ) 1, K w * f (diskInvolutiveMobius w z) ∂μ := by rfl

theorem hausdorffOpVal_zero (K : ℂ → ℂ) (μ : Measure ℂ) (z : ℂ) :
    hausdorffOpVal K μ 0 z = 0 := by
  simp [hausdorffOpVal_apply]

theorem hausdorffOpVal_add (K : ℂ → ℂ) (μ : Measure ℂ) {f g : ℂ → ℂ} {z : ℂ}
    (hf : IntegrableOn (fun w ↦ K w * f (diskInvolutiveMobius w z)) (ball (0 : ℂ) 1) μ)
    (hg : IntegrableOn (fun w ↦ K w * g (diskInvolutiveMobius w z)) (ball (0 : ℂ) 1) μ) :
    hausdorffOpVal K μ (f + g) z = hausdorffOpVal K μ f z + hausdorffOpVal K μ g z := by
  simp only [hausdorffOpVal_apply, Pi.add_apply, mul_add]
  exact integral_add hf hg

theorem hausdorffOpVal_smul (K : ℂ → ℂ) (μ : Measure ℂ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    hausdorffOpVal K μ (c • f) z = c * hausdorffOpVal K μ f z := by
  simp only [hausdorffOpVal_apply, Pi.smul_apply, smul_eq_mul]
  have h : (fun w ↦ K w * (c * f (diskInvolutiveMobius w z))) =
      fun w ↦ c * (K w * f (diskInvolutiveMobius w z)) := by
    ext w
    ring
  rw [h, integral_const_mul]

/-- Pointwise evaluation of the dilated identity-approximation Hausdorff operator
$(\mathcal{H}_\varepsilon f)(z) = \int_{\mathbb{D}} K(w)
(f \circ \varphi_{\varepsilon w})^\triangle(z)\, d\mu(w) =
\int_{\mathbb{D}} K(w) f(\varphi_{\varepsilon w}(-z))\, d\mu(w)$ for $0 < \varepsilon < 1$
(Section 3, eq. (12)). -/
noncomputable def approxHausdorffOpVal (K : ℂ → ℂ) (μ : Measure ℂ) (ε : ℝ) (f : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  ∫ w in ball (0 : ℂ) 1, K w * f (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) ∂μ

/-- Definitional unfolding of `approxHausdorffOpVal`. -/
theorem approxHausdorffOpVal_def (K : ℂ → ℂ) (μ : Measure ℂ) (ε : ℝ) (f : ℂ → ℂ) :
    approxHausdorffOpVal K μ ε f =
      fun z ↦ ∫ w in ball (0 : ℂ) 1, K w * f (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) ∂μ := by
  rfl

/-- Pointwise evaluation formula for `approxHausdorffOpVal`. -/
@[simp]
theorem approxHausdorffOpVal_apply (K : ℂ → ℂ) (μ : Measure ℂ) (ε : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    approxHausdorffOpVal K μ ε f z =
      ∫ w in ball (0 : ℂ) 1, K w * f (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) ∂μ := by
  rfl

/-- Discrete Hausdorff operator $(\mathcal{H}_d f)(z) = \sum_{n=0}^\infty d_n f(\varphi_{w_n}(z))$
for a sequence of nodes $\{w_n\} \subset \mathbb{D}$ and weights $\{d_n\}$ (Section 1 Example). -/
noncomputable def discreteHausdorffOpVal (d : ℕ → ℂ) (w : ℕ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, d n * f (diskInvolutiveMobius (w n) z)

/-- Definitional unfolding of `discreteHausdorffOpVal`. -/
theorem discreteHausdorffOpVal_def (d : ℕ → ℂ) (w : ℕ → ℂ) (f : ℂ → ℂ) :
    discreteHausdorffOpVal d w f =
      fun z ↦ ∑' n : ℕ, d n * f (diskInvolutiveMobius (w n) z) := by rfl

/-- Pointwise evaluation formula for `discreteHausdorffOpVal`. -/
@[simp]
theorem discreteHausdorffOpVal_apply (d : ℕ → ℂ) (w : ℕ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    discreteHausdorffOpVal d w f z = ∑' n : ℕ, d n * f (diskInvolutiveMobius (w n) z) := by rfl

/-- When $\mu = \sum_{n=0}^\infty c_n \delta_{w_n}$ is concentrated on a sequence
$\{w_n\} \subset \mathbb{D}$ with $c_n \ge 0$, `hausdorffOpVal K μ f z` reduces to the discrete
Hausdorff operator `discreteHausdorffOpVal (fun n ↦ K (w n) * c n) w f z`. -/
theorem hausdorffOpVal_sum_dirac {K : ℂ → ℂ} {w : ℕ → ℂ} (hw : ∀ n, w n ∈ ball (0 : ℂ) 1)
    {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {f : ℂ → ℂ} {z : ℂ}
    (hsum : Summable (fun n ↦ ‖K (w n) * f (diskInvolutiveMobius (w n) z)‖ * c n)) :
    hausdorffOpVal K (Measure.sum fun n ↦ ENNReal.ofReal (c n) • Measure.dirac (w n)) f z =
      discreteHausdorffOpVal (fun n ↦ K (w n) * (c n : ℂ)) w f z := by
  let μ := Measure.sum fun n ↦ ENNReal.ofReal (c n) • Measure.dirac (w n)
  let g : ℂ → ℂ := fun u ↦ K u * f (diskInvolutiveMobius u z)
  have hint : Integrable g μ := by
    refine integrable_sum_measure (fun n ↦ ?_) (hsum.congr fun n ↦ ?_)
    · by_cases hcn : c n = 0
      · rw [hcn, ENNReal.ofReal_zero, zero_smul]
        exact integrable_zero_measure
      · refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
        exact integrable_dirac (by simp)
    · rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc n),
        smul_eq_mul, mul_comm]
  have hrestrict : μ.restrict (ball (0 : ℂ) 1) = μ := by
    ext s hs
    simp only [μ, Measure.restrict_apply hs, Measure.sum_apply _ (hs.inter measurableSet_ball),
      Measure.sum_apply _ hs, smul_apply, Measure.dirac_apply' _ (hs.inter measurableSet_ball),
      Measure.dirac_apply' _ hs, smul_eq_mul]
    congr 1
    ext n
    by_cases hwn : w n ∈ s
    · simp [hwn, hw n]
    · simp [hwn]
  rw [hausdorffOpVal_apply, hrestrict, integral_sum_measure hint]
  simp only [discreteHausdorffOpVal_apply, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (hc _), real_smul, g]
  congr 1
  ext n
  ring

/-- The Möbius-invariant area measure $dH(w) = (1 - |w|^2)^{-2}\, dA(w)$ on $\mathbb{D}$
(Section 1 Remark). -/
noncomputable def invariantDiskAreaMeasure : Measure ℂ :=
  Complex.diskAreaMeasure.withDensity (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-2 : ℝ)))

/-- Pointwise evaluation of the Hausdorff–Berezin operator
$\mathbb{K} f(z) = \int_{\mathbb{D}} K(w) f(\varphi_z(w))\, dH(w)$ (Section 1 Remark). -/
noncomputable def hausdorffBerezinOpVal (K : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w in ball (0 : ℂ) 1, K w * f (diskInvolutiveMobius z w) ∂invariantDiskAreaMeasure

/-- The class of Hausdorff–Berezin operators $\mathbb{K}$ does not contain the discrete Hausdorff
reflection operator $f \mapsto f \circ \varphi_0$ (corresponding to $d_0 = 1, w_0 = 0$) for any
$K \in L^1(\mathbb{D}, dH)$ (Section 1 Remark). -/
theorem not_exists_hausdorffBerezin_eq_reflection :
    ¬ ∃ K : ℂ → ℂ, IntegrableOn K (ball (0 : ℂ) 1) invariantDiskAreaMeasure ∧
      ∀ (n : ℕ) (z : ℂ), z ∈ ball (0 : ℂ) 1 →
        hausdorffBerezinOpVal K (fun u ↦ u ^ n) z =
          discreteHausdorffOpVal (fun k ↦ if k = 0 then (1 : ℂ) else 0) (fun _ ↦ (0 : ℂ))
            (fun u ↦ u ^ n) z := by
  rintro ⟨K, hK, heq⟩
  have hrefl : ∀ (n : ℕ) (z : ℂ),
      discreteHausdorffOpVal (fun k ↦ if k = 0 then (1 : ℂ) else 0) (fun _ ↦ (0 : ℂ))
        (fun u ↦ u ^ n) z = (-z) ^ n := by
    intro n z
    rw [discreteHausdorffOpVal_apply, tsum_eq_single 0]
    · simp
    · intro k hk
      simp [hk]
  have hK0 : ∫ w in ball (0 : ℂ) 1, K w ∂invariantDiskAreaMeasure = 1 := by
    have h0 := heq 0 0 (mem_ball_self zero_lt_one)
    rw [hrefl] at h0
    simpa [hausdorffBerezinOpVal] using h0
  have hKn : ∀ n : ℕ, 1 ≤ n →
      ∫ w in ball (0 : ℂ) 1, K w * w ^ n ∂invariantDiskAreaMeasure = 0 := by
    intro n hn
    have hn0 := heq n 0 (mem_ball_self zero_lt_one)
    rw [hrefl, neg_zero, zero_pow (by omega)] at hn0
    have hneg_zero : ∫ w in ball (0 : ℂ) 1, K w * (-w) ^ n ∂invariantDiskAreaMeasure = 0 := by
      simpa [hausdorffBerezinOpVal] using hn0
    have hrew : (fun w : ℂ ↦ K w * w ^ n) =
        fun w : ℂ ↦ (-1 : ℂ) ^ n * (K w * (-w) ^ n) := by
      ext w
      calc
        K w * w ^ n = K w * ((-1 : ℂ) * (-w)) ^ n := by ring
        _ = (-1 : ℂ) ^ n * (K w * (-w) ^ n) := by rw [mul_pow]; ring
    rw [hrew, integral_const_mul, hneg_zero, mul_zero]
  let z₀ : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    simp only [z₀, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have h1 := heq 1 z₀ hz₀
  rw [hrefl, pow_one] at h1
  have hseries : ∀ w ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ K w * (((-3 / 4 : ℂ) * (1 / 2 : ℂ) ^ k) * w ^ (k + 1)))
        (K w * (diskInvolutiveMobius z₀ w - z₀)) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have hq : ‖(1 / 2 : ℂ) * w‖ < 1 := by
      rw [norm_mul]
      simp only [one_div, norm_inv, norm_ofNat]
      linarith
    have hgeom := hasSum_geometric_of_norm_lt_one hq
    have halg : diskInvolutiveMobius z₀ w - z₀ =
        ((3 / 4 : ℂ) * (-w)) * (1 - (1 / 2 : ℂ) * w)⁻¹ := by
      have hz₀_star : starRingEnd ℂ z₀ = (1 / 2 : ℂ) := by
        simp only [z₀, Complex.conj_ofReal]
        norm_num
      rw [diskInvolutiveMobius_apply, hz₀_star]
      have hden : 1 - (1 / 2 : ℂ) * w ≠ 0 := by
        intro h0
        have := congrArg norm h0
        simp only [norm_zero] at this
        have hle := norm_one_sub_star_mul_ge (1 / 2 : ℂ) w
        rw [starRingEnd_apply] at hle
        simp only [star_div₀, star_one, star_ofNat, norm_div, norm_one, norm_ofNat] at hle
        linarith
      have hden2 : 2 - w ≠ 0 := by
        intro h0
        have hw2 : w = 2 := (sub_eq_zero.mp h0).symm
        rw [hw2, norm_ofNat] at hw
        norm_num at hw
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      simp only [z₀]
      push_cast
      field_simp [hden, hden2, h2]
      ring
    rw [halg]
    have hmul := hgeom.mul_left (K w * ((3 / 4 : ℂ) * (-w)))
    rw [mul_assoc] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    rw [mul_pow]
    ring
  have hdom : ∀ (k : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) 1 →
      ‖K w * (((-3 / 4 : ℂ) * (1 / 2 : ℂ) ^ k) * w ^ (k + 1))‖ ≤
        ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * ‖K w‖ := by
    intro k w hw
    rw [mem_ball_zero_iff] at hw
    simp only [norm_mul, norm_pow, one_div, norm_inv, norm_ofNat]
    have hwpow : ‖w‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw.le
    have hconst : ‖(-3 : ℂ) / 4‖ = 3 / 4 := by
      rw [norm_div, norm_neg, norm_ofNat, norm_ofNat]
    rw [hconst]
    have hnonneg : 0 ≤ (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k * ‖K w‖ := by positivity
    calc
      ‖K w‖ * ((3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k * ‖w‖ ^ (k + 1))
        ≤ ‖K w‖ * ((3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k * 1) := by gcongr
      _ = (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k * ‖K w‖ := by ring
  have hsum_dom_pt : ∀ w : ℂ, Summable (fun k : ℕ ↦ ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * ‖K w‖) :=
    fun w ↦
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 / 4)).mul_right _
  have htsum_eq : (fun w : ℂ ↦ ∑' k : ℕ, ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * ‖K w‖) =
      fun w : ℂ ↦ (3 / 2 : ℝ) * ‖K w‖ := by
    ext w
    rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hae_series : ∀ᵐ w ∂invariantDiskAreaMeasure.restrict (ball (0 : ℂ) 1),
      HasSum (fun k : ℕ ↦ K w * (((-3 / 4 : ℂ) * (1 / 2 : ℂ) ^ k) * w ^ (k + 1)))
        (K w * (diskInvolutiveMobius z₀ w - z₀)) := by
    rw [ae_restrict_iff' measurableSet_ball]
    exact Filter.Eventually.of_forall hseries
  have hae_dom : ∀ k : ℕ, ∀ᵐ w ∂invariantDiskAreaMeasure.restrict (ball (0 : ℂ) 1),
      ‖K w * (((-3 / 4 : ℂ) * (1 / 2 : ℂ) ^ k) * w ^ (k + 1))‖ ≤
        ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * ‖K w‖ := by
    intro k
    rw [ae_restrict_iff' measurableSet_ball]
    exact Filter.Eventually.of_forall (hdom k)
  have hint_term : ∀ k : ℕ,
      AEStronglyMeasurable (fun w ↦ K w * (((-3 / 4 : ℂ) * (1 / 2 : ℂ) ^ k) * w ^ (k + 1)))
        (invariantDiskAreaMeasure.restrict (ball (0 : ℂ) 1)) := by
    intro k
    exact hK.1.mul ((continuous_const.mul (continuous_id.pow (k + 1))).aestronglyMeasurable)
  have htsum_int := hasSum_integral_of_dominated_convergence
    (fun k w ↦ ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * ‖K w‖) hint_term hae_dom
    (Filter.Eventually.of_forall hsum_dom_pt)
    (by rw [htsum_eq]; exact hK.norm.const_mul (3 / 2)) hae_series
  have hzero_terms : ∀ k : ℕ,
      ∫ w in ball (0 : ℂ) 1, K w * (((-3 / 4 : ℂ) * (1 / 2 : ℂ) ^ k) * w ^ (k + 1))
        ∂invariantDiskAreaMeasure = 0 := by
    intro k
    have hrew : (fun w ↦ K w * (((-3 / 4 : ℂ) * (1 / 2 : ℂ) ^ k) * w ^ (k + 1))) =
        fun w ↦ ((-3 / 4 : ℂ) * (1 / 2 : ℂ) ^ k) * (K w * w ^ (k + 1)) := by
      ext w
      ring
    rw [hrew, integral_const_mul, hKn (k + 1) (by omega), mul_zero]
  have hdiff_zero :
      ∫ w in ball (0 : ℂ) 1, K w * (diskInvolutiveMobius z₀ w - z₀)
        ∂invariantDiskAreaMeasure = 0 := by
    have hts := htsum_int.tsum_eq
    simp only [hzero_terms, tsum_zero] at hts
    exact hts.symm
  have hint_prod : IntegrableOn (fun w ↦ K w * diskInvolutiveMobius z₀ w) (ball (0 : ℂ) 1)
      invariantDiskAreaMeasure := by
    have hcomm : (fun w ↦ K w * diskInvolutiveMobius z₀ w) =
        fun w ↦ diskInvolutiveMobius z₀ w * K w := by
      ext w
      ring
    rw [hcomm]
    refine Integrable.bdd_mul (c := (1 : ℝ)) hK ?_ ?_
    · exact ((differentiableOn_diskInvolutiveMobius hz₀).continuousOn.aestronglyMeasurable
        measurableSet_ball)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      exact (mem_ball_zero_iff.mp (mapsTo_diskInvolutiveMobius hz₀ hw)).le
  have hint_const : IntegrableOn (fun w ↦ K w * z₀) (ball (0 : ℂ) 1) invariantDiskAreaMeasure :=
    hK.mul_const z₀
  have hsub_int :
      ∫ w in ball (0 : ℂ) 1, K w * (diskInvolutiveMobius z₀ w - z₀) ∂invariantDiskAreaMeasure =
        (∫ w in ball (0 : ℂ) 1, K w * diskInvolutiveMobius z₀ w ∂invariantDiskAreaMeasure) -
          (∫ w in ball (0 : ℂ) 1, K w * z₀ ∂invariantDiskAreaMeasure) := by
    have hrew : (fun w ↦ K w * (diskInvolutiveMobius z₀ w - z₀)) =
        fun w ↦ K w * diskInvolutiveMobius z₀ w - K w * z₀ := by
      ext w
      ring
    rw [hrew]
    exact integral_sub hint_prod hint_const
  rw [hsub_int] at hdiff_zero
  have hc : ∫ w in ball (0 : ℂ) 1, K w * z₀ ∂invariantDiskAreaMeasure = z₀ := by
    rw [integral_mul_const, hK0, one_mul]
  rw [hc] at hdiff_zero
  have hval :
      ∫ w in ball (0 : ℂ) 1, K w * diskInvolutiveMobius z₀ w ∂invariantDiskAreaMeasure = z₀ :=
    sub_eq_zero.mp hdiff_zero
  have h1' :
      ∫ w in ball (0 : ℂ) 1, K w * diskInvolutiveMobius z₀ w ∂invariantDiskAreaMeasure = -z₀ := by
    simpa [hausdorffBerezinOpVal] using h1
  rw [hval] at h1'
  have : z₀ = 0 := by
    have := congrArg (fun u : ℂ ↦ u + z₀) h1'
    simp only [neg_add_cancel] at this
    linear_combination (1 / 2 : ℂ) * this
  simp [z₀] at this

/-! ### Lemma 1: Pointwise and a.e. evaluation of Bochner integrals -/

/-- Pointwise evaluation of a Bochner integral in a Banach space equipped with continuous point
evaluation functionals (Lemma 1 in the continuous-evaluation setting of Theorems 2, 3, 4, 5). -/
theorem bochner_integral_eval_of_continuous_eval {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (ev : F →L[ℂ] ℂ) {Φ : Ω → F}
    (hΦ : Integrable Φ μ) :
    ev (∫ w, Φ w ∂μ) = ∫ w, ev (Φ w) ∂μ :=
  (ev.integral_comp_comm hΦ).symm

/-- Almost-everywhere evaluation of a Bochner integral in a Banach function space (including
`MeasureTheory.Lp` spaces) whose norm dominates a positively weighted $L^1(X, m)$ norm and whose
integrand is jointly measurable on $\Omega \times X$ (repaired Lemma 1; derives Fubini product
integrability via Tonelli rather than assuming it). -/
theorem bochner_integral_eval_ae_of_weighted_l1 {Ω X F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (eval : F → X → ℂ)
    (heval_add : ∀ f g : F, eval (f + g) =ᵐ[m] fun z ↦ eval f z + eval g z)
    (heval_smul : ∀ (c : ℂ) (f : F), eval (c • f) =ᵐ[m] fun z ↦ c * eval f z)
    (hmeas : ∀ f : F, AEStronglyMeasurable (eval f) m)
    {W : X → ℝ} (hW_meas : Measurable W) (hW_nonneg : ∀ z, 0 ≤ W z)
    (hW_pos : ∀ᵐ z ∂m, 0 < W z)
    {C : ℝ}
    (hdom : ∀ f : F,
      Integrable (fun z ↦ W z * ‖eval f z‖) m ∧ ∫ z, W z * ‖eval f z‖ ∂m ≤ C * ‖f‖)
    {Φ : Ω → F} (hΦ : Integrable Φ μ)
    {Ffun : Ω → X → ℂ} (hrep : ∀ᵐ w ∂μ, eval (Φ w) =ᵐ[m] Ffun w)
    (hjoint : AEStronglyMeasurable (Function.uncurry Ffun) (μ.prod m)) :
    ∀ᵐ z ∂m, eval (∫ w, Φ w ∂μ) z = ∫ w, Ffun w z ∂μ := by
  have hWC_meas : Measurable (fun z : X ↦ (W z : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hW_meas
  have hint_el : ∀ f : F, Integrable (fun z ↦ (W z : ℂ) * eval f z) m := by
    intro f
    have hm : AEStronglyMeasurable (fun z ↦ (W z : ℂ) * eval f z) m :=
      hWC_meas.aestronglyMeasurable.mul (hmeas f)
    refine (hdom f).1.mono' hm (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW_nonneg z)]
  have hg_meas :
      AEStronglyMeasurable (Function.uncurry fun w z ↦ (W z : ℂ) * Ffun w z) (μ.prod m) :=
    (hWC_meas.comp measurable_snd).aestronglyMeasurable.mul hjoint
  have hFub :
      Integrable (Function.uncurry fun w z ↦ (W z : ℂ) * Ffun w z) (μ.prod m) := by
    refine (integrable_prod_iff hg_meas).mpr ⟨?_, ?_⟩
    · filter_upwards [hrep] with w hw
      exact (hint_el (Φ w)).congr (hw.mono fun z hz ↦ by dsimp only; rw [hz]; rfl)
    · have hnorm_meas : AEStronglyMeasurable
          (fun w ↦ ∫ z, ‖Function.uncurry (fun w' z' ↦ (W z' : ℂ) * Ffun w' z') (w, z)‖ ∂m)
          μ := hg_meas.norm.integral_prod_right'
      refine (hΦ.norm.const_mul C).mono' hnorm_meas ?_
      filter_upwards [hrep] with w hw
      have hnn : 0 ≤ ∫ z, ‖(W z : ℂ) * Ffun w z‖ ∂m := integral_nonneg fun _ ↦ norm_nonneg _
      simp only [Function.uncurry_apply_pair]
      rw [Real.norm_of_nonneg hnn]
      calc
        ∫ z, ‖(W z : ℂ) * Ffun w z‖ ∂m
          = ∫ z, W z * ‖eval (Φ w) z‖ ∂m := by
              refine integral_congr_ae (hw.mono fun z hz ↦ ?_)
              dsimp only
              rw [← hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW_nonneg z)]
        _ ≤ C * ‖Φ w‖ := (hdom (Φ w)).2
  let hset_clm : ∀ (s : Set X), MeasurableSet s → F →L[ℂ] ℂ := fun s hs ↦
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ z in s, (W z : ℂ) * eval f z ∂m
        map_add' := fun f g ↦ by
          have hrew : (fun z ↦ (W z : ℂ) * eval (f + g) z) =ᵐ[m.restrict s]
              fun z ↦ (W z : ℂ) * eval f z + (W z : ℂ) * eval g z := by
            filter_upwards [ae_restrict_of_ae (heval_add f g)] with z hz
            rw [hz, mul_add]
          rw [integral_congr_ae hrew]
          exact integral_add (hint_el f).integrableOn (hint_el g).integrableOn
        map_smul' := fun c f ↦ by
          have hrew : (fun z ↦ (W z : ℂ) * eval (c • f) z) =ᵐ[m.restrict s]
              fun z ↦ c * ((W z : ℂ) * eval f z) := by
            filter_upwards [ae_restrict_of_ae (heval_smul c f)] with z hz
            rw [hz]
            ring
          rw [integral_congr_ae hrew, RingHom.id_apply, smul_eq_mul, integral_const_mul] }
      C fun f ↦ by
        calc
          ‖∫ z in s, (W z : ℂ) * eval f z ∂m‖
            ≤ ∫ z in s, ‖(W z : ℂ) * eval f z‖ ∂m := norm_integral_le_integral_norm _
          _ = ∫ z in s, W z * ‖eval f z‖ ∂m := by
              refine setIntegral_congr_fun hs fun z _ ↦ ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW_nonneg z)]
          _ ≤ ∫ z, W z * ‖eval f z‖ ∂m :=
              setIntegral_le_integral (hdom f).1
                (Filter.Eventually.of_forall fun z ↦ mul_nonneg (hW_nonneg z) (norm_nonneg _))
          _ ≤ C * ‖f‖ := (hdom f).2
  have hint_diff :
      Integrable (fun z ↦ (W z : ℂ) * (eval (∫ w, Φ w ∂μ) z - ∫ w, Ffun w z ∂μ)) m := by
    have hrew : (fun z ↦ (W z : ℂ) * (eval (∫ w, Φ w ∂μ) z - ∫ w, Ffun w z ∂μ)) =
        fun z ↦ (W z : ℂ) * eval (∫ w, Φ w ∂μ) z -
          ∫ w, Function.uncurry (fun w' z' ↦ (W z' : ℂ) * Ffun w' z') (w, z) ∂μ := by
      ext z
      simp only [Function.uncurry, mul_sub, integral_const_mul]
    rw [hrew]
    exact (hint_el (∫ w, Φ w ∂μ)).sub hFub.integral_prod_right
  have hae_prod_zero :
      (fun z ↦ (W z : ℂ) * (eval (∫ w, Φ w ∂μ) z - ∫ w, Ffun w z ∂μ)) =ᵐ[m] 0 := by
    refine hint_diff.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
    have hrew : (fun z ↦ (W z : ℂ) * (eval (∫ w, Φ w ∂μ) z - ∫ w, Ffun w z ∂μ)) =
        fun z ↦ (W z : ℂ) * eval (∫ w, Φ w ∂μ) z -
          (W z : ℂ) * ∫ w, Ffun w z ∂μ := by
      ext z
      ring
    rw [hrew, integral_sub (hint_el _).integrableOn]
    · have hcomm0 := ((hset_clm s hs).integral_comp_comm hΦ).symm
      have hcomm : ∫ z in s, (W z : ℂ) * eval (∫ w, Φ w ∂μ) z ∂m =
          ∫ w, ∫ z in s, (W z : ℂ) * Ffun w z ∂m ∂μ := by
        change (hset_clm s hs) (∫ w, Φ w ∂μ) = _
        rw [hcomm0]
        change (∫ w, ∫ z in s, (W z : ℂ) * eval (Φ w) z ∂m ∂μ) = _
        refine integral_congr_ae (hrep.mono fun w hw ↦ ?_)
        refine integral_congr_ae ((ae_restrict_of_ae hw).mono fun z hz ↦ ?_)
        dsimp only
        rw [hz]
      have hswap : ∫ w, ∫ z in s, (W z : ℂ) * Ffun w z ∂m ∂μ =
          ∫ z in s, ∫ w, (W z : ℂ) * Ffun w z ∂μ ∂m := by
        refine integral_integral_swap ?_
        exact hFub.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
      rw [hcomm, hswap]
      have hinner : ∫ z in s, ∫ w, (W z : ℂ) * Ffun w z ∂μ ∂m =
          ∫ z in s, (W z : ℂ) * ∫ w, Ffun w z ∂μ ∂m := by
        refine setIntegral_congr_fun hs fun z _ ↦ ?_
        exact integral_const_mul _ _
      rw [hinner, sub_self]
    · have hswap_int : Integrable (fun z ↦ ∫ w, (W z : ℂ) * Ffun w z ∂μ) (m.restrict s) :=
        (hFub.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_right
      refine hswap_int.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      exact integral_const_mul _ _
  filter_upwards [hae_prod_zero, hW_pos] with z hz hWz
  have hWzC : (W z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWz.ne'
  simp only [Pi.zero_apply, mul_eq_zero, hWzC, false_or, sub_eq_zero] at hz
  exact hz

/-! ### Boundary Lipschitz–Zygmund class $\widetilde{\Lambda}_p$ and Corollary 1 residue -/

/-- A $2\pi$-periodic function $\varphi : \mathbb{R} \to \mathbb{C}$ belongs to the real-line
Hölder class $\Lambda_\alpha$ ($0 < \alpha < 1$) if $|\varphi(x) - \varphi(y)| \le M |x - y|^\alpha$
for all $x, y \in \mathbb{R}$. -/
def IsPeriodicHolder (α : ℝ) (φ : ℝ → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℝ, ‖φ x - φ y‖ ≤ M * |x - y| ^ α

/-- A $2\pi$-periodic function $\varphi : \mathbb{R} \to \mathbb{C}$ belongs to the Zygmund class
$\Lambda_*$ if $\varphi$ is continuous and there is a constant $A$ such that
$|\varphi(x + h) - 2\varphi(x) + \varphi(x - h)| < A h$ for all $x \in \mathbb{R}$
and $h > 0$ (`main.tex:297-302`). -/
def IsPeriodicZygmund (φ : ℝ → ℂ) : Prop :=
  Continuous φ ∧ ∃ A : ℝ, ∀ x h : ℝ, 0 < h → ‖φ (x + h) - 2 * φ x + φ (x - h)‖ < A * h

/-- The boundary smoothness class $\widetilde{\Lambda}_p$ ($0 < p < 1$) of holomorphic functions $g$
on $\mathbb{D}$ continuous on $\overline{\mathbb{D}}$ whose $(n-1)$-th angular derivative
(with $n = \lfloor 1/p \rfloor$) lies in $\Lambda_{\{1/p\}}$ when $1/p \notin \{2, 3, \dots\}$
and whose $(m - 2)$-th angular derivative lies in $\Lambda_*$ when $1/p = m \in \{2, 3, \dots\}$
(`main.tex:295-302`). -/
def diskDualLipschitzClass (p : ℝ) : Set (ℂ → ℂ) :=
  {g : ℂ → ℂ |
    DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧
    ContinuousOn g (closedBall (0 : ℂ) 1) ∧
    let m : ℕ := Int.toNat ⌊1 / p⌋
    let bdry : ℝ → ℂ := fun θ : ℝ ↦ g (Complex.exp (Complex.I * (θ : ℂ)))
    if 1 / p = (m : ℝ) ∧ 2 ≤ m then
      ContDiff ℝ (m - 2) bdry ∧ IsPeriodicZygmund (iteratedDeriv (m - 2) bdry)
    else
      ContDiff ℝ (m - 1) bdry ∧
        IsPeriodicHolder (1 / p - (m : ℝ)) (iteratedDeriv (m - 1) bdry)}

/-- Algebraic Laurent expansion of $((w z - 1)/(z - \overline{w}))^n$ around $z = \overline{w}$,
yielding the residue coefficient $n w^{n-1}(|w|^2 - 1)$ in Corollary 1 (`main.tex:476`). -/
theorem mobius_numerator_pow_binomial (w z : ℂ) (hz : z ≠ starRingEnd ℂ w) (n : ℕ) :
    ((w * z - 1) / (z - starRingEnd ℂ w)) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * w ^ (n - k) *
          (((‖w‖ ^ 2 - 1 : ℝ) : ℂ) ^ k / (z - starRingEnd ℂ w) ^ k) := by
  have hden : z - starRingEnd ℂ w ≠ 0 := sub_ne_zero.mpr hz
  have hsplit : (w * z - 1) / (z - starRingEnd ℂ w) =
      w + ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) / (z - starRingEnd ℂ w) := by
    have hwstar : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := (ofReal_norm_sq w).symm
    field_simp [hden]
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← hwstar]
    ring
  rw [hsplit, add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_pow]
  ring

end Papers.arxiv_2101_05227

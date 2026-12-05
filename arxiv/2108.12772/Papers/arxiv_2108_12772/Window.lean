module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hasnaa Alzahrani, George Turkiyyah, Omar Knio, David Keyes, "Space-Fractional Diffusion with
Variable Order and Diffusivity: Discretization and Direct Solution Strategies", arXiv:2108.12772,
https://arxiv.org/abs/2108.12772. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Radial Polynomial Windowing Function and Analytic Singularity Integrals

Formalization of the compactly supported $C^3$ radial polynomial window function
$$w_\delta(r) = 1 - 35\left(\frac{|r|}{\delta}\right)^4 + 84\left(\frac{|r|}{\delta}\right)^5
  - 70\left(\frac{|r|}{\delta}\right)^6 + 20\left(\frac{|r|}{\delta}\right)^7
  \quad (|r| < \delta)$$
and its exact 1D and multidimensional analytic singularity-regularization integrals, odd-function
and coordinate-reflection cancellations, and weighted radial integrability properties from
Alzahrani, Turkiyyah, Knio, and Keyes (`arXiv:2108.12772`).

## Main declarations

* **Radial polynomial window function**:
  - `Papers.arxiv_2108_12772.windowPoly`: degree-7 Hermite transition polynomial
    $p(t) = 1 - 35 t^4 + 84 t^5 - 70 t^6 + 20 t^7$ with boundary values `windowPoly_zero`,
    `windowPoly_one`, derivative `hasDerivAt_windowPoly`, monotonicity `windowPoly_antitoneOn`,
    and range bounds `windowPoly_nonneg`, `windowPoly_le_one`.
  - `Papers.arxiv_2108_12772.windowFn`: scaled radial window $w_\delta(r)$ with
    symmetry (`windowFn_neg`, `windowFn_abs`), compact support (`windowFn_eq_zero_of_le`),
    range bounds (`windowFn_nonneg`, `windowFn_le_one`), regularity (`continuous_windowFn`,
    `contDiff_windowFn`), and fourth-order flatness at the origin (`abs_windowFn_sub_one_le`,
    `isBigO_windowFn_sub_one`).
* **1D odd cancellation and analytic window integrals**:
  - `Papers.arxiv_2108_12772.integral_odd_eq_zero_of_symm`: vanishing of set
    integrals of odd functions over symmetric subsets of $\mathbb{R}$.
  - `Papers.arxiv_2108_12772.setIntegral_windowFn_sub_eq_integral`: translation
    invariance of 1D windowed integrals over domains containing `Metric.ball x δ`.
  - `Papers.arxiv_2108_12772.integrable_windowFn_div_rpow`,
    `Papers.arxiv_2108_12772.integral_windowFn_div_rpow_eq`,
    `Papers.arxiv_2108_12772.integral_windowFn_div_rpow_pos`: integrability, exact
    closed form, and positivity of $\int_{\mathbb{R}} w_\delta(t)\,|t|^{1 - 2\beta}\,dt$.
  - `Papers.arxiv_2108_12772.integrable_windowFn_mul_log_div_rpow`: integrability
    of the variable-order logarithmic window kernel
    $w_\delta(t)\,\log |t|\,|t|^{1 - 2\beta}$.
  - `Papers.arxiv_2108_12772.integrable_windowFn_div_rpow_beta`,
    `Papers.arxiv_2108_12772.integral_windowFn_div_rpow_beta_eq`,
    `Papers.arxiv_2108_12772.integral_windowFn_div_rpow_beta_pos`: integrability,
    exact closed form, and positivity of the non-symmetric window integral
    $\int_{\mathbb{R}} w_\delta(t)\,|t|^{-\beta}\,dt$.
* **Multidimensional coordinate symmetries and weighted radial integrability**:
  - `Papers.arxiv_2108_12772.reflectCoord`,
    `Papers.arxiv_2108_12772.swapCoord`: measure-preserving linear isometries of
    `EuclideanSpace ℝ (Fin n)` negating or swapping coordinates.
  - `Papers.arxiv_2108_12772.integral_radial_mul_coord_eq_zero`,
    `Papers.arxiv_2108_12772.integral_radial_mul_coord_mul_coord_eq_zero_of_ne`,
    `Papers.arxiv_2108_12772.integral_radial_mul_coord_sq_eq`: vanishing of odd
    linear and off-diagonal cross-coordinate radial integrals and equipartition of coordinate
    squares.
  - `Papers.arxiv_2108_12772.integrable_windowND_norm_sq_div_rpow`,
    `Papers.arxiv_2108_12772.integrable_windowND_coord_sq_div_rpow`,
    `Papers.arxiv_2108_12772.integrable_windowND_coord_sq_mul_log_div_rpow`,
    `Papers.arxiv_2108_12772.integral_windowND_coord_sq_div_rpow_pos`,
    `Papers.arxiv_2108_12772.setIntegral_windowND_sub_eq_integral`: integrability,
    positivity, and translation invariance of the $n$-dimensional windowed kernels.

## Source correspondence

- ``: `windowPoly`, `windowFn`, `hasDerivAt_windowPoly`, `contDiff_windowFn`,
  `abs_windowFn_sub_one_le`, `isBigO_windowFn_sub_one`.
- ``, ``, ``:
  `integral_odd_eq_zero_of_symm`, `setIntegral_windowFn_sub_eq_integral`,
  `integrable_windowFn_div_rpow`, `integral_windowFn_div_rpow_eq`,
  `integral_windowFn_div_rpow_pos`, `integrable_windowFn_mul_log_div_rpow`.
- ``, ``: `integrable_windowFn_div_rpow_beta`,
  `integral_windowFn_div_rpow_beta_eq`, `integral_windowFn_div_rpow_beta_pos`.
- ``, ``, ``,
  ``: `reflectCoord`, `swapCoord`, `integral_radial_mul_coord_eq_zero`,
  `integral_radial_mul_coord_mul_coord_eq_zero_of_ne`, `integral_radial_mul_coord_sq_eq`,
  `integrable_windowND_coord_sq_div_rpow`, `integrable_windowND_coord_sq_mul_log_div_rpow`,
  `integral_windowND_coord_sq_div_rpow_pos`, `setIntegral_windowND_sub_eq_integral`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2108_12772

/-! ### Radial polynomial window function -/

section WindowFunction

/-- Degree-7 Hermite transition polynomial
$$p(t) = 1 - 35 t^4 + 84 t^5 - 70 t^6 + 20 t^7$$
satisfying $p(0) = 1$, $p(1) = 0$, and $p^{(k)}(0) = p^{(k)}(1) = 0$ for $k = 1, 2, 3$. -/
def windowPoly (t : ℝ) : ℝ :=
  1 - 35 * t ^ 4 + 84 * t ^ 5 - 70 * t ^ 6 + 20 * t ^ 7

/-- Definitional unfolding of `windowPoly`. -/
theorem windowPoly_def (t : ℝ) :
    windowPoly t = 1 - 35 * t ^ 4 + 84 * t ^ 5 - 70 * t ^ 6 + 20 * t ^ 7 :=
  rfl

/-- Compactly supported radial polynomial window function of radius $\delta$,
given by $w_\delta(r) = p(|r| / \delta)$ for $|r| < \delta$ and $0$ for $|r| \ge \delta$. -/
noncomputable def windowFn (δ r : ℝ) : ℝ :=
  if |r| < δ then windowPoly (|r| / δ) else 0

/-- Definitional unfolding of `windowFn`. -/
theorem windowFn_def (δ r : ℝ) :
    windowFn δ r = if |r| < δ then windowPoly (|r| / δ) else 0 :=
  rfl

@[simp, grind =]
theorem windowPoly_zero : windowPoly 0 = 1 := by
  simp [windowPoly]

@[simp, grind =]
theorem windowPoly_one : windowPoly 1 = 0 := by
  norm_num [windowPoly]

/-- Reflection symmetry of `windowPoly` around $t = 1/2$: $p(1 - t) = 1 - p(t)$. -/
theorem windowPoly_one_sub (t : ℝ) : windowPoly (1 - t) = 1 - windowPoly t := by
  simp only [windowPoly]
  ring

/-- The derivative of `windowPoly` at any $t \in \mathbb{R}$ is $-140\,t^3 (1 - t)^3$. -/
theorem hasDerivAt_windowPoly (t : ℝ) :
    HasDerivAt windowPoly (-140 * t ^ 3 * (1 - t) ^ 3) t := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
  have h4 : HasDerivAt (fun x : ℝ ↦ 35 * x ^ 4) (35 * (4 * t ^ 3)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 4 t).const_mul (35 : ℝ)
  have h5 : HasDerivAt (fun x : ℝ ↦ 84 * x ^ 5) (84 * (5 * t ^ 4)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 5 t).const_mul (84 : ℝ)
  have h6 : HasDerivAt (fun x : ℝ ↦ 70 * x ^ 6) (70 * (6 * t ^ 5)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 6 t).const_mul (70 : ℝ)
  have h7 : HasDerivAt (fun x : ℝ ↦ 20 * x ^ 7) (20 * (7 * t ^ 6)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 7 t).const_mul (20 : ℝ)
  have h : HasDerivAt windowPoly
      (0 - 35 * (4 * t ^ 3) + 84 * (5 * t ^ 4) - 70 * (6 * t ^ 5) + 20 * (7 * t ^ 6)) t :=
    (((h1.sub h4).add h5).sub h6).add h7
  have hval : 0 - 35 * (4 * t ^ 3) + 84 * (5 * t ^ 4) - 70 * (6 * t ^ 5) + 20 * (7 * t ^ 6) =
      -140 * t ^ 3 * (1 - t) ^ 3 := by ring
  rwa [hval] at h

/-- `windowPoly` is antitone on $[0, 1]$. -/
theorem windowPoly_antitoneOn : AntitoneOn windowPoly (Icc 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
  · exact (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_windowPoly t).differentiableAt.continuousAt).continuousOn
  · exact fun t _ ↦ (hasDerivAt_windowPoly t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_windowPoly t).deriv]
    have h1 : 0 ≤ t ^ 3 := pow_nonneg ht.1.le 3
    have h2 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (sub_nonneg.mpr ht.2.le) 3
    nlinarith [mul_nonneg h1 h2]

/-- `windowPoly` is nonnegative on $[0, 1]$. -/
theorem windowPoly_nonneg {t : ℝ} (ht : t ∈ Icc 0 1) : 0 ≤ windowPoly t := by
  simpa [windowPoly_one] using windowPoly_antitoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2

/-- `windowPoly` is bounded above by $1$ on $[0, 1]$. -/
theorem windowPoly_le_one {t : ℝ} (ht : t ∈ Icc 0 1) : windowPoly t ≤ 1 := by
  simpa [windowPoly_zero] using windowPoly_antitoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1

@[simp]
theorem windowFn_zero {δ : ℝ} (hδ : 0 < δ) : windowFn δ 0 = 1 := by
  simp [windowFn, hδ]

@[simp, grind =]
theorem windowFn_neg (δ r : ℝ) : windowFn δ (-r) = windowFn δ r := by
  simp [windowFn]

@[simp, grind =]
theorem windowFn_abs (δ r : ℝ) : windowFn δ |r| = windowFn δ r := by
  simp [windowFn]

/-- `windowFn δ r` vanishes whenever $|r| \ge \delta$. -/
theorem windowFn_eq_zero_of_le {δ r : ℝ} (hr : δ ≤ |r|) : windowFn δ r = 0 := by
  simp [windowFn, not_lt.mpr hr]

/-- `windowFn δ r` is everywhere nonnegative. -/
theorem windowFn_nonneg (δ r : ℝ) : 0 ≤ windowFn δ r := by
  unfold windowFn
  split_ifs with h
  · have hδ : 0 < δ := (abs_nonneg r).trans_lt h
    exact windowPoly_nonneg ⟨div_nonneg (abs_nonneg r) hδ.le, (div_le_one hδ).mpr h.le⟩
  · exact le_rfl

/-- `windowFn δ r` is everywhere bounded above by $1$. -/
theorem windowFn_le_one (δ r : ℝ) : windowFn δ r ≤ 1 := by
  unfold windowFn
  split_ifs with h
  · have hδ : 0 < δ := (abs_nonneg r).trans_lt h
    exact windowPoly_le_one ⟨div_nonneg (abs_nonneg r) hδ.le, (div_le_one hδ).mpr h.le⟩
  · exact zero_le_one

private lemma continuous_ite_abs_lt {δ : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hbd : ∀ r, |r| = δ → h r = 0) :
    Continuous (fun r ↦ if |r| < δ then h r else 0) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy |r| δ with hlt | heq | hgt
  · have hmem : {x : ℝ | |x| < δ} ∈ nhds r :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    refine hh.continuousAt.congr (Filter.eventuallyEq_of_mem hmem fun x hx ↦ ?_)
    have hx' : |x| < δ := hx
    exact (ite_eq_left_iff.mpr fun h ↦ (h hx').elim).symm
  · have hfr : (if |r| < δ then h r else 0) = 0 := by simp [heq]
    have hhr : h r = 0 := hbd r heq
    rw [ContinuousAt, hfr, Metric.tendsto_nhds]
    intro ε hε
    have hcont := (Metric.tendsto_nhds.mp (hh.continuousAt (x := r)).tendsto) ε hε
    filter_upwards [hcont] with x hx
    rw [Real.dist_eq, hhr, sub_zero] at hx
    rw [Real.dist_eq, sub_zero]
    split_ifs
    · exact hx
    · simpa using hε
  · have hmem : {x : ℝ | δ < |x|} ∈ nhds r :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
    refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventuallyEq_of_mem hmem fun x hx ↦ ?_)
    have hx' : ¬ |x| < δ := not_lt.mpr (le_of_lt (show δ < |x| from hx))
    exact (ite_eq_right_iff.mpr fun h ↦ (hx' h).elim).symm

/-- For $\delta > 0$, the radial window function `windowFn δ` is continuous on $\mathbb{R}$. -/
theorem continuous_windowFn {δ : ℝ} (hδ : 0 < δ) : Continuous (windowFn δ) := by
  refine continuous_ite_abs_lt ?_ ?_
  · unfold windowPoly
    fun_prop
  · intro r hr
    rw [hr, div_self hδ.ne', windowPoly_one]

private def windowPolyDeriv1 (t : ℝ) : ℝ :=
  -140 * t ^ 3 * (1 - t) ^ 3

private def windowPolyDeriv2 (t : ℝ) : ℝ :=
  -420 * t ^ 2 * (1 - t) ^ 2 * (1 - 2 * t)

private def windowPolyDeriv3 (t : ℝ) : ℝ :=
  -840 * t * (1 - t) * (1 - 5 * t + 5 * t ^ 2)

private lemma hasDerivAt_windowPolyDeriv1 (t : ℝ) :
    HasDerivAt windowPolyDeriv1 (windowPolyDeriv2 t) t := by
  have heq : windowPolyDeriv1 = fun x : ℝ ↦
      -140 * x ^ 3 + 420 * x ^ 4 - 420 * x ^ 5 + 140 * x ^ 6 := by
    funext x
    simp only [windowPolyDeriv1]
    ring
  rw [heq]
  have h3 : HasDerivAt (fun x : ℝ ↦ -140 * x ^ 3) (-140 * (3 * t ^ 2)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 t).const_mul (-140 : ℝ)
  have h4 : HasDerivAt (fun x : ℝ ↦ 420 * x ^ 4) (420 * (4 * t ^ 3)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 4 t).const_mul (420 : ℝ)
  have h5 : HasDerivAt (fun x : ℝ ↦ 420 * x ^ 5) (420 * (5 * t ^ 4)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 5 t).const_mul (420 : ℝ)
  have h6 : HasDerivAt (fun x : ℝ ↦ 140 * x ^ 6) (140 * (6 * t ^ 5)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 6 t).const_mul (140 : ℝ)
  convert ((h3.add h4).sub h5).add h6 using 1
  simp only [windowPolyDeriv2]
  ring

private lemma hasDerivAt_windowPolyDeriv2 (t : ℝ) :
    HasDerivAt windowPolyDeriv2 (windowPolyDeriv3 t) t := by
  have heq : windowPolyDeriv2 = fun x : ℝ ↦
      -420 * x ^ 2 + 1680 * x ^ 3 - 2100 * x ^ 4 + 840 * x ^ 5 := by
    funext x
    simp only [windowPolyDeriv2]
    ring
  rw [heq]
  have h2 : HasDerivAt (fun x : ℝ ↦ -420 * x ^ 2) (-420 * (2 * t ^ 1)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 2 t).const_mul (-420 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ ↦ 1680 * x ^ 3) (1680 * (3 * t ^ 2)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 t).const_mul (1680 : ℝ)
  have h4 : HasDerivAt (fun x : ℝ ↦ 2100 * x ^ 4) (2100 * (4 * t ^ 3)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 4 t).const_mul (2100 : ℝ)
  have h5 : HasDerivAt (fun x : ℝ ↦ 840 * x ^ 5) (840 * (5 * t ^ 4)) t := by
    simpa [Nat.cast_ofNat] using (hasDerivAt_pow 5 t).const_mul (840 : ℝ)
  convert ((h2.add h3).sub h4).add h5 using 1
  simp only [windowPolyDeriv3]
  ring

private lemma hasDerivAt_piecewise_window {δ : ℝ} (hδ : 0 < δ)
    {F F' fNeg fPos fNeg' fPos' : ℝ → ℝ}
    (hPos : ∀ r, 0 ≤ r → r ≤ δ → F r = fPos r)
    (hNeg : ∀ r, -δ ≤ r → r ≤ 0 → F r = fNeg r)
    (hOut : ∀ r, δ ≤ |r| → F r = 0)
    (h'Pos : ∀ r, 0 < r → r < δ → F' r = fPos' r)
    (h'Neg : ∀ r, -δ < r → r < 0 → F' r = fNeg' r)
    (h'Zero : F' 0 = 0) (h'δ : F' δ = 0) (h'Negδ : F' (-δ) = 0)
    (h'Out : ∀ r, δ < |r| → F' r = 0)
    (hdPos : ∀ r, HasDerivAt fPos (fPos' r) r)
    (hdNeg : ∀ r, HasDerivAt fNeg (fNeg' r) r)
    (hfPos'0 : fPos' 0 = 0) (hfNeg'0 : fNeg' 0 = 0)
    (hfPos'δ : fPos' δ = 0) (hfNeg'δ : fNeg' (-δ) = 0) :
    ∀ r, HasDerivAt F (F' r) r := by
  intro r
  by_cases hlt_neg : r < -δ
  · have hmem : Iio (-δ) ∈ nhds r := isOpen_Iio.mem_nhds hlt_neg
    have hF : F =ᶠ[nhds r] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem hmem fun x hx ↦
        hOut x (by rw [abs_of_neg (by linarith [mem_Iio.mp hx])]; linarith [mem_Iio.mp hx])
    rw [h'Out r (by rw [abs_of_neg (by linarith)]; linarith)]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hF
  by_cases heq_neg : r = -δ
  · subst heq_neg
    rw [h'Negδ]
    have hL : HasDerivWithinAt F 0 (Iic (-δ)) (-δ) := by
      refine (hasDerivWithinAt_const (-δ) (Iic (-δ)) (0 : ℝ)).congr (fun x hx ↦ ?_) ?_
      · exact hOut x (by rw [abs_of_neg (by linarith [mem_Iic.mp hx])]; linarith [mem_Iic.mp hx])
      · exact hOut (-δ) (by rw [abs_neg, abs_of_pos hδ])
    have hR : HasDerivWithinAt F 0 (Ici (-δ)) (-δ) := by
      have hsub : Icc (-δ) 0 ∈ nhdsWithin (-δ) (Ici (-δ)) :=
        Icc_mem_nhdsGE (neg_lt_zero.mpr hδ)
      have hhd : HasDerivWithinAt fNeg 0 (Ici (-δ)) (-δ) := by
        simpa [hfNeg'δ] using (hdNeg (-δ)).hasDerivWithinAt (s := Ici (-δ))
      exact hhd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hsub fun x hx ↦ hNeg x hx.1 hx.2)
        (hNeg (-δ) le_rfl (neg_nonpos.mpr hδ.le))
    simpa [Iic_union_Ici] using hL.union hR
  by_cases hlt_zero : r < 0
  · have hneg_lt : -δ < r := lt_of_le_of_ne (not_lt.mp hlt_neg) (Ne.symm heq_neg)
    have hmem : Ioo (-δ) 0 ∈ nhds r := isOpen_Ioo.mem_nhds ⟨hneg_lt, hlt_zero⟩
    have hF : F =ᶠ[nhds r] fNeg :=
      Filter.eventuallyEq_of_mem hmem fun x hx ↦ hNeg x hx.1.le hx.2.le
    rw [h'Neg r hneg_lt hlt_zero]
    exact (hdNeg r).congr_of_eventuallyEq hF
  by_cases heq_zero : r = 0
  · subst heq_zero
    rw [h'Zero]
    have hL : HasDerivWithinAt F 0 (Iic (0 : ℝ)) 0 := by
      have hsub : Icc (-δ) 0 ∈ nhdsWithin (0 : ℝ) (Iic 0) :=
        Icc_mem_nhdsLE (neg_lt_zero.mpr hδ)
      have hhd : HasDerivWithinAt fNeg 0 (Iic (0 : ℝ)) 0 := by
        simpa [hfNeg'0] using (hdNeg 0).hasDerivWithinAt (s := Iic 0)
      exact hhd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hsub fun x hx ↦ hNeg x hx.1 hx.2)
        (hNeg 0 (neg_nonpos.mpr hδ.le) le_rfl)
    have hR : HasDerivWithinAt F 0 (Ici (0 : ℝ)) 0 := by
      have hsub : Icc 0 δ ∈ nhdsWithin (0 : ℝ) (Ici 0) := Icc_mem_nhdsGE hδ
      have hhd : HasDerivWithinAt fPos 0 (Ici (0 : ℝ)) 0 := by
        simpa [hfPos'0] using (hdPos 0).hasDerivWithinAt (s := Ici 0)
      exact hhd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hsub fun x hx ↦ hPos x hx.1 hx.2)
        (hPos 0 le_rfl hδ.le)
    simpa [Iic_union_Ici] using hL.union hR
  by_cases hlt_pos : r < δ
  · have hzero_lt : 0 < r := lt_of_le_of_ne (not_lt.mp hlt_zero) (Ne.symm heq_zero)
    have hmem : Ioo 0 δ ∈ nhds r := isOpen_Ioo.mem_nhds ⟨hzero_lt, hlt_pos⟩
    have hF : F =ᶠ[nhds r] fPos :=
      Filter.eventuallyEq_of_mem hmem fun x hx ↦ hPos x hx.1.le hx.2.le
    rw [h'Pos r hzero_lt hlt_pos]
    exact (hdPos r).congr_of_eventuallyEq hF
  by_cases heq_pos : r = δ
  · rw [heq_pos, h'δ]
    have hL : HasDerivWithinAt F 0 (Iic δ) δ := by
      have hsub : Icc 0 δ ∈ nhdsWithin δ (Iic δ) := Icc_mem_nhdsLE hδ
      have hhd : HasDerivWithinAt fPos 0 (Iic δ) δ := by
        simpa [hfPos'δ] using (hdPos δ).hasDerivWithinAt (s := Iic δ)
      exact hhd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hsub fun x hx ↦ hPos x hx.1 hx.2)
        (hPos δ hδ.le le_rfl)
    have hR : HasDerivWithinAt F 0 (Ici δ) δ := by
      refine (hasDerivWithinAt_const δ (Ici δ) (0 : ℝ)).congr (fun x hx ↦ ?_) ?_
      · exact hOut x (by rw [abs_of_pos (lt_of_lt_of_le hδ (mem_Ici.mp hx))]; exact mem_Ici.mp hx)
      · exact hOut δ (by rw [abs_of_pos hδ])
    simpa [Iic_union_Ici] using hL.union hR
  · have hgt_pos : δ < r := lt_of_le_of_ne (not_lt.mp hlt_pos) (Ne.symm heq_pos)
    have hmem : Ioi δ ∈ nhds r := isOpen_Ioi.mem_nhds hgt_pos
    have hF : F =ᶠ[nhds r] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem hmem fun x hx ↦
        hOut x (by rw [abs_of_pos (hδ.trans hx)]; exact le_of_lt hx)
    rw [h'Out r (by rw [abs_of_pos (hδ.trans hgt_pos)]; exact hgt_pos)]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hF

/-- For $\delta > 0$, the radial polynomial window function `windowFn δ` is $C^3$ on $\mathbb{R}$,
because the first three derivatives of `windowPoly` vanish at both $0$ and $1$. -/
theorem contDiff_windowFn {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 3 (windowFn δ) := by
  let g₁ : ℝ → ℝ := fun r ↦
    if |r| < δ then -140 * δ⁻¹ * (r / δ) ^ 3 * (1 - |r| / δ) ^ 3 else 0
  let g₂ : ℝ → ℝ := fun r ↦
    if |r| < δ then δ⁻¹ ^ 2 * windowPolyDeriv2 (|r| / δ) else 0
  let g₃ : ℝ → ℝ := fun r ↦
    if |r| < δ then
      -840 * δ⁻¹ ^ 3 * (r / δ) * (1 - |r| / δ) * (1 - 5 * (|r| / δ) + 5 * (|r| / δ) ^ 2)
    else 0
  have hd0 : ∀ r, HasDerivAt (windowFn δ) (g₁ r) r := by
    refine hasDerivAt_piecewise_window hδ
      (fPos := fun r ↦ windowPoly (r / δ)) (fNeg := fun r ↦ windowPoly (-r / δ))
      (fPos' := fun r ↦ δ⁻¹ * windowPolyDeriv1 (r / δ))
      (fNeg' := fun r ↦ -δ⁻¹ * windowPolyDeriv1 (-r / δ))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro r hr0 hrδ
      rcases eq_or_lt_of_le hrδ with rfl | hlt
      · simp [windowFn, abs_of_pos hδ, div_self hδ.ne']
      · simp [windowFn, abs_of_nonneg hr0, hlt]
    · intro r hrδ hr0
      rcases eq_or_lt_of_le hrδ with rfl | hlt
      · simp [windowFn, abs_of_pos hδ, div_self hδ.ne']
      · have hneg_lt : -r < δ := by linarith
        simp [windowFn, abs_of_nonpos hr0, hneg_lt]
    · exact fun r hr ↦ windowFn_eq_zero_of_le hr
    · intro r hr0 hrδ
      have hlt : |r| < δ := by rw [abs_of_pos hr0]; exact hrδ
      dsimp only [g₁]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), abs_of_pos hr0]
      simp only [windowPolyDeriv1]
      ring
    · intro r hrδ hr0
      have hlt : |r| < δ := by rw [abs_of_neg hr0]; linarith
      dsimp only [g₁]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), abs_of_neg hr0]
      simp only [windowPolyDeriv1]
      ring
    · simp [g₁, hδ]
    · simp [g₁, abs_of_pos hδ]
    · simp [g₁, abs_of_pos hδ]
    · intro r hr
      dsimp only [g₁]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr.le)
    · intro r
      have h := (hasDerivAt_windowPoly (r / δ)).comp r ((hasDerivAt_id r).div_const δ)
      have hval : -140 * (r / δ) ^ 3 * (1 - r / δ) ^ 3 * (1 / δ) =
          δ⁻¹ * windowPolyDeriv1 (r / δ) := by simp only [windowPolyDeriv1]; ring
      simpa only [Function.comp_def, id_eq, hval] using h
    · intro r
      have h := (hasDerivAt_windowPoly (-r / δ)).comp r (((hasDerivAt_id r).neg).div_const δ)
      have hval : -140 * (-r / δ) ^ 3 * (1 - -r / δ) ^ 3 * (-1 / δ) =
          -δ⁻¹ * windowPolyDeriv1 (-r / δ) := by simp only [windowPolyDeriv1]; ring
      simpa only [Function.comp_def, Pi.neg_apply, id_eq, hval] using h
    · simp [windowPolyDeriv1]
    · simp [windowPolyDeriv1]
    · simp [windowPolyDeriv1, div_self hδ.ne']
    · simp [windowPolyDeriv1, div_self hδ.ne']
  have hd1 : ∀ r, HasDerivAt g₁ (g₂ r) r := by
    refine hasDerivAt_piecewise_window hδ
      (fPos := fun r ↦ δ⁻¹ * windowPolyDeriv1 (r / δ))
      (fNeg := fun r ↦ -δ⁻¹ * windowPolyDeriv1 (-r / δ))
      (fPos' := fun r ↦ δ⁻¹ ^ 2 * windowPolyDeriv2 (r / δ))
      (fNeg' := fun r ↦ δ⁻¹ ^ 2 * windowPolyDeriv2 (-r / δ))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro r hr0 hrδ
      rcases eq_or_lt_of_le hrδ with rfl | hlt
      · simp [g₁, windowPolyDeriv1, abs_of_pos hδ, div_self hδ.ne']
      · simp only [g₁, abs_of_nonneg hr0, hlt, ite_true, windowPolyDeriv1]
        ring
    · intro r hrδ hr0
      rcases eq_or_lt_of_le hrδ with rfl | hlt
      · simp [g₁, windowPolyDeriv1, abs_of_pos hδ, div_self hδ.ne']
      · have hlt' : |r| < δ := by rw [abs_of_nonpos hr0]; linarith
        dsimp only [g₁]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt').elim), abs_of_nonpos hr0]
        simp only [windowPolyDeriv1]
        ring
    · exact fun r hr ↦ by simp [g₁, not_lt.mpr hr]
    · intro r hr0 hrδ
      have hlt : |r| < δ := by rw [abs_of_pos hr0]; exact hrδ
      dsimp only [g₂]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), abs_of_pos hr0]
    · intro r hrδ hr0
      have hlt : |r| < δ := by rw [abs_of_neg hr0]; linarith
      dsimp only [g₂]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), abs_of_neg hr0]
    · simp [g₂, hδ, windowPolyDeriv2]
    · simp [g₂, abs_of_pos hδ]
    · simp [g₂, abs_of_pos hδ]
    · exact fun r hr ↦ by simp [g₂, not_lt.mpr hr.le]
    · intro r
      have h := ((hasDerivAt_windowPolyDeriv1 (r / δ)).comp r
        ((hasDerivAt_id r).div_const δ)).const_mul δ⁻¹
      have hval : δ⁻¹ * (windowPolyDeriv2 (r / δ) * (1 / δ)) =
          δ⁻¹ ^ 2 * windowPolyDeriv2 (r / δ) := by ring
      simpa only [Function.comp_def, id_eq, hval] using h
    · intro r
      have h := ((hasDerivAt_windowPolyDeriv1 (-r / δ)).comp r
        (((hasDerivAt_id r).neg).div_const δ)).const_mul (-δ⁻¹)
      have hval : -δ⁻¹ * (windowPolyDeriv2 (-r / δ) * (-1 / δ)) =
          δ⁻¹ ^ 2 * windowPolyDeriv2 (-r / δ) := by ring
      simpa only [Function.comp_def, Pi.neg_apply, id_eq, hval] using h
    · simp [windowPolyDeriv2]
    · simp [windowPolyDeriv2]
    · simp [windowPolyDeriv2, div_self hδ.ne']
    · simp [windowPolyDeriv2, div_self hδ.ne']
  have hd2 : ∀ r, HasDerivAt g₂ (g₃ r) r := by
    refine hasDerivAt_piecewise_window hδ
      (fPos := fun r ↦ δ⁻¹ ^ 2 * windowPolyDeriv2 (r / δ))
      (fNeg := fun r ↦ δ⁻¹ ^ 2 * windowPolyDeriv2 (-r / δ))
      (fPos' := fun r ↦ δ⁻¹ ^ 3 * windowPolyDeriv3 (r / δ))
      (fNeg' := fun r ↦ -δ⁻¹ ^ 3 * windowPolyDeriv3 (-r / δ))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro r hr0 hrδ
      rcases eq_or_lt_of_le hrδ with rfl | hlt
      · simp [g₂, windowPolyDeriv2, abs_of_pos hδ, div_self hδ.ne']
      · simp [g₂, abs_of_nonneg hr0, hlt]
    · intro r hrδ hr0
      rcases eq_or_lt_of_le hrδ with rfl | hlt
      · simp [g₂, windowPolyDeriv2, abs_of_pos hδ, div_self hδ.ne']
      · have hlt' : |r| < δ := by rw [abs_of_nonpos hr0]; linarith
        dsimp only [g₂]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt').elim), abs_of_nonpos hr0]
    · exact fun r hr ↦ by simp [g₂, not_lt.mpr hr]
    · intro r hr0 hrδ
      have hlt : |r| < δ := by rw [abs_of_pos hr0]; exact hrδ
      dsimp only [g₃]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), abs_of_pos hr0]
      simp only [windowPolyDeriv3]
      ring
    · intro r hrδ hr0
      have hlt : |r| < δ := by rw [abs_of_neg hr0]; linarith
      dsimp only [g₃]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), abs_of_neg hr0]
      simp only [windowPolyDeriv3]
      ring
    · simp [g₃, hδ]
    · simp [g₃, abs_of_pos hδ]
    · simp [g₃, abs_of_pos hδ]
    · exact fun r hr ↦ by simp [g₃, not_lt.mpr hr.le]
    · intro r
      have h := ((hasDerivAt_windowPolyDeriv2 (r / δ)).comp r
        ((hasDerivAt_id r).div_const δ)).const_mul (δ⁻¹ ^ 2)
      have hval : δ⁻¹ ^ 2 * (windowPolyDeriv3 (r / δ) * (1 / δ)) =
          δ⁻¹ ^ 3 * windowPolyDeriv3 (r / δ) := by ring
      simpa only [Function.comp_def, id_eq, hval] using h
    · intro r
      have h := ((hasDerivAt_windowPolyDeriv2 (-r / δ)).comp r
        (((hasDerivAt_id r).neg).div_const δ)).const_mul (δ⁻¹ ^ 2)
      have hval : δ⁻¹ ^ 2 * (windowPolyDeriv3 (-r / δ) * (-1 / δ)) =
          -δ⁻¹ ^ 3 * windowPolyDeriv3 (-r / δ) := by ring
      simpa only [Function.comp_def, Pi.neg_apply, id_eq, hval] using h
    · simp [windowPolyDeriv3]
    · simp [windowPolyDeriv3]
    · simp [windowPolyDeriv3, div_self hδ.ne']
    · simp [windowPolyDeriv3, div_self hδ.ne']
  have hcont3 : Continuous g₃ := by
    refine continuous_ite_abs_lt (by fun_prop) ?_
    intro r hr
    simp [hr, div_self hδ.ne']
  have hderiv0 : deriv (windowFn δ) = g₁ := funext fun r ↦ (hd0 r).deriv
  have hderiv1 : deriv g₁ = g₂ := funext fun r ↦ (hd1 r).deriv
  have hderiv2 : deriv g₂ = g₃ := funext fun r ↦ (hd2 r).deriv
  have hc1 : ContDiff ℝ 1 g₂ :=
    contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hd2 r).differentiableAt, hderiv2 ▸ hcont3⟩
  have hc2 : ContDiff ℝ 2 g₁ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun r ↦ (hd1 r).differentiableAt, by simp, hderiv1 ▸ hc1⟩
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun r ↦ (hd0 r).differentiableAt, by simp, hderiv0 ▸ hc2⟩

/-- Explicit fourth-order deviation bound $|w_\delta(r) - 1| \le 35 (|r| / \delta)^4$ for
$|r| < \delta$. -/
theorem abs_windowFn_sub_one_le {δ r : ℝ} (hδ : 0 < δ) (hr : |r| < δ) :
    |windowFn δ r - 1| ≤ 35 * (|r| / δ) ^ 4 := by
  have ht0 : 0 ≤ |r| / δ := div_nonneg (abs_nonneg r) hδ.le
  have ht1 : |r| / δ ≤ 1 := (div_le_one hδ).mpr hr.le
  rw [windowFn, ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
  have hle : windowPoly (|r| / δ) ≤ 1 := windowPoly_le_one ⟨ht0, ht1⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  set t := |r| / δ
  have hquad : 0 ≤ 84 - 70 * t + 20 * t ^ 2 := by nlinarith [sq_nonneg t]
  have hrem : 0 ≤ t ^ 5 * (84 - 70 * t + 20 * t ^ 2) := mul_nonneg (pow_nonneg ht0 5) hquad
  simp only [windowPoly]
  linarith

/-- Fourth-order flatness of `windowFn δ` at the origin: $w_\delta(r) - 1 = O(|r|^4)$ as
$r \to 0$. -/
theorem isBigO_windowFn_sub_one {δ : ℝ} (hδ : 0 < δ) :
    (fun r ↦ windowFn δ r - 1) =O[nhds 0] fun r ↦ |r| ^ 4 := by
  refine Asymptotics.IsBigO.of_bound (35 / δ ^ 4) ?_
  have hmem : Ioo (-δ) δ ∈ nhds (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩
  filter_upwards [hmem] with r hr
  have hlt : |r| < δ := abs_lt.mpr hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg r) 4)]
  calc
    |windowFn δ r - 1| ≤ 35 * (|r| / δ) ^ 4 := abs_windowFn_sub_one_le hδ hlt
    _ = 35 / δ ^ 4 * |r| ^ 4 := by rw [div_pow]; ring

end WindowFunction

/-! ### 1D odd cancellation and analytic window integrals -/

section OneDimIntegrals

/-- Elementary polynomial-rate domination of $|\log r|$ on $[0, \delta)$: for any $\delta > 0$,
$\varepsilon > 0$, and $0 \le r < \delta$,
$|\log r| \le \frac{\delta^{2\varepsilon} + 1}{\varepsilon} r^{-\varepsilon}$. -/
private lemma abs_log_le_mul_rpow_neg {δ ε r : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hr0 : 0 ≤ r) (hrδ : r < δ) :
    |Real.log r| ≤ (δ ^ (2 * ε) + 1) / ε * r ^ (-ε) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp only [Real.log_zero, abs_zero]
    positivity
  · have hpos1 : 0 < r ^ ε := Real.rpow_pos_of_pos hrpos ε
    have hpos2 : 0 < r ^ (-ε) := Real.rpow_pos_of_pos hrpos (-ε)
    have hlog1 : Real.log r ≤ r ^ ε / ε := by
      have h1 : ε * Real.log r ≤ r ^ ε - 1 := by
        rw [← Real.log_rpow hrpos]
        exact Real.log_le_sub_one_of_pos hpos1
      rw [le_div_iff₀ hε]
      linarith
    have hlog2 : -Real.log r ≤ r ^ (-ε) / ε := by
      have h2 : (-ε) * Real.log r ≤ r ^ (-ε) - 1 := by
        rw [← Real.log_rpow hrpos]
        exact Real.log_le_sub_one_of_pos hpos2
      rw [le_div_iff₀ hε]
      linarith
    have hrpow_le : r ^ ε ≤ δ ^ (2 * ε) * r ^ (-ε) := by
      have hsq : r ^ (2 * ε) ≤ δ ^ (2 * ε) :=
        Real.rpow_le_rpow hrpos.le hrδ.le (by linarith)
      have hident : r ^ ε = r ^ (2 * ε) * r ^ (-ε) := by
        rw [← Real.rpow_add hrpos]
        congr 1
        ring
      rw [hident]
      exact mul_le_mul_of_nonneg_right hsq hpos2.le
    rw [abs_le]
    constructor
    · have hle : r ^ (-ε) / ε ≤ (δ ^ (2 * ε) + 1) / ε * r ^ (-ε) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hε]
        have hnn : 0 ≤ δ ^ (2 * ε) * r ^ (-ε) := by positivity
        linarith
      linarith
    · have hle1 : r ^ ε / ε ≤ δ ^ (2 * ε) * r ^ (-ε) / ε :=
        div_le_div_of_nonneg_right hrpow_le hε.le
      have hle2 : δ ^ (2 * ε) * r ^ (-ε) / ε ≤ (δ ^ (2 * ε) + 1) / ε * r ^ (-ε) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hε]
        linarith
      linarith

/-- The set integral of an odd function over any negation-invariant subset of $\mathbb{R}$
vanishes. -/
theorem integral_odd_eq_zero_of_symm {S : Set ℝ} {f : ℝ → ℝ}
    (hS : ∀ t, -t ∈ S ↔ t ∈ S) (hf : ∀ t, f (-t) = -f t) :
    ∫ t in S, f t = 0 := by
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' S = S := Set.ext hS
  have hmp : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
    Measure.measurePreserving_neg volume
  have heq : ∫ t in S, f t = -(∫ t in S, f t) := by
    calc
      ∫ t in S, f t = ∫ t in (fun t : ℝ ↦ -t) ⁻¹' S, f (-t) :=
        (hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f S).symm
      _ = ∫ t in S, -f t := by rw [hpre]; simp_rw [hf]
      _ = -(∫ t in S, f t) := integral_neg f
  linarith

/-- Translation invariance of 1D windowed integrals: if `Metric.ball x δ ⊆ S`, integrating
$f(y - x)\,w_\delta(y - x)$ over $S$ coincides with the full-line integral
$\int_{\mathbb{R}} f(t)\,w_\delta(t)\,dt$. -/
theorem setIntegral_windowFn_sub_eq_integral {δ x : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hball : Metric.ball x δ ⊆ S) :
    ∫ y in S, f (y - x) * windowFn δ (y - x) = ∫ t, f t * windowFn δ t := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_sub_right_eq_self (fun t ↦ f t * windowFn δ t) x
  · intro y hy
    have hnot : y ∉ Metric.ball x δ := fun h ↦ hy (hball h)
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at hnot
    simp [windowFn_eq_zero_of_le hnot]

private lemma integrable_windowFn_div_rpow_of_lt_one {δ α : ℝ} (hδ : 0 < δ) (hα : α < 1) :
    Integrable (fun t : ℝ ↦ windowFn δ t / |t| ^ α) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ ‖t‖ ^ (-α)) (Metric.ball 0 δ) volume :=
    (TauCeti.integrableOn_norm_rpow_ball_iff hδ).mpr (by
      rw [Module.finrank_self, Nat.cast_one]
      linarith)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ windowFn δ t / |t| ^ α) volume :=
    (((continuous_windowFn hδ).measurable).div
      ((continuous_abs.measurable).pow_const α)).aestronglyMeasurable
  have hon : IntegrableOn (fun t : ℝ ↦ windowFn δ t / |t| ^ α) (Metric.ball 0 δ) volume := by
    refine hdom.mono' hmeas.restrict (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (windowFn_nonneg δ t),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α), Real.norm_eq_abs,
      Real.rpow_neg (abs_nonneg t), ← one_div]
    exact div_le_div_of_nonneg_right (windowFn_le_one δ t) (Real.rpow_nonneg (abs_nonneg t) α)
  rw [← integrable_indicator_iff measurableSet_ball] at hon
  refine hon.congr (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Metric.ball (0 : ℝ) δ
  · simp [ht]
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt] at ht
    simp [Set.indicator_of_notMem, Metric.mem_ball, not_lt.mpr ht, windowFn_eq_zero_of_le ht]

private lemma integral_windowFn_div_rpow_of_lt_one {δ α : ℝ} (hδ : 0 < δ) (hα : α < 1) :
    ∫ t : ℝ, windowFn δ t / |t| ^ α =
      2 * δ ^ (1 - α) *
        (1 / (1 - α) - 35 / (5 - α) + 84 / (6 - α) - 70 / (7 - α) + 20 / (8 - α)) := by
  let f : ℝ → ℝ := fun t ↦ windowFn δ t / |t| ^ α
  have hf_int : Integrable f := integrable_windowFn_div_rpow_of_lt_one hδ hα
  have hfull : ∫ t : ℝ, f t = ∫ t in Ioo (-δ) δ, f t := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have hge : δ ≤ |t| := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
      rcases ht with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    simp [f, windowFn_eq_zero_of_le hge]
  have hsymm : ∫ t in (-δ)..δ, f t = 2 * ∫ t in (0 : ℝ)..δ, f t := by
    have hsplit : (∫ t in (-δ)..(0 : ℝ), f t) + (∫ t in (0 : ℝ)..δ, f t) =
        ∫ t in (-δ)..δ, f t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_int.intervalIntegrable) (hf_int.intervalIntegrable)
    have hneg : ∫ t in (-δ)..(0 : ℝ), f t = ∫ t in (0 : ℝ)..δ, f t := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := δ) f
      simpa [f] using hc.symm
    linarith
  have h1 : ∫ t : ℝ, f t = 2 * ∫ t in (0 : ℝ)..δ, f t := by
    rw [hfull, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ), hsymm]
  let g : ℝ → ℝ := fun t ↦
    t ^ (-α) - 35 * (δ ^ 4)⁻¹ * t ^ (4 - α) + 84 * (δ ^ 5)⁻¹ * t ^ (5 - α) -
      70 * (δ ^ 6)⁻¹ * t ^ (6 - α) + 20 * (δ ^ 7)⁻¹ * t ^ (7 - α)
  have hfg : EqOn f g (Ioo 0 δ) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have htδ : t < δ := ht.2
    have habs : |t| = t := abs_of_pos ht0
    have hpow : ∀ k : ℕ, (t / δ) ^ k / t ^ α = (δ ^ k)⁻¹ * t ^ ((k : ℝ) - α) := by
      intro k
      rw [div_pow, div_div, mul_comm (δ ^ k), ← div_div, ← Real.rpow_natCast t k,
        ← Real.rpow_sub ht0, div_eq_inv_mul]
    have h0 : 1 / t ^ α = t ^ (-α) := by rw [one_div, ← Real.rpow_neg ht0.le]
    simp only [f, g, windowFn, habs, htδ, ite_true, windowPoly]
    have h4 := hpow 4
    have h5 := hpow 5
    have h6 := hpow 6
    have h7 := hpow 7
    norm_num at h4 h5 h6 h7
    calc
      (1 - 35 * (t / δ) ^ 4 + 84 * (t / δ) ^ 5 - 70 * (t / δ) ^ 6 + 20 * (t / δ) ^ 7) / t ^ α
          = 1 / t ^ α - 35 * ((t / δ) ^ 4 / t ^ α) + 84 * ((t / δ) ^ 5 / t ^ α) -
              70 * ((t / δ) ^ 6 / t ^ α) + 20 * ((t / δ) ^ 7 / t ^ α) := by ring
      _ = t ^ (-α) - 35 * (δ ^ 4)⁻¹ * t ^ (4 - α) + 84 * (δ ^ 5)⁻¹ * t ^ (5 - α) -
            70 * (δ ^ 6)⁻¹ * t ^ (6 - α) + 20 * (δ ^ 7)⁻¹ * t ^ (7 - α) := by
          rw [h0, h4, h5, h6, h7]; ring
  have hhalf : ∫ t in (0 : ℝ)..δ, f t = ∫ t in (0 : ℝ)..δ, g t := by
    rw [intervalIntegral.integral_of_le hδ.le, intervalIntegral.integral_of_le hδ.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo hfg
  have hterm : ∀ k : ℕ,
      ∫ t in (0 : ℝ)..δ, t ^ ((k : ℝ) - α) = δ ^ ((k : ℝ) + 1 - α) / ((k : ℝ) + 1 - α) := by
    intro k
    have hk : -1 < (k : ℝ) - α := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    rw [integral_rpow (Or.inl hk)]
    have hpos : 0 < (k : ℝ) - α + 1 := by linarith
    rw [Real.zero_rpow hpos.ne', sub_zero]
    have hexp : (k : ℝ) - α + 1 = (k : ℝ) + 1 - α := by ring
    rw [hexp]
  have hscale : ∀ k : ℕ,
      (δ ^ k)⁻¹ * (δ ^ ((k : ℝ) + 1 - α) / ((k : ℝ) + 1 - α)) =
        δ ^ (1 - α) / ((k : ℝ) + 1 - α) := by
    intro k
    have hsplit : δ ^ ((k : ℝ) + 1 - α) = δ ^ k * δ ^ (1 - α) := by
      rw [show (k : ℝ) + 1 - α = (k : ℝ) + (1 - α) by ring, Real.rpow_add hδ, Real.rpow_natCast]
    rw [hsplit]
    have hδk : δ ^ k ≠ 0 := pow_ne_zero k hδ.ne'
    field_simp [hδk]
  have hi0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α)) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi4 : IntervalIntegrable (fun t : ℝ ↦ 35 * (δ ^ 4)⁻¹ * t ^ (4 - α)) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hi5 : IntervalIntegrable (fun t : ℝ ↦ 84 * (δ ^ 5)⁻¹ * t ^ (5 - α)) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hi6 : IntervalIntegrable (fun t : ℝ ↦ 70 * (δ ^ 6)⁻¹ * t ^ (6 - α)) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hi7 : IntervalIntegrable (fun t : ℝ ↦ 20 * (δ ^ 7)⁻¹ * t ^ (7 - α)) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hg_eval : ∫ t in (0 : ℝ)..δ, g t =
      δ ^ (1 - α) *
        (1 / (1 - α) - 35 / (5 - α) + 84 / (6 - α) - 70 / (7 - α) + 20 / (8 - α)) := by
    simp only [g]
    rw [intervalIntegral.integral_add (((hi0.sub hi4).add hi5).sub hi6) hi7,
      intervalIntegral.integral_sub ((hi0.sub hi4).add hi5) hi6,
      intervalIntegral.integral_add (hi0.sub hi4) hi5,
      intervalIntegral.integral_sub hi0 hi4,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have ht0 := hterm 0
    have ht4 := hterm 4
    have ht5 := hterm 5
    have ht6 := hterm 6
    have ht7 := hterm 7
    have hs4 := hscale 4
    have hs5 := hscale 5
    have hs6 := hscale 6
    have hs7 := hscale 7
    norm_num at ht0 ht4 ht5 ht6 ht7 hs4 hs5 hs6 hs7
    rw [ht0, ht4, ht5, ht6, ht7]
    calc
      δ ^ (1 - α) / (1 - α) - 35 * (δ ^ 4)⁻¹ * (δ ^ (5 - α) / (5 - α)) +
          84 * (δ ^ 5)⁻¹ * (δ ^ (6 - α) / (6 - α)) -
          70 * (δ ^ 6)⁻¹ * (δ ^ (7 - α) / (7 - α)) +
          20 * (δ ^ 7)⁻¹ * (δ ^ (8 - α) / (8 - α))
          = δ ^ (1 - α) / (1 - α) - 35 * ((δ ^ 4)⁻¹ * (δ ^ (5 - α) / (5 - α))) +
              84 * ((δ ^ 5)⁻¹ * (δ ^ (6 - α) / (6 - α))) -
              70 * ((δ ^ 6)⁻¹ * (δ ^ (7 - α) / (7 - α))) +
              20 * ((δ ^ 7)⁻¹ * (δ ^ (8 - α) / (8 - α))) := by ring
      _ = δ ^ (1 - α) / (1 - α) - 35 * (δ ^ (1 - α) / (5 - α)) +
            84 * (δ ^ (1 - α) / (6 - α)) - 70 * (δ ^ (1 - α) / (7 - α)) +
            20 * (δ ^ (1 - α) / (8 - α)) := by rw [hs4, hs5, hs6, hs7]
      _ = δ ^ (1 - α) *
            (1 / (1 - α) - 35 / (5 - α) + 84 / (6 - α) - 70 / (7 - α) + 20 / (8 - α)) := by
          ring
  rw [h1, hhalf, hg_eval]
  ring

private lemma integral_windowFn_div_rpow_pos_of_lt_one {δ α : ℝ} (hδ : 0 < δ) (hα : α < 1) :
    0 < ∫ t : ℝ, windowFn δ t / |t| ^ α := by
  let f : ℝ → ℝ := fun t ↦ windowFn δ t / |t| ^ α
  have hnn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun t ↦
    div_nonneg (windowFn_nonneg δ t) (Real.rpow_nonneg (abs_nonneg t) α)
  rw [integral_pos_iff_support_of_nonneg_ae hnn (integrable_windowFn_div_rpow_of_lt_one hδ hα)]
  have hsub : Ioo (0 : ℝ) (δ / 2) ⊆ Function.support f := by
    intro t ht
    have hlt : |t| < δ := by rw [abs_of_pos ht.1]; linarith [ht.2]
    have ht_div : t / δ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1.le hδ.le, by
      rw [div_le_one hδ]; linarith [ht.2]⟩
    have hhalf_le : t / δ ≤ (1 : ℝ) / 2 := by rw [div_le_div_iff₀ hδ two_pos]; linarith [ht.2]
    have hwp_half : windowPoly ((1 : ℝ) / 2) = 1 / 2 := by norm_num [windowPoly]
    have hwpos : 0 < windowFn δ t := by
      rw [windowFn, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), abs_of_pos ht.1]
      have hge := windowPoly_antitoneOn ht_div ⟨by norm_num, by norm_num⟩ hhalf_le
      linarith
    have hpowpos : 0 < |t| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr ht.1.ne') α
    exact (div_pos hwpos hpowpos).ne'
  exact lt_of_lt_of_le (by simp [hδ]) (measure_mono hsub)

/-- Integrability of the 1D symmetric singularity-regularization kernel
$t \mapsto w_\delta(t) / |t|^{2\beta - 1}$ for $\delta > 0$ and $\beta \in (0, 1)$. -/
theorem integrable_windowFn_div_rpow {δ β : ℝ} (hδ : 0 < δ) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ windowFn δ t / |t| ^ (2 * β - 1)) :=
  integrable_windowFn_div_rpow_of_lt_one hδ (by linarith [hβ.2])

/-- Exact analytic evaluation of the 1D symmetric window integral
$$\int_{\mathbb{R}} \frac{w_\delta(t)}{|t|^{2\beta - 1}}\,dt
  = 2\delta^{2 - 2\beta}\left(\frac{1}{2 - 2\beta} - \frac{35}{6 - 2\beta}
    + \frac{84}{7 - 2\beta} - \frac{70}{8 - 2\beta} + \frac{20}{9 - 2\beta}\right)$$
for $\delta > 0$ and $\beta \in (0, 1)$. -/
theorem integral_windowFn_div_rpow_eq {δ β : ℝ} (hδ : 0 < δ) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∫ t : ℝ, windowFn δ t / |t| ^ (2 * β - 1) =
      2 * δ ^ (2 - 2 * β) *
        (1 / (2 - 2 * β) - 35 / (6 - 2 * β) + 84 / (7 - 2 * β) -
          70 / (8 - 2 * β) + 20 / (9 - 2 * β)) := by
  rw [integral_windowFn_div_rpow_of_lt_one hδ (by linarith [hβ.2])]
  congr 1 <;> ring_nf

/-- Positivity of the 1D symmetric window integral for $\delta > 0$ and $\beta \in (0, 1)$. -/
theorem integral_windowFn_div_rpow_pos {δ β : ℝ} (hδ : 0 < δ) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    0 < ∫ t : ℝ, windowFn δ t / |t| ^ (2 * β - 1) :=
  integral_windowFn_div_rpow_pos_of_lt_one hδ (by linarith [hβ.2])

/-- Integrability of the 1D variable-order logarithmic window kernel
$t \mapsto w_\delta(t)\,\log |t| / |t|^{2\beta - 1}$ for $\delta > 0$ and $\beta \in (0, 1)$. -/
theorem integrable_windowFn_mul_log_div_rpow {δ β : ℝ} (hδ : 0 < δ) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ windowFn δ t * Real.log |t| / |t| ^ (2 * β - 1)) := by
  let ε : ℝ := 1 - β
  have hε : 0 < ε := sub_pos.mpr hβ.2
  let C : ℝ := (δ ^ (2 * ε) + 1) / ε
  have hC : 0 ≤ C := by positivity
  have hdom : IntegrableOn (fun t : ℝ ↦ C * ‖t‖ ^ (-(2 * β - 1 + ε))) (Metric.ball 0 δ) volume :=
    ((TauCeti.integrableOn_norm_rpow_ball_iff hδ).mpr (by
      rw [Module.finrank_self, Nat.cast_one]
      dsimp [ε]
      linarith [hβ.2])).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ windowFn δ t * Real.log |t| / |t| ^ (2 * β - 1)) volume :=
    ((((continuous_windowFn hδ).measurable).mul
      (Real.measurable_log.comp continuous_abs.measurable)).div
      ((continuous_abs.measurable).pow_const (2 * β - 1))).aestronglyMeasurable
  have hon : IntegrableOn
      (fun t : ℝ ↦ windowFn δ t * Real.log |t| / |t| ^ (2 * β - 1)) (Metric.ball 0 δ) volume := by
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (windowFn_nonneg δ t),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), Real.norm_eq_abs]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [abs_zero, Real.log_zero, mul_zero, zero_div]
      exact mul_nonneg hC (Real.rpow_nonneg le_rfl _)
    · have habs_pos : 0 < |t| := abs_pos.mpr ht0
      have hlog := abs_log_le_mul_rpow_neg hδ hε (abs_nonneg t) ht
      calc
        windowFn δ t * |Real.log (|t|)| / |t| ^ (2 * β - 1)
            ≤ 1 * (C * |t| ^ (-ε)) / |t| ^ (2 * β - 1) := by
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg t) _)
              exact mul_le_mul (windowFn_le_one δ t) hlog (abs_nonneg _) zero_le_one
        _ = C * (|t| ^ (-ε) / |t| ^ (2 * β - 1)) := by ring
        _ = C * |t| ^ (-(2 * β - 1 + ε)) := by
              rw [← Real.rpow_sub habs_pos]
              congr 2
              ring
  rw [← integrable_indicator_iff measurableSet_ball] at hon
  refine hon.congr (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Metric.ball (0 : ℝ) δ
  · simp [ht]
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt] at ht
    simp [Set.indicator_of_notMem, Metric.mem_ball, not_lt.mpr ht, windowFn_eq_zero_of_le ht]

/-- Integrability of the 1D non-symmetric window kernel $t \mapsto w_\delta(t) / |t|^\beta$ for
$\delta > 0$ and $\beta \in (0, 1)$. -/
theorem integrable_windowFn_div_rpow_beta {δ β : ℝ} (hδ : 0 < δ) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ windowFn δ t / |t| ^ β) :=
  integrable_windowFn_div_rpow_of_lt_one hδ hβ.2

/-- Exact analytic evaluation of the 1D non-symmetric window integral
$$\int_{\mathbb{R}} \frac{w_\delta(t)}{|t|^\beta}\,dt
  = 2\delta^{1 - \beta}\left(\frac{1}{1 - \beta} - \frac{35}{5 - \beta}
    + \frac{84}{6 - \beta} - \frac{70}{7 - \beta} + \frac{20}{8 - \beta}\right)$$
for $\delta > 0$ and $\beta \in (0, 1)$. -/
theorem integral_windowFn_div_rpow_beta_eq {δ β : ℝ} (hδ : 0 < δ) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    ∫ t : ℝ, windowFn δ t / |t| ^ β =
      2 * δ ^ (1 - β) *
        (1 / (1 - β) - 35 / (5 - β) + 84 / (6 - β) - 70 / (7 - β) + 20 / (8 - β)) :=
  integral_windowFn_div_rpow_of_lt_one hδ hβ.2

/-- Positivity of the 1D non-symmetric window integral for $\delta > 0$ and $\beta \in (0, 1)$. -/
theorem integral_windowFn_div_rpow_beta_pos {δ β : ℝ} (hδ : 0 < δ) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    0 < ∫ t : ℝ, windowFn δ t / |t| ^ β :=
  integral_windowFn_div_rpow_pos_of_lt_one hδ hβ.2

end OneDimIntegrals

/-! ### Multidimensional coordinate symmetries and weighted radial integrability -/

section MultiDimIntegrals

variable {n : ℕ}

/-- Linear isometry of `EuclideanSpace ℝ (Fin n)` negating the `d`-th coordinate and fixing all
other coordinates. -/
noncomputable def reflectCoord (d : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
    if i = d then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- Definitional unfolding of `reflectCoord`. -/
theorem reflectCoord_def (d : Fin n) :
    reflectCoord d = LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
      if i = d then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ :=
  rfl

@[simp, grind =]
theorem reflectCoord_apply (d : Fin n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reflectCoord d x i = if i = d then -x i else x i := by
  simp only [reflectCoord, LinearIsometryEquiv.piLpCongrRight_apply, WithLp.ofLp_toLp]
  split_ifs <;> rfl

@[simp, grind =]
theorem reflectCoord_symm (d : Fin n) : (reflectCoord d).symm = reflectCoord d := by
  apply LinearIsometryEquiv.ext
  intro x
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  simp only [reflectCoord_apply]
  split_ifs <;> simp

@[simp]
theorem reflectCoord_reflectCoord (d : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    reflectCoord d (reflectCoord d x) = x := by
  ext i
  simp only [reflectCoord_apply]
  split_ifs <;> simp

/-- `reflectCoord d` preserves Lebesgue measure on `EuclideanSpace ℝ (Fin n)`. -/
theorem reflectCoord_measurePreserving (d : Fin n) :
    MeasurePreserving (reflectCoord d) volume volume :=
  (reflectCoord d).measurePreserving

/-- Linear isometry of `EuclideanSpace ℝ (Fin n)` swapping coordinates `d₁` and `d₂`. -/
noncomputable def swapCoord (d₁ d₂ : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap d₁ d₂)

/-- Definitional unfolding of `swapCoord`. -/
theorem swapCoord_def (d₁ d₂ : Fin n) :
    swapCoord d₁ d₂ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap d₁ d₂) :=
  rfl

@[simp, grind =]
theorem swapCoord_apply (d₁ d₂ : Fin n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    swapCoord d₁ d₂ x i = x (Equiv.swap d₁ d₂ i) :=
  rfl

@[simp, grind =]
theorem swapCoord_symm (d₁ d₂ : Fin n) : (swapCoord d₁ d₂).symm = swapCoord d₁ d₂ := by
  simp [swapCoord]

@[simp]
theorem swapCoord_swapCoord (d₁ d₂ : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    swapCoord d₁ d₂ (swapCoord d₁ d₂ x) = x := by
  ext i
  simp

/-- `swapCoord d₁ d₂` preserves Lebesgue measure on `EuclideanSpace ℝ (Fin n)`. -/
theorem swapCoord_measurePreserving (d₁ d₂ : Fin n) :
    MeasurePreserving (swapCoord d₁ d₂) volume volume :=
  (swapCoord d₁ d₂).measurePreserving

/-- Vanishing of radial-times-linear-coordinate integrals over any set invariant under reflection
of coordinate `d`. -/
theorem integral_radial_mul_coord_eq_zero {g : ℝ → ℝ} (d : Fin n)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ t, reflectCoord d t ∈ S ↔ t ∈ S) :
    ∫ t in S, g ‖t‖ * t d = 0 := by
  have hpre : reflectCoord d ⁻¹' S = S := Set.ext hS
  have heq : ∫ t in S, g ‖t‖ * t d = -(∫ t in S, g ‖t‖ * t d) := by
    calc
      ∫ t in S, g ‖t‖ * t d
          = ∫ t in reflectCoord d ⁻¹' S, g ‖reflectCoord d t‖ * reflectCoord d t d :=
            ((reflectCoord_measurePreserving d).setIntegral_preimage_emb
              (reflectCoord d).toMeasurableEquiv.measurableEmbedding
              (fun t ↦ g ‖t‖ * t d) S).symm
      _ = ∫ t in S, -(g ‖t‖ * t d) := by
            rw [hpre]
            simp [mul_neg]
      _ = -(∫ t in S, g ‖t‖ * t d) := integral_neg _
  linarith

/-- Vanishing of radial-times-off-diagonal cross-coordinate integrals ($d_1 \ne d_2$) over any
set invariant under reflection of coordinate `d₁`. -/
theorem integral_radial_mul_coord_mul_coord_eq_zero_of_ne {g : ℝ → ℝ}
    {d₁ d₂ : Fin n} (hne : d₁ ≠ d₂) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ t, reflectCoord d₁ t ∈ S ↔ t ∈ S) :
    ∫ t in S, g ‖t‖ * (t d₁ * t d₂) = 0 := by
  have hpre : reflectCoord d₁ ⁻¹' S = S := Set.ext hS
  have heq : ∫ t in S, g ‖t‖ * (t d₁ * t d₂) = -(∫ t in S, g ‖t‖ * (t d₁ * t d₂)) := by
    calc
      ∫ t in S, g ‖t‖ * (t d₁ * t d₂)
          = ∫ t in reflectCoord d₁ ⁻¹' S,
              g ‖reflectCoord d₁ t‖ * (reflectCoord d₁ t d₁ * reflectCoord d₁ t d₂) :=
            ((reflectCoord_measurePreserving d₁).setIntegral_preimage_emb
              (reflectCoord d₁).toMeasurableEquiv.measurableEmbedding
              (fun t ↦ g ‖t‖ * (t d₁ * t d₂)) S).symm
      _ = ∫ t in S, -(g ‖t‖ * (t d₁ * t d₂)) := by
            rw [hpre]
            simp [hne.symm, mul_neg, neg_mul]
      _ = -(∫ t in S, g ‖t‖ * (t d₁ * t d₂)) := integral_neg _
  linarith

/-- Equipartition of squared coordinates in radial integrals: if $S$ is invariant under all
coordinate swaps and $t \mapsto g(\|t\|)\,\|t\|^2$ is integrable on $S$, then for any coordinate
$d \in \mathrm{Fin}\,n$,
$$\int_S g(\|t\|)\,t_d^2\,dt = \frac{1}{n} \int_S g(\|t\|)\,\|t\|^2\,dt.$$ -/
theorem integral_radial_mul_coord_sq_eq {g : ℝ → ℝ} (d : Fin n)
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : ∀ d₁ d₂ : Fin n, ∀ t, swapCoord d₁ d₂ t ∈ S ↔ t ∈ S)
    (hint : IntegrableOn (fun t : EuclideanSpace ℝ (Fin n) ↦ g ‖t‖ * ‖t‖ ^ 2) S) :
    ∫ t in S, g ‖t‖ * (t d) ^ 2 = (1 / (n : ℝ)) * ∫ t in S, g ‖t‖ * ‖t‖ ^ 2 := by
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le d.1) d.2
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hint_j : ∀ j : Fin n,
      IntegrableOn (fun t : EuclideanSpace ℝ (Fin n) ↦ g ‖t‖ * (t j) ^ 2) S := by
    intro j
    have hfac_meas : Measurable (fun t : EuclideanSpace ℝ (Fin n) ↦ (t j) ^ 2 / ‖t‖ ^ 2) :=
      (((EuclideanSpace.proj j).continuous.measurable).pow_const 2).div
        (continuous_norm.measurable.pow_const 2)
    have hprod_eq : (fun t : EuclideanSpace ℝ (Fin n) ↦ g ‖t‖ * (t j) ^ 2) =
        fun t ↦ (g ‖t‖ * ‖t‖ ^ 2) * ((t j) ^ 2 / ‖t‖ ^ 2) := by
      funext t
      by_cases ht : t = 0
      · subst ht; simp
      · have hnsq : ‖t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)
        field_simp [hnsq]
    have hmeas : AEStronglyMeasurable
        (fun t : EuclideanSpace ℝ (Fin n) ↦ g ‖t‖ * (t j) ^ 2) (volume.restrict S) := by
      rw [hprod_eq]
      exact hint.aestronglyMeasurable.mul hfac_meas.aestronglyMeasurable
    refine Integrable.mono hint hmeas (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg (t j)), abs_of_nonneg (sq_nonneg ‖t‖)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hle : |t j| ≤ ‖t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t j
    nlinarith [sq_abs (t j), abs_nonneg (t j), norm_nonneg t]
  have hswap : ∀ j : Fin n,
      ∫ t in S, g ‖t‖ * (t j) ^ 2 = ∫ t in S, g ‖t‖ * (t d) ^ 2 := by
    intro j
    have hpre : swapCoord j d ⁻¹' S = S := Set.ext (hS j d)
    calc
      ∫ t in S, g ‖t‖ * (t j) ^ 2
          = ∫ t in swapCoord j d ⁻¹' S, g ‖swapCoord j d t‖ * (swapCoord j d t j) ^ 2 :=
            ((swapCoord_measurePreserving j d).setIntegral_preimage_emb
              (swapCoord j d).toMeasurableEquiv.measurableEmbedding
              (fun t ↦ g ‖t‖ * (t j) ^ 2) S).symm
      _ = ∫ t in S, g ‖t‖ * (t d) ^ 2 := by
            rw [hpre]
            simp
  have hsum : ∫ t in S, g ‖t‖ * ‖t‖ ^ 2 = ∑ j : Fin n, ∫ t in S, g ‖t‖ * (t j) ^ 2 := by
    have heq : (fun t : EuclideanSpace ℝ (Fin n) ↦ g ‖t‖ * ‖t‖ ^ 2) =
        fun t ↦ ∑ j : Fin n, g ‖t‖ * (t j) ^ 2 := by
      funext t
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      congr 1 with j
      simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact integral_finsetSum Finset.univ fun j _ ↦ hint_j j
  have htotal : ∫ t in S, g ‖t‖ * ‖t‖ ^ 2 = (n : ℝ) * ∫ t in S, g ‖t‖ * (t d) ^ 2 := by
    rw [hsum]
    simp_rw [hswap]
    simp
  rw [htotal]
  field_simp [hn_ne]

/-- Integrability of the $n$-dimensional radial window kernel
$t \mapsto w_\delta(\|t\|)\,\|t\|^2 / \|t\|^{n + 2\beta}$ for $n \ge 1$, $\delta > 0$, and
$\beta \in (0, 1)$. -/
theorem integrable_windowND_norm_sq_div_rpow (hn : 1 ≤ n) {δ β : ℝ} (hδ : 0 < δ)
    (hβ : β ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦
      windowFn δ ‖t‖ * ‖t‖ ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have hdom : IntegrableOn
      (fun t : EuclideanSpace ℝ (Fin n) ↦ ‖t‖ ^ (2 - ((n : ℝ) + 2 * β)))
      (Metric.ball 0 δ) volume :=
    (TauCeti.integrableOn_norm_rpow_ball_iff hδ).mpr (by
      rw [finrank_euclideanSpace_fin]
      linarith [hβ.2])
  have hmeas : AEStronglyMeasurable
      (fun t : EuclideanSpace ℝ (Fin n) ↦
        windowFn δ ‖t‖ * ‖t‖ ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)) volume :=
    ((((continuous_windowFn hδ).comp continuous_norm).measurable.mul
      (continuous_norm.measurable.pow_const 2)).div
      (continuous_norm.measurable.pow_const ((n : ℝ) + 2 * β))).aestronglyMeasurable
  have hon : IntegrableOn
      (fun t : EuclideanSpace ℝ (Fin n) ↦
        windowFn δ ‖t‖ * ‖t‖ ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β))
      (Metric.ball 0 δ) volume := by
    refine hdom.mono' hmeas.restrict (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (windowFn_nonneg δ ‖t‖),
      abs_of_nonneg (sq_nonneg ‖t‖),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _)]
    by_cases ht : t = 0
    · subst ht
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div]
      exact Real.rpow_nonneg le_rfl _
    · have hnpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
      calc
        windowFn δ ‖t‖ * ‖t‖ ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)
            ≤ 1 * ‖t‖ ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β) := by
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg t) _)
              exact mul_le_mul_of_nonneg_right (windowFn_le_one δ ‖t‖) (sq_nonneg ‖t‖)
        _ = ‖t‖ ^ (2 - ((n : ℝ) + 2 * β)) := by
              rw [one_mul, ← Real.rpow_natCast ‖t‖ 2, Nat.cast_ofNat, ← Real.rpow_sub hnpos]
  rw [← integrable_indicator_iff measurableSet_ball] at hon
  refine hon.congr (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ
  · simp [ht]
  · rw [Metric.mem_ball, dist_zero_right, not_lt] at ht
    have hge : δ ≤ |‖t‖| := by rwa [abs_of_nonneg (norm_nonneg t)]
    simp [Set.indicator_of_notMem, Metric.mem_ball, dist_zero_right, not_lt.mpr ht,
      windowFn_eq_zero_of_le hge]

/-- Integrability of the $n$-dimensional coordinate-squared window kernel
$t \mapsto w_\delta(\|t\|)\,t_d^2 / \|t\|^{n + 2\beta}$ for any coordinate $d \in \mathrm{Fin}\,n$,
$\delta > 0$, and $\beta \in (0, 1)$. -/
theorem integrable_windowND_coord_sq_div_rpow {δ β : ℝ} (hδ : 0 < δ)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (d : Fin n) :
    Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦
      windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le d.1) d.2)
  have hdom := integrable_windowND_norm_sq_div_rpow hn hδ hβ
  have hmeas : AEStronglyMeasurable
      (fun t : EuclideanSpace ℝ (Fin n) ↦
        windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)) volume :=
    ((((continuous_windowFn hδ).comp continuous_norm).measurable.mul
      (((EuclideanSpace.proj d).continuous.measurable).pow_const 2)).div
      (continuous_norm.measurable.pow_const ((n : ℝ) + 2 * β))).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (windowFn_nonneg δ ‖t‖),
    abs_of_nonneg (sq_nonneg (t d)), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _)]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg t) _)
  refine mul_le_mul_of_nonneg_left ?_ (windowFn_nonneg δ ‖t‖)
  have hle : |t d| ≤ ‖t‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t d
  nlinarith [sq_abs (t d), abs_nonneg (t d), norm_nonneg t]

/-- Integrability of the $n$-dimensional variable-order logarithmic coordinate-squared window kernel
$t \mapsto w_\delta(\|t\|)\,t_d^2\,\log \|t\| / \|t\|^{n + 2\beta}$ for any coordinate
$d \in \mathrm{Fin}\,n$, $\delta > 0$, and $\beta \in (0, 1)$. -/
theorem integrable_windowND_coord_sq_mul_log_div_rpow {δ β : ℝ} (hδ : 0 < δ)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (d : Fin n) :
    Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦
      windowFn δ ‖t‖ * (t d) ^ 2 * Real.log ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β)) := by
  have : Nonempty (Fin n) := ⟨d⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  let ε : ℝ := 1 - β
  have hε : 0 < ε := sub_pos.mpr hβ.2
  let C : ℝ := (δ ^ (2 * ε) + 1) / ε
  have hC : 0 ≤ C := by positivity
  have hdom : IntegrableOn
      (fun t : EuclideanSpace ℝ (Fin n) ↦ C * ‖t‖ ^ (2 - ((n : ℝ) + 2 * β) - ε))
      (Metric.ball 0 δ) volume :=
    ((TauCeti.integrableOn_norm_rpow_ball_iff hδ).mpr (by
      rw [finrank_euclideanSpace_fin]
      dsimp [ε]
      linarith [hβ.2])).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun t : EuclideanSpace ℝ (Fin n) ↦
        windowFn δ ‖t‖ * (t d) ^ 2 * Real.log ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β)) volume :=
    (((((continuous_windowFn hδ).comp continuous_norm).measurable.mul
      (((EuclideanSpace.proj d).continuous.measurable).pow_const 2)).mul
      (Real.measurable_log.comp continuous_norm.measurable)).div
      (continuous_norm.measurable.pow_const ((n : ℝ) + 2 * β))).aestronglyMeasurable
  have hon : IntegrableOn
      (fun t : EuclideanSpace ℝ (Fin n) ↦
        windowFn δ ‖t‖ * (t d) ^ 2 * Real.log ‖t‖ / ‖t‖ ^ ((n : ℝ) + 2 * β))
      (Metric.ball 0 δ) volume := by
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_nonneg (windowFn_nonneg δ ‖t‖),
      abs_of_nonneg (sq_nonneg (t d)), abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _)]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [norm_zero, Real.log_zero, abs_zero, mul_zero, zero_div]
      exact mul_nonneg hC (Real.rpow_nonneg le_rfl _)
    · have hnpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
      have hcoord : (t d) ^ 2 ≤ ‖t‖ ^ 2 := by
        have hle : |t d| ≤ ‖t‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t d
        nlinarith [sq_abs (t d), abs_nonneg (t d), norm_nonneg t]
      have hlog := abs_log_le_mul_rpow_neg hδ hε (norm_nonneg t) ht
      calc
        windowFn δ ‖t‖ * (t d) ^ 2 * |Real.log ‖t‖| / ‖t‖ ^ ((n : ℝ) + 2 * β)
            ≤ 1 * ‖t‖ ^ 2 * (C * ‖t‖ ^ (-ε)) / ‖t‖ ^ ((n : ℝ) + 2 * β) := by
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg t) _)
              refine mul_le_mul ?_ hlog (abs_nonneg _) (by positivity)
              exact mul_le_mul (windowFn_le_one δ ‖t‖) hcoord (sq_nonneg _) zero_le_one
        _ = C * (‖t‖ ^ (2 : ℝ) * ‖t‖ ^ (-ε) / ‖t‖ ^ ((n : ℝ) + 2 * β)) := by
              rw [← Real.rpow_natCast ‖t‖ 2, Nat.cast_ofNat]
              ring
        _ = C * ‖t‖ ^ (2 - ((n : ℝ) + 2 * β) - ε) := by
              rw [← Real.rpow_add hnpos, ← Real.rpow_sub hnpos]
              congr 2
              ring
  rw [← integrable_indicator_iff measurableSet_ball] at hon
  refine hon.congr (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ
  · simp [ht]
  · rw [Metric.mem_ball, dist_zero_right, not_lt] at ht
    have hge : δ ≤ |‖t‖| := by rwa [abs_of_nonneg (norm_nonneg t)]
    simp [Set.indicator_of_notMem, Metric.mem_ball, dist_zero_right, not_lt.mpr ht,
      windowFn_eq_zero_of_le hge]

/-- Positivity of the $n$-dimensional coordinate-squared window integral for any coordinate
$d \in \mathrm{Fin}\,n$, $\delta > 0$, and $\beta \in (0, 1)$. -/
theorem integral_windowND_coord_sq_div_rpow_pos {δ β : ℝ} (hδ : 0 < δ)
    (hβ : β ∈ Ioo (0 : ℝ) 1) (d : Fin n) :
    0 < ∫ t : EuclideanSpace ℝ (Fin n),
      windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun t ↦
    windowFn δ ‖t‖ * (t d) ^ 2 / ‖t‖ ^ ((n : ℝ) + 2 * β)
  have hnn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun t ↦
    div_nonneg (mul_nonneg (windowFn_nonneg δ ‖t‖) (sq_nonneg (t d)))
      (Real.rpow_nonneg (norm_nonneg t) _)
  rw [integral_pos_iff_support_of_nonneg_ae hnn (integrable_windowND_coord_sq_div_rpow hδ hβ d)]
  let U : Set (EuclideanSpace ℝ (Fin n)) := {t | ‖t‖ < δ / 2} ∩ {t | t d ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_ne.preimage (EuclideanSpace.proj d).continuous)
  have hU_ne : U.Nonempty := by
    refine ⟨(δ / 4) • EuclideanSpace.single d (1 : ℝ), ?_, ?_⟩
    · change ‖(δ / 4) • EuclideanSpace.single d (1 : ℝ)‖ < δ / 2
      rw [norm_smul, Real.norm_of_nonneg (by positivity), EuclideanSpace.single,
        PiLp.norm_single, norm_one, mul_one]
      linarith
    · change ((δ / 4) • EuclideanSpace.single d (1 : ℝ)) d ≠ 0
      simp [hδ.ne']
  have hsub : U ⊆ Function.support f := by
    intro t ⟨hnorm, htd⟩
    have hnorm' : ‖t‖ < δ / 2 := hnorm
    have htd' : t d ≠ 0 := htd
    have hlt : |‖t‖| < δ := by rw [abs_of_nonneg (norm_nonneg t)]; linarith
    have ht_div : ‖t‖ / δ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (norm_nonneg t) hδ.le, by
      rw [div_le_one hδ]; linarith⟩
    have hhalf_le : ‖t‖ / δ ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ hδ two_pos]; linarith
    have hwp_half : windowPoly ((1 : ℝ) / 2) = 1 / 2 := by norm_num [windowPoly]
    have hwpos : 0 < windowFn δ ‖t‖ := by
      rw [windowFn, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), abs_of_nonneg (norm_nonneg t)]
      have hge := windowPoly_antitoneOn ht_div ⟨by norm_num, by norm_num⟩ hhalf_le
      linarith
    have hnpos : 0 < ‖t‖ := by
      have hle : |t d| ≤ ‖t‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t d
      exact lt_of_lt_of_le (abs_pos.mpr htd') hle
    have hden : 0 < ‖t‖ ^ ((n : ℝ) + 2 * β) := Real.rpow_pos_of_pos hnpos _
    exact (div_pos (mul_pos hwpos (sq_pos_of_ne_zero htd')) hden).ne'
  exact lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hsub)

/-- Translation invariance of $n$-dimensional windowed integrals: if `Metric.ball x δ ⊆ S`,
integrating $f(y - x)\,w_\delta(\|y - x\|)$ over $S$ coincides with the full-space integral
$\int_{\mathbb{R}^n} f(t)\,w_\delta(\|t\|)\,dt$. -/
theorem setIntegral_windowND_sub_eq_integral {δ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hball : Metric.ball x δ ⊆ S) :
    ∫ y in S, f (y - x) * windowFn δ ‖y - x‖ = ∫ t, f t * windowFn δ ‖t‖ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_sub_right_eq_self (fun t ↦ f t * windowFn δ ‖t‖) x
  · intro y hy
    have hnot : y ∉ Metric.ball x δ := fun h ↦ hy (hball h)
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    have hge : δ ≤ |‖y - x‖| := by rwa [abs_of_nonneg (norm_nonneg _)]
    simp [windowFn_eq_zero_of_le hge]

end MultiDimIntegrals

end Papers.arxiv_2108_12772

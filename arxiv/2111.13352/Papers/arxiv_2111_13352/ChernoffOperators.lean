module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong, "A unified approach to
   higher order discrete and smooth isoperimetric inequalities", arXiv:2111.13352,
   https://arxiv.org/abs/2111.13352, DOI: https://doi.org/10.1112/mtk.12238. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PlanarSupport
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Green.Examples.CurveArea.Jordan

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Chernoff Shift Operators, Higher-Order Evolutes, and Width Identities

Foundational operators, geometric bridges, spectral calculations, and width-integral identities
for Section 7 (`\label{chernoff}`) of `arXiv:2111.13352v2` (*A unified approach to higher order
discrete and smooth isoperimetric inequalities*), imported by
`Papers.«arxiv-2111.13352».ChernoffInequality`.

## Main declarations

- Core definitions: `Papers.«arxiv-2111.13352».ConvexBody.generalizedWidth`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffShiftOp`,
  `Papers.«arxiv-2111.13352».ConvexBody.supportCurvOp`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffEig`,
  `Papers.«arxiv-2111.13352».ConvexBody.evoluteCurve`,
  `Papers.«arxiv-2111.13352».ConvexBody.algAreaCurve`,
  `Papers.«arxiv-2111.13352».ConvexBody.algMixedAreaCurve`,
  `Papers.«arxiv-2111.13352».ConvexBody.contDiff_iteratedDeriv_add`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffShiftOp_periodic`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffShiftOp_contDiff`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffShiftOp_strictlyConvex`.
- Geometric bridges: `Papers.«arxiv-2111.13352».ConvexBody.evoluteCurve_zero_re`,
  `Papers.«arxiv-2111.13352».ConvexBody.evoluteCurve_zero_im`,
  `Papers.«arxiv-2111.13352».ConvexBody.evoluteCurve_succ`,
  `Papers.«arxiv-2111.13352».ConvexBody.signedArea_evoluteCurve`,
  `Papers.«arxiv-2111.13352».ConvexBody.signedArea_polarize_evoluteCurve`,
  `Papers.«arxiv-2111.13352».ConvexBody.evoluteCurve_zero_injOn`,
  `Papers.«arxiv-2111.13352».ConvexBody.algAreaCurve_eq_enclosedArea`.
- Spectral & integral identities: `Papers.«arxiv-2111.13352».ConvexBody.chernoffEig_zero`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffEig_one`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffEig_eq_zero_of_not_dvd`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffEig_mul_dvd`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffEig_mem`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffEig_neg`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffEig_ge_one_sub_sq`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffShiftOp_sq_eq_generalizedWidth`,
  `Papers.«arxiv-2111.13352».ConvexBody.chernoffShiftOp_iterate_add_two`,
  `Papers.«arxiv-2111.13352».ConvexBody.fourierCoeffOn_chernoffShiftOp`,
  `Papers.«arxiv-2111.13352».ConvexBody.integral_generalizedWidth_mul_shift`,
  `Papers.«arxiv-2111.13352».ConvexBody.integral_generalizedWidth_sq`.

## Source correspondence

- `main.tex` (`arXiv:2111.13352v2`, Section 7):
  - Definitions & spectrum: `generalizedWidth`, `chernoffShiftOp`,
    `supportCurvOp`, `chernoffEig`, `fourierCoeffOn_chernoffShiftOp`.
  - `(7.2)` (`\eqref{ou}`): `integral_generalizedWidth_mul_shift`.
  - Evolutes & `(7.3)` (`\eqref{alg area}`): `evoluteCurve`, `evoluteCurve_succ`,
    `signedArea_evoluteCurve`, `signedArea_polarize_evoluteCurve`, `algAreaCurve_eq_enclosedArea`.
  - Shift-power & even-order width identities: `chernoffShiftOp_iterate_add_two`,
    `integral_generalizedWidth_sq`.
  - Minor typos in intermediate displays (omitted `(-1)^r` before `(7.5)` and the mixed-area
    display, and `2n` for `2π` in the mixed-area integral) are noted in
    `README.md#formalization-notes`.
-/

public section

open MeasureTheory Set Complex intervalIntegral
open scoped Real Interval ContDiff Topology
open _root_.ConvexBody

namespace Papers.arxiv_2111_13352.ConvexBody

/-! ### Section 1: Core Definitions and Regularity API -/

/-- Generalized $k$-fold width $w_k(\theta) = \sum_{j=0}^{k-1} h(\theta + 2 j \pi / k)$. -/
noncomputable def generalizedWidth (k : ℕ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, h (θ + 2 * (j : ℝ) * Real.pi / k)

/-- Definitional unfolding of `ConvexBody.generalizedWidth`. -/
theorem generalizedWidth_def (k : ℕ) (h : ℝ → ℝ) (θ : ℝ) :
    generalizedWidth k h θ = ∑ j ∈ Finset.range k, h (θ + 2 * (j : ℝ) * Real.pi / k) := (rfl)

@[simp, grind =]
theorem generalizedWidth_zero (h : ℝ → ℝ) (θ : ℝ) : generalizedWidth 0 h θ = 0 := by
  rw [generalizedWidth_def, Finset.range_zero, Finset.sum_empty]

/-- For `k = 2`, `generalizedWidth` recovers classical width $h(\theta) + h(\theta + \pi)$. -/
theorem generalizedWidth_two (h : ℝ → ℝ) (θ : ℝ) :
    generalizedWidth 2 h θ = h θ + h (θ + Real.pi) := by
  rw [generalizedWidth_def, Finset.sum_range_succ, Finset.sum_range_one]; norm_num

/-- Generalized Chernoff shift operator
$T_k[h](\theta) = \frac{1}{k} \sum_{j=1}^k h(\theta + (2j - 1)\pi / k)$. -/
noncomputable def chernoffShiftOp (k : ℕ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 k, h (θ + (2 * (j : ℝ) - 1) * Real.pi / k)

/-- Definitional unfolding of `ConvexBody.chernoffShiftOp`. -/
theorem chernoffShiftOp_def (k : ℕ) (h : ℝ → ℝ) (θ : ℝ) :
    chernoffShiftOp k h θ =
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 k, h (θ + (2 * (j : ℝ) - 1) * Real.pi / k) := (rfl)

@[simp, grind =]
theorem chernoffShiftOp_zero (h : ℝ → ℝ) (θ : ℝ) : chernoffShiftOp 0 h θ = 0 := by
  rw [chernoffShiftOp_def]; simp

/-- Support-function curvature operator $A[h](\theta) = h(\theta) + h''(\theta)$. -/
noncomputable def supportCurvOp (h : ℝ → ℝ) (θ : ℝ) : ℝ := h θ + iteratedDeriv 2 h θ

/-- Definitional unfolding of `ConvexBody.supportCurvOp`. -/
theorem supportCurvOp_def (h : ℝ → ℝ) :
    supportCurvOp h = fun θ ↦ h θ + iteratedDeriv 2 h θ := (rfl)

@[simp, grind =]
theorem supportCurvOp_apply (h : ℝ → ℝ) (θ : ℝ) :
    supportCurvOp h θ = h θ + iteratedDeriv 2 h θ := (rfl)

/-- Fourier eigenvalue $\beta_n = \frac{1}{k} \sum_{j=1}^k \cos(n (2j - 1)\pi / k)$ of $T_k$. -/
noncomputable def chernoffEig (k : ℕ) (n : ℤ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 k, Real.cos ((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k)

/-- Definitional unfolding of `ConvexBody.chernoffEig`. -/
theorem chernoffEig_def (k : ℕ) (n : ℤ) :
    chernoffEig k n =
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 k, Real.cos ((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k) :=
  (rfl)

/-- The $r$-th order evolute (locus of curvature centers) curve
$\gamma_{(r)}(\theta) = (h^{(r)}(\theta) + i h^{(r+1)}(\theta)) i^r e^{i\theta}$. -/
noncomputable def evoluteCurve (r : ℕ) (h : ℝ → ℝ) (θ : ℝ) : ℂ :=
  ((iteratedDeriv r h θ : ℝ) + Complex.I * ((iteratedDeriv (r + 1) h θ : ℝ) : ℂ)) *
    Complex.I ^ r * Complex.exp (Complex.I * θ)

/-- Definitional unfolding of `ConvexBody.evoluteCurve`. -/
theorem evoluteCurve_def (r : ℕ) (h : ℝ → ℝ) (θ : ℝ) :
    evoluteCurve r h θ =
      ((iteratedDeriv r h θ : ℝ) + Complex.I * ((iteratedDeriv (r + 1) h θ : ℝ) : ℂ)) *
        Complex.I ^ r * Complex.exp (Complex.I * θ) := (rfl)

/-- Algebraic area $F[h] = \frac{1}{2} \int_0^{2\pi} (h(\theta)^2 - h'(\theta)^2)\,d\theta$. -/
noncomputable def algAreaCurve (h : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ ^ 2 - deriv h θ ^ 2)

/-- Definitional unfolding of `ConvexBody.algAreaCurve`. -/
theorem algAreaCurve_def (h : ℝ → ℝ) :
    algAreaCurve h = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ ^ 2 - deriv h θ ^ 2) :=
  (rfl)

/-- Algebraic mixed area
$F[h, g] = \frac{1}{2} \int_0^{2\pi} (h(\theta) g(\theta) - h'(\theta) g'(\theta))\,d\theta$. -/
noncomputable def algMixedAreaCurve (h g : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ * g θ - deriv h θ * deriv g θ)

/-- Definitional unfolding of `ConvexBody.algMixedAreaCurve`. -/
theorem algMixedAreaCurve_def (h g : ℝ → ℝ) :
    algMixedAreaCurve h g =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ * g θ - deriv h θ * deriv g θ) := (rfl)

@[simp, grind =]
theorem algMixedAreaCurve_self (h : ℝ → ℝ) : algMixedAreaCurve h h = algAreaCurve h := by
  rw [algMixedAreaCurve_def, algAreaCurve_def]; simp_rw [sq]

/-- Symmetry of `algMixedAreaCurve`. -/
theorem algMixedAreaCurve_symm (h g : ℝ → ℝ) :
    algMixedAreaCurve h g = algMixedAreaCurve g h := by
  rw [algMixedAreaCurve_def, algMixedAreaCurve_def]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Iterated derivatives of a $C^{r+n}$ real function are $C^n$. -/
theorem contDiff_iteratedDeriv_add (r n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (r + n : ℕ) f) :
    ContDiff ℝ n (iteratedDeriv r f) := by
  induction r generalizing f with
  | zero => simpa using hf
  | succ r ih =>
    have h1 : ContDiff ℝ ((r + n : ℕ) : ℕ) (deriv f) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((r + n : ℕ) + 1 : ℕ) f from by
        simpa [Nat.succ_add] using hf)).2.2
    simpa only [iteratedDeriv_succ'] using ih h1

private lemma sum_Icc_shift_eq_range {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (s : ℕ) (θ : ℝ) :
    ∑ m ∈ Finset.Icc 1 k, f (θ + (2 * (s : ℝ) + 2 * (m : ℝ) - 2) * Real.pi / k) =
      ∑ r ∈ Finset.range k, f (θ + 2 * (r : ℝ) * Real.pi / k) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : s % k < k := Nat.mod_lt s (by omega)
  have hmod : ∀ x < k, (s % k + x) % k = if s % k + x < k then s % k + x else s % k + x - k :=
    fun x hx ↦ by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · conv_lhs => rw [show s % k + x = (s % k + x - k) + k by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine Finset.sum_bij (fun m _ ↦ (s + (m - 1)) % k)
    (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun a ha b hb hab ↦ by
      simp only [Finset.mem_Icc] at ha hb
      have h1 : (s % k + (a - 1)) % k = (s % k + (b - 1)) % k := by
        rw [Nat.mod_add_mod, hab, ← Nat.mod_add_mod]
      rw [hmod (a - 1) (by omega), hmod (b - 1) (by omega)] at h1; split_ifs at h1 <;> omega)
    (fun r hr ↦ ⟨((r + k - s % k) % k) + 1, Finset.mem_Icc.mpr ⟨by omega, by
      have := Nat.mod_lt (r + k - s % k) (by omega : 0 < k); omega⟩, by
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show s % k + (r + k - s % k) = r + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]⟩)
    (fun m hm ↦ ?_)
  simp only [Finset.mem_Icc] at hm; let q : ℕ := (s + (m - 1)) / k
  have hcast : ((s + (m - 1) : ℕ) : ℝ) = (s : ℝ) + (m : ℝ) - 1 := by
    rw [Nat.cast_add, Nat.cast_sub hm.1, Nat.cast_one]; ring
  have hreal : (s : ℝ) + (m : ℝ) - 1 = (((s + (m - 1)) % k : ℕ) : ℝ) + (k : ℝ) * (q : ℝ) := by
    have hnat : ((s + (m - 1) : ℕ) : ℝ) = (((s + (m - 1)) % k : ℕ) : ℝ) + (k : ℝ) * (q : ℝ) := by
      exact_mod_cast (Nat.mod_add_div (s + (m - 1)) k).symm
    linarith
  have hang : θ + (2 * (s : ℝ) + 2 * (m : ℝ) - 2) * Real.pi / k =
      (θ + 2 * (((s + (m - 1)) % k : ℕ) : ℝ) * Real.pi / k) + (q : ℕ) * (2 * Real.pi) := by
    field_simp [hk_ne]; linear_combination 2 * Real.pi * hreal
  rw [hang, hf.nat_mul q]

/-- `chernoffShiftOp k` preserves $2\pi$-periodicity. -/
theorem chernoffShiftOp_periodic (k : ℕ) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) :
    Function.Periodic (chernoffShiftOp k h) (2 * Real.pi) := fun θ ↦ by
  rw [chernoffShiftOp_def, chernoffShiftOp_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show θ + 2 * Real.pi + (2 * (j : ℝ) - 1) * Real.pi / k =
      (θ + (2 * (j : ℝ) - 1) * Real.pi / k) + 2 * Real.pi by ring, hper]

/-- `chernoffShiftOp k` preserves $C^n$ regularity. -/
theorem chernoffShiftOp_contDiff (k : ℕ) {n : WithTop ℕ∞} {h : ℝ → ℝ} (hcd : ContDiff ℝ n h) :
    ContDiff ℝ n (chernoffShiftOp k h) := by
  rw [show chernoffShiftOp k h = fun θ ↦ (k : ℝ)⁻¹ *
      ∑ j ∈ Finset.Icc 1 k, h (θ + (2 * (j : ℝ) - 1) * Real.pi / k) from
    funext (chernoffShiftOp_def k h)]
  exact contDiff_const.mul (ContDiff.sum fun _ _ ↦ hcd.comp (contDiff_id.add contDiff_const))

/-- `chernoffShiftOp k` preserves $2\pi$-periodicity, $C^n$ regularity (`2 ≤ n`), and strict
convexity $h'' + h > 0$ (for `1 ≤ k`). -/
theorem chernoffShiftOp_strictlyConvex {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 2 ≤ n) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ n h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    Function.Periodic (chernoffShiftOp k h) (2 * Real.pi) ∧
      ContDiff ℝ n (chernoffShiftOp k h) ∧
      ∀ θ, 0 < deriv (deriv (chernoffShiftOp k h)) θ + chernoffShiftOp k h θ := by
  refine ⟨chernoffShiftOp_periodic k hper, chernoffShiftOp_contDiff k hcd, fun θ ↦ ?_⟩
  have hcd2 : ContDiff ℝ 2 h := hcd.of_le (by exact_mod_cast hn)
  have hd_shift : ∀ f : ℝ → ℝ, Differentiable ℝ f →
      deriv (chernoffShiftOp k f) = chernoffShiftOp k (deriv f) := fun f hf ↦ funext fun t ↦ by
    have hd : HasDerivAt (chernoffShiftOp k f) (chernoffShiftOp k (deriv f) t) t := by
      rw [show chernoffShiftOp k f = fun u ↦ (k : ℝ)⁻¹ *
          ∑ j ∈ Finset.Icc 1 k, f (u + (2 * (j : ℝ) - 1) * Real.pi / k) from
        funext (chernoffShiftOp_def k f), chernoffShiftOp_def]
      exact HasDerivAt.const_mul (k : ℝ)⁻¹ (HasDerivAt.fun_sum fun j _ ↦
        (hf (t + (2 * (j : ℝ) - 1) * Real.pi / k)).hasDerivAt.comp_add_const t _)
    exact hd.deriv
  rw [hd_shift h (hcd2.differentiable (by norm_num)),
    hd_shift (deriv h) hcd2.differentiable_deriv_two,
    chernoffShiftOp_def, chernoffShiftOp_def, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
    (Finset.sum_pos (fun _ _ ↦ hconv _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩)

/-! ### Section 2: Geometric Bridges — Support Curve, Higher-Order Evolutes, and Enclosed Area -/

/-- The real part of `evoluteCurve 0 h θ` equals `planarSupportCurve h θ 0`. -/
@[simp, grind =]
theorem evoluteCurve_zero_re (h : ℝ → ℝ) (θ : ℝ) :
    (evoluteCurve 0 h θ).re = planarSupportCurve h θ 0 := by
  rw [evoluteCurve_def, planarSupportCurve_def, pow_zero, mul_one, iteratedDeriv_zero,
    iteratedDeriv_one, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnitVec_zero_coord,
    planarTangentVec_zero_coord, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]; ring

/-- The imaginary part of `evoluteCurve 0 h θ` equals `planarSupportCurve h θ 1`. -/
@[simp, grind =]
theorem evoluteCurve_zero_im (h : ℝ → ℝ) (θ : ℝ) :
    (evoluteCurve 0 h θ).im = planarSupportCurve h θ 1 := by
  rw [evoluteCurve_def, planarSupportCurve_def, pow_zero, mul_one, iteratedDeriv_zero,
    iteratedDeriv_one, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.exp_ofReal_mul_I]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planarUnitVec_one_coord,
    planarTangentVec_one_coord, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re]; ring

/-- Locus-of-curvature-centers recursion:
$\gamma_{(r+1)}(\theta) = \gamma_{(r)}(\theta) - (h^{(r)}(\theta) + h^{(r+2)}(\theta))
i^r e^{i\theta}$. -/
theorem evoluteCurve_succ (r : ℕ) (h : ℝ → ℝ) (θ : ℝ) :
    evoluteCurve (r + 1) h θ =
      evoluteCurve r h θ -
        ((iteratedDeriv r h θ + iteratedDeriv (r + 2) h θ : ℝ) : ℂ) *
          (Complex.I ^ r * Complex.exp (Complex.I * θ)) := by
  rw [evoluteCurve_def, evoluteCurve_def, pow_succ]; push_cast
  linear_combination ((iteratedDeriv (r + 2) h θ : ℝ) : ℂ) * Complex.I ^ r *
    Complex.exp (Complex.I * θ) * Complex.I_sq

private lemma hasDerivAt_evoluteCurve (r : ℕ) {h : ℝ → ℝ} (hcd : ContDiff ℝ (r + 2 : ℕ) h)
    (θ : ℝ) :
    HasDerivAt (evoluteCurve r h)
      (Complex.I * ((iteratedDeriv r h θ + iteratedDeriv (r + 2) h θ : ℝ) : ℂ) *
        Complex.I ^ r * Complex.exp (Complex.I * θ)) θ := by
  rw [show evoluteCurve r h = fun t : ℝ ↦
      (((iteratedDeriv r h t : ℝ) : ℂ) + Complex.I * ((iteratedDeriv (r + 1) h t : ℝ) : ℂ)) *
        (Complex.I ^ r * Complex.exp (Complex.I * (t : ℂ))) from
    funext fun _ ↦ by rw [evoluteCurve_def]; ring]
  have hd0 : HasDerivAt (iteratedDeriv r h) (iteratedDeriv (r + 1) h θ) θ := by
    simpa only [iteratedDeriv_succ] using
      (hcd.differentiable_iteratedDeriv r (by exact_mod_cast (by omega : r < r + 2)) θ).hasDerivAt
  have hd1 : HasDerivAt (iteratedDeriv (r + 1) h) (iteratedDeriv (r + 2) h θ) θ := by
    simpa only [iteratedDeriv_succ] using
      (hcd.differentiable_iteratedDeriv (r + 1)
        (by exact_mod_cast (by omega : r + 1 < r + 2)) θ).hasDerivAt
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * θ)) θ :=
    (HasDerivAt.cexp (by simpa using
      (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I)).congr_deriv (by ring)
  refine ((hd0.ofReal_comp.add (hd1.ofReal_comp.const_mul Complex.I)).mul
    (hexp.const_mul (Complex.I ^ r))).congr_deriv ?_
  simp only [Pi.add_apply]; push_cast
  linear_combination ((iteratedDeriv (r + 1) h θ : ℝ) : ℂ) * Complex.I ^ r *
    Complex.exp (Complex.I * θ) * Complex.I_sq

private lemma integral_sq_sub_deriv_sq_eq {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcd : ContDiff ℝ 2 f) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ ^ 2 - deriv f θ ^ 2) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * (f θ + deriv (deriv f) θ) := by
  have hc0 := hcd.continuous; have hc1 := hcd.continuous_deriv (by norm_num)
  have hc2 : Continuous (deriv (deriv f)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      hcd.continuous_iteratedDeriv 2 le_rfl
  have hibp : ∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv f θ ^ 2 + f θ * deriv (deriv f) θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ f t * deriv f t)
      (f' := fun θ ↦ deriv f θ ^ 2 + f θ * deriv (deriv f) θ)
      (fun θ _ ↦ ((hcd.differentiable (by norm_num) θ).hasDerivAt.mul
        (hcd.differentiable_deriv_two θ).hasDerivAt).congr_deriv (by ring))
      (((hc1.pow 2).add (hc0.mul hc2)).intervalIntegrable _ _)]
    have hp0 := hper 0; have hp1 := hper.deriv 0
    simp only [zero_add] at hp0 hp1; rw [hp0, hp1, sub_self]
  have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (f θ * (f θ + deriv (deriv f) θ) - (f θ ^ 2 - deriv f θ ^ 2)) = 0 := by
    simpa only [show ∀ θ, f θ * (f θ + deriv (deriv f) θ) - (f θ ^ 2 - deriv f θ ^ 2) =
      deriv f θ ^ 2 + f θ * deriv (deriv f) θ from fun _ ↦ by ring] using hibp
  rw [intervalIntegral.integral_sub (f := fun θ ↦ f θ * (f θ + deriv (deriv f) θ))
      (g := fun θ ↦ f θ ^ 2 - deriv f θ ^ 2)
      ((hc0.mul (hc0.add hc2)).intervalIntegrable _ _)
      (((hc0.pow 2).sub (hc1.pow 2)).intervalIntegrable _ _), sub_eq_zero] at hsub
  exact hsub.symm

/-- Green's signed area of the $r$-th evolute curve equals `algAreaCurve (iteratedDeriv r h)`. -/
theorem signedArea_evoluteCurve (r : ℕ) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ (r + 2 : ℕ) h) :
    TauCeti.signedArea (evoluteCurve r h) 0 (2 * Real.pi) = algAreaCurve (iteratedDeriv r h) := by
  rw [TauCeti.signedArea_eq_of_ae_hasDerivAt
      (Filter.Eventually.of_forall fun θ _ ↦ hasDerivAt_evoluteCurve r hcd θ),
    algAreaCurve_def]
  have hpt : ∀ θ : ℝ,
      (evoluteCurve r h θ).re *
          (Complex.I * ((iteratedDeriv r h θ + iteratedDeriv (r + 2) h θ : ℝ) : ℂ) *
            Complex.I ^ r * Complex.exp (Complex.I * θ)).im -
        (evoluteCurve r h θ).im *
          (Complex.I * ((iteratedDeriv r h θ + iteratedDeriv (r + 2) h θ : ℝ) : ℂ) *
            Complex.I ^ r * Complex.exp (Complex.I * θ)).re =
      iteratedDeriv r h θ * (iteratedDeriv r h θ + iteratedDeriv (r + 2) h θ) := fun θ ↦ by
    set u : ℂ := Complex.I ^ r * Complex.exp (Complex.I * θ)
    have hu : u.re ^ 2 + u.im ^ 2 = 1 := by
      have hnu : ‖u‖ = 1 := by
        dsimp [u]; rw [norm_mul, norm_pow, norm_I, one_pow, one_mul,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnu, one_pow]
    have hz : evoluteCurve r h θ = (((iteratedDeriv r h θ : ℝ) : ℂ) +
        Complex.I * ((iteratedDeriv (r + 1) h θ : ℝ) : ℂ)) * u := by
      rw [evoluteCurve_def]; dsimp [u]; ring
    have hw : Complex.I * ((iteratedDeriv r h θ + iteratedDeriv (r + 2) h θ : ℝ) : ℂ) *
        Complex.I ^ r * Complex.exp (Complex.I * θ) =
        Complex.I * ((iteratedDeriv r h θ + iteratedDeriv (r + 2) h θ : ℝ) : ℂ) * u := by
      dsimp [u]; ring
    rw [hz, hw]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination iteratedDeriv r h θ * (iteratedDeriv r h θ + iteratedDeriv (r + 2) h θ) * hu
  simp_rw [hpt]
  have heq := integral_sq_sub_deriv_sq_eq (hper.iteratedDeriv r)
    (contDiff_iteratedDeriv_add r 2 hcd)
  have hdd : ∀ θ, deriv (deriv (iteratedDeriv r h)) θ = iteratedDeriv (r + 2) h θ := fun θ ↦ by
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
  simp_rw [hdd] at heq; rw [heq]; ring

/-- Polarization of Green's signed area on $r$-th evolutes recovers `algMixedAreaCurve`. -/
theorem signedArea_polarize_evoluteCurve (r : ℕ) {h g : ℝ → ℝ}
    (hh_per : Function.Periodic h (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi))
    (hh_cd : ContDiff ℝ (r + 2 : ℕ) h) (hg_cd : ContDiff ℝ (r + 2 : ℕ) g) :
    (TauCeti.signedArea (evoluteCurve r (h + g)) 0 (2 * Real.pi) -
        TauCeti.signedArea (evoluteCurve r (h - g)) 0 (2 * Real.pi)) / 4 =
      algMixedAreaCurve (iteratedDeriv r h) (iteratedDeriv r g) := by
  rw [signedArea_evoluteCurve r (hh_per.add hg_per) (hh_cd.add hg_cd),
    signedArea_evoluteCurve r (hh_per.sub hg_per) (hh_cd.sub hg_cd),
    algAreaCurve_def, algAreaCurve_def, algMixedAreaCurve_def]
  have hhr := contDiff_iteratedDeriv_add r 2 hh_cd; have hgr := contDiff_iteratedDeriv_add r 2 hg_cd
  have hadd_r : iteratedDeriv r (h + g) = iteratedDeriv r h + iteratedDeriv r g := funext fun _ ↦
    iteratedDeriv_add (hh_cd.contDiffAt.of_le (by exact_mod_cast (by omega : r ≤ r + 2)))
      (hg_cd.contDiffAt.of_le (by exact_mod_cast (by omega : r ≤ r + 2)))
  have hsub_r : iteratedDeriv r (h - g) = iteratedDeriv r h - iteratedDeriv r g := funext fun _ ↦
    iteratedDeriv_sub (hh_cd.contDiffAt.of_le (by exact_mod_cast (by omega : r ≤ r + 2)))
      (hg_cd.contDiffAt.of_le (by exact_mod_cast (by omega : r ≤ r + 2)))
  have hd_add : deriv (iteratedDeriv r h + iteratedDeriv r g) =
      deriv (iteratedDeriv r h) + deriv (iteratedDeriv r g) := funext fun θ ↦
    ((hhr.differentiable (by norm_num) θ).hasDerivAt.add
      (hgr.differentiable (by norm_num) θ).hasDerivAt).deriv
  have hd_sub : deriv (iteratedDeriv r h - iteratedDeriv r g) =
      deriv (iteratedDeriv r h) - deriv (iteratedDeriv r g) := funext fun θ ↦
    ((hhr.differentiable (by norm_num) θ).hasDerivAt.sub
      (hgr.differentiable (by norm_num) θ).hasDerivAt).deriv
  rw [hadd_r, hsub_r, hd_add, hd_sub]
  have hc0h := hhr.continuous; have hc0g := hgr.continuous
  have hc1h := hhr.continuous_deriv (by norm_num); have hc1g := hgr.continuous_deriv (by norm_num)
  have hdiff : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((iteratedDeriv r h + iteratedDeriv r g) θ ^ 2 -
          (deriv (iteratedDeriv r h) + deriv (iteratedDeriv r g)) θ ^ 2)) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((iteratedDeriv r h - iteratedDeriv r g) θ ^ 2 -
          (deriv (iteratedDeriv r h) - deriv (iteratedDeriv r g)) θ ^ 2)) =
      4 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (iteratedDeriv r h θ * iteratedDeriv r g θ -
          deriv (iteratedDeriv r h) θ * deriv (iteratedDeriv r g) θ) := by
    rw [← intervalIntegral.integral_sub
        (f := fun θ ↦ (iteratedDeriv r h + iteratedDeriv r g) θ ^ 2 -
          (deriv (iteratedDeriv r h) + deriv (iteratedDeriv r g)) θ ^ 2)
        (g := fun θ ↦ (iteratedDeriv r h - iteratedDeriv r g) θ ^ 2 -
          (deriv (iteratedDeriv r h) - deriv (iteratedDeriv r g)) θ ^ 2)
        ((((hc0h.add hc0g).pow 2).sub ((hc1h.add hc1g).pow 2)).intervalIntegrable _ _)
        ((((hc0h.sub hc0g).pow 2).sub ((hc1h.sub hc1g).pow 2)).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring
  linarith

private lemma strict_supporting_halfspace {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ 2 h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) (θ η : ℝ) :
    inner ℝ (planarSupportCurve h θ) (planarUnitVec η) ≤ h η ∧
      (inner ℝ (planarSupportCurve h θ) (planarUnitVec η) = h η →
        ∃ k : ℤ, θ - η = (k : ℝ) * (2 * Real.pi)) := by
  set f : ℝ → ℝ := fun s ↦ inner ℝ (planarSupportCurve h s) (planarUnitVec η)
  have hf_deriv : ∀ s, HasDerivAt f ((deriv (deriv h) s + h s) * Real.sin (η - s)) s := fun s ↦ by
    let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (planarUnitVec η)
    have hL : ∀ v, L v = inner ℝ v (planarUnitVec η) := fun v ↦ by
      simp [L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simpa [f, Function.comp_def, hL, real_inner_smul_left, inner_planarTangentVec_planarUnitVec]
      using L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_planarSupportCurve hcd s)
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun s ↦ (hf_deriv s).continuousAt
  have hf_mono : StrictMonoOn f (Icc (η - Real.pi) η) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hf_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hf_deriv s).deriv]
      exact mul_pos (hconv s)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.2]) (by linarith [hs.1]))
  have hf_anti : StrictAntiOn f (Icc η (η + Real.pi)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hf_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hf_deriv s).deriv]
      have hsin : Real.sin (η - s) < 0 := by
        rw [show η - s = -(s - η) by ring, Real.sin_neg]
        linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < s - η by linarith [hs.1])
          (show s - η < Real.pi by linarith [hs.2])]
      exact mul_neg_of_pos_of_neg (hconv s) hsin
  have hf_per : Function.Periodic f (2 * Real.pi) := fun s ↦ by
    dsimp [f]; rw [planarSupportCurve_def, planarSupportCurve_def, hper s, hper.deriv s,
      planarUnitVec_add_two_pi, planarTangentVec_add_two_pi]
  let k : ℤ := ⌊(θ - (η - Real.pi)) / (2 * Real.pi)⌋; let s : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hs_lo : η - Real.pi ≤ s := by
    have := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ - (η - Real.pi)) / (2 * Real.pi)))
    dsimp [s, k]; linarith
  have hs_hi : s < η + Real.pi := by
    have := (div_lt_iff₀ Real.two_pi_pos).mp
      (Int.lt_floor_add_one ((θ - (η - Real.pi)) / (2 * Real.pi)))
    dsimp [s, k]; linarith
  have hfs : f θ = f s := by
    rw [show θ = s + (k : ℝ) * (2 * Real.pi) by dsimp [s]; ring]
    simpa [mul_comm] using hf_per.int_mul k s
  change f θ ≤ h η ∧ (f θ = h η → ∃ m : ℤ, θ - η = (m : ℝ) * (2 * Real.pi))
  rw [hfs, ← inner_planarSupportCurve_planarUnitVec h η]
  rcases lt_trichotomy s η with hlt | heq_s | hgt
  · have hst := hf_mono ⟨hs_lo, hlt.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt
    exact ⟨hst.le, fun heq ↦ absurd heq hst.ne⟩
  · rw [heq_s]; exact ⟨le_rfl, fun _ ↦ ⟨k, by dsimp [s] at heq_s; linarith⟩⟩
  · have hst := hf_anti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hgt.le, hs_hi.le⟩ hgt
    exact ⟨hst.le, fun heq ↦ absurd heq hst.ne⟩

/-- The $0$-th evolute of a strictly convex $2\pi$-periodic $C^2$ support function is simple. -/
theorem evoluteCurve_zero_injOn {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ 2 h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    Set.InjOn (evoluteCurve 0 h) (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hp : planarSupportCurve h θ₁ = planarSupportCurve h θ₂ := by
    ext i; fin_cases i
    · change planarSupportCurve h θ₁ 0 = planarSupportCurve h θ₂ 0
      simpa only [evoluteCurve_zero_re] using congrArg Complex.re heq
    · change planarSupportCurve h θ₁ 1 = planarSupportCurve h θ₂ 1
      simpa only [evoluteCurve_zero_im] using congrArg Complex.im heq
  obtain ⟨k, hk⟩ := (strict_supporting_halfspace hper hcd hconv θ₁ θ₂).2
    (by rw [hp, inner_planarSupportCurve_planarUnitVec])
  have hk0 : k = 0 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [hθ₁.1, hθ₂.2, Real.pi_pos]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hpos
      nlinarith [hθ₁.2, hθ₂.1, Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul] at hk; linarith

/-- For a strictly convex $2\pi$-periodic $C^2$ support function, `algAreaCurve h` is strictly
positive and equals the enclosed Lebesgue area of `evoluteCurve 0 h`. -/
theorem algAreaCurve_eq_enclosedArea {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcd : ContDiff ℝ 2 h)
    (hconv : ∀ θ, 0 < deriv (deriv h) θ + h θ) :
    0 < algAreaCurve h ∧
      algAreaCurve h =
        MeasureTheory.volume.real
          (TauCeti.filledHull (evoluteCurve 0 h '' Set.Icc 0 (2 * Real.pi)) \
            (evoluteCurve 0 h '' Set.Icc 0 (2 * Real.pi))) := by
  set p := (1 / 2 : ℝ) • (planarSupportCurve h 0 + planarSupportCurve h Real.pi)
  let q : ℝ → ℝ := fun θ ↦ inner ℝ p (planarUnitVec θ)
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) p
  have hL : ∀ v, L v = inner ℝ p v := fun v ↦ by simp [L, InnerProductSpace.toDual_apply_apply]
  have hq_d1 : ∀ θ, HasDerivAt q (inner ℝ p (planarTangentVec θ)) θ := fun θ ↦ by
    simpa [q, Function.comp_def, hL] using
      L.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_planarUnitVec θ)
  have hq_d2 : ∀ θ, HasDerivAt (deriv q) (-q θ) θ := fun θ ↦ by
    rw [show deriv q = fun t ↦ inner ℝ p (planarTangentVec t) from funext fun t ↦ (hq_d1 t).deriv]
    simpa [q, Function.comp_def, hL, inner_neg_right] using
      L.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_planarTangentVec θ)
  have hq_per : Function.Periodic q (2 * Real.pi) := fun θ ↦ by
    dsimp [q]; rw [planarUnitVec_add_two_pi]
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun θ ↦ (hq_d1 θ).continuousAt
  have hh0_pos : ∀ θ, 0 < h θ - q θ := fun θ ↦ by
    have hs0 := strict_supporting_halfspace hper hcd hconv 0 θ
    have hsπ := strict_supporting_halfspace hper hcd hconv Real.pi θ
    have hnotboth : ¬ (inner ℝ (planarSupportCurve h 0) (planarUnitVec θ) = h θ ∧
        inner ℝ (planarSupportCurve h Real.pi) (planarUnitVec θ) = h θ) := by
      rintro ⟨e0, eπ⟩; obtain ⟨k₁, hk₁⟩ := hs0.2 e0; obtain ⟨k₂, hk₂⟩ := hsπ.2 eπ
      have h1 : (1 : ℤ) = 2 * (k₂ - k₁) := by
        exact_mod_cast (by push_cast; nlinarith [Real.pi_pos] :
          (1 : ℝ) = ((2 * (k₂ - k₁) : ℤ) : ℝ))
      omega
    have hpin : q θ = (1 / 2 : ℝ) * (inner ℝ (planarSupportCurve h 0) (planarUnitVec θ) +
        inner ℝ (planarSupportCurve h Real.pi) (planarUnitVec θ)) := by
      dsimp [q, p]; rw [real_inner_smul_left, inner_add_left]
    rw [hpin]
    rcases lt_or_eq_of_le hs0.1 with _ | h0eq
    · linarith [hsπ.1]
    · rcases lt_or_eq_of_le hsπ.1 with _ | hπeq
      · linarith
      · exact absurd ⟨h0eq, hπeq⟩ hnotboth
  have hc2 : Continuous (deriv (deriv h)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
      hcd.continuous_iteratedDeriv 2 le_rfl
  have hdiff_q : ∫ θ in (0 : ℝ)..(2 * Real.pi), q θ * (h θ + deriv (deriv h) θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ q t * deriv h t - deriv q t * h t)
      (f' := fun θ ↦ q θ * (h θ + deriv (deriv h) θ))
      (fun θ _ ↦ (((hq_d1 θ).mul (hcd.differentiable_deriv_two θ).hasDerivAt).sub
        ((hq_d2 θ).mul (hcd.differentiable (by norm_num) θ).hasDerivAt)).congr_deriv
          (by rw [(hq_d1 θ).deriv]; ring))
      ((hq_cont.mul (hcd.continuous.add hc2)).intervalIntegrable _ _)]
    have hp1 := hq_per 0; have hp2 := hper.deriv 0; have hp3 := hq_per.deriv 0; have hp4 := hper 0
    simp only [zero_add] at hp1 hp2 hp3 hp4; rw [hp1, hp2, hp3, hp4, sub_self]
  have hpos : 0 < algAreaCurve h := by
    rw [algAreaCurve_def, integral_sq_sub_deriv_sq_eq hper hcd]
    have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), (h θ - q θ) * (h θ + deriv (deriv h) θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * (h θ + deriv (deriv h) θ) := by
      have h1 : ∀ θ, (h θ - q θ) * (h θ + deriv (deriv h) θ) =
          h θ * (h θ + deriv (deriv h) θ) - q θ * (h θ + deriv (deriv h) θ) := fun _ ↦ by ring
      simp_rw [h1]
      rw [intervalIntegral.integral_sub
        (f := fun θ ↦ h θ * (h θ + deriv (deriv h) θ))
        (g := fun θ ↦ q θ * (h θ + deriv (deriv h) θ))
        ((hcd.continuous.mul (hcd.continuous.add hc2)).intervalIntegrable _ _)
        ((hq_cont.mul (hcd.continuous.add hc2)).intervalIntegrable _ _), hdiff_q, sub_zero]
    rw [← hsub]
    exact mul_pos (by norm_num) (intervalIntegral.integral_pos Real.two_pi_pos
      ((hcd.continuous.sub hq_cont).mul (hcd.continuous.add hc2)).continuousOn
      (fun θ _ ↦ (mul_pos (hh0_pos θ) (by linarith [hconv θ])).le)
      ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, mul_pos (hh0_pos 0) (by linarith [hconv 0])⟩)
  refine ⟨hpos, ?_⟩
  have hc1 : ContDiff ℝ 1 (evoluteCurve 0 h) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun θ ↦ (hasDerivAt_evoluteCurve 0 hcd θ).differentiableAt, ?_⟩
    rw [show deriv (evoluteCurve 0 h) = fun θ : ℝ ↦
        Complex.I * ((iteratedDeriv 0 h θ + iteratedDeriv 2 h θ : ℝ) : ℂ) *
          Complex.I ^ 0 * Complex.exp (Complex.I * θ) from
      funext fun θ ↦ (hasDerivAt_evoluteCurve 0 hcd θ).deriv]
    have hc0 := hcd.continuous_iteratedDeriv 0 (by norm_num)
    have hc2' := hcd.continuous_iteratedDeriv 2 le_rfl; fun_prop
  have hper0 : Function.Periodic (evoluteCurve 0 h) (2 * Real.pi) := fun θ ↦ by
    rw [evoluteCurve_def, evoluteCurve_def, hper.iteratedDeriv 0 θ, hper.iteratedDeriv 1 θ,
      Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
  have hAC := hc1.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := 2 * Real.pi)
  have habs := hAC.abs_signedArea_eq_volume_real Real.two_pi_pos
    (by simpa using (hper0 0).symm) (evoluteCurve_zero_injOn hper hcd hconv)
  have hsa : TauCeti.signedArea (evoluteCurve 0 h) 0 (2 * Real.pi) = algAreaCurve h := by
    simpa only [iteratedDeriv_zero] using signedArea_evoluteCurve 0 hper hcd
  rw [hsa, abs_of_pos hpos, Set.uIcc_of_le Real.two_pi_pos.le] at habs; exact habs

/-! ### Section 3: Spectral Analysis, Shift Algebra, and Integral Identities -/

/-- The $0$-th eigenvalue of `chernoffShiftOp k` is `1` for `1 ≤ k`. -/
@[simp, grind =]
theorem chernoffEig_zero {k : ℕ} (hk : 1 ≤ k) : chernoffEig k 0 = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chernoffEig_def]
  simp only [Int.cast_zero, zero_mul, zero_div, Real.cos_zero, Finset.sum_const, Nat.card_Icc,
    show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hk_ne]

private lemma sum_exp_chernoffShift (k : ℕ) (n : ℤ) :
    (∑ j ∈ Finset.Icc 1 k,
        Complex.exp (Complex.I * ((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k : ℝ))) =
      ((k : ℝ) * chernoffEig k n : ℝ) := by
  have hsin_zero : ∑ j ∈ Finset.Icc 1 k,
      Real.sin ((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k) = 0 := by
    have hinv : ∑ j ∈ Finset.Icc 1 k,
          Real.sin ((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k) =
        -(∑ j ∈ Finset.Icc 1 k, Real.sin ((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ ↦ k + 1 - j)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
        (fun a ha b hb hab ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
        (fun r hr ↦ ⟨k + 1 - r, by simp only [Finset.mem_Icc] at hr ⊢; omega, by
          simp only [Finset.mem_Icc] at hr; omega⟩)
        (fun j hj ↦ ?_)
      simp only [Finset.mem_Icc] at hj; rcases eq_or_ne k 0 with rfl | hk0
      · omega
      · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        have hcast : ((k + 1 - j : ℕ) : ℝ) = (k : ℝ) + 1 - (j : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        rw [show (n : ℝ) * (2 * ((k + 1 - j : ℕ) : ℝ) - 1) * Real.pi / k =
          -((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k) + (n : ℤ) * (2 * Real.pi) by
            rw [hcast]; field_simp [hk_ne]; ring,
          Real.sin_add_int_mul_two_pi, Real.sin_neg, neg_neg]
    linarith
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re, chernoffEig_def]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk0), one_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show Complex.I * (((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k : ℝ) : ℂ) =
          (((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k : ℝ) : ℂ) * Complex.I by ring,
          Complex.exp_ofReal_mul_I_re]
  · rw [Complex.im_sum, Complex.ofReal_im, ← hsin_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show Complex.I * (((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k : ℝ) : ℂ) =
        (((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I_im]

/-- If `k ∤ n` (with `1 ≤ k`), then `chernoffEig k n = 0`. -/
theorem chernoffEig_eq_zero_of_not_dvd {k : ℕ} (hk : 1 ≤ k) {n : ℤ}
    (hndvd : ¬ ((k : ℤ) ∣ n)) : chernoffEig k n = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ζ : ℂ := Complex.exp (Complex.I * (2 * (n : ℝ) * Real.pi / k : ℝ))
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
    have him := congrArg (fun z : ℂ ↦ (-Complex.I * z).re) hq
    have hL : (-Complex.I * (Complex.I * ((2 * (n : ℝ) * Real.pi / k : ℝ) : ℂ))).re =
        2 * (n : ℝ) * Real.pi / k := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_re]
    have hR : (-Complex.I * ((q : ℂ) * (2 * Real.pi * Complex.I))).re =
        (q : ℝ) * (2 * Real.pi) := by
      have : -Complex.I * ((q : ℂ) * (2 * Real.pi * Complex.I)) =
          (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast; linear_combination -2 * (Real.pi : ℂ) * (q : ℂ) * Complex.I_sq
      rw [this, Complex.ofReal_re]
    rw [hL, hR] at him
    have hnz : (n : ℝ) = ((k : ℤ) * q : ℤ) := by
      have h2pi := Real.two_pi_pos.ne'; push_cast; field_simp [hk_ne, h2pi] at him ⊢; linarith
    exact hndvd ⟨q, by exact_mod_cast hnz⟩
  have hζ_pow : ζ ^ k = 1 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    rw [show (k : ℂ) * (Complex.I * ((2 * (n : ℝ) * Real.pi / k : ℝ) : ℂ)) =
        (n : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hk_ne],
      Complex.exp_int_mul_two_pi_mul_I]
  have hgeom : ∑ j ∈ Finset.range k, ζ ^ j = 0 := by
    have h := geom_sum_mul ζ k; rw [hζ_pow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hfac : (∑ j ∈ Finset.Icc 1 k,
        Complex.exp (Complex.I * ((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k : ℝ))) =
      Complex.exp (Complex.I * ((n : ℝ) * Real.pi / k : ℝ)) * ∑ j ∈ Finset.range k, ζ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
      (fun a ha b hb hab ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
      (fun r hr ↦ ⟨r + 1, by simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega, by omega⟩)
      (fun j hj ↦ ?_)
    simp only [Finset.mem_Icc] at hj
    dsimp [ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
    have hcast : ((j - 1 : ℕ) : ℂ) = (j : ℂ) - 1 := by rw [Nat.cast_sub hj.1, Nat.cast_one]
    push_cast; rw [hcast]; field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hk_ne]; ring
  have hsum := sum_exp_chernoffShift k n; rw [hfac, hgeom, mul_zero] at hsum
  exact (mul_eq_zero.mp (by exact_mod_cast hsum.symm : (k : ℝ) * chernoffEig k n = 0)).resolve_left
    hk_ne

/-- If `n = k * q` (with `1 ≤ k`), then `chernoffEig k (k * q) = (-1)^q`. -/
theorem chernoffEig_mul_dvd {k : ℕ} (hk : 1 ≤ k) (q : ℤ) :
    chernoffEig k ((k : ℤ) * q) = (-1 : ℝ) ^ q := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chernoffEig_def]
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      Real.cos ((((k : ℤ) * q : ℤ) : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k) = (-1 : ℝ) ^ q := by
    intro j _
    rw [show ((((k : ℤ) * q : ℤ) : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k) =
      ((q * (2 * (j : ℤ) - 1) : ℤ) : ℝ) * Real.pi by push_cast; field_simp [hk_ne],
      Real.cos_int_mul_pi]
    have hpar : Even (q * (2 * (j : ℤ) - 1)) ↔ Even q := by
      have hodd : Odd (2 * (j : ℤ) - 1) := ⟨(j : ℤ) - 1, by ring⟩
      rw [Int.even_mul]; simp [Int.not_even_iff_odd.mpr hodd]
    rcases Int.even_or_odd q with hq | hq
    · rw [hq.neg_one_zpow, (hpar.mpr hq).neg_one_zpow]
    · rw [hq.neg_one_zpow,
        (Int.not_even_iff_odd.mp (fun h ↦ Int.not_even_iff_odd.mpr hq (hpar.mp h))).neg_one_zpow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]

/-- For `2 ≤ k`, `chernoffEig k 1 = 0`. -/
@[simp, grind =]
theorem chernoffEig_one {k : ℕ} (hk : 2 ≤ k) : chernoffEig k 1 = 0 :=
  chernoffEig_eq_zero_of_not_dvd (by omega) fun ⟨q, hq⟩ ↦ by
    have h1 : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hle := Int.le_of_dvd zero_lt_one ⟨q, hq⟩; omega

/-- For `1 ≤ k`, every eigenvalue `chernoffEig k n` lies in `{-1, 0, 1}`. -/
theorem chernoffEig_mem {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    chernoffEig k n ∈ ({-1, 0, 1} : Set ℝ) := by
  by_cases hdvd : (k : ℤ) ∣ n
  · obtain ⟨q, rfl⟩ := hdvd; rw [chernoffEig_mul_dvd hk q]
    rcases Int.even_or_odd q with hq | hq
    · rw [hq.neg_one_zpow]; simp
    · rw [hq.neg_one_zpow]; simp
  · rw [chernoffEig_eq_zero_of_not_dvd hk hdvd]; simp

/-- Symmetry of the Chernoff shift eigenvalues: `chernoffEig k (-n) = chernoffEig k n`. -/
theorem chernoffEig_neg (k : ℕ) (n : ℤ) : chernoffEig k (-n) = chernoffEig k n := by
  rw [chernoffEig_def, chernoffEig_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show ((-n : ℤ) : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k =
      -(((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k)) by push_cast; ring, Real.cos_neg]

/-- Eigenvalue comparison: `1 - n^2 ≤ chernoffEig k n`, strict for `2 ≤ |n|` (`2 ≤ k`). -/
theorem chernoffEig_ge_one_sub_sq {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    1 - (n : ℝ) ^ 2 ≤ chernoffEig k n ∧ (2 ≤ |n| → 1 - (n : ℝ) ^ 2 < chernoffEig k n) := by
  have hge : (-1 : ℝ) ≤ chernoffEig k n := by
    rcases chernoffEig_mem (by omega : 1 ≤ k) n with h | h | h <;> rw [h] <;> norm_num
  have hsq : 2 ≤ |n| → (4 : ℝ) ≤ (n : ℝ) ^ 2 := fun hn ↦ by
    exact_mod_cast (by nlinarith [sq_abs n] : (4 : ℤ) ≤ n ^ 2)
  refine ⟨?_, fun hn ↦ by linarith [hsq hn]⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [chernoffEig_zero (by omega)]; norm_num
  · rcases eq_or_ne n 1 with rfl | hn1
    · rw [chernoffEig_one hk]; norm_num
    · rcases eq_or_ne n (-1) with rfl | hnm1
      · rw [chernoffEig_neg, chernoffEig_one hk]; norm_num
      · have habs : (2 : ℤ) ≤ |n| := by
          rcases lt_or_ge n 0 with hneg | hpos
          · rw [abs_of_neg hneg]; omega
          · rw [abs_of_nonneg hpos]; omega
        linarith [hsq habs]

/-- For `1 ≤ k` and `2π`-periodic `h`, `T_k(T_k h)(θ) = (1 / k) w_k(θ)`. -/
theorem chernoffShiftOp_sq_eq_generalizedWidth {k : ℕ} (hk : 1 ≤ k) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (θ : ℝ) :
    chernoffShiftOp k (chernoffShiftOp k h) θ = (k : ℝ)⁻¹ * generalizedWidth k h θ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chernoffShiftOp_def]; simp_rw [chernoffShiftOp_def, ← Finset.mul_sum]; rw [← mul_assoc]
  have hinner : ∀ j₁ ∈ Finset.Icc 1 k,
      ∑ j₂ ∈ Finset.Icc 1 k,
          h (θ + (2 * (j₁ : ℝ) - 1) * Real.pi / k + (2 * (j₂ : ℝ) - 1) * Real.pi / k) =
        generalizedWidth k h θ := fun j₁ _ ↦ by
    rw [generalizedWidth_def, ← sum_Icc_shift_eq_range hk hper j₁ θ]
    exact Finset.sum_congr rfl fun j₂ _ ↦ by congr 1; field_simp [hk_ne]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega,
    nsmul_eq_mul, ← mul_assoc, mul_assoc (k : ℝ)⁻¹, inv_mul_cancel₀ hk_ne, mul_one]

/-- Period-2 stabilization: `T_k^[l + 2] h = T_k^[l] h` for `1 ≤ l`, `1 ≤ k`, `2π`-periodic `h`. -/
theorem chernoffShiftOp_iterate_add_two {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) :
    (chernoffShiftOp k)^[l + 2] h = (chernoffShiftOp k)^[l] h := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcube : chernoffShiftOp k (chernoffShiftOp k (chernoffShiftOp k h)) =
      chernoffShiftOp k h := by
    ext θ
    rw [chernoffShiftOp_sq_eq_generalizedWidth hk (chernoffShiftOp_periodic k hper) θ,
      generalizedWidth_def]
    have hshift : ∀ j ∈ Finset.range k,
        chernoffShiftOp k h (θ + 2 * (j : ℝ) * Real.pi / k) = chernoffShiftOp k h θ := fun j _ ↦ by
      rw [chernoffShiftOp_def, chernoffShiftOp_def]; congr 1
      have h1 := sum_Icc_shift_eq_range hk hper j (θ + Real.pi / k)
      have h2 := sum_Icc_shift_eq_range hk hper 0 (θ + Real.pi / k)
      calc ∑ m ∈ Finset.Icc 1 k,
            h (θ + 2 * (j : ℝ) * Real.pi / k + (2 * (m : ℝ) - 1) * Real.pi / k)
          = ∑ m ∈ Finset.Icc 1 k,
              h ((θ + Real.pi / k) + (2 * (j : ℝ) + 2 * (m : ℝ) - 2) * Real.pi / k) :=
            Finset.sum_congr rfl fun m _ ↦ congrArg h (by field_simp [hk_ne]; ring)
        _ = ∑ r ∈ Finset.range k, h ((θ + Real.pi / k) + 2 * (r : ℝ) * Real.pi / k) := h1
        _ = ∑ m ∈ Finset.Icc 1 k,
              h ((θ + Real.pi / k) + (2 * ((0 : ℕ) : ℝ) + 2 * (m : ℝ) - 2) * Real.pi / k) :=
            h2.symm
        _ = ∑ m ∈ Finset.Icc 1 k, h (θ + (2 * (m : ℝ) - 1) * Real.pi / k) :=
            Finset.sum_congr rfl fun m _ ↦
              congrArg h (by rw [Nat.cast_zero]; field_simp [hk_ne]; ring)
    rw [Finset.sum_congr rfl hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hl; clear hl
  induction r with
  | zero => exact hcube
  | succ r ih =>
    have h1 : (chernoffShiftOp k)^[r + 1 + 1 + 2] h =
        chernoffShiftOp k ((chernoffShiftOp k)^[r + 1 + 2] h) := by
      rw [show r + 1 + 1 + 2 = (r + 1 + 2) + 1 by omega, Function.iterate_succ_apply']
    have h2 : (chernoffShiftOp k)^[r + 1 + 1] h =
        chernoffShiftOp k ((chernoffShiftOp k)^[r + 1] h) := Function.iterate_succ_apply' _ _ _
    rw [h1, h2, ih]

/-- Fourier multiplier law for `chernoffShiftOp k`: the $n$-th Fourier coefficient of $T_k[h]$
equals `chernoffEig k n` times the $n$-th Fourier coefficient of $h$. -/
theorem fourierCoeffOn_chernoffShiftOp {k : ℕ} (hk : 1 ≤ k) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcont : Continuous h) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (chernoffShiftOp k h θ : ℂ)) n =
      (chernoffEig k n : ℂ) * fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [show (fun θ : ℝ ↦ (chernoffShiftOp k h θ : ℂ)) = fun θ : ℝ ↦ ((k : ℝ)⁻¹ : ℂ) *
      ∑ j ∈ Finset.Icc 1 k, (h (θ + (2 * (j : ℝ) - 1) * Real.pi / k) : ℂ) from
    funext fun θ ↦ by rw [chernoffShiftOp_def]; push_cast; rfl, fourierCoeffOn.const_mul]
  have hsum_fc : ∀ s : Finset ℕ,
      fourierCoeffOn Real.two_pi_pos
          (fun θ : ℝ ↦ ∑ j ∈ s, (h (θ + (2 * (j : ℝ) - 1) * Real.pi / k) : ℂ)) n =
        ∑ j ∈ s, fourierCoeffOn Real.two_pi_pos
          (fun θ : ℝ ↦ (h (θ + (2 * (j : ℝ) - 1) * Real.pi / k) : ℂ)) n := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rw [fourierCoeffOn_eq_integral]; simp
    | @insert a s ha ih =>
      have hc1 : Continuous (fun θ : ℝ ↦ (h (θ + (2 * (a : ℝ) - 1) * Real.pi / k) : ℂ)) :=
        by fun_prop
      have hc2 : Continuous
          (fun θ : ℝ ↦ ∑ j ∈ s, (h (θ + (2 * (j : ℝ) - 1) * Real.pi / k) : ℂ)) := by fun_prop
      rw [show (fun θ : ℝ ↦ ∑ j ∈ insert a s, (h (θ + (2 * (j : ℝ) - 1) * Real.pi / k) : ℂ)) =
          fun θ : ℝ ↦ (h (θ + (2 * (a : ℝ) - 1) * Real.pi / k) : ℂ) +
            ∑ j ∈ s, (h (θ + (2 * (j : ℝ) - 1) * Real.pi / k) : ℂ) from
          funext fun _ ↦ Finset.sum_insert ha,
        TauCeti.fourierCoeffOn_add Real.two_pi_pos (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _), ih, Finset.sum_insert ha]
  have hshift : ∀ c : ℝ, fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h (θ + c) : ℂ)) n =
      Complex.exp (Complex.I * (n : ℂ) * (c : ℂ)) *
        fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n := fun c ↦ by
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, real_smul, real_smul,
      ← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc]; congr 1
    rw [← intervalIntegral.integral_const_mul]
    have hcomp : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) • (h (θ + c) : ℂ) =
        ∫ u in (0 + c)..(2 * Real.pi + c),
          fourier (-n) ((u - c : ℝ) : AddCircle (2 * Real.pi - 0)) • (h u : ℂ) := by
      simpa only [add_sub_cancel_right] using intervalIntegral.integral_comp_add_right
        (f := fun u ↦ fourier (-n) ((u - c : ℝ) : AddCircle (2 * Real.pi - 0)) • (h u : ℂ)) c
        (a := 0) (b := 2 * Real.pi)
    have hper_int : Function.Periodic
        (fun u ↦ fourier (-n) ((u - c : ℝ) : AddCircle (2 * Real.pi - 0)) • (h u : ℂ))
        (2 * Real.pi) := fun u ↦ by
      have : ((u + 2 * Real.pi - c : ℝ) : AddCircle (2 * Real.pi - 0)) =
          ((u - c : ℝ) : AddCircle (2 * Real.pi - 0)) := by
        rw [show u + 2 * Real.pi - c = (u - c) + (2 * Real.pi - 0) by ring,
          QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
      dsimp only; rw [this, hper u]
    rw [hcomp, show 2 * Real.pi + c = c + 2 * Real.pi by ring, zero_add,
      hper_int.intervalIntegral_add_eq c 0, zero_add]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [smul_eq_mul, fourier_coe_apply, sub_zero]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; field_simp [h2pi_ne]; ring
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h (θ + (2 * (j : ℝ) - 1) * Real.pi / k) : ℂ)) n =
        Complex.exp (Complex.I * ((n : ℝ) * (2 * (j : ℝ) - 1) * Real.pi / k : ℝ)) *
          fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ (h θ : ℂ)) n := fun j _ ↦ by
    rw [hshift ((2 * (j : ℝ) - 1) * Real.pi / k)]; congr 2; push_cast; ring
  rw [hsum_fc, Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_exp_chernoffShift k n, ← mul_assoc]
  congr 1; push_cast; field_simp [hk_ne]

private lemma integral_periodic_mul_nat {T : ℝ} {f : ℝ → ℝ} (hper : Function.Periodic f T)
    (hcont : Continuous f) (m : ℕ) :
    ∫ θ in (0 : ℝ)..((m : ℝ) * T), f θ = (m : ℝ) * ∫ θ in (0 : ℝ)..T, f θ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      ih, hper.intervalIntegral_add_eq ((m : ℝ) * T) 0, zero_add]; ring

private lemma integral_generalizedWidth_mul {k : ℕ} (hk : 1 ≤ k) {h g : ℝ → ℝ}
    (hh_per : Function.Periodic h (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi / k))
    (hh_cont : Continuous h) (hg_cont : Continuous g) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), generalizedWidth k h θ * g θ =
      (k : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * g θ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg_2pi : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    have : u + 2 * Real.pi = u + (k : ℕ) * (2 * Real.pi / k) := by field_simp [hk_ne]
    rw [this, hg_per.nat_mul k]
  have hsum_int : ∀ s : Finset ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j ∈ s, h (θ + 2 * (j : ℝ) * Real.pi / k) * g θ =
        ∑ j ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi), h (θ + 2 * (j : ℝ) * Real.pi / k) * g θ := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hc1 : Continuous (fun θ ↦ h (θ + 2 * (a : ℝ) * Real.pi / k) * g θ) := by fun_prop
      have hc2 : Continuous (fun θ ↦ ∑ j ∈ s, h (θ + 2 * (j : ℝ) * Real.pi / k) * g θ) :=
        by fun_prop
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _), ih]
  simp_rw [generalizedWidth_def, Finset.sum_mul]; rw [hsum_int]
  have hterm : ∀ j ∈ Finset.range k,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h (θ + 2 * (j : ℝ) * Real.pi / k) * g θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * g θ := fun j _ ↦ by
    set c : ℝ := 2 * (j : ℝ) * Real.pi / k
    have hcongr : ∀ θ, h (θ + c) * g θ = h (θ + c) * g (θ + c) := fun θ ↦ by
      have : θ + c = θ + (j : ℕ) * (2 * Real.pi / k) := by dsimp [c]; field_simp [hk_ne]
      rw [this, hg_per.nat_mul j]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_comp_add_right (f := fun u ↦ h u * g u) c]
    have hper_f : Function.Periodic (fun u ↦ h u * g u) (2 * Real.pi) := fun u ↦ by
      dsimp only; rw [hh_per u, hg_2pi u]
    rw [zero_add, show 2 * Real.pi + c = c + 2 * Real.pi by ring,
      hper_f.intervalIntegral_add_eq c 0, zero_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma generalizedWidth_periodic_cont {k : ℕ} (hk : 1 ≤ k) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcont : Continuous h) :
    Function.Periodic (generalizedWidth k h) (2 * Real.pi / k) ∧
      Continuous (generalizedWidth k h) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun θ ↦ ?_, by
    rw [show generalizedWidth k h =
      fun θ ↦ ∑ j ∈ Finset.range k, h (θ + 2 * (j : ℝ) * Real.pi / k) from
        funext (generalizedWidth_def k h)]; fun_prop⟩
  rw [generalizedWidth_def, generalizedWidth_def, ← sum_Icc_shift_eq_range hk hper 1 θ]
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
    (fun _ _ _ _ hab ↦ by omega)
    (fun r hr ↦ ⟨r - 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega, by
      simp only [Finset.mem_Icc] at hr; omega⟩)
    (fun j _ ↦ by congr 1; push_cast; field_simp [hk_ne]; ring)

/-- Integral identity expressing the `k`-fold generalized width product as the inner product with
`chernoffShiftOp k h`. -/
theorem integral_generalizedWidth_mul_shift {k : ℕ} (hk : 1 ≤ k) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcont : Continuous h) :
    (k : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / k),
        generalizedWidth k h θ * generalizedWidth k h (θ + Real.pi / k) =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * chernoffShiftOp k h θ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hper_w, hcont_w⟩ := generalizedWidth_periodic_cont hk hper hcont
  have h2k : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        generalizedWidth k h θ * generalizedWidth k h (θ + Real.pi / k) =
      (2 * (k : ℝ)) * ∫ θ in (0 : ℝ)..(Real.pi / k),
        generalizedWidth k h θ * generalizedWidth k h (θ + Real.pi / k) := by
    have hper_prod : Function.Periodic
        (fun θ ↦ generalizedWidth k h θ * generalizedWidth k h (θ + Real.pi / k)) (Real.pi / k) :=
      fun θ ↦ by
        dsimp only
        rw [show θ + Real.pi / k + Real.pi / k = θ + 2 * Real.pi / k by ring, hper_w θ, mul_comm]
    rw [show (2 * Real.pi : ℝ) = ((2 * k : ℕ) : ℝ) * (Real.pi / k) by push_cast; field_simp [hk_ne],
      integral_periodic_mul_nat hper_prod
        (hcont_w.mul (hcont_w.comp (continuous_id.add continuous_const))) (2 * k)]
    push_cast; ring
  have hexpand := integral_generalizedWidth_mul hk hper
    (g := fun θ ↦ generalizedWidth k h (θ + Real.pi / k))
    (fun θ ↦ by
      dsimp only
      rw [show θ + 2 * Real.pi / k + Real.pi / k = (θ + Real.pi / k) + 2 * Real.pi / k by ring,
        hper_w])
    hcont (hcont_w.comp (continuous_id.add continuous_const))
  have hw_eq : ∀ θ, generalizedWidth k h (θ + Real.pi / k) = (k : ℝ) * chernoffShiftOp k h θ :=
    fun θ ↦ by
      rw [generalizedWidth_def, chernoffShiftOp_def, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ _ hab ↦ by omega)
        (fun r hr ↦ ⟨r - 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega, by
          simp only [Finset.mem_Icc] at hr; omega⟩)
        (fun j _ ↦ by congr 1; push_cast; field_simp [hk_ne]; ring)
  have hfinal : ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * generalizedWidth k h (θ + Real.pi / k) =
      (k : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * chernoffShiftOp k h θ := by
    simp_rw [hw_eq, ← mul_assoc, mul_comm (h _) (k : ℝ), mul_assoc,
      intervalIntegral.integral_const_mul]
  rw [hfinal] at hexpand; have heq := h2k.symm.trans hexpand; field_simp [hk_ne] at heq ⊢; nlinarith

/-- Integral identity expressing the squared `k`-fold generalized width over `[0, 2π / k]` via
the iterated shift operator `chernoffShiftOp k (chernoffShiftOp k h)`. -/
theorem integral_generalizedWidth_sq {k : ℕ} (hk : 1 ≤ k) {h : ℝ → ℝ}
    (hper : Function.Periodic h (2 * Real.pi)) (hcont : Continuous h) :
    (2 * (k : ℝ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi / k), generalizedWidth k h θ ^ 2 =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h θ * chernoffShiftOp k (chernoffShiftOp k h) θ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hper_w, hcont_w⟩ := generalizedWidth_periodic_cont hk hper hcont
  have hk_fold : ∫ θ in (0 : ℝ)..(2 * Real.pi), generalizedWidth k h θ ^ 2 =
      (k : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi / k), generalizedWidth k h θ ^ 2 := by
    have h1 := integral_periodic_mul_nat (f := fun θ ↦ generalizedWidth k h θ ^ 2)
      (fun θ ↦ by dsimp only; rw [hper_w θ]) (hcont_w.pow 2) k
    have h2 : (k : ℝ) * (2 * Real.pi / k) = 2 * Real.pi := by field_simp [hk_ne]
    rwa [h2] at h1
  have hexpand : ∫ θ in (0 : ℝ)..(2 * Real.pi), generalizedWidth k h θ ^ 2 =
      (k : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * generalizedWidth k h θ := by
    simpa only [sq] using integral_generalizedWidth_mul hk hper hper_w hcont hcont_w
  simp_rw [show ∀ θ, h θ * chernoffShiftOp k (chernoffShiftOp k h) θ =
    (k : ℝ)⁻¹ * (h θ * generalizedWidth k h θ) from fun θ ↦ by
      rw [chernoffShiftOp_sq_eq_generalizedWidth hk hper θ]; ring]
  rw [intervalIntegral.integral_const_mul, ← mul_left_cancel₀ hk_ne (hk_fold.symm.trans hexpand)]
  ring

end Papers.arxiv_2111_13352.ConvexBody

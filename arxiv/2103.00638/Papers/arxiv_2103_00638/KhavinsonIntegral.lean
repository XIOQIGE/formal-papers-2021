module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adel Khalfallah, Fathi Haggui, Miodrag Mateljević, "Khavinson conjecture for hyperbolic harmonic
functions on the unit ball", arXiv:2103.00638 (v1), https://arxiv.org/abs/2103.00638. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2103_00638.PeriodicKernel
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.MeasureTheory.Integral.CodimSphereSlice
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Khavinson Integral, Slice Reduction, and Angular Extrema

This module formalizes the real conjugate exponent API for $p \in (1, \infty]$, the Khavinson
directional integral
$$\mathcal{K}_p(x; \ell) =
  \int_{\mathbb{S}^{n-1}} |\eta - x|^{2(n-1)(q-1)} |\langle \eta, \ell \rangle|^q
    \, d\sigma(\eta)$$
with $q$ the Hölder conjugate of $p$, its orthogonal invariance, its codimension-$2$ polar slice
reduction (Lemma 3), and the angular monotonicity and extremal characterizations of
$\ell \mapsto \mathcal{K}_p(x; \ell)$ (Corollary 2.2) from Adel Khalfallah, Fathi Haggui, and
Miodrag Mateljević, *Khavinson conjecture for hyperbolic harmonic functions on the unit ball*,
`arXiv:2103.00638v1`.

## Main declarations

- Conjugate exponent API (`p ∈ (1, ∞]`):
  `conjugateExpReal`, `conjugateExpReal_def`, `conjugateExpReal_top`,
  `conjugateExpReal_of_ne_top`, `one_le_conjugateExpReal`, `one_lt_conjugateExpReal`,
  `conjugateExpReal_pos`, `holderConjugate_conjugateExpReal`,
  `real_holderConjugate_conjugateExpReal`, `conjugateExpReal_eq_div_pred_iff`,
  `div_pred_lt_conjugateExpReal_iff`, `conjugateExpReal_lt_div_pred_iff`,
  `one_lt_conjugateExpReal_and_lt_div_pred_iff`.
- Khavinson integral, unit directions, and orthogonal alignment:
  `khavinsonIntegral`, `khavinsonIntegral_def`, `khavinsonIntegral_nonneg`,
  `khavinsonIntegral_top`, `khavinsonIntegral_neg_right`, `khavinsonIntegral_pos`,
  `khavinsonIntegral_linearIsometryEquiv`, `radialUnitVec`, `radialUnitVec_def`,
  `radialUnitVec_mem_sphere`, `norm_radialUnitVec`, `inner_self_radialUnitVec`,
  `planarAngleDir`, `planarAngleDir_def`, `planarAngleDir_mem_sphere`, `planarAngleDir_zero`,
  `planarAngleDir_pi_div_two`, `inner_planarAngleDir`, `exists_linearIsometryEquiv_align_pair`,
  `exists_tangential_unitVec`, `exists_mem_Icc_zero_pi_inner_eq`, `khavinsonIntegral_eq_axis`,
  `khavinsonIntegral_radial_eq_axis_zero`, `khavinsonIntegral_tangential_eq_axis_pi_div_two`.
- Slice representation (Lemma 3):
  `khavinsonIntegral_axis_eq_slice_integral`, `khavinsonIntegral_eq_slice_integral`.
- Angular monotonicity and extrema (Corollary 2.2):
  `khavinsonIntegral_axis_const_of_eq_or_top`, `khavinsonIntegral_const_of_eq_or_top`,
  `strictAntiOn_khavinsonIntegral_axis`, `strictMonoOn_khavinsonIntegral_axis`,
  `khavinsonIntegral_le_radial_of_lt`, `khavinsonIntegral_tangential_le_of_lt`,
  `isGreatest_khavinsonIntegral_of_lt`, `isLeast_khavinsonIntegral_of_lt`,
  `khavinsonIntegral_le_tangential_of_gt`, `khavinsonIntegral_radial_le_of_gt`,
  `isGreatest_khavinsonIntegral_of_gt`, `isLeast_khavinsonIntegral_of_gt`.

## Source correspondence

- Lemma 2.2 & equation `(2.2)` (`main.tex`, lines 364–376):
  `khavinsonIntegral`, `khavinsonIntegral_linearIsometryEquiv`.
- Orthogonal alignment and Lemma 3 (`main.tex`, lines 438–466):
  `exists_linearIsometryEquiv_align_pair`, `khavinsonIntegral_eq_axis`,
  `khavinsonIntegral_axis_eq_slice_integral`, `khavinsonIntegral_eq_slice_integral`.
- Corollary 2.2 (`main.tex`, lines 532–539):
  `khavinsonIntegral_axis_const_of_eq_or_top`, `khavinsonIntegral_const_of_eq_or_top`,
  `strictAntiOn_khavinsonIntegral_axis`, `strictMonoOn_khavinsonIntegral_axis`,
  `isGreatest_khavinsonIntegral_of_lt`, `isLeast_khavinsonIntegral_of_lt`,
  `isGreatest_khavinsonIntegral_of_gt`, `isLeast_khavinsonIntegral_of_gt`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology Interval

namespace Papers.arxiv_2103_00638

/-! ### Part 1: Conjugate exponent API -/

/-- The real Hölder conjugate exponent $q \in [1, \infty)$ of $p \in (1, \infty]$, taking the
value $1$ at $p = \infty$ and $p / (p - 1)$ for finite $p$. -/
noncomputable def conjugateExpReal (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 1 else p.toReal / (p.toReal - 1)

/-- Definitional unfolding of `conjugateExpReal`. -/
theorem conjugateExpReal_def (p : ℝ≥0∞) :
    conjugateExpReal p = if p = ⊤ then 1 else p.toReal / (p.toReal - 1) := by
  rfl

/-- At $p = \infty$, the conjugate exponent is $1$. -/
@[simp]
theorem conjugateExpReal_top : conjugateExpReal ⊤ = 1 := by
  rw [conjugateExpReal_def]; simp

/-- For finite $p$, `conjugateExpReal p = p.toReal / (p.toReal - 1)`. -/
theorem conjugateExpReal_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    conjugateExpReal p = p.toReal / (p.toReal - 1) := by
  rw [conjugateExpReal_def]; simp [hp]

private lemma one_lt_toReal_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    1 < p.toReal := by
  simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1

/-- For finite $p > 1$, the conjugate exponent satisfies $1 < q$. -/
theorem one_lt_conjugateExpReal {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    1 < conjugateExpReal p := by
  rw [conjugateExpReal_of_ne_top hp_top]
  have hpr : 1 < p.toReal := one_lt_toReal_of_one_lt hp1 hp_top
  exact (one_lt_div (sub_pos.mpr hpr)).mpr (by linarith)

/-- For every $p \in (1, \infty]$, the conjugate exponent satisfies $1 \le q$. -/
theorem one_le_conjugateExpReal {p : ℝ≥0∞} (hp : 1 < p) : 1 ≤ conjugateExpReal p := by
  by_cases htop : p = ⊤
  · simp [htop]
  · exact (one_lt_conjugateExpReal hp htop).le

/-- For every $p \in (1, \infty]$, the conjugate exponent is positive. -/
theorem conjugateExpReal_pos {p : ℝ≥0∞} (hp : 1 < p) : 0 < conjugateExpReal p :=
  zero_lt_one.trans_le (one_le_conjugateExpReal hp)

/-- For finite $p > 1$, `p.toReal` and `conjugateExpReal p` are real Hölder conjugates. -/
theorem real_holderConjugate_conjugateExpReal {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    Real.HolderConjugate p.toReal (conjugateExpReal p) := by
  rw [conjugateExpReal_of_ne_top hp_top]
  exact (Real.holderConjugate_iff_eq_conjExponent (one_lt_toReal_of_one_lt hp1 hp_top)).mpr rfl

/-- For every $p \in (1, \infty]$, `p` and `ENNReal.ofReal (conjugateExpReal p)` are `ℝ≥0∞` Hölder
conjugates. -/
theorem holderConjugate_conjugateExpReal {p : ℝ≥0∞} (hp : 1 < p) :
    p.HolderConjugate (ENNReal.ofReal (conjugateExpReal p)) := by
  by_cases htop : p = ⊤
  · subst htop
    rw [conjugateExpReal_top, ENNReal.ofReal_one]
    exact ENNReal.HolderConjugate.symm
  · have h := (real_holderConjugate_conjugateExpReal hp htop).inv_add_inv_ennreal
    rwa [ENNReal.ofReal_toReal htop, ← ENNReal.holderConjugate_iff] at h

private lemma one_lt_div_pred_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) < (n : ℝ) / ((n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact (one_lt_div (by linarith)).mpr (by linarith)

/-- For $n \ge 2$ and $p \in (1, \infty]$, $q = \frac{n}{n - 1}$ if and only if $p = n$. -/
theorem conjugateExpReal_eq_div_pred_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 < p) :
    conjugateExpReal p = (n : ℝ) / ((n : ℝ) - 1) ↔ p = (n : ℝ≥0∞) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  by_cases htop : p = ⊤
  · subst htop; rw [conjugateExpReal_top]
    exact ⟨fun h ↦ ((one_lt_div_pred_of_two_le hn).ne h).elim,
      fun h ↦ (ENNReal.natCast_ne_top n h.symm).elim⟩
  · have hp1 : 0 < p.toReal - 1 := sub_pos.mpr (one_lt_toReal_of_one_lt hp htop)
    rw [conjugateExpReal_of_ne_top htop, div_eq_div_iff hp1.ne' hn1.ne']
    refine ⟨fun heq ↦ ?_, fun hpn ↦ by rw [hpn, ENNReal.toReal_natCast]⟩
    have hto : p.toReal = (n : ℝ) := by linarith
    rw [← ENNReal.ofReal_toReal htop, hto, ENNReal.ofReal_natCast]

/-- For $n \ge 2$ and $p \in (1, \infty]$, $\frac{n}{n - 1} < q$ if and only if $p < n$. -/
theorem div_pred_lt_conjugateExpReal_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 < p) :
    (n : ℝ) / ((n : ℝ) - 1) < conjugateExpReal p ↔ p < (n : ℝ≥0∞) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  by_cases htop : p = ⊤
  · subst htop; rw [conjugateExpReal_top]
    exact ⟨fun h ↦ ((one_lt_div_pred_of_two_le hn).asymm h).elim, fun h ↦ (not_top_lt h).elim⟩
  · have hp1 : 0 < p.toReal - 1 := sub_pos.mpr (one_lt_toReal_of_one_lt hp htop)
    rw [conjugateExpReal_of_ne_top htop, div_lt_div_iff₀ hn1 hp1,
      ← ENNReal.toReal_lt_toReal htop (ENNReal.natCast_ne_top n), ENNReal.toReal_natCast]
    constructor <;> intro h <;> linarith

/-- For $n \ge 2$ and $p \in (1, \infty]$, $q < \frac{n}{n - 1}$ if and only if $n < p$. -/
theorem conjugateExpReal_lt_div_pred_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 < p) :
    conjugateExpReal p < (n : ℝ) / ((n : ℝ) - 1) ↔ (n : ℝ≥0∞) < p := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  by_cases htop : p = ⊤
  · subst htop; rw [conjugateExpReal_top]
    exact ⟨fun _ ↦ ENNReal.natCast_lt_top n, fun _ ↦ one_lt_div_pred_of_two_le hn⟩
  · have hp1 : 0 < p.toReal - 1 := sub_pos.mpr (one_lt_toReal_of_one_lt hp htop)
    rw [conjugateExpReal_of_ne_top htop, div_lt_div_iff₀ hp1 hn1,
      ← ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top n) htop, ENNReal.toReal_natCast]
    constructor <;> intro h <;> linarith

/-- For $n \ge 2$ and $p \in (1, \infty]$, $1 < q < \frac{n}{n - 1}$ if and only if
$n < p < \infty$. -/
theorem one_lt_conjugateExpReal_and_lt_div_pred_iff {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 < p) :
    1 < conjugateExpReal p ∧ conjugateExpReal p < (n : ℝ) / ((n : ℝ) - 1) ↔
      (n : ℝ≥0∞) < p ∧ p < ⊤ := by
  rw [conjugateExpReal_lt_div_pred_iff hn hp, lt_top_iff_ne_top]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun htop ↦ by simp [htop] at h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨one_lt_conjugateExpReal hp h2, h1⟩⟩

/-! ### Part 2: Khavinson integral, unit directions, and orthogonal invariance -/

/-- The Khavinson directional integral
$$\mathcal{K}_p(x; \ell) =
  \int_{\mathbb{S}^{n-1}} |\eta - x|^{2(n-1)(q-1)} |\langle \eta, \ell \rangle|^q
    \, d\sigma(\eta)$$
against the normalized uniform sphere measure `TauCeti.Probability.uniformSphereMeasure`. -/
noncomputable def khavinsonIntegral (n : ℕ) (p : ℝ≥0∞)
    (x l : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ‖(η : EuclideanSpace ℝ (Fin n)) - x‖ ^
        (2 * ((n : ℝ) - 1) * (conjugateExpReal p - 1)) *
      |inner ℝ (η : EuclideanSpace ℝ (Fin n)) l| ^ (conjugateExpReal p)
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- The radial unit vector $n_x = x / \|x\|$ associated to $x \in \mathbb{R}^n$. -/
noncomputable def radialUnitVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ‖x‖⁻¹ • x

/-- Definitional unfolding of `radialUnitVec`. -/
theorem radialUnitVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    radialUnitVec x = ‖x‖⁻¹ • x := by
  rfl

/-- For nonzero $x$, `radialUnitVec x` has unit norm. -/
theorem norm_radialUnitVec {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖radialUnitVec x‖ = 1 := by
  rw [radialUnitVec_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- For nonzero $x$, `radialUnitVec x` lies on the unit sphere $\mathbb{S}^{n-1}$. -/
theorem radialUnitVec_mem_sphere {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    radialUnitVec x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  exact norm_radialUnitVec hx

/-- For nonzero $x$, $\langle x, n_x \rangle = \|x\|$. -/
theorem inner_self_radialUnitVec {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    inner ℝ x (radialUnitVec x) = ‖x‖ := by
  rw [radialUnitVec_def, inner_smul_right, real_inner_self_eq_norm_sq, sq,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]

/-- The planar unit direction $\ell_\gamma = \cos \gamma \, e_0 + \sin \gamma \, e_1$ in
$\mathbb{R}^n$ for $n \ge 2$. -/
noncomputable def planarAngleDir {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Real.cos γ • EuclideanSpace.single ⟨0, by omega⟩ 1 +
    Real.sin γ • EuclideanSpace.single ⟨1, by omega⟩ 1

/-- Definitional unfolding of `planarAngleDir`. -/
theorem planarAngleDir_def {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    planarAngleDir hn γ =
      Real.cos γ • EuclideanSpace.single ⟨0, by omega⟩ 1 +
        Real.sin γ • EuclideanSpace.single ⟨1, by omega⟩ 1 := by
  rfl

/-- For every $\gamma \in \mathbb{R}$, `planarAngleDir hn γ` lies on the unit sphere
$\mathbb{S}^{n-1}$. -/
theorem planarAngleDir_mem_sphere {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    planarAngleDir hn γ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    planarAngleDir_def, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have he0 : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, by omega⟩
  have he1 : ‖EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨1, by omega⟩
  have horth :
      inner ℝ (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))
        (EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)) = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).2 (by simp [Fin.ext_iff])
  rw [he0, he1, mul_one, mul_one, inner_smul_left, inner_smul_right, horth]
  simp only [mul_zero, sq_abs, add_zero]
  exact Real.cos_sq_add_sin_sq γ

/-- At $\gamma = 0$, `planarAngleDir hn 0` is the first standard basis vector $e_0$. -/
@[simp]
theorem planarAngleDir_zero {n : ℕ} (hn : 2 ≤ n) :
    planarAngleDir hn 0 = EuclideanSpace.single ⟨0, by omega⟩ 1 := by
  simp [planarAngleDir_def]

/-- At $\gamma = \pi / 2$, `planarAngleDir hn (π / 2)` is the second standard basis vector
$e_1$. -/
@[simp]
theorem planarAngleDir_pi_div_two {n : ℕ} (hn : 2 ≤ n) :
    planarAngleDir hn (Real.pi / 2) = EuclideanSpace.single ⟨1, by omega⟩ 1 := by
  simp [planarAngleDir_def]

/-- Inner product of any vector $\eta \in \mathbb{R}^n$ with `planarAngleDir hn γ`. -/
theorem inner_planarAngleDir {n : ℕ} (hn : 2 ≤ n) (η : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    inner ℝ η (planarAngleDir hn γ) =
      η ⟨0, by omega⟩ * Real.cos γ + η ⟨1, by omega⟩ * Real.sin γ := by
  rw [planarAngleDir_def, inner_add_right, inner_smul_right, inner_smul_right,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [one_mul, starRingEnd_apply, star_trivial]
  ring

/-- Definitional unfolding of `khavinsonIntegral`. -/
theorem khavinsonIntegral_def (n : ℕ) (p : ℝ≥0∞) (x l : EuclideanSpace ℝ (Fin n)) :
    khavinsonIntegral n p x l =
      ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(η : EuclideanSpace ℝ (Fin n)) - x‖ ^
            (2 * ((n : ℝ) - 1) * (conjugateExpReal p - 1)) *
          |inner ℝ (η : EuclideanSpace ℝ (Fin n)) l| ^ (conjugateExpReal p)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rfl

/-- The Khavinson integral $\mathcal{K}_p(x; \ell)$ is always nonnegative. -/
theorem khavinsonIntegral_nonneg (n : ℕ) (p : ℝ≥0∞) (x l : EuclideanSpace ℝ (Fin n)) :
    0 ≤ khavinsonIntegral n p x l :=
  integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- At $p = \infty$, $\mathcal{K}_\infty(x; \ell) = \int_{\mathbb{S}^{n-1}}
|\langle \eta, \ell \rangle| \, d\sigma(\eta)$. -/
theorem khavinsonIntegral_top (n : ℕ) (x l : EuclideanSpace ℝ (Fin n)) :
    khavinsonIntegral n ⊤ x l =
      ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |inner ℝ (η : EuclideanSpace ℝ (Fin n)) l|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  simp [khavinsonIntegral_def]

/-- Sign invariance in the direction argument: $\mathcal{K}_p(x; -\ell) =
\mathcal{K}_p(x; \ell)$. -/
theorem khavinsonIntegral_neg_right (n : ℕ) (p : ℝ≥0∞) (x l : EuclideanSpace ℝ (Fin n)) :
    khavinsonIntegral n p x (-l) = khavinsonIntegral n p x l := by
  simp [khavinsonIntegral_def, inner_neg_right, abs_neg]

/-- For $n \ge 1$, $p \in (1, \infty]$, $x \in \mathbb{B}^n$, and $\ell \in \mathbb{S}^{n-1}$,
the Khavinson integral $\mathcal{K}_p(x; \ell)$ is strictly positive. -/
theorem khavinsonIntegral_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 < p)
    {x l : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) (hl : l ∈ Metric.sphere 0 1) :
    0 < khavinsonIntegral n p x l := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let a : ℝ := 2 * ((n : ℝ) - 1) * (conjugateExpReal p - 1)
  let q : ℝ := conjugateExpReal p
  let f : Metric.sphere (0 : E) 1 → ℝ := fun η ↦ ‖(η : E) - x‖ ^ a * |inner ℝ (η : E) l| ^ q
  have hq1 : 1 ≤ q := one_le_conjugateExpReal hp
  have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg zero_le_two (by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith)) (by linarith)
  have hf_cont : Continuous f :=
    (((continuous_subtype_val.sub continuous_const).norm).rpow_const fun _ ↦ Or.inr ha0).mul
      (((continuous_subtype_val.inner continuous_const).abs).rpow_const
        fun _ ↦ Or.inr (by linarith))
  have : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hf_int : Integrable f μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let η₀ : Metric.sphere (0 : E) 1 := ⟨l, hl⟩
  have hη₀_pos : 0 < f η₀ := by
    have hsub_pos : 0 < ‖l - x‖ := by
      have htri := norm_sub_norm_le l x
      rw [mem_sphere_zero_iff_norm.mp hl] at htri
      linarith [mem_ball_zero_iff.mp hx]
    have hinner : |inner ℝ l l| = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hl, one_pow, abs_one]
    dsimp [f, η₀]
    rw [hinner, Real.one_rpow, mul_one]
    exact Real.rpow_pos_of_pos hsub_pos a
  let c : ℝ := f η₀ / 2
  let U : Set (Metric.sphere (0 : E) 1) := {η | c < f η}
  have hU_open : IsOpen U := isOpen_lt continuous_const hf_cont
  have hμU_pos : 0 < μ U := by
    have hsupp : η₀ ∈ μ.support := by
      rw [TauCeti.Probability.support_uniformSphereMeasure]; exact mem_univ η₀
    exact (Measure.mem_support_iff_forall η₀).mp hsupp U
      (hU_open.mem_nhds (show f η₀ / 2 < f η₀ by linarith))
  change 0 < ∫ η, f η ∂μ
  calc
    0 < μ.real U * c :=
      mul_pos (ENNReal.toReal_pos hμU_pos.ne' (measure_ne_top μ U)) (half_pos hη₀_pos)
    _ = ∫ _ in U, c ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ η in U, f η ∂μ :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top μ U)) hf_int.integrableOn
        hU_open.measurableSet fun _ hη ↦ hη.le
    _ ≤ ∫ η, f η ∂μ := setIntegral_le_integral hf_int (ae_of_all _ fun _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Orthogonal invariance of the Khavinson integral (Lemma 2.2): for every linear isometry
$U \in O(n)$, $\mathcal{K}_p(U x; U \ell) = \mathcal{K}_p(x; \ell)$. -/
theorem khavinsonIntegral_linearIsometryEquiv {n : ℕ} (p : ℝ≥0∞)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x l : EuclideanSpace ℝ (Fin n)) :
    khavinsonIntegral n p (U x) (U l) = khavinsonIntegral n p x l := by
  let E := EuclideanSpace ℝ (Fin n)
  let φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map U fun _ hη ↦ by simpa using hη
  have hφ_meas : Measurable φ := U.continuous.measurable.subtype_map _
  let g : Metric.sphere (0 : E) 1 → ℝ := fun η ↦
    ‖(η : E) - U x‖ ^ (2 * ((n : ℝ) - 1) * (conjugateExpReal p - 1)) *
      |inner ℝ (η : E) (U l)| ^ (conjugateExpReal p)
  have hg_meas : Measurable g :=
    (((continuous_subtype_val.sub continuous_const).norm.measurable.pow_const _).mul
      ((continuous_subtype_val.inner continuous_const).abs.measurable.pow_const _))
  rw [khavinsonIntegral_def, khavinsonIntegral_def]
  change ∫ η, g η ∂TauCeti.Probability.uniformSphereMeasure E = _
  conv_lhs =>
    rw [← U.map_uniformSphereMeasure,
      integral_map hφ_meas.aemeasurable hg_meas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp [g, φ]
  rw [Subtype.map_coe, ← map_sub U, U.norm_map, U.inner_map_map]

private lemma exists_orthonormalBasis_zero {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)), b ⟨0, by omega⟩ = u := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let s : Set (Fin n) := {i₀}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun _ ↦ u
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [s, mem_singleton_iff] at hi hj
    have hij : (⟨i, hi⟩ : ↥s) = ⟨j, hj⟩ := Subtype.ext (hi.trans hj.symm)
    simp [hij, v, hu]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  exact ⟨b, hb i₀ (mem_singleton i₀)⟩

private lemma exists_orthonormalBasis_zero_one {n : ℕ} (hn : 2 ≤ n)
    {u₀ u₁ : EuclideanSpace ℝ (Fin n)} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (horth : inner ℝ u₀ u₁ = 0) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      b ⟨0, by omega⟩ = u₀ ∧ b ⟨1, by omega⟩ = u₁ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let s : Set (Fin n) := {i₀, i₁}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ if i = i₀ then u₀ else u₁
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [v, hu₀]
    · simp [v, Subtype.ext_iff, hi01, hi01.symm, horth]
    · simp [v, Subtype.ext_iff, hi01.symm, real_inner_comm u₀ u₁, horth]
    · simp [v, hi01.symm, hu₁]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  exact ⟨b, by simpa [v] using hb i₀ (Or.inl rfl),
    by simpa [v, hi01.symm] using hb i₁ (Or.inr rfl)⟩

/-- For $n \ge 2$, any vector $x \in \mathbb{R}^n$, any unit vector $\ell \in \mathbb{S}^{n-1}$,
and any angle $\gamma \in [0, \pi]$ satisfying $\langle x, \ell \rangle = \|x\| \cos \gamma$,
there exists a linear isometry $U \in O(n)$ mapping $x$ to $\|x\| e_0$ and $\ell$ to
$\ell_\gamma = \cos \gamma \, e_0 + \sin \gamma \, e_1$. -/
theorem exists_linearIsometryEquiv_align_pair {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1)
    {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) (hinner : inner ℝ x l = ‖x‖ * Real.cos γ) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U x = ‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1 ∧ U l = planarAngleDir hn γ := by
  have hl_norm : ‖l‖ = 1 := mem_sphere_zero_iff_norm.mp hl
  by_cases hx : x = 0
  · subst hx
    obtain ⟨b₁, hb₁⟩ := exists_orthonormalBasis_zero (by omega) hl_norm
    obtain ⟨b₂, hb₂⟩ := exists_orthonormalBasis_zero (by omega)
      (mem_sphere_zero_iff_norm.mp (planarAngleDir_mem_sphere hn γ))
    refine ⟨b₁.equiv b₂ (Equiv.refl (Fin n)), by simp, ?_⟩
    rw [← hb₁, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hb₂]
  · let u₀ := radialUnitVec x
    have hu₀ : ‖u₀‖ = 1 := norm_radialUnitVec hx
    have hx_eq : x = ‖x‖ • u₀ := by
      simp [u₀, radialUnitVec_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hu₀l : inner ℝ u₀ l = Real.cos γ := by
      dsimp [u₀]
      rw [radialUnitVec_def, inner_smul_left]
      simp only [conj_trivial]
      rw [hinner, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]
    let w := l - Real.cos γ • u₀
    have hu₀w : inner ℝ u₀ w = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₀, hu₀l]; ring
    have hw_sq : ‖w‖ ^ 2 = Real.sin γ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu₀, mul_one, hl_norm, sq_abs,
        inner_smul_right, real_inner_comm u₀ l, hu₀l]
      linear_combination -(Real.cos_sq_add_sin_sq γ)
    have hsin_nonneg : 0 ≤ Real.sin γ := Real.sin_nonneg_of_mem_Icc hγ
    have hw_norm : ‖w‖ = Real.sin γ := by nlinarith [norm_nonneg w, hsin_nonneg, hw_sq]
    by_cases hsin : Real.sin γ = 0
    · have hl_eq : l = Real.cos γ • u₀ := sub_eq_zero.mp (norm_eq_zero.mp (hw_norm.trans hsin))
      obtain ⟨b, hb₀⟩ := exists_orthonormalBasis_zero (by omega) hu₀
      let U := b.equiv (EuclideanSpace.basisFun (Fin n) ℝ) (Equiv.refl (Fin n))
      have hUu₀ : U u₀ = EuclideanSpace.single ⟨0, by omega⟩ 1 := by rw [← hb₀]; simp [U]
      refine ⟨U, ?_, ?_⟩
      · rw [show U x = U (‖x‖ • u₀) from congrArg U hx_eq, map_smul, hUu₀]
      · rw [hl_eq, map_smul, hUu₀, planarAngleDir_def, hsin, zero_smul, add_zero]
    · have hsin_pos : 0 < Real.sin γ := lt_of_le_of_ne hsin_nonneg (Ne.symm hsin)
      let u₁ := (Real.sin γ)⁻¹ • w
      have hu₁ : ‖u₁‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_nonneg), hw_norm,
          inv_mul_cancel₀ hsin_pos.ne']
      have hu₀u₁ : inner ℝ u₀ u₁ = 0 := by rw [inner_smul_right, hu₀w, mul_zero]
      have hl_eq : l = Real.cos γ • u₀ + Real.sin γ • u₁ := by
        simp [u₁, w, smul_smul, mul_inv_cancel₀ hsin_pos.ne']
      obtain ⟨b, hb₀, hb₁⟩ := exists_orthonormalBasis_zero_one hn hu₀ hu₁ hu₀u₁
      let U := b.equiv (EuclideanSpace.basisFun (Fin n) ℝ) (Equiv.refl (Fin n))
      have hUu₀ : U u₀ = EuclideanSpace.single ⟨0, by omega⟩ 1 := by rw [← hb₀]; simp [U]
      have hUu₁ : U u₁ = EuclideanSpace.single ⟨1, by omega⟩ 1 := by rw [← hb₁]; simp [U]
      refine ⟨U, ?_, ?_⟩
      · rw [show U x = U (‖x‖ • u₀) from congrArg U hx_eq, map_smul, hUu₀]
      · rw [hl_eq, map_add, map_smul, map_smul, hUu₀, hUu₁, planarAngleDir_def]

/-- In dimension $n \ge 2$, every vector $x \in \mathbb{R}^n$ admits a tangential unit vector
$t \in \mathbb{S}^{n-1}$ orthogonal to $x$. -/
theorem exists_tangential_unitVec {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, inner ℝ t x = 0 := by
  by_cases hx : x = 0
  · subst hx
    refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, ?_, by simp⟩
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, by omega⟩
  · obtain ⟨b, hb₀⟩ := exists_orthonormalBasis_zero (by omega) (norm_radialUnitVec hx)
    refine ⟨b ⟨1, by omega⟩, by rw [mem_sphere_zero_iff_norm]; exact b.orthonormal.1 _, ?_⟩
    have hx_eq : x = ‖x‖ • b ⟨0, by omega⟩ := by
      rw [hb₀, radialUnitVec_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    rw [hx_eq, inner_smul_right, b.orthonormal.2 (by simp [Fin.ext_iff]), mul_zero]

/-- For every vector $x \in \mathbb{R}^n$ and unit vector $\ell \in \mathbb{S}^{n-1}$, there exists
an angle $\gamma \in [0, \pi]$ such that $\langle x, \ell \rangle = \|x\| \cos \gamma$. -/
theorem exists_mem_Icc_zero_pi_inner_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1) :
    ∃ γ ∈ Icc 0 Real.pi, inner ℝ x l = ‖x‖ * Real.cos γ := by
  by_cases hx : x = 0
  · exact ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by simp [hx]⟩
  · let c := inner ℝ (radialUnitVec x) l
    have hc_Icc : -1 ≤ c ∧ c ≤ 1 := abs_le.mp <| by
      calc |c| ≤ ‖radialUnitVec x‖ * ‖l‖ := abs_real_inner_le_norm (radialUnitVec x) l
        _ = 1 := by rw [norm_radialUnitVec hx, mem_sphere_zero_iff_norm.mp hl, mul_one]
    refine ⟨Real.arccos c, ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩, ?_⟩
    rw [Real.cos_arccos hc_Icc.1 hc_Icc.2]
    dsimp [c]
    rw [radialUnitVec_def, inner_smul_left]
    simp only [conj_trivial]
    rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hx)]

/-- Axis-aligned reduction of $\mathcal{K}_p(x; \ell)$ via orthogonal invariance. -/
theorem khavinsonIntegral_eq_axis {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1)
    {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) (hinner : inner ℝ x l = ‖x‖ * Real.cos γ) :
    khavinsonIntegral n p x l =
      khavinsonIntegral n p (‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1)
        (planarAngleDir hn γ) := by
  obtain ⟨U, hUx, hUl⟩ := exists_linearIsometryEquiv_align_pair hn x hl hγ hinner
  rw [← hUx, ← hUl, khavinsonIntegral_linearIsometryEquiv]

/-- Radial-direction reduction: $\mathcal{K}_p(x; n_x) = \mathcal{K}_p(\|x\| e_0; \ell_0)$. -/
theorem khavinsonIntegral_radial_eq_axis_zero {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0∞)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    khavinsonIntegral n p x (radialUnitVec x) =
      khavinsonIntegral n p (‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1)
        (planarAngleDir hn 0) :=
  khavinsonIntegral_eq_axis hn p x (radialUnitVec_mem_sphere hx) ⟨le_rfl, Real.pi_pos.le⟩
    (by rw [inner_self_radialUnitVec hx, Real.cos_zero, mul_one])

/-- Tangential-direction reduction: if $t \in \mathbb{S}^{n-1}$ is orthogonal to $x$, then
$\mathcal{K}_p(x; t) = \mathcal{K}_p(\|x\| e_0; \ell_{\pi / 2})$. -/
theorem khavinsonIntegral_tangential_eq_axis_pi_div_two {n : ℕ} (hn : 2 ≤ n) (p : ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Metric.sphere 0 1)
    (horth : inner ℝ t x = 0) :
    khavinsonIntegral n p x t =
      khavinsonIntegral n p (‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1)
        (planarAngleDir hn (Real.pi / 2)) :=
  khavinsonIntegral_eq_axis hn p x ht ⟨by positivity, by linarith [Real.pi_pos]⟩
    (by rw [real_inner_comm, horth, Real.cos_pi_div_two, mul_zero])

/-! ### Part 3: Slice representation of `K_p` (Lemma 3) -/

/-- Polar codimension-$2$ slice representation of the axis-aligned Khavinson integral (Lemma 3):
for $n \ge 3$, $x \in \mathbb{R}^n$, $p \in (1, \infty]$, and $\gamma \in \mathbb{R}$,
$$\mathcal{K}_p(\|x\| e_0; \ell_\gamma) =
  \frac{n - 2}{2\pi} \int_0^1 (1 - r^2)^{\frac{n-4}{2}} r^{q+1}
    \mathcal{J}_q(r, \|x\|; \gamma) \, dr.$$ -/
theorem khavinsonIntegral_axis_eq_slice_integral {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞} (hp : 1 < p)
    (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    khavinsonIntegral n p (‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1)
        (planarAngleDir (by omega) γ) =
      (((n : ℝ) - 2) / (2 * Real.pi)) *
        ∫ r in (0 : ℝ)..1,
          (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) *
            r ^ (conjugateExpReal p + 1) *
            khavinsonAngularKernel n (conjugateExpReal p) r ‖x‖ γ := by
  have : NeZero n := ⟨by omega⟩
  have h0_eq : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext rfl
  have h1_eq : (⟨1, by omega⟩ : Fin n) = 1 :=
    Fin.ext ((Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))).symm
  have hq1 : 1 ≤ conjugateExpReal p := one_le_conjugateExpReal hp
  have hq0 : 0 ≤ conjugateExpReal p := by linarith
  have ha0 : 0 ≤ ((n : ℝ) - 1) * (conjugateExpReal p - 1) := by
    have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    exact mul_nonneg (by linarith) (by linarith)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    (1 + ‖x‖ ^ 2 - 2 * ‖x‖ * z 0) ^ (((n : ℝ) - 1) * (conjugateExpReal p - 1)) *
      |z 0 * Real.cos γ + z 1 * Real.sin γ| ^ (conjugateExpReal p)
  have hf_cont : Continuous f := by
    have hz0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := PiLp.continuous_apply 2 _ 0
    have hz1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := PiLp.continuous_apply 2 _ 1
    exact ((continuous_const.sub (continuous_const.mul hz0)).rpow_const fun _ ↦ Or.inr ha0).mul
      ((((hz0.mul continuous_const).add (hz1.mul continuous_const)).abs).rpow_const
        fun _ ↦ Or.inr hq0)
  have hpol := MeasureTheory.integral_uniformSphereMeasure_coord01_polar_of_continuousOn
    hn hf_cont.continuousOn
  have hint_eq : ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(η : EuclideanSpace ℝ (Fin n)) - ‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1‖ ^
          (2 * ((n : ℝ) - 1) * (conjugateExpReal p - 1)) *
        |inner ℝ (η : EuclideanSpace ℝ (Fin n)) (planarAngleDir (by omega) γ)| ^
          (conjugateExpReal p) =
      f (WithLp.toLp 2 ![(η : EuclideanSpace ℝ (Fin n)) 0,
        (η : EuclideanSpace ℝ (Fin n)) 1]) := fun η ↦ by
    have he0 : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 ⟨0, by omega⟩
    have hnorm_sq :
        ‖(η : EuclideanSpace ℝ (Fin n)) - ‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1‖ ^ 2 =
          1 + ‖x‖ ^ 2 - 2 * ‖x‖ * (η : EuclideanSpace ℝ (Fin n)) 0 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere η, norm_smul, Real.norm_of_nonneg (norm_nonneg x),
        he0, mul_one, inner_smul_right, EuclideanSpace.inner_single_right, h0_eq]
      simp only [one_mul, starRingEnd_apply, star_trivial]
      ring
    have hpow :
        ‖(η : EuclideanSpace ℝ (Fin n)) - ‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1‖ ^
            (2 * ((n : ℝ) - 1) * (conjugateExpReal p - 1)) =
          (1 + ‖x‖ ^ 2 - 2 * ‖x‖ * (η : EuclideanSpace ℝ (Fin n)) 0) ^
            (((n : ℝ) - 1) * (conjugateExpReal p - 1)) := by
      rw [show 2 * ((n : ℝ) - 1) * (conjugateExpReal p - 1) =
          (2 : ℝ) * (((n : ℝ) - 1) * (conjugateExpReal p - 1)) by ring,
        Real.rpow_mul (norm_nonneg _), Real.rpow_two, hnorm_sq]
    have hinner :
        inner ℝ (η : EuclideanSpace ℝ (Fin n)) (planarAngleDir (by omega) γ) =
          (η : EuclideanSpace ℝ (Fin n)) 0 * Real.cos γ +
            (η : EuclideanSpace ℝ (Fin n)) 1 * Real.sin γ := by
      rw [inner_planarAngleDir, h0_eq, h1_eq]
    dsimp [f]
    rw [← h0_eq, hpow, hinner, h0_eq]
  rw [khavinsonIntegral_def, integral_congr_ae (ae_of_all _ hint_eq), hpol]
  congr 1
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le zero_le_one] at hr
  have hr0 : 0 ≤ r := hr.1
  have hinner_pol :
      (∫ θ in (-Real.pi)..Real.pi, f (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])) =
        r ^ (conjugateExpReal p) * khavinsonAngularKernel n (conjugateExpReal p) r ‖x‖ γ := by
    rw [khavinsonAngularKernel_eq_integral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [f]
    have htrig :
        r * Real.cos θ * Real.cos γ + r * Real.sin θ * Real.sin γ = r * Real.cos (θ - γ) := by
      rw [Real.cos_sub]; ring
    have habs : |r * Real.cos (θ - γ)| ^ (conjugateExpReal p) =
        r ^ (conjugateExpReal p) * |Real.cos (θ - γ)| ^ (conjugateExpReal p) := by
      rw [abs_mul, abs_of_nonneg hr0, Real.mul_rpow hr0 (abs_nonneg _)]
    have harg : 1 + ‖x‖ ^ 2 - 2 * ‖x‖ * (r * Real.cos θ) =
        1 + ‖x‖ ^ 2 - 2 * ‖x‖ * r * Real.cos θ := by ring
    rw [htrig, habs, harg]
    ring
  have hrpow : r * r ^ (conjugateExpReal p) = r ^ (conjugateExpReal p + 1) := by
    rcases hr0.eq_or_lt with rfl | hr_pos
    · rw [zero_mul, Real.zero_rpow (by linarith)]
    · rw [mul_comm, Real.rpow_add_one hr_pos.ne' (conjugateExpReal p)]
  rw [hinner_pol]
  calc
    (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r *
        (r ^ (conjugateExpReal p) * khavinsonAngularKernel n (conjugateExpReal p) r ‖x‖ γ)
      = (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * (r * r ^ (conjugateExpReal p)) *
          khavinsonAngularKernel n (conjugateExpReal p) r ‖x‖ γ := by ring
    _ = (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (conjugateExpReal p + 1) *
          khavinsonAngularKernel n (conjugateExpReal p) r ‖x‖ γ := by rw [hrpow]

/-- Polar slice representation of $\mathcal{K}_p(x; \ell)$ for any $x \in \mathbb{R}^n$ and
$\ell \in \mathbb{S}^{n-1}$ with $\langle x, \ell \rangle = \|x\| \cos \gamma$ (Lemma 3). -/
theorem khavinsonIntegral_eq_slice_integral {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞} (hp : 1 < p)
    (x : EuclideanSpace ℝ (Fin n)) {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1)
    {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) (hinner : inner ℝ x l = ‖x‖ * Real.cos γ) :
    khavinsonIntegral n p x l =
      (((n : ℝ) - 2) / (2 * Real.pi)) *
        ∫ r in (0 : ℝ)..1,
          (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) *
            r ^ (conjugateExpReal p + 1) *
            khavinsonAngularKernel n (conjugateExpReal p) r ‖x‖ γ := by
  rw [khavinsonIntegral_eq_axis (by omega) p x hl hγ hinner,
    khavinsonIntegral_axis_eq_slice_integral hn hp x γ]

/-! ### Part 4: Corollary 2.2 — Monotonicity and extrema of `K_p` -/

private lemma sliceConst_pos {n : ℕ} (hn : 3 ≤ n) : 0 < ((n : ℝ) - 2) / (2 * Real.pi) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  exact div_pos (by linarith) (by positivity)

private lemma intervalIntegrable_sliceIntegrand {n : ℕ} (hn : 3 ≤ n) {q ρ : ℝ}
    (hq : 1 ≤ q) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (γ : ℝ) :
    IntervalIntegrable
      (fun r : ℝ ↦
        (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (q + 1) *
          khavinsonAngularKernel n q r ρ γ) volume 0 1 := by
  have hρ_abs : |ρ| < 1 := by rwa [abs_of_nonneg hρ0]
  let C : ℝ := 2 * Real.pi *
    max (((1 - |ρ|) ^ 2) ^ (((n : ℝ) - 1) * (q - 1)))
      (((1 + |ρ|) ^ 2) ^ (((n : ℝ) - 1) * (q - 1)))
  have hdom : IntervalIntegrable (fun r : ℝ ↦ C * (1 - r) ^ (-(1 : ℝ) / 2)) volume 0 1 := by
    have hpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2)) volume 1 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    simpa using (hpow.comp_sub_left 1).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦
        (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (q + 1) *
          khavinsonAngularKernel n q r ρ γ) (volume.restrict (uIoc 0 1)) :=
    ((((measurable_const.sub (measurable_id.pow_const 2)).pow_const _).mul
      (measurable_id.pow_const _)).mul
      (continuous_khavinsonAngularKernel_fst (by omega) hq ρ γ).measurable).aestronglyMeasurable
  have hle_ae : ∀ᵐ r ∂(volume.restrict (uIoc (0 : ℝ) 1)),
      ‖(1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (q + 1) *
          khavinsonAngularKernel n q r ρ γ‖ ≤
        C * (1 - r) ^ (-(1 : ℝ) / 2) := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    have hne1 : ∀ᵐ r : ℝ ∂volume, r ≠ 1 := by simp [ae_iff]
    filter_upwards [hne1] with r hr1 hr_mem
    rw [uIoc_of_le zero_le_one] at hr_mem
    have hr0 : 0 < r := hr_mem.1
    have hr_lt : r < 1 := lt_of_le_of_ne hr_mem.2 hr1
    have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have h1mr_le : 1 - r ≤ 1 - r ^ 2 := by nlinarith
    have h1mr2_le : 1 - r ^ 2 ≤ 1 := by nlinarith
    have hn_exp : -(1 : ℝ) / 2 ≤ ((n : ℝ) - 4) / 2 := by
      have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    have hwt_le : (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) ≤ (1 - r) ^ (-(1 : ℝ) / 2) :=
      (Real.rpow_le_rpow_of_exponent_ge (h1mr_pos.trans_le h1mr_le) h1mr2_le hn_exp).trans
        (Real.rpow_le_rpow_of_nonpos h1mr_pos h1mr_le (by norm_num))
    have hrpow_le : r ^ (q + 1) ≤ 1 :=
      (Real.rpow_le_rpow hr0.le hr_lt.le (by linarith)).trans_eq (Real.one_rpow _)
    have hJ_le : |khavinsonAngularKernel n q r ρ γ| ≤ C :=
      abs_khavinsonAngularKernel_le n (by linarith) ⟨hr0.le, hr_lt.le⟩ hρ_abs γ
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (h1mr_pos.le.trans h1mr_le) _),
      abs_of_nonneg (Real.rpow_nonneg hr0.le _)]
    calc
      (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (q + 1) * |khavinsonAngularKernel n q r ρ γ|
        ≤ (1 - r) ^ (-(1 : ℝ) / 2) * 1 * C := by gcongr
      _ = C * (1 - r) ^ (-(1 : ℝ) / 2) := by ring
  exact hdom.mono_fun' hmeas hle_ae

private lemma sliceIntegral_le_sliceIntegral {n : ℕ} (hn : 3 ≤ n) {q ρ γ₁ γ₂ : ℝ}
    (hq : 1 ≤ q) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hle : ∀ r ∈ Icc (0 : ℝ) 1,
      khavinsonAngularKernel n q r ρ γ₁ ≤ khavinsonAngularKernel n q r ρ γ₂) :
    (∫ r in (0 : ℝ)..1,
      (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (q + 1) *
        khavinsonAngularKernel n q r ρ γ₁) ≤
    (∫ r in (0 : ℝ)..1,
      (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (q + 1) *
        khavinsonAngularKernel n q r ρ γ₂) := by
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_sliceIntegrand hn hq hρ0 hρ1 γ₁)
    (intervalIntegrable_sliceIntegrand hn hq hρ0 hρ1 γ₂) fun r hr ↦ ?_
  exact mul_le_mul_of_nonneg_left (hle r hr)
    (mul_nonneg (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _) (Real.rpow_nonneg hr.1 _))

private lemma sliceIntegral_lt_sliceIntegral {n : ℕ} (hn : 3 ≤ n) {q ρ γ₁ γ₂ : ℝ}
    (hq : 1 ≤ q) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hlt : ∀ r ∈ Ioo (0 : ℝ) 1,
      khavinsonAngularKernel n q r ρ γ₁ < khavinsonAngularKernel n q r ρ γ₂) :
    (∫ r in (0 : ℝ)..1,
      (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (q + 1) *
        khavinsonAngularKernel n q r ρ γ₁) <
    (∫ r in (0 : ℝ)..1,
      (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (q + 1) *
        khavinsonAngularKernel n q r ρ γ₂) := by
  let f : ℝ → ℝ := fun r ↦
    (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (q + 1) * khavinsonAngularKernel n q r ρ γ₁
  let g : ℝ → ℝ := fun r ↦
    (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (q + 1) * khavinsonAngularKernel n q r ρ γ₂
  have hf_int := intervalIntegrable_sliceIntegrand hn hq hρ0 hρ1 γ₁
  have hg_int := intervalIntegrable_sliceIntegrand hn hq hρ0 hρ1 γ₂
  have hdiff_int := hg_int.sub hf_int
  have hdiff_left : IntervalIntegrable (fun r ↦ g r - f r) volume 0 (1 / 2) :=
    hdiff_int.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl (by norm_num))
  have hdiff_right : IntervalIntegrable (fun r ↦ g r - f r) volume (1 / 2) 1 :=
    hdiff_int.mono_set (by
      rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  have hcont_left : ContinuousOn (fun r ↦ g r - f r) (Icc 0 (1 / 2)) := by
    have hwt : ContinuousOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2)) (Icc 0 (1 / 2)) :=
      (continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun r hr ↦
        Or.inl (by change 1 - r ^ 2 ≠ 0; nlinarith [hr.1, hr.2])
    have hrpow : ContinuousOn (fun r : ℝ ↦ r ^ (q + 1)) (Icc 0 (1 / 2)) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
    exact ((hwt.mul hrpow).mul
      (continuous_khavinsonAngularKernel_fst (by omega) hq ρ γ₂).continuousOn).sub
      ((hwt.mul hrpow).mul
        (continuous_khavinsonAngularKernel_fst (by omega) hq ρ γ₁).continuousOn)
  have hpos_on : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < g r - f r := fun r hr ↦ by
    have hwt_pos : 0 < (1 - r ^ 2) ^ (((n : ℝ) - 4) / 2) * r ^ (q + 1) :=
      mul_pos (Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _)
        (Real.rpow_pos_of_pos hr.1 _)
    dsimp [f, g]
    nlinarith [hlt r hr]
  have hpos_left : 0 < ∫ r in (0 : ℝ)..(1 / 2), (g r - f r) :=
    intervalIntegral.integral_pos (by norm_num) hcont_left
      (fun r hr ↦ (hpos_on r ⟨hr.1, by linarith [hr.2]⟩).le)
      ⟨1 / 4, ⟨by norm_num, by norm_num⟩, hpos_on (1 / 4) ⟨by norm_num, by norm_num⟩⟩
  have hnonneg_right : 0 ≤ ∫ r in (1 / 2 : ℝ)..1, (g r - f r) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun r hr ↦
      (hpos_on r ⟨by linarith [hr.1], hr.2⟩).le
  have hsub_pos : 0 < (∫ r in (0 : ℝ)..1, g r) - ∫ r in (0 : ℝ)..1, f r := by
    rw [← intervalIntegral.integral_sub hg_int hf_int,
      ← intervalIntegral.integral_add_adjacent_intervals hdiff_left hdiff_right]
    linarith
  linarith

private lemma one_lt_of_eq_nat_or_top {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp : p = (n : ℝ≥0∞) ∨ p = ⊤) : 1 < p := by
  rcases hp with rfl | rfl
  · exact_mod_cast (by omega : 1 < n)
  · exact ENNReal.one_lt_top

/-- Corollary 2.2(1) on axis directions: for $n \ge 3$, $x \in \mathbb{R}^n$, and
$p \in \{n, \infty\}$, $\gamma \mapsto \mathcal{K}_p(\|x\| e_0; \ell_\gamma)$ is constant. -/
theorem khavinsonIntegral_axis_const_of_eq_or_top {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp : p = (n : ℝ≥0∞) ∨ p = ⊤) (x : EuclideanSpace ℝ (Fin n)) (γ₁ γ₂ : ℝ) :
    khavinsonIntegral n p (‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1)
        (planarAngleDir (by omega) γ₁) =
      khavinsonIntegral n p (‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1)
        (planarAngleDir (by omega) γ₂) := by
  have hp1 : 1 < p := one_lt_of_eq_nat_or_top hn hp
  rw [khavinsonIntegral_axis_eq_slice_integral hn hp1 x γ₁,
    khavinsonIntegral_axis_eq_slice_integral hn hp1 x γ₂]
  have hq : conjugateExpReal p = 1 ∨ conjugateExpReal p = (n : ℝ) / ((n : ℝ) - 1) := by
    rcases hp with rfl | rfl
    · exact Or.inr ((conjugateExpReal_eq_div_pred_iff (by omega) hp1).mpr rfl)
    · exact Or.inl conjugateExpReal_top
  congr 1
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [khavinsonAngularKernel_const_of_eq (by omega) hq r ‖x‖ γ₁ γ₂]

/-- Corollary 2.2(1) on the sphere: for $n \ge 3$, $x \in \mathbb{R}^n$, and $p \in \{n, \infty\}$,
$\ell \mapsto \mathcal{K}_p(x; \ell)$ is constant on $\mathbb{S}^{n-1}$. -/
theorem khavinsonIntegral_const_of_eq_or_top {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp : p = (n : ℝ≥0∞) ∨ p = ⊤) (x : EuclideanSpace ℝ (Fin n))
    {l₁ l₂ : EuclideanSpace ℝ (Fin n)} (hl₁ : l₁ ∈ Metric.sphere 0 1)
    (hl₂ : l₂ ∈ Metric.sphere 0 1) :
    khavinsonIntegral n p x l₁ = khavinsonIntegral n p x l₂ := by
  obtain ⟨γ₁, hγ₁, h1⟩ := exists_mem_Icc_zero_pi_inner_eq x hl₁
  obtain ⟨γ₂, hγ₂, h2⟩ := exists_mem_Icc_zero_pi_inner_eq x hl₂
  rw [khavinsonIntegral_eq_axis (by omega) p x hl₁ hγ₁ h1,
    khavinsonIntegral_eq_axis (by omega) p x hl₂ hγ₂ h2]
  exact khavinsonIntegral_axis_const_of_eq_or_top hn hp x γ₁ γ₂

/-- Strict antitonicity of $\gamma \mapsto \mathcal{K}_p(\|x\| e_0; \ell_\gamma)$ on $[0, \pi / 2]$
when $n \ge 3$, $x \in \mathbb{B}^n \setminus \{0\}$, and $1 < p < n$. -/
theorem strictAntiOn_khavinsonIntegral_axis {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpn : p < (n : ℝ≥0∞)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0) :
    StrictAntiOn
      (fun γ ↦ khavinsonIntegral n p (‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1)
        (planarAngleDir (by omega) γ))
      (Icc 0 (Real.pi / 2)) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  dsimp only
  rw [khavinsonIntegral_axis_eq_slice_integral hn hp1 x γ₁,
    khavinsonIntegral_axis_eq_slice_integral hn hp1 x γ₂]
  have hqn := (div_pred_lt_conjugateExpReal_iff (by omega) hp1).mpr hpn
  have hρ_Ioo : ‖x‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hx⟩
  refine mul_lt_mul_of_pos_left ?_ (sliceConst_pos hn)
  exact sliceIntegral_lt_sliceIntegral hn (one_le_conjugateExpReal hp1)
    (norm_nonneg x) hρ_Ioo.2 fun r hr ↦
      strictAntiOn_khavinsonAngularKernel_Icc (by omega) hr hρ_Ioo hqn hγ₁ hγ₂ hlt

/-- Strict monotonicity of $\gamma \mapsto \mathcal{K}_p(\|x\| e_0; \ell_\gamma)$ on $[0, \pi / 2]$
when $n \ge 3$, $x \in \mathbb{B}^n \setminus \{0\}$, and $n < p < \infty$. -/
theorem strictMonoOn_khavinsonIntegral_axis {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hnp : (n : ℝ≥0∞) < p) (hp_top : p < ⊤) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0) :
    StrictMonoOn
      (fun γ ↦ khavinsonIntegral n p (‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1)
        (planarAngleDir (by omega) γ))
      (Icc 0 (Real.pi / 2)) := by
  have hp1 : 1 < p := lt_trans (by exact_mod_cast (by omega : 1 < n)) hnp
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  dsimp only
  rw [khavinsonIntegral_axis_eq_slice_integral hn hp1 x γ₁,
    khavinsonIntegral_axis_eq_slice_integral hn hp1 x γ₂]
  obtain ⟨hq1, hqn⟩ :=
    (one_lt_conjugateExpReal_and_lt_div_pred_iff (by omega) hp1).mpr ⟨hnp, hp_top⟩
  have hρ_Ioo : ‖x‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hx⟩
  refine mul_lt_mul_of_pos_left ?_ (sliceConst_pos hn)
  exact sliceIntegral_lt_sliceIntegral hn hq1.le (norm_nonneg x) hρ_Ioo.2 fun r hr ↦
    strictMonoOn_khavinsonAngularKernel_Icc (by omega) hr hρ_Ioo hq1 hqn hγ₁ hγ₂ hlt

/-- Upper bound for $1 < p < n$: $\mathcal{K}_p(x; \ell) \le \mathcal{K}_p(x; n_x)$ for every
$\ell \in \mathbb{S}^{n-1}$. -/
theorem khavinsonIntegral_le_radial_of_lt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpn : p < (n : ℝ≥0∞)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0) {l : EuclideanSpace ℝ (Fin n)}
    (hl : l ∈ Metric.sphere 0 1) :
    khavinsonIntegral n p x l ≤ khavinsonIntegral n p x (radialUnitVec x) := by
  obtain ⟨γ, hγ, hinner⟩ := exists_mem_Icc_zero_pi_inner_eq x hl
  rw [khavinsonIntegral_eq_slice_integral hn hp1 x hl hγ hinner,
    khavinsonIntegral_radial_eq_axis_zero (by omega) p hx0,
    khavinsonIntegral_axis_eq_slice_integral hn hp1 x 0]
  have hqn := ((div_pred_lt_conjugateExpReal_iff (by omega) hp1).mpr hpn).le
  refine mul_le_mul_of_nonneg_left ?_ (sliceConst_pos hn).le
  exact sliceIntegral_le_sliceIntegral hn (one_le_conjugateExpReal hp1)
    (norm_nonneg x) (mem_ball_zero_iff.mp hx) fun r hr ↦
      khavinsonAngularKernel_le_zero (by omega) hr ⟨norm_nonneg x, mem_ball_zero_iff.mp hx⟩ hqn γ

/-- Lower bound for $1 < p < n$: $\mathcal{K}_p(x; t) \le \mathcal{K}_p(x; \ell)$ for every
tangential unit vector $t$ and every $\ell \in \mathbb{S}^{n-1}$. -/
theorem khavinsonIntegral_tangential_le_of_lt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpn : p < (n : ℝ≥0∞)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) {t : EuclideanSpace ℝ (Fin n)}
    (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0)
    {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1) :
    khavinsonIntegral n p x t ≤ khavinsonIntegral n p x l := by
  obtain ⟨γ, hγ, hinner⟩ := exists_mem_Icc_zero_pi_inner_eq x hl
  rw [khavinsonIntegral_tangential_eq_axis_pi_div_two (by omega) p x ht horth,
    khavinsonIntegral_axis_eq_slice_integral hn hp1 x (Real.pi / 2),
    khavinsonIntegral_eq_slice_integral hn hp1 x hl hγ hinner]
  have hqn := ((div_pred_lt_conjugateExpReal_iff (by omega) hp1).mpr hpn).le
  refine mul_le_mul_of_nonneg_left ?_ (sliceConst_pos hn).le
  exact sliceIntegral_le_sliceIntegral hn (one_le_conjugateExpReal hp1)
    (norm_nonneg x) (mem_ball_zero_iff.mp hx) fun r hr ↦
      khavinsonAngularKernel_pi_div_two_le (by omega) hr
        ⟨norm_nonneg x, mem_ball_zero_iff.mp hx⟩ hqn γ

/-- Corollary 2.2(2) maximum: for $n \ge 3$, $x \in \mathbb{B}^n \setminus \{0\}$, and
$1 < p < n$, $\mathcal{K}_p(x; \cdot)$ attains its maximum on $\mathbb{S}^{n-1}$ at the radial
direction $n_x$. -/
theorem isGreatest_khavinsonIntegral_of_lt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpn : p < (n : ℝ≥0∞)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0) :
    IsGreatest (khavinsonIntegral n p x '' Metric.sphere 0 1)
      (khavinsonIntegral n p x (radialUnitVec x)) :=
  ⟨⟨radialUnitVec x, radialUnitVec_mem_sphere hx0, rfl⟩, by
    rintro _ ⟨l, hl, rfl⟩
    exact khavinsonIntegral_le_radial_of_lt hn hp1 hpn hx hx0 hl⟩

/-- Corollary 2.2(2) minimum: for $n \ge 3$, $x \in \mathbb{B}^n$, and $1 < p < n$,
$\mathcal{K}_p(x; \cdot)$ attains its minimum on $\mathbb{S}^{n-1}$ at every tangential unit
direction $t \perp x$. -/
theorem isLeast_khavinsonIntegral_of_lt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpn : p < (n : ℝ≥0∞)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) {t : EuclideanSpace ℝ (Fin n)}
    (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0) :
    IsLeast (khavinsonIntegral n p x '' Metric.sphere 0 1)
      (khavinsonIntegral n p x t) :=
  ⟨⟨t, ht, rfl⟩, by
    rintro _ ⟨l, hl, rfl⟩
    exact khavinsonIntegral_tangential_le_of_lt hn hp1 hpn hx ht horth hl⟩

/-- Upper bound for $n < p \le \infty$: $\mathcal{K}_p(x; \ell) \le \mathcal{K}_p(x; t)$ for
every tangential unit vector $t$ and every $\ell \in \mathbb{S}^{n-1}$. -/
theorem khavinsonIntegral_le_tangential_of_gt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hnp : (n : ℝ≥0∞) < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0)
    {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1) :
    khavinsonIntegral n p x l ≤ khavinsonIntegral n p x t := by
  have hp1 : 1 < p := lt_trans (by exact_mod_cast (by omega : 1 < n)) hnp
  obtain ⟨γ, hγ, hinner⟩ := exists_mem_Icc_zero_pi_inner_eq x hl
  rw [khavinsonIntegral_eq_slice_integral hn hp1 x hl hγ hinner,
    khavinsonIntegral_tangential_eq_axis_pi_div_two (by omega) p x ht horth,
    khavinsonIntegral_axis_eq_slice_integral hn hp1 x (Real.pi / 2)]
  have hqn := ((conjugateExpReal_lt_div_pred_iff (by omega) hp1).mpr hnp).le
  refine mul_le_mul_of_nonneg_left ?_ (sliceConst_pos hn).le
  exact sliceIntegral_le_sliceIntegral hn (one_le_conjugateExpReal hp1)
    (norm_nonneg x) (mem_ball_zero_iff.mp hx) fun r hr ↦
      khavinsonAngularKernel_le_pi_div_two (by omega) hr
        ⟨norm_nonneg x, mem_ball_zero_iff.mp hx⟩ (one_le_conjugateExpReal hp1) hqn γ

/-- Lower bound for $n < p \le \infty$: $\mathcal{K}_p(x; n_x) \le \mathcal{K}_p(x; \ell)$ for
every $\ell \in \mathbb{S}^{n-1}$. -/
theorem khavinsonIntegral_radial_le_of_gt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hnp : (n : ℝ≥0∞) < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (hx0 : x ≠ 0) {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1) :
    khavinsonIntegral n p x (radialUnitVec x) ≤ khavinsonIntegral n p x l := by
  have hp1 : 1 < p := lt_trans (by exact_mod_cast (by omega : 1 < n)) hnp
  obtain ⟨γ, hγ, hinner⟩ := exists_mem_Icc_zero_pi_inner_eq x hl
  rw [khavinsonIntegral_radial_eq_axis_zero (by omega) p hx0,
    khavinsonIntegral_axis_eq_slice_integral hn hp1 x 0,
    khavinsonIntegral_eq_slice_integral hn hp1 x hl hγ hinner]
  have hqn := ((conjugateExpReal_lt_div_pred_iff (by omega) hp1).mpr hnp).le
  refine mul_le_mul_of_nonneg_left ?_ (sliceConst_pos hn).le
  exact sliceIntegral_le_sliceIntegral hn (one_le_conjugateExpReal hp1)
    (norm_nonneg x) (mem_ball_zero_iff.mp hx) fun r hr ↦
      khavinsonAngularKernel_zero_le (by omega) hr
        ⟨norm_nonneg x, mem_ball_zero_iff.mp hx⟩ (one_le_conjugateExpReal hp1) hqn γ

/-- Corollary 2.2(3) maximum: for $n \ge 3$, $x \in \mathbb{B}^n$, and $n < p \le \infty$,
$\mathcal{K}_p(x; \cdot)$ attains its maximum on $\mathbb{S}^{n-1}$ at every tangential unit
direction $t \perp x$. -/
theorem isGreatest_khavinsonIntegral_of_gt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hnp : (n : ℝ≥0∞) < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0) :
    IsGreatest (khavinsonIntegral n p x '' Metric.sphere 0 1)
      (khavinsonIntegral n p x t) :=
  ⟨⟨t, ht, rfl⟩, by
    rintro _ ⟨l, hl, rfl⟩
    exact khavinsonIntegral_le_tangential_of_gt hn hnp hx ht horth hl⟩

/-- Corollary 2.2(3) minimum: for $n \ge 3$, $x \in \mathbb{B}^n \setminus \{0\}$, and
$n < p \le \infty$, $\mathcal{K}_p(x; \cdot)$ attains its minimum on $\mathbb{S}^{n-1}$ at the
radial direction $n_x$. -/
theorem isLeast_khavinsonIntegral_of_gt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hnp : (n : ℝ≥0∞) < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (hx0 : x ≠ 0) :
    IsLeast (khavinsonIntegral n p x '' Metric.sphere 0 1)
      (khavinsonIntegral n p x (radialUnitVec x)) :=
  ⟨⟨radialUnitVec x, radialUnitVec_mem_sphere hx0, rfl⟩, by
    rintro _ ⟨l, hl, rfl⟩
    exact khavinsonIntegral_radial_le_of_gt hn hnp hx hx0 hl⟩

end Papers.arxiv_2103_00638

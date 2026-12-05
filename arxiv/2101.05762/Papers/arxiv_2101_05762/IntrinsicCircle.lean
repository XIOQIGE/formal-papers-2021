module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yibo Ji, Alexey A. Tuzhilin,
   "Gromov-Hausdorff Distance Between Segment and Circle", arXiv:2101.05762 (v1),
   https://arxiv.org/abs/2101.05762. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorff.InducedLength
public import PaperLib.Topology.MetricSpace.Correspondence
public import TauCeti.Geometry.Sphere.Circle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2101_05762.HyperspaceAndGH
import TauCeti.Topology.Circle.AddCircle

/-!
# Intrinsic Euclidean Unit Circle and Segment Diameters

This module formalizes the intrinsic length-metric geometry of the Euclidean unit circle
$S^1 = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 = 1\}$ (`GromovHausdorff.WithInducedLength
(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)`), its isometric identification with the quotient
circle $\mathbb{R} / 2\pi\mathbb{Z}$ (`AddCircle (2 * Real.pi)`), its diameter $\pi$, its
antipodal involution, Gromov–Hausdorff distance transfer lemmas, and basic metric properties of
$[0, \lambda]$, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
from Yibo Ji and Alexey A. Tuzhilin, *Gromov–Hausdorff Distance Between Segment and Circle*
(`arXiv:2101.05762v1`).

## Main declarations

- `Papers.arxiv_2101_05762.instFactTwoPiPos`, `instNontrivialTwoPi`,
  `addCircleHomeomorphSphere1`, `dist_addCircle_coe_eq_min_of_abs_sub_le_two_pi`: identification
  of `AddCircle (2 * Real.pi)` with `TauCeti.Sphere1` and angular distance on $[-\pi, \pi]$.
- `ediam_addCircle_two_pi`, `diam_addCircle_two_pi`, `addCircleAntipodeIsometryEquiv`,
  `addCircleAntipodeHomeomorph`: diameter $\pi$ and antipodal involution on `AddCircle (2π)`.
- `instNonemptyIccZero`, `ediam_Icc_zero`, `diam_Icc_zero`: nonemptiness and diameter $\lambda$
  of the compact interval $[0, \lambda]$ for $\lambda \ge 0$.
- `inducedLengthEDist_sphere1_eq`, `inducedLengthDist_sphere1_eq`,
  `instFactInducedLengthEDistSphere1NeTop`, `withInducedLengthSphere1IsometryEquivAddCircle`:
  isometry between the intrinsic length metric on $S^1$ and `AddCircle (2 * Real.pi)`.
- `ediam_withInducedLength_sphere1`, `diam_withInducedLength_sphere1`,
  `sphere1AntipodeIsometryEquiv`, `sphere1AntipodeHomeomorph`: diameter $\pi$ and antipodal
  involution on the intrinsic unit circle realizing diameter $\pi$ at every point.
- `ghDist_withInducedLength_sphere1_right`, `ghDist_withInducedLength_sphere1_left`,
  `correspondenceEGHDist_withInducedLength_sphere1_right`,
  `correspondenceEGHDist_withInducedLength_sphere1_left`: Gromov–Hausdorff distance transfer
  replacing the intrinsic Euclidean unit circle by `AddCircle (2 * Real.pi)`.

## Source correspondence

In `JiTuzhilin.tex` (`arXiv:2101.05762v1`, inside
`Papers.arxiv_2101_05762`):
- Intrinsic Euclidean unit circle $S^1 = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 = 1\}$, diameter
  $\pi$, antipodal involution, and segment $[0, \lambda]$ (lines 437--442, 605--608, 787):
  `addCircleHomeomorphSphere1`, `inducedLengthEDist_sphere1_eq`,
  `withInducedLengthSphere1IsometryEquivAddCircle`, `diam_addCircle_two_pi`,
  `diam_withInducedLength_sphere1`, `addCircleAntipodeIsometryEquiv`,
  `sphere1AntipodeIsometryEquiv`, `diam_Icc_zero`,
  `dist_addCircle_coe_eq_min_of_abs_sub_le_two_pi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05762

open GromovHausdorff Metric Set
open scoped ENNReal NNReal Topology

/-! ### Quotient Circle $\mathbb{R} / 2\pi\mathbb{Z}$, Antipodal Involution, and $[0, \lambda]$ -/

section AddCircleAndSegment

/-- Positivity of the period $2\pi$ for `AddCircle (2 * Real.pi)`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Nontriviality of `AddCircle (2 * Real.pi)`, witnessed by $0$ and the half-period $\pi$. -/
scoped instance instNontrivialTwoPi : Nontrivial (AddCircle (2 * Real.pi)) :=
  ⟨⟨(2 * Real.pi / 2 : ℝ), 0, AddCircle.coe_half_period_ne_zero Real.two_pi_pos.ne'⟩⟩

/-- Canonical homeomorphism from `AddCircle (2 * Real.pi)` onto the Euclidean unit circle
`TauCeti.Sphere1` in $\mathbb{R}^2$. -/
noncomputable def addCircleHomeomorphSphere1 : AddCircle (2 * Real.pi) ≃ₜ TauCeti.Sphere1 :=
  (AddCircle.homeomorphCircle Real.two_pi_pos.ne').trans
    TauCeti.EuclideanSpace.sphereIsometryEquivCircle.symm.toHomeomorph

/-- Equational unfolding of `addCircleHomeomorphSphere1`. -/
theorem addCircleHomeomorphSphere1_def :
    addCircleHomeomorphSphere1 =
      (AddCircle.homeomorphCircle Real.two_pi_pos.ne').trans
        TauCeti.EuclideanSpace.sphereIsometryEquivCircle.symm.toHomeomorph := by rfl

/-- Evaluation of `addCircleHomeomorphSphere1`. -/
@[simp, grind =]
theorem addCircleHomeomorphSphere1_apply (u : AddCircle (2 * Real.pi)) :
    addCircleHomeomorphSphere1 u =
      TauCeti.EuclideanSpace.sphereIsometryEquivCircle.symm (AddCircle.toCircle u) := by
  rw [addCircleHomeomorphSphere1_def, Homeomorph.trans_apply, AddCircle.homeomorphCircle_apply]
  rfl

/-- Evaluation of `addCircleHomeomorphSphere1.symm`. -/
@[simp, grind =]
theorem addCircleHomeomorphSphere1_symm_apply (x : TauCeti.Sphere1) :
    addCircleHomeomorphSphere1.symm x =
      (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm
        (TauCeti.EuclideanSpace.sphereIsometryEquivCircle x) := by rfl

/-- Evaluation of `AddCircle.toCircle` on `(θ : AddCircle (2 * Real.pi))` gives `Circle.exp θ`. -/
@[scoped simp]
theorem toCircle_two_pi_coe (θ : ℝ) :
    AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) = Circle.exp θ := by
  rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]

/-- Involutive antipodal isometry $x \mapsto x + \pi$ on `AddCircle (2 * Real.pi)`. -/
noncomputable def addCircleAntipodeIsometryEquiv :
    AddCircle (2 * Real.pi) ≃ᵢ AddCircle (2 * Real.pi) where
  toFun x := x + (Real.pi : AddCircle (2 * Real.pi))
  invFun x := x + (Real.pi : AddCircle (2 * Real.pi))
  left_inv x := by
    dsimp only; rw [add_assoc, ← QuotientAddGroup.mk_add, ← two_mul]; simp
  right_inv x := by
    dsimp only; rw [add_assoc, ← QuotientAddGroup.mk_add, ← two_mul]; simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ dist_add_right x y _

/-- Equational unfolding of `addCircleAntipodeIsometryEquiv`. -/
theorem addCircleAntipodeIsometryEquiv_def (x : AddCircle (2 * Real.pi)) :
    addCircleAntipodeIsometryEquiv x = x + (Real.pi : AddCircle (2 * Real.pi)) := by rfl

/-- Evaluation of `addCircleAntipodeIsometryEquiv`. -/
@[simp, grind =]
theorem addCircleAntipodeIsometryEquiv_apply (x : AddCircle (2 * Real.pi)) :
    addCircleAntipodeIsometryEquiv x = x + (Real.pi : AddCircle (2 * Real.pi)) := by rfl

/-- Symmetry self-duality of `addCircleAntipodeIsometryEquiv`. -/
@[simp]
theorem addCircleAntipodeIsometryEquiv_symm :
    addCircleAntipodeIsometryEquiv.symm = addCircleAntipodeIsometryEquiv := by rfl

/-- Evaluation of `addCircleAntipodeIsometryEquiv.symm`. -/
theorem addCircleAntipodeIsometryEquiv_symm_apply (x : AddCircle (2 * Real.pi)) :
    addCircleAntipodeIsometryEquiv.symm x = x + (Real.pi : AddCircle (2 * Real.pi)) := by rfl

/-- Antipodal homeomorphism $x \mapsto x + \pi$ on `AddCircle (2 * Real.pi)`. -/
noncomputable def addCircleAntipodeHomeomorph :
    AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi) :=
  addCircleAntipodeIsometryEquiv.toHomeomorph

/-- Equational unfolding of `addCircleAntipodeHomeomorph`. -/
theorem addCircleAntipodeHomeomorph_def :
    addCircleAntipodeHomeomorph = addCircleAntipodeIsometryEquiv.toHomeomorph := by rfl

/-- Evaluation of `addCircleAntipodeHomeomorph`. -/
@[simp, grind =]
theorem addCircleAntipodeHomeomorph_apply (x : AddCircle (2 * Real.pi)) :
    addCircleAntipodeHomeomorph x = x + (Real.pi : AddCircle (2 * Real.pi)) := by rfl

/-- Symmetry self-duality of `addCircleAntipodeHomeomorph`. -/
@[simp]
theorem addCircleAntipodeHomeomorph_symm :
    addCircleAntipodeHomeomorph.symm = addCircleAntipodeHomeomorph := by rfl

/-- Evaluation of `addCircleAntipodeHomeomorph.symm`. -/
theorem addCircleAntipodeHomeomorph_symm_apply (x : AddCircle (2 * Real.pi)) :
    addCircleAntipodeHomeomorph.symm x = x + (Real.pi : AddCircle (2 * Real.pi)) := by rfl

/-- `addCircleAntipodeIsometryEquiv` is an involution ($x + \pi + \pi = x$). -/
theorem involutive_addCircleAntipodeIsometryEquiv :
    Function.Involutive addCircleAntipodeIsometryEquiv :=
  addCircleAntipodeIsometryEquiv.left_inv

/-- `addCircleAntipodeHomeomorph` is an involution. -/
theorem involutive_addCircleAntipodeHomeomorph :
    Function.Involutive addCircleAntipodeHomeomorph :=
  addCircleAntipodeIsometryEquiv.left_inv

/-- Shifting $x \in \mathrm{AddCircle}(2\pi)$ by $b \in [0, \pi]$ moves it by distance $b$. -/
theorem dist_addCircle_add_coe_of_mem_Icc {b : ℝ} (hb0 : 0 ≤ b) (hbπ : b ≤ Real.pi)
    (x : AddCircle (2 * Real.pi)) :
    dist (x + (b : AddCircle (2 * Real.pi))) x = b := by
  rw [dist_eq_norm, add_sub_cancel_left,
    (AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').mpr, abs_of_nonneg hb0]
  rw [abs_of_nonneg hb0, abs_of_pos Real.two_pi_pos]; linarith

/-- Every point of `AddCircle (2 * Real.pi)` lies at distance $\pi$ from its antipode. -/
theorem dist_addCircleAntipodeIsometryEquiv_self (x : AddCircle (2 * Real.pi)) :
    dist (addCircleAntipodeIsometryEquiv x) x = Real.pi :=
  dist_addCircle_add_coe_of_mem_Icc Real.pi_nonneg le_rfl x

/-- Every point of `AddCircle (2 * Real.pi)` lies at distance $\pi$ from its antipode under
`addCircleAntipodeHomeomorph`. -/
theorem dist_addCircleAntipodeHomeomorph_self (x : AddCircle (2 * Real.pi)) :
    dist (addCircleAntipodeHomeomorph x) x = Real.pi :=
  dist_addCircleAntipodeIsometryEquiv_self x

/-- `addCircleHomeomorphSphere1` intertwines `addCircleAntipodeIsometryEquiv` with negation. -/
theorem addCircleHomeomorphSphere1_antipode (u : AddCircle (2 * Real.pi)) :
    addCircleHomeomorphSphere1 (addCircleAntipodeIsometryEquiv u) =
      -(addCircleHomeomorphSphere1 u) := by
  apply TauCeti.EuclideanSpace.sphereIsometryEquivCircle.injective
  have hpi : (Real.pi : AddCircle (2 * Real.pi)) = ((2 * Real.pi / 2 : ℝ) : AddCircle _) := by
    congr 1; ring
  rw [TauCeti.EuclideanSpace.sphereIsometryEquivCircle_neg, addCircleHomeomorphSphere1_apply,
    addCircleHomeomorphSphere1_apply, IsometryEquiv.apply_symm_apply,
    IsometryEquiv.apply_symm_apply, addCircleAntipodeIsometryEquiv_apply, AddCircle.toCircle_add,
    hpi, AddCircle.toCircle_half_period Real.two_pi_pos.ne', mul_neg_one]

/-- `addCircleHomeomorphSphere1.symm` intertwines negation with `addCircleAntipodeIsometryEquiv`.
-/
theorem addCircleHomeomorphSphere1_symm_neg (x : TauCeti.Sphere1) :
    addCircleHomeomorphSphere1.symm (-x) =
      addCircleAntipodeIsometryEquiv (addCircleHomeomorphSphere1.symm x) := by
  apply addCircleHomeomorphSphere1.injective
  rw [Homeomorph.apply_symm_apply, addCircleHomeomorphSphere1_antipode,
    Homeomorph.apply_symm_apply]

/-- For real angles $\varphi_1, \varphi_2$ with $|\varphi_1 - \varphi_2| \le 2\pi$, the quotient
distance in `AddCircle (2 * Real.pi)` equals
$\min(|\varphi_1 - \varphi_2|, 2\pi - |\varphi_1 - \varphi_2|)$. -/
theorem dist_addCircle_coe_eq_min_of_abs_sub_le_two_pi {φ₁ φ₂ : ℝ}
    (h : |φ₁ - φ₂| ≤ 2 * Real.pi) :
    dist (φ₁ : AddCircle (2 * Real.pi)) (φ₂ : AddCircle (2 * Real.pi)) =
      min |φ₁ - φ₂| (2 * Real.pi - |φ₁ - φ₂|) := by
  set d := |φ₁ - φ₂|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hnorm_eq : dist (φ₁ : AddCircle (2 * Real.pi)) (φ₂ : AddCircle (2 * Real.pi)) =
      ‖(d : AddCircle (2 * Real.pi))‖ := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    rcases le_total 0 (φ₁ - φ₂) with hpos | hneg
    · simp only [d, abs_of_nonneg hpos]
    · simp only [d, abs_of_nonpos hneg, QuotientAddGroup.mk_neg, norm_neg]
  rw [hnorm_eq]
  rcases le_or_gt d Real.pi with hle | hgt
  · have hnorm : ‖(d : AddCircle (2 * Real.pi))‖ = d := by
      rw [(AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').mpr, abs_of_nonneg hd0]
      rw [abs_of_nonneg hd0, abs_of_pos Real.two_pi_pos]; linarith
    rw [hnorm, min_eq_left (by linarith)]
  · set y := 2 * Real.pi - d
    have hy0 : 0 ≤ y := by linarith
    have hd_coe : (d : AddCircle (2 * Real.pi)) = -(y : AddCircle (2 * Real.pi)) := by
      rw [show d = 2 * Real.pi - y by ring, QuotientAddGroup.mk_sub,
        AddCircle.coe_period, zero_sub]
    have hnorm : ‖(y : AddCircle (2 * Real.pi))‖ = y := by
      rw [(AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').mpr, abs_of_nonneg hy0]
      rw [abs_of_nonneg hy0, abs_of_pos Real.two_pi_pos]; linarith
    rw [hd_coe, norm_neg, hnorm, min_eq_right (by linarith)]

/-- The extended diameter of `AddCircle (2 * Real.pi)` equals $\pi$. -/
theorem ediam_addCircle_two_pi :
    Metric.ediam (Set.univ : Set (AddCircle (2 * Real.pi))) = ENNReal.ofReal Real.pi := by
  refine le_antisymm (Metric.ediam_le fun x _ y _ ↦ ?_) ?_
  · rw [edist_dist, dist_eq_norm]
    have hle := AddCircle.norm_le_half_period (2 * Real.pi) Real.two_pi_pos.ne' (x := x - y)
    rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero] at hle
    exact ENNReal.ofReal_le_ofReal hle
  · have h0 : ENNReal.ofReal Real.pi =
        edist (addCircleAntipodeIsometryEquiv 0) (0 : AddCircle (2 * Real.pi)) := by
      rw [edist_dist, dist_addCircleAntipodeIsometryEquiv_self]
    rw [h0]
    exact Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)

/-- The metric diameter of `AddCircle (2 * Real.pi)` equals $\pi$. -/
@[scoped simp]
theorem diam_addCircle_two_pi :
    Metric.diam (Set.univ : Set (AddCircle (2 * Real.pi))) = Real.pi := by
  rw [Metric.diam, ediam_addCircle_two_pi, ENNReal.toReal_ofReal Real.pi_nonneg]

/-- For $\lambda \ge 0$, the compact segment $[0, \lambda]$ is nonempty. -/
scoped instance instNonemptyIccZero {l : ℝ} [hl : Fact (0 ≤ l)] :
    Nonempty (Set.Icc (0 : ℝ) l) := ⟨⟨0, le_rfl, hl.out⟩⟩

/-- For $\lambda \ge 0$, the extended diameter of $[0, \lambda]$ equals $\lambda$. -/
theorem ediam_Icc_zero {l : ℝ} (hl : 0 ≤ l) :
    Metric.ediam (Set.univ : Set (Set.Icc (0 : ℝ) l)) = ENNReal.ofReal l := by
  refine le_antisymm (Metric.ediam_le fun x _ y _ ↦ ?_) ?_
  · rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal
      (abs_le.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩)
  · let p₀ : Set.Icc (0 : ℝ) l := ⟨0, le_rfl, hl⟩
    let p₁ : Set.Icc (0 : ℝ) l := ⟨l, hl, le_rfl⟩
    have hed : ENNReal.ofReal l = edist p₁ p₀ := by
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hl]
    exact hed ▸ Metric.edist_le_ediam_of_mem trivial trivial

/-- For $\lambda \ge 0$, the metric diameter of $[0, \lambda]$ equals $\lambda$. -/
theorem diam_Icc_zero {l : ℝ} (hl : 0 ≤ l) :
    Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) l)) = l := by
  rw [Metric.diam, ediam_Icc_zero hl, ENNReal.toReal_ofReal hl]

end AddCircleAndSegment

/-! ### Intrinsic Length Metric on $S^1$ and Gromov–Hausdorff Transfer -/

section IntrinsicCircle

private lemma exists_lift_eq_and_abs_eq_norm (w : AddCircle (2 * Real.pi)) :
    ∃ s : ℝ, (s : AddCircle (2 * Real.pi)) = w ∧ |s| = ‖w‖ := by
  induction w using QuotientAddGroup.induction_on with | H δ =>
  refine ⟨δ - round ((2 * Real.pi)⁻¹ * δ) * (2 * Real.pi), ?_,
    (AddCircle.norm_eq (2 * Real.pi)).symm⟩
  rw [QuotientAddGroup.mk_sub, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul,
    AddCircle.coe_period, smul_zero, sub_zero]

private lemma lipschitzWith_one_exp_mul_I :
    LipschitzWith 1 (fun θ : ℝ ↦ Complex.exp (↑θ * Complex.I)) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul, Complex.dist_eq, Real.dist_eq]
  have hfactor : Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I) =
      Complex.exp (↑b * Complex.I) * (Complex.exp (Complex.I * ↑(a - b)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; push_cast; ring_nf
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

private lemma chord_ge_one_sub_mul_dist {ε : ℝ} (hε : 0 < ε)
    {w₁ w₂ : AddCircle (2 * Real.pi)}
    (hd : dist w₁ w₂ ≤ min 1 (Real.sqrt (24 * ε))) :
    (1 - ε) * dist w₁ w₂ ≤ dist (AddCircle.toCircle w₁ : ℂ) (AddCircle.toCircle w₂ : ℂ) := by
  obtain ⟨r, hr_coe, hr_abs⟩ := exists_lift_eq_and_abs_eq_norm (w₁ - w₂)
  have hd_eq : dist w₁ w₂ = |r| := by rw [dist_eq_norm, hr_abs]
  have hw₁ : w₁ = (r : AddCircle (2 * Real.pi)) + w₂ := by rw [hr_coe, sub_add_cancel]
  have hchord : dist (AddCircle.toCircle w₁ : ℂ) (AddCircle.toCircle w₂ : ℂ) =
      2 * |Real.sin (|r| / 2)| := by
    rw [hw₁, AddCircle.toCircle_add, toCircle_two_pi_coe, Complex.dist_eq,
      Circle.coe_mul, Circle.coe_exp]
    have hfac : Complex.exp (↑r * Complex.I) * (AddCircle.toCircle w₂ : ℂ) -
        (AddCircle.toCircle w₂ : ℂ) =
        (Complex.exp (Complex.I * ↑r) - 1) * (AddCircle.toCircle w₂ : ℂ) := by ring_nf
    rw [hfac, norm_mul, Circle.norm_coe, mul_one, Complex.norm_exp_I_mul_ofReal_sub_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    rcases le_total 0 r with hr0 | hr0
    · rw [abs_of_nonneg hr0]
    · rw [abs_of_nonpos hr0, neg_div, Real.sin_neg, abs_neg]
  rw [hchord, hd_eq]
  set d := |r|
  have hd0 : 0 ≤ d := abs_nonneg r
  rcases hd0.eq_or_lt with hd_zero | hd_pos
  · rw [← hd_zero, mul_zero, zero_div, Real.sin_zero, abs_zero, mul_zero]
  · have hd1 : d ≤ 1 := (hd_eq ▸ hd).trans (min_le_left _ _)
    have hdsqrt : d ≤ Real.sqrt (24 * ε) := (hd_eq ▸ hd).trans (min_le_right _ _)
    have hsin_gt := Real.sin_gt_sub_cube (half_pos hd_pos)
    have hd_sq_one : d ^ 2 ≤ 1 := by nlinarith
    have hd_cube_le_d : d ^ 3 ≤ d := by
      have := mul_le_mul_of_nonneg_right hd_sq_one hd0
      linarith [show d ^ 3 = d ^ 2 * d by ring]
    have hsub_pos : 0 < d / 2 - (d / 2) ^ 3 / 6 := by
      linarith [show (d / 2) ^ 3 / 6 = d ^ 3 / 48 by ring]
    have hd_sq : d ^ 2 ≤ 24 * ε :=
      (pow_le_pow_left₀ hd0 hdsqrt 2).trans_eq (Real.sq_sqrt (by positivity))
    have hd_cube : d ^ 3 ≤ 24 * ε * d :=
      (show d ^ 3 = d ^ 2 * d by ring) ▸ mul_le_mul_of_nonneg_right hd_sq hd0
    rw [abs_of_pos (hsub_pos.trans hsin_gt)]
    linarith [show 2 * (d / 2 - (d / 2) ^ 3 / 6) = d - d ^ 3 / 24 by ring]

private lemma dist_le_sum_range {X : Type*} [PseudoMetricSpace X] (f : ℕ → X) :
    ∀ N : ℕ, dist (f 0) (f N) ≤ ∑ i ∈ Finset.range N, dist (f (i + 1)) (f i)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ, dist_comm (f (N + 1)) (f N)]
      refine (dist_triangle (f 0) (f N) (f (N + 1))).trans ?_
      gcongr; exact dist_le_sum_range f N

private lemma inducedLengthEDist_complex_sphere_eq (u v : AddCircle (2 * Real.pi)) :
    inducedLengthEDist (Metric.sphere (0 : ℂ) 1)
      ⟨(AddCircle.toCircle u : ℂ), (AddCircle.toCircle u).2⟩
      ⟨(AddCircle.toCircle v : ℂ), (AddCircle.toCircle v).2⟩ = edist u v := by
  refine le_antisymm ?_ ?_
  · induction u using QuotientAddGroup.induction_on with | H θ₀ =>
    obtain ⟨s, hs_coe, hs_abs⟩ :=
      exists_lift_eq_and_abs_eq_norm (v - (θ₀ : AddCircle (2 * Real.pi)))
    have hv_eq : v = ((θ₀ + s : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [QuotientAddGroup.mk_add, hs_coe, add_sub_cancel]
    let f : ℝ → ℂ := fun θ ↦ Complex.exp (↑θ * Complex.I)
    have hf_maps : MapsTo f Set.univ (Metric.sphere (0 : ℂ) 1) := fun θ _ ↦
      mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)
    have hf_lip : LipschitzOnWith 1 f Set.univ := lipschitzWith_one_exp_mul_I.lipschitzOnWith
    have hx : (⟨f θ₀, hf_maps (mem_univ θ₀)⟩ : Metric.sphere (0 : ℂ) 1) =
        ⟨(AddCircle.toCircle (θ₀ : AddCircle (2 * Real.pi)) : ℂ),
          (AddCircle.toCircle (θ₀ : AddCircle (2 * Real.pi))).2⟩ := by ext; simp [f]
    have hy : (⟨f (θ₀ + s), hf_maps (mem_univ (θ₀ + s))⟩ : Metric.sphere (0 : ℂ) 1) =
        ⟨(AddCircle.toCircle v : ℂ), (AddCircle.toCircle v).2⟩ := by
      ext; rw [hv_eq, toCircle_two_pi_coe, Circle.coe_exp]
    have hle := inducedLengthEDist_le_mul_of_lipschitzOn hf_maps hf_lip
      ⟨θ₀, mem_univ θ₀⟩ ⟨θ₀ + s, mem_univ (θ₀ + s)⟩
    rw [hx, hy, ENNReal.coe_one, one_mul,
      inducedLengthEDist_eq_edist_of_segment_subset (subset_univ _), edist_dist,
      Subtype.dist_eq, Real.dist_eq] at hle
    change _ ≤ ENNReal.ofReal |θ₀ - (θ₀ + s)| at hle
    have hed : edist (θ₀ : AddCircle (2 * Real.pi)) v = ENNReal.ofReal |s| := by
      rw [edist_comm, edist_dist, dist_eq_norm, hs_abs]
    rwa [sub_add_cancel_left, abs_neg, ← hed] at hle
  · rw [inducedLengthEDist_def]
    refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hm ↦ ?_
    by_cases htop : eVariationOn γ (Icc 0 1) = ⊤
    · rw [htop]; exact le_top
    · rw [edist_dist, ← ENNReal.ofReal_toReal htop]
      refine ENNReal.ofReal_le_ofReal ?_
      set V := (eVariationOn γ (Icc 0 1)).toReal
      by_contra hlt
      push Not at hlt
      have hd_pos : 0 < dist u v := ENNReal.toReal_nonneg.trans_lt hlt
      set ε := min (1 / 2) ((dist u v - V) / (2 * dist u v))
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
      have hε_mul : ε * dist u v < dist u v - V := by
        have hle := mul_le_mul_of_nonneg_right (min_le_right (1 / 2)
          ((dist u v - V) / (2 * dist u v))) hd_pos.le
        rw [show (dist u v - V) / (2 * dist u v) * dist u v = (dist u v - V) / 2 by
          field_simp [hd_pos.ne']] at hle
        linarith
      let γC : Icc (0 : ℝ) 1 → Circle := fun t ↦ ⟨γ t.1, hm t.2⟩
      have hγC_cont : Continuous γC := (hγ.continuousOn.comp_continuous
        continuous_subtype_val Subtype.prop).subtype_mk fun t ↦ hm t.2
      let σ : Icc (0 : ℝ) 1 → AddCircle (2 * Real.pi) :=
        fun t ↦ (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm (γC t)
      have hσ_uc : UniformContinuous σ := CompactSpace.uniformContinuous_of_continuous
        ((AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm.continuous.comp hγC_cont)
      obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.mp hσ_uc _
        (lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity : 0 < 24 * ε)))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
      let N : ℕ := n + 1
      have hN_pos : (0 : ℝ) < N := by positivity
      let p : ℕ → ℝ := fun i ↦ (i : ℝ) / N
      have hp_mem : ∀ i ≤ N, p i ∈ Icc (0 : ℝ) 1 := fun i hi ↦
        ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hi)⟩
      have hp_mono : MonotoneOn p (Iic N) := fun i _ j _ hij ↦
        div_le_div_of_nonneg_right (by exact_mod_cast hij) hN_pos.le
      let q : ℕ → AddCircle (2 * Real.pi) :=
        fun i ↦ if h : i ≤ N then σ ⟨p i, hp_mem i h⟩ else v
      have hq0 : q 0 = u := by
        simp only [q, Nat.zero_le, ↓reduceDIte, σ]
        rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply]
        ext; simpa [γC, p] using hγ.source
      have hqN : q N = v := by
        simp only [q, le_rfl, ↓reduceDIte, σ]
        rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply]
        ext; simpa [γC, p, div_self hN_pos.ne'] using hγ.target
      have hstep : ∀ i ∈ Finset.range N,
          (1 - ε) * dist (q (i + 1)) (q i) ≤ dist (γ (p (i + 1))) (γ (p i)) := by
        intro i hi
        have hiN : i + 1 ≤ N := Finset.mem_range.mp hi
        have hiN' : i ≤ N := Nat.le_of_succ_le hiN
        simp only [q, hiN, hiN', ↓reduceDIte]
        have hmesh :
            dist (⟨p (i + 1), hp_mem (i + 1) hiN⟩ : Icc (0 : ℝ) 1) ⟨p i, hp_mem i hiN'⟩ < η := by
          rw [Subtype.dist_eq, Real.dist_eq, show p (i + 1) - p i = 1 / (N : ℝ) by
            dsimp only [p]; push_cast; ring, abs_of_pos (one_div_pos.mpr hN_pos)]
          simpa only [N, Nat.cast_add, Nat.cast_one] using hn
        have htoCircle : ∀ t : Icc (0 : ℝ) 1, (AddCircle.toCircle (σ t) : ℂ) = γ t.1 := fun t ↦ by
          have := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').apply_symm_apply (γC t)
          rw [AddCircle.homeomorphCircle_apply] at this
          exact congrArg Subtype.val this
        simpa only [htoCircle] using chord_ge_one_sub_mul_dist hε_pos (huc hmesh).le
      have hsum_edist : ENNReal.ofReal (∑ i ∈ Finset.range N, dist (γ (p (i + 1))) (γ (p i))) ≤
          eVariationOn γ (Icc 0 1) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
        simpa only [edist_dist] using
          eVariationOn.sum_le_of_monotoneOn_Iic (f := γ) hp_mono hp_mem
      have hsum_le_V : ∑ i ∈ Finset.range N, dist (γ (p (i + 1))) (γ (p i)) ≤ V := by
        have hnn : 0 ≤ ∑ i ∈ Finset.range N, dist (γ (p (i + 1))) (γ (p i)) :=
          Finset.sum_nonneg fun _ _ ↦ dist_nonneg
        simpa only [V, ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono htop hsum_edist
      have h1ε : 0 ≤ 1 - ε := by linarith [min_le_left (1 / 2) ((dist u v - V) / (2 * dist u v))]
      have htele : (1 - ε) * dist u v ≤ V := calc
        (1 - ε) * dist u v = (1 - ε) * dist (q 0) (q N) := by rw [hq0, hqN]
        _ ≤ (1 - ε) * ∑ i ∈ Finset.range N, dist (q (i + 1)) (q i) :=
            mul_le_mul_of_nonneg_left (dist_le_sum_range q N) h1ε
        _ = ∑ i ∈ Finset.range N, (1 - ε) * dist (q (i + 1)) (q i) := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ Finset.range N, dist (γ (p (i + 1))) (γ (p i)) := Finset.sum_le_sum hstep
        _ ≤ V := hsum_le_V
      linarith

/-- Under `addCircleHomeomorphSphere1`, the intrinsic extended length distance on the Euclidean
unit circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` agrees with `edist` on
`AddCircle (2 * Real.pi)`. -/
theorem inducedLengthEDist_sphere1_eq (u v : AddCircle (2 * Real.pi)) :
    inducedLengthEDist (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (addCircleHomeomorphSphere1 u) (addCircleHomeomorphSphere1 v) = edist u v := by
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hL_maps :
      MapsTo L (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (Metric.sphere (0 : ℂ) 1) :=
    fun _ hx ↦ mem_sphere_zero_iff_norm.mpr
      ((L.norm_map _).trans (mem_sphere_zero_iff_norm.mp hx))
  have hL_symm_maps :
      MapsTo L.symm (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    fun _ hz ↦ mem_sphere_zero_iff_norm.mpr
      ((L.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp hz))
  let z (w : AddCircle (2 * Real.pi)) : Metric.sphere (0 : ℂ) 1 :=
    ⟨(AddCircle.toCircle w : ℂ), (AddCircle.toCircle w).2⟩
  have hz_eq (w : AddCircle (2 * Real.pi)) :
      (⟨L (addCircleHomeomorphSphere1 w).1,
        hL_maps (addCircleHomeomorphSphere1 w).2⟩ : Metric.sphere (0 : ℂ) 1) = z w :=
    Subtype.ext <| by
      change L (addCircleHomeomorphSphere1 w).1 = (AddCircle.toCircle w : ℂ)
      rw [addCircleHomeomorphSphere1_apply,
        TauCeti.EuclideanSpace.coe_sphereIsometryEquivCircle_symm_apply]
      exact L.apply_symm_apply _
  have hx_eq (w : AddCircle (2 * Real.pi)) :
      (⟨L.symm (z w).1, hL_symm_maps (z w).2⟩ : TauCeti.Sphere1) =
        addCircleHomeomorphSphere1 w :=
    Subtype.ext <| by
      change L.symm (AddCircle.toCircle w : ℂ) = (addCircleHomeomorphSphere1 w).1
      rw [addCircleHomeomorphSphere1_apply,
        TauCeti.EuclideanSpace.coe_sphereIsometryEquivCircle_symm_apply]
      rfl
  have hle1 : inducedLengthEDist (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (addCircleHomeomorphSphere1 u) (addCircleHomeomorphSphere1 v) ≤
      inducedLengthEDist (Metric.sphere (0 : ℂ) 1) (z u) (z v) := by
    simpa only [hx_eq u, hx_eq v, ENNReal.coe_one, one_mul] using
      inducedLengthEDist_le_mul_of_lipschitzOn hL_symm_maps
        L.symm.isometry.lipschitzWith.lipschitzOnWith (z u) (z v)
  have hle2 : inducedLengthEDist (Metric.sphere (0 : ℂ) 1) (z u) (z v) ≤
      inducedLengthEDist (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (addCircleHomeomorphSphere1 u) (addCircleHomeomorphSphere1 v) := by
    simpa only [hz_eq u, hz_eq v, ENNReal.coe_one, one_mul] using
      inducedLengthEDist_le_mul_of_lipschitzOn hL_maps
        L.isometry.lipschitzWith.lipschitzOnWith
        (addCircleHomeomorphSphere1 u) (addCircleHomeomorphSphere1 v)
  exact (le_antisymm hle1 hle2).trans (inducedLengthEDist_complex_sphere_eq u v)

/-- Real-valued form of `inducedLengthEDist_sphere1_eq`. -/
theorem inducedLengthDist_sphere1_eq (u v : AddCircle (2 * Real.pi)) :
    inducedLengthDist (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (addCircleHomeomorphSphere1 u) (addCircleHomeomorphSphere1 v) = dist u v := by
  rw [inducedLengthDist_def, inducedLengthEDist_sphere1_eq, dist_edist]

/-- Finiteness of `GromovHausdorff.inducedLengthEDist` on the Euclidean unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
scoped instance instFactInducedLengthEDistSphere1NeTop :
    Fact (∀ x y : TauCeti.Sphere1,
      inducedLengthEDist (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) x y ≠ ⊤) :=
  ⟨fun x y ↦ by
    rw [← addCircleHomeomorphSphere1.apply_symm_apply x,
      ← addCircleHomeomorphSphere1.apply_symm_apply y, inducedLengthEDist_sphere1_eq]
    exact edist_ne_top _ _⟩

/-- Isometric equivalence between the Euclidean unit circle in $\mathbb{R}^2$ endowed with its
intrinsic length metric and `AddCircle (2 * Real.pi)`. -/
noncomputable def withInducedLengthSphere1IsometryEquivAddCircle :
    WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ᵢ
      AddCircle (2 * Real.pi) where
  toFun x := addCircleHomeomorphSphere1.symm
    (WithInducedLength.toSubtype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) x)
  invFun u := WithInducedLength.ofSubtype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (addCircleHomeomorphSphere1 u)
  left_inv x := by
    dsimp only; rw [Homeomorph.apply_symm_apply, WithInducedLength.ofSubtype_toSubtype]
  right_inv u := by
    dsimp only; rw [WithInducedLength.toSubtype_ofSubtype, Homeomorph.symm_apply_apply]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [WithInducedLength.dist_eq, ← inducedLengthDist_sphere1_eq]
    simp only [addCircleHomeomorphSphere1.apply_symm_apply]

/-- Equational unfolding of `withInducedLengthSphere1IsometryEquivAddCircle`. -/
theorem withInducedLengthSphere1IsometryEquivAddCircle_def
    (x : WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    withInducedLengthSphere1IsometryEquivAddCircle x =
      addCircleHomeomorphSphere1.symm
        (WithInducedLength.toSubtype
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) x) := by rfl

/-- Forward evaluation of `withInducedLengthSphere1IsometryEquivAddCircle`. -/
@[simp, grind =]
theorem withInducedLengthSphere1IsometryEquivAddCircle_apply
    (x : WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    withInducedLengthSphere1IsometryEquivAddCircle x =
      addCircleHomeomorphSphere1.symm
        (WithInducedLength.toSubtype
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) x) := by rfl

/-- Inverse evaluation of `withInducedLengthSphere1IsometryEquivAddCircle`. -/
@[simp, grind =]
theorem withInducedLengthSphere1IsometryEquivAddCircle_symm_apply
    (u : AddCircle (2 * Real.pi)) :
    withInducedLengthSphere1IsometryEquivAddCircle.symm u =
      WithInducedLength.ofSubtype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (addCircleHomeomorphSphere1 u) := by rfl

/-- The intrinsic Euclidean unit circle is nonempty. -/
scoped instance instNonemptyWithInducedLengthSphere1 :
    Nonempty (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  ⟨withInducedLengthSphere1IsometryEquivAddCircle.symm 0⟩

/-- The intrinsic Euclidean unit circle is nontrivial. -/
scoped instance instNontrivialWithInducedLengthSphere1 :
    Nontrivial (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  withInducedLengthSphere1IsometryEquivAddCircle.symm.injective.nontrivial

/-- The intrinsic Euclidean unit circle is compact. -/
scoped instance instCompactSpaceWithInducedLengthSphere1 :
    CompactSpace (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  withInducedLengthSphere1IsometryEquivAddCircle.symm.toHomeomorph.compactSpace

/-- The intrinsic Euclidean unit circle is connected. -/
scoped instance instConnectedSpaceWithInducedLengthSphere1 :
    ConnectedSpace (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  withInducedLengthSphere1IsometryEquivAddCircle.symm.surjective.connectedSpace
    withInducedLengthSphere1IsometryEquivAddCircle.symm.continuous

/-- The extended diameter of the intrinsic Euclidean unit circle equals $\pi$. -/
theorem ediam_withInducedLength_sphere1 :
    Metric.ediam
        (Set.univ : Set (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) =
      ENNReal.ofReal Real.pi := by
  rw [← withInducedLengthSphere1IsometryEquivAddCircle.isometry.ediam_range,
    withInducedLengthSphere1IsometryEquivAddCircle.surjective.range_eq,
    ediam_addCircle_two_pi]

/-- The metric diameter of the intrinsic Euclidean unit circle equals $\pi$. -/
@[scoped simp]
theorem diam_withInducedLength_sphere1 :
    Metric.diam
        (Set.univ : Set (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) =
      Real.pi := by
  rw [Metric.diam, ediam_withInducedLength_sphere1, ENNReal.toReal_ofReal Real.pi_nonneg]

/-- Antipodal isometric equivalence on the intrinsic Euclidean unit circle induced by
$x \mapsto -x$ on `TauCeti.Sphere1`. -/
noncomputable def sphere1AntipodeIsometryEquiv :
    WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ᵢ
      WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) where
  toFun x := WithInducedLength.ofSubtype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (-(WithInducedLength.toSubtype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) x))
  invFun x := WithInducedLength.ofSubtype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (-(WithInducedLength.toSubtype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) x))
  left_inv x := by
    dsimp only; rw [WithInducedLength.toSubtype_ofSubtype, neg_neg,
      WithInducedLength.ofSubtype_toSubtype]
  right_inv x := by
    dsimp only; rw [WithInducedLength.toSubtype_ofSubtype, neg_neg,
      WithInducedLength.ofSubtype_toSubtype]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [← withInducedLengthSphere1IsometryEquivAddCircle.isometry.dist_eq,
      ← withInducedLengthSphere1IsometryEquivAddCircle.isometry.dist_eq x y]
    simp only [withInducedLengthSphere1IsometryEquivAddCircle_apply,
      WithInducedLength.toSubtype_ofSubtype, addCircleHomeomorphSphere1_symm_neg]
    exact addCircleAntipodeIsometryEquiv.isometry.dist_eq _ _

/-- Equational unfolding of `sphere1AntipodeIsometryEquiv`. -/
theorem sphere1AntipodeIsometryEquiv_def
    (x : WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    sphere1AntipodeIsometryEquiv x =
      WithInducedLength.ofSubtype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (-(WithInducedLength.toSubtype
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) x)) := by rfl

/-- Action of `WithInducedLength.toSubtype` on `sphere1AntipodeIsometryEquiv`. -/
@[simp, grind =]
theorem toSubtype_sphere1AntipodeIsometryEquiv
    (x : WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    WithInducedLength.toSubtype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (sphere1AntipodeIsometryEquiv x) =
      -(WithInducedLength.toSubtype
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) x) := by rfl

/-- Symmetry self-duality of `sphere1AntipodeIsometryEquiv`. -/
@[simp]
theorem sphere1AntipodeIsometryEquiv_symm :
    sphere1AntipodeIsometryEquiv.symm = sphere1AntipodeIsometryEquiv := by rfl

/-- Evaluation of `sphere1AntipodeIsometryEquiv.symm`. -/
theorem sphere1AntipodeIsometryEquiv_symm_apply
    (x : WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    sphere1AntipodeIsometryEquiv.symm x =
      WithInducedLength.ofSubtype (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (-(WithInducedLength.toSubtype
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) x)) := by rfl

/-- `withInducedLengthSphere1IsometryEquivAddCircle` intertwines `sphere1AntipodeIsometryEquiv`
with `addCircleAntipodeIsometryEquiv`. -/
theorem withInducedLengthSphere1IsometryEquivAddCircle_antipode
    (x : WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    withInducedLengthSphere1IsometryEquivAddCircle (sphere1AntipodeIsometryEquiv x) =
      addCircleAntipodeIsometryEquiv (withInducedLengthSphere1IsometryEquivAddCircle x) := by
  rw [withInducedLengthSphere1IsometryEquivAddCircle_apply,
    toSubtype_sphere1AntipodeIsometryEquiv, addCircleHomeomorphSphere1_symm_neg,
    withInducedLengthSphere1IsometryEquivAddCircle_apply]

/-- Antipodal homeomorphism on the intrinsic Euclidean unit circle induced by $x \mapsto -x$. -/
noncomputable def sphere1AntipodeHomeomorph :
    WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ
      WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  sphere1AntipodeIsometryEquiv.toHomeomorph

/-- Equational unfolding of `sphere1AntipodeHomeomorph`. -/
theorem sphere1AntipodeHomeomorph_def :
    sphere1AntipodeHomeomorph = sphere1AntipodeIsometryEquiv.toHomeomorph := by rfl

/-- Evaluation of `sphere1AntipodeHomeomorph`. -/
@[simp, grind =]
theorem sphere1AntipodeHomeomorph_apply
    (x : WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    sphere1AntipodeHomeomorph x = sphere1AntipodeIsometryEquiv x := by rfl

/-- Symmetry self-duality of `sphere1AntipodeHomeomorph`. -/
@[simp]
theorem sphere1AntipodeHomeomorph_symm :
    sphere1AntipodeHomeomorph.symm = sphere1AntipodeHomeomorph := by rfl

/-- Evaluation of `sphere1AntipodeHomeomorph.symm`. -/
theorem sphere1AntipodeHomeomorph_symm_apply
    (x : WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    sphere1AntipodeHomeomorph.symm x = sphere1AntipodeIsometryEquiv x := by rfl

/-- `sphere1AntipodeIsometryEquiv` is an involution. -/
theorem involutive_sphere1AntipodeIsometryEquiv :
    Function.Involutive sphere1AntipodeIsometryEquiv :=
  sphere1AntipodeIsometryEquiv.left_inv

/-- `sphere1AntipodeHomeomorph` is an involution. -/
theorem involutive_sphere1AntipodeHomeomorph :
    Function.Involutive sphere1AntipodeHomeomorph :=
  sphere1AntipodeIsometryEquiv.left_inv

/-- Every point of the intrinsic Euclidean unit circle lies at intrinsic distance $\pi$ from its
antipode. -/
theorem dist_sphere1AntipodeIsometryEquiv_self
    (x : WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    dist (sphere1AntipodeIsometryEquiv x) x = Real.pi := by
  rw [← withInducedLengthSphere1IsometryEquivAddCircle.isometry.dist_eq,
    withInducedLengthSphere1IsometryEquivAddCircle_antipode,
    dist_addCircleAntipodeIsometryEquiv_self]

/-- Every point of the intrinsic Euclidean unit circle lies at intrinsic distance $\pi$ from its
antipode under `sphere1AntipodeHomeomorph`. -/
theorem dist_sphere1AntipodeHomeomorph_self
    (x : WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    dist (sphere1AntipodeHomeomorph x) x = Real.pi :=
  dist_sphere1AntipodeIsometryEquiv_self x

/-- Right Gromov–Hausdorff distance transfer replacing the intrinsic Euclidean unit circle by
`AddCircle (2 * Real.pi)`. -/
theorem ghDist_withInducedLength_sphere1_right (X : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghDist X (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      ghDist X (AddCircle (2 * Real.pi)) :=
  ghDist_congr_right_of_isometryEquiv withInducedLengthSphere1IsometryEquivAddCircle

/-- Left Gromov–Hausdorff distance transfer replacing the intrinsic Euclidean unit circle by
`AddCircle (2 * Real.pi)`. -/
theorem ghDist_withInducedLength_sphere1_left (X : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghDist (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) X =
      ghDist (AddCircle (2 * Real.pi)) X :=
  ghDist_congr_left_of_isometryEquiv withInducedLengthSphere1IsometryEquivAddCircle

/-- Right extended correspondence Gromov–Hausdorff distance transfer replacing the intrinsic
Euclidean unit circle by `AddCircle (2 * Real.pi)`. -/
theorem correspondenceEGHDist_withInducedLength_sphere1_right (X : Type*)
    [PseudoMetricSpace X] :
    correspondenceEGHDist X
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      correspondenceEGHDist X (AddCircle (2 * Real.pi)) :=
  correspondenceEGHDist_congr_right_of_isometryEquiv
    withInducedLengthSphere1IsometryEquivAddCircle

/-- Left extended correspondence Gromov–Hausdorff distance transfer replacing the intrinsic
Euclidean unit circle by `AddCircle (2 * Real.pi)`. -/
theorem correspondenceEGHDist_withInducedLength_sphere1_left (X : Type*)
    [PseudoMetricSpace X] :
    correspondenceEGHDist
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) X =
      correspondenceEGHDist (AddCircle (2 * Real.pi)) X :=
  correspondenceEGHDist_congr_left_of_isometryEquiv
    withInducedLengthSphere1IsometryEquivAddCircle

end IntrinsicCircle

end Papers.arxiv_2101_05762

end

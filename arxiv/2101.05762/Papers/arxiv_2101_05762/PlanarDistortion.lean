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

public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2101_05762.IntrinsicCircle

import Papers.arxiv_2101_05762.HyperspaceAndGH

/-!
# Symmetric Segment Placement and Planar Distortion Geometry

This module formalizes Section 5 (``, lines 602–633 of
`JiTuzhilin.tex`) together with the symmetric segment placement
$[-\lambda/2, \lambda/2]$ and angular representative lemmas used to calculate Gromov–Hausdorff
correspondence distortions between $[0, \lambda]$ and the intrinsic unit circle $S^1$, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) from Yibo Ji and Alexey A.
Tuzhilin, *Gromov–Hausdorff Distance Between Segment and Circle* (`arXiv:2101.05762v1`).

## Main declarations

- `Papers.arxiv_2101_05762.exists_coe_mem_Ico_neg_pi_pi`,
  `Papers.arxiv_2101_05762.exists_coe_mem_Icc_neg_pi_pi`,
  `Papers.arxiv_2101_05762.exists_coe_mem_Icc_zero_two_pi`: canonical angular lifts for
  `AddCircle (2 * Real.pi)` into $[-\pi, \pi)$, $[-\pi, \pi]$, and $[0, 2\pi]$.
- `Papers.arxiv_2101_05762.symmIccIsometryEquiv`, `Papers.arxiv_2101_05762.ediam_symmIcc`,
  `Papers.arxiv_2101_05762.diam_symmIcc`, `Papers.arxiv_2101_05762.instNonemptySymmIcc`,
  `Papers.arxiv_2101_05762.ghDist_symmIcc_left`,
  `Papers.arxiv_2101_05762.ghDist_symmIcc_right`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_eq_symmIcc_addCircle`: symmetric placement
  $[-\lambda/2, \lambda/2] \simeq_i [0, \lambda]$ and Gromov–Hausdorff distance transfer.
- `Papers.arxiv_2101_05762.planarSegCircleDistortion`,
  `Papers.arxiv_2101_05762.distortionDomain`,
  `Papers.arxiv_2101_05762.distortionOriginDomain`,
  `Papers.arxiv_2101_05762.rectToSegCircleRel`,
  `Papers.arxiv_2101_05762.segCircleRelToRect`: planar distortion function $f(p_0, p)$, domains
  $D_a(p_0)$ and $D_a$, and correspondence projections on
  $Q_\lambda = [-\lambda/2, \lambda/2] \times [-\pi, \pi]$.
- `Papers.arxiv_2101_05762.distortion_rectToSegCircleRel_le_iff`,
  `Papers.arxiv_2101_05762.isLeast_distortion_rectToSegCircleRel`,
  `Papers.arxiv_2101_05762.distortionDomain_subgraph_mono`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_le_of_distortionDomain`: geometric distortion
  criterion (``), subgraph monotonicity, and cross/rose-strip inclusion lemmas.

## Source correspondence

In `JiTuzhilin.tex` (`arXiv:2101.05762v1`, inside
`Papers.arxiv_2101_05762`):
- Symmetric placement $[-\lambda/2, \lambda/2]$ and coordinate chart $[-\pi, \pi]$ (lines
  605–608): `symmIccIsometryEquiv`, `ghDist_Icc_sphere1_eq_symmIcc_addCircle`, `rectToSegCircleRel`,
  `segCircleRelToRect`.
- Distortion function $f$ and domains $D_a(t_0, \varphi_0), D_a$ (lines 609–623):
  `planarSegCircleDistortion`, `distortionDomain`, `distortionOriginDomain`,
  `distortionDomain_eq_vadd`.
- `` and subgraph remark (lines 625–630):
  `distortion_rectToSegCircleRel_le_iff_of_nonneg`, `distortion_rectToSegCircleRel_le_iff`,
  `isLeast_distortion_rectToSegCircleRel`, `isLeast_nonneg_distortion_rectToSegCircleRel`,
  `distortionDomain_subgraph_mono`, `distortion_rectToSegCircleRel_le_of_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05762

open GromovHausdorff Metric Set
open scoped ENNReal NNReal Topology Papers.arxiv_2101_05762

/-! ### Angular Lifts and Symmetric Segment Placement $[-\lambda/2, \lambda/2]$ -/

section SymmetricSegmentAndAngles

private lemma exists_lift_eq_and_abs_eq_norm (w : AddCircle (2 * Real.pi)) :
    ∃ s : ℝ, (s : AddCircle (2 * Real.pi)) = w ∧ |s| = ‖w‖ := by
  induction w using QuotientAddGroup.induction_on with | H δ =>
  refine ⟨δ - round ((2 * Real.pi)⁻¹ * δ) * (2 * Real.pi), ?_,
    (AddCircle.norm_eq (2 * Real.pi)).symm⟩
  rw [QuotientAddGroup.mk_sub, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul,
    AddCircle.coe_period, smul_zero, sub_zero]

/-- Every element of `AddCircle (2 * Real.pi)` admits a unique-style representative in the
half-open interval $[-\pi, \pi)$. -/
theorem exists_coe_mem_Ico_neg_pi_pi (u : AddCircle (2 * Real.pi)) :
    ∃ φ ∈ Set.Ico (-Real.pi) Real.pi, (φ : AddCircle (2 * Real.pi)) = u := by
  obtain ⟨s, hs_coe, hs_abs⟩ := exists_lift_eq_and_abs_eq_norm u
  have hs_le : |s| ≤ Real.pi := by
    rw [hs_abs]
    have hle := AddCircle.norm_le_half_period (2 * Real.pi) Real.two_pi_pos.ne' (x := u)
    rwa [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero] at hle
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs_le
  rcases hhi.eq_or_lt with rfl | hlt
  · refine ⟨-Real.pi, ⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [← hs_coe, show (-Real.pi : ℝ) = Real.pi - 2 * Real.pi by ring,
      QuotientAddGroup.mk_sub, AddCircle.coe_period, sub_zero]
  · exact ⟨s, ⟨hlo, hlt⟩, hs_coe⟩

/-- Every element of `AddCircle (2 * Real.pi)` admits a representative in $[-\pi, \pi]$. -/
theorem exists_coe_mem_Icc_neg_pi_pi (u : AddCircle (2 * Real.pi)) :
    ∃ φ ∈ Set.Icc (-Real.pi) Real.pi, (φ : AddCircle (2 * Real.pi)) = u :=
  let ⟨φ, hφ, hcoe⟩ := exists_coe_mem_Ico_neg_pi_pi u
  ⟨φ, Ico_subset_Icc_self hφ, hcoe⟩

/-- Every element of `AddCircle (2 * Real.pi)` admits a representative in $[0, 2\pi]$. -/
theorem exists_coe_mem_Icc_zero_two_pi (u : AddCircle (2 * Real.pi)) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), (θ : AddCircle (2 * Real.pi)) = u := by
  obtain ⟨φ, hφ, hcoe⟩ := exists_coe_mem_Icc_neg_pi_pi (u - (Real.pi : AddCircle (2 * Real.pi)))
  refine ⟨φ + Real.pi, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ?_⟩
  rw [QuotientAddGroup.mk_add, hcoe, sub_add_cancel]

/-- Affine-shift isometric equivalence $[-\lambda/2, \lambda/2] \simeq_i [0, \lambda]$ sending
$t \mapsto t + \lambda/2$. -/
noncomputable def symmIccIsometryEquiv (l : ℝ) :
    Set.Icc (-l / 2) (l / 2) ≃ᵢ Set.Icc (0 : ℝ) l where
  toFun t := ⟨(t : ℝ) + l / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩
  invFun s := ⟨(s : ℝ) - l / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  left_inv t := Subtype.ext (add_sub_cancel_right (t : ℝ) (l / 2))
  right_inv s := Subtype.ext (sub_add_cancel (s : ℝ) (l / 2))
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp only [Subtype.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]

/-- Equational unfolding of `symmIccIsometryEquiv`. -/
theorem symmIccIsometryEquiv_def (l : ℝ) (t : Set.Icc (-l / 2) (l / 2)) :
    symmIccIsometryEquiv l t =
      ⟨(t : ℝ) + l / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ := by rfl

/-- Forward evaluation of `symmIccIsometryEquiv`. -/
@[simp, grind =]
theorem symmIccIsometryEquiv_apply (l : ℝ) (t : Set.Icc (-l / 2) (l / 2)) :
    symmIccIsometryEquiv l t =
      ⟨(t : ℝ) + l / 2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ := by rfl

/-- Inverse evaluation of `symmIccIsometryEquiv`. -/
@[simp, grind =]
theorem symmIccIsometryEquiv_symm_apply (l : ℝ) (s : Set.Icc (0 : ℝ) l) :
    (symmIccIsometryEquiv l).symm s =
      ⟨(s : ℝ) - l / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ := by rfl

/-- Real-valued forward evaluation of `symmIccIsometryEquiv`. -/
theorem coe_symmIccIsometryEquiv_apply (l : ℝ) (t : Set.Icc (-l / 2) (l / 2)) :
    ((symmIccIsometryEquiv l t : Set.Icc (0 : ℝ) l) : ℝ) = (t : ℝ) + l / 2 := by rfl

/-- Real-valued inverse evaluation of `symmIccIsometryEquiv`. -/
theorem coe_symmIccIsometryEquiv_symm_apply (l : ℝ) (s : Set.Icc (0 : ℝ) l) :
    (((symmIccIsometryEquiv l).symm s : Set.Icc (-l / 2) (l / 2)) : ℝ) = (s : ℝ) - l / 2 := by rfl

/-- For $\lambda \ge 0$, the extended diameter of $[-\lambda/2, \lambda/2]$ equals $\lambda$. -/
theorem ediam_symmIcc {l : ℝ} (hl : 0 ≤ l) :
    Metric.ediam (Set.univ : Set (Set.Icc (-l / 2) (l / 2))) = ENNReal.ofReal l := by
  rw [← (symmIccIsometryEquiv l).isometry.ediam_range,
    (symmIccIsometryEquiv l).surjective.range_eq, ediam_Icc_zero hl]

/-- For $\lambda \ge 0$, the metric diameter of $[-\lambda/2, \lambda/2]$ equals $\lambda$. -/
theorem diam_symmIcc {l : ℝ} (hl : 0 ≤ l) :
    Metric.diam (Set.univ : Set (Set.Icc (-l / 2) (l / 2))) = l := by
  rw [Metric.diam, ediam_symmIcc hl, ENNReal.toReal_ofReal hl]

/-- For $\lambda \ge 0$, the symmetric compact segment $[-\lambda/2, \lambda/2]$ is nonempty. -/
scoped instance instNonemptySymmIcc {l : ℝ} [hl : Fact (0 ≤ l)] :
    Nonempty (Set.Icc (-l / 2) (l / 2)) := ⟨⟨0, by linarith [hl.out], by linarith [hl.out]⟩⟩

/-- Left Gromov–Hausdorff distance transfer between $[-\lambda/2, \lambda/2]$ and
$[0, \lambda]$. -/
theorem ghDist_symmIcc_left {l : ℝ} [Fact (0 ≤ l)] (X : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghDist (Set.Icc (-l / 2) (l / 2)) X = ghDist (Set.Icc (0 : ℝ) l) X :=
  ghDist_congr_left_of_isometryEquiv (symmIccIsometryEquiv l)

/-- Right Gromov–Hausdorff distance transfer between $[-\lambda/2, \lambda/2]$ and
$[0, \lambda]$. -/
theorem ghDist_symmIcc_right {l : ℝ} [Fact (0 ≤ l)] (X : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ghDist X (Set.Icc (-l / 2) (l / 2)) = ghDist X (Set.Icc (0 : ℝ) l) :=
  ghDist_congr_right_of_isometryEquiv (symmIccIsometryEquiv l)

/-- Combined Gromov–Hausdorff distance identity identifying
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1)$ with
$\mathrm{d}_{\mathrm{GH}}([-\lambda/2, \lambda/2], \mathrm{AddCircle}(2\pi))$. -/
theorem ghDist_Icc_sphere1_eq_symmIcc_addCircle {l : ℝ} [Fact (0 ≤ l)] :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      ghDist (Set.Icc (-l / 2) (l / 2)) (AddCircle (2 * Real.pi)) := by
  rw [ghDist_withInducedLength_sphere1_right, ghDist_symmIcc_left]

end SymmetricSegmentAndAngles

/-! ### Planar Distortion Geometry (``) -/

section PlanarDistortion

/-- Planar segment-circle angular distortion function $f((t_0, \varphi_0), (t, \varphi))$ on
$\mathbb{R} \times \mathbb{R}$, equal to $||t - t_0| - |\varphi - \varphi_0||$ when
$|\varphi - \varphi_0| \le \pi$ and $||t - t_0| - 2\pi + |\varphi - \varphi_0||$ otherwise. -/
noncomputable def planarSegCircleDistortion (p₀ p : ℝ × ℝ) : ℝ :=
  if |p.2 - p₀.2| ≤ Real.pi then |(|p.1 - p₀.1| - |p.2 - p₀.2|)|
  else |(|p.1 - p₀.1| - 2 * Real.pi + |p.2 - p₀.2|)|

/-- Equational unfolding of `planarSegCircleDistortion`. -/
theorem planarSegCircleDistortion_def (p₀ p : ℝ × ℝ) :
    planarSegCircleDistortion p₀ p =
      if |p.2 - p₀.2| ≤ Real.pi then |(|p.1 - p₀.1| - |p.2 - p₀.2|)|
      else |(|p.1 - p₀.1| - 2 * Real.pi + |p.2 - p₀.2|)| := by rfl

/-- Formula for `planarSegCircleDistortion` when $|\varphi - \varphi_0| \le \pi$. -/
theorem planarSegCircleDistortion_of_le_pi {p₀ p : ℝ × ℝ} (h : |p.2 - p₀.2| ≤ Real.pi) :
    planarSegCircleDistortion p₀ p = |(|p.1 - p₀.1| - |p.2 - p₀.2|)| := by
  simp only [planarSegCircleDistortion_def, h, ↓reduceIte]

/-- Formula for `planarSegCircleDistortion` when $|\varphi - \varphi_0| \ge \pi$. -/
theorem planarSegCircleDistortion_of_pi_le {p₀ p : ℝ × ℝ} (h : Real.pi ≤ |p.2 - p₀.2|) :
    planarSegCircleDistortion p₀ p = |(|p.1 - p₀.1| - 2 * Real.pi + |p.2 - p₀.2|)| := by
  rw [planarSegCircleDistortion_def]; split_ifs with hle
  · rw [le_antisymm hle h]; congr 1; ring
  · rfl

/-- `planarSegCircleDistortion` is always nonnegative. -/
theorem planarSegCircleDistortion_nonneg (p₀ p : ℝ × ℝ) :
    0 ≤ planarSegCircleDistortion p₀ p := by
  rw [planarSegCircleDistortion_def]; split_ifs <;> exact abs_nonneg _

/-- Self-distortion of any planar point vanishes. -/
@[simp, grind =]
theorem planarSegCircleDistortion_self (p : ℝ × ℝ) : planarSegCircleDistortion p p = 0 := by
  rw [planarSegCircleDistortion_def]; simp [Real.pi_nonneg]

/-- Symmetry of `planarSegCircleDistortion`. -/
theorem planarSegCircleDistortion_comm (p₀ p : ℝ × ℝ) :
    planarSegCircleDistortion p₀ p = planarSegCircleDistortion p p₀ := by
  rw [planarSegCircleDistortion_def, planarSegCircleDistortion_def,
    abs_sub_comm p.1 p₀.1, abs_sub_comm p.2 p₀.2]

/-- Left translation invariance of `planarSegCircleDistortion`. -/
@[simp, grind =]
theorem planarSegCircleDistortion_add_left (v p₀ p : ℝ × ℝ) :
    planarSegCircleDistortion (v + p₀) (v + p) = planarSegCircleDistortion p₀ p := by
  simp only [planarSegCircleDistortion_def, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]

/-- Right translation invariance of `planarSegCircleDistortion`. -/
@[simp, grind =]
theorem planarSegCircleDistortion_add_right (p₀ p v : ℝ × ℝ) :
    planarSegCircleDistortion (p₀ + v) (p + v) = planarSegCircleDistortion p₀ p := by
  simp only [planarSegCircleDistortion_def, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

/-- Origin reflection invariance of `planarSegCircleDistortion`. -/
@[simp, grind =]
theorem planarSegCircleDistortion_neg (p₀ p : ℝ × ℝ) :
    planarSegCircleDistortion (-p₀) (-p) = planarSegCircleDistortion p₀ p := by
  have h1 : |-p.1 - -p₀.1| = |p.1 - p₀.1| := by
    rw [show -p.1 - -p₀.1 = -(p.1 - p₀.1) by ring, abs_neg]
  have h2 : |-p.2 - -p₀.2| = |p.2 - p₀.2| := by
    rw [show -p.2 - -p₀.2 = -(p.2 - p₀.2) by ring, abs_neg]
  simp only [planarSegCircleDistortion_def, Prod.fst_neg, Prod.snd_neg, h1, h2]

/-- Reflection invariance of `planarSegCircleDistortion` centered at the origin. -/
@[simp]
theorem planarSegCircleDistortion_zero_neg (p : ℝ × ℝ) :
    planarSegCircleDistortion (0, 0) (-p) = planarSegCircleDistortion (0, 0) p := by
  have h0 : ((0 : ℝ), (0 : ℝ)) = -(0, 0) := by simp
  conv_lhs => rw [h0]
  exact planarSegCircleDistortion_neg (0, 0) p

/-- Unconditional `min` representation of `planarSegCircleDistortion`:
$f(p_0, p) = ||t - t_0| - \min(|\varphi - \varphi_0|, 2\pi - |\varphi - \varphi_0|)|$. -/
theorem planarSegCircleDistortion_eq_abs_sub_min (p₀ p : ℝ × ℝ) :
    planarSegCircleDistortion p₀ p =
      |(|p.1 - p₀.1| - min |p.2 - p₀.2| (2 * Real.pi - |p.2 - p₀.2|))| := by
  rw [planarSegCircleDistortion_def]; split_ifs with hle
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]; congr 1; ring

/-- Whenever $|\varphi - \varphi_0| \le 2\pi$, `planarSegCircleDistortion p₀ p` equals the real
metric discrepancy between $p.1, p_0.1 \in \mathbb{R}$ and the circle classes of $p.2, p_0.2$ in
`AddCircle (2 * Real.pi)`. -/
theorem planarSegCircleDistortion_eq_abs_dist_sub_of_abs_le_two_pi {p₀ p : ℝ × ℝ}
    (hφ : |p.2 - p₀.2| ≤ 2 * Real.pi) :
    planarSegCircleDistortion p₀ p =
      |dist p.1 p₀.1 - dist (p.2 : AddCircle (2 * Real.pi)) (p₀.2 : AddCircle (2 * Real.pi))| := by
  rw [planarSegCircleDistortion_eq_abs_sub_min, Real.dist_eq,
    dist_addCircle_coe_eq_min_of_abs_sub_le_two_pi hφ]

/-- On the planar rectangle $Q_\lambda = [-\lambda/2, \lambda/2] \times [-\pi, \pi]$,
`planarSegCircleDistortion p₀ p` equals the exact metric discrepancy between segment coordinates in
$[-\lambda/2, \lambda/2]$ and angular classes in `AddCircle (2 * Real.pi)`. -/
theorem planarSegCircleDistortion_eq_abs_dist_sub {l : ℝ} {p₀ p : ℝ × ℝ}
    (hp₀ : p₀ ∈ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi)
    (hp : p ∈ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) :
    planarSegCircleDistortion p₀ p =
      |dist (⟨p.1, hp.1⟩ : Set.Icc (-l / 2) (l / 2)) ⟨p₀.1, hp₀.1⟩ -
        dist (p.2 : AddCircle (2 * Real.pi)) (p₀.2 : AddCircle (2 * Real.pi))| := by
  have hφ : |p.2 - p₀.2| ≤ 2 * Real.pi :=
    abs_le.mpr ⟨by linarith [hp.2.1, hp₀.2.2], by linarith [hp.2.2, hp₀.2.1]⟩
  rw [planarSegCircleDistortion_eq_abs_dist_sub_of_abs_le_two_pi hφ, Subtype.dist_eq]

/-- Planar distortion domain $D_a(t_0, \varphi_0) = \{p \in \mathbb{R}^2 : f(p_0, p) \le a\}$. -/
def distortionDomain (a : ℝ) (p₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | planarSegCircleDistortion p₀ p ≤ a}

/-- Equational unfolding of `distortionDomain`. -/
theorem distortionDomain_def (a : ℝ) (p₀ : ℝ × ℝ) :
    distortionDomain a p₀ = {p | planarSegCircleDistortion p₀ p ≤ a} := by rfl

/-- Membership characterization for `distortionDomain`. -/
@[simp, grind =]
theorem mem_distortionDomain_iff {a : ℝ} {p₀ p : ℝ × ℝ} :
    p ∈ distortionDomain a p₀ ↔ planarSegCircleDistortion p₀ p ≤ a := Iff.rfl

/-- Origin-centered planar distortion domain $D_a = D_a(0, 0)$. -/
def distortionOriginDomain (a : ℝ) : Set (ℝ × ℝ) := distortionDomain a (0, 0)

/-- Equational unfolding of `distortionOriginDomain`. -/
theorem distortionOriginDomain_def (a : ℝ) :
    distortionOriginDomain a = distortionDomain a (0, 0) := by rfl

/-- Membership characterization for `distortionOriginDomain`. -/
@[simp, grind =]
theorem mem_distortionOriginDomain_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ distortionOriginDomain a ↔ planarSegCircleDistortion (0, 0) p ≤ a := Iff.rfl

/-- Symmetry of membership in `distortionDomain`: $p \in D_a(p_0) \iff p_0 \in D_a(p)$. -/
theorem mem_distortionDomain_comm {a : ℝ} {p₀ p : ℝ × ℝ} :
    p ∈ distortionDomain a p₀ ↔ p₀ ∈ distortionDomain a p := by
  rw [mem_distortionDomain_iff, mem_distortionDomain_iff, planarSegCircleDistortion_comm]

/-- Monotonicity of `distortionDomain a p₀` in the threshold $a$. -/
theorem distortionDomain_mono {a b : ℝ} (hab : a ≤ b) (p₀ : ℝ × ℝ) :
    distortionDomain a p₀ ⊆ distortionDomain b p₀ := fun _ hp ↦ hp.trans hab

/-- For $a \ge 0$, every point lies in its own distortion domain $D_a(p_0)$. -/
theorem self_mem_distortionDomain {a : ℝ} (ha : 0 ≤ a) (p₀ : ℝ × ℝ) :
    p₀ ∈ distortionDomain a p₀ := by
  rw [mem_distortionDomain_iff, planarSegCircleDistortion_self]; exact ha

/-- Origin-symmetry of distortion domains: $-p \in D_a(-p_0) \iff p \in D_a(p_0)$. -/
theorem neg_mem_distortionDomain_neg_iff {a : ℝ} {p₀ p : ℝ × ℝ} :
    -p ∈ distortionDomain a (-p₀) ↔ p ∈ distortionDomain a p₀ := by
  rw [mem_distortionDomain_iff, mem_distortionDomain_iff, planarSegCircleDistortion_neg]

/-- Membership in $D_a(p_0)$ is equivalent to $p - p_0 \in D_a$. -/
theorem mem_distortionDomain_iff_sub_mem_origin {a : ℝ} {p₀ p : ℝ × ℝ} :
    p ∈ distortionDomain a p₀ ↔ p - p₀ ∈ distortionOriginDomain a := by
  rw [mem_distortionDomain_iff, mem_distortionOriginDomain_iff]
  have h0 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  rw [h0, ← planarSegCircleDistortion_add_left p₀ 0 (p - p₀), add_zero, add_sub_cancel]

/-- Planar translation formula $D_a(p_0) = p_0 + D_a$. -/
theorem distortionDomain_eq_vadd (a : ℝ) (p₀ : ℝ × ℝ) :
    distortionDomain a p₀ = (p₀ + ·) '' distortionOriginDomain a := by
  ext p; simp only [mem_distortionDomain_iff_sub_mem_origin, mem_image]
  exact ⟨fun hp ↦ ⟨p - p₀, hp, add_sub_cancel p₀ p⟩,
    fun ⟨_, hq, hqp⟩ ↦ by rwa [← hqp, add_sub_cancel_left]⟩

/-- Projection of a planar subset $P \subseteq \mathbb{R} \times \mathbb{R}$ (restricted to angular
representatives $\varphi \in [-\pi, \pi]$) to a binary relation between $[-\lambda/2, \lambda/2]$
and `AddCircle (2 * Real.pi)`. -/
def rectToSegCircleRel (l : ℝ) (P : Set (ℝ × ℝ)) :
    Set (Set.Icc (-l / 2) (l / 2) × AddCircle (2 * Real.pi)) :=
  {q | ∃ φ ∈ Set.Icc (-Real.pi) Real.pi,
    (q.2 : AddCircle (2 * Real.pi)) = (φ : AddCircle (2 * Real.pi)) ∧ ((q.1 : ℝ), φ) ∈ P}

/-- Equational unfolding of `rectToSegCircleRel`. -/
theorem rectToSegCircleRel_def (l : ℝ) (P : Set (ℝ × ℝ)) :
    rectToSegCircleRel l P =
      {q | ∃ φ ∈ Set.Icc (-Real.pi) Real.pi,
        (q.2 : AddCircle (2 * Real.pi)) = (φ : AddCircle (2 * Real.pi)) ∧ ((q.1 : ℝ), φ) ∈ P} :=
  by rfl

/-- Membership characterization for `rectToSegCircleRel`. -/
@[simp, grind =]
theorem mem_rectToSegCircleRel_iff {l : ℝ} {P : Set (ℝ × ℝ)}
    {q : Set.Icc (-l / 2) (l / 2) × AddCircle (2 * Real.pi)} :
    q ∈ rectToSegCircleRel l P ↔
      ∃ φ ∈ Set.Icc (-Real.pi) Real.pi,
        (q.2 : AddCircle (2 * Real.pi)) = (φ : AddCircle (2 * Real.pi)) ∧ ((q.1 : ℝ), φ) ∈ P :=
  Iff.rfl

/-- Any planar point $p \in P$ lying in $[-\lambda/2, \lambda/2] \times [-\pi, \pi]$ projects into
`rectToSegCircleRel l P`. -/
theorem pair_mem_rectToSegCircleRel_of_mem {l : ℝ} {P : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ P) (ht : p.1 ∈ Set.Icc (-l / 2) (l / 2)) (hφ : p.2 ∈ Set.Icc (-Real.pi) Real.pi) :
    (⟨p.1, ht⟩, (p.2 : AddCircle (2 * Real.pi))) ∈ rectToSegCircleRel l P :=
  ⟨p.2, hφ, rfl, hp⟩

/-- Monotonicity of `rectToSegCircleRel l` with respect to subset inclusion. -/
theorem rectToSegCircleRel_mono {l : ℝ} {P₁ P₂ : Set (ℝ × ℝ)} (h : P₁ ⊆ P₂) :
    rectToSegCircleRel l P₁ ⊆ rectToSegCircleRel l P₂ :=
  fun _ ⟨φ, hφ, hq, hp⟩ ↦ ⟨φ, hφ, hq, h hp⟩

/-- Inverse planar lift representing any relation $R$ between $[-\lambda/2, \lambda/2]$ and
`AddCircle (2 * Real.pi)` as a subset of $[-\lambda/2, \lambda/2] \times [-\pi, \pi]$. -/
def segCircleRelToRect (l : ℝ)
    (R : Set (Set.Icc (-l / 2) (l / 2) × AddCircle (2 * Real.pi))) : Set (ℝ × ℝ) :=
  {p | ∃ ht : p.1 ∈ Set.Icc (-l / 2) (l / 2),
    p.2 ∈ Set.Icc (-Real.pi) Real.pi ∧ (⟨p.1, ht⟩, (p.2 : AddCircle (2 * Real.pi))) ∈ R}

/-- Equational unfolding of `segCircleRelToRect`. -/
theorem segCircleRelToRect_def (l : ℝ)
    (R : Set (Set.Icc (-l / 2) (l / 2) × AddCircle (2 * Real.pi))) :
    segCircleRelToRect l R =
      {p | ∃ ht : p.1 ∈ Set.Icc (-l / 2) (l / 2),
        p.2 ∈ Set.Icc (-Real.pi) Real.pi ∧ (⟨p.1, ht⟩, (p.2 : AddCircle (2 * Real.pi))) ∈ R} :=
  by rfl

/-- Membership characterization for `segCircleRelToRect`. -/
@[simp, grind =]
theorem mem_segCircleRelToRect_iff {l : ℝ}
    {R : Set (Set.Icc (-l / 2) (l / 2) × AddCircle (2 * Real.pi))} {p : ℝ × ℝ} :
    p ∈ segCircleRelToRect l R ↔
      ∃ ht : p.1 ∈ Set.Icc (-l / 2) (l / 2),
        p.2 ∈ Set.Icc (-Real.pi) Real.pi ∧ (⟨p.1, ht⟩, (p.2 : AddCircle (2 * Real.pi))) ∈ R :=
  Iff.rfl

/-- `segCircleRelToRect l R` is always contained in $[-\lambda/2, \lambda/2] \times [-\pi, \pi]$. -/
theorem segCircleRelToRect_subset (l : ℝ)
    (R : Set (Set.Icc (-l / 2) (l / 2) × AddCircle (2 * Real.pi))) :
    segCircleRelToRect l R ⊆ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi :=
  fun _ ⟨ht, hφ, _⟩ ↦ ⟨ht, hφ⟩

/-- Projecting the lifted relation `segCircleRelToRect l R` recovers $R$. -/
@[simp]
theorem rectToSegCircleRel_segCircleRelToRect (l : ℝ)
    (R : Set (Set.Icc (-l / 2) (l / 2) × AddCircle (2 * Real.pi))) :
    rectToSegCircleRel l (segCircleRelToRect l R) = R := by
  ext ⟨t, u⟩; simp only [mem_rectToSegCircleRel_iff, mem_segCircleRelToRect_iff]
  refine ⟨?_, fun htu ↦ ?_⟩
  · rintro ⟨_, _, rfl, _, _, hR⟩; exact hR
  · obtain ⟨φ, hφ, hφu⟩ := exists_coe_mem_Ico_neg_pi_pi u
    exact ⟨φ, Ico_subset_Icc_self hφ, hφu.symm, t.2, Ico_subset_Icc_self hφ, hφu.symm ▸ htu⟩

/-- If $P \subseteq [-\lambda/2, \lambda/2] \times [-\pi, \pi]$ has first-coordinate projection
covering $[-\lambda/2, \lambda/2]$ and second-coordinate projection covering $[-\pi, \pi)$, then
`rectToSegCircleRel l P` is a metric correspondence. -/
theorem isCorrespondence_rectToSegCircleRel_of_Ico {l : ℝ} {P : Set (ℝ × ℝ)}
    (hP : P ⊆ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi)
    (ht : ∀ t ∈ Set.Icc (-l / 2) (l / 2), ∃ φ, (t, φ) ∈ P)
    (hφ : ∀ φ ∈ Set.Ico (-Real.pi) Real.pi, ∃ t, (t, φ) ∈ P) :
    IsCorrespondence (rectToSegCircleRel l P) := by
  rw [isCorrespondence_iff]
  refine ⟨fun t ↦ let ⟨φ, htφ⟩ := ht t.1 t.2; ⟨↑φ, φ, (hP htφ).2, rfl, htφ⟩, fun u ↦ ?_⟩
  obtain ⟨φ, hφ_mem, hφu⟩ := exists_coe_mem_Ico_neg_pi_pi u
  obtain ⟨t, htφ⟩ := hφ φ hφ_mem
  exact ⟨⟨t, (hP htφ).1⟩, φ, Ico_subset_Icc_self hφ_mem, hφu.symm, htφ⟩

/-- If $P \subseteq [-\lambda/2, \lambda/2] \times [-\pi, \pi]$ has projections covering
$[-\lambda/2, \lambda/2]$ and $[-\pi, \pi]$, then `rectToSegCircleRel l P` is a metric
correspondence. -/
theorem isCorrespondence_rectToSegCircleRel {l : ℝ} {P : Set (ℝ × ℝ)}
    (hP : P ⊆ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi)
    (ht : ∀ t ∈ Set.Icc (-l / 2) (l / 2), ∃ φ, (t, φ) ∈ P)
    (hφ : ∀ φ ∈ Set.Icc (-Real.pi) Real.pi, ∃ t, (t, φ) ∈ P) :
    IsCorrespondence (rectToSegCircleRel l P) :=
  isCorrespondence_rectToSegCircleRel_of_Ico hP ht fun φ h ↦ hφ φ (Ico_subset_Icc_self h)

/-- For $P \subseteq [-\lambda/2, \lambda/2] \times [-\pi, \pi]$, the extended distortion of
`rectToSegCircleRel l P` equals the supremum of `ENNReal.ofReal (planarSegCircleDistortion p₀ p)`
over $p_0, p \in P$. -/
theorem edistortion_rectToSegCircleRel_eq_biSup {l : ℝ} {P : Set (ℝ × ℝ)}
    (hP : P ⊆ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) :
    edistortion (rectToSegCircleRel l P) =
      ⨆ p₀ ∈ P, ⨆ p ∈ P, ENNReal.ofReal (planarSegCircleDistortion p₀ p) := by
  refine le_antisymm (edistortion_le_iff.mpr ?_) (iSup₂_le fun p₀ hp₀ ↦ iSup₂_le fun p hp ↦ ?_)
  · rintro ⟨t₀, u₀⟩ ⟨φ₀, hφ₀, rfl, hp₀⟩ ⟨t, u⟩ ⟨φ, hφ, rfl, hp⟩
    rw [edist_dist, Real.dist_eq, dist_comm t₀ t,
      dist_comm (φ₀ : AddCircle (2 * Real.pi)) (φ : AddCircle (2 * Real.pi)),
      ← planarSegCircleDistortion_eq_abs_dist_sub (p₀ := (t₀.1, φ₀)) (p := (t.1, φ))
        ⟨t₀.2, hφ₀⟩ ⟨t.2, hφ⟩]
    exact le_iSup₂_of_le (t₀.1, φ₀) hp₀ (le_iSup₂_of_le (t.1, φ) hp le_rfl)
  · have hq₀ := pair_mem_rectToSegCircleRel_of_mem hp₀ (hP hp₀).1 (hP hp₀).2
    have hq := pair_mem_rectToSegCircleRel_of_mem hp (hP hp).1 (hP hp).2
    rw [planarSegCircleDistortion_eq_abs_dist_sub (hP hp₀) (hP hp)]
    simpa only [edist_dist, Real.dist_eq] using edist_dist_le_edistortion hq hq₀

/-- Geometric distortion criterion for $a \ge 0$ (``): for any subset
$P \subseteq [-\lambda/2, \lambda/2] \times [-\pi, \pi]$ and $a \ge 0$, the distortion of
`rectToSegCircleRel l P` is at most $a$ if and only if $P \subseteq D_a(p_0)$ for all
$p_0 \in P$. -/
theorem distortion_rectToSegCircleRel_le_iff_of_nonneg {l a : ℝ} {P : Set (ℝ × ℝ)}
    (hP : P ⊆ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) (ha : 0 ≤ a) :
    distortion (rectToSegCircleRel l P) ≤ a ↔ ∀ p₀ ∈ P, P ⊆ distortionDomain a p₀ := by
  have hfin : edistortion (rectToSegCircleRel l P) ≠ ⊤ :=
    edistortion_ne_top_of_compactSpace (rectToSegCircleRel l P)
  rw [← ENNReal.ofReal_le_ofReal_iff ha, ofReal_distortion hfin,
    edistortion_rectToSegCircleRel_eq_biSup hP]
  simp only [iSup_le_iff, mem_distortionDomain_iff, ENNReal.ofReal_le_ofReal_iff ha, subset_def]

/-- Geometric distortion criterion for nonempty $P \subseteq [-\lambda/2, \lambda/2] \times
[-\pi, \pi]$ (``): for any real $a \in \mathbb{R}$,
$\mathrm{dis}(\mathrm{rectToSegCircleRel}\, \lambda\, P) \le a$ holds if and only if
$P \subseteq D_a(p_0)$ for every $p_0 \in P$. -/
theorem distortion_rectToSegCircleRel_le_iff {l a : ℝ} {P : Set (ℝ × ℝ)}
    (hP : P ⊆ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) (hPne : P.Nonempty) :
    distortion (rectToSegCircleRel l P) ≤ a ↔ ∀ p₀ ∈ P, P ⊆ distortionDomain a p₀ := by
  rcases le_or_gt 0 a with ha | ha
  · exact distortion_rectToSegCircleRel_le_iff_of_nonneg hP ha
  · refine ⟨fun hle ↦ False.elim (ha.not_ge ((distortion_nonneg _).trans hle)), fun hsub ↦ ?_⟩
    obtain ⟨p₀, hp₀⟩ := hPne
    have hp₀_self : planarSegCircleDistortion p₀ p₀ ≤ a := hsub p₀ hp₀ hp₀
    rw [planarSegCircleDistortion_self] at hp₀_self
    exact False.elim (ha.not_ge hp₀_self)

/-- Optimality statement of `` for nonempty
$P \subseteq [-\lambda/2, \lambda/2] \times [-\pi, \pi]$: `distortion (rectToSegCircleRel l P)` is
the least real number $a$ such that $P \subseteq D_a(p_0)$ for all $p_0 \in P$. -/
theorem isLeast_distortion_rectToSegCircleRel {l : ℝ} {P : Set (ℝ × ℝ)}
    (hP : P ⊆ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) (hPne : P.Nonempty) :
    IsLeast {a : ℝ | ∀ p₀ ∈ P, P ⊆ distortionDomain a p₀}
      (distortion (rectToSegCircleRel l P)) :=
  ⟨(distortion_rectToSegCircleRel_le_iff hP hPne).mp le_rfl,
    fun _ ha ↦ (distortion_rectToSegCircleRel_le_iff hP hPne).mpr ha⟩

/-- Optimality statement of `` across arbitrary (possibly empty) subsets
$P \subseteq [-\lambda/2, \lambda/2] \times [-\pi, \pi]$ over nonnegative thresholds $a \ge 0$. -/
theorem isLeast_nonneg_distortion_rectToSegCircleRel {l : ℝ} {P : Set (ℝ × ℝ)}
    (hP : P ⊆ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi) :
    IsLeast {a : ℝ | 0 ≤ a ∧ ∀ p₀ ∈ P, P ⊆ distortionDomain a p₀}
      (distortion (rectToSegCircleRel l P)) :=
  ⟨⟨distortion_nonneg _,
      (distortion_rectToSegCircleRel_le_iff_of_nonneg hP (distortion_nonneg _)).mp le_rfl⟩,
    fun _ ⟨ha, hsub⟩ ↦ (distortion_rectToSegCircleRel_le_iff_of_nonneg hP ha).mpr hsub⟩

/-- Subgraph monotonicity for the planar distortion inclusion condition: if $P' \subseteq P$ and
$P \subseteq D_a(p_0)$ for every $p_0 \in P$, then $P' \subseteq D_a(p_0)$ for every
$p_0 \in P'$. -/
theorem distortionDomain_subgraph_mono {a : ℝ} {P' P : Set (ℝ × ℝ)} (hsub : P' ⊆ P)
    (hP : ∀ p₀ ∈ P, P ⊆ distortionDomain a p₀) :
    ∀ p₀ ∈ P', P' ⊆ distortionDomain a p₀ :=
  fun p₀ hp₀ ↦ hsub.trans (hP p₀ (hsub hp₀))

/-- Subgraph distortion bound: if $P' \subseteq P \subseteq [-\lambda/2, \lambda/2] \times
[-\pi, \pi]$, $a \ge 0$, and $P \subseteq D_a(p_0)$ for every $p_0 \in P$, then
$\mathrm{dis}(\mathrm{rectToSegCircleRel}\, \lambda\, P') \le a$. -/
theorem distortion_rectToSegCircleRel_le_of_subset {l a : ℝ} {P' P : Set (ℝ × ℝ)}
    (hsub : P' ⊆ P) (hP : P ⊆ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi)
    (ha : 0 ≤ a) (hdom : ∀ p₀ ∈ P, P ⊆ distortionDomain a p₀) :
    distortion (rectToSegCircleRel l P') ≤ a :=
  (distortion_rectToSegCircleRel_le_iff_of_nonneg (hsub.trans hP) ha).mpr
    (distortionDomain_subgraph_mono hsub hdom)

/-- Direct Gromov–Hausdorff upper bound $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) \le a / 2$
from a planar correspondence $P \subseteq [-\lambda/2, \lambda/2] \times [-\pi, \pi]$ satisfying
$P \subseteq D_a(p_0)$ for all $p_0 \in P$. -/
theorem ghDist_Icc_sphere1_le_of_distortionDomain {l a : ℝ} [hl : Fact (0 ≤ l)] {P : Set (ℝ × ℝ)}
    (hP : P ⊆ Set.Icc (-l / 2) (l / 2) ×ˢ Set.Icc (-Real.pi) Real.pi)
    (hcorr : IsCorrespondence (rectToSegCircleRel l P))
    (hdom : ∀ p₀ ∈ P, P ⊆ distortionDomain a p₀) :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≤
      a / 2 := by
  have hPne : P.Nonempty := by
    obtain ⟨_, ⟨φ, _, _, hp⟩⟩ := hcorr.exists_right ⟨0, by linarith [hl.out], by linarith [hl.out]⟩
    exact ⟨(0, φ), hp⟩
  rw [ghDist_Icc_sphere1_eq_symmIcc_addCircle]
  have hdis := (distortion_rectToSegCircleRel_le_iff hP hPne).mpr hdom
  exact (ghDist_le_half_distortion hcorr).trans (by linarith)

/-- Inclusion of the $+1$-slope rectangle of the orange cross inside $D_a(p_0)$: if
$|(t - t_0) - (\varphi - \varphi_0)| \le a$ and $|(t - t_0) + (\varphi - \varphi_0)| \le 2\pi + a$,
then $p \in D_a(p_0)$. -/
theorem mem_distortionDomain_of_cross_pos {a : ℝ} {p₀ p : ℝ × ℝ}
    (hsub : |(p.1 - p₀.1) - (p.2 - p₀.2)| ≤ a)
    (hadd : |(p.1 - p₀.1) + (p.2 - p₀.2)| ≤ 2 * Real.pi + a) :
    p ∈ distortionDomain a p₀ := by
  rw [mem_distortionDomain_iff, planarSegCircleDistortion_def]
  set dx := p.1 - p₀.1
  set dy := p.2 - p₀.2
  split_ifs with hdy
  · refine abs_le.mpr ⟨?_, ?_⟩ <;>
    · rcases abs_cases dx with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases dy with ⟨_, _⟩ | ⟨_, _⟩ <;>
        linarith [(abs_le.mp hsub).1, (abs_le.mp hsub).2]
  · refine abs_le.mpr ⟨?_, ?_⟩
    · rcases abs_cases dx with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases dy with ⟨_, _⟩ | ⟨_, _⟩ <;>
        linarith [not_le.mp hdy, (abs_le.mp hsub).1, (abs_le.mp hsub).2]
    · rcases abs_cases dx with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases dy with ⟨_, _⟩ | ⟨_, _⟩ <;>
        linarith [(abs_le.mp hadd).1, (abs_le.mp hadd).2,
          (abs_le.mp hsub).1, (abs_le.mp hsub).2, Real.pi_pos]

/-- Inclusion of the $-1$-slope rectangle of the orange cross inside $D_a(p_0)$: if
$|(t - t_0) + (\varphi - \varphi_0)| \le a$ and $|(t - t_0) - (\varphi - \varphi_0)| \le 2\pi + a$,
then $p \in D_a(p_0)$. -/
theorem mem_distortionDomain_of_cross_neg {a : ℝ} {p₀ p : ℝ × ℝ}
    (hadd : |(p.1 - p₀.1) + (p.2 - p₀.2)| ≤ a)
    (hsub : |(p.1 - p₀.1) - (p.2 - p₀.2)| ≤ 2 * Real.pi + a) :
    p ∈ distortionDomain a p₀ := by
  have hrefl : planarSegCircleDistortion p₀ p =
      planarSegCircleDistortion (p₀.1, -p₀.2) (p.1, -p.2) := by
    have h2 : |-p.2 - -p₀.2| = |p.2 - p₀.2| := by
      rw [show -p.2 - -p₀.2 = -(p.2 - p₀.2) by ring, abs_neg]
    simp only [planarSegCircleDistortion_def, h2]
  rw [mem_distortionDomain_iff, hrefl]
  exact mem_distortionDomain_of_cross_pos (p₀ := (p₀.1, -p₀.2)) (p := (p.1, -p.2))
    (hadd.trans_eq' (by dsimp only; congr 1; ring))
    (hsub.trans_eq' (by dsimp only; congr 1; ring))

/-- Lower wrap-around rose-strip inclusion in $D_a(p_0)$: when $p.1 \le p_0.1$,
$p.2 - p_0.2 \le -\pi$, and $|(p_0.1 + p_0.2) - (p.1 + p.2) - 2\pi| \le a$, one has
$p \in D_a(p_0)$. -/
theorem mem_distortionDomain_of_rose_lower {a : ℝ} {p₀ p : ℝ × ℝ}
    (ht : p.1 ≤ p₀.1) (hφ : p.2 - p₀.2 ≤ -Real.pi)
    (hrose : |(p₀.1 + p₀.2) - (p.1 + p.2) - 2 * Real.pi| ≤ a) :
    p ∈ distortionDomain a p₀ := by
  have hφ_nonpos : p.2 - p₀.2 ≤ 0 := hφ.trans (by linarith [Real.pi_pos])
  have hpi_le : Real.pi ≤ |p.2 - p₀.2| := by rw [abs_of_nonpos hφ_nonpos]; linarith
  rw [mem_distortionDomain_iff, planarSegCircleDistortion_of_pi_le hpi_le,
    abs_of_nonpos (sub_nonpos.mpr ht), abs_of_nonpos hφ_nonpos]
  exact hrose.trans_eq' (by congr 1; ring)

/-- Upper wrap-around rose-strip inclusion in $D_a(p_0)$: when $p_0.1 \le p.1$,
$\pi \le p.2 - p_0.2$, and $|(p.1 + p.2) - (p_0.1 + p_0.2) - 2\pi| \le a$, one has
$p \in D_a(p_0)$. -/
theorem mem_distortionDomain_of_rose_upper {a : ℝ} {p₀ p : ℝ × ℝ}
    (ht : p₀.1 ≤ p.1) (hφ : Real.pi ≤ p.2 - p₀.2)
    (hrose : |(p.1 + p.2) - (p₀.1 + p₀.2) - 2 * Real.pi| ≤ a) :
    p ∈ distortionDomain a p₀ := by
  rw [mem_distortionDomain_comm]
  exact mem_distortionDomain_of_rose_lower ht (by linarith) hrose

private lemma convex_two_segment_linear_le {c₁ c₂ d₁ d₂ k B : ℝ}
    {u₀ v₀ u₁ v₁ p₀ p : ℝ × ℝ}
    (hp₀ : p₀ ∈ segment ℝ u₀ v₀) (hp : p ∈ segment ℝ u₁ v₁)
    (h00 : c₁ * u₀.1 + c₂ * u₀.2 + d₁ * u₁.1 + d₂ * u₁.2 + k ≤ B)
    (h01 : c₁ * u₀.1 + c₂ * u₀.2 + d₁ * v₁.1 + d₂ * v₁.2 + k ≤ B)
    (h10 : c₁ * v₀.1 + c₂ * v₀.2 + d₁ * u₁.1 + d₂ * u₁.2 + k ≤ B)
    (h11 : c₁ * v₀.1 + c₂ * v₀.2 + d₁ * v₁.1 + d₂ * v₁.2 + k ≤ B) :
    c₁ * p₀.1 + c₂ * p₀.2 + d₁ * p.1 + d₂ * p.2 + k ≤ B := by
  obtain ⟨α₀, β₀, hα₀, hβ₀, hsum₀, rfl⟩ := hp₀
  obtain ⟨α₁, β₁, hα₁, hβ₁, hsum₁, rfl⟩ := hp
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  have hw00 := mul_le_mul_of_nonneg_left h00 (mul_nonneg hα₀ hα₁)
  have hw01 := mul_le_mul_of_nonneg_left h01 (mul_nonneg hα₀ hβ₁)
  have hw10 := mul_le_mul_of_nonneg_left h10 (mul_nonneg hβ₀ hα₁)
  have hw11 := mul_le_mul_of_nonneg_left h11 (mul_nonneg hβ₀ hβ₁)
  have hident : c₁ * (α₀ * u₀.1 + β₀ * v₀.1) + c₂ * (α₀ * u₀.2 + β₀ * v₀.2) +
      d₁ * (α₁ * u₁.1 + β₁ * v₁.1) + d₂ * (α₁ * u₁.2 + β₁ * v₁.2) + k =
      α₀ * α₁ * (c₁ * u₀.1 + c₂ * u₀.2 + d₁ * u₁.1 + d₂ * u₁.2 + k) +
        α₀ * β₁ * (c₁ * u₀.1 + c₂ * u₀.2 + d₁ * v₁.1 + d₂ * v₁.2 + k) +
        β₀ * α₁ * (c₁ * v₀.1 + c₂ * v₀.2 + d₁ * u₁.1 + d₂ * u₁.2 + k) +
        β₀ * β₁ * (c₁ * v₀.1 + c₂ * v₀.2 + d₁ * v₁.1 + d₂ * v₁.2 + k) := by
    have h0 : β₀ = 1 - α₀ := by linarith
    have h1 : β₁ = 1 - α₁ := by linarith
    subst h0 h1; ring
  have hB : α₀ * α₁ * B + α₀ * β₁ * B + β₀ * α₁ * B + β₀ * β₁ * B = B := by
    have h0 : β₀ = 1 - α₀ := by linarith
    have h1 : β₁ = 1 - α₁ := by linarith
    subst h0 h1; ring
  linarith

private lemma convex_two_segment_abs_le {c₁ c₂ d₁ d₂ k B : ℝ}
    {u₀ v₀ u₁ v₁ p₀ p : ℝ × ℝ}
    (hp₀ : p₀ ∈ segment ℝ u₀ v₀) (hp : p ∈ segment ℝ u₁ v₁)
    (h00 : |c₁ * u₀.1 + c₂ * u₀.2 + d₁ * u₁.1 + d₂ * u₁.2 + k| ≤ B)
    (h01 : |c₁ * u₀.1 + c₂ * u₀.2 + d₁ * v₁.1 + d₂ * v₁.2 + k| ≤ B)
    (h10 : |c₁ * v₀.1 + c₂ * v₀.2 + d₁ * u₁.1 + d₂ * u₁.2 + k| ≤ B)
    (h11 : |c₁ * v₀.1 + c₂ * v₀.2 + d₁ * v₁.1 + d₂ * v₁.2 + k| ≤ B) :
    |c₁ * p₀.1 + c₂ * p₀.2 + d₁ * p.1 + d₂ * p.2 + k| ≤ B := by
  refine abs_le.mpr ⟨?_, convex_two_segment_linear_le hp₀ hp
    (abs_le.mp h00).2 (abs_le.mp h01).2 (abs_le.mp h10).2 (abs_le.mp h11).2⟩
  have hneg := convex_two_segment_linear_le (c₁ := -c₁) (c₂ := -c₂) (d₁ := -d₁) (d₂ := -d₂)
    (k := -k) (B := B) hp₀ hp (by linarith [(abs_le.mp h00).1]) (by linarith [(abs_le.mp h01).1])
    (by linarith [(abs_le.mp h10).1]) (by linarith [(abs_le.mp h11).1])
  linarith

/-- Joint segment-pair convexity for the $+1$-slope orange-cross rectangle: if all four endpoint
pairs $(u_0, u_1), (u_0, v_1), (v_0, u_1), (v_0, v_1)$ satisfy the $+1$-cross inequalities, then
$p \in D_a(p_0)$ for every $p_0 \in [u_0, v_0]$ and $p \in [u_1, v_1]$. -/
theorem mem_distortionDomain_of_mem_segment_cross_pos {a : ℝ} {u₀ v₀ u₁ v₁ p₀ p : ℝ × ℝ}
    (hp₀ : p₀ ∈ segment ℝ u₀ v₀) (hp : p ∈ segment ℝ u₁ v₁)
    (hsub00 : |(u₁.1 - u₀.1) - (u₁.2 - u₀.2)| ≤ a)
    (hadd00 : |(u₁.1 - u₀.1) + (u₁.2 - u₀.2)| ≤ 2 * Real.pi + a)
    (hsub01 : |(v₁.1 - u₀.1) - (v₁.2 - u₀.2)| ≤ a)
    (hadd01 : |(v₁.1 - u₀.1) + (v₁.2 - u₀.2)| ≤ 2 * Real.pi + a)
    (hsub10 : |(u₁.1 - v₀.1) - (u₁.2 - v₀.2)| ≤ a)
    (hadd10 : |(u₁.1 - v₀.1) + (u₁.2 - v₀.2)| ≤ 2 * Real.pi + a)
    (hsub11 : |(v₁.1 - v₀.1) - (v₁.2 - v₀.2)| ≤ a)
    (hadd11 : |(v₁.1 - v₀.1) + (v₁.2 - v₀.2)| ≤ 2 * Real.pi + a) :
    p ∈ distortionDomain a p₀ := by
  refine mem_distortionDomain_of_cross_pos ?_ ?_
  · exact (convex_two_segment_abs_le (c₁ := -1) (c₂ := 1) (d₁ := 1) (d₂ := -1) (k := 0) hp₀ hp
      (by convert hsub00 using 2; ring) (by convert hsub01 using 2; ring)
      (by convert hsub10 using 2; ring) (by convert hsub11 using 2; ring)).trans_eq'
      (by congr 1; ring)
  · exact (convex_two_segment_abs_le (c₁ := -1) (c₂ := -1) (d₁ := 1) (d₂ := 1) (k := 0) hp₀ hp
      (by convert hadd00 using 2; ring) (by convert hadd01 using 2; ring)
      (by convert hadd10 using 2; ring) (by convert hadd11 using 2; ring)).trans_eq'
      (by congr 1; ring)

/-- Joint segment-pair convexity for the $-1$-slope orange-cross rectangle: if all four endpoint
pairs $(u_0, u_1), (u_0, v_1), (v_0, u_1), (v_0, v_1)$ satisfy the $-1$-cross inequalities, then
$p \in D_a(p_0)$ for every $p_0 \in [u_0, v_0]$ and $p \in [u_1, v_1]$. -/
theorem mem_distortionDomain_of_mem_segment_cross_neg {a : ℝ} {u₀ v₀ u₁ v₁ p₀ p : ℝ × ℝ}
    (hp₀ : p₀ ∈ segment ℝ u₀ v₀) (hp : p ∈ segment ℝ u₁ v₁)
    (hadd00 : |(u₁.1 - u₀.1) + (u₁.2 - u₀.2)| ≤ a)
    (hsub00 : |(u₁.1 - u₀.1) - (u₁.2 - u₀.2)| ≤ 2 * Real.pi + a)
    (hadd01 : |(v₁.1 - u₀.1) + (v₁.2 - u₀.2)| ≤ a)
    (hsub01 : |(v₁.1 - u₀.1) - (v₁.2 - u₀.2)| ≤ 2 * Real.pi + a)
    (hadd10 : |(u₁.1 - v₀.1) + (u₁.2 - v₀.2)| ≤ a)
    (hsub10 : |(u₁.1 - v₀.1) - (u₁.2 - v₀.2)| ≤ 2 * Real.pi + a)
    (hadd11 : |(v₁.1 - v₀.1) + (v₁.2 - v₀.2)| ≤ a)
    (hsub11 : |(v₁.1 - v₀.1) - (v₁.2 - v₀.2)| ≤ 2 * Real.pi + a) :
    p ∈ distortionDomain a p₀ := by
  refine mem_distortionDomain_of_cross_neg ?_ ?_
  · exact (convex_two_segment_abs_le (c₁ := -1) (c₂ := -1) (d₁ := 1) (d₂ := 1) (k := 0) hp₀ hp
      (by convert hadd00 using 2; ring) (by convert hadd01 using 2; ring)
      (by convert hadd10 using 2; ring) (by convert hadd11 using 2; ring)).trans_eq'
      (by congr 1; ring)
  · exact (convex_two_segment_abs_le (c₁ := -1) (c₂ := 1) (d₁ := 1) (d₂ := -1) (k := 0) hp₀ hp
      (by convert hsub00 using 2; ring) (by convert hsub01 using 2; ring)
      (by convert hsub10 using 2; ring) (by convert hsub11 using 2; ring)).trans_eq'
      (by congr 1; ring)

/-- Joint segment-pair convexity for the lower wrap-around rose strip: if all four endpoint pairs
satisfy the lower rose-strip inequalities, then $p \in D_a(p_0)$ for all $p_0 \in [u_0, v_0]$ and
$p \in [u_1, v_1]$. -/
theorem mem_distortionDomain_of_mem_segment_rose_lower {a : ℝ} {u₀ v₀ u₁ v₁ p₀ p : ℝ × ℝ}
    (hp₀ : p₀ ∈ segment ℝ u₀ v₀) (hp : p ∈ segment ℝ u₁ v₁)
    (ht00 : u₁.1 ≤ u₀.1) (hφ00 : u₁.2 - u₀.2 ≤ -Real.pi)
    (hrose00 : |(u₀.1 + u₀.2) - (u₁.1 + u₁.2) - 2 * Real.pi| ≤ a)
    (ht01 : v₁.1 ≤ u₀.1) (hφ01 : v₁.2 - u₀.2 ≤ -Real.pi)
    (hrose01 : |(u₀.1 + u₀.2) - (v₁.1 + v₁.2) - 2 * Real.pi| ≤ a)
    (ht10 : u₁.1 ≤ v₀.1) (hφ10 : u₁.2 - v₀.2 ≤ -Real.pi)
    (hrose10 : |(v₀.1 + v₀.2) - (u₁.1 + u₁.2) - 2 * Real.pi| ≤ a)
    (ht11 : v₁.1 ≤ v₀.1) (hφ11 : v₁.2 - v₀.2 ≤ -Real.pi)
    (hrose11 : |(v₀.1 + v₀.2) - (v₁.1 + v₁.2) - 2 * Real.pi| ≤ a) :
    p ∈ distortionDomain a p₀ := by
  refine mem_distortionDomain_of_rose_lower ?_ ?_ ?_
  · linarith [convex_two_segment_linear_le (c₁ := -1) (c₂ := 0) (d₁ := 1) (d₂ := 0) (k := 0)
      (B := 0) hp₀ hp (by linarith) (by linarith) (by linarith) (by linarith)]
  · linarith [convex_two_segment_linear_le (c₁ := 0) (c₂ := -1) (d₁ := 0) (d₂ := 1) (k := 0)
      (B := -Real.pi) hp₀ hp (by linarith) (by linarith) (by linarith) (by linarith)]
  · exact (convex_two_segment_abs_le (c₁ := 1) (c₂ := 1) (d₁ := -1) (d₂ := -1)
      (k := -2 * Real.pi) hp₀ hp
      (by convert hrose00 using 2; ring) (by convert hrose01 using 2; ring)
      (by convert hrose10 using 2; ring) (by convert hrose11 using 2; ring)).trans_eq'
      (by congr 1; ring)

/-- Joint segment-pair convexity for the upper wrap-around rose strip: if all four endpoint pairs
satisfy the upper rose-strip inequalities, then $p \in D_a(p_0)$ for all $p_0 \in [u_0, v_0]$ and
$p \in [u_1, v_1]$. -/
theorem mem_distortionDomain_of_mem_segment_rose_upper {a : ℝ} {u₀ v₀ u₁ v₁ p₀ p : ℝ × ℝ}
    (hp₀ : p₀ ∈ segment ℝ u₀ v₀) (hp : p ∈ segment ℝ u₁ v₁)
    (ht00 : u₀.1 ≤ u₁.1) (hφ00 : Real.pi ≤ u₁.2 - u₀.2)
    (hrose00 : |(u₁.1 + u₁.2) - (u₀.1 + u₀.2) - 2 * Real.pi| ≤ a)
    (ht01 : u₀.1 ≤ v₁.1) (hφ01 : Real.pi ≤ v₁.2 - u₀.2)
    (hrose01 : |(v₁.1 + v₁.2) - (u₀.1 + u₀.2) - 2 * Real.pi| ≤ a)
    (ht10 : v₀.1 ≤ u₁.1) (hφ10 : Real.pi ≤ u₁.2 - v₀.2)
    (hrose10 : |(u₁.1 + u₁.2) - (v₀.1 + v₀.2) - 2 * Real.pi| ≤ a)
    (ht11 : v₀.1 ≤ v₁.1) (hφ11 : Real.pi ≤ v₁.2 - v₀.2)
    (hrose11 : |(v₁.1 + v₁.2) - (v₀.1 + v₀.2) - 2 * Real.pi| ≤ a) :
    p ∈ distortionDomain a p₀ := by
  rw [mem_distortionDomain_comm]
  exact mem_distortionDomain_of_mem_segment_rose_lower hp hp₀
    ht00 (by linarith) hrose00 ht10 (by linarith) hrose10
    ht01 (by linarith) hrose01 ht11 (by linarith) hrose11

end PlanarDistortion

end Papers.arxiv_2101_05762

end

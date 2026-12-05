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

public import Papers.arxiv_2101_05762.HomogeneousAndRound
public import Papers.arxiv_2101_05762.IntrinsicCircle

import Papers.arxiv_2101_05762.HyperspaceAndGH
import Papers.arxiv_2101_05762.PlanarDistortion

/-!
# Short-Segment and Triple-Wrap Gromov–Hausdorff Bounds

This module formalizes Sections 6.1–6.3 (lines 635–727) of Yibo Ji and Alexey A. Tuzhilin,
*Gromov–Hausdorff Distance Between Segment and Circle* (`arXiv:2101.05762v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Roundness of $S^1$ and short-segment lower bound (``)**:
   roundness of `AddCircle (2 * Real.pi)` and the intrinsic Euclidean unit circle, failure of
   $(\lambda'/2, 2)$-homogeneity on $[0, \lambda]$ for $\lambda' > \lambda$, and
   $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) \ge \frac{\pi}{2} - \frac{\lambda}{4}$ for
   $0 \le \lambda \le 2\pi$ (in particular $0 \le \lambda < \pi$).
2. **Short-segment regime (``)**: single-wrap correspondence $R_\lambda$ of
   distortion $\pi - \frac{\lambda}{2}$ and exact evaluation
   $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) = \frac{\pi}{2} - \frac{\lambda}{4}$ for
   $0 \le \lambda \le \frac{2\pi}{3}$.
3. **Triple-wrap upper bound (`` upper bound)**: correspondence of
   $t \mapsto 3t \bmod 2\pi$ with distortion $\frac{2\pi}{3}$, giving
   $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) \le \frac{\pi}{3}$ for
   $\frac{2\pi}{3} \le \lambda \le \frac{7\pi}{6}$.

## Main declarations

- `Papers.arxiv_2101_05762.isRoundSpace_addCircle_two_pi`,
  `Papers.arxiv_2101_05762.isRoundSpace_withInducedLength_sphere1`,
  `Papers.arxiv_2101_05762.not_isSeparatedHomogeneous_Icc_of_lt`,
  `Papers.arxiv_2101_05762.pi_div_two_sub_le_ghDist_Icc_addCircle_of_le_two_pi`,
  `Papers.arxiv_2101_05762.pi_div_two_sub_le_ghDist_Icc_sphere1_of_le_two_pi`,
  `Papers.arxiv_2101_05762.pi_div_two_sub_le_ghDist_Icc_addCircle`,
  `Papers.arxiv_2101_05762.pi_div_two_sub_le_ghDist_Icc_sphere1`.
- `Papers.arxiv_2101_05762.shortSegCircleMap`,
  `Papers.arxiv_2101_05762.shortSegCorrespondence`,
  `Papers.arxiv_2101_05762.isCorrespondence_shortSegCorrespondence`,
  `Papers.arxiv_2101_05762.distortion_shortSegCorrespondence_le`,
  `Papers.arxiv_2101_05762.distortion_shortSegCorrespondence_eq`,
  `Papers.arxiv_2101_05762.ghDist_Icc_addCircle_eq_of_le_two_pi_div_three`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_eq_of_le_two_pi_div_three`.
- `Papers.arxiv_2101_05762.tripleWrapCircleMap`,
  `Papers.arxiv_2101_05762.tripleWrapCorrespondence`,
  `Papers.arxiv_2101_05762.isCorrespondence_tripleWrapCorrespondence`,
  `Papers.arxiv_2101_05762.distortion_tripleWrapCorrespondence_le`,
  `Papers.arxiv_2101_05762.distortion_tripleWrapCorrespondence_eq`,
  `Papers.arxiv_2101_05762.ghDist_Icc_addCircle_le_pi_div_three_of_le_seven_pi_div_six`,
  `Papers.arxiv_2101_05762.ghDist_Icc_sphere1_le_pi_div_three_of_le_seven_pi_div_six`.

## Source correspondence

In `JiTuzhilin.tex` (`arXiv:2101.05762v1`, inside
`Papers.arxiv_2101_05762`):
- `` (lines 641–654): `isRoundSpace_addCircle_two_pi`,
  `isRoundSpace_withInducedLength_sphere1`, `not_isSeparatedHomogeneous_Icc_of_lt`,
  `pi_div_two_sub_le_ghDist_Icc_sphere1`,
  `pi_div_two_sub_le_toReal_correspondenceEGHDist_Icc_sphere1`.
- `` (lines 656–693): `shortSegCorrespondence`,
  `distortion_shortSegCorrespondence_eq`, `ghDist_Icc_sphere1_eq_of_le_two_pi_div_three`,
  `toReal_correspondenceEGHDist_Icc_sphere1_eq_of_le_two_pi_div_three`.
- `` upper bound (lines 703–726): `tripleWrapCorrespondence`,
  `distortion_tripleWrapCorrespondence_eq`,
  `ghDist_Icc_sphere1_le_pi_div_three_of_le_seven_pi_div_six`,
  `toReal_correspondenceEGHDist_Icc_sphere1_le_of_le_seven_pi_div_six`.

## Formalization Notes

Minor proof-prose typographical note (not affecting any theorem statement): in
`` (line 703 of `JiTuzhilin.tex`), the prose writes
$\gamma : t \mapsto e^{3\pi i t}$ and $t \mapsto 3\pi t$, whereas lines 705–725 compute with the
intended angular map $\gamma : t \mapsto e^{3 i t}$ (`tripleWrapCircleMap`), which is surjective
for $3\lambda \ge 2\pi$ ($\lambda \ge 2\pi/3$).
-/

public section

namespace Papers.arxiv_2101_05762

open GromovHausdorff Metric Set
open scoped ENNReal NNReal Topology Papers.arxiv_2101_05762

/-! ### Roundness of $S^1$ and Short-Segment Lower Bound (``) -/

section RoundLowerBound

/-- The quotient circle `AddCircle (2 * Real.pi)` of diameter $\pi$ is a round metric space. -/
theorem isRoundSpace_addCircle_two_pi : IsRoundSpace (AddCircle (2 * Real.pi)) := by
  rw [isRoundSpace_iff, ediam_addCircle_two_pi]
  intro b hb hbπ
  have hb_lt : b < Real.pi := (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mp hbπ
  rw [isSeparatedHomogeneous_two_iff hb]
  intro x
  refine ⟨addCircleAntipodeIsometryEquiv x, ?_⟩
  rw [dist_comm, dist_addCircleAntipodeIsometryEquiv_self]
  exact hb_lt.le

/-- The intrinsic Euclidean unit circle `WithInducedLength (Metric.sphere 0 1)` is a round metric
space. -/
theorem isRoundSpace_withInducedLength_sphere1 :
    IsRoundSpace (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  (isRoundSpace_isometryEquiv_iff withInducedLengthSphere1IsometryEquivAddCircle).mpr
    isRoundSpace_addCircle_two_pi

/-- For $0 \le \lambda < \lambda'$, the compact real segment $[0, \lambda]$ is not
$(\lambda'/2, 2)$-homogeneous, witnessed by its midpoint $\lambda/2$. -/
theorem not_isSeparatedHomogeneous_Icc_of_lt {l l' : ℝ} (hl₀ : 0 ≤ l) (hll' : l < l') :
    ¬ IsSeparatedHomogeneous (l' / 2) 2 (Set.Icc (0 : ℝ) l) := by
  intro h
  have htwo := (isSeparatedHomogeneous_two_iff (by linarith : 0 < l' / 2)).mp h
  obtain ⟨y, hy⟩ := htwo ⟨l / 2, by linarith, by linarith⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hy
  have hle : |l / 2 - (y : ℝ)| ≤ l / 2 := abs_le.mpr ⟨by linarith [y.2.2], by linarith [y.2.1]⟩
  linarith

/-- For $0 \le \lambda \le 2\pi$, the Gromov–Hausdorff distance between $[0, \lambda]$ and
`AddCircle (2 * Real.pi)` is at least $\frac{\pi}{2} - \frac{\lambda}{4}$. -/
theorem pi_div_two_sub_le_ghDist_Icc_addCircle_of_le_two_pi {l : ℝ} [hl₀ : Fact (0 ≤ l)]
    (hl : l ≤ 2 * Real.pi) :
    Real.pi / 2 - l / 4 ≤ ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) := by
  have hgh_nonneg : 0 ≤ ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) := dist_nonneg
  rcases hl.eq_or_lt with rfl | hlt
  · linarith
  · by_contra! hcontra
    set g := ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi))
    let l' : ℝ := Real.pi + l / 2 - 2 * g
    have hll' : l < l' := by dsimp only [l']; linarith
    have hl'_pos : 0 < l' / 2 := by linarith [hl₀.out]
    have hl'_diam : l' / 2 < Metric.diam (Set.univ : Set (AddCircle (2 * Real.pi))) := by
      rw [diam_addCircle_two_pi]; dsimp only [l']; linarith
    have hround := diam_sub_le_two_mul_ghDist_of_isRoundSpace
      isRoundSpace_addCircle_two_pi hl'_pos hl'_diam
      (not_isSeparatedHomogeneous_Icc_of_lt hl₀.out hll')
    have hcomm : ghDist (AddCircle (2 * Real.pi)) (Set.Icc (0 : ℝ) l) = g := by
      rw [ghDist_eq_toReal_correspondenceEGHDist, Metric.correspondenceEGHDist_comm,
        ← ghDist_eq_toReal_correspondenceEGHDist]
    rw [diam_addCircle_two_pi, hcomm] at hround
    dsimp only [l'] at hround
    linarith

/-- For $0 \le \lambda \le 2\pi$, the Gromov–Hausdorff distance between $[0, \lambda]$ and the
intrinsic Euclidean unit circle is at least $\frac{\pi}{2} - \frac{\lambda}{4}$. -/
theorem pi_div_two_sub_le_ghDist_Icc_sphere1_of_le_two_pi {l : ℝ} [Fact (0 ≤ l)]
    (hl : l ≤ 2 * Real.pi) :
    Real.pi / 2 - l / 4 ≤
      ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  rw [ghDist_withInducedLength_sphere1_right]
  exact pi_div_two_sub_le_ghDist_Icc_addCircle_of_le_two_pi hl

/-- For $0 \le \lambda < \pi$, $\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) \ge
\frac{\pi}{2} - \frac{\lambda}{4}$. -/
theorem pi_div_two_sub_le_ghDist_Icc_addCircle {l : ℝ} [Fact (0 ≤ l)] (hl : l < Real.pi) :
    Real.pi / 2 - l / 4 ≤ ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) :=
  pi_div_two_sub_le_ghDist_Icc_addCircle_of_le_two_pi (by linarith [Real.pi_pos])

/-- For $0 \le \lambda < \pi$, $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) \ge
\frac{\pi}{2} - \frac{\lambda}{4}$. -/
theorem pi_div_two_sub_le_ghDist_Icc_sphere1 {l : ℝ} [Fact (0 ≤ l)] (hl : l < Real.pi) :
    Real.pi / 2 - l / 4 ≤
      ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  rw [ghDist_withInducedLength_sphere1_right]
  exact pi_div_two_sub_le_ghDist_Icc_addCircle hl

/-- Real correspondence Gromov–Hausdorff lower bound for $[0, \lambda]$ and
`AddCircle (2 * Real.pi)` when $0 \le \lambda \le 2\pi$. -/
theorem pi_div_two_sub_le_toReal_correspondenceEGHDist_Icc_addCircle_of_le_two_pi
    {l : ℝ} (hl₀ : 0 ≤ l) (hl : l ≤ 2 * Real.pi) :
    Real.pi / 2 - l / 4 ≤
      (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi))).toReal := by
  have : Fact (0 ≤ l) := ⟨hl₀⟩
  rw [← ghDist_eq_toReal_correspondenceEGHDist]
  exact pi_div_two_sub_le_ghDist_Icc_addCircle_of_le_two_pi hl

/-- Real correspondence Gromov–Hausdorff lower bound for $[0, \lambda]$ and $S^1$ when
$0 \le \lambda \le 2\pi$. -/
theorem pi_div_two_sub_le_toReal_correspondenceEGHDist_Icc_sphere1_of_le_two_pi
    {l : ℝ} (hl₀ : 0 ≤ l) (hl : l ≤ 2 * Real.pi) :
    Real.pi / 2 - l / 4 ≤
      (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal := by
  rw [correspondenceEGHDist_withInducedLength_sphere1_right]
  exact pi_div_two_sub_le_toReal_correspondenceEGHDist_Icc_addCircle_of_le_two_pi hl₀ hl

/-- Real correspondence Gromov–Hausdorff lower bound for $[0, \lambda]$ and
`AddCircle (2 * Real.pi)` when $0 \le \lambda < \pi$. -/
theorem pi_div_two_sub_le_toReal_correspondenceEGHDist_Icc_addCircle
    {l : ℝ} (hl₀ : 0 ≤ l) (hl : l < Real.pi) :
    Real.pi / 2 - l / 4 ≤
      (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi))).toReal :=
  pi_div_two_sub_le_toReal_correspondenceEGHDist_Icc_addCircle_of_le_two_pi hl₀
    (by linarith [Real.pi_pos])

/-- Real correspondence Gromov–Hausdorff lower bound for $[0, \lambda]$ and $S^1$ when
$0 \le \lambda < \pi$. -/
theorem pi_div_two_sub_le_toReal_correspondenceEGHDist_Icc_sphere1
    {l : ℝ} (hl₀ : 0 ≤ l) (hl : l < Real.pi) :
    Real.pi / 2 - l / 4 ≤
      (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal := by
  rw [correspondenceEGHDist_withInducedLength_sphere1_right]
  exact pi_div_two_sub_le_toReal_correspondenceEGHDist_Icc_addCircle hl₀ hl

end RoundLowerBound

/-! ### Short-Segment Regime ($0 \le \lambda \le \frac{2\pi}{3}$, ``) -/

section ShortSegmentRegime

/-- Uniform angular-rescaling map $\gamma_\lambda : [0, \lambda] \to \mathrm{AddCircle}(2\pi)$
sending $t \mapsto \frac{2\pi}{\lambda} t \bmod 2\pi$. -/
noncomputable def shortSegCircleMap (l : ℝ) (t : Set.Icc (0 : ℝ) l) : AddCircle (2 * Real.pi) :=
  ((2 * Real.pi / l * (t : ℝ) : ℝ) : AddCircle (2 * Real.pi))

/-- Equational unfolding of `shortSegCircleMap`. -/
theorem shortSegCircleMap_def (l : ℝ) (t : Set.Icc (0 : ℝ) l) :
    shortSegCircleMap l t = ((2 * Real.pi / l * (t : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by rfl

/-- Evaluation of `shortSegCircleMap`. -/
@[simp, grind =]
theorem shortSegCircleMap_apply (l : ℝ) (t : Set.Icc (0 : ℝ) l) :
    shortSegCircleMap l t = ((2 * Real.pi / l * (t : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by rfl

/-- Short-segment correspondence $R_\lambda \subseteq [0, \lambda] \times \mathrm{AddCircle}(2\pi)$:
equal to the full product when $\lambda = 0$ and to the graph of `shortSegCircleMap l` when
$\lambda \ne 0$. -/
noncomputable def shortSegCorrespondence (l : ℝ) :
    Set (Set.Icc (0 : ℝ) l × AddCircle (2 * Real.pi)) :=
  if l = 0 then Set.univ else {p | p.2 = shortSegCircleMap l p.1}

/-- Equational unfolding of `shortSegCorrespondence`. -/
theorem shortSegCorrespondence_def (l : ℝ) :
    shortSegCorrespondence l =
      if l = 0 then Set.univ else {p | p.2 = shortSegCircleMap l p.1} := by rfl

/-- Membership characterization for `shortSegCorrespondence`. -/
@[simp, grind =]
theorem mem_shortSegCorrespondence_iff {l : ℝ}
    {p : Set.Icc (0 : ℝ) l × AddCircle (2 * Real.pi)} :
    p ∈ shortSegCorrespondence l ↔ l = 0 ∨ p.2 = shortSegCircleMap l p.1 := by
  rw [shortSegCorrespondence_def]
  split_ifs with hl <;> simp [hl]

/-- At $\lambda = 0$, `shortSegCorrespondence 0` is `Set.univ`. -/
theorem shortSegCorrespondence_zero : shortSegCorrespondence 0 = Set.univ := by
  simp [shortSegCorrespondence_def]

/-- For $\lambda \ne 0$, `shortSegCorrespondence l` is the graph of `shortSegCircleMap l`. -/
theorem shortSegCorrespondence_of_ne_zero {l : ℝ} (hl : l ≠ 0) :
    shortSegCorrespondence l = {p | p.2 = shortSegCircleMap l p.1} := by
  simp [shortSegCorrespondence_def, hl]

/-- For every $\lambda \ge 0$, `shortSegCorrespondence l` is a metric correspondence between
$[0, \lambda]$ and `AddCircle (2 * Real.pi)`. -/
theorem isCorrespondence_shortSegCorrespondence {l : ℝ} (hl₀ : 0 ≤ l) :
    Metric.IsCorrespondence (shortSegCorrespondence l) := by
  rw [Metric.isCorrespondence_iff]
  rcases hl₀.eq_or_lt with rfl | hl_pos
  · exact ⟨fun _ ↦ ⟨0, mem_shortSegCorrespondence_iff.mpr (Or.inl rfl)⟩,
      fun _ ↦ ⟨⟨0, le_rfl, le_rfl⟩, mem_shortSegCorrespondence_iff.mpr (Or.inl rfl)⟩⟩
  · refine ⟨fun t ↦ ⟨shortSegCircleMap l t, mem_shortSegCorrespondence_iff.mpr (Or.inr rfl)⟩,
      fun u ↦ ?_⟩
    obtain ⟨θ, hθ, hθu⟩ := exists_coe_mem_Icc_zero_two_pi u
    have ht₀ : 0 ≤ l / (2 * Real.pi) * θ :=
      mul_nonneg (div_nonneg hl₀ Real.two_pi_pos.le) hθ.1
    have htl : l / (2 * Real.pi) * θ ≤ l := by
      have hmul : l / (2 * Real.pi) * θ ≤ l / (2 * Real.pi) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hθ.2 (div_nonneg hl₀ Real.two_pi_pos.le)
      rwa [div_mul_cancel₀ l Real.two_pi_pos.ne'] at hmul
    refine ⟨⟨l / (2 * Real.pi) * θ, ht₀, htl⟩, mem_shortSegCorrespondence_iff.mpr (Or.inr ?_)⟩
    rw [shortSegCircleMap_apply]
    have heq : 2 * Real.pi / l * (l / (2 * Real.pi) * θ) = θ := by
      field_simp [hl_pos.ne', Real.two_pi_pos.ne']
    rw [heq, hθu]

private lemma edistortion_shortSegCorrespondence_le {l : ℝ} (hl₀ : 0 ≤ l)
    (hl : l ≤ 2 * Real.pi / 3) :
    Metric.edistortion (shortSegCorrespondence l) ≤ ENNReal.ofReal (Real.pi - l / 2) := by
  rw [Metric.edistortion_le_iff]
  rintro ⟨t₁, u₁⟩ hp ⟨t₂, u₂⟩ hq
  rcases hl₀.eq_or_lt with rfl | hl_pos
  · have ht₁ : (t₁ : ℝ) = 0 := le_antisymm t₁.2.2 t₁.2.1
    have ht₂ : (t₂ : ℝ) = 0 := le_antisymm t₂.2.2 t₂.2.1
    have hdist_t : dist t₁ t₂ = 0 := by rw [Subtype.dist_eq, ht₁, ht₂, dist_self]
    rw [hdist_t, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg,
      ← edist_dist, show Real.pi - (0 : ℝ) / 2 = Real.pi by ring, ← ediam_addCircle_two_pi]
    exact Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)
  · have hp' : u₁ = shortSegCircleMap l t₁ :=
      (mem_shortSegCorrespondence_iff.mp hp).resolve_left hl_pos.ne'
    have hq' : u₂ = shortSegCircleMap l t₂ :=
      (mem_shortSegCorrespondence_iff.mp hq).resolve_left hl_pos.ne'
    subst hp' hq'
    set s : ℝ := |(t₁ : ℝ) - (t₂ : ℝ)|
    have hs₀ : 0 ≤ s := abs_nonneg _
    have hsl : s ≤ l := abs_le.mpr ⟨by linarith [t₁.2.1, t₂.2.2], by linarith [t₁.2.2, t₂.2.1]⟩
    set w : ℝ := 2 * Real.pi / l * s
    have hwl : w * l = 2 * Real.pi * s := by
      dsimp only [w]
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hl_pos.ne']
    have hw₀ : 0 ≤ w := mul_nonneg (div_nonneg Real.two_pi_pos.le hl₀) hs₀
    have hw_le : w ≤ 2 * Real.pi := by
      refine le_of_mul_le_mul_right ?_ hl_pos
      rw [hwl]
      exact mul_le_mul_of_nonneg_left hsl Real.two_pi_pos.le
    have habs_map : |2 * Real.pi / l * (t₁ : ℝ) - 2 * Real.pi / l * (t₂ : ℝ)| = w := by
      rw [← mul_sub, abs_mul, abs_of_pos (div_pos Real.two_pi_pos hl_pos)]
    have hdist_u : dist (shortSegCircleMap l t₁) (shortSegCircleMap l t₂) =
        min w (2 * Real.pi - w) := by
      rw [shortSegCircleMap_apply, shortSegCircleMap_apply,
        dist_addCircle_coe_eq_min_of_abs_sub_le_two_pi (habs_map ▸ hw_le), habs_map]
    rw [edist_dist, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hdist_u]
    change ENNReal.ofReal |s - min w (2 * Real.pi - w)| ≤ ENNReal.ofReal (Real.pi - l / 2)
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total s (l / 2) with hs_half | hs_half
    · have hw_pi : w ≤ Real.pi := le_of_mul_le_mul_right (by nlinarith [Real.pi_pos]) hl_pos
      rw [min_eq_left (by linarith), abs_le]
      exact ⟨le_of_mul_le_mul_right (by nlinarith [Real.pi_pos]) hl_pos,
        le_of_mul_le_mul_right (by nlinarith [Real.pi_pos]) hl_pos⟩
    · have hw_pi : Real.pi ≤ w := le_of_mul_le_mul_right (by nlinarith [Real.pi_pos]) hl_pos
      rw [min_eq_right (by linarith), abs_le]
      exact ⟨le_of_mul_le_mul_right (by nlinarith [Real.pi_pos]) hl_pos,
        le_of_mul_le_mul_right (by nlinarith [Real.pi_pos]) hl_pos⟩

/-- For $0 \le \lambda \le \frac{2\pi}{3}$, the real distortion of `shortSegCorrespondence l` is at
most $\pi - \frac{\lambda}{2}$. -/
theorem distortion_shortSegCorrespondence_le {l : ℝ} (hl₀ : 0 ≤ l) (hl : l ≤ 2 * Real.pi / 3) :
    Metric.distortion (shortSegCorrespondence l) ≤ Real.pi - l / 2 := by
  rw [Metric.distortion_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (edistortion_shortSegCorrespondence_le hl₀ hl)).trans_eq
    (ENNReal.toReal_ofReal (by linarith [Real.pi_pos]))

/-- For $0 \le \lambda \le \frac{2\pi}{3}$, the real distortion of `shortSegCorrespondence l` equals
$\pi - \frac{\lambda}{2}$. -/
theorem distortion_shortSegCorrespondence_eq {l : ℝ} (hl₀ : 0 ≤ l) (hl : l ≤ 2 * Real.pi / 3) :
    Metric.distortion (shortSegCorrespondence l) = Real.pi - l / 2 := by
  have : Fact (0 ≤ l) := ⟨hl₀⟩
  have hle := distortion_shortSegCorrespondence_le hl₀ hl
  have hgh_le := ghDist_le_half_distortion (isCorrespondence_shortSegCorrespondence hl₀)
  have hgh_ge := pi_div_two_sub_le_ghDist_Icc_addCircle (l := l) (by linarith [Real.pi_pos])
  linarith

/-- For $0 \le \lambda \le \frac{2\pi}{3}$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) =
\frac{\pi}{2} - \frac{\lambda}{4}$. -/
theorem ghDist_Icc_addCircle_eq_of_le_two_pi_div_three {l : ℝ} [hl₀ : Fact (0 ≤ l)]
    (hl : l ≤ 2 * Real.pi / 3) :
    ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) = Real.pi / 2 - l / 4 := by
  refine le_antisymm ?_ (pi_div_two_sub_le_ghDist_Icc_addCircle (by linarith [Real.pi_pos]))
  linarith [ghDist_le_half_distortion (isCorrespondence_shortSegCorrespondence hl₀.out),
    distortion_shortSegCorrespondence_le hl₀.out hl]

/-- For $0 \le \lambda \le \frac{2\pi}{3}$, $\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) =
\frac{\pi}{2} - \frac{\lambda}{4}$. -/
theorem ghDist_Icc_sphere1_eq_of_le_two_pi_div_three {l : ℝ} [Fact (0 ≤ l)]
    (hl : l ≤ 2 * Real.pi / 3) :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      Real.pi / 2 - l / 4 := by
  rw [ghDist_withInducedLength_sphere1_right]
  exact ghDist_Icc_addCircle_eq_of_le_two_pi_div_three hl

/-- Real correspondence Gromov–Hausdorff evaluation for $[0, \lambda]$ and `AddCircle (2 * Real.pi)`
when $0 \le \lambda \le \frac{2\pi}{3}$. -/
theorem toReal_correspondenceEGHDist_Icc_addCircle_eq_of_le_two_pi_div_three
    {l : ℝ} (hl₀ : 0 ≤ l) (hl : l ≤ 2 * Real.pi / 3) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi))).toReal =
      Real.pi / 2 - l / 4 := by
  have : Fact (0 ≤ l) := ⟨hl₀⟩
  rw [← ghDist_eq_toReal_correspondenceEGHDist]
  exact ghDist_Icc_addCircle_eq_of_le_two_pi_div_three hl

/-- Real correspondence Gromov–Hausdorff evaluation for $[0, \lambda]$ and $S^1$ when
$0 \le \lambda \le \frac{2\pi}{3}$. -/
theorem toReal_correspondenceEGHDist_Icc_sphere1_eq_of_le_two_pi_div_three
    {l : ℝ} (hl₀ : 0 ≤ l) (hl : l ≤ 2 * Real.pi / 3) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal =
      Real.pi / 2 - l / 4 := by
  rw [correspondenceEGHDist_withInducedLength_sphere1_right]
  exact toReal_correspondenceEGHDist_Icc_addCircle_eq_of_le_two_pi_div_three hl₀ hl

end ShortSegmentRegime

/-! ### Triple-Wrap Upper Bound ($\frac{2\pi}{3} \le \lambda \le \frac{7\pi}{6}$) -/

section TripleWrap

/-- Triple-speed angular map $[0, \lambda] \to \mathrm{AddCircle}(2\pi)$ sending
$t \mapsto 3t \bmod 2\pi$. -/
noncomputable def tripleWrapCircleMap (l : ℝ) (t : Set.Icc (0 : ℝ) l) : AddCircle (2 * Real.pi) :=
  ((3 * (t : ℝ) : ℝ) : AddCircle (2 * Real.pi))

/-- Equational unfolding of `tripleWrapCircleMap`. -/
theorem tripleWrapCircleMap_def (l : ℝ) (t : Set.Icc (0 : ℝ) l) :
    tripleWrapCircleMap l t = ((3 * (t : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by rfl

/-- Evaluation of `tripleWrapCircleMap`. -/
@[simp, grind =]
theorem tripleWrapCircleMap_apply (l : ℝ) (t : Set.Icc (0 : ℝ) l) :
    tripleWrapCircleMap l t = ((3 * (t : ℝ) : ℝ) : AddCircle (2 * Real.pi)) := by rfl

/-- Graph relation of `tripleWrapCircleMap l` in $[0, \lambda] \times \mathrm{AddCircle}(2\pi)$. -/
def tripleWrapCorrespondence (l : ℝ) :
    Set (Set.Icc (0 : ℝ) l × AddCircle (2 * Real.pi)) :=
  {p | p.2 = tripleWrapCircleMap l p.1}

/-- Equational unfolding of `tripleWrapCorrespondence`. -/
theorem tripleWrapCorrespondence_def (l : ℝ) :
    tripleWrapCorrespondence l = {p | p.2 = tripleWrapCircleMap l p.1} := by rfl

/-- Membership characterization for `tripleWrapCorrespondence`. -/
@[simp, grind =]
theorem mem_tripleWrapCorrespondence_iff {l : ℝ}
    {p : Set.Icc (0 : ℝ) l × AddCircle (2 * Real.pi)} :
    p ∈ tripleWrapCorrespondence l ↔ p.2 = tripleWrapCircleMap l p.1 := Iff.rfl

/-- Whenever $\lambda \ge \frac{2\pi}{3}$, `tripleWrapCorrespondence l` is a metric correspondence
between $[0, \lambda]$ and `AddCircle (2 * Real.pi)`. -/
theorem isCorrespondence_tripleWrapCorrespondence {l : ℝ} (hl₁ : 2 * Real.pi / 3 ≤ l) :
    Metric.IsCorrespondence (tripleWrapCorrespondence l) := by
  rw [Metric.isCorrespondence_iff]
  refine ⟨fun t ↦ ⟨tripleWrapCircleMap l t, rfl⟩, fun u ↦ ?_⟩
  obtain ⟨θ, hθ, hθu⟩ := exists_coe_mem_Icc_zero_two_pi u
  refine ⟨⟨θ / 3, by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
  rw [mem_tripleWrapCorrespondence_iff, tripleWrapCircleMap_apply]
  have heq : (3 : ℝ) * (θ / 3) = θ := by ring
  rw [heq, hθu]

private lemma norm_three_mul_sub_le {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 7 * Real.pi / 6) :
    |s - ‖((3 * s : ℝ) : AddCircle (2 * Real.pi))‖| ≤ 2 * Real.pi / 3 := by
  have hnorm_of_Icc : ∀ {y : ℝ}, 0 ≤ y → y ≤ Real.pi →
      ‖(y : AddCircle (2 * Real.pi))‖ = y := fun {y} hy₀ hyπ ↦ by
    rw [(AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr, abs_of_nonneg hy₀]
    rw [abs_of_nonneg hy₀, abs_of_pos Real.two_pi_pos]
    linarith
  rcases le_total s (Real.pi / 3) with h1 | h1
  · rw [hnorm_of_Icc (by linarith) (by linarith), abs_le]
    exact ⟨by linarith, by linarith⟩
  · rcases le_total s (2 * Real.pi / 3) with h2 | h2
    · have hcoe : ((3 * s : ℝ) : AddCircle (2 * Real.pi)) =
          -(((2 * Real.pi - 3 * s : ℝ) : AddCircle (2 * Real.pi))) := by
        conv_lhs => rw [show (3 * s : ℝ) = 2 * Real.pi - (2 * Real.pi - 3 * s) by ring]
        rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]
      rw [hcoe, norm_neg, hnorm_of_Icc (by linarith) (by linarith), abs_le]
      exact ⟨by linarith, by linarith⟩
    · rcases le_total s Real.pi with h3 | h3
      · have hcoe : ((3 * s : ℝ) : AddCircle (2 * Real.pi)) =
            ((3 * s - 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
          conv_lhs => rw [show (3 * s : ℝ) = (3 * s - 2 * Real.pi) + 2 * Real.pi by ring]
          rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
        rw [hcoe, hnorm_of_Icc (by linarith) (by linarith), abs_le]
        exact ⟨by linarith, by linarith⟩
      · have hcoe : ((3 * s : ℝ) : AddCircle (2 * Real.pi)) =
            -(((4 * Real.pi - 3 * s : ℝ) : AddCircle (2 * Real.pi))) := by
          conv_lhs =>
            rw [show (3 * s : ℝ) = (2 * Real.pi + 2 * Real.pi) - (4 * Real.pi - 3 * s) by ring]
          rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero,
            zero_sub]
        rw [hcoe, norm_neg, hnorm_of_Icc (by linarith) (by linarith), abs_le]
        exact ⟨by linarith, by linarith⟩

private lemma edistortion_tripleWrapCorrespondence_le {l : ℝ} (hl₂ : l ≤ 7 * Real.pi / 6) :
    Metric.edistortion (tripleWrapCorrespondence l) ≤ ENNReal.ofReal (2 * Real.pi / 3) := by
  rw [Metric.edistortion_le_iff]
  rintro ⟨t₁, u₁⟩ hp ⟨t₂, u₂⟩ hq
  rw [mem_tripleWrapCorrespondence_iff] at hp hq
  dsimp only at hp hq
  subst hp hq
  set s : ℝ := |(t₁ : ℝ) - (t₂ : ℝ)|
  have hs₀ : 0 ≤ s := abs_nonneg _
  have hsl : s ≤ 7 * Real.pi / 6 :=
    (abs_le.mpr ⟨by linarith [t₁.2.1, t₂.2.2], by linarith [t₁.2.2, t₂.2.1]⟩).trans hl₂
  have hdist_u : dist (tripleWrapCircleMap l t₁) (tripleWrapCircleMap l t₂) =
      ‖((3 * s : ℝ) : AddCircle (2 * Real.pi))‖ := by
    rw [tripleWrapCircleMap_apply, tripleWrapCircleMap_apply, dist_eq_norm,
      ← QuotientAddGroup.mk_sub]
    rcases le_total 0 ((t₁ : ℝ) - (t₂ : ℝ)) with hpos | hneg
    · have heq : 3 * (t₁ : ℝ) - 3 * (t₂ : ℝ) = 3 * s := by
        dsimp only [s]; rw [abs_of_nonneg hpos]; ring
      rw [heq]
    · have heq : 3 * (t₁ : ℝ) - 3 * (t₂ : ℝ) = -(3 * s) := by
        dsimp only [s]; rw [abs_of_nonpos hneg]; ring
      rw [heq, QuotientAddGroup.mk_neg, norm_neg]
  rw [edist_dist, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hdist_u]
  exact ENNReal.ofReal_le_ofReal (norm_three_mul_sub_le hs₀ hsl)

/-- For $\lambda \le \frac{7\pi}{6}$, the real distortion of `tripleWrapCorrespondence l` is at most
$\frac{2\pi}{3}$. -/
theorem distortion_tripleWrapCorrespondence_le {l : ℝ} (hl₂ : l ≤ 7 * Real.pi / 6) :
    Metric.distortion (tripleWrapCorrespondence l) ≤ 2 * Real.pi / 3 := by
  rw [Metric.distortion_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (edistortion_tripleWrapCorrespondence_le hl₂)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- For $\frac{2\pi}{3} \le \lambda \le \frac{7\pi}{6}$, the real distortion of
`tripleWrapCorrespondence l` equals $\frac{2\pi}{3}$. -/
theorem distortion_tripleWrapCorrespondence_eq {l : ℝ} (hl₁ : 2 * Real.pi / 3 ≤ l)
    (hl₂ : l ≤ 7 * Real.pi / 6) :
    Metric.distortion (tripleWrapCorrespondence l) = 2 * Real.pi / 3 := by
  refine le_antisymm (distortion_tripleWrapCorrespondence_le hl₂) ?_
  let t₀ : Set.Icc (0 : ℝ) l := ⟨0, le_rfl, by linarith [Real.pi_pos]⟩
  let t₁ : Set.Icc (0 : ℝ) l := ⟨Real.pi / 3, by positivity, by linarith [Real.pi_pos]⟩
  have hfin : Metric.edistortion (tripleWrapCorrespondence l) ≠ ⊤ :=
    Metric.edistortion_ne_top_of_compactSpace _
  have habs := Metric.abs_dist_sub_le_distortion hfin
    (p := (t₁, tripleWrapCircleMap l t₁)) (q := (t₀, tripleWrapCircleMap l t₀)) rfl rfl
  have hdt : dist t₁ t₀ = Real.pi / 3 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp only [t₀, t₁]
    rw [sub_zero, abs_of_pos (by positivity)]
  have hdu : dist (tripleWrapCircleMap l t₁) (tripleWrapCircleMap l t₀) = Real.pi := by
    rw [tripleWrapCircleMap_apply, tripleWrapCircleMap_apply]
    dsimp only [t₀, t₁]
    have h3 : (3 : ℝ) * (Real.pi / 3) = Real.pi := by ring
    have h0 : (3 : ℝ) * 0 = 0 := by ring
    rw [h3, h0, QuotientAddGroup.mk_zero]
    simpa only [zero_add] using dist_addCircle_add_coe_of_mem_Icc Real.pi_nonneg le_rfl 0
  change |dist t₁ t₀ - dist (tripleWrapCircleMap l t₁) (tripleWrapCircleMap l t₀)| ≤ _ at habs
  rw [hdt, hdu, show Real.pi / 3 - Real.pi = -(2 * Real.pi / 3) by ring, abs_neg,
    abs_of_pos (by positivity)] at habs
  exact habs

/-- For $\frac{2\pi}{3} \le \lambda \le \frac{7\pi}{6}$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], \mathrm{AddCircle}(2\pi)) \le \frac{\pi}{3}$. -/
theorem ghDist_Icc_addCircle_le_pi_div_three_of_le_seven_pi_div_six {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 7 * Real.pi / 6) :
    ghDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi)) ≤ Real.pi / 3 := by
  linarith [ghDist_le_half_distortion (isCorrespondence_tripleWrapCorrespondence hl₁),
    distortion_tripleWrapCorrespondence_le hl₂]

/-- For $\frac{2\pi}{3} \le \lambda \le \frac{7\pi}{6}$,
$\mathrm{d}_{\mathrm{GH}}([0, \lambda], S^1) \le \frac{\pi}{3}$. -/
theorem ghDist_Icc_sphere1_le_pi_div_three_of_le_seven_pi_div_six {l : ℝ} [Fact (0 ≤ l)]
    (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 7 * Real.pi / 6) :
    ghDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ≤
      Real.pi / 3 := by
  rw [ghDist_withInducedLength_sphere1_right]
  exact ghDist_Icc_addCircle_le_pi_div_three_of_le_seven_pi_div_six hl₁ hl₂

/-- Real correspondence Gromov–Hausdorff upper bound $\le \frac{\pi}{3}$ for $[0, \lambda]$ and
`AddCircle (2 * Real.pi)` when $\frac{2\pi}{3} \le \lambda \le \frac{7\pi}{6}$. -/
theorem toReal_correspondenceEGHDist_Icc_addCircle_le_of_le_seven_pi_div_six
    {l : ℝ} (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 7 * Real.pi / 6) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l) (AddCircle (2 * Real.pi))).toReal ≤
      Real.pi / 3 := by
  have : Fact (0 ≤ l) := ⟨by linarith [Real.pi_pos]⟩
  rw [← ghDist_eq_toReal_correspondenceEGHDist]
  exact ghDist_Icc_addCircle_le_pi_div_three_of_le_seven_pi_div_six hl₁ hl₂

/-- Real correspondence Gromov–Hausdorff upper bound $\le \frac{\pi}{3}$ for $[0, \lambda]$ and
$S^1$ when $\frac{2\pi}{3} \le \lambda \le \frac{7\pi}{6}$. -/
theorem toReal_correspondenceEGHDist_Icc_sphere1_le_of_le_seven_pi_div_six
    {l : ℝ} (hl₁ : 2 * Real.pi / 3 ≤ l) (hl₂ : l ≤ 7 * Real.pi / 6) :
    (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) l)
        (WithInducedLength (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))).toReal ≤
      Real.pi / 3 := by
  rw [correspondenceEGHDist_withInducedLength_sphere1_right]
  exact toReal_correspondenceEGHDist_Icc_addCircle_le_of_le_seven_pi_div_six hl₁ hl₂

end TripleWrap

end Papers.arxiv_2101_05762

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid B. Sokolinsky, Irina M.
   Sokolinskaya, "FRaGenLP: A Generator of Random Linear Programming Problems for Cluster
   Computing Systems", arXiv:2105.10384 (v1), https://arxiv.org/abs/2105.10384, DOI:
   https://doi.org/10.1007/978-3-030-81691-9_12. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10384.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Euclidean Geometry, Hyperplane Projection, and Likeness Metrics for FRaGenLP

Geometric properties underlying the FRaGenLP random linear programming generator in
`EuclideanSpace ℝ (Fin n)`:

- Exact chord-length formula for unit vectors (`norm_sub_eq_sqrt_two_mul_one_sub_cos_angle`,
  Proposition 1) and sharp vs. rounded angular thresholds at `π / 4`
  (`norm_sub_lt_sqrt_two_sub_sqrt_two_of_angle_lt_pi_div_four`,
  `angle_lt_pi_div_four_of_norm_sub_le`, and the counterexample
  `exists_unit_vectors_angle_lt_pi_div_four_norm_sub_gt`).
- Orthogonal projection `projHyperplane` and Euclidean distance `distH` to a hyperplane
  `InnerProductSpace.hyperplane a b`, sign-reversal invariance under `normalizeSign`, orthogonality,
  minimal-distance and `Metric.infDist` properties, sphere intersection (`n ≥ 2`), and containment
  inside the bounding hypercube `[0, α]^n`.
- Nonnegativity, symmetry, reflexivity, and triangle inequalities for the parallelism measure
  `parallelMeasure`, closeness measure `closenessMeasure`, and similarity predicate
  `likeConstraint`.

## Main declarations

- `Papers.arxiv_2105_10384.norm_sub_eq_sqrt_two_sub_two_inner_of_unit`: intermediate chord-length
  identity `‖e - e'‖ = √(2 (1 - ⟪e, e'⟫))` for unit vectors (equation `(20)`).
- `Papers.arxiv_2105_10384.norm_sub_eq_sqrt_two_mul_one_sub_cos_angle`: chord length
  `‖e - e'‖ = √(2 (1 - cos φ))` for unit vectors `e, e'` with angle `φ < π` (Proposition 1).
- `Papers.arxiv_2105_10384.norm_sub_lt_sqrt_two_sub_sqrt_two_of_angle_lt_pi_div_four`: sharp
  upper bound `‖e - e'‖ < √(2 - √2)` when `angle e e' < π / 4`.
- `Papers.arxiv_2105_10384.angle_lt_pi_div_four_of_norm_sub_le`: sufficient bound
  `‖e - e'‖ ≤ 7 / 10 → angle e e' < π / 4`.
- `Papers.arxiv_2105_10384.exists_unit_vectors_angle_lt_pi_div_four_norm_sub_gt`: witness in
  `EuclideanSpace ℝ (Fin 2)` with `angle e e' < π / 4` and `7 / 10 < ‖e - e'‖`.
- `Papers.arxiv_2105_10384.ne_zero_of_distH_pos`,
  `Papers.arxiv_2105_10384.ne_zero_of_acceptRandomConstraint`,
  `Papers.arxiv_2105_10384.normalizeSign_inCandidateBox`,
  `Papers.arxiv_2105_10384.inner_projHyperplane_eq`,
  `Papers.arxiv_2105_10384.projHyperplane_mem_hyperplane`,
  `Papers.arxiv_2105_10384.projHyperplane_sub_orth`,
  `Papers.arxiv_2105_10384.norm_sub_projHyperplane`,
  `Papers.arxiv_2105_10384.distH_le_norm_sub`,
  `Papers.arxiv_2105_10384.distH_eq_infDist_hyperplane`,
  `Papers.arxiv_2105_10384.projHyperplane_mem_closedBall_of_distH_le`,
  `Papers.arxiv_2105_10384.exists_mem_hyperplane_mem_sphere_of_distH_le`,
  `Papers.arxiv_2105_10384.exists_mem_hyperplane_mem_sphere_of_accept`,
  `Papers.arxiv_2105_10384.projHyperplane_mem_hypercube`,
  `Papers.arxiv_2105_10384.acceptRandomConstraint_iff_inner_pos`,
  `Papers.arxiv_2105_10384.inner_lt_of_mem_closedBall_of_accept`,
  `Papers.arxiv_2105_10384.closedBall_subset_halfspace_of_distH_ge`,
  `Papers.arxiv_2105_10384.closedBall_subset_halfspace_of_accept`,
  `Papers.arxiv_2105_10384.disjoint_hyperplane_closedBall_of_accept`,
  `Papers.arxiv_2105_10384.not_disjoint_hyperplane_closedBall_of_distH_eq`: hyperplane distance,
  projection, acceptance equivalence, and inner/outer hypersphere separation API.
- `Papers.arxiv_2105_10384.parallelMeasure_eq_zero_iff`,
  `Papers.arxiv_2105_10384.parallelMeasure_eq_zero_iff_exists_pos_smul`,
  `Papers.arxiv_2105_10384.hyperplane_eq_of_parallelMeasure_eq_zero_of_closenessMeasure_eq_zero`,
  `Papers.arxiv_2105_10384.likeConstraint_symm`,
  `Papers.arxiv_2105_10384.likeConstraint_refl`: parallelism, coincidence, symmetry, and
  reflexivity of constraint likeness.

## Source correspondence

Formalizes Section 2 (``, formulas `(9)`--`(18)` and Proposition 1,
``, formulas `(19)`--`(20)`) of Leonid B. Sokolinsky and Irina M.
Sokolinskaya, *FRaGenLP: A Generator of Random Linear Programming Problems for Cluster Computing
Systems*, `arXiv:2105.10384v1` (`21_CCIS-LPP_Generator.tex`, lines 88--150, 167, 246).

## Formalization notes

At `21_CCIS-LPP_Generator.tex`, line 142, the paper writes that `angle e e' < π / 4` implies
`‖e - e'‖ < 0.7`, rounding `√(2 (1 - cos(π / 4))) = √(2 - √2) ≈ 0.7654` down to `0.7`. Theorem
`norm_sub_lt_sqrt_two_sub_sqrt_two_of_angle_lt_pi_div_four` proves the exact bound `√(2 - √2)`,
`angle_lt_pi_div_four_of_norm_sub_le` proves the converse implication `‖e - e'‖ ≤ 7 / 10 →
angle e e' < π / 4`, and `exists_unit_vectors_angle_lt_pi_div_four_norm_sub_gt` exhibits unit
vectors in `EuclideanSpace ℝ (Fin 2)` refuting the `0.7` bound.
-/

public section

namespace Papers.arxiv_2105_10384

open PaperLib
open scoped RealInnerProductSpace

noncomputable section

/-! ### Unit Vector Chord Length and Angular Thresholds -/

/-- Inner-product chord-length identity `‖e - e'‖ = √(2 (1 - ⟪e, e'⟫))` for unit vectors `e, e'`
(intermediate formula `(20)` in the proof of Proposition 1, `arXiv:2105.10384v1`, line 131). -/
theorem norm_sub_eq_sqrt_two_sub_two_inner_of_unit {n : ℕ}
    {e e' : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) :
    ‖e - e'‖ = Real.sqrt (2 * (1 - ⟪e, e'⟫)) := by
  have hsq : ‖e - e'‖ ^ 2 = 2 * (1 - ⟪e, e'⟫) := by rw [norm_sub_pow_two_real, he, he']; ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Exact chord length `‖e - e'‖ = √(2 (1 - cos(angle e e')))` between two unit vectors with
unoriented angle strictly less than `π` (Proposition 1, ``, formula
`(19)` in `arXiv:2105.10384v1`). -/
theorem norm_sub_eq_sqrt_two_mul_one_sub_cos_angle {n : ℕ}
    {e e' : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (hφ : InnerProductGeometry.angle e e' < Real.pi) :
    ‖e - e'‖ = Real.sqrt (2 * (1 - Real.cos (InnerProductGeometry.angle e e'))) := by
  have hcos_gt : Real.cos Real.pi < Real.cos (InnerProductGeometry.angle e e') :=
    Real.strictAntiOn_cos
      ⟨InnerProductGeometry.angle_nonneg e e', InnerProductGeometry.angle_le_pi e e'⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hφ
  rw [Real.cos_pi] at hcos_gt
  have hlt_four : 2 * (1 - Real.cos (InnerProductGeometry.angle e e')) < 4 := by linarith
  have hsq : ‖e - e'‖ ^ 2 = 2 * (1 - Real.cos (InnerProductGeometry.angle e e')) := by
    rw [norm_sub_pow_two_real, he, he',
      InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one he he']; ring
  have hnonneg_rad : 0 ≤ 2 * (1 - Real.cos (InnerProductGeometry.angle e e')) := by
    nlinarith [hlt_four, sq_nonneg ‖e - e'‖]
  exact ((Real.sqrt_eq_iff_mul_self_eq hnonneg_rad (norm_nonneg (e - e'))).mpr
    (by linarith [sq ‖e - e'‖])).symm

/-- Chord length `‖e - e'‖ = √(2 (1 - cos(angle e e')))` for arbitrary unit vectors `e, e'` in
`EuclideanSpace ℝ (Fin n)`, extending Proposition 1 to the antipodal case `angle e e' = π`. -/
theorem norm_sub_eq_sqrt_two_mul_one_sub_cos_angle_of_unit {n : ℕ}
    {e e' : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) :
    ‖e - e'‖ = Real.sqrt (2 * (1 - Real.cos (InnerProductGeometry.angle e e'))) := by
  rcases lt_or_eq_of_le (InnerProductGeometry.angle_le_pi e e') with hφ | hφ
  · exact norm_sub_eq_sqrt_two_mul_one_sub_cos_angle he he' hφ
  · rw [InnerProductGeometry.norm_sub_eq_add_norm_of_angle_eq_pi hφ, he, he', hφ, Real.cos_pi]
    have hfour : (4 : ℝ) = 2 ^ 2 := by norm_num
    calc
      (1 : ℝ) + 1 = 2 := by norm_num
      _ = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt (2 * (1 - -1)) := by rw [← hfour]; norm_num

/-- Sharp chord-length bound for unit vectors with angle strictly less than `π / 4`:
`‖e - e'‖ < √(2 - √2)` (correcting the rounded `0.7` bound at line 142 of
`arXiv:2105.10384v1`). -/
theorem norm_sub_lt_sqrt_two_sub_sqrt_two_of_angle_lt_pi_div_four {n : ℕ}
    {e e' : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (hφ : InnerProductGeometry.angle e e' < Real.pi / 4) :
    ‖e - e'‖ < Real.sqrt (2 - Real.sqrt 2) := by
  have hpi4_le : Real.pi / 4 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos_gt : Real.cos (Real.pi / 4) < Real.cos (InnerProductGeometry.angle e e') :=
    Real.strictAntiOn_cos
      ⟨InnerProductGeometry.angle_nonneg e e', InnerProductGeometry.angle_le_pi e e'⟩
      ⟨by positivity, hpi4_le⟩ hφ
  rw [Real.cos_pi_div_four] at hcos_gt
  rw [norm_sub_eq_sqrt_two_mul_one_sub_cos_angle_of_unit he he']
  exact Real.sqrt_lt_sqrt (by linarith [Real.cos_le_one (InnerProductGeometry.angle e e')])
    (by linarith)

/-- Sufficient chord-length condition guaranteeing `angle e e' < π / 4` for unit vectors:
if `‖e - e'‖ ≤ 7 / 10`, then `angle e e' < π / 4`. -/
theorem angle_lt_pi_div_four_of_norm_sub_le {n : ℕ}
    {e e' : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (hnorm : ‖e - e'‖ ≤ 7 / 10) :
    InnerProductGeometry.angle e e' < Real.pi / 4 := by
  have hsq : ‖e - e'‖ ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := by nlinarith [norm_nonneg (e - e')]
  have hnorm_sq : ‖e - e'‖ ^ 2 = 2 * (1 - Real.cos (InnerProductGeometry.angle e e')) := by
    rw [norm_sub_pow_two_real, he, he',
      InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one he he']; ring
  have hcos_ge : 151 / 200 ≤ Real.cos (InnerProductGeometry.angle e e') := by linarith
  have hsqrt_lt : Real.sqrt 2 / 2 < 151 / 200 := by
    have hsq_lt : (Real.sqrt 2 / 2) ^ 2 < (151 / 200 : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hcos_lt : Real.cos (Real.pi / 4) < Real.cos (InnerProductGeometry.angle e e') := by
    rw [Real.cos_pi_div_four]; linarith
  have hpi4_le : Real.pi / 4 ≤ Real.pi := by linarith [Real.pi_pos]
  by_contra hnot; push Not at hnot
  have hanti : Real.cos (InnerProductGeometry.angle e e') ≤ Real.cos (Real.pi / 4) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hpi4_le⟩
      ⟨InnerProductGeometry.angle_nonneg e e', InnerProductGeometry.angle_le_pi e e'⟩ hnot
  linarith

/-- Explicit two-dimensional counterexample showing that unit vectors with `angle e e' < π / 4`
need not satisfy `‖e - e'‖ < 7 / 10`: taking `e = (1, 0)` and `e' = (3 / 4, √7 / 4)` gives
`cos(angle e e') = 3 / 4 > √2 / 2` and `‖e - e'‖ = √(1 / 2) > 7 / 10` (refuting line 142 of
`arXiv:2105.10384v1`). -/
theorem exists_unit_vectors_angle_lt_pi_div_four_norm_sub_gt :
    ∃ e e' : EuclideanSpace ℝ (Fin 2),
      ‖e‖ = 1 ∧ ‖e'‖ = 1 ∧
      InnerProductGeometry.angle e e' < Real.pi / 4 ∧ (7 / 10 : ℝ) < ‖e - e'‖ := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, Real.sqrt 7 / 4]
  have he : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [e]
    nlinarith [norm_nonneg e]
  have he' : ‖e'‖ = 1 := by
    have hsq : ‖e'‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [e', RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
      linarith
    nlinarith [norm_nonneg e']
  have hinner : ⟪e, e'⟫ = 3 / 4 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e, e']
  have hcos : Real.cos (InnerProductGeometry.angle e e') = 3 / 4 := by
    rw [← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one he he', hinner]
  have hangle : InnerProductGeometry.angle e e' < Real.pi / 4 := by
    have hsqrt_lt : Real.sqrt 2 / 2 < 3 / 4 := by
      have hsq_lt : (Real.sqrt 2 / 2) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hcos_lt : Real.cos (Real.pi / 4) < Real.cos (InnerProductGeometry.angle e e') := by
      rw [Real.cos_pi_div_four, hcos]; linarith
    have hpi4_le : Real.pi / 4 ≤ Real.pi := by linarith [Real.pi_pos]
    by_contra hnot; push Not at hnot
    have hanti : Real.cos (InnerProductGeometry.angle e e') ≤ Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hpi4_le⟩
        ⟨InnerProductGeometry.angle_nonneg e e', InnerProductGeometry.angle_le_pi e e'⟩ hnot
    linarith
  have hdist : (7 / 10 : ℝ) < ‖e - e'‖ := by
    rw [norm_sub_eq_sqrt_two_mul_one_sub_cos_angle_of_unit he he', hcos]
    have hsimp : 2 * (1 - (3 / 4 : ℝ)) = 1 / 2 := by norm_num
    rw [hsimp]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨e, e', he, he', hangle, hdist⟩

/-! ### Hyperplane Distance and Orthogonal Projection API -/

/-- If `0 < distH h a b`, then the normal vector `a` is nonzero. -/
theorem ne_zero_of_distH_pos {n : ℕ} {h a : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hdist : 0 < distH h a b) : a ≠ 0 := by
  intro ha; rw [distH_def, ha, norm_zero, div_zero] at hdist; exact lt_irrefl 0 hdist

/-- Any accepted random constraint under `0 ≤ ρ` has a nonzero normal vector `a ≠ 0`
(Section 2, line 99 of `arXiv:2105.10384v1`). -/
theorem ne_zero_of_acceptRandomConstraint {n : ℕ} {α θ ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hρ : 0 ≤ ρ) (hacc : acceptRandomConstraint n α θ ρ a b) : a ≠ 0 :=
  ne_zero_of_distH_pos (lt_of_le_of_lt hρ ((acceptRandomConstraint_def ..).mp hacc).2.1.1)

/-- Hyperplane distance `distH h a b` is invariant under negating `(a, b)` (formula `(9)` in
`arXiv:2105.10384v1`). -/
theorem distH_neg {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    distH h (-a) (-b) = distH h a b := by
  have hsub : -⟪a, h⟫ - -b = -(⟪a, h⟫ - b) := by ring
  rw [distH_def, distH_def, inner_neg_left, norm_neg, hsub, abs_neg]

/-- Orthogonal projection `projHyperplane h a b` onto the hyperplane `⟪a, x⟫ = b` is invariant
under negating `(a, b)` (formula `(10)` in `arXiv:2105.10384v1`). -/
theorem projHyperplane_neg {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    projHyperplane h (-a) (-b) = projHyperplane h a b := by
  have hcoeff : (-⟪a, h⟫ - -b) / ‖a‖ ^ 2 = -((⟪a, h⟫ - b) / ‖a‖ ^ 2) := by ring
  rw [projHyperplane_def, projHyperplane_def, inner_neg_left, norm_neg, hcoeff, neg_smul,
    smul_neg, neg_neg]

/-- Sign-reversal normalization `normalizeSign h a b` produces an inequality satisfied at `h`
(condition `(11)` in `arXiv:2105.10384v1`). -/
theorem normalizeSign_fst_inner_le {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ⟪(normalizeSign h a b).1, h⟫ ≤ (normalizeSign h a b).2 := by
  rw [normalizeSign_def]; split_ifs with hle
  · exact hle
  · simp only [inner_neg_left]; linarith

/-- Sign-reversal normalization preserves the distance `distH` to `h`. -/
theorem distH_normalizeSign {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    distH h (normalizeSign h a b).1 (normalizeSign h a b).2 = distH h a b := by
  rw [normalizeSign_def]; split_ifs
  · rfl
  · exact distH_neg h a b

/-- Sign-reversal normalization preserves the orthogonal projection `projHyperplane` of `h`. -/
theorem projHyperplane_normalizeSign {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    projHyperplane h (normalizeSign h a b).1 (normalizeSign h a b).2 =
      projHyperplane h a b := by
  rw [normalizeSign_def]; split_ifs
  · rfl
  · exact projHyperplane_neg h a b

/-- Sign-reversal normalization preserves membership in the Formula `(6)` candidate parameter box
`[-aMax, aMax]^n × [-bMax, bMax]`. -/
theorem normalizeSign_inCandidateBox {n : ℕ} {aMax bMax : ℝ}
    (h : EuclideanSpace ℝ (Fin n)) {raw : EuclideanSpace ℝ (Fin n) × ℝ}
    (hbox : inCandidateBox n aMax bMax raw) :
    inCandidateBox n aMax bMax (normalizeSign h raw.1 raw.2) := by
  rw [inCandidateBox_def] at hbox ⊢; rw [normalizeSign_def]; split_ifs
  · exact hbox
  · exact ⟨fun j ↦ by rw [PiLp.neg_apply, abs_neg]; exact hbox.1 j,
      by rw [abs_neg]; exact hbox.2⟩

/-- For `a ≠ 0`, `projHyperplane h a b` belongs to `InnerProductSpace.hyperplane a b`. -/
theorem projHyperplane_mem_hyperplane {n : ℕ} (h : EuclideanSpace ℝ (Fin n))
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (b : ℝ) :
    projHyperplane h a b ∈ InnerProductSpace.hyperplane a b :=
  InnerProductSpace.hyperplaneProj_mem ha b h

/-- For `a ≠ 0`, the orthogonal projection `projHyperplane h a b` lies on the hyperplane
`⟪a, x⟫ = b` (formula `(10)` in `arXiv:2105.10384v1`). -/
theorem inner_projHyperplane_eq {n : ℕ} (h : EuclideanSpace ℝ (Fin n))
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (b : ℝ) :
    ⟪a, projHyperplane h a b⟫ = b :=
  (InnerProductSpace.mem_hyperplane_iff).mp (projHyperplane_mem_hyperplane h ha b)

/-- For `a ≠ 0` and any point `y` on the hyperplane `⟪a, y⟫ = b`, the projection residual
`projHyperplane h a b - h` is orthogonal to `y - projHyperplane h a b`. -/
theorem projHyperplane_sub_orth {n : ℕ} (h : EuclideanSpace ℝ (Fin n))
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {b : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : ⟪a, y⟫ = b) :
    ⟪projHyperplane h a b - h, y - projHyperplane h a b⟫ = 0 := by
  have horth : ⟪a, y - projHyperplane h a b⟫ = 0 := by
    rw [inner_sub_right, hy, inner_projHyperplane_eq h ha b, sub_self]
  nth_rw 1 [projHyperplane_def]
  rw [sub_sub_cancel_left, inner_neg_left, inner_smul_left,
    RCLike.conj_to_real, horth, mul_zero, neg_zero]

/-- For `a ≠ 0`, the Euclidean distance from `h` to `projHyperplane h a b` equals `distH h a b`
(connecting formulas `(9)` and `(10)` in `arXiv:2105.10384v1`). -/
theorem norm_sub_projHyperplane {n : ℕ} (h : EuclideanSpace ℝ (Fin n))
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (b : ℝ) :
    ‖h - projHyperplane h a b‖ = distH h a b := by
  have hnorm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  rw [projHyperplane_def, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div, abs_sq, distH_def]
  calc
    |⟪a, h⟫ - b| / ‖a‖ ^ 2 * ‖a‖ = |⟪a, h⟫ - b| / ‖a‖ * (‖a‖ / ‖a‖) := by ring
    _ = |⟪a, h⟫ - b| / ‖a‖ := by rw [div_self hnorm, mul_one]

/-- Upper bound `‖h - projHyperplane h a b‖ ≤ distH h a b` valid for all `a`, including `a = 0`. -/
theorem norm_sub_projHyperplane_le {n : ℕ} (h a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ‖h - projHyperplane h a b‖ ≤ distH h a b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [projHyperplane_def, distH_def, norm_zero, sq, mul_zero, div_zero, zero_smul, sub_zero,
      sub_self, norm_zero, div_zero]
  · exact (norm_sub_projHyperplane h ha b).le

/-- Minimal-distance property of orthogonal projection: for `a ≠ 0` and any point `y` on the
hyperplane `⟪a, y⟫ = b`, `distH h a b ≤ ‖h - y‖`. -/
theorem distH_le_norm_sub {n : ℕ} (h : EuclideanSpace ℝ (Fin n))
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {b : ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : ⟪a, y⟫ = b) :
    distH h a b ≤ ‖h - y‖ := by
  rw [← norm_sub_projHyperplane h ha b]
  set p := projHyperplane h a b
  have hsplit : h - y = (h - p) + (p - y) := by abel
  have horth : ⟪h - p, p - y⟫ = 0 := by
    rw [show h - p = -(p - h) by abel, show p - y = -(y - p) by abel, inner_neg_neg]
    exact projHyperplane_sub_orth h ha hy
  have hpyth : ‖h - y‖ ^ 2 = ‖h - p‖ ^ 2 + ‖p - y‖ ^ 2 := by
    rw [hsplit, norm_add_pow_two_real, horth]; ring
  nlinarith [norm_nonneg (h - p), norm_nonneg (h - y), sq_nonneg ‖p - y‖]

/-- For `a ≠ 0`, `distH h a b` equals the metric infimum distance
`Metric.infDist h (InnerProductSpace.hyperplane a b)` (formula `(9)` in `arXiv:2105.10384v1`). -/
theorem distH_eq_infDist_hyperplane {n : ℕ} (h : EuclideanSpace ℝ (Fin n))
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) (b : ℝ) :
    distH h a b = Metric.infDist h (InnerProductSpace.hyperplane a b) := by
  apply le_antisymm
  · refine (Metric.le_infDist (InnerProductSpace.hyperplane_nonempty_of_ne_zero ha b)).mpr
      fun y hy ↦ ?_
    rw [dist_eq_norm]
    exact distH_le_norm_sub h ha ((InnerProductSpace.mem_hyperplane_iff).mp hy)
  · calc
      Metric.infDist h (InnerProductSpace.hyperplane a b) ≤ dist h (projHyperplane h a b) :=
        Metric.infDist_le_dist_of_mem (projHyperplane_mem_hyperplane h ha b)
      _ = distH h a b := by rw [dist_eq_norm]; exact norm_sub_projHyperplane h ha b

/-- When `distH (center n α) a b ≤ θ`, the orthogonal projection `projHyperplane (center n α) a b`
lies in `Metric.closedBall (center n α) θ` (Section 2, line 150 of `arXiv:2105.10384v1`). -/
theorem projHyperplane_mem_closedBall_of_distH_le {n : ℕ} {α θ : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hdist : distH (center n α) a b ≤ θ) :
    projHyperplane (center n α) a b ∈ Metric.closedBall (center n α) θ := by
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact (norm_sub_projHyperplane_le (center n α) a b).trans hdist

/-- Outer-hypersphere intersection for `n ≥ 2`: whenever `a ≠ 0` and
`distH (center n α) a b ≤ θ`, there exists a point `y` lying simultaneously on
`InnerProductSpace.hyperplane a b` and on `Metric.sphere (center n α) θ` (Section 2, line 150 of
`arXiv:2105.10384v1`). -/
theorem exists_mem_hyperplane_mem_sphere_of_distH_le {n : ℕ} {α θ : ℝ}
    (hn : 2 ≤ n) {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {b : ℝ}
    (hdist : distH (center n α) a b ≤ θ) :
    ∃ y ∈ InnerProductSpace.hyperplane a b, y ∈ Metric.sphere (center n α) θ := by
  set h := center n α
  set p := projHyperplane h a b
  have hp_mem : p ∈ InnerProductSpace.hyperplane a b := projHyperplane_mem_hyperplane h ha b
  have hp_dist : ‖p - h‖ = distH h a b := by
    rw [norm_sub_rev]; exact norm_sub_projHyperplane h ha b
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {a}
  have horth_ne_bot : Kᗮ ≠ ⊥ := by
    intro hbot
    have hsum := K.finrank_add_finrank_orthogonal
    rw [hbot, finrank_bot, add_zero, hfin] at hsum
    have hK_le : Module.finrank ℝ K ≤ 1 := (finrank_span_singleton ha).le
    omega
  obtain ⟨v, hv_orth, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  have hav : ⟪a, v⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton a)) hv_orth
  have hpv : ⟪p - h, v⟫ = 0 := by
    have hsub : p - h = -((⟪a, h⟫ - b) / ‖a‖ ^ 2) • a := by
      dsimp [p]; rw [projHyperplane_def, sub_sub_cancel_left, neg_smul]
    rw [hsub, inner_smul_left, RCLike.conj_to_real, hav, mul_zero]
  have hrad_sq : 0 ≤ θ ^ 2 - ‖p - h‖ ^ 2 := by
    have hle_sq : ‖p - h‖ ^ 2 ≤ θ ^ 2 := by
      rw [hp_dist]; exact pow_le_pow_left₀ (distH_nonneg h a b) hdist 2
    linarith
  set t : ℝ := Real.sqrt (θ ^ 2 - ‖p - h‖ ^ 2) / ‖v‖
  refine ⟨p + t • v, ?_, ?_⟩
  · rw [InnerProductSpace.mem_hyperplane_iff, inner_add_right, inner_smul_right,
      (InnerProductSpace.mem_hyperplane_iff).mp hp_mem, hav, mul_zero, add_zero]
  · rw [Metric.mem_sphere, dist_eq_norm]
    have hsplit : p + t • v - h = (p - h) + t • v := by abel
    have horth_term : ⟪p - h, t • v⟫ = 0 := by rw [inner_smul_right, hpv, mul_zero]
    have htv_norm : ‖t • v‖ ^ 2 = θ ^ 2 - ‖p - h‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [t]
      rw [div_pow, Real.sq_sqrt hrad_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne))]
    have hsq : ‖p + t • v - h‖ ^ 2 = θ ^ 2 := by
      rw [hsplit, norm_add_pow_two_real, horth_term, htv_norm]; ring
    have hθ_nonneg : 0 ≤ θ := (distH_nonneg h a b).trans hdist
    rw [← Real.sqrt_sq (norm_nonneg (p + t • v - h)), hsq, Real.sqrt_sq hθ_nonneg]

/-- Outer-hypersphere intersection for any accepted random constraint in dimension `n ≥ 2`:
if `0 ≤ ρ` and `acceptRandomConstraint n α θ ρ a b`, then `InnerProductSpace.hyperplane a b`
intersects `Metric.sphere (center n α) θ` (Section 2, line 150 of `arXiv:2105.10384v1`). -/
theorem exists_mem_hyperplane_mem_sphere_of_accept {n : ℕ} {α θ ρ : ℝ}
    (hn : 2 ≤ n) (hρ : 0 ≤ ρ) {a : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hacc : acceptRandomConstraint n α θ ρ a b) :
    ∃ y ∈ InnerProductSpace.hyperplane a b, y ∈ Metric.sphere (center n α) θ :=
  exists_mem_hyperplane_mem_sphere_of_distH_le hn (ne_zero_of_acceptRandomConstraint hρ hacc)
    ((acceptRandomConstraint_def ..).mp hacc).2.1.2

/-- Containment inside the bounding hypercube `[0, α]^n`: if `distH (center n α) a b ≤ θ` and
`θ ≤ α / 2`, then every coordinate of `projHyperplane (center n α) a b` lies in `[0, α]`. -/
theorem projHyperplane_mem_hypercube {n : ℕ} {α θ : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hdist : distH (center n α) a b ≤ θ) (hθ : θ ≤ α / 2) (j : Fin n) :
    0 ≤ projHyperplane (center n α) a b j ∧ projHyperplane (center n α) a b j ≤ α := by
  set p := projHyperplane (center n α) a b
  have hcoord : |α / 2 - p j| ≤ ‖center n α - p‖ := by
    rw [← center_apply n α j, ← PiLp.sub_apply, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (center n α - p) j
  have habs : |α / 2 - p j| ≤ α / 2 :=
    hcoord.trans ((norm_sub_projHyperplane_le (center n α) a b).trans (hdist.trans hθ))
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

/-- For `0 ≤ ρ`, condition `(13)` in `acceptRandomConstraint n α θ ρ a b` is equivalent to
positivity of `⟪objectiveVec n θ, a⟫` (Section 2, lines 100--102 of `arXiv:2105.10384v1`). -/
theorem acceptRandomConstraint_iff_inner_pos {n : ℕ} {α θ ρ : ℝ} (hρ : 0 ≤ ρ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    acceptRandomConstraint n α θ ρ a b ↔
      ⟪a, center n α⟫ ≤ b ∧
        (ρ < distH (center n α) a b ∧ distH (center n α) a b ≤ θ) ∧
        0 < ⟪objectiveVec n θ, a⟫ := by
  rw [acceptRandomConstraint_def]
  refine and_congr_right fun hle ↦ and_congr_right fun hdist ↦ ?_
  have hpos_dist : 0 < distH (center n α) a b := lt_of_le_of_lt hρ hdist.1
  have ha : a ≠ 0 := ne_zero_of_distH_pos hpos_dist
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hsub_pos : 0 < b - ⟪a, center n α⟫ := by
    rw [distH_def, abs_of_nonpos (sub_nonpos.mpr hle)] at hpos_dist
    have hnum_pos : 0 < -(⟪a, center n α⟫ - b) := (div_pos_iff_of_pos_right hnorm_pos).mp hpos_dist
    linarith
  set t : ℝ := (b - ⟪a, center n α⟫) / ‖a‖ ^ 2
  have ht_pos : 0 < t := div_pos hsub_pos (sq_pos_of_pos hnorm_pos)
  have hobj : objectiveVal n θ (projHyperplane (center n α) a b) =
      objectiveVal n θ (center n α) + t * ⟪objectiveVec n θ, a⟫ := by
    rw [objectiveVal_def, objectiveVal_def, projHyperplane_def, inner_sub_right,
      inner_smul_right]; dsimp [t]; ring
  rw [hobj, lt_add_iff_pos_right]
  exact mul_pos_iff_of_pos_left ht_pos

/-- Strict inner-hypersphere separation for an accepted random constraint: if `0 ≤ ρ` and
`acceptRandomConstraint n α θ ρ a b`, then every point `x` in the closed ball
`Metric.closedBall (center n α) ρ` satisfies `⟪a, x⟫ < b` (Section 2, line 150 and Section 5,
line 319 of `arXiv:2105.10384v1`). -/
theorem inner_lt_of_mem_closedBall_of_accept {n : ℕ} {α θ ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hρ : 0 ≤ ρ) (hacc : acceptRandomConstraint n α θ ρ a b)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (center n α) ρ) :
    ⟪a, x⟫ < b := by
  rw [acceptRandomConstraint_def] at hacc
  have ha : a ≠ 0 := ne_zero_of_distH_pos (lt_of_le_of_lt hρ hacc.2.1.1)
  have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hdist : ρ < (b - ⟪a, center n α⟫) / ‖a‖ := by
    have hlt := hacc.2.1.1
    rw [distH_def, abs_of_nonpos (sub_nonpos.mpr hacc.1)] at hlt
    simpa only [neg_sub] using hlt
  have hmul_lt : ‖a‖ * ρ < b - ⟪a, center n α⟫ := by
    rw [mul_comm]; exact (lt_div_iff₀ hnorm_pos).mp hdist
  have hnorm_sub : ‖x - center n α‖ ≤ ρ := by
    rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx
  have hcs : ⟪a, x - center n α⟫ ≤ ‖a‖ * ρ :=
    (real_inner_le_norm a (x - center n α)).trans
      (mul_le_mul_of_nonneg_left hnorm_sub hnorm_pos.le)
  rw [inner_sub_right] at hcs
  linarith

/-- Inner-hypersphere halfspace containment from `ρ ≤ distH (center n α) a b`: if
`⟪a, center n α⟫ ≤ b` and `ρ ≤ distH (center n α) a b`, then every point
`x ∈ Metric.closedBall (center n α) ρ` satisfies `⟪a, x⟫ ≤ b` (Algorithm 1 Step 12 and
Algorithm 2 Slave Step 12, lines 167 and 246 of `arXiv:2105.10384v1`). -/
theorem closedBall_subset_halfspace_of_distH_ge {n : ℕ} {α ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hle : ⟪a, center n α⟫ ≤ b) (hdist : ρ ≤ distH (center n α) a b)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (center n α) ρ) :
    ⟪a, x⟫ ≤ b := by
  have hnorm_sub : ‖x - center n α‖ ≤ ρ := by
    rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using hle
  · have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hdiv : ρ ≤ (b - ⟪a, center n α⟫) / ‖a‖ := by
      rw [distH_def, abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
      simpa only [neg_sub] using hdist
    have hmul : ‖a‖ * ρ ≤ b - ⟪a, center n α⟫ := by
      rw [mul_comm]; exact (le_div_iff₀ hnorm_pos).mp hdiv
    have hcs : ⟪a, x - center n α⟫ ≤ ‖a‖ * ρ :=
      (real_inner_le_norm a (x - center n α)).trans
        (mul_le_mul_of_nonneg_left hnorm_sub hnorm_pos.le)
    rw [inner_sub_right] at hcs
    linarith

/-- Inner-hypersphere halfspace containment: if `0 ≤ ρ` and `acceptRandomConstraint n α θ ρ a b`,
then every point `x ∈ Metric.closedBall (center n α) ρ` satisfies `⟪a, x⟫ ≤ b`. -/
theorem closedBall_subset_halfspace_of_accept {n : ℕ} {α θ ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hρ : 0 ≤ ρ) (hacc : acceptRandomConstraint n α θ ρ a b)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (center n α) ρ) :
    ⟪a, x⟫ ≤ b :=
  (inner_lt_of_mem_closedBall_of_accept hρ hacc hx).le

/-- Disjointness of an accepted random hyperplane `InnerProductSpace.hyperplane a b` from the inner
closed ball of radius `ρ` (Section 2, line 150 of `arXiv:2105.10384v1`). -/
theorem disjoint_hyperplane_closedBall_of_accept {n : ℕ} {α θ ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hρ : 0 ≤ ρ) (hacc : acceptRandomConstraint n α θ ρ a b) :
    Disjoint (InnerProductSpace.hyperplane a b) (Metric.closedBall (center n α) ρ) := by
  rw [Set.disjoint_left]
  intro x hx_hyp hx_ball
  rw [InnerProductSpace.mem_hyperplane_iff] at hx_hyp
  exact (inner_lt_of_mem_closedBall_of_accept hρ hacc hx_ball).ne hx_hyp

/-- Tangency sharpness witness for condition `(12)` (`ρ < distH (center n α) a b` vs.
`distH (center n α) a b = ρ`): when `0 < ρ` and `distH (center n α) a b = ρ`,
`InnerProductSpace.hyperplane a b` meets `Metric.closedBall (center n α) ρ` at
`projHyperplane (center n α) a b` (Section 2, line 99 and line 150 of `arXiv:2105.10384v1`). -/
theorem not_disjoint_hyperplane_closedBall_of_distH_eq {n : ℕ} {α ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hρ : 0 < ρ) (hdist : distH (center n α) a b = ρ) :
    ¬ Disjoint (InnerProductSpace.hyperplane a b) (Metric.closedBall (center n α) ρ) := by
  have ha : a ≠ 0 := ne_zero_of_distH_pos (hdist ▸ hρ)
  exact Set.not_disjoint_iff.mpr ⟨projHyperplane (center n α) a b,
    projHyperplane_mem_hyperplane (center n α) ha b,
    projHyperplane_mem_closedBall_of_distH_le hdist.le⟩

/-! ### Likeness Metric Properties -/

/-- Nonnegativity of the parallelism discrepancy `parallelMeasure a₁ a₂`. -/
@[simp]
theorem parallelMeasure_nonneg {n : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin n)) :
    (0 : ℝ) ≤ parallelMeasure a₁ a₂ := by
  rw [parallelMeasure_def]; exact norm_nonneg _

/-- Nonnegativity of the normalized constant-term separation `closenessMeasure a₁ b₁ a₂ b₂`. -/
@[simp]
theorem closenessMeasure_nonneg {n : ℕ} (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (a₂ : EuclideanSpace ℝ (Fin n)) (b₂ : ℝ) :
    (0 : ℝ) ≤ closenessMeasure a₁ b₁ a₂ b₂ := by
  rw [closenessMeasure_def]; exact abs_nonneg _

/-- Symmetry of the parallelism discrepancy `parallelMeasure a₁ a₂` (formula `(17)` in
`arXiv:2105.10384v1`). -/
theorem parallelMeasure_symm {n : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin n)) :
    parallelMeasure a₁ a₂ = parallelMeasure a₂ a₁ := by
  rw [parallelMeasure_def, parallelMeasure_def, ← norm_neg, neg_sub]

/-- Symmetry of the normalized constant-term separation `closenessMeasure a₁ b₁ a₂ b₂`
(formula `(18)` in `arXiv:2105.10384v1`). -/
theorem closenessMeasure_symm {n : ℕ} (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (a₂ : EuclideanSpace ℝ (Fin n)) (b₂ : ℝ) :
    closenessMeasure a₁ b₁ a₂ b₂ = closenessMeasure a₂ b₂ a₁ b₁ := by
  rw [closenessMeasure_def, closenessMeasure_def, abs_sub_comm]

/-- Symmetry of the inequality similarity predicate `likeConstraint` (formula `(15)` in
`arXiv:2105.10384v1`). -/
theorem likeConstraint_symm {n : ℕ} (lMax sMin : ℝ)
    (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (a₂ : EuclideanSpace ℝ (Fin n)) (b₂ : ℝ) :
    likeConstraint lMax sMin a₁ b₁ a₂ b₂ ↔ likeConstraint lMax sMin a₂ b₂ a₁ b₁ := by
  rw [likeConstraint_def, likeConstraint_def, parallelMeasure_symm, closenessMeasure_symm]

/-- Vanishing of `parallelMeasure` on identical normal vectors. -/
@[simp]
theorem parallelMeasure_self {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    parallelMeasure a a = 0 := by
  rw [parallelMeasure_def, sub_self, norm_zero]

/-- Vanishing of `closenessMeasure` on identical inequalities. -/
@[simp]
theorem closenessMeasure_self {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    closenessMeasure a b a b = 0 := by
  rw [closenessMeasure_def, sub_self, abs_zero]

/-- Reflexivity of `likeConstraint` for strictly positive thresholds `0 < lMax` and `0 < sMin`. -/
theorem likeConstraint_refl {n : ℕ} {lMax sMin : ℝ} (hl : 0 < lMax) (hs : 0 < sMin)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    likeConstraint lMax sMin a b a b := by
  rw [likeConstraint_def, parallelMeasure_self, closenessMeasure_self]; exact ⟨hl, hs⟩

/-- Triangle inequality for the parallelism discrepancy `parallelMeasure`. -/
theorem parallelMeasure_triangle {n : ℕ} (a₁ a₂ a₃ : EuclideanSpace ℝ (Fin n)) :
    parallelMeasure a₁ a₃ ≤ parallelMeasure a₁ a₂ + parallelMeasure a₂ a₃ := by
  rw [parallelMeasure_def, parallelMeasure_def, parallelMeasure_def]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Triangle inequality for the normalized constant-term separation `closenessMeasure`. -/
theorem closenessMeasure_triangle {n : ℕ} (a₁ : EuclideanSpace ℝ (Fin n)) (b₁ : ℝ)
    (a₂ : EuclideanSpace ℝ (Fin n)) (b₂ : ℝ)
    (a₃ : EuclideanSpace ℝ (Fin n)) (b₃ : ℝ) :
    closenessMeasure a₁ b₁ a₃ b₃ ≤
      closenessMeasure a₁ b₁ a₂ b₂ + closenessMeasure a₂ b₂ a₃ b₃ := by
  rw [closenessMeasure_def, closenessMeasure_def, closenessMeasure_def]
  exact abs_sub_le _ _ _

/-- On unit vectors `e, e'`, `parallelMeasure e e'` simplifies to `‖e - e'‖`. -/
theorem parallelMeasure_eq_norm_sub_of_unit {n : ℕ} {e e' : EuclideanSpace ℝ (Fin n)}
    (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) :
    parallelMeasure e e' = ‖e - e'‖ := by
  rw [parallelMeasure_def, he, he', inv_one, one_smul, one_smul]

/-- Two nonzero normal vectors forming an angle strictly less than `π / 4` satisfy
`parallelMeasure a₁ a₂ < √(2 - √2)`. -/
theorem parallelMeasure_lt_of_angle_lt_pi_div_four {n : ℕ}
    {a₁ a₂ : EuclideanSpace ℝ (Fin n)} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hφ : InnerProductGeometry.angle a₁ a₂ < Real.pi / 4) :
    parallelMeasure a₁ a₂ < Real.sqrt (2 - Real.sqrt 2) := by
  have hn₁ : ‖a₁‖ ≠ 0 := norm_ne_zero_iff.mpr ha₁
  have hn₂ : ‖a₂‖ ≠ 0 := norm_ne_zero_iff.mpr ha₂
  set e₁ : EuclideanSpace ℝ (Fin n) := (‖a₁‖⁻¹) • a₁
  set e₂ : EuclideanSpace ℝ (Fin n) := (‖a₂‖⁻¹) • a₂
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg a₁)),
      inv_mul_cancel₀ hn₁]
  have he₂ : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg a₂)),
      inv_mul_cancel₀ hn₂]
  have hangle_eq : InnerProductGeometry.angle e₁ e₂ = InnerProductGeometry.angle a₁ a₂ := by
    dsimp [e₁, e₂]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr ha₁)),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr ha₂))]
  have hpm : parallelMeasure a₁ a₂ = ‖e₁ - e₂‖ := by rw [parallelMeasure_def]
  rw [hpm]
  exact norm_sub_lt_sqrt_two_sub_sqrt_two_of_angle_lt_pi_div_four he₁ he₂ (hangle_eq.trans_lt hφ)

/-- Vanishing of `parallelMeasure a₁ a₂` holds if and only if the normalized normal vectors agree
(Section 2, line 112 of `arXiv:2105.10384v1`). -/
theorem parallelMeasure_eq_zero_iff {n : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin n)) :
    parallelMeasure a₁ a₂ = 0 ↔ (‖a₁‖⁻¹) • a₁ = (‖a₂‖⁻¹) • a₂ := by
  rw [parallelMeasure_def, norm_eq_zero, sub_eq_zero]

/-- For nonzero normal vectors `a₁, a₂`, `parallelMeasure a₁ a₂ = 0` holds if and only if `a₁` is
a positive scalar multiple of `a₂` (so the hyperplanes are parallel with matching orientation;
Section 2, line 112 of `arXiv:2105.10384v1`). -/
theorem parallelMeasure_eq_zero_iff_exists_pos_smul {n : ℕ}
    {a₁ a₂ : EuclideanSpace ℝ (Fin n)} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    parallelMeasure a₁ a₂ = 0 ↔ ∃ c : ℝ, 0 < c ∧ a₁ = c • a₂ := by
  have hn₁ : 0 < ‖a₁‖ := norm_pos_iff.mpr ha₁
  have hn₂ : 0 < ‖a₂‖ := norm_pos_iff.mpr ha₂
  rw [parallelMeasure_eq_zero_iff]
  constructor
  · intro heq
    refine ⟨‖a₁‖ * ‖a₂‖⁻¹, mul_pos hn₁ (inv_pos.mpr hn₂), ?_⟩
    have hsmul := congrArg (‖a₁‖ • ·) heq
    simpa [smul_smul, mul_inv_cancel₀ hn₁.ne'] using hsmul
  · rintro ⟨c, hc, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    congr 1; field_simp [hc.ne', hn₂.ne']

/-- Coincidence of hyperplanes when both `parallelMeasure` and `closenessMeasure` vanish (Section 2,
lines 112--114 of `arXiv:2105.10384v1`): if `a₁ ≠ 0`, `a₂ ≠ 0`, `parallelMeasure a₁ a₂ = 0`, and
`closenessMeasure a₁ b₁ a₂ b₂ = 0`, then `InnerProductSpace.hyperplane a₁ b₁` and
`InnerProductSpace.hyperplane a₂ b₂` coincide. -/
theorem hyperplane_eq_of_parallelMeasure_eq_zero_of_closenessMeasure_eq_zero {n : ℕ}
    {a₁ a₂ : EuclideanSpace ℝ (Fin n)} {b₁ b₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hpar : parallelMeasure a₁ a₂ = 0) (hclose : closenessMeasure a₁ b₁ a₂ b₂ = 0) :
    InnerProductSpace.hyperplane a₁ b₁ = InnerProductSpace.hyperplane a₂ b₂ := by
  have hn₁ : ‖a₁‖ ≠ 0 := norm_ne_zero_iff.mpr ha₁
  have hn₂ : ‖a₂‖ ≠ 0 := norm_ne_zero_iff.mpr ha₂
  have hunit : (‖a₁‖⁻¹) • a₁ = (‖a₂‖⁻¹) • a₂ := (parallelMeasure_eq_zero_iff a₁ a₂).mp hpar
  have hb : b₁ / ‖a₁‖ = b₂ / ‖a₂‖ := by
    rw [closenessMeasure_def, abs_eq_zero, sub_eq_zero] at hclose; exact hclose
  ext x
  simp only [InnerProductSpace.mem_hyperplane_iff]
  have h1 : ⟪a₁, x⟫ = b₁ ↔ ⟪(‖a₁‖⁻¹) • a₁, x⟫ = b₁ / ‖a₁‖ := by
    rw [inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div, div_left_inj₀ hn₁]
  have h2 : ⟪a₂, x⟫ = b₂ ↔ ⟪(‖a₂‖⁻¹) • a₂, x⟫ = b₂ / ‖a₂‖ := by
    rw [inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div, div_left_inj₀ hn₂]
  rw [h1, h2, hunit, hb]

end

end Papers.arxiv_2105_10384


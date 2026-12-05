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

public import Papers.arxiv_2111_13352.DiscreteWirtinger

/-!
# Polygonal Hermitian Forms and First-Order Discrete Isoperimetric Inequalities

Formalization of Section 3 polygonal Hermitian forms and Section 5 first-order discrete geometric
isoperimetric inequalities of `arXiv:2111.13352v2` (*A unified approach to higher order discrete
and smooth isoperimetric inequalities*), on polygons `z : Fin k → ℂ`: invariants $S(P), F(P), L(P),
\boldsymbol{t}, \boldsymbol{\kappa}$, diagonalization of shift-invariant Hermitian forms
(`IsPolygonalForm`), the polygonal Wirtinger identity, and the discrete Chakerian and equilateral
isoperimetric inequalities with full equality characterizations.

## Main declarations

* `Papers.«arxiv-2111.13352».DiscreteFourier.polygonalSumSqSides`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.polygonalSumSqSides_eq_sum`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.polygonalSignedArea`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.polygonalSignedArea_eq_complex_sum`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.polygonalPerimeter`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.polygonalPerimeter_sq_le`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.polygonalPerimeter_sq_eq_iff`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.polygonalTangent`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.polygonalCurvature`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.polygonalSumSqSides_regularKgon`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.polygonalSignedArea_regularKgon`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.IsPolygonalForm`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.isPolygonalForm_finInner`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.instIsPolygonalFormFinInner`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.isPolygonalForm_diag`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.iterCycDiff_add`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.iterCycDiff_smul`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.iterCycDiff_cycShiftRight_comm`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.iterCycDiff_polygonalCurvature_add`.
* `Papers.«arxiv-2111.13352».DiscreteFourier.polygonal_wirtinger_identity`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_chakerian_tan`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_chakerian_tan_eq_iff`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.equilateral_isoperimetric`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.equilateral_isoperimetric_eq_iff`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_chakerian_sin`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_chakerian_sin_eq_iff`.

## Source correspondence

* `main.tex` (`arXiv:2111.13352v2`, Section 3 & Section 5):
  - Polygonal forms & invariants (`(3.1)`, `(3.2)`): `polygonalSumSqSides`,
    `polygonalSignedArea`, `polygonalSignedArea_eq_complex_sum`, `polygonalPerimeter`,
    `polygonalTangent`, `polygonalCurvature`, `IsPolygonalForm`, `isPolygonalForm_diag`.
  - Proposition 5 (`\label{prop4}`): `polygonal_wirtinger_identity`.
  - Theorem 2 (`\label{thm1}`) & Corollary 1: `discrete_chakerian_tan`,
    `discrete_chakerian_tan_eq_iff`, `equilateral_isoperimetric`,
    `equilateral_isoperimetric_eq_iff`.
  - Theorem 3 (`\label{thm chakerian 2}`): `discrete_chakerian_sin`,
    `discrete_chakerian_sin_eq_iff`.
  - Note: the Introduction pairs `I₁` (Theorem 2) with the positively oriented regular `k`-gon
    rigidity of Theorem 3; see `discrete_chakerian_tan_eq_iff` vs. `discrete_chakerian_sin_eq_iff`
    and `GeometricErrata.not_intro_I1_pos_regular_eq_iff`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2111_13352.DiscreteFourier

/-! ### Section 1: Polygonal Invariants, Symmetries, and Operator Identities -/

section PolygonalInvariants

/-- Sum of squared side lengths $S(P) = \sum_{j=0}^{k-1} |z_{j+1} - z_j|^2$ of a $k$-gon. -/
noncomputable def polygonalSumSqSides {k : ℕ} (z : Fin k → ℂ) : ℝ := finL2Sq (cycDiff z)

/-- Definitional unfolding of `polygonalSumSqSides`. -/
theorem polygonalSumSqSides_def {k : ℕ} :
    (polygonalSumSqSides : (Fin k → ℂ) → ℝ) = fun z ↦ finL2Sq (cycDiff z) := rfl

@[simp, grind =]
theorem polygonalSumSqSides_apply {k : ℕ} (z : Fin k → ℂ) :
    polygonalSumSqSides z = finL2Sq (cycDiff z) := rfl

/-- Explicit side-length sum formula for `polygonalSumSqSides`. -/
theorem polygonalSumSqSides_eq_sum {k : ℕ} (z : Fin k → ℂ) :
    polygonalSumSqSides z = ∑ j : Fin k, ‖z (finRotate k j) - z j‖ ^ 2 := by
  rw [polygonalSumSqSides_apply, finL2Sq_apply]; rfl

/-- Signed area $F(P) = -\frac{1}{2}\mathrm{Im}\langle z, \dot z\rangle$ of a $k$-gon. -/
noncomputable def polygonalSignedArea {k : ℕ} (z : Fin k → ℂ) : ℝ :=
  -(1 / 2 : ℝ) * (finInner z (cycDiff z)).im

/-- Definitional unfolding of `polygonalSignedArea`. -/
theorem polygonalSignedArea_def {k : ℕ} : (polygonalSignedArea : (Fin k → ℂ) → ℝ) =
      fun z ↦ -(1 / 2 : ℝ) * (finInner z (cycDiff z)).im := rfl

@[simp, grind =]
theorem polygonalSignedArea_apply {k : ℕ} (z : Fin k → ℂ) :
    polygonalSignedArea z = -(1 / 2 : ℝ) * (finInner z (cycDiff z)).im := rfl

/-- Complex shoelace formula for `polygonalSignedArea`:
$(F(P) : \mathbb{C}) = (4i)^{-1} \sum_{j=0}^{k-1} (z_{j+1}\bar z_j - z_j\bar z_{j+1})$. -/
theorem polygonalSignedArea_eq_complex_sum {k : ℕ} (z : Fin k → ℂ) :
    (polygonalSignedArea z : ℂ) = (4 * Complex.I)⁻¹ *
      ∑ j : Fin k, (z (finRotate k j) * star (z j) - z j * star (z (finRotate k j))) := by
  have hsum : ∑ j : Fin k, (z (finRotate k j) * star (z j) - z j * star (z (finRotate k j))) =
      -(finInner z (cycDiff z) - star (finInner z (cycDiff z))) := by
    rw [finInner_apply, star_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [cycDiff_apply, star_mul, star_star, star_sub]; ring
  have him : finInner z (cycDiff z) - star (finInner z (cycDiff z)) =
      2 * ((finInner z (cycDiff z)).im : ℂ) * Complex.I := by
    rw [Complex.star_def, Complex.sub_conj]; push_cast; ring
  have h4I : (4 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [polygonalSignedArea_apply, hsum, him]; push_cast; field_simp [h4I]; ring

/-- Perimeter $L(P) = \sum_{j=0}^{k-1} |z_{j+1} - z_j|$ of a $k$-gon. -/
noncomputable def polygonalPerimeter {k : ℕ} (z : Fin k → ℂ) : ℝ := ∑ j : Fin k, ‖cycDiff z j‖

/-- Definitional unfolding of `polygonalPerimeter`. -/
theorem polygonalPerimeter_def {k : ℕ} :
    (polygonalPerimeter : (Fin k → ℂ) → ℝ) = fun z ↦ ∑ j : Fin k, ‖cycDiff z j‖ := rfl

@[simp, grind =]
theorem polygonalPerimeter_apply {k : ℕ} (z : Fin k → ℂ) :
    polygonalPerimeter z = ∑ j : Fin k, ‖cycDiff z j‖ := rfl

private lemma double_sum_sq_diff_eq {k : ℕ} (z : Fin k → ℂ) :
    ∑ i : Fin k, ∑ j : Fin k, (‖cycDiff z i‖ - ‖cycDiff z j‖) ^ 2 =
      2 * ((k : ℝ) * polygonalSumSqSides z - polygonalPerimeter z ^ 2) := by
  have hexp : ∀ i : Fin k, ∑ j : Fin k, (‖cycDiff z i‖ - ‖cycDiff z j‖) ^ 2 =
      (k : ℝ) * ‖cycDiff z i‖ ^ 2 - 2 * ‖cycDiff z i‖ * polygonalPerimeter z +
        polygonalSumSqSides z := fun i ↦ by
    have hpt : ∀ j : Fin k, (‖cycDiff z i‖ - ‖cycDiff z j‖) ^ 2 =
        ‖cycDiff z i‖ ^ 2 - 2 * ‖cycDiff z i‖ * ‖cycDiff z j‖ + ‖cycDiff z j‖ ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      ← polygonalPerimeter_apply, ← finL2Sq_apply, ← polygonalSumSqSides_apply]
  have hmid : ∑ i : Fin k, 2 * ‖cycDiff z i‖ * polygonalPerimeter z =
      2 * polygonalPerimeter z * polygonalPerimeter z := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← polygonalPerimeter_apply]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← finL2Sq_apply,
    ← polygonalSumSqSides_apply]; ring

/-- Cauchy–Schwarz inequality for polygons: $L(P)^2 \le k S(P)$. -/
theorem polygonalPerimeter_sq_le {k : ℕ} (z : Fin k → ℂ) :
    polygonalPerimeter z ^ 2 ≤ (k : ℝ) * polygonalSumSqSides z := by
  have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (‖cycDiff z i‖ - ‖cycDiff z j‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [double_sum_sq_diff_eq] at hnn; linarith

/-- Equality characterization in $L(P)^2 \le k S(P)$: equality holds iff $P$ is equilateral. -/
theorem polygonalPerimeter_sq_eq_iff {k : ℕ} (z : Fin k → ℂ) :
    polygonalPerimeter z ^ 2 = (k : ℝ) * polygonalSumSqSides z ↔
      ∀ i j : Fin k, ‖cycDiff z i‖ = ‖cycDiff z j‖ := by
  have h0 : polygonalPerimeter z ^ 2 = (k : ℝ) * polygonalSumSqSides z ↔
      ∑ i : Fin k, ∑ j : Fin k, (‖cycDiff z i‖ - ‖cycDiff z j‖) ^ 2 = 0 := by
    rw [double_sum_sq_diff_eq]; constructor <;> intro h <;> linarith
  rw [h0, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies]
  refine ⟨fun h i j ↦ ?_, fun h i ↦ Finset.sum_eq_zero fun j _ ↦ by rw [h i j]; ring⟩
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (h i) j (Finset.mem_univ j)))

/-- Discrete tangent vectors $\boldsymbol{t} = \dot z$ of a $k$-gon. -/
def polygonalTangent {k : ℕ} (z : Fin k → ℂ) : Fin k → ℂ := cycDiff z

/-- Definitional unfolding of `polygonalTangent`. -/
theorem polygonalTangent_def {k : ℕ} : (polygonalTangent : (Fin k → ℂ) → Fin k → ℂ) = cycDiff := rfl

@[simp, grind =]
theorem polygonalTangent_apply {k : ℕ} (z : Fin k → ℂ) (j : Fin k) :
    polygonalTangent z j = cycDiff z j := rfl

/-- Discrete curvature vectors $\boldsymbol{\kappa} = \tau \ddot z$ of a $k$-gon. -/
def polygonalCurvature {k : ℕ} (z : Fin k → ℂ) : Fin k → ℂ := cycShiftRight (iterCycDiff 2 z)

/-- Definitional unfolding of `polygonalCurvature`. -/
theorem polygonalCurvature_def {k : ℕ} : (polygonalCurvature : (Fin k → ℂ) → Fin k → ℂ) =
      fun z ↦ cycShiftRight (iterCycDiff 2 z) := rfl

@[simp, grind =]
theorem polygonalCurvature_apply {k : ℕ} (z : Fin k → ℂ) (j : Fin k) :
    polygonalCurvature z j = cycShiftRight (iterCycDiff 2 z) j := rfl

/-- Cyclic differences telescope to zero over `Fin k`. -/
theorem sum_cycDiff_eq_zero {k : ℕ} (z : Fin k → ℂ) : ∑ j : Fin k, cycDiff z j = 0 := by
  simp_rw [cycDiff_apply, Finset.sum_sub_distrib]
  rw [Fintype.sum_equiv (finRotate k) (fun j ↦ z (finRotate k j)) z fun _ ↦ rfl, sub_self]

/-- Translation invariance of the forward cyclic difference `cycDiff`. -/
theorem cycDiff_add_const {k : ℕ} (z : Fin k → ℂ) (c : ℂ) : cycDiff (z + fun _ ↦ c) = cycDiff z :=
  by ext j; simp only [cycDiff_apply, Pi.add_apply]; ring

/-- Translation invariance of `polygonalSumSqSides`. -/
theorem polygonalSumSqSides_add_const {k : ℕ} (z : Fin k → ℂ) (c : ℂ) :
    polygonalSumSqSides (z + fun _ ↦ c) = polygonalSumSqSides z := by
  rw [polygonalSumSqSides_apply, polygonalSumSqSides_apply, cycDiff_add_const]

/-- Translation invariance of `polygonalPerimeter`. -/
theorem polygonalPerimeter_add_const {k : ℕ} (z : Fin k → ℂ) (c : ℂ) :
    polygonalPerimeter (z + fun _ ↦ c) = polygonalPerimeter z := by
  rw [polygonalPerimeter_apply, polygonalPerimeter_apply, cycDiff_add_const]

/-- Translation invariance of `polygonalSignedArea`. -/
theorem polygonalSignedArea_add_const {k : ℕ} (z : Fin k → ℂ) (c : ℂ) :
    polygonalSignedArea (z + fun _ ↦ c) = polygonalSignedArea z := by
  rw [polygonalSignedArea_apply, polygonalSignedArea_apply, cycDiff_add_const, finInner_add_left]
  have hconst : finInner (fun _ : Fin k ↦ c) (cycDiff z) = 0 := by
    rw [finInner_apply, ← Finset.mul_sum, ← star_sum, sum_cycDiff_eq_zero, star_zero, mul_zero]
  rw [hconst, add_zero]

/-- Complex conjugation commutes with `cycDiff`. -/
theorem cycDiff_star {k : ℕ} (z : Fin k → ℂ) : cycDiff (star z) = star (cycDiff z) := by
  ext j; simp only [cycDiff_apply, Pi.star_apply, star_sub]

/-- Complex conjugation preserves `polygonalSumSqSides`. -/
theorem polygonalSumSqSides_star {k : ℕ} (z : Fin k → ℂ) :
    polygonalSumSqSides (star z) = polygonalSumSqSides z := by
  rw [polygonalSumSqSides_apply, polygonalSumSqSides_apply, cycDiff_star, finL2Sq_apply,
    finL2Sq_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.star_apply, norm_star]

/-- Complex conjugation preserves `polygonalPerimeter`. -/
theorem polygonalPerimeter_star {k : ℕ} (z : Fin k → ℂ) :
    polygonalPerimeter (star z) = polygonalPerimeter z := by
  rw [polygonalPerimeter_apply, polygonalPerimeter_apply, cycDiff_star]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.star_apply, norm_star]

/-- Complex conjugation negates `polygonalSignedArea`. -/
theorem polygonalSignedArea_star {k : ℕ} (z : Fin k → ℂ) :
    polygonalSignedArea (star z) = -polygonalSignedArea z := by
  rw [polygonalSignedArea_apply, polygonalSignedArea_apply, cycDiff_star]
  have hinner : finInner (star z) (star (cycDiff z)) = star (finInner z (cycDiff z)) := by
    simp only [finInner_apply, Pi.star_apply, star_sum, star_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hinner, Complex.star_def, Complex.conj_im]; ring

/-- Quadratic scaling of `polygonalSumSqSides` under `c • z`. -/
theorem polygonalSumSqSides_smul {k : ℕ} (c : ℂ) (z : Fin k → ℂ) :
    polygonalSumSqSides (c • z) = ‖c‖ ^ 2 * polygonalSumSqSides z := by
  rw [polygonalSumSqSides_apply, polygonalSumSqSides_apply, cycDiff_smul, finL2Sq_smul]

/-- Linear scaling of `polygonalPerimeter` under `c • z`. -/
theorem polygonalPerimeter_smul {k : ℕ} (c : ℂ) (z : Fin k → ℂ) :
    polygonalPerimeter (c • z) = ‖c‖ * polygonalPerimeter z := by
  rw [polygonalPerimeter_apply, polygonalPerimeter_apply, cycDiff_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, norm_mul]

/-- Quadratic scaling of `polygonalSignedArea` under `c • z`. -/
theorem polygonalSignedArea_smul {k : ℕ} (c : ℂ) (z : Fin k → ℂ) :
    polygonalSignedArea (c • z) = ‖c‖ ^ 2 * polygonalSignedArea z := by
  rw [polygonalSignedArea_apply, polygonalSignedArea_apply, cycDiff_smul, finInner_smul_left,
    finInner_smul_right, ← mul_assoc, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.im_ofReal_mul]; ring

/-- Sum of squared side lengths of the `ν`-th regular `k`-gon. -/
theorem polygonalSumSqSides_regularKgon (k ν : ℕ) :
    polygonalSumSqSides (regularKgon k ν) = 4 * (k : ℝ) * Real.sin (ν * Real.pi / k) ^ 2 := by
  rw [polygonalSumSqSides_apply, cycDiff_regularKgon, finL2Sq_smul, norm_sq_omega_sub_one,
    finL2Sq_regularKgon]; ring

/-- Signed area of the `ν`-th regular `k`-gon:
$F(R_\nu) = k \sin(\nu \pi / k) \cos(\nu \pi / k)$. -/
theorem polygonalSignedArea_regularKgon (k ν : ℕ) : polygonalSignedArea (regularKgon k ν) =
      (k : ℝ) * Real.sin (ν * Real.pi / k) * Real.cos (ν * Real.pi / k) := by
  have hinner : finInner (regularKgon k ν) (regularKgon k ν) = (k : ℂ) := by
    rw [← finL2Sq_eq_finInner, finL2Sq_regularKgon, Complex.ofReal_natCast]
  rw [polygonalSignedArea_apply, cycDiff_regularKgon, finInner_smul_right, hinner,
    Complex.star_def, map_sub, map_one, omega_apply,
    show (2 : ℂ) * Real.pi * Complex.I * ν / k =
      ((2 * (ν * Real.pi / k) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, mul_zero, add_zero,
    Complex.sub_im, Complex.one_im, sub_zero, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.add_im, Complex.ofReal_im, Complex.neg_im, Complex.I_im,
    Complex.ofReal_re, Complex.I_re, mul_neg, mul_one, zero_add]
  rw [Real.sin_two_mul]; ring

/-- Complex conjugation maps `regularKgon k n` to `regularKgon k (k - n)` for `n ≤ k`. -/
theorem star_regularKgon {k n : ℕ} (hn : n ≤ k) :
    star (regularKgon k n) = regularKgon k (k - n) := by
  ext j; have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := j.isLt; omega)
  rw [Pi.star_apply, regularKgon_apply, regularKgon_apply, star_omega, omega_apply, omega_apply,
    ← Complex.exp_neg]
  have hdiff : (2 : ℂ) * Real.pi * Complex.I * ((k - n) * j.1 : ℕ) / k =
      -((2 : ℂ) * Real.pi * Complex.I * (n * j.1 : ℕ) / k) +
        (j.1 : ℕ) * (2 * Real.pi * Complex.I) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn]; field_simp [hk0]; ring
  rw [hdiff, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- Additivity of `iterCycDiff`. -/
theorem iterCycDiff_add {k : ℕ} (j : ℕ) (z w : Fin k → ℂ) :
    iterCycDiff j (z + w) = iterCycDiff j z + iterCycDiff j w := by
  induction j with | zero => rfl | succ j ih => simp only [iterCycDiff_succ, ih, cycDiff_add]

/-- Complex homogeneity of `iterCycDiff`. -/
theorem iterCycDiff_smul {k : ℕ} (j : ℕ) (c : ℂ) (z : Fin k → ℂ) :
    iterCycDiff j (c • z) = c • iterCycDiff j z := by
  induction j with | zero => rfl | succ j ih => simp only [iterCycDiff_succ, ih, cycDiff_smul]

/-- Commutation of `cycDiff` with `cycShiftRight`. -/
theorem cycDiff_cycShiftRight_comm {k : ℕ} (z : Fin k → ℂ) :
    cycDiff (cycShiftRight z) = cycShiftRight (cycDiff z) := by
  ext j; simp only [cycDiff_apply, cycShiftRight_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]

/-- Commutation of `iterCycDiff j` with `cycShiftRight`. -/
theorem iterCycDiff_cycShiftRight_comm {k : ℕ} (j : ℕ) (z : Fin k → ℂ) :
    iterCycDiff j (cycShiftRight z) = cycShiftRight (iterCycDiff j z) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterCycDiff_succ, iterCycDiff_succ, ih, cycDiff_cycShiftRight_comm]

/-- Identification of $D^l(\boldsymbol{\kappa} + 4 \sin^2(\pi / k) z)$ with the shifted difference
expression used in `discrete_wirtinger_S`. -/
theorem iterCycDiff_polygonalCurvature_add {k : ℕ} (l : ℕ) (z : Fin k → ℂ) :
    iterCycDiff l (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z) =
      cycShiftRight (iterCycDiff (l + 2) z) +
        (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z := by
  have hcomp : iterCycDiff l (iterCycDiff 2 z) = iterCycDiff (l + 2) z := by
    rw [iterCycDiff_def, iterCycDiff_def, iterCycDiff_def, ← Function.iterate_add_apply]
  rw [iterCycDiff_add, iterCycDiff_smul, polygonalCurvature_def, iterCycDiff_cycShiftRight_comm,
    hcomp]

end PolygonalInvariants

/-! ### Section 2: Polygonal Hermitian Forms and Spectral Diagonalization -/

section PolygonalForms

/-- A polygonal form on `Fin k → ℂ` is a Hermitian form invariant under `cycShiftRight`. -/
class IsPolygonalForm {k : ℕ} (I : (Fin k → ℂ) → (Fin k → ℂ) → ℂ) : Prop where
  /-- Left additivity of the Hermitian form. -/
  add_left : ∀ z₁ z₂ w, I (z₁ + z₂) w = I z₁ w + I z₂ w
  /-- Left complex homogeneity of the Hermitian form. -/
  smul_left : ∀ (c : ℂ) z w, I (c • z) w = c * I z w
  /-- Conjugate symmetry (`star (I z w) = I w z`). -/
  conj_symm : ∀ z w, star (I z w) = I w z
  /-- Invariance under the right cyclic shift `cycShiftRight`. -/
  shift_invariant : ∀ z w, I (cycShiftRight z) (cycShiftRight w) = I z w

@[simp, grind =]
theorem isPolygonalForm_iff {k : ℕ} {I : (Fin k → ℂ) → (Fin k → ℂ) → ℂ} : IsPolygonalForm I ↔
      (∀ z₁ z₂ w, I (z₁ + z₂) w = I z₁ w + I z₂ w) ∧
        (∀ (c : ℂ) z w, I (c • z) w = c * I z w) ∧
        (∀ z w, star (I z w) = I w z) ∧
        (∀ z w, I (cycShiftRight z) (cycShiftRight w) = I z w) :=
  ⟨fun h ↦ ⟨h.add_left, h.smul_left, h.conj_symm, h.shift_invariant⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma isPolygonalForm_smul_right {k : ℕ} {I : (Fin k → ℂ) → (Fin k → ℂ) → ℂ}
    (hI : IsPolygonalForm I) (c : ℂ) (z w : Fin k → ℂ) : I z (c • w) = star c * I z w := by
  rw [← hI.conj_symm, hI.smul_left, star_mul, hI.conj_symm, mul_comm]

private lemma isPolygonalForm_sum_left {k : ℕ} {ι : Type*} {I : (Fin k → ℂ) → (Fin k → ℂ) → ℂ}
    (hI : IsPolygonalForm I) (s : Finset ι) (f : ι → Fin k → ℂ) (w : Fin k → ℂ) :
    I (∑ i ∈ s, f i) w = ∑ i ∈ s, I (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    simpa only [zero_smul, zero_mul] using hI.smul_left 0 0 w
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hI.add_left, ih]

/-- Distinct indices in `Fin k` yield distinct `k`-th roots of unity `omega k ν.1`. -/
theorem omega_ne_omega_of_ne {k : ℕ} {ν μ : Fin k} (h : ν ≠ μ) :
    omega k ν.1 ≠ omega k μ.1 := fun heq ↦ by
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (((μ.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / k) = 1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * (((μ.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / k =
        (2 : ℂ) * Real.pi * Complex.I * μ.1 / k - (2 : ℂ) * Real.pi * Complex.I * ν.1 / k by
          push_cast; ring, Complex.exp_sub, ← omega_apply, ← omega_apply, heq, omega_apply,
      div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ν.isLt; omega)
  have hdiv : (((μ.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / (k : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI (by
      calc (2 : ℂ) * Real.pi * Complex.I * ((((μ.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / k)
          = (2 : ℂ) * Real.pi * Complex.I * (((μ.1 : ℤ) - (ν.1 : ℤ) : ℤ) : ℂ) / k := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) := by ring)
  have hint : (μ.1 : ℤ) - (ν.1 : ℤ) = n * (k : ℤ) := by exact_mod_cast (div_eq_iff hkC).mp hdiv
  have hlt1 : -(k : ℤ) < (μ.1 : ℤ) - (ν.1 : ℤ) := by have := ν.isLt; omega
  have hlt2 : (μ.1 : ℤ) - (ν.1 : ℤ) < (k : ℤ) := by have := μ.isLt; omega
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · have : n ≤ -1 := by omega
    nlinarith
  · rw [zero_mul] at hint; exact h (Fin.ext (by omega)).symm
  · have : 1 ≤ n := by omega
    nlinarith

/-- Diagonalization of any polygonal Hermitian form in the discrete Fourier basis (`1 ≤ k`):
$I(z, z) = \sum_{\nu=0}^{k-1} |\zeta_\nu|^2 I(R_\nu, R_\nu)$. -/
theorem isPolygonalForm_diag {k : ℕ} (hk : 1 ≤ k) {I : (Fin k → ℂ) → (Fin k → ℂ) → ℂ}
    (hI : IsPolygonalForm I) (z : Fin k → ℂ) :
    I z z =
      ∑ ν : Fin k, (‖fourierCoeff k z ν‖ ^ 2 : ℂ) * I (regularKgon k ν) (regularKgon k ν) := by
  have hsr : ∀ (x : Fin k → ℂ) (s : Finset (Fin k)) (g : Fin k → Fin k → ℂ),
      I x (∑ i ∈ s, g i) = ∑ i ∈ s, I x (g i) := fun x s g ↦ by
    rw [← hI.conj_symm, isPolygonalForm_sum_left hI, star_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ hI.conj_symm _ _
  have horth : ∀ ν μ : Fin k, ν ≠ μ → I (regularKgon k ν) (regularKgon k μ) = 0 := fun ν μ hne ↦ by
    have hsh := hI.shift_invariant (regularKgon k ν) (regularKgon k μ)
    rw [cycShiftRight_regularKgon, cycShiftRight_regularKgon, hI.smul_left,
      isPolygonalForm_smul_right hI, star_star, ← mul_assoc] at hsh
    have hne1 : 1 - star (omega k ν.1) * omega k μ.1 ≠ 0 := fun h0 ↦ by
      have hmul : (omega k ν.1)⁻¹ * omega k μ.1 = 1 := by
        rw [← star_omega]; exact (sub_eq_zero.mp h0).symm
      have hinv := congrArg (omega k ν.1 * ·) hmul
      rw [← mul_assoc, mul_inv_cancel₀ (by rw [omega_apply]; exact Complex.exp_ne_zero _),
        one_mul, mul_one] at hinv
      exact omega_ne_omega_of_ne hne hinv.symm
    exact (mul_eq_zero.mp (by linear_combination -hsh)).resolve_left hne1
  conv_lhs => rw [fourier_expansion hk z]
  rw [isPolygonalForm_sum_left hI]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hsr, Finset.sum_eq_single ν]
  · rw [hI.smul_left, isPolygonalForm_smul_right hI, ← mul_assoc, Complex.star_def,
      Complex.mul_conj', ← Complex.ofReal_pow]
  · intro μ _ hμν
    rw [hI.smul_left, isPolygonalForm_smul_right hI, horth ν μ hμν.symm, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ ν) h

/-- The standard Hermitian inner product `finInner` is a polygonal form. -/
theorem isPolygonalForm_finInner (k : ℕ) : IsPolygonalForm (finInner (k := k)) where
  add_left := finInner_add_left
  smul_left := finInner_smul_left
  conj_symm := finInner_conj_symm
  shift_invariant z w := by
    simp only [finInner_apply, cycShiftRight_apply]
    exact Fintype.sum_equiv (finRotate k).symm _ _ fun _ ↦ rfl

/-- Canonical `IsPolygonalForm` instance for the standard Hermitian inner product `finInner`. -/
instance instIsPolygonalFormFinInner (k : ℕ) : IsPolygonalForm (finInner (k := k)) :=
  isPolygonalForm_finInner k

end PolygonalForms

/-! ### Section 3: Polygonal Wirtinger Identity and Discrete Chakerian Inequalities -/

section DiscreteChakerian

private lemma finInner_cycDiff_re_eq {k : ℕ} (z : Fin k → ℂ) :
    (finInner z (cycDiff z)).re = -(1 / 2 : ℝ) * polygonalSumSqSides z := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  have hcast : ((2 * (finInner z (cycDiff z)).re : ℝ) : ℂ) = -(polygonalSumSqSides z : ℂ) := by
    rw [polygonalSumSqSides_apply, finL2Sq_eq_finInner]
    have h2re : ((2 * (finInner z (cycDiff z)).re : ℝ) : ℂ) =
        finInner z (cycDiff z) + finInner (cycDiff z) z := by
      rw [← finInner_conj_symm z (cycDiff z), Complex.star_def, Complex.add_conj]
    rw [h2re, finInner_apply, finInner_apply, finInner_apply, ← Finset.sum_add_distrib]
    have hrot : ∑ j : Fin k, z (finRotate k j) * star (z (finRotate k j)) =
        ∑ j : Fin k, z j * star (z j) := Fintype.sum_equiv (finRotate k) _ _ fun _ ↦ rfl
    have hexp : ∑ j : Fin k, cycDiff z j * star (cycDiff z j) =
        (∑ j : Fin k, z (finRotate k j) * star (z (finRotate k j))) +
          (∑ j : Fin k, z j * star (z j)) -
          ∑ j : Fin k, (z (finRotate k j) * star (z j) + z j * star (z (finRotate k j))) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [cycDiff_apply, star_sub]; ring
    have hsum : ∑ j : Fin k, (z j * star (cycDiff z j) + cycDiff z j * star (z j)) =
        (∑ j : Fin k, (z (finRotate k j) * star (z j) + z j * star (z (finRotate k j)))) -
          ((∑ j : Fin k, z j * star (z j)) + ∑ j : Fin k, z j * star (z j)) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [cycDiff_apply, star_sub]; ring
    rw [hexp, hrot, hsum]; ring
  have hreal : 2 * (finInner z (cycDiff z)).re = -polygonalSumSqSides z := by exact_mod_cast hcast
  linarith

/-- Polygonal Wirtinger identity relating $\|\dot z\|^2 - 4\sin^2(\pi/k)\|z\|^2$ to the
isoperimetric deficit and $\|\boldsymbol{t} - 2i\sin(\pi/k)e^{i\pi/k} z\|^2$. -/
theorem polygonal_wirtinger_identity {k : ℕ} (z : Fin k → ℂ) :
    finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z =
      2 * Real.cos (Real.pi / k) ^ 2 *
          (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) -
        finL2Sq (polygonalTangent z - (2 * Complex.I * Real.sin (Real.pi / k) *
          Complex.exp (Complex.I * Real.pi / k)) • z) := by
  set α : ℝ := Real.pi / k
  set μ : ℂ := 2 * Complex.I * Real.sin α * Complex.exp (Complex.I * α)
  have hμ_eq : 2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k) =
      μ := by dsimp only [μ, α]; congr 2; push_cast; ring
  have hnorm_μ : ‖μ‖ ^ 2 = 4 * Real.sin α ^ 2 := by
    dsimp only [μ]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * (α : ℂ) = ((α : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, sq_abs]; ring
  have hexp_norm : finL2Sq (cycDiff z - μ • z) = finL2Sq (cycDiff z) +
      4 * Real.sin α ^ 2 * finL2Sq z - 2 * (finInner (cycDiff z) (μ • z)).re := by
    rw [sub_eq_add_neg, ← neg_smul, finL2Sq_add, finL2Sq_smul, norm_neg, hnorm_μ,
      finInner_smul_right, star_neg, neg_mul, Complex.neg_re, ← finInner_smul_right]; ring
  have hcross : (finInner (cycDiff z) (μ • z)).re =
      -2 * Real.sin α * (Complex.exp (Complex.I * α) * finInner z (cycDiff z)).im := by
    have hconj : (finInner (cycDiff z) (μ • z)).re = (μ * finInner z (cycDiff z)).re := by
      rw [finInner_smul_right, ← finInner_conj_symm z (cycDiff z), ← star_mul,
        Complex.star_def, Complex.conj_re, mul_comm]
    rw [hconj]; dsimp only [μ]
    rw [show (2 : ℂ) * Complex.I * (Real.sin α : ℂ) * Complex.exp (Complex.I * α) *
          finInner z (cycDiff z) = ((2 * Real.sin α : ℝ) : ℂ) *
          (Complex.I * (Complex.exp (Complex.I * α) * finInner z (cycDiff z))) by
      push_cast; ring, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
  have him_exp : (Complex.exp (Complex.I * α) * finInner z (cycDiff z)).im =
      Real.sin α * (finInner z (cycDiff z)).re + Real.cos α * (finInner z (cycDiff z)).im := by
    rw [show Complex.I * (α : ℂ) = ((α : ℝ) : ℂ) * Complex.I by ring, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im]; ring
  have hcos_tan : Real.cos α ^ 2 * Real.tan α = Real.sin α * Real.cos α := by
    by_cases hc : Real.cos α = 0
    · simp [hc]
    · rw [Real.tan_eq_sin_div_cos]; field_simp [hc]
  have hF : (finInner z (cycDiff z)).im = -2 * polygonalSignedArea z := by
    rw [polygonalSignedArea_apply]; ring
  have hS := finInner_cycDiff_re_eq z
  change finL2Sq (cycDiff z) - 4 * Real.sin α ^ 2 * finL2Sq z =
    2 * Real.cos α ^ 2 * (polygonalSumSqSides z - 4 * Real.tan α * polygonalSignedArea z) -
      finL2Sq (cycDiff z - (2 * Complex.I * Real.sin (Real.pi / k) *
        Complex.exp (Complex.I * Real.pi / k)) • z)
  rw [hμ_eq, hexp_norm, hcross, him_exp, hF, hS]; rw [polygonalSumSqSides_apply] at *
  linear_combination -2 * finL2Sq (cycDiff z) * Real.sin_sq_add_cos_sq α +
    8 * polygonalSignedArea z * hcos_tan

private lemma pi_div_k_bounds {k : ℕ} (hk : 3 ≤ k) :
    0 < Real.sin (Real.pi / k) ∧ 0 < Real.cos (Real.pi / k) ∧ Real.cos (Real.pi / k) < 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < Real.pi / k := div_pos Real.pi_pos hk_pos
  have hlt : Real.pi / k < Real.pi / 2 := (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
      (by exact_mod_cast hk : (3 : ℝ) ≤ k)).trans_lt (by linarith [Real.pi_pos])
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩, ?_⟩
  simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨hpos.le, by linarith [Real.pi_pos]⟩ hpos

private lemma omega_one_sub_one_eq (k : ℕ) :
    omega k 1 - 1 =
      2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k) := by
  set α : ℝ := Real.pi / k
  rw [omega_apply, Nat.cast_one, mul_one,
    show (2 : ℂ) * Real.pi * Complex.I / k = ((2 * α : ℝ) : ℂ) * Complex.I by
      dsimp [α]; push_cast; ring,
    show Complex.I * (Real.pi : ℂ) / k = ((α : ℝ) : ℂ) * Complex.I by dsimp [α]; push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_two_mul', Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq α
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.mul_im, Complex.add_im]; linarith
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.one_im, Complex.im_ofNat,
      Complex.re_ofNat, Complex.mul_re, Complex.add_re]; linarith

private lemma chakerian_norm_rescale {k : ℕ} (hk : 3 ≤ k) (z : Fin k → ℂ) :
    2 * Real.tan (Real.pi / k) ^ 2 *
        finL2Sq (z + ((Complex.I * Complex.exp (-Complex.I * Real.pi / k)) /
          (2 * Real.sin (Real.pi / k))) • polygonalTangent z) =
      (2 * Real.cos (Real.pi / k) ^ 2)⁻¹ *
        finL2Sq (polygonalTangent z - (2 * Complex.I * Real.sin (Real.pi / k) *
          Complex.exp (Complex.I * Real.pi / k)) • z) := by
  obtain ⟨hsin, hcos, _⟩ := pi_div_k_bounds hk
  set α : ℝ := Real.pi / k
  set μ : ℂ := 2 * Complex.I * Real.sin α * Complex.exp (Complex.I * α)
  set c : ℂ := (Complex.I * Complex.exp (-Complex.I * α)) / (2 * Real.sin α)
  have hc_mul : c * μ = -1 := by
    dsimp only [c, μ]
    have hs : ((2 * Real.sin α : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : 2 * Real.sin α ≠ 0)
    have hexp : Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (α : ℂ) + Complex.I * (α : ℂ) = 0 by ring,
        Complex.exp_zero]
    calc ((Complex.I * Complex.exp (-Complex.I * α)) / (2 * Real.sin α)) *
            (2 * Complex.I * Real.sin α * Complex.exp (Complex.I * α))
        = (Complex.I * Complex.I) * (Complex.exp (-Complex.I * α) * Complex.exp (Complex.I * α)) *
            (((2 * Real.sin α : ℝ) : ℂ) / ((2 * Real.sin α : ℝ) : ℂ)) := by push_cast; ring
      _ = (-1) * 1 * 1 := by rw [Complex.I_mul_I, hexp, div_self hs]
      _ = -1 := by ring
  have hvec : z + c • polygonalTangent z = c • (polygonalTangent z - μ • z) := by
    rw [smul_sub, smul_smul, hc_mul, neg_one_smul, sub_neg_eq_add, add_comm]
  have hnorm_c : ‖c‖ ^ 2 = (4 * Real.sin α ^ 2)⁻¹ := by
    dsimp only [c]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul,
      show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hsin.le, div_pow, one_pow, mul_pow, one_div]; norm_num
  rw [show -Complex.I * (Real.pi : ℂ) / k = -Complex.I * α by dsimp [α]; push_cast; ring,
    show Complex.I * (Real.pi : ℂ) / k = Complex.I * α by dsimp [α]; push_cast; ring]
  change 2 * Real.tan α ^ 2 * finL2Sq (z + c • polygonalTangent z) =
    (2 * Real.cos α ^ 2)⁻¹ * finL2Sq (polygonalTangent z - μ • z)
  rw [hvec, finL2Sq_smul, hnorm_c, ← mul_assoc, Real.tan_eq_sin_div_cos]
  congr 1; field_simp [hsin.ne', hcos.ne']; norm_num

private lemma wirtinger_m1_eq {k : ℕ} (z : Fin k → ℂ) :
    coeffS k 1 0 * (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
        ∑ l ∈ Finset.range (1 - 1), coeffS k 1 (l + 1) *
          finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
            (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z) =
      finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z := by
  have hs0 : coeffS k 1 0 = 1 := by rw [coeffS_zero_eq_prod le_rfl]; simp
  rw [hs0, one_mul, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]

/-- Discrete Chakerian isoperimetric inequality (tangent form): for `3 ≤ k` and a zero-sum
$k$-gon $z$,
$S(P) - 4\tan(\pi/k) F(P) \ge 2\tan^2(\pi/k)\|z + ie^{-i\pi/k}\boldsymbol{t}/(2\sin(\pi/k))\|^2$. -/
theorem discrete_chakerian_tan {k : ℕ} (hk : 3 ≤ k) {z : Fin k → ℂ} (hz : ∑ j : Fin k, z j = 0) :
    2 * Real.tan (Real.pi / k) ^ 2 *
        finL2Sq (z + ((Complex.I * Complex.exp (-Complex.I * Real.pi / k)) /
          (2 * Real.sin (Real.pi / k))) • polygonalTangent z) ≤
      polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z := by
  obtain ⟨_, hcos, _⟩ := pi_div_k_bounds hk
  have hw := discrete_wirtinger_S (k := k) (m := 1) le_rfl (by omega) hz
  rw [wirtinger_m1_eq, polygonal_wirtinger_identity] at hw
  rw [chakerian_norm_rescale hk,
    inv_mul_le_iff₀ (by positivity : 0 < 2 * Real.cos (Real.pi / k) ^ 2)]; linarith

/-- Equality characterization for `discrete_chakerian_tan`: equality holds iff
$z = \zeta_1 R_1 + \zeta_{k-1} R_{k-1}$. -/
theorem discrete_chakerian_tan_eq_iff {k : ℕ} (hk : 3 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ j : Fin k, z j = 0) :
    polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z =
        2 * Real.tan (Real.pi / k) ^ 2 *
          finL2Sq (z + ((Complex.I * Complex.exp (-Complex.I * Real.pi / k)) /
            (2 * Real.sin (Real.pi / k))) • polygonalTangent z) ↔
      ∃ ζ₁ ζ₂ : ℂ, z = ζ₁ • regularKgon k 1 + ζ₂ • regularKgon k (k - 1) := by
  obtain ⟨_, hcos, _⟩ := pi_div_k_bounds hk
  have h2c : (2 * Real.cos (Real.pi / k) ^ 2) ≠ 0 := by positivity
  rw [chakerian_norm_rescale hk]
  have heq0 : polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z =
        (2 * Real.cos (Real.pi / k) ^ 2)⁻¹ * finL2Sq (polygonalTangent z -
          (2 * Complex.I * Real.sin (Real.pi / k) *
            Complex.exp (Complex.I * Real.pi / k)) • z) ↔
      finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z = 0 := by
    rw [polygonal_wirtinger_identity]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congrArg (2 * Real.cos (Real.pi / k) ^ 2 * ·) h
      rw [mul_inv_cancel_left₀ h2c] at hmul; linarith
    · rw [show finL2Sq (polygonalTangent z - (2 * Complex.I * Real.sin (Real.pi / k) *
          Complex.exp (Complex.I * Real.pi / k)) • z) = 2 * Real.cos (Real.pi / k) ^ 2 *
          (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) by linarith,
        inv_mul_cancel_left₀ h2c]
  rw [heq0, ← wirtinger_m1_eq z, discrete_wirtinger_S_eq_iff (k := k) (m := 1) le_rfl (by omega) hz]
  refine ⟨fun h ↦ ⟨fourierCoeff k z ⟨1, by omega⟩, fourierCoeff k z ⟨k - 1, by omega⟩, ?_⟩, ?_⟩
  · conv_lhs => rw [fourier_expansion (by omega) z]
    have h0 := (sum_eq_zero_iff_fourierCoeff_zero (by omega) z).mp hz
    have h1ne : (⟨1, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ := fun e ↦ by
      have := congrArg Fin.val e; dsimp at this; omega
    rw [← Finset.sum_subset
      (Finset.subset_univ ({⟨1, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin k))),
      Finset.sum_pair h1ne]
    intro ν _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hne1 : ν.1 ≠ 1 := fun e ↦ hnot.1 (Fin.ext e)
    have hnekm1 : ν.1 ≠ k - 1 := fun e ↦ hnot.2 (Fin.ext e)
    by_cases hν0 : ν.1 = 0
    · rw [show ν = ⟨0, by omega⟩ from Fin.ext hν0, h0, zero_smul]
    · rw [h ν (by omega) (by have := ν.isLt; omega), zero_smul]
  · rintro ⟨ζ₁, ζ₂, rfl⟩ ν h1 h2
    rw [fourierCoeff_add, fourierCoeff_smul, fourierCoeff_smul,
      fourierCoeff_regularKgon_nat (by omega) ν, fourierCoeff_regularKgon_nat (by omega) ν,
      ite_eq_right (by omega), ite_eq_right (by omega)]; ring

private lemma isoperimetric_zero_iff_regular_pos {k : ℕ} (hk : 3 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ j : Fin k, z j = 0) :
    polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z = 0 ↔
      ∃ a : ℂ, z = a • regularKgon k 1 := by
  obtain ⟨_, hcos, _⟩ := pi_div_k_bounds hk
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · have hle := discrete_chakerian_tan hk hz; rw [hzero] at hle
    have hmul0 := le_antisymm hle (mul_nonneg (by positivity) (finL2Sq_nonneg _))
    rw [chakerian_norm_rescale hk, mul_eq_zero,
      or_iff_right (inv_ne_zero (by positivity : (2 * Real.cos (Real.pi / k) ^ 2) ≠ 0)),
      finL2Sq_eq_zero_iff, sub_eq_zero] at hmul0
    refine ⟨fourierCoeff k z ⟨1, by omega⟩, ?_⟩
    conv_lhs => rw [fourier_expansion (by omega) z]
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · intro ν _ hν1
      have hfc := congrArg (fun w ↦ fourierCoeff k w ν) hmul0
      change fourierCoeff k (cycDiff z) ν = _ at hfc
      rw [fourierCoeff_cycDiff, fourierCoeff_smul, ← omega_one_sub_one_eq] at hfc
      have hdiff : (omega k ν.1 - omega k 1) * fourierCoeff k z ν = 0 := by linear_combination hfc
      rw [(mul_eq_zero.mp hdiff).resolve_left
        (sub_ne_zero.mpr (omega_ne_omega_of_ne (ν := ν) (μ := ⟨1, by omega⟩) hν1)), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨a, rfl⟩
    rw [polygonalSumSqSides_smul, polygonalSignedArea_smul, polygonalSumSqSides_regularKgon,
      polygonalSignedArea_regularKgon, Nat.cast_one, one_mul, Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']; ring

/-- Equilateral polygonal isoperimetric inequality (without assuming centroid `0`): for `3 ≤ k`
and any equilateral $k$-gon $z$, $4 k \tan(\pi/k) |F(P)| \le L(P)^2$. -/
theorem equilateral_isoperimetric {k : ℕ} (hk : 3 ≤ k) {z : Fin k → ℂ}
    (heq : ∀ i j : Fin k, ‖cycDiff z i‖ = ‖cycDiff z j‖) :
    4 * (k : ℝ) * Real.tan (Real.pi / k) * |polygonalSignedArea z| ≤
      polygonalPerimeter z ^ 2 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c : ℂ := (k : ℂ)⁻¹ * ∑ j : Fin k, z j; set w : Fin k → ℂ := z + fun _ ↦ -c
  have hw_sum : ∑ j : Fin k, w j = 0 := by
    simp only [w, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_neg, c, mul_inv_cancel_left₀ hkC, add_neg_cancel]
  have hw_star_sum : ∑ j : Fin k, star w j = 0 := by
    simp only [Pi.star_apply, ← star_sum, hw_sum, star_zero]
  have h1 := (mul_nonneg (by positivity) (finL2Sq_nonneg _)).trans
    (discrete_chakerian_tan hk hw_sum)
  have h2 := (mul_nonneg (by positivity) (finL2Sq_nonneg _)).trans
    (discrete_chakerian_tan hk hw_star_sum)
  rw [polygonalSumSqSides_star, polygonalSignedArea_star] at h2
  rw [polygonalSumSqSides_add_const, polygonalSignedArea_add_const] at h1 h2
  have habs : 4 * Real.tan (Real.pi / k) * |polygonalSignedArea z| ≤ polygonalSumSqSides z := by
    rcases le_total 0 (polygonalSignedArea z) with hF | hF
    · rw [abs_of_nonneg hF]; linarith
    · rw [abs_of_nonpos hF]; linarith
  rw [(polygonalPerimeter_sq_eq_iff z).mpr heq]; nlinarith

/-- Equality characterization for `equilateral_isoperimetric`: equality holds iff $z$ is a
translated dilated-rotated regular $k$-gon (positively or negatively oriented). -/
theorem equilateral_isoperimetric_eq_iff {k : ℕ} (hk : 3 ≤ k) {z : Fin k → ℂ}
    (heq : ∀ i j : Fin k, ‖cycDiff z i‖ = ‖cycDiff z j‖) :
    4 * (k : ℝ) * Real.tan (Real.pi / k) * |polygonalSignedArea z| = polygonalPerimeter z ^ 2 ↔
      ∃ c a : ℂ, z = (fun _ ↦ c) + a • regularKgon k 1 ∨
        z = (fun _ ↦ c) + a • regularKgon k (k - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(polygonalPerimeter_sq_eq_iff z).mpr heq]
  constructor
  · intro heqA
    set c : ℂ := (k : ℂ)⁻¹ * ∑ j : Fin k, z j; set w : Fin k → ℂ := z + fun _ ↦ -c
    have hw_sum : ∑ j : Fin k, w j = 0 := by
      simp only [w, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_neg, c, mul_inv_cancel_left₀ hkC, add_neg_cancel]
    have hz_eq : z = (fun _ ↦ c) + w := by ext j; simp only [w, Pi.add_apply]; ring
    have hSF : polygonalSumSqSides w = 4 * Real.tan (Real.pi / k) * |polygonalSignedArea w| := by
      rw [polygonalSumSqSides_add_const, polygonalSignedArea_add_const]; nlinarith
    rcases le_total 0 (polygonalSignedArea w) with hF | hF
    · rw [abs_of_nonneg hF] at hSF
      obtain ⟨a, ha⟩ := (isoperimetric_zero_iff_regular_pos hk hw_sum).mp (by linarith)
      exact ⟨c, a, Or.inl (by rw [hz_eq, ha])⟩
    · rw [abs_of_nonpos hF] at hSF
      have hw_star_sum : ∑ j : Fin k, star w j = 0 := by
        simp only [Pi.star_apply, ← star_sum, hw_sum, star_zero]
      obtain ⟨a, ha⟩ := (isoperimetric_zero_iff_regular_pos hk hw_star_sum).mp
        (by rw [polygonalSumSqSides_star, polygonalSignedArea_star]; linarith)
      refine ⟨c, star a, Or.inr ?_⟩
      have hw' : w = star a • regularKgon k (k - 1) := by
        have := congrArg star ha
        rwa [star_star, star_smul, star_regularKgon (by omega : 1 ≤ k)] at this
      rw [hz_eq, hw']
  · rintro ⟨c, a, rfl | rfl⟩
    · obtain ⟨hsin, hcos, _⟩ := pi_div_k_bounds hk
      rw [add_comm, polygonalSignedArea_add_const, polygonalSumSqSides_add_const,
        polygonalSignedArea_smul, polygonalSumSqSides_smul, polygonalSignedArea_regularKgon,
        polygonalSumSqSides_regularKgon, Nat.cast_one, one_mul, abs_of_nonneg (by positivity),
        Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
    · obtain ⟨hsin, hcos, _⟩ := pi_div_k_bounds hk
      rw [add_comm, polygonalSignedArea_add_const, polygonalSumSqSides_add_const,
        show a • regularKgon k (k - 1) = star (star a • regularKgon k 1) by
          rw [star_smul, star_star, star_regularKgon (by omega : 1 ≤ k)],
        polygonalSignedArea_star, polygonalSumSqSides_star, abs_neg, polygonalSignedArea_smul,
        polygonalSumSqSides_smul, polygonalSignedArea_regularKgon,
        polygonalSumSqSides_regularKgon, Nat.cast_one, one_mul, abs_of_nonneg (by positivity),
        Real.tan_eq_sin_div_cos]
      field_simp [hcos.ne']

/-- Discrete Chakerian isoperimetric inequality (sine form): for `3 ≤ k` and a zero-sum
$k$-gon $z$,
$S(P) - 4\tan(\pi/k) F(P) \ge 2\sin^2(\pi/k)\|z + ie^{-i\pi/k}\boldsymbol{t}/(2\sin(\pi/k))\|^2$. -/
theorem discrete_chakerian_sin {k : ℕ} (hk : 3 ≤ k) {z : Fin k → ℂ} (hz : ∑ j : Fin k, z j = 0) :
    2 * Real.sin (Real.pi / k) ^ 2 *
        finL2Sq (z + ((Complex.I * Complex.exp (-Complex.I * Real.pi / k)) /
          (2 * Real.sin (Real.pi / k))) • polygonalTangent z) ≤
      polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z := by
  obtain ⟨_, hcos, hcos_lt⟩ := pi_div_k_bounds hk
  have hc2 : Real.cos (Real.pi / k) ^ 2 ≤ 1 := by nlinarith
  have hle : Real.sin (Real.pi / k) ^ 2 ≤ Real.tan (Real.pi / k) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.sin (Real.pi / k))]
  exact (mul_le_mul_of_nonneg_right (by linarith) (finL2Sq_nonneg _)).trans
    (discrete_chakerian_tan hk hz)

/-- Equality characterization for `discrete_chakerian_sin`: equality holds iff $z$ is a positively
oriented regular $k$-gon centered at `0` ($z = a R_1$). -/
theorem discrete_chakerian_sin_eq_iff {k : ℕ} (hk : 3 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ j : Fin k, z j = 0) :
    polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z =
        2 * Real.sin (Real.pi / k) ^ 2 *
          finL2Sq (z + ((Complex.I * Complex.exp (-Complex.I * Real.pi / k)) /
            (2 * Real.sin (Real.pi / k))) • polygonalTangent z) ↔
      ∃ a : ℂ, z = a • regularKgon k 1 := by
  obtain ⟨hsin, hcos, hcos_lt⟩ := pi_div_k_bounds hk
  have hc2 : Real.cos (Real.pi / k) ^ 2 < 1 := by nlinarith
  have hlt : Real.sin (Real.pi / k) ^ 2 < Real.tan (Real.pi / k) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, lt_div_iff₀ (by positivity)]
    have : 0 < Real.sin (Real.pi / k) ^ 2 := by positivity
    nlinarith
  have htan := discrete_chakerian_tan hk hz
  have hnn := finL2Sq_nonneg (z + ((Complex.I * Complex.exp (-Complex.I * Real.pi / k)) /
    (2 * Real.sin (Real.pi / k))) • polygonalTangent z)
  refine ⟨fun heq ↦ (isoperimetric_zero_iff_regular_pos hk hz).mp (by nlinarith), ?_⟩
  rintro ⟨a, rfl⟩
  have hzero := (isoperimetric_zero_iff_regular_pos hk hz).mpr ⟨a, rfl⟩
  have htan_pos : 0 < 2 * Real.tan (Real.pi / k) ^ 2 := by rw [Real.tan_eq_sin_div_cos]; positivity
  nlinarith

end DiscreteChakerian

end Papers.arxiv_2111_13352.DiscreteFourier

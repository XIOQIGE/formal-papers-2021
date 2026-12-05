module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cabello Sánchez, José Navarro
   Garmendia, "Isometries of ultrametric normed spaces", arXiv:2108.00812,
   https://arxiv.org/abs/2108.00812. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Fractality of Isometries of Ultrametric Normed Spaces

This module formalizes the foundational definitions and fractal structure theorems for
surjective isometries of ultrametric normed spaces under standard Lean axioms, covering
Section 1.1 and the general theory of Section 2 of Cabello Sánchez and Navarro Garmendia
(`arXiv:2108.00812v1`). The concrete instantiation on $\mathbb{Q}_3 \times \mathbb{Q}_3$
(Example 2.4) is formalized in `Papers.arxiv_2108_00812.PadicExample`.

In an ultrametric normed space $X$, every triangle is isosceles in the large and open balls are
equivariant under arbitrary interior translations. Consequently, surjective isometries exhibit a
three-tier recursive ("fractal") decomposition:
1. Any surjective isometry between open balls $B_1, B_2$ of radius $r \in (0, \infty]$ factors
   through translations and a unique centred autoisometry of $B(0, r)$ once a basepoint is chosen.
2. Any centred autoisometry of $B(0, r)$ preserves norms and decomposes into independent
   surjective autoisometries on each concentric sphere $S_X(r')$ for $r' \in (0, r)$.
3. Any surjective autoisometry of a sphere $S_X(r)$ ($r \in (0, \infty)$) decomposes along the
   canonical partition $S_X(r) = \bigsqcup_{\bar{x} \in S_X(r)/{\sim_r}} B_{\bar{x}}(r)$ into a
   permutation $\sigma$ of the open-ball equivalence classes together with arbitrary surjective
   isometries $\varphi_{\bar{x}} : B_{\bar{x}}(r) \to B_{\sigma(\bar{x})}(r)$.

## Main declarations

* `Papers.arxiv_2108_00812.isUltrametricDist_normedField_iff`,
  `Papers.arxiv_2108_00812.ultrametricNormedField_axioms`,
  `Papers.arxiv_2108_00812.isUltrametricDist_normedSpace_iff`,
  `Papers.arxiv_2108_00812.ultrametricNormedSpace_axioms`: characterizations of ultrametric
  fields and ultrametric normed spaces on Mathlib's `NormedField` and `NormedSpace` carriers.
* `Papers.arxiv_2108_00812.trivialUltrametricNormedField`: canonical ultrametric `NormedField`
  structure attached to the trivial valuation on an arbitrary field.
* `Papers.arxiv_2108_00812.isometry_subtype_iff_norm_sub`,
  `Papers.arxiv_2108_00812.isometryEquivOfBijectiveNormSub`,
  `Papers.arxiv_2108_00812.originInversion`,
  `Papers.arxiv_2108_00812.translationIsometry`: subset isometries, origin inversion, and
  vector translations.
* `Papers.arxiv_2108_00812.norm_sub_eq_of_norm_sub_lt`,
  `Papers.arxiv_2108_00812.norm_sub_eq_left_of_norm_lt`,
  `Papers.arxiv_2108_00812.norm_sub_eq_right_of_norm_lt`,
  `Papers.arxiv_2108_00812.norm_add_eq_left_of_norm_lt`,
  `Papers.arxiv_2108_00812.norm_add_eq_right_of_norm_lt`: ultrametric isosceles-triangle
  lemmas.
* `Papers.arxiv_2108_00812.mem_eball_iff_ofReal_norm_sub_lt`,
  `Papers.arxiv_2108_00812.mem_eball_zero_iff_ofReal_norm_lt`,
  `Papers.arxiv_2108_00812.glueSphereIsometries`,
  `Papers.arxiv_2108_00812.glueGlobalSphereIsometriesBetween`,
  `Papers.arxiv_2108_00812.glueGlobalSphereIsometries`: extended-ball membership
  characterizations and radial gluing of sphere isometries on extended-radius open balls and
  on whole spaces.
* `Papers.arxiv_2108_00812.SphereBallQuotient`,
  `Papers.arxiv_2108_00812.quotientBall`,
  `Papers.arxiv_2108_00812.sigmaQuotientBallEquivSphere`,
  `Papers.arxiv_2108_00812.glueQuotientBallIsometries`: open-ball quotient of a sphere, its
  disjoint-union decomposition, and gluing of ball isometries across a quotient permutation.
* `Papers.arxiv_2108_00812.fractal_ball_isometry_iff`,
  `Papers.arxiv_2108_00812.existsUnique_centered_isometry_eball`,
  `Papers.arxiv_2108_00812.fractal_centered_ball_isometry_iff`,
  `Papers.arxiv_2108_00812.fractal_sphere_isometry_iff`: the three-part fractal characterization
  of ultrametric ball and sphere isometries.

## Source correspondence

* Section 1.1, Definition 1.1 (``): `isUltrametricDist_normedField_iff`,
  `ultrametricNormedField_axioms`, `trivialUltrametricNormedField`.
* Section 1.1, Definition 1.2 (``): `isUltrametricDist_normedSpace_iff`,
  `ultrametricNormedSpace_axioms`.
* Section 1.1, Definition 1.3 & line 139 examples: `isometry_subtype_iff_norm_sub`,
  `isometryEquivOfBijectiveNormSub`, `originInversion`, `translationIsometry`.
* Section 1.1, Lemma 1.4 (``): `norm_sub_eq_of_norm_sub_lt`,
  `norm_sub_eq_left_of_norm_lt`, `norm_sub_eq_right_of_norm_lt`,
  `norm_add_eq_left_of_norm_lt`, `norm_add_eq_right_of_norm_lt`.
* Section 2, lines 168–171 ($B(x, \infty) := X$): `eball_top_eq_univ`, `eball_ofReal_eq_ball`,
  `eball_eq_of_mem`, `mem_eball_iff_ofReal_norm_sub_lt`,
  `mem_eball_zero_iff_ofReal_norm_lt`.
* Section 2, Proposition 2.1 (``): `glueSphereIsometries`,
  `glueGlobalSphereIsometriesBetween`, `glueGlobalSphereIsometries`.
* Section 2, equation (``): `ballSetoid`, `eballSetoid`, `sphereBallSetoid`,
  `SphereBallQuotient`, `quotientBall`, `iUnion_quotientBall_eq_sphere`,
  `sigmaQuotientBallEquivSphere`.
* Section 2, Proposition 2.2 (``): `glueQuotientBallIsometries`.
* Section 2, Theorem 2.3 (``): `fractal_ball_isometry_iff`,
  `existsUnique_centered_isometry_eball`, `fractal_centered_ball_isometry_iff`,
  `fractal_sphere_isometry_iff`.
-/

public section

open Function Set
open scoped ENNReal

namespace Papers.arxiv_2108_00812

/-! ### Section 1.1: Preliminaries on ultrametric fields, normed spaces, and isometries -/

/-- The supremum metric on a binary product of ultrametric spaces satisfies the ultrametric
triangle inequality. -/
instance instIsUltrametricDistProd {X Y : Type*} [PseudoMetricSpace X] [IsUltrametricDist X]
    [PseudoMetricSpace Y] [IsUltrametricDist Y] : IsUltrametricDist (X × Y) where
  dist_triangle_max x y z := by
    simp only [Prod.dist_eq]
    exact (max_le_max (dist_triangle_max x.1 y.1 z.1) (dist_triangle_max x.2 y.2 z.2)).trans_eq
      (max_max_max_comm _ _ _ _)

/-- A normed field carries an ultrametric distance if and only if its norm satisfies the
non-Archimedean triangle inequality `‖a + b‖ ≤ max ‖a‖ ‖b‖`. -/
theorem isUltrametricDist_normedField_iff (K : Type*) [NormedField K] :
    IsUltrametricDist K ↔ ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖ :=
  IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm

/-- An ultrametric normed field satisfies definiteness `‖a‖ = 0 ↔ a = 0`, multiplicativity
`‖a * b‖ = ‖a‖ * ‖b‖`, and the ultrametric inequality `‖a + b‖ ≤ max ‖a‖ ‖b‖`. -/
theorem ultrametricNormedField_axioms (K : Type*) [NormedField K] [IsUltrametricDist K] :
    (∀ a : K, ‖a‖ = 0 ↔ a = 0) ∧
      (∀ a b : K, ‖a * b‖ = ‖a‖ * ‖b‖) ∧
      (∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖) :=
  ⟨fun _ ↦ norm_eq_zero, norm_mul, IsUltrametricDist.norm_add_le_max⟩

/-- A normed additive commutative group carries an ultrametric distance if and only if its norm
satisfies `‖x + y‖ ≤ max ‖x‖ ‖y‖` for all `x, y`. -/
theorem isUltrametricDist_normedSpace_iff (X : Type*) [NormedAddCommGroup X] :
    IsUltrametricDist X ↔ ∀ x y : X, ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm

/-- An ultrametric normed space over a normed field satisfies definiteness
`‖x‖ = 0 ↔ x = 0`, homogeneity `‖a • x‖ = ‖a‖ * ‖x‖`, and the ultrametric triangle inequality
`‖x + y‖ ≤ max ‖x‖ ‖y‖`. -/
theorem ultrametricNormedSpace_axioms (K X : Type*) [NormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] :
    (∀ x : X, ‖x‖ = 0 ↔ x = 0) ∧
      (∀ (a : K) (x : X), ‖a • x‖ = ‖a‖ * ‖x‖) ∧
      (∀ x y : X, ‖x + y‖ ≤ max ‖x‖ ‖y‖) :=
  ⟨fun _ ↦ norm_eq_zero, norm_smul, IsUltrametricDist.norm_add_le_max⟩

/-- The `NormedField` structure on an arbitrary field `K` induced by the trivial absolute value
(`0` at `0` and `1` on nonzero elements), preserving the underlying `Field K` definitional
structure. -/
@[instance_reducible]
noncomputable def trivialUltrametricNormedField (K : Type*) [Field K] : NormedField K :=
  let _ : DecidablePred fun x : K ↦ x = 0 := Classical.decPred _
  (AbsoluteValue.trivial : AbsoluteValue K ℝ).toNormedField

/-- Under `trivialUltrametricNormedField K`, the norm of `0` is `0`. -/
@[simp]
theorem trivialUltrametricNormedField_norm_zero (K : Type*) [Field K] :
    @Norm.norm K (trivialUltrametricNormedField K).toNorm 0 = 0 := by
  let _ : NormedField K := trivialUltrametricNormedField K
  exact norm_zero

/-- Under `trivialUltrametricNormedField K`, every nonzero element has norm `1`. -/
@[simp]
theorem trivialUltrametricNormedField_norm_of_ne_zero {K : Type*} [Field K] {a : K}
    (ha : a ≠ 0) :
    @Norm.norm K (trivialUltrametricNormedField K).toNorm a = 1 := by
  let _ : DecidablePred fun x : K ↦ x = 0 := Classical.decPred _
  change (AbsoluteValue.trivial : AbsoluteValue K ℝ) a = 1
  exact AbsoluteValue.trivial_apply ha

/-- Explicit `ite` formula for the norm of `trivialUltrametricNormedField K`. -/
theorem trivialUltrametricNormedField_norm_eq_ite {K : Type*} [Field K] [DecidableEq K] (a : K) :
    @Norm.norm K (trivialUltrametricNormedField K).toNorm a = if a = 0 then 0 else 1 := by
  split_ifs with ha
  · subst ha; exact trivialUltrametricNormedField_norm_zero K
  · exact trivialUltrametricNormedField_norm_of_ne_zero ha

/-- Any field equipped with `trivialUltrametricNormedField` satisfies `IsUltrametricDist`. -/
theorem isUltrametricDist_trivialUltrametricNormedField (K : Type*) [Field K] :
    @IsUltrametricDist K (trivialUltrametricNormedField K).toMetricSpace.toDist := by
  let _ : NormedField K := trivialUltrametricNormedField K
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro a b
  by_cases hab : a + b = 0
  · rw [hab, norm_zero]
    exact le_max_of_le_left (norm_nonneg a)
  · rw [show ‖a + b‖ = 1 from trivialUltrametricNormedField_norm_of_ne_zero hab]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 ↦ hab (by simp [ha, hb0])
      exact le_max_of_le_right (trivialUltrametricNormedField_norm_of_ne_zero hb).ge
    · exact le_max_of_le_left (trivialUltrametricNormedField_norm_of_ne_zero ha).ge

/-- A map between subsets of normed additive commutative groups is an `Isometry` if and only if it
preserves the norm of differences `‖f y - f x‖ = ‖y - x‖`. -/
theorem isometry_subtype_iff_norm_sub {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {A : Set X} {B : Set Y} {f : A → B} :
    Isometry f ↔ ∀ x y : A, ‖(f y : Y) - (f x : Y)‖ = ‖(y : X) - (x : X)‖ := by
  rw [isometry_iff_dist_eq]
  exact ⟨fun h x y ↦ by simpa only [Subtype.dist_eq, dist_eq_norm] using h y x,
    fun h x y ↦ by simpa only [Subtype.dist_eq, dist_eq_norm] using h y x⟩

/-- A map between normed additive commutative groups is an `Isometry` if and only if it preserves
the norm of differences `‖f y - f x‖ = ‖y - x‖`. -/
theorem isometry_iff_norm_sub {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : X → Y} :
    Isometry f ↔ ∀ x y : X, ‖f y - f x‖ = ‖y - x‖ := by
  rw [isometry_iff_dist_eq]
  exact ⟨fun h x y ↦ by simpa only [dist_eq_norm] using h y x,
    fun h x y ↦ by simpa only [dist_eq_norm] using h y x⟩

/-- Construct a bundled surjective isometry `A ≃ᵢ B` between subsets of normed additive groups from
a bijection preserving norms of differences. -/
noncomputable def isometryEquivOfBijectiveNormSub {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {A : Set X} {B : Set Y} (f : A → B) (hbij : Function.Bijective f)
    (hnorm : ∀ x y : A, ‖(f y : Y) - (f x : Y)‖ = ‖(y : X) - (x : X)‖) : A ≃ᵢ B where
  toEquiv := Equiv.ofBijective f hbij
  isometry_toFun := isometry_subtype_iff_norm_sub.mpr hnorm

@[simp]
theorem isometryEquivOfBijectiveNormSub_apply {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {A : Set X} {B : Set Y} (f : A → B) (hbij : Function.Bijective f)
    (hnorm : ∀ x y : A, ‖(f y : Y) - (f x : Y)‖ = ‖(y : X) - (x : X)‖) (x : A) :
    isometryEquivOfBijectiveNormSub f hbij hnorm x = f x := by
  rfl

/-- Characterization of maps `f : A → B` that are both bijective and isometric in terms of
preservation of `‖f y - f x‖`. -/
theorem bijective_and_isometry_subtype_iff {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {A : Set X} {B : Set Y} {f : A → B} :
    (Function.Bijective f ∧ Isometry f) ↔
      (Function.Bijective f ∧ ∀ x y : A, ‖(f y : Y) - (f x : Y)‖ = ‖(y : X) - (x : X)‖) :=
  and_congr_right' isometry_subtype_iff_norm_sub

/-- Inversion through the origin `x ↦ -x` as a surjective autoisometry `X ≃ᵢ X`. -/
def originInversion (X : Type*) [NormedAddCommGroup X] : X ≃ᵢ X :=
  IsometryEquiv.neg X

@[simp]
theorem originInversion_apply {X : Type*} [NormedAddCommGroup X] (x : X) :
    originInversion X x = -x := by
  rfl

/-- Inversion through the origin is centred (`0 ↦ 0`). -/
theorem originInversion_zero (X : Type*) [NormedAddCommGroup X] :
    originInversion X 0 = 0 :=
  neg_zero

@[simp]
theorem originInversion_symm (X : Type*) [NormedAddCommGroup X] :
    (originInversion X).symm = originInversion X := by
  rfl

/-- Translation by a fixed vector `x ↦ x + z` as a surjective autoisometry `X ≃ᵢ X`. -/
def translationIsometry {X : Type*} [NormedAddCommGroup X] (z : X) : X ≃ᵢ X :=
  IsometryEquiv.addRight z

@[simp]
theorem translationIsometry_apply {X : Type*} [NormedAddCommGroup X] (z x : X) :
    translationIsometry z x = x + z := by
  rfl

@[simp]
theorem translationIsometry_symm {X : Type*} [NormedAddCommGroup X] (z : X) :
    (translationIsometry z).symm = translationIsometry (-z) :=
  IsometryEquiv.addRight_symm z

/-- In an ultrametric seminormed additive group, every triangle is isosceles in the large:
`‖x - z‖ < ‖y - z‖` implies `‖y - x‖ = ‖y - z‖`. -/
theorem norm_sub_eq_of_norm_sub_lt {X : Type*} [SeminormedAddCommGroup X] [IsUltrametricDist X]
    {x y z : X} (h : ‖x - z‖ < ‖y - z‖) : ‖y - x‖ = ‖y - z‖ := by
  have hrev : ‖z - x‖ < ‖y - z‖ := by rwa [norm_sub_rev]
  rw [(sub_add_sub_cancel y z x).symm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrev.ne',
    max_eq_left hrev.le]

/-- Centred ultrametric isosceles principle for subtraction: `‖x‖ < ‖y‖ → ‖y - x‖ = ‖y‖`. -/
theorem norm_sub_eq_left_of_norm_lt {X : Type*} [SeminormedAddCommGroup X] [IsUltrametricDist X]
    {x y : X} (h : ‖x‖ < ‖y‖) : ‖y - x‖ = ‖y‖ := by
  simpa only [sub_zero] using
    norm_sub_eq_of_norm_sub_lt (z := (0 : X)) (by simpa only [sub_zero] using h)

/-- Centred ultrametric isosceles principle for subtraction on the right:
`‖x‖ < ‖y‖ → ‖x - y‖ = ‖y‖`. -/
theorem norm_sub_eq_right_of_norm_lt {X : Type*} [SeminormedAddCommGroup X] [IsUltrametricDist X]
    {x y : X} (h : ‖x‖ < ‖y‖) : ‖x - y‖ = ‖y‖ := by
  rw [norm_sub_rev, norm_sub_eq_left_of_norm_lt h]

/-- Centred ultrametric isosceles principle for addition: `‖x‖ < ‖y‖ → ‖y + x‖ = ‖y‖`. -/
theorem norm_add_eq_left_of_norm_lt {X : Type*} [SeminormedAddCommGroup X] [IsUltrametricDist X]
    {x y : X} (h : ‖x‖ < ‖y‖) : ‖y + x‖ = ‖y‖ := by
  simpa only [sub_neg_eq_add] using
    norm_sub_eq_left_of_norm_lt (x := -x) (y := y) (by simpa only [norm_neg] using h)

/-- Centred ultrametric isosceles principle for addition on the right:
`‖x‖ < ‖y‖ → ‖x + y‖ = ‖y‖`. -/
theorem norm_add_eq_right_of_norm_lt {X : Type*} [SeminormedAddCommGroup X] [IsUltrametricDist X]
    {x y : X} (h : ‖x‖ < ‖y‖) : ‖x + y‖ = ‖y‖ := by
  rw [add_comm, norm_add_eq_left_of_norm_lt h]

/-! ### Section 2: Extended-radius ultrametric balls and radial gluing of sphere isometries -/

/-- The open extended-metric ball of radius `⊤` (`∞`) around any point is the whole space. -/
theorem eball_top_eq_univ {X : Type*} [PseudoMetricSpace X] (x : X) :
    Metric.eball x ⊤ = Set.univ :=
  Metric.eball_top x

/-- For a finite real radius `r`, the extended-metric ball `Metric.eball x (ENNReal.ofReal r)`
coincides with `Metric.ball x r`. -/
theorem eball_ofReal_eq_ball {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    Metric.eball x (ENNReal.ofReal r) = Metric.ball x r :=
  Metric.eball_ofReal

/-- Ultrametric centre-invariance for open balls of extended radius `r ∈ [0, ∞]`: every point of
`Metric.eball x r` is a centre of the same ball. -/
theorem eball_eq_of_mem {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] {x y : X}
    {r : ℝ≥0∞} (h : y ∈ Metric.eball x r) : Metric.eball x r = Metric.eball y r := by
  cases r with
  | top => simp
  | coe r₀ =>
    simp only [Metric.eball_coe] at h ⊢
    exact IsUltrametricDist.ball_eq_of_mem h

/-- Any two open balls of the same extended radius `r ∈ [0, ∞]` in an ultrametric space are either
equal or disjoint. -/
theorem eball_eq_or_disjoint {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] (x y : X)
    (r : ℝ≥0∞) :
    Metric.eball x r = Metric.eball y r ∨ Disjoint (Metric.eball x r) (Metric.eball y r) := by
  rcases Set.disjoint_or_nonempty_inter (Metric.eball x r) (Metric.eball y r) with hdisj | ⟨z, hz⟩
  · exact Or.inr hdisj
  · exact Or.inl ((eball_eq_of_mem hz.1).trans (eball_eq_of_mem hz.2).symm)

/-- Membership in `Metric.eball x r` in a seminormed group is equivalent to
`ENNReal.ofReal ‖y - x‖ < r`. -/
theorem mem_eball_iff_ofReal_norm_sub_lt {X : Type*} [SeminormedAddCommGroup X] {x y : X}
    {r : ℝ≥0∞} :
    y ∈ Metric.eball x r ↔ ENNReal.ofReal ‖y - x‖ < r := by
  rw [Metric.mem_eball, edist_dist, dist_eq_norm]

/-- Membership in the centred ball `Metric.eball (0 : X) r` is equivalent to
`ENNReal.ofReal ‖x‖ < r`. -/
theorem mem_eball_zero_iff_ofReal_norm_lt {X : Type*} [SeminormedAddCommGroup X] {x : X}
    {r : ℝ≥0∞} :
    x ∈ Metric.eball (0 : X) r ↔ ENNReal.ofReal ‖x‖ < r := by
  simpa only [sub_zero] using mem_eball_iff_ofReal_norm_sub_lt (x := (0 : X)) (y := x) (r := r)

/-- Every sphere `Metric.sphere (0 : X) r'` with `ENNReal.ofReal r' < r` is contained in
`Metric.eball (0 : X) r`. -/
theorem sphere_subset_eball_zero {X : Type*} [SeminormedAddCommGroup X] {r' : ℝ} {r : ℝ≥0∞}
    (hlt : ENNReal.ofReal r' < r) :
    Metric.sphere (0 : X) r' ⊆ Metric.eball (0 : X) r := fun _ hx ↦ by
  rwa [mem_eball_zero_iff_ofReal_norm_lt, mem_sphere_zero_iff_norm.mp hx]

private noncomputable def glueSphereBetweenFun {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {r : ℝ≥0∞} (hr : 0 < r)
    (F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
      (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : Y) r'))
    (x : Metric.eball (0 : X) r) : Metric.eball (0 : Y) r :=
  let _ := Classical.propDecidable
  if hx0 : (x : X) = 0 then ⟨0, Metric.mem_eball_self hr⟩
  else
    have hpos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr hx0
    have hlt : ENNReal.ofReal ‖(x : X)‖ < r := mem_eball_zero_iff_ofReal_norm_lt.mp x.2
    let y := F ‖(x : X)‖ hpos hlt ⟨(x : X), mem_sphere_zero_iff_norm.mpr rfl⟩
    ⟨(y : Y), sphere_subset_eball_zero hlt y.2⟩

private theorem norm_glueSphereBetweenFun_coe {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {r : ℝ≥0∞} (hr : 0 < r)
    (F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
      (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : Y) r'))
    (x : Metric.eball (0 : X) r) :
    ‖(glueSphereBetweenFun hr F x : Y)‖ = ‖(x : X)‖ := by
  dsimp only [glueSphereBetweenFun]
  split_ifs with hx0
  · simp [hx0]
  · exact mem_sphere_zero_iff_norm.mp (F ‖(x : X)‖ _ _ ⟨(x : X), _⟩).2

private theorem glueSphereBetweenFun_coe_of_mem_sphere {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {r : ℝ≥0∞} (hr : 0 < r)
    (F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
      (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : Y) r'))
    {r' : ℝ} (hr' : 0 < r') (hlt : ENNReal.ofReal r' < r)
    (x : Metric.eball (0 : X) r) (hx : (x : X) ∈ Metric.sphere (0 : X) r') :
    (glueSphereBetweenFun hr F x : Y) = (F r' hr' hlt ⟨(x : X), hx⟩ : Y) := by
  have hx_norm : ‖(x : X)‖ = r' := mem_sphere_zero_iff_norm.mp hx
  have hx0 : (x : X) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_norm; linarith
  subst hx_norm
  dsimp only [glueSphereBetweenFun]
  rw [dite_eq_right hx0]

private theorem glueSphereBetweenFun_left_inv {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {r : ℝ≥0∞} (hr : 0 < r)
    (F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
      (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : Y) r'))
    (x : Metric.eball (0 : X) r) :
    glueSphereBetweenFun hr (fun r' hr' hlt ↦ (F r' hr' hlt).symm)
        (glueSphereBetweenFun hr F x) = x := by
  apply Subtype.ext
  by_cases hx0 : (x : X) = 0
  · dsimp only [glueSphereBetweenFun]
    have h0 : ((⟨0, Metric.mem_eball_self hr⟩ : Metric.eball (0 : Y) r) : Y) = 0 := rfl
    rw [dite_eq_left hx0, dite_eq_left h0]
    exact hx0.symm
  · have hpos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr hx0
    have hlt : ENNReal.ofReal ‖(x : X)‖ < r := mem_eball_zero_iff_ofReal_norm_lt.mp x.2
    have hx_mem : (x : X) ∈ Metric.sphere (0 : X) ‖(x : X)‖ := mem_sphere_zero_iff_norm.mpr rfl
    have hy : (glueSphereBetweenFun hr F x : Y) ∈ Metric.sphere (0 : Y) ‖(x : X)‖ := by
      rw [mem_sphere_zero_iff_norm, norm_glueSphereBetweenFun_coe]
    rw [glueSphereBetweenFun_coe_of_mem_sphere hr _ hpos hlt _ hy]
    have heq :
        (⟨(glueSphereBetweenFun hr F x : Y), hy⟩ : Metric.sphere (0 : Y) ‖(x : X)‖) =
          F ‖(x : X)‖ hpos hlt ⟨(x : X), hx_mem⟩ :=
      Subtype.ext (glueSphereBetweenFun_coe_of_mem_sphere hr F hpos hlt x hx_mem)
    rw [heq, IsometryEquiv.symm_apply_apply]

/-- Two-space radial gluing of sphere isometries `S_X(r') ≃ᵢ S_Y(r')` for `0 < r' < r` into a
centred surjective isometry `Metric.eball (0 : X) r ≃ᵢ Metric.eball (0 : Y) r`. -/
noncomputable def glueSphereIsometriesBetween {X Y : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedAddCommGroup Y] [IsUltrametricDist Y] {r : ℝ≥0∞} (hr : 0 < r)
    (F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
      (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : Y) r')) :
    Metric.eball (0 : X) r ≃ᵢ Metric.eball (0 : Y) r where
  toFun := glueSphereBetweenFun hr F
  invFun := glueSphereBetweenFun hr (fun r' hr' hlt ↦ (F r' hr' hlt).symm)
  left_inv := glueSphereBetweenFun_left_inv hr F
  right_inv := glueSphereBetweenFun_left_inv hr (fun r' hr' hlt ↦ (F r' hr' hlt).symm)
  isometry_toFun := by
    rw [isometry_subtype_iff_norm_sub]
    intro x y
    rcases lt_trichotomy ‖(x : X)‖ ‖(y : X)‖ with hlt | heq | hgt
    · have hflt : ‖(glueSphereBetweenFun hr F x : Y)‖ < ‖(glueSphereBetweenFun hr F y : Y)‖ := by
        simpa only [norm_glueSphereBetweenFun_coe] using hlt
      rw [norm_sub_eq_left_of_norm_lt hflt, norm_glueSphereBetweenFun_coe,
        norm_sub_eq_left_of_norm_lt hlt]
    · by_cases hx0 : (x : X) = 0
      · have hy0 : (y : X) = 0 := norm_eq_zero.mp (by simpa [hx0] using heq.symm)
        have hfx : (glueSphereBetweenFun hr F x : Y) = 0 := by
          rw [← norm_eq_zero, norm_glueSphereBetweenFun_coe, hx0, norm_zero]
        have hfy : (glueSphereBetweenFun hr F y : Y) = 0 := by
          rw [← norm_eq_zero, norm_glueSphereBetweenFun_coe, hy0, norm_zero]
        simp only [hx0, hy0, hfx, hfy, sub_self, norm_zero]
      · have hpos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr hx0
        have hlt : ENNReal.ofReal ‖(x : X)‖ < r := mem_eball_zero_iff_ofReal_norm_lt.mp x.2
        have hx_s : (x : X) ∈ Metric.sphere (0 : X) ‖(x : X)‖ := mem_sphere_zero_iff_norm.mpr rfl
        have hy_s : (y : X) ∈ Metric.sphere (0 : X) ‖(x : X)‖ :=
          mem_sphere_zero_iff_norm.mpr heq.symm
        rw [glueSphereBetweenFun_coe_of_mem_sphere hr F hpos hlt x hx_s,
          glueSphereBetweenFun_coe_of_mem_sphere hr F hpos hlt y hy_s]
        exact isometry_subtype_iff_norm_sub.mp (F ‖(x : X)‖ hpos hlt).isometry
          ⟨(x : X), hx_s⟩ ⟨(y : X), hy_s⟩
    · have hfgt : ‖(glueSphereBetweenFun hr F y : Y)‖ < ‖(glueSphereBetweenFun hr F x : Y)‖ := by
        simpa only [norm_glueSphereBetweenFun_coe] using hgt
      rw [norm_sub_eq_right_of_norm_lt hfgt, norm_glueSphereBetweenFun_coe,
        norm_sub_eq_right_of_norm_lt hgt]

/-- Radial gluing of a family of sphere autoisometries `S_X(r') ≃ᵢ S_X(r')` for `0 < r' < r` into
a centred autoisometry of the open ball `Metric.eball (0 : X) r` (`r ∈ (0, ∞]`). -/
noncomputable def glueSphereIsometries {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ≥0∞} (hr : 0 < r)
    (F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
      (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r')) :
    Metric.eball (0 : X) r ≃ᵢ Metric.eball (0 : X) r :=
  glueSphereIsometriesBetween hr F

@[simp]
theorem glueSphereIsometries_zero {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ≥0∞} (hr : 0 < r)
    (F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
      (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r')) :
    glueSphereIsometries hr F ⟨0, Metric.mem_eball_self hr⟩ = ⟨0, Metric.mem_eball_self hr⟩ := by
  apply Subtype.ext
  change (glueSphereBetweenFun hr F ⟨0, Metric.mem_eball_self hr⟩ : X) = 0
  dsimp only [glueSphereBetweenFun]
  rw [dite_eq_left rfl]

/-- Evaluation of `glueSphereIsometries` on a point lying on the sphere of radius `r'`. -/
theorem glueSphereIsometries_coe_of_mem_sphere {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {r : ℝ≥0∞} (hr : 0 < r)
    (F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
      (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r'))
    {r' : ℝ} (hr' : 0 < r') (hlt : ENNReal.ofReal r' < r)
    (x : Metric.eball (0 : X) r) (hx : (x : X) ∈ Metric.sphere (0 : X) r') :
    (glueSphereIsometries hr F x : X) = (F r' hr' hlt ⟨(x : X), hx⟩ : X) :=
  glueSphereBetweenFun_coe_of_mem_sphere hr F hr' hlt x hx

@[simp]
theorem glueSphereIsometries_sphere_coe {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ≥0∞} (hr : 0 < r)
    (F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
      (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r'))
    {r' : ℝ} (hr' : 0 < r') (hlt : ENNReal.ofReal r' < r)
    (s : Metric.sphere (0 : X) r') (hs : (s : X) ∈ Metric.eball (0 : X) r) :
    (glueSphereIsometries hr F ⟨(s : X), hs⟩ : X) = (F r' hr' hlt s : X) :=
  glueSphereIsometries_coe_of_mem_sphere hr F hr' hlt ⟨(s : X), hs⟩ s.2

@[simp]
theorem norm_glueSphereIsometries_coe {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ≥0∞} (hr : 0 < r)
    (F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
      (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r'))
    (x : Metric.eball (0 : X) r) :
    ‖(glueSphereIsometries hr F x : X)‖ = ‖(x : X)‖ :=
  norm_glueSphereBetweenFun_coe hr F x

@[simp]
theorem glueSphereIsometries_symm {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ≥0∞} (hr : 0 < r)
    (F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
      (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r')) :
    (glueSphereIsometries hr F).symm =
      glueSphereIsometries hr (fun r' hr' hlt ↦ (F r' hr' hlt).symm) := by rfl

private def eballTopIsometryEquiv (X : Type*) [PseudoMetricSpace X] (x₀ : X) :
    X ≃ᵢ Metric.eball x₀ ⊤ where
  toFun x := ⟨x, edist_lt_top x x₀⟩
  invFun y := (y : X)
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

/-- Two-space global radial gluing: given surjective sphere isometries `S_X(r') ≃ᵢ S_Y(r')` for
every radius `r' > 0` between ultrametric normed groups `X` and `Y`, glue them with `0 ↦ 0` into a
centred surjective isometry `X ≃ᵢ Y`. -/
noncomputable def glueGlobalSphereIsometriesBetween {X Y : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedAddCommGroup Y] [IsUltrametricDist Y]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : Y) r')) :
    X ≃ᵢ Y :=
  (eballTopIsometryEquiv X 0).trans <|
    (glueSphereIsometriesBetween ENNReal.zero_lt_top fun r' hr' _ ↦ F r' hr').trans
      (eballTopIsometryEquiv Y 0).symm

@[simp]
theorem glueGlobalSphereIsometriesBetween_zero {X Y : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedAddCommGroup Y] [IsUltrametricDist Y]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : Y) r')) :
    glueGlobalSphereIsometriesBetween F 0 = 0 := by
  change (glueSphereBetweenFun ENNReal.zero_lt_top (fun r' hr' _ ↦ F r' hr')
    ⟨0, edist_lt_top 0 0⟩ : Y) = 0
  dsimp only [glueSphereBetweenFun]
  rw [dite_eq_left rfl]

/-- Evaluation of `glueGlobalSphereIsometriesBetween` on `Metric.sphere (0 : X) r'`. -/
theorem glueGlobalSphereIsometriesBetween_of_mem_sphere {X Y : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedAddCommGroup Y] [IsUltrametricDist Y]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : Y) r'))
    {r' : ℝ} (hr' : 0 < r') {x : X} (hx : x ∈ Metric.sphere (0 : X) r') :
    glueGlobalSphereIsometriesBetween F x = (F r' hr' ⟨x, hx⟩ : Y) :=
  glueSphereBetweenFun_coe_of_mem_sphere ENNReal.zero_lt_top (fun r' hr' _ ↦ F r' hr')
    hr' ENNReal.ofReal_lt_top ⟨x, edist_lt_top x 0⟩ hx

@[simp]
theorem glueGlobalSphereIsometriesBetween_sphere_coe {X Y : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedAddCommGroup Y] [IsUltrametricDist Y]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : Y) r'))
    {r' : ℝ} (hr' : 0 < r') (s : Metric.sphere (0 : X) r') :
    glueGlobalSphereIsometriesBetween F (s : X) = (F r' hr' s : Y) :=
  glueGlobalSphereIsometriesBetween_of_mem_sphere F hr' s.2

@[simp]
theorem norm_glueGlobalSphereIsometriesBetween {X Y : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedAddCommGroup Y] [IsUltrametricDist Y]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : Y) r')) (x : X) :
    ‖glueGlobalSphereIsometriesBetween F x‖ = ‖x‖ :=
  norm_glueSphereBetweenFun_coe ENNReal.zero_lt_top (fun r' hr' _ ↦ F r' hr')
    ⟨x, edist_lt_top x 0⟩

@[simp]
theorem glueGlobalSphereIsometriesBetween_symm {X Y : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedAddCommGroup Y] [IsUltrametricDist Y]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : Y) r')) :
    (glueGlobalSphereIsometriesBetween F).symm =
      glueGlobalSphereIsometriesBetween (fun r' hr' ↦ (F r' hr').symm) := by rfl

/-- Global radial gluing of sphere autoisometries `S_X(r') ≃ᵢ S_X(r')` for all `r' > 0` into a
centred autoisometry `X ≃ᵢ X`. -/
noncomputable def glueGlobalSphereIsometries {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r')) :
    X ≃ᵢ X :=
  glueGlobalSphereIsometriesBetween F

@[simp]
theorem glueGlobalSphereIsometries_zero {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r')) :
    glueGlobalSphereIsometries F 0 = 0 :=
  glueGlobalSphereIsometriesBetween_zero F

/-- Evaluation of `glueGlobalSphereIsometries` on `Metric.sphere (0 : X) r'`. -/
theorem glueGlobalSphereIsometries_of_mem_sphere {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r'))
    {r' : ℝ} (hr' : 0 < r') {x : X} (hx : x ∈ Metric.sphere (0 : X) r') :
    glueGlobalSphereIsometries F x = (F r' hr' ⟨x, hx⟩ : X) :=
  glueGlobalSphereIsometriesBetween_of_mem_sphere F hr' hx

@[simp]
theorem glueGlobalSphereIsometries_sphere_coe {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r'))
    {r' : ℝ} (hr' : 0 < r') (s : Metric.sphere (0 : X) r') :
    glueGlobalSphereIsometries F (s : X) = (F r' hr' s : X) :=
  glueGlobalSphereIsometriesBetween_sphere_coe F hr' s

@[simp]
theorem norm_glueGlobalSphereIsometries {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r')) (x : X) :
    ‖glueGlobalSphereIsometries F x‖ = ‖x‖ :=
  norm_glueGlobalSphereIsometriesBetween F x

@[simp]
theorem glueGlobalSphereIsometries_symm {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    (F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r')) :
    (glueGlobalSphereIsometries F).symm =
      glueGlobalSphereIsometries (fun r' hr' ↦ (F r' hr').symm) := by rfl

/-! ### Section 2: Open-ball equivalence relations and disjoint decomposition of spheres -/

/-- The ultrametric equivalence relation `x ~_r y` (`edist y x < r`) on `X` for an extended radius
`r ∈ (0, ∞]`. -/
def eballSetoid (X : Type*) [PseudoMetricSpace X] [IsUltrametricDist X] (r : ℝ≥0∞)
    (hr : 0 < r) : Setoid X where
  r x y := edist y x < r
  iseqv :=
    { refl x := by simpa using hr
      symm hxy := by rwa [edist_comm]
      trans {x y z} hxy hyz := by
        have hy : y ∈ Metric.eball x r := hxy
        have hz : z ∈ Metric.eball y r := hyz
        rwa [← eball_eq_of_mem hy] at hz }

@[simp]
theorem eballSetoid_rel {X : Type*} [PseudoMetricSpace X] [IsUltrametricDist X] {r : ℝ≥0∞}
    (hr : 0 < r) {x y : X} :
    (eballSetoid X r hr).r x y ↔ edist y x < r := by rfl

/-- The ultrametric equivalence relation `x ~_r y` (`‖y - x‖ < r`) on a seminormed group `X` for a
finite positive radius `r > 0`. -/
def ballSetoid (X : Type*) [SeminormedAddCommGroup X] [IsUltrametricDist X] (r : ℝ)
    (hr : 0 < r) : Setoid X where
  r x y := ‖y - x‖ < r
  iseqv :=
    { refl x := by simpa using hr
      symm hxy := by rwa [norm_sub_rev]
      trans {x y z} hxy hyz := by
        rw [(sub_add_sub_cancel z y x).symm]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hyz hxy) }

@[simp]
theorem ballSetoid_rel {X : Type*} [SeminormedAddCommGroup X] [IsUltrametricDist X] {r : ℝ}
    (hr : 0 < r) {x y : X} :
    (ballSetoid X r hr).r x y ↔ ‖y - x‖ < r := by rfl

/-- Equivalence classes of `ballSetoid X r hr` are precisely the open balls `Metric.ball x r`. -/
theorem ballSetoid_equivClass_eq_ball {X : Type*} [SeminormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 < r) (x : X) :
    {y : X | (ballSetoid X r hr).r x y} = Metric.ball x r := by
  ext y; simp [Metric.mem_ball, dist_eq_norm]

/-- Restriction of `~_r` to the sphere `Metric.sphere (0 : X) r` for `r > 0`: two sphere points are
equivalent when `‖y - x‖ < r`. -/
def sphereBallSetoid (X : Type*) [NormedAddCommGroup X] [IsUltrametricDist X] (r : ℝ)
    (hr : 0 < r) : Setoid (Metric.sphere (0 : X) r) where
  r x y := ‖(y : X) - (x : X)‖ < r
  iseqv :=
    { refl x := by simpa using hr
      symm hxy := by rwa [norm_sub_rev]
      trans {x y z} hxy hyz := (ballSetoid X r hr).iseqv.trans hxy hyz }

@[simp]
theorem sphereBallSetoid_rel {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] {r : ℝ}
    (hr : 0 < r) {x y : Metric.sphere (0 : X) r} :
    (sphereBallSetoid X r hr).r x y ↔ ‖(y : X) - (x : X)‖ < r := by rfl

/-- The quotient `S_X(r) / ~_r` of the sphere of radius `r > 0` by the open-ball relation `~_r`. -/
abbrev SphereBallQuotient (X : Type*) [NormedAddCommGroup X] [IsUltrametricDist X] (r : ℝ)
    (hr : 0 < r) : Type _ :=
  Quotient (sphereBallSetoid X r hr)

@[simp]
theorem sphereBallQuotient_mk_eq_iff {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 < r) {x y : Metric.sphere (0 : X) r} :
    (⟦x⟧ : SphereBallQuotient X r hr) = ⟦y⟧ ↔ ‖(y : X) - (x : X)‖ < r :=
  Quotient.eq

/-- The open ball `B_{\bar{x}}(r) := Metric.ball x r` associated to an equivalence class
`q ∈ S_X(r) / ~_r`, independent of the chosen representative `x`. -/
def quotientBall {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] {r : ℝ} (hr : 0 < r)
    (q : SphereBallQuotient X r hr) : Set X :=
  Quotient.liftOn q (fun x ↦ Metric.ball (x : X) r) fun x y hxy ↦
    IsUltrametricDist.ball_eq_of_mem
      (by simpa only [Metric.mem_ball, dist_eq_norm] using (sphereBallSetoid_rel hr).mp hxy)

@[simp]
theorem quotientBall_mk {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] {r : ℝ}
    (hr : 0 < r) (x : Metric.sphere (0 : X) r) :
    quotientBall hr ⟦x⟧ = Metric.ball (x : X) r := by rfl

/-- Every sphere element `x` belongs to the open ball `quotientBall hr ⟦x⟧` of its own class. -/
theorem mem_quotientBall_self {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] {r : ℝ}
    (hr : 0 < r) (x : Metric.sphere (0 : X) r) :
    (x : X) ∈ quotientBall hr ⟦x⟧ :=
  Metric.mem_ball_self hr

/-- Every open ball `quotientBall hr q` (`q ∈ S_X(r) / ~_r`) is contained in `S_X(r)`. -/
theorem quotientBall_subset_sphere {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 < r) (q : SphereBallQuotient X r hr) :
    quotientBall hr q ⊆ Metric.sphere (0 : X) r := by
  refine Quotient.inductionOn q fun x y hy ↦ ?_
  rw [quotientBall_mk, Metric.mem_ball, dist_eq_norm] at hy
  have hx : ‖(x : X)‖ = r := mem_sphere_zero_iff_norm.mp x.2
  rw [mem_sphere_zero_iff_norm, (add_sub_cancel (x : X) y).symm,
    norm_add_eq_left_of_norm_lt (hx.symm ▸ hy), hx]

/-- Characterization of membership in `quotientBall hr q`: `y ∈ quotientBall hr q` if and only if
`y` lies on `S_X(r)` and its quotient class is `q`. -/
theorem mem_quotientBall_iff {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] {r : ℝ}
    (hr : 0 < r) {q : SphereBallQuotient X r hr} {y : X} :
    y ∈ quotientBall hr q ↔
      ∃ hy : y ∈ Metric.sphere (0 : X) r, (⟦⟨y, hy⟩⟧ : SphereBallQuotient X r hr) = q := by
  refine ⟨fun hy ↦ ⟨quotientBall_subset_sphere hr q hy, ?_⟩, ?_⟩
  · rcases Quotient.exists_rep q with ⟨x, rfl⟩
    rw [quotientBall_mk, Metric.mem_ball, dist_eq_norm] at hy
    rwa [sphereBallQuotient_mk_eq_iff, norm_sub_rev]
  · rintro ⟨hy, rfl⟩
    exact mem_quotientBall_self hr ⟨y, hy⟩

/-- Distinct quotient classes in `S_X(r) / ~_r` have disjoint open balls. -/
theorem pairwise_disjoint_quotientBall {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 < r) :
    Pairwise (Disjoint on quotientBall (X := X) hr) := by
  intro q₁ q₂ hne
  change Disjoint (quotientBall hr q₁) (quotientBall hr q₂)
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨_, hq₁⟩ := (mem_quotientBall_iff hr).mp hy₁
  obtain ⟨_, hq₂⟩ := (mem_quotientBall_iff hr).mp hy₂
  exact hne (hq₁.symm.trans hq₂)

/-- The union of `quotientBall hr q` over all classes `q ∈ S_X(r) / ~_r` is the sphere `S_X(r)`. -/
@[simp]
theorem iUnion_quotientBall_eq_sphere {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 < r) :
    (⋃ q : SphereBallQuotient X r hr, quotientBall hr q) = Metric.sphere (0 : X) r := by
  ext y
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨q, hy⟩ ↦ quotientBall_subset_sphere hr q hy,
    fun hy ↦ ⟨⟦⟨y, hy⟩⟧, mem_quotientBall_self hr ⟨y, hy⟩⟩⟩

/-- Canonical bijection between the sigma-type disjoint union `Σ q, quotientBall hr q` and the
sphere `Metric.sphere (0 : X) r`. -/
def sigmaQuotientBallEquivSphere {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 < r) :
    (Σ q : SphereBallQuotient X r hr, quotientBall hr q) ≃ Metric.sphere (0 : X) r where
  toFun p := ⟨(p.2 : X), quotientBall_subset_sphere hr p.1 p.2.2⟩
  invFun x := ⟨⟦x⟧, ⟨(x : X), mem_quotientBall_self hr x⟩⟩
  left_inv := fun ⟨_, ⟨_, hy⟩⟩ ↦ by
    obtain ⟨_, hq⟩ := (mem_quotientBall_iff hr).mp hy
    subst hq; rfl
  right_inv _ := rfl

@[simp]
theorem sigmaQuotientBallEquivSphere_apply_coe {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {r : ℝ} (hr : 0 < r)
    (p : Σ q : SphereBallQuotient X r hr, quotientBall hr q) :
    (sigmaQuotientBallEquivSphere hr p : X) = (p.2 : X) := by rfl

@[simp]
theorem sigmaQuotientBallEquivSphere_symm_apply {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {r : ℝ} (hr : 0 < r) (x : Metric.sphere (0 : X) r) :
    (sigmaQuotientBallEquivSphere hr).symm x = ⟨⟦x⟧, ⟨(x : X), mem_quotientBall_self hr x⟩⟩ := by
  rfl

/-- Two points on `S_X(r)` lying in distinct equivalence classes of `S_X(r) / ~_r` are at exact
distance `r` from each other. -/
theorem norm_sub_eq_of_sphereBallQuotient_ne {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {r : ℝ} (hr : 0 < r) {x y : Metric.sphere (0 : X) r}
    (hne : (⟦x⟧ : SphereBallQuotient X r hr) ≠ ⟦y⟧) :
    ‖(y : X) - (x : X)‖ = r := by
  have hnotlt : ¬ ‖(y : X) - (x : X)‖ < r := by rwa [← sphereBallQuotient_mk_eq_iff hr]
  have hle : ‖(y : X) - (x : X)‖ ≤ r := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_eq <| by
      rw [norm_neg, mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2, max_self]
  exact le_antisymm hle (not_lt.mp hnotlt)

private theorem apply_quotientBall_eq {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 < r) (σ : Equiv.Perm (SphereBallQuotient X r hr))
    (φ : ∀ q : SphereBallQuotient X r hr, quotientBall hr q ≃ᵢ quotientBall hr (σ q))
    {q₁ q₂ : SphereBallQuotient X r hr} (h : q₁ = q₂) {z : X}
    (hz₁ : z ∈ quotientBall hr q₁) (hz₂ : z ∈ quotientBall hr q₂) :
    (φ q₁ ⟨z, hz₁⟩ : X) = (φ q₂ ⟨z, hz₂⟩ : X) := by
  subst h; rfl

/-- Gluing a permutation `σ` of `S_X(r) / ~_r` and a family of surjective ball isometries
`φ q : B_q(r) ≃ᵢ B_{σ q}(r)` produces a surjective autoisometry of `S_X(r)`. -/
def glueQuotientBallIsometries {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] {r : ℝ}
    (hr : 0 < r) (σ : Equiv.Perm (SphereBallQuotient X r hr))
    (φ : ∀ q : SphereBallQuotient X r hr, quotientBall hr q ≃ᵢ quotientBall hr (σ q)) :
    Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : X) r where
  toEquiv :=
    (sigmaQuotientBallEquivSphere hr).symm.trans <|
      (Equiv.sigmaCongr σ fun q ↦ (φ q).toEquiv).trans (sigmaQuotientBallEquivSphere hr)
  isometry_toFun := by
    rw [isometry_subtype_iff_norm_sub]
    intro x y
    by_cases hq : (⟦x⟧ : SphereBallQuotient X r hr) = ⟦y⟧
    · have hyq : (y : X) ∈ quotientBall hr ⟦x⟧ := hq ▸ mem_quotientBall_self hr y
      change ‖(φ ⟦y⟧ ⟨(y : X), mem_quotientBall_self hr y⟩ : X) -
          (φ ⟦x⟧ ⟨(x : X), mem_quotientBall_self hr x⟩ : X)‖ = ‖(y : X) - (x : X)‖
      rw [apply_quotientBall_eq hr σ φ hq.symm (mem_quotientBall_self hr y) hyq]
      exact isometry_subtype_iff_norm_sub.mp (φ ⟦x⟧).isometry
        ⟨(x : X), mem_quotientBall_self hr x⟩ ⟨(y : X), hyq⟩
    · have hcls : ∀ z : Metric.sphere (0 : X) r,
          (⟦sigmaQuotientBallEquivSphere hr ⟨σ ⟦z⟧, φ ⟦z⟧ ⟨(z : X), mem_quotientBall_self hr z⟩⟩⟧ :
            SphereBallQuotient X r hr) = σ ⟦z⟧ := fun z ↦
        ((mem_quotientBall_iff hr).mp (φ ⟦z⟧ ⟨(z : X), mem_quotientBall_self hr z⟩).2).2
      have hne_img :
          (⟦sigmaQuotientBallEquivSphere hr ⟨σ ⟦x⟧, φ ⟦x⟧ ⟨(x : X), mem_quotientBall_self hr x⟩⟩⟧ :
            SphereBallQuotient X r hr) ≠
          ⟦sigmaQuotientBallEquivSphere hr ⟨σ ⟦y⟧, φ ⟦y⟧ ⟨(y : X), mem_quotientBall_self hr y⟩⟩⟧ :=
        by rw [hcls x, hcls y]; exact σ.injective.ne hq
      change ‖(sigmaQuotientBallEquivSphere hr
            ⟨σ ⟦y⟧, φ ⟦y⟧ ⟨(y : X), mem_quotientBall_self hr y⟩⟩ : X) -
          (sigmaQuotientBallEquivSphere hr
            ⟨σ ⟦x⟧, φ ⟦x⟧ ⟨(x : X), mem_quotientBall_self hr x⟩⟩ : X)‖ = ‖(y : X) - (x : X)‖
      rw [norm_sub_eq_of_sphereBallQuotient_ne hr hne_img,
        norm_sub_eq_of_sphereBallQuotient_ne hr hq]

@[simp]
theorem glueQuotientBallIsometries_coe {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 < r) (σ : Equiv.Perm (SphereBallQuotient X r hr))
    (φ : ∀ q : SphereBallQuotient X r hr, quotientBall hr q ≃ᵢ quotientBall hr (σ q))
    (x : Metric.sphere (0 : X) r) :
    (glueQuotientBallIsometries hr σ φ x : X) =
      (φ ⟦x⟧ ⟨(x : X), mem_quotientBall_self hr x⟩ : X) := by rfl

/-! ### Section 2: Fractal characterization of ball and sphere isometries -/

/-- In an ultrametric normed group, if a translation `z ↦ z + v` maps `Metric.eball x₁ r` (`r > 0`)
into `Metric.eball x₂ r` of the same radius, then `w ↦ w - v` maps `Metric.eball x₂ r` back into
`Metric.eball x₁ r`. -/
theorem mapsTo_eball_add_neg_of_mapsTo {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x₁ x₂ : X} {r : ℝ≥0∞} (hr : 0 < r) {v : X}
    (hv : Set.MapsTo (· + v) (Metric.eball x₁ r) (Metric.eball x₂ r)) :
    Set.MapsTo (· + (-v)) (Metric.eball x₂ r) (Metric.eball x₁ r) := by
  have hball_eq : Metric.eball x₂ r = Metric.eball (x₁ + v) r :=
    eball_eq_of_mem (hv (Metric.mem_eball_self hr))
  intro w hw
  rw [hball_eq, mem_eball_iff_ofReal_norm_sub_lt] at hw
  rw [mem_eball_iff_ofReal_norm_sub_lt, show ‖w + -v - x₁‖ = ‖w - (x₁ + v)‖ by abel_nf]
  exact hw

/-- In an ultrametric normed group, any translation `z ↦ z + v` mapping `Metric.eball x₁ r` into
`Metric.eball x₂ r` (`r > 0`) restricts automatically to a surjective isometry
`Metric.eball x₁ r ≃ᵢ Metric.eball x₂ r`. -/
def eballTranslationIsometry {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x₁ x₂ : X} {r : ℝ≥0∞} (hr : 0 < r) (v : X)
    (hv : Set.MapsTo (· + v) (Metric.eball x₁ r) (Metric.eball x₂ r)) :
    Metric.eball x₁ r ≃ᵢ Metric.eball x₂ r where
  toFun z := ⟨(z : X) + v, hv z.2⟩
  invFun w := ⟨(w : X) + (-v), mapsTo_eball_add_neg_of_mapsTo hr hv w.2⟩
  left_inv z := Subtype.ext (add_neg_cancel_right (z : X) v)
  right_inv w := Subtype.ext (neg_add_cancel_right (w : X) v)
  isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun a b ↦ by
    simp only [add_sub_add_right_eq_sub]

@[simp]
theorem eballTranslationIsometry_coe {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x₁ x₂ : X} {r : ℝ≥0∞} (hr : 0 < r) (v : X)
    (hv : Set.MapsTo (· + v) (Metric.eball x₁ r) (Metric.eball x₂ r))
    (z : Metric.eball x₁ r) :
    (eballTranslationIsometry hr v hv z : X) = (z : X) + v := by rfl

@[simp]
theorem eballTranslationIsometry_symm_coe {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x₁ x₂ : X} {r : ℝ≥0∞} (hr : 0 < r) (v : X)
    (hv : Set.MapsTo (· + v) (Metric.eball x₁ r) (Metric.eball x₂ r))
    (w : Metric.eball x₂ r) :
    ((eballTranslationIsometry hr v hv).symm w : X) = (w : X) + (-v) := by rfl

/-- For any points `x ∈ Metric.eball x₁ r` and `y ∈ Metric.eball x₂ r` in an ultrametric normed
group, translation by `y - x` maps `Metric.eball x₁ r` into `Metric.eball x₂ r`. -/
theorem mapsTo_eball_add_sub {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x₁ x₂ : X} {r : ℝ≥0∞} {x y : X} (hx : x ∈ Metric.eball x₁ r) (hy : y ∈ Metric.eball x₂ r) :
    Set.MapsTo (· + (y - x)) (Metric.eball x₁ r) (Metric.eball x₂ r) := by
  intro z hz
  rw [eball_eq_of_mem hx, mem_eball_iff_ofReal_norm_sub_lt] at hz
  rw [eball_eq_of_mem hy, mem_eball_iff_ofReal_norm_sub_lt,
    show ‖z + (y - x) - y‖ = ‖z - x‖ by abel_nf]
  exact hz

/-- Translating by `-x` for any `x ∈ Metric.eball x₁ r` (`r > 0`) maps `Metric.eball x₁ r` into
`Metric.eball (0 : X) r`. -/
theorem mapsTo_eball_zero_of_mem {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x₁ : X} {r : ℝ≥0∞} (hr : 0 < r) {x : X} (hx : x ∈ Metric.eball x₁ r) :
    Set.MapsTo (· + -x) (Metric.eball x₁ r) (Metric.eball (0 : X) r) := by
  simpa only [zero_sub] using
    mapsTo_eball_add_sub (x₂ := (0 : X)) hx (Metric.mem_eball_self hr)

/-- Translating by `y` for any `y ∈ Metric.eball x₂ r` (`r > 0`) maps `Metric.eball (0 : X) r`
into `Metric.eball x₂ r`. -/
theorem mapsTo_eball_of_zero_mem {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x₂ : X} {r : ℝ≥0∞} (hr : 0 < r) {y : X} (hy : y ∈ Metric.eball x₂ r) :
    Set.MapsTo (· + y) (Metric.eball (0 : X) r) (Metric.eball x₂ r) := by
  simpa only [sub_zero] using
    mapsTo_eball_add_sub (x₁ := (0 : X)) (Metric.mem_eball_self hr) hy

/-- Finite-radius specialization: for `x ∈ Metric.ball x₁ r` and `y ∈ Metric.ball x₂ r`,
translation by `y - x` restricts to a surjective isometry `Metric.ball x₁ r ≃ᵢ Metric.ball x₂ r`. -/
def ballPointTranslationIsometry {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x₁ x₂ : X} {r : ℝ} {x y : X} (hx : x ∈ Metric.ball x₁ r)
    (hy : y ∈ Metric.ball x₂ r) :
    Metric.ball x₁ r ≃ᵢ Metric.ball x₂ r where
  toFun z := ⟨(z : X) + (y - x), by
    simpa only [Metric.eball_ofReal] using mapsTo_eball_add_sub (r := ENNReal.ofReal r)
      (by simpa only [Metric.eball_ofReal] using hx)
      (by simpa only [Metric.eball_ofReal] using hy)
      (by simpa only [Metric.eball_ofReal] using z.2)⟩
  invFun w := ⟨(w : X) + (x - y), by
    simpa only [Metric.eball_ofReal] using mapsTo_eball_add_sub (r := ENNReal.ofReal r)
      (by simpa only [Metric.eball_ofReal] using hy)
      (by simpa only [Metric.eball_ofReal] using hx)
      (by simpa only [Metric.eball_ofReal] using w.2)⟩
  left_inv z := Subtype.ext (by dsimp only; abel)
  right_inv w := Subtype.ext (by dsimp only; abel)
  isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun a b ↦ by
    simp only [add_sub_add_right_eq_sub]

@[simp]
theorem ballPointTranslationIsometry_coe {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x₁ x₂ : X} {r : ℝ} {x y : X} (hx : x ∈ Metric.ball x₁ r)
    (hy : y ∈ Metric.ball x₂ r) (z : Metric.ball x₁ r) :
    (ballPointTranslationIsometry hx hy z : X) = (z : X) + (y - x) := by rfl

/-- Commutative-square factorization and uniqueness: given a surjective isometry
`e : Metric.eball x₁ r ≃ᵢ Metric.eball x₂ r` (`r ∈ (0, ∞]`) and any basepoint
`x : Metric.eball x₁ r`, there exists a unique autoisometry `f_c` of `Metric.eball (0 : X) r`
making `e = τ_{e x} ∘ f_c ∘ τ_{-x}` commute, and `f_c` fixes `0`. -/
theorem existsUnique_centered_isometry_eball {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {x₁ x₂ : X} {r : ℝ≥0∞} (hr : 0 < r)
    (e : Metric.eball x₁ r ≃ᵢ Metric.eball x₂ r) (x : Metric.eball x₁ r) :
    ∃! f_c : Metric.eball (0 : X) r ≃ᵢ Metric.eball (0 : X) r,
      (⇑e : Metric.eball x₁ r → Metric.eball x₂ r) =
        ⇑(eballTranslationIsometry hr (e x : X) (mapsTo_eball_of_zero_mem hr (e x).2)) ∘
          ⇑f_c ∘
          ⇑(eballTranslationIsometry hr (-(x : X)) (mapsTo_eball_zero_of_mem hr x.2)) ∧
      (f_c ⟨0, Metric.mem_eball_self hr⟩ : X) = 0 := by
  let τ₁ := eballTranslationIsometry hr (-(x : X)) (mapsTo_eball_zero_of_mem hr x.2)
  let τ₂ := eballTranslationIsometry hr (e x : X) (mapsTo_eball_of_zero_mem hr (e x).2)
  let f₀ : Metric.eball (0 : X) r ≃ᵢ Metric.eball (0 : X) r :=
    τ₁.symm.trans (e.trans τ₂.symm)
  refine ⟨f₀, ⟨?_, ?_⟩, ?_⟩
  · funext z
    change e z = τ₂ (τ₂.symm (e (τ₁.symm (τ₁ z))))
    rw [τ₁.symm_apply_apply, τ₂.apply_symm_apply]
  · have hτ₁_zero : τ₁.symm ⟨0, Metric.mem_eball_self hr⟩ = x := Subtype.ext (by simp [τ₁])
    have hτ₂_ex : τ₂.symm (e x) = ⟨0, Metric.mem_eball_self hr⟩ := Subtype.ext (by simp [τ₂])
    change (τ₂.symm (e (τ₁.symm ⟨0, Metric.mem_eball_self hr⟩)) : X) = 0
    rw [hτ₁_zero, hτ₂_ex]
  · rintro g ⟨hg, _⟩
    ext w
    have hw : e (τ₁.symm w) = τ₂ (g (τ₁ (τ₁.symm w))) := congr_fun hg (τ₁.symm w)
    rw [τ₁.apply_symm_apply] at hw
    have hg_eq : g w = f₀ w := by
      apply τ₂.injective
      change τ₂ (g w) = τ₂ (τ₂.symm (e (τ₁.symm w)))
      rw [τ₂.apply_symm_apply, hw]
    rw [hg_eq]

/-- Part (1) of the fractal characterization: a map `f : B₁ → B₂` between open balls of the same
extended radius `r ∈ (0, ∞]` is a surjective isometry if and only if it factors as
`τ' ∘ f_c ∘ τ` for two ball translations `τ, τ'` and a centred autoisometry `f_c` of
`Metric.eball (0 : X) r`. -/
theorem fractal_ball_isometry_iff {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x₁ x₂ : X} {r : ℝ≥0∞} (hr : 0 < r) (f : Metric.eball x₁ r → Metric.eball x₂ r) :
    (Function.Bijective f ∧ Isometry f) ↔
      ∃ (v v' : X)
        (hv : Set.MapsTo (· + v) (Metric.eball x₁ r) (Metric.eball (0 : X) r))
        (hv' : Set.MapsTo (· + v') (Metric.eball (0 : X) r) (Metric.eball x₂ r))
        (f_c : Metric.eball (0 : X) r ≃ᵢ Metric.eball (0 : X) r),
        (f_c ⟨0, Metric.mem_eball_self hr⟩ : X) = 0 ∧
          f = ⇑(eballTranslationIsometry hr v' hv') ∘ ⇑f_c ∘
            ⇑(eballTranslationIsometry hr v hv) := by
  constructor
  · rintro ⟨hbij, hiso⟩
    let e : Metric.eball x₁ r ≃ᵢ Metric.eball x₂ r :=
      { toEquiv := Equiv.ofBijective f hbij, isometry_toFun := hiso }
    let x₀ : Metric.eball x₁ r := ⟨x₁, Metric.mem_eball_self hr⟩
    obtain ⟨f_c, ⟨hcomm, hzero⟩, _⟩ := existsUnique_centered_isometry_eball hr e x₀
    exact ⟨-(x₀ : X), (e x₀ : X), mapsTo_eball_zero_of_mem hr x₀.2,
      mapsTo_eball_of_zero_mem hr (e x₀).2, f_c, hzero, hcomm⟩
  · rintro ⟨v, v', hv, hv', f_c, _, rfl⟩
    let e := (eballTranslationIsometry hr v hv).trans
      (f_c.trans (eballTranslationIsometry hr v' hv'))
    exact ⟨e.bijective, e.isometry⟩

/-- Restriction of a norm-preserving self-map of `Metric.eball (0 : X) r` to a concentric sphere
`Metric.sphere (0 : X) r'` with `ENNReal.ofReal r' < r`. -/
def restrictCenteredBallToSphere {X : Type*} [NormedAddCommGroup X] {r : ℝ≥0∞}
    (f : Metric.eball (0 : X) r → Metric.eball (0 : X) r)
    (hnorm : ∀ x : Metric.eball (0 : X) r, ‖(f x : X)‖ = ‖(x : X)‖) {r' : ℝ}
    (hlt : ENNReal.ofReal r' < r) (s : Metric.sphere (0 : X) r') :
    Metric.sphere (0 : X) r' :=
  ⟨(f ⟨(s : X), sphere_subset_eball_zero hlt s.2⟩ : X), by
    rw [mem_sphere_zero_iff_norm, hnorm]
    exact mem_sphere_zero_iff_norm.mp s.2⟩

@[simp]
theorem restrictCenteredBallToSphere_coe {X : Type*} [NormedAddCommGroup X] {r : ℝ≥0∞}
    (f : Metric.eball (0 : X) r → Metric.eball (0 : X) r)
    (hnorm : ∀ x : Metric.eball (0 : X) r, ‖(f x : X)‖ = ‖(x : X)‖) {r' : ℝ}
    (hlt : ENNReal.ofReal r' < r) (s : Metric.sphere (0 : X) r') :
    (restrictCenteredBallToSphere f hnorm hlt s : X) =
      (f ⟨(s : X), sphere_subset_eball_zero hlt s.2⟩ : X) := by rfl

/-- Part (2) of the fractal characterization: a centred self-map `f` of `Metric.eball (0 : X) r`
(`r ∈ (0, ∞]`, `f 0 = 0`) is a surjective isometry if and only if it preserves norms and restricts
to a surjective isometry on every concentric sphere `Metric.sphere (0 : X) r'` for `0 < r' < r`. -/
theorem fractal_centered_ball_isometry_iff {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {r : ℝ≥0∞} (hr : 0 < r)
    {f : Metric.eball (0 : X) r → Metric.eball (0 : X) r}
    (hf0 : (f ⟨0, Metric.mem_eball_self hr⟩ : X) = 0) :
    (Function.Bijective f ∧ Isometry f) ↔
      ∃ hnorm : ∀ x : Metric.eball (0 : X) r, ‖(f x : X)‖ = ‖(x : X)‖,
        ∀ (r' : ℝ), 0 < r' → ∀ (hlt : ENNReal.ofReal r' < r),
          Function.Bijective (restrictCenteredBallToSphere f hnorm hlt) ∧
            Isometry (restrictCenteredBallToSphere f hnorm hlt) := by
  constructor
  · rintro ⟨hbij, hiso⟩
    have hnorm : ∀ x : Metric.eball (0 : X) r, ‖(f x : X)‖ = ‖(x : X)‖ := fun x ↦ by
      simpa only [hf0, sub_zero] using
        isometry_subtype_iff_norm_sub.mp hiso ⟨0, Metric.mem_eball_self hr⟩ x
    refine ⟨hnorm, fun r' _ hlt ↦ ?_⟩
    have hiso_sph : Isometry (restrictCenteredBallToSphere f hnorm hlt) :=
      isometry_subtype_iff_norm_sub.mpr fun a b ↦
        isometry_subtype_iff_norm_sub.mp hiso
          ⟨(a : X), sphere_subset_eball_zero hlt a.2⟩
          ⟨(b : X), sphere_subset_eball_zero hlt b.2⟩
    refine ⟨⟨hiso_sph.injective, fun t ↦ ?_⟩, hiso_sph⟩
    obtain ⟨x, hx⟩ := hbij.2 ⟨(t : X), sphere_subset_eball_zero hlt t.2⟩
    have hxt : (f x : X) = (t : X) := congr_arg Subtype.val hx
    have hxs : (x : X) ∈ Metric.sphere (0 : X) r' := by
      rw [mem_sphere_zero_iff_norm, ← hnorm x, hxt]
      exact mem_sphere_zero_iff_norm.mp t.2
    exact ⟨⟨(x : X), hxs⟩, Subtype.ext hxt⟩
  · rintro ⟨hnorm, hsph⟩
    let F : ∀ r' : ℝ, 0 < r' → ENNReal.ofReal r' < r →
        (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r') :=
      fun r' hr' hlt ↦
        { toEquiv := Equiv.ofBijective _ (hsph r' hr' hlt).1
          isometry_toFun := (hsph r' hr' hlt).2 }
    have hfeq : f = ⇑(glueSphereIsometries hr F) := by
      funext x
      apply Subtype.ext
      by_cases hx0 : (x : X) = 0
      · have hx_eq : x = ⟨0, Metric.mem_eball_self hr⟩ := Subtype.ext hx0
        rw [hx_eq, glueSphereIsometries_zero]; exact hf0
      · have hpos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr hx0
        have hlt : ENNReal.ofReal ‖(x : X)‖ < r := mem_eball_zero_iff_ofReal_norm_lt.mp x.2
        have hxs : (x : X) ∈ Metric.sphere (0 : X) ‖(x : X)‖ := mem_sphere_zero_iff_norm.mpr rfl
        rw [glueSphereIsometries_coe_of_mem_sphere hr F hpos hlt x hxs]; rfl
    rw [hfeq]
    exact ⟨(glueSphereIsometries hr F).bijective, (glueSphereIsometries hr F).isometry⟩

/-- Part (3) of the fractal characterization: a self-map `f : S_X(r) → S_X(r)` of a sphere of
finite positive radius `r > 0` is a surjective isometry if and only if there exist a permutation
`σ` of `S_X(r) / ~_r` and surjective ball isometries `φ q : B_q(r) ≃ᵢ B_{σ q}(r)` whose disjoint
union is `f`. -/
theorem fractal_sphere_isometry_iff {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {r : ℝ} (hr : 0 < r) (f : Metric.sphere (0 : X) r → Metric.sphere (0 : X) r) :
    (Function.Bijective f ∧ Isometry f) ↔
      ∃ (σ : Equiv.Perm (SphereBallQuotient X r hr))
        (φ : ∀ q : SphereBallQuotient X r hr, quotientBall hr q ≃ᵢ quotientBall hr (σ q)),
        ∀ x : Metric.sphere (0 : X) r, f x = glueQuotientBallIsometries hr σ φ x := by
  constructor
  · rintro ⟨hbij, hiso⟩
    let e : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : X) r :=
      { toEquiv := Equiv.ofBijective f hbij, isometry_toFun := hiso }
    have he_rel : ∀ x y : Metric.sphere (0 : X) r,
        (sphereBallSetoid X r hr).r x y → (sphereBallSetoid X r hr).r (e x) (e y) := fun x y hxy ↦
      by simpa only [sphereBallSetoid_rel, isometry_subtype_iff_norm_sub.mp e.isometry x y]
           using hxy
    have he_symm : ∀ x y : Metric.sphere (0 : X) r,
        (sphereBallSetoid X r hr).r x y → (sphereBallSetoid X r hr).r (e.symm x) (e.symm y) :=
      fun x y hxy ↦ by
        simpa only [sphereBallSetoid_rel, isometry_subtype_iff_norm_sub.mp e.symm.isometry x y]
          using hxy
    let σ : Equiv.Perm (SphereBallQuotient X r hr) :=
      { toFun := Quotient.map e he_rel
        invFun := Quotient.map e.symm he_symm
        left_inv q := Quotient.inductionOn q fun x ↦
          congr_arg Quotient.mk'' (e.symm_apply_apply x)
        right_inv q := Quotient.inductionOn q fun x ↦
          congr_arg Quotient.mk'' (e.apply_symm_apply x) }
    have hσ_mk : ∀ x : Metric.sphere (0 : X) r, σ ⟦x⟧ = ⟦e x⟧ := fun _ ↦ rfl
    have hσ_symm_mk : ∀ x : Metric.sphere (0 : X) r, σ.symm ⟦x⟧ = ⟦e.symm x⟧ := fun _ ↦ rfl
    let φ : ∀ q : SphereBallQuotient X r hr, quotientBall hr q ≃ᵢ quotientBall hr (σ q) :=
      fun q ↦
        { toFun := fun z ↦
            let s : Metric.sphere (0 : X) r := ⟨(z : X), quotientBall_subset_sphere hr q z.2⟩
            ⟨(e s : X), (mem_quotientBall_iff hr).mpr ⟨(e s).2, by
              obtain ⟨_, hcls⟩ := (mem_quotientBall_iff hr).mp z.2
              exact (hσ_mk s).symm.trans (congr_arg σ hcls)⟩⟩
          invFun := fun w ↦
            let s : Metric.sphere (0 : X) r := ⟨(w : X), quotientBall_subset_sphere hr (σ q) w.2⟩
            ⟨(e.symm s : X), (mem_quotientBall_iff hr).mpr ⟨(e.symm s).2, by
              obtain ⟨_, hcls⟩ := (mem_quotientBall_iff hr).mp w.2
              exact (hσ_symm_mk s).symm.trans ((congr_arg σ.symm hcls).trans
                (σ.symm_apply_apply q))⟩⟩
          left_inv := fun z ↦ Subtype.ext <| by
            let s : Metric.sphere (0 : X) r := ⟨(z : X), quotientBall_subset_sphere hr q z.2⟩
            have hs' : (e s : X) ∈ quotientBall hr (σ q) :=
              (mem_quotientBall_iff hr).mpr ⟨(e s).2, by
                obtain ⟨_, hcls⟩ := (mem_quotientBall_iff hr).mp z.2
                exact (hσ_mk s).symm.trans (congr_arg σ hcls)⟩
            have h1 : (⟨(e s : X), quotientBall_subset_sphere hr (σ q) hs'⟩ :
                Metric.sphere (0 : X) r) = e s := Subtype.ext rfl
            change (e.symm ⟨(e s : X), quotientBall_subset_sphere hr (σ q) hs'⟩ : X) = (z : X)
            rw [h1, e.symm_apply_apply]
          right_inv := fun w ↦ Subtype.ext <| by
            let s : Metric.sphere (0 : X) r := ⟨(w : X), quotientBall_subset_sphere hr (σ q) w.2⟩
            have hs' : (e.symm s : X) ∈ quotientBall hr q :=
              (mem_quotientBall_iff hr).mpr ⟨(e.symm s).2, by
                obtain ⟨_, hcls⟩ := (mem_quotientBall_iff hr).mp w.2
                exact (hσ_symm_mk s).symm.trans ((congr_arg σ.symm hcls).trans
                  (σ.symm_apply_apply q))⟩
            have h1 : (⟨(e.symm s : X), quotientBall_subset_sphere hr q hs'⟩ :
                Metric.sphere (0 : X) r) = e.symm s := Subtype.ext rfl
            change (e ⟨(e.symm s : X), quotientBall_subset_sphere hr q hs'⟩ : X) = (w : X)
            rw [h1, e.apply_symm_apply]
          isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun a b ↦
            isometry_subtype_iff_norm_sub.mp e.isometry
              ⟨(a : X), quotientBall_subset_sphere hr q a.2⟩
              ⟨(b : X), quotientBall_subset_sphere hr q b.2⟩ }
    exact ⟨σ, φ, fun _ ↦ Subtype.ext rfl⟩
  · rintro ⟨σ, φ, hf⟩
    rw [funext hf]
    exact ⟨(glueQuotientBallIsometries hr σ φ).bijective,
      (glueQuotientBallIsometries hr σ φ).isometry⟩

end Papers.arxiv_2108_00812

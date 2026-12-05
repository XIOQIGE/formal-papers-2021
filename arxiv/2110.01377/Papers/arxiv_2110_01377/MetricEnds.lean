module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Linearly ordered coarse
   spaces", arXiv:2110.01377 (v1), https://arxiv.org/abs/2110.01377. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.Instances.Rat
public import Papers.arxiv_2110_01377.Selectors

/-!
# Linearly Ordered Coarse Spaces: Order-Additive Metric Ends and Counterexamples

This module formalizes, under standard Lean axioms, the repaired Example 4, the metric coarse
selector corollary for right-bounded nonempty subsets, and genuine-carrier counterexamples to the
unguarded Example 4 claim from Section 4 of Igor Protasov, *Linearly ordered coarse spaces*
(`arXiv:2110.01377v1`).

Given a linearly ordered metric space `X`, we define the family `rightBoundedFamily X` of nonempty
bounded-above subsets in `Hyperballean X`, introduce order-additive metrics
(`Papers.arxiv_2110_01377.IsOrderAdditiveMetric`), prove that every order-additive metric
induces an order-compatible bounded metric coarse structure
(`isOrderCompatible_of_isOrderAdditiveMetric`), prove that every right-bounded nonempty subset
admits a right `ε`-end for every `ε > 0` (`exists_isRightEnd_of_isOrderAdditiveMetric`), deduce
the coarse selector corollary on `rightBoundedFamily X`
(`hasSelector_rightBoundedFamily_of_isOrderAdditiveMetric`) with concrete instantiations on
`S : Set ℝ`, `ℝ`, `ℤ`, and `ℚ`, and construct two counterexamples (`jumpMetricReal` and
`stepMetricNatProd`) refuting the unguarded metrizable statement.

## Main declarations

- `Papers.arxiv_2110_01377.rightBoundedFamily`,
  `Papers.arxiv_2110_01377.IsOrderAdditiveMetric`,
  `Papers.arxiv_2110_01377.isOrderCompatible_of_isOrderAdditiveMetric`,
  `Papers.arxiv_2110_01377.exists_isRightEnd_of_isOrderAdditiveMetric`,
  `Papers.arxiv_2110_01377.hasSelector_rightBoundedFamily_of_isOrderAdditiveMetric`.
- `Papers.arxiv_2110_01377.isOrderAdditiveMetric_subtype_real`,
  `Papers.arxiv_2110_01377.isOrderAdditiveMetric_real`,
  `Papers.arxiv_2110_01377.isOrderAdditiveMetric_int`,
  `Papers.arxiv_2110_01377.isOrderAdditiveMetric_rat`,
  `Papers.arxiv_2110_01377.exists_isRightEnd_subtype_real`,
  `Papers.arxiv_2110_01377.hasSelector_rightBoundedFamily_subtype_real`,
  `Papers.arxiv_2110_01377.hasSelector_rightBoundedFamily_real`,
  `Papers.arxiv_2110_01377.hasSelector_rightBoundedFamily_int`,
  `Papers.arxiv_2110_01377.hasSelector_rightBoundedFamily_rat`.
- `Papers.arxiv_2110_01377.jumpMetricReal`,
  `Papers.arxiv_2110_01377.ofPseudoMetricSpace_jumpMetricReal_eq`,
  `Papers.arxiv_2110_01377.example4_counterexample_jumpMetricReal`,
  `Papers.arxiv_2110_01377.stepMetricNatProd`,
  `Papers.arxiv_2110_01377.isOrderCompatible_ofPseudoMetricSpace_stepMetricNatProd`,
  `Papers.arxiv_2110_01377.example4_counterexample_stepMetricNatProd`.

## Source correspondence

- Section 4, Example 4 repaired and metric selector corollary (`arXiv:2110.01377v1`, `main.tex`,
  lines 404–411, 444): `rightBoundedFamily`, `IsOrderAdditiveMetric`,
  `isOrderCompatible_of_isOrderAdditiveMetric`, `exists_isRightEnd_of_isOrderAdditiveMetric`,
  `hasSelector_rightBoundedFamily_of_isOrderAdditiveMetric`, `exists_isRightEnd_subtype_real`,
  `hasSelector_rightBoundedFamily_subtype_real`, `hasSelector_rightBoundedFamily_real`,
  `hasSelector_rightBoundedFamily_int`, `hasSelector_rightBoundedFamily_rat`.

## Formalization Notes

- Section 4, Example 4 (`arXiv:2110.01377v1`, `main.tex`, lines 404–411) claims that for every
  linearly ordered coarse space `(X, ℰ, ≤)` metrizable by a metric `d` and every `ε > 0`, every
  nonempty right-bounded subset `A ⊆ X` admits a right `ε`-end, concluding by subadditivity that
  an ascending sequence `(a_n)` with `d(a_n, a_{n+1}) > ε` satisfies `d(a_0, a_n) → ∞`. Without
  order-additivity of `d`, the triangle inequality bounds `d(a_0, a_n)` from above rather than
  below: `jumpMetricReal` defines a metric on `ℝ` inducing the standard Euclidean coarse structure
  `ofPseudoMetricSpace ℝ` for which `Set.Ioo 0 1` has no right `(1 / 2)`-end
  (`example4_counterexample_jumpMetricReal`), and `stepMetricNatProd` on `Lex (ℕ × ℕ)` gives a
  coarsely connected, order-compatible metric coarse space in which for every controlled entourage
  `E` there exists a nonempty, bounded-above, coarsely bounded subset with no right `E`-end
  (`example4_counterexample_stepMetricNatProd`).
-/

public section

namespace Papers.arxiv_2110_01377

open CoarseSpace Set
open scoped SetRel

private lemma mem_image_singleton_iff {X : Type*} {E : SetRel X X} {x y : X} :
    y ∈ E.image {x} ↔ (x, y) ∈ E := by
  simp [SetRel.mem_image]

/-! ### 1. Order-Additive Metrics, Right `ε`-Ends, and Coarse Selectors -/

section OrderAdditiveMetrics

/-- The family of all nonempty right-bounded (`BddAbove`) subsets of a preordered type `X`,
viewed inside `Hyperballean X`. -/
@[expose] def rightBoundedFamily (X : Type*) [Preorder X] : Set (Hyperballean X) :=
  {A | BddAbove (A : Set X)}

/-- Definitional unfolding of `rightBoundedFamily`. -/
theorem rightBoundedFamily_def (X : Type*) [Preorder X] :
    rightBoundedFamily X = {A : Hyperballean X | BddAbove (A : Set X)} :=
  rfl

/-- Membership characterization for `rightBoundedFamily`. -/
@[simp] theorem mem_rightBoundedFamily_iff {X : Type*} [Preorder X] {A : Hyperballean X} :
    A ∈ rightBoundedFamily X ↔ BddAbove (A : Set X) :=
  Iff.rfl

/-- A metric on a linearly ordered space `X` is **order-additive** if `dist x y + dist y z =
dist x z` whenever `x ≤ y ≤ z`. -/
def IsOrderAdditiveMetric (X : Type*) [MetricSpace X] [LinearOrder X] : Prop :=
  ∀ x y z : X, x ≤ y → y ≤ z → dist x y + dist y z = dist x z

/-- Definitional unfolding of `IsOrderAdditiveMetric`. -/
theorem isOrderAdditiveMetric_def (X : Type*) [MetricSpace X] [LinearOrder X] :
    IsOrderAdditiveMetric X ↔ ∀ x y z : X, x ≤ y → y ≤ z → dist x y + dist y z = dist x z :=
  .rfl

/-- Characterization of `IsOrderAdditiveMetric`. -/
@[simp] theorem isOrderAdditiveMetric_iff (X : Type*) [MetricSpace X] [LinearOrder X] :
    IsOrderAdditiveMetric X ↔ ∀ x y z : X, x ≤ y → y ≤ z → dist x y + dist y z = dist x z :=
  .rfl

/-- Every linearly ordered metric space with an order-additive metric is order-compatible in its
bounded metric coarse structure `ofPseudoMetricSpace X`. -/
theorem isOrderCompatible_of_isOrderAdditiveMetric {X : Type*} [MetricSpace X] [LinearOrder X]
    (h : IsOrderAdditiveMetric X) : @IsOrderCompatible X (ofPseudoMetricSpace X) _ := by
  let _ : CoarseSpace X := ofPseudoMetricSpace X
  rw [isOrderCompatible_iff_left, isOrderCompatibleLeft_def]
  intro E hE
  obtain ⟨R, hR₀, hR⟩ := isControlled_ofPseudoMetricSpace_iff.mp hE
  refine ⟨{p : X × X | dist p.1 p.2 ≤ R},
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun _ hp ↦ hp⟩,
    fun x y hxy hyF x' hx' ↦ ?_⟩
  rw [mem_image_singleton_iff] at hyF hx'
  by_contra! hyx'
  have hadd : dist x y + dist y x' = dist x x' := h x y x' hxy.le hyx'
  have hxy_le : dist x y ≤ R := by
    have hle : dist x x' ≤ R := hR (x, x') hx'
    have hnonneg : 0 ≤ dist y x' := dist_nonneg
    linarith
  exact hyF hxy_le

/-- In any linearly ordered metric space with an order-additive metric, for every `ε > 0`, every
right-bounded nonempty subset `A` admits a right `ε`-end. -/
theorem exists_isRightEnd_of_isOrderAdditiveMetric {X : Type*} [MetricSpace X] [LinearOrder X]
    (h : IsOrderAdditiveMetric X) {ε : ℝ} (hε : 0 < ε) {A : Hyperballean X}
    (hA : A ∈ rightBoundedFamily X) :
    ∃ a : X, IsRightEnd {p : X × X | dist p.1 p.2 ≤ ε} (A : Set X) a := by
  by_contra hno
  push Not at hno
  have hstep : ∀ a : A, ∃ b : A, a.1 < b.1 ∧ ε < dist a.1 b.1 := by
    intro a
    have hnot_end : ¬ IsRightEnd {p : X × X | dist p.1 p.2 ≤ ε} (A : Set X) a.1 :=
      hno a.1
    rw [isRightEnd_iff, not_and] at hnot_end
    have hnot_all := hnot_end a.2
    push Not at hnot_all
    obtain ⟨x, hxA, hx_not, hax⟩ := hnot_all
    have hdist : ε < dist a.1 x := by
      simpa only [mem_image_singleton_iff, mem_ofPred_eq, not_le] using hx_not
    have hne : a.1 ≠ x := fun heq ↦ by
      rw [heq, dist_self] at hdist
      linarith
    exact ⟨⟨x, hxA⟩, lt_of_le_of_ne hax hne, hdist⟩
  let next : A → A := fun a ↦ (hstep a).choose
  have hnext_lt : ∀ a : A, a.1 < (next a).1 := fun a ↦ (hstep a).choose_spec.1
  have hnext_dist : ∀ a : A, ε < dist a.1 (next a).1 := fun a ↦ (hstep a).choose_spec.2
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  let f : ℕ → A := Nat.rec ⟨a₀, ha₀⟩ (fun _ a ↦ next a)
  have hf_mono : ∀ n : ℕ, (f 0).1 ≤ (f n).1 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hnext_lt (f n)).le
  have hf_dist : ∀ n : ℕ, (n : ℝ) * ε ≤ dist (f 0).1 (f n).1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hadd := h (f 0).1 (f n).1 (f (n + 1)).1 (hf_mono n) (hnext_lt (f n)).le
      have hstep_n : ε < dist (f n).1 (f (n + 1)).1 := hnext_dist (f n)
      push_cast
      linarith
  obtain ⟨u, hu⟩ := mem_rightBoundedFamily_iff.mp hA
  obtain ⟨n, hn⟩ := exists_nat_gt (dist (f 0).1 u / ε)
  have hn_mul : dist (f 0).1 u < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hadd_u := h (f 0).1 (f n).1 u (hf_mono n) (hu (f n).2)
  have hle_u : dist (f 0).1 (f n).1 ≤ dist (f 0).1 u := by
    linarith [show 0 ≤ dist (f n).1 u from dist_nonneg]
  linarith [hf_dist n]

/-- In any linearly ordered metric space with an order-additive metric, `rightBoundedFamily X`
admits a coarse selector in `ofPseudoMetricSpace X`. -/
theorem hasSelector_rightBoundedFamily_of_isOrderAdditiveMetric {X : Type*} [MetricSpace X]
    [LinearOrder X] (h : IsOrderAdditiveMetric X) :
    @HasSelector X (ofPseudoMetricSpace X) (rightBoundedFamily X) := by
  let _ : CoarseSpace X := ofPseudoMetricSpace X
  let _ : IsOrderCompatible X := isOrderCompatible_of_isOrderAdditiveMetric h
  have hE1 : IsControlled {p : X × X | dist p.1 p.2 ≤ (1 : ℝ)} :=
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun _ hp ↦ hp⟩
  exact hasSelector_of_forall_exists_isRightEnd hE1
    fun A hA ↦ exists_isRightEnd_of_isOrderAdditiveMetric h zero_lt_one hA

/-- Any subset `S : Set ℝ` equipped with the subspace metric and induced linear order is
order-additive. -/
theorem isOrderAdditiveMetric_subtype_real (S : Set ℝ) : IsOrderAdditiveMetric S := by
  intro x y z hxy hyz
  have hxy' : (x : ℝ) ≤ (y : ℝ) := hxy
  have hyz' : (y : ℝ) ≤ (z : ℝ) := hyz
  change dist (x : ℝ) (y : ℝ) + dist (y : ℝ) (z : ℝ) = dist (x : ℝ) (z : ℝ)
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm (x : ℝ) (y : ℝ),
    abs_sub_comm (y : ℝ) (z : ℝ), abs_sub_comm (x : ℝ) (z : ℝ),
    abs_of_nonneg (sub_nonneg.mpr hxy'), abs_of_nonneg (sub_nonneg.mpr hyz'),
    abs_of_nonneg (sub_nonneg.mpr (hxy'.trans hyz'))]
  ring

/-- `ℝ` with its standard metric and linear order is order-additive. -/
theorem isOrderAdditiveMetric_real : IsOrderAdditiveMetric ℝ := by
  intro x y z hxy hyz
  rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm x y, abs_sub_comm y z,
    abs_sub_comm x z, abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hyz),
    abs_of_nonneg (sub_nonneg.mpr (hxy.trans hyz))]
  ring

/-- `ℤ` with its standard metric and linear order is order-additive. -/
theorem isOrderAdditiveMetric_int : IsOrderAdditiveMetric ℤ := by
  intro x y z hxy hyz
  have hxy' : (x : ℝ) ≤ (y : ℝ) := Int.cast_le.mpr hxy
  have hyz' : (y : ℝ) ≤ (z : ℝ) := Int.cast_le.mpr hyz
  change dist (x : ℝ) (y : ℝ) + dist (y : ℝ) (z : ℝ) = dist (x : ℝ) (z : ℝ)
  exact isOrderAdditiveMetric_real (x : ℝ) (y : ℝ) (z : ℝ) hxy' hyz'

/-- `ℚ` with its standard metric and linear order is order-additive. -/
theorem isOrderAdditiveMetric_rat : IsOrderAdditiveMetric ℚ := by
  intro x y z hxy hyz
  have hxy' : (x : ℝ) ≤ (y : ℝ) := Rat.cast_le.mpr hxy
  have hyz' : (y : ℝ) ≤ (z : ℝ) := Rat.cast_le.mpr hyz
  change dist (x : ℝ) (y : ℝ) + dist (y : ℝ) (z : ℝ) = dist (x : ℝ) (z : ℝ)
  exact isOrderAdditiveMetric_real (x : ℝ) (y : ℝ) (z : ℝ) hxy' hyz'

/-- Every right-bounded nonempty subset of any `S : Set ℝ` admits a right `ε`-end for every
`ε > 0`. -/
theorem exists_isRightEnd_subtype_real (S : Set ℝ) {ε : ℝ} (hε : 0 < ε) {A : Hyperballean S}
    (hA : A ∈ rightBoundedFamily S) :
    ∃ a : S, IsRightEnd {p : S × S | dist p.1 p.2 ≤ ε} (A : Set S) a :=
  exists_isRightEnd_of_isOrderAdditiveMetric (isOrderAdditiveMetric_subtype_real S) hε hA

/-- `rightBoundedFamily S` admits a coarse selector for every subset `S : Set ℝ`. -/
theorem hasSelector_rightBoundedFamily_subtype_real (S : Set ℝ) :
    @HasSelector S (ofPseudoMetricSpace S) (rightBoundedFamily S) :=
  hasSelector_rightBoundedFamily_of_isOrderAdditiveMetric (isOrderAdditiveMetric_subtype_real S)

/-- `rightBoundedFamily ℝ` admits a coarse selector in `ofPseudoMetricSpace ℝ`. -/
theorem hasSelector_rightBoundedFamily_real :
    @HasSelector ℝ (ofPseudoMetricSpace ℝ) (rightBoundedFamily ℝ) :=
  hasSelector_rightBoundedFamily_of_isOrderAdditiveMetric isOrderAdditiveMetric_real

/-- `rightBoundedFamily ℤ` admits a coarse selector in `ofPseudoMetricSpace ℤ`. -/
theorem hasSelector_rightBoundedFamily_int :
    @HasSelector ℤ (ofPseudoMetricSpace ℤ) (rightBoundedFamily ℤ) :=
  hasSelector_rightBoundedFamily_of_isOrderAdditiveMetric isOrderAdditiveMetric_int

/-- `rightBoundedFamily ℚ` admits a coarse selector in `ofPseudoMetricSpace ℚ`. -/
theorem hasSelector_rightBoundedFamily_rat :
    @HasSelector ℚ (ofPseudoMetricSpace ℚ) (rightBoundedFamily ℚ) :=
  hasSelector_rightBoundedFamily_of_isOrderAdditiveMetric isOrderAdditiveMetric_rat

end OrderAdditiveMetrics

/-! ### 2. Non-Order-Additive Metric Counterexamples -/

section MetricEndCounterexamples

/-- Discrete-jump metric distance on `ℝ`: `|x - y| + (if x = y then 0 else 1)`. -/
@[expose] noncomputable def jumpDist (x y : ℝ) : ℝ :=
  |x - y| + if x = y then 0 else 1

private lemma jumpDist_nonneg (x y : ℝ) : 0 ≤ jumpDist x y := by
  have h1 : 0 ≤ |x - y| := abs_nonneg _
  have h2 : 0 ≤ if x = y then (0 : ℝ) else 1 := by split_ifs <;> norm_num
  exact add_nonneg h1 h2

private lemma jumpDist_self (x : ℝ) : jumpDist x x = 0 := by
  simp [jumpDist]

private lemma jumpDist_comm (x y : ℝ) : jumpDist x y = jumpDist y x := by
  simp only [jumpDist, abs_sub_comm]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma jumpDist_triangle (x y z : ℝ) : jumpDist x z ≤ jumpDist x y + jumpDist y z := by
  by_cases hxz : x = z
  · subst hxz
    rw [jumpDist_self]
    exact add_nonneg (jumpDist_nonneg _ _) (jumpDist_nonneg _ _)
  · have htri : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
    have hsplit : (if x = z then (0 : ℝ) else 1) ≤
        (if x = y then (0 : ℝ) else 1) + (if y = z then (0 : ℝ) else 1) := by
      simp only [hxz, ↓reduceIte]
      by_cases hxy : x = y
      · have hyz : y ≠ z := fun hyz ↦ hxz (hxy.trans hyz)
        simp only [hxy, hyz, ↓reduceIte]
        norm_num
      · have h0 : (0 : ℝ) ≤ if y = z then 0 else 1 := by split_ifs <;> norm_num
        simp only [hxy, ↓reduceIte]
        linarith
    simp only [jumpDist]
    linarith

private lemma eq_of_jumpDist_eq_zero (x y : ℝ) (h : jumpDist x y = 0) : x = y := by
  by_contra hne
  simp only [jumpDist, hne, ↓reduceIte] at h
  have hnonneg : 0 ≤ |x - y| := abs_nonneg _
  linarith

/-- Explicit `MetricSpace ℝ` inducing the standard Euclidean coarse structure while failing to
admit right `(1 / 2)`-ends on bounded-above open intervals (defined as a `def`, not a global
instance). -/
@[instance_reducible] noncomputable def jumpMetricReal : MetricSpace ℝ where
  dist := jumpDist
  dist_self := jumpDist_self
  dist_comm := jumpDist_comm
  dist_triangle := jumpDist_triangle
  eq_of_dist_eq_zero := eq_of_jumpDist_eq_zero _ _

/-- Distance formula for `jumpMetricReal`. -/
@[simp] theorem jumpMetricReal_dist (x y : ℝ) :
    @dist ℝ jumpMetricReal.toDist x y = |x - y| + if x = y then 0 else 1 :=
  id rfl

/-- `jumpMetricReal` induces the exact same bounded metric coarse structure on `ℝ` as the
standard Euclidean metric `Real.pseudoMetricSpace`. -/
theorem ofPseudoMetricSpace_jumpMetricReal_eq :
    @ofPseudoMetricSpace ℝ jumpMetricReal.toPseudoMetricSpace =
      @ofPseudoMetricSpace ℝ Real.pseudoMetricSpace := by
  ext E
  rw [@isControlled_ofPseudoMetricSpace_iff ℝ jumpMetricReal.toPseudoMetricSpace,
    @isControlled_ofPseudoMetricSpace_iff ℝ Real.pseudoMetricSpace]
  refine ⟨fun ⟨R, hR₀, hR⟩ ↦ ⟨R, hR₀, fun p hp ↦ ?_⟩,
    fun ⟨R, hR₀, hR⟩ ↦ ⟨R + 1, by linarith, fun p hp ↦ ?_⟩⟩
  · have hp' : |p.1 - p.2| + (if p.1 = p.2 then (0 : ℝ) else 1) ≤ R := hR p hp
    have hnonneg : 0 ≤ if p.1 = p.2 then (0 : ℝ) else (1 : ℝ) := by split_ifs <;> norm_num
    rw [Real.dist_eq]
    linarith
  · have hp' : |p.1 - p.2| ≤ R := by simpa [Real.dist_eq] using hR p hp
    have hle1 : (if p.1 = p.2 then (0 : ℝ) else (1 : ℝ)) ≤ 1 := by split_ifs <;> norm_num
    change |p.1 - p.2| + (if p.1 = p.2 then (0 : ℝ) else 1) ≤ R + 1
    linarith

/-- `(ℝ, jumpMetricReal)` is coarsely connected. -/
theorem isConnected_ofPseudoMetricSpace_jumpMetricReal :
    @IsConnected ℝ (@ofPseudoMetricSpace ℝ jumpMetricReal.toPseudoMetricSpace) := by
  rw [ofPseudoMetricSpace_jumpMetricReal_eq]
  exact isConnected_ofPseudoMetricSpace ℝ

/-- `(ℝ, jumpMetricReal)` is order-compatible with the standard linear order on `ℝ`. -/
theorem isOrderCompatible_ofPseudoMetricSpace_jumpMetricReal :
    @IsOrderCompatible ℝ (@ofPseudoMetricSpace ℝ jumpMetricReal.toPseudoMetricSpace) _ := by
  rw [ofPseudoMetricSpace_jumpMetricReal_eq]
  exact isOrderCompatible_ofPseudoMetricSpace_real

/-- Under `jumpMetricReal`, `(ℝ, ℰ_d, ≤)` is a connected linearly ordered metrizable coarse
space, `A = Set.Ioo 0 1` is nonempty, coarsely bounded, and bounded above, and
`E = {p | dist p.1 p.2 ≤ 1 / 2}` is controlled, yet `A` admits no right `E`-end. -/
theorem example4_counterexample_jumpMetricReal :
    let A : Set ℝ := Set.Ioo (0 : ℝ) 1
    let E : SetRel ℝ ℝ := {p : ℝ × ℝ | @dist ℝ jumpMetricReal.toDist p.1 p.2 ≤ 1 / 2}
    A.Nonempty ∧
      @IsBounded ℝ (@ofPseudoMetricSpace ℝ jumpMetricReal.toPseudoMetricSpace) A ∧
      BddAbove A ∧
      @IsControlled ℝ (@ofPseudoMetricSpace ℝ jumpMetricReal.toPseudoMetricSpace) E ∧
      ¬ ∃ a : ℝ, IsRightEnd E A a := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_, ⟨1, fun x hx ↦ hx.2.le⟩, ?_, ?_⟩
  · rw [ofPseudoMetricSpace_jumpMetricReal_eq, isBounded_ofPseudoMetricSpace_iff]
    exact Metric.isBounded_Ioo 0 1
  · exact (@isControlled_ofPseudoMetricSpace_iff ℝ jumpMetricReal.toPseudoMetricSpace).mpr
      ⟨1 / 2, by norm_num, fun _ hp ↦ hp⟩
  · rintro ⟨a, ha⟩
    obtain ⟨⟨ha0, ha1⟩, ha_end⟩ := isRightEnd_iff.mp ha
    let E : SetRel ℝ ℝ := {p : ℝ × ℝ | @dist ℝ jumpMetricReal.toDist p.1 p.2 ≤ 1 / 2}
    let x : ℝ := (a + 1) / 2
    have hxA : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    have hax : a < x := by dsimp [x]; linarith
    have hx_not_ball : x ∉ E.image {a} := by
      rw [mem_image_singleton_iff]
      change ¬ @dist ℝ jumpMetricReal.toDist a x ≤ 1 / 2
      rw [jumpMetricReal_dist, ite_eq_right_iff.mpr fun h ↦ False.elim (hax.ne h)]
      have hnonneg : 0 ≤ |a - x| := abs_nonneg _
      linarith
    exact (hax.trans (ha_end x hxA hx_not_ball)).false

/-- Step-metric distance on `Lex (ℕ × ℕ)` whose bounded metric coarse structure is connected and
order-compatible while obstructing right `E`-ends for every controlled entourage `E`. -/
@[expose] def stepDist (p q : Lex (ℕ × ℕ)) : ℝ :=
  if p = q then 0
  else if (ofLex p).1 = (ofLex q).1 then ((ofLex p).1 : ℝ) + 1
  else |((ofLex p).1 : ℝ) ^ 2 - ((ofLex q).1 : ℝ) ^ 2| +
    ((ofLex p).1 : ℝ) + ((ofLex q).1 : ℝ) + 1

private lemma stepDist_nonneg (p q : Lex (ℕ × ℕ)) : 0 ≤ stepDist p q := by
  simp only [stepDist]
  split_ifs <;> positivity

private lemma stepDist_self (p : Lex (ℕ × ℕ)) : stepDist p p = 0 := by
  simp [stepDist]

private lemma stepDist_comm (p q : Lex (ℕ × ℕ)) : stepDist p q = stepDist q p := by
  simp only [stepDist]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hqp : q ≠ p := Ne.symm hpq
    by_cases h1 : (ofLex p).1 = (ofLex q).1
    · simp [hpq, hqp, h1]
    · simp only [hpq, ↓reduceIte, h1, hqp, Ne.symm h1, abs_sub_comm]
      ring

private lemma stepDist_triangle (p q r : Lex (ℕ × ℕ)) :
    stepDist p r ≤ stepDist p q + stepDist q r := by
  by_cases hpr : p = r
  · subst hpr; rw [stepDist_self]; exact add_nonneg (stepDist_nonneg _ _) (stepDist_nonneg _ _)
  by_cases hpq : p = q
  · subst hpq; rw [stepDist_self, zero_add]
  by_cases hqr : q = r
  · subst hqr; rw [stepDist_self, add_zero]
  set a : ℝ := ((ofLex p).1 : ℝ)
  set b : ℝ := ((ofLex q).1 : ℝ)
  set c : ℝ := ((ofLex r).1 : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  by_cases hac : (ofLex p).1 = (ofLex r).1
  · have hpr_val : stepDist p r = a + 1 := by simp [stepDist, hpr, hac, a]
    rw [hpr_val]
    by_cases hab : (ofLex p).1 = (ofLex q).1
    · have hbc : (ofLex q).1 = (ofLex r).1 := hab.symm.trans hac
      have hpq_val : stepDist p q = a + 1 := by simp [stepDist, hpq, hab, a]
      have hqr_val : stepDist q r = b + 1 := by simp [stepDist, hqr, hbc, b]
      linarith
    · have hbc : (ofLex q).1 ≠ (ofLex r).1 := fun h ↦ hab (hac.trans h.symm)
      have hpq_val : stepDist p q = |a ^ 2 - b ^ 2| + a + b + 1 := by
        simp [stepDist, hpq, hab, a, b]
      have hqr_val : stepDist q r = |b ^ 2 - c ^ 2| + b + c + 1 := by
        simp [stepDist, hqr, hbc, b, c]
      have h1 : 0 ≤ |a ^ 2 - b ^ 2| := abs_nonneg _
      have h2 : 0 ≤ |b ^ 2 - c ^ 2| := abs_nonneg _
      linarith
  · have hpr_val : stepDist p r = |a ^ 2 - c ^ 2| + a + c + 1 := by
      simp [stepDist, hpr, hac, a, c]
    rw [hpr_val]
    by_cases hab : (ofLex p).1 = (ofLex q).1
    · have hbc : (ofLex q).1 ≠ (ofLex r).1 := fun h ↦ hac (hab.trans h)
      have hpq_val : stepDist p q = a + 1 := by simp [stepDist, hpq, hab, a]
      have hqr_val : stepDist q r = |b ^ 2 - c ^ 2| + b + c + 1 := by
        simp [stepDist, hqr, hbc, b, c]
      have hab_r : a = b := by simp [a, b, hab]
      rw [hpq_val, hqr_val, hab_r]
      linarith
    · by_cases hbc : (ofLex q).1 = (ofLex r).1
      · have hpq_val : stepDist p q = |a ^ 2 - b ^ 2| + a + b + 1 := by
          simp [stepDist, hpq, hab, a, b]
        have hqr_val : stepDist q r = b + 1 := by simp [stepDist, hqr, hbc, b]
        have hbc_r : b = c := by simp [b, c, hbc]
        rw [hpq_val, hqr_val, hbc_r]
        linarith
      · have hpq_val : stepDist p q = |a ^ 2 - b ^ 2| + a + b + 1 := by
          simp [stepDist, hpq, hab, a, b]
        have hqr_val : stepDist q r = |b ^ 2 - c ^ 2| + b + c + 1 := by
          simp [stepDist, hqr, hbc, b, c]
        have htri : |a ^ 2 - c ^ 2| ≤ |a ^ 2 - b ^ 2| + |b ^ 2 - c ^ 2| :=
          abs_sub_le (a ^ 2) (b ^ 2) (c ^ 2)
        linarith

private lemma eq_of_stepDist_eq_zero (p q : Lex (ℕ × ℕ)) (h : stepDist p q = 0) : p = q := by
  by_contra hne
  simp only [stepDist, hne, ↓reduceIte] at h
  split_ifs at h with h1
  · have : (0 : ℝ) ≤ ((ofLex p).1 : ℝ) := Nat.cast_nonneg _
    linarith
  · have h0 : 0 ≤ |((ofLex p).1 : ℝ) ^ 2 - ((ofLex q).1 : ℝ) ^ 2| := abs_nonneg _
    have h1' : (0 : ℝ) ≤ ((ofLex p).1 : ℝ) := Nat.cast_nonneg _
    have h2' : (0 : ℝ) ≤ ((ofLex q).1 : ℝ) := Nat.cast_nonneg _
    linarith

/-- Explicit `MetricSpace (Lex (ℕ × ℕ))` whose bounded metric coarse structure is connected and
order-compatible while obstructing right ends at every controlled scale (defined as a `def`, not a
global instance). -/
@[instance_reducible] def stepMetricNatProd : MetricSpace (Lex (ℕ × ℕ)) where
  dist := stepDist
  dist_self := stepDist_self
  dist_comm := stepDist_comm
  dist_triangle := stepDist_triangle
  eq_of_dist_eq_zero := eq_of_stepDist_eq_zero _ _

/-- Distance formula for `stepMetricNatProd`. -/
@[simp] theorem stepMetricNatProd_dist (p q : Lex (ℕ × ℕ)) :
    @dist (Lex (ℕ × ℕ)) stepMetricNatProd.toDist p q = stepDist p q :=
  id rfl

/-- `(Lex (ℕ × ℕ), stepMetricNatProd)` is coarsely connected. -/
theorem isConnected_ofPseudoMetricSpace_stepMetricNatProd :
    @IsConnected (Lex (ℕ × ℕ)) (@ofPseudoMetricSpace _ stepMetricNatProd.toPseudoMetricSpace) :=
  @isConnected_ofPseudoMetricSpace (Lex (ℕ × ℕ)) stepMetricNatProd.toPseudoMetricSpace

/-- `(Lex (ℕ × ℕ), stepMetricNatProd)` is order-compatible with the lexicographical linear order
on `Lex (ℕ × ℕ)`. -/
theorem isOrderCompatible_ofPseudoMetricSpace_stepMetricNatProd :
    @IsOrderCompatible (Lex (ℕ × ℕ))
      (@ofPseudoMetricSpace _ stepMetricNatProd.toPseudoMetricSpace) _ := by
  let _ : CoarseSpace (Lex (ℕ × ℕ)) :=
    @ofPseudoMetricSpace (Lex (ℕ × ℕ)) stepMetricNatProd.toPseudoMetricSpace
  rw [isOrderCompatible_iff_left, isOrderCompatibleLeft_def]
  intro E hE
  obtain ⟨R, hR₀, hR⟩ :=
    (@isControlled_ofPseudoMetricSpace_iff _ stepMetricNatProd.toPseudoMetricSpace E).mp hE
  refine ⟨{p | @dist (Lex (ℕ × ℕ)) stepMetricNatProd.toDist p.1 p.2 ≤ R},
    (@isControlled_ofPseudoMetricSpace_iff _ stepMetricNatProd.toPseudoMetricSpace _).mpr
      ⟨R, hR₀, fun _ hp ↦ hp⟩,
    fun x y hxy hyF x' hx' ↦ ?_⟩
  rw [mem_image_singleton_iff] at hyF hx'
  have hxyR : R < stepDist x y := not_le.mp hyF
  have hxx'R : stepDist x x' ≤ R := hR (x, x') hx'
  by_cases hxx' : x' = x
  · exact hxx'.symm ▸ hxy
  have hle_fst : (ofLex x).1 ≤ (ofLex y).1 :=
    (Prod.Lex.lt_iff.mp hxy).elim le_of_lt (fun h ↦ h.1.le)
  have hne_xy_fst : (ofLex x).1 ≠ (ofLex y).1 := by
    intro heq
    have hdist_xy : stepDist x y = ((ofLex x).1 : ℝ) + 1 := by simp [stepDist, hxy.ne, heq]
    by_cases h1 : (ofLex x).1 = (ofLex x').1
    · have hdist_xx' : stepDist x x' = ((ofLex x).1 : ℝ) + 1 := by
        simp [stepDist, Ne.symm hxx', h1]
      linarith
    · have hdist_xx' : stepDist x x' =
          |((ofLex x).1 : ℝ) ^ 2 - ((ofLex x').1 : ℝ) ^ 2| +
            ((ofLex x).1 : ℝ) + ((ofLex x').1 : ℝ) + 1 := by
        simp [stepDist, Ne.symm hxx', h1]
      have h0 : 0 ≤ |((ofLex x).1 : ℝ) ^ 2 - ((ofLex x').1 : ℝ) ^ 2| := abs_nonneg _
      have h2 : (0 : ℝ) ≤ ((ofLex x').1 : ℝ) := Nat.cast_nonneg _
      linarith
  have hlt_xy_fst : (ofLex x).1 < (ofLex y).1 := lt_of_le_of_ne hle_fst hne_xy_fst
  by_cases h1 : (ofLex x).1 = (ofLex x').1
  · exact Prod.Lex.lt_iff.mpr (Or.inl (h1 ▸ hlt_xy_fst))
  · by_contra! hyx'
    have hle_y_x' : (ofLex y).1 ≤ (ofLex x').1 := by
      rcases eq_or_lt_of_le hyx' with rfl | hlt
      · exact le_rfl
      · exact (Prod.Lex.lt_iff.mp hlt).elim le_of_lt (fun h ↦ h.1.le)
    have hlt_x_x' : (ofLex x).1 < (ofLex x').1 := hlt_xy_fst.trans_le hle_y_x'
    have hxy_r : ((ofLex x).1 : ℝ) < ((ofLex y).1 : ℝ) := Nat.cast_lt.mpr hlt_xy_fst
    have hyx'_r : ((ofLex y).1 : ℝ) ≤ ((ofLex x').1 : ℝ) := Nat.cast_le.mpr hle_y_x'
    have hxx'_r : ((ofLex x).1 : ℝ) < ((ofLex x').1 : ℝ) := Nat.cast_lt.mpr hlt_x_x'
    have hdist_xy : stepDist x y =
        ((ofLex y).1 : ℝ) ^ 2 - ((ofLex x).1 : ℝ) ^ 2 +
          ((ofLex x).1 : ℝ) + ((ofLex y).1 : ℝ) + 1 := by
      have hsq : ((ofLex x).1 : ℝ) ^ 2 ≤ ((ofLex y).1 : ℝ) ^ 2 := by nlinarith
      simp only [stepDist, hxy.ne, ↓reduceIte, hne_xy_fst]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsq)]
    have hdist_xx' : stepDist x x' =
        ((ofLex x').1 : ℝ) ^ 2 - ((ofLex x).1 : ℝ) ^ 2 +
          ((ofLex x).1 : ℝ) + ((ofLex x').1 : ℝ) + 1 := by
      have hsq : ((ofLex x).1 : ℝ) ^ 2 ≤ ((ofLex x').1 : ℝ) ^ 2 := by nlinarith
      simp only [stepDist, Ne.symm hxx', ↓reduceIte, h1]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsq)]
    have hsq_mono : ((ofLex y).1 : ℝ) ^ 2 ≤ ((ofLex x').1 : ℝ) ^ 2 := by nlinarith
    linarith

/-- On `(Lex (ℕ × ℕ), stepMetricNatProd)`, for every controlled entourage `E` of the metric
coarse structure, there exists `n : ℕ` such that the fiber `A = {p | (ofLex p).1 = n}` is
nonempty, bounded above, and coarsely bounded, yet admits no right `E`-end. -/
theorem example4_counterexample_stepMetricNatProd
    {E : SetRel (Lex (ℕ × ℕ)) (Lex (ℕ × ℕ))}
    (hE : @IsControlled (Lex (ℕ × ℕ))
      (@ofPseudoMetricSpace _ stepMetricNatProd.toPseudoMetricSpace) E) :
    ∃ n : ℕ, let A : Set (Lex (ℕ × ℕ)) := {p | (ofLex p).1 = n}
      A.Nonempty ∧ BddAbove A ∧
        @IsBounded (Lex (ℕ × ℕ))
          (@ofPseudoMetricSpace _ stepMetricNatProd.toPseudoMetricSpace) A ∧
        ¬ ∃ a : Lex (ℕ × ℕ), IsRightEnd E A a := by
  obtain ⟨R, _, hR⟩ :=
    (@isControlled_ofPseudoMetricSpace_iff _ stepMetricNatProd.toPseudoMetricSpace E).mp hE
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, ⟨toLex (n, 0), rfl⟩, ⟨toLex (n + 1, 0), fun p hp ↦ ?_⟩, ?_, ?_⟩
  · exact (Prod.Lex.lt_iff.mpr (Or.inl (by change (ofLex p).1 < n + 1; rw [hp]; omega))).le
  · rw [@isBounded_ofPseudoMetricSpace_iff _ stepMetricNatProd.toPseudoMetricSpace]
    refine (@Metric.isBounded_iff _ stepMetricNatProd.toPseudoMetricSpace _).mpr
      ⟨(n : ℝ) + 1, fun p hp q hq ↦ ?_⟩
    change stepDist p q ≤ (n : ℝ) + 1
    by_cases hpq : p = q
    · subst hpq; rw [stepDist_self]; positivity
    · have hpq1 : (ofLex p).1 = (ofLex q).1 := hp.trans hq.symm
      simp only [stepDist, hpq, ↓reduceIte, hpq1]
      have hq' : (ofLex q).1 = n := hq
      rw [hq']
  · rintro ⟨a, ha⟩
    obtain ⟨haA, ha_end⟩ := isRightEnd_iff.mp ha
    let x : Lex (ℕ × ℕ) := toLex (n, (ofLex a).2 + 1)
    have hxA : x ∈ {p : Lex (ℕ × ℕ) | (ofLex p).1 = n} := rfl
    have hx_val : (ofLex x).1 = n := rfl
    have hax : a < x := Prod.Lex.lt_iff.mpr (Or.inr ⟨haA, Nat.lt_succ_self _⟩)
    have hx_not_ball : x ∉ E.image {a} := by
      intro hxE
      have hdist_le : stepDist a x ≤ R := hR (a, x) (mem_image_singleton_iff.mp hxE)
      have ha_fst : (ofLex a).1 = (ofLex x).1 := haA.trans hx_val.symm
      have hdist_eq : stepDist a x = (n : ℝ) + 1 := by
        simp only [stepDist, hax.ne, ↓reduceIte, ha_fst, hx_val]
      linarith
    exact (hax.trans (ha_end x hxA hx_not_ball)).false

end MetricEndCounterexamples

end Papers.arxiv_2110_01377

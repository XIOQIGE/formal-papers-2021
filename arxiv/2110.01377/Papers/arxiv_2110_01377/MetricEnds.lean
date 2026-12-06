module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Linearly ordered coarse
   spaces", arXiv:2110.01377 (v1), https://arxiv.org/abs/2110.01377. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.Instances.Rat
public import Papers.arxiv_2110_01377.Selectors

/-!
# Linearly Ordered Coarse Spaces: Metric Ends, Selectors, and Counterexamples

This module formalizes, under standard Lean axioms, generalized and repaired forms of Example 4
and the Section 4 metric coarse selector corollary for right-bounded nonempty subsets, together
with genuine-carrier counterexamples to both the unguarded Example 4 claim and the unguarded
metric selector corollary from Section 4 of Igor Protasov, *Linearly ordered coarse spaces*
(`arXiv:2110.01377v1`).

Given a linearly ordered metric space `X`, we define the family `rightBoundedFamily X` of nonempty
bounded-above subsets in `Hyperballean X`, and prove:

1. **General order-compatible metric selector**: whenever `ofPseudoMetricSpace X` is
   order-compatible and every closed order interval `Set.Icc a b` can be covered by finitely many
   open `r`-balls for a uniform radius `r > 0` (in particular, whenever every `Set.Icc a b` is
   `TotallyBounded`), `rightBoundedFamily X` admits a coarse selector
   (`hasSelector_rightBoundedFamily_of_isOrderCompatible_of_exists_finset_cover`,
   `hasSelector_rightBoundedFamily_of_isOrderCompatible_of_totallyBounded_Icc`).
2. **Order-monotone metrics (generalized Example 4)**: under `IsOrderMonotoneMetric X` and
   `∀ a b : X, TotallyBounded (Set.Icc a b)`, `ofPseudoMetricSpace X` is order-compatible and
   every `A ∈ rightBoundedFamily X` admits a right `ε`-end for every `ε > 0`
   (`exists_isRightEnd_of_isOrderMonotoneMetric`). We show `IsOrderAdditiveMetric X` implies both
   hypotheses (`IsOrderAdditiveMetric.isOrderMonotoneMetric`,
   `totallyBounded_Icc_of_isOrderAdditiveMetric`), preserve all order-additive results (including
   instantiations on `S : Set ℝ`, `ℝ`, `ℤ`, and `ℚ`), and exhibit `sqrtMetricReal` (`Real.sqrt
   |x - y|`) as a non-order-additive metric satisfying the generalized theorems.
3. **Counterexamples to the unguarded claims**: `jumpMetricReal` on `ℝ` and `stepMetricNatProd` on
   `Lex (ℕ × ℕ)` refute the unguarded right `ε`-end claim of Example 4 (while `jumpMetricReal`
   still admits a selector on `rightBoundedFamily ℝ`), and `boundedFiberMetricNatInt` on
   `Lex (ℕ × ℤ)` provides a connected, order-compatible metrizable linearly ordered coarse space in
   which `rightBoundedFamily` admits no coarse selector at all
   (`not_hasSelector_rightBoundedFamily_boundedFiberMetricNatInt`).

## Main declarations

- `rightBoundedFamily`, `exists_isRightEnd_of_isOrderCompatible_of_finset_cover`,
  `hasSelector_rightBoundedFamily_of_isOrderCompatible_of_exists_finset_cover`,
  `hasSelector_rightBoundedFamily_of_isOrderCompatible_of_totallyBounded_Icc`.
- `IsOrderMonotoneMetric`, `isOrderCompatible_of_isOrderMonotoneMetric`,
  `exists_isRightEnd_of_isOrderMonotoneMetric`,
  `hasSelector_rightBoundedFamily_of_isOrderMonotoneMetric`.
- `IsOrderAdditiveMetric`, `isOrderCompatible_of_isOrderAdditiveMetric`,
  `totallyBounded_Icc_of_isOrderAdditiveMetric`, `exists_isRightEnd_of_isOrderAdditiveMetric`,
  `hasSelector_rightBoundedFamily_of_isOrderAdditiveMetric`.
- `sqrtMetricReal`, `not_isOrderAdditiveMetric_sqrtMetricReal`, `exists_isRightEnd_sqrtMetricReal`,
  `hasSelector_rightBoundedFamily_sqrtMetricReal`.
- `isOrderAdditiveMetric_subtype_real`, `isOrderAdditiveMetric_real`,
  `isOrderAdditiveMetric_int`, `isOrderAdditiveMetric_rat`, `exists_isRightEnd_subtype_real`,
  `hasSelector_rightBoundedFamily_subtype_real`, `hasSelector_rightBoundedFamily_real`,
  `hasSelector_rightBoundedFamily_int`, `hasSelector_rightBoundedFamily_rat`.
- `jumpMetricReal`, `ofPseudoMetricSpace_jumpMetricReal_eq`,
  `example4_counterexample_jumpMetricReal`, `hasSelector_rightBoundedFamily_jumpMetricReal`,
  `stepMetricNatProd`, `isOrderCompatible_ofPseudoMetricSpace_stepMetricNatProd`,
  `example4_counterexample_stepMetricNatProd`, `boundedFiberMetricNatInt`,
  `isConnected_ofPseudoMetricSpace_boundedFiberMetricNatInt`,
  `isOrderCompatible_ofPseudoMetricSpace_boundedFiberMetricNatInt`,
  `not_hasSelector_rightBoundedFamily_boundedFiberMetricNatInt`.

## Source correspondence

- Section 4, Example 4 repaired and metric selector corollary (`arXiv:2110.01377v1`, `main.tex`,
  lines 52, 404–411, 444): `rightBoundedFamily`,
  `hasSelector_rightBoundedFamily_of_isOrderCompatible_of_exists_finset_cover`,
  `hasSelector_rightBoundedFamily_of_isOrderCompatible_of_totallyBounded_Icc`,
  `IsOrderMonotoneMetric`, `exists_isRightEnd_of_isOrderMonotoneMetric`,
  `hasSelector_rightBoundedFamily_of_isOrderMonotoneMetric`, `IsOrderAdditiveMetric`,
  `exists_isRightEnd_of_isOrderAdditiveMetric`,
  `hasSelector_rightBoundedFamily_of_isOrderAdditiveMetric`, `exists_isRightEnd_subtype_real`,
  `hasSelector_rightBoundedFamily_subtype_real`, `hasSelector_rightBoundedFamily_real`,
  `hasSelector_rightBoundedFamily_int`, `hasSelector_rightBoundedFamily_rat`.

## Formalization Notes

- Section 4, Example 4 (`arXiv:2110.01377v1`, `main.tex`, lines 404–411) claims that for every
  linearly ordered coarse space `(X, ℰ, ≤)` metrizable by a metric `d` and every `ε > 0`, every
  nonempty right-bounded subset `A ⊆ X` admits a right `ε`-end, and the Section 4 selector
  corollary (`main.tex`, lines 52, 444) deduces that `rightBoundedFamily X` admits a coarse
  selector in every metrizable linearly ordered coarse space. Both unguarded statements are false
  in full generality:
  1. `jumpMetricReal` defines a metric on `ℝ` inducing `ofPseudoMetricSpace ℝ` for which
     `Set.Ioo 0 1` has no right `(1 / 2)`-end (`example4_counterexample_jumpMetricReal`), even
     though `rightBoundedFamily ℝ` still admits a selector
     (`hasSelector_rightBoundedFamily_jumpMetricReal`); `stepMetricNatProd` on `Lex (ℕ × ℕ)` gives
     a connected, order-compatible metric coarse space in which for every controlled entourage `E`
     some bounded-above coarsely bounded fiber has no right `E`-end
     (`example4_counterexample_stepMetricNatProd`).
  2. `boundedFiberMetricNatInt` on `Lex (ℕ × ℤ)` (with fiber metric `min(|i - j|, n + 1)`) gives
     a connected, order-compatible metrizable linearly ordered coarse space in which
     `rightBoundedFamily` admits no coarse selector at all
     (`not_hasSelector_rightBoundedFamily_boundedFiberMetricNatInt`).
  3. Positively, `IsOrderCompatible` together with uniform finite ball covers of closed intervals
     (in particular `TotallyBounded (Set.Icc a b)`) suffices for the Section 4 selector corollary,
     and `IsOrderMonotoneMetric` with `TotallyBounded (Set.Icc a b)` suffices for Example 4 at all
     `ε > 0`; both strictly generalize `IsOrderAdditiveMetric` (witnessed by `sqrtMetricReal`).
-/

public section

namespace Papers.arxiv_2110_01377

open CoarseSpace Set
open scoped SetRel

private lemma mem_image_singleton_iff {X : Type*} {E : SetRel X X} {x y : X} :
    y ∈ E.image {x} ↔ (x, y) ∈ E := by
  simp [SetRel.mem_image]

/-! ### 1. Right-Bounded Families, Interval Total Boundedness, and Order-Monotone Metrics -/

section OrderCompatibleMetricSelectors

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

/-- In any order-compatible linearly ordered metric space in which every closed order interval can
be covered by finitely many balls of a fixed radius `r > 0`, there is a single scale `R > 0` such
that every right-bounded nonempty subset admits a right `R`-end. -/
theorem exists_isRightEnd_of_isOrderCompatible_of_finset_cover {X : Type*} [MetricSpace X]
    [LinearOrder X] (hcompat : @IsOrderCompatible X (ofPseudoMetricSpace X) _)
    {r : ℝ} (hr : 0 < r)
    (hcover : ∀ a b : X, ∃ t : Finset X, Set.Icc a b ⊆ ⋃ y ∈ t, Metric.ball y r) :
    ∃ R : ℝ, 0 < R ∧ ∀ {A : Hyperballean X}, A ∈ rightBoundedFamily X →
      ∃ a : X, IsRightEnd {p : X × X | dist p.1 p.2 ≤ R} (A : Set X) a := by
  let _ : CoarseSpace X := ofPseudoMetricSpace X
  have hcompatL : IsOrderCompatibleLeft X := (isOrderCompatible_iff_left X).mp hcompat
  have hE : IsControlled {p : X × X | dist p.1 p.2 ≤ 2 * r} :=
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨2 * r, by linarith, fun _ hp ↦ hp⟩
  obtain ⟨F, hF, hF_ord⟩ := (isOrderCompatibleLeft_def X).mp hcompatL hE
  obtain ⟨R₀, _, hR₀⟩ := isControlled_ofPseudoMetricSpace_iff.mp hF
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1), fun {A} hA ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hstep : ∀ a : A, ∃ b : A, a.1 < b.1 ∧ max R₀ 1 < dist a.1 b.1 := by
    intro a
    have hnot_end :
        ¬ IsRightEnd {p : X × X | dist p.1 p.2 ≤ max R₀ 1} (A : Set X) a.1 := hno a.1
    rw [isRightEnd_iff, not_and] at hnot_end
    have hnot_all := hnot_end a.2
    push Not at hnot_all
    obtain ⟨x, hxA, hx_not, hax⟩ := hnot_all
    have hdist : max R₀ 1 < dist a.1 x := by
      simpa only [mem_image_singleton_iff, mem_ofPred_eq, not_le] using hx_not
    have hne : a.1 ≠ x := fun heq ↦ by
      rw [heq, dist_self] at hdist
      linarith [le_max_right R₀ 1]
    exact ⟨⟨x, hxA⟩, lt_of_le_of_ne hax hne, hdist⟩
  let next : A → A := fun a ↦ (hstep a).choose
  have hnext_lt : ∀ a : A, a.1 < (next a).1 := fun a ↦ (hstep a).choose_spec.1
  have hnext_dist : ∀ a : A, max R₀ 1 < dist a.1 (next a).1 := fun a ↦ (hstep a).choose_spec.2
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  let f : ℕ → A := Nat.rec ⟨a₀, ha₀⟩ (fun _ a ↦ next a)
  have hf_lt : ∀ {m n : ℕ}, m < n → (f m).1 < (f n).1 := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact (ih hlt).trans (hnext_lt (f n))
      · exact hnext_lt (f m)
  have hf_sep : ∀ {m n : ℕ}, m < n → 2 * r < dist (f m).1 (f n).1 := by
    intro m n hmn
    have hm1_le : (f (m + 1)).1 ≤ (f n).1 := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmn) with heq | hlt
      · exact heq ▸ le_rfl
      · exact (hf_lt hlt).le
    have hnotF : (f (m + 1)).1 ∉ F.image {(f m).1} := by
      intro hmem
      have hle : dist (f m).1 (f (m + 1)).1 ≤ R₀ := hR₀ _ (mem_image_singleton_iff.mp hmem)
      linarith [hnext_dist (f m), le_max_left R₀ 1]
    by_contra! hle_dist
    have hlt_ord := hF_ord (hnext_lt (f m)) hnotF (mem_image_singleton_iff.mpr hle_dist)
    exact (lt_irrefl _ (hlt_ord.trans_le hm1_le))
  obtain ⟨u, hu⟩ := mem_rightBoundedFamily_iff.mp hA
  obtain ⟨t, ht⟩ := hcover (f 0).1 u
  have hmem_Icc : ∀ n : ℕ, (f n).1 ∈ Set.Icc (f 0).1 u := fun n ↦
    ⟨by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact le_rfl
      · exact (hf_lt hpos).le,
      hu (f n).2⟩
  have hmem_ball : ∀ n : ℕ, ∃ y : t, (f n).1 ∈ Metric.ball y.1 r := by
    intro n
    obtain ⟨y, hy, hball⟩ := Set.mem_iUnion₂.mp (ht (hmem_Icc n))
    exact ⟨⟨y, hy⟩, hball⟩
  let pick : ℕ → t := fun n ↦ (hmem_ball n).choose
  obtain ⟨m, n, hne, hpick⟩ := Finite.exists_ne_map_eq_of_infinite pick
  have hdist_mn : dist (f m).1 (f n).1 < 2 * r := by
    have hm_ball : dist (f m).1 (pick m).1 < r := (hmem_ball m).choose_spec
    have hn_ball : dist (f n).1 (pick n).1 < r := (hmem_ball n).choose_spec
    rw [hpick] at hm_ball
    calc
      dist (f m).1 (f n).1 ≤ dist (f m).1 (pick n).1 + dist (pick n).1 (f n).1 :=
        dist_triangle _ _ _
      _ = dist (f m).1 (pick n).1 + dist (f n).1 (pick n).1 := by rw [dist_comm (pick n).1]
      _ < r + r := add_lt_add hm_ball hn_ball
      _ = 2 * r := by ring
  rcases Nat.lt_or_gt_of_ne hne with hmn | hnm
  · linarith [hf_sep hmn]
  · rw [dist_comm] at hdist_mn
    linarith [hf_sep hnm]

/-- In any order-compatible linearly ordered metric space in which every closed order interval can
be covered by finitely many balls of a fixed uniform radius `r > 0`, `rightBoundedFamily X` admits
a coarse selector in `ofPseudoMetricSpace X`. -/
theorem hasSelector_rightBoundedFamily_of_isOrderCompatible_of_exists_finset_cover
    {X : Type*} [MetricSpace X] [LinearOrder X]
    (hcompat : @IsOrderCompatible X (ofPseudoMetricSpace X) _)
    (hcover : ∃ r : ℝ, 0 < r ∧ ∀ a b : X, ∃ t : Finset X,
      Set.Icc a b ⊆ ⋃ y ∈ t, Metric.ball y r) :
    @HasSelector X (ofPseudoMetricSpace X) (rightBoundedFamily X) := by
  let _ : CoarseSpace X := ofPseudoMetricSpace X
  let _ : IsOrderCompatible X := hcompat
  obtain ⟨r, hr, hcov⟩ := hcover
  obtain ⟨R, hR₀, hEnd⟩ :=
    exists_isRightEnd_of_isOrderCompatible_of_finset_cover hcompat hr hcov
  have hER : IsControlled {p : X × X | dist p.1 p.2 ≤ R} :=
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀.le, fun _ hp ↦ hp⟩
  exact hasSelector_of_forall_exists_isRightEnd hER (fun _ hA ↦ hEnd hA)

/-- In any order-compatible linearly ordered metric space whose closed order intervals are all
totally bounded, `rightBoundedFamily X` admits a coarse selector in `ofPseudoMetricSpace X`. -/
theorem hasSelector_rightBoundedFamily_of_isOrderCompatible_of_totallyBounded_Icc
    {X : Type*} [MetricSpace X] [LinearOrder X]
    (hcompat : @IsOrderCompatible X (ofPseudoMetricSpace X) _)
    (htb : ∀ a b : X, TotallyBounded (Set.Icc a b)) :
    @HasSelector X (ofPseudoMetricSpace X) (rightBoundedFamily X) := by
  refine hasSelector_rightBoundedFamily_of_isOrderCompatible_of_exists_finset_cover hcompat
    ⟨1, zero_lt_one, fun a b ↦ ?_⟩
  obtain ⟨t, ht_fin, ht_sub⟩ := Metric.totallyBounded_iff.mp (htb a b) 1 zero_lt_one
  refine ⟨ht_fin.toFinset, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_sub hx)
  exact Set.mem_iUnion₂.mpr ⟨y, ht_fin.mem_toFinset.mpr hy, hy_ball⟩

/-- A metric on a linearly ordered space `X` is **order-monotone** if `dist x y ≤ dist x z` and
`dist y z ≤ dist x z` whenever `x ≤ y ≤ z`. -/
def IsOrderMonotoneMetric (X : Type*) [MetricSpace X] [LinearOrder X] : Prop :=
  ∀ x y z : X, x ≤ y → y ≤ z → dist x y ≤ dist x z ∧ dist y z ≤ dist x z

/-- Definitional unfolding of `IsOrderMonotoneMetric`. -/
theorem isOrderMonotoneMetric_def (X : Type*) [MetricSpace X] [LinearOrder X] :
    IsOrderMonotoneMetric X ↔
      ∀ x y z : X, x ≤ y → y ≤ z → dist x y ≤ dist x z ∧ dist y z ≤ dist x z :=
  .rfl

/-- Characterization of `IsOrderMonotoneMetric`. -/
@[simp] theorem isOrderMonotoneMetric_iff (X : Type*) [MetricSpace X] [LinearOrder X] :
    IsOrderMonotoneMetric X ↔
      ∀ x y z : X, x ≤ y → y ≤ z → dist x y ≤ dist x z ∧ dist y z ≤ dist x z :=
  .rfl

/-- Every order-monotone metric induces an order-compatible bounded metric coarse structure. -/
theorem isOrderCompatible_of_isOrderMonotoneMetric {X : Type*} [MetricSpace X] [LinearOrder X]
    (h : IsOrderMonotoneMetric X) : @IsOrderCompatible X (ofPseudoMetricSpace X) _ := by
  let _ : CoarseSpace X := ofPseudoMetricSpace X
  rw [isOrderCompatible_iff_left, isOrderCompatibleLeft_def]
  intro E hE
  obtain ⟨R, hR₀, hR⟩ := isControlled_ofPseudoMetricSpace_iff.mp hE
  refine ⟨{p : X × X | dist p.1 p.2 ≤ R},
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun _ hp ↦ hp⟩,
    fun x y hxy hyF x' hx' ↦ ?_⟩
  rw [mem_image_singleton_iff] at hyF hx'
  by_contra! hyx'
  have hle : dist x y ≤ dist x x' := (h x y x' hxy.le hyx').1
  have hxx' : dist x x' ≤ R := hR (x, x') hx'
  exact hyF (hle.trans hxx')

/-- In any linearly ordered metric space with an order-monotone metric whose closed order intervals
are totally bounded, every right-bounded nonempty subset admits a right `ε`-end for every
`ε > 0`. -/
theorem exists_isRightEnd_of_isOrderMonotoneMetric {X : Type*} [MetricSpace X] [LinearOrder X]
    (h : IsOrderMonotoneMetric X) (htb : ∀ a b : X, TotallyBounded (Set.Icc a b))
    {ε : ℝ} (hε : 0 < ε) {A : Hyperballean X} (hA : A ∈ rightBoundedFamily X) :
    ∃ a : X, IsRightEnd {p : X × X | dist p.1 p.2 ≤ ε} (A : Set X) a := by
  by_contra hno
  push Not at hno
  have hstep : ∀ a : A, ∃ b : A, a.1 < b.1 ∧ ε < dist a.1 b.1 := by
    intro a
    have hnot_end : ¬ IsRightEnd {p : X × X | dist p.1 p.2 ≤ ε} (A : Set X) a.1 := hno a.1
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
  have hf_lt : ∀ {m n : ℕ}, m < n → (f m).1 < (f n).1 := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact (ih hlt).trans (hnext_lt (f n))
      · exact hnext_lt (f m)
  have hf_sep : ∀ {m n : ℕ}, m < n → ε < dist (f m).1 (f n).1 := by
    intro m n hmn
    have hm1_le : (f (m + 1)).1 ≤ (f n).1 := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmn) with heq | hlt
      · exact heq ▸ le_rfl
      · exact (hf_lt hlt).le
    have hle := (h (f m).1 (f (m + 1)).1 (f n).1 (hnext_lt (f m)).le hm1_le).1
    exact lt_of_lt_of_le (hnext_dist (f m)) hle
  obtain ⟨u, hu⟩ := mem_rightBoundedFamily_iff.mp hA
  obtain ⟨t, ht_fin, ht⟩ := Metric.totallyBounded_iff.mp (htb (f 0).1 u) (ε / 2) (half_pos hε)
  have hmem_Icc : ∀ n : ℕ, (f n).1 ∈ Set.Icc (f 0).1 u := fun n ↦
    ⟨by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact le_rfl
      · exact (hf_lt hpos).le,
      hu (f n).2⟩
  have hmem_ball : ∀ n : ℕ, ∃ y : t, (f n).1 ∈ Metric.ball y.1 (ε / 2) := by
    intro n
    obtain ⟨y, hy, hball⟩ := Set.mem_iUnion₂.mp (ht (hmem_Icc n))
    exact ⟨⟨y, hy⟩, hball⟩
  let pick : ℕ → t := fun n ↦ (hmem_ball n).choose
  have : Finite t := ht_fin
  obtain ⟨m, n, hne, hpick⟩ := Finite.exists_ne_map_eq_of_infinite pick
  have hdist_mn : dist (f m).1 (f n).1 < ε := by
    have hm_ball : dist (f m).1 (pick m).1 < ε / 2 := (hmem_ball m).choose_spec
    have hn_ball : dist (f n).1 (pick n).1 < ε / 2 := (hmem_ball n).choose_spec
    rw [hpick] at hm_ball
    calc
      dist (f m).1 (f n).1 ≤ dist (f m).1 (pick n).1 + dist (pick n).1 (f n).1 :=
        dist_triangle _ _ _
      _ = dist (f m).1 (pick n).1 + dist (f n).1 (pick n).1 := by rw [dist_comm (pick n).1]
      _ < ε / 2 + ε / 2 := add_lt_add hm_ball hn_ball
      _ = ε := add_halves ε
  rcases Nat.lt_or_gt_of_ne hne with hmn | hnm
  · linarith [hf_sep hmn]
  · rw [dist_comm] at hdist_mn
    linarith [hf_sep hnm]

/-- In any linearly ordered metric space with an order-monotone metric whose closed order intervals
are totally bounded, `rightBoundedFamily X` admits a coarse selector in
`ofPseudoMetricSpace X`. -/
theorem hasSelector_rightBoundedFamily_of_isOrderMonotoneMetric {X : Type*} [MetricSpace X]
    [LinearOrder X] (h : IsOrderMonotoneMetric X)
    (htb : ∀ a b : X, TotallyBounded (Set.Icc a b)) :
    @HasSelector X (ofPseudoMetricSpace X) (rightBoundedFamily X) :=
  hasSelector_rightBoundedFamily_of_isOrderCompatible_of_totallyBounded_Icc
    (isOrderCompatible_of_isOrderMonotoneMetric h) htb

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

/-- Every order-additive metric is order-monotone. -/
theorem IsOrderAdditiveMetric.isOrderMonotoneMetric {X : Type*} [MetricSpace X] [LinearOrder X]
    (h : IsOrderAdditiveMetric X) : IsOrderMonotoneMetric X := by
  intro x y z hxy hyz
  have hadd := h x y z hxy hyz
  exact ⟨by linarith [show 0 ≤ dist y z from dist_nonneg],
    by linarith [show 0 ≤ dist x y from dist_nonneg]⟩

/-- Every linearly ordered metric space with an order-additive metric is order-compatible in its
bounded metric coarse structure `ofPseudoMetricSpace X`. -/
theorem isOrderCompatible_of_isOrderAdditiveMetric {X : Type*} [MetricSpace X] [LinearOrder X]
    (h : IsOrderAdditiveMetric X) : @IsOrderCompatible X (ofPseudoMetricSpace X) _ :=
  isOrderCompatible_of_isOrderMonotoneMetric h.isOrderMonotoneMetric

/-- In any linearly ordered metric space with an order-additive metric, every closed order
interval `Set.Icc a b` is totally bounded. -/
theorem totallyBounded_Icc_of_isOrderAdditiveMetric {X : Type*} [MetricSpace X] [LinearOrder X]
    (h : IsOrderAdditiveMetric X) (a b : X) : TotallyBounded (Set.Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Set.Icc_eq_empty_of_lt hba]
    exact totallyBounded_empty
  · rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨tR, htR_fin, htR⟩ := Metric.totallyBounded_iff.mp
      (isCompact_Icc.totallyBounded : TotallyBounded (Set.Icc (0 : ℝ) (dist a b)))
      (ε / 2) (half_pos hε)
    classical
    let p : ℝ → Prop := fun y ↦ ∃ x ∈ Set.Icc a b, dist a x ∈ Metric.ball y (ε / 2)
    let fR := htR_fin.toFinset.filter p
    refine ⟨↑(fR.attach.image (fun y ↦ (Finset.mem_filter.mp y.2).2.choose)),
      Finset.finite_toSet _, fun x hx ↦ ?_⟩
    have hdx_mem : dist a x ∈ Set.Icc (0 : ℝ) (dist a b) :=
      ⟨dist_nonneg, (h.isOrderMonotoneMetric a x b hx.1 hx.2).1⟩
    obtain ⟨y, hy, hy_ball⟩ := Set.mem_iUnion₂.mp (htR hdx_mem)
    have hp : p y := ⟨x, hx, hy_ball⟩
    have hy_filt : y ∈ fR := Finset.mem_filter.mpr ⟨htR_fin.mem_toFinset.mpr hy, hp⟩
    let x' : X := hp.choose
    have hx' : x' ∈ Set.Icc a b := hp.choose_spec.1
    have hx'_ball : dist a x' ∈ Metric.ball y (ε / 2) := hp.choose_spec.2
    have hx'_mem : x' ∈ (↑(fR.attach.image
        (fun z ↦ (Finset.mem_filter.mp z.2).2.choose)) : Set X) := by
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨⟨y, hy_filt⟩, Finset.mem_attach _ _, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨x', hx'_mem, ?_⟩
    have hdist_eq : dist x x' = |dist a x - dist a x'| := by
      rcases le_total x x' with hxx' | hx'x
      · have hadd : dist a x + dist x x' = dist a x' := h a x x' hx.1 hxx'
        have hle : dist a x ≤ dist a x' := by linarith [show 0 ≤ dist x x' from dist_nonneg]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith
      · have hadd : dist a x' + dist x' x = dist a x := h a x' x hx'.1 hx'x
        have hle : dist a x' ≤ dist a x := by linarith [show 0 ≤ dist x' x from dist_nonneg]
        rw [abs_of_nonneg (sub_nonneg.mpr hle), dist_comm]
        linarith
    have hlt1 : |dist a x - y| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy_ball
    have hlt2 : |y - dist a x'| < ε / 2 := by
      rw [abs_sub_comm]
      simpa [Metric.mem_ball, Real.dist_eq] using hx'_ball
    rw [Metric.mem_ball, hdist_eq]
    calc
      |dist a x - dist a x'| ≤ |dist a x - y| + |y - dist a x'| := abs_sub_le _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hlt1 hlt2
      _ = ε := add_halves ε

/-- In any linearly ordered metric space with an order-additive metric, for every `ε > 0`, every
right-bounded nonempty subset `A` admits a right `ε`-end. -/
theorem exists_isRightEnd_of_isOrderAdditiveMetric {X : Type*} [MetricSpace X] [LinearOrder X]
    (h : IsOrderAdditiveMetric X) {ε : ℝ} (hε : 0 < ε) {A : Hyperballean X}
    (hA : A ∈ rightBoundedFamily X) :
    ∃ a : X, IsRightEnd {p : X × X | dist p.1 p.2 ≤ ε} (A : Set X) a :=
  exists_isRightEnd_of_isOrderMonotoneMetric h.isOrderMonotoneMetric
    (totallyBounded_Icc_of_isOrderAdditiveMetric h) hε hA

/-- In any linearly ordered metric space with an order-additive metric, `rightBoundedFamily X`
admits a coarse selector in `ofPseudoMetricSpace X`. -/
theorem hasSelector_rightBoundedFamily_of_isOrderAdditiveMetric {X : Type*} [MetricSpace X]
    [LinearOrder X] (h : IsOrderAdditiveMetric X) :
    @HasSelector X (ofPseudoMetricSpace X) (rightBoundedFamily X) :=
  hasSelector_rightBoundedFamily_of_isOrderMonotoneMetric h.isOrderMonotoneMetric
    (totallyBounded_Icc_of_isOrderAdditiveMetric h)

/-- Snowflake metric distance `√|x - y|` on `ℝ`. -/
@[expose] noncomputable def sqrtDist (x y : ℝ) : ℝ :=
  Real.sqrt |x - y|

private lemma sqrtDist_self (x : ℝ) : sqrtDist x x = 0 := by
  simp [sqrtDist]

private lemma sqrtDist_comm (x y : ℝ) : sqrtDist x y = sqrtDist y x := by
  simp [sqrtDist, abs_sub_comm]

private lemma sqrtDist_triangle (x y z : ℝ) : sqrtDist x z ≤ sqrtDist x y + sqrtDist y z := by
  rw [sqrtDist, sqrtDist, sqrtDist, Real.sqrt_le_left (by positivity)]
  have htri : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
  have h1 : (Real.sqrt |x - y|) ^ 2 = |x - y| := Real.sq_sqrt (abs_nonneg _)
  have h2 : (Real.sqrt |y - z|) ^ 2 = |y - z| := Real.sq_sqrt (abs_nonneg _)
  have hmul : 0 ≤ 2 * Real.sqrt |x - y| * Real.sqrt |y - z| := by positivity
  nlinarith

private lemma eq_of_sqrtDist_eq_zero (x y : ℝ) (h : sqrtDist x y = 0) : x = y := by
  have hsq : |x - y| = 0 := by
    have := congrArg (fun t : ℝ ↦ t ^ 2) h
    simpa [sqrtDist, Real.sq_sqrt (abs_nonneg _)] using this
  exact sub_eq_zero.mp (abs_eq_zero.mp hsq)

/-- Explicit `MetricSpace ℝ` given by `√|x - y|`, witnessing that `IsOrderMonotoneMetric` and
`TotallyBounded (Set.Icc a b)` strictly generalize `IsOrderAdditiveMetric` (defined as a `def`, not
a global instance). -/
@[instance_reducible] noncomputable def sqrtMetricReal : MetricSpace ℝ where
  dist := sqrtDist
  dist_self := sqrtDist_self
  dist_comm := sqrtDist_comm
  dist_triangle := sqrtDist_triangle
  eq_of_dist_eq_zero := eq_of_sqrtDist_eq_zero _ _

/-- Distance formula for `sqrtMetricReal`. -/
@[simp] theorem sqrtMetricReal_dist (x y : ℝ) :
    @dist ℝ sqrtMetricReal.toDist x y = Real.sqrt |x - y| :=
  id rfl

/-- `sqrtMetricReal` is order-monotone. -/
theorem isOrderMonotoneMetric_sqrtMetricReal :
    @IsOrderMonotoneMetric ℝ sqrtMetricReal _ := by
  intro x y z hxy hyz
  change Real.sqrt |x - y| ≤ Real.sqrt |x - z| ∧ Real.sqrt |y - z| ≤ Real.sqrt |x - z|
  have h1 : |x - y| ≤ |x - z| := by
    rw [abs_sub_comm x y, abs_sub_comm x z, abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (hxy.trans hyz))]
    linarith
  have h2 : |y - z| ≤ |x - z| := by
    rw [abs_sub_comm y z, abs_sub_comm x z, abs_of_nonneg (sub_nonneg.mpr hyz),
      abs_of_nonneg (sub_nonneg.mpr (hxy.trans hyz))]
    linarith
  exact ⟨Real.sqrt_le_sqrt h1, Real.sqrt_le_sqrt h2⟩

/-- Every closed interval `Set.Icc a b` is totally bounded in `(ℝ, sqrtMetricReal)`. -/
theorem totallyBounded_Icc_sqrtMetricReal (a b : ℝ) :
    @TotallyBounded ℝ sqrtMetricReal.toUniformSpace (Set.Icc a b) := by
  rw [@Metric.totallyBounded_iff ℝ sqrtMetricReal.toPseudoMetricSpace]
  intro ε hε
  obtain ⟨t, ht_fin, ht⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc.totallyBounded : TotallyBounded (Set.Icc a b)) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨t, ht_fin, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hy_ball⟩ := Set.mem_iUnion₂.mp (ht hx)
  refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
  change Real.sqrt |x - y| < ε
  have hxy : |x - y| < ε ^ 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy_ball
  exact (Real.sqrt_lt' hε).mpr hxy

/-- `sqrtMetricReal` is not order-additive. -/
theorem not_isOrderAdditiveMetric_sqrtMetricReal :
    ¬ @IsOrderAdditiveMetric ℝ sqrtMetricReal _ := by
  intro h
  have hadd := h 0 1 2 zero_le_one one_le_two
  change Real.sqrt |(0 : ℝ) - 1| + Real.sqrt |(1 : ℝ) - 2| = Real.sqrt |(0 : ℝ) - 2| at hadd
  norm_num at hadd
  have hsq : (2 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := congrArg (· ^ 2) hadd
  rw [Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

/-- Every right-bounded nonempty subset of `(ℝ, sqrtMetricReal)` admits a right `ε`-end for every
`ε > 0`. -/
theorem exists_isRightEnd_sqrtMetricReal {ε : ℝ} (hε : 0 < ε) {A : Hyperballean ℝ}
    (hA : A ∈ rightBoundedFamily ℝ) :
    ∃ a : ℝ, IsRightEnd {p : ℝ × ℝ | @dist ℝ sqrtMetricReal.toDist p.1 p.2 ≤ ε} (A : Set ℝ) a :=
  @exists_isRightEnd_of_isOrderMonotoneMetric ℝ sqrtMetricReal _
    isOrderMonotoneMetric_sqrtMetricReal totallyBounded_Icc_sqrtMetricReal ε hε A hA

/-- `rightBoundedFamily ℝ` admits a coarse selector in `@ofPseudoMetricSpace ℝ
sqrtMetricReal.toPseudoMetricSpace`. -/
theorem hasSelector_rightBoundedFamily_sqrtMetricReal :
    @HasSelector ℝ (@ofPseudoMetricSpace ℝ sqrtMetricReal.toPseudoMetricSpace)
      (rightBoundedFamily ℝ) :=
  @hasSelector_rightBoundedFamily_of_isOrderMonotoneMetric ℝ sqrtMetricReal _
    isOrderMonotoneMetric_sqrtMetricReal totallyBounded_Icc_sqrtMetricReal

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

end OrderCompatibleMetricSelectors

/-! ### 2. Metric Counterexamples to Example 4 and the Selector Corollary -/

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

/-- Despite failing Example 4 at `ε = 1 / 2`, `(ℝ, jumpMetricReal)` admits a coarse selector on
`rightBoundedFamily ℝ` (e.g. via uniform radius-`2` finite covers of closed intervals). -/
theorem hasSelector_rightBoundedFamily_jumpMetricReal :
    @HasSelector ℝ (@ofPseudoMetricSpace ℝ jumpMetricReal.toPseudoMetricSpace)
      (rightBoundedFamily ℝ) := by
  refine @hasSelector_rightBoundedFamily_of_isOrderCompatible_of_exists_finset_cover ℝ
    jumpMetricReal _ isOrderCompatible_ofPseudoMetricSpace_jumpMetricReal
    ⟨2, by norm_num, fun a b ↦ ?_⟩
  obtain ⟨t, ht_fin, ht_sub⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc.totallyBounded : TotallyBounded (Set.Icc a b)) 1 zero_lt_one
  refine ⟨ht_fin.toFinset, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hy_ball⟩ := Set.mem_iUnion₂.mp (ht_sub hx)
  refine Set.mem_iUnion₂.mpr ⟨y, ht_fin.mem_toFinset.mpr hy, ?_⟩
  change |x - y| + (if x = y then 0 else 1) < 2
  have hxy : |x - y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy_ball
  have h1 : (if x = y then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
  linarith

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

/-- Fiber-bounded metric distance on `Lex (ℕ × ℤ)` with fiber metric `min |i - j| (n + 1)` and
separated distinct fibers, refuting the unguarded Section 4 metric selector corollary. -/
@[expose] noncomputable def boundedFiberDist (p q : Lex (ℕ × ℤ)) : ℝ :=
  if (ofLex p).1 = (ofLex q).1 then
    min |((ofLex p).2 : ℝ) - ((ofLex q).2 : ℝ)| (((ofLex p).1 : ℝ) + 1)
  else
    |((ofLex p).1 : ℝ) ^ 2 - ((ofLex q).1 : ℝ) ^ 2| +
      ((ofLex p).1 : ℝ) + ((ofLex q).1 : ℝ) + 2

private lemma boundedFiberDist_nonneg (p q : Lex (ℕ × ℤ)) : 0 ≤ boundedFiberDist p q := by
  simp only [boundedFiberDist]
  split_ifs
  · have h0 : (0 : ℝ) ≤ ((ofLex p).1 : ℝ) := Nat.cast_nonneg _
    exact le_min (abs_nonneg _) (by linarith)
  · positivity

private lemma boundedFiberDist_self (p : Lex (ℕ × ℤ)) : boundedFiberDist p p = 0 := by
  have h0 : (0 : ℝ) ≤ ((ofLex p).1 : ℝ) := Nat.cast_nonneg _
  simp only [boundedFiberDist, ↓reduceIte, sub_self, abs_zero]
  exact min_eq_left (by linarith)

private lemma boundedFiberDist_comm (p q : Lex (ℕ × ℤ)) :
    boundedFiberDist p q = boundedFiberDist q p := by
  by_cases h : (ofLex p).1 = (ofLex q).1
  · simp only [boundedFiberDist, h, ↓reduceIte]
    rw [abs_sub_comm]
  · have h' : (ofLex q).1 ≠ (ofLex p).1 := Ne.symm h
    simp only [boundedFiberDist, h, ↓reduceIte, h']
    rw [abs_sub_comm]
    ring

private lemma min_add_le_min_add_min {u v w : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w) :
    min (u + v) w ≤ min u w + min v w := by
  rcases le_total u w with hu | hu <;> rcases le_total v w with hv | hv
  · exact (min_le_left _ _).trans (by rw [min_eq_left hu, min_eq_left hv])
  · rw [min_eq_left hu, min_eq_right hv]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hu, min_eq_left hv]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_right hu, min_eq_right hv]
    exact (min_le_right _ _).trans (by linarith)

private lemma boundedFiberDist_triangle (p q r : Lex (ℕ × ℤ)) :
    boundedFiberDist p r ≤ boundedFiberDist p q + boundedFiberDist q r := by
  set a : ℝ := ((ofLex p).1 : ℝ)
  set b : ℝ := ((ofLex q).1 : ℝ)
  set c : ℝ := ((ofLex r).1 : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hc : 0 ≤ c := Nat.cast_nonneg _
  by_cases hpr : (ofLex p).1 = (ofLex r).1
  · have hpr_val : boundedFiberDist p r =
        min |((ofLex p).2 : ℝ) - ((ofLex r).2 : ℝ)| (a + 1) := by
      simp [boundedFiberDist, hpr, a]
    rw [hpr_val]
    by_cases hpq : (ofLex p).1 = (ofLex q).1
    · have hqr : (ofLex q).1 = (ofLex r).1 := hpq.symm.trans hpr
      have hpq_val : boundedFiberDist p q =
          min |((ofLex p).2 : ℝ) - ((ofLex q).2 : ℝ)| (a + 1) := by
        simp [boundedFiberDist, hpq, a]
      have hqr_val : boundedFiberDist q r =
          min |((ofLex q).2 : ℝ) - ((ofLex r).2 : ℝ)| (a + 1) := by
        have har : ((ofLex r).1 : ℝ) = a := by simp [a, hpr]
        simp only [boundedFiberDist, hqr, ↓reduceIte, har]
      rw [hpq_val, hqr_val]
      have htri : |((ofLex p).2 : ℝ) - ((ofLex r).2 : ℝ)| ≤
          |((ofLex p).2 : ℝ) - ((ofLex q).2 : ℝ)| +
            |((ofLex q).2 : ℝ) - ((ofLex r).2 : ℝ)| := abs_sub_le _ _ _
      exact (min_le_min_right (a + 1) htri).trans
        (min_add_le_min_add_min (abs_nonneg _) (abs_nonneg _) (by linarith))
    · have hqr : (ofLex q).1 ≠ (ofLex r).1 := fun h ↦ hpq (hpr.trans h.symm)
      have hpq_val : boundedFiberDist p q = |a ^ 2 - b ^ 2| + a + b + 2 := by
        simp [boundedFiberDist, hpq, a, b]
      have hqr_val : boundedFiberDist q r = |b ^ 2 - c ^ 2| + b + c + 2 := by
        simp [boundedFiberDist, hqr, b, c]
      have h1 : 0 ≤ |a ^ 2 - b ^ 2| := abs_nonneg _
      have h2 : 0 ≤ |b ^ 2 - c ^ 2| := abs_nonneg _
      have hle : min |((ofLex p).2 : ℝ) - ((ofLex r).2 : ℝ)| (a + 1) ≤ a + 1 := min_le_right _ _
      linarith
  · have hpr_val : boundedFiberDist p r = |a ^ 2 - c ^ 2| + a + c + 2 := by
      simp [boundedFiberDist, hpr, a, c]
    rw [hpr_val]
    by_cases hpq : (ofLex p).1 = (ofLex q).1
    · have hqr : (ofLex q).1 ≠ (ofLex r).1 := fun h ↦ hpr (hpq.trans h)
      have hqr_val : boundedFiberDist q r = |b ^ 2 - c ^ 2| + b + c + 2 := by
        simp [boundedFiberDist, hqr, b, c]
      have hab : a = b := by simp [a, b, hpq]
      have h0 : 0 ≤ boundedFiberDist p q := boundedFiberDist_nonneg p q
      rw [hab] at hpr_val ⊢
      linarith
    · by_cases hqr : (ofLex q).1 = (ofLex r).1
      · have hpq_val : boundedFiberDist p q = |a ^ 2 - b ^ 2| + a + b + 2 := by
          simp [boundedFiberDist, hpq, a, b]
        have hbc : b = c := by simp [b, c, hqr]
        have h0 : 0 ≤ boundedFiberDist q r := boundedFiberDist_nonneg q r
        rw [hbc] at hpq_val
        linarith
      · have hpq_val : boundedFiberDist p q = |a ^ 2 - b ^ 2| + a + b + 2 := by
          simp [boundedFiberDist, hpq, a, b]
        have hqr_val : boundedFiberDist q r = |b ^ 2 - c ^ 2| + b + c + 2 := by
          simp [boundedFiberDist, hqr, b, c]
        have htri : |a ^ 2 - c ^ 2| ≤ |a ^ 2 - b ^ 2| + |b ^ 2 - c ^ 2| :=
          abs_sub_le (a ^ 2) (b ^ 2) (c ^ 2)
        linarith

private lemma eq_of_boundedFiberDist_eq_zero (p q : Lex (ℕ × ℤ))
    (h : boundedFiberDist p q = 0) : p = q := by
  by_cases h1 : (ofLex p).1 = (ofLex q).1
  · simp only [boundedFiberDist, h1, ↓reduceIte] at h
    have hpos : (0 : ℝ) < ((ofLex p).1 : ℝ) + 1 := by positivity
    rcases min_eq_iff.mp h with ⟨habs, _⟩ | ⟨hzero, _⟩
    · have h2 : (ofLex p).2 = (ofLex q).2 := by
        exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp habs)
      exact ofLex.injective (Prod.ext h1 h2)
    · linarith
  · simp only [boundedFiberDist, h1, ↓reduceIte] at h
    have h0 : 0 ≤ |((ofLex p).1 : ℝ) ^ 2 - ((ofLex q).1 : ℝ) ^ 2| := abs_nonneg _
    have ha : (0 : ℝ) ≤ ((ofLex p).1 : ℝ) := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ ((ofLex q).1 : ℝ) := Nat.cast_nonneg _
    linarith

/-- Explicit `MetricSpace (Lex (ℕ × ℤ))` whose bounded metric coarse structure is connected and
order-compatible while admitting no coarse selector on `rightBoundedFamily` (defined as a `def`,
not a global instance). -/
@[instance_reducible] noncomputable def boundedFiberMetricNatInt : MetricSpace (Lex (ℕ × ℤ)) where
  dist := boundedFiberDist
  dist_self := boundedFiberDist_self
  dist_comm := boundedFiberDist_comm
  dist_triangle := boundedFiberDist_triangle
  eq_of_dist_eq_zero := eq_of_boundedFiberDist_eq_zero _ _

/-- Distance formula for `boundedFiberMetricNatInt`. -/
@[simp] theorem boundedFiberMetricNatInt_dist (p q : Lex (ℕ × ℤ)) :
    @dist (Lex (ℕ × ℤ)) boundedFiberMetricNatInt.toDist p q = boundedFiberDist p q :=
  id rfl

/-- `(Lex (ℕ × ℤ), boundedFiberMetricNatInt)` is coarsely connected. -/
theorem isConnected_ofPseudoMetricSpace_boundedFiberMetricNatInt :
    @IsConnected (Lex (ℕ × ℤ))
      (@ofPseudoMetricSpace _ boundedFiberMetricNatInt.toPseudoMetricSpace) :=
  @isConnected_ofPseudoMetricSpace (Lex (ℕ × ℤ)) boundedFiberMetricNatInt.toPseudoMetricSpace

/-- `(Lex (ℕ × ℤ), boundedFiberMetricNatInt)` is order-compatible with the lexicographical linear
order on `Lex (ℕ × ℤ)`. -/
theorem isOrderCompatible_ofPseudoMetricSpace_boundedFiberMetricNatInt :
    @IsOrderCompatible (Lex (ℕ × ℤ))
      (@ofPseudoMetricSpace _ boundedFiberMetricNatInt.toPseudoMetricSpace) _ := by
  let _ : CoarseSpace (Lex (ℕ × ℤ)) :=
    @ofPseudoMetricSpace (Lex (ℕ × ℤ)) boundedFiberMetricNatInt.toPseudoMetricSpace
  rw [isOrderCompatible_iff_left, isOrderCompatibleLeft_def]
  intro E hE
  obtain ⟨R, hR₀, hR⟩ :=
    (@isControlled_ofPseudoMetricSpace_iff _ boundedFiberMetricNatInt.toPseudoMetricSpace E).mp hE
  refine ⟨{p | @dist (Lex (ℕ × ℤ)) boundedFiberMetricNatInt.toDist p.1 p.2 ≤ R ^ 2 + 2 * R + 2},
    (@isControlled_ofPseudoMetricSpace_iff _
      boundedFiberMetricNatInt.toPseudoMetricSpace _).mpr
      ⟨R ^ 2 + 2 * R + 2, by positivity, fun _ hp ↦ hp⟩,
    fun x y hxy hyF x' hx' ↦ ?_⟩
  rw [mem_image_singleton_iff] at hyF hx'
  have hxyR : R ^ 2 + 2 * R + 2 < boundedFiberDist x y := not_le.mp hyF
  have hxx'R : boundedFiberDist x x' ≤ R := hR (x, x') hx'
  by_cases h1 : (ofLex x).1 = (ofLex y).1
  · have hlt2 : (ofLex x).2 < (ofLex y).2 :=
      (Prod.Lex.lt_iff.mp hxy).elim (fun h ↦ False.elim (h.ne h1)) (fun h ↦ h.2)
    have hdist_xy : boundedFiberDist x y =
        min |((ofLex x).2 : ℝ) - ((ofLex y).2 : ℝ)| (((ofLex x).1 : ℝ) + 1) := by
      simp [boundedFiberDist, h1]
    have hnx_big : R ^ 2 + 2 * R + 2 < ((ofLex x).1 : ℝ) + 1 := by
      rw [hdist_xy] at hxyR
      exact lt_of_lt_of_le hxyR (min_le_right _ _)
    have hnx'_eq : (ofLex x).1 = (ofLex x').1 := by
      by_contra hne
      have hdist_xx' : boundedFiberDist x x' =
          |((ofLex x).1 : ℝ) ^ 2 - ((ofLex x').1 : ℝ) ^ 2| +
            ((ofLex x).1 : ℝ) + ((ofLex x').1 : ℝ) + 2 := by
        simp [boundedFiberDist, hne]
      have h0 : 0 ≤ |((ofLex x).1 : ℝ) ^ 2 - ((ofLex x').1 : ℝ) ^ 2| := abs_nonneg _
      have h1' : (0 : ℝ) ≤ ((ofLex x').1 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hdist_xx' : boundedFiberDist x x' =
        min |((ofLex x).2 : ℝ) - ((ofLex x').2 : ℝ)| (((ofLex x).1 : ℝ) + 1) := by
      simp [boundedFiberDist, hnx'_eq]
    have hdiff_xx' : |((ofLex x).2 : ℝ) - ((ofLex x').2 : ℝ)| ≤ R := by
      rw [hdist_xx'] at hxx'R
      have hlt_R : R < ((ofLex x).1 : ℝ) + 1 := by nlinarith
      rcases min_le_iff.mp hxx'R with h | h
      · exact h
      · linarith
    have hdiff_xy : R ^ 2 + 2 * R + 2 < ((ofLex y).2 : ℝ) - ((ofLex x).2 : ℝ) := by
      rw [hdist_xy] at hxyR
      have hle : R ^ 2 + 2 * R + 2 < |((ofLex x).2 : ℝ) - ((ofLex y).2 : ℝ)| :=
        lt_of_lt_of_le hxyR (min_le_left _ _)
      have hpos : (0 : ℝ) ≤ ((ofLex y).2 : ℝ) - ((ofLex x).2 : ℝ) := by
        exact_mod_cast sub_nonneg.mpr hlt2.le
      rwa [abs_sub_comm, abs_of_nonneg hpos] at hle
    have hlt_snd : (ofLex x').2 < (ofLex y).2 := by
      have h1_le : ((ofLex x').2 : ℝ) - ((ofLex x).2 : ℝ) ≤ R := by
        rw [abs_sub_comm] at hdiff_xx'
        exact (abs_le.mp hdiff_xx').2
      have hlt_r : ((ofLex x').2 : ℝ) < ((ofLex y).2 : ℝ) := by nlinarith
      exact_mod_cast hlt_r
    exact Prod.Lex.lt_iff.mpr (Or.inr ⟨hnx'_eq.symm.trans h1, hlt_snd⟩)
  · have hlt_fst : (ofLex x).1 < (ofLex y).1 :=
      (Prod.Lex.lt_iff.mp hxy).elim id (fun h ↦ False.elim (h1 h.1))
    by_cases hnx' : (ofLex x).1 = (ofLex x').1
    · exact Prod.Lex.lt_iff.mpr (Or.inl (hnx' ▸ hlt_fst))
    · have hdist_xx' : boundedFiberDist x x' =
          |((ofLex x).1 : ℝ) ^ 2 - ((ofLex x').1 : ℝ) ^ 2| +
            ((ofLex x).1 : ℝ) + ((ofLex x').1 : ℝ) + 2 := by
        simp [boundedFiberDist, hnx']
      have h0 : 0 ≤ |((ofLex x).1 : ℝ) ^ 2 - ((ofLex x').1 : ℝ) ^ 2| := abs_nonneg _
      have ha : (0 : ℝ) ≤ ((ofLex x).1 : ℝ) := Nat.cast_nonneg _
      have hb : (0 : ℝ) ≤ ((ofLex x').1 : ℝ) := Nat.cast_nonneg _
      have hnx'_le : ((ofLex x').1 : ℝ) ≤ R := by linarith
      have hdist_xy : boundedFiberDist x y =
          ((ofLex y).1 : ℝ) ^ 2 - ((ofLex x).1 : ℝ) ^ 2 +
            ((ofLex x).1 : ℝ) + ((ofLex y).1 : ℝ) + 2 := by
        have hsq : ((ofLex x).1 : ℝ) ^ 2 ≤ ((ofLex y).1 : ℝ) ^ 2 := by
          have : ((ofLex x).1 : ℝ) ≤ ((ofLex y).1 : ℝ) := Nat.cast_le.mpr hlt_fst.le
          nlinarith
        simp only [boundedFiberDist, h1, ↓reduceIte]
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsq)]
      have hlt_nx'_ny : (ofLex x').1 < (ofLex y).1 := by
        by_contra! hle_ny_nx'
        have hny_le : ((ofLex y).1 : ℝ) ≤ R := (Nat.cast_le.mpr hle_ny_nx').trans hnx'_le
        have hny_sq : ((ofLex y).1 : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith
        have hnx_le_sq : ((ofLex x).1 : ℝ) ≤ ((ofLex x).1 : ℝ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow (by norm_num) (ofLex x).1
        linarith
      exact Prod.Lex.lt_iff.mpr (Or.inl hlt_nx'_ny)

/-- Direct refutation of the unguarded Section 4 metric selector corollary: on
`(Lex (ℕ × ℤ), boundedFiberMetricNatInt)`, a connected order-compatible metrizable linearly ordered
coarse space, `rightBoundedFamily` admits no coarse selector. -/
theorem not_hasSelector_rightBoundedFamily_boundedFiberMetricNatInt :
    ¬ @HasSelector (Lex (ℕ × ℤ))
      (@ofPseudoMetricSpace _ boundedFiberMetricNatInt.toPseudoMetricSpace)
      (rightBoundedFamily (Lex (ℕ × ℤ))) := by
  let _ : CoarseSpace (Lex (ℕ × ℤ)) :=
    @ofPseudoMetricSpace (Lex (ℕ × ℤ)) boundedFiberMetricNatInt.toPseudoMetricSpace
  rintro ⟨f, hf⟩
  have hE1_ctrl : IsControlled {p : Lex (ℕ × ℤ) × Lex (ℕ × ℤ) | boundedFiberDist p.1 p.2 ≤ 1} :=
    (@isControlled_ofPseudoMetricSpace_iff _ boundedFiberMetricNatInt.toPseudoMetricSpace _).mpr
      ⟨1, zero_le_one, fun _ hp ↦ hp⟩
  have hB1 := (isSelector_iff_forall_controlled.mp hf).1 hE1_ctrl
  obtain ⟨R₀, hR₀, hR₀_spec⟩ :=
    (@isControlled_ofPseudoMetricSpace_iff _ boundedFiberMetricNatInt.toPseudoMetricSpace _).mp hB1
  let R : ℕ := Nat.ceil R₀ + 1
  have hR_ge : R₀ ≤ (R : ℝ) := by
    have := Nat.le_ceil R₀
    push_cast [R]
    linarith
  have hE2_ctrl : IsControlled
      {p : Lex (ℕ × ℤ) × Lex (ℕ × ℤ) | boundedFiberDist p.1 p.2 ≤ (R : ℝ) + 1} :=
    (@isControlled_ofPseudoMetricSpace_iff _ boundedFiberMetricNatInt.toPseudoMetricSpace _).mpr
      ⟨(R : ℝ) + 1, by positivity, fun _ hp ↦ hp⟩
  have hB2 := (isSelector_iff_forall_controlled.mp hf).1 hE2_ctrl
  obtain ⟨K₀, hK₀, hK₀_spec⟩ :=
    (@isControlled_ofPseudoMetricSpace_iff _ boundedFiberMetricNatInt.toPseudoMetricSpace _).mp hB2
  let K : ℕ := Nat.ceil K₀ + 1
  have hK_ge : K₀ ≤ (K : ℝ) := by
    have := Nat.le_ceil K₀
    push_cast [K]
    linarith
  let n : ℕ := 2 * R + K + 10
  let mkFiber : ∀ (S : Set ℤ), S.Nonempty → rightBoundedFamily (Lex (ℕ × ℤ)) := fun S hS ↦
    ⟨⟨{p | (ofLex p).1 = n ∧ (ofLex p).2 ∈ S},
      hS.elim fun i hi ↦ ⟨toLex (n, i), rfl, hi⟩⟩,
      ⟨toLex (n + 1, 0), fun p hp ↦
        (Prod.Lex.lt_iff.mpr (Or.inl (by change (ofLex p).1 < n + 1; rw [hp.1]; omega))).le⟩⟩
  let g : ∀ (S : Set ℤ), S.Nonempty → ℤ := fun S hS ↦ (ofLex (f (mkFiber S hS))).2
  have hg_mem : ∀ (S : Set ℤ) (hS : S.Nonempty), g S hS ∈ S := fun S hS ↦
    ((isSelector_iff_forall_controlled.mp hf).2 (mkFiber S hS)).2
  have hg_fst : ∀ (S : Set ℤ) (hS : S.Nonempty), (ofLex (f (mkFiber S hS))).1 = n := fun S hS ↦
    ((isSelector_iff_forall_controlled.mp hf).2 (mkFiber S hS)).1
  have hdist_le : ∀ {S T : Set ℤ} (hS : S.Nonempty) (hT : T.Nonempty)
      {M B_bound : ℕ} (hB_lt : B_bound < n + 1)
      (hmap : ∀ A₁ A₂ : rightBoundedFamily (Lex (ℕ × ℤ)),
        (A₁.1, A₂.1) ∈ expRel {p : Lex (ℕ × ℤ) × Lex (ℕ × ℤ) |
          boundedFiberDist p.1 p.2 ≤ (M : ℝ)} →
        boundedFiberDist (f A₁) (f A₂) ≤ (B_bound : ℝ))
      (hST : ∀ x ∈ S, ∃ y ∈ T, |x - y| ≤ (M : ℤ))
      (hTS : ∀ y ∈ T, ∃ x ∈ S, |y - x| ≤ (M : ℤ)),
      |g S hS - g T hT| ≤ (B_bound : ℤ) := by
    intro S T hS hT M B_bound hB_lt hmap hST hTS
    let E : SetRel (Lex (ℕ × ℤ)) (Lex (ℕ × ℤ)) :=
      {p | boundedFiberDist p.1 p.2 ≤ (M : ℝ)}
    have hexp : ((mkFiber S hS).1, (mkFiber T hT).1) ∈ expRel E := by
      rw [mem_expRel_iff]
      refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · obtain ⟨y, hyT, hxy⟩ := hST (ofLex p).2 hp.2
        refine ⟨toLex (n, y), ⟨rfl, hyT⟩, ?_⟩
        change boundedFiberDist (toLex (n, y)) p ≤ (M : ℝ)
        have h1 : (ofLex (toLex (n, y))).1 = (ofLex p).1 := hp.1.symm
        simp only [boundedFiberDist, h1, ↓reduceIte]
        refine (min_le_left _ _).trans ?_
        have hxy_r : |((y : ℝ) - ((ofLex p).2 : ℝ))| ≤ (M : ℝ) := by
          rw [abs_sub_comm]
          exact_mod_cast hxy
        exact hxy_r
      · obtain ⟨x, hxS, hyx⟩ := hTS (ofLex q).2 hq.2
        refine ⟨toLex (n, x), ⟨rfl, hxS⟩, ?_⟩
        change boundedFiberDist (toLex (n, x)) q ≤ (M : ℝ)
        have h1 : (ofLex (toLex (n, x))).1 = (ofLex q).1 := hq.1.symm
        simp only [boundedFiberDist, h1, ↓reduceIte]
        refine (min_le_left _ _).trans ?_
        have hyx_r : |((x : ℝ) - ((ofLex q).2 : ℝ))| ≤ (M : ℝ) := by
          rw [abs_sub_comm]
          exact_mod_cast hyx
        exact hyx_r
    have hbd : boundedFiberDist (f (mkFiber S hS)) (f (mkFiber T hT)) ≤ (B_bound : ℝ) :=
      hmap (mkFiber S hS) (mkFiber T hT) hexp
    have hf1 : (ofLex (f (mkFiber S hS))).1 = (ofLex (f (mkFiber T hT))).1 :=
      (hg_fst S hS).trans (hg_fst T hT).symm
    simp only [boundedFiberDist, hf1, ↓reduceIte] at hbd
    rw [hg_fst T hT] at hbd
    have hlt_n : (B_bound : ℝ) < (n : ℝ) + 1 := by exact_mod_cast hB_lt
    have hle_r : |((g S hS : ℝ) - (g T hT : ℝ))| ≤ (B_bound : ℝ) := by
      rcases min_le_iff.mp hbd with h | h
      · exact h
      · linarith
    exact_mod_cast hle_r
  have hmap1 : ∀ A₁ A₂ : rightBoundedFamily (Lex (ℕ × ℤ)),
      (A₁.1, A₂.1) ∈ expRel {p | boundedFiberDist p.1 p.2 ≤ ((1 : ℕ) : ℝ)} →
      boundedFiberDist (f A₁) (f A₂) ≤ (R : ℝ) := by
    intro A₁ A₂ hA
    have hmem : (f A₁, f A₂) ∈ Prod.map f f ''
        (Prod.map Subtype.val Subtype.val ⁻¹' expRel {p | boundedFiberDist p.1 p.2 ≤ 1}) :=
      ⟨(A₁, A₂), by simpa using hA, rfl⟩
    exact (hR₀_spec (f A₁, f A₂) hmem).trans hR_ge
  have hmap2 : ∀ A₁ A₂ : rightBoundedFamily (Lex (ℕ × ℤ)),
      (A₁.1, A₂.1) ∈ expRel {p | boundedFiberDist p.1 p.2 ≤ ((R + 1 : ℕ) : ℝ)} →
      boundedFiberDist (f A₁) (f A₂) ≤ (K : ℝ) := by
    intro A₁ A₂ hA
    have hmem : (f A₁, f A₂) ∈ Prod.map f f ''
        (Prod.map Subtype.val Subtype.val ⁻¹'
          expRel {p | boundedFiberDist p.1 p.2 ≤ (R : ℝ) + 1}) :=
      ⟨(A₁, A₂), by
        simpa only [Set.mem_preimage, Prod.map_apply, Nat.cast_add, Nat.cast_one] using hA, rfl⟩
    exact (hK₀_spec (f A₁, f A₂) hmem).trans hK_ge
  let gapSet : ℤ → ℤ → Set ℤ := fun a b ↦ {i : ℤ | i ≤ a ∨ b ≤ i}
  have gapSet_ne : ∀ a b : ℤ, (gapSet a b).Nonempty := fun a _ ↦ ⟨a, Or.inl le_rfl⟩
  let P : ℤ → ℤ → Prop := fun a b ↦ g (gapSet a b) (gapSet_ne a b) ≤ a
  have hgap_step : ∀ {a b a' b' : ℤ},
      (2 * (R : ℤ) + 2 ≤ b - a) → (2 * (R : ℤ) + 2 ≤ b' - a') →
      |a' - a| ≤ 1 → |b' - b| ≤ 1 → (P a b ↔ P a' b') := by
    intro a b a' b' hba hba' haa' hbb'
    have hclose : ∀ u v u' v' : ℤ, |u' - u| ≤ 1 → |v' - v| ≤ 1 →
        ∀ x ∈ gapSet u v, ∃ y ∈ gapSet u' v', |x - y| ≤ ((1 : ℕ) : ℤ) := by
      intro u v u' v' hu hv x hx
      have h1_cast : ((1 : ℕ) : ℤ) = 1 := rfl
      rw [h1_cast]
      rcases hx with hxu | hvx
      · refine ⟨min x u', Or.inl (min_le_right _ _), ?_⟩
        rcases le_total x u' with h | h
        · rw [min_eq_left h, sub_self, abs_zero]; norm_num
        · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
          have h1 : u - u' ≤ 1 := by rw [abs_sub_comm] at hu; exact (abs_le.mp hu).2
          linarith
      · refine ⟨max x v', Or.inr (le_max_right _ _), ?_⟩
        rcases le_total x v' with h | h
        · rw [max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
          have h1 : v' - v ≤ 1 := (abs_le.mp hv).2
          linarith
        · rw [max_eq_left h, sub_self, abs_zero]; norm_num
    have hR_lt : R < n + 1 := by omega
    have hdist_g : |g (gapSet a b) (gapSet_ne a b) - g (gapSet a' b') (gapSet_ne a' b')| ≤
        (R : ℤ) :=
      hdist_le (gapSet_ne a b) (gapSet_ne a' b') hR_lt hmap1
        (hclose a b a' b' haa' hbb')
        (hclose a' b' a b (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]))
    have hbd_g := abs_le.mp hdist_g
    constructor
    · intro hp
      have hmem' := hg_mem (gapSet a' b') (gapSet_ne a' b')
      rcases hmem' with hle | hge
      · exact hle
      · exfalso
        have ha_le : a ≤ a' + 1 := by rw [abs_sub_comm] at haa'; linarith [(abs_le.mp haa').2]
        have hlt : g (gapSet a' b') (gapSet_ne a' b') < b' := by
          have : g (gapSet a' b') (gapSet_ne a' b') ≤ g (gapSet a b) (gapSet_ne a b) + R := by
            linarith [hbd_g.1]
          linarith
        linarith
    · intro hp'
      have hmem := hg_mem (gapSet a b) (gapSet_ne a b)
      rcases hmem with hle | hge
      · exact hle
      · exfalso
        have ha'_le : a' ≤ a + 1 := by linarith [(abs_le.mp haa').2]
        have hlt : g (gapSet a b) (gapSet_ne a b) < b := by
          have : g (gapSet a b) (gapSet_ne a b) ≤ g (gapSet a' b') (gapSet_ne a' b') + R := by
            linarith [hbd_g.2]
          linarith
        linarith
  have hstep_b_up : ∀ (a b₀ : ℤ) (k : ℕ), 2 * (R : ℤ) + 2 ≤ b₀ - a →
      (P a b₀ ↔ P a (b₀ + k)) := by
    intro a b₀ k hk
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (hgap_step (by omega) (by omega) (by simp) ?_)
      push_cast; rw [show b₀ + (k + 1) - (b₀ + k) = (1 : ℤ) by ring]; norm_num
  have hstep_b_dn : ∀ (a b₀ : ℤ) (k : ℕ), 2 * (R : ℤ) + 2 ≤ b₀ - k - a →
      (P a b₀ ↔ P a (b₀ - k)) := by
    intro a b₀ k hk
    induction k with
    | zero => simp
    | succ k ih =>
      refine (ih (by omega)).trans (hgap_step (by omega) (by omega) (by simp) ?_)
      push_cast; rw [show b₀ - (k + 1) - (b₀ - k) = (-1 : ℤ) by ring]; norm_num
  have hstep_a_up : ∀ (a₀ b : ℤ) (k : ℕ), 2 * (R : ℤ) + 2 ≤ b - (a₀ + k) →
      (P a₀ b ↔ P (a₀ + k) b) := by
    intro a₀ b k hk
    induction k with
    | zero => simp
    | succ k ih =>
      refine (ih (by omega)).trans (hgap_step (by omega) (by omega) ?_ (by simp))
      push_cast; rw [show a₀ + (k + 1) - (a₀ + k) = (1 : ℤ) by ring]; norm_num
  have hstep_a_dn : ∀ (a₀ b : ℤ) (k : ℕ), 2 * (R : ℤ) + 2 ≤ b - a₀ →
      (P a₀ b ↔ P (a₀ - k) b) := by
    intro a₀ b k hk
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans (hgap_step (by omega) (by omega) ?_ (by simp))
      push_cast; rw [show a₀ - (k + 1) - (a₀ - k) = (-1 : ℤ) by ring]; norm_num
  have hP_const : ∀ a b : ℤ, 2 * (R : ℤ) + 2 ≤ b - a → (P a b ↔ P 0 (2 * (R : ℤ) + 2)) := by
    intro a b hba
    rcases le_or_gt 0 a with ha0 | ha0
    · obtain ⟨ka, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
      obtain ⟨kb, hkb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - (2 * (R : ℤ) + 2) by omega)
      have hb_eq : b = (2 * (R : ℤ) + 2) + kb := by omega
      rw [hb_eq]
      simpa only [zero_add] using (hstep_a_up 0 ((2 * (R : ℤ) + 2) + kb) ka (by omega)).symm.trans
        (hstep_b_up 0 (2 * (R : ℤ) + 2) kb (by omega)).symm
    · obtain ⟨ka, hka⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -a by omega)
      have ha_eq : a = (0 : ℤ) - ka := by omega
      rw [ha_eq]
      have h1 : P (0 - ka) (2 * (R : ℤ) + 2) ↔ P 0 (2 * (R : ℤ) + 2) :=
        (hstep_a_dn 0 (2 * (R : ℤ) + 2) ka (by omega)).symm
      rcases le_or_gt (2 * (R : ℤ) + 2) b with hb0 | hb0
      · obtain ⟨kb, hkb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - (2 * (R : ℤ) + 2) by omega)
        have hb_eq : b = (2 * (R : ℤ) + 2) + kb := by omega
        rw [hb_eq]
        exact (hstep_b_up (0 - ka) (2 * (R : ℤ) + 2) kb (by omega)).symm.trans h1
      · obtain ⟨kb, hkb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (2 * (R : ℤ) + 2) - b by omega)
        have hb_eq : b = (2 * (R : ℤ) + 2) - kb := by omega
        rw [hb_eq]
        exact (hstep_b_dn (0 - ka) (2 * (R : ℤ) + 2) kb (by omega)).symm.trans h1
  let c : ℤ := g Set.univ Set.univ_nonempty
  have hclose_univ : ∀ a : ℤ,
      |g (gapSet a (a + (2 * (R : ℤ) + 2))) (gapSet_ne _ _) - c| ≤ (K : ℤ) := by
    intro a
    let b : ℤ := a + (2 * (R : ℤ) + 2)
    have hK_lt : K < n + 1 := by omega
    refine hdist_le (gapSet_ne a b) Set.univ_nonempty hK_lt hmap2
      (fun x _ ↦ ⟨x, Set.mem_univ x, by rw [sub_self, abs_zero]; positivity⟩)
      (fun x _ ↦ ?_)
    by_cases hxa : x ≤ a
    · exact ⟨x, Or.inl hxa, by rw [sub_self, abs_zero]; positivity⟩
    · by_cases hbx : b ≤ x
      · exact ⟨x, Or.inr hbx, by rw [sub_self, abs_zero]; positivity⟩
      · by_cases hmid : x ≤ a + ((R : ℤ) + 1)
        · refine ⟨a, Or.inl le_rfl, ?_⟩
          rw [abs_of_nonneg (by omega)]
          push_cast; omega
        · refine ⟨b, Or.inr le_rfl, ?_⟩
          rw [abs_sub_comm, abs_of_nonneg (by omega)]
          push_cast; omega
  by_cases hP0 : P 0 (2 * (R : ℤ) + 2)
  · let a : ℤ := c - (K : ℤ) - 1
    let b : ℤ := a + (2 * (R : ℤ) + 2)
    have hPa : P a b := (hP_const a b (by omega)).mpr hP0
    have hdist_c := abs_le.mp (hclose_univ a)
    linarith [hPa, hdist_c.1]
  · let a : ℤ := c + (K : ℤ) + 1
    let b : ℤ := a + (2 * (R : ℤ) + 2)
    have hPa : ¬ P a b := fun h ↦ hP0 ((hP_const a b (by omega)).mp h)
    have hmem := hg_mem (gapSet a b) (gapSet_ne a b)
    have hge_b : b ≤ g (gapSet a b) (gapSet_ne a b) := hmem.resolve_left hPa
    have hdist_c := abs_le.mp (hclose_univ a)
    linarith [hge_b, hdist_c.2]

end MetricEndCounterexamples

end Papers.arxiv_2110_01377

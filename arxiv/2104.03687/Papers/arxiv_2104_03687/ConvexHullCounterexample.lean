module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "Nonexpansive fixed point
   theorems for primitive uniform spaces", arXiv:2104.03687, https://arxiv.org/abs/2104.03687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Papers.arxiv_2104_03687.ConvexHullNonexpansive
public import Papers.arxiv_2104_03687.Defs

/-!
# Counterexample to Unrepaired Convex-Hull Nonexpansiveness (`arXiv:2104.03687v1`)

This module formalizes a concrete counterexample on $\mathbb{R} \times \mathbb{R}$ refuting the
unrepaired convex-hull preservation statements in Lech Pasicki, *Nonexpansive fixed point theorems
for primitive uniform spaces* (`arXiv:2104.03687v1`).

## Main declarations

- `nonTranslationEntourage`, `nonTranslationBase`, `horizSplitMap`: a filter base of open,
  symmetric, reflexive entourages with convex point balls for the standard uniformity on the
  locally convex space $\mathbb{R} \times \mathbb{R}$, with a primitive nonexpansive correspondence.
- `hasBasis_uniformity_nonTranslationBase`, `convex_entouragePointBall_nonTranslationBase`,
  `isPrimitiveNonexpansive_horizSplitMap`: verification of all hypotheses of the unrepaired
  convex-hull preservation statements on $Z = X = \mathbb{R} \times \mathbb{R}$.
- `not_multivaluedImage_convexHull_subset_nonTranslationBase`,
  `not_isPrimitiveNonexpansive_convexHull_horizSplitMap`,
  `exists_locallyConvex_base_counterexample_convexHull_nonexpansive`,
  `exists_locallyConvex_proper_subset_counterexample_convexHull_nonexpansive`: refutation of
  $(\mathrm{conv} \circ F)(Y \cap B(x)) \subseteq B(\mathrm{conv}(F(x)))$ and primitive
  nonexpansiveness of $\mathrm{conv} \circ F$ for both $Y = X$ and the proper nonempty convex
  invariant subset $Y = \{(x_1, x_2) \mid |x_1| \le 10\} \subsetneq X$.
- `exists_locallyConvex_proper_subspace_counterexample_convexHull_nonexpansive`: proper convex
  subspace counterexample on $X = \{(x_1, x_2) \in \mathbb{R}^2 \mid |x_1| \le 10\} \subsetneq
  \mathbb{R}^2$ equipped with its canonical subspace uniformity `uniformity X` and proper convex
  invariant subset $Y = \{x \in X \mid |x_2| \le 2\} \subsetneq X$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.03687v1`), ``,
`\eqref{co7}`, and `` (lines 205–230).
-/

public section

namespace Papers.arxiv_2104_03687

open UniformSpace

section ConvexHullCounterexample

/-- Position-dependent open symmetric entourage on $\mathbb{R} \times \mathbb{R}$ of scale
$\varepsilon \in \mathbb{R}$, whose vertical tolerance expands quadratically with $\min(x_1^2, 100)$
while subtracting $(x_1 - y_1)^2 / (2 \varepsilon)$ so that all point balls remain convex for
$0 < \varepsilon \le 1$. -/
@[expose] def nonTranslationEntourage (ε : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {p | |p.1.1 - p.2.1| < ε ∧
    |p.1.2 - p.2.2| <
      ε * (1 + (min (p.1.1 ^ 2) 100 + min (p.2.1 ^ 2) 100) / 200) -
        (p.1.1 - p.2.1) ^ 2 / (2 * ε)}

/-- Definitional unfolding of `nonTranslationEntourage`. -/
lemma nonTranslationEntourage_def (ε : ℝ) :
    nonTranslationEntourage ε =
      {p | |p.1.1 - p.2.1| < ε ∧
        |p.1.2 - p.2.2| <
          ε * (1 + (min (p.1.1 ^ 2) 100 + min (p.2.1 ^ 2) 100) / 200) -
            (p.1.1 - p.2.1) ^ 2 / (2 * ε)} := rfl

/-- Membership characterization for `nonTranslationEntourage`. -/
@[simp, grind =]
lemma mem_nonTranslationEntourage {ε : ℝ} {p : (ℝ × ℝ) × (ℝ × ℝ)} :
    p ∈ nonTranslationEntourage ε ↔
      |p.1.1 - p.2.1| < ε ∧
        |p.1.2 - p.2.2| <
          ε * (1 + (min (p.1.1 ^ 2) 100 + min (p.2.1 ^ 2) 100) / 200) -
            (p.1.1 - p.2.1) ^ 2 / (2 * ε) := Iff.rfl

/-- Primitive filter base of the standard uniformity on $\mathbb{R} \times \mathbb{R}$ consisting of
`nonTranslationEntourage ε` for $0 < \varepsilon \le 1$ together with `Set.univ`. -/
@[expose] def nonTranslationBase : Set (Set ((ℝ × ℝ) × (ℝ × ℝ))) :=
  (⋃ (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1), {nonTranslationEntourage ε}) ∪ {Set.univ}

/-- Definitional unfolding of `nonTranslationBase`. -/
lemma nonTranslationBase_def :
    nonTranslationBase =
      (⋃ (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1), {nonTranslationEntourage ε}) ∪ {Set.univ} := rfl

/-- Membership characterization for `nonTranslationBase`. -/
@[simp, grind =]
lemma mem_nonTranslationBase_iff {B : Set ((ℝ × ℝ) × (ℝ × ℝ))} :
    B ∈ nonTranslationBase ↔
      (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ B = nonTranslationEntourage ε) ∨ B = Set.univ := by
  simp only [nonTranslationBase, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop]

/-- Every `nonTranslationEntourage ε` with $0 < \varepsilon \le 1$ belongs to
`nonTranslationBase`. -/
lemma nonTranslationEntourage_mem_nonTranslationBase {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    nonTranslationEntourage ε ∈ nonTranslationBase :=
  mem_nonTranslationBase_iff.mpr (Or.inl ⟨ε, hε₀, hε₁, rfl⟩)

/-- The universal relation belongs to `nonTranslationBase`. -/
lemma univ_mem_nonTranslationBase :
    (Set.univ : Set ((ℝ × ℝ) × (ℝ × ℝ))) ∈ nonTranslationBase :=
  mem_nonTranslationBase_iff.mpr (Or.inr rfl)

/-- Two-point correspondence on $\mathbb{R} \times \mathbb{R}$ mapping $(x_1, x_2)$ to the
horizontal pair $\{(-10, x_2), (10, x_2)\}$. -/
@[expose] def horizSplitMap (x : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {(-10, x.2), (10, x.2)}

/-- Definitional unfolding of `horizSplitMap`. -/
lemma horizSplitMap_def (x : ℝ × ℝ) :
    horizSplitMap x = {(-10, x.2), (10, x.2)} := rfl

/-- Membership characterization for `horizSplitMap`. -/
@[simp, grind =]
lemma mem_horizSplitMap {x y : ℝ × ℝ} :
    y ∈ horizSplitMap x ↔ y = (-10, x.2) ∨ y = (10, x.2) := by
  simp only [horizSplitMap, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The family `nonTranslationBase` is a primitive uniformity on $\mathbb{R} \times \mathbb{R}$. -/
theorem isPrimitiveUniformity_nonTranslationBase :
    IsPrimitiveUniformity nonTranslationBase :=
  isPrimitiveUniformity_iff.mpr univ_mem_nonTranslationBase

/-- Every relation in `nonTranslationBase` is a reflexive entourage on
$\mathbb{R} \times \mathbb{R}$. -/
theorem isEntourage_of_mem_nonTranslationBase :
    ∀ B ∈ nonTranslationBase, IsEntourage B := by
  intro B hB
  rcases mem_nonTranslationBase_iff.mp hB with ⟨ε, hε₀, _, rfl⟩ | rfl
  · refine isEntourage_of_forall_refl fun x ↦ mem_nonTranslationEntourage.mpr ⟨by simp [hε₀], ?_⟩
    have hmin : 0 ≤ min (x.1 ^ 2) 100 := le_min (sq_nonneg x.1) (by norm_num)
    have hzero : (0 : ℝ) ^ 2 / (2 * ε) = 0 := by norm_num
    simp only [sub_self, abs_zero, hzero, sub_zero]
    nlinarith
  · exact isEntourage_univ

/-- Every relation in `nonTranslationBase` is symmetric under `entourageSymm`. -/
theorem entourageSymm_eq_of_mem_nonTranslationBase :
    ∀ B ∈ nonTranslationBase, entourageSymm B = B := by
  intro B hB
  rcases mem_nonTranslationBase_iff.mp hB with ⟨ε, _, _, rfl⟩ | rfl
  · ext ⟨x, y⟩
    simp only [mem_entourageSymm, mem_nonTranslationEntourage]
    have hsq : (y.1 - x.1) ^ 2 = (x.1 - y.1) ^ 2 := by ring
    rw [abs_sub_comm y.1 x.1, abs_sub_comm y.2 x.2,
      add_comm (min (y.1 ^ 2) 100) (min (x.1 ^ 2) 100), hsq]
  · exact entourageSymm_univ

/-- Every relation in `nonTranslationBase` is an open subset of
$(\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})$. -/
theorem isOpen_of_mem_nonTranslationBase :
    ∀ B ∈ nonTranslationBase, IsOpen B := by
  intro B hB
  rcases mem_nonTranslationBase_iff.mp hB with ⟨ε, _, _, rfl⟩ | rfl
  · rw [nonTranslationEntourage_def]
    change IsOpen ({p : (ℝ × ℝ) × (ℝ × ℝ) | |p.1.1 - p.2.1| < ε} ∩
      {p : (ℝ × ℝ) × (ℝ × ℝ) |
        |p.1.2 - p.2.2| <
          ε * (1 + (min (p.1.1 ^ 2) 100 + min (p.2.1 ^ 2) 100) / 200) -
            (p.1.1 - p.2.1) ^ 2 / (2 * ε)})
    exact IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
      (isOpen_lt (by fun_prop) (by fun_prop))
  · exact isOpen_univ

private lemma dist_lt_half_subset_nonTranslationEntourage {ε : ℝ} (hε₀ : 0 < ε) :
    {p : (ℝ × ℝ) × (ℝ × ℝ) | dist p.1 p.2 < ε / 2} ⊆ nonTranslationEntourage ε := by
  rintro ⟨x, y⟩ hxy
  simp only [Set.mem_ofPred_eq, Prod.dist_eq, Real.dist_eq, max_lt_iff] at hxy
  rcases hxy with ⟨hx1, hx2⟩
  refine mem_nonTranslationEntourage.mpr ⟨by linarith, ?_⟩
  have hmin1 : 0 ≤ min (x.1 ^ 2) 100 := le_min (sq_nonneg x.1) (by norm_num)
  have hmin2 : 0 ≤ min (y.1 ^ 2) 100 := le_min (sq_nonneg y.1) (by norm_num)
  have hsq : (x.1 - y.1) ^ 2 ≤ (ε / 2) ^ 2 := by have := abs_lt.mp hx1; nlinarith
  have hdiv : (x.1 - y.1) ^ 2 / (2 * ε) ≤ ε / 8 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  nlinarith

private lemma nonTranslationEntourage_subset_dist_lt_two_mul {ε : ℝ} (hε₀ : 0 < ε) :
    nonTranslationEntourage ε ⊆ {p : (ℝ × ℝ) × (ℝ × ℝ) | dist p.1 p.2 < 2 * ε} := by
  rintro ⟨x, y⟩ hxy
  rcases mem_nonTranslationEntourage.mp hxy with ⟨hx1, hx2⟩
  simp only [Set.mem_ofPred_eq, Prod.dist_eq, Real.dist_eq, max_lt_iff]
  refine ⟨by linarith, ?_⟩
  have hmin1 : min (x.1 ^ 2) 100 ≤ 100 := min_le_right _ _
  have hmin2 : min (y.1 ^ 2) 100 ≤ 100 := min_le_right _ _
  have hdiv : 0 ≤ (x.1 - y.1) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by linarith)
  nlinarith

/-- The family `nonTranslationBase` forms a filter basis for the standard uniformity on the locally
convex space $\mathbb{R} \times \mathbb{R}$. -/
theorem hasBasis_uniformity_nonTranslationBase :
    (uniformity (ℝ × ℝ)).HasBasis (fun B ↦ B ∈ nonTranslationBase) id := by
  rw [Filter.hasBasis_iff]
  intro s
  rw [Metric.mem_uniformity_dist]
  constructor
  · rintro ⟨r, hr, hrs⟩
    set ε : ℝ := min (r / 2) 1
    have hε₀ : 0 < ε := lt_min (by linarith) zero_lt_one
    have h2ε : 2 * ε ≤ r := by have : ε ≤ r / 2 := min_le_left _ _; linarith
    refine ⟨nonTranslationEntourage ε,
      nonTranslationEntourage_mem_nonTranslationBase hε₀ (min_le_right _ _), fun p hp ↦
      hrs (lt_of_lt_of_le (nonTranslationEntourage_subset_dist_lt_two_mul hε₀ hp) h2ε)⟩
  · rintro ⟨B, hB, hBs⟩
    rcases mem_nonTranslationBase_iff.mp hB with ⟨ε, hε₀, _, rfl⟩ | rfl
    · exact ⟨ε / 2, by linarith, fun {a b} hab ↦
        hBs (dist_lt_half_subset_nonTranslationEntourage hε₀ hab)⟩
    · exact ⟨1, zero_lt_one, fun {_ _} _ ↦ hBs (Set.mem_univ _)⟩

private lemma convex_combo_lt {a b u₁ u₂ r₁ r₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : u₁ < r₁) (h₂ : u₂ < r₂) :
    a * u₁ + b * u₂ < a * r₁ + b * r₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · have hmul1 : a * u₁ < a * r₁ := mul_lt_mul_of_pos_left h₁ ha_pos
    have hmul2 : b * u₂ ≤ b * r₂ := mul_le_mul_of_nonneg_left h₂.le hb
    linarith

private lemma abs_sub_convex_combo_le {a b s u₁ u₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    |s - (a * u₁ + b * u₂)| ≤ a * |s - u₁| + b * |s - u₂| := by
  have hlin : s - (a * u₁ + b * u₂) = a * (s - u₁) + b * (s - u₂) := by
    linear_combination s * hab.symm
  rw [hlin]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

private lemma concave_bound_nonTranslationEntourage {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (s₁ t₁ t₂ a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (ε * (1 + (min (s₁ ^ 2) 100 + min (t₁ ^ 2) 100) / 200) - (s₁ - t₁) ^ 2 / (2 * ε)) +
        b * (ε * (1 + (min (s₁ ^ 2) 100 + min (t₂ ^ 2) 100) / 200) - (s₁ - t₂) ^ 2 / (2 * ε)) ≤
      ε * (1 + (min (s₁ ^ 2) 100 + min ((a * t₁ + b * t₂) ^ 2) 100) / 200) -
        (s₁ - (a * t₁ + b * t₂)) ^ 2 / (2 * ε) := by
  set m : ℝ := min (s₁ ^ 2) 100
  have hε_ne : ε ≠ 0 := hε₀.ne'
  have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  by_cases ht : (a * t₁ + (1 - a) * t₂) ^ 2 ≤ 100
  · rw [min_eq_left ht]
    have hm1 : min (t₁ ^ 2) 100 ≤ t₁ ^ 2 := min_le_left _ _
    have hm2 : min (t₂ ^ 2) 100 ≤ t₂ ^ 2 := min_le_left _ _
    have hstep1 :
        a * (ε * (1 + (m + min (t₁ ^ 2) 100) / 200) - (s₁ - t₁) ^ 2 / (2 * ε)) +
          (1 - a) * (ε * (1 + (m + min (t₂ ^ 2) 100) / 200) - (s₁ - t₂) ^ 2 / (2 * ε)) ≤
        a * (ε * (1 + (m + t₁ ^ 2) / 200) - (s₁ - t₁) ^ 2 / (2 * ε)) +
          (1 - a) * (ε * (1 + (m + t₂ ^ 2) / 200) - (s₁ - t₂) ^ 2 / (2 * ε)) := by
      gcongr
    have hid :
        (ε * (1 + (m + (a * t₁ + (1 - a) * t₂) ^ 2) / 200) -
            (s₁ - (a * t₁ + (1 - a) * t₂)) ^ 2 / (2 * ε)) -
          (a * (ε * (1 + (m + t₁ ^ 2) / 200) - (s₁ - t₁) ^ 2 / (2 * ε)) +
            (1 - a) * (ε * (1 + (m + t₂ ^ 2) / 200) - (s₁ - t₂) ^ 2 / (2 * ε))) =
        (100 - ε ^ 2) * a * (1 - a) * (t₁ - t₂) ^ 2 / (200 * ε) := by
      field_simp
      ring
    have h100 : 0 ≤ 100 - ε ^ 2 := by linarith
    have hnonneg : 0 ≤ (100 - ε ^ 2) * a * (1 - a) * (t₁ - t₂) ^ 2 / (200 * ε) :=
      div_nonneg (by positivity) (by linarith)
    linarith
  · rw [min_eq_right (le_of_not_ge ht)]
    have hm1 : min (t₁ ^ 2) 100 ≤ 100 := min_le_right _ _
    have hm2 : min (t₂ ^ 2) 100 ≤ 100 := min_le_right _ _
    have hstep1 :
        a * (ε * (1 + (m + min (t₁ ^ 2) 100) / 200) - (s₁ - t₁) ^ 2 / (2 * ε)) +
          (1 - a) * (ε * (1 + (m + min (t₂ ^ 2) 100) / 200) - (s₁ - t₂) ^ 2 / (2 * ε)) ≤
        a * (ε * (1 + (m + 100) / 200) - (s₁ - t₁) ^ 2 / (2 * ε)) +
          (1 - a) * (ε * (1 + (m + 100) / 200) - (s₁ - t₂) ^ 2 / (2 * ε)) := by
      gcongr
    have hid :
        (ε * (1 + (m + 100) / 200) - (s₁ - (a * t₁ + (1 - a) * t₂)) ^ 2 / (2 * ε)) -
          (a * (ε * (1 + (m + 100) / 200) - (s₁ - t₁) ^ 2 / (2 * ε)) +
            (1 - a) * (ε * (1 + (m + 100) / 200) - (s₁ - t₂) ^ 2 / (2 * ε))) =
        a * (1 - a) * (t₁ - t₂) ^ 2 / (2 * ε) := by
      field_simp
      ring
    have hnonneg : 0 ≤ a * (1 - a) * (t₁ - t₂) ^ 2 / (2 * ε) :=
      div_nonneg (by positivity) (by linarith)
    linarith

/-- Every relation $B \in \mathrm{nonTranslationBase}$ has convex point balls $B(s)$ over
$\mathbb{R}$ at every $s \in \mathbb{R} \times \mathbb{R}$. -/
theorem convex_entouragePointBall_nonTranslationBase :
    ∀ B ∈ nonTranslationBase, ∀ s : ℝ × ℝ, Convex ℝ (entouragePointBall B s) := by
  intro B hB s
  rcases mem_nonTranslationBase_iff.mp hB with ⟨ε, hε₀, hε₁, rfl⟩ | rfl
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    rcases mem_nonTranslationEntourage.mp (mem_entouragePointBall.mp hy₁) with ⟨hy₁_1, hy₁_2⟩
    rcases mem_nonTranslationEntourage.mp (mem_entouragePointBall.mp hy₂) with ⟨hy₂_1, hy₂_2⟩
    dsimp only at hy₁_1 hy₁_2 hy₂_1 hy₂_2
    rw [mem_entouragePointBall, mem_nonTranslationEntourage]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · have htri := abs_sub_convex_combo_le (s := s.1) ha hb hab (u₁ := y₁.1) (u₂ := y₂.1)
      have hlt := convex_combo_lt ha hb hab hy₁_1 hy₂_1
      have hsum : a * ε + b * ε = ε := by linear_combination ε * hab
      linarith
    · have htri := abs_sub_convex_combo_le (s := s.2) ha hb hab (u₁ := y₁.2) (u₂ := y₂.2)
      have hlt := convex_combo_lt ha hb hab hy₁_2 hy₂_2
      have hconc := concave_bound_nonTranslationEntourage hε₀ hε₁ s.1 y₁.1 y₂.1 a b ha hb hab
      exact (htri.trans_lt hlt).trans_le hconc
  · rw [entouragePointBall_univ]
    exact convex_univ

/-- The horizontal split map `horizSplitMap` is nonempty-valued at every point. -/
theorem isMultivaluedMap_horizSplitMap :
    IsMultivaluedMap horizSplitMap :=
  isMultivaluedMap_iff.mpr fun x ↦ ⟨(-10, x.2), mem_horizSplitMap.mpr (Or.inl rfl)⟩

/-- The horizontal split map `horizSplitMap` is primitive nonexpansive with respect to
`nonTranslationBase`. -/
theorem isPrimitiveNonexpansive_horizSplitMap :
    IsPrimitiveNonexpansive nonTranslationBase horizSplitMap := by
  rw [isPrimitiveNonexpansive_iff]
  intro x B hB w hw_img
  rcases mem_multivaluedImage.mp hw_img with ⟨y, hy, hw⟩
  rcases mem_nonTranslationBase_iff.mp hB with ⟨ε, hε₀, _, rfl⟩ | rfl
  · rcases mem_nonTranslationEntourage.mp (mem_entouragePointBall.mp hy) with ⟨_, hy2⟩
    have hmin1 : min (x.1 ^ 2) 100 ≤ 100 := min_le_right _ _
    have hmin2 : min (y.1 ^ 2) 100 ≤ 100 := min_le_right _ _
    have hdiv : 0 ≤ (x.1 - y.1) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by linarith)
    have hvert : |x.2 - y.2| < 2 * ε := by nlinarith
    have hzero : (0 : ℝ) ^ 2 / (2 * ε) = 0 := by norm_num
    rcases mem_horizSplitMap.mp hw with rfl | rfl
    · refine mem_entourageSetBall.mpr ⟨(-10, x.2), mem_horizSplitMap.mpr (Or.inl rfl),
        mem_nonTranslationEntourage.mpr ⟨by simp [hε₀], ?_⟩⟩
      have h10 : min ((-10 : ℝ) ^ 2) 100 = 100 := by norm_num
      simp only [h10, sub_self, hzero, sub_zero]
      linarith
    · refine mem_entourageSetBall.mpr ⟨(10, x.2), mem_horizSplitMap.mpr (Or.inr rfl),
        mem_nonTranslationEntourage.mpr ⟨by simp [hε₀], ?_⟩⟩
      have h10 : min ((10 : ℝ) ^ 2) 100 = 100 := by norm_num
      simp only [h10, sub_self, hzero, sub_zero]
      linarith
  · exact mem_entourageSetBall.mpr ⟨(-10, x.2), mem_horizSplitMap.mpr (Or.inl rfl), Set.mem_univ _⟩

private lemma seven_fourths_mem_convexHull_horizSplitMap :
    ((0 : ℝ), (7 / 4 : ℝ)) ∈ convexHull ℝ (horizSplitMap (10, 7 / 4)) := by
  have hmid := (convex_convexHull ℝ (horizSplitMap (10, 7 / 4)))
    (subset_convexHull ℝ _ (mem_horizSplitMap.mpr (Or.inl rfl)))
    (subset_convexHull ℝ _ (mem_horizSplitMap.mpr (Or.inr rfl)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • ((-10 : ℝ), (7 / 4 : ℝ)) +
      (1 / 2 : ℝ) • ((10 : ℝ), (7 / 4 : ℝ)) = ((0 : ℝ), (7 / 4 : ℝ)) := by ext <;> norm_num
  rwa [heq] at hmid

private lemma ten_seven_fourths_mem_entouragePointBall :
    ((10 : ℝ), (7 / 4 : ℝ)) ∈ entouragePointBall (nonTranslationEntourage 1) (10, 0) := by
  rw [mem_entouragePointBall, mem_nonTranslationEntourage]
  norm_num

/-- The point $(0, 7/4)$ belongs to the image of
$\mathbb{R}^2 \cap B((10, 0); \mathrm{nonTranslationEntourage}(1))$ under
$z \mapsto \mathrm{conv}(\mathrm{horizSplitMap}(z))$. -/
lemma mem_multivaluedImage_convexHull_horizSplitMap :
    ((0 : ℝ), (7 / 4 : ℝ)) ∈
      multivaluedImage (fun z ↦ convexHull ℝ (horizSplitMap z))
        (Set.univ ∩ entouragePointBall (nonTranslationEntourage 1) (10, 0)) :=
  mem_multivaluedImage.mpr ⟨(10, 7 / 4), ⟨Set.mem_univ _, ten_seven_fourths_mem_entouragePointBall⟩,
    seven_fourths_mem_convexHull_horizSplitMap⟩

/-- The point $(0, 7/4)$ does not belong to the `nonTranslationEntourage 1`-set ball around
$\mathrm{conv}(\mathrm{horizSplitMap}(10, 0))$. -/
lemma notMem_entourageSetBall_convexHull_horizSplitMap :
    ((0 : ℝ), (7 / 4 : ℝ)) ∉
      entourageSetBall (nonTranslationEntourage 1) (convexHull ℝ (horizSplitMap (10, 0))) := by
  have haxis : convexHull ℝ (horizSplitMap (10, 0)) ⊆ {s : ℝ × ℝ | s.2 = 0} := by
    refine convexHull_min ?_ fun s₁ hs₁ s₂ hs₂ a b _ _ _ ↦ by
      change s₁.2 = 0 at hs₁
      change s₂.2 = 0 at hs₂
      change (a • s₁ + b • s₂).2 = 0
      simp [hs₁, hs₂]
    intro s hs
    rcases mem_horizSplitMap.mp hs with rfl | rfl <;> rfl
  intro hmem
  rcases mem_entourageSetBall.mp hmem with ⟨s, hs, hs_ent⟩
  have hs2 : s.2 = 0 := haxis hs
  rcases mem_nonTranslationEntourage.mp hs_ent with ⟨hs1, hvert⟩
  rw [hs2] at hvert
  have hs1_sq : s.1 ^ 2 < 1 := by
    have hbounds := abs_lt.mp (by simpa using hs1 : |s.1| < 1)
    nlinarith
  have hmin_s : min (s.1 ^ 2) 100 ≤ s.1 ^ 2 := min_le_left _ _
  have hsq_nonneg : 0 ≤ (s.1 - 0) ^ 2 := sq_nonneg _
  norm_num at hvert
  linarith

/-- At $x = (10, 0)$ and $B = \mathrm{nonTranslationEntourage}(1) \in \mathrm{nonTranslationBase}$,
the convex-hull composition $z \mapsto \mathrm{conv}(\mathrm{horizSplitMap}(z))$ violates the set
inclusion $(\mathrm{conv} \circ F)(Y \cap B(x)) \subseteq B(\mathrm{conv}(F(x)))$ for
$Y = \mathbb{R} \times \mathbb{R}$. -/
theorem not_multivaluedImage_convexHull_subset_nonTranslationBase :
    ¬ multivaluedImage (fun z ↦ convexHull ℝ (horizSplitMap z))
        (Set.univ ∩ entouragePointBall (nonTranslationEntourage 1) (10, 0)) ⊆
      entourageSetBall (nonTranslationEntourage 1) (convexHull ℝ (horizSplitMap (10, 0))) :=
  fun hsub ↦ notMem_entourageSetBall_convexHull_horizSplitMap
    (hsub mem_multivaluedImage_convexHull_horizSplitMap)

/-- Taking pointwise convex hulls of `horizSplitMap` does not preserve primitive nonexpansiveness
with respect to `nonTranslationBase`. -/
theorem not_isPrimitiveNonexpansive_convexHull_horizSplitMap :
    ¬ IsPrimitiveNonexpansive nonTranslationBase (fun z ↦ convexHull ℝ (horizSplitMap z)) := by
  intro hne
  have hsub := isPrimitiveNonexpansive_iff.mp hne (10, 0) (nonTranslationEntourage 1)
    (nonTranslationEntourage_mem_nonTranslationBase zero_lt_one le_rfl)
  refine not_multivaluedImage_convexHull_subset_nonTranslationBase ?_
  rwa [Set.univ_inter]

/-- Counterexample on the locally convex space $\mathbb{R} \times \mathbb{R}$ showing that a filter
base $\mathcal{B}$ of open, symmetric, reflexive entourages with convex point balls for the standard
uniformity and a primitive nonexpansive multivalued mapping $F$ leaving a nonempty subset $Y$
invariant need not satisfy $(\mathrm{conv} \circ F)(Y \cap B(x)) \subseteq B(\mathrm{conv}(F(x)))$
or primitive nonexpansiveness of $\mathrm{conv} \circ F$ without translation-invariance of
$\mathcal{B}$. -/
theorem exists_locallyConvex_base_counterexample_convexHull_nonexpansive :
    LocallyConvexSpace ℝ (ℝ × ℝ) ∧
      ∃ (ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))) (Y : Set (ℝ × ℝ))
        (F : ℝ × ℝ → Set (ℝ × ℝ)),
        IsPrimitiveUniformity ℬ ∧
        (uniformity (ℝ × ℝ)).HasBasis (fun B ↦ B ∈ ℬ) id ∧
        (∀ B ∈ ℬ, B ∈ uniformity (ℝ × ℝ)) ∧
        (∀ B ∈ ℬ, IsOpen B) ∧
        (∀ B ∈ ℬ, IsEntourage B) ∧
        (∀ B ∈ ℬ, entourageSymm B = B) ∧
        (∀ B ∈ ℬ, ∀ s : ℝ × ℝ, Convex ℝ (entouragePointBall B s)) ∧
        Convex ℝ (Set.univ : Set (ℝ × ℝ)) ∧
        Y.Nonempty ∧
        IsMultivaluedMap F ∧
        multivaluedImage F Y ⊆ Y ∧
        IsPrimitiveNonexpansive ℬ F ∧
        (∀ x : ℝ × ℝ, ∀ B ∈ ℬ,
          multivaluedImage F (Y ∩ entouragePointBall B x) ⊆ entourageSetBall B (F x)) ∧
        (∃ x : ℝ × ℝ, ∃ B ∈ ℬ,
          ¬ multivaluedImage (fun z ↦ convexHull ℝ (F z)) (Y ∩ entouragePointBall B x) ⊆
            entourageSetBall B (convexHull ℝ (F x))) ∧
        ¬ IsPrimitiveNonexpansive ℬ (fun z ↦ convexHull ℝ (F z)) := by
  refine ⟨inferInstance, nonTranslationBase, Set.univ, horizSplitMap,
    isPrimitiveUniformity_nonTranslationBase, hasBasis_uniformity_nonTranslationBase,
    fun _ hB ↦ hasBasis_uniformity_nonTranslationBase.mem_of_mem hB,
    isOpen_of_mem_nonTranslationBase, isEntourage_of_mem_nonTranslationBase,
    entourageSymm_eq_of_mem_nonTranslationBase, convex_entouragePointBall_nonTranslationBase,
    convex_univ, Set.univ_nonempty, isMultivaluedMap_horizSplitMap, Set.subset_univ _,
    isPrimitiveNonexpansive_horizSplitMap, ?_, ?_,
    not_isPrimitiveNonexpansive_convexHull_horizSplitMap⟩
  · intro x B hB
    rw [Set.univ_inter]
    exact isPrimitiveNonexpansive_iff.mp isPrimitiveNonexpansive_horizSplitMap x B hB
  · exact ⟨(10, 0), nonTranslationEntourage 1,
      nonTranslationEntourage_mem_nonTranslationBase zero_lt_one le_rfl,
      not_multivaluedImage_convexHull_subset_nonTranslationBase⟩

/-- Counterexample variant using the proper, nonempty, convex, `horizSplitMap`-invariant subset
$Y = \{(x_1, x_2) \in \mathbb{R} \times \mathbb{R} \mid |x_1| \le 10\} \subsetneq \mathbb{R}^2$,
refuting convex-hull nonexpansiveness under the strict-subset reading $\emptyset \neq Y \subsetneq
X$.
-/
theorem exists_locallyConvex_proper_subset_counterexample_convexHull_nonexpansive :
    LocallyConvexSpace ℝ (ℝ × ℝ) ∧
      ∃ (ℬ : Set (Set ((ℝ × ℝ) × (ℝ × ℝ)))) (Y : Set (ℝ × ℝ))
        (F : ℝ × ℝ → Set (ℝ × ℝ)),
        IsPrimitiveUniformity ℬ ∧
        (uniformity (ℝ × ℝ)).HasBasis (fun B ↦ B ∈ ℬ) id ∧
        (∀ B ∈ ℬ, B ∈ uniformity (ℝ × ℝ)) ∧
        (∀ B ∈ ℬ, IsOpen B) ∧
        (∀ B ∈ ℬ, IsEntourage B) ∧
        (∀ B ∈ ℬ, entourageSymm B = B) ∧
        (∀ B ∈ ℬ, ∀ s : ℝ × ℝ, Convex ℝ (entouragePointBall B s)) ∧
        Convex ℝ (Set.univ : Set (ℝ × ℝ)) ∧
        Y.Nonempty ∧
        Y ≠ Set.univ ∧
        Convex ℝ Y ∧
        IsMultivaluedMap F ∧
        multivaluedImage F Y ⊆ Y ∧
        IsPrimitiveNonexpansive ℬ F ∧
        (∀ x : ℝ × ℝ, ∀ B ∈ ℬ,
          multivaluedImage F (Y ∩ entouragePointBall B x) ⊆ entourageSetBall B (F x)) ∧
        (∃ x : ℝ × ℝ, ∃ B ∈ ℬ,
          ¬ multivaluedImage (fun z ↦ convexHull ℝ (F z)) (Y ∩ entouragePointBall B x) ⊆
            entourageSetBall B (convexHull ℝ (F x))) ∧
        ¬ IsPrimitiveNonexpansive ℬ (fun z ↦ convexHull ℝ (F z)) := by
  let Y : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| ≤ 10}
  refine ⟨inferInstance, nonTranslationBase, Y, horizSplitMap,
    isPrimitiveUniformity_nonTranslationBase, hasBasis_uniformity_nonTranslationBase,
    fun _ hB ↦ hasBasis_uniformity_nonTranslationBase.mem_of_mem hB,
    isOpen_of_mem_nonTranslationBase, isEntourage_of_mem_nonTranslationBase,
    entourageSymm_eq_of_mem_nonTranslationBase, convex_entouragePointBall_nonTranslationBase,
    convex_univ, ⟨(0, 0), by simp [Y]⟩, ?_, ?_, isMultivaluedMap_horizSplitMap, ?_,
    isPrimitiveNonexpansive_horizSplitMap, ?_, ?_,
    not_isPrimitiveNonexpansive_convexHull_horizSplitMap⟩
  · intro h
    have hmem : ((11 : ℝ), (0 : ℝ)) ∈ Y := h ▸ Set.mem_univ _
    simp only [Y, Set.mem_ofPred_eq] at hmem
    norm_num at hmem
  · intro x hx y hy a b ha hb hab
    simp only [Y, Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hx hy ⊢
    have htri := abs_add_le (a * x.1) (b * y.1)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    have hmul : a * |x.1| + b * |y.1| ≤ a * 10 + b * 10 := by gcongr
    have hsum : a * (10 : ℝ) + b * 10 = 10 := by linear_combination 10 * hab
    linarith
  · intro w hw
    rcases mem_multivaluedImage.mp hw with ⟨z, _, hwz⟩
    rcases mem_horizSplitMap.mp hwz with rfl | rfl <;> simp [Y]
  · intro x B hB w hw
    rcases mem_multivaluedImage.mp hw with ⟨z, hz, hwz⟩
    exact isPrimitiveNonexpansive_iff.mp isPrimitiveNonexpansive_horizSplitMap x B hB
      (mem_multivaluedImage.mpr ⟨z, hz.2, hwz⟩)
  · refine ⟨(10, 0), nonTranslationEntourage 1,
      nonTranslationEntourage_mem_nonTranslationBase zero_lt_one le_rfl, fun hsub ↦ ?_⟩
    have hmem : ((0 : ℝ), (7 / 4 : ℝ)) ∈
        multivaluedImage (fun z ↦ convexHull ℝ (horizSplitMap z))
          (Y ∩ entouragePointBall (nonTranslationEntourage 1) (10, 0)) :=
      mem_multivaluedImage.mpr ⟨(10, 7 / 4),
        ⟨by simp [Y], ten_seven_fourths_mem_entouragePointBall⟩,
        seven_fourths_mem_convexHull_horizSplitMap⟩
    exact notMem_entourageSetBall_convexHull_horizSplitMap (hsub hmem)

/-- Counterexample on a genuine proper convex subspace
$X = \{(x_1, x_2) \in \mathbb{R} \times \mathbb{R} \mid |x_1| \le 10\} \subsetneq \mathbb{R}^2$
equipped with its canonical subspace uniformity `uniformity X` and a proper, nonempty, convex,
`F`-invariant subset $Y = \{x \in X \mid |x_2| \le 2\} \subsetneq X$, refuting both
$(\mathrm{conv}_X \circ F)(Y \cap B(x)) \subseteq B(\mathrm{conv}_X(F(x)))$ (``,
`\eqref{co7}`) and primitive nonexpansiveness of $\mathrm{conv}_X \circ F$ (``) when
translation-invariance of the subspace entourage base $\mathcal{B}$ is omitted. -/
theorem exists_locallyConvex_proper_subspace_counterexample_convexHull_nonexpansive :
    LocallyConvexSpace ℝ (ℝ × ℝ) ∧
      ∃ (X : Set (ℝ × ℝ)) (ℬ : Set (Set (X × X))) (Y : Set X) (F : X → Set X),
        X ≠ Set.univ ∧
        Convex ℝ X ∧
        IsPrimitiveUniformity ℬ ∧
        (uniformity X).HasBasis (fun B ↦ B ∈ ℬ) id ∧
        (∀ B ∈ ℬ, B ∈ uniformity X) ∧
        (∀ B ∈ ℬ, IsOpen B) ∧
        (∀ B ∈ ℬ, IsEntourage B) ∧
        (∀ B ∈ ℬ, entourageSymm B = B) ∧
        (∀ B ∈ ℬ, ∀ s : X, Convex ℝ (Subtype.val '' entouragePointBall B s)) ∧
        Y.Nonempty ∧
        Y ≠ Set.univ ∧
        Convex ℝ (Subtype.val '' Y) ∧
        IsMultivaluedMap F ∧
        multivaluedImage F Y ⊆ Y ∧
        IsPrimitiveNonexpansive ℬ F ∧
        (∀ x : X, ∀ B ∈ ℬ,
          multivaluedImage F (Y ∩ entouragePointBall B x) ⊆ entourageSetBall B (F x)) ∧
        (∃ x : X, ∃ B ∈ ℬ,
          ¬ multivaluedImage (subspaceConvexHull X ∘ F) (Y ∩ entouragePointBall B x) ⊆
            entourageSetBall B (subspaceConvexHull X (F x))) ∧
        ¬ IsPrimitiveNonexpansive ℬ (subspaceConvexHull X ∘ F) := by
  let X : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| ≤ 10}
  have hX_proper : X ≠ Set.univ := by
    intro h
    have hmem : ((11 : ℝ), (0 : ℝ)) ∈ X := h ▸ Set.mem_univ _
    simp only [X, Set.mem_ofPred_eq] at hmem
    norm_num at hmem
  have hX_conv : Convex ℝ X := by
    intro x hx y hy a b ha hb hab
    simp only [X, Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hx hy ⊢
    have htri := abs_add_le (a * x.1) (b * y.1)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    have hmul : a * |x.1| + b * |y.1| ≤ a * 10 + b * 10 := by gcongr
    have hsum : a * (10 : ℝ) + b * 10 = 10 := by linear_combination 10 * hab
    linarith
  let ℬ : Set (Set (X × X)) := entouragePreimage (Subtype.val : X → ℝ × ℝ) '' nonTranslationBase
  have hℬ_prim : IsPrimitiveUniformity ℬ :=
    isPrimitiveUniformity_iff.mpr
      ⟨Set.univ, univ_mem_nonTranslationBase, entouragePreimage_univ Subtype.val⟩
  have hℬ_basis : (uniformity X).HasBasis (fun B ↦ B ∈ ℬ) id := by
    rw [uniformity_subtype]
    exact (hasBasis_uniformity_nonTranslationBase.comap
      (Prod.map (Subtype.val : X → ℝ × ℝ) Subtype.val)).to_hasBasis
      (fun B₀ hB₀ ↦ ⟨entouragePreimage Subtype.val B₀, ⟨B₀, hB₀, rfl⟩, Set.Subset.rfl⟩)
      (fun _ ⟨B₀, hB₀, hEq⟩ ↦ ⟨B₀, hB₀, hEq ▸ Set.Subset.rfl⟩)
  have hℬ_unif : ∀ B ∈ ℬ, B ∈ uniformity X :=
    fun _ hB ↦ hℬ_basis.mem_of_mem hB
  have hℬ_open : ∀ B ∈ ℬ, IsOpen B := by
    rintro B ⟨B₀, hB₀, rfl⟩
    exact (isOpen_of_mem_nonTranslationBase B₀ hB₀).preimage
      (continuous_subtype_val.prodMap continuous_subtype_val)
  have hℬ_ent : ∀ B ∈ ℬ, IsEntourage B := by
    rintro B ⟨B₀, hB₀, rfl⟩
    exact isEntourage_of_forall_refl fun x ↦
      (isEntourage_of_mem_nonTranslationBase B₀ hB₀).refl x.1
  have hℬ_symm : ∀ B ∈ ℬ, entourageSymm B = B := by
    rintro B ⟨B₀, hB₀, rfl⟩
    rw [entourageSymm_entouragePreimage, entourageSymm_eq_of_mem_nonTranslationBase B₀ hB₀]
  have hℬ_conv : ∀ B ∈ ℬ, ∀ s : X, Convex ℝ (Subtype.val '' entouragePointBall B s) := by
    rintro B ⟨B₀, hB₀, rfl⟩ s
    have himg :
        Subtype.val '' entouragePointBall (entouragePreimage (Subtype.val : X → ℝ × ℝ) B₀) s =
          entouragePointBall B₀ s.1 ∩ X := by
      ext p
      simp only [Set.mem_image, mem_entouragePointBall, mem_entouragePreimage,
        Set.mem_inter_iff, Subtype.exists, exists_and_right, exists_eq_right]
      tauto
    rw [himg]
    exact (convex_entouragePointBall_nonTranslationBase B₀ hB₀ s.1).inter hX_conv
  let Y : Set X := {x : X | |x.1.2| ≤ 2}
  have hY_ne : Y.Nonempty := ⟨⟨(0, 0), by simp [X]⟩, by simp [Y]⟩
  have hY_proper : Y ≠ Set.univ := by
    intro h
    have hmem : (⟨(0, 3), by simp [X]⟩ : X) ∈ Y := h ▸ Set.mem_univ _
    simp only [Y, Set.mem_ofPred_eq] at hmem
    norm_num at hmem
  have hY_conv : Convex ℝ (Subtype.val '' Y) := by
    rintro p ⟨x, hx, rfl⟩ q ⟨y, hy, rfl⟩ a b ha hb hab
    have hx1 : |x.1.1| ≤ 10 := x.2
    have hy1 : |y.1.1| ≤ 10 := y.2
    have hx2 : |x.1.2| ≤ 2 := hx
    have hy2 : |y.1.2| ≤ 2 := hy
    have hfst : |(a • x.1 + b • y.1).1| ≤ 10 := by
      simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      have htri := abs_add_le (a * x.1.1) (b * y.1.1)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
      have hmul : a * |x.1.1| + b * |y.1.1| ≤ a * 10 + b * 10 := by gcongr
      have hsum : a * (10 : ℝ) + b * 10 = 10 := by linear_combination 10 * hab
      linarith
    have hsnd : |(a • x.1 + b • y.1).2| ≤ 2 := by
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      have htri := abs_add_le (a * x.1.2) (b * y.1.2)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
      have hmul : a * |x.1.2| + b * |y.1.2| ≤ a * 2 + b * 2 := by gcongr
      have hsum : a * (2 : ℝ) + b * 2 = 2 := by linear_combination 2 * hab
      linarith
    exact ⟨⟨a • x.1 + b • y.1, hfst⟩, hsnd, rfl⟩
  let leftVal : X → X := fun x ↦ ⟨(-10, x.1.2), by simp [X]⟩
  let rightVal : X → X := fun x ↦ ⟨(10, x.1.2), by simp [X]⟩
  let F : X → Set X := fun x ↦ {leftVal x, rightVal x}
  have hF_val : ∀ x : X, Subtype.val '' F x = horizSplitMap x.1 := by
    intro x
    ext p
    simp only [F, leftVal, rightVal, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff, mem_horizSplitMap]
    constructor
    · rintro ⟨w, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨leftVal x, Or.inl rfl, rfl⟩
      · exact ⟨rightVal x, Or.inr rfl, rfl⟩
  have hF_mv : IsMultivaluedMap F := isMultivaluedMap_iff.mpr fun x ↦ ⟨leftVal x, by simp [F]⟩
  have hF_inv : multivaluedImage F Y ⊆ Y := by
    intro w hw
    rcases mem_multivaluedImage.mp hw with ⟨x, hx, hwx⟩
    have hx2 : |x.1.2| ≤ 2 := hx
    rcases hwx with rfl | rfl
    · exact hx2
    · exact hx2
  have hF_ne : IsPrimitiveNonexpansive ℬ F := by
    rw [isPrimitiveNonexpansive_iff]
    rintro x B ⟨B₀, hB₀, rfl⟩ w hw
    rcases mem_multivaluedImage.mp hw with ⟨y, hy, hwy⟩
    have hy0 : y.1 ∈ entouragePointBall B₀ x.1 := mem_entouragePointBall.mpr hy
    have hw0 : w.1 ∈ horizSplitMap y.1 := (hF_val y) ▸ ⟨w, hwy, rfl⟩
    have hw_set : w.1 ∈ entourageSetBall B₀ (horizSplitMap x.1) :=
      isPrimitiveNonexpansive_iff.mp isPrimitiveNonexpansive_horizSplitMap x.1 B₀ hB₀
        (mem_multivaluedImage.mpr ⟨y.1, hy0, hw0⟩)
    rcases mem_entourageSetBall.mp hw_set with ⟨s₀, hs₀, hsw⟩
    have hs_img : s₀ ∈ Subtype.val '' F x := (hF_val x).symm ▸ hs₀
    rcases hs_img with ⟨s, hs, rfl⟩
    exact mem_entourageSetBall.mpr ⟨s, hs, hsw⟩
  have hF_inter :
      ∀ x : X, ∀ B ∈ ℬ,
        multivaluedImage F (Y ∩ entouragePointBall B x) ⊆ entourageSetBall B (F x) := by
    intro x B hB w hw
    rcases mem_multivaluedImage.mp hw with ⟨z, hz, hwz⟩
    exact isPrimitiveNonexpansive_iff.mp hF_ne x B hB
      (mem_multivaluedImage.mpr ⟨z, hz.2, hwz⟩)
  refine ⟨inferInstance, X, ℬ, Y, F, hX_proper, hX_conv, hℬ_prim, hℬ_basis, hℬ_unif, hℬ_open,
    hℬ_ent, hℬ_symm, hℬ_conv, hY_ne, hY_proper, hY_conv, hF_mv, hF_inv, hF_ne, hF_inter, ?_⟩
  let x₀ : X := ⟨(10, 0), by simp [X]⟩
  let B₀ : Set (X × X) := entouragePreimage (Subtype.val : X → ℝ × ℝ) (nonTranslationEntourage 1)
  have hB₀ : B₀ ∈ ℬ :=
    ⟨nonTranslationEntourage 1, nonTranslationEntourage_mem_nonTranslationBase zero_lt_one le_rfl,
      rfl⟩
  let z₀ : X := ⟨(10, 7 / 4), by simp [X]⟩
  let p₀ : X := ⟨(0, 7 / 4), by simp [X]⟩
  have hz₀Y : z₀ ∈ Y := by
    change |(7 / 4 : ℝ)| ≤ 2
    norm_num
  have hz₀B : z₀ ∈ entouragePointBall B₀ x₀ := by
    rw [mem_entouragePointBall, mem_entouragePreimage]
    exact ten_seven_fourths_mem_entouragePointBall
  have hp₀_conv : p₀ ∈ subspaceConvexHull X (F z₀) := by
    rw [mem_subspaceConvexHull, hF_val z₀]
    exact seven_fourths_mem_convexHull_horizSplitMap
  have hp₀_img :
      p₀ ∈ multivaluedImage (subspaceConvexHull X ∘ F) (Y ∩ entouragePointBall B₀ x₀) :=
    mem_multivaluedImage.mpr ⟨z₀, ⟨hz₀Y, hz₀B⟩, hp₀_conv⟩
  have hp₀_notMem : p₀ ∉ entourageSetBall B₀ (subspaceConvexHull X (F x₀)) := by
    intro hp₀_set
    rcases mem_entourageSetBall.mp hp₀_set with ⟨s, hs_conv, hsp⟩
    have hs_hull : s.1 ∈ convexHull ℝ (horizSplitMap (10, 0)) := by
      have hs' : s.1 ∈ convexHull ℝ (Subtype.val '' F x₀) := mem_subspaceConvexHull.mp hs_conv
      rwa [hF_val x₀] at hs'
    exact notMem_entourageSetBall_convexHull_horizSplitMap
      (mem_entourageSetBall.mpr ⟨s.1, hs_hull, hsp⟩)
  refine ⟨⟨x₀, B₀, hB₀, fun hsub ↦ hp₀_notMem (hsub hp₀_img)⟩, fun hne ↦ ?_⟩
  have hsub := isPrimitiveNonexpansive_iff.mp hne x₀ B₀ hB₀
  exact hp₀_notMem (hsub (mem_multivaluedImage.mpr ⟨z₀, hz₀B, hp₀_conv⟩))

end ConvexHullCounterexample

end Papers.arxiv_2104_03687

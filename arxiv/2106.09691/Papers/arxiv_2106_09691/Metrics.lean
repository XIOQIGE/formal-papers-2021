module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Gedda, Larisa Beilina, and Ruomu
   Tan, "Interactive Change Point Detection using optimisation approach and Bayesian statistics
   applied to real world applications", arXiv:2106.09691v1 (submitted 2021-06-17),
   https://arxiv.org/abs/2106.09691v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation Metrics, PAA Downsampling, and Damped Oscillations for Change Point Detection

This module formalizes the change-point detection evaluation metrics from Section 2.4, the Hausdorff
distance comparison from Section 5.2, and the Piecewise Aggregate Approximation (PAA) downsampling
and damped-oscillation signal model from Section 3 of Gedda, Beilina, and Tan
(`arXiv:2106.09691v1`, submitted 2021-06-17).

## Main declarations

- `ChangePoint.annotationError`: annotation error `|K̂ - K*|` and its metric-like properties
  (`annotationError_comm`, `annotationError_self`, `annotationError_eq_zero_iff`,
  `annotationError_triangle`).
- `ChangePoint.segIndex`, `ChangePoint.orderedPairs`, `ChangePoint.groupedPairs`,
  `ChangePoint.nonGroupedPairs`: segmentation index and grouped/non-grouped ordered pairs.
- `ChangePoint.randIndex`, `ChangePoint.randIndexSource`: normalized Rand Index on ordered pairs
  and the literal source formula dividing by `T(T - 1)`, with bounds, exact-recovery
  characterization (`randIndex_eq_one_iff`), symmetric-difference identity and triangle inequality
  (`one_sub_randIndex_eq_symmDiff_div`, `one_sub_randIndex_triangle`), and the erratum
  counterexample `erratum_randIndex_self_eq_half`.
- `ChangePoint.distToSet`, `ChangePoint.meantimeError`, `ChangePoint.hausdorffDist`: meantime
  error and Hausdorff distance on finite change-point sets, zero-error characterization
  (`meantimeError_eq_zero_iff`), strict-subset drawback (`exists_strict_subset_meantimeError_zero`),
  and `meantimeError_le_hausdorffDist`.
- `ChangePoint.truePositives`, `ChangePoint.precision`, `ChangePoint.recallScore`,
  `ChangePoint.f1Score`: tolerance-based precision, recall (`recallScore`, avoiding the Lean
  `recall` command keyword), and F1-score, with `erratum_precision_gt_one`,
  `precision_le_one_of_separated`, F1-score identities, and `perfect_prediction_metrics`.
- `ChangePoint.paa`, `ChangePoint.dampedOscillation`: PAA linearity, sum conservation
  (`paa_sum_eq`), variance contraction (`paa_variance_contraction`), and exponential decay of
  damped oscillations (`tendsto_dampedOscillation_zero`).

## Source correspondence

- Section 2.4 (Equations (2.23)–(2.24), Rand Index, meantime-error drawback, and F1-score).
- Section 5.2 (Hausdorff distance comparison with meantime error).
- Section 3.1 (damped oscillation) and Section 3.3 (PAA window averaging).

## Formalization notes

1. In Section 2.4 (unnumbered Rand Index display, `2_Background_v3.tex:393–396`), dividing the count
   of agreeing ordered pairs `1 ≤ s < t ≤ T` by `T(T - 1)` instead of `T(T - 1) / 2` makes
   identical segmentations evaluate to `1/2` rather than `1` (`erratum_randIndex_self_eq_half`).
2. In Section 2.4, Equation (2.24) and the TP definition (`2_Background_v3.tex:411–420`), defining
   `TP` without a `2ε`-separation or one-to-one matching constraint lets one prediction match
   multiple true change points, yielding `precision > 1` (`erratum_precision_gt_one`);
   `2ε`-separation of `T_star` restores `precision ≤ 1` (`precision_le_one_of_separated`).
-/

public section

namespace Papers.arxiv_2106_09691

namespace ChangePoint

open scoped BigOperators

/-! ### Annotation Error -/

/-- The annotation error `| |T_hat| - |T_star| |` measuring the absolute difference between the
numbers of estimated and true change points. -/
@[expose] def annotationError (T_hat T_star : Finset ℕ) : ℕ :=
  Int.natAbs ((T_hat.card : ℤ) - (T_star.card : ℤ))

lemma annotationError_def (T_hat T_star : Finset ℕ) :
    annotationError T_hat T_star = Int.natAbs ((T_hat.card : ℤ) - (T_star.card : ℤ)) :=
  rfl

/-- Annotation error is symmetric in the estimated and true change-point sets. -/
theorem annotationError_comm (T_hat T_star : Finset ℕ) :
    annotationError T_hat T_star = annotationError T_star T_hat := by
  simp only [annotationError_def]
  rw [← Int.natAbs_neg, neg_sub]

/-- Annotation error vanishes when comparing a change-point set to itself. -/
@[simp, grind =]
theorem annotationError_self (𝒯 : Finset ℕ) : annotationError 𝒯 𝒯 = 0 := by
  simp [annotationError_def]

/-- Annotation error is zero if and only if the two change-point sets have equal cardinality. -/
@[simp, grind =]
theorem annotationError_eq_zero_iff (T_hat T_star : Finset ℕ) :
    annotationError T_hat T_star = 0 ↔ T_hat.card = T_star.card := by
  simp only [annotationError_def, Int.natAbs_eq_zero, sub_eq_zero, Nat.cast_inj]

/-- Annotation error satisfies the triangle inequality. -/
theorem annotationError_triangle (T₁ T₂ T₃ : Finset ℕ) :
    annotationError T₁ T₃ ≤ annotationError T₁ T₂ + annotationError T₂ T₃ := by
  simp only [annotationError_def]
  have h : (T₁.card : ℤ) - (T₃.card : ℤ) =
      ((T₁.card : ℤ) - (T₂.card : ℤ)) + ((T₂.card : ℤ) - (T₃.card : ℤ)) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

/-! ### Rand Index -/

/-- The segment index of time step `t` induced by a finite set `𝒯` of change points, given by the
number of change points strictly preceding `t`. -/
@[expose] def segIndex (𝒯 : Finset ℕ) (t : ℕ) : ℕ :=
  (𝒯.filter (· < t)).card

lemma segIndex_def (𝒯 : Finset ℕ) (t : ℕ) : segIndex 𝒯 t = (𝒯.filter (· < t)).card := rfl

lemma segIndex_eq_iff_no_mem (𝒯 : Finset ℕ) {s t : ℕ} (hst : s ≤ t) :
    segIndex 𝒯 s = segIndex 𝒯 t ↔ ∀ τ ∈ 𝒯, ¬(s ≤ τ ∧ τ < t) := by
  have hsub : 𝒯.filter (· < s) ⊆ 𝒯.filter (· < t) := fun x hx ↦ by
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_of_lt_of_le hx.2 hst⟩
  constructor
  · intro heq τ hτ hrange
    have hset := Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
    have hmem : τ ∈ 𝒯.filter (· < t) := Finset.mem_filter.mpr ⟨hτ, hrange.2⟩
    rw [← hset, Finset.mem_filter] at hmem
    exact Nat.not_lt.mpr hrange.1 hmem.2
  · intro hno
    apply congrArg Finset.card
    refine Finset.Subset.antisymm hsub (fun x hx ↦ ?_)
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    by_contra hlt
    exact hno x hx.1 ⟨Nat.le_of_not_lt hlt, hx.2⟩

/-- The finite set of strictly ordered pairs `(s, t)` with `1 ≤ s < t ≤ T`. -/
@[expose] def orderedPairs (T : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter (fun p ↦ p.1 < p.2)

lemma orderedPairs_def (T : ℕ) :
    orderedPairs T = (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).filter (fun p ↦ p.1 < p.2) :=
  rfl

@[simp, grind =]
lemma mem_orderedPairs {T : ℕ} {p : ℕ × ℕ} :
    p ∈ orderedPairs T ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ T := by
  simp only [orderedPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Twice the number of strictly ordered pairs in `{1, ..., T}` equals `T * (T - 1)`. -/
theorem two_mul_card_orderedPairs (T : ℕ) : 2 * (orderedPairs T).card = T * (T - 1) := by
  induction T with
  | zero => simp [orderedPairs_def]
  | succ n ih =>
    have hpart : orderedPairs (n + 1) =
        orderedPairs n ∪ (Finset.Icc 1 n).image (fun s ↦ (s, n + 1)) := by
      ext ⟨s, t⟩
      simp only [mem_orderedPairs, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hs, hst, ht⟩
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact Or.inr ⟨s, ⟨hs, by omega⟩, rfl, rfl⟩
        · exact Or.inl ⟨hs, hst, by omega⟩
      · rintro (⟨hs, hst, ht⟩ | ⟨x, ⟨hx1, hxn⟩, rfl, rfl⟩)
        · exact ⟨hs, hst, by omega⟩
        · exact ⟨hx1, by omega, le_rfl⟩
    have hdisj : Disjoint (orderedPairs n) ((Finset.Icc 1 n).image (fun s ↦ (s, n + 1))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_orderedPairs] at hp1
      rcases Finset.mem_image.mp hp2 with ⟨s, _, rfl⟩
      omega
    have hinj : Set.InjOn (fun s : ℕ ↦ (s, n + 1)) (Finset.Icc 1 n : Set ℕ) :=
      fun _ _ _ _ h ↦ (Prod.mk.inj h).1
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, Nat.card_Icc]
    cases n with
    | zero => simp [orderedPairs_def]
    | succ m =>
      have hcard : (m + 1) + 1 - 1 = m + 1 := by omega
      have hmul : 2 * (orderedPairs (m + 1)).card = (m + 1) * m := by simpa using ih
      rw [hcard]
      calc
        2 * ((orderedPairs (m + 1)).card + (m + 1))
            = 2 * (orderedPairs (m + 1)).card + 2 * (m + 1) := by ring
        _ = (m + 1) * m + 2 * (m + 1) := by rw [hmul]
        _ = (m + 1 + 1) * (m + 1) := by ring

/-- The number of strictly ordered pairs in `{1, ..., T}` equals `T * (T - 1) / 2`. -/
@[simp, grind =]
theorem card_orderedPairs (T : ℕ) : (orderedPairs T).card = T * (T - 1) / 2 := by
  have h := two_mul_card_orderedPairs T
  omega

/-- The set `GR(𝒯)` of ordered pairs `(s, t)` (`1 ≤ s < t ≤ T`) placed in the same segment by
the change-point set `𝒯`. -/
@[expose] def groupedPairs (T : ℕ) (𝒯 : Finset ℕ) : Finset (ℕ × ℕ) :=
  (orderedPairs T).filter (fun p ↦ segIndex 𝒯 p.1 = segIndex 𝒯 p.2)

lemma groupedPairs_def (T : ℕ) (𝒯 : Finset ℕ) :
    groupedPairs T 𝒯 = (orderedPairs T).filter (fun p ↦ segIndex 𝒯 p.1 = segIndex 𝒯 p.2) :=
  rfl

@[simp, grind =]
lemma mem_groupedPairs {T : ℕ} {𝒯 : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ groupedPairs T 𝒯 ↔ p ∈ orderedPairs T ∧ segIndex 𝒯 p.1 = segIndex 𝒯 p.2 :=
  Finset.mem_filter

/-- The set `NGR(𝒯)` of ordered pairs `(s, t)` (`1 ≤ s < t ≤ T`) separated into different segments
by the change-point set `𝒯`. -/
@[expose] def nonGroupedPairs (T : ℕ) (𝒯 : Finset ℕ) : Finset (ℕ × ℕ) :=
  (orderedPairs T).filter (fun p ↦ segIndex 𝒯 p.1 ≠ segIndex 𝒯 p.2)

lemma nonGroupedPairs_def (T : ℕ) (𝒯 : Finset ℕ) :
    nonGroupedPairs T 𝒯 = (orderedPairs T).filter (fun p ↦ segIndex 𝒯 p.1 ≠ segIndex 𝒯 p.2) :=
  rfl

@[simp, grind =]
lemma mem_nonGroupedPairs {T : ℕ} {𝒯 : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ nonGroupedPairs T 𝒯 ↔ p ∈ orderedPairs T ∧ segIndex 𝒯 p.1 ≠ segIndex 𝒯 p.2 :=
  Finset.mem_filter

/-- `groupedPairs T 𝒯` and `nonGroupedPairs T 𝒯` are disjoint. -/
theorem disjoint_groupedPairs_nonGroupedPairs (T : ℕ) (𝒯 : Finset ℕ) :
    Disjoint (groupedPairs T 𝒯) (nonGroupedPairs T 𝒯) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  exact (mem_nonGroupedPairs.mp h2).2 (mem_groupedPairs.mp h1).2

/-- `groupedPairs T 𝒯` and `nonGroupedPairs T 𝒯` partition `orderedPairs T`. -/
theorem groupedPairs_union_nonGroupedPairs (T : ℕ) (𝒯 : Finset ℕ) :
    groupedPairs T 𝒯 ∪ nonGroupedPairs T 𝒯 = orderedPairs T := by
  ext p
  simp only [Finset.mem_union, mem_groupedPairs, mem_nonGroupedPairs]
  tauto

/-- The cardinalities of `groupedPairs T 𝒯` and `nonGroupedPairs T 𝒯` sum to
`(orderedPairs T).card`. -/
theorem card_groupedPairs_add_card_nonGroupedPairs (T : ℕ) (𝒯 : Finset ℕ) :
    (groupedPairs T 𝒯).card + (nonGroupedPairs T 𝒯).card = (orderedPairs T).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_groupedPairs_nonGroupedPairs T 𝒯),
    groupedPairs_union_nonGroupedPairs]

/-- The normalized Rand Index measuring the fraction of ordered pairs `(s, t)` (`1 ≤ s < t ≤ T`)
on which the segmentations induced by `T_hat` and `T_star` agree. -/
@[expose] noncomputable def randIndex (T : ℕ) (T_hat T_star : Finset ℕ) : ℝ :=
  (((groupedPairs T T_hat ∩ groupedPairs T T_star).card +
    (nonGroupedPairs T T_hat ∩ nonGroupedPairs T T_star).card : ℕ) : ℝ) /
    ((orderedPairs T).card : ℝ)

lemma randIndex_def (T : ℕ) (T_hat T_star : Finset ℕ) :
    randIndex T T_hat T_star =
      (((groupedPairs T T_hat ∩ groupedPairs T T_star).card +
        (nonGroupedPairs T T_hat ∩ nonGroupedPairs T T_star).card : ℕ) : ℝ) /
        ((orderedPairs T).card : ℝ) :=
  rfl

/-- Unnormalized Rand Index dividing the count of agreeing strictly ordered pairs by `T(T - 1)`
instead of `T(T - 1) / 2`. -/
@[expose] noncomputable def randIndexSource (T : ℕ) (T_hat T_star : Finset ℕ) : ℝ :=
  (((groupedPairs T T_hat ∩ groupedPairs T T_star).card +
    (nonGroupedPairs T T_hat ∩ nonGroupedPairs T T_star).card : ℕ) : ℝ) /
    ((T * (T - 1) : ℕ) : ℝ)

lemma randIndexSource_def (T : ℕ) (T_hat T_star : Finset ℕ) :
    randIndexSource T T_hat T_star =
      (((groupedPairs T T_hat ∩ groupedPairs T T_star).card +
        (nonGroupedPairs T T_hat ∩ nonGroupedPairs T T_star).card : ℕ) : ℝ) /
        ((T * (T - 1) : ℕ) : ℝ) :=
  rfl

private lemma agree_add_symmDiff_card (T : ℕ) (T_hat T_star : Finset ℕ) :
    (groupedPairs T T_hat ∩ groupedPairs T T_star).card +
      (nonGroupedPairs T T_hat ∩ nonGroupedPairs T T_star).card +
      (symmDiff (groupedPairs T T_hat) (groupedPairs T T_star)).card =
      (orderedPairs T).card := by
  have hd1 : Disjoint (groupedPairs T T_hat ∩ groupedPairs T T_star)
      (nonGroupedPairs T T_hat ∩ nonGroupedPairs T T_star) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_inter, mem_groupedPairs, mem_nonGroupedPairs] at h1 h2
    exact h2.1.2 h1.1.2
  have hd2 : Disjoint ((groupedPairs T T_hat ∩ groupedPairs T T_star) ∪
      (nonGroupedPairs T T_hat ∩ nonGroupedPairs T T_star))
      (symmDiff (groupedPairs T T_hat) (groupedPairs T T_star)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_union, Finset.mem_inter, mem_groupedPairs, mem_nonGroupedPairs] at h1
    simp only [Finset.mem_symmDiff, mem_groupedPairs] at h2
    tauto
  have hunion : ((groupedPairs T T_hat ∩ groupedPairs T T_star) ∪
      (nonGroupedPairs T T_hat ∩ nonGroupedPairs T T_star)) ∪
      symmDiff (groupedPairs T T_hat) (groupedPairs T T_star) = orderedPairs T := by
    ext p
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff, mem_groupedPairs,
      mem_nonGroupedPairs]
    tauto
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion]

private lemma card_orderedPairs_pos {T : ℕ} (hT : 2 ≤ T) : 0 < (orderedPairs T).card := by
  have h := two_mul_card_orderedPairs T
  have h1 : 1 ≤ T - 1 := by omega
  have hprod : 2 ≤ T * (T - 1) := by nlinarith
  omega

/-- The Rand Index is always nonnegative. -/
theorem randIndex_nonneg (T : ℕ) (T_hat T_star : Finset ℕ) :
    0 ≤ randIndex T T_hat T_star := by
  rw [randIndex_def]
  positivity

/-- The Rand Index is bounded above by `1`. -/
theorem randIndex_le_one (T : ℕ) (T_hat T_star : Finset ℕ) :
    randIndex T T_hat T_star ≤ 1 := by
  rw [randIndex_def]
  rcases eq_or_ne (orderedPairs T).card 0 with h0 | hne
  · simp [h0]
  · have hpos : (0 : ℝ) < ((orderedPairs T).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    rw [div_le_one hpos]
    have hle : (groupedPairs T T_hat ∩ groupedPairs T T_star).card +
        (nonGroupedPairs T T_hat ∩ nonGroupedPairs T T_star).card ≤ (orderedPairs T).card := by
      have h := agree_add_symmDiff_card T T_hat T_star
      omega
    exact_mod_cast hle

/-- The Rand Index is symmetric in its two change-point sets. -/
theorem randIndex_comm (T : ℕ) (T_hat T_star : Finset ℕ) :
    randIndex T T_hat T_star = randIndex T T_star T_hat := by
  simp only [randIndex_def, Finset.inter_comm]

/-- For `T ≥ 2`, the Rand Index of a change-point set with itself equals `1`. -/
theorem randIndex_self {T : ℕ} (hT : 2 ≤ T) (𝒯 : Finset ℕ) :
    randIndex T 𝒯 𝒯 = 1 := by
  have hpos : ((orderedPairs T).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (card_orderedPairs_pos hT))
  rw [randIndex_def, Finset.inter_self, Finset.inter_self,
    card_groupedPairs_add_card_nonGroupedPairs, div_self hpos]

/-- For `T ≥ 2`, `1 - randIndex T T_hat T_star` equals the normalized symmetric-difference size
between the grouped-pair sets `GR(T_hat)` and `GR(T_star)`. -/
theorem one_sub_randIndex_eq_symmDiff_div {T : ℕ} (hT : 2 ≤ T) (T_hat T_star : Finset ℕ) :
    1 - randIndex T T_hat T_star =
      ((symmDiff (groupedPairs T T_hat) (groupedPairs T T_star)).card : ℝ) /
        ((orderedPairs T).card : ℝ) := by
  have hpos : ((orderedPairs T).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (card_orderedPairs_pos hT))
  have hcard :
      ((groupedPairs T T_hat ∩ groupedPairs T T_star).card +
          (nonGroupedPairs T T_hat ∩ nonGroupedPairs T T_star).card : ℝ) +
        ((symmDiff (groupedPairs T T_hat) (groupedPairs T T_star)).card : ℝ) =
        ((orderedPairs T).card : ℝ) := by
    exact_mod_cast agree_add_symmDiff_card T T_hat T_star
  rw [randIndex_def]
  field_simp [hpos]
  push_cast
  linarith

/-- For `T ≥ 2`, the Rand dissimilarity `1 - randIndex` satisfies the triangle inequality. -/
theorem one_sub_randIndex_triangle {T : ℕ} (hT : 2 ≤ T) (T₁ T₂ T₃ : Finset ℕ) :
    1 - randIndex T T₁ T₃ ≤ (1 - randIndex T T₁ T₂) + (1 - randIndex T T₂ T₃) := by
  rw [one_sub_randIndex_eq_symmDiff_div hT, one_sub_randIndex_eq_symmDiff_div hT,
    one_sub_randIndex_eq_symmDiff_div hT, ← add_div]
  have hpos : (0 : ℝ) < ((orderedPairs T).card : ℝ) := Nat.cast_pos.mpr (card_orderedPairs_pos hT)
  rw [div_le_div_iff_of_pos_right hpos]
  have hsub : symmDiff (groupedPairs T T₁) (groupedPairs T T₃) ⊆
      symmDiff (groupedPairs T T₁) (groupedPairs T T₂) ∪
        symmDiff (groupedPairs T T₂) (groupedPairs T T₃) := fun p hp ↦ by
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hp ⊢
    tauto
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private lemma subset_of_groupedPairs_eq {T : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.Ioo 0 T) (hgr : groupedPairs T A = groupedPairs T B) : A ⊆ B := by
  intro τ hτ
  have hτ_mem : 0 < τ ∧ τ < T := Finset.mem_Ioo.mp (hA hτ)
  by_contra hnot
  have hp : (τ, τ + 1) ∈ orderedPairs T := mem_orderedPairs.mpr ⟨by omega, by omega, by omega⟩
  have hnotin : (τ, τ + 1) ∉ groupedPairs T A := by
    rw [mem_groupedPairs]
    rintro ⟨_, hseg⟩
    exact (segIndex_eq_iff_no_mem A (by omega)).mp hseg τ hτ ⟨le_rfl, by omega⟩
  have hin : (τ, τ + 1) ∈ groupedPairs T B := by
    rw [mem_groupedPairs]
    refine ⟨hp, (segIndex_eq_iff_no_mem B (by omega)).mpr (fun x hx ⟨h1, h2⟩ ↦ ?_)⟩
    exact hnot ((by omega : x = τ) ▸ hx)
  exact hnotin (hgr ▸ hin)

/-- For `T ≥ 2` and interior change-point sets `T_hat, T_star ⊆ {1, ..., T - 1}`, the Rand Index
equals `1` if and only if the two change-point sets are identical. -/
theorem randIndex_eq_one_iff {T : ℕ} (hT : 2 ≤ T) {T_hat T_star : Finset ℕ}
    (h_hat : T_hat ⊆ Finset.Ioo 0 T) (h_star : T_star ⊆ Finset.Ioo 0 T) :
    randIndex T T_hat T_star = 1 ↔ T_hat = T_star := by
  constructor
  · intro hri
    have hpos : ((orderedPairs T).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (card_orderedPairs_pos hT))
    have hsym : (symmDiff (groupedPairs T T_hat) (groupedPairs T T_star)).card = 0 := by
      have h1 := one_sub_randIndex_eq_symmDiff_div hT T_hat T_star
      rw [hri, sub_self] at h1
      exact_mod_cast (div_eq_zero_iff.mp h1.symm).resolve_right hpos
    have hgr : groupedPairs T T_hat = groupedPairs T T_star :=
      symmDiff_eq_bot.mp (Finset.card_eq_zero.mp hsym)
    exact Finset.Subset.antisymm (subset_of_groupedPairs_eq h_hat hgr)
      (subset_of_groupedPairs_eq h_star hgr.symm)
  · rintro rfl
    exact randIndex_self hT T_hat

/-- The literal source Rand Index formula equals half of the normalized Rand Index. -/
theorem randIndexSource_eq_half_randIndex (T : ℕ) (T_hat T_star : Finset ℕ) :
    randIndexSource T T_hat T_star = randIndex T T_hat T_star / 2 := by
  rw [randIndexSource_def, randIndex_def]
  have h2 : ((T * (T - 1) : ℕ) : ℝ) = 2 * ((orderedPairs T).card : ℝ) := by
    exact_mod_cast (two_mul_card_orderedPairs T).symm
  rw [h2, div_div, mul_comm]

/-- Counterexample showing that dividing agreeing ordered pairs by `T(T - 1)` yields `1/2` on
identical segmentations for every `T ≥ 2` (and never exceeds `1/2`), rather than `1`. -/
theorem erratum_randIndex_self_eq_half {T : ℕ} (hT : 2 ≤ T) (𝒯 : Finset ℕ) :
    randIndexSource T 𝒯 𝒯 = 1 / 2 := by
  rw [randIndexSource_eq_half_randIndex, randIndex_self hT]

/-! ### Meantime Error and Hausdorff Distance -/

/-- Distance from a time index `τ` to the closest element of a finite set `T_star` of change
points, defaulting to `0` when `T_star` is empty. -/
@[expose] def distToSet (τ : ℕ) (T_star : Finset ℕ) : ℝ :=
  if h : T_star.Nonempty then T_star.inf' h (fun τ_s ↦ |(τ : ℝ) - (τ_s : ℝ)|) else 0

lemma distToSet_def (τ : ℕ) (T_star : Finset ℕ) :
    distToSet τ T_star =
      if h : T_star.Nonempty then T_star.inf' h (fun τ_s ↦ |(τ : ℝ) - (τ_s : ℝ)|) else 0 :=
  rfl

/-- Distance to a finite change-point set is always nonnegative. -/
theorem distToSet_nonneg (τ : ℕ) (T_star : Finset ℕ) : 0 ≤ distToSet τ T_star := by
  rw [distToSet_def]
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).mpr (fun _ _ ↦ abs_nonneg _)
  · exact le_rfl

/-- For a nonempty change-point set `T_star`, `distToSet τ T_star = 0` if and only if
`τ ∈ T_star`. -/
theorem distToSet_eq_zero_iff {τ : ℕ} {T_star : Finset ℕ} (h : T_star.Nonempty) :
    distToSet τ T_star = 0 ↔ τ ∈ T_star := by
  rw [distToSet_def, dite_eq_left h]
  constructor
  · intro h0
    rcases Finset.exists_mem_eq_inf' h (fun τ_s ↦ |(τ : ℝ) - (τ_s : ℝ)|) with ⟨τ_s, hmem, heq⟩
    rw [h0] at heq
    have hnat : τ = τ_s := by exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp heq.symm)
    exact hnat ▸ hmem
  · intro hmem
    refine le_antisymm ?_ ((Finset.le_inf'_iff h _).mpr (fun _ _ ↦ abs_nonneg _))
    calc
      T_star.inf' h (fun τ_s ↦ |(τ : ℝ) - (τ_s : ℝ)|) ≤ |(τ : ℝ) - (τ : ℝ)| :=
        Finset.inf'_le _ hmem
      _ = 0 := by simp

/-- The meantime error `MT(T_hat, T_star)` giving the average distance from each estimated change
point in `T_hat` to its closest true change point in `T_star`. -/
@[expose] noncomputable def meantimeError (T_hat T_star : Finset ℕ) : ℝ :=
  (∑ τ ∈ T_hat, distToSet τ T_star) / (T_hat.card : ℝ)

lemma meantimeError_def (T_hat T_star : Finset ℕ) :
    meantimeError T_hat T_star = (∑ τ ∈ T_hat, distToSet τ T_star) / (T_hat.card : ℝ) :=
  rfl

/-- Directed Hausdorff distance `sup_{a ∈ A} dist(a, B)` between finite subsets of `ℕ`, defaulting
to `0` when `A` is empty. -/
@[expose] def directedHausdorffDist (A B : Finset ℕ) : ℝ :=
  if hA : A.Nonempty then A.sup' hA (fun a ↦ distToSet a B) else 0

lemma directedHausdorffDist_def (A B : Finset ℕ) :
    directedHausdorffDist A B =
      if hA : A.Nonempty then A.sup' hA (fun a ↦ distToSet a B) else 0 :=
  rfl

/-- Symmetric Hausdorff distance between two finite subsets of `ℕ`. -/
@[expose] def hausdorffDist (T_hat T_star : Finset ℕ) : ℝ :=
  max (directedHausdorffDist T_hat T_star) (directedHausdorffDist T_star T_hat)

lemma hausdorffDist_def (T_hat T_star : Finset ℕ) :
    hausdorffDist T_hat T_star =
      max (directedHausdorffDist T_hat T_star) (directedHausdorffDist T_star T_hat) :=
  rfl

/-- Meantime error is always nonnegative. -/
theorem meantimeError_nonneg (T_hat T_star : Finset ℕ) : 0 ≤ meantimeError T_hat T_star := by
  rw [meantimeError_def]
  exact div_nonneg (Finset.sum_nonneg (fun τ _ ↦ distToSet_nonneg τ T_star)) (Nat.cast_nonneg _)

/-- Meantime error vanishes when comparing a change-point set to itself. -/
@[simp, grind =]
theorem meantimeError_self (𝒯 : Finset ℕ) : meantimeError 𝒯 𝒯 = 0 := by
  rw [meantimeError_def]
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [Finset.sum_eq_zero (fun τ hτ ↦ (distToSet_eq_zero_iff hne).mpr hτ), zero_div]

/-- For nonempty sets `T_hat` and `T_star`, the meantime error vanishes if and only if every
estimated change point is a true change point (`T_hat ⊆ T_star`). -/
theorem meantimeError_eq_zero_iff {T_hat T_star : Finset ℕ}
    (h_hat : T_hat.Nonempty) (h_star : T_star.Nonempty) :
    meantimeError T_hat T_star = 0 ↔ T_hat ⊆ T_star := by
  have hcard : (T_hat.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h_hat.card_pos)
  rw [meantimeError_def, div_eq_zero_iff]
  simp only [hcard, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun τ _ ↦ distToSet_nonneg τ T_star)]
  exact ⟨fun h τ hτ ↦ (distToSet_eq_zero_iff h_star).mp (h τ hτ),
    fun hsub τ hτ ↦ (distToSet_eq_zero_iff h_star).mpr (hsub hτ)⟩

/-- Under-prediction drawback of meantime error: there exist nonempty sets `T_hat ⊂ T_star` with
zero meantime error (`meantimeError T_hat T_star = 0`) despite strictly positive annotation error
(`0 < annotationError T_hat T_star`). -/
theorem exists_strict_subset_meantimeError_zero :
    ∃ T_hat T_star : Finset ℕ, T_hat.Nonempty ∧ T_hat ⊂ T_star ∧
      meantimeError T_hat T_star = 0 ∧ 0 < annotationError T_hat T_star := by
  refine ⟨{1}, {1, 2}, by simp, ?_, ?_, ?_⟩
  · rw [Finset.ssubset_iff_of_subset (by decide)]
    exact ⟨2, by decide, by decide⟩
  · exact (meantimeError_eq_zero_iff (by simp) (by simp)).mpr (by decide)
  · simp [annotationError_def]

/-- For any nonempty estimated change-point set `T_hat`, the meantime error is bounded above by the
Hausdorff distance. -/
theorem meantimeError_le_hausdorffDist {T_hat T_star : Finset ℕ} (h_hat : T_hat.Nonempty) :
    meantimeError T_hat T_star ≤ hausdorffDist T_hat T_star := by
  have hpos : (0 : ℝ) < (T_hat.card : ℝ) := Nat.cast_pos.mpr h_hat.card_pos
  rw [meantimeError_def, div_le_iff₀ hpos]
  calc
    ∑ τ ∈ T_hat, distToSet τ T_star ≤
        ∑ _τ ∈ T_hat, directedHausdorffDist T_hat T_star := by
      refine Finset.sum_le_sum (fun τ hτ ↦ ?_)
      rw [directedHausdorffDist_def, dite_eq_left h_hat]
      exact Finset.le_sup' (fun a ↦ distToSet a T_star) hτ
    _ = directedHausdorffDist T_hat T_star * (T_hat.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ hausdorffDist T_hat T_star * (T_hat.card : ℝ) := by
      rw [hausdorffDist_def]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hpos)

/-! ### True Positives, Precision, Recall, and F1-Score -/

/-- The set `TP(T_hat, T_star)` of true change points lying strictly within distance `ε` of some
estimated change point. -/
@[expose] noncomputable def truePositives (ε : ℝ) (T_hat T_star : Finset ℕ) : Finset ℕ := by
  classical
  exact T_star.filter (fun τ_s ↦ ∃ τ_h ∈ T_hat, |(τ_s : ℝ) - (τ_h : ℝ)| < ε)

@[simp, grind =]
lemma mem_truePositives {ε : ℝ} {T_hat T_star : Finset ℕ} {τ_s : ℕ} :
    τ_s ∈ truePositives ε T_hat T_star ↔
      τ_s ∈ T_star ∧ ∃ τ_h ∈ T_hat, |(τ_s : ℝ) - (τ_h : ℝ)| < ε := by
  classical
  simp [truePositives]

/-- Precision `|TP(T_hat, T_star)| / |T_hat|` at acceptance radius `ε`. -/
@[expose] noncomputable def precision (ε : ℝ) (T_hat T_star : Finset ℕ) : ℝ :=
  ((truePositives ε T_hat T_star).card : ℝ) / (T_hat.card : ℝ)

lemma precision_def (ε : ℝ) (T_hat T_star : Finset ℕ) :
    precision ε T_hat T_star = ((truePositives ε T_hat T_star).card : ℝ) / (T_hat.card : ℝ) :=
  rfl

/-- Recall `|TP(T_hat, T_star)| / |T_star|` at acceptance radius `ε`. -/
@[expose] noncomputable def recallScore (ε : ℝ) (T_hat T_star : Finset ℕ) : ℝ :=
  ((truePositives ε T_hat T_star).card : ℝ) / (T_star.card : ℝ)

lemma recallScore_def (ε : ℝ) (T_hat T_star : Finset ℕ) :
    recallScore ε T_hat T_star = ((truePositives ε T_hat T_star).card : ℝ) / (T_star.card : ℝ) :=
  rfl

/-- The F1-score, defined as the harmonic mean `2pr / (p + r)` when `p + r ≠ 0` and `0`
otherwise. -/
@[expose] noncomputable def f1Score (p r : ℝ) : ℝ :=
  if p + r = 0 then 0 else 2 * p * r / (p + r)

lemma f1Score_def (p r : ℝ) :
    f1Score p r = if p + r = 0 then 0 else 2 * p * r / (p + r) :=
  rfl

private lemma truePositives_subset_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (T_hat T_star : Finset ℕ) :
    truePositives ε₁ T_hat T_star ⊆ truePositives ε₂ T_hat T_star := fun τ hτ ↦ by
  rw [mem_truePositives] at hτ ⊢
  rcases hτ with ⟨hmem, τ_h, hτ_h, hdist⟩
  exact ⟨hmem, τ_h, hτ_h, lt_of_lt_of_le hdist hε⟩

/-- Recall is always nonnegative. -/
theorem recall_nonneg (ε : ℝ) (T_hat T_star : Finset ℕ) : 0 ≤ recallScore ε T_hat T_star := by
  rw [recallScore_def]
  positivity

/-- Recall is always bounded above by `1`. -/
theorem recall_le_one (ε : ℝ) (T_hat T_star : Finset ℕ) : recallScore ε T_hat T_star ≤ 1 := by
  rw [recallScore_def]
  rcases T_star.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hpos : (0 : ℝ) < (T_star.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_le_card (fun τ hτ ↦ (mem_truePositives.mp hτ).1)

/-- Recall is monotone nondecreasing in the tolerance radius `ε`. -/
theorem recall_mono_eps {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (T_hat T_star : Finset ℕ) :
    recallScore ε₁ T_hat T_star ≤ recallScore ε₂ T_hat T_star := by
  rw [recallScore_def, recallScore_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (truePositives_subset_mono hε T_hat T_star)))
    (Nat.cast_nonneg _)

/-- Precision is always nonnegative. -/
theorem precision_nonneg (ε : ℝ) (T_hat T_star : Finset ℕ) : 0 ≤ precision ε T_hat T_star := by
  rw [precision_def]
  positivity

/-- Precision is monotone nondecreasing in the tolerance radius `ε`. -/
theorem precision_mono_eps {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (T_hat T_star : Finset ℕ) :
    precision ε₁ T_hat T_star ≤ precision ε₂ T_hat T_star := by
  rw [precision_def, precision_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (truePositives_subset_mono hε T_hat T_star)))
    (Nat.cast_nonneg _)

/-- Counterexample showing that without a `2ε`-separation or one-to-one matching requirement on
`truePositives`, the single predicted change point `{5}` matches both true change points `{4, 6}`
at radius `ε = 2`, giving `precision 2 {5} {4, 6} = 2 > 1`. -/
theorem erratum_precision_gt_one : precision 2 {5} {4, 6} = 2 := by
  have htp : truePositives 2 {5} {4, 6} = {4, 6} := by
    ext τ
    rw [mem_truePositives]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact ⟨Or.inl rfl, 5, rfl, by norm_num⟩
    · exact ⟨Or.inr rfl, 5, rfl, by norm_num⟩
  rw [precision_def, htp]
  norm_num

/-- Sharp repaired precision bound: if any two distinct true change points are separated by at
least `2ε`, then each estimated change point can match at most one true change point, so
`|TP(T_hat, T_star)| ≤ |T_hat|` and `precision ε T_hat T_star ≤ 1`. -/
theorem precision_le_one_of_separated {ε : ℝ} {T_hat T_star : Finset ℕ}
    (hsep : ∀ a ∈ T_star, ∀ b ∈ T_star, a ≠ b → 2 * ε ≤ |(a : ℝ) - (b : ℝ)|) :
    (truePositives ε T_hat T_star).card ≤ T_hat.card ∧ precision ε T_hat T_star ≤ 1 := by
  classical
  have hcard : (truePositives ε T_hat T_star).card ≤ T_hat.card := by
    choose f hf_mem hf_dist using
      fun τ (hτ : τ ∈ truePositives ε T_hat T_star) ↦ (mem_truePositives.mp hτ).2
    refine Finset.card_le_card_of_injOn (fun τ ↦ if h : τ ∈ truePositives ε T_hat T_star then
      f τ h else 0) ?_ ?_
    · intro τ hτ
      have hτ' : τ ∈ truePositives ε T_hat T_star := hτ
      simpa [hτ'] using hf_mem τ hτ'
    · intro a ha b hb hab
      have ha' : a ∈ truePositives ε T_hat T_star := ha
      have hb' : b ∈ truePositives ε T_hat T_star := hb
      simp only [ha', hb', ↓reduceDIte] at hab
      by_contra hne
      have hsep_ab : 2 * ε ≤ |(a : ℝ) - (b : ℝ)| :=
        hsep a (mem_truePositives.mp ha').1 b (mem_truePositives.mp hb').1 hne
      have hda : |(a : ℝ) - (f a ha' : ℝ)| < ε := hf_dist a ha'
      have hdb : |(b : ℝ) - (f a ha' : ℝ)| < ε := hab ▸ hf_dist b hb'
      have htri : |(a : ℝ) - (b : ℝ)| ≤
          |(a : ℝ) - (f a ha' : ℝ)| + |(b : ℝ) - (f a ha' : ℝ)| := by
        have hsub : (a : ℝ) - (b : ℝ) =
            ((a : ℝ) - (f a ha' : ℝ)) - ((b : ℝ) - (f a ha' : ℝ)) := by ring
        rw [hsub]
        exact abs_sub _ _
      linarith
  refine ⟨hcard, ?_⟩
  rw [precision_def]
  rcases T_hat.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hne.card_pos)]
    exact_mod_cast hcard

/-- The F1-score is nonnegative for nonnegative precision and recall. -/
theorem f1Score_nonneg {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) : 0 ≤ f1Score p r := by
  rw [f1Score_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- The F1-score is bounded above by `1` whenever `0 ≤ p ≤ 1` and `0 ≤ r ≤ 1`. -/
theorem f1Score_le_one {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    f1Score p r ≤ 1 := by
  rw [f1Score_def]
  split_ifs with h0
  · norm_num
  · rw [div_le_one (lt_of_le_of_ne (by linarith) (Ne.symm h0))]
    nlinarith

/-- The F1-score is symmetric in precision and recall. -/
theorem f1Score_comm (p r : ℝ) : f1Score p r = f1Score r p := by
  simp only [f1Score_def, add_comm, mul_right_comm]

/-- For nonnegative `p` and `r`, `f1Score p r ≤ max p r`. -/
theorem f1Score_le_max {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) : f1Score p r ≤ max p r := by
  rw [f1Score_def]
  split_ifs with h0
  · exact le_trans hp (le_max_left p r)
  · rw [div_le_iff₀ (lt_of_le_of_ne (by linarith) (Ne.symm h0))]
    rcases le_total p r with hle | hle
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hle]; nlinarith

/-- For nonnegative `p` and `r`, `min p r ≤ f1Score p r`. -/
theorem min_le_f1Score {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) : min p r ≤ f1Score p r := by
  rw [f1Score_def]
  split_ifs with h0
  · have hp0 : p = 0 := by linarith
    simp [hp0, hr]
  · rw [le_div_iff₀ (lt_of_le_of_ne (by linarith) (Ne.symm h0))]
    rcases le_total p r with hle | hle
    · rw [min_eq_left hle]; nlinarith
    · rw [min_eq_right hle]; nlinarith

/-- For `p, r ∈ [0, 1]`, the F1-score equals `1` if and only if both `p = 1` and `r = 1`. -/
theorem f1Score_eq_one_iff {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    f1Score p r = 1 ↔ p = 1 ∧ r = 1 := by
  constructor
  · intro hf
    rw [f1Score_def] at hf
    split_ifs at hf with h0
    · norm_num at hf
    · have hpos : 0 < p + r := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have heq : 2 * p * r = p + r := (div_eq_one_iff_eq (ne_of_gt hpos)).mp hf
      have ha : 0 ≤ (1 - p) * r := by nlinarith
      have hb : 0 ≤ (1 - r) * p := by nlinarith
      have ha0 : (1 - p) * r = 0 := by linarith
      rcases mul_eq_zero.mp ha0 with h1p | hr0'
      · have hp' : p = 1 := by linarith
        rw [hp'] at heq
        exact ⟨hp', by linarith⟩
      · rw [hr0'] at heq
        linarith
  · rintro ⟨rfl, rfl⟩
    rw [f1Score_def]
    norm_num

/-- For nonempty change-point sets `T_hat` and `T_star`, the F1-score of precision and recall
equals `2 |TP(T_hat, T_star)| / (|T_hat| + |T_star|)`. -/
theorem f1Score_precision_recall_eq {ε : ℝ} {T_hat T_star : Finset ℕ}
    (h_hat : T_hat.Nonempty) (h_star : T_star.Nonempty) :
    f1Score (precision ε T_hat T_star) (recallScore ε T_hat T_star) =
      2 * ((truePositives ε T_hat T_star).card : ℝ) /
        ((T_hat.card + T_star.card : ℕ) : ℝ) := by
  have h1 : (T_hat.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h_hat.card_pos)
  have h2 : (T_star.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h_star.card_pos)
  have h12 : (T_hat.card : ℝ) + (T_star.card : ℝ) ≠ 0 := by
    have hpos1 : (0 : ℝ) < (T_hat.card : ℝ) := Nat.cast_pos.mpr h_hat.card_pos
    have hpos2 : (0 : ℝ) < (T_star.card : ℝ) := Nat.cast_pos.mpr h_star.card_pos
    linarith
  rw [f1Score_def, precision_def, recallScore_def]
  rcases eq_or_ne (truePositives ε T_hat T_star).card 0 with htp | htp
  · simp [htp]
  · have htp_r : ((truePositives ε T_hat T_star).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htp
    have hsum_ne :
        ((truePositives ε T_hat T_star).card : ℝ) / (T_hat.card : ℝ) +
          ((truePositives ε T_hat T_star).card : ℝ) / (T_star.card : ℝ) ≠ 0 := by
      have hpos1 : (0 : ℝ) < (T_hat.card : ℝ) := Nat.cast_pos.mpr h_hat.card_pos
      have hpos2 : (0 : ℝ) < (T_star.card : ℝ) := Nat.cast_pos.mpr h_star.card_pos
      have hpostp : (0 : ℝ) < ((truePositives ε T_hat T_star).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero htp)
      exact ne_of_gt (by positivity)
    rw [ite_eq_right hsum_ne]
    push_cast
    field_simp [h1, h2, h12, htp_r]
    ring

/-- When `T ≥ 2`, `𝒯` is nonempty, and `ε > 0`, predicting `𝒯` without error achieves the optimal
value on all evaluation metrics simultaneously. -/
theorem perfect_prediction_metrics {T : ℕ} {𝒯 : Finset ℕ} {ε : ℝ}
    (hT : 2 ≤ T) (hne : 𝒯.Nonempty) (hε : 0 < ε) :
    annotationError 𝒯 𝒯 = 0 ∧ meantimeError 𝒯 𝒯 = 0 ∧
      precision ε 𝒯 𝒯 = 1 ∧ recallScore ε 𝒯 𝒯 = 1 ∧
      f1Score (precision ε 𝒯 𝒯) (recallScore ε 𝒯 𝒯) = 1 ∧ randIndex T 𝒯 𝒯 = 1 := by
  have htp : truePositives ε 𝒯 𝒯 = 𝒯 := by
    ext τ
    rw [mem_truePositives]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, τ, h, by simpa using hε⟩⟩
  have hcard : (𝒯.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hne.card_pos)
  have hprec : precision ε 𝒯 𝒯 = 1 := by rw [precision_def, htp, div_self hcard]
  have hrec : recallScore ε 𝒯 𝒯 = 1 := by rw [recallScore_def, htp, div_self hcard]
  refine ⟨annotationError_self 𝒯, meantimeError_self 𝒯, hprec, hrec, ?_, randIndex_self hT 𝒯⟩
  rw [hprec, hrec, f1Score_def]
  norm_num

/-! ### Piecewise Aggregate Approximation (PAA) and Damped Oscillations -/

/-- Piecewise Aggregate Approximation (PAA) with window length `w`, mapping a discrete signal
`y : ℕ → ℝ` to the sequence of block averages over consecutive windows `[k * w, (k + 1) * w)`. -/
@[expose] noncomputable def paa (w : ℕ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range w, y (k * w + i)) / (w : ℝ)

lemma paa_def (w : ℕ) (y : ℕ → ℝ) (k : ℕ) :
    paa w y k = (∑ i ∈ Finset.range w, y (k * w + i)) / (w : ℝ) :=
  rfl

/-- PAA preserves constant signals whenever the window size `w` is positive. -/
@[simp]
theorem paa_const {w : ℕ} (hw : 0 < w) (c : ℝ) (k : ℕ) :
    paa w (fun _ ↦ c) k = c := by
  have hw' : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hw)
  rw [paa_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ c hw']

/-- PAA is additive in the input signal. -/
theorem paa_add (w : ℕ) (y z : ℕ → ℝ) (k : ℕ) :
    paa w (fun t ↦ y t + z t) k = paa w y k + paa w z k := by
  simp only [paa_def, Finset.sum_add_distrib, add_div]

/-- PAA is homogeneous with respect to scalar multiplication. -/
theorem paa_const_mul (w : ℕ) (c : ℝ) (y : ℕ → ℝ) (k : ℕ) :
    paa w (fun t ↦ c * y t) k = c * paa w y k := by
  simp only [paa_def, ← Finset.mul_sum, mul_div_assoc]

private lemma sum_blocks_eq_sum_range (w : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range w, f (k * w + i) =
      ∑ t ∈ Finset.range (m * w), f t := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

/-- Sum conservation for PAA: summing the first `m` window averages weighted by `w` recovers the
exact sum of the first `m * w` samples of `y`. -/
theorem paa_sum_eq {w : ℕ} (hw : 0 < w) (y : ℕ → ℝ) (m : ℕ) :
    (w : ℝ) * ∑ k ∈ Finset.range m, paa w y k = ∑ t ∈ Finset.range (m * w), y t := by
  have hw' : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hw)
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range m,
      (w : ℝ) * paa w y k = ∑ i ∈ Finset.range w, y (k * w + i) := fun k _ ↦ by
    rw [paa_def, mul_div_cancel₀ _ hw']
  rw [Finset.sum_congr rfl hterm, sum_blocks_eq_sum_range]

/-- Variance contraction for PAA: for any reference level `μ`, the `w`-weighted squared deviation of
the PAA sequence around `μ` is bounded above by the squared deviation of the original signal. -/
theorem paa_variance_contraction {w : ℕ} (hw : 0 < w) (y : ℕ → ℝ) (m : ℕ) (μ : ℝ) :
    ∑ k ∈ Finset.range m, (w : ℝ) * (paa w y k - μ) ^ 2 ≤
      ∑ t ∈ Finset.range (m * w), (y t - μ) ^ 2 := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hw_ne : (w : ℝ) ≠ 0 := ne_of_gt hw_pos
  have hblock : ∀ k, (w : ℝ) * (paa w y k - μ) ^ 2 ≤
      ∑ i ∈ Finset.range w, (y (k * w + i) - μ) ^ 2 := fun k ↦ by
    have hdiff : paa w y k - μ = (∑ i ∈ Finset.range w, (y (k * w + i) - μ)) / (w : ℝ) := by
      rw [paa_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ μ hw_ne]
    rw [hdiff, div_pow]
    have hcs : (∑ i ∈ Finset.range w, (y (k * w + i) - μ)) ^ 2 ≤
        (w : ℝ) * ∑ i ∈ Finset.range w, (y (k * w + i) - μ) ^ 2 := by
      simpa [Finset.card_range] using
        sq_sum_le_card_mul_sum_sq (s := Finset.range w) (f := fun i ↦ y (k * w + i) - μ)
    have hsimp : (w : ℝ) * ((∑ i ∈ Finset.range w, (y (k * w + i) - μ)) ^ 2 / (w : ℝ) ^ 2) =
        (∑ i ∈ Finset.range w, (y (k * w + i) - μ)) ^ 2 / (w : ℝ) := by
      field_simp [hw_ne]
    rw [hsimp, div_le_iff₀ hw_pos]
    linarith
  rw [← sum_blocks_eq_sum_range w (fun t ↦ (y t - μ) ^ 2) m]
  exact Finset.sum_le_sum (fun k _ ↦ hblock k)

/-- Damped oscillation model `y(t) = exp(-d * t) * cos(t)`. -/
@[expose] noncomputable def dampedOscillation (d : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-d * t) * Real.cos t

lemma dampedOscillation_def (d t : ℝ) :
    dampedOscillation d t = Real.exp (-d * t) * Real.cos t :=
  rfl

/-- The magnitude of the damped oscillation is bounded by the exponential envelope
`exp(-d * t)`. -/
theorem abs_dampedOscillation_le (d t : ℝ) : |dampedOscillation d t| ≤ Real.exp (-d * t) := by
  rw [dampedOscillation_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-d * t) * |Real.cos t| ≤ Real.exp (-d * t) * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-d * t) := mul_one _

/-- For strictly positive damping `d > 0`, the damped oscillation converges to `0` as
`t → +∞`. -/
theorem tendsto_dampedOscillation_zero {d : ℝ} (hd : 0 < d) :
    Filter.Tendsto (dampedOscillation d) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-d * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hd) Filter.tendsto_id)
  refine squeeze_zero_norm (fun t ↦ ?_) hexp
  simpa [Real.norm_eq_abs] using abs_dampedOscillation_le d t

end ChangePoint

end Papers.arxiv_2106_09691

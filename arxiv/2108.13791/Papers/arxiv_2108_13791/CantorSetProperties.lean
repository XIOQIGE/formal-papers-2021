module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihang Liu, Wilfredo O. Urbina, "On the
   Cantor set and the Cantor-Lebesgue functions", arXiv:2108.13791 (v1),
   https://arxiv.org/abs/2108.13791. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.CantorSet
public import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet
public import PaperLib.MeasureTheory.Constructions.CantorMeasure
public import PaperLib.SetTheory.Descriptive.LuzinSet

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cantor Ternary Set: Construction, Topology, Measure, Self-Similarity, and Dimension

This module formalizes the iterative middle-thirds construction and foundational topological,
measure-theoretic, cardinal, self-similarity, and Hausdorff-dimension properties of the Cantor
ternary set `cantorSet`.

## Main declarations

- Explicit pre-Cantor approximations and cylindrical decomposition:
  `preCantorSet_zero_eq`, `preCantorSet_one_eq`, `preCantorSet_two_eq`, `preCantorSet_three_eq`,
  `preCantorSet_eq_iUnion_cantorCylinder`, `card_cantorWords`, `pairwise_disjoint_cantorCylinder`,
  `volume_cantorCylinder_eq`.
- Nonemptiness, preserved subinterval endpoints, and triadic rational representation:
  `cantorSet_nonempty`, `zero_mem_cantorSet'`, `one_mem_cantorSet'`,
  `cantorWordVal_snoc_false`, `cantorWordVal_snoc_true_right`,
  `cantorWordVal_mem_preCantorSet`, `cantorWordVal_add_inv_pow_mem_preCantorSet`,
  `cantorWordVal_mem_cantorSet'`, `cantorWordVal_right_mem_cantorSet`,
  `exists_nat_div_three_pow_eq_cantorWordVal`,
  `exists_nat_div_three_pow_eq_cantorWordVal_right`.
- Closedness, boundedness, compactness, and perfection:
  `cantorSet_isClosed`, `cantorSet_isBounded`, `cantorSet_isCompact`,
  `exists_endpoint_dist_lt`, `cantorSet_perfect`.
- Nowhere-denseness, Lebesgue measure zero, and continuum cardinality:
  `not_Icc_subset_cantorSet`, `not_Ioo_subset_cantorSet`, `cantorSet_isNowhereDense`,
  `volume_preCantorSet_eq`, `volume_cantorSet_eq_zero`, `volume_Icc_sdiff_cantorSet`,
  `tsum_removed_intervals_length`, `cantorSet_card_eq_continuum`, `cantorSet_uncountable`.
- Self-similarity and Hausdorff dimension:
  `image_mul_three_preCantorSet_one`, `cantorSet_selfSimilar`, `image_mul_three_cantorSet`,
  `cantorSet_inter_Icc_zero_one_third`, `cantorSet_inter_Icc_two_thirds_one`,
  `three_rpow_cantorDim_eq_two`, `cantorSet_hausdorffDim`.

## Source correspondence

- Formalizes the middle-thirds construction, basic properties, self-similarity, and Hausdorff
  dimension of the Cantor ternary set from Section 1 of Lihang Liu and Wilfredo O. Urbina,
  *On the Cantor set and the Cantor-Lebesgue functions* (`arXiv:2108.13791v1`).
-/

@[expose] public section

namespace Papers.arxiv_2108_13791

open Filter Metric Real Set
open scoped Cardinal ENNReal Topology

/-! ### Iterative Middle-Thirds Construction and Cylindrical Decomposition -/

section Construction

private lemma image_div_three_Icc (a b : ℝ) :
    (· / 3) '' Set.Icc a b = Set.Icc (a / 3) (b / 3) := by
  ext x
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨3 * x, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rintro ⟨y, ⟨h1, h2⟩, rfl⟩
  exact ⟨by linarith, by linarith⟩

private lemma image_two_add_div_three_Icc (a b : ℝ) :
    (fun x ↦ (2 + x) / 3) '' Set.Icc a b = Set.Icc ((2 + a) / 3) ((2 + b) / 3) := by
  ext x
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨3 * x - 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rintro ⟨y, ⟨h1, h2⟩, rfl⟩
  exact ⟨by linarith, by linarith⟩

/-- The order-$0$ pre-Cantor set is the closed unit interval $[0, 1]$. -/
theorem preCantorSet_zero_eq : preCantorSet 0 = Set.Icc (0 : ℝ) 1 :=
  preCantorSet_zero

/-- The order-$1$ pre-Cantor set is $[0, 1/3] \cup [2/3, 1]$. -/
theorem preCantorSet_one_eq :
    preCantorSet 1 = Set.Icc (0 : ℝ) (1 / 3) ∪ Set.Icc (2 / 3) 1 := by
  rw [preCantorSet_succ, preCantorSet_zero, image_div_three_Icc, image_two_add_div_three_Icc]
  norm_num

/-- The order-$2$ pre-Cantor set is $[0, 1/9] \cup [2/9, 1/3] \cup [2/3, 7/9] \cup [8/9, 1]$. -/
theorem preCantorSet_two_eq :
    preCantorSet 2 =
      Set.Icc (0 : ℝ) (1 / 9) ∪ Set.Icc (2 / 9) (1 / 3) ∪
      Set.Icc (2 / 3) (7 / 9) ∪ Set.Icc (8 / 9) 1 := by
  rw [preCantorSet_succ, preCantorSet_one_eq]
  simp only [Set.image_union, image_div_three_Icc, image_two_add_div_three_Icc, ← Set.union_assoc]
  norm_num

/-- The order-$3$ pre-Cantor set is the union of eight closed intervals of length $1/27$. -/
theorem preCantorSet_three_eq :
    preCantorSet 3 =
      Set.Icc (0 : ℝ) (1 / 27) ∪ Set.Icc (2 / 27) (1 / 9) ∪
      Set.Icc (2 / 9) (7 / 27) ∪ Set.Icc (8 / 27) (1 / 3) ∪
      Set.Icc (2 / 3) (19 / 27) ∪ Set.Icc (20 / 27) (7 / 9) ∪
      Set.Icc (8 / 9) (25 / 27) ∪ Set.Icc (26 / 27) 1 := by
  rw [preCantorSet_succ, preCantorSet_two_eq]
  simp only [Set.image_union, image_div_three_Icc, image_two_add_div_three_Icc, ← Set.union_assoc]
  norm_num

private lemma cantorWordVal_cons {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    MeasureTheory.cantorWordVal (Fin.cons b w) =
      ((if b then (2 : ℝ) else 0) + MeasureTheory.cantorWordVal w) / 3 := by
  rw [MeasureTheory.cantorWordVal_def, MeasureTheory.cantorWordVal_def, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, zero_add, pow_one, Fin.cons_succ, Fin.val_succ,
    Finset.sum_div, add_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ, div_div]

private lemma image_div_three_cantorCylinder {n : ℕ} (w : Fin n → Bool) :
    (· / 3) '' MeasureTheory.cantorCylinder w =
      MeasureTheory.cantorCylinder (Fin.cons false w) := by
  rw [MeasureTheory.cantorCylinder_def, MeasureTheory.cantorCylinder_def, image_div_three_Icc,
    cantorWordVal_cons false w]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  congr 1
  rw [pow_succ]
  ring

private lemma image_two_add_div_three_cantorCylinder {n : ℕ} (w : Fin n → Bool) :
    (fun x ↦ (2 + x) / 3) '' MeasureTheory.cantorCylinder w =
      MeasureTheory.cantorCylinder (Fin.cons true w) := by
  rw [MeasureTheory.cantorCylinder_def, MeasureTheory.cantorCylinder_def,
    image_two_add_div_three_Icc, cantorWordVal_cons true w]
  simp only [↓reduceIte]
  congr 1
  rw [pow_succ]
  ring

/-- The order-$n$ pre-Cantor set is the union of the level-$n$ closed ternary cylinders. -/
theorem preCantorSet_eq_iUnion_cantorCylinder (n : ℕ) :
    preCantorSet n = ⋃ w : Fin n → Bool, MeasureTheory.cantorCylinder w := by
  induction n with
  | zero =>
    ext x
    simp only [preCantorSet_zero, Set.mem_iUnion]
    exact ⟨fun hx ↦ ⟨Fin.elim0, by simpa [MeasureTheory.cantorCylinder_zero] using hx⟩,
      fun ⟨w, hw⟩ ↦ by simpa [MeasureTheory.cantorCylinder_zero] using hw⟩
  | succ n ih =>
    rw [preCantorSet_succ, ih, Set.image_iUnion, Set.image_iUnion]
    simp_rw [image_div_three_cantorCylinder, image_two_add_div_three_cantorCylinder]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    refine ⟨?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
      · exact ⟨Fin.cons false w, hw⟩
      · exact ⟨Fin.cons true w, hw⟩
    · have hcons : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
      rw [← hcons] at hu
      cases h0 : u 0 with
      | false => exact Or.inl ⟨Fin.tail u, h0 ▸ hu⟩
      | true => exact Or.inr ⟨Fin.tail u, h0 ▸ hu⟩

/-- There are $2^n$ binary words of length $n$ indexing the subintervals of `preCantorSet n`. -/
theorem card_cantorWords (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The level-$n$ closed ternary cylinders forming `preCantorSet n` are pairwise disjoint. -/
theorem pairwise_disjoint_cantorCylinder (n : ℕ) :
    Pairwise fun w₁ w₂ : Fin n → Bool ↦
      Disjoint (MeasureTheory.cantorCylinder w₁) (MeasureTheory.cantorCylinder w₂) :=
  fun _ _ hne ↦ MeasureTheory.disjoint_cantorCylinder_of_ne hne

/-- Each level-$n$ ternary cylinder has Lebesgue measure $1 / 3^n$. -/
theorem volume_cantorCylinder_eq (n : ℕ) (w : Fin n → Bool) :
    MeasureTheory.volume (MeasureTheory.cantorCylinder w) = ENNReal.ofReal (1 / 3 ^ n) := by
  rw [MeasureTheory.cantorCylinder_def, Real.volume_Icc, add_sub_cancel_left, one_div]

end Construction

/-! ### Subinterval Endpoints and Triadic Rationals -/

section Endpoints

private lemma cantorWordVal_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    MeasureTheory.cantorWordVal (Fin.snoc w b) =
      MeasureTheory.cantorWordVal w + (if b then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1) := by
  rw [MeasureTheory.cantorWordVal_def, MeasureTheory.cantorWordVal_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]

/-- Appending `false` preserves the left endpoint of a level-$n$ ternary cylinder. -/
@[simp, grind =]
theorem cantorWordVal_snoc_false (n : ℕ) (w : Fin n → Bool) :
    MeasureTheory.cantorWordVal (Fin.snoc w false) = MeasureTheory.cantorWordVal w := by
  rw [cantorWordVal_snoc]
  simp

/-- Appending `true` preserves the right endpoint of a level-$n$ ternary cylinder. -/
theorem cantorWordVal_snoc_true_right (n : ℕ) (w : Fin n → Bool) :
    MeasureTheory.cantorWordVal (Fin.snoc w true) + ((3 : ℝ) ^ (n + 1))⁻¹ =
      MeasureTheory.cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ := by
  rw [cantorWordVal_snoc]
  simp only [↓reduceIte]
  rw [pow_succ]
  ring

private lemma cantorWordVal_mem_preCantorSet_add (n k : ℕ) (w : Fin n → Bool) :
    MeasureTheory.cantorWordVal w ∈ preCantorSet (n + k) := by
  induction k generalizing n w with
  | zero =>
    rw [add_zero, preCantorSet_eq_iUnion_cantorCylinder]
    exact Set.mem_iUnion.mpr ⟨w, MeasureTheory.cantorWordVal_mem_cantorCylinder w⟩
  | succ k ih =>
    rw [show n + (k + 1) = n + 1 + k by omega, ← cantorWordVal_snoc_false n w]
    exact ih (n + 1) (Fin.snoc w false)

private lemma cantorWordVal_right_mem_preCantorSet_add (n k : ℕ) (w : Fin n → Bool) :
    MeasureTheory.cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ ∈ preCantorSet (n + k) := by
  induction k generalizing n w with
  | zero =>
    rw [add_zero, preCantorSet_eq_iUnion_cantorCylinder]
    exact Set.mem_iUnion.mpr ⟨w, MeasureTheory.cantorWordVal_add_mem_cantorCylinder w⟩
  | succ k ih =>
    rw [show n + (k + 1) = n + 1 + k by omega, ← cantorWordVal_snoc_true_right n w]
    exact ih (n + 1) (Fin.snoc w true)

/-- Every left endpoint of a level-$n$ ternary cylinder belongs to `preCantorSet m` for all
$m \in \mathbb{N}$. -/
theorem cantorWordVal_mem_preCantorSet (n m : ℕ) (w : Fin n → Bool) :
    MeasureTheory.cantorWordVal w ∈ preCantorSet m := by
  rcases le_total m n with hmn | hnm
  · exact preCantorSet_antitone hmn (by simpa using cantorWordVal_mem_preCantorSet_add n 0 w)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact cantorWordVal_mem_preCantorSet_add n k w

/-- Every right endpoint of a level-$n$ ternary cylinder belongs to `preCantorSet m` for all
$m \in \mathbb{N}$. -/
theorem cantorWordVal_add_inv_pow_mem_preCantorSet (n m : ℕ) (w : Fin n → Bool) :
    MeasureTheory.cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ ∈ preCantorSet m := by
  rcases le_total m n with hmn | hnm
  · exact preCantorSet_antitone hmn
      (by simpa using cantorWordVal_right_mem_preCantorSet_add n 0 w)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact cantorWordVal_right_mem_preCantorSet_add n k w

/-- Every left endpoint of a level-$n$ ternary cylinder belongs to `cantorSet`. -/
theorem cantorWordVal_mem_cantorSet' (n : ℕ) (w : Fin n → Bool) :
    MeasureTheory.cantorWordVal w ∈ cantorSet :=
  Set.mem_iInter.mpr fun m ↦ cantorWordVal_mem_preCantorSet n m w

/-- Every right endpoint of a level-$n$ ternary cylinder belongs to `cantorSet`. -/
theorem cantorWordVal_right_mem_cantorSet (n : ℕ) (w : Fin n → Bool) :
    MeasureTheory.cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ ∈ cantorSet :=
  Set.mem_iInter.mpr fun m ↦ cantorWordVal_add_inv_pow_mem_preCantorSet n m w

/-- $0$ belongs to the Cantor ternary set. -/
theorem zero_mem_cantorSet' : (0 : ℝ) ∈ cantorSet := by
  simpa using cantorWordVal_mem_cantorSet' 0 Fin.elim0

/-- $1$ belongs to the Cantor ternary set. -/
theorem one_mem_cantorSet' : (1 : ℝ) ∈ cantorSet := by
  simpa using cantorWordVal_right_mem_cantorSet 0 Fin.elim0

/-- The Cantor ternary set is nonempty. -/
theorem cantorSet_nonempty : cantorSet.Nonempty :=
  ⟨0, zero_mem_cantorSet'⟩

private lemma exists_nat_succ_le_three_pow_eq_cantorWordVal (n : ℕ) (w : Fin n → Bool) :
    ∃ k : ℕ, k + 1 ≤ 3 ^ n ∧ MeasureTheory.cantorWordVal w = (k : ℝ) / 3 ^ n := by
  induction n with
  | zero =>
    refine ⟨0, by norm_num, ?_⟩
    simp [MeasureTheory.cantorWordVal_zero]
  | succ n ih =>
    obtain ⟨k, hk, hval⟩ := ih (Fin.tail w)
    have hcons : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
    rw [← hcons, cantorWordVal_cons, hval]
    cases w 0 with
    | false =>
      refine ⟨k, hk.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)), ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, pow_succ]
      ring
    | true =>
      refine ⟨2 * 3 ^ n + k, ?_, ?_⟩
      · rw [pow_succ']
        omega
      · simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, pow_succ']
        have hpos : (3 : ℝ) ^ n ≠ 0 := by positivity
        field_simp

/-- Every left endpoint of a level-$n$ ternary cylinder is a triadic rational $k / 3^n$ with
$k \le 3^n$. -/
theorem exists_nat_div_three_pow_eq_cantorWordVal (n : ℕ) (w : Fin n → Bool) :
    ∃ k : ℕ, k ≤ 3 ^ n ∧ MeasureTheory.cantorWordVal w = (k : ℝ) / 3 ^ n := by
  obtain ⟨k, hk, hval⟩ := exists_nat_succ_le_three_pow_eq_cantorWordVal n w
  exact ⟨k, Nat.le_of_succ_le hk, hval⟩

/-- Every right endpoint of a level-$n$ ternary cylinder is a triadic rational $k / 3^n$ with
$k \le 3^n$. -/
theorem exists_nat_div_three_pow_eq_cantorWordVal_right (n : ℕ) (w : Fin n → Bool) :
    ∃ k : ℕ, k ≤ 3 ^ n ∧ MeasureTheory.cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ = (k : ℝ) / 3 ^ n := by
  obtain ⟨k, hk, hval⟩ := exists_nat_succ_le_three_pow_eq_cantorWordVal n w
  refine ⟨k + 1, hk, ?_⟩
  rw [hval, Nat.cast_add, Nat.cast_one, add_div, one_div]

end Endpoints

/-! ### Closedness, Boundedness, Compactness, and Perfection -/

section TopologyAndPerfection

/-- The Cantor ternary set is closed in $\mathbb{R}$, as an intersection of closed pre-Cantor
sets. -/
theorem cantorSet_isClosed : IsClosed cantorSet := by
  exact isClosed_cantorSet

/-- The Cantor ternary set is bounded in $\mathbb{R}$, being a subset of $[0, 1]$. -/
theorem cantorSet_isBounded : Bornology.IsBounded cantorSet :=
  (Metric.isBounded_Icc (0 : ℝ) 1).subset cantorSet_subset_unitInterval

/-- The Cantor ternary set is compact by the Heine--Borel theorem. -/
theorem cantorSet_isCompact : IsCompact cantorSet :=
  Metric.isCompact_of_isClosed_isBounded cantorSet_isClosed cantorSet_isBounded

/-- Every point of `cantorSet` is within distance $< 1 / 3^n$ of a distinct triadic endpoint in
`cantorSet` at level $n + 1$. -/
theorem exists_endpoint_dist_lt :
    ∀ x ∈ cantorSet, ∀ n : ℕ,
      ∃ y ∈ cantorSet, y ≠ x ∧ (∃ k : ℕ, y = (k : ℝ) / 3 ^ (n + 1)) ∧ |x - y| < 1 / 3 ^ n := by
  intro x hx n
  let w : Fin (n + 1) → Bool := MeasureTheory.cantorPrefix (n := n + 1) hx
  let y₁ : ℝ := MeasureTheory.cantorWordVal w
  let y₂ : ℝ := MeasureTheory.cantorWordVal w + ((3 : ℝ) ^ (n + 1))⁻¹
  have hxw : x ∈ MeasureTheory.cantorCylinder w :=
    MeasureTheory.mem_cantorCylinder_cantorPrefix hx (n + 1)
  have hlt_pow : ((3 : ℝ) ^ (n + 1))⁻¹ < 1 / (3 : ℝ) ^ n := by
    rw [one_div]
    exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n))
  by_cases hy₁ : y₁ = x
  · obtain ⟨k, _, hk⟩ := exists_nat_div_three_pow_eq_cantorWordVal_right (n + 1) w
    have hne : y₂ ≠ x := by
      have hpos : (0 : ℝ) < ((3 : ℝ) ^ (n + 1))⁻¹ := by positivity
      linarith
    have hdist : |x - y₂| ≤ ((3 : ℝ) ^ (n + 1))⁻¹ :=
      MeasureTheory.abs_sub_le_inv_three_pow_of_mem_cantorCylinder hxw
        (MeasureTheory.cantorWordVal_add_mem_cantorCylinder w)
    exact ⟨y₂, cantorWordVal_right_mem_cantorSet (n + 1) w, hne, ⟨k, hk⟩,
      hdist.trans_lt hlt_pow⟩
  · obtain ⟨k, _, hk⟩ := exists_nat_div_three_pow_eq_cantorWordVal (n + 1) w
    have hdist : |x - y₁| ≤ ((3 : ℝ) ^ (n + 1))⁻¹ :=
      MeasureTheory.abs_sub_le_inv_three_pow_of_mem_cantorCylinder hxw
        (MeasureTheory.cantorWordVal_mem_cantorCylinder w)
    exact ⟨y₁, cantorWordVal_mem_cantorSet' (n + 1) w, hy₁, ⟨k, hk⟩, hdist.trans_lt hlt_pow⟩

/-- The Cantor ternary set is perfect: it is closed and every point is a limit point. -/
theorem cantorSet_perfect : Perfect cantorSet := by
  refine ⟨cantorSet_isClosed, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have htend : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y, hyC, hyx, _, hdist⟩ := exists_endpoint_dist_lt x hx n
  refine ⟨y, ⟨hball ?_, hyC⟩, hyx⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
  have hn' : (1 : ℝ) / 3 ^ n < ε := by simpa [one_div, inv_pow] using hn
  exact hdist.trans hn'

end TopologyAndPerfection

/-! ### Nowhere-Denseness, Lebesgue Measure, and Uncountability -/

section MeasureAndCardinality

/-- No nondegenerate closed interval $[a, b]$ with $a < b$ is contained in `cantorSet`. -/
theorem not_Icc_subset_cantorSet {a b : ℝ} (hab : a < b) : ¬ Set.Icc a b ⊆ cantorSet := by
  intro hsub
  have hle : ∀ n : ℕ, ENNReal.ofReal (b - a) ≤ (2 / 3 : ENNReal) ^ n := fun n ↦ by
    calc ENNReal.ofReal (b - a)
        = MeasureTheory.volume (Set.Icc a b) := Real.volume_Icc.symm
      _ ≤ MeasureTheory.volume (preCantorSet n) :=
          MeasureTheory.measure_mono (hsub.trans (Set.iInter_subset preCantorSet n))
      _ = (2 / 3 : ENNReal) ^ n := TauCeti.volume_preCantorSet n
  have htend : Tendsto (fun n : ℕ ↦ (2 / 3 : ENNReal) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.div_lt_of_lt_mul' (by norm_num))
  have hzero : ENNReal.ofReal (b - a) ≤ 0 := ge_of_tendsto' htend hle
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hzero
  linarith

/-- No nonempty open interval $(a, b)$ with $a < b$ is contained in `cantorSet`. -/
theorem not_Ioo_subset_cantorSet {a b : ℝ} (hab : a < b) : ¬ Set.Ioo a b ⊆ cantorSet := by
  intro hsub
  have hIcc : Set.Icc a b ⊆ cantorSet := by
    rw [← closure_Ioo hab.ne]
    exact cantorSet_isClosed.closure_subset_iff.mpr hsub
  exact not_Icc_subset_cantorSet hab hIcc

/-- The Cantor ternary set is nowhere dense in $\mathbb{R}$. -/
theorem cantorSet_isNowhereDense : IsNowhereDense cantorSet := by
  refine cantorSet_isClosed.isNowhereDense_iff.mpr (Set.eq_empty_iff_forall_notMem.mpr ?_)
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hIoo : Set.Ioo (x - ε) (x + ε) ⊆ cantorSet := fun y hy ↦ by
    refine hball (Metric.mem_ball.mpr (Real.dist_eq y x ▸ abs_lt.mpr ?_))
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact not_Ioo_subset_cantorSet (by linarith) hIoo

/-- The order-$n$ pre-Cantor set has Lebesgue measure $(2/3)^n$. -/
theorem volume_preCantorSet_eq (n : ℕ) :
    MeasureTheory.volume (preCantorSet n) = (2 / 3 : ENNReal) ^ n :=
  TauCeti.volume_preCantorSet n

/-- The Cantor ternary set has Lebesgue measure zero. -/
theorem volume_cantorSet_eq_zero : MeasureTheory.volume cantorSet = 0 :=
  TauCeti.volume_cantorSet

/-- The complement $[0, 1] \setminus \mathrm{cantorSet}$ of the Cantor set in $[0, 1]$ has
Lebesgue measure $1$. -/
theorem volume_Icc_sdiff_cantorSet :
    MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ cantorSet) = 1 := by
  rw [MeasureTheory.measure_sdiff cantorSet_subset_unitInterval
    isClosed_cantorSet.nullMeasurableSet (TauCeti.volume_cantorSet ▸ ENNReal.zero_ne_top),
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, TauCeti.volume_cantorSet, tsub_zero]

/-- The total length $\sum_{n=0}^{\infty} 2^n / 3^{n+1}$ of all middle-third open intervals
removed from $[0, 1]$ equals $1$. -/
theorem tsum_removed_intervals_length : (∑' n : ℕ, (2 : ℝ) ^ n / 3 ^ (n + 1)) = 1 := by
  have hterm : (fun n : ℕ ↦ (2 : ℝ) ^ n / 3 ^ (n + 1)) =
      fun n : ℕ ↦ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ n := by
    ext n
    rw [pow_succ, ← div_div, div_pow, div_eq_inv_mul, one_div]
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The Cantor ternary set has cardinality equal to the continuum $\mathfrak{c}$. -/
theorem cantorSet_card_eq_continuum : Cardinal.mk cantorSet = Cardinal.continuum :=
  Descriptive.card_cantorSet

/-- The Cantor ternary set is uncountable. -/
theorem cantorSet_uncountable : ¬ cantorSet.Countable :=
  Descriptive.not_countable_cantorSet

end MeasureAndCardinality

/-! ### Self-Similarity and Hausdorff Dimension -/

section SelfSimilarityAndDimension

private lemma image_mul_three_Icc (a b : ℝ) :
    (3 * ·) '' Set.Icc a b = Set.Icc (3 * a) (3 * b) := by
  ext x
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨x / 3, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rintro ⟨y, ⟨h1, h2⟩, rfl⟩
  exact ⟨by linarith, by linarith⟩

/-- Dilating `preCantorSet 1` by a factor of $3$ produces $[0, 1] \cup [2, 3]$. -/
theorem image_mul_three_preCantorSet_one :
    (3 * ·) '' preCantorSet 1 = Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3 := by
  rw [preCantorSet_one_eq, Set.image_union, image_mul_three_Icc, image_mul_three_Icc]
  norm_num

/-- Self-similarity equation for the Cantor ternary set:
$\mathcal{C} = (\mathcal{C} / 3) \cup ((2 + \mathcal{C}) / 3)$. -/
theorem cantorSet_selfSimilar :
    cantorSet = (· / 3) '' cantorSet ∪ (fun x ↦ (2 + x) / 3) '' cantorSet :=
  cantorSet_eq_union_halves

/-- Dilating `cantorSet` by $3$ yields two congruent copies $\mathcal{C} \cup (\mathcal{C} + 2)$.
-/
theorem image_mul_three_cantorSet :
    (3 * ·) '' cantorSet = cantorSet ∪ (fun x ↦ x + 2) '' cantorSet := by
  conv_lhs => rw [cantorSet_selfSimilar, Set.image_union]
  congr 1
  · ext x
    refine ⟨?_, fun hx ↦ ⟨x / 3, ⟨x, hx, rfl⟩, by dsimp only; ring⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [show (fun x : ℝ ↦ 3 * x) ((fun x ↦ x / 3) y) = y by dsimp only; ring]
  · ext x
    refine ⟨?_, fun ⟨y, hy, hyx⟩ ↦ ⟨(2 + y) / 3, ⟨y, hy, rfl⟩, by dsimp only; linarith⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by dsimp only; ring⟩

/-- Intersecting `cantorSet` with $[0, 1/3]$ recovers the scaled copy $\mathcal{C} / 3$. -/
theorem cantorSet_inter_Icc_zero_one_third :
    cantorSet ∩ Set.Icc (0 : ℝ) (1 / 3) = (· / 3) '' cantorSet := by
  ext x
  refine ⟨fun ⟨hxC, hxI⟩ ↦ ?_, ?_⟩
  · rw [cantorSet_selfSimilar] at hxC
    rcases hxC with hleft | ⟨y, hyC, rfl⟩
    · exact hleft
    · have hy0 := (cantorSet_subset_unitInterval hyC).1
      linarith [hxI.2]
  · rintro ⟨y, hyC, rfl⟩
    have hyI := cantorSet_subset_unitInterval hyC
    refine ⟨?_, ⟨by linarith [hyI.1], by linarith [hyI.2]⟩⟩
    rw [cantorSet_selfSimilar]
    exact Or.inl ⟨y, hyC, rfl⟩

/-- Intersecting `cantorSet` with $[2/3, 1]$ recovers the translated scaled copy
$(2 + \mathcal{C}) / 3$. -/
theorem cantorSet_inter_Icc_two_thirds_one :
    cantorSet ∩ Set.Icc (2 / 3 : ℝ) 1 = (fun x ↦ (2 + x) / 3) '' cantorSet := by
  ext x
  refine ⟨fun ⟨hxC, hxI⟩ ↦ ?_, ?_⟩
  · rw [cantorSet_selfSimilar] at hxC
    rcases hxC with ⟨y, hyC, rfl⟩ | hright
    · have hy1 := (cantorSet_subset_unitInterval hyC).2
      linarith [hxI.1]
    · exact hright
  · rintro ⟨y, hyC, rfl⟩
    have hyI := cantorSet_subset_unitInterval hyC
    refine ⟨?_, ⟨by linarith [hyI.1], by linarith [hyI.2]⟩⟩
    rw [cantorSet_selfSimilar]
    exact Or.inr ⟨y, hyC, rfl⟩

/-- The scaling exponent $d = \mathrm{cantorDim}$ satisfies $3^d = 2$. -/
theorem three_rpow_cantorDim_eq_two : (3 : ℝ) ^ MeasureTheory.cantorDim = 2 :=
  MeasureTheory.three_rpow_cantorDim

/-- The Hausdorff dimension of the Cantor ternary set is $\log 2 / \log 3$. -/
theorem cantorSet_hausdorffDim :
    dimH cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  rw [MeasureTheory.dimH_cantorSet, MeasureTheory.cantorDim_def]

end SelfSimilarityAndDimension

end Papers.arxiv_2108_13791

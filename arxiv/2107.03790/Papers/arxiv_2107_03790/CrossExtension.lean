module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Bielas, "A separate continuous
   function not feebly continuous", arXiv:2107.03790, https://arxiv.org/abs/2107.03790. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cross Sets, Sections, and Continuous Extension on Rational Crosses

This module formalizes the geometric definitions, finite-intersection property, and continuous
extension lemma on rational crosses `({x_n} × ℚ) ∪ (ℚ × {y_n})` from Section 1 and Section 2 of
Wojciech Bielas, *A separate continuous function not feebly continuous* (`arXiv:2107.03790`).

## Main declarations

- `Papers.arxiv_2107_03790.crossSet`: the union `({x} ×ˢ univ) ∪ (univ ×ˢ {y})` in `ℚ × ℚ`.
- `Papers.arxiv_2107_03790.verticalSection`, `Papers.arxiv_2107_03790.horizontalSection`:
  the vertical and horizontal sections `A_x` and `A^y` of a subset `A ⊆ X × Y`.
- `Papers.arxiv_2107_03790.crossSet_inter_iUnion_eq`,
  `Papers.arxiv_2107_03790.crossSet_inter_iUnion_finite`: finiteness of the intersection of the
  `n`-th cross with the union of preceding crosses when coordinates are pairwise distinct.
- `Papers.arxiv_2107_03790.lemma1_literal_false_n1`,
  `Papers.arxiv_2107_03790.lemma1_literal_false_n2`: counterexamples showing that pairwise
  distinctness of points `(x_i, y_i)` alone does not suffice when coordinates coincide.
- `Papers.arxiv_2107_03790.exists_continuous_crossExtension`,
  `Papers.arxiv_2107_03790.exists_continuous_crossExtension_Ico`: continuous extension on the
  `n`-th rational cross interpolating prescribed values at `(x_n, y_n)`, `(x_n, y_i)`, and
  `(x_i, y_n)` with dense image on `{x_n} × ℚ`.

## Source correspondence

- Source paper: `main.tex` (`arXiv:2107.03790`).
- Section 1 finite-intersection observation (`main.tex`, lines 62–66):
  `crossSet_inter_iUnion_eq`, `crossSet_inter_iUnion_finite`.
- Section 2, Lemma 1 (``, `main.tex`, lines 77–94):
  `exists_continuous_crossExtension`, `exists_continuous_crossExtension_Ico`.
- Section 2 section definitions (`main.tex`, line 96): `verticalSection`, `horizontalSection`.

## Formalization Notes

- Lemma 1 (``) states that `(x_0, y_0), ..., (x_n, y_n)` in `ℚ × ℚ` are
  "different points" rather than requiring the first coordinates `x_0, ..., x_n` and second
  coordinates `y_0, ..., y_n` to be pairwise distinct. When coordinates coincide (e.g. `(0, 1)`
  and `(0, 0)` for `n = 1`, or `(0, 1)`, `(0, 2)`, `(1, 0)` for `n = 2`), the prescribed
  values conflict at `(x_i, y_n) = (x_j, y_n)`. `lemma1_literal_false_n1` and
  `lemma1_literal_false_n2` formalize these counterexamples, and
  `exists_continuous_crossExtension` establishes the lemma under the intended pairwise-distinct
  coordinate hypotheses.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2107_03790

section CrossAndSections

/-- The union of the vertical line `{x} ×ˢ univ` and horizontal line `univ ×ˢ {y}` in `ℚ × ℚ`. -/
def crossSet (x y : ℚ) : Set (ℚ × ℚ) :=
  ({x} ×ˢ univ) ∪ (univ ×ˢ {y})

/-- Membership characterization for `crossSet`. -/
@[simp]
lemma mem_crossSet {x y : ℚ} {p : ℚ × ℚ} : p ∈ crossSet x y ↔ p.1 = x ∨ p.2 = y := by
  simp [crossSet]

/-- Any point `(x, q)` belongs to `crossSet x y`. -/
lemma left_mem_crossSet (x y q : ℚ) : (x, q) ∈ crossSet x y := by
  simp

/-- Any point `(q, y)` belongs to `crossSet x y`. -/
lemma right_mem_crossSet (x y q : ℚ) : (q, y) ∈ crossSet x y := by
  simp

/-- The vertical section `A_x = {y ∈ Y | (x, y) ∈ A}` of a subset `A ⊆ X × Y`. -/
def verticalSection {X Y : Type*} (A : Set (X × Y)) (x : X) : Set Y :=
  {y | (x, y) ∈ A}

/-- Membership characterization for `verticalSection`. -/
@[simp]
lemma mem_verticalSection {X Y : Type*} (A : Set (X × Y)) (x : X) (y : Y) :
    y ∈ verticalSection A x ↔ (x, y) ∈ A :=
  Iff.rfl

/-- The horizontal section `A^y = {x ∈ X | (x, y) ∈ A}` of a subset `A ⊆ X × Y`. -/
def horizontalSection {X Y : Type*} (A : Set (X × Y)) (y : Y) : Set X :=
  {x | (x, y) ∈ A}

/-- Membership characterization for `horizontalSection`. -/
@[simp]
lemma mem_horizontalSection {X Y : Type*} (A : Set (X × Y)) (y : Y) (x : X) :
    x ∈ horizontalSection A y ↔ (x, y) ∈ A :=
  Iff.rfl

/-- If `x_0, ..., x_n` are pairwise distinct and `y_0, ..., y_n` are pairwise distinct in `ℚ`,
the intersection of the `n`-th cross `({x_n} × ℚ) ∪ (ℚ × {y_n})` with the union of the preceding
crosses equals `{(x_n, y_i) | i < n} ∪ {(x_i, y_n) | i < n}`. -/
theorem crossSet_inter_iUnion_eq {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) :
    crossSet (x (Fin.last n)) (y (Fin.last n)) ∩
      (⋃ i : Fin n, crossSet (x i.castSucc) (y i.castSucc)) =
    (range fun i : Fin n ↦ (x (Fin.last n), y i.castSucc)) ∪
      (range fun i : Fin n ↦ (x i.castSucc, y (Fin.last n))) := by
  ext ⟨a, b⟩
  simp only [mem_inter_iff, mem_crossSet, mem_iUnion, mem_union, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨ha_or_hb, i, hi_or⟩
    have hne_x : x i.castSucc ≠ x (Fin.last n) := hx.ne (Fin.castSucc_ne_last i)
    have hne_y : y i.castSucc ≠ y (Fin.last n) := hy.ne (Fin.castSucc_ne_last i)
    rcases ha_or_hb with rfl | rfl
    · rcases hi_or with h1 | h2
      · exact absurd h1 hne_x.symm
      · exact Or.inl ⟨i, rfl, h2.symm⟩
    · rcases hi_or with h1 | h2
      · exact Or.inr ⟨i, h1.symm, rfl⟩
      · exact absurd h2 hne_y.symm
  · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · exact ⟨Or.inl rfl, i, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, i, Or.inl rfl⟩

/-- The intersection of the `n`-th cross with the union of the preceding crosses is finite when
the coordinates are pairwise distinct. -/
theorem crossSet_inter_iUnion_finite {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) :
    (crossSet (x (Fin.last n)) (y (Fin.last n)) ∩
      (⋃ i : Fin n, crossSet (x i.castSucc) (y i.castSucc))).Finite := by
  rw [crossSet_inter_iUnion_eq hx hy]
  exact (finite_range _).union (finite_range _)

end CrossAndSections

section ErrataCounterexamples

/-- Counterexample (`n = 1`) showing that Lemma 1 in `arXiv:2107.03790` fails if one assumes only
that `(x_0, y_0)` and `(x_1, y_1)` are distinct points in `ℚ × ℚ`: for `(x_0, y_0) = (0, 1)` and
`(x_1, y_1) = (0, 0)`, the conditions `f(x_1, y_1) = 1` and `f(x_0, y_1) = 0` conflict at
`(0, 0)`. -/
theorem lemma1_literal_false_n1 :
    let x : Fin 2 → ℚ := ![0, 0]
    let y : Fin 2 → ℚ := ![1, 0]
    let ξ : Fin 1 → Set.Ico (0 : ℝ) 1 := ![⟨0, le_rfl, zero_lt_one⟩]
    let η : Fin 1 → Set.Ico (0 : ℝ) 1 := ![⟨0, le_rfl, zero_lt_one⟩]
    Injective (fun i : Fin 2 ↦ (x i, y i)) ∧
      ¬ ∃ f : crossSet (x (Fin.last 1)) (y (Fin.last 1)) → Set.Icc (0 : ℝ) 1,
        (f ⟨(x (Fin.last 1), y (Fin.last 1)), left_mem_crossSet _ _ _⟩ : ℝ) = 1 ∧
        ∀ i : Fin 1,
          (f ⟨(x (Fin.last 1), y i.castSucc), left_mem_crossSet _ _ _⟩ : ℝ) = (ξ i : ℝ) ∧
          (f ⟨(x i.castSucc, y (Fin.last 1)), right_mem_crossSet _ _ _⟩ : ℝ) = (η i : ℝ) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rintro ⟨f, h1, h0⟩
    have hη := (h0 0).2
    have hpt : (⟨(![(0 : ℚ), 0] (Fin.last 1), ![1, 0] (Fin.last 1)),
        left_mem_crossSet _ _ _⟩ :
          crossSet (![(0 : ℚ), 0] (Fin.last 1)) (![1, 0] (Fin.last 1))) =
      ⟨(![(0 : ℚ), 0] (0 : Fin 1).castSucc, ![1, 0] (Fin.last 1)),
        right_mem_crossSet _ _ _⟩ := by
      ext <;> rfl
    rw [hpt, hη] at h1
    simp at h1

/-- Counterexample (`n = 2`) showing that Lemma 1 in `arXiv:2107.03790` fails even when `(x_2, y_2)`
shares no coordinate with `(x_0, y_0)` or `(x_1, y_1)`: for `(0, 1)`, `(0, 2)`, `(1, 0)` and
`η_0 = 0`, `η_1 = 1/2`, the conditions `f(x_0, y_2) = η_0` and `f(x_1, y_2) = η_1` conflict at
`(0, 0)`. -/
theorem lemma1_literal_false_n2 :
    let x : Fin 3 → ℚ := ![0, 0, 1]
    let y : Fin 3 → ℚ := ![1, 2, 0]
    let ξ : Fin 2 → Set.Ico (0 : ℝ) 1 := ![⟨0, le_rfl, zero_lt_one⟩, ⟨0, le_rfl, zero_lt_one⟩]
    let η : Fin 2 → Set.Ico (0 : ℝ) 1 :=
      ![⟨0, le_rfl, zero_lt_one⟩, ⟨1 / 2, by norm_num, by norm_num⟩]
    Injective (fun i : Fin 3 ↦ (x i, y i)) ∧
      ¬ ∃ f : crossSet (x (Fin.last 2)) (y (Fin.last 2)) → Set.Icc (0 : ℝ) 1,
        (f ⟨(x (Fin.last 2), y (Fin.last 2)), left_mem_crossSet _ _ _⟩ : ℝ) = 1 ∧
        ∀ i : Fin 2,
          (f ⟨(x (Fin.last 2), y i.castSucc), left_mem_crossSet _ _ _⟩ : ℝ) = (ξ i : ℝ) ∧
          (f ⟨(x i.castSucc, y (Fin.last 2)), right_mem_crossSet _ _ _⟩ : ℝ) = (η i : ℝ) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rintro ⟨f, _, h0⟩
    have hη0 := (h0 0).2
    have hη1 := (h0 1).2
    have hpt : (⟨(![(0 : ℚ), 0, 1] (0 : Fin 2).castSucc, ![1, 2, 0] (Fin.last 2)),
        right_mem_crossSet _ _ _⟩ :
          crossSet (![(0 : ℚ), 0, 1] (Fin.last 2)) (![1, 2, 0] (Fin.last 2))) =
      ⟨(![(0 : ℚ), 0, 1] (1 : Fin 2).castSucc, ![1, 2, 0] (Fin.last 2)),
        right_mem_crossSet _ _ _⟩ := by
      ext <;> rfl
    rw [hpt, hη1] at hη0
    norm_num at hη0

end ErrataCounterexamples

section CrossExtensionProof

private noncomputable def crossNode {n : ℕ} (x y : Fin (n + 1) → ℚ) (k : Fin (2 * n + 1)) :
    ℝ × ℝ :=
  if hk0 : k.1 = 0 then
    ((x (Fin.last n) : ℝ), (y (Fin.last n) : ℝ))
  else if hk1 : k.1 ≤ n then
    ((x (Fin.last n) : ℝ), (y ⟨k.1 - 1, by omega⟩ : ℝ))
  else
    ((x ⟨k.1 - n - 1, by omega⟩ : ℝ), (y (Fin.last n) : ℝ))

private def crossTarget {n : ℕ} (ξ η : Fin n → Set.Icc (0 : ℝ) 1) (k : Fin (2 * n + 1)) : ℝ :=
  if hk0 : k.1 = 0 then
    1
  else if hk1 : k.1 ≤ n then
    (ξ ⟨k.1 - 1, by omega⟩ : ℝ)
  else
    (η ⟨k.1 - n - 1, by omega⟩ : ℝ)

private lemma crossTarget_mem_Icc {n : ℕ} (ξ η : Fin n → Set.Icc (0 : ℝ) 1)
    (k : Fin (2 * n + 1)) : crossTarget ξ η k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold crossTarget
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact (ξ _).2
  · exact (η _).2

private lemma crossNode_injective {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) : Injective (crossNode x y) := by
  intro i j hij
  have hx' : Injective (fun m : Fin (n + 1) ↦ (x m : ℝ)) := Rat.cast_injective.comp hx
  have hy' : Injective (fun m : Fin (n + 1) ↦ (y m : ℝ)) := Rat.cast_injective.comp hy
  unfold crossNode at hij
  split_ifs at hij with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj0''
  · ext; omega
  · have h := hy' (Prod.mk.inj hij).2
    have hlt : j.1 - 1 < n := by omega
    exact absurd (congrArg Fin.val h) (by simp; omega)
  · have h := hx' (Prod.mk.inj hij).1
    have hlt : j.1 - n - 1 < n := by omega
    exact absurd (congrArg Fin.val h) (by simp; omega)
  · have h := hy' (Prod.mk.inj hij).2
    have hlt : i.1 - 1 < n := by omega
    exact absurd (congrArg Fin.val h) (by simp; omega)
  · have h := hy' (Prod.mk.inj hij).2
    have hval : i.1 - 1 = j.1 - 1 := congrArg Fin.val h
    ext; omega
  · have h := hx' (Prod.mk.inj hij).1
    have hlt : j.1 - n - 1 < n := by omega
    exact absurd (congrArg Fin.val h) (by simp; omega)
  · have h := hx' (Prod.mk.inj hij).1
    have hlt : i.1 - n - 1 < n := by omega
    exact absurd (congrArg Fin.val h) (by simp; omega)
  · have h := hx' (Prod.mk.inj hij).1
    have hlt : i.1 - n - 1 < n := by omega
    exact absurd (congrArg Fin.val h) (by simp; omega)
  · have h := hx' (Prod.mk.inj hij).1
    have hval : i.1 - n - 1 = j.1 - n - 1 := congrArg Fin.val h
    ext; omega

private noncomputable def crossRadius {n : ℕ} (x y : Fin (n + 1) → ℚ)
    (k : Fin (2 * n + 1)) : ℝ :=
  if h : (Finset.univ.erase k).Nonempty then
    min (1 / 2)
      ((1 / 2) * (Finset.univ.erase k).inf' h fun j ↦ dist (crossNode x y k) (crossNode x y j))
  else
    1 / 2

private lemma crossRadius_pos {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) (k : Fin (2 * n + 1)) :
    0 < crossRadius x y k := by
  unfold crossRadius
  split_ifs with h
  · refine lt_min (by norm_num) (mul_pos (by norm_num) ?_)
    rw [Finset.lt_inf'_iff]
    intro j hj
    exact dist_pos.mpr ((crossNode_injective hx hy).ne (Finset.ne_of_mem_erase hj).symm)
  · norm_num

private lemma crossRadius_le_half_dist {n : ℕ} (x y : Fin (n + 1) → ℚ)
    {j k : Fin (2 * n + 1)} (hjk : j ≠ k) :
    crossRadius x y k ≤ (1 / 2) * dist (crossNode x y k) (crossNode x y j) := by
  have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
  have hne : (Finset.univ.erase k).Nonempty := ⟨j, hjmem⟩
  unfold crossRadius
  split_ifs
  exact (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (Finset.inf'_le _ hjmem) (by norm_num))

private lemma crossRadius_add_le_dist {n : ℕ} (x y : Fin (n + 1) → ℚ)
    {j k : Fin (2 * n + 1)} (hjk : j ≠ k) :
    crossRadius x y k + crossRadius x y j ≤ dist (crossNode x y k) (crossNode x y j) := by
  have h1 := crossRadius_le_half_dist x y hjk
  have h2 := crossRadius_le_half_dist x y hjk.symm
  rw [dist_comm] at h2
  linarith

private noncomputable def crossBump {n : ℕ} (x y : Fin (n + 1) → ℚ)
    (k : Fin (2 * n + 1)) (z : ℝ × ℝ) : ℝ :=
  if k.1 = 0 then
    max 0 (1 - (2 / crossRadius x y k) * max 0 (dist z (crossNode x y k) - crossRadius x y k / 2))
  else
    max 0 (1 - dist z (crossNode x y k) / crossRadius x y k)

private lemma continuous_crossBump {n : ℕ} (x y : Fin (n + 1) → ℚ) (k : Fin (2 * n + 1)) :
    Continuous (crossBump x y k) := by
  unfold crossBump
  split_ifs <;> fun_prop

private lemma crossBump_nonneg {n : ℕ} (x y : Fin (n + 1) → ℚ) (k : Fin (2 * n + 1))
    (z : ℝ × ℝ) : 0 ≤ crossBump x y k z := by
  unfold crossBump
  split_ifs <;> exact le_max_left _ _

private lemma crossBump_le_one {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) (k : Fin (2 * n + 1)) (z : ℝ × ℝ) :
    crossBump x y k z ≤ 1 := by
  have hr : 0 < crossRadius x y k := crossRadius_pos hx hy k
  unfold crossBump
  split_ifs
  · refine max_le zero_le_one ?_
    have hnonneg : 0 ≤ (2 / crossRadius x y k) *
        max 0 (dist z (crossNode x y k) - crossRadius x y k / 2) :=
      mul_nonneg (div_nonneg (by norm_num) hr.le) (le_max_left _ _)
    linarith
  · refine max_le zero_le_one ?_
    have hnonneg : 0 ≤ dist z (crossNode x y k) / crossRadius x y k :=
      div_nonneg dist_nonneg hr.le
    linarith

private lemma crossBump_self {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) (k : Fin (2 * n + 1)) :
    crossBump x y k (crossNode x y k) = 1 := by
  have hr : 0 < crossRadius x y k := crossRadius_pos hx hy k
  unfold crossBump
  split_ifs
  · rw [dist_self, max_eq_left (by linarith : (0 : ℝ) - crossRadius x y k / 2 ≤ 0)]
    simp
  · simp

private lemma crossBump_eq_zero_of_rad_le {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) (k : Fin (2 * n + 1)) {z : ℝ × ℝ}
    (hz : crossRadius x y k ≤ dist z (crossNode x y k)) :
    crossBump x y k z = 0 := by
  have hr : 0 < crossRadius x y k := crossRadius_pos hx hy k
  unfold crossBump
  split_ifs
  · refine max_eq_left ?_
    have h1 : crossRadius x y k / 2 ≤ dist z (crossNode x y k) - crossRadius x y k / 2 := by
      linarith
    have h2 : crossRadius x y k / 2 ≤
        max 0 (dist z (crossNode x y k) - crossRadius x y k / 2) :=
      h1.trans (le_max_right _ _)
    have h3 : (2 / crossRadius x y k) * (crossRadius x y k / 2) ≤
        (2 / crossRadius x y k) * max 0 (dist z (crossNode x y k) - crossRadius x y k / 2) :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg (by norm_num) hr.le)
    have h4 : (2 / crossRadius x y k) * (crossRadius x y k / 2) = 1 := by
      field_simp [hr.ne']
    linarith
  · refine max_eq_left ?_
    have h1 : 1 ≤ dist z (crossNode x y k) / crossRadius x y k :=
      (one_le_div hr).mpr hz
    linarith

private lemma crossBump_eq_zero_of_ne {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) {j k : Fin (2 * n + 1)} (hjk : j ≠ k) {z : ℝ × ℝ}
    (hj : crossBump x y j z ≠ 0) :
    crossBump x y k z = 0 := by
  have hjlt : dist z (crossNode x y j) < crossRadius x y j := by
    by_contra hge
    push Not at hge
    exact hj (crossBump_eq_zero_of_rad_le hx hy j hge)
  have htri : dist (crossNode x y k) (crossNode x y j) ≤
      dist z (crossNode x y k) + dist z (crossNode x y j) := by
    rw [dist_comm z (crossNode x y k)]
    exact dist_triangle (crossNode x y k) z (crossNode x y j)
  have hsum := crossRadius_add_le_dist x y hjk
  exact crossBump_eq_zero_of_rad_le hx hy k (by linarith)

private noncomputable def crossInterpolant {n : ℕ} (x y : Fin (n + 1) → ℚ)
    (ξ η : Fin n → Set.Icc (0 : ℝ) 1) (z : ℝ × ℝ) : ℝ :=
  ∑ k : Fin (2 * n + 1), crossTarget ξ η k * crossBump x y k z

private lemma continuous_crossInterpolant {n : ℕ} (x y : Fin (n + 1) → ℚ)
    (ξ η : Fin n → Set.Icc (0 : ℝ) 1) :
    Continuous (crossInterpolant x y ξ η) := by
  unfold crossInterpolant
  have hterm : ∀ k : Fin (2 * n + 1), Continuous fun z ↦ crossTarget ξ η k * crossBump x y k z :=
    fun k ↦ continuous_const.mul (continuous_crossBump x y k)
  fun_prop

private lemma crossInterpolant_mem_Icc {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) (ξ η : Fin n → Set.Icc (0 : ℝ) 1) (z : ℝ × ℝ) :
    crossInterpolant x y ξ η z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold crossInterpolant
  refine ⟨Finset.sum_nonneg fun k _ ↦
    mul_nonneg (crossTarget_mem_Icc ξ η k).1 (crossBump_nonneg x y k z), ?_⟩
  by_cases hex : ∃ k : Fin (2 * n + 1), crossBump x y k z ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hex
    rw [Finset.sum_eq_single k₀]
    · calc
        crossTarget ξ η k₀ * crossBump x y k₀ z ≤ 1 * 1 :=
          mul_le_mul (crossTarget_mem_Icc ξ η k₀).2 (crossBump_le_one hx hy k₀ z)
            (crossBump_nonneg x y k₀ z) zero_le_one
        _ = 1 := one_mul 1
    · intro k _ hkne
      rw [crossBump_eq_zero_of_ne hx hy hkne.symm hk₀, mul_zero]
    · intro hk₀mem
      exact absurd (Finset.mem_univ k₀) hk₀mem
  · push Not at hex
    simp [hex]

private lemma crossInterpolant_apply_node {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) (ξ η : Fin n → Set.Icc (0 : ℝ) 1)
    (k : Fin (2 * n + 1)) :
    crossInterpolant x y ξ η (crossNode x y k) = crossTarget ξ η k := by
  unfold crossInterpolant
  rw [Finset.sum_eq_single k]
  · rw [crossBump_self hx hy k, mul_one]
  · intro j _ hjk
    have hk : crossBump x y k (crossNode x y k) ≠ 0 := by
      rw [crossBump_self hx hy k]
      exact one_ne_zero
    rw [crossBump_eq_zero_of_ne hx hy hjk.symm hk, mul_zero]
  · intro hkmem
    exact absurd (Finset.mem_univ k) hkmem

private lemma crossInterpolant_shift_eq_zero {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) (ξ η : Fin n → Set.Icc (0 : ℝ) 1) :
    crossInterpolant x y ξ η
      ((x (Fin.last n) : ℝ), (y (Fin.last n) : ℝ) + crossRadius x y 0) = 0 := by
  unfold crossInterpolant
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hr0 : 0 ≤ crossRadius x y 0 := (crossRadius_pos hx hy 0).le
  have hdist0 : dist ((x (Fin.last n) : ℝ), (y (Fin.last n) : ℝ) + crossRadius x y 0)
      (crossNode x y 0) = crossRadius x y 0 := by
    have hnode0 : crossNode x y 0 = ((x (Fin.last n) : ℝ), (y (Fin.last n) : ℝ)) := by
      simp [crossNode]
    rw [hnode0, Prod.dist_eq]
    simp [Real.dist_eq, abs_of_nonneg, hr0]
  by_cases hk0 : k = 0
  · subst hk0
    rw [crossBump_eq_zero_of_rad_le hx hy 0 (le_of_eq hdist0.symm), mul_zero]
  · have htri : dist (crossNode x y 0) (crossNode x y k) ≤
        dist ((x (Fin.last n) : ℝ), (y (Fin.last n) : ℝ) + crossRadius x y 0)
          (crossNode x y 0) +
        dist ((x (Fin.last n) : ℝ), (y (Fin.last n) : ℝ) + crossRadius x y 0)
          (crossNode x y k) := by
      rw [dist_comm _ (crossNode x y 0)]
      exact dist_triangle (crossNode x y 0) _ (crossNode x y k)
    have hsum := crossRadius_add_le_dist x y hk0
    have hrad_le : crossRadius x y k ≤
        dist ((x (Fin.last n) : ℝ), (y (Fin.last n) : ℝ) + crossRadius x y 0)
          (crossNode x y k) := by
      linarith
    rw [crossBump_eq_zero_of_rad_le hx hy k hrad_le, mul_zero]

private noncomputable def crossCutoff {n : ℕ} (x y : Fin (n + 1) → ℚ) (z : ℝ × ℝ) : ℝ :=
  max 0 (1 - infDist z (range (crossNode x y)))

private lemma continuous_crossCutoff {n : ℕ} (x y : Fin (n + 1) → ℚ) :
    Continuous (crossCutoff x y) := by
  unfold crossCutoff
  exact continuous_const.max (continuous_const.sub (continuous_infDist_pt _))

private lemma crossCutoff_mem_Icc {n : ℕ} (x y : Fin (n + 1) → ℚ) (z : ℝ × ℝ) :
    crossCutoff x y z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold crossCutoff
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have hnonneg : 0 ≤ infDist z (range (crossNode x y)) := infDist_nonneg
  linarith

private lemma crossCutoff_apply_node {n : ℕ} (x y : Fin (n + 1) → ℚ) (k : Fin (2 * n + 1)) :
    crossCutoff x y (crossNode x y k) = 1 := by
  unfold crossCutoff
  rw [infDist_zero_of_mem (mem_range_self k)]
  simp

/-- Lemma 1 (`` in `arXiv:2107.03790`, generalized from `[0, 1)` to `[0, 1]`
under the intended pairwise-distinct coordinate hypotheses): if `x_0, ..., x_n` are pairwise
distinct and `y_0, ..., y_n` are pairwise distinct in `ℚ`, and `ξ_i, η_i ∈ [0, 1]` for `i < n`,
there exists a continuous function `f : ({x_n} × ℚ) ∪ (ℚ × {y_n}) → [0, 1]` such that
1. `f(x_n, y_n) = 1`,
2. `f(x_n, y_i) = ξ_i` and `f(x_i, y_n) = η_i` for every `i < n`,
3. the image of `{x_n} × ℚ` under `f` is dense in `[0, 1]`. -/
theorem exists_continuous_crossExtension {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) (ξ η : Fin n → Set.Icc (0 : ℝ) 1) :
    ∃ f : crossSet (x (Fin.last n)) (y (Fin.last n)) → Set.Icc (0 : ℝ) 1,
      Continuous f ∧
      f ⟨(x (Fin.last n), y (Fin.last n)), left_mem_crossSet _ _ _⟩ =
        ⟨1, zero_le_one, le_rfl⟩ ∧
      (∀ i : Fin n,
        f ⟨(x (Fin.last n), y i.castSucc), left_mem_crossSet _ _ _⟩ = ξ i ∧
        f ⟨(x i.castSucc, y (Fin.last n)), right_mem_crossSet _ _ _⟩ = η i) ∧
      DenseRange (fun q : ℚ ↦ f ⟨(x (Fin.last n), q), left_mem_crossSet _ _ _⟩) := by
  let fg : ℝ × ℝ → ℝ := fun z ↦ crossCutoff x y z * crossInterpolant x y ξ η z
  have hfg_cont : Continuous fg :=
    (continuous_crossCutoff x y).mul (continuous_crossInterpolant x y ξ η)
  have hfg_mem : ∀ z : ℝ × ℝ, fg z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z
    have hc := crossCutoff_mem_Icc x y z
    have hg := crossInterpolant_mem_Icc hx hy ξ η z
    exact ⟨mul_nonneg hc.1 hg.1, by nlinarith [hc.1, hc.2, hg.1, hg.2]⟩
  let emb : crossSet (x (Fin.last n)) (y (Fin.last n)) → ℝ × ℝ :=
    fun p ↦ ((p.1.1 : ℝ), (p.1.2 : ℝ))
  have hemb_cont : Continuous emb := by
    unfold emb
    fun_prop
  let f : crossSet (x (Fin.last n)) (y (Fin.last n)) → Set.Icc (0 : ℝ) 1 :=
    fun p ↦ ⟨fg (emb p), hfg_mem (emb p)⟩
  refine ⟨f, (hfg_cont.comp hemb_cont).subtype_mk _, ?_, ?_, ?_⟩
  · ext
    have hnode0 : emb ⟨(x (Fin.last n), y (Fin.last n)), left_mem_crossSet _ _ _⟩ =
        crossNode x y 0 := by
      simp [emb, crossNode]
    change fg (emb _) = 1
    rw [hnode0]
    simp [fg, crossCutoff_apply_node, crossInterpolant_apply_node hx hy, crossTarget]
  · intro i
    refine ⟨?_, ?_⟩
    · ext
      let k : Fin (2 * n + 1) := ⟨i.1 + 1, by omega⟩
      have hk0 : ¬ k.1 = 0 := by dsimp [k]; omega
      have hk1 : k.1 ≤ n := by dsimp [k]; omega
      have hidx : (⟨k.1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [k])
      have hnodek : emb ⟨(x (Fin.last n), y i.castSucc), left_mem_crossSet _ _ _⟩ =
          crossNode x y k := by
        simp only [emb, crossNode, hk0, hk1, ↓reduceDIte]
        congr 2
      change fg (emb _) = (ξ i : ℝ)
      rw [hnodek]
      simp [fg, crossCutoff_apply_node, crossInterpolant_apply_node hx hy, crossTarget, hk0, hk1,
        hidx]
    · ext
      let k : Fin (2 * n + 1) := ⟨n + 1 + i.1, by omega⟩
      have hk0 : ¬ k.1 = 0 := by dsimp [k]; omega
      have hk1 : ¬ k.1 ≤ n := by dsimp [k]; omega
      have hidx : (⟨k.1 - n - 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [k]; omega)
      have hnodek : emb ⟨(x i.castSucc, y (Fin.last n)), right_mem_crossSet _ _ _⟩ =
          crossNode x y k := by
        simp only [emb, crossNode, hk0, hk1, ↓reduceDIte]
        congr 2
        exact congrArg x (Fin.ext (by dsimp [k]; omega))
      change fg (emb _) = (η i : ℝ)
      rw [hnodek]
      simp [fg, crossCutoff_apply_node, crossInterpolant_apply_node hx hy, crossTarget, hk0, hk1,
        hidx]
  · rw [Metric.denseRange_iff]
    intro v ε hε
    let slice : ℝ → ℝ := fun t ↦ fg ((x (Fin.last n) : ℝ), t)
    have hslice_cont : Continuous slice := hfg_cont.comp (by fun_prop)
    have h0 : slice (y (Fin.last n) : ℝ) = 1 := by
      have hnode0 : ((x (Fin.last n) : ℝ), (y (Fin.last n) : ℝ)) = crossNode x y 0 := by
        simp [crossNode]
      simp [slice, fg, hnode0, crossCutoff_apply_node, crossInterpolant_apply_node hx hy,
        crossTarget]
    have h1 : slice ((y (Fin.last n) : ℝ) + crossRadius x y 0) = 0 := by
      simp [slice, fg, crossInterpolant_shift_eq_zero hx hy]
    have hle : (y (Fin.last n) : ℝ) ≤ (y (Fin.last n) : ℝ) + crossRadius x y 0 :=
      le_add_of_nonneg_right (crossRadius_pos hx hy 0).le
    have hv : (v : ℝ) ∈ Set.Icc (slice ((y (Fin.last n) : ℝ) + crossRadius x y 0))
        (slice (y (Fin.last n) : ℝ)) := by
      rw [h0, h1]
      exact v.2
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' hle hslice_cont.continuousOn hv
    have hcont_at : ContinuousAt slice t₀ := hslice_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ, hδ_map⟩ := hcont_at ε hε
    obtain ⟨q', hq'⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast t₀ δ hδ
    refine ⟨q', ?_⟩
    rw [Subtype.dist_eq, dist_comm]
    change dist (slice (q' : ℝ)) (v : ℝ) < ε
    rw [← ht₀]
    exact hδ_map (dist_comm t₀ (q' : ℝ) ▸ hq')

/-- Exact `[0, 1)`-parameter version of Lemma 1 (`` in `arXiv:2107.03790`). -/
theorem exists_continuous_crossExtension_Ico {n : ℕ} {x y : Fin (n + 1) → ℚ}
    (hx : Injective x) (hy : Injective y) (ξ η : Fin n → Set.Ico (0 : ℝ) 1) :
    ∃ f : crossSet (x (Fin.last n)) (y (Fin.last n)) → Set.Icc (0 : ℝ) 1,
      Continuous f ∧
      f ⟨(x (Fin.last n), y (Fin.last n)), left_mem_crossSet _ _ _⟩ =
        ⟨1, zero_le_one, le_rfl⟩ ∧
      (∀ i : Fin n,
        (f ⟨(x (Fin.last n), y i.castSucc), left_mem_crossSet _ _ _⟩ : ℝ) = (ξ i : ℝ) ∧
        (f ⟨(x i.castSucc, y (Fin.last n)), right_mem_crossSet _ _ _⟩ : ℝ) = (η i : ℝ)) ∧
      DenseRange (fun q : ℚ ↦ f ⟨(x (Fin.last n), q), left_mem_crossSet _ _ _⟩) := by
  let ξ' : Fin n → Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨(ξ i : ℝ), (ξ i).2.1, (ξ i).2.2.le⟩
  let η' : Fin n → Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨(η i : ℝ), (η i).2.1, (η i).2.2.le⟩
  obtain ⟨f, hf_cont, hf_diag, hf_pts, hf_dense⟩ :=
    exists_continuous_crossExtension hx hy ξ' η'
  refine ⟨f, hf_cont, hf_diag, fun i ↦ ?_, hf_dense⟩
  exact ⟨congrArg Subtype.val (hf_pts i).1, congrArg Subtype.val (hf_pts i).2⟩

end CrossExtensionProof

end Papers.arxiv_2107_03790

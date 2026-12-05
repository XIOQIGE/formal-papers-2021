module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, "Constraint
   Programming to Discover One-Flip Local Optima of Quadratic Unconstrained Binary Optimization
   Problems", arXiv:2104.01709 (v1), https://arxiv.org/abs/2104.01709. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Flip Local Optima for Quadratic Unconstrained Binary Optimization

Formalizes the definitions, algebraic characterizations, big-$M$ linear reformulation, global vs.
$r$-flip local optimality, and three-variable numerical example of one-flip local optima for
Quadratic Unconstrained Binary Optimization (QUBO) from Section 1 of Verma and Lewis
(`arXiv:2104.01709v1`).

## Main declarations

- `flipCoord`, `flipCoord_injective`, `oneFlipNeighborhood`, `rFlipNeighborhood`,
  `ncard_oneFlipNeighborhood`: single-bit flip operation, the Hamming-distance-$1$ and
  Hamming-distance-$r$ neighborhoods `S₁(x)` and `Sᵣ(x)`, and `|S₁(x)| = |ι|`.
- `IsOneFlipLocalMax`, `IsRFlipLocalMax`, `isRFlipLocalMax_one_iff`: one-flip and $r$-flip local
  optimality for maximizing `x ↦ xᵀ Q x` over `{0, 1}^ι`.
- `flipMargin`, `quboObj_eq_sum_diag_add_offDiag`, `quboObj_sub_flipCoord`,
  `quboObj_flipCoord_sub`: marginal flip expression `qᵢ + ∑_{j ≠ i} (Qᵢⱼ + Qⱼᵢ) xⱼ` and exact
  objective changes under single-bit flips.
- `isOneFlipLocalMax_iff_forall_flipCoord`, `isOneFlipLocalMax_iff_isolated`,
  `isOneFlipLocalMax_iff_margin_ineq`, `isOneFlipLocalMax_iff_half_threshold`,
  `isOneFlipLocalMax_iff_sign`, `quboObj_flipCoord_eq_of_flipMargin_eq_zero`: algebraic,
  half-threshold, and sign characterizations of one-flip local optima.
- `SatisfiesBigMConstraints`, `satisfiesBigMConstraints_iff_forall_satisfiesLowerBigM`,
  `isOneFlipLocalMax_iff_satisfiesBigMConstraints`, `abs_flipMargin_le_of_isBinaryVec`,
  `isOneFlipLocalMax_iff_satisfiesBigMConstraints_of_uniform_bound`,
  `exists_pos_bigM_iff_isOneFlipLocalMax`: pointwise and uniform (`x`-independent) equivalence with
  the linear big-$M$ constraints and connection to `Optimization.SatisfiesLowerBigM`.
- `isOneFlipLocalMax_of_isGlobalMax`, `isRFlipLocalMax_of_isGlobalMax`,
  `isGlobalMax_iff_forall_rFlipLocalMax`: every global binary maximizer is an $r$-flip local
  optimum for all `r : ℕ`, and conversely.
- `exampleQ`, `isOneFlipLocalMax_exampleQ_iff_explicit_ineqs`,
  `quboObj_exampleQ_sol001_and_neighbors`, `quboObj_exampleQ_sol110_and_neighbors`,
  `isOneFlipLocalMax_exampleQ_sol001`, `isOneFlipLocalMax_exampleQ_sol110`,
  `isOneFlipLocalMax_exampleQ_iff`, `not_unique_isOneFlipLocalMax_exampleQ`,
  `satisfiesBigMConstraints_exampleQ_witnesses`, `isGlobalMax_exampleQ_sol001`,
  `not_isGlobalMax_exampleQ_sol110`, `isRFlipLocalMax_exampleQ_sol110_two_not_three`: complete
  analysis of the 3-variable upper-triangular QUBO example.

## Source correspondence

Corresponds to compiled `onefliplocaloptimav9.tex` (Section 1):

- Equation (1) (``, lines 147–149): `oneFlipNeighborhood`, `IsOneFlipLocalMax`,
  `mem_oneFlipNeighborhood_iff_exists_flipCoord`, `oneFlipNeighborhood_eq_image_flipCoord`,
  `ncard_oneFlipNeighborhood`, and `quboObj_eq_sum_diag_add_offDiag`.
- Equations (2)–(3) (``, lines 151–158): `flipMargin`, `quboObj_sub_flipCoord`,
  `quboObj_flipCoord_sub`, `isOneFlipLocalMax_iff_forall_flipCoord`,
  `isOneFlipLocalMax_iff_isolated`, `isOneFlipLocalMax_iff_margin_ineq`, and
  `isOneFlipLocalMax_iff_half_threshold`.
- Lemma 1 (lines 159–161): `isOneFlipLocalMax_iff_sign` and
  `quboObj_flipCoord_eq_of_flipMargin_eq_zero`.
- Equations (4)–(5) (lines 163–167): `SatisfiesBigMConstraints`,
  `satisfiesBigMConstraints_iff_forall_satisfiesLowerBigM`,
  `IsOneFlipLocalMax.satisfiesBigMConstraints`, `isOneFlipLocalMax_of_satisfiesBigMConstraints`,
  `isOneFlipLocalMax_iff_satisfiesBigMConstraints`, `abs_flipMargin_le_of_isBinaryVec`,
  `isOneFlipLocalMax_iff_satisfiesBigMConstraints_of_uniform_bound`, and
  `exists_pos_bigM_iff_isOneFlipLocalMax`.
- Lines 235 and 280: `rFlipNeighborhood`, `IsRFlipLocalMax`, `isOneFlipLocalMax_of_isGlobalMax`,
  `isRFlipLocalMax_of_isGlobalMax`, and `isGlobalMax_iff_forall_rFlipLocalMax`.
- Lines 237–251: `exampleQ`, `isOneFlipLocalMax_exampleQ_iff_explicit_ineqs`,
  `quboObj_exampleQ_sol001_and_neighbors`, `quboObj_exampleQ_sol110_and_neighbors`,
  `isOneFlipLocalMax_exampleQ_sol001`, `isOneFlipLocalMax_exampleQ_sol110`,
  `isOneFlipLocalMax_exampleQ_iff`, `not_unique_isOneFlipLocalMax_exampleQ`,
  `satisfiesBigMConstraints_exampleQ_witnesses`, `isGlobalMax_exampleQ_sol001`,
  `not_isGlobalMax_exampleQ_sol110`, and `isRFlipLocalMax_exampleQ_sol110_two_not_three`.

## Formalization Notes

In `onefliplocaloptimav9.tex:251`, the worked three-variable example states that solving the
one-flip local optimality constraints yields a single one-flip local optimum `[0, 0, 1]`. In fact,
`[1, 1, 0]` also satisfies all three constraints and has objective value `0`, exceeding its
one-flip neighbors `[0, 1, 0]` (`-8`), `[1, 0, 0]` (`-4`), and `[1, 1, 1]` (`-11`); see
`isOneFlipLocalMax_exampleQ_sol110`, `isOneFlipLocalMax_exampleQ_iff`, and
`not_unique_isOneFlipLocalMax_exampleQ`.
-/

public section

namespace Papers.arxiv_2104_01709

open Optimization.Qubo PaperLib.UnitCommitment

section FlipDefinitions

variable {ι : Type*}

/-- Flip the `i`-th coordinate of a vector `x : ι → ℝ` via `xᵢ ↦ 1 - xᵢ`. -/
@[expose] def flipCoord [DecidableEq ι] (x : ι → ℝ) (i : ι) : ι → ℝ :=
  Function.update x i (1 - x i)

lemma flipCoord_def [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    flipCoord x i = Function.update x i (1 - x i) := rfl

lemma flipCoord_apply [DecidableEq ι] (x : ι → ℝ) (i j : ι) :
    flipCoord x i j = if j = i then 1 - x i else x j := by
  simp [flipCoord_def, Function.update_apply]

@[simp] lemma flipCoord_apply_self [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    flipCoord x i i = 1 - x i := by
  simp [flipCoord_def]

@[simp] lemma flipCoord_apply_of_ne [DecidableEq ι] (x : ι → ℝ) {i j : ι} (hji : j ≠ i) :
    flipCoord x i j = x j := by
  simp [flipCoord_def, hji]

@[simp] lemma flipCoord_flipCoord [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    flipCoord (flipCoord x i) i = x := by
  ext j
  by_cases hji : j = i
  · subst hji; simp only [flipCoord_apply_self]; ring
  · simp [hji]

/-- Flipping one bit preserves membership in `{0, 1}^ι`. -/
theorem isBinaryVec_flipCoord [DecidableEq ι] {x : ι → ℝ} (hx : IsBinaryVec x) (i : ι) :
    IsBinaryVec (flipCoord x i) := by
  rw [isBinaryVec_iff] at hx ⊢
  intro j
  by_cases hji : j = i
  · subst hji
    rcases hx j with h0 | h1
    · right; simp [h0]
    · left; simp [h1]
  · simpa [hji] using hx j

/-- Flipping one coordinate of a binary vector changes it at that exact coordinate. -/
theorem flipCoord_ne_self [DecidableEq ι] {x : ι → ℝ} (hx : IsBinaryVec x) (i : ι) :
    flipCoord x i ≠ x := by
  intro h
  have hi : flipCoord x i i = x i := congrFun h i
  rw [flipCoord_apply_self] at hi
  rcases (isBinaryVec_iff x).mp hx i with h0 | h1 <;> linarith

/-- Distinct coordinate flips of a binary vector yield distinct vectors. -/
theorem flipCoord_injective [DecidableEq ι] {x : ι → ℝ} (hx : IsBinaryVec x) :
    Function.Injective (flipCoord x) := by
  intro i j hij
  by_contra hne
  have hval : flipCoord x i i = flipCoord x j i := congrFun hij i
  rw [flipCoord_apply_self, flipCoord_apply_of_ne x hne] at hval
  rcases (isBinaryVec_iff x).mp hx i with h0 | h1 <;> linarith

/-- The Hamming distance between a binary vector and its single-bit flip is `1`. -/
theorem hammingDist_flipCoord [Fintype ι] [DecidableEq ι] [DecidableEq ℝ]
    {x : ι → ℝ} (hx : IsBinaryVec x) (i : ι) :
    hammingDist x (flipCoord x i) = 1 := by
  have hne : x i ≠ flipCoord x i i := by
    rw [flipCoord_apply_self]
    rcases (isBinaryVec_iff x).mp hx i with h0 | h1 <;> linarith
  have hfilt : Finset.univ.filter (fun j ↦ x j ≠ flipCoord x i j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hji
      exact hj (flipCoord_apply_of_ne x hji).symm
    · rintro rfl; exact hne
  rw [hammingDist, hfilt, Finset.card_singleton]

/-- The `r`-flip neighborhood `Sᵣ(x)` of binary vectors at Hamming distance `r` from `x`. -/
@[expose] noncomputable def rFlipNeighborhood [Fintype ι] (r : ℕ) (x : ι → ℝ) : Set (ι → ℝ) :=
  {y | IsBinaryVec y ∧ @hammingDist _ _ _ (fun _ ↦ Classical.decEq ℝ) x y = r}

lemma rFlipNeighborhood_def [Fintype ι] (r : ℕ) (x : ι → ℝ) :
    rFlipNeighborhood r x =
      {y | IsBinaryVec y ∧ @hammingDist _ _ _ (fun _ ↦ Classical.decEq ℝ) x y = r} := rfl

lemma mem_rFlipNeighborhood_iff [Fintype ι] [DecidableEq ℝ] (r : ℕ) (x y : ι → ℝ) :
    y ∈ rFlipNeighborhood r x ↔ IsBinaryVec y ∧ hammingDist x y = r := by
  rw [rFlipNeighborhood_def, Set.mem_ofPred_eq]
  rw [Subsingleton.elim (fun _ : ι ↦ Classical.decEq ℝ) (fun _ ↦ inferInstance)]

/-- The one-flip neighborhood `S₁(x)` of binary vectors at Hamming distance `1` from `x`. -/
@[expose] noncomputable def oneFlipNeighborhood [Fintype ι] (x : ι → ℝ) : Set (ι → ℝ) :=
  {y | IsBinaryVec y ∧ @hammingDist _ _ _ (fun _ ↦ Classical.decEq ℝ) x y = 1}

lemma oneFlipNeighborhood_def [Fintype ι] (x : ι → ℝ) :
    oneFlipNeighborhood x =
      {y | IsBinaryVec y ∧ @hammingDist _ _ _ (fun _ ↦ Classical.decEq ℝ) x y = 1} := rfl

lemma oneFlipNeighborhood_eq_rFlipNeighborhood [Fintype ι] (x : ι → ℝ) :
    oneFlipNeighborhood x = rFlipNeighborhood 1 x := rfl

lemma mem_oneFlipNeighborhood_iff [Fintype ι] [DecidableEq ℝ] (x y : ι → ℝ) :
    y ∈ oneFlipNeighborhood x ↔ IsBinaryVec y ∧ hammingDist x y = 1 := by
  rw [oneFlipNeighborhood_def, Set.mem_ofPred_eq]
  rw [Subsingleton.elim (fun _ : ι ↦ Classical.decEq ℝ) (fun _ ↦ inferInstance)]

/-- For a binary vector `x`, the one-flip neighborhood `S₁(x)` consists precisely of the
coordinate flips `flipCoord x i`. -/
theorem mem_oneFlipNeighborhood_iff_exists_flipCoord [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} (hx : IsBinaryVec x) (y : ι → ℝ) :
    y ∈ oneFlipNeighborhood x ↔ ∃ i, y = flipCoord x i := by
  classical
  rw [mem_oneFlipNeighborhood_iff]
  constructor
  · rintro ⟨hy, hdist⟩
    rw [hammingDist, Finset.card_eq_one] at hdist
    obtain ⟨i, hi⟩ := hdist
    refine ⟨i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji
      have hne : x j ≠ y j := by
        have hmem : j ∈ Finset.univ.filter (fun k ↦ x k ≠ y k) := by rw [hi]; simp
        exact (Finset.mem_filter.mp hmem).2
      rw [flipCoord_apply_self]
      rcases (isBinaryVec_iff x).mp hx j with hx0 | hx1 <;>
        rcases (isBinaryVec_iff y).mp hy j with hy0 | hy1 <;>
        simp_all
    · rw [flipCoord_apply_of_ne x hji]
      by_contra hne
      have hmem : j ∈ Finset.univ.filter (fun k ↦ x k ≠ y k) := by
        simp [Ne.symm hne]
      rw [hi, Finset.mem_singleton] at hmem
      exact hji hmem
  · rintro ⟨i, rfl⟩
    exact ⟨isBinaryVec_flipCoord hx i, hammingDist_flipCoord hx i⟩

/-- For a binary vector `x`, the one-flip neighborhood `S₁(x)` equals the range of
`flipCoord x`. -/
theorem oneFlipNeighborhood_eq_image_flipCoord [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} (hx : IsBinaryVec x) :
    oneFlipNeighborhood x = Set.range (flipCoord x) := by
  ext y
  simp [mem_oneFlipNeighborhood_iff_exists_flipCoord hx, eq_comm]

/-- A binary vector in `{0, 1}^ι` has exactly `|ι|` one-flip neighbors. -/
theorem ncard_oneFlipNeighborhood [Fintype ι] {x : ι → ℝ} (hx : IsBinaryVec x) :
    (oneFlipNeighborhood x).ncard = Fintype.card ι := by
  classical
  rw [oneFlipNeighborhood_eq_image_flipCoord hx, ← Set.image_univ,
    Set.ncard_image_of_injective Set.univ (flipCoord_injective hx), Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- A binary vector `x` is an `r`-flip local maximum for `Q` if `xᵀ Q x ≥ yᵀ Q y` for every
`y ∈ Sᵣ(x)`. -/
@[expose] noncomputable def IsRFlipLocalMax [Fintype ι] (Q : Matrix ι ι ℝ) (r : ℕ)
    (x : ι → ℝ) : Prop :=
  IsBinaryVec x ∧ ∀ y ∈ rFlipNeighborhood r x, quboObj Q 0 0 y ≤ quboObj Q 0 0 x

lemma isRFlipLocalMax_def [Fintype ι] (Q : Matrix ι ι ℝ) (r : ℕ) (x : ι → ℝ) :
    IsRFlipLocalMax Q r x =
      (IsBinaryVec x ∧ ∀ y ∈ rFlipNeighborhood r x, quboObj Q 0 0 y ≤ quboObj Q 0 0 x) := rfl

lemma isRFlipLocalMax_iff [Fintype ι] (Q : Matrix ι ι ℝ) (r : ℕ) (x : ι → ℝ) :
    IsRFlipLocalMax Q r x ↔
      IsBinaryVec x ∧ ∀ y ∈ rFlipNeighborhood r x, quboObj Q 0 0 y ≤ quboObj Q 0 0 x :=
  Iff.rfl

/-- A binary vector `x` is a one-flip local maximum for `Q` if `xᵀ Q x ≥ yᵀ Q y` for every
`y ∈ S₁(x)`. -/
@[expose] noncomputable def IsOneFlipLocalMax [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) : Prop :=
  IsBinaryVec x ∧ ∀ y ∈ oneFlipNeighborhood x, quboObj Q 0 0 y ≤ quboObj Q 0 0 x

lemma isOneFlipLocalMax_def [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsOneFlipLocalMax Q x =
      (IsBinaryVec x ∧ ∀ y ∈ oneFlipNeighborhood x, quboObj Q 0 0 y ≤ quboObj Q 0 0 x) := rfl

lemma isOneFlipLocalMax_iff [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsOneFlipLocalMax Q x ↔
      IsBinaryVec x ∧ ∀ y ∈ oneFlipNeighborhood x, quboObj Q 0 0 y ≤ quboObj Q 0 0 x :=
  Iff.rfl

lemma isRFlipLocalMax_one_iff [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsRFlipLocalMax Q 1 x ↔ IsOneFlipLocalMax Q x := by
  rw [isRFlipLocalMax_iff, isOneFlipLocalMax_iff, oneFlipNeighborhood_eq_rFlipNeighborhood]

/-- One-flip local optimality is equivalent to `quboObj Q 0 0 (flipCoord x i) ≤ quboObj Q 0 0 x`
for every coordinate `i`. -/
theorem isOneFlipLocalMax_iff_forall_flipCoord [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsOneFlipLocalMax Q x ↔
      IsBinaryVec x ∧ ∀ i, quboObj Q 0 0 (flipCoord x i) ≤ quboObj Q 0 0 x := by
  rw [isOneFlipLocalMax_iff]
  refine and_congr_right fun hx ↦ ?_
  simp only [mem_oneFlipNeighborhood_iff_exists_flipCoord hx, forall_exists_index,
    forall_eq_apply_imp_iff]

end FlipDefinitions

section MarginAndCharacterizations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Marginal flip expression `exprᵢ = Qᵢᵢ + ∑_{j ≠ i} (Qᵢⱼ + Qⱼᵢ) xⱼ` governing the change in
`xᵀ Q x` when flipping bit `i`. -/
@[expose] def flipMargin (Q : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  Q i i + ∑ j ∈ Finset.univ.erase i, (Q i j + Q j i) * x j

lemma flipMargin_def (Q : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    flipMargin Q x i = Q i i + ∑ j ∈ Finset.univ.erase i, (Q i j + Q j i) * x j := rfl

/-- When `Q` is symmetric, `flipMargin Q x i` simplifies to `Qᵢᵢ + 2 ∑_{j ≠ i} Qᵢⱼ xⱼ`. -/
theorem flipMargin_of_isSymm {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (x : ι → ℝ) (i : ι) :
    flipMargin Q x i = Q i i + 2 * ∑ j ∈ Finset.univ.erase i, Q i j * x j := by
  rw [flipMargin_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hji : Q j i = Q i j := hQ.apply i j
  rw [hji]; ring

private lemma row_quad_sub_flip (Q : Matrix ι ι ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) (i : ι) :
    (∑ j, Q i j * x i * x j) - (∑ j, Q i j * flipCoord x i i * flipCoord x i j) =
      (2 * x i - 1) * (Q i i + ∑ j ∈ Finset.univ.erase i, Q i j * x j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hdiag : Q i i * x i * x i - Q i i * flipCoord x i i * flipCoord x i i =
      (2 * x i - 1) * Q i i := by
    rw [flipCoord_apply_self]
    rcases (isBinaryVec_iff x).mp hx i with h0 | h1
    · rw [h0]; ring
    · rw [h1]; ring
  have hoff :
      ∑ j ∈ Finset.univ.erase i,
        (Q i j * x i * x j - Q i j * flipCoord x i i * flipCoord x i j) =
      (2 * x i - 1) * ∑ j ∈ Finset.univ.erase i, Q i j * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [flipCoord_apply_self, flipCoord_apply_of_ne x hji]
    ring
  rw [hdiag, hoff]; ring

private lemma other_row_quad_sub_flip (Q : Matrix ι ι ℝ) (x : ι → ℝ) {r i : ι} (hri : r ≠ i) :
    (∑ j, Q r j * x r * x j) - (∑ j, Q r j * flipCoord x i r * flipCoord x i j) =
      (2 * x i - 1) * (Q r i * x r) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hi : Q r i * x r * x i - Q r i * flipCoord x i r * flipCoord x i i =
      (2 * x i - 1) * (Q r i * x r) := by
    rw [flipCoord_apply_of_ne x hri, flipCoord_apply_self]; ring
  have hrest :
      ∑ j ∈ Finset.univ.erase i,
        (Q r j * x r * x j - Q r j * flipCoord x i r * flipCoord x i j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [flipCoord_apply_of_ne x hri, flipCoord_apply_of_ne x hji, sub_self]
  rw [hi, hrest, add_zero]

/-- On binary vectors, `xᵀ Q x` splits into diagonal linear terms `Qᵢᵢ xᵢ` (using `xᵢ² = xᵢ`)
plus off-diagonal quadratic terms `Qᵢⱼ xᵢ xⱼ` (`j ≠ i`). -/
theorem quboObj_eq_sum_diag_add_offDiag (Q : Matrix ι ι ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) :
    quboObj Q 0 0 x = ∑ i, (Q i i * x i + ∑ j ∈ Finset.univ.erase i, Q i j * x i * x j) := by
  rw [quboObj_eq_sum]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  rcases (isBinaryVec_iff x).mp hx i with h0 | h1
  · rw [h0]; ring
  · rw [h1]; ring

/-- Exact objective change under a single-bit flip `x ↦ flipCoord x i`:
`xᵀ Q x - (flipCoord x i)ᵀ Q (flipCoord x i) = (2 xᵢ - 1) · flipMargin Q x i`. -/
theorem quboObj_sub_flipCoord (Q : Matrix ι ι ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) (i : ι) :
    quboObj Q 0 0 x - quboObj Q 0 0 (flipCoord x i) = (2 * x i - 1) * flipMargin Q x i := by
  rw [quboObj_eq_sum, quboObj_eq_sum]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    row_quad_sub_flip Q hx i]
  have hothers :
      ∑ r ∈ Finset.univ.erase i,
        ((∑ j, Q r j * x r * x j) - (∑ j, Q r j * flipCoord x i r * flipCoord x i j)) =
      (2 * x i - 1) * ∑ r ∈ Finset.univ.erase i, Q r i * x r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    exact other_row_quad_sub_flip Q x (Finset.mem_erase.mp hr).1
  rw [hothers, flipMargin_def]
  have hsum :
      (∑ j ∈ Finset.univ.erase i, Q i j * x j) +
        (∑ j ∈ Finset.univ.erase i, Q j i * x j) =
      ∑ j ∈ Finset.univ.erase i, (Q i j + Q j i) * x j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    (2 * x i - 1) * (Q i i + ∑ j ∈ Finset.univ.erase i, Q i j * x j) +
        (2 * x i - 1) * ∑ r ∈ Finset.univ.erase i, Q r i * x r
      = (2 * x i - 1) * (Q i i + ((∑ j ∈ Finset.univ.erase i, Q i j * x j) +
          ∑ r ∈ Finset.univ.erase i, Q r i * x r)) := by ring
    _ = (2 * x i - 1) * (Q i i + ∑ j ∈ Finset.univ.erase i, (Q i j + Q j i) * x j) := by
          rw [hsum]

/-- Forward objective change under flipping coordinate `i`:
`(flipCoord x i)ᵀ Q (flipCoord x i) - xᵀ Q x = (1 - 2 xᵢ) · flipMargin Q x i`. -/
theorem quboObj_flipCoord_sub (Q : Matrix ι ι ℝ) {x : ι → ℝ} (hx : IsBinaryVec x) (i : ι) :
    quboObj Q 0 0 (flipCoord x i) - quboObj Q 0 0 x = (1 - 2 * x i) * flipMargin Q x i := by
  calc
    quboObj Q 0 0 (flipCoord x i) - quboObj Q 0 0 x
      = -(quboObj Q 0 0 x - quboObj Q 0 0 (flipCoord x i)) := by ring
    _ = -((2 * x i - 1) * flipMargin Q x i) := by rw [quboObj_sub_flipCoord Q hx i]
    _ = (1 - 2 * x i) * flipMargin Q x i := by ring

/-- Rearranged quadratic inequality characterization (Equation (3) of `arXiv:2104.01709v1`):
a binary vector `x` is a one-flip local maximum iff `flipMargin Q x i ≤ 2 * x i * flipMargin Q x i`
for every coordinate `i`. -/
theorem isOneFlipLocalMax_iff_margin_ineq (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsOneFlipLocalMax Q x ↔
      IsBinaryVec x ∧ ∀ i, flipMargin Q x i ≤ 2 * x i * flipMargin Q x i := by
  rw [isOneFlipLocalMax_iff_forall_flipCoord]
  refine and_congr_right fun hx ↦ forall_congr' fun i ↦ ?_
  have hdiff := quboObj_sub_flipCoord Q hx i
  constructor
  · intro hle; linarith
  · intro hmargin; linarith

/-- Isolated-variable characterization (Equation (2) of `arXiv:2104.01709v1`): a binary vector `x`
is a one-flip local maximum iff `(1 - x i) * flipMargin Q x i ≤ x i * flipMargin Q x i` for all
`i`. -/
theorem isOneFlipLocalMax_iff_isolated (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsOneFlipLocalMax Q x ↔
      IsBinaryVec x ∧ ∀ i, (1 - x i) * flipMargin Q x i ≤ x i * flipMargin Q x i := by
  rw [isOneFlipLocalMax_iff_margin_ineq]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hring :
      x i * flipMargin Q x i - (1 - x i) * flipMargin Q x i =
        2 * x i * flipMargin Q x i - flipMargin Q x i := by ring
  constructor <;> intro h <;> linarith

/-- **Lemma 1** (`arXiv:2104.01709v1`, Section 1): a binary vector `x` is a one-flip local
maximum for `Q` if and only if for every variable `i`, `flipMargin Q x i < 0 → x i = 0` and
`0 < flipMargin Q x i → x i = 1` (with `x i ∈ {0, 1}` unconstrained when `flipMargin Q x i = 0`). -/
theorem isOneFlipLocalMax_iff_sign (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsOneFlipLocalMax Q x ↔
      IsBinaryVec x ∧ ∀ i,
        (flipMargin Q x i < 0 → x i = 0) ∧ (0 < flipMargin Q x i → x i = 1) := by
  rw [isOneFlipLocalMax_iff_margin_ineq]
  refine and_congr_right fun hx ↦ forall_congr' fun i ↦ ?_
  rcases (isBinaryVec_iff x).mp hx i with h0 | h1
  · rw [h0]
    constructor
    · intro hle
      exact ⟨fun _ ↦ rfl, fun hpos ↦ by linarith⟩
    · rintro ⟨_, hpos⟩
      by_contra hnot
      have hgt : 0 < flipMargin Q x i := by linarith
      linarith [hpos hgt]
  · rw [h1]
    constructor
    · intro hle
      exact ⟨fun hneg ↦ by linarith, fun _ ↦ rfl⟩
    · rintro ⟨hneg, _⟩
      by_contra hnot
      have hlt : flipMargin Q x i < 0 := by linarith
      linarith [hneg hlt]

/-- Half-threshold characterization (`arXiv:2104.01709v1`, Section 1): a binary vector `x` is a
one-flip local maximum iff `0 < flipMargin Q x i → 1 / 2 < x i` and
`flipMargin Q x i < 0 → x i < 1 / 2` for every coordinate `i`. -/
theorem isOneFlipLocalMax_iff_half_threshold (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsOneFlipLocalMax Q x ↔
      IsBinaryVec x ∧ ∀ i,
        (0 < flipMargin Q x i → 1 / 2 < x i) ∧ (flipMargin Q x i < 0 → x i < 1 / 2) := by
  rw [isOneFlipLocalMax_iff_sign]
  refine and_congr_right fun hx ↦ forall_congr' fun i ↦ ?_
  rcases (isBinaryVec_iff x).mp hx i with h0 | h1
  · rw [h0]
    exact ⟨fun ⟨_, hp⟩ ↦ ⟨fun h ↦ by linarith [hp h], fun _ ↦ by norm_num⟩,
      fun ⟨hp, _⟩ ↦ ⟨fun _ ↦ rfl, fun h ↦ by linarith [hp h]⟩⟩
  · rw [h1]
    exact ⟨fun ⟨hn, _⟩ ↦ ⟨fun _ ↦ by norm_num, fun h ↦ by linarith [hn h]⟩,
      fun ⟨_, hn⟩ ↦ ⟨fun h ↦ by linarith [hn h], fun _ ↦ rfl⟩⟩

/-- Indifference ("else") case of Lemma 1: when `flipMargin Q x i = 0`, flipping bit `i` leaves
the objective value unchanged. -/
theorem quboObj_flipCoord_eq_of_flipMargin_eq_zero (Q : Matrix ι ι ℝ) {x : ι → ℝ}
    (hx : IsBinaryVec x) {i : ι} (hzero : flipMargin Q x i = 0) :
    quboObj Q 0 0 (flipCoord x i) = quboObj Q 0 0 x := by
  have h := quboObj_flipCoord_sub Q hx i
  rw [hzero, mul_zero] at h; linarith

/-- Linear big-$M$ constraint system (Equations (4)–(5) of `arXiv:2104.01709v1`):
`flipMargin Q x i ≤ M * x i` and `-M * (1 - x i) ≤ flipMargin Q x i` for all `i`. -/
@[expose] def SatisfiesBigMConstraints (Q : Matrix ι ι ℝ) (M : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, flipMargin Q x i ≤ M * x i ∧ -M * (1 - x i) ≤ flipMargin Q x i

lemma satisfiesBigMConstraints_def (Q : Matrix ι ι ℝ) (M : ℝ) (x : ι → ℝ) :
    SatisfiesBigMConstraints Q M x =
      (∀ i, flipMargin Q x i ≤ M * x i ∧ -M * (1 - x i) ≤ flipMargin Q x i) := rfl

lemma satisfiesBigMConstraints_iff (Q : Matrix ι ι ℝ) (M : ℝ) (x : ι → ℝ) :
    SatisfiesBigMConstraints Q M x ↔
      ∀ i, flipMargin Q x i ≤ M * x i ∧ -M * (1 - x i) ≤ flipMargin Q x i :=
  Iff.rfl

/-- Connection between `SatisfiesBigMConstraints` and the shared lower big-$M$ indicator predicate
`Optimization.SatisfiesLowerBigM` at threshold `0` with `ε = 0`. -/
theorem satisfiesBigMConstraints_iff_forall_satisfiesLowerBigM
    (Q : Matrix ι ι ℝ) (M : ℝ) (x : ι → ℝ) :
    SatisfiesBigMConstraints Q M x ↔
      ∀ i, Optimization.SatisfiesLowerBigM 0 (flipMargin Q x i) 0 M M (x i) := by
  rw [satisfiesBigMConstraints_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Optimization.satisfiesLowerBigM_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Any one-flip local maximum satisfies the big-$M$ linear constraints whenever
`M ≥ |flipMargin Q x i|` for every coordinate `i`. -/
theorem IsOneFlipLocalMax.satisfiesBigMConstraints {Q : Matrix ι ι ℝ} {x : ι → ℝ} {M : ℝ}
    (hx : IsOneFlipLocalMax Q x) (hM : ∀ i, |flipMargin Q x i| ≤ M) :
    SatisfiesBigMConstraints Q M x := by
  rw [isOneFlipLocalMax_iff_sign] at hx
  rcases hx with ⟨hbin, hsign⟩
  intro i
  obtain ⟨hlow, hhigh⟩ := abs_le.mp (hM i)
  rcases (isBinaryVec_iff x).mp hbin i with h0 | h1
  · rw [h0]
    have hle0 : flipMargin Q x i ≤ 0 := by
      by_contra hpos; linarith [(hsign i).2 (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rw [h1]
    have hge0 : 0 ≤ flipMargin Q x i := by
      by_contra hneg; linarith [(hsign i).1 (by linarith)]
    exact ⟨by linarith, by linarith⟩

/-- Soundness of the big-$M$ linear reformulation: every binary vector satisfying the big-$M$
constraints is a one-flip local maximum. -/
theorem isOneFlipLocalMax_of_satisfiesBigMConstraints {Q : Matrix ι ι ℝ} {x : ι → ℝ} {M : ℝ}
    (hbin : IsBinaryVec x) (hbig : SatisfiesBigMConstraints Q M x) :
    IsOneFlipLocalMax Q x := by
  rw [isOneFlipLocalMax_iff_sign]
  refine ⟨hbin, fun i ↦ ?_⟩
  obtain ⟨hupper, hlower⟩ := hbig i
  rcases (isBinaryVec_iff x).mp hbin i with h0 | h1
  · rw [h0] at hupper ⊢; exact ⟨fun _ ↦ rfl, fun hpos ↦ by linarith⟩
  · rw [h1] at hlower ⊢; exact ⟨fun hneg ↦ by linarith, fun _ ↦ rfl⟩

/-- Exact equivalence between one-flip local optimality and the big-$M$ linear reformulation
when `|flipMargin Q x i| ≤ M` for all `i`. -/
theorem isOneFlipLocalMax_iff_satisfiesBigMConstraints {Q : Matrix ι ι ℝ} {x : ι → ℝ} {M : ℝ}
    (hMbound : ∀ i, |flipMargin Q x i| ≤ M) (hbin : IsBinaryVec x) :
    IsOneFlipLocalMax Q x ↔ SatisfiesBigMConstraints Q M x :=
  ⟨fun h ↦ h.satisfiesBigMConstraints hMbound,
    isOneFlipLocalMax_of_satisfiesBigMConstraints hbin⟩

/-- Uniform `x`-independent bound on `|flipMargin Q x i|` over binary vectors `x ∈ {0, 1}^ι`. -/
theorem abs_flipMargin_le_of_isBinaryVec {Q : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsBinaryVec x) (i : ι) :
    |flipMargin Q x i| ≤ |Q i i| + ∑ j ∈ Finset.univ.erase i, |Q i j + Q j i| := by
  rw [flipMargin_def]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  have hx01 : |x j| ≤ 1 := by
    rcases (isBinaryVec_iff x).mp hx j with h | h <;> simp [h]
  nlinarith [abs_nonneg (Q i j + Q j i)]

/-- Uniform big-$M$ equivalence: any constant `M` dominating all row margin bounds characterizes
one-flip local optimality simultaneously for every binary vector `x`. -/
theorem isOneFlipLocalMax_iff_satisfiesBigMConstraints_of_uniform_bound
    {Q : Matrix ι ι ℝ} {M : ℝ}
    (hM : ∀ i, |Q i i| + ∑ j ∈ Finset.univ.erase i, |Q i j + Q j i| ≤ M)
    {x : ι → ℝ} (hbin : IsBinaryVec x) :
    IsOneFlipLocalMax Q x ↔ SatisfiesBigMConstraints Q M x :=
  isOneFlipLocalMax_iff_satisfiesBigMConstraints
    (fun i ↦ (abs_flipMargin_le_of_isBinaryVec hbin i).trans (hM i)) hbin

/-- For every finite QUBO matrix `Q`, there exists a single positive constant `M > 0` such that
`IsOneFlipLocalMax Q x ↔ SatisfiesBigMConstraints Q M x` for all binary vectors `x`. -/
theorem exists_pos_bigM_iff_isOneFlipLocalMax (Q : Matrix ι ι ℝ) :
    ∃ M > 0, ∀ x, IsBinaryVec x → (IsOneFlipLocalMax Q x ↔ SatisfiesBigMConstraints Q M x) := by
  let b : ι → ℝ := fun k ↦ |Q k k| + ∑ j ∈ Finset.univ.erase k, |Q k j + Q j k|
  have hb : ∀ k, 0 ≤ b k := fun k ↦
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hsum : 0 ≤ ∑ k, b k := Finset.sum_nonneg fun k _ ↦ hb k
  refine ⟨1 + ∑ k, b k, by linarith, fun x hx ↦ ?_⟩
  refine isOneFlipLocalMax_iff_satisfiesBigMConstraints_of_uniform_bound (fun i ↦ ?_) hx
  linarith [Finset.single_le_sum (f := b) (fun k _ ↦ hb k) (Finset.mem_univ i)]

end MarginAndCharacterizations

section GlobalOptimum

variable {ι : Type*} [Fintype ι]

/-- Every global binary maximizer of `quboObj Q 0 0` is a one-flip local optimum
(`arXiv:2104.01709v1`, Section 1). -/
theorem isOneFlipLocalMax_of_isGlobalMax {Q : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsBinaryVec x) (hmax : ∀ y, IsBinaryVec y → quboObj Q 0 0 y ≤ quboObj Q 0 0 x) :
    IsOneFlipLocalMax Q x := by
  classical
  rw [isOneFlipLocalMax_iff_forall_flipCoord]
  exact ⟨hx, fun i ↦ hmax _ (isBinaryVec_flipCoord hx i)⟩

/-- Every global binary maximizer of `quboObj Q 0 0` is an `r`-flip local optimum for every
`r : ℕ` (`arXiv:2104.01709v1`, Section 1). -/
theorem isRFlipLocalMax_of_isGlobalMax {Q : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : IsBinaryVec x) (hmax : ∀ y, IsBinaryVec y → quboObj Q 0 0 y ≤ quboObj Q 0 0 x)
    (r : ℕ) :
    IsRFlipLocalMax Q r x := by
  classical
  rw [isRFlipLocalMax_iff]
  refine ⟨hx, fun y hy ↦ ?_⟩
  rw [mem_rFlipNeighborhood_iff] at hy
  exact hmax y hy.1

/-- A vector `x` is a global binary maximizer of `quboObj Q 0 0` iff it is an `r`-flip local
maximum for every `r : ℕ`. -/
theorem isGlobalMax_iff_forall_rFlipLocalMax {Q : Matrix ι ι ℝ} {x : ι → ℝ} :
    (IsBinaryVec x ∧ ∀ y, IsBinaryVec y → quboObj Q 0 0 y ≤ quboObj Q 0 0 x) ↔
      ∀ r : ℕ, IsRFlipLocalMax Q r x := by
  classical
  constructor
  · rintro ⟨hx, hmax⟩ r
    exact isRFlipLocalMax_of_isGlobalMax hx hmax r
  · intro hall
    have hbin : IsBinaryVec x := (hall 0).1
    refine ⟨hbin, fun y hy ↦ ?_⟩
    exact (hall (hammingDist x y)).2 y ((mem_rFlipNeighborhood_iff (hammingDist x y) x y).mpr
      ⟨hy, rfl⟩)

end GlobalOptimum

section ThreeVariableExample

/-- The three-variable upper-triangular QUBO matrix from Section 1 of `arXiv:2104.01709v1`. -/
@[expose] def exampleQ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -4
    | 0, 1 => 12
    | 0, 2 => -12
    | 1, 1 => -8
    | 1, 2 => -8
    | 2, 2 => 9
    | _, _ => 0

lemma exampleQ_def :
    exampleQ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -4
        | 0, 1 => 12
        | 0, 2 => -12
        | 1, 1 => -8
        | 1, 2 => -8
        | 2, 2 => 9
        | _, _ => 0 := rfl

@[simp] lemma exampleQ_zero_zero : exampleQ 0 0 = -4 := rfl
@[simp] lemma exampleQ_zero_one : exampleQ 0 1 = 12 := rfl
@[simp] lemma exampleQ_zero_two : exampleQ 0 2 = -12 := rfl
@[simp] lemma exampleQ_one_zero : exampleQ 1 0 = 0 := rfl
@[simp] lemma exampleQ_one_one : exampleQ 1 1 = -8 := rfl
@[simp] lemma exampleQ_one_two : exampleQ 1 2 = -8 := rfl
@[simp] lemma exampleQ_two_zero : exampleQ 2 0 = 0 := rfl
@[simp] lemma exampleQ_two_one : exampleQ 2 1 = 0 := rfl
@[simp] lemma exampleQ_two_two : exampleQ 2 2 = 9 := rfl

private lemma quboObj_exampleQ_eval (x₀ x₁ x₂ : ℝ) :
    quboObj exampleQ 0 0 ![x₀, x₁, x₂] =
      -4 * x₀ ^ 2 - 8 * x₁ ^ 2 + 9 * x₂ ^ 2 + 12 * x₀ * x₁ - 12 * x₀ * x₂ - 8 * x₁ * x₂ := by
  rw [quboObj_eq_sum]
  simp [Fin.sum_univ_three]
  ring

private lemma flipMargin_exampleQ_zero (x₀ x₁ x₂ : ℝ) :
    flipMargin exampleQ ![x₀, x₁, x₂] 0 = -4 + 12 * x₁ - 12 * x₂ := by
  rw [flipMargin_def, show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
    Finset.sum_pair (by decide)]
  simp; ring

private lemma flipMargin_exampleQ_one (x₀ x₁ x₂ : ℝ) :
    flipMargin exampleQ ![x₀, x₁, x₂] 1 = -8 + 12 * x₀ - 8 * x₂ := by
  rw [flipMargin_def, show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
    Finset.sum_pair (by decide)]
  simp; ring

private lemma flipMargin_exampleQ_two (x₀ x₁ x₂ : ℝ) :
    flipMargin exampleQ ![x₀, x₁, x₂] 2 = 9 - 12 * x₀ - 8 * x₁ := by
  rw [flipMargin_def, show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  simp; ring

/-- Explicit three-inequality characterization of one-flip local optimality for `exampleQ`
matching the worked example in Section 1 of `arXiv:2104.01709v1`. -/
theorem isOneFlipLocalMax_exampleQ_iff_explicit_ineqs (x : Fin 3 → ℝ) :
    IsOneFlipLocalMax exampleQ x ↔
      IsBinaryVec x ∧
      -4 ≤ -8 * x 0 - 12 * x 1 + 12 * x 2 + 24 * x 0 * x 1 - 24 * x 0 * x 2 ∧
      -8 ≤ -12 * x 0 - 16 * x 1 + 8 * x 2 + 24 * x 0 * x 1 - 16 * x 1 * x 2 ∧
      9 ≤ 12 * x 0 + 8 * x 1 + 18 * x 2 - 24 * x 0 * x 2 - 16 * x 1 * x 2 := by
  have hvec : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
  rw [isOneFlipLocalMax_iff_margin_ineq]
  refine and_congr_right fun _ ↦ ?_
  have hm0 : flipMargin exampleQ x 0 = -4 + 12 * x 1 - 12 * x 2 := by
    conv_lhs => rw [hvec]; exact flipMargin_exampleQ_zero (x 0) (x 1) (x 2)
  have hm1 : flipMargin exampleQ x 1 = -8 + 12 * x 0 - 8 * x 2 := by
    conv_lhs => rw [hvec]; exact flipMargin_exampleQ_one (x 0) (x 1) (x 2)
  have hm2 : flipMargin exampleQ x 2 = 9 - 12 * x 0 - 8 * x 1 := by
    conv_lhs => rw [hvec]; exact flipMargin_exampleQ_two (x 0) (x 1) (x 2)
  have hr0 :
      2 * x 0 * (-4 + 12 * x 1 - 12 * x 2) - (-4 + 12 * x 1 - 12 * x 2) =
        (-8 * x 0 - 12 * x 1 + 12 * x 2 + 24 * x 0 * x 1 - 24 * x 0 * x 2) - (-4) := by ring
  have hr1 :
      2 * x 1 * (-8 + 12 * x 0 - 8 * x 2) - (-8 + 12 * x 0 - 8 * x 2) =
        (-12 * x 0 - 16 * x 1 + 8 * x 2 + 24 * x 0 * x 1 - 16 * x 1 * x 2) - (-8) := by ring
  have hr2 :
      2 * x 2 * (9 - 12 * x 0 - 8 * x 1) - (9 - 12 * x 0 - 8 * x 1) =
        (12 * x 0 + 8 * x 1 + 18 * x 2 - 24 * x 0 * x 2 - 16 * x 1 * x 2) - 9 := by ring
  constructor
  · intro hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    rw [hm0] at h0; rw [hm1] at h1; rw [hm2] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · change flipMargin exampleQ x 0 ≤ 2 * x 0 * flipMargin exampleQ x 0; rw [hm0]; linarith
    · change flipMargin exampleQ x 1 ≤ 2 * x 1 * flipMargin exampleQ x 1; rw [hm1]; linarith
    · change flipMargin exampleQ x 2 ≤ 2 * x 2 * flipMargin exampleQ x 2; rw [hm2]; linarith

/-- Objective evaluations at `[0, 0, 1]` and its one-flip neighbors `[1, 0, 1]`, `[0, 1, 1]`,
and `[0, 0, 0]` (`9`, `-7`, `-7`, and `0` respectively). -/
theorem quboObj_exampleQ_sol001_and_neighbors :
    quboObj exampleQ 0 0 ![0, 0, 1] = 9 ∧
    quboObj exampleQ 0 0 ![1, 0, 1] = -7 ∧
    quboObj exampleQ 0 0 ![0, 1, 1] = -7 ∧
    quboObj exampleQ 0 0 ![0, 0, 0] = 0 := by
  simp only [quboObj_exampleQ_eval]; norm_num

/-- Objective evaluations at `[1, 1, 0]` and its one-flip neighbors `[0, 1, 0]`, `[1, 0, 0]`,
and `[1, 1, 1]` (`0`, `-8`, `-4`, and `-11` respectively). -/
theorem quboObj_exampleQ_sol110_and_neighbors :
    quboObj exampleQ 0 0 ![1, 1, 0] = 0 ∧
    quboObj exampleQ 0 0 ![0, 1, 0] = -8 ∧
    quboObj exampleQ 0 0 ![1, 0, 0] = -4 ∧
    quboObj exampleQ 0 0 ![1, 1, 1] = -11 := by
  simp only [quboObj_exampleQ_eval]; norm_num

private lemma isBinaryVec_vec3 (x₀ x₁ x₂ : ℝ) :
    IsBinaryVec (![x₀, x₁, x₂] : Fin 3 → ℝ) ↔
      (x₀ = 0 ∨ x₀ = 1) ∧ (x₁ = 0 ∨ x₁ = 1) ∧ (x₂ = 0 ∨ x₂ = 1) := by
  rw [isBinaryVec_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp

/-- The candidate `[0, 0, 1]` is a one-flip local maximum of `exampleQ`. -/
theorem isOneFlipLocalMax_exampleQ_sol001 :
    IsOneFlipLocalMax exampleQ ![0, 0, 1] := by
  rw [isOneFlipLocalMax_iff_sign]
  refine ⟨(isBinaryVec_vec3 0 0 1).mpr ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl⟩, fun i ↦ ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, flipMargin_exampleQ_zero, Matrix.cons_val_zero]; norm_num
  · simp only [Fin.mk_one, flipMargin_exampleQ_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]; norm_num
  · simp only [Fin.reduceFinMk, flipMargin_exampleQ_two, Matrix.cons_val_two]; norm_num

/-- Counterexample to uniqueness in `onefliplocaloptimav9.tex:251`: `[1, 1, 0]` is also a
one-flip local maximum of `exampleQ`. -/
theorem isOneFlipLocalMax_exampleQ_sol110 :
    IsOneFlipLocalMax exampleQ ![1, 1, 0] := by
  rw [isOneFlipLocalMax_iff_sign]
  refine ⟨(isBinaryVec_vec3 1 1 0).mpr ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl⟩, fun i ↦ ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, flipMargin_exampleQ_zero, Matrix.cons_val_zero]; norm_num
  · simp only [Fin.mk_one, flipMargin_exampleQ_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]; norm_num
  · simp only [Fin.reduceFinMk, flipMargin_exampleQ_two, Matrix.cons_val_two]; norm_num

/-- Exhaustive classification of the one-flip local maxima of `exampleQ`:
`x` is a one-flip local maximum iff `x = ![0, 0, 1]` or `x = ![1, 1, 0]`. -/
theorem isOneFlipLocalMax_exampleQ_iff (x : Fin 3 → ℝ) :
    IsOneFlipLocalMax exampleQ x ↔ x = ![0, 0, 1] ∨ x = ![1, 1, 0] := by
  constructor
  · intro hx
    have hvec : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [hvec] at hx ⊢
    rw [isOneFlipLocalMax_iff_sign] at hx
    rcases hx with ⟨hbin, hsign⟩
    obtain ⟨hx0, hx1, hx2⟩ := (isBinaryVec_vec3 (x 0) (x 1) (x 2)).mp hbin
    have h0 : (-4 + 12 * x 1 - 12 * x 2 < 0 → x 0 = 0) ∧
        (0 < -4 + 12 * x 1 - 12 * x 2 → x 0 = 1) := by
      simpa only [flipMargin_exampleQ_zero, Matrix.cons_val_zero] using hsign 0
    have h1 : (-8 + 12 * x 0 - 8 * x 2 < 0 → x 1 = 0) ∧
        (0 < -8 + 12 * x 0 - 8 * x 2 → x 1 = 1) := by
      simpa only [flipMargin_exampleQ_one, Matrix.cons_val_one, Matrix.cons_val_zero] using hsign 1
    have h2 : (9 - 12 * x 0 - 8 * x 1 < 0 → x 2 = 0) ∧
        (0 < 9 - 12 * x 0 - 8 * x 1 → x 2 = 1) := by
      have h2' := hsign 2; rw [flipMargin_exampleQ_two] at h2'; exact h2'
    rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1 <;> rcases hx2 with hx2 | hx2
    · exfalso; rw [hx0, hx1, hx2] at h2; norm_num at h2
    · left; rw [hx0, hx1, hx2]
    · exfalso; rw [hx0, hx1, hx2] at h1; norm_num at h1
    · exfalso; rw [hx0, hx1, hx2] at h1; norm_num at h1
    · exfalso; rw [hx0, hx1, hx2] at h0; norm_num at h0
    · exfalso; rw [hx0, hx1, hx2] at h0; norm_num at h0
    · right; rw [hx0, hx1, hx2]
    · exfalso; rw [hx0, hx1, hx2] at h2; norm_num at h2
  · rintro (rfl | rfl)
    · exact isOneFlipLocalMax_exampleQ_sol001
    · exact isOneFlipLocalMax_exampleQ_sol110

/-- The worked three-variable example does not have a unique one-flip local maximum. -/
theorem not_unique_isOneFlipLocalMax_exampleQ :
    ¬ ∃! x, IsOneFlipLocalMax exampleQ x := by
  rintro ⟨x, _, huniq⟩
  have h1 : (![0, 0, 1] : Fin 3 → ℝ) = x := huniq _ isOneFlipLocalMax_exampleQ_sol001
  have h2 : (![1, 1, 0] : Fin 3 → ℝ) = x := huniq _ isOneFlipLocalMax_exampleQ_sol110
  have h0 : (![0, 0, 1] : Fin 3 → ℝ) 0 = (![1, 1, 0] : Fin 3 → ℝ) 0 := by rw [h1, h2]
  norm_num at h0

/-- Positive and negative witnesses for `SatisfiesBigMConstraints exampleQ 28`. -/
theorem satisfiesBigMConstraints_exampleQ_witnesses :
    SatisfiesBigMConstraints exampleQ 28 ![0, 0, 1] ∧
    SatisfiesBigMConstraints exampleQ 28 ![1, 1, 0] ∧
    ¬ SatisfiesBigMConstraints exampleQ 28 ![0, 0, 0] := by
  refine ⟨isOneFlipLocalMax_exampleQ_sol001.satisfiesBigMConstraints fun i ↦ ?_,
    isOneFlipLocalMax_exampleQ_sol110.satisfiesBigMConstraints fun i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, flipMargin_exampleQ_zero]; norm_num
    · simp only [Fin.mk_one, flipMargin_exampleQ_one]; norm_num
    · simp only [Fin.reduceFinMk, flipMargin_exampleQ_two]; norm_num
  · fin_cases i
    · simp only [Fin.zero_eta, flipMargin_exampleQ_zero]; norm_num
    · simp only [Fin.mk_one, flipMargin_exampleQ_one]; norm_num
    · simp only [Fin.reduceFinMk, flipMargin_exampleQ_two]; norm_num
  · have h2 := (h 2).1; rw [flipMargin_exampleQ_two] at h2; norm_num at h2

/-- The vector `[0, 0, 1]` is the global binary maximizer of `exampleQ`. -/
theorem isGlobalMax_exampleQ_sol001 :
    IsBinaryVec (![0, 0, 1] : Fin 3 → ℝ) ∧
      ∀ y, IsBinaryVec y → quboObj exampleQ 0 0 y ≤ quboObj exampleQ 0 0 ![0, 0, 1] := by
  refine ⟨(isBinaryVec_vec3 0 0 1).mpr ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl⟩, fun y hy ↦ ?_⟩
  have hvec : y = ![y 0, y 1, y 2] := by ext i; fin_cases i <;> rfl
  rw [hvec] at hy ⊢
  obtain ⟨hy0, hy1, hy2⟩ := (isBinaryVec_vec3 (y 0) (y 1) (y 2)).mp hy
  rcases hy0 with hy0 | hy0 <;> rcases hy1 with hy1 | hy1 <;> rcases hy2 with hy2 | hy2 <;>
    rw [hy0, hy1, hy2] <;> simp only [quboObj_exampleQ_eval] <;> norm_num

/-- The one-flip local maximum `[1, 1, 0]` is not a global binary maximizer of `exampleQ`. -/
theorem not_isGlobalMax_exampleQ_sol110 :
    ¬ (∀ y, IsBinaryVec y → quboObj exampleQ 0 0 y ≤ quboObj exampleQ 0 0 ![1, 1, 0]) := by
  intro hmax
  have hle := hmax ![0, 0, 1] isGlobalMax_exampleQ_sol001.1
  simp only [quboObj_exampleQ_eval] at hle; norm_num at hle

/-- The vector `[1, 1, 0]` is a 2-flip local maximum of `exampleQ` but fails 3-flip optimality
because its 3-flip neighbor `[0, 0, 1]` achieves objective value `9 > 0`. -/
theorem isRFlipLocalMax_exampleQ_sol110_two_not_three :
    IsRFlipLocalMax exampleQ 2 ![1, 1, 0] ∧ ¬ IsRFlipLocalMax exampleQ 3 ![1, 1, 0] := by
  classical
  have hfilt :
      Finset.univ.filter
        (fun k : Fin 3 ↦ (![1, 1, 0] : Fin 3 → ℝ) k ≠ ![0, 0, 1] k) = Finset.univ := by
    ext k; fin_cases k <;> simp
  constructor
  · rw [isRFlipLocalMax_iff]
    refine ⟨(isBinaryVec_vec3 1 1 0).mpr ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl⟩, fun y hy ↦ ?_⟩
    rw [mem_rFlipNeighborhood_iff] at hy
    rcases hy with ⟨hybin, hdist⟩
    have hvec : y = ![y 0, y 1, y 2] := by ext i; fin_cases i <;> rfl
    rw [hvec] at hybin hdist ⊢
    obtain ⟨hy0, hy1, hy2⟩ := (isBinaryVec_vec3 (y 0) (y 1) (y 2)).mp hybin
    have hcard :
        (Finset.univ.filter
          (fun k : Fin 3 ↦ (![1, 1, 0] : Fin 3 → ℝ) k ≠ ![y 0, y 1, y 2] k)).card = 2 := hdist
    rcases hy0 with hy0 | hy0 <;> rcases hy1 with hy1 | hy1 <;> rcases hy2 with hy2 | hy2 <;>
      rw [hy0, hy1, hy2] at hcard ⊢ <;>
      (simp only [quboObj_exampleQ_eval]; norm_num)
    rw [hfilt] at hcard; norm_num at hcard
  · intro h3
    rw [isRFlipLocalMax_iff] at h3
    have hmem : (![0, 0, 1] : Fin 3 → ℝ) ∈ rFlipNeighborhood 3 ![1, 1, 0] := by
      rw [mem_rFlipNeighborhood_iff]
      refine ⟨isGlobalMax_exampleQ_sol001.1, ?_⟩
      rw [hammingDist, hfilt]; decide
    have hle := h3.2 _ hmem
    simp only [quboObj_exampleQ_eval] at hle; norm_num at hle

end ThreeVariableExample

end Papers.arxiv_2104_01709

end

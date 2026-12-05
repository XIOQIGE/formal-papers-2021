module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kozik, "Improving Gebauer's
   construction of 3-chromatic hypergraphs with few edges", arXiv:2102.11674 (v1),
   https://arxiv.org/abs/2102.11674. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.HypergraphBlocker
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.Girth
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import TauCeti.Combinatorics.Hypergraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex Matrix, Cyclic Shifts, and Shift-Generated Uniform Hypergraphs

This module formalizes the core combinatorial carriers, row-dominance predicates, cyclic row
shifts, shift-generated `k`-uniform hypergraphs, colorability bridges, and good / `ε`-good shift
sequence families for Jakub Kozik, *"Improving Gebauer's construction of 3-chromatic hypergraphs
with few edges"* (`arXiv:2102.11674v1`, `constructivePropB.arXiv.tex`, Sections 1, 2.1, 2.2, 2.3,
3, and 3.1).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

* Section 1 (`constructivePropB.arXiv.tex`, lines 214–216): 2-colorability and Property B bridge
  (`isTwoColorable_toHypergraph_iff_hasPropertyB`).
* Section 2 & Section 2.1 (`constructivePropB.arXiv.tex`, lines 223–248): ground vertex matrix
  `MatrixVertex`, row submatrices `SubmatrixVertex` and `RowSubmatrix`, row color dominance
  `IsRowDominating`, `IsConsistentlyDominatedBy`, `IsConsistentlyDominated`, `IsRedDominated`,
  and the preliminary pigeonhole choice of `t` consistently dominated rows
  (`exists_isConsistentlyDominatedBy_submatrix`, `exists_consistentlyDominated_submatrix`).
* Section 2.2, Section 2.3 & Section 3.5 (`constructivePropB.arXiv.tex`, lines 251–286, 686–707):
  row-submatrix count bound (`card_rowSubmatrix`, `card_rowSubmatrix_lt_two_pow`), cyclic shifts
  `cyclicShift`, shifted colorings `shiftColoring`, monochromatic columns `monoCols`, hyperedges
  `submatrixEdge` and `liftSubmatrixEdge`, parameterized uniform hypergraphs
  `shiftSetSubmatrixHypergraph` and `shiftSetGlobalHypergraph`, non-2-colorability criterion
  (`not_isTwoColorable_shiftSetGlobalHypergraph`, `not_hasPropertyB_shiftSetGlobalHypergraph`),
  and 3-colorability (`rowThreeColoring`, `isThreeColorable_shiftSetGlobalHypergraph`).
* Section 3 & Section 3.1 (`constructivePropB.arXiv.tex`, lines 313–370): good shift sequences
  `IsGoodShift`, `goodShifts`, `goodShiftFamily`, and `ε`-good shift sequences
  `epsGoodThreshold`, `IsEpsGoodShift`, `epsGoodShifts`, `epsGoodShiftFamily`.

## Formalization notes

See `Papers/arxiv-2102.11674/README.md` (Formalization Notes). In Section 3.1
(`constructivePropB.arXiv.tex`, line 359), an `ε`-good shift prefix of length `i`
is written with threshold `s * ((1 - ε) / 2) ^ i`, whereas the immediately following deduction on
lines 360–365 states that every `ε`-good sequence of length `t` yields at least
`s * (1 - ε) ^ (t - 1) / 2 ^ t` red columns (so `s ≥ e * (k / t) * 2 ^ t` and `ε = 1 / t` give at
least `k / t` red columns, starting from `s / 2` in row `1` and losing a factor `(1 - ε) / 2` in
each of the remaining `t - 1` rows). Both the intended threshold `epsGoodThreshold`
(`IsEpsGoodShift`) matching line 362 and the literal threshold `literalEpsGoodThreshold`
(`IsLiteralEpsGoodShift`) matching line 359 are defined here so downstream modules can both prove
the main results and verify a concrete counterexample to the literal exponent.
-/

public section

namespace Papers.arxiv_2102_11674

open scoped Finset

section MatrixAndRowSubmatrices

/-- Ground vertex set of the `(2t - 1) × s` rectangular matrix `𝕄`. -/
abbrev MatrixVertex (t s : ℕ) : Type := Fin (2 * t - 1) × ZMod s
/-- Ground vertex cardinality `(2 * t - 1) * s` for positive row length `s`. -/
theorem card_matrixVertex (t s : ℕ) [NeZero s] :
    Fintype.card (MatrixVertex t s) = (2 * t - 1) * s := by simp

/-- Vertex set of an `r × s` row submatrix. -/
abbrev SubmatrixVertex (r s : ℕ) : Type := Fin r × ZMod s
/-- Submatrix vertex cardinality `r * s` for positive row length `s`. -/
theorem card_submatrixVertex (r s : ℕ) [NeZero s] :
    Fintype.card (SubmatrixVertex r s) = r * s := by simp

/-- Choice of `t` increasing rows out of `2 * t - 1` rows, modeled as `Fin t ↪o Fin (2 * t - 1)`. -/
abbrev RowSubmatrix (t : ℕ) : Type := Fin t ↪o Fin (2 * t - 1)

private def orderEmbFinEquivPowersetCard (k n : ℕ) :
    (Fin k ↪o Fin n) ≃
      {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard k} where
  toFun f := ⟨Finset.univ.map f.toEmbedding, by simp⟩
  invFun S := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
  left_inv f := (Finset.orderEmbOfFin_unique'
    (by simp) (fun x ↦ Finset.mem_map_of_mem f.toEmbedding (Finset.mem_univ x))).symm
  right_inv S := Subtype.ext (Finset.map_orderEmbOfFin_univ S.1
    (Finset.mem_powersetCard.mp S.2).2)

/-- Number of `t`-row submatrices of the `(2 * t - 1)`-row ground matrix. -/
@[simp] theorem card_rowSubmatrix (t : ℕ) : Fintype.card (RowSubmatrix t) = (2 * t - 1).choose t :=
  by rw [Fintype.card_congr (orderEmbFinEquivPowersetCard t (2 * t - 1)), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Strict upper bound `((2 * t - 1).choose t : ℝ) < 2 ^ (2 * t)` for `1 ≤ t`. -/
theorem card_rowSubmatrix_lt_two_pow {t : ℕ} (ht : 1 ≤ t) :
    ((2 * t - 1).choose t : ℝ) < (2 : ℝ) ^ (2 * t) := by
  have h1 : (2 * t - 1).choose t ≤ 2 ^ (2 * t - 1) := by
    rw [← Nat.sum_range_choose (2 * t - 1)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have h2 : 2 ^ (2 * t - 1) < 2 ^ (2 * t) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact_mod_cast h1.trans_lt h2

/-- Embedding of vertices of a `t × s` submatrix into the `(2 * t - 1) × s` ground matrix. -/
def submatrixEmbed {t s : ℕ} (M : RowSubmatrix t) : SubmatrixVertex t s ↪ MatrixVertex t s where
  toFun p := (M p.1, p.2)
  inj' p q h := by injection h with h1 h2; exact Prod.ext (M.injective h1) h2
/-- Definitional unfolding of `submatrixEmbed`. -/
theorem submatrixEmbed_def {t s : ℕ} (M : RowSubmatrix t) :
    (submatrixEmbed M : SubmatrixVertex t s → MatrixVertex t s) = fun p ↦ (M p.1, p.2) := by rfl
/-- Evaluation of `submatrixEmbed` on a submatrix vertex. -/
@[simp, grind =] theorem submatrixEmbed_apply {t s : ℕ} (M : RowSubmatrix t)
    (p : SubmatrixVertex t s) : submatrixEmbed M p = (M p.1, p.2) := by rfl

/-- Restriction of a 2-coloring of the ground matrix to the `t`-row submatrix `M`. -/
def restrictColoring {t s : ℕ} (M : RowSubmatrix t) (c : MatrixVertex t s → Bool) :
    SubmatrixVertex t s → Bool := fun p ↦ c (submatrixEmbed M p)
/-- Definitional unfolding of `restrictColoring`. -/
theorem restrictColoring_def {t s : ℕ} (M : RowSubmatrix t) (c : MatrixVertex t s → Bool) :
    restrictColoring M c = fun p ↦ c (M p.1, p.2) := by rfl
/-- Evaluation of `restrictColoring` on a submatrix vertex. -/
@[simp, grind =] theorem restrictColoring_apply {t s : ℕ} (M : RowSubmatrix t)
    (c : MatrixVertex t s → Bool) (p : SubmatrixVertex t s) :
    restrictColoring M c p = c (M p.1, p.2) := by rfl

end MatrixAndRowSubmatrices

section RowDominance

/-- Set of column indices in row `i` colored with `b` under a 2-coloring `C`. -/
def rowColorCols {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (b : Bool)
    (i : Fin r) : Finset (ZMod s) := Finset.univ.filter (fun y ↦ C (i, y) = b)
/-- Definitional unfolding of `rowColorCols`. -/
theorem rowColorCols_def {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (b : Bool)
    (i : Fin r) : rowColorCols C b i = Finset.univ.filter (fun y ↦ C (i, y) = b) := by rfl
/-- Membership characterization for `rowColorCols`. -/
@[simp, grind =] theorem mem_rowColorCols_iff {r s : ℕ} [NeZero s]
    {C : SubmatrixVertex r s → Bool} {b : Bool} {i : Fin r} {y : ZMod s} :
    y ∈ rowColorCols C b i ↔ C (i, y) = b := by simp [rowColorCols]

/-- In every row `i`, the counts of `true`-colored and `false`-colored entries sum to `s`. -/
theorem card_rowColorCols_true_add_false {r s : ℕ} [NeZero s]
    (C : SubmatrixVertex r s → Bool) (i : Fin r) :
    #(rowColorCols C true i) + #(rowColorCols C false i) = s := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod s))) (p := fun y ↦ C (i, y) = true)
  simpa [rowColorCols, Bool.not_eq_true] using h

/-- Negating a coloring swaps `b` with `!b` in `rowColorCols`. -/
@[simp] theorem rowColorCols_flip {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (b : Bool)
    (i : Fin r) : rowColorCols (fun p ↦ !C p) b i = rowColorCols C (!b) i := by
  ext y; cases b <;> simp

/-- Column colors of `restrictColoring M c` in row `i` equal those of `c` in row `M i`. -/
@[simp] theorem rowColorCols_restrictColoring {t s : ℕ} [NeZero s] (M : RowSubmatrix t)
    (c : MatrixVertex t s → Bool) (b : Bool) (i : Fin t) :
    rowColorCols (restrictColoring M c) b i = rowColorCols c b (M i) := by ext y; simp

/-- Color `b` dominates row `i` if at least half of row `i` has color `b`. -/
def IsRowDominating {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (b : Bool)
    (i : Fin r) : Prop := s ≤ 2 * #(rowColorCols C b i)
/-- Definitional unfolding of `IsRowDominating`. -/
theorem isRowDominating_def {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (b : Bool)
    (i : Fin r) : IsRowDominating C b i = (s ≤ 2 * #(rowColorCols C b i)) := by rfl
/-- Logical characterization of `IsRowDominating`. -/
@[grind =] theorem isRowDominating_iff {r s : ℕ} [NeZero s] {C : SubmatrixVertex r s → Bool}
    {b : Bool} {i : Fin r} : IsRowDominating C b i ↔ s ≤ 2 * #(rowColorCols C b i) := by rfl

/-- Real-valued half-row characterization of `IsRowDominating`. -/
theorem isRowDominating_iff_real {r s : ℕ} [NeZero s] {C : SubmatrixVertex r s → Bool} {b : Bool}
    {i : Fin r} : IsRowDominating C b i ↔ (s : ℝ) / 2 ≤ (#(rowColorCols C b i) : ℝ) := by
  rw [isRowDominating_iff]
  constructor
  · intro h; have hR : (s : ℝ) ≤ 2 * (#(rowColorCols C b i) : ℝ) := by exact_mod_cast h
    linarith
  · intro h; have hR : (s : ℝ) ≤ ((2 * #(rowColorCols C b i) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR

/-- Every row of a 2-colored matrix is dominated by `true` or by `false`. -/
theorem isRowDominating_true_or_false {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool)
    (i : Fin r) : IsRowDominating C true i ∨ IsRowDominating C false i := by
  rw [isRowDominating_iff, isRowDominating_iff]
  have h := card_rowColorCols_true_add_false C i; omega

/-- Row dominance for `restrictColoring M c` at `i` matches row dominance for `c` at `M i`. -/
@[simp] theorem isRowDominating_restrictColoring_iff {t s : ℕ} [NeZero s] (M : RowSubmatrix t)
    (c : MatrixVertex t s → Bool) (b : Bool) (i : Fin t) :
    IsRowDominating (restrictColoring M c) b i ↔ IsRowDominating c b (M i) := by
  simp [isRowDominating_iff]

/-- A coloring `C` is *consistently dominated by `b`* if `b` dominates every row. -/
def IsConsistentlyDominatedBy {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool)
    (b : Bool) : Prop := ∀ i : Fin r, IsRowDominating C b i
/-- Definitional unfolding of `IsConsistentlyDominatedBy`. -/
theorem isConsistentlyDominatedBy_def {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool)
    (b : Bool) : IsConsistentlyDominatedBy C b = ∀ i : Fin r, IsRowDominating C b i := by rfl
/-- Logical characterization of `IsConsistentlyDominatedBy`. -/
@[grind =] theorem isConsistentlyDominatedBy_iff {r s : ℕ} [NeZero s]
    {C : SubmatrixVertex r s → Bool} {b : Bool} :
    IsConsistentlyDominatedBy C b ↔ ∀ i : Fin r, IsRowDominating C b i := by rfl

/-- A coloring `C` is *consistently dominated* if a single color dominates all rows. -/
def IsConsistentlyDominated {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) : Prop :=
  ∃ b : Bool, IsConsistentlyDominatedBy C b
/-- Definitional unfolding of `IsConsistentlyDominated`. -/
theorem isConsistentlyDominated_def {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) :
    IsConsistentlyDominated C = ∃ b : Bool, IsConsistentlyDominatedBy C b := by rfl
/-- Logical characterization of `IsConsistentlyDominated`. -/
@[grind =] theorem isConsistentlyDominated_iff {r s : ℕ} [NeZero s]
    {C : SubmatrixVertex r s → Bool} :
    IsConsistentlyDominated C ↔ ∃ b : Bool, IsConsistentlyDominatedBy C b := by rfl

/-- A coloring `C` is *red-dominated* if `true` dominates every row. -/
def IsRedDominated {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) : Prop :=
  IsConsistentlyDominatedBy C true
/-- Definitional unfolding of `IsRedDominated`. -/
theorem isRedDominated_def {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) :
    IsRedDominated C = IsConsistentlyDominatedBy C true := by rfl
/-- Logical characterization of `IsRedDominated`. -/
@[grind =] theorem isRedDominated_iff {r s : ℕ} [NeZero s] {C : SubmatrixVertex r s → Bool} :
    IsRedDominated C ↔ IsConsistentlyDominatedBy C true := by rfl

/-- Negating every vertex color turns a `false`-dominated coloring into a red-dominated coloring. -/
theorem isRedDominated_flip_iff {r s : ℕ} [NeZero s] {C : SubmatrixVertex r s → Bool} :
    IsRedDominated (fun p ↦ !C p) ↔ IsConsistentlyDominatedBy C false := by
  simp [isRedDominated_iff, isConsistentlyDominatedBy_iff, isRowDominating_iff]

/-- **Preliminary choice of rows (explicit color form).** Every 2-coloring of the `(2t - 1) × s`
ground matrix admits a `t`-row submatrix `M` whose rows are all dominated by one color `b`. -/
theorem exists_isConsistentlyDominatedBy_submatrix {t s : ℕ} [NeZero s] (ht : 1 ≤ t)
    (c : MatrixVertex t s → Bool) :
    ∃ (M : RowSubmatrix t) (b : Bool), IsConsistentlyDominatedBy (restrictColoring M c) b := by
  classical
  let R : Bool → Finset (Fin (2 * t - 1)) :=
    fun b ↦ Finset.univ.filter (fun r ↦ IsRowDominating c b r)
  have huniv : R true ∪ R false = Finset.univ := by
    ext r; simp [R, isRowDominating_true_or_false c r]
  have hsum : 2 * t - 1 ≤ #(R true) + #(R false) := by
    have hcard : #(R true ∪ R false) = 2 * t - 1 := by simp [huniv]
    linarith [Finset.card_union_le (R true) (R false)]
  have hex : t ≤ #(R true) ∨ t ≤ #(R false) := by omega
  rcases hex with htrue | hfalse
  · refine ⟨(R true).orderEmbOfCardLe htrue, true, fun i ↦ ?_⟩
    rw [isRowDominating_restrictColoring_iff]
    exact (Finset.mem_filter.mp ((R true).orderEmbOfCardLe_mem htrue i)).2
  · refine ⟨(R false).orderEmbOfCardLe hfalse, false, fun i ↦ ?_⟩
    rw [isRowDominating_restrictColoring_iff]
    exact (Finset.mem_filter.mp ((R false).orderEmbOfCardLe_mem hfalse i)).2

/-- **Preliminary choice of rows.** Every 2-coloring of the `(2t - 1) × s` ground matrix admits at
least one consistently dominated `t`-row submatrix `M`. -/
theorem exists_consistentlyDominated_submatrix {t s : ℕ} [NeZero s] (ht : 1 ≤ t)
    (c : MatrixVertex t s → Bool) :
    ∃ M : RowSubmatrix t, IsConsistentlyDominated (restrictColoring M c) := by
  rcases exists_isConsistentlyDominatedBy_submatrix ht c with ⟨M, b, hMb⟩
  exact ⟨M, b, hMb⟩

end RowDominance

section CyclicShiftsAndHypergraphs

/-- Cyclic shift `A + x` of a subset `A ⊆ ZMod s` by `x : ZMod s`. -/
def cyclicShift {s : ℕ} (A : Finset (ZMod s)) (x : ZMod s) : Finset (ZMod s) := A.image (· + x)
/-- Definitional unfolding of `cyclicShift`. -/
theorem cyclicShift_def {s : ℕ} (A : Finset (ZMod s)) (x : ZMod s) :
    cyclicShift A x = A.image (· + x) := by rfl
/-- Membership in `cyclicShift A x` holds iff `y - x ∈ A`. -/
@[simp, grind =] theorem mem_cyclicShift_iff {s : ℕ} {A : Finset (ZMod s)} {x y : ZMod s} :
    y ∈ cyclicShift A x ↔ y - x ∈ A := by
  simp only [cyclicShift, Finset.mem_image]
  exact ⟨by rintro ⟨a, ha, rfl⟩; simpa using ha, fun h ↦ ⟨y - x, h, sub_add_cancel y x⟩⟩

/-- Cyclic shifting preserves cardinality. -/
@[simp] theorem card_cyclicShift {s : ℕ} (A : Finset (ZMod s)) (x : ZMod s) :
    #(cyclicShift A x) = #A := Finset.card_image_of_injective A (add_left_injective x)
/-- Shifting by `0` is the identity on subsets of `ZMod s`. -/
@[simp] theorem cyclicShift_zero {s : ℕ} (A : Finset (ZMod s)) : cyclicShift A 0 = A := by
  ext y; simp
/-- Iterated cyclic shifts compose additively. -/
theorem cyclicShift_add {s : ℕ} (A : Finset (ZMod s)) (x₁ x₂ : ZMod s) :
    cyclicShift (cyclicShift A x₁) x₂ = cyclicShift A (x₁ + x₂) := by
  ext y; simp [sub_sub, add_comm]
/-- Cyclic shift of the empty set is empty. -/
@[simp] theorem cyclicShift_empty {s : ℕ} (x : ZMod s) : cyclicShift (∅ : Finset (ZMod s)) x = ∅ :=
  by simp [cyclicShift]

/-- Translation identity `#(cyclicShift A x ∩ B) = #(A ∩ cyclicShift B (-x))`. -/
theorem card_cyclicShift_inter_eq {s : ℕ} (A B : Finset (ZMod s)) (x : ZMod s) :
    #(cyclicShift A x ∩ B) = #(A ∩ cyclicShift B (-x)) := by
  have heq : cyclicShift (A ∩ cyclicShift B (-x)) x = cyclicShift A x ∩ B := by
    ext y; simp [sub_eq_add_neg, add_assoc]
  rw [← heq, card_cyclicShift]

/-- Shifted submatrix coloring `M(σ)` obtained by cyclically shifting each row `i` by `σ i`. -/
def shiftColoring {r s : ℕ} (C : SubmatrixVertex r s → Bool) (σ : Fin r → ZMod s) :
    SubmatrixVertex r s → Bool := fun p ↦ C (p.1, p.2 - σ p.1)
/-- Definitional unfolding of `shiftColoring`. -/
theorem shiftColoring_def {r s : ℕ} (C : SubmatrixVertex r s → Bool) (σ : Fin r → ZMod s) :
    shiftColoring C σ = fun p ↦ C (p.1, p.2 - σ p.1) := by rfl
/-- Evaluation of `shiftColoring` on a submatrix vertex. -/
@[simp, grind =] theorem shiftColoring_apply {r s : ℕ} (C : SubmatrixVertex r s → Bool)
    (σ : Fin r → ZMod s) (p : SubmatrixVertex r s) :
    shiftColoring C σ p = C (p.1, p.2 - σ p.1) := by rfl

/-- Column indices `y : ZMod s` monochromatic of color `b` in the shifted matrix `M(σ)`. -/
def monoCols {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (b : Bool)
    (σ : Fin r → ZMod s) : Finset (ZMod s) :=
  Finset.univ.filter (fun y ↦ ∀ i : Fin r, shiftColoring C σ (i, y) = b)
/-- Definitional unfolding of `monoCols`. -/
theorem monoCols_def {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (b : Bool)
    (σ : Fin r → ZMod s) :
    monoCols C b σ = Finset.univ.filter (fun y ↦ ∀ i : Fin r, shiftColoring C σ (i, y) = b) := by
  rfl
/-- Membership characterization for `monoCols`. -/
@[simp, grind =] theorem mem_monoCols_iff {r s : ℕ} [NeZero s] {C : SubmatrixVertex r s → Bool}
    {b : Bool} {σ : Fin r → ZMod s} {y : ZMod s} :
    y ∈ monoCols C b σ ↔ ∀ i : Fin r, C (i, y - σ i) = b := by simp [monoCols]

/-- Column `y` is `b`-monochromatic under `σ` iff `y` lies in `cyclicShift (rowColorCols C b i)`
for every row `i`. -/
theorem mem_monoCols_iff_forall_mem_cyclicShift {r s : ℕ} [NeZero s]
    {C : SubmatrixVertex r s → Bool} {b : Bool} {σ : Fin r → ZMod s} {y : ZMod s} :
    y ∈ monoCols C b σ ↔ ∀ i : Fin r, y ∈ cyclicShift (rowColorCols C b i) (σ i) := by simp
/-- Monochromatic `false` columns of `C` coincide with monochromatic `true` columns of `!C`. -/
theorem monoCols_flip_false {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool)
    (σ : Fin r → ZMod s) : monoCols C false σ = monoCols (fun p ↦ !C p) true σ := by ext y; simp
/-- Adding a uniform shift `x` to every row shift cyclically shifts `monoCols` by `x`. -/
theorem monoCols_add_const {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (b : Bool)
    (σ : Fin r → ZMod s) (x : ZMod s) :
    monoCols C b (fun i ↦ σ i + x) = cyclicShift (monoCols C b σ) x := by
  ext y; simp [sub_add_eq_sub_sub, sub_right_comm]
/-- Adding a uniform shift `x` to every row shift preserves `#(monoCols C b σ)`. -/
@[simp] theorem card_monoCols_add_const {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool)
    (b : Bool) (σ : Fin r → ZMod s) (x : ZMod s) :
    #(monoCols C b (fun i ↦ σ i + x)) = #(monoCols C b σ) := by
  rw [monoCols_add_const, card_cyclicShift]

/-- Decomposition of `monoCols` on `r + 1` rows into the first `r` rows intersected with the
shifted `(r + 1)`-th row. -/
theorem monoCols_succ {r s : ℕ} [NeZero s] (C : SubmatrixVertex (r + 1) s → Bool) (b : Bool)
    (σ : Fin (r + 1) → ZMod s) :
    monoCols C b σ =
      monoCols (fun p : SubmatrixVertex r s ↦ C (p.1.castSucc, p.2)) b (fun i ↦ σ i.castSucc) ∩
        cyclicShift (rowColorCols C b (Fin.last r)) (σ (Fin.last r)) := by
  ext y; simp [Fin.forall_fin_succ']

private def submatrixEdgeEmb {t s : ℕ} (σ : Fin t → ZMod s) :
    (Fin t × ZMod s) ↪ SubmatrixVertex t s where
  toFun p := (p.1, p.2 - σ p.1)
  inj' p q h := by
    rcases p with ⟨i, y₁⟩; rcases q with ⟨j, y₂⟩
    injection h with hij hy; subst hij; exact Prod.ext rfl (sub_left_inj.mp hy)

@[simp]
private theorem submatrixEdgeEmb_apply {t s : ℕ} (σ : Fin t → ZMod s) (p : Fin t × ZMod s) :
    submatrixEdgeEmb σ p = (p.1, p.2 - σ p.1) := by rfl

/-- Submatrix hyperedge built from all entries in columns `I ⊆ ZMod s` of `M(σ)`. -/
def submatrixEdge {t s : ℕ} (σ : Fin t → ZMod s) (I : Finset (ZMod s)) :
    Finset (SubmatrixVertex t s) :=
  ((Finset.univ : Finset (Fin t)) ×ˢ I).map (submatrixEdgeEmb σ)
/-- Definitional image characterization of `submatrixEdge`. -/
theorem submatrixEdge_def {t s : ℕ} (σ : Fin t → ZMod s) (I : Finset (ZMod s)) :
    submatrixEdge σ I =
      ((Finset.univ : Finset (Fin t)) ×ˢ I).image (fun p ↦ (p.1, p.2 - σ p.1)) := by
  ext q; simp [submatrixEdge]
/-- Vertex `p = (i, z)` belongs to `submatrixEdge σ I` iff `z + σ i ∈ I`. -/
@[simp, grind =] theorem mem_submatrixEdge_iff {t s : ℕ} {σ : Fin t → ZMod s}
    {I : Finset (ZMod s)} {p : SubmatrixVertex t s} : p ∈ submatrixEdge σ I ↔ p.2 + σ p.1 ∈ I := by
  simp only [submatrixEdge, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
    submatrixEdgeEmb_apply, Prod.exists]
  exact ⟨by rintro ⟨i, y, hyI, rfl⟩; simpa using hyI,
    fun hp ↦ ⟨p.1, p.2 + σ p.1, hp, by simp⟩⟩
/-- Every hyperedge `submatrixEdge σ I` has cardinality `t * #I`. -/
@[simp] theorem card_submatrixEdge {t s : ℕ} (σ : Fin t → ZMod s) (I : Finset (ZMod s)) :
    #(submatrixEdge σ I) = t * #I := by simp [submatrixEdge]

/-- If `I ⊆ monoCols C b σ`, then `submatrixEdge σ I` is monochromatic of color `b` under `C`. -/
theorem color_eq_of_mem_submatrixEdge {t s : ℕ} [NeZero s] {C : SubmatrixVertex t s → Bool}
    {b : Bool} {σ : Fin t → ZMod s} {I : Finset (ZMod s)} (hI : I ⊆ monoCols C b σ)
    {p : SubmatrixVertex t s} (hp : p ∈ submatrixEdge σ I) : C p = b := by
  have hy : p.2 + σ p.1 ∈ monoCols C b σ := hI (mem_submatrixEdge_iff.mp hp)
  simpa using (mem_monoCols_iff.mp hy) p.1

/-- Lift of a submatrix hyperedge into `MatrixVertex t s` along `M : RowSubmatrix t`. -/
def liftSubmatrixEdge {t s : ℕ} (M : RowSubmatrix t) (e : Finset (SubmatrixVertex t s)) :
    Finset (MatrixVertex t s) := e.map (submatrixEmbed M)
/-- Definitional unfolding of `liftSubmatrixEdge`. -/
theorem liftSubmatrixEdge_def {t s : ℕ} (M : RowSubmatrix t)
    (e : Finset (SubmatrixVertex t s)) :
    liftSubmatrixEdge M e = e.map (submatrixEmbed M) := by rfl
/-- Lifting a submatrix hyperedge preserves its vertex cardinality. -/
@[simp] theorem card_liftSubmatrixEdge {t s : ℕ} (M : RowSubmatrix t)
    (e : Finset (SubmatrixVertex t s)) : #(liftSubmatrixEdge M e) = #e := Finset.card_map _
/-- Membership characterization for `liftSubmatrixEdge`. -/
@[simp, grind =] theorem mem_liftSubmatrixEdge_iff {t s : ℕ} {M : RowSubmatrix t}
    {e : Finset (SubmatrixVertex t s)} {v : MatrixVertex t s} :
    v ∈ liftSubmatrixEdge M e ↔ ∃ p ∈ e, (M p.1, p.2) = v := by simp [liftSubmatrixEdge]

/-- `(t * q)`-uniform submatrix hypergraph generated by shifts `S` and `q`-subsets of `ZMod s`. -/
def shiftSetSubmatrixHypergraph (t q s : ℕ) [NeZero s] (S : Finset (Fin t → ZMod s)) :
    TauCeti.UniformHypergraph (t * q) (SubmatrixVertex t s) where
  edges := (S ×ˢ (Finset.univ : Finset (ZMod s)).powersetCard q).image
    (fun p ↦ submatrixEdge p.1 p.2)
  edge_card e he := by
    rcases Finset.mem_image.mp he with ⟨⟨σ, I⟩, hmem, rfl⟩
    rw [card_submatrixEdge, (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).2).2]
/-- Definitional edge-set formula for `shiftSetSubmatrixHypergraph`. -/
theorem edges_shiftSetSubmatrixHypergraph (t q s : ℕ) [NeZero s]
    (S : Finset (Fin t → ZMod s)) :
    (shiftSetSubmatrixHypergraph t q s S).edges =
      (S ×ˢ (Finset.univ : Finset (ZMod s)).powersetCard q).image
        (fun p ↦ submatrixEdge p.1 p.2) := by rfl
/-- Hyperedge membership characterization for `shiftSetSubmatrixHypergraph`. -/
@[simp, grind =] theorem mem_edges_shiftSetSubmatrixHypergraph_iff {t q s : ℕ} [NeZero s]
    {S : Finset (Fin t → ZMod s)} {e : Finset (SubmatrixVertex t s)} :
    e ∈ (shiftSetSubmatrixHypergraph t q s S).edges ↔
      ∃ σ ∈ S, ∃ I : Finset (ZMod s), #I = q ∧ submatrixEdge σ I = e := by
  simp only [shiftSetSubmatrixHypergraph, Finset.mem_image, Finset.mem_product,
    Finset.mem_powersetCard, Finset.subset_univ, true_and, Prod.exists]
  exact ⟨fun ⟨σ, I, ⟨hσ, hI⟩, h⟩ ↦ ⟨σ, hσ, I, hI, h⟩,
    fun ⟨σ, hσ, I, hI, h⟩ ↦ ⟨σ, I, ⟨hσ, hI⟩, h⟩⟩

/-- `(t * q)`-uniform global hypergraph on `MatrixVertex t s` uniting lifted submatrix edges over
all `M : RowSubmatrix t`. -/
noncomputable def shiftSetGlobalHypergraph (t q s : ℕ) [NeZero s]
    (S : Finset (Fin t → ZMod s)) :
    TauCeti.UniformHypergraph (t * q) (MatrixVertex t s) where
  edges := Finset.univ.biUnion (fun M : RowSubmatrix t ↦
    (shiftSetSubmatrixHypergraph t q s S).edges.image (liftSubmatrixEdge M))
  edge_card e he := by
    rcases Finset.mem_biUnion.mp he with ⟨M, -, heM⟩
    rcases Finset.mem_image.mp heM with ⟨f, hf, rfl⟩
    rw [card_liftSubmatrixEdge, (shiftSetSubmatrixHypergraph t q s S).edge_card f hf]
/-- Definitional edge-set formula for `shiftSetGlobalHypergraph`. -/
theorem edges_shiftSetGlobalHypergraph (t q s : ℕ) [NeZero s]
    (S : Finset (Fin t → ZMod s)) :
    (shiftSetGlobalHypergraph t q s S).edges =
      Finset.univ.biUnion (fun M : RowSubmatrix t ↦
        (shiftSetSubmatrixHypergraph t q s S).edges.image (liftSubmatrixEdge M)) := by rfl
/-- Hyperedge membership characterization for `shiftSetGlobalHypergraph`. -/
@[simp, grind =] theorem mem_edges_shiftSetGlobalHypergraph_iff {t q s : ℕ} [NeZero s]
    {S : Finset (Fin t → ZMod s)} {e : Finset (MatrixVertex t s)} :
    e ∈ (shiftSetGlobalHypergraph t q s S).edges ↔
      ∃ M : RowSubmatrix t, ∃ f ∈ (shiftSetSubmatrixHypergraph t q s S).edges,
        liftSubmatrixEdge M f = e := by simp [shiftSetGlobalHypergraph]

/-- `(shiftSetGlobalHypergraph t q s S).toHypergraph` is `(t * q)`-uniform. -/
theorem isUniform_toHypergraph_shiftSetGlobalHypergraph (t q s : ℕ) [NeZero s]
    (S : Finset (Fin t → ZMod s)) :
    (shiftSetGlobalHypergraph t q s S).toHypergraph.IsUniform (t * q) :=
  (shiftSetGlobalHypergraph t q s S).isUniform_toHypergraph

/-- Hyperedge count `H.toHypergraph.size` of any `TauCeti.UniformHypergraph` equals `#H.edges`. -/
theorem size_toHypergraph_eq_card_edges {r : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph r V) : H.toHypergraph.size = #H.edges :=
  H.toHypergraph_size

/-- Equivalence between 2-colorability and Property B for any `TauCeti.UniformHypergraph`. -/
theorem isTwoColorable_toHypergraph_iff_hasPropertyB {r : ℕ} {V : Type*}
    (H : TauCeti.UniformHypergraph r V) :
    H.toHypergraph.IsTwoColorable ↔ H.toHypergraph.HasPropertyB := by
  rw [Hypergraph.isTwoColorable_iff, TauCeti.UniformHypergraph.hasPropertyB_toHypergraph_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun e he ↦ ?_⟩
    have heSet : (e : Set V) ∈ H.toHypergraph.edgeSet :=
      TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he
    rcases hc (e : Set V) heSet with ⟨u, hu, v, hv, huv⟩
    cases hcu : c u <;> cases hcv : c v
    · exact absurd (hcu.trans hcv.symm) huv
    · exact ⟨⟨v, hv, hcv⟩, ⟨u, hu, hcu⟩⟩
    · exact ⟨⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩
    · exact absurd (hcu.trans hcv.symm) huv
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [Hypergraph.isProperColoring_def, H.toHypergraph_edgeSet]
    rintro _ ⟨e, he, rfl⟩
    rcases hc e he with ⟨⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩
    exact ⟨u, hu, v, hv, by simp [hcu, hcv]⟩

/-- Upper bound `#(shiftSetSubmatrixHypergraph t q s S).edges ≤ #S * s.choose q`. -/
theorem card_edges_shiftSetSubmatrixHypergraph_le (t q s : ℕ) [NeZero s]
    (S : Finset (Fin t → ZMod s)) :
    #(shiftSetSubmatrixHypergraph t q s S).edges ≤ #S * s.choose q := by
  calc #(shiftSetSubmatrixHypergraph t q s S).edges
      ≤ #(S ×ˢ (Finset.univ : Finset (ZMod s)).powersetCard q) := Finset.card_image_le
    _ = #S * s.choose q := by simp [Finset.card_product]

/-- Upper bound `#(shiftSetGlobalHypergraph t q s S).edges ≤ (2 * t - 1).choose t * (#S * ...)`. -/
theorem card_edges_shiftSetGlobalHypergraph_le (t q s : ℕ) [NeZero s]
    (S : Finset (Fin t → ZMod s)) :
    #(shiftSetGlobalHypergraph t q s S).edges ≤ (2 * t - 1).choose t * (#S * s.choose q) := by
  calc #(shiftSetGlobalHypergraph t q s S).edges
      ≤ ∑ M : RowSubmatrix t,
          #((shiftSetSubmatrixHypergraph t q s S).edges.image (liftSubmatrixEdge M)) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _M : RowSubmatrix t, (#S * s.choose q) :=
        Finset.sum_le_sum fun _ _ ↦
          Finset.card_image_le.trans (card_edges_shiftSetSubmatrixHypergraph_le t q s S)
    _ = (2 * t - 1).choose t * (#S * s.choose q) := by simp [card_rowSubmatrix]

/-- A shift `σ ∈ S` with `q ≤ #(monoCols C b σ)` yields a `b`-monochromatic submatrix hyperedge. -/
theorem exists_monochromatic_edge_shiftSetSubmatrixHypergraph {t q s : ℕ} [NeZero s]
    {S : Finset (Fin t → ZMod s)} {C : SubmatrixVertex t s → Bool} {b : Bool}
    {σ : Fin t → ZMod s} (hσ : σ ∈ S) (hq : q ≤ #(monoCols C b σ)) :
    ∃ e ∈ (shiftSetSubmatrixHypergraph t q s S).edges, ∀ p ∈ e, C p = b := by
  rcases Finset.exists_subset_card_eq hq with ⟨I, hIsub, hIcard⟩
  exact ⟨submatrixEdge σ I, mem_edges_shiftSetSubmatrixHypergraph_iff.mpr ⟨σ, hσ, I, hIcard, rfl⟩,
    fun p hp ↦ color_eq_of_mem_submatrixEdge hIsub hp⟩

/-- If every red-dominated submatrix coloring admits `σ ∈ S` with `q ≤ #(monoCols C true σ)`, then
every 2-coloring of `MatrixVertex t s` produces a monochromatic global hyperedge. -/
theorem exists_monochromatic_edge_shiftSetGlobalHypergraph {t q s : ℕ} [NeZero s] (ht : 1 ≤ t)
    {S : Finset (Fin t → ZMod s)}
    (hS : ∀ C : SubmatrixVertex t s → Bool, IsRedDominated C →
      ∃ σ ∈ S, q ≤ #(monoCols C true σ))
    (c : MatrixVertex t s → Bool) :
    ∃ e ∈ (shiftSetGlobalHypergraph t q s S).edges, ∃ b : Bool, ∀ v ∈ e, c v = b := by
  rcases exists_isConsistentlyDominatedBy_submatrix ht c with ⟨M, b, hMb⟩
  cases b
  · rcases hS _ (isRedDominated_flip_iff.mpr hMb) with ⟨σ, hσS, hq⟩
    rw [← monoCols_flip_false] at hq
    rcases exists_monochromatic_edge_shiftSetSubmatrixHypergraph hσS hq with ⟨f, hf, hmono⟩
    refine ⟨liftSubmatrixEdge M f, mem_edges_shiftSetGlobalHypergraph_iff.mpr ⟨M, f, hf, rfl⟩,
      false, fun v hv ↦ ?_⟩
    rcases mem_liftSubmatrixEdge_iff.mp hv with ⟨p, hp, rfl⟩; exact hmono p hp
  · rcases hS (restrictColoring M c) hMb with ⟨σ, hσS, hq⟩
    rcases exists_monochromatic_edge_shiftSetSubmatrixHypergraph hσS hq with ⟨f, hf, hmono⟩
    refine ⟨liftSubmatrixEdge M f, mem_edges_shiftSetGlobalHypergraph_iff.mpr ⟨M, f, hf, rfl⟩,
      true, fun v hv ↦ ?_⟩
    rcases mem_liftSubmatrixEdge_iff.mp hv with ⟨p, hp, rfl⟩; exact hmono p hp

/-- **Global non-2-colorability criterion.** If `1 ≤ t` and every red-dominated submatrix coloring
admits `σ ∈ S` with `q ≤ #(monoCols C true σ)`, then `shiftSetGlobalHypergraph t q s S` is not
2-colorable. -/
theorem not_isTwoColorable_shiftSetGlobalHypergraph {t q s : ℕ} [NeZero s] (ht : 1 ≤ t)
    {S : Finset (Fin t → ZMod s)}
    (hS : ∀ C : SubmatrixVertex t s → Bool, IsRedDominated C →
      ∃ σ ∈ S, q ≤ #(monoCols C true σ)) :
    ¬ (shiftSetGlobalHypergraph t q s S).toHypergraph.IsTwoColorable := by
  rw [Hypergraph.isTwoColorable_iff]
  rintro ⟨c, hc⟩
  rcases exists_monochromatic_edge_shiftSetGlobalHypergraph ht hS c with ⟨e, he, b, hb⟩
  have heSet : (e : Set (MatrixVertex t s)) ∈
      (shiftSetGlobalHypergraph t q s S).toHypergraph.edgeSet :=
    TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he
  rcases hc (e : Set (MatrixVertex t s)) heSet with ⟨u, hu, v, hv, huv⟩
  exact huv ((hb u hu).trans (hb v hv).symm)

/-- **Global failure of Property B.** Under the same hypothesis, `shiftSetGlobalHypergraph t q s S`
does not have Property B. -/
theorem not_hasPropertyB_shiftSetGlobalHypergraph {t q s : ℕ} [NeZero s] (ht : 1 ≤ t)
    {S : Finset (Fin t → ZMod s)}
    (hS : ∀ C : SubmatrixVertex t s → Bool, IsRedDominated C →
      ∃ σ ∈ S, q ≤ #(monoCols C true σ)) :
    ¬ (shiftSetGlobalHypergraph t q s S).toHypergraph.HasPropertyB := by
  rw [← isTwoColorable_toHypergraph_iff_hasPropertyB]
  exact not_isTwoColorable_shiftSetGlobalHypergraph ht hS

/-- Row-block 3-coloring assigning `0` to `[0, t - 1)`, `1` to `[t - 1, 2t - 2)`, and `2` to row
`2 * t - 2`. -/
def rowThreeColoring {t s : ℕ} (v : MatrixVertex t s) : Fin 3 :=
  if v.1.1 < t - 1 then 0 else if v.1.1 < 2 * t - 2 then 1 else 2

/-- Definitional unfolding of `rowThreeColoring`. -/
theorem rowThreeColoring_def {t s : ℕ} (v : MatrixVertex t s) :
    rowThreeColoring v =
      if v.1.1 < t - 1 then 0 else if v.1.1 < 2 * t - 2 then 1 else 2 := by rfl

private theorem add_le_orderEmb_val {t n : ℕ} (M : Fin t ↪o Fin n) {k : ℕ} (hk : k < t) :
    (M ⟨0, Nat.zero_lt_of_lt hk⟩).1 + k ≤ (M ⟨k, hk⟩).1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk0 : k < t := Nat.lt_of_succ_lt hk
    have hval : (M ⟨k, hk0⟩).1 + 1 ≤ (M ⟨k + 1, hk⟩).1 := M.strictMono (by simp [Fin.lt_def])
    have ih' := ih hk0; omega

/-- For `2 ≤ t` and any `M : RowSubmatrix t`, rows `M 0` and `M (t - 1)` receive distinct colors
under `rowThreeColoring`. -/
theorem rowThreeColoring_first_ne_last {t s : ℕ} (ht : 2 ≤ t) (M : RowSubmatrix t)
    (y₁ y₂ : ZMod s) :
    rowThreeColoring (M ⟨0, by omega⟩, y₁) ≠ rowThreeColoring (M ⟨t - 1, by omega⟩, y₂) := by
  have hstep := add_le_orderEmb_val M (k := t - 1) (by omega)
  have hbound : (M ⟨t - 1, by omega⟩).1 < 2 * t - 1 := (M ⟨t - 1, by omega⟩).2
  have hlt0last : (M ⟨0, by omega⟩).1 < (M ⟨t - 1, by omega⟩).1 :=
    M.strictMono (by simp [Fin.lt_def]; omega)
  simp only [rowThreeColoring]; split_ifs with h1 h2 h3 h4 h5 <;> omega

/-- **Global 3-colorability.** Whenever `2 ≤ t` and `1 ≤ q`, `rowThreeColoring` properly 3-colors
`(shiftSetGlobalHypergraph t q s S).toHypergraph`. -/
theorem isThreeColorable_shiftSetGlobalHypergraph {t q s : ℕ} [NeZero s] (ht : 2 ≤ t)
    (hq : 1 ≤ q) (S : Finset (Fin t → ZMod s)) :
    ∃ c : MatrixVertex t s → Fin 3,
      (shiftSetGlobalHypergraph t q s S).toHypergraph.IsProperColoring c := by
  refine ⟨rowThreeColoring, ?_⟩
  rw [Hypergraph.isProperColoring_def, (shiftSetGlobalHypergraph t q s S).toHypergraph_edgeSet]
  rintro _ ⟨e, he, rfl⟩
  rcases mem_edges_shiftSetGlobalHypergraph_iff.mp he with ⟨M, f, hf, rfl⟩
  rcases mem_edges_shiftSetSubmatrixHypergraph_iff.mp hf with ⟨σ, _, I, hIcard, rfl⟩
  rcases Finset.card_pos.mp (by omega : 0 < #I) with ⟨y, hy⟩
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨t - 1, by omega⟩
  have hp₀ : (i₀, y - σ i₀) ∈ submatrixEdge σ I := by simp [hy]
  have hp₁ : (i₁, y - σ i₁) ∈ submatrixEdge σ I := by simp [hy]
  exact ⟨(M i₀, y - σ i₀), Finset.mem_coe.mpr (mem_liftSubmatrixEdge_iff.mpr ⟨_, hp₀, rfl⟩),
    (M i₁, y - σ i₁), Finset.mem_coe.mpr (mem_liftSubmatrixEdge_iff.mpr ⟨_, hp₁, rfl⟩),
    rowThreeColoring_first_ne_last ht M (y - σ i₀) (y - σ i₁)⟩

end CyclicShiftsAndHypergraphs

section GoodAndEpsGoodShifts

/-- Shift sequence `σ : Fin r → ZMod s` is *good* for `C` if `s / 2 ^ r ≤ #(monoCols C true σ)`. -/
def IsGoodShift {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool)
    (σ : Fin r → ZMod s) : Prop := (s : ℝ) / (2 : ℝ) ^ r ≤ (#(monoCols C true σ) : ℝ)
/-- Definitional unfolding of `IsGoodShift`. -/
theorem isGoodShift_def {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool)
    (σ : Fin r → ZMod s) :
    IsGoodShift C σ = ((s : ℝ) / (2 : ℝ) ^ r ≤ (#(monoCols C true σ) : ℝ)) := by rfl
/-- Logical characterization of `IsGoodShift`. -/
@[grind =] theorem isGoodShift_iff {r s : ℕ} [NeZero s] {C : SubmatrixVertex r s → Bool}
    {σ : Fin r → ZMod s} :
    IsGoodShift C σ ↔ (s : ℝ) / (2 : ℝ) ^ r ≤ (#(monoCols C true σ) : ℝ) := by rfl
/-- Adding a constant shift `x` preserves `IsGoodShift`. -/
theorem IsGoodShift.add_const {r s : ℕ} [NeZero s] {C : SubmatrixVertex r s → Bool}
    {σ : Fin r → ZMod s} (h : IsGoodShift C σ) (x : ZMod s) :
    IsGoodShift C (fun i ↦ σ i + x) := by rw [isGoodShift_iff, card_monoCols_add_const]; exact h

/-- Finite set `𝒢(C)` of good shift sequences for `C`. -/
noncomputable def goodShifts {r s : ℕ} [NeZero s]
    (C : SubmatrixVertex r s → Bool) : Finset (Fin r → ZMod s) :=
  @Finset.filter (Fin r → ZMod s) (IsGoodShift C) (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `goodShifts`. -/
theorem goodShifts_def {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) :
    goodShifts C =
      @Finset.filter (Fin r → ZMod s) (IsGoodShift C) (Classical.decPred _) Finset.univ := by rfl
/-- Membership characterization for `goodShifts`. -/
@[simp, grind =] theorem mem_goodShifts_iff {r s : ℕ} [NeZero s] {C : SubmatrixVertex r s → Bool}
    {σ : Fin r → ZMod s} : σ ∈ goodShifts C ↔ IsGoodShift C σ := by
  simp [goodShifts, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Family `𝒢_M` of good-shift sets over all red-dominated colorings of `SubmatrixVertex t s`. -/
def goodShiftFamily (t s : ℕ) [NeZero s] : Set (Set (Fin t → ZMod s)) :=
  {G | ∃ C : SubmatrixVertex t s → Bool,
    IsRedDominated C ∧ G = (goodShifts C : Set (Fin t → ZMod s))}
/-- Definitional unfolding of `goodShiftFamily`. -/
theorem goodShiftFamily_def (t s : ℕ) [NeZero s] :
    goodShiftFamily t s =
      {G | ∃ C : SubmatrixVertex t s → Bool,
        IsRedDominated C ∧ G = (goodShifts C : Set (Fin t → ZMod s))} := by rfl
/-- Membership characterization for `goodShiftFamily`. -/
@[simp, grind =] theorem mem_goodShiftFamily_iff {t s : ℕ} [NeZero s]
    {G : Set (Fin t → ZMod s)} :
    G ∈ goodShiftFamily t s ↔
      ∃ C : SubmatrixVertex t s → Bool,
        IsRedDominated C ∧ G = (goodShifts C : Set (Fin t → ZMod s)) := by rfl

/-- Intended `ε`-good column threshold `s * (1 - ε) ^ (r - 1) / 2 ^ r` for `r` rows. -/
noncomputable def epsGoodThreshold (s : ℕ) (ε : ℝ) (r : ℕ) : ℝ :=
  (s : ℝ) * (1 - ε) ^ (r - 1) / (2 : ℝ) ^ r
/-- Definitional unfolding of `epsGoodThreshold`. -/
theorem epsGoodThreshold_def (s : ℕ) (ε : ℝ) (r : ℕ) :
    epsGoodThreshold s ε r = (s : ℝ) * (1 - ε) ^ (r - 1) / (2 : ℝ) ^ r := by rfl
/-- On a single row (`r = 1`), `epsGoodThreshold s ε 1 = s / 2`. -/
@[simp] theorem epsGoodThreshold_one (s : ℕ) (ε : ℝ) : epsGoodThreshold s ε 1 = (s : ℝ) / 2 := by
  simp [epsGoodThreshold]

/-- One-row recurrence `epsGoodThreshold s ε (r + 1) = ((1 - ε) / 2) * epsGoodThreshold s ε r` for
`1 ≤ r`. -/
theorem epsGoodThreshold_succ {s : ℕ} {ε : ℝ} {r : ℕ} (hr : 1 ≤ r) :
    epsGoodThreshold s ε (r + 1) = ((1 - ε) / 2) * epsGoodThreshold s ε r := by
  have hexp : r + 1 - 1 = (r - 1) + 1 := by omega
  simp only [epsGoodThreshold, hexp, pow_add, pow_one]
  ring

/-- Doubling identity for binary shift-tree merging when `1 ≤ r` and `[NeZero s]`. -/
theorem epsGoodThreshold_two_mul {s r : ℕ} [NeZero s] (hr : 1 ≤ r) (ε : ℝ) :
    epsGoodThreshold s ε (2 * r) =
      (1 - ε) * (epsGoodThreshold s ε r / (s : ℝ)) * epsGoodThreshold s ε r := by
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hexp : 2 * r - 1 = (r - 1) + (r - 1) + 1 := by omega
  have htwo : 2 * r = r + r := Nat.two_mul r
  simp only [epsGoodThreshold]
  rw [hexp, htwo, pow_add, pow_add, pow_one, pow_add]
  field_simp

/-- Shift sequence `σ : Fin r → ZMod s` is *`ε`-good* if
`epsGoodThreshold s ε r ≤ #(monoCols C true σ)`. -/
def IsEpsGoodShift {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (ε : ℝ)
    (σ : Fin r → ZMod s) : Prop := epsGoodThreshold s ε r ≤ (#(monoCols C true σ) : ℝ)
/-- Definitional unfolding of `IsEpsGoodShift`. -/
theorem isEpsGoodShift_def {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (ε : ℝ)
    (σ : Fin r → ZMod s) :
    IsEpsGoodShift C ε σ = (epsGoodThreshold s ε r ≤ (#(monoCols C true σ) : ℝ)) := by rfl
/-- Logical characterization of `IsEpsGoodShift`. -/
@[grind =] theorem isEpsGoodShift_iff {r s : ℕ} [NeZero s] {C : SubmatrixVertex r s → Bool}
    {ε : ℝ} {σ : Fin r → ZMod s} :
    IsEpsGoodShift C ε σ ↔ epsGoodThreshold s ε r ≤ (#(monoCols C true σ) : ℝ) := by rfl
/-- Adding a uniform shift `x` to every row shift preserves `IsEpsGoodShift`. -/
theorem IsEpsGoodShift.add_const {r s : ℕ} [NeZero s] {C : SubmatrixVertex r s → Bool} {ε : ℝ}
    {σ : Fin r → ZMod s} (h : IsEpsGoodShift C ε σ) (x : ZMod s) :
    IsEpsGoodShift C ε (fun i ↦ σ i + x) := by
  rw [isEpsGoodShift_iff, card_monoCols_add_const]; exact h
/-- `IsEpsGoodShift` is invariant under adding a uniform constant `x` to every row shift. -/
@[simp] theorem isEpsGoodShift_add_const_iff {r s : ℕ} [NeZero s] {C : SubmatrixVertex r s → Bool}
    {ε : ℝ} {σ : Fin r → ZMod s} (x : ZMod s) :
    IsEpsGoodShift C ε (fun i ↦ σ i + x) ↔ IsEpsGoodShift C ε σ := by simp [isEpsGoodShift_iff]

/-- Literal unadjusted `ε`-good column threshold `s * ((1 - ε) / 2) ^ r` for counterexample
verification. -/
noncomputable def literalEpsGoodThreshold (s : ℕ) (ε : ℝ) (r : ℕ) : ℝ :=
  (s : ℝ) * ((1 - ε) / 2) ^ r
/-- Definitional unfolding of `literalEpsGoodThreshold`. -/
theorem literalEpsGoodThreshold_def (s : ℕ) (ε : ℝ) (r : ℕ) :
    literalEpsGoodThreshold s ε r = (s : ℝ) * ((1 - ε) / 2) ^ r := by rfl
/-- Literal `ε`-good predicate `literalEpsGoodThreshold s ε r ≤ #(monoCols C true σ)`. -/
def IsLiteralEpsGoodShift {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (ε : ℝ)
    (σ : Fin r → ZMod s) : Prop := literalEpsGoodThreshold s ε r ≤ (#(monoCols C true σ) : ℝ)
/-- Definitional unfolding of `IsLiteralEpsGoodShift`. -/
theorem isLiteralEpsGoodShift_def {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (ε : ℝ)
    (σ : Fin r → ZMod s) :
    IsLiteralEpsGoodShift C ε σ =
      (literalEpsGoodThreshold s ε r ≤ (#(monoCols C true σ) : ℝ)) := by rfl
/-- Logical characterization of `IsLiteralEpsGoodShift`. -/
@[grind =] theorem isLiteralEpsGoodShift_iff {r s : ℕ} [NeZero s]
    {C : SubmatrixVertex r s → Bool} {ε : ℝ} {σ : Fin r → ZMod s} :
    IsLiteralEpsGoodShift C ε σ ↔
      literalEpsGoodThreshold s ε r ≤ (#(monoCols C true σ) : ℝ) := by rfl

/-- Finite set `𝒢^ε(C)` of `ε`-good shift sequences for `C`. -/
noncomputable def epsGoodShifts {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool)
    (ε : ℝ) : Finset (Fin r → ZMod s) :=
  @Finset.filter (Fin r → ZMod s) (IsEpsGoodShift C ε) (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `epsGoodShifts`. -/
theorem epsGoodShifts_def {r s : ℕ} [NeZero s] (C : SubmatrixVertex r s → Bool) (ε : ℝ) :
    epsGoodShifts C ε =
      @Finset.filter (Fin r → ZMod s) (IsEpsGoodShift C ε) (Classical.decPred _) Finset.univ := by
  rfl
/-- Membership characterization for `epsGoodShifts`. -/
@[simp, grind =] theorem mem_epsGoodShifts_iff {r s : ℕ} [NeZero s]
    {C : SubmatrixVertex r s → Bool} {ε : ℝ} {σ : Fin r → ZMod s} :
    σ ∈ epsGoodShifts C ε ↔ IsEpsGoodShift C ε σ := by
  simp [epsGoodShifts, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Family `𝒢^ε_M` of `ε`-good shift sets over all red-dominated colorings of
`SubmatrixVertex t s`. -/
def epsGoodShiftFamily (t s : ℕ) [NeZero s] (ε : ℝ) : Set (Set (Fin t → ZMod s)) :=
  {G | ∃ C : SubmatrixVertex t s → Bool,
    IsRedDominated C ∧ G = (epsGoodShifts C ε : Set (Fin t → ZMod s))}
/-- Definitional unfolding of `epsGoodShiftFamily`. -/
theorem epsGoodShiftFamily_def (t s : ℕ) [NeZero s] (ε : ℝ) :
    epsGoodShiftFamily t s ε =
      {G | ∃ C : SubmatrixVertex t s → Bool,
        IsRedDominated C ∧ G = (epsGoodShifts C ε : Set (Fin t → ZMod s))} := by rfl
/-- Membership characterization for `epsGoodShiftFamily`. -/
@[simp, grind =] theorem mem_epsGoodShiftFamily_iff {t s : ℕ} [NeZero s] {ε : ℝ}
    {G : Set (Fin t → ZMod s)} :
    G ∈ epsGoodShiftFamily t s ε ↔
      ∃ C : SubmatrixVertex t s → Bool,
        IsRedDominated C ∧ G = (epsGoodShifts C ε : Set (Fin t → ZMod s)) := by rfl

end GoodAndEpsGoodShifts

end Papers.arxiv_2102_11674

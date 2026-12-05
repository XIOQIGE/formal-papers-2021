module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renan Maneli Mezabarba, "Pointless proofs of the Menger and Rothberger games",
arXiv:2102.12901 (2021-02-25), https://arxiv.org/abs/2102.12901.
Original paper copyright (c) 2021 Renan Maneli Mezabarba, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Order.Lattice.PrimeLattice.Basic
public import PaperLib.Topology.Compactness.SelectionGames.Basic

/-!
# Core Definitions for Pointless Menger and Rothberger Games (`arXiv:2102.12901`)

Shared paper-specific definitions and basic API for Renan Maneli Mezabarba, *Pointless proofs of
the Menger and Rothberger games* (`lattices.tex`): tail sets,
monotone and strictly monotone nice lattice trees and their levels, pre-Pawlikowski and
Pawlikowski lattices, and Hurewicz lattices.

## Main declarations

- `Papers.arxiv_2102_12901.IsTailSet`, `isTailSet_def`, `isTailSet_iff`,
  `IsTailSet.isLUB`, `IsTailSet.exists_isGLB`, `IsTailSet.tailInfs_mem_supCovers`.
- `Papers.arxiv_2102_12901.IsNiceLatticeTree`, `isNiceLatticeTree_def`,
  `isNiceLatticeTree_iff`, `IsNiceLatticeTree.monotone`,
  `IsNiceLatticeTree.range_mem_supCovers`, `IsNiceLatticeTree.zero_snoc`.
- `Papers.arxiv_2102_12901.IsStrictNiceLatticeTree`, `isStrictNiceLatticeTree_def`,
  `isStrictNiceLatticeTree_iff`, `IsStrictNiceLatticeTree.strictMono`,
  `IsStrictNiceLatticeTree.range_mem_supCovers`, `IsStrictNiceLatticeTree.zero_snoc`,
  `IsStrictNiceLatticeTree.isNiceLatticeTree`.
- `Papers.arxiv_2102_12901.niceTreeLevel`, `niceTreeLevel_def`, `mem_niceTreeLevel_iff`,
  `niceTreeLevel_zero`, `niceTreeLevel_subset_succ`.
- `Papers.arxiv_2102_12901.IsPrePawlikowski`, `isPrePawlikowski_def`, `isPrePawlikowski_iff`,
  `isPrePawlikowski_of_boundedOrder`.
- `Papers.arxiv_2102_12901.IsPawlikowski`, `isPawlikowski_def`, `isPawlikowski_iff`,
  `isPawlikowski_of_boundedOrder`.
- `Papers.arxiv_2102_12901.IsHurewiczLattice`, `isHurewiczLattice_def`,
  `isHurewiczLattice_iff`.
-/

public section

namespace Papers.arxiv_2102_12901

open _root_.Order PaperLib PaperLib.Order

/-! ### Tail sets and nice lattice trees (Section 1) -/

section TailSetsAndNiceTrees

/-- A subset `A` of a poset `P` is a **tail set** with respect to `p : P` if `p` is the least
upper bound of `A`, every cofinite subset `B ⊆ A` admits a greatest lower bound, and `p` is the
least upper bound of those cofinite greatest lower bounds. -/
def IsTailSet {P : Type*} [PartialOrder P] (p : P) (A : Set P) : Prop :=
  IsLUB A p ∧ (∀ B ⊆ A, (A \ B).Finite → ∃ b : P, IsGLB B b) ∧
    IsLUB {b : P | ∃ B ⊆ A, (A \ B).Finite ∧ IsGLB B b} p

/-- Unfolding equation for `IsTailSet`. -/
theorem isTailSet_def {P : Type*} [PartialOrder P] (p : P) (A : Set P) :
    IsTailSet p A =
      (IsLUB A p ∧ (∀ B ⊆ A, (A \ B).Finite → ∃ b : P, IsGLB B b) ∧
        IsLUB {b : P | ∃ B ⊆ A, (A \ B).Finite ∧ IsGLB B b} p) := by rfl

/-- Characterization of `IsTailSet`. -/
@[simp, grind =]
theorem isTailSet_iff {P : Type*} [PartialOrder P] {p : P} {A : Set P} :
    IsTailSet p A ↔
      IsLUB A p ∧ (∀ B ⊆ A, (A \ B).Finite → ∃ b : P, IsGLB B b) ∧
        IsLUB {b : P | ∃ B ⊆ A, (A \ B).Finite ∧ IsGLB B b} p := by rfl

/-- A tail set with respect to `p` has `p` as its least upper bound. -/
theorem IsTailSet.isLUB {P : Type*} [PartialOrder P] {p : P} {A : Set P} (h : IsTailSet p A) :
    IsLUB A p := by exact h.1

/-- Every cofinite subset of a tail set admits a greatest lower bound. -/
theorem IsTailSet.exists_isGLB {P : Type*} [PartialOrder P] {p : P} {A : Set P}
    (h : IsTailSet p A) {B : Set P} (hBA : B ⊆ A) (hcof : (A \ B).Finite) :
    ∃ b : P, IsGLB B b := by exact h.2.1 B hBA hcof

/-- The set of greatest lower bounds of cofinite subsets of a tail set with respect to `p`
belongs to `Order.supCovers p`. -/
theorem IsTailSet.tailInfs_mem_supCovers {P : Type*} [PartialOrder P] {p : P} {A : Set P}
    (h : IsTailSet p A) :
    {b : P | ∃ B ⊆ A, (A \ B).Finite ∧ IsGLB B b} ∈ supCovers p := by
  exact mem_supCovers_iff.mpr h.2.2

/-- A tree of sequences `A : List ℕ → ℕ → P` in a lattice `P` is a **nice lattice tree** with
respect to `p : P` if each `A s` is monotone with range in `Order.supCovers p`, and every child
sequence `A (s ++ [m])` starts at `A s m`. -/
def IsNiceLatticeTree {P : Type*} [Lattice P] (p : P) (A : List ℕ → ℕ → P) : Prop :=
  (∀ s, Monotone (A s)) ∧ (∀ s, Set.range (A s) ∈ supCovers p) ∧ ∀ s m, A (s ++ [m]) 0 = A s m

/-- Unfolding equation for `IsNiceLatticeTree`. -/
theorem isNiceLatticeTree_def {P : Type*} [Lattice P] (p : P) (A : List ℕ → ℕ → P) :
    IsNiceLatticeTree p A =
      ((∀ s, Monotone (A s)) ∧ (∀ s, Set.range (A s) ∈ supCovers p) ∧
        ∀ s m, A (s ++ [m]) 0 = A s m) := by rfl

/-- Characterization of `IsNiceLatticeTree`. -/
@[simp, grind =]
theorem isNiceLatticeTree_iff {P : Type*} [Lattice P] {p : P} {A : List ℕ → ℕ → P} :
    IsNiceLatticeTree p A ↔
      (∀ s, Monotone (A s)) ∧ (∀ s, Set.range (A s) ∈ supCovers p) ∧
        ∀ s m, A (s ++ [m]) 0 = A s m := by rfl

/-- Every node sequence of a nice lattice tree is monotone. -/
theorem IsNiceLatticeTree.monotone {P : Type*} [Lattice P] {p : P} {A : List ℕ → ℕ → P}
    (h : IsNiceLatticeTree p A) (s : List ℕ) : Monotone (A s) := by exact h.1 s

/-- Every node sequence of a nice lattice tree has range in `Order.supCovers p`. -/
theorem IsNiceLatticeTree.range_mem_supCovers {P : Type*} [Lattice P] {p : P}
    {A : List ℕ → ℕ → P} (h : IsNiceLatticeTree p A) (s : List ℕ) :
    Set.range (A s) ∈ supCovers p := by exact h.2.1 s

/-- Every child sequence `A (s ++ [m])` of a nice lattice tree begins at `A s m`. -/
theorem IsNiceLatticeTree.zero_snoc {P : Type*} [Lattice P] {p : P} {A : List ℕ → ℕ → P}
    (h : IsNiceLatticeTree p A) (s : List ℕ) (m : ℕ) : A (s ++ [m]) 0 = A s m := by exact h.2.2 s m

/-- A tree of sequences `A : List ℕ → ℕ → P` in a lattice `P` is a **strict nice lattice tree**
with respect to `p : P` if each `A s` is strictly monotone with range in `Order.supCovers p`, and
every child sequence `A (s ++ [m])` starts at `A s m`. -/
def IsStrictNiceLatticeTree {P : Type*} [Lattice P] (p : P) (A : List ℕ → ℕ → P) : Prop :=
  (∀ s, StrictMono (A s)) ∧ (∀ s, Set.range (A s) ∈ supCovers p) ∧
    ∀ s m, A (s ++ [m]) 0 = A s m

/-- Unfolding equation for `IsStrictNiceLatticeTree`. -/
theorem isStrictNiceLatticeTree_def {P : Type*} [Lattice P] (p : P) (A : List ℕ → ℕ → P) :
    IsStrictNiceLatticeTree p A =
      ((∀ s, StrictMono (A s)) ∧ (∀ s, Set.range (A s) ∈ supCovers p) ∧
        ∀ s m, A (s ++ [m]) 0 = A s m) := by rfl

/-- Characterization of `IsStrictNiceLatticeTree`. -/
@[simp, grind =]
theorem isStrictNiceLatticeTree_iff {P : Type*} [Lattice P] {p : P} {A : List ℕ → ℕ → P} :
    IsStrictNiceLatticeTree p A ↔
      (∀ s, StrictMono (A s)) ∧ (∀ s, Set.range (A s) ∈ supCovers p) ∧
        ∀ s m, A (s ++ [m]) 0 = A s m := by rfl

/-- Every node sequence of a strict nice lattice tree is strictly monotone. -/
theorem IsStrictNiceLatticeTree.strictMono {P : Type*} [Lattice P] {p : P}
    {A : List ℕ → ℕ → P} (h : IsStrictNiceLatticeTree p A) (s : List ℕ) : StrictMono (A s) := by
  exact h.1 s

/-- Every node sequence of a strict nice lattice tree has range in `Order.supCovers p`. -/
theorem IsStrictNiceLatticeTree.range_mem_supCovers {P : Type*} [Lattice P] {p : P}
    {A : List ℕ → ℕ → P} (h : IsStrictNiceLatticeTree p A) (s : List ℕ) :
    Set.range (A s) ∈ supCovers p := by exact h.2.1 s

/-- Every child sequence `A (s ++ [m])` of a strict nice lattice tree begins at `A s m`. -/
theorem IsStrictNiceLatticeTree.zero_snoc {P : Type*} [Lattice P] {p : P} {A : List ℕ → ℕ → P}
    (h : IsStrictNiceLatticeTree p A) (s : List ℕ) (m : ℕ) :
    A (s ++ [m]) 0 = A s m := by exact h.2.2 s m

/-- Every strict nice lattice tree is a nice lattice tree. -/
theorem IsStrictNiceLatticeTree.isNiceLatticeTree {P : Type*} [Lattice P] {p : P}
    {A : List ℕ → ℕ → P} (h : IsStrictNiceLatticeTree p A) : IsNiceLatticeTree p A := by
  exact ⟨fun s ↦ (h.strictMono s).monotone, h.2.1, h.2.2⟩

/-- The `n`-th level of a lattice tree `A : List ℕ → ℕ → P`, namely the union of the ranges of
`A s` over all finite sequences `s : List ℕ` of length `n`. -/
def niceTreeLevel {P : Type*} (A : List ℕ → ℕ → P) (n : ℕ) : Set P :=
  ⋃ s : {l : List ℕ // l.length = n}, Set.range (A s.1)

/-- Unfolding equation for `niceTreeLevel`. -/
theorem niceTreeLevel_def {P : Type*} (A : List ℕ → ℕ → P) (n : ℕ) :
    niceTreeLevel A n = ⋃ s : {l : List ℕ // l.length = n}, Set.range (A s.1) := by rfl

/-- Membership characterization for `niceTreeLevel`. -/
@[simp, grind =]
theorem mem_niceTreeLevel_iff {P : Type*} {A : List ℕ → ℕ → P} {n : ℕ} {x : P} :
    x ∈ niceTreeLevel A n ↔ ∃ s : List ℕ, s.length = n ∧ ∃ m : ℕ, A s m = x := by
  simp only [niceTreeLevel_def, Set.mem_iUnion, Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨s, hs, m, h⟩ ↦ ⟨s, hs, m, h⟩, fun ⟨s, hs, m, h⟩ ↦ ⟨s, hs, m, h⟩⟩

/-- Level `0` of a lattice tree `A` is the range of its root sequence `A []`. -/
@[simp]
theorem niceTreeLevel_zero {P : Type*} (A : List ℕ → ℕ → P) :
    niceTreeLevel A 0 = Set.range (A []) := by
  ext x
  simp only [mem_niceTreeLevel_iff, List.length_eq_zero_iff, exists_eq_left, Set.mem_range]

/-- Whenever every child sequence starts at its parent value `A (s ++ [m]) 0 = A s m`, each tree
level embeds into the next. -/
theorem niceTreeLevel_subset_succ {P : Type*} {A : List ℕ → ℕ → P}
    (h0 : ∀ s m, A (s ++ [m]) 0 = A s m) (n : ℕ) :
    niceTreeLevel A n ⊆ niceTreeLevel A (n + 1) := by
  intro x hx
  obtain ⟨s, hs, m, rfl⟩ := mem_niceTreeLevel_iff.mp hx
  exact mem_niceTreeLevel_iff.mpr ⟨s ++ [m], by simp [hs], 0, h0 s m⟩

end TailSetsAndNiceTrees

/-! ### Pre-Pawlikowski and Pawlikowski lattices (Section 2) -/

section PrePawlikowskiAndPawlikowski

/-- A lattice `P` is **pre-Pawlikowski** if it is bounded (admits bottom and top elements) and has
enough meet-primes (`Order.HasEnoughInfPrimes P`). -/
def IsPrePawlikowski (P : Type*) [Lattice P] : Prop :=
  (∃ b t : P, ∀ x : P, b ≤ x ∧ x ≤ t) ∧ HasEnoughInfPrimes P

/-- Unfolding equation for `IsPrePawlikowski`. -/
theorem isPrePawlikowski_def (P : Type*) [Lattice P] :
    IsPrePawlikowski P = ((∃ b t : P, ∀ x : P, b ≤ x ∧ x ≤ t) ∧ HasEnoughInfPrimes P) := by rfl

/-- Characterization of `IsPrePawlikowski`. -/
@[simp, grind =]
theorem isPrePawlikowski_iff {P : Type*} [Lattice P] :
    IsPrePawlikowski P ↔ (∃ b t : P, ∀ x : P, b ≤ x ∧ x ≤ t) ∧ HasEnoughInfPrimes P := by rfl

/-- Every bounded lattice with enough meet-primes is pre-Pawlikowski. -/
theorem isPrePawlikowski_of_boundedOrder {P : Type*} [Lattice P] [BoundedOrder P]
    [HasEnoughInfPrimes P] : IsPrePawlikowski P := by
  exact ⟨⟨⊥, ⊤, fun _ ↦ ⟨bot_le, le_top⟩⟩, inferInstance⟩

/-- A lattice `P` is **Pawlikowski** if it is pre-Pawlikowski and sup-meet distributive
(`Order.IsSupMeetDistrib P`). -/
def IsPawlikowski (P : Type*) [Lattice P] : Prop :=
  IsPrePawlikowski P ∧ IsSupMeetDistrib P

/-- Unfolding equation for `IsPawlikowski`. -/
theorem isPawlikowski_def (P : Type*) [Lattice P] :
    IsPawlikowski P = (IsPrePawlikowski P ∧ IsSupMeetDistrib P) := by rfl

/-- Characterization of `IsPawlikowski`. -/
@[simp, grind =]
theorem isPawlikowski_iff {P : Type*} [Lattice P] :
    IsPawlikowski P ↔ IsPrePawlikowski P ∧ IsSupMeetDistrib P := by rfl

/-- Every bounded lattice with enough meet-primes and sup-meet distributivity is Pawlikowski. -/
theorem isPawlikowski_of_boundedOrder {P : Type*} [Lattice P] [BoundedOrder P]
    [HasEnoughInfPrimes P] [IsSupMeetDistrib P] : IsPawlikowski P := by
  exact ⟨isPrePawlikowski_of_boundedOrder, inferInstance⟩

end PrePawlikowskiAndPawlikowski

/-! ### Hurewicz lattices (Section 3) -/

section HurewiczLattice

/-- A bounded lattice `P` is a **Hurewicz lattice** if for every sequence `(A n)` in
`Order.supCovers ⊤`, there exist finite subsets `F n ⊆ A n` whose join sequence lies in
`Order.supCovers ⊤` and escapes every meet-prime element `p` at all but finitely many indices. -/
def IsHurewiczLattice (P : Type*) [Lattice P] [BoundedOrder P] : Prop :=
  ∀ A : ℕ → Set P, (∀ n, A n ∈ supCovers (⊤ : P)) →
    ∃ F : ℕ → Finset P, (∀ n, (F n : Set P) ⊆ A n) ∧
      Set.range (fun n ↦ (F n).sup id) ∈ supCovers (⊤ : P) ∧
      ∀ p : P, InfPrime p → ({n : ℕ | ¬ (F n).sup id ≤ p}ᶜ).Finite

/-- Unfolding equation for `IsHurewiczLattice`. -/
theorem isHurewiczLattice_def (P : Type*) [Lattice P] [BoundedOrder P] :
    IsHurewiczLattice P =
      (∀ A : ℕ → Set P, (∀ n, A n ∈ supCovers (⊤ : P)) →
        ∃ F : ℕ → Finset P, (∀ n, (F n : Set P) ⊆ A n) ∧
          Set.range (fun n ↦ (F n).sup id) ∈ supCovers (⊤ : P) ∧
          ∀ p : P, InfPrime p → ({n : ℕ | ¬ (F n).sup id ≤ p}ᶜ).Finite) := by rfl

/-- Characterization of `IsHurewiczLattice`. -/
@[simp, grind =]
theorem isHurewiczLattice_iff {P : Type*} [Lattice P] [BoundedOrder P] :
    IsHurewiczLattice P ↔
      ∀ A : ℕ → Set P, (∀ n, A n ∈ supCovers (⊤ : P)) →
        ∃ F : ℕ → Finset P, (∀ n, (F n : Set P) ⊆ A n) ∧
          Set.range (fun n ↦ (F n).sup id) ∈ supCovers (⊤ : P) ∧
          ∀ p : P, InfPrime p → ({n : ℕ | ¬ (F n).sup id ≤ p}ᶜ).Finite := by rfl

end HurewiczLattice

end Papers.arxiv_2102_12901

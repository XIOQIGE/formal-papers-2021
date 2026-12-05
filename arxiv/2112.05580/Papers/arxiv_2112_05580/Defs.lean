module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Tolerances on
   posets", arXiv:2112.05580, https://arxiv.org/abs/2112.05580. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Directed
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Lattice.Congruence
public import Mathlib.Order.Minimal
public import Mathlib.Order.RelClasses
import Mathlib.Data.Fintype.Card
import Mathlib.Order.WellFounded
import Mathlib.Order.Zorn

/-!
# Tolerances, Congruences, and Blocks on Posets and Lattices

This module formalizes the foundational definitions and structural theorems for tolerances,
congruences, and tolerance blocks on partially ordered sets and lattices from Ivan Chajda and
Helmut Länger, *Tolerances on posets* (`arXiv:2112.05580`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_05580.diagRel`, `isRelRefl`, `isRelSymm`, `isRelTrans`: diagonal relation
  and reflexivity, symmetry, and transitivity predicates for binary relations represented as sets
  of ordered pairs `Set (P × P)`.
- `Papers.arxiv_2112_05580.isBlock`, `blocks`: maximal `T`-related subsets $B \subseteq P$
  satisfying $B^2 \subseteq T$, together with Zorn-lemma block existence (`exists_block_superset`),
  the covering identity $T = \bigcup_{B \in P/T} B^2$ (`sUnion_blocks_prod_eq`), and partition
  characterizations for equivalence relations.
- `Papers.arxiv_2112_05580.isLatticeTolerance`, `isLatticeCongruence`,
  `isLatticeCongruence_iff_transitive_tolerance`, `latticeConOfIsLatticeCongruence`,
  `relOfLatticeCon`: tolerances and congruences on lattices and their equivalence with Mathlib's
  `LatticeCon`.
- `Papers.arxiv_2112_05580.posetToleranceConds`, `isTolerance`, `tol`, `isTrivialTolerance`,
  `isNontrivialTolerance`, `isCongruence`, `con`: tolerances and congruences on posets and the
  equivalence `isTolerance_iff_isLatticeTolerance` on lattices.
- `Papers.arxiv_2112_05580.isBiDirected`, `icc_prod_subset_of_mem`,
  `block_eq_icc_of_isLeast_isGreatest`, `block_isBiDirected_and_ordConnected`,
  `block_eq_icc_of_wellFounded`, `block_eq_icc_of_finite`: interval closure, directedness and
  order-convexity of blocks of non-trivial tolerances, and closed-interval structure under
  ascending and descending chain conditions.
- `Papers.arxiv_2112_05580.isComplementedPoset`, `isRelativelyComplemented`,
  `isAmbientRelativelyComplemented`, `tol_eq_con_of_isAmbientRelativelyComplemented`,
  `tol_eq_con_of_lattice_isRelativelyComplemented`: complemented and relatively complemented
  posets and equality of tolerances and congruences under ambient relative complementation.

## Source correspondence

- Lines 70–75: `isLatticeTolerance`, `isLatticeCongruence`,
  `isLatticeCongruence_iff_transitive_tolerance`.
- Lines 82, 91–101: `posetToleranceConds`, `isTolerance`, `tol`, `diagRel`, `isTrivialTolerance`,
  `isNontrivialTolerance`, `isBlock`, `blocks`, `sUnion_blocks_prod_eq`, `isCongruence`, `con`,
  `isTolerance_iff_isLatticeTolerance`.
- Lines 102–103: `isBiDirected`, `isComplementedPoset`, `isRelativelyComplemented`.
- Proposition 1 (lines 106–125): `icc_prod_subset_of_mem`,
  `block_eq_icc_of_isLeast_isGreatest`.
- Theorem 2 (lines 129–135): `block_isBiDirected_and_ordConnected`,
  `block_isBiDirected`, `block_ordConnected`.
- Corollary 3 (lines 137–141): `block_eq_icc_of_wellFounded`, `block_eq_icc_of_finite`.
- Theorem 11 (lines 327–338): `isAmbientRelativelyComplemented`,
  `tol_eq_con_of_isAmbientRelativelyComplemented`,
  `tol_eq_con_of_lattice_isRelativelyComplemented`.

## Formalization Notes

In lines 102–103 of `arXiv:2112.05580`, relative complementation of a poset $\mathbf{P}$ is defined
intrinsically on each closed interval subposet $([x, y], \leq)$ (`isRelativelyComplemented`),
whereas the proof of Theorem 11 (lines 332–336) uses the existence of ambient joins $b \vee f = e$
and ambient meets $f \wedge b = d$ in $\mathbf{P}$ (`isAmbientRelativelyComplemented`). On lattices
the two notions coincide (`isAmbientRelativelyComplemented_of_lattice`), while on general posets
Theorem 11 holds under `isAmbientRelativelyComplemented`
(`tol_eq_con_of_isAmbientRelativelyComplemented`); see `README.md#formalization-notes` and
`ExamplesBasic.lean` for a finite counterexample under intrinsic subposet relative complementation.
-/

public section

namespace Papers.arxiv_2112_05580

/-! ### Binary Relations, Diagonal Relation, and Blocks -/

section Relations

variable {P : Type*}

variable (P) in
/-- The diagonal binary relation $\bigcup_{x \in P} \{x\}^2 = \{(x, y) \in P^2 \mid x = y\}$
as a set of ordered pairs on `P`. -/
def diagRel : Set (P × P) :=
  {p | p.1 = p.2}

variable (P) in
theorem diagRel_def : diagRel P = {p | p.1 = p.2} := by
  rfl

@[simp]
theorem mem_diagRel_iff {x y : P} : (x, y) ∈ diagRel P ↔ x = y := by
  rfl

theorem mem_diagRel_prod_iff {p : P × P} : p ∈ diagRel P ↔ p.1 = p.2 := by
  rfl

variable (P) in
/-- The diagonal relation equals the indexed union $\bigcup_{x \in P} \{x\} \times \{x\}$. -/
theorem diagRel_eq_iUnion_singleton_prod :
    diagRel P = ⋃ x : P, ({x} : Set P) ×ˢ ({x} : Set P) := by
  ext ⟨x, y⟩
  simp [eq_comm]

theorem diagRel_eq_univ_of_subsingleton [Subsingleton P] :
    diagRel P = (Set.univ : Set (P × P)) := by
  ext ⟨x, y⟩
  simp [Subsingleton.elim x y]

/-- A relation `T` on `P` is a trivial tolerance candidate if it equals either `diagRel P` or
`Set.univ`. -/
def isTrivialTolerance (T : Set (P × P)) : Prop :=
  T = diagRel P ∨ T = Set.univ

theorem isTrivialTolerance_def {T : Set (P × P)} :
    isTrivialTolerance T ↔ T = diagRel P ∨ T = Set.univ := by
  rfl

/-- A binary relation `T : Set (P × P)` is reflexive if `(x, x) ∈ T` for every `x : P`. -/
def isRelRefl (T : Set (P × P)) : Prop :=
  ∀ x : P, (x, x) ∈ T

theorem isRelRefl_def {T : Set (P × P)} : isRelRefl T ↔ ∀ x : P, (x, x) ∈ T := by
  rfl

@[simp]
theorem isRelRefl_diagRel : isRelRefl (diagRel P) :=
  fun _ ↦ mem_diagRel_iff.mpr rfl

@[simp]
theorem isRelRefl_univ : isRelRefl (Set.univ : Set (P × P)) :=
  fun _ ↦ trivial

theorem diagRel_subset_of_isRelRefl {T : Set (P × P)} (h : isRelRefl T) : diagRel P ⊆ T := by
  rintro ⟨x, y⟩ hxy
  rw [mem_diagRel_iff] at hxy
  exact hxy ▸ h x

/-- A binary relation `T : Set (P × P)` is symmetric if `(x, y) ∈ T` implies `(y, x) ∈ T`. -/
def isRelSymm (T : Set (P × P)) : Prop :=
  ∀ ⦃x y : P⦄, (x, y) ∈ T → (y, x) ∈ T

theorem isRelSymm_def {T : Set (P × P)} :
    isRelSymm T ↔ ∀ ⦃x y : P⦄, (x, y) ∈ T → (y, x) ∈ T := by
  rfl

theorem isRelSymm_comm {T : Set (P × P)} (h : isRelSymm T) {x y : P} :
    (x, y) ∈ T ↔ (y, x) ∈ T :=
  ⟨fun hxy ↦ h hxy, fun hyx ↦ h hyx⟩

@[simp]
theorem isRelSymm_diagRel : isRelSymm (diagRel P) := by
  intro x y h
  rw [mem_diagRel_iff] at h ⊢
  exact h.symm

@[simp]
theorem isRelSymm_univ : isRelSymm (Set.univ : Set (P × P)) :=
  fun _ _ _ ↦ trivial

/-- A binary relation `T : Set (P × P)` is transitive if `(x, y) ∈ T` and `(y, z) ∈ T` imply
`(x, z) ∈ T`. -/
def isRelTrans (T : Set (P × P)) : Prop :=
  ∀ ⦃x y z : P⦄, (x, y) ∈ T → (y, z) ∈ T → (x, z) ∈ T

theorem isRelTrans_def {T : Set (P × P)} :
    isRelTrans T ↔ ∀ ⦃x y z : P⦄, (x, y) ∈ T → (y, z) ∈ T → (x, z) ∈ T := by
  rfl

@[simp]
theorem isRelTrans_diagRel : isRelTrans (diagRel P) := by
  intro x y z hxy hyz
  rw [mem_diagRel_iff] at hxy hyz ⊢
  exact hxy.trans hyz

@[simp]
theorem isRelTrans_univ : isRelTrans (Set.univ : Set (P × P)) :=
  fun _ _ _ _ _ ↦ trivial

theorem nonempty_of_ne_univ {T : Set (P × P)} (hne : T ≠ Set.univ) : Nonempty P := by
  by_contra h
  rw [not_nonempty_iff] at h
  apply hne
  ext ⟨x, _⟩
  exact IsEmpty.elim h x

/-- A subset `B : Set P` is a block of a binary relation `T : Set (P × P)` if `B` is maximal
with respect to inclusion among subsets `C` satisfying `C ×ˢ C ⊆ T`. -/
def isBlock (T : Set (P × P)) (B : Set P) : Prop :=
  Maximal (fun C : Set P ↦ C ×ˢ C ⊆ T) B

variable (P) in
/-- The set $P / T$ of all blocks of a binary relation `T : Set (P × P)`. -/
def blocks (T : Set (P × P)) : Set (Set P) :=
  {B | isBlock T B}

theorem isBlock_def {T : Set (P × P)} {B : Set P} :
    isBlock T B ↔ Maximal (fun C : Set P ↦ C ×ˢ C ⊆ T) B := by
  rfl

variable (P) in
theorem blocks_def (T : Set (P × P)) : blocks P T = {B | isBlock T B} := by
  rfl

@[simp]
theorem mem_blocks_iff {T : Set (P × P)} {B : Set P} : B ∈ blocks P T ↔ isBlock T B := by
  rfl

theorem isBlock_iff {T : Set (P × P)} {B : Set P} :
    isBlock T B ↔ B ×ˢ B ⊆ T ∧ ∀ ⦃C : Set P⦄, C ×ˢ C ⊆ T → B ⊆ C → C = B := by
  rw [isBlock_def, maximal_subset_iff]
  exact and_congr_right' (forall₃_congr fun _ _ _ ↦ eq_comm)

theorem isBlock_prod_subset {T : Set (P × P)} {B : Set P} (hB : isBlock T B) : B ×ˢ B ⊆ T :=
  hB.prop

theorem pair_mem_of_isBlock {T : Set (P × P)} {B : Set P} (hB : isBlock T B) {x y : P}
    (hx : x ∈ B) (hy : y ∈ B) : (x, y) ∈ T :=
  hB.prop ⟨hx, hy⟩

theorem eq_of_isBlock_of_subset {T : Set (P × P)} {B C : Set P} (hB : isBlock T B)
    (hC : C ×ˢ C ⊆ T) (hBC : B ⊆ C) : C = B :=
  (hB.eq_of_subset hC hBC).symm

theorem eq_of_mem_blocks_of_subset {T : Set (P × P)} {B₁ B₂ : Set P} (hB₁ : B₁ ∈ blocks P T)
    (hB₂ : B₂ ∈ blocks P T) (hsub : B₁ ⊆ B₂) : B₁ = B₂ := by
  rw [mem_blocks_iff] at hB₁ hB₂
  exact hB₁.eq_of_subset hB₂.prop hsub

/-- An element `x : P` with `(x, x) ∈ T` that is `T`-related in both directions to every element
of a block `B` belongs to `B`. -/
theorem mem_of_isBlock_of_forall_mem {T : Set (P × P)} {B : Set P} (hB : isBlock T B) {x : P}
    (hxx : (x, x) ∈ T) (hxB : ∀ y ∈ B, (x, y) ∈ T ∧ (y, x) ∈ T) : x ∈ B := by
  refine hB.mem_of_prop_insert ?_
  rintro ⟨a, b⟩ hab
  rw [Set.mem_prod] at hab
  dsimp only at hab
  rcases Set.mem_insert_iff.mp hab.1 with rfl | haB <;>
    rcases Set.mem_insert_iff.mp hab.2 with rfl | hbB
  · exact hxx
  · exact (hxB b hbB).1
  · exact (hxB a haB).2
  · exact hB.prop ⟨haB, hbB⟩

/-- For a reflexive and symmetric relation `T`, a subset `B` is a block of `T` if and only if
`B ×ˢ B ⊆ T` and every element outside `B` fails to be `T`-related to some element of `B`. -/
theorem isBlock_iff_forall_notMem {T : Set (P × P)} (hRefl : isRelRefl T) (hSymm : isRelSymm T)
    {B : Set P} :
    isBlock T B ↔ B ×ˢ B ⊆ T ∧ ∀ x ∉ B, ∃ y ∈ B, (x, y) ∉ T := by
  refine ⟨fun hB ↦ ⟨hB.prop, fun x hxB ↦ ?_⟩, fun ⟨hBT, hmax⟩ ↦ isBlock_iff.mpr ⟨hBT, ?_⟩⟩
  · by_contra! hall
    exact hxB (mem_of_isBlock_of_forall_mem hB (hRefl x)
      (fun y hy ↦ ⟨hall y hy, hSymm (hall y hy)⟩))
  · intro C hCT hBC
    refine Set.Subset.antisymm (fun x hxC ↦ ?_) hBC
    by_contra hxB
    obtain ⟨y, hyB, hxy⟩ := hmax x hxB
    exact hxy (hCT ⟨hxC, hBC hyB⟩)

/-- Every subset `A : Set P` satisfying `A ×ˢ A ⊆ T` is contained in a block of `T`. -/
theorem exists_block_superset {T : Set (P × P)} {A : Set P} (hA : A ×ˢ A ⊆ T) :
    ∃ B ∈ blocks P T, A ⊆ B := by
  obtain ⟨B, hAB, hB⟩ :=
    zorn_subset_nonempty {C : Set P | C ×ˢ C ⊆ T}
      (fun c hcS hchain _ ↦
        ⟨⋃₀ c, by
          rintro ⟨x, y⟩ ⟨⟨Cx, hCxc, hx⟩, ⟨Cy, hCyc, hy⟩⟩
          obtain rfl | hne := eq_or_ne Cx Cy
          · exact hcS hCxc ⟨hx, hy⟩
          · rcases hchain hCxc hCyc hne with hsub | hsub
            · exact hcS hCyc ⟨hsub hx, hy⟩
            · exact hcS hCxc ⟨hx, hsub hy⟩,
          fun s hs ↦ Set.subset_sUnion_of_mem hs⟩)
      A hA
  exact ⟨B, mem_blocks_iff.mpr hB, hAB⟩

/-- For a reflexive relation `T`, every element of `P` belongs to at least one block of `T`. -/
theorem exists_block_mem_of_refl {T : Set (P × P)} (hRefl : isRelRefl T) (x : P) :
    ∃ B ∈ blocks P T, x ∈ B := by
  have hx : ({x} : Set P) ×ˢ ({x} : Set P) ⊆ T := by
    rintro ⟨a, b⟩ hab
    rw [Set.singleton_prod_singleton, Set.mem_singleton_iff, Prod.mk.injEq] at hab
    rw [hab.1, hab.2]
    exact hRefl x
  obtain ⟨B, hB, hxB⟩ := exists_block_superset hx
  exact ⟨B, hB, hxB rfl⟩

/-- For a reflexive and symmetric relation `T`, every related pair `(x, y) ∈ T` is jointly
contained in some block `B ∈ blocks P T`. -/
theorem exists_block_pair_of_mem {T : Set (P × P)} (hRefl : isRelRefl T) (hSymm : isRelSymm T)
    {x y : P} (hxy : (x, y) ∈ T) : ∃ B ∈ blocks P T, x ∈ B ∧ y ∈ B := by
  have hpair : ({x, y} : Set P) ×ˢ ({x, y} : Set P) ⊆ T := by
    rintro ⟨a, b⟩ hab
    rw [Set.mem_prod] at hab
    dsimp only at hab
    rcases Set.mem_insert_iff.mp hab.1 with ha_eq | ha_eq <;>
      rcases Set.mem_insert_iff.mp hab.2 with hb_eq | hb_eq
    · rw [ha_eq, hb_eq]
      exact hRefl x
    · rw [ha_eq, Set.mem_singleton_iff.mp hb_eq]
      exact hxy
    · rw [Set.mem_singleton_iff.mp ha_eq, hb_eq]
      exact hSymm hxy
    · rw [Set.mem_singleton_iff.mp ha_eq, Set.mem_singleton_iff.mp hb_eq]
      exact hRefl y
  obtain ⟨B, hB, hsub⟩ := exists_block_superset hpair
  exact ⟨B, hB, hsub (Or.inl rfl), hsub (Or.inr rfl)⟩

/-- Any reflexive and symmetric binary relation `T` is the union of the Cartesian squares of its
blocks: $T = \bigcup_{B \in P/T} B^2$. -/
theorem sUnion_blocks_prod_eq {T : Set (P × P)} (hRefl : isRelRefl T) (hSymm : isRelSymm T) :
    (⋃ B ∈ blocks P T, B ×ˢ B) = T := by
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, mem_blocks_iff, Set.mem_prod]
  refine ⟨?_, fun hxy ↦ ?_⟩
  · rintro ⟨B, hB, hx, hy⟩
    exact hB.prop ⟨hx, hy⟩
  · obtain ⟨B, hB, hx, hy⟩ := exists_block_pair_of_mem hRefl hSymm hxy
    exact ⟨B, mem_blocks_iff.mp hB, hx, hy⟩

/-- For a reflexive relation `T`, the union of all blocks of `T` covers `P`. -/
theorem sUnion_blocks_eq_univ {T : Set (P × P)} (hRefl : isRelRefl T) :
    ⋃₀ blocks P T = Set.univ := by
  ext x
  simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
  exact exists_block_mem_of_refl hRefl x

/-- On a nonempty carrier `P`, every block of a reflexive relation `T` is nonempty. -/
theorem block_nonempty_of_nonempty [Nonempty P] {T : Set (P × P)} (hRefl : isRelRefl T)
    {B : Set P} (hB : B ∈ blocks P T) : B.Nonempty := by
  rw [mem_blocks_iff] at hB
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  obtain ⟨x⟩ := ‹Nonempty P›
  have hx : ({x} : Set P) ×ˢ ({x} : Set P) ⊆ T := by
    rintro ⟨a, b⟩ hab
    rw [Set.singleton_prod_singleton, Set.mem_singleton_iff, Prod.mk.injEq] at hab
    rw [hab.1, hab.2]
    exact hRefl x
  have heq : ({x} : Set P) = B :=
    eq_of_isBlock_of_subset hB hx (hEmpty ▸ Set.empty_subset _)
  rw [hEmpty] at heq
  exact Set.singleton_ne_empty x heq

/-- On an empty carrier `P`, the empty set is the unique block of any relation `T`. -/
theorem blocks_eq_singleton_empty_of_isEmpty [IsEmpty P] (T : Set (P × P)) :
    blocks P T = {∅} := by
  ext B
  simp only [mem_blocks_iff, isBlock_iff, Set.mem_singleton_iff]
  have hB : B = ∅ := Set.eq_empty_of_isEmpty B
  subst hB
  simp only [Set.empty_subset, Set.eq_empty_of_isEmpty, imp_self, implies_true, and_self]

/-- The universal relation $P^2$ has `Set.univ` as its unique block. -/
@[simp]
theorem blocks_univ : blocks P (Set.univ : Set (P × P)) = {Set.univ} := by
  ext B
  simp only [mem_blocks_iff, isBlock_iff, Set.subset_univ, true_and, Set.mem_singleton_iff]
  exact ⟨fun h ↦ (h trivial (Set.subset_univ B)).symm,
    fun h C _ hBC ↦ Set.Subset.antisymm (h ▸ Set.subset_univ C) hBC⟩

@[simp]
theorem isBlock_singleton_diagRel (x : P) : isBlock (diagRel P) ({x} : Set P) := by
  rw [isBlock_iff]
  refine ⟨?_, fun C hC hxC ↦ Set.Subset.antisymm (fun y hyC ↦ ?_) hxC⟩
  · rintro ⟨a, b⟩ hab
    rw [Set.singleton_prod_singleton, Set.mem_singleton_iff, Prod.mk.injEq] at hab
    rw [hab.1, hab.2]
    exact mem_diagRel_iff.mpr rfl
  · have hyx : (y, x) ∈ diagRel P := hC ⟨hyC, hxC rfl⟩
    exact mem_diagRel_iff.mp hyx

theorem singleton_mem_blocks_diagRel (x : P) : ({x} : Set P) ∈ blocks P (diagRel P) :=
  mem_blocks_iff.mpr (isBlock_singleton_diagRel x)

/-- On a nonempty carrier `P`, the blocks of the diagonal relation are precisely the singletons
`{x}` for `x : P`. -/
theorem blocks_diagRel [Nonempty P] :
    blocks P (diagRel P) = Set.range (fun x : P ↦ ({x} : Set P)) := by
  ext B
  simp only [mem_blocks_iff, Set.mem_range]
  refine ⟨fun hB ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := block_nonempty_of_nonempty isRelRefl_diagRel (mem_blocks_iff.mpr hB)
    refine ⟨x, (Set.Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr hx)).symm⟩
    exact mem_diagRel_iff.mp (hB.prop ⟨hy, hx⟩)
  · rintro ⟨x, rfl⟩
    exact isBlock_singleton_diagRel x

/-- For an equivalence relation `T`, every equivalence class `{y | (x, y) ∈ T}` is a block of
`T`. -/
theorem equivClass_mem_blocks {T : Set (P × P)} (hRefl : isRelRefl T) (hSymm : isRelSymm T)
    (hTrans : isRelTrans T) (x : P) : {y : P | (x, y) ∈ T} ∈ blocks P T := by
  rw [mem_blocks_iff, isBlock_iff]
  refine ⟨?_, fun C hC hsub ↦ Set.Subset.antisymm (fun z hzC ↦ ?_) hsub⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact hTrans (hSymm ha) hb
  · exact hC ⟨hsub (hRefl x), hzC⟩

/-- If `T` is symmetric and transitive and `x` belongs to a block `B` of `T`, then `B` equals the
equivalence class `{y | (x, y) ∈ T}`. -/
theorem eq_equivClass_of_mem_blocks {T : Set (P × P)} (hSymm : isRelSymm T) (hTrans : isRelTrans T)
    {B : Set P} (hB : B ∈ blocks P T) {x : P} (hx : x ∈ B) :
    B = {y : P | (x, y) ∈ T} := by
  rw [mem_blocks_iff] at hB
  have hE : ({y : P | (x, y) ∈ T} ×ˢ {y : P | (x, y) ∈ T}) ⊆ T := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact hTrans (hSymm ha) hb
  have hBE : B ⊆ {y : P | (x, y) ∈ T} := fun y hy ↦ hB.prop ⟨hx, hy⟩
  exact hB.eq_of_subset hE hBE

/-- On a nonempty carrier `P`, the blocks of an equivalence relation `T` are precisely its
equivalence classes. -/
theorem blocks_eq_range_equivClass [Nonempty P] {T : Set (P × P)} (hRefl : isRelRefl T)
    (hSymm : isRelSymm T) (hTrans : isRelTrans T) :
    blocks P T = Set.range (fun x : P ↦ {y : P | (x, y) ∈ T}) := by
  ext B
  simp only [Set.mem_range]
  refine ⟨fun hB ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := block_nonempty_of_nonempty hRefl hB
    exact ⟨x, (eq_equivClass_of_mem_blocks hSymm hTrans hB hx).symm⟩
  · rintro ⟨x, rfl⟩
    exact equivClass_mem_blocks hRefl hSymm hTrans x

/-- Overlapping blocks of a symmetric and transitive relation coincide. -/
theorem eq_of_mem_blocks_of_not_disjoint {T : Set (P × P)} (hSymm : isRelSymm T)
    (hTrans : isRelTrans T) {B₁ B₂ : Set P} (hB₁ : B₁ ∈ blocks P T) (hB₂ : B₂ ∈ blocks P T)
    (hnd : ¬ Disjoint B₁ B₂) : B₁ = B₂ := by
  obtain ⟨x, hx₁, hx₂⟩ := Set.not_disjoint_iff.mp hnd
  rw [eq_equivClass_of_mem_blocks hSymm hTrans hB₁ hx₁,
    eq_equivClass_of_mem_blocks hSymm hTrans hB₂ hx₂]

/-- For an equivalence relation `T`, every element `x : P` belongs to a unique block of `T`. -/
theorem existsUnique_block_of_equiv {T : Set (P × P)} (hRefl : isRelRefl T) (hSymm : isRelSymm T)
    (hTrans : isRelTrans T) (x : P) : ∃! B : Set P, B ∈ blocks P T ∧ x ∈ B := by
  refine ⟨{y : P | (x, y) ∈ T}, ⟨equivClass_mem_blocks hRefl hSymm hTrans x, hRefl x⟩, ?_⟩
  rintro B ⟨hB, hxB⟩
  exact eq_equivClass_of_mem_blocks hSymm hTrans hB hxB

end Relations

/-! ### Lattice Tolerances and Congruences -/

section Lattice

variable {L : Type*} [Lattice L]

/-- A binary relation `T` on a lattice `L` is a lattice tolerance if `T` is reflexive, symmetric,
and compatible with finite joins `⊔` and meets `⊓`. -/
def isLatticeTolerance (T : Set (L × L)) : Prop :=
  isRelRefl T ∧ isRelSymm T ∧
    ∀ ⦃x y z u : L⦄, (x, y) ∈ T → (z, u) ∈ T → (x ⊔ z, y ⊔ u) ∈ T ∧ (x ⊓ z, y ⊓ u) ∈ T

theorem isLatticeTolerance_def {T : Set (L × L)} :
    isLatticeTolerance T ↔
      isRelRefl T ∧ isRelSymm T ∧
        ∀ ⦃x y z u : L⦄, (x, y) ∈ T → (z, u) ∈ T → (x ⊔ z, y ⊔ u) ∈ T ∧ (x ⊓ z, y ⊓ u) ∈ T := by
  rfl

theorem isLatticeTolerance_refl {T : Set (L × L)} (hT : isLatticeTolerance T) : isRelRefl T :=
  hT.1

theorem isLatticeTolerance_symm {T : Set (L × L)} (hT : isLatticeTolerance T) : isRelSymm T :=
  hT.2.1

theorem isLatticeTolerance_sup {T : Set (L × L)} (hT : isLatticeTolerance T) {x y z u : L}
    (hxy : (x, y) ∈ T) (hzu : (z, u) ∈ T) : (x ⊔ z, y ⊔ u) ∈ T :=
  (hT.2.2 hxy hzu).1

theorem isLatticeTolerance_inf {T : Set (L × L)} (hT : isLatticeTolerance T) {x y z u : L}
    (hxy : (x, y) ∈ T) (hzu : (z, u) ∈ T) : (x ⊓ z, y ⊓ u) ∈ T :=
  (hT.2.2 hxy hzu).2

theorem isLatticeTolerance_mk {T : Set (L × L)} (hRefl : isRelRefl T) (hSymm : isRelSymm T)
    (hSup : ∀ ⦃x y z u : L⦄, (x, y) ∈ T → (z, u) ∈ T → (x ⊔ z, y ⊔ u) ∈ T)
    (hInf : ∀ ⦃x y z u : L⦄, (x, y) ∈ T → (z, u) ∈ T → (x ⊓ z, y ⊓ u) ∈ T) :
    isLatticeTolerance T :=
  ⟨hRefl, hSymm, fun _ _ _ _ hxy hzu ↦ ⟨hSup hxy hzu, hInf hxy hzu⟩⟩

@[simp]
theorem isLatticeTolerance_diagRel : isLatticeTolerance (diagRel L) := by
  refine ⟨isRelRefl_diagRel, isRelSymm_diagRel, fun _ _ _ _ hxy hzu ↦ ?_⟩
  rw [mem_diagRel_iff] at hxy hzu
  simp [hxy, hzu]

@[simp]
theorem isLatticeTolerance_univ : isLatticeTolerance (Set.univ : Set (L × L)) :=
  ⟨isRelRefl_univ, isRelSymm_univ, fun _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩⟩

/-- A binary relation `T` on a lattice `L` is a lattice congruence if `T` is an equivalence
relation compatible with finite joins `⊔` and meets `⊓`. -/
def isLatticeCongruence (T : Set (L × L)) : Prop :=
  (isRelRefl T ∧ isRelSymm T ∧ isRelTrans T) ∧
    ∀ ⦃x y z u : L⦄, (x, y) ∈ T → (z, u) ∈ T → (x ⊔ z, y ⊔ u) ∈ T ∧ (x ⊓ z, y ⊓ u) ∈ T

theorem isLatticeCongruence_def {T : Set (L × L)} :
    isLatticeCongruence T ↔
      (isRelRefl T ∧ isRelSymm T ∧ isRelTrans T) ∧
        ∀ ⦃x y z u : L⦄, (x, y) ∈ T → (z, u) ∈ T → (x ⊔ z, y ⊔ u) ∈ T ∧ (x ⊓ z, y ⊓ u) ∈ T := by
  rfl

/-- The congruences on a lattice `L` are precisely the transitive lattice tolerances on `L`. -/
theorem isLatticeCongruence_iff_transitive_tolerance {T : Set (L × L)} :
    isLatticeCongruence T ↔ isLatticeTolerance T ∧ isRelTrans T := by
  rw [isLatticeCongruence_def, isLatticeTolerance_def]
  tauto

/-- Bundle a set-based lattice congruence `T : Set (L × L)` as a Mathlib `LatticeCon L`. -/
def latticeConOfIsLatticeCongruence {T : Set (L × L)} (hT : isLatticeCongruence T) :
    LatticeCon L where
  r x y := (x, y) ∈ T
  iseqv := ⟨hT.1.1, fun h ↦ hT.1.2.1 h, fun h₁ h₂ ↦ hT.1.2.2 h₁ h₂⟩
  inf h₁ h₂ := (hT.2 h₁ h₂).2
  sup h₁ h₂ := (hT.2 h₁ h₂).1

@[simp]
theorem latticeConOfIsLatticeCongruence_r_iff {T : Set (L × L)} (hT : isLatticeCongruence T)
    {x y : L} : (latticeConOfIsLatticeCongruence hT).r x y ↔ (x, y) ∈ T := by
  rfl

/-- The underlying binary relation `Set (L × L)` of a Mathlib `LatticeCon L`. -/
def relOfLatticeCon (c : LatticeCon L) : Set (L × L) :=
  {p | c.r p.1 p.2}

theorem relOfLatticeCon_def (c : LatticeCon L) : relOfLatticeCon c = {p | c.r p.1 p.2} := by
  rfl

@[simp]
theorem mem_relOfLatticeCon_iff (c : LatticeCon L) {x y : L} :
    (x, y) ∈ relOfLatticeCon c ↔ c.r x y := by
  rfl

/-- Every Mathlib `LatticeCon L` induces a set-based lattice congruence on `L`. -/
@[simp]
theorem isLatticeCongruence_latticeCon (c : LatticeCon L) :
    isLatticeCongruence (relOfLatticeCon c) :=
  ⟨⟨c.refl, fun _ _ h ↦ c.symm h, fun _ _ _ h₁ h₂ ↦ c.trans h₁ h₂⟩,
    fun _ _ _ _ h₁ h₂ ↦ ⟨c.sup h₁ h₂, c.inf h₁ h₂⟩⟩

@[simp]
theorem relOfLatticeCon_latticeConOfIsLatticeCongruence {T : Set (L × L)}
    (hT : isLatticeCongruence T) :
    relOfLatticeCon (latticeConOfIsLatticeCongruence hT) = T := by
  ext ⟨x, y⟩
  rfl

@[simp]
theorem latticeConOfIsLatticeCongruence_relOfLatticeCon (c : LatticeCon L) :
    latticeConOfIsLatticeCongruence (isLatticeCongruence_latticeCon c) = c := by
  cases c
  rfl

end Lattice

/-! ### Poset Tolerances and Congruences -/

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- Conditions (1)–(4) defining a tolerance on a partially ordered set `(P, ≤)`:
1. preservation of existing pairwise least upper bounds;
2. preservation of existing pairwise greatest lower bounds;
3. common lower/upper bounds `(u, y), (y, v) ∈ T` for two-step chains `(x, y), (y, z) ∈ T`
   whenever `T ≠ Set.univ`;
4. existence of bounding pairs `(z, u) ∈ T` around `(x, y) ∈ T` preserving common `T`-neighbors
   whenever `T ≠ Set.univ`. -/
def posetToleranceConds (T : Set (P × P)) : Prop :=
  (∀ ⦃x y z u w₁ w₂ : P⦄, (x, y) ∈ T → (z, u) ∈ T →
      IsLUB {x, z} w₁ → IsLUB {y, u} w₂ → (w₁, w₂) ∈ T) ∧
    (∀ ⦃x y z u m₁ m₂ : P⦄, (x, y) ∈ T → (z, u) ∈ T →
      IsGLB {x, z} m₁ → IsGLB {y, u} m₂ → (m₁, m₂) ∈ T) ∧
    (T ≠ Set.univ → ∀ ⦃x y z : P⦄, (x, y) ∈ T → (y, z) ∈ T →
      ∃ u v : P, u ≤ x ∧ u ≤ y ∧ u ≤ z ∧ x ≤ v ∧ y ≤ v ∧ z ≤ v ∧
        (u, y) ∈ T ∧ (y, v) ∈ T) ∧
    (T ≠ Set.univ → ∀ ⦃x y : P⦄, (x, y) ∈ T →
      ∃ z u : P, (z, u) ∈ T ∧ z ≤ x ∧ z ≤ y ∧ x ≤ u ∧ y ≤ u ∧
        ∀ v : P, (v, x) ∈ T → (v, y) ∈ T → (v, z) ∈ T ∧ (v, u) ∈ T)

theorem posetToleranceConds_def {T : Set (P × P)} :
    posetToleranceConds T ↔
      (∀ ⦃x y z u w₁ w₂ : P⦄, (x, y) ∈ T → (z, u) ∈ T →
          IsLUB {x, z} w₁ → IsLUB {y, u} w₂ → (w₁, w₂) ∈ T) ∧
        (∀ ⦃x y z u m₁ m₂ : P⦄, (x, y) ∈ T → (z, u) ∈ T →
          IsGLB {x, z} m₁ → IsGLB {y, u} m₂ → (m₁, m₂) ∈ T) ∧
        (T ≠ Set.univ → ∀ ⦃x y z : P⦄, (x, y) ∈ T → (y, z) ∈ T →
          ∃ u v : P, u ≤ x ∧ u ≤ y ∧ u ≤ z ∧ x ≤ v ∧ y ≤ v ∧ z ≤ v ∧
            (u, y) ∈ T ∧ (y, v) ∈ T) ∧
        (T ≠ Set.univ → ∀ ⦃x y : P⦄, (x, y) ∈ T →
          ∃ z u : P, (z, u) ∈ T ∧ z ≤ x ∧ z ≤ y ∧ x ≤ u ∧ y ≤ u ∧
            ∀ v : P, (v, x) ∈ T → (v, y) ∈ T → (v, z) ∈ T ∧ (v, u) ∈ T) := by
  rfl

theorem posetToleranceConds_lub {T : Set (P × P)} (h : posetToleranceConds T)
    {x y z u w₁ w₂ : P} (hxy : (x, y) ∈ T) (hzu : (z, u) ∈ T)
    (hw₁ : IsLUB {x, z} w₁) (hw₂ : IsLUB {y, u} w₂) : (w₁, w₂) ∈ T :=
  h.1 hxy hzu hw₁ hw₂

theorem posetToleranceConds_glb {T : Set (P × P)} (h : posetToleranceConds T)
    {x y z u m₁ m₂ : P} (hxy : (x, y) ∈ T) (hzu : (z, u) ∈ T)
    (hm₁ : IsGLB {x, z} m₁) (hm₂ : IsGLB {y, u} m₂) : (m₁, m₂) ∈ T :=
  h.2.1 hxy hzu hm₁ hm₂

theorem posetToleranceConds_three {T : Set (P × P)} (h : posetToleranceConds T)
    (hne : T ≠ Set.univ) {x y z : P} (hxy : (x, y) ∈ T) (hyz : (y, z) ∈ T) :
    ∃ u v : P, u ≤ x ∧ u ≤ y ∧ u ≤ z ∧ x ≤ v ∧ y ≤ v ∧ z ≤ v ∧ (u, y) ∈ T ∧ (y, v) ∈ T :=
  h.2.2.1 hne hxy hyz

theorem posetToleranceConds_four {T : Set (P × P)} (h : posetToleranceConds T)
    (hne : T ≠ Set.univ) {x y : P} (hxy : (x, y) ∈ T) :
    ∃ z u : P, (z, u) ∈ T ∧ z ≤ x ∧ z ≤ y ∧ x ≤ u ∧ y ≤ u ∧
      ∀ v : P, (v, x) ∈ T → (v, y) ∈ T → (v, z) ∈ T ∧ (v, u) ∈ T :=
  h.2.2.2 hne hxy

theorem posetToleranceConds_mk {T : Set (P × P)}
    (h₁ : ∀ ⦃x y z u w₁ w₂ : P⦄, (x, y) ∈ T → (z, u) ∈ T →
      IsLUB {x, z} w₁ → IsLUB {y, u} w₂ → (w₁, w₂) ∈ T)
    (h₂ : ∀ ⦃x y z u m₁ m₂ : P⦄, (x, y) ∈ T → (z, u) ∈ T →
      IsGLB {x, z} m₁ → IsGLB {y, u} m₂ → (m₁, m₂) ∈ T)
    (h₃ : T ≠ Set.univ → ∀ ⦃x y z : P⦄, (x, y) ∈ T → (y, z) ∈ T →
      ∃ u v : P, u ≤ x ∧ u ≤ y ∧ u ≤ z ∧ x ≤ v ∧ y ≤ v ∧ z ≤ v ∧
        (u, y) ∈ T ∧ (y, v) ∈ T)
    (h₄ : T ≠ Set.univ → ∀ ⦃x y : P⦄, (x, y) ∈ T →
      ∃ z u : P, (z, u) ∈ T ∧ z ≤ x ∧ z ≤ y ∧ x ≤ u ∧ y ≤ u ∧
        ∀ v : P, (v, x) ∈ T → (v, y) ∈ T → (v, z) ∈ T ∧ (v, u) ∈ T) :
    posetToleranceConds T :=
  ⟨h₁, h₂, h₃, h₄⟩

/-- A binary relation `T` on a poset `(P, ≤)` is a tolerance if `T` is reflexive, symmetric, and
satisfies `posetToleranceConds T`. -/
def isTolerance (T : Set (P × P)) : Prop :=
  isRelRefl T ∧ isRelSymm T ∧ posetToleranceConds T

theorem isTolerance_def {T : Set (P × P)} :
    isTolerance T ↔ isRelRefl T ∧ isRelSymm T ∧ posetToleranceConds T := by
  rfl

theorem isTolerance_refl {T : Set (P × P)} (hT : isTolerance T) : isRelRefl T :=
  hT.1

theorem isTolerance_symm {T : Set (P × P)} (hT : isTolerance T) : isRelSymm T :=
  hT.2.1

theorem isTolerance_conds {T : Set (P × P)} (hT : isTolerance T) : posetToleranceConds T :=
  hT.2.2

theorem isTolerance_lub {T : Set (P × P)} (hT : isTolerance T) {x y z u w₁ w₂ : P}
    (hxy : (x, y) ∈ T) (hzu : (z, u) ∈ T) (hw₁ : IsLUB {x, z} w₁) (hw₂ : IsLUB {y, u} w₂) :
    (w₁, w₂) ∈ T :=
  hT.2.2.1 hxy hzu hw₁ hw₂

theorem isTolerance_glb {T : Set (P × P)} (hT : isTolerance T) {x y z u m₁ m₂ : P}
    (hxy : (x, y) ∈ T) (hzu : (z, u) ∈ T) (hm₁ : IsGLB {x, z} m₁) (hm₂ : IsGLB {y, u} m₂) :
    (m₁, m₂) ∈ T :=
  hT.2.2.2.1 hxy hzu hm₁ hm₂

theorem isTolerance_three {T : Set (P × P)} (hT : isTolerance T) (hne : T ≠ Set.univ)
    {x y z : P} (hxy : (x, y) ∈ T) (hyz : (y, z) ∈ T) :
    ∃ u v : P, u ≤ x ∧ u ≤ y ∧ u ≤ z ∧ x ≤ v ∧ y ≤ v ∧ z ≤ v ∧ (u, y) ∈ T ∧ (y, v) ∈ T :=
  hT.2.2.2.2.1 hne hxy hyz

theorem isTolerance_four {T : Set (P × P)} (hT : isTolerance T) (hne : T ≠ Set.univ)
    {x y : P} (hxy : (x, y) ∈ T) :
    ∃ z u : P, (z, u) ∈ T ∧ z ≤ x ∧ z ≤ y ∧ x ≤ u ∧ y ≤ u ∧
      ∀ v : P, (v, x) ∈ T → (v, y) ∈ T → (v, z) ∈ T ∧ (v, u) ∈ T :=
  hT.2.2.2.2.2 hne hxy

theorem isTolerance_mk {T : Set (P × P)} (hRefl : isRelRefl T) (hSymm : isRelSymm T)
    (hConds : posetToleranceConds T) : isTolerance T :=
  ⟨hRefl, hSymm, hConds⟩

variable (P) in
/-- The set $\mathrm{Tol}\,\mathbf{P}$ of all tolerances on a poset `P`. -/
def tol : Set (Set (P × P)) :=
  {T | isTolerance T}

variable (P) in
theorem tol_def : tol P = {T | isTolerance T} := by
  rfl

@[simp]
theorem mem_tol_iff {T : Set (P × P)} : T ∈ tol P ↔ isTolerance T := by
  rfl

@[simp]
theorem isTolerance_diagRel : isTolerance (diagRel P) := by
  refine ⟨isRelRefl_diagRel, isRelSymm_diagRel, ?_, ?_, ?_, ?_⟩
  · intro x y z u w₁ w₂ hxy hzu hw₁ hw₂
    rw [mem_diagRel_iff] at hxy hzu ⊢
    subst hxy hzu
    exact hw₁.unique hw₂
  · intro x y z u m₁ m₂ hxy hzu hm₁ hm₂
    rw [mem_diagRel_iff] at hxy hzu ⊢
    subst hxy hzu
    exact hm₁.unique hm₂
  · intro _ x y z hxy hyz
    rw [mem_diagRel_iff] at hxy hyz
    subst hxy hyz
    exact ⟨x, x, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      mem_diagRel_iff.mpr rfl, mem_diagRel_iff.mpr rfl⟩
  · intro _ x y hxy
    rw [mem_diagRel_iff] at hxy
    subst hxy
    exact ⟨x, x, mem_diagRel_iff.mpr rfl, le_rfl, le_rfl, le_rfl, le_rfl,
      fun _ hvx _ ↦ ⟨hvx, hvx⟩⟩

@[simp]
theorem isTolerance_univ : isTolerance (Set.univ : Set (P × P)) :=
  ⟨isRelRefl_univ, isRelSymm_univ,
    fun _ _ _ _ _ _ _ _ _ _ ↦ trivial,
    fun _ _ _ _ _ _ _ _ _ _ ↦ trivial,
    fun hne ↦ absurd rfl hne,
    fun hne ↦ absurd rfl hne⟩

theorem diagRel_mem_tol : diagRel P ∈ tol P :=
  mem_tol_iff.mpr isTolerance_diagRel

theorem univ_mem_tol : (Set.univ : Set (P × P)) ∈ tol P :=
  mem_tol_iff.mpr isTolerance_univ

theorem diagRel_subset_of_mem_tol {T : Set (P × P)} (hT : T ∈ tol P) : diagRel P ⊆ T :=
  diagRel_subset_of_isRelRefl (mem_tol_iff.mp hT).1

/-- The diagonal relation is the least element of $(\mathrm{Tol}\,\mathbf{P}, \subseteq)$. -/
theorem isLeast_tol_diagRel : IsLeast (tol P) (diagRel P) :=
  ⟨diagRel_mem_tol, fun _ hT ↦ diagRel_subset_of_mem_tol hT⟩

/-- The universal relation is the greatest element of $(\mathrm{Tol}\,\mathbf{P}, \subseteq)$. -/
theorem isGreatest_tol_univ : IsGreatest (tol P) (Set.univ : Set (P × P)) :=
  ⟨univ_mem_tol, fun _ _ ↦ Set.subset_univ _⟩

theorem mem_tol_of_isTrivialTolerance {T : Set (P × P)} (h : isTrivialTolerance T) :
    T ∈ tol P := by
  rcases h with rfl | rfl
  · exact diagRel_mem_tol
  · exact univ_mem_tol

/-- A tolerance `T` on `P` is non-trivial if `T ∈ tol P`, `T ≠ diagRel P`, and `T ≠ Set.univ`. -/
def isNontrivialTolerance (T : Set (P × P)) : Prop :=
  T ∈ tol P ∧ T ≠ diagRel P ∧ T ≠ Set.univ

theorem isNontrivialTolerance_def {T : Set (P × P)} :
    isNontrivialTolerance T ↔ T ∈ tol P ∧ T ≠ diagRel P ∧ T ≠ Set.univ := by
  rfl

theorem isNontrivialTolerance_iff_not_trivial {T : Set (P × P)} :
    isNontrivialTolerance T ↔ T ∈ tol P ∧ ¬ isTrivialTolerance T := by
  rw [isNontrivialTolerance_def, isTrivialTolerance_def, not_or]

/-- If a poset `P` admits a non-trivial tolerance, then `P` is nonempty. -/
theorem nonempty_of_isNontrivialTolerance {T : Set (P × P)} (hT : isNontrivialTolerance T) :
    Nonempty P :=
  nonempty_of_ne_univ hT.2.2

/-- A congruence on a poset `P` is a transitive tolerance on `P`. -/
def isCongruence (T : Set (P × P)) : Prop :=
  isTolerance T ∧ isRelTrans T

theorem isCongruence_def {T : Set (P × P)} :
    isCongruence T ↔ isTolerance T ∧ isRelTrans T := by
  rfl

theorem isCongruence_isTolerance {T : Set (P × P)} (hT : isCongruence T) : isTolerance T :=
  hT.1

theorem isCongruence_trans {T : Set (P × P)} (hT : isCongruence T) : isRelTrans T :=
  hT.2

variable (P) in
/-- The set $\mathrm{Con}\,\mathbf{P}$ of all congruences on a poset `P`. -/
def con : Set (Set (P × P)) :=
  {T | isCongruence T}

variable (P) in
theorem con_def : con P = {T | isCongruence T} := by
  rfl

@[simp]
theorem mem_con_iff {T : Set (P × P)} : T ∈ con P ↔ isCongruence T := by
  rfl

theorem con_subset_tol : con P ⊆ tol P :=
  fun _ hT ↦ mem_tol_iff.mpr (mem_con_iff.mp hT).1

theorem mem_tol_of_mem_con {T : Set (P × P)} (hT : T ∈ con P) : T ∈ tol P :=
  con_subset_tol hT

@[simp]
theorem isCongruence_diagRel : isCongruence (diagRel P) :=
  ⟨isTolerance_diagRel, isRelTrans_diagRel⟩

@[simp]
theorem isCongruence_univ : isCongruence (Set.univ : Set (P × P)) :=
  ⟨isTolerance_univ, isRelTrans_univ⟩

theorem diagRel_mem_con : diagRel P ∈ con P :=
  mem_con_iff.mpr isCongruence_diagRel

theorem univ_mem_con : (Set.univ : Set (P × P)) ∈ con P :=
  mem_con_iff.mpr isCongruence_univ

theorem diagRel_subset_of_mem_con {T : Set (P × P)} (hT : T ∈ con P) : diagRel P ⊆ T :=
  diagRel_subset_of_mem_tol (mem_tol_of_mem_con hT)

/-- The diagonal relation is the least element of $(\mathrm{Con}\,\mathbf{P}, \subseteq)$. -/
theorem isLeast_con_diagRel : IsLeast (con P) (diagRel P) :=
  ⟨diagRel_mem_con, fun _ hT ↦ diagRel_subset_of_mem_con hT⟩

/-- The universal relation is the greatest element of $(\mathrm{Con}\,\mathbf{P}, \subseteq)$. -/
theorem isGreatest_con_univ : IsGreatest (con P) (Set.univ : Set (P × P)) :=
  ⟨univ_mem_con, fun _ _ ↦ Set.subset_univ _⟩

end PartialOrder

/-! ### Equivalence of Poset Tolerances and Lattice Tolerances on Lattices -/

section LatticeEquivalence

variable {L : Type*} [Lattice L]

/-- On a lattice `L`, a binary relation `T` is a poset tolerance if and only if it is a lattice
tolerance. -/
theorem isTolerance_iff_isLatticeTolerance {T : Set (L × L)} :
    isTolerance T ↔ isLatticeTolerance T := by
  refine ⟨fun hT ↦ ?_, fun hT ↦ ?_⟩
  · refine ⟨hT.1, hT.2.1, fun x y z u hxy hzu ↦ ?_⟩
    exact ⟨isTolerance_lub hT hxy hzu isLUB_pair isLUB_pair,
      isTolerance_glb hT hxy hzu isGLB_pair isGLB_pair⟩
  · refine ⟨hT.1, hT.2.1, ?_, ?_, ?_, ?_⟩
    · intro x y z u w₁ w₂ hxy hzu hw₁ hw₂
      have heq₁ : x ⊔ z = w₁ := isLUB_pair.unique hw₁
      have heq₂ : y ⊔ u = w₂ := isLUB_pair.unique hw₂
      exact heq₁ ▸ heq₂ ▸ isLatticeTolerance_sup hT hxy hzu
    · intro x y z u m₁ m₂ hxy hzu hm₁ hm₂
      have heq₁ : x ⊓ z = m₁ := isGLB_pair.unique hm₁
      have heq₂ : y ⊓ u = m₂ := isGLB_pair.unique hm₂
      exact heq₁ ▸ heq₂ ▸ isLatticeTolerance_inf hT hxy hzu
    · intro _ x y z hxy hyz
      refine ⟨x ⊓ y ⊓ z, x ⊔ y ⊔ z,
        inf_le_of_left_le inf_le_left, inf_le_of_left_le inf_le_right, inf_le_right,
        le_sup_of_le_left le_sup_left, le_sup_of_le_left le_sup_right, le_sup_right, ?_, ?_⟩
      · have h₁ : (x ⊓ y, y) ∈ T := by
          simpa only [inf_idem] using isLatticeTolerance_inf hT hxy (hT.1 y)
        simpa only [inf_idem] using isLatticeTolerance_inf hT h₁ (hT.2.1 hyz)
      · have h₁ : (y, x ⊔ y) ∈ T := by
          simpa only [sup_idem, sup_comm y x] using
            isLatticeTolerance_sup hT (hT.2.1 hxy) (hT.1 y)
        simpa only [sup_idem] using isLatticeTolerance_sup hT h₁ hyz
    · intro _ x y hxy
      refine ⟨x ⊓ y, x ⊔ y, ?_, inf_le_left, inf_le_right, le_sup_left, le_sup_right, ?_⟩
      · have h₁ : (x ⊓ y, x) ∈ T := by
          simpa only [inf_idem, inf_comm y x] using
            hT.2.1 (isLatticeTolerance_inf hT (hT.1 x) hxy)
        have h₂ : (x ⊓ y, y) ∈ T := by
          simpa only [inf_idem] using isLatticeTolerance_inf hT hxy (hT.1 y)
        simpa only [sup_idem] using isLatticeTolerance_sup hT h₁ h₂
      · intro v hvx hvy
        refine ⟨?_, ?_⟩
        · simpa only [inf_idem] using isLatticeTolerance_inf hT hvx hvy
        · simpa only [sup_idem] using isLatticeTolerance_sup hT hvx hvy

/-- On a lattice `L`, a binary relation `T` is a poset congruence if and only if it is a lattice
congruence. -/
theorem isCongruence_iff_isLatticeCongruence {T : Set (L × L)} :
    isCongruence T ↔ isLatticeCongruence T := by
  rw [isCongruence_def, isLatticeCongruence_iff_transitive_tolerance,
    isTolerance_iff_isLatticeTolerance]

/-- Every block of a tolerance on a lattice `L` is closed under binary joins `⊔`. -/
theorem sup_mem_of_mem_blocks {T : Set (L × L)} (hT : T ∈ tol L) {B : Set L}
    (hB : B ∈ blocks L T) {x y : L} (hx : x ∈ B) (hy : y ∈ B) : x ⊔ y ∈ B := by
  rw [mem_blocks_iff] at hB
  have hLat : isLatticeTolerance T := isTolerance_iff_isLatticeTolerance.mp (mem_tol_iff.mp hT)
  refine mem_of_isBlock_of_forall_mem hB (hLat.1 (x ⊔ y)) (fun z hz ↦ ?_)
  have hxz : (x, z) ∈ T := hB.prop ⟨hx, hz⟩
  have hyz : (y, z) ∈ T := hB.prop ⟨hy, hz⟩
  have hsup : (x ⊔ y, z) ∈ T := by
    simpa only [sup_idem] using isLatticeTolerance_sup hLat hxz hyz
  exact ⟨hsup, hLat.2.1 hsup⟩

/-- Every block of a tolerance on a lattice `L` is closed under binary meets `⊓`. -/
theorem inf_mem_of_mem_blocks {T : Set (L × L)} (hT : T ∈ tol L) {B : Set L}
    (hB : B ∈ blocks L T) {x y : L} (hx : x ∈ B) (hy : y ∈ B) : x ⊓ y ∈ B := by
  rw [mem_blocks_iff] at hB
  have hLat : isLatticeTolerance T := isTolerance_iff_isLatticeTolerance.mp (mem_tol_iff.mp hT)
  refine mem_of_isBlock_of_forall_mem hB (hLat.1 (x ⊓ y)) (fun z hz ↦ ?_)
  have hxz : (x, z) ∈ T := hB.prop ⟨hx, hz⟩
  have hyz : (y, z) ∈ T := hB.prop ⟨hy, hz⟩
  have hinf : (x ⊓ y, z) ∈ T := by
    simpa only [inf_idem] using isLatticeTolerance_inf hLat hxz hyz
  exact ⟨hinf, hLat.2.1 hinf⟩

end LatticeEquivalence

/-! ### Directedness, Convexity, and Interval Structure of Tolerance Blocks -/

section Preorder

variable {P : Type*} [Preorder P]

/-- A subset `A` of a preordered type `P` is bi-directed (called *directed* in Chajda and Länger)
if every pair of elements `x, y ∈ A` has both a common lower bound `z ∈ A` and a common upper
bound `u ∈ A`. -/
def isBiDirected (A : Set P) : Prop :=
  ∀ ⦃x : P⦄, x ∈ A → ∀ ⦃y : P⦄, y ∈ A →
    (∃ z ∈ A, z ≤ x ∧ z ≤ y) ∧ (∃ u ∈ A, x ≤ u ∧ y ≤ u)

theorem isBiDirected_def {A : Set P} :
    isBiDirected A ↔
      ∀ ⦃x : P⦄, x ∈ A → ∀ ⦃y : P⦄, y ∈ A →
        (∃ z ∈ A, z ≤ x ∧ z ≤ y) ∧ (∃ u ∈ A, x ≤ u ∧ y ≤ u) := by
  rfl

@[simp]
theorem isBiDirected_iff_directedOn {A : Set P} :
    isBiDirected A ↔ DirectedOn (· ≥ ·) A ∧ DirectedOn (· ≤ ·) A := by
  simp only [isBiDirected_def, DirectedOn, ge_iff_le]
  exact ⟨fun h ↦ ⟨fun x hx y hy ↦ (h hx hy).1, fun x hx y hy ↦ (h hx hy).2⟩,
    fun ⟨h₁, h₂⟩ x hx y hy ↦ ⟨h₁ x hx y hy, h₂ x hx y hy⟩⟩

end Preorder

section BlockIntervals

variable {P : Type*} [PartialOrder P]

private lemma isGLB_pair_of_le {a b : P} (hab : a ≤ b) : IsGLB {a, b} a := by
  refine ⟨?_, fun x hx ↦ hx (Or.inl rfl)⟩
  rintro x (rfl | rfl)
  · exact le_rfl
  · exact hab

private lemma isGLB_pair_of_ge {a b : P} (hba : b ≤ a) : IsGLB {a, b} b := by
  rw [Set.pair_comm]
  exact isGLB_pair_of_le hba

private lemma isLUB_pair_of_le {a b : P} (hab : a ≤ b) : IsLUB {a, b} b := by
  refine ⟨?_, fun x hx ↦ hx (Or.inr rfl)⟩
  rintro x (rfl | rfl)
  · exact hab
  · exact le_rfl

private lemma isLUB_pair_of_ge {a b : P} (hba : b ≤ a) : IsLUB {a, b} a := by
  rw [Set.pair_comm]
  exact isLUB_pair_of_le hba

/-- If `T` is a tolerance on a poset `P` and `(a, b) ∈ T`, then the Cartesian square of the closed
interval `Set.Icc a b` is contained in `T`. -/
theorem icc_prod_subset_of_mem {T : Set (P × P)} (hT : T ∈ tol P) {a b : P}
    (hmem : (a, b) ∈ T) : Set.Icc a b ×ˢ Set.Icc a b ⊆ T := by
  rw [mem_tol_iff] at hT
  rintro ⟨c, d⟩ ⟨⟨hac, hcb⟩, ⟨had, hdb⟩⟩
  have had_mem : (a, d) ∈ T :=
    isTolerance_glb hT hmem (hT.1 d) (isGLB_pair_of_le had) (isGLB_pair_of_ge hdb)
  have hca_mem : (c, a) ∈ T :=
    isTolerance_glb hT (hT.2.1 hmem) (hT.1 c) (isGLB_pair_of_ge hcb) (isGLB_pair_of_le hac)
  exact isTolerance_lub hT had_mem hca_mem (isLUB_pair_of_le hac) (isLUB_pair_of_ge had)

/-- If a block `B` of a tolerance `T` on a poset `P` has least element `a` and greatest element
`b`, then `B = Set.Icc a b`. -/
theorem block_eq_icc_of_isLeast_isGreatest {T : Set (P × P)} (hT : T ∈ tol P) {B : Set P}
    (hB : B ∈ blocks P T) {a b : P} (ha : IsLeast B a) (hb : IsGreatest B b) :
    B = Set.Icc a b := by
  rw [mem_blocks_iff] at hB
  have hab_mem : (a, b) ∈ T := hB.prop ⟨ha.1, hb.1⟩
  have hsub : B ⊆ Set.Icc a b := fun x hx ↦ ⟨ha.2 hx, hb.2 hx⟩
  exact hB.eq_of_subset (icc_prod_subset_of_mem hT hab_mem) hsub

/-- Every block of a tolerance `T ≠ Set.univ` on a poset `P` is bi-directed and order-convex. -/
theorem block_isBiDirected_and_ordConnected_of_ne_univ {T : Set (P × P)} (hT : T ∈ tol P)
    (hne : T ≠ Set.univ) {B : Set P} (hB : B ∈ blocks P T) :
    isBiDirected B ∧ Set.OrdConnected B := by
  have hTol : isTolerance T := mem_tol_iff.mp hT
  have hBlk : isBlock T B := mem_blocks_iff.mp hB
  have hDir : isBiDirected B := by
    intro a ha b hb
    obtain ⟨c, d, _, hca, hcb, had, hbd, hall⟩ :=
      isTolerance_four hTol hne (hBlk.prop ⟨ha, hb⟩)
    have hcB : c ∈ B :=
      mem_of_isBlock_of_forall_mem hBlk (hTol.1 c) (fun e he ↦
        let hec := (hall e (hBlk.prop ⟨he, ha⟩) (hBlk.prop ⟨he, hb⟩)).1
        ⟨hTol.2.1 hec, hec⟩)
    have hdB : d ∈ B :=
      mem_of_isBlock_of_forall_mem hBlk (hTol.1 d) (fun e he ↦
        let hed := (hall e (hBlk.prop ⟨he, ha⟩) (hBlk.prop ⟨he, hb⟩)).2
        ⟨hTol.2.1 hed, hed⟩)
    exact ⟨⟨c, hcB, hca, hcb⟩, ⟨d, hdB, had, hbd⟩⟩
  refine ⟨hDir, ⟨fun f hf g hg h ⟨hfh, hhg⟩ ↦ ?_⟩⟩
  refine mem_of_isBlock_of_forall_mem hBlk (hTol.1 h) (fun i hi ↦ ?_)
  obtain ⟨j, hjB, hjf, hji⟩ := (hDir hf hi).1
  obtain ⟨k, hkB, hgk, hik⟩ := (hDir hg hi).2
  have hjkT : (j, k) ∈ T := hBlk.prop ⟨hjB, hkB⟩
  have hhi : (h, i) ∈ Set.Icc j k ×ˢ Set.Icc j k :=
    ⟨⟨hjf.trans hfh, hhg.trans hgk⟩, ⟨hji, hik⟩⟩
  have hhiT : (h, i) ∈ T := icc_prod_subset_of_mem hT hjkT hhi
  exact ⟨hhiT, hTol.2.1 hhiT⟩

/-- Every block of a non-trivial tolerance on a poset `P` is bi-directed and order-convex. -/
theorem block_isBiDirected_and_ordConnected {T : Set (P × P)} (hT : isNontrivialTolerance T)
    {B : Set P} (hB : B ∈ blocks P T) : isBiDirected B ∧ Set.OrdConnected B :=
  block_isBiDirected_and_ordConnected_of_ne_univ hT.1 hT.2.2 hB

/-- Every block of a non-trivial tolerance on a poset `P` is bi-directed. -/
theorem block_isBiDirected {T : Set (P × P)} (hT : isNontrivialTolerance T) {B : Set P}
    (hB : B ∈ blocks P T) : isBiDirected B :=
  (block_isBiDirected_and_ordConnected hT hB).1

/-- Every block of a non-trivial tolerance on a poset `P` is order-convex (`Set.OrdConnected`). -/
theorem block_ordConnected {T : Set (P × P)} (hT : isNontrivialTolerance T) {B : Set P}
    (hB : B ∈ blocks P T) : Set.OrdConnected B :=
  (block_isBiDirected_and_ordConnected hT hB).2

/-- On a poset `P` satisfying both the ascending chain condition (`WellFoundedGT P`) and the
descending chain condition (`WellFoundedLT P`), every block of a non-trivial tolerance is a
nonempty closed interval `Set.Icc a b` with `a ≤ b`. -/
theorem block_eq_icc_of_wellFounded [WellFoundedGT P] [WellFoundedLT P] {T : Set (P × P)}
    (hT : isNontrivialTolerance T) {B : Set P} (hB : B ∈ blocks P T) :
    ∃ a b : P, a ≤ b ∧ B = Set.Icc a b := by
  have hneP : Nonempty P := nonempty_of_isNontrivialTolerance hT
  have hBne : B.Nonempty := block_nonempty_of_nonempty (mem_tol_iff.mp hT.1).1 hB
  have hDir : isBiDirected B := block_isBiDirected hT hB
  obtain ⟨a, haMin⟩ := ‹WellFoundedLT P›.exists_minimal B hBne
  obtain ⟨b, hbMax⟩ := ‹WellFoundedGT P›.exists_maximal B hBne
  have haLeast : IsLeast B a := ⟨haMin.1, fun x hx ↦ by
    obtain ⟨z, hzB, hza, hzx⟩ := (hDir haMin.1 hx).1
    exact (haMin.2 hzB hza).trans hzx⟩
  have hbGreatest : IsGreatest B b := ⟨hbMax.1, fun x hx ↦ by
    obtain ⟨u, huB, hbu, hxu⟩ := (hDir hbMax.1 hx).2
    exact hxu.trans (hbMax.2 huB hbu)⟩
  exact ⟨a, b, hbGreatest.2 haLeast.1,
    block_eq_icc_of_isLeast_isGreatest hT.1 hB haLeast hbGreatest⟩

/-- On a finite poset `P`, every block of a non-trivial tolerance is a closed interval
`Set.Icc a b` with `a ≤ b`. -/
theorem block_eq_icc_of_finite [Finite P] {T : Set (P × P)} (hT : isNontrivialTolerance T)
    {B : Set P} (hB : B ∈ blocks P T) : ∃ a b : P, a ≤ b ∧ B = Set.Icc a b :=
  block_eq_icc_of_wellFounded hT hB

end BlockIntervals

section LatticeBlockConvexity

variable {L : Type*} [Lattice L]

/-- On a lattice `L`, every block of any tolerance `T ∈ tol L` (including trivial tolerances) is
bi-directed. -/
theorem block_isBiDirected_of_lattice {T : Set (L × L)} (hT : T ∈ tol L) {B : Set L}
    (hB : B ∈ blocks L T) : isBiDirected B :=
  fun x hx y hy ↦
    ⟨⟨x ⊓ y, inf_mem_of_mem_blocks hT hB hx hy, inf_le_left, inf_le_right⟩,
      ⟨x ⊔ y, sup_mem_of_mem_blocks hT hB hx hy, le_sup_left, le_sup_right⟩⟩

/-- On a lattice `L`, every block of any tolerance `T ∈ tol L` (including trivial tolerances) is
order-convex (`Set.OrdConnected`). -/
theorem ordConnected_of_mem_blocks_lattice {T : Set (L × L)} (hT : T ∈ tol L) {B : Set L}
    (hB : B ∈ blocks L T) : Set.OrdConnected B := by
  have hTol : isTolerance T := mem_tol_iff.mp hT
  have hBlk : isBlock T B := mem_blocks_iff.mp hB
  refine ⟨fun x hx y hy w ⟨hxw, hwy⟩ ↦ ?_⟩
  refine mem_of_isBlock_of_forall_mem hBlk (hTol.1 w) (fun z hz ↦ ?_)
  have hinfB : x ⊓ z ∈ B := inf_mem_of_mem_blocks hT hB hx hz
  have hsupB : y ⊔ z ∈ B := sup_mem_of_mem_blocks hT hB hy hz
  have hrel : (x ⊓ z, y ⊔ z) ∈ T := hBlk.prop ⟨hinfB, hsupB⟩
  have hwz : (w, z) ∈ Set.Icc (x ⊓ z) (y ⊔ z) ×ˢ Set.Icc (x ⊓ z) (y ⊔ z) :=
    ⟨⟨inf_le_left.trans hxw, hwy.trans le_sup_left⟩, ⟨inf_le_right, le_sup_right⟩⟩
  have hwzT : (w, z) ∈ T := icc_prod_subset_of_mem hT hrel hwz
  exact ⟨hwzT, hTol.2.1 hwzT⟩

end LatticeBlockConvexity

/-! ### Complemented and Relatively Complemented Posets -/

section Complemented

variable {P : Type*} [PartialOrder P]

variable (P) in
/-- A poset `P` is complemented if `P` has a least element `a` and a greatest element `b`, and
every `x : P` admits an element `y : P` with least upper bound `b` and greatest lower bound `a`. -/
def isComplementedPoset : Prop :=
  ∃ a b : P, IsLeast (Set.univ : Set P) a ∧ IsGreatest (Set.univ : Set P) b ∧
    ∀ x : P, ∃ y : P, IsLUB {x, y} b ∧ IsGLB {x, y} a

variable (P) in
theorem isComplementedPoset_def :
    isComplementedPoset P ↔
      ∃ a b : P, IsLeast (Set.univ : Set P) a ∧ IsGreatest (Set.univ : Set P) b ∧
        ∀ x : P, ∃ y : P, IsLUB {x, y} b ∧ IsGLB {x, y} a := by
  rfl

variable (P) in
/-- A poset `P` is relatively complemented if every closed interval subposet `(Set.Icc x y, ≤)`
with `x ≤ y` is a complemented poset. -/
def isRelativelyComplemented : Prop :=
  ∀ ⦃x y : P⦄, x ≤ y → isComplementedPoset (Set.Icc x y)

variable (P) in
theorem isRelativelyComplemented_def :
    isRelativelyComplemented P ↔ ∀ ⦃x y : P⦄, x ≤ y → isComplementedPoset (Set.Icc x y) := by
  rfl

/-- First-order characterization of intrinsic relative complementation on closed intervals
`Set.Icc x y`: every `b ∈ Set.Icc x y` admits `f ∈ Set.Icc x y` whose upper bounds inside
`Set.Icc x y` reduce to `y` and whose lower bounds inside `Set.Icc x y` reduce to `x`. -/
theorem isRelativelyComplemented_iff :
    isRelativelyComplemented P ↔
      ∀ ⦃x y : P⦄, x ≤ y → ∀ b ∈ Set.Icc x y, ∃ f ∈ Set.Icc x y,
        (∀ u ∈ Set.Icc x y, b ≤ u → f ≤ u → y ≤ u) ∧
        (∀ l ∈ Set.Icc x y, l ≤ b → l ≤ f → l ≤ x) := by
  refine ⟨fun h x y hxy b hb ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨a₀, b₀, ha₀, hb₀, hcomp⟩ := h hxy
    let x₀ : Set.Icc x y := ⟨x, le_rfl, hxy⟩
    let y₀ : Set.Icc x y := ⟨y, hxy, le_rfl⟩
    have ha_eq : a₀ = x₀ := Subtype.ext (le_antisymm (ha₀.2 (Set.mem_univ x₀)) a₀.2.1)
    have hb_eq : b₀ = y₀ := Subtype.ext (le_antisymm b₀.2.2 (hb₀.2 (Set.mem_univ y₀)))
    obtain ⟨f₀, hLub, hGlb⟩ := hcomp ⟨b, hb⟩
    rw [hb_eq] at hLub
    rw [ha_eq] at hGlb
    refine ⟨f₀.1, f₀.2, fun u hu hbu hfu ↦ ?_, fun l hl hlb hlf ↦ ?_⟩
    · have hu_ub : (⟨u, hu⟩ : Set.Icc x y) ∈ upperBounds {⟨b, hb⟩, f₀} := by
        rintro z (rfl | rfl)
        · exact hbu
        · exact hfu
      exact hLub.2 hu_ub
    · have hl_lb : (⟨l, hl⟩ : Set.Icc x y) ∈ lowerBounds {⟨b, hb⟩, f₀} := by
        rintro z (rfl | rfl)
        · exact hlb
        · exact hlf
      exact hGlb.2 hl_lb
  · let x₀ : Set.Icc x y := ⟨x, le_rfl, hxy⟩
    let y₀ : Set.Icc x y := ⟨y, hxy, le_rfl⟩
    refine ⟨x₀, y₀, ⟨trivial, fun z _ ↦ z.2.1⟩, ⟨trivial, fun z _ ↦ z.2.2⟩, fun q ↦ ?_⟩
    obtain ⟨f, hf, hup, hlow⟩ := h hxy q.1 q.2
    refine ⟨⟨f, hf⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with hz_eq | hz_eq
      · exact hz_eq ▸ q.2.2
      · rw [Set.mem_singleton_iff.mp hz_eq]
        exact hf.2
    · intro u hu
      exact hup u.1 u.2 (hu (Or.inl rfl)) (hu (Or.inr rfl))
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with hz_eq | hz_eq
      · exact hz_eq ▸ q.2.1
      · rw [Set.mem_singleton_iff.mp hz_eq]
        exact hf.1
    · intro l hl
      exact hlow l.1 l.2 (hl (Or.inl rfl)) (hl (Or.inr rfl))

variable (P) in
/-- A poset `P` is ambient-relatively complemented if for all `d ≤ b ≤ e` in `P` there exists
`f ∈ Set.Icc d e` whose least upper bound with `b` in the ambient poset `P` is `e` and whose
greatest lower bound with `b` in the ambient poset `P` is `d`. -/
def isAmbientRelativelyComplemented : Prop :=
  ∀ ⦃d b e : P⦄, d ≤ b → b ≤ e → ∃ f ∈ Set.Icc d e, IsLUB {b, f} e ∧ IsGLB {b, f} d

variable (P) in
theorem isAmbientRelativelyComplemented_def :
    isAmbientRelativelyComplemented P ↔
      ∀ ⦃d b e : P⦄, d ≤ b → b ≤ e → ∃ f ∈ Set.Icc d e, IsLUB {b, f} e ∧ IsGLB {b, f} d := by
  rfl

/-- Every ambient-relatively complemented poset is intrinsically relatively complemented on all
closed intervals. -/
theorem isRelativelyComplemented_of_isAmbientRelativelyComplemented
    (h : isAmbientRelativelyComplemented P) : isRelativelyComplemented P := by
  rw [isRelativelyComplemented_iff]
  intro x y _ b hb
  obtain ⟨f, hf, hLub, hGlb⟩ := h hb.1 hb.2
  refine ⟨f, hf, fun u _ hbu hfu ↦ hLub.2 ?_, fun l _ hlb hlf ↦ hGlb.2 ?_⟩
  · rintro z (rfl | rfl)
    · exact hbu
    · exact hfu
  · rintro z (rfl | rfl)
    · exact hlb
    · exact hlf

/-- On an ambient-relatively complemented poset `P`, every tolerance is a congruence:
$\mathrm{Tol}\,\mathbf{P} = \mathrm{Con}\,\mathbf{P}$. -/
theorem tol_eq_con_of_isAmbientRelativelyComplemented
    (hP : isAmbientRelativelyComplemented P) : tol P = con P := by
  refine Set.Subset.antisymm (fun T hT ↦ ?_) con_subset_tol
  have hTol : isTolerance T := mem_tol_iff.mp hT
  refine mem_con_iff.mpr ⟨hTol, ?_⟩
  by_cases hne : T = Set.univ
  · exact hne ▸ isRelTrans_univ
  · intro a b c hab hbc
    obtain ⟨d, e, hda, hdb, hdc, hae, hbe, hce, hdbT, hbeT⟩ :=
      isTolerance_three hTol hne hab hbc
    obtain ⟨f, ⟨hdf, _⟩, hLub_bf, hGlb_bf⟩ := hP hdb hbe
    have hfeT : (f, e) ∈ T :=
      isTolerance_lub hTol hdbT (hTol.1 f) (isLUB_pair_of_le hdf) hLub_bf
    have hGlb_fb : IsGLB {f, b} d := by
      rw [Set.pair_comm]
      exact hGlb_bf
    have hdeT : (d, e) ∈ T :=
      isTolerance_glb hTol hfeT hbeT hGlb_fb (isGLB_pair_of_le le_rfl)
    exact icc_prod_subset_of_mem hT hdeT ⟨⟨hda, hae⟩, ⟨hdc, hce⟩⟩

end Complemented

section RelativelyComplementedLattice

variable {L : Type*} [Lattice L]

/-- On a lattice `L`, intrinsic relative complementation on closed intervals implies ambient
relative complementation. -/
theorem isAmbientRelativelyComplemented_of_lattice (h : isRelativelyComplemented L) :
    isAmbientRelativelyComplemented L := by
  rw [isRelativelyComplemented_iff] at h
  intro d b e hdb hbe
  obtain ⟨f, ⟨hdf, hfe⟩, hup, hlow⟩ := h (hdb.trans hbe) b ⟨hdb, hbe⟩
  have hsup_mem : b ⊔ f ∈ Set.Icc d e := ⟨hdb.trans le_sup_left, sup_le hbe hfe⟩
  have hinf_mem : b ⊓ f ∈ Set.Icc d e := ⟨le_inf hdb hdf, inf_le_left.trans hbe⟩
  have hsup_eq : b ⊔ f = e :=
    le_antisymm hsup_mem.2 (hup (b ⊔ f) hsup_mem le_sup_left le_sup_right)
  have hinf_eq : b ⊓ f = d :=
    le_antisymm (hlow (b ⊓ f) hinf_mem inf_le_left inf_le_right) hinf_mem.1
  exact ⟨f, ⟨hdf, hfe⟩, hsup_eq ▸ isLUB_pair, hinf_eq ▸ isGLB_pair⟩

/-- On a relatively complemented lattice `L`, every tolerance is a congruence:
$\mathrm{Tol}\,\mathbf{L} = \mathrm{Con}\,\mathbf{L}$. -/
theorem tol_eq_con_of_lattice_isRelativelyComplemented (hL : isRelativelyComplemented L) :
    tol L = con L :=
  tol_eq_con_of_isAmbientRelativelyComplemented (isAmbientRelativelyComplemented_of_lattice hL)

end RelativelyComplementedLattice

end Papers.arxiv_2112_05580

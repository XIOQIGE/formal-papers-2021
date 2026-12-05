module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Tolerances on
   posets", arXiv:2112.05580, https://arxiv.org/abs/2112.05580. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Lattice
public import Papers.arxiv_2112_05580.Defs

/-!
# Quotient Posets and Czédli Quotient Lattices by Tolerances

This module formalizes the block ordering $\sqsubseteq$, the quotient poset $\mathbf{P}/T$ of a
poset by a tolerance, Czédli's quotient lattice $(L/T, \vee, \wedge)$ of a lattice by a tolerance,
and the equivalence between the induced lattice order and the block order $\sqsubseteq$ from
Ivan Chajda and Helmut Länger, *Tolerances on posets* (`arXiv:2112.05580`), in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2112_05580.blockLe`, `blockLe_refl`, `blockLe_trans`,
  `blockLe_antisymm_of_ordConnected`, `blockLe_antisymm_of_mem_blocks`, `blockLe_icc_iff`:
  the Egli–Milner-type ordering $B_1 \sqsubseteq B_2$ on subsets and tolerance blocks, its
  partial-order properties on $P/T$, and its closed-interval characterization
  $[a, b] \sqsubseteq [c, d] \iff a \leq c \wedge b \leq d$.
- `Papers.arxiv_2112_05580.QuotientPoset`, `instPartialOrderQuotientPoset`,
  `quotientPosetEquivBlocks`, `isPartialOrder_blockLe_on_blocks`: the bundled quotient poset
  $\mathbf{P}/T$ of blocks of $T \in \mathrm{Tol}\,\mathbf{P}$ ordered by $\sqsubseteq$.
- `Papers.arxiv_2112_05580.existsUnique_sup_block`, `existsUnique_inf_block`, `supBlock`,
  `infBlock`, `QuotientLattice`, `instLatticeQuotientLattice`: Czédli's theorem establishing unique
  join and meet blocks in $L/T$ for $T \in \mathrm{Tol}\,\mathbf{L}$ and the resulting algebraic
  lattice structure on `QuotientLattice L T hT`.
- `Papers.arxiv_2112_05580.QuotientLattice.le_iff_blockLe`, `QuotientLattice.le_tfae`,
  `quotientLatticeOrderIsoQuotientPoset`: coincidence of the partial order induced by the quotient
  lattice $(L/T, \vee, \wedge)$ with the block order $\sqsubseteq$, proved via the five-way
  characterization, and the canonical order isomorphism
  `QuotientLattice L T hT ≃o QuotientPoset L T hT`.

## Source correspondence

- Lines 231–235: `blockLe`, `blockLe_def`.
- Theorem 6 (lines 239–241): `existsUnique_sup_block`, `existsUnique_inf_block`,
  `supBlock`, `infBlock`, `QuotientLattice`, `instLatticeQuotientLattice`.
- Theorem 7 (lines 245–268): `QuotientLattice.le_iff_blockLe`,
  `QuotientLattice.le_tfae`, `quotientLatticeOrderIsoQuotientPoset`.
- Theorem 8 (lines 272–281): `QuotientPoset`, `instPartialOrderQuotientPoset`,
  `isPartialOrder_blockLe_on_blocks`.
- Remark 10 (lines 321–323): `blockLe_icc_iff`.

## Formalization Notes

None in the scope of this module.
-/

public section

namespace Papers.arxiv_2112_05580

/-! ### Block Ordering `blockLe` and Closed Intervals -/

section BlockOrder

/-- The block ordering $B_1 \sqsubseteq B_2$ on subsets of a preordered type `P`: every element of
`B₁` is bounded above by some element of `B₂`, and every element of `B₂` is bounded below by some
element of `B₁`. -/
def blockLe {P : Type*} [Preorder P] (B₁ B₂ : Set P) : Prop :=
  (∀ b₁ ∈ B₁, ∃ b₂' ∈ B₂, b₁ ≤ b₂') ∧ (∀ b₂ ∈ B₂, ∃ b₁' ∈ B₁, b₁' ≤ b₂)

/-- Unfolding characterization of `blockLe` on subsets of a preordered type `P`. -/
theorem blockLe_def {P : Type*} [Preorder P] {B₁ B₂ : Set P} :
    blockLe B₁ B₂ ↔
      (∀ b₁ ∈ B₁, ∃ b₂' ∈ B₂, b₁ ≤ b₂') ∧ (∀ b₂ ∈ B₂, ∃ b₁' ∈ B₁, b₁' ≤ b₂) := by
  rfl

/-- Reflexivity of `blockLe` on arbitrary subsets of a preordered type `P`. -/
@[simp]
theorem blockLe_refl {P : Type*} [Preorder P] (B : Set P) : blockLe B B :=
  ⟨fun b hb ↦ ⟨b, hb, le_rfl⟩, fun b hb ↦ ⟨b, hb, le_rfl⟩⟩

/-- Transitivity of `blockLe` on arbitrary subsets of a preordered type `P`. -/
theorem blockLe_trans {P : Type*} [Preorder P] {B₁ B₂ B₃ : Set P} (h₁₂ : blockLe B₁ B₂)
    (h₂₃ : blockLe B₂ B₃) : blockLe B₁ B₃ := by
  refine ⟨fun b₁ hb₁ ↦ ?_, fun b₃ hb₃ ↦ ?_⟩
  · obtain ⟨b₂, hb₂, hle₁⟩ := h₁₂.1 b₁ hb₁
    obtain ⟨b₃', hb₃', hle₂⟩ := h₂₃.1 b₂ hb₂
    exact ⟨b₃', hb₃', hle₁.trans hle₂⟩
  · obtain ⟨b₂', hb₂', hle₂⟩ := h₂₃.2 b₃ hb₃
    obtain ⟨b₁', hb₁', hle₁⟩ := h₁₂.2 b₂' hb₂'
    exact ⟨b₁', hb₁', hle₁.trans hle₂⟩

/-- The empty subset satisfies `∅ ⊑ B` if and only if `B = ∅`. -/
@[simp]
theorem blockLe_empty_left {P : Type*} [Preorder P] {B : Set P} :
    blockLe (∅ : Set P) B ↔ B = ∅ := by
  rw [blockLe_def]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_, ?_⟩
  · obtain ⟨_, hmem, _⟩ := h.2 b hb
    exact hmem
  · rintro rfl
    exact ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

/-- A subset `B` satisfies `B ⊑ ∅` if and only if `B = ∅`. -/
@[simp]
theorem blockLe_empty_right {P : Type*} [Preorder P] {B : Set P} :
    blockLe B (∅ : Set P) ↔ B = ∅ := by
  rw [blockLe_def]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_, ?_⟩
  · obtain ⟨_, hmem, _⟩ := h.1 b hb
    exact hmem
  · rintro rfl
    exact ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

/-- On singletons in a preordered type `P`, `{a} ⊑ {b}` holds if and only if `a ≤ b`. -/
@[simp]
theorem blockLe_singleton_iff {P : Type*} [Preorder P] {a b : P} :
    blockLe ({a} : Set P) ({b} : Set P) ↔ a ≤ b := by
  simp [blockLe_def]

/-- Antisymmetry of `blockLe` on order-convex (`Set.OrdConnected`) subsets of a poset `P`. -/
theorem blockLe_antisymm_of_ordConnected {P : Type*} [PartialOrder P] {B₁ B₂ : Set P}
    (hB₁ : Set.OrdConnected B₁) (hB₂ : Set.OrdConnected B₂) (h₁₂ : blockLe B₁ B₂)
    (h₂₁ : blockLe B₂ B₁) : B₁ = B₂ := by
  refine Set.Subset.antisymm (fun b₁ hb₁ ↦ ?_) (fun b₂ hb₂ ↦ ?_)
  · obtain ⟨b₂', hb₂', h₁⟩ := h₁₂.1 b₁ hb₁
    obtain ⟨b₂'', hb₂'', h₂⟩ := h₂₁.2 b₁ hb₁
    exact hB₂.out' hb₂'' hb₂' ⟨h₂, h₁⟩
  · obtain ⟨b₁', hb₁', h₁⟩ := h₂₁.1 b₂ hb₂
    obtain ⟨b₁'', hb₁'', h₂⟩ := h₁₂.2 b₂ hb₂
    exact hB₁.out' hb₁'' hb₁' ⟨h₂, h₁⟩

/-- Antisymmetry of `blockLe` on blocks of any tolerance `T ∈ tol P` on a poset `P`, covering both
trivial tolerances (`diagRel P` and `Set.univ`, as well as empty `P`) and non-trivial tolerances. -/
theorem blockLe_antisymm_of_mem_blocks {P : Type*} [PartialOrder P] {T : Set (P × P)}
    (hT : T ∈ tol P) {B₁ B₂ : Set P} (hB₁ : B₁ ∈ blocks P T) (hB₂ : B₂ ∈ blocks P T)
    (h₁₂ : blockLe B₁ B₂) (h₂₁ : blockLe B₂ B₁) : B₁ = B₂ := by
  by_cases hneP : Nonempty P
  · by_cases hdiag : T = diagRel P
    · subst hdiag
      rw [blocks_diagRel, Set.mem_range] at hB₁ hB₂
      obtain ⟨a, rfl⟩ := hB₁
      obtain ⟨b, rfl⟩ := hB₂
      rw [blockLe_singleton_iff] at h₁₂ h₂₁
      rw [le_antisymm h₁₂ h₂₁]
    · by_cases huniv : T = Set.univ
      · subst huniv
        rw [blocks_univ, Set.mem_singleton_iff] at hB₁ hB₂
        exact hB₁.trans hB₂.symm
      · have hnt : isNontrivialTolerance T :=
          isNontrivialTolerance_def.mpr ⟨hT, hdiag, huniv⟩
        exact blockLe_antisymm_of_ordConnected
          (block_isBiDirected_and_ordConnected hnt hB₁).2
          (block_isBiDirected_and_ordConnected hnt hB₂).2 h₁₂ h₂₁
  · rw [not_nonempty_iff] at hneP
    rw [blocks_eq_singleton_empty_of_isEmpty T, Set.mem_singleton_iff] at hB₁ hB₂
    exact hB₁.trans hB₂.symm

/-- For nonempty closed intervals `[a, b]` and `[c, d]` in a poset `P` (with `a ≤ b` and `c ≤ d`),
`[a, b] ⊑ [c, d]` holds if and only if `a ≤ c` and `b ≤ d`. -/
theorem blockLe_icc_iff {P : Type*} [PartialOrder P] {a b c d : P} (hab : a ≤ b) (hcd : c ≤ d) :
    blockLe (Set.Icc a b) (Set.Icc c d) ↔ a ≤ c ∧ b ≤ d := by
  rw [blockLe_def]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨hac, hbd⟩ ↦ ?_⟩
  · obtain ⟨x, ⟨hcx, _⟩, ha_le_x⟩ := h₂ c ⟨le_rfl, hcd⟩
    obtain ⟨y, ⟨_, hyd⟩, hb_le_y⟩ := h₁ b ⟨hab, le_rfl⟩
    exact ⟨hcx.trans ha_le_x, hb_le_y.trans hyd⟩
  · refine ⟨fun x ⟨hax, hxb⟩ ↦ ⟨d, ⟨hcd, le_rfl⟩, hxb.trans hbd⟩,
      fun y ⟨hcy, hyd⟩ ↦ ⟨a, ⟨le_rfl, hab⟩, hac.trans hcy⟩⟩

end BlockOrder

/-! ### Quotient Poset `QuotientPoset` and Partial Order Structure -/

section QuotientPoset

/-- The quotient poset $\mathbf{P}/T$ of a poset `P` by a tolerance `T ∈ tol P`, whose elements
are the blocks `B ∈ blocks P T` ordered by `blockLe`. -/
@[ext]
structure QuotientPoset (P : Type*) [PartialOrder P] (T : Set (P × P)) (hT : T ∈ tol P) where
  /-- Underlying block subset of `P`. -/
  carrier : Set P
  /-- Proof that `carrier` is a block of `T`. -/
  isBlock_carrier : isBlock T carrier

section QuotientPosetAPI

variable {P : Type*} [PartialOrder P] {T : Set (P × P)} {hT : T ∈ tol P}

attribute [simp] QuotientPoset.isBlock_carrier

/-- The underlying set of any element of `QuotientPoset P T hT` belongs to `blocks P T`. -/
theorem QuotientPoset.carrier_mem_blocks (B : QuotientPoset P T hT) :
    B.carrier ∈ blocks P T :=
  mem_blocks_iff.mpr B.isBlock_carrier

/-- Projection identity for `QuotientPoset.mk`. -/
@[simp]
theorem QuotientPoset.mk_carrier (B : Set P) (hB : isBlock T B) :
    (QuotientPoset.mk B hB : QuotientPoset P T hT).carrier = B := by
  rfl

/-- `QuotientPoset.carrier` is injective. -/
theorem QuotientPoset.carrier_injective :
    Function.Injective (QuotientPoset.carrier : QuotientPoset P T hT → Set P) :=
  fun _ _ h ↦ QuotientPoset.ext h

/-- The quotient poset `QuotientPoset P T hT` is nonempty for every poset `P` and tolerance
`T ∈ tol P` (containing the empty block when `P` is empty). -/
instance instNonemptyQuotientPoset : Nonempty (QuotientPoset P T hT) := by
  by_cases hne : Nonempty P
  · obtain ⟨x⟩ := hne
    obtain ⟨B, hB, _⟩ := exists_block_mem_of_refl (isTolerance_refl (mem_tol_iff.mp hT)) x
    exact ⟨⟨B, mem_blocks_iff.mp hB⟩⟩
  · rw [not_nonempty_iff] at hne
    have hB : (∅ : Set P) ∈ blocks P T := by
      rw [blocks_eq_singleton_empty_of_isEmpty T]
      rfl
    exact ⟨⟨∅, mem_blocks_iff.mp hB⟩⟩

/-- Canonical equivalence between `QuotientPoset P T hT` and the subtype `blocks P T`. -/
def quotientPosetEquivBlocks (hT : T ∈ tol P) : QuotientPoset P T hT ≃ blocks P T where
  toFun B := ⟨B.carrier, B.carrier_mem_blocks⟩
  invFun B := ⟨B.1, mem_blocks_iff.mp B.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Evaluation of `quotientPosetEquivBlocks` on a block `B`. -/
@[simp]
theorem quotientPosetEquivBlocks_apply (B : QuotientPoset P T hT) :
    quotientPosetEquivBlocks hT B = ⟨B.carrier, B.carrier_mem_blocks⟩ := by
  rfl

/-- Evaluation of `(quotientPosetEquivBlocks hT).symm` on a subtype element `B : blocks P T`. -/
@[simp]
theorem quotientPosetEquivBlocks_symm_apply (B : blocks P T) :
    (quotientPosetEquivBlocks hT).symm B = ⟨B.1, mem_blocks_iff.mp B.2⟩ := by
  rfl

/-- Partial order on the quotient poset $\mathbf{P}/T$ induced by the block ordering `blockLe`. -/
instance instPartialOrderQuotientPoset : PartialOrder (QuotientPoset P T hT) where
  le B₁ B₂ := blockLe B₁.carrier B₂.carrier
  le_refl B := by exact blockLe_refl B.carrier
  le_trans _ _ _ h₁₂ h₂₃ := by exact blockLe_trans h₁₂ h₂₃
  le_antisymm B₁ B₂ h₁₂ h₂₁ := by
    exact QuotientPoset.ext
      (blockLe_antisymm_of_mem_blocks hT B₁.carrier_mem_blocks B₂.carrier_mem_blocks h₁₂ h₂₁)

/-- In `QuotientPoset P T hT`, `B₁ ≤ B₂` holds if and only if `blockLe B₁.carrier B₂.carrier`. -/
@[simp]
theorem QuotientPoset.le_iff {B₁ B₂ : QuotientPoset P T hT} :
    B₁ ≤ B₂ ↔ blockLe B₁.carrier B₂.carrier := by
  rfl

/-- Strict inequality in `QuotientPoset P T hT` in terms of `blockLe`. -/
theorem QuotientPoset.lt_iff {B₁ B₂ : QuotientPoset P T hT} :
    B₁ < B₂ ↔ blockLe B₁.carrier B₂.carrier ∧ ¬ blockLe B₂.carrier B₁.carrier := by
  exact lt_iff_le_not_ge

/-- The relation `blockLe` is reflexive, antisymmetric, and transitive on `blocks P T` for every
poset `P` and tolerance `T ∈ tol P`. -/
theorem isPartialOrder_blockLe_on_blocks (hT : T ∈ tol P) :
    (∀ B ∈ blocks P T, blockLe B B) ∧
      (∀ ⦃B₁ B₂ : Set P⦄, B₁ ∈ blocks P T → B₂ ∈ blocks P T →
        blockLe B₁ B₂ → blockLe B₂ B₁ → B₁ = B₂) ∧
      (∀ ⦃B₁ B₂ B₃ : Set P⦄, B₁ ∈ blocks P T → B₂ ∈ blocks P T → B₃ ∈ blocks P T →
        blockLe B₁ B₂ → blockLe B₂ B₃ → blockLe B₁ B₃) :=
  ⟨fun B _ ↦ blockLe_refl B,
    fun _ _ hB₁ hB₂ h₁₂ h₂₁ ↦ blockLe_antisymm_of_mem_blocks hT hB₁ hB₂ h₁₂ h₂₁,
    fun _ _ _ _ _ _ h₁₂ h₂₃ ↦ blockLe_trans h₁₂ h₂₃⟩

end QuotientPosetAPI

end QuotientPoset

/-! ### Czédli's Theorem and Quotient Lattice `QuotientLattice` -/

section CzedliQuotientLattice

section SupInfBlocks

variable {L : Type*} [Lattice L] {T : Set (L × L)}

private lemma latTol_of_mem_tol (hT : T ∈ tol L) : isLatticeTolerance T :=
  isTolerance_iff_isLatticeTolerance.mp (mem_tol_iff.mp hT)

private lemma refl_of_mem_tol (hT : T ∈ tol L) : isRelRefl T :=
  isTolerance_refl (mem_tol_iff.mp hT)

private lemma symm_of_mem_tol (hT : T ∈ tol L) : isRelSymm T :=
  isTolerance_symm (mem_tol_iff.mp hT)

private lemma mem_of_mem_blocks_forall_mem (hT : T ∈ tol L) {B : Set L} (hB : B ∈ blocks L T)
    {x : L} (hx : ∀ y ∈ B, (x, y) ∈ T) : x ∈ B :=
  mem_of_isBlock_of_forall_mem (mem_blocks_iff.mp hB)
    (isRelRefl_def.mp (refl_of_mem_tol hT) x)
    (fun y hy ↦ ⟨hx y hy, isRelSymm_def.mp (symm_of_mem_tol hT) (hx y hy)⟩)

/-- If a block `B ∈ blocks L T` contains all elementwise joins `b₁ ⊔ b₂` for `b₁ ∈ B₁` and
`b₂ ∈ B₂`, then every `p ∈ B` lies above `u₁ ⊔ u₂` for some `u₁ ∈ B₁` and `u₂ ∈ B₂`. -/
private lemma exists_sup_le_of_mem_block (hT : T ∈ tol L) {B₁ B₂ B : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) (hB : B ∈ blocks L T)
    (hSB : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, b₁ ⊔ b₂ ∈ B) {p : L} (hp : p ∈ B) :
    ∃ u₁ ∈ B₁, ∃ u₂ ∈ B₂, u₁ ⊔ u₂ ≤ p := by
  have hne : Nonempty L := ⟨p⟩
  obtain ⟨b₁, hb₁⟩ := block_nonempty_of_nonempty (refl_of_mem_tol hT) hB₁
  obtain ⟨b₂, hb₂⟩ := block_nonempty_of_nonempty (refl_of_mem_tol hT) hB₂
  have hu₁ : p ⊓ b₁ ∈ B₁ :=
    mem_of_mem_blocks_forall_mem hT hB₁ fun x₁ hx₁ ↦ by
      have hp_sup : (p, x₁ ⊔ b₂) ∈ T :=
        pair_mem_of_isBlock (mem_blocks_iff.mp hB) hp (hSB x₁ hx₁ b₂ hb₂)
      have hb₁_x₁ : (b₁, x₁) ∈ T := pair_mem_of_isBlock (mem_blocks_iff.mp hB₁) hb₁ hx₁
      have h := isLatticeTolerance_inf (latTol_of_mem_tol hT) hp_sup hb₁_x₁
      rwa [inf_comm (x₁ ⊔ b₂) x₁, inf_sup_self] at h
  have hu₂ : p ⊓ b₂ ∈ B₂ :=
    mem_of_mem_blocks_forall_mem hT hB₂ fun x₂ hx₂ ↦ by
      have hp_sup : (p, b₁ ⊔ x₂) ∈ T :=
        pair_mem_of_isBlock (mem_blocks_iff.mp hB) hp (hSB b₁ hb₁ x₂ hx₂)
      have hb₂_x₂ : (b₂, x₂) ∈ T := pair_mem_of_isBlock (mem_blocks_iff.mp hB₂) hb₂ hx₂
      have h := isLatticeTolerance_inf (latTol_of_mem_tol hT) hp_sup hb₂_x₂
      rwa [sup_comm b₁ x₂, inf_comm (x₂ ⊔ b₁) x₂, inf_sup_self] at h
  exact ⟨p ⊓ b₁, hu₁, p ⊓ b₂, hu₂, sup_le inf_le_left inf_le_left⟩

/-- Dual lower-bound lemma for meet blocks: if a block `B ∈ blocks L T` contains all elementwise
meets `b₁ ⊓ b₂` for `b₁ ∈ B₁` and `b₂ ∈ B₂`, then every `p ∈ B` lies below `u₁ ⊓ u₂` for some
`u₁ ∈ B₁` and `u₂ ∈ B₂`. -/
private lemma exists_le_inf_of_mem_block (hT : T ∈ tol L) {B₁ B₂ B : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) (hB : B ∈ blocks L T)
    (hSB : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, b₁ ⊓ b₂ ∈ B) {p : L} (hp : p ∈ B) :
    ∃ u₁ ∈ B₁, ∃ u₂ ∈ B₂, p ≤ u₁ ⊓ u₂ := by
  have hne : Nonempty L := ⟨p⟩
  obtain ⟨b₁, hb₁⟩ := block_nonempty_of_nonempty (refl_of_mem_tol hT) hB₁
  obtain ⟨b₂, hb₂⟩ := block_nonempty_of_nonempty (refl_of_mem_tol hT) hB₂
  have hu₁ : p ⊔ b₁ ∈ B₁ :=
    mem_of_mem_blocks_forall_mem hT hB₁ fun x₁ hx₁ ↦ by
      have hp_inf : (p, x₁ ⊓ b₂) ∈ T :=
        pair_mem_of_isBlock (mem_blocks_iff.mp hB) hp (hSB x₁ hx₁ b₂ hb₂)
      have hb₁_x₁ : (b₁, x₁) ∈ T := pair_mem_of_isBlock (mem_blocks_iff.mp hB₁) hb₁ hx₁
      have h := isLatticeTolerance_sup (latTol_of_mem_tol hT) hp_inf hb₁_x₁
      rwa [sup_comm (x₁ ⊓ b₂) x₁, sup_inf_self] at h
  have hu₂ : p ⊔ b₂ ∈ B₂ :=
    mem_of_mem_blocks_forall_mem hT hB₂ fun x₂ hx₂ ↦ by
      have hp_inf : (p, b₁ ⊓ x₂) ∈ T :=
        pair_mem_of_isBlock (mem_blocks_iff.mp hB) hp (hSB b₁ hb₁ x₂ hx₂)
      have hb₂_x₂ : (b₂, x₂) ∈ T := pair_mem_of_isBlock (mem_blocks_iff.mp hB₂) hb₂ hx₂
      have h := isLatticeTolerance_sup (latTol_of_mem_tol hT) hp_inf hb₂_x₂
      rwa [inf_comm b₁ x₂, sup_comm (x₂ ⊓ b₁) x₂, sup_inf_self] at h
  exact ⟨p ⊔ b₁, hu₁, p ⊔ b₂, hu₂, le_inf le_sup_left le_sup_left⟩

/-- Czédli's existence and uniqueness theorem for join blocks: for any tolerance `T ∈ tol L` on a
lattice `L` and any two blocks `B₁, B₂ ∈ blocks L T`, there exists a unique block
`B₃ ∈ blocks L T` containing `b₁ ⊔ b₂` for all `b₁ ∈ B₁` and `b₂ ∈ B₂`. -/
theorem existsUnique_sup_block (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    ∃! B₃ : Set L, B₃ ∈ blocks L T ∧ ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, b₁ ⊔ b₂ ∈ B₃ := by
  let S : Set L := {w | ∃ b₁ ∈ B₁, ∃ b₂ ∈ B₂, b₁ ⊔ b₂ = w}
  have hST : S ×ˢ S ⊆ T := by
    rintro ⟨w, w'⟩ ⟨⟨b₁, hb₁, b₂, hb₂, rfl⟩, ⟨b₁', hb₁', b₂', hb₂', rfl⟩⟩
    exact isLatticeTolerance_sup (latTol_of_mem_tol hT)
      (pair_mem_of_isBlock (mem_blocks_iff.mp hB₁) hb₁ hb₁')
      (pair_mem_of_isBlock (mem_blocks_iff.mp hB₂) hb₂ hb₂')
  obtain ⟨B₃, hB₃, hSB₃⟩ := exists_block_superset hST
  have hB₃_sup : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, b₁ ⊔ b₂ ∈ B₃ :=
    fun b₁ hb₁ b₂ hb₂ ↦ hSB₃ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  refine ⟨B₃, ⟨hB₃, hB₃_sup⟩, ?_⟩
  rintro B₃' ⟨hB₃', hB₃'_sup⟩
  refine eq_of_mem_blocks_of_subset hB₃' hB₃ fun q hq ↦ ?_
  refine mem_of_mem_blocks_forall_mem hT hB₃ fun p hp ↦ ?_
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_le_q⟩ :=
    exists_sup_le_of_mem_block hT hB₁ hB₂ hB₃' hB₃'_sup hq
  obtain ⟨v₁, hv₁, v₂, hv₂, hv_le_p⟩ :=
    exists_sup_le_of_mem_block hT hB₁ hB₂ hB₃ hB₃_sup hp
  let s₀ : L := (u₁ ⊓ v₁) ⊔ (u₂ ⊓ v₂)
  have hw₁ : u₁ ⊓ v₁ ∈ B₁ := inf_mem_of_mem_blocks hT hB₁ hu₁ hv₁
  have hw₂ : u₂ ⊓ v₂ ∈ B₂ := inf_mem_of_mem_blocks hT hB₂ hu₂ hv₂
  have hs₀_q : (s₀, q) ∈ T :=
    pair_mem_of_isBlock (mem_blocks_iff.mp hB₃') (hB₃'_sup _ hw₁ _ hw₂) hq
  have hs₀_p : (s₀, p) ∈ T :=
    pair_mem_of_isBlock (mem_blocks_iff.mp hB₃) (hB₃_sup _ hw₁ _ hw₂) hp
  have hs₀_qp : (s₀, q ⊔ p) ∈ T := by
    simpa only [sup_idem] using isLatticeTolerance_sup (latTol_of_mem_tol hT) hs₀_q hs₀_p
  have hs₀_le_q : s₀ ≤ q := (sup_le_sup inf_le_left inf_le_left).trans hu_le_q
  have hs₀_le_p : s₀ ≤ p := (sup_le_sup inf_le_right inf_le_right).trans hv_le_p
  exact icc_prod_subset_of_mem hT hs₀_qp ⟨⟨hs₀_le_q, le_sup_left⟩, ⟨hs₀_le_p, le_sup_right⟩⟩

/-- Czédli's existence and uniqueness theorem for meet blocks: for any tolerance `T ∈ tol L` on a
lattice `L` and any two blocks `B₁, B₂ ∈ blocks L T`, there exists a unique block
`B₄ ∈ blocks L T` containing `b₁ ⊓ b₂` for all `b₁ ∈ B₁` and `b₂ ∈ B₂`. -/
theorem existsUnique_inf_block (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    ∃! B₄ : Set L, B₄ ∈ blocks L T ∧ ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, b₁ ⊓ b₂ ∈ B₄ := by
  let S : Set L := {w | ∃ b₁ ∈ B₁, ∃ b₂ ∈ B₂, b₁ ⊓ b₂ = w}
  have hST : S ×ˢ S ⊆ T := by
    rintro ⟨w, w'⟩ ⟨⟨b₁, hb₁, b₂, hb₂, rfl⟩, ⟨b₁', hb₁', b₂', hb₂', rfl⟩⟩
    exact isLatticeTolerance_inf (latTol_of_mem_tol hT)
      (pair_mem_of_isBlock (mem_blocks_iff.mp hB₁) hb₁ hb₁')
      (pair_mem_of_isBlock (mem_blocks_iff.mp hB₂) hb₂ hb₂')
  obtain ⟨B₄, hB₄, hSB₄⟩ := exists_block_superset hST
  have hB₄_inf : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, b₁ ⊓ b₂ ∈ B₄ :=
    fun b₁ hb₁ b₂ hb₂ ↦ hSB₄ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  refine ⟨B₄, ⟨hB₄, hB₄_inf⟩, ?_⟩
  rintro B₄' ⟨hB₄', hB₄'_inf⟩
  refine eq_of_mem_blocks_of_subset hB₄' hB₄ fun q hq ↦ ?_
  refine mem_of_mem_blocks_forall_mem hT hB₄ fun p hp ↦ ?_
  obtain ⟨u₁, hu₁, u₂, hu₂, hq_le_u⟩ :=
    exists_le_inf_of_mem_block hT hB₁ hB₂ hB₄' hB₄'_inf hq
  obtain ⟨v₁, hv₁, v₂, hv₂, hp_le_v⟩ :=
    exists_le_inf_of_mem_block hT hB₁ hB₂ hB₄ hB₄_inf hp
  let s₀ : L := (u₁ ⊔ v₁) ⊓ (u₂ ⊔ v₂)
  have hw₁ : u₁ ⊔ v₁ ∈ B₁ := sup_mem_of_mem_blocks hT hB₁ hu₁ hv₁
  have hw₂ : u₂ ⊔ v₂ ∈ B₂ := sup_mem_of_mem_blocks hT hB₂ hu₂ hv₂
  have hq_s₀ : (q, s₀) ∈ T :=
    pair_mem_of_isBlock (mem_blocks_iff.mp hB₄') hq (hB₄'_inf _ hw₁ _ hw₂)
  have hp_s₀ : (p, s₀) ∈ T :=
    pair_mem_of_isBlock (mem_blocks_iff.mp hB₄) hp (hB₄_inf _ hw₁ _ hw₂)
  have hqp_s₀ : (q ⊓ p, s₀) ∈ T := by
    simpa only [inf_idem] using isLatticeTolerance_inf (latTol_of_mem_tol hT) hq_s₀ hp_s₀
  have hq_le_s₀ : q ≤ s₀ := hq_le_u.trans (inf_le_inf le_sup_left le_sup_left)
  have hp_le_s₀ : p ≤ s₀ := hp_le_v.trans (inf_le_inf le_sup_right le_sup_right)
  exact icc_prod_subset_of_mem hT hqp_s₀ ⟨⟨inf_le_left, hq_le_s₀⟩, ⟨inf_le_right, hp_le_s₀⟩⟩

/-- The unique join block $B_1 \vee B_2 \in L/T$ containing all joins `b₁ ⊔ b₂` for `b₁ ∈ B₁` and
`b₂ ∈ B₂`. -/
noncomputable def supBlock (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) : Set L :=
  (existsUnique_sup_block hT hB₁ hB₂).choose

/-- Unfolding definition of `supBlock`. -/
theorem supBlock_def (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    supBlock hT hB₁ hB₂ = (existsUnique_sup_block hT hB₁ hB₂).choose := by
  rfl

/-- `supBlock hT hB₁ hB₂` is a block of `T`. -/
theorem supBlock_mem_blocks (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    supBlock hT hB₁ hB₂ ∈ blocks L T := by
  exact (existsUnique_sup_block hT hB₁ hB₂).choose_spec.1.1

/-- `isBlock` form of `supBlock_mem_blocks`. -/
@[simp]
theorem isBlock_supBlock (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    isBlock T (supBlock hT hB₁ hB₂) :=
  mem_blocks_iff.mp (supBlock_mem_blocks hT hB₁ hB₂)

/-- Every elementwise join `b₁ ⊔ b₂` with `b₁ ∈ B₁` and `b₂ ∈ B₂` belongs to
`supBlock hT hB₁ hB₂`. -/
theorem supBlock_spec (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) {b₁ b₂ : L}
    (hb₁ : b₁ ∈ B₁) (hb₂ : b₂ ∈ B₂) :
    b₁ ⊔ b₂ ∈ supBlock hT hB₁ hB₂ := by
  exact (existsUnique_sup_block hT hB₁ hB₂).choose_spec.1.2 b₁ hb₁ b₂ hb₂

/-- Uniqueness characterization of `supBlock`: any block `B ∈ blocks L T` containing `b₁ ⊔ b₂`
for all `b₁ ∈ B₁` and `b₂ ∈ B₂` equals `supBlock hT hB₁ hB₂`. -/
theorem supBlock_unique (hT : T ∈ tol L) {B₁ B₂ B : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) (hB : B ∈ blocks L T)
    (hsup : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, b₁ ⊔ b₂ ∈ B) :
    B = supBlock hT hB₁ hB₂ := by
  exact (existsUnique_sup_block hT hB₁ hB₂).choose_spec.2 B ⟨hB, hsup⟩

/-- The unique meet block $B_1 \wedge B_2 \in L/T$ containing all meets `b₁ ⊓ b₂` for `b₁ ∈ B₁`
and `b₂ ∈ B₂`. -/
noncomputable def infBlock (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) : Set L :=
  (existsUnique_inf_block hT hB₁ hB₂).choose

/-- Unfolding definition of `infBlock`. -/
theorem infBlock_def (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    infBlock hT hB₁ hB₂ = (existsUnique_inf_block hT hB₁ hB₂).choose := by
  rfl

/-- `infBlock hT hB₁ hB₂` is a block of `T`. -/
theorem infBlock_mem_blocks (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    infBlock hT hB₁ hB₂ ∈ blocks L T := by
  exact (existsUnique_inf_block hT hB₁ hB₂).choose_spec.1.1

/-- `isBlock` form of `infBlock_mem_blocks`. -/
@[simp]
theorem isBlock_infBlock (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    isBlock T (infBlock hT hB₁ hB₂) :=
  mem_blocks_iff.mp (infBlock_mem_blocks hT hB₁ hB₂)

/-- Every elementwise meet `b₁ ⊓ b₂` with `b₁ ∈ B₁` and `b₂ ∈ B₂` belongs to
`infBlock hT hB₁ hB₂`. -/
theorem infBlock_spec (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) {b₁ b₂ : L}
    (hb₁ : b₁ ∈ B₁) (hb₂ : b₂ ∈ B₂) :
    b₁ ⊓ b₂ ∈ infBlock hT hB₁ hB₂ := by
  exact (existsUnique_inf_block hT hB₁ hB₂).choose_spec.1.2 b₁ hb₁ b₂ hb₂

/-- Uniqueness characterization of `infBlock`: any block `B ∈ blocks L T` containing `b₁ ⊓ b₂`
for all `b₁ ∈ B₁` and `b₂ ∈ B₂` equals `infBlock hT hB₁ hB₂`. -/
theorem infBlock_unique (hT : T ∈ tol L) {B₁ B₂ B : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) (hB : B ∈ blocks L T)
    (hinf : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, b₁ ⊓ b₂ ∈ B) :
    B = infBlock hT hB₁ hB₂ := by
  exact (existsUnique_inf_block hT hB₁ hB₂).choose_spec.2 B ⟨hB, hinf⟩

/-- `B₁` is bounded above by `supBlock hT hB₁ hB₂` under `blockLe`. -/
theorem blockLe_left_supBlock (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    blockLe B₁ (supBlock hT hB₁ hB₂) := by
  refine ⟨fun b₁ hb₁ ↦ ?_, fun b₃ hb₃ ↦ ?_⟩
  · have hne : Nonempty L := ⟨b₁⟩
    obtain ⟨b₂, hb₂⟩ := block_nonempty_of_nonempty (refl_of_mem_tol hT) hB₂
    exact ⟨b₁ ⊔ b₂, supBlock_spec hT hB₁ hB₂ hb₁ hb₂, le_sup_left⟩
  · obtain ⟨u₁, hu₁, u₂, _, hu_le⟩ :=
      exists_sup_le_of_mem_block hT hB₁ hB₂ (supBlock_mem_blocks hT hB₁ hB₂)
        (fun _ hb₁ _ hb₂ ↦ supBlock_spec hT hB₁ hB₂ hb₁ hb₂) hb₃
    exact ⟨u₁, hu₁, le_sup_left.trans hu_le⟩

/-- `B₂` is bounded above by `supBlock hT hB₁ hB₂` under `blockLe`. -/
theorem blockLe_right_supBlock (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    blockLe B₂ (supBlock hT hB₁ hB₂) := by
  refine ⟨fun b₂ hb₂ ↦ ?_, fun b₃ hb₃ ↦ ?_⟩
  · have hne : Nonempty L := ⟨b₂⟩
    obtain ⟨b₁, hb₁⟩ := block_nonempty_of_nonempty (refl_of_mem_tol hT) hB₁
    exact ⟨b₁ ⊔ b₂, supBlock_spec hT hB₁ hB₂ hb₁ hb₂, le_sup_right⟩
  · obtain ⟨u₁, _, u₂, hu₂, hu_le⟩ :=
      exists_sup_le_of_mem_block hT hB₁ hB₂ (supBlock_mem_blocks hT hB₁ hB₂)
        (fun _ hb₁ _ hb₂ ↦ supBlock_spec hT hB₁ hB₂ hb₁ hb₂) hb₃
    exact ⟨u₂, hu₂, le_sup_right.trans hu_le⟩

/-- Least-upper-bound universal property of `supBlock` with respect to `blockLe` on
`blocks L T`. -/
theorem blockLe_supBlock_iff (hT : T ∈ tol L) {B₁ B₂ C : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) (hC : C ∈ blocks L T) :
    blockLe (supBlock hT hB₁ hB₂) C ↔ blockLe B₁ C ∧ blockLe B₂ C := by
  refine ⟨fun h ↦ ⟨blockLe_trans (blockLe_left_supBlock hT hB₁ hB₂) h,
    blockLe_trans (blockLe_right_supBlock hT hB₁ hB₂) h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  refine ⟨fun b₃ hb₃ ↦ ?_, fun c hc ↦ ?_⟩
  · have hne : Nonempty L := ⟨b₃⟩
    obtain ⟨c₀, hc₀⟩ := block_nonempty_of_nonempty (refl_of_mem_tol hT) hC
    have hmem : b₃ ⊔ c₀ ∈ C :=
      mem_of_mem_blocks_forall_mem hT hC fun z hz ↦ by
        obtain ⟨b₁', hb₁', hb₁'z⟩ := h₁.2 z hz
        obtain ⟨b₂', hb₂', hb₂'z⟩ := h₂.2 z hz
        have hb₃_s : (b₃, b₁' ⊔ b₂') ∈ T :=
          pair_mem_of_isBlock (isBlock_supBlock hT hB₁ hB₂) hb₃
            (supBlock_spec hT hB₁ hB₂ hb₁' hb₂')
        have hc₀_z : (c₀, z) ∈ T := pair_mem_of_isBlock (mem_blocks_iff.mp hC) hc₀ hz
        have hsup := isLatticeTolerance_sup (latTol_of_mem_tol hT) hb₃_s hc₀_z
        rwa [sup_eq_right.mpr (sup_le hb₁'z hb₂'z)] at hsup
    exact ⟨b₃ ⊔ c₀, hmem, le_sup_left⟩
  · obtain ⟨b₁', hb₁', hb₁'c⟩ := h₁.2 c hc
    obtain ⟨b₂', hb₂', hb₂'c⟩ := h₂.2 c hc
    exact ⟨b₁' ⊔ b₂', supBlock_spec hT hB₁ hB₂ hb₁' hb₂', sup_le hb₁'c hb₂'c⟩

/-- `infBlock hT hB₁ hB₂` is bounded above by `B₁` under `blockLe`. -/
theorem blockLe_infBlock_left (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    blockLe (infBlock hT hB₁ hB₂) B₁ := by
  refine ⟨fun b₄ hb₄ ↦ ?_, fun b₁ hb₁ ↦ ?_⟩
  · obtain ⟨u₁, hu₁, _, _, hle_u⟩ :=
      exists_le_inf_of_mem_block hT hB₁ hB₂ (infBlock_mem_blocks hT hB₁ hB₂)
        (fun _ hb₁ _ hb₂ ↦ infBlock_spec hT hB₁ hB₂ hb₁ hb₂) hb₄
    exact ⟨u₁, hu₁, hle_u.trans inf_le_left⟩
  · have hne : Nonempty L := ⟨b₁⟩
    obtain ⟨b₂, hb₂⟩ := block_nonempty_of_nonempty (refl_of_mem_tol hT) hB₂
    exact ⟨b₁ ⊓ b₂, infBlock_spec hT hB₁ hB₂ hb₁ hb₂, inf_le_left⟩

/-- `infBlock hT hB₁ hB₂` is bounded above by `B₂` under `blockLe`. -/
theorem blockLe_infBlock_right (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    blockLe (infBlock hT hB₁ hB₂) B₂ := by
  refine ⟨fun b₄ hb₄ ↦ ?_, fun b₂ hb₂ ↦ ?_⟩
  · obtain ⟨_, _, u₂, hu₂, hle_u⟩ :=
      exists_le_inf_of_mem_block hT hB₁ hB₂ (infBlock_mem_blocks hT hB₁ hB₂)
        (fun _ hb₁ _ hb₂ ↦ infBlock_spec hT hB₁ hB₂ hb₁ hb₂) hb₄
    exact ⟨u₂, hu₂, hle_u.trans inf_le_right⟩
  · have hne : Nonempty L := ⟨b₂⟩
    obtain ⟨b₁, hb₁⟩ := block_nonempty_of_nonempty (refl_of_mem_tol hT) hB₁
    exact ⟨b₁ ⊓ b₂, infBlock_spec hT hB₁ hB₂ hb₁ hb₂, inf_le_right⟩

/-- Greatest-lower-bound universal property of `infBlock` with respect to `blockLe` on
`blocks L T`. -/
theorem blockLe_infBlock_iff (hT : T ∈ tol L) {B₁ B₂ C : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) (hC : C ∈ blocks L T) :
    blockLe C (infBlock hT hB₁ hB₂) ↔ blockLe C B₁ ∧ blockLe C B₂ := by
  refine ⟨fun h ↦ ⟨blockLe_trans h (blockLe_infBlock_left hT hB₁ hB₂),
    blockLe_trans h (blockLe_infBlock_right hT hB₁ hB₂)⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  refine ⟨fun c hc ↦ ?_, fun b₄ hb₄ ↦ ?_⟩
  · obtain ⟨b₁', hb₁', hcb₁'⟩ := h₁.1 c hc
    obtain ⟨b₂', hb₂', hcb₂'⟩ := h₂.1 c hc
    exact ⟨b₁' ⊓ b₂', infBlock_spec hT hB₁ hB₂ hb₁' hb₂', le_inf hcb₁' hcb₂'⟩
  · have hne : Nonempty L := ⟨b₄⟩
    obtain ⟨c₀, hc₀⟩ := block_nonempty_of_nonempty (refl_of_mem_tol hT) hC
    have hmem : c₀ ⊓ b₄ ∈ C :=
      mem_of_mem_blocks_forall_mem hT hC fun z hz ↦ by
        obtain ⟨b₁', hb₁', hzb₁'⟩ := h₁.1 z hz
        obtain ⟨b₂', hb₂', hzb₂'⟩ := h₂.1 z hz
        have hc₀_z : (c₀, z) ∈ T := pair_mem_of_isBlock (mem_blocks_iff.mp hC) hc₀ hz
        have hb₄_s : (b₄, b₁' ⊓ b₂') ∈ T :=
          pair_mem_of_isBlock (isBlock_infBlock hT hB₁ hB₂) hb₄
            (infBlock_spec hT hB₁ hB₂ hb₁' hb₂')
        have hinf := isLatticeTolerance_inf (latTol_of_mem_tol hT) hc₀_z hb₄_s
        rwa [inf_eq_left.mpr (le_inf hzb₁' hzb₂')] at hinf
    exact ⟨c₀ ⊓ b₄, hmem, inf_le_right⟩

/-- `supBlock hT hB₁ hB₂` is the least upper bound of `{B₁, B₂}` in `(blocks L T, blockLe)`:
it bounds both `B₁` and `B₂` above under `blockLe`, and lies below every block `C ∈ blocks L T`
that bounds both `B₁` and `B₂` above. -/
theorem isLUB_supBlock_on_blocks (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    blockLe B₁ (supBlock hT hB₁ hB₂) ∧ blockLe B₂ (supBlock hT hB₁ hB₂) ∧
      ∀ ⦃C : Set L⦄, C ∈ blocks L T → blockLe B₁ C → blockLe B₂ C →
        blockLe (supBlock hT hB₁ hB₂) C :=
  ⟨blockLe_left_supBlock hT hB₁ hB₂, blockLe_right_supBlock hT hB₁ hB₂,
    fun _ hC h₁ h₂ ↦ (blockLe_supBlock_iff hT hB₁ hB₂ hC).mpr ⟨h₁, h₂⟩⟩

/-- `infBlock hT hB₁ hB₂` is the greatest lower bound of `{B₁, B₂}` in `(blocks L T, blockLe)`:
it bounds both `B₁` and `B₂` below under `blockLe`, and lies above every block `C ∈ blocks L T`
that bounds both `B₁` and `B₂` below. -/
theorem isGLB_infBlock_on_blocks (hT : T ∈ tol L) {B₁ B₂ : Set L}
    (hB₁ : B₁ ∈ blocks L T) (hB₂ : B₂ ∈ blocks L T) :
    blockLe (infBlock hT hB₁ hB₂) B₁ ∧ blockLe (infBlock hT hB₁ hB₂) B₂ ∧
      ∀ ⦃C : Set L⦄, C ∈ blocks L T → blockLe C B₁ → blockLe C B₂ →
        blockLe C (infBlock hT hB₁ hB₂) :=
  ⟨blockLe_infBlock_left hT hB₁ hB₂, blockLe_infBlock_right hT hB₁ hB₂,
    fun _ hC h₁ h₂ ↦ (blockLe_infBlock_iff hT hB₁ hB₂ hC).mpr ⟨h₁, h₂⟩⟩

end SupInfBlocks

/-- Czédli's quotient lattice $(L/T, \vee, \wedge)$ of a lattice `L` by a tolerance `T ∈ tol L`,
whose elements are the blocks of `T` equipped with the algebraic join and meet operations
`supBlock` and `infBlock`. -/
@[ext]
structure QuotientLattice (L : Type*) [Lattice L] (T : Set (L × L)) (hT : T ∈ tol L) where
  /-- Underlying block subset of `L`. -/
  carrier : Set L
  /-- Proof that `carrier` is a block of `T`. -/
  isBlock_carrier : isBlock T carrier

section QuotientLatticeAPI

variable {L : Type*} [Lattice L] {T : Set (L × L)} {hT : T ∈ tol L}

attribute [simp] QuotientLattice.isBlock_carrier

/-- The underlying set of any element of `QuotientLattice L T hT` belongs to `blocks L T`. -/
theorem QuotientLattice.carrier_mem_blocks (B : QuotientLattice L T hT) :
    B.carrier ∈ blocks L T :=
  mem_blocks_iff.mpr B.isBlock_carrier

/-- Projection identity for `QuotientLattice.mk`. -/
@[simp]
theorem QuotientLattice.mk_carrier (B : Set L) (hB : isBlock T B) :
    (QuotientLattice.mk B hB : QuotientLattice L T hT).carrier = B := by
  rfl

/-- `QuotientLattice.carrier` is injective. -/
theorem QuotientLattice.carrier_injective :
    Function.Injective (QuotientLattice.carrier : QuotientLattice L T hT → Set L) :=
  fun _ _ h ↦ QuotientLattice.ext h

/-- The quotient lattice `QuotientLattice L T hT` is nonempty for every lattice `L` and tolerance
`T ∈ tol L`. -/
instance instNonemptyQuotientLattice : Nonempty (QuotientLattice L T hT) := by
  by_cases hne : Nonempty L
  · obtain ⟨x⟩ := hne
    obtain ⟨B, hB, _⟩ := exists_block_mem_of_refl (isTolerance_refl (mem_tol_iff.mp hT)) x
    exact ⟨⟨B, mem_blocks_iff.mp hB⟩⟩
  · rw [not_nonempty_iff] at hne
    have hB : (∅ : Set L) ∈ blocks L T := by
      rw [blocks_eq_singleton_empty_of_isEmpty T]
      rfl
    exact ⟨⟨∅, mem_blocks_iff.mp hB⟩⟩

/-- Canonical equivalence between `QuotientLattice L T hT` and the subtype `blocks L T`. -/
def quotientLatticeEquivBlocks (hT : T ∈ tol L) : QuotientLattice L T hT ≃ blocks L T where
  toFun B := ⟨B.carrier, B.carrier_mem_blocks⟩
  invFun B := ⟨B.1, mem_blocks_iff.mp B.2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Evaluation of `quotientLatticeEquivBlocks` on a block `B`. -/
@[simp]
theorem quotientLatticeEquivBlocks_apply (B : QuotientLattice L T hT) :
    quotientLatticeEquivBlocks hT B = ⟨B.carrier, B.carrier_mem_blocks⟩ := by
  rfl

/-- Evaluation of `(quotientLatticeEquivBlocks hT).symm` on a subtype element `B : blocks L T`. -/
@[simp]
theorem quotientLatticeEquivBlocks_symm_apply (B : blocks L T) :
    (quotientLatticeEquivBlocks hT).symm B = ⟨B.1, mem_blocks_iff.mp B.2⟩ := by
  rfl

/-- Join operation `B₁ ⊔ B₂` on `QuotientLattice L T hT` given by Czédli's `supBlock`. -/
noncomputable instance instMaxQuotientLattice : Max (QuotientLattice L T hT) where
  max B₁ B₂ :=
    ⟨supBlock hT B₁.carrier_mem_blocks B₂.carrier_mem_blocks,
      isBlock_supBlock hT B₁.carrier_mem_blocks B₂.carrier_mem_blocks⟩

/-- Meet operation `B₁ ⊓ B₂` on `QuotientLattice L T hT` given by Czédli's `infBlock`. -/
noncomputable instance instMinQuotientLattice : Min (QuotientLattice L T hT) where
  min B₁ B₂ :=
    ⟨infBlock hT B₁.carrier_mem_blocks B₂.carrier_mem_blocks,
      isBlock_infBlock hT B₁.carrier_mem_blocks B₂.carrier_mem_blocks⟩

/-- Underlying carrier of `B₁ ⊔ B₂` in `QuotientLattice L T hT`. -/
@[simp]
theorem QuotientLattice.carrier_sup (B₁ B₂ : QuotientLattice L T hT) :
    (B₁ ⊔ B₂).carrier = supBlock hT B₁.carrier_mem_blocks B₂.carrier_mem_blocks := by
  rfl

/-- Underlying carrier of `B₁ ⊓ B₂` in `QuotientLattice L T hT`. -/
@[simp]
theorem QuotientLattice.carrier_inf (B₁ B₂ : QuotientLattice L T hT) :
    (B₁ ⊓ B₂).carrier = infBlock hT B₁.carrier_mem_blocks B₂.carrier_mem_blocks := by
  rfl

/-- Every elementwise join `b₁ ⊔ b₂` (`b₁ ∈ B₁.carrier`, `b₂ ∈ B₂.carrier`) belongs to
`(B₁ ⊔ B₂).carrier`. -/
theorem QuotientLattice.sup_mem_carrier_sup {B₁ B₂ : QuotientLattice L T hT} {b₁ b₂ : L}
    (hb₁ : b₁ ∈ B₁.carrier) (hb₂ : b₂ ∈ B₂.carrier) :
    b₁ ⊔ b₂ ∈ (B₁ ⊔ B₂).carrier := by
  exact supBlock_spec hT B₁.carrier_mem_blocks B₂.carrier_mem_blocks hb₁ hb₂

/-- Every elementwise meet `b₁ ⊓ b₂` (`b₁ ∈ B₁.carrier`, `b₂ ∈ B₂.carrier`) belongs to
`(B₁ ⊓ B₂).carrier`. -/
theorem QuotientLattice.inf_mem_carrier_inf {B₁ B₂ : QuotientLattice L T hT} {b₁ b₂ : L}
    (hb₁ : b₁ ∈ B₁.carrier) (hb₂ : b₂ ∈ B₂.carrier) :
    b₁ ⊓ b₂ ∈ (B₁ ⊓ B₂).carrier := by
  exact infBlock_spec hT B₁.carrier_mem_blocks B₂.carrier_mem_blocks hb₁ hb₂

/-- A block `B : QuotientLattice L T hT` equals `B₁ ⊔ B₂` if and only if `B.carrier` contains
`b₁ ⊔ b₂` for all `b₁ ∈ B₁.carrier` and `b₂ ∈ B₂.carrier`. -/
theorem QuotientLattice.eq_sup_iff {B₁ B₂ B : QuotientLattice L T hT} :
    B = B₁ ⊔ B₂ ↔ ∀ b₁ ∈ B₁.carrier, ∀ b₂ ∈ B₂.carrier, b₁ ⊔ b₂ ∈ B.carrier := by
  exact ⟨fun h ↦ h ▸ fun _ hb₁ _ hb₂ ↦ QuotientLattice.sup_mem_carrier_sup hb₁ hb₂,
    fun h ↦ QuotientLattice.ext
      (supBlock_unique hT B₁.carrier_mem_blocks B₂.carrier_mem_blocks B.carrier_mem_blocks h)⟩

/-- A block `B : QuotientLattice L T hT` equals `B₁ ⊓ B₂` if and only if `B.carrier` contains
`b₁ ⊓ b₂` for all `b₁ ∈ B₁.carrier` and `b₂ ∈ B₂.carrier`. -/
theorem QuotientLattice.eq_inf_iff {B₁ B₂ B : QuotientLattice L T hT} :
    B = B₁ ⊓ B₂ ↔ ∀ b₁ ∈ B₁.carrier, ∀ b₂ ∈ B₂.carrier, b₁ ⊓ b₂ ∈ B.carrier := by
  exact ⟨fun h ↦ h ▸ fun _ hb₁ _ hb₂ ↦ QuotientLattice.inf_mem_carrier_inf hb₁ hb₂,
    fun h ↦ QuotientLattice.ext
      (infBlock_unique hT B₁.carrier_mem_blocks B₂.carrier_mem_blocks B.carrier_mem_blocks h)⟩

private lemma eq_of_forall_blockLe_iff_right {X Y : QuotientLattice L T hT}
    (h : ∀ Z : QuotientLattice L T hT,
      blockLe X.carrier Z.carrier ↔ blockLe Y.carrier Z.carrier) : X = Y :=
  QuotientLattice.ext
    (blockLe_antisymm_of_mem_blocks hT X.carrier_mem_blocks Y.carrier_mem_blocks
      ((h Y).mpr (blockLe_refl Y.carrier)) ((h X).mp (blockLe_refl X.carrier)))

private lemma eq_of_forall_blockLe_iff_left {X Y : QuotientLattice L T hT}
    (h : ∀ Z : QuotientLattice L T hT,
      blockLe Z.carrier X.carrier ↔ blockLe Z.carrier Y.carrier) : X = Y :=
  QuotientLattice.ext
    (blockLe_antisymm_of_mem_blocks hT X.carrier_mem_blocks Y.carrier_mem_blocks
      ((h X).mp (blockLe_refl X.carrier)) ((h Y).mpr (blockLe_refl Y.carrier)))

/-- Algebraic `Lattice` structure on `QuotientLattice L T hT` constructed from Czédli's block join
and meet operations via `Lattice.mk'`, so that `B₁ ≤ B₂` is defined algebraically by
`B₁ ⊔ B₂ = B₂`. -/
noncomputable instance instLatticeQuotientLattice : Lattice (QuotientLattice L T hT) :=
  Lattice.mk'
    (by
      intro A B
      exact eq_of_forall_blockLe_iff_right fun Z ↦ by
        simp only [QuotientLattice.carrier_sup,
          blockLe_supBlock_iff hT _ _ Z.carrier_mem_blocks, and_comm])
    (by
      intro A B C
      exact eq_of_forall_blockLe_iff_right fun Z ↦ by
        simp only [QuotientLattice.carrier_sup,
          blockLe_supBlock_iff hT _ _ Z.carrier_mem_blocks, and_assoc])
    (by
      intro A B
      exact eq_of_forall_blockLe_iff_left fun Z ↦ by
        simp only [QuotientLattice.carrier_inf,
          blockLe_infBlock_iff hT _ _ Z.carrier_mem_blocks, and_comm])
    (by
      intro A B C
      exact eq_of_forall_blockLe_iff_left fun Z ↦ by
        simp only [QuotientLattice.carrier_inf,
          blockLe_infBlock_iff hT _ _ Z.carrier_mem_blocks, and_assoc])
    (by
      intro A B
      exact QuotientLattice.ext
        (blockLe_antisymm_of_mem_blocks hT (A ⊔ A ⊓ B).carrier_mem_blocks A.carrier_mem_blocks
          ((blockLe_supBlock_iff hT A.carrier_mem_blocks (A ⊓ B).carrier_mem_blocks
              A.carrier_mem_blocks).mpr
            ⟨blockLe_refl A.carrier,
              blockLe_infBlock_left hT A.carrier_mem_blocks B.carrier_mem_blocks⟩)
          (blockLe_left_supBlock hT A.carrier_mem_blocks (A ⊓ B).carrier_mem_blocks)))
    (by
      intro A B
      exact QuotientLattice.ext
        (blockLe_antisymm_of_mem_blocks hT (A ⊓ (A ⊔ B)).carrier_mem_blocks A.carrier_mem_blocks
          (blockLe_infBlock_left hT A.carrier_mem_blocks (A ⊔ B).carrier_mem_blocks)
          ((blockLe_infBlock_iff hT A.carrier_mem_blocks (A ⊔ B).carrier_mem_blocks
              A.carrier_mem_blocks).mpr
            ⟨blockLe_refl A.carrier,
              blockLe_left_supBlock hT A.carrier_mem_blocks B.carrier_mem_blocks⟩)))

end QuotientLatticeAPI

/-! ### Equivalence of the Induced Quotient Lattice Order and `blockLe` -/

section LatticeOrderEquivalence

variable {L : Type*} [Lattice L] {T : Set (L × L)} {hT : T ∈ tol L}

/-- In `QuotientLattice L T hT`, `B₁ ≤ B₂` holds if and only if `B₁ ⊔ B₂ = B₂` and
`B₁ ⊓ B₂ = B₁`. -/
theorem QuotientLattice.le_iff_sup_eq_and_inf_eq {B₁ B₂ : QuotientLattice L T hT} :
    B₁ ≤ B₂ ↔ B₁ ⊔ B₂ = B₂ ∧ B₁ ⊓ B₂ = B₁ :=
  ⟨fun h ↦ ⟨sup_eq_right.mpr h, inf_eq_left.mpr h⟩, fun h ↦ sup_eq_right.mp h.1⟩

/-- In `QuotientLattice L T hT`, `B₁ ⊔ B₂ = B₂ ∧ B₁ ⊓ B₂ = B₁` holds if and only if
`b₁ ⊔ b₂ ∈ B₂.carrier` and `b₁ ⊓ b₂ ∈ B₁.carrier` for all `b₁ ∈ B₁.carrier` and
`b₂ ∈ B₂.carrier`. -/
theorem QuotientLattice.sup_eq_and_inf_eq_iff_forall_mem {B₁ B₂ : QuotientLattice L T hT} :
    B₁ ⊔ B₂ = B₂ ∧ B₁ ⊓ B₂ = B₁ ↔
      ∀ b₁ ∈ B₁.carrier, ∀ b₂ ∈ B₂.carrier, b₁ ⊔ b₂ ∈ B₂.carrier ∧ b₁ ⊓ b₂ ∈ B₁.carrier := by
  rw [eq_comm (a := B₁ ⊔ B₂), QuotientLattice.eq_sup_iff,
    eq_comm (a := B₁ ⊓ B₂), QuotientLattice.eq_inf_iff]
  exact ⟨fun ⟨h₁, h₂⟩ b₁ hb₁ b₂ hb₂ ↦ ⟨h₁ b₁ hb₁ b₂ hb₂, h₂ b₁ hb₁ b₂ hb₂⟩,
    fun h ↦ ⟨fun b₁ hb₁ b₂ hb₂ ↦ (h b₁ hb₁ b₂ hb₂).1, fun b₁ hb₁ b₂ hb₂ ↦ (h b₁ hb₁ b₂ hb₂).2⟩⟩

/-- Direct equivalence via bi-directedness and convexity of lattice tolerance blocks between
elementwise join/meet containment and the mutual upper/lower bound condition defining
`blockLe`. -/
theorem QuotientLattice.forall_sup_inf_mem_iff_exists_le {B₁ B₂ : QuotientLattice L T hT} :
    (∀ b₁ ∈ B₁.carrier, ∀ b₂ ∈ B₂.carrier, b₁ ⊔ b₂ ∈ B₂.carrier ∧ b₁ ⊓ b₂ ∈ B₁.carrier) ↔
      (∀ b₁ ∈ B₁.carrier, ∃ b₂' ∈ B₂.carrier, b₁ ≤ b₂') ∧
        (∀ b₂ ∈ B₂.carrier, ∃ b₁' ∈ B₁.carrier, b₁' ≤ b₂) := by
  have hRefl : isRelRefl T := isTolerance_refl (mem_tol_iff.mp hT)
  have hDir₁ : isBiDirected B₁.carrier :=
    block_isBiDirected_of_lattice hT B₁.carrier_mem_blocks
  have hDir₂ : isBiDirected B₂.carrier :=
    block_isBiDirected_of_lattice hT B₂.carrier_mem_blocks
  have hOrd₁ : Set.OrdConnected B₁.carrier :=
    ordConnected_of_mem_blocks_lattice hT B₁.carrier_mem_blocks
  have hOrd₂ : Set.OrdConnected B₂.carrier :=
    ordConnected_of_mem_blocks_lattice hT B₂.carrier_mem_blocks
  refine ⟨fun h ↦ ⟨fun b₁ hb₁ ↦ ?_, fun b₂ hb₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ b₁ hb₁ b₂ hb₂ ↦ ?_⟩
  · have hne : Nonempty L := ⟨b₁⟩
    obtain ⟨b₂, hb₂⟩ := block_nonempty_of_nonempty hRefl B₂.carrier_mem_blocks
    obtain ⟨b₂', hb₂', _, hsup_le⟩ :=
      (isBiDirected_def.mp hDir₂ hb₂ (h b₁ hb₁ b₂ hb₂).1).2
    exact ⟨b₂', hb₂', le_sup_left.trans hsup_le⟩
  · have hne : Nonempty L := ⟨b₂⟩
    obtain ⟨b₁, hb₁⟩ := block_nonempty_of_nonempty hRefl B₁.carrier_mem_blocks
    obtain ⟨b₁', hb₁', _, hle_inf⟩ :=
      (isBiDirected_def.mp hDir₁ hb₁ (h b₁ hb₁ b₂ hb₂).2).1
    exact ⟨b₁', hb₁', hle_inf.trans inf_le_right⟩
  · obtain ⟨b₂', hb₂', hb₁_le⟩ := h₁ b₁ hb₁
    obtain ⟨b₁', hb₁', hb₁'_le⟩ := h₂ b₂ hb₂
    obtain ⟨b₂'', hb₂'', hb₂_le, hb₂'_le⟩ := (isBiDirected_def.mp hDir₂ hb₂ hb₂').2
    obtain ⟨b₁'', hb₁'', hb₁''_le₁, hb₁''_le₁'⟩ := (isBiDirected_def.mp hDir₁ hb₁ hb₁').1
    refine ⟨hOrd₂.out' hb₂ hb₂'' ⟨le_sup_right, sup_le (hb₁_le.trans hb₂'_le) hb₂_le⟩,
      hOrd₁.out' hb₁'' hb₁ ⟨le_inf hb₁''_le₁ (hb₁''_le₁'.trans hb₁'_le), inf_le_left⟩⟩

/-- The partial order induced by Czédli's quotient lattice `(L/T, ⊔, ⊓)` coincides with the block
ordering `blockLe`. -/
theorem QuotientLattice.le_iff_blockLe {B₁ B₂ : QuotientLattice L T hT} :
    B₁ ≤ B₂ ↔ blockLe B₁.carrier B₂.carrier :=
  QuotientLattice.le_iff_sup_eq_and_inf_eq.trans
    (QuotientLattice.sup_eq_and_inf_eq_iff_forall_mem.trans
      (QuotientLattice.forall_sup_inf_mem_iff_exists_le.trans blockLe_def.symm))

/-- Strict inequality in `QuotientLattice L T hT` in terms of `blockLe`. -/
theorem QuotientLattice.lt_iff_blockLe {B₁ B₂ : QuotientLattice L T hT} :
    B₁ < B₂ ↔ blockLe B₁.carrier B₂.carrier ∧ ¬ blockLe B₂.carrier B₁.carrier := by
  rw [lt_iff_le_not_ge, QuotientLattice.le_iff_blockLe, QuotientLattice.le_iff_blockLe]

/-- Five-way equivalence characterizing the induced partial order on `QuotientLattice L T hT`:
1. `B₁ ≤ B₂` in `QuotientLattice L T hT`;
2. `B₁ ⊔ B₂ = B₂ ∧ B₁ ⊓ B₂ = B₁`;
3. `∀ b₁ ∈ B₁.carrier, ∀ b₂ ∈ B₂.carrier, b₁ ⊔ b₂ ∈ B₂.carrier ∧ b₁ ⊓ b₂ ∈ B₁.carrier`;
4. `(∀ b₁ ∈ B₁.carrier, ∃ b₂' ∈ B₂.carrier, b₁ ≤ b₂') ∧
    (∀ b₂ ∈ B₂.carrier, ∃ b₁' ∈ B₁.carrier, b₁' ≤ b₂)`;
5. `blockLe B₁.carrier B₂.carrier`. -/
theorem QuotientLattice.le_tfae (B₁ B₂ : QuotientLattice L T hT) :
    List.TFAE
      [B₁ ≤ B₂,
        B₁ ⊔ B₂ = B₂ ∧ B₁ ⊓ B₂ = B₁,
        ∀ b₁ ∈ B₁.carrier, ∀ b₂ ∈ B₂.carrier, b₁ ⊔ b₂ ∈ B₂.carrier ∧ b₁ ⊓ b₂ ∈ B₁.carrier,
        (∀ b₁ ∈ B₁.carrier, ∃ b₂' ∈ B₂.carrier, b₁ ≤ b₂') ∧
          (∀ b₂ ∈ B₂.carrier, ∃ b₁' ∈ B₁.carrier, b₁' ≤ b₂),
        blockLe B₁.carrier B₂.carrier] := by
  refine List.tfae_of_forall (b := blockLe B₁.carrier B₂.carrier) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact QuotientLattice.le_iff_blockLe
  · exact QuotientLattice.sup_eq_and_inf_eq_iff_forall_mem.trans
      (QuotientLattice.forall_sup_inf_mem_iff_exists_le.trans blockLe_def.symm)
  · exact QuotientLattice.forall_sup_inf_mem_iff_exists_le.trans blockLe_def.symm
  · exact blockLe_def.symm
  · exact Iff.rfl

/-- Canonical order isomorphism between Czédli's quotient lattice `QuotientLattice L T hT` and the
quotient poset `QuotientPoset L T hT` for any lattice `L` and tolerance `T ∈ tol L`. -/
def quotientLatticeOrderIsoQuotientPoset (hT : T ∈ tol L) :
    QuotientLattice L T hT ≃o QuotientPoset L T hT where
  toFun B := ⟨B.carrier, B.isBlock_carrier⟩
  invFun B := ⟨B.carrier, B.isBlock_carrier⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_rel_iff' := by exact QuotientLattice.le_iff_blockLe.symm

/-- Evaluation of `quotientLatticeOrderIsoQuotientPoset` on a block `B`. -/
@[simp]
theorem quotientLatticeOrderIsoQuotientPoset_apply (B : QuotientLattice L T hT) :
    quotientLatticeOrderIsoQuotientPoset hT B = ⟨B.carrier, B.isBlock_carrier⟩ := by
  rfl

/-- Evaluation of `(quotientLatticeOrderIsoQuotientPoset hT).symm` on a block `B`. -/
@[simp]
theorem quotientLatticeOrderIsoQuotientPoset_symm_apply (B : QuotientPoset L T hT) :
    (quotientLatticeOrderIsoQuotientPoset hT).symm B = ⟨B.carrier, B.isBlock_carrier⟩ := by
  rfl

/-- Underlying carrier of `quotientLatticeOrderIsoQuotientPoset hT B`. -/
theorem carrier_quotientLatticeOrderIsoQuotientPoset_apply (B : QuotientLattice L T hT) :
    (quotientLatticeOrderIsoQuotientPoset hT B).carrier = B.carrier := by
  rfl

/-- Underlying carrier of `(quotientLatticeOrderIsoQuotientPoset hT).symm B`. -/
theorem carrier_quotientLatticeOrderIsoQuotientPoset_symm_apply (B : QuotientPoset L T hT) :
    ((quotientLatticeOrderIsoQuotientPoset hT).symm B).carrier = B.carrier := by
  rfl

end LatticeOrderEquivalence

end CzedliQuotientLattice

end Papers.arxiv_2112_05580

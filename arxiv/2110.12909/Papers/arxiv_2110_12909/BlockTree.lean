module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Cassez, Joanne Fuller, Aditya
   Asgaonkar, "Formal Verification of the Ethereum 2.0 Beacon Chain", arXiv:2110.12909,
   https://arxiv.org/abs/2110.12909. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Termination
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2110_12909.StateTransition

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Block-Tree Well-Formedness, Ancestor Chains, and Termination (`arXiv:2110.12909`, §3.2, §4.2)

This module formalizes the Fork-Choice `Store` (`ForkChoice.dfy`, `main.tex:529, 669-672,
1074-1090`), its parent relation, well-formedness invariants, ancestor-chain total ordering,
termination of ancestor traversal, graph-theoretic tree structure (`SimpleGraph.IsTree`), and
preservation of all invariants under `state_transition` (`onBlock`).

## Main definitions

* `BlockStore`: finite store mapping block roots to blocks and post-transition Beacon states, with
  `parent?` returning `none` (`null`) at genesis (`main.tex:670`).
* `BlockStore.ParentRel`, `strictAncestors`, `ancestorChain`, `ancestorList`: parent relation,
  transitive/reflexive-transitive ancestor sets, and terminating ancestor-chain traversal.
* `WellFormedBlockTree`: the `Store` invariants (`main.tex:670-672, 1080-1088`) coupled to
  `ValidBeaconState` and collision-free hashing.
* `BlockStore.toSimpleGraph`: undirected parent-child graph on `{r // r ∈ store.roots}`.
* `genesisStore` and `onBlock`: initial genesis store and state-transition block insertion.

## Main results

* `parentRel_terminating` and `parentRel_acyclic`: strong normalization (`Relation.Terminating`)
  and acyclicity (`Relation.Acyclic`) via `Cslib.Foundations.Relation.Termination`.
* `transGen_parentRel_slot_lt`, `strictAncestors_finite`, `genesis_mem_ancestorChain`: Section 3.2
  item 2(i)–(ii) (`main.tex:671-672`).
* `ancestorChain_total_order_by_slot` and `genesis_is_least_of_ancestorChain`: Section 4.2 bullets
  3–4 (`main.tex:1085-1086`).
* `toSimpleGraph_isTree`: the block-tree is a genuine Mathlib `SimpleGraph.IsTree`
  (`main.tex:669-670`).
* `wellFormedBlockTree_genesis` and `wellFormedBlockTree_onBlock`: initialization and preservation
  of all block-tree invariants under `stateTransitionChecked`.
-/

public section

namespace Papers.arxiv_2110_12909

universe u v

/-! ## Block store and parent relation (`ForkChoice.dfy`) -/

/-- Fork-Choice block store (`Store`, `main.tex:529, 670, 1081`) tracking stored block roots,
blocks, and their post-transition `BeaconState`s. -/
structure BlockStore (Root : Type u) where
  /-- Root hash of the genesis block (slot `0`). -/
  genesisRoot : Root
  /-- Finite set of block roots currently stored. -/
  roots : Finset Root
  /-- Mapping from block roots to stored blocks. -/
  blocks : Root → Option (BeaconBlock Root)
  /-- Mapping from block roots to their post-transition Beacon states. -/
  blockStates : Root → Option (BeaconState Root)

/-- Slot number of block `r` in `store` (defaulting to `0` off-store). -/
def BlockStore.slotOf {Root : Type u} (store : BlockStore Root) (r : Root) : ℕ :=
  match store.blocks r with
  | some b => b.slot
  | none => 0

/-- Parent pointer of block `r` in `store`: `none` (`null`, `main.tex:670`) for the genesis block
and `some b.parentRoot` for any other stored block `b`. -/
def BlockStore.parent? {Root : Type u} [DecidableEq Root] (store : BlockStore Root)
    (r : Root) : Option Root :=
  if r = store.genesisRoot then none else (store.blocks r).map BeaconBlock.parentRoot

/-- Direct parent relation `store.ParentRel child parent` (`main.tex:1078`): both `child` and
`parent` lie in `store.roots` and `store.parent? child = some parent`. -/
def BlockStore.ParentRel {Root : Type u} [DecidableEq Root] (store : BlockStore Root)
    (child parent : Root) : Prop :=
  child ∈ store.roots ∧ parent ∈ store.roots ∧ store.parent? child = some parent

/-- Strict ancestors `{a | TransGen store.ParentRel r a}` of block `r` (`main.tex:671`). -/
def strictAncestors {Root : Type u} [DecidableEq Root] (store : BlockStore Root)
    (r : Root) : Set Root :=
  {a | Relation.TransGen store.ParentRel r a}

/-- Reflexive-transitive ancestor chain `{a | ReflTransGen store.ParentRel r a}` of block `r`
(`main.tex:1085`). -/
def ancestorChain {Root : Type u} [DecidableEq Root] (store : BlockStore Root)
    (r : Root) : Set Root :=
  {a | Relation.ReflTransGen store.ParentRel r a}

/-- Membership characterization for `ancestorChain`. -/
theorem mem_ancestorChain_iff {Root : Type u} [DecidableEq Root] {store : BlockStore Root}
    {r a : Root} :
    a ∈ ancestorChain store r ↔ Relation.ReflTransGen store.ParentRel r a :=
  Iff.rfl

/-- Every block belongs to its own ancestor chain. -/
theorem self_mem_ancestorChain {Root : Type u} [DecidableEq Root] (store : BlockStore Root)
    (r : Root) :
    r ∈ ancestorChain store r :=
  Relation.ReflTransGen.refl

/-- Transitivity of ancestor-chain membership. -/
theorem mem_ancestorChain_trans {Root : Type u} [DecidableEq Root] {store : BlockStore Root}
    {r₁ r₂ r₃ : Root} (h₁₂ : r₁ ∈ ancestorChain store r₂) (h₂₃ : r₂ ∈ ancestorChain store r₃) :
    r₁ ∈ ancestorChain store r₃ :=
  Relation.ReflTransGen.trans h₂₃ h₁₂

/-- Well-formedness invariant of the Beacon Chain block-tree `Store` (`main.tex:669-672,
1080-1088`), coupling the parent-link tree invariants with `state_transition` state consistency. -/
structure WellFormedBlockTree {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (store : BlockStore Root) : Prop where
  /-- `store.roots` is the exact domain of `store.blocks`. -/
  roots_iff_blocks : ∀ r, r ∈ store.roots ↔ (store.blocks r).isSome
  /-- `store.roots` is the exact domain of `store.blockStates`. -/
  roots_iff_states : ∀ r, r ∈ store.roots ↔ (store.blockStates r).isSome
  /-- The genesis block belongs to the store. -/
  genesis_mem : store.genesisRoot ∈ store.roots
  /-- The genesis block has slot `0` (`main.tex:672, 1086`). -/
  genesis_slot_zero : store.slotOf store.genesisRoot = 0
  /-- Every block except the genesis block has a parent in the store (`main.tex:1083`). -/
  nonGenesis_has_parent : ∀ r ∈ store.roots, r ≠ store.genesisRoot → ∃ p, store.ParentRel r p
  /-- Every parent link strictly decreases slot number (`main.tex:1084`). -/
  slot_lt_of_parentRel : ∀ {r p}, store.ParentRel r p → store.slotOf p < store.slotOf r
  /-- Every stored block is keyed by its collision-free `hashBlock`. -/
  block_hash_eq : ∀ {r b}, store.blocks r = some b → H.hashBlock b = r
  /-- Every stored block's post-transition state is valid and consistent with the block header and
  state root. -/
  state_consistent : ∀ {r b s}, store.blocks r = some b → store.blockStates r = some s →
    ValidBeaconState s ∧ s.slot = b.slot ∧
      s.latestBlockHeader = b.toUnfilledHeader H ∧ b.stateRoot = H.hashState s

/-! ## Parent functionality, termination, acyclicity, and ancestor invariants -/

/-- The parent relation is functional: every block has at most one parent. -/
theorem parentRel_functional {Root : Type u} [DecidableEq Root] {store : BlockStore Root}
    {r p₁ p₂ : Root} (h₁ : store.ParentRel r p₁) (h₂ : store.ParentRel r p₂) :
    p₁ = p₂ := by
  have h := h₁.2.2.symm.trans h₂.2.2
  exact Option.some.inj h

/-- The genesis block has no parent (`store.parent? genesisRoot = none`). -/
theorem not_parentRel_genesis {Root : Type u} [DecidableEq Root] {store : BlockStore Root}
    (p : Root) : ¬ store.ParentRel store.genesisRoot p := by
  intro h
  have hp : store.parent? store.genesisRoot = none := by
    unfold BlockStore.parent?
    exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
  have hpar := h.2.2
  rw [hp] at hpar
  cases hpar

/-- **Loop termination (`Cslib.Foundations.Relation.Termination`, `main.tex:671, 1090`)**: the
parent relation of a well-formed block-tree is terminating (no infinite ancestor chains). -/
theorem parentRel_terminating {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store) :
    Relation.Terminating store.ParentRel := by
  refine Relation.Terminating.of_le (r := fun a b ↦ store.slotOf b < store.slotOf a) ?_ ?_
  · exact InvImage.wf store.slotOf Nat.lt_wfRel.wf
  · intro a b hab
    exact wf.slot_lt_of_parentRel hab

/-- **Acyclicity (`Cslib.Foundations.Relation.Termination`, `main.tex:671`)**: no block is a proper
ancestor of itself (no cycles). -/
theorem parentRel_acyclic {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store) :
    Relation.Acyclic store.ParentRel :=
  (parentRel_terminating wf).to_acyclic

/-- **Section 3.2(2i) (`main.tex:671`)**: every strict ancestor of `r` has strictly smaller slot
number than `r`. -/
theorem transGen_parentRel_slot_lt {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store) {r a : Root}
    (h : Relation.TransGen store.ParentRel r a) :
    store.slotOf a < store.slotOf r := by
  induction h with
  | single hab => exact wf.slot_lt_of_parentRel hab
  | tail _ hbc ih => exact Nat.lt_trans (wf.slot_lt_of_parentRel hbc) ih

/-- Every reflexive-transitive ancestor of `r` has slot `≤ store.slotOf r`. -/
theorem reflTransGen_parentRel_slot_le {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store) {r a : Root}
    (h : Relation.ReflTransGen store.ParentRel r a) :
    store.slotOf a ≤ store.slotOf r := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | ht
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (transGen_parentRel_slot_lt wf ht)

/-- Every strict ancestor belongs to `store.roots`. -/
theorem mem_roots_of_transGen {Root : Type u} [DecidableEq Root] {store : BlockStore Root}
    {r a : Root} (h : Relation.TransGen store.ParentRel r a) :
    a ∈ store.roots := by
  induction h with
  | single hab => exact hab.2.1
  | tail _ hbc _ => exact hbc.2.1

/-- **Section 3.2(2i) (`main.tex:671`)**: the set of strict ancestors of any block is finite. -/
theorem strictAncestors_finite {Root : Type u} [DecidableEq Root] (store : BlockStore Root)
    (r : Root) :
    (strictAncestors store r).Finite :=
  store.roots.finite_toSet.subset fun _ ha ↦ mem_roots_of_transGen ha

/-- The reflexive-transitive ancestor chain of any stored block is finite. -/
theorem ancestorChain_finite {Root : Type u} [DecidableEq Root] (store : BlockStore Root)
    {r : Root} (hr : r ∈ store.roots) :
    (ancestorChain store r).Finite := by
  refine store.roots.finite_toSet.subset fun a ha ↦ ?_
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp ha with rfl | ht
  · exact hr
  · exact mem_roots_of_transGen ht

/-- **Section 3.2(2ii) (`main.tex:672`)**: the ancestor chain of every stored block reaches the
genesis block. -/
theorem genesis_mem_ancestorChain {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store) {r : Root}
    (hr : r ∈ store.roots) :
    store.genesisRoot ∈ ancestorChain store r := by
  induction hs : store.slotOf r using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    by_cases hgen : r = store.genesisRoot
    · subst hgen
      exact Relation.ReflTransGen.refl
    · obtain ⟨p, hp⟩ := wf.nonGenesis_has_parent r hr hgen
      have hlt : store.slotOf p < n := hs ▸ wf.slot_lt_of_parentRel hp
      have hpg : Relation.ReflTransGen store.ParentRel p store.genesisRoot :=
        ih (store.slotOf p) hlt hp.2.1 rfl
      exact Relation.ReflTransGen.head hp hpg

/-- **Section 3.2(2ii) (`main.tex:672`)**: every non-genesis stored block has `genesisRoot` as a
strict ancestor. -/
theorem genesis_mem_strictAncestors {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store) {r : Root}
    (hr : r ∈ store.roots) (hne : r ≠ store.genesisRoot) :
    store.genesisRoot ∈ strictAncestors store r := by
  have hchain := genesis_mem_ancestorChain wf hr
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hchain with heq | ht
  · exact absurd heq.symm hne
  · exact ht

/-- **Section 4.2 bullet 4 (`main.tex:1086`)**: within a well-formed block-tree, `genesisRoot` is
the unique block with slot `0`. -/
theorem slot_eq_zero_iff_eq_genesis {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store) {r : Root}
    (hr : r ∈ store.roots) :
    store.slotOf r = 0 ↔ r = store.genesisRoot := by
  constructor
  · intro hzero
    by_contra hne
    obtain ⟨p, hp⟩ := wf.nonGenesis_has_parent r hr hne
    have hlt := wf.slot_lt_of_parentRel hp
    omega
  · rintro rfl
    exact wf.genesis_slot_zero

private theorem reflTransGen_functional_linear {Root : Type u} [DecidableEq Root]
    {store : BlockStore Root} {r a b : Root}
    (ha : Relation.ReflTransGen store.ParentRel r a)
    (hb : Relation.ReflTransGen store.ParentRel r b) :
    a = b ∨ Relation.TransGen store.ParentRel a b ∨ Relation.TransGen store.ParentRel b a := by
  induction ha using Relation.ReflTransGen.head_induction_on generalizing b with
  | refl =>
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hb with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ht)
  | @head x y hxy hy ih =>
    rcases Relation.ReflTransGen.cases_head hb with rfl | ⟨z, hxz, hzb⟩
    · exact Or.inr (Or.inr (Relation.TransGen.head' hxy hy))
    · have hyz : y = z := parentRel_functional hxy hxz
      subst hyz
      exact ih hzb

/-- **Section 4.2 bullet 3 (`main.tex:1085`)**: the transitive closure of the parent relation
produces chains of blocks that are totally ordered by `<` on slot number. -/
theorem ancestorChain_total_order_by_slot {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store) {r a b : Root}
    (ha : a ∈ ancestorChain store r) (hb : b ∈ ancestorChain store r) :
    (store.slotOf a = store.slotOf b ↔ a = b) ∧
    (Relation.TransGen store.ParentRel a b ↔ store.slotOf b < store.slotOf a) ∧
    (store.slotOf a < store.slotOf b ∨ a = b ∨ store.slotOf b < store.slotOf a) := by
  have hcmp := reflTransGen_functional_linear ha hb
  have heq_iff : store.slotOf a = store.slotOf b ↔ a = b := by
    constructor
    · intro hslot
      rcases hcmp with rfl | hab | hba
      · rfl
      · have := transGen_parentRel_slot_lt wf hab; omega
      · have := transGen_parentRel_slot_lt wf hba; omega
    · rintro rfl; rfl
  have hlt_iff : Relation.TransGen store.ParentRel a b ↔ store.slotOf b < store.slotOf a := by
    constructor
    · exact transGen_parentRel_slot_lt wf
    · intro hlt
      rcases hcmp with rfl | hab | hba
      · omega
      · exact hab
      · have := transGen_parentRel_slot_lt wf hba; omega
  have htri : store.slotOf a < store.slotOf b ∨ a = b ∨ store.slotOf b < store.slotOf a := by
    rcases hcmp with rfl | hab | hba
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (transGen_parentRel_slot_lt wf hab))
    · exact Or.inl (transGen_parentRel_slot_lt wf hba)
  exact ⟨heq_iff, hlt_iff, htri⟩

/-- **Section 4.2 bullet 4 (`main.tex:1086`)**: the smallest element of every ancestor chain has
slot `0` and is uniquely the genesis block. -/
theorem genesis_is_least_of_ancestorChain {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store) {r : Root}
    (hr : r ∈ store.roots) :
    store.genesisRoot ∈ ancestorChain store r ∧
      store.slotOf store.genesisRoot = 0 ∧
      ∀ a ∈ ancestorChain store r,
        store.slotOf store.genesisRoot ≤ store.slotOf a ∧
          (a ≠ store.genesisRoot → store.slotOf store.genesisRoot < store.slotOf a) := by
  refine ⟨genesis_mem_ancestorChain wf hr, wf.genesis_slot_zero, fun a ha ↦ ?_⟩
  have ha_mem : a ∈ store.roots := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp ha with rfl | ht
    · exact hr
    · exact mem_roots_of_transGen ht
  refine ⟨by rw [wf.genesis_slot_zero]; exact Nat.zero_le _, fun hne ↦ ?_⟩
  rw [wf.genesis_slot_zero]
  have hnz : store.slotOf a ≠ 0 := mt (slot_eq_zero_iff_eq_genesis wf ha_mem).mp hne
  omega

/-- Fuel-bounded ancestor walk following parent links at most `fuel` steps (`main.tex:1090`). -/
def ancestorListAux {Root : Type u} [DecidableEq Root] (store : BlockStore Root) :
    ℕ → Root → List Root
  | 0, r => [r]
  | n + 1, r =>
      match store.parent? r with
      | none => [r]
      | some p => r :: ancestorListAux store n p

/-- Computable terminating traversal returning the list of ancestors from `r` down to
`store.genesisRoot`, bounded by `store.slotOf r` steps (`main.tex:1090`). -/
def ancestorList {Root : Type u} [DecidableEq Root] (store : BlockStore Root) (r : Root) :
    List Root :=
  ancestorListAux store (store.slotOf r) r

private theorem mem_ancestorListAux_iff {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    (store : BlockStore Root) (wf : WellFormedBlockTree H store) :
    ∀ (n : ℕ) (r : Root), r ∈ store.roots → store.slotOf r ≤ n →
      ∀ a, a ∈ ancestorListAux store n r ↔ a ∈ ancestorChain store r
  | 0, r, hr, hle, a => by
    have hzero : store.slotOf r = 0 := Nat.eq_zero_of_le_zero hle
    have hgen : r = store.genesisRoot := (slot_eq_zero_iff_eq_genesis wf hr).mp hzero
    subst hgen
    unfold ancestorListAux
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact Relation.ReflTransGen.refl
    · intro hchain
      rcases Relation.ReflTransGen.cases_head hchain with rfl | ⟨p, hrp, _⟩
      · rfl
      · exact absurd hrp (not_parentRel_genesis p)
  | n + 1, r, hr, hle, a => by
    unfold ancestorListAux
    cases hp : store.parent? r with
    | none =>
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; exact Relation.ReflTransGen.refl
      · intro hchain
        rcases Relation.ReflTransGen.cases_head hchain with rfl | ⟨p, hrp, _⟩
        · rfl
        · have hpar := hrp.2.2; rw [hp] at hpar; cases hpar
    | some p =>
      have hr_ne_gen : r ≠ store.genesisRoot := by
        intro hgen; subst hgen
        have hnone : store.parent? store.genesisRoot = none := by
          unfold BlockStore.parent?; exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
        rw [hnone] at hp; cases hp
      obtain ⟨q, hq⟩ := wf.nonGenesis_has_parent r hr hr_ne_gen
      have hpq : p = q := Option.some.inj (hp.symm.trans hq.2.2)
      subst hpq
      have hplt : store.slotOf p ≤ n := by
        have hlt := wf.slot_lt_of_parentRel hq; omega
      simp only [List.mem_cons]
      rw [mem_ancestorListAux_iff store wf n p hq.2.1 hplt a]
      constructor
      · rintro (rfl | hpa)
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.head hq hpa
      · intro hchain
        rcases Relation.ReflTransGen.cases_head hchain with rfl | ⟨q', hrq', hqa⟩
        · exact Or.inl rfl
        · have hpq' : p = q' := parentRel_functional hq hrq'
          subst hpq'
          exact Or.inr hqa

/-- Membership in `ancestorList` coincides with `ancestorChain`. -/
theorem mem_ancestorList_iff {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    (store : BlockStore Root) (wf : WellFormedBlockTree H store) {r : Root}
    (hr : r ∈ store.roots) (a : Root) :
    a ∈ ancestorList store r ↔ a ∈ ancestorChain store r :=
  mem_ancestorListAux_iff store wf (store.slotOf r) r hr (Nat.le_refl _) a

private theorem ancestorListAux_nodup_and_length_le {Root : Type u} [DecidableEq Root]
    {H : HashConfig Root} (store : BlockStore Root) (wf : WellFormedBlockTree H store) :
    ∀ (n : ℕ) (r : Root), r ∈ store.roots → store.slotOf r ≤ n →
      (ancestorListAux store n r).Nodup ∧ (ancestorListAux store n r).length ≤ store.slotOf r + 1
  | 0, r, _, _ => by
    unfold ancestorListAux
    simp
  | n + 1, r, hr, hle => by
    unfold ancestorListAux
    cases hp : store.parent? r with
    | none => simp
    | some p =>
      have hr_ne_gen : r ≠ store.genesisRoot := by
        intro hgen; subst hgen
        have hnone : store.parent? store.genesisRoot = none := by
          unfold BlockStore.parent?; exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
        rw [hnone] at hp; cases hp
      obtain ⟨q, hq⟩ := wf.nonGenesis_has_parent r hr hr_ne_gen
      have hpq : p = q := Option.some.inj (hp.symm.trans hq.2.2)
      subst hpq
      have hplt : store.slotOf p ≤ n := by
        have hlt := wf.slot_lt_of_parentRel hq; omega
      obtain ⟨hnodup, hlen⟩ := ancestorListAux_nodup_and_length_le store wf n p hq.2.1 hplt
      have hnotmem : r ∉ ancestorListAux store n p := by
        rw [mem_ancestorListAux_iff store wf n p hq.2.1 hplt r]
        intro hpr
        have hle' := reflTransGen_parentRel_slot_le wf hpr
        have hlt' := wf.slot_lt_of_parentRel hq
        omega
      have hlt' := wf.slot_lt_of_parentRel hq
      exact ⟨List.nodup_cons.mpr ⟨hnotmem, hnodup⟩, by simp only [List.length_cons]; omega⟩

/-- `ancestorList` has no duplicate block roots and length at most `store.slotOf r + 1`. -/
theorem ancestorList_nodup_and_length_le {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    (store : BlockStore Root) (wf : WellFormedBlockTree H store) {r : Root}
    (hr : r ∈ store.roots) :
    (ancestorList store r).Nodup ∧ (ancestorList store r).length ≤ store.slotOf r + 1 :=
  ancestorListAux_nodup_and_length_le store wf (store.slotOf r) r hr (Nat.le_refl _)

/-! ## Graph-theoretic tree theorem (`SimpleGraph.IsTree`, `main.tex:669-670`) -/

/-- Undirected parent-child `SimpleGraph` on the stored block roots `{r // r ∈ store.roots}`. -/
def BlockStore.toSimpleGraph {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    (store : BlockStore Root) (wf : WellFormedBlockTree H store) :
    SimpleGraph {r : Root // r ∈ store.roots} where
  Adj u v := store.ParentRel u.1 v.1 ∨ store.ParentRel v.1 u.1
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h
    · exact Nat.lt_irrefl _ (wf.slot_lt_of_parentRel h)
    · exact Nat.lt_irrefl _ (wf.slot_lt_of_parentRel h)⟩

/-- Every stored block is graph-reachable from the genesis block in `store.toSimpleGraph`. -/
theorem toSimpleGraph_connected {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    (store : BlockStore Root) (wf : WellFormedBlockTree H store) :
    (store.toSimpleGraph wf).Connected := by
  have hreach_gen : ∀ u : {r : Root // r ∈ store.roots},
      (store.toSimpleGraph wf).Reachable u ⟨store.genesisRoot, wf.genesis_mem⟩ := by
    intro ⟨r, hr⟩
    have hchain := genesis_mem_ancestorChain wf hr
    induction hchain using Relation.ReflTransGen.head_induction_on with
    | refl => exact SimpleGraph.Reachable.refl _
    | @head x y hxy _ ih =>
      have hadj : (store.toSimpleGraph wf).Adj ⟨x, hxy.1⟩ ⟨y, hxy.2.1⟩ := Or.inl hxy
      exact hadj.reachable.trans (ih hxy.2.1)
  have : Nonempty {r : Root // r ∈ store.roots} := ⟨⟨store.genesisRoot, wf.genesis_mem⟩⟩
  exact ⟨fun u v ↦ (hreach_gen u).trans (hreach_gen v).symm⟩

/-- **Well-formed tree theorem (`main.tex:669-670`)**: the undirected block-tree graph on
`{r // r ∈ store.roots}` is a genuine Mathlib `SimpleGraph.IsTree`. -/
theorem toSimpleGraph_isTree {Root : Type u} [DecidableEq Root] {H : HashConfig Root}
    (store : BlockStore Root) (wf : WellFormedBlockTree H store) :
    (store.toSimpleGraph wf).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨toSimpleGraph_connected store wf, ?_⟩
  let V := {r : Root // r ∈ store.roots}
  let g : V := ⟨store.genesisRoot, wf.genesis_mem⟩
  let parentOf : (v : V) → v ≠ g → V := fun v hne ↦
    let p := Classical.choose (wf.nonGenesis_has_parent v.1 v.2 (fun h ↦ hne (Subtype.ext h)))
    have hp : store.ParentRel v.1 p :=
      Classical.choose_spec (wf.nonGenesis_has_parent v.1 v.2 (fun h ↦ hne (Subtype.ext h)))
    ⟨p, hp.2.1⟩
  have hparentRel : ∀ (v : V) (hne : v ≠ g), store.ParentRel v.1 (parentOf v hne).1 := fun v hne ↦
    Classical.choose_spec (wf.nonGenesis_has_parent v.1 v.2 (fun h ↦ hne (Subtype.ext h)))
  let edgeMap : {v : V // v ≠ g} → (store.toSimpleGraph wf).edgeSet := fun ⟨v, hne⟩ ↦
    ⟨s(v, parentOf v hne), Or.inl (hparentRel v hne)⟩
  have hedgeMap_bij : Function.Bijective edgeMap := by
    constructor
    · rintro ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ heq
      have hsym : s(v₁, parentOf v₁ h₁) = s(v₂, parentOf v₂ h₂) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨h12, h21⟩
      · rfl
      · exfalso
        have hlt1 := wf.slot_lt_of_parentRel (hparentRel v₁ h₁)
        have hlt2 := wf.slot_lt_of_parentRel (hparentRel v₂ h₂)
        have h12v : v₁.1 = (parentOf v₂ h₂).1 := congrArg Subtype.val h12
        have h21v : (parentOf v₁ h₁).1 = v₂.1 := congrArg Subtype.val h21
        rw [h12v, h21v] at hlt1
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases he with huv | hvu
        · have hne : u ≠ g := fun h ↦ not_parentRel_genesis v.1 (h ▸ huv)
          refine ⟨⟨u, hne⟩, Subtype.ext ?_⟩
          have hp : parentOf u hne = v :=
            Subtype.ext (parentRel_functional (hparentRel u hne) huv)
          change s(u, parentOf u hne) = s(u, v)
          rw [hp]
        · have hne : v ≠ g := fun h ↦ not_parentRel_genesis u.1 (h ▸ hvu)
          refine ⟨⟨v, hne⟩, Subtype.ext ?_⟩
          have hp : parentOf v hne = u :=
            Subtype.ext (parentRel_functional (hparentRel v hne) hvu)
          change s(v, parentOf v hne) = s(u, v)
          rw [hp, Sym2.eq_swap]
  have hcard_edges : Nat.card (store.toSimpleGraph wf).edgeSet = Nat.card {v : V // v ≠ g} :=
    (Nat.card_congr (Equiv.ofBijective edgeMap hedgeMap_bij)).symm
  rw [hcard_edges]
  have hsum : Nat.card {v : V // v ≠ g} + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcompl : Fintype.card {v : V // v ≠ g} = Fintype.card V - Fintype.card {v : V // v = g} :=
      Fintype.card_subtype_compl (fun v : V ↦ v = g)
    have heq1 : Fintype.card {v : V // v = g} = 1 := Fintype.card_subtype_eq g
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨g⟩
    omega
  exact hsum

/-! ## Genesis initialization and preservation under `state_transition` (`onBlock`) -/

/-- Initial genesis `BlockStore` containing only the genesis block `b₀` (slot `0`) and its initial
state `s₀`. -/
def genesisStore {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (b₀ : BeaconBlock Root) (s₀ : BeaconState Root) : BlockStore Root where
  genesisRoot := H.hashBlock b₀
  roots := {H.hashBlock b₀}
  blocks r := if r = H.hashBlock b₀ then some b₀ else none
  blockStates r := if r = H.hashBlock b₀ then some s₀ else none

/-- Genesis root of `genesisStore`. -/
@[simp]
theorem genesisStore_genesisRoot {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (b₀ : BeaconBlock Root) (s₀ : BeaconState Root) :
    (genesisStore H b₀ s₀).genesisRoot = H.hashBlock b₀ := by rfl

/-- Roots set of `genesisStore`. -/
@[simp]
theorem genesisStore_roots {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (b₀ : BeaconBlock Root) (s₀ : BeaconState Root) :
    (genesisStore H b₀ s₀).roots = {H.hashBlock b₀} := by rfl

/-- Stored genesis block lookup in `genesisStore`. -/
@[simp]
theorem genesisStore_blocks_self {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (b₀ : BeaconBlock Root) (s₀ : BeaconState Root) :
    (genesisStore H b₀ s₀).blocks (H.hashBlock b₀) = some b₀ := by
  unfold genesisStore; simp

/-- Stored genesis state lookup in `genesisStore`. -/
@[simp]
theorem genesisStore_blockStates_self {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (b₀ : BeaconBlock Root) (s₀ : BeaconState Root) :
    (genesisStore H b₀ s₀).blockStates (H.hashBlock b₀) = some s₀ := by
  unfold genesisStore; simp

/-- The genesis store satisfies `WellFormedBlockTree` whenever `b₀` has slot `0` and `s₀` is a
consistent `ValidBeaconState`. -/
theorem wellFormedBlockTree_genesis {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (b₀ : BeaconBlock Root) (s₀ : BeaconState Root)
    (hslot0 : b₀.slot = 0) (hs₀ : ValidBeaconState s₀) (hsslot : s₀.slot = 0)
    (hhdr : s₀.latestBlockHeader = b₀.toUnfilledHeader H) (hsr : b₀.stateRoot = H.hashState s₀) :
    WellFormedBlockTree H (genesisStore H b₀ s₀) where
  roots_iff_blocks r := by
    unfold genesisStore
    simp only [Finset.mem_singleton]
    split_ifs with h <;> simp [h]
  roots_iff_states r := by
    unfold genesisStore
    simp only [Finset.mem_singleton]
    split_ifs with h <;> simp [h]
  genesis_mem := by
    unfold genesisStore
    exact Finset.mem_singleton_self _
  genesis_slot_zero := by
    unfold BlockStore.slotOf genesisStore
    simp [hslot0]
  nonGenesis_has_parent r hr hne := by
    unfold genesisStore at hr hne
    exact absurd (Finset.mem_singleton.mp hr) hne
  slot_lt_of_parentRel {r p} hrp := by
    unfold genesisStore at hrp
    have hr : r = H.hashBlock b₀ := Finset.mem_singleton.mp hrp.1
    exact absurd hrp (hr ▸ not_parentRel_genesis p)
  block_hash_eq {r b} hb := by
    unfold genesisStore at hb
    dsimp only at hb
    split_ifs at hb with h
    · cases hb
      exact h.symm
  state_consistent {r b s} hb hs := by
    unfold genesisStore at hb hs
    dsimp only at hb hs
    split_ifs at hb hs with h
    · cases hb
      cases hs
      exact ⟨hs₀, by rw [hsslot, hslot0], hhdr, hsr⟩

/-- Fork-Choice `onBlock` store update inserting a validated block `b` and its post-transition state
`s'` into `store` under its collision-free hash key `H.hashBlock b`. -/
def onBlock {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (store : BlockStore Root) (b : BeaconBlock Root) (s' : BeaconState Root) : BlockStore Root :=
  let r := H.hashBlock b
  { store with
    roots := insert r store.roots
    blocks := Function.update store.blocks r (some b)
    blockStates := Function.update store.blockStates r (some s') }

/-- `onBlock` preserves `genesisRoot`. -/
@[simp]
theorem onBlock_genesisRoot {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (store : BlockStore Root) (b : BeaconBlock Root) (s' : BeaconState Root) :
    (onBlock H store b s').genesisRoot = store.genesisRoot := by rfl

/-- `onBlock` inserts `H.hashBlock b` into `roots`. -/
@[simp]
theorem onBlock_roots {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (store : BlockStore Root) (b : BeaconBlock Root) (s' : BeaconState Root) :
    (onBlock H store b s').roots = insert (H.hashBlock b) store.roots := by rfl

/-- Lookup of the newly inserted block in `onBlock`. -/
@[simp]
theorem onBlock_blocks_self {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (store : BlockStore Root) (b : BeaconBlock Root) (s' : BeaconState Root) :
    (onBlock H store b s').blocks (H.hashBlock b) = some b := by
  unfold onBlock; simp

/-- Lookup of an existing block at a distinct root is unchanged by `onBlock`. -/
theorem onBlock_blocks_of_ne {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (store : BlockStore Root) (b : BeaconBlock Root) (s' : BeaconState Root)
    {r : Root} (hr : r ≠ H.hashBlock b) :
    (onBlock H store b s').blocks r = store.blocks r := by
  unfold onBlock; simp [hr]

/-- Lookup of the newly inserted state in `onBlock`. -/
@[simp]
theorem onBlock_blockStates_self {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (store : BlockStore Root) (b : BeaconBlock Root) (s' : BeaconState Root) :
    (onBlock H store b s').blockStates (H.hashBlock b) = some s' := by
  unfold onBlock; simp

/-- Lookup of an existing state at a distinct root is unchanged by `onBlock`. -/
theorem onBlock_blockStates_of_ne {Root : Type u} [DecidableEq Root] (H : HashConfig Root)
    (store : BlockStore Root) (b : BeaconBlock Root) (s' : BeaconState Root)
    {r : Root} (hr : r ≠ H.hashBlock b) :
    (onBlock H store b s').blockStates r = store.blockStates r := by
  unfold onBlock; simp [hr]

/-- Direct `ParentRel` for a non-genesis stored block `b` whose `parentRoot` is stored. -/
theorem parentRel_of_blocks {Root : Type u} [DecidableEq Root] {store : BlockStore Root}
    {r : Root} {b : BeaconBlock Root}
    (hr : r ∈ store.roots) (hne : r ≠ store.genesisRoot)
    (hb : store.blocks r = some b) (hp : b.parentRoot ∈ store.roots) :
    store.ParentRel r b.parentRoot := by
  refine ⟨hr, hp, ?_⟩
  unfold BlockStore.parent?
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne), hb]
  rfl

/-- Key link between `WellFormedBlockTree` and `IsValidBlock` (`algo-dafny1`, `main.tex:713-717`):
forwarding a stored block's post-transition state `s_p` to any future slot `targetSlot` fills
`latestBlockHeader` to the parent block's full header, whose hash is precisely the parent root `p`.
-/
theorem stored_parent_forwarded_header_hash {Root : Type u} [DecidableEq Root]
    {H : HashConfig Root} {store : BlockStore Root} (wf : WellFormedBlockTree H store)
    {p : Root} {bp : BeaconBlock Root} {sp : BeaconState Root}
    (hbp : store.blocks p = some bp) (hsp : store.blockStates p = some sp) (targetSlot : ℕ) :
    H.hashHeader (forwardStateToSlot H (nextSlot H sp) targetSlot).latestBlockHeader = p := by
  obtain ⟨_, _, hhdr, hsr⟩ := wf.state_consistent hbp hsp
  have hz : sp.latestBlockHeader.stateRoot = H.zeroRoot := by
    rw [hhdr]; rfl
  rw [forwardStateToSlot_nextSlot_latestBlockHeader_of_eq_zero H sp targetSlot hz, hhdr, ← hsr]
  exact wf.block_hash_eq hbp

/-- **Preservation of `WellFormedBlockTree` under `state_transition` (`main.tex:670-672,
1080-1088`)**: if `b`'s parent `p = b.parentRoot` is in a well-formed store with state `sp`, and
`stateTransitionChecked` accepts `sb` (with `sb.message = b`) from `sp` yielding `s'`, then
`onBlock H store b s'` is again a `WellFormedBlockTree` (and hence a `SimpleGraph.IsTree`). -/
theorem wellFormedBlockTree_onBlock {Root : Type u} {Sig : Type v} [DecidableEq Root]
    {H : HashConfig Root}
    {verifySig : BeaconState Root → SignedBeaconBlock Root Sig → Bool}
    {store : BlockStore Root} (wf : WellFormedBlockTree H store)
    {sb : SignedBeaconBlock Root Sig} {sp s' : BeaconState Root}
    (hp_mem : sb.message.parentRoot ∈ store.roots)
    (hsp : store.blockStates sb.message.parentRoot = some sp)
    (hb : IsValidBlock H sp sb.message)
    (hsig : verifySig (forwardStateToSlot H (nextSlot H sp) sb.message.slot) sb = true)
    (hok : stateTransitionChecked H verifySig sp sb true = .ok s') :
    WellFormedBlockTree H (onBlock H store sb.message s') := by
  set b := sb.message
  set r := H.hashBlock b
  have hs'_eq : s' = stateTransitionSpecFn H sp b := by
    have hspec := stateTransitionChecked_ok H verifySig sp sb true hb (fun _ ↦ hsig)
    rw [hspec] at hok
    exact (Except.ok.inj hok).symm
  obtain ⟨bp, hbp⟩ := Option.isSome_iff_exists.mp ((wf.roots_iff_blocks b.parentRoot).mp hp_mem)
  obtain ⟨hsp_valid, hsp_slot, _, _⟩ := wf.state_consistent hbp hsp
  have hslot_lt_pb : bp.slot < b.slot := by
    rw [← hsp_slot]
    exact hb.slot_lt
  by_cases hmem : r ∈ store.roots
  · obtain ⟨b₁, hb₁⟩ := Option.isSome_iff_exists.mp ((wf.roots_iff_blocks r).mp hmem)
    obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp ((wf.roots_iff_states r).mp hmem)
    have hb_eq : b₁ = b := H.hashBlock_injective (wf.block_hash_eq hb₁)
    subst hb_eq
    have hs_eq : s₁ = s' := by
      have hsr1 := (wf.state_consistent hb₁ hs₁).2.2.2
      have hsr2 : b.stateRoot = H.hashState s' := by
        rw [hs'_eq]; exact stateTransition_stateRoot_eq H sp b hb
      exact H.hashState_injective (hsr1.symm.trans hsr2)
    subst hs_eq
    have hstore_eq : onBlock H store b s₁ = store := by
      unfold onBlock
      dsimp only
      cases store with
      | mk gr rts blks sts =>
        simp only [BlockStore.mk.injEq, true_and]
        refine ⟨Finset.insert_eq_of_mem hmem, ?_, ?_⟩
        · funext x
          by_cases hx : x = H.hashBlock b
          · subst hx
            simpa [Function.update] using hb₁.symm
          · simp [Function.update, hx]
        · funext x
          by_cases hx : x = H.hashBlock b
          · subst hx
            simpa [Function.update] using hs₁.symm
          · simp [Function.update, hx]
    rw [hstore_eq]
    exact wf
  · have hr_ne_gen : r ≠ store.genesisRoot := fun h ↦ hmem (h ▸ wf.genesis_mem)
    have hgen_eq : (onBlock H store b s').genesisRoot = store.genesisRoot := rfl
    have hslotOf_r : (onBlock H store b s').slotOf r = b.slot := by
      unfold BlockStore.slotOf onBlock
      simp [r]
    have hslotOf_ne : ∀ {x : Root}, x ≠ r → (onBlock H store b s').slotOf x = store.slotOf x := by
      intro x hx
      unfold BlockStore.slotOf onBlock
      simp [r, hx]
    have hparent_ne : ∀ {x : Root}, x ≠ r → (onBlock H store b s').parent? x = store.parent? x := by
      intro x hx
      unfold BlockStore.parent? onBlock
      simp [r, hx]
    have hparent_r : (onBlock H store b s').parent? r = some b.parentRoot := by
      unfold BlockStore.parent? onBlock
      simp [r, hr_ne_gen]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      unfold onBlock
      simp only [Finset.mem_insert]
      by_cases hx : x = r
      · subst hx; simp [r]
      · simp [r, hx, wf.roots_iff_blocks x]
    · intro x
      unfold onBlock
      simp only [Finset.mem_insert]
      by_cases hx : x = r
      · subst hx; simp [r]
      · simp [r, hx, wf.roots_iff_states x]
    · exact Finset.mem_insert_of_mem wf.genesis_mem
    · rw [hgen_eq, hslotOf_ne hr_ne_gen.symm]
      exact wf.genesis_slot_zero
    · intro x hx hxne
      rcases Finset.mem_insert.mp hx with rfl | hxold
      · refine ⟨b.parentRoot, Finset.mem_insert_self r store.roots,
          Finset.mem_insert_of_mem hp_mem, hparent_r⟩
      · have hxr : x ≠ r := fun h ↦ hmem (h ▸ hxold)
        obtain ⟨p, hp⟩ := wf.nonGenesis_has_parent x hxold hxne
        refine ⟨p, Finset.mem_insert_of_mem hp.1, Finset.mem_insert_of_mem hp.2.1, ?_⟩
        rw [hparent_ne hxr]
        exact hp.2.2
    · intro x p hxp
      rcases Finset.mem_insert.mp hxp.1 with rfl | hxold
      · have hpar := hxp.2.2
        rw [hparent_r] at hpar
        have hp_eq : p = b.parentRoot := (Option.some.inj hpar).symm
        subst hp_eq
        have hp_ne_r : b.parentRoot ≠ r := fun h ↦ hmem (h ▸ hp_mem)
        rw [hslotOf_r, hslotOf_ne hp_ne_r]
        unfold BlockStore.slotOf
        rw [hbp]
        exact hslot_lt_pb
      · have hxr : x ≠ r := fun h ↦ hmem (h ▸ hxold)
        have hpar := hxp.2.2
        rw [hparent_ne hxr] at hpar
        have hxp_old : store.ParentRel x p := by
          by_cases hxgen : x = store.genesisRoot
          · subst hxgen
            have hnone : store.parent? store.genesisRoot = none := by
              unfold BlockStore.parent?
              exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
            rw [hnone] at hpar
            cases hpar
          · obtain ⟨q, hq⟩ := wf.nonGenesis_has_parent x hxold hxgen
            have hpq : p = q := Option.some.inj (hpar.symm.trans hq.2.2)
            exact hpq ▸ hq
        have hpr : p ≠ r := fun h ↦ hmem (h ▸ hxp_old.2.1)
        rw [hslotOf_ne hxr, hslotOf_ne hpr]
        exact wf.slot_lt_of_parentRel hxp_old
    · intro x bx hbx
      unfold onBlock at hbx
      dsimp only at hbx
      by_cases hx : x = H.hashBlock b
      · subst hx
        simp only [Function.update_self, Option.some.injEq] at hbx
        subst hbx
        rfl
      · simp only [Function.update_of_ne hx] at hbx
        exact wf.block_hash_eq hbx
    · intro x bx sx hbx hsx
      unfold onBlock at hbx hsx
      dsimp only at hbx hsx
      by_cases hx : x = H.hashBlock b
      · subst hx
        simp only [Function.update_self, Option.some.injEq] at hbx hsx
        subst hbx hsx hs'_eq
        refine ⟨stateTransition_preserves_valid H hsp_valid hb,
          stateTransition_slot_eq H sp b hb.slot_lt,
          stateTransition_latestBlockHeader H sp b,
          stateTransition_stateRoot_eq H sp b hb⟩
      · simp only [Function.update_of_ne hx] at hbx hsx
        exact wf.state_consistent hbx hsx

end Papers.arxiv_2110_12909

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Christian Winter, "Poset
   Ramsey numbers: large Boolean lattice versus a fixed poset", arXiv:2110.07648,
   https://arxiv.org/abs/2110.07648. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.PosetRamsey
public import PaperLib.Order.Extension.ForestPoset
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central

/-!
# Factorial Trees, $\mathcal{Y}$-Shrubs, and Almost Optimal Shrub Constructions

This module formalizes Sections 2.4 and 2.5 of Maria Axenovich and Christian Winter,
*Poset Ramsey numbers: large Boolean lattice versus a fixed poset* (`arXiv:2110.07648`):

1. **The factorial tree $\mathcal{O}(\mathcal{Y})$ (`Papers.arxiv_2110_07648.FactorialTree`)**:
   duplicate-free lists over ground type `β` ordered by list prefix (`List.IsPrefix`), equipped
   with `PartialOrder`, `OrderBot`, `Fintype` (without `DecidableEq`), `size`, underlying `Finset`
   `support` for `Y : Finset α`, predecessor `dropLast`, forest / principal-chain /
   unique-minimum / `FanPoset 2`-freeness properties, and the bijection between maximal elements
   and permutations yielding `|max(𝒪(β))| = |β|!`.
2. **$\mathcal{Y}$-shrubs, weak $\mathcal{Y}$-shrubs, and Proposition `obs_shrub`**:
   $\mathcal{Y}$-good tree embeddings (`Papers.arxiv_2110_07648.IsGoodTreeEmbedding`),
   $\mathcal{Y}$-shrubs in `↥(X ∪ Y).powerset` and `Finset α` (`Papers.arxiv_2110_07648.IsShrub`,
   `Papers.arxiv_2110_07648.HasMonoShrub`, `Papers.arxiv_2110_07648.IsShrubOn`,
   `Papers.arxiv_2110_07648.HasMonoShrubOn`), weak $\mathcal{Y}$-shrubs
   (`Papers.arxiv_2110_07648.IsWeakShrubMap`, `Papers.arxiv_2110_07648.IsWeakShrub`,
   `Papers.arxiv_2110_07648.HasMonoWeakShrub`), and
   `Papers.arxiv_2110_07648.isShrub_of_isWeakShrub` showing that every `FanPoset 2`-free weak
   $\mathcal{Y}$-shrub is a $\mathcal{Y}$-shrub.
3. **Almost optimal $\mathcal{Y}$-shrub construction (Proposition `canonical-shrub`)**: the general
   middle-layer antichain construction
   (`Papers.arxiv_2110_07648.exists_isShrub_of_card_ge_mul_choose`), the counterexample disproof
   of the literal `\min` phrasing in Proposition `canonical-shrub`
   (`Papers.arxiv_2110_07648.not_exists_isShrub_of_card_ge_min_counterexample`), and the sharp
   amended theorem with `\max` (`Papers.arxiv_2110_07648.exists_isShrub_of_card_ge_max`).

## Main declarations

- `Papers.arxiv_2110_07648.FactorialTree`, `Papers.arxiv_2110_07648.FactorialTree.size`,
  `Papers.arxiv_2110_07648.FactorialTree.support`,
  `Papers.arxiv_2110_07648.FactorialTree.dropLast`,
  `Papers.arxiv_2110_07648.FactorialTree.exists_gt_with_support_eq`,
  `Papers.arxiv_2110_07648.FactorialTree.lt_iff_le_dropLast`: the factorial tree
  $\mathcal{O}(\beta)$ and its order, support, and predecessor APIs.
- `Papers.arxiv_2110_07648.isForestPoset_factorialTree`,
  `Papers.arxiv_2110_07648.isChain_Iic_factorialTree`,
  `Papers.arxiv_2110_07648.existsUnique_isMin_factorialTree`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_factorialTree`,
  `Papers.arxiv_2110_07648.FactorialTree.isMax_iff_size_eq_card`,
  `Papers.arxiv_2110_07648.FactorialTree.isAntichain_setOf_isMax`,
  `Papers.arxiv_2110_07648.FactorialTree.card_isMax`: tree structure and maximal-antichain
  cardinality of `FactorialTree`.
- `Papers.arxiv_2110_07648.IsGoodTreeEmbedding`, `Papers.arxiv_2110_07648.IsShrub`,
  `Papers.arxiv_2110_07648.HasMonoShrub`, `Papers.arxiv_2110_07648.IsShrubOn`,
  `Papers.arxiv_2110_07648.HasMonoShrubOn`,
  `Papers.arxiv_2110_07648.hasMonoShrub_compl_iff_hasMonoShrubOn`,
  `Papers.arxiv_2110_07648.IsWeakShrubMap`, `Papers.arxiv_2110_07648.IsWeakShrub`,
  `Papers.arxiv_2110_07648.HasMonoWeakShrub`, `Papers.arxiv_2110_07648.isShrub_of_isWeakShrub`:
  $\mathcal{Y}$-shrubs, weak $\mathcal{Y}$-shrubs, and Proposition `obs_shrub`.
- `Papers.arxiv_2110_07648.not_exists_isShrub_of_card_ge_min_counterexample`,
  `Papers.arxiv_2110_07648.exists_isShrub_of_card_ge_mul_choose`,
  `Papers.arxiv_2110_07648.exists_isShrub_of_card_ge_max`: counterexample disproof and sharp
  amended Proposition `canonical-shrub`.

## Source correspondence

Corresponds to `Ramsey_Qn_V-preprint.tex`:
- Section 2.4 (lines 457–489): `Papers.arxiv_2110_07648.FactorialTree`,
  `Papers.arxiv_2110_07648.FactorialTree.size`, `Papers.arxiv_2110_07648.FactorialTree.support`,
  `Papers.arxiv_2110_07648.FactorialTree.dropLast`,
  `Papers.arxiv_2110_07648.isForestPoset_factorialTree`,
  `Papers.arxiv_2110_07648.isChain_Iic_factorialTree`,
  `Papers.arxiv_2110_07648.existsUnique_isMin_factorialTree`,
  `Papers.arxiv_2110_07648.isPosetPatternFree_fanPoset_two_factorialTree`,
  `Papers.arxiv_2110_07648.FactorialTree.card_isMax`,
  `Papers.arxiv_2110_07648.IsGoodTreeEmbedding`, `Papers.arxiv_2110_07648.IsShrub`,
  `Papers.arxiv_2110_07648.HasMonoShrub`, `Papers.arxiv_2110_07648.IsShrubOn`,
  `Papers.arxiv_2110_07648.HasMonoShrubOn`, `Papers.arxiv_2110_07648.IsWeakShrubMap`,
  `Papers.arxiv_2110_07648.IsWeakShrub`, `Papers.arxiv_2110_07648.HasMonoWeakShrub`.
- Proposition `\label{obs_shrub}` (lines 493–530):
  `Papers.arxiv_2110_07648.isShrub_of_isWeakShrub`, together with sharpness witness
  `Papers.arxiv_2110_07648.exists_isWeakShrub_and_not_isShrub`.
- Proposition `\label{canonical-shrub}` (lines 540–574):
  `Papers.arxiv_2110_07648.not_exists_isShrub_of_card_ge_min_counterexample`,
  `Papers.arxiv_2110_07648.exists_isShrub_of_card_ge_mul_choose`,
  `Papers.arxiv_2110_07648.exists_isShrub_of_card_ge_max`.
-/

@[expose] public section

namespace Papers.arxiv_2110_07648

open Order

/-! ### 1. The Factorial Tree $\mathcal{O}(\beta)$ -/

/-- The factorial tree $\mathcal{O}(\beta)$ on ground type `β`: the poset of duplicate-free lists
over `β` ordered by prefix (`List.IsPrefix`). -/
def FactorialTree (β : Type*) : Type _ :=
  {l : List β // l.Nodup}

namespace FactorialTree

section Basic

variable {β : Type*}

@[ext]
lemma ext {s t : FactorialTree β} (h : s.1 = t.1) : s = t := Subtype.ext h

/-- Prefix partial order on `FactorialTree β`: `s ≤ t ↔ s.1 <+: t.1`. -/
instance instPartialOrder (β : Type*) : PartialOrder (FactorialTree β) where
  le s t := s.1 <+: t.1
  le_refl s := List.prefix_refl s.1
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm _ _ hst hts := ext (hst.eq_of_length (le_antisymm hst.length_le hts.length_le))

@[simp, grind =]
lemma le_iff {s t : FactorialTree β} : s ≤ t ↔ s.1 <+: t.1 := Iff.rfl

@[grind =]
lemma lt_iff {s t : FactorialTree β} : s < t ↔ s.1 <+: t.1 ∧ s.1 ≠ t.1 :=
  lt_iff_le_and_ne.trans (and_congr_right' (not_congr FactorialTree.ext_iff))

/-- Bottom element of `FactorialTree β`, given by the empty duplicate-free list `[]`. -/
instance instOrderBot (β : Type*) : OrderBot (FactorialTree β) where
  bot := ⟨[], List.nodup_nil⟩
  bot_le _ := List.nil_prefix

@[simp, grind =]
lemma bot_coe : (⊥ : FactorialTree β).1 = [] := rfl

@[simp, grind =]
lemma coe_eq_nil_iff {s : FactorialTree β} : s.1 = [] ↔ s = ⊥ :=
  ⟨fun h ↦ ext h, fun h ↦ h ▸ rfl⟩

/-- Decidable equality on `FactorialTree β` when `β` has decidable equality. -/
instance instDecidableEq [DecidableEq β] : DecidableEq (FactorialTree β) :=
  inferInstanceAs (DecidableEq {l : List β // l.Nodup})

/-- Decidable `(· ≤ ·)` on `FactorialTree β` when `β` has decidable equality. -/
instance instDecidableLE [DecidableEq β] :
    DecidableRel (· ≤ · : FactorialTree β → FactorialTree β → Prop) :=
  fun s t ↦ inferInstanceAs (Decidable (s.1 <+: t.1))

/-- Finite-type instance on `FactorialTree β` for finite `β` (requiring no `DecidableEq β`). -/
instance instFintype [Fintype β] : Fintype (FactorialTree β) :=
  inferInstanceAs (Fintype {l : List β // l.Nodup})

/-- The size `|S|` of an element `s : FactorialTree β`, defined as `s.1.length`. -/
def size (s : FactorialTree β) : ℕ := s.1.length

lemma size_def (s : FactorialTree β) : s.size = s.1.length := rfl

@[simp, grind =]
lemma size_bot : (⊥ : FactorialTree β).size = 0 := rfl

@[simp, grind =]
lemma size_eq_zero_iff {s : FactorialTree β} : s.size = 0 ↔ s = ⊥ :=
  List.length_eq_zero_iff.trans coe_eq_nil_iff

lemma size_pos_iff {s : FactorialTree β} : 0 < s.size ↔ s ≠ ⊥ :=
  Nat.pos_iff_ne_zero.trans (not_congr size_eq_zero_iff)

/-- Monotonicity of `FactorialTree.size` with respect to the prefix order. -/
lemma size_mono {s t : FactorialTree β} (h : s ≤ t) : s.size ≤ t.size := h.length_le

/-- Every element of `FactorialTree β` over a finite type `β` has size at most `Fintype.card β`. -/
lemma size_le_card [Fintype β] (s : FactorialTree β) : s.size ≤ Fintype.card β :=
  s.2.length_le_card

/-- If `t.size ≤ s.size`, then `s ≤ t` holds if and only if `s = t`. -/
lemma le_iff_eq_of_size_le {s t : FactorialTree β} (h : t.size ≤ s.size) : s ≤ t ↔ s = t :=
  ⟨fun hst ↦ ext (hst.eq_of_length (le_antisymm hst.length_le h)), fun hst ↦ hst ▸ le_rfl⟩

/-- Strict prefix order on `FactorialTree β` holds iff `s ≤ t` and `s.size < t.size`. -/
lemma lt_iff_le_and_size_lt {s t : FactorialTree β} : s < t ↔ s ≤ t ∧ s.size < t.size := by
  rw [lt_iff_le_and_ne]
  refine and_congr_right fun hst ↦ ?_
  have hle : s.size ≤ t.size := hst.length_le
  exact ⟨fun hne ↦ lt_of_le_of_ne hle fun heq ↦ hne (ext (hst.eq_of_length heq)),
    fun hlt heq ↦ hlt.ne (congrArg size heq)⟩

/-- Strict monotonicity of `FactorialTree.size` under `(· < ·)`. -/
lemma size_strictMono {s t : FactorialTree β} (h : s < t) : s.size < t.size :=
  (lt_iff_le_and_size_lt.mp h).2

/-- Predecessor in `FactorialTree β` obtained by dropping the final entry of `s.1`
(fixing `⊥` when `s = ⊥`). -/
def dropLast (s : FactorialTree β) : FactorialTree β :=
  ⟨s.1.dropLast, s.1.dropLast_prefix.nodup s.2⟩

lemma dropLast_def (s : FactorialTree β) :
    s.dropLast = ⟨s.1.dropLast, s.1.dropLast_prefix.nodup s.2⟩ := rfl

@[simp, grind =]
lemma dropLast_coe (s : FactorialTree β) : s.dropLast.1 = s.1.dropLast := rfl

@[simp, grind =]
lemma dropLast_bot : (⊥ : FactorialTree β).dropLast = ⊥ := rfl

/-- `s.dropLast` is always a prefix of `s` in `FactorialTree β`. -/
lemma dropLast_le (s : FactorialTree β) : s.dropLast ≤ s := s.1.dropLast_prefix

@[simp, grind =]
lemma size_dropLast (s : FactorialTree β) : s.dropLast.size = s.size - 1 :=
  List.length_dropLast

/-- For any non-bottom element `s ≠ ⊥` of `FactorialTree β`, `s.dropLast.size + 1 = s.size`. -/
lemma size_dropLast_add_one {s : FactorialTree β} (hs : s ≠ ⊥) : s.dropLast.size + 1 = s.size := by
  have hpos : 0 < s.size := size_pos_iff.mpr hs
  rw [size_dropLast]; omega

/-- Every non-bottom element `s ≠ ⊥` of `FactorialTree β` strictly dominates `s.dropLast`. -/
lemma dropLast_lt {s : FactorialTree β} (hs : s ≠ ⊥) : s.dropLast < s := by
  rw [lt_iff_le_and_size_lt]
  have h := size_dropLast_add_one hs
  exact ⟨dropLast_le s, by omega⟩

/-- Unique immediate predecessor property in `FactorialTree β`: for `s ≠ ⊥`, `t < s` holds if and
only if `t ≤ s.dropLast`. -/
theorem lt_iff_le_dropLast {s : FactorialTree β} (hs : s ≠ ⊥) (t : FactorialTree β) :
    t < s ↔ t ≤ s.dropLast := by
  refine ⟨fun hts ↦ ?_, fun hle ↦ lt_of_le_of_lt hle (dropLast_lt hs)⟩
  rw [lt_iff_le_and_size_lt] at hts
  have hlen : t.1.length ≤ s.1.dropLast.length := by
    change t.size ≤ s.dropLast.size
    have := size_dropLast_add_one hs
    omega
  exact List.prefix_of_prefix_length_le hts.1 s.1.dropLast_prefix hlen

end Basic

section Support

variable {α : Type*} [DecidableEq α] {Y : Finset α}

/-- The underlying unordered `Finset α` $\underline{S}$ of an element `s : FactorialTree ↥Y`. -/
def support (s : FactorialTree ↥Y) : Finset α := (s.1.map Subtype.val).toFinset

lemma support_def (s : FactorialTree ↥Y) : s.support = (s.1.map Subtype.val).toFinset := rfl

@[simp, grind =]
lemma mem_support_iff {s : FactorialTree ↥Y} {x : α} :
    x ∈ s.support ↔ ∃ hx : x ∈ Y, (⟨x, hx⟩ : ↥Y) ∈ s.1 := by
  simp only [support_def, List.mem_toFinset, List.mem_map, Subtype.exists]
  exact ⟨fun ⟨a, ha, hmem, heq⟩ ↦ heq ▸ ⟨ha, hmem⟩, fun ⟨hx, hmem⟩ ↦ ⟨x, hx, hmem, rfl⟩⟩

@[simp, grind =]
lemma support_bot : (⊥ : FactorialTree ↥Y).support = ∅ := rfl

@[simp]
lemma support_subset (s : FactorialTree ↥Y) : s.support ⊆ Y :=
  fun _ hx ↦ (mem_support_iff.mp hx).1

@[simp, grind =]
lemma card_support (s : FactorialTree ↥Y) : s.support.card = s.size := by
  rw [support_def, List.toFinset_card_of_nodup (s.2.map Subtype.val_injective),
    List.length_map, size_def]

/-- Monotonicity of `FactorialTree.support`: if `s ≤ t`, then `s.support ⊆ t.support`. -/
lemma support_mono {s t : FactorialTree ↥Y} (h : s ≤ t) : s.support ⊆ t.support := by
  intro x hx
  obtain ⟨hxY, hmem⟩ := mem_support_iff.mp hx
  exact mem_support_iff.mpr ⟨hxY, List.IsPrefix.subset h hmem⟩

/-- Strict monotonicity of `FactorialTree.support`: if `s < t`, then `s.support ⊂ t.support`. -/
lemma support_strictMono {s t : FactorialTree ↥Y} (h : s < t) : s.support ⊂ t.support := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨support_mono h.le, fun heq ↦ ?_⟩
  have hcard : s.size = t.size := by simpa only [card_support] using congrArg Finset.card heq
  exact (size_strictMono h).ne hcard

/-- Any strict superset `V ⊆ Y` of `s.support` is realized as `t.support` for some strict
extension `t > s` in `FactorialTree ↥Y`. -/
theorem exists_gt_with_support_eq {s : FactorialTree ↥Y} {V : Finset α}
    (hsub : s.support ⊂ V) (hVY : V ⊆ Y) :
    ∃ t : FactorialTree ↥Y, s < t ∧ t.support = V := by
  classical
  let W : Finset ↥Y := Finset.univ.filter (fun y : ↥Y ↦ (y : α) ∈ V \ s.support)
  have hdisj : ∀ y ∈ s.1, y ∉ W.toList := fun y hy hyW ↦ by
    rw [Finset.mem_toList, Finset.mem_filter] at hyW
    exact (Finset.mem_sdiff.mp hyW.2).2 (mem_support_iff.mpr ⟨y.2, hy⟩)
  let t : FactorialTree ↥Y := ⟨s.1 ++ W.toList, s.2.append W.nodup_toList hdisj⟩
  have hsupp : t.support = V := by
    ext x
    rw [mem_support_iff]
    constructor
    · rintro ⟨hxY, hmem⟩
      rcases List.mem_append.mp hmem with hs | hW
      · exact hsub.subset (mem_support_iff.mpr ⟨hxY, hs⟩)
      · rw [Finset.mem_toList, Finset.mem_filter] at hW
        exact (Finset.mem_sdiff.mp hW.2).1
    · intro hxV
      refine ⟨hVY hxV, List.mem_append.mpr ?_⟩
      by_cases hxs : x ∈ s.support
      · exact Or.inl (mem_support_iff.mp hxs).2
      · right
        rw [Finset.mem_toList, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hxV, hxs⟩⟩
  refine ⟨t, lt_iff_le_and_size_lt.mpr ⟨List.prefix_append s.1 W.toList, ?_⟩, hsupp⟩
  rw [← card_support, ← card_support, hsupp]
  exact Finset.card_lt_card hsub

end Support

section Maximal

/-- Maximal elements of `FactorialTree β` are characterized by having size `Fintype.card β`. -/
theorem isMax_iff_size_eq_card {β : Type*} [Fintype β] {s : FactorialTree β} :
    IsMax s ↔ s.size = Fintype.card β := by
  classical
  constructor
  · intro hs
    by_contra hne
    have hlt : s.1.toFinset.card < (Finset.univ : Finset β).card := by
      rw [List.toFinset_card_of_nodup s.2, Finset.card_univ]
      exact lt_of_le_of_ne s.size_le_card hne
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [List.mem_toFinset] at hb
    have hnd : (s.1 ++ [b]).Nodup :=
      s.2.append (List.nodup_singleton b) fun _ hx hxb ↦ hb ((List.mem_singleton.mp hxb) ▸ hx)
    let t : FactorialTree β := ⟨s.1 ++ [b], hnd⟩
    have hts : t ≤ s := hs (List.prefix_append s.1 [b])
    have hlen : (s.1 ++ [b]).length ≤ s.1.length := hts.length_le
    simp at hlen
  · intro hsize t hst
    exact (le_iff_eq_of_size_le ((size_le_card t).trans_eq hsize.symm)).mp hst ▸ le_rfl

/-- Decidability of `IsMax` on `FactorialTree β` for finite `β` (requiring no `DecidableEq β`). -/
instance instDecidablePredIsMax {β : Type*} [Fintype β] :
    DecidablePred (IsMax : FactorialTree β → Prop) :=
  fun s ↦ decidable_of_iff' (s.size = Fintype.card β) isMax_iff_size_eq_card

/-- The maximal elements of `FactorialTree β` form an antichain. -/
theorem isAntichain_setOf_isMax {β : Type*} :
    IsAntichain (· ≤ ·) {s : FactorialTree β | IsMax s} :=
  fun _ hs _ _ hne hle ↦ hne (le_antisymm hle (hs hle))

/-- Explicit equivalence between maximal elements of `FactorialTree β` and bijections
`Fin (Fintype.card β) ≃ β`. -/
noncomputable def isMaxEquivFinEquiv {β : Type*} [Fintype β] :
    {s : FactorialTree β // IsMax s} ≃ (Fin (Fintype.card β) ≃ β) where
  toFun s :=
    let hsize : s.1.1.length = Fintype.card β := isMax_iff_size_eq_card.mp s.2
    let f : Fin (Fintype.card β) → β := fun i ↦ s.1.1[i.val]'(i.isLt.trans_eq hsize.symm)
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ hij ↦ Fin.ext ((s.1.2.getElem_inj_iff).mp hij), Fintype.card_fin _⟩)
  invFun e :=
    ⟨⟨List.ofFn e, List.nodup_ofFn.mpr e.injective⟩,
      isMax_iff_size_eq_card.mpr List.length_ofFn⟩
  left_inv s := by
    apply Subtype.ext; apply ext
    have hsize : s.1.1.length = Fintype.card β := isMax_iff_size_eq_card.mp s.2
    exact List.ext_getElem (by simp [hsize]) fun _ _ _ ↦ by simp
  right_inv e := by ext i; simp

@[simp, grind =]
lemma isMaxEquivFinEquiv_apply {β : Type*} [Fintype β]
    (s : {s : FactorialTree β // IsMax s}) (i : Fin (Fintype.card β)) :
    isMaxEquivFinEquiv s i =
      s.1.1[i.val]'(i.isLt.trans_eq (isMax_iff_size_eq_card.mp s.2).symm) :=
  rfl

@[simp, grind =]
lemma isMaxEquivFinEquiv_symm_coe {β : Type*} [Fintype β]
    (e : Fin (Fintype.card β) ≃ β) :
    (isMaxEquivFinEquiv.symm e).1.1 = List.ofFn e :=
  rfl

private noncomputable def isMaxEquivPermFin {β : Type*} [Fintype β] :
    {s : FactorialTree β // IsMax s} ≃ Equiv.Perm (Fin (Fintype.card β)) :=
  isMaxEquivFinEquiv.trans (Equiv.equivCongr (Equiv.refl _) (Fintype.equivFin β))

/-- The factorial tree `FactorialTree β` has `(Fintype.card β)!` maximal elements. -/
theorem card_isMax {β : Type*} [Fintype β] :
    Fintype.card {s : FactorialTree β // IsMax s} = (Fintype.card β).factorial := by
  rw [Fintype.card_congr isMaxEquivPermFin, Fintype.card_perm, Fintype.card_fin]

end Maximal

end FactorialTree

section TreeStructure

/-- Every factorial tree `FactorialTree β` is a forest poset (an up-tree). -/
theorem isForestPoset_factorialTree (β : Type*) : IsForestPoset (FactorialTree β) :=
  fun _ _ _ hxy hx'y ↦ List.prefix_or_prefix_of_prefix hxy hx'y

/-- Every principal lower cone `{t | t ≤ s}` in `FactorialTree β` is a chain. -/
theorem isChain_Iic_factorialTree {β : Type*} (s : FactorialTree β) :
    IsChain (· ≤ ·) (Set.Iic s) :=
  (isForestPoset_factorialTree β).isChain_Iic s

/-- The empty ordered subset `⊥` is the unique minimal element of `FactorialTree β`. -/
theorem existsUnique_isMin_factorialTree (β : Type*) :
    ∃! r : FactorialTree β, IsMin r :=
  ⟨⊥, isMin_bot, fun _ hr ↦ hr.eq_bot⟩

private lemma isPosetPatternFree_fanPoset_two_of_isForestPoset {P : Type*} [PartialOrder P]
    (hP : IsForestPoset P) : IsPosetPatternFree (FanPoset 2) P := by
  classical
  rw [isPosetPatternFree_iff, FanPoset.hasPosetPattern_iff]
  rintro ⟨t, A, hcard, hanti, hlt⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ ({a, b} : Finset P) := Finset.mem_insert_self a {b}
  have hb : b ∈ ({a, b} : Finset P) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  rcases hP (hlt a ha).le (hlt b hb).le with hab_le | hba_le
  · exact hanti ha hb hab hab_le
  · exact hanti hb ha hab.symm hba_le

/-- The factorial tree `FactorialTree β` contains no induced copy of $\Lambda$ (`FanPoset 2`). -/
theorem isPosetPatternFree_fanPoset_two_factorialTree (β : Type*) :
    IsPosetPatternFree (FanPoset 2) (FactorialTree β) :=
  isPosetPatternFree_fanPoset_two_of_isForestPoset (isForestPoset_factorialTree β)

end TreeStructure

/-! ### 2. $\mathcal{Y}$-Shrubs, Weak $\mathcal{Y}$-Shrubs, and Proposition `obs_shrub` -/

section ShrubDefs

/-- An order embedding `τ : FactorialTree ↥Y ↪o ↥(X ∪ Y).powerset` is `Y`-good if
`(τ s).1 ∩ Y = s.support` for every `s : FactorialTree ↥Y`. -/
def IsGoodTreeEmbedding {α : Type*} [DecidableEq α] (X Y : Finset α)
    (τ : FactorialTree ↥Y ↪o ↥(X ∪ Y).powerset) : Prop :=
  ∀ s : FactorialTree ↥Y, (τ s).1 ∩ Y = s.support

lemma isGoodTreeEmbedding_def {α : Type*} [DecidableEq α] (X Y : Finset α)
    (τ : FactorialTree ↥Y ↪o ↥(X ∪ Y).powerset) :
    IsGoodTreeEmbedding X Y τ = (∀ s : FactorialTree ↥Y, (τ s).1 ∩ Y = s.support) := rfl

@[scoped simp, scoped grind =]
lemma isGoodTreeEmbedding_iff {α : Type*} [DecidableEq α] {X Y : Finset α}
    {τ : FactorialTree ↥Y ↪o ↥(X ∪ Y).powerset} :
    IsGoodTreeEmbedding X Y τ ↔ ∀ s : FactorialTree ↥Y, (τ s).1 ∩ Y = s.support := Iff.rfl

/-- A subset `P : Set ↥(X ∪ Y).powerset` is a `Y`-shrub if it is the range of a `Y`-good order
embedding `FactorialTree ↥Y ↪o ↥(X ∪ Y).powerset`. -/
def IsShrub {α : Type*} [DecidableEq α] (X Y : Finset α) (P : Set ↥(X ∪ Y).powerset) : Prop :=
  ∃ τ : FactorialTree ↥Y ↪o ↥(X ∪ Y).powerset, IsGoodTreeEmbedding X Y τ ∧ Set.range τ = P

lemma isShrub_def {α : Type*} [DecidableEq α] (X Y : Finset α) (P : Set ↥(X ∪ Y).powerset) :
    IsShrub X Y P =
      (∃ τ : FactorialTree ↥Y ↪o ↥(X ∪ Y).powerset,
        IsGoodTreeEmbedding X Y τ ∧ Set.range τ = P) := rfl

@[scoped grind =]
lemma isShrub_iff {α : Type*} [DecidableEq α] {X Y : Finset α} {P : Set ↥(X ∪ Y).powerset} :
    IsShrub X Y P ↔
      ∃ τ : FactorialTree ↥Y ↪o ↥(X ∪ Y).powerset,
        IsGoodTreeEmbedding X Y τ ∧ Set.range τ = P := Iff.rfl

/-- A coloring `χ : ↥(X ∪ Y).powerset → κ` has a monochromatic `Y`-shrub in color `c` if some
`Y`-shrub `P` is constantly colored `c`. -/
def HasMonoShrub {α κ : Type*} [DecidableEq α] (X Y : Finset α)
    (χ : ↥(X ∪ Y).powerset → κ) (c : κ) : Prop :=
  ∃ P : Set ↥(X ∪ Y).powerset, IsShrub X Y P ∧ ∀ u ∈ P, χ u = c

lemma hasMonoShrub_def {α κ : Type*} [DecidableEq α] (X Y : Finset α)
    (χ : ↥(X ∪ Y).powerset → κ) (c : κ) :
    HasMonoShrub X Y χ c = (∃ P : Set ↥(X ∪ Y).powerset, IsShrub X Y P ∧ ∀ u ∈ P, χ u = c) := rfl

@[scoped grind =]
lemma hasMonoShrub_iff {α κ : Type*} [DecidableEq α] {X Y : Finset α}
    {χ : ↥(X ∪ Y).powerset → κ} {c : κ} :
    HasMonoShrub X Y χ c ↔ ∃ P : Set ↥(X ∪ Y).powerset, IsShrub X Y P ∧ ∀ u ∈ P, χ u = c :=
  Iff.rfl

/-- Characterization of `HasMonoShrub` directly via a monochromatic `Y`-good order embedding. -/
theorem hasMonoShrub_iff_exists_goodTreeEmbedding {α κ : Type*} [DecidableEq α]
    {X Y : Finset α} {χ : ↥(X ∪ Y).powerset → κ} {c : κ} :
    HasMonoShrub X Y χ c ↔
      ∃ τ : FactorialTree ↥Y ↪o ↥(X ∪ Y).powerset,
        IsGoodTreeEmbedding X Y τ ∧ ∀ s, χ (τ s) = c := by
  constructor
  · rintro ⟨_, ⟨τ, hgood, rfl⟩, hmono⟩; exact ⟨τ, hgood, fun s ↦ hmono (τ s) ⟨s, rfl⟩⟩
  · rintro ⟨τ, hgood, hmono⟩
    exact ⟨Set.range τ, ⟨τ, hgood, rfl⟩, by rintro _ ⟨s, rfl⟩; exact hmono s⟩

/-- Ambient-`Finset α` `Y`-shrub predicate: `P : Set (Finset α)` is the range of an order embedding
`τ : FactorialTree ↥Y ↪o Finset α` satisfying `τ s ∩ Y = s.support` for all `s`. -/
def IsShrubOn {α : Type*} [DecidableEq α] (Y : Finset α) (P : Set (Finset α)) : Prop :=
  ∃ τ : FactorialTree ↥Y ↪o Finset α, (∀ s, τ s ∩ Y = s.support) ∧ Set.range τ = P

lemma isShrubOn_def {α : Type*} [DecidableEq α] (Y : Finset α) (P : Set (Finset α)) :
    IsShrubOn Y P =
      (∃ τ : FactorialTree ↥Y ↪o Finset α, (∀ s, τ s ∩ Y = s.support) ∧ Set.range τ = P) := rfl

@[scoped grind =]
lemma isShrubOn_iff {α : Type*} [DecidableEq α] {Y : Finset α} {P : Set (Finset α)} :
    IsShrubOn Y P ↔
      ∃ τ : FactorialTree ↥Y ↪o Finset α, (∀ s, τ s ∩ Y = s.support) ∧ Set.range τ = P := Iff.rfl

/-- A coloring `χ : Finset α → κ` contains a monochromatic `Y`-shrub in color `c`. -/
def HasMonoShrubOn {α κ : Type*} [DecidableEq α] (Y : Finset α) (χ : Finset α → κ) (c : κ) : Prop :=
  ∃ P : Set (Finset α), IsShrubOn Y P ∧ ∀ u ∈ P, χ u = c

lemma hasMonoShrubOn_def {α κ : Type*} [DecidableEq α] (Y : Finset α)
    (χ : Finset α → κ) (c : κ) :
    HasMonoShrubOn Y χ c = (∃ P : Set (Finset α), IsShrubOn Y P ∧ ∀ u ∈ P, χ u = c) := rfl

@[scoped grind =]
lemma hasMonoShrubOn_iff {α κ : Type*} [DecidableEq α] {Y : Finset α}
    {χ : Finset α → κ} {c : κ} :
    HasMonoShrubOn Y χ c ↔ ∃ P : Set (Finset α), IsShrubOn Y P ∧ ∀ u ∈ P, χ u = c := Iff.rfl

/-- Characterization of `HasMonoShrubOn` directly via an order embedding into `Finset α`. -/
theorem hasMonoShrubOn_iff_exists_embedding {α κ : Type*} [DecidableEq α]
    {Y : Finset α} {χ : Finset α → κ} {c : κ} :
    HasMonoShrubOn Y χ c ↔
      ∃ τ : FactorialTree ↥Y ↪o Finset α, (∀ s, τ s ∩ Y = s.support) ∧ ∀ s, χ (τ s) = c := by
  constructor
  · rintro ⟨_, ⟨τ, hgood, rfl⟩, hmono⟩; exact ⟨τ, hgood, fun s ↦ hmono (τ s) ⟨s, rfl⟩⟩
  · rintro ⟨τ, hgood, hmono⟩
    exact ⟨Set.range τ, ⟨τ, hgood, rfl⟩, by rintro _ ⟨s, rfl⟩; exact hmono s⟩

/-- On a finite ground type `α`, having a monochromatic `Y`-shrub in
`↥((Finset.univ \ Y) ∪ Y).powerset` coincides with `HasMonoShrubOn Y`. -/
theorem hasMonoShrub_compl_iff_hasMonoShrubOn {α κ : Type*} [Fintype α] [DecidableEq α]
    (Y : Finset α) (χ : Finset α → κ) (c : κ) :
    HasMonoShrub (Finset.univ \ Y) Y (fun u ↦ χ u.1) c ↔ HasMonoShrubOn Y χ c := by
  rw [hasMonoShrub_iff_exists_goodTreeEmbedding, hasMonoShrubOn_iff_exists_embedding]
  have huniv : ∀ s : Finset α, s ∈ ((Finset.univ \ Y) ∪ Y).powerset := fun s ↦ by
    rw [Finset.sdiff_union_of_subset (Finset.subset_univ Y), Finset.mem_powerset]
    exact Finset.subset_univ s
  constructor
  · rintro ⟨τ, hgood, hχ⟩
    exact ⟨⟨⟨fun s ↦ (τ s).1, fun _ _ h ↦ τ.injective (Subtype.ext h)⟩, τ.map_rel_iff⟩,
      hgood, hχ⟩
  · rintro ⟨τ', hgood, hχ⟩
    exact ⟨⟨⟨fun s ↦ ⟨τ' s, huniv (τ' s)⟩,
      fun _ _ h ↦ τ'.injective (congrArg Subtype.val h)⟩, τ'.map_rel_iff⟩, hgood, hχ⟩

/-- Every `Y`-shrub `P` in `↥(X ∪ Y).powerset` is a forest poset. -/
theorem IsShrub.isForestPoset {α : Type*} [DecidableEq α] {X Y : Finset α}
    {P : Set ↥(X ∪ Y).powerset} (hP : IsShrub X Y P) : IsForestPoset ↥P := by
  obtain ⟨τ, -, rfl⟩ := hP
  exact τ.orderIso.isForestPoset_iff.mp (isForestPoset_factorialTree ↥Y)

/-- Every `Y`-shrub `P` in `Finset α` (`IsShrubOn Y P`) is a forest poset. -/
theorem IsShrubOn.isForestPoset {α : Type*} [DecidableEq α] {Y : Finset α}
    {P : Set (Finset α)} (hP : IsShrubOn Y P) : IsForestPoset ↥P := by
  obtain ⟨τ, -, rfl⟩ := hP
  exact τ.orderIso.isForestPoset_iff.mp (isForestPoset_factorialTree ↥Y)

/-- Every `Y`-shrub `P : Set (Finset α)` (`IsShrubOn Y P`) contains an antichain of cardinality
`Y.card !`. -/
theorem IsShrubOn.exists_isAntichain_card_eq_factorial {α : Type*} [DecidableEq α]
    {Y : Finset α} {P : Set (Finset α)} (hP : IsShrubOn Y P) :
    ∃ M : Finset (Finset α), (M : Set (Finset α)) ⊆ P ∧
      IsAntichain (· ⊆ ·) (M : Set (Finset α)) ∧ M.card = Y.card.factorial := by
  obtain ⟨τ, -, rfl⟩ := hP
  let f : {s : FactorialTree ↥Y // IsMax s} → Finset α := fun s ↦ τ s.1
  have hf_inj : Function.Injective f := fun _ _ h ↦ Subtype.ext (τ.injective h)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact ⟨s.1, rfl⟩
  · intro u hu v hv hne hle
    obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨s₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact FactorialTree.isAntichain_setOf_isMax s₁.2 s₂.2
      (fun h ↦ hne (congrArg τ h)) (τ.map_rel_iff.mp hle)
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
      FactorialTree.card_isMax, Fintype.card_coe]

/-- Translating every vertex of a `Y`-shrub `P` in `↥(A ∪ Y).powerset` by uniting with a set `X`
disjoint from `A ∪ Y` yields a `Y`-shrub in `Finset α` (`IsShrubOn Y`). -/
theorem IsShrub.isShrubOn_image_union {α : Type*} [DecidableEq α] {A Y X : Finset α}
    {P : Set ↥(A ∪ Y).powerset} (hP : IsShrub A Y P) (hX : Disjoint X (A ∪ Y)) :
    IsShrubOn Y ((fun u : ↥(A ∪ Y).powerset ↦ u.1 ∪ X) '' P) := by
  obtain ⟨τ, hgood, rfl⟩ := hP
  have hXY : X ∩ Y = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp (hX.mono_right Finset.subset_union_right)
  have hmap_le : ∀ s t : FactorialTree ↥Y, (τ s).1 ∪ X ⊆ (τ t).1 ∪ X ↔ s ≤ t := by
    intro s t
    refine ⟨fun hsub ↦ τ.map_rel_iff.mp fun a ha ↦ ?_,
      fun hst ↦ Finset.union_subset_union_left (τ.map_rel_iff.mpr hst)⟩
    have haAY : a ∈ A ∪ Y := Finset.mem_powerset.mp (τ s).2 ha
    rcases Finset.mem_union.mp (hsub (Finset.mem_union_left X ha)) with hat | haX
    · exact hat
    · exact (Finset.disjoint_left.mp hX haX haAY).elim
  let τ' : FactorialTree ↥Y ↪o Finset α := OrderEmbedding.ofMapLEIff (fun s ↦ (τ s).1 ∪ X) hmap_le
  refine ⟨τ', fun s ↦ ?_, by ext v; simp [τ']⟩
  change ((τ s).1 ∪ X) ∩ Y = s.support
  rw [Finset.union_inter_distrib_right, hgood s, hXY, Finset.union_empty]

/-- A map `τ : FactorialTree ↥Y → ↥(X ∪ Y).powerset` witnesses a weak `Y`-shrub if
`(τ s).1 ∩ Y = s.support` for all `s` and `τ` is strictly monotone. -/
def IsWeakShrubMap {α : Type*} [DecidableEq α] (X Y : Finset α)
    (τ : FactorialTree ↥Y → ↥(X ∪ Y).powerset) : Prop :=
  (∀ s, (τ s).1 ∩ Y = s.support) ∧ StrictMono τ

lemma isWeakShrubMap_def {α : Type*} [DecidableEq α] (X Y : Finset α)
    (τ : FactorialTree ↥Y → ↥(X ∪ Y).powerset) :
    IsWeakShrubMap X Y τ = ((∀ s, (τ s).1 ∩ Y = s.support) ∧ StrictMono τ) := rfl

@[scoped grind =]
lemma isWeakShrubMap_iff {α : Type*} [DecidableEq α] {X Y : Finset α}
    {τ : FactorialTree ↥Y → ↥(X ∪ Y).powerset} :
    IsWeakShrubMap X Y τ ↔ (∀ s, (τ s).1 ∩ Y = s.support) ∧ StrictMono τ := Iff.rfl

/-- A subset `P : Set ↥(X ∪ Y).powerset` is a weak `Y`-shrub if it is the range of a weak `Y`-shrub
map `FactorialTree ↥Y → ↥(X ∪ Y).powerset`. -/
def IsWeakShrub {α : Type*} [DecidableEq α] (X Y : Finset α) (P : Set ↥(X ∪ Y).powerset) : Prop :=
  ∃ τ : FactorialTree ↥Y → ↥(X ∪ Y).powerset, IsWeakShrubMap X Y τ ∧ Set.range τ = P

lemma isWeakShrub_def {α : Type*} [DecidableEq α] (X Y : Finset α)
    (P : Set ↥(X ∪ Y).powerset) :
    IsWeakShrub X Y P =
      (∃ τ : FactorialTree ↥Y → ↥(X ∪ Y).powerset, IsWeakShrubMap X Y τ ∧ Set.range τ = P) := rfl

@[scoped grind =]
lemma isWeakShrub_iff {α : Type*} [DecidableEq α] {X Y : Finset α}
    {P : Set ↥(X ∪ Y).powerset} :
    IsWeakShrub X Y P ↔
      ∃ τ : FactorialTree ↥Y → ↥(X ∪ Y).powerset, IsWeakShrubMap X Y τ ∧ Set.range τ = P := Iff.rfl

/-- Every `Y`-shrub is a weak `Y`-shrub. -/
theorem IsShrub.isWeakShrub {α : Type*} [DecidableEq α] {X Y : Finset α}
    {P : Set ↥(X ∪ Y).powerset} (h : IsShrub X Y P) : IsWeakShrub X Y P :=
  let ⟨τ, hgood, hr⟩ := h; ⟨τ, ⟨hgood, τ.strictMono⟩, hr⟩

/-- A coloring `χ : ↥(X ∪ Y).powerset → κ` has a monochromatic weak `Y`-shrub in color `c` if some
weak `Y`-shrub `P` is constantly colored `c`. -/
def HasMonoWeakShrub {α κ : Type*} [DecidableEq α] (X Y : Finset α)
    (χ : ↥(X ∪ Y).powerset → κ) (c : κ) : Prop :=
  ∃ P : Set ↥(X ∪ Y).powerset, IsWeakShrub X Y P ∧ ∀ u ∈ P, χ u = c

lemma hasMonoWeakShrub_def {α κ : Type*} [DecidableEq α] (X Y : Finset α)
    (χ : ↥(X ∪ Y).powerset → κ) (c : κ) :
    HasMonoWeakShrub X Y χ c =
      (∃ P : Set ↥(X ∪ Y).powerset, IsWeakShrub X Y P ∧ ∀ u ∈ P, χ u = c) := rfl

@[scoped grind =]
lemma hasMonoWeakShrub_iff {α κ : Type*} [DecidableEq α] {X Y : Finset α}
    {χ : ↥(X ∪ Y).powerset → κ} {c : κ} :
    HasMonoWeakShrub X Y χ c ↔
      ∃ P : Set ↥(X ∪ Y).powerset, IsWeakShrub X Y P ∧ ∀ u ∈ P, χ u = c := Iff.rfl

/-- Characterization of `HasMonoWeakShrub` directly via a monochromatic weak `Y`-shrub map. -/
theorem hasMonoWeakShrub_iff_exists_weakShrubMap {α κ : Type*} [DecidableEq α]
    {X Y : Finset α} {χ : ↥(X ∪ Y).powerset → κ} {c : κ} :
    HasMonoWeakShrub X Y χ c ↔
      ∃ τ : FactorialTree ↥Y → ↥(X ∪ Y).powerset,
        IsWeakShrubMap X Y τ ∧ ∀ s, χ (τ s) = c := by
  constructor
  · rintro ⟨_, ⟨τ, hweak, rfl⟩, hmono⟩; exact ⟨τ, hweak, fun s ↦ hmono (τ s) ⟨s, rfl⟩⟩
  · rintro ⟨τ, hweak, hmono⟩
    exact ⟨Set.range τ, ⟨τ, hweak, rfl⟩, by rintro _ ⟨s, rfl⟩; exact hmono s⟩

end ShrubDefs

section ObsShrub

private def listLcp {β : Type*} [DecidableEq β] : List β → List β → List β
  | a :: l₁, b :: l₂ => if a = b then a :: listLcp l₁ l₂ else []
  | _, _ => []

private lemma listLcp_comm {β : Type*} [DecidableEq β] :
    ∀ l₁ l₂ : List β, listLcp l₁ l₂ = listLcp l₂ l₁
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l₁, b :: l₂ => by
    unfold listLcp
    by_cases hab : a = b
    · subst hab; simp [listLcp_comm l₁ l₂]
    · have hba : b ≠ a := Ne.symm hab; simp [hab, hba]

private lemma listLcp_prefix_left {β : Type*} [DecidableEq β] :
    ∀ l₁ l₂ : List β, listLcp l₁ l₂ <+: l₁
  | [], _ => List.nil_prefix
  | _ :: _, [] => List.nil_prefix
  | a :: l₁, b :: l₂ => by
    unfold listLcp
    split_ifs with h
    · obtain ⟨t, ht⟩ := listLcp_prefix_left l₁ l₂
      exact ⟨t, by simp [ht]⟩
    · exact List.nil_prefix

private lemma listLcp_prefix_right {β : Type*} [DecidableEq β] (l₁ l₂ : List β) :
    listLcp l₁ l₂ <+: l₂ :=
  listLcp_comm l₁ l₂ ▸ listLcp_prefix_left l₂ l₁

private lemma listLcp_getElem_ne {β : Type*} [DecidableEq β] :
    ∀ (l₁ l₂ : List β) (h₁ : (listLcp l₁ l₂).length < l₁.length)
      (h₂ : (listLcp l₁ l₂).length < l₂.length),
      l₁[(listLcp l₁ l₂).length]'h₁ ≠ l₂[(listLcp l₁ l₂).length]'h₂
  | [], _, h₁, _ => by simp [listLcp] at h₁
  | _ :: _, [], _, h₂ => by simp [listLcp] at h₂
  | a :: l₁, b :: l₂, h₁, h₂ => by
    by_cases hab : a = b
    · subst hab
      have h₁' : (listLcp l₁ l₂).length < l₁.length := by simpa [listLcp] using h₁
      have h₂' : (listLcp l₁ l₂).length < l₂.length := by simpa [listLcp] using h₂
      simpa [listLcp] using listLcp_getElem_ne l₁ l₂ h₁' h₂'
    · simp [listLcp, hab]

private lemma not_mem_take_of_lcp_lt {β : Type*} [DecidableEq β]
    {s t : FactorialTree β} {k : ℕ} (hk : k = (listLcp s.1 t.1).length)
    (hks : k < s.1.length) (hkt : k < t.1.length) :
    s.1[k]'hks ∉ t.1.take (k + 1) := by
  intro hmem
  obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
  rw [List.length_take] at hj
  have hjk : j < k + 1 := lt_of_lt_of_le hj (Nat.min_le_left _ _)
  rw [List.getElem_take] at heq
  have hr₁ : listLcp s.1 t.1 <+: s.1 := listLcp_prefix_left s.1 t.1
  have hr₂ : listLcp s.1 t.1 <+: t.1 := listLcp_prefix_right s.1 t.1
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hjlt | rfl
  · have hjr : j < (listLcp s.1 t.1).length := hk ▸ hjlt
    have hsame : s.1[j]'(hjlt.trans hks) = s.1[k]'hks := by
      rw [← hr₁.getElem hjr, hr₂.getElem hjr, heq]
    exact hjlt.ne ((s.2.getElem_inj_iff).mp hsame)
  · subst hk
    exact listLcp_getElem_ne s.1 t.1 hks hkt heq.symm

/-- Every weak `Y`-shrub `P` in `↥(X ∪ Y).powerset` that contains no induced copy of `FanPoset 2`
($\Lambda$) is a genuine `Y`-shrub. -/
theorem isShrub_of_isWeakShrub {α : Type*} [DecidableEq α] {X Y : Finset α}
    {P : Set ↥(X ∪ Y).powerset} (hw : IsWeakShrub X Y P)
    (hfree : IsPosetPatternFree (FanPoset 2) ↥P) :
    IsShrub X Y P := by
  obtain ⟨τ, ⟨hinter, hstrict⟩, hrange⟩ := hw
  suffices hiff : ∀ s t : FactorialTree ↥Y, τ s ≤ τ t ↔ s ≤ t by
    exact ⟨OrderEmbedding.ofMapLEIff τ hiff, hinter, hrange⟩
  intro s t
  refine ⟨fun hτ ↦ ?_, fun hst ↦ hstrict.monotone hst⟩
  have hsupp : s.support ⊆ t.support := by
    rw [← hinter s, ← hinter t]; exact Finset.inter_subset_inter_right hτ
  have hsize : s.1.length ≤ t.1.length := by
    change s.size ≤ t.size
    rw [← FactorialTree.card_support, ← FactorialTree.card_support]
    exact Finset.card_le_card hsupp
  let k := (listLcp s.1 t.1).length
  have hr₁ : listLcp s.1 t.1 <+: s.1 := listLcp_prefix_left s.1 t.1
  have hr₂ : listLcp s.1 t.1 <+: t.1 := listLcp_prefix_right s.1 t.1
  rcases eq_or_lt_of_le hr₁.length_le with hkeq | hks
  · rw [FactorialTree.le_iff, ← hr₁.eq_of_length hkeq]; exact hr₂
  · have hkt : k < t.1.length := hks.trans_le hsize
    by_cases hkt1 : t.1.length ≤ k + 1
    · exfalso
      have hlen_s : s.size = k + 1 := by change s.1.length = k + 1; omega
      have hlen_t : t.size = k + 1 := by change t.1.length = k + 1; omega
      have hsupp_eq : s.support = t.support :=
        Finset.eq_of_subset_of_card_le hsupp (by simp [hlen_s, hlen_t])
      have hy_mem_s : (s.1[k]'hks : α) ∈ s.support :=
        FactorialTree.mem_support_iff.mpr ⟨(s.1[k]'hks).2, List.getElem_mem hks⟩
      rw [hsupp_eq, FactorialTree.mem_support_iff] at hy_mem_s
      have htake : t.1.take (k + 1) = t.1 := List.take_of_length_le hkt1
      exact not_mem_take_of_lcp_lt rfl hks hkt (htake.symm ▸ hy_mem_s.2)
    · exfalso
      have hkt_gt : k + 1 < t.1.length := Nat.lt_of_not_ge hkt1
      let s' : FactorialTree ↥Y := ⟨s.1.take (k + 1), (List.take_prefix _ _).nodup s.2⟩
      let t' : FactorialTree ↥Y := ⟨t.1.take (k + 1), (List.take_prefix _ _).nodup t.2⟩
      have hs'_len : s'.1.length = k + 1 :=
        (List.length_take).trans (Nat.min_eq_left (Nat.succ_le_of_lt hks))
      have ht'_len : t'.1.length = k + 1 :=
        (List.length_take).trans (Nat.min_eq_left (Nat.succ_le_of_lt hkt))
      have ht'_lt : t' < t := FactorialTree.lt_iff_le_and_size_lt.mpr
        ⟨List.take_prefix (k + 1) t.1, by change t'.1.length < t.1.length; omega⟩
      have hτs'_lt : τ s' < τ t :=
        lt_of_le_of_ne ((hstrict.monotone (List.take_prefix (k + 1) s.1)).trans hτ) fun heq ↦ by
          have hcard : s'.support.card = t.support.card := by
            rw [← hinter s', ← hinter t, heq]
          rw [FactorialTree.card_support, FactorialTree.card_support] at hcard
          change s'.1.length = t.1.length at hcard
          omega
      have hτt'_lt : τ t' < τ t := hstrict ht'_lt
      have hnot_st : ¬ τ s' ≤ τ t' := fun hle ↦ by
        have hsub : s'.support ⊆ t'.support := by
          rw [← hinter s', ← hinter t']; exact Finset.inter_subset_inter_right hle
        have hk1 : k < s'.1.length := by omega
        have hmem_s' : s.1[k]'hks ∈ s'.1 :=
          (List.getElem_take (xs := s.1) (i := k) (j := k + 1)) ▸ List.getElem_mem hk1
        have hmem_supp : (s.1[k]'hks : α) ∈ t'.support :=
          hsub (FactorialTree.mem_support_iff.mpr ⟨(s.1[k]'hks).2, hmem_s'⟩)
        exact not_mem_take_of_lcp_lt rfl hks hkt (FactorialTree.mem_support_iff.mp hmem_supp).2
      have hnot_ts : ¬ τ t' ≤ τ s' := fun hle ↦ by
        have hsub : t'.support ⊆ s'.support := by
          rw [← hinter t', ← hinter s']; exact Finset.inter_subset_inter_right hle
        have hk1 : k < t'.1.length := by omega
        have hmem_t' : t.1[k]'hkt ∈ t'.1 :=
          (List.getElem_take (xs := t.1) (i := k) (j := k + 1)) ▸ List.getElem_mem hk1
        have hmem_supp : (t.1[k]'hkt : α) ∈ s'.support :=
          hsub (FactorialTree.mem_support_iff.mpr ⟨(t.1[k]'hkt).2, hmem_t'⟩)
        have hk_symm : k = (listLcp t.1 s.1).length := by rw [listLcp_comm]
        exact not_mem_take_of_lcp_lt hk_symm hkt hks
          (FactorialTree.mem_support_iff.mp hmem_supp).2
      let uTop : ↥P := ⟨τ t, hrange ▸ ⟨t, rfl⟩⟩
      let u₁ : ↥P := ⟨τ s', hrange ▸ ⟨s', rfl⟩⟩
      let u₂ : ↥P := ⟨τ t', hrange ▸ ⟨t', rfl⟩⟩
      have hu_ne : u₁ ≠ u₂ := fun h ↦ hnot_st (congrArg Subtype.val h).le
      refine hfree (FanPoset.hasPosetPattern_iff.mpr ⟨uTop, {u₁, u₂},
        Finset.card_pair hu_ne, ?_, ?_⟩)
      · intro a ha b hb hne hle
        rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hne rfl
        · exact hnot_st hle
        · exact hnot_ts hle
        · exact hne rfl
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hτs'_lt
        · rw [Finset.mem_singleton.mp ha']; exact hτt'_lt

/-- If a coloring `χ : ↥(X ∪ Y).powerset → κ` has a monochromatic weak `Y`-shrub in color `c` and
contains no monochromatic induced copy of `FanPoset 2` in color `c`, then `χ` has a monochromatic
`Y`-shrub in color `c`. -/
theorem hasMonoShrub_of_hasMonoWeakShrub {α κ : Type*} [DecidableEq α] {X Y : Finset α}
    {χ : ↥(X ∪ Y).powerset → κ} {c : κ} (hw : HasMonoWeakShrub X Y χ c)
    (hfree : ¬ HasMonoPosetCopy (FanPoset 2) χ c) :
    HasMonoShrub X Y χ c := by
  obtain ⟨P, hP, hmono⟩ := hw
  refine ⟨P, isShrub_of_isWeakShrub hP ?_, hmono⟩
  rw [isPosetPatternFree_iff, hasPosetPattern_iff_nonempty_orderEmbedding]
  rintro ⟨g⟩
  exact hfree ⟨⟨⟨fun x ↦ (g x).1, fun _ _ h ↦ g.injective (Subtype.ext h)⟩, g.map_rel_iff⟩,
    fun x ↦ hmono (g x).1 (g x).2⟩

/-- Hypothesis-sharpness witness for `Order.isShrub_of_isWeakShrub`: on `X = ∅` and `Y = {0, 1}`,
the full Boolean lattice `Set.univ : Set ↥(X ∪ Y).powerset` is a weak `Y`-shrub (`s ↦ s.support`)
that is not a `Y`-shrub because `|𝒪(Y)| = 5 > 4 = |𝒬(Y)|`. -/
theorem exists_isWeakShrub_and_not_isShrub :
    ∃ (X Y : Finset (Fin 2)) (P : Set ↥(X ∪ Y).powerset),
      Disjoint X Y ∧ IsWeakShrub X Y P ∧ ¬ IsShrub X Y P := by
  let X : Finset (Fin 2) := ∅
  let Y : Finset (Fin 2) := Finset.univ
  let τ : FactorialTree ↥Y → ↥(X ∪ Y).powerset := fun s ↦
    ⟨s.support, Finset.mem_powerset.mpr (s.support_subset.trans Finset.subset_union_right)⟩
  refine ⟨X, Y, Set.range τ, Finset.disjoint_empty_left Y,
    ⟨τ, ⟨fun s ↦ Finset.inter_eq_left.mpr s.support_subset,
      fun _ _ hst ↦ FactorialTree.support_strictMono hst⟩, rfl⟩, ?_⟩
  rintro ⟨τ', -, -⟩
  have hcard_le : Fintype.card (FactorialTree ↥Y) ≤ Fintype.card ↥(X ∪ Y).powerset :=
    Fintype.card_le_of_injective τ' τ'.injective
  have hcard_pow : Fintype.card ↥(X ∪ Y).powerset = 4 := by decide
  let y₀ : ↥Y := ⟨0, Finset.mem_univ 0⟩
  let y₁ : ↥Y := ⟨1, Finset.mem_univ 1⟩
  let S₅ : Finset (FactorialTree ↥Y) :=
    {⟨[], by decide⟩, ⟨[y₀], by decide⟩, ⟨[y₁], by decide⟩,
     ⟨[y₀, y₁], by decide⟩, ⟨[y₁, y₀], by decide⟩}
  have hS₅ : S₅.card = 5 := by decide
  have h5_le : 5 ≤ Fintype.card (FactorialTree ↥Y) := hS₅ ▸ Finset.card_le_univ S₅
  omega

end ObsShrub

/-! ### 3. Almost Optimal Shrub Construction & Source Erratum 1 -/

section CanonicalShrub

private lemma div_exp_one_pow_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have hsum : ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by simp
  have hle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k :=
    (hterm.trans hsum).trans_eq hexp
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ k := pow_pos (Real.exp_pos 1) k
  rw [div_pow, div_le_iff₀ hexp_pos]
  linarith [(div_le_iff₀ hfac_pos).mp hle]

/-- Counterexample showing that replacing `max` by `min` in `Order.exists_isShrub_of_card_ge_max`
fails: at `k = 16384` and `N = 12 * 16384`, choosing disjoint `Y, A ⊆ Fin N` with `|Y| = 16384` and
`|A| = 11 * 16384` satisfies `16384 * min (log₂ 16384 + log₂ (log₂ 16384)) 11 ≤ |A|`, yet no
`Y`-shrub exists in `↥(A ∪ Y).powerset` because `2 ^ (12 * 16384) < 16384!`. -/
theorem not_exists_isShrub_of_card_ge_min_counterexample :
    ∃ (N : ℕ) (A Y : Finset (Fin N)),
      Y.card = 16384 ∧ Disjoint A Y ∧
      (16384 : ℝ) * min (Real.logb 2 16384 + Real.logb 2 (Real.logb 2 16384)) 11 ≤
        (A.card : ℝ) ∧
      ¬ ∃ P : Set ↥(A ∪ Y).powerset, IsShrub A Y P := by
  let N : ℕ := 12 * 16384
  have hleN : 16384 ≤ N := by norm_num [N]
  let Y : Finset (Fin N) := (Finset.univ : Finset (Fin 16384)).map (Fin.castLEEmb hleN)
  let A : Finset (Fin N) := Finset.univ \ Y
  have hYcard : Y.card = 16384 := by rw [Finset.card_map, Finset.card_fin]
  have hdisj : Disjoint A Y :=
    Finset.disjoint_left.mpr fun _ hxA hxY ↦ (Finset.mem_sdiff.mp hxA).2 hxY
  have hAcard : A.card = 11 * 16384 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_fin, hYcard]
    norm_num [N]
  refine ⟨N, A, Y, hYcard, hdisj, ?_, ?_⟩
  · calc (16384 : ℝ) * min (Real.logb 2 16384 + Real.logb 2 (Real.logb 2 16384)) 11
        ≤ (16384 : ℝ) * 11 := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (A.card : ℝ) := by rw [hAcard]; norm_num
  · rintro ⟨_, τ, -, -⟩
    have hinj : Function.Injective (fun s : {s : FactorialTree ↥Y // IsMax s} ↦ τ s.1) :=
      fun _ _ h ↦ Subtype.ext (τ.injective h)
    have hcard_le :
        Fintype.card {s : FactorialTree ↥Y // IsMax s} ≤ Fintype.card ↥(A ∪ Y).powerset :=
      Fintype.card_le_of_injective _ hinj
    rw [FactorialTree.card_isMax, Fintype.card_coe, hYcard, Fintype.card_coe,
      Finset.card_powerset, Finset.sdiff_union_of_subset (Finset.subset_univ Y),
      Finset.card_fin] at hcard_le
    have hreal_le : ((16384 : ℕ).factorial : ℝ) ≤ (2 : ℝ) ^ (12 * 16384) := by
      have hcast : ((16384 : ℕ).factorial : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
      rwa [Nat.cast_pow, Nat.cast_ofNat] at hcast
    have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hbase : (2 : ℝ) ^ 12 < ((16384 : ℕ) : ℝ) / Real.exp 1 := by
      rw [lt_div_iff₀ (Real.exp_pos 1)]
      calc (2 : ℝ) ^ 12 * Real.exp 1 < (2 : ℝ) ^ 12 * 4 :=
            mul_lt_mul_of_pos_left hexp_lt (by positivity)
        _ = ((16384 : ℕ) : ℝ) := by norm_num
    have hpow_lt : ((2 : ℝ) ^ 12) ^ 16384 < (((16384 : ℕ) : ℝ) / Real.exp 1) ^ 16384 :=
      pow_lt_pow_left₀ hbase (by positivity) (by omega)
    rw [← pow_mul] at hpow_lt
    exact not_le_of_gt (hpow_lt.trans_le (div_exp_one_pow_le_factorial 16384)) hreal_le

private lemma add_mod_inj {k a m₁ m₂ : ℕ} (hm₁ : m₁ < k) (hm₂ : m₂ < k)
    (heq : (a + m₁) % k = (a + m₂) % k) : m₁ = m₂ := by
  have hk : 0 < k := by omega
  let a' := a % k
  have ha' : a' < k := Nat.mod_lt a hk
  have heq' : (a' + m₁) % k = (a' + m₂) % k := by simpa [a', Nat.mod_add_mod] using heq
  have mod_two : ∀ x : ℕ, x < 2 * k → x % k = if x < k then x else x - k := fun x hx ↦ by
    split_ifs with hxk
    · exact Nat.mod_eq_of_lt hxk
    · calc x % k = (x - k + k) % k := by congr 1; omega
        _ = (x - k) % k := Nat.add_mod_right (x - k) k
        _ = x - k := Nat.mod_eq_of_lt (by omega)
  rw [mod_two (a' + m₁) (by omega), mod_two (a' + m₂) (by omega)] at heq'
  split_ifs at heq' <;> omega

private lemma exists_disjoint_blocks {α : Type*} {k ℓ : ℕ} {A : Finset α}
    (hA : k * ℓ ≤ A.card) :
    ∃ B : Fin k → Finset α, (∀ i, B i ⊆ A) ∧ (∀ i, (B i).card = ℓ) ∧
      ∀ ⦃i₁ i₂ : Fin k⦄, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂) := by
  classical
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hA
  let eA : Fin (k * ℓ) ≃ ↥A' := (A'.equivFinOfCardEq hA'card).symm
  let entry : Fin k → Fin ℓ → α := fun i r ↦
    (eA ⟨i.val * ℓ + r.val, by
      calc i.val * ℓ + r.val < i.val * ℓ + ℓ := Nat.add_lt_add_left r.isLt _
        _ = (i.val + 1) * ℓ := (Nat.succ_mul i.val ℓ).symm
        _ ≤ k * ℓ := Nat.mul_le_mul_right ℓ i.isLt⟩ : α)
  refine ⟨fun i ↦ Finset.univ.image (entry i), ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx; exact hA'sub (eA _).2
  · intro i
    rw [Finset.card_image_of_injective, Finset.card_fin]
    intro r₁ r₂ heq
    have := Fin.mk.inj (eA.injective (Subtype.ext heq))
    exact Fin.ext (by omega)
  · intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨r₂, -, h₂⟩ := Finset.mem_image.mp hx₂
    have hidx : i₁.val * ℓ + r₁.val = i₂.val * ℓ + r₂.val :=
      Fin.mk.inj (eA.injective (Subtype.ext h₂.symm))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (i₁.val + 1) * ℓ ≤ i₂.val * ℓ := Nat.mul_le_mul_right ℓ hlt
      have : i₁.val * ℓ + r₁.val < (i₁.val + 1) * ℓ := by
        rw [Nat.succ_mul]; exact Nat.add_lt_add_left r₁.isLt _
      omega
    · have : (i₂.val + 1) * ℓ ≤ i₁.val * ℓ := Nat.mul_le_mul_right ℓ hgt
      have : i₂.val * ℓ + r₂.val < (i₂.val + 1) * ℓ := by
        rw [Nat.succ_mul]; exact Nat.add_lt_add_left r₂.isLt _
      omega

private lemma exists_block_antichains {α : Type*} {k ℓ : ℕ} {B : Fin k → Finset α}
    (hB_card : ∀ i, (B i).card = ℓ) (hchoose : k ≤ ℓ.choose (ℓ / 2)) :
    ∃ C : Fin k → Fin k → Finset α, (∀ i j, C i j ⊆ B i) ∧
      (∀ i j, (C i j).card = ℓ / 2) ∧ ∀ i, Function.Injective (C i) := by
  classical
  have hC_ex : ∀ i : Fin k, ∃ S : Finset (Finset α),
      S ⊆ (B i).powersetCard (ℓ / 2) ∧ S.card = k := fun i ↦
    Finset.exists_subset_card_eq (by rw [Finset.card_powersetCard, hB_card i]; exact hchoose)
  let C : Fin k → Fin k → Finset α := fun i j ↦
    (((hC_ex i).choose.equivFinOfCardEq (hC_ex i).choose_spec.2).symm j : Finset α)
  have hC_mem : ∀ i j : Fin k, C i j ∈ (B i).powersetCard (ℓ / 2) := fun i j ↦
    (hC_ex i).choose_spec.1 (((hC_ex i).choose.equivFinOfCardEq _).symm j).2
  exact ⟨C, fun i j ↦ (Finset.mem_powersetCard.mp (hC_mem i j)).1,
    fun i j ↦ (Finset.mem_powersetCard.mp (hC_mem i j)).2,
    fun i _ _ h ↦ (((hC_ex i).choose.equivFinOfCardEq _).symm).injective (Subtype.ext h)⟩

private lemma exists_isShrub_of_card_eq_zero {α : Type*} [DecidableEq α] {A Y : Finset α}
    (hY : Y.card = 0) : ∃ P : Set ↥(A ∪ Y).powerset, IsShrub A Y P := by
  have hYempty : Y = ∅ := Finset.card_eq_zero.mp hY
  have hsub : Subsingleton (FactorialTree ↥Y) := ⟨fun s t ↦ by
    apply FactorialTree.ext
    rcases hs : s.1 with _ | ⟨y, _⟩
    · rcases ht : t.1 with _ | ⟨y', _⟩
      · rfl
      · exact (Finset.notMem_empty y'.1 (hYempty ▸ y'.2)).elim
    · exact (Finset.notMem_empty y.1 (hYempty ▸ y.2)).elim⟩
  let τ : FactorialTree ↥Y ↪o ↥(A ∪ Y).powerset :=
    OrderEmbedding.ofMapLEIff (fun _ ↦ ⟨∅, Finset.empty_mem_powerset _⟩) fun s t ↦ by
      simp [Subsingleton.elim s t]
  exact ⟨Set.range τ, τ, fun s ↦ by rw [Subsingleton.elim s ⊥]; simp [τ], rfl⟩

private lemma two_le_of_lt_choose_half {k ℓ : ℕ} (hk2 : 1 < k) (hchoose : k ≤ ℓ.choose (ℓ / 2)) :
    2 ≤ ℓ := by
  by_contra hlt2
  rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl <;> simp at hchoose <;> omega

/-- General combinatorial shrub construction: if `Y.card = k`, `Disjoint A Y`,
`k ≤ ℓ.choose (ℓ / 2)`, and `k * ℓ ≤ A.card`, then `↥(A ∪ Y).powerset` contains a `Y`-shrub. -/
theorem exists_isShrub_of_card_ge_mul_choose {α : Type*} [DecidableEq α] {k ℓ : ℕ}
    {A Y : Finset α} (hY : Y.card = k) (hdisj : Disjoint A Y)
    (hchoose : k ≤ ℓ.choose (ℓ / 2)) (hA : k * ℓ ≤ A.card) :
    ∃ P : Set ↥(A ∪ Y).powerset, IsShrub A Y P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact exists_isShrub_of_card_eq_zero hY
  · obtain ⟨B, hB_sub, hB_card, hB_disj⟩ := exists_disjoint_blocks hA
    obtain ⟨C, hC_sub, hC_card, hC_inj⟩ := exists_block_antichains hB_card hchoose
    let eY : ↥Y ≃ Fin k := Y.equivFinOfCardEq hY
    let blkIdx : Fin k → ℕ → Fin k := fun i₀ r ↦ ⟨(i₀.val + r) % k, Nat.mod_lt _ hk⟩
    have hblk_zero : ∀ i₀ : Fin k, blkIdx i₀ 0 = i₀ := fun i₀ ↦
      Fin.ext (by simp [blkIdx, Nat.mod_eq_of_lt i₀.isLt])
    let piece : ∀ (s : FactorialTree ↥Y), 0 < s.1.length → Fin s.1.length → Finset α :=
      fun s hs r ↦
        let i₀ := eY (s.1[0]'hs)
        if r.val = 0 then B i₀ else C (blkIdx i₀ r.val) (eY (s.1[r.val]'r.isLt))
    have hpiece_sub_B : ∀ (s : FactorialTree ↥Y) (hs : 0 < s.1.length) (r : Fin s.1.length),
        piece s hs r ⊆ B (blkIdx (eY (s.1[0]'hs)) r.val) := fun s hs r ↦ by
      dsimp only [piece]; split_ifs with hr
      · rw [hr, hblk_zero]
      · exact hC_sub _ _
    let τSet : FactorialTree ↥Y → Finset α := fun s ↦
      if hs : 0 < s.1.length then Finset.univ.biUnion (piece s hs) ∪ s.support else ∅
    have hτ_sub : ∀ s : FactorialTree ↥Y, τSet s ⊆ A ∪ Y := fun s ↦ by
      dsimp only [τSet]; split_ifs with hs
      · refine Finset.union_subset ?_ (s.support_subset.trans Finset.subset_union_right)
        exact Finset.biUnion_subset.mpr fun r _ ↦
          (hpiece_sub_B s hs r).trans ((hB_sub _).trans Finset.subset_union_left)
      · exact Finset.empty_subset _
    have hτ_inter_Y : ∀ s : FactorialTree ↥Y, τSet s ∩ Y = s.support := fun s ↦ by
      dsimp only [τSet]; split_ifs with hs
      · have hU_sub_A : Finset.univ.biUnion (piece s hs) ⊆ A :=
          Finset.biUnion_subset.mpr fun r _ ↦ (hpiece_sub_B s hs r).trans (hB_sub _)
        have hUY : Finset.univ.biUnion (piece s hs) ∩ Y = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hU_sub_A)
        rw [Finset.union_inter_distrib_right, hUY, Finset.empty_union,
          Finset.inter_eq_left.mpr s.support_subset]
      · have hs0 : s = ⊥ := FactorialTree.size_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hs)
        subst hs0; simp
    have hslen_le_k : ∀ s : FactorialTree ↥Y, s.1.length ≤ k := fun s ↦ by
      have := s.size_le_card; rwa [Fintype.card_coe, hY] at this
    have hτ_inter_B_eq : ∀ (s : FactorialTree ↥Y) (hs : 0 < s.1.length) (r : Fin s.1.length),
        τSet s ∩ B (blkIdx (eY (s.1[0]'hs)) r.val) = piece s hs r := fun s hs r ↦ by
      let i₀ := eY (s.1[0]'hs)
      simp only [τSet, hs, ↓reduceDIte, Finset.union_inter_distrib_right]
      have hsupp_B : s.support ∩ B (blkIdx i₀ r.val) = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp
          ((hdisj.mono_left (hB_sub _)).symm.mono_left s.support_subset)
      rw [hsupp_B, Finset.union_empty]
      refine le_antisymm (fun x hx ↦ ?_)
        (Finset.subset_inter (Finset.subset_biUnion_of_mem (piece s hs) (Finset.mem_univ r))
          (hpiece_sub_B s hs r))
      obtain ⟨hxU, hxB⟩ := Finset.mem_inter.mp hx
      obtain ⟨r', -, hxr'⟩ := Finset.mem_biUnion.mp hxU
      by_cases hrr' : r' = r
      · exact hrr' ▸ hxr'
      · exfalso
        have hblk_ne : blkIdx i₀ r'.val ≠ blkIdx i₀ r.val := fun heq ↦
          hrr' (Fin.ext (add_mod_inj (r'.isLt.trans_le (hslen_le_k s))
            (r.isLt.trans_le (hslen_le_k s)) (Fin.mk.inj heq)))
        exact Finset.disjoint_left.mp (hB_disj hblk_ne) (hpiece_sub_B s hs r' hxr') hxB
    have hτ_inter_B_empty : ∀ (s : FactorialTree ↥Y) (hs : 0 < s.1.length) (u : Fin k),
        (∀ r : Fin s.1.length, blkIdx (eY (s.1[0]'hs)) r.val ≠ u) → τSet s ∩ B u = ∅ :=
      fun s hs u hnot ↦ by
        simp only [τSet, hs, ↓reduceDIte, Finset.union_inter_distrib_right]
        have hsupp_B : s.support ∩ B u = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp
            ((hdisj.mono_left (hB_sub u)).symm.mono_left s.support_subset)
        rw [hsupp_B, Finset.union_empty, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hxU, hxB⟩ := Finset.mem_inter.mp hx
        obtain ⟨r, -, hxr⟩ := Finset.mem_biUnion.mp hxU
        exact Finset.disjoint_left.mp (hB_disj (hnot r)) (hpiece_sub_B s hs r hxr) hxB
    have hτ_le_iff : ∀ s t : FactorialTree ↥Y, τSet s ⊆ τSet t ↔ s ≤ t := fun s t ↦ by
      refine ⟨fun hsub ↦ ?_, fun hst ↦ ?_⟩
      · have hsupp : s.support ⊆ t.support := by
          rw [← hτ_inter_Y s, ← hτ_inter_Y t]; exact Finset.inter_subset_inter_right hsub
        have hsize : s.1.length ≤ t.1.length := by
          change s.size ≤ t.size
          rw [← FactorialTree.card_support, ← FactorialTree.card_support]
          exact Finset.card_le_card hsupp
        rcases Nat.eq_zero_or_pos s.1.length with hs0 | hs
        · rw [FactorialTree.le_iff, List.length_eq_zero_iff.mp hs0]; exact List.nil_prefix
        · have ht : 0 < t.1.length := hs.trans_le hsize
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk2
          · subst hk1
            have hs1 : s.1.length = 1 := by have := hslen_le_k s; omega
            have ht1 : t.1.length = 1 := by have := hslen_le_k t; omega
            have hst_eq : s.1 = t.1 := List.ext_getElem (hs1.trans ht1.symm) fun i hi _ ↦ by
              obtain rfl : i = 0 := by omega
              exact eY.injective (Subsingleton.elim _ _)
            exact (FactorialTree.ext hst_eq).le
          · have hℓ2 : 2 ≤ ℓ := two_le_of_lt_choose_half hk2 hchoose
            let i₀ := eY (s.1[0]'hs)
            let j₀ := eY (t.1[0]'ht)
            have hBi₀_sub : B i₀ ⊆ τSet t ∩ B i₀ := by
              have h0 : τSet s ∩ B i₀ = B i₀ := by
                simpa [i₀, hblk_zero, piece] using hτ_inter_B_eq s hs ⟨0, hs⟩
              exact h0.symm.subset.trans (Finset.inter_subset_inter_right hsub)
            have hi₀_eq_j₀ : i₀ = j₀ := by
              by_cases hex : ∃ r' : Fin t.1.length, blkIdx j₀ r'.val = i₀
              · obtain ⟨r', hr'⟩ := hex
                have ht_int : τSet t ∩ B i₀ = piece t ht r' := by
                  rw [← hr']; exact hτ_inter_B_eq t ht r'
                rw [ht_int] at hBi₀_sub
                by_cases hr'0 : r'.val = 0
                · rw [← hr', hr'0, hblk_zero]
                · exfalso
                  have hcard_le := Finset.card_le_card hBi₀_sub
                  have hpc : piece t ht r' = C (blkIdx j₀ r'.val) (eY (t.1[r'.val]'r'.isLt)) := by
                    simp [piece, j₀, hr'0]
                  rw [hB_card i₀, hpc, hC_card] at hcard_le; omega
              · exfalso
                push Not at hex
                rw [hτ_inter_B_empty t ht i₀ hex, Finset.subset_empty] at hBi₀_sub
                have := hB_card i₀; rw [hBi₀_sub, Finset.card_empty] at this; omega
            rw [FactorialTree.le_iff, List.prefix_iff_eq_take]
            apply List.ext_getElem (by simp [Nat.min_eq_left hsize])
            intro m hm₁ _
            rw [List.getElem_take]
            by_cases hm0 : m = 0
            · subst hm0; exact eY.injective hi₀_eq_j₀
            · let rs : Fin s.1.length := ⟨m, hm₁⟩
              let rt : Fin t.1.length := ⟨m, hm₁.trans_le hsize⟩
              have hCs : τSet s ∩ B (blkIdx i₀ rs.val) =
                  C (blkIdx i₀ rs.val) (eY (s.1[m]'hm₁)) := by
                rw [hτ_inter_B_eq s hs rs]; simp [piece, i₀, rs, hm0]
              have hCt : τSet t ∩ B (blkIdx i₀ rs.val) =
                  C (blkIdx i₀ rs.val) (eY (t.1[m]'(hm₁.trans_le hsize))) := by
                have hblk_same : blkIdx i₀ rs.val = blkIdx j₀ rt.val := by rw [hi₀_eq_j₀]
                rw [hblk_same, hτ_inter_B_eq t ht rt]; simp [piece, j₀, rt, hm0]
              have hCsub : C (blkIdx i₀ rs.val) (eY (s.1[m]'hm₁)) ⊆
                  C (blkIdx i₀ rs.val) (eY (t.1[m]'(hm₁.trans_le hsize))) := by
                rw [← hCs, ← hCt]; exact Finset.inter_subset_inter_right hsub
              exact eY.injective (hC_inj _
                (Finset.eq_of_subset_of_card_le hCsub (by rw [hC_card, hC_card])))
      · by_cases hs : 0 < s.1.length
        · have ht : 0 < t.1.length := hs.trans_le hst.length_le
          simp only [τSet, hs, ht, ↓reduceDIte]
          refine Finset.union_subset_union (Finset.biUnion_subset.mpr fun r _ ↦ ?_)
            (FactorialTree.support_mono hst)
          let rt : Fin t.1.length := ⟨r.val, r.isLt.trans_le hst.length_le⟩
          have hpiece_eq : piece s hs r = piece t ht rt := by
            dsimp only [piece]
            rw [hst.getElem hs, hst.getElem r.isLt]
          rw [hpiece_eq]
          exact Finset.subset_biUnion_of_mem (piece t ht) (Finset.mem_univ rt)
        · simp only [τSet, hs, ↓reduceDIte]
          exact Finset.empty_subset _
    let τ : FactorialTree ↥Y ↪o ↥(A ∪ Y).powerset :=
      OrderEmbedding.ofMapLEIff (fun s ↦ ⟨τSet s, Finset.mem_powerset.mpr (hτ_sub s)⟩) hτ_le_iff
    exact ⟨Set.range τ, τ, hτ_inter_Y, rfl⟩

private lemma nine_mul_sixteen_pow_le_centralBinom_sq :
    ∀ n : ℕ, 6 ≤ n → 9 * 16 ^ n ≤ 32 * n * (n.centralBinom) ^ 2 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    have hrec := Nat.succ_mul_centralBinom_succ n
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < n * (n + 1))
    calc n * (n + 1) * (9 * 16 ^ (n + 1))
        = 16 * n * (n + 1) * (9 * 16 ^ n) := by ring
      _ ≤ 4 * (2 * n + 1) ^ 2 * (9 * 16 ^ n) := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ 4 * (2 * n + 1) ^ 2 * (32 * n * (n.centralBinom) ^ 2) := Nat.mul_le_mul_left _ ih
      _ = 32 * n * ((2 * (2 * n + 1) * n.centralBinom) ^ 2) := by ring
      _ = 32 * n * (((n + 1) * (n + 1).centralBinom) ^ 2) := by rw [← hrec]
      _ = n * (n + 1) * (32 * (n + 1) * ((n + 1).centralBinom) ^ 2) := by ring

private lemma two_mul_odd_choose_eq_centralBinom (n : ℕ) :
    2 * (2 * n + 1).choose n = (n + 1).centralBinom := by
  have hsymm : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n :=
    Nat.choose_symm_of_eq_add (by omega)
  have hpascal := Nat.choose_succ_succ (2 * n + 1) n
  change 2 * (2 * n + 1).choose n = (2 * (n + 1)).choose (n + 1)
  have h2 : 2 * (n + 1) = 2 * n + 2 := by ring
  rw [h2, hpascal, hsymm, two_mul]

private lemma nine_mul_four_pow_odd_le_choose_sq :
    ∀ n : ℕ, 6 ≤ n →
      9 * 4 ^ (2 * n + 1) ≤ 16 * (2 * n + 1) * ((2 * n + 1).choose n) ^ 2 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    have hrec : (n + 2) * (2 * n + 3).choose (n + 1) =
        2 * (2 * n + 3) * (2 * n + 1).choose n := by
      have h1 : (n + 2) * (n + 2).centralBinom = 2 * (2 * n + 3) * (n + 1).centralBinom :=
        Nat.succ_mul_centralBinom_succ (n + 1)
      have hc1 := two_mul_odd_choose_eq_centralBinom n
      have hc2 : 2 * (2 * n + 3).choose (n + 1) = (n + 2).centralBinom := by
        simpa [Nat.mul_add] using two_mul_odd_choose_eq_centralBinom (n + 1)
      rw [← hc2, ← hc1] at h1
      exact Nat.eq_of_mul_eq_mul_left zero_lt_two (by linear_combination h1)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 * n + 1) * (n + 2) ^ 2)
    have hpow : 4 ^ (2 * (n + 1) + 1) = 16 * 4 ^ (2 * n + 1) := by
      change 4 ^ (2 * n + 1 + 2) = 16 * 4 ^ (2 * n + 1); rw [pow_add]; ring
    have h2n3 : 2 * (n + 1) + 1 = 2 * n + 3 := by ring
    rw [hpow, h2n3]
    calc (2 * n + 1) * (n + 2) ^ 2 * (9 * (16 * 4 ^ (2 * n + 1)))
        = 16 * (2 * n + 1) * (n + 2) ^ 2 * (9 * 4 ^ (2 * n + 1)) := by ring
      _ ≤ 4 * (2 * n + 3) ^ 3 * (9 * 4 ^ (2 * n + 1)) := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ 4 * (2 * n + 3) ^ 3 * (16 * (2 * n + 1) * ((2 * n + 1).choose n) ^ 2) :=
          Nat.mul_le_mul_left _ ih
      _ = 16 * (2 * n + 1) * (2 * n + 3) *
            ((2 * (2 * n + 3) * (2 * n + 1).choose n) ^ 2) := by ring
      _ = 16 * (2 * n + 1) * (2 * n + 3) *
            (((n + 2) * (2 * n + 3).choose (n + 1)) ^ 2) := by rw [← hrec]
      _ = (2 * n + 1) * (n + 2) ^ 2 *
            (16 * (2 * n + 3) * ((2 * n + 3).choose (n + 1)) ^ 2) := by ring

private lemma nine_mul_four_pow_le_choose_sq {m : ℕ} (hm : 12 ≤ m) :
    9 * 4 ^ m ≤ 16 * m * (m.choose (m / 2)) ^ 2 := by
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · have hdiv : 2 * n / 2 = n := by omega
    rw [hdiv, pow_mul]
    simpa [Nat.centralBinom, mul_assoc, mul_left_comm, mul_comm] using
      nine_mul_sixteen_pow_le_centralBinom_sq n (by omega)
  · have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv]; exact nine_mul_four_pow_odd_le_choose_sq n (by omega)

private lemma sixteen_mul_le_nine_mul_two_pow :
    ∀ m : ℕ, 12 ≤ m → 16 * m ≤ 9 * 2 ^ (m - 7) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsub : m + 1 - 7 = (m - 7) + 1 := by omega
    rw [hsub, pow_succ]; linarith

private lemma exists_choose_ge_and_le_max (k : ℕ) :
    ∃ ℓ : ℕ, k ≤ ℓ.choose (ℓ / 2) ∧
      (ℓ : ℝ) ≤ max (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ))) 11 := by
  by_cases hk : k ≤ 462
  · refine ⟨11, ?_, le_max_right _ _⟩
    have h11 : (11 : ℕ).choose (11 / 2) = 462 := by decide
    omega
  · have hk463 : 463 ≤ k := by omega
    have hex : ∃ L : ℕ, k ≤ L.choose (L / 2) := ⟨2 * k, by
      have hdiv : 2 * k / 2 = k := by omega
      rw [hdiv]
      calc k ≤ 2 * k := by omega
        _ = (2 * k).choose 1 := (Nat.choose_one_right (2 * k)).symm
        _ ≤ k.centralBinom := Nat.choose_le_centralBinom 1 k⟩
    classical
    let ℓ := Nat.find hex
    refine ⟨ℓ, Nat.find_spec hex, ?_⟩
    by_cases hℓ11 : ℓ ≤ 11
    · exact le_trans (by exact_mod_cast hℓ11) (le_max_right _ _)
    · refine le_trans ?_ (le_max_left _ _)
      have h1lt2 : (1 : ℝ) < 2 := by norm_num
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk256 : (2 : ℝ) ^ 8 ≤ (k : ℝ) := by
        have : (2 : ℝ) ^ 8 = 256 := by norm_num
        have : (463 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk463
        linarith
      have hL_ge8 : 8 ≤ Real.logb 2 (k : ℝ) := by
        have := Real.logb_le_logb_of_le h1lt2 (by positivity) hk256
        rwa [Real.logb_pow, Real.logb_self_eq_one h1lt2, mul_one] at this
      have hL_pos : 0 < Real.logb 2 (k : ℝ) := by linarith
      suffices hpow_le : (2 : ℝ) ^ ℓ ≤ (k : ℝ) * Real.logb 2 (k : ℝ) by
        have hlog := Real.logb_le_logb_of_le h1lt2 (by positivity) hpow_le
        rwa [Real.logb_pow, Real.logb_self_eq_one h1lt2, mul_one,
          Real.logb_mul hk_pos.ne' hL_pos.ne'] at hlog
      by_cases hℓ12 : ℓ = 12
      · rw [hℓ12]
        have h463_pow : (2 : ℝ) ^ 177 ≤ (463 : ℝ) ^ 20 := by norm_num
        have hlog463 : (177 : ℝ) ≤ 20 * Real.logb 2 463 := by
          have := Real.logb_le_logb_of_le h1lt2 (by positivity) h463_pow
          simpa [Real.logb_pow, Real.logb_self_eq_one h1lt2] using this
        have hk_real : (463 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk463
        have hlog_k : (177 : ℝ) / 20 ≤ Real.logb 2 (k : ℝ) := by
          have := Real.logb_le_logb_of_le h1lt2 (by positivity) hk_real
          linarith
        have h12 : (2 : ℝ) ^ 12 ≤ 463 * ((177 : ℝ) / 20) := by norm_num
        nlinarith
      · have hℓ13 : 13 ≤ ℓ := by omega
        let m := ℓ - 1
        have hm12 : 12 ≤ m := by omega
        have hm_succ : ℓ = m + 1 := by omega
        have hm_lt_k : m.choose (m / 2) < k :=
          Nat.lt_of_not_ge (Nat.find_min hex (by change m < ℓ; omega))
        have h9k : 9 * 4 ^ m ≤ 16 * m * k ^ 2 :=
          (nine_mul_four_pow_le_choose_sq hm12).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_lt_k.le 2))
        have h2pow_nat : 2 ^ (m + 7) ≤ k ^ 2 := by
          have hmul16 := sixteen_mul_le_nine_mul_two_pow m hm12
          apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 9 * 2 ^ (m - 7))
          calc 9 * 2 ^ (m - 7) * 2 ^ (m + 7)
              = 9 * 2 ^ ((m - 7) + (m + 7)) := by rw [mul_assoc, ← pow_add]
            _ = 9 * 2 ^ (2 * m) := by congr 2; omega
            _ = 9 * 4 ^ m := by rw [pow_mul]; norm_num
            _ ≤ 16 * m * k ^ 2 := h9k
            _ ≤ 9 * 2 ^ (m - 7) * k ^ 2 := Nat.mul_le_mul_right _ hmul16
        have h2pow_real : (2 : ℝ) ^ (m + 7) ≤ (k : ℝ) ^ 2 := by exact_mod_cast h2pow_nat
        have hm_le_L : (m : ℝ) + 7 ≤ 2 * Real.logb 2 (k : ℝ) := by
          have hlog := Real.logb_le_logb_of_le h1lt2 (by positivity) h2pow_real
          rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h1lt2, mul_one] at hlog
          exact_mod_cast hlog
        let L := Real.logb 2 (k : ℝ)
        have hquad : 64 * (m : ℝ) ≤ 9 * L ^ 2 := by
          have : 0 ≤ (L - 8) * (9 * L - 56) := by nlinarith
          nlinarith
        have h9k_real : 9 * (4 : ℝ) ^ m ≤ 16 * (m : ℝ) * (k : ℝ) ^ 2 := by exact_mod_cast h9k
        have h4 : ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 * (4 : ℝ) ^ m := by
          calc ((2 : ℝ) ^ (m + 1)) ^ 2 = (2 : ℝ) ^ ((m + 1) * 2) := (pow_mul 2 (m + 1) 2).symm
            _ = (2 : ℝ) ^ 2 * ((2 : ℝ) ^ 2) ^ m := by
                rw [Nat.add_mul, one_mul, add_comm, pow_add, mul_comm m 2, pow_mul]
            _ = 4 * (4 : ℝ) ^ m := by norm_num
        have hsq : ((2 : ℝ) ^ (m + 1)) ^ 2 ≤ ((k : ℝ) * L) ^ 2 := by nlinarith
        rw [hm_succ]
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2) (m + 1),
          mul_nonneg hk_pos.le hL_pos.le]

/-- Almost optimal `Y`-shrub construction: if `Y.card = k`, `Disjoint A Y`, and
`(k : ℝ) * max (log₂ k + log₂ (log₂ k)) 11 ≤ (A.card : ℝ)`, then `↥(A ∪ Y).powerset` contains a
`Y`-shrub. -/
theorem exists_isShrub_of_card_ge_max {α : Type*} [DecidableEq α] {k : ℕ}
    {A Y : Finset α} (hY : Y.card = k) (hdisj : Disjoint A Y)
    (hA : (k : ℝ) * max (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ))) 11 ≤
      (A.card : ℝ)) :
    ∃ P : Set ↥(A ∪ Y).powerset, IsShrub A Y P := by
  obtain ⟨ℓ, hchoose, hℓ⟩ := exists_choose_ge_and_le_max k
  have hkℓ_real : ((k * ℓ : ℕ) : ℝ) ≤ (A.card : ℝ) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg k)).trans hA
  exact exists_isShrub_of_card_ge_mul_choose hY hdisj hchoose (Nat.cast_le.mp hkℓ_real)

end CanonicalShrub

end Papers.arxiv_2110_07648

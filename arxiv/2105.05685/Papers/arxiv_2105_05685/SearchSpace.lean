module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Romain Azaïs, "Isomorphic
   unordered labeled trees up to substitution ciphering", arXiv:2105.05685 (v1),
   https://arxiv.org/abs/2105.05685, DOI: https://doi.org/10.1007/978-3-030-79987-8_27. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05685.SearchDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Node Partitions, Deduction Rules, and Search-Space Complexity

This module formalizes Sections 3.1–3.3 and Section 4 of Florian Ingels and Romain Azaïs,
*"Isomorphic unordered labeled trees up to substitution ciphering"* (`arXiv:2105.05685v1`),
under standard Lean axioms, building on the `PEquiv`-backed state types in `SearchDefs`:
extension of partial bijections (`\textsc{ExtBij}`), node partitions (`IsNodePartition` bridged
with Mathlib's `Finpartition`), bag and collection deduction rules (`rule:mapping`,
`rule:collection`), child-splitting sub-bags (`Bag.splitBagInter`, `Bag.splitBagDiff`),
level deletion (`Collection.eraseLevel`), the linear bound on `\textsc{MapNodes}`, and exact
search-space cardinality and splitting ratios (`searchSpaceCard` on `List (Collection V₁ V₂)`).

## Source correspondence

- Section 3.1 (`ss:extension`, lines 665–673): `extBijPred_of_injOn_extendsBy`,
  `extBijExtend_extendsBy`, `extBijExtend_card_dom_of_notMem`, `not_extendsBy_of_not_extBijPred`.
- Section 3.2 (`ss:bags`, lines 675–703): `IsNodePartition`, `IsNodePartition.toFinpartition`,
  Deduction Rules 1 (`rule:mapping`) and 2 (`rule:collection`), `Collection.eraseLevel`,
  `Collection.totalBlocks_eraseLevel_of_count_eq_one`.
- Section 3.3 (`ss:map`, lines 704–734): `Bag.splitBagInter*`, `Bag.splitBagDiff*`.
- Section 4.1 (Proposition 1, lines 773–781): `unmappedNodes`, `IsProductiveMapStep`,
  `unmappedNodes_extBijExtend_lt`, `mapNodes_calls_le_unmappedNodes`, `mapNodes_calls_le_card`.
- Section 4.2 (`ss:exp`, lines 810–826): `searchSpaceCard`, `searchSpaceCard_cons_of_size_eq_one`,
  `searchSpaceCard_deductionRule2`, `searchSpaceCard_bag_split_div_rat`,
  `collectionSearchCard_split_div_rat`, `collectionSearchCard_split_eq_div_rat`,
  `searchSpaceRatio_lt_one_iff`.

## Formalization notes

- Section 4.2 (`article.tex:817`, `arXiv:2105.05685v1`): When splitting a block of size `p + q`
  in `C(p + q)` into blocks of sizes `p` and `q`, the paper asserts that `#C(p)` and `#C(q)` each
  increase by `1` and gives ratio `\binom{p+q}{p} * #C(p+q) / ((#C(p)+1)(#C(q)+1))` without
  assuming `p ≠ q` (and writes `#C(n)` in prose instead of `#C(p+q)`). When `p = q > 0`, cutting
  one size-`2p` block adds two distinct blocks to `C(p)`, increasing `#C(p)` by `2`, so the true
  factor is `\binom{2p}{p} * #C(2p) / ((#C(p)+1)(#C(p)+2))`. Refuted for `p = q = 1` in
  `erratum_L817_collection_split_counterexample` and repaired in `collectionSearchCard_split_eq_mul`
  and `collectionSearchCard_split_eq_div_rat`.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 1. Extension of Partial Bijections (`\textsc{ExtBij}`, §3.1) -/

section ExtBij

variable {E F : Type*}

/-- Extending `ψ` by a fresh element `a ∉ ψ.dom` increases `#ψ.dom` by `1`. -/
theorem extBijExtend_card_dom_of_notMem [DecidableEq E] [DecidableEq F]
    {a : E} {b : F} {ψ : PartialBij E F} (h : extBijPred a b ψ) (ha : a ∉ ψ.dom) :
    (extBijExtend a b ψ h).dom.card = ψ.dom.card + 1 := by
  rw [extBijExtend_dom, Finset.card_insert_of_notMem ha]

/-- Extending `ψ` at an already-mapped element `a ∈ ψ.dom` leaves `#ψ.dom` unchanged. -/
theorem extBijExtend_card_dom_of_mem [DecidableEq E] [DecidableEq F]
    {a : E} {b : F} {ψ : PartialBij E F} (h : extBijPred a b ψ) (ha : a ∈ ψ.dom) :
    (extBijExtend a b ψ h).dom.card = ψ.dom.card := by
  rw [extBijExtend_dom, Finset.card_insert_of_mem ha]

/-- If `Φ : E → F` is injective on a domain set `S ⊆ E` containing `ψ.dom` and `a`, and `Φ`
extends `ψ` with `Φ a = b`, then `extBijPred a b ψ` holds. -/
theorem extBijPred_of_injOn_extendsBy {S : Set E} {a : E} {b : F} {ψ : PartialBij E F}
    {Φ : E → F} (hΦ : Set.InjOn Φ S) (hdom : (ψ.dom : Set E) ⊆ S) (haS : a ∈ S)
    (hext : ψ.ExtendsBy Φ) (hab : Φ a = b) : extBijPred a b ψ := by
  rw [extBijPred_def]
  refine ⟨fun ha ↦ by rw [hext.apply_eq ha, hab], fun ha s hs hsb ↦ ha ?_⟩
  have h1 : Φ s = Φ a := by rw [← hext.apply_eq hs, hsb, hab]
  exact hΦ (hdom hs) haS h1 ▸ hs

/-- If an injective map `Φ : E → F` extends `ψ` and maps `a` to `b`, then `extBijPred a b ψ`
holds. -/
theorem extBijPred_of_extendsBy {a : E} {b : F} {ψ : PartialBij E F} {Φ : E → F}
    (hΦ : Function.Injective Φ) (hext : ψ.ExtendsBy Φ) (hab : Φ a = b) : extBijPred a b ψ :=
  extBijPred_of_injOn_extendsBy hΦ.injOn (Set.subset_univ _) (Set.mem_univ _) hext hab

/-- Extending `ψ` by a pair `(a, b)` satisfying `Φ a = b` preserves compatibility with `Φ`. -/
theorem extBijExtend_extendsBy [DecidableEq E] [DecidableEq F]
    {a : E} {b : F} {ψ : PartialBij E F} {Φ : E → F}
    (hext : ψ.ExtendsBy Φ) (hab : Φ a = b) (h : extBijPred a b ψ) :
    (extBijExtend a b ψ h).ExtendsBy Φ := by
  rw [PartialBij.extendsBy_def]; intro x hx
  rcases Finset.mem_insert.mp (extBijExtend_dom a b ψ h ▸ hx) with rfl | hx_dom
  · rw [extBijExtend_apply_self, hab]
  · rw [extBijExtend_apply_of_mem a b ψ h hx_dom hx, hext.apply_eq hx_dom]

/-- Soundness of failure in `\textsc{ExtBij}`: if `¬extBijPred a b ψ`, no injective mapping
`Φ : E → F` can both extend `ψ` and satisfy `Φ a = b`. -/
theorem not_extendsBy_of_not_extBijPred {a : E} {b : F} {ψ : PartialBij E F} {Φ : E → F}
    (hΦ : Function.Injective Φ) (hnot : ¬extBijPred a b ψ) :
    ¬(ψ.ExtendsBy Φ ∧ Φ a = b) :=
  fun ⟨hext, hab⟩ ↦ hnot (extBijPred_of_extendsBy hΦ hext hab)

end ExtBij

/-! ### 2. Finite Node Partitions and `Finpartition` Bridge (§3.2) -/

/-- A family `P` of subsets of `X` is a partition of a finite set `S` if every block in `P` is
nonempty, the blocks of `P` are pairwise disjoint, and their union equals `S`. -/
def IsNodePartition {X : Type*} [DecidableEq X] (S : Finset X) (P : Finset (Finset X)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧ (P : Set (Finset X)).PairwiseDisjoint id ∧ P.biUnion id = S

theorem isNodePartition_def {X : Type*} [DecidableEq X] (S : Finset X) (P : Finset (Finset X)) :
    IsNodePartition S P ↔
      (∀ A ∈ P, A.Nonempty) ∧ (P : Set (Finset X)).PairwiseDisjoint id ∧ P.biUnion id = S := Iff.rfl

namespace IsNodePartition

variable {X : Type*} [DecidableEq X] {S : Finset X} {P : Finset (Finset X)}

theorem nonempty_of_mem (hP : IsNodePartition S P) {A : Finset X} (hA : A ∈ P) :
    A.Nonempty := hP.1 A hA
theorem pairwiseDisjoint (hP : IsNodePartition S P) :
    (P : Set (Finset X)).PairwiseDisjoint id := hP.2.1
theorem biUnion_eq (hP : IsNodePartition S P) : P.biUnion id = S := hP.2.2

theorem subset_of_mem (hP : IsNodePartition S P) {A : Finset X} (hA : A ∈ P) : A ⊆ S :=
  fun _ hx ↦ hP.biUnion_eq ▸ Finset.mem_biUnion.mpr ⟨A, hA, hx⟩

theorem eq_of_mem_of_mem (hP : IsNodePartition S P) {A B : Finset X}
    (hA : A ∈ P) (hB : B ∈ P) {x : X} (hxA : x ∈ A) (hxB : x ∈ B) : A = B :=
  by_contra fun hne ↦ Finset.disjoint_left.mp (hP.pairwiseDisjoint hA hB hne) hxA hxB

/-- Every element `x ∈ S` belongs to a unique block `A ∈ P` of a node partition `P` of `S`. -/
theorem existsUnique_mem (hP : IsNodePartition S P) {x : X} (hx : x ∈ S) :
    ∃! A : Finset X, A ∈ P ∧ x ∈ A := by
  rcases Finset.mem_biUnion.mp (hP.biUnion_eq.symm ▸ hx) with ⟨A, hA, hxA⟩
  exact ⟨A, ⟨hA, hxA⟩, fun B ⟨hB, hxB⟩ ↦ hP.eq_of_mem_of_mem hB hA hxB hxA⟩

/-- The sum of the block cardinalities in a node partition of `S` equals `S.card`. -/
theorem sum_card_eq (hP : IsNodePartition S P) : (∑ A ∈ P, A.card) = S.card := by
  rw [← hP.biUnion_eq, Finset.card_biUnion fun A hA B hB hne ↦ hP.pairwiseDisjoint hA hB hne]
  rfl

/-- Convert a node partition `IsNodePartition S P` into Mathlib's `Finpartition S`. -/
def toFinpartition (hP : IsNodePartition S P) : Finpartition S :=
  Finpartition.ofExistsUnique P (fun _ hA ↦ hP.subset_of_mem hA)
    (fun _ hx ↦ hP.existsUnique_mem hx) (fun hmem ↦ (hP.nonempty_of_mem hmem).ne_empty rfl)

@[simp] theorem toFinpartition_parts (hP : IsNodePartition S P) :
    hP.toFinpartition.parts = P := Finpartition.ofExistsUnique_parts ..

end IsNodePartition

/-- Every Mathlib `Finpartition S` induces an `IsNodePartition S fp.parts`. -/
theorem isNodePartition_of_finpartition {X : Type*} [DecidableEq X] {S : Finset X}
    (fp : Finpartition S) : IsNodePartition S fp.parts := by
  rw [isNodePartition_def]
  refine ⟨fun A hA ↦ Finset.nonempty_iff_ne_empty.mpr fun hA0 ↦
    fp.bot_notMem (by rwa [Finset.bot_eq_empty, ← hA0]), fp.disjoint, fp.biUnion_parts⟩

/-- Characterization of `IsNodePartition S P` via Mathlib's `Finpartition S`. -/
theorem isNodePartition_iff_exists_finpartition {X : Type*} [DecidableEq X]
    (S : Finset X) (P : Finset (Finset X)) :
    IsNodePartition S P ↔ ∃ fp : Finpartition S, fp.parts = P :=
  ⟨fun hP ↦ ⟨hP.toFinpartition, hP.toFinpartition_parts⟩,
    fun ⟨fp, hfp⟩ ↦ hfp ▸ isNodePartition_of_finpartition fp⟩

/-- Every element `x ∈ S` belongs to a unique block `A ∈ P` of a node partition `P` of `S`. -/
theorem existsUnique_mem_of_isNodePartition {X : Type*} [DecidableEq X]
    {S : Finset X} {P : Finset (Finset X)} (hP : IsNodePartition S P) {x : X} (hx : x ∈ S) :
    ∃! A : Finset X, A ∈ P ∧ x ∈ A := hP.existsUnique_mem hx

/-! ### 3. Candidate Bags, Singleton Deduction (`rule:mapping`), and Child Splitting (§3.2–3.3) -/

namespace Bag

variable {V₁ V₂ : Type*}

/-- If `B` is consistent with an injective map `Φ`, then `Φ` maps `B.left` onto `B.right`. -/
theorem ConsistentWith.image_eq [DecidableEq V₂] {B : Bag V₁ V₂} {Φ : V₁ → V₂}
    (hB : B.ConsistentWith Φ) (hΦ : Function.Injective Φ) : B.left.image Φ = B.right := by
  rw [Bag.consistentWith_def] at hB
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ hΦ, B.card_eq])
  intro v hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact hB u hu

theorem consistentWith_iff_image_eq [DecidableEq V₂] {B : Bag V₁ V₂} {Φ : V₁ → V₂}
    (hΦ : Function.Injective Φ) : B.ConsistentWith Φ ↔ B.left.image Φ = B.right :=
  ⟨fun hB ↦ hB.image_eq hΦ,
    fun himg ↦ (Bag.consistentWith_def B Φ).mpr fun _ hu ↦ himg ▸ Finset.mem_image_of_mem Φ hu⟩

/-- A bag `B = (P_i, Q_j)` has size `1` iff both `P_i = {u}` and `Q_j = {v}` are singletons. -/
theorem size_eq_one_iff (B : Bag V₁ V₂) :
    B.size = 1 ↔ ∃ u v, B.left = {u} ∧ B.right = {v} := by
  rw [Bag.size_def]
  refine ⟨fun h1 ↦ ?_, fun ⟨u, _, hu, _⟩ ↦ by rw [hu, Finset.card_singleton]⟩
  rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
  rcases Finset.card_eq_one.mp (B.card_eq.symm.trans h1) with ⟨v, hv⟩
  exact ⟨u, v, hu, hv⟩

/-- Soundness of the singleton-bag mapping rule: if `B = ({u}, {v})` is consistent with `Φ`,
then `Φ` must map `u` to `v`. -/
theorem apply_eq_of_singleton_consistent {B : Bag V₁ V₂} {u : V₁} {v : V₂} {Φ : V₁ → V₂}
    (hL : B.left = {u}) (hR : B.right = {v}) (hC : B.ConsistentWith Φ) : Φ u = v :=
  Finset.mem_singleton.mp (hR ▸ (Bag.consistentWith_def B Φ).mp hC u (hL ▸ by simp))

/-- Soundness of `\textsc{ExtBij}` under the singleton-bag mapping rule for the node bijection. -/
theorem extBijPred_of_singleton_consistent
    {B : Bag V₁ V₂} {u : V₁} {v : V₂} {Φ : V₁ → V₂} {ψ : PartialBij V₁ V₂}
    (hL : B.left = {u}) (hR : B.right = {v}) (hC : B.ConsistentWith Φ)
    (hΦ : Function.Injective Φ) (hext : ψ.ExtendsBy Φ) : extBijPred u v ψ :=
  extBijPred_of_extendsBy hΦ hext (apply_eq_of_singleton_consistent hL hR hC)

/-- Soundness of `\textsc{ExtBij}` under the singleton-bag mapping rule for the label bijection. -/
theorem extBijPred_label_of_singleton_consistent {α₁ α₂ : Type*}
    {B : Bag V₁ V₂} {u : V₁} {v : V₂} {Φ : V₁ → V₂}
    {l₁ : V₁ → α₁} {l₂ : V₂ → α₂} {f : α₁ → α₂} {ψf : PartialBij α₁ α₂}
    (hL : B.left = {u}) (hR : B.right = {v}) (hC : B.ConsistentWith Φ)
    (hf : Function.Injective f) (hfl : ∀ x, f (l₁ x) = l₂ (Φ x)) (hext : ψf.ExtendsBy f) :
    extBijPred (l₁ u) (l₂ v) ψf :=
  extBijPred_of_extendsBy hf hext (by rw [hfl u, apply_eq_of_singleton_consistent hL hR hC])

/-- Partition identity `#P_u + #(P_i \ P_u) = #B`. -/
theorem splitBag_card_add [DecidableEq V₁] (B : Bag V₁ V₂) (Cu : Finset V₁) :
    (B.splitBagInterLeft Cu).card + (B.splitBagDiffLeft Cu).card = B.size := by
  rw [Bag.splitBagDiffLeft_def, Bag.splitBagInterLeft_def, Bag.size_def,
    Finset.sdiff_inter_self_left, Finset.card_inter_add_card_sdiff]

/-- If `B` is consistent with an injective `Φ` that preserves child membership between `Cu` and
`Cv` on `B.left`, then `Φ` maps `P_u = P_i ∩ Cu` bijectively onto `Q_v = Q_j ∩ Cv`. -/
theorem splitBagInter_image_eq [DecidableEq V₁] [DecidableEq V₂]
    {B : Bag V₁ V₂} {Cu : Finset V₁} {Cv : Finset V₂} {Φ : V₁ → V₂}
    (hB : B.ConsistentWith Φ) (hΦ : Function.Injective Φ)
    (hchild : ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :
    (B.splitBagInterLeft Cu).image Φ = B.splitBagInterRight Cv := by
  have hB' : ∀ u ∈ B.left, Φ u ∈ B.right := (Bag.consistentWith_def B Φ).mp hB
  ext y; simp only [Bag.splitBagInterLeft_def, Bag.splitBagInterRight_def, Finset.mem_image,
    Finset.mem_inter]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hxB, hxCu⟩, rfl⟩; exact ⟨hB' x hxB, (hchild x hxB).mp hxCu⟩
  · rintro ⟨hyB, hyCv⟩
    rcases Finset.mem_image.mp ((hB.image_eq hΦ).symm ▸ hyB) with ⟨x, hxB, rfl⟩
    exact ⟨x, ⟨hxB, (hchild x hxB).mpr hyCv⟩, rfl⟩

/-- If `B` is consistent with an injective `Φ` that preserves child membership between `Cu` and
`Cv` on `B.left`, then `Φ` maps `P_i \ P_u` bijectively onto `Q_j \ Q_v`. -/
theorem splitBagDiff_image_eq [DecidableEq V₁] [DecidableEq V₂]
    {B : Bag V₁ V₂} {Cu : Finset V₁} {Cv : Finset V₂} {Φ : V₁ → V₂}
    (hB : B.ConsistentWith Φ) (hΦ : Function.Injective Φ)
    (hchild : ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :
    (B.splitBagDiffLeft Cu).image Φ = B.splitBagDiffRight Cv := by
  have hB' : ∀ u ∈ B.left, Φ u ∈ B.right := (Bag.consistentWith_def B Φ).mp hB
  ext y; simp only [Bag.splitBagDiffLeft_def, Bag.splitBagDiffRight_def, Finset.mem_image,
    Finset.mem_sdiff, Finset.mem_inter, not_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hxB, hxnot⟩, rfl⟩
    exact ⟨hB' x hxB, fun _ hyCv ↦ hxnot hxB ((hchild x hxB).mpr hyCv)⟩
  · rintro ⟨hyB, hynot⟩
    rcases Finset.mem_image.mp ((hB.image_eq hΦ).symm ▸ hyB) with ⟨x, hxB, rfl⟩
    exact ⟨x, ⟨hxB, fun _ hxCu ↦ hynot (hB' x hxB) ((hchild x hxB).mp hxCu)⟩, rfl⟩

/-- Cardinality equality `#P_u = #Q_v` under `\textsc{SplitChildren}` when `B` is consistent with
an injective child-preserving mapping `Φ`. -/
theorem splitBagInter_card_eq [DecidableEq V₁] [DecidableEq V₂]
    {B : Bag V₁ V₂} {Cu : Finset V₁} {Cv : Finset V₂} {Φ : V₁ → V₂}
    (hB : B.ConsistentWith Φ) (hΦ : Function.Injective Φ)
    (hchild : ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :
    (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card := by
  rw [← B.splitBagInter_image_eq hB hΦ hchild, Finset.card_image_of_injective _ hΦ]

/-- Cardinality equality `#(P_i \ P_u) = #(Q_j \ Q_v)` under `\textsc{SplitChildren}` when `B`
is consistent with an injective child-preserving mapping `Φ`. -/
theorem splitBagDiff_card_eq [DecidableEq V₁] [DecidableEq V₂]
    {B : Bag V₁ V₂} {Cu : Finset V₁} {Cv : Finset V₂} {Φ : V₁ → V₂}
    (hB : B.ConsistentWith Φ) (hΦ : Function.Injective Φ)
    (hchild : ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :
    (B.splitBagDiffLeft Cu).card = (B.splitBagDiffRight Cv).card := by
  rw [← B.splitBagDiff_image_eq hB hΦ hchild, Finset.card_image_of_injective _ hΦ]

/-- Pathological bag refutation: if `#P_u ≠ #Q_v` during `\textsc{SplitChildren}`, no injective
mapping `Φ` can be both consistent with `B` and child-preserving between `Cu` and `Cv`. -/
theorem not_consistentWith_of_splitBagInter_card_ne [DecidableEq V₁] [DecidableEq V₂]
    {B : Bag V₁ V₂} {Cu : Finset V₁} {Cv : Finset V₂} {Φ : V₁ → V₂}
    (hΦ : Function.Injective Φ)
    (hne : (B.splitBagInterLeft Cu).card ≠ (B.splitBagInterRight Cv).card) :
    ¬(B.ConsistentWith Φ ∧ ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :=
  fun ⟨hB, hchild⟩ ↦ hne (B.splitBagInter_card_eq hB hΦ hchild)

/-- The intersected child sub-bag `(P_u, Q_v)` produced by `\textsc{SplitChildren}` when `P_u` is
nonempty and `#P_u = #Q_v`. -/
def splitBagInter [DecidableEq V₁] [DecidableEq V₂] (B : Bag V₁ V₂)
    (Cu : Finset V₁) (Cv : Finset V₂) (hne : (B.splitBagInterLeft Cu).Nonempty)
    (hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card) : Bag V₁ V₂ :=
  ⟨B.splitBagInterLeft Cu, B.splitBagInterRight Cv, hne, hcard⟩

@[simp, grind =] theorem splitBagInter_left [DecidableEq V₁] [DecidableEq V₂] (B : Bag V₁ V₂)
    (Cu : Finset V₁) (Cv : Finset V₂) (hne : (B.splitBagInterLeft Cu).Nonempty)
    (hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card) :
    (B.splitBagInter Cu Cv hne hcard).left = B.splitBagInterLeft Cu := by rw [splitBagInter]

@[simp, grind =] theorem splitBagInter_right [DecidableEq V₁] [DecidableEq V₂] (B : Bag V₁ V₂)
    (Cu : Finset V₁) (Cv : Finset V₂) (hne : (B.splitBagInterLeft Cu).Nonempty)
    (hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card) :
    (B.splitBagInter Cu Cv hne hcard).right = B.splitBagInterRight Cv := by rw [splitBagInter]

/-- The complement sub-bag `(P_i \ P_u, Q_j \ Q_v)` produced by `\textsc{SplitChildren}` when
`P_i \ P_u` is nonempty and `#(P_i \ P_u) = #(Q_j \ Q_v)`. -/
def splitBagDiff [DecidableEq V₁] [DecidableEq V₂] (B : Bag V₁ V₂)
    (Cu : Finset V₁) (Cv : Finset V₂) (hne : (B.splitBagDiffLeft Cu).Nonempty)
    (hcard : (B.splitBagDiffLeft Cu).card = (B.splitBagDiffRight Cv).card) : Bag V₁ V₂ :=
  ⟨B.splitBagDiffLeft Cu, B.splitBagDiffRight Cv, hne, hcard⟩

@[simp, grind =] theorem splitBagDiff_left [DecidableEq V₁] [DecidableEq V₂] (B : Bag V₁ V₂)
    (Cu : Finset V₁) (Cv : Finset V₂) (hne : (B.splitBagDiffLeft Cu).Nonempty)
    (hcard : (B.splitBagDiffLeft Cu).card = (B.splitBagDiffRight Cv).card) :
    (B.splitBagDiff Cu Cv hne hcard).left = B.splitBagDiffLeft Cu := by rw [splitBagDiff]

@[simp, grind =] theorem splitBagDiff_right [DecidableEq V₁] [DecidableEq V₂] (B : Bag V₁ V₂)
    (Cu : Finset V₁) (Cv : Finset V₂) (hne : (B.splitBagDiffLeft Cu).Nonempty)
    (hcard : (B.splitBagDiffLeft Cu).card = (B.splitBagDiffRight Cv).card) :
    (B.splitBagDiff Cu Cv hne hcard).right = B.splitBagDiffRight Cv := by rw [splitBagDiff]

/-- The child-intersection sub-bag `(P_u, Q_v)` remains consistent with `Φ`. -/
theorem consistentWith_splitBagInter [DecidableEq V₁] [DecidableEq V₂]
    {B : Bag V₁ V₂} {Cu : Finset V₁} {Cv : Finset V₂} {Φ : V₁ → V₂}
    (hne : (B.splitBagInterLeft Cu).Nonempty)
    (hcard : (B.splitBagInterLeft Cu).card = (B.splitBagInterRight Cv).card)
    (hB : B.ConsistentWith Φ) (hchild : ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :
    (B.splitBagInter Cu Cv hne hcard).ConsistentWith Φ := by
  rw [Bag.consistentWith_def] at hB ⊢; intro x hx
  simp only [splitBagInter_left, splitBagInter_right, Bag.splitBagInterLeft_def,
    Bag.splitBagInterRight_def, Finset.mem_inter] at hx ⊢
  exact ⟨hB x hx.1, (hchild x hx.1).mp hx.2⟩

/-- The complement sub-bag `(P_i \ P_u, Q_j \ Q_v)` remains consistent with `Φ`. -/
theorem consistentWith_splitBagDiff [DecidableEq V₁] [DecidableEq V₂]
    {B : Bag V₁ V₂} {Cu : Finset V₁} {Cv : Finset V₂} {Φ : V₁ → V₂}
    (hne : (B.splitBagDiffLeft Cu).Nonempty)
    (hcard : (B.splitBagDiffLeft Cu).card = (B.splitBagDiffRight Cv).card)
    (hB : B.ConsistentWith Φ) (hchild : ∀ x ∈ B.left, x ∈ Cu ↔ Φ x ∈ Cv) :
    (B.splitBagDiff Cu Cv hne hcard).ConsistentWith Φ := by
  rw [Bag.consistentWith_def] at hB ⊢; intro x hx
  simp only [splitBagDiff_left, splitBagDiff_right, Bag.splitBagDiffLeft_def,
    Bag.splitBagDiffRight_def, Finset.mem_sdiff, Finset.mem_inter, not_and] at hx ⊢
  exact ⟨hB x hx.1, fun _ hΦx ↦ hx.2 hx.1 ((hchild x hx.1).mpr hΦx)⟩

end Bag

/-! ### 4. Collections, Singleton Deduction (`rule:collection`), and `Collection.eraseLevel` -/

namespace CollectionLevel

variable {V₁ V₂ : Type*} {n : ℕ}

theorem WellLabeled.isMonoBlock_left {α₁ α₂ : Type*} {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {L : CollectionLevel V₁ V₂ n} (hWL : L.WellLabeled l₁ l₂) {P : Finset V₁}
    (hP : P ∈ L.left) : IsMonoBlock l₁ n P := by
  rw [CollectionLevel.wellLabeled_def] at hWL; rw [isMonoBlock_def]
  exact ⟨L.card_left_mem P hP, hWL.1 P hP⟩

theorem WellLabeled.isMonoBlock_right {α₁ α₂ : Type*} {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {L : CollectionLevel V₁ V₂ n} (hWL : L.WellLabeled l₁ l₂) {Q : Finset V₂}
    (hQ : Q ∈ L.right) : IsMonoBlock l₂ n Q := by
  rw [CollectionLevel.wellLabeled_def] at hWL; rw [isMonoBlock_def]
  exact ⟨L.card_right_mem Q hQ, hWL.2 Q hQ⟩

/-- A collection level `C(n)` has multiplicity `#C(n) = 1` iff both `C₁(n) = {P}` and
`C₂(n) = {Q}` are singletons. -/
theorem count_eq_one_iff (L : CollectionLevel V₁ V₂ n) :
    L.count = 1 ↔ ∃ P Q, L.left = {P} ∧ L.right = {Q} := by
  rw [CollectionLevel.count_def]
  refine ⟨fun h1 ↦ ?_, fun ⟨P, _, hP, _⟩ ↦ by rw [hP, Finset.card_singleton]⟩
  rcases Finset.card_eq_one.mp h1 with ⟨P, hP⟩
  rcases Finset.card_eq_one.mp (L.card_eq.symm.trans h1) with ⟨Q, hQ⟩
  exact ⟨P, Q, hP, hQ⟩

/-- When `0 < n`, any pair of blocks `P ∈ C₁(n)` and `Q ∈ C₂(n)` forms a `Bag V₁ V₂` of size `n`. -/
def toBagOfMem (L : CollectionLevel V₁ V₂ n) {P : Finset V₁} {Q : Finset V₂}
    (hP : P ∈ L.left) (hQ : Q ∈ L.right) (hn : 0 < n) : Bag V₁ V₂ :=
  ⟨P, Q, Finset.card_pos.mp (L.card_left_mem P hP ▸ hn),
    by rw [L.card_left_mem P hP, L.card_right_mem Q hQ]⟩

@[simp, grind =] theorem toBagOfMem_left (L : CollectionLevel V₁ V₂ n) {P : Finset V₁}
    {Q : Finset V₂} (hP : P ∈ L.left) (hQ : Q ∈ L.right) (hn : 0 < n) :
    (L.toBagOfMem hP hQ hn).left = P := by rw [toBagOfMem]

@[simp, grind =] theorem toBagOfMem_right (L : CollectionLevel V₁ V₂ n) {P : Finset V₁}
    {Q : Finset V₂} (hP : P ∈ L.left) (hQ : Q ∈ L.right) (hn : 0 < n) :
    (L.toBagOfMem hP hQ hn).right = Q := by rw [toBagOfMem]

@[simp, grind =] theorem toBagOfMem_size (L : CollectionLevel V₁ V₂ n) {P : Finset V₁}
    {Q : Finset V₂} (hP : P ∈ L.left) (hQ : Q ∈ L.right) (hn : 0 < n) :
    (L.toBagOfMem hP hQ hn).size = n := by
  rw [Bag.size_def, toBagOfMem_left]; exact L.card_left_mem P hP

/-- Soundness of singleton collection-level conversion into a bag: if `C₁(n) = {P}`,
`C₂(n) = {Q}`, and `C(n)` is consistent with `Φ`, then `P.image Φ = Q`. -/
theorem image_eq_of_singleton_consistent [DecidableEq V₂] {L : CollectionLevel V₁ V₂ n}
    {P : Finset V₁} {Q : Finset V₂} {Φ : V₁ → V₂}
    (hL : L.left = {P}) (hR : L.right = {Q}) (hC : L.ConsistentWith Φ) : P.image Φ = Q :=
  Finset.mem_singleton.mp (hR ▸ (CollectionLevel.consistentWith_def L Φ).mp hC P (hL ▸ by simp))

theorem consistentWith_toBagOfSingleton [DecidableEq V₂] {L : CollectionLevel V₁ V₂ n}
    {P : Finset V₁} {Q : Finset V₂} {Φ : V₁ → V₂}
    (hL : L.left = {P}) (hR : L.right = {Q}) (hn : 0 < n) (hC : L.ConsistentWith Φ) :
    (L.toBagOfMem (hL ▸ Finset.mem_singleton_self P)
      (hR ▸ Finset.mem_singleton_self Q) hn).ConsistentWith Φ := by
  rw [Bag.consistentWith_def]; intro u hu
  rw [toBagOfMem_left] at hu; rw [toBagOfMem_right, ← image_eq_of_singleton_consistent hL hR hC]
  exact Finset.mem_image_of_mem Φ hu

/-- Soundness of the label deduction in a singleton collection level: if `C₁(n) = {P}` and
`C₂(n) = {Q}` in a well-labeled collection level consistent with `Φ`, and `f (l₁ x) = l₂ (Φ x)`
for all `x`, then `f (l₁ u) = l₂ v` for every `u ∈ P` and `v ∈ Q`. -/
theorem label_eq_of_singleton_consistent [DecidableEq V₂] {α₁ α₂ : Type*}
    {l₁ : V₁ → α₁} {l₂ : V₂ → α₂} {L : CollectionLevel V₁ V₂ n}
    {P : Finset V₁} {Q : Finset V₂} {Φ : V₁ → V₂} {f : α₁ → α₂}
    (hL : L.left = {P}) (hR : L.right = {Q}) (hC : L.ConsistentWith Φ)
    (hWL : L.WellLabeled l₁ l₂) (hfl : ∀ x, f (l₁ x) = l₂ (Φ x))
    {u : V₁} (hu : u ∈ P) {v : V₂} (hv : v ∈ Q) : f (l₁ u) = l₂ v := by
  rw [CollectionLevel.wellLabeled_def] at hWL
  rcases hWL.2 Q (hR ▸ Finset.mem_singleton_self Q) with ⟨b, hb⟩
  have hΦu : Φ u ∈ Q :=
    image_eq_of_singleton_consistent hL hR hC ▸ Finset.mem_image_of_mem Φ hu
  rw [hfl u, hb (Φ u) hΦu, hb v hv]

/-- Soundness of `\textsc{ExtBij}` in a singleton collection level. -/
theorem extBijPred_of_singleton_consistent [DecidableEq V₂] {α₁ α₂ : Type*}
    {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {L : CollectionLevel V₁ V₂ n} {P : Finset V₁} {Q : Finset V₂}
    {Φ : V₁ → V₂} {f : α₁ → α₂} {ψf : PartialBij α₁ α₂}
    (hL : L.left = {P}) (hR : L.right = {Q}) (hC : L.ConsistentWith Φ)
    (hWL : L.WellLabeled l₁ l₂) (hf : Function.Injective f)
    (hfl : ∀ x, f (l₁ x) = l₂ (Φ x)) (hext : ψf.ExtendsBy f)
    {u : V₁} (hu : u ∈ P) {v : V₂} (hv : v ∈ Q) : extBijPred (l₁ u) (l₂ v) ψf :=
  extBijPred_of_extendsBy hf hext (label_eq_of_singleton_consistent hL hR hC hWL hfl hu hv)

end CollectionLevel

namespace Collection

variable {V₁ V₂ : Type*}

/-- Remove level `n` from a collection `C`, erasing `n` from `support` and replacing `C.level n`
with `CollectionLevel.empty n`. -/
def eraseLevel (C : Collection V₁ V₂) (n : ℕ) : Collection V₁ V₂ where
  support := C.support.erase n
  level k := if k = n then CollectionLevel.empty k else C.level k
  count_eq_zero_of_notMem k hk := by
    by_cases hkn : k = n
    · simp [hkn]
    · simp [hkn, C.count_eq_zero_of_notMem k fun h ↦ hk (Finset.mem_erase.mpr ⟨hkn, h⟩)]

@[simp] theorem eraseLevel_support (C : Collection V₁ V₂) (n : ℕ) :
    (C.eraseLevel n).support = C.support.erase n := by rw [eraseLevel]

@[simp] theorem eraseLevel_level_self (C : Collection V₁ V₂) (n : ℕ) :
    (C.eraseLevel n).level n = CollectionLevel.empty n := by rw [eraseLevel]; simp

theorem eraseLevel_level_of_ne (C : Collection V₁ V₂) {n k : ℕ} (hk : k ≠ n) :
    (C.eraseLevel n).level k = C.level k := by rw [eraseLevel]; simp [hk]

@[simp] theorem eraseLevel_count_self (C : Collection V₁ V₂) (n : ℕ) :
    (C.eraseLevel n).count n = 0 := by
  rw [Collection.count_def, eraseLevel_level_self, CollectionLevel.empty_count]

theorem eraseLevel_count_of_ne (C : Collection V₁ V₂) {n k : ℕ} (hk : k ≠ n) :
    (C.eraseLevel n).count k = C.count k := by
  rw [Collection.count_def, Collection.count_def, eraseLevel_level_of_ne C hk]

theorem WellLabeled.eraseLevel {α₁ α₂ : Type*} {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    {C : Collection V₁ V₂} (hWL : C.WellLabeled l₁ l₂) (n : ℕ) :
    (C.eraseLevel n).WellLabeled l₁ l₂ := by
  rw [Collection.wellLabeled_def] at hWL ⊢; intro k; by_cases hk : k = n
  · subst hk; rw [eraseLevel_level_self, CollectionLevel.wellLabeled_def]; simp
  · rw [eraseLevel_level_of_ne C hk]; exact hWL k

theorem ConsistentWith.eraseLevel [DecidableEq V₂] {C : Collection V₁ V₂} {Φ : V₁ → V₂}
    (hC : C.ConsistentWith Φ) (n : ℕ) : (C.eraseLevel n).ConsistentWith Φ := by
  rw [Collection.consistentWith_def] at hC ⊢; intro k; by_cases hk : k = n
  · subst hk; rw [eraseLevel_level_self, CollectionLevel.consistentWith_def]; simp
  · rw [eraseLevel_level_of_ne C hk]; exact hC k

/-- Removing a singleton level `#C(n) = 1` reduces `totalBlocks` by `1`. -/
theorem totalBlocks_eraseLevel_of_count_eq_one (C : Collection V₁ V₂) {n : ℕ}
    (h1 : C.count n = 1) : (C.eraseLevel n).totalBlocks + 1 = C.totalBlocks := by
  have hn : n ∈ C.support := C.mem_support_of_count_pos (by omega)
  rw [Collection.totalBlocks_def, Collection.totalBlocks_def, eraseLevel_support]
  have hsum : (∑ k ∈ C.support.erase n, (C.eraseLevel n).count k) =
      ∑ k ∈ C.support.erase n, C.count k :=
    Finset.sum_congr rfl fun k hk ↦ C.eraseLevel_count_of_ne (Finset.ne_of_mem_erase hk)
  rw [hsum, add_comm, ← h1]; exact Finset.add_sum_erase C.support C.count hn

end Collection

/-! ### 5. Linearity Bound on `\textsc{MapNodes}` (Section 4.1, Proposition 1) -/

section LinearityBound

variable {V₁ V₂ : Type*} [Fintype V₁]

/-- The number of nodes of `V₁` not yet mapped in the partial bijection `ψ`. -/
def unmappedNodes (ψ : PartialBij V₁ V₂) : ℕ := Fintype.card V₁ - ψ.dom.card

theorem unmappedNodes_def (ψ : PartialBij V₁ V₂) :
    unmappedNodes ψ = Fintype.card V₁ - ψ.dom.card := by rw [unmappedNodes]

theorem card_dom_le_card (ψ : PartialBij V₁ V₂) : ψ.dom.card ≤ Fintype.card V₁ :=
  Finset.card_le_univ ψ.dom

theorem unmappedNodes_add_card_dom (ψ : PartialBij V₁ V₂) :
    unmappedNodes ψ + ψ.dom.card = Fintype.card V₁ :=
  unmappedNodes_def ψ ▸ Nat.sub_add_cancel (card_dom_le_card ψ)

@[simp, grind =] theorem unmappedNodes_empty :
    unmappedNodes (PartialBij.empty : PartialBij V₁ V₂) = Fintype.card V₁ := by
  rw [unmappedNodes_def, PartialBij.empty_dom, Finset.card_empty, Nat.sub_zero]

theorem unmappedNodes_pos_of_notMem {ψ : PartialBij V₁ V₂} {u : V₁} (hu : u ∉ ψ.dom) :
    0 < unmappedNodes ψ := by
  classical
  have hlt : ψ.dom.card < (insert u ψ.dom).card := by
    rw [Finset.card_insert_of_notMem hu]; exact Nat.lt_succ_self _
  rw [unmappedNodes_def]; exact Nat.sub_pos_of_lt (hlt.trans_le (Finset.card_le_univ _))

/-- Mapping an unmapped node `u ∉ ψ.dom` to `v` via `extBijExtend` reduces the number of unmapped
nodes by `1`. -/
theorem unmappedNodes_extBijExtend_eq_sub_one [DecidableEq V₁] [DecidableEq V₂]
    {u : V₁} {v : V₂} {ψ : PartialBij V₁ V₂} (h : extBijPred u v ψ) (hu : u ∉ ψ.dom) :
    unmappedNodes (extBijExtend u v ψ h) = unmappedNodes ψ - 1 := by
  rw [unmappedNodes_def, unmappedNodes_def, extBijExtend_card_dom_of_notMem h hu, Nat.sub_sub]

/-- Mapping an unmapped node `u ∉ ψ.dom` strictly decreases `unmappedNodes`. -/
theorem unmappedNodes_extBijExtend_lt [DecidableEq V₁] [DecidableEq V₂]
    {u : V₁} {v : V₂} {ψ : PartialBij V₁ V₂} (h : extBijPred u v ψ) (hu : u ∉ ψ.dom) :
    unmappedNodes (extBijExtend u v ψ h) < unmappedNodes ψ :=
  (unmappedNodes_extBijExtend_eq_sub_one h hu).symm ▸
    Nat.sub_lt (unmappedNodes_pos_of_notMem hu) Nat.one_pos

end LinearityBound

/-- A productive `\textsc{MapNodes}` step from `ψ` to `ψ'`, mapping a previously unmapped node
`u ∉ ψ.dom` to `v` via `extBijExtend`. -/
def IsProductiveMapStep {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (ψ ψ' : PartialBij V₁ V₂) : Prop :=
  ∃ (u : V₁) (v : V₂) (h : extBijPred u v ψ), u ∉ ψ.dom ∧ ψ' = extBijExtend u v ψ h

theorem isProductiveMapStep_def {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (ψ ψ' : PartialBij V₁ V₂) : IsProductiveMapStep ψ ψ' ↔
      ∃ (u : V₁) (v : V₂) (h : extBijPred u v ψ), u ∉ ψ.dom ∧ ψ' = extBijExtend u v ψ h := Iff.rfl

theorem IsProductiveMapStep.card_dom_eq {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {ψ ψ' : PartialBij V₁ V₂} (hstep : IsProductiveMapStep ψ ψ') :
    ψ'.dom.card = ψ.dom.card + 1 := by
  rcases hstep with ⟨u, v, h, hu, rfl⟩; exact extBijExtend_card_dom_of_notMem h hu

theorem IsProductiveMapStep.unmappedNodes_lt {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [DecidableEq V₂] {ψ ψ' : PartialBij V₁ V₂}
    (hstep : IsProductiveMapStep ψ ψ') : unmappedNodes ψ' < unmappedNodes ψ := by
  rcases hstep with ⟨u, v, h, hu, rfl⟩; exact unmappedNodes_extBijExtend_lt h hu

/-- Along any chain of productive `\textsc{MapNodes}` steps starting from `ψ₀`, the final domain
cardinality equals `ψ₀.dom.card + tr.length`. -/
theorem card_dom_getLast_of_isChain_productiveMapStep {V₁ V₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] :
    ∀ (tr : List (PartialBij V₁ V₂)) (ψ₀ : PartialBij V₁ V₂),
      List.IsChain IsProductiveMapStep (ψ₀ :: tr) →
      ((ψ₀ :: tr).getLast (List.cons_ne_nil ψ₀ tr)).dom.card = ψ₀.dom.card + tr.length
  | [], _, _ => by simp
  | ψ₁ :: tr, ψ₀, hchain => by
    rcases List.isChain_cons_cons.mp hchain with ⟨hstep, hrest⟩
    simp only [List.getLast_cons_cons, List.length_cons]
    rw [card_dom_getLast_of_isChain_productiveMapStep tr ψ₁ hrest, hstep.card_dom_eq]; omega

/-- **Proposition 1** (linearity bound on `\textsc{MapNodes}`): the number of productive calls to
`\textsc{MapNodes}` in any execution chain is bounded by `unmappedNodes ψ₀`. -/
theorem mapNodes_calls_le_unmappedNodes {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [DecidableEq V₂] (ψ₀ : PartialBij V₁ V₂)
    (tr : List (PartialBij V₁ V₂)) (hchain : List.IsChain IsProductiveMapStep (ψ₀ :: tr)) :
    tr.length ≤ unmappedNodes ψ₀ := by
  have hlast := card_dom_getLast_of_isChain_productiveMapStep tr ψ₀ hchain
  have hle := card_dom_le_card ((ψ₀ :: tr).getLast (List.cons_ne_nil ψ₀ tr))
  rw [hlast] at hle; rw [unmappedNodes_def]; omega

/-- **Proposition 1** (tree-size form): the number of productive calls to `\textsc{MapNodes}` in
any execution chain is at most `Fintype.card V₁`. -/
theorem mapNodes_calls_le_card {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [DecidableEq V₂] (ψ₀ : PartialBij V₁ V₂)
    (tr : List (PartialBij V₁ V₂)) (hchain : List.IsChain IsProductiveMapStep (ψ₀ :: tr)) :
    tr.length ≤ Fintype.card V₁ :=
  (mapNodes_calls_le_unmappedNodes ψ₀ tr hchain).trans (Nat.sub_le _ _)

/-! ### 6. Search-Space Cardinality and Reduction Factors (Section 4.2) -/

section SearchSpaceCard

variable {V₁ V₂ : Type*}

/-- Every bag contributes a strictly positive factor to the search space. -/
theorem Bag.searchCard_pos (B : Bag V₁ V₂) : 0 < B.searchCard :=
  B.searchCard_def ▸ Nat.factorial_pos B.size

/-- Number of candidate mappings associated with a collection level of block size `n` and
multiplicity `m = #C(n)`: `(n!)^m * m!`. -/
def collectionTermCard (n m : ℕ) : ℕ := n.factorial ^ m * m.factorial

theorem collectionTermCard_def (n m : ℕ) :
    collectionTermCard n m = n.factorial ^ m * m.factorial := by rw [collectionTermCard]

theorem collectionTermCard_pos (n m : ℕ) : 0 < collectionTermCard n m :=
  collectionTermCard_def n m ▸
    Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos n)) (Nat.factorial_pos m)

@[simp, grind =] theorem collectionTermCard_zero (n : ℕ) : collectionTermCard n 0 = 1 := by
  rw [collectionTermCard_def, pow_zero, Nat.factorial_zero, mul_one]

@[simp, grind =] theorem collectionTermCard_one (n : ℕ) :
    collectionTermCard n 1 = n.factorial := by
  rw [collectionTermCard_def, pow_one, Nat.factorial_one, mul_one]

theorem collectionTermCard_succ (n m : ℕ) :
    collectionTermCard n (m + 1) = collectionTermCard n m * n.factorial * (m + 1) := by
  rw [collectionTermCard_def, collectionTermCard_def, pow_succ, Nat.factorial_succ]; ring

/-- Every collection contributes a strictly positive factor to the search space. -/
theorem Collection.searchCard_pos (C : Collection V₁ V₂) : 0 < C.searchCard :=
  C.searchCard_def ▸ Finset.prod_pos fun n _ ↦ collectionTermCard_pos n (C.count n)

/-- Helper lemma: positive product of a list of natural numbers whose elements are positive. -/
private theorem list_prod_pos_of_mem_pos : ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.prod_cons]
    exact Nat.mul_pos (h x List.mem_cons_self)
      (list_prod_pos_of_mem_pos fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-- The total search-space cardinality
`N(\mathbb{B}, \mathbb{C}) = \prod_{B ∈ \mathbb{B}} (#B)! \prod_{C ∈ \mathbb{C}}
\prod_n (n!)^{#C(n)} (#C(n))!`. -/
def searchSpaceCard (bags : List (Bag V₁ V₂)) (collections : List (Collection V₁ V₂)) : ℕ :=
  (bags.map Bag.searchCard).prod * (collections.map Collection.searchCard).prod

theorem searchSpaceCard_def (bags : List (Bag V₁ V₂)) (collections : List (Collection V₁ V₂)) :
    searchSpaceCard bags collections =
      (bags.map Bag.searchCard).prod * (collections.map Collection.searchCard).prod := by
  rw [searchSpaceCard]

theorem searchSpaceCard_pos (bags : List (Bag V₁ V₂))
    (collections : List (Collection V₁ V₂)) : 0 < searchSpaceCard bags collections := by
  rw [searchSpaceCard_def]
  exact Nat.mul_pos
    (list_prod_pos_of_mem_pos fun _ hx ↦
      let ⟨B, _, hB⟩ := List.mem_map.mp hx; hB ▸ B.searchCard_pos)
    (list_prod_pos_of_mem_pos fun _ hx ↦
      let ⟨C, _, hC⟩ := List.mem_map.mp hx; hC ▸ C.searchCard_pos)

/-! #### Invariance of `N(\mathbb{B}, \mathbb{C})` under Deduction Rules 1 and 2 -/

/-- A singleton bag `#B = 1` contributes `1! = 1` to the search-space product. -/
theorem Bag.searchCard_of_size_eq_one {B : Bag V₁ V₂} (hB : B.size = 1) : B.searchCard = 1 := by
  rw [Bag.searchCard_def, hB, Nat.factorial_one]

/-- Deleting a bag `B` of size `1` (Deduction Rule 1) leaves `searchSpaceCard` unchanged. -/
theorem searchSpaceCard_cons_of_size_eq_one {B : Bag V₁ V₂} (hB : B.size = 1)
    (bags : List (Bag V₁ V₂)) (collections : List (Collection V₁ V₂)) :
    searchSpaceCard (B :: bags) collections = searchSpaceCard bags collections := by
  rw [searchSpaceCard_def, searchSpaceCard_def, List.map_cons, List.prod_cons,
    Bag.searchCard_of_size_eq_one hB, one_mul]

/-- Removing a collection level `n` with multiplicity `#C(n) = 1` extracts a factor of `n!`. -/
theorem Collection.searchCard_eraseLevel_of_count_eq_one (C : Collection V₁ V₂) {n : ℕ}
    (h1 : C.count n = 1) : n.factorial * (C.eraseLevel n).searchCard = C.searchCard := by
  have hn : n ∈ C.support := C.mem_support_of_count_pos (by omega)
  rw [Collection.searchCard_def, Collection.searchCard_def, C.eraseLevel_support]
  have hprod : (∏ k ∈ C.support.erase n,
      k.factorial ^ (C.eraseLevel n).count k * ((C.eraseLevel n).count k).factorial) =
      ∏ k ∈ C.support.erase n, k.factorial ^ C.count k * (C.count k).factorial :=
    Finset.prod_congr rfl fun k hk ↦ by rw [C.eraseLevel_count_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hprod, ← Finset.mul_prod_erase C.support
    (fun k ↦ k.factorial ^ C.count k * (C.count k).factorial) hn, h1, pow_one,
    Nat.factorial_one, mul_one]

/-- Converting a singleton collection level `#C(n) = 1` into a bag `B` of size `n`
(Deduction Rule 2) leaves `searchSpaceCard` unchanged. -/
theorem searchSpaceCard_deductionRule2 {B : Bag V₁ V₂} {C : Collection V₁ V₂} {n : ℕ}
    (hB : B.size = n) (h1 : C.count n = 1)
    (bags : List (Bag V₁ V₂)) (collections : List (Collection V₁ V₂)) :
    searchSpaceCard (B :: bags) (C.eraseLevel n :: collections) =
      searchSpaceCard bags (C :: collections) := by
  rw [searchSpaceCard_def, searchSpaceCard_def]
  simp only [List.map_cons, List.prod_cons, Bag.searchCard_def, hB]
  rw [← C.searchCard_eraseLevel_of_count_eq_one h1]; ring

/-! #### Exact Binomial Reduction Factor for Bag Splitting -/

/-- Fundamental factorial identity for bag splitting: `p! * q! * \binom{p+q}{p} = (p + q)!`. -/
theorem bag_split_factorial_mul_choose (p q : ℕ) :
    p.factorial * q.factorial * Nat.choose (p + q) p = (p + q).factorial := by
  have h := Nat.add_choose_mul_factorial_mul_factorial q p
  rw [Nat.add_comm q p] at h; linarith

/-- Splitting a bag `B` of size `p + q` into two bags `B₁` and `B₂` of sizes `p` and `q`
reduces the bag factorial by a factor of `Nat.choose (p + q) p`. -/
theorem Bag.searchCard_split_mul_choose {B B₁ B₂ : Bag V₁ V₂} {p q : ℕ}
    (h₁ : B₁.size = p) (h₂ : B₂.size = q) (hB : B.size = p + q) :
    B₁.searchCard * B₂.searchCard * Nat.choose (p + q) p = B.searchCard := by
  rw [Bag.searchCard_def, Bag.searchCard_def, Bag.searchCard_def, h₁, h₂, hB]
  exact bag_split_factorial_mul_choose p q

/-- Splitting a bag `B` of size `p + q` into two bags `B₁` and `B₂` of sizes `p` and `q`
reduces the total search-space cardinality `searchSpaceCard` by a factor of
`Nat.choose (p + q) p`. -/
theorem searchSpaceCard_bag_split_mul_choose {B B₁ B₂ : Bag V₁ V₂} {p q : ℕ}
    (h₁ : B₁.size = p) (h₂ : B₂.size = q) (hB : B.size = p + q)
    (bags : List (Bag V₁ V₂)) (collections : List (Collection V₁ V₂)) :
    searchSpaceCard (B₁ :: B₂ :: bags) collections * Nat.choose (p + q) p =
      searchSpaceCard (B :: bags) collections := by
  rw [searchSpaceCard_def, searchSpaceCard_def]; simp only [List.map_cons, List.prod_cons]
  rw [← Bag.searchCard_split_mul_choose h₁ h₂ hB]; ring

/-- Exact rational ratio for bag splitting: replacing a bag of size `p + q` by two bags of sizes
`p` and `q` divides `searchSpaceCard` by `\binom{p+q}{p}`. -/
theorem searchSpaceCard_bag_split_div_rat {B B₁ B₂ : Bag V₁ V₂} {p q : ℕ}
    (h₁ : B₁.size = p) (h₂ : B₂.size = q) (hB : B.size = p + q)
    (bags : List (Bag V₁ V₂)) (collections : List (Collection V₁ V₂)) :
    (searchSpaceCard (B :: bags) collections : ℚ) /
        (searchSpaceCard (B₁ :: B₂ :: bags) collections : ℚ) = (Nat.choose (p + q) p : ℚ) := by
  have hpos : (searchSpaceCard (B₁ :: B₂ :: bags) collections : ℚ) ≠ 0 := by
    exact_mod_cast (searchSpaceCard_pos (B₁ :: B₂ :: bags) collections).ne'
  rw [div_eq_iff hpos, mul_comm]
  exact_mod_cast (searchSpaceCard_bag_split_mul_choose h₁ h₂ hB bags collections).symm

/-! #### Exact Reduction Factor for Collection Splitting -/

/-- Local three-level identity when cutting one block of size `p + q` into blocks of sizes `p`
and `q` (`p ≠ q`). -/
theorem collectionTermCard_split_three_mul (p q cp cq cpq : ℕ) (hcpq : 1 ≤ cpq) :
    collectionTermCard p cp * collectionTermCard q cq *
        collectionTermCard (p + q) cpq * ((cp + 1) * (cq + 1)) =
      collectionTermCard p (cp + 1) * collectionTermCard q (cq + 1) *
        collectionTermCard (p + q) (cpq - 1) * (Nat.choose (p + q) p * cpq) := by
  obtain ⟨m, rfl⟩ : ∃ m, cpq = m + 1 := ⟨cpq - 1, (Nat.sub_add_cancel hcpq).symm⟩
  simp only [Nat.add_sub_cancel, collectionTermCard_succ]
  rw [← bag_split_factorial_mul_choose p q]; ring

/-- Helper lemma extracting three distinct elements `a, b, c ∈ S` from a product over `S`. -/
private theorem prod_extract_three {α : Type*} [CommMonoid α] {S : Finset ℕ}
    {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : ℕ → α) :
    ∏ n ∈ S, f n = f a * f b * f c * ∏ n ∈ ((S.erase a).erase b).erase c, f n := by
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hc' : c ∈ (S.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, hc⟩⟩
  rw [← Finset.mul_prod_erase S f ha, ← Finset.mul_prod_erase (S.erase a) f hb',
    ← Finset.mul_prod_erase ((S.erase a).erase b) f hc']
  simp only [mul_assoc]

/-- Exact cross-multiplied integer identity for collection splitting (`p ≠ q`): when an element
of `C(p + q)` is split into two elements of sizes `p > 0` and `q > 0` with `p ≠ q`, so that
`#C(p + q)` decreases by `1` while `#C(p)` and `#C(q)` each increase by `1`, the collection
search-space cardinality satisfies
`C.searchCard * ((#C(p) + 1) * (#C(q) + 1)) = C'.searchCard * (\binom{p+q}{p} * #C(p + q))`. -/
theorem collectionSearchCard_split_mul {C C' : Collection V₁ V₂} {p q : ℕ}
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hpq_ne : p ≠ q) (hcpq : 1 ≤ C.count (p + q))
    (hp : C'.count p = C.count p + 1) (hq : C'.count q = C.count q + 1)
    (hpq : C'.count (p + q) = C.count (p + q) - 1)
    (hother : ∀ k, k ≠ p → k ≠ q → k ≠ p + q → C'.count k = C.count k) :
    C.searchCard * ((C.count p + 1) * (C.count q + 1)) =
      C'.searchCard * (Nat.choose (p + q) p * C.count (p + q)) := by
  let S : Finset ℕ := C.support ∪ C'.support ∪ {p, q, p + q}
  have hsubC : C.support ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hsubC' : C'.support ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hp_pq : p ≠ p + q := by omega
  have hq_pq : q ≠ p + q := by omega
  rw [C.searchCard_eq_prod_of_subset hsubC, C'.searchCard_eq_prod_of_subset hsubC']
  simp only [← collectionTermCard_def]
  rw [prod_extract_three (Finset.mem_union_right _ (by simp))
      (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))
      hpq_ne hp_pq hq_pq (fun n ↦ collectionTermCard n (C.count n)),
    prod_extract_three (Finset.mem_union_right _ (by simp))
      (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))
      hpq_ne hp_pq hq_pq (fun n ↦ collectionTermCard n (C'.count n))]
  have hrest : (∏ n ∈ ((S.erase p).erase q).erase (p + q), collectionTermCard n (C'.count n)) =
      ∏ n ∈ ((S.erase p).erase q).erase (p + q), collectionTermCard n (C.count n) :=
    Finset.prod_congr rfl fun k hk ↦ by
      simp only [Finset.mem_erase] at hk
      exact congrArg (collectionTermCard k) (hother k hk.2.2.1 hk.2.1 hk.1)
  rw [hrest, hp, hq, hpq]
  have hlocal := collectionTermCard_split_three_mul p q (C.count p) (C.count q)
    (C.count (p + q)) hcpq
  set R := ∏ n ∈ ((S.erase p).erase q).erase (p + q), collectionTermCard n (C.count n)
  calc _ = (collectionTermCard p (C.count p) * collectionTermCard q (C.count q) *
        collectionTermCard (p + q) (C.count (p + q)) * ((C.count p + 1) * (C.count q + 1))) *
        R := by ring
    _ = _ := by rw [hlocal]; ring

/-- Exact rational reduction factor for collection splitting (`p ≠ q`): splitting an element of
`C(p + q)` into two elements of sizes `p > 0` and `q > 0` (`p ≠ q`) modifies the collection
search-space cardinality by the ratio
`\binom{p+q}{p} \frac{#C(p+q)}{(#C(p) + 1)(#C(q) + 1)}`. -/
theorem collectionSearchCard_split_div_rat {C C' : Collection V₁ V₂} {p q : ℕ}
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hpq_ne : p ≠ q) (hcpq : 1 ≤ C.count (p + q))
    (hp : C'.count p = C.count p + 1) (hq : C'.count q = C.count q + 1)
    (hpq : C'.count (p + q) = C.count (p + q) - 1)
    (hother : ∀ k, k ≠ p → k ≠ q → k ≠ p + q → C'.count k = C.count k) :
    (C.searchCard : ℚ) / (C'.searchCard : ℚ) =
      ((Nat.choose (p + q) p : ℚ) * (C.count (p + q) : ℚ)) /
        (((C.count p : ℚ) + 1) * ((C.count q : ℚ) + 1)) := by
  have hpos' : (C'.searchCard : ℚ) ≠ 0 := by exact_mod_cast (Collection.searchCard_pos C').ne'
  have hdenom : (((C.count p : ℚ) + 1) * ((C.count q : ℚ) + 1)) ≠ 0 := by positivity
  rw [div_eq_div_iff hpos' hdenom, mul_comm _ (C'.searchCard : ℚ)]
  exact_mod_cast collectionSearchCard_split_mul hp_pos hq_pos hpq_ne hcpq hp hq hpq hother

/-- Local two-level identity for the equal-parts case (`p = q`): cutting one block of size `2 * p`
into two blocks of size `p` decreases `#C(2p)` by `1` and increases `#C(p)` by `2`. -/
theorem collectionTermCard_split_eq_two_mul (p cp c2p : ℕ) (hc2p : 1 ≤ c2p) :
    collectionTermCard p cp * collectionTermCard (2 * p) c2p * ((cp + 1) * (cp + 2)) =
      collectionTermCard p (cp + 2) * collectionTermCard (2 * p) (c2p - 1) *
        (Nat.choose (2 * p) p * c2p) := by
  obtain ⟨m, rfl⟩ : ∃ m, c2p = m + 1 := ⟨c2p - 1, (Nat.sub_add_cancel hc2p).symm⟩
  have hfact : p.factorial * p.factorial * Nat.choose (2 * p) p = (2 * p).factorial :=
    Nat.two_mul p ▸ bag_split_factorial_mul_choose p p
  simp only [Nat.add_sub_cancel, collectionTermCard_succ]; rw [← hfact]; ring

/-- Repaired collection-splitting identity for the equal-parts case (`p = q`, `0 < p`): when one
block of size `2 * p` is cut into two blocks of size `p`, so that
`C'.count (2 * p) = C.count (2 * p) - 1` and `C'.count p = C.count p + 2`, the collection
search-space cardinality satisfies
`C.searchCard * ((#C(p) + 1) * (#C(p) + 2)) = C'.searchCard * (\binom{2p}{p} * #C(2p))`. -/
theorem collectionSearchCard_split_eq_mul {C C' : Collection V₁ V₂} {p : ℕ}
    (hp_pos : 0 < p) (hc2p : 1 ≤ C.count (2 * p))
    (hp : C'.count p = C.count p + 2) (h2p : C'.count (2 * p) = C.count (2 * p) - 1)
    (hother : ∀ k, k ≠ p → k ≠ 2 * p → C'.count k = C.count k) :
    C.searchCard * ((C.count p + 1) * (C.count p + 2)) =
      C'.searchCard * (Nat.choose (2 * p) p * C.count (2 * p)) := by
  let S : Finset ℕ := C.support ∪ C'.support ∪ {p, 2 * p}
  have hsubC : C.support ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hsubC' : C'.support ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hpS : p ∈ S := Finset.mem_union_right _ (by simp)
  have h2p_erase : 2 * p ∈ S.erase p :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_union_right _ (by simp)⟩
  rw [C.searchCard_eq_prod_of_subset hsubC, C'.searchCard_eq_prod_of_subset hsubC']
  simp only [← collectionTermCard_def]
  rw [← Finset.mul_prod_erase S (fun n ↦ collectionTermCard n (C.count n)) hpS,
    ← Finset.mul_prod_erase (S.erase p) (fun n ↦ collectionTermCard n (C.count n)) h2p_erase,
    ← Finset.mul_prod_erase S (fun n ↦ collectionTermCard n (C'.count n)) hpS,
    ← Finset.mul_prod_erase (S.erase p) (fun n ↦ collectionTermCard n (C'.count n)) h2p_erase]
  have hrest : (∏ n ∈ (S.erase p).erase (2 * p), collectionTermCard n (C'.count n)) =
      ∏ n ∈ (S.erase p).erase (2 * p), collectionTermCard n (C.count n) :=
    Finset.prod_congr rfl fun k hk ↦ by
      simp only [Finset.mem_erase] at hk
      exact congrArg (collectionTermCard k) (hother k hk.2.1 hk.1)
  rw [hrest, hp, h2p]
  have hlocal := collectionTermCard_split_eq_two_mul p (C.count p) (C.count (2 * p)) hc2p
  set R := ∏ n ∈ (S.erase p).erase (2 * p), collectionTermCard n (C.count n)
  calc _ = (collectionTermCard p (C.count p) * collectionTermCard (2 * p) (C.count (2 * p)) *
        ((C.count p + 1) * (C.count p + 2))) * R := by ring
    _ = _ := by rw [hlocal]; ring

/-- Exact rational ratio for equal-parts collection splitting (`p = q`, `0 < p`). -/
theorem collectionSearchCard_split_eq_div_rat {C C' : Collection V₁ V₂} {p : ℕ}
    (hp_pos : 0 < p) (hc2p : 1 ≤ C.count (2 * p))
    (hp : C'.count p = C.count p + 2) (h2p : C'.count (2 * p) = C.count (2 * p) - 1)
    (hother : ∀ k, k ≠ p → k ≠ 2 * p → C'.count k = C.count k) :
    (C.searchCard : ℚ) / (C'.searchCard : ℚ) =
      ((Nat.choose (2 * p) p : ℚ) * (C.count (2 * p) : ℚ)) /
        (((C.count p : ℚ) + 1) * ((C.count p : ℚ) + 2)) := by
  have hpos' : (C'.searchCard : ℚ) ≠ 0 := by exact_mod_cast (Collection.searchCard_pos C').ne'
  have hdenom : (((C.count p : ℚ) + 1) * ((C.count p : ℚ) + 2)) ≠ 0 := by positivity
  rw [div_eq_div_iff hpos' hdenom, mul_comm _ (C'.searchCard : ℚ)]
  exact_mod_cast collectionSearchCard_split_eq_mul hp_pos hc2p hp h2p hother

/-- Search-space reduction criterion (Section 4.2, line 824): the ratio
`N(\mathbb{B}, \mathbb{C}) / N_\equiv(T_1)` is strictly less than `1` (corresponding to a negative
log-ratio `r(\mathbb{B}, \mathbb{C}) < 0`) if and only if
`searchSpaceCard bags collections < nbIsom`. -/
theorem searchSpaceRatio_lt_one_iff (bags : List (Bag V₁ V₂))
    (collections : List (Collection V₁ V₂)) {nbIsom : ℕ} (hnb : 0 < nbIsom) :
    (searchSpaceCard bags collections : ℚ) / (nbIsom : ℚ) < 1 ↔
      searchSpaceCard bags collections < nbIsom := by
  have hnb_rat : (0 : ℚ) < (nbIsom : ℚ) := by exact_mod_cast hnb
  rw [div_lt_one hnb_rat]; exact_mod_cast Iff.rfl

end SearchSpaceCard

/-! ### 7. Collection-Splitting Equal-Parts Counterexample (`article.tex:817`) -/

/-- Counterexample refuting the unguarded equal-parts collection-splitting ratio in
`article.tex:817`: at `p = q = 1`, splitting the single size-`2` block `{0, 1}` in
`C : Collection (Fin 2) (Fin 2)` into `{0}` and `{1}` in `C' : Collection (Fin 2) (Fin 2)`
gives `#C(2) = 1`, `#C'(1) = #C(1) + 2 = 2`, `#C'(2) = #C(2) - 1 = 0`, and true ratio
`C.searchCard / C'.searchCard = 2 / 2 = 1`, whereas the literal `article.tex:817` formula
`\binom{2}{1} * #C(2) / ((#C(1) + 1)(#C(1) + 1))` evaluates to `2 ≠ 1` and the repaired `p = q`
formula `\binom{2}{1} * #C(2) / ((#C(1) + 1)(#C(1) + 2))` evaluates to `1`. -/
theorem erratum_L817_collection_split_counterexample :
    ∃ C C' : Collection (Fin 2) (Fin 2),
      (C.level 2).left = {Finset.univ} ∧ (C.level 2).right = {Finset.univ} ∧
      (C'.level 1).left = {{0}, {1}} ∧ (C'.level 1).right = {{0}, {1}} ∧
      C.WellLabeled (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ()) ∧
      C'.WellLabeled (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ()) ∧
      IsNodePartition Finset.univ (C.level 2).left ∧
      IsNodePartition Finset.univ (C'.level 1).left ∧
      C.count 2 = 1 ∧ (∀ k, k ≠ 2 → C.count k = 0) ∧
      C'.count 1 = C.count 1 + 2 ∧ C'.count 2 = C.count 2 - 1 ∧
      (∀ k, k ≠ 1 → k ≠ 2 → C'.count k = C.count k) ∧
      (C.searchCard : ℚ) / (C'.searchCard : ℚ) = 1 ∧
      ((Nat.choose (1 + 1) 1 : ℚ) * (C.count 2 : ℚ)) /
          (((C.count 1 : ℚ) + 1) * ((C.count 1 : ℚ) + 1)) = 2 ∧
      ((Nat.choose (1 + 1) 1 : ℚ) * (C.count 2 : ℚ)) /
          (((C.count 1 : ℚ) + 1) * ((C.count 1 : ℚ) + 1)) ≠
        (C.searchCard : ℚ) / (C'.searchCard : ℚ) ∧
      ((Nat.choose (2 * 1) 1 : ℚ) * (C.count (2 * 1) : ℚ)) /
          (((C.count 1 : ℚ) + 1) * ((C.count 1 : ℚ) + 2)) =
        (C.searchCard : ℚ) / (C'.searchCard : ℚ) := by
  let L2 : CollectionLevel (Fin 2) (Fin 2) 2 :=
    ⟨{Finset.univ}, {Finset.univ}, rfl, fun P hP ↦ by rw [Finset.mem_singleton.mp hP]; decide,
      fun Q hQ ↦ by rw [Finset.mem_singleton.mp hQ]; decide⟩
  let L1 : CollectionLevel (Fin 2) (Fin 2) 1 :=
    ⟨{{0}, {1}}, {{0}, {1}}, rfl,
      fun P hP ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hP
                    rcases hP with rfl | rfl <;> decide,
      fun Q hQ ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
                    rcases hQ with rfl | rfl <;> decide⟩
  let C : Collection (Fin 2) (Fin 2) :=
    ⟨{2}, fun n ↦ if hn : n = 2 then hn ▸ L2 else CollectionLevel.empty n,
      fun n hn ↦ by simp [show n ≠ 2 by simpa using hn]⟩
  let C' : Collection (Fin 2) (Fin 2) :=
    ⟨{1}, fun n ↦ if hn : n = 1 then hn ▸ L1 else CollectionLevel.empty n,
      fun n hn ↦ by simp [show n ≠ 1 by simpa using hn]⟩
  have hC2 : C.level 2 = L2 := by simp [C]
  have hC'1 : C'.level 1 = L1 := by simp [C']
  have hc2 : C.count 2 = 1 := by rw [Collection.count_def, hC2, CollectionLevel.count_def]; decide
  have hc_ne : ∀ k, k ≠ 2 → C.count k = 0 := fun k hk ↦ by
    rw [Collection.count_def, show C.level k = CollectionLevel.empty k by simp [C, hk],
      CollectionLevel.empty_count]
  have hc1 : C.count 1 = 0 := hc_ne 1 (by decide)
  have hc'1 : C'.count 1 = 2 := by
    rw [Collection.count_def, hC'1, CollectionLevel.count_def]; decide
  have hc'_ne : ∀ k, k ≠ 1 → C'.count k = 0 := fun k hk ↦ by
    rw [Collection.count_def, show C'.level k = CollectionLevel.empty k by simp [C', hk],
      CollectionLevel.empty_count]
  have hratio : (C.searchCard : ℚ) / (C'.searchCard : ℚ) = 1 := by
    have h1 : C.searchCard = 2 := by rw [Collection.searchCard_def]; simp [C, hc2]
    have h2 : C'.searchCard = 2 := by rw [Collection.searchCard_def]; simp [C', hc'1]
    rw [h1, h2]; norm_num
  have hlit : ((Nat.choose (1 + 1) 1 : ℚ) * (C.count 2 : ℚ)) /
      (((C.count 1 : ℚ) + 1) * ((C.count 1 : ℚ) + 1)) = 2 := by rw [hc2, hc1]; norm_num [Nat.choose]
  have hWL_unit : ∀ {k} (L : CollectionLevel (Fin 2) (Fin 2) k),
      L.WellLabeled (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ()) := fun L ↦ by
    rw [CollectionLevel.wellLabeled_def]
    exact ⟨fun _ _ ↦ ⟨(), fun _ _ ↦ rfl⟩, fun _ _ ↦ ⟨(), fun _ _ ↦ rfl⟩⟩
  refine ⟨C, C', by rw [hC2], by rw [hC2], by rw [hC'1], by rw [hC'1],
    (Collection.wellLabeled_def _ _ C).mpr fun k ↦ hWL_unit _,
    (Collection.wellLabeled_def _ _ C').mpr fun k ↦ hWL_unit _, ?_, ?_,
    hc2, hc_ne, by rw [hc'1, hc1], by rw [hc'_ne 2 (by decide), hc2],
    fun k hk1 hk2 ↦ by rw [hc'_ne k hk1, hc_ne k hk2], hratio, hlit,
    by rw [hlit, hratio]; norm_num, ?_⟩
  · rw [hC2, isNodePartition_def]
    exact ⟨fun A hA ↦ by rw [Finset.mem_singleton.mp hA]; exact Finset.univ_nonempty,
      by simp [L2], by decide⟩
  · rw [hC'1, isNodePartition_def]
    refine ⟨fun A hA ↦ ?_, fun A hA B hB _ ↦ ?_, by decide⟩
    · simp only [L1, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> exact Finset.singleton_nonempty _
    · simp only [L1, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp_all [Finset.disjoint_left]
  · rw [hratio, hc1, show C.count (2 * 1) = 1 by simpa using hc2]; norm_num [Nat.choose]

end Papers.arxiv_2105_05685

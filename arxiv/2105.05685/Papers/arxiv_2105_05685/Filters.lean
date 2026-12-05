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

public import Papers.arxiv_2105_05685.StateInv
import Mathlib.Tactic

/-!
# Topological Preprocessing Filters and Key-Based Bag Refinement

This module formalizes initialization, generic key-based bag refinement, and the three topological
preprocessing filters (depth, parents-and-children signature, and AHU equivalence class) for
Section 3.4 of Florian Ingels and Romain Azaïs, *"Isomorphic unordered labeled trees up to
substitution ciphering"* (`arXiv:2105.05685v1`), building on `StateInv` under standard Lean axioms:

1. **Depth slices (`ss:preprocessing`, `article.tex:742`)**: `depthSlice_image_eq`,
   `depthSlice_card_eq`, `depthSliceBag`, and the depth-0 singleton `depthRootBag` with
   `depthRootBag_apply_eq`.
2. **Parents-and-children signature slices (`article.tex:746–749`)**: `parentSlice`,
   `parentChildrenSigSlice`, `parentChildrenSigSlice_eq_biUnion_parentSlice`,
   `parentChildrenSigSlice_image_eq`, `parentChildrenSigSlice_card_eq`, and `parentChildrenSigBag`.
3. **AHU equivalence-class slices (`article.tex:753–756`)**: `ahuClassSlice`,
   `ahuClassSlice_image_eq`, `ahuClassSlice_card_eq`, and `ahuClassBag`.
4. **Initialization and key refinement (`article.tex:736, 742–756`)**: `initAlgoBag`,
   `initAlgoState` (preserving `AlgoStructInv`, `AlgoUniversalConsistent`, and `AlgoExecInv`),
   `keySliceBag`, `refineBagByKey`, partition/consistency soundness
   (`refineBagByKey_consistentWith`), and refutation
   (`not_consistentWith_of_refineBagByKey_eq_none`).
5. **Operational topological filters**: `refineBagsByKey`, `applyDepthFilter`,
   `applyParentSigFilter`, and `applyAHUFilter`, with invariant/consistency preservation, failure
   refutation (`not_cipherIso_of_*_eq_none`), and `depthRootBag_mem_applyDepthFilter_init`.

## Main declarations

- `Papers.arxiv_2105_05685.depthSliceBag`, `Papers.arxiv_2105_05685.depthRootBag`
- `Papers.arxiv_2105_05685.parentSlice`, `Papers.arxiv_2105_05685.parentChildrenSigSlice`,
  `Papers.arxiv_2105_05685.parentChildrenSigBag`
- `Papers.arxiv_2105_05685.ahuClassSlice`, `Papers.arxiv_2105_05685.ahuClassBag`
- `Papers.arxiv_2105_05685.initAlgoBag`, `Papers.arxiv_2105_05685.initAlgoState`,
  `Papers.arxiv_2105_05685.keySliceBag`, `Papers.arxiv_2105_05685.refineBagByKey`
- `Papers.arxiv_2105_05685.refineBagsByKey`, `Papers.arxiv_2105_05685.applyDepthFilter`,
  `Papers.arxiv_2105_05685.applyParentSigFilter`, `Papers.arxiv_2105_05685.applyAHUFilter`,
  `Papers.arxiv_2105_05685.depthRootBag_mem_applyDepthFilter_init`

## Source correspondence

Corresponds to `article.tex`:
- Section 3.4 (`ss:preprocessing`, lines 735–757): initialization (`initAlgoState`), Depth filter
  (`applyDepthFilter`, `depthRootBag_mem_applyDepthFilter_init`), Parents-and-children signature
  filter (`applyParentSigFilter`), and AHU equivalence-class filter (`applyAHUFilter`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 1. Depth Filter Slices (`article.tex:742`) -/

section DepthFilter

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}

theorem depthSlice_image_eq (φ : TreeIsom T₁ T₂) (d : ℕ) :
    (T₁.depthSlice d).image φ = T₂.depthSlice d := by
  ext w; simp only [Finset.mem_image, RootedTree.mem_depthSlice_iff]
  refine ⟨fun ⟨u, hu, hφu⟩ ↦ by rw [← hφu, φ.map_nodeDepth, hu], fun hw ↦ ?_⟩
  exact ⟨φ.symm w, by rw [φ.symm.map_nodeDepth, hw], φ.apply_symm_apply w⟩

theorem depthSlice_card_eq (φ : TreeIsom T₁ T₂) (d : ℕ) :
    (T₁.depthSlice d).card = (T₂.depthSlice d).card := by
  rw [← depthSlice_image_eq φ d, Finset.card_image_of_injective _ (EquivLike.injective φ)]

/-- The bag `(T₁(d), T₂(d))` created by the depth filter at depth `d`. -/
noncomputable def depthSliceBag (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) (d : ℕ)
    (hne : (T₁.depthSlice d).Nonempty)
    (hcard : (T₁.depthSlice d).card = (T₂.depthSlice d).card) : Bag V₁ V₂ :=
  ⟨T₁.depthSlice d, T₂.depthSlice d, hne, hcard⟩

@[simp, grind =]
theorem depthSliceBag_left (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) (d : ℕ)
    (hne : (T₁.depthSlice d).Nonempty)
    (hcard : (T₁.depthSlice d).card = (T₂.depthSlice d).card) :
    (depthSliceBag T₁ T₂ d hne hcard).left = T₁.depthSlice d := by rw [depthSliceBag]

@[simp, grind =]
theorem depthSliceBag_right (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) (d : ℕ)
    (hne : (T₁.depthSlice d).Nonempty)
    (hcard : (T₁.depthSlice d).card = (T₂.depthSlice d).card) :
    (depthSliceBag T₁ T₂ d hne hcard).right = T₂.depthSlice d := by rw [depthSliceBag]

theorem depthSliceBag_consistentWith (φ : TreeIsom T₁ T₂) (d : ℕ)
    (hne : (T₁.depthSlice d).Nonempty)
    (hcard : (T₁.depthSlice d).card = (T₂.depthSlice d).card := depthSlice_card_eq φ d) :
    (depthSliceBag T₁ T₂ d hne hcard).ConsistentWith φ := by
  rw [Bag.consistentWith_def]; intro u hu
  rw [depthSliceBag_left, RootedTree.mem_depthSlice_iff] at hu
  rw [depthSliceBag_right, RootedTree.mem_depthSlice_iff, φ.map_nodeDepth, hu]

/-- The singleton depth-0 root bag `B₀ = ({T₁.root}, {T₂.root})` created by the depth filter. -/
def depthRootBag (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) : Bag V₁ V₂ :=
  ⟨{T₁.root}, {T₂.root}, Finset.singleton_nonempty T₁.root, by simp⟩

@[simp, grind =]
theorem depthRootBag_left (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) :
    (depthRootBag T₁ T₂).left = {T₁.root} := by rw [depthRootBag]

@[simp, grind =]
theorem depthRootBag_right (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) :
    (depthRootBag T₁ T₂).right = {T₂.root} := by rw [depthRootBag]

theorem depthRootBag_size (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) :
    (depthRootBag T₁ T₂).size = 1 := by
  rw [Bag.size_def, depthRootBag_left, Finset.card_singleton]

theorem depthRootBag_eq_depthSlice (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) :
    (depthRootBag T₁ T₂).left = T₁.depthSlice 0 ∧
      (depthRootBag T₁ T₂).right = T₂.depthSlice 0 := by
  rw [depthRootBag_left, depthRootBag_right, T₁.depthSlice_zero, T₂.depthSlice_zero]
  exact ⟨rfl, rfl⟩

theorem depthRootBag_consistentWith (φ : TreeIsom T₁ T₂) :
    (depthRootBag T₁ T₂).ConsistentWith φ := by
  rw [Bag.consistentWith_def]; intro u hu
  rw [depthRootBag_left, Finset.mem_singleton] at hu; subst hu
  rw [depthRootBag_right, Finset.mem_singleton]; exact φ.map_root

theorem depthRootBag_apply_eq {Φ : V₁ → V₂} (hC : (depthRootBag T₁ T₂).ConsistentWith Φ) :
    Φ T₁.root = T₂.root :=
  Bag.apply_eq_of_singleton_consistent
    (depthRootBag_left T₁ T₂) (depthRootBag_right T₁ T₂) hC

end DepthFilter

/-! ### 2. Parents and Children Signature Filter Slices (`article.tex:746–749`) -/

section ParentChildrenSigFilter

variable {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V]
  [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}

/-- The subset $S(v) = \{u \in S : \mathcal{P}(u) = v\}$ of nodes in `S` with parent `v`. -/
noncomputable def parentSlice (T : RootedTree V) (S : Finset V) (v : V) : Finset V :=
  S.filter fun u ↦ T.parent u = v

theorem parentSlice_def (T : RootedTree V) (S : Finset V) (v : V) :
    parentSlice T S v = S.filter fun u ↦ T.parent u = v := by rw [parentSlice]

@[simp, grind =]
theorem mem_parentSlice_iff (T : RootedTree V) {S : Finset V} {v u : V} :
    u ∈ parentSlice T S v ↔ u ∈ S ∧ T.parent u = v := by
  rw [parentSlice_def, Finset.mem_filter]

/-- Parent-children signature slice
$S(s) = \bigcup_{\sigma(v) = s} S(v) = \{u \in S : \sigma(\mathcal{P}(u)) = s\}$. -/
noncomputable def parentChildrenSigSlice (T : RootedTree V) (S : Finset V)
    (s : Multiset SimpleGraph.CanonTree) : Finset V :=
  S.filter fun u ↦ T.childrenSig (T.parent u) = s

theorem parentChildrenSigSlice_def (T : RootedTree V) (S : Finset V)
    (s : Multiset SimpleGraph.CanonTree) :
    parentChildrenSigSlice T S s = S.filter fun u ↦ T.childrenSig (T.parent u) = s := by
  rw [parentChildrenSigSlice]

@[simp, grind =]
theorem mem_parentChildrenSigSlice_iff (T : RootedTree V) {S : Finset V}
    {s : Multiset SimpleGraph.CanonTree} {u : V} :
    u ∈ parentChildrenSigSlice T S s ↔ u ∈ S ∧ T.childrenSig (T.parent u) = s := by
  rw [parentChildrenSigSlice_def, Finset.mem_filter]

theorem parentChildrenSigSlice_eq_biUnion_parentSlice (T : RootedTree V) (S : Finset V)
    (s : Multiset SimpleGraph.CanonTree) :
    parentChildrenSigSlice T S s =
      (Finset.univ.filter fun v : V ↦ T.childrenSig v = s).biUnion (parentSlice T S) := by
  ext u
  simp only [mem_parentChildrenSigSlice_iff, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_parentSlice_iff]
  exact ⟨fun ⟨hu, hs⟩ ↦ ⟨T.parent u, hs, hu, rfl⟩,
    fun ⟨_, hs, hu, hpar⟩ ↦ ⟨hu, hpar.symm ▸ hs⟩⟩

theorem parentChildrenSigSlice_image_eq (φ : TreeIsom T₁ T₂) {B : Bag V₁ V₂}
    (hB : B.ConsistentWith φ) (s : Multiset SimpleGraph.CanonTree) :
    (parentChildrenSigSlice T₁ B.left s).image φ = parentChildrenSigSlice T₂ B.right s := by
  ext w; simp only [Finset.mem_image, mem_parentChildrenSigSlice_iff]
  constructor
  · rintro ⟨u, ⟨hu, hs⟩, rfl⟩
    refine ⟨(Bag.consistentWith_def B φ).mp hB u hu, ?_⟩
    rw [← φ.map_parent u, childrenSig_map_treeIsom φ (T₁.parent u), hs]
  · rintro ⟨hw, hs⟩
    rcases Finset.mem_image.mp ((hB.image_eq φ.toEquiv.injective).symm ▸ hw) with ⟨u, hu, rfl⟩
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    rw [← childrenSig_map_treeIsom φ (T₁.parent u), φ.map_parent u, hs]

theorem parentChildrenSigSlice_card_eq (φ : TreeIsom T₁ T₂) {B : Bag V₁ V₂}
    (hB : B.ConsistentWith φ) (s : Multiset SimpleGraph.CanonTree) :
    (parentChildrenSigSlice T₁ B.left s).card =
      (parentChildrenSigSlice T₂ B.right s).card := by
  rw [← parentChildrenSigSlice_image_eq φ hB s,
    Finset.card_image_of_injective _ (EquivLike.injective φ)]

/-- The bag `(S₁(s), S₂(s))` created by the parents-and-children-signature filter. -/
noncomputable def parentChildrenSigBag (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) (B : Bag V₁ V₂)
    (s : Multiset SimpleGraph.CanonTree)
    (hne : (parentChildrenSigSlice T₁ B.left s).Nonempty)
    (hcard : (parentChildrenSigSlice T₁ B.left s).card =
      (parentChildrenSigSlice T₂ B.right s).card) : Bag V₁ V₂ :=
  ⟨parentChildrenSigSlice T₁ B.left s, parentChildrenSigSlice T₂ B.right s, hne, hcard⟩

@[simp, grind =]
theorem parentChildrenSigBag_left (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) (B : Bag V₁ V₂)
    (s : Multiset SimpleGraph.CanonTree) (hne : (parentChildrenSigSlice T₁ B.left s).Nonempty)
    (hcard : (parentChildrenSigSlice T₁ B.left s).card =
      (parentChildrenSigSlice T₂ B.right s).card) :
    (parentChildrenSigBag T₁ T₂ B s hne hcard).left = parentChildrenSigSlice T₁ B.left s := by
  rw [parentChildrenSigBag]

@[simp, grind =]
theorem parentChildrenSigBag_right (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) (B : Bag V₁ V₂)
    (s : Multiset SimpleGraph.CanonTree) (hne : (parentChildrenSigSlice T₁ B.left s).Nonempty)
    (hcard : (parentChildrenSigSlice T₁ B.left s).card =
      (parentChildrenSigSlice T₂ B.right s).card) :
    (parentChildrenSigBag T₁ T₂ B s hne hcard).right =
      parentChildrenSigSlice T₂ B.right s := by
  rw [parentChildrenSigBag]

theorem parentChildrenSigBag_consistentWith (φ : TreeIsom T₁ T₂) {B : Bag V₁ V₂}
    (hB : B.ConsistentWith φ) (s : Multiset SimpleGraph.CanonTree)
    (hne : (parentChildrenSigSlice T₁ B.left s).Nonempty)
    (hcard : (parentChildrenSigSlice T₁ B.left s).card =
      (parentChildrenSigSlice T₂ B.right s).card :=
        parentChildrenSigSlice_card_eq φ hB s) :
    (parentChildrenSigBag T₁ T₂ B s hne hcard).ConsistentWith φ := by
  rw [Bag.consistentWith_def]; intro u hu
  rw [parentChildrenSigBag_left, mem_parentChildrenSigSlice_iff] at hu
  rw [parentChildrenSigBag_right, mem_parentChildrenSigSlice_iff]
  exact ⟨(Bag.consistentWith_def B φ).mp hB u hu.1,
    by rw [← φ.map_parent u, childrenSig_map_treeIsom φ (T₁.parent u), hu.2]⟩

end ParentChildrenSigFilter

/-! ### 3. AHU Equivalence-Class Filter Slices (`article.tex:753–756`) -/

section AHUClassFilter

variable {V V₁ V₂ : Type*} [Fintype V] [DecidableEq V]
  [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}

/-- The AHU equivalence-class slice $S(c) = \{u \in S : [u] = c\}$. -/
noncomputable def ahuClassSlice (T : RootedTree V) (S : Finset V)
    (c : SimpleGraph.CanonTree) : Finset V :=
  S.filter fun u ↦ T.ahuClass u = c

theorem ahuClassSlice_def (T : RootedTree V) (S : Finset V) (c : SimpleGraph.CanonTree) :
    ahuClassSlice T S c = S.filter fun u ↦ T.ahuClass u = c := by rw [ahuClassSlice]

@[simp, grind =]
theorem mem_ahuClassSlice_iff (T : RootedTree V) {S : Finset V}
    {c : SimpleGraph.CanonTree} {u : V} :
    u ∈ ahuClassSlice T S c ↔ u ∈ S ∧ T.ahuClass u = c := by
  rw [ahuClassSlice_def, Finset.mem_filter]

theorem ahuClassSlice_image_eq (φ : TreeIsom T₁ T₂) {B : Bag V₁ V₂}
    (hB : B.ConsistentWith φ) (c : SimpleGraph.CanonTree) :
    (ahuClassSlice T₁ B.left c).image φ = ahuClassSlice T₂ B.right c := by
  ext w; simp only [Finset.mem_image, mem_ahuClassSlice_iff]
  constructor
  · rintro ⟨u, ⟨hu, hc⟩, rfl⟩
    exact ⟨(Bag.consistentWith_def B φ).mp hB u hu, (ahuClass_map_treeIsom φ u).trans hc⟩
  · rintro ⟨hw, hc⟩
    rcases Finset.mem_image.mp ((hB.image_eq φ.toEquiv.injective).symm ▸ hw) with ⟨u, hu, rfl⟩
    exact ⟨u, ⟨hu, (ahuClass_map_treeIsom φ u).symm.trans hc⟩, rfl⟩

theorem ahuClassSlice_card_eq (φ : TreeIsom T₁ T₂) {B : Bag V₁ V₂}
    (hB : B.ConsistentWith φ) (c : SimpleGraph.CanonTree) :
    (ahuClassSlice T₁ B.left c).card = (ahuClassSlice T₂ B.right c).card := by
  rw [← ahuClassSlice_image_eq φ hB c, Finset.card_image_of_injective _ (EquivLike.injective φ)]

/-- The bag `(S₁(c), S₂(c))` created by the equivalence-class filter for AHU class `c`. -/
noncomputable def ahuClassBag (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) (B : Bag V₁ V₂)
    (c : SimpleGraph.CanonTree) (hne : (ahuClassSlice T₁ B.left c).Nonempty)
    (hcard : (ahuClassSlice T₁ B.left c).card = (ahuClassSlice T₂ B.right c).card) :
    Bag V₁ V₂ :=
  ⟨ahuClassSlice T₁ B.left c, ahuClassSlice T₂ B.right c, hne, hcard⟩

@[simp, grind =]
theorem ahuClassBag_left (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) (B : Bag V₁ V₂)
    (c : SimpleGraph.CanonTree) (hne : (ahuClassSlice T₁ B.left c).Nonempty)
    (hcard : (ahuClassSlice T₁ B.left c).card = (ahuClassSlice T₂ B.right c).card) :
    (ahuClassBag T₁ T₂ B c hne hcard).left = ahuClassSlice T₁ B.left c := by rw [ahuClassBag]

@[simp, grind =]
theorem ahuClassBag_right (T₁ : RootedTree V₁) (T₂ : RootedTree V₂) (B : Bag V₁ V₂)
    (c : SimpleGraph.CanonTree) (hne : (ahuClassSlice T₁ B.left c).Nonempty)
    (hcard : (ahuClassSlice T₁ B.left c).card = (ahuClassSlice T₂ B.right c).card) :
    (ahuClassBag T₁ T₂ B c hne hcard).right = ahuClassSlice T₂ B.right c := by rw [ahuClassBag]

theorem ahuClassBag_consistentWith (φ : TreeIsom T₁ T₂) {B : Bag V₁ V₂}
    (hB : B.ConsistentWith φ) (c : SimpleGraph.CanonTree)
    (hne : (ahuClassSlice T₁ B.left c).Nonempty)
    (hcard : (ahuClassSlice T₁ B.left c).card = (ahuClassSlice T₂ B.right c).card :=
      ahuClassSlice_card_eq φ hB c) :
    (ahuClassBag T₁ T₂ B c hne hcard).ConsistentWith φ := by
  rw [Bag.consistentWith_def]; intro u hu
  rw [ahuClassBag_left, mem_ahuClassSlice_iff] at hu
  rw [ahuClassBag_right, mem_ahuClassSlice_iff]
  exact ⟨(Bag.consistentWith_def B φ).mp hB u hu.1, (ahuClass_map_treeIsom φ u).trans hu.2⟩

end AHUClassFilter

/-! ### 4. Initialization and Key-Based Bag Refinement (`article.tex:736–756`) -/

section InitAndKeyRefine

/-- Initial bag `(Finset.univ, Finset.univ)` pairing all vertices of `V₁` and `V₂`. -/
def initAlgoBag {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    (hcard : Fintype.card V₁ = Fintype.card V₂) : Bag V₁ V₂ :=
  ⟨Finset.univ, Finset.univ, Finset.univ_nonempty, by simpa [Finset.card_univ] using hcard⟩

@[simp, grind =]
theorem initAlgoBag_left {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    (hcard : Fintype.card V₁ = Fintype.card V₂) : (initAlgoBag hcard).left = Finset.univ := by
  rw [initAlgoBag]

@[simp, grind =]
theorem initAlgoBag_right {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    (hcard : Fintype.card V₁ = Fintype.card V₂) : (initAlgoBag hcard).right = Finset.univ := by
  rw [initAlgoBag]

/-- Initial algorithm state with empty partial bijections, `[initAlgoBag hcard]`, and `[]`. -/
def initAlgoState {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    (hcard : Fintype.card V₁ = Fintype.card V₂) : AlgoState V₁ V₂ α₁ α₂ :=
  ⟨PartialBij.empty, PartialBij.empty, [initAlgoBag hcard], []⟩

@[simp, grind =]
theorem initAlgoState_nodeBij {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    (initAlgoState (α₁ := α₁) (α₂ := α₂) hcard).nodeBij = PartialBij.empty := by
  rw [initAlgoState]

@[simp, grind =]
theorem initAlgoState_labelBij {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    (initAlgoState (α₁ := α₁) (α₂ := α₂) hcard).labelBij = PartialBij.empty := by
  rw [initAlgoState]

@[simp, grind =]
theorem initAlgoState_bags {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    (initAlgoState (α₁ := α₁) (α₂ := α₂) hcard).bags = [initAlgoBag hcard] := by
  rw [initAlgoState]

@[simp, grind =]
theorem initAlgoState_collections {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    (initAlgoState (α₁ := α₁) (α₂ := α₂) hcard).collections = [] := by
  rw [initAlgoState]

theorem initAlgoState_structInv {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂) [Nonempty V₁]
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    AlgoStructInv T₁ T₂ (initAlgoState hcard) := by
  rw [algoStructInv_def]
  refine ⟨by simp [PartialBij.empty_dom], by simp [PartialBij.empty_img],
    by simp, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
  · simp [AlgoState.leftBlocks_def, Finset.sdiff_empty]
  · simp [AlgoState.rightBlocks_def, Finset.sdiff_empty]

theorem initAlgoState_consistent {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂) (φ : TreeCiphering T₁ T₂)
    [Nonempty V₁] (hcard : Fintype.card V₁ = Fintype.card V₂) :
    AlgoConsistent T₁ T₂ φ (initAlgoState hcard) := by
  rw [algoConsistent_def]
  refine ⟨by simp [PartialBij.empty_extendsBy], by simp, fun B hB ↦ ?_, by simp⟩
  rw [initAlgoState_bags, List.mem_singleton] at hB; subst hB
  rw [Bag.consistentWith_def]; intro _ _; simp

theorem initAlgoState_universalConsistent {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂) [Nonempty V₁]
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    AlgoUniversalConsistent T₁ T₂ (initAlgoState hcard) := by
  rw [algoUniversalConsistent_def]
  exact ⟨initAlgoState_structInv T₁ T₂ hcard, fun φ ↦ initAlgoState_consistent T₁ T₂ φ hcard⟩

theorem initAlgoState_execInv {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂) [Nonempty V₁]
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    AlgoExecInv T₁ T₂ (initAlgoState hcard) := by
  rw [algoExecInv_def]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;>
    simp [initAlgoState_nodeBij, PartialBij.empty_dom] at hu

/-- Sub-bag `(B.left.filter (k₁ · = k), B.right.filter (k₂ · = k))` for key `k`. -/
def keySliceBag {V₁ V₂ K : Type*} [DecidableEq K]
    (k₁ : V₁ → K) (k₂ : V₂ → K) (B : Bag V₁ V₂) (k : K)
    (hne : (B.left.filter (k₁ · = k)).Nonempty)
    (hcard : (B.left.filter (k₁ · = k)).card = (B.right.filter (k₂ · = k)).card) :
    Bag V₁ V₂ :=
  ⟨B.left.filter (k₁ · = k), B.right.filter (k₂ · = k), hne, hcard⟩

@[simp, grind =]
theorem keySliceBag_left {V₁ V₂ K : Type*} [DecidableEq K]
    (k₁ : V₁ → K) (k₂ : V₂ → K) (B : Bag V₁ V₂) (k : K)
    (hne : (B.left.filter (k₁ · = k)).Nonempty)
    (hcard : (B.left.filter (k₁ · = k)).card = (B.right.filter (k₂ · = k)).card) :
    (keySliceBag k₁ k₂ B k hne hcard).left = B.left.filter (k₁ · = k) := by rw [keySliceBag]

@[simp, grind =]
theorem keySliceBag_right {V₁ V₂ K : Type*} [DecidableEq K]
    (k₁ : V₁ → K) (k₂ : V₂ → K) (B : Bag V₁ V₂) (k : K)
    (hne : (B.left.filter (k₁ · = k)).Nonempty)
    (hcard : (B.left.filter (k₁ · = k)).card = (B.right.filter (k₂ · = k)).card) :
    (keySliceBag k₁ k₂ B k hne hcard).right = B.right.filter (k₂ · = k) := by rw [keySliceBag]

/-- Generic key-based bag splitter verifying `B.left.image k₁ = B.right.image k₂` and fiber
cardinality equality, returning the partitioned sub-bags or `none`. -/
noncomputable def refineBagByKey {V₁ V₂ K : Type*} [DecidableEq K]
    (k₁ : V₁ → K) (k₂ : V₂ → K) (B : Bag V₁ V₂) : Option (List (Bag V₁ V₂)) :=
  if _hkeys : B.left.image k₁ = B.right.image k₂ then
    if hcards : ∀ k ∈ B.left.image k₁,
        (B.left.filter (k₁ · = k)).card = (B.right.filter (k₂ · = k)).card then
      some <| (B.left.image k₁).attach.toList.map fun k ↦
        keySliceBag k₁ k₂ B k.1
          (let ⟨u, hu, hku⟩ := Finset.mem_image.mp k.2
           ⟨u, Finset.mem_filter.mpr ⟨hu, hku⟩⟩)
          (hcards k.1 k.2)
    else none
  else none

section RefineBagByKey

variable {V₁ V₂ K : Type*} [DecidableEq K]

theorem refineBagByKey_eq_none_iff (k₁ : V₁ → K) (k₂ : V₂ → K) (B : Bag V₁ V₂) :
    refineBagByKey k₁ k₂ B = none ↔
      B.left.image k₁ ≠ B.right.image k₂ ∨
        ∃ k ∈ B.left.image k₁,
          (B.left.filter (k₁ · = k)).card ≠ (B.right.filter (k₂ · = k)).card := by
  rw [refineBagByKey]
  split_ifs with hkeys hcards
  · simp only [false_iff, not_or, not_exists, not_and, not_not]
    exact ⟨hkeys, hcards⟩
  · simp only [true_iff]
    push Not at hcards; exact Or.inr hcards
  · simp [hkeys]

private theorem refineBagByKey_hkeys_hcards {k₁ : V₁ → K} {k₂ : V₂ → K} {B : Bag V₁ V₂}
    {bs : List (Bag V₁ V₂)} (hbs : refineBagByKey k₁ k₂ B = some bs) :
    B.left.image k₁ = B.right.image k₂ ∧
      ∀ k ∈ B.left.image k₁,
        (B.left.filter (k₁ · = k)).card = (B.right.filter (k₂ · = k)).card := by
  have hne : refineBagByKey k₁ k₂ B ≠ none := by simp [hbs]
  rw [ne_eq, refineBagByKey_eq_none_iff] at hne
  push Not at hne
  exact hne

theorem refineBagByKey_mem_iff {k₁ : V₁ → K} {k₂ : V₂ → K} {B : Bag V₁ V₂}
    {bs : List (Bag V₁ V₂)} (hbs : refineBagByKey k₁ k₂ B = some bs) :
    bs.Nodup ∧ ∀ B' : Bag V₁ V₂, B' ∈ bs ↔
      ∃ k ∈ B.left.image k₁,
        B'.left = B.left.filter (k₁ · = k) ∧ B'.right = B.right.filter (k₂ · = k) := by
  rw [refineBagByKey] at hbs
  split_ifs at hbs with hkeys hcards
  cases hbs
  refine ⟨(Finset.nodup_toList _).map ?_, fun B' ↦ ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
    dsimp only at heq
    have hL : B.left.filter (k₁ · = a) = B.left.filter (k₁ · = b) := by
      simpa [keySliceBag_left] using congrArg Bag.left heq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    have hu_mem : u ∈ B.left.filter (k₁ · = b) := hL ▸ Finset.mem_filter.mpr ⟨hu, rfl⟩
    exact Subtype.ext (Finset.mem_filter.mp hu_mem).2
  · simp only [List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ ⟨k, hk, keySliceBag_left .., keySliceBag_right ..⟩,
      fun ⟨k, hk, hL, hR⟩ ↦ ⟨k, hk, Bag.ext (by simp [hL]) (by simp [hR])⟩⟩

theorem refineBagByKey_subset {k₁ : V₁ → K} {k₂ : V₂ → K} {B : Bag V₁ V₂}
    {bs : List (Bag V₁ V₂)} (hbs : refineBagByKey k₁ k₂ B = some bs)
    {B' : Bag V₁ V₂} (hB' : B' ∈ bs) : B'.left ⊆ B.left ∧ B'.right ⊆ B.right := by
  obtain ⟨k, _, hL, hR⟩ := ((refineBagByKey_mem_iff hbs).2 B').mp hB'
  rw [hL, hR]; exact ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩

theorem refineBagByKey_pairwise_left {k₁ : V₁ → K} {k₂ : V₂ → K} {B : Bag V₁ V₂}
    {bs : List (Bag V₁ V₂)} (hbs : refineBagByKey k₁ k₂ B = some bs) :
    bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) := by
  rw [refineBagByKey] at hbs; split_ifs at hbs; cases hbs
  refine pairwise_map_of_nodup _ _ (Finset.nodup_toList _) fun x _ y _ hxy ↦ ?_
  rw [keySliceBag_left, keySliceBag_left, Finset.disjoint_left]
  intro u hu₁ hu₂; rw [Finset.mem_filter] at hu₁ hu₂
  exact hxy (Subtype.ext (hu₁.2.symm.trans hu₂.2))

theorem refineBagByKey_pairwise_right {k₁ : V₁ → K} {k₂ : V₂ → K} {B : Bag V₁ V₂}
    {bs : List (Bag V₁ V₂)} (hbs : refineBagByKey k₁ k₂ B = some bs) :
    bs.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) := by
  rw [refineBagByKey] at hbs; split_ifs at hbs; cases hbs
  refine pairwise_map_of_nodup _ _ (Finset.nodup_toList _) fun x _ y _ hxy ↦ ?_
  rw [keySliceBag_right, keySliceBag_right, Finset.disjoint_left]
  intro v hv₁ hv₂; rw [Finset.mem_filter] at hv₁ hv₂
  exact hxy (Subtype.ext (hv₁.2.symm.trans hv₂.2))

theorem refineBagByKey_biUnion_left [DecidableEq V₁] {k₁ : V₁ → K} {k₂ : V₂ → K}
    {B : Bag V₁ V₂} {bs : List (Bag V₁ V₂)} (hbs : refineBagByKey k₁ k₂ B = some bs) :
    (bs.map Bag.left).toFinset.biUnion id = B.left := by
  obtain ⟨_, hcards⟩ := refineBagByKey_hkeys_hcards hbs
  ext u
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq]
  refine ⟨fun ⟨_, ⟨B', hB', rfl⟩, hu⟩ ↦ (refineBagByKey_subset hbs hB').1 hu, fun hu ↦ ?_⟩
  have hk : k₁ u ∈ B.left.image k₁ := Finset.mem_image_of_mem k₁ hu
  have hne : (B.left.filter (k₁ · = k₁ u)).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  let B' : Bag V₁ V₂ := keySliceBag k₁ k₂ B (k₁ u) hne (hcards (k₁ u) hk)
  have hB' : B' ∈ bs := ((refineBagByKey_mem_iff hbs).2 B').mpr
    ⟨k₁ u, hk, keySliceBag_left .., keySliceBag_right ..⟩
  refine ⟨B'.left, ⟨B', hB', rfl⟩, ?_⟩
  dsimp [B']; rw [keySliceBag_left]; exact Finset.mem_filter.mpr ⟨hu, rfl⟩

theorem refineBagByKey_biUnion_right [DecidableEq V₂] {k₁ : V₁ → K} {k₂ : V₂ → K}
    {B : Bag V₁ V₂} {bs : List (Bag V₁ V₂)} (hbs : refineBagByKey k₁ k₂ B = some bs) :
    (bs.map Bag.right).toFinset.biUnion id = B.right := by
  obtain ⟨hkeys, hcards⟩ := refineBagByKey_hkeys_hcards hbs
  ext v
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq]
  refine ⟨fun ⟨_, ⟨B', hB', rfl⟩, hv⟩ ↦ (refineBagByKey_subset hbs hB').2 hv, fun hv ↦ ?_⟩
  have hk : k₂ v ∈ B.left.image k₁ := hkeys ▸ Finset.mem_image_of_mem k₂ hv
  obtain ⟨u, hu, hku⟩ := Finset.mem_image.mp hk
  have hne : (B.left.filter (k₁ · = k₂ v)).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, hku⟩⟩
  let B' : Bag V₁ V₂ := keySliceBag k₁ k₂ B (k₂ v) hne (hcards (k₂ v) hk)
  have hB' : B' ∈ bs := ((refineBagByKey_mem_iff hbs).2 B').mpr
    ⟨k₂ v, hk, keySliceBag_left .., keySliceBag_right ..⟩
  refine ⟨B'.right, ⟨B', hB', rfl⟩, ?_⟩
  dsimp [B']; rw [keySliceBag_right]; exact Finset.mem_filter.mpr ⟨hv, rfl⟩

private theorem consistentWith_of_mem_refineBagByKey {k₁ : V₁ → K} {k₂ : V₂ → K} {B : Bag V₁ V₂}
    {bs : List (Bag V₁ V₂)} (hbs : refineBagByKey k₁ k₂ B = some bs)
    {Φ : V₁ → V₂} (hB : B.ConsistentWith Φ) (hk : ∀ u ∈ B.left, k₁ u = k₂ (Φ u))
    {B' : Bag V₁ V₂} (hB' : B' ∈ bs) : B'.ConsistentWith Φ := by
  obtain ⟨k, _, hL, hR⟩ := ((refineBagByKey_mem_iff hbs).2 B').mp hB'
  rw [Bag.consistentWith_def]; intro u hu
  rw [hL, Finset.mem_filter] at hu
  rw [hR, Finset.mem_filter]
  exact ⟨(Bag.consistentWith_def B Φ).mp hB u hu.1, (hk u hu.1).symm.trans hu.2⟩

theorem refineBagByKey_consistentWith {k₁ : V₁ → K} {k₂ : V₂ → K} {B : Bag V₁ V₂}
    {Φ : V₁ → V₂} (hB : B.ConsistentWith Φ) (hΦ : Function.Injective Φ)
    (hk : ∀ u ∈ B.left, k₁ u = k₂ (Φ u)) :
    ∃ bs, refineBagByKey k₁ k₂ B = some bs ∧ ∀ B' ∈ bs, B'.ConsistentWith Φ := by
  classical
  have himg : B.left.image Φ = B.right := hB.image_eq hΦ
  have hkeys : B.left.image k₁ = B.right.image k₂ := by
    rw [← himg, Finset.image_image]
    exact Finset.image_congr fun u hu ↦ hk u hu
  have hcards : ∀ k ∈ B.left.image k₁,
      (B.left.filter (k₁ · = k)).card = (B.right.filter (k₂ · = k)).card := by
    intro k _
    have hfilt : (B.left.filter (k₁ · = k)).image Φ = B.right.filter (k₂ · = k) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, ⟨hu, hku⟩, rfl⟩
        exact ⟨(Bag.consistentWith_def B Φ).mp hB u hu, (hk u hu).symm.trans hku⟩
      · rintro ⟨hv, hkv⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hv)
        exact ⟨u, ⟨hu, (hk u hu).trans hkv⟩, rfl⟩
    rw [← hfilt, Finset.card_image_of_injective _ hΦ]
  have hne : refineBagByKey k₁ k₂ B ≠ none := by
    rw [ne_eq, refineBagByKey_eq_none_iff]
    push Not
    exact ⟨hkeys, hcards⟩
  cases hbs : refineBagByKey k₁ k₂ B with
  | none => exact absurd hbs hne
  | some bs => exact ⟨bs, rfl, fun B' hB' ↦ consistentWith_of_mem_refineBagByKey hbs hB hk hB'⟩

theorem not_consistentWith_of_refineBagByKey_eq_none {k₁ : V₁ → K} {k₂ : V₂ → K}
    {B : Bag V₁ V₂} {Φ : V₁ → V₂}
    (hnone : refineBagByKey k₁ k₂ B = none) (hΦ : Function.Injective Φ)
    (hk : ∀ u ∈ B.left, k₁ u = k₂ (Φ u)) : ¬B.ConsistentWith Φ := by
  intro hB
  obtain ⟨bs, hbs, _⟩ := refineBagByKey_consistentWith hB hΦ hk
  simp [hnone] at hbs

end RefineBagByKey

end InitAndKeyRefine

/-! ### 5. Operational Topological Preprocessing Filters (`article.tex:742–756`) -/

section TopologicalFilters

/-- Refine every bag in `st.bags` by a pair of key maps `(k₁, k₂)`, short-circuiting to `none`
if any bag fails the key-image or fiber-cardinality check. -/
noncomputable def refineBagsByKey {V₁ V₂ α₁ α₂ K : Type*} [DecidableEq K]
    (k₁ : V₁ → K) (k₂ : V₂ → K) (st : AlgoState V₁ V₂ α₁ α₂) :
    Option (AlgoState V₁ V₂ α₁ α₂) :=
  match flatMapOption (refineBagByKey k₁ k₂) st.bags with
  | some bs' => some ⟨st.nodeBij, st.labelBij, bs', st.collections⟩
  | none => none

section RefineBagsByKey

variable {V₁ V₂ α₁ α₂ K : Type*} [DecidableEq K]

theorem refineBagsByKey_eq_none_iff (k₁ : V₁ → K) (k₂ : V₂ → K)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    refineBagsByKey k₁ k₂ st = none ↔ ∃ B ∈ st.bags, refineBagByKey k₁ k₂ B = none := by
  rw [refineBagsByKey]
  cases h : flatMapOption (refineBagByKey k₁ k₂) st.bags with
  | none =>
    simp only [true_iff]
    exact (flatMapOption_eq_none_iff (refineBagByKey k₁ k₂) st.bags).mp h
  | some bs' =>
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro B hB hnone
    have hflatNone : flatMapOption (refineBagByKey k₁ k₂) st.bags = none :=
      (flatMapOption_eq_none_iff (refineBagByKey k₁ k₂) st.bags).mpr ⟨B, hB, hnone⟩
    simp [h] at hflatNone

theorem refineBagsByKey_eq_some_iff (k₁ : V₁ → K) (k₂ : V₂ → K)
    (st st' : AlgoState V₁ V₂ α₁ α₂) :
    refineBagsByKey k₁ k₂ st = some st' ↔
      ∃ bs', flatMapOption (refineBagByKey k₁ k₂) st.bags = some bs' ∧
        st' = ⟨st.nodeBij, st.labelBij, bs', st.collections⟩ := by
  rw [refineBagsByKey]
  cases h : flatMapOption (refineBagByKey k₁ k₂) st.bags with
  | none => simp
  | some bs' =>
    simp only [Option.some.injEq]
    exact ⟨fun heq ↦ ⟨bs', rfl, heq.symm⟩, fun ⟨_, hsome, heq⟩ ↦ by
      subst hsome; exact heq.symm⟩

theorem refineBagsByKey_nodeBij {k₁ : V₁ → K} {k₂ : V₂ → K}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : refineBagsByKey k₁ k₂ st = some st') :
    st'.nodeBij = st.nodeBij := by
  obtain ⟨_, _, rfl⟩ := (refineBagsByKey_eq_some_iff k₁ k₂ st st').mp h; rfl

theorem refineBagsByKey_labelBij {k₁ : V₁ → K} {k₂ : V₂ → K}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : refineBagsByKey k₁ k₂ st = some st') :
    st'.labelBij = st.labelBij := by
  obtain ⟨_, _, rfl⟩ := (refineBagsByKey_eq_some_iff k₁ k₂ st st').mp h; rfl

theorem refineBagsByKey_collections {k₁ : V₁ → K} {k₂ : V₂ → K}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : refineBagsByKey k₁ k₂ st = some st') :
    st'.collections = st.collections := by
  obtain ⟨_, _, rfl⟩ := (refineBagsByKey_eq_some_iff k₁ k₂ st st').mp h; rfl

theorem refineBagsByKey_mem_bags_iff {k₁ : V₁ → K} {k₂ : V₂ → K}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : refineBagsByKey k₁ k₂ st = some st')
    (B' : Bag V₁ V₂) :
    B' ∈ st'.bags ↔
      ∃ B ∈ st.bags, ∃ k ∈ B.left.image k₁,
        B'.left = B.left.filter (k₁ · = k) ∧ B'.right = B.right.filter (k₂ · = k) := by
  obtain ⟨bs', hflat, rfl⟩ := (refineBagsByKey_eq_some_iff k₁ k₂ st st').mp h
  obtain ⟨hall, hmem⟩ := flatMapOption_mem_iff (refineBagByKey k₁ k₂) hflat
  change B' ∈ bs' ↔ _
  rw [hmem B']
  constructor
  · rintro ⟨B, hB, bs, hbs, hB'⟩
    obtain ⟨k, hk, hL, hR⟩ := ((refineBagByKey_mem_iff hbs).2 B').mp hB'
    exact ⟨B, hB, k, hk, hL, hR⟩
  · rintro ⟨B, hB, k, hk, hL, hR⟩
    obtain ⟨bs, hbs⟩ := hall B hB
    exact ⟨B, hB, bs, hbs, ((refineBagByKey_mem_iff hbs).2 B').mpr ⟨k, hk, hL, hR⟩⟩

variable [DecidableEq V₁] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]

theorem refineBagsByKey_structInv [Fintype V₁] [Fintype V₂]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {k₁ : V₁ → K} {k₂ : V₂ → K} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hS : AlgoStructInv T₁ T₂ st) (href : refineBagsByKey k₁ k₂ st = some st') :
    AlgoStructInv T₁ T₂ st' := by
  obtain ⟨bs', hflat, rfl⟩ := (refineBagsByKey_eq_some_iff k₁ k₂ st st').mp href
  have hbsL : bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.left B₂.left) := by
    refine flatMapOption_pairwise (refineBagByKey k₁ k₂) _ hflat
      (fun _ _ _ hbs ↦ refineBagByKey_pairwise_left hbs) ?_
    refine hS.bags_pairwise_left.imp fun {B₁ B₂} hd bs₁ bs₂ hbs₁ hbs₂ a ha b hb ↦ ?_
    exact hd.mono (refineBagByKey_subset hbs₁ ha).1 (refineBagByKey_subset hbs₂ hb).1
  have hbsR : bs'.Pairwise (fun B₁ B₂ ↦ Disjoint B₁.right B₂.right) := by
    refine flatMapOption_pairwise (refineBagByKey k₁ k₂) _ hflat
      (fun _ _ _ hbs ↦ refineBagByKey_pairwise_right hbs) ?_
    refine hS.bags_pairwise_right.imp fun {B₁ B₂} hd bs₁ bs₂ hbs₁ hbs₂ a ha b hb ↦ ?_
    exact hd.mono (refineBagByKey_subset hbs₁ ha).2 (refineBagByKey_subset hbs₂ hb).2
  obtain ⟨hall, hmem⟩ := flatMapOption_mem_iff (refineBagByKey k₁ k₂) hflat
  have hunL : (bs'.map Bag.left).toFinset.biUnion id =
      (st.bags.map Bag.left).toFinset.biUnion id := by
    ext u
    simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq]
    constructor
    · rintro ⟨_, ⟨B', hB', rfl⟩, hu⟩
      obtain ⟨B, hB, bs, hbs, hB'mem⟩ := (hmem B').mp hB'
      exact ⟨B.left, ⟨B, hB, rfl⟩, (refineBagByKey_subset hbs hB'mem).1 hu⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, hu⟩
      obtain ⟨bs, hbs⟩ := hall B hB
      have hu' : u ∈ (bs.map Bag.left).toFinset.biUnion id :=
        (refineBagByKey_biUnion_left hbs).symm ▸ hu
      simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq] at hu'
      obtain ⟨_, ⟨B', hB'mem, rfl⟩, huB'⟩ := hu'
      exact ⟨B'.left, ⟨B', (hmem B').mpr ⟨B, hB, bs, hbs, hB'mem⟩, rfl⟩, huB'⟩
  have hunR : (bs'.map Bag.right).toFinset.biUnion id =
      (st.bags.map Bag.right).toFinset.biUnion id := by
    ext v
    simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq]
    constructor
    · rintro ⟨_, ⟨B', hB', rfl⟩, hv⟩
      obtain ⟨B, hB, bs, hbs, hB'mem⟩ := (hmem B').mp hB'
      exact ⟨B.right, ⟨B, hB, rfl⟩, (refineBagByKey_subset hbs hB'mem).2 hv⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, hv⟩
      obtain ⟨bs, hbs⟩ := hall B hB
      have hv' : v ∈ (bs.map Bag.right).toFinset.biUnion id :=
        (refineBagByKey_biUnion_right hbs).symm ▸ hv
      simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, id_eq] at hv'
      obtain ⟨_, ⟨B', hB'mem, rfl⟩, hvB'⟩ := hv'
      exact ⟨B'.right, ⟨B', (hmem B').mpr ⟨B, hB, bs, hbs, hB'mem⟩, rfl⟩, hvB'⟩
  exact hS.of_replace_bags hbsL hbsR hunL hunR

theorem refineBagsByKey_universalConsistent [Fintype V₁] [Fintype V₂]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {k₁ : V₁ → K} {k₂ : V₂ → K} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st)
    (hk : ∀ φ : TreeCiphering T₁ T₂, ∀ u, k₁ u = k₂ (φ u))
    (href : refineBagsByKey k₁ k₂ st = some st') :
    AlgoUniversalConsistent T₁ T₂ st' := by
  rw [algoUniversalConsistent_def]
  refine ⟨refineBagsByKey_structInv hU.structInv href, fun φ ↦ ?_⟩
  have hc := hU.consistent φ
  rw [algoConsistent_def, refineBagsByKey_nodeBij href, refineBagsByKey_labelBij href,
    refineBagsByKey_collections href]
  refine ⟨hc.nodeBij_extendsBy, hc.labelExtendsBy, fun B' hB' ↦ ?_,
    fun _ hC ↦ hc.collections_consistentWith hC⟩
  obtain ⟨B, hB, k, _, hL, hR⟩ := (refineBagsByKey_mem_bags_iff href B').mp hB'
  rw [Bag.consistentWith_def]; intro u hu
  rw [hL, Finset.mem_filter] at hu
  rw [hR, Finset.mem_filter]
  exact ⟨(Bag.consistentWith_def B φ).mp (hc.bags_consistentWith hB) u hu.1,
    (hk φ u).symm.trans hu.2⟩

theorem not_cipherIso_of_refineBagsByKey_eq_none [Fintype V₁] [Fintype V₂]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {k₁ : V₁ → K} {k₂ : V₂ → K} {st : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st)
    (hk : ∀ φ : TreeCiphering T₁ T₂, ∀ u, k₁ u = k₂ (φ u))
    (hnone : refineBagsByKey k₁ k₂ st = none) : ¬CipherIso T₁ T₂ := by
  refine hU.not_cipherIso_of_not_consistent fun φ hcons ↦ ?_
  obtain ⟨B, hB, hBnone⟩ := (refineBagsByKey_eq_none_iff k₁ k₂ st).mp hnone
  exact not_consistentWith_of_refineBagByKey_eq_none hBnone φ.toTreeIsom.toEquiv.injective
    (fun u _ ↦ hk φ u) (hcons.bags_consistentWith hB)

theorem refineBagsByKey_execInv [Fintype V₁] [Fintype V₂]
    {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {k₁ : V₁ → K} {k₂ : V₂ → K} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hE : AlgoExecInv T₁ T₂ st) (href : refineBagsByKey k₁ k₂ st = some st') :
    AlgoExecInv T₁ T₂ st' :=
  algoExecInv_of_nodeBij_labelBij_eq hE
    (refineBagsByKey_nodeBij href) (refineBagsByKey_labelBij href)

end RefineBagsByKey

section ConcreteTopologicalFilters

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂]

/-- Depth preprocessing filter (`article.tex:742`): refines every active bag by node depth
`Tᵢ.nodeDepth`. -/
noncomputable def applyDepthFilter (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  refineBagsByKey T₁.nodeDepth T₂.nodeDepth st

theorem applyDepthFilter_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    applyDepthFilter T₁ T₂ st = refineBagsByKey T₁.nodeDepth T₂.nodeDepth st := by
  rw [applyDepthFilter]

theorem applyDepthFilter_nodeBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyDepthFilter T₁ T₂ st = some st') :
    st'.nodeBij = st.nodeBij := by
  rw [applyDepthFilter_def] at h; exact refineBagsByKey_nodeBij h

theorem applyDepthFilter_labelBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyDepthFilter T₁ T₂ st = some st') :
    st'.labelBij = st.labelBij := by
  rw [applyDepthFilter_def] at h; exact refineBagsByKey_labelBij h

theorem applyDepthFilter_collections {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyDepthFilter T₁ T₂ st = some st') :
    st'.collections = st.collections := by
  rw [applyDepthFilter_def] at h; exact refineBagsByKey_collections h

theorem applyDepthFilter_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st)
    (h : applyDepthFilter T₁ T₂ st = some st') : AlgoStructInv T₁ T₂ st' := by
  rw [applyDepthFilter_def] at h; exact refineBagsByKey_structInv hS h

theorem applyDepthFilter_universalConsistent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hU : AlgoUniversalConsistent T₁ T₂ st)
    (h : applyDepthFilter T₁ T₂ st = some st') : AlgoUniversalConsistent T₁ T₂ st' := by
  rw [applyDepthFilter_def] at h
  exact refineBagsByKey_universalConsistent hU (fun φ u ↦ (φ.map_nodeDepth u).symm) h

theorem not_cipherIso_of_applyDepthFilter_eq_none {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st) (h : applyDepthFilter T₁ T₂ st = none) :
    ¬CipherIso T₁ T₂ := by
  rw [applyDepthFilter_def] at h
  exact not_cipherIso_of_refineBagsByKey_eq_none hU (fun φ u ↦ (φ.map_nodeDepth u).symm) h

theorem applyDepthFilter_execInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hE : AlgoExecInv T₁ T₂ st)
    (h : applyDepthFilter T₁ T₂ st = some st') : AlgoExecInv T₁ T₂ st' := by
  rw [applyDepthFilter_def] at h; exact refineBagsByKey_execInv hE h

/-- After applying the depth filter to `initAlgoState hcard`, the depth-0 singleton root bag
`depthRootBag T₁.toRootedTree T₂.toRootedTree` belongs to `st'.bags` (`article.tex:742`). -/
theorem depthRootBag_mem_applyDepthFilter_init {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} [Nonempty V₁] (hcard : Fintype.card V₁ = Fintype.card V₂)
    {st' : AlgoState V₁ V₂ α₁ α₂}
    (h : applyDepthFilter T₁ T₂ (initAlgoState hcard) = some st') :
    depthRootBag T₁.toRootedTree T₂.toRootedTree ∈ st'.bags := by
  rw [applyDepthFilter_def] at h
  refine (refineBagsByKey_mem_bags_iff h _).mpr ?_
  refine ⟨initAlgoBag hcard, by simp, 0, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨T₁.root, by simp, T₁.toRootedTree.nodeDepth_root⟩
  · ext u; simp [T₁.toRootedTree.nodeDepth_eq_zero_iff]
  · ext v; simp [T₂.toRootedTree.nodeDepth_eq_zero_iff]

/-- Parents-and-children-signature preprocessing filter (`article.tex:746–749`): refines every
active bag by `u ↦ Tᵢ.childrenSig (Tᵢ.parent u)`. -/
noncomputable def applyParentSigFilter (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  refineBagsByKey (fun u ↦ T₁.childrenSig (T₁.parent u))
    (fun v ↦ T₂.childrenSig (T₂.parent v)) st

theorem applyParentSigFilter_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    applyParentSigFilter T₁ T₂ st =
      refineBagsByKey (fun u ↦ T₁.childrenSig (T₁.parent u))
        (fun v ↦ T₂.childrenSig (T₂.parent v)) st := by
  rw [applyParentSigFilter]

theorem applyParentSigFilter_nodeBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyParentSigFilter T₁ T₂ st = some st') :
    st'.nodeBij = st.nodeBij := by
  rw [applyParentSigFilter_def] at h; exact refineBagsByKey_nodeBij h

theorem applyParentSigFilter_labelBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyParentSigFilter T₁ T₂ st = some st') :
    st'.labelBij = st.labelBij := by
  rw [applyParentSigFilter_def] at h; exact refineBagsByKey_labelBij h

theorem applyParentSigFilter_collections {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyParentSigFilter T₁ T₂ st = some st') :
    st'.collections = st.collections := by
  rw [applyParentSigFilter_def] at h; exact refineBagsByKey_collections h

theorem applyParentSigFilter_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st)
    (h : applyParentSigFilter T₁ T₂ st = some st') : AlgoStructInv T₁ T₂ st' := by
  rw [applyParentSigFilter_def] at h; exact refineBagsByKey_structInv hS h

theorem applyParentSigFilter_universalConsistent {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st)
    (h : applyParentSigFilter T₁ T₂ st = some st') : AlgoUniversalConsistent T₁ T₂ st' := by
  rw [applyParentSigFilter_def] at h
  exact refineBagsByKey_universalConsistent hU (fun φ u ↦ (φ.map_childrenSig_parent u).symm) h

theorem not_cipherIso_of_applyParentSigFilter_eq_none {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st) (h : applyParentSigFilter T₁ T₂ st = none) :
    ¬CipherIso T₁ T₂ := by
  rw [applyParentSigFilter_def] at h
  exact not_cipherIso_of_refineBagsByKey_eq_none hU
    (fun φ u ↦ (φ.map_childrenSig_parent u).symm) h

theorem applyParentSigFilter_execInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hE : AlgoExecInv T₁ T₂ st)
    (h : applyParentSigFilter T₁ T₂ st = some st') : AlgoExecInv T₁ T₂ st' := by
  rw [applyParentSigFilter_def] at h; exact refineBagsByKey_execInv hE h

/-- AHU equivalence-class preprocessing filter (`article.tex:753–756`): refines every active bag
by `Tᵢ.ahuClass`. -/
noncomputable def applyAHUFilter (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  refineBagsByKey T₁.ahuClass T₂.ahuClass st

theorem applyAHUFilter_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) :
    applyAHUFilter T₁ T₂ st = refineBagsByKey T₁.ahuClass T₂.ahuClass st := by
  rw [applyAHUFilter]

theorem applyAHUFilter_nodeBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyAHUFilter T₁ T₂ st = some st') :
    st'.nodeBij = st.nodeBij := by
  rw [applyAHUFilter_def] at h; exact refineBagsByKey_nodeBij h

theorem applyAHUFilter_labelBij {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyAHUFilter T₁ T₂ st = some st') :
    st'.labelBij = st.labelBij := by
  rw [applyAHUFilter_def] at h; exact refineBagsByKey_labelBij h

theorem applyAHUFilter_collections {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (h : applyAHUFilter T₁ T₂ st = some st') :
    st'.collections = st.collections := by
  rw [applyAHUFilter_def] at h; exact refineBagsByKey_collections h

theorem applyAHUFilter_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hS : AlgoStructInv T₁ T₂ st)
    (h : applyAHUFilter T₁ T₂ st = some st') : AlgoStructInv T₁ T₂ st' := by
  rw [applyAHUFilter_def] at h; exact refineBagsByKey_structInv hS h

theorem applyAHUFilter_universalConsistent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hU : AlgoUniversalConsistent T₁ T₂ st)
    (h : applyAHUFilter T₁ T₂ st = some st') : AlgoUniversalConsistent T₁ T₂ st' := by
  rw [applyAHUFilter_def] at h
  exact refineBagsByKey_universalConsistent hU (fun φ u ↦ (φ.map_ahuClass u).symm) h

theorem not_cipherIso_of_applyAHUFilter_eq_none {T₁ : LabeledTree V₁ α₁}
    {T₂ : LabeledTree V₂ α₂} {st : AlgoState V₁ V₂ α₁ α₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st) (h : applyAHUFilter T₁ T₂ st = none) :
    ¬CipherIso T₁ T₂ := by
  rw [applyAHUFilter_def] at h
  exact not_cipherIso_of_refineBagsByKey_eq_none hU (fun φ u ↦ (φ.map_ahuClass u).symm) h

theorem applyAHUFilter_execInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hE : AlgoExecInv T₁ T₂ st)
    (h : applyAHUFilter T₁ T₂ st = some st') : AlgoExecInv T₁ T₂ st' := by
  rw [applyAHUFilter_def] at h; exact refineBagsByKey_execInv hE h

end ConcreteTopologicalFilters

end TopologicalFilters

end Papers.arxiv_2105_05685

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

public import Papers.arxiv_2105_05685.Filters
public import Papers.arxiv_2105_05685.Rule3Filter
public import Papers.arxiv_2105_05685.SplitChildren
import Mathlib.Tactic

/-!
# Operational MapNodes Procedure and Proposition 1

Formalizes `\textsc{MapNodes}` (`algo:mapnodes`), `\textsc{SplitChildren}` step lemmas, invariant
and refutation soundness, and Proposition 1 call-count bounds from Sections 3.3 and 4.1 of Florian
Ingels and Romain Azaïs, *"Isomorphic unordered labeled trees up to substitution ciphering"*
(`arXiv:2105.05685v1`), under standard Lean axioms.

## Main declarations

- `PartialBijExt`, `partialBijExt_def`, and `PartialBijExt.{refl,trans,extBijExtend,mem_dom}`
- `PartialBijExt.{dom_subset,apply_eq,unmappedNodes_le,algoExecInv_of_nodeBij_eq}`
- `mapNodes_extBij_sound`, `mapNodes_parent_eq`, `mapNodes_splitBagInter_consistentWith`,
  `mapNodes_splitBagDiff_consistentWith`
- `mapNodes`, `mapNodes_eq`, `mapNodes_def`, `mapNodes_extends`, `mapNodes_structInv`,
  `mapNodes_universalConsistent`, `mapNodes_execInv`, `not_cipherIso_of_mapNodes_eq_none`
- `mapNodesCallCount`, `mapNodesCallCount_def`, `mapNodesCallCount_pos`,
  `mapNodesCallCount_le_unmappedNodes_add`, `mapNodesCallCount_le_unmappedNodes`,
  `mapNodesCallCount_le_card`, `mapNodesCallCount_eq_sub_of_some`

## Source correspondence

Corresponds to `article.tex`: Section 3.3 (`ss:map`,
`algo:mapnodes`, lines 709–734) and Section 4.1 (Proposition 1, lines 776–781).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 0. Partial-Bijection Extension Helpers -/

/-- Extension order on partial bijections: `ψ'` agrees with `ψ` on every pair in `ψ.toPEquiv`. -/
def PartialBijExt {E F : Type*} (ψ ψ' : PartialBij E F) : Prop :=
  ∀ x b, ψ.toPEquiv x = some b → ψ'.toPEquiv x = some b

/-- Unfold lemma `partialBijExt_def` for `PartialBijExt`. -/
theorem partialBijExt_def {E F : Type*} (ψ ψ' : PartialBij E F) :
    PartialBijExt ψ ψ' ↔ ∀ x b, ψ.toPEquiv x = some b → ψ'.toPEquiv x = some b := Iff.rfl

/-- Reflexivity of `PartialBijExt`. -/
theorem PartialBijExt.refl {E F : Type*} (ψ : PartialBij E F) : PartialBijExt ψ ψ :=
  fun _ _ h ↦ h

/-- Transitivity of `PartialBijExt`. -/
theorem PartialBijExt.trans {E F : Type*} {ψ₁ ψ₂ ψ₃ : PartialBij E F}
    (h₁ : PartialBijExt ψ₁ ψ₂) (h₂ : PartialBijExt ψ₂ ψ₃) : PartialBijExt ψ₁ ψ₃ :=
  fun x b hx ↦ h₂ x b (h₁ x b hx)

/-- Extending `ψ` by `(a, b)` yields an extension in the sense of `PartialBijExt`. -/
theorem PartialBijExt.extBijExtend {E F : Type*} [DecidableEq E] [DecidableEq F]
    (a : E) (b : F) (ψ : PartialBij E F) (h : extBijPred a b ψ) :
    PartialBijExt ψ (extBijExtend a b ψ h) := fun x _ hx ↦
  (extBijExtend_toPEquiv_of_mem a b ψ h ((ψ.mem_dom_iff_isSome).mpr (by simp [hx]))).trans hx

/-- Domain membership monotonicity for `PartialBijExt`. -/
theorem PartialBijExt.mem_dom {E F : Type*} {ψ ψ' : PartialBij E F}
    (h : PartialBijExt ψ ψ') {x : E} (hx : x ∈ ψ.dom) : x ∈ ψ'.dom :=
  (ψ'.mem_dom_iff_isSome).mpr (by simp [h x (ψ.apply x hx) (ψ.toPEquiv_of_mem hx)])

/-- Domain inclusion for `PartialBijExt`. -/
theorem PartialBijExt.dom_subset {E F : Type*} {ψ ψ' : PartialBij E F}
    (h : PartialBijExt ψ ψ') : ψ.dom ⊆ ψ'.dom := fun _ hx ↦ h.mem_dom hx

/-- Agreement of partial-bijection application on `ψ.dom` under `PartialBijExt`. -/
theorem PartialBijExt.apply_eq {E F : Type*} {ψ ψ' : PartialBij E F}
    (h : PartialBijExt ψ ψ') {x : E} (hx : x ∈ ψ.dom) (hx' : x ∈ ψ'.dom) :
    ψ'.apply x hx' = ψ.apply x hx :=
  Option.some.inj ((ψ'.toPEquiv_of_mem hx').symm.trans
    (h x (ψ.apply x hx) (ψ.toPEquiv_of_mem hx)))

/-- Extension does not increase `unmappedNodes`. -/
theorem PartialBijExt.unmappedNodes_le {E F : Type*} [Fintype E]
    {ψ ψ' : PartialBij E F} (h : PartialBijExt ψ ψ') :
    unmappedNodes ψ' ≤ unmappedNodes ψ := by
  rw [unmappedNodes_def, unmappedNodes_def]
  exact Nat.sub_le_sub_left (Finset.card_le_card h.dom_subset) _

/-- `AlgoExecInv` is preserved when `nodeBij` is unchanged and `labelBij` extends. -/
theorem PartialBijExt.algoExecInv_of_nodeBij_eq {V₁ V₂ α₁ α₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [DecidableEq α₁] [DecidableEq α₂] {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} (hE : AlgoExecInv T₁ T₂ st)
    (hn : st'.nodeBij = st.nodeBij) (hl : PartialBijExt st.labelBij st'.labelBij) :
    AlgoExecInv T₁ T₂ st' := by
  rw [algoExecInv_def] at hE ⊢
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨hla, heq⟩ := hE.1 u (hn ▸ hu)
    refine ⟨hl.mem_dom hla, ?_⟩
    rw [hl.apply_eq hla (hl.mem_dom hla), heq]
    rcases st with ⟨_, _, _, _⟩; rcases st' with ⟨_, _, _, _⟩
    dsimp only at hn hu ⊢; subst hn; rfl
  · obtain ⟨hpu, heq⟩ := hE.2 u (hn ▸ hu)
    refine ⟨hn ▸ hpu, ?_⟩
    rcases st with ⟨_, _, _, _⟩; rcases st' with ⟨_, _, _, _⟩
    dsimp only at hn hu hpu heq ⊢; subst hn; exact heq

/-! ### 1. Node-Mapping (`\textsc{MapNodes}`) and `\textsc{SplitChildren}` (Section 3.3) -/

section MapNodes

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableEq α₁] [DecidableEq α₂] {T₁ : RootedTree V₁} {T₂ : RootedTree V₂}

omit [DecidableEq α₁] [DecidableEq α₂] in
/-- Step soundness of `\textsc{MapNodes}` for an injective cipher on `Set.range l₁`. -/
theorem mapNodes_extBij_sound {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    (φ : TreeIsom T₁ T₂) {f : α₁ → α₂} (hf : Set.InjOn f (Set.range l₁))
    (hfl : ∀ x : V₁, f (l₁ x) = l₂ (φ x))
    {ψf : PartialBij α₁ α₂} (hdom : (ψf.dom : Set α₁) ⊆ Set.range l₁) (hψf : ψf.ExtendsBy f)
    {ψφ : PartialBij V₁ V₂} (hψφ : ψφ.ExtendsBy φ) {u : V₁} {v : V₂} (hφu : φ u = v) :
    extBijPred (l₁ u) (l₂ v) ψf ∧ extBijPred u v ψφ :=
  ⟨extBijPred_of_injOn_extendsBy hf hdom ⟨u, rfl⟩ hψf (by rw [hfl u, hφu]),
    extBijPred_of_extendsBy φ.toEquiv.injective hψφ hφu⟩

omit [DecidableEq α₁] [DecidableEq α₂] in
/-- Variant of `mapNodes_extBij_sound` for a globally injective label map `f : α₁ → α₂`. -/
theorem mapNodes_extBij_sound_of_injective {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    (φ : TreeIsom T₁ T₂) {f : α₁ → α₂} (hf : Function.Injective f)
    (hfl : ∀ x : V₁, f (l₁ x) = l₂ (φ x))
    {ψf : PartialBij α₁ α₂} (hψf : ψf.ExtendsBy f)
    {ψφ : PartialBij V₁ V₂} (hψφ : ψφ.ExtendsBy φ) {u : V₁} {v : V₂} (hφu : φ u = v) :
    extBijPred (l₁ u) (l₂ v) ψf ∧ extBijPred u v ψφ :=
  ⟨extBijPred_of_extendsBy hf hψf (by rw [hfl u, hφu]),
    extBijPred_of_extendsBy φ.toEquiv.injective hψφ hφu⟩

/-- Extending `ψf` by `(l₁ u, l₂ v)` preserves `ExtendsBy f` and `dom ⊆ Set.range l₁`. -/
theorem mapNodes_extBijExtend_label_extendsBy {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    (φ : TreeIsom T₁ T₂) {f : α₁ → α₂} (hfl : ∀ x : V₁, f (l₁ x) = l₂ (φ x))
    {ψf : PartialBij α₁ α₂} (hdom : (ψf.dom : Set α₁) ⊆ Set.range l₁) (hψf : ψf.ExtendsBy f)
    {u : V₁} {v : V₂} (hφu : φ u = v) (h : extBijPred (l₁ u) (l₂ v) ψf) :
    (extBijExtend (l₁ u) (l₂ v) ψf h).ExtendsBy f ∧
      ((extBijExtend (l₁ u) (l₂ v) ψf h).dom : Set α₁) ⊆ Set.range l₁ := by
  refine ⟨extBijExtend_extendsBy hψf (by rw [hfl u, hφu]) h, fun a ha ↦ ?_⟩
  rw [extBijExtend_dom, Finset.coe_insert, Set.mem_insert_iff] at ha
  rcases ha with rfl | ha
  · exact ⟨u, rfl⟩
  · exact hdom ha

/-- Extending `ψφ` by `(u, v)` preserves `ExtendsBy φ`. -/
theorem mapNodes_extBijExtend_node_extendsBy (φ : TreeIsom T₁ T₂)
    {ψφ : PartialBij V₁ V₂} (hψφ : ψφ.ExtendsBy φ)
    {u : V₁} {v : V₂} (hφu : φ u = v) (h : extBijPred u v ψφ) :
    (extBijExtend u v ψφ h).ExtendsBy φ := extBijExtend_extendsBy hψφ hφu h

omit [Fintype V₁] [Fintype V₂] in
/-- When `u ∉ ψφ.dom`, extending `ψφ` by `(u, v)` is a productive mapping step. -/
theorem mapNodes_isProductiveMapStep {ψφ : PartialBij V₁ V₂} {u : V₁} {v : V₂}
    (hu : u ∉ ψφ.dom) (h : extBijPred u v ψφ) :
    IsProductiveMapStep ψφ (extBijExtend u v ψφ h) :=
  (isProductiveMapStep_def _ _).mpr ⟨u, v, h, hu, rfl⟩

/-- Parent propagation: if `φ : TreeIsom T₁ T₂` maps `u ↦ v`, then
`φ (T₁.parent u) = T₂.parent v`. -/
theorem mapNodes_parent_eq (φ : TreeIsom T₁ T₂) {u : V₁} {v : V₂} (hφu : φ u = v) :
    φ (T₁.parent u) = T₂.parent v := by rw [φ.map_parent u, hφu]

omit [DecidableEq α₁] [DecidableEq α₂] in
/-- Soundness of the recursive parent call in `\textsc{MapNodes}`. -/
theorem mapNodes_parent_extBij_sound {l₁ : V₁ → α₁} {l₂ : V₂ → α₂}
    (φ : TreeIsom T₁ T₂) {f : α₁ → α₂} (hf : Set.InjOn f (Set.range l₁))
    (hfl : ∀ x : V₁, f (l₁ x) = l₂ (φ x))
    {ψf : PartialBij α₁ α₂} (hdom : (ψf.dom : Set α₁) ⊆ Set.range l₁) (hψf : ψf.ExtendsBy f)
    {ψφ : PartialBij V₁ V₂} (hψφ : ψφ.ExtendsBy φ) {u : V₁} {v : V₂} (hφu : φ u = v) :
    extBijPred (l₁ (T₁.parent u)) (l₂ (T₂.parent v)) ψf ∧
      extBijPred (T₁.parent u) (T₂.parent v) ψφ :=
  mapNodes_extBij_sound φ hf hfl hdom hψf hψφ (mapNodes_parent_eq φ hφu)

/-- When `φ u = v` and `T₁.parent u ∉ ψφ.dom`, the parent call is a productive mapping step. -/
theorem mapNodes_parent_isProductiveMapStep (φ : TreeIsom T₁ T₂)
    {ψφ : PartialBij V₁ V₂} (hψφ : ψφ.ExtendsBy φ)
    {u : V₁} {v : V₂} (hφu : φ u = v) (hpar : T₁.parent u ∉ ψφ.dom) :
    IsProductiveMapStep ψφ
      (extBijExtend (T₁.parent u) (T₂.parent v) ψφ
        (extBijPred_of_extendsBy φ.toEquiv.injective hψφ (mapNodes_parent_eq φ hφu))) :=
  (isProductiveMapStep_def _ _).mpr ⟨T₁.parent u, T₂.parent v, _, hpar, rfl⟩

/-- Child-preservation equivalence for `\textsc{SplitChildren}` when `φ u = v`. -/
theorem mapNodes_mem_children_iff (φ : TreeIsom T₁ T₂) {u : V₁} {v : V₂} (hφu : φ u = v)
    (x : V₁) : x ∈ T₁.children u ↔ φ x ∈ T₂.children v := by
  rw [← hφu, φ.map_mem_children_iff]

/-- Image of left child-intersection under `φ` when `φ u = v`. -/
theorem mapNodes_splitBagInter_image_eq (φ : TreeIsom T₁ T₂) {u : V₁} {v : V₂} (hφu : φ u = v)
    {B : Bag V₁ V₂} (hB : B.ConsistentWith φ) :
    (B.splitBagInterLeft (T₁.children u)).image φ = B.splitBagInterRight (T₂.children v) :=
  B.splitBagInter_image_eq hB φ.toEquiv.injective (fun x _ ↦ mapNodes_mem_children_iff φ hφu x)

/-- Image of left child-complement under `φ` when `φ u = v`. -/
theorem mapNodes_splitBagDiff_image_eq (φ : TreeIsom T₁ T₂) {u : V₁} {v : V₂} (hφu : φ u = v)
    {B : Bag V₁ V₂} (hB : B.ConsistentWith φ) :
    (B.splitBagDiffLeft (T₁.children u)).image φ = B.splitBagDiffRight (T₂.children v) :=
  B.splitBagDiff_image_eq hB φ.toEquiv.injective (fun x _ ↦ mapNodes_mem_children_iff φ hφu x)

/-- Equal cardinality of left and right child-intersections when `φ u = v`. -/
theorem mapNodes_splitBagInter_card_eq (φ : TreeIsom T₁ T₂) {u : V₁} {v : V₂} (hφu : φ u = v)
    {B : Bag V₁ V₂} (hB : B.ConsistentWith φ) :
    (B.splitBagInterLeft (T₁.children u)).card = (B.splitBagInterRight (T₂.children v)).card :=
  B.splitBagInter_card_eq hB φ.toEquiv.injective (fun x _ ↦ mapNodes_mem_children_iff φ hφu x)

/-- Equal cardinality of left and right child-complements when `φ u = v`. -/
theorem mapNodes_splitBagDiff_card_eq (φ : TreeIsom T₁ T₂) {u : V₁} {v : V₂} (hφu : φ u = v)
    {B : Bag V₁ V₂} (hB : B.ConsistentWith φ) :
    (B.splitBagDiffLeft (T₁.children u)).card = (B.splitBagDiffRight (T₂.children v)).card :=
  B.splitBagDiff_card_eq hB φ.toEquiv.injective (fun x _ ↦ mapNodes_mem_children_iff φ hφu x)

/-- Consistency of the child-intersection sub-bag `(P_u, Q_v)` with `φ`. -/
theorem mapNodes_splitBagInter_consistentWith (φ : TreeIsom T₁ T₂) {u : V₁} {v : V₂}
    (hφu : φ u = v) {B : Bag V₁ V₂} (hB : B.ConsistentWith φ)
    (hne : (B.splitBagInterLeft (T₁.children u)).Nonempty)
    (hcard : (B.splitBagInterLeft (T₁.children u)).card =
      (B.splitBagInterRight (T₂.children v)).card :=
        mapNodes_splitBagInter_card_eq φ hφu hB) :
    (B.splitBagInter (T₁.children u) (T₂.children v) hne hcard).ConsistentWith φ :=
  B.consistentWith_splitBagInter hne hcard hB (fun x _ ↦ mapNodes_mem_children_iff φ hφu x)

/-- Consistency of the complement sub-bag `(P_i \ P_u, Q_j \ Q_v)` with `φ`. -/
theorem mapNodes_splitBagDiff_consistentWith (φ : TreeIsom T₁ T₂) {u : V₁} {v : V₂}
    (hφu : φ u = v) {B : Bag V₁ V₂} (hB : B.ConsistentWith φ)
    (hne : (B.splitBagDiffLeft (T₁.children u)).Nonempty)
    (hcard : (B.splitBagDiffLeft (T₁.children u)).card =
      (B.splitBagDiffRight (T₂.children v)).card :=
        mapNodes_splitBagDiff_card_eq φ hφu hB) :
    (B.splitBagDiff (T₁.children u) (T₂.children v) hne hcard).ConsistentWith φ :=
  B.consistentWith_splitBagDiff hne hcard hB (fun x _ ↦ mapNodes_mem_children_iff φ hφu x)

end MapNodes

/-! ### 2. Operational Algorithm 1 (`\textsc{MapNodes}`) & Proposition 1 (Sections 3.3 & 4.1) -/

section OperationalMapNodes

variable {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [DecidableEq V₁]
  [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂]

private theorem mapNodes_step_props {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {u : V₁} {v : V₂} {st st₁ st₂ : AlgoState V₁ V₂ α₁ α₂}
    {hNode : extBijPred u v st.nodeBij}
    {hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij}
    (h1 : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = some st₁)
    (h2 : splitChildrenState T₁ T₂ u v st₁ = some st₂) :
    (AlgoStructInv T₁ T₂ st → AlgoStructInv T₁ T₂ st₂) ∧
    (AlgoUniversalConsistent T₁ T₂ st → (∀ φ : TreeCiphering T₁ T₂, φ u = v) →
      AlgoUniversalConsistent T₁ T₂ st₂) ∧
    PartialBijExt st.nodeBij st₂.nodeBij ∧ PartialBijExt st.labelBij st₂.labelBij ∧
    (∃ hu₂ : u ∈ st₂.nodeBij.dom, st₂.nodeBij.apply u hu₂ = v) ∧
    (u ∉ st.nodeBij.dom → unmappedNodes st₂.nodeBij = unmappedNodes st.nodeBij - 1) ∧
    (st.collections = [] → st₂.collections = []) := by
  have hn : st₂.nodeBij = extBijExtend u v st.nodeBij hNode :=
    (splitChildrenState_nodeBij_labelBij h2).1.trans (mapExtendAndDeletePair_nodeBij_labelBij h1).1
  have hl : st₂.labelBij = extBijExtend (T₁.label u) (T₂.label v) st.labelBij hLab :=
    (splitChildrenState_nodeBij_labelBij h2).2.trans (mapExtendAndDeletePair_nodeBij_labelBij h1).2
  have hu₂ : u ∈ st₂.nodeBij.dom := by rw [hn, extBijExtend_dom]; exact Finset.mem_insert_self u _
  have happ₂ : st₂.nodeBij.apply u hu₂ = v := by
    rcases st₂ with ⟨_, _, _, _⟩; dsimp only at hn hu₂ ⊢; subst hn
    exact extBijExtend_apply_self u v st.nodeBij hNode hu₂
  have hcol₂ : st.collections = [] → st₂.collections = [] := fun hcol ↦ by
    rw [mapExtendAndDeletePair_def, deleteNodePairFromState_def] at h1
    simp only [hcol] at h1
    cases hbags : deletePairInBags u v st.bags with
    | none => simp [hbags] at h1
    | some p =>
      rcases p with ⟨_ | _, bs'⟩
      · simp [hbags] at h1
      · simp only [hbags, Option.some.injEq] at h1
        have hcs1 : st₁.collections = [] := by rw [← h1]
        rw [splitChildrenState_def, hcs1, splitChildrenCollections_nil] at h2
        cases hsb : splitChildrenBags (T₁.children u) (T₂.children v) st₁.bags with
        | none => simp [hsb] at h2
        | some bs'' => simp only [hsb, Option.some.injEq] at h2; rw [← h2]
  exact ⟨fun hS ↦ splitChildrenState_structInv h2 (mapExtendAndDeletePair_structInv h1 hS),
    fun hU huv ↦ splitChildrenState_universalConsistent h2
      (mapExtendAndDeletePair_universalConsistent h1 hU huv) huv,
    hn ▸ PartialBijExt.extBijExtend u v st.nodeBij hNode,
    hl ▸ PartialBijExt.extBijExtend (T₁.label u) (T₂.label v) st.labelBij hLab,
    ⟨hu₂, happ₂⟩,
    fun hu ↦ by rw [hn]; exact unmappedNodes_extBijExtend_eq_sub_one hNode hu, hcol₂⟩

omit [Fintype V₂] [DecidableEq V₂] [DecidableEq α₁] [DecidableEq α₂] in
private theorem mapNodes_parent_lex_lt (T₁ : RootedTree V₁) (u : V₁) {ψ ψ' : PartialBij V₁ V₂}
    (h : (u ∈ ψ.dom ∧ ψ' = ψ) ∨ unmappedNodes ψ' < unmappedNodes ψ)
    (hpar : T₁.parent u ∉ ψ'.dom) :
    Prod.Lex (· < ·) (· < ·)
      (unmappedNodes ψ', if T₁.parent u ∈ ψ'.dom then 1 else 0)
      (unmappedNodes ψ, if u ∈ ψ.dom then 1 else 0) := by
  simp only [hpar, ↓reduceIte]
  rcases h with ⟨hu, rfl⟩ | hlt
  · simp only [hu, ↓reduceIte]; exact Prod.Lex.right _ Nat.zero_lt_one
  · exact Prod.Lex.left _ _ hlt

/-- Operational `\textsc{MapNodes}` (`algo:mapnodes`, `article.tex:709–721`). -/
noncomputable def mapNodes (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) : Option (AlgoState V₁ V₂ α₁ α₂) :=
  if hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij then
    if hNode : extBijPred u v st.nodeBij then
      if _hu : u ∈ st.nodeBij.dom then
        if hpar : T₁.parent u ∈ st.nodeBij.dom then
          if st.nodeBij.apply (T₁.parent u) hpar = T₂.parent v then some st else none
        else mapNodes T₁ T₂ (T₁.parent u) (T₂.parent v) st
      else
        match _h1 : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab with
        | none => none
        | some st₁ =>
          match _h2 : splitChildrenState T₁ T₂ u v st₁ with
          | none => none
          | some st₂ =>
            if hpar : T₁.parent u ∈ st₂.nodeBij.dom then
              if st₂.nodeBij.apply (T₁.parent u) hpar = T₂.parent v then some st₂ else none
            else mapNodes T₁ T₂ (T₁.parent u) (T₂.parent v) st₂
    else none
  else none
termination_by (unmappedNodes st.nodeBij, if u ∈ st.nodeBij.dom then 1 else 0)
decreasing_by
  · exact mapNodes_parent_lex_lt T₁.toRootedTree u (Or.inl ⟨‹_›, rfl⟩) hpar
  · have hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij := by
      rw [(splitChildrenState_nodeBij_labelBij ‹_›).1,
        (mapExtendAndDeletePair_nodeBij_labelBij ‹_›).1]
      exact unmappedNodes_extBijExtend_lt hNode ‹_›
    exact mapNodes_parent_lex_lt T₁.toRootedTree u (Or.inr hlt) hpar

/-- Equational unfolding lemma for `mapNodes`. -/
theorem mapNodes_eq (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) :
    mapNodes T₁ T₂ u v st =
      if hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij then
        if hNode : extBijPred u v st.nodeBij then
          if _hu : u ∈ st.nodeBij.dom then
            if hpar : T₁.parent u ∈ st.nodeBij.dom then
              if st.nodeBij.apply (T₁.parent u) hpar = T₂.parent v then some st else none
            else mapNodes T₁ T₂ (T₁.parent u) (T₂.parent v) st
          else
            match mapExtendAndDeletePair T₁ T₂ u v st hNode hLab with
            | none => none
            | some st₁ =>
              match splitChildrenState T₁ T₂ u v st₁ with
              | none => none
              | some st₂ =>
                if hpar : T₁.parent u ∈ st₂.nodeBij.dom then
                  if st₂.nodeBij.apply (T₁.parent u) hpar = T₂.parent v then
                    some st₂
                  else none
                else mapNodes T₁ T₂ (T₁.parent u) (T₂.parent v) st₂
        else none
      else none := by
  conv_lhs => rw [mapNodes]
  split_ifs with hLab hNode hu <;> try rfl
  cases h1 : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab with
  | none => simp only
  | some st₁ =>
    dsimp only
    cases h2 : splitChildrenState T₁ T₂ u v st₁ with
    | none => simp only
    | some st₂ => simp only

/-- Unfold lemma `mapNodes_def` for `mapNodes`. -/
theorem mapNodes_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) :
    mapNodes T₁ T₂ u v st =
      if hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij then
        if hNode : extBijPred u v st.nodeBij then
          if _hu : u ∈ st.nodeBij.dom then
            if hpar : T₁.parent u ∈ st.nodeBij.dom then
              if st.nodeBij.apply (T₁.parent u) hpar = T₂.parent v then some st else none
            else mapNodes T₁ T₂ (T₁.parent u) (T₂.parent v) st
          else
            match mapExtendAndDeletePair T₁ T₂ u v st hNode hLab with
            | none => none
            | some st₁ =>
              match splitChildrenState T₁ T₂ u v st₁ with
              | none => none
              | some st₂ =>
                if hpar : T₁.parent u ∈ st₂.nodeBij.dom then
                  if st₂.nodeBij.apply (T₁.parent u) hpar = T₂.parent v then
                    some st₂
                  else none
                else mapNodes T₁ T₂ (T₁.parent u) (T₂.parent v) st₂
        else none
      else none := mapNodes_eq T₁ T₂ u v st

private theorem mapNodes_induction {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    (P : AlgoState V₁ V₂ α₁ α₂ → V₁ → V₂ → AlgoState V₁ V₂ α₁ α₂ → Prop)
    (hbase : ∀ st u v, extBijPred (T₁.label u) (T₂.label v) st.labelBij →
      extBijPred u v st.nodeBij → u ∈ st.nodeBij.dom →
      ∀ hpar : T₁.parent u ∈ st.nodeBij.dom,
        st.nodeBij.apply (T₁.parent u) hpar = T₂.parent v → P st u v st)
    (hstep : ∀ st u v hLab hNode (_ : u ∉ st.nodeBij.dom) st₁ st₂,
      mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = some st₁ →
      splitChildrenState T₁ T₂ u v st₁ = some st₂ →
      (∀ hpar : T₁.parent u ∈ st₂.nodeBij.dom,
        st₂.nodeBij.apply (T₁.parent u) hpar = T₂.parent v → P st u v st₂) ∧
      (∀ (_ : T₁.parent u ∉ st₂.nodeBij.dom) st',
        mapNodes T₁ T₂ (T₁.parent u) (T₂.parent v) st₂ = some st' →
        P st₂ (T₁.parent u) (T₂.parent v) st' → P st u v st'))
    (hup : ∀ st u v, extBijPred (T₁.label u) (T₂.label v) st.labelBij →
      extBijPred u v st.nodeBij → u ∈ st.nodeBij.dom → T₁.parent u ∉ st.nodeBij.dom →
      ∀ st', mapNodes T₁ T₂ (T₁.parent u) (T₂.parent v) st = some st' →
        P st (T₁.parent u) (T₂.parent v) st' → P st u v st') :
    ∀ st u v st', mapNodes T₁ T₂ u v st = some st' → P st u v st' := by
  suffices ∀ (m : ℕ × ℕ) st u v st',
      (unmappedNodes st.nodeBij, if u ∈ st.nodeBij.dom then 1 else 0) = m →
      mapNodes T₁ T₂ u v st = some st' → P st u v st' from
    fun st u v st' h ↦ this _ st u v st' rfl h
  intro m
  refine (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
    (C := fun m ↦ ∀ st u v st',
      (unmappedNodes st.nodeBij, if u ∈ st.nodeBij.dom then 1 else 0) = m →
      mapNodes T₁ T₂ u v st = some st' → P st u v st') m fun m ih st u v st' hm hmap ↦ ?_
  rw [mapNodes_eq] at hmap
  by_cases hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij
  · simp only [hLab, ↓reduceDIte] at hmap
    by_cases hNode : extBijPred u v st.nodeBij
    · simp only [hNode, ↓reduceDIte] at hmap
      by_cases hu : u ∈ st.nodeBij.dom
      · simp only [hu, ↓reduceDIte] at hmap
        by_cases hpar : T₁.parent u ∈ st.nodeBij.dom
        · simp only [hpar, ↓reduceDIte] at hmap; split_ifs at hmap with heq
          cases Option.some.inj hmap; exact hbase st u v hLab hNode hu hpar heq
        · simp only [hpar, ↓reduceDIte] at hmap
          exact hup st u v hLab hNode hu hpar st' hmap (ih _
            (hm ▸ mapNodes_parent_lex_lt T₁.toRootedTree u (Or.inl ⟨hu, rfl⟩) hpar)
            st (T₁.parent u) (T₂.parent v) st' rfl hmap)
      · simp only [hu, ↓reduceDIte] at hmap
        cases h1 : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab with
        | none => simp [h1] at hmap
        | some st₁ =>
          simp only [h1] at hmap
          cases h2 : splitChildrenState T₁ T₂ u v st₁ with
          | none => simp [h2] at hmap
          | some st₂ =>
            simp only [h2] at hmap
            have hst := hstep st u v hLab hNode hu st₁ st₂ h1 h2
            by_cases hpar : T₁.parent u ∈ st₂.nodeBij.dom
            · simp only [hpar, ↓reduceDIte] at hmap; split_ifs at hmap with heq
              cases Option.some.inj hmap; exact hst.1 hpar heq
            · simp only [hpar, ↓reduceDIte] at hmap
              have hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij := by
                rw [(splitChildrenState_nodeBij_labelBij h2).1,
                  (mapExtendAndDeletePair_nodeBij_labelBij h1).1]
                exact unmappedNodes_extBijExtend_lt hNode hu
              exact hst.2 hpar st' hmap (ih _
                (hm ▸ mapNodes_parent_lex_lt T₁.toRootedTree u (Or.inr hlt) hpar)
                st₂ (T₁.parent u) (T₂.parent v) st' rfl hmap)
    · simp only [hNode, ↓reduceDIte] at hmap; cases hmap
  · simp only [hLab, ↓reduceDIte] at hmap; cases hmap

/-- Extension and progress invariants for successful `mapNodes` calls. -/
theorem mapNodes_extends {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} {u : V₁} {v : V₂} (h : mapNodes T₁ T₂ u v st = some st') :
    PartialBijExt st.nodeBij st'.nodeBij ∧ PartialBijExt st.labelBij st'.labelBij ∧
      (∃ hu' : u ∈ st'.nodeBij.dom, st'.nodeBij.apply u hu' = v) ∧
      (u ∉ st.nodeBij.dom → unmappedNodes st'.nodeBij < unmappedNodes st.nodeBij) ∧
      (st.collections = [] → st'.collections = []) := by
  refine mapNodes_induction (fun st u v st' ↦
    PartialBijExt st.nodeBij st'.nodeBij ∧ PartialBijExt st.labelBij st'.labelBij ∧
      (∃ hu' : u ∈ st'.nodeBij.dom, st'.nodeBij.apply u hu' = v) ∧
      (u ∉ st.nodeBij.dom → unmappedNodes st'.nodeBij < unmappedNodes st.nodeBij) ∧
      (st.collections = [] → st'.collections = []))
    (fun st u v _ hNode hu _ _ ↦ by
      rw [extBijPred_def] at hNode
      exact ⟨PartialBijExt.refl _, PartialBijExt.refl _, ⟨hu, hNode.1 hu⟩,
        fun h ↦ absurd hu h, id⟩)
    (fun st _ _ _ _ hu _ st₂ h1 h2 ↦ by
      obtain ⟨_, _, hextN, hextL, ⟨hu₂, happ₂⟩, hsub, hcol₂⟩ := mapNodes_step_props h1 h2
      have hpos : 0 < unmappedNodes st.nodeBij := unmappedNodes_pos_of_notMem hu
      have hlt₂ : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij := by
        rw [hsub hu]; omega
      refine ⟨fun _ _ ↦ ⟨hextN, hextL, ⟨hu₂, happ₂⟩, fun _ ↦ hlt₂, hcol₂⟩,
        fun _ st' _ ⟨hn', hl', _, _, hcol'⟩ ↦ ?_⟩
      have hu' := hn'.mem_dom hu₂
      exact ⟨hextN.trans hn', hextL.trans hl', ⟨hu', (hn'.apply_eq hu₂ hu').trans happ₂⟩,
        fun _ ↦ hn'.unmappedNodes_le.trans_lt hlt₂, fun hcol ↦ hcol' (hcol₂ hcol)⟩)
    (fun _ _ _ _ hNode hu _ _ _ ⟨hn', hl', _, _, hcol'⟩ ↦ by
      rw [extBijPred_def] at hNode
      have hu' := hn'.mem_dom hu
      exact ⟨hn', hl', ⟨hu', (hn'.apply_eq hu hu').trans (hNode.1 hu)⟩,
        fun h ↦ absurd hu h, hcol'⟩)
    st u v st' h

/-- `mapNodes` preserves `AlgoStructInv`. -/
theorem mapNodes_structInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} {u : V₁} {v : V₂}
    (hS : AlgoStructInv T₁ T₂ st) (h : mapNodes T₁ T₂ u v st = some st') :
    AlgoStructInv T₁ T₂ st' :=
  mapNodes_induction (fun st _ _ st' ↦ AlgoStructInv T₁ T₂ st → AlgoStructInv T₁ T₂ st')
    (fun _ _ _ _ _ _ _ _ hs ↦ hs)
    (fun _ _ _ _ _ _ _ _ h1 h2 ↦
      ⟨fun _ _ hs ↦ (mapNodes_step_props h1 h2).1 hs,
       fun _ _ _ ih hs ↦ ih ((mapNodes_step_props h1 h2).1 hs)⟩)
    (fun _ _ _ _ _ _ _ _ _ ih hs ↦ ih hs) st u v st' h hS

/-- `mapNodes` preserves `AlgoUniversalConsistent`. -/
theorem mapNodes_universalConsistent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} {u : V₁} {v : V₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st) (huv : ∀ φ : TreeCiphering T₁ T₂, φ u = v)
    (h : mapNodes T₁ T₂ u v st = some st') : AlgoUniversalConsistent T₁ T₂ st' :=
  mapNodes_induction (fun st u v st' ↦
    AlgoUniversalConsistent T₁ T₂ st → (∀ φ : TreeCiphering T₁ T₂, φ u = v) →
    AlgoUniversalConsistent T₁ T₂ st')
    (fun _ _ _ _ _ _ _ _ hu _ ↦ hu)
    (fun _ u _ _ _ _ _ _ h1 h2 ↦
      ⟨fun _ _ hu huv ↦ (mapNodes_step_props h1 h2).2.1 hu huv,
       fun _ _ _ ih hu huv ↦ ih ((mapNodes_step_props h1 h2).2.1 hu huv)
         (fun φ ↦ (φ.map_parent u).trans (congrArg _ (huv φ)))⟩)
    (fun _ u _ _ _ _ _ _ _ ih hu huv ↦
      ih hu (fun φ ↦ (φ.map_parent u).trans (congrArg _ (huv φ))))
    st u v st' h hU huv

private def AlgoExecInvExcept (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (st : AlgoState V₁ V₂ α₁ α₂) (u₀ : V₁) (v₀ : V₂) : Prop :=
  (∀ (x : V₁) (hx : x ∈ st.nodeBij.dom),
    ∃ hla : T₁.label x ∈ st.labelBij.dom,
      st.labelBij.apply (T₁.label x) hla = T₂.label (st.nodeBij.apply x hx)) ∧
  (∀ (x : V₁) (hx : x ∈ st.nodeBij.dom), x ≠ u₀ →
    ∃ hpx : T₁.parent x ∈ st.nodeBij.dom,
      st.nodeBij.apply (T₁.parent x) hpx = T₂.parent (st.nodeBij.apply x hx)) ∧
  (∀ _ : u₀ ∈ st.nodeBij.dom, st.nodeBij.apply u₀ ‹_› = v₀)

private theorem mapNodes_step_execInvExcept {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st₁ st₂ : AlgoState V₁ V₂ α₁ α₂} {u u₀ : V₁} {v v₀ : V₂}
    {hNode : extBijPred u v st.nodeBij}
    {hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij}
    (h1 : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab = some st₁)
    (h2 : splitChildrenState T₁ T₂ u v st₁ = some st₂)
    (hEx : AlgoExecInvExcept T₁ T₂ st u₀ v₀)
    (hor : AlgoExecInv T₁ T₂ st ∨
      (u = T₁.parent u₀ ∧ v = T₂.parent v₀ ∧ u ∉ st.nodeBij.dom)) :
    AlgoExecInvExcept T₁ T₂ st₂ u v := by
  have hn₂ : st₂.nodeBij = extBijExtend u v st.nodeBij hNode :=
    (splitChildrenState_nodeBij_labelBij h2).1.trans (mapExtendAndDeletePair_nodeBij_labelBij h1).1
  have hl₂ : st₂.labelBij = extBijExtend (T₁.label u) (T₂.label v) st.labelBij hLab :=
    (splitChildrenState_nodeBij_labelBij h2).2.trans (mapExtendAndDeletePair_nodeBij_labelBij h1).2
  obtain ⟨_, _, hextN, hextL, ⟨hu₂, happ₂⟩, _, _⟩ := mapNodes_step_props h1 h2
  refine ⟨fun x hx ↦ ?_, fun x hx hxu ↦ ?_, fun _ ↦ happ₂⟩
  · by_cases hxu : x = u
    · subst hxu
      have hlu : T₁.label x ∈ st₂.labelBij.dom := by
        rw [hl₂, extBijExtend_dom]; exact Finset.mem_insert_self _ _
      refine ⟨hlu, ?_⟩
      rw [happ₂]; rcases st₂ with ⟨_, _, _, _⟩; dsimp only at hl₂ hlu ⊢; subst hl₂
      exact extBijExtend_apply_self (T₁.label x) (T₂.label v) st.labelBij hLab hlu
    · have hx₀ : x ∈ st.nodeBij.dom := by
        rw [hn₂, extBijExtend_dom, Finset.mem_insert] at hx; exact hx.resolve_left hxu
      obtain ⟨hla, heq⟩ := hEx.1 x hx₀
      exact ⟨hextL.mem_dom hla,
        by rw [hextL.apply_eq hla (hextL.mem_dom hla), heq, hextN.apply_eq hx₀ hx]⟩
  · have hx₀ : x ∈ st.nodeBij.dom := by
      rw [hn₂, extBijExtend_dom, Finset.mem_insert] at hx; exact hx.resolve_left hxu
    rcases hor with hE | ⟨hu_eq, hv_eq, _⟩
    · rw [algoExecInv_def] at hE
      obtain ⟨hpx, heq⟩ := hE.2 x hx₀
      exact ⟨hextN.mem_dom hpx,
        by rw [hextN.apply_eq hpx (hextN.mem_dom hpx), heq, hextN.apply_eq hx₀ hx]⟩
    · by_cases hxu₀ : x = u₀
      · subst hxu₀; refine ⟨hu_eq ▸ hu₂, ?_⟩
        rw [hextN.apply_eq hx₀ hx, hEx.2.2 hx₀, ← hv_eq]
        rcases st₂ with ⟨_, _, _, _⟩; dsimp only at hu₂ happ₂ ⊢; subst hu_eq; exact happ₂
      · obtain ⟨hpx, heq⟩ := hEx.2.1 x hx₀ hxu₀
        exact ⟨hextN.mem_dom hpx,
          by rw [hextN.apply_eq hpx (hextN.mem_dom hpx), heq, hextN.apply_eq hx₀ hx]⟩

/-- `mapNodes` preserves `AlgoExecInv`. -/
theorem mapNodes_execInv {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st st' : AlgoState V₁ V₂ α₁ α₂} {u : V₁} {v : V₂}
    (hE : AlgoExecInv T₁ T₂ st) (h : mapNodes T₁ T₂ u v st = some st') :
    AlgoExecInv T₁ T₂ st' := by
  have hmain : ∀ st u v st', mapNodes T₁ T₂ u v st = some st' →
      ∀ u₀ v₀, AlgoExecInvExcept T₁ T₂ st u₀ v₀ →
      (AlgoExecInv T₁ T₂ st ∨ (u = T₁.parent u₀ ∧ v = T₂.parent v₀ ∧ u ∉ st.nodeBij.dom)) →
      AlgoExecInv T₁ T₂ st' := by
    refine mapNodes_induction (fun st u v st' ↦
      ∀ u₀ v₀, AlgoExecInvExcept T₁ T₂ st u₀ v₀ →
      (AlgoExecInv T₁ T₂ st ∨ (u = T₁.parent u₀ ∧ v = T₂.parent v₀ ∧ u ∉ st.nodeBij.dom)) →
      AlgoExecInv T₁ T₂ st') ?_ ?_ ?_
    · rintro st u v _ _ hu _ _ _ _ _ (hE | ⟨_, _, hnot⟩)
      · exact hE
      · exact absurd hu hnot
    · intro st u v hLab hNode _ st₁ st₂ h1 h2
      refine ⟨fun hpar heq u₀ v₀ hEx hor ↦ ?_, fun hpar _ _ ih u₀ v₀ hEx hor ↦
        ih u v (mapNodes_step_execInvExcept h1 h2 hEx hor) (Or.inr ⟨rfl, rfl, hpar⟩)⟩
      have hEx₂ := mapNodes_step_execInvExcept h1 h2 hEx hor
      rw [algoExecInv_def]
      refine ⟨hEx₂.1, fun x hx ↦ ?_⟩
      by_cases hxu : x = u
      · subst hxu; exact ⟨hpar, heq.trans (congrArg T₂.parent (hEx₂.2.2 hx).symm)⟩
      · exact hEx₂.2.1 x hx hxu
    · rintro st u v _ _ hu _ _ _ ih u₀ v₀ hEx (hE | ⟨_, _, hnot⟩)
      · exact ih u₀ v₀ hEx (Or.inl hE)
      · exact absurd hu hnot
  rw [algoExecInv_def] at hE
  exact hmain st u v st' h u v
    ⟨hE.1, fun x hx _ ↦ hE.2 x hx, fun hu ↦ by
      by_contra hne
      have hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij := by
        by_contra hL; rw [mapNodes_eq] at h; simp only [hL, ↓reduceDIte] at h; cases h
      have hNode : extBijPred u v st.nodeBij := by
        by_contra hN; rw [mapNodes_eq] at h; simp only [hLab, hN, ↓reduceDIte] at h; cases h
      rw [extBijPred_def] at hNode; exact hne (hNode.1 hu)⟩
    (Or.inl ((algoExecInv_def T₁ T₂ st).mpr hE))

private theorem mapNodes_ne_none_of_consistent {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {φ : TreeCiphering T₁ T₂} :
    ∀ (m : ℕ × ℕ) (st : AlgoState V₁ V₂ α₁ α₂) (u : V₁) (v : V₂),
      (unmappedNodes st.nodeBij, if u ∈ st.nodeBij.dom then 1 else 0) = m →
      AlgoStructInv T₁ T₂ st → AlgoConsistent T₁ T₂ φ st → φ u = v →
      mapNodes T₁ T₂ u v st ≠ none := by
  intro m
  refine (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
    (C := fun m ↦ ∀ (st : AlgoState V₁ V₂ α₁ α₂) (u : V₁) (v : V₂),
      (unmappedNodes st.nodeBij, if u ∈ st.nodeBij.dom then 1 else 0) = m →
      AlgoStructInv T₁ T₂ st → AlgoConsistent T₁ T₂ φ st → φ u = v →
      mapNodes T₁ T₂ u v st ≠ none) m fun m ih st u v hm hS hC huv ↦ ?_
  have hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij :=
    hC.labelExtendsBy.extBijPred_of_eq hS.labelBij_dom_subset (T₁.labelMemAlphabet u)
      (huv ▸ φ.labelMap_label u)
  have hNode : extBijPred u v st.nodeBij :=
    extBijPred_of_extendsBy (EquivLike.injective φ) hC.nodeBij_extendsBy huv
  rw [mapNodes_eq, dite_eq_left hLab, dite_eq_left hNode]
  by_cases hu : u ∈ st.nodeBij.dom
  · rw [dite_eq_left hu]
    by_cases hpar : T₁.parent u ∈ st.nodeBij.dom
    · have heq : st.nodeBij.apply (T₁.parent u) hpar = T₂.parent v :=
        (hC.nodeBij_extendsBy.apply_eq hpar).trans
          ((φ.map_parent u).trans (congrArg T₂.parent huv))
      rw [dite_eq_left hpar]; split_ifs; exact Option.some_ne_none _
    · rw [dite_eq_right hpar]
      exact ih _ (hm ▸ mapNodes_parent_lex_lt T₁.toRootedTree u (Or.inl ⟨hu, rfl⟩) hpar)
        st (T₁.parent u) (T₂.parent v) rfl hS hC
        ((φ.map_parent u).trans (congrArg T₂.parent huv))
  · rw [dite_eq_right hu]
    have hne1 := mapExtendAndDeletePair_ne_none_of_consistent
      (hNode := hNode) (hLab := hLab) hu hS hC huv
    cases h1 : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab with
    | none => exact absurd h1 hne1
    | some st₁ =>
      dsimp only
      have hS₁ := mapExtendAndDeletePair_structInv h1 hS
      have hC₁ := mapExtendAndDeletePair_consistent h1 hS hC huv
      have hne2 := splitChildrenState_ne_none_of_consistent hC₁ huv
      cases h2 : splitChildrenState T₁ T₂ u v st₁ with
      | none => exact absurd h2 hne2
      | some st₂ =>
        dsimp only
        have hS₂ := splitChildrenState_structInv h2 hS₁
        have hC₂ := splitChildrenState_consistent h2 hC₁ huv
        by_cases hpar : T₁.parent u ∈ st₂.nodeBij.dom
        · have heq : st₂.nodeBij.apply (T₁.parent u) hpar = T₂.parent v :=
            (hC₂.nodeBij_extendsBy.apply_eq hpar).trans
              ((φ.map_parent u).trans (congrArg T₂.parent huv))
          rw [dite_eq_left hpar]; split_ifs; exact Option.some_ne_none _
        · rw [dite_eq_right hpar]
          have hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij := by
            rw [(splitChildrenState_nodeBij_labelBij h2).1,
              (mapExtendAndDeletePair_nodeBij_labelBij h1).1]
            exact unmappedNodes_extBijExtend_lt hNode hu
          exact ih _ (hm ▸ mapNodes_parent_lex_lt T₁.toRootedTree u (Or.inr hlt) hpar)
            st₂ (T₁.parent u) (T₂.parent v) rfl hS₂ hC₂
            ((φ.map_parent u).trans (congrArg T₂.parent huv))

/-- Non-failure of `mapNodes` when `T₁ ~ T₂` and every `φ : TreeCiphering T₁ T₂`
maps `u ↦ v`. -/
theorem mapNodes_ne_none_of_cipherIso {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} {u : V₁} {v : V₂}
    (hiso : CipherIso T₁ T₂) (hU : AlgoUniversalConsistent T₁ T₂ st)
    (huv : ∀ φ : TreeCiphering T₁ T₂, φ u = v) : mapNodes T₁ T₂ u v st ≠ none := by
  obtain ⟨φ⟩ := (cipherIso_def T₁ T₂).mp hiso
  exact mapNodes_ne_none_of_consistent _ st u v rfl hU.structInv (hU.consistent φ) (huv φ)

/-- Refutation soundness of `mapNodes`. -/
theorem not_cipherIso_of_mapNodes_eq_none {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {st : AlgoState V₁ V₂ α₁ α₂} {u : V₁} {v : V₂}
    (hU : AlgoUniversalConsistent T₁ T₂ st) (huv : ∀ φ : TreeCiphering T₁ T₂, φ u = v)
    (hnone : mapNodes T₁ T₂ u v st = none) : ¬CipherIso T₁ T₂ :=
  fun hiso ↦ mapNodes_ne_none_of_cipherIso hiso hU huv hnone

/-- Call counter counting every invocation of `\textsc{MapNodes}` (`algo:mapnodes`,
`article.tex:709–721`). -/
noncomputable def mapNodesCallCount (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) : ℕ :=
  1 +
    if hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij then
      if hNode : extBijPred u v st.nodeBij then
        if _hu : u ∈ st.nodeBij.dom then
          if _hpar : T₁.parent u ∈ st.nodeBij.dom then 0
          else mapNodesCallCount T₁ T₂ (T₁.parent u) (T₂.parent v) st
        else
          match _h1 : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab with
          | none => 0
          | some st₁ =>
            match _h2 : splitChildrenState T₁ T₂ u v st₁ with
            | none => 0
            | some st₂ =>
              if _hpar : T₁.parent u ∈ st₂.nodeBij.dom then 0
              else mapNodesCallCount T₁ T₂ (T₁.parent u) (T₂.parent v) st₂
      else 0
    else 0
termination_by (unmappedNodes st.nodeBij, if u ∈ st.nodeBij.dom then 1 else 0)
decreasing_by
  · exact mapNodes_parent_lex_lt T₁.toRootedTree u (Or.inl ⟨‹_›, rfl⟩) _hpar
  · have hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij := by
      rw [(splitChildrenState_nodeBij_labelBij ‹_›).1,
        (mapExtendAndDeletePair_nodeBij_labelBij ‹_›).1]
      exact unmappedNodes_extBijExtend_lt hNode ‹_›
    exact mapNodes_parent_lex_lt T₁.toRootedTree u (Or.inr hlt) _hpar

/-- Unfold lemma `mapNodesCallCount_def` for `mapNodesCallCount`. -/
theorem mapNodesCallCount_def (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) :
    mapNodesCallCount T₁ T₂ u v st =
      1 +
        if hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij then
          if hNode : extBijPred u v st.nodeBij then
            if _hu : u ∈ st.nodeBij.dom then
              if _hpar : T₁.parent u ∈ st.nodeBij.dom then 0
              else mapNodesCallCount T₁ T₂ (T₁.parent u) (T₂.parent v) st
            else
              match mapExtendAndDeletePair T₁ T₂ u v st hNode hLab with
              | none => 0
              | some st₁ =>
                match splitChildrenState T₁ T₂ u v st₁ with
                | none => 0
                | some st₂ =>
                  if _hpar : T₁.parent u ∈ st₂.nodeBij.dom then 0
                  else mapNodesCallCount T₁ T₂ (T₁.parent u) (T₂.parent v) st₂
          else 0
        else 0 := by
  conv_lhs => rw [mapNodesCallCount]
  split_ifs <;> try rfl
  cases h1 : mapExtendAndDeletePair T₁ T₂ u v st ‹_› ‹_› with
  | none => simp only
  | some st₁ =>
    dsimp only
    cases h2 : splitChildrenState T₁ T₂ u v st₁ with
    | none => simp only
    | some st₂ => simp only

/-- Every invocation of `mapNodes` performs at least one call. -/
theorem mapNodesCallCount_pos (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) :
    0 < mapNodesCallCount T₁ T₂ u v st := by
  rw [mapNodesCallCount_def]
  exact Nat.add_pos_left Nat.one_pos _

/-- **Proposition 1** (`article.tex:776–781`, unmapped-nodes bound with entry-node offset). -/
theorem mapNodesCallCount_le_unmappedNodes_add (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) :
    mapNodesCallCount T₁ T₂ u v st ≤
      unmappedNodes st.nodeBij + if u ∈ st.nodeBij.dom then 1 else 0 := by
  suffices ∀ (m : ℕ × ℕ) (st : AlgoState V₁ V₂ α₁ α₂) (u : V₁) (v : V₂),
      (unmappedNodes st.nodeBij, if u ∈ st.nodeBij.dom then 1 else 0) = m →
      mapNodesCallCount T₁ T₂ u v st ≤
        unmappedNodes st.nodeBij + if u ∈ st.nodeBij.dom then 1 else 0 from
    this _ st u v rfl
  intro m
  refine (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction
    (C := fun m ↦ ∀ (st : AlgoState V₁ V₂ α₁ α₂) (u : V₁) (v : V₂),
      (unmappedNodes st.nodeBij, if u ∈ st.nodeBij.dom then 1 else 0) = m →
      mapNodesCallCount T₁ T₂ u v st ≤
        unmappedNodes st.nodeBij + if u ∈ st.nodeBij.dom then 1 else 0)
    m fun m ih st u v hm ↦ ?_
  have h1_le : 1 ≤ unmappedNodes st.nodeBij + if u ∈ st.nodeBij.dom then 1 else 0 := by
    by_cases hu : u ∈ st.nodeBij.dom
    · simp only [hu, ↓reduceIte]; exact Nat.le_add_left 1 _
    · have hpos := unmappedNodes_pos_of_notMem hu
      simp only [hu, ↓reduceIte, Nat.add_zero]; exact hpos
  rw [mapNodesCallCount_def]
  by_cases hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij
  · rw [dite_eq_left hLab]
    by_cases hNode : extBijPred u v st.nodeBij
    · rw [dite_eq_left hNode]
      by_cases hu : u ∈ st.nodeBij.dom
      · rw [dite_eq_left hu]
        by_cases hpar : T₁.parent u ∈ st.nodeBij.dom
        · rw [dite_eq_left hpar, Nat.add_zero]; exact h1_le
        · rw [dite_eq_right hpar]
          have hrec := ih _
            (hm ▸ mapNodes_parent_lex_lt T₁.toRootedTree u (Or.inl ⟨hu, rfl⟩) hpar)
            st (T₁.parent u) (T₂.parent v) rfl
          simp only [hpar, ↓reduceIte, Nat.add_zero] at hrec
          simp only [hu, ↓reduceIte]
          omega
      · rw [dite_eq_right hu]
        cases h1 : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab with
        | none => dsimp only; rw [Nat.add_zero]; exact h1_le
        | some st₁ =>
          dsimp only
          cases h2 : splitChildrenState T₁ T₂ u v st₁ with
          | none => dsimp only; rw [Nat.add_zero]; exact h1_le
          | some st₂ =>
            dsimp only
            by_cases hpar : T₁.parent u ∈ st₂.nodeBij.dom
            · rw [dite_eq_left hpar, Nat.add_zero]; exact h1_le
            · rw [dite_eq_right hpar]
              have hpos : 0 < unmappedNodes st.nodeBij := unmappedNodes_pos_of_notMem hu
              have hsub : unmappedNodes st₂.nodeBij = unmappedNodes st.nodeBij - 1 := by
                rw [(splitChildrenState_nodeBij_labelBij h2).1,
                  (mapExtendAndDeletePair_nodeBij_labelBij h1).1]
                exact unmappedNodes_extBijExtend_eq_sub_one hNode hu
              have hlt : unmappedNodes st₂.nodeBij < unmappedNodes st.nodeBij := by omega
              have hrec := ih _
                (hm ▸ mapNodes_parent_lex_lt T₁.toRootedTree u (Or.inr hlt) hpar)
                st₂ (T₁.parent u) (T₂.parent v) rfl
              simp only [hpar, ↓reduceIte, Nat.add_zero] at hrec
              simp only [hu, ↓reduceIte, Nat.add_zero]
              omega
    · rw [dite_eq_right hNode, Nat.add_zero]; exact h1_le
  · rw [dite_eq_right hLab, Nat.add_zero]; exact h1_le

/-- **Proposition 1** (`article.tex:776–781`, unmapped-nodes bound from an unmapped entry). -/
theorem mapNodesCallCount_le_unmappedNodes (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) (hu : u ∉ st.nodeBij.dom) :
    mapNodesCallCount T₁ T₂ u v st ≤ unmappedNodes st.nodeBij := by
  have h := mapNodesCallCount_le_unmappedNodes_add T₁ T₂ u v st
  simp only [hu, ↓reduceIte, Nat.add_zero] at h
  exact h

/-- **Proposition 1** (`article.tex:776–781`, tree-size bound). -/
theorem mapNodesCallCount_le_card (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
    (u : V₁) (v : V₂) (st : AlgoState V₁ V₂ α₁ α₂) :
    mapNodesCallCount T₁ T₂ u v st ≤ Fintype.card V₁ := by
  by_cases hu : u ∈ st.nodeBij.dom
  · have h := mapNodesCallCount_le_unmappedNodes_add T₁ T₂ u v st
    simp only [hu, ↓reduceIte] at h
    have hpos : 0 < st.nodeBij.dom.card := Finset.card_pos.mpr ⟨u, hu⟩
    have hle : st.nodeBij.dom.card ≤ Fintype.card V₁ := Finset.card_le_univ st.nodeBij.dom
    rw [unmappedNodes_def] at h
    omega
  · refine (mapNodesCallCount_le_unmappedNodes T₁ T₂ u v st hu).trans ?_
    rw [unmappedNodes_def]
    exact Nat.sub_le _ _

/-- Exact call count for a successful `mapNodes` call starting from an unmapped node. -/
theorem mapNodesCallCount_eq_sub_of_some {T₁ : LabeledTree V₁ α₁} {T₂ : LabeledTree V₂ α₂}
    {u : V₁} {v : V₂} {st st' : AlgoState V₁ V₂ α₁ α₂}
    (hu : u ∉ st.nodeBij.dom) (h : mapNodes T₁ T₂ u v st = some st') :
    mapNodesCallCount T₁ T₂ u v st = unmappedNodes st.nodeBij - unmappedNodes st'.nodeBij := by
  suffices ∀ (n : ℕ) (st st' : AlgoState V₁ V₂ α₁ α₂) (u : V₁) (v : V₂),
      unmappedNodes st.nodeBij = n → u ∉ st.nodeBij.dom →
      mapNodes T₁ T₂ u v st = some st' →
      mapNodesCallCount T₁ T₂ u v st = unmappedNodes st.nodeBij - unmappedNodes st'.nodeBij from
    this (unmappedNodes st.nodeBij) st st' u v rfl hu h
  intro n
  refine Nat.strong_induction_on n fun n ih st st' u v hn hu hmap ↦ ?_
  rw [mapNodes_eq] at hmap
  rw [mapNodesCallCount_def]
  by_cases hLab : extBijPred (T₁.label u) (T₂.label v) st.labelBij
  · rw [dite_eq_left hLab] at hmap ⊢
    by_cases hNode : extBijPred u v st.nodeBij
    · rw [dite_eq_left hNode, dite_eq_right hu] at hmap ⊢
      cases h1 : mapExtendAndDeletePair T₁ T₂ u v st hNode hLab with
      | none => simp [h1] at hmap
      | some st₁ =>
        simp only [h1] at hmap ⊢
        cases h2 : splitChildrenState T₁ T₂ u v st₁ with
        | none => simp [h2] at hmap
        | some st₂ =>
          simp only [h2] at hmap ⊢
          have hpos : 0 < unmappedNodes st.nodeBij := unmappedNodes_pos_of_notMem hu
          have hsub : unmappedNodes st₂.nodeBij = unmappedNodes st.nodeBij - 1 := by
            rw [(splitChildrenState_nodeBij_labelBij h2).1,
              (mapExtendAndDeletePair_nodeBij_labelBij h1).1]
            exact unmappedNodes_extBijExtend_eq_sub_one hNode hu
          by_cases hpar : T₁.parent u ∈ st₂.nodeBij.dom
          · rw [dite_eq_left hpar] at hmap ⊢
            split_ifs at hmap
            cases Option.some.inj hmap; omega
          · rw [dite_eq_right hpar] at hmap ⊢
            have hlt_n : unmappedNodes st₂.nodeBij < n := by omega
            have hrec := ih _ hlt_n st₂ st' (T₁.parent u) (T₂.parent v) rfl hpar hmap
            have hlt_st' : unmappedNodes st'.nodeBij < unmappedNodes st₂.nodeBij :=
              (mapNodes_extends hmap).2.2.2.1 hpar
            omega
    · rw [dite_eq_right hNode] at hmap; cases hmap
  · rw [dite_eq_right hLab] at hmap; cases hmap

end OperationalMapNodes

end Papers.arxiv_2105_05685

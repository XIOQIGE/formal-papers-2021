module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.VertexIntegrity
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Basic
public import Mathlib.ModelTheory.Graph
public import CslibFrontier.Logics.SecondOrder.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Basic

/-!
# Definitions and Preliminaries for Vertex Integrity Meta-Theorems

This module formalizes Section 2 of Michael Lampis and Valia Mitsou, *Fine-grained Meta-Theorems
for Vertex Integrity* (`arXiv:2109.10333`, LMCS 2024):

* Vertex integrity `vertexIntegrity` recalled from `PaperLib.SimpleGraph.vertexIntegrity`
  (Definition 1, `vimeta.tex:265-269`).
* Graph triplets `(G, ℓ, 𝒞)` with partial vertex labelings `ℓ : ℕ → Option V` and partial vertex
  set colorings `𝒞 : ℕ → Option (Set V)`, unlabeled vertices/sets, agreement of partial functions,
  same labelings/colorings under a bijection, triplet isomorphisms, same-type sets (`def:type`),
  Observation `obs:unlabeled`, and coloring restrictions (`vimeta.tex:310-360`).
* The 3-set involution theorem (`Triplet.sameType_exists_involution_of_three`): whenever three
  pairwise disjoint sets share the same type in a triplet, any same-type automorphism can be
  upgraded to an involution automorphism, enabling the MSO swapping step without any non-adjacency
  assumption.
* MSO and FO grammar, semantics, derived connectives, quantifier counts, prenex form, and Lemma
  `lem:iso` (`Triplet.Iso.models_iff`, `vimeta.tex:362-466`).
* Interoperability bridges to Mathlib's `FirstOrder.Language.graph` and `Cslib.Logic.SO`.
-/

public section

namespace Papers.arxiv_2109_10333

open PaperLib

/-! ### Section 2.1: Vertex Integrity (Definition 1, `vimeta.tex:265-269`) -/

/-- Vertex-integrity separator predicate recalled from `PaperLib.SimpleGraph`. -/
abbrev IsVertexIntegritySeparator {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ) : Prop :=
  PaperLib.SimpleGraph.IsVertexIntegritySeparator G S k

/-- Upper bound predicate `ι(G) ≤ k` recalled from `PaperLib.SimpleGraph`. -/
abbrev HasVertexIntegrityLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  PaperLib.SimpleGraph.HasVertexIntegrityLe G k

/-- Vertex integrity `ι(G)` recalled from `PaperLib.SimpleGraph` (`vimeta.tex:265-269`). -/
noncomputable abbrev vertexIntegrity {V : Type*} (G : SimpleGraph V) : ℕ :=
  PaperLib.SimpleGraph.vertexIntegrity G

/-! ### Section 2.2: Triplets, Labelings, Colorings, and Isomorphisms (`vimeta.tex:310-360`) -/

universe u v w

/-- A labeled and colored graph triplet `(G, ℓ, 𝒞)`, where `ℓ : ℕ → Option V` maps vertex
constants `u_i` to vertices of `G` and `𝒞 : ℕ → Option (Set V)` maps set constants `D_i` to
subsets of `V`. -/
@[ext]
structure Triplet (V : Type u) where
  /-- The underlying simple graph `G`. -/
  graph : SimpleGraph V
  /-- Partial vertex labeling function `ℓ : U → V(G)`. -/
  label : ℕ → Option V
  /-- Partial vertex set coloring function `𝒞 : D → 2^{V(G)}`. -/
  color : ℕ → Option (Set V)

namespace Triplet

variable {V : Type u} {W : Type v} {X : Type w}

/-- The nowhere-defined triplet `(G, ∅, ∅)` associated to a graph `G`. -/
@[expose] def ofGraph (G : SimpleGraph V) : Triplet V :=
  ⟨G, fun _ ↦ none, fun _ ↦ none⟩

@[simp] theorem ofGraph_graph (G : SimpleGraph V) : (ofGraph G).graph = G := rfl
@[simp] theorem ofGraph_label (G : SimpleGraph V) (i : ℕ) : (ofGraph G).label i = none := rfl
@[simp] theorem ofGraph_color (G : SimpleGraph V) (i : ℕ) : (ofGraph G).color i = none := rfl

/-- Definition 2 (`vimeta.tex:310-313`): a vertex `v ∈ V(G)` is *unlabeled* if no vertex constant
`u_i` is mapped to `v`. -/
@[expose] def IsUnlabeledVertex (T : Triplet V) (v : V) : Prop :=
  ∀ i : ℕ, T.label i ≠ some v

/-- Definition 2 (`vimeta.tex:310-313`): a set of vertices `C ⊆ V(G)` is *unlabeled* if every
vertex in `C` is unlabeled. -/
@[expose] def IsUnlabeled (T : Triplet V) (C : Set V) : Prop :=
  ∀ v ∈ C, T.IsUnlabeledVertex v

/-- The nowhere-defined triplet leaves every vertex set unlabeled. -/
theorem isUnlabeled_ofGraph (G : SimpleGraph V) (C : Set V) :
    (ofGraph G).IsUnlabeled C :=
  fun _ _ _ h ↦ by simp [ofGraph] at h

/-- Definition 3 (`vimeta.tex:315-319`): two labeling functions agree on constant `u_i`. -/
@[expose] def LabelAgreeOn (ℓ₁ ℓ₂ : ℕ → Option V) (i : ℕ) : Prop :=
  ℓ₁ i = ℓ₂ i

/-- Definition 3 (`vimeta.tex:315-319`): two coloring functions agree on constant `D_i`. -/
@[expose] def ColorAgreeOn (𝒞₁ 𝒞₂ : ℕ → Option (Set V)) (i : ℕ) : Prop :=
  𝒞₁ i = 𝒞₂ i

/-- Definition 4 (`vimeta.tex:321-328`): `V(G₁)` and `V(G₂)` have the same labelings for `f`. -/
@[expose] def SameLabelings (T₁ : Triplet V) (T₂ : Triplet W) (f : V → W) : Prop :=
  ∀ i : ℕ, (T₁.label i).map f = T₂.label i

/-- Definition 4 (`vimeta.tex:321-328`): `V(G₁)` and `V(G₂)` have the same colorings for `f`. -/
@[expose] def SameColorings (T₁ : Triplet V) (T₂ : Triplet W) (f : V → W) : Prop :=
  ∀ i : ℕ, (T₁.color i).map (f '' ·) = T₂.color i

/-- Definition 5 (`vimeta.tex:330-335`): an *isomorphism* between two triplets `(G₁, ℓ₁, 𝒞₁)` and
`(G₂, ℓ₂, 𝒞₂)` is a graph isomorphism preserving labelings and colorings. -/
@[ext]
structure Iso (T₁ : Triplet V) (T₂ : Triplet W) where
  /-- The underlying graph isomorphism `f : V(G₁) ≃g V(G₂)`. -/
  toGraphIso : T₁.graph ≃g T₂.graph
  /-- Preservation of partial vertex labelings. -/
  sameLabelings : SameLabelings T₁ T₂ toGraphIso
  /-- Preservation of partial vertex set colorings. -/
  sameColorings : SameColorings T₁ T₂ toGraphIso

/-- Underlying function application of a triplet isomorphism. -/
instance {T₁ : Triplet V} {T₂ : Triplet W} : CoeFun (Iso T₁ T₂) (fun _ ↦ V → W) where
  coe f := f.toGraphIso

/-- Two triplets are *isomorphic* if there exists an isomorphism between them. -/
@[expose] def Isomorphic (T₁ : Triplet V) (T₂ : Triplet W) : Prop :=
  Nonempty (Iso T₁ T₂)

/-- The identity isomorphism of a triplet. -/
@[expose] def Iso.refl (T : Triplet V) : Iso T T where
  toGraphIso := SimpleGraph.Iso.refl
  sameLabelings := fun i ↦ by cases T.label i <;> rfl
  sameColorings := fun i ↦ by cases T.color i <;> simp

/-- The inverse of a triplet isomorphism. -/
@[expose] def Iso.symm {T₁ : Triplet V} {T₂ : Triplet W} (f : Iso T₁ T₂) : Iso T₂ T₁ where
  toGraphIso := f.toGraphIso.symm
  sameLabelings := fun i ↦ by
    have h := f.sameLabelings i
    cases h1 : T₁.label i <;> rw [h1] at h <;> simp at h <;> simp [← h]
  sameColorings := fun i ↦ by
    have h := f.sameColorings i
    cases h1 : T₁.color i <;> rw [h1] at h <;> simp at h
    · simp [← h]
    · simp only [← h, Option.map_some]
      congr 1
      ext x
      simp [Set.mem_image]

/-- Composition of triplet isomorphisms. -/
@[expose] def Iso.trans {T₁ : Triplet V} {T₂ : Triplet W} {T₃ : Triplet X}
    (f : Iso T₁ T₂) (g : Iso T₂ T₃) : Iso T₁ T₃ where
  toGraphIso := f.toGraphIso.trans g.toGraphIso
  sameLabelings := fun i ↦ by
    have hf := f.sameLabelings i
    have hg := g.sameLabelings i
    cases h1 : T₁.label i <;> rw [h1] at hf <;> simp at hf
    · simp [← hg, ← hf]
    · simp [← hg, ← hf]
  sameColorings := fun i ↦ by
    have hf := f.sameColorings i
    have hg := g.sameColorings i
    cases h1 : T₁.color i <;> rw [h1] at hf <;> simp at hf
    · simp [← hg, ← hf]
    · simp only [← hg, ← hf, Option.map_some]
      congr 1
      ext x
      simp [Set.mem_image]

/-- Updating a labeling function on constant `i` by `some v`. -/
@[expose] def updateLabel (T : Triplet V) (i : ℕ) (v : V) : Triplet V :=
  ⟨T.graph, Function.update T.label i (some v), T.color⟩

/-- Updating a coloring function on constant `i` by `some S`. -/
@[expose] def updateColor (T : Triplet V) (i : ℕ) (S : Set V) : Triplet V :=
  ⟨T.graph, T.label, Function.update T.color i (some S)⟩

@[simp] theorem updateLabel_graph (T : Triplet V) (i : ℕ) (v : V) :
    (T.updateLabel i v).graph = T.graph := rfl

@[simp] theorem updateLabel_label (T : Triplet V) (i : ℕ) (v : V) :
    (T.updateLabel i v).label = Function.update T.label i (some v) := rfl

@[simp] theorem updateLabel_color (T : Triplet V) (i : ℕ) (v : V) :
    (T.updateLabel i v).color = T.color := rfl

@[simp] theorem updateColor_graph (T : Triplet V) (i : ℕ) (S : Set V) :
    (T.updateColor i S).graph = T.graph := rfl

@[simp] theorem updateColor_label (T : Triplet V) (i : ℕ) (S : Set V) :
    (T.updateColor i S).label = T.label := rfl

@[simp] theorem updateColor_color (T : Triplet V) (i : ℕ) (S : Set V) :
    (T.updateColor i S).color = Function.update T.color i (some S) := rfl

/-- Transporting a label update across a triplet isomorphism. -/
@[expose] def Iso.updateLabel {T₁ : Triplet V} {T₂ : Triplet W} (f : Iso T₁ T₂) (i : ℕ) (v : V) :
    Iso (T₁.updateLabel i v) (T₂.updateLabel i (f v)) where
  toGraphIso := f.toGraphIso
  sameLabelings := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [Triplet.updateLabel]; rfl
    · simp only [Triplet.updateLabel, Function.update_of_ne hji]
      exact f.sameLabelings j
  sameColorings := f.sameColorings

/-- Transporting a color update across a triplet isomorphism. -/
@[expose] def Iso.updateColor {T₁ : Triplet V} {T₂ : Triplet W} (f : Iso T₁ T₂) (i : ℕ)
    (S : Set V) : Iso (T₁.updateColor i S) (T₂.updateColor i (f '' S)) where
  toGraphIso := f.toGraphIso
  sameLabelings := f.sameLabelings
  sameColorings := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp [Triplet.updateColor]; rfl
    · simp only [Triplet.updateColor, Function.update_of_ne hji]
      exact f.sameColorings j

/-- Definition 6 (`def:type`, `vimeta.tex:337-342`): two sets `C₁, C₂ ⊆ V(G)` *have the same type*
in a triplet `T` if there is an automorphism `f` of `T` mapping `C₁` onto `C₂`, `C₂` onto `C₁`,
and fixing every vertex outside `C₁ ∪ C₂`. -/
@[expose] def SameType (T : Triplet V) (C₁ C₂ : Set V) : Prop :=
  ∃ f : Iso T T, f '' C₁ = C₂ ∧ f '' C₂ = C₁ ∧ ∀ v, v ∉ C₁ ∪ C₂ → f v = v

/-- `SameType` is reflexive. -/
theorem SameType.refl (T : Triplet V) (C : Set V) : T.SameType C C :=
  ⟨Iso.refl T, Set.image_id C, Set.image_id C, fun _ _ ↦ rfl⟩

/-- `SameType` is symmetric. -/
theorem SameType.symm {T : Triplet V} {C₁ C₂ : Set V} (h : T.SameType C₁ C₂) :
    T.SameType C₂ C₁ :=
  let ⟨f, h12, h21, hfix⟩ := h
  ⟨f, h21, h12, fun v hv ↦ hfix v (by simpa [Set.union_comm] using hv)⟩

/-- Observation `obs:unlabeled` (`vimeta.tex:352-354`): two disjoint sets of the same type are
necessarily unlabeled. -/
theorem sameType_unlabeled_of_disjoint {T : Triplet V} {C₁ C₂ : Set V}
    (hdisj : Disjoint C₁ C₂) (htype : T.SameType C₁ C₂) :
    T.IsUnlabeled C₁ ∧ T.IsUnlabeled C₂ := by
  obtain ⟨f, h12, h21, -⟩ := htype
  have h1 : T.IsUnlabeled C₁ := by
    intro v hv i hi
    have hfv : f v ∈ C₂ := h12 ▸ ⟨v, hv, rfl⟩
    have hlab := f.sameLabelings i
    rw [hi] at hlab
    simp only [Option.map_some, Option.some.injEq] at hlab
    exact Set.disjoint_left.mp hdisj hv (hlab ▸ hfv)
  have h2 : T.IsUnlabeled C₂ := by
    intro v hv i hi
    have hfv : f v ∈ C₁ := h21 ▸ ⟨v, hv, rfl⟩
    have hlab := f.sameLabelings i
    rw [hi] at hlab
    simp only [Option.map_some, Option.some.injEq] at hlab
    exact Set.disjoint_right.mp hdisj hv (hlab ▸ hfv)
  exact ⟨h1, h2⟩

/-- Whenever three pairwise disjoint sets `C₁, C₂, C₃` share the same type in `T` (specifically
`C₁` and `C₂` have the same type, and `C₂` and `C₃` have the same type), the automorphism swapping
`C₁` and `C₂` can be upgraded to an *involution* automorphism swapping `C₁` and `C₂` and fixing
`V \ (C₁ ∪ C₂)`. -/
theorem sameType_exists_involution_of_three {T : Triplet V} {C₁ C₂ C₃ : Set V}
    (h12 : Disjoint C₁ C₂) (h13 : Disjoint C₁ C₃) (h23 : Disjoint C₂ C₃)
    (ht12 : T.SameType C₁ C₂) (ht23 : T.SameType C₂ C₃) :
    ∃ f : Iso T T, (∀ v, f (f v) = v) ∧ f '' C₁ = C₂ ∧ f '' C₂ = C₁ ∧
      ∀ v, v ∉ C₁ ∪ C₂ → f v = v := by
  classical
  obtain ⟨f₁₂, hf12, hf21, hfix12⟩ := ht12
  obtain ⟨f₂₃, hf23, hf32, hfix23⟩ := ht23
  have hunlab12 := sameType_unlabeled_of_disjoint h12 ⟨f₁₂, hf12, hf21, hfix12⟩
  have hmem12 : ∀ x ∈ C₁, f₁₂ x ∈ C₂ := fun x hx ↦ hf12 ▸ ⟨x, hx, rfl⟩
  have hmem21 : ∀ y ∈ C₂, f₁₂ y ∈ C₁ := fun y hy ↦ hf21 ▸ ⟨y, hy, rfl⟩
  have hmem21_symm : ∀ y ∈ C₂, f₁₂.symm y ∈ C₁ := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hf12 ▸ hy
    simpa [Iso.symm] using hx
  have hmem12_symm : ∀ x ∈ C₁, f₁₂.symm x ∈ C₂ := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := hf21 ▸ hx
    simpa [Iso.symm] using hy
  have hmem23 : ∀ y ∈ C₂, f₂₃ y ∈ C₃ := fun y hy ↦ hf23 ▸ ⟨y, hy, rfl⟩
  have hfix12_symm : ∀ v, v ∉ C₁ ∪ C₂ → f₁₂.symm v = v := fun v hv ↦ by
    exact f₁₂.toGraphIso.injective (by simpa [Iso.symm] using (hfix12 v hv).symm)
  -- Key 3-line lemma: `f₁₂²` preserves edges between `C₁` and `C₂` while fixing `C₂`!
  have hsq_adj : ∀ {u v : V}, u ∈ C₁ → v ∈ C₂ →
      (T.graph.Adj u v ↔ T.graph.Adj (f₁₂ (f₁₂ u)) v) := by
    intro u v hu hv
    have hu_not23 : u ∉ C₂ ∪ C₃ := fun h ↦
      h.elim (Set.disjoint_left.mp h12 hu) (Set.disjoint_left.mp h13 hu)
    have hf2u_not23 : f₁₂ (f₁₂ u) ∉ C₂ ∪ C₃ := by
      have hmem : f₁₂ (f₁₂ u) ∈ C₁ := hmem21 _ (hmem12 _ hu)
      exact fun h ↦ h.elim (Set.disjoint_left.mp h12 hmem) (Set.disjoint_left.mp h13 hmem)
    have hfv_not12 : f₂₃ v ∉ C₁ ∪ C₂ := by
      have hmem : f₂₃ v ∈ C₃ := hmem23 _ hv
      exact fun h ↦ h.elim (Set.disjoint_right.mp h13 hmem) (Set.disjoint_right.mp h23 hmem)
    have step1 : T.graph.Adj u v ↔ T.graph.Adj u (f₂₃ v) := by
      have := f₂₃.toGraphIso.map_rel_iff (a := u) (b := v)
      rw [hfix23 u hu_not23] at this
      exact this.symm
    have step2 : T.graph.Adj u (f₂₃ v) ↔ T.graph.Adj (f₁₂ (f₁₂ u)) (f₂₃ v) := by
      have h1 := f₁₂.toGraphIso.map_rel_iff (a := u) (b := f₂₃ v)
      have h2 := f₁₂.toGraphIso.map_rel_iff (a := f₁₂ u) (b := f₂₃ v)
      rw [hfix12 (f₂₃ v) hfv_not12] at h1 h2
      exact h1.symm.trans h2.symm
    have step3 : T.graph.Adj (f₁₂ (f₁₂ u)) (f₂₃ v) ↔ T.graph.Adj (f₁₂ (f₁₂ u)) v := by
      have := f₂₃.toGraphIso.map_rel_iff (a := f₁₂ (f₁₂ u)) (b := v)
      rw [hfix23 _ hf2u_not23] at this
      exact this
    exact step1.trans (step2.trans step3)
  let τFun : V → V := fun v ↦
    if v ∈ C₁ then f₁₂ v
    else if v ∈ C₂ then f₁₂.symm v
    else v
  have hτ_inv : ∀ v, τFun (τFun v) = v := by
    intro v
    by_cases hv1 : v ∈ C₁
    · have h2 : f₁₂ v ∈ C₂ := hmem12 _ hv1
      have hnot1 : f₁₂ v ∉ C₁ := Set.disjoint_right.mp h12 h2
      simp only [τFun, hv1, ite_true, hnot1, ite_false, h2]
      exact f₁₂.toGraphIso.symm_apply_apply v
    · by_cases hv2 : v ∈ C₂
      · have h1 : f₁₂.symm v ∈ C₁ := hmem21_symm _ hv2
        simp only [τFun, hv1, hv2, ite_false, ite_true, h1]
        exact f₁₂.toGraphIso.apply_symm_apply v
      · simp [τFun, hv1, hv2]
  have hτ_C1 : τFun '' C₁ = C₂ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [τFun, hx, ite_true]
      exact hmem12 _ hx
    · intro hy
      refine ⟨f₁₂.symm y, hmem21_symm _ hy, ?_⟩
      simp only [τFun, hmem21_symm _ hy, ite_true]
      exact f₁₂.toGraphIso.apply_symm_apply y
  have hτ_C2 : τFun '' C₂ = C₁ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy1 : y ∉ C₁ := Set.disjoint_right.mp h12 hy
      simp only [τFun, hy1, hy, ite_false, ite_true]
      exact hmem21_symm _ hy
    · intro hx
      refine ⟨f₁₂ x, hmem12 _ hx, ?_⟩
      have h2 : f₁₂ x ∈ C₂ := hmem12 _ hx
      have hnot1 : f₁₂ x ∉ C₁ := Set.disjoint_right.mp h12 h2
      simp only [τFun, hnot1, h2, ite_false, ite_true]
      exact f₁₂.toGraphIso.symm_apply_apply x
  have hτ_fix : ∀ v, v ∉ C₁ ∪ C₂ → τFun v = v := by
    intro v hv
    simp only [Set.mem_union, not_or] at hv
    simp [τFun, hv.1, hv.2]
  have hτ_adj_fwd : ∀ {u v : V}, T.graph.Adj u v → T.graph.Adj (τFun u) (τFun v) := by
    intro u v hadj
    by_cases hu1 : u ∈ C₁ <;> by_cases hv1 : v ∈ C₁
    · simp only [τFun, hu1, hv1, ite_true]
      exact f₁₂.toGraphIso.map_rel_iff.mpr hadj
    · by_cases hv2 : v ∈ C₂
      · simp only [τFun, hu1, hv1, hv2, ite_true, ite_false]
        -- `(u, v) ↔ (f₁₂ u, f₁₂ v) ↔ (f₁₂ v, f₁₂ u) ↔ (f₁₂⁻¹ v, f₁₂ u) ↔ (f₁₂ u, f₁₂⁻¹ v)`
        have h1 : T.graph.Adj (f₁₂ u) (f₁₂ v) := f₁₂.toGraphIso.map_rel_iff.mpr hadj
        have h2 : T.graph.Adj (f₁₂ v) (f₁₂ u) := h1.symm
        have h3 : T.graph.Adj (f₁₂.symm v) (f₁₂ u) := by
          have hsq := hsq_adj (hmem21_symm v hv2) (hmem12 u hu1)
          have hfeq : f₁₂ (f₁₂ (f₁₂.symm v)) = f₁₂ v := by
            rw [show f₁₂ (f₁₂.symm v) = v from f₁₂.toGraphIso.apply_symm_apply v]
          rw [hfeq] at hsq
          exact hsq.mpr h2
        exact h3.symm
      · simp only [τFun, hu1, hv1, hv2, ite_true, ite_false]
        have h := f₁₂.toGraphIso.map_rel_iff.mpr hadj
        rwa [hfix12 v (fun hv ↦ hv.elim hv1 hv2)] at h
    · by_cases hu2 : u ∈ C₂
      · simp only [τFun, hu1, hu2, hv1, ite_true, ite_false]
        have h1 : T.graph.Adj (f₁₂ v) (f₁₂ u) := f₁₂.toGraphIso.map_rel_iff.mpr hadj.symm
        have h2 : T.graph.Adj (f₁₂ u) (f₁₂ v) := h1.symm
        have hsq := hsq_adj (hmem21_symm u hu2) (hmem12 v hv1)
        have hfeq : f₁₂ (f₁₂ (f₁₂.symm u)) = f₁₂ u := by
          rw [show f₁₂ (f₁₂.symm u) = u from f₁₂.toGraphIso.apply_symm_apply u]
        rw [hfeq] at hsq
        exact hsq.mpr h2
      · simp only [τFun, hu1, hu2, hv1, ite_true, ite_false]
        have h := f₁₂.toGraphIso.map_rel_iff.mpr hadj
        rwa [hfix12 u (fun hu ↦ hu.elim hu1 hu2)] at h
    · by_cases hu2 : u ∈ C₂ <;> by_cases hv2 : v ∈ C₂
      · simp only [τFun, hu1, hu2, hv1, hv2, ite_false, ite_true]
        exact f₁₂.symm.toGraphIso.map_rel_iff.mpr hadj
      · simp only [τFun, hu1, hu2, hv1, hv2, ite_false, ite_true]
        have h := f₁₂.symm.toGraphIso.map_rel_iff.mpr hadj
        rwa [hfix12_symm v (fun hv ↦ hv.elim hv1 hv2)] at h
      · simp only [τFun, hu1, hu2, hv1, hv2, ite_false, ite_true]
        have h := f₁₂.symm.toGraphIso.map_rel_iff.mpr hadj
        rwa [hfix12_symm u (fun hu ↦ hu.elim hu1 hu2)] at h
      · simp only [τFun, hu1, hu2, hv1, hv2, ite_false]
        exact hadj
  let τGraphIso : T.graph ≃g T.graph :=
    { toFun := τFun
      invFun := τFun
      left_inv := hτ_inv
      right_inv := hτ_inv
      map_rel_iff' := fun {u v} ↦
        ⟨fun h ↦ by simpa [hτ_inv] using hτ_adj_fwd h, fun h ↦ hτ_adj_fwd h⟩ }
  have hτ_lab : SameLabelings T T τGraphIso := by
    intro i
    cases hi : T.label i with
    | none => rfl
    | some v =>
      have hv1 : v ∉ C₁ := fun hv ↦ hunlab12.1 v hv i hi
      have hv2 : v ∉ C₂ := fun hv ↦ hunlab12.2 v hv i hi
      simp [τGraphIso, τFun, hv1, hv2]
  have hτ_col : SameColorings T T τGraphIso := by
    intro i
    cases hi : T.color i with
    | none => rfl
    | some S =>
      have hS12 : f₁₂ '' S = S := by
        have h := f₁₂.sameColorings i
        rw [hi] at h
        simpa using h
      have hS12_symm : f₁₂.symm '' S = S := by
        have h := f₁₂.symm.sameColorings i
        rw [hi] at h
        simpa using h
      simp only [Option.map_some, Option.some.injEq]
      ext w
      constructor
      · rintro ⟨x, hxS, rfl⟩
        change τFun x ∈ S
        by_cases hx1 : x ∈ C₁
        · simp only [τFun, hx1, ite_true]
          exact hS12 ▸ ⟨x, hxS, rfl⟩
        · by_cases hx2 : x ∈ C₂
          · simp only [τFun, hx1, hx2, ite_false, ite_true]
            exact hS12_symm ▸ ⟨x, hxS, rfl⟩
          · simp only [τFun, hx1, hx2, ite_false]
            exact hxS
      · intro hwS
        refine ⟨τFun w, ?_, hτ_inv w⟩
        by_cases hw1 : w ∈ C₁
        · simp only [τFun, hw1, ite_true]
          exact hS12 ▸ ⟨w, hwS, rfl⟩
        · by_cases hw2 : w ∈ C₂
          · simp only [τFun, hw1, hw2, ite_false, ite_true]
            exact hS12_symm ▸ ⟨w, hwS, rfl⟩
          · simp only [τFun, hw1, hw2, ite_false]
            exact hwS
  exact ⟨⟨τGraphIso, hτ_lab, hτ_col⟩, hτ_inv, hτ_C1, hτ_C2, hτ_fix⟩

/-- Definition 7 (`vimeta.tex:356-360`): the *restriction* of a coloring function `𝒞` to
`V(G) \ C₁`, viewed on the subtype `{v : V // v ∉ C₁}`. -/
@[expose] def restrictColoring (𝒞 : ℕ → Option (Set V)) (C₁ : Set V) :
    ℕ → Option (Set {v : V // v ∉ C₁}) :=
  fun i ↦ (𝒞 i).map fun S ↦ {x : {v : V // v ∉ C₁} | x.1 ∈ S}

/-- Restricting a labeling `ℓ` to `{v : V // v ∉ C₁}` when `C₁` is unlabeled (each defined label
already lies outside `C₁`). -/
@[expose] noncomputable def restrictLabel (ℓ : ℕ → Option V) (C₁ : Set V) :
    ℕ → Option {v : V // v ∉ C₁} :=
  fun i ↦
    match ℓ i with
    | none => none
    | some v =>
      @dite _ (v ∉ C₁) (Classical.propDecidable _) (fun hv ↦ some ⟨v, hv⟩) (fun _ ↦ none)

/-- Deleting a vertex set `C₁` from a triplet `(G, ℓ, 𝒞)` produces `(G \ C₁, ℓ', 𝒞')`. -/
@[expose] noncomputable def deleteSet (T : Triplet V) (C₁ : Set V) :
    Triplet {v : V // v ∉ C₁} where
  graph := T.graph.induce C₁ᶜ
  label := restrictLabel T.label C₁
  color := restrictColoring T.color C₁

/-- Updating a coloring commutes with `deleteSet` (restricting `S` to `C₁ᶜ`). -/
theorem deleteSet_updateColor (T : Triplet V) (C₁ : Set V) (i : ℕ) (S : Set V) :
    (T.updateColor i S).deleteSet C₁ =
      (T.deleteSet C₁).updateColor i {x : {v : V // v ∉ C₁} | x.1 ∈ S} := by
  ext j
  · rfl
  · rfl
  · by_cases hji : j = i
    · subst hji; simp [deleteSet, updateColor, restrictColoring]
    · simp [deleteSet, updateColor, restrictColoring, hji]

/-- Updating a labeling at `v ∉ C₁` commutes with `deleteSet`. -/
theorem deleteSet_updateLabel (T : Triplet V) (C₁ : Set V) (i : ℕ) {v : V} (hv : v ∉ C₁) :
    (T.updateLabel i v).deleteSet C₁ =
      (T.deleteSet C₁).updateLabel i ⟨v, hv⟩ := by
  ext j
  · rfl
  · by_cases hji : j = i
    · subst hji; simp [deleteSet, updateLabel, restrictLabel, hv]
    · simp [deleteSet, updateLabel, restrictLabel, hji]
  · rfl

end Triplet

/-! ### Section 2.3: MSO and FO Grammar and Semantics (`vimeta.tex:362-418`) -/

/-- An atomic term in the MSO/FO grammar: either a variable (`x_i` or `X_i`) or a constant
(`u_i` or `D_i`). -/
inductive AtomTerm where
  /-- A bound or free variable with index `i`. -/
  | var (i : ℕ)
  /-- A constant symbol with index `i`. -/
  | const (i : ℕ)
  deriving DecidableEq, Repr

/-- An MSO₁ formula on graphs (`vimeta.tex:364`):
`φ → ∃ X. φ | ∃ x. φ | φ ∨ φ | ¬ φ | y ~ y | y = y | y ∈ Y`. -/
inductive MSOFormula where
  /-- Set membership `y ∈ Y`. -/
  | mem (y Y : AtomTerm)
  /-- Vertex equality `y₁ = y₂`. -/
  | eq (y₁ y₂ : AtomTerm)
  /-- Graph adjacency `y₁ ~ y₂`. -/
  | adj (y₁ y₂ : AtomTerm)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : MSOFormula)
  /-- Negation `¬ φ`. -/
  | neg (φ : MSOFormula)
  /-- Existential vertex quantification `∃ x_i. φ`. -/
  | existsV (i : ℕ) (φ : MSOFormula)
  /-- Existential vertex-set quantification `∃ X_i. φ`. -/
  | existsS (i : ℕ) (φ : MSOFormula)
  deriving DecidableEq, Repr

namespace MSOFormula

/-- AST depth of an MSO formula (invariant under variable-to-constant substitution). -/
@[expose] def depth : MSOFormula → ℕ
  | mem _ _ => 0
  | eq _ _ => 0
  | adj _ _ => 0
  | or φ ψ => max φ.depth ψ.depth + 1
  | neg φ => φ.depth + 1
  | existsV _ φ => φ.depth + 1
  | existsS _ φ => φ.depth + 1

/-- Substitute every free occurrence of vertex variable `x_i` by vertex constant `u_k`. -/
@[expose] def substV (i k : ℕ) : MSOFormula → MSOFormula
  | mem y Y => mem (if y = .var i then .const k else y) Y
  | eq y₁ y₂ =>
    eq (if y₁ = .var i then .const k else y₁) (if y₂ = .var i then .const k else y₂)
  | adj y₁ y₂ =>
    adj (if y₁ = .var i then .const k else y₁) (if y₂ = .var i then .const k else y₂)
  | or φ ψ => or (φ.substV i k) (ψ.substV i k)
  | neg φ => neg (φ.substV i k)
  | existsV j φ => if j = i then existsV j φ else existsV j (φ.substV i k)
  | existsS j φ => existsS j (φ.substV i k)

/-- Substitute every free occurrence of set variable `X_i` by set constant `D_k`. -/
@[expose] def substS (i k : ℕ) : MSOFormula → MSOFormula
  | mem y Y => mem y (if Y = .var i then .const k else Y)
  | eq y₁ y₂ => eq y₁ y₂
  | adj y₁ y₂ => adj y₁ y₂
  | or φ ψ => or (φ.substS i k) (ψ.substS i k)
  | neg φ => neg (φ.substS i k)
  | existsV j φ => existsV j (φ.substS i k)
  | existsS j φ => if j = i then existsS j φ else existsS j (φ.substS i k)

@[simp] theorem depth_mem (y Y : AtomTerm) : (mem y Y).depth = 0 := rfl
@[simp] theorem depth_eq (y₁ y₂ : AtomTerm) : (eq y₁ y₂).depth = 0 := rfl
@[simp] theorem depth_adj (y₁ y₂ : AtomTerm) : (adj y₁ y₂).depth = 0 := rfl
@[simp] theorem depth_or (φ ψ : MSOFormula) : (or φ ψ).depth = max φ.depth ψ.depth + 1 := rfl
@[simp] theorem depth_neg (φ : MSOFormula) : (neg φ).depth = φ.depth + 1 := rfl
@[simp] theorem depth_existsV (i : ℕ) (φ : MSOFormula) : (existsV i φ).depth = φ.depth + 1 := rfl
@[simp] theorem depth_existsS (i : ℕ) (φ : MSOFormula) : (existsS i φ).depth = φ.depth + 1 := rfl

@[simp] theorem substV_mem (i k : ℕ) (y Y : AtomTerm) :
    (mem y Y).substV i k = mem (if y = .var i then .const k else y) Y := rfl
@[simp] theorem substV_eq (i k : ℕ) (y₁ y₂ : AtomTerm) :
    (eq y₁ y₂).substV i k =
      eq (if y₁ = .var i then .const k else y₁) (if y₂ = .var i then .const k else y₂) := rfl
@[simp] theorem substV_adj (i k : ℕ) (y₁ y₂ : AtomTerm) :
    (adj y₁ y₂).substV i k =
      adj (if y₁ = .var i then .const k else y₁) (if y₂ = .var i then .const k else y₂) := rfl
@[simp] theorem substV_or (i k : ℕ) (φ ψ : MSOFormula) :
    (or φ ψ).substV i k = or (φ.substV i k) (ψ.substV i k) := rfl
@[simp] theorem substV_neg (i k : ℕ) (φ : MSOFormula) :
    (neg φ).substV i k = neg (φ.substV i k) := rfl
@[simp] theorem substV_existsV (i k j : ℕ) (φ : MSOFormula) :
    (existsV j φ).substV i k = if j = i then existsV j φ else existsV j (φ.substV i k) := rfl
@[simp] theorem substV_existsS (i k j : ℕ) (φ : MSOFormula) :
    (existsS j φ).substV i k = existsS j (φ.substV i k) := rfl

@[simp] theorem substS_mem (i k : ℕ) (y Y : AtomTerm) :
    (mem y Y).substS i k = mem y (if Y = .var i then .const k else Y) := rfl
@[simp] theorem substS_eq (i k : ℕ) (y₁ y₂ : AtomTerm) :
    (eq y₁ y₂).substS i k = eq y₁ y₂ := rfl
@[simp] theorem substS_adj (i k : ℕ) (y₁ y₂ : AtomTerm) :
    (adj y₁ y₂).substS i k = adj y₁ y₂ := rfl
@[simp] theorem substS_or (i k : ℕ) (φ ψ : MSOFormula) :
    (or φ ψ).substS i k = or (φ.substS i k) (ψ.substS i k) := rfl
@[simp] theorem substS_neg (i k : ℕ) (φ : MSOFormula) :
    (neg φ).substS i k = neg (φ.substS i k) := rfl
@[simp] theorem substS_existsV (i k j : ℕ) (φ : MSOFormula) :
    (existsV j φ).substS i k = existsV j (φ.substS i k) := rfl
@[simp] theorem substS_existsS (i k j : ℕ) (φ : MSOFormula) :
    (existsS j φ).substS i k = if j = i then existsS j φ else existsS j (φ.substS i k) := rfl

@[simp]
theorem depth_substV (i k : ℕ) (φ : MSOFormula) : (φ.substV i k).depth = φ.depth := by
  induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or φ ψ ihφ ihψ => simp [substV, depth, ihφ, ihψ]
  | neg φ ih => simp [substV, depth, ih]
  | existsV j φ ih => by_cases h : j = i <;> simp [substV, depth, h, ih]
  | existsS j φ ih => simp [substV, depth, ih]

@[simp]
theorem depth_substS (i k : ℕ) (φ : MSOFormula) : (φ.substS i k).depth = φ.depth := by
  induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or φ ψ ihφ ihψ => simp [substS, depth, ihφ, ihψ]
  | neg φ ih => simp [substS, depth, ih]
  | existsV j φ ih => simp [substS, depth, ih]
  | existsS j φ ih => by_cases h : j = i <;> simp [substS, depth, h, ih]

/-- Number of vertex (FO) quantifiers in `φ`. -/
@[expose] def foQuantifiers : MSOFormula → ℕ
  | mem _ _ | eq _ _ | adj _ _ => 0
  | or φ ψ => φ.foQuantifiers + ψ.foQuantifiers
  | neg φ => φ.foQuantifiers
  | existsV _ φ => φ.foQuantifiers + 1
  | existsS _ φ => φ.foQuantifiers

/-- Number of set (MSO) quantifiers in `φ`. -/
@[expose] def msoQuantifiers : MSOFormula → ℕ
  | mem _ _ | eq _ _ | adj _ _ => 0
  | or φ ψ => φ.msoQuantifiers + ψ.msoQuantifiers
  | neg φ => φ.msoQuantifiers
  | existsV _ φ => φ.msoQuantifiers
  | existsS _ φ => φ.msoQuantifiers + 1

/-- Total number of quantifiers in `φ`. -/
@[expose] def totalQuantifiers (φ : MSOFormula) : ℕ :=
  φ.foQuantifiers + φ.msoQuantifiers

@[simp]
theorem foQuantifiers_substV (i k : ℕ) (φ : MSOFormula) :
    (φ.substV i k).foQuantifiers = φ.foQuantifiers := by
  induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or φ ψ ihφ ihψ => simp [substV, foQuantifiers, ihφ, ihψ]
  | neg φ ih => simp [substV, foQuantifiers, ih]
  | existsV j φ ih => by_cases h : j = i <;> simp [substV, foQuantifiers, h, ih]
  | existsS j φ ih => simp [substV, foQuantifiers, ih]

@[simp]
theorem msoQuantifiers_substV (i k : ℕ) (φ : MSOFormula) :
    (φ.substV i k).msoQuantifiers = φ.msoQuantifiers := by
  induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or φ ψ ihφ ihψ => simp [substV, msoQuantifiers, ihφ, ihψ]
  | neg φ ih => simp [substV, msoQuantifiers, ih]
  | existsV j φ ih => by_cases h : j = i <;> simp [substV, msoQuantifiers, h, ih]
  | existsS j φ ih => simp [substV, msoQuantifiers, ih]

@[simp]
theorem foQuantifiers_substS (i k : ℕ) (φ : MSOFormula) :
    (φ.substS i k).foQuantifiers = φ.foQuantifiers := by
  induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or φ ψ ihφ ihψ => simp [substS, foQuantifiers, ihφ, ihψ]
  | neg φ ih => simp [substS, foQuantifiers, ih]
  | existsV j φ ih => simp [substS, foQuantifiers, ih]
  | existsS j φ ih => by_cases h : j = i <;> simp [substS, foQuantifiers, h, ih]

@[simp]
theorem msoQuantifiers_substS (i k : ℕ) (φ : MSOFormula) :
    (φ.substS i k).msoQuantifiers = φ.msoQuantifiers := by
  induction φ with
  | mem _ _ | eq _ _ | adj _ _ => rfl
  | or φ ψ ihφ ihψ => simp [substS, msoQuantifiers, ihφ, ihψ]
  | neg φ ih => simp [substS, msoQuantifiers, ih]
  | existsV j φ ih => simp [substS, msoQuantifiers, ih]
  | existsS j φ ih => by_cases h : j = i <;> simp [substS, msoQuantifiers, h, ih]

/-- A formula is *first-order (FO)* if it uses no set quantifiers or set variables
(`vimeta.tex:412`). -/
@[expose] def IsFO : MSOFormula → Prop
  | mem _ (.var _) => False
  | mem _ (.const _) => True
  | eq _ _ => True
  | adj _ _ => True
  | or φ ψ => φ.IsFO ∧ ψ.IsFO
  | neg φ => φ.IsFO
  | existsV _ φ => φ.IsFO
  | existsS _ _ => False

theorem IsFO.msoQuantifiers_eq_zero {φ : MSOFormula} (h : φ.IsFO) : φ.msoQuantifiers = 0 := by
  induction φ with
  | mem y Y => rfl
  | eq _ _ | adj _ _ => rfl
  | or φ ψ ihφ ihψ => simp [msoQuantifiers, ihφ h.1, ihψ h.2]
  | neg φ ih => exact ih h
  | existsV _ φ ih => exact ih h
  | existsS _ _ => exact h.elim

theorem IsFO.substV {φ : MSOFormula} (h : φ.IsFO) (i k : ℕ) : (φ.substV i k).IsFO := by
  induction φ with
  | mem y Y => cases Y <;> simp [MSOFormula.substV, IsFO] at h ⊢
  | eq _ _ | adj _ _ => trivial
  | or φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | neg φ ih => exact ih h
  | existsV j φ ih =>
    by_cases hji : j = i
    · simpa [MSOFormula.substV, hji] using h
    · simpa [MSOFormula.substV, hji, IsFO] using ih h
  | existsS _ _ => exact h.elim

/-- A formula is *quantifier-free* if it contains neither vertex nor set quantifiers. -/
@[expose] def IsQuantifierFree : MSOFormula → Prop
  | mem _ _ | eq _ _ | adj _ _ => True
  | or φ ψ => φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | neg φ => φ.IsQuantifierFree
  | existsV _ _ | existsS _ _ => False

/-- A formula is in *prenex form* if all quantifiers appear at the beginning (possibly interleaved
with negations, since `∀` is represented as `¬ ∃ ¬`). -/
@[expose] def IsPrenex : MSOFormula → Prop
  | mem _ _ | eq _ _ | adj _ _ => True
  | or φ ψ => φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | neg φ => φ.IsPrenex
  | existsV _ φ => φ.IsPrenex
  | existsS _ φ => φ.IsPrenex

/-- Semantics `G, ℓ, 𝒞 ⊨ φ` (`vimeta.tex:375-399`). -/
@[expose] def Models {V : Type u} (T : Triplet V) : (φ : MSOFormula) → Prop
  | mem (.const i) (.const j) =>
    ∃ v S, T.label i = some v ∧ T.color j = some S ∧ v ∈ S
  | mem _ _ => False
  | eq (.const i) (.const j) =>
    ∃ v w, T.label i = some v ∧ T.label j = some w ∧ v = w
  | eq _ _ => False
  | adj (.const i) (.const j) =>
    ∃ v w, T.label i = some v ∧ T.label j = some w ∧ T.graph.Adj v w
  | adj _ _ => False
  | or φ ψ => Models T φ ∨ Models T ψ
  | neg φ => ¬ Models T φ
  | existsV i φ => ∃ v : V, Models (T.updateLabel i v) (φ.substV i i)
  | existsS i φ => ∃ S : Set V, Models (T.updateColor i S) (φ.substS i i)
termination_by φ => φ.depth
decreasing_by
  all_goals simp [depth]

/-- Satisfaction of an MSO sentence by a graph `G` with nowhere-defined `ℓ, 𝒞`
(`vimeta.tex:405-406`). -/
@[expose] def ModelsGraph {V : Type u} (G : SimpleGraph V) (φ : MSOFormula) : Prop :=
  Models (Triplet.ofGraph G) φ

/-! #### Derived Boolean and Quantifier Connectives -/

/-- Conjunction `φ ∧ ψ := ¬ (¬ φ ∨ ¬ ψ)`. -/
@[expose] def and (φ ψ : MSOFormula) : MSOFormula :=
  neg (or (neg φ) (neg ψ))

/-- Implication `φ → ψ := ¬ φ ∨ ψ`. -/
@[expose] def imp (φ ψ : MSOFormula) : MSOFormula :=
  or (neg φ) ψ

/-- Equivalence `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def iff (φ ψ : MSOFormula) : MSOFormula :=
  and (imp φ ψ) (imp ψ φ)

/-- Universal vertex quantification `∀ x_i. φ := ¬ ∃ x_i. ¬ φ`. -/
@[expose] def forallV (i : ℕ) (φ : MSOFormula) : MSOFormula :=
  neg (existsV i (neg φ))

/-- Universal set quantification `∀ X_i. φ := ¬ ∃ X_i. ¬ φ`. -/
@[expose] def forallS (i : ℕ) (φ : MSOFormula) : MSOFormula :=
  neg (existsS i (neg φ))

/-- Vertex inequality `y₁ ≠ y₂ := ¬ (y₁ = y₂)`. -/
@[expose] def ne (y₁ y₂ : AtomTerm) : MSOFormula :=
  neg (eq y₁ y₂)

/-- Quantifier-free truth constant `⊤`. -/
@[expose] def top : MSOFormula :=
  or (eq (.const 0) (.const 0)) (neg (eq (.const 0) (.const 0)))

/-- Falsity constant `⊥ := ¬ ⊤`. -/
@[expose] def bot : MSOFormula :=
  neg top

theorem and_eq (φ ψ : MSOFormula) : and φ ψ = neg (or (neg φ) (neg ψ)) := rfl
theorem imp_eq (φ ψ : MSOFormula) : imp φ ψ = or (neg φ) ψ := rfl
theorem forallV_eq (i : ℕ) (φ : MSOFormula) : forallV i φ = neg (existsV i (neg φ)) := rfl
theorem forallS_eq (i : ℕ) (φ : MSOFormula) : forallS i φ = neg (existsS i (neg φ)) := rfl
theorem ne_eq (y₁ y₂ : AtomTerm) : ne y₁ y₂ = neg (eq y₁ y₂) := rfl
theorem top_eq : top = or (eq (.const 0) (.const 0)) (neg (eq (.const 0) (.const 0))) := rfl
theorem bot_eq : bot = neg top := rfl

@[simp] theorem depth_and (φ ψ : MSOFormula) : (and φ ψ).depth =
  max (φ.depth + 1) (ψ.depth + 1) + 2 := rfl
@[simp] theorem depth_imp (φ ψ : MSOFormula) : (imp φ ψ).depth = max (φ.depth + 1) ψ.depth + 1 :=
  rfl
@[simp] theorem depth_forallV (i : ℕ) (φ : MSOFormula) : (forallV i φ).depth = φ.depth + 3 := rfl
@[simp] theorem depth_forallS (i : ℕ) (φ : MSOFormula) : (forallS i φ).depth = φ.depth + 3 := rfl
@[simp] theorem depth_ne (y₁ y₂ : AtomTerm) : (ne y₁ y₂).depth = 1 := rfl
@[simp] theorem depth_top : top.depth = 2 := rfl
@[simp] theorem depth_bot : bot.depth = 3 := rfl

@[simp] theorem substV_and (i k : ℕ) (φ ψ : MSOFormula) :
    (and φ ψ).substV i k = and (φ.substV i k) (ψ.substV i k) := rfl
@[simp] theorem substV_imp (i k : ℕ) (φ ψ : MSOFormula) :
    (imp φ ψ).substV i k = imp (φ.substV i k) (ψ.substV i k) := rfl
@[simp] theorem substV_forallV (i k j : ℕ) (φ : MSOFormula) :
    (forallV j φ).substV i k = if j = i then forallV j φ else forallV j (φ.substV i k) := by
  by_cases h : j = i <;> simp [forallV, h]
@[simp] theorem substV_forallS (i k j : ℕ) (φ : MSOFormula) :
    (forallS j φ).substV i k = forallS j (φ.substV i k) := rfl
@[simp] theorem substV_ne (i k : ℕ) (y₁ y₂ : AtomTerm) :
    (ne y₁ y₂).substV i k =
      ne (if y₁ = .var i then .const k else y₁) (if y₂ = .var i then .const k else y₂) := rfl
@[simp] theorem substV_top (i k : ℕ) : top.substV i k = top := by simp [top]
@[simp] theorem substV_bot (i k : ℕ) : bot.substV i k = bot := by simp [bot]

@[simp] theorem substS_and (i k : ℕ) (φ ψ : MSOFormula) :
    (and φ ψ).substS i k = and (φ.substS i k) (ψ.substS i k) := rfl
@[simp] theorem substS_imp (i k : ℕ) (φ ψ : MSOFormula) :
    (imp φ ψ).substS i k = imp (φ.substS i k) (ψ.substS i k) := rfl
@[simp] theorem substS_forallV (i k j : ℕ) (φ : MSOFormula) :
    (forallV j φ).substS i k = forallV j (φ.substS i k) := rfl
@[simp] theorem substS_forallS (i k j : ℕ) (φ : MSOFormula) :
    (forallS j φ).substS i k = if j = i then forallS j φ else forallS j (φ.substS i k) := by
  by_cases h : j = i <;> simp [forallS, h]
@[simp] theorem substS_ne (i k : ℕ) (y₁ y₂ : AtomTerm) :
    (ne y₁ y₂).substS i k = ne y₁ y₂ := rfl
@[simp] theorem substS_top (i k : ℕ) : top.substS i k = top := rfl
@[simp] theorem substS_bot (i k : ℕ) : bot.substS i k = bot := rfl

@[simp] theorem isFO_mem_var (y : AtomTerm) (j : ℕ) : (mem y (.var j)).IsFO ↔ False := Iff.rfl
@[simp] theorem isFO_mem_const (y : AtomTerm) (j : ℕ) : (mem y (.const j)).IsFO ↔ True := Iff.rfl
@[simp] theorem isFO_eq (y₁ y₂ : AtomTerm) : (eq y₁ y₂).IsFO ↔ True := Iff.rfl
@[simp] theorem isFO_adj (y₁ y₂ : AtomTerm) : (adj y₁ y₂).IsFO ↔ True := Iff.rfl
theorem isFO_or (φ ψ : MSOFormula) : (or φ ψ).IsFO ↔ φ.IsFO ∧ ψ.IsFO := Iff.rfl
@[simp] theorem isFO_neg (φ : MSOFormula) : (neg φ).IsFO ↔ φ.IsFO := Iff.rfl
@[simp] theorem isFO_existsV (i : ℕ) (φ : MSOFormula) : (existsV i φ).IsFO ↔ φ.IsFO := Iff.rfl
@[simp] theorem isFO_existsS (i : ℕ) (φ : MSOFormula) : (existsS i φ).IsFO ↔ False := Iff.rfl
theorem isFO_and (φ ψ : MSOFormula) : (and φ ψ).IsFO ↔ φ.IsFO ∧ ψ.IsFO := Iff.rfl
theorem isFO_imp (φ ψ : MSOFormula) : (imp φ ψ).IsFO ↔ φ.IsFO ∧ ψ.IsFO := Iff.rfl
@[simp] theorem isFO_forallV (i : ℕ) (φ : MSOFormula) : (forallV i φ).IsFO ↔ φ.IsFO := Iff.rfl
@[simp] theorem isFO_forallS (i : ℕ) (φ : MSOFormula) : (forallS i φ).IsFO ↔ False := Iff.rfl
@[simp] theorem isFO_ne (y₁ y₂ : AtomTerm) : (ne y₁ y₂).IsFO ↔ True := Iff.rfl
@[simp] theorem isFO_top : top.IsFO := ⟨trivial, trivial⟩
@[simp] theorem isFO_bot : bot.IsFO := isFO_top

@[simp] theorem isQuantifierFree_mem (y Y : AtomTerm) : (mem y Y).IsQuantifierFree ↔ True := Iff.rfl
@[simp] theorem isQuantifierFree_eq (y₁ y₂ : AtomTerm) : (eq y₁ y₂).IsQuantifierFree ↔ True :=
  Iff.rfl
@[simp] theorem isQuantifierFree_adj (y₁ y₂ : AtomTerm) : (adj y₁ y₂).IsQuantifierFree ↔ True :=
  Iff.rfl
theorem isQuantifierFree_or (φ ψ : MSOFormula) :
    (or φ ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl
@[simp] theorem isQuantifierFree_neg (φ : MSOFormula) :
    (neg φ).IsQuantifierFree ↔ φ.IsQuantifierFree := Iff.rfl
@[simp] theorem isQuantifierFree_existsV (i : ℕ) (φ : MSOFormula) :
    (existsV i φ).IsQuantifierFree ↔ False := Iff.rfl
@[simp] theorem isQuantifierFree_existsS (i : ℕ) (φ : MSOFormula) :
    (existsS i φ).IsQuantifierFree ↔ False := Iff.rfl
@[simp] theorem isQuantifierFree_top : top.IsQuantifierFree := ⟨trivial, trivial⟩
@[simp] theorem isQuantifierFree_bot : bot.IsQuantifierFree := isQuantifierFree_top

@[simp] theorem isPrenex_mem (y Y : AtomTerm) : (mem y Y).IsPrenex ↔ True := Iff.rfl
@[simp] theorem isPrenex_eq (y₁ y₂ : AtomTerm) : (eq y₁ y₂).IsPrenex ↔ True := Iff.rfl
@[simp] theorem isPrenex_adj (y₁ y₂ : AtomTerm) : (adj y₁ y₂).IsPrenex ↔ True := Iff.rfl
theorem isPrenex_or (φ ψ : MSOFormula) :
    (or φ ψ).IsPrenex ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl
@[simp] theorem isPrenex_neg (φ : MSOFormula) : (neg φ).IsPrenex ↔ φ.IsPrenex := Iff.rfl
@[simp] theorem isPrenex_existsV (i : ℕ) (φ : MSOFormula) :
    (existsV i φ).IsPrenex ↔ φ.IsPrenex := Iff.rfl
@[simp] theorem isPrenex_existsS (i : ℕ) (φ : MSOFormula) :
    (existsS i φ).IsPrenex ↔ φ.IsPrenex := Iff.rfl
@[simp] theorem isPrenex_top : top.IsPrenex := ⟨trivial, trivial⟩
@[simp] theorem isPrenex_bot : bot.IsPrenex := isPrenex_top

@[simp]
theorem models_or {V : Type u} (T : Triplet V) (φ ψ : MSOFormula) :
    Models T (or φ ψ) ↔ Models T φ ∨ Models T ψ := by
  conv_lhs => unfold Models

@[simp]
theorem models_neg {V : Type u} (T : Triplet V) (φ : MSOFormula) :
    Models T (neg φ) ↔ ¬ Models T φ := by
  conv_lhs => unfold Models

@[simp]
theorem models_existsV {V : Type u} (T : Triplet V) (i : ℕ) (φ : MSOFormula) :
    Models T (existsV i φ) ↔ ∃ v : V, Models (T.updateLabel i v) (φ.substV i i) := by
  conv_lhs => unfold Models

@[simp]
theorem models_existsS {V : Type u} (T : Triplet V) (i : ℕ) (φ : MSOFormula) :
    Models T (existsS i φ) ↔ ∃ S : Set V, Models (T.updateColor i S) (φ.substS i i) := by
  conv_lhs => unfold Models

@[simp]
theorem models_and {V : Type u} (T : Triplet V) (φ ψ : MSOFormula) :
    Models T (and φ ψ) ↔ Models T φ ∧ Models T ψ := by
  simp only [and, models_neg, models_or]
  tauto

@[simp]
theorem models_imp {V : Type u} (T : Triplet V) (φ ψ : MSOFormula) :
    Models T (imp φ ψ) ↔ (Models T φ → Models T ψ) := by
  simp only [imp, models_or, models_neg]
  tauto

@[simp]
theorem models_iff {V : Type u} (T : Triplet V) (φ ψ : MSOFormula) :
    Models T (iff φ ψ) ↔ (Models T φ ↔ Models T ψ) := by
  simp only [iff, models_and, models_imp]
  tauto

@[simp]
theorem models_forallV {V : Type u} (T : Triplet V) (i : ℕ) (φ : MSOFormula) :
    Models T (forallV i φ) ↔ ∀ v : V, Models (T.updateLabel i v) (φ.substV i i) := by
  simp [forallV, substV]

@[simp]
theorem models_forallS {V : Type u} (T : Triplet V) (i : ℕ) (φ : MSOFormula) :
    Models T (forallS i φ) ↔ ∀ S : Set V, Models (T.updateColor i S) (φ.substS i i) := by
  simp [forallS, substS]

@[simp]
theorem models_ne {V : Type u} (T : Triplet V) (y₁ y₂ : AtomTerm) :
    Models T (ne y₁ y₂) ↔ ¬ Models T (eq y₁ y₂) := by
  simp [ne]

@[simp]
theorem models_top {V : Type u} (T : Triplet V) : Models T top := by
  simp only [top, models_or, models_neg]
  exact Classical.em _

@[simp]
theorem models_bot {V : Type u} (T : Triplet V) : ¬ Models T bot := by
  simp [bot]

/-- Conjunction of a list of formulas. -/
@[expose] def conjList : List MSOFormula → MSOFormula
  | [] => top
  | [φ] => φ
  | φ :: ψs => and φ (conjList ψs)

/-- Disjunction of a list of formulas. -/
@[expose] def disjList : List MSOFormula → MSOFormula
  | [] => bot
  | [φ] => φ
  | φ :: ψs => or φ (disjList ψs)

@[simp]
theorem models_conjList {V : Type u} (T : Triplet V) (l : List MSOFormula) :
    Models T (conjList l) ↔ ∀ φ ∈ l, Models T φ := by
  induction l with
  | nil => simp [conjList]
  | cons φ ψs ih =>
    cases ψs with
    | nil => simp [conjList]
    | cons ψ rest =>
      simp only [conjList, models_and, ih, List.mem_cons, forall_eq_or_imp]

@[simp]
theorem models_disjList {V : Type u} (T : Triplet V) (l : List MSOFormula) :
    Models T (disjList l) ↔ ∃ φ ∈ l, Models T φ := by
  induction l with
  | nil => simp [disjList]
  | cons φ ψs ih =>
    cases ψs with
    | nil => simp [disjList]
    | cons ψ rest =>
      simp only [disjList, models_or, ih, List.mem_cons, exists_eq_or_imp]

/-! ### Section 2.4: Lemma `lem:iso` (`vimeta.tex:424-466`) -/

/-- Lemma `lem:iso` (`vimeta.tex:424-427`): isomorphic triplets satisfy the same MSO formulas. -/
theorem iso_models_iff {V : Type u} {W : Type v} {T₁ : Triplet V} {T₂ : Triplet W}
    (f : Triplet.Iso T₁ T₂) (φ : MSOFormula) :
    Models T₁ φ ↔ Models T₂ φ := by
  suffices ∀ (n : ℕ) (φ : MSOFormula), φ.depth ≤ n →
      ∀ {V : Type u} {W : Type v} {T₁ : Triplet V} {T₂ : Triplet W},
        Triplet.Iso T₁ T₂ → (Models T₁ φ ↔ Models T₂ φ) from
    this φ.depth φ le_rfl f
  intro n
  induction n with
  | zero =>
    intro φ hdepth V' W' T₁' T₂' f'
    cases φ with
    | mem y Y =>
      cases y <;> cases Y
      · simp only [Models]
      · simp only [Models]
      · simp only [Models]
      · rename_i i j
        unfold Models
        constructor
        · rintro ⟨v, S, hl, hc, hvS⟩
          refine ⟨f' v, f' '' S, ?_, ?_, ⟨v, hvS, rfl⟩⟩
          · have := f'.sameLabelings i; rw [hl] at this; simpa using this.symm
          · have := f'.sameColorings j; rw [hc] at this; simpa using this.symm
        · rintro ⟨w, S', hl, hc, hwS⟩
          have hl' := f'.symm.sameLabelings i
          have hc' := f'.symm.sameColorings j
          rw [hl] at hl'; rw [hc] at hc'
          refine ⟨f'.symm w, f'.symm '' S', by simpa using hl'.symm, by simpa using hc'.symm,
            ⟨w, hwS, rfl⟩⟩
    | eq y₁ y₂ =>
      cases y₁ <;> cases y₂
      · simp only [Models]
      · simp only [Models]
      · simp only [Models]
      · rename_i i j
        unfold Models
        constructor
        · rintro ⟨v, w, hi, hj, rfl⟩
          have h1 := f'.sameLabelings i; rw [hi] at h1
          have h2 := f'.sameLabelings j; rw [hj] at h2
          exact ⟨f' v, f' v, by simpa using h1.symm, by simpa using h2.symm, rfl⟩
        · rintro ⟨v, w, hi, hj, rfl⟩
          have h1 := f'.symm.sameLabelings i; rw [hi] at h1
          have h2 := f'.symm.sameLabelings j; rw [hj] at h2
          exact ⟨f'.symm v, f'.symm v, by simpa using h1.symm, by simpa using h2.symm, rfl⟩
    | adj y₁ y₂ =>
      cases y₁ <;> cases y₂
      · simp only [Models]
      · simp only [Models]
      · simp only [Models]
      · rename_i i j
        unfold Models
        constructor
        · rintro ⟨v, w, hi, hj, hadj⟩
          have h1 := f'.sameLabelings i; rw [hi] at h1
          have h2 := f'.sameLabelings j; rw [hj] at h2
          exact ⟨f' v, f' w, by simpa using h1.symm, by simpa using h2.symm,
            f'.toGraphIso.map_rel_iff.mpr hadj⟩
        · rintro ⟨v, w, hi, hj, hadj⟩
          have h1 := f'.symm.sameLabelings i; rw [hi] at h1
          have h2 := f'.symm.sameLabelings j; rw [hj] at h2
          exact ⟨f'.symm v, f'.symm w, by simpa using h1.symm, by simpa using h2.symm,
            f'.symm.toGraphIso.map_rel_iff.mpr hadj⟩
    | or _ _ | neg _ | existsV _ _ | existsS _ _ => simp [depth] at hdepth
  | succ n ih =>
    intro φ hdepth V' W' T₁' T₂' f'
    cases φ with
    | mem _ _ | eq _ _ | adj _ _ =>
      exact ih _ (by simp [depth]) f'
    | or φ ψ =>
      simp only [depth] at hdepth
      simp only [models_or, ih φ (by omega) f', ih ψ (by omega) f']
    | neg φ =>
      simp only [depth] at hdepth
      simp only [models_neg, ih φ (by omega) f']
    | existsV i φ =>
      simp only [depth] at hdepth
      simp only [models_existsV]
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨f' v, (ih (φ.substV i i) (by simp; omega) (f'.updateLabel i v)).mp hv⟩
      · rintro ⟨w, hw⟩
        refine ⟨f'.symm w, ?_⟩
        have hstep := (ih (φ.substV i i) (by simp; omega) (f'.updateLabel i (f'.symm w))).mpr
        have hfw : f' (f'.symm w) = w := f'.toGraphIso.apply_symm_apply w
        exact hstep (by simpa [hfw] using hw)
    | existsS i φ =>
      simp only [depth] at hdepth
      simp only [models_existsS]
      constructor
      · rintro ⟨S, hS⟩
        exact ⟨f' '' S, (ih (φ.substS i i) (by simp; omega) (f'.updateColor i S)).mp hS⟩
      · rintro ⟨S', hS'⟩
        refine ⟨f'.symm '' S', ?_⟩
        have hstep := (ih (φ.substS i i) (by simp; omega) (f'.updateColor i (f'.symm '' S'))).mpr
        have hfS : f' '' (f'.symm '' S') = S' := by
          ext x
          simp only [Set.mem_image]
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
            simpa [Triplet.Iso.symm] using hz
          · intro hx
            exact ⟨f'.symm x, ⟨x, hx, rfl⟩, f'.toGraphIso.apply_symm_apply x⟩
        exact hstep (by simpa [hfS] using hS')

/-- Convenience alias: Lemma `lem:iso` (`vimeta.tex:424-427`) via `Triplet.Isomorphic`. -/
theorem Isomorphic.models_iff {V : Type u} {W : Type v} {T₁ : Triplet V} {T₂ : Triplet W}
    (h : T₁.Isomorphic T₂) (φ : MSOFormula) :
    Models T₁ φ ↔ Models T₂ φ :=
  let ⟨f⟩ := h
  iso_models_iff f φ

/-! ### Section 2.5: Bridges to Mathlib `FirstOrder.Language.graph` and `Cslib.Logic.SO` -/

/-- Translate a Mathlib `FirstOrder.Language.graph.BoundedFormula Empty n` into an FO `MSOFormula`
whose bound variables are indexed by `0, …, n - 1` (with `var j` representing De Bruijn level `j`).
-/
def ofMathlibFO :
    ∀ {n : ℕ}, FirstOrder.Language.graph.BoundedFormula Empty n → MSOFormula
  | _, .falsum => bot
  | _, .equal t₁ t₂ =>
    match t₁, t₂ with
    | .var (.inr i), .var (.inr j) => eq (.var i.1) (.var j.1)
    | _, _ => bot
  | _, .rel r ts =>
    match r, ts with
    | .adj, ts =>
      match ts 0, ts 1 with
      | .var (.inr i), .var (.inr j) => adj (.var i.1) (.var j.1)
      | _, _ => bot
  | _, .imp φ ψ => imp (ofMathlibFO φ) (ofMathlibFO ψ)
  | n, .all φ => forallV n (ofMathlibFO φ)

/-- Every translated Mathlib `FirstOrder.Language.graph` formula is an FO formula. -/
theorem isFO_ofMathlibFO {n : ℕ} (φ : FirstOrder.Language.graph.BoundedFormula Empty n) :
    (ofMathlibFO φ).IsFO := by
  induction φ with
  | falsum => simp [ofMathlibFO, bot, top, IsFO]
  | equal t₁ t₂ =>
    cases t₁ with
    | var v₁ =>
      cases v₁ with
      | inl e => exact e.elim
      | inr i =>
        cases t₂ with
        | var v₂ =>
          cases v₂ with
          | inl e => exact e.elim
          | inr j => simp [ofMathlibFO]
        | func f _ => exact f.elim
    | func f _ => exact f.elim
  | rel r ts =>
    cases r with
    | adj =>
      cases h0 : ts 0 with
      | var v₁ =>
        cases v₁ with
        | inl e => exact e.elim
        | inr i =>
          cases h1 : ts 1 with
          | var v₂ =>
            cases v₂ with
            | inl e => exact e.elim
            | inr j => simp [ofMathlibFO, h0, h1]
          | func f _ => exact f.elim
      | func f _ => exact f.elim
  | imp φ ψ ihφ ihψ => exact ⟨ihφ, ihψ⟩
  | all φ ih => exact ih

end MSOFormula

end Papers.arxiv_2109_10333

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Mohua Banerjee,
   "Topological Representation of Double Boolean Algebras", arXiv:2103.11387,
   https://arxiv.org/abs/2103.11387. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.ObjectOrientedConcept
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Core Definitions: Formal Contexts, Topological Contexts, CTSCRs, and Stone Contexts

Shared carrier structures and morphisms for the formalization of Howlader–Banerjee,
*Topological Representation of Double Boolean Algebras* (`arXiv:2103.11387`, `2021-03-21`).

## Main declarations

- `Papers.arxiv_2103_11387.Context`, `Context.compl`, `Context.subcontext`: formal contexts
  $\mathbb{K} = (G, M, R)$, complements, and subcontexts.
- `ContextHom`, `ContextHom.id`, `ContextHom.comp`, `ContextHom.IsEmbedding`, `ContextHom.IsIso`,
  `ContextHom.isoSymm`, `ContextHom.isoSymm_comp`, `ContextHom.comp_isoSymm`: context
  homomorphisms, embeddings, isomorphisms, and inverses.
- `TopContext`, `ClopenOOProtoconcept`, `ClopenOOSemiconcept`, `TopContextHom`,
  `TopContextHom.IsEmbedding`, `TopContextHom.IsIso`, `TopContextHom.IsHomeo`,
  `TopContextHom.homeoSymm`, `TopContextHomeo`: contexts on topological spaces (CTS), clopen
  object-oriented protoconcepts $\mathfrak{R}^T(\mathbb{K}^T)$ and semiconcepts
  $\mathfrak{S}^T(\mathbb{K}^T)$, CTS-homomorphisms, and CTS-homeomorphisms.
- `lowerInv`, `upperInv`, `IsRelLowerSemiContinuousAt`, `IsRelUpperSemiContinuousAt`,
  `IsRelContinuousAt`, `IsRelLowerSemiContinuous`, `IsRelUpperSemiContinuous`, `IsRelContinuous`,
  `TopContext.IsCTSCR`, `CTSCR`: continuity of binary relations (correspondences) and CTSCRs.
- `IsStoneSpace`, `TopContext.IsStoneContext`, `StoneContext`: Stone spaces (compact totally
  separated spaces) and Stone contexts.

## Source correspondence

- `main.tex` (`arXiv:2103.11387`, `2021-03-21`):
  - §2.1: `Context`, `Context.compl`, `Context.subcontext`, `ContextHom`, `ContextHom.id`,
    `ContextHom.comp`, `ContextHom.IsEmbedding`, `ContextHom.IsIso`, `ContextHom.isoSymm`
    (`Definitions`, `Proposition \ref{contx inv iso}`).
  - §4: `TopContext` (`Definition \ref{cntx on top}`), `ClopenOOProtoconcept`,
    `ClopenOOSemiconcept`, `TopContextHom`, `TopContextHom.IsEmbedding`, `TopContextHom.IsIso`,
    `TopContextHom.IsHomeo`, `TopContextHom.homeoSymm`, `TopContextHomeo`
    (`Definition \ref{hom of ctx on top}`, `Proposition \ref{invhomeo}`,
    `Definition \ref{topocxthomeo}`), `lowerInv`, `upperInv`, `IsRelLowerSemiContinuousAt`,
    `IsRelUpperSemiContinuousAt`, `IsRelContinuousAt`, `IsRelLowerSemiContinuous`,
    `IsRelUpperSemiContinuous`, `IsRelContinuous` (`Definition \ref{continuty def}`),
    `TopContext.IsCTSCR`, `CTSCR` (`Definition \ref{topcon}`).
  - §6.1: `IsStoneSpace`, `TopContext.IsStoneContext`, `StoneContext`
    (`Definition \ref{stone cxt}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11387

open Set Function Concept Order
open scoped Order.DoubleBooleanAlgebra

/-! ### Section 2.1: Formal contexts and context homomorphisms -/

/-- A formal **context** $\mathbb{K} = (G, M, R)$ consisting of an object type `Obj`, a property
type `PropCarrier`, and an incidence relation `rel : Obj → PropCarrier → Prop`. -/
@[ext]
structure Context.{u, v} where
  /-- The object set $G$. -/
  Obj : Type u
  /-- The property set $M$. -/
  PropCarrier : Type v
  /-- The incidence relation $R \subseteq G \times M$. -/
  rel : Obj → PropCarrier → Prop

namespace Context

/-- The complementary context $\mathbb{K}^c = (G, M, \neg R)$. -/
def compl (K : Context) : Context where
  Obj := K.Obj
  PropCarrier := K.PropCarrier
  rel g m := ¬ K.rel g m

@[simp, grind =] theorem compl_obj (K : Context) : K.compl.Obj = K.Obj := rfl
@[simp, grind =] theorem compl_prop (K : Context) : K.compl.PropCarrier = K.PropCarrier := rfl
@[simp, grind =] theorem compl_rel (K : Context) (g : K.Obj) (m : K.PropCarrier) :
    K.compl.rel g m ↔ ¬ K.rel g m := Iff.rfl

/-- Subcontext of `K` determined by subsets `H : Set K.Obj` and `N : Set K.PropCarrier`. -/
def subcontext (K : Context) (H : Set K.Obj) (N : Set K.PropCarrier) : Context where
  Obj := H
  PropCarrier := N
  rel g m := K.rel g.1 m.1

@[simp, grind =] theorem subcontext_rel (K : Context) (H : Set K.Obj) (N : Set K.PropCarrier)
    (g : H) (m : N) : (K.subcontext H N).rel g m ↔ K.rel g.1 m.1 := Iff.rfl

end Context

/-- A **context homomorphism** $(\alpha, \beta) : \mathbb{K}_1 \to \mathbb{K}_2$ satisfying
$g \mathrel{R_1} m \iff \alpha(g) \mathrel{R_2} \beta(m)$ for all $g, m$. -/
@[ext]
structure ContextHom (K₁ K₂ : Context) where
  /-- The map on objects $\alpha : G_1 \to G_2$. -/
  objMap : K₁.Obj → K₂.Obj
  /-- The map on properties $\beta : M_1 \to M_2$. -/
  propMap : K₁.PropCarrier → K₂.PropCarrier
  /-- Incidence preservation and reflection. -/
  map_rel_iff : ∀ g m, K₁.rel g m ↔ K₂.rel (objMap g) (propMap m)

namespace ContextHom

/-- The identity context homomorphism on `K`. -/
def id (K : Context) : ContextHom K K where
  objMap := _root_.id
  propMap := _root_.id
  map_rel_iff _ _ := Iff.rfl

@[simp, grind =] theorem id_objMap (K : Context) : (id K).objMap = _root_.id := rfl
@[simp, grind =] theorem id_propMap (K : Context) : (id K).propMap = _root_.id := rfl

/-- Componentwise composition of context homomorphisms. -/
def comp {K₁ K₂ K₃ : Context} (f₂ : ContextHom K₂ K₃) (f₁ : ContextHom K₁ K₂) :
    ContextHom K₁ K₃ where
  objMap := f₂.objMap ∘ f₁.objMap
  propMap := f₂.propMap ∘ f₁.propMap
  map_rel_iff g m := (f₁.map_rel_iff g m).trans (f₂.map_rel_iff (f₁.objMap g) (f₁.propMap m))

@[simp, grind =] theorem comp_objMap {K₁ K₂ K₃ : Context} (f₂ : ContextHom K₂ K₃)
    (f₁ : ContextHom K₁ K₂) : (f₂.comp f₁).objMap = f₂.objMap ∘ f₁.objMap := rfl
@[simp, grind =] theorem comp_propMap {K₁ K₂ K₃ : Context} (f₂ : ContextHom K₂ K₃)
    (f₁ : ContextHom K₁ K₂) : (f₂.comp f₁).propMap = f₂.propMap ∘ f₁.propMap := rfl

/-- A context homomorphism is a **context embedding** if both maps are injective. -/
def IsEmbedding {K₁ K₂ : Context} (f : ContextHom K₁ K₂) : Prop :=
  Injective f.objMap ∧ Injective f.propMap

theorem isEmbedding_iff {K₁ K₂ : Context} (f : ContextHom K₁ K₂) :
    f.IsEmbedding ↔ Injective f.objMap ∧ Injective f.propMap := Iff.rfl

/-- A context homomorphism is a **context isomorphism** if both maps are bijective. -/
def IsIso {K₁ K₂ : Context} (f : ContextHom K₁ K₂) : Prop :=
  Bijective f.objMap ∧ Bijective f.propMap

theorem isIso_iff {K₁ K₂ : Context} (f : ContextHom K₁ K₂) :
    f.IsIso ↔ Bijective f.objMap ∧ Bijective f.propMap := Iff.rfl

/-- Object equivalence associated to a context isomorphism. -/
noncomputable def objEquiv {K₁ K₂ : Context} (f : ContextHom K₁ K₂) (hf : f.IsIso) :
    K₁.Obj ≃ K₂.Obj := Equiv.ofBijective f.objMap hf.1

/-- Property equivalence associated to a context isomorphism. -/
noncomputable def propEquiv {K₁ K₂ : Context} (f : ContextHom K₁ K₂) (hf : f.IsIso) :
    K₁.PropCarrier ≃ K₂.PropCarrier := Equiv.ofBijective f.propMap hf.2

@[simp] theorem coe_objEquiv {K₁ K₂ : Context} (f : ContextHom K₁ K₂) (hf : f.IsIso) :
    ⇑(f.objEquiv hf) = f.objMap := rfl
@[simp] theorem coe_propEquiv {K₁ K₂ : Context} (f : ContextHom K₁ K₂) (hf : f.IsIso) :
    ⇑(f.propEquiv hf) = f.propMap := rfl

/-- The inverse context isomorphism $g = (\alpha^{-1}, \beta^{-1}) : \mathbb{K}_2 \to \mathbb{K}_1$
of a context isomorphism $f = (\alpha, \beta)$. -/
noncomputable def isoSymm {K₁ K₂ : Context} (f : ContextHom K₁ K₂) (hf : f.IsIso) :
    ContextHom K₂ K₁ where
  objMap := (f.objEquiv hf).symm
  propMap := (f.propEquiv hf).symm
  map_rel_iff g m := by
    have h := f.map_rel_iff ((f.objEquiv hf).symm g) ((f.propEquiv hf).symm m)
    change K₁.rel ((f.objEquiv hf).symm g) ((f.propEquiv hf).symm m) ↔
      K₂.rel ((f.objEquiv hf) ((f.objEquiv hf).symm g))
        ((f.propEquiv hf) ((f.propEquiv hf).symm m)) at h
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

/-- The inverse of a context isomorphism is a context isomorphism. -/
theorem isoSymm_isIso {K₁ K₂ : Context} (f : ContextHom K₁ K₂) (hf : f.IsIso) :
    (f.isoSymm hf).IsIso := ⟨(f.objEquiv hf).symm.bijective, (f.propEquiv hf).symm.bijective⟩

/-- Left inverse identity $f^{-1} \circ f = \mathrm{id}_{\mathbb{K}_1}$. -/
theorem isoSymm_comp {K₁ K₂ : Context} (f : ContextHom K₁ K₂) (hf : f.IsIso) :
    (f.isoSymm hf).comp f = id K₁ := by
  ext x
  · exact (f.objEquiv hf).symm_apply_apply x
  · exact (f.propEquiv hf).symm_apply_apply x

/-- Right inverse identity $f \circ f^{-1} = \mathrm{id}_{\mathbb{K}_2}$. -/
theorem comp_isoSymm {K₁ K₂ : Context} (f : ContextHom K₁ K₂) (hf : f.IsIso) :
    f.comp (f.isoSymm hf) = id K₂ := by
  ext x
  · exact (f.objEquiv hf).apply_symm_apply x
  · exact (f.propEquiv hf).apply_symm_apply x

end ContextHom

/-! ### Section 4: Contexts on topological spaces (CTS) and clopen concepts -/

/-- A **context on topological spaces** (CTS) $\mathbb{K}^T = ((G, \rho), (M, \tau), R)$ consists
of two topological spaces together with an incidence relation $R \subseteq G \times M$. -/
structure TopContext.{u, v} where
  /-- The object space $G$. -/
  Obj : Type u
  /-- The property space $M$. -/
  PropCarrier : Type v
  /-- The topology $\rho$ on objects $G$. -/
  topObj : TopologicalSpace Obj
  /-- The topology $\tau$ on properties $M$. -/
  topProp : TopologicalSpace PropCarrier
  /-- The incidence relation $R \subseteq G \times M$. -/
  rel : Obj → PropCarrier → Prop

namespace TopContext

/-- Topological space instance on the object carrier of a CTS. -/
instance instTopObj (K : TopContext) : TopologicalSpace K.Obj := K.topObj

/-- Topological space instance on the property carrier of a CTS. -/
instance instTopProp (K : TopContext) : TopologicalSpace K.PropCarrier := K.topProp

/-- Underlying formal context of a CTS. -/
def toContext (K : TopContext) : Context where
  Obj := K.Obj
  PropCarrier := K.PropCarrier
  rel := K.rel

@[simp, grind =] theorem toContext_obj (K : TopContext) : K.toContext.Obj = K.Obj := rfl
@[simp, grind =] theorem toContext_prop (K : TopContext) :
    K.toContext.PropCarrier = K.PropCarrier := rfl
@[simp, grind =] theorem toContext_rel (K : TopContext) (g : K.Obj) (m : K.PropCarrier) :
    K.toContext.rel g m ↔ K.rel g m := Iff.rfl

end TopContext

/-- A **clopen object-oriented protoconcept** $(A, B) \in \mathfrak{R}^T(\mathbb{K}^T)$ of a CTS
$\mathbb{K}^T$ is an object-oriented protoconcept whose extent $A$ and intent $B$ are clopen. -/
structure ClopenOOProtoconcept (K : TopContext) where
  /-- The underlying object-oriented protoconcept. -/
  toOOProtoconcept : ObjOrientedProtoconcept K.Obj K.PropCarrier K.rel
  /-- Clopenness of the extent $A \subseteq G$. -/
  isClopen_extent : IsClopen toOOProtoconcept.extent
  /-- Clopenness of the intent $B \subseteq M$. -/
  isClopen_intent : IsClopen toOOProtoconcept.intent

namespace ClopenOOProtoconcept

/-- The extent $A$ of a clopen object-oriented protoconcept. -/
def extent {K : TopContext} (c : ClopenOOProtoconcept K) : Set K.Obj :=
  c.toOOProtoconcept.extent

/-- The intent $B$ of a clopen object-oriented protoconcept. -/
def intent {K : TopContext} (c : ClopenOOProtoconcept K) : Set K.PropCarrier :=
  c.toOOProtoconcept.intent

@[simp, grind =] theorem extent_mk {K : TopContext}
    (p : ObjOrientedProtoconcept K.Obj K.PropCarrier K.rel) (hA hB) :
    (ClopenOOProtoconcept.mk p hA hB).extent = p.extent := rfl
@[simp, grind =] theorem intent_mk {K : TopContext}
    (p : ObjOrientedProtoconcept K.Obj K.PropCarrier K.rel) (hA hB) :
    (ClopenOOProtoconcept.mk p hA hB).intent = p.intent := rfl

/-- Two clopen object-oriented protoconcepts coincide iff their extents and intents coincide. -/
@[ext] theorem ext {K : TopContext} {c d : ClopenOOProtoconcept K}
    (hA : c.extent = d.extent) (hB : c.intent = d.intent) : c = d := by
  cases c; cases d
  have hp : _ = _ := ObjOrientedProtoconcept.ext hA hB
  subst hp; rfl

/-- Equality of clopen object-oriented protoconcepts via their underlying protoconcepts. -/
theorem toOOProtoconcept_injective {K : TopContext} :
    Injective (ClopenOOProtoconcept.toOOProtoconcept (K := K)) :=
  fun _ _ h ↦ ext (congrArg ObjOrientedProtoconcept.extent h)
    (congrArg ObjOrientedProtoconcept.intent h)

end ClopenOOProtoconcept

/-- A **clopen object-oriented semiconcept** $(A, B) \in \mathfrak{S}^T(\mathbb{K}^T)$ of a CTS
$\mathbb{K}^T$ is an object-oriented semiconcept whose extent $A$ and intent $B$ are clopen. -/
structure ClopenOOSemiconcept (K : TopContext) where
  /-- The underlying object-oriented semiconcept. -/
  toOOSemiconcept : ObjOrientedSemiconcept K.Obj K.PropCarrier K.rel
  /-- Clopenness of the extent $A \subseteq G$. -/
  isClopen_extent : IsClopen toOOSemiconcept.extent
  /-- Clopenness of the intent $B \subseteq M$. -/
  isClopen_intent : IsClopen toOOSemiconcept.intent

namespace ClopenOOSemiconcept

/-- The extent $A$ of a clopen object-oriented semiconcept. -/
def extent {K : TopContext} (c : ClopenOOSemiconcept K) : Set K.Obj :=
  c.toOOSemiconcept.extent

/-- The intent $B$ of a clopen object-oriented semiconcept. -/
def intent {K : TopContext} (c : ClopenOOSemiconcept K) : Set K.PropCarrier :=
  c.toOOSemiconcept.intent

@[simp, grind =] theorem extent_mk {K : TopContext}
    (s : ObjOrientedSemiconcept K.Obj K.PropCarrier K.rel) (hA hB) :
    (ClopenOOSemiconcept.mk s hA hB).extent = s.extent := rfl
@[simp, grind =] theorem intent_mk {K : TopContext}
    (s : ObjOrientedSemiconcept K.Obj K.PropCarrier K.rel) (hA hB) :
    (ClopenOOSemiconcept.mk s hA hB).intent = s.intent := rfl

/-- Two clopen object-oriented semiconcepts coincide iff their extents and intents coincide. -/
@[ext] theorem ext {K : TopContext} {c d : ClopenOOSemiconcept K}
    (hA : c.extent = d.extent) (hB : c.intent = d.intent) : c = d := by
  cases c; cases d
  have hs : _ = _ := ObjOrientedSemiconcept.ext hA hB
  subst hs; rfl

/-- Equality of clopen object-oriented semiconcepts via their underlying semiconcepts. -/
theorem toOOSemiconcept_injective {K : TopContext} :
    Injective (ClopenOOSemiconcept.toOOSemiconcept (K := K)) :=
  fun _ _ h ↦ ext (congrArg ObjOrientedSemiconcept.extent h)
    (congrArg ObjOrientedSemiconcept.intent h)

/-- Canonical inclusion of a clopen object-oriented semiconcept as a clopen object-oriented
protoconcept. -/
def toClopenOOProtoconcept {K : TopContext} (c : ClopenOOSemiconcept K) :
    ClopenOOProtoconcept K where
  toOOProtoconcept := c.toOOSemiconcept.toProtoconcept
  isClopen_extent := c.isClopen_extent
  isClopen_intent := c.isClopen_intent

@[simp, grind =] theorem toClopenOOProtoconcept_extent {K : TopContext}
    (c : ClopenOOSemiconcept K) : c.toClopenOOProtoconcept.extent = c.extent := rfl
@[simp, grind =] theorem toClopenOOProtoconcept_intent {K : TopContext}
    (c : ClopenOOSemiconcept K) : c.toClopenOOProtoconcept.intent = c.intent := rfl

/-- `toClopenOOProtoconcept` is injective. -/
theorem toClopenOOProtoconcept_injective {K : TopContext} :
    Injective (ClopenOOSemiconcept.toClopenOOProtoconcept (K := K)) :=
  fun _ _ h ↦ ext (congrArg ClopenOOProtoconcept.extent h)
    (congrArg ClopenOOProtoconcept.intent h)

end ClopenOOSemiconcept

/-! ### CTS-homomorphisms and CTS-homeomorphisms -/

/-- A **CTS-homomorphism** $(\alpha, \beta) : \mathbb{K}_1^T \to \mathbb{K}_2^T$ is a continuous
context homomorphism. -/
@[ext]
structure TopContextHom (K₁ K₂ : TopContext) where
  /-- The continuous map on objects $\alpha : X_1 \to X_2$. -/
  objMap : K₁.Obj → K₂.Obj
  /-- The continuous map on properties $\beta : Y_1 \to Y_2$. -/
  propMap : K₁.PropCarrier → K₂.PropCarrier
  /-- Incidence preservation and reflection. -/
  map_rel_iff : ∀ g m, K₁.rel g m ↔ K₂.rel (objMap g) (propMap m)
  /-- Continuity of $\alpha$. -/
  continuous_objMap : Continuous objMap
  /-- Continuity of $\beta$. -/
  continuous_propMap : Continuous propMap

namespace TopContextHom

/-- Underlying formal context homomorphism of a CTS-homomorphism. -/
def toContextHom {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) :
    ContextHom K₁.toContext K₂.toContext where
  objMap := f.objMap
  propMap := f.propMap
  map_rel_iff := f.map_rel_iff

@[simp, grind =] theorem toContextHom_objMap {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) :
    f.toContextHom.objMap = f.objMap := rfl
@[simp, grind =] theorem toContextHom_propMap {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) :
    f.toContextHom.propMap = f.propMap := rfl

/-- The identity CTS-homomorphism on `K`. -/
def id (K : TopContext) : TopContextHom K K where
  objMap := _root_.id
  propMap := _root_.id
  map_rel_iff _ _ := Iff.rfl
  continuous_objMap := continuous_id
  continuous_propMap := continuous_id

/-- Componentwise composition of CTS-homomorphisms. -/
def comp {K₁ K₂ K₃ : TopContext} (f₂ : TopContextHom K₂ K₃) (f₁ : TopContextHom K₁ K₂) :
    TopContextHom K₁ K₃ where
  objMap := f₂.objMap ∘ f₁.objMap
  propMap := f₂.propMap ∘ f₁.propMap
  map_rel_iff g m := (f₁.map_rel_iff g m).trans (f₂.map_rel_iff (f₁.objMap g) (f₁.propMap m))
  continuous_objMap := f₂.continuous_objMap.comp f₁.continuous_objMap
  continuous_propMap := f₂.continuous_propMap.comp f₁.continuous_propMap

/-- A CTS-homomorphism is a **CTS-embedding** if both component maps are injective. -/
def IsEmbedding {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) : Prop :=
  Injective f.objMap ∧ Injective f.propMap

theorem isEmbedding_iff {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) :
    f.IsEmbedding ↔ Injective f.objMap ∧ Injective f.propMap := Iff.rfl

/-- A CTS-homomorphism is a **CTS-isomorphism** if both component maps are bijective. -/
def IsIso {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) : Prop :=
  Bijective f.objMap ∧ Bijective f.propMap

theorem isIso_iff {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) :
    f.IsIso ↔ Bijective f.objMap ∧ Bijective f.propMap := Iff.rfl

/-- A CTS-homomorphism is a **CTS-homeomorphism** if both component maps are homeomorphisms. -/
def IsHomeo {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) : Prop :=
  (∃ e₁ : K₁.Obj ≃ₜ K₂.Obj, ⇑e₁ = f.objMap) ∧
  (∃ e₂ : K₁.PropCarrier ≃ₜ K₂.PropCarrier, ⇑e₂ = f.propMap)

theorem isHomeo_iff {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) :
    f.IsHomeo ↔ (∃ e₁ : K₁.Obj ≃ₜ K₂.Obj, ⇑e₁ = f.objMap) ∧
      (∃ e₂ : K₁.PropCarrier ≃ₜ K₂.PropCarrier, ⇑e₂ = f.propMap) := Iff.rfl

/-- Every CTS-homeomorphism is a CTS-isomorphism. -/
theorem IsHomeo.isIso {K₁ K₂ : TopContext} {f : TopContextHom K₁ K₂} (hf : f.IsHomeo) :
    f.IsIso := by
  rcases hf with ⟨⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩
  exact ⟨h₁ ▸ e₁.bijective, h₂ ▸ e₂.bijective⟩

/-- The inverse CTS-homeomorphism $(\alpha^{-1}, \beta^{-1}) : \mathbb{K}_2^T \to \mathbb{K}_1^T$
of a CTS-homeomorphism $f = (\alpha, \beta)$. -/
noncomputable def homeoSymm {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) (hf : f.IsHomeo) :
    TopContextHom K₂ K₁ :=
  let e₁ := hf.1.choose
  let he₁ : ⇑e₁ = f.objMap := hf.1.choose_spec
  let e₂ := hf.2.choose
  let he₂ : ⇑e₂ = f.propMap := hf.2.choose_spec
  { objMap := e₁.symm
    propMap := e₂.symm
    map_rel_iff := fun g m ↦ by
      have h := f.map_rel_iff (e₁.symm g) (e₂.symm m)
      rw [← he₁, ← he₂, e₁.apply_symm_apply, e₂.apply_symm_apply] at h
      exact h.symm
    continuous_objMap := e₁.symm.continuous
    continuous_propMap := e₂.symm.continuous }

/-- The inverse of a CTS-homeomorphism is a CTS-homeomorphism. -/
theorem homeoSymm_isHomeo {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) (hf : f.IsHomeo) :
    (f.homeoSymm hf).IsHomeo :=
  ⟨⟨hf.1.choose.symm, rfl⟩, ⟨hf.2.choose.symm, rfl⟩⟩

/-- Left inverse identity for `homeoSymm`. -/
theorem homeoSymm_comp {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) (hf : f.IsHomeo) :
    (f.homeoSymm hf).comp f = id K₁ := by
  ext x
  · change hf.1.choose.symm (f.objMap x) = x
    rw [← congrFun hf.1.choose_spec x]
    exact hf.1.choose.symm_apply_apply x
  · change hf.2.choose.symm (f.propMap x) = x
    rw [← congrFun hf.2.choose_spec x]
    exact hf.2.choose.symm_apply_apply x

/-- Right inverse identity for `homeoSymm`. -/
theorem comp_homeoSymm {K₁ K₂ : TopContext} (f : TopContextHom K₁ K₂) (hf : f.IsHomeo) :
    f.comp (f.homeoSymm hf) = id K₂ := by
  ext x
  · change f.objMap (hf.1.choose.symm x) = x
    rw [← congrFun hf.1.choose_spec (hf.1.choose.symm x)]
    exact hf.1.choose.apply_symm_apply x
  · change f.propMap (hf.2.choose.symm x) = x
    rw [← congrFun hf.2.choose_spec (hf.2.choose.symm x)]
    exact hf.2.choose.apply_symm_apply x

end TopContextHom

/-- A bundled **CTS-homeomorphism** (or **CTSCR-homeomorphism**) between two CTSs, pairing
homeomorphisms $\alpha : X_1 \simeq_t X_2$ and $\beta : Y_1 \simeq_t Y_2$ that preserve and
reflect the incidence relation. -/
structure TopContextHomeo (K₁ K₂ : TopContext) where
  /-- The homeomorphism on object spaces $\alpha : X_1 \simeq_t X_2$. -/
  objHomeo : K₁.Obj ≃ₜ K₂.Obj
  /-- The homeomorphism on property spaces $\beta : Y_1 \simeq_t Y_2$. -/
  propHomeo : K₁.PropCarrier ≃ₜ K₂.PropCarrier
  /-- Incidence preservation and reflection. -/
  map_rel_iff : ∀ g m, K₁.rel g m ↔ K₂.rel (objHomeo g) (propHomeo m)

namespace TopContextHomeo

/-- Two bundled CTS-homeomorphisms coincide iff their component maps agree pointwise. -/
@[ext] theorem ext {K₁ K₂ : TopContext} {f₁ f₂ : TopContextHomeo K₁ K₂}
    (h₁ : ∀ g, f₁.objHomeo g = f₂.objHomeo g)
    (h₂ : ∀ m, f₁.propHomeo m = f₂.propHomeo m) : f₁ = f₂ := by
  cases f₁; cases f₂
  have he₁ : _ = _ := Homeomorph.ext h₁
  have he₂ : _ = _ := Homeomorph.ext h₂
  subst he₁; subst he₂; rfl

/-- Coercion from a bundled CTS-homeomorphism to a `TopContextHom`. -/
def toTopContextHom {K₁ K₂ : TopContext} (f : TopContextHomeo K₁ K₂) :
    TopContextHom K₁ K₂ where
  objMap := f.objHomeo
  propMap := f.propHomeo
  map_rel_iff := f.map_rel_iff
  continuous_objMap := f.objHomeo.continuous
  continuous_propMap := f.propHomeo.continuous

/-- Every bundled CTS-homeomorphism satisfies `TopContextHom.IsHomeo`. -/
theorem toTopContextHom_isHomeo {K₁ K₂ : TopContext} (f : TopContextHomeo K₁ K₂) :
    f.toTopContextHom.IsHomeo := ⟨⟨f.objHomeo, rfl⟩, ⟨f.propHomeo, rfl⟩⟩

/-- Underlying context isomorphism of a bundled CTS-homeomorphism. -/
def toContextHom {K₁ K₂ : TopContext} (f : TopContextHomeo K₁ K₂) :
    ContextHom K₁.toContext K₂.toContext := f.toTopContextHom.toContextHom

/-- The underlying `ContextHom` of a CTS-homeomorphism is a context isomorphism. -/
theorem toContextHom_isIso {K₁ K₂ : TopContext} (f : TopContextHomeo K₁ K₂) :
    f.toContextHom.IsIso := ⟨f.objHomeo.bijective, f.propHomeo.bijective⟩

/-- Identity CTS-homeomorphism. -/
def refl (K : TopContext) : TopContextHomeo K K where
  objHomeo := Homeomorph.refl K.Obj
  propHomeo := Homeomorph.refl K.PropCarrier
  map_rel_iff _ _ := Iff.rfl

@[simp, grind =] theorem refl_objHomeo (K : TopContext) :
    (refl K).objHomeo = Homeomorph.refl K.Obj := rfl
@[simp, grind =] theorem refl_propHomeo (K : TopContext) :
    (refl K).propHomeo = Homeomorph.refl K.PropCarrier := rfl

/-- Inverse CTS-homeomorphism. -/
def symm {K₁ K₂ : TopContext} (f : TopContextHomeo K₁ K₂) : TopContextHomeo K₂ K₁ where
  objHomeo := f.objHomeo.symm
  propHomeo := f.propHomeo.symm
  map_rel_iff g m := by
    have h := f.map_rel_iff (f.objHomeo.symm g) (f.propHomeo.symm m)
    rw [f.objHomeo.apply_symm_apply, f.propHomeo.apply_symm_apply] at h
    exact h.symm

@[simp, grind =] theorem symm_objHomeo {K₁ K₂ : TopContext} (f : TopContextHomeo K₁ K₂) :
    f.symm.objHomeo = f.objHomeo.symm := rfl
@[simp, grind =] theorem symm_propHomeo {K₁ K₂ : TopContext} (f : TopContextHomeo K₁ K₂) :
    f.symm.propHomeo = f.propHomeo.symm := rfl

/-- Composition of CTS-homeomorphisms (`f₁` followed by `f₂`). -/
def trans {K₁ K₂ K₃ : TopContext} (f₁ : TopContextHomeo K₁ K₂) (f₂ : TopContextHomeo K₂ K₃) :
    TopContextHomeo K₁ K₃ where
  objHomeo := f₁.objHomeo.trans f₂.objHomeo
  propHomeo := f₁.propHomeo.trans f₂.propHomeo
  map_rel_iff g m :=
    (f₁.map_rel_iff g m).trans (f₂.map_rel_iff (f₁.objHomeo g) (f₁.propHomeo m))

@[simp, grind =] theorem trans_objHomeo {K₁ K₂ K₃ : TopContext} (f₁ : TopContextHomeo K₁ K₂)
    (f₂ : TopContextHomeo K₂ K₃) : (f₁.trans f₂).objHomeo = f₁.objHomeo.trans f₂.objHomeo := rfl
@[simp, grind =] theorem trans_propHomeo {K₁ K₂ K₃ : TopContext} (f₁ : TopContextHomeo K₁ K₂)
    (f₂ : TopContextHomeo K₂ K₃) : (f₁.trans f₂).propHomeo = f₁.propHomeo.trans f₂.propHomeo := rfl

end TopContextHomeo

/-! ### Correspondence continuity and CTSCRs -/

section CorrespondenceContinuity

variable {X Y : Type*}

/-- Lower inverse $R^-(B) = \{x \in X \mid R(x) \cap B \neq \emptyset\}$ of a relation $R$. -/
def lowerInv (R : X → Y → Prop) (B : Set Y) : Set X :=
  { x : X | ({ y : Y | R x y } ∩ B).Nonempty }

/-- Upper inverse $R^+(B) = \{x \in X \mid R(x) \subseteq B\}$ of a relation $R$. -/
def upperInv (R : X → Y → Prop) (B : Set Y) : Set X :=
  { x : X | { y : Y | R x y } ⊆ B }

theorem lowerInv_def (R : X → Y → Prop) (B : Set Y) :
    lowerInv R B = { x : X | ({ y : Y | R x y } ∩ B).Nonempty } := rfl
theorem upperInv_def (R : X → Y → Prop) (B : Set Y) :
    upperInv R B = { x : X | { y : Y | R x y } ⊆ B } := rfl

@[simp, grind =] theorem mem_lowerInv_iff {R : X → Y → Prop} {B : Set Y} {x : X} :
    x ∈ lowerInv R B ↔ ∃ y ∈ B, R x y := by
  simp only [lowerInv, mem_ofPred_eq, Set.Nonempty, mem_inter_iff]
  exact ⟨fun ⟨y, hxy, hy⟩ ↦ ⟨y, hy, hxy⟩, fun ⟨y, hy, hxy⟩ ↦ ⟨y, hxy, hy⟩⟩

@[simp, grind =] theorem mem_upperInv_iff {R : X → Y → Prop} {B : Set Y} {x : X} :
    x ∈ upperInv R B ↔ ∀ y, R x y → y ∈ B := Iff.rfl

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- A relation $R \subseteq X \times Y$ (viewed as the correspondence
$x \mapsto \{y \mid R\,x\,y\}$) is **lower semi-continuous at** $x_0 \in X$ iff it is
`LowerHemicontinuousAt`: for every open $O \subseteq Y$ meeting $R(x_0)$, there is a neighborhood
$U \in \mathcal{N}(x_0)$ such that $R(x)$ meets $O$ for every $x \in U$. -/
abbrev IsRelLowerSemiContinuousAt (R : X → Y → Prop) (x₀ : X) : Prop :=
  LowerHemicontinuousAt (fun x ↦ { y : Y | R x y }) x₀

/-- A relation $R \subseteq X \times Y$ (viewed as the correspondence
$x \mapsto \{y \mid R\,x\,y\}$) is **upper semi-continuous at** $x_0 \in X$ iff it is
`UpperHemicontinuousAt`: for every open $O \subseteq Y$ containing $R(x_0)$, there is a
neighborhood $U \in \mathcal{N}(x_0)$ such that $R(x) \subseteq O$ for every $x \in U$. -/
abbrev IsRelUpperSemiContinuousAt (R : X → Y → Prop) (x₀ : X) : Prop :=
  UpperHemicontinuousAt (fun x ↦ { y : Y | R x y }) x₀

/-- A relation $R \subseteq X \times Y$ is **continuous at** $x_0 \in X$ if it is both lower and
upper semi-continuous at $x_0$. -/
def IsRelContinuousAt (R : X → Y → Prop) (x₀ : X) : Prop :=
  IsRelLowerSemiContinuousAt R x₀ ∧ IsRelUpperSemiContinuousAt R x₀

/-- A relation $R \subseteq X \times Y$ is **lower semi-continuous** on $X$ iff its correspondence
$x \mapsto \{y \mid R\,x\,y\}$ is `LowerHemicontinuous` (equivalently, lower semi-continuous at
every $x \in X$). -/
abbrev IsRelLowerSemiContinuous (R : X → Y → Prop) : Prop :=
  LowerHemicontinuous (fun x ↦ { y : Y | R x y })

/-- A relation $R \subseteq X \times Y$ is **upper semi-continuous** on $X$ iff its correspondence
$x \mapsto \{y \mid R\,x\,y\}$ is `UpperHemicontinuous` (equivalently, upper semi-continuous at
every $x \in X$). -/
abbrev IsRelUpperSemiContinuous (R : X → Y → Prop) : Prop :=
  UpperHemicontinuous (fun x ↦ { y : Y | R x y })

/-- A relation $R \subseteq X \times Y$ is **continuous** on $X$ if it is both lower and upper
semi-continuous on $X$. -/
def IsRelContinuous (R : X → Y → Prop) : Prop :=
  IsRelLowerSemiContinuous R ∧ IsRelUpperSemiContinuous R

/-- Pointwise neighborhood characterization of `IsRelLowerSemiContinuousAt`. -/
theorem isRelLowerSemiContinuousAt_iff {R : X → Y → Prop} {x₀ : X} :
    IsRelLowerSemiContinuousAt R x₀ ↔
      ∀ O : Set Y, IsOpen O → ({ y : Y | R x₀ y } ∩ O).Nonempty →
        ∃ U ∈ nhds x₀, ∀ x ∈ U, ({ y : Y | R x y } ∩ O).Nonempty := by
  simp only [IsRelLowerSemiContinuousAt, lowerHemicontinuousAt_iff,
    Filter.eventually_iff_exists_mem]

/-- Pointwise neighborhood characterization of `IsRelUpperSemiContinuousAt`. -/
theorem isRelUpperSemiContinuousAt_iff {R : X → Y → Prop} {x₀ : X} :
    IsRelUpperSemiContinuousAt R x₀ ↔
      ∀ O : Set Y, IsOpen O → ({ y : Y | R x₀ y } ⊆ O) →
        ∃ U ∈ nhds x₀, ∀ x ∈ U, { y : Y | R x y } ⊆ O := by
  simp only [IsRelUpperSemiContinuousAt, upperHemicontinuousAt_iff_forall_isOpen,
    Filter.eventually_iff_exists_mem]

/-- Global lower semi-continuity holds iff pointwise lower semi-continuity holds at every point. -/
theorem isRelLowerSemiContinuous_iff_forall {R : X → Y → Prop} :
    IsRelLowerSemiContinuous R ↔ ∀ x : X, IsRelLowerSemiContinuousAt R x :=
  lowerHemicontinuous_iff

/-- Global upper semi-continuity holds iff pointwise upper semi-continuity holds at every point. -/
theorem isRelUpperSemiContinuous_iff_forall {R : X → Y → Prop} :
    IsRelUpperSemiContinuous R ↔ ∀ x : X, IsRelUpperSemiContinuousAt R x :=
  upperHemicontinuous_iff

end CorrespondenceContinuity

/-- A CTS $\mathbb{K}^T = ((G, \rho), (M, \tau), R)$ is a **CTSCR** (context on topological spaces
with continuous relations) if both $R$ and $R^{-1}$ are continuous. -/
def TopContext.IsCTSCR (K : TopContext) : Prop :=
  IsRelContinuous K.rel ∧ IsRelContinuous (Function.swap K.rel)

theorem TopContext.isCTSCR_iff (K : TopContext) :
    K.IsCTSCR ↔ IsRelContinuous K.rel ∧ IsRelContinuous (Function.swap K.rel) := Iff.rfl

/-- Bundled **CTSCR** (context on topological spaces with continuous relations). -/
structure CTSCR.{u, v} extends TopContext.{u, v} where
  /-- Both $R$ and $R^{-1}$ are continuous relations. -/
  isCTSCR : toTopContext.IsCTSCR

/-! ### Section 6.1: Stone spaces and Stone contexts -/

/-- A topological space is a **Stone space** if it is compact and totally separated (for any
distinct $x, y$, there exists a clopen set containing $x$ and omitting $y$). -/
def IsStoneSpace (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ TotallySeparatedSpace X

theorem isStoneSpace_iff (X : Type*) [TopologicalSpace X] :
    IsStoneSpace X ↔ CompactSpace X ∧ TotallySeparatedSpace X := Iff.rfl

/-- Every Stone space is Hausdorff (`T2Space`). -/
theorem IsStoneSpace.t2Space {X : Type*} [TopologicalSpace X] (h : IsStoneSpace X) : T2Space X := by
  have : TotallySeparatedSpace X := h.2
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨U, hUcl, hxU, hyU⟩ := exists_isClopen_of_totally_separated hxy
  exact ⟨U, Uᶜ, hUcl.isOpen, hUcl.isClosed.isOpen_compl, hxU, hyU, disjoint_compl_right⟩

/-- Every Stone space is totally disconnected (`TotallyDisconnectedSpace`). -/
theorem IsStoneSpace.totallyDisconnectedSpace {X : Type*} [TopologicalSpace X]
    (h : IsStoneSpace X) : TotallyDisconnectedSpace X := by
  have : TotallySeparatedSpace X := h.2
  infer_instance

/-- A CTS $\mathbb{K}^T$ is a **Stone context** if it is a CTSCR whose object and property spaces
are Stone spaces and whose incidence relation satisfies the clopen semiconcept separation
condition: $g \mathrel{R} m$ whenever $m \in B \implies g \in A$ for all
$(A, B) \in \mathfrak{S}^T(\mathbb{K}^T)$. -/
def TopContext.IsStoneContext (K : TopContext) : Prop :=
  K.IsCTSCR ∧
  IsStoneSpace K.Obj ∧
  IsStoneSpace K.PropCarrier ∧
  ∀ (g : K.Obj) (m : K.PropCarrier),
    (∀ c : ClopenOOSemiconcept K, m ∈ c.intent → g ∈ c.extent) → K.rel g m

theorem TopContext.isStoneContext_iff (K : TopContext) :
    K.IsStoneContext ↔ K.IsCTSCR ∧ IsStoneSpace K.Obj ∧ IsStoneSpace K.PropCarrier ∧
      ∀ (g : K.Obj) (m : K.PropCarrier),
        (∀ c : ClopenOOSemiconcept K, m ∈ c.intent → g ∈ c.extent) → K.rel g m := Iff.rfl

/-- Bundled **Stone context**, object of the category `Scxt`. -/
structure StoneContext.{u, v} extends CTSCR.{u, v} where
  /-- Compactness of the object space $G$. -/
  compactObj : CompactSpace Obj
  /-- Total separatedness of the object space $G$. -/
  totallySeparatedObj : TotallySeparatedSpace Obj
  /-- Compactness of the property space $M$. -/
  compactProp : CompactSpace PropCarrier
  /-- Total separatedness of the property space $M$. -/
  totallySeparatedProp : TotallySeparatedSpace PropCarrier
  /-- Separation axiom (b): $g \mathrel{R} m$ whenever $m \in B \implies g \in A$ for all
  $(A, B) \in \mathfrak{S}^T(\mathbb{K}^T)$. -/
  rel_of_clopenOOSemiconcept : ∀ (g : Obj) (m : PropCarrier),
    (∀ c : ClopenOOSemiconcept toTopContext, m ∈ c.intent → g ∈ c.extent) → rel g m

namespace StoneContext

/-- A bundled `StoneContext` satisfies `TopContext.IsStoneContext`. -/
theorem isStoneContext (K : StoneContext) : K.toTopContext.IsStoneContext :=
  ⟨K.isCTSCR, ⟨K.compactObj, K.totallySeparatedObj⟩,
    ⟨K.compactProp, K.totallySeparatedProp⟩, K.rel_of_clopenOOSemiconcept⟩

/-- Construct a bundled `StoneContext` from a `TopContext` satisfying `IsStoneContext`. -/
def ofIsStoneContext (K : TopContext) (h : K.IsStoneContext) : StoneContext where
  toTopContext := K
  isCTSCR := h.1
  compactObj := h.2.1.1
  totallySeparatedObj := h.2.1.2
  compactProp := h.2.2.1.1
  totallySeparatedProp := h.2.2.1.2
  rel_of_clopenOOSemiconcept := h.2.2.2

end StoneContext

end Papers.arxiv_2103_11387

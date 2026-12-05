module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McAllester, "Dependent Type Theory as
   Related to the Bourbaki Notions of Structure and Isomorphism", arXiv:2104.08958,
   https://arxiv.org/abs/2104.08958. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs

import Mathlib.Logic.Equiv.Basic

/-!
# Classical Bourbaki Structures and Simple-Type Transport

This module formalizes Section 2 (`sec:Bourbaki`, `main.tex:319-358`) of David McAllester,
*Dependent Type Theory as Related to the Bourbaki Notions of Structure and Isomorphism*
(`arXiv:2104.08958`).

## Main definitions

- `Papers.arxiv_2104_08958.SimpleType`: simple type signatures over a single carrier variable
  `α` built from `α`, `Bool`, products, and function spaces.
- `Papers.arxiv_2104_08958.SimpleType.interp`: semantic interpretation `τ[A]` of a simple type
  signature `τ` on a carrier type `A`.
- `Papers.arxiv_2104_08958.SimpleType.transport`: Bourbaki transport equivalence
  `f_τ : τ[A] ≃ τ[A']` induced by a bijection `f : A ≃ A'`.
- `Papers.arxiv_2104_08958.SimpleStructure`: a Bourbaki structure `⟨A, x⟩` of signature `τ`.
- `Papers.arxiv_2104_08958.SimpleStructure.Iso` and `SimpleStructure.IsIso`: Bourbaki
  isomorphisms and the isomorphism relation on structures of signature `τ`.

## Main results

- `SimpleType.transport_carrier`, `SimpleType.transport_bool`, `SimpleType.transport_prod`,
  `SimpleType.transport_arrow`: the four defining transport equations (`main.tex:350-354`).
- `SimpleType.transport_refl`, `SimpleType.transport_trans`, `SimpleType.transport_symm`:
  functoriality of Bourbaki transport.
- `SimpleStructure.isIso_equivalence`: Bourbaki isomorphism is an equivalence relation.
-/

public section

namespace Papers.arxiv_2104_08958

universe u

/-- A Bourbaki simple type expression over a single carrier set variable `α`
(`main.tex:332-335`). -/
inductive SimpleType : Type where
  /-- The carrier set variable `α`. -/
  | carrier : SimpleType
  /-- The Boolean constant `Bool`. -/
  | bool : SimpleType
  /-- Product signature `σ × τ`. -/
  | prod : SimpleType → SimpleType → SimpleType
  /-- Function signature `σ → τ`. -/
  | arrow : SimpleType → SimpleType → SimpleType
  deriving DecidableEq, Repr

namespace SimpleType

/-- Semantic interpretation `τ[A]` of a simple type expression `τ` at carrier type `A : Type u`
(`main.tex:338-339`). Booleans are lifted into `Type u` via `ULift Bool`. -/
@[expose] def interp (A : Type u) : SimpleType → Type u
  | .carrier => A
  | .bool => ULift.{u} Bool
  | .prod σ τ => interp A σ × interp A τ
  | .arrow σ τ => interp A σ → interp A τ

/-- Bourbaki transport equivalence `f_τ : τ[A] ≃ τ[A']` induced by a bijection `f : A ≃ A'`
(`main.tex:348-354`). -/
def transport {A A' : Type u} (f : A ≃ A') : (τ : SimpleType) → interp A τ ≃ interp A' τ
  | .carrier => f
  | .bool => Equiv.refl (ULift.{u} Bool)
  | .prod σ τ => (transport f σ).prodCongr (transport f τ)
  | .arrow σ τ => (transport f σ).arrowCongr (transport f τ)

/-- Transport at the carrier variable `α` is `f` itself (`main.tex:351`). -/
@[simp] theorem transport_carrier {A A' : Type u} (f : A ≃ A') (x : A) :
    transport f .carrier x = f x := by rfl

/-- Transport at `Bool` is the identity (`main.tex:353`). -/
@[simp] theorem transport_bool {A A' : Type u} (f : A ≃ A') (b : ULift.{u} Bool) :
    transport f .bool b = b := by rfl

/-- Transport at a product `σ × τ` acts componentwise (`main.tex:351`). -/
@[simp] theorem transport_prod {A A' : Type u} (f : A ≃ A') (σ τ : SimpleType)
    (x : interp A σ) (y : interp A τ) :
    transport f (.prod σ τ) (x, y) = (transport f σ x, transport f τ y) := by rfl

/-- Transport at a function space `σ → τ` acts by conjugation (`main.tex:353`). -/
@[simp] theorem transport_arrow {A A' : Type u} (f : A ≃ A') (σ τ : SimpleType)
    (g : interp A σ → interp A τ) (x : interp A' σ) :
    transport f (.arrow σ τ) g x = transport f τ (g ((transport f σ).symm x)) := by rfl

/-- Transport along the identity bijection is the identity equivalence. -/
@[simp] theorem transport_refl (A : Type u) :
    ∀ τ : SimpleType, transport (Equiv.refl A) τ = Equiv.refl (interp A τ)
  | .carrier => by rfl
  | .bool => by rfl
  | .prod σ τ => by
      apply Equiv.ext
      rintro ⟨x, y⟩
      simp [transport, transport_refl A σ, transport_refl A τ]
      rfl
  | .arrow σ τ => by
      apply Equiv.ext
      intro g
      funext x
      simp [transport, transport_refl A σ, transport_refl A τ]
      rfl

/-- Transport is functorial with respect to composition of bijections. -/
theorem transport_trans {A B C : Type u} (f : A ≃ B) (g : B ≃ C) :
    ∀ τ : SimpleType,
      transport (f.trans g) τ = (transport f τ).trans (transport g τ)
  | .carrier => by rfl
  | .bool => by rfl
  | .prod σ τ => by
      apply Equiv.ext
      rintro ⟨x, y⟩
      simp [transport, transport_trans f g σ, transport_trans f g τ]
      rfl
  | .arrow σ τ => by
      apply Equiv.ext
      intro h
      funext x
      simp [transport, transport_trans f g σ, transport_trans f g τ]
      rfl

/-- Transport commutes with taking inverse bijections. -/
theorem transport_symm {A B : Type u} (f : A ≃ B) :
    ∀ τ : SimpleType, transport f.symm τ = (transport f τ).symm
  | .carrier => by rfl
  | .bool => by rfl
  | .prod σ τ => by
      apply Equiv.ext
      rintro ⟨x, y⟩
      simp [transport, transport_symm f σ, transport_symm f τ]
      rfl
  | .arrow σ τ => by
      apply Equiv.ext
      intro h
      funext x
      simp [transport, transport_symm f σ, transport_symm f τ]
      rfl

/-- Signature of a directed graph: `(α × α) → Bool` (`main.tex:328`). -/
@[expose] def digraphSig : SimpleType :=
  .arrow (.prod .carrier .carrier) .bool

/-- Signature of a group: `α × (α → α) × ((α × α) → α)` (`main.tex:336`). -/
@[expose] def groupSig : SimpleType :=
  .prod .carrier (.prod (.arrow .carrier .carrier) (.arrow (.prod .carrier .carrier) .carrier))

/-- Signature of a topological space: `(α → Bool) → Bool` (`main.tex:337`). -/
@[expose] def topSpaceSig : SimpleType :=
  .arrow (.arrow .carrier .bool) .bool

end SimpleType

/-- A Bourbaki structure of simple type signature `τ` is a pair `⟨A, x⟩` where `A` is a carrier
set (type) and `x : τ[A]` (`main.tex:340`). -/
@[ext] structure SimpleStructure (τ : SimpleType) : Type (u + 1) where
  /-- The underlying carrier set. -/
  carrier : Type u
  /-- The structure element of type `τ[carrier]`. -/
  struct : τ.interp carrier

namespace SimpleStructure

/-- A Bourbaki isomorphism from `S` to `S'` is a bijection between their carriers transporting
`S.struct` to `S'.struct` (`main.tex:345-357`). -/
@[ext] structure Iso {τ : SimpleType} (S S' : SimpleStructure.{u} τ) : Type u where
  /-- The underlying bijection between carrier sets. -/
  toEquiv : S.carrier ≃ S'.carrier
  /-- The transport condition `f_τ(x) = x'`. -/
  map_struct : SimpleType.transport toEquiv τ S.struct = S'.struct

/-- The identity Bourbaki isomorphism on `S`. -/
def Iso.refl {τ : SimpleType} (S : SimpleStructure.{u} τ) : Iso S S where
  toEquiv := Equiv.refl S.carrier
  map_struct := by simp

/-- The inverse of a Bourbaki isomorphism. -/
def Iso.symm {τ : SimpleType} {S S' : SimpleStructure.{u} τ} (e : Iso S S') : Iso S' S where
  toEquiv := e.toEquiv.symm
  map_struct := by
    rw [SimpleType.transport_symm]
    exact (SimpleType.transport e.toEquiv τ).symm_apply_eq.mpr e.map_struct.symm

/-- Composition of Bourbaki isomorphisms. -/
def Iso.trans {τ : SimpleType} {S₁ S₂ S₃ : SimpleStructure.{u} τ}
    (e₁ : Iso S₁ S₂) (e₂ : Iso S₂ S₃) : Iso S₁ S₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_struct := by
    rw [SimpleType.transport_trans]
    simp [e₁.map_struct, e₂.map_struct]

/-- Two Bourbaki structures of signature `τ` are isomorphic if there exists a Bourbaki
isomorphism between them (`main.tex:356-357`). -/
def IsIso {τ : SimpleType} (S S' : SimpleStructure.{u} τ) : Prop :=
  Nonempty (Iso S S')

/-- Reflexivity of Bourbaki isomorphism. -/
theorem isIso_refl {τ : SimpleType} (S : SimpleStructure.{u} τ) : IsIso S S :=
  ⟨Iso.refl S⟩

/-- Symmetry of Bourbaki isomorphism. -/
theorem isIso_symm {τ : SimpleType} {S S' : SimpleStructure.{u} τ} (h : IsIso S S') :
    IsIso S' S :=
  h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of Bourbaki isomorphism. -/
theorem isIso_trans {τ : SimpleType} {S₁ S₂ S₃ : SimpleStructure.{u} τ}
    (h₁ : IsIso S₁ S₂) (h₂ : IsIso S₂ S₃) : IsIso S₁ S₃ :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- Bourbaki isomorphism is an equivalence relation on structures of signature `τ`. -/
theorem isIso_equivalence (τ : SimpleType) : Equivalence (@IsIso.{u} τ) :=
  ⟨isIso_refl, isIso_symm, isIso_trans⟩

/-- Concrete non-degenerate witness: two isomorphic 2-vertex directed graphs (a single directed
edge `0 → 1` on `Fin 2` vs `false → true` on `Bool`) are Bourbaki-isomorphic under
`SimpleType.digraphSig`. -/
theorem witness_digraph_iso :
    IsIso.{0}
      (τ := SimpleType.digraphSig)
      ⟨Fin 2, fun p : Fin 2 × Fin 2 ↦ ULift.up (p.1 == 0 && p.2 == 1)⟩
      ⟨Bool, fun p : Bool × Bool ↦ ULift.up (!p.1 && p.2)⟩ := by
  refine ⟨⟨⟨fun i ↦ i == 1, fun b ↦ if b then 1 else 0, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨n, hn⟩
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
  · intro b; cases b <;> rfl
  · funext ⟨a, b⟩
    cases a <;> cases b <;> rfl

/-- Concrete non-degenerate sharpness witness: a 2-vertex directed graph with one edge is not
Bourbaki-isomorphic to the empty 2-vertex directed graph. -/
theorem witness_digraph_not_iso :
    ¬ IsIso.{0}
      (τ := SimpleType.digraphSig)
      ⟨Bool, fun p : Bool × Bool ↦ ULift.up (!p.1 && p.2)⟩
      ⟨Bool, fun _ : Bool × Bool ↦ ULift.up false⟩ := by
  rintro ⟨⟨f, hf⟩⟩
  let e : Bool ≃ Bool := f
  have h := congrFun hf (e false, e true)
  have h1 : (fun p : Bool × Bool ↦ ULift.up (!p.1 && p.2))
      (e.symm (e false), e.symm (e true)) = ULift.up false := h
  simp only [Equiv.symm_apply_apply] at h1
  exact Bool.noConfusion (congrArg ULift.down h1)

end SimpleStructure

end Papers.arxiv_2104_08958

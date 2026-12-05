module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00188.TopologicalPathExamples
public import TauCeti.Topology.PathSpace.Moore

/-!
# Moore Paths and Section 11 Continuous-Path Modal Operators

Formalizes part (3) of Section 9 Example 9.4 (`\label{ex:continuous-paths}`, lines 2287–2307) and
the Section 11 continuous-path modal operator remark (lines 2883–2885) of Uli Fahrenberg,
Christian Johnsen, Georg Struth, and Krzysztof Ziemiański, *$\ell r$-Multisemigroups and Modal
Convolution Algebras* (`arXiv:2105.00188v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s:

1. **Moore paths (`TauCeti.MoorePath X`)**: categorical operations `mooreCatOps`, scoped
   $\ell r$-multisemigroup and local $\ell r$-multisemigroup instances inside
   `Papers.arxiv_2105_00188.MoorePathOps`, partiality `moorePath_isPartialOp`, and modal
   powerset and convolution quantale liftings.
2. **Homotopy and trace modal quantale liftings**: `ModalQuantale` liftings on `PowQuantale` and
   `Conv` over `PathCatHomotopy X` and `PathTrace X`.
3. **Section 11 continuous-path modal shapes**: characterizations of `ModalPrequantale.fdia`,
   `ModalPrequantale.bdia`, `ModalPrequantale.fbox`, and `ModalPrequantale.bbox` on `PowQuantale`
   over all four topological path carriers (`PathCatHomotopy X`, `PathTrace X`,
   `TauCeti.MoorePath X`, and `FormalContPath X`).

## Main declarations

- `Papers.arxiv_2105_00188.mooreCatOps`, `Papers.arxiv_2105_00188.MoorePathOps`,
  `moorePath_isPartialOp`, `moorePath_powQuantale_modalQuantale`, `moorePath_conv_modalQuantale`.
- `Papers.arxiv_2105_00188.homotopy_powQuantale_modalQuantale`,
  `homotopy_conv_modalQuantale`, `trace_powQuantale_modalQuantale`, `trace_conv_modalQuantale`.
- `Papers.arxiv_2105_00188.homotopyIdPaths`, `traceIdPaths`, `mooreIdPaths`,
  `formalContIdPaths`, their `*_mem_domElements` memberships, and their
  `*_powQuantale_{fdia,bdia,fbox,bbox}` theorems.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 9 (`\label{ex:continuous-paths}`, lines 2275–2307).
  - Section 11 (continuous-path modal operators remark, lines 2883–2885).

## Formalization Notes

None in this module; see `Papers/arxiv_2105_00188/README.md`.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u v w

/-! ### 1. Moore Paths (`TauCeti.MoorePath X`) -/

/-- Small-category operations `(source, target, refl, trans)` on `TauCeti.MoorePath X`. -/
@[expose] noncomputable def mooreCatOps (X : Type u) [TopologicalSpace X] :
    CatOps (TauCeti.MoorePath X) X where
  src := TauCeti.MoorePath.source
  tgt := TauCeti.MoorePath.target
  id := TauCeti.MoorePath.refl
  comp γ δ h := γ.trans δ h
  src_id := TauCeti.MoorePath.source_refl
  tgt_id := TauCeti.MoorePath.target_refl
  comp_id_left γ := TauCeti.MoorePath.refl_trans γ (TauCeti.MoorePath.target_refl γ.source)
  comp_id_right γ :=
    TauCeti.MoorePath.trans_refl γ (TauCeti.MoorePath.source_refl γ.target).symm
  src_comp := TauCeti.MoorePath.source_trans
  tgt_comp := TauCeti.MoorePath.target_trans
  comp_assoc γ δ ε hγδ hδε := TauCeti.MoorePath.trans_assoc γ δ ε hγδ hδε

/- Scoped algebraic instances for `TauCeti.MoorePath X` avoiding global orphan instances on
`TauCeti.MoorePath`. -/
namespace MoorePathOps

section
variable {X : Type u} [TopologicalSpace X]

/-- Scoped multimagma structure on `TauCeti.MoorePath X` via Moore-path concatenation. -/
noncomputable scoped instance instMultimagmaMoorePath : Multimagma (TauCeti.MoorePath X) where
  mcomp := catMcomp (mooreCatOps X)

/-- Scoped $\ell r$-multimagma structure on `TauCeti.MoorePath X`. -/
noncomputable scoped instance instLRMultimagmaMoorePath :
    LRMultimagma (TauCeti.MoorePath X) where
  leftMap γ := TauCeti.MoorePath.refl γ.source
  rightMap γ := TauCeti.MoorePath.refl γ.target
  defined_imp_right_eq_left _ _ h := cat_defined_imp (mooreCatOps X) rfl h
  leftMap_mcomp_self := cat_leftMap_mcomp_self (mooreCatOps X) rfl
  self_mcomp_rightMap := cat_self_mcomp_rightMap (mooreCatOps X) rfl

/-- Scoped multisemigroup structure on `TauCeti.MoorePath X`. -/
noncomputable scoped instance instMultisemigroupMoorePath :
    Multisemigroup (TauCeti.MoorePath X) :=
  ⟨cat_mcomp_assoc (mooreCatOps X) rfl⟩

/-- Scoped $\ell r$-multisemigroup structure on `TauCeti.MoorePath X`. -/
noncomputable scoped instance instLRMultisemigroupMoorePath :
    LRMultisemigroup (TauCeti.MoorePath X) := {}

/-- Scoped local $\ell r$-multisemigroup structure on `TauCeti.MoorePath X`. -/
noncomputable scoped instance instLocalLRMultisemigroupMoorePath :
    LocalLRMultisemigroup (TauCeti.MoorePath X) :=
  ⟨cat_lr_local (mooreCatOps X) rfl rfl rfl fun _ _ h ↦ by
    simpa [mooreCatOps] using congrArg TauCeti.MoorePath.source h⟩

end

end MoorePathOps

section MooreAlgebra

open scoped MoorePathOps

variable {X : Type u} [TopologicalSpace X]

@[simp] theorem moorePath_mem_mcomp_iff {γ δ ρ : TauCeti.MoorePath X} :
    ρ ∈ mcomp γ δ ↔ ∃ h : γ.target = δ.source, ρ = γ.trans δ h := by rfl

/-- Partiality (`|γ ⊙ δ| ≤ 1`) of Moore-path concatenation. -/
theorem moorePath_isPartialOp : IsPartialOp (TauCeti.MoorePath X) :=
  cat_isPartialOp (mooreCatOps X) rfl

@[simp] theorem moorePath_leftMap_eq (γ : TauCeti.MoorePath X) :
    leftMap γ = TauCeti.MoorePath.refl γ.source := by rfl

@[simp] theorem moorePath_rightMap_eq (γ : TauCeti.MoorePath X) :
    rightMap γ = TauCeti.MoorePath.refl γ.target := by rfl

/-- Left units of `TauCeti.MoorePath X` are precisely the zero-length constant paths `refl x`. -/
theorem moorePath_mem_leftUnits_iff {γ : TauCeti.MoorePath X} :
    γ ∈ leftUnits (TauCeti.MoorePath X) ↔ ∃ x : X, γ = TauCeti.MoorePath.refl x := by
  rw [Papers.arxiv_2105_00188.mem_leftUnits_iff, moorePath_leftMap_eq]
  exact ⟨fun h ↦ ⟨γ.source, h.symm⟩, fun ⟨x, hx⟩ ↦ by subst hx; simp⟩

/-- Left units set of `TauCeti.MoorePath X` equals `Set.range TauCeti.MoorePath.refl`. -/
theorem moorePath_leftUnits_eq :
    leftUnits (TauCeti.MoorePath X) = Set.range (TauCeti.MoorePath.refl (X := X)) := by
  ext γ; exact moorePath_mem_leftUnits_iff.trans (by simp [eq_comm])

end MooreAlgebra

section MooreLifting

open scoped MoorePathOps

/-- Modal powerset quantale lifting over `TauCeti.MoorePath X`. -/
@[instance_reducible]
noncomputable def moorePath_powQuantale_modalQuantale (X : Type u) [TopologicalSpace X] :
    ModalQuantale (PowQuantale (TauCeti.MoorePath X)) :=
  PowQuantale.instModalQuantale

/-- Modal convolution quantale lifting over `TauCeti.MoorePath X` and a modal quantale `Q`. -/
@[instance_reducible]
noncomputable def moorePath_conv_modalQuantale (X : Type u) [TopologicalSpace X] (Q : Type w)
    [CompleteLattice Q] [ModalQuantale Q] :
    ModalQuantale (Conv (TauCeti.MoorePath X) Q) :=
  Conv.instModalQuantale

end MooreLifting

/-! ### 2. Homotopy and Trace Modal Quantale Liftings -/

/-- Modal powerset quantale lifting over `PathCatHomotopy X`. -/
@[instance_reducible]
noncomputable def homotopy_powQuantale_modalQuantale (X : Type u) [TopologicalSpace X] :
    ModalQuantale (PowQuantale (PathCatHomotopy X)) :=
  PowQuantale.instModalQuantale

/-- Modal convolution quantale lifting over `PathCatHomotopy X` and a modal quantale `Q`. -/
@[instance_reducible]
noncomputable def homotopy_conv_modalQuantale (X : Type u) [TopologicalSpace X] (Q : Type w)
    [CompleteLattice Q] [ModalQuantale Q] :
    ModalQuantale (Conv (PathCatHomotopy X) Q) :=
  Conv.instModalQuantale

/-- Modal powerset quantale lifting over `PathTrace X`. -/
@[instance_reducible]
noncomputable def trace_powQuantale_modalQuantale (X : Type u) [TopologicalSpace X] :
    ModalQuantale (PowQuantale (PathTrace X)) :=
  PowQuantale.instModalQuantale

/-- Modal convolution quantale lifting over `PathTrace X` and a modal quantale `Q`. -/
@[instance_reducible]
noncomputable def trace_conv_modalQuantale (X : Type u) [TopologicalSpace X] (Q : Type w)
    [CompleteLattice Q] [ModalQuantale Q] :
    ModalQuantale (Conv (PathTrace X) Q) :=
  Conv.instModalQuantale

/-! ### 3. Section 11 Continuous-Path Modal Operator Shapes -/

section ModalShapeAux

private lemma idPaths_mem_domElements_aux {C : Type u} {X : Type v} [LRMultimagma C]
    (id : X → C) (hle : ∀ x : X, leftMap (id x) = id x) (P : Set X) :
    PowQuantale.ofSet (id '' P) ∈ domElements (PowQuantale C) := by
  rw [PowQuantale.domElements_eq_subidentities]
  rintro _ ⟨x, _, rfl⟩
  exact mem_leftUnits_iff.mpr (hle x)

private lemma powQuantale_fdia_aux {C : Type u} {X : Type v} [LRMultimagma C]
    (src tgt : C → X) (id : X → C)
    (hl : ∀ c : C, leftMap c = id (src c))
    (hr : ∀ c : C, rightMap c = id (tgt c))
    (hs : ∀ x : X, src (id x) = x)
    (hinj : Function.Injective id)
    (hml : ∀ a b z : C, z ∈ mcomp a b → leftMap z = leftMap a)
    (A : PowQuantale C) (P : Set X) :
    ModalPrequantale.fdia A (PowQuantale.ofSet (id '' P)) =
      PowQuantale.ofSet (id '' {x : X | ∃ p ∈ A, src p = x ∧ tgt p ∈ P}) := by
  apply PowQuantale.ext; ext q
  simp only [ModalPrequantale.fdia_apply, PowQuantale.dom_apply, PowQuantale.toSet_powDom,
    PowQuantale.toSet_mul, mem_leftImage_iff, mem_mcompSet_iff, PowQuantale.mem_toSet,
    Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨p, hp, u, ⟨w, hw, rfl⟩, hz⟩, rfl⟩
    have hrl : rightMap p = leftMap (id w) :=
      LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hz⟩)
    rw [hr p, hl (id w), hs w] at hrl
    exact ⟨src p, ⟨p, hp, rfl, hinj hrl ▸ hw⟩, ((hml p (id w) z hz).trans (hl p)).symm⟩
  · rintro ⟨x, ⟨p, hp, rfl, hpt⟩, rfl⟩
    refine ⟨p, ⟨p, hp, id (tgt p), ⟨tgt p, hpt, rfl⟩, ?_⟩, hl p⟩
    rw [← hr p, LRMultimagma.self_mcomp_rightMap]
    exact Set.mem_singleton p

private lemma powQuantale_bdia_aux {C : Type u} {X : Type v} [LRMultimagma C]
    (src tgt : C → X) (id : X → C)
    (hl : ∀ c : C, leftMap c = id (src c))
    (hr : ∀ c : C, rightMap c = id (tgt c))
    (ht : ∀ x : X, tgt (id x) = x)
    (hinj : Function.Injective id)
    (hmr : ∀ a b z : C, z ∈ mcomp a b → rightMap z = rightMap b)
    (A : PowQuantale C) (P : Set X) :
    ModalPrequantale.bdia A (PowQuantale.ofSet (id '' P)) =
      PowQuantale.ofSet (id '' {x : X | ∃ p ∈ A, src p ∈ P ∧ tgt p = x}) := by
  apply PowQuantale.ext; ext q
  simp only [ModalPrequantale.bdia_apply, PowQuantale.cod_apply, PowQuantale.toSet_powCod,
    PowQuantale.toSet_mul, mem_rightImage_iff, mem_mcompSet_iff, PowQuantale.mem_toSet,
    Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨u, ⟨w, hw, rfl⟩, p, hp, hz⟩, rfl⟩
    have hrl : rightMap (id w) = leftMap p :=
      LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hz⟩)
    rw [hr (id w), ht w, hl p] at hrl
    exact ⟨tgt p, ⟨p, hp, hinj hrl ▸ hw, rfl⟩, ((hmr (id w) p z hz).trans (hr p)).symm⟩
  · rintro ⟨x, ⟨p, hp, hps, rfl⟩, rfl⟩
    refine ⟨p, ⟨id (src p), ⟨src p, hps, rfl⟩, p, hp, ?_⟩, hr p⟩
    rw [← hl p, LRMultimagma.leftMap_mcomp_self]
    exact Set.mem_singleton p

private lemma powQuantale_fbox_aux {C : Type u} {X : Type v} [LRMultimagma C]
    (src tgt : C → X) (id : X → C)
    (hl : ∀ c : C, leftMap c = id (src c))
    (hr : ∀ c : C, rightMap c = id (tgt c))
    (hs : ∀ x : X, src (id x) = x)
    (hle : ∀ x : X, leftMap (id x) = id x)
    (hinj : Function.Injective id)
    (hml : ∀ a b z : C, z ∈ mcomp a b → leftMap z = leftMap a)
    (A : PowQuantale C) (P : Set X) :
    ModalPrequantale.fbox A (PowQuantale.ofSet (id '' P)) =
      PowQuantale.ofSet (id '' {x : X | ∀ p ∈ A, tgt p = x → src p ∈ P}) := by
  apply le_antisymm
  · intro q hq
    have hsub : (ModalPrequantale.fbox A (PowQuantale.ofSet (id '' P))).toSet ⊆ leftUnits C := by
      have h := ModalPrequantale.fbox_mem_domElements A (PowQuantale.ofSet (id '' P))
      rw [PowQuantale.domElements_eq_subidentities] at h; exact h
    have hq_eq : q = id (src q) := (mem_leftUnits_iff.mp (hsub hq)).symm.trans (hl q)
    rw [hq_eq] at hq ⊢
    have hle' : ModalPrequantale.fdia A (PowQuantale.ofSet (id '' {src q})) ≤
        PowQuantale.ofSet (id '' P) :=
      (ModalPrequantale.fdia_le_iff_le_fbox (idPaths_mem_domElements_aux id hle {src q})).mpr
        (PowQuantale.le_iff.mpr fun _ ⟨u, hu, huq⟩ ↦
          huq ▸ (Set.mem_singleton_iff.mp hu) ▸ hq)
    rw [powQuantale_fdia_aux src tgt id hl hr hs hinj hml] at hle'
    refine ⟨src q, fun p hp hpt ↦ ?_, rfl⟩
    rcases (PowQuantale.le_iff.mp hle' ⟨src p, ⟨p, hp, rfl, hpt⟩, rfl⟩) with ⟨u, hu, huq⟩
    exact hinj huq ▸ hu
  · rw [← ModalPrequantale.fdia_le_iff_le_fbox (idPaths_mem_domElements_aux id hle _),
      powQuantale_fdia_aux src tgt id hl hr hs hinj hml]
    rintro _ ⟨v, ⟨p, hp, rfl, hpt⟩, rfl⟩
    exact ⟨src p, hpt p hp rfl, rfl⟩

private lemma powQuantale_bbox_aux {C : Type u} {X : Type v} [LRMultimagma C]
    (src tgt : C → X) (id : X → C)
    (hl : ∀ c : C, leftMap c = id (src c))
    (hr : ∀ c : C, rightMap c = id (tgt c))
    (ht : ∀ x : X, tgt (id x) = x)
    (hle : ∀ x : X, leftMap (id x) = id x)
    (hinj : Function.Injective id)
    (hmr : ∀ a b z : C, z ∈ mcomp a b → rightMap z = rightMap b)
    (A : PowQuantale C) (P : Set X) :
    ModalPrequantale.bbox A (PowQuantale.ofSet (id '' P)) =
      PowQuantale.ofSet (id '' {x : X | ∀ p ∈ A, src p = x → tgt p ∈ P}) := by
  apply le_antisymm
  · intro q hq
    have hsub : (ModalPrequantale.bbox A (PowQuantale.ofSet (id '' P))).toSet ⊆ leftUnits C := by
      have h := ModalPrequantale.bbox_mem_domElements A (PowQuantale.ofSet (id '' P))
      rw [PowQuantale.domElements_eq_subidentities] at h; exact h
    have hlu : leftMap q = q := mem_leftUnits_iff.mp (hsub hq)
    have hq_eq : q = id (tgt q) :=
      (leftMap_eq_self_iff_rightMap_eq_self.mp hlu).symm.trans (hr q)
    rw [hq_eq] at hq ⊢
    have hle' : ModalPrequantale.bdia A (PowQuantale.ofSet (id '' {tgt q})) ≤
        PowQuantale.ofSet (id '' P) :=
      (ModalPrequantale.bdia_le_iff_le_bbox (idPaths_mem_domElements_aux id hle {tgt q})).mpr
        (PowQuantale.le_iff.mpr fun _ ⟨u, hu, huq⟩ ↦
          huq ▸ (Set.mem_singleton_iff.mp hu) ▸ hq)
    rw [powQuantale_bdia_aux src tgt id hl hr ht hinj hmr] at hle'
    refine ⟨tgt q, fun p hp hps ↦ ?_, rfl⟩
    rcases (PowQuantale.le_iff.mp hle' ⟨tgt p, ⟨p, hp, hps, rfl⟩, rfl⟩) with ⟨u, hu, huq⟩
    exact hinj huq ▸ hu
  · rw [← ModalPrequantale.bdia_le_iff_le_bbox (idPaths_mem_domElements_aux id hle _),
      powQuantale_bdia_aux src tgt id hl hr ht hinj hmr]
    rintro _ ⟨v, ⟨p, hp, hps, rfl⟩, rfl⟩
    exact ⟨tgt p, hps p hp rfl, rfl⟩

end ModalShapeAux

/-! #### 3.1 Homotopy Path Category `PathCatHomotopy X` -/

section HomotopyModalShapes

variable {X : Type u} [TopologicalSpace X]

/-- Embed a point predicate `P : Set X` as constant homotopy classes in
`PowQuantale (PathCatHomotopy X)`. -/
def homotopyIdPaths (P : Set X) : PowQuantale (PathCatHomotopy X) :=
  PowQuantale.ofSet (PathCatHomotopy.idPath '' P)

@[simp] theorem mem_homotopyIdPaths_iff {P : Set X} {p : PathCatHomotopy X} :
    p ∈ homotopyIdPaths P ↔ ∃ x ∈ P, PathCatHomotopy.idPath x = p := Iff.rfl

/-- `homotopyIdPaths P` lies in `domElements (PowQuantale (PathCatHomotopy X))`. -/
theorem homotopyIdPaths_mem_domElements (P : Set X) :
    homotopyIdPaths P ∈ domElements (PowQuantale (PathCatHomotopy X)) :=
  idPaths_mem_domElements_aux PathCatHomotopy.idPath (fun _ ↦ by simp) P

/-- Forward diamond `|A⟩ P` on `PowQuantale (PathCatHomotopy X)`. -/
theorem homotopy_powQuantale_fdia (A : PowQuantale (PathCatHomotopy X)) (P : Set X) :
    ModalPrequantale.fdia A (homotopyIdPaths P) =
      homotopyIdPaths {x : X | ∃ p ∈ A, p.src = x ∧ p.tgt ∈ P} :=
  powQuantale_fdia_aux PathCatHomotopy.src PathCatHomotopy.tgt PathCatHomotopy.idPath
    (fun _ ↦ rfl) (fun _ ↦ rfl) PathCatHomotopy.src_idPath PathCatHomotopy.idPath_injective
    (fun _ _ _ h ↦ by rcases PathCatHomotopy.mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

/-- Backward diamond `⟨A| P` on `PowQuantale (PathCatHomotopy X)`. -/
theorem homotopy_powQuantale_bdia (A : PowQuantale (PathCatHomotopy X)) (P : Set X) :
    ModalPrequantale.bdia A (homotopyIdPaths P) =
      homotopyIdPaths {x : X | ∃ p ∈ A, p.src ∈ P ∧ p.tgt = x} :=
  powQuantale_bdia_aux PathCatHomotopy.src PathCatHomotopy.tgt PathCatHomotopy.idPath
    (fun _ ↦ rfl) (fun _ ↦ rfl) PathCatHomotopy.tgt_idPath PathCatHomotopy.idPath_injective
    (fun _ _ _ h ↦ by rcases PathCatHomotopy.mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

/-- Forward box `[A| P` on `PowQuantale (PathCatHomotopy X)`. -/
theorem homotopy_powQuantale_fbox (A : PowQuantale (PathCatHomotopy X)) (P : Set X) :
    ModalPrequantale.fbox A (homotopyIdPaths P) =
      homotopyIdPaths {x : X | ∀ p ∈ A, p.tgt = x → p.src ∈ P} :=
  powQuantale_fbox_aux PathCatHomotopy.src PathCatHomotopy.tgt PathCatHomotopy.idPath
    (fun _ ↦ rfl) (fun _ ↦ rfl) PathCatHomotopy.src_idPath (fun _ ↦ by simp)
    PathCatHomotopy.idPath_injective
    (fun _ _ _ h ↦ by rcases PathCatHomotopy.mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

/-- Backward box `|A] P` on `PowQuantale (PathCatHomotopy X)`. -/
theorem homotopy_powQuantale_bbox (A : PowQuantale (PathCatHomotopy X)) (P : Set X) :
    ModalPrequantale.bbox A (homotopyIdPaths P) =
      homotopyIdPaths {x : X | ∀ p ∈ A, p.src = x → p.tgt ∈ P} :=
  powQuantale_bbox_aux PathCatHomotopy.src PathCatHomotopy.tgt PathCatHomotopy.idPath
    (fun _ ↦ rfl) (fun _ ↦ rfl) PathCatHomotopy.tgt_idPath (fun _ ↦ by simp)
    PathCatHomotopy.idPath_injective
    (fun _ _ _ h ↦ by rcases PathCatHomotopy.mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

end HomotopyModalShapes

/-! #### 3.2 Reparametrisation Trace Category `PathTrace X` -/

section TraceModalShapes

variable {X : Type u} [TopologicalSpace X]

/-- Embed a point predicate `P : Set X` as constant traces in `PowQuantale (PathTrace X)`. -/
def traceIdPaths (P : Set X) : PowQuantale (PathTrace X) :=
  PowQuantale.ofSet (PathTrace.idPath '' P)

@[simp] theorem mem_traceIdPaths_iff {P : Set X} {p : PathTrace X} :
    p ∈ traceIdPaths P ↔ ∃ x ∈ P, PathTrace.idPath x = p := Iff.rfl

/-- `traceIdPaths P` lies in `domElements (PowQuantale (PathTrace X))`. -/
theorem traceIdPaths_mem_domElements (P : Set X) :
    traceIdPaths P ∈ domElements (PowQuantale (PathTrace X)) :=
  idPaths_mem_domElements_aux PathTrace.idPath (fun _ ↦ by simp) P

/-- Forward diamond `|A⟩ P` on `PowQuantale (PathTrace X)`. -/
theorem trace_powQuantale_fdia (A : PowQuantale (PathTrace X)) (P : Set X) :
    ModalPrequantale.fdia A (traceIdPaths P) =
      traceIdPaths {x : X | ∃ p ∈ A, p.src = x ∧ p.tgt ∈ P} :=
  powQuantale_fdia_aux PathTrace.src PathTrace.tgt PathTrace.idPath
    (fun _ ↦ rfl) (fun _ ↦ rfl) PathTrace.src_idPath PathTrace.idPath_injective
    (fun _ _ _ h ↦ by rcases PathTrace.mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

/-- Backward diamond `⟨A| P` on `PowQuantale (PathTrace X)`. -/
theorem trace_powQuantale_bdia (A : PowQuantale (PathTrace X)) (P : Set X) :
    ModalPrequantale.bdia A (traceIdPaths P) =
      traceIdPaths {x : X | ∃ p ∈ A, p.src ∈ P ∧ p.tgt = x} :=
  powQuantale_bdia_aux PathTrace.src PathTrace.tgt PathTrace.idPath
    (fun _ ↦ rfl) (fun _ ↦ rfl) PathTrace.tgt_idPath PathTrace.idPath_injective
    (fun _ _ _ h ↦ by rcases PathTrace.mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

/-- Forward box `[A| P` on `PowQuantale (PathTrace X)`. -/
theorem trace_powQuantale_fbox (A : PowQuantale (PathTrace X)) (P : Set X) :
    ModalPrequantale.fbox A (traceIdPaths P) =
      traceIdPaths {x : X | ∀ p ∈ A, p.tgt = x → p.src ∈ P} :=
  powQuantale_fbox_aux PathTrace.src PathTrace.tgt PathTrace.idPath
    (fun _ ↦ rfl) (fun _ ↦ rfl) PathTrace.src_idPath (fun _ ↦ by simp)
    PathTrace.idPath_injective
    (fun _ _ _ h ↦ by rcases PathTrace.mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

/-- Backward box `|A] P` on `PowQuantale (PathTrace X)`. -/
theorem trace_powQuantale_bbox (A : PowQuantale (PathTrace X)) (P : Set X) :
    ModalPrequantale.bbox A (traceIdPaths P) =
      traceIdPaths {x : X | ∀ p ∈ A, p.src = x → p.tgt ∈ P} :=
  powQuantale_bbox_aux PathTrace.src PathTrace.tgt PathTrace.idPath
    (fun _ ↦ rfl) (fun _ ↦ rfl) PathTrace.tgt_idPath (fun _ ↦ by simp)
    PathTrace.idPath_injective
    (fun _ _ _ h ↦ by rcases PathTrace.mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

end TraceModalShapes

/-! #### 3.3 Moore Path Category `TauCeti.MoorePath X` -/

section MooreModalShapes

open scoped MoorePathOps

variable {X : Type u} [TopologicalSpace X]

private lemma moorePath_refl_injective : Function.Injective (TauCeti.MoorePath.refl (X := X)) :=
  fun _ _ h ↦ by simpa using congrArg TauCeti.MoorePath.source h

/-- Embed a point predicate `P : Set X` as zero-length Moore paths in
`PowQuantale (TauCeti.MoorePath X)`. -/
def mooreIdPaths (P : Set X) : PowQuantale (TauCeti.MoorePath X) :=
  PowQuantale.ofSet (TauCeti.MoorePath.refl '' P)

@[simp] theorem mem_mooreIdPaths_iff {P : Set X} {γ : TauCeti.MoorePath X} :
    γ ∈ mooreIdPaths P ↔ ∃ x ∈ P, TauCeti.MoorePath.refl x = γ := Iff.rfl

/-- `mooreIdPaths P` lies in `domElements (PowQuantale (TauCeti.MoorePath X))`. -/
theorem mooreIdPaths_mem_domElements (P : Set X) :
    mooreIdPaths P ∈ domElements (PowQuantale (TauCeti.MoorePath X)) :=
  idPaths_mem_domElements_aux TauCeti.MoorePath.refl (fun _ ↦ by simp) P

/-- Forward diamond `|A⟩ P` on `PowQuantale (TauCeti.MoorePath X)`. -/
theorem moore_powQuantale_fdia (A : PowQuantale (TauCeti.MoorePath X)) (P : Set X) :
    ModalPrequantale.fdia A (mooreIdPaths P) =
      mooreIdPaths {x : X | ∃ γ ∈ A, γ.source = x ∧ γ.target ∈ P} :=
  powQuantale_fdia_aux TauCeti.MoorePath.source TauCeti.MoorePath.target TauCeti.MoorePath.refl
    (fun _ ↦ rfl) (fun _ ↦ rfl) TauCeti.MoorePath.source_refl moorePath_refl_injective
    (fun _ _ _ h ↦ by rcases moorePath_mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

/-- Backward diamond `⟨A| P` on `PowQuantale (TauCeti.MoorePath X)`. -/
theorem moore_powQuantale_bdia (A : PowQuantale (TauCeti.MoorePath X)) (P : Set X) :
    ModalPrequantale.bdia A (mooreIdPaths P) =
      mooreIdPaths {x : X | ∃ γ ∈ A, γ.source ∈ P ∧ γ.target = x} :=
  powQuantale_bdia_aux TauCeti.MoorePath.source TauCeti.MoorePath.target TauCeti.MoorePath.refl
    (fun _ ↦ rfl) (fun _ ↦ rfl) TauCeti.MoorePath.target_refl moorePath_refl_injective
    (fun _ _ _ h ↦ by rcases moorePath_mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

/-- Forward box `[A| P` on `PowQuantale (TauCeti.MoorePath X)`. -/
theorem moore_powQuantale_fbox (A : PowQuantale (TauCeti.MoorePath X)) (P : Set X) :
    ModalPrequantale.fbox A (mooreIdPaths P) =
      mooreIdPaths {x : X | ∀ γ ∈ A, γ.target = x → γ.source ∈ P} :=
  powQuantale_fbox_aux TauCeti.MoorePath.source TauCeti.MoorePath.target TauCeti.MoorePath.refl
    (fun _ ↦ rfl) (fun _ ↦ rfl) TauCeti.MoorePath.source_refl (fun _ ↦ by simp)
    moorePath_refl_injective
    (fun _ _ _ h ↦ by rcases moorePath_mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

/-- Backward box `|A] P` on `PowQuantale (TauCeti.MoorePath X)`. -/
theorem moore_powQuantale_bbox (A : PowQuantale (TauCeti.MoorePath X)) (P : Set X) :
    ModalPrequantale.bbox A (mooreIdPaths P) =
      mooreIdPaths {x : X | ∀ γ ∈ A, γ.source = x → γ.target ∈ P} :=
  powQuantale_bbox_aux TauCeti.MoorePath.source TauCeti.MoorePath.target TauCeti.MoorePath.refl
    (fun _ ↦ rfl) (fun _ ↦ rfl) TauCeti.MoorePath.target_refl (fun _ ↦ by simp)
    moorePath_refl_injective
    (fun _ _ _ h ↦ by rcases moorePath_mem_mcomp_iff.mp h with ⟨_, rfl⟩; simp) A P

end MooreModalShapes

/-! #### 3.4 Raw Formal Continuous Paths `FormalContPath X` -/

section FormalContModalShapes

variable {X : Type u} [TopologicalSpace X]

/-- Embed a point predicate `P : Set X` as formal length-0 unit paths in
`PowQuantale (FormalContPath X)`. -/
def formalContIdPaths (P : Set X) : PowQuantale (FormalContPath X) :=
  PowQuantale.ofSet (FormalContPath.unit '' P)

@[simp] theorem mem_formalContIdPaths_iff {P : Set X} {p : FormalContPath X} :
    p ∈ formalContIdPaths P ↔ ∃ x ∈ P, FormalContPath.unit x = p := Iff.rfl

/-- `formalContIdPaths P` lies in `domElements (PowQuantale (FormalContPath X))`. -/
theorem formalContIdPaths_mem_domElements (P : Set X) :
    formalContIdPaths P ∈ domElements (PowQuantale (FormalContPath X)) :=
  idPaths_mem_domElements_aux FormalContPath.unit (fun _ ↦ rfl) P

/-- Forward diamond `|A⟩ P` on `PowQuantale (FormalContPath X)`. -/
theorem formalCont_powQuantale_fdia (A : PowQuantale (FormalContPath X)) (P : Set X) :
    ModalPrequantale.fdia A (formalContIdPaths P) =
      formalContIdPaths {x : X | ∃ p ∈ A, p.src = x ∧ p.tgt ∈ P} :=
  powQuantale_fdia_aux FormalContPath.src FormalContPath.tgt FormalContPath.unit
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) FormalContPath.unit_injective
    (fun _ _ _ h ↦ FormalContPath.leftMap_of_mem_mcomp h) A P

/-- Backward diamond `⟨A| P` on `PowQuantale (FormalContPath X)`. -/
theorem formalCont_powQuantale_bdia (A : PowQuantale (FormalContPath X)) (P : Set X) :
    ModalPrequantale.bdia A (formalContIdPaths P) =
      formalContIdPaths {x : X | ∃ p ∈ A, p.src ∈ P ∧ p.tgt = x} :=
  powQuantale_bdia_aux FormalContPath.src FormalContPath.tgt FormalContPath.unit
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) FormalContPath.unit_injective
    (fun _ _ _ h ↦ FormalContPath.rightMap_of_mem_mcomp h) A P

/-- Forward box `[A| P` on `PowQuantale (FormalContPath X)`. -/
theorem formalCont_powQuantale_fbox (A : PowQuantale (FormalContPath X)) (P : Set X) :
    ModalPrequantale.fbox A (formalContIdPaths P) =
      formalContIdPaths {x : X | ∀ p ∈ A, p.tgt = x → p.src ∈ P} :=
  powQuantale_fbox_aux FormalContPath.src FormalContPath.tgt FormalContPath.unit
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) FormalContPath.unit_injective
    (fun _ _ _ h ↦ FormalContPath.leftMap_of_mem_mcomp h) A P

/-- Backward box `|A] P` on `PowQuantale (FormalContPath X)`. -/
theorem formalCont_powQuantale_bbox (A : PowQuantale (FormalContPath X)) (P : Set X) :
    ModalPrequantale.bbox A (formalContIdPaths P) =
      formalContIdPaths {x : X | ∀ p ∈ A, p.src = x → p.tgt ∈ P} :=
  powQuantale_bbox_aux FormalContPath.src FormalContPath.tgt FormalContPath.unit
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) FormalContPath.unit_injective
    (fun _ _ _ h ↦ FormalContPath.rightMap_of_mem_mcomp h) A P

end FormalContModalShapes

end Papers.arxiv_2105_00188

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2105_00188.Defs

/-!
# Powerset, Quantale Convolution, and Finitary Convolution Carriers

This module defines the three lifted carriers studied in Uli Fahrenberg, Christian Johnsen, Georg
Struth, and Krzysztof Ziemiański, *$\ell r$-Multisemigroups and Modal Convolution Algebras*
(`arXiv:2105.00188v1`), built on `Papers.arxiv_2105_00188.Defs`:

1. `PowQuantale X`: the powerset carrier $\mathcal{P} X$ equipped with its complete atomic Boolean
   algebra structure, setwise composition $A \odot B$, unit $E = X_\ell$, and lifted operations
   $\ell(A)$ and $r(A)$.
2. `Conv X Q`: the function-space carrier $Q^X$ equipped with its pointwise complete (distributive
   / Boolean) lattice structure, convolution $f \ast g$, unit $\mathit{id}_E$, point-mass
   indicators $\delta_x$ and $\delta^\alpha_x$, and lifted modal operators $\mathit{Dom}$ and
   $\mathit{Cod}$.
3. `FinConv X S`: the function-space carrier $S^X$ for finitary semiring and modal-semiring
   convolution over finitely decomposable multimagmas.

## Main declarations

- `Papers.arxiv_2105_00188.PowQuantale`, `PowQuantale.powDom`, `PowQuantale.powCod`.
- `Papers.arxiv_2105_00188.Conv`, `Conv.propVal`, `Conv.idSet`, `Conv.delta`, `Conv.sdelta`,
  `Conv.convDom`, `Conv.convCod`.
- `Papers.arxiv_2105_00188.FinConv`, `FinConv.finMul`, `FinConv.finOne`, `FinConv.finDom`,
  `FinConv.finCod`.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 4 (`\label{S:quantales}`, lines 933–989, 1037–1110).
  - Section 6 (`\label{S:lr-pow}`, lines 1336–1340).
  - Section 7 (`\label{S:conv-alg}`, lines 1596–1606, 1818–1855).

## Formalization Notes

None in this module; see `Papers/arxiv_2105_00188/README.md`.
-/

public section

namespace Papers.arxiv_2105_00188

universe u v

/-! ### 1. Powerset Quantale Carrier `PowQuantale X` -/

/-- Powerset lifting carrier `𝒫 X` of a type `X`, equipped with its complete atomic Boolean
algebra structure and setwise multioperation lifting. -/
@[ext]
structure PowQuantale (X : Type u) where
  /-- Wrap a subset `A : Set X` as an element of `PowQuantale X`. -/
  ofSet ::
  /-- Underlying subset `A : Set X`. -/
  toSet : Set X

namespace PowQuantale

variable {X : Type u}

/-- Membership in `PowQuantale X` delegates to the underlying `Set X`. -/
instance instMembership : Membership X (PowQuantale X) where
  mem A x := x ∈ A.toSet

@[simp]
lemma mem_ofSet {s : Set X} {x : X} : x ∈ ofSet s ↔ x ∈ s := by rfl

@[simp]
lemma mem_toSet {A : PowQuantale X} {x : X} : x ∈ A.toSet ↔ x ∈ A := by rfl

/-- Equivalence between `PowQuantale X` and `Set X`. -/
def equivSet : PowQuantale X ≃ Set X where
  toFun := toSet
  invFun := ofSet
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma equivSet_apply (A : PowQuantale X) : equivSet A = A.toSet := by rfl

@[simp]
lemma equivSet_symm_apply (s : Set X) : equivSet.symm s = ofSet s := by rfl

/-- Set-inclusion partial order on `PowQuantale X`. -/
instance instLE : LE (PowQuantale X) := ⟨fun A B ↦ A.toSet ⊆ B.toSet⟩
/-- Strict subset relation on `PowQuantale X`. -/
instance instLT : LT (PowQuantale X) := ⟨fun A B ↦ A.toSet ⊂ B.toSet⟩
/-- Top element `Set.univ` of `PowQuantale X`. -/
instance instTop : Top (PowQuantale X) := ⟨ofSet Set.univ⟩
/-- Bottom element `∅` of `PowQuantale X`. -/
instance instBot : Bot (PowQuantale X) := ⟨ofSet ∅⟩
/-- Binary union on `PowQuantale X`. -/
instance instMax : Max (PowQuantale X) := ⟨fun A B ↦ ofSet (A.toSet ∪ B.toSet)⟩
/-- Binary intersection on `PowQuantale X`. -/
instance instMin : Min (PowQuantale X) := ⟨fun A B ↦ ofSet (A.toSet ∩ B.toSet)⟩
/-- Arbitrary union on `PowQuantale X`. -/
instance instSupSet : SupSet (PowQuantale X) := ⟨fun S ↦ ofSet (⋃ A ∈ S, A.toSet)⟩
/-- Arbitrary intersection on `PowQuantale X`. -/
instance instInfSet : InfSet (PowQuantale X) := ⟨fun S ↦ ofSet (⋂ A ∈ S, A.toSet)⟩
/-- Boolean complement on `PowQuantale X`. -/
instance instCompl : Compl (PowQuantale X) := ⟨fun A ↦ ofSet A.toSetᶜ⟩
/-- Set difference on `PowQuantale X`. -/
instance instSDiff : SDiff (PowQuantale X) := ⟨fun A B ↦ ofSet (A.toSet \ B.toSet)⟩
/-- Heyting implication on `PowQuantale X`. -/
instance instHImp : HImp (PowQuantale X) := ⟨fun A B ↦ ofSet (A.toSet ⇨ B.toSet)⟩
/-- Co-Heyting negation on `PowQuantale X`. -/
instance instHNot : HNot (PowQuantale X) := ⟨fun A ↦ ofSet (￢A.toSet)⟩

@[simp]
lemma le_iff {A B : PowQuantale X} : A ≤ B ↔ A.toSet ⊆ B.toSet := by rfl

@[simp]
lemma toSet_top : (⊤ : PowQuantale X).toSet = Set.univ := by rfl

@[simp]
lemma toSet_bot : (⊥ : PowQuantale X).toSet = ∅ := by rfl

@[simp]
lemma toSet_sup (A B : PowQuantale X) : (A ⊔ B).toSet = A.toSet ∪ B.toSet := by rfl

@[simp]
lemma toSet_inf (A B : PowQuantale X) : (A ⊓ B).toSet = A.toSet ∩ B.toSet := by rfl

@[simp]
lemma toSet_compl (A : PowQuantale X) : Aᶜ.toSet = A.toSetᶜ := by rfl

@[simp]
lemma toSet_sdiff (A B : PowQuantale X) : (A \ B).toSet = A.toSet \ B.toSet := by rfl

@[simp]
lemma toSet_sSup (S : Set (PowQuantale X)) : (sSup S).toSet = ⋃ A ∈ S, A.toSet := by rfl

@[simp]
lemma toSet_sInf (S : Set (PowQuantale X)) : (sInf S).toSet = ⋂ A ∈ S, A.toSet := by rfl

/-- Complete atomic Boolean algebra structure on `PowQuantale X` inherited from `Set X`. -/
instance instCompleteAtomicBooleanAlgebra : CompleteAtomicBooleanAlgebra (PowQuantale X) :=
  Function.Injective.completeAtomicBooleanAlgebra toSet (fun _ _ ↦ PowQuantale.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun S ↦ by ext x; simp) (fun S ↦ by ext x; simp) rfl rfl (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
lemma toSet_iSup {ι : Sort*} (f : ι → PowQuantale X) : (⨆ i, f i).toSet = ⋃ i, (f i).toSet := by
  rw [iSup, toSet_sSup]
  ext x
  simp

@[simp]
lemma toSet_iInf {ι : Sort*} (f : ι → PowQuantale X) : (⨅ i, f i).toSet = ⋂ i, (f i).toSet := by
  rw [iInf, toSet_sInf]
  ext x
  simp

/-- Setwise composition `A ⊙ B` on `PowQuantale X`. -/
instance instMul [Multimagma X] : Mul (PowQuantale X) where
  mul A B := ofSet (mcompSet A.toSet B.toSet)

@[simp]
lemma toSet_mul [Multimagma X] (A B : PowQuantale X) :
    (A * B).toSet = mcompSet A.toSet B.toSet := by rfl

/-- Unit `E = X_ℓ` of `PowQuantale X` over an $\ell r$-multimagma `X`. -/
instance instOne [LRMultimagma X] : One (PowQuantale X) where
  one := ofSet (leftUnits X)

@[simp]
lemma toSet_one [LRMultimagma X] : (1 : PowQuantale X).toSet = leftUnits X := by rfl

/-- Lifted domain `ℓ(A)` on `PowQuantale X`. -/
def powDom [LRMultimagma X] (A : PowQuantale X) : PowQuantale X :=
  ofSet (leftImage A.toSet)

lemma powDom_def [LRMultimagma X] (A : PowQuantale X) :
    powDom A = ofSet (leftImage A.toSet) := by rfl

@[simp]
lemma toSet_powDom [LRMultimagma X] (A : PowQuantale X) :
    (powDom A).toSet = leftImage A.toSet := by rfl

/-- Lifted codomain `r(A)` on `PowQuantale X`. -/
def powCod [LRMultimagma X] (A : PowQuantale X) : PowQuantale X :=
  ofSet (rightImage A.toSet)

lemma powCod_def [LRMultimagma X] (A : PowQuantale X) :
    powCod A = ofSet (rightImage A.toSet) := by rfl

@[simp]
lemma toSet_powCod [LRMultimagma X] (A : PowQuantale X) :
    (powCod A).toSet = rightImage A.toSet := by rfl

end PowQuantale

/-! ### 2. Convolution Quantale Carrier `Conv X Q` -/

/-- Function-space carrier `Q^X` for convolution quantales and prequantales. -/
@[ext]
structure Conv (X : Type u) (Q : Type v) where
  /-- Wrap a function `X → Q` as an element of `Conv X Q`. -/
  ofFun ::
  /-- Underlying weight function `X → Q`. -/
  toFun : X → Q

namespace Conv

variable {X : Type u} {Q : Type v}

/-- Coercion of `Conv X Q` to functions `X → Q`. -/
instance instCoeFun : CoeFun (Conv X Q) (fun _ ↦ X → Q) where
  coe := toFun

@[simp]
lemma coe_ofFun (f : X → Q) : (ofFun f : X → Q) = f := by rfl

@[simp]
lemma ofFun_apply (f : X → Q) (x : X) : ofFun f x = f x := by rfl

/-- Equivalence between `Conv X Q` and `X → Q`. -/
def equivFun : Conv X Q ≃ (X → Q) where
  toFun := toFun
  invFun := ofFun
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma equivFun_apply (f : Conv X Q) : equivFun f = (f : X → Q) := by rfl

@[simp]
lemma equivFun_symm_apply (f : X → Q) : equivFun.symm f = ofFun f := by rfl

/-- Pointwise order on `Conv X Q`. -/
instance instLE [LE Q] : LE (Conv X Q) := ⟨fun f g ↦ ∀ x, f x ≤ g x⟩
/-- Pointwise strict order on `Conv X Q`. -/
instance instLT [Preorder Q] : LT (Conv X Q) := ⟨fun f g ↦ (∀ x, f x ≤ g x) ∧ ¬∀ x, g x ≤ f x⟩
/-- Pointwise top element on `Conv X Q`. -/
instance instTop [Top Q] : Top (Conv X Q) := ⟨ofFun fun _ ↦ ⊤⟩
/-- Pointwise bottom element on `Conv X Q`. -/
instance instBot [Bot Q] : Bot (Conv X Q) := ⟨ofFun fun _ ↦ ⊥⟩
/-- Pointwise binary join on `Conv X Q`. -/
instance instMax [Max Q] : Max (Conv X Q) := ⟨fun f g ↦ ofFun fun x ↦ f x ⊔ g x⟩
/-- Pointwise binary meet on `Conv X Q`. -/
instance instMin [Min Q] : Min (Conv X Q) := ⟨fun f g ↦ ofFun fun x ↦ f x ⊓ g x⟩
/-- Pointwise arbitrary supremum on `Conv X Q`. -/
instance instSupSet [SupSet Q] : SupSet (Conv X Q) :=
  ⟨fun F ↦ ofFun fun x ↦ sSup ((fun f : Conv X Q ↦ f x) '' F)⟩
/-- Pointwise arbitrary infimum on `Conv X Q`. -/
instance instInfSet [InfSet Q] : InfSet (Conv X Q) :=
  ⟨fun F ↦ ofFun fun x ↦ sInf ((fun f : Conv X Q ↦ f x) '' F)⟩
/-- Pointwise complement on `Conv X Q`. -/
instance instCompl [Compl Q] : Compl (Conv X Q) := ⟨fun f ↦ ofFun fun x ↦ (f x)ᶜ⟩
/-- Pointwise difference on `Conv X Q`. -/
instance instSDiff [SDiff Q] : SDiff (Conv X Q) := ⟨fun f g ↦ ofFun fun x ↦ f x \ g x⟩
/-- Pointwise Heyting implication on `Conv X Q`. -/
instance instHImp [HImp Q] : HImp (Conv X Q) := ⟨fun f g ↦ ofFun fun x ↦ f x ⇨ g x⟩
/-- Pointwise co-Heyting negation on `Conv X Q`. -/
instance instHNot [HNot Q] : HNot (Conv X Q) := ⟨fun f ↦ ofFun fun x ↦ ￢f x⟩

@[simp]
lemma le_iff [LE Q] {f g : Conv X Q} : f ≤ g ↔ ∀ x, f x ≤ g x := by rfl

@[simp]
lemma top_apply [Top Q] (x : X) : (⊤ : Conv X Q) x = ⊤ := by rfl

@[simp]
lemma bot_apply [Bot Q] (x : X) : (⊥ : Conv X Q) x = ⊥ := by rfl

@[simp]
lemma sup_apply [Max Q] (f g : Conv X Q) (x : X) : (f ⊔ g) x = f x ⊔ g x := by rfl

@[simp]
lemma inf_apply [Min Q] (f g : Conv X Q) (x : X) : (f ⊓ g) x = f x ⊓ g x := by rfl

@[simp]
lemma compl_apply [Compl Q] (f : Conv X Q) (x : X) : fᶜ x = (f x)ᶜ := by rfl

@[simp]
lemma sdiff_apply [SDiff Q] (f g : Conv X Q) (x : X) : (f \ g) x = f x \ g x := by rfl

@[simp]
lemma sSup_apply [CompleteLattice Q] (F : Set (Conv X Q)) (x : X) :
    (sSup F) x = ⨆ f ∈ F, f x := by
  change sSup ((fun f : Conv X Q ↦ f x) '' F) = ⨆ f ∈ F, f x
  rw [sSup_image]

@[simp]
lemma sInf_apply [CompleteLattice Q] (F : Set (Conv X Q)) (x : X) :
    (sInf F) x = ⨅ f ∈ F, f x := by
  change sInf ((fun f : Conv X Q ↦ f x) '' F) = ⨅ f ∈ F, f x
  rw [sInf_image]

/-- Pointwise complete lattice structure on `Conv X Q`. -/
instance instCompleteLattice [CompleteLattice Q] : CompleteLattice (Conv X Q) :=
  Function.Injective.completeLattice toFun (fun _ _ ↦ Conv.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun F ↦ by ext x; simp) (fun F ↦ by ext x; simp) rfl rfl

@[simp]
lemma iSup_apply [CompleteLattice Q] {ι : Sort*} (f : ι → Conv X Q) (x : X) :
    (⨆ i, f i) x = ⨆ i, f i x := by
  rw [iSup, sSup_apply, iSup_range]

@[simp]
lemma iInf_apply [CompleteLattice Q] {ι : Sort*} (f : ι → Conv X Q) (x : X) :
    (⨅ i, f i) x = ⨅ i, f i x := by
  rw [iInf, sInf_apply, iInf_range]

/-- Pointwise completely distributive lattice structure on `Conv X Q`. -/
instance instCompleteDistribLattice [CompleteDistribLattice Q] :
    CompleteDistribLattice (Conv X Q) :=
  Function.Injective.completeDistribLattice toFun (fun _ _ ↦ Conv.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun F ↦ by ext x; simp) (fun F ↦ by ext x; simp)
    rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise complete Boolean algebra structure on `Conv X Q`. -/
instance instCompleteBooleanAlgebra [CompleteBooleanAlgebra Q] :
    CompleteBooleanAlgebra (Conv X Q) :=
  Function.Injective.completeBooleanAlgebra toFun (fun _ _ ↦ Conv.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun F ↦ by ext x; simp) (fun F ↦ by ext x; simp)
    rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Convolution `(f * g)(x) = ⨆_{x ∈ y ⊙ z} f(y) · g(z)` on `Conv X Q`. -/
instance instMul [Multimagma X] [CompleteLattice Q] [Mul Q] : Mul (Conv X Q) where
  mul f g := ofFun fun x ↦ ⨆ (y : X) (z : X) (_ : x ∈ Multimagma.mcomp y z), f y * g z

lemma mul_def [Multimagma X] [CompleteLattice Q] [Mul Q] (f g : Conv X Q) :
    f * g = ofFun fun x ↦ ⨆ (y : X) (z : X) (_ : x ∈ Multimagma.mcomp y z), f y * g z := by rfl

@[simp]
lemma mul_apply [Multimagma X] [CompleteLattice Q] [Mul Q] (f g : Conv X Q) (x : X) :
    (f * g) x = ⨆ (y : X) (z : X) (_ : x ∈ Multimagma.mcomp y z), f y * g z := by rfl

/-- Iverson truth-value bracket `[P] : Q`, equal to `1` if `P` holds and `⊥` otherwise. -/
noncomputable def propVal (Q : Type v) [Bot Q] [One Q] (P : Prop) : Q :=
  have := Classical.propDecidable P
  if P then 1 else ⊥

@[simp]
lemma propVal_true [Bot Q] [One Q] : propVal Q True = 1 := by
  simp [propVal]

@[simp]
lemma propVal_false [Bot Q] [One Q] : propVal Q False = ⊥ := by
  simp [propVal]

lemma propVal_pos [Bot Q] [One Q] {P : Prop} (h : P) : propVal Q P = 1 := by
  simp [propVal, h]

lemma propVal_neg [Bot Q] [One Q] {P : Prop} (h : ¬P) : propVal Q P = ⊥ := by
  simp [propVal, h]

/-- Characteristic indicator `idSet S : Conv X Q` mapping `x ∈ S` to `1` and `x ∉ S` to `⊥`. -/
noncomputable def idSet [Bot Q] [One Q] (S : Set X) : Conv X Q :=
  ofFun fun x ↦ propVal Q (x ∈ S)

lemma idSet_def [Bot Q] [One Q] (S : Set X) :
    idSet (Q := Q) S = ofFun fun x ↦ propVal Q (x ∈ S) := by rfl

@[simp]
lemma idSet_apply [Bot Q] [One Q] (S : Set X) (x : X) : idSet S x = propVal Q (x ∈ S) := by rfl

/-- Convolution identity `id_E(x) = [x ∈ X_ℓ]` over an $\ell r$-multimagma `X`. -/
noncomputable instance instOne [LRMultimagma X] [Bot Q] [One Q] : One (Conv X Q) where
  one := idSet (leftUnits X)

lemma one_def [LRMultimagma X] [Bot Q] [One Q] : (1 : Conv X Q) = idSet (leftUnits X) := by rfl

@[simp]
lemma one_apply [LRMultimagma X] [Bot Q] [One Q] (x : X) :
    (1 : Conv X Q) x = propVal Q (x ∈ leftUnits X) := by rfl

/-- Point-mass indicator `δ_x : Conv X Q` with `δ_x(y) = [y = x]`. -/
noncomputable def delta [Bot Q] [One Q] (x : X) : Conv X Q :=
  ofFun fun y ↦ propVal Q (y = x)

lemma delta_def [Bot Q] [One Q] (x : X) :
    delta (Q := Q) x = ofFun fun y ↦ propVal Q (y = x) := by rfl

@[simp]
lemma delta_apply [Bot Q] [One Q] (x y : X) : delta (Q := Q) x y = propVal Q (y = x) := by rfl

/-- Scalar point-mass `δ^α_x : Conv X Q` mapping `x` to `α` and every `y ≠ x` to `⊥`
(equal to `α · δ_x` whenever `Q` is a unital prequantale). -/
noncomputable def sdelta [Bot Q] (x : X) (a : Q) : Conv X Q :=
  ofFun fun y ↦ have := Classical.propDecidable (y = x); if y = x then a else ⊥

lemma sdelta_def [Bot Q] (x : X) (a : Q) :
    sdelta x a = ofFun fun y ↦ (have := Classical.propDecidable (y = x); if y = x then a else ⊥) :=
  by rfl

@[simp]
lemma sdelta_apply_self [Bot Q] (x : X) (a : Q) : sdelta x a x = a := by
  simp [sdelta]

lemma sdelta_apply_of_ne [Bot Q] {x y : X} (h : y ≠ x) (a : Q) : sdelta x a y = ⊥ := by
  simp [sdelta, h]

/-- Convolution domain `Dom(f) = ⨆ x : X, sdelta (ℓ x) (dom (f x))`. -/
noncomputable def convDom [CompleteLattice Q] (leftMap : X → X) (dom : Q → Q)
    (f : Conv X Q) : Conv X Q :=
  ⨆ x : X, sdelta (leftMap x) (dom (f x))

lemma convDom_def [CompleteLattice Q] (leftMap : X → X) (dom : Q → Q) (f : Conv X Q) :
    convDom leftMap dom f = ⨆ x : X, sdelta (leftMap x) (dom (f x)) := by rfl

@[simp]
lemma convDom_apply [CompleteLattice Q] (leftMap : X → X) (dom : Q → Q) (f : Conv X Q) (y : X) :
    convDom leftMap dom f y = ⨆ (x : X) (_ : leftMap x = y), dom (f x) := by
  rw [convDom_def, iSup_apply]
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    by_cases h : y = leftMap x
    · subst h
      rw [sdelta_apply_self]
      exact le_iSup₂_of_le x rfl le_rfl
    · rw [sdelta_apply_of_ne h]
      exact bot_le
  · refine iSup₂_le fun x hx ↦ ?_
    subst hx
    exact le_iSup_of_le x (by rw [sdelta_apply_self])

/-- Convolution codomain `Cod(f) = ⨆ x : X, sdelta (r x) (cod (f x))`. -/
noncomputable def convCod [CompleteLattice Q] (rightMap : X → X) (cod : Q → Q)
    (f : Conv X Q) : Conv X Q :=
  ⨆ x : X, sdelta (rightMap x) (cod (f x))

lemma convCod_def [CompleteLattice Q] (rightMap : X → X) (cod : Q → Q) (f : Conv X Q) :
    convCod rightMap cod f = ⨆ x : X, sdelta (rightMap x) (cod (f x)) := by rfl

@[simp]
lemma convCod_apply [CompleteLattice Q] (rightMap : X → X) (cod : Q → Q) (f : Conv X Q) (y : X) :
    convCod rightMap cod f y = ⨆ (x : X) (_ : rightMap x = y), cod (f x) :=
  convDom_apply rightMap cod f y

end Conv

/-! ### 3. Finitary Convolution Carrier `FinConv X S` -/

/-- Function-space carrier `S^X` for finitary semiring convolution over a finitely decomposable
multimagma `X`. -/
@[ext]
structure FinConv (X : Type u) (S : Type v) where
  /-- Wrap a function `X → S` as an element of `FinConv X S`. -/
  ofFun ::
  /-- Underlying weight function `X → S`. -/
  toFun : X → S

namespace FinConv

variable {X : Type u} {S : Type v}

/-- Coercion of `FinConv X S` to functions `X → S`. -/
instance instCoeFun : CoeFun (FinConv X S) (fun _ ↦ X → S) where
  coe := toFun

@[simp]
lemma coe_ofFun (f : X → S) : (ofFun f : X → S) = f := by rfl

@[simp]
lemma ofFun_apply (f : X → S) (x : X) : ofFun f x = f x := by rfl

/-- Pointwise zero function in `FinConv X S`. -/
instance instZero [Zero S] : Zero (FinConv X S) := ⟨ofFun fun _ ↦ 0⟩
/-- Pointwise addition in `FinConv X S`. -/
instance instAdd [Add S] : Add (FinConv X S) := ⟨fun f g ↦ ofFun fun x ↦ f x + g x⟩
/-- Pointwise natural scalar multiplication in `FinConv X S`. -/
instance instSMulNat [SMul ℕ S] : SMul ℕ (FinConv X S) := ⟨fun n f ↦ ofFun fun x ↦ n • f x⟩

@[simp]
lemma zero_apply [Zero S] (x : X) : (0 : FinConv X S) x = 0 := by rfl

@[simp]
lemma add_apply [Add S] (f g : FinConv X S) (x : X) : (f + g) x = f x + g x := by rfl

@[simp]
lemma nsmul_apply [SMul ℕ S] (n : ℕ) (f : FinConv X S) (x : X) : (n • f) x = n • f x := by rfl

/-- Pointwise additive commutative monoid structure on `FinConv X S`. -/
instance instAddCommMonoid [AddCommMonoid S] : AddCommMonoid (FinConv X S) :=
  Function.Injective.addCommMonoid toFun (fun _ _ ↦ FinConv.ext) rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- Finitary convolution `(f * g)(x) = ∑_{(y, z) : x ∈ y ⊙ z} f(y) * g(z)` when `X` is finitely
decomposable. -/
noncomputable def finMul [Multimagma X] [AddCommMonoid S] [Mul S]
    (hfd : IsFinitelyDecomposable X) (f g : FinConv X S) : FinConv X S :=
  ofFun fun x ↦ ∑ p ∈ decompFinset hfd x, f p.1 * g p.2

@[simp]
lemma finMul_apply [Multimagma X] [AddCommMonoid S] [Mul S]
    (hfd : IsFinitelyDecomposable X) (f g : FinConv X S) (x : X) :
    finMul hfd f g x = ∑ p ∈ decompFinset hfd x, f p.1 * g p.2 := by rfl

/-- Finitary unit `id_E : FinConv X S` mapping `x ∈ X_ℓ` to `1` and `x ∉ X_ℓ` to `0`. -/
noncomputable def finOne [LRMultimagma X] [Zero S] [One S] : FinConv X S :=
  ofFun fun x ↦ have := Classical.propDecidable (x ∈ leftUnits X); if x ∈ leftUnits X then 1 else 0

@[simp]
lemma finOne_apply [LRMultimagma X] [Zero S] [One S] (x : X) :
    (finOne : FinConv X S) x =
      (have := Classical.propDecidable (x ∈ leftUnits X); if x ∈ leftUnits X then 1 else 0) := by
  rfl

/-- Finitary convolution domain `Dom(f)(x) = ∑_{y : ℓ(y) = x} dom(f(y))` under finite
$\ell r$-fibres. -/
noncomputable def finDom [LRMultimagma X] [AddCommMonoid S] (dom : S → S)
    (hfib : HasFiniteLRFibres X) (f : FinConv X S) : FinConv X S :=
  ofFun fun x ↦ ∑ y ∈ leftFibreFinset hfib x, dom (f y)

@[simp]
lemma finDom_apply [LRMultimagma X] [AddCommMonoid S] (dom : S → S)
    (hfib : HasFiniteLRFibres X) (f : FinConv X S) (x : X) :
    finDom dom hfib f x = ∑ y ∈ leftFibreFinset hfib x, dom (f y) := by rfl

/-- Finitary convolution codomain `Cod(f)(x) = ∑_{y : r(y) = x} cod(f(y))` under finite
$\ell r$-fibres. -/
noncomputable def finCod [LRMultimagma X] [AddCommMonoid S] (cod : S → S)
    (hfib : HasFiniteLRFibres X) (f : FinConv X S) : FinConv X S :=
  ofFun fun x ↦ ∑ y ∈ rightFibreFinset hfib x, cod (f y)

@[simp]
lemma finCod_apply [LRMultimagma X] [AddCommMonoid S] (cod : S → S)
    (hfib : HasFiniteLRFibres X) (f : FinConv X S) (x : X) :
    finCod cod hfib f x = ∑ y ∈ rightFibreFinset hfib x, cod (f y) := by rfl

end FinConv

end Papers.arxiv_2105_00188

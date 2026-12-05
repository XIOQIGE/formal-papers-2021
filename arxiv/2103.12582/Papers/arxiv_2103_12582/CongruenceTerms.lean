module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Algebras
   describing pseudocomplemented, relatively pseudocomplemented and sectionally
   pseudocomplemented posets", arXiv:2103.12582, https://arxiv.org/abs/2103.12582. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12582.ConeAlgebras
public import Papers.arxiv_2103_12582.SectionalAlgebras
public import Papers.arxiv_2103_12582.UniversalCriteria

/-!
# Algebraic Signatures and Section 6 Congruence Theorems

First-order algebraic signatures, assigned algebra carrier wrappers (`StoneAssignedAlg`,
`RelPcAssignedAlg`, `SectPcAssignedAlg`, `SectPcTopAssignedAlg`), explicit syntactic Maltsev,
Snášel majority, and Csákány weak-regularity terms, and Section 6 congruence theorems
(parts (i)–(v)) for `arXiv:2103.12582v1`.

## Main declarations

- `StoneAlgFunc`, `stoneAlgLang`, `StoneAssignedAlg`, `RelPcAlgFunc`, `relPcAlgLang`,
  `RelPcAssignedAlg`, `SectPcAlgFunc`, `sectPcAlgLang`, `SectPcAssignedAlg`,
  `SectPcTopAlgFunc`, `sectPcTopAlgLang`, `SectPcTopAssignedAlg`: signatures and carrier wrappers.
- `stoneMajorityTerm`, `relPcMaltsevTerm`, `relPcWeakRegBinTerms`, `relPcWeakRegQuatTerms`,
  `sectPcMajorityTerm`, `sectPcTopMajorityTerm`, `sectPcTopRegWeakRegBinTerms`,
  `sectPcTopWeakRegQuatTerms`, `sectPcTopMaltsevTerm`, `sectPcTopStrongWeakRegBinTerms`:
  syntactic Maltsev, majority, and weak-regularity terms.
- Section 6(i)–(v) theorems (both fixed-directoid and existential assigned-algebra forms):
  `isCongruenceDistributive_stoneAssignedAlg`,
  `exists_stoneAssignedAlg_isCongruenceDistributive`,
  `isCongruencePermutable_and_weaklyRegular_relPcAssignedAlg`,
  `exists_relPcAssignedAlg_isCongruencePermutable_and_weaklyRegular`,
  `isCongruenceDistributive_sectPcAssignedAlg`,
  `exists_sectPcAssignedAlg_isCongruenceDistributive`,
  `isCongruenceDistributive_and_weaklyRegular_sectPcTopAssignedAlg`,
  `exists_sectPcTopAssignedAlg_isCongruenceDistributive_and_weaklyRegular`,
  `isArithmetical_and_weaklyRegular_stronglySectPcTopAssignedAlg`,
  `exists_stronglySectPcTopAssignedAlg_isArithmetical_and_weaklyRegular`.

## Formalization Notes

In Section 6, proof of part (iv) (`arXiv:2103.12582v1`), the brief note relies on `x ∘ x ≈ 1`
and `1 ∘ x ≈ x` as in part (ii). Without assuming `x ≤ (x ∘ y) ∘ y`, `t₀(x, y) = x ∘ y` and
`t₁(x, y) = y ∘ x` need not satisfy `((x ∘ y) ∘ y) ⊓ x = x`; using
`t₀(x, y) = (x ⊔ y) ∘ y` and `t₁(x, y) = (y ⊔ x) ∘ x` (`sectPcTopRegWeakRegBinTerms`) gives
`x ≤ x ⊔ y ≤ ((x ⊔ y) ∘ y) ∘ y`, proving part (iv) unconditionally as stated.
-/

public section

namespace Papers.arxiv_2103_12582

open Order FirstOrder FirstOrder.Language

/-! ### 1. Algebraic Languages and Assigned Algebra Carriers -/

/-- Function symbols of signature `(⊔, ⊓, *, 0)` of type `(2, 2, 1, 0)` for Stone poset assigned
algebras. -/
inductive StoneAlgFunc : ℕ → Type
  /-- Binary join-directoid operation symbol `⊔`. -/ | supOp : StoneAlgFunc 2
  /-- Binary meet-directoid operation symbol `⊓`. -/ | infOp : StoneAlgFunc 2
  /-- Unary pseudocomplementation symbol `*`. -/ | starOp : StoneAlgFunc 1
  /-- Nullary bottom constant symbol `0`. -/ | zeroOp : StoneAlgFunc 0
  deriving DecidableEq

/-- Canonical algebraic language of type `(2, 2, 1, 0)` for Stone poset assigned algebras. -/
@[expose, reducible] def stoneAlgLang : Language.{0, 0} := ⟨StoneAlgFunc, fun _ ↦ Empty⟩

/-- Definitional unfolding of `stoneAlgLang`. -/
theorem stoneAlgLang_def : stoneAlgLang = ⟨StoneAlgFunc, fun _ ↦ Empty⟩ := rfl

/-- `stoneAlgLang` has no relation symbols and is algebraic. -/
instance instIsAlgebraicStoneAlgLang : stoneAlgLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Carrier wrapper equipping `P` with the `stoneAlgLang`-structure `(P, ⊔, ⊓, *, 0)`. -/
@[ext]
structure StoneAssignedAlg (P : Type*) (sup inf : P → P → P) (star : P → P) (zero : P) where
  /-- Wrap an element of `P` in `StoneAssignedAlg`. -/ ofCarrier ::
  /-- Underlying element of `P`. -/ toCarrier : P

namespace StoneAssignedAlg
section CarrierAPI
variable {P : Type*} {sup inf : P → P → P} {star : P → P} {zero : P}

@[simp] theorem toCarrier_ofCarrier (x : P) :
    (ofCarrier x : StoneAssignedAlg P sup inf star zero).toCarrier = x := rfl

@[simp, grind =] theorem ofCarrier_toCarrier (x : StoneAssignedAlg P sup inf star zero) :
    ofCarrier x.toCarrier = x := rfl

/-- Canonical bijection between `StoneAssignedAlg P sup inf star zero` and `P`. -/
@[expose]
def equiv (P : Type*) (sup inf : P → P → P) (star : P → P) (zero : P) :
    StoneAssignedAlg P sup inf star zero ≃ P := ⟨toCarrier, ofCarrier, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `StoneAssignedAlg.equiv`. -/
theorem equiv_def (P : Type*) (sup inf : P → P → P) (star : P → P) (zero : P) :
    equiv P sup inf star zero = ⟨toCarrier, ofCarrier, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : StoneAssignedAlg P sup inf star zero) :
    equiv P sup inf star zero x = x.toCarrier := rfl

@[simp, grind =] theorem equiv_symm_apply (x : P) :
    (equiv P sup inf star zero).symm x = ofCarrier x := rfl

/-- `StoneAssignedAlg` is inhabited by `⟨zero⟩`. -/
instance instInhabited : Inhabited (StoneAssignedAlg P sup inf star zero) := ⟨⟨zero⟩⟩

/-- `StoneAssignedAlg` inherits nontriviality from `P`. -/
instance instNontrivial [Nontrivial P] : Nontrivial (StoneAssignedAlg P sup inf star zero) :=
  (equiv P sup inf star zero).nontrivial

/-- Canonical `stoneAlgLang`-structure on `StoneAssignedAlg P sup inf star zero`. -/
instance instStructure : stoneAlgLang.Structure (StoneAssignedAlg P sup inf star zero) where
  funMap {n} f x := match n, f with
    | 2, .supOp => ⟨sup (x 0).toCarrier (x 1).toCarrier⟩
    | 2, .infOp => ⟨inf (x 0).toCarrier (x 1).toCarrier⟩
    | 1, .starOp => ⟨star (x 0).toCarrier⟩
    | 0, .zeroOp => ⟨zero⟩
  RelMap {_} r _ := Empty.elim r

@[simp, grind =] theorem funMap_supOp (x : Fin 2 → StoneAssignedAlg P sup inf star zero) :
    Structure.funMap (L := stoneAlgLang) .supOp x =
      ⟨sup (x 0).toCarrier (x 1).toCarrier⟩ := rfl

@[simp, grind =] theorem funMap_infOp (x : Fin 2 → StoneAssignedAlg P sup inf star zero) :
    Structure.funMap (L := stoneAlgLang) .infOp x =
      ⟨inf (x 0).toCarrier (x 1).toCarrier⟩ := rfl

@[simp, grind =] theorem funMap_starOp (x : Fin 1 → StoneAssignedAlg P sup inf star zero) :
    Structure.funMap (L := stoneAlgLang) .starOp x = ⟨star (x 0).toCarrier⟩ := rfl

@[simp, grind =] theorem funMap_zeroOp (x : Fin 0 → StoneAssignedAlg P sup inf star zero) :
    Structure.funMap (L := stoneAlgLang) .zeroOp x = ⟨zero⟩ := rfl

end CarrierAPI
end StoneAssignedAlg

/-- Function symbols of signature `(⊓, *, 1)` of type `(2, 2, 0)` for relatively pseudocomplemented
poset assigned algebras. -/
inductive RelPcAlgFunc : ℕ → Type
  /-- Binary meet-directoid operation symbol `⊓`. -/ | infOp : RelPcAlgFunc 2
  /-- Binary relative pseudocomplementation symbol `*`. -/ | impOp : RelPcAlgFunc 2
  /-- Nullary top constant symbol `1`. -/ | oneOp : RelPcAlgFunc 0
  deriving DecidableEq

/-- Canonical algebraic language of type `(2, 2, 0)` for relatively pseudocomplemented poset
assigned algebras. -/
@[expose, reducible] def relPcAlgLang : Language.{0, 0} := ⟨RelPcAlgFunc, fun _ ↦ Empty⟩

/-- Definitional unfolding of `relPcAlgLang`. -/
theorem relPcAlgLang_def : relPcAlgLang = ⟨RelPcAlgFunc, fun _ ↦ Empty⟩ := rfl

/-- `relPcAlgLang` has no relation symbols and is algebraic. -/
instance instIsAlgebraicRelPcAlgLang : relPcAlgLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Carrier wrapper equipping `P` with the `relPcAlgLang`-structure `(P, ⊓, *, 1)`. -/
@[ext]
structure RelPcAssignedAlg (P : Type*) (inf imp : P → P → P) (one : P) where
  /-- Wrap an element of `P` in `RelPcAssignedAlg`. -/ ofCarrier ::
  /-- Underlying element of `P`. -/ toCarrier : P

namespace RelPcAssignedAlg
section CarrierAPI
variable {P : Type*} {inf imp : P → P → P} {one : P}

@[simp] theorem toCarrier_ofCarrier (x : P) :
    (ofCarrier x : RelPcAssignedAlg P inf imp one).toCarrier = x := rfl

@[simp, grind =] theorem ofCarrier_toCarrier (x : RelPcAssignedAlg P inf imp one) :
    ofCarrier x.toCarrier = x := rfl

/-- Canonical bijection between `RelPcAssignedAlg P inf imp one` and `P`. -/
@[expose]
def equiv (P : Type*) (inf imp : P → P → P) (one : P) : RelPcAssignedAlg P inf imp one ≃ P :=
  ⟨toCarrier, ofCarrier, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `RelPcAssignedAlg.equiv`. -/
theorem equiv_def (P : Type*) (inf imp : P → P → P) (one : P) :
    equiv P inf imp one = ⟨toCarrier, ofCarrier, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : RelPcAssignedAlg P inf imp one) :
    equiv P inf imp one x = x.toCarrier := rfl

@[simp, grind =] theorem equiv_symm_apply (x : P) :
    (equiv P inf imp one).symm x = ofCarrier x := rfl

/-- `RelPcAssignedAlg` is inhabited by `⟨one⟩`. -/
instance instInhabited : Inhabited (RelPcAssignedAlg P inf imp one) := ⟨⟨one⟩⟩

/-- `RelPcAssignedAlg` inherits nontriviality from `P`. -/
instance instNontrivial [Nontrivial P] : Nontrivial (RelPcAssignedAlg P inf imp one) :=
  (equiv P inf imp one).nontrivial

/-- Canonical `relPcAlgLang`-structure on `RelPcAssignedAlg P inf imp one`. -/
instance instStructure : relPcAlgLang.Structure (RelPcAssignedAlg P inf imp one) where
  funMap {n} f x := match n, f with
    | 2, .infOp => ⟨inf (x 0).toCarrier (x 1).toCarrier⟩
    | 2, .impOp => ⟨imp (x 0).toCarrier (x 1).toCarrier⟩
    | 0, .oneOp => ⟨one⟩
  RelMap {_} r _ := Empty.elim r

@[simp, grind =] theorem funMap_infOp (x : Fin 2 → RelPcAssignedAlg P inf imp one) :
    Structure.funMap (L := relPcAlgLang) .infOp x =
      ⟨inf (x 0).toCarrier (x 1).toCarrier⟩ := rfl

@[simp, grind =] theorem funMap_impOp (x : Fin 2 → RelPcAssignedAlg P inf imp one) :
    Structure.funMap (L := relPcAlgLang) .impOp x =
      ⟨imp (x 0).toCarrier (x 1).toCarrier⟩ := rfl

@[simp, grind =] theorem funMap_oneOp (x : Fin 0 → RelPcAssignedAlg P inf imp one) :
    Structure.funMap (L := relPcAlgLang) .oneOp x = ⟨one⟩ := rfl

end CarrierAPI
end RelPcAssignedAlg

/-- Function symbols of signature `(⊔, ⊓, ∘)` of type `(2, 2, 2)` for sectionally
pseudocomplemented poset assigned algebras. -/
inductive SectPcAlgFunc : ℕ → Type
  /-- Binary join-directoid operation symbol `⊔`. -/ | supOp : SectPcAlgFunc 2
  /-- Binary meet-directoid operation symbol `⊓`. -/ | infOp : SectPcAlgFunc 2
  /-- Binary sectional pseudocomplementation symbol `∘`. -/ | sectImpOp : SectPcAlgFunc 2
  deriving DecidableEq

/-- Canonical algebraic language of type `(2, 2, 2)` for sectionally pseudocomplemented poset
assigned algebras. -/
@[expose, reducible] def sectPcAlgLang : Language.{0, 0} := ⟨SectPcAlgFunc, fun _ ↦ Empty⟩

/-- Definitional unfolding of `sectPcAlgLang`. -/
theorem sectPcAlgLang_def : sectPcAlgLang = ⟨SectPcAlgFunc, fun _ ↦ Empty⟩ := rfl

/-- `sectPcAlgLang` has no relation symbols and is algebraic. -/
instance instIsAlgebraicSectPcAlgLang : sectPcAlgLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Carrier wrapper equipping `P` with the `sectPcAlgLang`-structure `(P, ⊔, ⊓, ∘)`. -/
@[ext]
structure SectPcAssignedAlg (P : Type*) (sup inf sectImp : P → P → P) where
  /-- Wrap an element of `P` in `SectPcAssignedAlg`. -/ ofCarrier ::
  /-- Underlying element of `P`. -/ toCarrier : P

namespace SectPcAssignedAlg
section CarrierAPI
variable {P : Type*} {sup inf sectImp : P → P → P}

@[simp] theorem toCarrier_ofCarrier (x : P) :
    (ofCarrier x : SectPcAssignedAlg P sup inf sectImp).toCarrier = x := rfl

@[simp, grind =] theorem ofCarrier_toCarrier (x : SectPcAssignedAlg P sup inf sectImp) :
    ofCarrier x.toCarrier = x := rfl

/-- Canonical bijection between `SectPcAssignedAlg P sup inf sectImp` and `P`. -/
@[expose]
def equiv (P : Type*) (sup inf sectImp : P → P → P) : SectPcAssignedAlg P sup inf sectImp ≃ P :=
  ⟨toCarrier, ofCarrier, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `SectPcAssignedAlg.equiv`. -/
theorem equiv_def (P : Type*) (sup inf sectImp : P → P → P) :
    equiv P sup inf sectImp = ⟨toCarrier, ofCarrier, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : SectPcAssignedAlg P sup inf sectImp) :
    equiv P sup inf sectImp x = x.toCarrier := rfl

@[simp, grind =] theorem equiv_symm_apply (x : P) :
    (equiv P sup inf sectImp).symm x = ofCarrier x := rfl

/-- `SectPcAssignedAlg` inherits nonemptiness from `P`. -/
instance instNonempty [Nonempty P] : Nonempty (SectPcAssignedAlg P sup inf sectImp) :=
  Nonempty.map ofCarrier ‹Nonempty P›

/-- `SectPcAssignedAlg` inherits nontriviality from `P`. -/
instance instNontrivial [Nontrivial P] : Nontrivial (SectPcAssignedAlg P sup inf sectImp) :=
  (equiv P sup inf sectImp).nontrivial

/-- Canonical `sectPcAlgLang`-structure on `SectPcAssignedAlg P sup inf sectImp`. -/
instance instStructure : sectPcAlgLang.Structure (SectPcAssignedAlg P sup inf sectImp) where
  funMap {n} f x := match n, f with
    | 2, .supOp => ⟨sup (x 0).toCarrier (x 1).toCarrier⟩
    | 2, .infOp => ⟨inf (x 0).toCarrier (x 1).toCarrier⟩
    | 2, .sectImpOp => ⟨sectImp (x 0).toCarrier (x 1).toCarrier⟩
  RelMap {_} r _ := Empty.elim r

@[simp, grind =] theorem funMap_supOp (x : Fin 2 → SectPcAssignedAlg P sup inf sectImp) :
    Structure.funMap (L := sectPcAlgLang) .supOp x =
      ⟨sup (x 0).toCarrier (x 1).toCarrier⟩ := rfl

@[simp, grind =] theorem funMap_infOp (x : Fin 2 → SectPcAssignedAlg P sup inf sectImp) :
    Structure.funMap (L := sectPcAlgLang) .infOp x =
      ⟨inf (x 0).toCarrier (x 1).toCarrier⟩ := rfl

@[simp, grind =] theorem funMap_sectImpOp (x : Fin 2 → SectPcAssignedAlg P sup inf sectImp) :
    Structure.funMap (L := sectPcAlgLang) .sectImpOp x =
      ⟨sectImp (x 0).toCarrier (x 1).toCarrier⟩ := rfl

end CarrierAPI
end SectPcAssignedAlg

/-- Function symbols of signature `(⊔, ⊓, ∘, 1)` of type `(2, 2, 2, 0)` for unital and strongly
sectionally pseudocomplemented poset assigned algebras. -/
inductive SectPcTopAlgFunc : ℕ → Type
  /-- Binary join-directoid operation symbol `⊔`. -/ | supOp : SectPcTopAlgFunc 2
  /-- Binary meet-directoid operation symbol `⊓`. -/ | infOp : SectPcTopAlgFunc 2
  /-- Binary sectional pseudocomplementation symbol `∘`. -/ | sectImpOp : SectPcTopAlgFunc 2
  /-- Nullary top constant symbol `1`. -/ | oneOp : SectPcTopAlgFunc 0
  deriving DecidableEq

/-- Canonical algebraic language of type `(2, 2, 2, 0)` for unital and strongly sectionally
pseudocomplemented poset assigned algebras. -/
@[expose, reducible] def sectPcTopAlgLang : Language.{0, 0} := ⟨SectPcTopAlgFunc, fun _ ↦ Empty⟩

/-- Definitional unfolding of `sectPcTopAlgLang`. -/
theorem sectPcTopAlgLang_def : sectPcTopAlgLang = ⟨SectPcTopAlgFunc, fun _ ↦ Empty⟩ := rfl

/-- `sectPcTopAlgLang` has no relation symbols and is algebraic. -/
instance instIsAlgebraicSectPcTopAlgLang : sectPcTopAlgLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Carrier wrapper equipping `P` with the `sectPcTopAlgLang`-structure `(P, ⊔, ⊓, ∘, 1)`. -/
@[ext]
structure SectPcTopAssignedAlg (P : Type*) (sup inf sectImp : P → P → P) (one : P) where
  /-- Wrap an element of `P` in `SectPcTopAssignedAlg`. -/ ofCarrier ::
  /-- Underlying element of `P`. -/ toCarrier : P

namespace SectPcTopAssignedAlg
section CarrierAPI
variable {P : Type*} {sup inf sectImp : P → P → P} {one : P}

@[simp] theorem toCarrier_ofCarrier (x : P) :
    (ofCarrier x : SectPcTopAssignedAlg P sup inf sectImp one).toCarrier = x := rfl

@[simp, grind =] theorem ofCarrier_toCarrier (x : SectPcTopAssignedAlg P sup inf sectImp one) :
    ofCarrier x.toCarrier = x := rfl

/-- Canonical bijection between `SectPcTopAssignedAlg P sup inf sectImp one` and `P`. -/
@[expose]
def equiv (P : Type*) (sup inf sectImp : P → P → P) (one : P) :
    SectPcTopAssignedAlg P sup inf sectImp one ≃ P :=
  ⟨toCarrier, ofCarrier, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `SectPcTopAssignedAlg.equiv`. -/
theorem equiv_def (P : Type*) (sup inf sectImp : P → P → P) (one : P) :
    equiv P sup inf sectImp one = ⟨toCarrier, ofCarrier, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : SectPcTopAssignedAlg P sup inf sectImp one) :
    equiv P sup inf sectImp one x = x.toCarrier := rfl

@[simp, grind =] theorem equiv_symm_apply (x : P) :
    (equiv P sup inf sectImp one).symm x = ofCarrier x := rfl

/-- `SectPcTopAssignedAlg` is inhabited by `⟨one⟩`. -/
instance instInhabited : Inhabited (SectPcTopAssignedAlg P sup inf sectImp one) := ⟨⟨one⟩⟩

/-- `SectPcTopAssignedAlg` inherits nontriviality from `P`. -/
instance instNontrivial [Nontrivial P] :
    Nontrivial (SectPcTopAssignedAlg P sup inf sectImp one) :=
  (equiv P sup inf sectImp one).nontrivial

/-- Canonical `sectPcTopAlgLang`-structure on `SectPcTopAssignedAlg P sup inf sectImp one`. -/
instance instStructure :
    sectPcTopAlgLang.Structure (SectPcTopAssignedAlg P sup inf sectImp one) where
  funMap {n} f x := match n, f with
    | 2, .supOp => ⟨sup (x 0).toCarrier (x 1).toCarrier⟩
    | 2, .infOp => ⟨inf (x 0).toCarrier (x 1).toCarrier⟩
    | 2, .sectImpOp => ⟨sectImp (x 0).toCarrier (x 1).toCarrier⟩
    | 0, .oneOp => ⟨one⟩
  RelMap {_} r _ := Empty.elim r

@[simp, grind =] theorem funMap_supOp (x : Fin 2 → SectPcTopAssignedAlg P sup inf sectImp one) :
    Structure.funMap (L := sectPcTopAlgLang) .supOp x =
      ⟨sup (x 0).toCarrier (x 1).toCarrier⟩ := rfl

@[simp, grind =] theorem funMap_infOp (x : Fin 2 → SectPcTopAssignedAlg P sup inf sectImp one) :
    Structure.funMap (L := sectPcTopAlgLang) .infOp x =
      ⟨inf (x 0).toCarrier (x 1).toCarrier⟩ := rfl

@[simp, grind =] theorem funMap_sectImpOp
    (x : Fin 2 → SectPcTopAssignedAlg P sup inf sectImp one) :
    Structure.funMap (L := sectPcTopAlgLang) .sectImpOp x =
      ⟨sectImp (x 0).toCarrier (x 1).toCarrier⟩ := rfl

@[simp, grind =] theorem funMap_oneOp (x : Fin 0 → SectPcTopAssignedAlg P sup inf sectImp one) :
    Structure.funMap (L := sectPcTopAlgLang) .oneOp x = ⟨one⟩ := rfl

end CarrierAPI
end SectPcTopAssignedAlg

/-! ### 2. Syntactic Terms and Section 6 Congruence Theorems (Parts (i)–(v)) -/

/-- Snášel's ternary majority term `((x ⊔ y) ⊓ (y ⊔ z)) ⊓ (z ⊔ x)` over `stoneAlgLang`. -/
@[expose] def stoneMajorityTerm : stoneAlgLang.Term (Fin 3) :=
  Term.func .infOp
    ![Term.func .infOp
        ![Term.func .supOp ![.var 0, .var 1], Term.func .supOp ![.var 1, .var 2] ],
      Term.func .supOp ![.var 2, .var 0] ]

/-- Definitional unfolding of `stoneMajorityTerm`. -/
theorem stoneMajorityTerm_def : stoneMajorityTerm = Term.func StoneAlgFunc.infOp
    ![Term.func StoneAlgFunc.infOp
        ![Term.func StoneAlgFunc.supOp ![.var 0, .var 1],
          Term.func StoneAlgFunc.supOp ![.var 1, .var 2] ],
      Term.func StoneAlgFunc.supOp ![.var 2, .var 0] ] := rfl

/-- `stoneMajorityTerm` is a majority term on `StoneAssignedAlg P sup inf star zero` for any
assigned $\lambda$-lattice `(sup, inf)`. -/
theorem isMajorityTermOn_stoneAssignedAlg {P : Type*} [PartialOrder P]
    {star : P → P} {zero : P} {sup inf : P → P → P} (hL : IsAssignedLambdaLattice sup inf) :
    IsMajorityTermOn stoneAlgLang (StoneAssignedAlg P sup inf star zero) stoneMajorityTerm :=
  isMajorityTermOn_iff.mpr
    ⟨fun x y ↦ StoneAssignedAlg.ext (hL.majority_self_left x.toCarrier y.toCarrier),
     fun x y ↦ StoneAssignedAlg.ext (hL.majority_self_mid x.toCarrier y.toCarrier),
     fun x y ↦ StoneAssignedAlg.ext (hL.majority_self_right x.toCarrier y.toCarrier)⟩

/-- Section 6(i) (fixed $\lambda$-lattice form): any `StoneAssignedAlg P sup inf star zero` over an
assigned $\lambda$-lattice `(sup, inf)` is congruence-distributive. -/
theorem isCongruenceDistributive_stoneAssignedAlg {P : Type*} [PartialOrder P]
    {star : P → P} {zero : P} {sup inf : P → P → P} (hL : IsAssignedLambdaLattice sup inf) :
    IsCongruenceDistributive stoneAlgLang (StoneAssignedAlg P sup inf star zero) :=
  isCongruenceDistributive_of_isMajorityTermOn (isMajorityTermOn_stoneAssignedAlg hL)

/-- Section 6(i): every Stone poset quadruple `(star, zero)` admits an assigned algebra
`(P, sup, inf, star, zero)` which is congruence-distributive. -/
theorem exists_stoneAssignedAlg_isCongruenceDistributive {P : Type*} [PartialOrder P]
    {star : P → P} {zero : P} (hP : IsStoneQuadruple star zero) :
    ∃ sup inf : P → P → P,
      IsAssignedLambdaLattice sup inf ∧
      IsAssignedStoneAlgebra sup inf star zero ∧
      IsCongruenceDistributive stoneAlgLang (StoneAssignedAlg P sup inf star zero) := by
  have hp := (isStoneQuadruple_iff.mp hP).1
  let _ : IsDirectedOrder P := hp.isDirectedOrder
  let _ : IsCodirectedOrder P := hp.isCodirectedOrder
  obtain ⟨sup, inf, hL⟩ := exists_isAssignedLambdaLattice P
  exact ⟨sup, inf, hL, (isStoneQuadruple_iff_assignedAlgebra star zero hL).mp hP,
    isCongruenceDistributive_stoneAssignedAlg hL⟩

/-- Specialization of `exists_stoneAssignedAlg_isCongruenceDistributive` to `IsStonePoset`. -/
theorem exists_stoneAssignedAlg_isCongruenceDistributive_bot {P : Type*} [PartialOrder P]
    [OrderBot P] {star : P → P} (hP : IsStonePoset P star) :
    ∃ sup inf : P → P → P,
      IsAssignedLambdaLattice sup inf ∧
      IsAssignedStoneAlgebra sup inf star ⊥ ∧
      IsCongruenceDistributive stoneAlgLang (StoneAssignedAlg P sup inf star ⊥) :=
  exists_stoneAssignedAlg_isCongruenceDistributive (isStoneQuadruple_bot_iff.mpr hP)

/-- Ternary Maltsev term `((x * y) * z) ⊓ ((z * y) * x)` over `relPcAlgLang`. -/
@[expose] def relPcMaltsevTerm : relPcAlgLang.Term (Fin 3) :=
  Term.func .infOp ![Term.func .impOp ![Term.func .impOp ![.var 0, .var 1], .var 2],
    Term.func .impOp ![Term.func .impOp ![.var 2, .var 1], .var 0] ]

/-- Definitional unfolding of `relPcMaltsevTerm`. -/
theorem relPcMaltsevTerm_def : relPcMaltsevTerm = Term.func RelPcAlgFunc.infOp
    ![Term.func RelPcAlgFunc.impOp ![Term.func RelPcAlgFunc.impOp ![.var 0, .var 1], .var 2],
      Term.func RelPcAlgFunc.impOp ![Term.func RelPcAlgFunc.impOp ![.var 2, .var 1], .var 0] ] :=
  rfl

/-- Binary weak-regularity terms `t₀(x, y) = x * y` and `t₁(x, y) = y * x` over `relPcAlgLang`. -/
@[expose] def relPcWeakRegBinTerms : Fin 2 → relPcAlgLang.Term (Fin 2) :=
  ![Term.func .impOp ![.var 0, .var 1], Term.func .impOp ![.var 1, .var 0] ]

/-- Definitional unfolding of `relPcWeakRegBinTerms`. -/
theorem relPcWeakRegBinTerms_def : relPcWeakRegBinTerms =
    ![Term.func RelPcAlgFunc.impOp ![.var 0, .var 1],
      Term.func RelPcAlgFunc.impOp ![.var 1, .var 0] ] := rfl

/-- Quaternary weak-regularity terms `s₀(x, y, z, u) = (x * u) ⊓ z` and
`s₁(x, y, z, u) = (y * z) ⊓ u` over `relPcAlgLang`. -/
@[expose] def relPcWeakRegQuatTerms : Fin 2 → relPcAlgLang.Term (Fin 4) :=
  ![Term.func .infOp ![Term.func .impOp ![.var 0, .var 3], .var 2],
    Term.func .infOp ![Term.func .impOp ![.var 1, .var 2], .var 3] ]

/-- Definitional unfolding of `relPcWeakRegQuatTerms`. -/
theorem relPcWeakRegQuatTerms_def : relPcWeakRegQuatTerms =
    ![Term.func RelPcAlgFunc.infOp ![Term.func RelPcAlgFunc.impOp ![.var 0, .var 3], .var 2],
      Term.func RelPcAlgFunc.infOp ![Term.func RelPcAlgFunc.impOp ![.var 1, .var 2], .var 3] ] :=
  rfl

/-- `relPcMaltsevTerm` is a Maltsev term on any algebra `(P, ⊓, *, 1)` assigned to a relatively
pseudocomplemented quadruple `(imp, one)`. -/
theorem isMaltsevTermOn_relPcAssignedAlg {P : Type*} [PartialOrder P]
    {imp : P → P → P} {one : P} {inf : P → P → P}
    (hP : IsRelPseudocomplementedQuadruple imp one) (hinf : IsAssignedMeetDirectoid inf) :
    IsMaltsevTermOn relPcAlgLang (RelPcAssignedAlg P inf imp one) relPcMaltsevTerm := by
  refine isMaltsevTermOn_iff.mpr ⟨fun x y ↦ RelPcAssignedAlg.ext ?_,
    fun x y ↦ RelPcAssignedAlg.ext ?_⟩
  · change inf (imp (imp x.toCarrier x.toCarrier) y.toCarrier)
        (imp (imp y.toCarrier x.toCarrier) x.toCarrier) = y.toCarrier
    rw [hP.imp_self_eq_one, hP.one_imp_eq]
    exact hinf.eq_left_of_le (hP.le_imp_imp_self y.toCarrier x.toCarrier)
  · change inf (imp (imp y.toCarrier x.toCarrier) x.toCarrier)
        (imp (imp x.toCarrier x.toCarrier) y.toCarrier) = y.toCarrier
    rw [hP.imp_self_eq_one, hP.one_imp_eq]
    exact hinf.eq_right_of_le (hP.le_imp_imp_self y.toCarrier x.toCarrier)

/-- `(relPcWeakRegBinTerms, relPcWeakRegQuatTerms)` is a weak-regularity term sequence at `⟨one⟩`
on any algebra `(P, ⊓, *, 1)` assigned to `(imp, one)`. -/
theorem isWeakRegularityTermSeqOn_relPcAssignedAlg {P : Type*} [PartialOrder P]
    {imp : P → P → P} {one : P} {inf : P → P → P}
    (hP : IsRelPseudocomplementedQuadruple imp one) (hinf : IsAssignedMeetDirectoid inf) :
    IsWeakRegularityTermSeqOn relPcAlgLang (RelPcAssignedAlg P inf imp one) ⟨one⟩
      relPcWeakRegBinTerms relPcWeakRegQuatTerms := by
  refine isWeakRegularityTermSeqOn_iff.mpr ⟨fun i x ↦ ?_, fun x y ↦ RelPcAssignedAlg.ext ?_,
    fun i x y ↦ ?_, fun x y ↦ RelPcAssignedAlg.ext ?_⟩
  · fin_cases i <;> exact RelPcAssignedAlg.ext (hP.imp_self_eq_one x.toCarrier)
  · exact hinf.eq_right_of_le (hP.le_imp_imp_self x.toCarrier y.toCarrier)
  · fin_cases i; apply RelPcAssignedAlg.ext
    change inf (imp one y.toCarrier) x.toCarrier = inf (imp one x.toCarrier) y.toCarrier
    rw [hP.one_imp_eq, hP.one_imp_eq, hinf.comm]
  · exact hinf.eq_right_of_le (hP.le_imp_imp_self y.toCarrier x.toCarrier)

/-- Section 6(ii) (fixed meet-directoid form): every algebra `(P, ⊓, *, 1)` assigned to `(imp, one)`
is congruence-permutable and weakly congruence-regular at `⟨one⟩`. -/
theorem isCongruencePermutable_and_weaklyRegular_relPcAssignedAlg {P : Type*} [PartialOrder P]
    {imp : P → P → P} {one : P} {inf : P → P → P}
    (hP : IsRelPseudocomplementedQuadruple imp one) (hinf : IsAssignedMeetDirectoid inf) :
    IsCongruencePermutable relPcAlgLang (RelPcAssignedAlg P inf imp one) ∧
      IsWeaklyRegularAt relPcAlgLang (RelPcAssignedAlg P inf imp one) ⟨one⟩ :=
  ⟨isCongruencePermutable_of_isMaltsevTermOn (isMaltsevTermOn_relPcAssignedAlg hP hinf),
   isWeaklyRegularAt_of_termSeq (isWeakRegularityTermSeqOn_relPcAssignedAlg hP hinf)⟩

/-- Specialization of `isCongruencePermutable_and_weaklyRegular_relPcAssignedAlg` to
`IsRelPseudocomplementedPoset`. -/
theorem isCongruencePermutable_and_weaklyRegular_relPcAssignedAlg_top {P : Type*} [PartialOrder P]
    [OrderTop P] {imp : P → P → P} {inf : P → P → P}
    (hP : IsRelPseudocomplementedPoset P imp) (hinf : IsAssignedMeetDirectoid inf) :
    IsCongruencePermutable relPcAlgLang (RelPcAssignedAlg P inf imp ⊤) ∧
      IsWeaklyRegularAt relPcAlgLang (RelPcAssignedAlg P inf imp ⊤) ⟨⊤⟩ :=
  isCongruencePermutable_and_weaklyRegular_relPcAssignedAlg
    (isRelPseudocomplementedQuadruple_top_iff.mpr hP) hinf

/-- Section 6(ii) (existential form): every downward-directed relatively pseudocomplemented poset
quadruple admits an assigned algebra `(P, inf, imp, one)` which is congruence-permutable and weakly
congruence-regular at `⟨one⟩`. -/
theorem exists_relPcAssignedAlg_isCongruencePermutable_and_weaklyRegular {P : Type*}
    [PartialOrder P] [IsCodirectedOrder P] {imp : P → P → P} {one : P}
    (hP : IsRelPseudocomplementedQuadruple imp one) :
    ∃ inf : P → P → P,
      IsAssignedMeetDirectoid inf ∧
      IsAssignedRelPseudocomplAlgebra inf imp one ∧
      IsCongruencePermutable relPcAlgLang (RelPcAssignedAlg P inf imp one) ∧
      IsWeaklyRegularAt relPcAlgLang (RelPcAssignedAlg P inf imp one) ⟨one⟩ := by
  obtain ⟨inf, hinf⟩ := exists_isAssignedMeetDirectoid P
  have hc := isCongruencePermutable_and_weaklyRegular_relPcAssignedAlg hP hinf
  exact ⟨inf, hinf, (isRelPseudocomplementedQuadruple_iff_assignedAlgebra imp one hinf).mp hP,
    hc.1, hc.2⟩

/-- Top-element specialization of
`exists_relPcAssignedAlg_isCongruencePermutable_and_weaklyRegular`. -/
theorem exists_relPcAssignedAlg_isCongruencePermutable_and_weaklyRegular_top {P : Type*}
    [PartialOrder P] [OrderTop P] [IsCodirectedOrder P] {imp : P → P → P}
    (hP : IsRelPseudocomplementedPoset P imp) :
    ∃ inf : P → P → P,
      IsAssignedMeetDirectoid inf ∧
      IsAssignedRelPseudocomplAlgebra inf imp ⊤ ∧
      IsCongruencePermutable relPcAlgLang (RelPcAssignedAlg P inf imp ⊤) ∧
      IsWeaklyRegularAt relPcAlgLang (RelPcAssignedAlg P inf imp ⊤) ⟨⊤⟩ :=
  exists_relPcAssignedAlg_isCongruencePermutable_and_weaklyRegular
    (isRelPseudocomplementedQuadruple_top_iff.mpr hP)

/-- Snášel's ternary majority term `((x ⊔ y) ⊓ (y ⊔ z)) ⊓ (z ⊔ x)` over `sectPcAlgLang`. -/
@[expose] def sectPcMajorityTerm : sectPcAlgLang.Term (Fin 3) :=
  Term.func .infOp
    ![Term.func .infOp
        ![Term.func .supOp ![.var 0, .var 1], Term.func .supOp ![.var 1, .var 2] ],
      Term.func .supOp ![.var 2, .var 0] ]

/-- Definitional unfolding of `sectPcMajorityTerm`. -/
theorem sectPcMajorityTerm_def : sectPcMajorityTerm = Term.func SectPcAlgFunc.infOp
    ![Term.func SectPcAlgFunc.infOp
        ![Term.func SectPcAlgFunc.supOp ![.var 0, .var 1],
          Term.func SectPcAlgFunc.supOp ![.var 1, .var 2] ],
      Term.func SectPcAlgFunc.supOp ![.var 2, .var 0] ] := rfl

/-- `sectPcMajorityTerm` is a majority term on `SectPcAssignedAlg P sup inf sectImp` for any
assigned $\lambda$-lattice `(sup, inf)`. -/
theorem isMajorityTermOn_sectPcAssignedAlg {P : Type*} [PartialOrder P]
    {sectImp : P → P → P} {sup inf : P → P → P} (hL : IsAssignedLambdaLattice sup inf) :
    IsMajorityTermOn sectPcAlgLang (SectPcAssignedAlg P sup inf sectImp) sectPcMajorityTerm :=
  isMajorityTermOn_iff.mpr
    ⟨fun x y ↦ SectPcAssignedAlg.ext (hL.majority_self_left x.toCarrier y.toCarrier),
     fun x y ↦ SectPcAssignedAlg.ext (hL.majority_self_mid x.toCarrier y.toCarrier),
     fun x y ↦ SectPcAssignedAlg.ext (hL.majority_self_right x.toCarrier y.toCarrier)⟩

/-- Section 6(iii) (fixed $\lambda$-lattice form): any `SectPcAssignedAlg P sup inf sectImp` over
an assigned $\lambda$-lattice `(sup, inf)` is congruence-distributive. -/
theorem isCongruenceDistributive_sectPcAssignedAlg {P : Type*} [PartialOrder P]
    {sectImp : P → P → P} {sup inf : P → P → P} (hL : IsAssignedLambdaLattice sup inf) :
    IsCongruenceDistributive sectPcAlgLang (SectPcAssignedAlg P sup inf sectImp) :=
  isCongruenceDistributive_of_isMajorityTermOn (isMajorityTermOn_sectPcAssignedAlg hL)

/-- Section 6(iii) (existential form): every doubly directed sectionally pseudocomplemented poset
admits an assigned algebra `(P, sup, inf, sectImp)` which is congruence-distributive. -/
theorem exists_sectPcAssignedAlg_isCongruenceDistributive {P : Type*} [PartialOrder P]
    [IsDirectedOrder P] [IsCodirectedOrder P] {sectImp : P → P → P}
    (hP : IsSectPseudocomplementedPoset P sectImp) :
    ∃ sup inf : P → P → P,
      IsAssignedLambdaLattice sup inf ∧
      IsAssignedSectPseudocomplAlgebra sup inf sectImp ∧
      IsCongruenceDistributive sectPcAlgLang (SectPcAssignedAlg P sup inf sectImp) := by
  obtain ⟨sup, inf, hL⟩ := exists_isAssignedLambdaLattice P
  exact ⟨sup, inf, hL, (isSectPseudocomplementedPoset_iff_assignedAlgebra sectImp hL).mp hP,
    isCongruenceDistributive_sectPcAssignedAlg hL⟩

/-- Snášel's ternary majority term `((x ⊔ y) ⊓ (y ⊔ z)) ⊓ (z ⊔ x)` over `sectPcTopAlgLang`. -/
@[expose] def sectPcTopMajorityTerm : sectPcTopAlgLang.Term (Fin 3) :=
  Term.func .infOp
    ![Term.func .infOp
        ![Term.func .supOp ![.var 0, .var 1], Term.func .supOp ![.var 1, .var 2] ],
      Term.func .supOp ![.var 2, .var 0] ]

/-- Definitional unfolding of `sectPcTopMajorityTerm`. -/
theorem sectPcTopMajorityTerm_def : sectPcTopMajorityTerm = Term.func SectPcTopAlgFunc.infOp
    ![Term.func SectPcTopAlgFunc.infOp
        ![Term.func SectPcTopAlgFunc.supOp ![.var 0, .var 1],
          Term.func SectPcTopAlgFunc.supOp ![.var 1, .var 2] ],
      Term.func SectPcTopAlgFunc.supOp ![.var 2, .var 0] ] := rfl

/-- `sectPcTopMajorityTerm` is a majority term on `SectPcTopAssignedAlg P sup inf sectImp one` for
any assigned $\lambda$-lattice `(sup, inf)`. -/
theorem isMajorityTermOn_sectPcTopAssignedAlg {P : Type*} [PartialOrder P]
    {sectImp : P → P → P} {one : P} {sup inf : P → P → P} (hL : IsAssignedLambdaLattice sup inf) :
    IsMajorityTermOn sectPcTopAlgLang
      (SectPcTopAssignedAlg P sup inf sectImp one) sectPcTopMajorityTerm :=
  isMajorityTermOn_iff.mpr
    ⟨fun x y ↦ SectPcTopAssignedAlg.ext (hL.majority_self_left x.toCarrier y.toCarrier),
     fun x y ↦ SectPcTopAssignedAlg.ext (hL.majority_self_mid x.toCarrier y.toCarrier),
     fun x y ↦ SectPcTopAssignedAlg.ext (hL.majority_self_right x.toCarrier y.toCarrier)⟩

/-- Binary weak-regularity terms `t₀(x, y) = (x ⊔ y) ∘ y` and `t₁(x, y) = (y ⊔ x) ∘ x` over
`sectPcTopAlgLang` for general sectionally pseudocomplemented posets with `1`. -/
@[expose] def sectPcTopRegWeakRegBinTerms : Fin 2 → sectPcTopAlgLang.Term (Fin 2) :=
  ![Term.func .sectImpOp ![Term.func .supOp ![.var 0, .var 1], .var 1],
    Term.func .sectImpOp ![Term.func .supOp ![.var 1, .var 0], .var 0] ]

/-- Definitional unfolding of `sectPcTopRegWeakRegBinTerms`. -/
theorem sectPcTopRegWeakRegBinTerms_def : sectPcTopRegWeakRegBinTerms =
    ![Term.func SectPcTopAlgFunc.sectImpOp
        ![Term.func SectPcTopAlgFunc.supOp ![.var 0, .var 1], .var 1],
      Term.func SectPcTopAlgFunc.sectImpOp
        ![Term.func SectPcTopAlgFunc.supOp ![.var 1, .var 0], .var 0] ] := rfl

/-- Quaternary weak-regularity terms `s₀(x, y, z, u) = (x ∘ u) ⊓ z` and
`s₁(x, y, z, u) = (y ∘ z) ⊓ u` over `sectPcTopAlgLang`. -/
@[expose] def sectPcTopWeakRegQuatTerms : Fin 2 → sectPcTopAlgLang.Term (Fin 4) :=
  ![Term.func .infOp ![Term.func .sectImpOp ![.var 0, .var 3], .var 2],
    Term.func .infOp ![Term.func .sectImpOp ![.var 1, .var 2], .var 3] ]

/-- Definitional unfolding of `sectPcTopWeakRegQuatTerms`. -/
theorem sectPcTopWeakRegQuatTerms_def : sectPcTopWeakRegQuatTerms =
    ![Term.func SectPcTopAlgFunc.infOp
        ![Term.func SectPcTopAlgFunc.sectImpOp ![.var 0, .var 3], .var 2],
      Term.func SectPcTopAlgFunc.infOp
        ![Term.func SectPcTopAlgFunc.sectImpOp ![.var 1, .var 2], .var 3] ] := rfl

/-- `(sectPcTopRegWeakRegBinTerms, sectPcTopWeakRegQuatTerms)` is a weak-regularity term sequence
at `⟨one⟩` on any algebra `(P, ⊔, ⊓, ∘, 1)` assigned to `(sectImp, one)`. -/
theorem isWeakRegularityTermSeqOn_sectPcTopAssignedAlg {P : Type*} [PartialOrder P]
    {sectImp : P → P → P} {one : P} {sup inf : P → P → P}
    (hP : IsSectPseudocomplementedWithTop sectImp one) (hL : IsAssignedLambdaLattice sup inf) :
    IsWeakRegularityTermSeqOn sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp one) ⟨one⟩
      sectPcTopRegWeakRegBinTerms sectPcTopWeakRegQuatTerms := by
  obtain ⟨hsup, hinf⟩ := isAssignedLambdaLattice_iff.mp hL
  obtain ⟨hsect, _⟩ := isSectPseudocomplementedWithTop_iff.mp hP
  refine isWeakRegularityTermSeqOn_iff.mpr ⟨fun i x ↦ ?_, fun x y ↦ SectPcTopAssignedAlg.ext ?_,
    fun i x y ↦ ?_, fun x y ↦ SectPcTopAssignedAlg.ext ?_⟩
  · fin_cases i <;> apply SectPcTopAssignedAlg.ext <;>
      change sectImp (sup x.toCarrier x.toCarrier) x.toCarrier = one <;>
      rw [hsup.idem, hP.sectImp_self_eq_one]
  · exact hinf.eq_right_of_le <|
      (hsup.le_sup_left x.toCarrier y.toCarrier).trans
        (hsect.le_sectImp_sectImp_of_le (hsup.le_sup_right x.toCarrier y.toCarrier))
  · fin_cases i; apply SectPcTopAssignedAlg.ext
    change inf (sectImp one y.toCarrier) x.toCarrier = inf (sectImp one x.toCarrier) y.toCarrier
    rw [hP.one_sectImp_eq, hP.one_sectImp_eq, hinf.comm]
  · exact hinf.eq_right_of_le <|
      (hsup.le_sup_left y.toCarrier x.toCarrier).trans
        (hsect.le_sectImp_sectImp_of_le (hsup.le_sup_right y.toCarrier x.toCarrier))

/-- Section 6(iv) (fixed $\lambda$-lattice form): any algebra `(P, ⊔, ⊓, ∘, 1)` assigned to a
sectionally pseudocomplemented poset with top `1` via `(sup, inf)` is congruence-distributive and
weakly congruence-regular at `⟨one⟩`. -/
theorem isCongruenceDistributive_and_weaklyRegular_sectPcTopAssignedAlg {P : Type*}
    [PartialOrder P] {sectImp : P → P → P} {one : P} {sup inf : P → P → P}
    (hP : IsSectPseudocomplementedWithTop sectImp one) (hL : IsAssignedLambdaLattice sup inf) :
    IsCongruenceDistributive sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp one) ∧
      IsWeaklyRegularAt sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp one) ⟨one⟩ :=
  ⟨isCongruenceDistributive_of_isMajorityTermOn (isMajorityTermOn_sectPcTopAssignedAlg hL),
   isWeaklyRegularAt_of_termSeq (isWeakRegularityTermSeqOn_sectPcTopAssignedAlg hP hL)⟩

/-- Specialization of `isCongruenceDistributive_and_weaklyRegular_sectPcTopAssignedAlg` to `⊤`. -/
theorem isCongruenceDistributive_and_weaklyRegular_sectPcTopAssignedAlg_top {P : Type*}
    [PartialOrder P] [OrderTop P] {sectImp : P → P → P} {sup inf : P → P → P}
    (hP : IsSectPseudocomplementedPoset P sectImp) (hL : IsAssignedLambdaLattice sup inf) :
    IsCongruenceDistributive sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp ⊤) ∧
      IsWeaklyRegularAt sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp ⊤) ⟨⊤⟩ :=
  isCongruenceDistributive_and_weaklyRegular_sectPcTopAssignedAlg
    (isSectPseudocomplementedWithTop_top_iff.mpr hP) hL

/-- Section 6(iv) (existential form): every downward-directed sectionally pseudocomplemented poset
with top `one` admits an assigned algebra `(P, sup, inf, sectImp, one)` which is
congruence-distributive and weakly congruence-regular at `⟨one⟩`. -/
theorem exists_sectPcTopAssignedAlg_isCongruenceDistributive_and_weaklyRegular {P : Type*}
    [PartialOrder P] [IsCodirectedOrder P] {sectImp : P → P → P} {one : P}
    (hP : IsSectPseudocomplementedWithTop sectImp one) :
    ∃ sup inf : P → P → P,
      IsAssignedLambdaLattice sup inf ∧
      IsAssignedSectPseudocomplTopAlgebra sup inf sectImp one ∧
      IsCongruenceDistributive sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp one) ∧
      IsWeaklyRegularAt sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp one) ⟨one⟩ := by
  let _ : IsDirectedOrder P :=
    isDirectedOrder_of_forall_le (isSectPseudocomplementedWithTop_iff.mp hP).2
  obtain ⟨sup, inf, hL⟩ := exists_isAssignedLambdaLattice P
  have hc := isCongruenceDistributive_and_weaklyRegular_sectPcTopAssignedAlg hP hL
  exact ⟨sup, inf, hL, (isSectPseudocomplementedWithTop_iff_assignedAlgebra sectImp one hL).mp hP,
    hc.1, hc.2⟩

/-- Top-element specialization of
`exists_sectPcTopAssignedAlg_isCongruenceDistributive_and_weaklyRegular`. -/
theorem exists_sectPcTopAssignedAlg_isCongruenceDistributive_and_weaklyRegular_top {P : Type*}
    [PartialOrder P] [OrderTop P] [IsCodirectedOrder P] {sectImp : P → P → P}
    (hP : IsSectPseudocomplementedPoset P sectImp) :
    ∃ sup inf : P → P → P,
      IsAssignedLambdaLattice sup inf ∧
      IsAssignedSectPseudocomplTopAlgebra sup inf sectImp ⊤ ∧
      IsCongruenceDistributive sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp ⊤) ∧
      IsWeaklyRegularAt sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp ⊤) ⟨⊤⟩ :=
  exists_sectPcTopAssignedAlg_isCongruenceDistributive_and_weaklyRegular
    (isSectPseudocomplementedWithTop_top_iff.mpr hP)

/-- Ternary Maltsev term `((x ∘ y) ∘ z) ⊓ ((z ∘ y) ∘ x)` over `sectPcTopAlgLang`. -/
@[expose] def sectPcTopMaltsevTerm : sectPcTopAlgLang.Term (Fin 3) :=
  Term.func .infOp ![Term.func .sectImpOp ![Term.func .sectImpOp ![.var 0, .var 1], .var 2],
    Term.func .sectImpOp ![Term.func .sectImpOp ![.var 2, .var 1], .var 0] ]

/-- Definitional unfolding of `sectPcTopMaltsevTerm`. -/
theorem sectPcTopMaltsevTerm_def : sectPcTopMaltsevTerm = Term.func SectPcTopAlgFunc.infOp
    ![Term.func SectPcTopAlgFunc.sectImpOp
        ![Term.func SectPcTopAlgFunc.sectImpOp ![.var 0, .var 1], .var 2],
      Term.func SectPcTopAlgFunc.sectImpOp
        ![Term.func SectPcTopAlgFunc.sectImpOp ![.var 2, .var 1], .var 0] ] := rfl

/-- Binary weak-regularity terms `t₀(x, y) = x ∘ y` and `t₁(x, y) = y ∘ x` over `sectPcTopAlgLang`
for strongly sectionally pseudocomplemented posets. -/
@[expose] def sectPcTopStrongWeakRegBinTerms : Fin 2 → sectPcTopAlgLang.Term (Fin 2) :=
  ![Term.func .sectImpOp ![.var 0, .var 1], Term.func .sectImpOp ![.var 1, .var 0] ]

/-- Definitional unfolding of `sectPcTopStrongWeakRegBinTerms`. -/
theorem sectPcTopStrongWeakRegBinTerms_def : sectPcTopStrongWeakRegBinTerms =
    ![Term.func SectPcTopAlgFunc.sectImpOp ![.var 0, .var 1],
      Term.func SectPcTopAlgFunc.sectImpOp ![.var 1, .var 0] ] := rfl

/-- `sectPcTopMaltsevTerm` is a Maltsev term on any algebra `(P, ⊔, ⊓, ∘, 1)` assigned to a
strongly sectionally pseudocomplemented quadruple `(sectImp, one)`. -/
theorem isMaltsevTermOn_stronglySectPcTopAssignedAlg {P : Type*} [PartialOrder P]
    {sectImp : P → P → P} {one : P} {sup inf : P → P → P}
    (hP : IsStronglySectPseudocomplementedQuadruple sectImp one)
    (hL : IsAssignedLambdaLattice sup inf) :
    IsMaltsevTermOn sectPcTopAlgLang
      (SectPcTopAssignedAlg P sup inf sectImp one) sectPcTopMaltsevTerm := by
  obtain ⟨hTop, hStrong⟩ := isStronglySectPseudocomplementedQuadruple_iff.mp hP
  obtain ⟨_, hinf⟩ := isAssignedLambdaLattice_iff.mp hL
  refine isMaltsevTermOn_iff.mpr ⟨fun x y ↦ SectPcTopAssignedAlg.ext ?_,
    fun x y ↦ SectPcTopAssignedAlg.ext ?_⟩
  · change inf (sectImp (sectImp x.toCarrier x.toCarrier) y.toCarrier)
        (sectImp (sectImp y.toCarrier x.toCarrier) x.toCarrier) = y.toCarrier
    rw [hTop.sectImp_self_eq_one, hTop.one_sectImp_eq]
    exact hinf.eq_left_of_le (hStrong y.toCarrier x.toCarrier)
  · change inf (sectImp (sectImp y.toCarrier x.toCarrier) x.toCarrier)
        (sectImp (sectImp x.toCarrier x.toCarrier) y.toCarrier) = y.toCarrier
    rw [hTop.sectImp_self_eq_one, hTop.one_sectImp_eq]
    exact hinf.eq_right_of_le (hStrong y.toCarrier x.toCarrier)

/-- `(sectPcTopStrongWeakRegBinTerms, sectPcTopWeakRegQuatTerms)` is a weak-regularity term
sequence at `⟨one⟩` on any algebra `(P, ⊔, ⊓, ∘, 1)` assigned to `(sectImp, one)`. -/
theorem isWeakRegularityTermSeqOn_stronglySectPcTopAssignedAlg {P : Type*} [PartialOrder P]
    {sectImp : P → P → P} {one : P} {sup inf : P → P → P}
    (hP : IsStronglySectPseudocomplementedQuadruple sectImp one)
    (hL : IsAssignedLambdaLattice sup inf) :
    IsWeakRegularityTermSeqOn sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp one) ⟨one⟩
      sectPcTopStrongWeakRegBinTerms sectPcTopWeakRegQuatTerms := by
  obtain ⟨hTop, hStrong⟩ := isStronglySectPseudocomplementedQuadruple_iff.mp hP
  obtain ⟨_, hinf⟩ := isAssignedLambdaLattice_iff.mp hL
  refine isWeakRegularityTermSeqOn_iff.mpr ⟨fun i x ↦ ?_, fun x y ↦ SectPcTopAssignedAlg.ext ?_,
    fun i x y ↦ ?_, fun x y ↦ SectPcTopAssignedAlg.ext ?_⟩
  · fin_cases i <;> exact SectPcTopAssignedAlg.ext (hTop.sectImp_self_eq_one x.toCarrier)
  · exact hinf.eq_right_of_le (hStrong x.toCarrier y.toCarrier)
  · fin_cases i; apply SectPcTopAssignedAlg.ext
    change inf (sectImp one y.toCarrier) x.toCarrier = inf (sectImp one x.toCarrier) y.toCarrier
    rw [hTop.one_sectImp_eq, hTop.one_sectImp_eq, hinf.comm]
  · exact hinf.eq_right_of_le (hStrong y.toCarrier x.toCarrier)

/-- Section 6(v) (fixed $\lambda$-lattice form): any algebra `(P, ⊔, ⊓, ∘, 1)` assigned to a
strongly sectionally pseudocomplemented quadruple `(sectImp, one)` via `(sup, inf)` is arithmetical
and weakly congruence-regular at `⟨one⟩`. -/
theorem isArithmetical_and_weaklyRegular_stronglySectPcTopAssignedAlg {P : Type*} [PartialOrder P]
    {sectImp : P → P → P} {one : P} {sup inf : P → P → P}
    (hP : IsStronglySectPseudocomplementedQuadruple sectImp one)
    (hL : IsAssignedLambdaLattice sup inf) :
    IsArithmetical sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp one) ∧
      IsWeaklyRegularAt sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp one) ⟨one⟩ :=
  ⟨isArithmetical_of_isMaltsevTermOn_of_isMajorityTermOn
     (isMaltsevTermOn_stronglySectPcTopAssignedAlg hP hL)
     (isMajorityTermOn_sectPcTopAssignedAlg hL),
   isWeaklyRegularAt_of_termSeq (isWeakRegularityTermSeqOn_stronglySectPcTopAssignedAlg hP hL)⟩

/-- Specialization of `isArithmetical_and_weaklyRegular_stronglySectPcTopAssignedAlg` to `⊤`. -/
theorem isArithmetical_and_weaklyRegular_stronglySectPcTopAssignedAlg_top {P : Type*}
    [PartialOrder P] [OrderTop P] {sectImp : P → P → P} {sup inf : P → P → P}
    (hP : IsStronglySectPseudocomplementedPoset P sectImp)
    (hL : IsAssignedLambdaLattice sup inf) :
    IsArithmetical sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp ⊤) ∧
      IsWeaklyRegularAt sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp ⊤) ⟨⊤⟩ :=
  isArithmetical_and_weaklyRegular_stronglySectPcTopAssignedAlg
    (isStronglySectPseudocomplementedQuadruple_top_iff.mpr hP) hL

/-- Section 6(v) (existential form): every downward-directed strongly sectionally pseudocomplemented
poset admits an assigned algebra `(P, sup, inf, sectImp, one)` which is arithmetical and weakly
congruence-regular at `⟨one⟩`. -/
theorem exists_stronglySectPcTopAssignedAlg_isArithmetical_and_weaklyRegular {P : Type*}
    [PartialOrder P] [IsCodirectedOrder P] {sectImp : P → P → P} {one : P}
    (hP : IsStronglySectPseudocomplementedQuadruple sectImp one) :
    ∃ sup inf : P → P → P,
      IsAssignedLambdaLattice sup inf ∧
      IsAssignedStronglySectPseudocomplAlgebra sup inf sectImp one ∧
      IsArithmetical sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp one) ∧
      IsWeaklyRegularAt sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp one) ⟨one⟩ := by
  let _ : IsDirectedOrder P := isDirectedOrder_of_forall_le
    (isSectPseudocomplementedWithTop_iff.mp
      (isStronglySectPseudocomplementedQuadruple_iff.mp hP).1).2
  obtain ⟨sup, inf, hL⟩ := exists_isAssignedLambdaLattice P
  have hc := isArithmetical_and_weaklyRegular_stronglySectPcTopAssignedAlg hP hL
  exact ⟨sup, inf, hL,
    (isStronglySectPseudocomplementedQuadruple_iff_assignedAlgebra sectImp one hL).mp hP,
    hc.1, hc.2⟩

/-- Top-element specialization of
`exists_stronglySectPcTopAssignedAlg_isArithmetical_and_weaklyRegular`. -/
theorem exists_stronglySectPcTopAssignedAlg_isArithmetical_and_weaklyRegular_top {P : Type*}
    [PartialOrder P] [OrderTop P] [IsCodirectedOrder P] {sectImp : P → P → P}
    (hP : IsStronglySectPseudocomplementedPoset P sectImp) :
    ∃ sup inf : P → P → P,
      IsAssignedLambdaLattice sup inf ∧
      IsAssignedStronglySectPseudocomplAlgebra sup inf sectImp ⊤ ∧
      IsArithmetical sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp ⊤) ∧
      IsWeaklyRegularAt sectPcTopAlgLang (SectPcTopAssignedAlg P sup inf sectImp ⊤) ⟨⊤⟩ :=
  exists_stronglySectPcTopAssignedAlg_isArithmetical_and_weaklyRegular
    (isStronglySectPseudocomplementedQuadruple_top_iff.mpr hP)

end Papers.arxiv_2103_12582

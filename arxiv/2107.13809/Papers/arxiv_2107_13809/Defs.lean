module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Reduction.Equiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import Mathlib.Data.Matrix.Basic
public import PaperLib.ModelTheory.FiniteModelTheory.PosetStructure
public import PaperLib.ModelTheory.FiniteModelTheory.PrimitivePositive

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Tactic.FinCases

/-!
# Preliminaries, Poset-Valued Homomorphism Problems, and Equivalence of `MP_∅^σ` with `CSP`

This module formalizes Sections 2 and 3 of Barsukov and Kanté, *"Generalisations of Matrix
Partitions : Complexity and Obstructions"* (`arXiv:2107.13809`), covering:

* the four label posets `Poset01` (`P_{01}`), `PosetCSP` (`P_CSP`), `PosetStar` (`P_⋆`), and
  `PosetEmpty` (`P_∅`), their sub-poset order embeddings, and Proposition 2.4 (`prop:subposet`,
  `mpartition_arxiv.tex:178`);
* injective binary word encodings `encFinRelStruct` of finite `P`-valued relational structures and
  deterministic multi-tape polynomial-time lookup, Boolean (`ptAnd`, `ptOr`, `ptNot`), and
  table-construction combinators;
* Definition 2.5 (`mpartition_arxiv.tex:191`) of the homomorphism decision problems `MP`, `MPStar`,
  `MPEmpty`, and `CSP` (with membership in `NP`), Observation 2.6 (`mpartition_arxiv.tex:209`,
  Feder--Hell matrix partitions), polynomial-time problem/family equivalence and `P`/`NP`-complete
  dichotomy transfer (`mpartition_arxiv.tex:222-226`), and Observation 2.8 (`obs:trivial`,
  `mpartition_arxiv.tex:228`);
* Section 3 (`mpartition_arxiv.tex:234-295`): the doubled signature `cspSig σ`, the bijection
  `toCSP` / `ofCSP`, Observation 3.1 (`obs:mptocsp_ptime`, `mpartition_arxiv.tex:251`),
  Observation 3.2 (`obs:mptocsp`, `mpartition_arxiv.tex:255`), Theorem 3.3 (`thm:mptocsp`,
  `mpartition_arxiv.tex:260`), and Proposition 3.4 (`mpartition_arxiv.tex:288`, existence and
  uniqueness up to isomorphism of cores for `01`-, `⋆`-, and `∅`-structures).
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. The Four Label Posets and Sub-Poset Transport (Section 2,
  `mpartition_arxiv.tex:150-187`) -/

/-- The discrete two-element poset `P_{01} = {0, 1}` with `0` and `1` incomparable
(`mpartition_arxiv.tex:151`). Homomorphisms over `Poset01` are full homomorphisms. -/
inductive Poset01 : Type
  | zero
  | one
  deriving DecidableEq, Repr

instance instFintypePoset01 : Fintype Poset01 where
  elems := {.zero, .one}
  complete x := by cases x <;> simp

instance instPartialOrderPoset01 : PartialOrder Poset01 where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

instance instDecidableLEPoset01 : DecidableRel ((· ≤ ·) : Poset01 → Poset01 → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a = b))

@[simp] theorem poset01_le_iff (a b : Poset01) : a ≤ b ↔ a = b := .rfl

/-- The two-element chain `P_CSP = {0, 1}` with `0 ≤ 1` (`mpartition_arxiv.tex:153`). -/
inductive PosetCSP : Type
  | zero
  | one
  deriving DecidableEq, Repr

/-- Convert `PosetCSP` to `Bool` (`zero ↦ false`, `one ↦ true`). -/
@[expose] def PosetCSP.toBool : PosetCSP → Bool
  | .zero => false
  | .one => true

/-- Convert `Bool` to `PosetCSP` (`false ↦ zero`, `true ↦ one`). -/
@[expose] def PosetCSP.ofBool : Bool → PosetCSP
  | false => .zero
  | true => .one

instance instFintypePosetCSP : Fintype PosetCSP where
  elems := {.zero, .one}
  complete x := by cases x <;> simp

instance instPartialOrderPosetCSP : PartialOrder PosetCSP :=
  PartialOrder.lift PosetCSP.toBool (fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl)

instance instDecidableLEPosetCSP : DecidableRel ((· ≤ ·) : PosetCSP → PosetCSP → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.toBool ≤ b.toBool))

/-- Canonical order isomorphism `PosetCSP ≃o Bool` identifying `(CSP, σ)`-structures with standard
Boolean relational `σ`-structures (`mpartition_arxiv.tex:165`). -/
@[expose] def posetCSPEquivBool : PosetCSP ≃o Bool where
  toFun := PosetCSP.toBool
  invFun := PosetCSP.ofBool
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl
  map_rel_iff' := .rfl

/-- The three-element poset `P_⋆ = {0, 1, ⋆}` with `0 < ⋆`, `1 < ⋆`, and `0` incomparable with `1`
(`mpartition_arxiv.tex:155`). -/
inductive PosetStar : Type
  | zero
  | one
  | star
  deriving DecidableEq, Repr

/-- Decidable order relation `⪯_⋆` on `PosetStar`. -/
@[expose] def PosetStar.leBool : PosetStar → PosetStar → Bool
  | .zero, .zero => true
  | .one, .one => true
  | _, .star => true
  | _, _ => false

/-- Least upper bound (join) on `PosetStar`. -/
@[expose] def PosetStar.sup : PosetStar → PosetStar → PosetStar
  | .zero, .zero => .zero
  | .one, .one => .one
  | _, _ => .star

instance instFintypePosetStar : Fintype PosetStar where
  elems := {.zero, .one, .star}
  complete x := by cases x <;> simp

instance instSemilatticeSupPosetStar : SemilatticeSup PosetStar where
  le a b := a.leBool b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  sup := PosetStar.sup
  le_sup_left a b := by cases a <;> cases b <;> rfl
  le_sup_right a b := by cases a <;> cases b <;> rfl
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide

instance instOrderTopPosetStar : OrderTop PosetStar where
  top := .star
  le_top a := by cases a <;> rfl

instance instDecidableLEPosetStar : DecidableRel ((· ≤ ·) : PosetStar → PosetStar → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.leBool b = true))

@[simp] theorem posetStar_le_star (a : PosetStar) : a ≤ .star := le_top

@[simp] theorem posetStar_star_le_iff (a : PosetStar) : (.star : PosetStar) ≤ a ↔ a = .star := by
  cases a <;> decide

@[simp] theorem posetStar_zero_le_iff (a : PosetStar) :
    (.zero : PosetStar) ≤ a ↔ a = .zero ∨ a = .star := by
  cases a <;> decide

@[simp] theorem posetStar_one_le_iff (a : PosetStar) :
    (.one : PosetStar) ≤ a ↔ a = .one ∨ a = .star := by
  cases a <;> decide

/-- `a = .star` iff both `.zero ≤ a` and `.one ≤ a` in `PosetStar`. -/
theorem posetStar_eq_star_iff_zero_le_and_one_le (a : PosetStar) :
    a = .star ↔ (.zero : PosetStar) ≤ a ∧ (.one : PosetStar) ≤ a := by
  cases a <;> decide

/-- The four-element diamond poset `P_∅ = {∅, 0, 1, ⋆}` with `∅ < 0 < ⋆`, `∅ < 1 < ⋆`, and `0`
incomparable with `1` (`mpartition_arxiv.tex:157`). -/
inductive PosetEmpty : Type
  | empty
  | zero
  | one
  | star
  deriving DecidableEq, Repr

/-- Pair-of-Booleans representation `(0 ⪯_∅ x, 1 ⪯_∅ x)` of `PosetEmpty` (`eq:emptysetcsp_equation`,
`mpartition_arxiv.tex:248`). -/
@[expose] def PosetEmpty.toBoolPair : PosetEmpty → Bool × Bool
  | .empty => (false, false)
  | .zero => (true, false)
  | .one => (false, true)
  | .star => (true, true)

/-- Inverse of `PosetEmpty.toBoolPair`. -/
@[expose] def PosetEmpty.ofBoolPair : Bool × Bool → PosetEmpty
  | (false, false) => .empty
  | (true, false) => .zero
  | (false, true) => .one
  | (true, true) => .star

/-- Decidable order relation `⪯_∅` on `PosetEmpty`. -/
@[expose] def PosetEmpty.leBool (a b : PosetEmpty) : Bool :=
  (!a.toBoolPair.1 || b.toBoolPair.1) && (!a.toBoolPair.2 || b.toBoolPair.2)

instance instFintypePosetEmpty : Fintype PosetEmpty where
  elems := {.empty, .zero, .one, .star}
  complete x := by cases x <;> simp

instance instLatticePosetEmpty : Lattice PosetEmpty where
  le a b := a.leBool b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  sup a b := PosetEmpty.ofBoolPair (a.toBoolPair.1 || b.toBoolPair.1,
    a.toBoolPair.2 || b.toBoolPair.2)
  le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  inf a b := PosetEmpty.ofBoolPair (a.toBoolPair.1 && b.toBoolPair.1,
    a.toBoolPair.2 && b.toBoolPair.2)
  inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide

instance instBoundedOrderPosetEmpty : BoundedOrder PosetEmpty where
  top := .star
  le_top a := by cases a <;> rfl
  bot := .empty
  bot_le a := by cases a <;> rfl

instance instDecidableLEPosetEmpty : DecidableRel ((· ≤ ·) : PosetEmpty → PosetEmpty → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.leBool b = true))

/-- Canonical order isomorphism `PosetEmpty ≃o Bool × Bool` matching `eq:emptysetcsp_equation`
(`mpartition_arxiv.tex:248`). -/
@[expose] def posetEmptyEquivBoolProd : PosetEmpty ≃o Bool × Bool where
  toFun := PosetEmpty.toBoolPair
  invFun := PosetEmpty.ofBoolPair
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  map_rel_iff' {a b} := by cases a <;> cases b <;> decide

@[simp] theorem posetEmpty_empty_le (a : PosetEmpty) : .empty ≤ a := bot_le

@[simp] theorem posetEmpty_le_star (a : PosetEmpty) : a ≤ .star := le_top

@[simp] theorem posetEmpty_toBoolPair_empty : PosetEmpty.empty.toBoolPair = (false, false) := rfl

@[simp] theorem posetEmpty_toBoolPair_zero : PosetEmpty.zero.toBoolPair = (true, false) := rfl

@[simp] theorem posetEmpty_toBoolPair_one : PosetEmpty.one.toBoolPair = (false, true) := rfl

@[simp] theorem posetEmpty_toBoolPair_star : PosetEmpty.star.toBoolPair = (true, true) := rfl

@[simp] theorem posetEmpty_toBoolPair_fst (a : PosetEmpty) :
    a.toBoolPair.1 = true ↔ (.zero : PosetEmpty) ≤ a := by
  cases a <;> decide

@[simp] theorem posetEmpty_toBoolPair_snd (a : PosetEmpty) :
    a.toBoolPair.2 = true ↔ (.one : PosetEmpty) ≤ a := by
  cases a <;> decide

/-- Sub-poset order embedding `P_{01} ↪o P_⋆` (`mpartition_arxiv.tex:182`). -/
@[expose] def poset01EmbedStar : Poset01 ↪o PosetStar where
  toFun
    | .zero => .zero
    | .one => .one
  inj' a b := by cases a <;> cases b <;> simp
  map_rel_iff' {a b} := by cases a <;> cases b <;> decide

/-- Sub-poset order embedding `P_⋆ ↪o P_∅` (`mpartition_arxiv.tex:182`). -/
@[expose] def posetStarEmbedEmpty : PosetStar ↪o PosetEmpty where
  toFun
    | .zero => .zero
    | .one => .one
    | .star => .star
  inj' a b := by cases a <;> cases b <;> simp
  map_rel_iff' {a b} := by cases a <;> cases b <;> decide

/-- Composite sub-poset order embedding `P_{01} ↪o P_∅` (`mpartition_arxiv.tex:186`). -/
@[expose] def poset01EmbedEmpty : Poset01 ↪o PosetEmpty :=
  poset01EmbedStar.trans posetStarEmbedEmpty

@[simp] theorem poset01EmbedStar_zero : poset01EmbedStar .zero = .zero := rfl

@[simp] theorem poset01EmbedStar_one : poset01EmbedStar .one = .one := rfl

@[simp] theorem posetStarEmbedEmpty_zero : posetStarEmbedEmpty .zero = .zero := rfl

@[simp] theorem posetStarEmbedEmpty_one : posetStarEmbedEmpty .one = .one := rfl

@[simp] theorem posetStarEmbedEmpty_star : posetStarEmbedEmpty .star = .star := rfl

@[simp] theorem poset01EmbedEmpty_zero : poset01EmbedEmpty .zero = .zero := rfl

@[simp] theorem poset01EmbedEmpty_one : poset01EmbedEmpty .one = .one := rfl

@[simp] theorem posetStarEmbedEmpty_ne_empty (a : PosetStar) :
    posetStarEmbedEmpty a ≠ .empty := by
  cases a <;> decide

@[simp] theorem poset01EmbedStar_ne_star (a : Poset01) :
    poset01EmbedStar a ≠ .star := by
  cases a <;> decide

/-- **Proposition 2.4 (`prop:subposet`, `mpartition_arxiv.tex:178`)**: every sub-poset order
embedding `e : P₁ ↪o P₂` embeds the class of finite `(P₁, σ)`-structures injectively into the class
of finite `(P₂, σ)`-structures while preserving and reflecting homomorphisms, induced substructure
embeddings, isomorphisms, and cores. -/
@[expose] def subposetLift {σ : FinSignature} {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ↪o P₂) : FinRelStruct σ P₁ ↪ FinRelStruct σ P₂ where
  toFun := FinRelStruct.mapVal e
  inj' G₁ G₂ h := by
    rcases G₁ with ⟨n₁, s₁⟩
    rcases G₂ with ⟨n₂, s₂⟩
    have hn : n₁ = n₂ := congrArg FinRelStruct.numVerts h
    subst hn
    refine FinRelStruct.ext rfl (heq_of_eq ?_)
    have hs : s₁.mapVal e = s₂.mapVal e := eq_of_heq (FinRelStruct.mk.inj h).2
    ext i t
    exact e.injective (congrFun (congrFun (congrArg RelStruct.interp hs) i) t)

/-- Proposition 2.4 (`prop:subposet`, `mpartition_arxiv.tex:178`): homomorphism reflection and
preservation under `subposetLift`, together with range characterization
`Cat_{P₁}^σ ⊆ Cat_{P₂}^σ`. -/
theorem prop_subposet {σ : FinSignature} {P₁ P₂ : Type*} [PartialOrder P₁] [PartialOrder P₂]
    (e : P₁ ↪o P₂) :
    (∀ G H : FinRelStruct σ P₁,
      Nonempty ((subposetLift e G).struct.Hom (subposetLift e H).struct) ↔
        Nonempty (G.struct.Hom H.struct)) ∧
    (∀ G' : FinRelStruct σ P₂,
      G' ∈ Set.range (subposetLift (σ := σ) e) ↔
        ∀ i t, G'.struct.interp i t ∈ Set.range e) := by
  refine ⟨fun G H ↦ RelStruct.hom_mapVal_iff e, fun G' ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨G, rfl⟩ i t; exact ⟨G.struct.interp i t, rfl⟩
  · intro hmem
    refine ⟨⟨G'.numVerts, ⟨fun i t ↦ (hmem i t).choose⟩⟩, ?_⟩
    rcases G' with ⟨n, s⟩
    refine FinRelStruct.ext rfl (heq_of_eq ?_)
    ext i t
    exact (hmem i t).choose_spec

/-- View a finite `(01, σ)`-structure as a `(⋆, σ)`-structure (`Cat_{01}^σ ⊂ Cat_⋆^σ`,
`mpartition_arxiv.tex:186`). -/
abbrev lift01ToStar {σ : FinSignature} (G : FinRelStruct σ Poset01) :
    FinRelStruct σ PosetStar :=
  FinRelStruct.mapVal poset01EmbedStar G

/-- View a finite `(⋆, σ)`-structure as a `(∅, σ)`-structure (`Cat_⋆^σ ⊂ Cat_∅^σ`,
`mpartition_arxiv.tex:186`). -/
abbrev liftStarToEmpty {σ : FinSignature} (G : FinRelStruct σ PosetStar) :
    FinRelStruct σ PosetEmpty :=
  FinRelStruct.mapVal posetStarEmbedEmpty G

/-- View a finite `(01, σ)`-structure as a `(∅, σ)`-structure (`Cat_{01}^σ ⊂ Cat_∅^σ`,
`mpartition_arxiv.tex:186`). -/
abbrev lift01ToEmpty {σ : FinSignature} (G : FinRelStruct σ Poset01) :
    FinRelStruct σ PosetEmpty :=
  FinRelStruct.mapVal poset01EmbedEmpty G

@[simp] theorem liftStarToEmpty_lift01ToStar {σ : FinSignature} (G : FinRelStruct σ Poset01) :
    liftStarToEmpty (lift01ToStar G) = lift01ToEmpty G := rfl

/-! ### 2. Binary Word Encodings and Multi-Tape Polynomial-Time Structure Combinators -/

/-- Injective binary encoding of `Poset01`. -/
@[expose] def encPoset01 : Poset01 ↪ List Bool where
  toFun
    | .zero => [false]
    | .one => [true]
  inj' a b := by cases a <;> cases b <;> simp

/-- Injective binary encoding of `PosetCSP`. -/
@[expose] def encPosetCSP : PosetCSP ↪ List Bool where
  toFun
    | .zero => [false]
    | .one => [true]
  inj' a b := by cases a <;> cases b <;> simp

/-- Injective binary encoding of `PosetStar`. -/
@[expose] def encPosetStar : PosetStar ↪ List Bool where
  toFun
    | .zero => [true, false]
    | .one => [false, true]
    | .star => [true, true]
  inj' a b := by cases a <;> cases b <;> simp

/-- Injective binary encoding of `PosetEmpty`. -/
@[expose] def encPosetEmpty : PosetEmpty ↪ List Bool where
  toFun x := [x.toBoolPair.1, x.toBoolPair.2]
  inj' a b := by cases a <;> cases b <;> simp [PosetEmpty.toBoolPair]

/-- Canonical raw representation `(numVerts, tables)` of a `FinRelStruct σ P`, listing for each
relation symbol `i : Fin σ.numRels` its full truth/value table along `PaperLib.allTuples`. -/
@[expose] def toRaw {σ : FinSignature} {P : Type*} (G : FinRelStruct σ P) : ℕ × List (List P) :=
  (G.numVerts,
    (List.finRange σ.numRels).map fun i ↦
      (PaperLib.allTuples (σ.arity i) G.numVerts).map (G.struct.interp i))

@[simp] theorem toRaw_fst {σ : FinSignature} {P : Type*} (G : FinRelStruct σ P) :
    (toRaw G).1 = G.numVerts := rfl

theorem toRaw_eq {σ : FinSignature} {P : Type*} (G : FinRelStruct σ P) :
    toRaw G = (G.numVerts, (List.finRange σ.numRels).map fun i ↦
      (PaperLib.allTuples (σ.arity i) G.numVerts).map (G.struct.interp i)) := rfl

@[simp] theorem encPosetStar_zero : encPosetStar .zero = [true, false] := rfl

@[simp] theorem encPosetStar_one : encPosetStar .one = [false, true] := rfl

@[simp] theorem encPosetStar_star : encPosetStar .star = [true, true] := rfl

/-- `toRaw` is injective because `allTuples` enumerates every tuple of every relation symbol. -/
theorem toRaw_injective {σ : FinSignature} {P : Type*} :
    Injective (toRaw (σ := σ) (P := P)) := by
  rintro ⟨n₁, s₁⟩ ⟨n₂, s₂⟩ h
  have hn : n₁ = n₂ := congrArg Prod.fst h
  subst hn
  refine FinRelStruct.ext rfl (heq_of_eq ?_)
  have htbl := congrArg Prod.snd h
  ext i t
  have hi : (allTuples (σ.arity i) n₁).map (s₁.interp i) =
      (allTuples (σ.arity i) n₁).map (s₂.interp i) := by
    have hq := congrArg (fun l ↦ l[i.1]?) htbl
    dsimp only [toRaw] at hq
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (show i.1 < (List.finRange σ.numRels).length by simp [i.2]),
      List.getElem_finRange, Option.map_some, Option.some.injEq] at hq
    simpa using hq
  have ht_mem : t ∈ allTuples (σ.arity i) n₁ := mem_allTuples (σ.arity i) n₁ t
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ht_mem
  have hval := congrArg (fun l ↦ l[idx]?) hi
  simpa [List.getElem?_eq_getElem hidx, hget] using hval

/-- Multi-tape binary encoding of raw `(numVerts, tables)` pairs, encoding `numVerts` in unary and
each relation table as a framed list of `encP`-encoded entries (length polynomial in `|G|`). -/
@[expose] def encRaw {P : Type} (encP : P ↪ List Bool) : (ℕ × List (List P)) ↪ List Bool :=
  encPair encUnary (encList (encList encP))

/-- Injective binary word encoding of `FinRelStruct σ P` for multi-tape Turing machines. -/
@[expose] def encFinRelStruct (σ : FinSignature) {P : Type} (encP : P ↪ List Bool) :
    FinRelStruct σ P ↪ List Bool where
  toFun G := encRaw encP (toRaw G)
  inj' := (encRaw encP).injective.comp toRaw_injective

@[simp] theorem encFinRelStruct_apply (σ : FinSignature) {P : Type} (encP : P ↪ List Bool)
    (G : FinRelStruct σ P) : encFinRelStruct σ encP G = encRaw encP (toRaw G) := rfl

theorem numVerts_le_length_encRaw {P : Type} (encP : P ↪ List Bool) (raw : ℕ × List (List P)) :
    raw.1 ≤ (encRaw encP raw).length := by
  simpa [encRaw, encUnary_apply] using length_le_encPair_left encUnary (encList (encList encP)) raw

theorem numVerts_le_length_encFinRelStruct (σ : FinSignature) {P : Type} (encP : P ↪ List Bool)
    (G : FinRelStruct σ P) : G.numVerts ≤ (encFinRelStruct σ encP G).length :=
  numVerts_le_length_encRaw encP (toRaw G)

/-- Conjunction of two polynomial-time Boolean predicates sharing an input encoding. -/
theorem ptAnd {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → Bool}
    (ha : ComputableInPolyTime a encIn encBool) (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x ↦ a x && b x) encIn encBool :=
  ComputableInPolyTime.bool_and' ha hb

/-- Disjunction of two polynomial-time Boolean predicates sharing an input encoding. -/
theorem ptOr {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → Bool}
    (ha : ComputableInPolyTime a encIn encBool) (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x ↦ a x || b x) encIn encBool :=
  ComputableInPolyTime.bool_or.comp (ha.prod hb)

/-- Negation of a polynomial-time Boolean predicate. -/
theorem ptNot {γ : Type} {encIn : γ ↪ List Bool} {a : γ → Bool}
    (ha : ComputableInPolyTime a encIn encBool) :
    ComputableInPolyTime (fun x ↦ !a x) encIn encBool :=
  ComputableInPolyTime.bool_not.comp ha

theorem listAll_congr {α : Type*} {l₁ l₂ : List α} {p q : α → Bool} (hl : l₁ = l₂)
    (hpq : ∀ x ∈ l₁, p x = q x) : l₁.all p = l₂.all q := by
  subst hl
  exact Bool.eq_iff_iff.mpr ⟨fun h ↦ List.all_eq_true.mpr fun x hx ↦
      hpq x hx ▸ List.all_eq_true.mp h x hx,
    fun h ↦ List.all_eq_true.mpr fun x hx ↦ (hpq x hx).symm ▸ List.all_eq_true.mp h x hx⟩

theorem listAny_congr {α : Type*} {l₁ l₂ : List α} {p q : α → Bool} (hl : l₁ = l₂)
    (hpq : ∀ x ∈ l₁, p x = q x) : l₁.any p = l₂.any q := by
  subst hl
  exact Bool.eq_iff_iff.mpr ⟨fun h ↦ by
      obtain ⟨x, hx, hpx⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨x, hx, hpq x hx ▸ hpx⟩,
    fun h ↦ by
      obtain ⟨x, hx, hqx⟩ := List.any_eq_true.mp h
      exact List.any_eq_true.mpr ⟨x, hx, (hpq x hx).symm ▸ hqx⟩⟩

/-- Binary encoding of `(01, σ)`-structures. -/
abbrev enc01 (σ : FinSignature) : FinRelStruct σ Poset01 ↪ List Bool :=
  encFinRelStruct σ encPoset01

/-- Binary encoding of `(⋆, σ)`-structures. -/
abbrev encStar (σ : FinSignature) : FinRelStruct σ PosetStar ↪ List Bool :=
  encFinRelStruct σ encPosetStar

/-- Binary encoding of `(∅, σ)`-structures. -/
abbrev encEmpty (σ : FinSignature) : FinRelStruct σ PosetEmpty ↪ List Bool :=
  encFinRelStruct σ encPosetEmpty

/-- Binary encoding of Boolean relational `σ`-structures. -/
abbrev encBoolStruct (σ : FinSignature) : FinRelStruct σ Bool ↪ List Bool :=
  encFinRelStruct σ encBool

/-- Certify polynomial-time computability of a structure map `f : FinRelStruct σ₁ P₁ →
FinRelStruct σ₂ P₂` from a raw representation map `fRaw`. -/
theorem computableInPolyTime_of_raw {σ₁ σ₂ : FinSignature} {P₁ P₂ : Type}
    {encP₁ : P₁ ↪ List Bool} {encP₂ : P₂ ↪ List Bool}
    {f : FinRelStruct σ₁ P₁ → FinRelStruct σ₂ P₂}
    {fRaw : ℕ × List (List P₁) → ℕ × List (List P₂)}
    (hf : ComputableInPolyTime fRaw (encRaw encP₁) (encRaw encP₂))
    (hraw : ∀ G, toRaw (f G) = fRaw (toRaw G)) :
    ComputableInPolyTime f (encFinRelStruct σ₁ encP₁) (encFinRelStruct σ₂ encP₂) := by
  have h1 : ComputableInPolyTime toRaw (encFinRelStruct σ₁ encP₁) (encRaw encP₁) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact (hf.comp h1).of_enc_eq fun G ↦ by
    simp only [Function.comp_apply, encFinRelStruct, Function.Embedding.coeFn_mk, hraw G]

/-- Certify polynomial-time computability of a map into `FinRelStruct σ P` from a raw builder. -/
theorem computableInPolyTime_toStruct_of_raw {α : Type} {encIn : α ↪ List Bool}
    {σ : FinSignature} {P : Type} {encP : P ↪ List Bool}
    {f : α → FinRelStruct σ P} {fRaw : α → ℕ × List (List P)}
    (hf : ComputableInPolyTime fRaw encIn (encRaw encP))
    (hraw : ∀ a, toRaw (f a) = fRaw a) :
    ComputableInPolyTime f encIn (encFinRelStruct σ encP) :=
  hf.of_enc_eq fun a ↦ by simp [encFinRelStruct, hraw a]

/-- Certify polynomial-time computability of a map out of `FinRelStruct σ P` from a raw reader. -/
theorem computableInPolyTime_fromStruct_of_raw {β : Type} {encOut : β ↪ List Bool}
    {σ : FinSignature} {P : Type} {encP : P ↪ List Bool}
    {f : FinRelStruct σ P → β} {fRaw : ℕ × List (List P) → β}
    (hf : ComputableInPolyTime fRaw (encRaw encP) encOut)
    (hraw : ∀ G, f G = fRaw (toRaw G)) :
    ComputableInPolyTime f (encFinRelStruct σ encP) encOut := by
  have h1 : ComputableInPolyTime toRaw (encFinRelStruct σ encP) (encRaw encP) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact (hf.comp h1).of_enc_eq fun G ↦ by simp [hraw G]

/-- Enumerate all length-`k` lists over `{0, ..., n - 1}` in the exact order of `allTuples k n`. -/
@[expose] def allTuplesNat : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, n => (List.range n).flatMap fun x ↦ (allTuplesNat k n).map (x :: ·)

/-- Convert a `Fin`-tuple `t : Fin k → Fin n` to its list of underlying natural numbers. -/
@[expose] def tupleToList {k n : ℕ} (t : Fin k → Fin n) : List ℕ :=
  List.ofFn fun s : Fin k ↦ (t s).1

@[simp] theorem tupleToList_zero {n : ℕ} (t : Fin 0 → Fin n) : tupleToList t = [] := rfl

@[simp] theorem tupleToList_cons {k n : ℕ} (x : Fin n) (t : Fin k → Fin n) :
    tupleToList (Fin.cons x t) = x.1 :: tupleToList t := by
  simp [tupleToList, List.ofFn_succ]

@[simp] theorem length_tupleToList {k n : ℕ} (t : Fin k → Fin n) :
    (tupleToList t).length = k := by
  simp [tupleToList]

@[simp] theorem getElem_tupleToList {k n : ℕ} (t : Fin k → Fin n) (s : ℕ)
    (hs : s < (tupleToList t).length) :
    (tupleToList t)[s]'hs = (t ⟨s, by simpa [tupleToList] using hs⟩).1 := by
  simp [tupleToList]

@[simp] theorem getElem?_tupleToList {k n : ℕ} (t : Fin k → Fin n) (s : ℕ) :
    (tupleToList t)[s]? = if hs : s < k then some (t ⟨s, hs⟩).1 else none := by
  simp [tupleToList, List.getElem?_ofFn]

theorem getD_tupleToList {k n : ℕ} (t : Fin k → Fin n) (s : Fin k) (d : ℕ) :
    (tupleToList t).getD s.1 d = (t s).1 := by
  simp [tupleToList, List.getD_eq_getElem?_getD, s.2]

/-- `allTuplesNat k n` equals `(allTuples k n).map tupleToList`. -/
theorem allTuplesNat_eq_map (k n : ℕ) :
    allTuplesNat k n = (allTuples k n).map tupleToList := by
  induction k with
  | zero => simp [allTuplesNat, tupleToList]
  | succ k ih =>
    have hrange : List.range n = (List.finRange n).map Fin.val := by
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
    rw [allTuplesNat, allTuples_succ, hrange, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun x _ ↦ ?_
    rw [ih, List.map_map, List.map_map]
    exact List.map_congr_left fun t _ ↦ (tupleToList_cons x t).symm

/-- Mapping an evaluator `eval : List ℕ → P` over `allTuplesNat k n` reproduces
`(allTuples k n).map g` whenever `eval (tupleToList t) = g t` for all `t`. -/
theorem map_allTuplesNat_eq {P : Type*} (k n : ℕ) (eval : List ℕ → P)
    (g : (Fin k → Fin n) → P) (heval : ∀ t : Fin k → Fin n, eval (tupleToList t) = g t) :
    (allTuplesNat k n).map eval = (allTuples k n).map g := by
  rw [allTuplesNat_eq_map, List.map_map]
  exact List.map_congr_left fun t _ ↦ heval t

/-- For every fixed arity `k : ℕ`, enumerating `allTuplesNat k (n x)` is computable in polynomial
time from a unary vertex count `n x`. -/
theorem computableInPolyTime_allTuplesNat {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (k : ℕ) :
    ComputableInPolyTime (fun x ↦ allTuplesNat k (n x)) encIn
      (encList (encList encUnary)) := by
  induction k with
  | zero => exact ComputableInPolyTime.const [[]]
  | succ k ih =>
    simp only [allTuplesNat]
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hp := ComputableInPolyTime.id' (encIn := encPair encIn encUnary)
    refine ComputableInPolyTime.mapWithInput (ih.comp hp.fst') ?_
    have hq := ComputableInPolyTime.id' (encIn :=
      encPair (encPair encIn encUnary) (encList encUnary))
    exact ComputableInPolyTime.cons' hq.fst'.snd' hq.snd'

/-- Exact mixed-radix position of a length-`k` tuple `xs` inside `allTuples k n`. -/
@[expose] def tupleIdxFixed : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, n, xs => xs.headD 0 * n ^ k + tupleIdxFixed k n xs.tail

private theorem length_allTuples_eq (k n : ℕ) : (allTuples k n).length = n ^ k :=
  length_allTuples k n

private theorem getElem_flatMap_blocks {α β : Type*} (xs : List α) (f : α → List β) (m : ℕ)
    (hlen : ∀ x ∈ xs, (f x).length = m) (a b : ℕ) (ha : a < xs.length) (hb : b < m) :
    ∃ h : a * m + b < (xs.flatMap f).length,
      (xs.flatMap f)[a * m + b]'h =
        (f xs[a])[b]'(by rw [hlen _ (List.getElem_mem ha)]; exact hb) := by
  induction xs generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    have hxm : (f x).length = m := hlen x List.mem_cons_self
    cases a with
    | zero =>
      simp only [zero_mul, zero_add, List.flatMap_cons, List.getElem_cons_zero]
      have hlt : b < (f x ++ xs.flatMap f).length := by rw [List.length_append, hxm]; omega
      exact ⟨hlt, List.getElem_append_left (by rw [hxm]; exact hb)⟩
    | succ a =>
      have ha' : a < xs.length := by simp at ha; omega
      obtain ⟨hrest, hval⟩ := ih (fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)) a ha'
      have harith : (a + 1) * m + b = m + (a * m + b) := by ring
      have hlt : (a + 1) * m + b < (f x ++ xs.flatMap f).length := by
        rw [List.length_append, hxm, harith]; omega
      refine ⟨hlt, ?_⟩
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hxm, harith]; omega)]
      have hsub : (a + 1) * m + b - (f x).length = a * m + b := by rw [hxm, harith]; omega
      simpa [hsub] using hval

/-- Indexing `allTuples k n` at `tupleIdxFixed k n (tupleToList t)` recovers `t` identically. -/
theorem getElem_allTuples_tupleIdxFixed {k n : ℕ} (t : Fin k → Fin n) :
    ∃ h : tupleIdxFixed k n (tupleToList t) < (allTuples k n).length,
      (allTuples k n)[tupleIdxFixed k n (tupleToList t)]'h = t := by
  induction k with
  | zero =>
    refine ⟨by simp [tupleIdxFixed], Subsingleton.elim _ _⟩
  | succ k ih =>
    have ht : t = Fin.cons (t 0) (Fin.tail t) := by ext s; exact Fin.cases rfl (fun _ ↦ rfl) s
    obtain ⟨htail, htail_eq⟩ := ih (Fin.tail t)
    have hidx : tupleIdxFixed (k + 1) n (tupleToList t) =
        (t 0).1 * n ^ k + tupleIdxFixed k n (tupleToList (Fin.tail t)) := by
      conv_lhs => rw [ht, tupleToList_cons]
      rfl
    have htail' : tupleIdxFixed k n (tupleToList (Fin.tail t)) < n ^ k := by
      rwa [length_allTuples_eq] at htail
    obtain ⟨hflat, hflat_eq⟩ := getElem_flatMap_blocks (List.finRange n)
      (fun x : Fin n ↦ (allTuples k n).map fun r ↦ Fin.cons (α := fun _ ↦ Fin n) x r) (n ^ k)
      (fun _ _ ↦ by rw [List.length_map, length_allTuples_eq]) (t 0).1 _
      (by simp [(t 0).2]) htail'
    simp only [hidx, allTuples_succ]
    refine ⟨hflat, ?_⟩
    rw [hflat_eq]
    simp only [List.getElem_finRange, List.getElem_map, htail_eq]
    exact ht.symm

/-- For every fixed `k : ℕ`, `tupleIdxFixed k` is computable in polynomial time on unary inputs. -/
theorem computableInPolyTime_tupleIdxFixed (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ tupleIdxFixed k p.1 p.2)
      (encPair encUnary (encList encUnary)) encUnary := by
  induction k with
  | zero => exact ComputableInPolyTime.const 0
  | succ k ih =>
    have hp := ComputableInPolyTime.id' (encIn := encPair encUnary (encList encUnary))
    have hhead : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.2.headD 0)
        (encPair encUnary (encList encUnary)) encUnary :=
      (ComputableInPolyTime.headD 0).comp hp.snd'
    have hpow : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.1 ^ k)
        (encPair encUnary (encList encUnary)) encUnary := by fun_prop
    have htail : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ tupleIdxFixed k p.1 p.2.tail)
        (encPair encUnary (encList encUnary)) encUnary :=
      ih.comp (hp.fst'.prod ((ComputableInPolyTime.listTail encUnary).comp hp.snd'))
    simp only [tupleIdxFixed]
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (hhead.prod hpow)).prod htail)

/-- Look up relation symbol `i` of arity `k` at tuple `xs` in a raw structure representation. -/
@[expose] def rawLookup {P : Type*} (dflt : P) (i k : ℕ) (raw : ℕ × List (List P))
    (xs : List ℕ) : P :=
  (raw.2.getD i []).getD (tupleIdxFixed k raw.1 xs) dflt

/-- `rawLookup` recovers `G.struct.interp i t` identically on `toRaw G`. -/
@[simp] theorem rawLookup_toRaw {σ : FinSignature} {P : Type*} (dflt : P)
    (G : FinRelStruct σ P) (i : Fin σ.numRels) (t : Fin (σ.arity i) → Fin G.numVerts) :
    rawLookup dflt i.1 (σ.arity i) (toRaw G) (tupleToList t) = G.struct.interp i t := by
  obtain ⟨hlt, heq⟩ := getElem_allTuples_tupleIdxFixed t
  have htbl : ((toRaw G).2).getD i.1 [] =
      (allTuples (σ.arity i) G.numVerts).map (G.struct.interp i) := by
    have hi : i.1 < ((List.finRange σ.numRels).map fun j ↦
        (allTuples (σ.arity j) G.numVerts).map (G.struct.interp j)).length := by simp [i.2]
    rw [toRaw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getElem_map, List.getElem_finRange]
    simp
  rw [rawLookup, toRaw_fst, htbl, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, heq]

/-- For fixed `i, k : ℕ` and fallback `dflt : P`, `rawLookup` is computable in polynomial time. -/
theorem computableInPolyTime_rawLookup {γ P : Type} {encIn : γ ↪ List Bool}
    {encP : P ↪ List Bool} (dflt : P) (i k : ℕ)
    {raw : γ → ℕ × List (List P)} {xs : γ → List ℕ}
    (hraw : ComputableInPolyTime raw encIn (encRaw encP))
    (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ rawLookup dflt i k (raw x) (xs x)) encIn encP := by
  have htbl : ComputableInPolyTime (fun x ↦ (raw x).2.getD i []) encIn (encList encP) :=
    ComputableInPolyTime.listGetDWithInput hraw.snd' (ComputableInPolyTime.const i) []
  have hidx : ComputableInPolyTime (fun x ↦ tupleIdxFixed k (raw x).1 (xs x)) encIn encUnary :=
    (computableInPolyTime_tupleIdxFixed k).comp (hraw.fst'.prod hxs)
  exact ComputableInPolyTime.listGetDWithInput htbl hidx dflt

/-- Build a raw `σ`-structure from a vertex count `nOut` and per-symbol tuple evaluators `eval`. -/
@[expose] def rawBuildStruct (σ : FinSignature) {γ P : Type*} (nOut : γ → ℕ)
    (eval : Fin σ.numRels → γ → List ℕ → P) (x : γ) : ℕ × List (List P) :=
  (nOut x, (List.finRange σ.numRels).map fun i ↦
    (allTuplesNat (σ.arity i) (nOut x)).map (eval i x))

theorem rawBuildStruct_eq (σ : FinSignature) {γ P : Type*} (nOut : γ → ℕ)
    (eval : Fin σ.numRels → γ → List ℕ → P) (x : γ) :
    rawBuildStruct σ nOut eval x =
      (nOut x, (List.finRange σ.numRels).map fun i ↦
        (allTuplesNat (σ.arity i) (nOut x)).map (eval i x)) := rfl

/-- `rawBuildStruct` matches `toRaw (f x)` whenever `nOut` and `eval` agree with `f x`. -/
theorem toRaw_eq_rawBuildStruct {σ : FinSignature} {γ P : Type*}
    (f : γ → FinRelStruct σ P) (nOut : γ → ℕ) (eval : Fin σ.numRels → γ → List ℕ → P)
    (hn : ∀ x, (f x).numVerts = nOut x)
    (heval : ∀ x (i : Fin σ.numRels) (t : Fin (σ.arity i) → Fin (f x).numVerts),
      eval i x (tupleToList t) = (f x).struct.interp i t) (x : γ) :
    toRaw (f x) = rawBuildStruct σ nOut eval x := by
  simp only [toRaw, rawBuildStruct, ← hn x]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  exact (map_allTuplesNat_eq (σ.arity i) (f x).numVerts (eval i x) ((f x).struct.interp i)
    (heval x i)).symm

/-- `rawBuildStruct` is computable in polynomial time whenever `nOut` is unary polynomial-time and
each of the finitely many relation evaluators `eval i` is polynomial-time. -/
theorem computableInPolyTime_rawBuildStruct (σ : FinSignature) {γ P : Type}
    {encIn : γ ↪ List Bool} {encP : P ↪ List Bool}
    {nOut : γ → ℕ} {eval : Fin σ.numRels → γ → List ℕ → P}
    (hn : ComputableInPolyTime nOut encIn encUnary)
    (heval : ∀ i : Fin σ.numRels,
      ComputableInPolyTime (fun p : γ × List ℕ ↦ eval i p.1 p.2)
        (encPair encIn (encList encUnary)) encP) :
    ComputableInPolyTime (rawBuildStruct σ nOut eval) encIn (encRaw encP) := by
  refine hn.prod ?_
  refine ComputableInPolyTime.mapConst (List.finRange σ.numRels) fun i _ ↦ ?_
  refine ComputableInPolyTime.mapWithInput (computableInPolyTime_allTuplesNat hn (σ.arity i)) ?_
  exact heval i

/-- Pointwise value transport `FinRelStruct.mapVal g` between finite label types is computable in
polynomial time for every signature `σ`. -/
theorem computableInPolyTime_mapVal (σ : FinSignature) {P₁ P₂ : Type} [Finite P₁]
    (encP₁ : P₁ ↪ List Bool) (encP₂ : P₂ ↪ List Bool) (g : P₁ → P₂) :
    ComputableInPolyTime (FinRelStruct.mapVal (σ := σ) g)
      (encFinRelStruct σ encP₁) (encFinRelStruct σ encP₂) := by
  have hg : ComputableInPolyTime g encP₁ encP₂ := ComputableInPolyTime.of_finite g
  let fRaw (raw : ℕ × List (List P₁)) : ℕ × List (List P₂) :=
    (raw.1, raw.2.map fun tbl ↦ tbl.map g)
  have hfRaw : ComputableInPolyTime fRaw (encRaw encP₁) (encRaw encP₂) := by
    have hp := ComputableInPolyTime.id' (encIn := encRaw encP₁)
    refine hp.fst'.prod ?_
    exact (ComputableInPolyTime.map (ComputableInPolyTime.map hg)).comp hp.snd'
  refine computableInPolyTime_of_raw hfRaw fun G ↦ ?_
  simp [toRaw, fRaw, List.map_map, Function.comp_def]

/-- Exact quotient `x / d` on natural numbers computed via counting multiples in `List.range x`. -/
private def unaryDivAux (x d : ℕ) : ℕ :=
  if d == 0 then 0 else ((List.range x).filter fun q ↦ decide ((q + 1) * d ≤ x)).length

private theorem unaryDivAux_eq (x d : ℕ) : unaryDivAux x d = x / d := by
  by_cases hd : d = 0
  · simp [unaryDivAux, hd]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hiff : ∀ q : ℕ, (q + 1) * d ≤ x ↔ q < x / d := fun q ↦ by
      constructor <;> intro h
      · have h1 := Nat.div_add_mod x d
        have h2 := Nat.mod_lt x hdpos
        by_contra hge
        have hle : x / d ≤ q := not_lt.mp hge
        have hmul : (x / d + 1) * d ≤ (q + 1) * d := Nat.mul_le_mul_right d (by omega)
        nlinarith
      · have hle : q + 1 ≤ x / d := h
        exact (Nat.mul_le_mul_right d hle).trans (Nat.div_mul_le_self x d)
    have hfilt : ((List.range x).filter fun q ↦ decide ((q + 1) * d ≤ x)) = List.range (x / d) := by
      have hle : x / d ≤ x := Nat.div_le_self x d
      have hsplit : List.range x = List.range (x / d) ++
          (List.range (x - x / d)).map (· + x / d) := by
        refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
        by_cases hi : i < x / d
        · rw [List.getElem_range, List.getElem_append_left (by simp [hi]), List.getElem_range]
        · rw [List.getElem_range, List.getElem_append_right (by simp; omega)]
          simp; omega
      rw [hsplit, List.filter_append]
      have hleft : ((List.range (x / d)).filter fun q ↦ decide ((q + 1) * d ≤ x)) =
          List.range (x / d) :=
        List.filter_eq_self.mpr fun q hq ↦ by
          simp [hiff, List.mem_range.mp hq]
      have hright : (((List.range (x - x / d)).map (· + x / d)).filter
          fun q ↦ decide ((q + 1) * d ≤ x)) = [] :=
        List.filter_eq_nil_iff.mpr fun q hq ↦ by
          rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
          simp [hiff]
      rw [hleft, hright, List.append_nil]
    simp [unaryDivAux, hd, hfilt]

/-- Natural division `p.1 / p.2` is computable in polynomial time on unary naturals. -/
theorem computableInPolyTime_unary_div :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 / p.2)
      (encPair encUnary encUnary) encUnary := by
  suffices h : ComputableInPolyTime (fun p : ℕ × ℕ ↦ unaryDivAux p.1 p.2)
      (encPair encUnary encUnary) encUnary by
    exact h.of_enc_eq fun p ↦ by rw [unaryDivAux_eq]
  have hp := ComputableInPolyTime.id' (encIn := encPair encUnary encUnary)
  have hcond : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2 == 0)
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_beq hp.snd' (ComputableInPolyTime.const 0)
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ (List.range p.1).filter fun q ↦ decide ((q + 1) * p.2 ≤ p.1))
      (encPair encUnary encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hp.fst') ?_
    have hq := ComputableInPolyTime.id' (encIn := encPair (encPair encUnary encUnary) encUnary)
    have hlhs : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ ↦ (z.2 + 1) * z.1.2)
        (encPair (encPair encUnary encUnary) encUnary) encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.unary_add.comp
          (hq.snd'.prod (ComputableInPolyTime.const 1))).prod hq.fst'.snd')
    exact ComputableInPolyTime.unary_le' hlhs hq.fst'.fst'
  exact ComputableInPolyTime.ite hcond (ComputableInPolyTime.const 0)
    ((ComputableInPolyTime.length_list encUnary).comp hfilt)

/-- Natural remainder `p.1 % p.2` is computable in polynomial time on unary naturals. -/
theorem computableInPolyTime_unary_mod :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 % p.2)
      (encPair encUnary encUnary) encUnary := by
  have hp := ComputableInPolyTime.id' (encIn := encPair encUnary encUnary)
  have hsub : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1 - (p.1 / p.2) * p.2)
      (encPair encUnary encUnary) encUnary := by
    have hprod := ComputableInPolyTime.unary_mul.comp
      (computableInPolyTime_unary_div.prod hp.snd')
    fun_prop
  exact hsub.of_enc_eq fun p ↦ by
    have := Nat.div_add_mod p.1 p.2
    have : p.1 % p.2 = p.1 - (p.1 / p.2) * p.2 := by rw [mul_comm]; omega
    rw [this]

/-! ### 3. Homomorphism Decision Problems, Matrix Partitions, and Dichotomies (Section 2) -/

/-- **Definition 2.5 (`mpartition_arxiv.tex:191`)**: the generalized matrix partition problem
`MP^σ(H)` (with `01` subscript omitted as in the paper) for a `(⋆, σ)`-target `H` is the set of
all finite `(01, σ)`-structures admitting a homomorphism to `H`. -/
@[expose] def MP (σ : FinSignature) (H : FinRelStruct σ PosetStar) :
    Set (FinRelStruct σ Poset01) :=
  { G | Nonempty ((lift01ToStar G).struct.Hom H.struct) }

/-- **Definition 2.5 (`mpartition_arxiv.tex:191`)**: `MP_⋆^σ(H)` is the set of all finite
`(⋆, σ)`-structures admitting a homomorphism to the `(⋆, σ)`-structure `H`. -/
@[expose] def MPStar (σ : FinSignature) (H : FinRelStruct σ PosetStar) :
    Set (FinRelStruct σ PosetStar) :=
  { G | Nonempty (G.struct.Hom H.struct) }

/-- **Definition 2.5 (`mpartition_arxiv.tex:197`)**: `MP_∅^σ(H)` is the set of all finite
`(∅, σ)`-structures admitting a homomorphism to the `(∅, σ)`-structure `H`. -/
@[expose] def MPEmpty (σ : FinSignature) (H : FinRelStruct σ PosetEmpty) :
    Set (FinRelStruct σ PosetEmpty) :=
  { G | Nonempty (G.struct.Hom H.struct) }

/-- **Definition 2.5 (`mpartition_arxiv.tex:193`)**: `CSP^σ(H)` is the set of all finite Boolean
relational `σ`-structures admitting a homomorphism to `H`. -/
@[expose] def CSP (σ : FinSignature) (H : FinRelStruct σ Bool) :
    Set (FinRelStruct σ Bool) :=
  { G | Nonempty (G.struct.Hom H.struct) }

/-- Directed-graph specialization `MP(H)` (`mpartition_arxiv.tex:203`). -/
abbrev MPGraph (H : FinRelStruct FinSignature.dirGraphSig PosetStar) :
    Set (FinRelStruct FinSignature.dirGraphSig Poset01) :=
  MP FinSignature.dirGraphSig H

/-- Directed-graph specialization `MP_⋆(H)` (`mpartition_arxiv.tex:203`). -/
abbrev MPStarGraph (H : FinRelStruct FinSignature.dirGraphSig PosetStar) :
    Set (FinRelStruct FinSignature.dirGraphSig PosetStar) :=
  MPStar FinSignature.dirGraphSig H

/-- Directed-graph specialization `MP_∅(H)` (`mpartition_arxiv.tex:203`). -/
abbrev MPEmptyGraph (H : FinRelStruct FinSignature.dirGraphSig PosetEmpty) :
    Set (FinRelStruct FinSignature.dirGraphSig PosetEmpty) :=
  MPEmpty FinSignature.dirGraphSig H

/-- Directed-graph specialization `CSP(H)` (`mpartition_arxiv.tex:203`). -/
abbrev CSPGraph (H : FinRelStruct FinSignature.dirGraphSig Bool) :
    Set (FinRelStruct FinSignature.dirGraphSig Bool) :=
  CSP FinSignature.dirGraphSig H

@[simp] theorem mem_mp_iff {σ : FinSignature} {H : FinRelStruct σ PosetStar}
    {G : FinRelStruct σ Poset01} :
    G ∈ MP σ H ↔ Nonempty ((lift01ToStar G).struct.Hom H.struct) := .rfl

@[simp] theorem mem_mpStar_iff {σ : FinSignature} {H G : FinRelStruct σ PosetStar} :
    G ∈ MPStar σ H ↔ Nonempty (G.struct.Hom H.struct) := .rfl

@[simp] theorem mem_mpEmpty_iff {σ : FinSignature} {H G : FinRelStruct σ PosetEmpty} :
    G ∈ MPEmpty σ H ↔ Nonempty (G.struct.Hom H.struct) := .rfl

@[simp] theorem mem_csp_iff {σ : FinSignature} {H G : FinRelStruct σ Bool} :
    G ∈ CSP σ H ↔ Nonempty (G.struct.Hom H.struct) := .rfl

/-- Decode a raw bitstring certificate `w` of chunks of size `h` into a vertex map `u ↦ c < h` by
finding the index of the first `true` bit in chunk `u` (`[u * h, (u + 1) * h)`). -/
private def certColor (h : ℕ) (w : List Bool) (u : ℕ) : ℕ :=
  ((List.range h).filter fun c ↦ w.getD (u * h + c) false).headD 0

private theorem certColor_lt {h : ℕ} (hh : 0 < h) (w : List Bool) (u : ℕ) :
    certColor h w u < h := by
  unfold certColor
  cases hfilt : (List.range h).filter (fun c ↦ w.getD (u * h + c) false) with
  | nil => simpa using hh
  | cons a as =>
    have hmem : a ∈ (List.range h).filter (fun c ↦ w.getD (u * h + c) false) := by
      rw [hfilt]; exact List.mem_cons_self
    exact List.mem_range.mp (List.mem_of_mem_filter hmem)

private theorem certColor_encode {n h : ℕ} (f : Fin n → Fin h) (k : ℕ) (u : Fin n) :
    certColor h
      (((List.finRange n).flatMap fun v ↦
        (List.range h).map fun c ↦ decide (c = (f v).1)) ++ List.replicate k false) u.1 =
      (f u).1 := by
  have hbit : ∀ c : ℕ, c < h →
      (((List.finRange n).flatMap fun v ↦
        (List.range h).map fun c' ↦ decide (c' = (f v).1)) ++
          List.replicate k false).getD (u.1 * h + c) false = decide (c = (f u).1) := by
    intro c hc
    obtain ⟨hlt, heq⟩ := getElem_flatMap_blocks (List.finRange n)
      (fun v ↦ (List.range h).map fun c' ↦ decide (c' = (f v).1)) h
      (fun _ _ ↦ by simp) u.1 c (by simp [u.2]) hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    simpa using heq
  have hfilt : ((List.range h).filter fun c ↦
      (((List.finRange n).flatMap fun v ↦
        (List.range h).map fun c' ↦ decide (c' = (f v).1)) ++
          List.replicate k false).getD (u.1 * h + c) false) = [(f u).1] := by
    have hcongr : ((List.range h).filter fun c ↦
        (((List.finRange n).flatMap fun v ↦
          (List.range h).map fun c' ↦ decide (c' = (f v).1)) ++
            List.replicate k false).getD (u.1 * h + c) false) =
        (List.range h).filter (fun c ↦ decide (c = (f u).1)) :=
      List.filter_congr fun c hc ↦ hbit c (List.mem_range.mp hc)
    rw [hcongr]
    have hlt := (f u).2
    have hsplit : List.range h = List.range (f u).1 ++ [(f u).1] ++
        (List.range (h - (f u).1 - 1)).map (· + ((f u).1 + 1)) := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
      by_cases hi1 : i < (f u).1
      · rw [List.getElem_range, List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp [hi1]), List.getElem_range]
      · by_cases hi2 : i = (f u).1
        · subst hi2
          rw [List.getElem_range, List.getElem_append_left (by simp),
            List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_range, List.getElem_append_right (by simp; omega)]
          simp; omega
    rw [hsplit, List.filter_append, List.filter_append]
    have h1 : (List.range (f u).1).filter (fun c ↦ decide (c = (f u).1)) = [] :=
      List.filter_eq_nil_iff.mpr fun c hc ↦ by
        have := List.mem_range.mp hc; simp; omega
    have h3 : ((List.range (h - (f u).1 - 1)).map (· + ((f u).1 + 1))).filter
        (fun c ↦ decide (c = (f u).1)) = [] :=
      List.filter_eq_nil_iff.mpr fun c hc ↦ by
        rcases List.mem_map.mp hc with ⟨r, _, rfl⟩; simp; omega
    simp [h1, h3]
  rw [certColor, hfilt]; rfl

/-- Every fixed-target poset-valued homomorphism problem `{G | Nonempty (G.Hom H)}` over a finite
poset `P` belongs to `Cslib.Complexity.NP`. -/
theorem homProblem_mem_NP {σ : FinSignature} {P : Type} [PartialOrder P] [Finite P]
    [Inhabited P] (encP : P ↪ List Bool) (H : FinRelStruct σ P) :
    { G : FinRelStruct σ P | Nonempty (G.struct.Hom H.struct) } ∈
      NP (encFinRelStruct σ encP) := by
  classical
  by_cases hh0 : H.numVerts = 0
  · -- When `H` has 0 vertices, `G → H` iff `G.numVerts = 0` and all 0-ary tuples hold in `H`.
    refine P_subset_NP ⟨fun G ↦ decide (G.numVerts = 0) &&
        (List.finRange σ.numRels).all fun i ↦
          if h0 : σ.arity i = 0 then
            decide (G.struct.interp i (fun s ↦ (Nat.not_lt_zero s.1 (h0 ▸ s.2)).elim) ≤
              H.struct.interp i (fun s ↦ (Nat.not_lt_zero s.1 (h0 ▸ s.2)).elim))
          else true, ?_, ?_⟩
    · let decRaw (raw : ℕ × List (List P)) : Bool :=
        (raw.1 == 0) && (List.finRange σ.numRels).all fun i ↦
          if h0 : σ.arity i = 0 then
            decide (rawLookup default i.1 (σ.arity i) raw [] ≤
              H.struct.interp i (fun s ↦ (Nat.not_lt_zero s.1 (h0 ▸ s.2)).elim))
          else true
      refine computableInPolyTime_fromStruct_of_raw (fRaw := decRaw) ?_ fun G ↦ ?_
      · have hp := ComputableInPolyTime.id' (encIn := encRaw encP)
        refine ptAnd
          (ComputableInPolyTime.unary_beq hp.fst' (ComputableInPolyTime.const 0)) ?_
        refine ComputableInPolyTime.allConst (List.finRange σ.numRels) fun i _ ↦ ?_
        by_cases h0 : σ.arity i = 0
        · simp only [h0, ↓reduceDIte]
          have hpred : ComputableInPolyTime
              (fun v : P ↦ decide (v ≤
                H.struct.interp i (fun s ↦ (Nat.not_lt_zero s.1 (h0 ▸ s.2)).elim)))
              encP encBool := ComputableInPolyTime.of_finite _
          exact hpred.comp (computableInPolyTime_rawLookup default i.1 0 hp
            (ComputableInPolyTime.const []))
        · simp only [h0, ↓reduceDIte]; exact ComputableInPolyTime.const true
      · dsimp only [decRaw]
        congr 1
        refine listAll_congr rfl fun i _ ↦ ?_
        split_ifs with h0
        · have ht := rawLookup_toRaw (default : P) G i
            (fun s ↦ (Nat.not_lt_zero s.1 (h0 ▸ s.2)).elim)
          have hnil : tupleToList (fun s : Fin (σ.arity i) ↦
              ((Nat.not_lt_zero s.1 (h0 ▸ s.2)).elim : Fin G.numVerts)) = [] := by
            apply List.eq_nil_of_length_eq_zero; simp [h0]
          rw [hnil] at ht; rw [ht]
        · rfl
    · intro G
      simp only [Set.mem_ofPred, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_finRange, true_implies]
      constructor
      · rintro ⟨f⟩
        have hg0 : G.numVerts = 0 := by
          by_contra hne
          have v := f ⟨0, Nat.pos_of_ne_zero hne⟩
          exact Nat.not_lt_zero v.1 (hh0 ▸ v.2)
        refine ⟨hg0, fun i ↦ ?_⟩
        split_ifs with h0
        · simp only [decide_eq_true_eq]
          convert f.map_rel i (fun s ↦ (Nat.not_lt_zero s.1 (h0 ▸ s.2)).elim) with s
          exact (Nat.not_lt_zero s.1 (h0 ▸ s.2)).elim
        · rfl
      · rintro ⟨hg0, hall⟩
        refine ⟨⟨fun v ↦ (Nat.not_lt_zero v.1 (hg0 ▸ v.2)).elim, fun i t ↦ ?_⟩⟩
        by_cases h0 : σ.arity i = 0
        · have hi := hall i
          simp only [h0, ↓reduceDIte, decide_eq_true_eq] at hi
          convert hi with s s
          · exact (Nat.not_lt_zero s.1 (h0 ▸ s.2)).elim
          · exact (Nat.not_lt_zero s.1 (h0 ▸ s.2)).elim
        · have v := t ⟨0, Nat.pos_of_ne_zero h0⟩
          exact (Nat.not_lt_zero v.1 (hg0 ▸ v.2)).elim
  · -- Main case: `h = H.numVerts ≥ 1`; certificate encodes `f : Fin G.numVerts → Fin h` in `n * h`
    -- bits (length ≤ `h * |enc G|`).
    have hh : 0 < H.numVerts := Nat.pos_of_ne_zero hh0
    let p : Polynomial ℕ := Polynomial.C H.numVerts * Polynomial.X
    let evalH (i : Fin σ.numRels) (ys : List ℕ) : P :=
      H.struct.interp i fun s ↦
        let c := ys.getD s.1 0
        if hc : c < H.numVerts then ⟨c, hc⟩ else ⟨0, hh⟩
    let checkRaw (x : (ℕ × List (List P)) × List Bool) : Bool :=
      (List.finRange σ.numRels).all fun i ↦
        (allTuplesNat (σ.arity i) x.1.1).all fun xs ↦
          decide (rawLookup default i.1 (σ.arity i) x.1 xs ≤
            evalH i (xs.map (certColor H.numVerts x.2)))
    let V (x : FinRelStruct σ P × List Bool) : Bool := checkRaw (toRaw x.1, x.2)
    have hV : ComputableInPolyTime V
        (encPair (encFinRelStruct σ encP) encBits) encBool := by
      suffices hraw : ComputableInPolyTime checkRaw
          (encPair (encRaw encP) encBits) encBool by
        have hconv : ComputableInPolyTime
            (fun x : FinRelStruct σ P × List Bool ↦ (toRaw x.1, x.2))
            (encPair (encFinRelStruct σ encP) encBits) (encPair (encRaw encP) encBits) :=
          ComputableInPolyTime.of_eq fun _ ↦ rfl
        exact hraw.comp hconv
      have hx := ComputableInPolyTime.id' (encIn := encPair (encRaw encP) encBits)
      refine ComputableInPolyTime.allConst (List.finRange σ.numRels) fun i _ ↦ ?_
      have htup := computableInPolyTime_allTuplesNat hx.fst'.fst' (σ.arity i)
      refine ComputableInPolyTime.allWithInput htup ?_
      let InT := ((ℕ × List (List P)) × List Bool) × List ℕ
      let encInT : InT ↪ List Bool :=
        encPair (encPair (encRaw encP) encBits) (encList encUnary)
      have hz := ComputableInPolyTime.id' (encIn := encInT)
      have hlhs : ComputableInPolyTime (fun z : InT ↦
          rawLookup default i.1 (σ.arity i) z.1.1 z.2) encInT encP :=
        computableInPolyTime_rawLookup default i.1 (σ.arity i) hz.fst'.fst' hz.snd'
      have hcolor : ∀ {γ : Type} {encG : γ ↪ List Bool} {w : γ → List Bool} {u : γ → ℕ},
          ComputableInPolyTime w encG encBits →
          ComputableInPolyTime u encG encUnary →
          ComputableInPolyTime (fun a ↦ certColor H.numVerts (w a) (u a)) encG encUnary := by
        intro γ encG w u hw hu
        have hfilt : ComputableInPolyTime
            (fun a ↦ (List.range H.numVerts).filter fun c ↦
              (w a).getD (u a * H.numVerts + c) false)
            encG (encList encUnary) := by
          refine ComputableInPolyTime.filterWithInput
            (ComputableInPolyTime.const (List.range H.numVerts)) ?_
          have hc := ComputableInPolyTime.id' (encIn := encPair encG encUnary)
          have hpos : ComputableInPolyTime
              (fun q : γ × ℕ ↦ u q.1 * H.numVerts + q.2)
              (encPair encG encUnary) encUnary :=
            ComputableInPolyTime.unary_add.comp
              ((ComputableInPolyTime.unary_mul.comp
                ((hu.comp hc.fst').prod (ComputableInPolyTime.const H.numVerts))).prod hc.snd')
          exact ComputableInPolyTime.bitsGetDWithInput (hw.comp hc.fst') hpos false
        exact (ComputableInPolyTime.headD 0).comp hfilt
      -- Since `evalH i` depends only on the first `σ.arity i` colors `< H.numVerts`, compute
      -- `evalH i (z.2.map (certColor H.numVerts z.1.2))` by finite dispatch on `s : Fin k`.
      have hrhs : ComputableInPolyTime
          (fun z : InT ↦ evalH i (z.2.map (certColor H.numVerts z.1.2))) encInT encP := by
        have hys : ComputableInPolyTime
            (fun z : InT ↦ z.2.map (certColor H.numVerts z.1.2)) encInT (encList encUnary) := by
          refine ComputableInPolyTime.mapWithInput hz.snd' ?_
          have hq := ComputableInPolyTime.id' (encIn := encPair encInT encUnary)
          exact hcolor hq.fst'.fst'.snd' hq.snd'
        -- Enumerate all tuples `tH : Fin (σ.arity i) → Fin H.numVerts` (fixed finite list!).
        let tblH : List (Fin (σ.arity i) → Fin H.numVerts) := allTuples (σ.arity i) H.numVerts
        let findVal (ys : List ℕ) : P :=
          ((tblH.filter fun tH ↦
            (List.finRange (σ.arity i)).all fun s ↦
              (let c := ys.getD s.1 0; if c < H.numVerts then c else 0) == (tH s).1).map
            (H.struct.interp i)).headD default
        have hfind_eq : ∀ ys : List ℕ, findVal ys = evalH i ys := by
          intro ys
          let tTarget : Fin (σ.arity i) → Fin H.numVerts := fun s ↦
            let c := ys.getD s.1 0
            if hc : c < H.numVerts then ⟨c, hc⟩ else ⟨0, hh⟩
          have hpred : ∀ tH : Fin (σ.arity i) → Fin H.numVerts,
              ((List.finRange (σ.arity i)).all fun s ↦
                (let c := ys.getD s.1 0; if c < H.numVerts then c else 0) == (tH s).1) = true ↔
              tH = tTarget := by
            intro tH
            simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
            refine ⟨fun hall ↦ funext fun s ↦ Fin.ext ?_, fun heq s ↦ ?_⟩
            · have hs := hall s
              dsimp only [tTarget]
              by_cases hc : ys.getD s.1 0 < H.numVerts <;>
                · simp only [hc, ↓reduceIte, ↓reduceDIte] at hs ⊢; exact hs.symm
            · subst heq; dsimp only [tTarget]
              by_cases hc : ys.getD s.1 0 < H.numVerts <;>
                simp only [hc, ↓reduceIte, ↓reduceDIte]
          have hmem : tTarget ∈ tblH.filter (fun tH ↦
              (List.finRange (σ.arity i)).all fun s ↦
                (let c := ys.getD s.1 0; if c < H.numVerts then c else 0) == (tH s).1) :=
            List.mem_filter.mpr ⟨mem_allTuples _ _ _, (hpred tTarget).mpr rfl⟩
          cases hfl : tblH.filter (fun tH ↦
              (List.finRange (σ.arity i)).all fun s ↦
                (let c := ys.getD s.1 0; if c < H.numVerts then c else 0) == (tH s).1) with
          | nil => rw [hfl] at hmem; cases hmem
          | cons a as =>
            have hma : a ∈ tblH.filter (fun tH ↦
                (List.finRange (σ.arity i)).all fun s ↦
                  (let c := ys.getD s.1 0; if c < H.numVerts then c else 0) == (tH s).1) := by
              rw [hfl]; exact List.mem_cons_self
            have ha : a = tTarget := (hpred a).mp (List.mem_filter.mp hma).2
            dsimp only [findVal]
            rw [hfl, List.map_cons, List.headD_cons, ha]
        have hfind_pt : ComputableInPolyTime (fun z : InT ↦ findVal (z.2.map
            (certColor H.numVerts z.1.2))) encInT encP := by
          have hmlist : ComputableInPolyTime
              (fun z : InT ↦
                (tblH.filter fun tH ↦
                  (List.finRange (σ.arity i)).all fun s ↦
                    (let c := (z.2.map (certColor H.numVerts z.1.2)).getD s.1 0
                     if c < H.numVerts then c else 0) == (tH s).1).map
                  (H.struct.interp i))
              encInT (encList encP) := by
            refine ComputableInPolyTime.mapFilterConst tblH (fun tH _ ↦ ?_)
              (fun tH _ ↦ ComputableInPolyTime.const (H.struct.interp i tH))
            refine ComputableInPolyTime.allConst (List.finRange (σ.arity i)) fun s _ ↦ ?_
            have hc_get := ComputableInPolyTime.listGetDWithInput hys
              (ComputableInPolyTime.const s.1) 0
            have hclamp : ComputableInPolyTime
                (fun z : InT ↦
                  let c := (z.2.map (certColor H.numVerts z.1.2)).getD s.1 0
                  if c < H.numVerts then c else 0) encInT encUnary :=
              (ComputableInPolyTime.ite
                (ComputableInPolyTime.unary_lt' hc_get (ComputableInPolyTime.const H.numVerts))
                hc_get (ComputableInPolyTime.const 0)).of_enc_eq fun _ ↦ by simp
            exact ComputableInPolyTime.unary_beq hclamp (ComputableInPolyTime.const (tH s).1)
          exact (ComputableInPolyTime.headD default).comp hmlist
        exact hfind_pt.of_enc_eq fun z ↦ by rw [hfind_eq]
      have hcmp : ComputableInPolyTime (fun q : P × P ↦ decide (q.1 ≤ q.2))
          (encPair encP encP) encBool := ComputableInPolyTime.of_finite _
      exact hcmp.comp (hlhs.prod hrhs)
    refine ⟨p, V, hV, IsVerifier.of_padding (fun G w _ hVw ↦ ?_) (fun G ⟨f⟩ ↦ ?_)⟩
    · simp only [V, checkRaw, List.all_eq_true, List.mem_finRange, true_implies,
        decide_eq_true_eq] at hVw
      refine ⟨⟨fun u ↦ ⟨certColor H.numVerts w u.1, certColor_lt hh w u.1⟩, fun i t ↦ ?_⟩⟩
      have hmem : tupleToList t ∈ allTuplesNat (σ.arity i) G.numVerts := by
        rw [allTuplesNat_eq_map]
        exact List.mem_map_of_mem (mem_allTuples _ _ t)
      have hstep := hVw i (tupleToList t) hmem
      have hrl := rawLookup_toRaw (default : P) G i t
      rw [hrl] at hstep
      convert hstep using 2
      ext s
      have hs : s.1 < σ.arity i := s.2
      have hget : ((tupleToList t).map (certColor H.numVerts w)).getD s.1 0 =
          certColor H.numVerts w (t s).1 := by
        simp [tupleToList, List.getD_eq_getElem?_getD, hs]
      have hlt : certColor H.numVerts w (t s).1 < H.numVerts := certColor_lt hh w (t s).1
      dsimp only [evalH, Function.comp]
      simp only [hget, hlt, ↓reduceDIte]
    · let u : List Bool := (List.finRange G.numVerts).flatMap fun v ↦
        (List.range H.numVerts).map fun c ↦ decide (c = (f v).1)
      have hulen : u.length ≤ p.eval (encFinRelStruct σ encP G).length := by
        have hu_eq : u.length = H.numVerts * G.numVerts := by
          simp [u, mul_comm]
        have hn_le : G.numVerts ≤ (encFinRelStruct σ encP G).length :=
          numVerts_le_length_encFinRelStruct σ encP G
        simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hu_eq]
        exact Nat.mul_le_mul_left H.numVerts hn_le
      refine ⟨u, hulen, fun k ↦ ?_⟩
      simp only [V, checkRaw, List.all_eq_true, List.mem_finRange, true_implies,
        decide_eq_true_eq]
      intro i xs hxs
      rw [toRaw_fst, allTuplesNat_eq_map] at hxs
      rcases List.mem_map.mp hxs with ⟨t, _, rfl⟩
      rw [rawLookup_toRaw]
      have hev : evalH i ((tupleToList t).map (certColor H.numVerts
          (u ++ List.replicate k false))) = H.struct.interp i (f ∘ t) := by
        dsimp [evalH]
        congr 1; ext s
        have hs : s.1 < σ.arity i := s.2
        have hget : ((tupleToList t).map (certColor H.numVerts
            (u ++ List.replicate k false))).getD s.1 0 = (f (t s)).1 := by
          simp only [tupleToList, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_ofFn, hs, ↓reduceDIte, Option.map_some, Option.getD_some]
          exact certColor_encode f k (t s)
        simp only [hget, (f (t s)).2, ↓reduceDIte]; rfl
      rw [hev]
      exact f.map_rel i t

/-- Every problem `MP_⋆^σ(H)` belongs to `NP`. -/
theorem mpStar_mem_NP (σ : FinSignature) (H : FinRelStruct σ PosetStar) :
    MPStar σ H ∈ NP (encStar σ) :=
  let : Inhabited PosetStar := ⟨.zero⟩
  homProblem_mem_NP encPosetStar H

/-- Every problem `MP_∅^σ(H)` belongs to `NP`. -/
theorem mpEmpty_mem_NP (σ : FinSignature) (H : FinRelStruct σ PosetEmpty) :
    MPEmpty σ H ∈ NP (encEmpty σ) :=
  let : Inhabited PosetEmpty := ⟨.empty⟩
  homProblem_mem_NP encPosetEmpty H

/-- Every problem `CSP^σ(H)` belongs to `NP`. -/
theorem csp_mem_NP (σ : FinSignature) (H : FinRelStruct σ Bool) :
    CSP σ H ∈ NP (encBoolStruct σ) :=
  homProblem_mem_NP encBool H

/-- `MP^σ(H)` reduces in polynomial time to `MP_⋆^σ(H)` via `lift01ToStar`
(`mpartition_arxiv.tex:347,395`). -/
theorem polyTimeReducible_mp_mpStar (σ : FinSignature) (H : FinRelStruct σ PosetStar) :
    PolyTimeReducible (enc01 σ) (encStar σ) (MP σ H) (MPStar σ H) :=
  ⟨lift01ToStar, computableInPolyTime_mapVal σ encPoset01 encPosetStar poset01EmbedStar,
    fun _ ↦ .rfl⟩

/-- Every problem `MP^σ(H)` belongs to `NP`. -/
theorem mp_mem_NP (σ : FinSignature) (H : FinRelStruct σ PosetStar) :
    MP σ H ∈ NP (enc01 σ) :=
  (polyTimeReducible_mp_mpStar σ H).mem_NP (mpStar_mem_NP σ H)

/-- **Observation 2.6 (`mpartition_arxiv.tex:209`, Feder--Hell 2007 matrix partitions)**: given an
`n × n` matrix `M` over `{0, 1, ⋆}`, a finite `01`-graph `G` admits an **`M`-partition** if there
exists `m : Fin G.numVerts → Fin n` such that `E^G(x, y) ⪯_⋆ M (m x) (m y)` for all distinct
vertices `x ≠ y`. -/
@[expose] def AdmitsMatrixPartition {n : ℕ} (M : Matrix (Fin n) (Fin n) PosetStar)
    (G : FinRelStruct FinSignature.dirGraphSig Poset01) : Prop :=
  ∃ m : Fin G.numVerts → Fin n, ∀ x y : Fin G.numVerts, x ≠ y →
    poset01EmbedStar (G.struct.interp 0 ![x, y]) ≤ M (m x) (m y)

/-- The `⋆`-graph on `Fin n` associated to an `n × n` matrix `M` over `PosetStar`. -/
@[expose] def ofStarMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) PosetStar) :
    FinRelStruct FinSignature.dirGraphSig PosetStar where
  numVerts := n
  struct := { interp := fun _ t ↦ M (t 0) (t 1) }

/-- **Observation 2.6 & Remark 2.7 (`mpartition_arxiv.tex:209-215`)**: on loopless `01`-graphs
(`E^G(x, x) = 0`), membership in `MP(ofStarMatrix M)` agrees with Feder--Hell `M`-partitionability
whenever every diagonal entry of `M` belongs to `{0, ⋆}` (and unconditionally `G ∈ MP(ofStarMatrix
M)
→ AdmitsMatrixPartition M G` for every `G`). -/
theorem obs_matrixPartition_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) PosetStar)
    (G : FinRelStruct FinSignature.dirGraphSig Poset01) :
    (G ∈ MPGraph (ofStarMatrix M) → AdmitsMatrixPartition M G) ∧
    ((∀ x, G.struct.interp 0 ![x, x] = .zero) → (∀ a, (.zero : PosetStar) ≤ M a a) →
      (G ∈ MPGraph (ofStarMatrix M) ↔ AdmitsMatrixPartition M G)) := by
  have hfwd : G ∈ MPGraph (ofStarMatrix M) → AdmitsMatrixPartition M G := by
    rintro ⟨f⟩
    exact ⟨f, fun x y _ ↦ f.map_rel 0 ![x, y]⟩
  refine ⟨hfwd, fun hloop hdiag ↦ ⟨hfwd, ?_⟩⟩
  rintro ⟨m, hm⟩
  refine ⟨⟨m, fun r t ↦ ?_⟩⟩
  obtain rfl : r = 0 := Fin.eq_zero r
  have ht : t = ![t 0, t 1] := by ext s; fin_cases s <;> rfl
  change poset01EmbedStar (G.struct.interp 0 t) ≤ M (m (t 0)) (m (t 1))
  by_cases hxy : t 0 = t 1
  · have hl : G.struct.interp 0 t = .zero := by rw [ht, hxy]; exact hloop (t 1)
    rw [hl, hxy]; exact hdiag (m (t 1))
  · rw [ht]; exact hm (t 0) (t 1) hxy

/-- Polynomial-time equivalent decision problems share `NP`-completeness. -/
theorem polyTimeEquiv_npComplete_iff {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (h : PolyTimeEquiv encA encB A B) :
    NPComplete encA A ↔ NPComplete encB B :=
  ⟨fun ⟨hNP, hH⟩ ↦ ⟨h.2.mem_NP hNP, hH.trans h.1⟩,
   fun ⟨hNP, hH⟩ ↦ ⟨h.1.mem_NP hNP, hH.trans h.2⟩⟩

/-- Polynomial-time embedding of one parameterized family of decision problems into another: a
polynomial-time target translation `φ` sending every target `H` satisfying `dom₁ H` to a target
`φ H` satisfying `dom₂ (φ H)` with `Prob₁ H ≡_P Prob₂ (φ H)` (`mpartition_arxiv.tex:224`). -/
@[expose] def FamilyPolyTimeEmbeds {T₁ I₁ T₂ I₂ : Type}
    (encT₁ : T₁ ↪ List Bool) (encI₁ : I₁ ↪ List Bool) (Prob₁ : T₁ → Set I₁) (dom₁ : T₁ → Prop)
    (encT₂ : T₂ ↪ List Bool) (encI₂ : I₂ ↪ List Bool) (Prob₂ : T₂ → Set I₂) (dom₂ : T₂ → Prop) :
    Prop :=
  ∃ φ : T₁ → T₂, ComputableInPolyTime φ encT₁ encT₂ ∧
    ∀ H : T₁, dom₁ H → dom₂ (φ H) ∧ PolyTimeEquiv encI₁ encI₂ (Prob₁ H) (Prob₂ (φ H))

/-- Polynomial-time equivalence of two parameterized families of decision problems
(`mpartition_arxiv.tex:224-226`): mutual polynomial-time target translations witnessing
problem-level polynomial-time equivalence in both directions. -/
@[expose] def FamilyPolyTimeEquiv {T₁ I₁ T₂ I₂ : Type}
    (encT₁ : T₁ ↪ List Bool) (encI₁ : I₁ ↪ List Bool) (Prob₁ : T₁ → Set I₁)
    (encT₂ : T₂ ↪ List Bool) (encI₂ : I₂ ↪ List Bool) (Prob₂ : T₂ → Set I₂) : Prop :=
  FamilyPolyTimeEmbeds encT₁ encI₁ Prob₁ (fun _ ↦ True) encT₂ encI₂ Prob₂ (fun _ ↦ True) ∧
  FamilyPolyTimeEmbeds encT₂ encI₂ Prob₂ (fun _ ↦ True) encT₁ encI₁ Prob₁ (fun _ ↦ True)

/-- A parameterized family of decision problems satisfies the `P` versus `NP`-complete **dichotomy**
on domain `dom` if every problem `Prob H` (`dom H`) is either in `P` or `NP`-complete. -/
@[expose] def HasPNPDichotomy {T I : Type} (encI : I ↪ List Bool) (Prob : T → Set I)
    (dom : T → Prop := fun _ ↦ True) : Prop :=
  ∀ H : T, dom H → Prob H ∈ P encI ∨ NPComplete encI (Prob H)

/-- A family polynomial-time embedding pulls back `P`/`NP`-complete dichotomy results
(`mpartition_arxiv.tex:221`). -/
theorem FamilyPolyTimeEmbeds.hasPNPDichotomy {T₁ I₁ T₂ I₂ : Type}
    {encT₁ : T₁ ↪ List Bool} {encI₁ : I₁ ↪ List Bool} {Prob₁ : T₁ → Set I₁} {dom₁ : T₁ → Prop}
    {encT₂ : T₂ ↪ List Bool} {encI₂ : I₂ ↪ List Bool} {Prob₂ : T₂ → Set I₂} {dom₂ : T₂ → Prop}
    (hemb : FamilyPolyTimeEmbeds encT₁ encI₁ Prob₁ dom₁ encT₂ encI₂ Prob₂ dom₂)
    (hdich : HasPNPDichotomy encI₂ Prob₂ dom₂) :
    HasPNPDichotomy encI₁ Prob₁ dom₁ := by
  obtain ⟨φ, _, hφ⟩ := hemb
  intro H hH
  obtain ⟨hdom₂, heq⟩ := hφ H hH
  exact (hdich (φ H) hdom₂).imp heq.mem_P_iff.mpr (polyTimeEquiv_npComplete_iff heq).mpr

/-- Polynomial-time equivalent families have equivalent `P`/`NP`-complete dichotomies. -/
theorem FamilyPolyTimeEquiv.hasPNPDichotomy_iff {T₁ I₁ T₂ I₂ : Type}
    {encT₁ : T₁ ↪ List Bool} {encI₁ : I₁ ↪ List Bool} {Prob₁ : T₁ → Set I₁}
    {encT₂ : T₂ ↪ List Bool} {encI₂ : I₂ ↪ List Bool} {Prob₂ : T₂ → Set I₂}
    (heq : FamilyPolyTimeEquiv encT₁ encI₁ Prob₁ encT₂ encI₂ Prob₂) :
    HasPNPDichotomy encI₁ Prob₁ ↔ HasPNPDichotomy encI₂ Prob₂ :=
  ⟨heq.2.hasPNPDichotomy, heq.1.hasPNPDichotomy⟩

/-- **Observation 2.8 (`obs:trivial`, `mpartition_arxiv.tex:228`)**: standing non-triviality
condition on a target structure `H` over `P` with top element `⋆` (`⊤`): there is no vertex
`x ∈ H` such that `R(x, ..., x) = ⋆` for every `R ∈ σ`. -/
@[expose] def HasUniversalStarVertex {σ : FinSignature} {P : Type*} [Top P]
    (H : FinRelStruct σ P) : Prop :=
  ∃ x : Fin H.numVerts, ∀ i : Fin σ.numRels, H.struct.interp i (fun _ ↦ x) = ⊤

/-- Standing non-triviality predicate of Observation 2.8 (`obs:trivial`,
`mpartition_arxiv.tex:228`).
-/
@[expose] def IsNontrivialTarget {σ : FinSignature} {P : Type*} [Top P]
    (H : FinRelStruct σ P) : Prop :=
  ¬ HasUniversalStarVertex H

/-- The 1-vertex all-`⋆` structure over signature `σ`. -/
@[expose] def allStarOne (σ : FinSignature) (P : Type*) [Top P] : FinRelStruct σ P where
  numVerts := 1
  struct := { interp := fun _ _ ↦ ⊤ }

theorem not_isNontrivialTarget_iff {σ : FinSignature} {P : Type*} [Top P]
    (H : FinRelStruct σ P) : ¬ IsNontrivialTarget H ↔ HasUniversalStarVertex H := not_not

/-- **Observation 2.8 (`obs:trivial`, `mpartition_arxiv.tex:228-231`)**: if `H` has a vertex `x`
with `R(x, ..., x) = ⋆` for all `R ∈ σ`, then `MP^σ(H)`, `MP_⋆^σ(H)`, and `MP_∅^σ(H)` are equal to
the entire class `Set.univ` (hence trivially in `P`); conversely, `IsNontrivialTarget H` holds iff
`allStarOne σ ∉ MP_⋆^σ(H)` (resp. `MP_∅^σ(H)`). -/
theorem obs_trivial_star {σ : FinSignature} (H : FinRelStruct σ PosetStar) :
    (HasUniversalStarVertex H → MP σ H = Set.univ ∧ MPStar σ H = Set.univ) ∧
    (IsNontrivialTarget H ↔ allStarOne σ PosetStar ∉ MPStar σ H) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨?_, ?_⟩, ⟨fun hnt ⟨f⟩ ↦ ?_, fun hno ⟨x, hx⟩ ↦ ?_⟩⟩
  · ext G
    simp only [MP, Set.mem_ofPred, Set.mem_univ, iff_true]
    exact ⟨⟨fun _ ↦ x, fun i _ ↦ by
      change _ ≤ H.struct.interp i (fun _ ↦ x); rw [hx i]; exact le_top⟩⟩
  · ext G
    simp only [MPStar, Set.mem_ofPred, Set.mem_univ, iff_true]
    exact ⟨⟨fun _ ↦ x, fun i _ ↦ by
      change _ ≤ H.struct.interp i (fun _ ↦ x); rw [hx i]; exact le_top⟩⟩
  · refine hnt ⟨f ⟨0, Nat.zero_lt_one⟩, fun i ↦ top_unique ?_⟩
    simpa [allStarOne, Function.comp_def] using f.map_rel i (fun _ ↦ ⟨0, Nat.zero_lt_one⟩)
  · exact hno ⟨⟨fun _ ↦ x, fun i _ ↦ by
      change _ ≤ H.struct.interp i (fun _ ↦ x); rw [hx i]; exact le_top⟩⟩

/-- Observation 2.8 (`obs:trivial`, `mpartition_arxiv.tex:228-231`) for `(∅, σ)`-structures. -/
theorem obs_trivial_empty {σ : FinSignature} (H : FinRelStruct σ PosetEmpty) :
    (HasUniversalStarVertex H → MPEmpty σ H = Set.univ) ∧
    (IsNontrivialTarget H ↔ allStarOne σ PosetEmpty ∉ MPEmpty σ H) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, ⟨fun hnt ⟨f⟩ ↦ ?_, fun hno ⟨x, hx⟩ ↦ ?_⟩⟩
  · ext G
    simp only [MPEmpty, Set.mem_ofPred, Set.mem_univ, iff_true]
    exact ⟨⟨fun _ ↦ x, fun i _ ↦ by
      change _ ≤ H.struct.interp i (fun _ ↦ x); rw [hx i]; exact le_top⟩⟩
  · refine hnt ⟨f ⟨0, Nat.zero_lt_one⟩, fun i ↦ top_unique ?_⟩
    simpa [allStarOne, Function.comp_def] using f.map_rel i (fun _ ↦ ⟨0, Nat.zero_lt_one⟩)
  · exact hno ⟨⟨fun _ ↦ x, fun i _ ↦ by
      change _ ≤ H.struct.interp i (fun _ ↦ x); rw [hx i]; exact le_top⟩⟩

end Papers.arxiv_2107_13809

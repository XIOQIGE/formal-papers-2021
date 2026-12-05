module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Neal Broodryk, "Characterization of
   coextensive varieties of universal algebras II", arXiv:2104.12188,
   https://arxiv.org/abs/2104.12188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12188.Defs
public import Papers.arxiv_2104_12188.CoextensiveCategory
public import Papers.arxiv_2104_12188.DiagonalisingTerms
public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Bounded Lattices, Diagonalising Terms, Non-Coextensivity, and Distributive Lattices

Formalization of Section 3 (`coextensive.tex:588–623`) of D. N. Broodryk, *Characterization of
coextensive varieties of universal algebras II* (`arXiv:2104.12188`, `v1`): the equational variety
`Lat` of bounded lattices, its diagonalising term, non-coextensivity of `Lat` via `M₃`, and
coextensivity of bounded distributive lattices (`DLat`) via their full product-preserving embedding
into commutative semirings (`CSemiRing`).

## Main declarations

* `Papers.arxiv_2104_12188.LatticeFunc`, `Papers.arxiv_2104_12188.latticeLanguage`,
  `Papers.arxiv_2104_12188.LatticeAxiom`, `Papers.arxiv_2104_12188.latticeVariety`,
  `Papers.arxiv_2104_12188.latticeModels_sup_idem`,
  `Papers.arxiv_2104_12188.latticeModels_inf_idem`,
  `Papers.arxiv_2104_12188.latticeModels_sup_top`,
  `Papers.arxiv_2104_12188.latticeModels_inf_bot`: 8-identity bounded lattice variety and derived
  idempotency and bound-absorption laws.
* `Papers.arxiv_2104_12188.latticeStructureOfBoundedLattice`,
  `Papers.arxiv_2104_12188.ofBoundedLattice`,
  `Papers.arxiv_2104_12188.latticeOfModelsLatticeVariety`,
  `Papers.arxiv_2104_12188.boundedOrderOfModelsLatticeVariety`,
  `Papers.arxiv_2104_12188.models_latticeVariety_iff`: bidirectional `[Lattice M]`
  `[BoundedOrder M]` bridge.
* `Papers.arxiv_2104_12188.latticeDiagonalisingTerm`,
  `Papers.arxiv_2104_12188.satisfiesDiagonalisingTerm_latticeVariety`,
  `Papers.arxiv_2104_12188.hasDiagonalisingTerm_latticeVariety`,
  `Papers.arxiv_2104_12188.latticeLiteralSwappedTerm`,
  `Papers.arxiv_2104_12188.latticeDiagonalisingTerm_literal_erratum_counterexample`: diagonalising
  term for `Lat` and `Bool` counterexample to the unswapped constant tuple.
* `Papers.arxiv_2104_12188.not_isCoextensive_latticeVariety`,
  `Papers.arxiv_2104_12188.distribLatticeVariety`,
  `Papers.arxiv_2104_12188.distribLatticeToCommSemiringFunctor`,
  `Papers.arxiv_2104_12188.isCoextensive_distribLatticeVariety`: non-coextensivity of `Lat` and
  coextensivity of `DLat`.

## Source correspondence

* `coextensive.tex` (`arXiv:2104.12188`, `v1`): Definition 3.1
  (``, `coextensive.tex:597–610`), Proposition 3.2 (``,
  `coextensive.tex:613–620`), and Section 3 (`coextensive.tex:622`).

## Formalization Notes

* Statement of Proposition 3.2 (`coextensive.tex:613`): prints `e₁' = 1, e₂' = 0` instead of
  `e₁' = 0, e₂' = 1` as used in its proof (`coextensive.tex:618`); refuted on `Bool` by
  `latticeDiagonalisingTerm_literal_erratum_counterexample`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2104_12188

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

/-! ### Bounded Lattice Signature, Equational Presentation, and Mathlib Bridge -/

section BoundedLatticeVariety

universe w

/-- Function symbols for the algebraic language of bounded lattices (`0`, `1`, `∨`, `∧`). -/
inductive LatticeFunc : ℕ → Type
  /-- Nullary bottom constant symbol `0`. -/ | zero : LatticeFunc 0
  /-- Nullary top constant symbol `1`. -/ | one : LatticeFunc 0
  /-- Binary join operation symbol `∨`. -/ | sup : LatticeFunc 2
  /-- Binary meet operation symbol `∧`. -/ | inf : LatticeFunc 2

/-- Algebraic first-order language of bounded lattices with constants `0, 1` and binary `∨, ∧`. -/
abbrev latticeLanguage : Language.{0, 0} := ⟨LatticeFunc, fun _ ↦ PEmpty⟩

theorem latticeLanguage_def : latticeLanguage = ⟨LatticeFunc, fun _ ↦ PEmpty⟩ := rfl

/-- `latticeLanguage` is an algebraic language (empty relation signature). -/
instance instIsAlgebraicLatticeLanguage : latticeLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Closed bottom constant term `0` in `latticeLanguage.Term α`. -/
def latticeBotTerm {α : Type*} : latticeLanguage.Term α :=
  Term.func (L := latticeLanguage) LatticeFunc.zero Fin.elim0

theorem latticeBotTerm_def {α : Type*} :
    (latticeBotTerm : latticeLanguage.Term α) =
      Term.func (L := latticeLanguage) LatticeFunc.zero Fin.elim0 := by rfl

/-- Closed top constant term `1` in `latticeLanguage.Term α`. -/
def latticeTopTerm {α : Type*} : latticeLanguage.Term α :=
  Term.func (L := latticeLanguage) LatticeFunc.one Fin.elim0

theorem latticeTopTerm_def {α : Type*} :
    (latticeTopTerm : latticeLanguage.Term α) =
      Term.func (L := latticeLanguage) LatticeFunc.one Fin.elim0 := by rfl

/-- Binary join term `a ∨ b` in `latticeLanguage.Term α`. -/
def latticeSupTerm {α : Type*} (a b : latticeLanguage.Term α) : latticeLanguage.Term α :=
  Term.func (L := latticeLanguage) LatticeFunc.sup ![a, b]

theorem latticeSupTerm_def {α : Type*} (a b : latticeLanguage.Term α) :
    latticeSupTerm a b = Term.func (L := latticeLanguage) LatticeFunc.sup ![a, b] := by rfl

/-- Binary meet term `a ∧ b` in `latticeLanguage.Term α`. -/
def latticeInfTerm {α : Type*} (a b : latticeLanguage.Term α) : latticeLanguage.Term α :=
  Term.func (L := latticeLanguage) LatticeFunc.inf ![a, b]

theorem latticeInfTerm_def {α : Type*} (a b : latticeLanguage.Term α) :
    latticeInfTerm a b = Term.func (L := latticeLanguage) LatticeFunc.inf ![a, b] := by rfl

@[simp, grind =]
theorem realize_latticeBotTerm {M : Type*} [latticeLanguage.Structure M] {α : Type*} (v : α → M) :
    (latticeBotTerm : latticeLanguage.Term α).realize v =
      Structure.funMap (L := latticeLanguage) LatticeFunc.zero Fin.elim0 :=
  congrArg (Structure.funMap (L := latticeLanguage) LatticeFunc.zero) (Subsingleton.elim _ _)

@[simp, grind =]
theorem realize_latticeTopTerm {M : Type*} [latticeLanguage.Structure M] {α : Type*} (v : α → M) :
    (latticeTopTerm : latticeLanguage.Term α).realize v =
      Structure.funMap (L := latticeLanguage) LatticeFunc.one Fin.elim0 :=
  congrArg (Structure.funMap (L := latticeLanguage) LatticeFunc.one) (Subsingleton.elim _ _)

@[simp, grind =]
theorem realize_latticeSupTerm {M : Type*} [latticeLanguage.Structure M]
    {α : Type*} (a b : latticeLanguage.Term α) (v : α → M) :
    (latticeSupTerm a b).realize v =
      Structure.funMap (L := latticeLanguage) LatticeFunc.sup ![a.realize v, b.realize v] := by
  change Structure.funMap (L := latticeLanguage) LatticeFunc.sup
    (fun j : Fin 2 ↦ (![a, b] j).realize v) = _
  congr 1; funext j; fin_cases j <;> rfl

@[simp, grind =]
theorem realize_latticeInfTerm {M : Type*} [latticeLanguage.Structure M]
    {α : Type*} (a b : latticeLanguage.Term α) (v : α → M) :
    (latticeInfTerm a b).realize v =
      Structure.funMap (L := latticeLanguage) LatticeFunc.inf ![a.realize v, b.realize v] := by
  change Structure.funMap (L := latticeLanguage) LatticeFunc.inf
    (fun j : Fin 2 ↦ (![a, b] j).realize v) = _
  congr 1; funext j; fin_cases j <;> rfl

/-- Enumeration of the 8 defining equational identities of bounded lattices: commutativity and
associativity of `∨` and `∧`, the two absorption laws, `a ∨ 0 = a`, and `a ∧ 1 = a`. -/
inductive LatticeAxiom : Type
  /-- Commutativity of join `a ∨ b ≈ b ∨ a`. -/ | supComm
  /-- Associativity of join `(a ∨ b) ∨ c ≈ a ∨ (b ∨ c)`. -/ | supAssoc
  /-- Commutativity of meet `a ∧ b ≈ b ∧ a`. -/ | infComm
  /-- Associativity of meet `(a ∧ b) ∧ c ≈ a ∧ (b ∧ c)`. -/ | infAssoc
  /-- Join-meet absorption `a ∨ (a ∧ b) ≈ a`. -/ | supInfSelf
  /-- Meet-join absorption `a ∧ (a ∨ b) ≈ a`. -/ | infSupSelf
  /-- Join identity with bottom `a ∨ 0 ≈ a`. -/ | supBot
  /-- Meet identity with top `a ∧ 1 ≈ a`. -/ | infTop

/-- Finitary `latticeLanguage` equation corresponding to each `LatticeAxiom`. -/
def LatticeAxiom.toFinEquation : LatticeAxiom → latticeLanguage.FinEquation
  | .supComm => ⟨2, latticeSupTerm (.var 0) (.var 1), latticeSupTerm (.var 1) (.var 0)⟩
  | .supAssoc => ⟨3, latticeSupTerm (latticeSupTerm (.var 0) (.var 1)) (.var 2),
      latticeSupTerm (.var 0) (latticeSupTerm (.var 1) (.var 2))⟩
  | .infComm => ⟨2, latticeInfTerm (.var 0) (.var 1), latticeInfTerm (.var 1) (.var 0)⟩
  | .infAssoc => ⟨3, latticeInfTerm (latticeInfTerm (.var 0) (.var 1)) (.var 2),
      latticeInfTerm (.var 0) (latticeInfTerm (.var 1) (.var 2))⟩
  | .supInfSelf => ⟨2, latticeSupTerm (.var 0) (latticeInfTerm (.var 0) (.var 1)), .var 0⟩
  | .infSupSelf => ⟨2, latticeInfTerm (.var 0) (latticeSupTerm (.var 0) (.var 1)), .var 0⟩
  | .supBot => ⟨1, latticeSupTerm (.var 0) latticeBotTerm, .var 0⟩
  | .infTop => ⟨1, latticeInfTerm (.var 0) latticeTopTerm, .var 0⟩

/-- The equational variety `Lat` of bounded lattices defined by the 8 `LatticeAxiom` equations. -/
def latticeVariety : latticeLanguage.Variety := ⟨Set.range LatticeAxiom.toFinEquation⟩

theorem latticeVariety_def : latticeVariety = ⟨Set.range LatticeAxiom.toFinEquation⟩ := by rfl

private abbrev latBot {M : Type*} [latticeLanguage.Structure M] : M :=
  Structure.funMap (L := latticeLanguage) LatticeFunc.zero Fin.elim0
private abbrev latTop {M : Type*} [latticeLanguage.Structure M] : M :=
  Structure.funMap (L := latticeLanguage) LatticeFunc.one Fin.elim0
private abbrev latSup {M : Type*} [latticeLanguage.Structure M] (a b : M) : M :=
  Structure.funMap (L := latticeLanguage) LatticeFunc.sup ![a, b]
private abbrev latInf {M : Type*} [latticeLanguage.Structure M] (a b : M) : M :=
  Structure.funMap (L := latticeLanguage) LatticeFunc.inf ![a, b]

private theorem latticeModels_sup_comm {M : Type*} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a b : M) : latSup a b = latSup b a := by
  simpa [LatticeAxiom.toFinEquation] using satisfiesEquation_iff.mp (hM _ ⟨.supComm, rfl⟩) ![a, b]

private theorem latticeModels_sup_assoc {M : Type*} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a b c : M) : latSup (latSup a b) c = latSup a (latSup b c) := by
  simpa [LatticeAxiom.toFinEquation] using
    satisfiesEquation_iff.mp (hM _ ⟨.supAssoc, rfl⟩) ![a, b, c]

private theorem latticeModels_inf_comm {M : Type*} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a b : M) : latInf a b = latInf b a := by
  simpa [LatticeAxiom.toFinEquation] using satisfiesEquation_iff.mp (hM _ ⟨.infComm, rfl⟩) ![a, b]

private theorem latticeModels_inf_assoc {M : Type*} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a b c : M) : latInf (latInf a b) c = latInf a (latInf b c) := by
  simpa [LatticeAxiom.toFinEquation] using
    satisfiesEquation_iff.mp (hM _ ⟨.infAssoc, rfl⟩) ![a, b, c]

private theorem latticeModels_sup_inf_self {M : Type*} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a b : M) : latSup a (latInf a b) = a := by
  simpa [LatticeAxiom.toFinEquation] using
    satisfiesEquation_iff.mp (hM _ ⟨.supInfSelf, rfl⟩) ![a, b]

private theorem latticeModels_inf_sup_self {M : Type*} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a b : M) : latInf a (latSup a b) = a := by
  simpa [LatticeAxiom.toFinEquation] using
    satisfiesEquation_iff.mp (hM _ ⟨.infSupSelf, rfl⟩) ![a, b]

private theorem latticeModels_sup_bot {M : Type*} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a : M) : latSup a latBot = a := by
  simpa [LatticeAxiom.toFinEquation] using satisfiesEquation_iff.mp (hM _ ⟨.supBot, rfl⟩) ![a]

private theorem latticeModels_inf_top {M : Type*} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a : M) : latInf a latTop = a := by
  simpa [LatticeAxiom.toFinEquation] using satisfiesEquation_iff.mp (hM _ ⟨.infTop, rfl⟩) ![a]

/-- Derived idempotency `a ∨ a = a` in any model of `latticeVariety`, proved from absorption via
`a ∨ a = a ∨ (a ∧ (a ∨ a)) = a`. -/
theorem latticeModels_sup_idem {M : Type w} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a : M) :
    Structure.funMap (L := latticeLanguage) LatticeFunc.sup ![a, a] = a :=
  (congrArg (latSup a) (latticeModels_inf_sup_self hM a a).symm).trans
    (latticeModels_sup_inf_self hM a (latSup a a))

/-- Derived idempotency `a ∧ a = a` in any model of `latticeVariety`, proved from absorption via
`a ∧ a = a ∧ (a ∨ (a ∧ a)) = a`. -/
theorem latticeModels_inf_idem {M : Type w} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a : M) :
    Structure.funMap (L := latticeLanguage) LatticeFunc.inf ![a, a] = a :=
  (congrArg (latInf a) (latticeModels_sup_inf_self hM a a).symm).trans
    (latticeModels_inf_sup_self hM a (latInf a a))

/-- Derived top-absorption law `a ∨ 1 = 1` in any model of `latticeVariety`, proved via
`a ∨ 1 = (a ∧ 1) ∨ 1 = 1 ∨ (1 ∧ a) = 1`. -/
theorem latticeModels_sup_top {M : Type w} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a : M) :
    Structure.funMap (L := latticeLanguage) LatticeFunc.sup
      ![a, Structure.funMap (L := latticeLanguage) LatticeFunc.one Fin.elim0] =
    Structure.funMap (L := latticeLanguage) LatticeFunc.one Fin.elim0 :=
  calc latSup a latTop = latSup (latInf a latTop) latTop := by rw [latticeModels_inf_top hM a]
    _ = latSup latTop (latInf a latTop) := latticeModels_sup_comm hM _ latTop
    _ = latSup latTop (latInf latTop a) := by rw [latticeModels_inf_comm hM a latTop]
    _ = latTop := latticeModels_sup_inf_self hM latTop a

/-- Derived bottom-absorption law `a ∧ 0 = 0` in any model of `latticeVariety`, proved via
`a ∧ 0 = (a ∨ 0) ∧ 0 = 0 ∧ (0 ∨ a) = 0`. -/
theorem latticeModels_inf_bot {M : Type w} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) (a : M) :
    Structure.funMap (L := latticeLanguage) LatticeFunc.inf
      ![a, Structure.funMap (L := latticeLanguage) LatticeFunc.zero Fin.elim0] =
    Structure.funMap (L := latticeLanguage) LatticeFunc.zero Fin.elim0 :=
  calc latInf a latBot = latInf (latSup a latBot) latBot := by rw [latticeModels_sup_bot hM a]
    _ = latInf latBot (latSup a latBot) := latticeModels_inf_comm hM _ latBot
    _ = latInf latBot (latSup latBot a) := by rw [latticeModels_sup_comm hM a latBot]
    _ = latBot := latticeModels_inf_sup_self hM latBot a

/-- Canonical `latticeLanguage`-structure on any Mathlib bounded lattice `[Lattice M]`
`[BoundedOrder M]`, interpreting `0 ↦ ⊥`, `1 ↦ ⊤`, `∨ ↦ (· ⊔ ·)`, and `∧ ↦ (· ⊓ ·)`. -/
@[instance_reducible]
def latticeStructureOfBoundedLattice (M : Type w) [Lattice M] [BoundedOrder M] :
    latticeLanguage.Structure M where
  funMap {n} f x := match n, f with
    | 0, .zero => ⊥ | 0, .one => ⊤ | 2, .sup => x 0 ⊔ x 1 | 2, .inf => x 0 ⊓ x 1
  RelMap r _ := PEmpty.elim r

theorem latticeStructureOfBoundedLattice_def (M : Type w) [Lattice M] [BoundedOrder M] :
    latticeStructureOfBoundedLattice M =
      ⟨fun {n} f x ↦ match n, f with
        | 0, .zero => ⊥ | 0, .one => ⊤ | 2, .sup => x 0 ⊔ x 1 | 2, .inf => x 0 ⊓ x 1,
        fun r _ ↦ PEmpty.elim r⟩ := by rfl

@[simp, grind =]
theorem latticeStructureOfBoundedLattice_zero (M : Type w) [Lattice M] [BoundedOrder M]
    (x : Fin 0 → M) : (latticeStructureOfBoundedLattice M).funMap LatticeFunc.zero x = ⊥ := by rfl

@[simp, grind =]
theorem latticeStructureOfBoundedLattice_one (M : Type w) [Lattice M] [BoundedOrder M]
    (x : Fin 0 → M) : (latticeStructureOfBoundedLattice M).funMap LatticeFunc.one x = ⊤ := by rfl

@[simp, grind =]
theorem latticeStructureOfBoundedLattice_sup (M : Type w) [Lattice M] [BoundedOrder M]
    (x : Fin 2 → M) :
    (latticeStructureOfBoundedLattice M).funMap LatticeFunc.sup x = x 0 ⊔ x 1 := by rfl

@[simp, grind =]
theorem latticeStructureOfBoundedLattice_inf (M : Type w) [Lattice M] [BoundedOrder M]
    (x : Fin 2 → M) :
    (latticeStructureOfBoundedLattice M).funMap LatticeFunc.inf x = x 0 ⊓ x 1 := by rfl

/-- Every Mathlib bounded lattice `[Lattice M] [BoundedOrder M]` models `latticeVariety`. -/
theorem models_latticeVariety_of_boundedLattice (M : Type w) [Lattice M] [BoundedOrder M] :
    @Variety.Models latticeLanguage latticeVariety M (latticeStructureOfBoundedLattice M) := by
  let _ : latticeLanguage.Structure M := latticeStructureOfBoundedLattice M
  rintro _ ⟨ax, rfl⟩
  cases ax <;> rw [LatticeAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v
  · exact sup_comm (v 0) (v 1)
  · exact sup_assoc (v 0) (v 1) (v 2)
  · exact inf_comm (v 0) (v 1)
  · exact inf_assoc (v 0) (v 1) (v 2)
  · exact sup_inf_self
  · exact inf_sup_self
  · exact sup_bot_eq (v 0)
  · exact inf_top_eq (v 0)

/-- Package a Mathlib bounded lattice `[Lattice M] [BoundedOrder M]` as an object of
`Variety.ModelCat latticeVariety`. -/
@[expose] def ofBoundedLattice (M : Type w) [Lattice M] [BoundedOrder M] :
    Variety.ModelCat.{0, 0, w} latticeVariety :=
  let _ : latticeLanguage.Structure M := latticeStructureOfBoundedLattice M
  ⟨M, (latticeVariety.toQuasivariety_models_iff M).mpr (models_latticeVariety_of_boundedLattice M)⟩

theorem ofBoundedLattice_def (M : Type w) [Lattice M] [BoundedOrder M] :
    ofBoundedLattice M =
      @Quasivariety.ModelCat.mk latticeLanguage latticeVariety.toQuasivariety M
        (latticeStructureOfBoundedLattice M)
        ((@Variety.toQuasivariety_models_iff latticeLanguage latticeVariety M
          (latticeStructureOfBoundedLattice M)).mpr
          (models_latticeVariety_of_boundedLattice M)) := by rfl

@[simp, grind =]
theorem coe_ofBoundedLattice (M : Type w) [Lattice M] [BoundedOrder M] :
    (ofBoundedLattice M : Type w) = M := rfl

/-- Reconstruct a Mathlib `Lattice M` structure from any model of `latticeVariety`. -/
@[instance_reducible]
def latticeOfModelsLatticeVariety {M : Type w} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) : Lattice M :=
  let _ : Max M := ⟨latSup⟩; let _ : Min M := ⟨latInf⟩
  Lattice.mk' (latticeModels_sup_comm hM) (latticeModels_sup_assoc hM)
    (latticeModels_inf_comm hM) (latticeModels_inf_assoc hM)
    (latticeModels_sup_inf_self hM) (latticeModels_inf_sup_self hM)

/-- Reconstruct a Mathlib `BoundedOrder M` structure on `(M, latticeOfModelsLatticeVariety hM)`
from any model of `latticeVariety`. -/
@[instance_reducible]
def boundedOrderOfModelsLatticeVariety {M : Type w} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) :
    @BoundedOrder M (latticeOfModelsLatticeVariety hM).toSemilatticeSup.toPartialOrder.toLE :=
  let _ : Lattice M := latticeOfModelsLatticeVariety hM
  { top := latTop, le_top := fun a ↦ sup_eq_right.mp (latticeModels_sup_top hM a)
    bot := latBot, bot_le := fun a ↦ sup_eq_right.mp
      ((latticeModels_sup_comm hM _ a).trans (latticeModels_sup_bot hM a)) }

private theorem latticeStructure_ofModels_eq {M : Type w} [str : latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) :
    @latticeStructureOfBoundedLattice M (latticeOfModelsLatticeVariety hM)
      (boundedOrderOfModelsLatticeVariety hM) = str := by
  apply Language.Structure.ext
  · funext n f x; cases f
    · exact congrArg (str.funMap LatticeFunc.zero) (Subsingleton.elim _ _)
    · exact congrArg (str.funMap LatticeFunc.one) (Subsingleton.elim _ _)
    · exact congrArg (str.funMap LatticeFunc.sup) (funext fun j ↦ by fin_cases j <;> rfl)
    · exact congrArg (str.funMap LatticeFunc.inf) (funext fun j ↦ by fin_cases j <;> rfl)
  · funext _ r; exact PEmpty.elim r

/-- A `latticeLanguage`-structure on `M` models `latticeVariety` if and only if it arises from
Mathlib `Lattice M` and `BoundedOrder M` instances via `latticeStructureOfBoundedLattice`. -/
theorem models_latticeVariety_iff {M : Type w} [str : latticeLanguage.Structure M] :
    latticeVariety.Models M ↔
      ∃ (instL : Lattice M) (instB : @BoundedOrder M instL.toSemilatticeSup.toPartialOrder.toLE),
        @latticeStructureOfBoundedLattice M instL instB = str :=
  ⟨fun hM ↦ ⟨latticeOfModelsLatticeVariety hM, boundedOrderOfModelsLatticeVariety hM,
      latticeStructure_ofModels_eq hM⟩,
    fun ⟨instL, instB, hstr⟩ ↦ hstr ▸ @models_latticeVariety_of_boundedLattice M instL instB⟩

end BoundedLatticeVariety

/-! ### Diagonalising Term for Bounded Lattices and Literal-Tuple Counterexample -/

section LatticeDiagonalisingTerm

universe w

private abbrev latticeDiagBody : latticeLanguage.Term (Fin 2 ⊕ Fin 2) :=
  latticeSupTerm
    (latticeInfTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))
    (latticeInfTerm (Term.var (Sum.inl 1)) (Term.var (Sum.inr 1)))

/-- The diagonalising term `t(a, b, c, d) = (a ∧ c) ∨ (b ∧ d)` for bounded lattices with constant
tuples `(e₁, e₂) = (1, 0)` and `(e₁', e₂') = (0, 1)`. -/
def latticeDiagonalisingTerm : DiagonalisingTerm latticeLanguage where
  k := 2
  k_pos := by decide
  term := latticeDiagBody
  leftConst := ![latticeTopTerm, latticeBotTerm]
  rightConst := ![latticeBotTerm, latticeTopTerm]

theorem latticeDiagonalisingTerm_def :
    latticeDiagonalisingTerm =
      ⟨2, by decide,
        latticeSupTerm
          (latticeInfTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))
          (latticeInfTerm (Term.var (Sum.inl 1)) (Term.var (Sum.inr 1))),
        ![latticeTopTerm, latticeBotTerm], ![latticeBotTerm, latticeTopTerm]⟩ := by rfl

private theorem realize_latticeDiagBody {M : Type w} [latticeLanguage.Structure M]
    (x y : M) (z : Fin 2 → M) :
    latticeDiagBody.realize (Sum.elim ![x, y] z) =
      Structure.funMap (L := latticeLanguage) LatticeFunc.sup
        ![Structure.funMap (L := latticeLanguage) LatticeFunc.inf ![x, z 0],
          Structure.funMap (L := latticeLanguage) LatticeFunc.inf ![y, z 1] ] := by
  simp only [latticeDiagBody, realize_latticeSupTerm, realize_latticeInfTerm, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Every model of `latticeVariety` satisfies `latticeDiagonalisingTerm`:
`t(x, y, 1, 0) = (x ∧ 1) ∨ (y ∧ 0) = x ∨ 0 = x` and
`t(x, y, 0, 1) = (x ∧ 0) ∨ (y ∧ 1) = 0 ∨ y = y`. -/
theorem satisfiesDiagonalisingTerm_latticeVariety :
    SatisfiesDiagonalisingTerm latticeVariety latticeDiagonalisingTerm := by
  rw [satisfiesDiagonalisingTerm_iff]
  intro M _ hM
  let dt0 : DiagonalisingTerm latticeLanguage :=
    ⟨2, by decide, latticeDiagBody, ![latticeTopTerm, latticeBotTerm],
      ![latticeBotTerm, latticeTopTerm]⟩
  change dt0.HoldsIn M
  rw [DiagonalisingTerm.holdsIn_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [DiagonalisingTerm.eval_def, realize_latticeDiagBody,
      (DiagonalisingTerm.leftVal_def dt0 M 0).trans (realize_latticeTopTerm Empty.elim),
      (DiagonalisingTerm.leftVal_def dt0 M 1).trans (realize_latticeBotTerm Empty.elim),
      show Structure.funMap (L := latticeLanguage) LatticeFunc.inf ![x, latTop] = x from
        latticeModels_inf_top hM x,
      latticeModels_inf_bot.{0} hM y]
    exact latticeModels_sup_bot hM x
  · rw [DiagonalisingTerm.eval_def, realize_latticeDiagBody,
      (DiagonalisingTerm.rightVal_def dt0 M 0).trans (realize_latticeBotTerm Empty.elim),
      (DiagonalisingTerm.rightVal_def dt0 M 1).trans (realize_latticeTopTerm Empty.elim),
      latticeModels_inf_bot.{0} hM x,
      show Structure.funMap (L := latticeLanguage) LatticeFunc.inf ![y, latTop] = y from
        latticeModels_inf_top hM y]
    exact (latticeModels_sup_comm hM _ y).trans (latticeModels_sup_bot hM y)

/-- The variety `Lat` of bounded lattices possesses a diagonalising term. -/
theorem hasDiagonalisingTerm_latticeVariety : HasDiagonalisingTerm latticeVariety :=
  hasDiagonalisingTerm_iff.mpr ⟨latticeDiagonalisingTerm, satisfiesDiagonalisingTerm_latticeVariety⟩

/-- Universe-polymorphic corollary: `latticeDiagonalisingTerm.HoldsIn M` holds in every model `M`
of `latticeVariety` in any universe `w`. -/
theorem holdsIn_latticeDiagonalisingTerm {M : Type w} [latticeLanguage.Structure M]
    (hM : latticeVariety.Models M) : latticeDiagonalisingTerm.HoldsIn M :=
  satisfiesDiagonalisingTerm_latticeVariety.holdsIn M hM

/-- The literal unswapped datum `t(a, b, c, d) = (a ∧ c) ∨ (b ∧ d)` with identical constant
tuples `(e₁, e₂) = (1, 0)` and `(e₁', e₂') = (1, 0)`. -/
def latticeLiteralSwappedTerm : DiagonalisingTerm latticeLanguage where
  k := 2
  k_pos := by decide
  term := latticeDiagBody
  leftConst := ![latticeTopTerm, latticeBotTerm]
  rightConst := ![latticeTopTerm, latticeBotTerm]

theorem latticeLiteralSwappedTerm_def :
    latticeLiteralSwappedTerm =
      ⟨2, by decide,
        latticeSupTerm
          (latticeInfTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))
          (latticeInfTerm (Term.var (Sum.inl 1)) (Term.var (Sum.inr 1))),
        ![latticeTopTerm, latticeBotTerm], ![latticeTopTerm, latticeBotTerm]⟩ := by rfl

/-- On the 2-element bounded lattice `Bool`, `latticeLiteralSwappedTerm` fails the second
diagonalising identity at `(true, false)` because `t(true, false, 1, 0) = true ≠ false`. -/
theorem not_holdsIn_bool_latticeLiteralSwappedTerm :
    ¬ latticeLiteralSwappedTerm.HoldsIn (ofBoundedLattice Bool).carrier := by
  let _ : latticeLanguage.Structure Bool := latticeStructureOfBoundedLattice Bool
  intro h
  let dtS : DiagonalisingTerm latticeLanguage :=
    ⟨2, by decide, latticeDiagBody, ![latticeTopTerm, latticeBotTerm],
      ![latticeTopTerm, latticeBotTerm]⟩
  have hright : dtS.eval true false (dtS.rightVal Bool) = false :=
    (latticeLiteralSwappedTerm_def ▸ h).eval_right true false
  rw [DiagonalisingTerm.eval_def, realize_latticeDiagBody,
    (DiagonalisingTerm.rightVal_def dtS Bool 0).trans (realize_latticeTopTerm Empty.elim),
    (DiagonalisingTerm.rightVal_def dtS Bool 1).trans (realize_latticeBotTerm Empty.elim)] at hright
  exact Bool.noConfusion hright

/-- Counterexample showing that `latticeVariety` does not satisfy the literal unswapped constant
tuple `e₁ = 1, e₂ = 0, e₁' = 1, e₂' = 0` on the genuine 2-element bounded lattice `Bool`. -/
theorem latticeDiagonalisingTerm_literal_erratum_counterexample :
    ¬ latticeLiteralSwappedTerm.HoldsIn (ofBoundedLattice Bool).carrier ∧
      ¬ SatisfiesDiagonalisingTerm latticeVariety latticeLiteralSwappedTerm :=
  ⟨not_holdsIn_bool_latticeLiteralSwappedTerm, fun hSat ↦
    not_holdsIn_bool_latticeLiteralSwappedTerm
      (satisfiesDiagonalisingTerm_iff.mp hSat
        (ofBoundedLattice Bool).carrier (ofBoundedLattice Bool).models_variety)⟩

end LatticeDiagonalisingTerm

/-! ### Non-Coextensivity of the Variety of Bounded Lattices via `M₃` -/

section NonCoextensivityOfLat

universe w

private inductive DiamondM3 : Type | bot | a | b | c | top deriving DecidableEq

private def diamondSup : DiamondM3 → DiamondM3 → DiamondM3
  | .bot, y => y | x, .bot => x | .top, _ => .top | _, .top => .top
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | _, _ => .top

private def diamondInf : DiamondM3 → DiamondM3 → DiamondM3
  | .top, y => y | x, .top => x | .bot, _ => .bot | _, .bot => .bot
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | _, _ => .bot

private instance instStructureULiftDiamondM3 :
    latticeLanguage.Structure (ULift.{w} DiamondM3) where
  funMap {n} f x := match n, f with
    | 0, .zero => ⟨.bot⟩ | 0, .one => ⟨.top⟩
    | 2, .sup => ⟨diamondSup (x 0).down (x 1).down⟩
    | 2, .inf => ⟨diamondInf (x 0).down (x 1).down⟩
  RelMap r _ := PEmpty.elim r

private theorem diamondSup_comm (x y : DiamondM3) : diamondSup x y = diamondSup y x := by
  cases x <;> cases y <;> rfl
private theorem diamondSup_assoc (x y z : DiamondM3) :
    diamondSup (diamondSup x y) z = diamondSup x (diamondSup y z) := by
  cases x <;> cases y <;> cases z <;> rfl
private theorem diamondInf_comm (x y : DiamondM3) : diamondInf x y = diamondInf y x := by
  cases x <;> cases y <;> rfl
private theorem diamondInf_assoc (x y z : DiamondM3) :
    diamondInf (diamondInf x y) z = diamondInf x (diamondInf y z) := by
  cases x <;> cases y <;> cases z <;> rfl
private theorem diamondSup_inf_self (x y : DiamondM3) : diamondSup x (diamondInf x y) = x := by
  cases x <;> cases y <;> rfl
private theorem diamondInf_sup_self (x y : DiamondM3) : diamondInf x (diamondSup x y) = x := by
  cases x <;> cases y <;> rfl
private theorem diamondSup_bot (x : DiamondM3) : diamondSup x .bot = x := by cases x <;> rfl
private theorem diamondInf_top (x : DiamondM3) : diamondInf x .top = x := by cases x <;> rfl

private theorem models_uliftDiamondM3 : latticeVariety.Models (ULift.{w} DiamondM3) := by
  rintro _ ⟨ax, rfl⟩
  cases ax <;> rw [LatticeAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v <;>
    simp only [realize_latticeSupTerm, realize_latticeInfTerm, realize_latticeBotTerm,
      realize_latticeTopTerm, Term.realize_var]
  · exact congrArg ULift.up (diamondSup_comm (v 0).down (v 1).down)
  · exact congrArg ULift.up (diamondSup_assoc (v 0).down (v 1).down (v 2).down)
  · exact congrArg ULift.up (diamondInf_comm (v 0).down (v 1).down)
  · exact congrArg ULift.up (diamondInf_assoc (v 0).down (v 1).down (v 2).down)
  · exact ULift.ext (diamondSup_inf_self (v 0).down (v 1).down)
  · exact ULift.ext (diamondInf_sup_self (v 0).down (v 1).down)
  · exact ULift.ext (diamondSup_bot (v 0).down)
  · exact ULift.ext (diamondInf_top (v 0).down)

private def diamondBoolEmbed : Bool × Bool → DiamondM3
  | (false, false) => .bot | (true, false) => .a | (false, true) => .b | (true, true) => .top

private theorem diamondBoolEmbed_sup (p q : Bool × Bool) :
    diamondBoolEmbed (p.1 || q.1, p.2 || q.2) =
      diamondSup (diamondBoolEmbed p) (diamondBoolEmbed q) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;> rfl

private theorem diamondBoolEmbed_inf (p q : Bool × Bool) :
    diamondBoolEmbed (p.1 && q.1, p.2 && q.2) =
      diamondInf (diamondBoolEmbed p) (diamondBoolEmbed q) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;> rfl

private theorem map_diamond_bin {N : Type*} [latticeLanguage.Structure N]
    (op : LatticeFunc 2) (φ : ULift.{w} DiamondM3 →[latticeLanguage] N) {x₁ x₂ y₁ y₂ : DiamondM3}
    (hx : φ ⟨x₁⟩ = φ ⟨x₂⟩) (hy : φ ⟨y₁⟩ = φ ⟨y₂⟩) :
    φ (Structure.funMap (L := latticeLanguage) op ![⟨x₁⟩, ⟨y₁⟩]) =
      φ (Structure.funMap (L := latticeLanguage) op ![⟨x₂⟩, ⟨y₂⟩]) := by
  have hvec : (φ ∘ ![⟨x₁⟩, ⟨y₁⟩]) = (φ ∘ ![⟨x₂⟩, ⟨y₂⟩]) := by
    funext j; fin_cases j
    · exact hx
    · exact hy
  exact (φ.map_fun op ![⟨x₁⟩, ⟨y₁⟩]).trans
    ((congrArg (Structure.funMap (L := latticeLanguage) op) hvec).trans
      (φ.map_fun op ![⟨x₂⟩, ⟨y₂⟩]).symm)

/-- Although `latticeVariety` has a diagonalising term, the category
`Variety.ModelCat latticeVariety` of bounded lattices is not coextensive in any carrier universe
`w`. -/
theorem not_isCoextensive_latticeVariety :
    ¬ IsCoextensive (Variety.ModelCat.{0, 0, w} latticeVariety) := by
  intro hCoex
  let B2 : Variety.ModelCat.{0, 0, w} latticeVariety := ofBoundedLattice (ULift.{w} Bool)
  let M : Variety.ModelCat.{0, 0, w} latticeVariety :=
    ⟨ULift.{w} DiamondM3, (latticeVariety.toQuasivariety_models_iff _).mpr models_uliftDiamondM3⟩
  let h0Hom : B2.carrier × B2.carrier →[latticeLanguage] M.carrier :=
    { toFun := fun p ↦ ⟨diamondBoolEmbed (p.1.down, p.2.down)⟩
      map_fun' := fun {n} op x ↦ by
        cases op
        · rfl
        · rfl
        · exact congrArg ULift.up
            (diamondBoolEmbed_sup ((x 0).1.down, (x 0).2.down) ((x 1).1.down, (x 1).2.down))
        · exact congrArg ULift.up
            (diamondBoolEmbed_inf ((x 0).1.down, (x 0).2.down) ((x 1).1.down, (x 1).2.down))
      map_rel' := fun r _ _ ↦ PEmpty.elim r }
  let h : (B2 ⨯ B2 : Variety.ModelCat.{0, 0, w} latticeVariety) ⟶ M :=
    Quasivariety.ModelCat.ofHom (h0Hom.comp (varietyProdEquiv B2 B2).toHom)
  have _ : HasPushout (Limits.prod.fst : B2 ⨯ B2 ⟶ B2) h := hCoex.hasPushout_prod_fst h
  have _ : HasPushout (Limits.prod.snd : B2 ⨯ B2 ⟶ B2) h := hCoex.hasPushout_prod_snd h
  have sq₁ := IsPushout.of_hasPushout (Limits.prod.fst : B2 ⨯ B2 ⟶ B2) h
  have sq₂ := IsPushout.of_hasPushout (Limits.prod.snd : B2 ⨯ B2 ⟶ B2) h
  let f₁ := pushout.inl (Limits.prod.fst : B2 ⨯ B2 ⟶ B2) h
  let p₁ := pushout.inr (Limits.prod.fst : B2 ⨯ B2 ⟶ B2) h
  let f₂ := pushout.inl (Limits.prod.snd : B2 ⨯ B2 ⟶ B2) h
  let p₂ := pushout.inr (Limits.prod.snd : B2 ⨯ B2 ⟶ B2) h
  have hRight := ((isCoextensive_iff_left_and_right _).mp hCoex).2
  have hbij := (nonempty_isLimit_binaryFan_iff_bijective p₁ p₂).mp
    (((isRightCoextensive_iff _).mp hRight).2 f₁ h f₂ p₁ p₂ sq₁ sq₂)
  let eqv := (varietyProdEquiv B2 B2).symm
  have hh (pair : B2.carrier × B2.carrier) :
      h.hom (eqv pair) = ⟨diamondBoolEmbed (pair.1.down, pair.2.down)⟩ :=
    congrArg h0Hom ((varietyProdEquiv B2 B2).apply_symm_apply pair)
  have hp₁_bot_b : p₁.hom ⟨.bot⟩ = p₁.hom ⟨.b⟩ :=
    (congrArg p₁.hom (hh (⟨false⟩, ⟨false⟩))).symm.trans <|
      (Quasivariety.ModelCat.congr_hom sq₁.w (eqv (⟨false⟩, ⟨false⟩))).symm.trans <|
        (congrArg f₁.hom (fst_varietyProdEquiv_symm B2 B2 (⟨false⟩, ⟨false⟩))).trans <|
          (congrArg f₁.hom (fst_varietyProdEquiv_symm B2 B2 (⟨false⟩, ⟨true⟩))).symm.trans <|
            (Quasivariety.ModelCat.congr_hom sq₁.w (eqv (⟨false⟩, ⟨true⟩))).trans
              (congrArg p₁.hom (hh (⟨false⟩, ⟨true⟩)))
  have hp₁_bot_top : p₁.hom ⟨.bot⟩ = p₁.hom ⟨.top⟩ :=
    map_diamond_bin .sup p₁.hom hp₁_bot_b <|
      map_diamond_bin .inf p₁.hom (x₁ := .c) (x₂ := .c) rfl <|
        map_diamond_bin .sup p₁.hom (x₁ := .a) (x₂ := .a) rfl hp₁_bot_b
  have hp₂_bot_a : p₂.hom ⟨.bot⟩ = p₂.hom ⟨.a⟩ :=
    (congrArg p₂.hom (hh (⟨false⟩, ⟨false⟩))).symm.trans <|
      (Quasivariety.ModelCat.congr_hom sq₂.w (eqv (⟨false⟩, ⟨false⟩))).symm.trans <|
        (congrArg f₂.hom (snd_varietyProdEquiv_symm B2 B2 (⟨false⟩, ⟨false⟩))).trans <|
          (congrArg f₂.hom (snd_varietyProdEquiv_symm B2 B2 (⟨true⟩, ⟨false⟩))).symm.trans <|
            (Quasivariety.ModelCat.congr_hom sq₂.w (eqv (⟨true⟩, ⟨false⟩))).trans
              (congrArg p₂.hom (hh (⟨true⟩, ⟨false⟩)))
  have hp₂_bot_top : p₂.hom ⟨.bot⟩ = p₂.hom ⟨.top⟩ :=
    map_diamond_bin .sup p₂.hom hp₂_bot_a <|
      map_diamond_bin .inf p₂.hom (x₁ := .c) (x₂ := .c) rfl <|
        map_diamond_bin .sup p₂.hom (x₁ := .b) (x₂ := .b) rfl hp₂_bot_a
  exact DiamondM3.noConfusion
    (congrArg ULift.down (hbij.1 (Prod.ext hp₁_bot_top hp₂_bot_top)))

end NonCoextensivityOfLat

/-! ### Bounded Distributive Lattices (`DLat`), Embedding into `CSemiRing`, and Coextensivity -/

section BoundedDistribLattices

universe w

/-- Left distributivity equation `a ∧ (b ∨ c) ≈ (a ∧ b) ∨ (a ∧ c)` in `latticeLanguage`. -/
def distribLatticeLeftDistribEq : latticeLanguage.FinEquation :=
  ⟨3, latticeInfTerm (.var 0) (latticeSupTerm (.var 1) (.var 2)),
    latticeSupTerm (latticeInfTerm (.var 0) (.var 1)) (latticeInfTerm (.var 0) (.var 2))⟩

theorem distribLatticeLeftDistribEq_def :
    distribLatticeLeftDistribEq =
      ⟨3, latticeInfTerm (.var 0) (latticeSupTerm (.var 1) (.var 2)),
        latticeSupTerm (latticeInfTerm (.var 0) (.var 1))
          (latticeInfTerm (.var 0) (.var 2))⟩ := by rfl

/-- The equational variety `DLat` of bounded distributive lattices obtained by adjoining left
distributivity `a ∧ (b ∨ c) ≈ (a ∧ b) ∨ (a ∧ c)` to `latticeVariety`. -/
def distribLatticeVariety : latticeLanguage.Variety :=
  ⟨insert distribLatticeLeftDistribEq latticeVariety.equations⟩

theorem distribLatticeVariety_def :
    distribLatticeVariety =
      ⟨insert distribLatticeLeftDistribEq latticeVariety.equations⟩ := by rfl

/-- Every model of `distribLatticeVariety` models `latticeVariety`. -/
theorem models_latticeVariety_of_models_distribLatticeVariety {M : Type w}
    [latticeLanguage.Structure M] (hM : distribLatticeVariety.Models M) :
    latticeVariety.Models M :=
  fun e he ↦ hM e (Set.mem_insert_of_mem _ he)

/-- Left distributivity `a ∧ (b ∨ c) = (a ∧ b) ∨ (a ∧ c)` in any model of
`distribLatticeVariety`. -/
theorem distribLatticeModels_inf_sup_left {M : Type w} [latticeLanguage.Structure M]
    (hM : distribLatticeVariety.Models M) (a b c : M) :
    Structure.funMap (L := latticeLanguage) LatticeFunc.inf
      ![a, Structure.funMap (L := latticeLanguage) LatticeFunc.sup ![b, c] ] =
    Structure.funMap (L := latticeLanguage) LatticeFunc.sup
      ![Structure.funMap (L := latticeLanguage) LatticeFunc.inf ![a, b],
        Structure.funMap (L := latticeLanguage) LatticeFunc.inf ![a, c] ] := by
  have h := hM distribLatticeLeftDistribEq (Set.mem_insert _ _)
  rw [distribLatticeLeftDistribEq_def, satisfiesEquation_iff] at h
  simpa using h ![a, b, c]

/-- Every Mathlib bounded distributive lattice `[DistribLattice M] [BoundedOrder M]` models
`distribLatticeVariety`. -/
theorem models_distribLatticeVariety_of_boundedDistribLattice (M : Type w)
    [DistribLattice M] [BoundedOrder M] :
    @Variety.Models latticeLanguage distribLatticeVariety M
      (latticeStructureOfBoundedLattice M) := by
  let _ : latticeLanguage.Structure M := latticeStructureOfBoundedLattice M
  intro e he
  rcases Set.mem_insert_iff.mp he with rfl | hlat
  · rw [distribLatticeLeftDistribEq_def, satisfiesEquation_iff]
    exact fun v ↦ inf_sup_left (v 0) (v 1) (v 2)
  · exact models_latticeVariety_of_boundedLattice M e hlat

/-- Package a Mathlib bounded distributive lattice `[DistribLattice M] [BoundedOrder M]` as an
object of `Variety.ModelCat distribLatticeVariety`. -/
@[expose] def ofBoundedDistribLattice (M : Type w) [DistribLattice M] [BoundedOrder M] :
    Variety.ModelCat.{0, 0, w} distribLatticeVariety :=
  let _ : latticeLanguage.Structure M := latticeStructureOfBoundedLattice M
  ⟨M, (distribLatticeVariety.toQuasivariety_models_iff M).mpr
    (models_distribLatticeVariety_of_boundedDistribLattice M)⟩

theorem ofBoundedDistribLattice_def (M : Type w) [DistribLattice M] [BoundedOrder M] :
    ofBoundedDistribLattice M =
      @Quasivariety.ModelCat.mk latticeLanguage distribLatticeVariety.toQuasivariety M
        (latticeStructureOfBoundedLattice M)
        ((@Variety.toQuasivariety_models_iff latticeLanguage distribLatticeVariety M
          (latticeStructureOfBoundedLattice M)).mpr
          (models_distribLatticeVariety_of_boundedDistribLattice M)) := by rfl

@[simp, grind =]
theorem coe_ofBoundedDistribLattice (M : Type w) [DistribLattice M] [BoundedOrder M] :
    (ofBoundedDistribLattice M : Type w) = M := rfl

/-- Reconstruct a Mathlib `DistribLattice M` structure from any model of
`distribLatticeVariety`. -/
@[instance_reducible]
def distribLatticeOfModelsDistribLatticeVariety {M : Type w} [latticeLanguage.Structure M]
    (hM : distribLatticeVariety.Models M) : DistribLattice M :=
  let _ : Lattice M :=
    latticeOfModelsLatticeVariety (models_latticeVariety_of_models_distribLatticeVariety hM)
  DistribLattice.ofInfSupLe fun a b c ↦ le_of_eq (distribLatticeModels_inf_sup_left hM a b c)

/-- A `latticeLanguage`-structure on `M` models `distribLatticeVariety` if and only if it arises
from Mathlib `DistribLattice M` and `BoundedOrder M` instances via
`latticeStructureOfBoundedLattice`. -/
theorem models_distribLatticeVariety_iff {M : Type w} [str : latticeLanguage.Structure M] :
    distribLatticeVariety.Models M ↔
      ∃ (instD : DistribLattice M)
        (instB : @BoundedOrder M instD.toLattice.toSemilatticeSup.toPartialOrder.toLE),
        @latticeStructureOfBoundedLattice M instD.toLattice instB = str :=
  ⟨fun hM ↦
      let hLat := models_latticeVariety_of_models_distribLatticeVariety hM
      ⟨distribLatticeOfModelsDistribLatticeVariety hM, boundedOrderOfModelsLatticeVariety hLat,
        latticeStructure_ofModels_eq hLat⟩,
    fun ⟨instD, instB, hstr⟩ ↦
      hstr ▸ @models_distribLatticeVariety_of_boundedDistribLattice M instD instB⟩

/-- Translate any `latticeLanguage`-structure into a `semiringLanguage`-structure by identifying
`(0, 1, +, *)` with `(0, 1, ∨, ∧)`. -/
@[instance_reducible]
def semiringStructureOfLatticeStructure (M : Type w) [latticeLanguage.Structure M] :
    semiringLanguage.Structure M where
  funMap {n} f x := match n, f with
    | 0, .zero => Structure.funMap (L := latticeLanguage) LatticeFunc.zero x
    | 0, .one => Structure.funMap (L := latticeLanguage) LatticeFunc.one x
    | 2, .add => Structure.funMap (L := latticeLanguage) LatticeFunc.sup x
    | 2, .mul => Structure.funMap (L := latticeLanguage) LatticeFunc.inf x
  RelMap r _ := PEmpty.elim r

/-- Canonical `CommSemiring` structure on any model of `distribLatticeVariety` with `0 := 0`,
`1 := 1`, `(+) := ∨`, and `(*) := ∧`. -/
@[instance_reducible]
def commSemiringOfModelsDistribLatticeVariety {M : Type w} [latticeLanguage.Structure M]
    (hM : distribLatticeVariety.Models M) : CommSemiring M :=
  let hLat := models_latticeVariety_of_models_distribLatticeVariety hM
  let _ : DistribLattice M := distribLatticeOfModelsDistribLatticeVariety hM
  let _ : BoundedOrder M := boundedOrderOfModelsLatticeVariety hLat
  let _ : Zero M := ⟨⊥⟩; let _ : One M := ⟨⊤⟩
  let _ : Add M := ⟨(· ⊔ ·)⟩; let _ : Mul M := ⟨(· ⊓ ·)⟩
  { zero := ⊥, one := ⊤, add := (· ⊔ ·), mul := (· ⊓ ·), nsmul := nsmulRec, npow := npowRec
    add_assoc := sup_assoc, add_comm := sup_comm, zero_add := bot_sup_eq, add_zero := sup_bot_eq
    mul_assoc := inf_assoc, mul_comm := inf_comm, one_mul := top_inf_eq, mul_one := inf_top_eq
    left_distrib := inf_sup_left, right_distrib := inf_sup_right
    zero_mul := bot_inf_eq, mul_zero := inf_bot_eq }

private theorem semiringStructure_distribLattice_eq {M : Type w} [str : latticeLanguage.Structure M]
    (hM : distribLatticeVariety.Models M) :
    @semiringStructureOfCommSemiring M (commSemiringOfModelsDistribLatticeVariety hM) =
      semiringStructureOfLatticeStructure M := by
  let _ : CommSemiring M := commSemiringOfModelsDistribLatticeVariety hM
  apply Language.Structure.ext
  · funext n f x; cases f
    · exact (semiringStructureOfCommSemiring_zero M x).trans
        (congrArg (str.funMap LatticeFunc.zero) (Subsingleton.elim Fin.elim0 x))
    · exact (semiringStructureOfCommSemiring_one M x).trans
        (congrArg (str.funMap LatticeFunc.one) (Subsingleton.elim Fin.elim0 x))
    · exact (semiringStructureOfCommSemiring_add M x).trans
        (congrArg (str.funMap LatticeFunc.sup) (funext fun j ↦ by fin_cases j <;> rfl))
    · exact (semiringStructureOfCommSemiring_mul M x).trans
        (congrArg (str.funMap LatticeFunc.inf) (funext fun j ↦ by fin_cases j <;> rfl))
  · funext _ r; exact PEmpty.elim r

/-- Every model of `distribLatticeVariety` models `commSemiringVariety` via
`semiringStructureOfLatticeStructure`. -/
theorem models_commSemiring_of_models_distribLattice {M : Type w}
    [latticeLanguage.Structure M] (hM : distribLatticeVariety.Models M) :
    @Variety.Models semiringLanguage commSemiringVariety M
      (semiringStructureOfLatticeStructure M) := by
  rw [← semiringStructure_distribLattice_eq hM]
  exact @models_commSemiringVariety_of_commSemiring M
    (commSemiringOfModelsDistribLatticeVariety hM)

/-- Full and faithful functor `DLat ⥤ CSemiRing` realizing bounded distributive lattices as a full
product-closed subvariety of commutative semirings. -/
@[expose] def distribLatticeToCommSemiringFunctor :
    Variety.ModelCat.{0, 0, w} distribLatticeVariety ⥤
      Variety.ModelCat.{0, 0, w} commSemiringVariety where
  obj A :=
    let _ : semiringLanguage.Structure A.carrier := semiringStructureOfLatticeStructure A.carrier
    ⟨A.carrier, (commSemiringVariety.toQuasivariety_models_iff A.carrier).mpr
      (models_commSemiring_of_models_distribLattice A.models_variety)⟩
  map {A B} f :=
    let _ : semiringLanguage.Structure A.carrier := semiringStructureOfLatticeStructure A.carrier
    let _ : semiringLanguage.Structure B.carrier := semiringStructureOfLatticeStructure B.carrier
    Quasivariety.ModelCat.ofHom
      { toFun := f.hom
        map_fun' := fun {n} op x ↦ by
          cases op
          · exact f.hom.map_fun LatticeFunc.zero x
          · exact f.hom.map_fun LatticeFunc.one x
          · exact f.hom.map_fun LatticeFunc.sup x
          · exact f.hom.map_fun LatticeFunc.inf x
        map_rel' := fun r _ _ ↦ PEmpty.elim r }

theorem distribLatticeToCommSemiringFunctor_obj_carrier
    (A : Variety.ModelCat.{0, 0, w} distribLatticeVariety) :
    ((distribLatticeToCommSemiringFunctor.{w}.obj A) : Type w) = A.carrier := rfl

@[simp, grind =]
theorem distribLatticeToCommSemiringFunctor_map_apply
    {A B : Variety.ModelCat.{0, 0, w} distribLatticeVariety} (f : A ⟶ B) (x : A.carrier) :
    (distribLatticeToCommSemiringFunctor.{w}.map f).hom x = f.hom x := rfl

/-- `distribLatticeToCommSemiringFunctor` is full. -/
instance instFullDistribLatticeToCommSemiringFunctor :
    (distribLatticeToCommSemiringFunctor.{w}).Full where
  map_surjective g :=
    ⟨Quasivariety.ModelCat.ofHom
      { toFun := g.hom
        map_fun' := fun {n} op x ↦ by
          cases op
          · exact g.hom.map_fun SemiringFunc.zero x
          · exact g.hom.map_fun SemiringFunc.one x
          · exact g.hom.map_fun SemiringFunc.add x
          · exact g.hom.map_fun SemiringFunc.mul x
        map_rel' := fun r _ _ ↦ PEmpty.elim r },
      Quasivariety.ModelCat.hom_ext fun _ ↦ rfl⟩

/-- `distribLatticeToCommSemiringFunctor` is faithful. -/
instance instFaithfulDistribLatticeToCommSemiringFunctor :
    (distribLatticeToCommSemiringFunctor.{w}).Faithful where
  map_injective h := Quasivariety.ModelCat.hom_ext fun x ↦ Quasivariety.ModelCat.congr_hom h x

/-- `distribLatticeToCommSemiringFunctor` preserves binary product limit cones. -/
theorem preservesBinaryFan_distribLatticeToCommSemiringFunctor
    {Z A B : Variety.ModelCat.{0, 0, w} distribLatticeVariety} (p₁ : Z ⟶ A) (p₂ : Z ⟶ B)
    (hL : IsLimit (BinaryFan.mk p₁ p₂)) :
    Nonempty (IsLimit (BinaryFan.mk
      (distribLatticeToCommSemiringFunctor.{w}.map p₁)
      (distribLatticeToCommSemiringFunctor.{w}.map p₂))) :=
  (nonempty_isLimit_binaryFan_iff_bijective _ _).mpr
    ((nonempty_isLimit_binaryFan_iff_bijective p₁ p₂).mp ⟨hL⟩)

/-- Every commutative semiring satisfying `a + 1 = 1` and `a * a = a` defines a model of
`distribLatticeVariety` under `(0, 1, ∨, ∧) := (0, 1, +, *)`. -/
@[expose] def distribLatticeObjOfIdemTopCommSemiring (M : Type w) [CommSemiring M]
    (hTop : ∀ a : M, a + 1 = 1) (hIdem : ∀ a : M, a * a = a) :
    Variety.ModelCat.{0, 0, w} distribLatticeVariety :=
  let _ : latticeLanguage.Structure M :=
    { funMap := fun {n} f x ↦ match n, f with
        | 0, .zero => 0 | 0, .one => 1 | 2, .sup => x 0 + x 1 | 2, .inf => x 0 * x 1
      RelMap := fun r _ ↦ PEmpty.elim r }
  have hSupInf (a b : M) : a + a * b = a := by
    calc a + a * b = a * 1 + a * b := by rw [mul_one]
      _ = a * (b + 1) := by rw [← left_distrib, add_comm 1 b]
      _ = a := by rw [hTop b, mul_one]
  have hMod : distribLatticeVariety.Models M := by
    intro e he
    rcases Set.mem_insert_iff.mp he with rfl | ⟨ax, rfl⟩
    · rw [distribLatticeLeftDistribEq_def, satisfiesEquation_iff]
      exact fun v ↦ left_distrib (v 0) (v 1) (v 2)
    · cases ax <;> rw [LatticeAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v
      · exact add_comm (v 0) (v 1)
      · exact add_assoc (v 0) (v 1) (v 2)
      · exact mul_comm (v 0) (v 1)
      · exact mul_assoc (v 0) (v 1) (v 2)
      · exact hSupInf (v 0) (v 1)
      · exact (left_distrib (v 0) (v 0) (v 1)).trans
          ((congrArg (· + v 0 * v 1) (hIdem (v 0))).trans (hSupInf (v 0) (v 1)))
      · exact add_zero (v 0)
      · exact mul_one (v 0)
  ⟨M, (distribLatticeVariety.toQuasivariety_models_iff M).mpr hMod⟩

private abbrev commSemiringIdIso (D : Variety.ModelCat.{0, 0, w} distribLatticeVariety)
    [CommSemiring D.carrier]
    (h0 : ∀ x, D.str.funMap LatticeFunc.zero x = 0)
    (h1 : ∀ x, D.str.funMap LatticeFunc.one x = 1)
    (ha : ∀ x, D.str.funMap LatticeFunc.sup x = x 0 + x 1)
    (hm : ∀ x, D.str.funMap LatticeFunc.inf x = x 0 * x 1) :
    commSemiringModelObj D.carrier ≅ distribLatticeToCommSemiringFunctor.{w}.obj D where
  hom := Quasivariety.ModelCat.ofHom
    { toFun := id
      map_fun' := fun {n} op x ↦ by
        cases op
        · exact (semiringStructureOfCommSemiring_zero D.carrier x).trans (h0 _).symm
        · exact (semiringStructureOfCommSemiring_one D.carrier x).trans (h1 _).symm
        · exact (semiringStructureOfCommSemiring_add D.carrier x).trans (ha _).symm
        · exact (semiringStructureOfCommSemiring_mul D.carrier x).trans (hm _).symm
      map_rel' := fun r _ _ ↦ PEmpty.elim r }
  inv := Quasivariety.ModelCat.ofHom
    { toFun := id
      map_fun' := fun {n} op x ↦ by
        cases op
        · exact (h0 x).trans (semiringStructureOfCommSemiring_zero D.carrier _).symm
        · exact (h1 x).trans (semiringStructureOfCommSemiring_one D.carrier _).symm
        · exact (ha x).trans (semiringStructureOfCommSemiring_add D.carrier x).symm
        · exact (hm x).trans (semiringStructureOfCommSemiring_mul D.carrier x).symm
      map_rel' := fun r _ _ ↦ PEmpty.elim r }
  hom_inv_id := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
  inv_hom_id := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl

private abbrev commSemiringIsoOfIdemTop (M : Type w) [instM : CommSemiring M]
    (hTop : ∀ a : M, a + 1 = 1) (hIdem : ∀ a : M, a * a = a) :
    commSemiringModelObj M ≅
      distribLatticeToCommSemiringFunctor.{w}.obj
        (distribLatticeObjOfIdemTopCommSemiring M hTop hIdem) :=
  @commSemiringIdIso (distribLatticeObjOfIdemTopCommSemiring M hTop hIdem) instM
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

private abbrev commSemiringIsoOfDistribLattice
    (A : Variety.ModelCat.{0, 0, w} distribLatticeVariety) :
    let _ : CommSemiring A.carrier := commSemiringOfModelsDistribLatticeVariety A.models_variety
    commSemiringModelObj A.carrier ≅ distribLatticeToCommSemiringFunctor.{w}.obj A :=
  let _ : CommSemiring A.carrier := commSemiringOfModelsDistribLatticeVariety A.models_variety
  commSemiringIdIso A
    (fun x ↦ congrArg (A.str.funMap LatticeFunc.zero) (Subsingleton.elim x Fin.elim0))
    (fun x ↦ congrArg (A.str.funMap LatticeFunc.one) (Subsingleton.elim x Fin.elim0))
    (fun x ↦ congrArg (A.str.funMap LatticeFunc.sup) (funext fun j ↦ by fin_cases j <;> rfl))
    (fun x ↦ congrArg (A.str.funMap LatticeFunc.inf) (funext fun j ↦ by fin_cases j <;> rfl))

/-- Essential image characterization: an object `C : Variety.ModelCat commSemiringVariety` lies in
the essential image of `distribLatticeToCommSemiringFunctor` if and only if its `CommSemiring`
operations satisfy `a + 1 = 1` and `a * a = a`. -/
theorem mem_essImage_distribLatticeToCommSemiringFunctor_iff
    (C : Variety.ModelCat.{0, 0, w} commSemiringVariety) :
    (distribLatticeToCommSemiringFunctor.{w}).essImage C ↔
      (∀ a : C.carrier,
        Structure.funMap (L := semiringLanguage) SemiringFunc.add
          ![a, Structure.funMap (L := semiringLanguage) SemiringFunc.one Fin.elim0] =
        Structure.funMap (L := semiringLanguage) SemiringFunc.one Fin.elim0) ∧
      (∀ a : C.carrier,
        Structure.funMap (L := semiringLanguage) SemiringFunc.mul ![a, a] = a) := by
  refine ⟨fun ⟨D, ⟨e⟩⟩ ↦ ?_, ?_⟩
  · have hLat := models_latticeVariety_of_models_distribLatticeVariety D.models_variety
    let eqv := Quasivariety.ModelCat.equivOfIso e
    let oneD : D.carrier := @latTop D.carrier D.str
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨d, rfl⟩ := eqv.surjective a
      have hone : eqv oneD = Structure.funMap (L := semiringLanguage) SemiringFunc.one Fin.elim0 :=
        (eqv.toHom.map_fun SemiringFunc.one Fin.elim0).trans
          (congrArg (Structure.funMap (L := semiringLanguage) SemiringFunc.one)
            (Subsingleton.elim _ _))
      have hvec : (eqv ∘ ![d, oneD]) =
          ![eqv d, Structure.funMap (L := semiringLanguage) SemiringFunc.one Fin.elim0] := by
        funext j; fin_cases j
        · rfl
        · exact hone
      exact (congrArg (Structure.funMap (L := semiringLanguage) SemiringFunc.add) hvec).symm.trans
        ((eqv.toHom.map_fun SemiringFunc.add ![d, oneD]).symm.trans
          ((congrArg eqv (latticeModels_sup_top hLat d)).trans hone))
    · obtain ⟨d, rfl⟩ := eqv.surjective a
      have hvec : (eqv ∘ ![d, d]) = ![eqv d, eqv d] := by funext j; fin_cases j <;> rfl
      exact (congrArg (Structure.funMap (L := semiringLanguage) SemiringFunc.mul) hvec).symm.trans
        ((eqv.toHom.map_fun SemiringFunc.mul ![d, d]).symm.trans
          (congrArg eqv (latticeModels_inf_idem hLat d)))
  · rcases C with ⟨Cc, hCm⟩; rename_i sC
    obtain ⟨instC, hsC⟩ := (@models_commSemiringVariety_iff Cc sC).mp
      ((@Variety.toQuasivariety_models_iff _ commSemiringVariety Cc sC).mp hCm)
    subst hsC; let _ : CommSemiring Cc := instC
    rintro ⟨hTop, hIdem⟩
    have hTop' (a : Cc) : a + 1 = 1 := by
      simpa only [semiringStructureOfCommSemiring_add, semiringStructureOfCommSemiring_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] using hTop a
    have hIdem' (a : Cc) : a * a = a := by
      simpa only [semiringStructureOfCommSemiring_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one] using hIdem a
    exact ⟨distribLatticeObjOfIdemTopCommSemiring Cc hTop' hIdem',
      ⟨(commSemiringIsoOfIdemTop Cc hTop' hIdem').symm⟩⟩

private theorem isPushout_of_fullyFaithful_map {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Full] [F.Faithful] {W X Z P : C}
    {top : W ⟶ X} {left : W ⟶ Z} {right : X ⟶ P} {bot : Z ⟶ P} (hw : top ≫ right = left ≫ bot)
    (hp : IsPushout (F.map top) (F.map left) (F.map right) (F.map bot)) :
    IsPushout top left right bot := by
  have hcond (s : PushoutCocone top left) :
      F.map top ≫ F.map s.inl = F.map left ≫ F.map s.inr := by
    rw [← F.map_comp, s.condition, F.map_comp]
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hw
    (fun s ↦ F.preimage (hp.desc (F.map s.inl) (F.map s.inr) (hcond s)))
    (fun s ↦ F.map_injective (by simp)) (fun s ↦ F.map_injective (by simp))
    (fun s m hm₁ hm₂ ↦ F.map_injective <| hp.hom_ext
      (by rw [← F.map_comp, hm₁, F.map_preimage, hp.inl_desc])
      (by rw [← F.map_comp, hm₂, F.map_preimage, hp.inr_desc])))

private theorem cosetSemiring_add_one {Z : Type w} [CommSemiring Z] (e : Z) [he : Fact (e * e = e)]
    (hTop : ∀ z : Z, z + 1 = 1) (a : CosetSemiring e) : a + 1 = 1 :=
  Subtype.ext <| calc
    a.1 + e = e * a.1 + e * 1 := by rw [CosetSemiring.idem_mul_coe he.out a, mul_one]
    _ = e * (a.1 + 1) := (left_distrib e a.1 1).symm
    _ = e := by rw [hTop a.1, mul_one]

private theorem cosetSemiring_mul_self {Z : Type w} [CommSemiring Z] (e : Z) [Fact (e * e = e)]
    (hIdem : ∀ z : Z, z * z = z) (a : CosetSemiring e) : a * a = a :=
  Subtype.ext (hIdem a.1)

private theorem distribLattice_coset_pushout_decomp
    {X Y Z : Variety.ModelCat.{0, 0, w} distribLatticeVariety} (h : X ⨯ Y ⟶ Z) :
    ∃ (D₁ D₂ : Variety.ModelCat.{0, 0, w} distribLatticeVariety)
      (h₁ : X ⟶ D₁) (h₂ : Y ⟶ D₂) (q₁ : Z ⟶ D₁) (q₂ : Z ⟶ D₂),
      IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h h₁ q₁ ∧
      IsPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) h h₂ q₂ ∧
      Function.Bijective (fun z : Z.carrier ↦ (q₁.hom z, q₂.hom z)) := by
  let F := distribLatticeToCommSemiringFunctor.{w}
  let _ : CommSemiring X.carrier := commSemiringOfModelsDistribLatticeVariety X.models_variety
  let _ : CommSemiring Y.carrier := commSemiringOfModelsDistribLatticeVariety Y.models_variety
  let _ : CommSemiring Z.carrier := commSemiringOfModelsDistribLatticeVariety Z.models_variety
  have hZLat := models_latticeVariety_of_models_distribLatticeVariety Z.models_variety
  have hZTop : ∀ z : Z.carrier, z + 1 = 1 := latticeModels_sup_top hZLat
  have hZIdem : ∀ z : Z.carrier, z * z = z := latticeModels_inf_idem hZLat
  let iX := commSemiringIsoOfDistribLattice X
  let iY := commSemiringIsoOfDistribLattice Y
  let iZ := commSemiringIsoOfDistribLattice Z
  let Xcs := commSemiringModelObj X.carrier
  let Ycs := commSemiringModelObj Y.carrier
  let Zcs := commSemiringModelObj Z.carrier
  let pX : F.obj (X ⨯ Y) ⟶ Xcs := F.map (Limits.prod.fst : X ⨯ Y ⟶ X) ≫ iX.inv
  let pY : F.obj (X ⨯ Y) ⟶ Ycs := F.map (Limits.prod.snd : X ⨯ Y ⟶ Y) ≫ iY.inv
  let uXY : F.obj (X ⨯ Y) ⟶ (Xcs ⨯ Ycs : Variety.ModelCat.{0, 0, w} commSemiringVariety) :=
    Limits.prod.lift pX pY
  have huXY_equiv (z : (X ⨯ Y).carrier) :
      varietyProdEquiv Xcs Ycs (uXY.hom z) = varietyProdEquiv X Y z := by
    apply Prod.ext
    · rw [fst_varietyProdEquiv, fst_varietyProdEquiv]
      exact Quasivariety.ModelCat.congr_hom (Limits.prod.lift_fst pX pY) z
    · rw [snd_varietyProdEquiv, snd_varietyProdEquiv]
      exact Quasivariety.ModelCat.congr_hom (Limits.prod.lift_snd pX pY) z
  have _ : IsIso uXY := (Quasivariety.ModelCat.isIso_iff_bijective uXY).mpr
    ⟨fun a b hab ↦ (varietyProdEquiv X Y).injective
        ((huXY_equiv a).symm.trans ((congrArg (varietyProdEquiv Xcs Ycs) hab).trans
          (huXY_equiv b))),
      fun w ↦ let ⟨z, hz⟩ := (varietyProdEquiv X Y).surjective (varietyProdEquiv Xcs Ycs w)
        ⟨z, (varietyProdEquiv Xcs Ycs).injective ((huXY_equiv z).trans hz)⟩⟩
  let iXY : (Xcs ⨯ Ycs : Variety.ModelCat.{0, 0, w} commSemiringVariety) ≅ F.obj (X ⨯ Y) :=
    (asIso uXY).symm
  let hLatHom : X.carrier × Y.carrier →[latticeLanguage] Z.carrier :=
    h.hom.comp (varietyProdEquiv X Y).symm.toHom
  let hRing : X.carrier × Y.carrier →+* Z.carrier :=
    { toFun := hLatHom
      map_zero' := (congrArg hLatHom (Prod.ext
          (congrArg (X.str.funMap LatticeFunc.zero) (Subsingleton.elim Fin.elim0 _))
          (congrArg (Y.str.funMap LatticeFunc.zero) (Subsingleton.elim Fin.elim0 _)))).trans <|
        (hLatHom.map_fun LatticeFunc.zero Fin.elim0).trans
          (congrArg (Z.str.funMap LatticeFunc.zero) (Subsingleton.elim _ Fin.elim0))
      map_one' := (congrArg hLatHom (Prod.ext
          (congrArg (X.str.funMap LatticeFunc.one) (Subsingleton.elim Fin.elim0 _))
          (congrArg (Y.str.funMap LatticeFunc.one) (Subsingleton.elim Fin.elim0 _)))).trans <|
        (hLatHom.map_fun LatticeFunc.one Fin.elim0).trans
          (congrArg (Z.str.funMap LatticeFunc.one) (Subsingleton.elim _ Fin.elim0))
      map_add' := fun p q ↦ by
        have h1 : ![p.1, q.1] = Prod.fst ∘ ![p, q] := funext fun j ↦ by fin_cases j <;> rfl
        have h2 : ![p.2, q.2] = Prod.snd ∘ ![p, q] := funext fun j ↦ by fin_cases j <;> rfl
        have h3 : hLatHom ∘ ![p, q] = ![hLatHom p, hLatHom q] :=
          funext fun j ↦ by fin_cases j <;> rfl
        exact (congrArg hLatHom (Prod.ext (congrArg (X.str.funMap .sup) h1)
            (congrArg (Y.str.funMap .sup) h2))).trans
          ((hLatHom.map_fun .sup ![p, q]).trans (congrArg (Z.str.funMap .sup) h3))
      map_mul' := fun p q ↦ by
        have h1 : ![p.1, q.1] = Prod.fst ∘ ![p, q] := funext fun j ↦ by fin_cases j <;> rfl
        have h2 : ![p.2, q.2] = Prod.snd ∘ ![p, q] := funext fun j ↦ by fin_cases j <;> rfl
        have h3 : hLatHom ∘ ![p, q] = ![hLatHom p, hLatHom q] :=
          funext fun j ↦ by fin_cases j <;> rfl
        exact (congrArg hLatHom (Prod.ext (congrArg (X.str.funMap .inf) h1)
            (congrArg (Y.str.funMap .inf) h2))).trans
          ((hLatHom.map_fun .inf ![p, q]).trans (congrArg (Z.str.funMap .inf) h3)) }
  have hMapH : iXY.hom ≫ F.map h = commSemiringProdHom hRing ≫ iZ.hom := by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
    refine Quasivariety.ModelCat.hom_ext fun (z : (X ⨯ Y).carrier) ↦ ?_
    change h.hom z = (commSemiringProdHom hRing).hom (uXY.hom z)
    rw [commSemiringProdHom_apply]
    exact ((congrArg h.hom ((varietyProdEquiv X Y).symm_apply_apply z)).symm).trans
      (congrArg hRing (huXY_equiv z)).symm
  have hFst : iXY.hom ≫ F.map (Limits.prod.fst : X ⨯ Y ⟶ X) = Limits.prod.fst ≫ iX.hom := by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, ← Category.assoc,
      show uXY ≫ Limits.prod.fst = pX from Limits.prod.lift_fst pX pY]
    simp [pX]
  have hSnd : iXY.hom ≫ F.map (Limits.prod.snd : X ⨯ Y ⟶ Y) = Limits.prod.snd ≫ iY.hom := by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, ← Category.assoc,
      show uXY ≫ Limits.prod.snd = pY from Limits.prod.lift_snd pX pY]
    simp [pY]
  let D₁ := distribLatticeObjOfIdemTopCommSemiring (CosetSemiring (cosetIdemLeft hRing))
    (cosetSemiring_add_one _ hZTop) (cosetSemiring_mul_self _ hZIdem)
  let D₂ := distribLatticeObjOfIdemTopCommSemiring (CosetSemiring (cosetIdemRight hRing))
    (cosetSemiring_add_one _ hZTop) (cosetSemiring_mul_self _ hZIdem)
  let iD₁ := commSemiringIsoOfIdemTop (CosetSemiring (cosetIdemLeft hRing))
    (cosetSemiring_add_one _ hZTop) (cosetSemiring_mul_self _ hZIdem)
  let iD₂ := commSemiringIsoOfIdemTop (CosetSemiring (cosetIdemRight hRing))
    (cosetSemiring_add_one _ hZTop) (cosetSemiring_mul_self _ hZIdem)
  let h₁ : X ⟶ D₁ := F.preimage (iX.inv ≫ commSemiringModelHom (cosetHomLeft hRing) ≫ iD₁.hom)
  let q₁ : Z ⟶ D₁ := F.preimage (iZ.inv ≫ commSemiringModelHom (cosetProjLeft hRing) ≫ iD₁.hom)
  let h₂ : Y ⟶ D₂ := F.preimage (iY.inv ≫ commSemiringModelHom (cosetHomRight hRing) ≫ iD₂.hom)
  let q₂ : Z ⟶ D₂ := F.preimage (iZ.inv ≫ commSemiringModelHom (cosetProjRight hRing) ≫ iD₂.hom)
  have sqFL : IsPushout (F.map (Limits.prod.fst : X ⨯ Y ⟶ X)) (F.map h) (F.map h₁) (F.map q₁) :=
    (isPushout_commSemiring_coset_left hRing).of_iso iXY iX iZ iD₁ hFst.symm hMapH.symm
      (by simp [h₁]) (by simp [q₁])
  have sqFR : IsPushout (F.map (Limits.prod.snd : X ⨯ Y ⟶ Y)) (F.map h) (F.map h₂) (F.map q₂) :=
    (isPushout_commSemiring_coset_right hRing).of_iso iXY iY iZ iD₂ hSnd.symm hMapH.symm
      (by simp [h₂]) (by simp [q₂])
  have hq₁_val (z : Z.carrier) : q₁.hom z = cosetProjLeft hRing z :=
    (Quasivariety.ModelCat.congr_hom (F.map_preimage
      (iZ.inv ≫ commSemiringModelHom (cosetProjLeft hRing) ≫ iD₁.hom)) z).trans
      (commSemiringModelHom_apply (cosetProjLeft hRing) z)
  have hq₂_val (z : Z.carrier) : q₂.hom z = cosetProjRight hRing z :=
    (Quasivariety.ModelCat.congr_hom (F.map_preimage
      (iZ.inv ≫ commSemiringModelHom (cosetProjRight hRing) ≫ iD₂.hom)) z).trans
      (commSemiringModelHom_apply (cosetProjRight hRing) z)
  refine ⟨D₁, D₂, h₁, h₂, q₁, q₂,
    isPushout_of_fullyFaithful_map F
      (F.map_injective (by rw [F.map_comp, F.map_comp, sqFL.w])) sqFL,
    isPushout_of_fullyFaithful_map F
      (F.map_injective (by rw [F.map_comp, F.map_comp, sqFR.w])) sqFR, ?_⟩
  have hfun : (fun z : Z.carrier ↦ (q₁.hom z, q₂.hom z)) = (cosetProdEquiv hRing).symm := by
    funext z; rw [cosetProdEquiv_symm_apply]; exact Prod.ext (hq₁_val z) (hq₂_val z)
  rw [hfun]; exact (cosetProdEquiv hRing).symm.bijective

/-- The category `Variety.ModelCat distribLatticeVariety` (`DLat`) of bounded distributive lattices
is coextensive in every carrier universe `w`. -/
theorem isCoextensive_distribLatticeVariety :
    IsCoextensive (Variety.ModelCat.{0, 0, w} distribLatticeVariety) := by
  rw [isCoextensive_iff_coDisjoint_and_coUniversal]
  refine ⟨(hasCoDisjointProducts_iff_nonempty_closedTerm distribLatticeVariety).mpr
    ⟨latticeBotTerm⟩, (hasCoUniversalProducts_iff _).mpr ?_⟩
  rw [isRightCoextensive_iff]
  refine ⟨fun {X Y Z} h ↦ ?_, fun {X Y A' Z B'} f h g p₁ p₂ sq₁ sq₂ ↦ ?_⟩
  · obtain ⟨_, _, _, _, _, _, sqL, _, _⟩ := distribLattice_coset_pushout_decomp h
    exact sqL.hasPushout
  · obtain ⟨D₁, D₂, h₁, h₂, q₁, q₂, sqL, sqR, hbij⟩ := distribLattice_coset_pushout_decomp h
    let iA : D₁ ≅ A' := IsPushout.isoIsPushout _ _ sqL sq₁
    let iB : D₂ ≅ B' := IsPushout.isoIsPushout _ _ sqR sq₂
    have hiA : Function.Bijective iA.hom.hom :=
      (Quasivariety.ModelCat.isIso_iff_bijective iA.hom).mp inferInstance
    have hiB : Function.Bijective iB.hom.hom :=
      (Quasivariety.ModelCat.isIso_iff_bijective iB.hom).mp inferInstance
    rw [nonempty_isLimit_binaryFan_iff_bijective]
    have hfun : (fun z : Z.carrier ↦ (p₁.hom z, p₂.hom z)) =
        (Prod.map iA.hom.hom iB.hom.hom) ∘ (fun z : Z.carrier ↦ (q₁.hom z, q₂.hom z)) :=
      funext fun z ↦ Prod.ext
        (Quasivariety.ModelCat.congr_hom (IsPushout.inr_isoIsPushout_hom _ _ sqL sq₁) z).symm
        (Quasivariety.ModelCat.congr_hom (IsPushout.inr_isoIsPushout_hom _ _ sqR sq₂) z).symm
    rw [hfun]; exact (hiA.prodMap hiB).comp hbij

end BoundedDistribLattices

end Papers.arxiv_2104_12188

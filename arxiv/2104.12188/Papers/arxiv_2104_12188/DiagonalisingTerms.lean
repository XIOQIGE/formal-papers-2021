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

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Prod
public import Papers.arxiv_2104_12188.Defs

/-!
# Motivating Commutative Semiring Decomposition and Co-Disjoint Products in Varieties

First part of Section 2 of D. N. Broodryk, *Characterization of coextensive varieties of universal
algebras II* (`arXiv:2104.12188`), establishing the explicit binary product bridge on
`Variety.ModelCat V`, the motivating commutative semiring coset decomposition, and Proposition 2.1
characterizing co-disjoint products in varieties of universal algebras.

## Main declarations

* `Papers.arxiv_2104_12188.varietyProdObj`, `Papers.arxiv_2104_12188.varietyProdIso`,
  `Papers.arxiv_2104_12188.varietyProdEquiv`,
  `Papers.arxiv_2104_12188.nonempty_isLimit_binaryFan_iff_bijective`: explicit coordinatewise
  binary product model in `Variety.ModelCat V`.
* `Papers.arxiv_2104_12188.semiringLanguage`, `Papers.arxiv_2104_12188.commSemiringVariety`,
  `Papers.arxiv_2104_12188.CosetSemiring`, `Papers.arxiv_2104_12188.cosetProdEquiv`,
  `Papers.arxiv_2104_12188.isRightCoextensive_commSemiringVariety`,
  `Papers.arxiv_2104_12188.hasCoUniversalProducts_commSemiringVariety`: motivating variety of
  commutative semirings and orthogonal-idempotent coset product decomposition.
* `Papers.arxiv_2104_12188.hasCoDisjointProducts_iff_nonempty_closedTerm`,
  `Papers.arxiv_2104_12188.hasCoDisjointProducts_commSemiringVariety`: Proposition 2.1,
  characterizing co-disjoint products in `Variety.ModelCat V` via existence of a closed term.

## Source correspondence

* `coextensive.tex` (`arXiv:2104.12188`, `v1`):
  - Section 2 (`coextensive.tex:239–275`, Diagram 4): `commSemiringVariety`, `CosetSemiring`,
    `cosetProdEquiv`, `isPushout_commSemiring_coset_left`, `isPushout_commSemiring_coset_right`,
    `isRightCoextensive_commSemiringVariety`, `hasCoUniversalProducts_commSemiringVariety`.
  - Proposition 2.1 (`coextensive.tex:277–281`): `hasCoDisjointProducts_iff_nonempty_closedTerm`,
    `hasCoDisjointProducts_commSemiringVariety`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3 items).
-/

public section

namespace Papers.arxiv_2104_12188

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

/-! ### Explicit Binary Products in `Variety.ModelCat` -/

section BinaryProductBridge

universe u v w

variable {L : Language.{u, v}} {V : L.Variety}

/-- Explicit binary product object `A × B` in `Variety.ModelCat.{u, v, w} V` whose underlying
carrier is definitionally `A.carrier × B.carrier`. -/
abbrev varietyProdObj (A B : Variety.ModelCat.{u, v, w} V) : Variety.ModelCat.{u, v, w} V :=
  ⟨A.carrier × B.carrier, A.models.prod B.models⟩

/-- First projection `varietyProdObj A B ⟶ A` in `Variety.ModelCat V`. -/
def varietyProdFst (A B : Variety.ModelCat.{u, v, w} V) : varietyProdObj A B ⟶ A :=
  Quasivariety.ModelCat.ofHom (Language.Hom.fst L A.carrier B.carrier)

/-- Second projection `varietyProdObj A B ⟶ B` in `Variety.ModelCat V`. -/
def varietyProdSnd (A B : Variety.ModelCat.{u, v, w} V) : varietyProdObj A B ⟶ B :=
  Quasivariety.ModelCat.ofHom (Language.Hom.snd L A.carrier B.carrier)

/-- Pairing morphism `Z ⟶ varietyProdObj A B` induced by `p₁ : Z ⟶ A` and `p₂ : Z ⟶ B`. -/
def varietyProdLift {Z A B : Variety.ModelCat.{u, v, w} V} (p₁ : Z ⟶ A) (p₂ : Z ⟶ B) :
    Z ⟶ varietyProdObj A B :=
  Quasivariety.ModelCat.ofHom (p₁.hom.prod p₂.hom)

/-- `(varietyProdObj A B, varietyProdFst A B, varietyProdSnd A B)` is a binary product limit cone
in `Variety.ModelCat.{u, v, w} V`. -/
def varietyProdIsLimit (A B : Variety.ModelCat.{u, v, w} V) :
    IsLimit (BinaryFan.mk (varietyProdFst A B) (varietyProdSnd A B)) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ varietyProdLift f g)
    (fun _ _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
    (fun _ _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
    (fun _ _ _ hm₁ hm₂ ↦ Quasivariety.ModelCat.hom_ext fun z ↦
      Prod.ext (Quasivariety.ModelCat.congr_hom hm₁ z) (Quasivariety.ModelCat.congr_hom hm₂ z))

/-- Canonical categorical isomorphism `(A ⨯ B) ≅ varietyProdObj A B` in `Variety.ModelCat V`. -/
noncomputable def varietyProdIso (A B : Variety.ModelCat.{u, v, w} V) :
    (A ⨯ B : Variety.ModelCat.{u, v, w} V) ≅ varietyProdObj A B where
  hom := varietyProdLift (Limits.prod.fst : A ⨯ B ⟶ A) (Limits.prod.snd : A ⨯ B ⟶ B)
  inv := Limits.prod.lift (varietyProdFst A B) (varietyProdSnd A B)
  hom_inv_id := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, Limits.prod.lift_fst, Category.id_comp]
      exact Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
    · rw [Category.assoc, Limits.prod.lift_snd, Category.id_comp]
      exact Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
  inv_hom_id := Quasivariety.ModelCat.hom_ext fun p ↦ Prod.ext
    (Quasivariety.ModelCat.congr_hom
      (Limits.prod.lift_fst (varietyProdFst A B) (varietyProdSnd A B)) p)
    (Quasivariety.ModelCat.congr_hom
      (Limits.prod.lift_snd (varietyProdFst A B) (varietyProdSnd A B)) p)

/-- Canonical `L`-isomorphism `(A ⨯ B).carrier ≃[L] A.carrier × B.carrier` induced by binary
product projections in `Variety.ModelCat V`. -/
noncomputable def varietyProdEquiv (A B : Variety.ModelCat.{u, v, w} V) :
    ((A ⨯ B : Variety.ModelCat.{u, v, w} V)).carrier ≃[L] (A.carrier × B.carrier) :=
  Quasivariety.ModelCat.equivOfIso (varietyProdIso A B)

/-- First coordinate of `varietyProdEquiv A B z` equals `Limits.prod.fst.hom z`. -/
@[simp, grind =]
theorem fst_varietyProdEquiv (A B : Variety.ModelCat.{u, v, w} V)
    (z : ((A ⨯ B : Variety.ModelCat.{u, v, w} V)).carrier) :
    (varietyProdEquiv A B z).1 = (Limits.prod.fst : A ⨯ B ⟶ A).hom z := by
  rfl

/-- Second coordinate of `varietyProdEquiv A B z` equals `Limits.prod.snd.hom z`. -/
@[simp, grind =]
theorem snd_varietyProdEquiv (A B : Variety.ModelCat.{u, v, w} V)
    (z : ((A ⨯ B : Variety.ModelCat.{u, v, w} V)).carrier) :
    (varietyProdEquiv A B z).2 = (Limits.prod.snd : A ⨯ B ⟶ B).hom z := by
  rfl

/-- Applying `Limits.prod.fst.hom` to `(varietyProdEquiv A B).symm p` recovers `p.1`. -/
@[simp, grind =]
theorem fst_varietyProdEquiv_symm (A B : Variety.ModelCat.{u, v, w} V)
    (p : A.carrier × B.carrier) :
    (Limits.prod.fst : A ⨯ B ⟶ A).hom ((varietyProdEquiv A B).symm p) = p.1 :=
  Quasivariety.ModelCat.congr_hom
    (Limits.prod.lift_fst (varietyProdFst A B) (varietyProdSnd A B)) p

/-- Applying `Limits.prod.snd.hom` to `(varietyProdEquiv A B).symm p` recovers `p.2`. -/
@[simp, grind =]
theorem snd_varietyProdEquiv_symm (A B : Variety.ModelCat.{u, v, w} V)
    (p : A.carrier × B.carrier) :
    (Limits.prod.snd : A ⨯ B ⟶ B).hom ((varietyProdEquiv A B).symm p) = p.2 :=
  Quasivariety.ModelCat.congr_hom
    (Limits.prod.lift_snd (varietyProdFst A B) (varietyProdSnd A B)) p

/-- Over an algebraic language, a binary fan `(p₁ : Z ⟶ A, p₂ : Z ⟶ B)` in `Variety.ModelCat V` is
a limit cone if and only if `z ↦ (p₁ z, p₂ z)` is bijective onto `A × B`. -/
theorem nonempty_isLimit_binaryFan_iff_bijective [L.IsAlgebraic]
    {Z A B : Variety.ModelCat.{u, v, w} V} (p₁ : Z ⟶ A) (p₂ : Z ⟶ B) :
    Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) ↔
      Function.Bijective (fun z : Z.carrier ↦ (p₁.hom z, p₂.hom z)) := by
  have hiff := Quasivariety.ModelCat.isIso_iff_bijective (varietyProdLift p₁ p₂)
  change IsIso (varietyProdLift p₁ p₂) ↔
    Function.Bijective (fun z : Z.carrier ↦ (p₁.hom z, p₂.hom z)) at hiff
  rw [← hiff]
  refine ⟨fun ⟨hL⟩ ↦ ?_, fun hIso ↦ ?_⟩
  · let e : Z ≅ varietyProdObj A B := hL.conePointUniqueUpToIso (varietyProdIsLimit A B)
    have h₁ : e.hom ≫ varietyProdFst A B = p₁ :=
      hL.conePointUniqueUpToIso_hom_comp (varietyProdIsLimit A B) ⟨WalkingPair.left⟩
    have h₂ : e.hom ≫ varietyProdSnd A B = p₂ :=
      hL.conePointUniqueUpToIso_hom_comp (varietyProdIsLimit A B) ⟨WalkingPair.right⟩
    have heq : varietyProdLift p₁ p₂ = e.hom := Quasivariety.ModelCat.hom_ext fun z ↦
      Prod.ext (Quasivariety.ModelCat.congr_hom h₁ z).symm
        (Quasivariety.ModelCat.congr_hom h₂ z).symm
    rw [heq]
    infer_instance
  · let e : Z ≅ varietyProdObj A B := asIso (varietyProdLift p₁ p₂)
    exact ⟨BinaryFan.IsLimit.mk _
      (fun f g ↦ varietyProdLift f g ≫ e.inv)
      (fun f g ↦ Quasivariety.ModelCat.hom_ext fun t ↦ by
        have h := Quasivariety.ModelCat.congr_hom e.inv_hom_id (f.hom t, g.hom t)
        exact congrArg Prod.fst h)
      (fun f g ↦ Quasivariety.ModelCat.hom_ext fun t ↦ by
        have h := Quasivariety.ModelCat.congr_hom e.inv_hom_id (f.hom t, g.hom t)
        exact congrArg Prod.snd h)
      (fun f g m hm₁ hm₂ ↦ by
        have hm : m ≫ e.hom = varietyProdLift f g := Quasivariety.ModelCat.hom_ext fun t ↦
          Prod.ext (Quasivariety.ModelCat.congr_hom hm₁ t)
            (Quasivariety.ModelCat.congr_hom hm₂ t)
        calc
          m = m ≫ 𝟙 Z := Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
          _ = m ≫ (e.hom ≫ e.inv) := by rw [e.hom_inv_id]
          _ = (m ≫ e.hom) ≫ e.inv := (Category.assoc m e.hom e.inv).symm
          _ = varietyProdLift f g ≫ e.inv := by rw [hm])⟩

end BinaryProductBridge

/-! ### Motivating Variety of Commutative Semirings and Coset Decomposition -/

section CommSemiringCoset

universe w

/-- Function symbols for the algebraic language of semirings (`0`, `1`, `+`, `*`). -/
inductive SemiringFunc : ℕ → Type
  /-- Nullary additive identity symbol `0`. -/
  | zero : SemiringFunc 0
  /-- Nullary multiplicative identity symbol `1`. -/
  | one : SemiringFunc 0
  /-- Binary addition symbol `+`. -/
  | add : SemiringFunc 2
  /-- Binary multiplication symbol `*`. -/
  | mul : SemiringFunc 2

/-- Algebraic first-order language of semirings with constants `0, 1` and binary `+`, `*`. -/
abbrev semiringLanguage : Language.{0, 0} := ⟨SemiringFunc, fun _ ↦ PEmpty⟩

/-- Definitional unfolding of `semiringLanguage`. -/
theorem semiringLanguage_def : semiringLanguage = ⟨SemiringFunc, fun _ ↦ PEmpty⟩ := by
  rfl

/-- `semiringLanguage` is an algebraic language (empty relation signature). -/
instance instIsAlgebraicSemiringLanguage : semiringLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- Constant term `0` in `semiringLanguage.Term α`. -/
def semiringZeroTerm {α : Type*} : semiringLanguage.Term α :=
  Term.func (L := semiringLanguage) SemiringFunc.zero Fin.elim0

theorem semiringZeroTerm_def {α : Type*} :
    (semiringZeroTerm : semiringLanguage.Term α) =
      Term.func (L := semiringLanguage) SemiringFunc.zero Fin.elim0 := by
  rfl

/-- Constant term `1` in `semiringLanguage.Term α`. -/
def semiringOneTerm {α : Type*} : semiringLanguage.Term α :=
  Term.func (L := semiringLanguage) SemiringFunc.one Fin.elim0

theorem semiringOneTerm_def {α : Type*} :
    (semiringOneTerm : semiringLanguage.Term α) =
      Term.func (L := semiringLanguage) SemiringFunc.one Fin.elim0 := by
  rfl

/-- Binary addition term `a + b` in `semiringLanguage.Term α`. -/
def semiringAddTerm {α : Type*} (a b : semiringLanguage.Term α) : semiringLanguage.Term α :=
  Term.func (L := semiringLanguage) SemiringFunc.add ![a, b]

theorem semiringAddTerm_def {α : Type*} (a b : semiringLanguage.Term α) :
    semiringAddTerm a b = Term.func (L := semiringLanguage) SemiringFunc.add ![a, b] := by
  rfl

/-- Binary multiplication term `a * b` in `semiringLanguage.Term α`. -/
def semiringMulTerm {α : Type*} (a b : semiringLanguage.Term α) : semiringLanguage.Term α :=
  Term.func (L := semiringLanguage) SemiringFunc.mul ![a, b]

theorem semiringMulTerm_def {α : Type*} (a b : semiringLanguage.Term α) :
    semiringMulTerm a b = Term.func (L := semiringLanguage) SemiringFunc.mul ![a, b] := by
  rfl

/-- Realizing `semiringZeroTerm` evaluates `SemiringFunc.zero` on `Fin.elim0`. -/
@[simp, grind =]
theorem realize_semiringZeroTerm {M : Type*} [semiringLanguage.Structure M]
    {α : Type*} (v : α → M) :
    (semiringZeroTerm : semiringLanguage.Term α).realize v =
      Structure.funMap (L := semiringLanguage) SemiringFunc.zero Fin.elim0 := by
  change Structure.funMap (L := semiringLanguage) SemiringFunc.zero _ = _
  exact congrArg _ (Subsingleton.elim _ _)

/-- Realizing `semiringOneTerm` evaluates `SemiringFunc.one` on `Fin.elim0`. -/
@[simp, grind =]
theorem realize_semiringOneTerm {M : Type*} [semiringLanguage.Structure M]
    {α : Type*} (v : α → M) :
    (semiringOneTerm : semiringLanguage.Term α).realize v =
      Structure.funMap (L := semiringLanguage) SemiringFunc.one Fin.elim0 := by
  change Structure.funMap (L := semiringLanguage) SemiringFunc.one _ = _
  exact congrArg _ (Subsingleton.elim _ _)

/-- Realizing `semiringAddTerm a b` evaluates `SemiringFunc.add` on `![a.realize v, b.realize v]`.
-/
@[simp, grind =]
theorem realize_semiringAddTerm {M : Type*} [semiringLanguage.Structure M]
    {α : Type*} (a b : semiringLanguage.Term α) (v : α → M) :
    (semiringAddTerm a b).realize v =
      Structure.funMap (L := semiringLanguage) SemiringFunc.add ![a.realize v, b.realize v] := by
  change Structure.funMap (L := semiringLanguage) SemiringFunc.add
      (fun j : Fin 2 ↦ (![a, b] j).realize v) = _
  congr 1; funext j; fin_cases j <;> rfl

/-- Realizing `semiringMulTerm a b` evaluates `SemiringFunc.mul` on `![a.realize v, b.realize v]`.
-/
@[simp, grind =]
theorem realize_semiringMulTerm {M : Type*} [semiringLanguage.Structure M]
    {α : Type*} (a b : semiringLanguage.Term α) (v : α → M) :
    (semiringMulTerm a b).realize v =
      Structure.funMap (L := semiringLanguage) SemiringFunc.mul ![a.realize v, b.realize v] := by
  change Structure.funMap (L := semiringLanguage) SemiringFunc.mul
      (fun j : Fin 2 ↦ (![a, b] j).realize v) = _
  congr 1; funext j; fin_cases j <;> rfl

/-- Enumeration of the defining equational axioms of commutative semirings. -/
inductive CommSemiringAxiom : Type
  /-- Associativity of addition `(x + y) + z ≈ x + (y + z)`. -/ | addAssoc
  /-- Commutativity of addition `x + y ≈ y + x`. -/ | addComm
  /-- Left additive identity `0 + x ≈ x`. -/ | zeroAdd
  /-- Right additive identity `x + 0 ≈ x`. -/ | addZero
  /-- Associativity of multiplication `(x * y) * z ≈ x * (y * z)`. -/ | mulAssoc
  /-- Commutativity of multiplication `x * y ≈ y * x`. -/ | mulComm
  /-- Left multiplicative identity `1 * x ≈ x`. -/ | oneMul
  /-- Right multiplicative identity `x * 1 ≈ x`. -/ | mulOne
  /-- Left distributivity `x * (y + z) ≈ x * y + x * z`. -/ | leftDistrib
  /-- Right distributivity `(x + y) * z ≈ x * z + y * z`. -/ | rightDistrib
  /-- Left annihilation by zero `0 * x ≈ 0`. -/ | zeroMul
  /-- Right annihilation by zero `x * 0 ≈ 0`. -/ | mulZero

/-- Finitary `semiringLanguage` equation attached to each `CommSemiringAxiom`. -/
def CommSemiringAxiom.toFinEquation : CommSemiringAxiom → semiringLanguage.FinEquation
  | .addAssoc => ⟨3, semiringAddTerm (semiringAddTerm (.var 0) (.var 1)) (.var 2),
      semiringAddTerm (.var 0) (semiringAddTerm (.var 1) (.var 2))⟩
  | .addComm => ⟨2, semiringAddTerm (.var 0) (.var 1), semiringAddTerm (.var 1) (.var 0)⟩
  | .zeroAdd => ⟨1, semiringAddTerm semiringZeroTerm (.var 0), .var 0⟩
  | .addZero => ⟨1, semiringAddTerm (.var 0) semiringZeroTerm, .var 0⟩
  | .mulAssoc => ⟨3, semiringMulTerm (semiringMulTerm (.var 0) (.var 1)) (.var 2),
      semiringMulTerm (.var 0) (semiringMulTerm (.var 1) (.var 2))⟩
  | .mulComm => ⟨2, semiringMulTerm (.var 0) (.var 1), semiringMulTerm (.var 1) (.var 0)⟩
  | .oneMul => ⟨1, semiringMulTerm semiringOneTerm (.var 0), .var 0⟩
  | .mulOne => ⟨1, semiringMulTerm (.var 0) semiringOneTerm, .var 0⟩
  | .leftDistrib => ⟨3, semiringMulTerm (.var 0) (semiringAddTerm (.var 1) (.var 2)),
      semiringAddTerm (semiringMulTerm (.var 0) (.var 1)) (semiringMulTerm (.var 0) (.var 2))⟩
  | .rightDistrib => ⟨3, semiringMulTerm (semiringAddTerm (.var 0) (.var 1)) (.var 2),
      semiringAddTerm (semiringMulTerm (.var 0) (.var 2)) (semiringMulTerm (.var 1) (.var 2))⟩
  | .zeroMul => ⟨1, semiringMulTerm semiringZeroTerm (.var 0), semiringZeroTerm⟩
  | .mulZero => ⟨1, semiringMulTerm (.var 0) semiringZeroTerm, semiringZeroTerm⟩

/-- The equational variety `CSemiRing` of commutative semirings (`coextensive.tex:239`). -/
def commSemiringVariety : semiringLanguage.Variety :=
  ⟨Set.range CommSemiringAxiom.toFinEquation⟩

/-- Definitional unfolding of `commSemiringVariety`. -/
theorem commSemiringVariety_def :
    commSemiringVariety = ⟨Set.range CommSemiringAxiom.toFinEquation⟩ := by
  rfl

/-- Canonical `semiringLanguage`-structure induced by a `CommSemiring` instance. -/
@[instance_reducible]
def semiringStructureOfCommSemiring (M : Type w) [CommSemiring M] :
    semiringLanguage.Structure M where
  funMap {n} f x := match n, f with
    | 0, .zero => 0
    | 0, .one => 1
    | 2, .add => x 0 + x 1
    | 2, .mul => x 0 * x 1
  RelMap r _ := PEmpty.elim r

/-- Definitional unfolding of `semiringStructureOfCommSemiring`. -/
theorem semiringStructureOfCommSemiring_def (M : Type w) [CommSemiring M] :
    semiringStructureOfCommSemiring M =
      ⟨fun {n} f x ↦ match n, f with
        | 0, .zero => 0 | 0, .one => 1 | 2, .add => x 0 + x 1 | 2, .mul => x 0 * x 1,
        fun r _ ↦ PEmpty.elim r⟩ := by
  rfl

/-- Evaluating `SemiringFunc.zero` in `semiringStructureOfCommSemiring M` returns `0`. -/
@[simp, grind =]
theorem semiringStructureOfCommSemiring_zero (M : Type w) [CommSemiring M] (x : Fin 0 → M) :
    (semiringStructureOfCommSemiring M).funMap SemiringFunc.zero x = 0 := by
  rfl

/-- Evaluating `SemiringFunc.one` in `semiringStructureOfCommSemiring M` returns `1`. -/
@[simp, grind =]
theorem semiringStructureOfCommSemiring_one (M : Type w) [CommSemiring M] (x : Fin 0 → M) :
    (semiringStructureOfCommSemiring M).funMap SemiringFunc.one x = 1 := by
  rfl

/-- Evaluating `SemiringFunc.add` in `semiringStructureOfCommSemiring M` returns `x 0 + x 1`. -/
@[simp, grind =]
theorem semiringStructureOfCommSemiring_add (M : Type w) [CommSemiring M] (x : Fin 2 → M) :
    (semiringStructureOfCommSemiring M).funMap SemiringFunc.add x = x 0 + x 1 := by
  rfl

/-- Evaluating `SemiringFunc.mul` in `semiringStructureOfCommSemiring M` returns `x 0 * x 1`. -/
@[simp, grind =]
theorem semiringStructureOfCommSemiring_mul (M : Type w) [CommSemiring M] (x : Fin 2 → M) :
    (semiringStructureOfCommSemiring M).funMap SemiringFunc.mul x = x 0 * x 1 := by
  rfl

/-- Every `CommSemiring` models `commSemiringVariety` via `semiringStructureOfCommSemiring`. -/
theorem models_commSemiringVariety_of_commSemiring (M : Type w) [CommSemiring M] :
    @Variety.Models semiringLanguage commSemiringVariety M (semiringStructureOfCommSemiring M) := by
  let _ : semiringLanguage.Structure M := semiringStructureOfCommSemiring M
  rintro _ ⟨ax, rfl⟩
  cases ax <;> rw [CommSemiringAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v
  · exact add_assoc (v 0) (v 1) (v 2)
  · exact add_comm (v 0) (v 1)
  · exact zero_add (v 0)
  · exact add_zero (v 0)
  · exact mul_assoc (v 0) (v 1) (v 2)
  · exact mul_comm (v 0) (v 1)
  · exact one_mul (v 0)
  · exact mul_one (v 0)
  · exact left_distrib (v 0) (v 1) (v 2)
  · exact right_distrib (v 0) (v 1) (v 2)
  · exact zero_mul (v 0)
  · exact mul_zero (v 0)

/-- Reconstruct a Mathlib `CommSemiring` structure from a model of `commSemiringVariety`. -/
@[instance_reducible]
def commSemiringOfModels {M : Type w} [semiringLanguage.Structure M]
    (hM : commSemiringVariety.Models M) : CommSemiring M :=
  let z0 : M := Structure.funMap (L := semiringLanguage) SemiringFunc.zero Fin.elim0
  let o1 : M := Structure.funMap (L := semiringLanguage) SemiringFunc.one Fin.elim0
  let addOp (a b : M) : M := Structure.funMap (L := semiringLanguage) SemiringFunc.add ![a, b]
  let mulOp (a b : M) : M := Structure.funMap (L := semiringLanguage) SemiringFunc.mul ![a, b]
  let _ : Zero M := ⟨z0⟩
  let _ : One M := ⟨o1⟩
  let _ : Add M := ⟨addOp⟩
  let _ : Mul M := ⟨mulOp⟩
  have hax (ax : CommSemiringAxiom) := satisfiesEquation_iff.mp (hM ax.toFinEquation ⟨ax, rfl⟩)
  { zero := z0, one := o1, add := addOp, mul := mulOp, nsmul := nsmulRec, npow := npowRec
    add_assoc a b c := by
      have h := hax .addAssoc ![a, b, c]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringAddTerm,
        Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      exact h
    add_comm a b := by
      have h := hax .addComm ![a, b]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringAddTerm,
        Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h
    zero_add a := by
      have h := hax .zeroAdd ![a]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringAddTerm,
        realize_semiringZeroTerm, Term.realize_var, Matrix.cons_val_zero] at h
      exact h
    add_zero a := by
      have h := hax .addZero ![a]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringAddTerm,
        realize_semiringZeroTerm, Term.realize_var, Matrix.cons_val_zero] at h
      exact h
    mul_assoc a b c := by
      have h := hax .mulAssoc ![a, b, c]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringMulTerm,
        Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      exact h
    mul_comm a b := by
      have h := hax .mulComm ![a, b]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringMulTerm,
        Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h
    one_mul a := by
      have h := hax .oneMul ![a]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringMulTerm,
        realize_semiringOneTerm, Term.realize_var, Matrix.cons_val_zero] at h
      exact h
    mul_one a := by
      have h := hax .mulOne ![a]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringMulTerm,
        realize_semiringOneTerm, Term.realize_var, Matrix.cons_val_zero] at h
      exact h
    left_distrib a b c := by
      have h := hax .leftDistrib ![a, b, c]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringMulTerm,
        realize_semiringAddTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h
      exact h
    right_distrib a b c := by
      have h := hax .rightDistrib ![a, b, c]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringMulTerm,
        realize_semiringAddTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h
      exact h
    zero_mul a := by
      have h := hax .zeroMul ![a]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringMulTerm,
        realize_semiringZeroTerm, Term.realize_var, Matrix.cons_val_zero] at h
      exact h
    mul_zero a := by
      have h := hax .mulZero ![a]
      simp only [CommSemiringAxiom.toFinEquation, Fin.isValue, realize_semiringMulTerm,
        realize_semiringZeroTerm, Term.realize_var, Matrix.cons_val_zero] at h
      exact h }

private theorem semiringStructure_commSemiringOfModels_eq {M : Type w}
    [str : semiringLanguage.Structure M] (hM : commSemiringVariety.Models M) :
    @semiringStructureOfCommSemiring M (commSemiringOfModels hM) = str := by
  apply Language.Structure.ext
  · funext n f x
    cases f
    · exact congrArg (str.funMap SemiringFunc.zero) (Subsingleton.elim _ _)
    · exact congrArg (str.funMap SemiringFunc.one) (Subsingleton.elim _ _)
    · exact congrArg (str.funMap SemiringFunc.add) (funext fun j ↦ by fin_cases j <;> rfl)
    · exact congrArg (str.funMap SemiringFunc.mul) (funext fun j ↦ by fin_cases j <;> rfl)
  · funext _ r; exact PEmpty.elim r

/-- Round-trip bridge: a `semiringLanguage`-structure on `M` models `commSemiringVariety` if and
only if it arises from a `CommSemiring M` instance via `semiringStructureOfCommSemiring`. -/
theorem models_commSemiringVariety_iff {M : Type w} [str : semiringLanguage.Structure M] :
    commSemiringVariety.Models M ↔
      ∃ inst : CommSemiring M, @semiringStructureOfCommSemiring M inst = str :=
  ⟨fun hM ↦ ⟨commSemiringOfModels hM, semiringStructure_commSemiringOfModels_eq hM⟩,
    fun ⟨inst, hstr⟩ ↦ hstr ▸ @models_commSemiringVariety_of_commSemiring M inst⟩

/-- Convert a `RingHom` `M →+* N` between commutative semirings into a `semiringLanguage`
homomorphism. -/
def semiringLangHomOfRingHom {M N : Type*} [CommSemiring M] [CommSemiring N] (f : M →+* N) :
    @Language.Hom semiringLanguage M N
      (semiringStructureOfCommSemiring M) (semiringStructureOfCommSemiring N) :=
  let _ : semiringLanguage.Structure M := semiringStructureOfCommSemiring M
  let _ : semiringLanguage.Structure N := semiringStructureOfCommSemiring N
  { toFun := f
    map_fun' := fun {n} op x ↦ by
      cases op
      · exact f.map_zero
      · exact f.map_one
      · exact f.map_add (x 0) (x 1)
      · exact f.map_mul (x 0) (x 1)
    map_rel' := fun r _ _ ↦ PEmpty.elim r }

/-- Convert a `semiringLanguage` homomorphism between commutative semirings into a `RingHom`. -/
def ringHomOfSemiringLangHom {M N : Type*} [CommSemiring M] [CommSemiring N]
    (f : @Language.Hom semiringLanguage M N
      (semiringStructureOfCommSemiring M) (semiringStructureOfCommSemiring N)) :
    M →+* N :=
  let _ : semiringLanguage.Structure M := semiringStructureOfCommSemiring M
  let _ : semiringLanguage.Structure N := semiringStructureOfCommSemiring N
  { toFun := f
    map_zero' := f.map_fun SemiringFunc.zero Fin.elim0
    map_one' := f.map_fun SemiringFunc.one Fin.elim0
    map_add' := fun x y ↦ f.map_fun SemiringFunc.add ![x, y]
    map_mul' := fun x y ↦ f.map_fun SemiringFunc.mul ![x, y] }

/-- First idempotent `e₁ = h(1, 0)` induced by `h : X × Y →+* Z` (`coextensive.tex:239`). -/
abbrev cosetIdemLeft {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : Z :=
  h (1, 0)

/-- Second idempotent `e₂ = h(0, 1)` induced by `h : X × Y →+* Z` (`coextensive.tex:239`). -/
abbrev cosetIdemRight {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : Z :=
  h (0, 1)

/-- Partition of unity `e₁ + e₂ = 1` (`coextensive.tex:242`). -/
theorem cosetIdem_add_eq_one {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : cosetIdemLeft h + cosetIdemRight h = 1 := by
  rw [cosetIdemLeft, cosetIdemRight, ← h.map_add,
    show ((1, 0) + (0, 1) : X × Y) = 1 by ext <;> simp, h.map_one]

/-- Orthogonality `e₁ * e₂ = 0` (`coextensive.tex:243`). -/
theorem cosetIdem_mul_eq_zero {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : cosetIdemLeft h * cosetIdemRight h = 0 := by
  rw [cosetIdemLeft, cosetIdemRight, ← h.map_mul,
    show ((1, 0) * (0, 1) : X × Y) = 0 by ext <;> simp, h.map_zero]

/-- Idempotency `e₁ * e₁ = e₁` (`coextensive.tex:244`). -/
theorem cosetIdemLeft_idem {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : cosetIdemLeft h * cosetIdemLeft h = cosetIdemLeft h := by
  rw [cosetIdemLeft, ← h.map_mul]; simp

/-- Idempotency `e₂ * e₂ = e₂` (`coextensive.tex:245`). -/
theorem cosetIdemRight_idem {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : cosetIdemRight h * cosetIdemRight h = cosetIdemRight h := by
  rw [cosetIdemRight, ← h.map_mul]; simp

/-- The coset carrier `eZ = {e * w | w ∈ Z}` of an element `e : Z` (`coextensive.tex:248`). -/
abbrev CosetSemiring {Z : Type*} [CommSemiring Z] (e : Z) : Type _ :=
  {z : Z // ∃ w : Z, z = e * w}

/-- Every element of `CosetSemiring e` for an idempotent `e` satisfies `e * a.1 = a.1`. -/
theorem CosetSemiring.idem_mul_coe {Z : Type*} [CommSemiring Z] {e : Z} (he : e * e = e)
    (a : CosetSemiring e) : e * a.1 = a.1 := by
  rcases a with ⟨_, w, rfl⟩; rw [← mul_assoc, he]

/-- `CommSemiring` structure on `CosetSemiring e` for any idempotent `e * e = e`, keeping the
addition, multiplication, and `0` of `Z` while setting the multiplicative identity to `e`
(`coextensive.tex:248`). -/
instance instCommSemiringCosetSemiring {Z : Type*} [CommSemiring Z] (e : Z)
    [he : Fact (e * e = e)] : CommSemiring (CosetSemiring e) :=
  let z0 : CosetSemiring e := ⟨0, 0, (mul_zero e).symm⟩
  let o1 : CosetSemiring e := ⟨e, 1, (mul_one e).symm⟩
  let addOp (a b : CosetSemiring e) : CosetSemiring e :=
    ⟨a.1 + b.1, by
      rcases a with ⟨_, w₁, rfl⟩; rcases b with ⟨_, w₂, rfl⟩
      exact ⟨w₁ + w₂, (left_distrib e w₁ w₂).symm⟩⟩
  let mulOp (a b : CosetSemiring e) : CosetSemiring e :=
    ⟨a.1 * b.1, by rcases a with ⟨_, w₁, rfl⟩; exact ⟨w₁ * b.1, mul_assoc e w₁ b.1⟩⟩
  let _ : Zero (CosetSemiring e) := ⟨z0⟩
  let _ : One (CosetSemiring e) := ⟨o1⟩
  let _ : Add (CosetSemiring e) := ⟨addOp⟩
  let _ : Mul (CosetSemiring e) := ⟨mulOp⟩
  { zero := z0, one := o1, add := addOp, mul := mulOp, nsmul := nsmulRec, npow := npowRec
    add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
    add_comm a b := Subtype.ext (add_comm a.1 b.1)
    zero_add a := Subtype.ext (zero_add a.1)
    add_zero a := Subtype.ext (add_zero a.1)
    mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
    mul_comm a b := Subtype.ext (mul_comm a.1 b.1)
    one_mul a := Subtype.ext (CosetSemiring.idem_mul_coe he.out a)
    mul_one a := Subtype.ext ((mul_comm a.1 e).trans (CosetSemiring.idem_mul_coe he.out a))
    left_distrib a b c := Subtype.ext (left_distrib a.1 b.1 c.1)
    right_distrib a b c := Subtype.ext (right_distrib a.1 b.1 c.1)
    zero_mul a := Subtype.ext (zero_mul a.1)
    mul_zero a := Subtype.ext (mul_zero a.1) }

/-- Underlying value of `0 : CosetSemiring e` is `0 : Z`. -/
theorem CosetSemiring.coe_zero {Z : Type*} [CommSemiring Z] (e : Z) [Fact (e * e = e)] :
    (0 : CosetSemiring e).1 = 0 := by rfl

/-- Underlying value of `1 : CosetSemiring e` is the idempotent `e : Z`. -/
theorem CosetSemiring.coe_one {Z : Type*} [CommSemiring Z] (e : Z) [Fact (e * e = e)] :
    (1 : CosetSemiring e).1 = e := by rfl

/-- Underlying value of `a + b` in `CosetSemiring e` is `a.1 + b.1`. -/
@[simp, grind =]
theorem CosetSemiring.coe_add {Z : Type*} [CommSemiring Z] (e : Z) [Fact (e * e = e)]
    (a b : CosetSemiring e) : (a + b : CosetSemiring e).1 = a.1 + b.1 := by rfl

/-- Underlying value of `a * b` in `CosetSemiring e` is `a.1 * b.1`. -/
@[simp, grind =]
theorem CosetSemiring.coe_mul {Z : Type*} [CommSemiring Z] (e : Z) [Fact (e * e = e)]
    (a b : CosetSemiring e) : (a * b : CosetSemiring e).1 = a.1 * b.1 := by rfl

/-- `Fact` instance registering idempotency of `cosetIdemLeft h`. -/
instance instFactCosetIdemLeft {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : Fact (cosetIdemLeft h * cosetIdemLeft h = cosetIdemLeft h) :=
  ⟨cosetIdemLeft_idem h⟩

/-- `Fact` instance registering idempotency of `cosetIdemRight h`. -/
instance instFactCosetIdemRight {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : Fact (cosetIdemRight h * cosetIdemRight h = cosetIdemRight h) :=
  ⟨cosetIdemRight_idem h⟩

/-- Left coset projection homomorphism `p₁ : Z →+* e₁Z` sending `z ↦ e₁ * z`
(`coextensive.tex:248`). -/
def cosetProjLeft {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : Z →+* CosetSemiring (cosetIdemLeft h) where
  toFun z := ⟨cosetIdemLeft h * z, z, rfl⟩
  map_one' := Subtype.ext (mul_one _)
  map_zero' := Subtype.ext (mul_zero _)
  map_add' z₁ z₂ := Subtype.ext (left_distrib _ z₁ z₂)
  map_mul' z₁ z₂ := Subtype.ext <| by
    change cosetIdemLeft h * (z₁ * z₂) = (cosetIdemLeft h * z₁) * (cosetIdemLeft h * z₂)
    rw [← mul_mul_mul_comm, cosetIdemLeft_idem]

/-- Right coset projection homomorphism `p₂ : Z →+* e₂Z` sending `z ↦ e₂ * z`
(`coextensive.tex:248`). -/
def cosetProjRight {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : Z →+* CosetSemiring (cosetIdemRight h) where
  toFun z := ⟨cosetIdemRight h * z, z, rfl⟩
  map_one' := Subtype.ext (mul_one _)
  map_zero' := Subtype.ext (mul_zero _)
  map_add' z₁ z₂ := Subtype.ext (left_distrib _ z₁ z₂)
  map_mul' z₁ z₂ := Subtype.ext <| by
    change cosetIdemRight h * (z₁ * z₂) = (cosetIdemRight h * z₁) * (cosetIdemRight h * z₂)
    rw [← mul_mul_mul_comm, cosetIdemRight_idem]

/-- Induced left factor homomorphism `h₁ : X →+* e₁Z` sending `x ↦ h(x, 0)`
(`coextensive.tex:248`). -/
def cosetHomLeft {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : X →+* CosetSemiring (cosetIdemLeft h) where
  toFun x := ⟨h (x, 0), h (x, 0), by rw [cosetIdemLeft, ← h.map_mul]; simp⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext h.map_zero
  map_add' x₁ x₂ := Subtype.ext <| by
    change h (x₁ + x₂, 0) = h (x₁, 0) + h (x₂, 0); rw [← h.map_add]; simp
  map_mul' x₁ x₂ := Subtype.ext <| by
    change h (x₁ * x₂, 0) = h (x₁, 0) * h (x₂, 0); rw [← h.map_mul]; simp

/-- Induced right factor homomorphism `h₂ : Y →+* e₂Z` sending `y ↦ h(0, y)`
(`coextensive.tex:248`). -/
def cosetHomRight {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) : Y →+* CosetSemiring (cosetIdemRight h) where
  toFun y := ⟨h (0, y), h (0, y), by rw [cosetIdemRight, ← h.map_mul]; simp⟩
  map_one' := Subtype.ext rfl
  map_zero' := Subtype.ext h.map_zero
  map_add' y₁ y₂ := Subtype.ext <| by
    change h (0, y₁ + y₂) = h (0, y₁) + h (0, y₂); rw [← h.map_add]; simp
  map_mul' y₁ y₂ := Subtype.ext <| by
    change h (0, y₁ * y₂) = h (0, y₁) * h (0, y₂); rw [← h.map_mul]; simp

/-- Semiring isomorphism `e₁Z × e₂Z ≃+* Z` sending `(a, b) ↦ a + b` with inverse `(p₁, p₂)`
(`coextensive.tex:268–274`). -/
def cosetProdEquiv {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z) :
    CosetSemiring (cosetIdemLeft h) × CosetSemiring (cosetIdemRight h) ≃+* Z :=
  let g : Z →+* CosetSemiring (cosetIdemLeft h) × CosetSemiring (cosetIdemRight h) :=
    RingHom.prod (cosetProjLeft h) (cosetProjRight h)
  let f : CosetSemiring (cosetIdemLeft h) × CosetSemiring (cosetIdemRight h) → Z :=
    fun p ↦ p.1.1 + p.2.1
  have hgf : Function.LeftInverse g f := fun ⟨⟨_, w₁, rfl⟩, ⟨_, w₂, rfl⟩⟩ ↦ by
    apply Prod.ext <;> apply Subtype.ext
    · change cosetIdemLeft h * (cosetIdemLeft h * w₁ + cosetIdemRight h * w₂) = _
      rw [left_distrib, ← mul_assoc, cosetIdemLeft_idem, ← mul_assoc, cosetIdem_mul_eq_zero,
        zero_mul, add_zero]
    · change cosetIdemRight h * (cosetIdemLeft h * w₁ + cosetIdemRight h * w₂) = _
      rw [left_distrib, ← mul_assoc, mul_comm (cosetIdemRight h) (cosetIdemLeft h),
        cosetIdem_mul_eq_zero, zero_mul, zero_add, ← mul_assoc, cosetIdemRight_idem]
  have hfg : Function.RightInverse g f := fun z ↦ by
    change cosetIdemLeft h * z + cosetIdemRight h * z = z
    rw [← right_distrib, cosetIdem_add_eq_one, one_mul]
  { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg
    map_add' := fun p q ↦ add_add_add_comm p.1.1 q.1.1 p.2.1 q.2.1
    map_mul' := fun p q ↦ by
      have h1 : g (f p * f q) = p * q := by rw [g.map_mul, hgf p, hgf q]
      exact (congrArg f h1.symm).trans (hfg (f p * f q)) }

/-- Applying `cosetProdEquiv h` sums the underlying elements `p.1.1 + p.2.1`. -/
@[simp, grind =]
theorem cosetProdEquiv_apply {X Y Z : Type*} [CommSemiring X] [CommSemiring Y] [CommSemiring Z]
    (h : X × Y →+* Z)
    (p : CosetSemiring (cosetIdemLeft h) × CosetSemiring (cosetIdemRight h)) :
    cosetProdEquiv h p = p.1.1 + p.2.1 := by rfl

/-- Applying `(cosetProdEquiv h).symm` projects via `(cosetProjLeft h, cosetProjRight h)`. -/
@[simp, grind =]
theorem cosetProdEquiv_symm_apply {X Y Z : Type*} [CommSemiring X] [CommSemiring Y]
    [CommSemiring Z] (h : X × Y →+* Z) (z : Z) :
    (cosetProdEquiv h).symm z = (cosetProjLeft h z, cosetProjRight h z) := by rfl

/-- Wrap a `CommSemiring` as an object of `Variety.ModelCat commSemiringVariety`. -/
@[expose] def commSemiringModelObj (M : Type w) [CommSemiring M] :
    Variety.ModelCat.{0, 0, w} commSemiringVariety :=
  let _ : semiringLanguage.Structure M := semiringStructureOfCommSemiring M
  ⟨M, (commSemiringVariety.toQuasivariety_models_iff M).mpr
    (models_commSemiringVariety_of_commSemiring M)⟩

/-- Wrap a `RingHom` between `CommSemiring`s as a morphism in
`Variety.ModelCat commSemiringVariety`. -/
@[expose] def commSemiringModelHom {M N : Type w} [CommSemiring M] [CommSemiring N]
    (f : M →+* N) : commSemiringModelObj M ⟶ commSemiringModelObj N :=
  ⟨semiringLangHomOfRingHom (M := M) (N := N) f⟩

/-- Evaluating `commSemiringModelHom f` applies `f`. -/
@[simp, grind =]
theorem commSemiringModelHom_apply {M N : Type w} [CommSemiring M] [CommSemiring N]
    (f : M →+* N) (x : (commSemiringModelObj M).carrier) :
    (commSemiringModelHom f).hom x = f x := by rfl

/-- Morphism `(commSemiringModelObj X) ⨯ (commSemiringModelObj Y) ⟶ commSemiringModelObj Z`
canonically associated to a ring homomorphism `h : X × Y →+* Z`. -/
noncomputable def commSemiringProdHom {X Y Z : Type w} [CommSemiring X] [CommSemiring Y]
    [CommSemiring Z] (h : X × Y →+* Z) :
    ((commSemiringModelObj X ⨯ commSemiringModelObj Y :
      Variety.ModelCat.{0, 0, w} commSemiringVariety)) ⟶ commSemiringModelObj Z :=
  (varietyProdIso (commSemiringModelObj X) (commSemiringModelObj Y)).hom ≫
    Quasivariety.ModelCat.ofHom
      { toFun := h
        map_fun' := fun {n} op x ↦ by
          cases op
          · exact h.map_zero
          · exact h.map_one
          · exact h.map_add (x 0) (x 1)
          · exact h.map_mul (x 0) (x 1)
        map_rel' := fun r _ _ ↦ PEmpty.elim r }

/-- Evaluating `commSemiringProdHom h` applies `h` to `varietyProdEquiv`. -/
@[simp, grind =]
theorem commSemiringProdHom_apply {X Y Z : Type w} [CommSemiring X] [CommSemiring Y]
    [CommSemiring Z] (h : X × Y →+* Z)
    (p : ((commSemiringModelObj X ⨯ commSemiringModelObj Y :
      Variety.ModelCat.{0, 0, w} commSemiringVariety)).carrier) :
    (commSemiringProdHom h).hom p =
      h (varietyProdEquiv (commSemiringModelObj X) (commSemiringModelObj Y) p) := by
  rfl

/-- Left square of Diagram (4) (`coextensive.tex:251–265`) is a pushout in
`Variety.ModelCat commSemiringVariety`. -/
theorem isPushout_commSemiring_coset_left {X Y Z : Type w} [CommSemiring X] [CommSemiring Y]
    [CommSemiring Z] (h : X × Y →+* Z) :
    IsPushout
      (Limits.prod.fst : commSemiringModelObj X ⨯ commSemiringModelObj Y ⟶ commSemiringModelObj X)
      (commSemiringProdHom h)
      (commSemiringModelHom (cosetHomLeft h))
      (commSemiringModelHom (cosetProjLeft h)) := by
  let XObj := commSemiringModelObj X
  let YObj := commSemiringModelObj Y
  have hcomm : (Limits.prod.fst : XObj ⨯ YObj ⟶ XObj) ≫ commSemiringModelHom (cosetHomLeft h) =
      commSemiringProdHom h ≫ commSemiringModelHom (cosetProjLeft h) := by
    refine Quasivariety.ModelCat.hom_ext fun p ↦ Subtype.ext ?_
    let q : X × Y := varietyProdEquiv XObj YObj p
    exact (congrArg h (Prod.ext (one_mul q.1).symm (zero_mul q.2).symm)).trans (h.map_mul (1, 0) q)
  have hcond_of (s : PushoutCocone
      (Limits.prod.fst : XObj ⨯ YObj ⟶ XObj) (commSemiringProdHom h)) (x : X) (y : Y) :
      s.inl.hom x = s.inr.hom (h (x, y)) := by
    let pair : XObj.carrier × YObj.carrier := (x, y)
    let p := (varietyProdEquiv XObj YObj).symm pair
    have hp := Quasivariety.ModelCat.congr_hom s.condition p
    have hlhs : (Limits.prod.fst ≫ s.inl).hom p = s.inl.hom x :=
      congrArg s.inl.hom (fst_varietyProdEquiv_symm XObj YObj pair)
    have hrhs : (commSemiringProdHom h ≫ s.inr).hom p = s.inr.hom (h (x, y)) :=
      congrArg s.inr.hom (congrArg h ((varietyProdEquiv XObj YObj).apply_symm_apply pair))
    exact hlhs.symm.trans (hp.trans hrhs)
  let desc (s : PushoutCocone (Limits.prod.fst : XObj ⨯ YObj ⟶ XObj) (commSemiringProdHom h)) :
      commSemiringModelObj (CosetSemiring (cosetIdemLeft h)) ⟶ s.pt :=
    Quasivariety.ModelCat.ofHom
      { toFun := fun a ↦ s.inr.hom a.1
        map_fun' := fun {n} op a ↦ by
          cases op with
          | zero =>
            exact (s.inr.hom.map_fun SemiringFunc.zero Fin.elim0).trans
              (congrArg _ (Subsingleton.elim _ _))
          | one =>
            exact (hcond_of s 1 0).symm.trans ((s.inl.hom.map_fun SemiringFunc.one Fin.elim0).trans
              (congrArg _ (Subsingleton.elim _ _)))
          | add => exact s.inr.hom.map_fun SemiringFunc.add (fun j ↦ (a j).1)
          | mul => exact s.inr.hom.map_fun SemiringFunc.mul (fun j ↦ (a j).1)
        map_rel' := fun r _ _ ↦ PEmpty.elim r }
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm desc
    (fun s ↦ Quasivariety.ModelCat.hom_ext fun x ↦ (hcond_of s x 0).symm)
    (fun s ↦ ?_) (fun s m _ hm₂ ↦ ?_))
  · refine Quasivariety.ModelCat.hom_ext fun (z : Z) ↦ ?_
    obtain ⟨instW, hsW⟩ := (@models_commSemiringVariety_iff s.pt.carrier s.pt.str).mp
      s.pt.models_variety
    let _ : CommSemiring s.pt.carrier := instW
    let e₁ : Z := cosetIdemLeft h
    let u₁ : s.pt.carrier := s.inr.hom e₁
    let u₂ : s.pt.carrier := s.inr.hom z
    have hmul := s.inr.hom.map_fun SemiringFunc.mul ![e₁, z]
    have hone : u₁ = 1 :=
      ((hcond_of s 1 0).symm.trans ((s.inl.hom.map_fun SemiringFunc.one Fin.elim0).trans
        (congrArg _ (Subsingleton.elim _ _)))).trans
        (congrArg (fun str ↦ str.funMap SemiringFunc.one Fin.elim0) hsW.symm)
    have hvec : (s.inr.hom ∘ ![e₁, z]) = ![u₁, u₂] := by funext j; fin_cases j <;> rfl
    have hrhs : s.pt.str.funMap SemiringFunc.mul ![u₁, u₂] = u₁ * u₂ :=
      congrArg (fun str ↦ str.funMap SemiringFunc.mul ![u₁, u₂]) hsW.symm
    exact hmul.trans ((congrArg (s.pt.str.funMap SemiringFunc.mul) hvec).trans
      (hrhs.trans ((congrArg (· * u₂) hone).trans (one_mul u₂))))
  · refine Quasivariety.ModelCat.hom_ext fun a ↦ ?_
    have ha : cosetProjLeft h a.1 = a :=
      Subtype.ext (CosetSemiring.idem_mul_coe (cosetIdemLeft_idem h) a)
    have h1 := Quasivariety.ModelCat.congr_hom hm₂ a.1
    change m.hom (cosetProjLeft h a.1) = s.inr.hom a.1 at h1
    rwa [ha] at h1

/-- Right square of Diagram (4) (`coextensive.tex:251–265`) is a pushout in
`Variety.ModelCat commSemiringVariety`. -/
theorem isPushout_commSemiring_coset_right {X Y Z : Type w} [CommSemiring X] [CommSemiring Y]
    [CommSemiring Z] (h : X × Y →+* Z) :
    IsPushout
      (Limits.prod.snd : commSemiringModelObj X ⨯ commSemiringModelObj Y ⟶ commSemiringModelObj Y)
      (commSemiringProdHom h)
      (commSemiringModelHom (cosetHomRight h))
      (commSemiringModelHom (cosetProjRight h)) := by
  let XObj := commSemiringModelObj X
  let YObj := commSemiringModelObj Y
  have hcomm : (Limits.prod.snd : XObj ⨯ YObj ⟶ YObj) ≫ commSemiringModelHom (cosetHomRight h) =
      commSemiringProdHom h ≫ commSemiringModelHom (cosetProjRight h) := by
    refine Quasivariety.ModelCat.hom_ext fun p ↦ Subtype.ext ?_
    let q : X × Y := varietyProdEquiv XObj YObj p
    exact (congrArg h (Prod.ext (zero_mul q.1).symm (one_mul q.2).symm)).trans (h.map_mul (0, 1) q)
  have hcond_of (s : PushoutCocone
      (Limits.prod.snd : XObj ⨯ YObj ⟶ YObj) (commSemiringProdHom h)) (x : X) (y : Y) :
      s.inl.hom y = s.inr.hom (h (x, y)) := by
    let pair : XObj.carrier × YObj.carrier := (x, y)
    let p := (varietyProdEquiv XObj YObj).symm pair
    have hp := Quasivariety.ModelCat.congr_hom s.condition p
    have hlhs : (Limits.prod.snd ≫ s.inl).hom p = s.inl.hom y :=
      congrArg s.inl.hom (snd_varietyProdEquiv_symm XObj YObj pair)
    have hrhs : (commSemiringProdHom h ≫ s.inr).hom p = s.inr.hom (h (x, y)) :=
      congrArg s.inr.hom (congrArg h ((varietyProdEquiv XObj YObj).apply_symm_apply pair))
    exact hlhs.symm.trans (hp.trans hrhs)
  let desc (s : PushoutCocone (Limits.prod.snd : XObj ⨯ YObj ⟶ YObj) (commSemiringProdHom h)) :
      commSemiringModelObj (CosetSemiring (cosetIdemRight h)) ⟶ s.pt :=
    Quasivariety.ModelCat.ofHom
      { toFun := fun b ↦ s.inr.hom b.1
        map_fun' := fun {n} op b ↦ by
          cases op with
          | zero =>
            exact (s.inr.hom.map_fun SemiringFunc.zero Fin.elim0).trans
              (congrArg _ (Subsingleton.elim _ _))
          | one =>
            exact (hcond_of s 0 1).symm.trans ((s.inl.hom.map_fun SemiringFunc.one Fin.elim0).trans
              (congrArg _ (Subsingleton.elim _ _)))
          | add => exact s.inr.hom.map_fun SemiringFunc.add (fun j ↦ (b j).1)
          | mul => exact s.inr.hom.map_fun SemiringFunc.mul (fun j ↦ (b j).1)
        map_rel' := fun r _ _ ↦ PEmpty.elim r }
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm desc
    (fun s ↦ Quasivariety.ModelCat.hom_ext fun y ↦ (hcond_of s 0 y).symm)
    (fun s ↦ ?_) (fun s m _ hm₂ ↦ ?_))
  · refine Quasivariety.ModelCat.hom_ext fun (z : Z) ↦ ?_
    obtain ⟨instW, hsW⟩ := (@models_commSemiringVariety_iff s.pt.carrier s.pt.str).mp
      s.pt.models_variety
    let _ : CommSemiring s.pt.carrier := instW
    let e₂ : Z := cosetIdemRight h
    let u₁ : s.pt.carrier := s.inr.hom e₂
    let u₂ : s.pt.carrier := s.inr.hom z
    have hmul := s.inr.hom.map_fun SemiringFunc.mul ![e₂, z]
    have hone : u₁ = 1 :=
      ((hcond_of s 0 1).symm.trans ((s.inl.hom.map_fun SemiringFunc.one Fin.elim0).trans
        (congrArg _ (Subsingleton.elim _ _)))).trans
        (congrArg (fun str ↦ str.funMap SemiringFunc.one Fin.elim0) hsW.symm)
    have hvec : (s.inr.hom ∘ ![e₂, z]) = ![u₁, u₂] := by funext j; fin_cases j <;> rfl
    have hrhs : s.pt.str.funMap SemiringFunc.mul ![u₁, u₂] = u₁ * u₂ :=
      congrArg (fun str ↦ str.funMap SemiringFunc.mul ![u₁, u₂]) hsW.symm
    exact hmul.trans ((congrArg (s.pt.str.funMap SemiringFunc.mul) hvec).trans
      (hrhs.trans ((congrArg (· * u₂) hone).trans (one_mul u₂))))
  · refine Quasivariety.ModelCat.hom_ext fun b ↦ ?_
    have hb : cosetProjRight h b.1 = b :=
      Subtype.ext (CosetSemiring.idem_mul_coe (cosetIdemRight_idem h) b)
    have h1 := Quasivariety.ModelCat.congr_hom hm₂ b.1
    change m.hom (cosetProjRight h b.1) = s.inr.hom b.1 at h1
    rwa [hb] at h1

/-- The variety `CSemiRing` of commutative semirings is right coextensive in every carrier universe
`w` (`coextensive.tex:275`). -/
theorem isRightCoextensive_commSemiringVariety :
    IsRightCoextensive (Variety.ModelCat.{0, 0, w} commSemiringVariety) := by
  have hmain : ∀ {X Y Z : Variety.ModelCat.{0, 0, w} commSemiringVariety} (h : X ⨯ Y ⟶ Z),
      ∃ (Z₁ Z₂ : Variety.ModelCat.{0, 0, w} commSemiringVariety)
        (h₁ : X ⟶ Z₁) (h₂ : Y ⟶ Z₂) (q₁ : Z ⟶ Z₁) (q₂ : Z ⟶ Z₂),
        IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h h₁ q₁ ∧
        IsPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) h h₂ q₂ ∧
        Function.Bijective (fun z : Z.carrier ↦ (q₁.hom z, q₂.hom z)) := by
    rintro ⟨Xc, hXm⟩ ⟨Yc, hYm⟩ ⟨Zc, hZm⟩ h
    rename_i sX sY sZ
    obtain ⟨instX, hsX⟩ := (@models_commSemiringVariety_iff Xc sX).mp
      ((@Variety.toQuasivariety_models_iff _ commSemiringVariety Xc sX).mp hXm)
    obtain ⟨instY, hsY⟩ := (@models_commSemiringVariety_iff Yc sY).mp
      ((@Variety.toQuasivariety_models_iff _ commSemiringVariety Yc sY).mp hYm)
    obtain ⟨instZ, hsZ⟩ := (@models_commSemiringVariety_iff Zc sZ).mp
      ((@Variety.toQuasivariety_models_iff _ commSemiringVariety Zc sZ).mp hZm)
    subst hsX hsY hsZ
    let _ : CommSemiring Xc := instX
    let _ : CommSemiring Yc := instY
    let _ : CommSemiring Zc := instZ
    let XObj := commSemiringModelObj Xc
    let YObj := commSemiringModelObj Yc
    let ZObj := commSemiringModelObj Zc
    change XObj ⨯ YObj ⟶ ZObj at h
    let hHom := ((varietyProdIso XObj YObj).inv ≫ h).hom
    let hRing : Xc × Yc →+* Zc :=
      { toFun := hHom
        map_zero' := hHom.map_fun SemiringFunc.zero Fin.elim0
        map_one' := hHom.map_fun SemiringFunc.one Fin.elim0
        map_add' := fun p q ↦ hHom.map_fun SemiringFunc.add ![p, q]
        map_mul' := fun p q ↦ hHom.map_fun SemiringFunc.mul ![p, q] }
    have hh : h = commSemiringProdHom hRing := by
      refine Quasivariety.ModelCat.hom_ext fun p ↦ ?_
      rw [commSemiringProdHom_apply]
      exact (congrArg h.hom ((varietyProdEquiv XObj YObj).symm_apply_apply p)).symm
    refine ⟨commSemiringModelObj (CosetSemiring (cosetIdemLeft hRing)),
      commSemiringModelObj (CosetSemiring (cosetIdemRight hRing)),
      commSemiringModelHom (cosetHomLeft hRing),
      commSemiringModelHom (cosetHomRight hRing),
      commSemiringModelHom (cosetProjLeft hRing),
      commSemiringModelHom (cosetProjRight hRing), ?_, ?_, ?_⟩
    · rw [hh]; exact isPushout_commSemiring_coset_left hRing
    · rw [hh]; exact isPushout_commSemiring_coset_right hRing
    · exact (cosetProdEquiv hRing).symm.bijective
  rw [isRightCoextensive_iff]
  refine ⟨fun {X Y Z} h ↦ ?_, fun {X Y A' Z B'} f h g p₁ p₂ sq₁ sq₂ ↦ ?_⟩
  · obtain ⟨_, _, _, _, _, _, sqL, _, _⟩ := hmain h
    exact sqL.hasPushout
  · obtain ⟨Z₁, Z₂, h₁, h₂, q₁, q₂, sqL, sqR, hbij⟩ := hmain h
    let iA : Z₁ ≅ A' := IsPushout.isoIsPushout _ _ sqL sq₁
    let iB : Z₂ ≅ B' := IsPushout.isoIsPushout _ _ sqR sq₂
    have hq₁ : q₁ ≫ iA.hom = p₁ := IsPushout.inr_isoIsPushout_hom _ _ sqL sq₁
    have hq₂ : q₂ ≫ iB.hom = p₂ := IsPushout.inr_isoIsPushout_hom _ _ sqR sq₂
    have hiA : Function.Bijective iA.hom.hom :=
      (Quasivariety.ModelCat.isIso_iff_bijective iA.hom).mp inferInstance
    have hiB : Function.Bijective iB.hom.hom :=
      (Quasivariety.ModelCat.isIso_iff_bijective iB.hom).mp inferInstance
    rw [nonempty_isLimit_binaryFan_iff_bijective]
    have hfun : (fun z : Z.carrier ↦ (p₁.hom z, p₂.hom z)) =
        (Prod.map iA.hom.hom iB.hom.hom) ∘ (fun z : Z.carrier ↦ (q₁.hom z, q₂.hom z)) := by
      funext z
      exact Prod.ext (Quasivariety.ModelCat.congr_hom hq₁ z).symm
        (Quasivariety.ModelCat.congr_hom hq₂ z).symm
    rw [hfun]
    exact (hiA.prodMap hiB).comp hbij

/-- The variety `CSemiRing` of commutative semirings has co-universal products in every carrier
universe `w` (`coextensive.tex:275`). -/
theorem hasCoUniversalProducts_commSemiringVariety :
    HasCoUniversalProducts (Variety.ModelCat.{0, 0, w} commSemiringVariety) :=
  (hasCoUniversalProducts_iff _).mpr isRightCoextensive_commSemiringVariety

end CommSemiringCoset

/-! ### Proposition 2.1: Co-Disjoint Products in Varieties -/

section PropositionDisjoint

universe u v w

/-- **Proposition 2.1**: a variety `V` over an algebraic language `L` has co-disjoint products in
`Variety.ModelCat.{u, v, w} V` if and only if `L` possesses at least one closed term
(`Nonempty (L.Term Empty)`). -/
theorem hasCoDisjointProducts_iff_nonempty_closedTerm {L : Language.{u, v}} [L.IsAlgebraic]
    (V : L.Variety) :
    HasCoDisjointProducts (Variety.ModelCat.{u, v, w} V) ↔ Nonempty (L.Term Empty) := by
  rw [hasCoDisjointProducts_iff]
  refine ⟨fun hCD ↦ ?_, fun ⟨c₀⟩ ↦ ?_⟩
  · by_contra hNo
    have hEmp : IsEmpty (L.Term Empty) := not_nonempty_iff.mp hNo
    have hFunc0 : IsEmpty (L.Functions 0) := ⟨fun f ↦ hEmp.false (Term.func f Fin.elim0)⟩
    let empStr : L.Structure PEmpty.{w + 1} :=
      { funMap := fun {n} f x ↦ match n with
          | 0 => isEmptyElim f
          | _ + 1 => (x 0).elim
        RelMap := fun r _ ↦ isEmptyElim r }
    have hMod : @Variety.Models L V PEmpty.{w + 1} empStr := by
      let _ : L.Structure PEmpty.{w + 1} := empStr
      intro e _ v
      rcases e with ⟨n, t₁, t₂⟩
      cases n with
      | zero => exact False.elim (hEmp.false (t₁.relabel Fin.elim0))
      | succ m => exact (v 0).elim
    let E : Variety.ModelCat.{u, v, w} V :=
      @Quasivariety.ModelCat.mk L V.toQuasivariety PEmpty.{w + 1} empStr
        ((@Variety.toQuasivariety_models_iff L V PEmpty.{w + 1} empStr).mpr hMod)
    have sq := hCD.2 E E
    have hcond : (Limits.prod.fst : E ⨯ E ⟶ E) ≫ 𝟙 E =
        (Limits.prod.snd : E ⨯ E ⟶ E) ≫ 𝟙 E :=
      Quasivariety.ModelCat.hom_ext fun z ↦ ((Limits.prod.fst : E ⨯ E ⟶ E).hom z).elim
    let d : ⊤_ Variety.ModelCat.{u, v, w} V ⟶ E := sq.desc (𝟙 E) (𝟙 E) hcond
    let U : Variety.ModelCat.{u, v, w} V := Quasivariety.ModelCat.punitObj V.toQuasivariety
    exact (d.hom ((terminal.from U).hom PUnit.unit)).elim
  · refine ⟨fun X Y ↦ ?_, fun X Y ↦ ?_⟩
    · have hsurj₁ : Function.Surjective (Limits.prod.fst : X ⨯ Y ⟶ X).hom := fun x ↦
        ⟨(varietyProdEquiv X Y).symm (x, c₀.realize Empty.elim),
          fst_varietyProdEquiv_symm X Y (x, c₀.realize Empty.elim)⟩
      have hsurj₂ : Function.Surjective (Limits.prod.snd : X ⨯ Y ⟶ Y).hom := fun y ↦
        ⟨(varietyProdEquiv X Y).symm (c₀.realize Empty.elim, y),
          snd_varietyProdEquiv_symm X Y (c₀.realize Empty.elim, y)⟩
      have : IsRegularEpi (Limits.prod.fst : X ⨯ Y ⟶ X) :=
        (Quasivariety.ModelCat.isRegularEpi_iff_surjective _).mpr hsurj₁
      have : IsRegularEpi (Limits.prod.snd : X ⨯ Y ⟶ Y) :=
        (Quasivariety.ModelCat.isRegularEpi_iff_surjective _).mpr hsurj₂
      exact ⟨inferInstance, inferInstance⟩
    · have hcomm : (Limits.prod.fst : X ⨯ Y ⟶ X) ≫ terminal.from X =
          (Limits.prod.snd : X ⨯ Y ⟶ Y) ≫ terminal.from Y :=
        Subsingleton.elim _ _
      have hSubP :
          Subsingleton (Quasivariety.ModelCat.punitObj.{u, v, w} V.toQuasivariety).carrier :=
        Quasivariety.ModelCat.coe_punitObj V.toQuasivariety ▸
          (inferInstance : Subsingleton PUnit.{w + 1})
      have hSubT : Subsingleton (⊤_ Variety.ModelCat.{u, v, w} V).carrier := by
        let eT := Quasivariety.ModelCat.equivOfIso
          (terminalIsoIsTerminal (Quasivariety.ModelCat.isTerminalPUnitObj V.toQuasivariety))
        exact eT.toEquiv.subsingleton
      refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm (fun s ↦ ?_) (fun s ↦ ?_)
        (fun s ↦ ?_) (fun s m hm₁ _ ↦ ?_))
      · let x₀ : X.carrier := c₀.realize Empty.elim
        let z₀ : s.pt.carrier := s.inl.hom x₀
        have hconst (x : X.carrier) (y : Y.carrier) : s.inl.hom x = s.inr.hom y := by
          have hp := Quasivariety.ModelCat.congr_hom s.condition
            ((varietyProdEquiv X Y).symm (x, y))
          change s.inl.hom ((Limits.prod.fst : X ⨯ Y ⟶ X).hom _) =
            s.inr.hom ((Limits.prod.snd : X ⨯ Y ⟶ Y).hom _) at hp
          rwa [fst_varietyProdEquiv_symm, snd_varietyProdEquiv_symm] at hp
        have hx (x : X.carrier) : s.inl.hom x = z₀ :=
          (hconst x (c₀.realize Empty.elim)).trans (hconst x₀ (c₀.realize Empty.elim)).symm
        exact Quasivariety.ModelCat.ofHom
          { toFun := fun _ ↦ z₀
            map_fun' := fun f _ ↦ by
              have hfx : s.inl.hom (Structure.funMap f (fun _ ↦ x₀)) =
                  Structure.funMap f (fun _ ↦ s.inl.hom x₀) := s.inl.hom.map_fun f (fun _ ↦ x₀)
              rw [hx] at hfx
              exact hfx
            map_rel' := fun r _ _ ↦ isEmptyElim r }
      · refine Quasivariety.ModelCat.hom_ext fun x ↦ ?_
        let x₀ : X.carrier := c₀.realize Empty.elim
        let y₀ : Y.carrier := c₀.realize Empty.elim
        have hxy (x' : X.carrier) : s.inl.hom x' = s.inr.hom y₀ := by
          have hp := Quasivariety.ModelCat.congr_hom s.condition
            ((varietyProdEquiv X Y).symm (x', y₀))
          change s.inl.hom ((Limits.prod.fst : X ⨯ Y ⟶ X).hom _) =
            s.inr.hom ((Limits.prod.snd : X ⨯ Y ⟶ Y).hom _) at hp
          rwa [fst_varietyProdEquiv_symm, snd_varietyProdEquiv_symm] at hp
        exact (hxy x₀).trans (hxy x).symm
      · refine Quasivariety.ModelCat.hom_ext fun y ↦ ?_
        let x₀ : X.carrier := c₀.realize Empty.elim
        have hp := Quasivariety.ModelCat.congr_hom s.condition
          ((varietyProdEquiv X Y).symm (x₀, y))
        change s.inl.hom ((Limits.prod.fst : X ⨯ Y ⟶ X).hom _) =
          s.inr.hom ((Limits.prod.snd : X ⨯ Y ⟶ Y).hom _) at hp
        rwa [fst_varietyProdEquiv_symm, snd_varietyProdEquiv_symm] at hp
      · refine Quasivariety.ModelCat.hom_ext fun t ↦ ?_
        let x₀ : X.carrier := c₀.realize Empty.elim
        have ht : t = (terminal.from X).hom x₀ := hSubT.elim _ _
        rw [ht]
        exact Quasivariety.ModelCat.congr_hom hm₁ x₀

/-- Universe-lifted specialization of Proposition 2.1 to `Variety.ModelCat.{u, v, max u w} V`. -/
theorem hasCoDisjointProducts_max_iff_nonempty_closedTerm {L : Language.{u, v}} [L.IsAlgebraic]
    (V : L.Variety) :
    HasCoDisjointProducts (Variety.ModelCat.{u, v, max u w} V) ↔ Nonempty (L.Term Empty) :=
  hasCoDisjointProducts_iff_nonempty_closedTerm.{u, v, max u w} V

/-- The variety `CSemiRing` of commutative semirings has co-disjoint products in every carrier
universe `w` (`coextensive.tex:275`). -/
theorem hasCoDisjointProducts_commSemiringVariety :
    HasCoDisjointProducts (Variety.ModelCat.{0, 0, w} commSemiringVariety) :=
  (hasCoDisjointProducts_iff_nonempty_closedTerm commSemiringVariety).mpr ⟨semiringZeroTerm⟩

end PropositionDisjoint

end Papers.arxiv_2104_12188

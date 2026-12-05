module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dali Zangurashvili, "Ideals in BIT speciale
   varieties", arXiv:2103.01561, https://arxiv.org/abs/2103.01561. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01561.IdealTermSets
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Non-Unital Rings (Rngs): Semi-Abelianity and Ideal-Determining Term Set

Formalization of the non-unital ring (`rng`) reading of Section 1 (line 92, "The varieties of
groups, rings, ... are semi-abelian, and hence BIT speciale") and Section 3 (line 444,
`{y₁ + y₂, -y, x * y, y * x}`) of Dali Zangurashvili, *Ideals in BIT speciale varieties*
(`arXiv:2103.01561`), under standard Lean axioms:

- **Equational variety of non-unital rings**: signature `NonUnitalRingFunc` (`{0, +, -, *}`),
  `nonUnitalRingLang`, equational axiomatization `nonUnitalRingVariety` (with explicit additive
  commutativity), and exact model equivalence `models_nonUnitalRingVariety_iff` with mathlib's
  `NonUnitalRing`.
- **Semi-abelianity and BIT speciale structure**: `nonUnitalRingUrsiniTerms` (`0`, `x + (-y)`,
  `z + y`), `nonUnitalRingVariety_satisfiesUrsiniTerms`, `nonUnitalRingVariety_isPointed`, and
  `nonUnitalRingVariety_isSemiAbelian` (contrasting with unital `ringVariety`, which is BIT speciale
  but not pointed).
- **Ideal-determining term set `{y₁ + y₂, -y, x * y, y * x}`**:
  `determinesIdeals_nonUnitalRingIdealTermSet` and exact correspondence
  `isZeroIdeal_nonUnitalRingVariety_iff_exists_twoSidedIdeal` with `TwoSidedIdeal R`.

## Main declarations

- `Papers.«arxiv-2103.01561».NonUnitalRingFunc`,
  `Papers.«arxiv-2103.01561».nonUnitalRingLang`,
  `Papers.«arxiv-2103.01561».NonUnitalRingAxiom`,
  `Papers.«arxiv-2103.01561».nonUnitalRingVariety`,
  `Papers.«arxiv-2103.01561».nonUnitalRingStructure`,
  `Papers.«arxiv-2103.01561».models_nonUnitalRingVariety_iff`.
- `Papers.«arxiv-2103.01561».nonUnitalRingUrsiniTerms`,
  `Papers.«arxiv-2103.01561».nonUnitalRingVariety_satisfiesUrsiniTerms`,
  `Papers.«arxiv-2103.01561».nonUnitalRingVariety_isPointed`,
  `Papers.«arxiv-2103.01561».nonUnitalRingVariety_isSemiAbelian`,
  `Papers.«arxiv-2103.01561».exists_isSemiAbelian_nonUnitalRingVariety`.
- `Papers.«arxiv-2103.01561».nonUnitalRingIdealTermSet`,
  `Papers.«arxiv-2103.01561».determinesIdeals_nonUnitalRingIdealTermSet`,
  `Papers.«arxiv-2103.01561».isZeroIdeal_nonUnitalRingVariety_iff_exists_twoSidedIdeal`.

## Source correspondence

- `main.tex` (`arXiv:2103.01561`):
  - Section 1, line 92 (semi-abelianity of rings in the `{0, +, -, *}` signature):
    `nonUnitalRingVariety_isPointed`, `nonUnitalRingVariety_isSemiAbelian`,
    `exists_isSemiAbelian_nonUnitalRingVariety`.
  - Section 3, line 444 (ideal-determining set `{y₁ + y₂, -y, x * y, y * x}`):
    `nonUnitalRingIdealTermSet`, `determinesIdeals_nonUnitalRingIdealTermSet`,
    `isZeroIdeal_nonUnitalRingVariety_iff_exists_twoSidedIdeal`.

## Formalization notes

This module covers non-unital rings (`rng`s); see `GroupAndRingExamples.lean` for the unital
`ringVariety`
formalization and `README.md` for both signature conventions.
-/

public section

universe w

namespace Papers.arxiv_2103_01561

open FirstOrder FirstOrder.Language CategoryTheory CategoryTheory.Limits

private theorem structure_ext {L : Language.{0, 0}} [L.IsAlgebraic] {M : Type w}
    {s₁ s₂ : L.Structure M}
    (hf : ∀ {k : ℕ} (f : L.Functions k) (xs : Fin k → M),
      @Structure.funMap L M s₁ k f xs = @Structure.funMap L M s₂ k f xs) : s₁ = s₂ := by
  cases s₁; cases s₂; congr
  · funext k f xs; exact hf f xs
  · funext k r; exact isEmptyElim r

/-! ### 1. Language, Variety, and `NonUnitalRing` Equivalence -/

/-- Function symbols `{0, +, -, *}` for non-unital rings (`rng`s). -/
inductive NonUnitalRingFunc : ℕ → Type
  /-- Additive identity `0`. -/ | zero : NonUnitalRingFunc 0
  /-- Binary addition `+`. -/ | add : NonUnitalRingFunc 2
  /-- Unary negation `-`. -/ | neg : NonUnitalRingFunc 1
  /-- Binary multiplication `*`. -/ | mul : NonUnitalRingFunc 2

/-- Algebraic language `{0, +, -, *}` of non-unital rings. -/
@[expose] def nonUnitalRingLang : Language.{0, 0} :=
  { Functions := NonUnitalRingFunc, Relations := fun _ ↦ Empty }

local instance instIsAlgebraicNonUnitalRingLang : nonUnitalRingLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

section NonUnitalRingVariety

/-- Constant term `0` in `nonUnitalRingLang`. -/
@[expose] def nonUnitalRingZeroTerm {α : Type*} : nonUnitalRingLang.Term α :=
  Term.func NonUnitalRingFunc.zero Fin.elim0
/-- Addition term `t₁ + t₂` in `nonUnitalRingLang`. -/
@[expose] def nonUnitalRingAddTerm {α : Type*} (t₁ t₂ : nonUnitalRingLang.Term α) :
    nonUnitalRingLang.Term α := Term.func NonUnitalRingFunc.add ![t₁, t₂]
/-- Negation term `-t` in `nonUnitalRingLang`. -/
@[expose] def nonUnitalRingNegTerm {α : Type*} (t : nonUnitalRingLang.Term α) :
    nonUnitalRingLang.Term α := Term.func NonUnitalRingFunc.neg ![t]
/-- Multiplication term `t₁ * t₂` in `nonUnitalRingLang`. -/
@[expose] def nonUnitalRingMulTerm {α : Type*} (t₁ t₂ : nonUnitalRingLang.Term α) :
    nonUnitalRingLang.Term α := Term.func NonUnitalRingFunc.mul ![t₁, t₂]

private def nrZero (R : Type w) [nonUnitalRingLang.Structure R] : R :=
  Structure.funMap (L := nonUnitalRingLang) .zero Fin.elim0
private def nrAdd {R : Type w} [nonUnitalRingLang.Structure R] (x y : R) : R :=
  Structure.funMap (L := nonUnitalRingLang) .add ![x, y]
private def nrNeg {R : Type w} [nonUnitalRingLang.Structure R] (x : R) : R :=
  Structure.funMap (L := nonUnitalRingLang) .neg ![x]
private def nrMul {R : Type w} [nonUnitalRingLang.Structure R] (x y : R) : R :=
  Structure.funMap (L := nonUnitalRingLang) .mul ![x, y]
private theorem funMap_nrZero {R : Type w} [nonUnitalRingLang.Structure R] (xs : Fin 0 → R) :
    Structure.funMap (L := nonUnitalRingLang) .zero xs = nrZero R :=
  congrArg _ (Subsingleton.elim xs Fin.elim0)
private theorem funMap_nrAdd {R : Type w} [nonUnitalRingLang.Structure R] (xs : Fin 2 → R) :
    Structure.funMap (L := nonUnitalRingLang) .add xs = nrAdd (xs 0) (xs 1) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
private theorem funMap_nrNeg {R : Type w} [nonUnitalRingLang.Structure R] (xs : Fin 1 → R) :
    Structure.funMap (L := nonUnitalRingLang) .neg xs = nrNeg (xs 0) :=
  congrArg _ (funext fun i ↦ by fin_cases i; rfl)
private theorem funMap_nrMul {R : Type w} [nonUnitalRingLang.Structure R] (xs : Fin 2 → R) :
    Structure.funMap (L := nonUnitalRingLang) .mul xs = nrMul (xs 0) (xs 1) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
@[simp] private theorem realize_nrZero {R : Type w} [nonUnitalRingLang.Structure R]
    {α : Type*} (v : α → R) : (nonUnitalRingZeroTerm : nonUnitalRingLang.Term α).realize v =
      nrZero R :=
  funMap_nrZero _
@[simp] private theorem realize_nrAdd {R : Type w} [nonUnitalRingLang.Structure R]
    {α : Type*} (t₁ t₂ : nonUnitalRingLang.Term α) (v : α → R) :
    (nonUnitalRingAddTerm t₁ t₂).realize v = nrAdd (t₁.realize v) (t₂.realize v) :=
  funMap_nrAdd _
@[simp] private theorem realize_nrNeg {R : Type w} [nonUnitalRingLang.Structure R]
    {α : Type*} (t : nonUnitalRingLang.Term α) (v : α → R) :
    (nonUnitalRingNegTerm t).realize v = nrNeg (t.realize v) :=
  funMap_nrNeg _
@[simp] private theorem realize_nrMul {R : Type w} [nonUnitalRingLang.Structure R]
    {α : Type*} (t₁ t₂ : nonUnitalRingLang.Term α) (v : α → R) :
    (nonUnitalRingMulTerm t₁ t₂).realize v = nrMul (t₁.realize v) (t₂.realize v) :=
  funMap_nrMul _
@[simp] private theorem closedEval_nrZero (R : Type w) [nonUnitalRingLang.Structure R] :
    closedEval nonUnitalRingZeroTerm R = nrZero R := by
  rw [closedEval_def]; exact realize_nrZero Empty.elim

/-- Equational axioms for associative non-unital rings (`rng`s) over `nonUnitalRingLang`. -/
inductive NonUnitalRingAxiom : Type
  /-- `(x + y) + z = x + (y + z)`. -/ | addAssoc
  /-- `x + y = y + x`. -/ | addComm
  /-- `0 + x = x`. -/ | zeroAdd
  /-- `-x + x = 0`. -/ | negAddCancel
  /-- `(x * y) * z = x * (y * z)`. -/ | mulAssoc
  /-- `x * (y + z) = x * y + x * z`. -/ | leftDistrib
  /-- `(x + y) * z = x * z + y * z`. -/ | rightDistrib

/-- Convert a `NonUnitalRingAxiom` to its `FinEquation` over `nonUnitalRingLang`. -/
def NonUnitalRingAxiom.toFinEquation :
    NonUnitalRingAxiom → nonUnitalRingLang.FinEquation
  | .addAssoc => ⟨3, nonUnitalRingAddTerm (nonUnitalRingAddTerm (Term.var 0) (Term.var 1))
      (Term.var 2), nonUnitalRingAddTerm (Term.var 0) (nonUnitalRingAddTerm (Term.var 1)
      (Term.var 2))⟩
  | .addComm => ⟨2, nonUnitalRingAddTerm (Term.var 0) (Term.var 1),
      nonUnitalRingAddTerm (Term.var 1) (Term.var 0)⟩
  | .zeroAdd => ⟨1, nonUnitalRingAddTerm nonUnitalRingZeroTerm (Term.var 0), Term.var 0⟩
  | .negAddCancel => ⟨1, nonUnitalRingAddTerm (nonUnitalRingNegTerm (Term.var 0)) (Term.var 0),
      nonUnitalRingZeroTerm⟩
  | .mulAssoc => ⟨3, nonUnitalRingMulTerm (nonUnitalRingMulTerm (Term.var 0) (Term.var 1))
      (Term.var 2), nonUnitalRingMulTerm (Term.var 0) (nonUnitalRingMulTerm (Term.var 1)
      (Term.var 2))⟩
  | .leftDistrib => ⟨3, nonUnitalRingMulTerm (Term.var 0) (nonUnitalRingAddTerm (Term.var 1)
      (Term.var 2)), nonUnitalRingAddTerm (nonUnitalRingMulTerm (Term.var 0) (Term.var 1))
      (nonUnitalRingMulTerm (Term.var 0) (Term.var 2))⟩
  | .rightDistrib => ⟨3, nonUnitalRingMulTerm (nonUnitalRingAddTerm (Term.var 0) (Term.var 1))
      (Term.var 2), nonUnitalRingAddTerm (nonUnitalRingMulTerm (Term.var 0) (Term.var 2))
      (nonUnitalRingMulTerm (Term.var 1) (Term.var 2))⟩

/-- Equational variety of associative non-unital rings (`rng`s) over `nonUnitalRingLang`. -/
def nonUnitalRingVariety : nonUnitalRingLang.Variety :=
  ⟨Set.range NonUnitalRingAxiom.toFinEquation⟩
theorem nonUnitalRingVariety_def :
    nonUnitalRingVariety = ⟨Set.range NonUnitalRingAxiom.toFinEquation⟩ := by rfl

/-- Canonical `nonUnitalRingLang` structure on any `[NonUnitalRing R]`. -/
@[instance_reducible]
def nonUnitalRingStructure (R : Type w) [NonUnitalRing R] : nonUnitalRingLang.Structure R where
  funMap {k} f xs := match k, f with
    | _, .zero => 0
    | _, .add => xs 0 + xs 1
    | _, .neg => -xs 0
    | _, .mul => xs 0 * xs 1
  RelMap r := r.elim

/-- Every `[NonUnitalRing R]` models `nonUnitalRingVariety`. -/
theorem models_nonUnitalRingVariety_of_nonUnitalRing (R : Type w) [NonUnitalRing R] :
    @Variety.Models nonUnitalRingLang nonUnitalRingVariety R (nonUnitalRingStructure R) := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  rw [Variety.models_iff, nonUnitalRingVariety_def]
  rintro _ ⟨ax, rfl⟩
  cases ax <;> rw [NonUnitalRingAxiom.toFinEquation, satisfiesEquation_iff]
  · intro (v : Fin 3 → R); change (v 0 + v 1) + v 2 = v 0 + (v 1 + v 2); exact add_assoc _ _ _
  · intro (v : Fin 2 → R); change v 0 + v 1 = v 1 + v 0; exact add_comm _ _
  · intro (v : Fin 1 → R); change 0 + v 0 = v 0; exact zero_add _
  · intro (v : Fin 1 → R); change -v 0 + v 0 = 0; exact neg_add_cancel _
  · intro (v : Fin 3 → R); change (v 0 * v 1) * v 2 = v 0 * (v 1 * v 2); exact mul_assoc _ _ _
  · intro (v : Fin 3 → R); change v 0 * (v 1 + v 2) = v 0 * v 1 + v 0 * v 2
    exact left_distrib _ _ _
  · intro (v : Fin 3 → R); change (v 0 + v 1) * v 2 = v 0 * v 2 + v 1 * v 2
    exact right_distrib _ _ _

/-- Every model of `nonUnitalRingVariety` arises from a `NonUnitalRing R` instance via
`nonUnitalRingStructure`. -/
theorem exists_nonUnitalRing_of_models_nonUnitalRingVariety {R : Type w}
    [str : nonUnitalRingLang.Structure R] (hR : nonUnitalRingVariety.Models R) :
    ∃ inst : NonUnitalRing R, @nonUnitalRingStructure R inst = str := by
  have hAx (ax : NonUnitalRingAxiom) := satisfiesEquation_iff.mp
    ((Variety.models_iff _ _).mp hR ax.toFinEquation ⟨ax, rfl⟩)
  have hAddAssoc (a b c : R) : nrAdd (nrAdd a b) c = nrAdd a (nrAdd b c) := by
    simpa [NonUnitalRingAxiom.toFinEquation] using hAx .addAssoc ![a, b, c]
  have hAddComm (a b : R) : nrAdd a b = nrAdd b a := by
    simpa [NonUnitalRingAxiom.toFinEquation] using hAx .addComm ![a, b]
  have hZeroAdd (a : R) : nrAdd (nrZero R) a = a := by
    simpa [NonUnitalRingAxiom.toFinEquation] using hAx .zeroAdd ![a]
  have hNegAddCancel (a : R) : nrAdd (nrNeg a) a = nrZero R := by
    simpa [NonUnitalRingAxiom.toFinEquation] using hAx .negAddCancel ![a]
  have hMulAssoc (a b c : R) : nrMul (nrMul a b) c = nrMul a (nrMul b c) := by
    simpa [NonUnitalRingAxiom.toFinEquation] using hAx .mulAssoc ![a, b, c]
  have hLeftDistrib (a b c : R) : nrMul a (nrAdd b c) = nrAdd (nrMul a b) (nrMul a c) := by
    simpa [NonUnitalRingAxiom.toFinEquation] using hAx .leftDistrib ![a, b, c]
  have hRightDistrib (a b c : R) : nrMul (nrAdd a b) c = nrAdd (nrMul a c) (nrMul b c) := by
    simpa [NonUnitalRingAxiom.toFinEquation] using hAx .rightDistrib ![a, b, c]
  let _ : Zero R := ⟨nrZero R⟩
  let _ : Add R := ⟨nrAdd⟩
  let _ : Neg R := ⟨nrNeg⟩
  let _ : Mul R := ⟨nrMul⟩
  let ag : AddGroup R := AddGroup.ofLeftAxioms hAddAssoc hZeroAdd hNegAddCancel
  let _ : AddGroup R := ag
  have hZeroMul (a : R) : (0 : R) * a = 0 := by
    have h : (0 : R) * a = 0 * a + 0 * a := calc
      (0 : R) * a = (0 + 0) * a := by rw [zero_add]
      _ = 0 * a + 0 * a := hRightDistrib 0 0 a
    exact left_eq_add.mp h
  have hMulZero (a : R) : a * (0 : R) = 0 := by
    have h : a * (0 : R) = a * 0 + a * 0 := calc
      a * (0 : R) = a * (0 + 0) := by rw [zero_add]
      _ = a * 0 + a * 0 := hLeftDistrib a 0 0
    exact left_eq_add.mp h
  let inst : NonUnitalRing R :=
    { ag with
      add_comm := hAddComm
      mul_assoc := hMulAssoc
      left_distrib := hLeftDistrib
      right_distrib := hRightDistrib
      zero_mul := hZeroMul
      mul_zero := hMulZero }
  refine ⟨inst, structure_ext fun f xs ↦ ?_⟩
  cases f with
  | zero => exact (funMap_nrZero xs).symm
  | add => exact (funMap_nrAdd xs).symm
  | neg => exact (funMap_nrNeg xs).symm
  | mul => exact (funMap_nrMul xs).symm

/-- Full model characterization for `nonUnitalRingVariety`. -/
theorem models_nonUnitalRingVariety_iff (R : Type w) [str : nonUnitalRingLang.Structure R] :
    nonUnitalRingVariety.Models R ↔
      ∃ inst : NonUnitalRing R, @nonUnitalRingStructure R inst = str :=
  ⟨exists_nonUnitalRing_of_models_nonUnitalRingVariety,
    fun ⟨inst, hstr⟩ ↦ hstr ▸ @models_nonUnitalRingVariety_of_nonUnitalRing R inst⟩

end NonUnitalRingVariety

/-! ### 2. BIT Speciale Terms, Pointedness, and Semi-Abelianity (Section 1, Line 92) -/

section SemiAbelianity

/-- Canonical arity-`1` Ursini terms for `nonUnitalRingVariety`: `0`, `x + (-y)`, and `z + y`. -/
@[expose] def nonUnitalRingUrsiniTerms : nonUnitalRingLang.UrsiniTerms :=
  UrsiniTerms.ofGroupTerms nonUnitalRingZeroTerm
    (nonUnitalRingNegTerm (Term.var 0))
    (nonUnitalRingAddTerm (Term.var 0) (Term.var 1))
@[simp, grind =] theorem nonUnitalRingUrsiniTerms_arity :
    nonUnitalRingUrsiniTerms.arity = 1 := rfl
@[simp, grind =] theorem nonUnitalRingUrsiniTerms_zero :
    nonUnitalRingUrsiniTerms.zero = nonUnitalRingZeroTerm := rfl

/-- Canonical index `0 : Fin nonUnitalRingUrsiniTerms.arity`. -/
def nonUnitalRingUrsiniIdx : Fin nonUnitalRingUrsiniTerms.arity :=
  ⟨0, by rw [nonUnitalRingUrsiniTerms_arity]; exact Nat.zero_lt_one⟩

@[simp] theorem nonUnitalRingUrsiniTerms_evalZero (R : Type w) [NonUnitalRing R] :
    @UrsiniTerms.evalZero nonUnitalRingLang nonUnitalRingUrsiniTerms R
      (nonUnitalRingStructure R) = 0 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  rw [UrsiniTerms.evalZero_def, nonUnitalRingUrsiniTerms_zero, closedEval_nrZero]
  rfl

@[simp] theorem nonUnitalRingUrsiniTerms_evalAlpha (R : Type w) [NonUnitalRing R]
    (i : Fin nonUnitalRingUrsiniTerms.arity) (x y : R) :
    @UrsiniTerms.evalAlpha nonUnitalRingLang R (nonUnitalRingStructure R)
      nonUnitalRingUrsiniTerms i x y = x + -y := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  refine (evalAlpha_ofGroupTerms nonUnitalRingZeroTerm
    (nonUnitalRingNegTerm (Term.var 0))
    (nonUnitalRingAddTerm (Term.var 0) (Term.var 1)) i x y).trans ?_
  simp only [realize_nrAdd, realize_nrNeg, Term.realize_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rfl

@[simp] theorem nonUnitalRingUrsiniTerms_evalTheta (R : Type w) [NonUnitalRing R]
    (h : Fin nonUnitalRingUrsiniTerms.arity → R) (b : R) :
    @UrsiniTerms.evalTheta nonUnitalRingLang R (nonUnitalRingStructure R)
      nonUnitalRingUrsiniTerms h b = h nonUnitalRingUrsiniIdx + b := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  refine (evalTheta_ofGroupTerms nonUnitalRingZeroTerm
    (nonUnitalRingNegTerm (Term.var 0))
    (nonUnitalRingAddTerm (Term.var 0) (Term.var 1)) h b).trans ?_
  simp only [realize_nrAdd, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rfl

/-- `nonUnitalRingVariety` is BIT speciale via `nonUnitalRingUrsiniTerms`. -/
theorem nonUnitalRingVariety_satisfiesUrsiniTerms :
    SatisfiesUrsiniTerms nonUnitalRingVariety nonUnitalRingUrsiniTerms := by
  refine Variety.satisfiesUrsiniTerms_of_groupTerms _ _ _ ?_ ?_
  · intro R _ hR x
    obtain ⟨inst, hstr⟩ := exists_nonUnitalRing_of_models_nonUnitalRingVariety hR
    subst hstr; let _ : NonUnitalRing R := inst
    let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
    rw [realize_nrAdd, realize_nrNeg, Term.realize_var, closedEval_nrZero]
    exact add_neg_cancel x
  · intro R _ hR x y
    obtain ⟨inst, hstr⟩ := exists_nonUnitalRing_of_models_nonUnitalRingVariety hR
    subst hstr; let _ : NonUnitalRing R := inst
    let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
    rw [realize_nrAdd, realize_nrAdd, realize_nrNeg, Term.realize_var]
    exact neg_add_cancel_right x y

/-- `nonUnitalRingVariety` is ideal-determined at `0`. -/
theorem nonUnitalRingVariety_isIdealDetermined :
    Variety.IsIdealDetermined.{0, 0, w} nonUnitalRingVariety nonUnitalRingUrsiniTerms.zero :=
  nonUnitalRingVariety_satisfiesUrsiniTerms.isIdealDetermined

private theorem nonUnitalRing_closedTerm_realize_eq_zero {R : Type w} [NonUnitalRing R]
    (t : nonUnitalRingLang.Term Empty) :
    @Term.realize nonUnitalRingLang R (nonUnitalRingStructure R) Empty Empty.elim t = 0 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  induction t with
  | var e => exact e.elim
  | func f ts ih =>
    cases f with
    | zero => exact funMap_nrZero _
    | add =>
      change Structure.funMap (L := nonUnitalRingLang) .add _ = 0
      rw [funMap_nrAdd, ih 0, ih 1]; exact add_zero (0 : R)
    | neg =>
      change Structure.funMap (L := nonUnitalRingLang) .neg _ = 0
      rw [funMap_nrNeg, ih 0]; exact neg_zero
    | mul =>
      change Structure.funMap (L := nonUnitalRingLang) .mul _ = 0
      rw [funMap_nrMul, ih 0, ih 1]; exact mul_zero (0 : R)

/-- `nonUnitalRingVariety` is pointed at `0`. -/
theorem nonUnitalRingVariety_isPointed :
    nonUnitalRingVariety.IsPointed nonUnitalRingUrsiniTerms.zero := by
  rw [Variety.isPointed_iff]
  intro d R _ hR
  obtain ⟨inst, hstr⟩ := exists_nonUnitalRing_of_models_nonUnitalRingVariety hR
  subst hstr; let _ : NonUnitalRing R := inst
  rw [closedEval_def, nonUnitalRingUrsiniTerms_zero, closedEval_nrZero]
  exact (nonUnitalRing_closedTerm_realize_eq_zero d).trans rfl

/-- `nonUnitalRingVariety` is semi-abelian (Section 1, line 92). -/
theorem nonUnitalRingVariety_isSemiAbelian :
    @IsSemiAbelian (Variety.ModelCat.{0, 0, w} nonUnitalRingVariety) _
      nonUnitalRingVariety_isPointed.hasZeroMorphisms :=
  nonUnitalRingVariety_isPointed.isSemiAbelian.{0, 0, w}
    nonUnitalRingVariety_satisfiesUrsiniTerms

/-- Existential witness that `Variety.ModelCat.{0, 0, w} nonUnitalRingVariety` is semi-abelian. -/
theorem exists_isSemiAbelian_nonUnitalRingVariety :
    ∃ (hz : HasZeroMorphisms (Variety.ModelCat.{0, 0, w} nonUnitalRingVariety)),
      @IsSemiAbelian (Variety.ModelCat.{0, 0, w} nonUnitalRingVariety) _ hz :=
  ⟨nonUnitalRingVariety_isPointed.hasZeroMorphisms, nonUnitalRingVariety_isSemiAbelian⟩

end SemiAbelianity

/-! ### 3. Ideal-Determining Term Set `{y₁ + y₂, -y, x * y, y * x}` and `TwoSidedIdeal` -/

section NonUnitalRingIdealTerms

/-- Pure-ideal addition split term `y₁ + y₂` for non-unital rings. -/
@[expose] def nonUnitalRingAddIdealTerm : nonUnitalRingLang.SplitTerm :=
  ⟨0, 2, nonUnitalRingAddTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))⟩
/-- Pure-ideal negation split term `-y` for non-unital rings. -/
@[expose] def nonUnitalRingNegIdealTerm : nonUnitalRingLang.SplitTerm :=
  ⟨0, 1, nonUnitalRingNegTerm (Term.var (Sum.inr 0))⟩
/-- Left-multiplication split term `x * y` for non-unital rings. -/
@[expose] def nonUnitalRingLeftMulIdealTerm : nonUnitalRingLang.SplitTerm :=
  ⟨1, 1, nonUnitalRingMulTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))⟩
/-- Right-multiplication split term `y * x` for non-unital rings. -/
@[expose] def nonUnitalRingRightMulIdealTerm : nonUnitalRingLang.SplitTerm :=
  ⟨1, 1, nonUnitalRingMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))⟩

@[simp] theorem eval_nonUnitalRingAddIdealTerm (R : Type w) [NonUnitalRing R]
    (x : Fin 0 → R) (y : Fin 2 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      nonUnitalRingAddIdealTerm x y = y 0 + y 1 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  refine (SplitTerm.eval_def nonUnitalRingAddIdealTerm x y).trans ?_
  simp only [nonUnitalRingAddIdealTerm, realize_nrAdd, Term.realize_var, Sum.elim_inr]
  rfl

@[simp] theorem eval_nonUnitalRingNegIdealTerm (R : Type w) [NonUnitalRing R]
    (x : Fin 0 → R) (y : Fin 1 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      nonUnitalRingNegIdealTerm x y = -y 0 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  refine (SplitTerm.eval_def nonUnitalRingNegIdealTerm x y).trans ?_
  simp only [nonUnitalRingNegIdealTerm, realize_nrNeg, Term.realize_var, Sum.elim_inr]
  rfl

@[simp] theorem eval_nonUnitalRingLeftMulIdealTerm (R : Type w) [NonUnitalRing R]
    (x : Fin 1 → R) (y : Fin 1 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      nonUnitalRingLeftMulIdealTerm x y = x 0 * y 0 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  refine (SplitTerm.eval_def nonUnitalRingLeftMulIdealTerm x y).trans ?_
  simp only [nonUnitalRingLeftMulIdealTerm, realize_nrMul, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr]
  rfl

@[simp] theorem eval_nonUnitalRingRightMulIdealTerm (R : Type w) [NonUnitalRing R]
    (x : Fin 1 → R) (y : Fin 1 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      nonUnitalRingRightMulIdealTerm x y = y 0 * x 0 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  refine (SplitTerm.eval_def nonUnitalRingRightMulIdealTerm x y).trans ?_
  simp only [nonUnitalRingRightMulIdealTerm, realize_nrMul, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr]
  rfl

@[simp] theorem closedSet_nonUnitalRingAddIdealTerm_iff (R : Type w) [NonUnitalRing R]
    (H : Set R) :
    @SplitTerm.ClosedSet nonUnitalRingLang R (nonUnitalRingStructure R)
      nonUnitalRingAddIdealTerm H ↔ ∀ ⦃a b : R⦄, a ∈ H → b ∈ H → a + b ∈ H := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a b ha hb ↦ (eval_nonUnitalRingAddIdealTerm R Fin.elim0 ![a, b]) ▸
      hc Fin.elim0 ![a, b] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun hadd (x : Fin 0 → R) (y : Fin 2 → R) hy ↦
      (eval_nonUnitalRingAddIdealTerm R x y).symm ▸ hadd (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

@[simp] theorem closedSet_nonUnitalRingNegIdealTerm_iff (R : Type w) [NonUnitalRing R]
    (H : Set R) :
    @SplitTerm.ClosedSet nonUnitalRingLang R (nonUnitalRingStructure R)
      nonUnitalRingNegIdealTerm H ↔ ∀ ⦃a : R⦄, a ∈ H → -a ∈ H := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a ha ↦ (eval_nonUnitalRingNegIdealTerm R Fin.elim0 ![a]) ▸
      hc Fin.elim0 ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun hneg (x : Fin 0 → R) (y : Fin 1 → R) hy ↦
      (eval_nonUnitalRingNegIdealTerm R x y).symm ▸ hneg (hy (0 : Fin 1))⟩

@[simp] theorem closedSet_nonUnitalRingLeftMulIdealTerm_iff (R : Type w) [NonUnitalRing R]
    (H : Set R) :
    @SplitTerm.ClosedSet nonUnitalRingLang R (nonUnitalRingStructure R)
      nonUnitalRingLeftMulIdealTerm H ↔ ∀ (r : R) ⦃a : R⦄, a ∈ H → r * a ∈ H := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc r a ha ↦ (eval_nonUnitalRingLeftMulIdealTerm R ![r] ![a]) ▸
      hc ![r] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun hmul (x : Fin 1 → R) (y : Fin 1 → R) hy ↦
      (eval_nonUnitalRingLeftMulIdealTerm R x y).symm ▸ hmul (x 0) (hy (0 : Fin 1))⟩

@[simp] theorem closedSet_nonUnitalRingRightMulIdealTerm_iff (R : Type w) [NonUnitalRing R]
    (H : Set R) :
    @SplitTerm.ClosedSet nonUnitalRingLang R (nonUnitalRingStructure R)
      nonUnitalRingRightMulIdealTerm H ↔ ∀ (r : R) ⦃a : R⦄, a ∈ H → a * r ∈ H := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc r a ha ↦ (eval_nonUnitalRingRightMulIdealTerm R ![r] ![a]) ▸
      hc ![r] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun hmul (x : Fin 1 → R) (y : Fin 1 → R) hy ↦
      (eval_nonUnitalRingRightMulIdealTerm R x y).symm ▸ hmul (x 0) (hy (0 : Fin 1))⟩

/-- The four-element ideal-determining term set `{y₁ + y₂, -y, x * y, y * x}` for non-unital
rings (`rng`s, Section 3, line 444). -/
def nonUnitalRingIdealTermSet : Set nonUnitalRingLang.SplitTerm :=
  {nonUnitalRingAddIdealTerm, nonUnitalRingNegIdealTerm,
    nonUnitalRingLeftMulIdealTerm, nonUnitalRingRightMulIdealTerm}
theorem nonUnitalRingIdealTermSet_def : nonUnitalRingIdealTermSet =
    {nonUnitalRingAddIdealTerm, nonUnitalRingNegIdealTerm,
      nonUnitalRingLeftMulIdealTerm, nonUnitalRingRightMulIdealTerm} := by rfl
@[simp, grind =] theorem mem_nonUnitalRingIdealTermSet_iff {t : nonUnitalRingLang.SplitTerm} :
    t ∈ nonUnitalRingIdealTermSet ↔
      t = nonUnitalRingAddIdealTerm ∨ t = nonUnitalRingNegIdealTerm ∨
        t = nonUnitalRingLeftMulIdealTerm ∨ t = nonUnitalRingRightMulIdealTerm := by
  rw [nonUnitalRingIdealTermSet_def]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem nr_eval_thetaIdealSplitTerm (R : Type w) [NonUnitalRing R]
    (x : Fin 0 → R) (y : Fin 2 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      (thetaIdealSplitTerm nonUnitalRingUrsiniTerms) x y = y 0 + y 1 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  refine (eval_thetaIdealSplitTerm nonUnitalRingUrsiniTerms x y).trans
    ((nonUnitalRingUrsiniTerms_evalTheta R (Fin.init y)
      (y (Fin.last nonUnitalRingUrsiniTerms.arity))).trans ?_)
  exact congrArg₂ (· + ·)
    ((congrFun Fin.init_def nonUnitalRingUrsiniIdx).trans (congrArg y (Fin.ext rfl)))
    (congrArg y (Fin.ext rfl))

private theorem nr_eval_alphaZeroSplitTerm (R : Type w) [NonUnitalRing R]
    (i : Fin nonUnitalRingUrsiniTerms.arity) (x : Fin 0 → R) (y : Fin 1 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      (alphaZeroSplitTerm nonUnitalRingUrsiniTerms i) x y = y 0 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  refine (eval_alphaZeroSplitTerm nonUnitalRingUrsiniTerms i x y).trans ?_
  rw [nonUnitalRingUrsiniTerms_evalZero, nonUnitalRingUrsiniTerms_evalAlpha, neg_zero, add_zero]

private theorem nr_eval_alphaDiagThetaSplitTerm (R : Type w) [NonUnitalRing R]
    (i : Fin nonUnitalRingUrsiniTerms.arity) (x : Fin 1 → R) (y : Fin 2 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      (alphaDiagThetaSplitTerm nonUnitalRingUrsiniTerms i) x y = y 0 + -y 1 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  refine (eval_alphaDiagThetaSplitTerm nonUnitalRingUrsiniTerms i x y).trans ?_
  rw [nonUnitalRingUrsiniTerms_evalTheta, nonUnitalRingUrsiniTerms_evalTheta,
    nonUnitalRingUrsiniTerms_evalAlpha]
  have hinl : y (finSumFinEquiv (m := nonUnitalRingUrsiniTerms.arity)
      (n := nonUnitalRingUrsiniTerms.arity) (Sum.inl nonUnitalRingUrsiniIdx)) = y 0 :=
    congrArg y ((finSumFinEquiv_apply_left nonUnitalRingUrsiniIdx).trans (Fin.ext rfl))
  have hinr : y (finSumFinEquiv (m := nonUnitalRingUrsiniTerms.arity)
      (n := nonUnitalRingUrsiniTerms.arity) (Sum.inr nonUnitalRingUrsiniIdx)) = y 1 :=
    congrArg y ((finSumFinEquiv_apply_right nonUnitalRingUrsiniIdx).trans (Fin.ext rfl))
  refine (congrArg₂ (fun a b ↦ (a + x 0) + -(b + x 0)) hinl hinr).trans ?_
  abel

private theorem nr_eval_alphaFunSingleThetaSplitTerm_neg (R : Type w) [NonUnitalRing R]
    (i : Fin nonUnitalRingUrsiniTerms.arity) (x : Fin 1 → R) (y : Fin 1 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      (alphaFunSingleThetaSplitTerm nonUnitalRingUrsiniTerms NonUnitalRingFunc.neg i 0) x y =
      -y 0 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  have hθ : nonUnitalRingUrsiniTerms.evalTheta y (x 0) = y 0 + x 0 :=
    nonUnitalRingUrsiniTerms_evalTheta R y (x 0)
  refine (eval_alphaFunSingleThetaSplitTerm nonUnitalRingUrsiniTerms
    NonUnitalRingFunc.neg i 0 x y).trans ?_
  refine (congrArg (fun z ↦ nonUnitalRingUrsiniTerms.evalAlpha i
    (Structure.funMap (L := nonUnitalRingLang) .neg (Function.update x 0 z))
    (Structure.funMap (L := nonUnitalRingLang) .neg x)) hθ).trans ?_
  rw [nonUnitalRingUrsiniTerms_evalAlpha, funMap_nrNeg, funMap_nrNeg, Function.update_self]
  change -(y 0 + x 0) + -(-x 0) = -y 0
  abel

private theorem nr_eval_alphaFunSingleThetaSplitTerm_add_zero (R : Type w) [NonUnitalRing R]
    (i : Fin nonUnitalRingUrsiniTerms.arity) (x : Fin 2 → R) (y : Fin 1 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      (alphaFunSingleThetaSplitTerm nonUnitalRingUrsiniTerms NonUnitalRingFunc.add i 0) x y =
      y 0 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  have hθ : nonUnitalRingUrsiniTerms.evalTheta y (x 0) = y 0 + x 0 :=
    nonUnitalRingUrsiniTerms_evalTheta R y (x 0)
  refine (eval_alphaFunSingleThetaSplitTerm nonUnitalRingUrsiniTerms
    NonUnitalRingFunc.add i 0 x y).trans ?_
  refine (congrArg (fun z ↦ nonUnitalRingUrsiniTerms.evalAlpha i
    (Structure.funMap (L := nonUnitalRingLang) .add (Function.update x 0 z))
    (Structure.funMap (L := nonUnitalRingLang) .add x)) hθ).trans ?_
  rw [nonUnitalRingUrsiniTerms_evalAlpha, funMap_nrAdd, funMap_nrAdd, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  change ((y 0 + x 0) + x 1) + -(x 0 + x 1) = y 0
  abel

private theorem nr_eval_alphaFunSingleThetaSplitTerm_add_one (R : Type w) [NonUnitalRing R]
    (i : Fin nonUnitalRingUrsiniTerms.arity) (x : Fin 2 → R) (y : Fin 1 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      (alphaFunSingleThetaSplitTerm nonUnitalRingUrsiniTerms NonUnitalRingFunc.add i 1) x y =
      y 0 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  have hθ : nonUnitalRingUrsiniTerms.evalTheta y (x 1) = y 0 + x 1 :=
    nonUnitalRingUrsiniTerms_evalTheta R y (x 1)
  refine (eval_alphaFunSingleThetaSplitTerm nonUnitalRingUrsiniTerms
    NonUnitalRingFunc.add i 1 x y).trans ?_
  refine (congrArg (fun z ↦ nonUnitalRingUrsiniTerms.evalAlpha i
    (Structure.funMap (L := nonUnitalRingLang) .add (Function.update x 1 z))
    (Structure.funMap (L := nonUnitalRingLang) .add x)) hθ).trans ?_
  rw [nonUnitalRingUrsiniTerms_evalAlpha, funMap_nrAdd, funMap_nrAdd,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
  change (x 0 + (y 0 + x 1)) + -(x 0 + x 1) = y 0
  abel

private theorem nr_eval_alphaFunSingleThetaSplitTerm_mul_zero (R : Type w) [NonUnitalRing R]
    (i : Fin nonUnitalRingUrsiniTerms.arity) (x : Fin 2 → R) (y : Fin 1 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      (alphaFunSingleThetaSplitTerm nonUnitalRingUrsiniTerms NonUnitalRingFunc.mul i 0) x y =
      y 0 * x 1 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  have hθ : nonUnitalRingUrsiniTerms.evalTheta y (x 0) = y 0 + x 0 :=
    nonUnitalRingUrsiniTerms_evalTheta R y (x 0)
  refine (eval_alphaFunSingleThetaSplitTerm nonUnitalRingUrsiniTerms
    NonUnitalRingFunc.mul i 0 x y).trans ?_
  refine (congrArg (fun z ↦ nonUnitalRingUrsiniTerms.evalAlpha i
    (Structure.funMap (L := nonUnitalRingLang) .mul (Function.update x 0 z))
    (Structure.funMap (L := nonUnitalRingLang) .mul x)) hθ).trans ?_
  rw [nonUnitalRingUrsiniTerms_evalAlpha, funMap_nrMul, funMap_nrMul, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  change (y 0 + x 0) * x 1 + -(x 0 * x 1) = y 0 * x 1
  rw [add_mul]; abel

private theorem nr_eval_alphaFunSingleThetaSplitTerm_mul_one (R : Type w) [NonUnitalRing R]
    (i : Fin nonUnitalRingUrsiniTerms.arity) (x : Fin 2 → R) (y : Fin 1 → R) :
    @SplitTerm.eval nonUnitalRingLang R (nonUnitalRingStructure R)
      (alphaFunSingleThetaSplitTerm nonUnitalRingUrsiniTerms NonUnitalRingFunc.mul i 1) x y =
      x 0 * y 0 := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  have hθ : nonUnitalRingUrsiniTerms.evalTheta y (x 1) = y 0 + x 1 :=
    nonUnitalRingUrsiniTerms_evalTheta R y (x 1)
  refine (eval_alphaFunSingleThetaSplitTerm nonUnitalRingUrsiniTerms
    NonUnitalRingFunc.mul i 1 x y).trans ?_
  refine (congrArg (fun z ↦ nonUnitalRingUrsiniTerms.evalAlpha i
    (Structure.funMap (L := nonUnitalRingLang) .mul (Function.update x 1 z))
    (Structure.funMap (L := nonUnitalRingLang) .mul x)) hθ).trans ?_
  rw [nonUnitalRingUrsiniTerms_evalAlpha, funMap_nrMul, funMap_nrMul,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self]
  change x 0 * (y 0 + x 1) + -(x 0 * x 1) = x 0 * y 0
  rw [mul_add]; abel

/-- Every member of `nonUnitalRingIdealTermSet` is a `0`-ideal term of `nonUnitalRingVariety`. -/
theorem isIdealTerm_of_mem_nonUnitalRingIdealTermSet {t : nonUnitalRingLang.SplitTerm}
    (ht : t ∈ nonUnitalRingIdealTermSet) :
    nonUnitalRingVariety.IsIdealTerm nonUnitalRingUrsiniTerms.zero t := by
  rw [Variety.isIdealTerm_iff]
  intro A _ hA
  obtain ⟨inst, hstr⟩ := exists_nonUnitalRing_of_models_nonUnitalRingVariety hA
  subst hstr; let _ : NonUnitalRing A := inst
  let _ : nonUnitalRingLang.Structure A := nonUnitalRingStructure A
  have hc : closedEval nonUnitalRingUrsiniTerms.zero A = 0 := by
    rw [← UrsiniTerms.evalZero_def, nonUnitalRingUrsiniTerms_evalZero]
  rcases mem_nonUnitalRingIdealTermSet_iff.mp ht with rfl | rfl | rfl | rfl
  · exact (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin 0 → A) ↦
      (eval_nonUnitalRingAddIdealTerm A x _).trans (by rw [hc, add_zero])
  · exact (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin 0 → A) ↦
      (eval_nonUnitalRingNegIdealTerm A x _).trans (by rw [hc, neg_zero])
  · exact (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin 1 → A) ↦
      (eval_nonUnitalRingLeftMulIdealTerm A x _).trans (by rw [hc, mul_zero])
  · exact (SplitTerm.isIdealTermIn_iff _ _ A).mpr fun (x : Fin 1 → A) ↦
      (eval_nonUnitalRingRightMulIdealTerm A x _).trans (by rw [hc, zero_mul])

/-- **Non-Unital Ring Ideal-Determining Term Set** (Section 3, line 444):
`{y₁ + y₂, -y, x * y, y * x}` determines `0`-ideals in `nonUnitalRingVariety`. -/
theorem determinesIdeals_nonUnitalRingIdealTermSet :
    Variety.DeterminesIdeals.{0, 0, w} nonUnitalRingVariety
      nonUnitalRingUrsiniTerms.zero nonUnitalRingIdealTermSet := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_of_mem_nonUnitalRingIdealTermSet ht, fun A _ hA H hne ↦
    ⟨fun hring ↦ ?_, fun hH _ ht ↦ hH.closed (isIdealTerm_of_mem_nonUnitalRingIdealTermSet ht)⟩⟩
  rw [(determinesIdeals_idealTermSetIV nonUnitalRingVariety_satisfiesUrsiniTerms).isZeroIdeal_iff
    hA hne]
  obtain ⟨inst, hstr⟩ := exists_nonUnitalRing_of_models_nonUnitalRingVariety hA
  subst hstr; let _ : NonUnitalRing A := inst
  let _ : nonUnitalRingLang.Structure A := nonUnitalRingStructure A
  have hadd := (closedSet_nonUnitalRingAddIdealTerm_iff A H).mp
    (hring _ (mem_nonUnitalRingIdealTermSet_iff.mpr (Or.inl rfl)))
  have hneg := (closedSet_nonUnitalRingNegIdealTerm_iff A H).mp
    (hring _ (mem_nonUnitalRingIdealTermSet_iff.mpr (Or.inr (Or.inl rfl))))
  have hlmul := (closedSet_nonUnitalRingLeftMulIdealTerm_iff A H).mp
    (hring _ (mem_nonUnitalRingIdealTermSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))))
  have hrmul := (closedSet_nonUnitalRingRightMulIdealTerm_iff A H).mp
    (hring _ (mem_nonUnitalRingIdealTermSet_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))))
  intro t ht
  rcases mem_idealTermSetIV_iff.mp ht with (((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨_, f, i, j, rfl⟩)
  · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 0 → A) (y : Fin 2 → A) hy ↦
      (nr_eval_thetaIdealSplitTerm A x y).symm ▸ hadd (hy (0 : Fin 2)) (hy (1 : Fin 2))
  · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 0 → A) (y : Fin 1 → A) hy ↦
      (nr_eval_alphaZeroSplitTerm A i x y).symm ▸ hy (0 : Fin 1)
  · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 1 → A) (y : Fin 2 → A) hy ↦
      (nr_eval_alphaDiagThetaSplitTerm A i x y).symm ▸
        hadd (hy (0 : Fin 2)) (hneg (hy (1 : Fin 2)))
  · cases f with
    | zero => exact j.elim0
    | neg =>
        fin_cases j
        exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 1 → A) (y : Fin 1 → A) hy ↦
          (nr_eval_alphaFunSingleThetaSplitTerm_neg A i x y).symm ▸ hneg (hy (0 : Fin 1))
    | add =>
        fin_cases j
        · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 2 → A) (y : Fin 1 → A) hy ↦
            (nr_eval_alphaFunSingleThetaSplitTerm_add_zero A i x y).symm ▸ hy (0 : Fin 1)
        · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 2 → A) (y : Fin 1 → A) hy ↦
            (nr_eval_alphaFunSingleThetaSplitTerm_add_one A i x y).symm ▸ hy (0 : Fin 1)
    | mul =>
        fin_cases j
        · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 2 → A) (y : Fin 1 → A) hy ↦
            (nr_eval_alphaFunSingleThetaSplitTerm_mul_zero A i x y).symm ▸
              hrmul (x 1) (hy (0 : Fin 1))
        · exact (SplitTerm.closedSet_iff _ H).mpr fun (x : Fin 2 → A) (y : Fin 1 → A) hy ↦
            (nr_eval_alphaFunSingleThetaSplitTerm_mul_one A i x y).symm ▸
              hlmul (x 0) (hy (0 : Fin 1))

/-- In any associative non-unital ring `R`, a subset `H : Set R` is a `0`-ideal in
`nonUnitalRingVariety` if and only if `H` is the carrier of a two-sided ideal
`I : TwoSidedIdeal R`. -/
theorem isZeroIdeal_nonUnitalRingVariety_iff_exists_twoSidedIdeal (R : Type w) [NonUnitalRing R]
    (H : Set R) :
    @Variety.IsZeroIdeal nonUnitalRingLang R (nonUnitalRingStructure R) nonUnitalRingVariety
      nonUnitalRingUrsiniTerms.zero H ↔ ∃ I : TwoSidedIdeal R, (I : Set R) = H := by
  let _ : nonUnitalRingLang.Structure R := nonUnitalRingStructure R
  refine ⟨fun hH ↦ ?_, fun ⟨I, hset⟩ ↦ ?_⟩
  · obtain ⟨h₀, hh₀⟩ := hH.nonempty
    have hring := (determinesIdeals_nonUnitalRingIdealTermSet.isZeroIdeal_iff
      (models_nonUnitalRingVariety_of_nonUnitalRing R) hH.nonempty).mp hH
    have hadd := (closedSet_nonUnitalRingAddIdealTerm_iff R H).mp
      (hring _ (mem_nonUnitalRingIdealTermSet_iff.mpr (Or.inl rfl)))
    have hneg := (closedSet_nonUnitalRingNegIdealTerm_iff R H).mp
      (hring _ (mem_nonUnitalRingIdealTermSet_iff.mpr (Or.inr (Or.inl rfl))))
    have hlmul := (closedSet_nonUnitalRingLeftMulIdealTerm_iff R H).mp
      (hring _ (mem_nonUnitalRingIdealTermSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))))
    have hrmul := (closedSet_nonUnitalRingRightMulIdealTerm_iff R H).mp
      (hring _ (mem_nonUnitalRingIdealTermSet_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))))
    have hzero : (0 : R) ∈ H := by simpa using hadd hh₀ (hneg hh₀)
    exact ⟨TwoSidedIdeal.mk' H hzero (fun hx hy ↦ hadd hx hy) (fun hx ↦ hneg hx)
      (fun {x y} hy ↦ hlmul x hy) (fun {x y} hx ↦ hrmul y hx), TwoSidedIdeal.coe_mk' _ _ _ _ _ _⟩
  · subst hset
    refine (determinesIdeals_nonUnitalRingIdealTermSet.isZeroIdeal_iff
      (models_nonUnitalRingVariety_of_nonUnitalRing R) ⟨0, I.zero_mem⟩).mpr fun t ht ↦ ?_
    rcases mem_nonUnitalRingIdealTermSet_iff.mp ht with rfl | rfl | rfl | rfl
    · exact (closedSet_nonUnitalRingAddIdealTerm_iff R I).mpr fun _ _ ha hb ↦ I.add_mem ha hb
    · exact (closedSet_nonUnitalRingNegIdealTerm_iff R I).mpr fun _ ha ↦ I.neg_mem ha
    · exact (closedSet_nonUnitalRingLeftMulIdealTerm_iff R I).mpr fun r a ha ↦ I.mul_mem_left r a ha
    · exact (closedSet_nonUnitalRingRightMulIdealTerm_iff R I).mpr fun r a ha ↦
        I.mul_mem_right a r ha

end NonUnitalRingIdealTerms

end Papers.arxiv_2103_01561

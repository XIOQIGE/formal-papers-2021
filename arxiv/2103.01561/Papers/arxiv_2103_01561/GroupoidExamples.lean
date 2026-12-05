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

/-!
# Right Divisible Involutory Groupoids and Right Semi-Loops

Formalization of the right divisible involutory groupoid and right semi-loop examples in
Section 3 (lines 537–544) of Dali Zangurashvili, *Ideals in BIT speciale varieties*
(`arXiv:2103.01561`), under standard Lean axioms:

- **Equational varieties `(3.5)`–`(3.7)`**: `RightDivFunc` (`{e, ·, /}`), `rightDivGroupoidLang`,
  `divInvolGroupoidVariety` (`(3.5)`–`(3.6)`), `rightSemiLoopVariety` (`(3.5)`–`(3.7)`), group
  models, and a separating model on `ℕ` witnessing strict inclusion
  (`exists_models_divInvolGroupoid_not_rightSemiLoop`).
- **Pointed BIT speciale and semi-abelian structure**: `rightDivUrsiniTerms` (`(3.1)`),
  `divInvolGroupoidVariety_satisfiesUrsiniTerms`, `rightSemiLoopVariety_satisfiesUrsiniTerms`,
  pointedness (`divInvolGroupoidVariety_isPointed`, `rightSemiLoopVariety_isPointed`), and explicit
  semi-abelianity theorems (`divInvolGroupoidVariety_isSemiAbelian`,
  `rightSemiLoopVariety_isSemiAbelian`).
- **Halaš and Bělohlávek–Chajda ideal-determining sets**: `halasTermSet` (`(3.11)`–`(3.13)`) and
  `belohlavekChajdaTermSet` (`(3.11)`, `(3.26)`, `(3.27)`), proved to determine `e`-ideals in both
  `divInvolGroupoidVariety` and `rightSemiLoopVariety`.

## Main declarations

- `Papers.«arxiv-2103.01561».RightDivFunc`,
  `Papers.«arxiv-2103.01561».rightDivGroupoidLang`,
  `Papers.«arxiv-2103.01561».divInvolGroupoidVariety`,
  `Papers.«arxiv-2103.01561».rightSemiLoopVariety`,
  `Papers.«arxiv-2103.01561».rightDivUrsiniTerms`.
- `Papers.«arxiv-2103.01561».divInvolGroupoidVariety_isSemiAbelian`,
  `Papers.«arxiv-2103.01561».rightSemiLoopVariety_isSemiAbelian`.
- `Papers.«arxiv-2103.01561».halasTermSet`,
  `Papers.«arxiv-2103.01561».belohlavekChajdaTermSet`,
  `Papers.«arxiv-2103.01561».determinesIdeals_divInvolGroupoid_halasTermSet`,
  `Papers.«arxiv-2103.01561».determinesIdeals_rightSemiLoop_halasTermSet`,
  `Papers.«arxiv-2103.01561».determinesIdeals_divInvolGroupoid_belohlavekChajdaTermSet`,
  `Papers.«arxiv-2103.01561».determinesIdeals_rightSemiLoop_belohlavekChajdaTermSet`.

## Source correspondence

- `main.tex` (`arXiv:2103.01561`):
  - Section 1, line 92 (semi-abelianity of semi-loops and divisible involutory groupoids):
    `divInvolGroupoidVariety_isSemiAbelian`, `rightSemiLoopVariety_isSemiAbelian`.
  - Section 3, lines 537–544: right semi-loops `(3.5)`–`(3.7)`, divisible involutory groupoids
    `(3.5)`–`(3.6)`, Halaš's terms `(3.11)`–`(3.13)` (`halasTermSet`), and Bělohlávek–Chajda's
    terms `(3.11), (3.26), (3.27)` (`belohlavekChajdaTermSet`).

## Formalization notes

In line 537, the prose cross-reference "(3.13) and (3.14)" preceding
"i.e. the terms (3.26), (3.27)" refers to `(3.12)` and `(3.13)`, as displayed in `(3.26)`–`(3.27)`).
-/

public section

universe w

namespace Papers.arxiv_2103_01561

open FirstOrder FirstOrder.Language CategoryTheory CategoryTheory.Limits

/-! ### Right Divisible Involutory Groupoids and Right Semi-Loops (Lines 537–544) -/

section RightDivisibleGroupoidsAndSemiLoops

/-- Function symbols `{e, ·, /}` for right divisible involutory groupoids and right semi-loops. -/
inductive RightDivFunc : ℕ → Type
  /-- Distinguished constant symbol `e`. -/ | one : RightDivFunc 0
  /-- Binary multiplication symbol `·`. -/ | mul : RightDivFunc 2
  /-- Binary right division symbol `/`. -/ | rdiv : RightDivFunc 2

/-- Algebraic language `{e, ·, /}` of right divisible groupoids and right semi-loops. -/
@[expose] def rightDivGroupoidLang : Language.{0, 0} :=
  { Functions := RightDivFunc, Relations := fun _ ↦ Empty }

local instance instIsAlgebraicRightDivGroupoidLang : rightDivGroupoidLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Constant term `e` in `rightDivGroupoidLang`. -/
@[expose] def rightDivOneTerm {α : Type*} : rightDivGroupoidLang.Term α :=
  Term.func RightDivFunc.one Fin.elim0
/-- Multiplication term `t₁ * t₂` in `rightDivGroupoidLang`. -/
@[expose] def rightDivMulTerm {α : Type*} (t₁ t₂ : rightDivGroupoidLang.Term α) :
    rightDivGroupoidLang.Term α := Term.func RightDivFunc.mul ![t₁, t₂]
/-- Right division term `t₁ / t₂` in `rightDivGroupoidLang`. -/
@[expose] def rightDivRdivTerm {α : Type*} (t₁ t₂ : rightDivGroupoidLang.Term α) :
    rightDivGroupoidLang.Term α := Term.func RightDivFunc.rdiv ![t₁, t₂]

private def rdOne (A : Type w) [rightDivGroupoidLang.Structure A] : A :=
  Structure.funMap (L := rightDivGroupoidLang) .one Fin.elim0
private def rdMul {A : Type w} [rightDivGroupoidLang.Structure A] (x y : A) : A :=
  Structure.funMap (L := rightDivGroupoidLang) .mul ![x, y]
private def rdRdiv {A : Type w} [rightDivGroupoidLang.Structure A] (x y : A) : A :=
  Structure.funMap (L := rightDivGroupoidLang) .rdiv ![x, y]
private theorem funMap_rdOne {A : Type w} [rightDivGroupoidLang.Structure A] (xs : Fin 0 → A) :
    Structure.funMap (L := rightDivGroupoidLang) .one xs = rdOne A :=
  congrArg _ (Subsingleton.elim xs Fin.elim0)
private theorem funMap_rdMul {A : Type w} [rightDivGroupoidLang.Structure A] (xs : Fin 2 → A) :
    Structure.funMap (L := rightDivGroupoidLang) .mul xs = rdMul (xs 0) (xs 1) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
private theorem funMap_rdRdiv {A : Type w} [rightDivGroupoidLang.Structure A] (xs : Fin 2 → A) :
    Structure.funMap (L := rightDivGroupoidLang) .rdiv xs = rdRdiv (xs 0) (xs 1) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
@[simp] private theorem realize_rightDivOneTerm {A : Type w} [rightDivGroupoidLang.Structure A]
    {α : Type*} (v : α → A) : (rightDivOneTerm : rightDivGroupoidLang.Term α).realize v = rdOne A :=
  funMap_rdOne _
@[simp] private theorem realize_rightDivMulTerm {A : Type w} [rightDivGroupoidLang.Structure A]
    {α : Type*} (t₁ t₂ : rightDivGroupoidLang.Term α) (v : α → A) :
    (rightDivMulTerm t₁ t₂).realize v = rdMul (t₁.realize v) (t₂.realize v) := funMap_rdMul _
@[simp] private theorem realize_rightDivRdivTerm {A : Type w} [rightDivGroupoidLang.Structure A]
    {α : Type*} (t₁ t₂ : rightDivGroupoidLang.Term α) (v : α → A) :
    (rightDivRdivTerm t₁ t₂).realize v = rdRdiv (t₁.realize v) (t₂.realize v) := funMap_rdRdiv _
@[simp] private theorem closedEval_rightDivOneTerm (A : Type w) [rightDivGroupoidLang.Structure A] :
    closedEval rightDivOneTerm A = rdOne A := by
  rw [closedEval_def]; exact realize_rightDivOneTerm Empty.elim

/-- Identity `(3.5)`: `x / x = e`. -/
def divInvolGroupoidEq35 : rightDivGroupoidLang.FinEquation :=
  ⟨1, rightDivRdivTerm (Term.var 0) (Term.var 0), rightDivOneTerm⟩
/-- Identity `(3.6)`: `(x / y) * y = x`. -/
def divInvolGroupoidEq36 : rightDivGroupoidLang.FinEquation :=
  ⟨2, rightDivMulTerm (rightDivRdivTerm (Term.var 0) (Term.var 1)) (Term.var 1), Term.var 0⟩
/-- Identity `(3.7)`: `(x * y) / y = x`. -/
def rightSemiLoopEq37 : rightDivGroupoidLang.FinEquation :=
  ⟨2, rightDivRdivTerm (rightDivMulTerm (Term.var 0) (Term.var 1)) (Term.var 1), Term.var 0⟩

/-- Variety of right divisible involutory groupoids defined by `(3.5)` and `(3.6)` (Halaš). -/
def divInvolGroupoidVariety : rightDivGroupoidLang.Variety :=
  ⟨{divInvolGroupoidEq35, divInvolGroupoidEq36}⟩
theorem divInvolGroupoidVariety_def :
    divInvolGroupoidVariety = ⟨{divInvolGroupoidEq35, divInvolGroupoidEq36}⟩ := by rfl

/-- Variety of right semi-loops defined by `(3.5)`–`(3.7)`. -/
def rightSemiLoopVariety : rightDivGroupoidLang.Variety :=
  ⟨{divInvolGroupoidEq35, divInvolGroupoidEq36, rightSemiLoopEq37}⟩
theorem rightSemiLoopVariety_def :
    rightSemiLoopVariety = ⟨{divInvolGroupoidEq35, divInvolGroupoidEq36, rightSemiLoopEq37}⟩ := by
  rfl

/-- Defining equations of `divInvolGroupoidVariety` are included in `rightSemiLoopVariety`. -/
theorem divInvolGroupoidVariety_equations_subset_rightSemiLoopVariety :
    divInvolGroupoidVariety.equations ⊆ rightSemiLoopVariety.equations := by
  rintro e (rfl | rfl); exacts [Or.inl rfl, Or.inr (Or.inl rfl)]

/-- Every model of `rightSemiLoopVariety` models `divInvolGroupoidVariety`. -/
theorem models_divInvolGroupoidVariety_of_rightSemiLoop {A : Type w}
    [rightDivGroupoidLang.Structure A] (hA : rightSemiLoopVariety.Models A) :
    divInvolGroupoidVariety.Models A := by
  rw [Variety.models_iff] at hA ⊢
  exact fun e he ↦ hA e (divInvolGroupoidVariety_equations_subset_rightSemiLoopVariety he)

private theorem rdRdiv_self {A : Type w} [rightDivGroupoidLang.Structure A]
    (hA : divInvolGroupoidVariety.Models A) (x : A) : rdRdiv x x = rdOne A := by
  simpa [divInvolGroupoidEq35] using satisfiesEquation_iff.mp
    ((Variety.models_iff _ _).mp hA divInvolGroupoidEq35 (Or.inl rfl)) ![x]
private theorem rdMul_rdRdiv_cancel {A : Type w} [rightDivGroupoidLang.Structure A]
    (hA : divInvolGroupoidVariety.Models A) (x y : A) : rdMul (rdRdiv x y) y = x := by
  simpa [divInvolGroupoidEq36] using satisfiesEquation_iff.mp
    ((Variety.models_iff _ _).mp hA divInvolGroupoidEq36 (Or.inr rfl)) ![x, y]
private theorem rdOne_rdMul {A : Type w} [rightDivGroupoidLang.Structure A]
    (hA : divInvolGroupoidVariety.Models A) (x : A) : rdMul (rdOne A) x = x := by
  rw [← rdRdiv_self hA x, rdMul_rdRdiv_cancel hA x x]

/-- Canonical `rightDivGroupoidLang` structure on any `Group G` (`e = 1`, `x * y`, `x * y⁻¹`). -/
@[instance_reducible]
def rightDivGroupoidStructureOfGroup (G : Type w) [Group G] : rightDivGroupoidLang.Structure G where
  funMap {k} f xs :=
    match k, f with
    | _, .one => 1
    | _, .mul => xs 0 * xs 1
    | _, .rdiv => xs 0 * (xs 1)⁻¹
  RelMap r := r.elim

/-- Every group `G` models `rightSemiLoopVariety`. -/
theorem models_rightSemiLoopVariety_of_group (G : Type w) [Group G] :
    @Variety.Models rightDivGroupoidLang rightSemiLoopVariety G
      (rightDivGroupoidStructureOfGroup G) := by
  let _ : rightDivGroupoidLang.Structure G := rightDivGroupoidStructureOfGroup G
  rw [Variety.models_iff, rightSemiLoopVariety_def]
  rintro e (rfl | rfl | rfl) <;> rw [satisfiesEquation_iff]
  · intro (v : Fin 1 → G); change v 0 * (v 0)⁻¹ = 1; exact mul_inv_cancel (v 0)
  · intro (v : Fin 2 → G); change (v 0 * (v 1)⁻¹) * v 1 = v 0
    exact inv_mul_cancel_right (v 0) (v 1)
  · intro (v : Fin 2 → G); change (v 0 * v 1) * (v 1)⁻¹ = v 0
    exact mul_inv_cancel_right (v 0) (v 1)

/-- Every group `G` models `divInvolGroupoidVariety`. -/
theorem models_divInvolGroupoidVariety_of_group (G : Type w) [Group G] :
    @Variety.Models rightDivGroupoidLang divInvolGroupoidVariety G
      (rightDivGroupoidStructureOfGroup G) :=
  @models_divInvolGroupoidVariety_of_rightSemiLoop G (rightDivGroupoidStructureOfGroup G)
    (models_rightSemiLoopVariety_of_group G)

@[instance_reducible]
private def natDivInvolNotSemiLoopStruct : rightDivGroupoidLang.Structure ℕ where
  funMap {k} f xs :=
    match k, f with
    | _, .one => 0
    | _, .mul => if xs 1 = 0 then xs 0 else if xs 0 = 0 then xs 1 else xs 0 - 1
    | _, .rdiv => if xs 1 = 0 then xs 0 else if xs 0 = xs 1 then 0 else xs 0 + 1
  RelMap r := r.elim

/-- Separating model on `ℕ` witnessing that `divInvolGroupoidVariety` strictly generalizes
`rightSemiLoopVariety` (`(3.5)`–`(3.6)` do not imply `(3.7)`). -/
theorem exists_models_divInvolGroupoid_not_rightSemiLoop :
    ∃ str : rightDivGroupoidLang.Structure ℕ,
      @Variety.Models rightDivGroupoidLang divInvolGroupoidVariety ℕ str ∧
        ¬ @Variety.Models rightDivGroupoidLang rightSemiLoopVariety ℕ str := by
  let _ : rightDivGroupoidLang.Structure ℕ := natDivInvolNotSemiLoopStruct
  refine ⟨natDivInvolNotSemiLoopStruct, ?_, ?_⟩
  · rw [Variety.models_iff, divInvolGroupoidVariety_def]
    rintro e (rfl | rfl) <;> rw [satisfiesEquation_iff]
    · intro (v : Fin 1 → ℕ)
      change (if v 0 = 0 then v 0 else if v 0 = v 0 then 0 else v 0 + 1) = 0
      by_cases h0 : v 0 = 0 <;> simp [h0]
    · intro (v : Fin 2 → ℕ)
      let x := v 0; let y := v 1
      let d := if y = 0 then x else if x = y then 0 else x + 1
      change (if y = 0 then d else if d = 0 then y else d - 1) = x
      by_cases hy : y = 0
      · simp [d, hy]
      · by_cases hxy : x = y <;> simp [d, hy, hxy]
  · intro hSL
    have heq := satisfiesEquation_iff.mp
      ((Variety.models_iff _ _).mp hSL rightSemiLoopEq37 (Or.inr (Or.inr rfl))) ![2, 1]
    exact absurd ((rfl : 0 = Term.realize ![2, 1] rightSemiLoopEq37.2.1).trans
      (heq.trans (rfl : Term.realize ![2, 1] rightSemiLoopEq37.2.2 = 2))) (by decide)

/-- Canonical BIT speciale (Ursini) terms `(3.1)` for `divInvolGroupoidVariety` and
`rightSemiLoopVariety`: `0 = e`, `α(x, y) = x / y`, `θ(z, y) = z * y`. -/
@[expose] def rightDivUrsiniTerms : rightDivGroupoidLang.UrsiniTerms where
  arity := 1
  zero := rightDivOneTerm
  alpha _ := rightDivRdivTerm (Term.var 0) (Term.var 1)
  theta := rightDivMulTerm (Term.var 0) (Term.var 1)
@[simp, grind =] theorem rightDivUrsiniTerms_arity : rightDivUrsiniTerms.arity = 1 := rfl
@[simp, grind =] theorem rightDivUrsiniTerms_zero :
    rightDivUrsiniTerms.zero = rightDivOneTerm := rfl

private theorem evalAlpha_rightDivUrsiniTerms {A : Type w} [rightDivGroupoidLang.Structure A]
    (i : Fin rightDivUrsiniTerms.arity) (x y : A) :
    rightDivUrsiniTerms.evalAlpha i x y = rdRdiv x y := by
  rw [UrsiniTerms.evalAlpha_def]; exact funMap_rdRdiv _
private theorem evalTheta_rightDivUrsiniTerms {A : Type w} [rightDivGroupoidLang.Structure A]
    (h : Fin rightDivUrsiniTerms.arity → A) (y : A) :
    rightDivUrsiniTerms.evalTheta h y = rdMul (h ⟨0, Nat.zero_lt_one⟩) y := by
  rw [UrsiniTerms.evalTheta_def]; exact funMap_rdMul _

/-- `divInvolGroupoidVariety` is BIT speciale with Ursini terms `rightDivUrsiniTerms`. -/
theorem divInvolGroupoidVariety_satisfiesUrsiniTerms :
    SatisfiesUrsiniTerms divInvolGroupoidVariety rightDivUrsiniTerms := by
  rw [satisfiesUrsiniTerms_iff]; intro A _ hA; rw [UrsiniTerms.holdsIn_iff]
  refine ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩
  · rw [evalAlpha_rightDivUrsiniTerms, UrsiniTerms.evalZero_def, rightDivUrsiniTerms_zero,
      closedEval_rightDivOneTerm]; exact rdRdiv_self hA x
  · rw [evalTheta_rightDivUrsiniTerms, evalAlpha_rightDivUrsiniTerms]
    exact rdMul_rdRdiv_cancel hA x y

/-- `rightSemiLoopVariety` is BIT speciale with Ursini terms `rightDivUrsiniTerms`. -/
theorem rightSemiLoopVariety_satisfiesUrsiniTerms :
    SatisfiesUrsiniTerms rightSemiLoopVariety rightDivUrsiniTerms := by
  rw [satisfiesUrsiniTerms_iff]; intro A _ hA
  exact (satisfiesUrsiniTerms_iff _ _).mp divInvolGroupoidVariety_satisfiesUrsiniTerms A
    (models_divInvolGroupoidVariety_of_rightSemiLoop hA)

private theorem divInvolGroupoid_closedTerm_realize {A : Type w} [rightDivGroupoidLang.Structure A]
    (hA : divInvolGroupoidVariety.Models A) (t : rightDivGroupoidLang.Term Empty) :
    t.realize Empty.elim = rdOne A := by
  induction t with
  | var e => exact e.elim
  | func f ts ih =>
    cases f with
    | one => exact funMap_rdOne _
    | mul =>
      change Structure.funMap (L := rightDivGroupoidLang) .mul _ = rdOne A
      rw [funMap_rdMul, ih 0, ih 1, rdOne_rdMul hA]
    | rdiv =>
      change Structure.funMap (L := rightDivGroupoidLang) .rdiv _ = rdOne A
      rw [funMap_rdRdiv, ih 0, ih 1, rdRdiv_self hA]

/-- `divInvolGroupoidVariety` is pointed at `e`. -/
theorem divInvolGroupoidVariety_isPointed :
    divInvolGroupoidVariety.IsPointed rightDivUrsiniTerms.zero := by
  rw [Variety.isPointed_iff]; intro d A _ hA
  rw [closedEval_def, rightDivUrsiniTerms_zero, closedEval_rightDivOneTerm]
  exact divInvolGroupoid_closedTerm_realize hA d

/-- `divInvolGroupoidVariety` is semi-abelian (Section 1, line 92). -/
theorem divInvolGroupoidVariety_isSemiAbelian :
    @IsSemiAbelian (Variety.ModelCat.{0, 0, w} divInvolGroupoidVariety) _
      divInvolGroupoidVariety_isPointed.hasZeroMorphisms :=
  divInvolGroupoidVariety_isPointed.isSemiAbelian.{0, 0, w}
    divInvolGroupoidVariety_satisfiesUrsiniTerms

/-- Existential witness that `Variety.ModelCat.{0, 0, w} divInvolGroupoidVariety` is
semi-abelian. -/
theorem exists_isSemiAbelian_divInvolGroupoidVariety :
    ∃ (hz : HasZeroMorphisms (Variety.ModelCat.{0, 0, w} divInvolGroupoidVariety)),
      @IsSemiAbelian (Variety.ModelCat.{0, 0, w} divInvolGroupoidVariety) _ hz :=
  ⟨divInvolGroupoidVariety_isPointed.hasZeroMorphisms, divInvolGroupoidVariety_isSemiAbelian⟩

/-- `rightSemiLoopVariety` is pointed at `e`. -/
theorem rightSemiLoopVariety_isPointed :
    rightSemiLoopVariety.IsPointed rightDivUrsiniTerms.zero := by
  rw [Variety.isPointed_iff]; intro d A _ hA
  rw [closedEval_def, rightDivUrsiniTerms_zero, closedEval_rightDivOneTerm]
  exact divInvolGroupoid_closedTerm_realize (models_divInvolGroupoidVariety_of_rightSemiLoop hA) d

/-- `rightSemiLoopVariety` is semi-abelian (Section 1, line 92). -/
theorem rightSemiLoopVariety_isSemiAbelian :
    @IsSemiAbelian (Variety.ModelCat.{0, 0, w} rightSemiLoopVariety) _
      rightSemiLoopVariety_isPointed.hasZeroMorphisms :=
  rightSemiLoopVariety_isPointed.isSemiAbelian.{0, 0, w}
    rightSemiLoopVariety_satisfiesUrsiniTerms

/-- Existential witness that `Variety.ModelCat.{0, 0, w} rightSemiLoopVariety` is
semi-abelian. -/
theorem exists_isSemiAbelian_rightSemiLoopVariety :
    ∃ (hz : HasZeroMorphisms (Variety.ModelCat.{0, 0, w} rightSemiLoopVariety)),
      @IsSemiAbelian (Variety.ModelCat.{0, 0, w} rightSemiLoopVariety) _ hz :=
  ⟨rightSemiLoopVariety_isPointed.hasZeroMorphisms, rightSemiLoopVariety_isSemiAbelian⟩

/-- Halaš split term `(3.11a)`: `y₀ * y₁`. -/
@[expose] def halasTermMul : rightDivGroupoidLang.SplitTerm :=
  ⟨0, 2, rightDivMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))⟩
@[simp, grind =] theorem halasTermMul_paramArity : halasTermMul.paramArity = 0 := rfl
@[simp, grind =] theorem halasTermMul_idealArity : halasTermMul.idealArity = 2 := rfl

/-- Halaš split term `(3.11b)`: `y₀ / y₁`. -/
@[expose] def halasTermRdiv : rightDivGroupoidLang.SplitTerm :=
  ⟨0, 2, rightDivRdivTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))⟩
@[simp, grind =] theorem halasTermRdiv_paramArity : halasTermRdiv.paramArity = 0 := rfl
@[simp, grind =] theorem halasTermRdiv_idealArity : halasTermRdiv.idealArity = 2 := rfl

/-- Halaš split term `(3.12)`: `((y₀ * x₀) * (y₁ * x₁)) / (x₀ * x₁)`. -/
@[expose] def halasTerm312 : rightDivGroupoidLang.SplitTerm :=
  ⟨2, 2, rightDivRdivTerm
    (rightDivMulTerm (rightDivMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
      (rightDivMulTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1))))
    (rightDivMulTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem halasTerm312_paramArity : halasTerm312.paramArity = 2 := rfl
@[simp, grind =] theorem halasTerm312_idealArity : halasTerm312.idealArity = 2 := rfl

/-- Halaš split term `(3.13)`: `((y₀ * x₀) / (y₁ * x₁)) / (x₀ / x₁)`. -/
@[expose] def halasTerm313 : rightDivGroupoidLang.SplitTerm :=
  ⟨2, 2, rightDivRdivTerm
    (rightDivRdivTerm (rightDivMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
      (rightDivMulTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1))))
    (rightDivRdivTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem halasTerm313_paramArity : halasTerm313.paramArity = 2 := rfl
@[simp, grind =] theorem halasTerm313_idealArity : halasTerm313.idealArity = 2 := rfl

/-- Halaš's 4-element set `(3.11)`–`(3.13)` of ideal terms for divisible involutory groupoids and
right semi-loops. -/
def halasTermSet : Set rightDivGroupoidLang.SplitTerm :=
  {halasTermMul, halasTermRdiv, halasTerm312, halasTerm313}
theorem halasTermSet_def :
    halasTermSet = {halasTermMul, halasTermRdiv, halasTerm312, halasTerm313} := by rfl

/-- Bělohlávek–Chajda split term `(3.26)`: `(x₀ * x₁) / ((y₀ * x₀) * (y₁ * x₁))`. -/
@[expose] def belohlavekChajdaTerm326 : rightDivGroupoidLang.SplitTerm :=
  ⟨2, 2, rightDivRdivTerm
    (rightDivMulTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))
    (rightDivMulTerm (rightDivMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
      (rightDivMulTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1))))⟩
@[simp, grind =] theorem belohlavekChajdaTerm326_paramArity :
    belohlavekChajdaTerm326.paramArity = 2 := rfl
@[simp, grind =] theorem belohlavekChajdaTerm326_idealArity :
    belohlavekChajdaTerm326.idealArity = 2 := rfl

/-- Bělohlávek–Chajda split term `(3.27)`: `(x₀ / x₁) / ((y₀ * x₀) / (y₁ * x₁))`. -/
@[expose] def belohlavekChajdaTerm327 : rightDivGroupoidLang.SplitTerm :=
  ⟨2, 2, rightDivRdivTerm
    (rightDivRdivTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))
    (rightDivRdivTerm (rightDivMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
      (rightDivMulTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1))))⟩
@[simp, grind =] theorem belohlavekChajdaTerm327_paramArity :
    belohlavekChajdaTerm327.paramArity = 2 := rfl
@[simp, grind =] theorem belohlavekChajdaTerm327_idealArity :
    belohlavekChajdaTerm327.idealArity = 2 := rfl

/-- Bělohlávek–Chajda's 4-element set `(3.11), (3.26), (3.27)` of ideal terms obtained by permuting
external numerators and denominators in `(3.12)` and `(3.13)`. -/
def belohlavekChajdaTermSet : Set rightDivGroupoidLang.SplitTerm :=
  {halasTermMul, halasTermRdiv, belohlavekChajdaTerm326, belohlavekChajdaTerm327}
theorem belohlavekChajdaTermSet_def :
    belohlavekChajdaTermSet =
      {halasTermMul, halasTermRdiv, belohlavekChajdaTerm326, belohlavekChajdaTerm327} := by rfl

@[simp] theorem eval_halasTermMul {A : Type w} [rightDivGroupoidLang.Structure A]
    (x : Fin 0 → A) (y : Fin 2 → A) :
    halasTermMul.eval x y =
      Structure.funMap (L := rightDivGroupoidLang) .mul ![y 0, y 1] := by
  refine (SplitTerm.eval_def halasTermMul x y).trans ?_
  simp only [halasTermMul, realize_rightDivMulTerm, Term.realize_var, Sum.elim_inr]
  rfl

@[simp] theorem eval_halasTermRdiv {A : Type w} [rightDivGroupoidLang.Structure A]
    (x : Fin 0 → A) (y : Fin 2 → A) :
    halasTermRdiv.eval x y =
      Structure.funMap (L := rightDivGroupoidLang) .rdiv ![y 0, y 1] := by
  refine (SplitTerm.eval_def halasTermRdiv x y).trans ?_
  simp only [halasTermRdiv, realize_rightDivRdivTerm, Term.realize_var, Sum.elim_inr]
  rfl

@[simp] theorem eval_halasTerm312 {A : Type w} [rightDivGroupoidLang.Structure A]
    (x : Fin 2 → A) (y : Fin 2 → A) :
    halasTerm312.eval x y =
      Structure.funMap (L := rightDivGroupoidLang) .rdiv
        ![Structure.funMap (L := rightDivGroupoidLang) .mul
            ![Structure.funMap (L := rightDivGroupoidLang) .mul ![y 0, x 0],
              Structure.funMap (L := rightDivGroupoidLang) .mul ![y 1, x 1] ],
          Structure.funMap (L := rightDivGroupoidLang) .mul ![x 0, x 1] ] := by
  refine (SplitTerm.eval_def halasTerm312 x y).trans ?_
  simp only [halasTerm312, realize_rightDivRdivTerm, realize_rightDivMulTerm, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]
  rfl

@[simp] theorem eval_halasTerm313 {A : Type w} [rightDivGroupoidLang.Structure A]
    (x : Fin 2 → A) (y : Fin 2 → A) :
    halasTerm313.eval x y =
      Structure.funMap (L := rightDivGroupoidLang) .rdiv
        ![Structure.funMap (L := rightDivGroupoidLang) .rdiv
            ![Structure.funMap (L := rightDivGroupoidLang) .mul ![y 0, x 0],
              Structure.funMap (L := rightDivGroupoidLang) .mul ![y 1, x 1] ],
          Structure.funMap (L := rightDivGroupoidLang) .rdiv ![x 0, x 1] ] := by
  refine (SplitTerm.eval_def halasTerm313 x y).trans ?_
  simp only [halasTerm313, realize_rightDivRdivTerm, realize_rightDivMulTerm, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]
  rfl

@[simp] theorem eval_belohlavekChajdaTerm326 {A : Type w} [rightDivGroupoidLang.Structure A]
    (x : Fin 2 → A) (y : Fin 2 → A) :
    belohlavekChajdaTerm326.eval x y =
      Structure.funMap (L := rightDivGroupoidLang) .rdiv
        ![Structure.funMap (L := rightDivGroupoidLang) .mul ![x 0, x 1],
          Structure.funMap (L := rightDivGroupoidLang) .mul
            ![Structure.funMap (L := rightDivGroupoidLang) .mul ![y 0, x 0],
              Structure.funMap (L := rightDivGroupoidLang) .mul ![y 1, x 1] ] ] := by
  refine (SplitTerm.eval_def belohlavekChajdaTerm326 x y).trans ?_
  simp only [belohlavekChajdaTerm326, realize_rightDivRdivTerm, realize_rightDivMulTerm,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  rfl

@[simp] theorem eval_belohlavekChajdaTerm327 {A : Type w} [rightDivGroupoidLang.Structure A]
    (x : Fin 2 → A) (y : Fin 2 → A) :
    belohlavekChajdaTerm327.eval x y =
      Structure.funMap (L := rightDivGroupoidLang) .rdiv
        ![Structure.funMap (L := rightDivGroupoidLang) .rdiv ![x 0, x 1],
          Structure.funMap (L := rightDivGroupoidLang) .rdiv
            ![Structure.funMap (L := rightDivGroupoidLang) .mul ![y 0, x 0],
              Structure.funMap (L := rightDivGroupoidLang) .mul ![y 1, x 1] ] ] := by
  refine (SplitTerm.eval_def belohlavekChajdaTerm327 x y).trans ?_
  simp only [belohlavekChajdaTerm327, realize_rightDivRdivTerm, realize_rightDivMulTerm,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  rfl

@[simp] theorem closedSet_halasTermMul_iff {A : Type w} [rightDivGroupoidLang.Structure A]
    (H : Set A) :
    halasTermMul.ClosedSet H ↔
      ∀ ⦃a b : A⦄, a ∈ H → b ∈ H →
        Structure.funMap (L := rightDivGroupoidLang) .mul ![a, b] ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a b ha hb ↦ (eval_halasTermMul Fin.elim0 ![a, b]) ▸
      hc Fin.elim0 ![a, b] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun hmul x y hy ↦ (eval_halasTermMul x y).symm ▸ hmul (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

@[simp] theorem closedSet_halasTermRdiv_iff {A : Type w} [rightDivGroupoidLang.Structure A]
    (H : Set A) :
    halasTermRdiv.ClosedSet H ↔
      ∀ ⦃a b : A⦄, a ∈ H → b ∈ H →
        Structure.funMap (L := rightDivGroupoidLang) .rdiv ![a, b] ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a b ha hb ↦ (eval_halasTermRdiv Fin.elim0 ![a, b]) ▸
      hc Fin.elim0 ![a, b] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun hrdiv x y hy ↦ (eval_halasTermRdiv x y).symm ▸ hrdiv (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

@[simp] theorem closedSet_halasTerm312_iff {A : Type w} [rightDivGroupoidLang.Structure A]
    (H : Set A) :
    halasTerm312.ClosedSet H ↔
      ∀ (x₀ x₁ : A) ⦃y₀ y₁ : A⦄, y₀ ∈ H → y₁ ∈ H →
        Structure.funMap (L := rightDivGroupoidLang) .rdiv
          ![Structure.funMap (L := rightDivGroupoidLang) .mul
              ![Structure.funMap (L := rightDivGroupoidLang) .mul ![y₀, x₀],
                Structure.funMap (L := rightDivGroupoidLang) .mul ![y₁, x₁] ],
            Structure.funMap (L := rightDivGroupoidLang) .mul ![x₀, x₁] ] ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ y₀ y₁ hy₀ hy₁ ↦ (eval_halasTerm312 ![x₀, x₁] ![y₀, y₁]) ▸
      hc ![x₀, x₁] ![y₀, y₁] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun h (x : Fin 2 → A) (y : Fin 2 → A) hy ↦ (eval_halasTerm312 x y).symm ▸
      h (x 0) (x 1) (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

@[simp] theorem closedSet_halasTerm313_iff {A : Type w} [rightDivGroupoidLang.Structure A]
    (H : Set A) :
    halasTerm313.ClosedSet H ↔
      ∀ (x₀ x₁ : A) ⦃y₀ y₁ : A⦄, y₀ ∈ H → y₁ ∈ H →
        Structure.funMap (L := rightDivGroupoidLang) .rdiv
          ![Structure.funMap (L := rightDivGroupoidLang) .rdiv
              ![Structure.funMap (L := rightDivGroupoidLang) .mul ![y₀, x₀],
                Structure.funMap (L := rightDivGroupoidLang) .mul ![y₁, x₁] ],
            Structure.funMap (L := rightDivGroupoidLang) .rdiv ![x₀, x₁] ] ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ y₀ y₁ hy₀ hy₁ ↦ (eval_halasTerm313 ![x₀, x₁] ![y₀, y₁]) ▸
      hc ![x₀, x₁] ![y₀, y₁] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun h (x : Fin 2 → A) (y : Fin 2 → A) hy ↦ (eval_halasTerm313 x y).symm ▸
      h (x 0) (x 1) (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

@[simp] theorem closedSet_belohlavekChajdaTerm326_iff {A : Type w}
    [rightDivGroupoidLang.Structure A] (H : Set A) :
    belohlavekChajdaTerm326.ClosedSet H ↔
      ∀ (x₀ x₁ : A) ⦃y₀ y₁ : A⦄, y₀ ∈ H → y₁ ∈ H →
        Structure.funMap (L := rightDivGroupoidLang) .rdiv
          ![Structure.funMap (L := rightDivGroupoidLang) .mul ![x₀, x₁],
            Structure.funMap (L := rightDivGroupoidLang) .mul
              ![Structure.funMap (L := rightDivGroupoidLang) .mul ![y₀, x₀],
                Structure.funMap (L := rightDivGroupoidLang) .mul ![y₁, x₁] ] ] ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ y₀ y₁ hy₀ hy₁ ↦ (eval_belohlavekChajdaTerm326 ![x₀, x₁] ![y₀, y₁]) ▸
      hc ![x₀, x₁] ![y₀, y₁] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun h (x : Fin 2 → A) (y : Fin 2 → A) hy ↦ (eval_belohlavekChajdaTerm326 x y).symm ▸
      h (x 0) (x 1) (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

@[simp] theorem closedSet_belohlavekChajdaTerm327_iff {A : Type w}
    [rightDivGroupoidLang.Structure A] (H : Set A) :
    belohlavekChajdaTerm327.ClosedSet H ↔
      ∀ (x₀ x₁ : A) ⦃y₀ y₁ : A⦄, y₀ ∈ H → y₁ ∈ H →
        Structure.funMap (L := rightDivGroupoidLang) .rdiv
          ![Structure.funMap (L := rightDivGroupoidLang) .rdiv ![x₀, x₁],
            Structure.funMap (L := rightDivGroupoidLang) .rdiv
              ![Structure.funMap (L := rightDivGroupoidLang) .mul ![y₀, x₀],
                Structure.funMap (L := rightDivGroupoidLang) .mul ![y₁, x₁] ] ] ∈ H := by
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ y₀ y₁ hy₀ hy₁ ↦ (eval_belohlavekChajdaTerm327 ![x₀, x₁] ![y₀, y₁]) ▸
      hc ![x₀, x₁] ![y₀, y₁] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun h (x : Fin 2 → A) (y : Fin 2 → A) hy ↦ (eval_belohlavekChajdaTerm327 x y).symm ▸
      h (x 0) (x 1) (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

private theorem isIdealTerm_of_mem_halasTermSet {t : rightDivGroupoidLang.SplitTerm}
    (ht : t ∈ halasTermSet) : divInvolGroupoidVariety.IsIdealTerm rightDivUrsiniTerms.zero t := by
  rw [Variety.isIdealTerm_iff]; intro A _ hA
  have h0 : closedEval rightDivUrsiniTerms.zero A = rdOne A := by
    rw [rightDivUrsiniTerms_zero, closedEval_rightDivOneTerm]
  rcases ht with rfl | rfl | rfl | rfl
  · refine (SplitTerm.isIdealTermIn_iff halasTermMul rightDivUrsiniTerms.zero A).mpr
      fun (x : Fin 0 → A) ↦ (eval_halasTermMul x _).trans ?_
    change rdMul (closedEval rightDivUrsiniTerms.zero A)
      (closedEval rightDivUrsiniTerms.zero A) = closedEval rightDivUrsiniTerms.zero A
    rw [h0, rdOne_rdMul hA]
  · refine (SplitTerm.isIdealTermIn_iff halasTermRdiv rightDivUrsiniTerms.zero A).mpr
      fun (x : Fin 0 → A) ↦ (eval_halasTermRdiv x _).trans ?_
    change rdRdiv (closedEval rightDivUrsiniTerms.zero A)
      (closedEval rightDivUrsiniTerms.zero A) = closedEval rightDivUrsiniTerms.zero A
    rw [h0, rdRdiv_self hA]
  · refine (SplitTerm.isIdealTermIn_iff halasTerm312 rightDivUrsiniTerms.zero A).mpr
      fun (x : Fin 2 → A) ↦ (eval_halasTerm312 x _).trans ?_
    change rdRdiv (rdMul (rdMul (closedEval rightDivUrsiniTerms.zero A) (x 0))
      (rdMul (closedEval rightDivUrsiniTerms.zero A) (x 1))) (rdMul (x 0) (x 1)) =
      closedEval rightDivUrsiniTerms.zero A
    rw [h0, rdOne_rdMul hA, rdOne_rdMul hA, rdRdiv_self hA]
  · refine (SplitTerm.isIdealTermIn_iff halasTerm313 rightDivUrsiniTerms.zero A).mpr
      fun (x : Fin 2 → A) ↦ (eval_halasTerm313 x _).trans ?_
    change rdRdiv (rdRdiv (rdMul (closedEval rightDivUrsiniTerms.zero A) (x 0))
      (rdMul (closedEval rightDivUrsiniTerms.zero A) (x 1))) (rdRdiv (x 0) (x 1)) =
      closedEval rightDivUrsiniTerms.zero A
    rw [h0, rdOne_rdMul hA, rdOne_rdMul hA, rdRdiv_self hA]

/-- **Halaš's Ideal-Determining Term Set** (lines 538–539): `halasTermSet` (`(3.11)`–`(3.13)`)
determines `e`-ideals in `divInvolGroupoidVariety`, matching `idealTermSetI rightDivUrsiniTerms`
modulo the redundant constant term `e / e`. -/
theorem determinesIdeals_divInvolGroupoid_halasTermSet :
    Variety.DeterminesIdeals.{0, 0, w} divInvolGroupoidVariety
      rightDivUrsiniTerms.zero halasTermSet := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_of_mem_halasTermSet ht, fun A _ hA H hne ↦ ?_⟩
  refine ⟨fun hclosed ↦ ?_, fun hIdeal t ht ↦ hIdeal.closed (isIdealTerm_of_mem_halasTermSet ht)⟩
  rw [(determinesIdeals_idealTermSetI.{0, 0, w}
    divInvolGroupoidVariety_satisfiesUrsiniTerms).isZeroIdeal_iff hA hne,
    forall_mem_idealTermSetI_closedSet_iff, thm25CondII_iff]
  have hMul := (closedSet_halasTermMul_iff H).mp (hclosed _ (Or.inl rfl))
  have hRdiv := (closedSet_halasTermRdiv_iff H).mp (hclosed _ (Or.inr (Or.inl rfl)))
  have h312 := (closedSet_halasTerm312_iff H).mp (hclosed _ (Or.inr (Or.inr (Or.inl rfl))))
  have h313 := (closedSet_halasTerm313_iff H).mp (hclosed _ (Or.inr (Or.inr (Or.inr rfl))))
  obtain ⟨h₀, hh₀⟩ := hne
  have he : rdOne A ∈ H := (rdRdiv_self hA h₀) ▸ hRdiv hh₀ hh₀
  have hMulOp (x₀ x₁ y₀ y₁ : A) (hy₀ : y₀ ∈ H) (hy₁ : y₁ ∈ H) :
      rdRdiv (rdMul (rdMul y₀ x₀) (rdMul y₁ x₁)) (rdMul x₀ x₁) ∈ H :=
    h312 x₀ x₁ hy₀ hy₁
  have hRdivOp (x₀ x₁ y₀ y₁ : A) (hy₀ : y₀ ∈ H) (hy₁ : y₁ ∈ H) :
      rdRdiv (rdRdiv (rdMul y₀ x₀) (rdMul y₁ x₁)) (rdRdiv x₀ x₁) ∈ H :=
    h313 x₀ x₁ hy₀ hy₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [closedUnderTheta_iff]; intro h y hh hy; rw [evalTheta_rightDivUrsiniTerms]
    exact hMul (hh ⟨0, Nat.zero_lt_one⟩) hy
  · rw [closedUnderAlpha_iff]; intro i x y hx hy; rw [evalAlpha_rightDivUrsiniTerms]
    exact hRdiv hx hy
  · rw [alphaFunThetaSub_iff_forall]; intro k f i a h hh; rw [evalAlpha_rightDivUrsiniTerms]
    cases f with
    | one => rw [funMap_rdOne, funMap_rdOne, rdRdiv_self hA]; exact he
    | mul =>
      rw [funMap_rdMul, funMap_rdMul, evalTheta_rightDivUrsiniTerms, evalTheta_rightDivUrsiniTerms]
      exact hMulOp (a 0) (a 1) _ _ (hh 0 _) (hh 1 _)
    | rdiv =>
      rw [funMap_rdRdiv, funMap_rdRdiv, evalTheta_rightDivUrsiniTerms,
        evalTheta_rightDivUrsiniTerms]
      exact hRdivOp (a 0) (a 1) _ _ (hh 0 _) (hh 1 _)
  · rw [alphaThetaOpSub_iff_evalTheta]; intro i a a₀ h h₀ hh hh₀
    rw [evalAlpha_rightDivUrsiniTerms, evalTheta_rightDivUrsiniTerms,
      evalTheta_rightDivUrsiniTerms, evalTheta_rightDivUrsiniTerms, evalTheta_rightDivUrsiniTerms]
    exact hMulOp (a ⟨0, Nat.zero_lt_one⟩) a₀ _ _ (hh _ _) (hh₀ _)

/-- `halasTermSet` (`(3.11)`–`(3.13)`) determines `e`-ideals in `rightSemiLoopVariety`. -/
theorem determinesIdeals_rightSemiLoop_halasTermSet :
    Variety.DeterminesIdeals.{0, 0, w} rightSemiLoopVariety
      rightDivUrsiniTerms.zero halasTermSet :=
  determinesIdeals_of_equations_subset divInvolGroupoidVariety_equations_subset_rightSemiLoopVariety
    divInvolGroupoidVariety_satisfiesUrsiniTerms determinesIdeals_divInvolGroupoid_halasTermSet

private theorem isIdealTerm_of_mem_belohlavekChajdaTermSet {t : rightDivGroupoidLang.SplitTerm}
    (ht : t ∈ belohlavekChajdaTermSet) :
    divInvolGroupoidVariety.IsIdealTerm rightDivUrsiniTerms.zero t := by
  rw [Variety.isIdealTerm_iff]; intro A _ hA
  have h0 : closedEval rightDivUrsiniTerms.zero A = rdOne A := by
    rw [rightDivUrsiniTerms_zero, closedEval_rightDivOneTerm]
  rcases ht with rfl | rfl | rfl | rfl
  · refine (SplitTerm.isIdealTermIn_iff halasTermMul rightDivUrsiniTerms.zero A).mpr
      fun (x : Fin 0 → A) ↦ (eval_halasTermMul x _).trans ?_
    change rdMul (closedEval rightDivUrsiniTerms.zero A)
      (closedEval rightDivUrsiniTerms.zero A) = closedEval rightDivUrsiniTerms.zero A
    rw [h0, rdOne_rdMul hA]
  · refine (SplitTerm.isIdealTermIn_iff halasTermRdiv rightDivUrsiniTerms.zero A).mpr
      fun (x : Fin 0 → A) ↦ (eval_halasTermRdiv x _).trans ?_
    change rdRdiv (closedEval rightDivUrsiniTerms.zero A)
      (closedEval rightDivUrsiniTerms.zero A) = closedEval rightDivUrsiniTerms.zero A
    rw [h0, rdRdiv_self hA]
  · refine (SplitTerm.isIdealTermIn_iff belohlavekChajdaTerm326 rightDivUrsiniTerms.zero A).mpr
      fun (x : Fin 2 → A) ↦ (eval_belohlavekChajdaTerm326 x _).trans ?_
    change rdRdiv (rdMul (x 0) (x 1)) (rdMul (rdMul (closedEval rightDivUrsiniTerms.zero A) (x 0))
      (rdMul (closedEval rightDivUrsiniTerms.zero A) (x 1))) =
      closedEval rightDivUrsiniTerms.zero A
    rw [h0, rdOne_rdMul hA, rdOne_rdMul hA, rdRdiv_self hA]
  · refine (SplitTerm.isIdealTermIn_iff belohlavekChajdaTerm327 rightDivUrsiniTerms.zero A).mpr
      fun (x : Fin 2 → A) ↦ (eval_belohlavekChajdaTerm327 x _).trans ?_
    change rdRdiv (rdRdiv (x 0) (x 1)) (rdRdiv (rdMul (closedEval rightDivUrsiniTerms.zero A) (x 0))
      (rdMul (closedEval rightDivUrsiniTerms.zero A) (x 1))) =
      closedEval rightDivUrsiniTerms.zero A
    rw [h0, rdOne_rdMul hA, rdOne_rdMul hA, rdRdiv_self hA]

/-- **Bělohlávek–Chajda's Ideal-Determining Term Set** (lines 539–543): `belohlavekChajdaTermSet`
(`(3.11), (3.26), (3.27)`) already determines `e`-ideals in `divInvolGroupoidVariety`. -/
theorem determinesIdeals_divInvolGroupoid_belohlavekChajdaTermSet :
    Variety.DeterminesIdeals.{0, 0, w} divInvolGroupoidVariety
      rightDivUrsiniTerms.zero belohlavekChajdaTermSet := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_of_mem_belohlavekChajdaTermSet ht, fun A _ hA H hne ↦ ?_⟩
  refine ⟨fun hclosed ↦ ?_,
    fun hIdeal t ht ↦ hIdeal.closed (isIdealTerm_of_mem_belohlavekChajdaTermSet ht)⟩
  rw [determinesIdeals_divInvolGroupoid_halasTermSet.isZeroIdeal_iff hA hne]
  have hRdiv := (closedSet_halasTermRdiv_iff H).mp (hclosed _ (Or.inr (Or.inl rfl)))
  have h326 := (closedSet_belohlavekChajdaTerm326_iff H).mp
    (hclosed _ (Or.inr (Or.inr (Or.inl rfl))))
  have h327 := (closedSet_belohlavekChajdaTerm327_iff H).mp
    (hclosed _ (Or.inr (Or.inr (Or.inr rfl))))
  obtain ⟨h₀, hh₀⟩ := hne
  have he : rdOne A ∈ H := (rdRdiv_self hA h₀) ▸ hRdiv hh₀ hh₀
  have hswap {u v : A} (hvu : rdRdiv v u ∈ H) : rdRdiv u v ∈ H := by
    have h0 : rdRdiv (rdMul (rdOne A) u)
        (rdMul (rdMul (rdOne A) (rdOne A)) (rdMul (rdRdiv v u) u)) ∈ H :=
      h326 (rdOne A) u he hvu
    rwa [rdOne_rdMul hA, rdOne_rdMul hA, rdMul_rdRdiv_cancel hA, rdOne_rdMul hA] at h0
  intro t ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact hclosed _ (Or.inl rfl)
  · exact hclosed _ (Or.inr (Or.inl rfl))
  · rw [closedSet_halasTerm312_iff]; intro x₀ x₁ y₀ y₁ hy₀ hy₁
    exact hswap (h326 x₀ x₁ hy₀ hy₁)
  · rw [closedSet_halasTerm313_iff]; intro x₀ x₁ y₀ y₁ hy₀ hy₁
    exact hswap (h327 x₀ x₁ hy₀ hy₁)

/-- **Bělohlávek–Chajda's Ideal-Determining Term Set for Right Semi-Loops** (lines 539–543):
`belohlavekChajdaTermSet` (`(3.11), (3.26), (3.27)`) determines `e`-ideals in
`rightSemiLoopVariety`. -/
theorem determinesIdeals_rightSemiLoop_belohlavekChajdaTermSet :
    Variety.DeterminesIdeals.{0, 0, w} rightSemiLoopVariety
      rightDivUrsiniTerms.zero belohlavekChajdaTermSet :=
  determinesIdeals_of_equations_subset divInvolGroupoidVariety_equations_subset_rightSemiLoopVariety
    divInvolGroupoidVariety_satisfiesUrsiniTerms
    determinesIdeals_divInvolGroupoid_belohlavekChajdaTermSet

end RightDivisibleGroupoidsAndSemiLoops

end Papers.arxiv_2103_01561

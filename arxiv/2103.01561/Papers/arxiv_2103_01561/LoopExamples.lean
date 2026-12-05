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
public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.InnerMapping

/-!
# Loop and `Ω`-Loop Examples, Bruck's and Higgins's Ideal Terms, and Equation `(3.15)` Erratum

Complete formalization of the loop and `Ω`-loop examples in Section 3 (lines 461–535) of
Dali Zangurashvili, *Ideals in BIT speciale varieties* (`arXiv:2103.01561`), under standard Lean
axioms:

- **Equational variety of loops `(3.5)`–`(3.10)` and canonical `Loop` bridge**: algebraic signature
  `LoopFunc` / `loopLang`, canonical model equivalence `models_loopVariety_iff` with `Loop`,
  non-associative finite witness `Loop.CommLoop6`, BIT speciale terms `loopUrsiniTerms` (`(3.1)`),
  pointedness / semi-abelianity (`loopVariety_isPointed`, `loopVariety_isSemiAbelian`), and exact
  identification `isZeroIdeal_loopVariety_iff_isNormalSubloop` of `0`-ideals with
  `Loop.IsNormalSubloop`.
- **Theorem 2.6 `(i)` for loops (`(3.11)`–`(3.14)`)**: ideal-determining set `loopIdealTermSetI`
  (`determinesIdeals_loopIdealTermSetI`).
- **Counterexample to literal `(3.15)` and repaired Theorem 2.6 `(iv)` (`(3.15')`–`(3.22)`)**:
  proof that the printed two-parameter term `(y₁ x₁) / (y₂ x₂)` is not an ideal term of
  `loopVariety` (`not_isIdealTerm_loopLiteralTerm315`) and forces `H = Set.univ` on any subset
  containing `1` (`closedSet_loopLiteralTerm315_eq_univ`), together with `DeterminesIdeals` for the
  repaired set `loopIdealTermSetIV` using `(y₁ x₁) / (y₂ x₁)`
  (`determinesIdeals_loopIdealTermSetIV`).
- **Bruck's theorem (`(3.16)`–`(3.20)` + `(3.23)`)**: direct equational proof that Bruck's seven
  split terms `loopBruckTermSet` determine ideals in `loopVariety`
  (`determinesIdeals_loopBruckTermSet`).
- **Variety `Ω-Loop` (`(3.24)`, `(3.25)`, and Higgins's theorem)**: operator extension
  `omegaLoopVariety Ω`, multi-coordinate `(3.24)` and single-coordinate `(3.25)` ideal-determining
  sets, and Higgins's ideal-determining set `omegaLoopHigginsTermSet Ω`
  (`determinesIdeals_omegaLoopHigginsTermSet`).

## Main declarations

- `Papers.«arxiv-2103.01561».LoopFunc`, `Papers.«arxiv-2103.01561».loopLang`,
  `Papers.«arxiv-2103.01561».loopStructureOfLoop`, `Papers.«arxiv-2103.01561».LoopAxiom`,
  `Papers.«arxiv-2103.01561».loopVariety`, `Papers.«arxiv-2103.01561».models_loopVariety_iff`.
- `Papers.«arxiv-2103.01561».loopUrsiniTerms`,
  `Papers.«arxiv-2103.01561».loopVariety_satisfiesUrsiniTerms`,
  `Papers.«arxiv-2103.01561».loopVariety_isPointed`,
  `Papers.«arxiv-2103.01561».isZeroIdeal_loopVariety_iff_isNormalSubloop`.
- `Papers.«arxiv-2103.01561».loopIdealTermSetI`,
  `Papers.«arxiv-2103.01561».determinesIdeals_loopIdealTermSetI`.
- `Papers.«arxiv-2103.01561».loopLiteralTerm315`,
  `Papers.«arxiv-2103.01561».not_isIdealTerm_loopLiteralTerm315`,
  `Papers.«arxiv-2103.01561».closedSet_loopLiteralTerm315_eq_univ`,
  `Papers.«arxiv-2103.01561».loopRepairedTerm315`,
  `Papers.«arxiv-2103.01561».loopIdealTermSetIV`,
  `Papers.«arxiv-2103.01561».determinesIdeals_loopIdealTermSetIV`.
- `Papers.«arxiv-2103.01561».loopBruckTermSet`,
  `Papers.«arxiv-2103.01561».determinesIdeals_loopBruckTermSet`.
- `Papers.«arxiv-2103.01561».omegaLoopVariety`,
  `Papers.«arxiv-2103.01561».determinesIdeals_omegaLoopIdealTermSetI`,
  `Papers.«arxiv-2103.01561».determinesIdeals_omegaLoopIdealTermSetIV`,
  `Papers.«arxiv-2103.01561».determinesIdeals_omegaLoopHigginsTermSet`.

## Source correspondence

- `main.tex` (`arXiv:2103.01561`), Section 3:
  - Loop axioms `(3.5)`–`(3.10)` and BIT speciale terms `(3.1)` (lines 431–433, 461–479):
    `LoopAxiom`, `loopVariety`, `models_loopVariety_iff`, `loopUrsiniTerms`,
    `loopVariety_satisfiesUrsiniTerms`, `isZeroIdeal_loopVariety_iff_isNormalSubloop`.
  - Theorem 2.6 `(i)` terms `(3.11)`–`(3.14)` (lines 480–494): `loopIdealTermSetI`,
    `determinesIdeals_loopIdealTermSetI`.
  - Theorem 2.6 `(iv)` terms `(3.15)`–`(3.22)` (lines 495–521): `loopLiteralTerm315`,
    `not_isIdealTerm_loopLiteralTerm315`, `loopRepairedTerm315`, `loopIdealTermSetIV`,
    `determinesIdeals_loopIdealTermSetIV`.
  - Bruck's terms `(3.16)`–`(3.20)` and `(3.23)` (lines 521–524): `loopBruckTermSet`,
    `determinesIdeals_loopBruckTermSet`.
  - `Ω`-loops `(3.24)`, `(3.25)`, and Higgins's theorem (lines 526–535): `omegaLoopVariety`,
    `omegaLoopOpTerm324`, `omegaLoopOpTerm325`, `determinesIdeals_omegaLoopIdealTermSetI`,
    `determinesIdeals_omegaLoopIdealTermSetIV`, `determinesIdeals_omegaLoopHigginsTermSet`.

## Formalization notes

- Section 3, equation `(3.15)` (lines 496–498): printed as `(y₁ x₁) / (y₂ x₂)` with two distinct
  parameter variables `x₁, x₂`, whereas instantiating `(2.18)` of Theorem 2.6 `(iv)` with `(3.1)`
  yields `(y₁ x₁) / (y₂ x₁)` (`loopRepairedTerm315`). The literal printed term fails `IsIdealTerm`
  on `Loop.CommLoop6` (`not_isIdealTerm_loopLiteralTerm315`) and forces `H = Set.univ` whenever
  `1 ∈ H` (`closedSet_loopLiteralTerm315_eq_univ`). See `README.md#formalization-notes`.
-/

public section

universe w

namespace Papers.arxiv_2103_01561

open CategoryTheory FirstOrder FirstOrder.Language

/-! ### 1. Equational Variety of Loops `(3.5)`–`(3.10)` and Canonical `Loop` Bridge -/

/-- Function symbols of the algebraic signature of loops: identity constant `one` (`e`),
multiplication `mul` (`·`), right division `rdiv` (`/`), and left division `ldiv` (`\`). -/
inductive LoopFunc : ℕ → Type
  /-- Distinguished identity constant `e`. -/
  | one : LoopFunc 0
  /-- Binary multiplication `x · y`. -/
  | mul : LoopFunc 2
  /-- Binary right division `x / y`. -/
  | rdiv : LoopFunc 2
  /-- Binary left division `x \ y`. -/
  | ldiv : LoopFunc 2
  deriving DecidableEq

/-- First-order algebraic language of loops with operations `(e, ·, /, \)` and no relations. -/
@[expose] def loopLang : Language.{0, 0} where
  Functions := LoopFunc
  Relations _ := Empty

theorem loopLang_def : loopLang = { Functions := LoopFunc, Relations := fun _ ↦ Empty } := by rfl

local instance instIsAlgebraicLoopLang : loopLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Constant term `e` in `loopLang`. -/
@[expose] def loopOneTerm {α : Type*} : loopLang.Term α :=
  Term.func LoopFunc.one Fin.elim0

/-- Multiplication term `t₁ · t₂` in `loopLang`. -/
@[expose] def loopMulTerm {α : Type*} (t₁ t₂ : loopLang.Term α) : loopLang.Term α :=
  Term.func LoopFunc.mul ![t₁, t₂]

/-- Right-division term `t₁ / t₂` in `loopLang`. -/
@[expose] def loopRdivTerm {α : Type*} (t₁ t₂ : loopLang.Term α) : loopLang.Term α :=
  Term.func LoopFunc.rdiv ![t₁, t₂]

/-- Left-division term `t₁ \ t₂` in `loopLang`. -/
@[expose] def loopLdivTerm {α : Type*} (t₁ t₂ : loopLang.Term α) : loopLang.Term α :=
  Term.func LoopFunc.ldiv ![t₁, t₂]

/-- Canonical `loopLang.Structure` on any `Loop Q`, interpreting `one ↦ 1`, `mul ↦ (· * ·)`,
`rdiv ↦ Quasigroup.rdiv`, and `ldiv ↦ Quasigroup.ldiv`. -/
@[instance_reducible] def loopStructureOfLoop (Q : Type w) [Loop Q] : loopLang.Structure Q where
  funMap {n} f xs :=
    match n, f with
    | _, .one => 1
    | _, .mul => xs 0 * xs 1
    | _, .rdiv => Quasigroup.rdiv (xs 0) (xs 1)
    | _, .ldiv => Quasigroup.ldiv (xs 0) (xs 1)
  RelMap r := r.elim

/-- The six defining equational identities `(3.5)`–`(3.10)` of the variety of loops. -/
inductive LoopAxiom : Type
  /-- `(3.5)`: `x / x = e`. -/
  | rdivSelf
  /-- `(3.6)`: `(x / y) · y = x`. -/
  | rdivMul
  /-- `(3.7)`: `(x · y) / y = x`. -/
  | mulRdiv
  /-- `(3.8)`: `y · (y \ x) = x`. -/
  | mulLdiv
  /-- `(3.9)`: `y \ (y · x) = x`. -/
  | ldivMul
  /-- `(3.10)`: `x \ x = e`. -/
  | ldivSelf
  deriving DecidableEq

/-- Finitary `loopLang`-equation attached to each `LoopAxiom` `(3.5)`–`(3.10)`. -/
@[expose] def LoopAxiom.toFinEquation : LoopAxiom → loopLang.FinEquation
  | .rdivSelf => ⟨1, loopRdivTerm (Term.var 0) (Term.var 0), loopOneTerm⟩
  | .rdivMul => ⟨2, loopMulTerm (loopRdivTerm (Term.var 0) (Term.var 1)) (Term.var 1), Term.var 0⟩
  | .mulRdiv => ⟨2, loopRdivTerm (loopMulTerm (Term.var 0) (Term.var 1)) (Term.var 1), Term.var 0⟩
  | .mulLdiv => ⟨2, loopMulTerm (Term.var 1) (loopLdivTerm (Term.var 1) (Term.var 0)), Term.var 0⟩
  | .ldivMul => ⟨2, loopLdivTerm (Term.var 1) (loopMulTerm (Term.var 1) (Term.var 0)), Term.var 0⟩
  | .ldivSelf => ⟨1, loopLdivTerm (Term.var 0) (Term.var 0), loopOneTerm⟩

/-- Equational variety of loops defined by `(3.5)`–`(3.10)`. -/
def loopVariety : loopLang.Variety := ⟨Set.range LoopAxiom.toFinEquation⟩

theorem loopVariety_def : loopVariety = ⟨Set.range LoopAxiom.toFinEquation⟩ := by rfl

/-- Every `Loop Q` models `loopVariety` under `loopStructureOfLoop Q`. -/
theorem models_loopVariety_of_loop (Q : Type w) [Loop Q] :
    @Variety.Models loopLang loopVariety Q (loopStructureOfLoop Q) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [Variety.models_iff, loopVariety_def]
  rintro _ ⟨ax, rfl⟩
  cases ax <;> rw [LoopAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v
  · exact Loop.rdiv_self (v 0)
  · exact Quasigroup.rdiv_mul_cancel (v 0) (v 1)
  · exact Quasigroup.mul_rdiv_cancel (v 0) (v 1)
  · exact Quasigroup.mul_ldiv_cancel (v 1) (v 0)
  · exact Quasigroup.ldiv_mul_cancel (v 1) (v 0)
  · exact Loop.ldiv_self (v 0)

/-- Every `loopLang`-structure modeling `loopVariety` arises from a `Loop` instance. -/
theorem exists_loop_of_models_loopVariety {Q : Type w} [str : loopLang.Structure Q]
    (hQ : loopVariety.Models Q) : ∃ inst : Loop Q, @loopStructureOfLoop Q inst = str := by
  rw [Variety.models_iff, loopVariety_def] at hQ
  have hEq (ax : LoopAxiom) := satisfiesEquation_iff.mp (hQ ax.toFinEquation ⟨ax, rfl⟩)
  let e : Q := str.funMap LoopFunc.one Fin.elim0
  let mul (x y : Q) : Q := str.funMap LoopFunc.mul ![x, y]
  let rdiv (x y : Q) : Q := str.funMap LoopFunc.rdiv ![x, y]
  let ldiv (x y : Q) : Q := str.funMap LoopFunc.ldiv ![x, y]
  have hOne (xs : Fin 0 → Q) : str.funMap LoopFunc.one xs = e :=
    congrArg (str.funMap LoopFunc.one) (funext fun i ↦ i.elim0)
  have hPair {f : LoopFunc 2} (xs : Fin 2 → Q) : str.funMap f xs = str.funMap f ![xs 0, xs 1] :=
    congrArg (str.funMap f) (funext fun i ↦ by fin_cases i <;> rfl)
  have hMulR {α : Type} (t₁ t₂ : loopLang.Term α) (v : α → Q) :
      (loopMulTerm t₁ t₂).realize v = mul (t₁.realize v) (t₂.realize v) :=
    hPair fun i ↦ (![t₁, t₂] i).realize v
  have hRdivR {α : Type} (t₁ t₂ : loopLang.Term α) (v : α → Q) :
      (loopRdivTerm t₁ t₂).realize v = rdiv (t₁.realize v) (t₂.realize v) :=
    hPair fun i ↦ (![t₁, t₂] i).realize v
  have hLdivR {α : Type} (t₁ t₂ : loopLang.Term α) (v : α → Q) :
      (loopLdivTerm t₁ t₂).realize v = ldiv (t₁.realize v) (t₂.realize v) :=
    hPair fun i ↦ (![t₁, t₂] i).realize v
  have hOneR {α : Type} (v : α → Q) : (loopOneTerm : loopLang.Term α).realize v = e :=
    hOne fun i ↦ (Fin.elim0 i : loopLang.Term α).realize v
  have h35 (x : Q) : rdiv x x = e := by
    have h0 := hEq .rdivSelf ![x]
    dsimp only [LoopAxiom.toFinEquation] at h0; rw [hRdivR, hOneR] at h0; exact h0
  have h36 (x y : Q) : mul (rdiv x y) y = x := by
    have h0 := hEq .rdivMul ![x, y]
    dsimp only [LoopAxiom.toFinEquation] at h0; rw [hMulR, hRdivR] at h0; exact h0
  have h37 (x y : Q) : rdiv (mul x y) y = x := by
    have h0 := hEq .mulRdiv ![x, y]
    dsimp only [LoopAxiom.toFinEquation] at h0; rw [hRdivR, hMulR] at h0; exact h0
  have h38 (x y : Q) : mul y (ldiv y x) = x := by
    have h0 := hEq .mulLdiv ![x, y]
    dsimp only [LoopAxiom.toFinEquation] at h0; rw [hMulR, hLdivR] at h0; exact h0
  have h39 (x y : Q) : ldiv y (mul y x) = x := by
    have h0 := hEq .ldivMul ![x, y]
    dsimp only [LoopAxiom.toFinEquation] at h0; rw [hLdivR, hMulR] at h0; exact h0
  have h310 (x : Q) : ldiv x x = e := by
    have h0 := hEq .ldivSelf ![x]
    dsimp only [LoopAxiom.toFinEquation] at h0; rw [hLdivR, hOneR] at h0; exact h0
  let inst : Loop Q :=
    { one := e
      mul := mul
      ldiv := ldiv
      rdiv := rdiv
      mul_ldiv_cancel := fun x y ↦ h38 y x
      ldiv_mul_cancel := fun x y ↦ h39 y x
      rdiv_mul_cancel := h36
      mul_rdiv_cancel := h37
      one_mul := fun x ↦ by change mul e x = x; rw [← h35 x]; exact h36 x x
      mul_one := fun x ↦ by change mul x e = x; rw [← h310 x]; exact h38 x x }
  let _ : Loop Q := inst
  refine ⟨inst, ?_⟩
  cases str
  dsimp only [loopStructureOfLoop]
  congr
  · funext n f xs
    cases f
    · exact (hOne xs).symm
    · exact (hPair xs).symm
    · exact (hPair xs).symm
    · exact (hPair xs).symm
  · funext n r
    exact r.elim

/-- Model equivalence between `loopVariety` and canonical `Loop` structures. -/
theorem models_loopVariety_iff (Q : Type w) [str : loopLang.Structure Q] :
    loopVariety.Models Q ↔ ∃ inst : Loop Q, @loopStructureOfLoop Q inst = str :=
  ⟨exists_loop_of_models_loopVariety, fun ⟨inst, hstr⟩ ↦ by
    subst hstr; exact @models_loopVariety_of_loop Q inst⟩

/-- The finite 6-element commutative loop `Loop.CommLoop6` models `loopVariety`. -/
theorem models_loopVariety_commLoop6 :
    @Variety.Models loopLang loopVariety Loop.CommLoop6 (loopStructureOfLoop Loop.CommLoop6) :=
  models_loopVariety_of_loop Loop.CommLoop6

/-- Non-associative witness for `loopVariety`: `Loop.CommLoop6` models `loopVariety` while failing
multiplicative associativity. -/
theorem not_mul_assoc_commLoop6_loopVariety :
    @Variety.Models loopLang loopVariety Loop.CommLoop6 (loopStructureOfLoop Loop.CommLoop6) ∧
      ¬ ∀ a b c : Loop.CommLoop6, (a * b) * c = a * (b * c) :=
  ⟨models_loopVariety_commLoop6, Loop.CommLoop6.not_mul_assoc⟩

/-- BIT speciale (Ursini) terms `(3.1)` for `loopVariety`: `0 = e`, `α(x, y) = x / y`, and
`θ(x, y) = x · y`. -/
@[expose] def loopUrsiniTerms : loopLang.UrsiniTerms where
  arity := 1
  zero := loopOneTerm
  alpha _ := loopRdivTerm (Term.var 0) (Term.var 1)
  theta := loopMulTerm (Term.var 0) (Term.var 1)

@[simp, grind =] theorem loopUrsiniTerms_arity : loopUrsiniTerms.arity = 1 := rfl

@[simp, grind =] theorem loopUrsiniTerms_zero :
    loopUrsiniTerms.zero = (loopOneTerm : loopLang.Term Empty) := rfl

private theorem closedEval_loopZero (Q : Type w) [Loop Q] :
    @closedEval loopLang loopUrsiniTerms.zero Q (loopStructureOfLoop Q) = 1 := by
  rw [closedEval_def]; rfl

private theorem evalZero_loopUrsiniTerms (Q : Type w) [Loop Q] :
    @UrsiniTerms.evalZero loopLang loopUrsiniTerms Q (loopStructureOfLoop Q) = 1 := by
  rw [UrsiniTerms.evalZero_def]; exact closedEval_loopZero Q

private theorem evalAlpha_loopUrsiniTerms {Q : Type w} [Loop Q]
    (i : Fin loopUrsiniTerms.arity) (x y : Q) :
    @UrsiniTerms.evalAlpha loopLang Q (loopStructureOfLoop Q) loopUrsiniTerms i x y =
      Quasigroup.rdiv x y := rfl

private theorem evalTheta_loopUrsiniTerms {Q : Type w} [Loop Q]
    (h : Fin loopUrsiniTerms.arity → Q) (y : Q) :
    @UrsiniTerms.evalTheta loopLang Q (loopStructureOfLoop Q) loopUrsiniTerms h y =
      h ⟨0, Nat.zero_lt_one⟩ * y := by
  rw [@UrsiniTerms.evalTheta_def loopLang Q (loopStructureOfLoop Q) loopUrsiniTerms h y]
  change Fin.snoc (α := fun _ ↦ Q) h y 0 * Fin.snoc (α := fun _ ↦ Q) h y 1 =
    h ⟨0, Nat.zero_lt_one⟩ * y
  rfl

/-- `loopVariety` is BIT speciale with Ursini terms `loopUrsiniTerms` (`(3.1)`). -/
theorem loopVariety_satisfiesUrsiniTerms :
    SatisfiesUrsiniTerms loopVariety loopUrsiniTerms := by
  rw [satisfiesUrsiniTerms_iff]
  intro A _ hA
  obtain ⟨inst, hstr⟩ := exists_loop_of_models_loopVariety hA
  subst hstr
  let _ : Loop A := inst
  let _ : loopLang.Structure A := loopStructureOfLoop A
  rw [UrsiniTerms.holdsIn_iff]
  refine ⟨fun i x ↦ ?_, fun x y ↦ ?_⟩
  · rw [evalAlpha_loopUrsiniTerms, evalZero_loopUrsiniTerms, Loop.rdiv_self]
  · rw [evalTheta_loopUrsiniTerms, evalAlpha_loopUrsiniTerms, Quasigroup.rdiv_mul_cancel]

/-- `loopVariety` is ideal-determined (`0`-regular and congruence-modular at `e`). -/
theorem loopVariety_isIdealDetermined :
    Variety.IsIdealDetermined.{0, 0, w} loopVariety loopUrsiniTerms.zero :=
  loopVariety_satisfiesUrsiniTerms.isIdealDetermined

private theorem loop_closedTerm_realize_eq_one {Q : Type w} [Loop Q] (d : loopLang.Term Empty) :
    @Term.realize loopLang Q (loopStructureOfLoop Q) Empty Empty.elim d = 1 := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  induction d with
  | var e => exact e.elim
  | func f ts ih =>
      cases f with
      | one => rfl
      | mul =>
          change (ts 0).realize Empty.elim * (ts 1).realize Empty.elim = 1
          rw [ih 0, ih 1, mul_one]
      | rdiv =>
          change Quasigroup.rdiv ((ts 0).realize Empty.elim) ((ts 1).realize Empty.elim) = 1
          rw [ih 0, ih 1, Loop.rdiv_self]
      | ldiv =>
          change Quasigroup.ldiv ((ts 0).realize Empty.elim) ((ts 1).realize Empty.elim) = 1
          rw [ih 0, ih 1, Loop.ldiv_self]

/-- `loopVariety` is pointed at `e` (`loopUrsiniTerms.zero`). -/
theorem loopVariety_isPointed : loopVariety.IsPointed loopUrsiniTerms.zero := by
  rw [Variety.isPointed_iff]
  intro d A _ hA
  obtain ⟨inst, hstr⟩ := exists_loop_of_models_loopVariety hA
  subst hstr
  let _ : Loop A := inst
  let _ : loopLang.Structure A := loopStructureOfLoop A
  rw [closedEval_def, closedEval_def, loop_closedTerm_realize_eq_one d,
    loop_closedTerm_realize_eq_one loopUrsiniTerms.zero]

/-- The category of `loopVariety`-models is semi-abelian (Bourn–Janelidze). -/
theorem loopVariety_isSemiAbelian :
    @IsSemiAbelian (Variety.ModelCat.{0, 0, w} loopVariety) _
      loopVariety_isPointed.hasZeroMorphisms :=
  loopVariety_isPointed.isSemiAbelian.{0, 0, w} loopVariety_satisfiesUrsiniTerms

private theorem mk_loopIdealTerm {m n : ℕ} (term : loopLang.Term (Fin m ⊕ Fin n))
    (ht : ∀ (A : Type) [Loop A] (x : Fin m → A),
      @Term.realize loopLang A (loopStructureOfLoop A) _ (Sum.elim x (fun _ ↦ 1)) term = 1) :
    loopVariety.IsIdealTerm loopUrsiniTerms.zero ⟨m, n, term⟩ := by
  rw [Variety.isIdealTerm_iff]
  intro A _ hA
  obtain ⟨inst, hstr⟩ := exists_loop_of_models_loopVariety hA
  subst hstr
  let _ : Loop A := inst
  let _ : loopLang.Structure A := loopStructureOfLoop A
  rw [SplitTerm.isIdealTermIn_iff]
  intro x
  rw [SplitTerm.eval_mk, closedEval_loopZero]
  exact ht A x

private theorem closedSet_mk_iff {Q : Type w} [Loop Q] {m n : ℕ}
    (term : loopLang.Term (Fin m ⊕ Fin n)) (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) ⟨m, n, term⟩ H ↔
      ∀ (x : Fin m → Q) (y : Fin n → Q), (∀ j, y j ∈ H) →
        @Term.realize loopLang Q (loopStructureOfLoop Q) _ (Sum.elim x y) term ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  simp only [SplitTerm.eval_mk]

/-- In any `Loop Q`, the universal-algebraic `0`-ideals of `loopVariety` coincide with canonical
normal subloops `Loop.IsNormalSubloop N`. -/
theorem isZeroIdeal_loopVariety_iff_isNormalSubloop (Q : Type w) [Loop Q] (N : Set Q) :
    @Variety.IsZeroIdeal loopLang Q (loopStructureOfLoop Q)
      loopVariety loopUrsiniTerms.zero N ↔ Loop.IsNormalSubloop N := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  constructor
  · intro hN
    obtain ⟨S, hS⟩ := Variety.IsZeroIdeal.exists_substructure_of_isPointed loopVariety_isPointed hN
    have hmem {k : ℕ} (f : LoopFunc k) (xs : Fin k → Q) (hxs : ∀ i, xs i ∈ N) :
        Structure.funMap (L := loopLang) f xs ∈ N :=
      hS ▸ SetLike.mem_coe.mpr (S.fun_mem f xs fun i ↦ SetLike.mem_coe.mp (hS.symm ▸ hxs i))
    have hsub : Loop.IsSubloop N := by
      rw [Loop.isSubloop_iff]
      refine ⟨hmem .one Fin.elim0 fun i ↦ i.elim0,
        fun a b ha hb ↦ hmem .mul ![a, b] fun i ↦ by fin_cases i <;> assumption,
        fun a b ha hb ↦ hmem .ldiv ![a, b] fun i ↦ by fin_cases i <;> assumption,
        fun a b ha hb ↦ hmem .rdiv ![a, b] fun i ↦ by fin_cases i <;> assumption⟩
    have htL := mk_loopIdealTerm (m := 2) (n := 1)
      (loopLdivTerm (loopMulTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))
        (loopMulTerm (Term.var (Sum.inl 0))
          (loopMulTerm (Term.var (Sum.inl 1)) (Term.var (Sum.inr 0)))))
      fun A _ x ↦ Loop.leftInnerPerm_one (x 0) (x 1)
    have htLsymm := mk_loopIdealTerm (m := 2) (n := 1)
      (loopLdivTerm (Term.var (Sum.inl 1))
        (loopLdivTerm (Term.var (Sum.inl 0))
          (loopMulTerm (loopMulTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))
            (Term.var (Sum.inr 0)))))
      fun A _ x ↦ by
        change (Loop.leftInnerPerm (x 0) (x 1)).symm 1 = 1
        exact (Loop.leftInnerPerm (x 0) (x 1)).injective
          (by rw [Equiv.apply_symm_apply, Loop.leftInnerPerm_one])
    have htR := mk_loopIdealTerm (m := 2) (n := 1)
      (loopRdivTerm
        (loopMulTerm (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
          (Term.var (Sum.inl 1)))
        (loopMulTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))))
      fun A _ x ↦ Loop.rightInnerPerm_one (x 0) (x 1)
    have htRsymm := mk_loopIdealTerm (m := 2) (n := 1)
      (loopRdivTerm
        (loopRdivTerm (loopMulTerm (Term.var (Sum.inr 0))
          (loopMulTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))) (Term.var (Sum.inl 1)))
        (Term.var (Sum.inl 0)))
      fun A _ x ↦ by
        change (Loop.rightInnerPerm (x 0) (x 1)).symm 1 = 1
        exact (Loop.rightInnerPerm (x 0) (x 1)).injective
          (by rw [Equiv.apply_symm_apply, Loop.rightInnerPerm_one])
    have htT := mk_loopIdealTerm (m := 1) (n := 1)
      (loopLdivTerm (Term.var (Sum.inl 0))
        (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0))))
      fun A _ x ↦ Loop.conjInnerPerm_one (x 0)
    have htTsymm := mk_loopIdealTerm (m := 1) (n := 1)
      (loopRdivTerm (loopMulTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))
        (Term.var (Sum.inl 0)))
      fun A _ x ↦ by
        change (Loop.conjInnerPerm (x 0)).symm 1 = 1
        exact (Loop.conjInnerPerm (x 0)).injective
          (by rw [Equiv.apply_symm_apply, Loop.conjInnerPerm_one])
    have hy1 {n : Q} (hn : n ∈ N) : ∀ j : Fin 1, (![n] : Fin 1 → Q) j ∈ N :=
      fun j ↦ by fin_cases j; exact hn
    rw [Loop.isNormalSubloop_iff_generators]
    refine ⟨hsub, fun x y n ↦ ⟨fun h ↦ ?_, fun hn ↦ ?_⟩,
      fun x y n ↦ ⟨fun h ↦ ?_, fun hn ↦ ?_⟩, fun x n ↦ ⟨fun h ↦ ?_, fun hn ↦ ?_⟩⟩
    · have h0 := (closedSet_mk_iff _ N).mp (hN.closed htLsymm)
        ![x, y] ![Loop.leftInnerPerm x y n] (hy1 h)
      change (Loop.leftInnerPerm x y).symm (Loop.leftInnerPerm x y n) ∈ N at h0
      rwa [Equiv.symm_apply_apply] at h0
    · exact (closedSet_mk_iff _ N).mp (hN.closed htL) ![x, y] ![n] (hy1 hn)
    · have h0 := (closedSet_mk_iff _ N).mp (hN.closed htRsymm)
        ![x, y] ![Loop.rightInnerPerm x y n] (hy1 h)
      change (Loop.rightInnerPerm x y).symm (Loop.rightInnerPerm x y n) ∈ N at h0
      rwa [Equiv.symm_apply_apply] at h0
    · exact (closedSet_mk_iff _ N).mp (hN.closed htR) ![x, y] ![n] (hy1 hn)
    · have h0 := (closedSet_mk_iff _ N).mp (hN.closed htTsymm)
        ![x] ![Loop.conjInnerPerm x n] (hy1 h)
      change (Loop.conjInnerPerm x).symm (Loop.conjInnerPerm x n) ∈ N at h0
      rwa [Equiv.symm_apply_apply] at h0
    · exact (closedSet_mk_iff _ N).mp (hN.closed htT) ![x] ![n] (hy1 hn)
  · intro hN
    let p : Q →* Loop.Quotient N hN := Loop.Quotient.mk' hN
    let θ : loopLang.Congruence Q :=
      { r := fun a b ↦ p a = p b
        iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
        fun_equiv' := fun {n} f {a b} hab ↦ by
          cases f with
          | one => rfl
          | mul =>
              change p (a 0 * a 1) = p (b 0 * b 1)
              rw [map_mul, map_mul, hab 0, hab 1]
          | rdiv =>
              change p (Quasigroup.rdiv (a 0) (a 1)) = p (Quasigroup.rdiv (b 0) (b 1))
              rw [Loop.map_rdiv, Loop.map_rdiv, hab 0, hab 1]
          | ldiv =>
              change p (Quasigroup.ldiv (a 0) (a 1)) = p (Quasigroup.ldiv (b 0) (b 1))
              rw [Loop.map_ldiv, Loop.map_ldiv, hab 0, hab 1] }
    have hker : θ.kerClass loopUrsiniTerms.zero = N := by
      ext x
      rw [Congruence.mem_kerClass_iff, closedEval_loopZero]
      change p x = p 1 ↔ x ∈ N
      rw [map_one]
      exact Loop.Quotient.mk'_eq_one_iff hN
    rw [← hker]
    exact θ.isZeroIdeal_kerClass loopUrsiniTerms.zero (models_loopVariety_of_loop Q)

/-! ### 2. Theorem 2.6 `(i)` for Loops: Terms `(3.11)`–`(3.14)` -/

/-- Pure-ideal multiplication split term `y₁ · y₂` (`(3.11)`, first term). -/
@[expose] def loopTerm311Mul : loopLang.SplitTerm :=
  ⟨0, 2, loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))⟩
@[simp, grind =] theorem loopTerm311Mul_paramArity : loopTerm311Mul.paramArity = 0 := rfl
@[simp, grind =] theorem loopTerm311Mul_idealArity : loopTerm311Mul.idealArity = 2 := rfl
@[simp] theorem eval_loopTerm311Mul (Q : Type w) [Loop Q] (x : Fin 0 → Q) (y : Fin 2 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm311Mul x y = y 0 * y 1 := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm311Mul x y).trans rfl
@[simp] theorem closedSet_loopTerm311Mul_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm311Mul H ↔
      ∀ ⦃a b : Q⦄, a ∈ H → b ∈ H → a * b ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a b ha hb ↦ (eval_loopTerm311Mul Q Fin.elim0 ![a, b]) ▸
      hc Fin.elim0 ![a, b] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun hmul (x : Fin 0 → Q) (y : Fin 2 → Q) hy ↦
      (eval_loopTerm311Mul Q x y).symm ▸ hmul (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

/-- Pure-ideal right-division split term `y₁ / y₂` (`(3.11)`, second term; also in `(3.23)`). -/
@[expose] def loopTerm311Rdiv : loopLang.SplitTerm :=
  ⟨0, 2, loopRdivTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))⟩
@[simp, grind =] theorem loopTerm311Rdiv_paramArity : loopTerm311Rdiv.paramArity = 0 := rfl
@[simp, grind =] theorem loopTerm311Rdiv_idealArity : loopTerm311Rdiv.idealArity = 2 := rfl
@[simp] theorem eval_loopTerm311Rdiv (Q : Type w) [Loop Q] (x : Fin 0 → Q) (y : Fin 2 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm311Rdiv x y =
      Quasigroup.rdiv (y 0) (y 1) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm311Rdiv x y).trans rfl
@[simp] theorem closedSet_loopTerm311Rdiv_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm311Rdiv H ↔
      ∀ ⦃a b : Q⦄, a ∈ H → b ∈ H → Quasigroup.rdiv a b ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a b ha hb ↦ (eval_loopTerm311Rdiv Q Fin.elim0 ![a, b]) ▸
      hc Fin.elim0 ![a, b] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun hrdiv (x : Fin 0 → Q) (y : Fin 2 → Q) hy ↦
      (eval_loopTerm311Rdiv Q x y).symm ▸ hrdiv (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

/-- Multi-coordinate multiplication coset split term `((y₁ x₁)(y₂ x₂)) / (x₁ x₂)` (`(3.12)`). -/
@[expose] def loopTerm312 : loopLang.SplitTerm :=
  ⟨2, 2, loopRdivTerm
    (loopMulTerm (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
      (loopMulTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1))))
    (loopMulTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem loopTerm312_paramArity : loopTerm312.paramArity = 2 := rfl
@[simp, grind =] theorem loopTerm312_idealArity : loopTerm312.idealArity = 2 := rfl
@[simp] theorem eval_loopTerm312 (Q : Type w) [Loop Q] (x : Fin 2 → Q) (y : Fin 2 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm312 x y =
      Quasigroup.rdiv ((y 0 * x 0) * (y 1 * x 1)) (x 0 * x 1) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm312 x y).trans rfl
@[simp] theorem closedSet_loopTerm312_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm312 H ↔
      ∀ (x₀ x₁ : Q) ⦃y₀ y₁ : Q⦄, y₀ ∈ H → y₁ ∈ H →
        Quasigroup.rdiv ((y₀ * x₀) * (y₁ * x₁)) (x₀ * x₁) ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ y₀ y₁ hy₀ hy₁ ↦ (eval_loopTerm312 Q ![x₀, x₁] ![y₀, y₁]) ▸
      hc ![x₀, x₁] ![y₀, y₁] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun h (x : Fin 2 → Q) (y : Fin 2 → Q) hy ↦
      (eval_loopTerm312 Q x y).symm ▸ h (x 0) (x 1) (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

/-- Multi-coordinate right-division coset split term `((y₁ x₁) / (y₂ x₂)) / (x₁ / x₂)`
(`(3.13)`). -/
@[expose] def loopTerm313 : loopLang.SplitTerm :=
  ⟨2, 2, loopRdivTerm
    (loopRdivTerm (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
      (loopMulTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1))))
    (loopRdivTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem loopTerm313_paramArity : loopTerm313.paramArity = 2 := rfl
@[simp, grind =] theorem loopTerm313_idealArity : loopTerm313.idealArity = 2 := rfl
@[simp] theorem eval_loopTerm313 (Q : Type w) [Loop Q] (x : Fin 2 → Q) (y : Fin 2 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm313 x y =
      Quasigroup.rdiv (Quasigroup.rdiv (y 0 * x 0) (y 1 * x 1)) (Quasigroup.rdiv (x 0) (x 1)) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm313 x y).trans rfl
@[simp] theorem closedSet_loopTerm313_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm313 H ↔
      ∀ (x₀ x₁ : Q) ⦃y₀ y₁ : Q⦄, y₀ ∈ H → y₁ ∈ H →
        Quasigroup.rdiv (Quasigroup.rdiv (y₀ * x₀) (y₁ * x₁)) (Quasigroup.rdiv x₀ x₁) ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ y₀ y₁ hy₀ hy₁ ↦ (eval_loopTerm313 Q ![x₀, x₁] ![y₀, y₁]) ▸
      hc ![x₀, x₁] ![y₀, y₁] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun h (x : Fin 2 → Q) (y : Fin 2 → Q) hy ↦
      (eval_loopTerm313 Q x y).symm ▸ h (x 0) (x 1) (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

/-- Multi-coordinate left-division coset split term `((y₁ x₁) \ (y₂ x₂)) / (x₁ \ x₂)` (`(3.14)`). -/
@[expose] def loopTerm314 : loopLang.SplitTerm :=
  ⟨2, 2, loopRdivTerm
    (loopLdivTerm (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
      (loopMulTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1))))
    (loopLdivTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem loopTerm314_paramArity : loopTerm314.paramArity = 2 := rfl
@[simp, grind =] theorem loopTerm314_idealArity : loopTerm314.idealArity = 2 := rfl
@[simp] theorem eval_loopTerm314 (Q : Type w) [Loop Q] (x : Fin 2 → Q) (y : Fin 2 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm314 x y =
      Quasigroup.rdiv (Quasigroup.ldiv (y 0 * x 0) (y 1 * x 1)) (Quasigroup.ldiv (x 0) (x 1)) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm314 x y).trans rfl
@[simp] theorem closedSet_loopTerm314_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm314 H ↔
      ∀ (x₀ x₁ : Q) ⦃y₀ y₁ : Q⦄, y₀ ∈ H → y₁ ∈ H →
        Quasigroup.rdiv (Quasigroup.ldiv (y₀ * x₀) (y₁ * x₁)) (Quasigroup.ldiv x₀ x₁) ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ y₀ y₁ hy₀ hy₁ ↦ (eval_loopTerm314 Q ![x₀, x₁] ![y₀, y₁]) ▸
      hc ![x₀, x₁] ![y₀, y₁] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun h (x : Fin 2 → Q) (y : Fin 2 → Q) hy ↦
      (eval_loopTerm314 Q x y).symm ▸ h (x 0) (x 1) (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

/-- Ideal-determining term set `(3.11)`–`(3.14)` for `loopVariety` from Theorem 2.6 `(i)`. -/
def loopIdealTermSetI : Set loopLang.SplitTerm :=
  {loopTerm311Mul, loopTerm311Rdiv, loopTerm312, loopTerm313, loopTerm314}

theorem loopIdealTermSetI_def :
    loopIdealTermSetI =
      {loopTerm311Mul, loopTerm311Rdiv, loopTerm312, loopTerm313, loopTerm314} := by rfl

private theorem isIdealTerm_mem_loopIdealTermSetI {t : loopLang.SplitTerm}
    (ht : t ∈ loopIdealTermSetI) : loopVariety.IsIdealTerm loopUrsiniTerms.zero t := by
  rw [loopIdealTermSetI_def] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · dsimp only [loopTerm311Mul]; exact mk_loopIdealTerm _ fun A _ _ ↦ mul_one (1 : A)
  · dsimp only [loopTerm311Rdiv]; exact mk_loopIdealTerm _ fun A _ _ ↦ Loop.rdiv_self (1 : A)
  · dsimp only [loopTerm312]
    exact mk_loopIdealTerm _ fun A _ x ↦ by
      change Quasigroup.rdiv ((1 * x 0) * (1 * x 1)) (x 0 * x 1) = 1
      rw [one_mul, one_mul, Loop.rdiv_self]
  · dsimp only [loopTerm313]
    exact mk_loopIdealTerm _ fun A _ x ↦ by
      change Quasigroup.rdiv (Quasigroup.rdiv (1 * x 0) (1 * x 1)) (Quasigroup.rdiv (x 0) (x 1)) = 1
      rw [one_mul, one_mul, Loop.rdiv_self]
  · dsimp only [loopTerm314]
    exact mk_loopIdealTerm _ fun A _ x ↦ by
      change Quasigroup.rdiv (Quasigroup.ldiv (1 * x 0) (1 * x 1)) (Quasigroup.ldiv (x 0) (x 1)) = 1
      rw [one_mul, one_mul, Loop.rdiv_self]

/-- **Theorem 2.6 `(i)` for Loops**: the five split terms `(3.11)`–`(3.14)` determine `0`-ideals in
`loopVariety`. -/
theorem determinesIdeals_loopIdealTermSetI :
    Variety.DeterminesIdeals.{0, 0, w} loopVariety loopUrsiniTerms.zero loopIdealTermSetI := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_mem_loopIdealTermSetI ht, fun A _ hA H hne ↦ ?_⟩
  refine ⟨fun hclosed ↦ ?_, fun hH t ht ↦ hH.closed (isIdealTerm_mem_loopIdealTermSetI ht)⟩
  rw [(determinesIdeals_idealTermSetI loopVariety_satisfiesUrsiniTerms).isZeroIdeal_iff hA hne]
  obtain ⟨inst, hstr⟩ := exists_loop_of_models_loopVariety hA
  subst hstr
  let _ : Loop A := inst
  let _ : loopLang.Structure A := loopStructureOfLoop A
  have hcMul := hclosed _ (Or.inl rfl); dsimp only [loopTerm311Mul] at hcMul
  have hcRdiv := hclosed _ (Or.inr (Or.inl rfl)); dsimp only [loopTerm311Rdiv] at hcRdiv
  have hc312 := hclosed _ (Or.inr (Or.inr (Or.inl rfl))); dsimp only [loopTerm312] at hc312
  have hc313 := hclosed _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  dsimp only [loopTerm313] at hc313
  have hc314 := hclosed _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  dsimp only [loopTerm314] at hc314
  have hMul := (closedSet_mk_iff _ H).mp hcMul
  have hRdiv := (closedSet_mk_iff _ H).mp hcRdiv
  have h312 := (closedSet_mk_iff _ H).mp hc312
  have h313 := (closedSet_mk_iff _ H).mp hc313
  have h314 := (closedSet_mk_iff _ H).mp hc314
  have h1 : (1 : A) ∈ H := by
    obtain ⟨h₀, hh₀⟩ := hne
    have h0 := hRdiv Fin.elim0 ![h₀, h₀] fun j ↦ by fin_cases j <;> exact hh₀
    change Quasigroup.rdiv h₀ h₀ ∈ H at h0
    rwa [Loop.rdiv_self] at h0
  let i₀ : Fin loopUrsiniTerms.arity := ⟨0, Nat.zero_lt_one⟩
  intro t ht
  rcases mem_idealTermSetI_iff.mp ht with (((rfl | ⟨i, rfl⟩) | ⟨_, f, i, rfl⟩) | ⟨i, rfl⟩)
  · rw [closedSet_thetaIdealSplitTerm_iff, closedUnderTheta_iff]
    intro h y₀ hh hy₀
    rw [evalTheta_loopUrsiniTerms]
    exact hMul Fin.elim0 ![h i₀, y₀] fun j ↦ by
      fin_cases j
      · exact hh i₀
      · exact hy₀
  · rw [closedSet_alphaIdealSplitTerm_iff]
    intro x y hx hy
    rw [evalAlpha_loopUrsiniTerms]
    exact hRdiv Fin.elim0 ![x, y] fun j ↦ by fin_cases j <;> assumption
  · rw [closedSet_alphaFunMultiThetaSplitTerm_iff]
    intro a h hh
    rw [evalAlpha_loopUrsiniTerms]
    cases f with
    | one =>
        change Quasigroup.rdiv 1 1 ∈ H
        rwa [Loop.rdiv_self]
    | mul =>
        simp only [evalTheta_loopUrsiniTerms]
        exact h312 a ![h 0 i₀, h 1 i₀] fun j ↦ by fin_cases j <;> exact hh _ _
    | rdiv =>
        simp only [evalTheta_loopUrsiniTerms]
        exact h313 a ![h 0 i₀, h 1 i₀] fun j ↦ by fin_cases j <;> exact hh _ _
    | ldiv =>
        simp only [evalTheta_loopUrsiniTerms]
        exact h314 a ![h 0 i₀, h 1 i₀] fun j ↦ by fin_cases j <;> exact hh _ _
  · rw [closedSet_alphaThetaMultiThetaSplitTerm_iff]
    intro a h hh
    rw [evalAlpha_loopUrsiniTerms]
    simp only [evalTheta_loopUrsiniTerms]
    exact h312 a ![h 0 i₀, h 1 i₀] fun j ↦ by fin_cases j <;> exact hh _ _

/-! ### 3. Counterexample to Literal `(3.15)` and Repaired Theorem 2.6 `(iv)` -/

/-- Literal printed two-parameter split term `(y₁ x₁) / (y₂ x₂)` from equation `(3.15)` (typo for
`(y₁ x₁) / (y₂ x₁)`). -/
@[expose] def loopLiteralTerm315 : loopLang.SplitTerm :=
  ⟨2, 2, loopRdivTerm
    (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
    (loopMulTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem loopLiteralTerm315_paramArity :
    loopLiteralTerm315.paramArity = 2 := rfl
@[simp, grind =] theorem loopLiteralTerm315_idealArity :
    loopLiteralTerm315.idealArity = 2 := rfl
@[simp] theorem eval_loopLiteralTerm315 (Q : Type w) [Loop Q] (x : Fin 2 → Q) (y : Fin 2 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopLiteralTerm315 x y =
      Quasigroup.rdiv (y 0 * x 0) (y 1 * x 1) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopLiteralTerm315 x y).trans rfl
@[simp] theorem closedSet_loopLiteralTerm315_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopLiteralTerm315 H ↔
      ∀ (x₀ x₁ : Q) ⦃y₀ y₁ : Q⦄, y₀ ∈ H → y₁ ∈ H →
        Quasigroup.rdiv (y₀ * x₀) (y₁ * x₁) ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ y₀ y₁ hy₀ hy₁ ↦ (eval_loopLiteralTerm315 Q ![x₀, x₁] ![y₀, y₁]) ▸
      hc ![x₀, x₁] ![y₀, y₁] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun h (x : Fin 2 → Q) (y : Fin 2 → Q) hy ↦
      (eval_loopLiteralTerm315 Q x y).symm ▸ h (x 0) (x 1) (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

/-- On the non-associative loop `Loop.CommLoop6`, `loopLiteralTerm315` evaluates at
`x = ![⟨1⟩, ⟨0⟩]` and `y = ![1, 1]` to `⟨1⟩ ≠ 1`. -/
theorem eval_loopLiteralTerm315_commLoop6 :
    @SplitTerm.eval loopLang Loop.CommLoop6 (loopStructureOfLoop Loop.CommLoop6)
      loopLiteralTerm315 ![⟨1⟩, ⟨0⟩] ![1, 1] = ⟨1⟩ := by
  let _ : loopLang.Structure Loop.CommLoop6 := loopStructureOfLoop Loop.CommLoop6
  dsimp only [loopLiteralTerm315]
  rw [SplitTerm.eval_mk]
  decide

/-- The literal printed term `(3.15)` `(y₁ x₁) / (y₂ x₂)` is NOT an ideal term of `loopVariety`,
refuted on the non-associative commutative loop `Loop.CommLoop6`. -/
theorem not_isIdealTerm_loopLiteralTerm315 :
    ¬ loopVariety.IsIdealTerm loopUrsiniTerms.zero loopLiteralTerm315 := by
  let _ : loopLang.Structure Loop.CommLoop6 := loopStructureOfLoop Loop.CommLoop6
  intro h
  have hComm := (SplitTerm.isIdealTermIn_iff loopLiteralTerm315 loopUrsiniTerms.zero
    Loop.CommLoop6).mp
      ((Variety.isIdealTerm_iff _ _ _).mp h Loop.CommLoop6 models_loopVariety_commLoop6)
      ![⟨1⟩, ⟨0⟩]
  have hy : (fun _ : Fin 2 ↦ closedEval loopUrsiniTerms.zero Loop.CommLoop6) = ![1, 1] := by
    funext j; fin_cases j <;> exact closedEval_loopZero Loop.CommLoop6
  have hev := eval_loopLiteralTerm315_commLoop6
  dsimp only [loopLiteralTerm315] at hComm hev
  rw [hy, hev, closedEval_loopZero Loop.CommLoop6] at hComm
  exact (by decide : (⟨1⟩ : Loop.CommLoop6) ≠ 1) hComm

/-- In any `Loop Q`, closure of a subset `H` containing `1` under the literal printed term `(3.15)`
forces `H = Set.univ`. -/
theorem closedSet_loopLiteralTerm315_eq_univ {Q : Type w} [Loop Q] {H : Set Q}
    (h1 : (1 : Q) ∈ H)
    (hclosed : @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopLiteralTerm315 H) :
    H = Set.univ := by
  dsimp only [loopLiteralTerm315] at hclosed
  have hc := (closedSet_mk_iff _ H).mp hclosed
  ext a
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hmem := hc ![a, 1] ![1, 1] fun j ↦ by fin_cases j <;> exact h1
  change Quasigroup.rdiv (1 * a) (1 * 1) ∈ H at hmem
  rwa [one_mul, mul_one, Loop.rdiv_one] at hmem

/-- On `Loop.CommLoop6`, `{1}` is a `0`-ideal of `loopVariety` that is not closed under
`loopLiteralTerm315`. -/
theorem not_closedSet_loopLiteralTerm315_bot_commLoop6 :
    @Variety.IsZeroIdeal loopLang Loop.CommLoop6 (loopStructureOfLoop Loop.CommLoop6)
      loopVariety loopUrsiniTerms.zero ({1} : Set Loop.CommLoop6) ∧
    ¬ @SplitTerm.ClosedSet loopLang Loop.CommLoop6 (loopStructureOfLoop Loop.CommLoop6)
      loopLiteralTerm315 ({1} : Set Loop.CommLoop6) := by
  refine ⟨(isZeroIdeal_loopVariety_iff_isNormalSubloop Loop.CommLoop6 {1}).mpr
    Loop.isNormalSubloop_bot, fun hc ↦ ?_⟩
  have huniv := closedSet_loopLiteralTerm315_eq_univ (Set.mem_singleton (1 : Loop.CommLoop6)) hc
  have hmem : (⟨1⟩ : Loop.CommLoop6) ∈ ({1} : Set Loop.CommLoop6) := by
    rw [huniv]; trivial
  exact (by decide : (⟨1⟩ : Loop.CommLoop6) ≠ 1) (Set.mem_singleton_iff.mp hmem)

/-- Repaired one-parameter diagonal coset split term `(y₁ x₁) / (y₂ x₁)` (`(3.15')`, matching
`(2.18)` in Theorem 2.6 `(iv)`). -/
@[expose] def loopRepairedTerm315 : loopLang.SplitTerm :=
  ⟨1, 2, loopRdivTerm
    (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
    (loopMulTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inl 0)))⟩
@[simp, grind =] theorem loopRepairedTerm315_paramArity :
    loopRepairedTerm315.paramArity = 1 := rfl
@[simp, grind =] theorem loopRepairedTerm315_idealArity :
    loopRepairedTerm315.idealArity = 2 := rfl
@[simp] theorem eval_loopRepairedTerm315 (Q : Type w) [Loop Q] (x : Fin 1 → Q) (y : Fin 2 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopRepairedTerm315 x y =
      Quasigroup.rdiv (y 0 * x 0) (y 1 * x 0) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopRepairedTerm315 x y).trans rfl
@[simp] theorem closedSet_loopRepairedTerm315_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopRepairedTerm315 H ↔
      ∀ (x₀ : Q) ⦃y₀ y₁ : Q⦄, y₀ ∈ H → y₁ ∈ H → Quasigroup.rdiv (y₀ * x₀) (y₁ * x₀) ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ y₀ y₁ hy₀ hy₁ ↦ (eval_loopRepairedTerm315 Q ![x₀] ![y₀, y₁]) ▸
      hc ![x₀] ![y₀, y₁] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun h (x : Fin 1 → Q) (y : Fin 2 → Q) hy ↦ (eval_loopRepairedTerm315 Q x y).symm ▸
      h (x 0) (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

/-- Pure-ideal multiplication split term `y₁ · y₂` (`(3.16)`). -/
@[expose] def loopTerm316 : loopLang.SplitTerm :=
  ⟨0, 2, loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))⟩
@[simp, grind =] theorem loopTerm316_paramArity : loopTerm316.paramArity = 0 := rfl
@[simp, grind =] theorem loopTerm316_idealArity : loopTerm316.idealArity = 2 := rfl
@[simp] theorem eval_loopTerm316 (Q : Type w) [Loop Q] (x : Fin 0 → Q) (y : Fin 2 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm316 x y = y 0 * y 1 := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm316 x y).trans rfl
@[simp] theorem closedSet_loopTerm316_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm316 H ↔
      ∀ ⦃a b : Q⦄, a ∈ H → b ∈ H → a * b ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a b ha hb ↦ (eval_loopTerm316 Q Fin.elim0 ![a, b]) ▸
      hc Fin.elim0 ![a, b] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun hmul (x : Fin 0 → Q) (y : Fin 2 → Q) hy ↦
      (eval_loopTerm316 Q x y).symm ▸ hmul (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

/-- Single-coordinate coset split term `((y₁ x₁) x₂) / (x₁ x₂)` (`(3.17)`). -/
@[expose] def loopTerm317 : loopLang.SplitTerm :=
  ⟨2, 1, loopRdivTerm
    (loopMulTerm (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
      (Term.var (Sum.inl 1)))
    (loopMulTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem loopTerm317_paramArity : loopTerm317.paramArity = 2 := rfl
@[simp, grind =] theorem loopTerm317_idealArity : loopTerm317.idealArity = 1 := rfl
@[simp] theorem eval_loopTerm317 (Q : Type w) [Loop Q] (x : Fin 2 → Q) (y : Fin 1 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm317 x y =
      Quasigroup.rdiv ((y 0 * x 0) * x 1) (x 0 * x 1) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm317 x y).trans rfl
@[simp] theorem closedSet_loopTerm317_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm317 H ↔
      ∀ (x₀ x₁ : Q) ⦃a : Q⦄, a ∈ H → Quasigroup.rdiv ((a * x₀) * x₁) (x₀ * x₁) ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ a ha ↦ (eval_loopTerm317 Q ![x₀, x₁] ![a]) ▸
      hc ![x₀, x₁] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun h (x : Fin 2 → Q) (y : Fin 1 → Q) hy ↦ (eval_loopTerm317 Q x y).symm ▸
      h (x 0) (x 1) (hy (0 : Fin 1))⟩

/-- Single-coordinate coset split term `(x₁ (y₁ x₂)) / (x₁ x₂)` (`(3.18)`). -/
@[expose] def loopTerm318 : loopLang.SplitTerm :=
  ⟨2, 1, loopRdivTerm
    (loopMulTerm (Term.var (Sum.inl 0))
      (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1))))
    (loopMulTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem loopTerm318_paramArity : loopTerm318.paramArity = 2 := rfl
@[simp, grind =] theorem loopTerm318_idealArity : loopTerm318.idealArity = 1 := rfl
@[simp] theorem eval_loopTerm318 (Q : Type w) [Loop Q] (x : Fin 2 → Q) (y : Fin 1 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm318 x y =
      Quasigroup.rdiv (x 0 * (y 0 * x 1)) (x 0 * x 1) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm318 x y).trans rfl
@[simp] theorem closedSet_loopTerm318_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm318 H ↔
      ∀ (x₀ x₁ : Q) ⦃a : Q⦄, a ∈ H → Quasigroup.rdiv (x₀ * (a * x₁)) (x₀ * x₁) ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ a ha ↦ (eval_loopTerm318 Q ![x₀, x₁] ![a]) ▸
      hc ![x₀, x₁] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun h (x : Fin 2 → Q) (y : Fin 1 → Q) hy ↦ (eval_loopTerm318 Q x y).symm ▸
      h (x 0) (x 1) (hy (0 : Fin 1))⟩

/-- Single-coordinate coset split term `((y₁ x₁) / x₂) / (x₁ / x₂)` (`(3.19)`). -/
@[expose] def loopTerm319 : loopLang.SplitTerm :=
  ⟨2, 1, loopRdivTerm
    (loopRdivTerm (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
      (Term.var (Sum.inl 1)))
    (loopRdivTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem loopTerm319_paramArity : loopTerm319.paramArity = 2 := rfl
@[simp, grind =] theorem loopTerm319_idealArity : loopTerm319.idealArity = 1 := rfl
@[simp] theorem eval_loopTerm319 (Q : Type w) [Loop Q] (x : Fin 2 → Q) (y : Fin 1 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm319 x y =
      Quasigroup.rdiv (Quasigroup.rdiv (y 0 * x 0) (x 1)) (Quasigroup.rdiv (x 0) (x 1)) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm319 x y).trans rfl
@[simp] theorem closedSet_loopTerm319_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm319 H ↔
      ∀ (x₀ x₁ : Q) ⦃a : Q⦄, a ∈ H →
        Quasigroup.rdiv (Quasigroup.rdiv (a * x₀) x₁) (Quasigroup.rdiv x₀ x₁) ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ a ha ↦ (eval_loopTerm319 Q ![x₀, x₁] ![a]) ▸
      hc ![x₀, x₁] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun h (x : Fin 2 → Q) (y : Fin 1 → Q) hy ↦ (eval_loopTerm319 Q x y).symm ▸
      h (x 0) (x 1) (hy (0 : Fin 1))⟩

/-- Single-coordinate coset split term `(x₁ \ (y x₂)) / (x₁ \ x₂)` (`(3.20)`). -/
@[expose] def loopTerm320 : loopLang.SplitTerm :=
  ⟨2, 1, loopRdivTerm
    (loopLdivTerm (Term.var (Sum.inl 0))
      (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1))))
    (loopLdivTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem loopTerm320_paramArity : loopTerm320.paramArity = 2 := rfl
@[simp, grind =] theorem loopTerm320_idealArity : loopTerm320.idealArity = 1 := rfl
@[simp] theorem eval_loopTerm320 (Q : Type w) [Loop Q] (x : Fin 2 → Q) (y : Fin 1 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm320 x y =
      Quasigroup.rdiv (Quasigroup.ldiv (x 0) (y 0 * x 1)) (Quasigroup.ldiv (x 0) (x 1)) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm320 x y).trans rfl
@[simp] theorem closedSet_loopTerm320_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm320 H ↔
      ∀ (x₀ x₁ : Q) ⦃a : Q⦄, a ∈ H →
        Quasigroup.rdiv (Quasigroup.ldiv x₀ (a * x₁)) (Quasigroup.ldiv x₀ x₁) ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ a ha ↦ (eval_loopTerm320 Q ![x₀, x₁] ![a]) ▸
      hc ![x₀, x₁] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun h (x : Fin 2 → Q) (y : Fin 1 → Q) hy ↦ (eval_loopTerm320 Q x y).symm ▸
      h (x 0) (x 1) (hy (0 : Fin 1))⟩

/-- Single-coordinate coset split term `(x₁ / (y x₂)) / (x₁ / x₂)` (`(3.21)`). -/
@[expose] def loopTerm321 : loopLang.SplitTerm :=
  ⟨2, 1, loopRdivTerm
    (loopRdivTerm (Term.var (Sum.inl 0))
      (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 1))))
    (loopRdivTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem loopTerm321_paramArity : loopTerm321.paramArity = 2 := rfl
@[simp, grind =] theorem loopTerm321_idealArity : loopTerm321.idealArity = 1 := rfl
@[simp] theorem eval_loopTerm321 (Q : Type w) [Loop Q] (x : Fin 2 → Q) (y : Fin 1 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm321 x y =
      Quasigroup.rdiv (Quasigroup.rdiv (x 0) (y 0 * x 1)) (Quasigroup.rdiv (x 0) (x 1)) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm321 x y).trans rfl
@[simp] theorem closedSet_loopTerm321_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm321 H ↔
      ∀ (x₀ x₁ : Q) ⦃a : Q⦄, a ∈ H →
        Quasigroup.rdiv (Quasigroup.rdiv x₀ (a * x₁)) (Quasigroup.rdiv x₀ x₁) ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ a ha ↦ (eval_loopTerm321 Q ![x₀, x₁] ![a]) ▸
      hc ![x₀, x₁] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun h (x : Fin 2 → Q) (y : Fin 1 → Q) hy ↦ (eval_loopTerm321 Q x y).symm ▸
      h (x 0) (x 1) (hy (0 : Fin 1))⟩

/-- Single-coordinate coset split term `((y₁ x₁) \ x₂) / (x₁ \ x₂)` (`(3.22)`). -/
@[expose] def loopTerm322 : loopLang.SplitTerm :=
  ⟨2, 1, loopRdivTerm
    (loopLdivTerm (loopMulTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inl 0)))
      (Term.var (Sum.inl 1)))
    (loopLdivTerm (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))⟩
@[simp, grind =] theorem loopTerm322_paramArity : loopTerm322.paramArity = 2 := rfl
@[simp, grind =] theorem loopTerm322_idealArity : loopTerm322.idealArity = 1 := rfl
@[simp] theorem eval_loopTerm322 (Q : Type w) [Loop Q] (x : Fin 2 → Q) (y : Fin 1 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm322 x y =
      Quasigroup.rdiv (Quasigroup.ldiv (y 0 * x 0) (x 1)) (Quasigroup.ldiv (x 0) (x 1)) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm322 x y).trans rfl
@[simp] theorem closedSet_loopTerm322_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm322 H ↔
      ∀ (x₀ x₁ : Q) ⦃a : Q⦄, a ∈ H →
        Quasigroup.rdiv (Quasigroup.ldiv (a * x₀) x₁) (Quasigroup.ldiv x₀ x₁) ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x₀ x₁ a ha ↦ (eval_loopTerm322 Q ![x₀, x₁] ![a]) ▸
      hc ![x₀, x₁] ![a] (fun j : Fin 1 ↦ by fin_cases j; exact ha),
    fun h (x : Fin 2 → Q) (y : Fin 1 → Q) hy ↦ (eval_loopTerm322 Q x y).symm ▸
      h (x 0) (x 1) (hy (0 : Fin 1))⟩

/-- Repaired ideal-determining term set `(3.15')` and `(3.16)`–`(3.22)` for `loopVariety` from
Theorem 2.6 `(iv)`. -/
def loopIdealTermSetIV : Set loopLang.SplitTerm :=
  {loopRepairedTerm315, loopTerm316, loopTerm317, loopTerm318,
    loopTerm319, loopTerm320, loopTerm321, loopTerm322}

theorem loopIdealTermSetIV_def :
    loopIdealTermSetIV =
      {loopRepairedTerm315, loopTerm316, loopTerm317, loopTerm318,
        loopTerm319, loopTerm320, loopTerm321, loopTerm322} := by rfl

private theorem isIdealTerm_mem_loopIdealTermSetIV {t : loopLang.SplitTerm}
    (ht : t ∈ loopIdealTermSetIV) : loopVariety.IsIdealTerm loopUrsiniTerms.zero t := by
  rw [loopIdealTermSetIV_def] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [loopRepairedTerm315]
    exact mk_loopIdealTerm _ fun A _ x ↦ by
      change Quasigroup.rdiv (1 * x 0) (1 * x 0) = 1; rw [one_mul, Loop.rdiv_self]
  · dsimp only [loopTerm316]; exact mk_loopIdealTerm _ fun A _ _ ↦ mul_one (1 : A)
  · dsimp only [loopTerm317]
    exact mk_loopIdealTerm _ fun A _ x ↦ by
      change Quasigroup.rdiv ((1 * x 0) * x 1) (x 0 * x 1) = 1; rw [one_mul, Loop.rdiv_self]
  · dsimp only [loopTerm318]
    exact mk_loopIdealTerm _ fun A _ x ↦ by
      change Quasigroup.rdiv (x 0 * (1 * x 1)) (x 0 * x 1) = 1; rw [one_mul, Loop.rdiv_self]
  · dsimp only [loopTerm319]
    exact mk_loopIdealTerm _ fun A _ x ↦ by
      change Quasigroup.rdiv (Quasigroup.rdiv (1 * x 0) (x 1)) (Quasigroup.rdiv (x 0) (x 1)) = 1
      rw [one_mul, Loop.rdiv_self]
  · dsimp only [loopTerm320]
    exact mk_loopIdealTerm _ fun A _ x ↦ by
      change Quasigroup.rdiv (Quasigroup.ldiv (x 0) (1 * x 1)) (Quasigroup.ldiv (x 0) (x 1)) = 1
      rw [one_mul, Loop.rdiv_self]
  · dsimp only [loopTerm321]
    exact mk_loopIdealTerm _ fun A _ x ↦ by
      change Quasigroup.rdiv (Quasigroup.rdiv (x 0) (1 * x 1)) (Quasigroup.rdiv (x 0) (x 1)) = 1
      rw [one_mul, Loop.rdiv_self]
  · dsimp only [loopTerm322]
    exact mk_loopIdealTerm _ fun A _ x ↦ by
      change Quasigroup.rdiv (Quasigroup.ldiv (1 * x 0) (x 1)) (Quasigroup.ldiv (x 0) (x 1)) = 1
      rw [one_mul, Loop.rdiv_self]

/-- **Repaired Theorem 2.6 `(iv)` for Loops**: the repaired term `(3.15')` `(y₁ x₁) / (y₂ x₁)`
together with `(3.16)`–`(3.22)` determines `0`-ideals in `loopVariety`. -/
theorem determinesIdeals_loopIdealTermSetIV :
    Variety.DeterminesIdeals.{0, 0, w} loopVariety loopUrsiniTerms.zero loopIdealTermSetIV := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_mem_loopIdealTermSetIV ht, fun A _ hA H hne ↦ ?_⟩
  refine ⟨fun hclosed ↦ ?_, fun hH t ht ↦ hH.closed (isIdealTerm_mem_loopIdealTermSetIV ht)⟩
  rw [(determinesIdeals_idealTermSetIV loopVariety_satisfiesUrsiniTerms).isZeroIdeal_iff hA hne]
  obtain ⟨inst, hstr⟩ := exists_loop_of_models_loopVariety hA
  subst hstr
  let _ : Loop A := inst
  let _ : loopLang.Structure A := loopStructureOfLoop A
  have h315 := (closedSet_loopRepairedTerm315_iff A H).mp (hclosed _ (Or.inl rfl))
  have h316 := (closedSet_loopTerm316_iff A H).mp (hclosed _ (Or.inr (Or.inl rfl)))
  have h317 := (closedSet_loopTerm317_iff A H).mp (hclosed _ (Or.inr (Or.inr (Or.inl rfl))))
  have h318 := (closedSet_loopTerm318_iff A H).mp
    (hclosed _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h319 := (closedSet_loopTerm319_iff A H).mp
    (hclosed _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have h320 := (closedSet_loopTerm320_iff A H).mp
    (hclosed _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have h321 := (closedSet_loopTerm321_iff A H).mp
    (hclosed _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have h322 := (closedSet_loopTerm322_iff A H).mp
    (hclosed _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  let i₀ : Fin loopUrsiniTerms.arity := ⟨0, Nat.zero_lt_one⟩
  intro t ht
  rcases mem_idealTermSetIV_iff.mp ht with (((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨_, f, i, j, rfl⟩)
  · rw [closedSet_thetaIdealSplitTerm_iff, closedUnderTheta_iff]
    intro h y₀ hh hy₀; rw [evalTheta_loopUrsiniTerms]; exact h316 (hh i₀) hy₀
  · rw [closedSet_alphaZeroSplitTerm_iff]
    intro x hx; rw [evalAlpha_loopUrsiniTerms, evalZero_loopUrsiniTerms, Loop.rdiv_one]; exact hx
  · rw [closedSet_alphaDiagThetaSplitTerm_iff]
    intro a h h' hh hh'
    rw [evalAlpha_loopUrsiniTerms, evalTheta_loopUrsiniTerms, evalTheta_loopUrsiniTerms]
    exact h315 a (hh i₀) (hh' i₀)
  · rw [closedSet_alphaFunSingleThetaSplitTerm_iff]
    intro a h hh; rw [evalAlpha_loopUrsiniTerms, evalTheta_loopUrsiniTerms]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    cases f with
    | one => exact j.elim0
    | mul =>
        fin_cases j
        · change Quasigroup.rdiv (Function.update a 0 (h i₀ * a 0) 0 *
            Function.update a 0 (h i₀ * a 0) 1) (a 0 * a 1) ∈ H
          rw [Function.update_self, Function.update_of_ne h10]; exact h317 (a 0) (a 1) (hh i₀)
        · change Quasigroup.rdiv (Function.update a 1 (h i₀ * a 1) 0 *
            Function.update a 1 (h i₀ * a 1) 1) (a 0 * a 1) ∈ H
          rw [Function.update_of_ne h01, Function.update_self]; exact h318 (a 0) (a 1) (hh i₀)
    | rdiv =>
        fin_cases j
        · change Quasigroup.rdiv (Quasigroup.rdiv (Function.update a 0 (h i₀ * a 0) 0)
            (Function.update a 0 (h i₀ * a 0) 1)) (Quasigroup.rdiv (a 0) (a 1)) ∈ H
          rw [Function.update_self, Function.update_of_ne h10]; exact h319 (a 0) (a 1) (hh i₀)
        · change Quasigroup.rdiv (Quasigroup.rdiv (Function.update a 1 (h i₀ * a 1) 0)
            (Function.update a 1 (h i₀ * a 1) 1)) (Quasigroup.rdiv (a 0) (a 1)) ∈ H
          rw [Function.update_of_ne h01, Function.update_self]; exact h321 (a 0) (a 1) (hh i₀)
    | ldiv =>
        fin_cases j
        · change Quasigroup.rdiv (Quasigroup.ldiv (Function.update a 0 (h i₀ * a 0) 0)
            (Function.update a 0 (h i₀ * a 0) 1)) (Quasigroup.ldiv (a 0) (a 1)) ∈ H
          rw [Function.update_self, Function.update_of_ne h10]; exact h322 (a 0) (a 1) (hh i₀)
        · change Quasigroup.rdiv (Quasigroup.ldiv (Function.update a 1 (h i₀ * a 1) 0)
            (Function.update a 1 (h i₀ * a 1) 1)) (Quasigroup.ldiv (a 0) (a 1)) ∈ H
          rw [Function.update_of_ne h01, Function.update_self]; exact h320 (a 0) (a 1) (hh i₀)

/-! ### 4. Bruck's Theorem: Terms `(3.16)`–`(3.20)` and `(3.23)` -/

/-- Pure-ideal left-division split term `y₁ \ y₂` (`(3.23)`, second term). -/
@[expose] def loopTerm323Ldiv : loopLang.SplitTerm :=
  ⟨0, 2, loopLdivTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))⟩
@[simp, grind =] theorem loopTerm323Ldiv_paramArity : loopTerm323Ldiv.paramArity = 0 := rfl
@[simp, grind =] theorem loopTerm323Ldiv_idealArity : loopTerm323Ldiv.idealArity = 2 := rfl
@[simp] theorem eval_loopTerm323Ldiv (Q : Type w) [Loop Q] (x : Fin 0 → Q) (y : Fin 2 → Q) :
    @SplitTerm.eval loopLang Q (loopStructureOfLoop Q) loopTerm323Ldiv x y =
      Quasigroup.ldiv (y 0) (y 1) := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact (SplitTerm.eval_def loopTerm323Ldiv x y).trans rfl
@[simp] theorem closedSet_loopTerm323Ldiv_iff (Q : Type w) [Loop Q] (H : Set Q) :
    @SplitTerm.ClosedSet loopLang Q (loopStructureOfLoop Q) loopTerm323Ldiv H ↔
      ∀ ⦃a b : Q⦄, a ∈ H → b ∈ H → Quasigroup.ldiv a b ∈ H := by
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc a b ha hb ↦ (eval_loopTerm323Ldiv Q Fin.elim0 ![a, b]) ▸
      hc Fin.elim0 ![a, b] (fun j : Fin 2 ↦ by fin_cases j <;> assumption),
    fun hldiv (x : Fin 0 → Q) (y : Fin 2 → Q) hy ↦
      (eval_loopTerm323Ldiv Q x y).symm ▸ hldiv (hy (0 : Fin 2)) (hy (1 : Fin 2))⟩

/-- Bruck's ideal-determining set `(3.16)`–`(3.20)` together with `(3.23)` (`y₁ / y₂, y₁ \ y₂`). -/
def loopBruckTermSet : Set loopLang.SplitTerm :=
  {loopTerm316, loopTerm317, loopTerm318, loopTerm319, loopTerm320,
    loopTerm311Rdiv, loopTerm323Ldiv}

theorem loopBruckTermSet_def :
    loopBruckTermSet =
      {loopTerm316, loopTerm317, loopTerm318, loopTerm319, loopTerm320,
        loopTerm311Rdiv, loopTerm323Ldiv} := by rfl

private theorem isIdealTerm_mem_loopBruckTermSet {t : loopLang.SplitTerm}
    (ht : t ∈ loopBruckTermSet) : loopVariety.IsIdealTerm loopUrsiniTerms.zero t := by
  rw [loopBruckTermSet_def] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isIdealTerm_mem_loopIdealTermSetIV (Or.inr (Or.inl rfl))
  · exact isIdealTerm_mem_loopIdealTermSetIV (Or.inr (Or.inr (Or.inl rfl)))
  · exact isIdealTerm_mem_loopIdealTermSetIV (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact isIdealTerm_mem_loopIdealTermSetIV (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact isIdealTerm_mem_loopIdealTermSetIV
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact isIdealTerm_mem_loopIdealTermSetI (Or.inr (Or.inl rfl))
  · dsimp only [loopTerm323Ldiv]; exact mk_loopIdealTerm _ fun A _ _ ↦ Loop.ldiv_self (1 : A)

/-- **Bruck's Theorem** (`main.tex` lines 521–524, citing Bruck 1946): the seven split terms
`(3.16)`–`(3.20)` and `(3.23)` determine `0`-ideals in `loopVariety`. -/
theorem determinesIdeals_loopBruckTermSet :
    Variety.DeterminesIdeals.{0, 0, w} loopVariety loopUrsiniTerms.zero loopBruckTermSet := by
  rw [Variety.determinesIdeals_iff]
  refine ⟨fun _ ht ↦ isIdealTerm_mem_loopBruckTermSet ht, fun A _ hA H hne ↦ ?_⟩
  refine ⟨fun hclosed ↦ ?_, fun hH t ht ↦ hH.closed (isIdealTerm_mem_loopBruckTermSet ht)⟩
  rw [determinesIdeals_loopIdealTermSetIV.isZeroIdeal_iff hA hne]
  obtain ⟨inst, hstr⟩ := exists_loop_of_models_loopVariety hA
  subst hstr
  let _ : Loop A := inst
  let _ : loopLang.Structure A := loopStructureOfLoop A
  have hc316 := hclosed _ (Or.inl rfl)
  have hc317 := hclosed _ (Or.inr (Or.inl rfl))
  have hc318 := hclosed _ (Or.inr (Or.inr (Or.inl rfl)))
  have hc319 := hclosed _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hc320 := hclosed _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hMul := (closedSet_loopTerm316_iff A H).mp hc316
  have hRdiv := (closedSet_loopTerm311Rdiv_iff A H).mp
    (hclosed _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have h317 := (closedSet_loopTerm317_iff A H).mp hc317
  have h318 := (closedSet_loopTerm318_iff A H).mp hc318
  have h319 := (closedSet_loopTerm319_iff A H).mp hc319
  have h320 := (closedSet_loopTerm320_iff A H).mp hc320
  have h1 : (1 : A) ∈ H := by
    obtain ⟨h₀, hh₀⟩ := hne
    simpa only [Loop.rdiv_self] using hRdiv hh₀ hh₀
  have hLdivMul (b : A) {h : A} (hh : h ∈ H) : Quasigroup.ldiv b (h * b) ∈ H := by
    simpa only [Loop.ldiv_self, Loop.rdiv_one] using h320 b b hh
  have hSymmAux (b : A) {h : A} (hh : h ∈ H) : Quasigroup.rdiv b (h * b) ∈ H := by
    let k : A := Quasigroup.ldiv b (h * b)
    have hmem := h318 b k (hRdiv h1 (hLdivMul b hh))
    simpa only [k, Quasigroup.rdiv_mul_cancel, mul_one, Quasigroup.mul_ldiv_cancel] using hmem
  have hTransAux (c : A) {h₁ h₂ : A} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
      Quasigroup.rdiv (h₁ * (h₂ * c)) c ∈ H := by
    have hmem := h319 (h₂ * c) c hh₁
    rw [Quasigroup.mul_rdiv_cancel] at hmem
    simpa only [Quasigroup.rdiv_mul_cancel] using hMul hmem hh₂
  have hTrans {a b c : A} (hab : Quasigroup.rdiv a b ∈ H) (hbc : Quasigroup.rdiv b c ∈ H) :
      Quasigroup.rdiv a c ∈ H := by
    simpa only [Quasigroup.rdiv_mul_cancel] using hTransAux c hab hbc
  intro t ht
  rw [loopIdealTermSetIV_def] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [closedSet_loopRepairedTerm315_iff]
    intro x₀ y₀ y₁ hy₀ hy₁
    have hleft : Quasigroup.rdiv (y₀ * x₀) x₀ ∈ H := by
      rw [Quasigroup.mul_rdiv_cancel]; exact hy₀
    exact hTrans hleft (hSymmAux x₀ hy₁)
  · exact hc316
  · exact hc317
  · exact hc318
  · exact hc319
  · exact hc320
  · rw [closedSet_loopTerm321_iff]
    intro x₀ x₁ a ha
    let q₁ : A := Quasigroup.rdiv x₀ (a * x₁)
    have hmul : Quasigroup.rdiv (q₁ * x₁) x₀ ∈ H := by
      simpa only [q₁, Quasigroup.rdiv_mul_cancel] using h318 q₁ (a * x₁) (hSymmAux x₁ ha)
    simpa only [Quasigroup.rdiv_mul_cancel, Quasigroup.mul_rdiv_cancel] using h319 x₀ x₁ hmul
  · rw [closedSet_loopTerm322_iff]
    intro x₀ x₁ a ha
    let q₁ : A := Quasigroup.ldiv (a * x₀) x₁
    have hmul : Quasigroup.rdiv (x₀ * q₁) x₁ ∈ H := by
      simpa only [q₁, Quasigroup.rdiv_mul_cancel, Quasigroup.mul_ldiv_cancel] using
        h317 (a * x₀) q₁ (hSymmAux x₀ ha)
    simpa only [Quasigroup.rdiv_mul_cancel, Quasigroup.ldiv_mul_cancel] using h320 x₀ x₁ hmul

/-! ### 5. Variety `Ω-Loop`: Equations `(3.24)`, `(3.25)`, and Higgins's Theorem -/

/-- Extended signature `loopLang.sum Ω` of loops with operators from `Ω`. -/
abbrev omegaLoopLang (Ω : Language.{0, 0}) : Language.{0, 0} := loopLang.sum Ω

/-- Variety `Ω-Loop` of loops equipped with operators from `Ω` (`main.tex` line 526). -/
def omegaLoopVariety (Ω : Language.{0, 0}) : (omegaLoopLang Ω).Variety :=
  ⟨mapFinEquation (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω) '' loopVariety.equations⟩

theorem omegaLoopVariety_def (Ω : Language.{0, 0}) :
    omegaLoopVariety Ω =
      ⟨mapFinEquation (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω) ''
        loopVariety.equations⟩ := by rfl

/-- Mapped Ursini terms `(3.1)` on `omegaLoopLang Ω`. -/
abbrev omegaLoopUrsiniTerms (Ω : Language.{0, 0}) : (omegaLoopLang Ω).UrsiniTerms :=
  mapUrsiniTerms (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω) loopUrsiniTerms

/-- Canonical `(omegaLoopLang Ω)`-structure combining `Loop Q` and `[Ω.Structure Q]`. -/
@[instance_reducible] def omegaLoopStructure (Ω : Language.{0, 0}) (Q : Type w) [Loop Q]
    [Ω.Structure Q] : (omegaLoopLang Ω).Structure Q where
  funMap {_} f xs :=
    match f with
    | Sum.inl fl => (loopStructureOfLoop Q).funMap fl xs
    | Sum.inr ω => Structure.funMap ω xs
  RelMap {_} r xs :=
    match r with
    | Sum.inl rl => rl.elim
    | Sum.inr rω => Structure.RelMap rω xs

/-- `omegaLoopVariety Ω` is a variety extension of `loopVariety` along `LHom.sumInl`. -/
theorem isVarietyExtension_omegaLoopVariety (Ω : Language.{0, 0}) :
    IsVarietyExtension (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω)
      loopVariety (omegaLoopVariety Ω) := by
  rw [isVarietyExtension_iff, omegaLoopVariety_def]
  exact fun e he ↦ ⟨e, he, rfl⟩

/-- `omegaLoopVariety Ω` satisfies the mapped BIT speciale terms `omegaLoopUrsiniTerms Ω`. -/
theorem omegaLoopVariety_satisfiesUrsiniTerms (Ω : Language.{0, 0}) :
    SatisfiesUrsiniTerms (omegaLoopVariety Ω) (omegaLoopUrsiniTerms Ω) :=
  (isVarietyExtension_omegaLoopVariety Ω).satisfiesUrsiniTerms loopVariety_satisfiesUrsiniTerms

private theorem realize_sumInl_omegaLoopStructure {Ω : Language.{0, 0}} {Q : Type w} [Loop Q]
    [Ω.Structure Q] {α : Type*} (t : loopLang.Term α) (v : α → Q) :
    @Term.realize (omegaLoopLang Ω) Q (omegaLoopStructure Ω Q) α v
      ((LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω).onTerm t) =
      @Term.realize loopLang Q (loopStructureOfLoop Q) α v t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
      simp only [LHom.onTerm, Term.realize_func]
      change (loopStructureOfLoop Q).funMap f _ = (loopStructureOfLoop Q).funMap f _
      congr 1; funext i; exact ih i

/-- Any `Loop Q` equipped with an `Ω.Structure Q` models `omegaLoopVariety Ω`. -/
theorem models_omegaLoopVariety (Ω : Language.{0, 0}) (Q : Type w) [Loop Q] [Ω.Structure Q] :
    @Variety.Models (omegaLoopLang Ω) (omegaLoopVariety Ω) Q (omegaLoopStructure Ω Q) := by
  let _ : (omegaLoopLang Ω).Structure Q := omegaLoopStructure Ω Q
  rw [Variety.models_iff, omegaLoopVariety_def]
  rintro _ ⟨e, he, rfl⟩
  rw [mapFinEquation_def, satisfiesEquation_iff]
  intro v
  rw [realize_sumInl_omegaLoopStructure, realize_sumInl_omegaLoopStructure]
  let _ : loopLang.Structure Q := loopStructureOfLoop Q
  exact satisfiesEquation_iff.mp ((Variety.models_iff loopVariety Q).mp
    (models_loopVariety_of_loop Q) e he) v

/-- Multi-coordinate operator coset split term `(3.24)`:
`ω(y₁ x₁, …, yₖ xₖ) / ω(x₁, …, xₖ)` for an operator `ω : Ω.Functions k`. -/
@[expose] def omegaLoopOpTerm324 {Ω : Language.{0, 0}} {k : ℕ} (ω : Ω.Functions k) :
    (omegaLoopLang Ω).SplitTerm :=
  alphaFunMultiThetaSplitTerm (omegaLoopUrsiniTerms Ω) (Sum.inr ω) ⟨0, Nat.zero_lt_one⟩
@[simp, grind =] theorem omegaLoopOpTerm324_paramArity {Ω : Language.{0, 0}} {k : ℕ}
    (ω : Ω.Functions k) : (omegaLoopOpTerm324 ω).paramArity = k := rfl
@[simp, grind =] theorem omegaLoopOpTerm324_idealArity {Ω : Language.{0, 0}} {k : ℕ}
    (ω : Ω.Functions k) : (omegaLoopOpTerm324 ω).idealArity = k := Nat.mul_one k
@[simp] theorem eval_omegaLoopOpTerm324 {Ω : Language.{0, 0}} (Q : Type w) [Loop Q]
    [Ω.Structure Q] {k : ℕ} (ω : Ω.Functions k) (x : Fin k → Q) (y : Fin (k * 1) → Q) :
    @SplitTerm.eval (omegaLoopLang Ω) Q (omegaLoopStructure Ω Q)
      (omegaLoopOpTerm324 ω) x y =
      Quasigroup.rdiv
        (Structure.funMap (L := Ω) ω fun r ↦ y (r.cast (Nat.mul_one k).symm) * x r)
        (Structure.funMap (L := Ω) ω x) := by
  let _ : (omegaLoopLang Ω).Structure Q := omegaLoopStructure Ω Q
  refine (eval_alphaFunMultiThetaSplitTerm (omegaLoopUrsiniTerms Ω) (Sum.inr ω)
    ⟨0, Nat.zero_lt_one⟩ x y).trans ?_
  refine congrArg (fun fn ↦ Quasigroup.rdiv (Structure.funMap (L := Ω) ω fn)
    (Structure.funMap (L := Ω) ω x)) (funext fun r ↦ ?_)
  change y (finProdFinEquiv (r, ⟨0, Nat.zero_lt_one⟩)) * x r = _
  congr 2; ext; simp [finProdFinEquiv]
@[simp] theorem closedSet_omegaLoopOpTerm324_iff {Ω : Language.{0, 0}} (Q : Type w) [Loop Q]
    [Ω.Structure Q] {k : ℕ} (ω : Ω.Functions k) (H : Set Q) :
    @SplitTerm.ClosedSet (omegaLoopLang Ω) Q (omegaLoopStructure Ω Q)
      (omegaLoopOpTerm324 ω) H ↔
      ∀ (x y : Fin k → Q), (∀ r, y r ∈ H) →
        Quasigroup.rdiv (Structure.funMap (L := Ω) ω fun r ↦ y r * x r)
          (Structure.funMap (L := Ω) ω x) ∈ H := by
  let _ : (omegaLoopLang Ω).Structure Q := omegaLoopStructure Ω Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x y hy ↦ ?_, fun hop (x : Fin k → Q) (y : Fin (k * 1) → Q) hy ↦
    (eval_omegaLoopOpTerm324 Q ω x y).symm ▸
      hop x (fun r ↦ y (r.cast (Nat.mul_one k).symm)) fun r ↦ hy _⟩
  have h0 := (eval_omegaLoopOpTerm324 Q ω x (fun p : Fin (k * 1) ↦
    y (p.cast (Nat.mul_one k)))).symm ▸ hc x (fun p ↦ y (p.cast (Nat.mul_one k))) fun p ↦ hy _
  simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using h0

/-- Set of multi-coordinate operator coset split terms `(3.24)` over all `ω ∈ Ω`. -/
def omegaLoopOpTermSet324 (Ω : Language.{0, 0}) : Set (omegaLoopLang Ω).SplitTerm :=
  {t | ∃ (k : ℕ) (ω : Ω.Functions k), t = omegaLoopOpTerm324 ω}

theorem omegaLoopOpTermSet324_def (Ω : Language.{0, 0}) :
    omegaLoopOpTermSet324 Ω =
      {t | ∃ (k : ℕ) (ω : Ω.Functions k), t = omegaLoopOpTerm324 ω} := by rfl

theorem omegaLoopOpTermSet324_eq_extMultiThetaTerms (Ω : Language.{0, 0}) :
    omegaLoopOpTermSet324 Ω =
      extMultiThetaTerms (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω) loopUrsiniTerms := by
  ext t
  rw [omegaLoopOpTermSet324_def, mem_extMultiThetaTerms_iff]
  constructor
  · rintro ⟨k, ω, rfl⟩
    refine ⟨k, Sum.inr ω, ?_, ⟨0, Nat.zero_lt_one⟩, rfl⟩
    rintro ⟨f, hf⟩; cases hf
  · rintro ⟨k, f | ω, hf', ⟨i, hi⟩, rfl⟩
    · exact False.elim (hf' ⟨f, rfl⟩)
    · refine ⟨k, ω, ?_⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0; rfl

/-- Single-coordinate operator coset split term `(3.25)`:
`ω(x₁, …, y xⱼ, …, xₖ) / ω(x₁, …, xₖ)` for `ω : Ω.Functions k` and `j : Fin k`. -/
@[expose] def omegaLoopOpTerm325 {Ω : Language.{0, 0}} {k : ℕ} (ω : Ω.Functions k) (j : Fin k) :
    (omegaLoopLang Ω).SplitTerm :=
  alphaFunSingleThetaSplitTerm (omegaLoopUrsiniTerms Ω) (Sum.inr ω) ⟨0, Nat.zero_lt_one⟩ j
@[simp, grind =] theorem omegaLoopOpTerm325_paramArity {Ω : Language.{0, 0}} {k : ℕ}
    (ω : Ω.Functions k) (j : Fin k) : (omegaLoopOpTerm325 ω j).paramArity = k := rfl
@[simp, grind =] theorem omegaLoopOpTerm325_idealArity {Ω : Language.{0, 0}} {k : ℕ}
    (ω : Ω.Functions k) (j : Fin k) : (omegaLoopOpTerm325 ω j).idealArity = 1 := rfl
@[simp] theorem eval_omegaLoopOpTerm325 {Ω : Language.{0, 0}} (Q : Type w) [Loop Q]
    [Ω.Structure Q] {k : ℕ} (ω : Ω.Functions k) (j : Fin k) (x : Fin k → Q) (y : Fin 1 → Q) :
    @SplitTerm.eval (omegaLoopLang Ω) Q (omegaLoopStructure Ω Q)
      (omegaLoopOpTerm325 ω j) x y =
      Quasigroup.rdiv (Structure.funMap (L := Ω) ω (Function.update x j (y 0 * x j)))
        (Structure.funMap (L := Ω) ω x) := by
  let _ : (omegaLoopLang Ω).Structure Q := omegaLoopStructure Ω Q
  exact (eval_alphaFunSingleThetaSplitTerm (omegaLoopUrsiniTerms Ω) (Sum.inr ω)
    ⟨0, Nat.zero_lt_one⟩ j x y).trans rfl
@[simp] theorem closedSet_omegaLoopOpTerm325_iff {Ω : Language.{0, 0}} (Q : Type w) [Loop Q]
    [Ω.Structure Q] {k : ℕ} (ω : Ω.Functions k) (j : Fin k) (H : Set Q) :
    @SplitTerm.ClosedSet (omegaLoopLang Ω) Q (omegaLoopStructure Ω Q)
      (omegaLoopOpTerm325 ω j) H ↔
      ∀ (x : Fin k → Q) ⦃a : Q⦄, a ∈ H →
        Quasigroup.rdiv (Structure.funMap (L := Ω) ω (Function.update x j (a * x j)))
          (Structure.funMap (L := Ω) ω x) ∈ H := by
  let _ : (omegaLoopLang Ω).Structure Q := omegaLoopStructure Ω Q
  rw [SplitTerm.closedSet_iff]
  refine ⟨fun hc x a ha ↦ (eval_omegaLoopOpTerm325 Q ω j x ![a]) ▸
      hc x ![a] (fun r : Fin 1 ↦ by fin_cases r; exact ha),
    fun hop (x : Fin k → Q) (y : Fin 1 → Q) hy ↦
      (eval_omegaLoopOpTerm325 Q ω j x y).symm ▸ hop x (hy (0 : Fin 1))⟩

/-- Set of single-coordinate operator coset split terms `(3.25)` over all `ω ∈ Ω` and coordinates
`j`. -/
def omegaLoopOpTermSet325 (Ω : Language.{0, 0}) : Set (omegaLoopLang Ω).SplitTerm :=
  {t | ∃ (k : ℕ) (ω : Ω.Functions k) (j : Fin k), t = omegaLoopOpTerm325 ω j}

theorem omegaLoopOpTermSet325_def (Ω : Language.{0, 0}) :
    omegaLoopOpTermSet325 Ω =
      {t | ∃ (k : ℕ) (ω : Ω.Functions k) (j : Fin k), t = omegaLoopOpTerm325 ω j} := by rfl

theorem omegaLoopOpTermSet325_eq_extSingleThetaTerms (Ω : Language.{0, 0}) :
    omegaLoopOpTermSet325 Ω =
      extSingleThetaTerms (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω) loopUrsiniTerms := by
  ext t
  rw [omegaLoopOpTermSet325_def, mem_extSingleThetaTerms_iff]
  constructor
  · rintro ⟨k, ω, j, rfl⟩
    refine ⟨k, Sum.inr ω, ?_, ⟨0, Nat.zero_lt_one⟩, j, rfl⟩
    rintro ⟨f, hf⟩; cases hf
  · rintro ⟨k, f | ω, hf', ⟨i, hi⟩, j, rfl⟩
    · exact False.elim (hf' ⟨f, rfl⟩)
    · refine ⟨k, ω, j, ?_⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0; rfl

/-- Ideal-determining term set for `Ω-Loop` from Theorem 2.6 `(i)`: `(3.11)`–`(3.14)` together with
`(3.24)`. -/
def omegaLoopIdealTermSetI (Ω : Language.{0, 0}) : Set (omegaLoopLang Ω).SplitTerm :=
  (mapSplitTerm (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω) '' loopIdealTermSetI) ∪
    omegaLoopOpTermSet324 Ω

theorem omegaLoopIdealTermSetI_def (Ω : Language.{0, 0}) :
    omegaLoopIdealTermSetI Ω =
      ((mapSplitTerm (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω) '' loopIdealTermSetI) ∪
        omegaLoopOpTermSet324 Ω) := by rfl

/-- **Theorem 2.6 `(i)` for `Ω-Loop`** (`main.tex` lines 526–530): mapped loop terms
`(3.11)`–`(3.14)` together with multi-coordinate operator terms `(3.24)` determine `0`-ideals in
`omegaLoopVariety Ω`. -/
theorem determinesIdeals_omegaLoopIdealTermSetI (Ω : Language.{0, 0}) :
    Variety.DeterminesIdeals.{0, 0, w} (omegaLoopVariety Ω)
      (omegaLoopUrsiniTerms Ω).zero (omegaLoopIdealTermSetI Ω) := by
  rw [omegaLoopIdealTermSetI_def, omegaLoopOpTermSet324_eq_extMultiThetaTerms]
  exact determinesIdeals_extension_multiTheta (isVarietyExtension_omegaLoopVariety Ω)
    loopVariety_satisfiesUrsiniTerms determinesIdeals_loopIdealTermSetI

/-- Ideal-determining term set for `Ω-Loop` from repaired Theorem 2.6 `(iv)`: `(3.15')` and
`(3.16)`–`(3.22)` together with `(3.25)`. -/
def omegaLoopIdealTermSetIV (Ω : Language.{0, 0}) : Set (omegaLoopLang Ω).SplitTerm :=
  (mapSplitTerm (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω) '' loopIdealTermSetIV) ∪
    omegaLoopOpTermSet325 Ω

theorem omegaLoopIdealTermSetIV_def (Ω : Language.{0, 0}) :
    omegaLoopIdealTermSetIV Ω =
      ((mapSplitTerm (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω) '' loopIdealTermSetIV) ∪
        omegaLoopOpTermSet325 Ω) := by rfl

/-- **Repaired Theorem 2.6 `(iv)` for `Ω-Loop`** (`main.tex` lines 530–534): mapped repaired loop
terms `(3.15')`, `(3.16)`–`(3.22)` together with single-coordinate operator terms `(3.25)` determine
`0`-ideals in `omegaLoopVariety Ω`. -/
theorem determinesIdeals_omegaLoopIdealTermSetIV (Ω : Language.{0, 0}) :
    Variety.DeterminesIdeals.{0, 0, w} (omegaLoopVariety Ω)
      (omegaLoopUrsiniTerms Ω).zero (omegaLoopIdealTermSetIV Ω) := by
  rw [omegaLoopIdealTermSetIV_def, omegaLoopOpTermSet325_eq_extSingleThetaTerms]
  exact determinesIdeals_extension_singleTheta (isVarietyExtension_omegaLoopVariety Ω)
    loopVariety_satisfiesUrsiniTerms determinesIdeals_loopIdealTermSetIV

/-- Higgins's ideal-determining term set for `Ω-Loop`: Bruck's loop terms `(3.16)`–`(3.20)` and
`(3.23)` together with single-coordinate operator terms `(3.25)`. -/
def omegaLoopHigginsTermSet (Ω : Language.{0, 0}) : Set (omegaLoopLang Ω).SplitTerm :=
  (mapSplitTerm (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω) '' loopBruckTermSet) ∪
    omegaLoopOpTermSet325 Ω

theorem omegaLoopHigginsTermSet_def (Ω : Language.{0, 0}) :
    omegaLoopHigginsTermSet Ω =
      ((mapSplitTerm (LHom.sumInl : loopLang →ᴸ omegaLoopLang Ω) '' loopBruckTermSet) ∪
        omegaLoopOpTermSet325 Ω) := by rfl

/-- **Higgins's Theorem for `Ω-Loop`** (`main.tex` lines 534–535, citing Higgins 1956): mapped Bruck
terms `(3.16)`–`(3.20)`, `(3.23)` together with single-coordinate operator terms `(3.25)` determine
`0`-ideals in `omegaLoopVariety Ω`. -/
theorem determinesIdeals_omegaLoopHigginsTermSet (Ω : Language.{0, 0}) :
    Variety.DeterminesIdeals.{0, 0, w} (omegaLoopVariety Ω)
      (omegaLoopUrsiniTerms Ω).zero (omegaLoopHigginsTermSet Ω) := by
  rw [omegaLoopHigginsTermSet_def, omegaLoopOpTermSet325_eq_extSingleThetaTerms]
  exact determinesIdeals_extension_singleTheta (isVarietyExtension_omegaLoopVariety Ω)
    loopVariety_satisfiesUrsiniTerms determinesIdeals_loopBruckTermSet

end Papers.arxiv_2103_01561

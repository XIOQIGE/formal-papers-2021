module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori Zhitomirski, "On automorphisms of
   categories", arXiv:2102.03181 (v1), https://arxiv.org/abs/2102.03181. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Papers.arxiv_2102_03181.Decomposition

import Mathlib.Algebra.Module.Prod

/-!
# Automorphisms of Categories of Finitely Generated Free Left Modules

This module formalizes the second example in Grigori Zhitomirski's *On automorphisms of categories*
(`arXiv:2102.03181v1`, `\begin{examples*}` item 2, `main.tex:541–590`) on full subcategories of
finitely generated free left `R`-modules `Mod-R` containing a monogenic free module `A₀` and a free
module `M` of rank at least `2`.

## Main declarations

- `Papers.«arxiv-2102.03181».LeftModOp`, `Papers.«arxiv-2102.03181».leftModLang`,
  `Papers.«arxiv-2102.03181».LeftModAx`, `Papers.«arxiv-2102.03181».leftModVariety`:
  first-order language and equational variety of left `R`-modules.
- `Papers.«arxiv-2102.03181».lmZero`, `Papers.«arxiv-2102.03181».lmNeg`,
  `Papers.«arxiv-2102.03181».lmAdd`, `Papers.«arxiv-2102.03181».lmSmul`,
  `Papers.«arxiv-2102.03181».leftModObj`, `Papers.«arxiv-2102.03181».addCommGroupOfModel`,
  `Papers.«arxiv-2102.03181».moduleOfModel`,
  `Papers.«arxiv-2102.03181».leftModObj_ring_isFreeBasis`,
  `Papers.«arxiv-2102.03181».leftModObj_ring_isFinGenFree`,
  `Papers.«arxiv-2102.03181».homOfLinearMap`, `Papers.«arxiv-2102.03181».linearMapOfHom`,
  `Papers.«arxiv-2102.03181».projBasis`, `Papers.«arxiv-2102.03181».projBasisVal`: operations,
  model bridges, and basis coordinate projections between `Variety.ModelCat (leftModVariety R)` and
  Mathlib `Module R M`.
- `Papers.«arxiv-2102.03181».modules_mainFunc_properties`: description of `s_A^Φ` over an arbitrary
  unital ring `R` under the rank-`≥ 2` free module hypothesis (`Nontrivial R`, `r ≠ 0`,
  `s_A(a) = r • u`, additivity of `s_A`, semilinear-up-to-`r` action
  `s_A(k • a) = (r * α k) • u`, and the three multiplicative/additive equations modulo left
  multiplication by `r`).
- `Papers.«arxiv-2102.03181».modules_isDomain_semiInner`: domain case `[Ring R] [IsDomain R]` under
  the rank-`≥ 2` free module hypothesis, proving `Φ⁻¹(A₀) ≅ A₀`, `freeMainImageTerm hP hA₀ Φ = x₀`
  (`r = 1`), bijectivity of `s_A^Φ`, and the existence of a ring automorphism `α : R ≃+* R` such
  that every `s_A^Φ` is an additive `α`-semilinear bijection (`s_A(k • a) = α k • s_A a`).

## Source correspondence

- `main.tex` (`arXiv:2102.03181v1`, `\begin{examples*}` item 2,
  `main.tex:541–590`, including `\eqref{function1}`, `\eqref{function2}`, `\eqref{function3}`):
  `modules_mainFunc_properties`, `modules_isDomain_semiInner`.

## Formalization notes

- In `\begin{examples*}` item 2 (`main.tex:544–590`), line 544 assumes only that `C` is a full
  subcategory of `Mod-R` satisfying the standing conditions (`A₀ = R x₀ ∈ Ob C`), while line 546 of
  the proof invokes a rank-`2` free module `M = R x₁ ⊕ R x₂ ∈ Ob C`; see
  `Papers.«arxiv-2102.03181».ModuleExamples` and `README.md#formalization-notes` for the
  counterexample on `{ℤ}` over the integral domain `R = ℤ`.
-/

@[expose] public section

universe u v w

open CategoryTheory FirstOrder FirstOrder.Language

namespace Papers.arxiv_2102_03181

/-! ### Language and Variety of Left `R`-Modules -/

section LanguageAndVariety

/-- Function symbols for the first-order language of left `R`-modules: `0`, unary `-`, binary `+`,
and unary scalar multiplication `r • ·` for each `r : R`. -/
inductive LeftModOp (R : Type w) : ℕ → Type w
  | zero : LeftModOp R 0
  | neg : LeftModOp R 1
  | add : LeftModOp R 2
  | smul : R → LeftModOp R 1

/-- The algebraic first-order language of left `R`-modules. -/
def leftModLang (R : Type w) : Language.{w, 0} where
  Functions := LeftModOp R
  Relations := fun _ ↦ Empty

/-- `leftModLang R` has no relation symbols, hence is purely algebraic. -/
instance instIsAlgebraicLeftModLang (R : Type w) : (leftModLang R).IsAlgebraic :=
  fun _ ↦ Empty.instIsEmpty

/-- Zero constant in a `(leftModLang R)`-structure. -/
def lmZero (R : Type w) {M : Type u} [(leftModLang R).Structure M] : M :=
  @Structure.funMap (leftModLang R) M _ 0 LeftModOp.zero ![]

/-- Definitional equality for `lmZero`. -/
theorem lmZero_def (R : Type w) {M : Type u} [(leftModLang R).Structure M] :
    (lmZero R (M := M)) = @Structure.funMap (leftModLang R) M _ 0 LeftModOp.zero ![] := rfl

/-- Unary negation in a `(leftModLang R)`-structure. -/
def lmNeg (R : Type w) {M : Type u} [(leftModLang R).Structure M] (a : M) : M :=
  @Structure.funMap (leftModLang R) M _ 1 LeftModOp.neg ![a]

/-- Definitional equality for `lmNeg`. -/
theorem lmNeg_def (R : Type w) {M : Type u} [(leftModLang R).Structure M] (a : M) :
    lmNeg R a = @Structure.funMap (leftModLang R) M _ 1 LeftModOp.neg ![a] := rfl

/-- Binary addition in a `(leftModLang R)`-structure. -/
def lmAdd (R : Type w) {M : Type u} [(leftModLang R).Structure M] (a b : M) : M :=
  @Structure.funMap (leftModLang R) M _ 2 LeftModOp.add ![a, b]

/-- Definitional equality for `lmAdd`. -/
theorem lmAdd_def (R : Type w) {M : Type u} [(leftModLang R).Structure M] (a b : M) :
    lmAdd R a b = @Structure.funMap (leftModLang R) M _ 2 LeftModOp.add ![a, b] := rfl

/-- Left scalar action by `r : R` in a `(leftModLang R)`-structure. -/
def lmSmul {R : Type w} {M : Type u} [(leftModLang R).Structure M] (r : R) (a : M) : M :=
  @Structure.funMap (leftModLang R) M _ 1 (LeftModOp.smul r) ![a]

/-- Definitional equality for `lmSmul`. -/
theorem lmSmul_def {R : Type w} {M : Type u} [(leftModLang R).Structure M] (r : R) (a : M) :
    lmSmul r a = @Structure.funMap (leftModLang R) M _ 1 (LeftModOp.smul r) ![a] := rfl

/-- Syntactic zero term in `(leftModLang R).Term α`. -/
def lmTermZero (R : Type w) {α : Type*} : (leftModLang R).Term α :=
  Language.Constants.term LeftModOp.zero

/-- Syntactic negation term in `(leftModLang R).Term α`. -/
def lmTermNeg {R : Type w} {α : Type*} (t : (leftModLang R).Term α) : (leftModLang R).Term α :=
  Language.Functions.apply₁ (L := leftModLang R) LeftModOp.neg t

/-- Syntactic addition term in `(leftModLang R).Term α`. -/
def lmTermAdd {R : Type w} {α : Type*} (t₁ t₂ : (leftModLang R).Term α) :
    (leftModLang R).Term α :=
  Language.Functions.apply₂ (L := leftModLang R) LeftModOp.add t₁ t₂

/-- Syntactic scalar-multiplication term in `(leftModLang R).Term α`. -/
def lmTermSmul {R : Type w} {α : Type*} (r : R) (t : (leftModLang R).Term α) :
    (leftModLang R).Term α :=
  Language.Functions.apply₁ (L := leftModLang R) (LeftModOp.smul r) t

@[simp] theorem realize_lmTermZero {R : Type w} {M : Type u} [(leftModLang R).Structure M]
    {α : Type*} (v : α → M) : (lmTermZero R).realize v = lmZero R :=
  congrArg (@Structure.funMap (leftModLang R) M _ 0 LeftModOp.zero)
    (funext fun i ↦ i.elim0)

@[simp] theorem realize_lmTermNeg {R : Type w} {M : Type u} [(leftModLang R).Structure M]
    {α : Type*} (v : α → M) (t : (leftModLang R).Term α) :
    (lmTermNeg t).realize v = lmNeg R (t.realize v) :=
  congrArg (@Structure.funMap (leftModLang R) M _ 1 LeftModOp.neg)
    (funext fun i ↦ by fin_cases i; rfl)

@[simp] theorem realize_lmTermAdd {R : Type w} {M : Type u} [(leftModLang R).Structure M]
    {α : Type*} (v : α → M) (t₁ t₂ : (leftModLang R).Term α) :
    (lmTermAdd t₁ t₂).realize v = lmAdd R (t₁.realize v) (t₂.realize v) :=
  congrArg (@Structure.funMap (leftModLang R) M _ 2 LeftModOp.add)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp] theorem realize_lmTermSmul {R : Type w} {M : Type u} [(leftModLang R).Structure M]
    {α : Type*} (v : α → M) (r : R) (t : (leftModLang R).Term α) :
    (lmTermSmul r t).realize v = lmSmul r (t.realize v) :=
  congrArg (@Structure.funMap (leftModLang R) M _ 1 (LeftModOp.smul r))
    (funext fun i ↦ by fin_cases i; rfl)

/-- Every `(leftModLang R)`-homomorphism preserves `lmZero`. -/
@[simp] theorem map_lmZero {R : Type w} {M : Type u} {N : Type v}
    [(leftModLang R).Structure M] [(leftModLang R).Structure N]
    (φ : M →[leftModLang R] N) : φ (lmZero R) = lmZero R :=
  (φ.map_fun (LeftModOp.zero : (leftModLang R).Functions 0) ![]).trans
    (congrArg (@Structure.funMap (leftModLang R) N _ 0 LeftModOp.zero)
      (funext fun i ↦ i.elim0))

/-- Every `(leftModLang R)`-homomorphism preserves `lmNeg`. -/
@[simp] theorem map_lmNeg {R : Type w} {M : Type u} {N : Type v}
    [(leftModLang R).Structure M] [(leftModLang R).Structure N]
    (φ : M →[leftModLang R] N) (a : M) : φ (lmNeg R a) = lmNeg R (φ a) :=
  (φ.map_fun (LeftModOp.neg : (leftModLang R).Functions 1) ![a]).trans
    (congrArg (@Structure.funMap (leftModLang R) N _ 1 LeftModOp.neg)
      (funext fun i ↦ by fin_cases i; rfl))

/-- Every `(leftModLang R)`-homomorphism preserves `lmAdd`. -/
@[simp] theorem map_lmAdd {R : Type w} {M : Type u} {N : Type v}
    [(leftModLang R).Structure M] [(leftModLang R).Structure N]
    (φ : M →[leftModLang R] N) (a b : M) :
    φ (lmAdd R a b) = lmAdd R (φ a) (φ b) :=
  (φ.map_fun (LeftModOp.add : (leftModLang R).Functions 2) ![a, b]).trans
    (congrArg (@Structure.funMap (leftModLang R) N _ 2 LeftModOp.add)
      (funext fun i ↦ by fin_cases i <;> rfl))

/-- Every `(leftModLang R)`-homomorphism preserves `lmSmul`. -/
@[simp] theorem map_lmSmul {R : Type w} {M : Type u} {N : Type v}
    [(leftModLang R).Structure M] [(leftModLang R).Structure N]
    (φ : M →[leftModLang R] N) (r : R) (a : M) : φ (lmSmul r a) = lmSmul r (φ a) :=
  (φ.map_fun (LeftModOp.smul r : (leftModLang R).Functions 1) ![a]).trans
    (congrArg (@Structure.funMap (leftModLang R) N _ 1 (LeftModOp.smul r))
      (funext fun i ↦ by fin_cases i; rfl))

/-- Index type of equational axioms defining the variety of left `R`-modules. -/
inductive LeftModAx (R : Type w) : Type w
  | addAssoc : LeftModAx R
  | zeroAdd : LeftModAx R
  | addZero : LeftModAx R
  | negAdd : LeftModAx R
  | addComm : LeftModAx R
  | oneSmul : LeftModAx R
  | mulSmul : R → R → LeftModAx R
  | smulAdd : R → LeftModAx R
  | addSmul : R → R → LeftModAx R
  | zeroSmul : LeftModAx R
  | smulZero : R → LeftModAx R

/-- Equational axiom in `(leftModLang R).FinEquation` associated to each tag `LeftModAx R`. -/
def leftModAxEq (R : Type w) [Ring R] : LeftModAx R → (leftModLang R).FinEquation
  | .addAssoc => ⟨3, lmTermAdd (lmTermAdd (Term.var 0) (Term.var 1)) (Term.var 2),
      lmTermAdd (Term.var 0) (lmTermAdd (Term.var 1) (Term.var 2))⟩
  | .zeroAdd => ⟨1, lmTermAdd (lmTermZero R) (Term.var 0), Term.var 0⟩
  | .addZero => ⟨1, lmTermAdd (Term.var 0) (lmTermZero R), Term.var 0⟩
  | .negAdd => ⟨1, lmTermAdd (lmTermNeg (Term.var 0)) (Term.var 0), lmTermZero R⟩
  | .addComm => ⟨2, lmTermAdd (Term.var 0) (Term.var 1), lmTermAdd (Term.var 1) (Term.var 0)⟩
  | .oneSmul => ⟨1, lmTermSmul (1 : R) (Term.var 0), Term.var 0⟩
  | .mulSmul r s => ⟨1, lmTermSmul (r * s) (Term.var 0),
      lmTermSmul r (lmTermSmul s (Term.var 0))⟩
  | .smulAdd r => ⟨2, lmTermSmul r (lmTermAdd (Term.var 0) (Term.var 1)),
      lmTermAdd (lmTermSmul r (Term.var 0)) (lmTermSmul r (Term.var 1))⟩
  | .addSmul r s => ⟨1, lmTermSmul (r + s) (Term.var 0),
      lmTermAdd (lmTermSmul r (Term.var 0)) (lmTermSmul s (Term.var 0))⟩
  | .zeroSmul => ⟨1, lmTermSmul (0 : R) (Term.var 0), lmTermZero R⟩
  | .smulZero r => ⟨1, lmTermSmul r (lmTermZero R), lmTermZero R⟩

/-- Equational variety of left `R`-modules over `leftModLang R`. -/
def leftModVariety (R : Type w) [Ring R] : (leftModLang R).Variety :=
  ⟨Set.range (leftModAxEq R)⟩

/-- Definitional equality for `leftModVariety`. -/
theorem leftModVariety_def (R : Type w) [Ring R] :
    leftModVariety R = ⟨Set.range (leftModAxEq R)⟩ := rfl

/-- Construct a `(leftModLang R).Structure` from a Mathlib `[Module R M]`. -/
@[instance_reducible] def leftModStructureOfModule (R : Type w) (M : Type u)
    [Ring R] [AddCommGroup M] [Module R M] : (leftModLang R).Structure M where
  funMap {n} f x := match n, f with
    | 0, .zero => (0 : M)
    | 1, .neg => -(x 0)
    | 2, .add => x 0 + x 1
    | 1, .smul r => r • x 0
  RelMap {_} r _ := Empty.elim r

@[simp] theorem lmZero_leftModStructureOfModule (R : Type w) (M : Type u)
    [Ring R] [AddCommGroup M] [Module R M] :
    @lmZero R M (leftModStructureOfModule R M) = (0 : M) := rfl

@[simp] theorem lmNeg_leftModStructureOfModule (R : Type w) (M : Type u)
    [Ring R] [AddCommGroup M] [Module R M] (a : M) :
    @lmNeg R M (leftModStructureOfModule R M) a = -a := rfl

@[simp] theorem lmAdd_leftModStructureOfModule (R : Type w) (M : Type u)
    [Ring R] [AddCommGroup M] [Module R M] (a b : M) :
    @lmAdd R M (leftModStructureOfModule R M) a b = a + b := rfl

@[simp] theorem lmSmul_leftModStructureOfModule (R : Type w) (M : Type u)
    [Ring R] [AddCommGroup M] [Module R M] (r : R) (a : M) :
    @lmSmul R M (leftModStructureOfModule R M) r a = r • a := rfl

/-- Every Mathlib left `R`-module satisfies `(leftModVariety R).Models M`. -/
theorem models_leftModVariety (R : Type w) (M : Type u)
    [Ring R] [AddCommGroup M] [Module R M] :
    @Variety.Models (leftModLang R) (leftModVariety R) M (leftModStructureOfModule R M) := by
  let _ := leftModStructureOfModule R M
  intro e he
  change e ∈ Set.range (leftModAxEq R) at he
  rcases he with ⟨ax, rfl⟩
  cases ax with
  | addAssoc =>
    dsimp only [leftModAxEq]; rw [satisfiesEquation_iff]; intro v; simp [add_assoc]
  | zeroAdd =>
    dsimp only [leftModAxEq]; rw [satisfiesEquation_iff]; intro v; simp [zero_add]
  | addZero =>
    dsimp only [leftModAxEq]; rw [satisfiesEquation_iff]; intro v; simp [add_zero]
  | negAdd =>
    dsimp only [leftModAxEq]; rw [satisfiesEquation_iff]; intro v; simp [neg_add_cancel]
  | addComm =>
    dsimp only [leftModAxEq]; rw [satisfiesEquation_iff]; intro v; simp [add_comm]
  | oneSmul =>
    dsimp only [leftModAxEq]; rw [satisfiesEquation_iff]; intro v; simp [one_smul]
  | mulSmul r s =>
    dsimp only [leftModAxEq]; rw [satisfiesEquation_iff]; intro v; simp [mul_smul]
  | smulAdd r =>
    dsimp only [leftModAxEq]; rw [satisfiesEquation_iff]; intro v; simp [smul_add]
  | addSmul r s =>
    dsimp only [leftModAxEq]; rw [satisfiesEquation_iff]; intro v; simp [add_smul]
  | zeroSmul =>
    dsimp only [leftModAxEq]; rw [satisfiesEquation_iff]; intro v; simp [zero_smul]
  | smulZero r =>
    dsimp only [leftModAxEq]; rw [satisfiesEquation_iff]; intro v; simp [smul_zero]

/-- Bundle a left `R`-module `M` into `Variety.ModelCat (leftModVariety R)`. -/
def leftModObj (R : Type w) (M : Type u) [Ring R] [AddCommGroup M] [Module R M] :
    Variety.ModelCat.{w, 0, u} (leftModVariety R) :=
  @Variety.ModelCat.of (leftModLang R) (leftModVariety R) M (leftModStructureOfModule R M)
    (models_leftModVariety R M)

/-- Carrier of `leftModObj R M`. -/
theorem coe_leftModObj (R : Type w) (M : Type u) [Ring R] [AddCommGroup M] [Module R M] :
    (leftModObj R M : Type u) = M := rfl

@[simp] theorem lmZero_leftModObj (R : Type w) (M : Type u)
    [Ring R] [AddCommGroup M] [Module R M] :
    lmZero R (M := leftModObj R M) = (0 : M) := rfl

@[simp] theorem lmNeg_leftModObj (R : Type w) (M : Type u)
    [Ring R] [AddCommGroup M] [Module R M] (a : M) :
    lmNeg R (M := leftModObj R M) a = -a := rfl

@[simp] theorem lmAdd_leftModObj (R : Type w) (M : Type u)
    [Ring R] [AddCommGroup M] [Module R M] (a b : M) :
    lmAdd R (M := leftModObj R M) a b = a + b := rfl

@[simp] theorem lmSmul_leftModObj (R : Type w) (M : Type u)
    [Ring R] [AddCommGroup M] [Module R M] (r : R) (a : M) :
    lmSmul r (M := leftModObj R M) a = r • a := rfl

private theorem holds_ax {R : Type w} [Ring R] {M : Type u} [(leftModLang R).Structure M]
    (hM : (leftModVariety R).Models M) (ax : LeftModAx R) :
    ∀ v : Fin (leftModAxEq R ax).1 → M,
      (leftModAxEq R ax).2.1.realize v = (leftModAxEq R ax).2.2.realize v :=
  satisfiesEquation_iff.mp (hM (leftModAxEq R ax) ⟨ax, rfl⟩)

/-- Extract an `AddCommGroup` instance on any model of `leftModVariety R`. -/
@[instance_reducible] def addCommGroupOfModel (R : Type w) [Ring R] (M : Type u)
    [(leftModLang R).Structure M] (hM : (leftModVariety R).Models M) : AddCommGroup M where
  zero := lmZero R
  neg := lmNeg R
  add := lmAdd R
  add_assoc a b c := by
    have h := holds_ax hM .addAssoc ![a, b, c]
    change lmAdd R (lmAdd R a b) c = lmAdd R a (lmAdd R b c)
    simpa [leftModAxEq] using h
  zero_add a := by
    have h := holds_ax hM .zeroAdd ![a]
    change lmAdd R (lmZero R) a = a
    simpa [leftModAxEq] using h
  add_zero a := by
    have h := holds_ax hM .addZero ![a]
    change lmAdd R a (lmZero R) = a
    simpa [leftModAxEq] using h
  neg_add_cancel a := by
    have h := holds_ax hM .negAdd ![a]
    change lmAdd R (lmNeg R a) a = lmZero R
    simpa [leftModAxEq] using h
  add_comm a b := by
    have h := holds_ax hM .addComm ![a, b]
    change lmAdd R a b = lmAdd R b a
    simpa [leftModAxEq] using h
  nsmul := @nsmulRec M ⟨lmZero R⟩ ⟨lmAdd R⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec M ⟨lmZero R⟩ ⟨lmAdd R⟩ ⟨lmNeg R⟩ (@nsmulRec M ⟨lmZero R⟩ ⟨lmAdd R⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

/-- Extract a `Module R M` instance on any model of `leftModVariety R`. -/
@[instance_reducible] def moduleOfModel (R : Type w) [Ring R] (M : Type u)
    [(leftModLang R).Structure M] (hM : (leftModVariety R).Models M) :
    @Module R M _ (addCommGroupOfModel R M hM).toAddCommMonoid :=
  let _ : AddCommGroup M := addCommGroupOfModel R M hM
  { smul := lmSmul
    one_smul a := by
      have h := holds_ax hM .oneSmul ![a]
      change lmSmul (1 : R) a = a
      simpa [leftModAxEq] using h
    mul_smul r s a := by
      have h := holds_ax hM (.mulSmul r s) ![a]
      change lmSmul (r * s) a = lmSmul r (lmSmul s a)
      simpa [leftModAxEq] using h
    smul_zero r := by
      have h := holds_ax hM (.smulZero r) ![lmZero R]
      change lmSmul r (lmZero R) = lmZero R
      simpa [leftModAxEq] using h
    smul_add r a b := by
      have h := holds_ax hM (.smulAdd r) ![a, b]
      change lmSmul r (lmAdd R a b) = lmAdd R (lmSmul r a) (lmSmul r b)
      simpa [leftModAxEq] using h
    add_smul r s a := by
      have h := holds_ax hM (.addSmul r s) ![a]
      change lmSmul (r + s) a = lmAdd R (lmSmul r a) (lmSmul s a)
      simpa [leftModAxEq] using h
    zero_smul a := by
      have h := holds_ax hM .zeroSmul ![a]
      change lmSmul (0 : R) a = lmZero R
      simpa [leftModAxEq] using h }

private theorem zero_ofModel_eq_lmZero {R : Type w} [Ring R] {M : Type u}
    [(leftModLang R).Structure M] (hM : (leftModVariety R).Models M) :
    (@Zero.zero M (addCommGroupOfModel R M hM).toZero) = lmZero R := rfl

private theorem neg_ofModel_eq_lmNeg {R : Type w} [Ring R] {M : Type u}
    [(leftModLang R).Structure M] (hM : (leftModVariety R).Models M) (a : M) :
    (@Neg.neg M (addCommGroupOfModel R M hM).toNeg a) = lmNeg R a := rfl

private theorem add_ofModel_eq_lmAdd {R : Type w} [Ring R] {M : Type u}
    [(leftModLang R).Structure M] (hM : (leftModVariety R).Models M) (a b : M) :
    (@HAdd.hAdd M M M (@instHAdd M (addCommGroupOfModel R M hM).toAdd) a b) = lmAdd R a b := rfl

private theorem smul_ofModel_eq_lmSmul {R : Type w} [Ring R] {M : Type u}
    [(leftModLang R).Structure M] (hM : (leftModVariety R).Models M) (r : R) (a : M) :
    (@HSMul.hSMul R M M (@instHSMul R M (moduleOfModel R M hM).toSMul) r a) = lmSmul r a := rfl

/-- Direct associativity of `lmAdd` on any `A : Variety.ModelCat (leftModVariety R)`. -/
theorem lmAdd_assoc {R : Type w} [Ring R] (A : Variety.ModelCat.{w, 0, u} (leftModVariety R))
    (a b c : A) : lmAdd R (lmAdd R a b) c = lmAdd R a (lmAdd R b c) :=
  (addCommGroupOfModel R A A.models_variety).add_assoc a b c

/-- Direct left identity `lmZero` for `lmAdd`. -/
@[simp] theorem lmZero_add {R : Type w} [Ring R]
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) (a : A) :
    lmAdd R (lmZero R) a = a :=
  (addCommGroupOfModel R A A.models_variety).zero_add a

/-- Direct right identity `lmZero` for `lmAdd`. -/
@[simp] theorem lmAdd_zero {R : Type w} [Ring R]
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) (a : A) :
    lmAdd R a (lmZero R) = a :=
  (addCommGroupOfModel R A A.models_variety).add_zero a

/-- Direct left inverse for `lmNeg` and `lmAdd`. -/
@[simp] theorem lmNeg_add {R : Type w} [Ring R]
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) (a : A) :
    lmAdd R (lmNeg R a) a = lmZero R :=
  (addCommGroupOfModel R A A.models_variety).neg_add_cancel a

/-- Direct commutativity of `lmAdd`. -/
theorem lmAdd_comm {R : Type w} [Ring R] (A : Variety.ModelCat.{w, 0, u} (leftModVariety R))
    (a b : A) : lmAdd R a b = lmAdd R b a :=
  (addCommGroupOfModel R A A.models_variety).add_comm a b

/-- Direct right inverse for `lmNeg` and `lmAdd`. -/
@[simp] theorem lmAdd_neg {R : Type w} [Ring R]
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) (a : A) :
    lmAdd R a (lmNeg R a) = lmZero R := by
  rw [lmAdd_comm, lmNeg_add]

/-- Direct `1 • a = a` in any model of `leftModVariety R`. -/
@[simp] theorem lmOne_smul {R : Type w} [Ring R]
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) (a : A) :
    lmSmul (1 : R) a = a :=
  (moduleOfModel R A A.models_variety).one_smul a

/-- Direct `(r * s) • a = r • (s • a)` in any model of `leftModVariety R`. -/
theorem lmMul_smul {R : Type w} [Ring R]
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) (r s : R) (a : A) :
    lmSmul (r * s) a = lmSmul r (lmSmul s a) :=
  (moduleOfModel R A A.models_variety).mul_smul r s a

/-- Direct distributivity `r • (a + b) = r • a + r • b`. -/
theorem lmSmul_add {R : Type w} [Ring R]
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) (r : R) (a b : A) :
    lmSmul r (lmAdd R a b) = lmAdd R (lmSmul r a) (lmSmul r b) :=
  (moduleOfModel R A A.models_variety).smul_add r a b

/-- Direct distributivity `(r + s) • a = r • a + s • a`. -/
theorem lmAdd_smul {R : Type w} [Ring R]
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) (r s : R) (a : A) :
    lmSmul (r + s) a = lmAdd R (lmSmul r a) (lmSmul s a) :=
  (moduleOfModel R A A.models_variety).add_smul r s a

/-- Direct `0 • a = 0` in any model of `leftModVariety R`. -/
@[simp] theorem lmZero_smul {R : Type w} [Ring R]
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) (a : A) :
    lmSmul (0 : R) a = lmZero R :=
  (moduleOfModel R A A.models_variety).zero_smul a

/-- Direct `r • 0 = 0` in any model of `leftModVariety R`. -/
@[simp] theorem lmSmul_zero {R : Type w} [Ring R]
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) (r : R) :
    lmSmul r (lmZero R (M := A)) = lmZero R :=
  (moduleOfModel R A A.models_variety).smul_zero r

/-- Direct `(-r) • a = - (r • a)` in any model of `leftModVariety R`. -/
@[simp] theorem lmNeg_smul {R : Type w} [Ring R]
    (A : Variety.ModelCat.{w, 0, u} (leftModVariety R)) (r : R) (a : A) :
    lmSmul (-r) a = lmNeg R (lmSmul r a) := by
  let _ : AddCommGroup A := addCommGroupOfModel R A A.models_variety
  let _ : Module R A := moduleOfModel R A A.models_variety
  rw [← smul_ofModel_eq_lmSmul A.models_variety, ← smul_ofModel_eq_lmSmul A.models_variety,
    ← neg_ofModel_eq_lmNeg A.models_variety]
  exact neg_smul r a

/-- Construct a morphism in `Variety.ModelCat (leftModVariety R)` from a map preserving
`lmAdd` and `lmSmul` (zero and negation preservation are deduced automatically). -/
def homOfLmMap {R : Type w} [Ring R] {A B : Variety.ModelCat.{w, 0, u} (leftModVariety R)}
    (f : A → B)
    (hadd : ∀ a b : A, f (lmAdd R a b) = lmAdd R (f a) (f b))
    (hsmul : ∀ (r : R) (a : A), f (lmSmul r a) = lmSmul r (f a)) : A ⟶ B :=
  have h0 : f (lmZero R) = lmZero R := by
    let _ : AddCommGroup B := addCommGroupOfModel R B B.models_variety
    have h := hadd (lmZero R) (lmZero R)
    rw [lmZero_add, ← add_ofModel_eq_lmAdd B.models_variety] at h
    have h' : f (lmZero R) + f (lmZero R) = f (lmZero R) + 0 :=
      h.symm.trans (add_zero (f (lmZero R))).symm
    exact (add_left_cancel h').trans (zero_ofModel_eq_lmZero B.models_variety)
  have hneg : ∀ a : A, f (lmNeg R a) = lmNeg R (f a) := fun a ↦ by
    let _ : AddCommGroup B := addCommGroupOfModel R B B.models_variety
    have h := hadd (lmNeg R a) a
    rw [lmNeg_add, h0, ← add_ofModel_eq_lmAdd B.models_variety,
      ← zero_ofModel_eq_lmZero B.models_variety] at h
    rw [← neg_ofModel_eq_lmNeg B.models_variety]
    exact eq_neg_of_add_eq_zero_left h.symm
  Quasivariety.ModelCat.ofHom
    ⟨f, fun {_} op x ↦ by
      cases op with
      | zero =>
        have hx : x = ![] := funext fun i ↦ i.elim0
        rw [hx]
        exact h0.trans (congrArg (@Structure.funMap (leftModLang R) B _ 0 LeftModOp.zero)
          (funext fun i ↦ i.elim0))
      | neg =>
        have hx : x = ![x 0] := funext fun i ↦ by fin_cases i; rfl
        have hfx : f ∘ ![x 0] = ![f (x 0)] := funext fun i ↦ by fin_cases i; rfl
        rw [hx]
        change f (lmNeg R (x 0)) =
          @Structure.funMap (leftModLang R) B _ 1 LeftModOp.neg (f ∘ ![x 0])
        rw [hfx]
        exact hneg (x 0)
      | add =>
        have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
        have hfx : f ∘ ![x 0, x 1] = ![f (x 0), f (x 1)] := funext fun i ↦ by fin_cases i <;> rfl
        rw [hx]
        change f (lmAdd R (x 0) (x 1)) =
          @Structure.funMap (leftModLang R) B _ 2 LeftModOp.add (f ∘ ![x 0, x 1])
        rw [hfx]
        exact hadd (x 0) (x 1)
      | smul r =>
        have hx : x = ![x 0] := funext fun i ↦ by fin_cases i; rfl
        have hfx : f ∘ ![x 0] = ![f (x 0)] := funext fun i ↦ by fin_cases i; rfl
        rw [hx]
        change f (lmSmul r (x 0)) =
          @Structure.funMap (leftModLang R) B _ 1 (LeftModOp.smul r) (f ∘ ![x 0])
        rw [hfx]
        exact hsmul r (x 0), fun {_} r _ _ ↦ Empty.elim r⟩

@[simp] theorem homOfLmMap_apply {R : Type w} [Ring R]
    {A B : Variety.ModelCat.{w, 0, u} (leftModVariety R)} (f : A → B)
    (hadd : ∀ a b : A, f (lmAdd R a b) = lmAdd R (f a) (f b))
    (hsmul : ∀ (r : R) (a : A), f (lmSmul r a) = lmSmul r (f a)) (a : A) :
    (homOfLmMap f hadd hsmul).hom a = f a := rfl

/-- Convert an `R`-linear map `M →ₗ[R] N` to a morphism `leftModObj R M ⟶ leftModObj R N`. -/
def homOfLinearMap {R : Type w} {M N : Type u} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) :
    leftModObj R M ⟶ leftModObj R N :=
  homOfLmMap f (fun a b ↦ f.map_add a b) (fun r a ↦ f.map_smul r a)

@[simp] theorem homOfLinearMap_apply {R : Type w} {M N : Type u}
    [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (a : M) : (homOfLinearMap f).hom a = f a := rfl

/-- Extract an `R`-linear map `M →ₗ[R] N` from a morphism `leftModObj R M ⟶ leftModObj R N`. -/
def linearMapOfHom {R : Type w} {M N : Type u} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (φ : leftModObj R M ⟶ leftModObj R N) :
    M →ₗ[R] N where
  toFun := φ.hom
  map_add' := map_lmAdd φ.hom
  map_smul' := map_lmSmul φ.hom

@[simp] theorem linearMapOfHom_apply {R : Type w} {M N : Type u}
    [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (φ : leftModObj R M ⟶ leftModObj R N) (a : M) : linearMapOfHom φ a = φ.hom a := rfl

/-- `{1}` is a free basis of `leftModObj R R`. -/
theorem leftModObj_ring_isFreeBasis (R : Type w) [Ring R] :
    IsFreeBasis (leftModVariety R) (leftModObj R R) {((1 : R) : leftModObj R R)} := by
  intro B f
  let oneR : leftModObj R R := (1 : R)
  let b : B := f ⟨oneR, Set.mem_singleton oneR⟩
  let φ : leftModObj R R ⟶ B := homOfLmMap (fun r : leftModObj R R ↦ lmSmul (R := R) r b)
    (fun r s ↦ lmAdd_smul B r s b) (fun k r ↦ lmMul_smul B k r b)
  refine ⟨φ, fun x ↦ ?_, fun ψ hψ ↦ Quasivariety.ModelCat.hom_ext fun r ↦ ?_⟩
  · rcases x with ⟨x, hx⟩
    cases Set.mem_singleton_iff.mp hx
    exact lmOne_smul B b
  · have h1 : ψ.hom oneR = b := hψ ⟨oneR, Set.mem_singleton oneR⟩
    let r' : R := r
    have hr : r = lmSmul (R := R) (M := leftModObj R R) r' oneR := (mul_one r').symm
    calc ψ.hom r = ψ.hom (lmSmul (R := R) (M := leftModObj R R) r' oneR) := congrArg ψ.hom hr
      _ = lmSmul (R := R) r' (ψ.hom oneR) := map_lmSmul ψ.hom r' oneR
      _ = lmSmul (R := R) r' b := by rw [h1]

/-- `leftModObj R R` belongs to `Θ⁰(leftModVariety R)` for every unital ring `R`. -/
theorem leftModObj_ring_isFinGenFree (R : Type w) [Ring R] :
    IsFinGenFree (leftModVariety R) (leftModObj R R) :=
  ⟨{((1 : R) : leftModObj R R)}, Set.finite_singleton _, Set.singleton_nonempty _,
    leftModObj_ring_isFreeBasis R⟩

end LanguageAndVariety

/-! ### Basis Projections and Module Algebra Helpers -/

section BasisHelpers

/-- Dual coordinate projection `A ⟶ leftModObj R R` onto a basis element `x` (sending `x ↦ 1`
and all other elements of `X` to `0`). -/
noncomputable def projBasis {R : Type w} [Ring R]
    {A : Variety.ModelCat.{w, 0, w} (leftModVariety R)} {X : Set A}
    (hX : IsFreeBasis (leftModVariety R) A X) (x : A) :
    A ⟶ leftModObj R R := by
  classical
  exact hX.extend (B := leftModObj R R) fun z ↦
    if z.1 = x then ((1 : R) : leftModObj R R) else ((0 : R) : leftModObj R R)

/-- Scalar value in `R` extracted by the dual coordinate projection `projBasis hX x`. -/
noncomputable def projBasisVal {R : Type w} [Ring R]
    {A : Variety.ModelCat.{w, 0, w} (leftModVariety R)} {X : Set A}
    (hX : IsFreeBasis (leftModVariety R) A X) (x : A) (a : A) : R :=
  (projBasis hX x).hom a

/-- Evaluating `projBasisVal hX x` at `x ∈ X` returns `1`. -/
@[simp] theorem projBasisVal_self {R : Type w} [Ring R]
    {A : Variety.ModelCat.{w, 0, w} (leftModVariety R)} {X : Set A}
    (hX : IsFreeBasis (leftModVariety R) A X) {x : A} (hx : x ∈ X) :
    projBasisVal hX x x = 1 := by
  classical
  change (hX.extend (B := leftModObj R R) fun z ↦
    if z.1 = x then ((1 : R) : leftModObj R R) else ((0 : R) : leftModObj R R)).hom x = (1 : R)
  rw [hX.extend_mem _ hx]
  simp only [↓reduceIte]
  rfl

/-- Evaluating `projBasisVal hX x` at `y ∈ X` with `y ≠ x` returns `0`. -/
theorem projBasisVal_ne {R : Type w} [Ring R]
    {A : Variety.ModelCat.{w, 0, w} (leftModVariety R)} {X : Set A}
    (hX : IsFreeBasis (leftModVariety R) A X) {x y : A} (hy : y ∈ X) (hyx : y ≠ x) :
    projBasisVal hX x y = 0 := by
  classical
  change (hX.extend (B := leftModObj R R) fun z ↦
    if z.1 = x then ((1 : R) : leftModObj R R) else ((0 : R) : leftModObj R R)).hom y = (0 : R)
  rw [hX.extend_mem _ hy]
  simp only [hyx, ↓reduceIte]
  rfl

@[simp] theorem projBasisVal_zero {R : Type w} [Ring R]
    {A : Variety.ModelCat.{w, 0, w} (leftModVariety R)} {X : Set A}
    (hX : IsFreeBasis (leftModVariety R) A X) (x : A) :
    projBasisVal hX x (lmZero R) = 0 :=
  map_lmZero (projBasis hX x).hom

@[simp] theorem projBasisVal_add {R : Type w} [Ring R]
    {A : Variety.ModelCat.{w, 0, w} (leftModVariety R)} {X : Set A}
    (hX : IsFreeBasis (leftModVariety R) A X) (x a b : A) :
    projBasisVal hX x (lmAdd R a b) = projBasisVal hX x a + projBasisVal hX x b :=
  map_lmAdd (projBasis hX x).hom a b

@[simp] theorem projBasisVal_smul {R : Type w} [Ring R]
    {A : Variety.ModelCat.{w, 0, w} (leftModVariety R)} {X : Set A}
    (hX : IsFreeBasis (leftModVariety R) A X) (x : A) (r : R) (a : A) :
    projBasisVal hX x (lmSmul r a) = r * projBasisVal hX x a :=
  map_lmSmul (projBasis hX x).hom r a

/-- Evaluating `projBasisVal hX x` at `r • x` (`x ∈ X`) returns `r`. -/
theorem projBasisVal_smul_self {R : Type w} [Ring R]
    {A : Variety.ModelCat.{w, 0, w} (leftModVariety R)} {X : Set A}
    (hX : IsFreeBasis (leftModVariety R) A X) {x : A} (hx : x ∈ X) (r : R) :
    projBasisVal hX x (lmSmul r x) = r := by
  rw [projBasisVal_smul, projBasisVal_self hX hx, mul_one]

/-- Left scalar multiples of a free basis element `x ∈ X` determine the scalar uniquely. -/
theorem eq_of_smul_eq_of_mem_basis {R : Type w} [Ring R]
    {A : Variety.ModelCat.{w, 0, w} (leftModVariety R)} {X : Set A}
    (hX : IsFreeBasis (leftModVariety R) A X) {x : A} (hx : x ∈ X) {r₁ r₂ : R}
    (h : lmSmul r₁ x = lmSmul r₂ x) : r₁ = r₂ := by
  have hp := congrArg (projBasisVal hX x) h
  rwa [projBasisVal_smul_self hX hx, projBasisVal_smul_self hX hx] at hp

private theorem nontrivial_of_ne {R : Type w} [Ring R]
    {A : Variety.ModelCat.{w, 0, u} (leftModVariety R)} {y₁ y₂ : A} (hne : y₁ ≠ y₂) :
    Nontrivial R := by
  refine ⟨⟨1, 0, fun h10 ↦ hne ?_⟩⟩
  calc y₁ = lmSmul (1 : R) y₁ := (lmOne_smul A y₁).symm
    _ = lmSmul (0 : R) y₁ := by rw [h10]
    _ = lmZero R := lmZero_smul A y₁
    _ = lmSmul (0 : R) y₂ := (lmZero_smul A y₂).symm
    _ = lmSmul (1 : R) y₂ := by rw [← h10]
    _ = y₂ := lmOne_smul A y₂

private theorem exists_iso_singleton_basis_mod {R : Type w} [Ring R]
    {A B : Variety.ModelCat.{w, 0, w} (leftModVariety R)}
    {X : Set A} (hX : IsFreeBasis (leftModVariety R) A X) (x : A) (hXeq : X = {x})
    {Y : Set B} (hY : IsFreeBasis (leftModVariety R) B Y) (y : B) (hYeq : Y = {y}) :
    Nonempty (A ≅ B) := by
  subst hXeq
  subst hYeq
  refine ⟨⟨hX.extend (fun _ ↦ y), hY.extend (fun _ ↦ x), hX.hom_ext fun z hz ↦ ?_,
    hY.hom_ext fun z hz ↦ ?_⟩⟩
  · cases Set.mem_singleton_iff.mp hz
    change (hY.extend (fun _ ↦ x)).hom ((hX.extend (fun _ ↦ y)).hom x) = x
    rw [hX.extend_mem (fun _ ↦ y) (Set.mem_singleton x),
      hY.extend_mem (fun _ ↦ x) (Set.mem_singleton y)]
  · cases Set.mem_singleton_iff.mp hz
    change (hX.extend (fun _ ↦ y)).hom ((hY.extend (fun _ ↦ x)).hom y) = y
    rw [hY.extend_mem (fun _ ↦ x) (Set.mem_singleton y),
      hX.extend_mem (fun _ ↦ y) (Set.mem_singleton x)]

private theorem left_inv_of_mul_eq_one_isDomain {R : Type*} [Ring R] [IsDomain R]
    {r r' : R} (h : r * r' = 1) : r' * r = 1 := by
  have hr' : r' ≠ 0 := fun h0 ↦ by simp [h0] at h
  have hmul : (r' * r - 1) * r' = 0 := by
    rw [sub_mul, mul_assoc, h, mul_one, one_mul, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hr')

end BasisHelpers

/-! ### Automorphisms of Categories of Free Left `R`-Modules -/

section FreeModules

variable {R : Type w} [Ring R]
variable {P : ObjectProperty (Variety.ModelCat.{w, 0, w} (leftModVariety R))}
variable (hP : ∀ A : Variety.ModelCat.{w, 0, w} (leftModVariety R),
  P A → IsFinGenFree (leftModVariety R) A)
variable {A₀ : P.FullSubcategory}

private theorem eq_smul_base_of_monogenic {x₀ : A₀.obj}
    (hA₀ : IsFreeBasis (leftModVariety R) A₀.obj {x₀}) (a : A₀.obj) :
    lmSmul (projBasisVal hA₀ x₀ a) x₀ = a := by
  let e : leftModObj R R ⟶ A₀.obj :=
    homOfLmMap (fun k : leftModObj R R ↦ lmSmul (R := R) k x₀)
      (fun k₁ k₂ ↦ lmAdd_smul A₀.obj k₁ k₂ x₀) (fun k₁ k₂ ↦ lmMul_smul A₀.obj k₁ k₂ x₀)
  have hcomp : projBasis hA₀ x₀ ≫ e = 𝟙 A₀.obj := hA₀.hom_ext fun z hz ↦ by
    cases Set.mem_singleton_iff.mp hz
    change lmSmul (projBasisVal hA₀ x₀ x₀) x₀ = x₀
    rw [projBasisVal_self hA₀ (Set.mem_singleton x₀), lmOne_smul]
  exact Quasivariety.ModelCat.congr_hom hcomp a

private theorem lmZero_starAlg_eq {x₀ : A₀.obj}
    (hA₀ : IsFreeBasis (leftModVariety R) A₀.obj {x₀})
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) (D : P.FullSubcategory) :
    (lmZero R (M := starAlg hP hA₀ Φ D)).1 = lmZero R := by
  let ζ : Φ.functor.obj D ⟶ Φ.functor.obj D :=
    ObjectProperty.homMk (homOfLmMap (fun _ ↦ lmZero R)
      (fun _ _ ↦ (lmZero_add (Φ.functor.obj D).obj _).symm)
      (fun r _ ↦ (lmSmul_zero (Φ.functor.obj D).obj r).symm))
  have hmap := map_lmZero (restrictToStar hP hA₀ Φ ζ).hom
  have h1 := restrictToStar_apply hP hA₀ Φ ζ (lmZero R (M := starAlg hP hA₀ Φ D))
  have hres : ((restrictToStar hP hA₀ Φ ζ).hom (lmZero R)).1 =
      (lmZero R (M := starAlg hP hA₀ Φ D)).1 := congrArg Subtype.val hmap
  exact hres.symm.trans h1

/-- Over an arbitrary unital ring `R`, for any full subcategory `C = P.FullSubcategory` of `Mod-R`
containing a monogenic free module `(A₀, x₀)` and at least one free module `M` of rank `≥ 2`,
every automorphism `Φ : IsoCat C C` admits `r ≠ 0` in `R` (specifically
`r = projBasisVal hA₀ x₀ (freeMainImageTerm hP hA₀ Φ)`, with `Nontrivial R`) and `α : R → R` such
that for every `A : C`:
(1) every `s_A^Φ(a)` has the form `r • u` for some `u : Φ(A)`;
(2) `s_A^Φ` is additive;
(3) `s_A^Φ(k • a) = (r * α k) • u` whenever `r • u = s_A^Φ(a)`;
(4) `r * α(k₁ * k₂) = r * (α k₁ * α k₂)`, `r * α(k₁ + k₂) = r * α k₁ + r * α k₂`,
and `r * α 1 = r`. -/
theorem modules_mainFunc_properties {x₀ : A₀.obj}
    (hA₀ : IsFreeBasis (leftModVariety R) A₀.obj {x₀})
    (hRank2 : ∃ (M : P.FullSubcategory) (X : Set M.obj),
      X.Finite ∧ IsFreeBasis (leftModVariety R) M.obj X ∧
        ∃ y₁ ∈ X, ∃ y₂ ∈ X, y₁ ≠ y₂)
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    Nontrivial R ∧
    ∃ (r : R) (α : R → R), r ≠ 0 ∧
      freeMainImageTerm hP hA₀ Φ = lmSmul r x₀ ∧
      (∀ (A : P.FullSubcategory) (a : A.obj),
        ∃ u : (Φ.functor.obj A).obj, freeMainFunc hP hA₀ Φ A a = lmSmul r u) ∧
      (∀ (A : P.FullSubcategory) (a b : A.obj),
        freeMainFunc hP hA₀ Φ A (lmAdd R a b) =
          lmAdd R (freeMainFunc hP hA₀ Φ A a) (freeMainFunc hP hA₀ Φ A b)) ∧
      (∀ (A : P.FullSubcategory) (k : R) (a : A.obj) (u : (Φ.functor.obj A).obj),
        lmSmul r u = freeMainFunc hP hA₀ Φ A a →
          freeMainFunc hP hA₀ Φ A (lmSmul k a) = lmSmul (r * α k) u) ∧
      (∀ k₁ k₂ : R, r * α (k₁ * k₂) = r * (α k₁ * α k₂)) ∧
      (∀ k₁ k₂ : R, r * α (k₁ + k₂) = r * α k₁ + r * α k₂) ∧
      r * α 1 = r := by
  classical
  rcases hRank2 with ⟨M₀, X₀, _, hX₀, y₁, hy₁, y₂, hy₂, hy12⟩
  have hNontriv : Nontrivial R := nontrivial_of_ne hy12
  let B : P.FullSubcategory := Φ.inverse.obj M₀
  let isoM : M₀ ≅ Φ.functor.obj B := eqToIso (Functor.congr_obj Φ.counit_eq M₀).symm
  let isoMObj : M₀.obj ≅ (Φ.functor.obj B).obj := P.ι.mapIso isoM
  let X : Set (Φ.functor.obj B).obj := isoMObj.hom.hom '' X₀
  have hX : IsFreeBasis (leftModVariety R) (Φ.functor.obj B).obj X := hX₀.of_iso isoMObj
  let x₁ : (Φ.functor.obj B).obj := isoMObj.hom.hom y₁
  let x₂ : (Φ.functor.obj B).obj := isoMObj.hom.hom y₂
  have hx₁ : x₁ ∈ X := ⟨y₁, hy₁, rfl⟩
  have hx₂ : x₂ ∈ X := ⟨y₂, hy₂, rfl⟩
  have hx12 : x₁ ≠ x₂ := fun heq ↦ hy12 <| by
    have h1 := Quasivariety.ModelCat.congr_hom isoMObj.hom_inv_id y₁
    have h2 := Quasivariety.ModelCat.congr_hom isoMObj.hom_inv_id y₂
    exact h1.symm.trans ((congrArg isoMObj.inv.hom heq).trans h2)
  let r : R := projBasisVal hA₀ x₀ (freeMainImageTerm hP hA₀ Φ)
  have ht_eq : freeMainImageTerm hP hA₀ Φ = lmSmul r x₀ :=
    (eq_smul_base_of_monogenic hA₀ (freeMainImageTerm hP hA₀ Φ)).symm
  have hrange_eq : ∀ (A : P.FullSubcategory) (y : (Φ.functor.obj A).obj),
      y ∈ Set.range (freeMainFunc hP hA₀ Φ A) ↔
        ∃ u : (Φ.functor.obj A).obj, lmSmul r u = y := fun A y ↦ by
    rw [range_freeMainFunc_eq_image_term hP hA₀ Φ A]
    refine exists_congr fun u ↦ ?_
    let αu := (alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) u).hom
    have hu : αu.hom x₀ = u :=
      alphaMor_apply (Q := forgetObjFunctor P) (hasRepFunctor_of_monogenic hA₀) u
    rw [ht_eq, map_lmSmul, hu]
  have hitem1 : ∀ (A : P.FullSubcategory) (a : A.obj),
      ∃ u : (Φ.functor.obj A).obj, freeMainFunc hP hA₀ Φ A a = lmSmul r u := fun A a ↦ by
    obtain ⟨u, hu⟩ := (hrange_eq A (freeMainFunc hP hA₀ Φ A a)).mp ⟨a, rfl⟩
    exact ⟨u, hu.symm⟩
  have hr_ne_zero : r ≠ 0 := by
    intro hr0
    obtain ⟨u₁, hu₁⟩ := hitem1 A₀ x₀
    obtain ⟨u₂, hu₂⟩ := hitem1 A₀ (lmZero R)
    have heq : freeMainFunc hP hA₀ Φ A₀ x₀ = freeMainFunc hP hA₀ Φ A₀ (lmZero R) := by
      rw [hu₁, hu₂, hr0, lmZero_smul, lmZero_smul]
    have hx0 : x₀ = lmZero R := (isCBijection_freeMainFunc hP hA₀ Φ A₀).1 heq
    have hp := congrArg (projBasisVal hA₀ x₀) hx0
    rw [projBasisVal_self hA₀ (Set.mem_singleton x₀), projBasisVal_zero] at hp
    obtain ⟨a, b, hab⟩ := hNontriv.exists_pair_ne
    exact hab (by rw [← one_mul a, ← one_mul b, hp, zero_mul, zero_mul])
  let starElt (A : P.FullSubcategory) (u : (Φ.functor.obj A).obj) : starAlg hP hA₀ Φ A :=
    ⟨lmSmul r u, (hrange_eq A (lmSmul r u)).mpr ⟨u, rfl⟩⟩
  have hadd_x12 : (lmAdd R (starElt B x₁) (starElt B x₂)).1 =
      lmAdd R (lmSmul r x₁) (lmSmul r x₂) := by
    let p : (Φ.functor.obj B).obj ⟶ leftModObj R (R × R) :=
      hX.extend (B := leftModObj R (R × R)) fun z ↦
        if z.1 = x₁ then ((1, 0) : R × R)
        else if z.1 = x₂ then ((0, 1) : R × R)
        else ((0, 0) : R × R)
    let ι : leftModObj R (R × R) ⟶ (Φ.functor.obj B).obj :=
      homOfLmMap (fun q : leftModObj R (R × R) ↦
          lmAdd R (lmSmul (R := R) (q : R × R).1 x₁) (lmSmul (R := R) (q : R × R).2 x₂))
        (fun q₁ q₂ ↦ by
          let mB := (Φ.functor.obj B).obj.models_variety
          let _ : AddCommGroup (Φ.functor.obj B).obj :=
            addCommGroupOfModel R (Φ.functor.obj B).obj mB
          have hq1 : (lmAdd R (M := leftModObj R (R × R)) q₁ q₂ : R × R).1 =
              (q₁ : R × R).1 + (q₂ : R × R).1 := rfl
          have hq2 : (lmAdd R (M := leftModObj R (R × R)) q₁ q₂ : R × R).2 =
              (q₁ : R × R).2 + (q₂ : R × R).2 := rfl
          rw [hq1, hq2, lmAdd_smul, lmAdd_smul]
          simp only [← add_ofModel_eq_lmAdd mB]
          abel)
        (fun k q ↦ by
          have hk1 : (lmSmul (R := R) (M := leftModObj R (R × R)) k q : R × R).1 =
              k * (q : R × R).1 := rfl
          have hk2 : (lmSmul (R := R) (M := leftModObj R (R × R)) k q : R × R).2 =
              k * (q : R × R).2 := rfl
          rw [hk1, hk2, lmSmul_add, lmMul_smul, lmMul_smul])
    let π₁₂ : Φ.functor.obj B ⟶ Φ.functor.obj B :=
      ObjectProperty.homMk (hX.extend fun z ↦
        if z.1 = x₁ then x₁ else if z.1 = x₂ then x₂ else lmZero R)
    have hpi_eq : π₁₂.hom = p ≫ ι := hX.hom_ext fun z hz ↦ by
      change (hX.extend _).hom z = ι.hom (p.hom z)
      rw [hX.extend_mem _ hz]
      change _ = ι.hom ((hX.extend (B := leftModObj R (R × R)) _).hom z)
      rw [hX.extend_mem _ hz]
      dsimp only
      by_cases h₁ : z = x₁
      · subst h₁
        simp only [↓reduceIte]
        change x₁ = lmAdd R (lmSmul (1 : R) x₁) (lmSmul (0 : R) x₂)
        rw [lmOne_smul, lmZero_smul, lmAdd_zero]
      · simp only [h₁, ↓reduceIte]
        by_cases h₂ : z = x₂
        · subst h₂
          simp only [↓reduceIte]
          change x₂ = lmAdd R (lmSmul (0 : R) x₁) (lmSmul (1 : R) x₂)
          rw [lmZero_smul, lmOne_smul, lmZero_add]
        · simp only [h₂, ↓reduceIte]
          change lmZero R = lmAdd R (lmSmul (0 : R) x₁) (lmSmul (0 : R) x₂)
          rw [lmZero_smul, lmZero_smul, lmZero_add]
    let w : starAlg hP hA₀ Φ B := lmAdd R (starElt B x₁) (starElt B x₂)
    have hπ1 : π₁₂.hom.hom (starElt B x₁).1 = (starElt B x₁).1 := by
      change π₁₂.hom.hom (lmSmul r x₁) = lmSmul r x₁
      rw [map_lmSmul]
      have hx : π₁₂.hom.hom x₁ = x₁ := by
        change (hX.extend _).hom x₁ = x₁
        rw [hX.extend_mem _ hx₁]; simp
      rw [hx]
    have hπ2 : π₁₂.hom.hom (starElt B x₂).1 = (starElt B x₂).1 := by
      change π₁₂.hom.hom (lmSmul r x₂) = lmSmul r x₂
      rw [map_lmSmul]
      have hx : π₁₂.hom.hom x₂ = x₂ := by
        change (hX.extend _).hom x₂ = x₂
        rw [hX.extend_mem _ hx₂]; simp [Ne.symm hx12]
      rw [hx]
    have hπ_w : π₁₂.hom.hom w.1 = w.1 := by
      have hres := restrictToStar_apply hP hA₀ Φ π₁₂ w
      have hmap := map_lmAdd (restrictToStar hP hA₀ Φ π₁₂).hom (starElt B x₁) (starElt B x₂)
      have hs1 : (restrictToStar hP hA₀ Φ π₁₂).hom (starElt B x₁) = starElt B x₁ :=
        Subtype.ext ((restrictToStar_apply hP hA₀ Φ π₁₂ (starElt B x₁)).trans hπ1)
      have hs2 : (restrictToStar hP hA₀ Φ π₁₂).hom (starElt B x₂) = starElt B x₂ :=
        Subtype.ext ((restrictToStar_apply hP hA₀ Φ π₁₂ (starElt B x₂)).trans hπ2)
      rw [hmap, hs1, hs2] at hres
      exact hres.symm
    let ij : R × R := p.hom w.1
    have hw_ij : w.1 = lmAdd R (lmSmul ij.1 x₁) (lmSmul ij.2 x₂) :=
      hπ_w.symm.trans (Quasivariety.ModelCat.congr_hom hpi_eq w.1)
    let γ₁ : Φ.functor.obj B ⟶ Φ.functor.obj B :=
      ObjectProperty.homMk (hX.extend fun z ↦ if z.1 = x₁ then x₁ else lmZero R)
    have hγ₁_1 : γ₁.hom.hom (starElt B x₁).1 = (starElt B x₁).1 := by
      change γ₁.hom.hom (lmSmul r x₁) = lmSmul r x₁
      rw [map_lmSmul, show γ₁.hom.hom x₁ = x₁ from by
        change (hX.extend _).hom x₁ = x₁; rw [hX.extend_mem _ hx₁]; simp]
    have hγ₁_2 : γ₁.hom.hom (starElt B x₂).1 = lmZero R := by
      change γ₁.hom.hom (lmSmul r x₂) = lmZero R
      rw [map_lmSmul, show γ₁.hom.hom x₂ = lmZero R from by
        change (hX.extend _).hom x₂ = _; rw [hX.extend_mem _ hx₂]; simp [Ne.symm hx12],
        lmSmul_zero]
    have hi_eq : ij.1 = r := by
      have hL : γ₁.hom.hom w.1 = lmSmul r x₁ := by
        have hres := restrictToStar_apply hP hA₀ Φ γ₁ w
        have hmap := map_lmAdd (restrictToStar hP hA₀ Φ γ₁).hom (starElt B x₁) (starElt B x₂)
        have hs1 : (restrictToStar hP hA₀ Φ γ₁).hom (starElt B x₁) = starElt B x₁ :=
          Subtype.ext ((restrictToStar_apply hP hA₀ Φ γ₁ (starElt B x₁)).trans hγ₁_1)
        have hs2 : (restrictToStar hP hA₀ Φ γ₁).hom (starElt B x₂) = lmZero R :=
          Subtype.ext ((restrictToStar_apply hP hA₀ Φ γ₁ (starElt B x₂)).trans
            (hγ₁_2.trans (lmZero_starAlg_eq hP hA₀ Φ B).symm))
        rw [hmap, hs1, hs2, lmAdd_zero] at hres
        exact hres.symm
      have hR : γ₁.hom.hom w.1 = lmSmul ij.1 x₁ := by
        rw [hw_ij, map_lmAdd, map_lmSmul, map_lmSmul,
          show γ₁.hom.hom x₁ = x₁ from by
            change (hX.extend _).hom x₁ = x₁; rw [hX.extend_mem _ hx₁]; simp,
          show γ₁.hom.hom x₂ = lmZero R from by
            change (hX.extend _).hom x₂ = _; rw [hX.extend_mem _ hx₂]; simp [Ne.symm hx12],
          lmSmul_zero, lmAdd_zero]
      exact eq_of_smul_eq_of_mem_basis hX hx₁ (hR.symm.trans hL)
    let γ₂ : Φ.functor.obj B ⟶ Φ.functor.obj B :=
      ObjectProperty.homMk (hX.extend fun z ↦ if z.1 = x₂ then x₂ else lmZero R)
    have hγ₂_1 : γ₂.hom.hom (starElt B x₁).1 = lmZero R := by
      change γ₂.hom.hom (lmSmul r x₁) = lmZero R
      rw [map_lmSmul, show γ₂.hom.hom x₁ = lmZero R from by
        change (hX.extend _).hom x₁ = _; rw [hX.extend_mem _ hx₁]; simp [hx12],
        lmSmul_zero]
    have hγ₂_2 : γ₂.hom.hom (starElt B x₂).1 = (starElt B x₂).1 := by
      change γ₂.hom.hom (lmSmul r x₂) = lmSmul r x₂
      rw [map_lmSmul, show γ₂.hom.hom x₂ = x₂ from by
        change (hX.extend _).hom x₂ = x₂; rw [hX.extend_mem _ hx₂]; simp]
    have hj_eq : ij.2 = r := by
      have hL : γ₂.hom.hom w.1 = lmSmul r x₂ := by
        have hres := restrictToStar_apply hP hA₀ Φ γ₂ w
        have hmap := map_lmAdd (restrictToStar hP hA₀ Φ γ₂).hom (starElt B x₁) (starElt B x₂)
        have hs1 : (restrictToStar hP hA₀ Φ γ₂).hom (starElt B x₁) = lmZero R :=
          Subtype.ext ((restrictToStar_apply hP hA₀ Φ γ₂ (starElt B x₁)).trans
            (hγ₂_1.trans (lmZero_starAlg_eq hP hA₀ Φ B).symm))
        have hs2 : (restrictToStar hP hA₀ Φ γ₂).hom (starElt B x₂) = starElt B x₂ :=
          Subtype.ext ((restrictToStar_apply hP hA₀ Φ γ₂ (starElt B x₂)).trans hγ₂_2)
        rw [hmap, hs1, hs2, lmZero_add] at hres
        exact hres.symm
      have hR : γ₂.hom.hom w.1 = lmSmul ij.2 x₂ := by
        rw [hw_ij, map_lmAdd, map_lmSmul, map_lmSmul,
          show γ₂.hom.hom x₁ = lmZero R from by
            change (hX.extend _).hom x₁ = _; rw [hX.extend_mem _ hx₁]; simp [hx12],
          show γ₂.hom.hom x₂ = x₂ from by
            change (hX.extend _).hom x₂ = x₂; rw [hX.extend_mem _ hx₂]; simp,
          lmSmul_zero, lmZero_add]
      exact eq_of_smul_eq_of_mem_basis hX hx₂ (hR.symm.trans hL)
    rw [hw_ij, hi_eq, hj_eq]
  have hadd_star : ∀ (A : P.FullSubcategory) (u₁ u₂ : (Φ.functor.obj A).obj),
      (lmAdd R (starElt A u₁) (starElt A u₂)).1 =
        lmAdd R (lmSmul r u₁) (lmSmul r u₂) := fun A u₁ u₂ ↦ by
    let θ : Φ.functor.obj B ⟶ Φ.functor.obj A :=
      ObjectProperty.homMk (hX.extend fun z ↦
        if z.1 = x₁ then u₁ else if z.1 = x₂ then u₂ else lmZero R)
    have hθx1 : θ.hom.hom x₁ = u₁ := by
      change (hX.extend _).hom x₁ = u₁
      rw [hX.extend_mem _ hx₁]
      simp
    have hθx2 : θ.hom.hom x₂ = u₂ := by
      change (hX.extend _).hom x₂ = u₂
      rw [hX.extend_mem _ hx₂]
      simp [Ne.symm hx12]
    have hθ1 : (restrictToStar hP hA₀ Φ θ).hom (starElt B x₁) = starElt A u₁ := by
      apply Subtype.ext
      refine (restrictToStar_apply hP hA₀ Φ θ (starElt B x₁)).trans ?_
      change θ.hom.hom (lmSmul r x₁) = lmSmul r u₁
      rw [map_lmSmul, hθx1]
    have hθ2 : (restrictToStar hP hA₀ Φ θ).hom (starElt B x₂) = starElt A u₂ := by
      apply Subtype.ext
      refine (restrictToStar_apply hP hA₀ Φ θ (starElt B x₂)).trans ?_
      change θ.hom.hom (lmSmul r x₂) = lmSmul r u₂
      rw [map_lmSmul, hθx2]
    have hres := restrictToStar_apply hP hA₀ Φ θ (lmAdd R (starElt B x₁) (starElt B x₂))
    have hmap := map_lmAdd (restrictToStar hP hA₀ Φ θ).hom (starElt B x₁) (starElt B x₂)
    rw [hmap, hθ1, hθ2] at hres
    refine hres.trans ?_
    rw [hadd_x12, map_lmAdd, map_lmSmul, map_lmSmul, hθx1, hθx2]
  have hitem2 : ∀ (A : P.FullSubcategory) (a b : A.obj),
      freeMainFunc hP hA₀ Φ A (lmAdd R a b) =
        lmAdd R (freeMainFunc hP hA₀ Φ A a) (freeMainFunc hP hA₀ Φ A b) := fun A a b ↦ by
    obtain ⟨u₁, hu₁⟩ := hitem1 A a
    obtain ⟨u₂, hu₂⟩ := hitem1 A b
    have hs1 : (starAlgIso hP hA₀ Φ A).hom.hom a = starElt A u₁ := Subtype.ext hu₁
    have hs2 : (starAlgIso hP hA₀ Φ A).hom.hom b = starElt A u₂ := Subtype.ext hu₂
    have hmap := map_lmAdd (starAlgIso hP hA₀ Φ A).hom.hom a b
    have hval := congrArg Subtype.val hmap
    rw [starAlgIso_hom_apply, hs1, hs2, hadd_star A u₁ u₂, ← hu₁, ← hu₂] at hval
    exact hval
  let p₁ : (Φ.functor.obj B).obj ⟶ leftModObj R R := projBasis hX x₁
  let ι₁ : leftModObj R R ⟶ (Φ.functor.obj B).obj :=
    homOfLmMap (fun k : leftModObj R R ↦ lmSmul (R := R) k x₁)
      (fun k₁ k₂ ↦ lmAdd_smul (Φ.functor.obj B).obj k₁ k₂ x₁)
      (fun k₁ k₂ ↦ lmMul_smul (Φ.functor.obj B).obj k₁ k₂ x₁)
  let γ₁ : Φ.functor.obj B ⟶ Φ.functor.obj B :=
    ObjectProperty.homMk (hX.extend fun z ↦ if z.1 = x₁ then x₁ else lmZero R)
  have hγ₁_eq : γ₁.hom = p₁ ≫ ι₁ := hX.hom_ext fun z hz ↦ by
    change (hX.extend _).hom z = ι₁.hom (p₁.hom z)
    rw [hX.extend_mem _ hz]
    dsimp only
    by_cases hzx : z = x₁
    · subst hzx
      simp only [↓reduceIte]
      change x₁ = lmSmul (projBasisVal hX x₁ x₁) x₁
      rw [projBasisVal_self hX hx₁, lmOne_smul]
    · simp only [hzx, ↓reduceIte]
      change lmZero R = lmSmul (projBasisVal hX x₁ z) x₁
      rw [projBasisVal_ne hX hz hzx, lmZero_smul]
  let α (k : R) : R := projBasisVal hX x₁ ((hrange_eq B (lmSmul k (starElt B x₁)).1).mp
    (lmSmul k (starElt B x₁)).2).choose
  have hα_x₁ : ∀ k : R, (lmSmul k (starElt B x₁)).1 = lmSmul (r * α k) x₁ := fun k ↦ by
    let v := ((hrange_eq B (lmSmul k (starElt B x₁)).1).mp (lmSmul k (starElt B x₁)).2).choose
    have hv : lmSmul r v = (lmSmul k (starElt B x₁)).1 :=
      ((hrange_eq B (lmSmul k (starElt B x₁)).1).mp (lmSmul k (starElt B x₁)).2).choose_spec
    have hγ₁_1 : γ₁.hom.hom (starElt B x₁).1 = (starElt B x₁).1 := by
      change γ₁.hom.hom (lmSmul r x₁) = lmSmul r x₁
      rw [map_lmSmul, show γ₁.hom.hom x₁ = x₁ from by
        change (hX.extend _).hom x₁ = x₁; rw [hX.extend_mem _ hx₁]; simp]
    have hres := restrictToStar_apply hP hA₀ Φ γ₁ (lmSmul k (starElt B x₁))
    have hmap := map_lmSmul (restrictToStar hP hA₀ Φ γ₁).hom k (starElt B x₁)
    have hs1 : (restrictToStar hP hA₀ Φ γ₁).hom (starElt B x₁) = starElt B x₁ :=
      Subtype.ext ((restrictToStar_apply hP hA₀ Φ γ₁ (starElt B x₁)).trans hγ₁_1)
    rw [hmap, hs1] at hres
    have hcalc : (lmSmul k (starElt B x₁)).1 = γ₁.hom.hom (lmSmul r v) :=
      hres.trans (congrArg γ₁.hom.hom hv.symm)
    refine hcalc.trans ((map_lmSmul γ₁.hom.hom r v).trans ?_)
    rw [Quasivariety.ModelCat.congr_hom hγ₁_eq v]
    exact (lmMul_smul (Φ.functor.obj B).obj r (α k) x₁).symm
  have hsmul_star : ∀ (A : P.FullSubcategory) (k : R) (u : (Φ.functor.obj A).obj),
      (lmSmul k (starElt A u)).1 = lmSmul (r * α k) u := fun A k u ↦ by
    let θ : Φ.functor.obj B ⟶ Φ.functor.obj A :=
      ObjectProperty.homMk (hX.extend fun z ↦ if z.1 = x₁ then u else lmZero R)
    have hθx1 : θ.hom.hom x₁ = u := by
      change (hX.extend _).hom x₁ = u
      rw [hX.extend_mem _ hx₁]
      simp
    have hθ1 : (restrictToStar hP hA₀ Φ θ).hom (starElt B x₁) = starElt A u := by
      apply Subtype.ext
      refine (restrictToStar_apply hP hA₀ Φ θ (starElt B x₁)).trans ?_
      change θ.hom.hom (lmSmul r x₁) = lmSmul r u
      rw [map_lmSmul, hθx1]
    have hres := restrictToStar_apply hP hA₀ Φ θ (lmSmul k (starElt B x₁))
    have hmap := map_lmSmul (restrictToStar hP hA₀ Φ θ).hom k (starElt B x₁)
    rw [hmap, hθ1] at hres
    refine hres.trans ?_
    rw [hα_x₁ k, map_lmSmul, hθx1]
  have hitem3 : ∀ (A : P.FullSubcategory) (k : R) (a : A.obj) (u : (Φ.functor.obj A).obj),
      lmSmul r u = freeMainFunc hP hA₀ Φ A a →
        freeMainFunc hP hA₀ Φ A (lmSmul k a) = lmSmul (r * α k) u := fun A k a u hru ↦ by
    have hstar_a : (starAlgIso hP hA₀ Φ A).hom.hom a = starElt A u :=
      Subtype.ext (starAlgIso_hom_apply hP hA₀ Φ A a |>.trans hru.symm)
    have hmap := map_lmSmul (starAlgIso hP hA₀ Φ A).hom.hom k a
    have hval := congrArg Subtype.val hmap
    rw [starAlgIso_hom_apply, hstar_a, hsmul_star A k u] at hval
    exact hval
  have heq1 : ∀ k₁ k₂ : R, r * α (k₁ * k₂) = r * (α k₁ * α k₂) := fun k₁ k₂ ↦ by
    have h := congrArg Subtype.val (lmMul_smul (starAlg hP hA₀ Φ B) k₁ k₂ (starElt B x₁))
    rw [hα_x₁ (k₁ * k₂)] at h
    have hk₂ : lmSmul k₂ (starElt B x₁) = starElt B (lmSmul (α k₂) x₁) :=
      Subtype.ext ((hα_x₁ k₂).trans (lmMul_smul (Φ.functor.obj B).obj r (α k₂) x₁))
    rw [hk₂, hsmul_star B k₁ (lmSmul (α k₂) x₁),
      ← lmMul_smul (Φ.functor.obj B).obj (r * α k₁) (α k₂) x₁, mul_assoc] at h
    exact eq_of_smul_eq_of_mem_basis hX hx₁ h
  have heq2 : ∀ k₁ k₂ : R, r * α (k₁ + k₂) = r * α k₁ + r * α k₂ := fun k₁ k₂ ↦ by
    have h := congrArg Subtype.val (lmAdd_smul (starAlg hP hA₀ Φ B) k₁ k₂ (starElt B x₁))
    have hk₁ : lmSmul k₁ (starElt B x₁) = starElt B (lmSmul (α k₁) x₁) :=
      Subtype.ext ((hα_x₁ k₁).trans (lmMul_smul (Φ.functor.obj B).obj r (α k₁) x₁))
    have hk₂ : lmSmul k₂ (starElt B x₁) = starElt B (lmSmul (α k₂) x₁) :=
      Subtype.ext ((hα_x₁ k₂).trans (lmMul_smul (Φ.functor.obj B).obj r (α k₂) x₁))
    rw [hα_x₁ (k₁ + k₂), hk₁, hk₂, hadd_star B (lmSmul (α k₁) x₁) (lmSmul (α k₂) x₁),
      ← lmMul_smul (Φ.functor.obj B).obj r (α k₁) x₁,
      ← lmMul_smul (Φ.functor.obj B).obj r (α k₂) x₁,
      ← lmAdd_smul (Φ.functor.obj B).obj (r * α k₁) (r * α k₂) x₁] at h
    exact eq_of_smul_eq_of_mem_basis hX hx₁ h
  have heq3 : r * α 1 = r := by
    have h := congrArg Subtype.val (lmOne_smul (starAlg hP hA₀ Φ B) (starElt B x₁))
    rw [hα_x₁ 1] at h
    change lmSmul (r * α 1) x₁ = lmSmul r x₁ at h
    have h' : lmSmul (r * α 1) x₁ = lmSmul (r * 1) x₁ := by simpa [mul_one] using h
    exact (eq_of_smul_eq_of_mem_basis hX hx₁ h').trans (mul_one r)
  exact ⟨hNontriv, r, α, hr_ne_zero, ht_eq, hitem1, hitem2, hitem3, heq1, heq2, heq3⟩

private theorem starAlg_base_singleton_of_isDomain [IsDomain R]
    (hP : ∀ A : Variety.ModelCat.{w, 0, w} (leftModVariety R),
      P A → IsFinGenFree (leftModVariety R) A)
    {x₀ : A₀.obj} (hA₀ : IsFreeBasis (leftModVariety R) A₀.obj {x₀})
    (hRank2 : ∃ (M : P.FullSubcategory) (X : Set M.obj),
      X.Finite ∧ IsFreeBasis (leftModVariety R) M.obj X ∧
        ∃ y₁ ∈ X, ∃ y₂ ∈ X, y₁ ≠ y₂)
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    Nonempty (Φ.inverse.obj A₀ ≅ A₀) := by
  classical
  obtain ⟨_, _, _, _, _, _, hitem2, _⟩ := modules_mainFunc_properties hP hA₀ hRank2 Φ
  let B := Φ.inverse.obj A₀
  have hadd_star : ∀ u v : starAlg hP hA₀ Φ B,
      (lmAdd R u v).1 = lmAdd R u.1 v.1 := fun u v ↦ by
    obtain ⟨a, ha⟩ := u.2
    obtain ⟨b, hb⟩ := v.2
    have hsa : (starAlgIso hP hA₀ Φ B).hom.hom a = u := Subtype.ext ha
    have hsb : (starAlgIso hP hA₀ Φ B).hom.hom b = v := Subtype.ext hb
    have hmap := congrArg Subtype.val (map_lmAdd (starAlgIso hP hA₀ Φ B).hom.hom a b)
    rw [starAlgIso_hom_apply, hsa, hsb] at hmap
    exact hmap.symm.trans ((hitem2 B a b).trans (by rw [ha, hb]))
  obtain ⟨Y, _, ⟨y₀, hy₀⟩, hY⟩ := starAlg_isFinGenFree hP hA₀ Φ B
  let isoB : (Φ.functor.obj B).obj ≅ A₀.obj :=
    P.ι.mapIso (eqToIso (Functor.congr_obj Φ.counit_eq A₀))
  have hY_singleton : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    let swapFun : Y → (starAlg hP hA₀ Φ B).carrier :=
      fun z ↦ if z.1 = y₁ then y₂ else if z.1 = y₂ then y₁ else z.1
    let γ : starAlg hP hA₀ Φ B ⟶ starAlg hP hA₀ Φ B := hY.extend swapFun
    have hγ_mem (z : (starAlg hP hA₀ Φ B).carrier) (hz : z ∈ Y) :
        γ.hom z = swapFun ⟨z, hz⟩ := hY.extend_mem swapFun hz
    have hγγ : γ ≫ γ = 𝟙 (starAlg hP hA₀ Φ B) := hY.hom_ext fun z hz ↦ by
      change γ.hom (γ.hom z) = z
      rw [hγ_mem z hz]
      dsimp only [swapFun]
      by_cases h1 : z = y₁
      · subst h1
        simp only [↓reduceIte]
        rw [hγ_mem y₂ hy₂]
        dsimp only [swapFun]
        simp only [Ne.symm hne, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : z = y₂
        · subst h2
          simp only [↓reduceIte]
          rw [hγ_mem y₁ hy₁]
          dsimp only [swapFun]
          simp only [↓reduceIte]
        · simp only [h2, ↓reduceIte]
          rw [hγ_mem z hz]
          dsimp only [swapFun]
          simp only [h1, h2, ↓reduceIte]
    let γtilde : Φ.functor.obj B ⟶ Φ.functor.obj B := extendFromStar hP hA₀ Φ γ
    have hγt2 : γtilde ≫ γtilde = 𝟙 (Φ.functor.obj B) := by
      apply (restrictionEquiv hP hA₀ Φ B B).injective
      rw [restrictionEquiv_apply, restrictionEquiv_apply]
      have hres : ∀ x : starAlg hP hA₀ Φ B,
          (restrictToStar hP hA₀ Φ (γtilde ≫ γtilde)).hom x = x := fun x ↦ by
        apply Subtype.ext
        rw [restrictToStar_apply]
        change γtilde.hom.hom (γtilde.hom.hom x.1) = x.1
        have hstep (w : starAlg hP hA₀ Φ B) :
            γtilde.hom.hom w.1 = (γ.hom w).1 := by
          have hr := restrictToStar_apply hP hA₀ Φ γtilde w
          rw [restrictToStar_extendFromStar] at hr
          exact hr.symm
        rw [hstep x, hstep (γ.hom x)]
        exact congrArg Subtype.val (Quasivariety.ModelCat.congr_hom hγγ x)
      apply Quasivariety.ModelCat.hom_ext
      intro x
      exact (hres x).trans (Subtype.ext (restrictToStar_apply hP hA₀ Φ (𝟙 _) x).symm)
    let z₀ : (Φ.functor.obj B).obj := isoB.inv.hom x₀
    have hz₀_mem : ∀ w : (Φ.functor.obj B).obj,
        w = lmSmul (projBasisVal hA₀ x₀ (isoB.hom.hom w)) z₀ := fun w ↦ by
      have h1 := eq_smul_base_of_monogenic hA₀ (isoB.hom.hom w)
      have h2 := congrArg isoB.inv.hom h1
      rw [map_lmSmul] at h2
      have hw' : isoB.inv.hom (isoB.hom.hom w) = w :=
        Quasivariety.ModelCat.congr_hom isoB.hom_inv_id w
      exact hw'.symm.trans h2.symm
    let k : R := projBasisVal hA₀ x₀ (isoB.hom.hom (γtilde.hom.hom z₀))
    have hγz₀ : γtilde.hom.hom z₀ = lmSmul k z₀ := hz₀_mem (γtilde.hom.hom z₀)
    have hk2 : k * k = 1 := by
      have h1 : γtilde.hom.hom (γtilde.hom.hom z₀) = z₀ :=
        Quasivariety.ModelCat.congr_hom (P.ι.congr_map hγt2) z₀
      rw [hγz₀, map_lmSmul, hγz₀, ← lmMul_smul (Φ.functor.obj B).obj k k z₀] at h1
      have h2 := congrArg (fun w ↦ projBasisVal hA₀ x₀ (isoB.hom.hom w)) h1
      rw [map_lmSmul, projBasisVal_smul] at h2
      have hzx : isoB.hom.hom z₀ = x₀ := Quasivariety.ModelCat.congr_hom isoB.inv_hom_id x₀
      rw [hzx, projBasisVal_self hA₀ (Set.mem_singleton x₀), mul_one] at h2
      exact h2
    have hpm : k = 1 ∨ k = -1 := by
      have hsub : (k - 1) * (k + 1) = 0 := by
        calc (k - 1) * (k + 1) = k * (k + 1) - 1 * (k + 1) := sub_mul k 1 (k + 1)
          _ = (k * k + k) - (k + 1) := by rw [mul_add, mul_one, one_mul]
          _ = (1 + k) - (k + 1) := by rw [hk2]
          _ = 0 := by rw [add_comm 1 k, sub_self]
      rcases mul_eq_zero.mp hsub with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hγy1 : γtilde.hom.hom y₁.1 = y₂.1 := by
      have hr := restrictToStar_apply hP hA₀ Φ γtilde y₁
      rw [restrictToStar_extendFromStar] at hr
      rw [← hr]
      have hy : γ.hom y₁ = y₂ := by
        rw [hγ_mem y₁ hy₁]
        dsimp only [swapFun]
        simp only [↓reduceIte]
      rw [hy]
    let c : R := projBasisVal hA₀ x₀ (isoB.hom.hom y₁.1)
    have hy1_eq : y₁.1 = lmSmul c z₀ := hz₀_mem y₁.1
    have hy2_from : γtilde.hom.hom y₁.1 = lmSmul c (lmSmul k z₀) := by
      conv_lhs => rw [hy1_eq]
      rw [map_lmSmul, hγz₀]
    rcases hpm with hk1 | hkneg
    · rw [hk1, lmOne_smul, ← hy1_eq, hγy1] at hy2_from
      exact hne (Subtype.ext hy2_from.symm)
    · rw [hkneg, ← lmMul_smul (Φ.functor.obj B).obj c (-1) z₀, mul_neg_one, lmNeg_smul,
        ← hy1_eq, hγy1] at hy2_from
      have hsum : lmAdd R y₁ y₂ = lmZero R := by
        apply Subtype.ext
        exact (hadd_star y₁ y₂).trans
          ((congrArg (lmAdd R y₁.1) hy2_from).trans
            ((lmAdd_neg (Φ.functor.obj B).obj y₁.1).trans
              (lmZero_starAlg_eq hP hA₀ Φ B).symm))
      have hp := congrArg (projBasisVal hY y₁) hsum
      rw [projBasisVal_add, projBasisVal_zero, projBasisVal_self hY hy₁,
        projBasisVal_ne hY hy₂ (Ne.symm hne), add_zero] at hp
      exact one_ne_zero hp
  have hYeq : Y = {y₀} := by
    ext y
    exact ⟨fun hy ↦ hY_singleton y hy y₀ hy₀, fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ hy₀⟩
  obtain ⟨isoBstarA0⟩ := exists_iso_singleton_basis_mod hY y₀ hYeq hA₀ x₀ rfl
  exact ⟨P.isoMk ((starAlgIso hP hA₀ Φ B) ≪≫ isoBstarA0)⟩

private theorem modules_isDomain_bijective_and_ringHom [IsDomain R] {x₀ : A₀.obj}
    (hA₀ : IsFreeBasis (leftModVariety R) A₀.obj {x₀})
    (hRank2 : ∃ (M : P.FullSubcategory) (X : Set M.obj),
      X.Finite ∧ IsFreeBasis (leftModVariety R) M.obj X ∧
        ∃ y₁ ∈ X, ∃ y₂ ∈ X, y₁ ≠ y₂)
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    Nonempty (Φ.inverse.obj A₀ ≅ A₀) ∧
      freeMainImageTerm hP hA₀ Φ = x₀ ∧
      (∀ A : P.FullSubcategory, Function.Bijective (freeMainFunc hP hA₀ Φ A)) ∧
      ∃ α : R →+* R,
        (∀ (A : P.FullSubcategory) (a b : A.obj),
          freeMainFunc hP hA₀ Φ A (lmAdd R a b) =
            lmAdd R (freeMainFunc hP hA₀ Φ A a) (freeMainFunc hP hA₀ Φ A b)) ∧
        (∀ (A : P.FullSubcategory) (k : R) (a : A.obj),
          freeMainFunc hP hA₀ Φ A (lmSmul k a) =
            lmSmul (α k) (freeMainFunc hP hA₀ Φ A a)) := by
  have hiso : Nonempty (Φ.inverse.obj A₀ ≅ A₀) :=
    starAlg_base_singleton_of_isDomain hP hA₀ hRank2 Φ
  have ht_x0 : freeMainImageTerm hP hA₀ Φ = x₀ :=
    freeMainImageTerm_of_iso hP hA₀ Φ hiso
  have hbij : ∀ A : P.FullSubcategory, Function.Bijective (freeMainFunc hP hA₀ Φ A) :=
    freeMainFunc_bijective_of_iso hP hA₀ Φ hiso
  obtain ⟨_, r, α, _, ht_eq, _, hitem2, hitem3, heq1, heq2, heq3⟩ :=
    modules_mainFunc_properties hP hA₀ hRank2 Φ
  have hr1 : r = 1 := by
    have hx : lmSmul r x₀ = lmSmul (1 : R) x₀ :=
      ht_eq.symm.trans (ht_x0.trans (lmOne_smul A₀.obj x₀).symm)
    exact eq_of_smul_eq_of_mem_basis hA₀ (Set.mem_singleton x₀) hx
  have hα_mul : ∀ k₁ k₂ : R, α (k₁ * k₂) = α k₁ * α k₂ := fun k₁ k₂ ↦ by
    simpa [hr1] using heq1 k₁ k₂
  have hα_add : ∀ k₁ k₂ : R, α (k₁ + k₂) = α k₁ + α k₂ := fun k₁ k₂ ↦ by
    simpa [hr1] using heq2 k₁ k₂
  have hα_one : α 1 = 1 := by
    simpa [hr1] using heq3
  have hα_zero : α 0 = 0 := by
    have h := hα_add 0 0
    rw [add_zero] at h
    exact (add_left_cancel (a := α 0) (by simpa [add_zero] using h.symm)).symm
  let αHom : R →+* R :=
    { toFun := α
      map_one' := hα_one
      map_mul' := hα_mul
      map_zero' := hα_zero
      map_add' := hα_add }
  refine ⟨hiso, ht_x0, hbij, αHom, hitem2, fun A k a ↦ ?_⟩
  have hru : lmSmul r (freeMainFunc hP hA₀ Φ A a) = freeMainFunc hP hA₀ Φ A a := by
    rw [hr1, lmOne_smul]
  have hs := hitem3 A k a (freeMainFunc hP hA₀ Φ A a) hru
  rwa [hr1, one_mul] at hs

/-- Over an arbitrary domain `[Ring R] [IsDomain R]`, if `C = P.FullSubcategory` contains a
monogenic free module `(A₀, x₀)` and a rank-`≥ 2` free module `M`, then every automorphism
`Φ : IsoCat C C` satisfies `Φ⁻¹(A₀) ≅ A₀`, `freeMainImageTerm hP hA₀ Φ = x₀` (hence `r = 1`),
every `freeMainFunc hP hA₀ Φ A` is bijective, and there exists a ring automorphism `α : R ≃+* R`
such that every `freeMainFunc hP hA₀ Φ A` is an additive `α`-semilinear bijection (`Φ` is
semi-inner). -/
theorem modules_isDomain_semiInner [IsDomain R] {x₀ : A₀.obj}
    (hA₀ : IsFreeBasis (leftModVariety R) A₀.obj {x₀})
    (hRank2 : ∃ (M : P.FullSubcategory) (X : Set M.obj),
      X.Finite ∧ IsFreeBasis (leftModVariety R) M.obj X ∧
        ∃ y₁ ∈ X, ∃ y₂ ∈ X, y₁ ≠ y₂)
    (Φ : IsoCat P.FullSubcategory P.FullSubcategory) :
    Nonempty (Φ.inverse.obj A₀ ≅ A₀) ∧
      freeMainImageTerm hP hA₀ Φ = x₀ ∧
      projBasisVal hA₀ x₀ (freeMainImageTerm hP hA₀ Φ) = 1 ∧
      (∀ A : P.FullSubcategory, Function.Bijective (freeMainFunc hP hA₀ Φ A)) ∧
      ∃ α : R ≃+* R,
        (∀ (A : P.FullSubcategory) (a b : A.obj),
          freeMainFunc hP hA₀ Φ A (lmAdd R a b) =
            lmAdd R (freeMainFunc hP hA₀ Φ A a) (freeMainFunc hP hA₀ Φ A b)) ∧
        (∀ (A : P.FullSubcategory) (k : R) (a : A.obj),
          freeMainFunc hP hA₀ Φ A (lmSmul k a) =
            lmSmul (α k) (freeMainFunc hP hA₀ Φ A a)) := by
  obtain ⟨hiso, ht_x0, hbij, β, hadd, hsmul⟩ :=
    modules_isDomain_bijective_and_ringHom hP hA₀ hRank2 Φ
  obtain ⟨_, _, hbijInv, γ, _, hsmulInv⟩ :=
    modules_isDomain_bijective_and_ringHom hP hA₀ hRank2 Φ.symm
  have hr1 : projBasisVal hA₀ x₀ (freeMainImageTerm hP hA₀ Φ) = 1 := by
    rw [ht_x0, projBasisVal_self hA₀ (Set.mem_singleton x₀)]
  have hcomp_conj : ∀ (Ψ : IsoCat P.FullSubcategory P.FullSubcategory)
      (hbijΨ : ∀ A, Function.Bijective (freeMainFunc hP hA₀ Ψ A))
      (hbijΨInv : ∀ A, Function.Bijective (freeMainFunc hP hA₀ Ψ.symm A))
      (β₁ β₂ : R →+* R)
      (h₁ : ∀ A k a, freeMainFunc hP hA₀ Ψ A (lmSmul k a) =
        lmSmul (β₁ k) (freeMainFunc hP hA₀ Ψ A a))
      (h₂ : ∀ A k a, freeMainFunc hP hA₀ Ψ.symm A (lmSmul k a) =
        lmSmul (β₂ k) (freeMainFunc hP hA₀ Ψ.symm A a)),
      ∃ c₀ d₀ : R, c₀ * d₀ = 1 ∧ d₀ * c₀ = 1 ∧
        ∀ k : R, β₂ (β₁ k) * c₀ = c₀ * k := by
    intro Ψ hbijΨ hbijΨInv β₁ β₂ h₁ h₂
    let c₀ : R := projBasisVal hA₀ x₀ (freeMainWord hP x₀ Ψ)
    have hw : freeMainWord hP x₀ Ψ = lmSmul c₀ x₀ :=
      (eq_smul_base_of_monogenic hA₀ (freeMainWord hP x₀ Ψ)).symm
    have hcentral_eval : ∀ a : A₀.obj, freeMainCentralFunc hP hA₀ Ψ A₀ a = lmSmul c₀ a :=
      fun a ↦ by
        have ha : (alphaMor (hasRepFunctor_of_monogenic (P := P) hA₀) a).hom.hom x₀ = a :=
          alphaMor_apply (Q := forgetObjFunctor P) (hasRepFunctor_of_monogenic hA₀) a
        rw [freeMainCentralFunc_eq_eval hP hA₀ Ψ A₀ a, hw, map_lmSmul, ha]
    let eqInv : (Ψ.inverse.obj (Ψ.functor.obj A₀)).obj ⟶ A₀.obj :=
      (P.ι.mapIso (eqToIso (Functor.congr_obj Ψ.unit_eq A₀).symm)).hom
    have hcentral_comp : ∀ k : R,
        freeMainCentralFunc hP hA₀ Ψ A₀ (lmSmul k x₀) = lmSmul (β₂ (β₁ k) * c₀) x₀ := fun k ↦ by
      have hmain := mainCentralFuncOf_eq (Q := forgetObjFunctor P)
        (hasRepFunctor_of_monogenic (P := P) hA₀)
        (freeMainEpi hP x₀ Ψ) (freeMainEpi hP x₀ Ψ.symm) A₀ (lmSmul k x₀ : A₀.obj)
      change freeMainCentralFunc hP hA₀ Ψ A₀ (lmSmul k x₀) =
        eqInv.hom (freeMainFunc hP hA₀ Ψ.symm (Ψ.functor.obj A₀)
          (freeMainFunc hP hA₀ Ψ A₀ (lmSmul k x₀))) at hmain
      rw [h₁ A₀ k x₀, h₂ (Ψ.functor.obj A₀) (β₁ k) (freeMainFunc hP hA₀ Ψ A₀ x₀),
        map_lmSmul] at hmain
      have hmain0 := mainCentralFuncOf_eq (Q := forgetObjFunctor P)
        (hasRepFunctor_of_monogenic (P := P) hA₀)
        (freeMainEpi hP x₀ Ψ) (freeMainEpi hP x₀ Ψ.symm) A₀ x₀
      change freeMainCentralFunc hP hA₀ Ψ A₀ x₀ =
        eqInv.hom (freeMainFunc hP hA₀ Ψ.symm (Ψ.functor.obj A₀)
          (freeMainFunc hP hA₀ Ψ A₀ x₀)) at hmain0
      rw [← hmain0, hcentral_eval x₀, ← lmMul_smul A₀.obj (β₂ (β₁ k)) c₀ x₀] at hmain
      exact hmain
    have hcentral_surj : Function.Surjective (freeMainCentralFunc hP hA₀ Ψ A₀) := fun y ↦ by
      obtain ⟨w, hw_eq⟩ := (hbijΨInv (Ψ.functor.obj A₀)).2
        ((P.ι.mapIso (eqToIso (Functor.congr_obj Ψ.unit_eq A₀))).hom.hom y)
      obtain ⟨a, ha_eq⟩ := (hbijΨ A₀).2 w
      refine ⟨a, ?_⟩
      have hmain := mainCentralFuncOf_eq (Q := forgetObjFunctor P)
        (hasRepFunctor_of_monogenic (P := P) hA₀)
        (freeMainEpi hP x₀ Ψ) (freeMainEpi hP x₀ Ψ.symm) A₀ a
      change freeMainCentralFunc hP hA₀ Ψ A₀ a =
        eqInv.hom (freeMainFunc hP hA₀ Ψ.symm (Ψ.functor.obj A₀)
          (freeMainFunc hP hA₀ Ψ A₀ a)) at hmain
      rw [hmain, ha_eq, hw_eq]
      exact Quasivariety.ModelCat.congr_hom
        (P.ι.mapIso (eqToIso (Functor.congr_obj Ψ.unit_eq A₀))).hom_inv_id y
    obtain ⟨a₀, ha₀⟩ := hcentral_surj x₀
    let d₀ : R := projBasisVal hA₀ x₀ a₀
    have hcd : c₀ * d₀ = 1 := by
      have ha_eq : a₀ = lmSmul d₀ x₀ := (eq_smul_base_of_monogenic hA₀ a₀).symm
      rw [hcentral_eval a₀, ha_eq, ← lmMul_smul A₀.obj c₀ d₀ x₀] at ha₀
      exact eq_of_smul_eq_of_mem_basis hA₀ (Set.mem_singleton x₀)
        (ha₀.trans (lmOne_smul A₀.obj x₀).symm)
    have hdc : d₀ * c₀ = 1 := left_inv_of_mul_eq_one_isDomain hcd
    refine ⟨c₀, d₀, hcd, hdc, fun k ↦ ?_⟩
    have hcomp_eq := (hcentral_comp k).symm.trans (hcentral_eval (lmSmul k x₀))
    rw [← lmMul_smul A₀.obj c₀ k x₀] at hcomp_eq
    exact eq_of_smul_eq_of_mem_basis hA₀ (Set.mem_singleton x₀) hcomp_eq
  obtain ⟨c₀, d₀, hcd0, hdc0, hconj0⟩ :=
    hcomp_conj Φ hbij hbijInv β γ hsmul hsmulInv
  obtain ⟨c₁, d₁, hcd1, hdc1, hconj1⟩ :=
    hcomp_conj Φ.symm hbijInv hbij γ β hsmulInv hsmul
  have hβ_inj : Function.Injective β := fun k₁ k₂ heq ↦ by
    have h1 := hconj0 k₁
    have h2 := hconj0 k₂
    rw [heq] at h1
    have h3 : c₀ * k₁ = c₀ * k₂ := h1.symm.trans h2
    have h4 := congrArg (d₀ * ·) h3
    simpa [← mul_assoc, hdc0] using h4
  have hβ_surj : Function.Surjective β := fun m ↦ by
    refine ⟨γ (d₁ * m * c₁), ?_⟩
    have h := congrArg (· * d₁) (hconj1 (d₁ * m * c₁))
    calc β (γ (d₁ * m * c₁))
        = β (γ (d₁ * m * c₁)) * (c₁ * d₁) := by rw [hcd1, mul_one]
      _ = (β (γ (d₁ * m * c₁)) * c₁) * d₁ := by rw [← mul_assoc]
      _ = (c₁ * (d₁ * m * c₁)) * d₁ := h
      _ = (c₁ * d₁) * m * (c₁ * d₁) := by simp only [mul_assoc]
      _ = m := by rw [hcd1, one_mul, mul_one]
  refine ⟨hiso, ht_x0, hr1, hbij, RingEquiv.ofBijective β ⟨hβ_inj, hβ_surj⟩, hadd,
    fun A k a ↦ hsmul A k a⟩

end FreeModules

end Papers.arxiv_2102_03181

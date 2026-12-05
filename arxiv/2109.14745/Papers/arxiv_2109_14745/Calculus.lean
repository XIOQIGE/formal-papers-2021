module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Jubin, "On the independence of
   Robinson's set of axioms for propositional calculus", arXiv:2109.14745,
   https://arxiv.org/abs/2109.14745. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.MatrixLogic.Calculi

import Mathlib.Tactic.FinCases

/-!
# Propositional Signatures, Normality of Logical Matrices, and Hilbert Calculi

Foundational syntax, logical-matrix normality, and Hilbert-style axiom systems for
Benoît Jubin's note *"On the independence of Robinson's set of axioms for propositional calculus"*
(`arXiv:2109.14745`):

1. **Matrix normality and modus ponens (`IsNormalMatrix`)**:
   characterization of normal implication tables on arbitrary `MatrixLogic.LogicalMatrix` instances
   (`isNormalMatrix_iff_mpRule_sound`, `isNormalMatrix_iff_forall_mp`,
   `IsNormalMatrix.tautology_mp`) together with the general countermodel unprovability criterion
   (`not_setFmlaProvable_of_countermodel`).
2. **Robinson's full propositional calculus (`robinsonLanguage`, `robinsonCalculus`)**:
   first-order algebraic signature with primitive connectives $\{\bot, \neg, \to, \wedge, \vee\}$,
   the 12 axiom schemas `(K)`, `(S)`, `peirce`, `andelimr`, `andeliml`, `andintro`, `orintror`,
   `orintrol`, `orelim` (plus the commuted form `robinsonOrElimComm`), `contrap`, `notelim`, and
   `falseelim`, and modus ponens `mp`.
3. **Meyer–Parks implicational calculus (`implicationalLanguage`, `meyerParksCalculus`)**:
   purely implicational signature with axioms `B'`, `W`, `pon`, `X` and modus ponens `mp`.
4. **Classical two-valued Boolean sanity checks (`robinsonBoolMatrix`, `meyerParksBoolMatrix`)**:
   verification that every axiom schema of both calculi is a classical tautology.

## Main declarations

- `Papers.arxiv_2109_14745.evalBinOp`, `Papers.arxiv_2109_14745.IsNormalMatrix`,
  `Papers.arxiv_2109_14745.mpRule`, `Papers.arxiv_2109_14745.axiomRule`,
  `Papers.arxiv_2109_14745.isNormalMatrix_iff_mpRule_sound`,
  `Papers.arxiv_2109_14745.isNormalMatrix_iff_forall_mp`,
  `Papers.arxiv_2109_14745.not_setFmlaProvable_of_countermodel`.
- `Papers.arxiv_2109_14745.robinsonLanguage`, `Papers.arxiv_2109_14745.robVar`,
  `Papers.arxiv_2109_14745.robBot`, `Papers.arxiv_2109_14745.robNeg`,
  `Papers.arxiv_2109_14745.robImp`, `Papers.arxiv_2109_14745.robAnd`,
  `Papers.arxiv_2109_14745.robOr`, `Papers.arxiv_2109_14745.robinsonK`,
  `Papers.arxiv_2109_14745.robinsonS`, `Papers.arxiv_2109_14745.robinsonPeirce`,
  `Papers.arxiv_2109_14745.robinsonAndElimR`, `Papers.arxiv_2109_14745.robinsonAndElimL`,
  `Papers.arxiv_2109_14745.robinsonAndIntro`, `Papers.arxiv_2109_14745.robinsonOrIntroR`,
  `Papers.arxiv_2109_14745.robinsonOrIntroL`, `Papers.arxiv_2109_14745.robinsonOrElim`,
  `Papers.arxiv_2109_14745.robinsonOrElimComm`, `Papers.arxiv_2109_14745.robinsonContraP`,
  `Papers.arxiv_2109_14745.robinsonNotElim`, `Papers.arxiv_2109_14745.robinsonFalseElim`,
  `Papers.arxiv_2109_14745.robinsonCalculus`, `Papers.arxiv_2109_14745.robinsonCalculusComm`.
- `Papers.arxiv_2109_14745.implicationalLanguage`, `Papers.arxiv_2109_14745.impVar`,
  `Papers.arxiv_2109_14745.impArrow`, `Papers.arxiv_2109_14745.meyerParksBPrime`,
  `Papers.arxiv_2109_14745.meyerParksW`, `Papers.arxiv_2109_14745.meyerParksPon`,
  `Papers.arxiv_2109_14745.meyerParksX`, `Papers.arxiv_2109_14745.meyerParksCalculus`,
  `Papers.arxiv_2109_14745.meyerParksWithoutBPrimeCalculus`.
- `Papers.arxiv_2109_14745.robinsonCalculus_soundFor_bool`,
  `Papers.arxiv_2109_14745.meyerParksCalculus_soundFor_bool`.

## Source correspondence

- `main.tex`:
  - Footnote 1: normality of an implication truth table and equivalence with modus ponens.
  - Equations `(1)`–`(13)` and Footnotes 2–3: Robinson's joined axiom set `{K, S, peirce,
    andelimr, andeliml, andintro, orintror, orintrol, orelim, contrap, notelim, falseelim}`
    (Footnote 2), commuted `orelim` (Footnote 3), and modus ponens.
  - Equations `(16)`–`(19)` (Addendum): Meyer–Parks implicational axioms `{B', W, pon, X}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace Papers.arxiv_2109_14745

/-! ### General Normality of Implication Tables and Countermodel Criterion -/

section MatrixNormality

variable {L : Language.{0, 0}}

/-- Evaluation of a binary connective schema `op : L.Term (Fin 2)` on two truth values `x y : A`
in an `L`-structure `A`. -/
def evalBinOp (op : L.Term (Fin 2)) {A : Type*} [L.Structure A] (x y : A) : A :=
  op.realize fun i : Fin 2 ↦ match i with
    | 0 => x
    | 1 => y

/-- Definitional expansion of `evalBinOp`. -/
theorem evalBinOp_def (op : L.Term (Fin 2)) {A : Type*} [L.Structure A] (x y : A) :
    evalBinOp op x y = op.realize (fun i : Fin 2 ↦ match i with | 0 => x | 1 => y) :=
  rfl

/-- Realizing a binary schema application `op.applyBin φ ψ` under valuation `v` reduces to
`evalBinOp op`. -/
@[grind =]
theorem realize_applyBin_eq_evalBinOp (op : L.Term (Fin 2)) {A : Type*} [L.Structure A]
    {P : Type*} (φ ψ : L.Term P) (v : P → A) :
    (op.applyBin φ ψ).realize v = evalBinOp op (φ.realize v) (ψ.realize v) := by
  rw [Term.applyBin_def, Term.realize_subst, evalBinOp_def]
  refine congrArg op.realize (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Realizing a binary schema `op` on a 2-element vector `![x, y]` equals `evalBinOp op x y`. -/
@[simp, grind =]
theorem realize_vec_applyBin_eq_evalBinOp (op : L.Term (Fin 2)) {A : Type*} [L.Structure A]
    (x y : A) :
    op.realize ![x, y] = evalBinOp op x y := by
  rw [evalBinOp_def]
  refine congrArg op.realize (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- A logical matrix `M` has a normal implication table with respect to binary implication schema
`impSchema` when `x ∈ M.designated` and `(x → y) ∈ M.designated` imply `y ∈ M.designated`. -/
def IsNormalMatrix (impSchema : L.Term (Fin 2)) {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) : Prop :=
  ∀ x y : A, x ∈ M.designated → evalBinOp impSchema x y ∈ M.designated → y ∈ M.designated

/-- Definitional expansion of `IsNormalMatrix`. -/
theorem isNormalMatrix_def (impSchema : L.Term (Fin 2)) {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) :
    IsNormalMatrix impSchema M =
      (∀ x y : A, x ∈ M.designated → evalBinOp impSchema x y ∈ M.designated → y ∈ M.designated) :=
  rfl

/-- Characterization of `IsNormalMatrix`. -/
@[simp, grind =]
theorem isNormalMatrix_iff (impSchema : L.Term (Fin 2)) {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) :
    IsNormalMatrix impSchema M ↔
      ∀ x y : A, x ∈ M.designated → evalBinOp impSchema x y ∈ M.designated → y ∈ M.designated :=
  Iff.rfl

/-- Modus ponens rule schema `{p, p → q} / q` over variable type `P`. -/
def mpRule (impSchema : L.Term (Fin 2)) {P : Type*} (p q : P) : SetFmlaRule L P where
  premises := {Term.var p, impSchema.applyBin (Term.var p) (Term.var q)}
  conclusion := Term.var q

/-- Definitional expansion of `mpRule`. -/
theorem mpRule_def (impSchema : L.Term (Fin 2)) {P : Type*} (p q : P) :
    mpRule impSchema p q =
      ⟨{Term.var p, impSchema.applyBin (Term.var p) (Term.var q)}, Term.var q⟩ :=
  rfl

/-- Zero-premise axiom rule schema `∅ / φ` for a formula `φ : L.Term P`. -/
def axiomRule {P : Type*} (φ : L.Term P) : SetFmlaRule L P where
  premises := ∅
  conclusion := φ

/-- Definitional expansion of `axiomRule`. -/
theorem axiomRule_def {P : Type*} (φ : L.Term P) :
    axiomRule φ = ⟨∅, φ⟩ :=
  rfl

/-- Premises of `axiomRule φ` are empty. -/
@[simp, grind =]
theorem axiomRule_premises {P : Type*} (φ : L.Term P) :
    (axiomRule φ).premises = ∅ :=
  rfl

/-- Conclusion of `axiomRule φ` is `φ`. -/
@[simp, grind =]
theorem axiomRule_conclusion {P : Type*} (φ : L.Term P) :
    (axiomRule φ).conclusion = φ :=
  rfl

/-- Matrix consequence validates an `axiomRule φ` iff every valuation maps `φ` into
`M.designated`. -/
@[grind =]
theorem setFmlaRel_axiomRule_iff {A : Type*} [L.Structure A] [Nonempty A]
    (M : LogicalMatrix L A) {P : Type*} (φ : L.Term P) :
    M.setFmlaRel P (axiomRule φ).premises (axiomRule φ).conclusion ↔
      ∀ v : P → A, φ.realize v ∈ M.designated := by
  simp only [LogicalMatrix.setFmlaRel_iff, axiomRule_premises, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, forall_const, axiomRule_conclusion]

/-- Normality of the implication truth table is equivalent to soundness of the modus ponens rule
schema `mpRule impSchema p q` for any distinct variables `p ≠ q`. -/
theorem isNormalMatrix_iff_mpRule_sound (impSchema : L.Term (Fin 2))
    {A : Type*} [L.Structure A] [Nonempty A] (M : LogicalMatrix L A)
    {P : Type*} {p q : P} (hpq : p ≠ q) :
    IsNormalMatrix impSchema M ↔
      M.setFmlaRel P (mpRule impSchema p q).premises (mpRule impSchema p q).conclusion := by
  classical
  rw [isNormalMatrix_iff, LogicalMatrix.setFmlaRel_iff, mpRule_def]
  constructor
  · intro hnorm v hv
    have hp : v p ∈ M.designated := by
      simpa only [Term.realize_var] using hv (Term.var p) (Set.mem_insert _ _)
    have hpqD : evalBinOp impSchema (v p) (v q) ∈ M.designated := by
      simpa only [realize_applyBin_eq_evalBinOp, Term.realize_var] using
        hv (impSchema.applyBin (Term.var p) (Term.var q))
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simpa only [Term.realize_var] using hnorm (v p) (v q) hp hpqD
  · intro hrel x y hx hxy
    let v : P → A := fun z ↦ if z = p then x else y
    have hvp : v p = x := by simp only [v, ↓reduceIte]
    have hvq : v q = y := by simp only [v, hpq.symm, ↓reduceIte]
    have hv : ∀ γ ∈ ({Term.var p, impSchema.applyBin (Term.var p) (Term.var q)} :
        Set (L.Term P)), γ.realize v ∈ M.designated := by
      intro γ hγ
      rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
      · simpa only [Term.realize_var, hvp] using hx
      · rw [Set.mem_singleton_iff.mp hγ']
        simpa only [realize_applyBin_eq_evalBinOp, Term.realize_var, hvp, hvq] using hxy
    simpa only [Term.realize_var, hvq] using hrel v hv

/-- Normality of `M` is equivalent to the associated consequence relation `M.setFmlaRel P`
satisfying modus ponens `{φ, φ → ψ} ⊢ ψ` for all formulas `φ, ψ` whenever `P` has at least two
distinct variables. -/
theorem isNormalMatrix_iff_forall_mp (impSchema : L.Term (Fin 2))
    {A : Type*} [L.Structure A] [Nonempty A] (M : LogicalMatrix L A)
    {P : Type*} [Nontrivial P] :
    IsNormalMatrix impSchema M ↔
      ∀ φ ψ : L.Term P, M.setFmlaRel P {φ, impSchema.applyBin φ ψ} ψ := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  constructor
  · intro hnorm φ ψ
    rw [LogicalMatrix.setFmlaRel_iff]
    intro v hv
    have hφ : φ.realize v ∈ M.designated := hv φ (Set.mem_insert _ _)
    have hφψ : evalBinOp impSchema (φ.realize v) (ψ.realize v) ∈ M.designated := by
      simpa only [realize_applyBin_eq_evalBinOp] using
        hv (impSchema.applyBin φ ψ) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact hnorm (φ.realize v) (ψ.realize v) hφ hφψ
  · intro hmp
    rw [isNormalMatrix_iff_mpRule_sound impSchema M hpq, mpRule_def]
    exact hmp (Term.var p) (Term.var q)

/-- In a normal logical matrix, the set of valid formulas (tautologies) is closed under modus
ponens. -/
theorem IsNormalMatrix.tautology_mp {impSchema : L.Term (Fin 2)}
    {A : Type*} [L.Structure A] [Nonempty A] {M : LogicalMatrix L A}
    (hnorm : IsNormalMatrix impSchema M) {P : Type*} {φ ψ : L.Term P}
    (hφ : M.setFmlaRel P ∅ φ) (hφψ : M.setFmlaRel P ∅ (impSchema.applyBin φ ψ)) :
    M.setFmlaRel P ∅ ψ := by
  rw [LogicalMatrix.setFmlaRel_iff] at hφ hφψ ⊢
  intro v hv
  have h1 := hφ v hv
  have h2 := hφψ v hv
  rw [realize_applyBin_eq_evalBinOp] at h2
  exact hnorm (φ.realize v) (ψ.realize v) h1 h2

/-- General matrix-countermodel independence theorem: if `H.erase r₀` is sound for `M` and some
valuation refutes `r₀.conclusion`, then `r₀.conclusion` is not provable in `H.erase r₀` from `∅`.
-/
theorem not_setFmlaProvable_of_countermodel
    {P : Type*} {A : Type*} [L.Structure A] [Nonempty A] {M : LogicalMatrix L A}
    {H : SetFmlaCalculus L P} {r₀ : SetFmlaRule L P}
    (hsound : (H.erase r₀).SoundForMatrix M)
    {v : P → A} (hcounter : r₀.conclusion.realize v ∉ M.designated) :
    ¬ SetFmlaProvable (H.erase r₀) ∅ r₀.conclusion := by
  intro hprov
  have hrel := SetFmlaCalculus.sound hsound hprov
  rw [LogicalMatrix.setFmlaRel_iff] at hrel
  exact hcounter (hrel v fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem))

end MatrixNormality

/-! ### Robinson's Propositional Language, Axioms, and Hilbert Calculus -/

section RobinsonSyntax

/-- Nullary connective symbol (`⊥`) of Robinson's propositional calculus. -/
inductive RobNullaryOp : Type
  | bot
  deriving DecidableEq

/-- Unary connective symbol (`¬`) of Robinson's propositional calculus. -/
inductive RobUnaryOp : Type
  | neg
  deriving DecidableEq

/-- Binary connective symbols (`→`, `∧`, `∨`) of Robinson's propositional calculus. -/
inductive RobBinaryOp : Type
  | imp
  | and
  | or
  deriving DecidableEq

/-- First-order algebraic signature for Robinson's propositional calculus with primitive falsum
`⊥`, negation `¬`, implication `→`, conjunction `∧`, and disjunction `∨`. -/
def robinsonLanguage : Language.{0, 0} where
  Functions
    | 0 => RobNullaryOp
    | 1 => RobUnaryOp
    | 2 => RobBinaryOp
    | _ + 3 => Empty
  Relations _ := Empty

/-- Helper constructing a `robinsonLanguage.Structure A` from concrete truth-table operations. -/
@[instance_reducible]
def mkRobinsonStructure (A : Type*)
    (botVal : A) (negFn : A → A) (impFn andFn orFn : A → A → A) :
    robinsonLanguage.Structure A where
  funMap := fun {n} f x ↦ match n, f with
    | 0, .bot => botVal
    | 1, .neg => negFn (x 0)
    | 2, .imp => impFn (x 0) (x 1)
    | 2, .and => andFn (x 0) (x 1)
    | 2, .or => orFn (x 0) (x 1)
    | _ + 3, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

/-- Evaluation of a nullary connective in a `robinsonLanguage`-structure. -/
def robEvalNull (op : RobNullaryOp) {A : Type*} [robinsonLanguage.Structure A] : A :=
  Structure.funMap (L := robinsonLanguage) (n := 0) op Fin.elim0

/-- Evaluation of a unary connective in a `robinsonLanguage`-structure. -/
def robEvalUnary (op : RobUnaryOp) {A : Type*} [robinsonLanguage.Structure A] (x : A) : A :=
  Structure.funMap (L := robinsonLanguage) (n := 1) op fun _ ↦ x

/-- Evaluation of a binary connective in a `robinsonLanguage`-structure. -/
def robEvalBin (op : RobBinaryOp) {A : Type*} [robinsonLanguage.Structure A] (x y : A) : A :=
  Structure.funMap (L := robinsonLanguage) (n := 2) op fun i ↦ match i with
    | 0 => x
    | 1 => y

theorem robEvalNull_mkRobinsonStructure (A : Type*)
    (botVal : A) (negFn : A → A) (impFn andFn orFn : A → A → A) :
    @robEvalNull .bot A (mkRobinsonStructure A botVal negFn impFn andFn orFn) = botVal :=
  rfl

theorem robEvalUnary_mkRobinsonStructure (A : Type*)
    (botVal : A) (negFn : A → A) (impFn andFn orFn : A → A → A) (x : A) :
    @robEvalUnary .neg A (mkRobinsonStructure A botVal negFn impFn andFn orFn) x = negFn x :=
  rfl

theorem robEvalBin_mkRobinsonStructure_imp (A : Type*)
    (botVal : A) (negFn : A → A) (impFn andFn orFn : A → A → A) (x y : A) :
    @robEvalBin .imp A (mkRobinsonStructure A botVal negFn impFn andFn orFn) x y = impFn x y :=
  rfl

theorem robEvalBin_mkRobinsonStructure_and (A : Type*)
    (botVal : A) (negFn : A → A) (impFn andFn orFn : A → A → A) (x y : A) :
    @robEvalBin .and A (mkRobinsonStructure A botVal negFn impFn andFn orFn) x y = andFn x y :=
  rfl

theorem robEvalBin_mkRobinsonStructure_or (A : Type*)
    (botVal : A) (negFn : A → A) (impFn andFn orFn : A → A → A) (x y : A) :
    @robEvalBin .or A (mkRobinsonStructure A botVal negFn impFn andFn orFn) x y = orFn x y :=
  rfl

section FormulaConstructors

variable {P Q : Type*}

/-- Propositional variable `p` in `robinsonLanguage`. -/
def robVar (p : P) : robinsonLanguage.Term P :=
  Term.var p

/-- Falsum constant `⊥` in `robinsonLanguage`. -/
def robBot : robinsonLanguage.Term P :=
  Term.func (l := 0) RobNullaryOp.bot Fin.elim0

/-- Negation `¬ φ` in `robinsonLanguage`. -/
def robNeg (φ : robinsonLanguage.Term P) : robinsonLanguage.Term P :=
  Term.func (l := 1) RobUnaryOp.neg fun _ ↦ φ

/-- Implication `φ → ψ` in `robinsonLanguage`. -/
def robImp (φ ψ : robinsonLanguage.Term P) : robinsonLanguage.Term P :=
  Term.func (l := 2) RobBinaryOp.imp fun i ↦ match i with
    | 0 => φ
    | 1 => ψ

/-- Conjunction `φ ∧ ψ` in `robinsonLanguage`. -/
def robAnd (φ ψ : robinsonLanguage.Term P) : robinsonLanguage.Term P :=
  Term.func (l := 2) RobBinaryOp.and fun i ↦ match i with
    | 0 => φ
    | 1 => ψ

/-- Disjunction `φ ∨ ψ` in `robinsonLanguage`. -/
def robOr (φ ψ : robinsonLanguage.Term P) : robinsonLanguage.Term P :=
  Term.func (l := 2) RobBinaryOp.or fun i ↦ match i with
    | 0 => φ
    | 1 => ψ

/-- Binary implication schema `var 0 → var 1` in `robinsonLanguage`. -/
def robImpSchema : robinsonLanguage.Term (Fin 2) :=
  robImp (robVar 0) (robVar 1)

@[simp, grind =]
theorem subst_robVar (p : P) (σ : P → robinsonLanguage.Term Q) :
    (robVar p).subst σ = σ p :=
  rfl

@[simp, grind =]
theorem subst_robBot (σ : P → robinsonLanguage.Term Q) :
    (robBot : robinsonLanguage.Term P).subst σ = robBot :=
  congrArg (Term.func (L := robinsonLanguage) (l := 0) RobNullaryOp.bot)
    (funext fun i ↦ Fin.elim0 i)

@[simp, grind =]
theorem subst_robNeg (φ : robinsonLanguage.Term P) (σ : P → robinsonLanguage.Term Q) :
    (robNeg φ).subst σ = robNeg (φ.subst σ) :=
  rfl

@[simp, grind =]
theorem subst_robImp (φ ψ : robinsonLanguage.Term P) (σ : P → robinsonLanguage.Term Q) :
    (robImp φ ψ).subst σ = robImp (φ.subst σ) (ψ.subst σ) :=
  congrArg (Term.func (L := robinsonLanguage) (l := 2) RobBinaryOp.imp)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =]
theorem subst_robAnd (φ ψ : robinsonLanguage.Term P) (σ : P → robinsonLanguage.Term Q) :
    (robAnd φ ψ).subst σ = robAnd (φ.subst σ) (ψ.subst σ) :=
  congrArg (Term.func (L := robinsonLanguage) (l := 2) RobBinaryOp.and)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =]
theorem subst_robOr (φ ψ : robinsonLanguage.Term P) (σ : P → robinsonLanguage.Term Q) :
    (robOr φ ψ).subst σ = robOr (φ.subst σ) (ψ.subst σ) :=
  congrArg (Term.func (L := robinsonLanguage) (l := 2) RobBinaryOp.or)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =]
theorem robImpSchema_applyBin (φ ψ : robinsonLanguage.Term P) :
    robImpSchema.applyBin φ ψ = robImp φ ψ := by
  simp only [robImpSchema, Term.applyBin_def, subst_robImp, subst_robVar]
  rfl

@[simp, grind =]
theorem realize_robVar {A : Type*} [robinsonLanguage.Structure A] (p : P) (v : P → A) :
    (robVar p).realize v = v p :=
  rfl

@[simp, grind =]
theorem realize_robBot {A : Type*} [robinsonLanguage.Structure A] (v : P → A) :
    (robBot : robinsonLanguage.Term P).realize v = robEvalNull .bot :=
  congrArg (Structure.funMap (L := robinsonLanguage) (n := 0) RobNullaryOp.bot)
    (funext fun i ↦ Fin.elim0 i)

@[simp, grind =]
theorem realize_robNeg {A : Type*} [robinsonLanguage.Structure A]
    (φ : robinsonLanguage.Term P) (v : P → A) :
    (robNeg φ).realize v = robEvalUnary .neg (φ.realize v) :=
  rfl

@[simp, grind =]
theorem realize_robImp {A : Type*} [robinsonLanguage.Structure A]
    (φ ψ : robinsonLanguage.Term P) (v : P → A) :
    (robImp φ ψ).realize v = robEvalBin .imp (φ.realize v) (ψ.realize v) :=
  congrArg (Structure.funMap (L := robinsonLanguage) (n := 2) RobBinaryOp.imp)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =]
theorem realize_robAnd {A : Type*} [robinsonLanguage.Structure A]
    (φ ψ : robinsonLanguage.Term P) (v : P → A) :
    (robAnd φ ψ).realize v = robEvalBin .and (φ.realize v) (ψ.realize v) :=
  congrArg (Structure.funMap (L := robinsonLanguage) (n := 2) RobBinaryOp.and)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =]
theorem realize_robOr {A : Type*} [robinsonLanguage.Structure A]
    (φ ψ : robinsonLanguage.Term P) (v : P → A) :
    (robOr φ ψ).realize v = robEvalBin .or (φ.realize v) (ψ.realize v) :=
  congrArg (Structure.funMap (L := robinsonLanguage) (n := 2) RobBinaryOp.or)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =]
theorem evalBinOp_robImpSchema {A : Type*} [robinsonLanguage.Structure A] (x y : A) :
    evalBinOp robImpSchema x y = robEvalBin .imp x y := by
  simp only [evalBinOp_def, robImpSchema, realize_robImp, realize_robVar]

end FormulaConstructors

section RobinsonAxioms

variable {P : Type*}

/-- Robinson axiom `(K)`: `p → q → p`. -/
def robinsonK (p q : P) : robinsonLanguage.Term P :=
  robImp (robVar p) (robImp (robVar q) (robVar p))

/-- Robinson axiom `(S)`: `(p → q → r) → (p → q) → p → r`. -/
def robinsonS (p q r : P) : robinsonLanguage.Term P :=
  robImp
    (robImp (robVar p) (robImp (robVar q) (robVar r)))
    (robImp (robImp (robVar p) (robVar q)) (robImp (robVar p) (robVar r)))

/-- Robinson axiom `peirce`: `((p → q) → p) → p`. -/
def robinsonPeirce (p q : P) : robinsonLanguage.Term P :=
  robImp (robImp (robImp (robVar p) (robVar q)) (robVar p)) (robVar p)

/-- Robinson axiom `andelimr`: `p ∧ q → p`. -/
def robinsonAndElimR (p q : P) : robinsonLanguage.Term P :=
  robImp (robAnd (robVar p) (robVar q)) (robVar p)

/-- Robinson axiom `andeliml`: `p ∧ q → q`. -/
def robinsonAndElimL (p q : P) : robinsonLanguage.Term P :=
  robImp (robAnd (robVar p) (robVar q)) (robVar q)

/-- Robinson axiom `andintro`: `p → q → p ∧ q`. -/
def robinsonAndIntro (p q : P) : robinsonLanguage.Term P :=
  robImp (robVar p) (robImp (robVar q) (robAnd (robVar p) (robVar q)))

/-- Robinson axiom `orintror`: `p → p ∨ q`. -/
def robinsonOrIntroR (p q : P) : robinsonLanguage.Term P :=
  robImp (robVar p) (robOr (robVar p) (robVar q))

/-- Robinson axiom `orintrol`: `p → q ∨ p`. -/
def robinsonOrIntroL (p q : P) : robinsonLanguage.Term P :=
  robImp (robVar p) (robOr (robVar q) (robVar p))

/-- Robinson axiom `orelim`: `p ∨ q → (p → r) → (q → r) → r`. -/
def robinsonOrElim (p q r : P) : robinsonLanguage.Term P :=
  robImp
    (robOr (robVar p) (robVar q))
    (robImp (robImp (robVar p) (robVar r)) (robImp (robImp (robVar q) (robVar r)) (robVar r)))

/-- Robinson's commuted form of `orelim` (Footnote 3): `(p → r) → (q → r) → p ∨ q → r`. -/
def robinsonOrElimComm (p q r : P) : robinsonLanguage.Term P :=
  robImp
    (robImp (robVar p) (robVar r))
    (robImp (robImp (robVar q) (robVar r)) (robImp (robOr (robVar p) (robVar q)) (robVar r)))

/-- Robinson axiom `contrap`: `(p → ¬ q) → q → ¬ p`. -/
def robinsonContraP (p q : P) : robinsonLanguage.Term P :=
  robImp (robImp (robVar p) (robNeg (robVar q))) (robImp (robVar q) (robNeg (robVar p)))

/-- Robinson axiom `notelim`: `¬ p → p → q`. -/
def robinsonNotElim (p q : P) : robinsonLanguage.Term P :=
  robImp (robNeg (robVar p)) (robImp (robVar p) (robVar q))

/-- Robinson axiom `falseelim`: `⊥ → p`. -/
def robinsonFalseElim (p : P) : robinsonLanguage.Term P :=
  robImp robBot (robVar p)

section RealizeRobinsonAxioms

variable {A : Type*} [robinsonLanguage.Structure A]

@[simp, grind =]
theorem realize_robinsonK (p q : P) (v : P → A) :
    (robinsonK p q).realize v = robEvalBin .imp (v p) (robEvalBin .imp (v q) (v p)) := by
  simp only [robinsonK, realize_robImp, realize_robVar]

@[simp, grind =]
theorem realize_robinsonS (p q r : P) (v : P → A) :
    (robinsonS p q r).realize v =
      robEvalBin .imp
        (robEvalBin .imp (v p) (robEvalBin .imp (v q) (v r)))
        (robEvalBin .imp (robEvalBin .imp (v p) (v q)) (robEvalBin .imp (v p) (v r))) := by
  simp only [robinsonS, realize_robImp, realize_robVar]

@[simp, grind =]
theorem realize_robinsonPeirce (p q : P) (v : P → A) :
    (robinsonPeirce p q).realize v =
      robEvalBin .imp (robEvalBin .imp (robEvalBin .imp (v p) (v q)) (v p)) (v p) := by
  simp only [robinsonPeirce, realize_robImp, realize_robVar]

@[simp, grind =]
theorem realize_robinsonAndElimR (p q : P) (v : P → A) :
    (robinsonAndElimR p q).realize v = robEvalBin .imp (robEvalBin .and (v p) (v q)) (v p) := by
  simp only [robinsonAndElimR, realize_robImp, realize_robAnd, realize_robVar]

@[simp, grind =]
theorem realize_robinsonAndElimL (p q : P) (v : P → A) :
    (robinsonAndElimL p q).realize v = robEvalBin .imp (robEvalBin .and (v p) (v q)) (v q) := by
  simp only [robinsonAndElimL, realize_robImp, realize_robAnd, realize_robVar]

@[simp, grind =]
theorem realize_robinsonAndIntro (p q : P) (v : P → A) :
    (robinsonAndIntro p q).realize v =
      robEvalBin .imp (v p) (robEvalBin .imp (v q) (robEvalBin .and (v p) (v q))) := by
  simp only [robinsonAndIntro, realize_robImp, realize_robAnd, realize_robVar]

@[simp, grind =]
theorem realize_robinsonOrIntroR (p q : P) (v : P → A) :
    (robinsonOrIntroR p q).realize v = robEvalBin .imp (v p) (robEvalBin .or (v p) (v q)) := by
  simp only [robinsonOrIntroR, realize_robImp, realize_robOr, realize_robVar]

@[simp, grind =]
theorem realize_robinsonOrIntroL (p q : P) (v : P → A) :
    (robinsonOrIntroL p q).realize v = robEvalBin .imp (v p) (robEvalBin .or (v q) (v p)) := by
  simp only [robinsonOrIntroL, realize_robImp, realize_robOr, realize_robVar]

@[simp, grind =]
theorem realize_robinsonOrElim (p q r : P) (v : P → A) :
    (robinsonOrElim p q r).realize v =
      robEvalBin .imp
        (robEvalBin .or (v p) (v q))
        (robEvalBin .imp (robEvalBin .imp (v p) (v r))
          (robEvalBin .imp (robEvalBin .imp (v q) (v r)) (v r))) := by
  simp only [robinsonOrElim, realize_robImp, realize_robOr, realize_robVar]

@[simp, grind =]
theorem realize_robinsonOrElimComm (p q r : P) (v : P → A) :
    (robinsonOrElimComm p q r).realize v =
      robEvalBin .imp
        (robEvalBin .imp (v p) (v r))
        (robEvalBin .imp (robEvalBin .imp (v q) (v r))
          (robEvalBin .imp (robEvalBin .or (v p) (v q)) (v r))) := by
  simp only [robinsonOrElimComm, realize_robImp, realize_robOr, realize_robVar]

@[simp, grind =]
theorem realize_robinsonContraP (p q : P) (v : P → A) :
    (robinsonContraP p q).realize v =
      robEvalBin .imp
        (robEvalBin .imp (v p) (robEvalUnary .neg (v q)))
        (robEvalBin .imp (v q) (robEvalUnary .neg (v p))) := by
  simp only [robinsonContraP, realize_robImp, realize_robNeg, realize_robVar]

@[simp, grind =]
theorem realize_robinsonNotElim (p q : P) (v : P → A) :
    (robinsonNotElim p q).realize v =
      robEvalBin .imp (robEvalUnary .neg (v p)) (robEvalBin .imp (v p) (v q)) := by
  simp only [robinsonNotElim, realize_robImp, realize_robNeg, realize_robVar]

@[simp, grind =]
theorem realize_robinsonFalseElim (p : P) (v : P → A) :
    (robinsonFalseElim p).realize v = robEvalBin .imp (robEvalNull .bot) (v p) := by
  simp only [robinsonFalseElim, realize_robImp, realize_robBot, realize_robVar]

end RealizeRobinsonAxioms

/-- Modus ponens rule schema `p, p → q / q` in `robinsonLanguage`. -/
def robinsonMpRule (p q : P) : SetFmlaRule robinsonLanguage P :=
  mpRule robImpSchema p q

@[simp, grind =]
theorem robinsonMpRule_premises (p q : P) :
    (robinsonMpRule p q).premises = {robVar p, robImp (robVar p) (robVar q)} := by
  simp only [robinsonMpRule, mpRule, robImpSchema_applyBin, robVar]

@[simp, grind =]
theorem robinsonMpRule_conclusion (p q : P) :
    (robinsonMpRule p q).conclusion = robVar q :=
  rfl

/-- Robinson's 12 axiom schemas (Equations `(1)`–`(12)`). -/
def robinsonAxiomSchemas (p q r : P) : Set (SetFmlaRule robinsonLanguage P) :=
  { axiomRule (robinsonK p q),
    axiomRule (robinsonS p q r),
    axiomRule (robinsonPeirce p q),
    axiomRule (robinsonAndElimR p q),
    axiomRule (robinsonAndElimL p q),
    axiomRule (robinsonAndIntro p q),
    axiomRule (robinsonOrIntroR p q),
    axiomRule (robinsonOrIntroL p q),
    axiomRule (robinsonOrElim p q r),
    axiomRule (robinsonContraP p q),
    axiomRule (robinsonNotElim p q),
    axiomRule (robinsonFalseElim p) }

/-- Robinson's Hilbert calculus with the 12 axiom schemas `(1)`–`(12)` and modus ponens `(13)`. -/
def robinsonCalculus (p q r : P) : SetFmlaCalculus robinsonLanguage P where
  schemas := insert (robinsonMpRule p q) (robinsonAxiomSchemas p q r)

/-- Variant of Robinson's Hilbert calculus using the commuted `orelim` axiom schema (Footnote 3).
-/
def robinsonCalculusComm (p q r : P) : SetFmlaCalculus robinsonLanguage P where
  schemas := insert (robinsonMpRule p q)
    { axiomRule (robinsonK p q),
      axiomRule (robinsonS p q r),
      axiomRule (robinsonPeirce p q),
      axiomRule (robinsonAndElimR p q),
      axiomRule (robinsonAndElimL p q),
      axiomRule (robinsonAndIntro p q),
      axiomRule (robinsonOrIntroR p q),
      axiomRule (robinsonOrIntroL p q),
      axiomRule (robinsonOrElimComm p q r),
      axiomRule (robinsonContraP p q),
      axiomRule (robinsonNotElim p q),
      axiomRule (robinsonFalseElim p) }

/-- Definitional expansion of `robinsonCalculus`. -/
theorem robinsonCalculus_def (p q r : P) :
    robinsonCalculus p q r =
      ⟨insert (robinsonMpRule p q) (robinsonAxiomSchemas p q r)⟩ :=
  rfl

/-- Definitional expansion of `robinsonCalculusComm`. -/
theorem robinsonCalculusComm_def (p q r : P) :
    robinsonCalculusComm p q r =
      ⟨insert (robinsonMpRule p q)
        { axiomRule (robinsonK p q),
          axiomRule (robinsonS p q r),
          axiomRule (robinsonPeirce p q),
          axiomRule (robinsonAndElimR p q),
          axiomRule (robinsonAndElimL p q),
          axiomRule (robinsonAndIntro p q),
          axiomRule (robinsonOrIntroR p q),
          axiomRule (robinsonOrIntroL p q),
          axiomRule (robinsonOrElimComm p q r),
          axiomRule (robinsonContraP p q),
          axiomRule (robinsonNotElim p q),
          axiomRule (robinsonFalseElim p) }⟩ :=
  rfl

/-- Soundness helper for `robinsonCalculus` (or `robinsonCalculus.erase r₀`) with respect to any
normal logical matrix `M`. -/
theorem robinsonCalculus_soundForMatrix_of_subset
    {A : Type*} [robinsonLanguage.Structure A] [Nonempty A]
    (M : LogicalMatrix robinsonLanguage A) (hnorm : IsNormalMatrix robImpSchema M)
    {p q r : P} (hpq : p ≠ q)
    {S : Set (SetFmlaRule robinsonLanguage P)}
    (hsub : S ⊆ insert (robinsonMpRule p q) (robinsonAxiomSchemas p q r))
    (hK : axiomRule (robinsonK p q) ∈ S → ∀ v : P → A, (robinsonK p q).realize v ∈ M.designated)
    (hS : axiomRule (robinsonS p q r) ∈ S →
      ∀ v : P → A, (robinsonS p q r).realize v ∈ M.designated)
    (hPeirce : axiomRule (robinsonPeirce p q) ∈ S →
      ∀ v : P → A, (robinsonPeirce p q).realize v ∈ M.designated)
    (hAndElimR : axiomRule (robinsonAndElimR p q) ∈ S →
      ∀ v : P → A, (robinsonAndElimR p q).realize v ∈ M.designated)
    (hAndElimL : axiomRule (robinsonAndElimL p q) ∈ S →
      ∀ v : P → A, (robinsonAndElimL p q).realize v ∈ M.designated)
    (hAndIntro : axiomRule (robinsonAndIntro p q) ∈ S →
      ∀ v : P → A, (robinsonAndIntro p q).realize v ∈ M.designated)
    (hOrIntroR : axiomRule (robinsonOrIntroR p q) ∈ S →
      ∀ v : P → A, (robinsonOrIntroR p q).realize v ∈ M.designated)
    (hOrIntroL : axiomRule (robinsonOrIntroL p q) ∈ S →
      ∀ v : P → A, (robinsonOrIntroL p q).realize v ∈ M.designated)
    (hOrElim : axiomRule (robinsonOrElim p q r) ∈ S →
      ∀ v : P → A, (robinsonOrElim p q r).realize v ∈ M.designated)
    (hContraP : axiomRule (robinsonContraP p q) ∈ S →
      ∀ v : P → A, (robinsonContraP p q).realize v ∈ M.designated)
    (hNotElim : axiomRule (robinsonNotElim p q) ∈ S →
      ∀ v : P → A, (robinsonNotElim p q).realize v ∈ M.designated)
    (hFalseElim : axiomRule (robinsonFalseElim p) ∈ S →
      ∀ v : P → A, (robinsonFalseElim p).realize v ∈ M.designated) :
    (⟨S⟩ : SetFmlaCalculus robinsonLanguage P).SoundForMatrix M := by
  rw [SetFmlaCalculus.soundForMatrix_iff]
  intro rule hrule
  have hmem := hsub hrule
  rcases Set.mem_insert_iff.mp hmem with rfl | hax
  · exact (isNormalMatrix_iff_mpRule_sound robImpSchema M hpq).mp hnorm
  · simp only [robinsonAxiomSchemas, Set.mem_insert_iff, Set.mem_singleton_iff] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hK hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hS hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hPeirce hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hAndElimR hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hAndElimL hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hAndIntro hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hOrIntroR hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hOrIntroL hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hOrElim hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hContraP hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hNotElim hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hFalseElim hrule)

/-- Soundness helper for `robinsonCalculusComm` (with commuted `orelim`) with respect to any
normal logical matrix `M`. -/
theorem robinsonCalculusComm_soundForMatrix_of_subset
    {A : Type*} [robinsonLanguage.Structure A] [Nonempty A]
    (M : LogicalMatrix robinsonLanguage A) (hnorm : IsNormalMatrix robImpSchema M)
    {p q r : P} (hpq : p ≠ q)
    {S : Set (SetFmlaRule robinsonLanguage P)}
    (hsub : S ⊆ (robinsonCalculusComm p q r).schemas)
    (hK : axiomRule (robinsonK p q) ∈ S → ∀ v : P → A, (robinsonK p q).realize v ∈ M.designated)
    (hS : axiomRule (robinsonS p q r) ∈ S →
      ∀ v : P → A, (robinsonS p q r).realize v ∈ M.designated)
    (hPeirce : axiomRule (robinsonPeirce p q) ∈ S →
      ∀ v : P → A, (robinsonPeirce p q).realize v ∈ M.designated)
    (hAndElimR : axiomRule (robinsonAndElimR p q) ∈ S →
      ∀ v : P → A, (robinsonAndElimR p q).realize v ∈ M.designated)
    (hAndElimL : axiomRule (robinsonAndElimL p q) ∈ S →
      ∀ v : P → A, (robinsonAndElimL p q).realize v ∈ M.designated)
    (hAndIntro : axiomRule (robinsonAndIntro p q) ∈ S →
      ∀ v : P → A, (robinsonAndIntro p q).realize v ∈ M.designated)
    (hOrIntroR : axiomRule (robinsonOrIntroR p q) ∈ S →
      ∀ v : P → A, (robinsonOrIntroR p q).realize v ∈ M.designated)
    (hOrIntroL : axiomRule (robinsonOrIntroL p q) ∈ S →
      ∀ v : P → A, (robinsonOrIntroL p q).realize v ∈ M.designated)
    (hOrElimComm : axiomRule (robinsonOrElimComm p q r) ∈ S →
      ∀ v : P → A, (robinsonOrElimComm p q r).realize v ∈ M.designated)
    (hContraP : axiomRule (robinsonContraP p q) ∈ S →
      ∀ v : P → A, (robinsonContraP p q).realize v ∈ M.designated)
    (hNotElim : axiomRule (robinsonNotElim p q) ∈ S →
      ∀ v : P → A, (robinsonNotElim p q).realize v ∈ M.designated)
    (hFalseElim : axiomRule (robinsonFalseElim p) ∈ S →
      ∀ v : P → A, (robinsonFalseElim p).realize v ∈ M.designated) :
    (⟨S⟩ : SetFmlaCalculus robinsonLanguage P).SoundForMatrix M := by
  rw [SetFmlaCalculus.soundForMatrix_iff]
  intro rule hrule
  have hmem := hsub hrule
  rw [robinsonCalculusComm] at hmem
  rcases Set.mem_insert_iff.mp hmem with rfl | hax
  · exact (isNormalMatrix_iff_mpRule_sound robImpSchema M hpq).mp hnorm
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hax
    rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hK hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hS hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hPeirce hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hAndElimR hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hAndElimL hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hAndIntro hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hOrIntroR hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hOrIntroL hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hOrElimComm hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hContraP hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hNotElim hrule)
    · exact (setFmlaRel_axiomRule_iff M _).mpr (hFalseElim hrule)

end RobinsonAxioms

end RobinsonSyntax

/-! ### Meyer–Parks Implicational Language and Calculus (Addendum) -/

section MeyerParksSyntax

/-- Binary implication symbol of the purely implicational language. -/
inductive ImpBinaryOp : Type
  | imp
  deriving DecidableEq

/-- Purely implicational first-order signature with a single binary implication symbol `→`. -/
def implicationalLanguage : Language.{0, 0} where
  Functions
    | 2 => ImpBinaryOp
    | _ => Empty
  Relations _ := Empty

/-- Helper constructing an `implicationalLanguage.Structure A` from a binary implication function.
-/
@[instance_reducible]
def mkImplicationalStructure (A : Type*) (impFn : A → A → A) :
    implicationalLanguage.Structure A where
  funMap := fun {n} f x ↦ match n, f with
    | 2, .imp => impFn (x 0) (x 1)
    | 0, f => Empty.elim f
    | 1, f => Empty.elim f
    | _ + 3, f => Empty.elim f
  RelMap := fun {_} r _ ↦ Empty.elim r

/-- Evaluation of the binary implication connective in an `implicationalLanguage`-structure. -/
def impEval {A : Type*} [implicationalLanguage.Structure A] (x y : A) : A :=
  Structure.funMap (L := implicationalLanguage) (n := 2) ImpBinaryOp.imp fun i ↦ match i with
    | 0 => x
    | 1 => y

theorem impEval_mkImplicationalStructure (A : Type*) (impFn : A → A → A) (x y : A) :
    @impEval A (mkImplicationalStructure A impFn) x y = impFn x y :=
  rfl

section MeyerParksFormulas

variable {P Q : Type*}

/-- Propositional variable `p` in `implicationalLanguage`. -/
def impVar (p : P) : implicationalLanguage.Term P :=
  Term.var p

/-- Binary implication `φ → ψ` in `implicationalLanguage`. -/
def impArrow (φ ψ : implicationalLanguage.Term P) : implicationalLanguage.Term P :=
  Term.func (l := 2) ImpBinaryOp.imp fun i ↦ match i with
    | 0 => φ
    | 1 => ψ

/-- Binary implication schema `var 0 → var 1` in `implicationalLanguage`. -/
def impBinarySchema : implicationalLanguage.Term (Fin 2) :=
  impArrow (impVar 0) (impVar 1)

@[simp, grind =]
theorem subst_impVar (p : P) (σ : P → implicationalLanguage.Term Q) :
    (impVar p).subst σ = σ p :=
  rfl

@[simp, grind =]
theorem subst_impArrow (φ ψ : implicationalLanguage.Term P)
    (σ : P → implicationalLanguage.Term Q) :
    (impArrow φ ψ).subst σ = impArrow (φ.subst σ) (ψ.subst σ) :=
  congrArg (Term.func (L := implicationalLanguage) (l := 2) ImpBinaryOp.imp)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =]
theorem impBinarySchema_applyBin (φ ψ : implicationalLanguage.Term P) :
    impBinarySchema.applyBin φ ψ = impArrow φ ψ := by
  simp only [impBinarySchema, Term.applyBin_def, subst_impArrow, subst_impVar]
  rfl

@[simp, grind =]
theorem realize_impVar {A : Type*} [implicationalLanguage.Structure A] (p : P) (v : P → A) :
    (impVar p).realize v = v p :=
  rfl

@[simp, grind =]
theorem realize_impArrow {A : Type*} [implicationalLanguage.Structure A]
    (φ ψ : implicationalLanguage.Term P) (v : P → A) :
    (impArrow φ ψ).realize v = impEval (φ.realize v) (ψ.realize v) :=
  congrArg (Structure.funMap (L := implicationalLanguage) (n := 2) ImpBinaryOp.imp)
    (funext fun i ↦ by fin_cases i <;> rfl)

@[simp, grind =]
theorem evalBinOp_impBinarySchema {A : Type*} [implicationalLanguage.Structure A] (x y : A) :
    evalBinOp impBinarySchema x y = impEval x y := by
  simp only [evalBinOp_def, impBinarySchema, realize_impArrow, realize_impVar]

/-- Meyer–Parks axiom `B'` (Equation `(16)`): `(p → q) → (q → r) → p → r`. -/
def meyerParksBPrime (p q r : P) : implicationalLanguage.Term P :=
  impArrow
    (impArrow (impVar p) (impVar q))
    (impArrow (impArrow (impVar q) (impVar r)) (impArrow (impVar p) (impVar r)))

/-- Meyer–Parks axiom `W` (Equation `(17)`): `(p → p → q) → p → q`. -/
def meyerParksW (p q : P) : implicationalLanguage.Term P :=
  impArrow
    (impArrow (impVar p) (impArrow (impVar p) (impVar q)))
    (impArrow (impVar p) (impVar q))

/-- Meyer–Parks axiom `pon` (Equation `(18)`): `p → (p → q) → q`. -/
def meyerParksPon (p q : P) : implicationalLanguage.Term P :=
  impArrow (impVar p) (impArrow (impArrow (impVar p) (impVar q)) (impVar q))

/-- Meyer–Parks axiom `X` (Equation `(19)`):
`((((p → q) → q) → p) → r) → ((((q → p) → p) → q) → r) → r`. -/
def meyerParksX (p q r : P) : implicationalLanguage.Term P :=
  impArrow
    (impArrow (impArrow (impArrow (impArrow (impVar p) (impVar q)) (impVar q)) (impVar p))
      (impVar r))
    (impArrow
      (impArrow (impArrow (impArrow (impArrow (impVar q) (impVar p)) (impVar p)) (impVar q))
        (impVar r))
      (impVar r))

@[simp, grind =]
theorem realize_meyerParksBPrime {A : Type*} [implicationalLanguage.Structure A]
    (p q r : P) (v : P → A) :
    (meyerParksBPrime p q r).realize v =
      impEval
        (impEval (v p) (v q))
        (impEval (impEval (v q) (v r)) (impEval (v p) (v r))) := by
  simp only [meyerParksBPrime, realize_impArrow, realize_impVar]

@[simp, grind =]
theorem realize_meyerParksW {A : Type*} [implicationalLanguage.Structure A]
    (p q : P) (v : P → A) :
    (meyerParksW p q).realize v =
      impEval (impEval (v p) (impEval (v p) (v q))) (impEval (v p) (v q)) := by
  simp only [meyerParksW, realize_impArrow, realize_impVar]

@[simp, grind =]
theorem realize_meyerParksPon {A : Type*} [implicationalLanguage.Structure A]
    (p q : P) (v : P → A) :
    (meyerParksPon p q).realize v =
      impEval (v p) (impEval (impEval (v p) (v q)) (v q)) := by
  simp only [meyerParksPon, realize_impArrow, realize_impVar]

@[simp, grind =]
theorem realize_meyerParksX {A : Type*} [implicationalLanguage.Structure A]
    (p q r : P) (v : P → A) :
    (meyerParksX p q r).realize v =
      impEval
        (impEval (impEval (impEval (impEval (v p) (v q)) (v q)) (v p)) (v r))
        (impEval (impEval (impEval (impEval (impEval (v q) (v p)) (v p)) (v q)) (v r)) (v r)) := by
  simp only [meyerParksX, realize_impArrow, realize_impVar]

/-- Modus ponens rule schema `p, p → q / q` in `implicationalLanguage`. -/
def impMpRule (p q : P) : SetFmlaRule implicationalLanguage P :=
  mpRule impBinarySchema p q

@[simp, grind =]
theorem impMpRule_premises (p q : P) :
    (impMpRule p q).premises = {impVar p, impArrow (impVar p) (impVar q)} := by
  simp only [impMpRule, mpRule, impBinarySchema_applyBin, impVar]

@[simp, grind =]
theorem impMpRule_conclusion (p q : P) :
    (impMpRule p q).conclusion = impVar q :=
  rfl

/-- Full Meyer–Parks implicational Hilbert calculus `{B', W, pon, X, mp}`. -/
def meyerParksCalculus (p q r : P) : SetFmlaCalculus implicationalLanguage P where
  schemas :=
    { impMpRule p q,
      axiomRule (meyerParksBPrime p q r),
      axiomRule (meyerParksW p q),
      axiomRule (meyerParksPon p q),
      axiomRule (meyerParksX p q r) }

/-- Meyer–Parks implicational calculus `{W, pon, X, mp}` without axiom `B'`. -/
def meyerParksWithoutBPrimeCalculus (p q r : P) : SetFmlaCalculus implicationalLanguage P where
  schemas :=
    { impMpRule p q,
      axiomRule (meyerParksW p q),
      axiomRule (meyerParksPon p q),
      axiomRule (meyerParksX p q r) }

/-- Definitional expansion of `meyerParksCalculus`. -/
theorem meyerParksCalculus_def (p q r : P) :
    meyerParksCalculus p q r =
      ⟨{ impMpRule p q,
         axiomRule (meyerParksBPrime p q r),
         axiomRule (meyerParksW p q),
         axiomRule (meyerParksPon p q),
         axiomRule (meyerParksX p q r) }⟩ :=
  rfl

/-- Definitional expansion of `meyerParksWithoutBPrimeCalculus`. -/
theorem meyerParksWithoutBPrimeCalculus_def (p q r : P) :
    meyerParksWithoutBPrimeCalculus p q r =
      ⟨{ impMpRule p q,
         axiomRule (meyerParksW p q),
         axiomRule (meyerParksPon p q),
         axiomRule (meyerParksX p q r) }⟩ :=
  rfl

/-- Soundness criterion for `meyerParksWithoutBPrimeCalculus p q r` with respect to any normal
logical matrix validating `W`, `pon`, and `X`. -/
theorem meyerParksWithoutBPrimeCalculus_soundForMatrix
    {A : Type*} [implicationalLanguage.Structure A] [Nonempty A]
    (M : LogicalMatrix implicationalLanguage A) (hnorm : IsNormalMatrix impBinarySchema M)
    {p q r : P} (hpq : p ≠ q)
    (hW : ∀ v : P → A, (meyerParksW p q).realize v ∈ M.designated)
    (hPon : ∀ v : P → A, (meyerParksPon p q).realize v ∈ M.designated)
    (hX : ∀ v : P → A, (meyerParksX p q r).realize v ∈ M.designated) :
    (meyerParksWithoutBPrimeCalculus p q r).SoundForMatrix M := by
  rw [SetFmlaCalculus.soundForMatrix_iff]
  intro rule hrule
  simp only [meyerParksWithoutBPrimeCalculus, Set.mem_insert_iff, Set.mem_singleton_iff] at hrule
  rcases hrule with rfl | rfl | rfl | rfl
  · exact (isNormalMatrix_iff_mpRule_sound impBinarySchema M hpq).mp hnorm
  · exact (setFmlaRel_axiomRule_iff M _).mpr hW
  · exact (setFmlaRel_axiomRule_iff M _).mpr hPon
  · exact (setFmlaRel_axiomRule_iff M _).mpr hX

end MeyerParksFormulas

end MeyerParksSyntax

/-! ### Classical Two-Valued Boolean Soundness Sanity Checks -/

section BooleanSanity

/-- Classical two-valued Boolean algebra structure on `robinsonLanguage`. -/
instance instRobBoolStructure : robinsonLanguage.Structure Bool :=
  mkRobinsonStructure Bool false (! ·) (fun a b ↦ !a || b) (· && ·) (· || ·)

/-- Classical two-valued logical matrix on `robinsonLanguage` with designated value `true`. -/
def robinsonBoolMatrix : LogicalMatrix robinsonLanguage Bool where
  designated := {true}

@[simp]
theorem mem_robinsonBoolMatrix_designated_iff (b : Bool) :
    b ∈ robinsonBoolMatrix.designated ↔ b = true :=
  Iff.rfl

@[simp]
theorem robBool_evalNull_bot : (robEvalNull .bot : Bool) = false := rfl

@[simp]
theorem robBool_evalUnary_neg (a : Bool) : robEvalUnary .neg a = !a := rfl

@[simp]
theorem robBool_evalBin_imp (a b : Bool) : robEvalBin .imp a b = (!a || b) := rfl

@[simp]
theorem robBool_evalBin_and (a b : Bool) : robEvalBin .and a b = (a && b) := rfl

@[simp]
theorem robBool_evalBin_or (a b : Bool) : robEvalBin .or a b = (a || b) := rfl

/-- Classical two-valued implication is normal. -/
theorem robinsonBoolMatrix_isNormal : IsNormalMatrix robImpSchema robinsonBoolMatrix := by
  simp only [isNormalMatrix_iff, mem_robinsonBoolMatrix_designated_iff, evalBinOp_robImpSchema,
    robBool_evalBin_imp]
  decide

private theorem robBool_axioms_true :
    (∀ a b : Bool, (!a || (!b || a)) = true) ∧
    (∀ a b c : Bool, (!(!a || (!b || c)) || (!(!a || b) || (!a || c))) = true) ∧
    (∀ a b : Bool, (!(!(!a || b) || a) || a) = true) ∧
    (∀ a b : Bool, (!(a && b) || a) = true) ∧
    (∀ a b : Bool, (!(a && b) || b) = true) ∧
    (∀ a b : Bool, (!a || (!b || (a && b))) = true) ∧
    (∀ a b : Bool, (!a || (a || b)) = true) ∧
    (∀ a b : Bool, (!a || (b || a)) = true) ∧
    (∀ a b c : Bool, (!(a || b) || (!(!a || c) || (!(!b || c) || c))) = true) ∧
    (∀ a b c : Bool, (!(!a || c) || (!(!b || c) || (!(a || b) || c))) = true) ∧
    (∀ a b : Bool, (!(!a || !b) || (!b || !a)) = true) ∧
    (∀ a b : Bool, (!!a || (!a || b)) = true) ∧
    (∀ a : Bool, (!false || a) = true) := by
  decide

/-- Robinson's 12-axiom Hilbert calculus is sound for classical two-valued Boolean logic. -/
theorem robinsonCalculus_soundFor_bool {P : Type*} {p q r : P} (hpq : p ≠ q) :
    (robinsonCalculus p q r).SoundForMatrix robinsonBoolMatrix := by
  have hax := robBool_axioms_true
  refine robinsonCalculus_soundForMatrix_of_subset robinsonBoolMatrix
    robinsonBoolMatrix_isNormal hpq Set.Subset.rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · intro _ v
    simp only [mem_robinsonBoolMatrix_designated_iff, realize_robinsonK, realize_robinsonS,
      realize_robinsonPeirce, realize_robinsonAndElimR, realize_robinsonAndElimL,
      realize_robinsonAndIntro, realize_robinsonOrIntroR, realize_robinsonOrIntroL,
      realize_robinsonOrElim, realize_robinsonContraP, realize_robinsonNotElim,
      realize_robinsonFalseElim, robBool_evalBin_imp, robBool_evalBin_and, robBool_evalBin_or,
      robBool_evalUnary_neg, robBool_evalNull_bot]
    first
    | exact hax.1 (v p) (v q)
    | exact hax.2.1 (v p) (v q) (v r)
    | exact hax.2.2.1 (v p) (v q)
    | exact hax.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.2.2.2.1 (v p) (v q) (v r)
    | exact hax.2.2.2.2.2.2.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.2.2.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.2.2.2.2.2.2.2 (v p)

/-- Robinson's commuted-`orelim` Hilbert calculus is sound for classical two-valued Boolean
logic. -/
theorem robinsonCalculusComm_soundFor_bool {P : Type*} {p q r : P} (hpq : p ≠ q) :
    (robinsonCalculusComm p q r).SoundForMatrix robinsonBoolMatrix := by
  have hax := robBool_axioms_true
  refine robinsonCalculusComm_soundForMatrix_of_subset robinsonBoolMatrix
    robinsonBoolMatrix_isNormal hpq Set.Subset.rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · intro _ v
    simp only [mem_robinsonBoolMatrix_designated_iff, realize_robinsonK, realize_robinsonS,
      realize_robinsonPeirce, realize_robinsonAndElimR, realize_robinsonAndElimL,
      realize_robinsonAndIntro, realize_robinsonOrIntroR, realize_robinsonOrIntroL,
      realize_robinsonOrElimComm, realize_robinsonContraP, realize_robinsonNotElim,
      realize_robinsonFalseElim, robBool_evalBin_imp, robBool_evalBin_and, robBool_evalBin_or,
      robBool_evalUnary_neg, robBool_evalNull_bot]
    first
    | exact hax.1 (v p) (v q)
    | exact hax.2.1 (v p) (v q) (v r)
    | exact hax.2.2.1 (v p) (v q)
    | exact hax.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.2.2.2.2.1 (v p) (v q) (v r)
    | exact hax.2.2.2.2.2.2.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.2.2.2.2.2.2.1 (v p) (v q)
    | exact hax.2.2.2.2.2.2.2.2.2.2.2.2 (v p)

/-- Classical two-valued Boolean algebra structure on `implicationalLanguage`. -/
instance instMPBoolStructure : implicationalLanguage.Structure Bool :=
  mkImplicationalStructure Bool (fun a b ↦ !a || b)

/-- Classical two-valued logical matrix on `implicationalLanguage` with designated value `true`. -/
def meyerParksBoolMatrix : LogicalMatrix implicationalLanguage Bool where
  designated := {true}

@[simp]
theorem mem_meyerParksBoolMatrix_designated_iff (b : Bool) :
    b ∈ meyerParksBoolMatrix.designated ↔ b = true :=
  Iff.rfl

@[simp]
theorem mpBool_impEval (a b : Bool) : impEval a b = (!a || b) := rfl

private theorem mpBool_axioms_true :
    (∀ a b c : Bool, (!(!a || b) || (!(!b || c) || (!a || c))) = true) ∧
    (∀ a b : Bool, (!(!a || (!a || b)) || (!a || b)) = true) ∧
    (∀ a b : Bool, (!a || (!(!a || b) || b)) = true) ∧
    (∀ a b c : Bool,
      (!(!(!(!(!a || b) || b) || a) || c) ||
        (!(!(!(!(!b || a) || a) || b) || c) || c)) = true) := by
  decide

/-- Meyer–Parks implicational Hilbert calculus `{B', W, pon, X, mp}` is sound for classical
two-valued Boolean logic. -/
theorem meyerParksCalculus_soundFor_bool {P : Type*} {p q r : P} (hpq : p ≠ q) :
    (meyerParksCalculus p q r).SoundForMatrix meyerParksBoolMatrix := by
  have hnorm : IsNormalMatrix impBinarySchema meyerParksBoolMatrix := by
    simp only [isNormalMatrix_iff, mem_meyerParksBoolMatrix_designated_iff,
      evalBinOp_impBinarySchema, mpBool_impEval]
    decide
  have hax := mpBool_axioms_true
  rw [SetFmlaCalculus.soundForMatrix_iff]
  intro rule hrule
  simp only [meyerParksCalculus, Set.mem_insert_iff, Set.mem_singleton_iff] at hrule
  rcases hrule with rfl | rfl | rfl | rfl | rfl
  · exact (isNormalMatrix_iff_mpRule_sound impBinarySchema meyerParksBoolMatrix hpq).mp hnorm
  · rw [setFmlaRel_axiomRule_iff]
    intro v
    simp only [mem_meyerParksBoolMatrix_designated_iff, realize_meyerParksBPrime, mpBool_impEval]
    exact hax.1 (v p) (v q) (v r)
  · rw [setFmlaRel_axiomRule_iff]
    intro v
    simp only [mem_meyerParksBoolMatrix_designated_iff, realize_meyerParksW, mpBool_impEval]
    exact hax.2.1 (v p) (v q)
  · rw [setFmlaRel_axiomRule_iff]
    intro v
    simp only [mem_meyerParksBoolMatrix_designated_iff, realize_meyerParksPon, mpBool_impEval]
    exact hax.2.2.1 (v p) (v q)
  · rw [setFmlaRel_axiomRule_iff]
    intro v
    simp only [mem_meyerParksBoolMatrix_designated_iff, realize_meyerParksX, mpBool_impEval]
    exact hax.2.2.2 (v p) (v q) (v r)

end BooleanSanity

end Papers.arxiv_2109_14745

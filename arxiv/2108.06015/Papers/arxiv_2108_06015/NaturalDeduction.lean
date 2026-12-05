module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alrubyli, Yazeed, "Natural Deduction
   Calculus for First-Order Logic", arXiv:2108.06015 (v1), https://arxiv.org/abs/2108.06015.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Decidability.ProofSystem

/-!
# Natural Deduction Calculus for First-Order Logic: Syntax, Inference Rules, and Substitution

This module formalizes the syntax of logical connectives, quantifiers, the Fitch/Gentzen natural
deduction calculus for first-order logic, derived rules, finite support (syntactic compactness),
and syntactic constant-to-variable substitution from Section 2 of Yazeed Alrubyli, *Natural
Deduction Calculus for First-Order Logic* (`arXiv:2108.06015v1`).

All formulas and theories are modeled directly on Mathlib's canonical first-order logic carriers
`FirstOrder.Language.BoundedFormula Empty n`, `FirstOrder.Language.Sentence`, and
`FirstOrder.Language.Theory`, reusing `FirstOrder.Language.BoundedFormula.substIdxLast` from
`PaperLib.ModelTheory.Decidability.ProofSystem`.

## Main declarations

- `Papers.arxiv_2108_06015.conjList`, `Papers.arxiv_2108_06015.disjList`: $m$-ary conjunction
  $\phi_1 \land \dots \land \phi_m$ and $m$-ary disjunction $\phi_1 \lor \dots \lor \phi_m$ of
  first-order bounded formulas, with `realize_conjList_iff` and `realize_disjList_iff`.
- `Papers.arxiv_2108_06015.NDProvable`: the natural deduction derivability relation
  $\Gamma \vdash \varphi$ on bounded first-order formulas `L.BoundedFormula Empty n` with
  constructors for premises and all 15 inference rules of Section 2.3 ($\lnot\mathrm{I}$,
  $\lnot\mathrm{E}$, $\land\mathrm{I}$, $\land\mathrm{E}$, $\lor\mathrm{I}$, $\lor\mathrm{E}$,
  $\to\mathrm{I}$, $\to\mathrm{E}$, $\leftrightarrow\mathrm{I}$, $\leftrightarrow\mathrm{E}$,
  $\forall\mathrm{I}$, $\forall\mathrm{E}$, $\exists\mathrm{I}$, $\exists\mathrm{E}$, and
  Reiteration), plus non-empty domain universal instantiation, variable-scope weakening, and
  first-order equality rules.
- `Papers.arxiv_2108_06015.NDSentenceProvable`: specialization of `NDProvable` to first-order
  theories `Γ : L.Theory` and sentences `φ : L.Sentence`.
- `Papers.arxiv_2108_06015.NDProvable.exists_finset`,
  `Papers.arxiv_2108_06015.NDProvable.of_forall_provable`: syntactic finite support and general
  cut / transitivity of natural deduction derivations.
- `Papers.arxiv_2108_06015.ConstToVarMap`,
  `Papers.arxiv_2108_06015.NDProvable.mapConstToVar`,
  `Papers.arxiv_2108_06015.NDProvable.mapLHom`: syntactic translation of natural deduction
  derivations along language morphisms and constant-to-variable replacements.

## Source correspondence

- `10593301.tex` (`arXiv:2108.06015v1`):
  - Section 2, Table 1 (`\label{tbl:connectives}`, lines 121–138),
    and Table 2 (`\label{tbl:quantifiers}`, lines 141–153): `conjList`, `disjList`,
    `realize_conjList_iff`, `realize_disjList_iff`.
  - Section 2.3 (`\label{section:IR}`, lines 155–387): `NDProvable`, `NDSentenceProvable`,
    `NDProvable.conjListIntro`, `NDProvable.conjListElim`, `NDProvable.disjListIntro`,
    `NDProvable.disjListElim`, `NDProvable.iffImpLeft`, `NDProvable.iffImpRight`,
    `NDProvable.reiterateSubproof`, `NDProvable.byContra`, `NDProvable.imp_iff_insert`.

## Formalization Notes

None.
-/

@[expose] public section

universe u u' v v' w

namespace Papers.arxiv_2108_06015

open FirstOrder FirstOrder.Language

/-! ### 1. Logical Connectives, Quantifiers, and Finite Conjunctions / Disjunctions -/

section ConnectivesAndQuantifiers

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}

/-- Right-nested $m$-ary conjunction $\phi_1 \land \dots \land \phi_m$ of a list of bounded
first-order formulas, defaulting to $\top$ on the empty list. -/
def conjList (φs : List (L.BoundedFormula Empty n)) : L.BoundedFormula Empty n :=
  φs.foldr (· ⊓ ·) ⊤

/-- Definitional unfolding of `conjList`. -/
theorem conjList_def (φs : List (L.BoundedFormula Empty n)) :
    conjList φs = φs.foldr (· ⊓ ·) ⊤ := rfl

@[simp, grind =]
theorem conjList_nil : conjList ([] : List (L.BoundedFormula Empty n)) = ⊤ := rfl

@[simp, grind =]
theorem conjList_cons (φ : L.BoundedFormula Empty n) (φs : List (L.BoundedFormula Empty n)) :
    conjList (φ :: φs) = φ ⊓ conjList φs := rfl

/-- An $m$-ary conjunction `conjList φs` holds if and only if every member of `φs` holds. -/
@[simp, grind =]
theorem realize_conjList_iff (φs : List (L.BoundedFormula Empty n)) (xs : Fin n → M) :
    (conjList φs).Realize Empty.elim xs ↔ ∀ φ ∈ φs, φ.Realize Empty.elim xs := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

/-- Right-nested $m$-ary disjunction $\phi_1 \lor \dots \lor \phi_m$ of a list of bounded
first-order formulas, defaulting to $\bot$ on the empty list. -/
def disjList (φs : List (L.BoundedFormula Empty n)) : L.BoundedFormula Empty n :=
  φs.foldr (· ⊔ ·) ⊥

/-- Definitional unfolding of `disjList`. -/
theorem disjList_def (φs : List (L.BoundedFormula Empty n)) :
    disjList φs = φs.foldr (· ⊔ ·) ⊥ := rfl

@[simp, grind =]
theorem disjList_nil : disjList ([] : List (L.BoundedFormula Empty n)) = ⊥ := rfl

@[simp, grind =]
theorem disjList_cons (φ : L.BoundedFormula Empty n) (φs : List (L.BoundedFormula Empty n)) :
    disjList (φ :: φs) = φ ⊔ disjList φs := rfl

/-- An $m$-ary disjunction `disjList φs` holds if and only if at least one member of `φs` holds. -/
@[simp, grind =]
theorem realize_disjList_iff (φs : List (L.BoundedFormula Empty n)) (xs : Fin n → M) :
    (disjList φs).Realize Empty.elim xs ↔ ∃ φ ∈ φs, φ.Realize Empty.elim xs := by
  induction φs with
  | nil => simp
  | cons φ φs ih => simp [ih]

end ConnectivesAndQuantifiers

/-! ### 2. Natural Deduction Calculus for First-Order Logic -/

section Calculus

variable {L : Language.{u, v}}

/-- Natural deduction derivability $\Gamma \vdash \varphi$ for first-order bounded formulas
`φ : L.BoundedFormula Empty n` from an assumption set `Γ : Set (L.BoundedFormula Empty n)`.

The constructors directly encode premise lookup, the 15 natural deduction inference rules of
Sections 2.3 and 3.1 ($\lnot\mathrm{I}$, $\lnot\mathrm{E}$, $\land\mathrm{I}$,
$\land\mathrm{E}_1$, $\land\mathrm{E}_2$, $\lor\mathrm{I}_1$, $\lor\mathrm{I}_2$,
$\lor\mathrm{E}$, $\to\mathrm{I}$, $\to\mathrm{E}$, $\leftrightarrow\mathrm{I}$,
$\leftrightarrow\mathrm{E}_1$, $\leftrightarrow\mathrm{E}_2$, $\forall\mathrm{I}$,
$\forall\mathrm{E}$, $\exists\mathrm{I}$, $\exists\mathrm{E}$, and Reiteration), non-empty domain
universal instantiation, variable-scope weakening, and the standard first-order equality rules. -/
inductive NDProvable {L : Language.{u, v}} :
    ∀ {n : ℕ}, Set (L.BoundedFormula Empty n) → L.BoundedFormula Empty n → Prop
  /-- Premise / assumption rule: any formula $\varphi \in \Gamma$ is derivable from $\Gamma$. -/
  | premise {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {φ : L.BoundedFormula Empty n}
      (h : φ ∈ Γ) : NDProvable Γ φ
  /-- Case 1 — Negation Introduction ($\lnot\mathrm{I}$, reductio ad absurdum): if assuming $\alpha$
  in a subproof leads to $\bot$, then $\Gamma \vdash \lnot\alpha$. -/
  | notIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α : L.BoundedFormula Empty n}
      (h : NDProvable (insert α Γ) ⊥) : NDProvable Γ α.not
  /-- Case 2 — Negation Elimination ($\lnot\mathrm{E}$, double negation elimination): from
  $\Gamma \vdash \lnot\lnot\alpha$, infer $\Gamma \vdash \alpha$. -/
  | notElim {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α : L.BoundedFormula Empty n}
      (h : NDProvable Γ α.not.not) : NDProvable Γ α
  /-- Case 3 — Conjunction Introduction ($\land\mathrm{I}$): from $\Gamma \vdash \alpha$ and
  $\Gamma \vdash \phi$, infer $\Gamma \vdash \alpha \land \phi$. -/
  | andIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α φ : L.BoundedFormula Empty n}
      (h₁ : NDProvable Γ α) (h₂ : NDProvable Γ φ) : NDProvable Γ (α ⊓ φ)
  /-- Case 4a — Left Conjunction Elimination ($\land\mathrm{E}$): from
  $\Gamma \vdash \alpha \land \phi$, infer $\Gamma \vdash \alpha$. -/
  | andElimLeft {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α φ : L.BoundedFormula Empty n}
      (h : NDProvable Γ (α ⊓ φ)) : NDProvable Γ α
  /-- Case 4b — Right Conjunction Elimination ($\land\mathrm{E}$): from
  $\Gamma \vdash \alpha \land \phi$, infer $\Gamma \vdash \phi$. -/
  | andElimRight {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α φ : L.BoundedFormula Empty n}
      (h : NDProvable Γ (α ⊓ φ)) : NDProvable Γ φ
  /-- Case 5a — Left Disjunction Introduction ($\lor\mathrm{I}$): from $\Gamma \vdash \alpha$,
  infer $\Gamma \vdash \alpha \lor \phi$. -/
  | orIntroLeft {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α : L.BoundedFormula Empty n}
      (φ : L.BoundedFormula Empty n) (h : NDProvable Γ α) : NDProvable Γ (α ⊔ φ)
  /-- Case 5b — Right Disjunction Introduction ($\lor\mathrm{I}$): from $\Gamma \vdash \phi$,
  infer $\Gamma \vdash \alpha \lor \phi$. -/
  | orIntroRight {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} (α : L.BoundedFormula Empty n)
      {φ : L.BoundedFormula Empty n} (h : NDProvable Γ φ) : NDProvable Γ (α ⊔ φ)
  /-- Case 6 — Disjunction Elimination ($\lor\mathrm{E}$): from $\Gamma \vdash \alpha \lor \phi$,
  $\Gamma \vdash \alpha \to \psi$, and $\Gamma \vdash \phi \to \psi$, infer $\Gamma \vdash \psi$. -/
  | orElim {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α φ ψ : L.BoundedFormula Empty n}
      (h₁ : NDProvable Γ (α ⊔ φ)) (h₂ : NDProvable Γ (α ⟹ ψ)) (h₃ : NDProvable Γ (φ ⟹ ψ)) :
      NDProvable Γ ψ
  /-- Case 7 — Conditional Introduction ($\to\mathrm{I}$): if a subproof assuming $\alpha$ derives
  $\phi$, then $\Gamma \vdash \alpha \to \phi$. -/
  | impIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α φ : L.BoundedFormula Empty n}
      (h : NDProvable (insert α Γ) φ) : NDProvable Γ (α ⟹ φ)
  /-- Case 8 — Conditional Elimination ($\to\mathrm{E}$, Modus Ponens): from
  $\Gamma \vdash \alpha \to \phi$ and $\Gamma \vdash \alpha$, infer $\Gamma \vdash \phi$. -/
  | impElim {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α φ : L.BoundedFormula Empty n}
      (h₁ : NDProvable Γ (α ⟹ φ)) (h₂ : NDProvable Γ α) : NDProvable Γ φ
  /-- Case 9 — Biconditional Introduction ($\leftrightarrow\mathrm{I}$): from
  $\Gamma \vdash \alpha \to \phi$ and $\Gamma \vdash \phi \to \alpha$, infer
  $\Gamma \vdash \alpha \leftrightarrow \phi$. -/
  | iffIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α φ : L.BoundedFormula Empty n}
      (h₁ : NDProvable Γ (α ⟹ φ)) (h₂ : NDProvable Γ (φ ⟹ α)) : NDProvable Γ (α.iff φ)
  /-- Case 10a — Forward Biconditional Elimination ($\leftrightarrow\mathrm{E}$): from
  $\Gamma \vdash \alpha \leftrightarrow \phi$ and $\Gamma \vdash \alpha$, infer
  $\Gamma \vdash \phi$. -/
  | iffElimLeft {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α φ : L.BoundedFormula Empty n}
      (h₁ : NDProvable Γ (α.iff φ)) (h₂ : NDProvable Γ α) : NDProvable Γ φ
  /-- Case 10b — Backward Biconditional Elimination ($\leftrightarrow\mathrm{E}$): from
  $\Gamma \vdash \alpha \leftrightarrow \phi$ and $\Gamma \vdash \phi$, infer
  $\Gamma \vdash \alpha$. -/
  | iffElimRight {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {α φ : L.BoundedFormula Empty n}
      (h₁ : NDProvable Γ (α.iff φ)) (h₂ : NDProvable Γ φ) : NDProvable Γ α
  /-- Case 11 — Universal Introduction ($\forall\mathrm{I}$, Universal Generalization): if
  $\phi(x)$ is derivable from $\Gamma$ with $x$ not free in any formula of $\Gamma$ (modeled by
  lifting $\Gamma$ along `BoundedFormula.liftAt 1 n`), then $\Gamma \vdash \forall x\,\phi(x)$. -/
  | allIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {φ : L.BoundedFormula Empty (n + 1)}
      (h : NDProvable (BoundedFormula.liftAt 1 n '' Γ) φ) : NDProvable Γ φ.all
  /-- Case 12 — Universal Elimination ($\forall\mathrm{E}$, Universal Instantiation): from
  $\Gamma \vdash \forall x\,\phi(x)$, infer $\Gamma \vdash \phi[t/x]$ for any term $t$ free for
  $x$. -/
  | allElim {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {φ : L.BoundedFormula Empty (n + 1)}
      (t : L.Term (Empty ⊕ Fin n)) (h : NDProvable Γ φ.all) : NDProvable Γ (φ.substIdxLast t)
  /-- Non-empty universe instantiation: from $\Gamma \vdash \forall x\,\phi$ where $x$ does not
  occur free in $\phi$, infer $\Gamma \vdash \phi$. -/
  | allNonempty {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {φ : L.BoundedFormula Empty n}
      (h : NDProvable Γ (φ.liftAt 1 n).all) : NDProvable Γ φ
  /-- Case 13 — Existential Introduction ($\exists\mathrm{I}$, Existential Generalization): from
  $\Gamma \vdash \phi[t/x]$, infer $\Gamma \vdash \exists x\,\phi(x)$. -/
  | exIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {φ : L.BoundedFormula Empty (n + 1)}
      (t : L.Term (Empty ⊕ Fin n)) (h : NDProvable Γ (φ.substIdxLast t)) : NDProvable Γ φ.ex
  /-- Case 14 — Existential Elimination ($\exists\mathrm{E}$, Existential Instantiation): from
  $\Gamma \vdash \exists x\,\phi(x)$ and a subproof assuming $\phi(x)$ for a fresh variable $x$ not
  free in $\Gamma$ or $\psi$ that derives $\psi$, infer $\Gamma \vdash \psi$. -/
  | exElim {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {φ : L.BoundedFormula Empty (n + 1)}
      {ψ : L.BoundedFormula Empty n} (h₁ : NDProvable Γ φ.ex)
      (h₂ : NDProvable (insert φ (BoundedFormula.liftAt 1 n '' Γ)) (ψ.liftAt 1 n)) :
      NDProvable Γ ψ
  /-- Case 15 — Reiteration ($\mathrm{Re}$): any formula derivable in an outer context $\Gamma$ can
  be reiterated in an extended subproof context $\Gamma' \supseteq \Gamma$. -/
  | reiterate {n : ℕ} {Γ Γ' : Set (L.BoundedFormula Empty n)} {α : L.BoundedFormula Empty n}
      (hsub : Γ ⊆ Γ') (h : NDProvable Γ α) : NDProvable Γ' α
  /-- Variable-scope weakening: a derivation at bound-variable depth $n$ lifts to depth $n + 1$. -/
  | liftAt {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} {φ : L.BoundedFormula Empty n}
      (h : NDProvable Γ φ) : NDProvable (BoundedFormula.liftAt 1 n '' Γ) (φ.liftAt 1 n)
  /-- Reflexivity of first-order equality: $\Gamma \vdash t = t$. -/
  | eqRefl {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} (t : L.Term (Empty ⊕ Fin n)) :
      NDProvable Γ (t.bdEqual t)
  /-- Symmetry of first-order equality: $\Gamma \vdash t_1 = t_2 \to t_2 = t_1$. -/
  | eqSymm {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
      NDProvable Γ (t₁.bdEqual t₂ ⟹ t₂.bdEqual t₁)
  /-- Transitivity of first-order equality:
  $\Gamma \vdash t_1 = t_2 \to (t_2 = t_3 \to t_1 = t_3)$. -/
  | eqTrans {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)} (t₁ t₂ t₃ : L.Term (Empty ⊕ Fin n)) :
      NDProvable Γ (t₁.bdEqual t₂ ⟹ (t₂.bdEqual t₃ ⟹ t₁.bdEqual t₃))
  /-- Congruence of first-order equality for function symbols. -/
  | funcCong {n m : ℕ} {Γ : Set (L.BoundedFormula Empty n)} (f : L.Functions m)
      (ts₁ ts₂ : Fin m → L.Term (Empty ⊕ Fin n)) :
      NDProvable Γ ((List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).foldr BoundedFormula.imp
        ((Term.func f ts₁).bdEqual (Term.func f ts₂)))
  /-- Congruence of first-order equality for relation symbols. -/
  | relCong {n m : ℕ} {Γ : Set (L.BoundedFormula Empty n)} (R : L.Relations m)
      (ts₁ ts₂ : Fin m → L.Term (Empty ⊕ Fin n)) :
      NDProvable Γ ((List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).foldr BoundedFormula.imp
        ((BoundedFormula.rel R ts₁) ⟹ (BoundedFormula.rel R ts₂)))

/-- Sentence-level natural deduction derivability $\Gamma \vdash \varphi$ for a first-order theory
`Γ : L.Theory` and sentence `φ : L.Sentence`. -/
def NDSentenceProvable (Γ : L.Theory) (φ : L.Sentence) : Prop :=
  NDProvable Γ φ

/-- Definitional unfolding of `NDSentenceProvable`. -/
theorem ndSentenceProvable_def (Γ : L.Theory) (φ : L.Sentence) :
    NDSentenceProvable Γ φ = NDProvable Γ φ := rfl

@[simp, grind =]
theorem ndSentenceProvable_iff (Γ : L.Theory) (φ : L.Sentence) :
    NDSentenceProvable Γ φ ↔ NDProvable Γ φ := Iff.rfl

namespace NDProvable

variable {n : ℕ} {Γ Γ' : Set (L.BoundedFormula Empty n)}

/-- Monotonicity of natural deduction derivability under context inclusion. -/
theorem mono (hsub : Γ ⊆ Γ') {φ : L.BoundedFormula Empty n} (h : NDProvable Γ φ) :
    NDProvable Γ' φ :=
  .reiterate hsub h

/-- Fitch-style subproof reiteration: any formula $\alpha$ already derived in $\Gamma$ may be
reiterated inside a subproof with additional assumption $\beta$. -/
theorem reiterateSubproof (β : L.BoundedFormula Empty n) {α : L.BoundedFormula Empty n}
    (h : NDProvable Γ α) : NDProvable (insert β Γ) α :=
  .reiterate (Set.subset_insert β Γ) h

/-- Contradiction rule ($\bot$): from $\Gamma \vdash \alpha$ and $\Gamma \vdash \lnot\alpha$, infer
$\Gamma \vdash \bot$. -/
theorem botIntro {α : L.BoundedFormula Empty n} (h₁ : NDProvable Γ α)
    (h₂ : NDProvable Γ α.not) : NDProvable Γ ⊥ :=
  .impElim h₂ h₁

/-- Ex falso quodlibet: from $\Gamma \vdash \bot$, infer $\Gamma \vdash \alpha$. -/
theorem exFalso {α : L.BoundedFormula Empty n} (h : NDProvable Γ ⊥) : NDProvable Γ α :=
  .notElim (.notIntro (reiterateSubproof α.not h))

/-- Indirect proof (proof by contradiction): if assuming $\lnot\alpha$ in a subproof derives
$\bot$, then $\Gamma \vdash \alpha$. -/
theorem byContra {α : L.BoundedFormula Empty n} (h : NDProvable (insert α.not Γ) ⊥) :
    NDProvable Γ α :=
  .notElim (.notIntro h)

/-- Truth introduction: $\Gamma \vdash \top$. -/
theorem topIntro : NDProvable Γ (⊤ : L.BoundedFormula Empty n) :=
  .impIntro (.premise (Set.mem_insert ⊥ Γ))

/-- Law of Excluded Middle derived in classical natural deduction: $\Gamma \vdash \alpha \lor
\lnot\alpha$. -/
theorem em (α : L.BoundedFormula Empty n) : NDProvable Γ (α ⊔ α.not) := by
  refine byContra ?_
  have hnotα : NDProvable (insert (α ⊔ α.not).not Γ) α.not :=
    .notIntro (.botIntro (.orIntroLeft α.not (.premise (Set.mem_insert α _)))
      (reiterateSubproof α (.premise (Set.mem_insert _ _))))
  exact .botIntro (.orIntroRight α hnotα) (.premise (Set.mem_insert _ _))

/-- Forward implication extraction from a biconditional ($\leftrightarrow\mathrm{E}$): from
$\Gamma \vdash \alpha \leftrightarrow \phi$, infer $\Gamma \vdash \alpha \to \phi$. -/
theorem iffImpLeft {α φ : L.BoundedFormula Empty n} (h : NDProvable Γ (α.iff φ)) :
    NDProvable Γ (α ⟹ φ) :=
  .andElimLeft h

/-- Backward implication extraction from a biconditional ($\leftrightarrow\mathrm{E}$): from
$\Gamma \vdash \alpha \leftrightarrow \phi$, infer $\Gamma \vdash \phi \to \alpha$. -/
theorem iffImpRight {α φ : L.BoundedFormula Empty n} (h : NDProvable Γ (α.iff φ)) :
    NDProvable Γ (φ ⟹ α) :=
  .andElimRight h

/-- Disjunction elimination with Fitch subproofs: from $\Gamma \vdash \alpha \lor \phi$,
$\text{insert }\alpha\,\Gamma \vdash \psi$, and $\text{insert }\phi\,\Gamma \vdash \psi$, infer
$\Gamma \vdash \psi$. -/
theorem orElimSubproof {α φ ψ : L.BoundedFormula Empty n} (h₁ : NDProvable Γ (α ⊔ φ))
    (h₂ : NDProvable (insert α Γ) ψ) (h₃ : NDProvable (insert φ Γ) ψ) :
    NDProvable Γ ψ :=
  .orElim h₁ (.impIntro h₂) (.impIntro h₃)

/-- Biconditional introduction with Fitch subproofs: from
$\text{insert }\alpha\,\Gamma \vdash \phi$ and $\text{insert }\phi\,\Gamma \vdash \alpha$, infer
$\Gamma \vdash \alpha \leftrightarrow \phi$. -/
theorem iffIntroSubproof {α φ : L.BoundedFormula Empty n}
    (h₁ : NDProvable (insert α Γ) φ) (h₂ : NDProvable (insert φ Γ) α) :
    NDProvable Γ (α.iff φ) :=
  .iffIntro (.impIntro h₁) (.impIntro h₂)

/-- The Deduction Theorem for natural deduction: $\Gamma \vdash \alpha \to \phi$ if and only if
$\text{insert }\alpha\,\Gamma \vdash \phi$. -/
theorem imp_iff_insert (Γ : Set (L.BoundedFormula Empty n)) (α φ : L.BoundedFormula Empty n) :
    NDProvable Γ (α ⟹ φ) ↔ NDProvable (insert α Γ) φ :=
  ⟨fun h ↦ .impElim (reiterateSubproof α h) (.premise (Set.mem_insert α Γ)), .impIntro⟩

/-- Cut / lemma discharge rule: if $\Gamma \vdash \alpha$ and
$\text{insert }\alpha\,\Gamma \vdash \phi$, then $\Gamma \vdash \phi$. -/
theorem cut {α φ : L.BoundedFormula Empty n} (h₁ : NDProvable Γ α)
    (h₂ : NDProvable (insert α Γ) φ) : NDProvable Γ φ :=
  .impElim (.impIntro h₂) h₁

/-- $m$-ary Conjunction Introduction ($\land\mathrm{I}$): if $\Gamma \vdash \phi$ for every
$\phi \in \phi s$, then $\Gamma \vdash \phi_1 \land \dots \land \phi_m$. -/
theorem conjListIntro {φs : List (L.BoundedFormula Empty n)}
    (h : ∀ φ ∈ φs, NDProvable Γ φ) : NDProvable Γ (conjList φs) := by
  induction φs with
  | nil => exact topIntro
  | cons φ φs ih =>
    exact .andIntro (h φ List.mem_cons_self)
      (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

/-- $m$-ary Conjunction Elimination ($\land\mathrm{E}$): from
$\Gamma \vdash \phi_1 \land \dots \land \phi_m$, infer $\Gamma \vdash \phi_i$ for any member
$\phi_i \in \phi s$. -/
theorem conjListElim {φs : List (L.BoundedFormula Empty n)} {φ : L.BoundedFormula Empty n}
    (h : NDProvable Γ (conjList φs)) (hmem : φ ∈ φs) : NDProvable Γ φ := by
  induction φs with
  | nil => cases hmem
  | cons ψ φs ih =>
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · exact .andElimLeft h
    · exact ih (.andElimRight h) hmem'

/-- $m$-ary Disjunction Introduction ($\lor\mathrm{I}$): from $\Gamma \vdash \phi_i$ for some member
$\phi_i \in \phi s$, infer $\Gamma \vdash \phi_1 \lor \dots \lor \phi_m$. -/
theorem disjListIntro {φs : List (L.BoundedFormula Empty n)} {φ : L.BoundedFormula Empty n}
    (hmem : φ ∈ φs) (h : NDProvable Γ φ) : NDProvable Γ (disjList φs) := by
  induction φs with
  | nil => cases hmem
  | cons ψ φs ih =>
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · exact .orIntroLeft (disjList φs) h
    · exact .orIntroRight ψ (ih hmem')

/-- $m$-ary Disjunction Elimination ($\lor\mathrm{E}$): from
$\Gamma \vdash \phi_1 \lor \dots \lor \phi_m$ and $\Gamma \vdash \phi_i \to \psi$ for every
$\phi_i \in \phi s$, infer $\Gamma \vdash \psi$. -/
theorem disjListElim {φs : List (L.BoundedFormula Empty n)} {ψ : L.BoundedFormula Empty n}
    (hdisj : NDProvable Γ (disjList φs)) (himp : ∀ φ ∈ φs, NDProvable Γ (φ ⟹ ψ)) :
    NDProvable Γ ψ := by
  induction φs generalizing Γ with
  | nil => exact exFalso hdisj
  | cons φ φs ih =>
    have htail : NDProvable Γ (disjList φs ⟹ ψ) := by
      refine .impIntro ?_
      exact ih (.premise (Set.mem_insert (disjList φs) Γ)) fun χ hχ ↦
        reiterateSubproof (disjList φs) (himp χ (List.mem_cons_of_mem φ hχ))
    exact .orElim hdisj (himp φ List.mem_cons_self) htail

end NDProvable

end Calculus

/-! ### 3. De Bruijn Substitution Helper and Finite Support of Derivations -/

section FiniteSupport

variable {L : Language.{u, v}}

private lemma substIdx_liftAt_term {m n : ℕ} (hk : m + 1 ≤ n)
    (t : L.Term (Empty ⊕ Fin n)) :
    (t.liftAt 1 m).substIdx hk (Term.var (.inr (Fin.last m))) = t := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simp only [Term.liftAt, Term.relabel, Sum.map_inr]
      have hi := i.isLt
      by_cases hlt : i.val < m
      · have hlt' : (Fin.castAdd 1 i).val < m + 1 := by simp; omega
        simp only [hlt, ↓reduceIte, Term.substIdx_var_inr, hlt', ↓reduceDIte]
        rfl
      · by_cases heq : i.val = m
        · have h2 : (Fin.addNat i 1).val = m + 1 := by simp; omega
          simp only [hlt, ↓reduceIte, Term.substIdx_var_inr, h2, lt_irrefl, ↓reduceDIte]
          change Term.var (Sum.inr (Fin.castLE hk (Fin.last m))) = Term.var (Sum.inr i)
          congr 2; exact Fin.ext (by simp [heq])
        · have h1 : ¬ ((Fin.addNat i 1).val < m + 1) := by simp; omega
          have h2 : ¬ ((Fin.addNat i 1).val = m + 1) := by simp; omega
          simp only [hlt, ↓reduceIte, Term.substIdx_var_inr, h1, h2, ↓reduceDIte]
          congr 2
  | func f ts ih =>
    simp only [Term.liftAt, Term.relabel, Term.substIdx_func]
    congr 1; ext i; exact ih i

private lemma substIdx_liftAt_formula {m : ℕ} :
    ∀ {n : ℕ} (hk : m + 1 ≤ n) (θ : L.BoundedFormula Empty n),
      (θ.liftAt 1 m).substIdx hk (Term.var (.inr (Fin.last m))) = θ := by
  intro n hk θ
  induction θ with
  | falsum =>
    simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
  | equal t₁ t₂ =>
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, BoundedFormula.substIdx_equal]
    exact congrArg₂ BoundedFormula.equal
      (substIdx_liftAt_term hk t₁) (substIdx_liftAt_term hk t₂)
  | rel R ts =>
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, BoundedFormula.substIdx_rel]
    exact congrArg (BoundedFormula.rel R) (funext fun i ↦ substIdx_liftAt_term hk (ts i))
  | imp θ₁ θ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, BoundedFormula.substIdx_imp]
    exact congrArg₂ BoundedFormula.imp (ih₁ hk) (ih₂ hk)
  | all θ ih =>
    have hcast : (θ.all).liftAt 1 m = (θ.liftAt 1 m).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [hcast, BoundedFormula.substIdx_all]
    exact congrArg BoundedFormula.all (ih (hk.trans (Nat.le_succ _)))

/-- Substituting the outermost variable `Fin.last m` back into a formula lifted by `liftAt 1 m`
recovers the original formula. -/
theorem substLast_liftAt0 {m : ℕ} (θ : L.BoundedFormula Empty (m + 1)) :
    (θ.liftAt 1 m).substIdxLast (Term.var (.inr (Fin.last m))) = θ :=
  substIdx_liftAt_formula le_rfl θ

/-- Finite support (syntactic compactness) of natural deduction derivations: if
$\Gamma \vdash \varphi$, then there exists a finite subset $F \subseteq \Gamma$ such that
$F \vdash \varphi$. -/
theorem NDProvable.exists_finset {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {φ : L.BoundedFormula Empty n} (h : NDProvable Γ φ) :
    ∃ F : Finset (L.BoundedFormula Empty n), (F : Set (L.BoundedFormula Empty n)) ⊆ Γ ∧
      NDProvable (F : Set (L.BoundedFormula Empty n)) φ := by
  classical
  induction h with
  | @premise m Δ ψ hmem =>
    exact ⟨{ψ}, by simpa using hmem, .premise (by simp)⟩
  | @notIntro m Δ α _ ih =>
    obtain ⟨F, hFsub, hF⟩ := ih
    refine ⟨F.erase α, ?_, .notIntro (hF.mono ?_)⟩
    · intro ψ hψ
      rw [Finset.mem_coe, Finset.mem_erase] at hψ
      rcases hFsub (Finset.mem_coe.2 hψ.2) with hψα | hΓ
      · exact (hψ.1 hψα).elim
      · exact hΓ
    · intro ψ hψ
      by_cases hα : ψ = α
      · rw [hα]; exact Set.mem_insert α _
      · exact Set.mem_insert_of_mem α (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hα, hψ⟩))
  | notElim _ ih =>
    obtain ⟨F, hFsub, hF⟩ := ih
    exact ⟨F, hFsub, .notElim hF⟩
  | andIntro _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hp₁⟩ := ih₁; obtain ⟨F₂, hF₂, hp₂⟩ := ih₂
    exact ⟨F₁ ∪ F₂, by simp [Set.union_subset_iff, hF₁, hF₂],
      .andIntro (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | andElimLeft _ ih =>
    obtain ⟨F, hF, hp⟩ := ih; exact ⟨F, hF, .andElimLeft hp⟩
  | andElimRight _ ih =>
    obtain ⟨F, hF, hp⟩ := ih; exact ⟨F, hF, .andElimRight hp⟩
  | orIntroLeft φ _ ih =>
    obtain ⟨F, hF, hp⟩ := ih; exact ⟨F, hF, .orIntroLeft φ hp⟩
  | orIntroRight α _ ih =>
    obtain ⟨F, hF, hp⟩ := ih; exact ⟨F, hF, .orIntroRight α hp⟩
  | orElim _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨F₁, hF₁, hp₁⟩ := ih₁
    obtain ⟨F₂, hF₂, hp₂⟩ := ih₂
    obtain ⟨F₃, hF₃, hp₃⟩ := ih₃
    refine ⟨F₁ ∪ F₂ ∪ F₃, ?_, .orElim (hp₁.mono ?_) (hp₂.mono ?_) (hp₃.mono ?_)⟩
    · simp [Set.union_subset_iff, hF₁, hF₂, hF₃]
    · intro x hx; simp [hx]
    · intro x hx; simp [hx]
    · intro x hx; simp [hx]
  | @impIntro m Δ α ψ _ ih =>
    obtain ⟨F, hFsub, hF⟩ := ih
    refine ⟨F.erase α, ?_, .impIntro (hF.mono ?_)⟩
    · intro χ hχ
      rw [Finset.mem_coe, Finset.mem_erase] at hχ
      rcases hFsub (Finset.mem_coe.2 hχ.2) with hχα | hΓ
      · exact (hχ.1 hχα).elim
      · exact hΓ
    · intro χ hχ
      by_cases hα : χ = α
      · rw [hα]; exact Set.mem_insert α _
      · exact Set.mem_insert_of_mem α (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hα, hχ⟩))
  | impElim _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hp₁⟩ := ih₁; obtain ⟨F₂, hF₂, hp₂⟩ := ih₂
    exact ⟨F₁ ∪ F₂, by simp [Set.union_subset_iff, hF₁, hF₂],
      .impElim (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | iffIntro _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hp₁⟩ := ih₁; obtain ⟨F₂, hF₂, hp₂⟩ := ih₂
    exact ⟨F₁ ∪ F₂, by simp [Set.union_subset_iff, hF₁, hF₂],
      .iffIntro (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | iffElimLeft _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hp₁⟩ := ih₁; obtain ⟨F₂, hF₂, hp₂⟩ := ih₂
    exact ⟨F₁ ∪ F₂, by simp [Set.union_subset_iff, hF₁, hF₂],
      .iffElimLeft (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | iffElimRight _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hp₁⟩ := ih₁; obtain ⟨F₂, hF₂, hp₂⟩ := ih₂
    exact ⟨F₁ ∪ F₂, by simp [Set.union_subset_iff, hF₁, hF₂],
      .iffElimRight (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | @allIntro m Δ ψ _ ih =>
    obtain ⟨F, hFsub, hF⟩ := ih
    have hex : ∀ G : Finset (L.BoundedFormula Empty (m + 1)),
        (G : Set (L.BoundedFormula Empty (m + 1))) ⊆ BoundedFormula.liftAt 1 m '' Δ →
        ∃ H : Finset (L.BoundedFormula Empty m),
          (H : Set (L.BoundedFormula Empty m)) ⊆ Δ ∧
          (G : Set (L.BoundedFormula Empty (m + 1))) ⊆
            BoundedFormula.liftAt 1 m '' (H : Set _) := by
      intro G
      induction G using Finset.induction_on with
      | empty => intro _; exact ⟨∅, by simp, by simp⟩
      | @insert a G _ ihG =>
        intro hG
        obtain ⟨H, hHΓ, hGH⟩ := ihG ((Finset.coe_subset.2 (Finset.subset_insert a G)).trans hG)
        obtain ⟨b, hbΓ, hb_eq⟩ := hG (Finset.mem_coe.2 (Finset.mem_insert_self a G))
        refine ⟨insert b H, ?_, ?_⟩
        · simp [Set.insert_subset_iff, hbΓ, hHΓ]
        · simp only [Finset.coe_insert, Set.image_insert_eq, hb_eq]
          exact Set.insert_subset_insert hGH
    obtain ⟨H, hHΓ, hFH⟩ := hex F hFsub
    exact ⟨H, hHΓ, .allIntro (hF.mono hFH)⟩
  | allElim t _ ih =>
    obtain ⟨F, hF, hp⟩ := ih; exact ⟨F, hF, .allElim t hp⟩
  | allNonempty _ ih =>
    obtain ⟨F, hF, hp⟩ := ih; exact ⟨F, hF, .allNonempty hp⟩
  | exIntro t _ ih =>
    obtain ⟨F, hF, hp⟩ := ih; exact ⟨F, hF, .exIntro t hp⟩
  | @exElim m Δ θ ψ _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁, hp₁⟩ := ih₁
    obtain ⟨F₂, hF₂, hp₂⟩ := ih₂
    have hex : ∀ G : Finset (L.BoundedFormula Empty (m + 1)),
        (G : Set (L.BoundedFormula Empty (m + 1))) ⊆ insert θ (BoundedFormula.liftAt 1 m '' Δ) →
        ∃ H : Finset (L.BoundedFormula Empty m),
          (H : Set (L.BoundedFormula Empty m)) ⊆ Δ ∧
          (G : Set (L.BoundedFormula Empty (m + 1))) ⊆
            insert θ (BoundedFormula.liftAt 1 m '' (H : Set _)) := by
      intro G
      induction G using Finset.induction_on with
      | empty => intro _; exact ⟨∅, by simp, by simp⟩
      | @insert a G _ ihG =>
        intro hG
        obtain ⟨H, hHΓ, hGH⟩ := ihG ((Finset.coe_subset.2 (Finset.subset_insert a G)).trans hG)
        rcases hG (Finset.mem_coe.2 (Finset.mem_insert_self a G)) with haθ | ⟨b, hbΓ, hb_eq⟩
        · refine ⟨H, hHΓ, ?_⟩
          rw [Finset.coe_insert, haθ]
          exact Set.insert_subset (Set.mem_insert θ _) hGH
        · refine ⟨insert b H, by simp [Set.insert_subset_iff, hbΓ, hHΓ], ?_⟩
          rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq]
          intro x hx
          rcases Set.mem_insert_iff.1 hx with hxa | hxG
          · rw [hxa, ← hb_eq]
            exact Set.mem_insert_of_mem θ (Set.mem_insert _ _)
          · rcases hGH hxG with hxθ | hxH
            · rw [hxθ]; exact Set.mem_insert θ _
            · exact Set.mem_insert_of_mem θ (Set.mem_insert_of_mem _ hxH)
    obtain ⟨H₂, hH₂Γ, hF₂H₂⟩ := hex F₂ hF₂
    refine ⟨F₁ ∪ H₂, by simp [Set.union_subset_iff, hF₁, hH₂Γ],
      .exElim (hp₁.mono (by simp)) (hp₂.mono ?_)⟩
    refine hF₂H₂.trans (Set.insert_subset_insert (Set.image_mono ?_))
    simp
  | reiterate hsub _ ih =>
    obtain ⟨F, hF, hp⟩ := ih; exact ⟨F, hF.trans hsub, hp⟩
  | @liftAt m Δ ψ _ ih =>
    obtain ⟨F, hF, hp⟩ := ih
    refine ⟨F.image (BoundedFormula.liftAt 1 m), ?_, by simpa using NDProvable.liftAt hp⟩
    rw [Finset.coe_image]
    exact Set.image_mono hF
  | eqRefl t => exact ⟨∅, by simp, .eqRefl t⟩
  | eqSymm t₁ t₂ => exact ⟨∅, by simp, .eqSymm t₁ t₂⟩
  | eqTrans t₁ t₂ t₃ => exact ⟨∅, by simp, .eqTrans t₁ t₂ t₃⟩
  | funcCong f ts₁ ts₂ => exact ⟨∅, by simp, .funcCong f ts₁ ts₂⟩
  | relCong R ts₁ ts₂ => exact ⟨∅, by simp, .relCong R ts₁ ts₂⟩

/-- General transitivity / cut for natural deduction: if $\Delta \vdash \varphi$ and
$\Gamma \vdash \psi$ for every $\psi \in \Delta$, then $\Gamma \vdash \varphi$. -/
theorem NDProvable.of_forall_provable {n : ℕ} {Γ Δ : Set (L.BoundedFormula Empty n)}
    {φ : L.BoundedFormula Empty n} (hΔ : NDProvable Δ φ) (hΓ : ∀ ψ ∈ Δ, NDProvable Γ ψ) :
    NDProvable Γ φ := by
  classical
  obtain ⟨F, hFΔ, hF⟩ := NDProvable.exists_finset hΔ
  have hfin : ∀ G : Finset (L.BoundedFormula Empty n),
      (G : Set (L.BoundedFormula Empty n)) ⊆ Δ →
      NDProvable (Γ ∪ (G : Set (L.BoundedFormula Empty n))) φ → NDProvable Γ φ := by
    intro G; induction G using Finset.induction_on with
    | empty => intro _ h0; simpa using h0
    | @insert a G _ ih =>
      intro hG h0
      apply ih ((Finset.coe_subset.2 (Finset.subset_insert a G)).trans hG)
      refine ((hΓ a (hG (Finset.mem_coe.2 (Finset.mem_insert_self a G)))).mono
        Set.subset_union_left).cut (h0.mono ?_)
      intro x hx; simp only [Finset.coe_insert, Set.union_insert] at hx; exact hx
  exact hfin F hFΔ (hF.mono Set.subset_union_right)

end FiniteSupport

/-! ### 4. Syntactic Translation Along Language Morphisms and Constant-to-Variable Substitution -/

section SyntacticTranslation

variable {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}

/-- A syntactic translation from `L₁` to `L₂` that replaces each constant of `L₁` by a term of
`L₂` in `k` free variables and maps positive-arity function symbols and relation symbols
homomorphically. Specializes to `LHom` when `k = 0`, to fresh-constant elimination when `k = 1`,
and to unfreezing `n` constants back into `n` bound variables when `k = n`. -/
structure ConstToVarMap (L₁ : Language.{u, v}) (L₂ : Language.{u', v'}) (k : ℕ) where
  /-- Replacement term in `k` bound variables for each constant symbol of `L₁`. -/
  onConst : L₁.Constants → L₂.Term (Empty ⊕ Fin k)
  /-- Translation of positive-arity function symbols of `L₁`. -/
  onFunc : ∀ {l : ℕ}, L₁.Functions (l + 1) → L₂.Functions (l + 1)
  /-- Translation of relation symbols of `L₁`. -/
  onRel : ∀ {l : ℕ}, L₁.Relations l → L₂.Relations l

namespace ConstToVarMap

/-- Action of a `ConstToVarMap` on terms, shifting the `m` bound variables of `L₁` above the `k`
newly introduced bound variables. -/
def onTerm {k m : ℕ} (F : ConstToVarMap L₁ L₂ k) :
    L₁.Term (Empty ⊕ Fin m) → L₂.Term (Empty ⊕ Fin (k + m))
  | .var (.inl e) => e.elim
  | .var (.inr i) => .var (.inr (Fin.natAdd k i))
  | .func (l := 0) c _ => (F.onConst c).relabel (Sum.map id (Fin.castAdd m))
  | .func (l := _ + 1) f ts => .func (F.onFunc f) fun i ↦ F.onTerm (ts i)

@[simp]
theorem onTerm_var_inr {k m : ℕ} (F : ConstToVarMap L₁ L₂ k) (i : Fin m) :
    F.onTerm (Term.var (.inr i)) = Term.var (.inr (Fin.natAdd k i)) := rfl

@[simp]
theorem onTerm_const {k m : ℕ} (F : ConstToVarMap L₁ L₂ k) (c : L₁.Constants)
    (ts : Fin 0 → L₁.Term (Empty ⊕ Fin m)) :
    F.onTerm (Term.func (l := 0) c ts) = (F.onConst c).relabel (Sum.map id (Fin.castAdd m)) := rfl

@[simp]
theorem onTerm_func_succ {k m l : ℕ} (F : ConstToVarMap L₁ L₂ k) (f : L₁.Functions (l + 1))
    (ts : Fin (l + 1) → L₁.Term (Empty ⊕ Fin m)) :
    F.onTerm (Term.func (l := l + 1) f ts) = Term.func (F.onFunc f) fun i ↦ F.onTerm (ts i) := rfl

/-- Action of a `ConstToVarMap` on bounded formulas, shifting `m` bound variables to `k + m`. -/
def onFormula {k : ℕ} (F : ConstToVarMap L₁ L₂ k) :
    ∀ {m : ℕ}, L₁.BoundedFormula Empty m → L₂.BoundedFormula Empty (k + m)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (F.onTerm t₁) (F.onTerm t₂)
  | _, .rel R ts => .rel (F.onRel R) fun i ↦ F.onTerm (ts i)
  | _, .imp φ₁ φ₂ => (F.onFormula φ₁).imp (F.onFormula φ₂)
  | _, .all φ => (F.onFormula φ).all

private lemma liftAt_relabel_castAdd {k d n : ℕ} (u : L₂.Term (Empty ⊕ Fin k)) :
    (u.relabel (Sum.map id (Fin.castAdd n))).liftAt 1 (k + d) =
      u.relabel (Sum.map id (Fin.castAdd (n + 1))) := by
  induction u with
  | var x =>
    rcases x with e | j
    · exact e.elim
    · have hj : j.val < k + d := lt_of_lt_of_le j.isLt (Nat.le_add_right k d)
      simp only [Term.relabel, Term.liftAt, Sum.map_inr, Fin.val_castAdd, hj, ↓reduceIte]
      rfl
  | func f ts ih =>
    simp only [Term.relabel, Term.liftAt]
    congr 1; ext i; exact ih i

/-- `onTerm` commutes with `Term.liftAt 1 d` for every cutoff `d`. -/
theorem onTerm_liftAt_gen {k : ℕ} (F : ConstToVarMap L₁ L₂ k) (d : ℕ) {n : ℕ}
    (t : L₁.Term (Empty ⊕ Fin n)) :
    F.onTerm (t.liftAt 1 d) = (F.onTerm t).liftAt 1 (k + d) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · by_cases hlt : i.val < d
      · have hlt' : k + i.val < k + d := Nat.add_lt_add_left hlt k
        simp only [Term.liftAt, Term.relabel, Sum.map_inr, hlt, ↓reduceIte, onTerm,
          Fin.val_natAdd, hlt']
        rfl
      · have hlt' : ¬ (k + i.val < k + d) := by omega
        simp only [Term.liftAt, Term.relabel, Sum.map_inr, hlt, ↓reduceIte, onTerm,
          Fin.val_natAdd, hlt']
        congr 2
  | func f ts ih =>
    rename_i l
    cases l with
    | zero =>
      simp only [Term.liftAt, Term.relabel, onTerm]
      exact (liftAt_relabel_castAdd (F.onConst f)).symm
    | succ l =>
      simp only [Term.liftAt, Term.relabel, onTerm]
      congr 1; ext i; exact ih i

/-- `onTerm` commutes with lifting at the outermost bound-variable position `m`. -/
theorem onTerm_liftAt {k m : ℕ} (F : ConstToVarMap L₁ L₂ k)
    (t : L₁.Term (Empty ⊕ Fin m)) :
    F.onTerm (t.liftAt 1 m) = (F.onTerm t).liftAt 1 (k + m) :=
  onTerm_liftAt_gen F m t

/-- `onFormula` commutes with `BoundedFormula.liftAt 1 d` for every cutoff `d`. -/
theorem onFormula_liftAt_gen {k : ℕ} (F : ConstToVarMap L₁ L₂ k) (d : ℕ) :
    ∀ {n : ℕ} (φ : L₁.BoundedFormula Empty n),
      F.onFormula (φ.liftAt 1 d) = (F.onFormula φ).liftAt 1 (k + d) := by
  intro n φ
  induction φ with
  | falsum => simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel, onFormula]
  | equal t₁ t₂ =>
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, onFormula]
    exact congrArg₂ BoundedFormula.equal (onTerm_liftAt_gen F d t₁) (onTerm_liftAt_gen F d t₂)
  | rel R ts =>
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, onFormula]
    congr 1; funext i; exact onTerm_liftAt_gen F d (ts i)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.liftAt, BoundedFormula.mapTermRel, onFormula]
    exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all φ ih =>
    have h1 : φ.all.liftAt 1 d = (φ.liftAt 1 d).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    have h2 : (F.onFormula φ).all.liftAt 1 (k + d) =
        ((F.onFormula φ).liftAt 1 (k + d)).all := by
      simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
    rw [h1, onFormula, onFormula, h2, ih]

/-- `onFormula` commutes with lifting at the outermost bound-variable position `m`. -/
theorem onFormula_liftAt {k : ℕ} (F : ConstToVarMap L₁ L₂ k) {m : ℕ}
    (φ : L₁.BoundedFormula Empty m) :
    F.onFormula (φ.liftAt 1 m) = (F.onFormula φ).liftAt 1 (k + m) :=
  onFormula_liftAt_gen F m φ

private lemma substIdx_relabel_castAdd {k j n : ℕ} (hk : j ≤ n)
    (w : L₂.Term (Empty ⊕ Fin k)) (v : L₂.Term (Empty ⊕ Fin (k + j))) :
    (w.relabel (Sum.map id (Fin.castAdd (n + 1)))).substIdx (Nat.add_le_add_left hk k) v =
      w.relabel (Sum.map id (Fin.castAdd n)) := by
  induction w with
  | var x =>
    rcases x with e | r
    · exact e.elim
    · have hr : r.val < k + j := lt_of_lt_of_le r.isLt (Nat.le_add_right k j)
      simp only [Term.relabel, Sum.map_inr, Term.substIdx_var_inr, Fin.val_castAdd, hr, ↓reduceDIte]
      rfl
  | func f ts ih =>
    simp only [Term.relabel, Term.substIdx_func]
    congr 1; ext i; exact ih i

private lemma onTerm_relabel_castLE {k j n : ℕ} (F : ConstToVarMap L₁ L₂ k) (hk : j ≤ n)
    (u : L₁.Term (Empty ⊕ Fin j)) :
    F.onTerm (u.relabel (Sum.map id (Fin.castLE hk))) =
      (F.onTerm u).relabel (Sum.map id (Fin.castLE (Nat.add_le_add_left hk k))) := by
  induction u with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simp only [Term.relabel, Sum.map_inr, onTerm]
      rfl
  | func f ts ih =>
    rename_i l
    cases l with
    | zero =>
      simp only [Term.relabel, onTerm, Term.relabel_relabel]
      congr 1; funext x; rcases x with e | r; · exact e.elim
      simp [Fin.ext_iff]
    | succ l =>
      simp only [Term.relabel, onTerm]; congr 1; ext i; exact ih i

/-- `onTerm` commutes with de Bruijn substitution `substIdx`. -/
theorem onTerm_substIdx {k j n : ℕ} (F : ConstToVarMap L₁ L₂ k) (hk : j ≤ n)
    (t : L₁.Term (Empty ⊕ Fin (n + 1))) (u : L₁.Term (Empty ⊕ Fin j)) :
    F.onTerm (t.substIdx hk u) =
      (F.onTerm t).substIdx (Nat.add_le_add_left hk k) (F.onTerm u) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · by_cases hlt : i.val < j
      · have hlt' : k + i.val < k + j := Nat.add_lt_add_left hlt k
        simp only [Term.substIdx_var_inr, hlt, ↓reduceDIte, onTerm, Fin.val_natAdd, hlt']
        rfl
      · by_cases heq : i.val = j
        · simp only [Term.substIdx_var_inr, onTerm, Fin.val_natAdd, heq, lt_irrefl, ↓reduceDIte]
          exact onTerm_relabel_castLE F hk u
        · have hlt' : ¬ (k + i.val < k + j) := by omega
          have heq' : ¬ (k + i.val = k + j) := by omega
          simp only [Term.substIdx_var_inr, hlt, heq, ↓reduceDIte, onTerm, Fin.val_natAdd,
            hlt', heq']
          congr 2; exact Fin.ext (by simp; omega)
  | func f ts ih =>
    rename_i l
    cases l with
    | zero =>
      simp only [Term.substIdx_func, onTerm]
      exact (substIdx_relabel_castAdd hk (F.onConst f) (F.onTerm u)).symm
    | succ l =>
      simp only [Term.substIdx_func, onTerm]
      congr 1; ext i; exact ih i

/-- `onFormula` commutes with de Bruijn substitution `substIdx`. -/
theorem onFormula_substIdx {k j : ℕ} (F : ConstToVarMap L₁ L₂ k) :
    ∀ {n : ℕ} (hk : j ≤ n) (φ : L₁.BoundedFormula Empty (n + 1)) (u : L₁.Term (Empty ⊕ Fin j)),
      F.onFormula (φ.substIdx hk u) =
        (F.onFormula φ).substIdx (Nat.add_le_add_left hk k) (F.onTerm u) := by
  have hgen : ∀ {m : ℕ} (φ : L₁.BoundedFormula Empty m) {n : ℕ} (hm : m = n + 1)
      (hk : j ≤ n) (u : L₁.Term (Empty ⊕ Fin j)),
      F.onFormula ((hm ▸ φ).substIdx hk u) =
        (F.onFormula (hm ▸ φ)).substIdx (Nat.add_le_add_left hk k) (F.onTerm u) := by
    intro m φ
    induction φ with
    | falsum => intro n hm hk u; subst hm; simp [BoundedFormula.substIdx_falsum, onFormula]
    | equal t₁ t₂ =>
      intro n hm hk u; subst hm
      simp only [BoundedFormula.substIdx_equal, onFormula, onTerm_substIdx]
    | rel R ts =>
      intro n hm hk u; subst hm
      simp only [BoundedFormula.substIdx_rel, onFormula]
      congr 1; funext i; exact onTerm_substIdx F hk (ts i) u
    | imp φ₁ φ₂ ih₁ ih₂ =>
      intro n hm hk u; subst hm
      simp only [BoundedFormula.substIdx_imp, onFormula, ih₁ rfl hk u, ih₂ rfl hk u]
    | all φ ih =>
      intro n hm hk u; subst hm
      simp only [BoundedFormula.substIdx_all, onFormula]
      exact congrArg BoundedFormula.all (ih rfl (hk.trans (Nat.le_succ _)) u)
  intro n hk φ u
  exact hgen φ rfl hk u

/-- `onFormula` commutes with `substLast`. -/
theorem onFormula_substLast {k m : ℕ} (F : ConstToVarMap L₁ L₂ k)
    (φ : L₁.BoundedFormula Empty (m + 1)) (u : L₁.Term (Empty ⊕ Fin m)) :
    F.onFormula (φ.substIdxLast u) = (F.onFormula φ).substIdxLast (F.onTerm u) :=
  onFormula_substIdx F le_rfl φ u

private lemma onFormula_foldr_imp {k m : ℕ} (F : ConstToVarMap L₁ L₂ k)
    (l : List (L₁.BoundedFormula Empty m)) (ψ : L₁.BoundedFormula Empty m) :
    F.onFormula (l.foldr BoundedFormula.imp ψ) =
      (l.map F.onFormula).foldr BoundedFormula.imp (F.onFormula ψ) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, List.map_cons, onFormula, ih]

/-- Every language homomorphism `ι : L₁ →ᴸ L₂` induces a `ConstToVarMap L₁ L₂ 0`. -/
def ofLHom (ι : L₁ →ᴸ L₂) : ConstToVarMap L₁ L₂ 0 where
  onConst c := Term.func (l := 0) (ι.onFunction c) ![]
  onFunc f := ι.onFunction f
  onRel R := ι.onRelation R

theorem ofLHom_onTerm (ι : L₁ →ᴸ L₂) {m : ℕ} (t : L₁.Term (Empty ⊕ Fin m)) :
    (ofLHom ι).onTerm t = (ι.onTerm t).relabel (Sum.map id (Fin.natAdd 0)) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rfl
  | func f ts ih =>
    rename_i l
    cases l with
    | zero =>
      simp only [ofLHom, onTerm, LHom.onTerm, Term.relabel]
      congr 1; funext i; exact i.elim0
    | succ l =>
      simp only [ofLHom, onTerm, LHom.onTerm, Term.relabel]
      congr 1; funext i; exact ih i

theorem ofLHom_onFormula (ι : L₁ →ᴸ L₂) {m : ℕ} (φ : L₁.BoundedFormula Empty m) :
    (ofLHom ι).onFormula φ =
      (ι.onBoundedFormula φ).castLE (Nat.zero_add m).ge := by
  have hterm : ∀ {n : ℕ} (t : L₁.Term (Empty ⊕ Fin n)),
      (ofLHom ι).onTerm t =
        (ι.onTerm t).relabel (Sum.map id (Fin.castLE (Nat.zero_add n).ge)) := by
    intro n t; rw [ofLHom_onTerm]; congr 1; funext x
    rcases x with e | i; · exact e.elim
    simp [Fin.ext_iff]
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change BoundedFormula.equal ((ofLHom ι).onTerm t₁) ((ofLHom ι).onTerm t₂) =
      BoundedFormula.equal _ _
    rw [hterm, hterm]
  | rel R ts =>
    change BoundedFormula.rel (ι.onRelation R) _ = BoundedFormula.rel (ι.onRelation R) _
    congr 1; funext i; exact hterm (ts i)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change ((ofLHom ι).onFormula φ₁).imp ((ofLHom ι).onFormula φ₂) =
      BoundedFormula.imp _ _
    rw [ih₁, ih₂]
  | all φ ih =>
    change ((ofLHom ι).onFormula φ).all = BoundedFormula.all _
    rw [ih]

theorem ofLHom_onSentence (ι : L₁ →ᴸ L₂) (σ : L₁.Sentence) :
    (ofLHom ι).onFormula σ = ι.onSentence σ := by
  change (ofLHom ι).onFormula σ = ι.onBoundedFormula σ
  simpa using ofLHom_onFormula ι σ

end ConstToVarMap

/-- Syntactic preservation of natural deduction derivations under any `ConstToVarMap F`. -/
theorem NDProvable.mapConstToVar {k : ℕ} (F : ConstToVarMap L₁ L₂ k)
    {n : ℕ} {Γ : Set (L₁.BoundedFormula Empty n)} {φ : L₁.BoundedFormula Empty n}
    (h : NDProvable Γ φ) : NDProvable (F.onFormula '' Γ) (F.onFormula φ) := by
  induction h with
  | premise hmem => exact .premise ⟨_, hmem, rfl⟩
  | notIntro _ ih =>
    refine .notIntro (ih.mono ?_)
    rintro _ ⟨ψ, hψ, rfl⟩
    rcases Set.mem_insert_iff.1 hψ with rfl | hψ'
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨ψ, hψ', rfl⟩
  | notElim _ ih => exact .notElim ih
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | andElimLeft _ ih => exact .andElimLeft ih
  | andElimRight _ ih => exact .andElimRight ih
  | orIntroLeft ψ _ ih => exact .orIntroLeft (F.onFormula ψ) ih
  | orIntroRight α _ ih => exact .orIntroRight (F.onFormula α) ih
  | orElim _ _ _ ih₁ ih₂ ih₃ => exact .orElim ih₁ ih₂ ih₃
  | impIntro _ ih =>
    refine .impIntro (ih.mono ?_)
    rintro _ ⟨ψ, hψ, rfl⟩
    rcases Set.mem_insert_iff.1 hψ with rfl | hψ'
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨ψ, hψ', rfl⟩
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | iffIntro _ _ ih₁ ih₂ => exact .iffIntro ih₁ ih₂
  | iffElimLeft _ _ ih₁ ih₂ => exact .iffElimLeft ih₁ ih₂
  | iffElimRight _ _ ih₁ ih₂ => exact .iffElimRight ih₁ ih₂
  | @allIntro m Δ ψ _ ih =>
    refine .allIntro (ih.mono ?_)
    rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    rw [F.onFormula_liftAt θ]
    exact ⟨F.onFormula θ, ⟨θ, hθ, rfl⟩, rfl⟩
  | allElim t _ ih =>
    rw [F.onFormula_substLast]
    exact .allElim (F.onTerm t) ih
  | @allNonempty m Δ ψ _ ih =>
    refine .allNonempty ?_
    rwa [ConstToVarMap.onFormula, F.onFormula_liftAt ψ] at ih
  | exIntro t _ ih =>
    rw [F.onFormula_substLast] at ih
    exact .exIntro (F.onTerm t) ih
  | @exElim m Δ θ ψ _ _ ih₁ ih₂ =>
    refine .exElim ih₁ ?_
    rw [F.onFormula_liftAt ψ] at ih₂
    refine ih₂.mono ?_
    rintro _ ⟨χ, hχ, rfl⟩
    rcases Set.mem_insert_iff.1 hχ with rfl | ⟨ξ, hξ, rfl⟩
    · exact Set.mem_insert _ _
    · rw [F.onFormula_liftAt ξ]
      exact Set.mem_insert_of_mem _ ⟨F.onFormula ξ, ⟨ξ, hξ, rfl⟩, rfl⟩
  | reiterate hsub _ ih => exact ih.mono (Set.image_mono hsub)
  | @liftAt m Δ ψ _ ih =>
    rw [F.onFormula_liftAt ψ]
    refine (NDProvable.liftAt ih).mono ?_
    rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    exact ⟨θ.liftAt 1 m, ⟨θ, hθ, rfl⟩, F.onFormula_liftAt θ⟩
  | eqRefl t => exact .eqRefl (F.onTerm t)
  | eqSymm t₁ t₂ => exact .eqSymm (F.onTerm t₁) (F.onTerm t₂)
  | eqTrans t₁ t₂ t₃ => exact .eqTrans (F.onTerm t₁) (F.onTerm t₂) (F.onTerm t₃)
  | @funcCong m l Δ f ts₁ ts₂ =>
    rw [F.onFormula_foldr_imp, List.map_ofFn]
    cases l with
    | zero =>
      simp only [List.ofFn_zero, List.foldr_nil]
      exact .eqRefl (F.onTerm (Term.func f ts₁))
    | succ l =>
      exact .funcCong (F.onFunc f) (fun i ↦ F.onTerm (ts₁ i)) (fun i ↦ F.onTerm (ts₂ i))
  | @relCong m l Δ R ts₁ ts₂ =>
    rw [F.onFormula_foldr_imp, List.map_ofFn]
    exact .relCong (F.onRel R) (fun i ↦ F.onTerm (ts₁ i)) (fun i ↦ F.onTerm (ts₂ i))

private lemma ndProvable_cast_eq {L : Language.{u, v}} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {Γ : Set (L.BoundedFormula Empty m₁)} {φ : L.BoundedFormula Empty m₁}
    (h : NDProvable Γ φ) :
    NDProvable ((BoundedFormula.castLE hm.le) '' Γ) (φ.castLE hm.le) := by
  subst hm
  simpa using h

/-- Syntactic preservation of natural deduction derivations along any language homomorphism
`ι : L₁ →ᴸ L₂`. -/
theorem NDProvable.mapLHom (ι : L₁ →ᴸ L₂) {n : ℕ} {Γ : Set (L₁.BoundedFormula Empty n)}
    {φ : L₁.BoundedFormula Empty n} (h : NDProvable Γ φ) :
    NDProvable (ι.onBoundedFormula '' Γ) (ι.onBoundedFormula φ) := by
  have hmap :=
    ndProvable_cast_eq (Nat.zero_add n) (NDProvable.mapConstToVar (ConstToVarMap.ofLHom ι) h)
  have hcast : ∀ ψ : L₁.BoundedFormula Empty n,
      ((ConstToVarMap.ofLHom ι).onFormula ψ).castLE (Nat.zero_add n).le =
        ι.onBoundedFormula ψ := by
    intro ψ
    rw [ConstToVarMap.ofLHom_onFormula, BoundedFormula.castLE_castLE, BoundedFormula.castLE_rfl]
  rw [Set.image_image] at hmap
  have himg : (fun x ↦ ((ConstToVarMap.ofLHom ι).onFormula x).castLE (Nat.zero_add n).le) '' Γ =
      ι.onBoundedFormula '' Γ := by
    ext ψ; simp [hcast]
  rw [himg, hcast] at hmap
  exact hmap

/-- Syntactic preservation of sentence-level natural deduction derivations along any language
homomorphism `ι : L₁ →ᴸ L₂`. -/
theorem NDProvable.mapLHom_sentence (ι : L₁ →ᴸ L₂) {T : L₁.Theory} {φ : L₁.Sentence}
    (h : NDProvable T φ) : NDProvable (ι.onTheory T) (ι.onSentence φ) :=
  NDProvable.mapLHom ι h

end SyntacticTranslation

end Papers.arxiv_2108_06015

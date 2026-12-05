module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "A Framework for
   Intuitionistic Grammar Logics", arXiv:2110.00798, https://arxiv.org/abs/2110.00798
   (2021). Original paper copyright (c) 2021 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2110_00798.Defs
public import Mathlib.Basic.Rel
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Bi-Relational Semantics and Frame Conditions for Intuitionistic Grammar Logics

Section 2 semantic foundations for Tim S. Lyon, *A Framework for Intuitionistic Grammar Logics*
(`arXiv:2110.00798`, `body-1.tex`):

- Relational path chains `SetRel.RelChain` along character lists `xs : List α` with
  `@[simp, grind =]` structural characterization lemmas (`relChain_nil`, `relChain_cons`,
  `relChain_singleton`, `relChain_two`, `relChain_append`).
- Bi-relational frame conditions `(F1)`, `(F2)`, and `(F3)` (`IsBiRelational`), plus
  `IsBiRelational.of_f2_f3` deriving `(F1)` from `(F2)` and `(F3)`.
- Persistent forcing semantics `GrammarFormula.Forces` over preorders `(W, ≤)` and persistent
  valuations `V : P → UpperSet W`, together with `@[simp, grind =]` clauses for primitive and
  derived connectives, finite list/finset folds, renaming `map`, iterated prefixes
  `diaSeq`/`boxSeq`, persistence (`GrammarFormula.Forces.mono`), bundled truth upper sets
  (`GrammarFormula.forcingUpperSet`, `GrammarFormula.mem_forcingUpperSet_iff`), and substitution
  (`GrammarFormula.forces_bind`).
- Extension frame conditions (`GrammarAxiom.FrameCond`, `GrammarAxiom.SatisfiesAxioms`), exact
  correspondence equivalences for seriality $\mathrm{D}_x$ and $\mathrm{T}_x$, $\mathrm{4}_x$,
  $\mathrm{B}_x$, $\mathrm{5}_x$, model validity (`GrammarFormula.ValidInModel`), extension validity
  and local semantic entailment (`GrammarFormula.ValidInExt`, `GrammarFormula.EntailsInExt`),
  Remark 1 empty-extension specializations (`validInExt_empty_iff`, `entailsInExt_empty_iff`), and
  universe lowering via `ULift` along `ULift.orderIso` (`validInExt_of_ulift`,
  `entailsInExt_of_ulift`).
- Concrete `IsBiRelational` models: the universal single-world frame `SetRel.unitRel` satisfying
  every axiom set `𝒜`, and a nontrivial multi-world model on `Bool × Bool` over `EwaldAlphabet`
  separating classical excluded middle, $\mathrm{T}_x$, and $\mathrm{D}_x$.

## Main declarations

- `SetRel.RelChain`, `SetRel.relChain_nil`, `SetRel.relChain_cons`, `SetRel.relChain_singleton`,
  `SetRel.relChain_two`, `SetRel.relChain_append`.
- `IsBiRelational`, `IsBiRelational.of_f2_f3`.
- `GrammarFormula.Forces`, `GrammarFormula.Forces.mono`, `GrammarFormula.forcingUpperSet`,
  `GrammarFormula.mem_forcingUpperSet_iff`, `GrammarFormula.forces_bind`,
  `GrammarFormula.forces_diaSeq`, `GrammarFormula.forces_boxSeq`.
- `GrammarAxiom.FrameCond`, `GrammarAxiom.SatisfiesAxioms`, `GrammarAxiom.frameCond_serial_iff`,
  `GrammarAxiom.frameCond_T_iff`, `GrammarAxiom.frameCond_four_iff`,
  `GrammarAxiom.frameCond_B_iff`, `GrammarAxiom.frameCond_five_iff`.
- `GrammarFormula.ValidInModel`, `GrammarFormula.ValidInExt`, `GrammarFormula.EntailsInExt`,
  `GrammarFormula.validInExt_empty_iff`, `GrammarFormula.entailsInExt_empty_iff`,
  `GrammarFormula.validInExt_of_ulift`, `GrammarFormula.entailsInExt_of_ulift`.
- `SetRel.unitRel`, `instIsBiRelationalUnitRel`, `GrammarAxiom.satisfiesAxioms_unitRel`,
  `SetRel.ewaldProdRel`, `instIsBiRelationalEwaldProdRel`, `GrammarFormula.ewaldProdVal`,
  `GrammarFormula.not_validInExt_empty_em`, `GrammarFormula.not_validInExt_empty_T`,
  `GrammarFormula.not_validInExt_empty_serial`.

## Source correspondence

- `body-1.tex` (lines 23–48, `\label{def:bi-relational-model}`):
  `IsBiRelational`, `IsBiRelational.of_f2_f3`.
- `body-1.tex` (lines 57–80, `\label{def:semantic-clauses}`):
  `GrammarFormula.Forces`, `GrammarFormula.forcingUpperSet`, `GrammarFormula.ValidInModel`.
- `body-1.tex` (lines 83–89, `\label{lem:monotonicity}`):
  `GrammarFormula.Forces.mono`.
- `body-1.tex` (lines 129–162,
  `\label{fig:axioms-related-conditions}`): `SetRel.RelChain`, `GrammarAxiom.FrameCond`,
  `GrammarAxiom.SatisfiesAxioms`, `GrammarAxiom.frameCond_serial_iff`,
  `GrammarAxiom.frameCond_T_iff`, `GrammarAxiom.frameCond_four_iff`,
  `GrammarAxiom.frameCond_B_iff`, `GrammarAxiom.frameCond_five_iff`.
- `body-1.tex` (lines 164–171, Remark 1):
  `GrammarFormula.ValidInExt`, `GrammarFormula.EntailsInExt`,
  `GrammarFormula.validInExt_empty_iff`, `GrammarFormula.entailsInExt_empty_iff`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2110_00798

/-! ### Relational Path Chains -/

namespace SetRel

section RelChain
variable {α : Type u} {W : Type w}

/-- Relational path predicate `SetRel.RelChain R xs w u`: there exists an `R`-chain of worlds from
`w` to `u` labeled by the character list `xs`. -/
def RelChain (R : α → SetRel W W) : List α → W → W → Prop
  | [], w, u => w = u
  | x :: xs, w, u => ∃ v : W, (w, v) ∈ R x ∧ RelChain R xs v u

/-- Empty character list relates worlds iff they are equal. -/
@[simp, grind =] lemma relChain_nil (R : α → SetRel W W) (w u : W) :
    RelChain R [] w u ↔ w = u := Iff.rfl

/-- Cons step of `SetRel.RelChain` introduces an intermediate witness world. -/
@[simp, grind =] lemma relChain_cons (R : α → SetRel W W) (x : α) (xs : List α) (w u : W) :
    RelChain R (x :: xs) w u ↔ ∃ v : W, (w, v) ∈ R x ∧ RelChain R xs v u := Iff.rfl

/-- Singleton character list `[x]` reduces `SetRel.RelChain` to a single `R x` step. -/
@[simp high, grind =] theorem relChain_singleton (R : α → SetRel W W) (x : α) (w u : W) :
    RelChain R [x] w u ↔ (w, u) ∈ R x := by
  simp only [relChain_cons, relChain_nil, exists_eq_right]

/-- Two-character list `[x, y]` reduces `SetRel.RelChain` to relational composition. -/
@[simp high, grind =] theorem relChain_two (R : α → SetRel W W) (x y : α) (w u : W) :
    RelChain R [x, y] w u ↔ ∃ v : W, (w, v) ∈ R x ∧ (v, u) ∈ R y := by
  simp only [relChain_cons, relChain_nil, exists_eq_right]

/-- Concatenation of character lists splits a `SetRel.RelChain` at an intermediate world. -/
@[simp, grind =] theorem relChain_append (R : α → SetRel W W) (xs ys : List α) (w u : W) :
    RelChain R (xs ++ ys) w u ↔ ∃ v : W, RelChain R xs w v ∧ RelChain R ys v u := by
  induction xs generalizing w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, relChain_cons, ih]
    constructor
    · rintro ⟨t, hwt, v, htv, hvu⟩
      exact ⟨v, ⟨t, hwt, htv⟩, hvu⟩
    · rintro ⟨v, ⟨t, hwt, htv⟩, hvu⟩
      exact ⟨t, hwt, v, htv, hvu⟩

end RelChain

end SetRel

/-! ### Bi-Relational Frames -/

/-- Bi-relational frame conditions (F1), (F2), and (F3) for an accessibility family
`R : α → SetRel W W` over a preorder `(W, ≤)` and involutive converse alphabet `α`. -/
class IsBiRelational {α : Type u} [Converse α] {W : Type w} [Preorder W]
    (R : α → SetRel W W) : Prop where
  /-- Frame condition (F1): if $w R_x v$ and $v \le v'$, then there exists $w' \ge w$ with
  $w' R_x v'$. -/
  f1 : ∀ {x : α} {w v v' : W}, (w, v) ∈ R x → v ≤ v' → ∃ w' : W, w ≤ w' ∧ (w', v') ∈ R x
  /-- Frame condition (F2): if $w \le w'$ and $w R_x v$, then there exists $v' \ge v$ with
  $w' R_x v'$. -/
  f2 : ∀ {x : α} {w w' v : W}, w ≤ w' → (w, v) ∈ R x → ∃ v' : W, (w', v') ∈ R x ∧ v ≤ v'
  /-- Frame condition (F3): $w R_x u$ if and only if $u R_{\overline{x}} w$. -/
  f3 : ∀ {x : α} {w u : W}, (w, u) ∈ R x ↔ (u, w) ∈ R (Converse.conv x)

/-- Constructor for `IsBiRelational` deriving condition (F1) from (F2) and (F3). -/
theorem IsBiRelational.of_f2_f3 {α : Type u} [Converse α] {W : Type w} [Preorder W]
    {R : α → SetRel W W}
    (hf2 : ∀ {x : α} {w w' v : W}, w ≤ w' → (w, v) ∈ R x → ∃ v' : W, (w', v') ∈ R x ∧ v ≤ v')
    (hf3 : ∀ {x : α} {w u : W}, (w, u) ∈ R x ↔ (u, w) ∈ R (Converse.conv x)) :
    IsBiRelational R where
  f1 {x w v v'} hwv hvv' := by
    obtain ⟨w', hw'v', hww'⟩ := hf2 hvv' (hf3.mp hwv)
    refine ⟨w', hww', ?_⟩
    simpa only [Converse.conv_conv] using hf3.mpr hw'v'
  f2 := hf2
  f3 := hf3

/-! ### Semantic Forcing, Monotonicity, and Truth Upper Sets -/

namespace GrammarFormula

section Forcing
variable {α : Type u} {P : Type v} {W : Type w} [Preorder W]

/-- Forcing (satisfaction) relation $M, w \Vdash \varphi$ for intuitionistic grammar formulas over
a preorder `(W, ≤)`, accessibility family `R : α → SetRel W W`, and persistent valuation
`V : P → UpperSet W`. -/
def Forces (R : α → SetRel W W) (V : P → UpperSet W) : W → GrammarFormula α P → Prop
  | w, var p => w ∈ V p
  | _, bot => False
  | w, or φ ψ => Forces R V w φ ∨ Forces R V w ψ
  | w, and φ ψ => Forces R V w φ ∧ Forces R V w ψ
  | w, imp φ ψ => ∀ ⦃u : W⦄, w ≤ u → Forces R V u φ → Forces R V u ψ
  | w, dia x φ => ∃ v : W, (w, v) ∈ R x ∧ Forces R V v φ
  | w, box x φ => ∀ ⦃w' v' : W⦄, w ≤ w' → (w', v') ∈ R x → Forces R V v' φ

/-- Atomic forcing clause: $w \Vdash p$ iff `w ∈ V p`. -/
@[simp, grind =] lemma forces_var (R : α → SetRel W W) (V : P → UpperSet W) (w : W) (p : P) :
    Forces R V w (var p) ↔ w ∈ V p := Iff.rfl

/-- Falsum forcing clause: $\bot$ is never forced at any world. -/
@[simp, grind =] lemma forces_bot (R : α → SetRel W W) (V : P → UpperSet W) (w : W) :
    Forces R V w (bot : GrammarFormula α P) ↔ False := Iff.rfl

/-- Disjunction forcing clause: $w \Vdash A \lor B$ iff $w \Vdash A$ or $w \Vdash B$. -/
@[simp, grind =] lemma forces_or (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (φ ψ : GrammarFormula α P) :
    Forces R V w (φ.or ψ) ↔ Forces R V w φ ∨ Forces R V w ψ := Iff.rfl

/-- Conjunction forcing clause: $w \Vdash A \land B$ iff $w \Vdash A$ and $w \Vdash B$. -/
@[simp, grind =] lemma forces_and (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (φ ψ : GrammarFormula α P) :
    Forces R V w (φ.and ψ) ↔ Forces R V w φ ∧ Forces R V w ψ := Iff.rfl

/-- Implication forcing clause: $w \Vdash A \supset B$ iff every $u \ge w$ forcing $A$ forces
$B$. -/
@[simp, grind =] lemma forces_imp (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (φ ψ : GrammarFormula α P) :
    Forces R V w (φ.imp ψ) ↔ ∀ ⦃u : W⦄, w ≤ u → Forces R V u φ → Forces R V u ψ := Iff.rfl

/-- Diamond forcing clause: $w \Vdash \langle x \rangle A$ iff there exists $v$ with $w R_x v$
and $v \Vdash A$. -/
@[simp, grind =] lemma forces_dia (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (x : α) (φ : GrammarFormula α P) :
    Forces R V w (dia x φ) ↔ ∃ v : W, (w, v) ∈ R x ∧ Forces R V v φ := Iff.rfl

/-- Box forcing clause: $w \Vdash [x] A$ iff for all $w' \ge w$ and $v'$ with $w' R_x v'$,
$v' \Vdash A$. -/
@[simp, grind =] lemma forces_box (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (x : α) (φ : GrammarFormula α P) :
    Forces R V w (box x φ) ↔ ∀ ⦃w' v' : W⦄, w ≤ w' → (w', v') ∈ R x → Forces R V v' φ := Iff.rfl

/-- Verum forcing clause: `GrammarFormula.top` is forced at every world. -/
@[simp, grind =] theorem forces_top (R : α → SetRel W W) (V : P → UpperSet W) (w : W) :
    Forces R V w (top : GrammarFormula α P) ↔ True :=
  iff_true_intro fun _ _ h ↦ h

/-- Negation forcing clause: $w \Vdash {\sim} A$ iff for every $u \ge w$, $u \nVdash A$. -/
@[simp, grind =] lemma forces_neg (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (φ : GrammarFormula α P) :
    Forces R V w φ.neg ↔ ∀ ⦃u : W⦄, w ≤ u → ¬ Forces R V u φ := Iff.rfl

/-- Bi-implication forcing clause: $w \Vdash A \supset\subset B$ iff for every $u \ge w$,
$u \Vdash A \iff u \Vdash B$. -/
@[simp, grind =] theorem forces_biimp (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (φ ψ : GrammarFormula α P) :
    Forces R V w (φ.biimp ψ) ↔ ∀ ⦃u : W⦄, w ≤ u → (Forces R V u φ ↔ Forces R V u ψ) :=
  ⟨fun ⟨h₁, h₂⟩ _ hwu ↦ ⟨h₁ hwu, h₂ hwu⟩,
    fun h ↦ ⟨fun _ hwu ↦ (h hwu).mp, fun _ hwu ↦ (h hwu).mpr⟩⟩

/-- List conjunction forcing clause: $w \Vdash \bigwedge L$ iff $w$ forces every formula in `L`. -/
@[simp, grind =] theorem forces_conjList (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (l : List (GrammarFormula α P)) :
    Forces R V w (conjList l) ↔ ∀ φ ∈ l, Forces R V w φ := by
  induction l with
  | nil => simp
  | cons φ rest ih =>
    cases rest with
    | nil => simp
    | cons ψ tail => simp [ih]

/-- List disjunction forcing clause: $w \Vdash \bigvee L$ iff $w$ forces some formula in `L`. -/
@[simp, grind =] theorem forces_disjList (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (l : List (GrammarFormula α P)) :
    Forces R V w (disjList l) ↔ ∃ φ ∈ l, Forces R V w φ := by
  induction l with
  | nil => simp
  | cons φ rest ih =>
    cases rest with
    | nil => simp
    | cons ψ tail => simp [ih]

/-- Finset conjunction forcing clause: $w \Vdash \bigwedge s$ iff $w$ forces every formula in `s`.
-/
@[simp, grind =] theorem forces_conjFinset (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (s : Finset (GrammarFormula α P)) :
    Forces R V w (conjFinset s) ↔ ∀ φ ∈ s, Forces R V w φ := by
  rw [conjFinset_def, forces_conjList]
  simp only [Finset.mem_toList]

/-- Finset disjunction forcing clause: $w \Vdash \bigvee s$ iff $w$ forces some formula in `s`.
-/
@[simp, grind =] theorem forces_disjFinset (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (s : Finset (GrammarFormula α P)) :
    Forces R V w (disjFinset s) ↔ ∃ φ ∈ s, Forces R V w φ := by
  rw [disjFinset_def, forces_disjList]
  simp only [Finset.mem_toList]

/-- Variable renaming invariance: forcing `φ.map f` under `V` agrees with forcing `φ` under
`V ∘ f`. -/
@[simp, grind =] theorem forces_map {Q : Type*} (f : P → Q) (R : α → SetRel W W)
    (V : Q → UpperSet W) (w : W) (φ : GrammarFormula α P) :
    Forces R V w (φ.map f) ↔ Forces R (V ∘ f) w φ := by
  induction φ generalizing w <;> simp [*]

/-- Iterated diamond forcing clause: $w \Vdash \langle xs \rangle A$ iff there exists `u`
reachable from `w` via `SetRel.RelChain R xs` with $u \Vdash A$. -/
@[simp, grind =] theorem forces_diaSeq (R : α → SetRel W W) (V : P → UpperSet W) (w : W)
    (xs : List α) (φ : GrammarFormula α P) :
    Forces R V w (diaSeq xs φ) ↔ ∃ u : W, SetRel.RelChain R xs w u ∧ Forces R V u φ := by
  induction xs generalizing w with
  | nil => simp
  | cons x xs ih =>
    simp only [diaSeq_cons, forces_dia, SetRel.relChain_cons, ih]
    constructor
    · rintro ⟨v, hwv, u, hvu, hu⟩
      exact ⟨u, ⟨v, hwv, hvu⟩, hu⟩
    · rintro ⟨u, ⟨v, hwv, hvu⟩, hu⟩
      exact ⟨v, hwv, u, hvu, hu⟩

/-- Persistence (monotonicity) of forcing on bi-relational models: $w \le u$ and $w \Vdash A$
imply $u \Vdash A$. -/
theorem Forces.mono [Converse α] {R : α → SetRel W W} [IsBiRelational R]
    {V : P → UpperSet W} {φ : GrammarFormula α P} {w u : W} (hwu : w ≤ u)
    (h : Forces R V w φ) : Forces R V u φ := by
  induction φ generalizing w u with
  | var p => exact (V p).upper hwu h
  | bot => exact h.elim
  | or _ _ ih₁ ih₂ => exact h.imp (ih₁ hwu) (ih₂ hwu)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwu h.1, ih₂ hwu h.2⟩
  | imp _ _ _ _ => exact fun _ huv hv ↦ h (hwu.trans huv) hv
  | dia _ _ ih =>
    rcases h with ⟨v, hwv, hv⟩
    obtain ⟨v', huv', hvv'⟩ := IsBiRelational.f2 hwu hwv
    exact ⟨v', huv', ih hvv' hv⟩
  | box _ _ _ => exact fun _ _ huv' hv' ↦ h (hwu.trans huv') hv'

/-- Iterated box forcing clause on bi-relational models: $w \Vdash [xs] A$ iff for every
$w' \ge w$ and $u$ with `SetRel.RelChain R xs w' u`, $u \Vdash A$. -/
@[simp, grind =] theorem forces_boxSeq [Converse α] (R : α → SetRel W W) [IsBiRelational R]
    (V : P → UpperSet W) (w : W) (xs : List α) (φ : GrammarFormula α P) :
    Forces R V w (boxSeq xs φ) ↔
      ∀ ⦃w' u : W⦄, w ≤ w' → SetRel.RelChain R xs w' u → Forces R V u φ := by
  induction xs generalizing w with
  | nil =>
    simp only [boxSeq_nil, SetRel.relChain_nil]
    exact ⟨fun hw _ _ hww' hwu ↦ hwu ▸ hw.mono hww', fun h ↦ h le_rfl rfl⟩
  | cons x xs ih =>
    simp only [boxSeq_cons, forces_box, SetRel.relChain_cons, ih]
    constructor
    · intro h w' u hww' ⟨v, hw'v, hvu⟩
      exact (h hww' hw'v) le_rfl hvu
    · intro h w' v hww' hw'v v' u hvv' hv'u
      obtain ⟨w'', hw'w'', hw''v'⟩ := IsBiRelational.f1 hw'v hvv'
      exact h (hww'.trans hw'w'') ⟨v', hw''v', hv'u⟩

/-- Bundled truth upper set $\{w \in W \mid w \Vdash \varphi\} \in \mathcal{U}(W)$ of `φ` in a
bi-relational model. -/
def forcingUpperSet [Converse α] (R : α → SetRel W W) [IsBiRelational R]
    (V : P → UpperSet W) (φ : GrammarFormula α P) : UpperSet W :=
  ⟨{w : W | Forces R V w φ}, fun _ _ hwu hw ↦ hw.mono hwu⟩

/-- Definitional unfolding of `GrammarFormula.forcingUpperSet`. -/
lemma forcingUpperSet_def [Converse α] (R : α → SetRel W W) [IsBiRelational R]
    (V : P → UpperSet W) (φ : GrammarFormula α P) :
    forcingUpperSet R V φ = ⟨{w : W | Forces R V w φ}, fun _ _ hwu hw ↦ hw.mono hwu⟩ := rfl

/-- Underlying carrier set of `GrammarFormula.forcingUpperSet R V φ`. -/
@[simp, grind =] lemma coe_forcingUpperSet [Converse α] (R : α → SetRel W W) [IsBiRelational R]
    (V : P → UpperSet W) (φ : GrammarFormula α P) :
    (forcingUpperSet R V φ : Set W) = {w : W | Forces R V w φ} := rfl

/-- Membership in `GrammarFormula.forcingUpperSet R V φ` coincides with forcing
`GrammarFormula.Forces R V w φ`. -/
@[simp, grind =] lemma mem_forcingUpperSet_iff [Converse α] {R : α → SetRel W W}
    [IsBiRelational R] {V : P → UpperSet W} {φ : GrammarFormula α P} {w : W} :
    w ∈ forcingUpperSet R V φ ↔ Forces R V w φ := Iff.rfl

/-- Substitution invariance of forcing: forcing `φ.bind σ` under `V` coincides with forcing `φ`
under the substituted persistent valuation `p ↦ forcingUpperSet R V (σ p)`. -/
@[simp, grind =] theorem forces_bind [Converse α] {R : α → SetRel W W} [IsBiRelational R]
    {Q : Type*} (σ : P → GrammarFormula α Q) (V : Q → UpperSet W) (w : W)
    (φ : GrammarFormula α P) :
    Forces R V w (φ.bind σ) ↔ Forces R (fun p ↦ forcingUpperSet R V (σ p)) w φ := by
  induction φ generalizing w <;> simp [*]

end Forcing

end GrammarFormula

/-! ### Frame Conditions for Extension Axioms -/

namespace GrammarAxiom

section FrameCond
variable {α : Type u} {W : Type w}

/-- First-order relational frame condition associated with an extension axiom schema:
seriality `∀ w, ∃ u, (w, u) ∈ R x` for `serial x` and path inclusion
`∀ w u, SetRel.RelChain R xs w u → (w, u) ∈ R x` for `ipa xs x`. -/
def FrameCond (R : α → SetRel W W) : GrammarAxiom α → Prop
  | serial x => ∀ w : W, ∃ u : W, (w, u) ∈ R x
  | ipa xs x => ∀ w u : W, SetRel.RelChain R xs w u → (w, u) ∈ R x

/-- Frame condition for `serial x` ($\mathrm{D}_x$) is seriality of `R x`. -/
@[simp, grind =] lemma frameCond_serial_iff (R : α → SetRel W W) (x : α) :
    (serial x).FrameCond R ↔ ∀ w : W, ∃ u : W, (w, u) ∈ R x := Iff.rfl

/-- Frame condition for `ipa xs x` is containment of `SetRel.RelChain R xs` in `R x`. -/
@[simp, grind =] lemma frameCond_ipa_iff (R : α → SetRel W W) (xs : List α) (x : α) :
    (ipa xs x).FrameCond R ↔ ∀ w u : W, SetRel.RelChain R xs w u → (w, u) ∈ R x := Iff.rfl

/-- Frame condition for $\mathrm{T}_x$ (`n = 0`) is reflexivity of `R x`. -/
@[simp, grind =] theorem frameCond_T_iff (R : α → SetRel W W) (x : α) :
    (T x).FrameCond R ↔ ∀ w : W, (w, w) ∈ R x := by
  change (ipa [] x).FrameCond R ↔ _
  simp only [frameCond_ipa_iff, SetRel.relChain_nil]
  exact ⟨fun h w ↦ h w w rfl, fun h _ _ hwu ↦ hwu ▸ h _⟩

/-- Frame condition for $\mathrm{4}_x$ is transitivity of `R x`. -/
@[simp, grind =] theorem frameCond_four_iff (R : α → SetRel W W) (x : α) :
    (four x).FrameCond R ↔ ∀ w v u : W, (w, v) ∈ R x → (v, u) ∈ R x → (w, u) ∈ R x := by
  change (ipa [x, x] x).FrameCond R ↔ _
  simp only [frameCond_ipa_iff, SetRel.relChain_two]
  exact ⟨fun h w v u hwv hvu ↦ h w u ⟨v, hwv, hvu⟩,
    fun h _ _ ⟨v, hwv, hvu⟩ ↦ h _ v _ hwv hvu⟩

/-- Frame condition for $\mathrm{B}_x$ on a bi-relational frame is symmetry of `R x`. -/
@[simp, grind =] theorem frameCond_B_iff [Converse α] {W : Type w} [Preorder W]
    {R : α → SetRel W W} [IsBiRelational R] (x : α) :
    (B x).FrameCond R ↔ ∀ w u : W, (w, u) ∈ R x → (u, w) ∈ R x := by
  change (ipa [Converse.conv x] x).FrameCond R ↔ _
  simp only [frameCond_ipa_iff, SetRel.relChain_singleton]
  exact ⟨fun h w u hwu ↦ h u w (IsBiRelational.f3.mp hwu),
    fun h w u hwu ↦ h u w (IsBiRelational.f3.mpr hwu)⟩

/-- Frame condition for $\mathrm{5}_x$ on a bi-relational frame is Euclideanness of `R x`. -/
@[simp, grind =] theorem frameCond_five_iff [Converse α] {W : Type w} [Preorder W]
    {R : α → SetRel W W} [IsBiRelational R] (x : α) :
    (five x).FrameCond R ↔ ∀ w u v : W, (w, u) ∈ R x → (w, v) ∈ R x → (u, v) ∈ R x := by
  change (ipa [Converse.conv x, x] x).FrameCond R ↔ _
  simp only [frameCond_ipa_iff, SetRel.relChain_two]
  exact ⟨fun h w u v hwu hwv ↦ h u v ⟨w, IsBiRelational.f3.mp hwu, hwv⟩,
    fun h u v ⟨w, huw, hwv⟩ ↦ h w u v (IsBiRelational.f3.mpr huw) hwv⟩

/-- Predicate asserting that an accessibility family `R` satisfies all frame conditions for an
axiom set `𝒜 : Set (GrammarAxiom α)`. -/
def SatisfiesAxioms (𝒜 : Set (GrammarAxiom α)) (R : α → SetRel W W) : Prop :=
  ∀ ax ∈ 𝒜, ax.FrameCond R

/-- Definitional unfolding of `GrammarAxiom.SatisfiesAxioms`. -/
lemma satisfiesAxioms_def (𝒜 : Set (GrammarAxiom α)) (R : α → SetRel W W) :
    SatisfiesAxioms 𝒜 R = ∀ ax ∈ 𝒜, ax.FrameCond R := rfl

/-- Characterization of `GrammarAxiom.SatisfiesAxioms` across elements of `𝒜`. -/
@[grind =] lemma satisfiesAxioms_iff (𝒜 : Set (GrammarAxiom α)) (R : α → SetRel W W) :
    SatisfiesAxioms 𝒜 R ↔ ∀ ax ∈ 𝒜, ax.FrameCond R := Iff.rfl

/-- The empty axiom set imposes no frame conditions. -/
@[simp, grind =] theorem satisfiesAxioms_empty (R : α → SetRel W W) :
    SatisfiesAxioms (∅ : Set (GrammarAxiom α)) R ↔ True :=
  iff_true_intro fun _ h ↦ h.elim

/-- Inserting an axiom into `𝒜` adjoins its frame condition to `SatisfiesAxioms`. -/
@[simp, grind =] theorem satisfiesAxioms_insert (ax : GrammarAxiom α)
    (𝒜 : Set (GrammarAxiom α)) (R : α → SetRel W W) :
    SatisfiesAxioms (insert ax 𝒜) R ↔ ax.FrameCond R ∧ SatisfiesAxioms 𝒜 R := by
  simp only [SatisfiesAxioms, Set.mem_insert_iff, forall_eq_or_imp]

/-- Union of axiom sets corresponds to conjunction of `SatisfiesAxioms`. -/
@[simp, grind =] theorem satisfiesAxioms_union (𝒜₁ 𝒜₂ : Set (GrammarAxiom α))
    (R : α → SetRel W W) :
    SatisfiesAxioms (𝒜₁ ∪ 𝒜₂) R ↔ SatisfiesAxioms 𝒜₁ R ∧ SatisfiesAxioms 𝒜₂ R := by
  simp only [SatisfiesAxioms, Set.mem_union, or_imp, forall_and]

end FrameCond

end GrammarAxiom

/-! ### Validity, Extension Entailment, and Universe Lowering -/

namespace GrammarFormula

section Validity
variable {α : Type u} {P : Type v}

/-- Global truth ($M \Vdash \varphi$) of `φ` in a bi-relational model: every world `w : W`
forces `φ`. -/
def ValidInModel {W : Type w} [Preorder W] (R : α → SetRel W W) (V : P → UpperSet W)
    (φ : GrammarFormula α P) : Prop :=
  ∀ w : W, Forces R V w φ

/-- Definitional unfolding of `GrammarFormula.ValidInModel`. -/
lemma validInModel_def {W : Type w} [Preorder W] (R : α → SetRel W W) (V : P → UpperSet W)
    (φ : GrammarFormula α P) :
    ValidInModel R V φ = ∀ w : W, Forces R V w φ := rfl

/-- Characterization of `GrammarFormula.ValidInModel` via pointwise world forcing. -/
@[simp, grind =] lemma validInModel_iff {W : Type w} [Preorder W] (R : α → SetRel W W)
    (V : P → UpperSet W) (φ : GrammarFormula α P) :
    ValidInModel R V φ ↔ ∀ w : W, Forces R V w φ := Iff.rfl

/-- Extension validity ($\Vdash_{\mathcal{A}}^{\Sigma} \varphi$) across bi-relational
`(α, 𝒜)`-models with world carriers in `Type w`. -/
def ValidInExt [Converse α] (𝒜 : Set (GrammarAxiom α)) (φ : GrammarFormula α P) : Prop :=
  ∀ (W : Type w) [Nonempty W] [Preorder W] (R : α → SetRel W W) [IsBiRelational R],
    GrammarAxiom.SatisfiesAxioms 𝒜 R → ∀ (V : P → UpperSet W), ValidInModel R V φ

/-- Definitional unfolding of `GrammarFormula.ValidInExt`. -/
lemma validInExt_def [Converse α] (𝒜 : Set (GrammarAxiom α)) (φ : GrammarFormula α P) :
    ValidInExt.{u, v, w} 𝒜 φ =
      ∀ (W : Type w) [Nonempty W] [Preorder W] (R : α → SetRel W W) [IsBiRelational R],
        GrammarAxiom.SatisfiesAxioms 𝒜 R → ∀ (V : P → UpperSet W), ValidInModel R V φ := rfl

/-- Local semantic entailment ($\mathscr{A} \Vdash_{\mathcal{A}}^{\Sigma} \varphi$) across
bi-relational `(α, 𝒜)`-models with world carriers in `Type w`. -/
def EntailsInExt [Converse α] (𝒜 : Set (GrammarAxiom α)) (Γ : Set (GrammarFormula α P))
    (φ : GrammarFormula α P) : Prop :=
  ∀ (W : Type w) [Nonempty W] [Preorder W] (R : α → SetRel W W) [IsBiRelational R],
    GrammarAxiom.SatisfiesAxioms 𝒜 R → ∀ (V : P → UpperSet W) (w : W),
      (∀ ψ ∈ Γ, Forces R V w ψ) → Forces R V w φ

/-- Definitional unfolding of `GrammarFormula.EntailsInExt`. -/
lemma entailsInExt_def [Converse α] (𝒜 : Set (GrammarAxiom α)) (Γ : Set (GrammarFormula α P))
    (φ : GrammarFormula α P) :
    EntailsInExt.{u, v, w} 𝒜 Γ φ =
      ∀ (W : Type w) [Nonempty W] [Preorder W] (R : α → SetRel W W) [IsBiRelational R],
        GrammarAxiom.SatisfiesAxioms 𝒜 R → ∀ (V : P → UpperSet W) (w : W),
          (∀ ψ ∈ Γ, Forces R V w ψ) → Forces R V w φ := rfl

/-- Empty-premise semantic entailment coincides with extension validity. -/
theorem entailsInExt_empty_set_iff [Converse α] (𝒜 : Set (GrammarAxiom α))
    (φ : GrammarFormula α P) :
    EntailsInExt.{u, v, w} 𝒜 ∅ φ ↔ ValidInExt.{u, v, w} 𝒜 φ :=
  ⟨fun h W _ _ R _ hsat V w ↦ h W R hsat V w fun _ hx ↦ hx.elim,
    fun h W _ _ R _ hsat V w _ ↦ h W R hsat V w⟩

/-- Base-logic specialization (Remark 1): `(α, ∅)`-validity coincides with validity across all
bi-relational `α`-models without extra frame conditions. -/
@[simp, grind =] theorem validInExt_empty_iff [Converse α] (φ : GrammarFormula α P) :
    ValidInExt.{u, v, w} (∅ : Set (GrammarAxiom α)) φ ↔
      ∀ (W : Type w) [Nonempty W] [Preorder W] (R : α → SetRel W W) [IsBiRelational R]
        (V : P → UpperSet W), ValidInModel R V φ := by
  simp only [validInExt_def, GrammarAxiom.satisfiesAxioms_empty, true_implies]

/-- Base-logic specialization (Remark 1): `(α, ∅)`-entailment coincides with local semantic
entailment across all bi-relational `α`-models without extra frame conditions. -/
@[simp, grind =] theorem entailsInExt_empty_iff [Converse α] (Γ : Set (GrammarFormula α P))
    (φ : GrammarFormula α P) :
    EntailsInExt.{u, v, w} (∅ : Set (GrammarAxiom α)) Γ φ ↔
      ∀ (W : Type w) [Nonempty W] [Preorder W] (R : α → SetRel W W) [IsBiRelational R]
        (V : P → UpperSet W) (w : W), (∀ ψ ∈ Γ, Forces R V w ψ) → Forces R V w φ := by
  simp only [entailsInExt_def, GrammarAxiom.satisfiesAxioms_empty, true_implies]

end Validity

section ULiftTransfer

private def comapRelOrderIso {α : Type u} {W W' : Type*} [Preorder W] [Preorder W']
    (e : W' ≃o W) (R : α → SetRel W W) : α → SetRel W' W' :=
  fun x ↦ Prod.map e e ⁻¹' (R x)

private def comapValOrderIso {P : Type v} {W W' : Type*} [Preorder W] [Preorder W']
    (e : W' ≃o W) (V : P → UpperSet W) : P → UpperSet W' :=
  fun p ↦ ⟨e ⁻¹' (V p : Set W), (V p).upper.preimage e.monotone⟩

private theorem isBiRelational_comapOrderIso {α : Type u} [Converse α] {W W' : Type*}
    [Preorder W] [Preorder W'] (e : W' ≃o W) {R : α → SetRel W W} [IsBiRelational R] :
    IsBiRelational (comapRelOrderIso e R) where
  f1 {x w v v'} hwv hvv' := by
    obtain ⟨w', hww', hw'v'⟩ := IsBiRelational.f1 (R := R) hwv (e.monotone hvv')
    refine ⟨e.symm w', e.map_rel_iff.mp (by simpa using hww'), ?_⟩
    simpa [comapRelOrderIso] using hw'v'
  f2 {x w w' v} hww' hwv := by
    obtain ⟨v', hw'v', hvv'⟩ := IsBiRelational.f2 (R := R) (e.monotone hww') hwv
    refine ⟨e.symm v', ?_, e.map_rel_iff.mp (by simpa using hvv')⟩
    simpa [comapRelOrderIso] using hw'v'
  f3 {x w u} := by
    simpa [comapRelOrderIso] using IsBiRelational.f3 (R := R) (x := x) (w := e w) (u := e u)

private theorem relChain_comapOrderIso_iff {α : Type u} {W W' : Type*} [Preorder W] [Preorder W']
    (e : W' ≃o W) (R : α → SetRel W W) (xs : List α) (w₁ w₂ : W') :
    SetRel.RelChain (comapRelOrderIso e R) xs w₁ w₂ ↔ SetRel.RelChain R xs (e w₁) (e w₂) := by
  induction xs generalizing w₁ with
  | nil => simp [e.apply_eq_iff_eq]
  | cons x xs ih =>
    simp only [SetRel.relChain_cons, ih]
    constructor
    · rintro ⟨v', hwv', hv'⟩
      exact ⟨e v', hwv', hv'⟩
    · rintro ⟨v, hwv, hv⟩
      exact ⟨e.symm v, by simpa [comapRelOrderIso] using hwv, by simpa using hv⟩

private theorem satisfiesAxioms_comapOrderIso {α : Type u} {W W' : Type*} [Preorder W] [Preorder W']
    (e : W' ≃o W) {𝒜 : Set (GrammarAxiom α)} {R : α → SetRel W W}
    (hsat : GrammarAxiom.SatisfiesAxioms 𝒜 R) :
    GrammarAxiom.SatisfiesAxioms 𝒜 (comapRelOrderIso e R) := by
  intro ax hax
  have hfc := hsat ax hax
  cases ax with
  | serial x =>
    intro w'
    obtain ⟨u, hwu⟩ := hfc (e w')
    exact ⟨e.symm u, by simpa [comapRelOrderIso] using hwu⟩
  | ipa xs x =>
    intro w₁ w₂ hchain
    exact hfc (e w₁) (e w₂) ((relChain_comapOrderIso_iff e R xs w₁ w₂).mp hchain)

private theorem forces_comapOrderIso_iff {α : Type u} {P : Type v} {W W' : Type*}
    [Preorder W] [Preorder W'] (e : W' ≃o W) (R : α → SetRel W W) (V : P → UpperSet W)
    (w' : W') (φ : GrammarFormula α P) :
    Forces (comapRelOrderIso e R) (comapValOrderIso e V) w' φ ↔ Forces R V (e w') φ := by
  induction φ generalizing w' with
  | var p => rfl
  | bot => rfl
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ w') (ih₂ w')
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ w') (ih₂ w')
  | imp _ _ ih₁ ih₂ =>
    refine ⟨fun h u hewu hu ↦ ?_, fun h u' hwu' hu' ↦ ?_⟩
    · have hle : w' ≤ e.symm u := e.map_rel_iff.mp (by simpa using hewu)
      have hφ := (ih₁ (e.symm u)).mpr (by simpa using hu)
      simpa using (ih₂ (e.symm u)).mp (h hle hφ)
    · exact (ih₂ u').mpr (h (e.monotone hwu') ((ih₁ u').mp hu'))
  | dia x _ ih =>
    constructor
    · rintro ⟨v', hwv', hv'⟩
      exact ⟨e v', hwv', (ih v').mp hv'⟩
    · rintro ⟨v, hwv, hv⟩
      exact ⟨e.symm v, by simpa [comapRelOrderIso] using hwv,
        (ih (e.symm v)).mpr (by simpa using hv)⟩
  | box x _ ih =>
    refine ⟨fun h u v hewu huv ↦ ?_, fun h u' v' hwu' hu'v' ↦ ?_⟩
    · have hle : w' ≤ e.symm u := e.map_rel_iff.mp (by simpa using hewu)
      have hrel : (e.symm u, e.symm v) ∈ comapRelOrderIso e R x := by
        simpa [comapRelOrderIso] using huv
      simpa using (ih (e.symm v)).mp (h hle hrel)
    · exact (ih v').mpr (h (e.monotone hwu') hu'v')

universe z in
/-- Universe lowering for `GrammarFormula.ValidInExt`: validity across `Type (max w z)` implies
validity across `Type w`, obtained by lifting any `Type w` model to `ULift.{z} W` along
`ULift.orderIso` (`Equiv.ulift`). -/
theorem validInExt_of_ulift {α : Type u} {P : Type v} [Converse α]
    {𝒜 : Set (GrammarAxiom α)} {φ : GrammarFormula α P}
    (h : ValidInExt.{u, v, max w z} 𝒜 φ) :
    ValidInExt.{u, v, w} 𝒜 φ := by
  intro W _ _ R _ hsat V w₀
  let e : ULift.{z, w} W ≃o W := ULift.orderIso
  have hneU : Nonempty (ULift.{z, w} W) := ⟨ULift.up w₀⟩
  have hbiU : IsBiRelational (comapRelOrderIso e R) := isBiRelational_comapOrderIso e
  have hsatU := satisfiesAxioms_comapOrderIso e hsat
  have hvalid := @h (ULift.{z, w} W) hneU inferInstance (comapRelOrderIso e R) hbiU hsatU
    (comapValOrderIso e V) (ULift.up w₀)
  exact (forces_comapOrderIso_iff e R V (ULift.up w₀) φ).mp hvalid

universe z in
/-- Universe lowering for `GrammarFormula.EntailsInExt`: entailment across `Type (max w z)` implies
entailment across `Type w`, obtained by lifting any `Type w` model to `ULift.{z} W` along
`ULift.orderIso` (`Equiv.ulift`). -/
theorem entailsInExt_of_ulift {α : Type u} {P : Type v} [Converse α]
    {𝒜 : Set (GrammarAxiom α)} {Γ : Set (GrammarFormula α P)} {φ : GrammarFormula α P}
    (h : EntailsInExt.{u, v, max w z} 𝒜 Γ φ) :
    EntailsInExt.{u, v, w} 𝒜 Γ φ := by
  intro W _ _ R _ hsat V w₀ hΓ
  let e : ULift.{z, w} W ≃o W := ULift.orderIso
  have hneU : Nonempty (ULift.{z, w} W) := ⟨ULift.up w₀⟩
  have hbiU : IsBiRelational (comapRelOrderIso e R) := isBiRelational_comapOrderIso e
  have hsatU := satisfiesAxioms_comapOrderIso e hsat
  have hΓU : ∀ ψ ∈ Γ, Forces (comapRelOrderIso e R) (comapValOrderIso e V) (ULift.up w₀) ψ :=
    fun ψ hψ ↦ (forces_comapOrderIso_iff e R V (ULift.up w₀) ψ).mpr (hΓ ψ hψ)
  have hent := @h (ULift.{z, w} W) hneU inferInstance (comapRelOrderIso e R) hbiU hsatU
    (comapValOrderIso e V) (ULift.up w₀) hΓU
  exact (forces_comapOrderIso_iff e R V (ULift.up w₀) φ).mp hent

end ULiftTransfer

end GrammarFormula

/-! ### Concrete Bi-Relational Models and Non-Trivial Separations -/

namespace SetRel

/-- Universal single-world accessibility family on `Unit` relating the unique world to itself
for every character `x : α`. -/
def unitRel (α : Type u) : α → SetRel Unit Unit := fun _ ↦ Set.univ

/-- Definitional evaluation of `SetRel.unitRel`. -/
@[simp, grind =] lemma unitRel_apply (α : Type u) (x : α) : unitRel α x = Set.univ := rfl

end SetRel

/-- Every converse alphabet `α` makes the universal single-world frame `SetRel.unitRel α`
bi-relational. -/
instance instIsBiRelationalUnitRel (α : Type u) [Converse α] :
    IsBiRelational (SetRel.unitRel α) where
  f1 _ _ := ⟨(), le_rfl, Set.mem_univ _⟩
  f2 _ _ := ⟨(), Set.mem_univ _, le_rfl⟩
  f3 := Iff.rfl

namespace GrammarAxiom

/-- The single-world universal accessibility family `SetRel.unitRel α` satisfies every set `𝒜`
of extension axioms. -/
theorem satisfiesAxioms_unitRel (α : Type u) (𝒜 : Set (GrammarAxiom α)) :
    SatisfiesAxioms 𝒜 (SetRel.unitRel α) := by
  intro ax _
  cases ax with
  | serial x => intro _; exact ⟨(), Set.mem_univ _⟩
  | ipa xs x => intro _ _ _; exact Set.mem_univ _

end GrammarAxiom

namespace SetRel

/-- Non-trivial four-world accessibility family on `Bool × Bool` indexed by `EwaldAlphabet`
(`Unit ⊕ Unit`): the forward character relates `(a, b)` to `(a, true)`, and its converse relates
`(a, true)` to `(a, b')`. -/
def ewaldProdRel : EwaldAlphabet → SetRel (Bool × Bool) (Bool × Bool)
  | .inl () => {p | p.1.1 = p.2.1 ∧ p.2.2 = true}
  | .inr () => {p | p.1.1 = p.2.1 ∧ p.1.2 = true}

/-- Forward evaluation of `SetRel.ewaldProdRel`. -/
@[simp, grind =] lemma mem_ewaldProdRel_inl {w v : Bool × Bool} :
    (w, v) ∈ ewaldProdRel (.inl ()) ↔ w.1 = v.1 ∧ v.2 = true := Iff.rfl

/-- Backward evaluation of `SetRel.ewaldProdRel`. -/
@[simp, grind =] lemma mem_ewaldProdRel_inr {w v : Bool × Bool} :
    (w, v) ∈ ewaldProdRel (.inr ()) ↔ w.1 = v.1 ∧ w.2 = true := Iff.rfl

end SetRel

/-- The four-world accessibility family `SetRel.ewaldProdRel` on `Bool × Bool` is bi-relational. -/
instance instIsBiRelationalEwaldProdRel : IsBiRelational SetRel.ewaldProdRel :=
  IsBiRelational.of_f2_f3
    (hf2 := by
      intro x w w' v hww' hwv
      rcases w with ⟨w₁, w₂⟩
      rcases w' with ⟨w'₁, w'₂⟩
      rcases v with ⟨v₁, v₂⟩
      rcases hww' with ⟨h1, h2⟩
      cases x with
      | inl u =>
        rcases u with ⟨⟩
        simp only [SetRel.mem_ewaldProdRel_inl] at hwv ⊢
        refine ⟨(w'₁, true), ⟨rfl, rfl⟩, ⟨?_, ?_⟩⟩
        · simpa [hwv.1] using h1
        · simp [hwv.2]
      | inr u =>
        rcases u with ⟨⟩
        simp only [SetRel.mem_ewaldProdRel_inr] at hwv ⊢
        have hw'2 : w'₂ = true := (hwv.2 ▸ h2) rfl
        refine ⟨(w'₁, v₂), ⟨rfl, hw'2⟩, ⟨?_, le_rfl⟩⟩
        simpa [hwv.1] using h1)
    (hf3 := by
      intro x w u
      cases x with
      | inl a =>
        rcases a with ⟨⟩
        simp only [SetRel.mem_ewaldProdRel_inl, Converse.conv_inl, SetRel.mem_ewaldProdRel_inr]
        exact and_congr_left fun _ ↦ eq_comm
      | inr a =>
        rcases a with ⟨⟩
        simp only [SetRel.mem_ewaldProdRel_inr, Converse.conv_inr, SetRel.mem_ewaldProdRel_inl]
        exact and_congr_left fun _ ↦ eq_comm)

namespace GrammarFormula

/-- Persistent valuation on `Bool × Bool` assigning `{w | w.2 = true}` to every atom. -/
def ewaldProdVal {P : Type v} : P → UpperSet (Bool × Bool) :=
  fun _ ↦ ⟨{w : Bool × Bool | w.2 = true}, fun _ _ hwu hw ↦ (hw ▸ hwu.2) rfl⟩

/-- Membership in `GrammarFormula.ewaldProdVal` checks the second Boolean coordinate. -/
@[simp, grind =] lemma mem_ewaldProdVal_iff {P : Type v} (p : P) (w : Bool × Bool) :
    w ∈ (ewaldProdVal (P := P) p) ↔ w.2 = true := Iff.rfl

/-- Excluded middle `var p ∨ ~var p` fails at `(false, false)` in the `Bool × Bool` model. -/
theorem not_forces_ewaldProd_em {P : Type v} (p : P) :
    ¬ Forces SetRel.ewaldProdRel (ewaldProdVal (P := P)) (false, false)
      ((var p).or (var p).neg) := by
  simp only [forces_or, forces_var, mem_ewaldProdVal_iff, forces_neg]
  rintro (h | h)
  · cases h
  · exact h (show (false, false) ≤ (false, true) from ⟨le_rfl, Bool.false_le true⟩) rfl

/-- Classical excluded middle is not valid in the base intuitionistic grammar logic over
`EwaldAlphabet`. -/
theorem not_validInExt_empty_em {P : Type v} (p : P) :
    ¬ ValidInExt.{0, v, 0} (∅ : Set (GrammarAxiom EwaldAlphabet)) ((var p).or (var p).neg) := by
  intro h
  exact not_forces_ewaldProd_em p
    ((validInExt_empty_iff _).mp h (Bool × Bool) SetRel.ewaldProdRel ewaldProdVal (false, false))

/-- Reflexivity schema $\mathrm{T}_{\mathrm{inl}()}$ fails at `(false, false)` in the
`Bool × Bool` model on `var p`. -/
theorem not_forces_ewaldProd_T {P : Type v} (p : P) :
    ¬ Forces SetRel.ewaldProdRel (ewaldProdVal (P := P)) (false, false)
      ((GrammarAxiom.T (.inl ())).formula (var p)) := by
  intro h
  have hbox : Forces SetRel.ewaldProdRel (ewaldProdVal (P := P)) (false, false)
      (box (.inl ()) (var p)) := by
    intro w' v' _ hw'v'
    simp only [SetRel.mem_ewaldProdRel_inl] at hw'v'
    exact hw'v'.2
  have hp : Forces SetRel.ewaldProdRel (ewaldProdVal (P := P)) (false, false) (var p) :=
    h.2 le_rfl hbox
  simp only [forces_var, mem_ewaldProdVal_iff] at hp
  cases hp

/-- Reflexivity schema $\mathrm{T}_{\mathrm{inl}()}$ is not valid in the base intuitionistic
grammar logic over `EwaldAlphabet`. -/
theorem not_validInExt_empty_T {P : Type v} (p : P) :
    ¬ ValidInExt.{0, v, 0} (∅ : Set (GrammarAxiom EwaldAlphabet))
      ((GrammarAxiom.T (.inl ())).formula (var p)) := by
  intro h
  exact not_forces_ewaldProd_T p
    ((validInExt_empty_iff _).mp h (Bool × Bool) SetRel.ewaldProdRel ewaldProdVal (false, false))

/-- Seriality schema $\mathrm{D}_{\mathrm{inr}()}$ fails at `(false, false)` in the
`Bool × Bool` model on `top`. -/
theorem not_forces_ewaldProd_serial {P : Type v} :
    ¬ Forces SetRel.ewaldProdRel (ewaldProdVal (P := P)) (false, false)
      ((GrammarAxiom.serial (.inr ())).formula (top : GrammarFormula EwaldAlphabet P)) := by
  intro h
  have hdia : Forces SetRel.ewaldProdRel (ewaldProdVal (P := P)) (false, false)
      (dia (.inr ()) (top : GrammarFormula EwaldAlphabet P)) := by
    apply h le_rfl
    intro _ _ _ _
    simp
  rcases hdia with ⟨v, hv, _⟩
  simp only [SetRel.mem_ewaldProdRel_inr] at hv
  cases hv.2

/-- Seriality schema $\mathrm{D}_{\mathrm{inr}()}$ is not valid in the base intuitionistic grammar
logic over `EwaldAlphabet`. -/
theorem not_validInExt_empty_serial {P : Type v} :
    ¬ ValidInExt.{0, v, 0} (∅ : Set (GrammarAxiom EwaldAlphabet))
      ((GrammarAxiom.serial (.inr ())).formula (top : GrammarFormula EwaldAlphabet P)) := by
  intro h
  exact not_forces_ewaldProd_serial
    ((validInExt_empty_iff _).mp h (Bool × Bool) SetRel.ewaldProdRel ewaldProdVal (false, false))

end GrammarFormula

end Papers.arxiv_2110_00798

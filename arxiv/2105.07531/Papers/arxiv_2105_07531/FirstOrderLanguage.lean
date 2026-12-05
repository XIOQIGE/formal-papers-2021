module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.PropositionalSimulations

/-!
# Two-Sorted First-Order Syntax and Locally Nameless Calculus (§3.1 of `arXiv:2105.07531`)

This module formalizes Sections 3.1--3.2 (`sec:TPC`, lines 1187--1330 of `BA-SoS-full-version.tex`)
of *First-Order Reasoning and Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part,
Neil Thapen, and Iddo Tzameret.

We represent terms and formulas of $\mathcal{L}_=^{\mathcal{R}}$ in locally nameless style (`fvar`
for named free variables and `bvar` for bound de Bruijn indices, while retaining bound-variable
name annotations on `bigSum` and quantifiers so the mention predicate `def:mention` is 1-to-1 with
the paper). All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.IndTerm`, `Papers.arxiv_2105_07531.RingTerm`,
  `Papers.arxiv_2105_07531.Formula`: syntax of $\mathcal{L}_=^{\mathcal{R}}$ (`def:LngPC`).
* `Papers.arxiv_2105_07531.Formula.mentionsIndVar`,
  `Papers.arxiv_2105_07531.Formula.mentionsRingVar`,
  `Papers.arxiv_2105_07531.Formula.mentionsOracle`,
  `Papers.arxiv_2105_07531.Formula.isPureIndex`: symbol/variable mention predicates
  (`def:mention`) vs free variable sets `freeIndVars` and `freeRingVars`.
## Main results

* `Papers.arxiv_2105_07531.Formula.isPureIndex_eq_true_iff_of_isLC`: equivalence between
  `isPureIndex` and mentioning neither $X$ nor any ring variable (`def:mention`).
* `Papers.arxiv_2105_07531.Formula.substInd_openInd_fvar`,
  `Papers.arxiv_2105_07531.Formula.substRing_openRing_fvar`: locally-nameless opening/substitution
  identities.
-/

public section

namespace Papers.arxiv_2105_07531

/-! ### 1. Locally Nameless Syntax of $\mathcal{L}_=^{\mathcal{R}}$ (`def:LngPC`) -/

/-- Index-sort terms of $\mathcal{L}_=^{\mathcal{R}}$ (`def:LngPC`,
`BA-SoS-full-version.tex:1217-1220`, `1238-1251`), with locally nameless free (`fvar`) and bound
(`bvar`) index variables and arbitrary functions $f \in F_{\mathrm{ind}}$. -/
inductive IndTerm : Type
  | fvar (i : ℕ) : IndTerm
  | bvar (k : ℕ) : IndTerm
  | app (arity : ℕ) (f : (Fin arity → ℕ) → ℕ) (args : Fin arity → IndTerm) : IndTerm

namespace IndTerm

/-- Constant index term `n : ℕ` (`0`-ary symbol in $F_{\mathrm{ind}}$). -/
@[expose] def const (n : ℕ) : IndTerm :=
  .app 0 (fun _ ↦ n) Fin.elim0

/-- Constant `0` of the index sort. -/
@[expose] def zero : IndTerm := const 0

/-- Constant `1` of the index sort. -/
@[expose] def one : IndTerm := const 1

/-- Binary function application in $F_{\mathrm{ind}}$. -/
@[expose] def binApp (op : ℕ → ℕ → ℕ) (s₁ s₂ : IndTerm) : IndTerm :=
  .app 2 (fun v ↦ op (v 0) (v 1)) (fun j ↦ if j.val = 0 then s₁ else s₂)

/-- Addition `s₁ + s₂` on the index sort. -/
@[expose] def add (s₁ s₂ : IndTerm) : IndTerm :=
  binApp (· + ·) s₁ s₂

/-- Multiplication `s₁ * s₂` on the index sort. -/
@[expose] def mul (s₁ s₂ : IndTerm) : IndTerm :=
  binApp (· * ·) s₁ s₂

/-- Successor `s + 1` on the index sort. -/
@[expose] def succ (s : IndTerm) : IndTerm :=
  add s one

/-- Characteristic function of `<` on `ℕ` (`1` if `s₁ < s₂`, else `0`), representing `s₁ < s₂` via
$F_{\mathrm{ind}}$ (`BA-SoS-full-version.tex:1254-1256`). -/
@[expose] def ltChar (s₁ s₂ : IndTerm) : IndTerm :=
  binApp (fun a b ↦ if a < b then 1 else 0) s₁ s₂

/-- Local closure of an `IndTerm` below bound-index depth `di`. -/
@[expose] def IsLCAt (di : ℕ) : IndTerm → Prop
  | .fvar _ => True
  | .bvar k => k < di
  | .app _ _ args => ∀ j, (args j).IsLCAt di

/-- A locally closed `IndTerm` has no loose bound variables (`IsLCAt 0`). -/
abbrev IsLC (s : IndTerm) : Prop :=
  s.IsLCAt 0

theorem const_isLCAt (n di : ℕ) : (const n).IsLCAt di :=
  fun j ↦ Fin.elim0 j

theorem const_isLC (n : ℕ) : (const n).IsLC :=
  const_isLCAt n 0

theorem zero_isLC : zero.IsLC := const_isLC 0

theorem one_isLC : one.IsLC := const_isLC 1

theorem binApp_isLCAt (op : ℕ → ℕ → ℕ) {s₁ s₂ : IndTerm} {di : ℕ}
    (h₁ : s₁.IsLCAt di) (h₂ : s₂.IsLCAt di) : (binApp op s₁ s₂).IsLCAt di := by
  intro j
  by_cases hj : j.val = 0 <;> simp [hj, h₁, h₂]

theorem binApp_isLC (op : ℕ → ℕ → ℕ) {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) :
    (binApp op s₁ s₂).IsLC :=
  binApp_isLCAt op h₁ h₂

theorem add_isLC {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) : (add s₁ s₂).IsLC :=
  binApp_isLC _ h₁ h₂

theorem mul_isLC {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) : (mul s₁ s₂).IsLC :=
  binApp_isLC _ h₁ h₂

theorem succ_isLCAt {s : IndTerm} {di : ℕ} (hs : s.IsLCAt di) : (succ s).IsLCAt di :=
  binApp_isLCAt _ hs (const_isLCAt 1 di)

theorem succ_isLC {s : IndTerm} (hs : s.IsLC) : (succ s).IsLC :=
  succ_isLCAt hs

theorem ltChar_isLC {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) : (ltChar s₁ s₂).IsLC :=
  binApp_isLC _ h₁ h₂

/-- Open bound index variable `k` with `u` in an `IndTerm`. -/
@[expose] def openInd : IndTerm → ℕ → IndTerm → IndTerm
  | .fvar i, _, _ => .fvar i
  | .bvar j, k, u => if j = k then u else .bvar j
  | .app a f args, k, u => .app a f fun j ↦ (args j).openInd k u

/-- Close free index variable `i` to bound index `k` in an `IndTerm`. -/
@[expose] def closeInd (k i : ℕ) : IndTerm → IndTerm
  | .fvar j => if j = i then .bvar k else .fvar j
  | .bvar j => .bvar j
  | .app a f args => .app a f fun j ↦ (args j).closeInd k i

/-- Simultaneous substitution of index terms for free index variables. -/
@[expose] def psubst (σ_i : ℕ → IndTerm) : IndTerm → IndTerm
  | .fvar i => σ_i i
  | .bvar k => .bvar k
  | .app a f args => .app a f fun j ↦ (args j).psubst σ_i

/-- Single-variable index substitution `s[i := u]`. -/
@[expose] def substInd (s : IndTerm) (i : ℕ) (u : IndTerm) : IndTerm :=
  s.psubst (Function.update IndTerm.fvar i u)

/-- Computable finite set of free index variables of an `IndTerm`. -/
@[expose] def freeIndVars : IndTerm → Finset ℕ
  | .fvar j => {j}
  | .bvar _ => ∅
  | .app _ _ args => Finset.univ.biUnion fun j ↦ (args j).freeIndVars

end IndTerm

/-- Ring-sort terms of $\mathcal{L}_=^{\mathcal{R}}$ (`def:LngPC`,
`BA-SoS-full-version.tex:1206-1251`), with locally nameless free (`fvar`) and bound (`bvar`) ring
variables, oracle $X(s)$, $F_{\mathrm{ring}}$ applications, $+, -, \cdot$, and bounded sums
$\sum_{i < \mathrm{bound}} \mathrm{body}$ (`bigSum i bound body` binds index `bvar 0` in `body` and
records bound variable name `i` for `def:mention`). -/
inductive RingTerm (R : Type*) : Type _
  | fvar (y : ℕ) : RingTerm R
  | bvar (k : ℕ) : RingTerm R
  | oracle (s : IndTerm) : RingTerm R
  | app (arity : ℕ) (f : (Fin arity → ℕ) → R) (args : Fin arity → IndTerm) : RingTerm R
  | add (t₁ t₂ : RingTerm R) : RingTerm R
  | neg (t : RingTerm R) : RingTerm R
  | mul (t₁ t₂ : RingTerm R) : RingTerm R
  | bigSum (v_hint : ℕ) (bound : IndTerm) (body : RingTerm R) : RingTerm R

namespace RingTerm

/-- Constant ring term `r : R` (`0`-ary symbol in $F_{\mathrm{ring}}$). -/
@[expose] def const {R : Type*} (r : R) : RingTerm R :=
  .app 0 (fun _ ↦ r) Fin.elim0

/-- Ring constant `0`. -/
@[expose] def zero (R : Type*) [Zero R] : RingTerm R :=
  const 0

/-- Ring constant `1`. -/
@[expose] def one (R : Type*) [One R] : RingTerm R :=
  const 1

/-- Subtraction `t₁ - t₂` (`t₁ + (-t₂)`). -/
@[expose] def sub {R : Type*} (t₁ t₂ : RingTerm R) : RingTerm R :=
  .add t₁ (.neg t₂)

/-- Square `t * t` of a ring term `t`. -/
@[expose] def sq {R : Type*} (t : RingTerm R) : RingTerm R :=
  .mul t t

/-- Local closure of a `RingTerm` below bound-index depth `di` and bound-ring depth `dr`. -/
@[expose] def IsLCAt {R : Type*} (di dr : ℕ) : RingTerm R → Prop
  | .fvar _ => True
  | .bvar k => k < dr
  | .oracle s => s.IsLCAt di
  | .app _ _ args => ∀ j, (args j).IsLCAt di
  | .add t₁ t₂ => t₁.IsLCAt di dr ∧ t₂.IsLCAt di dr
  | .neg t => t.IsLCAt di dr
  | .mul t₁ t₂ => t₁.IsLCAt di dr ∧ t₂.IsLCAt di dr
  | .bigSum _ bound body => bound.IsLCAt di ∧ body.IsLCAt (di + 1) dr

/-- Locally closed `RingTerm` (`IsLCAt 0 0`). -/
abbrev IsLC {R : Type*} (t : RingTerm R) : Prop :=
  t.IsLCAt 0 0

theorem const_isLCAt {R : Type*} (r : R) (di dr : ℕ) : (const r).IsLCAt di dr :=
  fun j ↦ Fin.elim0 j

theorem const_isLC {R : Type*} (r : R) : (const r).IsLC :=
  const_isLCAt r 0 0

theorem zero_isLC (R : Type*) [Zero R] : (zero R).IsLC := const_isLC 0

theorem one_isLC (R : Type*) [One R] : (one R).IsLC := const_isLC 1

/-- Syntactic multiplication-nesting degree bound of a `RingTerm`
(`BA-SoS-full-version.tex:1920-1921`), independent of variable assignments. -/
@[expose] def mulDeg {R : Type*} : RingTerm R → ℕ
  | .fvar _ => 0
  | .bvar _ => 0
  | .oracle _ => 1
  | .app _ _ _ => 0
  | .add t₁ t₂ => max t₁.mulDeg t₂.mulDeg
  | .neg t => t.mulDeg
  | .mul t₁ t₂ => t₁.mulDeg + t₂.mulDeg
  | .bigSum _ _ body => body.mulDeg

/-- Open bound index variable `k` with `u` in a `RingTerm`. -/
@[expose] def openInd {R : Type*} (k : ℕ) (u : IndTerm) : RingTerm R → RingTerm R
  | .fvar y => .fvar y
  | .bvar j => .bvar j
  | .oracle s => .oracle (s.openInd k u)
  | .app a f args => .app a f fun j ↦ (args j).openInd k u
  | .add t₁ t₂ => .add (t₁.openInd k u) (t₂.openInd k u)
  | .neg t => .neg (t.openInd k u)
  | .mul t₁ t₂ => .mul (t₁.openInd k u) (t₂.openInd k u)
  | .bigSum v bound body => .bigSum v (bound.openInd k u) (body.openInd (k + 1) u)

/-- Open bound ring variable `k` with `r` in a `RingTerm`. -/
@[expose] def openRing {R : Type*} : RingTerm R → ℕ → RingTerm R → RingTerm R
  | .fvar y, _, _ => .fvar y
  | .bvar j, k, r => if j = k then r else .bvar j
  | .oracle s, _, _ => .oracle s
  | .app a f args, _, _ => .app a f args
  | .add t₁ t₂, k, r => .add (t₁.openRing k r) (t₂.openRing k r)
  | .neg t, k, r => .neg (t.openRing k r)
  | .mul t₁ t₂, k, r => .mul (t₁.openRing k r) (t₂.openRing k r)
  | .bigSum v bound body, k, r => .bigSum v bound (body.openRing k r)

/-- Close free index variable `i` to bound index `k` in a `RingTerm`. -/
@[expose] def closeInd {R : Type*} (k i : ℕ) : RingTerm R → RingTerm R
  | .fvar y => .fvar y
  | .bvar j => .bvar j
  | .oracle s => .oracle (s.closeInd k i)
  | .app a f args => .app a f fun j ↦ (args j).closeInd k i
  | .add t₁ t₂ => .add (t₁.closeInd k i) (t₂.closeInd k i)
  | .neg t => .neg (t.closeInd k i)
  | .mul t₁ t₂ => .mul (t₁.closeInd k i) (t₂.closeInd k i)
  | .bigSum v bound body => .bigSum v (bound.closeInd k i) (body.closeInd (k + 1) i)

/-- Close free ring variable `y` to bound ring index `k` in a `RingTerm`. -/
@[expose] def closeRing {R : Type*} (k y : ℕ) : RingTerm R → RingTerm R
  | .fvar z => if z = y then .bvar k else .fvar z
  | .bvar j => .bvar j
  | .oracle s => .oracle s
  | .app a f args => .app a f args
  | .add t₁ t₂ => .add (t₁.closeRing k y) (t₂.closeRing k y)
  | .neg t => .neg (t.closeRing k y)
  | .mul t₁ t₂ => .mul (t₁.closeRing k y) (t₂.closeRing k y)
  | .bigSum v bound body => .bigSum v bound (body.closeRing k y)

/-- Construct $\sum_{i < \mathrm{bound}} \mathrm{body}(i)$ by abstracting free index variable `i` in
`body`. -/
@[expose] def mkBigSum {R : Type*} (i : ℕ) (bound : IndTerm) (body : RingTerm R) : RingTerm R :=
  .bigSum i bound (body.closeInd 0 i)

/-- Simultaneous capture-free substitution on free variables of a `RingTerm`. -/
@[expose]
def psubst {R : Type*} (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) : RingTerm R → RingTerm R
  | .fvar y => σ_r y
  | .bvar k => .bvar k
  | .oracle s => .oracle (s.psubst σ_i)
  | .app a f args => .app a f fun j ↦ (args j).psubst σ_i
  | .add t₁ t₂ => .add (t₁.psubst σ_i σ_r) (t₂.psubst σ_i σ_r)
  | .neg t => .neg (t.psubst σ_i σ_r)
  | .mul t₁ t₂ => .mul (t₁.psubst σ_i σ_r) (t₂.psubst σ_i σ_r)
  | .bigSum v bound body => .bigSum v (bound.psubst σ_i) (body.psubst σ_i σ_r)

/-- Single-variable index substitution `t[i := u]`. -/
@[expose] def substInd {R : Type*} (t : RingTerm R) (i : ℕ) (u : IndTerm) : RingTerm R :=
  t.psubst (Function.update IndTerm.fvar i u) RingTerm.fvar

/-- Single-variable ring substitution `t[y := r]`. -/
@[expose] def substRing {R : Type*} (t : RingTerm R) (y : ℕ) (r : RingTerm R) : RingTerm R :=
  t.psubst IndTerm.fvar (Function.update RingTerm.fvar y r)

/-- Computable finite set of free index variables of a `RingTerm`. -/
@[expose] def freeIndVars {R : Type*} : RingTerm R → Finset ℕ
  | .fvar _ => ∅
  | .bvar _ => ∅
  | .oracle s => s.freeIndVars
  | .app _ _ args => Finset.univ.biUnion fun j ↦ (args j).freeIndVars
  | .add t₁ t₂ => t₁.freeIndVars ∪ t₂.freeIndVars
  | .neg t => t.freeIndVars
  | .mul t₁ t₂ => t₁.freeIndVars ∪ t₂.freeIndVars
  | .bigSum _ bound body => bound.freeIndVars ∪ body.freeIndVars

/-- Computable finite set of free ring variables of a `RingTerm`. -/
@[expose] def freeRingVars {R : Type*} : RingTerm R → Finset ℕ
  | .fvar y => {y}
  | .bvar _ => ∅
  | .oracle _ => ∅
  | .app _ _ _ => ∅
  | .add t₁ t₂ => t₁.freeRingVars ∪ t₂.freeRingVars
  | .neg t => t.freeRingVars
  | .mul t₁ t₂ => t₁.freeRingVars ∪ t₂.freeRingVars
  | .bigSum _ _ body => body.freeRingVars

end RingTerm

/-- Formulas of the two-sorted first-order language $\mathcal{L}_=^{\mathcal{R}}$
(`BA-SoS-full-version.tex:1259-1261`). -/
inductive Formula (R : Type*) : Type _
  | eqInd (s₁ s₂ : IndTerm) : Formula R
  | eqRing (t₁ t₂ : RingTerm R) : Formula R
  | not (φ : Formula R) : Formula R
  | or (φ ψ : Formula R) : Formula R
  | and (φ ψ : Formula R) : Formula R
  | forallInd (v_hint : ℕ) (body : Formula R) : Formula R
  | existsInd (v_hint : ℕ) (body : Formula R) : Formula R
  | forallRing (y_hint : ℕ) (body : Formula R) : Formula R
  | existsRing (y_hint : ℕ) (body : Formula R) : Formula R

namespace Formula

/-- Material implication `φ ⊃ ψ` (`(¬φ) ∨ ψ`). -/
@[expose] def imp {R : Type*} (φ ψ : Formula R) : Formula R :=
  (φ.not).or ψ

/-- Bi-implication `φ ↔ ψ`. -/
@[expose] def iff {R : Type*} (φ ψ : Formula R) : Formula R :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Index inequality `s₁ < s₂` encoded via `IndTerm.ltChar`
(`BA-SoS-full-version.tex:1254-1256`). -/
@[expose] def ltInd {R : Type*} (s₁ s₂ : IndTerm) : Formula R :=
  .eqInd (.ltChar s₁ s₂) .one

/-- Closed tautological truth `0 =_ind 0`. -/
@[expose] def verum (R : Type*) : Formula R :=
  .eqInd .zero .zero

/-- Closed contradiction `¬(0 =_ind 0)`. -/
@[expose] def falsum (R : Type*) : Formula R :=
  (verum R).not

/-- Local closure of a `Formula` below bound-index depth `di` and bound-ring depth `dr`. -/
@[expose] def IsLCAt {R : Type*} (di dr : ℕ) : Formula R → Prop
  | .eqInd s₁ s₂ => s₁.IsLCAt di ∧ s₂.IsLCAt di
  | .eqRing t₁ t₂ => t₁.IsLCAt di dr ∧ t₂.IsLCAt di dr
  | .not φ => φ.IsLCAt di dr
  | .or φ ψ => φ.IsLCAt di dr ∧ ψ.IsLCAt di dr
  | .and φ ψ => φ.IsLCAt di dr ∧ ψ.IsLCAt di dr
  | .forallInd _ body => body.IsLCAt (di + 1) dr
  | .existsInd _ body => body.IsLCAt (di + 1) dr
  | .forallRing _ body => body.IsLCAt di (dr + 1)
  | .existsRing _ body => body.IsLCAt di (dr + 1)

/-- Locally closed `Formula` (`IsLCAt 0 0`). -/
abbrev IsLC {R : Type*} (φ : Formula R) : Prop :=
  φ.IsLCAt 0 0

theorem verum_isLC (R : Type*) : (verum R).IsLC :=
  ⟨IndTerm.zero_isLC, IndTerm.zero_isLC⟩

theorem falsum_isLC (R : Type*) : (falsum R).IsLC :=
  verum_isLC R

/-- Assignment-independent degree upper bound for the polynomial equations in the translation of an
`IsIndPC` formula. -/
@[expose] def eqDeg {R : Type*} : Formula R → ℕ
  | .eqInd _ _ => 0
  | .eqRing t₁ t₂ => max t₁.mulDeg t₂.mulDeg
  | .not _ => 0
  | .or φ ψ => φ.eqDeg + ψ.eqDeg
  | .and φ ψ => max φ.eqDeg ψ.eqDeg
  | .forallInd _ body => body.eqDeg
  | .existsInd _ _ => 0
  | .forallRing _ body => body.eqDeg
  | .existsRing _ _ => 0

/-- Open bound index variable `k` with `u` in a `Formula`. -/
@[expose] def openInd {R : Type*} (k : ℕ) (u : IndTerm) : Formula R → Formula R
  | .eqInd s₁ s₂ => .eqInd (s₁.openInd k u) (s₂.openInd k u)
  | .eqRing t₁ t₂ => .eqRing (t₁.openInd k u) (t₂.openInd k u)
  | .not φ => .not (φ.openInd k u)
  | .or φ ψ => .or (φ.openInd k u) (ψ.openInd k u)
  | .and φ ψ => .and (φ.openInd k u) (ψ.openInd k u)
  | .forallInd v body => .forallInd v (body.openInd (k + 1) u)
  | .existsInd v body => .existsInd v (body.openInd (k + 1) u)
  | .forallRing y body => .forallRing y (body.openInd k u)
  | .existsRing y body => .existsRing y (body.openInd k u)

/-- Open bound ring variable `k` with `r` in a `Formula`. -/
@[expose] def openRing {R : Type*} (k : ℕ) (r : RingTerm R) : Formula R → Formula R
  | .eqInd s₁ s₂ => .eqInd s₁ s₂
  | .eqRing t₁ t₂ => .eqRing (t₁.openRing k r) (t₂.openRing k r)
  | .not φ => .not (φ.openRing k r)
  | .or φ ψ => .or (φ.openRing k r) (ψ.openRing k r)
  | .and φ ψ => .and (φ.openRing k r) (ψ.openRing k r)
  | .forallInd v body => .forallInd v (body.openRing k r)
  | .existsInd v body => .existsInd v (body.openRing k r)
  | .forallRing y body => .forallRing y (body.openRing (k + 1) r)
  | .existsRing y body => .existsRing y (body.openRing (k + 1) r)

/-- Close free index variable `i` to bound index `k` in a `Formula`. -/
@[expose] def closeInd {R : Type*} (k i : ℕ) : Formula R → Formula R
  | .eqInd s₁ s₂ => .eqInd (s₁.closeInd k i) (s₂.closeInd k i)
  | .eqRing t₁ t₂ => .eqRing (t₁.closeInd k i) (t₂.closeInd k i)
  | .not φ => .not (φ.closeInd k i)
  | .or φ ψ => .or (φ.closeInd k i) (ψ.closeInd k i)
  | .and φ ψ => .and (φ.closeInd k i) (ψ.closeInd k i)
  | .forallInd v body => .forallInd v (body.closeInd (k + 1) i)
  | .existsInd v body => .existsInd v (body.closeInd (k + 1) i)
  | .forallRing y body => .forallRing y (body.closeInd k i)
  | .existsRing y body => .existsRing y (body.closeInd k i)

/-- Close free ring variable `y` to bound ring index `k` in a `Formula`. -/
@[expose] def closeRing {R : Type*} (k y : ℕ) : Formula R → Formula R
  | .eqInd s₁ s₂ => .eqInd s₁ s₂
  | .eqRing t₁ t₂ => .eqRing (t₁.closeRing k y) (t₂.closeRing k y)
  | .not φ => .not (φ.closeRing k y)
  | .or φ ψ => .or (φ.closeRing k y) (ψ.closeRing k y)
  | .and φ ψ => .and (φ.closeRing k y) (ψ.closeRing k y)
  | .forallInd v body => .forallInd v (body.closeRing k y)
  | .existsInd v body => .existsInd v (body.closeRing k y)
  | .forallRing z body => .forallRing z (body.closeRing (k + 1) y)
  | .existsRing z body => .existsRing z (body.closeRing (k + 1) y)

/-- Smart constructor $\forall i,\, \varphi(i)$ abstracting free index variable `i`. -/
@[expose] def mkForallInd {R : Type*} (i : ℕ) (φ : Formula R) : Formula R :=
  .forallInd i (φ.closeInd 0 i)

/-- Smart constructor $\exists i,\, \varphi(i)$ abstracting free index variable `i`. -/
@[expose] def mkExistsInd {R : Type*} (i : ℕ) (φ : Formula R) : Formula R :=
  .existsInd i (φ.closeInd 0 i)

/-- Smart constructor $\forall y,\, \varphi(y)$ abstracting free ring variable `y`. -/
@[expose] def mkForallRing {R : Type*} (y : ℕ) (φ : Formula R) : Formula R :=
  .forallRing y (φ.closeRing 0 y)

/-- Smart constructor $\exists y,\, \varphi(y)$ abstracting free ring variable `y`. -/
@[expose] def mkExistsRing {R : Type*} (y : ℕ) (φ : Formula R) : Formula R :=
  .existsRing y (φ.closeRing 0 y)

/-- Simultaneous capture-free substitution on free variables of a `Formula`. -/
@[expose] def psubst {R : Type*} (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm R) : Formula R → Formula R
  | .eqInd s₁ s₂ => .eqInd (s₁.psubst σ_i) (s₂.psubst σ_i)
  | .eqRing t₁ t₂ => .eqRing (t₁.psubst σ_i σ_r) (t₂.psubst σ_i σ_r)
  | .not φ => .not (φ.psubst σ_i σ_r)
  | .or φ ψ => .or (φ.psubst σ_i σ_r) (ψ.psubst σ_i σ_r)
  | .and φ ψ => .and (φ.psubst σ_i σ_r) (ψ.psubst σ_i σ_r)
  | .forallInd v body => .forallInd v (body.psubst σ_i σ_r)
  | .existsInd v body => .existsInd v (body.psubst σ_i σ_r)
  | .forallRing y body => .forallRing y (body.psubst σ_i σ_r)
  | .existsRing y body => .existsRing y (body.psubst σ_i σ_r)

/-- Single-variable index substitution `φ[i := u]`. -/
@[expose] def substInd {R : Type*} (φ : Formula R) (i : ℕ) (u : IndTerm) : Formula R :=
  φ.psubst (Function.update IndTerm.fvar i u) RingTerm.fvar

/-- Single-variable ring substitution `φ[y := r]`. -/
@[expose] def substRing {R : Type*} (φ : Formula R) (y : ℕ) (r : RingTerm R) : Formula R :=
  φ.psubst IndTerm.fvar (Function.update RingTerm.fvar y r)

/-- Computable finite set of free index variables of a `Formula`. -/
@[expose] def freeIndVars {R : Type*} : Formula R → Finset ℕ
  | .eqInd s₁ s₂ => s₁.freeIndVars ∪ s₂.freeIndVars
  | .eqRing t₁ t₂ => t₁.freeIndVars ∪ t₂.freeIndVars
  | .not φ => φ.freeIndVars
  | .or φ ψ => φ.freeIndVars ∪ ψ.freeIndVars
  | .and φ ψ => φ.freeIndVars ∪ ψ.freeIndVars
  | .forallInd _ body => body.freeIndVars
  | .existsInd _ body => body.freeIndVars
  | .forallRing _ body => body.freeIndVars
  | .existsRing _ body => body.freeIndVars

/-- Computable finite set of free ring variables of a `Formula`. -/
@[expose] def freeRingVars {R : Type*} : Formula R → Finset ℕ
  | .eqInd _ _ => ∅
  | .eqRing t₁ t₂ => t₁.freeRingVars ∪ t₂.freeRingVars
  | .not φ => φ.freeRingVars
  | .or φ ψ => φ.freeRingVars ∪ ψ.freeRingVars
  | .and φ ψ => φ.freeRingVars ∪ ψ.freeRingVars
  | .forallInd _ body => body.freeRingVars
  | .existsInd _ body => body.freeRingVars
  | .forallRing _ body => body.freeRingVars
  | .existsRing _ body => body.freeRingVars

/-- Logical connective depth of a formula (invariant under `openInd`, `openRing`, and `psubst`). -/
@[expose] def logicalSize {R : Type*} : Formula R → ℕ
  | .eqInd _ _ => 0
  | .eqRing _ _ => 0
  | .not φ => φ.logicalSize + 1
  | .or φ ψ => max φ.logicalSize ψ.logicalSize + 1
  | .and φ ψ => max φ.logicalSize ψ.logicalSize + 1
  | .forallInd _ body => body.logicalSize + 1
  | .existsInd _ body => body.logicalSize + 1
  | .forallRing _ body => body.logicalSize + 1
  | .existsRing _ body => body.logicalSize + 1

end Formula

/-! ### 2. Mention Predicates (`def:mention`) & Pure-Index Fragment -/

/-- Whether an `IndTerm` mentions index variable `i` (`def:mention`,
`BA-SoS-full-version.tex:1266-1272`). -/
@[expose] def IndTerm.mentionsIndVar (i : ℕ) : IndTerm → Prop
  | .fvar j => j = i
  | .bvar _ => False
  | .app _ _ args => ∃ j, (args j).mentionsIndVar i

/-- Whether a `RingTerm` mentions index variable `i` (`def:mention`, including `bigSum` bound
variable names). -/
@[expose] def RingTerm.mentionsIndVar {R : Type*} (i : ℕ) : RingTerm R → Prop
  | .fvar _ => False
  | .bvar _ => False
  | .oracle s => s.mentionsIndVar i
  | .app _ _ args => ∃ j, (args j).mentionsIndVar i
  | .add t₁ t₂ => t₁.mentionsIndVar i ∨ t₂.mentionsIndVar i
  | .neg t => t.mentionsIndVar i
  | .mul t₁ t₂ => t₁.mentionsIndVar i ∨ t₂.mentionsIndVar i
  | .bigSum v bound body => v = i ∨ bound.mentionsIndVar i ∨ body.mentionsIndVar i

/-- Whether a `RingTerm` mentions ring variable `y`. -/
@[expose] def RingTerm.mentionsRingVar {R : Type*} (y : ℕ) : RingTerm R → Prop
  | .fvar z => z = y
  | .bvar _ => False
  | .oracle _ => False
  | .app _ _ _ => False
  | .add t₁ t₂ => t₁.mentionsRingVar y ∨ t₂.mentionsRingVar y
  | .neg t => t.mentionsRingVar y
  | .mul t₁ t₂ => t₁.mentionsRingVar y ∨ t₂.mentionsRingVar y
  | .bigSum _ _ body => body.mentionsRingVar y

/-- Whether a `RingTerm` mentions the oracle symbol $X$. -/
@[expose] def RingTerm.mentionsOracle {R : Type*} : RingTerm R → Prop
  | .fvar _ => False
  | .bvar _ => False
  | .oracle _ => True
  | .app _ _ _ => False
  | .add t₁ t₂ => t₁.mentionsOracle ∨ t₂.mentionsOracle
  | .neg t => t.mentionsOracle
  | .mul t₁ t₂ => t₁.mentionsOracle ∨ t₂.mentionsOracle
  | .bigSum _ _ body => body.mentionsOracle

/-- Computable test checking that a `RingTerm` mentions neither $X$ nor any ring variable. -/
@[expose] def RingTerm.isPureIndex {R : Type*} : RingTerm R → Bool
  | .fvar _ => false
  | .bvar _ => false
  | .oracle _ => false
  | .app _ _ _ => true
  | .add t₁ t₂ => t₁.isPureIndex && t₂.isPureIndex
  | .neg t => t.isPureIndex
  | .mul t₁ t₂ => t₁.isPureIndex && t₂.isPureIndex
  | .bigSum _ _ body => body.isPureIndex

/-- Whether a `Formula` mentions index variable `i` (`def:mention`). -/
@[expose] def Formula.mentionsIndVar {R : Type*} (i : ℕ) : Formula R → Prop
  | .eqInd s₁ s₂ => s₁.mentionsIndVar i ∨ s₂.mentionsIndVar i
  | .eqRing t₁ t₂ => t₁.mentionsIndVar i ∨ t₂.mentionsIndVar i
  | .not φ => φ.mentionsIndVar i
  | .or φ ψ => φ.mentionsIndVar i ∨ ψ.mentionsIndVar i
  | .and φ ψ => φ.mentionsIndVar i ∨ ψ.mentionsIndVar i
  | .forallInd j body => j = i ∨ body.mentionsIndVar i
  | .existsInd j body => j = i ∨ body.mentionsIndVar i
  | .forallRing _ body => body.mentionsIndVar i
  | .existsRing _ body => body.mentionsIndVar i

/-- Whether a `Formula` mentions ring variable `y` (`def:mention`). -/
@[expose] def Formula.mentionsRingVar {R : Type*} (y : ℕ) : Formula R → Prop
  | .eqInd _ _ => False
  | .eqRing t₁ t₂ => t₁.mentionsRingVar y ∨ t₂.mentionsRingVar y
  | .not φ => φ.mentionsRingVar y
  | .or φ ψ => φ.mentionsRingVar y ∨ ψ.mentionsRingVar y
  | .and φ ψ => φ.mentionsRingVar y ∨ ψ.mentionsRingVar y
  | .forallInd _ body => body.mentionsRingVar y
  | .existsInd _ body => body.mentionsRingVar y
  | .forallRing z body => z = y ∨ body.mentionsRingVar y
  | .existsRing z body => z = y ∨ body.mentionsRingVar y

/-- Whether a `Formula` mentions the oracle symbol $X$ (`def:mention`). -/
@[expose] def Formula.mentionsOracle {R : Type*} : Formula R → Prop
  | .eqInd _ _ => False
  | .eqRing t₁ t₂ => t₁.mentionsOracle ∨ t₂.mentionsOracle
  | .not φ => φ.mentionsOracle
  | .or φ ψ => φ.mentionsOracle ∨ ψ.mentionsOracle
  | .and φ ψ => φ.mentionsOracle ∨ ψ.mentionsOracle
  | .forallInd _ body => body.mentionsOracle
  | .existsInd _ body => body.mentionsOracle
  | .forallRing _ body => body.mentionsOracle
  | .existsRing _ body => body.mentionsOracle

/-- Computable test checking that a `Formula` mentions neither $X$ nor any ring variable
(`BA-SoS-full-version.tex:1304`, `1360`, `1975`). -/
@[expose] def Formula.isPureIndex {R : Type*} : Formula R → Bool
  | .eqInd _ _ => true
  | .eqRing t₁ t₂ => t₁.isPureIndex && t₂.isPureIndex
  | .not φ => φ.isPureIndex
  | .or φ ψ => φ.isPureIndex && ψ.isPureIndex
  | .and φ ψ => φ.isPureIndex && ψ.isPureIndex
  | .forallInd _ body => body.isPureIndex
  | .existsInd _ body => body.isPureIndex
  | .forallRing _ _ => false
  | .existsRing _ _ => false

/-- For locally closed formulas, `Formula.isPureIndex = true` is equivalent to mentioning neither
$X$ nor any ring variable (`def:mention`). -/
theorem Formula.isPureIndex_eq_true_iff_of_isLC {R : Type*} {φ : Formula R} (hLC : φ.IsLC) :
    φ.isPureIndex = true ↔ ¬ φ.mentionsOracle ∧ ∀ y, ¬ φ.mentionsRingVar y := by
  have hring : ∀ (t : RingTerm R) (di : ℕ), t.IsLCAt di 0 →
      (t.isPureIndex = true ↔ ¬ t.mentionsOracle ∧ ∀ y, ¬ t.mentionsRingVar y) := by
    intro t
    induction t with
    | fvar z =>
      intro _ _
      simp only [RingTerm.isPureIndex, Bool.false_eq_true, RingTerm.mentionsOracle,
        not_false_eq_true, true_and, RingTerm.mentionsRingVar, false_iff, not_forall, not_not]
      exact ⟨z, rfl⟩
    | bvar k => intro _ hk; exact False.elim (Nat.not_lt_zero k hk)
    | oracle _ => intro _ _; simp [RingTerm.isPureIndex, RingTerm.mentionsOracle]
    | app _ _ _ =>
      intro _ _
      simp [RingTerm.isPureIndex, RingTerm.mentionsOracle, RingTerm.mentionsRingVar]
    | add t₁ t₂ ih₁ ih₂ =>
      intro di ⟨h₁, h₂⟩
      simp only [RingTerm.isPureIndex, Bool.and_eq_true, ih₁ di h₁, ih₂ di h₂,
        RingTerm.mentionsOracle, RingTerm.mentionsRingVar]
      exact ⟨fun ⟨⟨o₁, r₁⟩, ⟨o₂, r₂⟩⟩ ↦ ⟨not_or.mpr ⟨o₁, o₂⟩, fun y ↦ not_or.mpr ⟨r₁ y, r₂ y⟩⟩,
        fun ⟨o, r⟩ ↦ ⟨⟨(not_or.mp o).1, fun y ↦ (not_or.mp (r y)).1⟩,
          ⟨(not_or.mp o).2, fun y ↦ (not_or.mp (r y)).2⟩⟩⟩
    | neg t ih =>
      intro di ht
      simpa [RingTerm.isPureIndex, RingTerm.mentionsOracle,
        RingTerm.mentionsRingVar] using ih di ht
    | mul t₁ t₂ ih₁ ih₂ =>
      intro di ⟨h₁, h₂⟩
      simp only [RingTerm.isPureIndex, Bool.and_eq_true, ih₁ di h₁, ih₂ di h₂,
        RingTerm.mentionsOracle, RingTerm.mentionsRingVar]
      exact ⟨fun ⟨⟨o₁, r₁⟩, ⟨o₂, r₂⟩⟩ ↦ ⟨not_or.mpr ⟨o₁, o₂⟩, fun y ↦ not_or.mpr ⟨r₁ y, r₂ y⟩⟩,
        fun ⟨o, r⟩ ↦ ⟨⟨(not_or.mp o).1, fun y ↦ (not_or.mp (r y)).1⟩,
          ⟨(not_or.mp o).2, fun y ↦ (not_or.mp (r y)).2⟩⟩⟩
    | bigSum _ _ body ih =>
      intro di ⟨_, hb⟩
      simpa [RingTerm.isPureIndex, RingTerm.mentionsOracle, RingTerm.mentionsRingVar] using
        ih (di + 1) hb
  have hform : ∀ (ψ : Formula R) (di : ℕ), ψ.IsLCAt di 0 →
      (ψ.isPureIndex = true ↔ ¬ ψ.mentionsOracle ∧ ∀ y, ¬ ψ.mentionsRingVar y) := by
    intro ψ
    induction ψ with
    | eqInd _ _ => intro _ _; simp [isPureIndex, mentionsOracle, mentionsRingVar]
    | eqRing t₁ t₂ =>
      intro di ⟨h₁, h₂⟩
      simp only [isPureIndex, Bool.and_eq_true, hring t₁ di h₁, hring t₂ di h₂, mentionsOracle,
        mentionsRingVar]
      exact ⟨fun ⟨⟨o₁, r₁⟩, ⟨o₂, r₂⟩⟩ ↦ ⟨not_or.mpr ⟨o₁, o₂⟩, fun y ↦ not_or.mpr ⟨r₁ y, r₂ y⟩⟩,
        fun ⟨o, r⟩ ↦ ⟨⟨(not_or.mp o).1, fun y ↦ (not_or.mp (r y)).1⟩,
          ⟨(not_or.mp o).2, fun y ↦ (not_or.mp (r y)).2⟩⟩⟩
    | not ψ ih =>
      intro di h
      simpa [isPureIndex, mentionsOracle, mentionsRingVar] using ih di h
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      intro di ⟨h₁, h₂⟩
      simp only [isPureIndex, Bool.and_eq_true, ih₁ di h₁, ih₂ di h₂, mentionsOracle,
        mentionsRingVar]
      exact ⟨fun ⟨⟨o₁, r₁⟩, ⟨o₂, r₂⟩⟩ ↦ ⟨not_or.mpr ⟨o₁, o₂⟩, fun y ↦ not_or.mpr ⟨r₁ y, r₂ y⟩⟩,
        fun ⟨o, r⟩ ↦ ⟨⟨(not_or.mp o).1, fun y ↦ (not_or.mp (r y)).1⟩,
          ⟨(not_or.mp o).2, fun y ↦ (not_or.mp (r y)).2⟩⟩⟩
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      intro di ⟨h₁, h₂⟩
      simp only [isPureIndex, Bool.and_eq_true, ih₁ di h₁, ih₂ di h₂, mentionsOracle,
        mentionsRingVar]
      exact ⟨fun ⟨⟨o₁, r₁⟩, ⟨o₂, r₂⟩⟩ ↦ ⟨not_or.mpr ⟨o₁, o₂⟩, fun y ↦ not_or.mpr ⟨r₁ y, r₂ y⟩⟩,
        fun ⟨o, r⟩ ↦ ⟨⟨(not_or.mp o).1, fun y ↦ (not_or.mp (r y)).1⟩,
          ⟨(not_or.mp o).2, fun y ↦ (not_or.mp (r y)).2⟩⟩⟩
    | forallInd _ body ih =>
      intro di h
      simpa [isPureIndex, mentionsOracle, mentionsRingVar] using ih (di + 1) h
    | existsInd _ body ih =>
      intro di h
      simpa [isPureIndex, mentionsOracle, mentionsRingVar] using ih (di + 1) h
    | forallRing y _ =>
      intro _ _
      simp only [isPureIndex, Bool.false_eq_true, mentionsRingVar, false_iff, not_and,
        not_forall, not_not]
      exact fun _ ↦ ⟨y, Or.inl rfl⟩
    | existsRing y _ =>
      intro _ _
      simp only [isPureIndex, Bool.false_eq_true, mentionsRingVar, false_iff, not_and,
        not_forall, not_not]
      exact fun _ ↦ ⟨y, Or.inl rfl⟩
  exact hform φ 0 hLC

/-! ### 3. Core Locally-Nameless Structural Identities & $\Phi_=^{\mathcal{R}}$ -/

theorem IndTerm.isLCAt_mono {s : IndTerm} {d₁ d₂ : ℕ} (h : s.IsLCAt d₁) (hle : d₁ ≤ d₂) :
    s.IsLCAt d₂ := by
  induction s with
  | fvar _ => trivial
  | bvar k => exact Nat.lt_of_lt_of_le h hle
  | app _ _ _ ih => exact fun j ↦ ih j (h j)

alias IndTerm.IsLCAt.isLCAt_mono := IndTerm.isLCAt_mono
alias IndTerm.IsLCAt.succ_isLCAt := IndTerm.succ_isLCAt
alias IndTerm.IsLCAt.succ_isLC := IndTerm.succ_isLC

theorem RingTerm.isLCAt_mono {R : Type*} {t : RingTerm R} {di₁ di₂ dr₁ dr₂ : ℕ}
    (h : t.IsLCAt di₁ dr₁) (hi : di₁ ≤ di₂) (hr : dr₁ ≤ dr₂) :
    t.IsLCAt di₂ dr₂ := by
  induction t generalizing di₁ di₂ with
  | fvar _ => trivial
  | bvar k => exact Nat.lt_of_lt_of_le h hr
  | oracle _ => exact h.isLCAt_mono hi
  | app _ _ _ => exact fun j ↦ (h j).isLCAt_mono hi
  | add _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hi, ih₂ h.2 hi⟩
  | neg _ ih => exact ih h hi
  | mul _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hi, ih₂ h.2 hi⟩
  | bigSum _ _ _ ih => exact ⟨h.1.isLCAt_mono hi, ih h.2 (Nat.add_le_add_right hi 1)⟩

alias RingTerm.IsLCAt.isLCAt_mono := RingTerm.isLCAt_mono

theorem Formula.isLCAt_mono {R : Type*} {φ : Formula R} {di₁ di₂ dr₁ dr₂ : ℕ}
    (h : φ.IsLCAt di₁ dr₁) (hi : di₁ ≤ di₂) (hr : dr₁ ≤ dr₂) :
    φ.IsLCAt di₂ dr₂ := by
  induction φ generalizing di₁ di₂ dr₁ dr₂ with
  | eqInd _ _ => exact ⟨h.1.isLCAt_mono hi, h.2.isLCAt_mono hi⟩
  | eqRing _ _ => exact ⟨h.1.isLCAt_mono hi hr, h.2.isLCAt_mono hi hr⟩
  | not _ ih => exact ih h hi hr
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hi hr, ih₂ h.2 hi hr⟩
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hi hr, ih₂ h.2 hi hr⟩
  | forallInd _ _ ih => exact ih h (Nat.add_le_add_right hi 1) hr
  | existsInd _ _ ih => exact ih h (Nat.add_le_add_right hi 1) hr
  | forallRing _ _ ih => exact ih h hi (Nat.add_le_add_right hr 1)
  | existsRing _ _ ih => exact ih h hi (Nat.add_le_add_right hr 1)

alias Formula.IsLCAt.isLCAt_mono := Formula.isLCAt_mono

theorem IndTerm.closeInd_isLCAt {s : IndTerm} {d : ℕ} (i : ℕ) (h : s.IsLCAt d) :
    (s.closeInd d i).IsLCAt (d + 1) := by
  induction s with
  | fvar j => by_cases hji : j = i <;> simp [closeInd, IsLCAt, hji]
  | bvar m => exact Nat.lt_succ_of_lt h
  | app _ _ _ ih => exact fun j ↦ ih j (h j)

alias IndTerm.IsLCAt.closeInd_isLCAt := IndTerm.closeInd_isLCAt

theorem RingTerm.closeInd_isLCAt {R : Type*} {t : RingTerm R} {di dr : ℕ} (i : ℕ)
    (h : t.IsLCAt di dr) : (t.closeInd di i).IsLCAt (di + 1) dr := by
  induction t generalizing di with
  | fvar _ => trivial
  | bvar _ => exact h
  | oracle _ => exact h.closeInd_isLCAt i
  | app _ _ _ => exact fun j ↦ (h j).closeInd_isLCAt i
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | neg _ ih => exact ih h
  | bigSum _ _ _ ih => exact ⟨h.1.closeInd_isLCAt i, ih h.2⟩

alias RingTerm.IsLCAt.closeInd_isLCAt := RingTerm.closeInd_isLCAt

theorem Formula.closeInd_isLCAt {R : Type*} {φ : Formula R} {di dr : ℕ} (i : ℕ)
    (h : φ.IsLCAt di dr) : (φ.closeInd di i).IsLCAt (di + 1) dr := by
  induction φ generalizing di dr with
  | eqInd _ _ => exact ⟨h.1.closeInd_isLCAt i, h.2.closeInd_isLCAt i⟩
  | eqRing _ _ => exact ⟨h.1.closeInd_isLCAt i, h.2.closeInd_isLCAt i⟩
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    exact ih h
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

alias Formula.IsLCAt.closeInd_isLCAt := Formula.closeInd_isLCAt

theorem RingTerm.closeRing_isLCAt {R : Type*} {t : RingTerm R} {di dr : ℕ} (y : ℕ)
    (h : t.IsLCAt di dr) : (t.closeRing dr y).IsLCAt di (dr + 1) := by
  induction t generalizing di with
  | fvar z => by_cases hzy : z = y <;> simp [closeRing, IsLCAt, hzy]
  | bvar m => exact Nat.lt_succ_of_lt h
  | oracle _ | app _ _ _ => exact h
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | neg _ ih => exact ih h
  | bigSum _ _ _ ih => exact ⟨h.1, ih h.2⟩

alias RingTerm.IsLCAt.closeRing_isLCAt := RingTerm.closeRing_isLCAt

theorem Formula.closeRing_isLCAt {R : Type*} {φ : Formula R} {di dr : ℕ} (y : ℕ)
    (h : φ.IsLCAt di dr) : (φ.closeRing dr y).IsLCAt di (dr + 1) := by
  induction φ generalizing di dr with
  | eqInd _ _ => exact h
  | eqRing _ _ => exact ⟨h.1.closeRing_isLCAt y, h.2.closeRing_isLCAt y⟩
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    exact ih h
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

alias Formula.IsLCAt.closeRing_isLCAt := Formula.closeRing_isLCAt

theorem IndTerm.openInd_isLCAt {s u : IndTerm} {d : ℕ} (hs : s.IsLCAt (d + 1)) (hu : u.IsLCAt d) :
    (s.openInd d u).IsLCAt d := by
  induction s with
  | fvar _ => trivial
  | bvar j =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · simp [openInd, hlt.ne, IsLCAt, hlt]
    · simpa [openInd] using hu
  | app _ _ _ ih => exact fun j ↦ ih j (hs j)

alias IndTerm.IsLCAt.openInd_isLCAt := IndTerm.openInd_isLCAt

theorem RingTerm.openInd_isLCAt {R : Type*} {t : RingTerm R} {u : IndTerm} {di dr : ℕ}
    (ht : t.IsLCAt (di + 1) dr) (hu : u.IsLCAt di) : (t.openInd di u).IsLCAt di dr := by
  induction t generalizing di with
  | fvar _ => trivial
  | bvar _ => exact ht
  | oracle _ => exact ht.openInd_isLCAt hu
  | app _ _ _ => exact fun j ↦ (ht j).openInd_isLCAt hu
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1 hu, ih₂ ht.2 hu⟩
  | neg _ ih => exact ih ht hu
  | bigSum _ _ _ ih => exact ⟨ht.1.openInd_isLCAt hu, ih ht.2 (hu.isLCAt_mono (Nat.le_succ di))⟩

alias RingTerm.IsLCAt.openInd_isLCAt := RingTerm.openInd_isLCAt

theorem Formula.openInd_isLCAt {R : Type*} {φ : Formula R} {u : IndTerm} {di dr : ℕ}
    (hφ : φ.IsLCAt (di + 1) dr) (hu : u.IsLCAt di) : (φ.openInd di u).IsLCAt di dr := by
  induction φ generalizing di dr with
  | eqInd _ _ => exact ⟨hφ.1.openInd_isLCAt hu, hφ.2.openInd_isLCAt hu⟩
  | eqRing _ _ => exact ⟨hφ.1.openInd_isLCAt hu, hφ.2.openInd_isLCAt hu⟩
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => exact ih hφ hu
  | forallInd _ _ ih | existsInd _ _ ih => exact ih hφ (hu.isLCAt_mono (Nat.le_succ di))
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1 hu, ih₂ hφ.2 hu⟩

alias Formula.IsLCAt.openInd_isLCAt := Formula.openInd_isLCAt

theorem RingTerm.openRing_isLCAt {R : Type*} {t r : RingTerm R} {di dr : ℕ}
    (ht : t.IsLCAt di (dr + 1)) (hr : r.IsLCAt di dr) : (t.openRing dr r).IsLCAt di dr := by
  induction t generalizing di with
  | fvar _ => trivial
  | bvar j =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · simp [openRing, hlt.ne, IsLCAt, hlt]
    · simpa [openRing] using hr
  | oracle _ | app _ _ _ => exact ht
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1 hr, ih₂ ht.2 hr⟩
  | neg _ ih => exact ih ht hr
  | bigSum _ _ _ ih => exact ⟨ht.1, ih ht.2 (hr.isLCAt_mono (Nat.le_succ di) le_rfl)⟩

alias RingTerm.IsLCAt.openRing_isLCAt := RingTerm.openRing_isLCAt

theorem Formula.openRing_isLCAt {R : Type*} {φ : Formula R} {r : RingTerm R} {di dr : ℕ}
    (hφ : φ.IsLCAt di (dr + 1)) (hr : r.IsLCAt di dr) : (φ.openRing dr r).IsLCAt di dr := by
  induction φ generalizing di dr with
  | eqInd _ _ => exact hφ
  | eqRing _ _ => exact ⟨hφ.1.openRing_isLCAt hr, hφ.2.openRing_isLCAt hr⟩
  | not _ ih => exact ih hφ hr
  | forallInd _ _ ih | existsInd _ _ ih => exact ih hφ (hr.isLCAt_mono (Nat.le_succ di) le_rfl)
  | forallRing _ _ ih | existsRing _ _ ih => exact ih hφ (hr.isLCAt_mono le_rfl (Nat.le_succ dr))
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1 hr, ih₂ hφ.2 hr⟩

alias Formula.IsLCAt.openRing_isLCAt := Formula.openRing_isLCAt

theorem IndTerm.psubst_isLCAt {s : IndTerm} {d : ℕ} {σ_i : ℕ → IndTerm}
    (hs : s.IsLCAt d) (hσi : ∀ v, (σ_i v).IsLC) : (s.psubst σ_i).IsLCAt d := by
  induction s with
  | fvar v => exact (hσi v).isLCAt_mono (Nat.zero_le d)
  | bvar _ => exact hs
  | app _ _ _ ih => exact fun j ↦ ih j (hs j)

alias IndTerm.IsLCAt.psubst_isLCAt := IndTerm.psubst_isLCAt

theorem RingTerm.psubst_isLCAt {R : Type*} {t : RingTerm R} {di dr : ℕ}
    {σ_i : ℕ → IndTerm} {σ_r : ℕ → RingTerm R}
    (ht : t.IsLCAt di dr) (hσi : ∀ v, (σ_i v).IsLC) (hσr : ∀ y, (σ_r y).IsLC) :
    (t.psubst σ_i σ_r).IsLCAt di dr := by
  induction t generalizing di with
  | fvar y => exact (hσr y).isLCAt_mono (Nat.zero_le di) (Nat.zero_le dr)
  | bvar _ => exact ht
  | oracle _ => exact ht.psubst_isLCAt hσi
  | app _ _ _ => exact fun j ↦ (ht j).psubst_isLCAt hσi
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | neg _ ih => exact ih ht
  | bigSum _ _ _ ih => exact ⟨ht.1.psubst_isLCAt hσi, ih ht.2⟩

alias RingTerm.IsLCAt.psubst_isLCAt := RingTerm.psubst_isLCAt

theorem Formula.psubst_isLCAt {R : Type*} {φ : Formula R} {di dr : ℕ}
    {σ_i : ℕ → IndTerm} {σ_r : ℕ → RingTerm R}
    (hφ : φ.IsLCAt di dr) (hσi : ∀ v, (σ_i v).IsLC) (hσr : ∀ y, (σ_r y).IsLC) :
    (φ.psubst σ_i σ_r).IsLCAt di dr := by
  induction φ generalizing di dr with
  | eqInd _ _ => exact ⟨hφ.1.psubst_isLCAt hσi, hφ.2.psubst_isLCAt hσi⟩
  | eqRing _ _ => exact ⟨hφ.1.psubst_isLCAt hσi hσr, hφ.2.psubst_isLCAt hσi hσr⟩
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    exact ih hφ
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩

alias Formula.IsLCAt.psubst_isLCAt := Formula.psubst_isLCAt

theorem IndTerm.openInd_of_isLCAt {s : IndTerm} {d : ℕ} (h : s.IsLCAt d) {k : ℕ} (hk : d ≤ k)
    (u : IndTerm) : s.openInd k u = s := by
  induction s with
  | fvar _ => rfl
  | bvar j =>
    have hj : j ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le h hk)
    simp [openInd, hj]
  | app _ _ _ ih =>
    simp only [openInd]
    congr 1
    funext j
    exact ih j (h j)

alias IndTerm.IsLCAt.openInd_of_isLCAt := IndTerm.openInd_of_isLCAt

theorem RingTerm.openInd_of_isLCAt {R : Type*} {t : RingTerm R} {di dr : ℕ} (h : t.IsLCAt di dr)
    {k : ℕ} (hk : di ≤ k) (u : IndTerm) : t.openInd k u = t := by
  induction t generalizing di k with
  | fvar _ => rfl
  | bvar _ => rfl
  | oracle _ => simp [openInd, h.openInd_of_isLCAt hk]
  | app _ _ _ =>
    simp only [openInd]
    congr 1
    funext j
    exact (h j).openInd_of_isLCAt hk u
  | add _ _ ih₁ ih₂ => simp [openInd, ih₁ h.1 hk, ih₂ h.2 hk]
  | neg _ ih => simp [openInd, ih h hk]
  | mul _ _ ih₁ ih₂ => simp [openInd, ih₁ h.1 hk, ih₂ h.2 hk]
  | bigSum _ _ _ ih =>
    simp [openInd, h.1.openInd_of_isLCAt hk, ih h.2 (Nat.add_le_add_right hk 1)]

alias RingTerm.IsLCAt.openInd_of_isLCAt := RingTerm.openInd_of_isLCAt

theorem RingTerm.openRing_of_isLCAt {R : Type*} {t : RingTerm R} {di dr : ℕ} (h : t.IsLCAt di dr)
    {k : ℕ} (hk : dr ≤ k) (r : RingTerm R) : t.openRing k r = t := by
  induction t generalizing di with
  | fvar _ => rfl
  | bvar j =>
    have hj : j ≠ k := Nat.ne_of_lt (Nat.lt_of_lt_of_le h hk)
    simp [openRing, hj]
  | oracle _ => rfl
  | app _ _ _ => rfl
  | add _ _ ih₁ ih₂ => simp [openRing, ih₁ h.1, ih₂ h.2]
  | neg _ ih => simp [openRing, ih h]
  | mul _ _ ih₁ ih₂ => simp [openRing, ih₁ h.1, ih₂ h.2]
  | bigSum _ _ _ ih => simp [openRing, ih h.2]

alias RingTerm.IsLCAt.openRing_of_isLCAt := RingTerm.openRing_of_isLCAt

theorem IndTerm.psubst_openInd {s u : IndTerm} (k : ℕ) {σ_i : ℕ → IndTerm}
    (hσ : ∀ v, (σ_i v).IsLC) :
    (s.openInd k u).psubst σ_i = (s.psubst σ_i).openInd k (u.psubst σ_i) := by
  induction s with
  | fvar v =>
    simp only [openInd, psubst]
    exact ((hσ v).openInd_of_isLCAt (Nat.zero_le k) _).symm
  | bvar j =>
    by_cases hjk : j = k <;> simp [openInd, psubst, hjk]
  | app _ _ _ ih =>
    simp [openInd, psubst, ih]

theorem RingTerm.psubst_openInd {R : Type*} {t : RingTerm R} {u : IndTerm} (k : ℕ)
    {σ_i : ℕ → IndTerm} {σ_r : ℕ → RingTerm R}
    (hσi : ∀ v, (σ_i v).IsLC) (hσr : ∀ y, (σ_r y).IsLC) :
    (t.openInd k u).psubst σ_i σ_r = (t.psubst σ_i σ_r).openInd k (u.psubst σ_i) := by
  induction t generalizing k with
  | fvar y =>
    simp only [openInd, psubst]
    exact ((hσr y).openInd_of_isLCAt (Nat.zero_le k) _).symm
  | bvar _ => rfl
  | oracle s => simp [openInd, psubst, s.psubst_openInd k hσi]
  | app _ _ args =>
    simp only [openInd, psubst]
    congr 1
    funext j
    exact (args j).psubst_openInd k hσi
  | add _ _ ih₁ ih₂ => simp [openInd, psubst, ih₁ k, ih₂ k]
  | neg _ ih => simp [openInd, psubst, ih k]
  | mul _ _ ih₁ ih₂ => simp [openInd, psubst, ih₁ k, ih₂ k]
  | bigSum _ _ _ ih => simp [openInd, psubst, IndTerm.psubst_openInd k hσi, ih (k + 1)]

theorem RingTerm.psubst_openRing {R : Type*} {t r : RingTerm R} (k : ℕ)
    {σ_i : ℕ → IndTerm} {σ_r : ℕ → RingTerm R} (hσr : ∀ y, (σ_r y).IsLC) :
    (t.openRing k r).psubst σ_i σ_r = (t.psubst σ_i σ_r).openRing k (r.psubst σ_i σ_r) := by
  induction t with
  | fvar y =>
    simp only [openRing, psubst]
    exact ((hσr y).openRing_of_isLCAt (Nat.zero_le k) _).symm
  | bvar j =>
    by_cases hjk : j = k <;> simp [openRing, psubst, hjk]
  | oracle _ => rfl
  | app _ _ _ => rfl
  | add _ _ ih₁ ih₂ => simp [openRing, psubst, ih₁, ih₂]
  | neg _ ih => simp [openRing, psubst, ih]
  | mul _ _ ih₁ ih₂ => simp [openRing, psubst, ih₁, ih₂]
  | bigSum _ _ _ ih => simp [openRing, psubst, ih]

theorem Formula.psubst_openInd {R : Type*} {φ : Formula R} {u : IndTerm} (k : ℕ)
    {σ_i : ℕ → IndTerm} {σ_r : ℕ → RingTerm R}
    (hσi : ∀ v, (σ_i v).IsLC) (hσr : ∀ y, (σ_r y).IsLC) :
    (φ.openInd k u).psubst σ_i σ_r = (φ.psubst σ_i σ_r).openInd k (u.psubst σ_i) := by
  induction φ generalizing k with
  | eqInd s₁ s₂ => simp [openInd, psubst, s₁.psubst_openInd k hσi, s₂.psubst_openInd k hσi]
  | eqRing t₁ t₂ =>
    simp [openInd, psubst, t₁.psubst_openInd k hσi hσr, t₂.psubst_openInd k hσi hσr]
  | not _ ih => simp [openInd, psubst, ih k]
  | or _ _ ih₁ ih₂ => simp [openInd, psubst, ih₁ k, ih₂ k]
  | and _ _ ih₁ ih₂ => simp [openInd, psubst, ih₁ k, ih₂ k]
  | forallInd _ _ ih => simp [openInd, psubst, ih (k + 1)]
  | existsInd _ _ ih => simp [openInd, psubst, ih (k + 1)]
  | forallRing _ _ ih => simp [openInd, psubst, ih k]
  | existsRing _ _ ih => simp [openInd, psubst, ih k]

theorem Formula.psubst_openRing {R : Type*} {φ : Formula R} {r : RingTerm R} (k : ℕ)
    {σ_i : ℕ → IndTerm} {σ_r : ℕ → RingTerm R} (hσr : ∀ y, (σ_r y).IsLC) :
    (φ.openRing k r).psubst σ_i σ_r = (φ.psubst σ_i σ_r).openRing k (r.psubst σ_i σ_r) := by
  induction φ generalizing k with
  | eqInd _ _ => rfl
  | eqRing t₁ t₂ => simp [openRing, psubst, t₁.psubst_openRing k hσr, t₂.psubst_openRing k hσr]
  | not _ ih => simp [openRing, psubst, ih k]
  | or _ _ ih₁ ih₂ => simp [openRing, psubst, ih₁ k, ih₂ k]
  | and _ _ ih₁ ih₂ => simp [openRing, psubst, ih₁ k, ih₂ k]
  | forallInd _ _ ih => simp [openRing, psubst, ih k]
  | existsInd _ _ ih => simp [openRing, psubst, ih k]
  | forallRing _ _ ih => simp [openRing, psubst, ih (k + 1)]
  | existsRing _ _ ih => simp [openRing, psubst, ih (k + 1)]

theorem IndTerm.psubst_congr {s : IndTerm} {σ₁ σ₂ : ℕ → IndTerm}
    (h : ∀ v ∈ s.freeIndVars, σ₁ v = σ₂ v) :
    s.psubst σ₁ = s.psubst σ₂ := by
  induction s with
  | fvar v => exact h v (Finset.mem_singleton_self v)
  | bvar _ => rfl
  | app _ _ _ ih =>
    simp only [psubst]
    congr 1
    funext j
    exact ih j fun v hv ↦ h v (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩)

theorem IndTerm.psubst_id (s : IndTerm) : s.psubst IndTerm.fvar = s := by
  induction s with
  | fvar _ => rfl
  | bvar _ => rfl
  | app _ _ _ ih => simp [psubst, ih]

theorem RingTerm.psubst_congr {R : Type*} {t : RingTerm R}
    {σi₁ σi₂ : ℕ → IndTerm} {σr₁ σr₂ : ℕ → RingTerm R}
    (hi : ∀ v ∈ t.freeIndVars, σi₁ v = σi₂ v)
    (hr : ∀ y ∈ t.freeRingVars, σr₁ y = σr₂ y) :
    t.psubst σi₁ σr₁ = t.psubst σi₂ σr₂ := by
  induction t with
  | fvar y => exact hr y (Finset.mem_singleton_self y)
  | bvar _ => rfl
  | oracle s => simp [psubst, s.psubst_congr hi]
  | app _ _ args =>
    simp only [psubst]
    congr 1
    funext j
    exact (args j).psubst_congr fun v hv ↦ hi v (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩)
  | add _ _ ih₁ ih₂ =>
    simp [psubst, ih₁ (fun v h ↦ hi v (Finset.mem_union_left _ h))
        (fun y h ↦ hr y (Finset.mem_union_left _ h)),
      ih₂ (fun v h ↦ hi v (Finset.mem_union_right _ h))
        (fun y h ↦ hr y (Finset.mem_union_right _ h))]
  | neg _ ih => simp [psubst, ih hi hr]
  | mul _ _ ih₁ ih₂ =>
    simp [psubst, ih₁ (fun v h ↦ hi v (Finset.mem_union_left _ h))
        (fun y h ↦ hr y (Finset.mem_union_left _ h)),
      ih₂ (fun v h ↦ hi v (Finset.mem_union_right _ h))
        (fun y h ↦ hr y (Finset.mem_union_right _ h))]
  | bigSum _ _ _ ih =>
    simp [psubst, IndTerm.psubst_congr fun v h ↦ hi v (Finset.mem_union_left _ h),
      ih (fun v h ↦ hi v (Finset.mem_union_right _ h)) hr]

theorem RingTerm.psubst_id {R : Type*} (t : RingTerm R) :
    t.psubst IndTerm.fvar RingTerm.fvar = t := by
  induction t with
  | fvar _ => rfl
  | bvar _ => rfl
  | oracle s => simp [psubst, s.psubst_id]
  | app _ _ _ => simp [psubst, IndTerm.psubst_id]
  | add _ _ ih₁ ih₂ => simp [psubst, ih₁, ih₂]
  | neg _ ih => simp [psubst, ih]
  | mul _ _ ih₁ ih₂ => simp [psubst, ih₁, ih₂]
  | bigSum _ _ _ ih => simp [psubst, IndTerm.psubst_id, ih]

theorem Formula.psubst_congr {R : Type*} {φ : Formula R}
    {σi₁ σi₂ : ℕ → IndTerm} {σr₁ σr₂ : ℕ → RingTerm R}
    (hi : ∀ v ∈ φ.freeIndVars, σi₁ v = σi₂ v)
    (hr : ∀ y ∈ φ.freeRingVars, σr₁ y = σr₂ y) :
    φ.psubst σi₁ σr₁ = φ.psubst σi₂ σr₂ := by
  induction φ with
  | eqInd s₁ s₂ =>
    simp [psubst, s₁.psubst_congr fun v h ↦ hi v (Finset.mem_union_left _ h),
      s₂.psubst_congr fun v h ↦ hi v (Finset.mem_union_right _ h)]
  | eqRing t₁ t₂ =>
    simp [psubst, t₁.psubst_congr (fun v h ↦ hi v (Finset.mem_union_left _ h))
        (fun y h ↦ hr y (Finset.mem_union_left _ h)),
      t₂.psubst_congr (fun v h ↦ hi v (Finset.mem_union_right _ h))
        (fun y h ↦ hr y (Finset.mem_union_right _ h))]
  | not _ ih => simp [psubst, ih hi hr]
  | or _ _ ih₁ ih₂ =>
    simp [psubst, ih₁ (fun v h ↦ hi v (Finset.mem_union_left _ h))
        (fun y h ↦ hr y (Finset.mem_union_left _ h)),
      ih₂ (fun v h ↦ hi v (Finset.mem_union_right _ h))
        (fun y h ↦ hr y (Finset.mem_union_right _ h))]
  | and _ _ ih₁ ih₂ =>
    simp [psubst, ih₁ (fun v h ↦ hi v (Finset.mem_union_left _ h))
        (fun y h ↦ hr y (Finset.mem_union_left _ h)),
      ih₂ (fun v h ↦ hi v (Finset.mem_union_right _ h))
        (fun y h ↦ hr y (Finset.mem_union_right _ h))]
  | forallInd _ _ ih => simp [psubst, ih hi hr]
  | existsInd _ _ ih => simp [psubst, ih hi hr]
  | forallRing _ _ ih => simp [psubst, ih hi hr]
  | existsRing _ _ ih => simp [psubst, ih hi hr]

theorem Formula.psubst_id {R : Type*} (φ : Formula R) :
    φ.psubst IndTerm.fvar RingTerm.fvar = φ := by
  induction φ with
  | eqInd _ _ => simp [psubst, IndTerm.psubst_id]
  | eqRing _ _ => simp [psubst, RingTerm.psubst_id]
  | not _ ih => simp [psubst, ih]
  | or _ _ ih₁ ih₂ => simp [psubst, ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [psubst, ih₁, ih₂]
  | forallInd _ _ ih => simp [psubst, ih]
  | existsInd _ _ ih => simp [psubst, ih]
  | forallRing _ _ ih => simp [psubst, ih]
  | existsRing _ _ ih => simp [psubst, ih]

/-- Key locally-nameless identity (index sort): opening bound index `k` with a fresh free variable
`i'` and then substituting `i' := u` equals opening `k` directly with `u`. -/
theorem Formula.substInd_openInd_fvar {R : Type*} {φ : Formula R} (k : ℕ) {i' : ℕ}
    (hi' : i' ∉ φ.freeIndVars) {u : IndTerm} (hu : u.IsLC) :
    (φ.openInd k (.fvar i')).substInd i' u = φ.openInd k u := by
  rw [substInd, psubst_openInd (σ_r := RingTerm.fvar (R := R)) k (fun v ↦ by
      by_cases h : v = i'
      · subst h; simpa using hu
      · rw [Function.update_of_ne h]; trivial) (fun _ ↦ trivial)]
  have hφ_unchanged : φ.psubst (Function.update IndTerm.fvar i' u) RingTerm.fvar = φ := by
    refine (φ.psubst_congr (fun v hv ↦ ?_) (fun _ _ ↦ rfl)).trans φ.psubst_id
    have hne : v ≠ i' := fun h ↦ hi' (h ▸ hv)
    exact Function.update_of_ne hne u IndTerm.fvar
  rw [hφ_unchanged]
  simp [IndTerm.psubst]

/-- Key locally-nameless identity (ring sort): opening bound ring `k` with a fresh free variable
`y'` and then substituting `y' := r` equals opening `k` directly with `r`. -/
theorem Formula.substRing_openRing_fvar {R : Type*} {φ : Formula R} (k : ℕ) {y' : ℕ}
    (hy' : y' ∉ φ.freeRingVars) {r : RingTerm R} (hr : r.IsLC) :
    (φ.openRing k (.fvar y')).substRing y' r = φ.openRing k r := by
  rw [substRing, psubst_openRing k (fun z ↦ by
      by_cases h : z = y'
      · subst h; simpa using hr
      · rw [Function.update_of_ne h]; trivial)]
  have hφ_unchanged : φ.psubst IndTerm.fvar (Function.update RingTerm.fvar y' r) = φ := by
    refine (φ.psubst_congr (fun _ _ ↦ rfl) fun z hz ↦ ?_).trans φ.psubst_id
    have hne : z ≠ y' := fun h ↦ hy' (h ▸ hz)
    exact Function.update_of_ne hne r RingTerm.fvar
  rw [hφ_unchanged]
  simp [RingTerm.psubst]

/-- Closing free index variable `i` and opening with `u` performs `substInd i u` on locally closed
terms. -/
theorem RingTerm.openInd_closeInd {R : Type*} {t : RingTerm R} {di dr : ℕ}
    (ht : t.IsLCAt di dr) (i : ℕ) (u : IndTerm) :
    (t.closeInd di i).openInd di u = t.substInd i u := by
  have hind : ∀ {s : IndTerm} {d : ℕ}, s.IsLCAt d →
      (s.closeInd d i).openInd d u = s.substInd i u := by
    intro s d hs
    induction s with
    | fvar j =>
      by_cases hji : j = i <;> simp [IndTerm.closeInd, IndTerm.openInd, IndTerm.substInd,
        IndTerm.psubst, hji]
    | bvar m =>
      have hm : m ≠ d := Nat.ne_of_lt hs
      simp [IndTerm.closeInd, IndTerm.openInd, IndTerm.substInd, IndTerm.psubst, hm]
    | app _ _ _ ih =>
      simp only [IndTerm.closeInd, IndTerm.openInd, IndTerm.substInd, IndTerm.psubst]
      congr 1
      funext j
      exact ih j (hs j)
  induction t generalizing di with
  | fvar _ => rfl
  | bvar _ => rfl
  | oracle _ => simp [closeInd, openInd, substInd, psubst, hind ht, IndTerm.substInd]
  | app _ _ _ =>
    simp only [closeInd, openInd, substInd, psubst]
    congr 1
    funext j
    exact hind (ht j)
  | add _ _ ih₁ ih₂ => simp [closeInd, openInd, substInd, psubst, ih₁ ht.1, ih₂ ht.2]
  | neg _ ih => simp [closeInd, openInd, substInd, psubst, ih ht]
  | mul _ _ ih₁ ih₂ => simp [closeInd, openInd, substInd, psubst, ih₁ ht.1, ih₂ ht.2]
  | bigSum _ _ _ ih =>
    simp [closeInd, openInd, substInd, psubst, hind ht.1, IndTerm.substInd, ih ht.2]

theorem Formula.openInd_closeInd {R : Type*} {φ : Formula R} {di dr : ℕ}
    (hφ : φ.IsLCAt di dr) (i : ℕ) (u : IndTerm) :
    (φ.closeInd di i).openInd di u = φ.substInd i u := by
  have hind : ∀ {s : IndTerm} {d : ℕ}, s.IsLCAt d →
      (s.closeInd d i).openInd d u = s.substInd i u := by
    intro s d hs
    induction s with
    | fvar j =>
      by_cases hji : j = i <;> simp [IndTerm.closeInd, IndTerm.openInd, IndTerm.substInd,
        IndTerm.psubst, hji]
    | bvar m =>
      have hm : m ≠ d := Nat.ne_of_lt hs
      simp [IndTerm.closeInd, IndTerm.openInd, IndTerm.substInd, IndTerm.psubst, hm]
    | app _ _ _ ih =>
      simp only [IndTerm.closeInd, IndTerm.openInd, IndTerm.substInd, IndTerm.psubst]
      congr 1
      funext j
      exact ih j (hs j)
  induction φ generalizing di dr with
  | eqInd _ _ =>
    simp [closeInd, openInd, substInd, psubst, hind hφ.1, hind hφ.2, IndTerm.substInd]
  | eqRing t₁ t₂ =>
    simp [closeInd, openInd, substInd, psubst, t₁.openInd_closeInd hφ.1 i u,
      t₂.openInd_closeInd hφ.2 i u, RingTerm.substInd]
  | not _ ih => simp [closeInd, openInd, substInd, psubst, ih hφ]
  | or _ _ ih₁ ih₂ => simp [closeInd, openInd, substInd, psubst, ih₁ hφ.1, ih₂ hφ.2]
  | and _ _ ih₁ ih₂ => simp [closeInd, openInd, substInd, psubst, ih₁ hφ.1, ih₂ hφ.2]
  | forallInd _ _ ih => simp [closeInd, openInd, substInd, psubst, ih hφ]
  | existsInd _ _ ih => simp [closeInd, openInd, substInd, psubst, ih hφ]
  | forallRing _ _ ih => simp [closeInd, openInd, substInd, psubst, ih hφ]
  | existsRing _ _ ih => simp [closeInd, openInd, substInd, psubst, ih hφ]

theorem RingTerm.openRing_closeRing {R : Type*} {t : RingTerm R} {di dr : ℕ}
    (ht : t.IsLCAt di dr) (y : ℕ) (r : RingTerm R) :
    (t.closeRing dr y).openRing dr r = t.substRing y r := by
  induction t generalizing di with
  | fvar z =>
    by_cases hzy : z = y <;> simp [closeRing, openRing, substRing, psubst, hzy]
  | bvar m =>
    have hm : m ≠ dr := Nat.ne_of_lt ht
    simp [closeRing, openRing, substRing, psubst, hm]
  | oracle _ => simp [closeRing, openRing, substRing, psubst, IndTerm.psubst_id]
  | app _ _ _ => simp [closeRing, openRing, substRing, psubst, IndTerm.psubst_id]
  | add _ _ ih₁ ih₂ => simp [closeRing, openRing, substRing, psubst, ih₁ ht.1, ih₂ ht.2]
  | neg _ ih => simp [closeRing, openRing, substRing, psubst, ih ht]
  | mul _ _ ih₁ ih₂ => simp [closeRing, openRing, substRing, psubst, ih₁ ht.1, ih₂ ht.2]
  | bigSum _ _ _ ih =>
    simp [closeRing, openRing, substRing, psubst, IndTerm.psubst_id, ih ht.2]

theorem Formula.openRing_closeRing {R : Type*} {φ : Formula R} {di dr : ℕ}
    (hφ : φ.IsLCAt di dr) (y : ℕ) (r : RingTerm R) :
    (φ.closeRing dr y).openRing dr r = φ.substRing y r := by
  induction φ generalizing di dr with
  | eqInd _ _ => simp [closeRing, openRing, substRing, psubst, IndTerm.psubst_id]
  | eqRing t₁ t₂ =>
    simp [closeRing, openRing, substRing, psubst, t₁.openRing_closeRing hφ.1 y r,
      t₂.openRing_closeRing hφ.2 y r, RingTerm.substRing]
  | not _ ih => simp [closeRing, openRing, substRing, psubst, ih hφ]
  | or _ _ ih₁ ih₂ => simp [closeRing, openRing, substRing, psubst, ih₁ hφ.1, ih₂ hφ.2]
  | and _ _ ih₁ ih₂ => simp [closeRing, openRing, substRing, psubst, ih₁ hφ.1, ih₂ hφ.2]
  | forallInd _ _ ih => simp [closeRing, openRing, substRing, psubst, ih hφ]
  | existsInd _ _ ih => simp [closeRing, openRing, substRing, psubst, ih hφ]
  | forallRing _ _ ih => simp [closeRing, openRing, substRing, psubst, ih hφ]
  | existsRing _ _ ih => simp [closeRing, openRing, substRing, psubst, ih hφ]


end Papers.arxiv_2105_07531

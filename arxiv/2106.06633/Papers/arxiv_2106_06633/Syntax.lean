module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Romero, Alejandro Díaz-Caro, "A Note
   on Confluence in Typed Probabilistic Lambda Calculi", arXiv:2106.06633,
   https://arxiv.org/abs/2106.06633, DOI: https://doi.org/10.4204/EPTCS.357.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.HasFresh
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
public import Mathlib.Data.Finset.Basic

import Mathlib.Tactic.Linarith

/-! # Syntax of the $\lambda_\circ$ Calculus

Locally nameless syntax, types, opening, closing, capture-avoiding substitution, local closure,
and free-variable counting for the probabilistic lambda calculus $\lambda_\circ$ of Romero and
Díaz-Caro (`arXiv:2106.06633`, Section 2).

## Main definitions

* `Ty`: simple types `𝔹` and `A → B` (reusing `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty Unit`).
* `Term`: locally nameless terms of $\lambda_\circ$ (`x`, `λx. t`, `t r`, `1`, `0`,
  `if t then u else v`, `○`).
* `Term.openRec`, `Term.open'`, `Term.closeRec`, `Term.close`, `Term.subst`, `Term.fv`,
  `Term.LC`, `Term.Closed`, `Term.countFVar`, `Term.size`.

## Main results

* `Term.subst_subst`: Substitution lemma (Lemma 4.2, `lem:subst`, with distinct variables
  `x ≠ y` and `y ∉ r.fv`).
* `Term.subst_subst_eq_var_counterexample`: Counterexample showing `x ≠ y` is necessary in
  Lemma 4.2.
-/

public section

namespace Papers.arxiv_2106_06633

universe u

/-- Simple types of $\lambda_\circ$: booleans `𝔹` and function arrows `A → B`,
instantiating `Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty` with a single base type. -/
public abbrev Ty : Type :=
  Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty Unit

/-- The boolean base type `𝔹`. -/
public abbrev Ty.bool : Ty :=
  Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty.base ()

/-- Locally nameless terms of the probabilistic lambda calculus $\lambda_\circ$:
`t := x | λx. t | t t | 1 | 0 | if t then t else t | ○` (Section 2). -/
inductive Term (Var : Type u) : Type u
  /-- Bound variable indexed by de Bruijn index. -/
  | bvar (idx : ℕ) : Term Var
  /-- Free variable. -/
  | fvar (x : Var) : Term Var
  /-- Lambda abstraction `λx. t`. -/
  | abs (body : Term Var) : Term Var
  /-- Application `t r`. -/
  | app (fn arg : Term Var) : Term Var
  /-- Boolean constant `1`. -/
  | one : Term Var
  /-- Boolean constant `0`. -/
  | zero : Term Var
  /-- Conditional `if cond then thn else els`. -/
  | ite (cond thn els : Term Var) : Term Var
  /-- Fair coin operator `○`. -/
  | coin : Term Var
  deriving DecidableEq

namespace Term

variable {Var : Type u}

/-- Open bound variable index `k` with term `sub`. -/
@[expose] def openRec (k : ℕ) (sub : Term Var) : Term Var → Term Var
  | bvar i => if k = i then sub else bvar i
  | fvar x => fvar x
  | abs body => abs (openRec (k + 1) sub body)
  | app fn arg => app (openRec k sub fn) (openRec k sub arg)
  | one => one
  | zero => zero
  | ite c u v => ite (openRec k sub c) (openRec k sub u) (openRec k sub v)
  | coin => coin

/-- Open the outermost bound variable (`bvar 0`) with `sub`. -/
@[expose] def open' (t sub : Term Var) : Term Var :=
  openRec 0 sub t

/-- Close free variable `x` into bound variable index `k`. -/
@[expose] def closeRec [DecidableEq Var] (k : ℕ) (x : Var) : Term Var → Term Var
  | bvar i => bvar i
  | fvar y => if x = y then bvar k else fvar y
  | abs body => abs (closeRec (k + 1) x body)
  | app fn arg => app (closeRec k x fn) (closeRec k x arg)
  | one => one
  | zero => zero
  | ite c u v => ite (closeRec k x c) (closeRec k x u) (closeRec k x v)
  | coin => coin

/-- Close free variable `x` into bound variable `0`. -/
@[expose] def close [DecidableEq Var] (x : Var) (t : Term Var) : Term Var :=
  closeRec 0 x t

/-- Substitute free variable `x` by `sub` throughout `t`: `t[sub/x]`. -/
@[expose] def subst [DecidableEq Var] (t : Term Var) (x : Var) (sub : Term Var) : Term Var :=
  match t with
  | bvar i => bvar i
  | fvar y => if x = y then sub else fvar y
  | abs body => abs (subst body x sub)
  | app fn arg => app (subst fn x sub) (subst arg x sub)
  | one => one
  | zero => zero
  | ite c u v => ite (subst c x sub) (subst u x sub) (subst v x sub)
  | coin => coin

/-- Finite set of free variables `FV(t)` of a term `t`. -/
@[expose] def fv [DecidableEq Var] : Term Var → Finset Var
  | bvar _ => ∅
  | fvar x => {x}
  | abs body => fv body
  | app fn arg => fv fn ∪ fv arg
  | one => ∅
  | zero => ∅
  | ite c u v => fv c ∪ fv u ∪ fv v
  | coin => ∅

/-- Number of free occurrences of `x` in `t`. -/
@[expose] def countFVar [DecidableEq Var] (x : Var) : Term Var → ℕ
  | bvar _ => 0
  | fvar y => if x = y then 1 else 0
  | abs body => countFVar x body
  | app fn arg => countFVar x fn + countFVar x arg
  | one => 0
  | zero => 0
  | ite c u v => countFVar x c + countFVar x u + countFVar x v
  | coin => 0

/-- Term size (number of AST nodes), invariant under free-variable renaming and opening. -/
@[expose] def size : Term Var → ℕ
  | bvar _ => 1
  | fvar _ => 1
  | abs t => size t + 1
  | app fn arg => size fn + size arg + 1
  | one => 1
  | zero => 1
  | ite c u v => size c + size u + size v + 1
  | coin => 1

/-- Local closure predicate: `t` has no dangling bound variables. -/
inductive LC : Term Var → Prop
  /-- Every free variable is locally closed. -/
  | fvar (x : Var) : LC (fvar x)
  /-- Abstraction is locally closed if cofinitely many openings are locally closed. -/
  | abs (L : Finset Var) {t : Term Var}
      (h : ∀ x ∉ L, LC (open' t (fvar x))) : LC (abs t)
  /-- Application of locally closed terms is locally closed. -/
  | app {fn arg : Term Var} (hfn : LC fn) (harg : LC arg) : LC (app fn arg)
  /-- `1` is locally closed. -/
  | one : LC one
  /-- `0` is locally closed. -/
  | zero : LC zero
  /-- Conditional of locally closed terms is locally closed. -/
  | ite {c u v : Term Var} (hc : LC c) (hu : LC u) (hv : LC v) : LC (ite c u v)
  /-- `○` is locally closed. -/
  | coin : LC coin

/-- A closed term is locally closed with no free variables. -/
@[expose] def Closed [DecidableEq Var] (t : Term Var) : Prop :=
  LC t ∧ fv t = ∅

/-! ### Basic simplification lemmas -/

@[simp] theorem openRec_bvar (k i : ℕ) (sub : Term Var) :
    openRec k sub (bvar i) = if k = i then sub else bvar i := rfl

@[simp] theorem openRec_fvar (k : ℕ) (sub : Term Var) (x : Var) :
    openRec k sub (fvar x) = fvar x := rfl

@[simp] theorem openRec_abs (k : ℕ) (sub t : Term Var) :
    openRec k sub (abs t) = abs (openRec (k + 1) sub t) := rfl

@[simp] theorem openRec_app (k : ℕ) (sub t r : Term Var) :
    openRec k sub (app t r) = app (openRec k sub t) (openRec k sub r) := rfl

@[simp] theorem openRec_one (k : ℕ) (sub : Term Var) : openRec k sub one = one := rfl

@[simp] theorem openRec_zero (k : ℕ) (sub : Term Var) : openRec k sub zero = zero := rfl

@[simp] theorem openRec_ite (k : ℕ) (sub c u v : Term Var) :
    openRec k sub (ite c u v) = ite (openRec k sub c) (openRec k sub u) (openRec k sub v) := rfl

@[simp] theorem openRec_coin (k : ℕ) (sub : Term Var) : openRec k sub coin = coin := rfl

@[simp] theorem open'_bvar (i : ℕ) (sub : Term Var) :
    open' (bvar i) sub = if 0 = i then sub else bvar i := rfl

@[simp] theorem open'_fvar (sub : Term Var) (x : Var) :
    open' (fvar x) sub = fvar x := rfl

@[simp] theorem open'_abs (sub t : Term Var) :
    open' (abs t) sub = abs (openRec 1 sub t) := rfl

@[simp] theorem open'_app (sub t r : Term Var) :
    open' (app t r) sub = app (open' t sub) (open' r sub) := rfl

@[simp] theorem open'_one (sub : Term Var) : open' one sub = one := rfl

@[simp] theorem open'_zero (sub : Term Var) : open' zero sub = zero := rfl

@[simp] theorem open'_ite (sub c u v : Term Var) :
    open' (ite c u v) sub = ite (open' c sub) (open' u sub) (open' v sub) := rfl

@[simp] theorem open'_coin (sub : Term Var) : open' coin sub = coin := rfl

/-- Opening with a free variable preserves term size. -/
@[simp] theorem size_openRec_fvar (k : ℕ) (x : Var) (t : Term Var) :
    size (openRec k (fvar x) t) = size t := by
  induction t generalizing k with
  | bvar i =>
    by_cases h : k = i <;> simp [h, size]
  | fvar _ | one | zero | coin => rfl
  | abs t ih => simp [size, ih]
  | app fn arg ih1 ih2 => simp [size, ih1, ih2]
  | ite c u v ih1 ih2 ih3 => simp [size, ih1, ih2, ih3]

section DecEq

variable [DecidableEq Var]

@[simp] theorem closeRec_bvar (k i : ℕ) (x : Var) : closeRec k x (bvar i) = bvar i := rfl

@[simp] theorem closeRec_fvar (k : ℕ) (x y : Var) :
    closeRec k x (fvar y) = if x = y then bvar k else fvar y := rfl

@[simp] theorem closeRec_abs (k : ℕ) (x : Var) (t : Term Var) :
    closeRec k x (abs t) = abs (closeRec (k + 1) x t) := rfl

@[simp] theorem closeRec_app (k : ℕ) (x : Var) (t r : Term Var) :
    closeRec k x (app t r) = app (closeRec k x t) (closeRec k x r) := rfl

@[simp] theorem closeRec_one (k : ℕ) (x : Var) : closeRec k x one = one := rfl

@[simp] theorem closeRec_zero (k : ℕ) (x : Var) : closeRec k x zero = zero := rfl

@[simp] theorem closeRec_ite (k : ℕ) (x : Var) (c u v : Term Var) :
    closeRec k x (ite c u v) = ite (closeRec k x c) (closeRec k x u) (closeRec k x v) := rfl

@[simp] theorem closeRec_coin (k : ℕ) (x : Var) : closeRec k x coin = coin := rfl

@[simp] theorem subst_bvar (i : ℕ) (x : Var) (sub : Term Var) :
    subst (bvar i) x sub = bvar i := rfl

@[simp] theorem subst_fvar (y x : Var) (sub : Term Var) :
    subst (fvar y) x sub = if x = y then sub else fvar y := rfl

@[simp] theorem subst_abs (t : Term Var) (x : Var) (sub : Term Var) :
    subst (abs t) x sub = abs (subst t x sub) := rfl

@[simp] theorem subst_app (t r : Term Var) (x : Var) (sub : Term Var) :
    subst (app t r) x sub = app (subst t x sub) (subst r x sub) := rfl

@[simp] theorem subst_one (x : Var) (sub : Term Var) : subst one x sub = one := rfl

@[simp] theorem subst_zero (x : Var) (sub : Term Var) : subst zero x sub = zero := rfl

@[simp] theorem subst_ite (c u v : Term Var) (x : Var) (sub : Term Var) :
    subst (ite c u v) x sub = ite (subst c x sub) (subst u x sub) (subst v x sub) := rfl

@[simp] theorem subst_coin (x : Var) (sub : Term Var) : subst coin x sub = coin := rfl

@[simp] theorem fv_bvar (i : ℕ) : fv (bvar i : Term Var) = ∅ := rfl

@[simp] theorem fv_fvar (x : Var) : fv (fvar x) = {x} := rfl

@[simp] theorem fv_abs (t : Term Var) : fv (abs t) = fv t := rfl

@[simp] theorem fv_app (t r : Term Var) : fv (app t r) = fv t ∪ fv r := rfl

@[simp] theorem fv_one : fv (one : Term Var) = ∅ := rfl

@[simp] theorem fv_zero : fv (zero : Term Var) = ∅ := rfl

@[simp] theorem fv_ite (c u v : Term Var) : fv (ite c u v) = fv c ∪ fv u ∪ fv v := rfl

@[simp] theorem fv_coin : fv (coin : Term Var) = ∅ := rfl

@[simp] theorem countFVar_bvar (x : Var) (i : ℕ) : countFVar x (bvar i) = 0 := rfl

@[simp] theorem countFVar_fvar (x y : Var) :
    countFVar x (fvar y) = if x = y then 1 else 0 := rfl

@[simp] theorem countFVar_abs (x : Var) (t : Term Var) :
    countFVar x (abs t) = countFVar x t := rfl

@[simp] theorem countFVar_app (x : Var) (t r : Term Var) :
    countFVar x (app t r) = countFVar x t + countFVar x r := rfl

@[simp] theorem countFVar_one (x : Var) : countFVar x one = 0 := rfl

@[simp] theorem countFVar_zero (x : Var) : countFVar x zero = 0 := rfl

@[simp] theorem countFVar_ite (x : Var) (c u v : Term Var) :
    countFVar x (ite c u v) = countFVar x c + countFVar x u + countFVar x v := rfl

@[simp] theorem countFVar_coin (x : Var) : countFVar x coin = 0 := rfl

/-- Renaming a free variable preserves term size. -/
@[simp] theorem size_subst_fvar (x y : Var) (t : Term Var) :
    size (subst t x (fvar y)) = size t := by
  induction t with
  | bvar _ | one | zero | coin => rfl
  | fvar z =>
    by_cases h : x = z <;> simp [h, size]
  | abs t ih => simp [size, ih]
  | app fn arg ih1 ih2 => simp [size, ih1, ih2]
  | ite c u v ih1 ih2 ih3 => simp [size, ih1, ih2, ih3]

/-- Free variable membership is equivalent to positive occurrence count. -/
theorem mem_fv_iff_countFVar_pos (x : Var) (t : Term Var) :
    x ∈ fv t ↔ 0 < countFVar x t := by
  induction t with
  | bvar _ => simp
  | fvar y =>
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  | abs t ih => exact ih
  | app fn arg ih1 ih2 => simp [ih1, ih2]
  | one | zero | coin => simp
  | ite c u v ih1 ih2 ih3 => simp [ih1, ih2, ih3, or_assoc]

/-- Non-membership in `fv t` is equivalent to zero occurrence count. -/
theorem notMem_fv_iff_countFVar_eq_zero (x : Var) (t : Term Var) :
    x ∉ fv t ↔ countFVar x t = 0 := by
  rw [mem_fv_iff_countFVar_pos, Nat.pos_iff_ne_zero, not_not]

/-- Substituting for a variable not occurring free in `t` leaves `t` unchanged. -/
theorem subst_fresh (t : Term Var) {x : Var} (hx : x ∉ fv t) (sub : Term Var) :
    subst t x sub = t := by
  induction t with
  | bvar _ => rfl
  | fvar y =>
    simp only [fv_fvar, Finset.mem_singleton] at hx
    simp [hx]
  | abs t ih => exact congrArg abs (ih hx)
  | app fn arg ih1 ih2 =>
    simp only [fv_app, Finset.mem_union, not_or] at hx
    exact congrArg₂ app (ih1 hx.1) (ih2 hx.2)
  | one | zero | coin => rfl
  | ite c u v ih1 ih2 ih3 =>
    simp only [fv_ite, Finset.mem_union, not_or] at hx
    simp [ih1 hx.1.1, ih2 hx.1.2, ih3 hx.2]

/-- Substituting a variable by itself is the identity. -/
@[simp] theorem subst_self (t : Term Var) (x : Var) : subst t x (fvar x) = t := by
  induction t with
  | bvar _ | one | zero | coin => rfl
  | fvar y =>
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  | abs t ih => exact congrArg abs ih
  | app fn arg ih1 ih2 => exact congrArg₂ app ih1 ih2
  | ite c u v ih1 ih2 ih3 => simp [ih1, ih2, ih3]

/-- Free variables of `subst t x sub` are contained in `(fv t \ {x}) ∪ fv sub`. -/
theorem fv_subst_subset (t : Term Var) (x : Var) (sub : Term Var) :
    fv (subst t x sub) ⊆ (fv t).erase x ∪ fv sub := by
  induction t with
  | bvar _ | one | zero | coin => simp
  | fvar y =>
    by_cases h : x = y
    · subst h; simp
    · intro z hz
      simp only [subst_fvar, h, ↓reduceIte, fv_fvar, Finset.mem_singleton] at hz
      subst hz
      simp [Ne.symm h]
  | abs t ih => exact ih
  | app fn arg ih1 ih2 =>
    intro z hz
    simp only [subst_app, fv_app, Finset.mem_union] at hz
    rcases hz with hz | hz
    · have := ih1 hz
      simp only [Finset.mem_union, Finset.mem_erase, fv_app] at this ⊢
      rcases this with ⟨h1, h2⟩ | h3
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inr h3
    · have := ih2 hz
      simp only [Finset.mem_union, Finset.mem_erase, fv_app] at this ⊢
      rcases this with ⟨h1, h2⟩ | h3
      · exact Or.inl ⟨h1, Or.inr h2⟩
      · exact Or.inr h3
  | ite c u v ih1 ih2 ih3 =>
    intro z hz
    simp only [subst_ite, fv_ite, Finset.mem_union] at hz
    rcases hz with (hz | hz) | hz
    · have := ih1 hz
      simp only [Finset.mem_union, Finset.mem_erase, fv_ite] at this ⊢
      rcases this with ⟨h1, h2⟩ | h3
      · exact Or.inl ⟨h1, Or.inl (Or.inl h2)⟩
      · exact Or.inr h3
    · have := ih2 hz
      simp only [Finset.mem_union, Finset.mem_erase, fv_ite] at this ⊢
      rcases this with ⟨h1, h2⟩ | h3
      · exact Or.inl ⟨h1, Or.inl (Or.inr h2)⟩
      · exact Or.inr h3
    · have := ih3 hz
      simp only [Finset.mem_union, Finset.mem_erase, fv_ite] at this ⊢
      rcases this with ⟨h1, h2⟩ | h3
      · exact Or.inl ⟨h1, Or.inr h2⟩
      · exact Or.inr h3

/-- Free variables of `openRec k sub t` are contained in `fv t ∪ fv sub`. -/
theorem fv_openRec_subset (k : ℕ) (sub t : Term Var) :
    fv (openRec k sub t) ⊆ fv t ∪ fv sub := by
  induction t generalizing k with
  | bvar i =>
    by_cases h : k = i
    · simp [h]
    · simp [h]
  | fvar _ | one | zero | coin => simp
  | abs t ih => exact ih (k + 1)
  | app fn arg ih1 ih2 =>
    intro z hz
    simp only [openRec_app, fv_app, Finset.mem_union] at hz ⊢
    rcases hz with hz | hz
    · have := ih1 k hz
      simp only [Finset.mem_union] at this
      tauto
    · have := ih2 k hz
      simp only [Finset.mem_union] at this
      tauto
  | ite c u v ih1 ih2 ih3 =>
    intro z hz
    simp only [openRec_ite, fv_ite, Finset.mem_union] at hz ⊢
    rcases hz with (hz | hz) | hz
    · have := ih1 k hz; simp only [Finset.mem_union] at this; tauto
    · have := ih2 k hz; simp only [Finset.mem_union] at this; tauto
    · have := ih3 k hz; simp only [Finset.mem_union] at this; tauto

/-- Free variables of `t` are contained in those of `openRec k sub t`. -/
theorem fv_subset_fv_openRec (k : ℕ) (sub t : Term Var) :
    fv t ⊆ fv (openRec k sub t) := by
  induction t generalizing k with
  | bvar _ | fvar _ | one | zero | coin => simp
  | abs t ih => exact ih (k + 1)
  | app fn arg ih1 ih2 => exact Finset.union_subset_union (ih1 k) (ih2 k)
  | ite c u v ih1 ih2 ih3 =>
    exact Finset.union_subset_union (Finset.union_subset_union (ih1 k) (ih2 k)) (ih3 k)

/-- Free variables of `closeRec k x t` equal `(fv t).erase x`. -/
theorem fv_closeRec (k : ℕ) (x : Var) (t : Term Var) :
    fv (closeRec k x t) = (fv t).erase x := by
  induction t generalizing k with
  | bvar _ | one | zero | coin => simp
  | fvar y =>
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  | abs t ih => exact ih (k + 1)
  | app fn arg ih1 ih2 =>
    simp [ih1, ih2, Finset.erase_union_distrib]
  | ite c u v ih1 ih2 ih3 =>
    simp [ih1, ih2, ih3, Finset.erase_union_distrib]

/-- **Substitution Lemma** (Lemma 4.2, `lem:subst`): if `x ≠ y` and `y ∉ fv r`, then
`t[q/y][r/x] = t[r/x][q[r/x]/y]`. -/
theorem subst_subst (t q r : Term Var) {x y : Var} (hxy : x ≠ y) (hy : y ∉ fv r) :
    subst (subst t y q) x r = subst (subst t x r) y (subst q x r) := by
  induction t with
  | bvar _ | one | zero | coin => rfl
  | fvar z =>
    by_cases hyz : y = z
    · subst hyz
      simp [hxy]
    · by_cases hxz : x = z
      · subst hxz
        simp [hyz, subst_fresh r hy]
      · simp [hyz, hxz]
  | abs t ih => exact congrArg abs ih
  | app fn arg ih1 ih2 => exact congrArg₂ app ih1 ih2
  | ite c u v ih1 ih2 ih3 => simp [ih1, ih2, ih3]

/-- Counterexample showing that the distinct-variable hypothesis `x ≠ y` is necessary in
Lemma 4.2 (`lem:subst`): taking `x = y = 0`, `t = fvar 0`, `q = one`, `r = zero`, we have
`y ∉ fv r` yet `t[q/y][r/x] = one ≠ zero = t[r/x][q[r/x]/y]`. -/
theorem subst_subst_eq_var_counterexample :
    ∃ (t q r : Term ℕ) (x : ℕ),
      x ∉ fv r ∧ subst (subst t x q) x r ≠ subst (subst t x r) x (subst q x r) := by
  refine ⟨fvar 0, one, zero, 0, by simp, ?_⟩
  simp

/-- Opening with a distinct free variable `y ≠ x` preserves the occurrence count of `x`. -/
theorem countFVar_openRec_fvar (k : ℕ) {x y : Var} (hxy : x ≠ y) (t : Term Var) :
    countFVar x (openRec k (fvar y) t) = countFVar x t := by
  induction t generalizing k with
  | bvar i =>
    by_cases h : k = i
    · simp [h, hxy]
    · simp [h]
  | fvar _ | one | zero | coin => rfl
  | abs t ih => exact ih (k + 1)
  | app fn arg ih1 ih2 => simp [ih1, ih2]
  | ite c u v ih1 ih2 ih3 => simp [ih1, ih2, ih3]

end DecEq

/-! ### Opening, closing, and local closure interaction -/

/-- If `openRec i u (openRec j v t) = openRec j v t` with `i ≠ j`, then `openRec i u t = t`. -/
theorem openRec_lc_core {t u v : Term Var} {i j : ℕ} (hij : i ≠ j)
    (h : openRec j v t = openRec i u (openRec j v t)) : t = openRec i u t := by
  induction t generalizing i j with
  | bvar k =>
    by_cases hjk : j = k
    · subst hjk
      simp [hij]
    · simp only [openRec_bvar, hjk, ↓reduceIte] at h ⊢
      exact h
  | fvar _ | one | zero | coin => rfl
  | abs t ih =>
    simp only [openRec_abs, abs.injEq] at h ⊢
    exact ih (by omega) h
  | app fn arg ih1 ih2 =>
    simp only [openRec_app, app.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2⟩
  | ite c u' v' ih1 ih2 ih3 =>
    simp only [openRec_ite, ite.injEq] at h ⊢
    exact ⟨ih1 hij h.1, ih2 hij h.2.1, ih3 hij h.2.2⟩

/-- Opening a locally closed term at any index is a no-op. -/
theorem openRec_lc [Cslib.HasFresh Var] {t : Term Var} (ht : LC t) (k : ℕ) (sub : Term Var) :
    openRec k sub t = t := by
  induction ht generalizing k with
  | fvar _ | one | zero | coin => rfl
  | @abs L t _ ih =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists L
    have hstep := ih x hx (k + 1)
    have hcore := openRec_lc_core (i := k + 1) (j := 0) (u := sub) (v := fvar x) (by omega)
      hstep.symm
    exact congrArg Term.abs hcore.symm
  | app _ _ ih1 ih2 => exact congrArg₂ Term.app (ih1 k) (ih2 k)
  | ite _ _ _ ih1 ih2 ih3 => simp [ih1 k, ih2 k, ih3 k]

private theorem openRec_fvar_comm {x y : Var} {t : Term Var} {i j : ℕ} (hij : i ≠ j) :
    openRec i (fvar x) (openRec j (fvar y) t) = openRec j (fvar y) (openRec i (fvar x) t) := by
  induction t generalizing i j with
  | bvar k =>
    by_cases hjk : j = k
    · subst hjk
      simp [hij]
    · by_cases hik : i = k
      · subst hik
        simp [hjk]
      · simp [hjk, hik]
  | fvar _ | one | zero | coin => rfl
  | abs t ih => exact congrArg Term.abs (ih (by omega))
  | app fn arg ih1 ih2 => exact congrArg₂ Term.app (ih1 hij) (ih2 hij)
  | ite c u v ih1 ih2 ih3 => simp [ih1 hij, ih2 hij, ih3 hij]

private theorem closeRec_openRec_comm [DecidableEq Var] {x y : Var} (hxy : x ≠ y)
    {t : Term Var} {i j : ℕ} (hij : i ≠ j) :
    closeRec i x (openRec j (fvar y) t) = openRec j (fvar y) (closeRec i x t) := by
  induction t generalizing i j with
  | bvar k =>
    by_cases hjk : j = k
    · subst hjk
      simp [hxy]
    · simp [hjk]
  | fvar z =>
    by_cases hxz : x = z
    · subst hxz
      simp [Ne.symm hij]
    · simp [hxz]
  | abs t ih => exact congrArg Term.abs (ih (by omega))
  | app fn arg ih1 ih2 => exact congrArg₂ Term.app (ih1 hij) (ih2 hij)
  | one | zero | coin => rfl
  | ite c u v ih1 ih2 ih3 => simp [ih1 hij, ih2 hij, ih3 hij]

/-- Opening then closing with a fresh free variable recovers the original term. -/
theorem closeRec_openRec [DecidableEq Var] (t : Term Var) {x : Var} (hx : x ∉ fv t) (k : ℕ) :
    closeRec k x (openRec k (fvar x) t) = t := by
  induction t generalizing k with
  | bvar i =>
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  | fvar y =>
    simp only [fv_fvar, Finset.mem_singleton] at hx
    simp [hx]
  | abs t ih => exact congrArg Term.abs (ih hx (k + 1))
  | app fn arg ih1 ih2 =>
    simp only [fv_app, Finset.mem_union, not_or] at hx
    exact congrArg₂ Term.app (ih1 hx.1 k) (ih2 hx.2 k)
  | one | zero | coin => rfl
  | ite c u v ih1 ih2 ih3 =>
    simp only [fv_ite, Finset.mem_union, not_or] at hx
    simp [ih1 hx.1.1 k, ih2 hx.1.2 k, ih3 hx.2 k]

/-- Closing a variable not occurring free in `t` leaves `t` unchanged. -/
theorem closeRec_fresh [DecidableEq Var] (t : Term Var) {x : Var} (hx : x ∉ fv t) (k : ℕ) :
    closeRec k x t = t := by
  induction t generalizing k with
  | bvar _ | one | zero | coin => rfl
  | fvar y =>
    simp only [fv_fvar, Finset.mem_singleton] at hx
    simp [hx]
  | abs t ih => exact congrArg Term.abs (ih hx (k + 1))
  | app fn arg ih1 ih2 =>
    simp only [fv_app, Finset.mem_union, not_or] at hx
    exact congrArg₂ Term.app (ih1 hx.1 k) (ih2 hx.2 k)
  | ite c u v ih1 ih2 ih3 =>
    simp only [fv_ite, Finset.mem_union, not_or] at hx
    simp [ih1 hx.1.1 k, ih2 hx.1.2 k, ih3 hx.2 k]

/-- `closeRec` commutes with `subst` for distinct variables when `x` is not free in `sub`. -/
theorem subst_closeRec [DecidableEq Var] (t sub : Term Var) {x y : Var} (hxy : x ≠ y)
    (hx : x ∉ fv sub) (k : ℕ) :
    subst (closeRec k x t) y sub = closeRec k x (subst t y sub) := by
  induction t generalizing k with
  | bvar _ | one | zero | coin => rfl
  | fvar z =>
    by_cases hxz : x = z
    · subst hxz
      simp [Ne.symm hxy]
    · by_cases hyz : y = z
      · subst hyz
        simp [hxz, closeRec_fresh sub hx k]
      · simp [hxz, hyz]
  | abs t ih => exact congrArg Term.abs (ih (k + 1))
  | app fn arg ih1 ih2 => exact congrArg₂ Term.app (ih1 k) (ih2 k)
  | ite c u v ih1 ih2 ih3 => simp [ih1 k, ih2 k, ih3 k]

/-- Opening with a fresh free variable is injective on terms that do not contain that variable. -/
theorem openRec_fvar_inj [DecidableEq Var] {t₁ t₂ : Term Var} {x : Var}
    (h1 : x ∉ fv t₁) (h2 : x ∉ fv t₂) (k : ℕ)
    (heq : openRec k (fvar x) t₁ = openRec k (fvar x) t₂) : t₁ = t₂ := by
  have hcl := congrArg (closeRec k x) heq
  rwa [closeRec_openRec t₁ h1 k, closeRec_openRec t₂ h2 k] at hcl

/-- `open' t (fvar x)` is injective when `x` is fresh for both terms. -/
theorem open'_fvar_inj [DecidableEq Var] {t₁ t₂ : Term Var} {x : Var}
    (h1 : x ∉ fv t₁) (h2 : x ∉ fv t₂)
    (heq : open' t₁ (fvar x) = open' t₂ (fvar x)) : t₁ = t₂ :=
  openRec_fvar_inj h1 h2 0 heq

/-- `close x (open' t (fvar x)) = t` when `x ∉ fv t`. -/
theorem close_open' [DecidableEq Var] (t : Term Var) {x : Var} (hx : x ∉ fv t) :
    close x (open' t (fvar x)) = t :=
  closeRec_openRec t hx 0

section LocallyNameless

variable [DecidableEq Var] [Cslib.HasFresh Var]

/-- Substitution distributes over `openRec` when substituting a locally closed term. -/
theorem subst_openRec (t u sub : Term Var) (x : Var) (k : ℕ) (hsub : LC sub) :
    subst (openRec k u t) x sub = openRec k (subst u x sub) (subst t x sub) := by
  induction t generalizing k with
  | bvar i =>
    by_cases h : k = i
    · simp [h]
    · simp [h]
  | fvar y =>
    by_cases h : x = y
    · subst h
      simp [openRec_lc hsub]
    · simp [h]
  | abs t ih => exact congrArg Term.abs (ih (k + 1))
  | app fn arg ih1 ih2 => exact congrArg₂ Term.app (ih1 k) (ih2 k)
  | one | zero | coin => rfl
  | ite c u' v' ih1 ih2 ih3 => simp [ih1 k, ih2 k, ih3 k]

/-- Substitution distributes over `open'` when substituting a locally closed term. -/
theorem subst_open' (t u sub : Term Var) (x : Var) (hsub : LC sub) :
    subst (open' t u) x sub = open' (subst t x sub) (subst u x sub) :=
  subst_openRec t u sub x 0 hsub

/-- Substitution commutes with opening by a distinct free variable. -/
theorem subst_open_var (t sub : Term Var) {x y : Var} (hxy : x ≠ y) (hsub : LC sub) :
    subst (open' t (fvar y)) x sub = open' (subst t x sub) (fvar y) := by
  rw [subst_open' t (fvar y) sub x hsub, subst_fvar]
  simp [hxy]

/-- Opening with `u` equals opening with a fresh free variable `x ∉ fv t` and substituting `u`. -/
theorem subst_intro {x : Var} (t u : Term Var) (hx : x ∉ fv t) (hu : LC u) :
    open' t u = subst (open' t (fvar x)) x u := by
  rw [subst_open' t (fvar x) u x hu, subst_fvar, subst_fresh t hx]
  simp

/-- Local closure is preserved by substitution of a locally closed term. -/
theorem LC.subst {t sub : Term Var} (ht : LC t) (x : Var) (hsub : LC sub) :
    LC (Term.subst t x sub) := by
  induction ht with
  | fvar y =>
    by_cases h : x = y
    · simpa [h] using hsub
    · simpa [h] using LC.fvar y
  | @abs L t _ ih =>
    refine LC.abs (L ∪ {x}) fun y hy ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← subst_open_var t sub (Ne.symm hy.2) hsub]
    exact ih y hy.1
  | app _ _ ih1 ih2 => exact LC.app ih1 ih2
  | one => exact LC.one
  | zero => exact LC.zero
  | ite _ _ _ ih1 ih2 ih3 => exact LC.ite ih1 ih2 ih3
  | coin => exact LC.coin

omit [DecidableEq Var] in
/-- Opening a locally closed abstraction body with a locally closed term is locally closed. -/
theorem LC.open' {t u : Term Var} (ht : LC (Term.abs t)) (hu : LC u) : LC (Term.open' t u) := by
  classical
  cases ht with
  | abs L h =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ fv t)
    simp only [Finset.mem_union, not_or] at hx
    rw [subst_intro t u hx.2 hu]
    exact (h x hx.1).subst x hu

/-- Closing then opening a locally closed term with the same variable is the identity. -/
theorem openRec_closeRec_lc {t : Term Var} (ht : LC t) (x : Var) (k : ℕ) :
    openRec k (fvar x) (closeRec k x t) = t := by
  induction ht generalizing k with
  | fvar y =>
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  | @abs L t _ ih =>
    obtain ⟨y, hy⟩ := Cslib.HasFresh.fresh_exists (L ∪ {x} ∪ fv t)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    have hstep : openRec (k + 1) (fvar x) (closeRec (k + 1) x (openRec 0 (fvar y) t)) =
        openRec 0 (fvar y) t := ih y hy.1.1 (k + 1)
    rw [closeRec_openRec_comm (Ne.symm hy.1.2) (by omega),
      openRec_fvar_comm (by omega)] at hstep
    have hfv : y ∉ fv (openRec (k + 1) (fvar x) (closeRec (k + 1) x t)) := by
      intro hmem
      have hsub := fv_openRec_subset (k + 1) (fvar x) (closeRec (k + 1) x t) hmem
      rw [fv_closeRec] at hsub
      simp only [Finset.mem_union, Finset.mem_erase, fv_fvar, Finset.mem_singleton] at hsub
      rcases hsub with ⟨_, hyt⟩ | hyx
      · exact hy.2 hyt
      · exact hy.1.2 hyx
    have hcl := congrArg (closeRec 0 y) hstep
    rw [closeRec_openRec _ hfv 0, closeRec_openRec _ hy.2 0] at hcl
    exact congrArg Term.abs hcl
  | app _ _ ih1 ih2 => exact congrArg₂ Term.app (ih1 k) (ih2 k)
  | one | zero | coin => rfl
  | ite _ _ _ ih1 ih2 ih3 => simp [ih1 k, ih2 k, ih3 k]

/-- Opening a closed-then-opened locally closed term equals substitution. -/
theorem openRec_closeRec_eq_subst {t sub : Term Var} (ht : LC t) (x : Var) (k : ℕ)
    (hsub : LC sub) :
    openRec k sub (closeRec k x t) = subst t x sub := by
  have h1 := openRec_closeRec_lc ht x k
  have hfv : x ∉ fv (closeRec k x t) := by
    rw [fv_closeRec]
    exact Finset.notMem_erase x (fv t)
  calc
    openRec k sub (closeRec k x t)
        = openRec k (subst (fvar x) x sub) (subst (closeRec k x t) x sub) := by
          simp [subst_fresh _ hfv]
    _ = subst (openRec k (fvar x) (closeRec k x t)) x sub :=
          (subst_openRec _ _ _ _ _ hsub).symm
    _ = subst t x sub := by rw [h1]

/-- `open' (close x t) sub = subst t x sub` for locally closed `t` and `sub`. -/
theorem open'_close_eq_subst {t sub : Term Var} (ht : LC t) (x : Var) (hsub : LC sub) :
    open' (close x t) sub = subst t x sub :=
  openRec_closeRec_eq_subst ht x 0 hsub

/-- Closing a locally closed term produces a locally closed abstraction. -/
theorem LC.abs_close {t : Term Var} (ht : LC t) (x : Var) : LC (Term.abs (close x t)) := by
  refine LC.abs ∅ fun y _ ↦ ?_
  rw [open'_close_eq_subst ht x (LC.fvar y)]
  exact ht.subst x (LC.fvar y)

/-- `LC.abs` introduction from a single fresh variable. -/
theorem LC.abs_of_fresh {t : Term Var} {x : Var} (hx : x ∉ fv t)
    (ht : LC (Term.open' t (Term.fvar x))) : LC (Term.abs t) := by
  have hcl := ht.abs_close x
  rwa [close_open' t hx] at hcl

/-- `open' (close x t) (fvar x) = t` for locally closed `t`. -/
theorem open'_close_lc {t : Term Var} (ht : LC t) (x : Var) :
    open' (close x t) (fvar x) = t :=
  openRec_closeRec_lc ht x 0

omit [DecidableEq Var] in
/-- Opening a locally closed term leaves it unchanged. -/
theorem open'_lc {t : Term Var} (ht : LC t) (sub : Term Var) :
    open' t sub = t :=
  openRec_lc ht 0 sub

omit [Cslib.HasFresh Var] in
/-- Opening with a fresh variable `y ≠ x` preserves the free-variable count of `x`. -/
theorem countFVar_open'_fvar {x y : Var} (hxy : x ≠ y) (t : Term Var) :
    (open' t (fvar y)).countFVar x = t.countFVar x :=
  countFVar_openRec_fvar 0 hxy t

omit [Cslib.HasFresh Var] in
/-- Free variables of `t` remain free after opening `t`. -/
theorem fv_subset_fv_open' (u t : Term Var) : fv t ⊆ fv (open' t u) :=
  fv_subset_fv_openRec 0 u t

omit [Cslib.HasFresh Var] in
/-- Closing `x` erases `x` from `fv t`. -/
theorem fv_close (x : Var) (t : Term Var) : (close x t).fv = t.fv.erase x :=
  fv_closeRec 0 x t

end LocallyNameless

end Term

end Papers.arxiv_2106_06633

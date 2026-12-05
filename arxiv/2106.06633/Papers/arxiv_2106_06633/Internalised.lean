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
public import Cslib.Foundations.Relation.Confluence
public import Papers.arxiv_2106_06633.ProbRewriting

import Mathlib.Tactic.NormNum

/-! # Internalising Probabilities (Section 3.2)

Formalizes Section 3.2 (`sec:circulito`) of Romero and Díaz-Caro (`arXiv:2106.06633`):
extending $\lambda_\circ$ with explicit probabilistic choice terms `t ⊕_p r` (with `p ∈ [0, 1]`)
and replacing the probabilistic coin rules by the single deterministic rule `○ → 0 ⊕_{1/2} 1`.

We prove unconditional confluence (`Relation.Confluent InternalStep`) via Takahashi's parallel
reduction and complete development, formalize the distribution reading `InternalTerm.toPMF`
of nested `⊕_p` terms (Section 3.2, L198), and verify that both branches of the Figure 1
counterexample converge to `λy. y (0 ⊕_{1/2} 1) (0 ⊕_{1/2} 1)` (L204).

## Main definitions

* `Prob`: probability weights `{ p : NNReal // p ≤ 1 }` with `Prob.half`.
* `InternalTerm`: locally nameless terms of $\lambda_\circ$ extended with `oplus p t r`.
* `InternalTerm.toPMF`: interpretation of `t ⊕_p r` as `[(p, t), (1-p, r)]` (L198).
* `InternalStep`: deterministic one-step reduction with `○ → 0 ⊕_{1/2} 1`.
* `InternalPar`: parallel reduction satisfying the diamond property.

## Main results

* `internalStep_confluent`: global confluence (`Relation.Confluent InternalStep`).
* `internal_fig1_join`: both branches of Figure 1 converge to `λy. y (0 ⊕_{1/2} 1) (0 ⊕_{1/2} 1)`.
-/

public section

namespace Papers.arxiv_2106_06633

universe u

/-- A probability weight `p ∈ [0, 1]` used in internalised choice terms `t ⊕_p r`. -/
@[expose] def Prob : Type := { p : NNReal // p ≤ 1 }

/-- The fair coin weight `1/2 ∈ [0, 1]`. -/
@[expose] noncomputable def Prob.half : Prob := ⟨1 / 2, by norm_num⟩

/-- Locally nameless terms of $\lambda_\circ$ extended with internalised probabilistic choice
`t ⊕_p r` (Section 3.2, `sec:circulito`). -/
inductive InternalTerm (Var : Type u) : Type u
  /-- Bound variable. -/
  | bvar (idx : ℕ) : InternalTerm Var
  /-- Free variable. -/
  | fvar (x : Var) : InternalTerm Var
  /-- Lambda abstraction. -/
  | abs (body : InternalTerm Var) : InternalTerm Var
  /-- Application. -/
  | app (fn arg : InternalTerm Var) : InternalTerm Var
  /-- Boolean constant `1`. -/
  | one : InternalTerm Var
  /-- Boolean constant `0`. -/
  | zero : InternalTerm Var
  /-- Conditional `if c then u else v`. -/
  | ite (cond thn els : InternalTerm Var) : InternalTerm Var
  /-- Coin operator `○`. -/
  | coin : InternalTerm Var
  /-- Internalised probabilistic choice `t ⊕_p r`. -/
  | oplus (p : Prob) (lhs rhs : InternalTerm Var) : InternalTerm Var

namespace InternalTerm

variable {Var : Type u}

/-- Distribution reading of internalised terms (Section 3.2, L198):
`t ⊕_p r` denotes `[(p, t), (1-p, r)]`, flattened recursively across nested `⊕`. -/
@[expose] noncomputable def toPMF : InternalTerm Var → PMF (InternalTerm Var)
  | oplus p t r => (bernoulliPMF p.1 p.2).bind fun b ↦ cond b (toPMF t) (toPMF r)
  | t => PMF.pure t

/-- Open bound variable `k` with `sub`. -/
@[expose] def openRec (k : ℕ) (sub : InternalTerm Var) : InternalTerm Var → InternalTerm Var
  | bvar i => if k = i then sub else bvar i
  | fvar x => fvar x
  | abs body => abs (openRec (k + 1) sub body)
  | app fn arg => app (openRec k sub fn) (openRec k sub arg)
  | one => one
  | zero => zero
  | ite c u v => ite (openRec k sub c) (openRec k sub u) (openRec k sub v)
  | coin => coin
  | oplus p u v => oplus p (openRec k sub u) (openRec k sub v)

/-- Open bound variable `0` with `sub`. -/
@[expose] def open' (t sub : InternalTerm Var) : InternalTerm Var :=
  openRec 0 sub t

/-- Free-variable substitution `t[sub/x]`. -/
@[expose] def subst [DecidableEq Var] (t : InternalTerm Var) (x : Var)
    (sub : InternalTerm Var) : InternalTerm Var :=
  match t with
  | bvar i => bvar i
  | fvar y => if x = y then sub else fvar y
  | abs body => abs (subst body x sub)
  | app fn arg => app (subst fn x sub) (subst arg x sub)
  | one => one
  | zero => zero
  | ite c u v => ite (subst c x sub) (subst u x sub) (subst v x sub)
  | coin => coin
  | oplus p u v => oplus p (subst u x sub) (subst v x sub)

/-- Free variables `FV(t)` of an internalised term. -/
@[expose] def fv [DecidableEq Var] : InternalTerm Var → Finset Var
  | bvar _ => ∅
  | fvar x => {x}
  | abs body => fv body
  | app fn arg => fv fn ∪ fv arg
  | one => ∅
  | zero => ∅
  | ite c u v => fv c ∪ fv u ∪ fv v
  | coin => ∅
  | oplus _ u v => fv u ∪ fv v

/-- Local closure for internalised terms. -/
inductive LC : InternalTerm Var → Prop
  | fvar (x : Var) : LC (fvar x)
  | abs (L : Finset Var) {t : InternalTerm Var}
      (h : ∀ x ∉ L, LC (open' t (fvar x))) : LC (abs t)
  | app {fn arg : InternalTerm Var} (hfn : LC fn) (harg : LC arg) : LC (app fn arg)
  | one : LC one
  | zero : LC zero
  | ite {c u v : InternalTerm Var} (hc : LC c) (hu : LC u) (hv : LC v) : LC (ite c u v)
  | coin : LC coin
  | oplus (p : Prob) {u v : InternalTerm Var} (hu : LC u) (hv : LC v) : LC (oplus p u v)

/-- Close free variable `x` into bound variable `k`. -/
@[expose] def closeRec [DecidableEq Var] (k : ℕ) (x : Var) : InternalTerm Var → InternalTerm Var
  | bvar i => bvar i
  | fvar y => if x = y then bvar k else fvar y
  | abs body => abs (closeRec (k + 1) x body)
  | app fn arg => app (closeRec k x fn) (closeRec k x arg)
  | one => one
  | zero => zero
  | ite c u v => ite (closeRec k x c) (closeRec k x u) (closeRec k x v)
  | coin => coin
  | oplus p u v => oplus p (closeRec k x u) (closeRec k x v)

@[simp] theorem openRec_bvar (k i : ℕ) (sub : InternalTerm Var) :
    openRec k sub (bvar i) = if k = i then sub else bvar i := rfl

@[simp] theorem openRec_fvar (k : ℕ) (sub : InternalTerm Var) (x : Var) :
    openRec k sub (fvar x) = fvar x := rfl

@[simp] theorem openRec_abs (k : ℕ) (sub t : InternalTerm Var) :
    openRec k sub (abs t) = abs (openRec (k + 1) sub t) := rfl

@[simp] theorem openRec_app (k : ℕ) (sub t r : InternalTerm Var) :
    openRec k sub (app t r) = app (openRec k sub t) (openRec k sub r) := rfl

@[simp] theorem openRec_one (k : ℕ) (sub : InternalTerm Var) : openRec k sub one = one := rfl

@[simp] theorem openRec_zero (k : ℕ) (sub : InternalTerm Var) : openRec k sub zero = zero := rfl

@[simp] theorem openRec_ite (k : ℕ) (sub c u v : InternalTerm Var) :
    openRec k sub (ite c u v) = ite (openRec k sub c) (openRec k sub u) (openRec k sub v) := rfl

@[simp] theorem openRec_coin (k : ℕ) (sub : InternalTerm Var) : openRec k sub coin = coin := rfl

@[simp] theorem openRec_oplus (k : ℕ) (sub : InternalTerm Var) (p : Prob)
    (u v : InternalTerm Var) :
    openRec k sub (oplus p u v) = oplus p (openRec k sub u) (openRec k sub v) := rfl

private theorem openRec_lc_core {t u v : InternalTerm Var} {i j : ℕ} (hij : i ≠ j)
    (h : openRec j v t = openRec i u (openRec j v t)) : t = openRec i u t := by
  induction t generalizing i j with
  | bvar k =>
    by_cases hjk : j = k
    · subst hjk; simp [hij]
    · simp only [openRec_bvar, hjk, ↓reduceIte] at h ⊢; exact h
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
  | oplus p u' v' ih1 ih2 =>
    simp only [openRec_oplus, oplus.injEq] at h ⊢
    exact ⟨trivial, ih1 hij h.2.1, ih2 hij h.2.2⟩

/-- Opening a locally closed internalised term is a no-op. -/
theorem openRec_lc [Cslib.HasFresh Var] {t : InternalTerm Var} (ht : LC t) (k : ℕ)
    (sub : InternalTerm Var) : openRec k sub t = t := by
  induction ht generalizing k with
  | fvar _ | one | zero | coin => rfl
  | @abs L t _ ih =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists L
    have hstep := ih x hx (k + 1)
    have hcore := openRec_lc_core (i := k + 1) (j := 0) (u := sub) (v := fvar x) (by omega)
      hstep.symm
    exact congrArg InternalTerm.abs hcore.symm
  | app _ _ ih1 ih2 => exact congrArg₂ InternalTerm.app (ih1 k) (ih2 k)
  | ite _ _ _ ih1 ih2 ih3 => simp [ih1 k, ih2 k, ih3 k]
  | oplus p _ _ ih1 ih2 => simp [ih1 k, ih2 k]

section DecEq

variable [DecidableEq Var]

theorem subst_fresh (t : InternalTerm Var) {x : Var} (hx : x ∉ fv t)
    (sub : InternalTerm Var) : subst t x sub = t := by
  induction t with
  | bvar _ | one | zero | coin => rfl
  | fvar y =>
    simp only [fv, Finset.mem_singleton] at hx
    simp [subst, hx]
  | abs t ih => exact congrArg InternalTerm.abs (ih hx)
  | app fn arg ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at hx
    exact congrArg₂ InternalTerm.app (ih1 hx.1) (ih2 hx.2)
  | ite c u v ih1 ih2 ih3 =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [subst, ih1 hx.1.1, ih2 hx.1.2, ih3 hx.2]
  | oplus p u v ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [subst, ih1 hx.1, ih2 hx.2]

theorem subst_openRec [Cslib.HasFresh Var] (t u sub : InternalTerm Var) (x : Var) (k : ℕ)
    (hsub : LC sub) :
    subst (openRec k u t) x sub = openRec k (subst u x sub) (subst t x sub) := by
  induction t generalizing k with
  | bvar i => by_cases h : k = i <;> simp [subst, h]
  | fvar y =>
    by_cases h : x = y
    · subst h; simp [subst, openRec_lc hsub]
    · simp [subst, h]
  | abs t ih => exact congrArg InternalTerm.abs (ih (k + 1))
  | app fn arg ih1 ih2 => exact congrArg₂ InternalTerm.app (ih1 k) (ih2 k)
  | one | zero | coin => rfl
  | ite c u' v' ih1 ih2 ih3 => simp [subst, ih1 k, ih2 k, ih3 k]
  | oplus p u' v' ih1 ih2 => simp [subst, ih1 k, ih2 k]

theorem subst_open_var [Cslib.HasFresh Var] (t sub : InternalTerm Var) {x y : Var}
    (hxy : x ≠ y) (hsub : LC sub) :
    subst (open' t (fvar y)) x sub = open' (subst t x sub) (fvar y) := by
  rw [open', subst_openRec t (fvar y) sub x 0 hsub]
  simp [subst, open', hxy]

theorem subst_intro [Cslib.HasFresh Var] {x : Var} (t u : InternalTerm Var)
    (hx : x ∉ fv t) (hu : LC u) :
    open' t u = subst (open' t (fvar x)) x u := by
  rw [open', open', subst_openRec t (fvar x) u x 0 hu]
  simp [subst, subst_fresh t hx]

theorem LC.subst [Cslib.HasFresh Var] {t sub : InternalTerm Var} (ht : LC t) (x : Var)
    (hsub : LC sub) : LC (InternalTerm.subst t x sub) := by
  induction ht with
  | fvar y =>
    by_cases h : x = y
    · simpa [InternalTerm.subst, h] using hsub
    · simpa [InternalTerm.subst, h] using LC.fvar y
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
  | oplus p _ _ ih1 ih2 => exact LC.oplus p ih1 ih2

omit [DecidableEq Var] in
theorem LC.open' [Cslib.HasFresh Var] {t u : InternalTerm Var} (ht : LC (InternalTerm.abs t))
    (hu : LC u) : LC (InternalTerm.open' t u) := by
  classical
  cases ht with
  | abs L h =>
    obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ fv t)
    simp only [Finset.mem_union, not_or] at hx
    rw [subst_intro t u hx.2 hu]
    exact (h x hx.1).subst x hu

end DecEq

/-- Deterministic one-step reduction for the internalised-probability calculus (Section 3.2):
all rules have probability `1`, with `○ → 0 ⊕_{1/2} 1`. -/
inductive InternalStep : InternalTerm Var → InternalTerm Var → Prop
  /-- β-reduction. -/
  | beta {t r : InternalTerm Var} (ht : LC (abs t)) (hr : LC r) :
      InternalStep (app (abs t) r) (open' t r)
  /-- Conditional true branch. -/
  | ite_one {u v : InternalTerm Var} (hu : LC u) (hv : LC v) :
      InternalStep (ite one u v) u
  /-- Conditional false branch. -/
  | ite_zero {u v : InternalTerm Var} (hu : LC u) (hv : LC v) :
      InternalStep (ite zero u v) v
  /-- Deterministic internalised coin rule: `○ → 0 ⊕_{1/2} 1` (L200). -/
  | coin : InternalStep coin (oplus Prob.half zero one)
  /-- Reduction under λ-abstraction. -/
  | abs (L : Finset Var) {t t' : InternalTerm Var}
      (h : ∀ x ∉ L, InternalStep (open' t (fvar x)) (open' t' (fvar x))) :
      InternalStep (abs t) (abs t')
  /-- Left application congruence. -/
  | app_left {t t' s : InternalTerm Var} (ht : InternalStep t t') (hs : LC s) :
      InternalStep (app t s) (app t' s)
  /-- Right application congruence. -/
  | app_right {s t t' : InternalTerm Var} (hs : LC s) (ht : InternalStep t t') :
      InternalStep (app s t) (app s t')
  /-- Conditional guard congruence. -/
  | ite_cond {c c' u v : InternalTerm Var} (hc : InternalStep c c') (hu : LC u) (hv : LC v) :
      InternalStep (ite c u v) (ite c' u v)
  /-- Conditional `then` congruence. -/
  | ite_then {c u u' v : InternalTerm Var} (hc : LC c) (hu : InternalStep u u') (hv : LC v) :
      InternalStep (ite c u v) (ite c u' v)
  /-- Conditional `else` congruence. -/
  | ite_else {c u v v' : InternalTerm Var} (hc : LC c) (hu : LC u) (hv : InternalStep v v') :
      InternalStep (ite c u v) (ite c u v')
  /-- Left probabilistic-choice congruence. -/
  | oplus_left (p : Prob) {u u' v : InternalTerm Var} (hu : InternalStep u u') (hv : LC v) :
      InternalStep (oplus p u v) (oplus p u' v)
  /-- Right probabilistic-choice congruence. -/
  | oplus_right (p : Prob) {u v v' : InternalTerm Var} (hu : LC u) (hv : InternalStep v v') :
      InternalStep (oplus p u v) (oplus p u v')

/-- Takahashi parallel reduction for `InternalTerm`. -/
inductive InternalPar : InternalTerm Var → InternalTerm Var → Prop
  /-- Free variable reflexivity. -/
  | fvar (x : Var) : InternalPar (fvar x) (fvar x)
  /-- `1` reflexivity. -/
  | one : InternalPar one one
  /-- `0` reflexivity. -/
  | zero : InternalPar zero zero
  /-- `○` reflexivity. -/
  | coin_refl : InternalPar coin coin
  /-- `○ → 0 ⊕_{1/2} 1`. -/
  | coin_step : InternalPar coin (oplus Prob.half zero one)
  /-- Parallel reduction under λ-abstraction. -/
  | abs (L : Finset Var) {t t' : InternalTerm Var}
      (h : ∀ x ∉ L, InternalPar (open' t (fvar x)) (open' t' (fvar x))) :
      InternalPar (abs t) (abs t')
  /-- Parallel reduction of application. -/
  | app {fn fn' arg arg' : InternalTerm Var}
      (hfn : InternalPar fn fn') (harg : InternalPar arg arg') :
      InternalPar (app fn arg) (app fn' arg')
  /-- Parallel β-contraction. -/
  | beta (L : Finset Var) {t t' arg arg' : InternalTerm Var}
      (ht : ∀ x ∉ L, InternalPar (open' t (fvar x)) (open' t' (fvar x)))
      (harg : InternalPar arg arg') :
      InternalPar (app (abs t) arg) (open' t' arg')
  /-- Parallel reduction of conditional. -/
  | ite {c c' u u' v v' : InternalTerm Var}
      (hc : InternalPar c c') (hu : InternalPar u u') (hv : InternalPar v v') :
      InternalPar (ite c u v) (ite c' u' v')
  /-- Parallel `if 1` contraction. -/
  | ite_one {u u' v : InternalTerm Var} (hu : InternalPar u u') (hv : LC v) :
      InternalPar (ite one u v) u'
  /-- Parallel `if 0` contraction. -/
  | ite_zero {u v v' : InternalTerm Var} (hu : LC u) (hv : InternalPar v v') :
      InternalPar (ite zero u v) v'
  /-- Parallel reduction of probabilistic choice `⊕_p`. -/
  | oplus (p : Prob) {u u' v v' : InternalTerm Var}
      (hu : InternalPar u u') (hv : InternalPar v v') :
      InternalPar (oplus p u v) (oplus p u' v')

section ConfluenceProof

private theorem openRec_fvar_comm {x y : Var} {t : InternalTerm Var} {i j : ℕ} (hij : i ≠ j) :
    openRec i (fvar x) (openRec j (fvar y) t) = openRec j (fvar y) (openRec i (fvar x) t) := by
  induction t generalizing i j with
  | bvar k =>
    by_cases hjk : j = k
    · subst hjk; simp [hij]
    · by_cases hik : i = k
      · subst hik; simp [hjk]
      · simp [hjk, hik]
  | fvar _ | one | zero | coin => rfl
  | abs t ih => exact congrArg InternalTerm.abs (ih (by omega))
  | app fn arg ih1 ih2 => exact congrArg₂ InternalTerm.app (ih1 hij) (ih2 hij)
  | ite c u v ih1 ih2 ih3 => simp [ih1 hij, ih2 hij, ih3 hij]
  | oplus p u v ih1 ih2 => simp [ih1 hij, ih2 hij]

private theorem closeRec_openRec_comm [DecidableEq Var] {x y : Var} (hxy : x ≠ y)
    {t : InternalTerm Var} {i j : ℕ} (hij : i ≠ j) :
    closeRec i x (openRec j (fvar y) t) = openRec j (fvar y) (closeRec i x t) := by
  induction t generalizing i j with
  | bvar k =>
    by_cases hjk : j = k
    · subst hjk; simp [closeRec, hxy]
    · simp [closeRec, hjk]
  | fvar z =>
    by_cases hxz : x = z
    · subst hxz; simp [closeRec, Ne.symm hij]
    · simp [closeRec, hxz]
  | abs t ih => exact congrArg InternalTerm.abs (ih (by omega))
  | app fn arg ih1 ih2 => exact congrArg₂ InternalTerm.app (ih1 hij) (ih2 hij)
  | one | zero | coin => rfl
  | ite c u v ih1 ih2 ih3 => simp [closeRec, ih1 hij, ih2 hij, ih3 hij]
  | oplus p u v ih1 ih2 => simp [closeRec, ih1 hij, ih2 hij]

private theorem closeRec_openRec [DecidableEq Var] (t : InternalTerm Var) {x : Var}
    (hx : x ∉ fv t) (k : ℕ) :
    closeRec k x (openRec k (fvar x) t) = t := by
  induction t generalizing k with
  | bvar i => by_cases h : k = i <;> simp [closeRec, h]
  | fvar y =>
    simp only [fv, Finset.mem_singleton] at hx
    simp [closeRec, hx]
  | abs t ih => exact congrArg InternalTerm.abs (ih hx (k + 1))
  | app fn arg ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at hx
    exact congrArg₂ InternalTerm.app (ih1 hx.1 k) (ih2 hx.2 k)
  | one | zero | coin => rfl
  | ite c u v ih1 ih2 ih3 =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [closeRec, ih1 hx.1.1 k, ih2 hx.1.2 k, ih3 hx.2 k]
  | oplus p u v ih1 ih2 =>
    simp only [fv, Finset.mem_union, not_or] at hx
    simp [closeRec, ih1 hx.1 k, ih2 hx.2 k]

private theorem fv_openRec_subset [DecidableEq Var] (k : ℕ) (sub t : InternalTerm Var) :
    fv (openRec k sub t) ⊆ fv t ∪ fv sub := by
  induction t generalizing k with
  | bvar i => by_cases h : k = i <;> simp [fv, h]
  | fvar _ | one | zero | coin => simp [fv]
  | abs t ih => exact ih (k + 1)
  | app fn arg ih1 ih2 =>
    intro z hz
    simp only [openRec_app, fv, Finset.mem_union] at hz ⊢
    rcases hz with hz | hz
    · have := ih1 k hz; simp only [Finset.mem_union] at this; tauto
    · have := ih2 k hz; simp only [Finset.mem_union] at this; tauto
  | ite c u v ih1 ih2 ih3 =>
    intro z hz
    simp only [openRec_ite, fv, Finset.mem_union] at hz ⊢
    rcases hz with (hz | hz) | hz
    · have := ih1 k hz; simp only [Finset.mem_union] at this; tauto
    · have := ih2 k hz; simp only [Finset.mem_union] at this; tauto
    · have := ih3 k hz; simp only [Finset.mem_union] at this; tauto
  | oplus p u v ih1 ih2 =>
    intro z hz
    simp only [openRec_oplus, fv, Finset.mem_union] at hz ⊢
    rcases hz with hz | hz
    · have := ih1 k hz; simp only [Finset.mem_union] at this; tauto
    · have := ih2 k hz; simp only [Finset.mem_union] at this; tauto

private theorem fv_closeRec [DecidableEq Var] (k : ℕ) (x : Var) (t : InternalTerm Var) :
    fv (closeRec k x t) = (fv t).erase x := by
  induction t generalizing k with
  | bvar _ | one | zero | coin => simp [closeRec, fv]
  | fvar y =>
    by_cases h : x = y
    · subst h; simp [closeRec, fv]
    · simp [closeRec, fv, h]
  | abs t ih => exact ih (k + 1)
  | app fn arg ih1 ih2 => simp [closeRec, fv, ih1, ih2, Finset.erase_union_distrib]
  | ite c u v ih1 ih2 ih3 => simp [closeRec, fv, ih1, ih2, ih3, Finset.erase_union_distrib]
  | oplus p u v ih1 ih2 => simp [closeRec, fv, ih1, ih2, Finset.erase_union_distrib]

private theorem openRec_closeRec_lc [DecidableEq Var] [Cslib.HasFresh Var] {t : InternalTerm Var}
    (ht : LC t) (x : Var) (k : ℕ) :
    openRec k (fvar x) (closeRec k x t) = t := by
  induction ht generalizing k with
  | fvar y => by_cases h : x = y <;> simp [closeRec, h]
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
      simp only [Finset.mem_union, Finset.mem_erase, fv, Finset.mem_singleton] at hsub
      rcases hsub with ⟨_, hyt⟩ | hyx
      · exact hy.2 hyt
      · exact hy.1.2 hyx
    have hcl := congrArg (closeRec 0 y) hstep
    rw [closeRec_openRec _ hfv 0, closeRec_openRec _ hy.2 0] at hcl
    exact congrArg InternalTerm.abs hcl
  | app _ _ ih1 ih2 => exact congrArg₂ InternalTerm.app (ih1 k) (ih2 k)
  | one | zero | coin => rfl
  | ite _ _ _ ih1 ih2 ih3 => simp [closeRec, ih1 k, ih2 k, ih3 k]
  | oplus p _ _ ih1 ih2 => simp [closeRec, ih1 k, ih2 k]

private theorem open'_close_eq_subst [DecidableEq Var] [Cslib.HasFresh Var]
    {t sub : InternalTerm Var} (ht : LC t) (x : Var) (hsub : LC sub) :
    open' (closeRec 0 x t) sub = subst t x sub := by
  have h1 := openRec_closeRec_lc ht x 0
  have hfv : x ∉ fv (closeRec 0 x t) := by
    rw [fv_closeRec]; exact Finset.notMem_erase x (fv t)
  calc
    open' (closeRec 0 x t) sub
        = openRec 0 (subst (fvar x) x sub) (subst (closeRec 0 x t) x sub) := by
          simp [open', subst, subst_fresh _ hfv]
    _ = subst (openRec 0 (fvar x) (closeRec 0 x t)) x sub :=
          (subst_openRec _ _ _ _ _ hsub).symm
    _ = subst t x sub := by rw [h1]

private theorem InternalPar.refl_of_lc {t : InternalTerm Var} (ht : LC t) :
    InternalPar t t := by
  induction ht with
  | fvar x => exact .fvar x
  | abs L _ ih => exact .abs L ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | one => exact .one
  | zero => exact .zero
  | ite _ _ _ ih1 ih2 ih3 => exact .ite ih1 ih2 ih3
  | coin => exact .coin_refl
  | oplus p _ _ ih1 ih2 => exact .oplus p ih1 ih2

private theorem InternalPar.lc_left {t t' : InternalTerm Var} (h : InternalPar t t') :
    LC t := by
  induction h with
  | fvar x => exact .fvar x
  | one => exact .one
  | zero => exact .zero
  | coin_refl | coin_step => exact .coin
  | abs L _ ih => exact .abs L ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | beta L _ _ ih1 ih2 => exact .app (.abs L ih1) ih2
  | ite _ _ _ ih1 ih2 ih3 => exact .ite ih1 ih2 ih3
  | ite_one _ hv ih => exact .ite .one ih hv
  | ite_zero hu _ ih => exact .ite .zero hu ih
  | oplus p _ _ ih1 ih2 => exact .oplus p ih1 ih2

private theorem InternalPar.lc_right [Cslib.HasFresh Var] {t t' : InternalTerm Var}
    (h : InternalPar t t') : LC t' := by
  induction h with
  | fvar x => exact .fvar x
  | one => exact .one
  | zero => exact .zero
  | coin_refl => exact .coin
  | coin_step => exact .oplus Prob.half .zero .one
  | abs L _ ih => exact .abs L ih
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | beta L _ _ ih1 ih2 => exact LC.open' (.abs L ih1) ih2
  | ite _ _ _ ih1 ih2 ih3 => exact .ite ih1 ih2 ih3
  | ite_one _ _ ih => exact ih
  | ite_zero _ _ ih => exact ih
  | oplus p _ _ ih1 ih2 => exact .oplus p ih1 ih2

private theorem InternalStep.subst [DecidableEq Var] [Cslib.HasFresh Var]
    {t t' r : InternalTerm Var} (x : Var) (ht : InternalStep t t') (hr : LC r) :
    InternalStep (InternalTerm.subst t x r) (InternalTerm.subst t' x r) := by
  induction ht with
  | @beta t s ht hs =>
    simp only [InternalTerm.subst]
    rw [open', subst_openRec t s r x 0 hr]
    exact .beta (ht.subst x hr) (hs.subst x hr)
  | ite_one hu hv => exact .ite_one (hu.subst x hr) (hv.subst x hr)
  | ite_zero hu hv => exact .ite_zero (hu.subst x hr) (hv.subst x hr)
  | coin => exact .coin
  | @abs L t t' _ ih =>
    refine .abs (L ∪ {x}) fun y hy ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← subst_open_var t r (Ne.symm hy.2) hr, ← subst_open_var t' r (Ne.symm hy.2) hr]
    exact ih y hy.1
  | app_left _ hs ih => exact .app_left ih (hs.subst x hr)
  | app_right hs _ ih => exact .app_right (hs.subst x hr) ih
  | ite_cond _ hu hv ih => exact .ite_cond ih (hu.subst x hr) (hv.subst x hr)
  | ite_then hc _ hv ih => exact .ite_then (hc.subst x hr) ih (hv.subst x hr)
  | ite_else hc hu _ ih => exact .ite_else (hc.subst x hr) (hu.subst x hr) ih
  | oplus_left p _ hv ih => exact .oplus_left p ih (hv.subst x hr)
  | oplus_right p hu _ ih => exact .oplus_right p (hu.subst x hr) ih

private theorem InternalStep.lc_left {t t' : InternalTerm Var} (h : InternalStep t t') :
    LC t := by
  induction h with
  | beta ht hr => exact .app ht hr
  | ite_one hu hv => exact .ite .one hu hv
  | ite_zero hu hv => exact .ite .zero hu hv
  | coin => exact .coin
  | abs L _ ih => exact .abs L ih
  | app_left _ hs ih => exact .app ih hs
  | app_right hs _ ih => exact .app hs ih
  | ite_cond _ hu hv ih => exact .ite ih hu hv
  | ite_then hc _ hv ih => exact .ite hc ih hv
  | ite_else hc hu _ ih => exact .ite hc hu ih
  | oplus_left p _ hv ih => exact .oplus p ih hv
  | oplus_right p hu _ ih => exact .oplus p hu ih

private theorem InternalStep.lc_right [Cslib.HasFresh Var] {t t' : InternalTerm Var}
    (h : InternalStep t t') : LC t' := by
  induction h with
  | beta ht hr => exact ht.open' hr
  | ite_one hu _ => exact hu
  | ite_zero _ hv => exact hv
  | coin => exact .oplus Prob.half .zero .one
  | abs L _ ih => exact .abs L ih
  | app_left _ hs ih => exact .app ih hs
  | app_right hs _ ih => exact .app hs ih
  | ite_cond _ hu hv ih => exact .ite ih hu hv
  | ite_then hc _ hv ih => exact .ite hc ih hv
  | ite_else hc hu _ ih => exact .ite hc hu ih
  | oplus_left p _ hv ih => exact .oplus p ih hv
  | oplus_right p hu _ ih => exact .oplus p hu ih

private theorem InternalPar.subst [DecidableEq Var] [Cslib.HasFresh Var]
    {t t' r r' : InternalTerm Var} (x : Var)
    (ht : InternalPar t t') (hr : InternalPar r r') :
    InternalPar (InternalTerm.subst t x r) (InternalTerm.subst t' x r') := by
  induction ht with
  | fvar y =>
    by_cases h : x = y
    · simpa [InternalTerm.subst, h] using hr
    · simpa [InternalTerm.subst, h] using InternalPar.fvar y
  | one => exact .one
  | zero => exact .zero
  | coin_refl => exact .coin_refl
  | coin_step => exact .coin_step
  | @abs L t t' _ ih =>
    refine .abs (L ∪ {x}) fun y hy ↦ ?_
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← subst_open_var t r (Ne.symm hy.2) hr.lc_left,
      ← subst_open_var t' r' (Ne.symm hy.2) hr.lc_right]
    exact ih y hy.1
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | @beta L t t' arg arg' _ _ ih1 ih2 =>
    simp only [InternalTerm.subst]
    rw [open', subst_openRec t' arg' r' x 0 hr.lc_right]
    refine .beta (L ∪ {x}) (fun y hy ↦ ?_) ih2
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hy
    rw [← subst_open_var t r (Ne.symm hy.2) hr.lc_left,
      ← subst_open_var t' r' (Ne.symm hy.2) hr.lc_right]
    exact ih1 y hy.1
  | ite _ _ _ ih1 ih2 ih3 => exact .ite ih1 ih2 ih3
  | ite_one _ hv ih => exact .ite_one ih (hv.subst x hr.lc_left)
  | ite_zero hu _ ih => exact .ite_zero (hu.subst x hr.lc_left) ih
  | oplus p _ _ ih1 ih2 => exact .oplus p ih1 ih2

private theorem InternalPar.open' [Cslib.HasFresh Var] {L : Finset Var}
    {t t' r r' : InternalTerm Var}
    (ht : ∀ x ∉ L, InternalPar (InternalTerm.open' t (InternalTerm.fvar x))
      (InternalTerm.open' t' (InternalTerm.fvar x)))
    (hr : InternalPar r r') :
    InternalPar (InternalTerm.open' t r) (InternalTerm.open' t' r') := by
  classical
  obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ fv t ∪ fv t')
  simp only [Finset.mem_union, not_or] at hx
  rw [subst_intro t r hx.1.2 hr.lc_left, subst_intro t' r' hx.2 hr.lc_right]
  exact (ht x hx.1.1).subst x hr

private theorem internalStep_le_par :
    (InternalStep (Var := Var)) ≤ InternalPar := by
  intro t t' h
  induction h with
  | beta ht hr =>
    cases ht with
    | abs L hbody =>
      exact .beta L (fun x hx ↦ InternalPar.refl_of_lc (hbody x hx)) (InternalPar.refl_of_lc hr)
  | ite_one hu hv => exact .ite_one (InternalPar.refl_of_lc hu) hv
  | ite_zero hu hv => exact .ite_zero hu (InternalPar.refl_of_lc hv)
  | coin => exact .coin_step
  | abs L _ ih => exact .abs L ih
  | app_left _ hs ih => exact .app ih (InternalPar.refl_of_lc hs)
  | app_right hs _ ih => exact .app (InternalPar.refl_of_lc hs) ih
  | ite_cond _ hu hv ih =>
    exact .ite ih (InternalPar.refl_of_lc hu) (InternalPar.refl_of_lc hv)
  | ite_then hc _ hv ih =>
    exact .ite (InternalPar.refl_of_lc hc) ih (InternalPar.refl_of_lc hv)
  | ite_else hc hu _ ih =>
    exact .ite (InternalPar.refl_of_lc hc) (InternalPar.refl_of_lc hu) ih
  | oplus_left p _ hv ih => exact .oplus p ih (InternalPar.refl_of_lc hv)
  | oplus_right p hu _ ih => exact .oplus p (InternalPar.refl_of_lc hu) ih

private theorem steps_app_left {t t' s : InternalTerm Var} (hs : LC s)
    (h : Relation.ReflTransGen InternalStep t t') :
    Relation.ReflTransGen InternalStep (app t s) (app t' s) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.app_left hstep hs)

private theorem steps_app_right {s t t' : InternalTerm Var} (hs : LC s)
    (h : Relation.ReflTransGen InternalStep t t') :
    Relation.ReflTransGen InternalStep (app s t) (app s t') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.app_right hs hstep)

private theorem steps_ite_cond {c c' u v : InternalTerm Var} (hu : LC u) (hv : LC v)
    (h : Relation.ReflTransGen InternalStep c c') :
    Relation.ReflTransGen InternalStep (ite c u v) (ite c' u v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.ite_cond hstep hu hv)

private theorem steps_ite_then {c u u' v : InternalTerm Var} (hc : LC c) (hv : LC v)
    (h : Relation.ReflTransGen InternalStep u u') :
    Relation.ReflTransGen InternalStep (ite c u v) (ite c u' v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.ite_then hc hstep hv)

private theorem steps_ite_else {c u v v' : InternalTerm Var} (hc : LC c) (hu : LC u)
    (h : Relation.ReflTransGen InternalStep v v') :
    Relation.ReflTransGen InternalStep (ite c u v) (ite c u v') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.ite_else hc hu hstep)

private theorem steps_oplus_left (p : Prob) {u u' v : InternalTerm Var} (hv : LC v)
    (h : Relation.ReflTransGen InternalStep u u') :
    Relation.ReflTransGen InternalStep (oplus p u v) (oplus p u' v) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.oplus_left p hstep hv)

private theorem steps_oplus_right (p : Prob) {u v v' : InternalTerm Var} (hu : LC u)
    (h : Relation.ReflTransGen InternalStep v v') :
    Relation.ReflTransGen InternalStep (oplus p u v) (oplus p u v') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (.oplus_right p hu hstep)

private theorem step_abs_close [DecidableEq Var] [Cslib.HasFresh Var] {x : Var}
    {t t' : InternalTerm Var} (h : InternalStep t t') :
    InternalStep (abs (closeRec 0 x t)) (abs (closeRec 0 x t')) := by
  refine .abs ∅ fun y _ ↦ ?_
  rw [open'_close_eq_subst h.lc_left x (.fvar y), open'_close_eq_subst h.lc_right x (.fvar y)]
  exact h.subst x (.fvar y)

private theorem steps_abs_close [DecidableEq Var] [Cslib.HasFresh Var] {x : Var}
    {t t' : InternalTerm Var} (h : Relation.ReflTransGen InternalStep t t') :
    Relation.ReflTransGen InternalStep (abs (closeRec 0 x t)) (abs (closeRec 0 x t')) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (step_abs_close hstep)

private theorem steps_abs_cong [Cslib.HasFresh Var] (L : Finset Var) {t t' : InternalTerm Var}
    (h : ∀ x ∉ L, Relation.ReflTransGen InternalStep
      (InternalTerm.open' t (fvar x)) (InternalTerm.open' t' (fvar x))) :
    Relation.ReflTransGen InternalStep (abs t) (abs t') := by
  classical
  obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L ∪ fv t ∪ fv t')
  simp only [Finset.mem_union, not_or] at hx
  have hcl := steps_abs_close (x := x) (h x hx.1.1)
  rwa [InternalTerm.open', InternalTerm.open', closeRec_openRec t hx.1.2 0,
    closeRec_openRec t' hx.2 0] at hcl

private theorem internalPar_le_reflTransGen_step [Cslib.HasFresh Var] :
    (InternalPar (Var := Var)) ≤ Relation.ReflTransGen InternalStep := by
  intro t t' h
  induction h with
  | fvar _ | one | zero | coin_refl => exact .refl
  | coin_step => exact .single .coin
  | abs L _ ih => exact steps_abs_cong L ih
  | app hfn harg ih1 ih2 =>
    exact (steps_app_left harg.lc_left ih1).trans (steps_app_right hfn.lc_right ih2)
  | beta L ht harg ih1 ih2 =>
    have hlc_t' : LC (abs _) := .abs L fun x hx ↦ (ht x hx).lc_right
    have h1 := steps_app_left harg.lc_left (steps_abs_cong L ih1)
    have h2 := steps_app_right hlc_t' ih2
    exact (h1.trans h2).tail (.beta hlc_t' harg.lc_right)
  | ite hc hu hv ih1 ih2 ih3 =>
    exact ((steps_ite_cond hu.lc_left hv.lc_left ih1).trans
      (steps_ite_then hc.lc_right hv.lc_left ih2)).trans
      (steps_ite_else hc.lc_right hu.lc_right ih3)
  | ite_one hu hv ih =>
    exact (steps_ite_then .one hv ih).tail (.ite_one hu.lc_right hv)
  | ite_zero hu hv ih =>
    exact (steps_ite_else .zero hu ih).tail (.ite_zero hu hv.lc_right)
  | oplus p hu hv ih1 ih2 =>
    exact (steps_oplus_left p hv.lc_left ih1).trans (steps_oplus_right p hu.lc_right ih2)

private theorem reflTransGen_par_eq_step [Cslib.HasFresh Var] :
    Relation.ReflTransGen (InternalPar (Var := Var)) =
      Relation.ReflTransGen (InternalStep (Var := Var)) :=
  le_antisymm (Relation.reflTransGen_le_of_le internalPar_le_reflTransGen_step)
    (Relation.ReflTransGen.mono internalStep_le_par)

/-- Parallel reduction `InternalPar` satisfies the diamond property. -/
theorem InternalPar.diamond [Cslib.HasFresh Var] : Relation.Diamond (InternalPar (Var := Var)) := by
  classical
  intro t t₁ t₂ h1
  induction h1 generalizing t₂ with
  | fvar x =>
    intro h2; cases h2; exact ⟨InternalTerm.fvar x, .fvar x, .fvar x⟩
  | one =>
    intro h2; cases h2; exact ⟨InternalTerm.one, .one, .one⟩
  | zero =>
    intro h2; cases h2; exact ⟨InternalTerm.zero, .zero, .zero⟩
  | coin_refl =>
    intro h2
    cases h2 with
    | coin_refl => exact ⟨InternalTerm.coin, .coin_refl, .coin_refl⟩
    | coin_step =>
      exact ⟨InternalTerm.oplus Prob.half InternalTerm.zero InternalTerm.one,
        .coin_step, .oplus Prob.half .zero .one⟩
  | coin_step =>
    intro h2
    cases h2 with
    | coin_refl =>
      exact ⟨InternalTerm.oplus Prob.half InternalTerm.zero InternalTerm.one,
        .oplus Prob.half .zero .one, .coin_step⟩
    | coin_step =>
      exact ⟨InternalTerm.oplus Prob.half InternalTerm.zero InternalTerm.one,
        .oplus Prob.half .zero .one, .oplus Prob.half .zero .one⟩
  | @abs L₁ t s₁ hbody₁ ih =>
    intro h2
    cases h2 with
    | @abs L₂ _ s₂ hbody₂ =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂ ∪ fv s₁ ∪ fv s₂)
      simp only [Finset.mem_union, not_or] at hx
      obtain ⟨w, hw1, hw2⟩ := ih x hx.1.1.1 (hbody₂ x hx.1.1.2)
      refine ⟨InternalTerm.abs (closeRec 0 x w), ?_, ?_⟩
      · refine .abs ∅ fun y _ ↦ ?_
        rw [open'_close_eq_subst hw1.lc_right x (.fvar y),
          subst_intro s₁ (InternalTerm.fvar y) hx.1.2 (.fvar y)]
        exact hw1.subst x (.fvar y)
      · refine .abs ∅ fun y _ ↦ ?_
        rw [open'_close_eq_subst hw2.lc_right x (.fvar y),
          subst_intro s₂ (InternalTerm.fvar y) hx.2 (.fvar y)]
        exact hw2.subst x (.fvar y)
  | @app fn fn₁ arg arg₁ hfn harg ih1 ih2 =>
    intro h2
    cases h2 with
    | @app _ fn₂ _ arg₂ hfn₂ harg₂ =>
      obtain ⟨fn', hfn1', hfn2'⟩ := ih1 hfn₂
      obtain ⟨arg', harg1', harg2'⟩ := ih2 harg₂
      exact ⟨InternalTerm.app fn' arg', .app hfn1' harg1', .app hfn2' harg2'⟩
    | @beta L₂ body body₂ _ arg₂ hbody₂ harg₂ =>
      obtain ⟨arg', harg1', harg2'⟩ := ih2 harg₂
      obtain ⟨fn', hfn1', hfn2'⟩ := ih1 (.abs L₂ hbody₂)
      cases hfn with
      | @abs _ _ body₁ _ =>
        cases hfn1' with
        | @abs L₃ _ w hbody₃ =>
          cases hfn2' with
          | @abs L₄ _ _ hbody₄ =>
            exact ⟨InternalTerm.open' w arg', .beta L₃ hbody₃ harg1',
              InternalPar.open' hbody₄ harg2'⟩
  | @beta L₁ body body₁ arg arg₁ hbody₁ harg₁ ih1 ih2 =>
    intro h2
    cases h2 with
    | @app _ fn₂ _ arg₂ hfn₂ harg₂ =>
      cases hfn₂ with
      | @abs L₂ _ body₂ hbody₂ =>
        obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂ ∪ fv body₁ ∪ fv body₂)
        simp only [Finset.mem_union, not_or] at hx
        obtain ⟨arg', harg1', harg2'⟩ := ih2 harg₂
        obtain ⟨w, hw1, hw2⟩ := ih1 x hx.1.1.1 (hbody₂ x hx.1.1.2)
        refine ⟨InternalTerm.open' (closeRec 0 x w) arg', ?_, ?_⟩
        · rw [open'_close_eq_subst hw1.lc_right x harg1'.lc_right,
            subst_intro body₁ arg₁ hx.1.2 harg₁.lc_right]
          exact hw1.subst x harg1'
        · refine .beta ∅ (fun y _ ↦ ?_) harg2'
          rw [open'_close_eq_subst hw2.lc_right x (.fvar y),
            subst_intro body₂ (InternalTerm.fvar y) hx.2 (.fvar y)]
          exact hw2.subst x (.fvar y)
    | @beta L₂ _ body₂ _ arg₂ hbody₂ harg₂ =>
      obtain ⟨x, hx⟩ := Cslib.HasFresh.fresh_exists (L₁ ∪ L₂ ∪ fv body₁ ∪ fv body₂)
      simp only [Finset.mem_union, not_or] at hx
      obtain ⟨arg', harg1', harg2'⟩ := ih2 harg₂
      obtain ⟨w, hw1, hw2⟩ := ih1 x hx.1.1.1 (hbody₂ x hx.1.1.2)
      refine ⟨InternalTerm.subst w x arg', ?_, ?_⟩
      · rw [subst_intro body₁ arg₁ hx.1.2 harg₁.lc_right]
        exact hw1.subst x harg1'
      · rw [subst_intro body₂ arg₂ hx.2 harg₂.lc_right]
        exact hw2.subst x harg2'
  | @ite c c₁ u u₁ v v₁ hc hu hv ihc ihu ihv =>
    intro h2
    cases h2 with
    | ite hc₂ hu₂ hv₂ =>
      obtain ⟨c', hc1', hc2'⟩ := ihc hc₂
      obtain ⟨u', hu1', hu2'⟩ := ihu hu₂
      obtain ⟨v', hv1', hv2'⟩ := ihv hv₂
      exact ⟨InternalTerm.ite c' u' v', .ite hc1' hu1' hv1', .ite hc2' hu2' hv2'⟩
    | ite_one hu₂ _ =>
      cases hc
      obtain ⟨u', hu1', hu2'⟩ := ihu hu₂
      exact ⟨u', .ite_one hu1' hv.lc_right, hu2'⟩
    | ite_zero _ hv₂ =>
      cases hc
      obtain ⟨v', hv1', hv2'⟩ := ihv hv₂
      exact ⟨v', .ite_zero hu.lc_right hv1', hv2'⟩
  | ite_one hu hv ihu =>
    intro h2
    cases h2 with
    | ite hc₂ hu₂ _ =>
      cases hc₂
      obtain ⟨u', hu1', hu2'⟩ := ihu hu₂
      exact ⟨u', hu1', .ite_one hu2' (by exact (by assumption : InternalPar _ _).lc_right)⟩
    | ite_one hu₂ _ =>
      obtain ⟨u', hu1', hu2'⟩ := ihu hu₂
      exact ⟨u', hu1', hu2'⟩
  | ite_zero hu hv ihv =>
    intro h2
    cases h2 with
    | ite hc₂ _ hv₂ =>
      cases hc₂
      obtain ⟨v', hv1', hv2'⟩ := ihv hv₂
      exact ⟨v', hv1', .ite_zero (by exact (by assumption : InternalPar _ _).lc_right) hv2'⟩
    | ite_zero _ hv₂ =>
      obtain ⟨v', hv1', hv2'⟩ := ihv hv₂
      exact ⟨v', hv1', hv2'⟩
  | oplus p hu hv ihu ihv =>
    intro h2
    cases h2 with
    | oplus _ hu₂ hv₂ =>
      obtain ⟨u', hu1', hu2'⟩ := ihu hu₂
      obtain ⟨v', hv1', hv2'⟩ := ihv hv₂
      exact ⟨InternalTerm.oplus p u' v', .oplus p hu1' hv1', .oplus p hu2' hv2'⟩

/-- **Global confluence of internalised-probability $\lambda_\circ$** (Section 3.2,
`sec:circulito`): replacing probabilistic coin reduction by `○ → 0 ⊕_{1/2} 1` yields a
globally confluent calculus (proved unconditionally via `Relation.Diamond.to_confluent`). -/
theorem internalStep_confluent [Cslib.HasFresh Var] :
    Relation.Confluent (InternalStep (Var := Var)) := by
  change Relation.Diamond (Relation.ReflTransGen (InternalStep (Var := Var)))
  rw [← reflTransGen_par_eq_step]
  exact InternalPar.diamond.to_confluent

end ConfluenceProof

/-! ### Figure 1 Convergence in the Internalised Calculus (Section 3.2, L204) -/

section Figure1Internal

/-- The internalised coin outcome `0 ⊕_{1/2} 1`. -/
@[expose] noncomputable def internalCoinVal : InternalTerm ℕ :=
  oplus Prob.half zero one

/-- `λy. y a b` in the internalised calculus. -/
@[expose] def internalPairBody (a b : InternalTerm ℕ) : InternalTerm ℕ :=
  abs (app (app (bvar 0) a) b)

/-- Figure 1's term `(λx. λy. y x x) ○` in the internalised calculus. -/
@[expose] def internalFig1Term : InternalTerm ℕ :=
  app (abs (abs (app (app (bvar 0) (bvar 1)) (bvar 1)))) coin

private theorem lc_internalFig1Abs :
    LC (abs (abs (app (app (bvar 0) (bvar 1)) (bvar 1))) : InternalTerm ℕ) := by
  refine LC.abs ∅ fun x _ ↦ ?_
  simp only [open', openRec_abs, openRec_app, openRec_bvar, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  refine LC.abs ∅ fun y _ ↦ ?_
  simp only [open', openRec_app, openRec_bvar, openRec_fvar, ↓reduceIte]
  exact LC.app (LC.app (LC.fvar y) (LC.fvar x)) (LC.fvar x)

/-- Both branches of Figure 1 in the internalised calculus (L204):
left branch passes through `(λx. λy. y x x) (0 ⊕_{1/2} 1)`, right branch passes through
`λy. y ○ ○`, and both converge to `λy. y (0 ⊕_{1/2} 1) (0 ⊕_{1/2} 1)`. -/
theorem internal_fig1_join :
    let target := internalPairBody internalCoinVal internalCoinVal
    let leftMid := app (abs (abs (app (app (bvar 0) (bvar 1)) (bvar 1)))) internalCoinVal
    let rightMid := internalPairBody coin coin
    InternalStep internalFig1Term leftMid ∧
    InternalStep leftMid target ∧
    InternalStep internalFig1Term rightMid ∧
    Relation.ReflTransGen InternalStep rightMid target := by
  have hlcVal : LC internalCoinVal := LC.oplus Prob.half LC.zero LC.one
  have hleft1 : InternalStep internalFig1Term
      (app (abs (abs (app (app (bvar 0) (bvar 1)) (bvar 1)))) internalCoinVal) :=
    InternalStep.app_right lc_internalFig1Abs InternalStep.coin
  have hleft2 : InternalStep
      (app (abs (abs (app (app (bvar 0) (bvar 1)) (bvar 1)))) internalCoinVal)
      (internalPairBody internalCoinVal internalCoinVal) := by
    simpa [internalPairBody, open', internalCoinVal] using
      InternalStep.beta lc_internalFig1Abs hlcVal
  have hright1 : InternalStep internalFig1Term (internalPairBody coin coin) := by
    simpa [internalFig1Term, internalPairBody, open'] using
      InternalStep.beta lc_internalFig1Abs LC.coin
  have hright2 : InternalStep (internalPairBody coin coin)
      (internalPairBody internalCoinVal coin) := by
    refine InternalStep.abs ∅ fun y _ ↦ ?_
    simp only [open', openRec_app, openRec_bvar, ↓reduceIte, openRec_coin,
      internalCoinVal, openRec_oplus, openRec_zero, openRec_one]
    exact InternalStep.app_left (InternalStep.app_right (LC.fvar y) InternalStep.coin) LC.coin
  have hright3 : InternalStep (internalPairBody internalCoinVal coin)
      (internalPairBody internalCoinVal internalCoinVal) := by
    refine InternalStep.abs ∅ fun y _ ↦ ?_
    simp only [open', openRec_app, openRec_bvar, ↓reduceIte, openRec_coin,
      internalCoinVal, openRec_oplus, openRec_zero, openRec_one]
    exact InternalStep.app_right (LC.app (LC.fvar y) hlcVal) InternalStep.coin
  exact ⟨hleft1, hleft2, hright1, (Relation.ReflTransGen.single hright2).tail hright3⟩

end Figure1Internal

end InternalTerm

end Papers.arxiv_2106_06633

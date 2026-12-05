module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import Mathlib.Tactic.FinCases

/-!
# Multi-Stack `FinTM2` Splicing Primitives and Preprocessing Adapter

This internal support module provides multi-stack Turing machine (`Turing.FinTM2`) configuration,
statement-lifting, stack-transfer, and stack-draining combinators, together with the preprocessing
adapter `preCompAux`, strictly inside `Papers.arxiv_2104_06547`.

## Main declarations

- **Splicing helpers**: `sampleOpt`, `cfg_ext`, `outputsInTimeOfExists`, `liftStmt`, `liftCfg`,
  `iterate_liftStmt`, `transferStmt`, `exists_iterate_transferStmt`, `drainStmt`,
  `exists_iterate_drainStmt`.
- **Preprocessing adapter**: `preCompAux`, `preCompAux_outputsInTime`.

## Source correspondence

Internal machine-splicing infrastructure supporting `whileBitsAux`, `guardedBoolAux`, and the
uniform `Turing.FinTM2` algorithm realizations in `Papers.arxiv_2104_06547`.
-/

public section

namespace Papers.arxiv_2104_06547

open Computability Turing StateTransition

/-! ### 1. Multi-Stack Splicing and Stack-Transfer Primitives -/

section SplicingHelpers

/-- Classical inhabited witness option used only as a dummy fallback in total `TM2.Stmt` branches.
-/
noncomputable def sampleOpt (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

theorem sampleOpt_isSome {α : Type} (x : α) : (sampleOpt α).isSome := by
  classical simp [sampleOpt, show Nonempty α from ⟨x⟩]

theorem cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

theorem iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

theorem exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterate_bind_some_step f s hstep, hev]⟩

theorem exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

/-- Builds a `TM2OutputsInTime` witness from explicit initial/halting `TM2.Cfg` records and an
existential step-count certificate. -/
noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

/-- Lifts a `TM2.Stmt` from a component machine into a combined machine, redirecting `halt` to
`onHalt`. -/
def liftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q =>
    .push (injK k) (fun s ↦ f (getσ s)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .load a q =>
    .load (fun s ↦ setσ s (a (getσ s))) (liftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (liftStmt injK injΛ onHalt getσ setσ q₁) (liftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

/-- Lifts a component configuration into the combined machine configuration space. -/
def liftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

lemma liftCfg_def {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) :
    liftCfg injK injΛ onHalt mkσ mkStk c =
      ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩ := by
  rfl

@[simp] theorem liftCfg_l {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) :
    (liftCfg injK injΛ onHalt mkσ mkStk c).l =
      match c.l with | some l => some (injΛ l) | none => onHalt := by rfl

@[simp] theorem liftCfg_var {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) :
    (liftCfg injK injΛ onHalt mkσ mkStk c).var = mkσ c.var := by rfl

@[simp] theorem liftCfg_stk {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) :
    (liftCfg injK injΛ onHalt mkσ mkStk c).stk = mkStk c.stk := by rfl

lemma stepAux_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (liftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [liftStmt, TM2.stepAux, liftCfg, hget]
  | halt => cases onHalt <;> rfl

/-- Multi-step simulation theorem for lifted component `TM2` executions. -/
theorem iterate_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = liftStmt injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (liftCfg injK injΛ onHalt mkσ mkStk c)) =
      some (liftCfg injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [iterate_bind_none] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [iterate_bind_some_step _ t hstep₀] at ht
      have hstep : TM2.step M' (liftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, stepAux_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [iterate_bind_some_step _ t hstep]; exact ih ht

/-- Loop statement transferring all symbols from stack `kSrc` onto `kDst` via `tr`, reversing
order and jumping to `onEmpty` upon exhaustion. -/
def transferStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀)
          (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

/-- Step-count theorem for `transferStmt`: completes in at most `u.length + 1` steps. -/
theorem exists_iterate_transferStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = transferStmt kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (cfg_ext rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine exists_iterate_step ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
          Function.update_of_ne hk]; rfl

/-- Loop statement draining all symbols from stack `k`, jumping to `onEmpty` once empty. -/
def drainStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type} (k : K')
    (getFlag : σ' → Bool) (setOpt : Option (Γ' k) → σ') (v₀ : σ') (lLoop : Λ')
    (onEmpty : Option Λ') : TM2.Stmt Γ' Λ' σ' :=
  .pop k (fun _ o ↦ setOpt o)
    (.branch getFlag (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop))
      (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

/-- Step-count theorem for `drainStmt`: clears `u` in at most `u.length + 1` steps. -/
theorem exists_iterate_drainStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ') (k : K')
    (getFlag : σ' → Bool) (setOpt : Option (Γ' k) → σ') (v₀ : σ')
    (hget_some : ∀ x, getFlag (setOpt (some x)) = true)
    (hget_none : getFlag (setOpt none) = false)
    (lLoop : Λ') (onEmpty : Option Λ')
    (hM : M lLoop = drainStmt k getFlag setOpt v₀ lLoop onEmpty)
    (S₀ : ∀ j, List (Γ' j)) (u : List (Γ' k)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s] (some ⟨some lLoop, v₀, Function.update S₀ k u⟩) =
        some ⟨onEmpty, v₀, Function.update S₀ k []⟩ := by
  induction u with
  | nil =>
    refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
    change some (TM2.stepAux (M lLoop) v₀ _) = _
    rw [hM]; dsimp only [drainStmt, TM2.stepAux]
    rw [Function.update_self]
    simp only [List.head?_nil, hget_none, Bool.cond_false, List.tail_nil, Function.update_idem]
    cases onEmpty <;> rfl
  | cons x xs ih =>
    rw [List.length_cons, Nat.add_right_comm]
    refine exists_iterate_step ?_ ih
    change some (TM2.stepAux (M lLoop) v₀ _) = _
    rw [hM]; dsimp only [drainStmt, TM2.stepAux]
    rw [Function.update_self]
    simp only [List.head?_cons, hget_some, Bool.cond_true, List.tail_cons, Function.update_idem]

end SplicingHelpers

/-! ### 2. Precomputation Adapter `preCompAux` -/

section PreCompTM2

private abbrev PreK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit
private abbrev PreΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

private abbrev preΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    PreK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr () => βΓ

private noncomputable def preProg {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} (Mpre : TM2ComputableInPolyTime ea eb f)
    (Mwork : TM2ComputableAux βΓ Bool) :
    PreΛ Mpre.tm.Λ Mwork.tm.Λ →
      TM2.Stmt (preΓ Mpre.tm.Γ Mwork.tm.Γ βΓ) (PreΛ Mpre.tm.Λ Mwork.tm.Λ)
        (Mpre.tm.σ × Mwork.tm.σ × Option βΓ × Option (Mwork.tm.Γ Mwork.tm.k₀)) :=
  let v₀ := (Mpre.tm.initialState, Mwork.tm.initialState, none, none)
  let injK₁ : Mpre.tm.K → PreK Mpre.tm.K Mwork.tm.K := Sum.inl ∘ Sum.inl
  let injK₂ : Mwork.tm.K → PreK Mpre.tm.K Mwork.tm.K := Sum.inl ∘ Sum.inr
  let injΛ₁ : Mpre.tm.Λ → PreΛ Mpre.tm.Λ Mwork.tm.Λ := Sum.inl ∘ Sum.inl
  let injΛ₂ : Mwork.tm.Λ → PreΛ Mpre.tm.Λ Mwork.tm.Λ := Sum.inl ∘ Sum.inr
  fun
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (Mpre.tm.m l)
    | .inr false =>
      transferStmt (injK₁ Mpre.tm.k₁) (.inr ()) Mpre.outputAlphabet
        (fun s ↦ s.2.2.1) (fun o ↦ (Mpre.tm.initialState, Mwork.tm.initialState, o, none)) v₀
        (.inr false) (some (.inr true)) (sampleOpt βΓ)
    | .inr true =>
      transferStmt (.inr ()) (injK₂ Mwork.tm.k₀) Mwork.inputAlphabet.symm
        (fun s ↦ s.2.2.2) (fun o ↦ (Mpre.tm.initialState, Mwork.tm.initialState, none, o)) v₀
        (.inr true) (some (injΛ₂ Mwork.tm.main)) (sampleOpt (Mwork.tm.Γ Mwork.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (Mwork.tm.m l)

/-- Chains a polynomial-time preprocessing machine `Mpre : TM2ComputableInPolyTime ea eb f` into
any worker `Mwork : TM2ComputableAux βΓ Bool`. -/
noncomputable def preCompAux {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} (Mpre : TM2ComputableInPolyTime ea eb f)
    (Mwork : TM2ComputableAux βΓ Bool) : TM2ComputableAux αΓ Bool :=
  let _ := Mpre.tm.kDecidableEq; let _ := Mwork.tm.kDecidableEq
  let _ := Mpre.tm.kFin; let _ := Mwork.tm.kFin
  let _ := Mpre.tm.ΛFin; let _ := Mwork.tm.ΛFin
  let _ := Mpre.tm.σFin; let _ := Mwork.tm.σFin
  let _ := Mpre.tm.Γk₀Fin; let _ := Mwork.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ Mwork.inputAlphabet
  { tm :=
      { K := PreK Mpre.tm.K Mwork.tm.K
        k₀ := Sum.inl (Sum.inl Mpre.tm.k₀)
        k₁ := Sum.inl (Sum.inr Mwork.tm.k₁)
        Γ := preΓ Mpre.tm.Γ Mwork.tm.Γ βΓ
        Λ := PreΛ Mpre.tm.Λ Mwork.tm.Λ
        main := Sum.inl (Sum.inl Mpre.tm.main)
        σ := Mpre.tm.σ × Mwork.tm.σ × Option βΓ × Option (Mwork.tm.Γ Mwork.tm.k₀)
        initialState := (Mpre.tm.initialState, Mwork.tm.initialState, none, none)
        Γk₀Fin := Mpre.tm.Γk₀Fin
        m := preProg Mpre Mwork }
    inputAlphabet := Mpre.inputAlphabet
    outputAlphabet := Mwork.outputAlphabet }

/-- Explicit step-count transfer for `preCompAux Mpre Mwork`: if `Mwork` outputs `ans` from `f a`
in `tWork` steps, then `preCompAux Mpre Mwork` outputs `ans` from `a` within
`Mpre.time.eval |ea a| + 2 * Mpre.outputBoundPoly.eval |ea a| + 2 + tWork` steps. -/
noncomputable def preCompAux_outputsInTime {α β αΓ βΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} (Mpre : TM2ComputableInPolyTime ea eb f)
    (Mwork : TM2ComputableAux βΓ Bool) (a : α) {ans : Bool} {tWork : ℕ}
    (hWork : TM2OutputsInTime Mwork.tm ((eb (f a)).map Mwork.inputAlphabet.invFun)
      (some ((encodeBool ans).map Mwork.outputAlphabet.invFun)) tWork) :
    TM2OutputsInTime (preCompAux Mpre Mwork).tm
      ((ea a).map (preCompAux Mpre Mwork).inputAlphabet.invFun)
      (some ((encodeBool ans).map (preCompAux Mpre Mwork).outputAlphabet.invFun))
      (Mpre.time.eval (ea a).length + 2 * Mpre.outputBoundPoly.eval (ea a).length + 2 + tWork) := by
  let _ := Mpre.tm.kDecidableEq; let _ := Mwork.tm.kDecidableEq
  let _ := Mpre.tm.kFin; let _ := Mwork.tm.kFin
  let _ := Mpre.tm.ΛFin; let _ := Mwork.tm.ΛFin
  let _ := Mpre.tm.σFin; let _ := Mwork.tm.σFin
  let _ := Mpre.tm.Γk₀Fin; let _ := Mwork.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ Mwork.inputAlphabet
  let K' := PreK Mpre.tm.K Mwork.tm.K
  let Γ' := preΓ Mpre.tm.Γ Mwork.tm.Γ βΓ
  let Λ' := PreΛ Mpre.tm.Λ Mwork.tm.Λ
  let σ' := Mpre.tm.σ × Mwork.tm.σ × Option βΓ × Option (Mwork.tm.Γ Mwork.tm.k₀)
  let v₀ : σ' := (Mpre.tm.initialState, Mwork.tm.initialState, none, none)
  let injK₁ : Mpre.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : Mwork.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : Mpre.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : Mwork.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog := preProg Mpre Mwork
  let in₁ := (ea a).map Mpre.inputAlphabet.invFun
  let mid := eb (f a)
  let out₁ := mid.map Mpre.outputAlphabet.invFun
  let in₂ := mid.map Mwork.inputAlphabet.invFun
  let out₂ := (encodeBool ans).map Mwork.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (Mpre.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mkStk₂ : (∀ k, List (Mwork.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg Mpre.tm.Γ Mpre.tm.Λ Mpre.tm.σ := initList Mpre.tm in₁
  let halt₁ : TM2.Cfg Mpre.tm.Γ Mpre.tm.Λ Mpre.tm.σ := haltList Mpre.tm out₁
  let init₂ : TM2.Cfg Mwork.tm.Γ Mwork.tm.Λ Mwork.tm.σ := initList Mwork.tm in₂
  let halt₂ : TM2.Cfg Mwork.tm.Γ Mwork.tm.Λ Mwork.tm.σ := haltList Mwork.tm out₂
  have hev_final :
      ∃ s ≤ Mpre.time.eval (ea a).length + 2 * Mpre.outputBoundPoly.eval (ea a).length + 2 + tWork,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, Mwork.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (Mpre.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    have hout₁ := Mpre.outputsFun a
    have hp₁ : ∃ s ≤ Mpre.time.eval (ea a).length,
        (flip bind (TM2.step prog))^[s]
          (some (liftCfg injK₁ injΛ₁ (some (.inr false))
            (fun v ↦ (v, Mwork.tm.initialState, none, none)) mkStk₁ init₁)) =
          some (liftCfg injK₁ injΛ₁ (some (.inr false))
            (fun v ↦ (v, Mwork.tm.initialState, none, none)) mkStk₁ halt₁) :=
      ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr false))
        (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, Mwork.tm.initialState, none, none))
        (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
        (fun S k u ↦ by
          funext j; rcases j with ((k' | _) | ⟨⟩)
          · by_cases hk : k' = k
            · subst hk; simp [mkStk₁, injK₁]
            · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
                (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
          · rfl
          · rfl)
        (Mpre.tm.m : Mpre.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) Mpre.tm.Λ Mpre.tm.σ) prog
        (fun _ ↦ rfl) hout₁.steps (by exact hout₁.evals_in_steps)⟩
    have hcfg₁_end : liftCfg injK₁ injΛ₁ (some (.inr false))
        (fun v ↦ (v, Mwork.tm.initialState, none, none)) mkStk₁ halt₁ =
        ⟨some (.inr false), v₀,
          Function.update (Function.update emptyStk (injK₁ Mpre.tm.k₁) out₁) (.inr ()) []⟩ :=
      cfg_ext rfl rfl fun
        | .inl (.inl k) => by
          dsimp only [liftCfg, mkStk₁, halt₁, haltList, emptyStk]
          rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = (.inr () : K') ↦ nomatch h)]
          by_cases hk : k = Mpre.tm.k₁
          · subst hk; simp [injK₁]
          · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ Mpre.tm.k₁ ↦
              hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
        | .inl (.inr _) | .inr () => rfl
    rw [hcfg₁_end] at hp₁
    have hp_rev₁ := exists_iterate_transferStmt prog (injK₁ Mpre.tm.k₁) (.inr ())
      (fun h ↦ nomatch h) Mpre.outputAlphabet (fun s ↦ s.2.2.1)
      (fun o ↦ (Mpre.tm.initialState, Mwork.tm.initialState, o, none))
      v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (sampleOpt βΓ) sampleOpt_isSome rfl
      emptyStk (out₁ : List (Γ' (injK₁ Mpre.tm.k₁))) ([] : List (Γ' (.inr ())))
    have hout₁_map : out₁.reverse.map Mpre.outputAlphabet ++ [] = mid.reverse := by
      simp [out₁, mid, ← List.map_reverse]
    rw [hout₁_map] at hp_rev₁
    have hstk_mid :
        Function.update (Function.update emptyStk (injK₁ Mpre.tm.k₁) []) (.inr ()) mid.reverse =
        Function.update (Function.update emptyStk (.inr ()) mid.reverse)
          (injK₂ Mwork.tm.k₀) [] := by
      funext j; rcases j with ((k | k) | u)
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = (.inr () : K') ↦ nomatch h),
          Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₂ Mwork.tm.k₀ ↦ nomatch h),
          Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = (.inr () : K') ↦ nomatch h)]
        by_cases hk : k = Mpre.tm.k₁ <;> [subst hk; skip] <;> simp [emptyStk, injK₁, *]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = (.inr () : K') ↦ nomatch h),
          Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₁ Mpre.tm.k₁ ↦ nomatch h)]
        by_cases hk : k = Mwork.tm.k₀ <;> [subst hk; skip] <;> simp [emptyStk, injK₂, *]
      · cases u
        rw [Function.update_self,
          Function.update_of_ne (a := (Sum.inr () : K')) (a' := injK₂ Mwork.tm.k₀)
            (fun h ↦ nomatch h),
          Function.update_self]
    rw [hstk_mid] at hp_rev₁
    have hp_rev₂ := exists_iterate_transferStmt prog (.inr ()) (injK₂ Mwork.tm.k₀)
      (fun h ↦ nomatch h) Mwork.inputAlphabet.symm (fun s ↦ s.2.2.2)
      (fun o ↦ (Mpre.tm.initialState, Mwork.tm.initialState, none, o))
      v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ Mwork.tm.main))
      (sampleOpt (Mwork.tm.Γ Mwork.tm.k₀)) sampleOpt_isSome rfl emptyStk
      (mid.reverse : List (Γ' (.inr ()))) ([] : List (Γ' (injK₂ Mwork.tm.k₀)))
    have hmid_map : mid.reverse.reverse.map Mwork.inputAlphabet.symm ++ [] = in₂ := by
      simp [in₂]
    rw [hmid_map] at hp_rev₂
    have hcfg₂_start :
        (⟨some (injΛ₂ Mwork.tm.main), v₀,
          Function.update (Function.update emptyStk (.inr ()) []) (injK₂ Mwork.tm.k₀) in₂⟩ :
          TM2.Cfg Γ' Λ' σ') =
        liftCfg injK₂ injΛ₂ none
          (fun v ↦ (Mpre.tm.initialState, v, none, none)) mkStk₂ init₂ :=
      cfg_ext rfl rfl fun
        | .inl (.inl _) | .inr () => rfl
        | .inl (.inr k) => by
          dsimp only [liftCfg, mkStk₂, init₂, initList, emptyStk]
          by_cases hk : k = Mwork.tm.k₀
          · subst hk; simp [injK₂]
          · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ Mwork.tm.k₀ ↦
              hk (Sum.inr.inj (Sum.inl.inj h))),
              Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = (.inr () : K') ↦ nomatch h)]
            simp [hk]
    rw [hcfg₂_start] at hp_rev₂
    have hp₂ : ∃ s ≤ tWork,
        (flip bind (TM2.step prog))^[s]
          (some (liftCfg injK₂ injΛ₂ none
            (fun v ↦ (Mpre.tm.initialState, v, none, none)) mkStk₂ init₂)) =
          some (liftCfg injK₂ injΛ₂ none
            (fun v ↦ (Mpre.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
      ⟨hWork.steps, hWork.steps_le_m, iterate_liftStmt injK₂ injΛ₂ none
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2))
        (fun v ↦ (Mpre.tm.initialState, v, none, none))
        (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
        (fun S k u ↦ by
          funext j; rcases j with ((_ | k') | ⟨⟩)
          · rfl
          · by_cases hk : k' = k
            · subst hk; simp [mkStk₂, injK₂]
            · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
                (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mkStk₂, hk]
          · rfl)
        (Mwork.tm.m : Mwork.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) Mwork.tm.Λ Mwork.tm.σ)
        prog (fun _ ↦ rfl) hWork.steps (by exact hWork.evals_in_steps)⟩
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ Mpre.outputBoundPoly.eval (ea a).length := Mpre.length_output_le a
    have hout₁_len : out₁.length = mid.length := by simp [out₁]
    have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
    exact ⟨s, hs.trans (by omega), hev⟩
  exact @outputsInTimeOfExists K' _ _ (injK₁ Mpre.tm.k₀) (injK₂ Mwork.tm.k₁) Γ'
    Mpre.tm.Γk₀Fin Λ' _ (injΛ₁ Mpre.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ Mpre.tm.k₀)))
    (out₂ : List (Γ' (injK₂ Mwork.tm.k₁)))
    (Mpre.time.eval (ea a).length + 2 * Mpre.outputBoundPoly.eval (ea a).length + 2 + tWork)
    (liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, Mwork.tm.initialState, none, none)) mkStk₁ init₁)
    (liftCfg injK₂ injΛ₂ none
      (fun v ↦ (Mpre.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [liftCfg, mkStk₁, init₁, initList, injK₁], fun j hj ↦ by
      rcases j with ((k | _) | ⟨⟩)
      · simp [liftCfg, mkStk₁, init₁, initList, show k ≠ Mpre.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
      · rfl
      · rfl⟩
    ⟨rfl, rfl, by simp [liftCfg, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ by
      rcases j with ((_ | k) | ⟨⟩)
      · rfl
      · simp [liftCfg, mkStk₂, halt₂, haltList, show k ≠ Mwork.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
      · rfl⟩
    hev_final

end PreCompTM2

end Papers.arxiv_2104_06547

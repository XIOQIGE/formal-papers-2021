module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alba Cervera-Lierta, Mario Krenn, Alán
   Aspuru-Guzik, "Design of quantum optical experiments with logic artificial intelligence",
   arXiv:2109.13273, https://arxiv.org/abs/2109.13273, DOI:
   https://doi.org/10.22331/q-2022-10-13-836. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.TseitinCNF
public import Papers.arxiv_2109_13273.LogicEncoding

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The KLAUS Iterative SAT Edge-Deletion Algorithm

Formalizes Section 4 and Figure 4 (`main.tex:181-186, 201-210`) of Cervera-Lierta, Krenn, and
Aspuru-Guzik, *"Design of quantum optical experiments with logic artificial intelligence"*
(`arXiv:2109.13273`), directly over `Cslib.Logic.PL.CNF` and `Proposition.tseitinCNF`.

## Main definitions

* `satSearch`, `satDecide`: exact computable SAT decision procedure on `Cslib.Logic.PL.CNF W` for
  any `[DecidableEq W]` (branching over the finite deduplicated variable list `φ.vars.dedup`).
* `restrictCNF`: augments a CNF formula `φ` with unit clauses fixing deleted edges to `false` and
  indispensable edges to `true` while keeping undecided edges and auxiliary Tseitin variables free.
* `KlausState`, `klausStep`, `klausLoop`, `klausRun`: computable implementation of the KLAUS
  iterative edge-deletion loop (`main.tex:184, 205`).
* `klausGreedyEval`: single-assignment greedy deletion baseline (`main.tex:205`) for comparison.

## Main results

* `satDecide_eq_true_iff`: exactness of `satDecide` (`satDecide φ = true ↔ φ.Satisfiable`).
* `restrictCNF_preserves_three_cnf`: unit-clause restriction preserves the 3-CNF width bound.
* `klausRun_eq_none_iff`, `klausRun_sound`, `klausRun_indispensable_forced`,
  `klausRun_subset_minimal`: exactness, soundness, indispensability, and **inclusion-minimality**
  of KLAUS even for non-monotone formulas `φ`.
* `klausRun_prop_sound`, `klausRun_prop_subset_minimal`: specializations to Tseitin 3-CNFs
  `A.tseitinCNF`.
* `klausRun_unsat_certifies_no_bichromatic_graph`,
  `klausRun_unsat_certifies_no_monochromatic_graph`: UNSAT output of KLAUS certifies exact
  impossibility of complex-weighted quantum state generation (`main.tex:207, 209`).
* `klausRun_interference_caveat`: concrete `n = 4, d = 3` witness (`|00⟩(|00⟩ + |11⟩ + |22⟩)`)
  that IS representable by a `4`-edge graph, yet when KLAUS deletes `e_{01}^{00}` first it outputs
  an inclusion-minimal SAT model on which no complex edge weights can generate the state
  (`main.tex:207`).
-/

public section

open Cslib.Logic.PL
open TauCeti

namespace Papers.arxiv_2109_13273

/-! ### 1. Exact Computable SAT Decision Procedure on `Cslib.Logic.PL.CNF` -/

/-- Recursive exhaustive search over a finite variable list `vars`, extending a base assignment
`σ` on variables outside `vars`. -/
def satSearch {W : Type*} [DecidableEq W] (φ : CNF W) : List W → (W → Bool) → Bool
  | [], σ => φ.eval σ
  | v :: vs, σ =>
      satSearch φ vs (fun x ↦ if x = v then true else σ x) ||
      satSearch φ vs (fun x ↦ if x = v then false else σ x)

/-- Exact specification of `satSearch`: returns `true` iff `φ` has a satisfying assignment agreeing
with `σ` outside `vars`. -/
theorem satSearch_eq_true_iff {W : Type*} [DecidableEq W] (φ : CNF W) (vars : List W)
    (σ : W → Bool) :
    satSearch φ vars σ = true ↔
      ∃ τ : W → Bool, (∀ x, x ∉ vars → τ x = σ x) ∧ φ.eval τ = true := by
  induction vars generalizing σ with
  | nil =>
    simp only [satSearch, List.not_mem_nil, not_false_eq_true, forall_const]
    constructor
    · intro h; exact ⟨σ, fun _ ↦ rfl, h⟩
    · rintro ⟨τ, hagree, hτ⟩
      have heq : τ = σ := funext hagree
      rwa [← heq]
  | cons v vs ih =>
    simp only [satSearch, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨τ, hagree, hτ⟩ | ⟨τ, hagree, hτ⟩)
      · refine ⟨τ, fun x hx ↦ ?_, hτ⟩
        have hxv : x ≠ v := fun h ↦ hx (h ▸ List.mem_cons_self)
        have hxvs : x ∉ vs := fun h ↦ hx (List.mem_cons_of_mem _ h)
        simpa only [hxv, ↓reduceIte] using hagree x hxvs
      · refine ⟨τ, fun x hx ↦ ?_, hτ⟩
        have hxv : x ≠ v := fun h ↦ hx (h ▸ List.mem_cons_self)
        have hxvs : x ∉ vs := fun h ↦ hx (List.mem_cons_of_mem _ h)
        simpa only [hxv, ↓reduceIte] using hagree x hxvs
    · rintro ⟨τ, hagree, hτ⟩
      cases hv : τ v
      · right
        refine ⟨τ, fun x hxvs ↦ ?_, hτ⟩
        by_cases hxv : x = v
        · subst hxv; simpa only [↓reduceIte] using hv
        · simp only [hxv, ↓reduceIte]
          exact hagree x (by simp [hxv, hxvs])
      · left
        refine ⟨τ, fun x hxvs ↦ ?_, hτ⟩
        by_cases hxv : x = v
        · subst hxv; simpa only [↓reduceIte] using hv
        · simp only [hxv, ↓reduceIte]
          exact hagree x (by simp [hxv, hxvs])

/-- Exact computable SAT decision procedure for any `Cslib.Logic.PL.CNF W` (`[DecidableEq W]`),
even when the ambient variable type `W` (such as `E ⊕ Proposition E`) is infinite. -/
def satDecide {W : Type*} [DecidableEq W] (φ : CNF W) : Bool :=
  satSearch φ φ.vars.dedup (fun _ ↦ false)

/-- **Exactness of `satDecide`**: `satDecide φ = true ↔ φ.Satisfiable`. -/
theorem satDecide_eq_true_iff {W : Type*} [DecidableEq W] (φ : CNF W) :
    satDecide φ = true ↔ φ.Satisfiable := by
  rw [satDecide, satSearch_eq_true_iff, CNF.Satisfiable]
  constructor
  · rintro ⟨τ, _, hτ⟩; exact ⟨τ, hτ⟩
  · rintro ⟨τ, hτ⟩
    let τ' : W → Bool := fun x ↦ if x ∈ φ.vars.dedup then τ x else false
    refine ⟨τ', fun x hx ↦ by simp only [τ', hx, ↓reduceIte], ?_⟩
    have hcongr : ∀ x ∈ φ.vars, τ' x = τ x := fun x hx ↦ by
      simp only [τ', List.mem_dedup.2 hx, ↓reduceIte]
    rw [CNF.eval_congr hcongr]
    exact hτ

/-! ### 2. Unit-Clause Restriction and the KLAUS Algorithm (`main.tex:184, 205`) -/

/-- Restrict a CNF formula `φ : CNF W` on controlled edge variables `embed : E → W` by appending
unit clauses setting `deleted` edges to `false` and `kept` edges to `true`. -/
def restrictCNF {E W : Type*} (φ : CNF W) (embed : E → W) (deleted kept : List E) : CNF W :=
  φ ++ deleted.map (fun e ↦ [(embed e, false)]) ++ kept.map (fun e ↦ [(embed e, true)])

/-- Exact Boolean semantics of `restrictCNF`. -/
theorem eval_restrictCNF_eq_true_iff {E W : Type*} (φ : CNF W) (embed : E → W)
    (deleted kept : List E) (τ : W → Bool) :
    (restrictCNF φ embed deleted kept).eval τ = true ↔
      φ.eval τ = true ∧
      (∀ e ∈ deleted, τ (embed e) = false) ∧
      (∀ e ∈ kept, τ (embed e) = true) := by
  simp only [restrictCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
    Clause.eval_cons, Literal.eval_mk, Clause.eval_nil, Bool.or_false, beq_iff_eq, and_assoc]

/-- Adding unit clauses preserves the 3-CNF clause-length bound `≤ 3`. -/
theorem restrictCNF_preserves_three_cnf {E W : Type*} {φ : CNF W} (h3 : ∀ c ∈ φ, c.length ≤ 3)
    (embed : E → W) (deleted kept : List E) {c : Clause W}
    (hc : c ∈ restrictCNF φ embed deleted kept) : c.length ≤ 3 := by
  simp only [restrictCNF, List.mem_append, List.mem_map] at hc
  rcases hc with (hc | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
  · exact h3 c hc
  · simp
  · simp

/-- Classification state of the KLAUS edge-deletion loop: edges permanently deleted (`false`) and
edges certified indispensable (`true`). -/
@[ext]
structure KlausState (E : Type*) where
  /-- Edges permanently set to `false` (disposable). -/
  deleted : List E
  /-- Edges permanently set to `true` (indispensable). -/
  kept : List E

/-- Single iteration of the KLAUS algorithm (`main.tex:184, 205`): test whether `φ` remains
satisfiable when edge `e` is added to `deleted`; if so, delete `e`, otherwise mark `e`
indispensable. -/
def klausStep {E W : Type*} [DecidableEq W] (φ : CNF W) (embed : E → W)
    (st : KlausState E) (e : E) : KlausState E :=
  if satDecide (restrictCNF φ embed (e :: st.deleted) st.kept) then
    ⟨e :: st.deleted, st.kept⟩
  else
    ⟨st.deleted, e :: st.kept⟩

/-- Execute KLAUS sequentially over a list `order` of controlled edges from an initial state. -/
def klausLoop {E W : Type*} [DecidableEq W] (φ : CNF W) (embed : E → W)
    (order : List E) (st : KlausState E) : KlausState E :=
  order.foldl (klausStep φ embed) st

/-- Top-level KLAUS algorithm (`main.tex:184, 205`): returns `none` if `φ` is unsatisfiable, and
otherwise runs `klausLoop` over `order` and returns the characteristic function of the
indispensable edge set `final.kept`. -/
def klausRun {E W : Type*} [DecidableEq E] [DecidableEq W] (φ : CNF W) (embed : E → W)
    (order : List E) : Option (E → Bool) :=
  if satDecide φ then
    let final := klausLoop φ embed order ⟨[], []⟩
    some fun e ↦ decide (e ∈ final.kept)
  else
    none

/-! ### 3. Correctness, Indispensability, and Inclusion-Minimality (`main.tex:184, 205-209`) -/

/-- Inductive invariant of `klausStep` / `klausLoop`:
1. The current restricted CNF remains satisfiable;
2. Every model of `φ` turning off all `st.deleted` edges MUST turn on every `st.kept` edge. -/
private def KlausInv {E W : Type*} (φ : CNF W) (embed : E → W) (st : KlausState E) : Prop :=
  (restrictCNF φ embed st.deleted st.kept).Satisfiable ∧
    ∀ τ : W → Bool, φ.eval τ = true →
      (∀ d ∈ st.deleted, τ (embed d) = false) →
      ∀ k ∈ st.kept, τ (embed k) = true

private theorem klausInv_step {E W : Type*} [DecidableEq W] (φ : CNF W) (embed : E → W)
    {st : KlausState E} (hinv : KlausInv φ embed st) (e : E) :
    KlausInv φ embed (klausStep φ embed st e) := by
  obtain ⟨hsat, hmin⟩ := hinv
  unfold klausStep
  by_cases htest : satDecide (restrictCNF φ embed (e :: st.deleted) st.kept) = true
  · simp only [htest, ↓reduceIte]
    refine ⟨(satDecide_eq_true_iff _).1 htest, fun τ hτ hd k hk ↦ ?_⟩
    exact hmin τ hτ (fun d hd' ↦ hd d (List.mem_cons_of_mem _ hd')) k hk
  · simp only [htest]
    have hunsat : ¬ (restrictCNF φ embed (e :: st.deleted) st.kept).Satisfiable := fun h ↦
      htest ((satDecide_eq_true_iff _).2 h)
    have hforce : ∀ τ : W → Bool, φ.eval τ = true →
        (∀ d ∈ st.deleted, τ (embed d) = false) → τ (embed e) = true := by
      intro τ hτ hd
      by_contra hne
      have hfalse : τ (embed e) = false := Bool.eq_false_iff.2 hne
      apply hunsat
      refine ⟨τ, (eval_restrictCNF_eq_true_iff _ _ _ _ _).2 ⟨hτ, ?_, hmin τ hτ hd⟩⟩
      intro d hd'
      rcases List.mem_cons.1 hd' with rfl | hd''
      · exact hfalse
      · exact hd d hd''
    refine ⟨?_, fun τ hτ hd k hk ↦ ?_⟩
    · obtain ⟨τ₀, hτ₀⟩ := hsat
      rw [eval_restrictCNF_eq_true_iff] at hτ₀
      refine ⟨τ₀, (eval_restrictCNF_eq_true_iff _ _ _ _ _).2 ⟨hτ₀.1, hτ₀.2.1, ?_⟩⟩
      intro k hk
      rcases List.mem_cons.1 hk with rfl | hk'
      · exact hforce τ₀ hτ₀.1 hτ₀.2.1
      · exact hτ₀.2.2 k hk'
    · rcases List.mem_cons.1 hk with rfl | hk'
      · exact hforce τ hτ hd
      · exact hmin τ hτ hd k hk'

private theorem klausInv_loop {E W : Type*} [DecidableEq W] (φ : CNF W) (embed : E → W)
    (order : List E) {st : KlausState E} (hinv : KlausInv φ embed st) :
    KlausInv φ embed (klausLoop φ embed order st) := by
  unfold klausLoop
  induction order generalizing st with
  | nil => exact hinv
  | cons e es ih => exact ih (klausInv_step φ embed hinv e)

private theorem mem_deleted_or_kept_klausLoop {E W : Type*} [DecidableEq W] (φ : CNF W)
    (embed : E → W) (order : List E) (st : KlausState E) (e : E) :
    (e ∈ st.deleted ∨ e ∈ st.kept ∨ e ∈ order) →
      e ∈ (klausLoop φ embed order st).deleted ∨ e ∈ (klausLoop φ embed order st).kept := by
  unfold klausLoop
  induction order generalizing st with
  | nil =>
    rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h List.not_mem_nil
  | cons a as ih =>
    intro h
    apply ih
    have hstep : ∀ x, (x ∈ st.deleted → x ∈ (klausStep φ embed st a).deleted) ∧
        (x ∈ st.kept → x ∈ (klausStep φ embed st a).kept) := fun x ↦ by
      unfold klausStep
      split_ifs <;> exact ⟨fun hx ↦ by simp [hx], fun hx ↦ by simp [hx]⟩
    have ha : a ∈ (klausStep φ embed st a).deleted ∨ a ∈ (klausStep φ embed st a).kept := by
      unfold klausStep; split_ifs <;> simp
    rcases h with hd | hk | ho
    · exact Or.inl ((hstep e).1 hd)
    · exact Or.inr (Or.inl ((hstep e).2 hk))
    · rcases List.mem_cons.1 ho with rfl | ho'
      · rcases ha with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ho')

/-- **Exact UNSAT detection (`main.tex:184, 207, 209`)**: `klausRun` returns `none` iff `φ` is
unsatisfiable. -/
theorem klausRun_eq_none_iff {E W : Type*} [DecidableEq E] [DecidableEq W]
    (φ : CNF W) (embed : E → W) (order : List E) :
    klausRun φ embed order = none ↔ ¬ φ.Satisfiable := by
  unfold klausRun
  rw [← satDecide_eq_true_iff]
  cases satDecide φ <;> simp

/-- **Soundness of KLAUS (`main.tex:184, 205`)**: whenever `klausRun φ embed order` returns
`some σ*` over an exhaustive edge list `order`, there exists a satisfying assignment `τ` of `φ`
matching `σ*` on every controlled edge `e : E`. -/
theorem klausRun_sound {E W : Type*} [DecidableEq E] [DecidableEq W]
    {φ : CNF W} {embed : E → W} {order : List E} {σ : E → Bool}
    (hcover : ∀ e : E, e ∈ order)
    (hrun : klausRun φ embed order = some σ) :
    ∃ τ : W → Bool, φ.eval τ = true ∧ ∀ e : E, τ (embed e) = σ e := by
  unfold klausRun at hrun
  by_cases hsat : satDecide φ = true
  · simp only [hsat, ↓reduceIte, Option.some.injEq] at hrun
    have hinv0 : KlausInv φ embed ⟨[], []⟩ := by
      refine ⟨?_, fun _ _ _ _ hk ↦ absurd hk List.not_mem_nil⟩
      obtain ⟨τ, hτ⟩ := (satDecide_eq_true_iff φ).1 hsat
      exact ⟨τ, (eval_restrictCNF_eq_true_iff _ _ _ _ _).2 ⟨hτ, by simp, by simp⟩⟩
    have hinvF := klausInv_loop φ embed order hinv0
    obtain ⟨τ, hτ⟩ := hinvF.1
    rw [eval_restrictCNF_eq_true_iff] at hτ
    refine ⟨τ, hτ.1, fun e ↦ ?_⟩
    rw [← hrun]
    rcases mem_deleted_or_kept_klausLoop φ embed order ⟨[], []⟩ e (Or.inr (Or.inr (hcover e))) with
      hdel | hkept
    · have hnotkept : e ∉ (klausLoop φ embed order ⟨[], []⟩).kept := fun hk ↦ by
        have h1 := hτ.2.1 e hdel
        have h2 := hτ.2.2 e hk
        rw [h1] at h2
        exact Bool.noConfusion h2
      simp [hτ.2.1 e hdel, hnotkept]
    · simp [hτ.2.2 e hkept, hkept]
  · simp [hsat] at hrun

/-- **Inclusion-minimality of KLAUS (`main.tex:184, 205`)**: even for non-monotone formulas `φ`
(such as `klausCNF target`), the active edge set returned by `klausRun` is **inclusion-minimal**
among all controlled edge restrictions of models of `φ`: no satisfying assignment of `φ` can turn
on a strict subset of the active edges of `σ*`. -/
theorem klausRun_subset_minimal {E W : Type*} [DecidableEq E] [DecidableEq W]
    {φ : CNF W} {embed : E → W} {order : List E} {σ : E → Bool}
    (hcover : ∀ e : E, e ∈ order)
    (hrun : klausRun φ embed order = some σ)
    {τ : W → Bool} (hτ : φ.eval τ = true)
    (hsub : ∀ e : E, τ (embed e) = true → σ e = true) :
    ∀ e : E, τ (embed e) = σ e := by
  unfold klausRun at hrun
  by_cases hsat : satDecide φ = true
  · simp only [hsat, ↓reduceIte, Option.some.injEq] at hrun
    have hinv0 : KlausInv φ embed ⟨[], []⟩ := by
      refine ⟨?_, fun _ _ _ _ hk ↦ absurd hk List.not_mem_nil⟩
      obtain ⟨τ₀, hτ₀⟩ := (satDecide_eq_true_iff φ).1 hsat
      exact ⟨τ₀, (eval_restrictCNF_eq_true_iff _ _ _ _ _).2 ⟨hτ₀, by simp, by simp⟩⟩
    have hinvF := klausInv_loop φ embed order hinv0
    obtain ⟨τ₀, hτ₀⟩ := hinvF.1
    rw [eval_restrictCNF_eq_true_iff] at hτ₀
    have hτ_del : ∀ d ∈ (klausLoop φ embed order ⟨[], []⟩).deleted, τ (embed d) = false := by
      intro d hd
      rw [Bool.eq_false_iff]
      intro htrue
      have hσd : σ d = true := hsub d htrue
      rw [← hrun, decide_eq_true_eq] at hσd
      have h1 := hτ₀.2.1 d hd
      have h2 := hτ₀.2.2 d hσd
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hτ_kept := hinvF.2 τ hτ hτ_del
    intro e
    rw [← hrun]
    rcases mem_deleted_or_kept_klausLoop φ embed order ⟨[], []⟩ e (Or.inr (Or.inr (hcover e))) with
      hdel | hkept
    · have hnotkept : e ∉ (klausLoop φ embed order ⟨[], []⟩).kept := fun hk ↦ by
        have h1 := hτ₀.2.1 e hdel
        have h2 := hτ₀.2.2 e hk
        rw [h1] at h2
        exact Bool.noConfusion h2
      simp [hτ_del e hdel, hnotkept]
    · simp [hτ_kept e hkept, hkept]
  · simp [hsat] at hrun

/-- Specialization of `klausRun_sound` to the Tseitin 3-CNF `A.tseitinCNF`: any output `some σ`
of `klausRun A.tseitinCNF Sum.inl order` satisfies `A.eval σ = true`. -/
theorem klausRun_prop_sound {E : Type*} [DecidableEq E]
    {A : Proposition E} {order : List E} {σ : E → Bool}
    (hcover : ∀ e : E, e ∈ order)
    (hrun : klausRun A.tseitinCNF Sum.inl order = some σ) :
    A.eval σ = true := by
  obtain ⟨τ, hτ, hagree⟩ := klausRun_sound hcover hrun
  have hA := ((Proposition.eval_tseitinCNF_eq_true_iff τ A).1 hτ).1
  have hfun : τ ∘ Sum.inl = σ := funext hagree
  rwa [hfun] at hA

/-- Specialization of `klausRun_subset_minimal` to `A.tseitinCNF`: `klausRun` returns an
inclusion-minimal satisfying edge assignment of `A`. -/
theorem klausRun_prop_subset_minimal {E : Type*} [DecidableEq E]
    {A : Proposition E} {order : List E} {σ : E → Bool}
    (hcover : ∀ e : E, e ∈ order)
    (hrun : klausRun A.tseitinCNF Sum.inl order = some σ)
    {τ : E → Bool} (hτ : A.eval τ = true)
    (hsub : ∀ e : E, τ e = true → σ e = true) :
    τ = σ := by
  have hext : A.tseitinCNF.eval (Proposition.tseitinExtend τ) = true :=
    (Proposition.eval_tseitinCNF_tseitinExtend τ A).trans hτ
  funext e
  exact klausRun_subset_minimal hcover hrun hext hsub e

/-- **Bi-chromatic UNSAT certification (`main.tex:207, 209`)**: if KLAUS returns `none` on
`klausCNF target`, then no bi-chromatic complex-weighted graph can generate `ψ`. -/
theorem klausRun_unsat_certifies_no_bichromatic_graph {n d : ℕ}
    {ψ : VertexColoring n d → ℂ} {target : Finset (VertexColoring n d)}
    (htarget : ∀ c, c ∈ target ↔ ψ c ≠ 0)
    (order : List (BichromaticEdge n d))
    (hnone : klausRun (klausCNF target) Sum.inl order = none) :
    ∀ w : BichromaticWeight n d, ¬ GeneratesState w ψ :=
  not_generatesState_of_klausCNF_unsat htarget ((klausRun_eq_none_iff _ _ _).1 hnone)

/-- **Monochromatic UNSAT certification (`main.tex:192, 209`)**: if KLAUS returns `none` on
`monoKlausCNF target`, then no monochromatic complex-weighted graph can generate `ψ`. -/
theorem klausRun_unsat_certifies_no_monochromatic_graph {n d : ℕ}
    {ψ : VertexColoring n d → ℂ} {target : Finset (VertexColoring n d)}
    (htarget : ∀ c, c ∈ target ↔ ψ c ≠ 0)
    (order : List (MonochromaticEdge n d))
    (hnone : klausRun (monoKlausCNF target) Sum.inl order = none) :
    ∀ w : MonochromaticWeight n d, ¬ MonoGeneratesState w ψ :=
  not_monoGeneratesState_of_monoKlausCNF_unsat htarget ((klausRun_eq_none_iff _ _ _).1 hnone)

/-! ### 4. Interference Caveat: Deleting a Weight-Indispensable Edge (`main.tex:207`) -/

/-- Helper: any two homogeneous linear equations in three complex unknowns have a nontrivial
solution. -/
private theorem exists_nontrivial_orth_two (v₁ v₂ v₃ p₁ p₂ p₃ : ℂ) :
    ∃ x₁ x₂ x₃ : ℂ, (x₁ ≠ 0 ∨ x₂ ≠ 0 ∨ x₃ ≠ 0) ∧
      x₁ * v₁ + x₂ * v₂ + x₃ * v₃ = 0 ∧ x₁ * p₁ + x₂ * p₂ + x₃ * p₃ = 0 := by
  let d₁ : ℂ := v₂ * p₃ - v₃ * p₂
  let d₂ : ℂ := v₃ * p₁ - v₁ * p₃
  let d₃ : ℂ := v₁ * p₂ - v₂ * p₁
  by_cases hd : d₁ ≠ 0 ∨ d₂ ≠ 0 ∨ d₃ ≠ 0
  · exact ⟨d₁, d₂, d₃, hd, by dsimp [d₁, d₂, d₃]; ring, by dsimp [d₁, d₂, d₃]; ring⟩
  · push Not at hd
    obtain ⟨_, hd2, hd3⟩ := hd
    by_cases hv : v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hv
      by_cases hp1 : p₁ = 0
      · exact ⟨1, 0, 0, Or.inl one_ne_zero, by ring, by simp [hp1]⟩
      · exact ⟨-p₂, p₁, 0, Or.inr (Or.inl hp1), by ring, by ring⟩
    · by_cases hv1 : v₁ ≠ 0
      · refine ⟨-v₂, v₁, 0, Or.inr (Or.inl hv1), by ring, ?_⟩
        calc -v₂ * p₁ + v₁ * p₂ + 0 * p₃ = v₁ * p₂ - v₂ * p₁ := by ring
          _ = 0 := hd3
      · push Not at hv1
        by_cases hv2 : v₂ ≠ 0
        · refine ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hv1], ?_⟩
          have hp1 : p₁ = 0 := by
            have h : v₂ * p₁ = 0 := by
              have := sub_eq_zero.1 hd3; rw [hv1, zero_mul] at this; exact this.symm
            exact (mul_eq_zero.1 h).resolve_left hv2
          simp [hp1]
        · push Not at hv2
          have hv3 : v₃ ≠ 0 := fun h3 ↦ hv ⟨hv1, hv2, h3⟩
          refine ⟨1, 0, 0, Or.inl one_ne_zero, by simp [hv1], ?_⟩
          have hp1 : p₁ = 0 := by
            have h : v₃ * p₁ = 0 := by
              have := sub_eq_zero.1 hd2; rw [hv1, zero_mul] at this; exact this
            exact (mul_eq_zero.1 h).resolve_left hv3
          simp [hp1]

/-- **Interference caveat of KLAUS (`main.tex:207`)**: on `n = 4, d = 3`, the state
`ψ = |00⟩(|00⟩ + |11⟩ + |22⟩)` IS representable by a `4`-edge bi-chromatic graph; yet for any
exhaustive edge ordering beginning with `e₀₁^{00}`, `klausRun` deletes `e₀₁^{00}` at step 1 and
returns an inclusion-minimal SAT solution `σ*` on which NO complex edge weights can generate `ψ`
(because without `e₀₁^{00}` the `(2, 3)` slice has rank `≤ 2 < 3`). -/
theorem klausRun_interference_caveat :
    ∃ (ψ : VertexColoring 4 3 → ℂ) (target : Finset (VertexColoring 4 3))
      (e01 : BichromaticEdge 4 3),
      (∀ c, c ∈ target ↔ ψ c ≠ 0) ∧
      (∃ w : BichromaticWeight 4 3, GeneratesState w ψ) ∧
      ∀ (rest : List (BichromaticEdge 4 3)),
        (∀ e : BichromaticEdge 4 3, e ∈ e01 :: rest) →
        ∃ σ : BichromaticEdge 4 3 → Bool,
          klausRun (klausCNF target) Sum.inl (e01 :: rest) = some σ ∧
          (klausProp target).eval σ = true ∧
          σ e01 = false ∧
          ∀ w : BichromaticWeight 4 3,
            (∀ e, σ e = false → w e = 0) → ¬ GeneratesState w ψ := by
  let ψ : VertexColoring 4 3 → ℂ := fun c ↦ if c 0 = 0 ∧ c 1 = 0 ∧ c 2 = c 3 then 1 else 0
  let target : Finset (VertexColoring 4 3) :=
    Finset.univ.filter fun c ↦ c 0 = 0 ∧ c 1 = 0 ∧ c 2 = c 3
  let e01 : BichromaticEdge 4 3 := ⟨0, 1, by decide, 0, 0⟩
  -- Enumerate the 3 perfect matchings on `Fin 4`.
  let pm0 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![1, 0, 3, 2])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  let pm1 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![2, 3, 0, 1])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  let pm2 : PerfectMatching (Fin 4) :=
    PerfectMatching.ofInvolutive (f := ![3, 2, 1, 0])
      (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> decide)
  have hpm0 : ∀ i : Fin 4, pm0.val i = ![1, 0, 3, 2] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have hpm1 : ∀ i : Fin 4, pm1.val i = ![2, 3, 0, 1] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have hpm2 : ∀ i : Fin 4, pm2.val i = ![3, 2, 1, 0] i :=
    fun i ↦ PerfectMatching.ofInvolutive_apply _ _ i
  have h01 : pm0 ≠ pm1 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm0, hpm1] at this
  have h02 : pm0 ≠ pm2 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm0, hpm2] at this
  have h12 : pm1 ≠ pm2 := by
    intro h; have := congrArg (fun P : PerfectMatching (Fin 4) ↦ P.val 0) h
    simp [hpm1, hpm2] at this
  have hAllPM : (Finset.univ : Finset (PerfectMatching (Fin 4))) = {pm0, pm1, pm2} := by
    have hc3 : ({pm0, pm1, pm2} : Finset (PerfectMatching (Fin 4))).card = 3 := by
      simp [Finset.card_insert_of_notMem, h01, h02, h12]
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ, card_perfectMatching_four, hc3])).symm
  have hcw (w : BichromaticWeight 4 3) (c : VertexColoring 4 3) :
      coloringWeight w c =
        w ⟨0, 1, by decide, c 0, c 1⟩ * w ⟨2, 3, by decide, c 2, c 3⟩ +
        w ⟨0, 2, by decide, c 0, c 2⟩ * w ⟨1, 3, by decide, c 1, c 3⟩ +
        w ⟨0, 3, by decide, c 0, c 3⟩ * w ⟨1, 2, by decide, c 1, c 2⟩ := by
    rw [coloringWeight_eq_sum, hAllPM, Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    have he0 : bichromaticMatchingEdges pm0 c =
        {⟨0, 1, by decide, c 0, c 1⟩, ⟨2, 3, by decide, c 2, c 3⟩} := by
      ext ⟨i, j, hij, a, b⟩
      rw [mem_bichromaticMatchingEdges_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, BichromaticEdge.mk.injEq, hpm0]
      fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
    have he1 : bichromaticMatchingEdges pm1 c =
        {⟨0, 2, by decide, c 0, c 2⟩, ⟨1, 3, by decide, c 1, c 3⟩} := by
      ext ⟨i, j, hij, a, b⟩
      rw [mem_bichromaticMatchingEdges_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, BichromaticEdge.mk.injEq, hpm1]
      fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
    have he2 : bichromaticMatchingEdges pm2 c =
        {⟨0, 3, by decide, c 0, c 3⟩, ⟨1, 2, by decide, c 1, c 2⟩} := by
      ext ⟨i, j, hij, a, b⟩
      rw [mem_bichromaticMatchingEdges_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, BichromaticEdge.mk.injEq, hpm2]
      fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
    have hne0 : (⟨0, 1, by decide, c 0, c 1⟩ : BichromaticEdge 4 3) ≠
        ⟨2, 3, by decide, c 2, c 3⟩ := by
      intro h; have h0 := congrArg BichromaticEdge.src h; dsimp at h0; exact absurd h0 (by decide)
    have hne1 : (⟨0, 2, by decide, c 0, c 2⟩ : BichromaticEdge 4 3) ≠
        ⟨1, 3, by decide, c 1, c 3⟩ := by
      intro h; have h0 := congrArg BichromaticEdge.src h; dsimp at h0; exact absurd h0 (by decide)
    have hne2 : (⟨0, 3, by decide, c 0, c 3⟩ : BichromaticEdge 4 3) ≠
        ⟨1, 2, by decide, c 1, c 2⟩ := by
      intro h; have h0 := congrArg BichromaticEdge.src h; dsimp at h0; exact absurd h0 (by decide)
    rw [matchingWeight_eq_prod, he0, Finset.prod_pair hne0, matchingWeight_eq_prod, he1,
      Finset.prod_pair hne1, matchingWeight_eq_prod, he2, Finset.prod_pair hne2, add_assoc]
  have htarget : ∀ c, c ∈ target ↔ ψ c ≠ 0 := by
    intro c
    simp only [target, Finset.mem_filter, Finset.mem_univ, true_and, ψ]
    by_cases h : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = c 3 <;> simp [h]
  -- 1. Constructive 4-edge witness showing `ψ` IS representable.
  have hrep : ∃ w : BichromaticWeight 4 3, GeneratesState w ψ := by
    let w : BichromaticWeight 4 3 := fun e ↦
      if (e.src = 0 ∧ e.dst = 1 ∧ e.srcColor = 0 ∧ e.dstColor = 0) ∨
         (e.src = 2 ∧ e.dst = 3 ∧ e.srcColor = e.dstColor) then 1 else 0
    refine ⟨w, (generatesState_iff w ψ).2 fun c ↦ ?_⟩
    rw [hcw w c]
    have h1 : w ⟨0, 2, by decide, c 0, c 2⟩ = 0 := by simp [w]
    have h2 : w ⟨0, 3, by decide, c 0, c 3⟩ = 0 := by simp [w]
    rw [h1, h2, zero_mul, zero_mul, add_zero, add_zero]
    by_cases hc : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = c 3
    · simp [w, ψ, hc]
    · simp only [ψ, hc, ↓reduceIte]
      by_cases h01c : c 0 = 0 ∧ c 1 = 0
      · have h23 : c 2 ≠ c 3 := fun h ↦ hc ⟨h01c.1, h01c.2, h⟩
        simp [w, h23]
      · simp [w, h01c]
  -- 2. SAT witness with `e01` OFF: turn on all edges between `{0, 1}` (color `0`) and `{2, 3}`.
  let σ0 : BichromaticEdge 4 3 → Bool := fun e ↦
    decide (((e.src = 0 ∨ e.src = 1) ∧ (e.dst = 2 ∨ e.dst = 3)) ∧ e.srcColor = 0)
  have hσ0_sat : (klausProp target).eval σ0 = true := by
    have hpm0_f (c : VertexColoring 4 3) : (pmProp pm0 c).eval σ0 = false := by
      rw [Bool.eq_false_iff, ne_eq, eval_pmProp_eq_true_iff]
      intro h
      have := h ⟨0, 1, by decide, c 0, c 1⟩
        ((mem_bichromaticMatchingEdges_iff pm0 c _).2 ⟨by simp [hpm0], rfl, rfl⟩)
      simp [σ0] at this
    have hpm1_t (c : VertexColoring 4 3) : (pmProp pm1 c).eval σ0 = true ↔ c 0 = 0 ∧ c 1 = 0 := by
      rw [eval_pmProp_eq_true_iff]
      constructor
      · intro h
        have ha := h ⟨0, 2, by decide, c 0, c 2⟩
          ((mem_bichromaticMatchingEdges_iff pm1 c _).2 ⟨by simp [hpm1], rfl, rfl⟩)
        have hb := h ⟨1, 3, by decide, c 1, c 3⟩
          ((mem_bichromaticMatchingEdges_iff pm1 c _).2 ⟨by simp [hpm1], rfl, rfl⟩)
        simp only [σ0, decide_eq_true_eq] at ha hb
        exact ⟨ha.2, hb.2⟩
      · rintro ⟨hc0, hc1⟩ ⟨i, j, hij, a, b⟩ he
        rw [mem_bichromaticMatchingEdges_iff] at he
        rcases he with ⟨h1, h2, _⟩
        dsimp only at h1 h2
        rw [hpm1] at h1
        have heq : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) := by
          fin_cases i <;> fin_cases j <;> simp at h1 hij ⊢
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [σ0, h2, hc0]
        · simp [σ0, h2, hc1]
    have hpm2_t (c : VertexColoring 4 3) : (pmProp pm2 c).eval σ0 = true ↔ c 0 = 0 ∧ c 1 = 0 := by
      rw [eval_pmProp_eq_true_iff]
      constructor
      · intro h
        have ha := h ⟨0, 3, by decide, c 0, c 3⟩
          ((mem_bichromaticMatchingEdges_iff pm2 c _).2 ⟨by simp [hpm2], rfl, rfl⟩)
        have hb := h ⟨1, 2, by decide, c 1, c 2⟩
          ((mem_bichromaticMatchingEdges_iff pm2 c _).2 ⟨by simp [hpm2], rfl, rfl⟩)
        simp only [σ0, decide_eq_true_eq] at ha hb
        exact ⟨ha.2, hb.2⟩
      · rintro ⟨hc0, hc1⟩ ⟨i, j, hij, a, b⟩ he
        rw [mem_bichromaticMatchingEdges_iff] at he
        rcases he with ⟨h1, h2, _⟩
        dsimp only at h1 h2
        rw [hpm2] at h1
        have heq : (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) := by
          fin_cases i <;> fin_cases j <;> simp at h1 hij ⊢
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [σ0, h2, hc0]
        · simp [σ0, h2, hc1]
    rw [eval_klausProp_eq_true_iff]
    refine ⟨fun c hc ↦ ?_, fun o _ ↦ ?_⟩
    · have h01c := (Finset.mem_filter.1 hc).2
      exact ⟨pm1, (hpm1_t c).2 ⟨h01c.1, h01c.2.1⟩⟩
    · by_cases h01c : o 0 = 0 ∧ o 1 = 0
      · have hfilt : (Finset.univ.filter fun P : PerfectMatching (Fin 4) ↦
            (pmProp P o).eval σ0 = true) = {pm1, pm2} := by
          ext P
          have hmem : P ∈ ({pm0, pm1, pm2} : Finset (PerfectMatching (Fin 4))) := by
            rw [← hAllPM]; exact Finset.mem_univ P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl
          · simp [hpm0_f, h01, h02]
          · simp [(hpm1_t o).2 h01c]
          · simp [(hpm2_t o).2 h01c]
        rw [hfilt, Finset.card_pair h12]; omega
      · have hfilt : (Finset.univ.filter fun P : PerfectMatching (Fin 4) ↦
            (pmProp P o).eval σ0 = true) = ∅ := by
          ext P
          have hmem : P ∈ ({pm0, pm1, pm2} : Finset (PerfectMatching (Fin 4))) := by
            rw [← hAllPM]; exact Finset.mem_univ P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl
          · simp [hpm0_f]
          · rw [hpm1_t]; exact h01c
          · rw [hpm2_t]; exact h01c
        rw [hfilt, Finset.card_empty]; omega
  refine ⟨ψ, target, e01, htarget, hrep, fun rest hcover ↦ ?_⟩
  have hsat_cnf : (klausCNF target).Satisfiable :=
    (satisfiable_klausCNF_iff target).2 ⟨σ0, hσ0_sat⟩
  have hsat_dec : satDecide (klausCNF target) = true := (satDecide_eq_true_iff _).2 hsat_cnf
  have hsat_del01 : (restrictCNF (klausCNF target) Sum.inl [e01] []).Satisfiable := by
    refine ⟨Proposition.tseitinExtend σ0, (eval_restrictCNF_eq_true_iff _ _ _ _ _).2 ?_⟩
    rw [klausCNF_eq_tseitinCNF]
    refine ⟨(Proposition.eval_tseitinCNF_tseitinExtend σ0 _).trans hσ0_sat, ?_, by simp⟩
    intro e he
    rw [List.mem_singleton.1 he]
    simp [Proposition.tseitinExtend, σ0, e01]
  have hstep0 : klausStep (klausCNF target) Sum.inl ⟨[], []⟩ e01 = ⟨[e01], []⟩ := by
    unfold klausStep
    simp [(satDecide_eq_true_iff _).2 hsat_del01]
  -- Extract the output `σ` of `klausRun`.
  let final := klausLoop (klausCNF target) Sum.inl (e01 :: rest) ⟨[], []⟩
  let σ : BichromaticEdge 4 3 → Bool := fun e ↦ decide (e ∈ final.kept)
  have hrun : klausRun (klausCNF target) Sum.inl (e01 :: rest) = some σ := by
    unfold klausRun
    simp [hsat_dec, final, σ]
  have hdel_mono : ∀ (es : List (BichromaticEdge 4 3)) (st : KlausState (BichromaticEdge 4 3)),
      e01 ∈ st.deleted → e01 ∈ (klausLoop (klausCNF target) Sum.inl es st).deleted := by
    intro es
    induction es with
    | nil => intro st h; exact h
    | cons a as ih =>
      intro st h
      apply ih
      unfold klausStep
      split_ifs <;> simp [h]
  have he01_del : e01 ∈ final.deleted := by
    change e01 ∈ (klausLoop (klausCNF target) Sum.inl rest
      (klausStep (klausCNF target) Sum.inl ⟨[], []⟩ e01)).deleted
    rw [hstep0]
    exact hdel_mono rest ⟨[e01], []⟩ List.mem_cons_self
  have hσ_e01 : σ e01 = false := by
    have hinv0 : KlausInv (klausCNF target) Sum.inl ⟨[], []⟩ := by
      refine ⟨⟨Proposition.tseitinExtend σ0, (eval_restrictCNF_eq_true_iff _ _ _ _ _).2 ?_⟩,
        fun _ _ _ _ hk ↦ absurd hk List.not_mem_nil⟩
      rw [klausCNF_eq_tseitinCNF]
      exact ⟨(Proposition.eval_tseitinCNF_tseitinExtend σ0 _).trans hσ0_sat, by simp, by simp⟩
    obtain ⟨τ₀, hτ₀⟩ := (klausInv_loop _ _ (e01 :: rest) hinv0).1
    rw [eval_restrictCNF_eq_true_iff] at hτ₀
    have hnotkept : e01 ∉ final.kept := fun hk ↦ by
      have h1 := hτ₀.2.1 e01 he01_del
      have h2 := hτ₀.2.2 e01 hk
      rw [h1] at h2
      exact Bool.noConfusion h2
    simp [σ, hnotkept]
  have hrun' : klausRun (klausProp target).tseitinCNF Sum.inl (e01 :: rest) = some σ := by
    rwa [← klausCNF_eq_tseitinCNF]
  refine ⟨σ, hrun, klausRun_prop_sound hcover hrun', hσ_e01, fun w hsupp hgen ↦ ?_⟩
  -- Without `e01`, `coloringWeight w ![0, 0, j, k]` is a rank-2 matrix equal to `I₃`!
  rw [generatesState_iff] at hgen
  have hw01 : w e01 = 0 := hsupp e01 hσ_e01
  let u : Fin 3 → ℂ := fun j ↦ w ⟨0, 2, by decide, 0, j⟩
  let v : Fin 3 → ℂ := fun k ↦ w ⟨1, 3, by decide, 0, k⟩
  let q : Fin 3 → ℂ := fun j ↦ w ⟨1, 2, by decide, 0, j⟩
  let p : Fin 3 → ℂ := fun k ↦ w ⟨0, 3, by decide, 0, k⟩
  have hrank2 (j k : Fin 3) : (if j = k then (1 : ℂ) else 0) = u j * v k + q j * p k := by
    have h := hgen ![0, 0, j, k]
    rw [hcw w ![0, 0, j, k]] at h
    have heq01 : (⟨0, 1, by decide, (![0, 0, j, k] : VertexColoring 4 3) 0,
        (![0, 0, j, k] : VertexColoring 4 3) 1⟩ : BichromaticEdge 4 3) = e01 := rfl
    rw [heq01, hw01, zero_mul, zero_add] at h
    have hψ : ψ ![0, 0, j, k] = if j = k then 1 else 0 := by
      by_cases hjk : j = k <;> simp [ψ, hjk]
    rw [hψ] at h
    calc (if j = k then (1 : ℂ) else 0)
        = w ⟨0, 2, by decide, 0, j⟩ * w ⟨1, 3, by decide, 0, k⟩ +
          w ⟨0, 3, by decide, 0, k⟩ * w ⟨1, 2, by decide, 0, j⟩ := h.symm
      _ = u j * v k + q j * p k := by dsimp [u, v, q, p]; ring
  obtain ⟨x₀, x₁, x₂, hxnz, hxv, hxp⟩ :=
    exists_nontrivial_orth_two (v 0) (v 1) (v 2) (p 0) (p 1) (p 2)
  have hzero (j : Fin 3) :
      x₀ * (if j = 0 then (1 : ℂ) else 0) +
      x₁ * (if j = 1 then (1 : ℂ) else 0) +
      x₂ * (if j = 2 then (1 : ℂ) else 0) = 0 := by
    rw [hrank2 j 0, hrank2 j 1, hrank2 j 2]
    calc x₀ * (u j * v 0 + q j * p 0) + x₁ * (u j * v 1 + q j * p 1) +
          x₂ * (u j * v 2 + q j * p 2)
        = u j * (x₀ * v 0 + x₁ * v 1 + x₂ * v 2) +
          q j * (x₀ * p 0 + x₁ * p 1 + x₂ * p 2) := by ring
      _ = 0 := by rw [hxv, hxp]; ring
  have hx0 : x₀ = 0 := by simpa using hzero 0
  have hx1 : x₁ = 0 := by simpa using hzero 1
  have hx2 : x₂ = 0 := by simpa using hzero 2
  rcases hxnz with h | h | h
  · exact h hx0
  · exact h hx1
  · exact h hx2

/-! ### 5. Single-Assignment Greedy Baseline (`main.tex:205`) -/

/-- Single-assignment greedy edge-deletion baseline (evaluating `A` directly after flipping a
single edge to `false`, rather than invoking a SAT solver over undecided edges). -/
def klausGreedyEval {E : Type*} [DecidableEq E] (A : Proposition E) :
    List E → (E → Bool) → (E → Bool)
  | [], σ => σ
  | e :: es, σ =>
      let σ' : E → Bool := fun x ↦ if x = e then false else σ x
      if A.eval σ' then klausGreedyEval A es σ' else klausGreedyEval A es σ

/-- Soundness of `klausGreedyEval`: starting from a satisfying assignment (such as the complete
graph `fun _ ↦ true` for `klausProp target` at `n = 2m ≥ 4`), `klausGreedyEval` always returns a
satisfying assignment. -/
theorem klausGreedyEval_sound {E : Type*} [DecidableEq E] (A : Proposition E)
    (order : List E) {σ : E → Bool} (hσ : A.eval σ = true) :
    A.eval (klausGreedyEval A order σ) = true := by
  induction order generalizing σ with
  | nil => exact hσ
  | cons e es ih =>
    unfold klausGreedyEval
    dsimp only
    split_ifs with h
    · exact ih h
    · exact ih hσ

/-- Strict separation between SAT-based `klausRun` and single-assignment `klausGreedyEval`:
on the non-monotone proposition `¬(x ∧ ¬y) ∧ ¬(¬x ∧ y)` (`x ↔ y`), `klausGreedyEval` starting from
`fun _ ↦ true` gets stuck at `{x = true, y = true}` because flipping either variable alone
falsifies the formula, whereas `klausRun` finds the strictly smaller inclusion-minimal model
`{x = false, y = false}`. -/
theorem klausRun_strictly_better_than_greedy :
    let A : Proposition Bool :=
      Proposition.and
        (Proposition.or (Proposition.atom false).neg (Proposition.atom true))
        (Proposition.or (Proposition.atom true).neg (Proposition.atom false))
    let σG := klausGreedyEval A [false, true] (fun _ ↦ true)
    A.eval σG = true ∧ σG false = true ∧ σG true = true ∧
      ∃ σK : Bool → Bool,
        klausRun A.tseitinCNF Sum.inl [false, true] = some σK ∧
        A.eval σK = true ∧ σK false = false ∧ σK true = false := by
  intro A σG
  refine ⟨by decide, by decide, by decide, fun _ ↦ false, ?_, by decide, rfl, rfl⟩
  have hcover : ∀ b : Bool, b ∈ ([false, true] : List Bool) := by decide
  have hsat : A.tseitinCNF.Satisfiable :=
    (Proposition.satisfiable_tseitinCNF_iff A).2 ⟨fun _ ↦ false, by decide⟩
  have hsome : ∃ σK, klausRun A.tseitinCNF Sum.inl [false, true] = some σK := by
    cases h : klausRun A.tseitinCNF Sum.inl [false, true] with
    | none => exact absurd ((klausRun_eq_none_iff _ _ _).1 h) (not_not.2 hsat)
    | some σK => exact ⟨σK, rfl⟩
  obtain ⟨σK, hσK⟩ := hsome
  have hmin := klausRun_prop_subset_minimal hcover hσK (τ := fun _ ↦ false) (by decide)
    (fun _ h ↦ Bool.noConfusion h)
  rw [← hmin] at hσK
  exact hσK

end Papers.arxiv_2109_13273

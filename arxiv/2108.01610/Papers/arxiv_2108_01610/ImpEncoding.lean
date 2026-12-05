module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovani, Alberto Momigliano,
   "Towards Substructural Property-Based Testing", arXiv:2108.01610,
   https://arxiv.org/abs/2108.01610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Defs
public import Papers.arxiv_2108_01610.Imp
public import Papers.arxiv_2108_01610.Lolli

import Mathlib.Data.Finmap
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons

/-!
# Linear Logic Encodings of IMP and Adequacy Theorems

This module formalizes the linear state encoding, CPS evaluation/execution encodings (`eval`,
`ceval`, `collect`, `main`), and additive evaluation encoding (`ev`) from Section 3.1
(`main.tex`, lines 833–984) of
*Towards Substructural Property-Based Testing* (`arXiv:2108.01610`).

## Main definitions

- `Papers.arxiv_2108_01610.ImpAtom`: Lolli atoms for IMP linear encodings (`var`, `eval`,
  `ev`, `ceval`, `collect`, `main`, and pure arithmetic/Boolean predicates).
- `Papers.arxiv_2108_01610.encodeState`: linear encoding $\ulcorner \sigma \urcorner$ of a
  finite-map state $\sigma$ (`main.tex:844–848`).
- `Papers.arxiv_2108_01610.impCpsProgram`: repaired CPS linear encoding of IMP `eval`,
  `ceval`, `collect`, and `main` (`main.tex:924–927, 962, 980`).
- `Papers.arxiv_2108_01610.impAddProgram`: repaired additive encoding `ev` (`main.tex:948–952`).
- `Papers.arxiv_2108_01610.impCpsLiteralProgram`,
  `Papers.arxiv_2108_01610.impAddLiteralProgram`: literal `main.tex:927` and `main.tex:952`
  variants exhibiting the `bang(...)` context-emptiness discrepancies.

## Main results

- `Papers.arxiv_2108_01610.cps_eval_adequate_gen` and
  `Papers.arxiv_2108_01610.cps_eval_adequate`: generalized and top-level adequacy of the CPS
  encoding of expression evaluation (`main.tex:939–944`).
- `Papers.arxiv_2108_01610.cps_ceval_adequate_gen`,
  `Papers.arxiv_2108_01610.cps_collect_adequate`, and
  `Papers.arxiv_2108_01610.cps_main_adequate`: generalized adequacy of CPS command execution
  `ceval`, `collect`, and top-level `main` (`main.tex:959–981`).
- `Papers.arxiv_2108_01610.additive_eval_adequate`: adequacy of the repaired additive
  encoding `ev` (`main.tex:946–953`).
- `Papers.arxiv_2108_01610.cps_eval_literal_inadequate` and
  `Papers.arxiv_2108_01610.additive_eval_literal_inadequate`: compiling counterexamples
  refuting adequacy for the literal clauses at `main.tex:927` and `main.tex:952`.
-/

public section

namespace Papers.arxiv_2108_01610

universe u

/-- Lolli atoms for linear logic encodings of IMP (`main.tex:847, 924–981`). -/
inductive ImpAtom (Var : Type u) : Type u where
  /-- Linear state resource `var(x, v)` (`main.tex:847`). -/
  | var (x : Var) (v : Val)
  /-- CPS expression evaluation `eval(e, v, K)` (`main.tex:924–927`). -/
  | eval (e : Expr Var) (v : Val) (k : Goal (ImpAtom Var))
  /-- Additive expression evaluation `ev(e, v)` (`main.tex:948–952`). -/
  | ev (e : Expr Var) (v : Val)
  /-- CPS command execution `ceval(c, K)` (`main.tex:962`). -/
  | ceval (c : Cmd Var) (k : Goal (ImpAtom Var))
  /-- State collection continuation `collect(vars, s)` (`main.tex:971, 980`). -/
  | collect (vars : List Var) (s : State Var)
  /-- Top-level execution predicate `main(c, vars, s)` (`main.tex:980`). -/
  | main (c : Cmd Var) (vars : List Var) (s : State Var)
  /-- Pure integer addition relation `sum(n₁, n₂, n)`. -/
  | intAdd (n₁ n₂ n : ℤ)
  /-- Pure integer subtraction relation `sub(n₁, n₂, n)`. -/
  | intSub (n₁ n₂ n : ℤ)
  /-- Pure integer multiplication relation `mul(n₁, n₂, n)`. -/
  | intMul (n₁ n₂ n : ℤ)
  /-- Pure Boolean conjunction relation. -/
  | boolAnd (b₁ b₂ b : Bool)
  /-- Pure Boolean disjunction relation. -/
  | boolOr (b₁ b₂ b : Bool)
  /-- Pure Boolean negation relation. -/
  | boolNot (b b' : Bool)
  /-- Pure value equality relation. -/
  | valEq (v₁ v₂ : Val) (b : Bool)
  /-- Literal `main.tex:927` continuation-carrying `sum(n₁, n₂, n, K)`. -/
  | sumK (n₁ n₂ n : ℤ) (k : Goal (ImpAtom Var))

/-- Linear logic state encoding `⌜σ⌝` (`main.tex:844–848`), mapping each binding `x ↦ v` in `σ`
to a linear assumption `var(x, v)`. -/
def encodeState {Var : Type u} (σ : State Var) : Multiset (ImpAtom Var) :=
  σ.entries.map fun p => ImpAtom.var p.1 p.2

/-- Encoding the empty state gives the empty linear context (`main.tex:846`). -/
@[simp]
theorem encodeState_empty {Var : Type u} : encodeState (∅ : State Var) = 0 := by
  simp only [encodeState]
  rfl

/-- Membership in `encodeState σ` corresponds exactly to `σ.lookup x = some v`. -/
theorem var_mem_encodeState_iff {Var : Type u} [DecidableEq Var]
    {σ : State Var} {x : Var} {v : Val} :
    ImpAtom.var x v ∈ encodeState σ ↔ σ.lookup x = some v := by
  constructor
  · intro h
    rcases Multiset.mem_map.mp h with ⟨⟨y, w⟩, hmem, hEq⟩
    cases hEq
    exact Finmap.lookup_eq_some_iff.mpr hmem
  · intro h
    exact Multiset.mem_map.mpr ⟨⟨x, v⟩, Finmap.lookup_eq_some_iff.mp h, rfl⟩

/-- Extracting a present binding `σ.lookup x = some v` splits `encodeState σ` into `{var(x, v)}`
plus `encodeState (σ.erase x)`. -/
theorem encodeState_eq_cons_erase {Var : Type u} [DecidableEq Var]
    {σ : State Var} {x : Var} {v : Val} (h : σ.lookup x = some v) :
    encodeState σ = ImpAtom.var x v ::ₘ encodeState (σ.erase x) := by
  have hNotMem : Sigma.mk x v ∉ (σ.erase x).entries := by
    intro hm
    have hx : x ∈ σ.erase x :=
      Finmap.mem_of_lookup_eq_some (Finmap.lookup_eq_some_iff.mpr hm)
    exact Finmap.notMem_erase_self hx
  have hNodupR : (Sigma.mk x v ::ₘ (σ.erase x).entries).Nodup :=
    Multiset.nodup_cons.mpr ⟨hNotMem, (σ.erase x).nodup_entries⟩
  have hentries : σ.entries = Sigma.mk x v ::ₘ (σ.erase x).entries := by
    refine (Multiset.Nodup.ext σ.nodup_entries hNodupR).mpr ?_
    intro ⟨y, w⟩
    rw [Multiset.mem_cons, ← Finmap.lookup_eq_some_iff, ← Finmap.lookup_eq_some_iff]
    by_cases hyx : y = x
    · subst hyx
      rw [h, Finmap.lookup_erase]
      simp [eq_comm]
    · rw [Finmap.lookup_erase_ne hyx]
      simp [hyx]
  simp only [encodeState, hentries, Multiset.map_cons]

/-- Inserting a value at key `x` replaces any prior `var(x, _)` entry while preserving
`encodeState (σ.erase x)`. -/
theorem encodeState_insert {Var : Type u} [DecidableEq Var]
    {σ : State Var} {x : Var} (v : Val) :
    encodeState (σ.insert x v) = ImpAtom.var x v ::ₘ encodeState (σ.erase x) := by
  have h1 := encodeState_eq_cons_erase (σ := σ.insert x v) (x := x) (v := v)
    (Finmap.lookup_insert σ)
  have hErase : (σ.insert x v).erase x = σ.erase x := by
    apply Finmap.ext_lookup
    intro y
    by_cases hyx : y = x
    · subst hyx
      rw [Finmap.lookup_erase, Finmap.lookup_erase]
    · rw [Finmap.lookup_erase_ne hyx, Finmap.lookup_insert_of_ne _ hyx,
        Finmap.lookup_erase_ne hyx]
  rwa [hErase] at h1

/-- Splitting `{var(x, v)}` off `encodeState σ` uniquely identifies `σ.lookup x = some v` and
the remainder `encodeState (σ.erase x)`. -/
theorem encodeState_eq_add_var_iff {Var : Type u} [DecidableEq Var]
    {σ : State Var} {x : Var} {v : Val} {Δ : Multiset (ImpAtom Var)} :
    encodeState σ = {.var x v} + Δ ↔
      σ.lookup x = some v ∧ Δ = encodeState (σ.erase x) := by
  constructor
  · intro h
    have hmem : ImpAtom.var x v ∈ encodeState σ := by
      rw [h]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))
    have hlook : σ.lookup x = some v := var_mem_encodeState_iff.mp hmem
    have hcons := encodeState_eq_cons_erase hlook
    have hEq : {.var x v} + Δ = {.var x v} + encodeState (σ.erase x) := by
      rw [← h, hcons, Multiset.singleton_add]
    exact ⟨hlook, (Multiset.add_right_inj (s := {.var x v})).mp hEq⟩
  · rintro ⟨hlook, rfl⟩
    rw [encodeState_eq_cons_erase hlook, Multiset.singleton_add]

/-- Every element of `encodeState σ` has the form `ImpAtom.var x v`. -/
theorem mem_encodeState_is_var {Var : Type u} {σ : State Var} {a : ImpAtom Var}
    (h : a ∈ encodeState σ) : ∃ x v, a = ImpAtom.var x v := by
  rcases Multiset.mem_map.mp h with ⟨⟨x, v⟩, _, rfl⟩
  exact ⟨x, v, rfl⟩

/-- Big-step execution preserves the domain of allocated variables in `σ`. -/
theorem bigStep_mem_iff {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ' : State Var} (h : BigStep c σ σ') :
    ∀ x : Var, x ∈ σ' ↔ x ∈ σ := by
  induction h with
  | skip => intro _; exact Iff.rfl
  | seq _ _ ih₁ ih₂ => intro x; exact (ih₂ x).trans (ih₁ x)
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | whileTrue _ _ _ ih₁ ih₂ => intro x; exact (ih₂ x).trans (ih₁ x)
  | whileFalse _ => intro _; exact Iff.rfl
  | @assign y _ σ₀ v hy _ =>
    intro x
    rw [Finmap.mem_insert]
    constructor
    · rintro (rfl | hx)
      · exact hy
      · exact hx
    · exact Or.inr

/-- Repaired CPS linear logic program clauses for IMP `eval`, `ceval`, `collect`, `main`, and
pure arithmetic/Boolean operations (`main.tex:924–927, 962, 980`).
In expression clauses, the continuation `K` is tensored outside `bang(...)` so pure operations
run in an empty linear context while `K` receives `⌜σ⌝`. -/
inductive ImpCpsClause {Var : Type u} [DecidableEq Var] : Clause (ImpAtom Var) → Prop where
  /-- `eval(var x, v, K) ← var(x, v) ⊗ (var(x, v) ⊸ K)` (`main.tex:924`). -/
  | evalVar (x : Var) (v : Val) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.eval (.var x) v K,
        .tensor (.atom (.var x v)) (.lolli (.var x v) K)⟩
  /-- `eval(i(n), vi(n), K) ← K` (`main.tex:925`). -/
  | evalInt (i : ℤ) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.eval (.intLit i) (.vi i) K, K⟩
  /-- `eval(b, vb(b), K) ← K`. -/
  | evalBool (b : Bool) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.eval (.boolLit b) (.vb b) K, K⟩
  /-- Repaired `eval(e₁ + e₂, vi(n), K)` (`main.tex:926–927` with `K` outside `bang`). -/
  | evalAdd (e₁ e₂ : Expr Var) (n₁ n₂ n : ℤ) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.eval (.add e₁ e₂) (.vi n) K,
        .atom (.eval e₁ (.vi n₁)
          (.atom (.eval e₂ (.vi n₂) (.tensor (.bang (.atom (.intAdd n₁ n₂ n))) K))))⟩
  /-- Repaired `eval(e₁ - e₂, vi(n), K)`. -/
  | evalSub (e₁ e₂ : Expr Var) (n₁ n₂ n : ℤ) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.eval (.sub e₁ e₂) (.vi n) K,
        .atom (.eval e₁ (.vi n₁)
          (.atom (.eval e₂ (.vi n₂) (.tensor (.bang (.atom (.intSub n₁ n₂ n))) K))))⟩
  /-- Repaired `eval(e₁ * e₂, vi(n), K)`. -/
  | evalMul (e₁ e₂ : Expr Var) (n₁ n₂ n : ℤ) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.eval (.mul e₁ e₂) (.vi n) K,
        .atom (.eval e₁ (.vi n₁)
          (.atom (.eval e₂ (.vi n₂) (.tensor (.bang (.atom (.intMul n₁ n₂ n))) K))))⟩
  /-- Repaired `eval(e₁ ∧ e₂, vb(b), K)`. -/
  | evalAnd (e₁ e₂ : Expr Var) (b₁ b₂ b : Bool) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.eval (.and e₁ e₂) (.vb b) K,
        .atom (.eval e₁ (.vb b₁)
          (.atom (.eval e₂ (.vb b₂) (.tensor (.bang (.atom (.boolAnd b₁ b₂ b))) K))))⟩
  /-- Repaired `eval(e₁ ∨ e₂, vb(b), K)`. -/
  | evalOr (e₁ e₂ : Expr Var) (b₁ b₂ b : Bool) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.eval (.or e₁ e₂) (.vb b) K,
        .atom (.eval e₁ (.vb b₁)
          (.atom (.eval e₂ (.vb b₂) (.tensor (.bang (.atom (.boolOr b₁ b₂ b))) K))))⟩
  /-- Repaired `eval(¬ e, vb(b'), K)`. -/
  | evalNot (e : Expr Var) (b b' : Bool) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.eval (.not e) (.vb b') K,
        .atom (.eval e (.vb b) (.tensor (.bang (.atom (.boolNot b b'))) K))⟩
  /-- Repaired `eval(e₁ == e₂, vb(b), K)`. -/
  | evalEq (e₁ e₂ : Expr Var) (v₁ v₂ : Val) (b : Bool) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.eval (.eq e₁ e₂) (.vb b) K,
        .atom (.eval e₁ v₁
          (.atom (.eval e₂ v₂ (.tensor (.bang (.atom (.valEq v₁ v₂ b))) K))))⟩
  /-- Pure addition fact. -/
  | intAdd (n₁ n₂ : ℤ) : ImpCpsClause ⟨.intAdd n₁ n₂ (n₁ + n₂), .one⟩
  /-- Pure subtraction fact. -/
  | intSub (n₁ n₂ : ℤ) : ImpCpsClause ⟨.intSub n₁ n₂ (n₁ - n₂), .one⟩
  /-- Pure multiplication fact. -/
  | intMul (n₁ n₂ : ℤ) : ImpCpsClause ⟨.intMul n₁ n₂ (n₁ * n₂), .one⟩
  /-- Pure conjunction fact. -/
  | boolAnd (b₁ b₂ : Bool) : ImpCpsClause ⟨.boolAnd b₁ b₂ (b₁ && b₂), .one⟩
  /-- Pure disjunction fact. -/
  | boolOr (b₁ b₂ : Bool) : ImpCpsClause ⟨.boolOr b₁ b₂ (b₁ || b₂), .one⟩
  /-- Pure negation fact. -/
  | boolNot (b : Bool) : ImpCpsClause ⟨.boolNot b (!b), .one⟩
  /-- Pure equality fact. -/
  | valEq (v₁ v₂ : Val) : ImpCpsClause ⟨.valEq v₁ v₂ (decide (v₁ = v₂)), .one⟩
  /-- `ceval(skip, K) ← K`. -/
  | cevalSkip (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.ceval .skip K, K⟩
  /-- `ceval(c₁ ; c₂, K) ← ceval(c₁, ceval(c₂, K))`. -/
  | cevalSeq (c₁ c₂ : Cmd Var) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.ceval (.seq c₁ c₂) K, .atom (.ceval c₁ (.atom (.ceval c₂ K)))⟩
  /-- `ceval(if e then c₁ else c₂, K) ← eval(e, vb true, ceval(c₁, K))`. -/
  | cevalIteTrue (e : Expr Var) (c₁ c₂ : Cmd Var) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.ceval (.ite e c₁ c₂) K, .atom (.eval e (.vb true) (.atom (.ceval c₁ K)))⟩
  /-- `ceval(if e then c₁ else c₂, K) ← eval(e, vb false, ceval(c₂, K))`. -/
  | cevalIteFalse (e : Expr Var) (c₁ c₂ : Cmd Var) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.ceval (.ite e c₁ c₂) K, .atom (.eval e (.vb false) (.atom (.ceval c₂ K)))⟩
  /-- `ceval(while e do c, K) ← eval(e, vb true, ceval(c, ceval(while e do c, K)))`. -/
  | cevalWhileTrue (e : Expr Var) (c : Cmd Var) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.ceval (.whileDo e c) K,
        .atom (.eval e (.vb true) (.atom (.ceval c (.atom (.ceval (.whileDo e c) K)))))⟩
  /-- `ceval(while e do c, K) ← eval(e, vb false, K)`. -/
  | cevalWhileFalse (e : Expr Var) (c : Cmd Var) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.ceval (.whileDo e c) K, .atom (.eval e (.vb false) K)⟩
  /-- `ceval(x := e, K) ← eval(e, v, var(x, v₀) ⊗ (var(x, v) ⊸ K))` (`main.tex:962`). -/
  | cevalAssign (x : Var) (e : Expr Var) (v₀ v : Val) (K : Goal (ImpAtom Var)) :
      ImpCpsClause ⟨.ceval (.assign x e) K,
        .atom (.eval e v (.tensor (.atom (.var x v₀)) (.lolli (.var x v) K)))⟩
  /-- `collect([], ∅) ← 1` (`main.tex:971`). -/
  | collectNil : ImpCpsClause ⟨.collect [] ∅, .one⟩
  /-- `collect(x :: xs, s) ← var(x, v) ⊗ collect(xs, s.erase x)` when `s.lookup x = some v`. -/
  | collectCons (x : Var) (xs : List Var) (s : State Var) (v : Val) :
      s.lookup x = some v →
      ImpCpsClause ⟨.collect (x :: xs) s,
        .tensor (.atom (.var x v)) (.atom (.collect xs (s.erase x)))⟩
  /-- `main(c, vars, s) ← ceval(c, collect(vars, s))` (`main.tex:980`). -/
  | mainRule (c : Cmd Var) (vars : List Var) (s : State Var) :
      ImpCpsClause ⟨.main c vars s, .atom (.ceval c (.atom (.collect vars s)))⟩

/-- Grounded Lolli program for the repaired CPS encoding of IMP. -/
def impCpsProgram (Var : Type u) [DecidableEq Var] : Program (ImpAtom Var) :=
  {cl : Clause (ImpAtom Var) | ImpCpsClause cl}

/-- Membership characterization for `impCpsProgram`. -/
theorem mem_impCpsProgram {Var : Type u} [DecidableEq Var] {cl : Clause (ImpAtom Var)} :
    cl ∈ impCpsProgram Var ↔ ImpCpsClause cl :=
  Iff.rfl

private inductive UniformProofH {Atom : Type u} (P : Program Atom) :
    Set Atom → Multiset Atom → Goal Atom → ℕ → Prop where
  | with_ {Γ Δ G₁ G₂ n} :
      UniformProofH P Γ Δ G₁ n → UniformProofH P Γ Δ G₂ n → UniformProofH P Γ Δ (.with_ G₁ G₂) n
  | one {Γ n} : UniformProofH P Γ 0 .one n
  | tensor {Γ Δ₁ Δ₂ G₁ G₂ n} :
      UniformProofH P Γ Δ₁ G₁ n → UniformProofH P Γ Δ₂ G₂ n →
      UniformProofH P Γ (Δ₁ + Δ₂) (.tensor G₁ G₂) n
  | top {Γ Δ n} : UniformProofH P Γ Δ .top n
  | lolli {Γ Δ a G n} :
      UniformProofH P Γ (a ::ₘ Δ) G n → UniformProofH P Γ Δ (.lolli a G) n
  | bang {Γ G n} : UniformProofH P Γ 0 G n → UniformProofH P Γ 0 (.bang G) n
  | init {Γ a n} : UniformProofH P Γ {a} (.atom a) n
  | initBang {Γ a n} : a ∈ Γ → UniformProofH P Γ 0 (.atom a) n
  | unfold {Γ Δ a G n} :
      Clause.mk a G ∈ P → UniformProofH P Γ Δ G n → UniformProofH P Γ Δ (.atom a) (n + 1)

private theorem uniformProofH_mono {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {G : Goal Atom} {n m : ℕ}
    (hnm : n ≤ m) (h : UniformProofH P Γ Δ G n) : UniformProofH P Γ Δ G m := by
  induction h generalizing m with
  | with_ _ _ ih₁ ih₂ => exact .with_ (ih₁ hnm) (ih₂ hnm)
  | one => exact .one
  | tensor _ _ ih₁ ih₂ => exact .tensor (ih₁ hnm) (ih₂ hnm)
  | top => exact .top
  | lolli _ ih => exact .lolli (ih hnm)
  | bang _ ih => exact .bang (ih hnm)
  | init => exact .init
  | initBang hm => exact .initBang hm
  | unfold hcl _ ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .unfold hcl (ih (Nat.le_of_succ_le_succ hnm))

private theorem uniformProofH_sound {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {G : Goal Atom} {n : ℕ}
    (h : UniformProofH P Γ Δ G n) : UniformProof P Γ Δ G := by
  induction h with
  | with_ _ _ ih₁ ih₂ => exact .with_ ih₁ ih₂
  | one => exact .one
  | tensor _ _ ih₁ ih₂ => exact .tensor ih₁ ih₂
  | top => exact .top
  | lolli _ ih => exact .lolli ih
  | bang _ ih => exact .bang ih
  | init => exact .init
  | initBang hm => exact .initBang hm
  | unfold hcl _ ih => exact .unfold hcl ih

private theorem uniformProof_to_H {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {G : Goal Atom}
    (h : UniformProof P Γ Δ G) : ∃ n : ℕ, UniformProofH P Γ Δ G n := by
  induction h with
  | with_ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨n₁, h₁⟩
    rcases ih₂ with ⟨n₂, h₂⟩
    exact ⟨max n₁ n₂, .with_ (uniformProofH_mono (le_max_left _ _) h₁)
      (uniformProofH_mono (le_max_right _ _) h₂)⟩
  | one => exact ⟨0, .one⟩
  | tensor _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨n₁, h₁⟩
    rcases ih₂ with ⟨n₂, h₂⟩
    exact ⟨max n₁ n₂, .tensor (uniformProofH_mono (le_max_left _ _) h₁)
      (uniformProofH_mono (le_max_right _ _) h₂)⟩
  | top => exact ⟨0, .top⟩
  | lolli _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n, .lolli hn⟩
  | bang _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n, .bang hn⟩
  | init => exact ⟨0, .init⟩
  | initBang hm => exact ⟨0, .initBang hm⟩
  | unfold hcl _ ih =>
    rcases ih with ⟨n, hn⟩
    exact ⟨n + 1, .unfold hcl hn⟩

private theorem u_tensor_inv {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {G₁ G₂ : Goal Atom}
    (h : UniformProof P Γ Δ (.tensor G₁ G₂)) :
    ∃ Δ₁ Δ₂, Δ = Δ₁ + Δ₂ ∧ UniformProof P Γ Δ₁ G₁ ∧ UniformProof P Γ Δ₂ G₂ := by
  cases h with
  | tensor h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

private theorem u_with_inv {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {G₁ G₂ : Goal Atom}
    (h : UniformProof P Γ Δ (.with_ G₁ G₂)) :
    UniformProof P Γ Δ G₁ ∧ UniformProof P Γ Δ G₂ := by
  cases h with
  | with_ h₁ h₂ => exact ⟨h₁, h₂⟩

private theorem u_bang_inv {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {G : Goal Atom}
    (h : UniformProof P Γ Δ (.bang G)) : Δ = 0 ∧ UniformProof P Γ 0 G := by
  cases h with
  | bang hsub => exact ⟨rfl, hsub⟩

private theorem uH_tensor_inv {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {G₁ G₂ : Goal Atom} {n : ℕ}
    (h : UniformProofH P Γ Δ (.tensor G₁ G₂) n) :
    ∃ Δ₁ Δ₂, Δ = Δ₁ + Δ₂ ∧ UniformProofH P Γ Δ₁ G₁ n ∧ UniformProofH P Γ Δ₂ G₂ n := by
  cases h with
  | tensor h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

private theorem uH_lolli_inv {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {a : Atom} {G : Goal Atom} {n : ℕ}
    (h : UniformProofH P Γ Δ (.lolli a G) n) :
    UniformProofH P Γ (a ::ₘ Δ) G n := by
  cases h with
  | lolli hsub => exact hsub

private theorem uH_bang_inv {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {G : Goal Atom} {n : ℕ}
    (h : UniformProofH P Γ Δ (.bang G) n) : Δ = 0 ∧ UniformProofH P Γ 0 G n := by
  cases h with
  | bang hsub => exact ⟨rfl, hsub⟩

private theorem impCps_var_only {Var : Type u} [DecidableEq Var]
    {Δ : Multiset (ImpAtom Var)} {x : Var} {v : Val}
    (h : UniformProof (impCpsProgram Var) ∅ Δ (.atom (.var x v))) :
    Δ = {.var x v} := by
  cases h with
  | init => rfl
  | initBang hm => exact False.elim hm
  | unfold hcl _ => cases hcl

private theorem impCpsH_var_only {Var : Type u} [DecidableEq Var]
    {Δ : Multiset (ImpAtom Var)} {x : Var} {v : Val} {n : ℕ}
    (h : UniformProofH (impCpsProgram Var) ∅ Δ (.atom (.var x v)) n) :
    Δ = {.var x v} :=
  impCps_var_only (uniformProofH_sound h)

private theorem impCpsH_bang_tensor_inv {Var : Type u} [DecidableEq Var]
    {Δ : Multiset (ImpAtom Var)} {a : ImpAtom Var} {K : Goal (ImpAtom Var)} {n : ℕ}
    (h : UniformProofH (impCpsProgram Var) ∅ Δ (.tensor (.bang (.atom a)) K) n) :
    UniformProof (impCpsProgram Var) ∅ 0 (.atom a) ∧
      UniformProofH (impCpsProgram Var) ∅ Δ K n := by
  rcases uH_tensor_inv h with ⟨Δ₁, Δ₂, rfl, h₁, h₂⟩
  rcases uH_bang_inv h₁ with ⟨rfl, hb⟩
  simpa using And.intro (uniformProofH_sound hb) h₂

private theorem impCps_pure_op_inv {Var : Type u} [DecidableEq Var]
    {a : ImpAtom Var} (h : UniformProof (impCpsProgram Var) ∅ 0 (.atom a)) :
    ∃ G, ImpCpsClause ⟨a, G⟩ ∧ UniformProof (impCpsProgram Var) ∅ 0 G := by
  generalize hΔ : (0 : Multiset (ImpAtom Var)) = Δ at h
  cases h with
  | init => exact absurd hΔ (Multiset.singleton_ne_zero _).symm
  | initBang hm => exact False.elim hm
  | unfold hcl hsub =>
    subst hΔ
    exact ⟨_, hcl, hsub⟩

private theorem impCpsH_eval_unfold {Var : Type u} [DecidableEq Var]
    {σ : State Var} {m : Expr Var} {v : Val} {K : Goal (ImpAtom Var)} {n : ℕ}
    (h : UniformProofH (impCpsProgram Var) ∅ (encodeState σ) (.atom (.eval m v K)) n) :
    ∃ (n' : ℕ) (G : Goal (ImpAtom Var)),
      n = n' + 1 ∧ ImpCpsClause ⟨.eval m v K, G⟩ ∧
        UniformProofH (impCpsProgram Var) ∅ (encodeState σ) G n' := by
  generalize hΔ : encodeState σ = Δ at h
  cases h with
  | init =>
    have hmem : ImpAtom.eval m v K ∈ encodeState σ := by
      rw [hΔ]; exact Multiset.mem_singleton_self _
    rcases mem_encodeState_is_var hmem with ⟨_, _, hEq⟩
    simp at hEq
  | initBang hm => exact False.elim hm
  | unfold hcl hsub =>
    subst hΔ
    exact ⟨_, _, rfl, hcl, hsub⟩

private theorem impCpsH_eval_sound {Var : Type u} [DecidableEq Var]
    (σ : State Var) (m : Expr Var) :
    ∀ {v : Val} {K : Goal (ImpAtom Var)} {n : ℕ},
      UniformProofH (impCpsProgram Var) ∅ (encodeState σ) (.atom (.eval m v K)) n →
      Eval σ m v ∧ ∃ m' ≤ n, UniformProofH (impCpsProgram Var) ∅ (encodeState σ) K m' := by
  induction m with
  | var x =>
    intro v K n h
    rcases impCpsH_eval_unfold h with ⟨n', G, rfl, hcl, hsub⟩
    cases hcl with
    | evalVar _ _ _ =>
      rcases uH_tensor_inv hsub with ⟨Δ₁, Δ₂, hsplit, h₁, h₂⟩
      have h1 := impCpsH_var_only h₁
      subst h1
      rcases encodeState_eq_add_var_iff.mp hsplit with ⟨hlook, rfl⟩
      have hK := uH_lolli_inv h₂
      rw [← encodeState_eq_cons_erase hlook] at hK
      exact ⟨.var hlook, n', Nat.le_succ n', hK⟩
  | intLit i =>
    intro v K n h
    rcases impCpsH_eval_unfold h with ⟨n', G, rfl, hcl, hsub⟩
    cases hcl with
    | evalInt _ _ => exact ⟨.intLit i, n', Nat.le_succ n', hsub⟩
  | boolLit b =>
    intro v K n h
    rcases impCpsH_eval_unfold h with ⟨n', G, rfl, hcl, hsub⟩
    cases hcl with
    | evalBool _ _ => exact ⟨.boolLit b, n', Nat.le_succ n', hsub⟩
  | add e₁ e₂ ih₁ ih₂ =>
    intro v K n h
    rcases impCpsH_eval_unfold h with ⟨n', G, rfl, hcl, hsub⟩
    cases hcl with
    | evalAdd _ _ _ _ _ _ =>
      rcases ih₁ hsub with ⟨he₁, m₁, hm₁, hsub₂⟩
      rcases ih₂ hsub₂ with ⟨he₂, m₂, hm₂, hrest⟩
      rcases impCpsH_bang_tensor_inv hrest with ⟨hop, hK⟩
      rcases impCps_pure_op_inv hop with ⟨_, hclOp, _⟩
      cases hclOp
      exact ⟨.add he₁ he₂, m₂, le_trans hm₂ (le_trans hm₁ (Nat.le_succ n')), hK⟩
  | sub e₁ e₂ ih₁ ih₂ =>
    intro v K n h
    rcases impCpsH_eval_unfold h with ⟨n', G, rfl, hcl, hsub⟩
    cases hcl with
    | evalSub _ _ _ _ _ _ =>
      rcases ih₁ hsub with ⟨he₁, m₁, hm₁, hsub₂⟩
      rcases ih₂ hsub₂ with ⟨he₂, m₂, hm₂, hrest⟩
      rcases impCpsH_bang_tensor_inv hrest with ⟨hop, hK⟩
      rcases impCps_pure_op_inv hop with ⟨_, hclOp, _⟩
      cases hclOp
      exact ⟨.sub he₁ he₂, m₂, le_trans hm₂ (le_trans hm₁ (Nat.le_succ n')), hK⟩
  | mul e₁ e₂ ih₁ ih₂ =>
    intro v K n h
    rcases impCpsH_eval_unfold h with ⟨n', G, rfl, hcl, hsub⟩
    cases hcl with
    | evalMul _ _ _ _ _ _ =>
      rcases ih₁ hsub with ⟨he₁, m₁, hm₁, hsub₂⟩
      rcases ih₂ hsub₂ with ⟨he₂, m₂, hm₂, hrest⟩
      rcases impCpsH_bang_tensor_inv hrest with ⟨hop, hK⟩
      rcases impCps_pure_op_inv hop with ⟨_, hclOp, _⟩
      cases hclOp
      exact ⟨.mul he₁ he₂, m₂, le_trans hm₂ (le_trans hm₁ (Nat.le_succ n')), hK⟩
  | and e₁ e₂ ih₁ ih₂ =>
    intro v K n h
    rcases impCpsH_eval_unfold h with ⟨n', G, rfl, hcl, hsub⟩
    cases hcl with
    | evalAnd _ _ _ _ _ _ =>
      rcases ih₁ hsub with ⟨he₁, m₁, hm₁, hsub₂⟩
      rcases ih₂ hsub₂ with ⟨he₂, m₂, hm₂, hrest⟩
      rcases impCpsH_bang_tensor_inv hrest with ⟨hop, hK⟩
      rcases impCps_pure_op_inv hop with ⟨_, hclOp, _⟩
      cases hclOp
      exact ⟨.and he₁ he₂, m₂, le_trans hm₂ (le_trans hm₁ (Nat.le_succ n')), hK⟩
  | or e₁ e₂ ih₁ ih₂ =>
    intro v K n h
    rcases impCpsH_eval_unfold h with ⟨n', G, rfl, hcl, hsub⟩
    cases hcl with
    | evalOr _ _ _ _ _ _ =>
      rcases ih₁ hsub with ⟨he₁, m₁, hm₁, hsub₂⟩
      rcases ih₂ hsub₂ with ⟨he₂, m₂, hm₂, hrest⟩
      rcases impCpsH_bang_tensor_inv hrest with ⟨hop, hK⟩
      rcases impCps_pure_op_inv hop with ⟨_, hclOp, _⟩
      cases hclOp
      exact ⟨.or he₁ he₂, m₂, le_trans hm₂ (le_trans hm₁ (Nat.le_succ n')), hK⟩
  | not e ih =>
    intro v K n h
    rcases impCpsH_eval_unfold h with ⟨n', G, rfl, hcl, hsub⟩
    cases hcl with
    | evalNot _ _ _ _ =>
      rcases ih hsub with ⟨he, m₁, hm₁, hrest⟩
      rcases impCpsH_bang_tensor_inv hrest with ⟨hop, hK⟩
      rcases impCps_pure_op_inv hop with ⟨_, hclOp, _⟩
      cases hclOp
      exact ⟨.not he, m₁, le_trans hm₁ (Nat.le_succ n'), hK⟩
  | eq e₁ e₂ ih₁ ih₂ =>
    intro v K n h
    rcases impCpsH_eval_unfold h with ⟨n', G, rfl, hcl, hsub⟩
    cases hcl with
    | evalEq _ _ _ _ _ _ =>
      rcases ih₁ hsub with ⟨he₁, m₁, hm₁, hsub₂⟩
      rcases ih₂ hsub₂ with ⟨he₂, m₂, hm₂, hrest⟩
      rcases impCpsH_bang_tensor_inv hrest with ⟨hop, hK⟩
      rcases impCps_pure_op_inv hop with ⟨_, hclOp, _⟩
      cases hclOp
      exact ⟨.eq he₁ he₂, m₂, le_trans hm₂ (le_trans hm₁ (Nat.le_succ n')), hK⟩

/-- Generalized adequacy for the repaired CPS linear encoding of IMP expression evaluation
(`main.tex:939–944`): for every state `σ`, expression `m`, value `v`, and arbitrary continuation
goal `K`, `⌜σ⌝ ⇒ eval(m, v, K)` iff `(σ ⊢ m ⇓ v) ∧ (⌜σ⌝ ⇒ K)`. -/
theorem cps_eval_adequate_gen {Var : Type u} [DecidableEq Var]
    (σ : State Var) (m : Expr Var) (v : Val) (K : Goal (ImpAtom Var)) :
    UniformProof (impCpsProgram Var) ∅ (encodeState σ) (.atom (.eval m v K)) ↔
      Eval σ m v ∧ UniformProof (impCpsProgram Var) ∅ (encodeState σ) K := by
  constructor
  · intro h
    rcases uniformProof_to_H h with ⟨n, hn⟩
    rcases impCpsH_eval_sound σ m hn with ⟨he, _, _, hK⟩
    exact ⟨he, uniformProofH_sound hK⟩
  · rintro ⟨he, hK⟩
    induction he generalizing K with
    | var hlook =>
      refine .unfold (.evalVar _ _ K) ?_
      rw [encodeState_eq_cons_erase hlook, ← Multiset.singleton_add]
      refine .tensor .init (.lolli ?_)
      rw [← encodeState_eq_cons_erase hlook]
      exact hK
    | intLit i => exact .unfold (.evalInt i K) hK
    | boolLit b => exact .unfold (.evalBool b K) hK
    | add _ _ ih₁ ih₂ =>
      refine .unfold (.evalAdd _ _ _ _ _ K) (ih₁ _ (ih₂ _ ?_))
      simpa using UniformProof.tensor (P := impCpsProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpCpsClause.intAdd _ _) .one)) hK
    | sub _ _ ih₁ ih₂ =>
      refine .unfold (.evalSub _ _ _ _ _ K) (ih₁ _ (ih₂ _ ?_))
      simpa using UniformProof.tensor (P := impCpsProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpCpsClause.intSub _ _) .one)) hK
    | mul _ _ ih₁ ih₂ =>
      refine .unfold (.evalMul _ _ _ _ _ K) (ih₁ _ (ih₂ _ ?_))
      simpa using UniformProof.tensor (P := impCpsProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpCpsClause.intMul _ _) .one)) hK
    | and _ _ ih₁ ih₂ =>
      refine .unfold (.evalAnd _ _ _ _ _ K) (ih₁ _ (ih₂ _ ?_))
      simpa using UniformProof.tensor (P := impCpsProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpCpsClause.boolAnd _ _) .one)) hK
    | or _ _ ih₁ ih₂ =>
      refine .unfold (.evalOr _ _ _ _ _ K) (ih₁ _ (ih₂ _ ?_))
      simpa using UniformProof.tensor (P := impCpsProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpCpsClause.boolOr _ _) .one)) hK
    | not _ ih =>
      refine .unfold (.evalNot _ _ _ K) (ih _ ?_)
      simpa using UniformProof.tensor (P := impCpsProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpCpsClause.boolNot _) .one)) hK
    | eq _ _ ih₁ ih₂ =>
      refine .unfold (.evalEq _ _ _ _ _ K) (ih₁ _ (ih₂ _ ?_))
      simpa using UniformProof.tensor (P := impCpsProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpCpsClause.valEq _ _) .one)) hK

/-- Top-level adequacy of the CPS encoding of IMP expression evaluation (`main.tex:939–942`):
`σ ⊢ m ⇓ v` iff `⌜σ⌝ ⇒ eval(m, v, ⊤)`. -/
theorem cps_eval_adequate {Var : Type u} [DecidableEq Var]
    (σ : State Var) (m : Expr Var) (v : Val) :
    Eval σ m v ↔ UniformProof (impCpsProgram Var) ∅ (encodeState σ) (.atom (.eval m v .top)) := by
  rw [cps_eval_adequate_gen]
  exact ⟨fun h => ⟨h, .top⟩, fun h => h.1⟩

private theorem impCpsH_ceval_unfold {Var : Type u} [DecidableEq Var]
    {σ : State Var} {c : Cmd Var} {K : Goal (ImpAtom Var)} {n : ℕ}
    (h : UniformProofH (impCpsProgram Var) ∅ (encodeState σ) (.atom (.ceval c K)) n) :
    ∃ (n' : ℕ) (G : Goal (ImpAtom Var)),
      n = n' + 1 ∧ ImpCpsClause ⟨.ceval c K, G⟩ ∧
        UniformProofH (impCpsProgram Var) ∅ (encodeState σ) G n' := by
  generalize hΔ : encodeState σ = Δ at h
  cases h with
  | init =>
    have hmem : ImpAtom.ceval c K ∈ encodeState σ := by
      rw [hΔ]; exact Multiset.mem_singleton_self _
    rcases mem_encodeState_is_var hmem with ⟨_, _, hEq⟩
    simp at hEq
  | initBang hm => exact False.elim hm
  | unfold hcl hsub =>
    subst hΔ
    exact ⟨_, _, rfl, hcl, hsub⟩

private theorem impCpsH_ceval_sound {Var : Type u} [DecidableEq Var] :
    ∀ (n : ℕ) {σ : State Var} {c : Cmd Var} {K : Goal (ImpAtom Var)},
      UniformProofH (impCpsProgram Var) ∅ (encodeState σ) (.atom (.ceval c K)) n →
      ∃ σ' : State Var, BigStep c σ σ' ∧
        ∃ m ≤ n, UniformProofH (impCpsProgram Var) ∅ (encodeState σ') K m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ c K h
    rcases impCpsH_ceval_unfold h with ⟨n', G, rfl, hcl, hsub⟩
    have hlt : n' < n' + 1 := Nat.lt_succ_self n'
    cases hcl with
    | cevalSkip _ =>
      exact ⟨σ, .skip, n', Nat.le_succ n', hsub⟩
    | cevalSeq c₁ c₂ _ =>
      rcases ih n' hlt hsub with ⟨σ₁, hb₁, m₁, hm₁, hsub₂⟩
      have hlt₁ : m₁ < n' + 1 := Nat.lt_succ_of_le hm₁
      rcases ih m₁ hlt₁ hsub₂ with ⟨σ₂, hb₂, m₂, hm₂, hK⟩
      exact ⟨σ₂, .seq hb₁ hb₂, m₂, le_trans hm₂ (le_trans hm₁ (Nat.le_succ n')), hK⟩
    | cevalIteTrue e c₁ c₂ _ =>
      rcases impCpsH_eval_sound σ e hsub with ⟨he, m₁, hm₁, hsub₂⟩
      rcases ih m₁ (Nat.lt_succ_of_le hm₁) hsub₂ with ⟨σ', hb, m₂, hm₂, hK⟩
      exact ⟨σ', .iteTrue he hb, m₂, le_trans hm₂ (le_trans hm₁ (Nat.le_succ n')), hK⟩
    | cevalIteFalse e c₁ c₂ _ =>
      rcases impCpsH_eval_sound σ e hsub with ⟨he, m₁, hm₁, hsub₂⟩
      rcases ih m₁ (Nat.lt_succ_of_le hm₁) hsub₂ with ⟨σ', hb, m₂, hm₂, hK⟩
      exact ⟨σ', .iteFalse he hb, m₂, le_trans hm₂ (le_trans hm₁ (Nat.le_succ n')), hK⟩
    | cevalWhileTrue e body _ =>
      rcases impCpsH_eval_sound σ e hsub with ⟨he, m₁, hm₁, hsub₁⟩
      rcases ih m₁ (Nat.lt_succ_of_le hm₁) hsub₁ with ⟨σ₁, hb₁, m₂, hm₂, hsub₂⟩
      have hlt₂ : m₂ < n' + 1 := Nat.lt_succ_of_le (le_trans hm₂ hm₁)
      rcases ih m₂ hlt₂ hsub₂ with ⟨σ₂, hb₂, m₃, hm₃, hK⟩
      exact ⟨σ₂, .whileTrue he hb₁ hb₂, m₃,
        le_trans hm₃ (le_trans hm₂ (le_trans hm₁ (Nat.le_succ n'))), hK⟩
    | cevalWhileFalse e body _ =>
      rcases impCpsH_eval_sound σ e hsub with ⟨he, m₁, hm₁, hK⟩
      exact ⟨σ, .whileFalse he, m₁, le_trans hm₁ (Nat.le_succ n'), hK⟩
    | cevalAssign x e v₀ v _ =>
      rcases impCpsH_eval_sound σ e hsub with ⟨he, m₁, hm₁, hupd⟩
      rcases uH_tensor_inv hupd with ⟨Δ₁, Δ₂, hsplit, h₁, h₂⟩
      have h1 := impCpsH_var_only h₁
      subst h1
      rcases encodeState_eq_add_var_iff.mp hsplit with ⟨hlook, rfl⟩
      have hxmem : x ∈ σ := Finmap.mem_of_lookup_eq_some hlook
      have hK := uH_lolli_inv h₂
      rw [← encodeState_insert (σ := σ) (x := x) v] at hK
      exact ⟨σ.insert x v, .assign hxmem he, m₁, le_trans hm₁ (Nat.le_succ n'), hK⟩

/-- Generalized adequacy for the CPS linear encoding of IMP command execution (`main.tex:959–967`):
`⌜σ⌝ ⇒ ceval(c, K)` iff there exists `σ'` such that `(c, σ) ⇓ σ'` and `⌜σ'⌝ ⇒ K`. -/
theorem cps_ceval_adequate_gen {Var : Type u} [DecidableEq Var]
    (c : Cmd Var) (σ : State Var) (K : Goal (ImpAtom Var)) :
    UniformProof (impCpsProgram Var) ∅ (encodeState σ) (.atom (.ceval c K)) ↔
      ∃ σ' : State Var, BigStep c σ σ' ∧ UniformProof (impCpsProgram Var) ∅ (encodeState σ') K := by
  constructor
  · intro h
    rcases uniformProof_to_H h with ⟨n, hn⟩
    rcases impCpsH_ceval_sound n hn with ⟨σ', hb, _, _, hK⟩
    exact ⟨σ', hb, uniformProofH_sound hK⟩
  · rintro ⟨σ', hb, hK⟩
    induction hb generalizing K with
    | skip => exact .unfold (.cevalSkip K) hK
    | seq _ _ ih₁ ih₂ => exact .unfold (.cevalSeq _ _ K) (ih₁ _ (ih₂ _ hK))
    | iteTrue he _ ih =>
      exact .unfold (.cevalIteTrue _ _ _ K) ((cps_eval_adequate_gen _ _ _ _).mpr ⟨he, ih _ hK⟩)
    | iteFalse he _ ih =>
      exact .unfold (.cevalIteFalse _ _ _ K) ((cps_eval_adequate_gen _ _ _ _).mpr ⟨he, ih _ hK⟩)
    | whileTrue he _ _ ih₁ ih₂ =>
      exact .unfold (.cevalWhileTrue _ _ K)
        ((cps_eval_adequate_gen _ _ _ _).mpr ⟨he, ih₁ _ (ih₂ _ hK)⟩)
    | whileFalse he =>
      exact .unfold (.cevalWhileFalse _ _ K) ((cps_eval_adequate_gen _ _ _ _).mpr ⟨he, hK⟩)
    | @assign x e σ₀ v hx he =>
      rcases Finmap.mem_iff.mp hx with ⟨v₀, hv₀⟩
      refine .unfold (.cevalAssign x e v₀ v K) ((cps_eval_adequate_gen _ _ _ _).mpr ⟨he, ?_⟩)
      rw [encodeState_eq_cons_erase hv₀, ← Multiset.singleton_add]
      refine .tensor .init (.lolli ?_)
      rw [← encodeState_insert (σ := σ₀) (x := x) v]
      exact hK

/-- Adequacy of the state-collection continuation `collect(vars, s)` (`main.tex:969–981`):
when `vars` enumerates the distinct keys of `σ`, `⌜σ⌝ ⇒ collect(vars, s)` iff `σ = s`. -/
theorem cps_collect_adequate {Var : Type u} [DecidableEq Var] :
    ∀ (vars : List Var) (σ s : State Var),
      vars.Nodup → (∀ x, x ∈ vars ↔ x ∈ σ) →
      (UniformProof (impCpsProgram Var) ∅ (encodeState σ) (.atom (.collect vars s)) ↔ σ = s)
  | [], σ, s, _, hdom => by
    have hσ0 : σ = ∅ := by
      apply Finmap.ext_lookup
      intro x
      have hx : x ∉ σ := fun hm => List.not_mem_nil ((hdom x).mpr hm)
      rw [Finmap.lookup_eq_none.mpr hx, Finmap.lookup_empty]
    subst hσ0
    constructor
    · intro h
      rw [encodeState_empty] at h
      generalize hΔ : (0 : Multiset (ImpAtom Var)) = Δ at h
      cases h with
      | init => exact absurd hΔ (Multiset.singleton_ne_zero _).symm
      | initBang hm => exact False.elim hm
      | unfold hcl _ =>
        cases hcl
        rfl
    · rintro rfl
      rw [encodeState_empty]
      exact .unfold .collectNil .one
  | x :: xs, σ, s, hnodup, hdom => by
    rcases List.nodup_cons.mp hnodup with ⟨hxNotXs, hxsNodup⟩
    have hxMem : x ∈ σ := (hdom x).mp List.mem_cons_self
    rcases Finmap.mem_iff.mp hxMem with ⟨v₀, hv₀⟩
    have hdomErase : ∀ y, y ∈ xs ↔ y ∈ σ.erase x := by
      intro y
      rw [Finmap.mem_erase]
      constructor
      · intro hy
        refine ⟨fun hyx => hxNotXs (hyx ▸ hy), (hdom y).mp (List.mem_cons_of_mem x hy)⟩
      · rintro ⟨hyx, hyσ⟩
        rcases List.mem_cons.mp ((hdom y).mpr hyσ) with rfl | hyxs
        · exact absurd rfl hyx
        · exact hyxs
    constructor
    · intro h
      generalize hΔ : encodeState σ = Δ at h
      cases h with
      | init =>
        have hmem : ImpAtom.collect (x :: xs) s ∈ encodeState σ := by
          rw [hΔ]; exact Multiset.mem_singleton_self _
        rcases mem_encodeState_is_var hmem with ⟨_, _, hEq⟩
        simp at hEq
      | initBang hm => exact False.elim hm
      | unfold hcl hsub =>
        cases hcl with
        | collectCons _ _ _ v hsv =>
          rcases u_tensor_inv hsub with ⟨Δ₁, Δ₂, hsplit, h₁, h₂⟩
          have h1 := impCps_var_only h₁
          subst h1
          rcases encodeState_eq_add_var_iff.mp (hΔ.trans hsplit) with ⟨hσx, rfl⟩
          have hEqE := (cps_collect_adequate xs (σ.erase x) (s.erase x) hxsNodup hdomErase).mp h₂
          apply Finmap.ext_lookup
          intro y
          by_cases hyx : y = x
          · subst hyx
            rw [hσx, hsv]
          · have hy := congrArg (Finmap.lookup y) hEqE
            rwa [Finmap.lookup_erase_ne hyx, Finmap.lookup_erase_ne hyx] at hy
    · rintro rfl
      refine .unfold (.collectCons x xs σ v₀ hv₀) ?_
      rw [encodeState_eq_cons_erase hv₀, ← Multiset.singleton_add]
      exact .tensor .init
        ((cps_collect_adequate xs (σ.erase x) (σ.erase x) hxsNodup hdomErase).mpr rfl)

/-- Top-level adequacy of `main(c, vars, s)` (`main.tex:969–981`): for a duplicate-free list
`vars` enumerating the domain of `σ`, `(c, σ) ⇓ σ'` iff `⌜σ⌝ ⇒ main(c, vars, σ')`. -/
theorem cps_main_adequate {Var : Type u} [DecidableEq Var]
    {c : Cmd Var} {σ σ' : State Var} {vars : List Var}
    (hnodup : vars.Nodup) (hdom : ∀ x, x ∈ vars ↔ x ∈ σ) :
    BigStep c σ σ' ↔
      UniformProof (impCpsProgram Var) ∅ (encodeState σ) (.atom (.main c vars σ')) := by
  constructor
  · intro hb
    have hdom' : ∀ x, x ∈ vars ↔ x ∈ σ' := fun x => (hdom x).trans (bigStep_mem_iff hb x).symm
    refine .unfold (.mainRule c vars σ') ?_
    exact (cps_ceval_adequate_gen c σ (.atom (.collect vars σ'))).mpr
      ⟨σ', hb, (cps_collect_adequate vars σ' σ' hnodup hdom').mpr rfl⟩
  · intro h
    generalize hΔ : encodeState σ = Δ at h
    cases h with
    | init =>
      have hmem : ImpAtom.main c vars σ' ∈ encodeState σ := by
        rw [hΔ]; exact Multiset.mem_singleton_self _
      rcases mem_encodeState_is_var hmem with ⟨_, _, hEq⟩
      simp at hEq
    | initBang hm => exact False.elim hm
    | unfold hcl hsub =>
      cases hcl with
      | mainRule _ _ _ =>
        subst hΔ
        rcases (cps_ceval_adequate_gen c σ (.atom (.collect vars σ'))).mp hsub with
          ⟨σ₁, hb, hcol⟩
        have hdom₁ : ∀ x, x ∈ vars ↔ x ∈ σ₁ := fun x => (hdom x).trans (bigStep_mem_iff hb x).symm
        have hEq : σ₁ = σ' := (cps_collect_adequate vars σ₁ σ' hnodup hdom₁).mp hcol
        rwa [← hEq]

/-- Literal `main.tex:924–927` CPS `eval` program, where the addition clause places `K` inside
`bang(sum(V1, V2, V, K))`. -/
inductive ImpCpsLiteralClause {Var : Type u} : Clause (ImpAtom Var) → Prop where
  /-- `eval(var x, v, K) ← var(x, v) ⊗ (var(x, v) ⊸ K)` (`main.tex:924`). -/
  | evalVar (x : Var) (v : Val) (K : Goal (ImpAtom Var)) :
      ImpCpsLiteralClause ⟨.eval (.var x) v K,
        .tensor (.atom (.var x v)) (.lolli (.var x v) K)⟩
  /-- `eval(i(n), vi(n), K) ← K` (`main.tex:925`). -/
  | evalInt (i : ℤ) (K : Goal (ImpAtom Var)) :
      ImpCpsLiteralClause ⟨.eval (.intLit i) (.vi i) K, K⟩
  /-- Literal `main.tex:926–927`: `eval(e₁ + e₂, vi(v), K)` puts `K` inside `bang(sumK)`. -/
  | evalAddLiteral (e₁ e₂ : Expr Var) (n₁ n₂ n : ℤ) (K : Goal (ImpAtom Var)) :
      ImpCpsLiteralClause ⟨.eval (.add e₁ e₂) (.vi n) K,
        .atom (.eval e₁ (.vi n₁) (.atom (.eval e₂ (.vi n₂) (.bang (.atom (.sumK n₁ n₂ n K))))))⟩
  /-- `sumK(n₁, n₂, n₁ + n₂, K) ← K`. -/
  | sumK (n₁ n₂ : ℤ) (K : Goal (ImpAtom Var)) :
      ImpCpsLiteralClause ⟨.sumK n₁ n₂ (n₁ + n₂) K, K⟩

/-- Grounded Lolli program for the literal `main.tex:924–927` CPS encoding. -/
def impCpsLiteralProgram (Var : Type u) : Program (ImpAtom Var) :=
  {cl : Clause (ImpAtom Var) | ImpCpsLiteralClause cl}

/-- Membership characterization for `impCpsLiteralProgram`. -/
theorem mem_impCpsLiteralProgram {Var : Type u} {cl : Clause (ImpAtom Var)} :
    cl ∈ impCpsLiteralProgram Var ↔ ImpCpsLiteralClause cl :=
  Iff.rfl

/-- Counterexample refuting adequacy of the literal CPS addition clause at `main.tex:927`:
under the non-empty state `σ = {0 ↦ vi 0}`, `σ ⊢ 1 + 2 ⇓ 3` holds, yet
`⌜σ⌝ ⇒ eval(1 + 2, vi 3, ⊤)` is unprovable because `bang(sum(1, 2, 3, ⊤))` requires an empty
linear context. -/
theorem cps_eval_literal_inadequate :
    let σ : State ℕ := Finmap.singleton 0 (.vi 0)
    Eval σ (.add (.intLit 1) (.intLit 2)) (.vi 3) ∧
      ¬ UniformProof (impCpsLiteralProgram ℕ) ∅ (encodeState σ)
          (.atom (.eval (.add (.intLit 1) (.intLit 2)) (.vi 3) .top)) := by
  dsimp only
  refine ⟨.add (.intLit 1) (.intLit 2), ?_⟩
  intro h
  have hNonEmpty : encodeState (Finmap.singleton 0 (Val.vi 0) : State ℕ) ≠ 0 := by
    intro h0
    have hmem : ImpAtom.var (0 : ℕ) (.vi 0) ∈
        encodeState (Finmap.singleton 0 (Val.vi 0) : State ℕ) :=
      var_mem_encodeState_iff.mpr Finmap.lookup_singleton_eq
    rw [h0] at hmem
    exact Multiset.notMem_zero _ hmem
  generalize hΔ : encodeState (Finmap.singleton 0 (Val.vi 0) : State ℕ) = Δ at h
  cases h with
  | init =>
    have hmem : ImpAtom.eval (.add (.intLit 1) (.intLit 2)) (.vi 3) .top ∈
        encodeState (Finmap.singleton 0 (Val.vi 0) : State ℕ) := by
      rw [hΔ]; exact Multiset.mem_singleton_self _
    rcases mem_encodeState_is_var hmem with ⟨_, _, hEq⟩
    simp at hEq
  | initBang hm => exact False.elim hm
  | unfold hcl hsub₁ =>
    cases hcl with
    | evalAddLiteral _ _ n₁ n₂ _ _ =>
      cases hsub₁ with
      | init =>
        have hmem : ImpAtom.eval (.intLit 1) (.vi n₁)
            (.atom (.eval (.intLit 2) (.vi n₂) (.bang (.atom (.sumK n₁ n₂ 3 .top))))) ∈
            encodeState (Finmap.singleton 0 (Val.vi 0) : State ℕ) := by
          rw [hΔ]; exact Multiset.mem_singleton_self _
        rcases mem_encodeState_is_var hmem with ⟨_, _, hEq⟩
        simp at hEq
      | initBang hm => exact False.elim hm
      | unfold hcl₁ hsub₂ =>
        cases hcl₁ with
        | evalInt _ _ =>
          cases hsub₂ with
          | init =>
            have hmem : ImpAtom.eval (.intLit 2) (.vi n₂)
                (.bang (.atom (.sumK 1 n₂ 3 .top))) ∈
                encodeState (Finmap.singleton 0 (Val.vi 0) : State ℕ) := by
              rw [hΔ]; exact Multiset.mem_singleton_self _
            rcases mem_encodeState_is_var hmem with ⟨_, _, hEq⟩
            simp at hEq
          | initBang hm => exact False.elim hm
          | unfold hcl₂ hbang =>
            cases hcl₂ with
            | evalInt _ _ =>
              rcases u_bang_inv hbang with ⟨h0, _⟩
              exact hNonEmpty (hΔ.trans h0)

/-- Repaired additive linear logic program `ev` (`main.tex:948–952`), tensoring banged pure
arithmetic/Boolean facts with `⊤` (`erase`) so the duplicated state `⌜σ⌝` is disposed of. -/
inductive ImpAddClause {Var : Type u} : Clause (ImpAtom Var) → Prop where
  /-- `ev(var x, v) ← var(x, v) ⊗ ⊤` (`main.tex:948`). -/
  | evVar (x : Var) (v : Val) :
      ImpAddClause ⟨.ev (.var x) v, .tensor (.atom (.var x v)) .top⟩
  /-- `ev(i(n), vi(n)) ← ⊤` (`main.tex:949`). -/
  | evInt (i : ℤ) : ImpAddClause ⟨.ev (.intLit i) (.vi i), .top⟩
  /-- `ev(b, vb(b)) ← ⊤`. -/
  | evBool (b : Bool) : ImpAddClause ⟨.ev (.boolLit b) (.vb b), .top⟩
  /-- Repaired `ev(e₁ + e₂, vi(n))` (`main.tex:950–952` with `⊗ ⊤` on `bang(sum)`). -/
  | evAdd (e₁ e₂ : Expr Var) (n₁ n₂ n : ℤ) :
      ImpAddClause ⟨.ev (.add e₁ e₂) (.vi n),
        .with_ (.atom (.ev e₁ (.vi n₁)))
          (.with_ (.atom (.ev e₂ (.vi n₂))) (.tensor (.bang (.atom (.intAdd n₁ n₂ n))) .top))⟩
  /-- Repaired `ev(e₁ - e₂, vi(n))`. -/
  | evSub (e₁ e₂ : Expr Var) (n₁ n₂ n : ℤ) :
      ImpAddClause ⟨.ev (.sub e₁ e₂) (.vi n),
        .with_ (.atom (.ev e₁ (.vi n₁)))
          (.with_ (.atom (.ev e₂ (.vi n₂))) (.tensor (.bang (.atom (.intSub n₁ n₂ n))) .top))⟩
  /-- Repaired `ev(e₁ * e₂, vi(n))`. -/
  | evMul (e₁ e₂ : Expr Var) (n₁ n₂ n : ℤ) :
      ImpAddClause ⟨.ev (.mul e₁ e₂) (.vi n),
        .with_ (.atom (.ev e₁ (.vi n₁)))
          (.with_ (.atom (.ev e₂ (.vi n₂))) (.tensor (.bang (.atom (.intMul n₁ n₂ n))) .top))⟩
  /-- Repaired `ev(e₁ ∧ e₂, vb(b))`. -/
  | evAnd (e₁ e₂ : Expr Var) (b₁ b₂ b : Bool) :
      ImpAddClause ⟨.ev (.and e₁ e₂) (.vb b),
        .with_ (.atom (.ev e₁ (.vb b₁)))
          (.with_ (.atom (.ev e₂ (.vb b₂))) (.tensor (.bang (.atom (.boolAnd b₁ b₂ b))) .top))⟩
  /-- Repaired `ev(e₁ ∨ e₂, vb(b))`. -/
  | evOr (e₁ e₂ : Expr Var) (b₁ b₂ b : Bool) :
      ImpAddClause ⟨.ev (.or e₁ e₂) (.vb b),
        .with_ (.atom (.ev e₁ (.vb b₁)))
          (.with_ (.atom (.ev e₂ (.vb b₂))) (.tensor (.bang (.atom (.boolOr b₁ b₂ b))) .top))⟩
  /-- Repaired `ev(¬ e, vb(b'))`. -/
  | evNot (e : Expr Var) (b b' : Bool) :
      ImpAddClause ⟨.ev (.not e) (.vb b'),
        .with_ (.atom (.ev e (.vb b))) (.tensor (.bang (.atom (.boolNot b b'))) .top)⟩
  /-- Repaired `ev(e₁ == e₂, vb(b))`. -/
  | evEq (e₁ e₂ : Expr Var) (v₁ v₂ : Val) (b : Bool) :
      ImpAddClause ⟨.ev (.eq e₁ e₂) (.vb b),
        .with_ (.atom (.ev e₁ v₁))
          (.with_ (.atom (.ev e₂ v₂)) (.tensor (.bang (.atom (.valEq v₁ v₂ b))) .top))⟩
  /-- Pure integer addition fact. -/
  | intAdd (n₁ n₂ : ℤ) : ImpAddClause ⟨.intAdd n₁ n₂ (n₁ + n₂), .one⟩
  /-- Pure integer subtraction fact. -/
  | intSub (n₁ n₂ : ℤ) : ImpAddClause ⟨.intSub n₁ n₂ (n₁ - n₂), .one⟩
  /-- Pure integer multiplication fact. -/
  | intMul (n₁ n₂ : ℤ) : ImpAddClause ⟨.intMul n₁ n₂ (n₁ * n₂), .one⟩
  /-- Pure Boolean conjunction fact. -/
  | boolAnd (b₁ b₂ : Bool) : ImpAddClause ⟨.boolAnd b₁ b₂ (b₁ && b₂), .one⟩
  /-- Pure Boolean disjunction fact. -/
  | boolOr (b₁ b₂ : Bool) : ImpAddClause ⟨.boolOr b₁ b₂ (b₁ || b₂), .one⟩
  /-- Pure Boolean negation fact. -/
  | boolNot (b : Bool) : ImpAddClause ⟨.boolNot b (!b), .one⟩
  /-- Pure value equality fact. -/
  | valEq (v₁ v₂ : Val) : ImpAddClause ⟨.valEq v₁ v₂ (decide (v₁ = v₂)), .one⟩

/-- Grounded Lolli program for the repaired additive encoding `ev`. -/
def impAddProgram (Var : Type u) : Program (ImpAtom Var) :=
  {cl : Clause (ImpAtom Var) | ImpAddClause cl}

/-- Membership characterization for `impAddProgram`. -/
theorem mem_impAddProgram {Var : Type u} {cl : Clause (ImpAtom Var)} :
    cl ∈ impAddProgram Var ↔ ImpAddClause cl :=
  Iff.rfl

private theorem impAdd_var_only {Var : Type u} {Δ : Multiset (ImpAtom Var)} {x : Var} {v : Val}
    (h : UniformProof (impAddProgram Var) ∅ Δ (.atom (.var x v))) : Δ = {.var x v} := by
  cases h with
  | init => rfl
  | initBang hm => exact False.elim hm
  | unfold hcl _ => cases hcl

private theorem impAdd_bang_top_inv {Var : Type u} {Δ : Multiset (ImpAtom Var)} {a : ImpAtom Var}
    (h : UniformProof (impAddProgram Var) ∅ Δ (.tensor (.bang (.atom a)) .top)) :
    ∃ G, ImpAddClause ⟨a, G⟩ := by
  rcases u_tensor_inv h with ⟨_, _, _, h₁, _⟩
  rcases u_bang_inv h₁ with ⟨_, hb⟩
  generalize h0 : (0 : Multiset (ImpAtom Var)) = Δ₀ at hb
  cases hb with
  | init => exact absurd h0 (Multiset.singleton_ne_zero _).symm
  | initBang hm => exact False.elim hm
  | unfold hcl _ => exact ⟨_, hcl⟩

private theorem impAdd_ev_unfold {Var : Type u}
    {σ : State Var} {m : Expr Var} {v : Val}
    (h : UniformProof (impAddProgram Var) ∅ (encodeState σ) (.atom (.ev m v))) :
    ∃ G, ImpAddClause ⟨.ev m v, G⟩ ∧ UniformProof (impAddProgram Var) ∅ (encodeState σ) G := by
  generalize hΔ : encodeState σ = Δ at h
  cases h with
  | init =>
    have hmem : ImpAtom.ev m v ∈ encodeState σ := by
      rw [hΔ]; exact Multiset.mem_singleton_self _
    rcases mem_encodeState_is_var hmem with ⟨_, _, hEq⟩
    simp at hEq
  | initBang hm => exact False.elim hm
  | unfold hcl hsub =>
    subst hΔ
    exact ⟨_, hcl, hsub⟩

/-- Adequacy of the repaired additive encoding `ev` (`main.tex:946–953`):
`σ ⊢ m ⇓ v` iff `⌜σ⌝ ⇒ ev(m, v)`. -/
theorem additive_eval_adequate {Var : Type u} [DecidableEq Var]
    (σ : State Var) (m : Expr Var) (v : Val) :
    Eval σ m v ↔ UniformProof (impAddProgram Var) ∅ (encodeState σ) (.atom (.ev m v)) := by
  constructor
  · intro h
    induction h with
    | var hlook =>
      refine .unfold (.evVar _ _) ?_
      rw [encodeState_eq_cons_erase hlook, ← Multiset.singleton_add]
      exact .tensor .init .top
    | intLit i => exact .unfold (.evInt i) .top
    | boolLit b => exact .unfold (.evBool b) .top
    | add _ _ ih₁ ih₂ =>
      refine .unfold (.evAdd _ _ _ _ _) (.with_ ih₁ (.with_ ih₂ ?_))
      simpa using UniformProof.tensor (P := impAddProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpAddClause.intAdd _ _) .one)) .top
    | sub _ _ ih₁ ih₂ =>
      refine .unfold (.evSub _ _ _ _ _) (.with_ ih₁ (.with_ ih₂ ?_))
      simpa using UniformProof.tensor (P := impAddProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpAddClause.intSub _ _) .one)) .top
    | mul _ _ ih₁ ih₂ =>
      refine .unfold (.evMul _ _ _ _ _) (.with_ ih₁ (.with_ ih₂ ?_))
      simpa using UniformProof.tensor (P := impAddProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpAddClause.intMul _ _) .one)) .top
    | and _ _ ih₁ ih₂ =>
      refine .unfold (.evAnd _ _ _ _ _) (.with_ ih₁ (.with_ ih₂ ?_))
      simpa using UniformProof.tensor (P := impAddProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpAddClause.boolAnd _ _) .one)) .top
    | or _ _ ih₁ ih₂ =>
      refine .unfold (.evOr _ _ _ _ _) (.with_ ih₁ (.with_ ih₂ ?_))
      simpa using UniformProof.tensor (P := impAddProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpAddClause.boolOr _ _) .one)) .top
    | not _ ih =>
      refine .unfold (.evNot _ _ _) (.with_ ih ?_)
      simpa using UniformProof.tensor (P := impAddProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpAddClause.boolNot _) .one)) .top
    | eq _ _ ih₁ ih₂ =>
      refine .unfold (.evEq _ _ _ _ _) (.with_ ih₁ (.with_ ih₂ ?_))
      simpa using UniformProof.tensor (P := impAddProgram Var) (Δ₁ := 0) (Δ₂ := encodeState σ)
        (.bang (.unfold (ImpAddClause.valEq _ _) .one)) .top
  · intro h
    induction m generalizing v with
    | var x =>
      rcases impAdd_ev_unfold h with ⟨_, hcl, hsub⟩
      cases hcl with
      | evVar _ _ =>
        rcases u_tensor_inv hsub with ⟨Δ₁, Δ₂, hsplit, h₁, _⟩
        have h1 := impAdd_var_only h₁
        subst h1
        rcases encodeState_eq_add_var_iff.mp hsplit with ⟨hlook, _⟩
        exact .var hlook
    | intLit i =>
      rcases impAdd_ev_unfold h with ⟨_, hcl, _⟩
      cases hcl; exact .intLit i
    | boolLit b =>
      rcases impAdd_ev_unfold h with ⟨_, hcl, _⟩
      cases hcl; exact .boolLit b
    | add e₁ e₂ ih₁ ih₂ =>
      rcases impAdd_ev_unfold h with ⟨_, hcl, hsub⟩
      cases hcl with
      | evAdd _ _ _ _ _ =>
        rcases u_with_inv hsub with ⟨h₁, h₂₃⟩
        rcases u_with_inv h₂₃ with ⟨h₂, h₃⟩
        rcases impAdd_bang_top_inv h₃ with ⟨_, hclOp⟩
        cases hclOp
        exact .add (ih₁ _ h₁) (ih₂ _ h₂)
    | sub e₁ e₂ ih₁ ih₂ =>
      rcases impAdd_ev_unfold h with ⟨_, hcl, hsub⟩
      cases hcl with
      | evSub _ _ _ _ _ =>
        rcases u_with_inv hsub with ⟨h₁, h₂₃⟩
        rcases u_with_inv h₂₃ with ⟨h₂, h₃⟩
        rcases impAdd_bang_top_inv h₃ with ⟨_, hclOp⟩
        cases hclOp
        exact .sub (ih₁ _ h₁) (ih₂ _ h₂)
    | mul e₁ e₂ ih₁ ih₂ =>
      rcases impAdd_ev_unfold h with ⟨_, hcl, hsub⟩
      cases hcl with
      | evMul _ _ _ _ _ =>
        rcases u_with_inv hsub with ⟨h₁, h₂₃⟩
        rcases u_with_inv h₂₃ with ⟨h₂, h₃⟩
        rcases impAdd_bang_top_inv h₃ with ⟨_, hclOp⟩
        cases hclOp
        exact .mul (ih₁ _ h₁) (ih₂ _ h₂)
    | and e₁ e₂ ih₁ ih₂ =>
      rcases impAdd_ev_unfold h with ⟨_, hcl, hsub⟩
      cases hcl with
      | evAnd _ _ _ _ _ =>
        rcases u_with_inv hsub with ⟨h₁, h₂₃⟩
        rcases u_with_inv h₂₃ with ⟨h₂, h₃⟩
        rcases impAdd_bang_top_inv h₃ with ⟨_, hclOp⟩
        cases hclOp
        exact .and (ih₁ _ h₁) (ih₂ _ h₂)
    | or e₁ e₂ ih₁ ih₂ =>
      rcases impAdd_ev_unfold h with ⟨_, hcl, hsub⟩
      cases hcl with
      | evOr _ _ _ _ _ =>
        rcases u_with_inv hsub with ⟨h₁, h₂₃⟩
        rcases u_with_inv h₂₃ with ⟨h₂, h₃⟩
        rcases impAdd_bang_top_inv h₃ with ⟨_, hclOp⟩
        cases hclOp
        exact .or (ih₁ _ h₁) (ih₂ _ h₂)
    | not e ih =>
      rcases impAdd_ev_unfold h with ⟨_, hcl, hsub⟩
      cases hcl with
      | evNot _ _ _ =>
        rcases u_with_inv hsub with ⟨h₁, h₂⟩
        rcases impAdd_bang_top_inv h₂ with ⟨_, hclOp⟩
        cases hclOp
        exact .not (ih _ h₁)
    | eq e₁ e₂ ih₁ ih₂ =>
      rcases impAdd_ev_unfold h with ⟨_, hcl, hsub⟩
      cases hcl with
      | evEq _ _ _ _ _ =>
        rcases u_with_inv hsub with ⟨h₁, h₂₃⟩
        rcases u_with_inv h₂₃ with ⟨h₂, h₃⟩
        rcases impAdd_bang_top_inv h₃ with ⟨_, hclOp⟩
        cases hclOp
        exact .eq (ih₁ _ h₁) (ih₂ _ h₂)

/-- Literal `main.tex:948–952` additive `ev` program, where the addition clause has bare
`bang(sum(V1, V2, V))` as the third `&`-conjunct without `⊗ ⊤`. -/
inductive ImpAddLiteralClause {Var : Type u} : Clause (ImpAtom Var) → Prop where
  /-- `ev(var x, v) ← var(x, v) ⊗ ⊤` (`main.tex:948`). -/
  | evVar (x : Var) (v : Val) :
      ImpAddLiteralClause ⟨.ev (.var x) v, .tensor (.atom (.var x v)) .top⟩
  /-- `ev(i(n), vi(n)) ← ⊤` (`main.tex:949`). -/
  | evInt (i : ℤ) : ImpAddLiteralClause ⟨.ev (.intLit i) (.vi i), .top⟩
  /-- Literal `main.tex:950–952`: bare `bang(sum)` inside `&` requires an empty linear context. -/
  | evAddLiteral (e₁ e₂ : Expr Var) (n₁ n₂ n : ℤ) :
      ImpAddLiteralClause ⟨.ev (.add e₁ e₂) (.vi n),
        .with_ (.atom (.ev e₁ (.vi n₁)))
          (.with_ (.atom (.ev e₂ (.vi n₂))) (.bang (.atom (.intAdd n₁ n₂ n))))⟩
  /-- Pure addition fact. -/
  | intAdd (n₁ n₂ : ℤ) : ImpAddLiteralClause ⟨.intAdd n₁ n₂ (n₁ + n₂), .one⟩

/-- Grounded Lolli program for the literal `main.tex:948–952` additive encoding. -/
def impAddLiteralProgram (Var : Type u) : Program (ImpAtom Var) :=
  {cl : Clause (ImpAtom Var) | ImpAddLiteralClause cl}

/-- Membership characterization for `impAddLiteralProgram`. -/
theorem mem_impAddLiteralProgram {Var : Type u} {cl : Clause (ImpAtom Var)} :
    cl ∈ impAddLiteralProgram Var ↔ ImpAddLiteralClause cl :=
  Iff.rfl

/-- Counterexample refuting adequacy of the literal additive addition clause at `main.tex:952`:
under the non-empty state `σ = {0 ↦ vi 0}`, `σ ⊢ 1 + 2 ⇓ 3` holds, yet `⌜σ⌝ ⇒ ev(1 + 2, vi 3)`
is unprovable because additive `&` duplicates `⌜σ⌝` into `bang(sum(1, 2, 3))`. -/
theorem additive_eval_literal_inadequate :
    let σ : State ℕ := Finmap.singleton 0 (.vi 0)
    Eval σ (.add (.intLit 1) (.intLit 2)) (.vi 3) ∧
      ¬ UniformProof (impAddLiteralProgram ℕ) ∅ (encodeState σ)
          (.atom (.ev (.add (.intLit 1) (.intLit 2)) (.vi 3))) := by
  dsimp only
  refine ⟨.add (.intLit 1) (.intLit 2), ?_⟩
  intro h
  have hNonEmpty : encodeState (Finmap.singleton 0 (Val.vi 0) : State ℕ) ≠ 0 := by
    intro h0
    have hmem : ImpAtom.var (0 : ℕ) (.vi 0) ∈
        encodeState (Finmap.singleton 0 (Val.vi 0) : State ℕ) :=
      var_mem_encodeState_iff.mpr Finmap.lookup_singleton_eq
    rw [h0] at hmem
    exact Multiset.notMem_zero _ hmem
  generalize hΔ : encodeState (Finmap.singleton 0 (Val.vi 0) : State ℕ) = Δ at h
  cases h with
  | init =>
    have hmem : ImpAtom.ev (.add (.intLit 1) (.intLit 2)) (.vi 3) ∈
        encodeState (Finmap.singleton 0 (Val.vi 0) : State ℕ) := by
      rw [hΔ]; exact Multiset.mem_singleton_self _
    rcases mem_encodeState_is_var hmem with ⟨_, _, hEq⟩
    simp at hEq
  | initBang hm => exact False.elim hm
  | unfold hcl hsub =>
    cases hcl with
    | evAddLiteral _ _ _ _ _ =>
      rcases u_with_inv hsub with ⟨_, h₂₃⟩
      rcases u_with_inv h₂₃ with ⟨_, hbang⟩
      rcases u_bang_inv hbang with ⟨h0, _⟩
      exact hNonEmpty (hΔ.trans h0)

/-- Non-vacuity witness exercising `cps_main_adequate` and `additive_eval_adequate` on a
non-empty state and assignment program (`x := x + 1`). -/
theorem impEncoding_nonvacuity :
    let σ₀ : State ℕ := Finmap.singleton 0 (.vi 0)
    let σ₁ : State ℕ := Finmap.singleton 0 (.vi 1)
    let c : Cmd ℕ := .assign 0 (.add (.var 0) (.intLit 1))
    UniformProof (impCpsProgram ℕ) ∅ (encodeState σ₀) (.atom (.main c [0] σ₁)) ∧
      UniformProof (impAddProgram ℕ) ∅ (encodeState σ₀)
        (.atom (.ev (.add (.var 0) (.intLit 1)) (.vi 1))) := by
  dsimp only
  have hBig := eq_literal_counterexample.2.2.1
  have hNodup : ([0] : List ℕ).Nodup := List.nodup_singleton 0
  have hDom : ∀ x : ℕ, x ∈ ([0] : List ℕ) ↔ x ∈ (Finmap.singleton 0 (Val.vi 0) : State ℕ) := by
    intro x
    simp
  have hMain := (cps_main_adequate hNodup hDom).mp hBig
  have hEval : Eval (Finmap.singleton 0 (Val.vi 0) : State ℕ) (.add (.var 0) (.intLit 1)) (.vi 1) :=
    .add (.var Finmap.lookup_singleton_eq) (.intLit 1)
  exact ⟨hMain, (additive_eval_adequate _ _ _).mp hEval⟩

end Papers.arxiv_2108_01610

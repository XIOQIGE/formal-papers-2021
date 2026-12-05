module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin Stratulat, "E-Cyclist: Implementation
   of an Efficient Validation of FOLID Cyclic Induction Reasoning", arXiv:2109.03235,
   https://arxiv.org/abs/2109.03235, DOI: https://doi.org/10.4204/EPTCS.342.11. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03235.FOLID

import Mathlib.Tactic.FinCases

/-!
# The 2-Hydra Specification and Battle Semantics

This module formalizes the first-order inductive specification and battle semantics of the 2-Hydra
case study from Stratulat, *E-Cyclist: Implementation of an Efficient Validation of FOL_ID Cyclic
Induction Reasoning* (`arXiv:2109.03235`, §"The 2-Hydra case" at `main.tex:339-414`):

1. The first-order language `HydraLang` with constant `0` and unary successor `s`, inductive
   predicates `N` and `p`, and the eight exact production clauses (`main.tex:393-412`).
2. The 2-Hydra winning predicate `Hydra2 : ℕ → ℕ → Prop`, terminal winning positions
   `HydraWinPos`, and Hercules cutting transition relation `HydraCutStep` (`main.tex:342-368`).
3. Equivalence between least-fixed-point satisfaction of `p(x, y)` in `ℕ`, `Hydra2 x y`, and
   Hercules reaching a winning position from `(x, y)` in finitely many cuts.

## Main definitions

* `Papers.arxiv_2109_03235.HydraLang`, `Papers.arxiv_2109_03235.HydraPred`,
  `Papers.arxiv_2109_03235.hydraSystem`: the $\mathrm{FOL}_{\mathrm{ID}}$ specification of `N`
  and `p` (`main.tex:388-414`).
* `Papers.arxiv_2109_03235.Hydra2`, `Papers.arxiv_2109_03235.HydraWinPos`,
  `Papers.arxiv_2109_03235.HydraCutStep`: the 2-Hydra battle rules (`main.tex:342-368`).

## Main results

* `Papers.arxiv_2109_03235.hydra2_iff_hercules_wins`: `Hydra2 x y` holds iff Hercules reaches
  a winning position in finitely many cuts.
* `Papers.arxiv_2109_03235.holds_N_nat`: every natural number satisfies the inductive predicate
  `N` in `ℕ`.
* `Papers.arxiv_2109_03235.holds_p_iff_hydra2`: least-fixed-point satisfaction of `p(x, y)` in
  `ℕ` coincides with `Hydra2 x y`.
-/

public section

namespace Papers.arxiv_2109_03235

open FirstOrder

/-! ### First-Order Language and Inductive System (`main.tex:388-414`) -/

/-- First-order language with constant `0` (arity 0) and unary successor `s` (arity 1). -/
@[expose]
def HydraLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => Unit
    | _ + 2 => Empty
  Relations := fun _ ↦ Empty

/-- Standard `ℕ` interpretation of `HydraLang` (`0 ↦ 0`, `s ↦ Nat.succ`). -/
instance instHydraLangStructureNat : HydraLang.Structure ℕ where
  funMap := fun {n} fn f ↦
    match n, fn, f with
    | 0, _, _ => 0
    | 1, _, f => f 0 + 1
    | _ + 2, fn, _ => Empty.elim fn
  RelMap := fun r _ ↦ Empty.elim r

/-- Variables occurring in the 2-Hydra specification and Figure 1 cyclic pre-proof. -/
inductive HydraVar : Type
  | x | y | x' | y' | z | u
  deriving DecidableEq

/-- Inductive predicate symbols of the 2-Hydra specification: `N` (arity 1) and `p` (arity 2). -/
inductive HydraPred : Type
  | N | p
  deriving DecidableEq

/-- Arity of each predicate in `HydraPred`. -/
abbrev hydraArity : HydraPred → ℕ
  | .N => 1
  | .p => 2

/-- Decidable equality on `HydraLang.Functions n`. -/
instance instDecidableEqHydraLangFunctions (n : ℕ) : DecidableEq (HydraLang.Functions n) := by
  match n with
  | 0 => exact inferInstanceAs (DecidableEq Unit)
  | 1 => exact inferInstanceAs (DecidableEq Unit)
  | _ + 2 => exact fun a _ ↦ Empty.elim a

/-- Decidable equality on `FOAtom HydraLang HydraPred hydraArity HydraVar`. -/
instance instDecidableEqHydraFOAtom :
    DecidableEq (FOAtom HydraLang HydraPred hydraArity HydraVar) := by
  intro a b
  rcases a with ⟨pa, argsA⟩
  rcases b with ⟨pb, argsB⟩
  cases pa <;> cases pb
  · by_cases h : argsA 0 = argsB 0
    · apply isTrue
      congr 1
      funext i
      fin_cases i
      exact h
    · apply isFalse
      intro heq
      cases heq
      exact h rfl
  · exact isFalse (by intro h; cases h)
  · exact isFalse (by intro h; cases h)
  · by_cases h0 : argsA 0 = argsB 0
    · by_cases h1 : argsA 1 = argsB 1
      · apply isTrue
        congr 1
        funext i
        fin_cases i
        · exact h0
        · exact h1
      · apply isFalse
        intro heq
        cases heq
        exact h1 rfl
    · apply isFalse
      intro heq
      cases heq
      exact h0 rfl

/-- Decidable equality on `IndexedAtom HydraLang HydraPred hydraArity HydraVar`. -/
instance instDecidableEqHydraIndexedAtom :
    DecidableEq (IndexedAtom HydraLang HydraPred hydraArity HydraVar) := by
  intro a b
  rcases a with ⟨ia, aa⟩
  rcases b with ⟨ib, ab⟩
  by_cases hi : ia = ib
  · by_cases ha : aa = ab
    · subst hi; subst ha; exact isTrue rfl
    · exact isFalse (fun h ↦ ha (by cases h; rfl))
  · exact isFalse (fun h ↦ hi (by cases h; rfl))

/-- Indexed antecedent atom type for the 2-Hydra specification. -/
abbrev HydraIAA : Type :=
  IndexedAtom HydraLang HydraPred hydraArity HydraVar

/-- Constant term `0` in `HydraLang`. -/
@[expose]
def hZero : HydraLang.Term HydraVar :=
  Language.Term.func (l := 0) () Fin.elim0

/-- Unary successor term `s(t)` in `HydraLang`. -/
@[expose]
def hSucc (t : HydraLang.Term HydraVar) : HydraLang.Term HydraVar :=
  Language.Term.func (l := 1) () ![t]

/-- Variable term in `HydraLang`. -/
@[expose]
def hVar (v : HydraVar) : HydraLang.Term HydraVar :=
  Language.Term.var v

/-- Atom `N(t)`. -/
@[expose]
def atomN (t : HydraLang.Term HydraVar) : FOAtom HydraLang HydraPred hydraArity HydraVar :=
  ⟨.N, ![t]⟩

/-- Atom `p(t₁, t₂)`. -/
@[expose]
def atomP (t₁ t₂ : HydraLang.Term HydraVar) : FOAtom HydraLang HydraPred hydraArity HydraVar :=
  ⟨.p, ![t₁, t₂]⟩

/-- Indexed IAA `N_i(t)`. -/
@[expose]
def iaaN (i : ℕ) (t : HydraLang.Term HydraVar) : HydraIAA :=
  ⟨i, atomN t⟩

/-- Projection equation for the index of `iaaN`. -/
theorem iaaN_idx (i : ℕ) (t : HydraLang.Term HydraVar) : (iaaN i t).idx = i :=
  rfl

/-- Projection equation for the underlying atom of `iaaN`. -/
theorem iaaN_atom (i : ℕ) (t : HydraLang.Term HydraVar) : (iaaN i t).atom = atomN t :=
  rfl

/-- Realization of a variable term `hVar v` in any `HydraLang`-structure `M`. -/
theorem hVar_realize {M : Type*} [HydraLang.Structure M] (ρ : HydraVar → M) (v : HydraVar) :
    (hVar v).realize ρ = ρ v :=
  rfl

/-- Projection equation for the predicate of `atomN`. -/
theorem atomN_pred (t : HydraLang.Term HydraVar) : (atomN t).pred = .N :=
  rfl

/-- The sole argument of `atomN t` is `t`. -/
theorem atomN_args_zero (t : HydraLang.Term HydraVar)
    (i : Fin (hydraArity (atomN t).pred)) :
    (atomN t).args i = t := by
  fin_cases i
  rfl

/-- Substitution into the constant term `hZero` leaves it unchanged. -/
theorem hZero_subst (θ : HydraVar → HydraLang.Term HydraVar) :
    hZero.subst θ = hZero := by
  change Language.Term.func (L := HydraLang) (l := 0) ()
      (fun i ↦ (Fin.elim0 i : HydraLang.Term HydraVar).subst θ) =
    Language.Term.func (L := HydraLang) (l := 0) () Fin.elim0
  congr 1
  funext i
  exact Fin.elim0 i

/-- Substitution distributes over the unary successor `hSucc`. -/
theorem hSucc_subst (θ : HydraVar → HydraLang.Term HydraVar) (t : HydraLang.Term HydraVar) :
    (hSucc t).subst θ = hSucc (t.subst θ) := by
  change Language.Term.func (L := HydraLang) (l := 1) () (fun i ↦ (![t] i).subst θ) =
    Language.Term.func (L := HydraLang) (l := 1) () ![t.subst θ]
  congr 1
  funext i
  fin_cases i
  rfl

/-- Substitution into a variable term `hVar v` evaluates `θ v`. -/
theorem hVar_subst (θ : HydraVar → HydraLang.Term HydraVar) (v : HydraVar) :
    (hVar v).subst θ = θ v :=
  rfl

/-- Substitution distributes over `atomN`. -/
theorem atomN_subst (θ : HydraVar → HydraLang.Term HydraVar) (t : HydraLang.Term HydraVar) :
    (atomN t).subst θ = atomN (t.subst θ) := by
  dsimp only [atomN]
  rw [FOAtom.subst_mk]
  congr 1
  funext i
  fin_cases i
  rfl

/-- Substitution distributes over `atomP`. -/
theorem atomP_subst (θ : HydraVar → HydraLang.Term HydraVar)
    (t₁ t₂ : HydraLang.Term HydraVar) :
    (atomP t₁ t₂).subst θ = atomP (t₁.subst θ) (t₂.subst θ) := by
  dsimp only [atomP]
  rw [FOAtom.subst_mk]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem realize_hZero_nat (ρ : HydraVar → ℕ) : hZero.realize ρ = 0 :=
  rfl

private theorem realize_hSucc_nat (ρ : HydraVar → ℕ) (t : HydraLang.Term HydraVar) :
    (hSucc t).realize ρ = t.realize ρ + 1 :=
  rfl

/-- Production clause `⇒ N(0)` (`main.tex:394`). -/
@[expose]
def clauseN0 : ProductionClause HydraLang HydraPred hydraArity HydraVar :=
  ⟨[], atomN hZero⟩

/-- Production clause `N(x) ⇒ N(s(x))` (`main.tex:395`). -/
@[expose]
def clauseN1 : ProductionClause HydraLang HydraPred hydraArity HydraVar :=
  ⟨[atomN (hVar .x)], atomN (hSucc (hVar .x))⟩

/-- Production clause `⇒ p(0, 0)` (`main.tex:400`). -/
@[expose]
def clauseP0 : ProductionClause HydraLang HydraPred hydraArity HydraVar :=
  ⟨[], atomP hZero hZero⟩

/-- Production clause `⇒ p(s(0), 0)` (`main.tex:401`). -/
@[expose]
def clauseP1 : ProductionClause HydraLang HydraPred hydraArity HydraVar :=
  ⟨[], atomP (hSucc hZero) hZero⟩

/-- Production clause `⇒ p(x, s(0))` (`main.tex:402`). -/
@[expose]
def clauseP2 : ProductionClause HydraLang HydraPred hydraArity HydraVar :=
  ⟨[], atomP (hVar .x) (hSucc hZero)⟩

/-- Production clause `p(x, y) ⇒ p(s(x), s(s(y)))` (`main.tex:409`). -/
@[expose]
def clauseP3 : ProductionClause HydraLang HydraPred hydraArity HydraVar :=
  ⟨[atomP (hVar .x) (hVar .y)], atomP (hSucc (hVar .x)) (hSucc (hSucc (hVar .y)))⟩

/-- Production clause `p(s(y), y) ⇒ p(0, s(s(y)))` (`main.tex:410`). -/
@[expose]
def clauseP4 : ProductionClause HydraLang HydraPred hydraArity HydraVar :=
  ⟨[atomP (hSucc (hVar .y)) (hVar .y)], atomP hZero (hSucc (hSucc (hVar .y)))⟩

/-- Production clause `p(s(x), x) ⇒ p(s(s(x)), 0)` (`main.tex:411`). -/
@[expose]
def clauseP5 : ProductionClause HydraLang HydraPred hydraArity HydraVar :=
  ⟨[atomP (hSucc (hVar .x)) (hVar .x)], atomP (hSucc (hSucc (hVar .x))) hZero⟩

/-- The $\mathrm{FOL}_{\mathrm{ID}}$ inductive system defining `N` and `p` (`main.tex:388-414`). -/
@[expose]
def hydraSystem : InductiveSystem HydraLang HydraPred hydraArity HydraVar :=
  ⟨[clauseN0, clauseN1, clauseP0, clauseP1, clauseP2, clauseP3, clauseP4, clauseP5]⟩

/-- Clause list of `hydraSystem`. -/
theorem hydraSystem_clauses :
    hydraSystem.clauses =
      [clauseN0, clauseN1, clauseP0, clauseP1, clauseP2, clauseP3, clauseP4, clauseP5] :=
  rfl

/-- Body of `clauseN0`. -/
theorem clauseN0_body : clauseN0.body = [] := rfl

/-- Head of `clauseN0`. -/
theorem clauseN0_head : clauseN0.head = atomN hZero := rfl

/-- Realization of the sole head argument of `clauseN0`. -/
theorem clauseN0_head_realize {M : Type*} [HydraLang.Structure M] (η : HydraVar → M)
    (i : Fin (hydraArity clauseN0.head.pred)) :
    (clauseN0.head.args i).realize η = hZero.realize η := by
  fin_cases i
  rfl

/-- Body of `clauseN1`. -/
theorem clauseN1_body : clauseN1.body = [atomN (hVar .x)] := rfl

/-- Head of `clauseN1`. -/
theorem clauseN1_head : clauseN1.head = atomN (hSucc (hVar .x)) := rfl

/-- Realization of the sole head argument of `clauseN1`. -/
theorem clauseN1_head_realize {M : Type*} [HydraLang.Structure M] (η : HydraVar → M)
    (i : Fin (hydraArity clauseN1.head.pred)) :
    (clauseN1.head.args i).realize η = (hSucc (hVar .x)).realize η := by
  fin_cases i
  rfl

/-- Head of `clauseP0`. -/
theorem clauseP0_head : clauseP0.head = atomP hZero hZero := rfl

/-- Head of `clauseP1`. -/
theorem clauseP1_head : clauseP1.head = atomP (hSucc hZero) hZero := rfl

/-- Head of `clauseP2`. -/
theorem clauseP2_head : clauseP2.head = atomP (hVar .x) (hSucc hZero) := rfl

/-- Head of `clauseP3`. -/
theorem clauseP3_head : clauseP3.head = atomP (hSucc (hVar .x)) (hSucc (hSucc (hVar .y))) := rfl

/-- Head of `clauseP4`. -/
theorem clauseP4_head : clauseP4.head = atomP hZero (hSucc (hSucc (hVar .y))) := rfl

/-- Head of `clauseP5`. -/
theorem clauseP5_head : clauseP5.head = atomP (hSucc (hSucc (hVar .x))) hZero := rfl

/-! ### 2-Hydra Battle Semantics (`main.tex:342-368`) -/

/-- The 2-Hydra winning predicate `Hydra2 x y` on `ℕ × ℕ` matching rules (i)–(vi)
(`main.tex:342-368`, `main.tex:399-412`). -/
inductive Hydra2 : ℕ → ℕ → Prop
  /-- Case (i): Hydra has no heads `(0, 0)`. -/
  | zero_zero : Hydra2 0 0
  /-- Case (ii): first neck has length 1 and second head is lost `(1, 0)`. -/
  | one_zero : Hydra2 1 0
  /-- Case (iii): second neck has length 1 `(x, 1)`. -/
  | any_one (x : ℕ) : Hydra2 x 1
  /-- Case (iv): both necks cut by 1 and 2 respectively. -/
  | cut_both {x y : ℕ} : Hydra2 x y → Hydra2 (x + 1) (y + 2)
  /-- Case (v): first head lost, second neck `l ≥ 2` produces `(l - 1, l - 2)`. -/
  | cut_second {y : ℕ} : Hydra2 (y + 1) y → Hydra2 0 (y + 2)
  /-- Case (vi): second head lost, first neck `l ≥ 2` produces `(l - 1, l - 2)`. -/
  | cut_first {x : ℕ} : Hydra2 (x + 1) x → Hydra2 (x + 2) 0

/-- Winning terminal positions where Hercules prevails immediately (`main.tex:345-348`). -/
def HydraWinPos (s : ℕ × ℕ) : Prop :=
  s = (0, 0) ∨ s = (1, 0) ∨ s.2 = 1

/-- Single cutting move by Hercules on the 2-Hydra (`main.tex:361-368`). -/
inductive HydraCutStep : ℕ × ℕ → ℕ × ℕ → Prop
  /-- Case (iv): `(x + 1, y + 2) → (x, y)`. -/
  | cut_both (x y : ℕ) : HydraCutStep (x + 1, y + 2) (x, y)
  /-- Case (v): `(0, y + 2) → (y + 1, y)`. -/
  | cut_second (y : ℕ) : HydraCutStep (0, y + 2) (y + 1, y)
  /-- Case (vi): `(x + 2, 0) → (x + 1, x)`. -/
  | cut_first (x : ℕ) : HydraCutStep (x + 2, 0) (x + 1, x)

/-- `Hydra2 x y` holds iff Hercules can reach a winning position from `(x, y)` in finitely many
cuts (`main.tex:342-368`). -/
theorem hydra2_iff_hercules_wins (x y : ℕ) :
    Hydra2 x y ↔ ∃ s', Relation.ReflTransGen HydraCutStep (x, y) s' ∧ HydraWinPos s' := by
  constructor
  · intro h
    induction h with
    | zero_zero => exact ⟨(0, 0), .refl, Or.inl rfl⟩
    | one_zero => exact ⟨(1, 0), .refl, Or.inr (Or.inl rfl)⟩
    | any_one a => exact ⟨(a, 1), .refl, Or.inr (Or.inr rfl)⟩
    | @cut_both a b _ ih =>
      obtain ⟨s', hreach, hwin⟩ := ih
      exact ⟨s', Relation.ReflTransGen.head (HydraCutStep.cut_both a b) hreach, hwin⟩
    | @cut_second b _ ih =>
      obtain ⟨s', hreach, hwin⟩ := ih
      exact ⟨s', Relation.ReflTransGen.head (HydraCutStep.cut_second b) hreach, hwin⟩
    | @cut_first a _ ih =>
      obtain ⟨s', hreach, hwin⟩ := ih
      exact ⟨s', Relation.ReflTransGen.head (HydraCutStep.cut_first a) hreach, hwin⟩
  · rintro ⟨s', hreach, hwin⟩
    have aux : ∀ s, Relation.ReflTransGen HydraCutStep s s' → HydraWinPos s' → Hydra2 s.1 s.2 := by
      intro s hr hw
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rcases hw with rfl | rfl | h2
        · exact Hydra2.zero_zero
        · exact Hydra2.one_zero
        · rcases s' with ⟨a, b⟩
          dsimp only at h2
          subst h2
          exact Hydra2.any_one a
      | @head s₁ s₂ hstep _ ih =>
        cases hstep with
        | cut_both a b => exact Hydra2.cut_both ih
        | cut_second b => exact Hydra2.cut_second ih
        | cut_first a => exact Hydra2.cut_first ih
    exact aux (x, y) hreach hwin

private theorem holdsAt_cast {h : ℕ} {q : HydraPred} {args₁ args₂ : Fin (hydraArity q) → ℕ}
    (hh : HoldsAt hydraSystem ℕ h q args₁) (heq : ∀ i, args₁ i = args₂ i) :
    HoldsAt hydraSystem ℕ h q args₂ := by
  rwa [show args₁ = args₂ from funext heq] at hh

/-- Every natural number satisfies the inductive predicate `N` in `ℕ`. -/
theorem holds_N_nat (n : ℕ) : Holds hydraSystem ℕ .N ![n] := by
  rw [holds_iff]
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    exact holdsAt_cast
      (HoldsAt.intro (S := hydraSystem) (M := ℕ) (h := 0) clauseN0
        (by simp [hydraSystem]) (fun _ ↦ 0) (by simp [clauseN0]))
      (fun i ↦ by fin_cases i; rfl)
  | succ k ih =>
    obtain ⟨h, hh⟩ := ih
    refine ⟨h + 1, ?_⟩
    exact holdsAt_cast
      (HoldsAt.intro (S := hydraSystem) (M := ℕ) (h := h) clauseN1
        (by simp [hydraSystem]) (fun _ ↦ k) (fun b hb ↦ by
          simp only [clauseN1, List.mem_singleton] at hb
          subst hb
          exact holdsAt_cast hh (fun i ↦ by fin_cases i; rfl)))
      (fun i ↦ by fin_cases i; rfl)

/-- Least-fixed-point satisfaction of `p(x, y)` in `ℕ` coincides with `Hydra2 x y`. -/
theorem holds_p_iff_hydra2 (x y : ℕ) :
    Holds hydraSystem ℕ .p ![x, y] ↔ Hydra2 x y := by
  rw [holds_iff]
  constructor
  · rintro ⟨h, hh⟩
    have aux : ∀ h a b, HoldsAt hydraSystem ℕ h .p ![a, b] → Hydra2 a b := by
      intro h
      induction h with
      | zero => intro a b h0; exact False.elim (not_holdsAt_zero _ _ _ _ h0)
      | succ k ih =>
        intro a b hk
        obtain ⟨hPrev, c, hc, η, hpred, hhEq, hmatch, hbody⟩ := holdsAt_inv hk
        have hPrev_eq : hPrev = k := Nat.succ.inj hhEq.symm
        subst hPrev_eq
        simp only [hydraSystem, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · cases hpred
        · cases hpred
        · dsimp only [clauseP0, atomP] at hmatch
          have ha : 0 = a := by simpa [realize_hZero_nat] using hmatch 0
          have hb : 0 = b := by simpa [realize_hZero_nat] using hmatch 1
          rw [← ha, ← hb]; exact Hydra2.zero_zero
        · dsimp only [clauseP1, atomP] at hmatch
          have ha : 1 = a := by simpa [realize_hSucc_nat, realize_hZero_nat] using hmatch 0
          have hb : 0 = b := by simpa [realize_hZero_nat] using hmatch 1
          rw [← ha, ← hb]; exact Hydra2.one_zero
        · dsimp only [clauseP2, atomP] at hmatch
          have ha : η .x = a := by simpa [hVar] using hmatch 0
          have hb : 1 = b := by simpa [realize_hSucc_nat, realize_hZero_nat] using hmatch 1
          rw [← ha, ← hb]; exact Hydra2.any_one (η .x)
        · dsimp only [clauseP3, atomP] at hmatch
          have ha : η .x + 1 = a := by simpa [realize_hSucc_nat, hVar] using hmatch 0
          have hb : η .y + 2 = b := by simpa [realize_hSucc_nat, hVar] using hmatch 1
          have hsub' : HoldsAt hydraSystem ℕ hPrev .p ![η .x, η .y] :=
            holdsAt_cast (hbody (atomP (hVar .x) (hVar .y)) (by simp [clauseP3]))
              (fun i ↦ by fin_cases i <;> rfl)
          rw [← ha, ← hb]
          exact Hydra2.cut_both (ih (η .x) (η .y) hsub')
        · dsimp only [clauseP4, atomP] at hmatch
          have ha : 0 = a := by simpa [realize_hZero_nat] using hmatch 0
          have hb : η .y + 2 = b := by simpa [realize_hSucc_nat, hVar] using hmatch 1
          have hsub' : HoldsAt hydraSystem ℕ hPrev .p ![η .y + 1, η .y] :=
            holdsAt_cast (hbody (atomP (hSucc (hVar .y)) (hVar .y)) (by simp [clauseP4]))
              (fun i ↦ by fin_cases i <;> rfl)
          rw [← ha, ← hb]
          exact Hydra2.cut_second (ih (η .y + 1) (η .y) hsub')
        · dsimp only [clauseP5, atomP] at hmatch
          have ha : η .x + 2 = a := by simpa [realize_hSucc_nat, hVar] using hmatch 0
          have hb : 0 = b := by simpa [realize_hZero_nat] using hmatch 1
          have hsub' : HoldsAt hydraSystem ℕ hPrev .p ![η .x + 1, η .x] :=
            holdsAt_cast (hbody (atomP (hSucc (hVar .x)) (hVar .x)) (by simp [clauseP5]))
              (fun i ↦ by fin_cases i <;> rfl)
          rw [← ha, ← hb]
          exact Hydra2.cut_first (ih (η .x + 1) (η .x) hsub')
    exact aux h x y hh
  · intro h
    induction h with
    | zero_zero =>
      refine ⟨1, ?_⟩
      exact holdsAt_cast
        (HoldsAt.intro (S := hydraSystem) (M := ℕ) (h := 0) clauseP0
          (by simp [hydraSystem]) (fun _ ↦ 0) (by simp [clauseP0]))
        (fun i ↦ by fin_cases i <;> rfl)
    | one_zero =>
      refine ⟨1, ?_⟩
      exact holdsAt_cast
        (HoldsAt.intro (S := hydraSystem) (M := ℕ) (h := 0) clauseP1
          (by simp [hydraSystem]) (fun _ ↦ 0) (by simp [clauseP1]))
        (fun i ↦ by fin_cases i <;> rfl)
    | any_one a =>
      refine ⟨1, ?_⟩
      exact holdsAt_cast
        (HoldsAt.intro (S := hydraSystem) (M := ℕ) (h := 0) clauseP2
          (by simp [hydraSystem]) (fun _ ↦ a) (by simp [clauseP2]))
        (fun i ↦ by fin_cases i <;> rfl)
    | @cut_both a b _ ih =>
      obtain ⟨h, hh⟩ := ih
      refine ⟨h + 1, ?_⟩
      let η : HydraVar → ℕ := fun v ↦ match v with | .x => a | .y => b | _ => 0
      exact holdsAt_cast
        (HoldsAt.intro (S := hydraSystem) (M := ℕ) (h := h) clauseP3
          (by simp [hydraSystem]) η (fun atom hatom ↦ by
            simp only [clauseP3, List.mem_singleton] at hatom
            subst hatom
            exact holdsAt_cast hh (fun i ↦ by fin_cases i <;> rfl)))
        (fun i ↦ by fin_cases i <;> rfl)
    | @cut_second b _ ih =>
      obtain ⟨h, hh⟩ := ih
      refine ⟨h + 1, ?_⟩
      let η : HydraVar → ℕ := fun _ ↦ b
      exact holdsAt_cast
        (HoldsAt.intro (S := hydraSystem) (M := ℕ) (h := h) clauseP4
          (by simp [hydraSystem]) η (fun atom hatom ↦ by
            simp only [clauseP4, List.mem_singleton] at hatom
            subst hatom
            exact holdsAt_cast hh (fun i ↦ by fin_cases i <;> rfl)))
        (fun i ↦ by fin_cases i <;> rfl)
    | @cut_first a _ ih =>
      obtain ⟨h, hh⟩ := ih
      refine ⟨h + 1, ?_⟩
      let η : HydraVar → ℕ := fun _ ↦ a
      exact holdsAt_cast
        (HoldsAt.intro (S := hydraSystem) (M := ℕ) (h := h) clauseP5
          (by simp [hydraSystem]) η (fun atom hatom ↦ by
            simp only [clauseP5, List.mem_singleton] at hatom
            subst hatom
            exact holdsAt_cast hh (fun i ↦ by fin_cases i <;> rfl)))
        (fun i ↦ by fin_cases i <;> rfl)

end Papers.arxiv_2109_03235

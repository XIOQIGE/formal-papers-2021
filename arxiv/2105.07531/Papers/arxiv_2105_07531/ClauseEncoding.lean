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

public import Papers.arxiv_2105_07531.OrderedTheory
public import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Tactic.Linarith

/-!
# First-Order Clause Encodings & $\gamma$-Inequalities in $\mathsf{TSoS}_\ge$ (§9.1)

This module formalizes the first-order encodings of CNF clauses, literal-value terms, and clause
sums $\gamma(i)$ (`BA-SoS-full-version.tex:3232-3252`) in `arXiv:2105.07531`, proving semantic
faithfulness (`satisfiesStd_cnfSatFormula_iff`) and the provable equivalence in $\mathsf{TSoS}_\ge$
between clause satisfaction and $\gamma(i) \ge 1$ (`tsosGe_gamma_ge_one_of_hasSatLit`,
`tsosGe_hasSatLit_of_gamma_ge_one`). All results are proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2105_07531.clLitValTerm`, `Papers.arxiv_2105_07531.clGammaTerm`: literal-value
  ring term (`X(v)` or `1 - X(v)`) and clause-sum term $\gamma(i)$.
* `Papers.arxiv_2105_07531.clHasSatLit`, `Papers.arxiv_2105_07531.cnfSatFormula`: first-order
  statement in $\mathcal{L}_=^{\mathbb{R}}$ that all clauses of `C(i)` are satisfied by `X`.

## Main results

* `Papers.arxiv_2105_07531.satisfiesStd_cnfSatFormula_iff`: semantic equivalence between
  `SatisfiesStd A α (cnfSatFormula C i)` and `(C (α.ind i)).eval` on Boolean oracles.
* `Papers.arxiv_2105_07531.tsosGe_gamma_ge_one_of_hasSatLit`,
  `Papers.arxiv_2105_07531.tsosGe_hasSatLit_of_gamma_ge_one`: provable equivalence between clause
  satisfaction and $\gamma(i) \ge 1$ in `TSoSGeCtx`.
-/

public section

namespace Papers.arxiv_2105_07531

/-! ### 1. First-Order Encoding of Clauses, $\gamma$-Sums & CNF Satisfaction -/

/-- Variable index of the `q`-th literal in `clAt n idx` (`0` if out of range). -/
@[expose] def clLitVar (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ) (w : Fin 3 → ℕ) : ℕ :=
  if h : w 2 < (clAt (w 0) (w 1)).length then ((clAt (w 0) (w 1))[w 2]).1 else 0

/-- Constant term of the literal value (`0` for positive literal `x_v`, `1` for negative literal
`1 - x_v`). -/
@[expose] def clLitConst (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ) (w : Fin 3 → ℕ) : ℝ :=
  if h : w 2 < (clAt (w 0) (w 1)).length then
    (if ((clAt (w 0) (w 1))[w 2]).2 then 0 else 1)
  else 0

/-- Coefficient of `X(v)` in the literal value (`1` for positive literal `x_v`, `-1` for negative
literal `1 - x_v`). -/
@[expose] def clLitSign (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ) (w : Fin 3 → ℕ) : ℝ :=
  if h : w 2 < (clAt (w 0) (w 1)).length then
    (if ((clAt (w 0) (w 1))[w 2]).2 then 1 else -1)
  else 0

/-- Ring term evaluating the `s_q`-th literal of `clAt s_n s_idx` under the oracle `X`:
`X(v)` for `(v, true)` and `1 - X(v)` for `(v, false)`. -/
@[expose] def clLitValTerm (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    (s_n s_idx s_q : IndTerm) : RingTerm ℝ :=
  .add (.app 3 (clLitConst clAt) ![s_n, s_idx, s_q])
    (.mul (.app 3 (clLitSign clAt) ![s_n, s_idx, s_q])
      (.oracle (.app 3 (clLitVar clAt) ![s_n, s_idx, s_q])))

/-- Clause-sum term $\gamma(i) = \sum_{x_j \in C_i} X(j) + \sum_{\bar{x}_j \in C_i} (1 - X(j))$
from `BA-SoS-full-version.tex:3239-3243`. -/
@[expose] def clGammaTerm (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    (s_n s_idx : IndTerm) : RingTerm ℝ :=
  .bigSum 0 (.app 2 (fun w ↦ (clAt (w 0) (w 1)).length) ![s_n, s_idx])
    (clLitValTerm clAt s_n s_idx (.bvar 0))

/-- Indexed clause lookup in a CNF sequence `C : ℕ → Cslib.Logic.PL.CNF ℕ`. -/
@[expose] def cnfClAt (C : ℕ → Cslib.Logic.PL.CNF ℕ) (n j : ℕ) : Cslib.Logic.PL.Clause ℕ :=
  if h : j < (C n).length then (C n)[j] else []

/-- Formula asserting that clause `clAt s_n s_idx` has at least one literal satisfied by `X`. -/
@[expose] def clHasSatLit (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    (s_n s_idx : IndTerm) : Formula ℝ :=
  .existsInd 1 ((Formula.ltInd (.bvar 0)
      (.app 2 (fun w ↦ (clAt (w 0) (w 1)).length) ![s_n, s_idx])).and
    (.eqRing (clLitValTerm clAt s_n s_idx (.bvar 0)) (.one ℝ)))

/-- First-order statement in $\mathcal{L}_=^{\mathbb{R}}$ asserting that all clauses of `C(i)` are
satisfied by the Boolean assignment given by the oracle `X`
(`BA-SoS-full-version.tex:3232-3233`). -/
@[expose] def cnfSatFormula (C : ℕ → Cslib.Logic.PL.CNF ℕ) (i : ℕ) : Formula ℝ :=
  .forallInd 0 ((Formula.ltInd (.bvar 0)
      (.app 1 (fun u ↦ (C (u 0)).length) ![.fvar i])).imp
    (clHasSatLit (cnfClAt C) (.fvar i) (.bvar 1)))


/-- Syntactic representation of `clLitValTerm`. -/
theorem clLitValTerm_eq_add (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    (s_n s_idx s_q : IndTerm) :
    clLitValTerm clAt s_n s_idx s_q =
      .add (.app 3 (clLitConst clAt) ![s_n, s_idx, s_q])
        (.mul (.app 3 (clLitSign clAt) ![s_n, s_idx, s_q])
          (.oracle (.app 3 (clLitVar clAt) ![s_n, s_idx, s_q]))) := rfl

/-- Syntactic representation of `clGammaTerm`. -/
theorem clGammaTerm_eq_bigSum (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    (s_n s_idx : IndTerm) :
    clGammaTerm clAt s_n s_idx =
      .bigSum 0 (.app 2 (fun w ↦ (clAt (w 0) (w 1)).length) ![s_n, s_idx])
        (clLitValTerm clAt s_n s_idx (.bvar 0)) := rfl

/-- Syntactic representation of `clHasSatLit`. -/
theorem clHasSatLit_eq_existsInd (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    (s_n s_idx : IndTerm) :
    clHasSatLit clAt s_n s_idx =
      .existsInd 1 ((Formula.ltInd (.bvar 0)
          (.app 2 (fun w ↦ (clAt (w 0) (w 1)).length) ![s_n, s_idx])).and
        (.eqRing (clLitValTerm clAt s_n s_idx (.bvar 0)) (.one ℝ))) := rfl

/-- Syntactic representation of `cnfSatFormula`. -/
theorem cnfSatFormula_eq_forallInd (C : ℕ → Cslib.Logic.PL.CNF ℕ) (i : ℕ) :
    cnfSatFormula C i =
      .forallInd 0 ((Formula.ltInd (.bvar 0)
          (.app 1 (fun u ↦ (C (u 0)).length) ![.fvar i])).imp
        (clHasSatLit (cnfClAt C) (.fvar i) (.bvar 1))) := rfl

theorem clLitValTerm_isLCAt (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    {s_n s_idx s_q : IndTerm} {di dr : ℕ}
    (hn : s_n.IsLCAt di) (hidx : s_idx.IsLCAt di) (hq : s_q.IsLCAt di) :
    (clLitValTerm clAt s_n s_idx s_q).IsLCAt di dr := by
  have hargs : ∀ r : Fin 3, (![s_n, s_idx, s_q] r).IsLCAt di := fun r ↦ by
    fin_cases r <;> assumption
  exact ⟨hargs, ⟨hargs, hargs⟩⟩

theorem clGammaTerm_isLCAt (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    {s_n s_idx : IndTerm} {di dr : ℕ} (hn : s_n.IsLCAt di) (hidx : s_idx.IsLCAt di) :
    (clGammaTerm clAt s_n s_idx).IsLCAt di dr := by
  have h2 : ∀ r : Fin 2, (![s_n, s_idx] r).IsLCAt di := fun r ↦ by fin_cases r <;> assumption
  exact ⟨h2, clLitValTerm_isLCAt clAt (hn.isLCAt_mono (Nat.le_succ di))
    (hidx.isLCAt_mono (Nat.le_succ di)) (Nat.zero_lt_succ di)⟩

theorem clLitValTerm_openInd (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    (k : ℕ) (u s_n s_idx s_q : IndTerm) :
    (clLitValTerm clAt s_n s_idx s_q).openInd k u =
      clLitValTerm clAt (s_n.openInd k u) (s_idx.openInd k u) (s_q.openInd k u) := by
  have h3 : (fun r : Fin 3 ↦ (![s_n, s_idx, s_q] r).openInd k u) =
      ![s_n.openInd k u, s_idx.openInd k u, s_q.openInd k u] := by
    funext r; fin_cases r <;> rfl
  simp [clLitValTerm, RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
    RingTerm.openInd_mul, IndTerm.openInd_app, h3]

theorem clHasSatLit_isLC (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    {s_n s_idx : IndTerm} (hn : s_n.IsLC) (hidx : s_idx.IsLC) :
    (clHasSatLit clAt s_n s_idx).IsLC := by
  have h2 : ∀ r : Fin 2, (![s_n, s_idx] r).IsLCAt 1 := fun r ↦ by
    fin_cases r
    · exact IndTerm.isLCAt_of_isLC hn 1
    · exact IndTerm.isLCAt_of_isLC hidx 1
  exact ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one h2, IndTerm.const_isLCAt 1 1⟩,
    ⟨clLitValTerm_isLCAt clAt (hn.isLCAt_mono (Nat.zero_le 1))
      (hidx.isLCAt_mono (Nat.zero_le 1)) Nat.zero_lt_one, RingTerm.const_isLCAt 1 1 0⟩⟩

theorem cnfSatFormula_isLC (C : ℕ → Cslib.Logic.PL.CNF ℕ) (i : ℕ) :
    (cnfSatFormula C i).IsLC := by
  have h1 : ∀ r : Fin 1, (![IndTerm.fvar i] r).IsLCAt 1 := fun r ↦ by fin_cases r; trivial
  have h2 : ∀ r : Fin 2, (![IndTerm.fvar i, .bvar 1] r).IsLCAt 2 := fun r ↦ by
    fin_cases r
    · trivial
    · exact Nat.one_lt_two
  exact ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one h1, IndTerm.const_isLCAt 1 1⟩,
    ⟨⟨IndTerm.binApp_isLCAt _ (Nat.zero_lt_succ 1) h2, IndTerm.const_isLCAt 1 2⟩,
      ⟨clLitValTerm_isLCAt (cnfClAt C) (s_n := .fvar i) trivial Nat.one_lt_two
        (Nat.zero_lt_succ 1), RingTerm.const_isLCAt 1 2 0⟩⟩⟩

private theorem cnfClAt_litVal_eval (C : ℕ → Cslib.Logic.PL.CNF ℕ) (A : ℕ → ℝ)
    {n j q : ℕ} (hj : j < (C n).length) (hq : q < ((C n)[j]).length) :
    clLitConst (cnfClAt C) ![n, j, q] +
      clLitSign (cnfClAt C) ![n, j, q] * A (clLitVar (cnfClAt C) ![n, j, q]) =
      if (((C n)[j])[q]).2 then A (((C n)[j])[q]).1 else 1 - A (((C n)[j])[q]).1 := by
  have hq' : q < (cnfClAt C n j).length := by simp [cnfClAt, hj, hq]
  have hget : (cnfClAt C n j)[q] = ((C n)[j])[q] := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    exact congrArg (·[q]?) (dite_eq_left hj)
  have hc : clLitConst (cnfClAt C) ![n, j, q] =
      if h : q < (cnfClAt C n j).length then (if ((cnfClAt C n j)[q]).2 then 0 else 1) else 0 :=
    rfl
  have hs : clLitSign (cnfClAt C) ![n, j, q] =
      if h : q < (cnfClAt C n j).length then (if ((cnfClAt C n j)[q]).2 then 1 else -1) else 0 :=
    rfl
  have hv : clLitVar (cnfClAt C) ![n, j, q] =
      if h : q < (cnfClAt C n j).length then ((cnfClAt C n j)[q]).1 else 0 := rfl
  rw [hc, hs, hv, dite_eq_left hq', dite_eq_left hq', dite_eq_left hq', hget]
  cases (((C n)[j])[q]).2
  · simp [sub_eq_add_neg]
  · simp

/-- Semantic verification: for any Boolean oracle `A : ℕ → ℝ` (`∀ v, A v * (1 - A v) = 0`),
`SatisfiesStd A α (cnfSatFormula C i)` holds if and only if `(C (α.ind i)).eval` evaluates to
`true` on the Boolean assignment `fun v ↦ decide (A v = 1)`. -/
theorem satisfiesStd_cnfSatFormula_iff (C : ℕ → Cslib.Logic.PL.CNF ℕ) (i : ℕ)
    (A : ℕ → ℝ) (hBool : ∀ v, A v * (1 - A v) = 0) (α : Assignment ℝ) :
    SatisfiesStd A α (cnfSatFormula C i) ↔
      (C (α.ind i)).eval (fun v ↦ decide (A v = 1)) = true := by
  classical
  have hA01 : ∀ v, A v = 0 ∨ A v = 1 := fun v ↦ by
    rcases mul_eq_zero.mp (hBool v) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1).symm
  have hev3 : ∀ j q : ℕ,
      (fun r : Fin 3 ↦ evalIndTermAt α.ind [q, j] (![IndTerm.fvar i, .bvar 1, .bvar 0] r)) =
        ![α.ind i, j, q] := fun _ _ ↦ by
    funext r; fin_cases r <;> rfl
  rw [Cslib.Logic.PL.CNF.eval_eq_true_iff]
  dsimp only [cnfSatFormula, clHasSatLit, Formula.imp_eq_not_or, satisfiesStd_eq_satisfiesAlg,
    satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
    satisfiesAlgAt_or, satisfiesAlgAt_and, satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd,
    satisfiesAlgAt_forallRing, satisfiesAlgAt_existsRing]
  constructor
  · intro hall c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases hall j with hnot | ⟨q, hq_lt_sat, hq_val⟩
    · exfalso
      apply hnot
      simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd, evalIndTermAt_fvar,
        evalIndTermAt_bvar, evalIndTermAt_app, hj]
    · have hq_lt : q < ((C (α.ind i))[j]).length := by
        simp only [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
          IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd, Fin.val_zero,
          Fin.val_one, one_ne_zero, ↓reduceIte, evalIndTermAt_fvar, evalIndTermAt_bvar,
          evalIndTermAt_app, Matrix.cons_val_zero, Matrix.cons_val_one,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, cnfClAt, hj,
          ↓reduceDIte] at hq_lt_sat
        by_contra hge; rw [ite_eq_right hge] at hq_lt_sat; exact Nat.zero_ne_one hq_lt_sat
      rw [Cslib.Logic.PL.Clause.eval_eq_true_iff]
      refine ⟨((C (α.ind i))[j])[q], List.getElem_mem hq_lt, ?_⟩
      simp only [clLitValTerm, RingTerm.one_eq_const, RingTerm.const_eq_app,
        evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_mul,
        evalIndTermAt_app, hev3 j q, Algebra.algebraMap_self, RingHom.id_apply,
        cnfClAt_litVal_eval C A hj hq_lt] at hq_val
      generalize ((C (α.ind i))[j])[q] = lit at hq_val ⊢
      rcases lit with ⟨v, b⟩
      cases b
      · dsimp at hq_val ⊢
        have hv0 : A v = 0 := by linarith
        simp [hv0]
      · dsimp at hq_val ⊢
        simp [hq_val]
  · intro hall j
    refine Classical.or_iff_not_imp_left.mpr fun hnot ↦ ?_
    have hj_sat := not_not.mp hnot
    have hj : j < (C (α.ind i)).length := by
      simp only [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd, evalIndTermAt_fvar,
        evalIndTermAt_bvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero,
        ↓reduceIte, Matrix.cons_val_zero, List.getElem?_cons_zero, Option.getD_some] at hj_sat
      by_contra hge; rw [ite_eq_right hge] at hj_sat; exact Nat.zero_ne_one hj_sat
    obtain ⟨l, hl_mem, hl_ev⟩ :=
      (Cslib.Logic.PL.Clause.eval_eq_true_iff _ _).mp (hall _ (List.getElem_mem hj))
    obtain ⟨q, hq_lt, rfl⟩ := List.mem_iff_getElem.mp hl_mem
    refine ⟨q, ?_, ?_⟩
    · simp [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesAlgAt_eqInd, evalIndTermAt_fvar,
      evalIndTermAt_bvar, evalIndTermAt_app, cnfClAt, hj, hq_lt]
    · simp only [clLitValTerm, RingTerm.one_eq_const, RingTerm.const_eq_app,
      evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_mul,
      evalIndTermAt_app, hev3 j q, Algebra.algebraMap_self, RingHom.id_apply,
      cnfClAt_litVal_eval C A hj hq_lt]
      generalize ((C (α.ind i))[j])[q] = lit at hl_ev ⊢
      rcases lit with ⟨v, b⟩
      cases b
      · dsimp at hl_ev ⊢
        have hne1 : A v ≠ 1 := decide_eq_false_iff_not.mp hl_ev
        rcases hA01 v with hv0 | hv1
        · linarith
        · exact False.elim (hne1 hv1)
      · dsimp at hl_ev ⊢
        exact of_decide_eq_true hl_ev

/-! ### 2. Clause-Sum $\gamma$-Inequalities in `TSoSGeCtx` -/

/-- Every literal-value term takes value `0` or `1` provably in `TSoSCtx Γ`. -/
theorem tsos_clLitValTerm_zero_or_one (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    {Γ : List (Formula ℝ)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) {s_n s_idx s_q : IndTerm}
    (hn : s_n.IsLC) (hidx : s_idx.IsLC) (hq : s_q.IsLC) :
    TSoSCtx Γ ((Formula.eqRing (clLitValTerm clAt s_n s_idx s_q) (.zero ℝ)).or
      (Formula.eqRing (clLitValTerm clAt s_n s_idx s_q) (.one ℝ))) := by
  have hAx : ∀ χ, TSoSAxiomNoRingQ χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have h3 : ∀ r : Fin 3, (![s_n, s_idx, s_q] r).IsLC := fun r ↦ by fin_cases r <;> assumption
  let cTerm : RingTerm ℝ := .app 3 (clLitConst clAt) ![s_n, s_idx, s_q]
  let sgnTerm : RingTerm ℝ := .app 3 (clLitSign clAt) ![s_n, s_idx, s_q]
  let vTerm : IndTerm := .app 3 (clLitVar clAt) ![s_n, s_idx, s_q]
  have hc_lc : cTerm.IsLC := h3
  have hsgn_lc : sgnTerm.IsLC := h3
  have hv_lc : vTerm.IsLC := h3
  have hlit_lc : (clLitValTerm clAt s_n s_idx s_q).IsLC := clLitValTerm_isLCAt clAt hn hidx hq
  have hor_x := tsos_oracle_zero_or_one hΓ hv_lc
  refine CtxNoRingQ.or_elim hAx hor_x ?_ ?_
  · let Δ0 := (Formula.eqRing (.oracle vTerm) (.zero ℝ)) :: Γ
    have hΔ0 : ∀ ψ ∈ Δ0, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨⟨hv_lc, RingTerm.zero_isLC ℝ⟩, hΓ⟩
    have hx0 : TSoSCtx Δ0 (.eqRing (.oracle vTerm) (.zero ℝ)) :=
      CtxNoRingQ.hyp hΔ0 List.mem_cons_self
    have heq_c : TSoSCtx Δ0 (.eqRing (clLitValTerm clAt s_n s_idx s_q) cTerm) :=
      tsos_eqRing_trans
        (tsos_congr_add (tpc_eqRing_refl hΔ0 hc_lc).toTSoSCtx
          (tsos_eqRing_trans
            (tsos_congr_mul (tpc_eqRing_refl hΔ0 hsgn_lc).toTSoSCtx hx0)
            (tpc_mul_zero hΔ0 hsgn_lc).toTSoSCtx))
        (tpc_add_zero hΔ0 hc_lc).toTSoSCtx
    have hc01 : TPCCtx ℝ Δ0
        ((Formula.eqRing cTerm (.zero ℝ)).or (Formula.eqRing cTerm (.one ℝ))) := by
      refine tpcCtx_of_pureIndex_valid hΔ0
        ⟨⟨hc_lc, RingTerm.zero_isLC ℝ⟩, ⟨hc_lc, RingTerm.one_isLC ℝ⟩⟩ rfl rfl fun _ _ ↦ ?_
      dsimp only [cTerm, clLitConst, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
        satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or,
        satisfiesAlgAt_and, satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd,
        satisfiesAlgAt_forallRing, satisfiesAlgAt_existsRing, evalAlgRingAt_fvar,
        evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
        evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum, RingTerm.zero_eq_const,
        RingTerm.one_eq_const, RingTerm.const_eq_app]
      split_ifs <;> simp
    refine CtxNoRingQ.or_elim hAx hc01.toTSoSCtx ?_ ?_
    · let Δ00 := (Formula.eqRing cTerm (.zero ℝ)) :: Δ0
      have hΔ00 : ∀ ψ ∈ Δ00, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨⟨hc_lc, RingTerm.zero_isLC ℝ⟩, hΔ0⟩
      exact CtxNoRingQ.or_inl hAx
        (tsos_eqRing_trans (CtxNoRingQ.weaken hAx (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΔ00 heq_c)
          (CtxNoRingQ.hyp hΔ00 List.mem_cons_self))
        ⟨hlit_lc, RingTerm.one_isLC ℝ⟩
    · let Δ01 := (Formula.eqRing cTerm (.one ℝ)) :: Δ0
      have hΔ01 : ∀ ψ ∈ Δ01, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨⟨hc_lc, RingTerm.one_isLC ℝ⟩, hΔ0⟩
      exact CtxNoRingQ.or_inr hAx ⟨hlit_lc, RingTerm.zero_isLC ℝ⟩
        (tsos_eqRing_trans (CtxNoRingQ.weaken hAx (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΔ01 heq_c)
          (CtxNoRingQ.hyp hΔ01 List.mem_cons_self))
  · let Δ1 := (Formula.eqRing (.oracle vTerm) (.one ℝ)) :: Γ
    have hΔ1 : ∀ ψ ∈ Δ1, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨⟨hv_lc, RingTerm.one_isLC ℝ⟩, hΓ⟩
    have hx1 : TSoSCtx Δ1 (.eqRing (.oracle vTerm) (.one ℝ)) :=
      CtxNoRingQ.hyp hΔ1 List.mem_cons_self
    have heq_cs : TSoSCtx Δ1
        (.eqRing (clLitValTerm clAt s_n s_idx s_q) (.add cTerm sgnTerm)) :=
      tsos_congr_add (tpc_eqRing_refl hΔ1 hc_lc).toTSoSCtx
        (tsos_eqRing_trans
          (tsos_congr_mul (tpc_eqRing_refl hΔ1 hsgn_lc).toTSoSCtx hx1)
          (tpc_mul_one hΔ1 hsgn_lc).toTSoSCtx)
    have hcs01 : TPCCtx ℝ Δ1
        ((Formula.eqRing (.add cTerm sgnTerm) (.zero ℝ)).or
          (Formula.eqRing (.add cTerm sgnTerm) (.one ℝ))) := by
      refine tpcCtx_of_pureIndex_valid hΔ1
        ⟨⟨⟨hc_lc, hsgn_lc⟩, RingTerm.zero_isLC ℝ⟩, ⟨⟨hc_lc, hsgn_lc⟩, RingTerm.one_isLC ℝ⟩⟩
        rfl rfl fun _ _ ↦ ?_
      dsimp only [cTerm, sgnTerm, clLitConst, clLitSign, satisfiesStd_eq_satisfiesAlg,
        satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
        satisfiesAlgAt_or, satisfiesAlgAt_and, satisfiesAlgAt_forallInd,
        satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing, satisfiesAlgAt_existsRing,
        evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app,
        evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum,
        RingTerm.zero_eq_const, RingTerm.one_eq_const, RingTerm.const_eq_app]
      split_ifs <;> simp
    refine CtxNoRingQ.or_elim hAx hcs01.toTSoSCtx ?_ ?_
    · let Δ10 := (Formula.eqRing (.add cTerm sgnTerm) (.zero ℝ)) :: Δ1
      have hΔ10 : ∀ ψ ∈ Δ10, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨⟨⟨hc_lc, hsgn_lc⟩, RingTerm.zero_isLC ℝ⟩, hΔ1⟩
      exact CtxNoRingQ.or_inl hAx
        (tsos_eqRing_trans
          (CtxNoRingQ.weaken hAx (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΔ10 heq_cs)
          (CtxNoRingQ.hyp hΔ10 List.mem_cons_self))
        ⟨hlit_lc, RingTerm.one_isLC ℝ⟩
    · let Δ11 := (Formula.eqRing (.add cTerm sgnTerm) (.one ℝ)) :: Δ1
      have hΔ11 : ∀ ψ ∈ Δ11, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨⟨⟨hc_lc, hsgn_lc⟩, RingTerm.one_isLC ℝ⟩, hΔ1⟩
      exact CtxNoRingQ.or_inr hAx ⟨hlit_lc, RingTerm.zero_isLC ℝ⟩
        (tsos_eqRing_trans
          (CtxNoRingQ.weaken hAx (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΔ11 heq_cs)
          (CtxNoRingQ.hyp hΔ11 List.mem_cons_self))

/-- Every literal-value term is provably $\ge 0$ in `TSoSGeCtx Γ`
(`BA-SoS-full-version.tex:3245`). -/
theorem tsosGe_clLitValTerm_nonneg (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    {Γ : List FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) {s_n s_idx s_q : IndTerm}
    (hn : s_n.IsLC) (hidx : s_idx.IsLC) (hq : s_q.IsLC) :
    TSoSGeCtx Γ (.geRing (clLitValTerm clAt s_n s_idx s_q) (.zero ℝ)) := by
  have hor := TSoSGeCtx.weaken (by simp) hΓ
    ((tsos_clLitValTerm_zero_or_one clAt (Γ := []) (by simp) hn hidx hq).toTSoSGeCtx)
  have hlit_lc : (clLitValTerm clAt s_n s_idx s_q).IsLC := clLitValTerm_isLCAt clAt hn hidx hq
  refine TSoSGeCtx.or_elim hor ?_ ?_
  · let Δ0 := (FormulaGe.eqRing (clLitValTerm clAt s_n s_idx s_q) (.zero ℝ)) :: Γ
    have hΔ0 : ∀ ψ ∈ Δ0, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨⟨hlit_lc, RingTerm.zero_isLC ℝ⟩, hΓ⟩
    exact tsosGe_ge_of_eq (TSoSGeCtx.hyp hΔ0 List.mem_cons_self)
  · let Δ1 := (FormulaGe.eqRing (clLitValTerm clAt s_n s_idx s_q) (.one ℝ)) :: Γ
    have hΔ1 : ∀ ψ ∈ Δ1, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨⟨hlit_lc, RingTerm.one_isLC ℝ⟩, hΓ⟩
    exact tsosGe_ge_trans (tsosGe_ge_of_eq (TSoSGeCtx.hyp hΔ1 List.mem_cons_self))
      (tsosGe_one_ge_zero hΔ1)

/-- If every summand `body(r)` with `r < s_m` vanishes in `TSoSGeCtx Γ`, then the bounded sum
`∑_{r < s_m} body(r)` vanishes in `TSoSGeCtx Γ` (proved by $\Phi_\ge$-induction). -/
theorem tsosGe_bigSum_eq_zero {Γ : List FormulaGe} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {s_m : IndTerm} {body : RingTerm ℝ} (hm : s_m.IsLC) (hb : body.IsLCAt 1 0)
    (avoid : Finset ℕ)
    (hzero : ∀ r : ℕ, r ∉ avoid →
      TSoSGeCtx ((FormulaGe.ltInd (.fvar r) s_m) :: Γ)
        (.eqRing (body.openInd 0 (.fvar r)) (.zero ℝ))) :
    TSoSGeCtx Γ (.eqRing (.bigSum 0 s_m body) (.zero ℝ)) := by
  have hsm_succ : (IndTerm.succ s_m).IsLC := IndTerm.succ_isLC hm
  have hb2 : body.IsLCAt 2 0 := hb.isLCAt_mono (Nat.le_succ 1) le_rfl
  let indBody : FormulaGe :=
    (FormulaGe.ltInd (.bvar 0) (.succ s_m)).imp (.eqRing (.bigSum 0 (.bvar 0) body) (.zero ℝ))
  have hind_lc : indBody.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (hsm_succ.isLCAt_mono (Nat.zero_le 1)),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨Nat.zero_lt_one, hb2⟩, RingTerm.const_isLCAt 0 1 0⟩⟩
  have hind_sos : indBody.IsIndSoS := .or (.pure rfl) (.eqRing _ _)
  let extra := avoid ∪ s_m.freeIndVars ∪ (IndTerm.succ s_m).freeIndVars ∪ body.freeIndVars
  let r := freshVarOfFinset (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hr_ex, hr_Γ⟩ := freshVarOfFinset_notMem_geCtx Γ extra
  have hr_av : r ∉ avoid :=
    fun h ↦ hr_ex (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hr_sm1 : r ∉ (IndTerm.succ s_m).freeIndVars :=
    fun h ↦ hr_ex (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hr_b : r ∉ body.freeIndVars := fun h ↦ hr_ex (Finset.mem_union_right _ h)
  have hr_ind : r ∉ indBody.freeIndVars := by
    intro hmem
    simp only [indBody, FormulaGe.imp_eq_not_or, FormulaGe.ltInd_eq_eqInd,
      IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
      IndTerm.const_eq_app, RingTerm.zero_eq_const, RingTerm.const_eq_app,
      FormulaGe.freeIndVars_eqInd, FormulaGe.freeIndVars_eqRing, FormulaGe.freeIndVars_not,
      FormulaGe.freeIndVars_or, RingTerm.freeIndVars_app, RingTerm.freeIndVars_bigSum,
      IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app, Finset.univ_eq_empty,
      Finset.biUnion_empty, Finset.union_empty, Finset.empty_union] at hmem
    rcases Finset.mem_union.mp hmem with hlt | hb'
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hlt
      by_cases hj0 : j.val = 0
      · simp [hj0, IndTerm.freeIndVars_bvar] at hj
      · simp only [hj0, ↓reduceIte] at hj; exact hr_sm1 hj
    · exact hr_b hb'
  have hop : ∀ u : IndTerm, indBody.openInd 0 u =
      (FormulaGe.ltInd u (.succ s_m)).imp (.eqRing (.bigSum 0 u body) (.zero ℝ)) := by
    intro u
    have hlt_op : (FormulaGe.ltInd (.bvar 0) (.succ s_m)).openInd 0 u = .ltInd u (.succ s_m) := by
      simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
        embedFormula_and, embedFormula_forallInd, embedFormula_existsInd,
        embedFormula_forallRing, embedFormula_existsRing] using congrArg embedFormula
        (openInd_ltInd_bvar0 (R := ℝ) (u := u) hsm_succ)
    change ((FormulaGe.ltInd (.bvar 0) (.succ s_m)).openInd 0 u).not.or _ = _
    rw [hlt_op]
    simp only [FormulaGe.imp_eq_not_or, FormulaGe.openInd_eqRing, RingTerm.openInd_bigSum,
      IndTerm.openInd_bvar, ↓reduceIte, RingTerm.openInd_of_isLCAt hb le_rfl u,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC ℝ) le_rfl u]
  have hbase : TSoSGeCtx Γ (indBody.openInd 0 .zero) := by
    rw [hop .zero]
    refine TSoSGeCtx.imp_intro ?_
    have hΔ0 : ∀ ψ ∈ (FormulaGe.ltInd .zero (.succ s_m)) :: Γ, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨FormulaGe.ltInd_isLC IndTerm.zero_isLC hsm_succ, hΓ⟩
    exact TSoSGeCtx.weaken (by simp) hΔ0
      ((tpc_basic (Γ := []) (by simp) (.bigSum_zero 0 hb)).toTSoSGeCtx)
  have hstep : TSoSGeCtx (indBody.openInd 0 (.fvar r) :: Γ)
      (indBody.openInd 0 (.succ (.fvar r))) := by
    rw [hop (.fvar r), hop (.succ (.fvar r))]
    refine TSoSGeCtx.imp_intro ?_
    let Δ := (FormulaGe.ltInd (.succ (.fvar r)) (.succ s_m)) ::
      ((FormulaGe.ltInd (.fvar r) (.succ s_m)).imp
        (.eqRing (.bigSum 0 (.fvar r) body) (.zero ℝ))) :: Γ
    have hΔ : ∀ ψ ∈ Δ, ψ.IsLC := List.forall_mem_cons.mpr
      ⟨FormulaGe.ltInd_isLC (IndTerm.succ_isLC trivial) hsm_succ,
        List.forall_mem_cons.mpr
          ⟨⟨FormulaGe.ltInd_isLC trivial hsm_succ, ⟨⟨trivial, hb⟩, RingTerm.zero_isLC ℝ⟩⟩, hΓ⟩⟩
    have hboth_imp : TSoSGeCtx Δ
        ((FormulaGe.ltInd (.succ (.fvar r)) (.succ s_m)).imp
          ((FormulaGe.ltInd (.fvar r) (.succ s_m)).and (.ltInd (.fvar r) s_m))) :=
      tsosGeCtx_of_pureIndex_valid hΔ
        ⟨FormulaGe.ltInd_isLC (IndTerm.succ_isLC trivial) hsm_succ,
          ⟨FormulaGe.ltInd_isLC trivial hsm_succ, FormulaGe.ltInd_isLC trivial hm⟩⟩
        rfl rfl fun _ α ↦ by
          simp only [FormulaGe.imp_eq_not_or, FormulaGe.ltInd_eq_eqInd,
            IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
            IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
            satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd, satisfiesGeAt_not,
            satisfiesGeAt_or, satisfiesGeAt_and, evalIndTermAt_fvar, evalIndTermAt_app,
            Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
          refine Classical.or_iff_not_imp_left.mpr fun h ↦ ?_
          have hs := Decidable.not_not.mp h
          have hlt' : α.ind r + 1 < evalIndTermAt α.ind [] s_m + 1 := by
            by_contra hge; rw [ite_eq_right hge] at hs; exact Nat.zero_ne_one hs
          exact ⟨ite_eq_left (by omega), ite_eq_left (by omega)⟩
    have hboth := TSoSGeCtx.mp hboth_imp (TSoSGeCtx.hyp hΔ List.mem_cons_self)
    have hih := TSoSGeCtx.mp
      (TSoSGeCtx.hyp hΔ (List.mem_cons_of_mem _ List.mem_cons_self))
      (TSoSGeCtx.and_left hboth)
    have hz_imp := TSoSGeCtx.weaken
      (fun _ hmem ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)) hΔ
      (TSoSGeCtx.imp_intro (hzero r hr_av))
    have hterm0 := TSoSGeCtx.mp hz_imp (TSoSGeCtx.and_right hboth)
    have hsucc_eq : TSoSGeCtx Δ
        (.eqRing (.bigSum 0 (.succ (.fvar r)) body)
          (.add (.bigSum 0 (.fvar r) body) (body.openInd 0 (.fvar r)))) :=
      TSoSGeCtx.weaken (by simp) hΔ
        ((tpc_basic (Γ := []) (by simp) (.bigSum_succ 0 (s := .fvar r) trivial hb)).toTSoSGeCtx)
    have hadd0 : TSoSGeCtx Δ (.eqRing (.add (.zero ℝ) (.zero ℝ)) (.zero ℝ)) :=
      TSoSGeCtx.weaken (by simp) hΔ
        ((tpc_add_zero (Γ := []) (by simp) (RingTerm.zero_isLC ℝ)).toTSoSGeCtx)
    have hsum_lc : (RingTerm.bigSum 0 (.fvar r) body).IsLC := ⟨trivial, hb⟩
    have hbr_lc : (body.openInd 0 (.fvar r)).IsLC := hb.openInd_isLCAt (u := .fvar r) trivial
    have hcg := TSoSGeCtx.mp
      (TSoSGeCtx.ofFOL hΔ (.congr_add hsum_lc (RingTerm.zero_isLC ℝ)
        hbr_lc (RingTerm.zero_isLC ℝ)))
      (TSoSGeCtx.and_intro hih hterm0)
    exact tsosGe_eqRing_trans hsucc_eq (tsosGe_eqRing_trans hcg hadd0)
  have hres := TSoSGeCtx.ind_on r hind_lc hind_sos hm hr_Γ hr_ind hbase hstep
  rw [hop s_m] at hres
  have hsm_lt : TSoSGeCtx Γ (.ltInd s_m (.succ s_m)) :=
    tsosGeCtx_of_pureIndex_valid hΓ (FormulaGe.ltInd_isLC hm hsm_succ) rfl rfl fun _ _ ↦ by
      simp only [FormulaGe.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one,
        IndTerm.add_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
        IndTerm.const_eq_app, satisfiesStdGe_eq_at_nil, satisfiesGeAt_eqInd,
        evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
      exact ite_eq_left (Nat.lt_succ_self _)
  exact TSoSGeCtx.mp hres hsm_lt

/-- Forward direction of the $\gamma$-characterization (`BA-SoS-full-version.tex:3246-3248`):
if some literal in `clAt s_n s_idx` evaluates to `1`, then $\gamma \ge 1$ in `TSoSGeCtx`. -/
theorem tsosGe_gamma_ge_one_of_hasSatLit (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    {Γ : List FormulaGe} {s_n s_idx : IndTerm} (hn : s_n.IsLC) (hidx : s_idx.IsLC)
    (hsat : TSoSGeCtx Γ (embedFormula (clHasSatLit clAt s_n s_idx))) :
    TSoSGeCtx Γ (.geRing (clGammaTerm clAt s_n s_idx) (.one ℝ)) := by
  have hΓ := hsat.1
  let lenTerm : IndTerm := .app 2 (fun w ↦ (clAt (w 0) (w 1)).length) ![s_n, s_idx]
  have hlen_lc : lenTerm.IsLC := fun r ↦ by fin_cases r <;> assumption
  let exBody : FormulaGe :=
    (FormulaGe.ltInd (.bvar 0) lenTerm).and
      (.eqRing (clLitValTerm clAt s_n s_idx (.bvar 0)) (.one ℝ))
  have hex_lc : exBody.IsLCAt 1 0 :=
    (embedFormula_isLCAt (clHasSatLit clAt s_n s_idx) 0 0).mpr (clHasSatLit_isLC clAt hn hidx)
  let goal : FormulaGe := .geRing (clGammaTerm clAt s_n s_idx) (.one ℝ)
  let extra := exBody.freeIndVars ∪ goal.freeIndVars
  let q := freshVarOfFinset (extra ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hq_ex, hq_Γ⟩ := freshVarOfFinset_notMem_geCtx Γ extra
  have hq_b : q ∉ exBody.freeIndVars := fun h ↦ hq_ex (Finset.mem_union_left _ h)
  have hq_g : q ∉ goal.freeIndVars := fun h ↦ hq_ex (Finset.mem_union_right _ h)
  refine TSoSGeCtx.existsInd_elim 1 q (body := exBody) hex_lc hq_Γ hq_b hq_g hsat ?_
  have hop_q : exBody.openInd 0 (.fvar q) =
      (FormulaGe.ltInd (.fvar q) lenTerm).and
        (.eqRing (clLitValTerm clAt s_n s_idx (.fvar q)) (.one ℝ)) := by
    have hlt_op : (FormulaGe.ltInd (.bvar 0) lenTerm).openInd 0 (.fvar q) =
        .ltInd (.fvar q) lenTerm := by
      simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
        embedFormula_and, embedFormula_forallInd, embedFormula_existsInd,
        embedFormula_forallRing,
        embedFormula_existsRing] using congrArg embedFormula (openInd_ltInd_bvar0 (R := ℝ) (u :=
            .fvar q)
        hlen_lc)
    dsimp only [exBody, FormulaGe.openInd_eqInd, FormulaGe.openInd_eqRing,
      FormulaGe.openInd_geRing, FormulaGe.openInd_not, FormulaGe.openInd_or,
      FormulaGe.openInd_and, FormulaGe.openInd_forallInd, FormulaGe.openInd_existsInd,
      FormulaGe.openInd_forallRing, FormulaGe.openInd_existsRing]
    rw [hlt_op, clLitValTerm_openInd, hn.openInd_of_isLCAt le_rfl, hidx.openInd_of_isLCAt le_rfl,
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) le_rfl]
    rfl
  rw [hop_q]
  let Δ := ((FormulaGe.ltInd (.fvar q) lenTerm).and
      (.eqRing (clLitValTerm clAt s_n s_idx (.fvar q)) (.one ℝ))) :: Γ
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC := List.forall_mem_cons.mpr
    ⟨⟨FormulaGe.ltInd_isLC trivial hlen_lc,
      ⟨clLitValTerm_isLCAt clAt hn hidx trivial, RingTerm.one_isLC ℝ⟩⟩, hΓ⟩
  have hhyp := TSoSGeCtx.hyp hΔ List.mem_cons_self
  have hq_lt := TSoSGeCtx.and_left hhyp
  have hq_eq1 := TSoSGeCtx.and_right hhyp
  have hlit_body_lc : (clLitValTerm clAt s_n s_idx (.bvar 0)).IsLCAt 1 0 :=
    clLitValTerm_isLCAt clAt (hn.isLCAt_mono (Nat.zero_le 1))
      (hidx.isLCAt_mono (Nat.zero_le 1)) Nat.zero_lt_one
  have hop_lit : ∀ u : IndTerm, (clLitValTerm clAt s_n s_idx (.bvar 0)).openInd 0 u =
      clLitValTerm clAt s_n s_idx u := fun u ↦ by
    rw [clLitValTerm_openInd, hn.openInd_of_isLCAt le_rfl, hidx.openInd_of_isLCAt le_rfl]
    rfl
  have hge_lit := tsosGe_bigSum_ge_term hΔ (s_q := .fvar q) (s_m := lenTerm)
    trivial hlen_lc hlit_body_lc ∅
    (fun r _ ↦ by rw [hop_lit]; exact tsosGe_clLitValTerm_nonneg clAt hΔ hn hidx trivial)
    hq_lt
  rw [hop_lit (.fvar q)] at hge_lit
  exact tsosGe_congr_ge
    (TSoSGeCtx.ofFOL hΔ (.eqRing_refl (clGammaTerm_isLCAt clAt hn hidx))) hq_eq1 hge_lit

/-- Converse direction of the $\gamma$-characterization: if $\gamma \ge 1$ in `TSoSGeCtx`, then at
least one literal in `clAt s_n s_idx` evaluates to `1` (otherwise every literal evaluates to `0`,
so $\gamma = 0 \ge 1$, contradiction). -/
theorem tsosGe_hasSatLit_of_gamma_ge_one (clAt : ℕ → ℕ → Cslib.Logic.PL.Clause ℕ)
    {Γ : List FormulaGe} {s_n s_idx : IndTerm} (hn : s_n.IsLC) (hidx : s_idx.IsLC)
    (hge : TSoSGeCtx Γ (.geRing (clGammaTerm clAt s_n s_idx) (.one ℝ))) :
    TSoSGeCtx Γ (embedFormula (clHasSatLit clAt s_n s_idx)) := by
  have hΓ := hge.1
  let hasLit := embedFormula (clHasSatLit clAt s_n s_idx)
  have hhas_lc : hasLit.IsLC :=
    (embedFormula_isLCAt _ 0 0).mpr (clHasSatLit_isLC clAt hn hidx)
  refine TSoSGeCtx.by_contra ?_
  let Δ := hasLit.not :: Γ
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC := List.forall_mem_cons.mpr ⟨hhas_lc, hΓ⟩
  let lenTerm : IndTerm := .app 2 (fun w ↦ (clAt (w 0) (w 1)).length) ![s_n, s_idx]
  have hlen_lc : lenTerm.IsLC := fun r ↦ by fin_cases r <;> assumption
  have hlit_body_lc : (clLitValTerm clAt s_n s_idx (.bvar 0)).IsLCAt 1 0 :=
    clLitValTerm_isLCAt clAt (hn.isLCAt_mono (Nat.zero_le 1))
      (hidx.isLCAt_mono (Nat.zero_le 1)) Nat.zero_lt_one
  have hop_lit : ∀ u : IndTerm, (clLitValTerm clAt s_n s_idx (.bvar 0)).openInd 0 u =
      clLitValTerm clAt s_n s_idx u := fun u ↦ by
    rw [clLitValTerm_openInd, hn.openInd_of_isLCAt le_rfl, hidx.openInd_of_isLCAt le_rfl]
    rfl
  let exBody : FormulaGe :=
    (FormulaGe.ltInd (.bvar 0) lenTerm).and
      (.eqRing (clLitValTerm clAt s_n s_idx (.bvar 0)) (.one ℝ))
  have hex_body_lc : exBody.IsLCAt 1 0 := hhas_lc
  have hgamma_zero : TSoSGeCtx Δ (.eqRing (clGammaTerm clAt s_n s_idx) (.zero ℝ)) := by
    refine tsosGe_bigSum_eq_zero hΔ hlen_lc hlit_body_lc ∅ fun r _ ↦ ?_
    rw [hop_lit (.fvar r)]
    let Δr := (FormulaGe.ltInd (.fvar r) lenTerm) :: Δ
    have hΔr : ∀ ψ ∈ Δr, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨FormulaGe.ltInd_isLC trivial hlen_lc, hΔ⟩
    have hor := TSoSGeCtx.weaken (by simp) hΔr
      ((tsos_clLitValTerm_zero_or_one clAt (Γ := []) (by simp) hn hidx
        (s_q := .fvar r) trivial).toTSoSGeCtx)
    refine TSoSGeCtx.or_elim hor
      (TSoSGeCtx.hyp (List.forall_mem_cons.mpr
        ⟨⟨clLitValTerm_isLCAt clAt hn hidx trivial, RingTerm.zero_isLC ℝ⟩, hΔr⟩)
        List.mem_cons_self) ?_
    let Δr1 := (FormulaGe.eqRing (clLitValTerm clAt s_n s_idx (.fvar r)) (.one ℝ)) :: Δr
    have hΔr1 : ∀ ψ ∈ Δr1, ψ.IsLC := List.forall_mem_cons.mpr
      ⟨⟨clLitValTerm_isLCAt clAt hn hidx trivial, RingTerm.one_isLC ℝ⟩, hΔr⟩
    have hop_ex : exBody.openInd 0 (.fvar r) =
        (FormulaGe.ltInd (.fvar r) lenTerm).and
          (.eqRing (clLitValTerm clAt s_n s_idx (.fvar r)) (.one ℝ)) := by
      have hlt_op : (FormulaGe.ltInd (.bvar 0) lenTerm).openInd 0 (.fvar r) =
          .ltInd (.fvar r) lenTerm := by
        simpa [embedFormula_eqInd, embedFormula_eqRing, embedFormula_not, embedFormula_or,
          embedFormula_and, embedFormula_forallInd, embedFormula_existsInd,
          embedFormula_forallRing, embedFormula_existsRing] using congrArg embedFormula
          (openInd_ltInd_bvar0 (R := ℝ) (u := .fvar r) hlen_lc)
      dsimp only [exBody, FormulaGe.openInd_eqInd, FormulaGe.openInd_eqRing,
        FormulaGe.openInd_geRing, FormulaGe.openInd_not, FormulaGe.openInd_or,
        FormulaGe.openInd_and, FormulaGe.openInd_forallInd, FormulaGe.openInd_existsInd,
        FormulaGe.openInd_forallRing, FormulaGe.openInd_existsRing]
      rw [hlt_op, hop_lit (.fvar r), RingTerm.openInd_of_isLCAt (RingTerm.one_isLC ℝ) le_rfl]
    have hsat_r : TSoSGeCtx Δr1 hasLit := by
      refine TSoSGeCtx.existsInd_intro 1 (s := .fvar r) (body := exBody) trivial hex_body_lc ?_
      rw [hop_ex]
      exact TSoSGeCtx.and_intro
        (TSoSGeCtx.hyp hΔr1 (List.mem_cons_of_mem _ List.mem_cons_self))
        (TSoSGeCtx.hyp hΔr1 List.mem_cons_self)
    have hnot_sat : TSoSGeCtx Δr1 hasLit.not :=
      TSoSGeCtx.hyp hΔr1
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact TSoSGeCtx.exfalso hsat_r hnot_sat
      ⟨clLitValTerm_isLCAt clAt hn hidx trivial, RingTerm.zero_isLC ℝ⟩
  have h0_ge_1 : TSoSGeCtx Δ (.geRing (.zero ℝ) (.one ℝ)) :=
    tsosGe_congr_ge hgamma_zero (TSoSGeCtx.ofFOL hΔ (.eqRing_refl (RingTerm.one_isLC ℝ)))
      (TSoSGeCtx.weaken (fun _ hm ↦ List.mem_cons_of_mem _ hm) hΔ hge)
  exact TSoSGeCtx.exfalso h0_ge_1 (tsosGe_not_zero_ge_one hΔ) FormulaGe.falsum_isLC

end Papers.arxiv_2105_07531

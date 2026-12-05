module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniy Vodolazskiy, "Discrete Frechet
   distance for closed curves", arXiv:2106.02871, https://arxiv.org/abs/2106.02871. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2106_02871.FreeSpace

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

/-!
# Dead-End Deletion (Algorithm 1) and Path Existence (Lemma 1)

This module formalizes Algorithm 1 (`algTestDelete`, `main.tex:410-430`) and Lemma 1
(`pathExistsLemma`, `main.tex:442-555`) of Evgeniy Vodolazskiy,
*Discrete Frechet distance for closed curves* (`arXiv:2106.02871`), together with the
formalization-note counterexample for the literal `main.tex:263` boundary condition.

## Main definitions

* `GridState`, `initGrid`, `isDeadEnd`, `DeadEndFree`: free-space state `(q, c)` and dead-end
  invariants (`main.tex:374-381`).
* `deleteAux`, `testAux`, `delete`, `deleteList`: executable `TimeM ℕ` formalization of
  Algorithm 1 (`main.tex:410-430`).
* `literalUprightMove`, `literalIsDeadEnd`: the literal `main.tex:263` boundary formula omitting
  `i < 2m` (used for the Formalization Note 1 disproof).

## Main results

* `delete_spec`, `deleteList_spec`: correctness invariants and exact telescoping runtime
  `4 * (st.allowedCard - st'.allowedCard)` for Algorithm 1.
* `pathExists_of_count_pos` (Lemma 1, `pathExistsLemma`): `c > 0` implies the existence of an
  allowed monotone closed path on `D`.
* `count_pos_iff_exists_disjoint_path`: full iff characterization after deleting any list `ps`.
* `pathExistsLemma_false_for_literalUprightMove`: disproof showing that Lemma 1 fails under the
  literal `main.tex:263` formula without `i < 2m`.
-/

public section

open Cslib.Algorithms.Lean

namespace Papers.arxiv_2106_02871

/-! ### Algorithm 1: Dead-End Deletion (`algTestDelete`, `main.tex:410-430`) -/

/-- State of the free-space diagram during Algorithm 1 (`main.tex:374-377`): indicator array
`q : D → {0, 1}` (`allowed : GridPt m n → Bool`) and remaining allowed-point counter `c`. -/
@[ext]
structure GridState (m n : ℕ) where
  /-- Indicator `q(i, j)`: `true` if allowed (`1`), `false` if forbidden (`0`). -/
  allowed : GridPt m n → Bool
  /-- Counter `c` tracking the number of allowed points in `D`. -/
  count : ℕ

/-- Number of allowed points in `st.allowed`. -/
def GridState.allowedCard {m n : ℕ} (st : GridState m n) : ℕ :=
  (Finset.univ.filter fun p : GridPt m n ↦ st.allowed p).card

/-- Counter invariant: `st.count` equals the exact number of allowed points in `D`. -/
def GridState.Valid {m n : ℕ} (st : GridState m n) : Prop :=
  st.count = st.allowedCard

/-- A valid grid state satisfies `st.count = st.allowedCard`. -/
theorem GridState.Valid.count_eq {m n : ℕ} {st : GridState m n} (h : st.Valid) :
    st.count = st.allowedCard :=
  h

/-- Initial state (`main.tex:374-376`): `q(i, j) = 1` for all `(i, j) ∈ D` and `c = 2mn`. -/
def initGrid (m n : ℕ) : GridState m n where
  allowed := fun _ ↦ true
  count := 2 * m * n

/-- Every point of `initGrid m n` is initially allowed. -/
@[simp]
theorem initGrid_allowed (m n : ℕ) (p : GridPt m n) : (initGrid m n).allowed p = true := by
  rfl

/-- `initGrid m n` has initial count `2 * m * n`. -/
@[simp]
theorem initGrid_count (m n : ℕ) : (initGrid m n).count = 2 * m * n := by
  rfl

/-- `initGrid m n` has `allowedCard = 2 * m * n`. -/
@[simp]
theorem initGrid_allowedCard (m n : ℕ) : (initGrid m n).allowedCard = 2 * m * n := by
  simp only [GridState.allowedCard, initGrid, Finset.filter_true, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]

/-- `initGrid m n` satisfies the counter invariant `Valid`. -/
theorem initGrid_valid (m n : ℕ) : (initGrid m n).Valid :=
  (initGrid_allowedCard m n).symm

/-- Boolean check whether `p` is an allowed dead end (all outgoing neighbors are forbidden or
undefined, matching the condition of `test` at `main.tex:420-424`). -/
def isDeadEnd (m n : ℕ) (allowed : GridPt m n → Bool) (p : GridPt m n) : Bool :=
  allowed p &&
    !(match upMove m n p with | some q => allowed q | none => false) &&
    !(match rightMove m n p with | some q => allowed q | none => false) &&
    !(match uprightMove m n p with | some q => allowed q | none => false)

/-- `isDeadEnd` is `false` for allowed points iff they have an allowed outgoing `GridStep`. -/
theorem isDeadEnd_eq_false_iff {m n : ℕ} (allowed : GridPt m n → Bool) (p : GridPt m n) :
    isDeadEnd m n allowed p = false ↔
      (allowed p = true → ∃ q, GridStep m n p q ∧ allowed q = true) := by
  unfold isDeadEnd
  simp only [gridStep_iff]
  cases hallow : allowed p
  · simp
  · cases hup : upMove m n p with
    | none =>
      cases hright : rightMove m n p with
      | none =>
        cases hupright : uprightMove m n p with
        | none => simp
        | some r => cases hr : allowed r <;> simp
      | some q =>
        cases hupright : uprightMove m n p with
        | none => cases hq : allowed q <;> simp [*]
        | some r => cases hq : allowed q <;> cases hr : allowed r <;> simp [*]
    | some u =>
      cases hright : rightMove m n p with
      | none =>
        cases hupright : uprightMove m n p with
        | none => cases hu : allowed u <;> simp [*]
        | some r => cases hu : allowed u <;> cases hr : allowed r <;> simp [*]
      | some q =>
        cases hupright : uprightMove m n p with
        | none => cases hu : allowed u <;> cases hq : allowed q <;> simp [*]
        | some r => cases hu : allowed u <;> cases hq : allowed q <;> cases hr : allowed r <;>
            simp [*]

/-- Dead-end-free predicate: every allowed point has at least one allowed outgoing neighbor. -/
def DeadEndFree (m n : ℕ) (allowed : GridPt m n → Bool) : Prop :=
  ∀ p : GridPt m n, allowed p = true → ∃ q : GridPt m n, GridStep m n p q ∧ allowed q = true

/-- `DeadEndFree` holds iff `isDeadEnd` is `false` everywhere. -/
theorem deadEndFree_iff_forall_not_deadEnd {m n : ℕ} (allowed : GridPt m n → Bool) :
    DeadEndFree m n allowed ↔ ∀ p : GridPt m n, isDeadEnd m n allowed p = false := by
  simp only [DeadEndFree, isDeadEnd_eq_false_iff]

/-- Every point of the full initial grid has an outgoing `GridStep` when `0 < m` and `0 < n`. -/
theorem initGrid_deadEndFree {m n : ℕ} (hn : 0 < n) :
    DeadEndFree m n (initGrid m n).allowed := by
  intro p _
  by_cases hright : p.1.val + 1 < 2 * m
  · exact ⟨(⟨p.1.val + 1, hright⟩, p.2),
      gridStep_of_unrolledStep ((unrolledStep_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl⟩
  · by_cases hup : p.2.val + 1 < n
    · exact ⟨(p.1, ⟨p.2.val + 1, hup⟩),
        gridStep_of_unrolledStep ((unrolledStep_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩)), rfl⟩
    · have hp1 := p.1.isLt
      have hp2 := p.2.isLt
      let c : Fin m := ⟨p.1.val - m, by omega⟩
      refine ⟨(⟨c.val, by have := c.isLt; omega⟩, ⟨0, hn⟩),
        gridStep_wrap_of_unrolledStep (c := c) (hn := hn) ?_, rfl⟩
      rw [unrolledStep_iff]
      exact Or.inl ⟨by dsimp only [c]; omega, by omega⟩

-- Fuel-bounded mutual implementation of `delete` and `test` from Algorithm 1 (`main.tex:410-430`)
-- in `TimeM ℕ`. Each call to `delete` (on an allowed point) and each call to `test` costs `1` tick.
mutual
  /-- Fuel-bounded `delete(i, j)` (`main.tex:412-418`): marks `p` forbidden, decrements `c`,
  and tests `left(p)`, `down(p)`, `downleft(p)`. -/
  def deleteAux {m n : ℕ} : ℕ → GridState m n → GridPt m n → TimeM ℕ (GridState m n)
    | 0, st, _ => pure st
    | fuel + 1, st, p =>
      if st.allowed p then do
        TimeM.tick 1
        let st₁ : GridState m n :=
          ⟨fun x ↦ if x = p then false else st.allowed x, st.count - 1⟩
        let st₂ ← testAux fuel st₁ (leftMove m n p)
        let st₃ ← testAux fuel st₂ (downMove m n p)
        testAux fuel st₃ (downleftMove m n p)
      else
        pure st

  /-- Fuel-bounded `test(i, j)` (`main.tex:419-428`): if `op = some p` is an allowed dead end,
  calls `delete(p)`. -/
  def testAux {m n : ℕ} : ℕ → GridState m n → Option (GridPt m n) → TimeM ℕ (GridState m n)
    | _, st, none => do
      TimeM.tick 1
      pure st
    | fuel, st, some p => do
      TimeM.tick 1
      if isDeadEnd m n st.allowed p then
        deleteAux fuel st p
      else
        pure st
end

/-- **Algorithm 1** (`algTestDelete`, `main.tex:410-430`): delete `p` from `st` and cascade-delete
all resulting dead ends, tracked in `TimeM ℕ`. -/
def delete {m n : ℕ} (st : GridState m n) (p : GridPt m n) : TimeM ℕ (GridState m n) :=
  deleteAux (2 * m * n) st p

/-- Sequentially call `delete` on a list of grid points (as in Lemma 1, Algorithm 2, Lemma 2, and
Algorithm 3), charging `1` tick per loop iteration plus the exact cost of each `delete` call. -/
def deleteList {m n : ℕ} : GridState m n → List (GridPt m n) → TimeM ℕ (GridState m n)
  | st, [] => pure st
  | st, p :: ps => do
    TimeM.tick 1
    let st' ← delete st p
    deleteList st' ps

/-- `deleteList` on the empty list is `pure st`. -/
@[simp]
theorem deleteList_nil {m n : ℕ} (st : GridState m n) :
    deleteList st [] = pure st := by
  rfl

/-- `deleteList` on `p :: ps` returns the state after deleting `p` and then `ps`. -/
@[simp]
theorem deleteList_cons_ret {m n : ℕ} (st : GridState m n) (p : GridPt m n)
    (ps : List (GridPt m n)) :
    (deleteList st (p :: ps)).ret = (deleteList (delete st p).ret ps).ret := by
  simp [deleteList]

/-- `deleteList` on `ps ++ qs` executes `deleteList` on `ps` followed by `qs`. -/
theorem deleteList_append {m n : ℕ} (st : GridState m n) (ps qs : List (GridPt m n)) :
    deleteList st (ps ++ qs) = (deleteList st ps >>= fun st' ↦ deleteList st' qs) := by
  induction ps generalizing st with
  | nil => simp [deleteList]
  | cons p ps ih =>
    simp only [List.cons_append, deleteList, bind_assoc, ih]

/-- Partial dead-end-free invariant outside a finite set `W` of pending points to test. -/
private def DeadEndFreeOutside {m n : ℕ} (allowed : GridPt m n → Bool)
    (W : Finset (GridPt m n)) : Prop :=
  ∀ p : GridPt m n, p ∉ W → isDeadEnd m n allowed p = false

/-- Every grid state has at most `2 * m * n` allowed points. -/
theorem allowedCard_le_total {m n : ℕ} (st : GridState m n) :
    st.allowedCard ≤ 2 * m * n := by
  have h := Finset.card_filter_le (Finset.univ : Finset (GridPt m n)) (fun p ↦ st.allowed p)
  simpa only [GridState.allowedCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h

private lemma allowedCard_erase_eq {m n : ℕ} (st : GridState m n) (p : GridPt m n)
    (hp : st.allowed p = true) :
    (GridState.mk (fun x ↦ if x = p then false else st.allowed x) (st.count - 1)).allowedCard =
      st.allowedCard - 1 := by
  unfold GridState.allowedCard
  have hfilt : (Finset.univ.filter fun x : GridPt m n ↦
      if x = p then false else st.allowed x) =
      (Finset.univ.filter fun x : GridPt m n ↦ st.allowed x).erase p := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hxp : x = p
    · subst hxp; simp
    · simp [hxp]
  rw [hfilt, Finset.card_erase_of_mem (by simp [hp])]

/-- Monotonicity of `allowedCard` under pointwise implication of `allowed`. -/
theorem allowedCard_mono {m n : ℕ} {s₁ s₂ : GridState m n}
    (h : ∀ x, s₁.allowed x = true → s₂.allowed x = true) :
    s₁.allowedCard ≤ s₂.allowedCard := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact h x hx

private lemma deleteAux_and_testAux_spec {m n : ℕ} :
    ∀ fuel : ℕ,
      (∀ (st : GridState m n) (p : GridPt m n), st.allowedCard ≤ fuel →
        let r := deleteAux fuel st p
        (∀ x, r.ret.allowed x = true → st.allowed x = true) ∧
        r.ret.allowed p = false ∧
        (st.Valid → r.ret.Valid) ∧
        (∀ A : GridPt m n → Bool, DeadEndFree m n A →
          (∀ x, A x = true → st.allowed x = true) → A p = false →
          ∀ x, A x = true → r.ret.allowed x = true) ∧
        (∀ W : Finset (GridPt m n), DeadEndFreeOutside st.allowed W →
          DeadEndFreeOutside r.ret.allowed (W.erase p)) ∧
        r.time = 4 * (st.allowedCard - r.ret.allowedCard)) ∧
      (∀ (st : GridState m n) (op : Option (GridPt m n)), st.allowedCard ≤ fuel →
        let r := testAux fuel st op
        (∀ x, r.ret.allowed x = true → st.allowed x = true) ∧
        (st.Valid → r.ret.Valid) ∧
        (∀ A : GridPt m n → Bool, DeadEndFree m n A →
          (∀ x, A x = true → st.allowed x = true) →
          ∀ x, A x = true → r.ret.allowed x = true) ∧
        (∀ W : Finset (GridPt m n), DeadEndFreeOutside st.allowed W →
          DeadEndFreeOutside r.ret.allowed
            (match op with | some q => W.erase q | none => W)) ∧
        r.time = 1 + 4 * (st.allowedCard - r.ret.allowedCard))
  | 0 => by
    constructor
    · intro st p hle
      have hcard0 : st.allowedCard = 0 := Nat.eq_zero_of_le_zero hle
      have hall_false : ∀ x, st.allowed x = false := by
        intro x
        cases hx : st.allowed x with
        | false => rfl
        | true =>
          have hpos : 0 < st.allowedCard := Finset.card_pos.mpr ⟨x, by simp [hx]⟩
          omega
      have hret : (deleteAux 0 st p).ret = st := by simp [deleteAux]
      refine ⟨fun x hx ↦ by rwa [hret] at hx, by rw [hret]; exact hall_false p,
        fun hv ↦ by rwa [hret], fun _ _ hsub _ x hx ↦ by rw [hret]; exact hsub x hx,
        fun W _ q _ ↦ ?_, by simp [deleteAux]⟩
      rw [hret, isDeadEnd_eq_false_iff]
      intro hq
      rw [hall_false q] at hq
      exact Bool.noConfusion hq
    · intro st op hle
      cases op with
      | none =>
        have hret : (testAux 0 st none).ret = st := by simp [testAux]
        refine ⟨fun x hx ↦ by rwa [hret] at hx, fun hv ↦ by rwa [hret],
          fun _ _ hsub x hx ↦ by rw [hret]; exact hsub x hx,
          fun _ hW ↦ by simpa [hret] using hW, by simp [testAux]⟩
      | some p =>
        have hcard0 : st.allowedCard = 0 := Nat.eq_zero_of_le_zero hle
        have hall_false : ∀ x, st.allowed x = false := by
          intro x
          cases hx : st.allowed x with
          | false => rfl
          | true =>
            have hpos : 0 < st.allowedCard := Finset.card_pos.mpr ⟨x, by simp [hx]⟩
            omega
        have hnd : isDeadEnd m n st.allowed p = false := by
          simp [isDeadEnd, hall_false p]
        have hret : (testAux 0 st (some p)).ret = st := by simp [testAux, hnd]
        refine ⟨fun x hx ↦ by rwa [hret] at hx, fun hv ↦ by rwa [hret],
          fun _ _ hsub x hx ↦ by rw [hret]; exact hsub x hx,
          fun W _ q _ ↦ ?_, by simp [testAux, hnd]⟩
        rw [hret, isDeadEnd_eq_false_iff]
        intro hq
        rw [hall_false q] at hq
        exact Bool.noConfusion hq
  | fuel + 1 => by
    have ⟨_, ihTest⟩ := deleteAux_and_testAux_spec (m := m) (n := n) fuel
    have hDel : ∀ (st : GridState m n) (p : GridPt m n), st.allowedCard ≤ fuel + 1 →
        let r := deleteAux (fuel + 1) st p
        (∀ x, r.ret.allowed x = true → st.allowed x = true) ∧
        r.ret.allowed p = false ∧
        (st.Valid → r.ret.Valid) ∧
        (∀ A : GridPt m n → Bool, DeadEndFree m n A →
          (∀ x, A x = true → st.allowed x = true) → A p = false →
          ∀ x, A x = true → r.ret.allowed x = true) ∧
        (∀ W : Finset (GridPt m n), DeadEndFreeOutside st.allowed W →
          DeadEndFreeOutside r.ret.allowed (W.erase p)) ∧
        r.time = 4 * (st.allowedCard - r.ret.allowedCard) := by
      intro st p hle
      by_cases hp : st.allowed p = true
      · let st₁ : GridState m n :=
          ⟨fun x ↦ if x = p then false else st.allowed x, st.count - 1⟩
        have hc1 : st₁.allowedCard = st.allowedCard - 1 := allowedCard_erase_eq st p hp
        have hpos : 0 < st.allowedCard := Finset.card_pos.mpr ⟨p, by simp [hp]⟩
        have hle1 : st₁.allowedCard ≤ fuel := by omega
        have hsub1 : ∀ x, st₁.allowed x = true → st.allowed x = true := by
          intro x hx
          dsimp only [st₁] at hx
          split_ifs at hx
          exact hx
        have hp1 : st₁.allowed p = false := by simp [st₁]
        have hval1 : st.Valid → st₁.Valid := by
          intro hv
          rw [GridState.Valid] at hv ⊢
          rw [hc1, ← hv]
        have hsurv1 : ∀ A : GridPt m n → Bool,
            (∀ x, A x = true → st.allowed x = true) → A p = false →
            ∀ x, A x = true → st₁.allowed x = true := by
          intro A hsub hAp x hx
          dsimp only [st₁]
          split_ifs with hxp
          · subst hxp; rw [hAp] at hx; exact Bool.noConfusion hx
          · exact hsub x hx
        let t1 := testAux fuel st₁ (leftMove m n p)
        have ⟨hmono2, hval2, hsurv2, hdef2, htime2⟩ := ihTest st₁ (leftMove m n p) hle1
        have hc2_le : t1.ret.allowedCard ≤ st₁.allowedCard := allowedCard_mono hmono2
        have hle2 : t1.ret.allowedCard ≤ fuel := hc2_le.trans hle1
        let t2 := testAux fuel t1.ret (downMove m n p)
        have ⟨hmono3, hval3, hsurv3, hdef3, htime3⟩ := ihTest t1.ret (downMove m n p) hle2
        have hc3_le : t2.ret.allowedCard ≤ t1.ret.allowedCard := allowedCard_mono hmono3
        have hle3 : t2.ret.allowedCard ≤ fuel := hc3_le.trans hle2
        let t3 := testAux fuel t2.ret (downleftMove m n p)
        have ⟨hmono4, hval4, hsurv4, hdef4, htime4⟩ := ihTest t2.ret (downleftMove m n p) hle3
        have hc4_le : t3.ret.allowedCard ≤ t2.ret.allowedCard := allowedCard_mono hmono4
        have hret : (deleteAux (fuel + 1) st p).ret = t3.ret := by
          simp only [deleteAux, hp, ↓reduceIte, TimeM.ret_bind, t1, t2, t3, st₁]
        have htime : (deleteAux (fuel + 1) st p).time = 1 + t1.time + t2.time + t3.time := by
          simp only [deleteAux, hp, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, t1, t2, t3, st₁]
          omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rw [hret] at hx
          exact hsub1 x (hmono2 x (hmono3 x (hmono4 x hx)))
        · rw [hret]
          cases hpf : t3.ret.allowed p with
          | false => rfl
          | true =>
            have := hmono2 p (hmono3 p (hmono4 p hpf))
            rw [hp1] at this
            exact Bool.noConfusion this
        · intro hv
          rw [hret]
          exact hval4 (hval3 (hval2 (hval1 hv)))
        · intro A hA hsub hAp x hx
          rw [hret]
          exact hsurv4 A hA (hsurv3 A hA (hsurv2 A hA (hsurv1 A hsub hAp))) x hx
        · intro W hW
          rw [hret]
          let W₁ := match leftMove m n p with | some q => insert q (W.erase p) | none => W.erase p
          let W₂ := match downMove m n p with | some q => insert q W₁ | none => W₁
          let W₃ := match downleftMove m n p with | some q => insert q W₂ | none => W₂
          have hW₃ : DeadEndFreeOutside st₁.allowed W₃ := by
            intro q hq
            rw [isDeadEnd_eq_false_iff]
            intro hq1
            have hqne : q ≠ p := by
              intro heq; subst heq; rw [hp1] at hq1; exact Bool.noConfusion hq1
            have hqnotW : q ∉ W := by
              intro hqW
              have hq_erase : q ∈ W.erase p := Finset.mem_erase.mpr ⟨hqne, hqW⟩
              have hq_W1 : q ∈ W₁ := by
                dsimp only [W₁]; cases leftMove m n p <;> simp [hq_erase]
              have hq_W2 : q ∈ W₂ := by
                dsimp only [W₂]; cases downMove m n p <;> simp [hq_W1]
              have hq_W3 : q ∈ W₃ := by
                dsimp only [W₃]; cases downleftMove m n p <;> simp [hq_W2]
              exact hq hq_W3
            have ⟨w, hw_step, hw_st⟩ := (isDeadEnd_eq_false_iff st.allowed q).mp (hW q hqnotW)
              (hsub1 q hq1)
            have hw_ne_p : w ≠ p := by
              intro hwp
              subst w
              rw [gridStep_iff_pred] at hw_step
              rcases hw_step with hdown | hleft | hdl
              · have hq_W2 : q ∈ W₂ := by
                  dsimp only [W₂]; rw [hdown]; exact Finset.mem_insert_self _ _
                have hq_W3 : q ∈ W₃ := by
                  dsimp only [W₃]; cases downleftMove m n p <;> simp [hq_W2]
                exact hq hq_W3
              · have hq_W1 : q ∈ W₁ := by
                  dsimp only [W₁]; rw [hleft]; exact Finset.mem_insert_self _ _
                have hq_W2 : q ∈ W₂ := by
                  dsimp only [W₂]; cases downMove m n p <;> simp [hq_W1]
                have hq_W3 : q ∈ W₃ := by
                  dsimp only [W₃]; cases downleftMove m n p <;> simp [hq_W2]
                exact hq hq_W3
              · have hq_W3 : q ∈ W₃ := by
                  dsimp only [W₃]; rw [hdl]; exact Finset.mem_insert_self _ _
                exact hq hq_W3
            refine ⟨w, hw_step, ?_⟩
            simp [st₁, hw_ne_p, hw_st]
          have hstep1 := hdef2 W₃ hW₃
          have hstep2 := hdef3 _ hstep1
          have hstep3 := hdef4 _ hstep2
          intro q hq
          apply hstep3 q
          intro hq_in
          have hmem_optErase : ∀ (S : Finset (GridPt m n)) (o : Option (GridPt m n))
              (x : GridPt m n),
              x ∈ (match o with | some a => S.erase a | none => S) ↔ x ∈ S ∧ o ≠ some x := by
            intro S o x; cases o <;> simp [Finset.mem_erase, eq_comm, and_comm]
          have hmem_optInsert : ∀ (S : Finset (GridPt m n)) (o : Option (GridPt m n))
              (x : GridPt m n),
              x ∈ (match o with | some a => insert a S | none => S) ↔ x ∈ S ∨ o = some x := by
            intro S o x; cases o <;> simp [Finset.mem_insert, or_comm, eq_comm]
          have hsub_fin :
              (match downleftMove m n p with
                | some a =>
                  (match downMove m n p with
                    | some b =>
                      (match leftMove m n p with | some c => W₃.erase c | none => W₃).erase b
                    | none => match leftMove m n p with | some c => W₃.erase c | none => W₃).erase a
                | none =>
                  match downMove m n p with
                    | some b =>
                      (match leftMove m n p with | some c => W₃.erase c | none => W₃).erase b
                    | none => match leftMove m n p with | some c => W₃.erase c | none => W₃)
              ⊆ W.erase p := by
            intro x hx
            rw [hmem_optErase, hmem_optErase, hmem_optErase] at hx
            dsimp only [W₃, W₂, W₁] at hx
            rw [hmem_optInsert, hmem_optInsert, hmem_optInsert] at hx
            rcases hx with ⟨⟨⟨((hx | h1) | h2) | h3, hne1⟩, hne2⟩, hne3⟩
            · exact hx
            · exact absurd h1 hne1
            · exact absurd h2 hne2
            · exact absurd h3 hne3
          exact hq (hsub_fin hq_in)
        · change t1.time = 1 + 4 * (st₁.allowedCard - t1.ret.allowedCard) at htime2
          change t2.time = 1 + 4 * (t1.ret.allowedCard - t2.ret.allowedCard) at htime3
          change t3.time = 1 + 4 * (t2.ret.allowedCard - t3.ret.allowedCard) at htime4
          rw [htime, hret, htime2, htime3, htime4]
          omega
      · have hp_false : st.allowed p = false := by
          cases h : st.allowed p with
          | false => rfl
          | true => exact absurd h hp
        refine ⟨fun _ h ↦ by simpa [deleteAux, hp_false] using h,
          by simp [deleteAux, hp_false],
          fun hv ↦ by simpa [deleteAux, hp_false] using hv,
          fun _ _ hsub _ x hx ↦ by simpa [deleteAux, hp_false] using hsub x hx,
          fun W hW q hq ↦ ?_,
          by simp [deleteAux, hp_false]⟩
        simp only [deleteAux, hp_false, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
        by_cases hqp : q = p
        · subst hqp; simp [isDeadEnd, hp_false]
        · exact hW q (fun hqW ↦ hq (Finset.mem_erase.mpr ⟨hqp, hqW⟩))
    refine ⟨hDel, ?_⟩
    intro st op hle
    cases op with
    | none =>
      have hret : (testAux (fuel + 1) st none).ret = st := by simp [testAux]
      refine ⟨fun x hx ↦ by rwa [hret] at hx, fun hv ↦ by rwa [hret],
        fun _ _ hsub x hx ↦ by rw [hret]; exact hsub x hx,
        fun _ hW ↦ by simpa [hret] using hW, by simp [testAux]⟩
    | some p =>
      by_cases hd : isDeadEnd m n st.allowed p = true
      · have hAp_false : ∀ A : GridPt m n → Bool, DeadEndFree m n A →
            (∀ x, A x = true → st.allowed x = true) → A p = false := by
          intro A hA hsub
          cases hAp : A p with
          | false => rfl
          | true =>
            obtain ⟨q, hstep, hAq⟩ := hA p hAp
            have hnd : isDeadEnd m n st.allowed p = false :=
              (isDeadEnd_eq_false_iff st.allowed p).mpr fun _ ↦ ⟨q, hstep, hsub q hAq⟩
            rw [hd] at hnd
            exact Bool.noConfusion hnd
        have ⟨hmono, _, hval, hsurv, hdef, htime⟩ := hDel st p hle
        refine ⟨fun x hx ↦ hmono x (by simpa [testAux, hd] using hx),
          fun hv ↦ by simpa [testAux, hd] using hval hv,
          fun A hA hsub x hx ↦ by
            simpa [testAux, hd] using hsurv A hA hsub (hAp_false A hA hsub) x hx,
          fun W hW ↦ by simpa [testAux, hd] using hdef W hW,
          by simpa [testAux, hd] using htime⟩
      · have hd_false : isDeadEnd m n st.allowed p = false := by
          cases h : isDeadEnd m n st.allowed p with
          | false => rfl
          | true => exact absurd h hd
        refine ⟨fun _ h ↦ by simpa [testAux, hd_false] using h,
          fun hv ↦ by simpa [testAux, hd_false] using hv,
          fun _ _ hsub x hx ↦ by simpa [testAux, hd_false] using hsub x hx,
          fun W hW q hq ↦ ?_,
          by simp [testAux, hd_false]⟩
        simp only [testAux, hd_false, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
          TimeM.ret_pure]
        by_cases hqp : q = p
        · subst hqp; exact hd_false
        · exact hW q (fun hqW ↦ hq (Finset.mem_erase.mpr ⟨hqp, hqW⟩))

/-- Full specification of `delete st p` (Algorithm 1): monotonicity, forbidding `p`, counter
validity, preservation of every dead-end-free subset avoiding `p`, preservation of `DeadEndFree`,
and exact telescoping time `4 * (st.allowedCard - st'.allowedCard)`. -/
theorem delete_spec {m n : ℕ} (st : GridState m n) (p : GridPt m n) :
    let r := delete st p
    (∀ x, r.ret.allowed x = true → st.allowed x = true) ∧
    r.ret.allowed p = false ∧
    (st.Valid → r.ret.Valid) ∧
    (∀ A : GridPt m n → Bool, DeadEndFree m n A →
      (∀ x, A x = true → st.allowed x = true) → A p = false →
      ∀ x, A x = true → r.ret.allowed x = true) ∧
    (DeadEndFree m n st.allowed → DeadEndFree m n r.ret.allowed) ∧
    r.time = 4 * (st.allowedCard - r.ret.allowedCard) := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ :=
    (deleteAux_and_testAux_spec (m := m) (n := n) (2 * m * n)).1 st p (allowedCard_le_total st)
  refine ⟨h1, h2, h3, h4, fun hdef ↦ ?_, h6⟩
  rw [deadEndFree_iff_forall_not_deadEnd] at hdef ⊢
  have h5' := h5 ∅ (fun q _ ↦ hdef q)
  intro q
  exact h5' q (by simp)

/-- Full specification of `deleteList st ps` over any sequence of `delete` calls. -/
theorem deleteList_spec {m n : ℕ} (st : GridState m n) (ps : List (GridPt m n)) :
    let r := deleteList st ps
    (∀ x, r.ret.allowed x = true → st.allowed x = true) ∧
    (∀ p ∈ ps, r.ret.allowed p = false) ∧
    (st.Valid → r.ret.Valid) ∧
    (∀ A : GridPt m n → Bool, DeadEndFree m n A →
      (∀ x, A x = true → st.allowed x = true) → (∀ p ∈ ps, A p = false) →
      ∀ x, A x = true → r.ret.allowed x = true) ∧
    (DeadEndFree m n st.allowed → DeadEndFree m n r.ret.allowed) ∧
    r.time = ps.length + 4 * (st.allowedCard - r.ret.allowedCard) := by
  induction ps generalizing st with
  | nil =>
    exact ⟨fun _ h ↦ h, fun _ h ↦ absurd h (List.not_mem_nil), fun hv ↦ hv,
      fun _ _ hsub _ x hx ↦ hsub x hx, fun h ↦ h, by simp [deleteList]⟩
  | cons p ps ih =>
    have ⟨d1, d2, d3, d4, d5, d6⟩ := delete_spec st p
    let st₁ := (delete st p).ret
    have ⟨i1, i2, i3, i4, i5, i6⟩ := ih st₁
    have hc1 : st₁.allowedCard ≤ st.allowedCard := allowedCard_mono d1
    have hc2 : (deleteList st₁ ps).ret.allowedCard ≤ st₁.allowedCard := allowedCard_mono i1
    have hret : (deleteList st (p :: ps)).ret = (deleteList st₁ ps).ret := by
      simp [deleteList, st₁]
    have htime : (deleteList st (p :: ps)).time =
        1 + (delete st p).time + (deleteList st₁ ps).time := by
      simp only [deleteList, TimeM.time_bind, TimeM.time_tick, st₁]
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hret] at hx
      exact d1 x (i1 x hx)
    · intro q hq
      rw [hret]
      rcases List.mem_cons.mp hq with rfl | hq'
      · cases hallow : (deleteList st₁ ps).ret.allowed q with
        | false => rfl
        | true =>
          have := i1 q hallow
          rw [d2] at this
          exact Bool.noConfusion this
      · exact i2 q hq'
    · intro hv
      rw [hret]
      exact i3 (d3 hv)
    · intro A hA hsub hnone x hx
      rw [hret]
      exact i4 A hA (d4 A hA hsub (hnone p List.mem_cons_self))
        (fun q hq ↦ hnone q (List.mem_cons_of_mem p hq)) x hx
    · intro hdef
      rw [hret]
      exact i5 (d5 hdef)
    · have hd6 : (delete st p).time = 4 * (st.allowedCard - st₁.allowedCard) := d6
      rw [htime, hret, hd6, i6, List.length_cons]
      omega

/-! ### Lemma 1 (`pathExistsLemma`, `main.tex:442-555`) -/

/-- A monotone path from `(start, 0)` (`start < m`) to `(endCol + m, n)` whose grid vertices are
all allowed in `allowed`. -/
private structure BottomToTopPath (m n : ℕ) (allowed : GridPt m n → Bool) where
  pts : List (GridPt m n)
  nonempty : pts ≠ []
  head_fst_lt : (pts.head nonempty).1.val < m
  head_snd_eq : (pts.head nonempty).2.val = 0
  endCol : Fin m
  isChain : pts.IsChain (fun p q ↦ UnrolledStep (p.1.val, p.2.val) (q.1.val, q.2.val))
  wrapStep : UnrolledStep
    ((pts.getLast nonempty).1.val, (pts.getLast nonempty).2.val)
    (endCol.val + m, n)
  allAllowed : ∀ p ∈ pts, allowed p = true

/-- Step 1 of Lemma 1 (`main.tex:542-543`): if `allowed` is `DeadEndFree` and nonempty, then
there exists an allowed point `(i₀, 0)` with `i₀ < m`. -/
private lemma exists_allowed_bottom {m n : ℕ} {allowed : GridPt m n → Bool}
    (hdef : DeadEndFree m n allowed) (hne : ∃ p : GridPt m n, allowed p = true) :
    ∃ i₀ : Fin m, ∃ hn : 0 < n,
      allowed (⟨i₀.val, by have := i₀.isLt; omega⟩, ⟨0, hn⟩) = true := by
  classical
  have hS_ne : (Finset.univ.filter fun p : GridPt m n ↦ allowed p = true).Nonempty := by
    rcases hne with ⟨p, hp⟩
    exact ⟨p, by simp [hp]⟩
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image
    (Finset.univ.filter fun p : GridPt m n ↦ allowed p = true)
    (fun p : GridPt m n ↦ p.1.val + p.2.val) hS_ne
  have hp_allow : allowed p = true := by simpa using hp_mem
  have hn : 0 < n := Nat.zero_lt_of_lt p.2.isLt
  obtain ⟨q, hstep, hq_allow⟩ := hdef p hp_allow
  have hq_mem : q ∈ Finset.univ.filter (fun p : GridPt m n ↦ allowed p = true) := by
    simp [hq_allow]
  have hle := hp_max q hq_mem
  rcases gridStep_unrolled_or_wrap hstep with hu | ⟨endCol, hn', hqeq, _⟩
  · have hlt := hu.sum_lt
    omega
  · subst hqeq
    exact ⟨endCol, hn', hq_allow⟩

/-- Step 2 of Lemma 1 (`main.tex:544-545`): from any allowed point `(i, 0)` with `i < m` in a
`DeadEndFree` grid, there is an allowed `BottomToTopPath` reaching some allowed `(i', 0)` with
`i' < m`. -/
private lemma exists_bottomToTopPath_from {m n : ℕ} {allowed : GridPt m n → Bool}
    (hdef : DeadEndFree m n allowed) (hn : 0 < n) (i : Fin m)
    (hi : allowed (⟨i.val, by have := i.isLt; omega⟩, ⟨0, hn⟩) = true) :
    ∃ P : BottomToTopPath m n allowed,
      (P.pts.head P.nonempty).1.val = i.val ∧
      allowed (⟨P.endCol.val, by have := P.endCol.isLt; omega⟩, ⟨0, hn⟩) = true := by
  have haux : ∀ k (p : GridPt m n), 2 * m + n - (p.1.val + p.2.val) ≤ k →
      allowed p = true →
      ∃ (pts : List (GridPt m n)) (hne : pts ≠ []) (endCol : Fin m),
        pts.head hne = p ∧
        pts.IsChain (fun a b ↦ UnrolledStep (a.1.val, a.2.val) (b.1.val, b.2.val)) ∧
        UnrolledStep ((pts.getLast hne).1.val, (pts.getLast hne).2.val) (endCol.val + m, n) ∧
        (∀ x ∈ pts, allowed x = true) ∧
        allowed (⟨endCol.val, by have := endCol.isLt; omega⟩, ⟨0, hn⟩) = true := by
    intro k
    induction k with
    | zero =>
      intro p hle _
      have := p.1.isLt; have := p.2.isLt; omega
    | succ k ih =>
      intro p hle hp
      obtain ⟨q, hstep, hq⟩ := hdef p hp
      rcases gridStep_unrolled_or_wrap hstep with hu | ⟨endCol, _, hqeq, hwr⟩
      · have hlt := hu.sum_lt
        obtain ⟨pts, hne, endCol, hhd, hch, hwr, hall, hend⟩ := ih q (by omega) hq
        refine ⟨p :: pts, List.cons_ne_nil _ _, endCol, rfl, ?_, ?_, ?_, hend⟩
        · rw [List.isChain_cons]
          refine ⟨?_, hch⟩
          intro y hy
          rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq] at hy
          rw [← hy, hhd]
          exact hu
        · simpa [List.getLast_cons hne] using hwr
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hp
          · exact hall x hx'
      · subst hqeq
        refine ⟨[p], List.cons_ne_nil _ _, endCol, rfl, List.isChain_singleton _,
          by simpa [List.getLast_singleton] using hwr,
          fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact hp, hq⟩
  let p₀ : GridPt m n := (⟨i.val, by have := i.isLt; omega⟩, ⟨0, hn⟩)
  obtain ⟨pts, hne, endCol, hhd, hch, hwr, hall, hend⟩ := haux (2 * m + n) p₀ (by omega) hi
  refine ⟨⟨pts, hne, by rw [hhd]; exact i.isLt, by rw [hhd], endCol, hch, hwr, hall⟩,
    by rw [hhd], hend⟩

/-- Helper: in any `UnrolledStep`-chain on `ℕ × ℕ`, if `(a, y)` and `(b, y)` belong to the chain
with `a ≤ c ≤ b`, then `(c, y)` also belongs to the chain (horizontal row contiguity). -/
private lemma mem_of_row_between {l : List (ℕ × ℕ)} (hch : l.IsChain UnrolledStep)
    {a b c y : ℕ} (ha : (a, y) ∈ l) (hb : (b, y) ∈ l) (hac : a ≤ c) (hcb : c ≤ b) :
    (c, y) ∈ l := by
  have hmono_x : ∀ i j (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i].1 ≤ l[j].1 := by
    intro i j hi hj hij
    have hp : l.Pairwise (fun u v : ℕ × ℕ ↦ u.1 ≤ v.1) :=
      List.isChain_iff_pairwise.mp
        (hch.imp fun _ _ h ↦ by
          rw [unrolledStep_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt
  have hmono_y : ∀ i j (hi : i < l.length) (hj : j < l.length), i ≤ j → l[i].2 ≤ l[j].2 := by
    intro i j hi hj hij
    have hp : l.Pairwise (fun u v : ℕ × ℕ ↦ u.2 ≤ v.2) :=
      List.isChain_iff_pairwise.mp
        (hch.imp fun _ _ h ↦ by
          rw [unrolledStep_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt
  obtain ⟨ia, hia, hgeta⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨ib, hib, hgetb⟩ := List.mem_iff_getElem.mp hb
  have hiab : ia ≤ ib := by
    by_contra hlt
    have hstep_sum : ∀ i j (hi : i < l.length) (hj : j < l.length), i < j →
        l[i].1 + l[i].2 < l[j].1 + l[j].2 := by
      intro i j hi hj hij
      exact List.pairwise_iff_getElem.mp
        (List.isChain_iff_pairwise.mp (hch.imp fun _ _ h ↦ h.sum_lt)) i j hi hj hij
    have hsum := hstep_sum ib ia hib hia (by omega)
    rw [hgeta, hgetb] at hsum
    omega
  have hdirect : ∀ d (hd : ia + d ≤ ib), l[ia + d]'(by omega) = (a + d, y) := by
    intro d
    induction d with
    | zero => intro _; simpa using hgeta
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have h1 : ia + d + 1 < l.length := by omega
      have hs := (unrolledStep_iff _ _).mp (List.isChain_iff_getElem.mp hch (ia + d) h1)
      have hy_lo' := hmono_y ia (ia + d + 1) hia h1 (by omega)
      have hy_hi' := hmono_y (ia + d + 1) ib h1 hib (by omega)
      rw [hgeta] at hy_lo'
      rw [hgetb] at hy_hi'
      rw [hprev] at hs
      rcases hs with ⟨_, h2⟩ | ⟨h1', h2'⟩ | ⟨_, h2⟩
      · omega
      · exact Prod.ext (by dsimp only at h1'; omega) (by dsimp only at h2'; omega)
      · omega
  have hdiff : c - a ≤ ib - ia := by
    have hlast := hdirect (ib - ia) (by omega)
    have hidx : ia + (ib - ia) = ib := by omega
    have hval : l[ib]'hib = (a + (ib - ia), y) := by simpa [hidx] using hlast
    rw [hgetb] at hval
    have hxeq := congrArg Prod.fst hval
    dsimp only at hxeq
    omega
  have hc_eq : l[ia + (c - a)]'(by omega) = (c, y) := by
    have h := hdirect (c - a) (by omega)
    rw [show a + (c - a) = c by omega] at h
    exact h
  rw [← hc_eq]
  exact List.getElem_mem (by omega)

/-- Discrete crossing lemma (`main.tex:550-554`): if two `BottomToTopPath`s swap horizontal order
from bottom (`P.start < Q.start`) to top (`Q.endCol < P.endCol`), they share a grid point in `D`. -/
private lemma exists_common_vertex_of_crossing {m n : ℕ} {allowed : GridPt m n → Bool}
    (P Q : BottomToTopPath m n allowed)
    (hstart : (P.pts.head P.nonempty).1.val < (Q.pts.head Q.nonempty).1.val)
    (hend : Q.endCol.val < P.endCol.val) :
    ∃ v : GridPt m n, v ∈ P.pts ∧ v ∈ Q.pts := by
  let P' : List (ℕ × ℕ) :=
    P.pts.map (fun p ↦ (p.1.val, p.2.val)) ++ [(P.endCol.val + m, n)]
  let Q' : List (ℕ × ℕ) :=
    Q.pts.map (fun p ↦ (p.1.val, p.2.val)) ++ [(Q.endCol.val + m, n)]
  have hP'_ch : P'.IsChain UnrolledStep := by
    rw [List.isChain_append]
    refine ⟨List.isChain_map (fun p : GridPt m n ↦ (p.1.val, p.2.val)) |>.mpr P.isChain,
      List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
    have hne : P.pts.map (fun p : GridPt m n ↦ (p.1.val, p.2.val)) ≠ [] := by simp [P.nonempty]
    rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    rw [List.getLast_map]
    exact P.wrapStep
  have hQ'_ch : Q'.IsChain UnrolledStep := by
    rw [List.isChain_append]
    refine ⟨List.isChain_map (fun p : GridPt m n ↦ (p.1.val, p.2.val)) |>.mpr Q.isChain,
      List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
    have hne : Q.pts.map (fun p : GridPt m n ↦ (p.1.val, p.2.val)) ≠ [] := by simp [Q.nonempty]
    rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    rw [List.getLast_map]
    exact Q.wrapStep
  by_contra hdisj_grid
  have hdisj : ∀ u, u ∈ P' → u ∉ Q' := by
    intro u huP huQ
    simp only [P', Q', List.mem_append, List.mem_map, List.mem_singleton] at huP huQ
    rcases huP with ⟨p, hp, rfl⟩ | rfl
    · rcases huQ with ⟨q, hq, heq⟩ | heq
      · have hpq : p = q := Prod.ext (Fin.ext (congrArg Prod.fst heq).symm)
          (Fin.ext (congrArg Prod.snd heq).symm)
        subst hpq
        exact hdisj_grid ⟨p, hp, hq⟩
      · have h2 := congrArg Prod.snd heq
        have := p.2.isLt
        omega
    · rcases huQ with ⟨q, _, heq⟩ | heq
      · have h2 := congrArg Prod.snd heq
        have := q.2.isLt
        omega
      · have h1 := congrArg Prod.fst heq
        omega
  have hP'_head : P'.head (by simp [P']) = ((P.pts.head P.nonempty).1.val, 0) := by
    have hne : P.pts.map (fun p : GridPt m n ↦ (p.1.val, p.2.val)) ≠ [] := by simp [P.nonempty]
    rw [List.head_append_of_ne_nil hne, List.head_map]
    exact Prod.ext rfl P.head_snd_eq
  have hQ'_head : Q'.head (by simp [Q']) = ((Q.pts.head Q.nonempty).1.val, 0) := by
    have hne : Q.pts.map (fun p : GridPt m n ↦ (p.1.val, p.2.val)) ≠ [] := by simp [Q.nonempty]
    rw [List.head_append_of_ne_nil hne, List.head_map]
    exact Prod.ext rfl Q.head_snd_eq
  have hchain_mono : ∀ (l : List (ℕ × ℕ)), l.IsChain UnrolledStep →
      ∀ i j (hi : i < l.length) (hj : j < l.length), i ≤ j →
        l[i].1 ≤ l[j].1 ∧ l[i].2 ≤ l[j].2 := by
    intro l hch i j hi hj hij
    have hp : l.Pairwise (fun u v : ℕ × ℕ ↦ u.1 ≤ v.1 ∧ u.2 ≤ v.2) :=
      List.isChain_iff_pairwise.mp
        (hch.imp fun _ _ h ↦ by
          rw [unrolledStep_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt
  have hfirst_on_row : ∀ (l : List (ℕ × ℕ)) (hne : l ≠ []) (hch : l.IsChain UnrolledStep),
      (l.head hne).2 = 0 → (l.getLast hne).2 = n →
      ∀ y, y < n → ∃ x₁ x₂, (x₁, y) ∈ l ∧ (x₂, y + 1) ∈ l ∧
        (x₂ = x₁ ∨ x₂ = x₁ + 1) ∧
        ∀ x, (x, y + 1) ∈ l → x₂ ≤ x := by
    intro l hne hch h0 hn_last y hy
    classical
    have hex : ∃ idx, ∃ h : idx < l.length, y + 1 ≤ l[idx].2 :=
      ⟨l.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos, by
        rw [← List.getLast_eq_getElem hne, hn_last]; omega⟩
    set k := Nat.find hex with hk_def
    have hk_spec : ∃ h : k < l.length, y + 1 ≤ l[k].2 := by
      simpa only [← hk_def] using Nat.find_spec hex
    obtain ⟨hk_lt, hk_ge⟩ := hk_spec
    have hk_pos : 0 < k := by
      by_contra h0k
      have hk0 : k = 0 := by omega
      have hhd0 : l[0]'(List.length_pos_iff.mpr hne) = l.head hne :=
        (List.head_eq_getElem_zero hne).symm
      have hval : y + 1 ≤ (l[0]'(List.length_pos_iff.mpr hne)).2 := by
        simpa [hk0] using hk_ge
      rw [hhd0, h0] at hval
      omega
    have hk_prev : (l[k - 1]'(by omega)).2 < y + 1 := by
      by_contra hge
      exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, by omega⟩
    have hs := (unrolledStep_iff _ _).mp
      (List.isChain_iff_getElem.mp hch (k - 1) (by omega : k - 1 + 1 < l.length))
    have hidx : k - 1 + 1 = k := by omega
    have hget : l[k - 1 + 1]'(by omega) = l[k]'hk_lt := by congr 1
    rw [hget] at hs
    have hy1 : (l[k - 1]'(by omega)).2 = y := by
      rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    have hy2 : (l[k]'hk_lt).2 = y + 1 := by
      rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    refine ⟨(l[k - 1]'(by omega)).1, (l[k]'hk_lt).1, ?_, ?_, ?_, ?_⟩
    · have : ((l[k - 1]'(by omega)).1, y) = l[k - 1]'(by omega) := Prod.ext rfl hy1.symm
      rw [this]; exact List.getElem_mem _
    · have : ((l[k]'hk_lt).1, y + 1) = l[k]'hk_lt := Prod.ext rfl hy2.symm
      rw [this]; exact List.getElem_mem _
    · rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · omega
      · exact Or.inr h1
    · intro x hx
      obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp hx
      have hkj : k ≤ j := by
        by_contra hlt
        exact Nat.find_min hex (by omega : j < k) ⟨hj, by rw [hgetj]⟩
      have hle := (hchain_mono l hch k j hk_lt hj hkj).1
      rw [hgetj] at hle
      exact hle
  have hrow_lt : ∀ y, y ≤ n → ∀ x₁ x₂, (x₁, y) ∈ P' → (x₂, y) ∈ Q' → x₁ < x₂ := by
    intro y
    induction y with
    | zero =>
      intro _ x₁ x₂ hx₁ hx₂
      have hp0_mem : ((P.pts.head P.nonempty).1.val, 0) ∈ P' := by
        rw [← hP'_head]; exact List.head_mem _
      have hq0_mem : ((Q.pts.head Q.nonempty).1.val, 0) ∈ Q' := by
        rw [← hQ'_head]; exact List.head_mem _
      have hq_ge : (Q.pts.head Q.nonempty).1.val ≤ x₂ := by
        obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp hx₂
        have hle := (hchain_mono Q' hQ'_ch 0 j (by simp [Q']) hj (Nat.zero_le _)).1
        rw [List.head_eq_getElem_zero] at hQ'_head
        rw [hQ'_head, hgetj] at hle
        exact hle
      by_contra hge
      have hmem : ((Q.pts.head Q.nonempty).1.val, 0) ∈ P' :=
        mem_of_row_between hP'_ch hp0_mem hx₁ hstart.le (by omega)
      exact hdisj _ hmem hq0_mem
    | succ y ih =>
      intro hyn x₁ x₂ hx₁ hx₂
      have hP'_last : P'.getLast (by simp [P']) = (P.endCol.val + m, n) := by simp [P']
      have hQ'_last : Q'.getLast (by simp [Q']) = (Q.endCol.val + m, n) := by simp [Q']
      obtain ⟨p_prev, p_first, hp_prev, hp_first, hp_step, _⟩ :=
        hfirst_on_row P' (by simp [P']) hP'_ch (by rw [hP'_head]) (by rw [hP'_last]) y (by omega)
      obtain ⟨q_prev, q_first, hq_prev, hq_first, hq_step, hq_min⟩ :=
        hfirst_on_row Q' (by simp [Q']) hQ'_ch (by rw [hQ'_head]) (by rw [hQ'_last]) y (by omega)
      have hprev_lt : p_prev < q_prev := ih (by omega) p_prev q_prev hp_prev hq_prev
      have hfirst_le : p_first ≤ q_first := by
        rcases hp_step with h1 | h1 <;> rcases hq_step with h2 | h2 <;> omega
      have hfirst_lt : p_first < q_first := by
        rcases Nat.eq_or_lt_of_le hfirst_le with heq | hlt
        · rw [heq] at hp_first
          exact absurd hq_first (hdisj _ hp_first)
        · exact hlt
      have hx₂_ge : q_first ≤ x₂ := hq_min x₂ hx₂
      by_contra hge
      have hmem : (q_first, y + 1) ∈ P' :=
        mem_of_row_between hP'_ch hp_first hx₁ hfirst_lt.le (by omega)
      exact hdisj _ hmem hq_first
  have hP_top : (P.endCol.val + m, n) ∈ P' := by simp [P']
  have hQ_top : (Q.endCol.val + m, n) ∈ Q' := by simp [Q']
  have hlt := hrow_lt n le_rfl (P.endCol.val + m) (Q.endCol.val + m) hP_top hQ_top
  omega

/-- Splicing `Q` up to a common vertex `v` with `P` from `v` onward yields an allowed
`MonotoneClosedPath` whenever `Q.startCol = P.endCol`. -/
private lemma splice_to_closed_path {m n : ℕ} {allowed : GridPt m n → Bool}
    (P Q : BottomToTopPath m n allowed)
    (heq : (Q.pts.head Q.nonempty).1.val = P.endCol.val)
    {v : GridPt m n} (hvP : v ∈ P.pts) (hvQ : v ∈ Q.pts) :
    ∃ R : MonotoneClosedPath m n, ∀ p ∈ R.pts, allowed p = true := by
  obtain ⟨kQ, hkQ, hvQ_eq⟩ := List.mem_iff_getElem.mp hvQ
  obtain ⟨kP, hkP, hvP_eq⟩ := List.mem_iff_getElem.mp hvP
  let pref := Q.pts.take kQ
  let suff := P.pts.drop kP
  have hsuff_ne : suff ≠ [] := by
    intro h
    have : suff.length = 0 := by rw [h]; rfl
    simp only [suff, List.length_drop] at this
    omega
  have hcomb_ne : pref ++ suff ≠ [] := List.append_ne_nil_of_right_ne_nil pref hsuff_ne
  have hsuff_head : suff.head hsuff_ne = v := by
    rw [List.head_eq_getElem_zero]
    simp only [suff, List.getElem_drop, Nat.add_zero]
    exact hvP_eq
  have hcomb_head : (pref ++ suff).head hcomb_ne = Q.pts.head Q.nonempty := by
    cases hkQ0 : kQ with
    | zero =>
      simp only [pref, hkQ0, List.take_zero, List.nil_append]
      rw [hsuff_head, ← hvQ_eq]
      simpa [hkQ0] using (List.head_eq_getElem_zero Q.nonempty).symm
    | succ kQ' =>
      have hpref_ne : pref ≠ [] := by
        intro h
        have : pref.length = 0 := by rw [h]; rfl
        simp only [pref, List.length_take] at this
        omega
      rw [List.head_append_of_ne_nil hpref_ne, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      simp [pref]
  have hcomb_last : (pref ++ suff).getLast hcomb_ne = P.pts.getLast P.nonempty := by
    rw [List.getLast_append_of_ne_nil _ hsuff_ne]
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [suff, List.length_drop, List.getElem_drop]
    congr 1
    omega
  have hcomb_chain : (pref ++ suff).IsChain
      (fun a b ↦ UnrolledStep (a.1.val, a.2.val) (b.1.val, b.2.val)) := by
    rw [List.isChain_append]
    refine ⟨Q.isChain.take kQ, P.isChain.drop kP, fun x hx y hy ↦ ?_⟩
    have hpref_ne : pref ≠ [] := by
      intro h; rw [h] at hx; simp at hx
    have hkQ_pos : 0 < kQ := by
      by_contra h0
      have hk0 : kQ = 0 := by omega
      simp [pref, hk0] at hpref_ne
    rw [List.getLast?_eq_some_getLast hpref_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hsuff_ne, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    rw [hsuff_head, ← hvQ_eq, List.getLast_eq_getElem]
    simp only [pref, List.length_take, List.getElem_take]
    have hmin : min kQ Q.pts.length - 1 = kQ - 1 := by omega
    have hs := List.isChain_iff_getElem.mp Q.isChain (kQ - 1) (by omega)
    have hadd : kQ - 1 + 1 = kQ := by omega
    simpa only [hmin, hadd] using hs
  refine ⟨⟨pref ++ suff, hcomb_ne, by rw [hcomb_head]; exact Q.head_fst_lt,
    by rw [hcomb_head]; exact Q.head_snd_eq, hcomb_chain, ?_⟩, ?_⟩
  · rw [hcomb_last, hcomb_head, heq]
    exact P.wrapStep
  · intro p hp
    rcases List.mem_append.mp hp with hpQ | hpP
    · exact Q.allAllowed p (List.mem_of_mem_take hpQ)
    · exact P.allAllowed p (List.mem_of_mem_drop hpP)

/-- **Lemma 1** (`pathExistsLemma`, `main.tex:442-555`): if after initializing `q = 1, c = 2mn`
and performing any sequence of `delete` calls there remain allowed points (`c > 0`), then there
exists a monotone closed path on `D` from some `(i, 0)` (`i < m`) to `(i + m, n)` consisting
entirely of allowed points. -/
theorem pathExists_of_count_pos {m n : ℕ} (hn : 0 < n)
    (ps : List (GridPt m n))
    (hpos : 0 < (deleteList (initGrid m n) ps).ret.count) :
    ∃ P : MonotoneClosedPath m n,
      ∀ p ∈ P.pts, (deleteList (initGrid m n) ps).ret.allowed p = true := by
  let st := (deleteList (initGrid m n) ps).ret
  have ⟨_, _, hval, _, hdef, _⟩ := deleteList_spec (initGrid m n) ps
  have hst_val : st.Valid := hval (initGrid_valid m n)
  have hst_def : DeadEndFree m n st.allowed := hdef (initGrid_deadEndFree hn)
  have hcard_pos : 0 < st.allowedCard := by
    rw [← hst_val]
    exact hpos
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hcard_pos
  have hne : ∃ p, st.allowed p = true := ⟨p₀, by simpa using hp₀⟩
  obtain ⟨i₀, _, hi₀⟩ := exists_allowed_bottom hst_def hne
  let nextPair : (i : Fin m) → st.allowed (⟨i.val, by have := i.isLt; omega⟩, ⟨0, hn⟩) = true →
      { P : BottomToTopPath m n st.allowed //
        (P.pts.head P.nonempty).1.val = i.val ∧
        st.allowed (⟨P.endCol.val, by have := P.endCol.isLt; omega⟩, ⟨0, hn⟩) = true } :=
    fun i hi ↦ Classical.choice (by
      obtain ⟨P, h1, h2⟩ := exists_bottomToTopPath_from hst_def hn i hi
      exact ⟨⟨P, h1, h2⟩⟩)
  let seqStep :
      ℕ → { i : Fin m // st.allowed (⟨i.val, by have := i.isLt; omega⟩, ⟨0, hn⟩) = true } :=
    fun t ↦ Nat.rec ⟨i₀, hi₀⟩
      (fun _ prev ↦ ⟨(nextPair prev.1 prev.2).1.endCol, (nextPair prev.1 prev.2).2.2⟩) t
  let col : ℕ → Fin m := fun t ↦ (seqStep t).1
  let pathAt : (t : ℕ) → BottomToTopPath m n st.allowed :=
    fun t ↦ (nextPair (seqStep t).1 (seqStep t).2).1
  have hpath_start : ∀ t, ((pathAt t).pts.head (pathAt t).nonempty).1.val = (col t).val :=
    fun t ↦ (nextPair (seqStep t).1 (seqStep t).2).2.1
  have hpath_end : ∀ t, (pathAt t).endCol = col (t + 1) := fun _ ↦ rfl
  by_cases hloop : ∃ t, (col t).val = (col (t + 1)).val
  · rcases hloop with ⟨t, ht⟩
    let P := pathAt t
    refine ⟨⟨P.pts, P.nonempty, P.head_fst_lt, P.head_snd_eq, P.isChain, ?_⟩, P.allAllowed⟩
    rw [hpath_start t, ht]
    exact P.wrapStep
  · have hne_adj : ∀ t, (col t).val ≠ (col (t + 1)).val := fun t ht ↦ hloop ⟨t, ht⟩
    rcases Nat.lt_or_gt_of_ne (hne_adj 0) with hinc0 | hdec0
    · have hex_drop : ∃ t, (col (t + 1)).val ≤ (col t).val := by
        by_contra hall
        have hstrict : ∀ t, (col 0).val + t ≤ (col t).val := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            have : (col t).val < (col (t + 1)).val := by
              by_contra hle
              exact hall ⟨t, Nat.le_of_not_lt hle⟩
            omega
        have := hstrict m
        have := (col m).isLt
        omega
      classical
      let t₁ := Nat.find hex_drop
      have ht₁_drop : (col (t₁ + 1)).val ≤ (col t₁).val := Nat.find_spec hex_drop
      have ht₁_pos : 0 < t₁ := by
        by_contra h0
        have heq : t₁ = 0 := by omega
        have hdrop0 : (col (0 + 1)).val ≤ (col 0).val := by simpa [heq] using ht₁_drop
        omega
      have ht₁_prev : (col (t₁ - 1)).val < (col t₁).val := by
        have hmin := Nat.find_min hex_drop (by omega : t₁ - 1 < t₁)
        rw [show t₁ - 1 + 1 = t₁ by omega] at hmin
        omega
      have ht₁_strict_drop : (col (t₁ + 1)).val < (col t₁).val :=
        Nat.lt_of_le_of_ne ht₁_drop (hne_adj t₁).symm
      let P := pathAt (t₁ - 1)
      let Q := pathAt t₁
      have hstart : (P.pts.head P.nonempty).1.val < (Q.pts.head Q.nonempty).1.val := by
        rw [hpath_start, hpath_start]
        exact ht₁_prev
      have hend : Q.endCol.val < P.endCol.val := by
        rw [hpath_end, hpath_end, show t₁ - 1 + 1 = t₁ by omega]
        exact ht₁_strict_drop
      obtain ⟨v, hvP, hvQ⟩ := exists_common_vertex_of_crossing P Q hstart hend
      exact splice_to_closed_path P Q
        (by rw [hpath_start, hpath_end, show t₁ - 1 + 1 = t₁ by omega]) hvP hvQ
    · have hex_rise : ∃ t, (col t).val ≤ (col (t + 1)).val := by
        by_contra hall
        have hstrict : ∀ t, (col t).val + t ≤ (col 0).val := by
          intro t
          induction t with
          | zero => simp
          | succ t ih =>
            have : (col (t + 1)).val < (col t).val := by
              by_contra hle
              exact hall ⟨t, Nat.le_of_not_lt hle⟩
            omega
        have := hstrict m
        have := (col 0).isLt
        omega
      classical
      let t₁ := Nat.find hex_rise
      have ht₁_rise : (col t₁).val ≤ (col (t₁ + 1)).val := Nat.find_spec hex_rise
      have ht₁_pos : 0 < t₁ := by
        by_contra h0
        have heq : t₁ = 0 := by omega
        have hrise0 : (col 0).val ≤ (col (0 + 1)).val := by simpa [heq] using ht₁_rise
        omega
      have ht₁_prev : (col t₁).val < (col (t₁ - 1)).val := by
        have hmin := Nat.find_min hex_rise (by omega : t₁ - 1 < t₁)
        rw [show t₁ - 1 + 1 = t₁ by omega] at hmin
        omega
      have ht₁_strict_rise : (col t₁).val < (col (t₁ + 1)).val :=
        Nat.lt_of_le_of_ne ht₁_rise (hne_adj t₁)
      let P := pathAt (t₁ - 1)
      let Q := pathAt t₁
      have hstart : (Q.pts.head Q.nonempty).1.val < (P.pts.head P.nonempty).1.val := by
        rw [hpath_start, hpath_start]
        exact ht₁_prev
      have hend : P.endCol.val < Q.endCol.val := by
        rw [hpath_end, hpath_end, show t₁ - 1 + 1 = t₁ by omega]
        exact ht₁_strict_rise
      obtain ⟨v, hvQ, hvP⟩ := exists_common_vertex_of_crossing Q P hstart hend
      exact splice_to_closed_path P Q
        (by rw [hpath_start, hpath_end, show t₁ - 1 + 1 = t₁ by omega]) hvP hvQ

/-- Full equivalence characterizing when points remain allowed after `deleteList (initGrid m n) ps`:
`c > 0` iff there exists a monotone closed path disjoint from `ps`. -/
theorem count_pos_iff_exists_disjoint_path {m n : ℕ} (hn : 0 < n)
    (ps : List (GridPt m n)) :
    0 < (deleteList (initGrid m n) ps).ret.count ↔
      ∃ P : MonotoneClosedPath m n, ∀ p ∈ P.pts, p ∉ ps := by
  have ⟨_, hforbid, hval, hsurv, _, _⟩ := deleteList_spec (initGrid m n) ps
  constructor
  · intro hpos
    obtain ⟨P, hP⟩ := pathExists_of_count_pos hn ps hpos
    refine ⟨P, fun p hp hmem ↦ ?_⟩
    have h1 := hP p hp
    have h2 := hforbid p hmem
    rw [h2] at h1
    exact Bool.noConfusion h1
  · rintro ⟨P, hdisj⟩
    classical
    let A : GridPt m n → Bool := fun x ↦ decide (x ∈ P.pts)
    have hA_def : DeadEndFree m n A := by
      intro p hp
      have hpmem : p ∈ P.pts := of_decide_eq_true hp
      obtain ⟨q, hqmem, hstep⟩ := P.has_next_step hpmem
      exact ⟨q, hstep, decide_eq_true hqmem⟩
    have hA_none : ∀ q ∈ ps, A q = false := by
      intro q hq
      exact decide_eq_false (fun hmem ↦ hdisj q hmem hq)
    have hkeep := hsurv A hA_def (fun _ _ ↦ rfl) hA_none
    have hhead_allow :
        (deleteList (initGrid m n) ps).ret.allowed (P.pts.head P.nonempty) = true :=
      hkeep _ (decide_eq_true (List.head_mem P.nonempty))
    rw [hval (initGrid_valid m n)]
    exact Finset.card_pos.mpr ⟨P.pts.head P.nonempty, by simp [hhead_allow]⟩

/-! ### Formalization Note 1: Counterexample to Literal `main.tex:263` Boundary Formula -/

/-- The literal `upright` formula printed at `main.tex:260-264`, where the wrap-around branch
writes `i ≥ m, j = n` without requiring `i < 2m` (contradicting the text at `main.tex:270-273`). -/
@[expose] def literalUprightMove (m n : ℕ) (p : GridPt m n) : Option (GridPt m n) :=
  if h : p.1.val + 1 < 2 * m ∧ p.2.val + 1 < n then
    some (⟨p.1.val + 1, h.1⟩, ⟨p.2.val + 1, h.2⟩)
  else if h2 : p.2.val + 1 = n ∧ m ≤ p.1.val + 1 then
    some (⟨p.1.val + 1 - m, by have := p.1.isLt; omega⟩, ⟨0, Nat.zero_lt_of_lt p.2.isLt⟩)
  else
    none

/-- Dead-end check using `literalUprightMove` instead of `uprightMove`. -/
@[expose] def literalIsDeadEnd (m n : ℕ) (allowed : GridPt m n → Bool) (p : GridPt m n) : Bool :=
  allowed p &&
    !(match upMove m n p with | some q => allowed q | none => false) &&
    !(match rightMove m n p with | some q => allowed q | none => false) &&
    !(match literalUprightMove m n p with | some q => allowed q | none => false)

/-- **Formalization Note 1 Disproof (`main.tex:263`, `pathExistsLemma`)**: under the literal
`main.tex:263` formula `literalUprightMove` (omitting `i < 2m`), on the `m = 2, n = 2` diagram
there exists a state with `c = 2 > 0` allowed points (`(2, 0)` and `(3, 1)` in 0-based indexing,
i.e. `(3, 1)` and `(4, 2)` in 1-based indexing) that has zero dead ends under `literalIsDeadEnd`
(fixed under all `test` cascades), yet admits no monotone closed path from any `(i, 0)` with
`i < m` to `(i + m, n)` using only allowed points. -/
theorem pathExistsLemma_false_for_literalUprightMove :
    ∃ (allowed : GridPt 2 2 → Bool),
      0 < (Finset.univ.filter fun p : GridPt 2 2 ↦ allowed p = true).card ∧
      (∀ p : GridPt 2 2, literalIsDeadEnd 2 2 allowed p = false) ∧
      ¬ ∃ P : MonotoneClosedPath 2 2, ∀ p ∈ P.pts, allowed p = true := by
  let allowed : GridPt 2 2 → Bool := fun p ↦
    decide ((p.1.val = 2 ∧ p.2.val = 0) ∨ (p.1.val = 3 ∧ p.2.val = 1))
  refine ⟨allowed, ?_, ?_, ?_⟩
  · exact Finset.card_pos.mpr ⟨(⟨2, by omega⟩, ⟨0, by omega⟩), by decide⟩
  · decide
  · rintro ⟨P, hP⟩
    have hhead_allow := hP (P.pts.head P.nonempty) (List.head_mem P.nonempty)
    have hlt := P.head_fst_lt
    simp only [allowed, decide_eq_true_eq] at hhead_allow
    omega

end Papers.arxiv_2106_02871

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Euclidean Dispersion Problems", arXiv:2105.09217,
   https://arxiv.org/abs/2105.09217. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09217.TwoDispLine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4.2 (Continued): Amortized `O(n⁴)` Two-Pointer Realization on a Line

This module formalizes the amortized `O(n⁴)` two-pointer realization of Algorithm 2 on a sorted
line (`main.tex:377–390`, `arXiv:2105.09217`):

- `lineDispersionAlgorithm`: amortized two-pointer execution of Algorithm 2 in
  `Cslib.Algorithms.Lean.TimeM ℕ`.
- Lemma 4.9 (`\label{prev_lemma}`, `main.tex:377`): `(lineDispersionAlgorithm P k).time ≤ 6 * n⁴`.
- Theorem 4.10 (`main.tex:385`): `lineDispersionAlgorithm P k` produces an optimal `k`-element
  solution for the `2`-dispersion problem on a sorted line in `O(n⁴)` operations.
- `algorithm2_line10_unconstrained_fails`: concrete witness showing why line 10 minimizes
  `pointCost` over feasible candidates (`cost_γ(Sᵢ ∪ {q}) ≥ ρ`).
- `witness_two_line_nonvacuous`: concrete non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2105_09217

open Cslib.Algorithms.Lean

section AmortizedLineAlgorithm

private def addTicksL {α : Type*} (c : ℕ) (m : TimeM ℕ α) : TimeM ℕ α :=
  ⟨m.ret, c + m.time⟩

/-- A sorted triple `x₁ < x₂ < x₃` from `P` together with its reversed left context `ls` (all
points strictly less than `x₁` in descending order) and right context `rs` (all points strictly
greater than `x₃` in ascending order). -/
private structure LineTripleCtx where
  ls : List ℝ
  x₁ : ℝ
  x₂ : ℝ
  x₃ : ℝ
  rs : List ℝ

private def lineThirds (ls : List ℝ) (x₁ x₂ : ℝ) : List ℝ → List LineTripleCtx
  | [] => []
  | x₃ :: rs => ⟨ls, x₁, x₂, x₃, rs⟩ :: lineThirds ls x₁ x₂ rs

private def lineSeconds (ls : List ℝ) (x₁ : ℝ) : List ℝ → List LineTripleCtx
  | [] => []
  | x₂ :: rest => lineThirds ls x₁ x₂ rest ++ lineSeconds ls x₁ rest

private def lineTriplesAux (revPrefix : List ℝ) : List ℝ → List LineTripleCtx
  | [] => []
  | x₁ :: rest => lineSeconds revPrefix x₁ rest ++ lineTriplesAux (x₁ :: revPrefix) rest

private def lineTriples (P : List ℝ) : List LineTripleCtx :=
  lineTriplesAux [] P

private noncomputable def dropUntilLeft (x₂ α : ℝ) : List ℝ → TimeM ℕ (List ℝ)
  | [] => pure []
  | q :: qs =>
    if α ≤ x₂ - q then ⟨q :: qs, 1⟩
    else addTicksL 1 (dropUntilLeft x₂ α qs)

private noncomputable def dropUntilRight (y₁ α : ℝ) : List ℝ → TimeM ℕ (List ℝ)
  | [] => pure []
  | q :: qs =>
    if α ≤ q - y₁ then ⟨q :: qs, 1⟩
    else addTicksL 1 (dropUntilRight y₁ α qs)

/-- Amortized `O(n)` two-pointer inner loop executing lines 7–15 of Algorithm 2 on a sorted line:
maintains the two leftmost points `(x₁, x₂)` and two rightmost points `(y₁, y₂)` of `S` together
with monotone left and right pointer lists `(ls, rs)`. -/
private noncomputable def lineInnerLoopM (α : ℝ) :
    ℕ → Finset ℝ → ℝ → ℝ → ℝ → ℝ → List ℝ → List ℝ → TimeM ℕ (Option (Finset ℝ))
  | 0, S, _, _, _, _, _, _ => pure (some S)
  | steps + 1, S, x₁, x₂, y₁, y₂, ls, rs => by
    classical
    let lres := dropUntilLeft x₂ α ls
    let rres := dropUntilRight y₁ α rs
    exact match lres.ret, rres.ret with
      | [], [] => ⟨none, lres.time + rres.time + 1⟩
      | qL :: ls', [] =>
        addTicksL (lres.time + rres.time + 1)
          (lineInnerLoopM α steps (insert qL S) qL x₁ y₁ y₂ ls' [])
      | [], qR :: rs' =>
        addTicksL (lres.time + rres.time + 1)
          (lineInnerLoopM α steps (insert qR S) x₁ x₂ y₂ qR [] rs')
      | qL :: ls', qR :: rs' =>
        if (x₁ - qL) + (x₂ - qL) ≤ (qR - y₂) + (qR - y₁) then
          addTicksL (lres.time + rres.time + 1)
            (lineInnerLoopM α steps (insert qL S) qL x₁ y₁ y₂ ls' (qR :: rs'))
        else
          addTicksL (lres.time + rres.time + 1)
            (lineInnerLoopM α steps (insert qR S) x₁ x₂ y₂ qR (qL :: ls') rs')

private noncomputable def lineOuterLoopM (k : ℕ) :
    List LineTripleCtx → Finset ℝ → ℝ → TimeM ℕ (Finset ℝ × ℝ)
  | [], bestS, bestBeta => pure (bestS, bestBeta)
  | ctx :: rest, bestS, bestBeta => by
    classical
    let α := ctx.x₃ - ctx.x₁
    exact if bestBeta < α then
      let S₃ : Finset ℝ := {ctx.x₁, ctx.x₂, ctx.x₃}
      let loop := lineInnerLoopM α (k - 3) S₃ ctx.x₁ ctx.x₂ ctx.x₂ ctx.x₃ ctx.ls ctx.rs
      match loop.ret with
      | some Sk => addTicksL (1 + loop.time) (lineOuterLoopM k rest Sk α)
      | none => addTicksL (1 + loop.time) (lineOuterLoopM k rest bestS bestBeta)
    else
      addTicksL 1 (lineOuterLoopM k rest bestS bestBeta)

/-- Amortized `O(n⁴)` realization of Algorithm 2 on a sorted line (`P.Pairwise (· < ·)`),
implementing the `O(n)`-per-triple two-pointer greedy scan described in Lemma 4.9
(`\label{prev_lemma}`, `main.tex:377–383`). -/
noncomputable def lineDispersionAlgorithm (P : List ℝ) (k : ℕ) : TimeM ℕ (Finset ℝ × ℝ) :=
  lineOuterLoopM k (lineTriples P) ∅ 0

private theorem length_lineThirds (ls : List ℝ) (x₁ x₂ : ℝ) (rs : List ℝ) :
    (lineThirds ls x₁ x₂ rs).length = rs.length := by
  induction rs with
  | nil => simp [lineThirds]
  | cons _ _ ih => simp [lineThirds, ih]

private theorem length_lineSeconds (ls : List ℝ) (x₁ : ℝ) (rest : List ℝ) :
    (lineSeconds ls x₁ rest).length = rest.length.choose 2 := by
  induction rest with
  | nil => simp [lineSeconds]
  | cons _ xs ih =>
    simp [lineSeconds, length_lineThirds, ih, Nat.choose_succ_succ, Nat.choose_one_right]

private theorem length_lineTriplesAux (revPrefix rest : List ℝ) :
    (lineTriplesAux revPrefix rest).length = rest.length.choose 3 := by
  induction rest generalizing revPrefix with
  | nil => simp [lineTriplesAux]
  | cons x xs ih =>
    simp [lineTriplesAux, length_lineSeconds, ih, Nat.choose_succ_succ]

private theorem length_lineTriples (P : List ℝ) :
    (lineTriples P).length = P.length.choose 3 :=
  length_lineTriplesAux [] P

private theorem dropUntilLeft_spec (x₂ α : ℝ) (ls : List ℝ) :
    let res := dropUntilLeft x₂ α ls
    res.ret.length ≤ ls.length ∧
      res.time + res.ret.length ≤ ls.length + 1 ∧
      (∀ q ∈ res.ret, q ∈ ls) ∧
      (∀ q ∈ ls, q ∉ res.ret → x₂ - q < α) ∧
      (∀ q qs, res.ret = q :: qs → α ≤ x₂ - q) ∧
      (ls.Pairwise (· > ·) → res.ret.Pairwise (· > ·)) := by
  induction ls with
  | nil =>
    simp [dropUntilLeft]
  | cons q qs ih =>
    by_cases h : α ≤ x₂ - q
    · simp only [dropUntilLeft, h, ↓reduceIte]
      refine ⟨le_rfl, by omega, fun _ hx ↦ hx, fun _ hx hnot ↦ absurd hx hnot,
        fun q' qs' heq ↦ by cases heq; exact h, id⟩
    · have hret : (dropUntilLeft x₂ α (q :: qs)).ret = (dropUntilLeft x₂ α qs).ret := by
        simp [dropUntilLeft, h, addTicksL]
      have htime : (dropUntilLeft x₂ α (q :: qs)).time = 1 + (dropUntilLeft x₂ α qs).time := by
        simp [dropUntilLeft, h, addTicksL]
      dsimp only
      rw [hret, htime]
      refine ⟨ih.1.trans (Nat.le_succ _), by simp only [List.length_cons]; omega,
        fun x hx ↦ List.mem_cons_of_mem q (ih.2.2.1 x hx), fun x hx hnot ↦ ?_, ih.2.2.2.2.1,
        fun hp ↦ ih.2.2.2.2.2 (List.pairwise_cons.mp hp).2⟩
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact not_le.mp h
      · exact ih.2.2.2.1 x hx hnot

private theorem dropUntilRight_spec (y₁ α : ℝ) (rs : List ℝ) :
    let res := dropUntilRight y₁ α rs
    res.ret.length ≤ rs.length ∧
      res.time + res.ret.length ≤ rs.length + 1 ∧
      (∀ q ∈ res.ret, q ∈ rs) ∧
      (∀ q ∈ rs, q ∉ res.ret → q - y₁ < α) ∧
      (∀ q qs, res.ret = q :: qs → α ≤ q - y₁) ∧
      (rs.Pairwise (· < ·) → res.ret.Pairwise (· < ·)) := by
  induction rs with
  | nil =>
    simp [dropUntilRight]
  | cons q qs ih =>
    by_cases h : α ≤ q - y₁
    · simp only [dropUntilRight, h, ↓reduceIte]
      refine ⟨le_rfl, by omega, fun _ hx ↦ hx, fun _ hx hnot ↦ absurd hx hnot,
        fun q' qs' heq ↦ by cases heq; exact h, id⟩
    · have hret : (dropUntilRight y₁ α (q :: qs)).ret = (dropUntilRight y₁ α qs).ret := by
        simp [dropUntilRight, h, addTicksL]
      have htime : (dropUntilRight y₁ α (q :: qs)).time = 1 + (dropUntilRight y₁ α qs).time := by
        simp [dropUntilRight, h, addTicksL]
      dsimp only
      rw [hret, htime]
      refine ⟨ih.1.trans (Nat.le_succ _), by simp only [List.length_cons]; omega,
        fun x hx ↦ List.mem_cons_of_mem q (ih.2.2.1 x hx), fun x hx hnot ↦ ?_, ih.2.2.2.2.1,
        fun hp ↦ ih.2.2.2.2.2 (List.pairwise_cons.mp hp).2⟩
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact not_le.mp h
      · exact ih.2.2.2.1 x hx hnot

private theorem lineInnerLoopM_time (α : ℝ) (steps : ℕ) (S : Finset ℝ)
    (x₁ x₂ y₁ y₂ : ℝ) (ls rs : List ℝ) :
    (lineInnerLoopM α steps S x₁ x₂ y₁ y₂ ls rs).time ≤
      ls.length + rs.length + 3 * steps + 1 := by
  induction steps generalizing S x₁ x₂ y₁ y₂ ls rs with
  | zero =>
    simp [lineInnerLoopM]
  | succ steps ih =>
    classical
    have hl := dropUntilLeft_spec x₂ α ls
    have hr := dropUntilRight_spec y₁ α rs
    cases hlr : (dropUntilLeft x₂ α ls).ret with
    | nil =>
      cases hrr : (dropUntilRight y₁ α rs).ret with
      | nil =>
        have ht : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).time =
            (dropUntilLeft x₂ α ls).time + (dropUntilRight y₁ α rs).time + 1 := by
          simp [lineInnerLoopM, hlr, hrr]
        rw [ht]
        have hl' := hl.2.1; rw [hlr, List.length_nil] at hl'
        have hr' := hr.2.1; rw [hrr, List.length_nil] at hr'
        omega
      | cons qR rs' =>
        have ht : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).time =
            (dropUntilLeft x₂ α ls).time + (dropUntilRight y₁ α rs).time + 1 +
              (lineInnerLoopM α steps (insert qR S) x₁ x₂ y₂ qR [] rs').time := by
          simp [lineInnerLoopM, hlr, hrr, addTicksL]
        have hih := ih (insert qR S) x₁ x₂ y₂ qR [] rs'
        have hl' := hl.2.1; rw [hlr, List.length_nil] at hl'
        have hr' := hr.2.1; rw [hrr, List.length_cons] at hr'
        rw [ht]; simp only [List.length_nil] at hih; omega
    | cons qL ls' =>
      cases hrr : (dropUntilRight y₁ α rs).ret with
      | nil =>
        have ht : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).time =
            (dropUntilLeft x₂ α ls).time + (dropUntilRight y₁ α rs).time + 1 +
              (lineInnerLoopM α steps (insert qL S) qL x₁ y₁ y₂ ls' []).time := by
          simp [lineInnerLoopM, hlr, hrr, addTicksL]
        have hih := ih (insert qL S) qL x₁ y₁ y₂ ls' []
        have hl' := hl.2.1; rw [hlr, List.length_cons] at hl'
        have hr' := hr.2.1; rw [hrr, List.length_nil] at hr'
        rw [ht]; simp only [List.length_nil] at hih; omega
      | cons qR rs' =>
        by_cases hcmp : (x₁ - qL) + (x₂ - qL) ≤ (qR - y₂) + (qR - y₁)
        · have ht : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).time =
              (dropUntilLeft x₂ α ls).time + (dropUntilRight y₁ α rs).time + 1 +
                (lineInnerLoopM α steps (insert qL S) qL x₁ y₁ y₂ ls' (qR :: rs')).time := by
            simp [lineInnerLoopM, hlr, hrr, hcmp, addTicksL]
          have hih := ih (insert qL S) qL x₁ y₁ y₂ ls' (qR :: rs')
          have hl' := hl.2.1; rw [hlr, List.length_cons] at hl'
          have hr' := hr.2.1; rw [hrr, List.length_cons] at hr'
          rw [ht]; simp only [List.length_cons] at hih; omega
        · have ht : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).time =
              (dropUntilLeft x₂ α ls).time + (dropUntilRight y₁ α rs).time + 1 +
                (lineInnerLoopM α steps (insert qR S) x₁ x₂ y₂ qR (qL :: ls') rs').time := by
            simp [lineInnerLoopM, hlr, hrr, hcmp, addTicksL]
          have hih := ih (insert qR S) x₁ x₂ y₂ qR (qL :: ls') rs'
          have hl' := hl.2.1; rw [hlr, List.length_cons] at hl'
          have hr' := hr.2.1; rw [hrr, List.length_cons] at hr'
          rw [ht]; simp only [List.length_cons] at hih; omega

private theorem lineTriplesAux_ctx_props {revPrefix rest : List ℝ}
    (hrev : revPrefix.Pairwise (· > ·)) (hrest : rest.Pairwise (· < ·))
    (hsep : ∀ a ∈ revPrefix, ∀ b ∈ rest, a < b)
    {ctx : LineTripleCtx} (hctx : ctx ∈ lineTriplesAux revPrefix rest) :
    ctx.ls.length + ctx.rs.length + 3 ≤ revPrefix.length + rest.length ∧
      ctx.x₁ < ctx.x₂ ∧ ctx.x₂ < ctx.x₃ ∧
      ctx.ls.Pairwise (· > ·) ∧ ctx.rs.Pairwise (· < ·) ∧
      (∀ q ∈ ctx.ls, q < ctx.x₁) ∧ (∀ q ∈ ctx.rs, ctx.x₃ < q) ∧
      (∀ q, q ∈ ctx.ls → q ∈ revPrefix ∨ q ∈ rest) ∧
      (∀ q, q ∈ ctx.rs → q ∈ rest) ∧
      ctx.x₁ ∈ rest ∧ ctx.x₂ ∈ rest ∧ ctx.x₃ ∈ rest ∧
      (∀ q, (q ∈ revPrefix ∨ q ∈ rest) → q < ctx.x₁ → q ∈ ctx.ls) ∧
      (∀ q, (q ∈ revPrefix ∨ q ∈ rest) → ctx.x₃ < q → q ∈ ctx.rs) := by
  have hthirds : ∀ (ls : List ℝ) (x₁ x₂ : ℝ) (r : List ℝ),
      ls.Pairwise (· > ·) → r.Pairwise (· < ·) →
      (∀ a ∈ ls, a < x₁) → x₁ < x₂ → (∀ b ∈ r, x₂ < b) →
      ∀ c ∈ lineThirds ls x₁ x₂ r,
        c.ls = ls ∧ c.x₁ = x₁ ∧ c.x₂ = x₂ ∧ c.x₃ ∈ r ∧ c.x₂ < c.x₃ ∧
        c.rs.length + 1 ≤ r.length ∧ c.rs.Pairwise (· < ·) ∧
        (∀ q ∈ c.rs, c.x₃ < q) ∧ (∀ q ∈ c.rs, q ∈ r) ∧
        (∀ q ∈ r, c.x₃ < q → q ∈ c.rs) := by
    intro ls x₁ x₂ r hls hr hlsx₁ hx12 hx2r
    induction r with
    | nil => intro _ hc; simp [lineThirds] at hc
    | cons z zs ihz =>
      intro c hc
      have hz_lt : ∀ b ∈ zs, z < b := (List.pairwise_cons.mp hr).1
      have hzs : zs.Pairwise (· < ·) := (List.pairwise_cons.mp hr).2
      simp only [lineThirds, List.mem_cons] at hc
      rcases hc with rfl | hc
      · refine ⟨rfl, rfl, rfl, List.mem_cons_self .., hx2r z (List.mem_cons_self ..),
          by simp, hzs, hz_lt, fun _ hq ↦ List.mem_cons_of_mem z hq, fun q hq hgt ↦ ?_⟩
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact absurd hgt (lt_irrefl _)
        · exact hq
      · have ih' := ihz hzs (fun b hb ↦ hx2r b (List.mem_cons_of_mem z hb)) c hc
        refine ⟨ih'.1, ih'.2.1, ih'.2.2.1, List.mem_cons_of_mem z ih'.2.2.2.1, ih'.2.2.2.2.1,
          by simp only [List.length_cons]; omega, ih'.2.2.2.2.2.2.1, ih'.2.2.2.2.2.2.2.1,
          fun q hq ↦ List.mem_cons_of_mem z (ih'.2.2.2.2.2.2.2.2.1 q hq), fun q hq hgt ↦ ?_⟩
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exfalso; linarith [hz_lt c.x₃ ih'.2.2.2.1]
        · exact ih'.2.2.2.2.2.2.2.2.2 q hq hgt
  have hseconds : ∀ (ls : List ℝ) (x₁ : ℝ) (r : List ℝ),
      ls.Pairwise (· > ·) → r.Pairwise (· < ·) →
      (∀ a ∈ ls, a < x₁) → (∀ b ∈ r, x₁ < b) →
      ∀ c ∈ lineSeconds ls x₁ r,
        c.ls = ls ∧ c.x₁ = x₁ ∧ c.x₁ < c.x₂ ∧ c.x₂ < c.x₃ ∧
        c.x₂ ∈ r ∧ c.x₃ ∈ r ∧ c.rs.length + 2 ≤ r.length ∧ c.rs.Pairwise (· < ·) ∧
        (∀ q ∈ c.rs, c.x₃ < q) ∧ (∀ q ∈ c.rs, q ∈ r) ∧
        (∀ q ∈ r, c.x₃ < q → q ∈ c.rs) := by
    intro ls x₁ r hls hr hlsx₁ hx1r
    induction r with
    | nil => intro _ hc; simp [lineSeconds] at hc
    | cons y ys ihy =>
      intro c hc
      have hy_lt : ∀ b ∈ ys, y < b := (List.pairwise_cons.mp hr).1
      have hys : ys.Pairwise (· < ·) := (List.pairwise_cons.mp hr).2
      simp only [lineSeconds, List.mem_append] at hc
      rcases hc with hc | hc
      · have h3 := hthirds ls x₁ y ys hls hys hlsx₁ (hx1r y (List.mem_cons_self ..)) hy_lt c hc
        refine ⟨h3.1, h3.2.1, h3.2.1.symm ▸ h3.2.2.1.symm ▸ hx1r y (List.mem_cons_self ..),
          h3.2.2.2.2.1, h3.2.2.1.symm ▸ List.mem_cons_self ..,
          List.mem_cons_of_mem y h3.2.2.2.1, by simp only [List.length_cons]; omega,
          h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.1,
          fun q hq ↦ List.mem_cons_of_mem y (h3.2.2.2.2.2.2.2.2.1 q hq), fun q hq hgt ↦ ?_⟩
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exfalso; linarith [hy_lt c.x₃ h3.2.2.2.1]
        · exact h3.2.2.2.2.2.2.2.2.2 q hq hgt
      · have ih' := ihy hys (fun b hb ↦ hx1r b (List.mem_cons_of_mem y hb)) c hc
        refine ⟨ih'.1, ih'.2.1, ih'.2.2.1, ih'.2.2.2.1,
          List.mem_cons_of_mem y ih'.2.2.2.2.1, List.mem_cons_of_mem y ih'.2.2.2.2.2.1,
          by simp only [List.length_cons]; omega, ih'.2.2.2.2.2.2.2.1,
          ih'.2.2.2.2.2.2.2.2.1,
          fun q hq ↦ List.mem_cons_of_mem y (ih'.2.2.2.2.2.2.2.2.2.1 q hq), fun q hq hgt ↦ ?_⟩
        rw [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exfalso; linarith [hy_lt c.x₃ ih'.2.2.2.2.2.1]
        · exact ih'.2.2.2.2.2.2.2.2.2.2 q hq hgt
  induction rest generalizing revPrefix with
  | nil => simp [lineTriplesAux] at hctx
  | cons x xs ih =>
    have hx_lt : ∀ b ∈ xs, x < b := (List.pairwise_cons.mp hrest).1
    have hxs : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hrest).2
    simp only [lineTriplesAux, List.mem_append] at hctx
    rcases hctx with hctx | hctx
    · have h2 := hseconds revPrefix x xs hrev hxs
        (fun a ha ↦ hsep a ha x (List.mem_cons_self ..)) hx_lt ctx hctx
      refine ⟨by rw [h2.1]; simp only [List.length_cons]; omega, h2.2.2.1, h2.2.2.2.1,
        h2.1.symm ▸ hrev, h2.2.2.2.2.2.2.2.1,
        fun q hq ↦ by rw [h2.1] at hq; rw [h2.2.1]; exact hsep q hq x (List.mem_cons_self ..),
        h2.2.2.2.2.2.2.2.2.1,
        fun q hq ↦ Or.inl (h2.1 ▸ hq),
        fun q hq ↦ List.mem_cons_of_mem x (h2.2.2.2.2.2.2.2.2.2.1 q hq),
        h2.2.1.symm ▸ List.mem_cons_self ..,
        List.mem_cons_of_mem x h2.2.2.2.2.1, List.mem_cons_of_mem x h2.2.2.2.2.2.1,
        fun q hq hqlt ↦ ?_, fun q hq hqgt ↦ ?_⟩
      · rw [h2.1]; rw [h2.2.1] at hqlt
        rcases hq with hq | hq
        · exact hq
        · rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact absurd hqlt (lt_irrefl _)
          · exact absurd hqlt (not_lt.mpr (hx_lt q hq).le)
      · rcases hq with hq | hq
        · exfalso
          have := hsep q hq ctx.x₃ (List.mem_cons_of_mem x h2.2.2.2.2.2.1)
          linarith
        · rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exfalso; linarith [h2.2.1, h2.2.2.1, h2.2.2.2.1]
          · exact h2.2.2.2.2.2.2.2.2.2.2 q hq hqgt
    · have hrev' : (x :: revPrefix).Pairwise (· > ·) :=
        List.pairwise_cons.mpr ⟨fun a ha ↦ hsep a ha x (List.mem_cons_self ..), hrev⟩
      have hsep' : ∀ a ∈ x :: revPrefix, ∀ b ∈ xs, a < b := by
        intro a ha b hb
        rw [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hx_lt b hb
        · exact hsep a ha b (List.mem_cons_of_mem x hb)
      have ih' := ih hrev' hxs hsep' hctx
      refine ⟨by simp only [List.length_cons] at ih' ⊢; omega, ih'.2.1, ih'.2.2.1,
        ih'.2.2.2.1, ih'.2.2.2.2.1, ih'.2.2.2.2.2.1, ih'.2.2.2.2.2.2.1,
        fun q hq ↦ ?_,
        fun q hq ↦ List.mem_cons_of_mem x (ih'.2.2.2.2.2.2.2.2.1 q hq),
        List.mem_cons_of_mem x ih'.2.2.2.2.2.2.2.2.2.1,
        List.mem_cons_of_mem x ih'.2.2.2.2.2.2.2.2.2.2.1,
        List.mem_cons_of_mem x ih'.2.2.2.2.2.2.2.2.2.2.2.1,
        fun q hq hqlt ↦ ?_, fun q hq hqgt ↦ ?_⟩
      · rcases ih'.2.2.2.2.2.2.2.1 q hq with hq' | hq'
        · rw [List.mem_cons] at hq'
          rcases hq' with rfl | hq'
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl hq'
        · exact Or.inr (List.mem_cons_of_mem x hq')
      · apply ih'.2.2.2.2.2.2.2.2.2.2.2.2.1 q _ hqlt
        rcases hq with hq | hq
        · exact Or.inl (List.mem_cons_of_mem x hq)
        · rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr hq
      · apply ih'.2.2.2.2.2.2.2.2.2.2.2.2.2 q _ hqgt
        rcases hq with hq | hq
        · exact Or.inl (List.mem_cons_of_mem x hq)
        · rw [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr hq

private theorem exists_mem_lineTriples {P : List ℝ} (hsort : P.Pairwise (· < ·))
    {a b c : ℝ} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a < b) (hbc : b < c) :
    ∃ ctx ∈ lineTriples P, ctx.x₁ = a ∧ ctx.x₂ = b ∧ ctx.x₃ = c := by
  have h3 : ∀ (ls : List ℝ) (x₁ x₂ : ℝ) (r : List ℝ), c ∈ r →
      ∃ ctx ∈ lineThirds ls x₁ x₂ r, ctx.x₁ = x₁ ∧ ctx.x₂ = x₂ ∧ ctx.x₃ = c := by
    intro ls x₁ x₂ r hr
    induction r with
    | nil => cases hr
    | cons z zs ih =>
      rw [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨⟨ls, x₁, x₂, c, zs⟩, List.mem_cons_self .., rfl, rfl, rfl⟩
      · obtain ⟨ctx, hmem, h1, h2, h3'⟩ := ih hr
        exact ⟨ctx, List.mem_cons_of_mem _ hmem, h1, h2, h3'⟩
  have h2 : ∀ (ls : List ℝ) (x₁ : ℝ) (r : List ℝ), r.Pairwise (· < ·) →
      b ∈ r → c ∈ r → b < c →
      ∃ ctx ∈ lineSeconds ls x₁ r, ctx.x₁ = x₁ ∧ ctx.x₂ = b ∧ ctx.x₃ = c := by
    intro ls x₁ r hr hb' hc' hbc'
    induction r with
    | nil => cases hb'
    | cons y ys ih =>
      have hy_lt := (List.pairwise_cons.mp hr).1
      have hys := (List.pairwise_cons.mp hr).2
      rw [List.mem_cons] at hb' hc'
      rcases hb' with rfl | hb'
      · rcases hc' with rfl | hc'
        · exact absurd hbc' (lt_irrefl _)
        · obtain ⟨ctx, hmem, h1, h2', h3'⟩ := h3 ls x₁ b ys hc'
          exact ⟨ctx, List.mem_append_left _ hmem, h1, h2', h3'⟩
      · rcases hc' with rfl | hc'
        · exact absurd hbc' (not_lt.mpr (hy_lt b hb').le)
        · obtain ⟨ctx, hmem, h1, h2', h3'⟩ := ih hys hb' hc'
          exact ⟨ctx, List.mem_append_right _ hmem, h1, h2', h3'⟩
  have h1 : ∀ (revPrefix r : List ℝ), r.Pairwise (· < ·) →
      a ∈ r → b ∈ r → c ∈ r → a < b → b < c →
      ∃ ctx ∈ lineTriplesAux revPrefix r, ctx.x₁ = a ∧ ctx.x₂ = b ∧ ctx.x₃ = c := by
    intro revPrefix r hr ha' hb' hc' hab' hbc'
    induction r generalizing revPrefix with
    | nil => cases ha'
    | cons x xs ih =>
      have hx_lt := (List.pairwise_cons.mp hr).1
      have hxs := (List.pairwise_cons.mp hr).2
      rw [List.mem_cons] at ha' hb' hc'
      rcases ha' with rfl | ha'
      · rcases hb' with rfl | hb'
        · exact absurd hab' (lt_irrefl _)
        · rcases hc' with rfl | hc'
          · exact absurd (hab'.trans hbc') (lt_irrefl _)
          · obtain ⟨ctx, hmem, h1', h2', h3'⟩ := h2 revPrefix a xs hxs hb' hc' hbc'
            exact ⟨ctx, List.mem_append_left _ hmem, h1', h2', h3'⟩
      · rcases hb' with rfl | hb'
        · exact absurd hab' (not_lt.mpr (hx_lt a ha').le)
        · rcases hc' with rfl | hc'
          · exact absurd (hab'.trans hbc') (not_lt.mpr (hx_lt a ha').le)
          · obtain ⟨ctx, hmem, h1', h2', h3'⟩ := ih (x :: revPrefix) hxs ha' hb' hc'
            exact ⟨ctx, List.mem_append_right _ hmem, h1', h2', h3'⟩
  exact h1 [] P hsort ha hb hc hab hbc

private theorem lineOuterLoopM_time (k : ℕ) (ctxs : List LineTripleCtx)
    (bestS : Finset ℝ) (bestBeta : ℝ) (n : ℕ)
    (hctx : ∀ c ∈ ctxs, c.ls.length + c.rs.length ≤ n) (hkn : k ≤ n) :
    (lineOuterLoopM k ctxs bestS bestBeta).time ≤ ctxs.length * (4 * n + 2) := by
  induction ctxs generalizing bestS bestBeta with
  | nil =>
    simp [lineOuterLoopM]
  | cons ctx rest ih =>
    classical
    have hlen : ctx.ls.length + ctx.rs.length ≤ n := hctx ctx (List.mem_cons_self ..)
    have hrest : ∀ c ∈ rest, c.ls.length + c.rs.length ≤ n := fun c hc ↦
      hctx c (List.mem_cons_of_mem ctx hc)
    set α := ctx.x₃ - ctx.x₁
    set S₃ : Finset ℝ := {ctx.x₁, ctx.x₂, ctx.x₃}
    have hlt := lineInnerLoopM_time α (k - 3) S₃ ctx.x₁ ctx.x₂ ctx.x₂ ctx.x₃ ctx.ls ctx.rs
    by_cases hgt : bestBeta < α
    · cases hloop :
        (lineInnerLoopM α (k - 3) S₃ ctx.x₁ ctx.x₂ ctx.x₂ ctx.x₃ ctx.ls ctx.rs).ret with
      | none =>
        have ht : (lineOuterLoopM k (ctx :: rest) bestS bestBeta).time =
            1 + (lineInnerLoopM α (k - 3) S₃ ctx.x₁ ctx.x₂ ctx.x₂ ctx.x₃ ctx.ls ctx.rs).time +
              (lineOuterLoopM k rest bestS bestBeta).time := by
          simp [lineOuterLoopM, α, S₃, hgt, hloop, addTicksL]
        have hih := ih bestS bestBeta hrest
        rw [ht, List.length_cons, Nat.succ_mul]
        omega
      | some Sk =>
        have ht : (lineOuterLoopM k (ctx :: rest) bestS bestBeta).time =
            1 + (lineInnerLoopM α (k - 3) S₃ ctx.x₁ ctx.x₂ ctx.x₂ ctx.x₃ ctx.ls ctx.rs).time +
              (lineOuterLoopM k rest Sk α).time := by
          simp [lineOuterLoopM, α, S₃, hgt, hloop, addTicksL]
        have hih := ih Sk α hrest
        rw [ht, List.length_cons, Nat.succ_mul]
        omega
    · have ht : (lineOuterLoopM k (ctx :: rest) bestS bestBeta).time =
          1 + (lineOuterLoopM k rest bestS bestBeta).time := by
        simp [lineOuterLoopM, α, hgt, addTicksL]
      have hih := ih bestS bestBeta hrest
      rw [ht, List.length_cons, Nat.succ_mul]
      omega

/-- **Lemma 4.9** (`\label{prev_lemma}`, `main.tex:377`): the amortized two-pointer execution of
Algorithm 2 on a sorted line of `n` points runs in `O(n⁴)` operations (specifically at most
`6 * n⁴` operations whenever `3 ≤ k ≤ n`). -/
theorem lemma_lineDispersionAlgorithm_time {P : List ℝ} (hsort : P.Pairwise (· < ·))
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ P.length) :
    (lineDispersionAlgorithm P k).time ≤ 6 * P.length ^ 4 := by
  have hctx : ∀ c ∈ lineTriples P, c.ls.length + c.rs.length ≤ P.length := fun c hc ↦ by
    have hp := lineTriplesAux_ctx_props (revPrefix := []) (rest := P)
      List.Pairwise.nil hsort (fun _ h ↦ absurd h List.not_mem_nil) hc
    have h1 := hp.1
    simp only [List.length_nil, zero_add] at h1
    omega
  have h1 := lineOuterLoopM_time k (lineTriples P) ∅ 0 P.length hctx hkn
  rw [length_lineTriples] at h1
  have hchoose : P.length.choose 3 ≤ P.length ^ 3 := choose_three_le_pow_three P.length
  have hn3 : 3 ≤ P.length := hk3.trans hkn
  have hlin : 4 * P.length + 2 ≤ 6 * P.length := by omega
  have hmul : P.length.choose 3 * (4 * P.length + 2) ≤ P.length ^ 3 * (6 * P.length) :=
    Nat.mul_le_mul hchoose hlin
  have hpow : P.length ^ 3 * (6 * P.length) = 6 * P.length ^ 4 := by ring
  exact h1.trans (hpow ▸ hmul)

private structure TwoPtrInv (P : List ℝ) (α : ℝ) (S : Finset ℝ)
    (x₁ x₂ y₁ y₂ : ℝ) (ls rs : List ℝ) : Prop where
  card3 : 3 ≤ S.card
  subP : S ⊆ listToFinset P
  costS : α ≤ dispersionCost 2 S
  hx₁ : x₁ ∈ S
  hx₂ : x₂ ∈ S
  hx12 : x₁ < x₂
  hmin : ∀ u ∈ S, u = x₁ ∨ x₂ ≤ u
  hy₁ : y₁ ∈ S
  hy₂ : y₂ ∈ S
  hy12 : y₁ < y₂
  hmax : ∀ u ∈ S, u ≤ y₁ ∨ u = y₂
  hls_pw : ls.Pairwise (· > ·)
  hrs_pw : rs.Pairwise (· < ·)
  hls_sub : ∀ q ∈ ls, q ∈ P ∧ q < x₁
  hrs_sub : ∀ q ∈ rs, q ∈ P ∧ y₂ < q
  hskipL : ∀ q ∈ P, q < x₁ → q ∉ ls → x₂ - q < α
  hskipR : ∀ q ∈ P, y₂ < q → q ∉ rs → q - y₁ < α

private theorem twoPtrInv_insert_left [DecidableEq ℝ] {P : List ℝ} {α : ℝ} {S : Finset ℝ}
    {x₁ x₂ y₁ y₂ qL : ℝ} {ls rs ls' rs_rem : List ℝ}
    (h : TwoPtrInv P α S x₁ x₂ y₁ y₂ ls rs)
    (hlr : (dropUntilLeft x₂ α ls).ret = qL :: ls')
    (hrr : (dropUntilRight y₁ α rs).ret = rs_rem) :
    qL ∈ P ∧ qL ∉ S ∧ α ≤ dispersionCost 2 (insert qL S) ∧
      TwoPtrInv P α (insert qL S) qL x₁ y₁ y₂ ls' rs_rem := by
  have hl := dropUntilLeft_spec x₂ α ls
  have hr := dropUntilRight_spec y₁ α rs
  have hqL_in_ls : qL ∈ ls := hl.2.2.1 qL (by rw [hlr]; exact List.mem_cons_self ..)
  have hqL_P : qL ∈ P := (h.hls_sub qL hqL_in_ls).1
  have hqL_lt : qL < x₁ := (h.hls_sub qL hqL_in_ls).2
  have hqL_notS : qL ∉ S := fun hm ↦ by rcases h.hmin qL hm with rfl | h2 <;> linarith [h.hx12]
  have hqL_feas : α ≤ dispersionCost 2 (insert qL S) :=
    (le_dispersionCost_two_insert_left_iff h.card3 h.costS h.hx₁ h.hx₂ h.hx12 h.hmin hqL_lt).mpr
      (hl.2.2.2.2.1 qL ls' hlr)
  have hpwL_rem : (qL :: ls').Pairwise (· > ·) := hlr ▸ hl.2.2.2.2.2 h.hls_pw
  have hpwL' : ls'.Pairwise (· > ·) := (List.pairwise_cons.mp hpwL_rem).2
  have hls'_lt : ∀ q ∈ ls', q < qL := (List.pairwise_cons.mp hpwL_rem).1
  have hpwR' : rs_rem.Pairwise (· < ·) := hrr ▸ hr.2.2.2.2.2 h.hrs_pw
  refine ⟨hqL_P, hqL_notS, hqL_feas, ?_⟩
  refine
    { card3 := by rw [Finset.card_insert_of_notMem hqL_notS]; have := h.card3; omega
      subP := Finset.insert_subset (mem_listToFinset.mpr hqL_P) h.subP
      costS := hqL_feas
      hx₁ := Finset.mem_insert_self qL S
      hx₂ := Finset.mem_insert_of_mem h.hx₁
      hx12 := hqL_lt
      hmin := fun u hu ↦ by
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | huS
        · exact Or.inl rfl
        · right; rcases h.hmin u huS with rfl | h2 <;> linarith [h.hx12]
      hy₁ := Finset.mem_insert_of_mem h.hy₁
      hy₂ := Finset.mem_insert_of_mem h.hy₂
      hy12 := h.hy12
      hmax := fun u hu ↦ by
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | huS
        · left
          rcases h.hmax x₁ h.hx₁ with h1 | h1
          · linarith
          · rcases h.hmax x₂ h.hx₂ with h2 | h2 <;> linarith [h.hx12, h.hy12]
        · exact h.hmax u huS
      hls_pw := hpwL'
      hrs_pw := hpwR'
      hls_sub := fun q hq ↦
        ⟨(h.hls_sub q (hl.2.2.1 q (by rw [hlr]; exact List.mem_cons_of_mem qL hq))).1,
          hls'_lt q hq⟩
      hrs_sub := fun q hq ↦ h.hrs_sub q (hr.2.2.1 q (hrr ▸ hq))
      hskipL := fun q hqP hqlt hqnot ↦ by
        have hqnot_rem : q ∉ (dropUntilLeft x₂ α ls).ret := by
          rw [hlr, List.mem_cons]
          rintro (rfl | hm)
          · exact lt_irrefl _ hqlt
          · exact hqnot hm
        by_cases hqls : q ∈ ls
        · linarith [hl.2.2.2.1 q hqls hqnot_rem, h.hx12]
        · linarith [h.hskipL q hqP (hqlt.trans hqL_lt) hqls, h.hx12]
      hskipR := fun q hqP hqgt hqnot ↦ by
        have hqnot_rem : q ∉ (dropUntilRight y₁ α rs).ret := hrr ▸ hqnot
        by_cases hqrs : q ∈ rs
        · exact hr.2.2.2.1 q hqrs hqnot_rem
        · exact h.hskipR q hqP hqgt hqrs }

private theorem twoPtrInv_insert_right [DecidableEq ℝ] {P : List ℝ} {α : ℝ} {S : Finset ℝ}
    {x₁ x₂ y₁ y₂ qR : ℝ} {ls rs ls_rem rs' : List ℝ}
    (h : TwoPtrInv P α S x₁ x₂ y₁ y₂ ls rs)
    (hlr : (dropUntilLeft x₂ α ls).ret = ls_rem)
    (hrr : (dropUntilRight y₁ α rs).ret = qR :: rs') :
    qR ∈ P ∧ qR ∉ S ∧ α ≤ dispersionCost 2 (insert qR S) ∧
      TwoPtrInv P α (insert qR S) x₁ x₂ y₂ qR ls_rem rs' := by
  have hl := dropUntilLeft_spec x₂ α ls
  have hr := dropUntilRight_spec y₁ α rs
  have hqR_in_rs : qR ∈ rs := hr.2.2.1 qR (by rw [hrr]; exact List.mem_cons_self ..)
  have hqR_P : qR ∈ P := (h.hrs_sub qR hqR_in_rs).1
  have hqR_gt : y₂ < qR := (h.hrs_sub qR hqR_in_rs).2
  have hqR_notS : qR ∉ S := fun hm ↦ by rcases h.hmax qR hm with h1 | rfl <;> linarith [h.hy12]
  have hqR_feas : α ≤ dispersionCost 2 (insert qR S) :=
    (le_dispersionCost_two_insert_right_iff h.card3 h.costS h.hy₁ h.hy₂ h.hy12 h.hmax hqR_gt).mpr
      (hr.2.2.2.2.1 qR rs' hrr)
  have hpwR_rem : (qR :: rs').Pairwise (· < ·) := hrr ▸ hr.2.2.2.2.2 h.hrs_pw
  have hpwR' : rs'.Pairwise (· < ·) := (List.pairwise_cons.mp hpwR_rem).2
  have hrs'_gt : ∀ q ∈ rs', qR < q := (List.pairwise_cons.mp hpwR_rem).1
  have hpwL' : ls_rem.Pairwise (· > ·) := hlr ▸ hl.2.2.2.2.2 h.hls_pw
  refine ⟨hqR_P, hqR_notS, hqR_feas, ?_⟩
  refine
    { card3 := by rw [Finset.card_insert_of_notMem hqR_notS]; have := h.card3; omega
      subP := Finset.insert_subset (mem_listToFinset.mpr hqR_P) h.subP
      costS := hqR_feas
      hx₁ := Finset.mem_insert_of_mem h.hx₁
      hx₂ := Finset.mem_insert_of_mem h.hx₂
      hx12 := h.hx12
      hmin := fun u hu ↦ by
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | huS
        · right; rcases h.hmax x₂ h.hx₂ with h1 | rfl <;> linarith [h.hy12]
        · exact h.hmin u huS
      hy₁ := Finset.mem_insert_of_mem h.hy₂
      hy₂ := Finset.mem_insert_self qR S
      hy12 := hqR_gt
      hmax := fun u hu ↦ by
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | huS
        · exact Or.inr rfl
        · left; rcases h.hmax u huS with h1 | rfl <;> linarith [h.hy12]
      hls_pw := hpwL'
      hrs_pw := hpwR'
      hls_sub := fun q hq ↦ h.hls_sub q (hl.2.2.1 q (hlr ▸ hq))
      hrs_sub := fun q hq ↦
        ⟨(h.hrs_sub q (hr.2.2.1 q (by rw [hrr]; exact List.mem_cons_of_mem qR hq))).1,
          hrs'_gt q hq⟩
      hskipL := fun q hqP hqlt hqnot ↦ by
        have hqnot_rem : q ∉ (dropUntilLeft x₂ α ls).ret := hlr ▸ hqnot
        by_cases hqls : q ∈ ls
        · exact hl.2.2.2.1 q hqls hqnot_rem
        · exact h.hskipL q hqP hqlt hqls
      hskipR := fun q hqP hqgt hqnot ↦ by
        have hqnot_rem : q ∉ (dropUntilRight y₁ α rs).ret := by
          rw [hrr, List.mem_cons]
          rintro (rfl | hm)
          · exact lt_irrefl _ hqgt
          · exact hqnot hm
        by_cases hqrs : q ∈ rs
        · linarith [hr.2.2.2.1 q hqrs hqnot_rem, h.hy12]
        · linarith [h.hskipR q hqP (hqR_gt.trans hqgt) hqrs, h.hy12] }

private theorem lineInnerLoopM_spec {P : List ℝ} {α : ℝ} (steps : ℕ)
    {S : Finset ℝ} {x₁ x₂ y₁ y₂ : ℝ} {ls rs : List ℝ}
    (hinv : TwoPtrInv P α S x₁ x₂ y₁ y₂ ls rs) :
    ∀ Sk, (lineInnerLoopM α steps S x₁ x₂ y₁ y₂ ls rs).ret = some Sk →
      S ⊆ Sk ∧ Sk ⊆ listToFinset P ∧ Sk.card = S.card + steps ∧ α ≤ dispersionCost 2 Sk := by
  classical
  induction steps generalizing S x₁ x₂ y₁ y₂ ls rs with
  | zero =>
    intro Sk hSk
    simp only [lineInnerLoopM, TimeM.ret_pure, Option.some.injEq] at hSk
    subst hSk
    exact ⟨Finset.Subset.rfl, hinv.subP, by simp, hinv.costS⟩
  | succ steps ih =>
    intro Sk hSk
    cases hlr : (dropUntilLeft x₂ α ls).ret with
    | nil =>
      cases hrr : (dropUntilRight y₁ α rs).ret with
      | nil =>
        simp [lineInnerLoopM, hlr, hrr] at hSk
      | cons qR rs' =>
        have hstep : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).ret =
            (lineInnerLoopM α steps (insert qR S) x₁ x₂ y₂ qR [] rs').ret := by
          simp [lineInnerLoopM, hlr, hrr, addTicksL]
        rw [hstep] at hSk
        have ⟨_, hqnot, _, hinv'⟩ := twoPtrInv_insert_right hinv hlr hrr
        have hih := ih hinv' Sk hSk
        refine ⟨(Finset.subset_insert qR S).trans hih.1, hih.2.1, ?_, hih.2.2.2⟩
        rw [hih.2.2.1, Finset.card_insert_of_notMem hqnot]; omega
    | cons qL ls' =>
      cases hrr : (dropUntilRight y₁ α rs).ret with
      | nil =>
        have hstep : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).ret =
            (lineInnerLoopM α steps (insert qL S) qL x₁ y₁ y₂ ls' []).ret := by
          simp [lineInnerLoopM, hlr, hrr, addTicksL]
        rw [hstep] at hSk
        have ⟨_, hqnot, _, hinv'⟩ := twoPtrInv_insert_left hinv hlr hrr
        have hih := ih hinv' Sk hSk
        refine ⟨(Finset.subset_insert qL S).trans hih.1, hih.2.1, ?_, hih.2.2.2⟩
        rw [hih.2.2.1, Finset.card_insert_of_notMem hqnot]; omega
      | cons qR rs' =>
        by_cases hcmp : (x₁ - qL) + (x₂ - qL) ≤ (qR - y₂) + (qR - y₁)
        · have hstep : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).ret =
              (lineInnerLoopM α steps (insert qL S) qL x₁ y₁ y₂ ls' (qR :: rs')).ret := by
            simp [lineInnerLoopM, hlr, hrr, hcmp, addTicksL]
          rw [hstep] at hSk
          have ⟨_, hqnot, _, hinv'⟩ := twoPtrInv_insert_left hinv hlr hrr
          have hih := ih hinv' Sk hSk
          refine ⟨(Finset.subset_insert qL S).trans hih.1, hih.2.1, ?_, hih.2.2.2⟩
          rw [hih.2.2.1, Finset.card_insert_of_notMem hqnot]; omega
        · have hstep : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).ret =
              (lineInnerLoopM α steps (insert qR S) x₁ x₂ y₂ qR (qL :: ls') rs').ret := by
            simp [lineInnerLoopM, hlr, hrr, hcmp, addTicksL]
          rw [hstep] at hSk
          have ⟨_, hqnot, _, hinv'⟩ := twoPtrInv_insert_right hinv hlr hrr
          have hih := ih hinv' Sk hSk
          refine ⟨(Finset.subset_insert qR S).trans hih.1, hih.2.1, ?_, hih.2.2.2⟩
          rw [hih.2.2.1, Finset.card_insert_of_notMem hqnot]; omega

private theorem lineInnerLoopM_isSome_of_lineInv {P : List ℝ} {k : ℕ} {α : ℝ}
    (steps : ℕ) {S : Finset ℝ} {x₁ x₂ y₁ y₂ : ℝ} {ls rs : List ℝ}
    (hptr : TwoPtrInv P α S x₁ x₂ y₁ y₂ ls rs)
    (hline : LineInv P k α S) (hcard : S.card + steps ≤ k) :
    (lineInnerLoopM α steps S x₁ x₂ y₁ y₂ ls rs).ret.isSome := by
  classical
  induction steps generalizing S x₁ x₂ y₁ y₂ ls rs with
  | zero =>
    simp [lineInnerLoopM]
  | succ steps ih =>
    have hst := lineInv_step hline (by omega)
    have hnoInt := hline.noInt
    have hl := dropUntilLeft_spec x₂ α ls
    have hr := dropUntilRight_spec y₁ α rs
    -- Any feasible `q ∈ P \ S` lies in `(dropUntilLeft ...).ret` or `(dropUntilRight ...).ret`.
    have hfeas_mem : ∀ q ∈ P, q ∉ S → α ≤ dispersionCost 2 (insert q S) →
        (q < x₁ ∧ q ∈ (dropUntilLeft x₂ α ls).ret) ∨
        (y₂ < q ∧ q ∈ (dropUntilRight y₁ α rs).ret) := by
      intro q hqP hqnot hqfeas
      by_cases hlt : q < x₁
      · left
        refine ⟨hlt, ?_⟩
        have hqx2 : α ≤ x₂ - q :=
          (le_dispersionCost_two_insert_left_iff hptr.card3 hptr.costS hptr.hx₁ hptr.hx₂
            hptr.hx12 hptr.hmin hlt).mp hqfeas
        by_contra hnot_rem
        by_cases hqls : q ∈ ls
        · linarith [hl.2.2.2.1 q hqls hnot_rem]
        · linarith [hptr.hskipL q hqP hlt hqls]
      · right
        have hgt : y₂ < q := by
          by_contra hle
          have ha : ∃ a ∈ S, a < q :=
            ⟨x₁, hptr.hx₁, lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hqnot (h ▸ hptr.hx₁))⟩
          have hb : ∃ b ∈ S, q < b :=
            ⟨y₂, hptr.hy₂, lt_of_le_of_ne (not_lt.mp hle) (fun h ↦ hqnot (h.symm ▸ hptr.hy₂))⟩
          linarith [hnoInt q hqP hqnot ha hb]
        refine ⟨hgt, ?_⟩
        have hqy1 : α ≤ q - y₁ :=
          (le_dispersionCost_two_insert_right_iff hptr.card3 hptr.costS hptr.hy₁ hptr.hy₂
            hptr.hy12 hptr.hmax hgt).mp hqfeas
        by_contra hnot_rem
        by_cases hqrs : q ∈ rs
        · linarith [hr.2.2.2.1 q hqrs hnot_rem]
        · linarith [hptr.hskipR q hqP hgt hqrs]
    cases hlr : (dropUntilLeft x₂ α ls).ret with
    | nil =>
      cases hrr : (dropUntilRight y₁ α rs).ret with
      | nil =>
        exfalso
        obtain ⟨q, hqP, hqnot, hqfeas⟩ := hst.1
        rcases hfeas_mem q hqP hqnot hqfeas with ⟨_, hm⟩ | ⟨_, hm⟩
        · rw [hlr] at hm; exact List.not_mem_nil hm
        · rw [hrr] at hm; exact List.not_mem_nil hm
      | cons qR rs' =>
        have hstep : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).ret =
            (lineInnerLoopM α steps (insert qR S) x₁ x₂ y₂ qR [] rs').ret := by
          simp [lineInnerLoopM, hlr, hrr, addTicksL]
        rw [hstep]
        have ⟨hqRP, hqRnot, hqRfeas, hptr'⟩ := twoPtrInv_insert_right hptr hlr hrr
        have hqR_gt : y₂ < qR := (hptr.hrs_sub qR (hr.2.2.1 qR (by rw [hrr]; simp))).2
        have hpwR : (qR :: rs').Pairwise (· < ·) := hrr ▸ hr.2.2.2.2.2 hptr.hrs_pw
        have hminR : ∀ q ∈ P, q ∉ S → α ≤ dispersionCost 2 (insert q S) →
            pointCost 2 qR S ≤ pointCost 2 q S := by
          intro q hqP hqnot hqfeas
          rcases hfeas_mem q hqP hqnot hqfeas with ⟨_, hm⟩ | ⟨hqgt, hm⟩
          · rw [hlr] at hm; exact absurd hm List.not_mem_nil
          · rw [hrr, List.mem_cons] at hm
            rw [pointCost_two_of_gt_rightMax hptr.card3 hptr.hy₁ hptr.hy₂ hptr.hy12 hptr.hmax
                hqR_gt,
              pointCost_two_of_gt_rightMax hptr.card3 hptr.hy₁ hptr.hy₂ hptr.hy12 hptr.hmax hqgt]
            rcases hm with rfl | hm'
            · exact le_rfl
            · linarith [(List.pairwise_cons.mp hpwR).1 q hm']
        have hline' := hst.2 qR hqRP hqRnot hqRfeas hminR
        exact ih hptr' hline' (by rw [Finset.card_insert_of_notMem hqRnot]; omega)
    | cons qL ls' =>
      have hqL_lt : qL < x₁ := (hptr.hls_sub qL (hl.2.2.1 qL (by rw [hlr]; simp))).2
      have hpwL : (qL :: ls').Pairwise (· > ·) := hlr ▸ hl.2.2.2.2.2 hptr.hls_pw
      cases hrr : (dropUntilRight y₁ α rs).ret with
      | nil =>
        have hstep : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).ret =
            (lineInnerLoopM α steps (insert qL S) qL x₁ y₁ y₂ ls' []).ret := by
          simp [lineInnerLoopM, hlr, hrr, addTicksL]
        rw [hstep]
        have ⟨hqLP, hqLnot, hqLfeas, hptr'⟩ := twoPtrInv_insert_left hptr hlr hrr
        have hminL : ∀ q ∈ P, q ∉ S → α ≤ dispersionCost 2 (insert q S) →
            pointCost 2 qL S ≤ pointCost 2 q S := by
          intro q hqP hqnot hqfeas
          rcases hfeas_mem q hqP hqnot hqfeas with ⟨hqlt, hm⟩ | ⟨_, hm⟩
          · rw [hlr, List.mem_cons] at hm
            rw [pointCost_two_of_lt_leftMin hptr.card3 hptr.hx₁ hptr.hx₂ hptr.hx12 hptr.hmin
                hqL_lt,
              pointCost_two_of_lt_leftMin hptr.card3 hptr.hx₁ hptr.hx₂ hptr.hx12 hptr.hmin hqlt]
            rcases hm with rfl | hm'
            · exact le_rfl
            · linarith [(List.pairwise_cons.mp hpwL).1 q hm']
          · rw [hrr] at hm; exact absurd hm List.not_mem_nil
        have hline' := hst.2 qL hqLP hqLnot hqLfeas hminL
        exact ih hptr' hline' (by rw [Finset.card_insert_of_notMem hqLnot]; omega)
      | cons qR rs' =>
        have hqR_gt : y₂ < qR := (hptr.hrs_sub qR (hr.2.2.1 qR (by rw [hrr]; simp))).2
        have hpwR : (qR :: rs').Pairwise (· < ·) := hrr ▸ hr.2.2.2.2.2 hptr.hrs_pw
        by_cases hcmp : (x₁ - qL) + (x₂ - qL) ≤ (qR - y₂) + (qR - y₁)
        · have hstep : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).ret =
              (lineInnerLoopM α steps (insert qL S) qL x₁ y₁ y₂ ls' (qR :: rs')).ret := by
            simp [lineInnerLoopM, hlr, hrr, hcmp, addTicksL]
          rw [hstep]
          have ⟨hqLP, hqLnot, hqLfeas, hptr'⟩ := twoPtrInv_insert_left hptr hlr hrr
          have hminL : ∀ q ∈ P, q ∉ S → α ≤ dispersionCost 2 (insert q S) →
              pointCost 2 qL S ≤ pointCost 2 q S := by
            intro q hqP hqnot hqfeas
            rw [pointCost_two_of_lt_leftMin hptr.card3 hptr.hx₁ hptr.hx₂ hptr.hx12 hptr.hmin
              hqL_lt]
            rcases hfeas_mem q hqP hqnot hqfeas with ⟨hqlt, hm⟩ | ⟨hqgt, hm⟩
            · rw [hlr, List.mem_cons] at hm
              rw [pointCost_two_of_lt_leftMin hptr.card3 hptr.hx₁ hptr.hx₂ hptr.hx12 hptr.hmin
                hqlt]
              rcases hm with rfl | hm'
              · exact le_rfl
              · linarith [(List.pairwise_cons.mp hpwL).1 q hm']
            · rw [hrr, List.mem_cons] at hm
              rw [pointCost_two_of_gt_rightMax hptr.card3 hptr.hy₁ hptr.hy₂ hptr.hy12 hptr.hmax
                hqgt]
              rcases hm with rfl | hm'
              · exact hcmp
              · linarith [(List.pairwise_cons.mp hpwR).1 q hm']
          have hline' := hst.2 qL hqLP hqLnot hqLfeas hminL
          exact ih hptr' hline' (by rw [Finset.card_insert_of_notMem hqLnot]; omega)
        · have hstep : (lineInnerLoopM α (steps + 1) S x₁ x₂ y₁ y₂ ls rs).ret =
              (lineInnerLoopM α steps (insert qR S) x₁ x₂ y₂ qR (qL :: ls') rs').ret := by
            simp [lineInnerLoopM, hlr, hrr, hcmp, addTicksL]
          rw [hstep]
          have ⟨hqRP, hqRnot, hqRfeas, hptr'⟩ := twoPtrInv_insert_right hptr hlr hrr
          have hminR : ∀ q ∈ P, q ∉ S → α ≤ dispersionCost 2 (insert q S) →
              pointCost 2 qR S ≤ pointCost 2 q S := by
            intro q hqP hqnot hqfeas
            rw [pointCost_two_of_gt_rightMax hptr.card3 hptr.hy₁ hptr.hy₂ hptr.hy12 hptr.hmax
              hqR_gt]
            rcases hfeas_mem q hqP hqnot hqfeas with ⟨hqlt, hm⟩ | ⟨hqgt, hm⟩
            · rw [hlr, List.mem_cons] at hm
              rw [pointCost_two_of_lt_leftMin hptr.card3 hptr.hx₁ hptr.hx₂ hptr.hx12 hptr.hmin
                hqlt]
              rcases hm with rfl | hm'
              · linarith
              · linarith [(List.pairwise_cons.mp hpwL).1 q hm']
            · rw [hrr, List.mem_cons] at hm
              rw [pointCost_two_of_gt_rightMax hptr.card3 hptr.hy₁ hptr.hy₂ hptr.hy12 hptr.hmax
                hqgt]
              rcases hm with rfl | hm'
              · exact le_rfl
              · linarith [(List.pairwise_cons.mp hpwR).1 q hm']
          have hline' := hst.2 qR hqRP hqRnot hqRfeas hminR
          exact ih hptr' hline' (by rw [Finset.card_insert_of_notMem hqRnot]; omega)

private theorem twoPtrInv_of_ctx {P : List ℝ} (hsort : P.Pairwise (· < ·))
    {ctx : LineTripleCtx} (hctx : ctx ∈ lineTriples P) :
    by
      classical
      exact TwoPtrInv P (ctx.x₃ - ctx.x₁) ({ctx.x₁, ctx.x₂, ctx.x₃} : Finset ℝ)
        ctx.x₁ ctx.x₂ ctx.x₂ ctx.x₃ ctx.ls ctx.rs := by
  classical
  have hp := lineTriplesAux_ctx_props (revPrefix := []) (rest := P)
    List.Pairwise.nil hsort (fun _ h ↦ absurd h List.not_mem_nil) hctx
  rcases hp with ⟨_, h12, h23, hls_pw, hrs_pw, hls_lt, hrs_gt, hls_in, hrs_in,
    hx1P, hx2P, hx3P, hls_all, hrs_all⟩
  have h13 : ctx.x₁ < ctx.x₃ := h12.trans h23
  refine
    { card3 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt h12, ne_of_lt h13]),
          Finset.card_pair (ne_of_lt h23)]
      subP := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_listToFinset.mpr hx1P
        · exact mem_listToFinset.mpr hx2P
        · exact mem_listToFinset.mpr hx3P
      costS := by rw [dispersionCost_two_triple_real h12 h23]
      hx₁ := by simp
      hx₂ := by simp
      hx12 := h12
      hmin := fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr le_rfl
        · exact Or.inr h23.le
      hy₁ := by simp
      hy₂ := by simp
      hy12 := h23
      hmax := fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inl h12.le
        · exact Or.inl le_rfl
        · exact Or.inr rfl
      hls_pw := hls_pw
      hrs_pw := hrs_pw
      hls_sub := fun q hq ↦
        ⟨(hls_in q hq).resolve_left List.not_mem_nil, hls_lt q hq⟩
      hrs_sub := fun q hq ↦ ⟨hrs_in q hq, hrs_gt q hq⟩
      hskipL := fun q hqP hqlt hqnot ↦
        absurd (hls_all q (Or.inr hqP) hqlt) hqnot
      hskipR := fun q hqP hqgt hqnot ↦
        absurd (hrs_all q (Or.inr hqP) hqgt) hqnot }

private theorem lineOuterLoopM_spec {P : List ℝ} (hsort : P.Pairwise (· < ·)) (k : ℕ)
    (hk3 : 3 ≤ k) (ctxs : List LineTripleCtx) (hctxs : ∀ c ∈ ctxs, c ∈ lineTriples P)
    (bestS : Finset ℝ) (bestBeta : ℝ)
    (hinv : 0 < bestBeta → bestS ⊆ listToFinset P ∧ bestS.card = k ∧
      bestBeta ≤ dispersionCost 2 bestS) :
    let res := (lineOuterLoopM k ctxs bestS bestBeta).ret
    bestBeta ≤ res.2 ∧
      (0 < res.2 → res.1 ⊆ listToFinset P ∧ res.1.card = k ∧ res.2 ≤ dispersionCost 2 res.1) ∧
      (∀ c ∈ ctxs,
        (by
          classical
          exact (lineInnerLoopM (c.x₃ - c.x₁) (k - 3) ({c.x₁, c.x₂, c.x₃} : Finset ℝ)
            c.x₁ c.x₂ c.x₂ c.x₃ c.ls c.rs).ret.isSome = true) →
        c.x₃ - c.x₁ ≤ res.2) := by
  classical
  induction ctxs generalizing bestS bestBeta with
  | nil =>
    exact ⟨le_rfl, hinv, fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons ctx rest ih =>
    have hctx : ctx ∈ lineTriples P := hctxs ctx (List.mem_cons_self ..)
    have hrest : ∀ c ∈ rest, c ∈ lineTriples P := fun c hc ↦
      hctxs c (List.mem_cons_of_mem ctx hc)
    have hptr := twoPtrInv_of_ctx hsort hctx
    set α := ctx.x₃ - ctx.x₁
    set S₃ : Finset ℝ := {ctx.x₁, ctx.x₂, ctx.x₃}
    by_cases hgt : bestBeta < α
    · cases hloop :
        (lineInnerLoopM α (k - 3) S₃ ctx.x₁ ctx.x₂ ctx.x₂ ctx.x₃ ctx.ls ctx.rs).ret with
      | none =>
        have hret : (lineOuterLoopM k (ctx :: rest) bestS bestBeta).ret =
            (lineOuterLoopM k rest bestS bestBeta).ret := by
          simp [lineOuterLoopM, α, S₃, hgt, hloop, addTicksL]
        rw [hret]
        have ⟨hmono, hresInv, hresCands⟩ := ih hrest bestS bestBeta hinv
        refine ⟨hmono, hresInv, fun c hc his ↦ ?_⟩
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · rw [hloop] at his; simp at his
        · exact hresCands c hc his
      | some Sk =>
        have hret : (lineOuterLoopM k (ctx :: rest) bestS bestBeta).ret =
            (lineOuterLoopM k rest Sk α).ret := by
          simp [lineOuterLoopM, α, S₃, hgt, hloop, addTicksL]
        rw [hret]
        have hlspec := lineInnerLoopM_spec (k - 3) hptr Sk hloop
        have hS₃card : S₃.card = 3 := by
          have h13 := hptr.hx12.trans hptr.hy12
          dsimp [S₃]
          rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hptr.hx12, ne_of_lt h13]),
            Finset.card_pair (ne_of_lt hptr.hy12)]
        have hSkcard : Sk.card = k := by rw [hlspec.2.2.1, hS₃card]; omega
        have hih := ih hrest Sk α (fun _ ↦ ⟨hlspec.2.1, hSkcard, hlspec.2.2.2⟩)
        refine ⟨hgt.le.trans hih.1, hih.2.1, fun c hc his ↦ ?_⟩
        rw [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hih.1
        · exact hih.2.2 c hc his
    · have hret : (lineOuterLoopM k (ctx :: rest) bestS bestBeta).ret =
          (lineOuterLoopM k rest bestS bestBeta).ret := by
        simp [lineOuterLoopM, α, hgt, addTicksL]
      rw [hret]
      have ⟨hmono, hresInv, hresCands⟩ := ih hrest bestS bestBeta hinv
      refine ⟨hmono, hresInv, fun c hc his ↦ ?_⟩
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact (not_lt.mp hgt).trans hmono
      · exact hresCands c hc his

/-- **Theorem 4.10 (`O(n⁴)` amortized line realization)** (`main.tex:385`): on any sorted list
`P` of `n` points on a line (`P.Pairwise (· < ·)`) with `3 ≤ k ≤ n`, the amortized two-pointer
realization `lineDispersionAlgorithm P k` of Algorithm 2 returns an optimal `k`-element solution
for the `2`-dispersion problem in at most `6 * n⁴` operations. -/
theorem theorem_lineDispersionAlgorithm_optimal {P : List ℝ} (hsort : P.Pairwise (· < ·))
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ P.length) :
    let res := lineDispersionAlgorithm P k
    IsOptimalDispersion 2 (listToFinset P) k res.ret.1 ∧
      res.ret.2 = dispersionCost 2 res.ret.1 ∧
      res.time ≤ 6 * P.length ^ 4 := by
  classical
  have hnd : P.Nodup := hsort.imp (fun h ↦ ne_of_lt h)
  have hPcard : k ≤ (listToFinset P).card := by rw [card_listToFinset_of_nodup hnd]; exact hkn
  obtain ⟨Sstar, hopt⟩ := exists_isOptimalDispersion (γ := 2) hPcard
  obtain ⟨s₀, sᵣ, sₜ, hsol⟩ :=
    exists_isTwoSolutionPoint (S := Sstar) (by rw [hopt.card_eq]; exact hk3)
  have hcons := (lemma_line_solutionPoint_consecutive hsol).1
  obtain ⟨a, c, haS, hcS, hab, hbc, hS₃eq⟩ :
      ∃ a c : ℝ, a ∈ Sstar ∧ c ∈ Sstar ∧ a < s₀ ∧ s₀ < c ∧
        ({a, s₀, c} : Finset ℝ) = ({s₀, sᵣ, sₜ} : Finset ℝ) := by
    rcases hcons with ⟨hr, ht⟩ | ⟨ht, hr⟩
    · exact ⟨sᵣ, sₜ, hsol.mem_sᵣ, hsol.mem_sₜ, hr, ht, by ext x; simp; tauto⟩
    · exact ⟨sₜ, sᵣ, hsol.mem_sₜ, hsol.mem_sᵣ, ht, hr, by ext x; simp; tauto⟩
  obtain ⟨ctx, hctx, hx1, hx2, hx3⟩ := exists_mem_lineTriples hsort
    (mem_listToFinset.mp (hopt.subset haS))
    (mem_listToFinset.mp (hopt.subset hsol.mem_s₀))
    (mem_listToFinset.mp (hopt.subset hcS)) hab hbc
  have hptr := twoPtrInv_of_ctx hsort hctx
  have hInv₀_raw : LineInv P k (dispersionCost 2 ({s₀, sᵣ, sₜ} : Finset ℝ))
      ({s₀, sᵣ, sₜ} : Finset ℝ) := lineInv_init hopt hsol
  have hS₃ctx : ({ctx.x₁, ctx.x₂, ctx.x₃} : Finset ℝ) = {s₀, sᵣ, sₜ} := by
    rw [hx1, hx2, hx3, hS₃eq]
  have hαctx : ctx.x₃ - ctx.x₁ = dispersionCost 2 ({s₀, sᵣ, sₜ} : Finset ℝ) := by
    rw [← hS₃ctx, hx1, hx2, hx3, dispersionCost_two_triple_real hab hbc]
  have hInv₀ : LineInv P k (ctx.x₃ - ctx.x₁) ({ctx.x₁, ctx.x₂, ctx.x₃} : Finset ℝ) := by
    rw [hS₃ctx, hαctx]; exact hInv₀_raw
  have hcard3 : ({ctx.x₁, ctx.x₂, ctx.x₃} : Finset ℝ).card = 3 := by
    rw [hx1, hx2, hx3,
      Finset.card_insert_of_notMem (by simp [ne_of_lt hab, ne_of_lt (hab.trans hbc)]),
      Finset.card_pair (ne_of_lt hbc)]
  have hsucc := lineInnerLoopM_isSome_of_lineInv (k - 3) hptr hInv₀ (by rw [hcard3]; omega)
  have houter := lineOuterLoopM_spec hsort k hk3 (lineTriples P) (fun _ h ↦ h) ∅ 0
    (fun h ↦ absurd h (lt_irrefl 0))
  have hbeta_ge : ctx.x₃ - ctx.x₁ ≤ (lineDispersionAlgorithm P k).ret.2 :=
    houter.2.2 ctx hctx hsucc
  have hpos : 0 < ctx.x₃ - ctx.x₁ := by linarith [hab, hbc, hx1, hx3]
  have ⟨hsub, hcard, hcost_ge⟩ := houter.2.1 (lt_of_lt_of_le hpos hbeta_ge)
  have hopt_eq : ctx.x₃ - ctx.x₁ = dispersionCost 2 Sstar := by
    rw [hαctx, hsol.dispersionCost_triple]
  have hle_opt : dispersionCost 2 (lineDispersionAlgorithm P k).ret.1 ≤ dispersionCost 2 Sstar :=
    hopt.le_of_card_eq _ hsub hcard
  have hge_opt : dispersionCost 2 Sstar ≤ dispersionCost 2 (lineDispersionAlgorithm P k).ret.1 := by
    rw [← hopt_eq]; exact hbeta_ge.trans hcost_ge
  have hcost_eq : dispersionCost 2 (lineDispersionAlgorithm P k).ret.1 = dispersionCost 2 Sstar :=
    le_antisymm hle_opt hge_opt
  change (lineDispersionAlgorithm P k).ret.2 ≤
    dispersionCost 2 (lineDispersionAlgorithm P k).ret.1 at hcost_ge
  refine ⟨⟨hsub, hcard, fun T hTP hTcard ↦ by
    rw [hcost_eq]; exact hopt.le_of_card_eq T hTP hTcard⟩,
    by linarith, lemma_lineDispersionAlgorithm_time hsort hk3 hkn⟩

/-- **Clarification witness for Algorithm 2 line 10** (`\label{alphaline}`, `main.tex:214`):
on the `5`-point line instance `P = [0, 1, 10, 20, 30]` with `k = 4`, `S₃ = {0, 10, 20}`, and
`ρ = cost₂(S₃) = 20`, the unique unconstrained minimizer `q = 1 ∈ P \ S₃` of `pointCost 2 q S₃`
violates `dispersionCost 2 (insert 1 S₃) ≥ 20`, whereas `30 ∈ P \ S₃` is feasible. This confirms
that line 10 minimizes `pointCost` over feasible candidates `q ∈ P \ Sᵢ` with
`cost_γ(Sᵢ ∪ {q}) ≥ ρ`. -/
theorem algorithm2_line10_unconstrained_fails :
    ∃ (P : List ℝ) (S₃ : Finset ℝ) (qBad qGood : ℝ),
      P.Pairwise (· < ·) ∧ S₃ ⊆ listToFinset P ∧ S₃.card = 3 ∧
      qBad ∈ P ∧ qBad ∉ S₃ ∧ qGood ∈ P ∧ qGood ∉ S₃ ∧
      (∀ q ∈ P, q ∉ S₃ → q ≠ qBad → pointCost 2 qBad S₃ < pointCost 2 q S₃) ∧
      (by classical exact dispersionCost 2 (insert qBad S₃) < dispersionCost 2 S₃) ∧
      (by classical exact dispersionCost 2 S₃ ≤ dispersionCost 2 (insert qGood S₃)) := by
  classical
  let P : List ℝ := [0, 1, 10, 20, 30]
  let S₃ : Finset ℝ := {0, 10, 20}
  have hsort : P.Pairwise (· < ·) := by simp [P]; norm_num
  have hS₃card : S₃.card = 3 := by
    dsimp [S₃]
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  have hcostS₃ : dispersionCost 2 S₃ = 20 := by
    dsimp [S₃]
    rw [dispersionCost_two_triple_real (by norm_num) (by norm_num)]
    norm_num
  have hpc_bad : pointCost 2 (1 : ℝ) S₃ = 10 := by
    apply le_antisymm
    · have h := pointCost_two_le_add (p := (1 : ℝ)) (q₁ := 0) (q₂ := 10) (S := S₃)
        (by simp [S₃]) (by simp [S₃]) (by norm_num) (by norm_num) (by norm_num)
      simp only [Real.dist_eq] at h
      norm_num at h
      exact h
    · rw [le_pointCost_two_iff (by rw [hS₃card])]
      intro a ha b hb _ _ hab
      simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at ha hb
      simp only [Real.dist_eq]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · norm_num
      · norm_num
      · norm_num
      · exact absurd rfl hab
      · norm_num
      · norm_num
      · norm_num
      · exact absurd rfl hab
  have hpc_good : pointCost 2 (30 : ℝ) S₃ = 30 := by
    have h := pointCost_two_of_gt_rightMax (S := S₃) (y₁ := 10) (y₂ := 20) (q := 30)
      (by rw [hS₃card]) (by simp [S₃]) (by simp [S₃]) (by norm_num)
      (fun u hu ↦ by
        simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> [exact Or.inl (by norm_num);
          exact Or.inl le_rfl; exact Or.inr rfl])
      (by norm_num)
    linarith
  refine ⟨P, S₃, 1, 30, hsort, by intro x hx; simp [P, S₃] at hx ⊢; tauto, hS₃card,
    by simp [P], by simp [S₃], by simp [P], by simp [S₃], ?_, ?_, ?_⟩
  · intro q hqP hqnot hqne
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hqP
    rcases hqP with rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp [S₃]) hqnot
    · exact absurd rfl hqne
    · exact absurd (by simp [S₃]) hqnot
    · exact absurd (by simp [S₃]) hqnot
    · linarith
  · rw [hcostS₃]
    have h := dispersionCost_two_le_add (S := insert (1 : ℝ) S₃) (p := 1) (q₁ := 0) (q₂ := 10)
      (by simp) (by simp [S₃]) (by simp [S₃]) (by norm_num) (by norm_num) (by norm_num)
    simp only [Real.dist_eq] at h
    norm_num at h
    linarith
  · rw [hcostS₃]
    have hcard4 : 3 ≤ (insert (30 : ℝ) S₃).card := by
      rw [Finset.card_insert_of_notMem (by simp [S₃]), hS₃card]; omega
    rw [le_dispersionCost_two_real_iff hcard4]
    intro a ha b hb c hc hab hbc
    simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;> linarith

/-- Joint non-vacuity witness for the line `2`-dispersion theorems
(`theorem_lineDispersionAlgorithm_optimal` and `theorem_dispersionAlgorithm_two_line_optimal`)
on a concrete `5`-point sorted line with `k = 4`. -/
theorem witness_two_line_nonvacuous :
    ∃ (P : List ℝ) (k : ℕ) (Sstar : Finset ℝ),
      P.Pairwise (· < ·) ∧ P.Nodup ∧ 3 ≤ k ∧ k ≤ P.length ∧
      IsOptimalDispersion 2 (listToFinset P) k Sstar ∧
      0 < dispersionCost 2 Sstar := by
  let P : List ℝ := [0, 3, 10, 15, 25]
  have hsort : P.Pairwise (· < ·) := by simp [P]; norm_num
  have hnd : P.Nodup := hsort.imp (fun h ↦ ne_of_lt h)
  have hlen : 4 ≤ (listToFinset P).card := by rw [card_listToFinset_of_nodup hnd]; simp [P]
  obtain ⟨Sstar, hopt⟩ := exists_isOptimalDispersion (γ := 2) hlen
  exact ⟨P, 4, Sstar, hsort, hnd, by omega, by simp [P], hopt,
    dispersionCost_pos (by omega) (by rw [hopt.card_eq]; omega)⟩

end AmortizedLineAlgorithm

end Papers.arxiv_2105_09217


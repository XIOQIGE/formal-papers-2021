module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manolis Pitsikalis, Alexei Lisitsa, Shan
   Luo, "Representation and Processing of Instantaneous and Durative Temporal Phenomena",
   arXiv:2108.13365, https://arxiv.org/abs/2108.13365. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13365.Semantics

import Mathlib.Tactic.Linarith

/-!
# Linear-Time Algorithm 4 (`alg:before`) for Contiguous `before` on State Formulae

This module formalizes Appendix A.3 (`app:before`, Algorithm 4 `alg:before`,
`main.tex` lines 843–868) and incomplete intervals (line 669) of
*Representation and Processing of Instantaneous and Durative Temporal Phenomena*
(`arXiv:2108.13365`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2108_13365.IncompleteInterval`: an incomplete interval `[t, t_∘]` with a known
  starting instant `t : ℕ` and feasible domain `D_{t_∘} ⊆ ℕ` (line 669).
* `Papers.arxiv_2108_13365.beforeAlg`: repaired linear-time two-pointer Algorithm 4
  (`alg:before`, emitting `[φ_ints[i].ts, ψ_ints[y].te]` at line 859) with step counter.
* `Papers.arxiv_2108_13365.beforeAlgLiteral`: literal line-859 variant emitting
  `[φ_ints[i].ts, φ_ints[i].te]`, retained for the public counterexample witness.

## Main results

* `Papers.arxiv_2108_13365.beforeAlgLiteral_counterexample`: counterexample showing literal
  line 859 fails on `[[1, 3]]` before `[[5, 6]]` (outputs `[1, 3]` instead of `[1, 6]`).
* `Papers.arxiv_2108_13365.beforeAlg_steps_le`: exact linear complexity bound
  `steps ≤ 3 * |φ_ints| + |ψ_ints|` (line 845).
* `Papers.arxiv_2108_13365.mem_beforeAlg_complete_iff`: exact soundness and completeness of
  `(beforeAlg phiInts psiInts tq).complete` against declarative `beforeII` (lines 337–340).
* `Papers.arxiv_2108_13365.beforeAlg_incomplete_correct`: exact characterization of the
  incomplete interval set `BI_inc` produced by Algorithm 4 (lines 673, 862).
-/

public section

namespace Papers.arxiv_2108_13365

/-- Extract the finite endpoint of a `TimeInterval` as `Option ℕ`. -/
def endNat? (i : TimeInterval) : Option ℕ :=
  if i.IsFinite then some (ENat.toNat i.te) else none

@[simp] theorem endNat?_finite {ts te : ℕ} (h : ts < te) :
    endNat? (TimeInterval.finite ts te h) = some te := by
  simp [endNat?]

@[simp] theorem endNat?_infinite (ts : ℕ) :
    endNat? (TimeInterval.infinite ts) = none := by
  simp [endNat?]

theorem endNat?_eq_some_iff (i : TimeInterval) (a : ℕ) :
    endNat? i = some a ↔ i.te = (a : ℕ∞) := by
  unfold endNat?
  cases h : i.te with
  | top =>
    have hnf : ¬ i.IsFinite := by
      intro hf
      obtain ⟨n, hn⟩ := (TimeInterval.isFinite_iff i).mp hf
      rw [h] at hn
      simp at hn
    simp [hnf]
  | coe n =>
    have hf : i.IsFinite := (TimeInterval.isFinite_iff i).mpr ⟨n, h⟩
    simp [hf, ENat.natCast_inj]

theorem endNat?_eq_none_iff (i : TimeInterval) :
    endNat? i = none ↔ i.te = ⊤ := by
  unfold endNat?
  cases h : i.te with
  | top =>
    have hnf : ¬ i.IsFinite := by
      intro hf
      obtain ⟨n, hn⟩ := (TimeInterval.isFinite_iff i).mp hf
      rw [h] at hn
      simp at hn
    simp [hnf]
  | coe n =>
    have hf : i.IsFinite := (TimeInterval.isFinite_iff i).mpr ⟨n, h⟩
    simp [hf]

/-- An incomplete interval `i_inc = [ts, t_∘]` consisting of a known starting instant `ts ∈ ℕ` and
the domain `domain ⊆ ℕ` of feasible values for the unknown ending instant `t_∘` (line 669). -/
@[ext]
structure IncompleteInterval where
  /-- Known starting instant. -/
  ts : ℕ
  /-- Domain `D_{t_∘} ⊆ ℕ` of feasible unknown ending instants. -/
  domain : Set ℕ

/-- Create incomplete interval(s) for trailing interval(s) of `φ ∈ Φ⁻` in Algorithm 4 (line 862,
matching lines 673 and 676): a finite last interval `[ts, te]` yields `D_{t_∘} = [te + 2, ∞)`,
while an open interval `[ts, ∞)` yields `D_{t_∘} = [t_q + 2, ∞)`. -/
def createIncompleteBefore (rem : List TimeInterval) (tq : ℕ) : List IncompleteInterval :=
  match rem.getLast? with
  | none => []
  | some last =>
    match endNat? last with
    | some te => [⟨last.ts, {t : ℕ | te + 2 ≤ t}⟩]
    | none => [⟨last.ts, {t : ℕ | tq + 2 ≤ t}⟩]

theorem createIncompleteBefore_singleton_finite {ts te : ℕ} (h : ts < te) (tq : ℕ) :
    createIncompleteBefore [TimeInterval.finite ts te h] tq =
      [⟨ts, {t : ℕ | te + 2 ≤ t}⟩] := by
  simp only [createIncompleteBefore, List.getLast?_singleton,
    (endNat?_eq_some_iff (TimeInterval.finite ts te h) te).mpr rfl, TimeInterval.finite_ts]

/-- Inner `y`-pointer advance loop of Algorithm 4 (lines 852–854): skips intervals of `ψ_ints`
until finding the first interval with `a < y.ts`. Returns `(steps, remaining_ys)`. -/
def advanceY (a : ℕ) : List TimeInterval → ℕ × List TimeInterval
  | [] => (0, [])
  | y :: ys =>
    if a < y.ts then (1, y :: ys)
    else
      let (s, rem) := advanceY a ys
      (s + 1, rem)

/-- Inner `i`-pointer advance loop of Algorithm 4 (lines 856–858): advances from `cur` through
`xs` to the last interval whose endpoint is strictly less than `b`. Returns
`(steps, best, remaining_xs)`. -/
def advanceI (cur : TimeInterval) (xs : List TimeInterval) (b : ℕ) :
    ℕ × TimeInterval × List TimeInterval :=
  match xs with
  | [] => (0, cur, [])
  | x :: rest =>
    if x.te < (b : ℕ∞) then
      let (s, best, rem) := advanceI x rest b
      (s + 1, best, rem)
    else
      (1, cur, x :: rest)

/-- Result bundle of Algorithm 4 (`alg:before`): complete intervals `BI`, incomplete intervals
`BI_inc`, and exact loop step count. -/
structure BeforeAlgResult where
  /-- Computed complete intervals `BI`. -/
  complete : List TimeInterval
  /-- Computed incomplete intervals `BI_inc`. -/
  incomplete : List IncompleteInterval
  /-- Exact count of inner and outer pointer iterations. -/
  steps : ℕ

private lemma advanceI_length_le (cur : TimeInterval) (xs : List TimeInterval) (b : ℕ) :
    (advanceI cur xs b).2.2.length ≤ xs.length := by
  induction xs generalizing cur with
  | nil => simp [advanceI]
  | cons x rest ih =>
    simp only [advanceI]
    split_ifs
    · exact Nat.le_succ_of_le (ih x)
    · exact le_rfl

/-- Repaired Algorithm 4 (`alg:before`, lines 846–868): computes complete intervals `BI` (with
repaired endpoint `[φ[i].ts, ψ[y].te]` at line 859), incomplete intervals `BI_inc`, and exact
pointer-step count in linear time `O(|φ_ints| + |ψ_ints|)`. -/
def beforeAlg (phiInts psiInts : List TimeInterval) (tq : ℕ) : BeforeAlgResult :=
  match phiInts with
  | [] => ⟨[], [], 0⟩
  | x :: xs =>
    match endNat? x with
    | none => ⟨[], createIncompleteBefore (x :: xs) tq, 1⟩
    | some a =>
      let resY := advanceY a psiInts
      match resY.2 with
      | [] => ⟨[], createIncompleteBefore (x :: xs) tq, resY.1 + 1⟩
      | y :: yrest =>
        let resI := advanceI x xs y.ts
        have _hlen : resI.2.2.length < (x :: xs).length := by
          have := advanceI_length_le x xs y.ts
          simpa [resI] using Nat.lt_succ_of_le this
        let recRes := beforeAlg resI.2.2 (y :: yrest) tq
        match endNat? resI.2.1 with
        | some _ =>
          if hlt : (resI.2.1.ts : ℕ∞) < y.te then
            ⟨⟨resI.2.1.ts, y.te, hlt⟩ :: recRes.complete, recRes.incomplete,
              resY.1 + resI.1 + 1 + recRes.steps⟩
          else
            ⟨recRes.complete, recRes.incomplete, resY.1 + resI.1 + 1 + recRes.steps⟩
        | none =>
          ⟨recRes.complete, recRes.incomplete, resY.1 + resI.1 + 1 + recRes.steps⟩
termination_by phiInts.length

private lemma beforeAlg_nil (psiInts : List TimeInterval) (tq : ℕ) :
    beforeAlg [] psiInts tq = ⟨[], [], 0⟩ := by
  conv_lhs => unfold beforeAlg

private lemma beforeAlg_cons_none {x : TimeInterval} {xs psiInts : List TimeInterval} {tq : ℕ}
    (hx : endNat? x = none) :
    beforeAlg (x :: xs) psiInts tq = ⟨[], createIncompleteBefore (x :: xs) tq, 1⟩ := by
  conv_lhs => unfold beforeAlg
  simp only [hx]

private lemma beforeAlg_cons_some_nil {x : TimeInterval} {xs psiInts : List TimeInterval}
    {tq a : ℕ} (hx : endNat? x = some a) (hys : (advanceY a psiInts).2 = []) :
    beforeAlg (x :: xs) psiInts tq =
      ⟨[], createIncompleteBefore (x :: xs) tq, (advanceY a psiInts).1 + 1⟩ := by
  conv_lhs => unfold beforeAlg
  simp only [hx, hys]

private lemma beforeAlg_cons_some_cons_steps {x : TimeInterval} {xs psiInts : List TimeInterval}
    {tq a : ℕ} {y : TimeInterval} {yrest : List TimeInterval}
    (hx : endNat? x = some a) (hys : (advanceY a psiInts).2 = y :: yrest) :
    (beforeAlg (x :: xs) psiInts tq).steps =
      (advanceY a psiInts).1 + (advanceI x xs y.ts).1 + 1 +
        (beforeAlg (advanceI x xs y.ts).2.2 (y :: yrest) tq).steps := by
  conv_lhs => unfold beforeAlg
  simp only [hx, hys]
  cases endNat? (advanceI x xs y.ts).2.1 with
  | none => rfl
  | some _ => split_ifs <;> rfl

private lemma beforeAlg_cons_finite_cons {x : TimeInterval} {xs psiInts : List TimeInterval}
    {tq a aBest : ℕ} {y : TimeInterval} {yrest : List TimeInterval}
    (hx : endNat? x = some a)
    (hys : (advanceY a psiInts).2 = y :: yrest)
    (hbest : endNat? (advanceI x xs y.ts).2.1 = some aBest)
    (hlt : ((advanceI x xs y.ts).2.1.ts : ℕ∞) < y.te) :
    beforeAlg (x :: xs) psiInts tq =
      ⟨⟨(advanceI x xs y.ts).2.1.ts, y.te, hlt⟩ ::
          (beforeAlg (advanceI x xs y.ts).2.2 (y :: yrest) tq).complete,
        (beforeAlg (advanceI x xs y.ts).2.2 (y :: yrest) tq).incomplete,
        (advanceY a psiInts).1 + (advanceI x xs y.ts).1 + 1 +
          (beforeAlg (advanceI x xs y.ts).2.2 (y :: yrest) tq).steps⟩ := by
  conv_lhs => unfold beforeAlg
  simp only [hx, hys, hbest, hlt, dite_true]

/-- Literal Algorithm 4 output at line 859 (`BI.append([φ_ints[i].start, φ_ints[i].end])`),
retained to state the public counterexample theorem (`beforeAlgLiteral_counterexample`). -/
def beforeAlgLiteral (phiInts psiInts : List TimeInterval) : List TimeInterval :=
  match phiInts with
  | [] => []
  | x :: xs =>
    match endNat? x with
    | none => []
    | some a =>
      match (advanceY a psiInts).2 with
      | [] => []
      | y :: yrest =>
        let resI := advanceI x xs y.ts
        have _hlen : resI.2.2.length < (x :: xs).length := by
          have := advanceI_length_le x xs y.ts
          simpa [resI] using Nat.lt_succ_of_le this
        resI.2.1 :: beforeAlgLiteral resI.2.2 (y :: yrest)
termination_by phiInts.length

/-- **Source Discrepancy Witness 4 (`main.tex:859`, Algorithm 4)**: on the single-pair input
`φ_ints = [[1, 3]]` and `ψ_ints = [[5, 6]]` (from the paper's own example on line 367), literal
line 859 (`[φ_ints[i].start, φ_ints[i].end]`) outputs `[1, 3]` instead of `[1, 6]`, whereas
repaired `beforeAlg` outputs `[1, 6]`. -/
theorem beforeAlgLiteral_counterexample :
    let i13 := TimeInterval.finite 1 3 (by decide)
    let i56 := TimeInterval.finite 5 6 (by decide)
    let i16 := TimeInterval.finite 1 6 (by decide)
    beforeAlgLiteral [i13] [i56] = [i13] ∧
    (beforeAlg [i13] [i56] 10).complete = [i16] ∧
    i13 ∉ beforeII {i13} {i56} ∧
    i16 ∈ beforeII {i13} {i56} := by
  intro i13 i56 i16
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => unfold beforeAlgLiteral
    simp only [i13, i56, endNat?_finite, advanceY, TimeInterval.finite_ts,
      show (3 : ℕ) < 5 by decide, ↓reduceIte, advanceI]
    congr 1
    conv_lhs => unfold beforeAlgLiteral
  · have hys : (advanceY 3 [i56]).2 = [i56] := by
      simp [advanceY, i56]
    have hlt16 : ((advanceI i13 [] i56.ts).2.1.ts : ℕ∞) < i56.te :=
      ENat.natCast_lt_natCast.mpr (by decide)
    rw [beforeAlg_cons_finite_cons (a := 3) (aBest := 3) (endNat?_finite _) hys
      (by simp [advanceI]) hlt16]
    simp only [advanceI, beforeAlg_nil]
    rfl
  · rw [mem_beforeII_iff]
    rintro ⟨te, hte, a, b, ha, hb, hab, hA, hB, _, _⟩
    have hte3 : te = 3 := ENat.natCast_inj.mp (hte.symm.trans (TimeInterval.finite_te (by decide)))
    have hb5 : b = 5 := congrArg TimeInterval.ts hB
    omega
  · rw [mem_beforeII_iff]
    refine ⟨6, rfl, 3, 5, by decide, by decide, by decide, rfl, rfl, ?_, ?_⟩
    · rintro ⟨ts', a', h', hmem, h1, h2⟩
      have : a' = 3 := ENat.natCast_inj.mp (congrArg TimeInterval.te hmem)
      omega
    · rintro ⟨b', te', h', hmem, h1, h2⟩
      have : b' = 5 := congrArg TimeInterval.ts hmem
      omega

/-! ### Exact Correctness & Linear-Time Complexity of Repaired Algorithm 4 (`alg:before`) -/

private lemma advanceY_spec (a : ℕ) (ys : List TimeInterval) :
    (advanceY a ys).1 ≤ ys.length - (advanceY a ys).2.length + 1 ∧
    ∃ pref : List TimeInterval,
      ys = pref ++ (advanceY a ys).2 ∧
      (∀ y ∈ pref, y.ts ≤ a) ∧
      match (advanceY a ys).2 with
      | [] => True
      | y :: _ => a < y.ts := by
  induction ys with
  | nil =>
    exact ⟨by simp [advanceY], [], rfl, fun _ h => absurd h List.not_mem_nil, trivial⟩
  | cons y rest ih =>
    simp only [advanceY]
    split_ifs with hlt
    · exact ⟨by simp, [], rfl, fun _ h => absurd h List.not_mem_nil, hlt⟩
    · rcases ih with ⟨hsteps, pref, hsplit, hle, hhead⟩
      refine ⟨?_, y :: pref, by rw [List.cons_append, ← hsplit], ?_, hhead⟩
      · have hsub : (advanceY a rest).2.length ≤ rest.length := by
          have := congrArg List.length hsplit
          simp only [List.length_append] at this
          omega
        simp only [List.length_cons]
        omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hp
        · exact not_lt.mp hlt
        · exact hle z hp

private lemma advanceI_spec (cur : TimeInterval) (xs : List TimeInterval) (b : ℕ)
    (hcur : cur.te < (b : ℕ∞)) :
    (advanceI cur xs b).1 ≤ xs.length - (advanceI cur xs b).2.2.length + 1 ∧
    (advanceI cur xs b).2.1.te < (b : ℕ∞) ∧
    ∃ pref : List TimeInterval,
      cur :: xs = pref ++ (advanceI cur xs b).2.1 :: (advanceI cur xs b).2.2 ∧
      (∀ x ∈ pref, x.te < (b : ℕ∞)) ∧
      match (advanceI cur xs b).2.2 with
      | [] => True
      | z :: _ => (b : ℕ∞) ≤ z.te := by
  induction xs generalizing cur with
  | nil =>
    exact ⟨by simp [advanceI], hcur, [], rfl, fun _ h => absurd h List.not_mem_nil, trivial⟩
  | cons x rest ih =>
    simp only [advanceI]
    split_ifs with hlt
    · rcases ih x hlt with ⟨hsteps, hbest, pref, hsplit, hpref, hnext⟩
      refine ⟨?_, hbest, cur :: pref, by rw [List.cons_append, ← hsplit], ?_, hnext⟩
      · have hsub := advanceI_length_le x rest b
        simp only [List.length_cons]
        have hstep1 : (advanceI x rest b).1 + 1 ≤
            rest.length - (advanceI x rest b).2.2.length + 2 :=
          Nat.add_le_add_right hsteps 1
        have hsub1 : rest.length - (advanceI x rest b).2.2.length + 1 =
            rest.length + 1 - (advanceI x rest b).2.2.length := by
          omega
        linarith
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hp
        · exact hcur
        · exact hpref z hp
    · exact ⟨by simp, hcur, [], rfl, fun _ h => absurd h List.not_mem_nil, not_lt.mp hlt⟩

/-- **Linear Complexity of Algorithm 4 (`alg:before`, line 845)**:
the total number of pointer steps executed by `beforeAlg phiInts psiInts tq` is bounded linearly
by `3 * phiInts.length + psiInts.length`. -/
theorem beforeAlg_steps_le (phiInts psiInts : List TimeInterval) (tq : ℕ) :
    (beforeAlg phiInts psiInts tq).steps ≤ 3 * phiInts.length + psiInts.length := by
  match phiInts with
  | [] => rw [beforeAlg_nil]; simp
  | x :: xs =>
    cases hx : endNat? x with
    | none =>
      rw [beforeAlg_cons_none hx]
      simp only [List.length_cons]
      omega
    | some a =>
      have hy := advanceY_spec a psiInts
      rcases hy with ⟨hsy, prefY, hsplitY, _, hheadY⟩
      have hylen : (advanceY a psiInts).2.length ≤ psiInts.length := by
        have := congrArg List.length hsplitY
        simp only [List.length_append] at this
        omega
      cases hys' : (advanceY a psiInts).2 with
      | nil =>
        rw [beforeAlg_cons_some_nil hx hys']
        simp only [hys', List.length_nil, Nat.sub_zero] at hsy
        simp only [List.length_cons]
        omega
      | cons y yrest =>
        have hlt_ay : a < y.ts := by simpa [hys'] using hheadY
        have hxa : x.te = (a : ℕ∞) := (endNat?_eq_some_iff x a).mp hx
        have hi :=
          advanceI_spec x xs y.ts (by rw [hxa]; exact ENat.natCast_lt_natCast.mpr hlt_ay)
        rcases hi with ⟨hsi, _, _, _, _, _⟩
        have hilen : (advanceI x xs y.ts).2.2.length ≤ xs.length := advanceI_length_le x xs y.ts
        have hrec := beforeAlg_steps_le (advanceI x xs y.ts).2.2 (y :: yrest) tq
        have hylen' : (y :: yrest).length ≤ psiInts.length := by simpa [hys'] using hylen
        have hsy' : (advanceY a psiInts).1 ≤ psiInts.length - (y :: yrest).length + 1 := by
          simpa [hys'] using hsy
        rw [beforeAlg_cons_some_cons_steps hx hys']
        simp only [List.length_cons] at hrec hylen' hsy' ⊢
        omega
termination_by phiInts.length

/-- Strict separation order on a finite list of finite intervals (the exact precondition of
Algorithm 4 for `φ, ψ ∈ Φ⁻`, line 845). -/
def IsOrderedFiniteStateList (xs : List TimeInterval) : Prop :=
  xs.Pairwise (fun u v => u.te < (v.ts : ℕ∞)) ∧ ∀ x ∈ xs, x.IsFinite

theorem isOrderedFiniteStateList_iff (xs : List TimeInterval) :
    IsOrderedFiniteStateList xs ↔
      xs.Pairwise (fun u v => u.te < (v.ts : ℕ∞)) ∧ ∀ x ∈ xs, x.IsFinite := by
  rfl

private lemma pairwise_te_lt_of_sep {xs : List TimeInterval}
    (hpw : xs.Pairwise (fun u v => u.te < (v.ts : ℕ∞))) :
    xs.Pairwise (fun u v => u.te < v.te) :=
  hpw.imp fun {_ v} h => lt_trans h v.lt

private lemma pairwise_ts_lt_of_sep {xs : List TimeInterval}
    (hpw : xs.Pairwise (fun u v => u.te < (v.ts : ℕ∞))) :
    xs.Pairwise (fun u v => u.ts < v.ts) :=
  hpw.imp fun {u _} h => ENat.natCast_lt_natCast.mp (lt_trans u.lt h)

private lemma beforeAlg_complete_correct
    (phiInts psiInts : List TimeInterval) (tq : ℕ)
    (hphi : IsOrderedFiniteStateList phiInts)
    (hpsi : IsOrderedFiniteStateList psiInts)
    (i : TimeInterval) :
    i ∈ (beforeAlg phiInts psiInts tq).complete ↔
      i ∈ beforeII {j : TimeInterval | j ∈ phiInts} {j : TimeInterval | j ∈ psiInts} := by
  match phiInts with
  | [] =>
    rw [beforeAlg_nil]
    simp only [List.not_mem_nil, false_iff]
    rw [mem_beforeII_iff]
    rintro ⟨_, _, _, _, _, _, _, hA, _⟩
    exact hA
  | x :: xs =>
    have hx_fin : x.IsFinite := hphi.2 x List.mem_cons_self
    obtain ⟨a, hxa⟩ := (TimeInterval.isFinite_iff x).mp hx_fin
    have hx_opt : endNat? x = some a := (endNat?_eq_some_iff x a).mpr hxa
    have hphi_pw := hphi.1
    rw [List.pairwise_cons] at hphi_pw
    have hy := advanceY_spec a psiInts
    rcases hy with ⟨_, prefY, hsplitY, hprefY, hheadY⟩
    cases hys' : (advanceY a psiInts).2 with
    | nil =>
      have hys_all : ∀ y ∈ psiInts, y.ts ≤ a := by
        rw [hsplitY, hys', List.append_nil]
        exact hprefY
      rw [beforeAlg_cons_some_nil hx_opt hys']
      simp only [List.not_mem_nil, false_iff]
      rw [mem_beforeII_iff]
      rintro ⟨te, _, a', b', ha', _, hab', hA, hB, _, _⟩
      have hb_le : b' ≤ a := by
        have := hys_all (TimeInterval.finite b' te _) hB
        simpa using this
      have ha_le : a ≤ a' := by
        rcases List.mem_cons.mp hA with h1 | hrest
        · have := congrArg TimeInterval.te h1
          rw [TimeInterval.finite_te, hxa] at this
          exact le_of_eq (ENat.natCast_inj.mp this).symm
        · have hlt := hphi_pw.1 (TimeInterval.finite i.ts a' ha') hrest
          rw [hxa, TimeInterval.finite_ts] at hlt
          have hlt' := ENat.natCast_lt_natCast.mp hlt
          omega
      omega
    | cons y yrest =>
      have hlt_ay : a < y.ts := by simpa [hys'] using hheadY
      have hi_spec :=
        advanceI_spec x xs y.ts (by rw [hxa]; exact ENat.natCast_lt_natCast.mpr hlt_ay)
      rcases hi_spec with ⟨_, hbest_lt, prefI, hsplitI, _, hnextI⟩
      set best := (advanceI x xs y.ts).2.1
      set xs' := (advanceI x xs y.ts).2.2
      have _hlen : xs'.length < (x :: xs).length := by
        have := advanceI_length_le x xs y.ts
        simpa [xs'] using Nat.lt_succ_of_le this
      have hbest_in : best ∈ x :: xs := by
        rw [hsplitI]; exact List.mem_append_right _ List.mem_cons_self
      have hbest_fin : best.IsFinite := hphi.2 best hbest_in
      obtain ⟨aBest, haBest⟩ := (TimeInterval.isFinite_iff best).mp hbest_fin
      have hbest_opt : endNat? best = some aBest := (endNat?_eq_some_iff best aBest).mpr haBest
      have haBest_lt : aBest < y.ts := ENat.natCast_lt_natCast.mp (haBest ▸ hbest_lt)
      have hy_in : y ∈ psiInts := by
        rw [hsplitY, hys']; exact List.mem_append_right _ List.mem_cons_self
      have hy_fin : y.IsFinite := hpsi.2 y hy_in
      obtain ⟨teY, hteY⟩ := (TimeInterval.isFinite_iff y).mp hy_fin
      have hy_lt : y.ts < teY := TimeInterval.ts_lt_of_te_eq hteY
      have hbest_ts_lt : best.ts < aBest := TimeInterval.ts_lt_of_te_eq haBest
      have hbest_lt_yte : (best.ts : ℕ∞) < y.te := by
        rw [hteY]; exact ENat.natCast_lt_natCast.mpr (by omega)
      have hxs'_ord : IsOrderedFiniteStateList xs' := by
        refine ⟨?_, fun z hz => hphi.2 z (by
          rw [hsplitI]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))⟩
        have hpw_app := hphi.1
        rw [hsplitI, List.pairwise_append] at hpw_app
        exact (List.pairwise_cons.mp hpw_app.2.1).2
      have hys'_ord : IsOrderedFiniteStateList (y :: yrest) := by
        refine ⟨?_, fun z hz => hpsi.2 z (by rw [hsplitY, hys']; exact List.mem_append_right _ hz)⟩
        have hpw_app := hpsi.1
        rw [hsplitY, hys', List.pairwise_append] at hpw_app
        exact hpw_app.2.1
      have hrec := beforeAlg_complete_correct xs' (y :: yrest) tq hxs'_ord hys'_ord i
      rw [beforeAlg_cons_finite_cons hx_opt hys' hbest_opt hbest_lt_yte]
      dsimp only
      rw [List.mem_cons, hrec]
      have hpw_phi_te := pairwise_te_lt_of_sep hphi.1
      rw [hsplitI, List.pairwise_append] at hpw_phi_te
      have hpw_psi_ts := pairwise_ts_lt_of_sep hpsi.1
      rw [hsplitY, hys', List.pairwise_append] at hpw_psi_ts
      have ha_le_aBest : a ≤ aBest := by
        have hx_in_split : x ∈ prefI ++ best :: xs' := hsplitI ▸ List.mem_cons_self
        rcases List.mem_append.mp hx_in_split with hx_p | hx_r
        · have hlt := hpw_phi_te.2.2 x hx_p best List.mem_cons_self
          rw [hxa, haBest] at hlt
          exact le_of_lt (ENat.natCast_lt_natCast.mp hlt)
        · rcases List.mem_cons.mp hx_r with hxb | hx_t
          · rw [hxb] at hxa
            exact le_of_eq (ENat.natCast_inj.mp (hxa.symm.trans haBest))
          · exfalso
            have hlt2 := (List.pairwise_cons.mp hpw_phi_te.2.1).1 x hx_t
            rcases List.mem_cons.mp hbest_in with hbx | hb_xs
            · rw [hbx] at hlt2
              exact lt_irrefl _ hlt2
            · have hlt := hphi_pw.1 best hb_xs
              exact lt_irrefl _ (lt_trans (lt_trans hlt best.lt) hlt2)
      constructor
      · rintro (rfl | hrec_mem)
        · rw [mem_beforeII_iff]
          refine ⟨teY, hteY, aBest, y.ts, hbest_ts_lt, hy_lt, haBest_lt, ?_, ?_, ?_, ?_⟩
          · have heq : TimeInterval.finite best.ts aBest hbest_ts_lt = best :=
              TimeInterval.ext rfl haBest.symm
            rw [heq]; exact hbest_in
          · have heq : TimeInterval.finite y.ts teY hy_lt = y :=
              TimeInterval.ext rfl hteY.symm
            rw [heq]; exact hy_in
          · rintro ⟨ts', a', h', hmem, h1, h2⟩
            have hmem' : TimeInterval.finite ts' a' h' ∈ prefI ++ best :: xs' := hsplitI ▸ hmem
            rcases List.mem_append.mp hmem' with hp | hr
            · have hlt := hpw_phi_te.2.2 _ hp best List.mem_cons_self
              rw [TimeInterval.finite_te, haBest] at hlt
              have := ENat.natCast_lt_natCast.mp hlt
              omega
            · rcases List.mem_cons.mp hr with heq | ht
              · have := congrArg TimeInterval.te heq
                rw [TimeInterval.finite_te, haBest] at this
                have := ENat.natCast_inj.mp this
                omega
              · cases hxs'_eq : xs' with
                | nil => rw [hxs'_eq] at ht; exact List.not_mem_nil ht
                | cons z zrest =>
                  rw [hxs'_eq] at hnextI ht
                  dsimp only at hnextI
                  rcases List.mem_cons.mp ht with rfl | hz
                  · rw [TimeInterval.finite_te] at hnextI
                    have := ENat.natCast_le_natCast.mp hnextI
                    omega
                  · have hpw_z' : (z :: zrest).Pairwise (fun u v => u.te < v.te) := by
                      have h1' := (List.pairwise_cons.mp hpw_phi_te.2.1).2
                      rwa [hxs'_eq] at h1'
                    have hlt_z' := (List.pairwise_cons.mp hpw_z').1 _ hz
                    have hle_z := le_trans hnextI (le_of_lt hlt_z')
                    rw [TimeInterval.finite_te] at hle_z
                    have := ENat.natCast_le_natCast.mp hle_z
                    omega
          · rintro ⟨b', te', h', hmem, h1, h2⟩
            have hmem' : TimeInterval.finite b' te' h' ∈ prefY ++ y :: yrest := by
              rw [← hys', ← hsplitY]; exact hmem
            rcases List.mem_append.mp hmem' with hp | hr
            · have hle := hprefY _ hp
              rw [TimeInterval.finite_ts] at hle
              omega
            · rcases List.mem_cons.mp hr with heq | ht
              · have := congrArg TimeInterval.ts heq
                rw [TimeInterval.finite_ts] at this
                omega
              · have hlt := (List.pairwise_cons.mp hpw_psi_ts.2.1).1 _ ht
                rw [TimeInterval.finite_ts] at hlt
                omega
        · rw [mem_beforeII_iff] at hrec_mem ⊢
          rcases hrec_mem with ⟨te, hte, a', b', ha', hb', hab', hA, hB, hnoA, hnoB⟩
          have hA_full : TimeInterval.finite i.ts a' ha' ∈ x :: xs := by
            rw [hsplitI]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hA)
          have hB_full : TimeInterval.finite b' te hb' ∈ psiInts := by
            rw [hsplitY, hys']; exact List.mem_append_right _ hB
          refine ⟨te, hte, a', b', ha', hb', hab', hA_full, hB_full, ?_, ?_⟩
          · rintro ⟨ts'', a'', h'', hmem, h1, h2⟩
            have hmem' : TimeInterval.finite ts'' a'' h'' ∈ prefI ++ best :: xs' := hsplitI ▸ hmem
            have hlt_best_a' : aBest < a' := by
              have hlt := (List.pairwise_cons.mp hpw_phi_te.2.1).1 _ hA
              rw [haBest, TimeInterval.finite_te] at hlt
              exact ENat.natCast_lt_natCast.mp hlt
            rcases List.mem_append.mp hmem' with hp | hr
            · have hlt := hpw_phi_te.2.2 _ hp best List.mem_cons_self
              rw [TimeInterval.finite_te, haBest] at hlt
              have := ENat.natCast_lt_natCast.mp hlt
              omega
            · rcases List.mem_cons.mp hr with heq | ht
              · have := congrArg TimeInterval.te heq
                rw [TimeInterval.finite_te, haBest] at this
                have := ENat.natCast_inj.mp this
                omega
              · exact hnoA ⟨ts'', a'', h'', ht, h1, h2⟩
          · rintro ⟨b'', te'', h'', hmem, h1, h2⟩
            have hmem' : TimeInterval.finite b'' te'' h'' ∈ prefY ++ y :: yrest := by
              rw [← hys', ← hsplitY]; exact hmem
            rcases List.mem_append.mp hmem' with hp | hr
            · have hle := hprefY _ hp
              rw [TimeInterval.finite_ts] at hle
              have hlt_best_a' : aBest < a' := by
                have hlt := (List.pairwise_cons.mp hpw_phi_te.2.1).1 _ hA
                rw [haBest, TimeInterval.finite_te] at hlt
                exact ENat.natCast_lt_natCast.mp hlt
              omega
            · exact hnoB ⟨b'', te'', h'', hr, h1, h2⟩
      · intro hmem
        rw [mem_beforeII_iff] at hmem
        rcases hmem with ⟨te, hte, a', b', ha', hb', hab', hA, hB, hnoA, hnoB⟩
        have hA_split : TimeInterval.finite i.ts a' ha' ∈ prefI ++ best :: xs' := hsplitI ▸ hA
        have hB_split : TimeInterval.finite b' te hb' ∈ prefY ++ y :: yrest := by
          rw [← hys', ← hsplitY]; exact hB
        have hB_tail : TimeInterval.finite b' te hb' ∈ y :: yrest := by
          rcases List.mem_append.mp hB_split with hp | hr
          · exfalso
            have hle_b := hprefY _ hp
            rw [TimeInterval.finite_ts] at hle_b
            have ha_le_a' : a ≤ a' := by
              rcases List.mem_cons.mp hA with h1 | hrest
              · have := congrArg TimeInterval.te h1
                rw [TimeInterval.finite_te, hxa] at this
                exact le_of_eq (ENat.natCast_inj.mp this).symm
              · have hlt := hphi_pw.1 _ hrest
                rw [hxa, TimeInterval.finite_ts] at hlt
                have := ENat.natCast_lt_natCast.mp hlt
                omega
            omega
          · exact hr
        have hy_le_b' : y.ts ≤ b' := by
          rcases List.mem_cons.mp hB_tail with heq | ht
          · have := congrArg TimeInterval.ts heq
            rw [TimeInterval.finite_ts] at this
            omega
          · have hlt := (List.pairwise_cons.mp hpw_psi_ts.2.1).1 _ ht
            rw [TimeInterval.finite_ts] at hlt
            omega
        rcases List.mem_append.mp hA_split with hp | hr
        · exfalso
          have hlt := hpw_phi_te.2.2 _ hp best List.mem_cons_self
          rw [TimeInterval.finite_te, haBest] at hlt
          have ha'_lt_aBest := ENat.natCast_lt_natCast.mp hlt
          have hbest_eq : TimeInterval.finite best.ts aBest hbest_ts_lt = best :=
            TimeInterval.ext rfl haBest.symm
          exact hnoA ⟨best.ts, aBest, hbest_ts_lt, by rw [hbest_eq]; exact hbest_in,
            ha'_lt_aBest, by omega⟩
        · rcases List.mem_cons.mp hr with heq | ht
          · left
            have hts_eq : i.ts = best.ts := by
              have h := congrArg TimeInterval.ts heq
              simpa using h
            have ha'_eq : a' = aBest :=
              ENat.natCast_inj.mp ((congrArg TimeInterval.te heq).trans haBest)
            have hb'_eq_y : TimeInterval.finite b' te hb' = y := by
              rcases List.mem_cons.mp hB_tail with h1 | h2
              · exact h1
              · exfalso
                have hlt_y := (List.pairwise_cons.mp hpw_psi_ts.2.1).1 _ h2
                rw [TimeInterval.finite_ts] at hlt_y
                have hy_eq : TimeInterval.finite y.ts teY hy_lt = y :=
                  TimeInterval.ext rfl hteY.symm
                exact hnoB ⟨y.ts, teY, hy_lt, by rw [hy_eq]; exact hy_in, by omega, hlt_y⟩
            have hte_eq : i.te = y.te := by
              rw [hte]
              exact congrArg TimeInterval.te hb'_eq_y
            exact TimeInterval.ext hts_eq hte_eq
          · right
            rw [mem_beforeII_iff]
            refine ⟨te, hte, a', b', ha', hb', hab', ht, hB_tail, ?_, ?_⟩
            · rintro ⟨ts'', a'', h'', hmem, h1, h2⟩
              exact hnoA ⟨ts'', a'', h'',
                by rw [hsplitI]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hmem),
                h1, h2⟩
            · rintro ⟨b'', te'', h'', hmem, h1, h2⟩
              exact hnoB ⟨b'', te'', h'',
                by rw [hsplitY, hys']; exact List.mem_append_right _ hmem,
                h1, h2⟩
termination_by phiInts.length

/-- **Full Soundness and Completeness of Repaired Algorithm 4 (`alg:before`, lines 846–868)**:
on strictly separated ordered lists of finite intervals `phiInts, psiInts` (representing
`φ, ψ ∈ Φ⁻`), `(beforeAlg phiInts psiInts tq).complete` computes the exact set of intervals in
`beforeII`. -/
theorem mem_beforeAlg_complete_iff {phiInts psiInts : List TimeInterval} (tq : ℕ)
    (hphi : IsOrderedFiniteStateList phiInts) (hpsi : IsOrderedFiniteStateList psiInts)
    (i : TimeInterval) :
    i ∈ (beforeAlg phiInts psiInts tq).complete ↔
      i ∈ beforeII {j : TimeInterval | j ∈ phiInts} {j : TimeInterval | j ∈ psiInts} :=
  beforeAlg_complete_correct phiInts psiInts tq hphi hpsi i

/-- **Incomplete-Interval Correctness of Algorithm 4 (`alg:before`, lines 673, 862)**:
on strictly separated ordered finite interval lists `phiInts, psiInts`, `(beforeAlg phiInts
psiInts tq).incomplete` contains `[last.ts, [te + 2, ∞))` iff `phiInts` has a last interval
`[last.ts, te]` with no `y ∈ psiInts` starting strictly after `te`. -/
theorem beforeAlg_incomplete_correct {phiInts psiInts : List TimeInterval} (tq : ℕ)
    (hphi : IsOrderedFiniteStateList phiInts) (hpsi : IsOrderedFiniteStateList psiInts) :
    (beforeAlg phiInts psiInts tq).incomplete =
      match phiInts.getLast? with
      | none => []
      | some last =>
        if ∀ y ∈ psiInts, (y.ts : ℕ∞) ≤ last.te then
          createIncompleteBefore [last] tq
        else [] := by
  classical
  match phiInts with
  | [] => rw [beforeAlg_nil]; rfl
  | x :: xs =>
    have hx_fin : x.IsFinite := hphi.2 x List.mem_cons_self
    obtain ⟨a, hxa⟩ := (TimeInterval.isFinite_iff x).mp hx_fin
    have hx_opt : endNat? x = some a := (endNat?_eq_some_iff x a).mpr hxa
    have hpw_phi_te := pairwise_te_lt_of_sep hphi.1
    have hlast_ge : ∀ z ∈ x :: xs, z.te ≤ (List.getLast (x :: xs) (List.cons_ne_nil _ _)).te := by
      have haux : ∀ (l : List TimeInterval) (hne : l ≠ []),
          l.Pairwise (fun u v => u.te < v.te) →
          ∀ z ∈ l, z.te ≤ (l.getLast hne).te := by
        intro l hne hpw z hz
        induction l with
        | nil => exact absurd rfl hne
        | cons u rest ih =>
          cases rest with
          | nil =>
            simp only [List.mem_singleton] at hz
            subst hz; exact le_rfl
          | cons v rest' =>
            rw [List.pairwise_cons] at hpw
            simp only [List.getLast_cons (List.cons_ne_nil v rest')]
            rcases List.mem_cons.mp hz with rfl | hrest
            · exact le_of_lt (hpw.1 _ (List.getLast_mem (List.cons_ne_nil v rest')))
            · exact ih (List.cons_ne_nil v rest') hpw.2 hrest
      exact haux (x :: xs) (List.cons_ne_nil _ _) hpw_phi_te
    have hy := advanceY_spec a psiInts
    rcases hy with ⟨_, prefY, hsplitY, hprefY, hheadY⟩
    cases hys' : (advanceY a psiInts).2 with
    | nil =>
      rw [beforeAlg_cons_some_nil hx_opt hys']
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)]
      have hall : ∀ y ∈ psiInts, (y.ts : ℕ∞) ≤
          ((x :: xs).getLast (List.cons_ne_nil x xs)).te := by
        intro y hyin
        rw [hsplitY, hys', List.append_nil] at hyin
        have hle1 : y.ts ≤ a := hprefY y hyin
        have hle2 := hlast_ge x List.mem_cons_self
        rw [hxa] at hle2
        exact le_trans (ENat.natCast_le_natCast.mpr hle1) hle2
      dsimp only
      simp only [createIncompleteBefore,
        List.getLast?_eq_some_getLast (List.cons_ne_nil x xs), List.getLast?_singleton]
      exact (ite_eq_left_iff.mpr fun h => absurd hall h).symm
    | cons y yrest =>
      have hlt_ay : a < y.ts := by simpa [hys'] using hheadY
      have hi_spec :=
        advanceI_spec x xs y.ts (by rw [hxa]; exact ENat.natCast_lt_natCast.mpr hlt_ay)
      rcases hi_spec with ⟨_, hbest_lt, prefI, hsplitI, _, _⟩
      set best := (advanceI x xs y.ts).2.1
      set xs' := (advanceI x xs y.ts).2.2
      have _hlen : xs'.length < (x :: xs).length := by
        have := advanceI_length_le x xs y.ts
        simpa [xs'] using Nat.lt_succ_of_le this
      have hbest_in : best ∈ x :: xs := by
        rw [hsplitI]; exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨aBest, haBest⟩ := (TimeInterval.isFinite_iff best).mp (hphi.2 best hbest_in)
      have hbest_opt : endNat? best = some aBest := (endNat?_eq_some_iff best aBest).mpr haBest
      have hy_in : y ∈ psiInts := by
        rw [hsplitY, hys']; exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨teY, hteY⟩ := (TimeInterval.isFinite_iff y).mp (hpsi.2 y hy_in)
      have hbest_ts_lt : best.ts < aBest := TimeInterval.ts_lt_of_te_eq haBest
      have haBest_lt : aBest < y.ts := ENat.natCast_lt_natCast.mp (haBest ▸ hbest_lt)
      have hy_lt : y.ts < teY := TimeInterval.ts_lt_of_te_eq hteY
      have hbest_lt_yte : (best.ts : ℕ∞) < y.te := by
        rw [hteY]; exact ENat.natCast_lt_natCast.mpr (by omega)
      have hxs'_ord : IsOrderedFiniteStateList xs' := by
        refine ⟨?_, fun z hz => hphi.2 z (by
          rw [hsplitI]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))⟩
        have hpw_app := hphi.1
        rw [hsplitI, List.pairwise_append] at hpw_app
        exact (List.pairwise_cons.mp hpw_app.2.1).2
      have hys'_ord : IsOrderedFiniteStateList (y :: yrest) := by
        refine ⟨?_, fun z hz => hpsi.2 z (by rw [hsplitY, hys']; exact List.mem_append_right _ hz)⟩
        have hpw_app := hpsi.1
        rw [hsplitY, hys', List.pairwise_append] at hpw_app
        exact hpw_app.2.1
      rw [beforeAlg_cons_finite_cons hx_opt hys' hbest_opt hbest_lt_yte]
      dsimp only
      rw [beforeAlg_incomplete_correct tq hxs'_ord hys'_ord]
      cases hxs'_eq : xs' with
      | nil =>
        have hlast_eq : (x :: xs).getLast? = some best := by
          rw [hsplitI, hxs'_eq]
          simp [List.getLast?_append]
        rw [hlast_eq]
        have hnot_all : ¬ ∀ z ∈ psiInts, (z.ts : ℕ∞) ≤ best.te := by
          intro hall
          exact not_le_of_gt hbest_lt (hall y hy_in)
        simp [hnot_all]
      | cons z zrest =>
        have hlast_eq : (x :: xs).getLast? = (z :: zrest).getLast? := by
          rw [hsplitI, hxs'_eq, List.getLast?_append, List.getLast?_cons_cons,
            List.getLast?_eq_some_getLast (List.cons_ne_nil z zrest)]
          rfl
        rw [hlast_eq, List.getLast?_eq_some_getLast (List.cons_ne_nil z zrest)]
        set last := (z :: zrest).getLast (List.cons_ne_nil z zrest)
        have hlast_ge_x : x.te ≤ last.te := by
          have h := hlast_ge x List.mem_cons_self
          have heq_last : (x :: xs).getLast (List.cons_ne_nil x xs) = last := by
            have := hlast_eq
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x xs),
              List.getLast?_eq_some_getLast (List.cons_ne_nil z zrest)] at this
            exact Option.some.inj this
          exact heq_last ▸ h
        have hiff : (∀ w ∈ y :: yrest, (w.ts : ℕ∞) ≤ last.te) ↔
            (∀ w ∈ psiInts, (w.ts : ℕ∞) ≤ last.te) := by
          constructor
          · intro hall w hw
            rw [hsplitY, hys'] at hw
            rcases List.mem_append.mp hw with hp | hr
            · have hle := hprefY w hp
              exact le_trans (ENat.natCast_le_natCast.mpr hle) (hxa ▸ hlast_ge_x)
            · exact hall w hr
          · intro hall w hw
            exact hall w (by rw [hsplitY, hys']; exact List.mem_append_right _ hw)
        simp only [hiff]
termination_by phiInts.length

end Papers.arxiv_2108_13365

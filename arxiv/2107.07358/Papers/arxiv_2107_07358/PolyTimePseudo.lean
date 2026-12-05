module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Rafail Ostrovsky, Yuval
   Rabani, Leonard J. Schulman, Rakesh Venkat, "A Refined Approximation for Euclidean k-Means",
   arXiv:2107.07358, https://arxiv.org/abs/2107.07358. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07358.PolyTimeJV
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Greedy MIS, Interpolation, Binary Search, and Pseudo-Approximation

Proves `Turing.MultiTapeTM.ComputableInPolyTime` for:
1. Distance conflict graphs `distAdj` and `disjointDistAdj`.
2. `greedyMIS` on unary facility indices with `distAdj`.
3. `repairStep`, `interpStep`, and `interpolateDisjoint` on `ℕ × Bool` with `disjointDistAdj`.
4. Guarded bisection `binarySearchLambdaGuarded` and guarded `(k' + 1)`-center pseudo-approximation
   `pseudoApproxAlgGuarded`, together with exact equality to `pseudoApproxAlg` whenever `D ≠ []`
   and `∀ x ∈ D, x ∈ F`.

## Main definitions

* `Papers.arxiv_2107_07358.runJVCountGuarded`, `bisectStepGuarded`, `binarySearchLambdaGuarded`,
  `pseudoApproxAlgGuarded`: total polynomial-time wrappers coinciding with `pseudoApproxAlg` on all
  valid calls.

## Main results

* `Papers.arxiv_2107_07358.pseudoApproxAlgGuarded_eq`: equality to `pseudoApproxAlg`.
* `Papers.arxiv_2107_07358.pseudoApproxAlgGuarded_polyTime`: polynomial-time certificate.
-/

public section

namespace Papers.arxiv_2107_07358

open Turing.MultiTapeTM

/-! ### Conflict Adjacencies and `greedyMIS` -/

/-- Parameter tuple type for `distAdj`. -/
public abbrev DistAdjPar := (List RatPoint × List ℚ) × ℚ

/-- Encoding for `DistAdjPar`. -/
public abbrev encDistAdjPar : DistAdjPar ↪ List Bool :=
  encPair (encPair encRatPointList (encList encRat)) encRat

/-- `distAdj` is computable in polynomial time. -/
public theorem distAdj_polyTime :
    ComputableInPolyTime
      (fun p : DistAdjPar × (ℕ × ℕ) => distAdj p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair encDistAdjPar (encPair encUnary encUnary)) encBool := by
  let encIn := encPair encDistAdjPar (encPair encUnary encUnary)
  have hne : ComputableInPolyTime
      (fun p : DistAdjPar × (ℕ × ℕ) => decide (p.2.1 ≠ p.2.2)) encIn encBool := by
    have heq : ComputableInPolyTime
        (fun p : DistAdjPar × (ℕ × ℕ) => decide (p.2.1 = p.2.2)) encIn encBool := by fun_prop
    exact (ComputableInPolyTime.bool_not.comp heq).of_enc_eq fun _ => rfl
  have hd : ComputableInPolyTime
      (fun p : DistAdjPar × (ℕ × ℕ) =>
        ratSqDist (p.1.1.1.getD p.2.1 []) (p.1.1.1.getD p.2.2 []))
      encIn encRat := by
    have h1 : ComputableInPolyTime
        (fun p : DistAdjPar × (ℕ × ℕ) => p.1.1.1.getD p.2.1 []) encIn encRatPoint := by fun_prop
    have h2 : ComputableInPolyTime
        (fun p : DistAdjPar × (ℕ × ℕ) => p.1.1.1.getD p.2.2 []) encIn encRatPoint := by fun_prop
    exact (ratSqDist_polyTime.comp (h1.prod h2)).of_enc_eq fun _ => rfl
  have hm : ComputableInPolyTime
      (fun p : DistAdjPar × (ℕ × ℕ) =>
        min (p.1.1.2.getD p.2.1 0) (p.1.1.2.getD p.2.2 0))
      encIn encRat :=
    rat_min_polyTime (by fun_prop) (by fun_prop)
  have hle : ComputableInPolyTime
      (fun p : DistAdjPar × (ℕ × ℕ) =>
        decide (ratSqDist (p.1.1.1.getD p.2.1 []) (p.1.1.1.getD p.2.2 []) ≤
          p.1.2 * min (p.1.1.2.getD p.2.1 0) (p.1.1.2.getD p.2.2 0)))
      encIn encBool :=
    ComputableInPolyTime.rat_le' hd (ComputableInPolyTime.rat_mul' (by fun_prop) hm)
  exact (bool_and_polyTime hne hle).of_enc_eq fun _ => rfl

/-- `greedyMIS` on unary lists with `distAdj` is computable in polynomial time. -/
public theorem greedyMIS_distAdj_polyTime :
    ComputableInPolyTime
      (fun p : DistAdjPar × List ℕ => greedyMIS p.2 (distAdj p.1.1.1 p.1.1.2 p.1.2))
      (encPair encDistAdjPar (encList encUnary)) (encList encUnary) := by
  let encIn := encPair encDistAdjPar (encList encUnary)
  let stepFn : DistAdjPar → List ℕ → ℕ → List ℕ := fun par acc v =>
    if acc.any (fun u => decide (u = v) || distAdj par.1.1 par.1.2 par.2 v u) then acc
    else v :: acc
  have hstep : ComputableInPolyTime
      (fun q : (DistAdjPar × List ℕ) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encDistAdjPar (encList encUnary)) encUnary) (encList encUnary) := by
    let encQ := encPair (encPair encDistAdjPar (encList encUnary)) encUnary
    have hany : ComputableInPolyTime
        (fun q : (DistAdjPar × List ℕ) × ℕ =>
          q.1.2.any (fun u => decide (u = q.2) || distAdj q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 u))
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
      have hadj : ComputableInPolyTime
          (fun w : ((DistAdjPar × List ℕ) × ℕ) × ℕ =>
            distAdj w.1.1.1.1.1 w.1.1.1.1.2 w.1.1.1.2 w.1.2 w.2)
          (encPair encQ encUnary) encBool := by
        have harg : ComputableInPolyTime
            (fun w : ((DistAdjPar × List ℕ) × ℕ) × ℕ => (w.1.1.1, (w.1.2, w.2)))
            (encPair encQ encUnary) (encPair encDistAdjPar (encPair encUnary encUnary)) := by
          fun_prop
        exact (distAdj_polyTime.comp harg).of_enc_eq fun _ => rfl
      exact ComputableInPolyTime.bool_or' (by fun_prop) hadj
    exact (ComputableInPolyTime.ite (encC := encBool) hany (by fun_prop)
      (ComputableInPolyTime.cons' (by fun_prop) (by fun_prop))).of_enc_eq fun _ => rfl
  have hinv : ∀ (par : DistAdjPar) (l acc : List ℕ) (V : List ℕ),
      (∀ u ∈ acc, u ∈ V) → (∀ v ∈ l, v ∈ V) →
      (l.foldl (stepFn par) acc).length ≤ acc.length + l.length ∧
        ∀ u ∈ l.foldl (stepFn par) acc, u ∈ V := by
    intro par l
    induction l with
    | nil => intro acc V ha _; exact ⟨by simp, ha⟩
    | cons x t ih =>
      intro acc V ha hl
      simp only [List.foldl_cons, List.length_cons]
      have hxV : x ∈ V := hl x List.mem_cons_self
      have htV : ∀ v ∈ t, v ∈ V := fun v hv => hl v (List.mem_cons_of_mem x hv)
      have hst : (stepFn par acc x).length ≤ acc.length + 1 ∧
          ∀ u ∈ stepFn par acc x, u ∈ V := by
        dsimp only [stepFn]
        split_ifs
        · exact ⟨Nat.le_succ _, ha⟩
        · refine ⟨by simp, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hxV
          · exact ha u hu'
      obtain ⟨h1, h2⟩ := ih (stepFn par acc x) V hst.2 htV
      exact ⟨by omega, h2⟩
  let sizeFn : DistAdjPar × List ℕ → ℕ := fun p =>
    (encList encUnary p.2).length * (2 * (encList encUnary p.2).length + 1)
  have hsz_pb : PolyBounded (fun p => (encIn p).length) sizeFn := by
    have hL : PolyBounded (fun p => (encIn p).length) (fun p => (encList encUnary p.2).length) :=
      PolyBounded.self.mono fun p => length_le_encPair_right encDistAdjPar (encList encUnary) p
    exact hL.mul (((PolyBounded.const 2).mul hL).add (.const 1))
  have hfold := ComputableInPolyTime.foldlWith
    (encIn := encIn) (encA := encUnary) (encB := encList encUnary) (encL := encList encUnary)
    (step := stepFn)
    (ComputableInPolyTime.fst encDistAdjPar (encList encUnary))
    (ComputableInPolyTime.snd encDistAdjPar (encList encUnary))
    (ComputableInPolyTime.const (encOut := encList encUnary) [])
    hstep hsz_pb
    (fun p i hi => by
      obtain ⟨hlen, hsub⟩ := hinv p.1 (p.2.take i) [] p.2 (fun _ h => nomatch h)
        (fun v hv => List.mem_of_mem_take hv)
      have h1 := length_encList_le encUnary ((p.2.take i).foldl (stepFn p.1) [])
        (b := (encList encUnary p.2).length) fun u hu =>
          SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
            p.2 u (hsub u hu)
      have hlen2 : ((p.2.take i).foldl (stepFn p.1) []).length ≤ (encList encUnary p.2).length := by
        have htl : (p.2.take i).length ≤ p.2.length := by simp
        have hls := SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) p.2
        simp only [List.length_nil, zero_add] at hlen
        omega
      exact h1.trans (Nat.mul_le_mul_right _ hlen2))
  exact hfold.of_enc_eq fun _ => rfl

/-! ### Disjoint-Union Single-Defect Interpolation -/

/-- Parameter tuple type for `disjointDistAdj`. -/
public abbrev DisjAdjPar := ((List RatPoint × List ℚ) × List ℚ) × ℚ

/-- Encoding for `DisjAdjPar`. -/
public abbrev encDisjAdjPar : DisjAdjPar ↪ List Bool :=
  encPair (encPair (encPair encRatPointList (encList encRat)) (encList encRat)) encRat

/-- Encoding for disjoint-union vertices `ℕ × Bool`. -/
public abbrev encDisjVert : (ℕ × Bool) ↪ List Bool := encPair encUnary encBool

/-- `disjointDistAdj` is computable in polynomial time. -/
public theorem disjointDistAdj_polyTime :
    ComputableInPolyTime
      (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) =>
        disjointDistAdj p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair encDisjAdjPar (encPair encDisjVert encDisjVert)) encBool := by
  let encIn := encPair encDisjAdjPar (encPair encDisjVert encDisjVert)
  have htu : ComputableInPolyTime
      (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) =>
        if p.2.1.2 then p.1.1.2.getD p.2.1.1 0 else p.1.1.1.2.getD p.2.1.1 0)
      encIn encRat :=
    ComputableInPolyTime.ite (encC := encBool) (by fun_prop) (by fun_prop) (by fun_prop)
  have htv : ComputableInPolyTime
      (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) =>
        if p.2.2.2 then p.1.1.2.getD p.2.2.1 0 else p.1.1.1.2.getD p.2.2.1 0)
      encIn encRat :=
    ComputableInPolyTime.ite (encC := encBool) (by fun_prop) (by fun_prop) (by fun_prop)
  have hne : ComputableInPolyTime
      (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) => decide (p.2.1 ≠ p.2.2)) encIn encBool := by
    have hb1 : ComputableInPolyTime
        (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) => p.2.1.2) encIn encBool := by fun_prop
    have hb2 : ComputableInPolyTime
        (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) => p.2.2.2) encIn encBool := by fun_prop
    have heq : ComputableInPolyTime
        (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) =>
          decide (p.2.1.1 = p.2.2.1) && decide (p.2.1.2 = p.2.2.2)) encIn encBool := by
      have hb : ComputableInPolyTime
          (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) => decide (p.2.1.2 = p.2.2.2))
          encIn encBool :=
        (ComputableInPolyTime.ite (encC := encBool) hb1 hb2
          (ComputableInPolyTime.bool_not.comp hb2)).of_enc_eq fun p => by
            congr 1
            dsimp only [Function.comp_apply]
            cases p.2.1.2 <;> cases p.2.2.2 <;> rfl
      exact bool_and_polyTime (by fun_prop) hb
    exact (ComputableInPolyTime.bool_not.comp heq).of_enc_eq fun _ => rfl
  have hd : ComputableInPolyTime
      (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) =>
        ratSqDist (p.1.1.1.1.getD p.2.1.1 []) (p.1.1.1.1.getD p.2.2.1 []))
      encIn encRat := by
    have h1 : ComputableInPolyTime
        (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) => p.1.1.1.1.getD p.2.1.1 [])
        encIn encRatPoint := by fun_prop
    have h2 : ComputableInPolyTime
        (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) => p.1.1.1.1.getD p.2.2.1 [])
        encIn encRatPoint := by fun_prop
    exact (ratSqDist_polyTime.comp (h1.prod h2)).of_enc_eq fun _ => rfl
  have hle : ComputableInPolyTime
      (fun p : DisjAdjPar × ((ℕ × Bool) × (ℕ × Bool)) =>
        decide (ratSqDist (p.1.1.1.1.getD p.2.1.1 []) (p.1.1.1.1.getD p.2.2.1 []) ≤
          p.1.2 * min (if p.2.1.2 then p.1.1.2.getD p.2.1.1 0 else p.1.1.1.2.getD p.2.1.1 0)
            (if p.2.2.2 then p.1.1.2.getD p.2.2.1 0 else p.1.1.1.2.getD p.2.2.1 0)))
      encIn encBool :=
    ComputableInPolyTime.rat_le' hd
      (ComputableInPolyTime.rat_mul' (by fun_prop) (rat_min_polyTime htu htv))
  exact (bool_and_polyTime hne hle).of_enc_eq fun _ => rfl

private theorem disjVert_eq_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℕ × Bool}
    (hf : ComputableInPolyTime f encIn encDisjVert)
    (hg : ComputableInPolyTime g encIn encDisjVert) :
    ComputableInPolyTime (fun x => decide (f x = g x)) encIn encBool := by
  have h1 : ComputableInPolyTime (fun x => decide ((f x).1 = (g x).1)) encIn encBool := by
    have hf1 : ComputableInPolyTime (fun x => (f x).1) encIn encUnary :=
      ((ComputableInPolyTime.fst encUnary encBool).comp hf).of_enc_eq fun _ => rfl
    have hg1 : ComputableInPolyTime (fun x => (g x).1) encIn encUnary :=
      ((ComputableInPolyTime.fst encUnary encBool).comp hg).of_enc_eq fun _ => rfl
    fun_prop
  have h2 : ComputableInPolyTime (fun x => decide ((f x).2 = (g x).2)) encIn encBool := by
    have hf2 : ComputableInPolyTime (fun x => (f x).2) encIn encBool :=
      ((ComputableInPolyTime.snd encUnary encBool).comp hf).of_enc_eq fun _ => rfl
    have hg2 : ComputableInPolyTime (fun x => (g x).2) encIn encBool :=
      ((ComputableInPolyTime.snd encUnary encBool).comp hg).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.ite (encC := encBool) hf2 hg2
      (ComputableInPolyTime.bool_not.comp hg2)).of_enc_eq fun x => by
        congr 1
        dsimp only [Function.comp_apply]
        cases (f x).2 <;> cases (g x).2 <;> rfl
  exact (bool_and_polyTime h1 h2).of_enc_eq fun _ => rfl

private theorem repairStep_iter_bounds (V₂ : List (ℕ × Bool))
    (adj : ℕ × Bool → ℕ × Bool → Bool) (b : ℕ × Bool) (K₀ : List (ℕ × Bool)) (s : ℕ) :
    ((repairStep V₂ adj b)^[s] K₀).length ≤ K₀.length ∧
      ∀ u ∈ (repairStep V₂ adj b)^[s] K₀, u ∈ K₀ ∨ u ∈ V₂ := by
  induction s with
  | zero => exact ⟨le_rfl, fun _ hu => Or.inl hu⟩
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := repairStep_length_le_and_mem V₂ adj b ((repairStep V₂ adj b)^[s] K₀)
    refine ⟨h1.trans ih.1, fun u hu => ?_⟩
    rcases h2 u hu with hu1 | hu2
    · exact ih.2 u hu1
    · exact Or.inr hu2

private theorem repairStep_disj_polyTime :
    ComputableInPolyTime
      (fun p : ((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool) =>
        repairStep p.1.1.2 (disjointDistAdj p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2)
          p.1.2 p.2)
      (encPair (encPair (encPair encDisjAdjPar (encList encDisjVert)) encDisjVert)
        (encList encDisjVert))
      (encList encDisjVert) := by
  let encP := encPair (encPair encDisjAdjPar (encList encDisjVert)) encDisjVert
  let encIn := encPair encP (encList encDisjVert)
  let adjFn : DisjAdjPar → (ℕ × Bool) → (ℕ × Bool) → Bool := fun par u v =>
    disjointDistAdj par.1.1.1 par.1.1.2 par.1.2 par.2 u v
  have hfindE : ComputableInPolyTime
      (fun p : ((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool) =>
        p.1.1.2.find? fun v => !(p.2.any fun u => decide (u = v) || adjFn p.1.1.1 v u))
      encIn (encOption encDisjVert) := by
    refine ComputableInPolyTime.findWithInput (by fun_prop) ?_
    have hany : ComputableInPolyTime
        (fun q : (((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool)) × (ℕ × Bool) =>
          q.1.2.any fun u => decide (u = q.2) || adjFn q.1.1.1.1 q.2 u)
        (encPair encIn encDisjVert) encBool := by
      refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
      have heq := disjVert_eq_polyTime (encIn := encPair (encPair encIn encDisjVert) encDisjVert)
        (f := fun w => w.2) (g := fun w => w.1.2) (by fun_prop) (by fun_prop)
      have hadj : ComputableInPolyTime
          (fun w : ((((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool)) ×
              (ℕ × Bool)) × (ℕ × Bool) =>
            adjFn w.1.1.1.1.1 w.1.2 w.2)
          (encPair (encPair encIn encDisjVert) encDisjVert) encBool := by
        have harg : ComputableInPolyTime
            (fun w : ((((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool)) ×
                (ℕ × Bool)) × (ℕ × Bool) =>
              (w.1.1.1.1.1, (w.1.2, w.2)))
            (encPair (encPair encIn encDisjVert) encDisjVert)
            (encPair encDisjAdjPar (encPair encDisjVert encDisjVert)) := by fun_prop
        exact (disjointDistAdj_polyTime.comp harg).of_enc_eq fun _ => rfl
      exact ComputableInPolyTime.bool_or' heq hadj
    exact (ComputableInPolyTime.bool_not.comp hany).of_enc_eq fun _ => rfl
  have hfindA : ComputableInPolyTime
      (fun p : ((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool) =>
        p.2.find? fun u => adjFn p.1.1.1 u p.1.2)
      encIn (encOption encDisjVert) := by
    refine ComputableInPolyTime.findWithInput (by fun_prop) ?_
    have harg : ComputableInPolyTime
        (fun q : (((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool)) × (ℕ × Bool) =>
          (q.1.1.1.1, (q.2, q.1.1.2)))
        (encPair encIn encDisjVert)
        (encPair encDisjAdjPar (encPair encDisjVert encDisjVert)) := by fun_prop
    exact (disjointDistAdj_polyTime.comp harg).of_enc_eq fun _ => rfl
  have hswap : ComputableInPolyTime
      (fun p : ((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool) =>
        let e := (p.1.1.2.find? fun v =>
          !(p.2.any fun u => decide (u = v) || adjFn p.1.1.1 v u)).getD (0, false)
        let a := (p.2.find? fun u => adjFn p.1.1.1 u p.1.2).getD (0, false)
        e :: p.2.filter (fun u => decide (u ≠ a)))
      encIn (encList encDisjVert) := by
    have he : ComputableInPolyTime
        (fun p : ((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool) =>
          (p.1.1.2.find? fun v => !(p.2.any fun u => decide (u = v) || adjFn p.1.1.1 v u)).getD
            (0, false))
        encIn encDisjVert :=
      ComputableInPolyTime.optionGetDWithInput hfindE
        (ComputableInPolyTime.const (encOut := encDisjVert) (0, false))
    have ha : ComputableInPolyTime
        (fun p : ((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool) =>
          (p.2.find? fun u => adjFn p.1.1.1 u p.1.2).getD (0, false))
        encIn encDisjVert :=
      ComputableInPolyTime.optionGetDWithInput hfindA
        (ComputableInPolyTime.const (encOut := encDisjVert) (0, false))
    have hfilt : ComputableInPolyTime
        (fun p : ((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool) =>
          p.2.filter fun u =>
            decide (u ≠ (p.2.find? fun w => adjFn p.1.1.1 w p.1.2).getD (0, false)))
        encIn (encList encDisjVert) := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      have ha' : ComputableInPolyTime
          (fun q : (((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool)) × (ℕ × Bool) =>
            (q.1.2.find? fun w => adjFn q.1.1.1.1 w q.1.1.2).getD (0, false))
          (encPair encIn encDisjVert) encDisjVert :=
        (ha.comp (ComputableInPolyTime.fst encIn encDisjVert)).of_enc_eq fun _ => rfl
      have heq := disjVert_eq_polyTime (encIn := encPair encIn encDisjVert)
        (f := fun q => q.2) (by fun_prop) ha'
      exact (ComputableInPolyTime.bool_not.comp heq).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.cons' he hfilt
  have hcond : ComputableInPolyTime
      (fun p : ((DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) × List (ℕ × Bool) =>
        (p.1.1.2.find? fun v => !(p.2.any fun u => decide (u = v) || adjFn p.1.1.1 v u)).isSome &&
          (p.2.find? fun u => adjFn p.1.1.1 u p.1.2).isSome)
      encIn encBool :=
    bool_and_polyTime (ComputableInPolyTime.optionIsSome hfindE)
      (ComputableInPolyTime.optionIsSome hfindA)
  have hite := ComputableInPolyTime.ite (encC := encBool) hcond hswap
    (ComputableInPolyTime.snd encP (encList encDisjVert))
  exact hite.of_enc_eq fun p => by
    congr 1
    rw [repairStep_eq_match]
    dsimp only [adjFn]
    cases h1 : p.1.1.2.find? (fun v => !(p.2.any fun u =>
        decide (u = v) || disjointDistAdj p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 v u))
    · simp
    · cases h2 : p.2.find? (fun u =>
          disjointDistAdj p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 u p.1.2) <;> simp

private abbrev InterpState := Bool × List (ℕ × Bool) × List (ℕ × Bool)

private abbrev encInterpState : InterpState ↪ List Bool :=
  encPair encBool (encPair (encList encDisjVert) (encList encDisjVert))

/-- Parameter tuple type for `interpolateDisjoint_disj_polyTime`. -/
public abbrev InterpPar := (DisjAdjPar × List (ℕ × Bool)) × ℕ

/-- Encoding for `InterpPar`. -/
public abbrev encInterpPar : InterpPar ↪ List Bool :=
  encPair (encPair encDisjAdjPar (encList encDisjVert)) encUnary

private theorem interpStep_disj_polyTime :
    ComputableInPolyTime
      (fun q : (InterpPar × InterpState) × (ℕ × Bool) =>
        interpStep q.1.1.1.2
          (disjointDistAdj q.1.1.1.1.1.1.1 q.1.1.1.1.1.1.2 q.1.1.1.1.1.2 q.1.1.1.1.2)
          q.1.1.2 q.1.2 q.2)
      (encPair (encPair encInterpPar encInterpState) encDisjVert) encInterpState := by
  let encIn := encPair (encPair encInterpPar encInterpState) encDisjVert
  let adjFn : DisjAdjPar → (ℕ × Bool) → (ℕ × Bool) → Bool := fun par u v =>
    disjointDistAdj par.1.1.1 par.1.1.2 par.1.2 par.2 u v
  let keepFn : (InterpPar × InterpState) × (ℕ × Bool) → List (ℕ × Bool) := fun q =>
    q.1.2.2.1.filter fun u => !adjFn q.1.1.1.1 u q.2
  let remFn : (InterpPar × InterpState) × (ℕ × Bool) → List (ℕ × Bool) := fun q =>
    q.1.2.2.1.filter fun u => adjFn q.1.1.1.1 u q.2
  let k0Fn : (InterpPar × InterpState) × (ℕ × Bool) → List (ℕ × Bool) := fun q =>
    q.2 :: (keepFn q ++ (remFn q).take (q.1.1.2 - (keepFn q).length))
  have hkeep : ComputableInPolyTime keepFn encIn (encList encDisjVert) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    have harg : ComputableInPolyTime
        (fun w : ((InterpPar × InterpState) × (ℕ × Bool)) × (ℕ × Bool) =>
          (w.1.1.1.1.1, (w.2, w.1.2)))
        (encPair encIn encDisjVert)
        (encPair encDisjAdjPar (encPair encDisjVert encDisjVert)) := by fun_prop
    exact (ComputableInPolyTime.bool_not.comp (disjointDistAdj_polyTime.comp harg)).of_enc_eq
      fun _ => rfl
  have hrem : ComputableInPolyTime remFn encIn (encList encDisjVert) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    have harg : ComputableInPolyTime
        (fun w : ((InterpPar × InterpState) × (ℕ × Bool)) × (ℕ × Bool) =>
          (w.1.1.1.1.1, (w.2, w.1.2)))
        (encPair encIn encDisjVert)
        (encPair encDisjAdjPar (encPair encDisjVert encDisjVert)) := by fun_prop
    exact (disjointDistAdj_polyTime.comp harg).of_enc_eq fun _ => rfl
  have hk0 : ComputableInPolyTime k0Fn encIn (encList encDisjVert) := by
    have hneed : ComputableInPolyTime
        (fun q : (InterpPar × InterpState) × (ℕ × Bool) => q.1.1.2 - (keepFn q).length)
        encIn encUnary := by fun_prop
    have htake : ComputableInPolyTime
        (fun q : (InterpPar × InterpState) × (ℕ × Bool) =>
          (remFn q).take (q.1.1.2 - (keepFn q).length))
        encIn (encList encDisjVert) :=
      ComputableInPolyTime.listTakeWithInput hrem hneed
    exact ComputableInPolyTime.cons' (by fun_prop) (ComputableInPolyTime.listAppend' hkeep htake)
  have hrepPar : ComputableInPolyTime
      (fun q : (InterpPar × InterpState) × (ℕ × Bool) => ((q.1.1.1.1, q.1.1.1.2), q.2))
      encIn (encPair (encPair encDisjAdjPar (encList encDisjVert)) encDisjVert) := by fun_prop
  have hcount : ComputableInPolyTime (fun q : (InterpPar × InterpState) × (ℕ × Bool) => q.1.1.2)
      encIn encUnary := by fun_prop
  let sizeK : (InterpPar × InterpState) × (ℕ × Bool) → ℕ := fun q =>
    (k0Fn q).length * (2 * ((encList encDisjVert (k0Fn q)).length +
      (encList encDisjVert q.1.1.1.2).length) + 1)
  have hsizeK_pb : PolyBounded (fun q => (encIn q).length) sizeK := by
    have hlk0 : PolyBounded (fun q => (encIn q).length) (fun q => (k0Fn q).length) :=
      ((ComputableInPolyTime.length_list encDisjVert).comp hk0).polyBounded
    have hek0 : PolyBounded (fun q => (encIn q).length)
        (fun q => (encList encDisjVert (k0Fn q)).length) := hk0.polyBounded_length
    have heV2 : PolyBounded (fun q => (encIn q).length)
        (fun q => (encList encDisjVert q.1.1.1.2).length) :=
      (show ComputableInPolyTime (fun q : (InterpPar × InterpState) × (ℕ × Bool) => q.1.1.1.2)
        encIn (encList encDisjVert) by fun_prop).polyBounded_length
    exact hlk0.mul (((PolyBounded.const 2).mul (hek0.add heV2)).add (.const 1))
  have hK := ComputableInPolyTime.iterateWith
    (encIn := encIn)
    (step := fun (par : (DisjAdjPar × List (ℕ × Bool)) × (ℕ × Bool)) (K : List (ℕ × Bool)) =>
      repairStep par.1.2 (adjFn par.1.1) par.2 K)
    hrepPar hcount hk0
    (repairStep_disj_polyTime.of_enc_eq fun _ => rfl)
    hsizeK_pb
    (fun q s _ => by
      obtain ⟨hlen, hsub⟩ := repairStep_iter_bounds q.1.1.1.2 (adjFn q.1.1.1.1) q.2 (k0Fn q) s
      have h1 := length_encList_le encDisjVert
        ((repairStep q.1.1.1.2 (adjFn q.1.1.1.1) q.2)^[s] (k0Fn q))
        (b := (encList encDisjVert (k0Fn q)).length + (encList encDisjVert q.1.1.1.2).length)
        fun u hu => by
          rcases hsub u hu with hu1 | hu2
          · exact (SizedListEncoding.length_elem_le (encA := encDisjVert)
              (encL := encList encDisjVert) (k0Fn q) u hu1).trans (Nat.le_add_right _ _)
          · exact (SizedListEncoding.length_elem_le (encA := encDisjVert)
              (encL := encList encDisjVert) q.1.1.1.2 u hu2).trans (Nat.le_add_left _ _)
      exact h1.trans (Nat.mul_le_mul_right _ hlen))
  let KFn : (InterpPar × InterpState) × (ℕ × Bool) → List (ℕ × Bool) := fun q =>
    (repairStep q.1.1.1.2 (adjFn q.1.1.1.1) q.2)^[q.1.1.2] (k0Fn q)
  have hK' : ComputableInPolyTime KFn encIn (encList encDisjVert) :=
    hK.of_enc_eq fun _ => rfl
  have hdom : ComputableInPolyTime
      (fun q : (InterpPar × InterpState) × (ℕ × Bool) =>
        !(q.1.1.1.2.any fun v => !((KFn q).any fun u => decide (u = v) || adjFn q.1.1.1.1 v u)))
      encIn encBool := by
    have hanyV : ComputableInPolyTime
        (fun q : (InterpPar × InterpState) × (ℕ × Bool) =>
          q.1.1.1.2.any fun v => !((KFn q).any fun u => decide (u = v) || adjFn q.1.1.1.1 v u))
        encIn encBool := by
      refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
      have hK1 : ComputableInPolyTime
          (fun w : ((InterpPar × InterpState) × (ℕ × Bool)) × (ℕ × Bool) => KFn w.1)
          (encPair encIn encDisjVert) (encList encDisjVert) :=
        (hK'.comp (ComputableInPolyTime.fst encIn encDisjVert)).of_enc_eq fun _ => rfl
      have hanyK : ComputableInPolyTime
          (fun w : ((InterpPar × InterpState) × (ℕ × Bool)) × (ℕ × Bool) =>
            (KFn w.1).any fun u => decide (u = w.2) || adjFn w.1.1.1.1.1 w.2 u)
          (encPair encIn encDisjVert) encBool := by
        refine ComputableInPolyTime.anyWithInput hK1 ?_
        have heq := disjVert_eq_polyTime
          (encIn := encPair (encPair encIn encDisjVert) encDisjVert)
          (f := fun w => w.2) (g := fun w => w.1.2) (by fun_prop) (by fun_prop)
        have hadj : ComputableInPolyTime
            (fun w : (((InterpPar × InterpState) × (ℕ × Bool)) × (ℕ × Bool)) × (ℕ × Bool) =>
              adjFn w.1.1.1.1.1.1 w.1.2 w.2)
            (encPair (encPair encIn encDisjVert) encDisjVert) encBool := by
          have harg : ComputableInPolyTime
              (fun w : (((InterpPar × InterpState) × (ℕ × Bool)) × (ℕ × Bool)) × (ℕ × Bool) =>
                (w.1.1.1.1.1.1, (w.1.2, w.2)))
              (encPair (encPair encIn encDisjVert) encDisjVert)
              (encPair encDisjAdjPar (encPair encDisjVert encDisjVert)) := by fun_prop
          exact (disjointDistAdj_polyTime.comp harg).of_enc_eq fun _ => rfl
        exact ComputableInPolyTime.bool_or' heq hadj
      exact (ComputableInPolyTime.bool_not.comp hanyK).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.bool_not.comp hanyV).of_enc_eq fun _ => rfl
  have hKfilt : ComputableInPolyTime
      (fun q : (InterpPar × InterpState) × (ℕ × Bool) =>
        (KFn q).filter fun u => decide (u ≠ q.2))
      encIn (encList encDisjVert) := by
    refine ComputableInPolyTime.filterWithInput hK' ?_
    have heq := disjVert_eq_polyTime (encIn := encPair encIn encDisjVert)
      (f := fun w => w.2) (g := fun w => w.1.2) (by fun_prop) (by fun_prop)
    exact (ComputableInPolyTime.bool_not.comp heq).of_enc_eq fun _ => rfl
  have hbr3 : ComputableInPolyTime
      (fun q : (InterpPar × InterpState) × (ℕ × Bool) =>
        if !(q.1.1.1.2.any fun v =>
            !((KFn q).any fun u => decide (u = v) || adjFn q.1.1.1.1 v u)) then
          (true, KFn q, (KFn q).filter fun u => decide (u ≠ q.2))
        else (false, KFn q, []))
      encIn encInterpState :=
    ComputableInPolyTime.ite (encC := encBool) hdom
      ((ComputableInPolyTime.const (encOut := encBool) true).prod (hK'.prod hKfilt))
      ((ComputableInPolyTime.const (encOut := encBool) false).prod
        (hK'.prod (ComputableInPolyTime.const (encOut := encList encDisjVert) [])))
  have hbr2 : ComputableInPolyTime
      (fun q : (InterpPar × InterpState) × (ℕ × Bool) =>
        if decide (q.1.1.2 ≤ (keepFn q).length) then (false, q.2 :: keepFn q, [])
        else if !(q.1.1.1.2.any fun v =>
            !((KFn q).any fun u => decide (u = v) || adjFn q.1.1.1.1 v u)) then
          (true, KFn q, (KFn q).filter fun u => decide (u ≠ q.2))
        else (false, KFn q, []))
      encIn encInterpState :=
    ComputableInPolyTime.ite (encC := encBool) (by fun_prop)
      ((ComputableInPolyTime.const (encOut := encBool) false).prod
        ((ComputableInPolyTime.cons' (by fun_prop) hkeep).prod
          (ComputableInPolyTime.const (encOut := encList encDisjVert) [])))
      hbr3
  have hbInJ : ComputableInPolyTime
      (fun q : (InterpPar × InterpState) × (ℕ × Bool) =>
        q.1.2.2.1.any fun u => decide (u = q.2)) encIn encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    exact disjVert_eq_polyTime (encIn := encPair encIn encDisjVert)
      (f := fun w => w.2) (g := fun w => w.1.2) (by fun_prop) (by fun_prop)
  have hbr1 := ComputableInPolyTime.ite (encC := encBool) hbInJ
    ((ComputableInPolyTime.const (encOut := encBool) false).prod
      ((show ComputableInPolyTime (fun q : (InterpPar × InterpState) × (ℕ × Bool) => q.1.2.2.1)
          encIn (encList encDisjVert) by fun_prop).prod
        (ComputableInPolyTime.const (encOut := encList encDisjVert) [])))
    hbr2
  have hfull := ComputableInPolyTime.ite (encC := encBool)
    (show ComputableInPolyTime (fun q : (InterpPar × InterpState) × (ℕ × Bool) => q.1.2.1)
      encIn encBool by fun_prop)
    (show ComputableInPolyTime (fun q : (InterpPar × InterpState) × (ℕ × Bool) => q.1.2)
      encIn encInterpState by fun_prop)
    hbr1
  exact hfull.of_enc_eq fun q => by
    congr 1
    rw [interpStep_eq_ite]
    dsimp only [keepFn, remFn, k0Fn, KFn, adjFn]
    simp only [decide_eq_true_eq]

private theorem interpStep_uncond_bounds (V₂ A B : List (ℕ × Bool))
    (adj : ℕ × Bool → ℕ × Bool → Bool) (k' : ℕ) (l : List (ℕ × Bool))
    (hl : ∀ b ∈ l, b ∈ B) (st : InterpState) (t : ℕ)
    (h1 : st.2.1.length ≤ A.length + k' + 1 + t)
    (h2 : st.2.2.length ≤ A.length + k' + 1 + t)
    (hsub1 : ∀ u ∈ st.2.1, u ∈ A ∨ u ∈ B ∨ u ∈ V₂)
    (hsub2 : ∀ u ∈ st.2.2, u ∈ A ∨ u ∈ B ∨ u ∈ V₂) :
    let res := l.foldl (interpStep V₂ adj k') st
    res.2.1.length ≤ A.length + k' + 1 + t + l.length ∧
    res.2.2.length ≤ A.length + k' + 1 + t + l.length ∧
    (∀ u ∈ res.2.1, u ∈ A ∨ u ∈ B ∨ u ∈ V₂) ∧
    (∀ u ∈ res.2.2, u ∈ A ∨ u ∈ B ∨ u ∈ V₂) := by
  induction l generalizing st t with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, add_zero]
    exact ⟨h1, h2, hsub1, hsub2⟩
  | cons b rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hbB : b ∈ B := hl b List.mem_cons_self
    have hstep :
        (interpStep V₂ adj k' st b).2.1.length ≤ A.length + k' + 1 + (t + 1) ∧
        (interpStep V₂ adj k' st b).2.2.length ≤ A.length + k' + 1 + (t + 1) ∧
        (∀ u ∈ (interpStep V₂ adj k' st b).2.1, u ∈ A ∨ u ∈ B ∨ u ∈ V₂) ∧
        (∀ u ∈ (interpStep V₂ adj k' st b).2.2, u ∈ A ∨ u ∈ B ∨ u ∈ V₂) := by
      rw [interpStep_eq_ite]
      cases hd : st.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hjb : st.2.1.any (fun u => decide (u = b))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          set keep := st.2.1.filter (fun u => !adj u b)
          set rem := st.2.1.filter (fun u => adj u b)
          have hkeep_le : keep.length ≤ st.2.1.length := List.length_filter_le _ _
          have hkeep_sub : ∀ u ∈ keep, u ∈ A ∨ u ∈ B ∨ u ∈ V₂ := fun u hu =>
            hsub1 u (List.mem_filter.mp hu).1
          by_cases hkg : k' ≤ keep.length
          · simp only [hkg, ↓reduceIte, List.length_cons, List.length_nil]
            refine ⟨by omega, by omega, fun u hu => ?_, fun _ h => nomatch h⟩
            rcases List.mem_cons.mp hu with rfl | huk
            · exact Or.inr (Or.inl hbB)
            · exact hkeep_sub u huk
          · simp only [hkg, ↓reduceIte]
            set K₀ := b :: (keep ++ rem.take (k' - keep.length))
            have hK₀_len : K₀.length ≤ k' + 1 := by
              simp only [K₀, List.length_cons, List.length_append, List.length_take]
              omega
            have hK₀_sub : ∀ u ∈ K₀, u ∈ A ∨ u ∈ B ∨ u ∈ V₂ := by
              intro u hu
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact Or.inr (Or.inl hbB)
              · rcases List.mem_append.mp hu' with huk | hur
                · exact hkeep_sub u huk
                · exact hsub1 u (List.mem_filter.mp (List.mem_of_mem_take hur)).1
            obtain ⟨hK_len, hK_sub0⟩ := repairStep_iter_bounds V₂ adj b K₀ k'
            set K := (repairStep V₂ adj b)^[k'] K₀
            have hK_sub : ∀ u ∈ K, u ∈ A ∨ u ∈ B ∨ u ∈ V₂ := fun u hu => by
              rcases hK_sub0 u hu with hu1 | hu2
              · exact hK₀_sub u hu1
              · exact Or.inr (Or.inr hu2)
            cases hdom :
                !(V₂.any fun v => !(K.any fun u => decide (u = v) || adj v u))
            · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
              exact ⟨by omega, by omega, hK_sub, fun _ h => nomatch h⟩
            · simp only [↓reduceIte]
              refine ⟨by omega, ?_, hK_sub, fun u hu => hK_sub u (List.mem_filter.mp hu).1⟩
              exact (List.length_filter_le _ _).trans (by omega)
        · simp only [↓reduceIte, List.length_nil]
          exact ⟨by omega, by omega, hsub1, fun _ h => nomatch h⟩
      · simp only [↓reduceIte]
        exact ⟨by omega, by omega, hsub1, hsub2⟩
    obtain ⟨r1, r2, r3, r4⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem b hu))
      (interpStep V₂ adj k' st b) (t + 1) hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2
    exact ⟨by omega, by omega, r3, r4⟩

/-- `interpolateDisjoint` on `ℕ × Bool` with `disjointDistAdj` is computable in polynomial time. -/
public theorem interpolateDisjoint_disj_polyTime :
    ComputableInPolyTime
      (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) =>
        interpolateDisjoint p.1.1.1.2 p.1.2 p.2
          (disjointDistAdj p.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.1.1.1.1.2 p.1.1.1.1.2)
          p.1.1.2)
      (encPair (encPair encInterpPar (encList encDisjVert)) (encList encDisjVert))
      (encPair (encList encDisjVert) (encList encDisjVert)) := by
  let encIn := encPair (encPair encInterpPar (encList encDisjVert)) (encList encDisjVert)
  let adjFn : DisjAdjPar → (ℕ × Bool) → (ℕ × Bool) → Bool := fun par u v =>
    disjointDistAdj par.1.1.1 par.1.1.2 par.1.2 par.2 u v
  have hpar : ComputableInPolyTime
      (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) => p.1.1) encIn encInterpPar := by
    fun_prop
  have hlist : ComputableInPolyTime
      (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) => p.2)
      encIn (encList encDisjVert) := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) =>
        ((false, p.1.2, []) : InterpState))
      encIn encInterpState :=
    (ComputableInPolyTime.const (encOut := encBool) false).prod
      ((show ComputableInPolyTime
          (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) => p.1.2)
          encIn (encList encDisjVert) by fun_prop).prod
        (ComputableInPolyTime.const (encOut := encList encDisjVert) []))
  let Bmax : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) → ℕ := fun p =>
    (encList encDisjVert p.1.2).length + (encList encDisjVert p.2).length +
      (encList encDisjVert p.1.1.1.2).length + p.1.1.2 + 2
  have hBmax_pb : PolyBounded (fun p => (encIn p).length) Bmax := by
    have hA : PolyBounded (fun p => (encIn p).length)
        (fun p => (encList encDisjVert p.1.2).length) :=
      (show ComputableInPolyTime (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) => p.1.2)
        encIn (encList encDisjVert) by fun_prop).polyBounded_length
    have hB : PolyBounded (fun p => (encIn p).length)
        (fun p => (encList encDisjVert p.2).length) := hlist.polyBounded_length
    have hV : PolyBounded (fun p => (encIn p).length)
        (fun p => (encList encDisjVert p.1.1.1.2).length) :=
      (show ComputableInPolyTime
        (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) => p.1.1.1.2)
        encIn (encList encDisjVert) by fun_prop).polyBounded_length
    have hk : PolyBounded (fun p => (encIn p).length) (fun p => p.1.1.2) :=
      (show ComputableInPolyTime
        (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) => p.1.1.2)
        encIn encUnary by fun_prop).polyBounded
    exact (((hA.add hB).add hV).add hk).add (.const 2)
  let sizeSt : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) → ℕ := fun p =>
    16 * (Bmax p * (2 * Bmax p + 1) + 4)
  have hsizeSt_pb : PolyBounded (fun p => (encIn p).length) sizeSt :=
    (PolyBounded.const 16).mul
      ((hBmax_pb.mul (((PolyBounded.const 2).mul hBmax_pb).add (.const 1))).add (.const 4))
  have hfold := ComputableInPolyTime.foldlWith
    (encIn := encIn) (encA := encDisjVert) (encB := encInterpState)
    (encL := encList encDisjVert)
    (step := fun (par : InterpPar) (st : InterpState) (b : ℕ × Bool) =>
      interpStep par.1.2 (adjFn par.1.1) par.2 st b)
    hpar hlist hinit
    (interpStep_disj_polyTime.of_enc_eq fun _ => rfl)
    hsizeSt_pb
    (fun p i hi => by
      obtain ⟨h1, h2, hsub1, hsub2⟩ := interpStep_uncond_bounds p.1.1.1.2 p.1.2 p.2
        (adjFn p.1.1.1.1) p.1.1.2 (p.2.take i) (fun b hb => List.mem_of_mem_take hb)
        (false, p.1.2, []) 0 (by simp; omega) (by simp) (fun _ h => Or.inl h) (fun _ h => nomatch h)
      have hAlen := SizedListEncoding.length_le (encA := encDisjVert)
        (encL := encList encDisjVert) p.1.2
      have hBlen := SizedListEncoding.length_le (encA := encDisjVert)
        (encL := encList encDisjVert) p.2
      have htl : (p.2.take i).length ≤ p.2.length := by simp
      have hel : ∀ u : ℕ × Bool, (u ∈ p.1.2 ∨ u ∈ p.2 ∨ u ∈ p.1.1.1.2) →
          (encDisjVert u).length ≤ Bmax p := by
        intro u hu
        dsimp only [Bmax]
        rcases hu with hA | hB | hV
        · exact (SizedListEncoding.length_elem_le (encA := encDisjVert)
            (encL := encList encDisjVert) p.1.2 u hA).trans (by omega)
        · exact (SizedListEncoding.length_elem_le (encA := encDisjVert)
            (encL := encList encDisjVert) p.2 u hB).trans (by omega)
        · exact (SizedListEncoding.length_elem_le (encA := encDisjVert)
            (encL := encList encDisjVert) p.1.1.1.2 u hV).trans (by omega)
      set res := (p.2.take i).foldl (interpStep p.1.1.1.2 (adjFn p.1.1.1.1) p.1.1.2)
        (false, p.1.2, [])
      have he1 : (encList encDisjVert res.2.1).length ≤ Bmax p * (2 * Bmax p + 1) :=
        (length_encList_le encDisjVert res.2.1 (b := Bmax p) fun u hu => hel u (hsub1 u hu)).trans
          (Nat.mul_le_mul_right _ (by dsimp only [Bmax]; omega))
      have he2 : (encList encDisjVert res.2.2).length ≤ Bmax p * (2 * Bmax p + 1) :=
        (length_encList_le encDisjVert res.2.2 (b := Bmax p) fun u hu => hel u (hsub2 u hu)).trans
          (Nat.mul_le_mul_right _ (by dsimp only [Bmax]; omega))
      simp only [encInterpState, length_encPair, encBool_apply, List.length_singleton]
      dsimp only [sizeSt]
      omega)
  let resFn : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) → InterpState := fun p =>
    p.2.foldl (interpStep p.1.1.1.2 (adjFn p.1.1.1.1) p.1.1.2) (false, p.1.2, [])
  have hres : ComputableInPolyTime resFn encIn encInterpState := hfold.of_enc_eq fun _ => rfl
  have hres1 : ComputableInPolyTime (fun p => (resFn p).1) encIn encBool :=
    ((ComputableInPolyTime.fst encBool _).comp hres).of_enc_eq fun _ => rfl
  have hres2 : ComputableInPolyTime (fun p => (resFn p).2) encIn
      (encPair (encList encDisjVert) (encList encDisjVert)) :=
    ((ComputableInPolyTime.snd encBool _).comp hres).of_enc_eq fun _ => rfl
  have hJ : ComputableInPolyTime (fun p => (resFn p).2.1) encIn (encList encDisjVert) :=
    ((ComputableInPolyTime.fst _ _).comp hres2).of_enc_eq fun _ => rfl
  have hKelse : ComputableInPolyTime
      (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) =>
        p.2 ++ ((resFn p).2.1.filter (fun u => !(p.2.any (fun b => decide (b = u))))).take
          (p.1.1.2 - p.2.length))
      encIn (encList encDisjVert) := by
    have hfilt : ComputableInPolyTime
        (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) =>
          (resFn p).2.1.filter fun u => !(p.2.any fun b => decide (b = u)))
        encIn (encList encDisjVert) := by
      refine ComputableInPolyTime.filterWithInput hJ ?_
      have hany : ComputableInPolyTime
          (fun q : ((InterpPar × List (ℕ × Bool)) × List (ℕ × Bool)) × (ℕ × Bool) =>
            q.1.2.any fun b => decide (b = q.2))
          (encPair encIn encDisjVert) encBool := by
        refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
        exact disjVert_eq_polyTime (encIn := encPair (encPair encIn encDisjVert) encDisjVert)
          (f := fun w => w.2) (g := fun w => w.1.2) (by fun_prop) (by fun_prop)
      exact (ComputableInPolyTime.bool_not.comp hany).of_enc_eq fun _ => rfl
    have hlen : ComputableInPolyTime
        (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) => p.1.1.2 - p.2.length)
        encIn encUnary := by fun_prop
    have htake : ComputableInPolyTime
        (fun p : (InterpPar × List (ℕ × Bool)) × List (ℕ × Bool) =>
          ((resFn p).2.1.filter fun u => !(p.2.any fun b => decide (b = u))).take
            (p.1.1.2 - p.2.length))
        encIn (encList encDisjVert) :=
      ComputableInPolyTime.listTakeWithInput hfilt hlen
    exact ComputableInPolyTime.listAppend' hlist htake
  have hite := ComputableInPolyTime.ite (encC := encBool) hres1 hres2 (hKelse.prod hKelse)
  exact hite.of_enc_eq fun _ => rfl

/-! ### Guarded Binary Search Over `λ` and Pseudo-Approximation -/

/-- Guarded `runJVCount` using `jvDualGrowthGuarded`. -/
@[expose] public def runJVCountGuarded (D F : List RatPoint) (δ₀ z : ℚ) : ℕ :=
  let st := jvDualGrowthGuarded D F z
  let O := (List.range F.length).filter (fun i => st.isOpen.getD i false)
  (greedyMIS O (distAdj F st.openTime δ₀)).length

/-- Guarded bisection step using `runJVCountGuarded`. -/
@[expose] public def bisectStepGuarded (D F : List RatPoint) (δ₀ : ℚ) (k' : ℕ)
    (p : ℚ × ℚ) : ℚ × ℚ :=
  let zMid := (p.1 + p.2) / 2
  if k' ≤ runJVCountGuarded D F δ₀ zMid then (zMid, p.2) else (p.1, zMid)

/-- Guarded binary search over opening cost `z ∈ [zLo, zHi]` for `nBisect` iterations. -/
@[expose] public def binarySearchLambdaGuarded (D F : List RatPoint) (δ₀ : ℚ) (k' : ℕ)
    (zLo zHi : ℚ) (nBisect : ℕ) : ℚ × ℚ :=
  if decide (zLo ≤ zHi) then (bisectStepGuarded D F δ₀ k')^[nBisect] (zLo, zHi)
  else (zLo, zHi)

/-- Guarded `(k' + 1)`-center pseudo-approximation using `binarySearchLambdaGuarded` and
`jvDualGrowthGuarded`. -/
@[expose] public def pseudoApproxAlgGuarded (D F : List RatPoint) (δ₀ eps' : ℚ) (k' : ℕ) :
    List RatPoint :=
  let costs := costMatrix D F
  let dMax := maxMatrixEntry costs
  let dMinPos := minPosPairwiseSqDist D
  let zLo := dMinPos / 64
  let zHi := 2 * (D.length : ℚ) * (dMax + 1)
  let nBisect := 4 * D.length + Nat.log 2 (dMax + 1).num.natAbs +
    Nat.log 2 dMinPos.den + Nat.log 2 eps'.den + 15
  let (z₁, z₂) := binarySearchLambdaGuarded D F δ₀ k' zLo zHi nBisect
  let st₁ := jvDualGrowthGuarded D F z₁
  let st₂ := jvDualGrowthGuarded D F z₂
  let O₁ := (List.range F.length).filter (fun i => st₁.isOpen.getD i false)
  let O₂ := (List.range F.length).filter (fun i => st₂.isOpen.getD i false)
  let I₁ := greedyMIS O₁ (distAdj F st₁.openTime δ₀)
  let I₂ := greedyMIS O₂ (distAdj F st₂.openTime δ₀)
  if I₁.length = k' then I₁.map (fun i => F.getD i [])
  else if I₂.length = k' then I₂.map (fun i => F.getD i [])
  else
    let V₂ := O₂.map (fun i => (i, true))
    let A := I₁.map (fun i => (i, false))
    let B := I₂.map (fun i => (i, true))
    let adj := disjointDistAdj F st₁.openTime st₂.openTime δ₀
    let (K, _) := interpolateDisjoint V₂ A B adj k'
    K.map (fun u => F.getD u.1 [])

private theorem bisectStepGuarded_uncond_bounds (D F : List RatPoint) (δ₀ : ℚ) (k' : ℕ)
    (zLo zHi : ℚ) (hle : zLo ≤ zHi) (r : ℕ) :
    let p := (bisectStepGuarded D F δ₀ k')^[r] (zLo, zHi)
    zLo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ zHi ∧
    p.1.den ∣ zLo.den * zHi.den * 2 ^ r ∧
    p.2.den ∣ zLo.den * zHi.den * 2 ^ r := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    exact ⟨le_rfl, hle, le_rfl, Nat.dvd_mul_right _ _, Nat.dvd_mul_left _ _⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3, hd1, hd2⟩ := ih
    set p := (bisectStepGuarded D F δ₀ k')^[r] (zLo, zHi)
    set zMid := (p.1 + p.2) / 2
    have hmid_den : zMid.den ∣ zLo.den * zHi.den * 2 ^ (r + 1) := by
      have hadd := rat_den_add_dvd hd1 hd2
      have hdiv := rat_den_div_nat_dvd hadd (by decide : (2 : ℕ) ≠ 0)
      simpa [zMid, pow_succ, mul_assoc] using hdiv
    have hpow : zLo.den * zHi.den * 2 ^ r ∣ zLo.den * zHi.den * 2 ^ (r + 1) := by
      rw [pow_succ, ← mul_assoc]; exact Nat.dvd_mul_right _ _
    unfold bisectStepGuarded
    dsimp only []
    split_ifs
    · exact ⟨by linarith, by linarith, h3, hmid_den, hd2.trans hpow⟩
    · exact ⟨h1, by linarith, by linarith, hd1.trans hpow, hmid_den⟩

private theorem binarySearchLambdaGuarded_eq {D F : List RatPoint} {δ₀ : ℚ} {k' : ℕ}
    {zLo zHi : ℚ} (hF : F ≠ []) (hzLo : 0 < zLo) (hle : zLo ≤ zHi) (r : ℕ) :
    (bisectStepGuarded D F δ₀ k')^[r] (zLo, zHi) =
      (bisectStep (costMatrix D F) F δ₀ k')^[r] (zLo, zHi) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    obtain ⟨h1, h2, _, _, _⟩ := bisectStepGuarded_uncond_bounds D F δ₀ k' zLo zHi hle r
    rw [ih] at h1 h2
    set p := (bisectStep (costMatrix D F) F δ₀ k')^[r] (zLo, zHi)
    have hmid_pos : 0 < (p.1 + p.2) / 2 := by linarith
    unfold bisectStepGuarded runJVCountGuarded
    rw [bisectStep_eq]
    dsimp only []
    rw [runJVCount_eq]
    dsimp only []
    rw [jvDualGrowthGuarded_eq hF hmid_pos]

/-- Whenever `D ≠ []` and `∀ x ∈ D, x ∈ F`, `pseudoApproxAlgGuarded` equals `pseudoApproxAlg`. -/
public theorem pseudoApproxAlgGuarded_eq {D F : List RatPoint} (hD : D ≠ [])
    (hDF : ∀ x ∈ D, x ∈ F) (δ₀ eps' : ℚ) (k' : ℕ) :
    pseudoApproxAlgGuarded D F δ₀ eps' k' = pseudoApproxAlg D F δ₀ eps' k' := by
  have hF : F ≠ [] := by
    cases D with
    | nil => exact absurd rfl hD
    | cons a _ =>
      intro hnil; have := hDF a List.mem_cons_self; rw [hnil] at this; cases this
  set costs := costMatrix D F
  set dMax := maxMatrixEntry costs
  set dMinPos := minPosPairwiseSqDist D
  set zLo := dMinPos / 64
  set zHi := 2 * (D.length : ℚ) * (dMax + 1)
  have hdMin_pos : 0 < dMinPos := minPosPairwiseSqDist_pos_uncond D
  have hzLo_pos : 0 < zLo := by dsimp only [zLo]; linarith
  have hdMax_nn : 0 ≤ dMax := maxMatrixEntry_nonneg costs
  have hdMin_le : dMinPos ≤ dMax + 1 := minPosPairwiseSqDist_le_maxMatrixEntry_add_one hDF
  have hDlen_ge1 : (1 : ℚ) ≤ (D.length : ℚ) := by exact_mod_cast List.length_pos_of_ne_nil hD
  have hzLo_le_zHi : zLo ≤ zHi := by
    dsimp only [zLo, zHi]
    nlinarith
  set nBisect := 4 * D.length + Nat.log 2 (dMax + 1).num.natAbs +
    Nat.log 2 dMinPos.den + Nat.log 2 eps'.den + 15
  have hbs_eq : binarySearchLambdaGuarded D F δ₀ k' zLo zHi nBisect =
      binarySearchLambda costs F δ₀ k' zLo zHi nBisect := by
    unfold binarySearchLambdaGuarded
    rw [binarySearchLambda_eq_iterate]
    simp only [decide_eq_true hzLo_le_zHi, ↓reduceIte]
    exact binarySearchLambdaGuarded_eq hF hzLo_pos hzLo_le_zHi nBisect
  obtain ⟨hz1_ge, hz12, _, _, _⟩ :=
    bisectStepGuarded_uncond_bounds D F δ₀ k' zLo zHi hzLo_le_zHi nBisect
  have hz1_pos : 0 < (binarySearchLambdaGuarded D F δ₀ k' zLo zHi nBisect).1 := by
    unfold binarySearchLambdaGuarded
    simp only [decide_eq_true hzLo_le_zHi, ↓reduceIte]
    linarith
  have hz2_pos : 0 < (binarySearchLambdaGuarded D F δ₀ k' zLo zHi nBisect).2 := by
    unfold binarySearchLambdaGuarded
    simp only [decide_eq_true hzLo_le_zHi, ↓reduceIte]
    linarith
  unfold pseudoApproxAlgGuarded
  rw [pseudoApproxAlg_eq]
  dsimp only []
  change (let (z₁, z₂) := binarySearchLambdaGuarded D F δ₀ k' zLo zHi nBisect; _) =
    (let (z₁, z₂) := binarySearchLambda costs F δ₀ k' zLo zHi nBisect; _)
  rw [← hbs_eq]
  rw [jvDualGrowthGuarded_eq hF hz1_pos, jvDualGrowthGuarded_eq hF hz2_pos]

/-- `runJVCountGuarded` is computable in polynomial time. -/
public theorem runJVCountGuarded_polyTime :
    ComputableInPolyTime
      (fun p : ((List RatPoint × List RatPoint) × ℚ) × ℚ =>
        runJVCountGuarded p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRatPointList encRatPointList) encRat) encRat) encUnary := by
  let encIn := encPair (encPair (encPair encRatPointList encRatPointList) encRat) encRat
  have hst : ComputableInPolyTime
      (fun p : ((List RatPoint × List RatPoint) × ℚ) × ℚ =>
        jvDualGrowthGuarded p.1.1.1 p.1.1.2 p.2)
      encIn encJVState := by
    have harg : ComputableInPolyTime
        (fun p : ((List RatPoint × List RatPoint) × ℚ) × ℚ => ((p.1.1.1, p.1.1.2), p.2))
        encIn (encPair (encPair encRatPointList encRatPointList) encRat) := by fun_prop
    exact (jvDualGrowthGuarded_polyTime.comp harg).of_enc_eq fun _ => rfl
  have hisO : ComputableInPolyTime
      (fun p : ((List RatPoint × List RatPoint) × ℚ) × ℚ =>
        (jvDualGrowthGuarded p.1.1.1 p.1.1.2 p.2).isOpen)
      encIn (encList encBool) :=
    (jvState_isOpen_polyTime.comp hst).of_enc_eq fun _ => rfl
  have hot : ComputableInPolyTime
      (fun p : ((List RatPoint × List RatPoint) × ℚ) × ℚ =>
        (jvDualGrowthGuarded p.1.1.1 p.1.1.2 p.2).openTime)
      encIn (encList encRat) :=
    (jvState_openTime_polyTime.comp hst).of_enc_eq fun _ => rfl
  have hO : ComputableInPolyTime
      (fun p : ((List RatPoint × List RatPoint) × ℚ) × ℚ =>
        (List.range p.1.1.2.length).filter fun i =>
          (jvDualGrowthGuarded p.1.1.1 p.1.1.2 p.2).isOpen.getD i false)
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    have ho' : ComputableInPolyTime
        (fun q : (((List RatPoint × List RatPoint) × ℚ) × ℚ) × ℕ =>
          (jvDualGrowthGuarded q.1.1.1.1 q.1.1.1.2 q.1.2).isOpen)
        (encPair encIn encUnary) (encList encBool) :=
      (hisO.comp (ComputableInPolyTime.fst encIn encUnary)).of_enc_eq fun _ => rfl
    fun_prop
  have hI : ComputableInPolyTime
      (fun p : ((List RatPoint × List RatPoint) × ℚ) × ℚ =>
        greedyMIS
          ((List.range p.1.1.2.length).filter fun i =>
            (jvDualGrowthGuarded p.1.1.1 p.1.1.2 p.2).isOpen.getD i false)
          (distAdj p.1.1.2 (jvDualGrowthGuarded p.1.1.1 p.1.1.2 p.2).openTime p.1.2))
      encIn (encList encUnary) := by
    have hF : ComputableInPolyTime
        (fun p : ((List RatPoint × List RatPoint) × ℚ) × ℚ => p.1.1.2)
        encIn encRatPointList := by fun_prop
    have hδ : ComputableInPolyTime
        (fun p : ((List RatPoint × List RatPoint) × ℚ) × ℚ => p.1.2) encIn encRat := by fun_prop
    have harg := ((hF.prod hot).prod hδ).prod hO
    exact (greedyMIS_distAdj_polyTime.comp harg).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.length_list encUnary).comp hI).of_enc_eq fun _ => rfl

private theorem rat_abs_le_natAbs_num (r : ℚ) : |r| ≤ (r.num.natAbs : ℚ) := by
  have hd_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.pos
  have hd1 : (1 : ℚ) ≤ (r.den : ℚ) := by exact_mod_cast r.pos
  have hr : |r| = (r.num.natAbs : ℚ) / (r.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den r]
    rw [abs_div, abs_of_pos hd_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hr, div_le_iff₀ hd_pos]
  nlinarith [Nat.cast_nonneg (α := ℚ) r.num.natAbs]

private theorem encRat_le_of_interval {q zLo zHi : ℚ} {r L : ℕ}
    (hlo : zLo ≤ q) (hhi : q ≤ zHi)
    (hden : q.den ∣ zLo.den * zHi.den * 2 ^ r)
    (hlo_d : zLo.den ≤ 2 ^ L) (hhi_d : zHi.den ≤ 2 ^ L)
    (hlo_n : zLo.num.natAbs ≤ 2 ^ L) (hhi_n : zHi.num.natAbs ≤ 2 ^ L) :
    (encRat q).length ≤ 10 * L + 5 * r + 12 := by
  have hprod_pos : 0 < zLo.den * zHi.den * 2 ^ r :=
    Nat.mul_pos (Nat.mul_pos zLo.pos zHi.pos) (Nat.pow_pos (by omega))
  have hden_le : q.den ≤ 2 ^ (2 * L + r) := by
    calc q.den ≤ zLo.den * zHi.den * 2 ^ r := Nat.le_of_dvd hprod_pos hden
      _ ≤ 2 ^ L * 2 ^ L * 2 ^ r := Nat.mul_le_mul_right _ (Nat.mul_le_mul hlo_d hhi_d)
      _ = 2 ^ (2 * L + r) := by rw [← pow_add, ← pow_add]; congr 1; omega
  have habs_q : |q| ≤ (zLo.num.natAbs + zHi.num.natAbs : ℕ) := by
    have h1 := rat_abs_le_natAbs_num zLo
    have h2 := rat_abs_le_natAbs_num zHi
    have h3 : |q| ≤ max |zLo| |zHi| := abs_le.mpr
      ⟨by linarith [neg_abs_le zLo, le_max_left |zLo| |zHi|],
        by linarith [le_abs_self zHi, le_max_right |zLo| |zHi|]⟩
    push_cast
    have : max |zLo| |zHi| ≤ (zLo.num.natAbs : ℚ) + (zHi.num.natAbs : ℚ) :=
      max_le (by linarith [Nat.cast_nonneg (α := ℚ) zHi.num.natAbs])
        (by linarith [Nat.cast_nonneg (α := ℚ) zLo.num.natAbs])
    linarith
  have hnum_eq : (q.num.natAbs : ℚ) = |q| * (q.den : ℚ) := by
    have hdz : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hd_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
    have h1 : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den q]
      rw [abs_div, abs_of_pos hd_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h1, div_mul_cancel₀ _ hdz]
  have hnum_le_q : (q.num.natAbs : ℚ) ≤
      ((zLo.num.natAbs + zHi.num.natAbs : ℕ) : ℚ) * (q.den : ℚ) := by
    rw [hnum_eq]
    exact mul_le_mul_of_nonneg_right habs_q (Nat.cast_nonneg _)
  have hnum_nat : q.num.natAbs ≤ (zLo.num.natAbs + zHi.num.natAbs) * q.den := by
    exact_mod_cast hnum_le_q
  have hnum_pow : q.num.natAbs ≤ 2 ^ (3 * L + r + 1) := by
    have hsum : zLo.num.natAbs + zHi.num.natAbs ≤ 2 ^ (L + 1) := by rw [pow_succ]; omega
    calc q.num.natAbs ≤ (zLo.num.natAbs + zHi.num.natAbs) * q.den := hnum_nat
      _ ≤ 2 ^ (L + 1) * 2 ^ (2 * L + r) := Nat.mul_le_mul hsum hden_le
      _ = 2 ^ (3 * L + r + 1) := by rw [← pow_add]; congr 1; omega
  have hsz := length_encRat_le q hnum_pow hden_le
  have hs1 : (2 ^ (3 * L + r + 1)).size = 3 * L + r + 2 := Nat.size_pow
  have hs2 : (2 ^ (2 * L + r)).size = 2 * L + r + 1 := Nat.size_pow
  omega

/-- Parameter tuple type for `binarySearchLambdaGuarded`. -/
public abbrev BisectPar := ((List RatPoint × List RatPoint) × ℚ) × ℕ

/-- Encoding for `BisectPar`. -/
public abbrev encBisectPar : BisectPar ↪ List Bool :=
  encPair (encPair (encPair encRatPointList encRatPointList) encRat) encUnary

/-- `binarySearchLambdaGuarded` is computable in polynomial time. -/
public theorem binarySearchLambdaGuarded_polyTime :
    ComputableInPolyTime
      (fun p : (BisectPar × (ℚ × ℚ)) × ℕ =>
        binarySearchLambdaGuarded p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encBisectPar (encPair encRat encRat)) encUnary)
      (encPair encRat encRat) := by
  let encIn := encPair (encPair encBisectPar (encPair encRat encRat)) encUnary
  have hstep : ComputableInPolyTime
      (fun q : BisectPar × (ℚ × ℚ) =>
        bisectStepGuarded q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair encBisectPar (encPair encRat encRat)) (encPair encRat encRat) := by
    let encQ := encPair encBisectPar (encPair encRat encRat)
    have hmid : ComputableInPolyTime (fun q : BisectPar × (ℚ × ℚ) => (q.2.1 + q.2.2) / 2)
        encQ encRat :=
      ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_add' (by fun_prop) (by fun_prop))
        (ComputableInPolyTime.const (encOut := encRat) (2 : ℚ))
    have hcnt : ComputableInPolyTime
        (fun q : BisectPar × (ℚ × ℚ) =>
          runJVCountGuarded q.1.1.1.1 q.1.1.1.2 q.1.1.2 ((q.2.1 + q.2.2) / 2))
        encQ encUnary := by
      have harg := (show ComputableInPolyTime
          (fun q : BisectPar × (ℚ × ℚ) => q.1.1) encQ
          (encPair (encPair encRatPointList encRatPointList) encRat) by fun_prop).prod hmid
      exact (runJVCountGuarded_polyTime.comp harg).of_enc_eq fun _ => rfl
    have hcmp : ComputableInPolyTime
        (fun q : BisectPar × (ℚ × ℚ) =>
          decide (q.1.2 ≤ runJVCountGuarded q.1.1.1.1 q.1.1.1.2 q.1.1.2 ((q.2.1 + q.2.2) / 2)))
        encQ encBool := by fun_prop
    have hite := ComputableInPolyTime.ite (encC := encBool) hcmp
      (hmid.prod (show ComputableInPolyTime (fun q : BisectPar × (ℚ × ℚ) => q.2.2) encQ encRat by
        fun_prop))
      ((show ComputableInPolyTime (fun q : BisectPar × (ℚ × ℚ) => q.2.1) encQ encRat by
        fun_prop).prod hmid)
    exact hite.of_enc_eq fun q => by
      congr 1; unfold bisectStepGuarded; simp only [decide_eq_true_eq]
  have hpar : ComputableInPolyTime (fun p : (BisectPar × (ℚ × ℚ)) × ℕ => p.1.1)
      encIn encBisectPar := by fun_prop
  have hinit : ComputableInPolyTime (fun p : (BisectPar × (ℚ × ℚ)) × ℕ => p.1.2)
      encIn (encPair encRat encRat) := by fun_prop
  have hcount : ComputableInPolyTime
      (fun p : (BisectPar × (ℚ × ℚ)) × ℕ => if decide (p.1.2.1 ≤ p.1.2.2) then p.2 else 0)
      encIn encUnary :=
    ComputableInPolyTime.ite (encC := encBool) (by fun_prop)
      (ComputableInPolyTime.snd _ encUnary)
      (ComputableInPolyTime.const (encOut := encUnary) 0)
  let Lfun : (BisectPar × (ℚ × ℚ)) × ℕ → ℕ := fun p =>
    (encRat p.1.2.1).length + (encRat p.1.2.2).length + p.2 + 4
  have hL_pb : PolyBounded (fun p => (encIn p).length) Lfun := by
    have h1 : PolyBounded (fun p => (encIn p).length) (fun p => (encRat p.1.2.1).length) :=
      (show ComputableInPolyTime (fun p : (BisectPar × (ℚ × ℚ)) × ℕ => p.1.2.1)
        encIn encRat by fun_prop).polyBounded_length
    have h2 : PolyBounded (fun p => (encIn p).length) (fun p => (encRat p.1.2.2).length) :=
      (show ComputableInPolyTime (fun p : (BisectPar × (ℚ × ℚ)) × ℕ => p.1.2.2)
        encIn encRat by fun_prop).polyBounded_length
    have h3 : PolyBounded (fun p => (encIn p).length) (fun p => p.2) :=
      (ComputableInPolyTime.snd (encPair encBisectPar (encPair encRat encRat)) encUnary).polyBounded
    exact ((h1.add h2).add h3).add (.const 4)
  let sizeFun : (BisectPar × (ℚ × ℚ)) × ℕ → ℕ := fun p => 64 * (Lfun p + 4)
  have hsize_pb : PolyBounded (fun p => (encIn p).length) sizeFun :=
    (PolyBounded.const 64).mul (hL_pb.add (.const 4))
  have hiter := ComputableInPolyTime.iterateWith
    (encIn := encIn)
    (step := fun (par : BisectPar) =>
      bisectStepGuarded par.1.1.1 par.1.1.2 par.1.2 par.2)
    hpar hcount hinit hstep hsize_pb
    (fun p r hr => by
      rcases p with ⟨⟨⟨⟨⟨D, F⟩, δ₀⟩, k'⟩, ⟨zLo, zHi⟩⟩, nB⟩
      by_cases hle : zLo ≤ zHi
      · have hr' : r ≤ nB := by simpa [hle] using hr
        obtain ⟨h1, h2, h3, hd1, hd2⟩ :=
          bisectStepGuarded_uncond_bounds D F δ₀ k' zLo zHi hle r
        have hlo_d : zLo.den ≤ 2 ^ Lfun (((((D, F), δ₀), k'), (zLo, zHi)), nB) :=
          (den_lt_two_pow_length_encRat zLo).le.trans
            (Nat.pow_le_pow_right (by omega) (by dsimp only [Lfun]; omega))
        have hhi_d : zHi.den ≤ 2 ^ Lfun (((((D, F), δ₀), k'), (zLo, zHi)), nB) :=
          (den_lt_two_pow_length_encRat zHi).le.trans
            (Nat.pow_le_pow_right (by omega) (by dsimp only [Lfun]; omega))
        have hlo_n : zLo.num.natAbs ≤ 2 ^ Lfun (((((D, F), δ₀), k'), (zLo, zHi)), nB) :=
          (natAbs_num_lt_two_pow_length_encRat zLo).le.trans
            (Nat.pow_le_pow_right (by omega) (by dsimp only [Lfun]; omega))
        have hhi_n : zHi.num.natAbs ≤ 2 ^ Lfun (((((D, F), δ₀), k'), (zLo, zHi)), nB) :=
          (natAbs_num_lt_two_pow_length_encRat zHi).le.trans
            (Nat.pow_le_pow_right (by omega) (by dsimp only [Lfun]; omega))
        have he1 := encRat_le_of_interval h1 (h2.trans h3) hd1 hlo_d hhi_d hlo_n hhi_n
        have he2 := encRat_le_of_interval (h1.trans h2) h3 hd2 hlo_d hhi_d hlo_n hhi_n
        simp only [length_encPair]
        dsimp only [sizeFun, Lfun] at he1 he2 ⊢
        omega
      · have hr0 : r = 0 := by simp [hle] at hr; omega
        subst hr0
        simp only [Function.iterate_zero, id_eq, length_encPair]
        dsimp only [sizeFun, Lfun]
        omega)
  exact hiter.of_enc_eq fun p => by
    congr 1
    unfold binarySearchLambdaGuarded
    by_cases hle : p.1.2.1 ≤ p.1.2.2
    · simp only [decide_eq_true hle, ↓reduceIte]
    · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte, Function.iterate_zero, id_eq]

private abbrev PseudoIn := (((List RatPoint × List RatPoint) × ℚ) × ℚ) × ℕ

/-- `pseudoApproxAlgGuarded` is computable in polynomial time for unary `k'`. -/
public theorem pseudoApproxAlgGuarded_polyTime :
    ComputableInPolyTime
      (fun p : (((List RatPoint × List RatPoint) × ℚ) × ℚ) × ℕ =>
        pseudoApproxAlgGuarded p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encRatPointList encRatPointList) encRat) encRat) encUnary)
      encRatPointList := by
  let encIn :=
    encPair (encPair (encPair (encPair encRatPointList encRatPointList) encRat) encRat) encUnary
  have hcosts : ComputableInPolyTime (fun p : PseudoIn => costMatrix p.1.1.1.1 p.1.1.1.2)
      encIn (encList (encList encRat)) :=
    (costMatrix_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hdMax : ComputableInPolyTime
      (fun p : PseudoIn => maxMatrixEntry (costMatrix p.1.1.1.1 p.1.1.1.2)) encIn encRat :=
    (maxMatrixEntry_polyTime.comp hcosts).of_enc_eq fun _ => rfl
  have hdMinPos : ComputableInPolyTime (fun p : PseudoIn => minPosPairwiseSqDist p.1.1.1.1)
      encIn encRat :=
    (minPosPairwiseSqDist_polyTime.comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hzLo : ComputableInPolyTime (fun p : PseudoIn => minPosPairwiseSqDist p.1.1.1.1 / 64)
      encIn encRat :=
    ComputableInPolyTime.rat_div' hdMinPos (ComputableInPolyTime.const (encOut := encRat) (64 : ℚ))
  have hzHi : ComputableInPolyTime
      (fun p : PseudoIn =>
        2 * (p.1.1.1.1.length : ℚ) * (maxMatrixEntry (costMatrix p.1.1.1.1 p.1.1.1.2) + 1))
      encIn encRat := by
    have hDlenQ : ComputableInPolyTime (fun p : PseudoIn => (p.1.1.1.1.length : ℚ)) encIn encRat :=
      (ComputableInPolyTime.rat_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (encOut := encRat) (2 : ℚ))
        hDlenQ)
      (ComputableInPolyTime.rat_add' hdMax (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)))
  have hnBisect : ComputableInPolyTime
      (fun p : PseudoIn =>
        4 * p.1.1.1.1.length +
          Nat.log 2 (maxMatrixEntry (costMatrix p.1.1.1.1 p.1.1.1.2) + 1).num.natAbs +
          Nat.log 2 (minPosPairwiseSqDist p.1.1.1.1).den +
          Nat.log 2 p.1.2.den + 15)
      encIn encUnary := by
    have hlog1 : ComputableInPolyTime
        (fun p : PseudoIn =>
          Nat.log 2 (maxMatrixEntry (costMatrix p.1.1.1.1 p.1.1.1.2) + 1).num.natAbs)
        encIn encUnary := by
      have hplus1 : ComputableInPolyTime
          (fun p : PseudoIn => maxMatrixEntry (costMatrix p.1.1.1.1 p.1.1.1.2) + 1) encIn encRat :=
        ComputableInPolyTime.rat_add' hdMax (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ))
      have hna : ComputableInPolyTime
          (fun p : PseudoIn => (maxMatrixEntry (costMatrix p.1.1.1.1 p.1.1.1.2) + 1).num.natAbs)
          encIn encNat :=
        (ComputableInPolyTime.intBin_natAbs.comp
          (ComputableInPolyTime.rat_num.comp hplus1)).of_enc_eq fun _ => rfl
      exact (ComputableInPolyTime.binary_log_two.comp hna).of_enc_eq fun _ => rfl
    have hlog2 : ComputableInPolyTime
        (fun p : PseudoIn => Nat.log 2 (minPosPairwiseSqDist p.1.1.1.1).den) encIn encUnary :=
      (ComputableInPolyTime.binary_log_two.comp
        (ComputableInPolyTime.rat_den.comp hdMinPos)).of_enc_eq fun _ => rfl
    have hlog3 : ComputableInPolyTime (fun p : PseudoIn => Nat.log 2 p.1.2.den) encIn encUnary :=
      (ComputableInPolyTime.binary_log_two.comp
        (ComputableInPolyTime.rat_den.comp (by fun_prop))).of_enc_eq fun _ => rfl
    fun_prop
  let bsFn : PseudoIn → ℚ × ℚ := fun p =>
    binarySearchLambdaGuarded p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2
      (minPosPairwiseSqDist p.1.1.1.1 / 64)
      (2 * (p.1.1.1.1.length : ℚ) * (maxMatrixEntry (costMatrix p.1.1.1.1 p.1.1.1.2) + 1))
      (4 * p.1.1.1.1.length +
        Nat.log 2 (maxMatrixEntry (costMatrix p.1.1.1.1 p.1.1.1.2) + 1).num.natAbs +
        Nat.log 2 (minPosPairwiseSqDist p.1.1.1.1).den +
        Nat.log 2 p.1.2.den + 15)
  have hbs : ComputableInPolyTime bsFn encIn (encPair encRat encRat) := by
    have hbPar : ComputableInPolyTime (fun p : PseudoIn => (p.1.1, p.2)) encIn encBisectPar := by
      fun_prop
    exact (binarySearchLambdaGuarded_polyTime.comp
      ((hbPar.prod (hzLo.prod hzHi)).prod hnBisect)).of_enc_eq fun _ => rfl
  let st1Fn : PseudoIn → JVState := fun p => jvDualGrowthGuarded p.1.1.1.1 p.1.1.1.2 (bsFn p).1
  let st2Fn : PseudoIn → JVState := fun p => jvDualGrowthGuarded p.1.1.1.1 p.1.1.1.2 (bsFn p).2
  have hst1 : ComputableInPolyTime st1Fn encIn encJVState := by
    have hz1 : ComputableInPolyTime (fun p : PseudoIn => (bsFn p).1) encIn encRat :=
      ((ComputableInPolyTime.fst encRat encRat).comp hbs).of_enc_eq fun _ => rfl
    have hDF : ComputableInPolyTime (fun p : PseudoIn => p.1.1.1) encIn
        (encPair encRatPointList encRatPointList) := by fun_prop
    exact (jvDualGrowthGuarded_polyTime.comp (hDF.prod hz1)).of_enc_eq fun _ => rfl
  have hst2 : ComputableInPolyTime st2Fn encIn encJVState := by
    have hz2 : ComputableInPolyTime (fun p : PseudoIn => (bsFn p).2) encIn encRat :=
      ((ComputableInPolyTime.snd encRat encRat).comp hbs).of_enc_eq fun _ => rfl
    have hDF : ComputableInPolyTime (fun p : PseudoIn => p.1.1.1) encIn
        (encPair encRatPointList encRatPointList) := by fun_prop
    exact (jvDualGrowthGuarded_polyTime.comp (hDF.prod hz2)).of_enc_eq fun _ => rfl
  let O1Fn : PseudoIn → List ℕ := fun p =>
    (List.range p.1.1.1.2.length).filter fun i => (st1Fn p).isOpen.getD i false
  let O2Fn : PseudoIn → List ℕ := fun p =>
    (List.range p.1.1.1.2.length).filter fun i => (st2Fn p).isOpen.getD i false
  have hO1 : ComputableInPolyTime O1Fn encIn (encList encUnary) := by
    have hisO := (jvState_isOpen_polyTime.comp hst1).of_enc_eq fun _ => rfl
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    have ho' : ComputableInPolyTime (fun q : PseudoIn × ℕ => (st1Fn q.1).isOpen)
        (encPair encIn encUnary) (encList encBool) :=
      (hisO.comp (ComputableInPolyTime.fst encIn encUnary)).of_enc_eq fun _ => rfl
    fun_prop
  have hO2 : ComputableInPolyTime O2Fn encIn (encList encUnary) := by
    have hisO := (jvState_isOpen_polyTime.comp hst2).of_enc_eq fun _ => rfl
    refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
    have ho' : ComputableInPolyTime (fun q : PseudoIn × ℕ => (st2Fn q.1).isOpen)
        (encPair encIn encUnary) (encList encBool) :=
      (hisO.comp (ComputableInPolyTime.fst encIn encUnary)).of_enc_eq fun _ => rfl
    fun_prop
  have hot1 : ComputableInPolyTime (fun p : PseudoIn => (st1Fn p).openTime)
      encIn (encList encRat) :=
    (jvState_openTime_polyTime.comp hst1).of_enc_eq fun _ => rfl
  have hot2 : ComputableInPolyTime (fun p : PseudoIn => (st2Fn p).openTime)
      encIn (encList encRat) :=
    (jvState_openTime_polyTime.comp hst2).of_enc_eq fun _ => rfl
  have hF : ComputableInPolyTime (fun p : PseudoIn => p.1.1.1.2) encIn encRatPointList := by
    fun_prop
  have hδ : ComputableInPolyTime (fun p : PseudoIn => p.1.1.2) encIn encRat := by fun_prop
  let I1Fn : PseudoIn → List ℕ := fun p =>
    greedyMIS (O1Fn p) (distAdj p.1.1.1.2 (st1Fn p).openTime p.1.1.2)
  let I2Fn : PseudoIn → List ℕ := fun p =>
    greedyMIS (O2Fn p) (distAdj p.1.1.1.2 (st2Fn p).openTime p.1.1.2)
  have hI1 : ComputableInPolyTime I1Fn encIn (encList encUnary) :=
    (greedyMIS_distAdj_polyTime.comp (((hF.prod hot1).prod hδ).prod hO1)).of_enc_eq fun _ => rfl
  have hI2 : ComputableInPolyTime I2Fn encIn (encList encUnary) :=
    (greedyMIS_distAdj_polyTime.comp (((hF.prod hot2).prod hδ).prod hO2)).of_enc_eq fun _ => rfl
  have hmap1 : ComputableInPolyTime
      (fun p : PseudoIn => (I1Fn p).map fun i => p.1.1.1.2.getD i [])
      encIn encRatPointList :=
    ComputableInPolyTime.mapWithInput hI1 (by fun_prop)
  have hmap2 : ComputableInPolyTime
      (fun p : PseudoIn => (I2Fn p).map fun i => p.1.1.1.2.getD i [])
      encIn encRatPointList :=
    ComputableInPolyTime.mapWithInput hI2 (by fun_prop)
  have hV2 : ComputableInPolyTime (fun p : PseudoIn => (O2Fn p).map fun i => (i, true))
      encIn (encList encDisjVert) :=
    ComputableInPolyTime.mapWithInput hO2
      ((ComputableInPolyTime.snd encIn encUnary).prod
        (ComputableInPolyTime.const (encOut := encBool) true))
  have hA : ComputableInPolyTime (fun p : PseudoIn => (I1Fn p).map fun i => (i, false))
      encIn (encList encDisjVert) :=
    ComputableInPolyTime.mapWithInput hI1
      ((ComputableInPolyTime.snd encIn encUnary).prod
        (ComputableInPolyTime.const (encOut := encBool) false))
  have hB : ComputableInPolyTime (fun p : PseudoIn => (I2Fn p).map fun i => (i, true))
      encIn (encList encDisjVert) :=
    ComputableInPolyTime.mapWithInput hI2
      ((ComputableInPolyTime.snd encIn encUnary).prod
        (ComputableInPolyTime.const (encOut := encBool) true))
  have hinterp : ComputableInPolyTime
      (fun p : PseudoIn =>
        (interpolateDisjoint ((O2Fn p).map fun i => (i, true))
          ((I1Fn p).map fun i => (i, false)) ((I2Fn p).map fun i => (i, true))
          (disjointDistAdj p.1.1.1.2 (st1Fn p).openTime (st2Fn p).openTime p.1.1.2) p.2).1)
      encIn (encList encDisjVert) := by
    have hdp := ((hF.prod hot1).prod hot2).prod hδ
    have hk' : ComputableInPolyTime (fun p : PseudoIn => p.2) encIn encUnary := by fun_prop
    have hip := (hdp.prod hV2).prod hk'
    have hpair := interpolateDisjoint_disj_polyTime.comp ((hip.prod hA).prod hB)
    exact ((ComputableInPolyTime.fst (encList encDisjVert) (encList encDisjVert)).comp
      hpair).of_enc_eq fun _ => rfl
  have hmap3 : ComputableInPolyTime
      (fun p : PseudoIn =>
        ((interpolateDisjoint ((O2Fn p).map fun i => (i, true))
          ((I1Fn p).map fun i => (i, false)) ((I2Fn p).map fun i => (i, true))
          (disjointDistAdj p.1.1.1.2 (st1Fn p).openTime (st2Fn p).openTime p.1.1.2) p.2).1).map
          fun u => p.1.1.1.2.getD u.1 [])
      encIn encRatPointList :=
    ComputableInPolyTime.mapWithInput hinterp (by fun_prop)
  have hc1 : ComputableInPolyTime (fun p : PseudoIn => decide ((I1Fn p).length = p.2))
      encIn encBool := by fun_prop
  have hc2 : ComputableInPolyTime (fun p : PseudoIn => decide ((I2Fn p).length = p.2))
      encIn encBool := by fun_prop
  have hite := ComputableInPolyTime.ite (encC := encBool) hc1 hmap1
    (ComputableInPolyTime.ite (encC := encBool) hc2 hmap2 hmap3)
  exact hite.of_enc_eq fun p => by
    congr 1
    unfold pseudoApproxAlgGuarded
    dsimp only [bsFn, st1Fn, st2Fn, O1Fn, O2Fn, I1Fn, I2Fn]
    simp only [decide_eq_true_eq]

end Papers.arxiv_2107_07358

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

public import Papers.arxiv_2107_07358.PolyTimePseudo
public import Papers.arxiv_2107_07358.Correctness
public import Papers.arxiv_2107_07358.IntegralityGap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Euclidean `k`-Means Algorithm and Theorem 1

Completes the deterministic polynomial-time multi-tape Turing machine certificate
(`Turing.MultiTapeTM.ComputableInPolyTime`) for `euclideanKMeansAlg` by certifying Gonzalez
farthest-first `k`-center, Case 2 `(P1)` ball filtering, ascending `q`-sort, greedy disjoint
balls, constant-depth candidate enumeration, and best-candidate selection, then combining with
`euclideanKMeansAlg_approx` and `exists_params_for_eps` to prove **Theorem 1**
(``).

## Main results

* `Papers.arxiv_2107_07358.gonzalezKCenter_polyTime`, `gonzalezRadius_polyTime`: polynomial-time
  Gonzalez `k`-center and radius.
* `Papers.arxiv_2107_07358.greedyDisjointBalls_polyTime`, `case2Candidates_polyTime`:
  polynomial-time Case 2 ball extraction and enumeration.
* `Papers.arxiv_2107_07358.euclideanKMeansAlg_polyTime`: polynomial-time certificate for
  `euclideanKMeansAlg` under canonical binary instance encoding `encRatKMeansInstance`.
* `Papers.arxiv_2107_07358.theorem_euclidean_kmeans_approx`: **Theorem 1**
  (``): for every `ε > 0`, deterministic polynomial-time
  `(ρ* + ε)`-approximation for Euclidean `k`-Means with `ρ* < 6.12903`.
* `Papers.arxiv_2107_07358.nonvacuity_kmeans_instance`,
  `Papers.arxiv_2107_07358.nonvacuity_two_pentagon`: unconditional non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2107_07358

open Turing.MultiTapeTM

/-! ### Gonzalez `k`-Center and Radius in Polynomial Time -/

private theorem headD_ratPoint_mem_or_nil (D : List RatPoint) :
    D.headD [] = [] ∨ D.headD [] ∈ D := by
  cases D with
  | nil => exact Or.inl rfl
  | cons a _ => exact Or.inr List.mem_cons_self

private theorem encRatPoint_headD_le (D : List RatPoint) :
    (encRatPoint (D.headD [])).length ≤ (encRatPointList D).length := by
  cases D with
  | nil => simp
  | cons a t =>
    exact SizedListEncoding.length_elem_le (encA := encRatPoint) (encL := encRatPointList)
      (a :: t) a List.mem_cons_self

/-- `gonzalezStep` is computable in polynomial time. -/
public theorem gonzalezStep_polyTime :
    ComputableInPolyTime (fun p : List RatPoint × List RatPoint => gonzalezStep p.1 p.2)
      (encPair encRatPointList encRatPointList) encRatPointList := by
  let encIn := encPair encRatPointList encRatPointList
  let stepFn : List RatPoint → RatPoint → RatPoint → RatPoint := fun S acc x =>
    if ratSqDistToSet acc S < ratSqDistToSet x S then x else acc
  have hstep : ComputableInPolyTime
      (fun q : (List RatPoint × RatPoint) × RatPoint => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encRatPointList encRatPoint) encRatPoint) encRatPoint := by
    let encQ := encPair (encPair encRatPointList encRatPoint) encRatPoint
    have hd1 : ComputableInPolyTime
        (fun q : (List RatPoint × RatPoint) × RatPoint => ratSqDistToSet q.1.2 q.1.1)
        encQ encRat :=
      (ratSqDistToSet_polyTime.comp
        ((show ComputableInPolyTime (fun q : (List RatPoint × RatPoint) × RatPoint => q.1.2)
            encQ encRatPoint by fun_prop).prod
          (show ComputableInPolyTime (fun q : (List RatPoint × RatPoint) × RatPoint => q.1.1)
            encQ encRatPointList by fun_prop))).of_enc_eq fun _ => rfl
    have hd2 : ComputableInPolyTime
        (fun q : (List RatPoint × RatPoint) × RatPoint => ratSqDistToSet q.2 q.1.1)
        encQ encRat :=
      (ratSqDistToSet_polyTime.comp
        ((show ComputableInPolyTime (fun q : (List RatPoint × RatPoint) × RatPoint => q.2)
            encQ encRatPoint by fun_prop).prod
          (show ComputableInPolyTime (fun q : (List RatPoint × RatPoint) × RatPoint => q.1.1)
            encQ encRatPointList by fun_prop))).of_enc_eq fun _ => rfl
    have hite := ComputableInPolyTime.ite (encC := encBool)
      (ComputableInPolyTime.rat_lt' hd1 hd2)
      (ComputableInPolyTime.snd _ encRatPoint)
      (show ComputableInPolyTime (fun q : (List RatPoint × RatPoint) × RatPoint => q.1.2)
        encQ encRatPoint by fun_prop)
    exact hite.of_enc_eq fun _ => rfl
  have hinv : ∀ (S : List RatPoint) (l : List RatPoint) (init : RatPoint),
      l.foldl (stepFn S) init = init ∨ l.foldl (stepFn S) init ∈ l := by
    intro S l
    induction l with
    | nil => intro init; exact Or.inl rfl
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      rcases ih (stepFn S init a) with heq | ht
      · rw [heq]
        dsimp only [stepFn]
        split_ifs
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a ht)
  have hinit : ComputableInPolyTime (fun p : List RatPoint × List RatPoint => p.1.headD [])
      encIn encRatPoint := by fun_prop
  have hB : PolyBounded (fun p => (encIn p).length) (fun p => (encRatPointList p.1).length) :=
    PolyBounded.self.mono fun p => length_le_encPair_left encRatPointList encRatPointList p
  have hbest := ComputableInPolyTime.foldlWith
    (encIn := encIn) (encA := encRatPoint) (encB := encRatPoint) (encL := encRatPointList)
    (step := stepFn)
    (ComputableInPolyTime.snd encRatPointList encRatPointList)
    (ComputableInPolyTime.fst encRatPointList encRatPointList)
    hinit hstep hB
    (fun p i _ => by
      rcases hinv p.2 (p.1.take i) (p.1.headD []) with heq | hm
      · rw [heq]; exact encRatPoint_headD_le p.1
      · exact SizedListEncoding.length_elem_le (encA := encRatPoint) (encL := encRatPointList)
          p.1 _ (List.mem_of_mem_take hm))
  have happ := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.snd encRatPointList encRatPointList)
    (ComputableInPolyTime.cons' hbest
      (ComputableInPolyTime.const (encOut := encRatPointList) []))
  exact happ.of_enc_eq fun _ => rfl

/-- `gonzalezKCenter` is computable in polynomial time for unary `k`. -/
public theorem gonzalezKCenter_polyTime :
    ComputableInPolyTime (fun p : List RatPoint × ℕ => gonzalezKCenter p.1 p.2)
      (encPair encRatPointList encUnary) encRatPointList := by
  let encIn := encPair encRatPointList encUnary
  have hinv : ∀ (D : List RatPoint) (s : ℕ),
      ((gonzalezStep D)^[s] [D.headD []]).length = s + 1 ∧
      ∀ x ∈ (gonzalezStep D)^[s] [D.headD []], x = D.headD [] ∨ x ∈ D := by
    intro D s
    induction s with
    | zero =>
      simp only [Function.iterate_zero, id_eq, List.length_singleton, zero_add]
      exact ⟨trivial, fun x hx => Or.inl (List.mem_singleton.mp hx)⟩
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hlen, hsub⟩ := ih
      set S := (gonzalezStep D)^[s] [D.headD []]
      obtain ⟨hstep_len, hstep_mem⟩ := gonzalezStep_length_and_mem D S
      refine ⟨by omega, fun x hx => ?_⟩
      rcases hstep_mem x hx with hxS | hxH | hxD
      · exact hsub x hxS
      · exact Or.inl hxH
      · exact Or.inr hxD
  have hpar : ComputableInPolyTime (fun p : List RatPoint × ℕ => p.1) encIn encRatPointList := by
    fun_prop
  have hcount : ComputableInPolyTime (fun p : List RatPoint × ℕ => p.2 - 1) encIn encUnary := by
    fun_prop
  have hinit : ComputableInPolyTime (fun p : List RatPoint × ℕ => [p.1.headD []])
      encIn encRatPointList :=
    ComputableInPolyTime.cons' (by fun_prop)
      (ComputableInPolyTime.const (encOut := encRatPointList) [])
  let sizeFn : List RatPoint × ℕ → ℕ := fun p =>
    (p.2 + 1) * (2 * (encRatPointList p.1).length + 1)
  have hsize_pb : PolyBounded (fun p => (encIn p).length) sizeFn := by
    have hD : PolyBounded (fun p => (encIn p).length) (fun p => (encRatPointList p.1).length) :=
      PolyBounded.self.mono fun p => length_le_encPair_left encRatPointList encUnary p
    have hk : PolyBounded (fun p => (encIn p).length) (fun p => p.2) :=
      (ComputableInPolyTime.snd encRatPointList encUnary).polyBounded
    exact (hk.add (.const 1)).mul (((PolyBounded.const 2).mul hD).add (.const 1))
  have hiter := ComputableInPolyTime.iterateWith
    (encIn := encIn) (step := gonzalezStep)
    hpar hcount hinit gonzalezStep_polyTime hsize_pb
    (fun p s hs => by
      obtain ⟨hlen, hsub⟩ := hinv p.1 s
      have h1 := length_encList_le encRatPoint ((gonzalezStep p.1)^[s] [p.1.headD []])
        (b := (encRatPointList p.1).length) fun x hx => by
          rcases hsub x hx with rfl | hxD
          · exact encRatPoint_headD_le p.1
          · exact SizedListEncoding.length_elem_le (encA := encRatPoint) (encL := encRatPointList)
              p.1 x hxD
      rw [hlen] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (by omega)))
  exact hiter.of_enc_eq fun _ => rfl

/-- `gonzalezRadius` is computable in polynomial time. -/
public theorem gonzalezRadius_polyTime :
    ComputableInPolyTime (fun p : List RatPoint × List RatPoint => gonzalezRadius p.1 p.2)
      (encPair encRatPointList encRatPointList) encRat := by
  let encIn := encPair encRatPointList encRatPointList
  have hmap : ComputableInPolyTime
      (fun p : List RatPoint × List RatPoint => p.1.map fun x => ratSqDistToSet x p.2)
      encIn (encList encRat) :=
    ComputableInPolyTime.mapWith
      (ratSqDistToSet_polyTime.comp
        ((ComputableInPolyTime.snd encRatPointList encRatPoint).prod
          (ComputableInPolyTime.fst encRatPointList encRatPoint)))
      (ComputableInPolyTime.snd encRatPointList encRatPointList)
      (ComputableInPolyTime.fst encRatPointList encRatPointList)
  have h := rat_foldl_max_polyTime.comp
    (hmap.prod (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ)))
  exact h.of_enc_eq fun p => by
    congr 1
    exact gonzalezRadius_eq_foldl_max p.1 p.2

/-! ### Case 2 `(P1)` Ball Filtering, Greedy Disjoint Balls, and Candidate Enumeration -/

/-- Encoding for Case 2 ball triples `(f, m, q)`. -/
public abbrev encBallTriple : (RatPoint × ℕ × ℚ) ↪ List Bool :=
  encPair encRatPoint (encPair encUnary encRat)

/-- `satisfiesP1` is computable in polynomial time. -/
public theorem satisfiesP1_polyTime :
    ComputableInPolyTime (fun p : List RatPoint × (RatPoint × ℕ × ℚ) => satisfiesP1 p.1 p.2)
      (encPair encRatPointList encBallTriple) encBool := by
  let encIn := encPair encRatPointList encBallTriple
  have hnIn : ComputableInPolyTime
      (fun p : List RatPoint × (RatPoint × ℕ × ℚ) =>
        (p.1.filter fun x => decide (ratSqDist x p.2.1 ≤ p.2.2.2)).length)
      encIn encUnary := by
    have hf : ComputableInPolyTime
        (fun p : List RatPoint × (RatPoint × ℕ × ℚ) =>
          p.1.filter fun x => decide (ratSqDist x p.2.1 ≤ p.2.2.2))
        encIn encRatPointList := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      have hd : ComputableInPolyTime
          (fun q : (List RatPoint × (RatPoint × ℕ × ℚ)) × RatPoint => ratSqDist q.2 q.1.2.1)
          (encPair encIn encRatPoint) encRat :=
        (ratSqDist_polyTime.comp
          ((ComputableInPolyTime.snd encIn encRatPoint).prod
            (show ComputableInPolyTime
              (fun q : (List RatPoint × (RatPoint × ℕ × ℚ)) × RatPoint => q.1.2.1)
              (encPair encIn encRatPoint) encRatPoint by fun_prop))).of_enc_eq fun _ => rfl
      exact ComputableInPolyTime.rat_le' hd (by fun_prop)
    exact ((ComputableInPolyTime.length_list encRatPoint).comp hf).of_enc_eq fun _ => rfl
  have hnBig : ComputableInPolyTime
      (fun p : List RatPoint × (RatPoint × ℕ × ℚ) =>
        (p.1.filter fun x => decide (ratSqDist x p.2.1 ≤ 100 * p.2.2.2)).length)
      encIn encUnary := by
    have hf : ComputableInPolyTime
        (fun p : List RatPoint × (RatPoint × ℕ × ℚ) =>
          p.1.filter fun x => decide (ratSqDist x p.2.1 ≤ 100 * p.2.2.2))
        encIn encRatPointList := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      have hd : ComputableInPolyTime
          (fun q : (List RatPoint × (RatPoint × ℕ × ℚ)) × RatPoint => ratSqDist q.2 q.1.2.1)
          (encPair encIn encRatPoint) encRat :=
        (ratSqDist_polyTime.comp
          ((ComputableInPolyTime.snd encIn encRatPoint).prod
            (show ComputableInPolyTime
              (fun q : (List RatPoint × (RatPoint × ℕ × ℚ)) × RatPoint => q.1.2.1)
              (encPair encIn encRatPoint) encRatPoint by fun_prop))).of_enc_eq fun _ => rfl
      exact ComputableInPolyTime.rat_le' hd
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (encOut := encRat) (100 : ℚ))
          (by fun_prop))
    exact ((ComputableInPolyTime.length_list encRatPoint).comp hf).of_enc_eq fun _ => rfl
  have hc1 : ComputableInPolyTime
      (fun p : List RatPoint × (RatPoint × ℕ × ℚ) =>
        decide (24 * p.2.2.1 ≤
          25 * (p.1.filter fun x => decide (ratSqDist x p.2.1 ≤ p.2.2.2)).length))
      encIn encBool := by fun_prop
  have hc2 : ComputableInPolyTime
      (fun p : List RatPoint × (RatPoint × ℕ × ℚ) =>
        decide ((p.1.filter fun x => decide (ratSqDist x p.2.1 ≤ 100 * p.2.2.2)).length ≤
          p.2.2.1))
      encIn encBool := by fun_prop
  exact (bool_and_polyTime hc1 hc2).of_enc_eq fun _ => rfl

private abbrev GreedyBallIn := (List RatPoint × List RatPoint) × (ℚ × ℚ)

private abbrev encGreedyBallIn : GreedyBallIn ↪ List Bool :=
  encPair (encPair encRatPointList encRatPointList) (encPair encRat encRat)

/-- `greedyDisjointBalls` is computable in polynomial time. -/
public theorem greedyDisjointBalls_polyTime :
    ComputableInPolyTime
      (fun p : (List RatPoint × List RatPoint) × (ℚ × ℚ) =>
        greedyDisjointBalls p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encRatPointList encRatPointList) (encPair encRat encRat))
      (encList encBallTriple) := by
  let rawFn : GreedyBallIn → List (RatPoint × ℕ × ℚ) := fun p =>
    p.1.2.flatMap fun f =>
      (List.range p.1.1.length).map fun idx =>
        (f, idx + 1, p.2.1 * p.2.2 / (4000 * ((idx + 1 : ℕ) : ℚ)))
  have hraw : ComputableInPolyTime rawFn encGreedyBallIn (encList encBallTriple) := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    let encQ := encPair encGreedyBallIn encRatPoint
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hm : ComputableInPolyTime (fun w : (GreedyBallIn × RatPoint) × ℕ => w.2 + 1)
        (encPair encQ encUnary) encUnary := by fun_prop
    have hmQ : ComputableInPolyTime (fun w : (GreedyBallIn × RatPoint) × ℕ => ((w.2 + 1 : ℕ) : ℚ))
        (encPair encQ encUnary) encRat :=
      (ComputableInPolyTime.rat_natCast.comp
        (ComputableInPolyTime.unary_to_binary.comp hm)).of_enc_eq fun _ => rfl
    have hq : ComputableInPolyTime
        (fun w : (GreedyBallIn × RatPoint) × ℕ =>
          w.1.1.2.1 * w.1.1.2.2 / (4000 * ((w.2 + 1 : ℕ) : ℚ)))
        (encPair encQ encUnary) encRat :=
      ComputableInPolyTime.rat_div'
        (ComputableInPolyTime.rat_mul' (by fun_prop) (by fun_prop))
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (encOut := encRat) (4000 : ℚ))
          hmQ)
    exact ((show ComputableInPolyTime (fun w : (GreedyBallIn × RatPoint) × ℕ => w.1.2)
      (encPair encQ encUnary) encRatPoint by fun_prop).prod (hm.prod hq)).of_enc_eq fun _ => rfl
  let filtFn : GreedyBallIn → List (RatPoint × ℕ × ℚ) := fun p =>
    (rawFn p).filter (satisfiesP1 p.1.1)
  have hfilt : ComputableInPolyTime filtFn encGreedyBallIn (encList encBallTriple) := by
    refine ComputableInPolyTime.filterWithInput hraw ?_
    exact (satisfiesP1_polyTime.comp
      ((show ComputableInPolyTime (fun q : GreedyBallIn × (RatPoint × ℕ × ℚ) => q.1.1.1)
          (encPair encGreedyBallIn encBallTriple) encRatPointList by fun_prop).prod
        (ComputableInPolyTime.snd encGreedyBallIn encBallTriple))).of_enc_eq fun _ => rfl
  let sortedFn : GreedyBallIn → List (RatPoint × ℕ × ℚ) := fun p =>
    (filtFn p).insertionSort fun a b => a.2.2 ≤ b.2.2
  have hsorted : ComputableInPolyTime sortedFn encGreedyBallIn (encList encBallTriple) :=
    (ComputableInPolyTime.insertionSortWithInput (r := fun _ a b => a.2.2 ≤ b.2.2) hfilt
      (ComputableInPolyTime.rat_le' (by fun_prop) (by fun_prop))).of_enc_eq fun _ => rfl
  let stepFn : List (RatPoint × ℕ × ℚ) → (RatPoint × ℕ × ℚ) → List (RatPoint × ℕ × ℚ) :=
    fun acc c => if acc.any (fun g => decide (ratSqDist c.1 g.1 ≤ 16 * c.2.2)) then acc
      else acc ++ [c]
  have hstep : ComputableInPolyTime
      (fun q : List (RatPoint × ℕ × ℚ) × (RatPoint × ℕ × ℚ) => stepFn q.1 q.2)
      (encPair (encList encBallTriple) encBallTriple) (encList encBallTriple) := by
    let encQ := encPair (encList encBallTriple) encBallTriple
    have hany : ComputableInPolyTime
        (fun q : List (RatPoint × ℕ × ℚ) × (RatPoint × ℕ × ℚ) =>
          q.1.any fun g => decide (ratSqDist q.2.1 g.1 ≤ 16 * q.2.2.2))
        encQ encBool := by
      refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
      have hd : ComputableInPolyTime
          (fun w : (List (RatPoint × ℕ × ℚ) × (RatPoint × ℕ × ℚ)) × (RatPoint × ℕ × ℚ) =>
            ratSqDist w.1.2.1 w.2.1)
          (encPair encQ encBallTriple) encRat :=
        (ratSqDist_polyTime.comp
          ((show ComputableInPolyTime
              (fun w : (List (RatPoint × ℕ × ℚ) × (RatPoint × ℕ × ℚ)) × (RatPoint × ℕ × ℚ) =>
                w.1.2.1)
              (encPair encQ encBallTriple) encRatPoint by fun_prop).prod
            (show ComputableInPolyTime
              (fun w : (List (RatPoint × ℕ × ℚ) × (RatPoint × ℕ × ℚ)) × (RatPoint × ℕ × ℚ) => w.2.1)
              (encPair encQ encBallTriple) encRatPoint by fun_prop))).of_enc_eq fun _ => rfl
      exact ComputableInPolyTime.rat_le' hd
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (encOut := encRat) (16 : ℚ))
          (by fun_prop))
    have happ : ComputableInPolyTime
        (fun q : List (RatPoint × ℕ × ℚ) × (RatPoint × ℕ × ℚ) => q.1 ++ [q.2])
        encQ (encList encBallTriple) :=
      ComputableInPolyTime.listAppend' (by fun_prop)
        (ComputableInPolyTime.cons' (by fun_prop)
          (ComputableInPolyTime.const (encOut := encList encBallTriple) []))
    exact (ComputableInPolyTime.ite (encC := encBool) hany (by fun_prop) happ).of_enc_eq
      fun _ => rfl
  have hinv : ∀ (l acc V : List (RatPoint × ℕ × ℚ)),
      (∀ g ∈ acc, g ∈ V) → (∀ c ∈ l, c ∈ V) →
      (l.foldl stepFn acc).length ≤ acc.length + l.length ∧
        ∀ g ∈ l.foldl stepFn acc, g ∈ V := by
    intro l; induction l with
    | nil => intro acc V ha _; exact ⟨by simp, ha⟩
    | cons c t ih =>
      intro acc V ha hl
      simp only [List.foldl_cons, List.length_cons]
      have hst : (stepFn acc c).length ≤ acc.length + 1 ∧ ∀ g ∈ stepFn acc c, g ∈ V := by
        dsimp only [stepFn]
        split_ifs
        · exact ⟨Nat.le_succ _, ha⟩
        · refine ⟨by simp, fun g hg => ?_⟩
          rcases List.mem_append.mp hg with hg' | hgc
          · exact ha g hg'
          · rw [List.mem_singleton.mp hgc]; exact hl c List.mem_cons_self
      obtain ⟨h1, h2⟩ := ih (stepFn acc c) V hst.2 (fun x hx => hl x (List.mem_cons_of_mem c hx))
      exact ⟨by omega, h2⟩
  have hfold := ComputableInPolyTime.foldl'
    (encIn := encGreedyBallIn) (encA := encBallTriple) (encB := encList encBallTriple)
    (encL := encList encBallTriple)
    (step := stepFn)
    hsorted (ComputableInPolyTime.const (encOut := encList encBallTriple) []) hstep
    (B := fun p =>
      (encList encBallTriple (sortedFn p)).length *
        (2 * (encList encBallTriple (sortedFn p)).length + 1))
    (hsorted.polyBounded_length.mul
      (((PolyBounded.const 2).mul hsorted.polyBounded_length).add (.const 1)))
    (fun p i _ => by
      obtain ⟨hlen, hsub⟩ := hinv ((sortedFn p).take i) [] (sortedFn p) (fun _ h => nomatch h)
        (fun c hc => List.mem_of_mem_take hc)
      have h1 := length_encList_le encBallTriple (((sortedFn p).take i).foldl stepFn [])
        (b := (encList encBallTriple (sortedFn p)).length) fun g hg =>
          SizedListEncoding.length_elem_le (encA := encBallTriple) (encL := encList encBallTriple)
            (sortedFn p) g (hsub g hg)
      have h2 : (((sortedFn p).take i).foldl stepFn []).length ≤
          (encList encBallTriple (sortedFn p)).length := by
        have htl : ((sortedFn p).take i).length ≤ (sortedFn p).length := by simp
        have hls := SizedListEncoding.length_le (encA := encBallTriple)
          (encL := encList encBallTriple) (sortedFn p)
        simp only [List.length_nil, zero_add] at hlen
        omega
      exact h1.trans (Nat.mul_le_mul_right _ h2))
  exact hfold.of_enc_eq fun _ => rfl

/-- Input tuple type for `case2ForGuess_polyTime`. -/
public abbrev Case2GuessIn := ((List RatPoint × List RatPoint) × ℕ) × (ℚ × ℚ)

/-- Encoding for `Case2GuessIn`. -/
public abbrev encCase2GuessIn : Case2GuessIn ↪ List Bool :=
  encPair (encPair (encPair encRatPointList encRatPointList) encUnary) (encPair encRat encRat)

/-- For fixed constants `L, Kconst : ℕ`, `case2ForGuess` is computable in polynomial time. -/
public theorem case2ForGuess_polyTime (L Kconst : ℕ) :
    ComputableInPolyTime
      (fun p : Case2GuessIn => case2ForGuess p.1.1.1 p.1.1.2 p.1.2 L Kconst p.2.1 p.2.2)
      encCase2GuessIn (encList encRatPointList) := by
  let GFn : Case2GuessIn → List (RatPoint × ℕ × ℚ) := fun p =>
    greedyDisjointBalls p.1.1.1 p.1.1.2 p.2.1 p.2.2
  have hG : ComputableInPolyTime GFn encCase2GuessIn (encList encBallTriple) := by
    have harg : ComputableInPolyTime (fun p : Case2GuessIn => (p.1.1, p.2))
        encCase2GuessIn encGreedyBallIn := by fun_prop
    exact (greedyDisjointBalls_polyTime.comp harg).of_enc_eq fun _ => rfl
  let musFn : Case2GuessIn → List RatPoint := fun p =>
    (GFn p).map fun g =>
      ratCentroid (p.1.1.1.filter fun x => decide (ratSqDist x g.1 ≤ g.2.2)) p.1.2
  have hmus : ComputableInPolyTime musFn encCase2GuessIn encRatPointList := by
    refine ComputableInPolyTime.mapWithInput hG ?_
    let encQ := encPair encCase2GuessIn encBallTriple
    have hf : ComputableInPolyTime
        (fun q : Case2GuessIn × (RatPoint × ℕ × ℚ) =>
          q.1.1.1.1.filter fun x => decide (ratSqDist x q.2.1 ≤ q.2.2.2))
        encQ encRatPointList := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      have hd : ComputableInPolyTime
          (fun w : (Case2GuessIn × (RatPoint × ℕ × ℚ)) × RatPoint => ratSqDist w.2 w.1.2.1)
          (encPair encQ encRatPoint) encRat :=
        (ratSqDist_polyTime.comp
          ((ComputableInPolyTime.snd encQ encRatPoint).prod
            (show ComputableInPolyTime
              (fun w : (Case2GuessIn × (RatPoint × ℕ × ℚ)) × RatPoint => w.1.2.1)
              (encPair encQ encRatPoint) encRatPoint by fun_prop))).of_enc_eq fun _ => rfl
      exact ComputableInPolyTime.rat_le' hd (by fun_prop)
    exact (ratCentroid_polyTime.comp
      (hf.prod (show ComputableInPolyTime (fun q : Case2GuessIn × (RatPoint × ℕ × ℚ) => q.1.1.2)
        encQ encUnary by fun_prop))).of_enc_eq fun _ => rfl
  let idxGFn : Case2GuessIn → List ℕ := fun p => List.range (GFn p).length
  have hidxG : ComputableInPolyTime idxGFn encCase2GuessIn (encList encUnary) := by
    have hlen := (ComputableInPolyTime.length_list encBallTriple).comp hG
    exact (ComputableInPolyTime.range.comp hlen).of_enc_eq fun _ => rfl
  have hhLists : ComputableInPolyTime (fun p : Case2GuessIn => tuplesUpTo L p.1.1.2)
      encCase2GuessIn (encList encRatPointList) :=
    ((tuplesUpTo_polyTime encRatPoint L).comp (by fun_prop)).of_enc_eq fun _ => rfl
  have hbadLists : ComputableInPolyTime (fun p : Case2GuessIn => tuplesUpTo Kconst (idxGFn p))
      encCase2GuessIn (encList (encList encUnary)) :=
    ((tuplesUpTo_polyTime encUnary Kconst).comp hidxG).of_enc_eq fun _ => rfl
  have hfm : ComputableInPolyTime
      (fun p : Case2GuessIn =>
        (tuplesUpTo L p.1.1.2).flatMap fun H =>
          (tuplesUpTo Kconst (idxGFn p)).map fun bad =>
            H ++ ((idxGFn p).filter fun idx => !(bad.any fun b => decide (b = idx))).map
              fun idx => (musFn p).getD idx [])
      encCase2GuessIn (encList encRatPointList) := by
    refine ComputableInPolyTime.flatMapWithInput hhLists ?_
    let encQ := encPair encCase2GuessIn encRatPointList
    have hbad' : ComputableInPolyTime
        (fun q : Case2GuessIn × List RatPoint => tuplesUpTo Kconst (idxGFn q.1))
        encQ (encList (encList encUnary)) :=
      (hbadLists.comp (ComputableInPolyTime.fst encCase2GuessIn encRatPointList)).of_enc_eq
        fun _ => rfl
    refine ComputableInPolyTime.mapWithInput hbad' ?_
    let encW := encPair encQ (encList encUnary)
    have hidxW : ComputableInPolyTime
        (fun w : (Case2GuessIn × List RatPoint) × List ℕ => idxGFn w.1.1)
        encW (encList encUnary) :=
      (hidxG.comp (by fun_prop)).of_enc_eq fun _ => rfl
    have hmusW : ComputableInPolyTime
        (fun w : (Case2GuessIn × List RatPoint) × List ℕ => musFn w.1.1)
        encW encRatPointList :=
      (hmus.comp (by fun_prop)).of_enc_eq fun _ => rfl
    have hkeptIdx : ComputableInPolyTime
        (fun w : (Case2GuessIn × List RatPoint) × List ℕ =>
          (idxGFn w.1.1).filter fun idx => !(w.2.any fun b => decide (b = idx)))
        encW (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput hidxW ?_
      have hany : ComputableInPolyTime
          (fun z : ((Case2GuessIn × List RatPoint) × List ℕ) × ℕ =>
            z.1.2.any fun b => decide (b = z.2))
          (encPair encW encUnary) encBool := by
        refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
        fun_prop
      exact (ComputableInPolyTime.bool_not.comp hany).of_enc_eq fun _ => rfl
    have hkept : ComputableInPolyTime
        (fun w : (Case2GuessIn × List RatPoint) × List ℕ =>
          ((idxGFn w.1.1).filter fun idx => !(w.2.any fun b => decide (b = idx))).map
            fun idx => (musFn w.1.1).getD idx [])
        encW encRatPointList := by
      refine ComputableInPolyTime.mapWithInput hkeptIdx ?_
      have hm' : ComputableInPolyTime
          (fun z : ((Case2GuessIn × List RatPoint) × List ℕ) × ℕ => musFn z.1.1.1)
          (encPair encW encUnary) encRatPointList :=
        (hmusW.comp (ComputableInPolyTime.fst encW encUnary)).of_enc_eq fun _ => rfl
      fun_prop
    exact ComputableInPolyTime.listAppend' (by fun_prop) hkept
  exact hfm.of_enc_eq fun _ => rfl

/-- Input tuple type for `case2Candidates_polyTime`. -/
public abbrev Case2CandIn := (((List RatPoint × List RatPoint) × ℕ) × ℚ) × List RatPoint

/-- Encoding for `Case2CandIn`. -/
public abbrev encCase2CandIn : Case2CandIn ↪ List Bool :=
  encPair (encPair (encPair (encPair encRatPointList encRatPointList) encUnary) encRat)
    encRatPointList

/-- For fixed constants `L, Kconst : ℕ`, `case2Candidates` is computable in polynomial time. -/
public theorem case2Candidates_polyTime (L Kconst : ℕ) :
    ComputableInPolyTime
      (fun p : Case2CandIn => case2Candidates p.1.1.1.1 p.1.1.1.2 p.1.1.2 L Kconst p.1.2 p.2)
      encCase2CandIn (encList encRatPointList) := by
  have hR2 : ComputableInPolyTime (fun p : Case2CandIn => gonzalezRadius p.1.1.1.1 p.2)
      encCase2CandIn encRat :=
    (gonzalezRadius_polyTime.comp
      ((show ComputableInPolyTime (fun p : Case2CandIn => p.1.1.1.1)
          encCase2CandIn encRatPointList by fun_prop).prod
        (ComputableInPolyTime.snd _ encRatPointList))).of_enc_eq fun _ => rfl
  have hnGrid : ComputableInPolyTime
      (fun p : Case2CandIn => List.range (Nat.log 2 (2 * p.1.1.1.1.length) + 2))
      encCase2CandIn (encList encUnary) := by
    have h2n : ComputableInPolyTime (fun p : Case2CandIn => 2 * p.1.1.1.1.length)
        encCase2CandIn encUnary := by fun_prop
    have hlog : ComputableInPolyTime (fun p : Case2CandIn => Nat.log 2 (2 * p.1.1.1.1.length))
        encCase2CandIn encUnary :=
      (ComputableInPolyTime.unary_log_two.comp h2n).of_enc_eq fun _ => rfl
    fun_prop
  have hfm : ComputableInPolyTime
      (fun p : Case2CandIn =>
        (List.range (Nat.log 2 (2 * p.1.1.1.1.length) + 2)).flatMap fun r =>
          case2ForGuess p.1.1.1.1 p.1.1.1.2 p.1.1.2 L Kconst
            ((gonzalezRadius p.1.1.1.1 p.2 / 2) * (2 : ℚ) ^ r) p.1.2)
      encCase2CandIn (encList encRatPointList) := by
    refine ComputableInPolyTime.flatMapWithInput hnGrid ?_
    let encQ := encPair encCase2CandIn encUnary
    have hR2' : ComputableInPolyTime
        (fun q : Case2CandIn × ℕ => gonzalezRadius q.1.1.1.1.1 q.1.2) encQ encRat :=
      (hR2.comp (ComputableInPolyTime.fst encCase2CandIn encUnary)).of_enc_eq fun _ => rfl
    have htilde : ComputableInPolyTime
        (fun q : Case2CandIn × ℕ => (gonzalezRadius q.1.1.1.1.1 q.1.2 / 2) * (2 : ℚ) ^ q.2)
        encQ encRat :=
      ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.rat_div' hR2' (ComputableInPolyTime.const (encOut := encRat) (2 : ℚ)))
        (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (encOut := encRat) (2 : ℚ))
          (ComputableInPolyTime.snd encCase2CandIn encUnary))
    have harg : ComputableInPolyTime
        (fun q : Case2CandIn × ℕ =>
          (q.1.1.1, ((gonzalezRadius q.1.1.1.1.1 q.1.2 / 2) * (2 : ℚ) ^ q.2, q.1.1.2)))
        encQ encCase2GuessIn :=
      (show ComputableInPolyTime (fun q : Case2CandIn × ℕ => q.1.1.1) encQ
          (encPair (encPair encRatPointList encRatPointList) encUnary) by fun_prop).prod
        (htilde.prod (show ComputableInPolyTime (fun q : Case2CandIn × ℕ => q.1.1.2)
          encQ encRat by fun_prop))
    exact ((case2ForGuess_polyTime L Kconst).comp harg).of_enc_eq fun _ => rfl
  exact hfm.of_enc_eq fun _ => rfl

/-- `pickBestCenters` is computable in polynomial time. -/
public theorem pickBestCenters_polyTime :
    ComputableInPolyTime
      (fun p : (List RatPoint × List (List RatPoint)) × List RatPoint =>
        pickBestCenters p.1.1 p.1.2 p.2)
      (encPair (encPair encRatPointList (encList encRatPointList)) encRatPointList)
      encRatPointList := by
  let encIn := encPair (encPair encRatPointList (encList encRatPointList)) encRatPointList
  let stepFn : List RatPoint → List RatPoint → List RatPoint → List RatPoint := fun D best S =>
    if ratKMeansCost D S < ratKMeansCost D best then S else best
  have hstep : ComputableInPolyTime
      (fun q : (List RatPoint × List RatPoint) × List RatPoint => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encRatPointList encRatPointList) encRatPointList) encRatPointList := by
    let encQ := encPair (encPair encRatPointList encRatPointList) encRatPointList
    have hc1 : ComputableInPolyTime
        (fun q : (List RatPoint × List RatPoint) × List RatPoint => ratKMeansCost q.1.1 q.2)
        encQ encRat :=
      (ratKMeansCost_polyTime.comp
        ((show ComputableInPolyTime
            (fun q : (List RatPoint × List RatPoint) × List RatPoint => q.1.1)
            encQ encRatPointList by fun_prop).prod
          (ComputableInPolyTime.snd _ encRatPointList))).of_enc_eq fun _ => rfl
    have hc2 : ComputableInPolyTime
        (fun q : (List RatPoint × List RatPoint) × List RatPoint => ratKMeansCost q.1.1 q.1.2)
        encQ encRat :=
      (ratKMeansCost_polyTime.comp
        (ComputableInPolyTime.fst _ encRatPointList)).of_enc_eq fun _ => rfl
    have hite := ComputableInPolyTime.ite (encC := encBool)
      (ComputableInPolyTime.rat_lt' hc1 hc2)
      (ComputableInPolyTime.snd _ encRatPointList)
      (show ComputableInPolyTime
        (fun q : (List RatPoint × List RatPoint) × List RatPoint => q.1.2)
        encQ encRatPointList by fun_prop)
    exact hite.of_enc_eq fun _ => rfl
  have hB : PolyBounded (fun p => (encIn p).length)
      (fun p => (encRatPointList p.2).length + (encList encRatPointList p.1.2).length) := by
    have h1 : PolyBounded (fun p => (encIn p).length) (fun p => (encRatPointList p.2).length) :=
      PolyBounded.self.mono fun p => length_le_encPair_right _ _ p
    have h2 : PolyBounded (fun p => (encIn p).length)
        (fun p => (encList encRatPointList p.1.2).length) :=
      (show ComputableInPolyTime
        (fun p : (List RatPoint × List (List RatPoint)) × List RatPoint => p.1.2)
        encIn (encList encRatPointList) by fun_prop).polyBounded_length
    exact h1.add h2
  have hfold := ComputableInPolyTime.foldlWith
    (encIn := encIn) (encA := encRatPointList) (encB := encRatPointList)
    (encL := encList encRatPointList)
    (step := stepFn)
    (show ComputableInPolyTime
      (fun p : (List RatPoint × List (List RatPoint)) × List RatPoint => p.1.1)
      encIn encRatPointList by fun_prop)
    (show ComputableInPolyTime
      (fun p : (List RatPoint × List (List RatPoint)) × List RatPoint => p.1.2)
      encIn (encList encRatPointList) by fun_prop)
    (ComputableInPolyTime.snd _ encRatPointList)
    hstep hB
    (fun p i _ => by
      have hm := (pickBestCenters_spec p.1.1 (p.1.2.take i) p.2).1
      rcases hm with heq | hmem
      · change (encRatPointList (pickBestCenters p.1.1 (p.1.2.take i) p.2)).length ≤ _
        rw [heq]; omega
      · have hle := SizedListEncoding.length_elem_le (encA := encRatPointList)
          (encL := encList encRatPointList) p.1.2 _ (List.mem_of_mem_take hmem)
        exact hle.trans (Nat.le_add_left _ _))
  exact hfold.of_enc_eq fun _ => rfl

/-! ### Master Polynomial-Time Certificate and Theorem 1 (``) -/

/-- For every fixed parameter tuple `(m, L, Kconst, eps1, δ₀)`, the deterministic algorithm
`euclideanKMeansAlg m L Kconst eps1 δ₀` is computable in polynomial time on a multi-tape Turing
machine under canonical binary encoding `encRatKMeansInstance → encRatPointList`. -/
public theorem euclideanKMeansAlg_polyTime (m L Kconst : ℕ) (eps1 δ₀ : ℚ) :
    ComputableInPolyTime (euclideanKMeansAlg m L Kconst eps1 δ₀)
      encRatKMeansInstance encRatPointList := by
  have hD : ComputableInPolyTime (fun inst : RatKMeansInstance => inst.demands)
      encRatKMeansInstance encRatPointList := ratKMeans_demands_polyTime
  have hkBin : ComputableInPolyTime (fun inst : RatKMeansInstance => inst.k)
      encRatKMeansInstance encNat := ratKMeans_k_polyTime
  let effDimFn : RatKMeansInstance → ℕ := fun inst => (inst.demands.headD []).length
  let effKFn : RatKMeansInstance → ℕ := fun inst => min inst.k inst.demands.length
  let UFn : RatKMeansInstance → List RatPoint := fun inst => dedupRatPoints inst.demands
  let FFn : RatKMeansInstance → List RatPoint := fun inst =>
    dkkrCandidates m inst.demands (effDimFn inst)
  let cand1Fn : RatKMeansInstance → List RatPoint := fun inst =>
    pseudoApproxAlgGuarded inst.demands (FFn inst) δ₀ eps1 (effKFn inst - 1)
  let gonzFn : RatKMeansInstance → List RatPoint := fun inst =>
    gonzalezKCenter inst.demands (effKFn inst)
  let cands2Fn : RatKMeansInstance → List (List RatPoint) := fun inst =>
    case2Candidates inst.demands (FFn inst) (effDimFn inst) L Kconst eps1 (gonzFn inst)
  let allCandsFn : RatKMeansInstance → List (List RatPoint) := fun inst =>
    (gonzFn inst :: cand1Fn inst :: cands2Fn inst).filter
      fun S => !S.isEmpty && decide (S.length ≤ effKFn inst)
  have heffDim : ComputableInPolyTime effDimFn encRatKMeansInstance encUnary := by
    have hhd : ComputableInPolyTime (fun inst : RatKMeansInstance => inst.demands.headD [])
        encRatKMeansInstance encRatPoint :=
      ((ComputableInPolyTime.headD (encA := encRatPoint) (encL := encRatPointList) []).comp
        hD).of_enc_eq fun _ => rfl
    exact ((ComputableInPolyTime.length_list encRat).comp hhd).of_enc_eq fun _ => rfl
  have heffK : ComputableInPolyTime effKFn encRatKMeansInstance encUnary := by
    have hDlen : ComputableInPolyTime (fun inst : RatKMeansInstance => inst.demands.length)
        encRatKMeansInstance encUnary :=
      ((ComputableInPolyTime.length_list encRatPoint).comp hD).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.binary_min_unary' hDlen hkBin).of_enc_eq fun inst => by
      congr 1; exact min_comm inst.k inst.demands.length
  have hU : ComputableInPolyTime UFn encRatKMeansInstance encRatPointList :=
    (dedupRatPoints_polyTime.comp hD).of_enc_eq fun _ => rfl
  have hcent1 : ComputableInPolyTime
      (fun inst : RatKMeansInstance => [ratCentroid inst.demands (effDimFn inst)])
      encRatKMeansInstance encRatPointList :=
    ComputableInPolyTime.cons'
      ((ratCentroid_polyTime.comp (hD.prod heffDim)).of_enc_eq fun _ => rfl)
      (ComputableInPolyTime.const (encOut := encRatPointList) [])
  have hF : ComputableInPolyTime FFn encRatKMeansInstance encRatPointList :=
    ((dkkrCandidates_polyTime m).comp (hD.prod heffDim)).of_enc_eq fun _ => rfl
  have hcand1 : ComputableInPolyTime cand1Fn encRatKMeansInstance encRatPointList := by
    have hk' : ComputableInPolyTime (fun inst : RatKMeansInstance => effKFn inst - 1)
        encRatKMeansInstance encUnary := by fun_prop
    have harg := (((hD.prod hF).prod (ComputableInPolyTime.const (encOut := encRat) δ₀)).prod
      (ComputableInPolyTime.const (encOut := encRat) eps1)).prod hk'
    exact (pseudoApproxAlgGuarded_polyTime.comp harg).of_enc_eq fun _ => rfl
  have hgonz : ComputableInPolyTime gonzFn encRatKMeansInstance encRatPointList :=
    (gonzalezKCenter_polyTime.comp (hD.prod heffK)).of_enc_eq fun _ => rfl
  have hcands2 : ComputableInPolyTime cands2Fn encRatKMeansInstance (encList encRatPointList) := by
    have harg := (((hD.prod hF).prod heffDim).prod
      (ComputableInPolyTime.const (encOut := encRat) eps1)).prod hgonz
    exact ((case2Candidates_polyTime L Kconst).comp harg).of_enc_eq fun _ => rfl
  have hallCands : ComputableInPolyTime allCandsFn encRatKMeansInstance
      (encList encRatPointList) := by
    have hlist : ComputableInPolyTime
        (fun inst : RatKMeansInstance => gonzFn inst :: cand1Fn inst :: cands2Fn inst)
        encRatKMeansInstance (encList encRatPointList) :=
      ComputableInPolyTime.cons' hgonz (ComputableInPolyTime.cons' hcand1 hcands2)
    refine ComputableInPolyTime.filterWithInput hlist ?_
    have hk' : ComputableInPolyTime (fun q : RatKMeansInstance × List RatPoint => effKFn q.1)
        (encPair encRatKMeansInstance encRatPointList) encUnary :=
      (heffK.comp (ComputableInPolyTime.fst encRatKMeansInstance encRatPointList)).of_enc_eq
        fun _ => rfl
    exact bool_and_polyTime (by fun_prop) (by fun_prop)
  have hbest : ComputableInPolyTime
      (fun inst : RatKMeansInstance => pickBestCenters inst.demands (allCandsFn inst) (gonzFn inst))
      encRatKMeansInstance encRatPointList :=
    (pickBestCenters_polyTime.comp ((hD.prod hallCands).prod hgonz)).of_enc_eq fun _ => rfl
  have hbr4 := ComputableInPolyTime.ite (encC := encBool)
    (show ComputableInPolyTime (fun inst : RatKMeansInstance => decide (effKFn inst = 1))
      encRatKMeansInstance encBool by fun_prop)
    hcent1 hbest
  have hbr3 := ComputableInPolyTime.ite (encC := encBool)
    (show ComputableInPolyTime
      (fun inst : RatKMeansInstance => decide ((UFn inst).length ≤ effKFn inst))
      encRatKMeansInstance encBool by fun_prop)
    hU hbr4
  have hbr2 := ComputableInPolyTime.ite (encC := encBool)
    (show ComputableInPolyTime (fun inst : RatKMeansInstance => decide (effKFn inst = 0))
      encRatKMeansInstance encBool by fun_prop)
    (ComputableInPolyTime.const (encOut := encRatPointList) []) hbr3
  have hbr1 := ComputableInPolyTime.ite (encC := encBool)
    (show ComputableInPolyTime (fun inst : RatKMeansInstance => inst.demands.isEmpty)
      encRatKMeansInstance encBool by fun_prop)
    (ComputableInPolyTime.const (encOut := encRatPointList) []) hbr2
  exact hbr1.of_enc_eq fun inst => by
    congr 1
    rw [euclideanKMeansAlg_eq]
    dsimp only [effDimFn, effKFn, UFn, FFn, cand1Fn, gonzFn, cands2Fn, allCandsFn]
    simp only [decide_eq_true_eq]
    cases hemp : inst.demands.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hDne : inst.demands ≠ [] := List.isEmpty_eq_false_iff.mp hemp
      have hDF : ∀ x ∈ inst.demands,
          x ∈ dkkrCandidates m inst.demands (inst.demands.headD []).length :=
        fun x hx => mem_dkkrCandidates_of_mem hx
      rw [pseudoApproxAlgGuarded_eq hDne hDF]
    · simp only [↓reduceIte]

/-- **Theorem 1** (`` of Grandoni, Ostrovsky, Rabani, Schulman, and Venkat,
`arXiv:2107.07358`): For every `ε > 0`, there is a deterministic polynomial-time algorithm
(certified as a multi-tape Turing machine under canonical binary encoding
`encRatKMeansInstance → encRatPointList`) returning a valid `≤ k`-center solution for Euclidean
`k`-Means whose cost is at most `(ρ* + ε) * OPT`, where `ρ* = (1 + √δ*)² < 6.12903`. -/
public theorem theorem_euclidean_kmeans_approx (ε : ℝ) (hε : 0 < ε) :
    ∃ alg : RatKMeansInstance → List RatPoint,
      Turing.MultiTapeTM.ComputableInPolyTime alg encRatKMeansInstance encRatPointList ∧
      (∀ inst : RatKMeansInstance, inst.WellFormed →
        let S := alg inst
        S ≠ [] ∧
        S.length ≤ inst.k ∧
        (∀ s ∈ S, s.length = inst.dim) ∧
        (ratKMeansCost inst.demands S : ℝ) ≤
          (rhoStar + ε) * optKMeansCost
            (Finset.univ : Finset (Fin inst.demands.length))
            (fun j => toEuclidean inst.dim inst.demands[j]) inst.k) ∧
      rhoStar < 6.12903 := by
  obtain ⟨m, L, Kconst, eps1, δ₀, hm, heps1, hm_eps, hL, hKconst, hδ_lo, hδ_hi, hfac⟩ :=
    exists_params_for_eps hε
  refine ⟨euclideanKMeansAlg m L Kconst eps1 δ₀,
    euclideanKMeansAlg_polyTime m L Kconst eps1 δ₀, ?_, rhoStar_lt⟩
  intro inst hwf
  obtain ⟨hS_ne, hS_len, hS_dim, hS_cost⟩ :=
    euclideanKMeansAlg_approx hm heps1 hm_eps hL hKconst hδ_lo hδ_hi inst hwf
  have hOPT_nn : 0 ≤ optKMeansCost (Finset.univ : Finset (Fin inst.demands.length))
      (fun j => toEuclidean inst.dim inst.demands[j]) inst.k :=
    optKMeansCost_nonneg Finset.univ _ hwf.2.2.1
  exact ⟨hS_ne, hS_len, hS_dim,
    hS_cost.trans (mul_le_mul_of_nonneg_right hfac hOPT_nn)⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-vacuity witness for `RatKMeansInstance.WellFormed` and `theorem_euclidean_kmeans_approx`:
a concrete 2-dimensional 4-point square instance with `k = 2` (non-collinear, strictly positive
optimum, `2 ≤ k < |dedup D|`). -/
public theorem nonvacuity_kmeans_instance :
    ∃ inst : RatKMeansInstance,
      inst.WellFormed ∧ inst.dim = 2 ∧ inst.k = 2 ∧ inst.demands.length = 4 ∧
      (dedupRatPoints inst.demands).length = 4 := by
  refine ⟨⟨2, [[0, 0], [1, 0], [0, 1], [1, 1]], 2⟩, ?_, rfl, rfl, rfl, by decide⟩
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

/-- Non-vacuity witness for **Theorem 2** (``): on the concrete 10-point two-pentagon
instance `twoPentagonDemands` in `ℝ²` with `k = 5` and candidate set `F = twoPentagonMidpoints`,
all hypotheses of `theorem_integrality_gap_lb` hold unconditionally with fractional optimum `≤ 5/2`,
integral optimum `≥ (16 + √5) / 6`, and integrality gap `≥ (16 + √5) / 15 > 1.2157`. -/
public theorem nonvacuity_two_pentagon :
    ∃ F : Finset Plane,
      twoPentagonMidpoints ⊆ F ∧
      optKMeansLP F twoPentagonDemands (fun j i => sqDist j i) 5 ≤ 5 / 2 ∧
      (16 + Real.sqrt 5) / 6 ≤ optKMeansCostOn twoPentagonDemands id F 5 ∧
      ((16 + Real.sqrt 5) / 15) * optKMeansLP F twoPentagonDemands (fun j i => sqDist j i) 5 ≤
        optKMeansCostOn twoPentagonDemands id F 5 ∧
      (1.2157 : ℝ) < (16 + Real.sqrt 5) / 15 :=
  ⟨twoPentagonMidpoints, Finset.Subset.rfl, theorem_integrality_gap_lb Finset.Subset.rfl⟩

end Papers.arxiv_2107_07358

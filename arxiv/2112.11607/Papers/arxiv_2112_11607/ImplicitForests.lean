module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.ComplexityClasses
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import Mathlib.Logic.Relation

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Vector

/-!
# Section 4: Implicit Linear Forests and Connected Leaf Problems

This module formalizes **Definition 11** and **Theorem 12 (`thm:leaf-in-bif`)** of David Eppstein,
*The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`):

* `ImplicitGraphFamily`: a parameterized family of implicit graphs specified by a polynomial-time
  neighbor function `N(G, v) : Option (List (List Bool))` returning distinct equal-length neighbors
  (or `none` on invalid vertices).
* `ImplicitGraphFamily.IsUndirected` and `ImplicitGraphFamily.IsBivalent`: symmetric loopless
  adjacency and maximum degree `≤ 2`.
* `connectedLeafProblem`: given `(G, v)` where `v` has degree `1` in `G`, outputs the unique other
  leaf vertex in the connected component of `v`.
* **Theorem 12 (`thm_leaf_in_bif`)**: Every connected leaf problem belongs to `IB_canon`.
-/

public section

namespace Papers.arxiv_2112_11607

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Definition 11: Parameterized families of implicit graphs -/

/-- **Definition 11**: A *parameterized family of implicit graphs* is defined by a polynomial-time
function `neighbors G v` taking bitstrings `G` (identifying a graph) and `v` (naming a vertex) and
returning either `none` (failure / invalid vertex) or `some nbrs`, a duplicate-free list of
bitstrings of length `v.length` naming the neighbors of `v` in `G`. -/
structure ImplicitGraphFamily where
  /-- Neighbor oracle `N(G, v)`. -/
  neighbors : List Bool → List Bool → Option (List (List Bool))
  /-- `N` is computable in polynomial time. -/
  computable : ComputableInPolyTime (fun p : List Bool × List Bool => neighbors p.1 p.2)
    (encPair encBits encBits) (encOption (encList encBits))
  /-- Every valid neighbor list consists of distinct bitstrings of length `v.length`. -/
  valid : ∀ G v nbrs, neighbors G v = some nbrs →
    nbrs.Nodup ∧ ∀ w ∈ nbrs, w.length = v.length

/-- Adjacency in the implicit graph specified by `F` and `G`. -/
@[expose] def ImplicitGraphFamily.Adj (F : ImplicitGraphFamily) (G v w : List Bool) : Prop :=
  ∃ nbrs, F.neighbors G v = some nbrs ∧ w ∈ nbrs

/-- An implicit graph family is *undirected* if adjacency is loopless and symmetric. -/
@[expose] def ImplicitGraphFamily.IsUndirected (F : ImplicitGraphFamily) : Prop :=
  ∀ G v w, F.Adj G v w → w ≠ v ∧ F.Adj G w v

/-- An implicit graph family is *bivalent* if every vertex has at most two neighbors. -/
@[expose] def ImplicitGraphFamily.IsBivalent (F : ImplicitGraphFamily) : Prop :=
  ∀ G v nbrs, F.neighbors G v = some nbrs → nbrs.length ≤ 2

/-- A vertex `v` is a *leaf* (degree `1`) in `(F, G)` if `F.neighbors G v` has length `1`. -/
@[expose] def ImplicitGraphFamily.IsLeaf (F : ImplicitGraphFamily) (G v : List Bool) : Prop :=
  ∃ w, F.neighbors G v = some [w]

/-- Reachability (same connected component) in the implicit graph `(F, G)`. -/
@[expose] def ImplicitGraphFamily.Reachable (F : ImplicitGraphFamily) (G : List Bool) :
    List Bool → List Bool → Prop :=
  Relation.ReflTransGen (F.Adj G)

/-! ### Non-vacuity witness for Definition 11 -/

/-- Concrete undirected bivalent implicit graph family where every non-empty bitstring `v` is
adjacent to the bitstring obtained by flipping its first bit (a matching of `K_2` components). -/
@[expose] def flipHeadGraphFamily : ImplicitGraphFamily where
  neighbors _ v :=
    match v with
    | [] => none
    | b :: bs => some [(!b) :: bs]
  computable := by
    have hv := ComputableInPolyTime.snd encBits encBits
    have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp hv
    have hne : ComputableInPolyTime (fun p : List Bool × List Bool => decide (0 < p.2.length))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.const (encOut := encUnary) 0).prod hlen)
    have hhead : ComputableInPolyTime (fun p : List Bool × List Bool => !(p.2.getD 0 false))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bitsGetDWithInput hv
          (ComputableInPolyTime.const (encOut := encUnary) 0) false)
    have htail : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.drop 1)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsDropWithInput hv
        (ComputableInPolyTime.const (encOut := encUnary) 1)
    have hsingle : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
      ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits) fun _ => rfl
    have hflip : ComputableInPolyTime
        (fun p : List Bool × List Bool => [!(p.2.getD 0 false)] ++ p.2.drop 1)
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsAppend (hsingle.comp hhead) htail
    have hsing : ComputableInPolyTime
        (fun p : List Bool × List Bool => [[!(p.2.getD 0 false)] ++ p.2.drop 1])
        (encPair encBits encBits) (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp
        (hflip.prod (ComputableInPolyTime.const (encOut := encList encBits) []))
    have hsome : ComputableInPolyTime
        (fun p : List Bool × List Bool => some [[!(p.2.getD 0 false)] ++ p.2.drop 1])
        (encPair encBits encBits) (encOption (encList encBits)) :=
      (ComputableInPolyTime.optionSome (encList encBits)).comp hsing
    refine (ComputableInPolyTime.ite hne hsome
      (ComputableInPolyTime.const (encOut := encOption (encList encBits)) none)).of_enc_eq
      fun p => ?_
    rcases p with ⟨G, v⟩
    cases v <;> rfl
  valid := by
    intro _ v nbrs h
    cases v with
    | nil => cases h
    | cons b bs =>
      injection h with h
      subst h
      simp

theorem flipHeadGraphFamily_spec :
    flipHeadGraphFamily.IsUndirected ∧ flipHeadGraphFamily.IsBivalent := by
  refine ⟨?_, ?_⟩
  · rintro _ v w ⟨nbrs, hnv, hw⟩
    cases v with
    | nil => cases hnv
    | cons b bs =>
      injection hnv with h; subst h
      simp only [List.mem_singleton] at hw
      subst hw
      refine ⟨by cases b <;> simp, ⟨[b :: bs], ?_, List.mem_singleton_self _⟩⟩
      simp [flipHeadGraphFamily]
  · intro _ v nbrs h
    cases v with
    | nil => cases h
    | cons b bs =>
      injection h with h; subst h; simp

/-! ### Bijective path-walking transition for Theorem 12 -/

/-- Return the neighbor of `u` other than `prev` when `u` has degree `2` (`nbrs = [a, b]`). -/
@[expose] def otherNbr (nbrs : List (List Bool)) (prev : List Bool) : List Bool :=
  let a := nbrs.headD []
  let b := nbrs.tail.headD []
  if a = prev then b else a

/-- Single forward step on a triple `(n, v, w)` of `k`-bit strings in the implicit graph `(F, G)`:
* If `v` and `w` are not adjacent (or `n, v, w` do not have equal length), act as the identity.
* If `ofBits n > 0`: if `deg(v) = 1`, increment `n` modulo `2 ^ k`; otherwise act as identity.
* If `ofBits n = 0`: if `deg(w) = 1`, enter the waiting stage `(incBits n, w, v)`;
  if `deg(w) = 2`, advance along the path to `(n, w, otherNbr nw v)`; otherwise identity. -/
@[expose] def leafStepTrip (F : ImplicitGraphFamily) (G : List Bool)
    (n v w : List Bool) : List Bool × List Bool × List Bool :=
  if n.length = v.length ∧ w.length = v.length then
    match F.neighbors G v, F.neighbors G w with
    | some nv, some nw =>
      if decide (w ∈ nv) && decide (v ∈ nw) then
        if ofBits n = 0 then
          if nw.length = 1 then (incBits n, w, v)
          else if nw.length = 2 then (n, w, otherNbr nw v)
          else (n, v, w)
        else
          if nv.length = 1 then (incBits n, v, w)
          else (n, v, w)
      else (n, v, w)
    | _, _ => (n, v, w)
  else (n, v, w)

/-- Explicit two-sided inverse of `leafStepTrip F G`. -/
@[expose] def leafStepTripInv (F : ImplicitGraphFamily) (G : List Bool)
    (n v w : List Bool) : List Bool × List Bool × List Bool :=
  if n.length = v.length ∧ w.length = v.length then
    match F.neighbors G v, F.neighbors G w with
    | some nv, some nw =>
      if decide (w ∈ nv) && decide (v ∈ nw) then
        if ofBits n = 0 then
          if nv.length = 1 then (decBits n, v, w)
          else if nv.length = 2 then (n, otherNbr nv w, v)
          else (n, v, w)
        else if ofBits n = 1 then
          if nv.length = 1 then (decBits n, w, v)
          else (n, v, w)
        else
          if nv.length = 1 then (decBits n, v, w)
          else (n, v, w)
      else (n, v, w)
    | _, _ => (n, v, w)
  else (n, v, w)

/-- Length-preserving bijection implementing `leafStepTrip F` on encoded `(G, n ++ v ++ w)`.
Invalid encodings or payload lengths not divisible by `3` are fixed points. -/
@[expose] def leafStep (F : ImplicitGraphFamily) (s : List Bool) : List Bool :=
  let D := Decoder.pair Decoder.bits Decoder.bits
  let p := D.decode s
  let G := p.1
  let body := p.2
  if decide (encPair encBits encBits (G, body) = s) && decide (body.length % 3 = 0) then
    let k := body.length / 3
    let n := body.take k
    let v := (body.drop k).take k
    let w := body.drop (2 * k)
    let r := leafStepTrip F G n v w
    encPair encBits encBits (G, r.1 ++ r.2.1 ++ r.2.2)
  else s

/-- Explicit two-sided inverse of `leafStep F`. -/
@[expose] def leafStepInv (F : ImplicitGraphFamily) (s : List Bool) : List Bool :=
  let D := Decoder.pair Decoder.bits Decoder.bits
  let p := D.decode s
  let G := p.1
  let body := p.2
  if decide (encPair encBits encBits (G, body) = s) && decide (body.length % 3 = 0) then
    let k := body.length / 3
    let n := body.take k
    let v := (body.drop k).take k
    let w := body.drop (2 * k)
    let r := leafStepTripInv F G n v w
    encPair encBits encBits (G, r.1 ++ r.2.1 ++ r.2.2)
  else s

/-! ### Bit-counter and `otherNbr` algebraic lemmas -/

private theorem ofBits_decBits_eq (n : List Bool) :
    ofBits (decBits n) = (ofBits n + 2 ^ n.length - 1) % 2 ^ n.length := by
  have hpos : 0 < 2 ^ n.length := Nat.two_pow_pos n.length
  have hlt : ofBits n < 2 ^ n.length := ofBits_lt_two_pow n
  have hinc := ofBits_incBits (decBits n)
  rw [incBits_decBits, length_decBits] at hinc
  have hd_lt : ofBits (decBits n) < 2 ^ n.length := by
    rw [← length_decBits n]; exact ofBits_lt_two_pow (decBits n)
  by_cases h0 : ofBits n = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (ofBits (decBits n) + 1) % 2 ^ n.length = 0 := hinc.symm.trans h0
    by_cases hlt1 : ofBits (decBits n) + 1 < 2 ^ n.length
    · rw [Nat.mod_eq_of_lt hlt1] at hdiv; omega
    · omega
  · have hmod : (ofBits n + 2 ^ n.length - 1) % 2 ^ n.length = ofBits n - 1 := by
      have hsub : ofBits n + 2 ^ n.length - 1 = (ofBits n - 1) + 2 ^ n.length := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases hlt1 : ofBits (decBits n) + 1 < 2 ^ n.length
    · rw [Nat.mod_eq_of_lt hlt1] at hinc; omega
    · have heq : ofBits (decBits n) + 1 = 2 ^ n.length := by omega
      rw [heq, Nat.mod_self] at hinc; omega

private theorem otherNbr_spec {nbrs : List (List Bool)} {x : List Bool}
    (hnd : nbrs.Nodup) (hlen : nbrs.length = 2) (hx : x ∈ nbrs) :
    otherNbr nbrs x ∈ nbrs ∧ otherNbr nbrs x ≠ x ∧
    otherNbr nbrs (otherNbr nbrs x) = x := by
  rcases nbrs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true,
      List.not_mem_nil, not_false_eq_true] at hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [otherNbr, hnd, Ne.symm hnd]
    · simp [otherNbr, hnd]
  · simp at hlen

private theorem leafStep_cases (F : ImplicitGraphFamily) (G n v w : List Bool) {P : Prop}
    (hskip : (¬(n.length = v.length ∧ w.length = v.length) ∨
      F.neighbors G v = none ∨ F.neighbors G w = none ∨
      ∃ nv nw, F.neighbors G v = some nv ∧ F.neighbors G w = some nw ∧
        (decide (w ∈ nv) && decide (v ∈ nw)) = false) → P)
    (hgo : ∀ nv nw, n.length = v.length → w.length = v.length →
      F.neighbors G v = some nv → F.neighbors G w = some nw →
      (decide (w ∈ nv) && decide (v ∈ nw)) = true → P) : P := by
  by_cases hlen : n.length = v.length ∧ w.length = v.length
  · cases hfv : F.neighbors G v with
    | none => exact hskip (.inr (.inl hfv))
    | some nv =>
      cases hfw : F.neighbors G w with
      | none => exact hskip (.inr (.inr (.inl hfw)))
      | some nw =>
        cases hmem : (decide (w ∈ nv) && decide (v ∈ nw)) with
        | false => exact hskip (.inr (.inr (.inr ⟨nv, nw, hfv, hfw, hmem⟩)))
        | true => exact hgo nv nw hlen.1 hlen.2 hfv hfw hmem
  · exact hskip (.inl hlen)

private theorem leafStepTrip_eq_of_skip {F : ImplicitGraphFamily} {G n v w : List Bool}
    (h : ¬(n.length = v.length ∧ w.length = v.length) ∨
      F.neighbors G v = none ∨ F.neighbors G w = none ∨
      ∃ nv nw, F.neighbors G v = some nv ∧ F.neighbors G w = some nw ∧
        (decide (w ∈ nv) && decide (v ∈ nw)) = false) :
    leafStepTrip F G n v w = (n, v, w) := by
  unfold leafStepTrip
  rcases h with hlen | hfv | hfw | ⟨nv, nw, hfv, hfw, hmem⟩
  · simp [hlen]
  · split_ifs <;> simp [hfv]
  · split_ifs <;> cases F.neighbors G v <;> simp [hfw]
  · split_ifs <;> simp [hfv, hfw, hmem]

private theorem leafStepTripInv_eq_of_skip {F : ImplicitGraphFamily} {G n v w : List Bool}
    (h : ¬(n.length = v.length ∧ w.length = v.length) ∨
      F.neighbors G v = none ∨ F.neighbors G w = none ∨
      ∃ nv nw, F.neighbors G v = some nv ∧ F.neighbors G w = some nw ∧
        (decide (w ∈ nv) && decide (v ∈ nw)) = false) :
    leafStepTripInv F G n v w = (n, v, w) := by
  unfold leafStepTripInv
  rcases h with hlen | hfv | hfw | ⟨nv, nw, hfv, hfw, hmem⟩
  · simp [hlen]
  · split_ifs <;> simp [hfv]
  · split_ifs <;> cases F.neighbors G v <;> simp [hfw]
  · split_ifs <;> simp [hfv, hfw, hmem]

private theorem length_leafStepTrip (F : ImplicitGraphFamily) (G n v w : List Bool) :
    let r := leafStepTrip F G n v w
    r.1.length = n.length ∧ r.2.1.length = v.length ∧ r.2.2.length = w.length := by
  refine leafStep_cases F G n v w (fun h => ?_) (fun nv nw hnv hwv hfv hfw hmem => ?_)
  · dsimp only; rw [leafStepTrip_eq_of_skip h]; exact ⟨rfl, rfl, rfl⟩
  · dsimp only; unfold leafStepTrip
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hnv, hwv⟩)]; simp only [hfv, hfw, hmem]
    by_cases h0 : ofBits n = 0
    · simp only [h0, ↓reduceIte]
      by_cases hw1 : nw.length = 1
      · simp only [hw1, ↓reduceIte]; exact ⟨length_incBits n, hwv, hwv.symm⟩
      · simp only [hw1, ↓reduceIte]
        by_cases hw2 : nw.length = 2
        · simp only [hw2, ↓reduceIte]
          have hvalid := F.valid G w nw hfw
          have hvin : v ∈ nw := of_decide_eq_true ((Bool.and_eq_true _ _).mp hmem).2
          exact ⟨trivial, hwv, hvalid.2 _ (otherNbr_spec hvalid.1 hw2 hvin).1⟩
        · simp only [hw2, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
    · simp only [h0, ↓reduceIte]
      split_ifs
      · exact ⟨length_incBits n, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩

private theorem length_leafStepTripInv (F : ImplicitGraphFamily) (G n v w : List Bool) :
    let r := leafStepTripInv F G n v w
    r.1.length = n.length ∧ r.2.1.length = v.length ∧ r.2.2.length = w.length := by
  refine leafStep_cases F G n v w (fun h => ?_) (fun nv nw hnv hwv hfv hfw hmem => ?_)
  · dsimp only; rw [leafStepTripInv_eq_of_skip h]; exact ⟨rfl, rfl, rfl⟩
  · dsimp only; unfold leafStepTripInv
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hnv, hwv⟩)]; simp only [hfv, hfw, hmem]
    by_cases h0 : ofBits n = 0
    · simp only [h0, ↓reduceIte]
      by_cases hv1 : nv.length = 1
      · simp only [hv1, ↓reduceIte]; exact ⟨length_decBits n, trivial, trivial⟩
      · simp only [hv1, ↓reduceIte]
        by_cases hv2 : nv.length = 2
        · simp only [hv2, ↓reduceIte]
          have hvalid := F.valid G v nv hfv
          have hwin : w ∈ nv := of_decide_eq_true ((Bool.and_eq_true _ _).mp hmem).1
          exact ⟨trivial, hvalid.2 _ (otherNbr_spec hvalid.1 hv2 hwin).1, hwv.symm⟩
        · simp only [hv2, ↓reduceIte]; exact ⟨trivial, trivial, trivial⟩
    · simp only [h0, ↓reduceIte]
      by_cases h1 : ofBits n = 1
      · simp only [h1, ↓reduceIte]
        split_ifs
        · exact ⟨length_decBits n, hwv, hwv.symm⟩
        · exact ⟨rfl, rfl, rfl⟩
      · simp only [h1, ↓reduceIte]
        split_ifs
        · exact ⟨length_decBits n, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩

private theorem length_pos_of_adj {F : ImplicitGraphFamily} (hU : F.IsUndirected)
    {G v w : List Bool} (hadj : F.Adj G v w) : 0 < v.length := by
  rcases hadj with ⟨nv, hfv, hw⟩
  have hne : w ≠ v := (hU G v w ⟨nv, hfv, hw⟩).1
  have hlen : w.length = v.length := (F.valid G v nv hfv).2 w hw
  by_contra h0
  have hv0 : v.length = 0 := by omega
  have hw0 : w.length = 0 := by omega
  exact hne ((List.length_eq_zero_iff.mp hw0).trans (List.length_eq_zero_iff.mp hv0).symm)

private theorem leafStepTripInv_leafStepTrip {F : ImplicitGraphFamily}
    (hU : F.IsUndirected) (hB : F.IsBivalent) (G n v w : List Bool) :
    let r := leafStepTrip F G n v w
    leafStepTripInv F G r.1 r.2.1 r.2.2 = (n, v, w) := by
  refine leafStep_cases F G n v w (fun h => ?_) (fun nv nw hnv hwv hfv hfw hmem => ?_)
  · dsimp only; rw [leafStepTrip_eq_of_skip h, leafStepTripInv_eq_of_skip h]
  · dsimp only; unfold leafStepTrip
    simp only [hnv, hwv, and_self, ↓reduceIte, hfv, hfw, hmem]
    have hwin : w ∈ nv := of_decide_eq_true ((Bool.and_eq_true _ _).mp hmem).1
    have hvin : v ∈ nw := of_decide_eq_true ((Bool.and_eq_true _ _).mp hmem).2
    have hkpos : 0 < v.length := length_pos_of_adj hU ⟨nv, hfv, hwin⟩
    have hpow2 : 2 ≤ 2 ^ n.length := by rw [hnv]; exact Nat.le_self_pow (by omega) 2
    by_cases h0 : ofBits n = 0
    · simp only [h0, ↓reduceIte]
      by_cases hw1 : nw.length = 1
      · simp only [hw1, ↓reduceIte]
        have hinc1 : ofBits (incBits n) = 1 := by
          rw [ofBits_incBits, h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have hinc_len : (incBits n).length = w.length := by rw [length_incBits, hnv, hwv]
        unfold leafStepTripInv
        simp only [hinc_len, hwv.symm, and_self, ↓reduceIte, hfw, hfv,
          decide_eq_true hvin, decide_eq_true hwin, Bool.and_self, hinc1,
          one_ne_zero, hw1, decBits_incBits]
      · simp only [hw1, ↓reduceIte]
        by_cases hw2 : nw.length = 2
        · simp only [hw2, ↓reduceIte]
          have hvalid_w := F.valid G w nw hfw
          obtain ⟨huin, _, hoth_u⟩ := otherNbr_spec hvalid_w.1 hw2 hvin
          have hu_len : (otherNbr nw v).length = w.length := hvalid_w.2 _ huin
          obtain ⟨_, nu, hfu, hwin_u⟩ := hU G w (otherNbr nw v) ⟨nw, hfw, huin⟩
          unfold leafStepTripInv
          simp only [hnv.trans hwv.symm, hu_len, and_self, ↓reduceIte, hfw, hfu,
            decide_eq_true huin, decide_eq_true hwin_u, Bool.and_self, h0, hw2,
            (by decide : 2 ≠ 1), hoth_u]
        · have hle2 : nw.length ≤ 2 := hB G w nw hfw
          have hpos_nw : 0 < nw.length := List.length_pos_of_mem hvin
          omega
    · simp only [h0, ↓reduceIte]
      by_cases hv1 : nv.length = 1
      · simp only [hv1, ↓reduceIte]
        have hinc_len : (incBits n).length = v.length := by rw [length_incBits, hnv]
        have hlt : ofBits n < 2 ^ n.length := ofBits_lt_two_pow n
        unfold leafStepTripInv
        simp only [hinc_len, hwv, and_self, ↓reduceIte, hfv, hfw,
          decide_eq_true hwin, decide_eq_true hvin, Bool.and_self, hv1]
        by_cases htop : ofBits n + 1 = 2 ^ n.length
        · have hinc0 : ofBits (incBits n) = 0 := by rw [ofBits_incBits, htop, Nat.mod_self]
          simp [hinc0, decBits_incBits]
        · have hinc_ge2 : 2 ≤ ofBits (incBits n) := by
            rw [ofBits_incBits, Nat.mod_eq_of_lt (by omega)]; omega
          have hne0 : ofBits (incBits n) ≠ 0 := by omega
          have hne1 : ofBits (incBits n) ≠ 1 := by omega
          simp [hne0, hne1, decBits_incBits]
      · simp only [hv1, ↓reduceIte]
        unfold leafStepTripInv
        simp only [hnv, hwv, and_self, ↓reduceIte, hfv, hfw,
          decide_eq_true hwin, decide_eq_true hvin, Bool.and_self, h0, hv1]
        split_ifs <;> rfl

private theorem leafStepTrip_leafStepTripInv {F : ImplicitGraphFamily}
    (hU : F.IsUndirected) (hB : F.IsBivalent) (G n v w : List Bool) :
    let r := leafStepTripInv F G n v w
    leafStepTrip F G r.1 r.2.1 r.2.2 = (n, v, w) := by
  refine leafStep_cases F G n v w (fun h => ?_) (fun nv nw hnv hwv hfv hfw hmem => ?_)
  · dsimp only; rw [leafStepTripInv_eq_of_skip h, leafStepTrip_eq_of_skip h]
  · dsimp only; unfold leafStepTripInv
    simp only [hnv, hwv, and_self, ↓reduceIte, hfv, hfw, hmem]
    have hwin : w ∈ nv := of_decide_eq_true ((Bool.and_eq_true _ _).mp hmem).1
    have hvin : v ∈ nw := of_decide_eq_true ((Bool.and_eq_true _ _).mp hmem).2
    have hkpos : 0 < v.length := length_pos_of_adj hU ⟨nv, hfv, hwin⟩
    have hpow2 : 2 ≤ 2 ^ n.length := by rw [hnv]; exact Nat.le_self_pow (by omega) 2
    have hlt : ofBits n < 2 ^ n.length := ofBits_lt_two_pow n
    by_cases h0 : ofBits n = 0
    · simp only [h0, ↓reduceIte]
      by_cases hv1 : nv.length = 1
      · simp only [hv1, ↓reduceIte]
        have hdec_len : (decBits n).length = v.length := by rw [length_decBits, hnv]
        have hdec_ne0 : ofBits (decBits n) ≠ 0 := by
          rw [ofBits_decBits_eq, h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        unfold leafStepTrip
        simp only [hdec_len, hwv, and_self, ↓reduceIte, hfv, hfw,
          decide_eq_true hwin, decide_eq_true hvin, Bool.and_self, hdec_ne0, hv1,
          incBits_decBits]
      · simp only [hv1, ↓reduceIte]
        by_cases hv2 : nv.length = 2
        · simp only [hv2, ↓reduceIte]
          have hvalid_v := F.valid G v nv hfv
          obtain ⟨huin, _, hoth_u⟩ := otherNbr_spec hvalid_v.1 hv2 hwin
          have hu_len : (otherNbr nv w).length = v.length := hvalid_v.2 _ huin
          obtain ⟨_, nu, hfu, hvin_u⟩ := hU G v (otherNbr nv w) ⟨nv, hfv, huin⟩
          unfold leafStepTrip
          simp only [hnv.trans hu_len.symm, hu_len.symm, and_self, ↓reduceIte, hfu, hfv,
            decide_eq_true hvin_u, decide_eq_true huin, Bool.and_self, h0, hv2,
            (by decide : 2 ≠ 1), hoth_u]
        · have hle2 : nv.length ≤ 2 := hB G v nv hfv
          have hpos_nv : 0 < nv.length := List.length_pos_of_mem hwin
          omega
    · simp only [h0, ↓reduceIte]
      by_cases h1 : ofBits n = 1
      · simp only [h1, ↓reduceIte]
        by_cases hv1 : nv.length = 1
        · simp only [hv1, ↓reduceIte]
          have hdec_len : (decBits n).length = w.length := by rw [length_decBits, hnv, hwv]
          have hdec0 : ofBits (decBits n) = 0 := by
            rw [ofBits_decBits_eq, h1]
            have hsub : 1 + 2 ^ n.length - 1 = 2 ^ n.length := by omega
            rw [hsub, Nat.mod_self]
          unfold leafStepTrip
          simp only [hdec_len, hwv.symm, and_self, ↓reduceIte, hfw, hfv,
            decide_eq_true hvin, decide_eq_true hwin, Bool.and_self, hdec0, hv1,
            incBits_decBits]
        · simp only [hv1, ↓reduceIte]
          unfold leafStepTrip
          simp only [hnv, hwv, and_self, ↓reduceIte, hfv, hfw,
            decide_eq_true hwin, decide_eq_true hvin, Bool.and_self, h0, hv1]
      · simp only [h1, ↓reduceIte]
        by_cases hv1 : nv.length = 1
        · simp only [hv1, ↓reduceIte]
          have hdec_len : (decBits n).length = v.length := by rw [length_decBits, hnv]
          have hdec_ne0 : ofBits (decBits n) ≠ 0 := by
            rw [ofBits_decBits_eq]
            have hsub : ofBits n + 2 ^ n.length - 1 = (ofBits n - 1) + 2 ^ n.length := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          unfold leafStepTrip
          simp only [hdec_len, hwv, and_self, ↓reduceIte, hfv, hfw,
            decide_eq_true hwin, decide_eq_true hvin, Bool.and_self, hdec_ne0, hv1,
            incBits_decBits]
        · simp only [hv1, ↓reduceIte]
          unfold leafStepTrip
          simp only [hnv, hwv, and_self, ↓reduceIte, hfv, hfw,
            decide_eq_true hwin, decide_eq_true hvin, Bool.and_self, h0, hv1]

private theorem split3_parts (n v w : List Bool)
    (hnv : n.length = v.length) (hwv : w.length = v.length) :
    (n ++ v ++ w).length % 3 = 0 ∧ (n ++ v ++ w).length / 3 = v.length ∧
    (n ++ v ++ w).take v.length = n ∧ ((n ++ v ++ w).drop v.length).take v.length = v ∧
    (n ++ v ++ w).drop (2 * v.length) = w := by
  have hlen : (n ++ v ++ w).length = 3 * v.length := by simp [hnv, hwv]; omega
  refine ⟨by omega, by omega, by rw [List.append_assoc, List.take_left' hnv],
    by rw [List.append_assoc, List.drop_left' hnv, List.take_left],
    List.drop_left' (by simp [hnv]; omega)⟩

private theorem leafStep_encPair (F : ImplicitGraphFamily) (G n v w : List Bool)
    (hnv : n.length = v.length) (hwv : w.length = v.length) :
    leafStep F (encPair encBits encBits (G, n ++ v ++ w)) =
      encPair encBits encBits
        (G, (leafStepTrip F G n v w).1 ++ (leafStepTrip F G n v w).2.1 ++
          (leafStepTrip F G n v w).2.2) := by
  unfold leafStep
  have hdec := (Decoder.pair Decoder.bits Decoder.bits).decode_enc (G, n ++ v ++ w)
  obtain ⟨hmod, hdiv, ht1, hd1, hd2⟩ := split3_parts n v w hnv hwv
  simp only [hdec, decide_true, hmod, Bool.and_self, ↓reduceIte, hdiv, ht1, hd1, hd2]

private theorem leafStepInv_encPair (F : ImplicitGraphFamily) (G n v w : List Bool)
    (hnv : n.length = v.length) (hwv : w.length = v.length) :
    leafStepInv F (encPair encBits encBits (G, n ++ v ++ w)) =
      encPair encBits encBits
        (G, (leafStepTripInv F G n v w).1 ++ (leafStepTripInv F G n v w).2.1 ++
          (leafStepTripInv F G n v w).2.2) := by
  unfold leafStepInv
  have hdec := (Decoder.pair Decoder.bits Decoder.bits).decode_enc (G, n ++ v ++ w)
  obtain ⟨hmod, hdiv, ht1, hd1, hd2⟩ := split3_parts n v w hnv hwv
  simp only [hdec, decide_true, hmod, Bool.and_self, ↓reduceIte, hdiv, ht1, hd1, hd2]

private theorem split3_rejoin (xs : List Bool) (hmod : xs.length % 3 = 0) :
    let k := xs.length / 3
    (xs.take k).length = k ∧ ((xs.drop k).take k).length = k ∧ (xs.drop (2 * k)).length = k ∧
    xs.take k ++ (xs.drop k).take k ++ xs.drop (2 * k) = xs := by
  set k := xs.length / 3
  refine ⟨by simp; omega, by simp; omega, by simp; omega, ?_⟩
  rw [show xs.take k ++ (xs.drop k).take k = xs.take (2 * k) by
    rw [show 2 * k = k + k by omega, List.take_add], List.take_append_drop]

private theorem length_leafStep (F : ImplicitGraphFamily) (s : List Bool) :
    (leafStep F s).length = s.length := by
  unfold leafStep; dsimp only
  split_ifs with hc
  · have hpair := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1
    have hmod := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2
    set p := (Decoder.pair Decoder.bits Decoder.bits).decode s
    obtain ⟨hn, hv, hw, _⟩ := split3_rejoin p.2 hmod
    have hlen := length_leafStepTrip F p.1 (p.2.take (p.2.length / 3))
      ((p.2.drop (p.2.length / 3)).take (p.2.length / 3)) (p.2.drop (2 * (p.2.length / 3)))
    conv_rhs => rw [← hpair]
    simp only [length_encPair, encBits_apply, List.length_append]; omega
  · rfl

private theorem leafStepInv_leafStep {F : ImplicitGraphFamily}
    (hU : F.IsUndirected) (hB : F.IsBivalent) (s : List Bool) :
    leafStepInv F (leafStep F s) = s := by
  unfold leafStep; dsimp only
  by_cases hc : (decide (encPair encBits encBits
      ((Decoder.pair Decoder.bits Decoder.bits).decode s) = s) &&
      decide (((Decoder.pair Decoder.bits Decoder.bits).decode s).2.length % 3 = 0)) = true
  · simp only [hc, ↓reduceIte]
    have hpair := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1
    have hmod := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2
    set p := (Decoder.pair Decoder.bits Decoder.bits).decode s
    obtain ⟨hn, hv, hw, hsplit⟩ := split3_rejoin p.2 hmod
    have hlen := length_leafStepTrip F p.1 (p.2.take (p.2.length / 3))
      ((p.2.drop (p.2.length / 3)).take (p.2.length / 3)) (p.2.drop (2 * (p.2.length / 3)))
    rw [leafStepInv_encPair F p.1 _ _ _ (by omega) (by omega),
      leafStepTripInv_leafStepTrip hU hB, hsplit]; exact hpair
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]; unfold leafStepInv; dsimp only
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]

private theorem leafStep_leafStepInv {F : ImplicitGraphFamily}
    (hU : F.IsUndirected) (hB : F.IsBivalent) (s : List Bool) :
    leafStep F (leafStepInv F s) = s := by
  unfold leafStepInv; dsimp only
  by_cases hc : (decide (encPair encBits encBits
      ((Decoder.pair Decoder.bits Decoder.bits).decode s) = s) &&
      decide (((Decoder.pair Decoder.bits Decoder.bits).decode s).2.length % 3 = 0)) = true
  · simp only [hc, ↓reduceIte]
    have hpair := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1
    have hmod := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2
    set p := (Decoder.pair Decoder.bits Decoder.bits).decode s
    obtain ⟨hn, hv, hw, hsplit⟩ := split3_rejoin p.2 hmod
    have hlen := length_leafStepTripInv F p.1 (p.2.take (p.2.length / 3))
      ((p.2.drop (p.2.length / 3)).take (p.2.length / 3)) (p.2.drop (2 * (p.2.length / 3)))
    rw [leafStep_encPair F p.1 _ _ _ (by omega) (by omega),
      leafStepTrip_leafStepTripInv hU hB, hsplit]; exact hpair
  · have hcf := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]; unfold leafStep; dsimp only
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]

/-! ### Polynomial-time computability of `leafStep` and `leafStepInv` -/

private theorem ofBits_eq_zero_iff (n : List Bool) :
    ofBits n = 0 ↔ n.any id = false := by
  induction n with
  | nil => simp [ofBits]
  | cons b bs ih =>
    cases b <;> simp [ofBits_cons_val, ih]

private theorem ofBits_eq_one_iff (n : List Bool) :
    ofBits n = 1 ↔ (decide (0 < n.length) && n.getD 0 false && !(n.drop 1).any id) = true := by
  cases n with
  | nil => simp [ofBits]
  | cons b bs =>
    cases b <;> simp [ofBits_cons_val, ofBits_eq_zero_iff]

private theorem computableInPolyTime_otherNbr :
    ComputableInPolyTime (fun p : List (List Bool) × List Bool => otherNbr p.1 p.2)
      (encPair (encList encBits) encBits) encBits := by
  have hl := ComputableInPolyTime.fst (encList encBits) encBits
  have hp := ComputableInPolyTime.snd (encList encBits) encBits
  have ha : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1.headD [])
      (encPair (encList encBits) encBits) encBits :=
    (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp hl
  have hb : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1.tail.headD [])
      (encPair (encList encBits) encBits) encBits :=
    (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
      ((ComputableInPolyTime.listTail encBits).comp hl)
  have heq : ComputableInPolyTime
      (fun p : List (List Bool) × List Bool => decide (p.1.headD [] = p.2))
      (encPair (encList encBits) encBits) encBool :=
    ComputableInPolyTime.decide_eq' ha hp
  refine (ComputableInPolyTime.ite heq hb ha).of_enc_eq fun p => ?_
  unfold otherNbr
  by_cases h : p.1.headD [] = p.2 <;> simp

private abbrev QuadBits := List Bool × List Bool × List Bool × List Bool
private abbrev encQuadBits : QuadBits ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encBits encBits))
private abbrev TripBits := List Bool × List Bool × List Bool
private abbrev encTripBits : TripBits ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

private theorem cpt_q1 : ComputableInPolyTime (fun q : QuadBits => q.1) encQuadBits encBits :=
  ComputableInPolyTime.fst _ _
private theorem cpt_q2 : ComputableInPolyTime (fun q : QuadBits => q.2.1) encQuadBits encBits :=
  (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
private theorem cpt_q3 : ComputableInPolyTime (fun q : QuadBits => q.2.2.1) encQuadBits encBits :=
  (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
private theorem cpt_q4 : ComputableInPolyTime (fun q : QuadBits => q.2.2.2) encQuadBits encBits :=
  (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_quadGuard (F : ImplicitGraphFamily) :
    ComputableInPolyTime
      (fun q : QuadBits =>
        (decide (q.2.1.length = q.2.2.1.length) && decide (q.2.2.2.length = q.2.2.1.length)) &&
        (((F.neighbors q.1 q.2.2.1).isSome && (F.neighbors q.1 q.2.2.2).isSome) &&
         (decide (q.2.2.2 ∈ (F.neighbors q.1 q.2.2.1).getD []) &&
          decide (q.2.2.1 ∈ (F.neighbors q.1 q.2.2.2).getD []))))
      encQuadBits encBool := by
  have hG := cpt_q1; have hn := cpt_q2; have hv := cpt_q3; have hw := cpt_q4
  have hlen_ok := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits.comp hn)
        (ComputableInPolyTime.length_bits.comp hv)).prod
      (ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.length_bits.comp hw)
        (ComputableInPolyTime.length_bits.comp hv)))
  have hfv := F.computable.comp (hG.prod hv)
  have hfw := F.computable.comp (hG.prod hw)
  have hsome := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.optionIsSome hfv).prod (ComputableInPolyTime.optionIsSome hfw))
  have hnv := ComputableInPolyTime.optionGetDWithInput hfv
    (ComputableInPolyTime.const (encOut := encList encBits) [])
  have hnw := ComputableInPolyTime.optionGetDWithInput hfw
    (ComputableInPolyTime.const (encOut := encList encBits) [])
  have hmem := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.decide_mem hnv hw).prod (ComputableInPolyTime.decide_mem hnw hv))
  exact ComputableInPolyTime.bool_and.comp
    (hlen_ok.prod (ComputableInPolyTime.bool_and.comp (hsome.prod hmem)))

private theorem computableInPolyTime_leafStepTrip (F : ImplicitGraphFamily) :
    ComputableInPolyTime (fun q : QuadBits => leafStepTrip F q.1 q.2.1 q.2.2.1 q.2.2.2)
      encQuadBits encTripBits := by
  have hG := cpt_q1; have hn := cpt_q2; have hv := cpt_q3; have hw := cpt_q4
  have hid := hn.prod (hv.prod hw)
  have hinc := computableInPolyTime_incBits.comp hn
  have hnv := ComputableInPolyTime.optionGetDWithInput (F.computable.comp (hG.prod hv))
    (ComputableInPolyTime.const (encOut := encList encBits) [])
  have hnw := ComputableInPolyTime.optionGetDWithInput (F.computable.comp (hG.prod hw))
    (ComputableInPolyTime.const (encOut := encList encBits) [])
  have hn0 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b) hn (.snd encQuadBits encBool))
  have hnw_len := (ComputableInPolyTime.length_list encBits).comp hnw
  have hnv_len := (ComputableInPolyTime.length_list encBits).comp hnv
  have hnw1 := ComputableInPolyTime.decide_eq' hnw_len
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hnw2 := ComputableInPolyTime.decide_eq' hnw_len
    (ComputableInPolyTime.const (encOut := encUnary) 2)
  have hnv1 := ComputableInPolyTime.decide_eq' hnv_len
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hoth := computableInPolyTime_otherNbr.comp (hnw.prod hv)
  have hbr0 := ComputableInPolyTime.ite hnw1 (hinc.prod (hw.prod hv))
    (ComputableInPolyTime.ite hnw2 (hn.prod (hw.prod hoth)) hid)
  have hbr1 := ComputableInPolyTime.ite hnv1 (hinc.prod (hv.prod hw)) hid
  have hfull := ComputableInPolyTime.ite (computableInPolyTime_quadGuard F)
    (ComputableInPolyTime.ite hn0 hbr0 hbr1) hid
  refine hfull.of_enc_eq fun q => ?_
  rcases q with ⟨G, n, v, w⟩; congr 1
  clear hG hn hv hw hid hinc hnv hnw hn0 hnw_len hnv_len hnw1 hnw2 hnv1 hoth hbr0 hbr1 hfull
  dsimp only [Function.comp_def]; unfold leafStepTrip
  by_cases hlen : n.length = v.length ∧ w.length = v.length
  · rcases hlen with ⟨hnv', hwv'⟩
    rcases (by cases F.neighbors G v <;> simp :
      F.neighbors G v = none ∨ ∃ nv, F.neighbors G v = some nv) with hfv' | ⟨nv, hfv'⟩
    · simp [hnv', hwv', hfv']
    · rcases (by cases F.neighbors G w <;> simp :
        F.neighbors G w = none ∨ ∃ nw, F.neighbors G w = some nw) with hfw' | ⟨nw, hfw'⟩
      · simp [hnv', hwv', hfv', hfw']
      · by_cases hmem : (decide (w ∈ nv) && decide (v ∈ nw)) = true
        · simp only [hnv', hwv', and_self, decide_true, Bool.and_self, hfv', hfw',
            Option.isSome_some, Option.getD_some, hmem, ↓reduceIte, ofBits_eq_zero_iff]
          change (if n.any id = false then _ else _) = if !(n.any id) = true then _ else _
          by_cases h0 : n.any id = false
          · simp only [h0, ↓reduceIte]
            by_cases h1 : nw.length = 1
            · simp [h1]
            · by_cases h2 : nw.length = 2 <;> simp [h1, h2]
          · have ht : n.any id = true := by cases h : n.any id <;> simp_all
            simp only [ht, Bool.true_eq_false, ↓reduceIte]
            by_cases h1 : nv.length = 1 <;> simp [h1]
        · simp [hnv', hwv', hfv', hfw', Bool.eq_false_iff.mpr hmem]
  · have hfalse : (decide (n.length = v.length) && decide (w.length = v.length)) = false := by
      by_cases h1 : n.length = v.length <;> by_cases h2 : w.length = v.length <;> simp_all
    simp [hlen, hfalse]

private theorem computableInPolyTime_leafStepTripInv (F : ImplicitGraphFamily) :
    ComputableInPolyTime (fun q : QuadBits => leafStepTripInv F q.1 q.2.1 q.2.2.1 q.2.2.2)
      encQuadBits encTripBits := by
  have hG := cpt_q1; have hn := cpt_q2; have hv := cpt_q3; have hw := cpt_q4
  have hid := hn.prod (hv.prod hw)
  have hdec := computableInPolyTime_decBits.comp hn
  have hnv := ComputableInPolyTime.optionGetDWithInput (F.computable.comp (hG.prod hv))
    (ComputableInPolyTime.const (encOut := encList encBits) [])
  have hn0 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b) hn (.snd encQuadBits encBool))
  have hn1 : ComputableInPolyTime
      (fun q : QuadBits =>
        decide (0 < q.2.1.length) && q.2.1.getD 0 false && !((q.2.1.drop 1).any id))
      encQuadBits encBool := by
    have hpos := ComputableInPolyTime.unary_lt.comp
      ((ComputableInPolyTime.const (encOut := encUnary) 0).prod
        (ComputableInPolyTime.length_bits.comp hn))
    have h0b := ComputableInPolyTime.bitsGetDWithInput hn
      (ComputableInPolyTime.const (encOut := encUnary) 0) false
    have hdrop := ComputableInPolyTime.bitsDropWithInput hn
      (ComputableInPolyTime.const (encOut := encUnary) 1)
    have htail0 := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsAnyWithInput (test := fun _ b => b) hdrop
        (.snd encQuadBits encBool))
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hpos.prod h0b)).prod htail0)
  have hnv_len := (ComputableInPolyTime.length_list encBits).comp hnv
  have hnv1 := ComputableInPolyTime.decide_eq' hnv_len
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hnv2 := ComputableInPolyTime.decide_eq' hnv_len
    (ComputableInPolyTime.const (encOut := encUnary) 2)
  have hoth := computableInPolyTime_otherNbr.comp (hnv.prod hw)
  have hbr0 := ComputableInPolyTime.ite hnv1 (hdec.prod (hv.prod hw))
    (ComputableInPolyTime.ite hnv2 (hn.prod (hoth.prod hv)) hid)
  have hbr1 := ComputableInPolyTime.ite hnv1 (hdec.prod (hw.prod hv)) hid
  have hbr2 := ComputableInPolyTime.ite hnv1 (hdec.prod (hv.prod hw)) hid
  have hfull := ComputableInPolyTime.ite (computableInPolyTime_quadGuard F)
    (ComputableInPolyTime.ite hn0 hbr0 (ComputableInPolyTime.ite hn1 hbr1 hbr2)) hid
  refine hfull.of_enc_eq fun q => ?_
  rcases q with ⟨G, n, v, w⟩; congr 1
  clear hG hn hv hw hid hdec hnv hn0 hn1 hnv_len hnv1 hnv2 hoth hbr0 hbr1 hbr2 hfull
  dsimp only [Function.comp_def]; unfold leafStepTripInv
  by_cases hlen : n.length = v.length ∧ w.length = v.length
  · rcases hlen with ⟨hnv', hwv'⟩
    rcases (by cases F.neighbors G v <;> simp :
      F.neighbors G v = none ∨ ∃ nv, F.neighbors G v = some nv) with hfv' | ⟨nv, hfv'⟩
    · simp [hnv', hwv', hfv']
    · rcases (by cases F.neighbors G w <;> simp :
        F.neighbors G w = none ∨ ∃ nw, F.neighbors G w = some nw) with hfw' | ⟨nw, hfw'⟩
      · simp [hnv', hwv', hfv', hfw']
      · by_cases hmem : (decide (w ∈ nv) && decide (v ∈ nw)) = true
        · simp only [hnv', hwv', and_self, decide_true, Bool.and_self, hfv', hfw',
            Option.isSome_some, Option.getD_some, hmem, ↓reduceIte,
            ofBits_eq_zero_iff, ofBits_eq_one_iff]
          change (if n.any id = false then _ else _) = if !(n.any id) = true then _ else _
          by_cases h0 : n.any id = false
          · simp only [h0, ↓reduceIte]
            by_cases h1 : nv.length = 1
            · simp [h1]
            · by_cases h2 : nv.length = 2 <;> simp [h1, h2]
          · have ht : n.any id = true := by cases h : n.any id <;> simp_all
            simp only [ht, Bool.true_eq_false, ↓reduceIte]
            by_cases h1 : nv.length = 1 <;> simp [h1]
        · simp [hnv', hwv', hfv', hfw', Bool.eq_false_iff.mpr hmem]
  · have hfalse : (decide (n.length = v.length) && decide (w.length = v.length)) = false := by
      by_cases h1 : n.length = v.length <;> by_cases h2 : w.length = v.length <;> simp_all
    simp [hlen, hfalse]

private theorem computableInPolyTime_liftTrip (trip : QuadBits → TripBits)
    (htrip : ComputableInPolyTime trip encQuadBits encTripBits) :
    ComputableInPolyTime
      (fun s : List Bool =>
        let D := Decoder.pair Decoder.bits Decoder.bits
        let p := D.decode s
        let G := p.1
        let body := p.2
        if decide (encPair encBits encBits (G, body) = s) && decide (body.length % 3 = 0) then
          let k := body.length / 3
          let n := body.take k
          let v := (body.drop k).take k
          let w := body.drop (2 * k)
          let r := trip (G, n, v, w)
          encPair encBits encBits (G, r.1 ++ r.2.1 ++ r.2.2)
        else s)
      encBits encBits := by
  let D := Decoder.pair Decoder.bits Decoder.bits
  have hD : ComputableInPolyTime D.decode encBits (encPair encBits encBits) :=
    D.computableInPolyTime
  have hG : ComputableInPolyTime (fun s => (D.decode s).1) encBits encBits :=
    (ComputableInPolyTime.fst _ _).comp hD
  have hbody : ComputableInPolyTime (fun s => (D.decode s).2) encBits encBits :=
    (ComputableInPolyTime.snd _ _).comp hD
  have hre : ComputableInPolyTime
      (fun s => encPair encBits encBits ((D.decode s).1, (D.decode s).2)) encBits encBits :=
    (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
      fun _ => rfl).comp (hG.prod hbody)
  have heq := ComputableInPolyTime.decide_eq' hre .id'
  have hblen := ComputableInPolyTime.length_bits.comp hbody
  have hblen_bin := ComputableInPolyTime.unary_to_binary.comp hblen
  have hmod3 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod.comp
      (hblen_bin.prod (ComputableInPolyTime.const (encOut := encNat) 3)))
    (ComputableInPolyTime.const (encOut := encNat) 0)
  have hk_bin := ComputableInPolyTime.binary_div.comp
    (hblen_bin.prod (ComputableInPolyTime.const (encOut := encNat) 3))
  have hk := ComputableInPolyTime.binary_to_unary_bounded hk_bin hblen fun _ => Nat.div_le_self _ _
  have h2k := ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.const (encOut := encUnary) 2).prod hk)
  have hn := ComputableInPolyTime.bitsTakeWithInput hbody hk
  have hv := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hbody hk) hk
  have hw := ComputableInPolyTime.bitsDropWithInput hbody h2k
  have hr := htrip.comp (hG.prod (hn.prod (hv.prod hw)))
  have hr1 := (ComputableInPolyTime.fst _ _).comp hr
  have hr23 := (ComputableInPolyTime.snd _ _).comp hr
  have hr2 := (ComputableInPolyTime.fst _ _).comp hr23
  have hr3 := (ComputableInPolyTime.snd _ _).comp hr23
  have hnew := (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
    fun _ => rfl).comp
      (hG.prod (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hr1 hr2) hr3))
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.bool_and.comp (heq.prod hmod3))
    hnew .id').of_enc_eq fun _ => rfl

private theorem leafStep_isInvertible {F : ImplicitGraphFamily}
    (hU : F.IsUndirected) (hB : F.IsBivalent) :
    IsPolyTimeInvertibleBijection (leafStep F) := by
  have hpt : ComputableInPolyTime (leafStep F) encBits encBits :=
    (computableInPolyTime_liftTrip _ (computableInPolyTime_leafStepTrip F)).of_enc_eq fun s => by
      unfold leafStep; rfl
  have hptInv : ComputableInPolyTime (leafStepInv F) encBits encBits :=
    (computableInPolyTime_liftTrip _ (computableInPolyTime_leafStepTripInv F)).of_enc_eq
      fun s => by unfold leafStepInv; rfl
  refine ⟨⟨⟨length_leafStep F, Function.bijective_iff_has_inverse.mpr
    ⟨leafStepInv F, leafStepInv_leafStep hU hB, leafStep_leafStepInv hU hB⟩⟩, hpt⟩,
    leafStepInv F, leafStepInv_leafStep hU hB, leafStep_leafStepInv hU hB, hptInv⟩

/-! ### Simple-path existence, uniqueness, and traversal on bivalent implicit graphs -/

/-- Advance one step along a path from `(prev, curr)` if `curr` has degree `2`. -/
private def pathNext (F : ImplicitGraphFamily) (G prev curr : List Bool) : List Bool :=
  match F.neighbors G curr with
  | some nw => if nw.length = 2 then otherNbr nw prev else curr
  | none => curr

/-- Iteratively trace the path starting at `(v0, v1)` for `t` steps, returning `(prev, curr)`. -/
private def tracePair (F : ImplicitGraphFamily) (G v0 v1 : List Bool) :
    ℕ → List Bool × List Bool
  | 0 => (v0, v1)
  | t + 1 =>
    let p := tracePair F G v0 v1 t
    (p.2, pathNext F G p.1 p.2)

/-- Vertex at index `i` along the traced path from `(v0, v1)`. -/
private def traceVert (F : ImplicitGraphFamily) (G v0 v1 : List Bool) : ℕ → List Bool
  | 0 => v0
  | i + 1 => (tracePair F G v0 v1 i).2

private theorem traceVert_zero (F : ImplicitGraphFamily) (G v0 v1 : List Bool) :
    traceVert F G v0 v1 0 = v0 := rfl

private theorem traceVert_one (F : ImplicitGraphFamily) (G v0 v1 : List Bool) :
    traceVert F G v0 v1 1 = v1 := rfl

private theorem tracePair_fst (F : ImplicitGraphFamily) (G v0 v1 : List Bool) (t : ℕ) :
    (tracePair F G v0 v1 t).1 = traceVert F G v0 v1 t := by
  cases t <;> rfl

private theorem tracePair_snd (F : ImplicitGraphFamily) (G v0 v1 : List Bool) (t : ℕ) :
    (tracePair F G v0 v1 t).2 = traceVert F G v0 v1 (t + 1) := rfl

/-- Cardinality pigeonhole: an injection from `Fin n` into length-`k` bitstrings gives `n ≤ 2^k`. -/
private theorem card_le_two_pow_of_inj {n k : ℕ} {f : ℕ → List Bool}
    (hlen : ∀ i < n, (f i).length = k)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j) : n ≤ 2 ^ k := by
  let g : Fin n → List.Vector Bool k := fun i => ⟨f i.val, hlen i.val i.isLt⟩
  have hginj : Function.Injective g := fun i j hij =>
    Fin.ext (hinj i.val j.val i.isLt j.isLt (congrArg Subtype.val hij))
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hginj

/-- Starting from a leaf `v0` with unique neighbor `v1` in an undirected bivalent implicit graph,
there exists `L` with `1 ≤ L ≤ 2 ^ v0.length - 1` such that `traceVert` visits distinct vertices
`v_0, …, v_L` where every internal vertex `v_i` (`0 < i < L`) has degree `2`, `v_L` is a leaf
with unique neighbor `v_{L-1}`, and `v_L ≠ v0`. -/
private theorem exists_simple_path_to_leaf {F : ImplicitGraphFamily}
    (hU : F.IsUndirected) (hB : F.IsBivalent) {G v0 v1 : List Bool}
    (hleaf0 : F.neighbors G v0 = some [v1]) :
    ∃ L : ℕ, 1 ≤ L ∧ L + 1 ≤ 2 ^ v0.length ∧
      (∀ i ≤ L, (traceVert F G v0 v1 i).length = v0.length) ∧
      (∀ i < L, F.Adj G (traceVert F G v0 v1 i) (traceVert F G v0 v1 (i + 1))) ∧
      (∀ i, 0 < i → i < L →
        ∃ nw, F.neighbors G (traceVert F G v0 v1 i) = some nw ∧ nw.length = 2 ∧
          traceVert F G v0 v1 (i + 1) = otherNbr nw (traceVert F G v0 v1 (i - 1))) ∧
      F.neighbors G (traceVert F G v0 v1 L) = some [traceVert F G v0 v1 (L - 1)] ∧
      traceVert F G v0 v1 L ≠ v0 := by
  let v := traceVert F G v0 v1
  have hadj0 : F.Adj G v0 v1 := ⟨[v1], hleaf0, List.mem_singleton_self _⟩
  have hv1_len : v1.length = v0.length :=
    (F.valid G v0 [v1] hleaf0).2 v1 (List.mem_singleton_self _)
  let allDeg2 (m : ℕ) : Prop :=
    ∀ i, 1 ≤ i → i ≤ m → ∃ nw, F.neighbors G (v i) = some nw ∧ nw.length = 2
  have hprefix : ∀ m, allDeg2 m →
      (∀ i ≤ m + 1, (v i).length = v0.length) ∧
      (∀ i ≤ m, F.Adj G (v i) (v (i + 1))) ∧
      (∀ i, 0 < i → i ≤ m →
        ∃ nw, F.neighbors G (v i) = some nw ∧ nw.length = 2 ∧
          v (i + 1) = otherNbr nw (v (i - 1))) ∧
      (∀ i j, i ≤ m + 1 → j ≤ m + 1 → v i = v j → i = j) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i h0 h1 => by omega, fun i j hi hj heq => ?_⟩
      · interval_cases i
        · rfl
        · exact hv1_len
      · interval_cases i; exact hadj0
      · have hne : v1 ≠ v0 := (hU G v0 v1 hadj0).1
        interval_cases i <;> interval_cases j
        · rfl
        · exact absurd heq.symm hne
        · exact absurd heq hne
        · rfl
    | succ m ih =>
      intro hdeg
      obtain ⟨hlen_m, hadj_m, hoth_m, hinj_m⟩ := ih fun i h1 h2 => hdeg i h1 (by omega)
      obtain ⟨nw, hfnw, hnw2⟩ := hdeg (m + 1) (by omega) le_rfl
      obtain ⟨_, nw', hfnw', hvm_in'⟩ := hU G (v m) (v (m + 1)) (hadj_m m le_rfl)
      rw [hfnw] at hfnw'; injection hfnw' with hnw_eq; subst hnw_eq
      have hvalid_w := F.valid G (v (m + 1)) nw hfnw
      obtain ⟨hoth_in, hoth_ne, _⟩ := otherNbr_spec hvalid_w.1 hnw2 hvm_in'
      have hv_next : v (m + 2) = otherNbr nw (v m) := by
        change (tracePair F G v0 v1 (m + 1)).2 = _
        simp only [tracePair, tracePair_fst, tracePair_snd, pathNext]
        change (match F.neighbors G (v (m + 1)) with
          | some nw => if nw.length = 2 then otherNbr nw (v m) else v (m + 1)
          | none => v (m + 1)) = _
        simp [hfnw, hnw2]
      have hlen_next : (v (m + 2)).length = v0.length := by
        rw [hv_next, hvalid_w.2 _ hoth_in, hlen_m (m + 1) le_rfl]
      have hadj_next : F.Adj G (v (m + 1)) (v (m + 2)) := ⟨nw, hfnw, hv_next ▸ hoth_in⟩
      have hfresh : ∀ i ≤ m + 1, v (m + 2) ≠ v i := by
        intro i hi heq
        by_cases hi1 : i = m + 1
        · subst hi1; exact (hU G (v (m + 1)) (v (m + 2)) hadj_next).1 heq
        · by_cases hi0 : i = 0
          · subst hi0
            have hadj_rev : F.Adj G v0 (v (m + 1)) := by
              have h0eq : v (m + 2) = v0 := heq
              rw [← h0eq]; exact (hU G (v (m + 1)) (v (m + 2)) hadj_next).2
            rcases hadj_rev with ⟨n0, hfn0, hm1_in⟩
            rw [hleaf0] at hfn0; injection hfn0 with h0eq; subst h0eq
            simp only [List.mem_singleton] at hm1_in
            have hm0 : m = 0 := by
              have := hinj_m (m + 1) 1 le_rfl (by omega) hm1_in; omega
            subst hm0
            exact hoth_ne (hv_next.symm.trans heq)
          · obtain ⟨ni, hfni, hni2, hoth_i⟩ := hoth_m i (by omega) (by omega)
            have hadj_rev : F.Adj G (v i) (v (m + 1)) := by
              rw [← heq]; exact (hU G (v (m + 1)) (v (m + 2)) hadj_next).2
            rcases hadj_rev with ⟨ni', hfni', hm1_in⟩
            rw [hfni] at hfni'; injection hfni' with hnieq; subst hnieq
            obtain ⟨_, ni2, hfni2, hprev_in⟩ := hU G (v (i - 1)) (v i)
              (by simpa [show i - 1 + 1 = i by omega] using hadj_m (i - 1) (by omega))
            rw [hfni] at hfni2; injection hfni2 with hnieq2; subst hnieq2
            have hmem_pair : ∀ x ∈ ni, x = v (i - 1) ∨ x = v (i + 1) := by
              rcases ni with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
              · simp at hni2
              · simp at hni2
              · have hnd_ni := (F.valid G (v i) [a, b] hfni).1
                simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true,
                  List.not_mem_nil, not_false_eq_true] at hnd_ni
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hprev_in ⊢
                intro x hx
                rcases hprev_in with hpa | hpb
                · rw [hoth_i, hpa]; simpa [otherNbr] using hx
                · rw [hoth_i, hpb]
                  simp only [otherNbr, List.headD_cons, hnd_ni, ↓reduceIte]
                  exact hx.symm
              · simp at hni2
            rcases hmem_pair (v (m + 1)) hm1_in with hprev | hsucc
            · have := hinj_m (m + 1) (i - 1) le_rfl (by omega) hprev; omega
            · have him : i = m := by
                have := hinj_m (m + 1) (i + 1) le_rfl (by omega) hsucc; omega
              subst him
              exact hoth_ne (hv_next.symm.trans heq)
      refine ⟨fun i hi =>
          if h : i ≤ m + 1 then hlen_m i h else (show i = m + 2 by omega) ▸ hlen_next,
        fun i hi => if h : i ≤ m then hadj_m i h else (show i = m + 1 by omega) ▸ hadj_next,
        fun i h0 hi => if h : i ≤ m then hoth_m i h0 h else
          (show i = m + 1 by omega) ▸ ⟨nw, hfnw, hnw2, hv_next⟩,
        fun i j hi hj hab => ?_⟩
      by_cases hi2 : i = m + 2 <;> by_cases hj2 : j = m + 2
      · omega
      · exact absurd (hi2 ▸ hab) (hfresh j (by omega))
      · exact absurd (hj2 ▸ hab.symm) (hfresh i (by omega))
      · exact hinj_m i j (by omega) (by omega) hab
  have hnot_all : ¬ allDeg2 (2 ^ v0.length - 1) := by
    intro hall
    obtain ⟨hlen_all, _, _, hinj_all⟩ := hprefix (2 ^ v0.length - 1) hall
    have hle := card_le_two_pow_of_inj (n := 2 ^ v0.length + 1) (k := v0.length) (f := v)
      (fun i hi => hlen_all i (by have := Nat.one_le_two_pow (n := v0.length); omega))
      (fun i j hi hj h => hinj_all i j (by have := Nat.one_le_two_pow (n := v0.length); omega)
        (by have := Nat.one_le_two_pow (n := v0.length); omega) h)
    omega
  classical
  have hex : ∃ m, ¬ (∃ nw, F.neighbors G (v (m + 1)) = some nw ∧ nw.length = 2) := by
    by_contra hall
    push Not at hall
    apply hnot_all
    intro i hi1 _
    obtain ⟨nw, h1, h2⟩ := hall (i - 1)
    exact ⟨nw, by rwa [show i - 1 + 1 = i by omega] at h1, h2⟩
  let m := Nat.find hex
  have hm_not : ¬ (∃ nw, F.neighbors G (v (m + 1)) = some nw ∧ nw.length = 2) := Nat.find_spec hex
  have hm_deg : allDeg2 m := by
    intro i hi1 him
    have hnot := Nat.find_min hex (show i - 1 < m by omega)
    push Not at hnot
    obtain ⟨nw, h1, h2⟩ := hnot
    exact ⟨nw, by rwa [show i - 1 + 1 = i by omega] at h1, h2⟩
  obtain ⟨hlen_m, hadj_m, hoth_m, hinj_m⟩ := hprefix m hm_deg
  obtain ⟨_, nL, hfnL, hvm_in⟩ := hU G (v m) (v (m + 1)) (hadj_m m le_rfl)
  have hnL_len : nL.length = 1 := by
    have hle2 := hB G (v (m + 1)) nL hfnL
    have hpos := List.length_pos_of_mem hvm_in
    have hne2 : nL.length ≠ 2 := fun h2 => hm_not ⟨nL, hfnL, h2⟩
    omega
  have hnL_eq : nL = [v m] := by
    rcases nL with _ | ⟨x, _ | _⟩
    · simp at hnL_len
    · simp only [List.mem_singleton] at hvm_in; subst hvm_in; rfl
    · simp at hnL_len
  subst hnL_eq
  have hle_pow : (m + 1) + 1 ≤ 2 ^ v0.length :=
    card_le_two_pow_of_inj (n := m + 2) (k := v0.length) (f := v)
      (fun i hi => hlen_m i (by omega))
      (fun i j hi hj h => hinj_m i j (by omega) (by omega) h)
  have hne0 : v (m + 1) ≠ v0 := fun heq => by
    have := hinj_m (m + 1) 0 le_rfl (Nat.zero_le _) heq; omega
  exact ⟨m + 1, by omega, hle_pow, hlen_m, fun i hi => hadj_m i (by omega),
    fun i h0 hi => hoth_m i h0 (by omega), hfnL, hne0⟩

/-- In an undirected bivalent implicit graph, every vertex reachable from a leaf `v0` lies on the
simple path `traceVert F G v0 v1` of length `L`. -/
private theorem reachable_mem_path {F : ImplicitGraphFamily}
    (hU : F.IsUndirected) {G v0 v1 : List Bool} {len : ℕ}
    (hleaf0 : F.neighbors G v0 = some [v1])
    (hL1 : 1 ≤ len)
    (hoth : ∀ i, 0 < i → i < len →
      ∃ nw, F.neighbors G (traceVert F G v0 v1 i) = some nw ∧ nw.length = 2 ∧
        traceVert F G v0 v1 (i + 1) = otherNbr nw (traceVert F G v0 v1 (i - 1)))
    (hadj : ∀ i < len, F.Adj G (traceVert F G v0 v1 i) (traceVert F G v0 v1 (i + 1)))
    (hleafL : F.neighbors G (traceVert F G v0 v1 len) = some [traceVert F G v0 v1 (len - 1)]) :
    ∀ u, F.Reachable G v0 u → ∃ i ≤ len, u = traceVert F G v0 v1 i := by
  let v := traceVert F G v0 v1
  intro u hreach
  induction hreach with
  | refl => exact ⟨0, Nat.zero_le len, rfl⟩
  | tail _ hadj_xy ih =>
    rcases ih with ⟨i, hiL, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0
      rcases hadj_xy with ⟨n0, hfn0, hy⟩
      rw [traceVert_zero, hleaf0] at hfn0; injection hfn0 with h0eq; subst h0eq
      simp only [List.mem_singleton] at hy
      exact ⟨1, hL1, hy⟩
    · by_cases hiL' : i = len
      · subst hiL'
        rcases hadj_xy with ⟨nL, hfnL, hy⟩
        rw [hleafL] at hfnL; injection hfnL with hLeq; subst hLeq
        simp only [List.mem_singleton] at hy
        exact ⟨i - 1, by omega, hy⟩
      · obtain ⟨ni, hfni, hni2, hoth_i⟩ := hoth i (by omega) (by omega)
        rcases hadj_xy with ⟨ni', hfni', hy⟩
        rw [hfni] at hfni'; injection hfni' with hnieq; subst hnieq
        obtain ⟨_, ni2, hfni2, hprev_in⟩ := hU G (v (i - 1)) (v i)
          (by simpa [show i - 1 + 1 = i by omega] using hadj (i - 1) (by omega))
        rw [hfni] at hfni2; injection hfni2 with hnieq2; subst hnieq2
        rcases ni with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
        · simp at hni2
        · simp at hni2
        · have hnd_ni := (F.valid G (v i) [a, b] hfni).1
          simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true,
            List.not_mem_nil, not_false_eq_true] at hnd_ni
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hprev_in hy
          rcases hprev_in with hpa | hpb
          · dsimp only [v] at hpa
            rcases hy with rfl | rfl
            · exact ⟨i - 1, by omega, hpa.symm⟩
            · exact ⟨i + 1, by omega, by rw [hoth_i, hpa]; simp [otherNbr]⟩
          · dsimp only [v] at hpb
            rcases hy with rfl | rfl
            · exact ⟨i + 1, by omega, by rw [hoth_i, hpb]; simp [otherNbr]⟩
            · exact ⟨i - 1, by omega, hpb.symm⟩
        · simp at hni2

/-- Exact trajectory of `(leafStepTrip F G)^[2 ^ k]` starting from `(lowBits k 0, v0, v1)`. -/
private theorem leafStepTrip_iterate_two_pow {F : ImplicitGraphFamily}
    (hU : F.IsUndirected) {G v0 v1 : List Bool} {len : ℕ}
    (hL1 : 1 ≤ len) (hLhi : len + 1 ≤ 2 ^ v0.length)
    (hlen : ∀ i ≤ len, (traceVert F G v0 v1 i).length = v0.length)
    (hadj : ∀ i < len, F.Adj G (traceVert F G v0 v1 i) (traceVert F G v0 v1 (i + 1)))
    (hoth : ∀ i, 0 < i → i < len →
      ∃ nw, F.neighbors G (traceVert F G v0 v1 i) = some nw ∧ nw.length = 2 ∧
        traceVert F G v0 v1 (i + 1) = otherNbr nw (traceVert F G v0 v1 (i - 1)))
    (hleafL : F.neighbors G (traceVert F G v0 v1 len) = some [traceVert F G v0 v1 (len - 1)]) :
    let k := v0.length
    (fun p : TripBits => leafStepTrip F G p.1 p.2.1 p.2.2)^[2 ^ k]
      (BitString.lowBits k 0, v0, v1) =
      (BitString.lowBits k (2 ^ k + 1 - len),
        traceVert F G v0 v1 len, traceVert F G v0 v1 (len - 1)) := by
  dsimp only
  set k := v0.length
  let step : TripBits → TripBits := fun p => leafStepTrip F G p.1 p.2.1 p.2.2
  have hwalk : ∀ t ≤ len - 1,
      step^[t] (BitString.lowBits k 0, v0, v1) =
        (BitString.lowBits k 0, traceVert F G v0 v1 t, traceVert F G v0 v1 (t + 1)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', ih (by omega)]
      obtain ⟨nt, hfnt, hvt1_in⟩ := hadj t (by omega)
      obtain ⟨nw, hfnw, hnw2, hoth_t⟩ := hoth (t + 1) (by omega) (by omega)
      obtain ⟨_, nw', hfnw', hvt_in⟩ :=
        hU G (traceVert F G v0 v1 t) (traceVert F G v0 v1 (t + 1)) (hadj t (by omega))
      rw [hfnw] at hfnw'; injection hfnw' with hnw_eq; subst hnw_eq
      dsimp only [step]
      unfold leafStepTrip
      have hlen0 : (BitString.lowBits k 0).length = (traceVert F G v0 v1 t).length := by
        rw [BitString.length_lowBits, hlen t (by omega)]
      have hlen1 : (traceVert F G v0 v1 (t + 1)).length = (traceVert F G v0 v1 t).length := by
        rw [hlen (t + 1) (by omega), hlen t (by omega)]
      have hof0 : ofBits (BitString.lowBits k 0) = 0 := by rw [ofBits_lowBits_mod]; simp
      simp only [hlen0, hlen1, and_self, ↓reduceIte, hfnt, hfnw, decide_eq_true hvt1_in,
        decide_eq_true hvt_in, Bool.and_self, hof0, hnw2, (by decide : 2 ≠ 1)]
      exact Prod.ext rfl (Prod.ext rfl hoth_t.symm)
  have hturn : step^[len] (BitString.lowBits k 0, v0, v1) =
      (BitString.lowBits k 1, traceVert F G v0 v1 len, traceVert F G v0 v1 (len - 1)) := by
    rw [show len = (len - 1) + 1 by omega, Function.iterate_succ_apply', hwalk (len - 1) le_rfl]
    rw [show len - 1 + 1 = len by omega]
    obtain ⟨np, hfnp, hvL_in⟩ := hadj (len - 1) (by omega)
    rw [show len - 1 + 1 = len by omega] at hvL_in
    dsimp only [step]
    unfold leafStepTrip
    have hlen0 : (BitString.lowBits k 0).length = (traceVert F G v0 v1 (len - 1)).length := by
      rw [BitString.length_lowBits, hlen (len - 1) (by omega)]
    have hlen1 : (traceVert F G v0 v1 len).length = (traceVert F G v0 v1 (len - 1)).length := by
      rw [hlen len le_rfl, hlen (len - 1) (by omega)]
    have hof0 : ofBits (BitString.lowBits k 0) = 0 := by rw [ofBits_lowBits_mod]; simp
    simp only [hlen0, hlen1, and_self, ↓reduceIte, hfnp, hleafL, decide_eq_true hvL_in,
      List.mem_singleton_self, decide_true, Bool.and_self, hof0, List.length_singleton,
      incBits_lowBits, zero_add]
  have hwait : ∀ j, 1 ≤ j → j ≤ 2 ^ k →
      step^[len - 1 + j] (BitString.lowBits k 0, v0, v1) =
        (BitString.lowBits k j, traceVert F G v0 v1 len, traceVert F G v0 v1 (len - 1)) := by
    intro j
    induction j with
    | zero => intro h1; omega
    | succ j ih =>
      intro _ hjhi
      by_cases hj0 : j = 0
      · subst hj0; simpa [show len - 1 + 1 = len by omega] using hturn
      · rw [show len - 1 + (j + 1) = (len - 1 + j) + 1 by omega,
          Function.iterate_succ_apply', ih (by omega) (by omega)]
        obtain ⟨np, hfnp, hvL_in⟩ := hadj (len - 1) (by omega)
        rw [show len - 1 + 1 = len by omega] at hvL_in
        dsimp only [step]
        unfold leafStepTrip
        have hlen0 : (BitString.lowBits k j).length = (traceVert F G v0 v1 len).length := by
          rw [BitString.length_lowBits, hlen len le_rfl]
        have hlen1 : (traceVert F G v0 v1 (len - 1)).length = (traceVert F G v0 v1 len).length := by
          rw [hlen (len - 1) (by omega), hlen len le_rfl]
        have hofne0 : ofBits (BitString.lowBits k j) ≠ 0 := by
          rw [ofBits_lowBits_mod, Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hlen0, hlen1, and_self, ↓reduceIte, hleafL, hfnp, List.mem_singleton_self,
          decide_true, decide_eq_true hvL_in, Bool.and_self, hofne0, List.length_singleton,
          incBits_lowBits]
  have hfinal := hwait (2 ^ k + 1 - len) (by omega) (by omega)
  rwa [show len - 1 + (2 ^ k + 1 - len) = 2 ^ k by omega] at hfinal

/-! ### Connected leaf problem and Theorem 12 (`thm:leaf-in-bif`) -/

/-- The *connected leaf problem* for an implicit graph family `F`: given an encoded pair `(G, v)`
where `v` is a leaf of `(F, G)` with unique neighbor `w`, returns the unique other leaf in the
connected component of `v` (computed via `2 ^ v.length` iterations of `leafStep F`). On inputs
that are not valid `(G, v)` pairs with `deg(v) = 1`, returns `[]`. -/
@[expose] def connectedLeafProblem (F : ImplicitGraphFamily) (s : List Bool) : List Bool :=
  let D := Decoder.pair Decoder.bits Decoder.bits
  let p := D.decode s
  let G := p.1
  let v := p.2
  if encPair encBits encBits (G, v) = s then
    match F.neighbors G v with
    | some [w] =>
      let k := v.length
      let out := (leafStep F)^[2 ^ k]
        (encPair encBits encBits (G, BitString.lowBits k 0 ++ v ++ w))
      let body := (D.decode out).2
      (body.drop k).take k
    | _ => []
  else []

/-- Specification of `connectedLeafProblem`: on any undirected bivalent implicit graph family `F`,
graph `G`, and leaf `v` (`F.IsLeaf G v`), `u := connectedLeafProblem F (encPair (G, v))` is the
unique leaf `u ≠ v` in the connected component of `v`. -/
theorem connectedLeafProblem_spec {F : ImplicitGraphFamily}
    (hU : F.IsUndirected) (hB : F.IsBivalent) {G v : List Bool} (hv : F.IsLeaf G v) :
    let u := connectedLeafProblem F (encPair encBits encBits (G, v))
    u ≠ v ∧ F.IsLeaf G u ∧ F.Reachable G v u ∧
      ∀ u', u' ≠ v → F.IsLeaf G u' → F.Reachable G v u' → u' = u := by
  rcases hv with ⟨w, hleaf0⟩
  obtain ⟨len, hL1, hLhi, hlen, hadj, hoth, hleafL, hne0⟩ :=
    exists_simple_path_to_leaf hU hB hleaf0
  set k := v.length
  have hiter_len : ∀ t,
      let r := (fun p : TripBits => leafStepTrip F G p.1 p.2.1 p.2.2)^[t]
        (BitString.lowBits k 0, v, w)
      r.1.length = k ∧ r.2.1.length = k ∧ r.2.2.length = k := by
    intro t
    induction t with
    | zero =>
      exact ⟨BitString.length_lowBits k 0, rfl,
        (F.valid G v [w] hleaf0).2 w (List.mem_singleton_self _)⟩
    | succ t iht =>
      dsimp only
      rw [Function.iterate_succ_apply']
      set r := (fun p : TripBits => leafStepTrip F G p.1 p.2.1 p.2.2)^[t]
        (BitString.lowBits k 0, v, w)
      have hstep := length_leafStepTrip F G r.1 r.2.1 r.2.2
      exact ⟨hstep.1.trans iht.1, hstep.2.1.trans iht.2.1, hstep.2.2.trans iht.2.2⟩
  have hiter_enc : ∀ t,
      (leafStep F)^[t] (encPair encBits encBits (G, BitString.lowBits k 0 ++ v ++ w)) =
        let r := (fun p : TripBits => leafStepTrip F G p.1 p.2.1 p.2.2)^[t]
          (BitString.lowBits k 0, v, w)
        encPair encBits encBits (G, r.1 ++ r.2.1 ++ r.2.2) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      have hrlen := hiter_len t
      dsimp only at hrlen ⊢
      rw [leafStep_encPair F G _ _ _ (by omega) (by omega), Function.iterate_succ_apply']
  have hu_eq : connectedLeafProblem F (encPair encBits encBits (G, v)) =
      traceVert F G v w len := by
    unfold connectedLeafProblem
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).decode_enc (G, v)
    simp only [hdec, ↓reduceIte, hleaf0]
    rw [hiter_enc (2 ^ k)]
    dsimp only
    rw [leafStepTrip_iterate_two_pow hU hL1 hLhi hlen hadj hoth hleafL]
    rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    dsimp only
    rw [List.append_assoc, List.drop_left' (BitString.length_lowBits k _)]
    exact List.take_left' (hlen len le_rfl)
  dsimp only
  rw [hu_eq]
  have hreach : F.Reachable G v (traceVert F G v w len) := by
    have hgen : ∀ i ≤ len, F.Reachable G v (traceVert F G v w i) := by
      intro i
      induction i with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ i ih => intro hi; exact Relation.ReflTransGen.tail (ih (by omega)) (hadj i (by omega))
    exact hgen len le_rfl
  refine ⟨hne0, ⟨traceVert F G v w (len - 1), hleafL⟩, hreach, ?_⟩
  intro u' hu'ne hu'leaf hu'reach
  obtain ⟨i, hiL, rfl⟩ := reachable_mem_path hU hleaf0 hL1 hoth hadj hleafL u' hu'reach
  by_cases hi0 : i = 0
  · subst hi0; exact absurd rfl hu'ne
  · by_cases hiL' : i = len
    · subst hiL'; rfl
    · obtain ⟨nw, hfnw, hnw2, _⟩ := hoth i (by omega) (by omega)
      rcases hu'leaf with ⟨z, hfz⟩
      rw [hfnw] at hfz; injection hfz with heq; subst heq
      simp at hnw2

/-- **Theorem 12 (`thm:leaf-in-bif`)**: Every connected leaf problem on an undirected bivalent
implicit graph family belongs to `IB_canon`. -/
theorem thm_leaf_in_bif (F : ImplicitGraphFamily)
    (hU : F.IsUndirected) (hB : F.IsBivalent) :
    connectedLeafProblem F ∈ IB_canon := by
  rw [← thm_6way .manyOne (by decide) .invertible]
  let D := Decoder.pair Decoder.bits Decoder.bits
  let r₂ (s : List Bool) : List Bool :=
    let p := D.decode s
    let G := p.1
    let v := p.2
    let nbrs := (F.neighbors G v).getD []
    if decide (encPair encBits encBits (G, v) = s) &&
        (F.neighbors G v).isSome && decide (nbrs.length = 1) then
      let k := v.length
      let w := nbrs.headD []
      encPair encNat encBits
        (ofBits (List.replicate k false ++ [true]),
          encPair encBits encBits (G, List.replicate k false ++ v ++ w))
    else
      encPair encNat encBits (0, encPair encBits encBits ([], []))
  let r₁ (u : List Bool) : List Bool :=
    let body := (D.decode u).2
    let k := body.length / 3
    (body.drop k).take k
  have hD : ComputableInPolyTime D.decode encBits (encPair encBits encBits) :=
    D.computableInPolyTime
  have hr₁ : ComputableInPolyTime r₁ encBits encBits := by
    have hbody : ComputableInPolyTime (fun u => (D.decode u).2) encBits encBits :=
      (ComputableInPolyTime.snd _ _).comp hD
    have hblen := ComputableInPolyTime.length_bits.comp hbody
    have hblen_bin := ComputableInPolyTime.unary_to_binary.comp hblen
    have hk_bin := ComputableInPolyTime.binary_div.comp
      (hblen_bin.prod (ComputableInPolyTime.const (encOut := encNat) 3))
    have hk :=
      ComputableInPolyTime.binary_to_unary_bounded hk_bin hblen fun _ => Nat.div_le_self _ _
    exact ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hbody hk) hk
  have hr₂ : ComputableInPolyTime r₂ encBits encBits := by
    have hG := (ComputableInPolyTime.fst encBits encBits).comp hD
    have hv := (ComputableInPolyTime.snd encBits encBits).comp hD
    have hre := (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
      fun _ => rfl).comp hD
    have heq := ComputableInPolyTime.decide_eq' hre .id'
    have hfv := F.computable.comp (hG.prod hv)
    have hsome := ComputableInPolyTime.optionIsSome hfv
    have hnbrs := ComputableInPolyTime.optionGetDWithInput hfv
      (ComputableInPolyTime.const (encOut := encList encBits) [])
    have hlen1 := ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list encBits).comp hnbrs)
      (ComputableInPolyTime.const (encOut := encUnary) 1)
    have hcond := ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (heq.prod hsome)).prod hlen1)
    have hk := ComputableInPolyTime.length_bits.comp hv
    have hw :=
      (ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp hnbrs
    have hrep := (ComputableInPolyTime.bitsReplicate false).comp hk
    have hpow := ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.bitsAppend hrep (ComputableInPolyTime.const (encOut := encBits) [true]))
    have hbody := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend hrep hv) hw
    have hst := (ComputableInPolyTime.of_eq (f := encPair encBits encBits) (encOut := encBits)
      fun _ => rfl).comp (hG.prod hbody)
    have hthen := (ComputableInPolyTime.of_eq (f := encPair encNat encBits) (encOut := encBits)
      fun _ => rfl).comp (hpow.prod hst)
    have helse := ComputableInPolyTime.const (encIn := encBits) (encOut := encBits)
      (encPair encNat encBits (0, encPair encBits encBits ([], [])))
    exact (ComputableInPolyTime.ite hcond hthen helse).of_enc_eq fun _ => rfl
  refine ⟨iterFunc (leafStep F), ⟨leafStep F, leafStep_isInvertible hU hB, rfl⟩,
    r₁, r₂, hr₁, hr₂, fun s => ?_⟩
  have hlow0 : ∀ k, BitString.lowBits k 0 = List.replicate k false := fun k =>
    eq_of_ofBits_eq_of_length_eq (by simp [BitString.length_lowBits])
      (by rw [ofBits_lowBits_mod, Nat.zero_mod, ofBits_replicate_false])
  unfold connectedLeafProblem
  dsimp only [r₁, r₂, D]
  set p := (Decoder.pair Decoder.bits Decoder.bits).decode s
  set G := p.1
  set v := p.2
  by_cases hpair : encPair encBits encBits (G, v) = s
  · simp only [hpair, ↓reduceIte, decide_true, Bool.true_and]
    cases hfv : F.neighbors G v with
    | none =>
      simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        iterFunc_encPair, Function.iterate_zero_apply,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc, List.length_nil, Nat.zero_div,
        List.drop_zero, List.take_zero]
    | some nbrs =>
      cases nbrs with
      | nil =>
        simp only [Option.isSome_some, Bool.true_and, Option.getD_some, List.length_nil,
          (by decide : 0 ≠ 1), decide_false, Bool.false_eq_true, ↓reduceIte, iterFunc_encPair,
          Function.iterate_zero_apply, (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
          Nat.zero_div, List.drop_zero, List.take_zero]
      | cons w rest =>
        cases rest with
        | nil =>
          simp only [Option.isSome_some, Bool.true_and, Option.getD_some, List.length_singleton,
            decide_true, ↓reduceIte, List.headD_cons, iterFunc_encPair]
          have hsteps : ofBits (List.replicate v.length false ++ [true]) = 2 ^ v.length := by
            rw [ofBits_replicate_false_append]; simp [ofBits]
          rw [hsteps, ← hlow0 v.length]
          have hlen_w : w.length = v.length :=
            (F.valid G v [w] hfv).2 w (List.mem_singleton_self _)
          have hiter_len :
              (((Decoder.pair Decoder.bits Decoder.bits).decode ((leafStep F)^[2 ^ v.length]
                (encPair encBits encBits (G, BitString.lowBits v.length 0 ++ v ++ w)))).2).length =
              3 * v.length := by
            have hgen : ∀ t, ∃ n' v' w',
                n'.length = v.length ∧ v'.length = v.length ∧ w'.length = v.length ∧
                (leafStep F)^[t]
                  (encPair encBits encBits (G, BitString.lowBits v.length 0 ++ v ++ w)) =
                encPair encBits encBits (G, n' ++ v' ++ w') := by
              intro t
              induction t with
              | zero =>
                exact ⟨BitString.lowBits v.length 0, v, w, BitString.length_lowBits _ _, rfl,
                  hlen_w, rfl⟩
              | succ t iht =>
                rcases iht with ⟨n', v', w', hn', hv', hw', hteq⟩
                rw [Function.iterate_succ_apply', hteq,
                  leafStep_encPair F G n' v' w' (by omega) (by omega)]
                have hst := length_leafStepTrip F G n' v' w'
                exact ⟨_, _, _, hst.1.trans hn', hst.2.1.trans hv', hst.2.2.trans hw', rfl⟩
            rcases hgen (2 ^ v.length) with ⟨n', v', w', hn', hv', hw', heq'⟩
            rw [heq', (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
            simp [hn', hv', hw']; omega
          rw [hiter_len, show 3 * v.length / 3 = v.length by omega]
        | cons w2 rest2 =>
          have hne : (w :: w2 :: rest2).length ≠ 1 := by simp
          simp only [Option.isSome_some, Bool.true_and, Option.getD_some, hne, decide_false,
            Bool.false_eq_true, ↓reduceIte, iterFunc_encPair, Function.iterate_zero_apply,
            (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
            List.length_nil, Nat.zero_div, List.drop_zero, List.take_zero]
  · simp only [hpair, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true,
      iterFunc_encPair, Function.iterate_zero_apply,
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc, List.length_nil, Nat.zero_div,
      List.drop_zero, List.take_zero]

end Papers.arxiv_2112_11607

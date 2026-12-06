module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2107_09025.Defs
public import Papers.arxiv_2107_09025.PathsBounds

import Mathlib.Data.Finset.Sort

/-!
# Verified Backtracking Elimination for Path Spum Lower Bounds

Executable backtracking checker and soundness proof eliminating the remaining finite parameter pairs
`(n, a₁)` (`7 ≤ n ≤ 19`) in the proof of Theorem 3.5 of
Rupert Li, *"The spum and sum-diameter of graphs: labelings of sum graphs"* (`arXiv:2107.09025`).

## Main declarations

- `hasMem`, `adjTo`, `degIn`, `degList`: executable sum-degree model on sorted label lists.
- `deadOrTooManyLeaves`, `updDegs`, `searchLoop`, `checkPair`: mask-free incremental degree update,
  remaining-interval sum-pigeonhole pruning, and backtracking search over candidate vertex-label
  sets in `[a₁, 2n - 3]`.
- `checkPair_all_valid`: every `(n, a₁)` satisfying `validPairNat n a₁ = true` passes `checkPair`.
- `checkPair_false_of_labeling`: soundness theorem refuting any `1`-isolated `2n - 3` sum labeling
  of `SimpleGraph.pathGraph n` whenever `checkPair n a₁ = true`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2107_09025

/-! ### 1. Executable Sum-Degree Model and Backtracking Search -/

/-- Membership check in `List ℕ`. -/
def hasMem : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, y => decide (x = y) || hasMem xs y

/-- Boolean membership in `List ℕ` agrees with `· ∈ ·`. -/
lemma hasMem_iff_mem : ∀ (xs : List ℕ) (y : ℕ), hasMem xs y = true ↔ y ∈ xs
  | [], _ => by simp [hasMem]
  | x :: xs, y => by
    simp only [hasMem, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, hasMem_iff_mem xs y]
    exact ⟨fun h ↦ h.imp Eq.symm id, fun h ↦ h.imp Eq.symm id⟩

/-- Adjacency predicate in `insert b xs` for distinct elements `u, w ∈ xs`. -/
def adjTo (b : ℕ) (xs : List ℕ) (u w : ℕ) : Bool :=
  decide (w ≠ u) && (decide (u + w = b) || hasMem xs (u + w))

/-- Sum-degree of `u` inside `xs` with target set `insert b xs`. -/
def degIn (b : ℕ) (xs : List ℕ) (u : ℕ) : ℕ :=
  (xs.filter (adjTo b xs u)).length

/-- List of sum-degrees of elements in `pref`. -/
def degList (b : ℕ) (pref : List ℕ) : List ℕ :=
  pref.map (degIn b pref)

/-- Checks whether `pref` violates the remaining-interval sum-pigeonhole bound
(`maxV + u + 3 < nextV + 2 * rem + d`), has any dead (`deg = 0`) frozen vertex, or has more than
two frozen leaves (`deg = 1` with `b < u + nextV` and no `w ∈ pref` having `u + w ∈ [nextV, b)`). -/
def deadOrTooManyLeaves (b maxV nextV rem : ℕ) (pref : List ℕ) :
    List ℕ → List ℕ → ℕ → Bool
  | [], [], _ => false
  | u :: us, d :: ds, f1 =>
      if decide (maxV + u + 3 < nextV + 2 * rem + d) then true
      else if decide (d < 2) && decide (b < u + nextV) &&
          pref.all (fun w ↦ decide (w = u ∨ u + w < nextV ∨ b ≤ u + w)) then
        if d == 0 then true
        else if 2 ≤ f1 then true
        else deadOrTooManyLeaves b maxV nextV rem pref us ds (f1 + 1)
      else deadOrTooManyLeaves b maxV nextV rem pref us ds f1
  | _, _, _ => true

/-- Incremental degree update when appending `nextV` to `pref` (all elements of `pref` strictly
between `0` and `nextV`), returning `none` if any vertex degree would exceed `2`. -/
def updDegs (b nextV : ℕ) (pref : List ℕ) : List ℕ → List ℕ → ℕ → Option (List ℕ)
  | [], [], nd => if nd ≤ 2 then some [nd] else none
  | u :: us, d :: ds, nd =>
      let e1 := decide (u + nextV = b)
      let e2 := decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)
      let d' := d + (if e1 then 1 else 0) + (if e2 then 1 else 0)
      let nd' := nd + (if e1 then 1 else 0)
      if 2 < d' ∨ 2 < nd' then none
      else (updDegs b nextV pref us ds nd').map (d' :: ·)
  | _, _, _ => none

/-- Backtracking verifier proving no `1`-isolated `2n - 3` path labeling exists for `(n, a1)`. -/
def searchLoop (n b maxV : ℕ) : ℕ → List ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, pref, degs, nextV, rem =>
      if rem == 0 then
        !(degs.all (fun d ↦ decide (1 ≤ d ∧ d ≤ 2)) && decide (degs.sum = 2 * (n - 1)))
      else if maxV + 1 < nextV + rem then true
      else if deadOrTooManyLeaves b maxV nextV rem pref pref degs 0 then true
      else
        let skipOk :=
          if nextV + rem ≤ maxV then searchLoop n b maxV fuel pref degs (nextV + 1) rem
          else true
        if !skipOk then false
        else
          match updDegs b nextV pref pref degs 0 with
          | none => true
          | some ndegs =>
              searchLoop n b maxV fuel (pref ++ [nextV]) ndegs (nextV + 1) (rem - 1)

/-- Entry point for the verified backtracking check on `(n, a1)`. -/
def checkPair (n a1 : ℕ) : Bool :=
  let init := (List.range (a1 + 1)).map (fun i ↦ a1 + i)
  searchLoop n (a1 + 2 * n - 3) (2 * n - 3) (2 * n)
    init (List.replicate (a1 + 1) 0) (2 * a1 + 1) (n - (a1 + 1))

/-! ### 2. Exhaustive Verification of Valid Parameter Pairs -/

private lemma checkPair_b1 :
    [(7, 2), (7, 3), (8, 2), (8, 3), (9, 2), (9, 3), (9, 4)].all
      (fun p ↦ checkPair p.1 p.2) = true := by decide

private lemma checkPair_b2a :
    [(10, 2), (10, 3), (10, 4), (10, 5)].all (fun p ↦ checkPair p.1 p.2) = true := by decide

private lemma checkPair_b2b :
    [(11, 2), (11, 3), (11, 4)].all (fun p ↦ checkPair p.1 p.2) = true := by decide

private lemma checkPair_b3a :
    [(12, 2), (12, 4), (12, 5)].all (fun p ↦ checkPair p.1 p.2) = true := by decide

private lemma checkPair_b3b :
    [(12, 3), (13, 5)].all (fun p ↦ checkPair p.1 p.2) = true := by decide

private lemma checkPair_b4a :
    [(13, 2), (13, 4)].all (fun p ↦ checkPair p.1 p.2) = true := by decide

private lemma checkPair_13_3 : checkPair 13 3 = true := by decide

private lemma checkPair_b4b :
    [(14, 3), (14, 5)].all (fun p ↦ checkPair p.1 p.2) = true := by decide

private lemma checkPair_b5a :
    [(15, 5), (15, 6)].all (fun p ↦ checkPair p.1 p.2) = true := by decide

private lemma checkPair_b5b :
    [(16, 6), (17, 6)].all (fun p ↦ checkPair p.1 p.2) = true := by decide

private lemma checkPair_15_2 : checkPair 15 2 = true := by decide

private lemma checkPair_17_4 : checkPair 17 4 = true := by decide

private lemma checkPair_18_7 : checkPair 18 7 = true := by decide

private lemma checkPair_19_7 : checkPair 19 7 = true := by decide

private lemma validPairs_grid_lo :
    ((List.range 7).flatMap fun d ↦ (List.range (d + 2)).map fun k ↦ (d + 7, k + 2)).all
      (fun p ↦ !validPairNat p.1 p.2 ||
        decide (p ∈ [(7, 2), (7, 3), (8, 2), (8, 3), (9, 2), (9, 3), (9, 4)]) ||
        decide (p ∈ [(10, 2), (10, 3), (10, 4), (10, 5)]) ||
        decide (p ∈ [(11, 2), (11, 3), (11, 4)]) ||
        decide (p ∈ [(12, 2), (12, 4), (12, 5)]) ||
        decide (p ∈ [(12, 3), (13, 5)]) ||
        decide (p ∈ [(13, 2), (13, 4)]) ||
        decide (p = (13, 3))) = true := by decide

private lemma validPairs_grid_hi :
    ((List.range 6).flatMap fun d ↦ (List.range (d + 9)).map fun k ↦ (d + 14, k + 2)).all
      (fun p ↦ !validPairNat p.1 p.2 ||
        decide (p ∈ [(14, 3), (14, 5)]) ||
        decide (p ∈ [(15, 5), (15, 6)]) ||
        decide (p ∈ [(16, 6), (17, 6)]) ||
        decide (p = (15, 2)) || decide (p = (17, 4)) ||
        decide (p = (18, 7)) || decide (p = (19, 7))) = true := by decide

/-- Every arithmetic-progression-valid `(n, a₁)` pair passes the executable backtracking check. -/
lemma checkPair_all_valid {n a1 : ℕ} (hn7 : 7 ≤ n) (hn19 : n ≤ 19)
    (ha1 : 2 ≤ a1) (ha1_ub : a1 + 4 ≤ n) (hv : validPairNat n a1 = true) :
    checkPair n a1 = true := by
  by_cases hn14 : n < 14
  · have hmem : (n, a1) ∈ (List.range 7).flatMap
        (fun d ↦ (List.range (d + 2)).map fun k ↦ (d + 7, k + 2)) := by
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨n - 7, by omega, a1 - 2, by omega, by ext <;> dsimp <;> omega⟩
    have hp := List.all_eq_true.mp validPairs_grid_lo (n, a1) hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, or_assoc] at hp
    rcases hp with hbad | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · rw [hv] at hbad; cases hbad
    · exact List.all_eq_true.mp checkPair_b1 _ h1
    · exact List.all_eq_true.mp checkPair_b2a _ h2
    · exact List.all_eq_true.mp checkPair_b2b _ h3
    · exact List.all_eq_true.mp checkPair_b3a _ h4
    · exact List.all_eq_true.mp checkPair_b3b _ h5
    · exact List.all_eq_true.mp checkPair_b4a _ h6
    · cases h7; exact checkPair_13_3
  · have hmem : (n, a1) ∈ (List.range 6).flatMap
        (fun d ↦ (List.range (d + 9)).map fun k ↦ (d + 14, k + 2)) := by
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨n - 14, by omega, a1 - 2, by omega, by ext <;> dsimp <;> omega⟩
    have hp := List.all_eq_true.mp validPairs_grid_hi (n, a1) hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, or_assoc] at hp
    rcases hp with hbad | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · rw [hv] at hbad; cases hbad
    · exact List.all_eq_true.mp checkPair_b4b _ h1
    · exact List.all_eq_true.mp checkPair_b5a _ h2
    · exact List.all_eq_true.mp checkPair_b5b _ h3
    · cases h4; exact checkPair_15_2
    · cases h5; exact checkPair_17_4
    · cases h6; exact checkPair_18_7
    · cases h7; exact checkPair_19_7

/-! ### 3. Soundness of `updDegs`, `deadOrTooManyLeaves`, and `searchLoop` -/

private lemma adjTo_eq_true {b : ℕ} {xs : List ℕ} {u w : ℕ} :
    adjTo b xs u w = true ↔ w ≠ u ∧ (u + w = b ∨ u + w ∈ xs) := by
  simp [adjTo, hasMem_iff_mem]

private lemma degIn_mono {b : ℕ} {xs ys : List ℕ} (hsub : ∀ z ∈ xs, z ∈ ys)
    (hnd : xs.Nodup) (u : ℕ) : degIn b xs u ≤ degIn b ys u := by
  dsimp [degIn]
  have hsubF : ∀ w ∈ xs.filter (adjTo b xs u), w ∈ ys.filter (adjTo b ys u) := fun w hw ↦ by
    rw [List.mem_filter, adjTo_eq_true] at hw ⊢
    exact ⟨hsub w hw.1, hw.2.1, hw.2.2.imp id (hsub _)⟩
  exact List.Subperm.length_le (List.subperm_of_subset (hnd.filter _) hsubF)

private lemma degIn_append_singleton_eq {b nextV u : ℕ} {pref : List ℕ}
    (hnd : pref.Nodup) (hbd_p : ∀ z ∈ pref, 0 < z ∧ z < nextV) (hnot_b : nextV ≠ b)
    (hu : u ∈ pref) :
    degIn b (pref ++ [nextV]) u = degIn b pref u +
      (if decide (u + nextV = b) = true then 1 else 0) +
      (if (decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)) = true
        then 1 else 0) := by
  dsimp [degIn]; rw [List.filter_append, List.length_append]
  have hu_pos : 0 < u := (hbd_p u hu).1
  have hu_lt : u < nextV := (hbd_p u hu).2
  have hnot_mem : nextV ∉ pref := fun h ↦ Nat.lt_irrefl _ (hbd_p nextV h).2
  have hiff1 : adjTo b (pref ++ [nextV]) u nextV = decide (u + nextV = b) := by
    rw [Bool.eq_iff_iff, adjTo_eq_true, decide_eq_true_eq, List.mem_append]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun h2 ↦ ?_, fun h ↦ ⟨by omega, Or.inl h⟩⟩
    rcases h2 with hmem | heq
    · have := (hbd_p (u + nextV) hmem).2; omega
    · rw [List.mem_singleton] at heq; omega
  have hlen2 : ([nextV].filter (adjTo b (pref ++ [nextV]) u)).length =
      if decide (u + nextV = b) = true then 1 else 0 := by
    rw [List.filter_cons, List.filter_nil, hiff1]; split_ifs <;> simp
  rw [hlen2]
  by_cases hc2 : (decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)) = true
  · simp only [hc2, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hasMem_iff_mem] at hc2
    have hperm : (pref.filter (adjTo b (pref ++ [nextV]) u)).Perm
        ((nextV - u) :: pref.filter (adjTo b pref u)) := by
      refine List.perm_ext_iff_of_nodup (hnd.filter _) (List.nodup_cons.mpr ⟨?_, hnd.filter _⟩)
        |>.mpr fun w ↦ ?_
      · simp only [List.mem_filter, adjTo_eq_true]
        rintro ⟨_, _, hsum⟩
        have heq : u + (nextV - u) = nextV := by omega
        rcases hsum with h1 | h2
        · omega
        · rw [heq] at h2; exact hnot_mem h2
      · simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
          adjTo_eq_true, List.mem_append]
        constructor
        · rintro ⟨hw_p, hwu, hsum⟩
          by_cases hweq : w = nextV - u
          · exact Or.inl hweq
          · exact Or.inr ⟨hw_p, hwu, hsum.imp id fun h2 ↦ h2.resolve_right (by omega)⟩
        · rintro (rfl | ⟨hw_p, hwu, hsum⟩)
          · refine ⟨hc2.2, ?_, Or.inr (Or.inr (by omega))⟩
            by_contra heq; omega
          · exact ⟨hw_p, hwu, hsum.imp id Or.inl⟩
    rw [hperm.length_eq, List.length_cons]; omega
  · simp only [hc2, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hfilt_eq : pref.filter (adjTo b (pref ++ [nextV]) u) = pref.filter (adjTo b pref u) :=
      List.filter_congr fun w hw_p ↦ by
        rw [Bool.eq_iff_iff, adjTo_eq_true, adjTo_eq_true, List.mem_append]
        refine ⟨fun ⟨hwu, hsum⟩ ↦ ⟨hwu, hsum.imp id fun h2 ↦ h2.resolve_right fun heq ↦ ?_⟩,
          fun ⟨hwu, hsum⟩ ↦ ⟨hwu, hsum.imp id Or.inl⟩⟩
        rw [List.mem_singleton] at heq
        have htrue :
            (decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, hasMem_iff_mem]
          refine ⟨⟨hu_lt, by omega⟩, ?_⟩
          have : nextV - u = w := by omega
          rwa [this]
        exact absurd htrue hc2
    rw [hfilt_eq]

private lemma updDegs_spec {b nextV : ℕ} {pref : List ℕ}
    (hnd : pref.Nodup) (hbd_p : ∀ z ∈ pref, 0 < z ∧ z < nextV) (hnot_b : nextV ≠ b) :
    ∀ (seen us ds : List ℕ) (nd : ℕ),
      pref = seen ++ us →
      ds = us.map (degIn b pref) →
      nd = (seen.filter (adjTo b (pref ++ [nextV]) nextV)).length →
      (∀ res, updDegs b nextV pref us ds nd = some res →
        res = (us ++ [nextV]).map (degIn b (pref ++ [nextV])) ∧ ∀ d ∈ res, d ≤ 2) ∧
      (updDegs b nextV pref us ds nd = none →
        ∃ u ∈ pref ++ [nextV], 2 < degIn b (pref ++ [nextV]) u)
  | seen, [], ds, nd, hpref, hds, hnd_eq => by
    simp only [List.map_nil] at hds; subst hds
    rw [List.append_nil] at hpref; subst hpref
    have hnd_self : nd = degIn b (pref ++ [nextV]) nextV := by
      rw [hnd_eq]; dsimp [degIn]; rw [List.filter_append, List.length_append]
      have hself_f : [nextV].filter (adjTo b (pref ++ [nextV]) nextV) = [] := by
        rw [List.filter_cons, List.filter_nil]; simp [adjTo]
      rw [hself_f, List.length_nil, add_zero]
    dsimp [updDegs]; constructor
    · intro res hres
      by_cases hle : nd ≤ 2
      · simp only [hle, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        exact ⟨by simp [hnd_self], fun x hx ↦ by simp only [List.mem_singleton] at hx; omega⟩
      · simp only [hle, ↓reduceIte] at hres; cases hres
    · intro hnone
      by_cases hle : nd ≤ 2
      · simp only [hle, ↓reduceIte] at hnone; cases hnone
      · exact ⟨nextV, by simp, by omega⟩
  | seen, u :: us, [], _, _, hds, _ => by simp at hds
  | seen, u :: us, d :: ds, nd, hpref, hds, hnd_eq => by
    simp only [List.map_cons, List.cons.injEq] at hds
    have hu_pref : u ∈ pref := by rw [hpref]; simp
    have hu_pos : 0 < u := (hbd_p u hu_pref).1
    have hu_lt : u < nextV := (hbd_p u hu_pref).2
    have hd'_eq : d +
        (if decide (u + nextV = b) = true then 1 else 0) +
        (if (decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)) = true
          then 1 else 0) =
        degIn b (pref ++ [nextV]) u := by
      rw [hds.1]
      exact (degIn_append_singleton_eq hnd hbd_p hnot_b hu_pref).symm
    have hadj_nu : adjTo b (pref ++ [nextV]) nextV u = decide (u + nextV = b) := by
      rw [Bool.eq_iff_iff, adjTo_eq_true, decide_eq_true_eq, List.mem_append, Nat.add_comm nextV u]
      refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun h2 ↦ ?_, fun h ↦ ⟨by omega, Or.inl h⟩⟩
      rcases h2 with hmem | heq
      · have := (hbd_p (u + nextV) hmem).2; omega
      · rw [List.mem_singleton] at heq; omega
    have hnd'_eq : nd + (if decide (u + nextV = b) = true then 1 else 0) =
        ((seen ++ [u]).filter (adjTo b (pref ++ [nextV]) nextV)).length := by
      rw [hnd_eq, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, hadj_nu]
      split_ifs <;> simp
    have hseen_u_nd : (seen ++ [u]).Nodup := by
      have hnd1 := hpref ▸ hnd
      rw [List.nodup_append] at hnd1
      exact List.nodup_append.mpr ⟨hnd1.1, List.nodup_singleton u, fun z hz1 w hw2 ↦ by
        rw [List.mem_singleton.mp hw2]; exact fun hzu ↦ hnd1.2.2 z hz1 u (by simp) hzu⟩
    have hnd'_le : ((seen ++ [u]).filter (adjTo b (pref ++ [nextV]) nextV)).length ≤
        degIn b (pref ++ [nextV]) nextV := by
      dsimp [degIn]
      refine List.Subperm.length_le (List.subperm_of_subset (hseen_u_nd.filter _) fun z hz ↦ ?_)
      rw [List.mem_filter] at hz ⊢
      refine ⟨?_, hz.2⟩
      rcases List.mem_append.mp hz.1 with h1 | h2
      · exact List.mem_append_left _ (hpref ▸ List.mem_append_left _ h1)
      · rw [List.mem_singleton.mp h2]; exact List.mem_append_left _ hu_pref
    have ih := updDegs_spec hnd hbd_p hnot_b (seen ++ [u]) us ds
      (nd + (if decide (u + nextV = b) = true then 1 else 0))
      (by simpa [List.append_assoc] using hpref) hds.2 hnd'_eq
    dsimp only [updDegs]
    by_cases hgt : 2 <
        d + (if decide (u + nextV = b) = true then 1 else 0) +
          (if (decide (u < nextV ∧ u + u ≠ nextV) && hasMem pref (nextV - u)) = true
            then 1 else 0) ∨
        2 < nd + (if decide (u + nextV = b) = true then 1 else 0)
    · simp only [hgt, ↓reduceIte]
      constructor
      · rintro _ ⟨⟩
      · intro _
        rcases hgt with hgt1 | hgt2
        · exact ⟨u, List.mem_append_left _ hu_pref, by omega⟩
        · exact ⟨nextV, by simp, by omega⟩
    · simp only [hgt, ↓reduceIte, Option.map_eq_some_iff, Option.map_eq_none_iff]
      refine ⟨?_, ih.2⟩
      rintro res ⟨tailRes, hsome, rfl⟩
      obtain ⟨ht_eq, ht_le⟩ := ih.1 tailRes hsome
      refine ⟨by simp only [List.cons_append, List.map_cons, hd'_eq, ht_eq], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact ht_le x hx'

private lemma deadOrTooManyLeaves_spec {b maxV nextV rem : ℕ} {pref : List ℕ} :
    ∀ (us : List ℕ) (ds : List ℕ) (f1 : ℕ),
      f1 ≤ 2 →
      deadOrTooManyLeaves b maxV nextV rem pref us ds f1 = true →
      ds = us.map (degIn b pref) →
      (∃ u ∈ us, maxV + u + 3 < nextV + 2 * rem + degIn b pref u) ∨
      (∃ u ∈ us, degIn b pref u = 0 ∧ b < u + nextV ∧
        ∀ w ∈ pref, w = u ∨ u + w < nextV ∨ b ≤ u + w) ∨
      (∃ L1 : List ℕ, L1.Sublist us ∧ f1 + L1.length = 3 ∧
        ∀ u ∈ L1, degIn b pref u = 1 ∧ b < u + nextV ∧
          ∀ w ∈ pref, w = u ∨ u + w < nextV ∨ b ≤ u + w)
  | [], [], _, _, h, _ => by simp [deadOrTooManyLeaves] at h
  | [], _ :: _, _, _, _, hds => by simp at hds
  | _ :: _, [], _, _, _, hds => by simp at hds
  | u :: us, d :: ds, f1, hf1_le, h, hds => by
    simp only [List.map_cons, List.cons.injEq] at hds
    dsimp only [deadOrTooManyLeaves] at h
    by_cases hph : decide (maxV + u + 3 < nextV + 2 * rem + d) = true
    · rw [decide_eq_true_eq, hds.1] at hph
      exact Or.inl ⟨u, List.mem_cons_self, hph⟩
    simp only [hph, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hfrz : (decide (d < 2) && decide (b < u + nextV) &&
        pref.all (fun w ↦ decide (w = u ∨ u + w < nextV ∨ b ≤ u + w))) = true
    · simp only [hfrz, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfrz
      cases hd0 : (d == 0)
      · simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h
        have hd_ne : d ≠ 0 := beq_eq_false_iff_ne.mp hd0
        have hd1 : d = 1 := by have := hfrz.1.1; omega
        by_cases hf1 : 2 ≤ f1
        · exact Or.inr (Or.inr ⟨[u], List.Sublist.cons_cons u (List.nil_sublist us),
            by simp only [List.length_singleton]; omega,
            fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact ⟨hds.1 ▸ hd1, hfrz.1.2, hfrz.2⟩⟩)
        · simp only [hf1, ↓reduceIte] at h
          rcases deadOrTooManyLeaves_spec us ds (f1 + 1) (by omega) h hds.2 with
            ⟨w, hw, hphw⟩ | ⟨w, hw, hdw, hwgt, hwall⟩ | ⟨L1, hsub, hlen, hall⟩
          · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, hphw⟩
          · exact Or.inr (Or.inl ⟨w, List.mem_cons_of_mem _ hw, hdw, hwgt, hwall⟩)
          · refine Or.inr (Or.inr ⟨u :: L1, List.Sublist.cons_cons u hsub,
              by simp only [List.length_cons]; omega, fun z hz ↦ ?_⟩)
            rcases List.mem_cons.mp hz with rfl | hzL
            · exact ⟨hds.1 ▸ hd1, hfrz.1.2, hfrz.2⟩
            · exact hall z hzL
      · have hd_eq : d = 0 := beq_iff_eq.mp hd0
        exact Or.inr (Or.inl ⟨u, List.mem_cons_self, hds.1 ▸ hd_eq, hfrz.1.2, hfrz.2⟩)
    · simp only [hfrz, Bool.false_eq_true, ↓reduceIte] at h
      rcases deadOrTooManyLeaves_spec us ds f1 hf1_le h hds.2 with
        ⟨w, hw, hphw⟩ | ⟨w, hw, hdw, hwgt, hwall⟩ | ⟨L1, hsub, hlen, hall⟩
      · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, hphw⟩
      · exact Or.inr (Or.inl ⟨w, List.mem_cons_of_mem _ hw, hdw, hwgt, hwall⟩)
      · exact Or.inr (Or.inr ⟨L1, List.Sublist.cons u hsub, hlen, hall⟩)

private lemma tail_pigeonhole_bound {b maxV nextV u : ℕ} {pref tail : List ℕ}
    (hnext : nextV ≤ maxV + 1) (hpw_p : pref.Pairwise (· < ·)) (hpw_t : tail.Pairwise (· < ·))
    (hbd_p : ∀ z ∈ pref, 0 < z ∧ z < nextV) (hbd_t : ∀ w ∈ tail, nextV ≤ w ∧ w ≤ maxV)
    (hu : u ∈ pref) (hdeg_u : degIn b (pref ++ tail) u ≤ 2) :
    nextV + 2 * tail.length + degIn b pref u ≤ maxV + u + 3 := by
  have hp_nd : pref.Nodup := hpw_p.imp ne_of_lt
  have ht_nd : tail.Nodup := hpw_t.imp ne_of_lt
  have hxs_pw : (pref ++ tail).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨hpw_p, hpw_t, fun x hx y hy ↦
      lt_of_lt_of_le (hbd_p x hx).2 (hbd_t y hy).1⟩
  have hxs_nd : (pref ++ tail).Nodup := hxs_pw.imp ne_of_lt
  have hu_pos : 0 < u := (hbd_p u hu).1
  have hu_lt : u < nextV := (hbd_p u hu).2
  let St : Finset ℕ := tail.toFinset
  have hSt_card : St.card = tail.length := List.toFinset_card_of_nodup ht_nd
  let P : Finset ℕ := St.filter (fun w ↦ u + w ∈ St)
  let Q : Finset ℕ := St.filter (fun w ↦ u + w ∉ St)
  have hPQ : P.card + Q.card = tail.length := by
    rw [← hSt_card, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hw : u + w ∈ St <;> simp [hw]
  let Np : Finset ℕ := (pref.filter (adjTo b pref u)).toFinset
  have hNp_card : Np.card = degIn b pref u := List.toFinset_card_of_nodup (hp_nd.filter _)
  have hdisj_NP : Disjoint Np P := Finset.disjoint_left.mpr fun w hwN hwP ↦ by
    have h1 := (hbd_p w (List.mem_of_mem_filter (List.mem_toFinset.mp hwN))).2
    have h2 := (hbd_t w (List.mem_toFinset.mp (Finset.mem_filter.mp hwP).1)).1
    omega
  have hsub_NP : Np ∪ P ⊆ ((pref ++ tail).filter (adjTo b (pref ++ tail) u)).toFinset :=
    fun w hw ↦ by
      rw [List.mem_toFinset, List.mem_filter, adjTo_eq_true]
      rcases Finset.mem_union.mp hw with hwN | hwP
      · rw [List.mem_toFinset, List.mem_filter, adjTo_eq_true] at hwN
        exact ⟨List.mem_append_left _ hwN.1, hwN.2.1,
          hwN.2.2.imp id (List.mem_append_left _)⟩
      · obtain ⟨hwSt, hsumSt⟩ := Finset.mem_filter.mp hwP
        have hwt : w ∈ tail := List.mem_toFinset.mp hwSt
        have hsumt : u + w ∈ tail := List.mem_toFinset.mp hsumSt
        have hw_ge := (hbd_t w hwt).1
        exact ⟨List.mem_append_right _ hwt, by omega, Or.inr (List.mem_append_right _ hsumt)⟩
  have hNP_le : degIn b pref u + P.card ≤ 2 := by
    rw [← hNp_card, ← Finset.card_union_of_disjoint hdisj_NP]
    have hcard_xs :
        ((pref ++ tail).filter (adjTo b (pref ++ tail) u)).toFinset.card =
          degIn b (pref ++ tail) u :=
      List.toFinset_card_of_nodup (hxs_nd.filter _)
    exact (Finset.card_le_card hsub_NP).trans (hcard_xs.trans_le hdeg_u)
  let Q' : Finset ℕ := Q.image (fun w ↦ u + w)
  have hQ'_card : Q'.card = Q.card :=
    Finset.card_image_of_injective Q (fun _ _ h ↦ by omega)
  have hdisj_SQ : Disjoint St Q' := Finset.disjoint_left.mpr fun x hxS hxQ ↦ by
    obtain ⟨w, hwQ, rfl⟩ := Finset.mem_image.mp hxQ
    exact (Finset.mem_filter.mp hwQ).2 hxS
  have hsub_SQ : St ∪ Q' ⊆ Finset.Icc nextV (maxV + u) := fun x hx ↦ by
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hx with hxS | hxQ
    · have hbd := hbd_t x (List.mem_toFinset.mp hxS); omega
    · obtain ⟨w, hwQ, rfl⟩ := Finset.mem_image.mp hxQ
      have hbd := hbd_t w (List.mem_toFinset.mp (Finset.mem_filter.mp hwQ).1); omega
  have hSQ_le : tail.length + Q.card ≤ maxV + u + 1 - nextV := by
    rw [← hSt_card, ← hQ'_card, ← Finset.card_union_of_disjoint hdisj_SQ]
    exact (Finset.card_le_card hsub_SQ).trans_eq (Nat.card_Icc nextV (maxV + u))
  omega

private lemma sum_deg_le_of_sublist_deg1 {f : ℕ → ℕ} :
    ∀ {xs L1 : List ℕ}, (∀ u ∈ xs, f u ≤ 2) → L1.Sublist xs → (∀ u ∈ L1, f u = 1) →
      (xs.map f).sum + L1.length ≤ 2 * xs.length
  | [], [], _, _, _ => by simp
  | [], u :: _, _, hsub, _ => by cases hsub
  | x :: xs, [], hub, _, _ => by
    simp only [List.map_cons, List.sum_cons, List.length_nil, List.length_cons, add_zero]
    have hx := hub x (by simp)
    have hrec := sum_deg_le_of_sublist_deg1 (fun z hz ↦ hub z (List.mem_cons_of_mem _ hz))
      (List.nil_sublist xs) (by simp)
    simp at hrec; omega
  | x :: xs, u :: us, hub, hsub, h1 => by
    cases hsub with
    | cons _ hsub' =>
      simp only [List.map_cons, List.sum_cons, List.length_cons] at *
      have hx := hub x (by simp)
      have hrec := sum_deg_le_of_sublist_deg1 (fun z hz ↦ hub z (List.mem_cons_of_mem _ hz))
        hsub' h1
      simp only [List.length_cons] at hrec
      omega
    | cons_cons _ hsub' =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := h1 x (by simp)
      have hrec := sum_deg_le_of_sublist_deg1 (fun z hz ↦ hub z (List.mem_cons_of_mem _ hz))
        hsub' (fun z hz ↦ h1 z (List.mem_cons_of_mem _ hz))
      omega

private lemma tail_length_le_of_pairwise_lt {maxV : ℕ} :
    ∀ (tail : List ℕ) (nextV : ℕ), nextV ≤ maxV + 1 → tail.Pairwise (· < ·) →
      (∀ w ∈ tail, nextV ≤ w ∧ w ≤ maxV) → nextV + tail.length ≤ maxV + 1
  | [], _, h0, _, _ => by simp; omega
  | w :: ws, nextV, _, hpw, hbd => by
    rw [List.pairwise_cons] at hpw
    have hw := hbd w (by simp)
    have hrec := tail_length_le_of_pairwise_lt ws (w + 1) (by omega) hpw.2 fun z hz ↦
      ⟨by have := hpw.1 z hz; omega, (hbd z (List.mem_cons_of_mem _ hz)).2⟩
    simp only [List.length_cons]; omega

private lemma searchLoop_sound {n b maxV : ℕ} (hmax_lt_b : maxV < b) :
    ∀ (fuel : ℕ) (pref degs : List ℕ) (nextV rem : ℕ) (tail : List ℕ),
      searchLoop n b maxV fuel pref degs nextV rem = true →
      nextV ≤ maxV + 1 →
      maxV + 2 ≤ nextV + fuel →
      degs = degList b pref →
      pref ≠ [] →
      pref.Pairwise (· < ·) →
      (∀ u ∈ pref, 0 < u ∧ u < nextV) →
      tail.Pairwise (· < ·) →
      tail.length = rem →
      (∀ w ∈ tail, nextV ≤ w ∧ w ≤ maxV) →
      (∀ u ∈ pref ++ tail, 1 ≤ degIn b (pref ++ tail) u ∧ degIn b (pref ++ tail) u ≤ 2) →
      (degList b (pref ++ tail)).sum = 2 * (n - 1) →
      (∀ u ∈ pref ++ tail, ∀ w ∈ pref ++ tail, u ≠ w →
        u + w = b ∨ u + w ∈ pref ++ tail → u + w ≤ b) →
      (pref ++ tail).length = n →
      False
  | 0, _, _, nextV, _, _, _, hnext, hfuel, _, _, _, _, _, _, _, _, _, _, _ => by
    simp at hfuel; omega
  | fuel + 1, pref, degs, nextV, rem, tail, hloop, hnext, hfuel, hdegs, hp_ne,
      hpw_p, hbd_p, hpw_t, hlen_t, hbd_t, hdeg_xs, hsum_xs, hmax_xs, hlen_n => by
    have hxs_pw : (pref ++ tail).Pairwise (· < ·) :=
      List.pairwise_append.mpr ⟨hpw_p, hpw_t, fun u hu w hw ↦ by
        have := (hbd_p u hu).2; have := (hbd_t w hw).1; omega⟩
    have hxs_nd : (pref ++ tail).Nodup := hxs_pw.imp (fun h ↦ ne_of_lt h)
    have hp_nd : pref.Nodup := (List.nodup_append.mp hxs_nd).1
    have pickStep :
        (match updDegs b nextV pref pref degs 0 with
         | none => true
         | some ndegs =>
             searchLoop n b maxV fuel (pref ++ [nextV]) ndegs (nextV + 1) (rem - 1)) = true →
        ∀ w₀ ws, tail = w₀ :: ws → w₀ = nextV → False := by
      intro hbranch w₀ ws htail heq_w₀
      subst htail; subst heq_w₀
      have hw₀_max : w₀ ≤ maxV := (hbd_t w₀ (by simp)).2
      have hupd := updDegs_spec hp_nd hbd_p (by omega) [] pref degs 0 rfl hdegs rfl
      have heq_assoc : pref ++ w₀ :: ws = (pref ++ [w₀]) ++ ws := by simp
      rw [heq_assoc] at hxs_nd hdeg_xs hsum_xs hmax_xs hlen_n
      cases hres : updDegs b w₀ pref pref degs 0 with
      | none =>
        obtain ⟨u, hu, hgt2⟩ := hupd.2 hres
        have hle2 := (degIn_mono (fun z hz ↦ List.mem_append_left _ hz)
          (List.nodup_append.mp hxs_nd).1 u).trans (hdeg_xs u (List.mem_append_left _ hu)).2
        omega
      | some ndegs =>
        rw [hres] at hbranch
        obtain ⟨hndegs_eq, _⟩ := hupd.1 ndegs hres
        have hp'_pw : (pref ++ [w₀]).Pairwise (· < ·) :=
          List.pairwise_append.mpr ⟨hpw_p, List.pairwise_singleton _ _, fun u hu z hz ↦ by
            rw [List.mem_singleton.mp hz]; exact (hbd_p u hu).2⟩
        rw [List.pairwise_cons] at hpw_t
        have hrem_sub : ws.length = rem - 1 := by rw [List.length_cons] at hlen_t; omega
        exact searchLoop_sound hmax_lt_b fuel (pref ++ [w₀]) ndegs (w₀ + 1)
          (rem - 1) ws hbranch (by omega) (by omega) hndegs_eq (by simp) hp'_pw
          (fun u hu ↦ by
            rcases List.mem_append.mp hu with h1 | h2
            · exact ⟨(hbd_p u h1).1, by have := (hbd_p u h1).2; omega⟩
            · rw [List.mem_singleton.mp h2]
              cases pref with
              | nil => exact absurd rfl hp_ne
              | cons x _ =>
                have := (hbd_p x (by simp)).1; have := (hbd_p x (by simp)).2
                exact ⟨by omega, by omega⟩)
          hpw_t.2 hrem_sub
          (fun z hz ↦ ⟨by have := hpw_t.1 z hz; omega, (hbd_t z (List.mem_cons_of_mem _ hz)).2⟩)
          hdeg_xs hsum_xs hmax_xs hlen_n
    dsimp [searchLoop] at hloop
    by_cases hrem0 : (rem == 0) = true
    · simp only [hrem0, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
        List.all_eq_false, decide_eq_false_iff_not] at hloop
      simp only [beq_iff_eq] at hrem0; subst hrem0
      have hnil : tail = [] := List.length_eq_zero_iff.mp hlen_t
      subst hnil; simp only [List.append_nil] at hdeg_xs hsum_xs
      rcases hloop with ⟨d, hd, hbad⟩ | hbad
      · rw [hdegs, degList, List.mem_map] at hd; obtain ⟨u, hu, rfl⟩ := hd
        simp only [decide_eq_true_eq, not_and_or, not_le] at hbad
        have := hdeg_xs u hu; omega
      · rw [hdegs] at hbad; exact hbad hsum_xs
    simp only [hrem0, Bool.false_eq_true, ↓reduceIte] at hloop
    by_cases hcnt : maxV + 1 < nextV + rem
    · have hlen := tail_length_le_of_pairwise_lt tail nextV hnext hpw_t hbd_t
      omega
    simp only [hcnt, ↓reduceIte] at hloop
    have hfrozen_eq : ∀ u ∈ pref, b < u + nextV →
        (∀ w ∈ pref, w = u ∨ u + w < nextV ∨ b ≤ u + w) →
        degIn b (pref ++ tail) u = degIn b pref u := fun u hu_p hgt hall ↦ by
      have hsub_back : ∀ w ∈ (pref ++ tail).filter (adjTo b (pref ++ tail) u),
          w ∈ pref.filter (adjTo b pref u) := fun w hw ↦ by
        rw [List.mem_filter, adjTo_eq_true] at hw ⊢
        obtain ⟨hw_xs, hne_uw, hadj_uw⟩ := hw
        have hle_b := hmax_xs u (List.mem_append_left _ hu_p) w hw_xs (Ne.symm hne_uw) hadj_uw
        rcases List.mem_append.mp hw_xs with hw_p | hw_t
        · refine ⟨hw_p, hne_uw, ?_⟩
          rcases hadj_uw with h1 | h2
          · exact Or.inl h1
          · rcases List.mem_append.mp h2 with h2p | h2t
            · exact Or.inr h2p
            · exfalso; have := hbd_t (u + w) h2t
              rcases hall w hw_p with rfl | hlt | hge
              · exact hne_uw rfl
              · omega
              · omega
        · exfalso; have := (hbd_t w hw_t).1; omega
      exact le_antisymm
        (List.Subperm.length_le (List.subperm_of_subset (hxs_nd.filter _) hsub_back))
        (degIn_mono (fun z hz ↦ List.mem_append_left _ hz) hp_nd u)
    by_cases hdead : deadOrTooManyLeaves b maxV nextV rem pref pref degs 0 = true
    · rcases deadOrTooManyLeaves_spec pref degs 0 (by omega) hdead hdegs with
        ⟨u, hu_p, hph⟩ | ⟨u, hu_p, hdu0, hgt, hall⟩ | ⟨L1, hsub_p, hlen_L1, hall⟩
      · have hph_le := tail_pigeonhole_bound hnext hpw_p hpw_t hbd_p hbd_t hu_p
          (hdeg_xs u (List.mem_append_left _ hu_p)).2
        omega
      · have hfeq := hfrozen_eq u hu_p hgt hall
        have hpos_deg := (hdeg_xs u (List.mem_append_left _ hu_p)).1
        omega
      · have hsub_xs : L1.Sublist (pref ++ tail) :=
          hsub_p.trans (List.sublist_append_left pref tail)
        have hsum_le := sum_deg_le_of_sublist_deg1 (f := degIn b (pref ++ tail))
          (fun u hu ↦ (hdeg_xs u hu).2) hsub_xs fun u hu ↦ by
            obtain ⟨hd1, hgt, hall_w⟩ := hall u hu
            rw [hfrozen_eq u (hsub_p.mem hu) hgt hall_w, hd1]
        dsimp [degList] at hsum_xs
        omega
    simp only [hdead, Bool.false_eq_true, ↓reduceIte] at hloop
    set skipOk :=
      if nextV + rem ≤ maxV then searchLoop n b maxV fuel pref degs (nextV + 1) rem
      else true
    have hskip_true : skipOk = true := by revert hloop; cases skipOk <;> simp
    have hmatch_true :
        (match updDegs b nextV pref pref degs 0 with
         | none => true
         | some ndegs =>
             searchLoop n b maxV fuel (pref ++ [nextV]) ndegs
               (nextV + 1) (rem - 1)) = true := by revert hloop; cases skipOk <;> simp
    cases tail with
    | nil => rw [List.length_nil] at hlen_t; simp only [beq_iff_eq] at hrem0; omega
    | cons w₀ ws =>
      have hw₀ := hbd_t w₀ (by simp)
      by_cases hlt_w₀ : nextV < w₀
      · have hbd_t' : ∀ z ∈ w₀ :: ws, nextV + 1 ≤ z ∧ z ≤ maxV := fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact ⟨by omega, hw₀.2⟩
          · rw [List.pairwise_cons] at hpw_t
            have := hpw_t.1 z hzs; exact ⟨by omega, (hbd_t z (List.mem_cons_of_mem _ hzs)).2⟩
        have hlen_ok : nextV + rem ≤ maxV := by
          have h1 := tail_length_le_of_pairwise_lt (w₀ :: ws) (nextV + 1) (by omega) hpw_t hbd_t'
          omega
        have hskip' : searchLoop n b maxV fuel pref degs (nextV + 1) rem = true := by
          dsimp [skipOk] at hskip_true
          simp only [hlen_ok, ↓reduceIte] at hskip_true
          exact hskip_true
        exact searchLoop_sound hmax_lt_b fuel pref degs (nextV + 1) rem (w₀ :: ws)
          hskip' (by omega) (by omega) hdegs hp_ne hpw_p
          (fun u hu ↦ ⟨(hbd_p u hu).1, by have := (hbd_p u hu).2; omega⟩)
          hpw_t hlen_t hbd_t' hdeg_xs hsum_xs hmax_xs hlen_n
      · exact pickStep hmatch_true w₀ ws rfl (by omega)

/-- Soundness of `checkPair`: if `checkPair n a1 = true`, no `1`-isolated sum labeling of
`SimpleGraph.pathGraph n` can have vertex labels `S` with `[a₁, 2a₁] ⊆ S ⊆ [a₁, 2n - 3]` and
isolated label `a₁ + 2n - 3`. -/
lemma checkPair_false_of_labeling {n a1 : ℕ} (hn7 : 7 ≤ n) (ha1 : 2 ≤ a1)
    (ha1_3 : 3 * a1 ≤ 2 * n - 5) (hchk : checkPair n a1 = true) {L : Finset ℤ}
    (e : addIsolated (SimpleGraph.pathGraph n) 1 ≃g inducedSumGraph L) :
    let S := vertexLabels e
    Finset.Icc (a1 : ℤ) (2 * a1) ⊆ S → S ⊆ Finset.Icc (a1 : ℤ) (2 * n - 3) →
    L = insert ((a1 : ℤ) + 2 * n - 3) S → S.card = n → False := by
  classical
  intro S hIcc hS_sub hL_eq hcardS
  let b : ℕ := a1 + 2 * n - 3
  let init : List ℕ := (List.range (a1 + 1)).map (fun i ↦ a1 + i)
  let S_hi : Finset ℤ := S \ Finset.Icc (a1 : ℤ) (2 * a1)
  let tail : List ℕ := (S_hi.image Int.toNat).sort (· ≤ ·)
  have hS_nonneg : ∀ x ∈ S, (0 : ℤ) ≤ x := fun x hx ↦ by
    have := (Finset.mem_Icc.mp (hS_sub hx)).1; omega
  have hS_hi_card : S_hi.card = n - (a1 + 1) := by
    have hc := Finset.card_sdiff_add_card_eq_card hIcc
    change S_hi.card + (Finset.Icc (a1 : ℤ) (2 * a1)).card = S.card at hc
    rw [Int.card_Icc, hcardS] at hc; omega
  have hS_hi_inj : Set.InjOn Int.toNat (S_hi : Set ℤ) := fun x hx y hy hxy ↦ by
    have hx0 := hS_nonneg x (Finset.mem_sdiff.mp hx).1
    have hy0 := hS_nonneg y (Finset.mem_sdiff.mp hy).1
    omega
  have htail_len : tail.length = n - (a1 + 1) := by
    rw [Finset.length_sort, Finset.card_image_of_injOn hS_hi_inj, hS_hi_card]
  have hmem_xs : ∀ x : ℕ, x ∈ init ++ tail ↔ (x : ℤ) ∈ S := fun x ↦ by
    rw [List.mem_append]
    dsimp only [init, tail, S_hi]
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_image, List.mem_range]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨z, hz, hzx⟩)
      · exact hIcc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · have hzS := (Finset.mem_sdiff.mp hz).1
        have hz0 := hS_nonneg z hzS
        have hcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
        rw [hzx] at hcast; rwa [hcast]
    · intro hxS; by_cases hx2 : (x : ℤ) ≤ 2 * (a1 : ℤ)
      · have hx1 := (Finset.mem_Icc.mp (hS_sub hxS)).1
        exact Or.inl ⟨x - a1, by omega, by omega⟩
      · refine Or.inr ⟨(x : ℤ), Finset.mem_sdiff.mpr ⟨hxS, fun h ↦ hx2 (Finset.mem_Icc.mp h).2⟩, ?_⟩
        exact Int.toNat_natCast x
  have hxs_pw : (init ++ tail).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp [init]; omega
    · exact (((S_hi.image Int.toNat).pairwise_sort (· ≤ ·)).and
        ((S_hi.image Int.toNat).sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
    · intro u hu w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu; rw [List.mem_range] at hi
      rw [Finset.mem_sort, Finset.mem_image] at hw; obtain ⟨z, hz, rfl⟩ := hw
      rw [Finset.mem_sdiff, Finset.mem_Icc] at hz
      have hz_lb := (Finset.mem_Icc.mp (hS_sub hz.1)).1
      omega
  have hxs_nd : (init ++ tail).Nodup := hxs_pw.imp fun h ↦ ne_of_lt h
  have hxs_perm : ((init ++ tail).map (Nat.cast : ℕ → ℤ)).Perm S.toList := by
    refine List.perm_ext_iff_of_nodup
      (hxs_nd.map fun _ _ h ↦ Nat.cast_injective h) (Finset.nodup_toList S) |>.mpr fun z ↦ ?_
    rw [List.mem_map, Finset.mem_toList]; constructor
    · rintro ⟨x, hx, rfl⟩; exact (hmem_xs x).mp hx
    · intro hz; have hz0 := hS_nonneg z hz
      have hcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
      exact ⟨z.toNat, (hmem_xs _).mpr (hcast.symm ▸ hz), hcast⟩
  have hbZ : (b : ℤ) = (a1 : ℤ) + 2 * n - 3 := by dsimp [b]; omega
  have hdeg_xs_eq : ∀ u ∈ init ++ tail, degIn b (init ++ tail) u =
      (S.filter fun y ↦ y ≠ (u : ℤ) ∧
        ((u : ℤ) + y = (a1 : ℤ) + 2 * n - 3 ∨ (u : ℤ) + y ∈ S)).card :=
    fun u _ ↦ by
      have hperm_f : ((init ++ tail).filter (adjTo b (init ++ tail) u)).Perm
          ((S.filter fun y ↦ y ≠ (u : ℤ) ∧
            ((u : ℤ) + y = (a1 : ℤ) + 2 * n - 3 ∨ (u : ℤ) + y ∈ S)).toList.map Int.toNat) := by
        refine List.perm_ext_iff_of_nodup (hxs_nd.filter _)
          ((Finset.nodup_toList _).map_on fun x hx y hy hxy ↦ by
            simp only [Finset.mem_toList, Finset.mem_filter] at hx hy
            have hx0 := hS_nonneg x hx.1; have hy0 := hS_nonneg y hy.1; omega) |>.mpr fun w ↦ ?_
        simp only [List.mem_filter, adjTo_eq_true, hmem_xs, List.mem_map, Finset.mem_toList,
          Finset.mem_filter]
        constructor
        · rintro ⟨hwS, hwu, hsum⟩
          refine ⟨(w : ℤ), ⟨hwS, ?_, ?_⟩, Int.toNat_natCast w⟩
          · exact_mod_cast hwu
          · rcases hsum with h1 | h2
            · left; omega
            · right; exact_mod_cast h2
        · rintro ⟨y, ⟨hyS, hyu, hsum⟩, rfl⟩
          have hy0 := hS_nonneg y hyS
          have hcast : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
          refine ⟨hcast.symm ▸ hyS, by omega, ?_⟩
          rcases hsum with h1 | h2
          · left; omega
          · right; convert h2 using 1; omega
      rw [degIn, hperm_f.length_eq, List.length_map, Finset.length_toList]
  have hdeg_init : degList b init = List.replicate (a1 + 1) 0 := by
    have h0 : ∀ u ∈ init, degIn b init u = 0 := fun u hu ↦ by
      rw [degIn, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      rw [List.mem_range] at hi hj
      simp only [adjTo_eq_true, init, List.mem_map, List.mem_range]
      rintro ⟨hne, h1 | ⟨k, hk, heq⟩⟩ <;> dsimp [b] at * <;> omega
    dsimp [degList]; rw [List.map_congr_left h0]
    simp [init, Function.comp_def]
  have hsum_deg_xs : (degList b (init ++ tail)).sum = 2 * (n - 1) := by
    have hperm_m : (degList b (init ++ tail)).Perm
        (S.toList.map fun u ↦ (S.filter fun y ↦ y ≠ u ∧
          (u + y = (a1 : ℤ) + 2 * n - 3 ∨ u + y ∈ S)).card) := by
      have h1 : (degList b (init ++ tail)).Perm
          (((init ++ tail).map (Nat.cast : ℕ → ℤ)).map fun u ↦
            (S.filter fun y ↦ y ≠ u ∧ (u + y = (a1 : ℤ) + 2 * n - 3 ∨ u + y ∈ S)).card) := by
        rw [List.map_map]; dsimp [degList]
        exact List.Perm.of_eq (List.map_congr_left fun u hu ↦ hdeg_xs_eq u hu)
      exact h1.trans (hxs_perm.map _)
    rw [hperm_m.sum_eq, ← List.sum_toFinset _ (Finset.nodup_toList S), Finset.toList_toFinset]
    have hmemL : ∀ z : ℤ, z ∈ L ↔ z = (a1 : ℤ) + 2 * n - 3 ∨ z ∈ S := fun z ↦ by
      rw [hL_eq, Finset.mem_insert]
    have hdeg_v : ∑ u ∈ S, (S.filter fun y ↦ y ≠ u ∧
        (u + y = (a1 : ℤ) + 2 * n - 3 ∨ u + y ∈ S)).card =
        ∑ v : Fin n, (SimpleGraph.pathGraph n).degree v := by
      have hbij : S = Finset.univ.image (fun v : Fin n ↦ (e (Sum.inl v)).1) := rfl
      rw [hbij, Finset.sum_image (fun u _ v _ h ↦ Sum.inl.inj (e.injective (Subtype.ext h)))]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      let nb := S.filter fun y ↦ y ≠ (e (Sum.inl v)).1 ∧
        ((e (Sum.inl v)).1 + y = (a1 : ℤ) + 2 * n - 3 ∨ (e (Sum.inl v)).1 + y ∈ S)
      have hnb_eq : nb =
          ((inducedSumGraph L).neighborFinset (e (Sum.inl v))).image Subtype.val := by
        ext y; simp only [nb, Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset,
          inducedSumGraph_adj]; constructor
        · rintro ⟨hyS, hyx, hsum⟩; obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hyS
          refine ⟨e (Sum.inl w), ⟨by rw [hw]; exact Ne.symm hyx, ?_⟩, hw⟩
          rw [hw]; exact (hmemL _).mpr hsum
        · rintro ⟨⟨z, hzL⟩, ⟨hne, hsum⟩, rfl⟩; obtain ⟨u, hu⟩ := e.toEquiv.surjective ⟨z, hzL⟩
          rcases u with w | i
          · have hzw : (e (Sum.inl w)).1 = z := congrArg Subtype.val hu
            exact ⟨hzw ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w), Ne.symm hne,
              (hmemL _).mp hsum⟩
          · exfalso; have hzu : e (Sum.inr i) = ⟨z, hzL⟩ := hu
            exact addIsolated_adj_inl_inr (e.map_adj_iff.mp (by rw [hzu]; exact ⟨hne, hsum⟩))
      change nb.card = (SimpleGraph.pathGraph n).degree v
      rw [hnb_eq, Finset.card_image_of_injective _ Subtype.val_injective,
        SimpleGraph.card_neighborFinset_eq_degree, degree_in_inducedSumGraph_eq]
    have hfin_eq : ∑ v : Fin n, (SimpleGraph.pathGraph n).degree v =
        ∑ v : Fin n, (if hk : v.1 < n then (SimpleGraph.pathGraph n).degree ⟨v.1, hk⟩ else 0) :=
      Finset.sum_congr rfl fun v _ ↦ by simp only [v.2, ↓reduceDIte]
    rw [hdeg_v, hfin_eq, Fin.sum_univ_eq_sum_range
      (fun k ↦ if hk : k < n then (SimpleGraph.pathGraph n).degree ⟨k, hk⟩ else 0)]
    have hdeg_val : ∀ k : ℕ, (hk : k < n) →
        (SimpleGraph.pathGraph n).degree ⟨k, hk⟩ =
          (if 0 < k then 1 else 0) + (if k + 1 < n then 1 else 0) := fun k hk ↦ by
      let leftS : Finset (Fin n) := if h : 0 < k then {⟨k - 1, by omega⟩} else ∅
      let rightS : Finset (Fin n) := if h : k + 1 < n then {⟨k + 1, h⟩} else ∅
      have heqN : (SimpleGraph.pathGraph n).neighborFinset ⟨k, hk⟩ = leftS ∪ rightS := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_union, leftS, rightS]; constructor
        · rintro (h1 | h2)
          · right; simp only [show k + 1 < n by omega, ↓reduceDIte, Finset.mem_singleton,
              Fin.ext_iff]; omega
          · left; simp only [show 0 < k by omega, ↓reduceDIte, Finset.mem_singleton,
              Fin.ext_iff]; omega
        · rintro (hl | hr)
          · split_ifs at hl
            · simp only [Finset.mem_singleton] at hl; right; rw [hl]; dsimp only; omega
            · simp at hl
          · split_ifs at hr
            · simp only [Finset.mem_singleton] at hr; left; rw [hr]
            · simp at hr
      have hdisjN : Disjoint leftS rightS := Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
        dsimp [leftS, rightS] at hw1 hw2; split_ifs at hw1 hw2
        all_goals simp only [Finset.mem_singleton, Finset.notMem_empty] at hw1 hw2
        rw [hw1, Fin.ext_iff] at hw2; dsimp only at hw2; omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree, heqN, Finset.card_union_of_disjoint hdisjN]
      dsimp [leftS, rightS]; split_ifs <;> simp
    have hsum_split : ∑ x ∈ Finset.range n,
        ((if 0 < x then 1 else 0) + (if x + 1 < n then 1 else 0)) = 2 * (n - 1) := by
      rw [Finset.sum_add_distrib]
      have h1 : (Finset.range n).filter (fun x ↦ 0 < x) = Finset.Ico 1 n := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      have h2 : (Finset.range n).filter (fun x ↦ x + 1 < n) = Finset.range (n - 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_filter, h1, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
        ← Finset.sum_filter, h2, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      omega
    have hcongr : ∑ x ∈ Finset.range n,
        (if hk : x < n then (SimpleGraph.pathGraph n).degree ⟨x, hk⟩ else 0) =
        ∑ x ∈ Finset.range n, ((if 0 < x then 1 else 0) + (if x + 1 < n then 1 else 0)) :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hx' := Finset.mem_range.mp hx
        simp only [hx', ↓reduceDIte]
        exact hdeg_val x hx'
    rw [hcongr, hsum_split]
  have hinit_ne : init ≠ [] := List.ne_nil_of_length_pos (by simp [init])
  exact searchLoop_sound (by omega : 2 * n - 3 < b) (2 * n) init
    (List.replicate (a1 + 1) 0) (2 * a1 + 1) (n - (a1 + 1)) tail hchk (by omega) (by omega)
    hdeg_init.symm hinit_ne
    (List.pairwise_append.mp hxs_pw).1
    (fun u hu ↦ by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu; rw [List.mem_range] at hi; omega)
    (List.pairwise_append.mp hxs_pw).2.1
    htail_len
    (fun w hw ↦ by
      rw [Finset.mem_sort, Finset.mem_image] at hw; obtain ⟨z, hz, rfl⟩ := hw
      rw [Finset.mem_sdiff, Finset.mem_Icc] at hz
      have := Finset.mem_Icc.mp (hS_sub hz.1); omega)
    (fun u hu ↦ by
      rw [hdeg_xs_eq u hu]
      exact path_label_deg_bounds (by omega : 3 ≤ n) e hL_eq ((hmem_xs u).mp hu))
    hsum_deg_xs
    (fun u hu w hw _ hsum ↦ by
      rcases hsum with h1 | h2
      · omega
      · have := Finset.mem_Icc.mp (hS_sub ((hmem_xs (u + w)).mp h2)); omega)
    (by simp [init, htail_len]; omega)

end Papers.arxiv_2107_09025

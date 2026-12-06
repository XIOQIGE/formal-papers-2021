module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import Papers.arxiv_2112_03605.HittingSet
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Certificate
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Bracket
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD

/-!
# Theorem `the:hs_para`: `W[2]`-Hardness and `W[2]`-Completeness of Hitting Set

This module proves that **Hitting Set** parameterized by the budget `λ` is `W[2]`-hard
(`HittingSet_w2Hard`) and hence `W[2]`-complete (`HittingSet_w2Complete`, Theorem `the:hs_para` of
Devillers and Tredup, `arXiv:2112.03605`).

For every fixed depth bound `d : ℕ`, we construct a polynomial-time parameterized reduction
`wcs2ToHittingSet d : WCSInstance 2 d → HittingSetInstance` from `WCS 2 d` (weighted
satisfiability of unbounded fan-in circuits of weft at most `2` and depth at most `d`) to
`HittingSet`:

1. A bounded-recursion CNF expansion `weftCNF r n gates w b` expands any wire `w` of depth `≤ r`
   and weft `≤ t + 1` into a conjunction of disjunctions of wire-value pairs of weft `≤ t`.
   Applying `weftCNF d` once to `(o, false)` gives a DNF `terms` for `(o, true)` over weft-`≤ 1`
   wires; applying `weftCNF d` again to each negated literal `(u, !b)` of a term yields clauses
   whose literals all have weft `0` (small depth `≤ d`).
2. Using the gap-bracket machinery of `Cslib.Complexity.WCS.ToClique` (`indexLists`, `brackets`,
   `knowList`, `consistent`), we build a partitioned universe consisting of one block for the DNF
   term `t` and one block per index list `C ∈ indexLists d (min (n + 1) k)` for the bracket `P_C`,
   with target budget
   `λ = 1 + (indexLists d (min (n + 1) k)).length ≤ (k + 1) ^ 2 ^ (d + 1) + 1`.
3. Disjoint block sets force picking one DNF term `t` and one bracket `P_C` per index list `C`;
   pair-exclusion sets enforce pairwise bracket consistency (recovering a unique weight-`k` input
   `x`); and satisfaction sets enforce that every weft-`0` clause of every literal in `t` has at
   least one literal certified by Kleene evaluation from some chosen bracket `P_C`.

## Main definitions

* `wcs2ToHittingSet`: polynomial-time parameterized reduction from `WCS 2 d` to `HittingSet`.

## Main results

* `HittingSet_w2Hard`: `WHard 2 encHittingSet HittingSetInstance.bound HittingSet`.
* `HittingSet_w2Complete`: **Theorem `the:hs_para`**, combining `HittingSet_mem_W2` and
  `HittingSet_w2Hard`.

## References

* Raymond Devillers and Ronny Tredup, *Some Basic Techniques allowing Petri Net Synthesis:
  Complexity and Algorithmic Issues*, arXiv:2112.03605 (2021).
* Marek Cygan et al., *Parameterized Algorithms*, Springer (2015).
-/

public section

namespace Papers.arxiv_2112_03605

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Cslib.Complexity.WCS.ToClique
open Turing.MultiTapeTM ComputableInPolyTime Finset

/-! ### Bounded-depth CNF expansion lowering circuit weft by one -/

/-- Expand the assertion "wire `w` evaluates to `b`" into a CNF (conjunction of disjunctions of
wire-value pairs), stopping at inputs and at every large gate (`arity > 2`), up to recursion
depth `r`. -/
private def weftCNF :
    ℕ → ℕ → List (Unbounded.Op × List ℕ) → ℕ → Bool → List (List (ℕ × Bool))
  | 0, _, _, w, b => [[(w, b)]]
  | r + 1, n, gates, w, b =>
    if w < n then [[(w, b)]]
    else
      let g := WeftOne.gateAt n gates w
      if 2 < g.2.length then
        match g.1 with
        | .and _ =>
          if b then g.2.map fun c => [(c, true)]
          else [g.2.map fun c => (c, false)]
        | .or _ =>
          if b then [g.2.map fun c => (c, true)]
          else g.2.map fun c => [(c, false)]
        | .not => []
      else
        match g.1 with
        | .not => weftCNF r n gates (g.2.getD 0 0) (!b)
        | .and _ =>
          if b then
            if g.2.length == 0 then []
            else if g.2.length == 1 then weftCNF r n gates (g.2.getD 0 0) true
            else weftCNF r n gates (g.2.getD 0 0) true ++ weftCNF r n gates (g.2.getD 1 0) true
          else
            if g.2.length == 0 then [[]]
            else if g.2.length == 1 then weftCNF r n gates (g.2.getD 0 0) false
            else (weftCNF r n gates (g.2.getD 0 0) false).flatMap fun c₁ =>
              (weftCNF r n gates (g.2.getD 1 0) false).map fun c₂ => c₁ ++ c₂
        | .or _ =>
          if b then
            if g.2.length == 0 then [[]]
            else if g.2.length == 1 then weftCNF r n gates (g.2.getD 0 0) true
            else (weftCNF r n gates (g.2.getD 0 0) true).flatMap fun c₁ =>
              (weftCNF r n gates (g.2.getD 1 0) true).map fun c₂ => c₁ ++ c₂
          else
            if g.2.length == 0 then []
            else if g.2.length == 1 then weftCNF r n gates (g.2.getD 0 0) false
            else weftCNF r n gates (g.2.getD 0 0) false ++ weftCNF r n gates (g.2.getD 1 0) false

private lemma evalCode_gate_not {n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {x : List Bool} (hx : x.length = n)
    {j : ℕ} {args : List ℕ} (hg : gates[j]? = some (.not, args)) :
    (evalCode Unbounded.interpretation false x gates).getD (n + j) false =
      !(evalCode Unbounded.interpretation false x gates).getD (args.getD 0 0) false := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.mp hg
  obtain ⟨hlen, _⟩ := h.getElem j hj
  rw [hgj] at hlen
  have h1 : args.length = 1 := hlen
  rw [← hx, getD_evalCode Unbounded.interpretation false x (hx.symm ▸ h) hg]
  simp only [Unbounded.interpretation, Fin.val_zero]
  rw [List.getElem?_eq_getElem (by omega : 0 < args.length), Option.elim_some,
    List.getD_eq_getElem _ _ (by omega : 0 < args.length)]

private lemma evalCode_gate_and {n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {x : List Bool} (hx : x.length = n)
    {j m : ℕ} {args : List ℕ} (hg : gates[j]? = some (.and m, args)) :
    (evalCode Unbounded.interpretation false x gates).getD (n + j) false =
      decide (∀ c ∈ args,
        (evalCode Unbounded.interpretation false x gates).getD c false = true) := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.mp hg
  obtain ⟨hlen, _⟩ := h.getElem j hj
  rw [hgj] at hlen
  have hm : args.length = m := hlen
  rw [← hx, getD_evalCode Unbounded.interpretation false x (hx.symm ▸ h) hg,
    Unbounded.interpretation_and, decide_eq_decide]
  constructor
  · intro hall c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hspec := hall ⟨i, by omega⟩
    simpa [List.getElem?_eq_getElem hi] using hspec
  · intro hall i
    have hi : i.1 < args.length := by omega
    simpa [List.getElem?_eq_getElem hi] using hall args[i.1] (List.getElem_mem hi)

private lemma evalCode_gate_or {n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {x : List Bool} (hx : x.length = n)
    {j m : ℕ} {args : List ℕ} (hg : gates[j]? = some (.or m, args)) :
    (evalCode Unbounded.interpretation false x gates).getD (n + j) false =
      decide (∃ c ∈ args,
        (evalCode Unbounded.interpretation false x gates).getD c false = true) := by
  obtain ⟨hj, hgj⟩ := List.getElem?_eq_some_iff.mp hg
  obtain ⟨hlen, _⟩ := h.getElem j hj
  rw [hgj] at hlen
  have hm : args.length = m := hlen
  rw [← hx, getD_evalCode Unbounded.interpretation false x (hx.symm ▸ h) hg,
    Unbounded.interpretation_or, decide_eq_decide]
  constructor
  · rintro ⟨i, hi⟩
    have hlt : i.1 < args.length := by omega
    rw [List.getElem?_eq_getElem hlt] at hi
    exact ⟨args[i.1], List.getElem_mem hlt, hi⟩
  · rintro ⟨c, hc, hval⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact ⟨⟨i, by omega⟩, by simpa [List.getElem?_eq_getElem hi] using hval⟩

private lemma weftCNF_spec {n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {r t : ℕ} :
    ∀ {w : ℕ} (b : Bool),
      w < n + gates.length →
      (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
        (List.replicate n 0) gates).getD w 0 ≤ t + 1 →
      (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
        (List.replicate n 0) gates).getD w 0 ≤ r →
      (∀ cl ∈ weftCNF r n gates w b, ∀ p ∈ cl,
        p.1 < n + gates.length ∧
        (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
          (List.replicate n 0) gates).getD p.1 0 ≤ t ∧
        (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
          (List.replicate n 0) gates).getD p.1 0 ≤
          (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
            (List.replicate n 0) gates).getD w 0) ∧
      ∀ (x : List Bool), x.length = n →
        ((evalCode Unbounded.interpretation false x gates).getD w false = b ↔
          ∀ cl ∈ weftCNF r n gates w b, ∃ p ∈ cl,
            (evalCode Unbounded.interpretation false x gates).getD p.1 false = p.2) := by
  induction r with
  | zero =>
    intro w b hw hweft hdep
    have hwn : w < n := by
      by_contra hge
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hge)
      have hj : j < gates.length := by omega
      have hg : gates[j]? = some gates[j] := List.getElem?_eq_getElem hj
      have h1 := cost_le_getD_evalCode_depth (σ := Unbounded.signature) 1 h hg
      simp only [Pi.one_apply] at h1
      omega
    have hweft0 : (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
        (List.replicate n 0) gates).getD w 0 = 0 := by
      rw [getD_evalCode_of_lt _ _ _ _ (by simp [hwn]), List.getD_eq_getElem _ _ (by simp [hwn]),
        List.getElem_replicate]
    refine ⟨?_, fun x _ => by simp [weftCNF]⟩
    intro cl hcl p hp
    simp only [weftCNF, List.mem_singleton] at hcl
    subst hcl
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨hw, by rw [hweft0]; exact Nat.zero_le _, le_rfl⟩
  | succ r ih =>
    intro w b hw hweft hdep
    by_cases hwn : w < n
    · have hweft0 : (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
          (List.replicate n 0) gates).getD w 0 = 0 := by
        rw [getD_evalCode_of_lt _ _ _ _ (by simp [hwn]), List.getD_eq_getElem _ _ (by simp [hwn]),
          List.getElem_replicate]
      refine ⟨?_, fun x _ => by simp [weftCNF, hwn]⟩
      intro cl hcl p hp
      simp only [weftCNF, hwn, ↓reduceIte, List.mem_singleton] at hcl
      subst hcl
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨hw, by rw [hweft0]; exact Nat.zero_le _, le_rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hwn)
      have hj : j < gates.length := by omega
      obtain ⟨g, hg⟩ : ∃ g, gates[j]? = some g := ⟨gates[j], List.getElem?_eq_getElem hj⟩
      have hgj : gates[j] = g := (List.getElem?_eq_some_iff.mp hg).2
      obtain ⟨hlen, hlt⟩ := h.getElem j hj
      rw [hgj] at hlen hlt
      have hgateAt : WeftOne.gateAt n gates (n + j) = g := WeftOne.gateAt_add hg
      have hchild_lt : ∀ c ∈ g.2, c < n + gates.length := fun c hc => by
        have := hlt c hc; omega
      have hchild_dep : ∀ c ∈ g.2,
          (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
            (List.replicate n 0) gates).getD c 0 + 1 ≤
          (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
            (List.replicate n 0) gates).getD (n + j) 0 :=
        fun c hc => getD_evalCode_depth_le 1 h hg hc
      have hchild_weft : ∀ c ∈ g.2,
          (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
            (List.replicate n 0) gates).getD c 0 +
              largeGateCost Unbounded.signature g.1 ≤ t + 1 :=
        fun c hc => (getD_evalCode_depth_le _ h hg hc).trans hweft
      have hnot_lt : ¬ n + j < n := by omega
      by_cases hlarge : 2 < g.2.length
      · have hcost : largeGateCost Unbounded.signature g.1 = 1 := by
          unfold largeGateCost
          rw [← hlen]
          simp [hlarge]
        have hcw_le : ∀ c ∈ g.2,
            (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
              (List.replicate n 0) gates).getD c 0 ≤ t := fun c hc => by
          have := hchild_weft c hc; omega
        rcases g with ⟨op, args⟩
        cases op with
        | not =>
          have h1 : args.length = 1 := hlen
          dsimp only at hlarge
          omega
        | and m =>
          cases b
          · refine ⟨?_, fun x hx => ?_⟩
            · intro cl hcl p hp
              simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, hlarge, Bool.false_eq_true,
                List.mem_singleton] at hcl
              subst hcl
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
              exact ⟨hchild_lt c hc, hcw_le c hc, Nat.le_of_succ_le (hchild_dep c hc)⟩
            · simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, hlarge, Bool.false_eq_true,
                List.mem_singleton, forall_eq, List.mem_map, exists_exists_and_eq_and]
              rw [evalCode_gate_and h hx hg, decide_eq_false_iff_not]
              push Not
              refine exists_congr fun c => and_congr_right fun _ => ?_
              cases (evalCode Unbounded.interpretation false x gates).getD c false <;> simp
          · refine ⟨?_, fun x hx => ?_⟩
            · intro cl hcl p hp
              simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, hlarge, List.mem_map] at hcl
              obtain ⟨c, hc, rfl⟩ := hcl
              simp only [List.mem_singleton] at hp
              subst hp
              exact ⟨hchild_lt c hc, hcw_le c hc, Nat.le_of_succ_le (hchild_dep c hc)⟩
            · simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, hlarge, List.mem_map,
                forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.mem_singleton,
                exists_eq_left]
              rw [evalCode_gate_and h hx hg, decide_eq_true_eq]
        | or m =>
          cases b
          · refine ⟨?_, fun x hx => ?_⟩
            · intro cl hcl p hp
              simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, hlarge, Bool.false_eq_true,
                List.mem_map] at hcl
              obtain ⟨c, hc, rfl⟩ := hcl
              simp only [List.mem_singleton] at hp
              subst hp
              exact ⟨hchild_lt c hc, hcw_le c hc, Nat.le_of_succ_le (hchild_dep c hc)⟩
            · simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, hlarge, Bool.false_eq_true,
                List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
                List.mem_singleton, exists_eq_left]
              rw [evalCode_gate_or h hx hg, decide_eq_false_iff_not]
              push Not
              refine forall₂_congr fun c _ => ?_
              cases (evalCode Unbounded.interpretation false x gates).getD c false <;> simp
          · refine ⟨?_, fun x hx => ?_⟩
            · intro cl hcl p hp
              simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, hlarge, List.mem_singleton] at hcl
              subst hcl
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
              exact ⟨hchild_lt c hc, hcw_le c hc, Nat.le_of_succ_le (hchild_dep c hc)⟩
            · simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, hlarge, List.mem_singleton,
                forall_eq, List.mem_map, exists_exists_and_eq_and]
              rw [evalCode_gate_or h hx hg, decide_eq_true_eq]
      · have hle2 : g.2.length ≤ 2 := Nat.le_of_not_lt hlarge
        have hrec : ∀ (c : ℕ) (hc : c ∈ g.2) (b' : Bool),
            (∀ cl ∈ weftCNF r n gates c b', ∀ p ∈ cl,
              p.1 < n + gates.length ∧
              (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
                (List.replicate n 0) gates).getD p.1 0 ≤ t ∧
              (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
                (List.replicate n 0) gates).getD p.1 0 ≤
                (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
                  (List.replicate n 0) gates).getD (n + j) 0) ∧
            ∀ (x : List Bool), x.length = n →
              ((evalCode Unbounded.interpretation false x gates).getD c false = b' ↔
                ∀ cl ∈ weftCNF r n gates c b', ∃ p ∈ cl,
                  (evalCode Unbounded.interpretation false x gates).getD p.1 false = p.2) := by
          intro c hc b'
          have h1 := hchild_dep c hc
          have h2 := hchild_weft c hc
          obtain ⟨hbd, hev⟩ := ih b' (hchild_lt c hc) (by omega) (by omega)
          exact ⟨fun cl hcl p hp =>
            let ⟨a1, a2, a3⟩ := hbd cl hcl p hp
            ⟨a1, a2, a3.trans (by omega)⟩, hev⟩
        rcases g with ⟨op, args⟩
        cases op with
        | not =>
          have h1 : args.length = 1 := hlen
          have hmem0 : args.getD 0 0 ∈ args := by
            rw [List.getD_eq_getElem _ _ (by omega : 0 < args.length)]
            exact List.getElem_mem _
          obtain ⟨hbd0, hev0⟩ := hrec (args.getD 0 0) hmem0 (!b)
          refine ⟨by simpa [weftCNF, hnot_lt, hgateAt, hlarge] using hbd0, fun x hx => ?_⟩
          simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, hlarge]
          rw [evalCode_gate_not h hx hg, ← hev0 x hx]
          cases (evalCode Unbounded.interpretation false x gates).getD (args.getD 0 0) false <;>
            cases b <;> simp
        | and m =>
          rcases args with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
          · cases b
            · refine ⟨by simp [weftCNF, hnot_lt, hgateAt], fun x hx => ?_⟩
              rw [evalCode_gate_and h hx hg]
              simp [weftCNF, hnot_lt, hgateAt]
            · refine ⟨by simp [weftCNF, hnot_lt, hgateAt], fun x hx => ?_⟩
              rw [evalCode_gate_and h hx hg]
              simp [weftCNF, hnot_lt, hgateAt]
          · obtain ⟨hbd0, hev0⟩ := hrec c0 (by simp) b
            cases b
            · refine ⟨by simpa [weftCNF, hnot_lt, hgateAt] using hbd0, fun x hx => ?_⟩
              simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, List.length_cons, List.length_nil,
                Nat.zero_add, show ¬ (2 < 1) by decide, Bool.false_eq_true, beq_iff_eq,
                Nat.one_ne_zero, List.getD_cons_zero]
              rw [evalCode_gate_and h hx hg, ← hev0 x hx]
              simp only [List.mem_singleton, forall_eq]
              cases (evalCode Unbounded.interpretation false x gates).getD c0 false <;> simp
            · refine ⟨by simpa [weftCNF, hnot_lt, hgateAt] using hbd0, fun x hx => ?_⟩
              simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, List.length_cons, List.length_nil,
                Nat.zero_add, show ¬ (2 < 1) by decide, beq_iff_eq, Nat.one_ne_zero,
                List.getD_cons_zero]
              rw [evalCode_gate_and h hx hg, ← hev0 x hx]
              simp only [List.mem_singleton, forall_eq]
              cases (evalCode Unbounded.interpretation false x gates).getD c0 false <;> simp
          · have hrest : rest = [] := by
              have : rest.length + 2 ≤ 2 := hle2
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hrest
            obtain ⟨hbd0, hev0⟩ := hrec c0 (by simp) b
            obtain ⟨hbd1, hev1⟩ := hrec c1 (by simp) b
            cases b
            · have hstep : weftCNF (r + 1) n gates (n + j) false =
                  (weftCNF r n gates c0 false).flatMap fun cl₁ =>
                    (weftCNF r n gates c1 false).map fun cl₂ => cl₁ ++ cl₂ := by
                simp [weftCNF, hnot_lt, hgateAt]
              refine ⟨?_, fun x hx => ?_⟩
              · intro cl hcl p hp
                rw [hstep, List.mem_flatMap] at hcl
                obtain ⟨cl₁, hcl₁, hcl'⟩ := hcl
                obtain ⟨cl₂, hcl₂, rfl⟩ := List.mem_map.mp hcl'
                rcases List.mem_append.mp hp with hp₁ | hp₂
                · exact hbd0 cl₁ hcl₁ p hp₁
                · exact hbd1 cl₂ hcl₂ p hp₂
              · rw [hstep, evalCode_gate_and h hx hg, decide_eq_false_iff_not]
                push Not
                have hiff : (∃ c ∈ [c0, c1],
                    (evalCode Unbounded.interpretation false x gates).getD c false ≠ true) ↔
                    (evalCode Unbounded.interpretation false x gates).getD c0 false = false ∨
                    (evalCode Unbounded.interpretation false x gates).getD c1 false = false := by
                  simp [Bool.not_eq_true]
                rw [hiff, hev0 x hx, hev1 x hx]
                simp only [List.mem_flatMap, List.mem_map]
                constructor
                · rintro (h0 | h1) cl ⟨cl₁, hcl₁, cl₂, hcl₂, rfl⟩
                  · obtain ⟨p, hp, hv⟩ := h0 cl₁ hcl₁
                    exact ⟨p, List.mem_append_left _ hp, hv⟩
                  · obtain ⟨p, hp, hv⟩ := h1 cl₂ hcl₂
                    exact ⟨p, List.mem_append_right _ hp, hv⟩
                · intro hall
                  by_cases h0 : ∀ cl₁ ∈ weftCNF r n gates c0 false, ∃ p ∈ cl₁,
                      (evalCode Unbounded.interpretation false x gates).getD p.1 false = p.2
                  · exact Or.inl h0
                  · right
                    push Not at h0
                    obtain ⟨cl₁, hcl₁, hbad₁⟩ := h0
                    intro cl₂ hcl₂
                    obtain ⟨p, hp, hv⟩ :=
                      hall (cl₁ ++ cl₂) ⟨cl₁, hcl₁, cl₂, hcl₂, rfl⟩
                    rcases List.mem_append.mp hp with hp₁ | hp₂
                    · exact absurd hv (hbad₁ p hp₁)
                    · exact ⟨p, hp₂, hv⟩
            · have hstep : weftCNF (r + 1) n gates (n + j) true =
                  weftCNF r n gates c0 true ++ weftCNF r n gates c1 true := by
                simp [weftCNF, hnot_lt, hgateAt]
              refine ⟨?_, fun x hx => ?_⟩
              · intro cl hcl p hp
                rw [hstep, List.mem_append] at hcl
                rcases hcl with hcl₁ | hcl₂
                · exact hbd0 cl hcl₁ p hp
                · exact hbd1 cl hcl₂ p hp
              · rw [hstep, evalCode_gate_and h hx hg, decide_eq_true_eq]
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                  forall_eq_or_imp, forall_eq, hev0 x hx, hev1 x hx]
                exact ⟨fun ⟨h0, h1⟩ cl hcl => hcl.elim (h0 cl) (h1 cl),
                  fun h => ⟨fun cl hcl => h cl (Or.inl hcl), fun cl hcl => h cl (Or.inr hcl)⟩⟩
        | or m =>
          rcases args with _ | ⟨c0, _ | ⟨c1, rest⟩⟩
          · cases b
            · refine ⟨by simp [weftCNF, hnot_lt, hgateAt], fun x hx => ?_⟩
              rw [evalCode_gate_or h hx hg]
              simp [weftCNF, hnot_lt, hgateAt]
            · refine ⟨by simp [weftCNF, hnot_lt, hgateAt], fun x hx => ?_⟩
              rw [evalCode_gate_or h hx hg]
              simp [weftCNF, hnot_lt, hgateAt]
          · obtain ⟨hbd0, hev0⟩ := hrec c0 (by simp) b
            cases b
            · refine ⟨by simpa [weftCNF, hnot_lt, hgateAt] using hbd0, fun x hx => ?_⟩
              simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, List.length_cons, List.length_nil,
                Nat.zero_add, show ¬ (2 < 1) by decide, Bool.false_eq_true, beq_iff_eq,
                Nat.one_ne_zero, List.getD_cons_zero]
              rw [evalCode_gate_or h hx hg, ← hev0 x hx]
              simp only [List.mem_singleton, exists_eq_left]
              cases (evalCode Unbounded.interpretation false x gates).getD c0 false <;> simp
            · refine ⟨by simpa [weftCNF, hnot_lt, hgateAt] using hbd0, fun x hx => ?_⟩
              simp only [weftCNF, hnot_lt, ↓reduceIte, hgateAt, List.length_cons, List.length_nil,
                Nat.zero_add, show ¬ (2 < 1) by decide, beq_iff_eq, Nat.one_ne_zero,
                List.getD_cons_zero]
              rw [evalCode_gate_or h hx hg, ← hev0 x hx]
              simp only [List.mem_singleton, exists_eq_left]
              cases (evalCode Unbounded.interpretation false x gates).getD c0 false <;> simp
          · have hrest : rest = [] := by
              have : rest.length + 2 ≤ 2 := hle2
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hrest
            obtain ⟨hbd0, hev0⟩ := hrec c0 (by simp) b
            obtain ⟨hbd1, hev1⟩ := hrec c1 (by simp) b
            cases b
            · have hstep : weftCNF (r + 1) n gates (n + j) false =
                  weftCNF r n gates c0 false ++ weftCNF r n gates c1 false := by
                simp [weftCNF, hnot_lt, hgateAt]
              refine ⟨?_, fun x hx => ?_⟩
              · intro cl hcl p hp
                rw [hstep, List.mem_append] at hcl
                rcases hcl with hcl₁ | hcl₂
                · exact hbd0 cl hcl₁ p hp
                · exact hbd1 cl hcl₂ p hp
              · rw [hstep, evalCode_gate_or h hx hg, decide_eq_false_iff_not]
                push Not
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                  forall_eq_or_imp, forall_eq, Bool.not_eq_true, hev0 x hx, hev1 x hx]
                exact ⟨fun ⟨h0, h1⟩ cl hcl => hcl.elim (h0 cl) (h1 cl),
                  fun h => ⟨fun cl hcl => h cl (Or.inl hcl), fun cl hcl => h cl (Or.inr hcl)⟩⟩
            · have hstep : weftCNF (r + 1) n gates (n + j) true =
                  (weftCNF r n gates c0 true).flatMap fun cl₁ =>
                    (weftCNF r n gates c1 true).map fun cl₂ => cl₁ ++ cl₂ := by
                simp [weftCNF, hnot_lt, hgateAt]
              refine ⟨?_, fun x hx => ?_⟩
              · intro cl hcl p hp
                rw [hstep, List.mem_flatMap] at hcl
                obtain ⟨cl₁, hcl₁, hcl'⟩ := hcl
                obtain ⟨cl₂, hcl₂, rfl⟩ := List.mem_map.mp hcl'
                rcases List.mem_append.mp hp with hp₁ | hp₂
                · exact hbd0 cl₁ hcl₁ p hp₁
                · exact hbd1 cl₂ hcl₂ p hp₂
              · rw [hstep, evalCode_gate_or h hx hg, decide_eq_true_eq]
                have hiff : (∃ c ∈ [c0, c1],
                    (evalCode Unbounded.interpretation false x gates).getD c false = true) ↔
                    (evalCode Unbounded.interpretation false x gates).getD c0 false = true ∨
                    (evalCode Unbounded.interpretation false x gates).getD c1 false = true := by
                  simp
                rw [hiff, hev0 x hx, hev1 x hx]
                simp only [List.mem_flatMap, List.mem_map]
                constructor
                · rintro (h0 | h1) cl ⟨cl₁, hcl₁, cl₂, hcl₂, rfl⟩
                  · obtain ⟨p, hp, hv⟩ := h0 cl₁ hcl₁
                    exact ⟨p, List.mem_append_left _ hp, hv⟩
                  · obtain ⟨p, hp, hv⟩ := h1 cl₂ hcl₂
                    exact ⟨p, List.mem_append_right _ hp, hv⟩
                · intro hall
                  by_cases h0 : ∀ cl₁ ∈ weftCNF r n gates c0 true, ∃ p ∈ cl₁,
                      (evalCode Unbounded.interpretation false x gates).getD p.1 false = p.2
                  · exact Or.inl h0
                  · right
                    push Not at h0
                    obtain ⟨cl₁, hcl₁, hbad₁⟩ := h0
                    intro cl₂ hcl₂
                    obtain ⟨p, hp, hv⟩ :=
                      hall (cl₁ ++ cl₂) ⟨cl₁, hcl₁, cl₂, hcl₂, rfl⟩
                    rcases List.mem_append.mp hp with hp₁ | hp₂
                    · exact absurd hv (hbad₁ p hp₁)
                    · exact ⟨p, hp₂, hv⟩

/-! ### Polynomial-time computability of `weftCNF` for fixed depth `r` -/

private def opTag : Unbounded.Op → ℕ
  | .not => 0
  | .and _ => 1
  | .or _ => 2

private lemma poly_opTag : ComputableInPolyTime opTag Unbounded.encOp encUnary := by
  have hnat : ComputableInPolyTime Unbounded.Op.toNat Unbounded.encOp encUnary :=
    id'.of_enc_eq fun _ => rfl
  have hcomp : ComputableInPolyTime
      (fun op : Unbounded.Op =>
        if op.toNat = 0 then 0 else if op.toNat % 2 = 1 then 1 else 2)
      Unbounded.encOp encUnary := by
    polytime
  exact hcomp.of_enc_eq fun op => by
    cases op with
    | not => rfl
    | and m =>
      simp only [opTag, Unbounded.Op.toNat]
      have h2 : (2 * m + 1) % 2 = 1 := by omega
      simp [h2]
    | or m =>
      simp only [opTag, Unbounded.Op.toNat]
      simp

private lemma poly_weftCNF_dist {γ : Type} {encIn : γ ↪ List Bool}
    {f₁ f₂ : γ → List (List (ℕ × Bool))}
    (hf₁ : ComputableInPolyTime f₁ encIn (encList (encList (encPair encNat encBool))))
    (hf₂ : ComputableInPolyTime f₂ encIn (encList (encList (encPair encNat encBool)))) :
    ComputableInPolyTime
      (fun p => (f₁ p).flatMap fun c₁ => (f₂ p).map fun c₂ => c₁ ++ c₂)
      encIn (encList (encList (encPair encNat encBool))) := by
  refine flatMapWithInput hf₁ ?_
  refine mapWithInput (hf₂.comp (fst encIn _)) ?_
  exact (listAppend (encPair encNat encBool)).comp
    (((snd encIn _).comp (fst _ _)).prod (snd _ _))

private lemma poly_weftCNF_conj {γ : Type} {encIn : γ ↪ List Bool} {r : ℕ} (b : Bool)
    {nf : γ → ℕ} {gf : γ → List (Unbounded.Op × List ℕ)} {wf : γ → ℕ}
    (hhalen : ComputableInPolyTime
      (fun p => (WeftOne.gateAt (nf p) (gf p) (wf p)).2.length) encIn encUnary)
    (h0 : ComputableInPolyTime (fun p =>
      weftCNF r (nf p) (gf p) ((WeftOne.gateAt (nf p) (gf p) (wf p)).2.getD 0 0) b)
      encIn (encList (encList (encPair encNat encBool))))
    (h1 : ComputableInPolyTime (fun p =>
      weftCNF r (nf p) (gf p) ((WeftOne.gateAt (nf p) (gf p) (wf p)).2.getD 1 0) b)
      encIn (encList (encList (encPair encNat encBool)))) :
    ComputableInPolyTime (fun p =>
      let g := WeftOne.gateAt (nf p) (gf p) (wf p)
      if g.2.length == 0 then []
      else if g.2.length == 1 then weftCNF r (nf p) (gf p) (g.2.getD 0 0) b
      else weftCNF r (nf p) (gf p) (g.2.getD 0 0) b ++
        weftCNF r (nf p) (gf p) (g.2.getD 1 0) b)
      encIn (encList (encList (encPair encNat encBool))) := by
  have happ := (listAppend (encList (encPair encNat encBool))).comp (h0.prod h1)
  have hge1 := (unary_eq' hhalen (const 1)).ite' h0 happ
  exact ((unary_eq' hhalen (const 0)).ite' (const []) hge1).of_enc_eq fun p => by
    dsimp only [Function.comp_apply]
    by_cases h0' : (WeftOne.gateAt (nf p) (gf p) (wf p)).2.length = 0
    · simp [h0']
    · by_cases h1' : (WeftOne.gateAt (nf p) (gf p) (wf p)).2.length = 1 <;> simp [h0', h1']

private lemma poly_weftCNF_disj {γ : Type} {encIn : γ ↪ List Bool} {r : ℕ} (b : Bool)
    {nf : γ → ℕ} {gf : γ → List (Unbounded.Op × List ℕ)} {wf : γ → ℕ}
    (hhalen : ComputableInPolyTime
      (fun p => (WeftOne.gateAt (nf p) (gf p) (wf p)).2.length) encIn encUnary)
    (h0 : ComputableInPolyTime (fun p =>
      weftCNF r (nf p) (gf p) ((WeftOne.gateAt (nf p) (gf p) (wf p)).2.getD 0 0) b)
      encIn (encList (encList (encPair encNat encBool))))
    (h1 : ComputableInPolyTime (fun p =>
      weftCNF r (nf p) (gf p) ((WeftOne.gateAt (nf p) (gf p) (wf p)).2.getD 1 0) b)
      encIn (encList (encList (encPair encNat encBool)))) :
    ComputableInPolyTime (fun p =>
      let g := WeftOne.gateAt (nf p) (gf p) (wf p)
      if g.2.length == 0 then [[]]
      else if g.2.length == 1 then weftCNF r (nf p) (gf p) (g.2.getD 0 0) b
      else (weftCNF r (nf p) (gf p) (g.2.getD 0 0) b).flatMap fun c₁ =>
        (weftCNF r (nf p) (gf p) (g.2.getD 1 0) b).map fun c₂ => c₁ ++ c₂)
      encIn (encList (encList (encPair encNat encBool))) := by
  have hge1 := (unary_eq' hhalen (const 1)).ite' h0 (poly_weftCNF_dist h0 h1)
  exact ((unary_eq' hhalen (const 0)).ite' (const [[]]) hge1).of_enc_eq fun p => by
    dsimp only [Function.comp_apply]
    by_cases h0' : (WeftOne.gateAt (nf p) (gf p) (wf p)).2.length = 0
    · simp [h0']
    · by_cases h1' : (WeftOne.gateAt (nf p) (gf p) (wf p)).2.length = 1 <;> simp [h0', h1']

private lemma poly_weftCNF_large {γ : Type} {encIn : γ ↪ List Bool}
    {nf : γ → ℕ} {gf : γ → List (Unbounded.Op × List ℕ)}
    {wf : γ → ℕ} {bf : γ → Bool}
    (hargs : ComputableInPolyTime
      (fun p => (WeftOne.gateAt (nf p) (gf p) (wf p)).2) encIn (encList encNat))
    (htag : ComputableInPolyTime
      (fun p => opTag (WeftOne.gateAt (nf p) (gf p) (wf p)).1) encIn encUnary)
    (hb : ComputableInPolyTime bf encIn encBool) :
    ComputableInPolyTime (fun p =>
      let g := WeftOne.gateAt (nf p) (gf p) (wf p)
      match g.1 with
      | .and _ =>
        if bf p then g.2.map fun c => [(c, true)] else [g.2.map fun c => (c, false)]
      | .or _ =>
        if bf p then [g.2.map fun c => (c, true)] else g.2.map fun c => [(c, false)]
      | .not => []) encIn (encList (encList (encPair encNat encBool))) := by
  have hsing (bv : Bool) : ComputableInPolyTime
      (fun p => (WeftOne.gateAt (nf p) (gf p) (wf p)).2.map fun c => [(c, bv)])
      encIn (encList (encList (encPair encNat encBool))) := by
    have hstep : ComputableInPolyTime (fun q : γ × ℕ => [(q.2, bv)])
        (encPair encIn encNat) (encList (encPair encNat encBool)) :=
      ComputableInPolyTime.cons' ((snd encIn encNat).prod (const bv)) (const [])
    exact mapWithInput (f := fun _ c => [(c, bv)]) hargs hstep
  have hcls (bv : Bool) : ComputableInPolyTime
      (fun p => [(WeftOne.gateAt (nf p) (gf p) (wf p)).2.map fun c => (c, bv)])
      encIn (encList (encList (encPair encNat encBool))) := by
    have hstep : ComputableInPolyTime (fun q : γ × ℕ => (q.2, bv))
        (encPair encIn encNat) (encPair encNat encBool) :=
      (snd encIn encNat).prod (const bv)
    exact ComputableInPolyTime.cons' (mapWithInput (f := fun _ c => (c, bv)) hargs hstep) (const [])
  have h1 := (unary_eq' htag (const 1)).ite' (hb.ite' (hsing true) (hcls false))
    ((unary_eq' htag (const 2)).ite' (hb.ite' (hcls true) (hsing false)) (const []))
  exact h1.of_enc_eq fun p => by
    dsimp only [Function.comp_apply]
    cases (WeftOne.gateAt (nf p) (gf p) (wf p)).1 <;> cases bf p <;> rfl

private lemma poly_weftCNF_step {γ : Type} {encIn : γ ↪ List Bool} {r : ℕ}
    {nf : γ → ℕ} {gf : γ → List (Unbounded.Op × List ℕ)}
    {wf : γ → ℕ} {bf : γ → Bool}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (hw : ComputableInPolyTime wf encIn encNat)
    (hb : ComputableInPolyTime bf encIn encBool)
    (ih : ∀ {w' : γ → ℕ} {b' : γ → Bool},
      ComputableInPolyTime w' encIn encNat → ComputableInPolyTime b' encIn encBool →
      ComputableInPolyTime (fun p => weftCNF r (nf p) (gf p) (w' p) (b' p))
        encIn (encList (encList (encPair encNat encBool)))) :
    ComputableInPolyTime (fun p => weftCNF (r + 1) (nf p) (gf p) (wf p) (bf p))
      encIn (encList (encList (encPair encNat encBool))) := by
  have hlt := binary_lt' hw (unary_to_binary.comp hn)
  have hbase : ComputableInPolyTime (fun p => [[(wf p, bf p)]])
      encIn (encList (encList (encPair encNat encBool))) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.cons' (hw.prod hb) (const [])) (const [])
  have hgate : ComputableInPolyTime
      (fun p => WeftOne.gateAt (nf p) (gf p) (wf p)) encIn (Circuit.encGate Unbounded.encOp) := by
    unfold WeftOne.gateAt
    exact listGetD_binary (encA := Circuit.encGate Unbounded.encOp)
      (encL := encList (Circuit.encGate Unbounded.encOp)) (.not, []) hg
      (binary_sub' hw (unary_to_binary.comp hn))
  have hargs : ComputableInPolyTime
      (fun p => (WeftOne.gateAt (nf p) (gf p) (wf p)).2) encIn (encList encNat) :=
    (snd _ _).comp hgate
  have halen : ComputableInPolyTime
      (fun p => (WeftOne.gateAt (nf p) (gf p) (wf p)).2.length) encIn encUnary :=
    (length (enc := encNat)).comp hargs
  have htag := poly_opTag.comp ((fst _ _).comp hgate)
  have ha0 : ComputableInPolyTime
      (fun p => (WeftOne.gateAt (nf p) (gf p) (wf p)).2.getD 0 0) encIn encNat :=
    listGetDWithInput hargs (const 0) 0
  have ha1 : ComputableInPolyTime
      (fun p => (WeftOne.gateAt (nf p) (gf p) (wf p)).2.getD 1 0) encIn encNat :=
    listGetDWithInput hargs (const 1) 0
  have hrec_not := ih ha0 (bool_not.comp hb)
  have hsmall_and := hb.ite'
    (poly_weftCNF_conj true halen (ih ha0 (const true)) (ih ha1 (const true)))
    (poly_weftCNF_disj false halen (ih ha0 (const false)) (ih ha1 (const false)))
  have hsmall_or := hb.ite'
    (poly_weftCNF_disj true halen (ih ha0 (const true)) (ih ha1 (const true)))
    (poly_weftCNF_conj false halen (ih ha0 (const false)) (ih ha1 (const false)))
  have hsmall_br := (unary_eq' htag (const 0)).ite' hrec_not
    ((unary_eq' htag (const 1)).ite' hsmall_and hsmall_or)
  have hbody := (unary_lt.comp ((const 2).prod halen)).ite'
    (poly_weftCNF_large hargs htag hb) hsmall_br
  exact (hlt.ite' hbase hbody).of_enc_eq fun p => by
    simp only [Function.comp_apply, weftCNF]
    by_cases h1 : wf p < nf p
    · simp [h1]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : 2 < (WeftOne.gateAt (nf p) (gf p) (wf p)).2.length
      · simp [h2]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        congr 1
        have hop : ∀ x : Unbounded.Op,
            x = .not ∨ (∃ m, x = .and m) ∨ (∃ m, x = .or m) := fun x => by cases x <;> simp
        rcases hop (WeftOne.gateAt (nf p) (gf p) (wf p)).1 with h | ⟨m, h⟩ | ⟨m, h⟩ <;>
          simp [h, opTag]

private lemma poly_weftCNF (r : ℕ) {γ : Type} {encIn : γ ↪ List Bool}
    {nf : γ → ℕ} {gf : γ → List (Unbounded.Op × List ℕ)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp))) :
    ∀ {wf : γ → ℕ} {bf : γ → Bool},
      ComputableInPolyTime wf encIn encNat → ComputableInPolyTime bf encIn encBool →
      ComputableInPolyTime (fun p => weftCNF r (nf p) (gf p) (wf p) (bf p))
        encIn (encList (encList (encPair encNat encBool))) := by
  induction r with
  | zero =>
    intro wf bf hw hb
    exact (ComputableInPolyTime.cons' (ComputableInPolyTime.cons' (hw.prod hb) (const []))
      (const [])).of_enc_eq fun _ => rfl
  | succ r ih => intro wf bf hw hb; exact poly_weftCNF_step hn hg hw hb ih

/-! ### Reduction from `WCS 2 d` to `HittingSet` -/

/-- The reduction from `WCS 2 d` to `HittingSet` for a fixed circuit depth bound `d`. -/
def wcs2ToHittingSet (d : ℕ) (x : WCSInstance 2 d) : HittingSetInstance :=
  let n := x.circuit.toCircuit.1
  let gates := x.circuit.toCircuit.2.code.1
  let o := x.circuit.toCircuit.2.code.2.getD 0 0
  let kk := min (n + 1) x.weight
  let terms := weftCNF d n gates o false
  let brs := brackets d n kk
  let idxs := indexLists d kk
  let nt := terms.length
  let nb := brs.length
  let blockOf (C : List ℕ) : List ℕ :=
    ((List.range nb).filter fun b => decide ((brs.getD b []).map Prod.fst = C)).map (nt + ·)
  let blockSets : List (List ℕ) := List.range nt :: idxs.map blockOf
  let consSets : List (List ℕ) :=
    (List.range nb).flatMap fun b₁ =>
      (List.range nb).flatMap fun b₂ =>
        let P₁ := brs.getD b₁ []
        let P₂ := brs.getD b₂ []
        let C₁ := P₁.map Prod.fst
        let C₂ := P₂.map Prod.fst
        if !decide (C₁ = C₂) && !consistent P₁ P₂ then
          [(blockOf C₁).filter (fun e => decide (e ≠ nt + b₁)) ++
            (blockOf C₂).filter (fun e => decide (e ≠ nt + b₂))]
        else []
  let satSets : List (List ℕ) :=
    (List.range nt).flatMap fun t =>
      (terms.getD t []).flatMap fun u =>
        (weftCNF d n gates u.1 (!u.2)).map fun cl =>
          ((List.range nt).filter fun t' => decide (t' ≠ t)) ++
            ((List.range nb).filter fun b =>
              cl.any fun v =>
                (kleeneEval (knowList n kk (brs.getD b [])) gates).getD v.1 none == some v.2).map
              (nt + ·)
  ⟨⟨nt + nb, blockSets ++ consSets ++ satSets⟩, 1 + idxs.length⟩

/-! ### Correctness of `wcs2ToHittingSet` -/

private def selectedInput (n kk : ℕ) (u : ℕ → ℕ) : BitString n :=
  fun i => decide (∃ j < kk, u j = i.val)

private lemma weight_selectedInput {n kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    (hun : ∀ j < kk, u j < n) : BitString.weight (selectedInput n kk u) = kk := by
  classical
  have himg : (Finset.univ.filter fun i : Fin n => selectedInput n kk u i = true).map
      Fin.valEmbedding = (Finset.range kk).image u := by
    ext s
    simp only [selectedInput, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_image, Finset.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨i, ⟨j, hj, hji⟩, rfl⟩; exact ⟨j, hj, hji⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨u j, hun j hj⟩, ⟨j, hj, rfl⟩, rfl⟩
  have hinj : Set.InjOn u ↑(Finset.range kk) := Finset.coe_range kk ▸ hu.injOn
  rw [BitString.weight, ← Finset.card_map Fin.valEmbedding, himg,
    Finset.card_image_of_injOn hinj, Finset.card_range]

private lemma exists_eq_selectedInput {n k : ℕ} (x : BitString n) (hk : BitString.weight x = k) :
    ∃ u : ℕ → ℕ, StrictMonoOn u (Set.Iio k) ∧ (∀ j < k, u j < n) ∧
      x = selectedInput n k u := by
  classical
  set T : Finset ℕ := (Finset.univ.filter fun i : Fin n => x i = true).map Fin.valEmbedding
  have hmemT : ∀ s, s ∈ T ↔ ∃ h : s < n, x ⟨s, h⟩ = true := by
    intro s
    simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ ⟨i.2, hi⟩,
      fun ⟨h, hs⟩ => ⟨⟨s, h⟩, hs, rfl⟩⟩
  have hTcard : T.card = k := by rw [Finset.card_map]; exact hk
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨fun _ => 0, fun _ hi => by simp at hi, fun _ hi => by omega, funext fun i => ?_⟩
    have hnot : i.1 ∉ T := by rw [Finset.card_eq_zero.mp hTcard]; simp
    have hxf : x i = false := by
      cases hx : x i
      · rfl
      · exact absurd ((hmemT i.1).mpr ⟨i.2, hx⟩) hnot
    simp [selectedInput, hxf]
  · let u : ℕ → ℕ := fun i => T.orderEmbOfFin hTcard ⟨min i (k - 1), by omega⟩
    have hmono : StrictMonoOn u (Set.Iio k) := by
      intro i hi j hj hij
      simp only [Set.mem_Iio] at hi hj
      change (T.orderEmbOfFin hTcard ⟨min i (k - 1), _⟩ : ℕ) <
        T.orderEmbOfFin hTcard ⟨min j (k - 1), _⟩
      exact (T.orderEmbOfFin hTcard).strictMono (by change min i (k - 1) < min j (k - 1); omega)
    have hTu : ∀ s, s ∈ T ↔ ∃ j < k, u j = s := by
      intro s
      constructor
      · intro hs
        have hmem_range : s ∈ Set.range (T.orderEmbOfFin hTcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hs
        obtain ⟨j, rfl⟩ := hmem_range
        refine ⟨j.1, j.2, ?_⟩
        simp only [u]
        congr 1; exact Fin.ext (Nat.min_eq_left (by omega))
      · rintro ⟨j, hj, rfl⟩
        exact Finset.orderEmbOfFin_mem T hTcard _
    refine ⟨u, hmono, fun j hj => ((hmemT (u j)).mp ((hTu (u j)).mpr ⟨j, hj, rfl⟩)).1, ?_⟩
    funext i
    simp only [selectedInput, ← hTu, hmemT, Fin.eta, exists_prop_of_true i.2]
    cases x i <;> rfl

private lemma getD_ofFn_selectedInput {n kk : ℕ} (u : ℕ → ℕ) {s : ℕ} (hs : s < n) :
    (List.ofFn (selectedInput n kk u)).getD s false = decide (∃ j < kk, u j = s) := by
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_ofFn]), List.getElem_ofFn]
  rfl

private lemma wcs2ToHittingSet_mem_iff (d : ℕ) (x : WCSInstance 2 d) :
    wcs2ToHittingSet d x ∈ HittingSet ↔ x ∈ WCS 2 d := by
  classical
  obtain ⟨⟨⟨n, c⟩, hw, hd⟩, k⟩ := x
  let gates := c.code.1
  let o := (c.outputs 0).toNat
  have ho_eq : c.code.2.getD 0 0 = o := by
    simp [Circuit.code, o]
  have ho_lt : o < n + gates.length := c.toNat_outputs_lt 0
  have ho_weft : (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
      (List.replicate n 0) gates).getD o 0 ≤ 2 := by
    simpa only [Circuit.getD_evalCode_depthInterpretation, gates, o] using c.weft_le_iff.mp hw 0
  have ho_dep : (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
      (List.replicate n 0) gates).getD o 0 ≤ d := by
    simpa only [Circuit.getD_evalCode_depthInterpretation, gates, o] using
      (c.wireDepthsWith_outputs_le_depthWith 1 0).trans (c.depthWith_one.trans_le hd)
  obtain ⟨hterms_bd, hterms_ev⟩ :=
    weftCNF_spec (r := d) (t := 1) c.isCodeFrom_code false ho_lt ho_weft ho_dep
  let kk := min (n + 1) k
  let terms := weftCNF d n gates o false
  let brs := brackets d n kk
  let idxs := indexLists d kk
  let nt := terms.length
  let nb := brs.length
  let blockOf (C : List ℕ) : List ℕ :=
    ((List.range nb).filter fun b => decide ((brs.getD b []).map Prod.fst = C)).map (nt + ·)
  have hmem_blockOf (C : List ℕ) (e : ℕ) :
      e ∈ blockOf C ↔ ∃ b < nb, e = nt + b ∧ (brs.getD b []).map Prod.fst = C := by
    simp only [blockOf, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨b, ⟨hb, hC⟩, rfl⟩; exact ⟨b, hb, rfl, hC⟩
    · rintro ⟨b, hb, rfl, hC⟩; exact ⟨b, ⟨hb, hC⟩, rfl⟩
  have heval_iff (y : BitString n) :
      c.eval Unbounded.interpretation y 0 = true ↔
        ∃ t < nt, ∀ u ∈ terms.getD t [],
          ∀ cl ∈ weftCNF d n gates u.1 (!u.2), ∃ v ∈ cl,
            (evalCode Unbounded.interpretation false (List.ofFn y) gates).getD v.1 false = v.2 := by
    rw [c.eval_eq_getD Unbounded.interpretation false]
    have hnot_f :
        (evalCode Unbounded.interpretation false (List.ofFn y) gates).getD o false = true ↔
          ¬ ((evalCode Unbounded.interpretation false (List.ofFn y) gates).getD o false =
            false) := by
      cases (evalCode Unbounded.interpretation false (List.ofFn y) gates).getD o false <;> simp
    rw [hnot_f, hterms_ev (List.ofFn y) List.length_ofFn]
    push Not
    constructor
    · rintro ⟨T, hT, hTbad⟩
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hT
      refine ⟨t, ht, fun u hu => ?_⟩
      rw [List.getD_eq_getElem _ _ ht] at hu
      have hu_ne := hTbad u hu
      have hu_val : (evalCode Unbounded.interpretation false (List.ofFn y) gates).getD u.1 false =
          !u.2 := by
        rcases u with ⟨u1, u2⟩
        dsimp only at hu_ne ⊢
        cases h0 : (evalCode Unbounded.interpretation false (List.ofFn y) gates).getD u1 false <;>
          cases u2 <;> first | rfl | exact absurd h0 hu_ne
      obtain ⟨hult, huw, hud⟩ := hterms_bd _ (List.getElem_mem ht) u hu
      have hu_spec := (weftCNF_spec (r := d) (t := 0) c.isCodeFrom_code (!u.2)
        hult huw (hud.trans ho_dep)).2 (List.ofFn y) List.length_ofFn
      exact hu_spec.mp hu_val
    · rintro ⟨t, ht, hsat⟩
      refine ⟨terms[t], List.getElem_mem ht, fun u hu => ?_⟩
      have hu' : u ∈ terms.getD t [] := by rwa [List.getD_eq_getElem _ _ ht]
      obtain ⟨hult, huw, hud⟩ := hterms_bd _ (List.getElem_mem ht) u hu
      have hu_spec := (weftCNF_spec (r := d) (t := 0) c.isCodeFrom_code (!u.2)
        hult huw (hud.trans ho_dep)).2 (List.ofFn y) List.length_ofFn
      have hval := hu_spec.mpr (hsat u hu')
      intro heq
      rw [hval] at heq
      cases hb : u.2 <;> rw [hb] at heq <;> cases heq
  rw [mem_HittingSet_iff, mem_WCS]
  unfold wcs2ToHittingSet
  dsimp only
  rw [ho_eq]
  change (∃ Z : Finset ℕ,
      (HittingSetSystem.mk (nt + nb) _).IsHittingSet Z ∧ Z.card ≤ 1 + idxs.length) ↔ _
  constructor
  · rintro ⟨Z, ⟨hZlt, hZhit⟩, hZcard⟩
    -- Partition `Z` across the `1 + idxs.length` pairwise disjoint blocks.
    have hhit_top : ∃ t ∈ Z, t < nt := by
      obtain ⟨t, htZ, htM⟩ := hZhit (List.range nt)
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)))
      exact ⟨t, htZ, List.mem_range.mp htM⟩
    have hhit_blk : ∀ C ∈ idxs,
        ∃ b < nb, nt + b ∈ Z ∧ (brs.getD b []).map Prod.fst = C := by
      intro C hC
      obtain ⟨e, heZ, heM⟩ := hZhit (blockOf C)
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨C, hC, rfl⟩))))
      obtain ⟨b, hb, rfl, hCb⟩ := (hmem_blockOf C e).mp heM
      exact ⟨b, hb, heZ, hCb⟩
    choose! t0 ht0Z ht0lt using hhit_top
    choose! bOf hbOf_lt hbOf_mem hbOf_C using hhit_blk
    -- Because all chosen elements lie in disjoint blocks and `Z.card ≤ 1 + idxs.length`,
    -- `Z` equals `{t0} ∪ {nt + bOf C | C ∈ idxs}` with no extras.
    let picked : Finset ℕ := insert t0 (idxs.toFinset.image fun C => nt + bOf C)
    have hpicked_sub : picked ⊆ Z := by
      intro e he
      simp only [picked, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at he
      rcases he with rfl | ⟨C, hC, rfl⟩
      · exact ht0Z
      · exact hbOf_mem C hC
    have hpicked_card : picked.card = 1 + idxs.length := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn,
        List.toFinset_card_of_nodup (nodup_indexLists d kk), Nat.add_comm]
      · intro C₁ hC₁ C₂ hC₂ heq
        have hb_eq : bOf C₁ = bOf C₂ := Nat.add_left_cancel heq
        rw [← hbOf_C C₁ (List.mem_toFinset.mp hC₁),
          ← hbOf_C C₂ (List.mem_toFinset.mp hC₂), hb_eq]
      · simp only [Finset.mem_image, List.mem_toFinset]
        rintro ⟨C, _, heq⟩
        omega
    have hZ_eq : Z = picked := (Finset.eq_of_subset_of_card_le hpicked_sub (by omega)).symm
    have hZ_uniq_top : ∀ t ∈ Z, t < nt → t = t0 := by
      intro t htZ htlt
      rw [hZ_eq] at htZ
      simp only [picked, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at htZ
      rcases htZ with rfl | ⟨C, _, heq⟩
      · rfl
      · omega
    have hZ_uniq_blk : ∀ C ∈ idxs, ∀ b < nb, nt + b ∈ Z →
        (brs.getD b []).map Prod.fst = C → b = bOf C := by
      intro C hC b _ hbZ hbC
      rw [hZ_eq] at hbZ
      simp only [picked, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hbZ
      rcases hbZ with heq | ⟨C', hC', heq⟩
      · omega
      · have hbeq : b = bOf C' := Nat.add_left_cancel heq.symm
        have hCC' : C = C' := by rw [← hbC, hbeq, hbOf_C C' hC']
        rw [hbeq, hCC']
    -- Pairwise consistency of chosen brackets for distinct index lists.
    have hcons : ∀ C₁ ∈ idxs, ∀ C₂ ∈ idxs, C₁ ≠ C₂ →
        consistent (brs.getD (bOf C₁) []) (brs.getD (bOf C₂) []) = true := by
      intro C₁ hC₁ C₂ hC₂ hne
      by_contra hbad
      have hbadf : consistent (brs.getD (bOf C₁) []) (brs.getD (bOf C₂) []) = false :=
        Bool.eq_false_iff.mpr hbad
      let S := (blockOf C₁).filter (fun e => decide (e ≠ nt + bOf C₁)) ++
        (blockOf C₂).filter (fun e => decide (e ≠ nt + bOf C₂))
      obtain ⟨e, heZ, heS⟩ := hZhit S (by
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_flatMap.mpr ⟨bOf C₁, List.mem_range.mpr (hbOf_lt C₁ hC₁), ?_⟩
        refine List.mem_flatMap.mpr ⟨bOf C₂, List.mem_range.mpr (hbOf_lt C₂ hC₂), ?_⟩
        have h1C := hbOf_C C₁ hC₁
        have h2C := hbOf_C C₂ hC₂
        dsimp only [brs, kk] at h1C h2C hbadf
        simp only [h1C, h2C, hne, decide_false, Bool.not_false, hbadf,
          Bool.and_self, ↓reduceIte, List.mem_singleton]
        rfl)
      rcases List.mem_append.mp heS with h1 | h2
      · simp only [List.mem_filter, decide_eq_true_eq] at h1
        obtain ⟨b, hb, rfl, hbC⟩ := (hmem_blockOf C₁ e).mp h1.1
        exact h1.2 (congrArg (nt + ·) (hZ_uniq_blk C₁ hC₁ b hb heZ hbC))
      · simp only [List.mem_filter, decide_eq_true_eq] at h2
        obtain ⟨b, hb, rfl, hbC⟩ := (hmem_blockOf C₂ e).mp h2.1
        exact h2.2 (congrArg (nt + ·) (hZ_uniq_blk C₂ hC₂ b hb heZ hbC))
    -- Recover the increasing selected positions `u` from singleton index lists `[j]`.
    have hsing : ∀ j < kk, ∃ s < n, brs.getD (bOf [j]) [] = [(j, s)] := by
      intro j hj
      have hC : [j] ∈ idxs :=
        mem_indexLists.mpr ⟨by simp [Nat.one_le_two_pow], by simpa using hj⟩
      have hmap := hbOf_C [j] hC
      obtain ⟨⟨j', s⟩, hPeq, hj'⟩ := List.map_eq_singleton_iff.mp hmap
      dsimp only at hj'
      subst hj'
      have hPmem : brs.getD (bOf [j']) [] ∈ brs := by
        rw [List.getD_eq_getElem _ _ (hbOf_lt [j'] hC)]
        exact List.getElem_mem _
      have hs := ((mem_brackets.mp hPmem).2 (j', s) (by rw [hPeq]; simp)).2
      exact ⟨s, hs, hPeq⟩
    choose! u hun huP using hsing
    have hpairs : ∀ C ∈ idxs, ∀ p ∈ brs.getD (bOf C) [], p.1 < kk ∧ p.2 = u p.1 := by
      intro C hC p hp
      have hPmem : brs.getD (bOf C) [] ∈ brs := by
        rw [List.getD_eq_getElem _ _ (hbOf_lt C hC)]
        exact List.getElem_mem _
      have hp1 : p.1 < kk := ((mem_brackets.mp hPmem).2 p hp).1
      refine ⟨hp1, ?_⟩
      by_cases hCeq : C = [p.1]
      · rw [hCeq, huP p.1 hp1, List.mem_singleton] at hp
        exact congrArg Prod.snd hp
      · have hC1 : [p.1] ∈ idxs :=
          mem_indexLists.mpr ⟨by simp [Nat.one_le_two_pow], by simpa using hp1⟩
        have hok := (consistent_iff.mp (hcons C hC [p.1] hC1 hCeq)) p hp (p.1, u p.1)
          (by rw [huP p.1 hp1]; simp)
        exact ((pairOk_iff _ _).mp hok).1.1 rfl
    have hmono : StrictMonoOn u (Set.Iio kk) := by
      intro i hi j hj hij
      have hCi : [i] ∈ idxs :=
        mem_indexLists.mpr ⟨by simp [Nat.one_le_two_pow], by simpa using hi⟩
      have hCj : [j] ∈ idxs :=
        mem_indexLists.mpr ⟨by simp [Nat.one_le_two_pow], by simpa using hj⟩
      have hne : ([i] : List ℕ) ≠ [j] := by simp [Nat.ne_of_lt hij]
      have hok := (consistent_iff.mp (hcons [i] hCi [j] hCj hne))
        (i, u i) (by rw [huP i hi]; simp) (j, u j) (by rw [huP j hj]; simp)
      exact ((pairOk_iff _ _).mp hok).2.1 hij
    have hkk_eq : kk = k := by
      have := (weight_selectedInput hmono hun).symm.trans_le (BitString.weight_le_length _)
      omega
    refine ⟨selectedInput n kk u, hkk_eq ▸ weight_selectedInput hmono hun, ?_⟩
    rw [heval_iff]
    refine ⟨t0, ht0lt, fun v hv cl hcl => ?_⟩
    let S := ((List.range nt).filter fun t' => decide (t' ≠ t0)) ++
      ((List.range nb).filter fun b =>
        cl.any fun w =>
          (kleeneEval (knowList n kk (brs.getD b [])) gates).getD w.1 none == some w.2).map
        (nt + ·)
    obtain ⟨e, heZ, heS⟩ := hZhit S (by
      refine List.mem_append_right _ ?_
      refine List.mem_flatMap.mpr ⟨t0, List.mem_range.mpr ht0lt, ?_⟩
      refine List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨cl, hcl, rfl⟩⟩)
    rcases List.mem_append.mp heS with h1 | h2
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at h1
      exact absurd (hZ_uniq_top e heZ h1.1) h1.2
    · simp only [List.mem_map, List.mem_filter, List.mem_range, List.any_eq_true,
        beq_iff_eq] at h2
      obtain ⟨b, ⟨hb, ⟨w, hwcl, hwkleene⟩⟩, rfl⟩ := h2
      have hPmem : brs.getD b [] ∈ brs := by
        rw [List.getD_eq_getElem _ _ hb]; exact List.getElem_mem _
      have hCmem : (brs.getD b []).map Prod.fst ∈ idxs := by
        obtain ⟨hlen, hlt⟩ := mem_brackets.mp hPmem
        refine mem_indexLists.mpr ⟨by simpa using hlen, fun j hj => ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
        exact (hlt p hp).1
      have hbeq : b = bOf ((brs.getD b []).map Prod.fst) :=
        hZ_uniq_blk _ hCmem b hb heZ rfl
      have hPu : ∀ p ∈ brs.getD b [], p.1 < kk ∧ p.2 = u p.1 := by
        rw [hbeq]; exact hpairs _ hCmem
      have hF2 : List.Forall₂ Approx (knowList n kk (brs.getD b []))
          (List.ofFn (selectedInput n kk u)) := by
        have hk_eq : knowList n kk (brs.getD b []) =
            (List.finRange n).map fun i : Fin n => know kk (brs.getD b []) i.1 := by
          refine List.ext_getElem (by rw [length_knowList, List.length_map, List.length_finRange])
            fun s hs _ => by
              have hsn : s < n := by rwa [length_knowList] at hs
              rw [← List.getD_eq_getElem _ none hs, getD_knowList _ hsn, List.getElem_map,
                List.getElem_finRange]
              rfl
        rw [hk_eq, List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
          List.forall₂_same]
        intro s _
        cases hkb : know kk (brs.getD b []) s.1 with
        | none => intro _ h; cases h
        | some bv =>
          have hsel : selectedInput n kk u s = bv := by
            have := know_sound hmono hPu hkb
            simpa [selectedInput] using this.symm
          rw [hsel]
          intro _ h; cases h; rfl
      have happrox := approx_kleeneEval hF2 (length_eq_arity_of_isCodeFrom c.isCodeFrom_code) w.1
      rw [hwkleene] at happrox
      exact ⟨w, hwcl, (approx_some.mp happrox).symm⟩
  · rintro ⟨y, hywt, hyeval⟩
    have hkn : k ≤ n := hywt ▸ BitString.weight_le_length y
    have hkk_eq : kk = k := Nat.min_eq_right (by omega)
    obtain ⟨u, hmono, hun, rfl⟩ := exists_eq_selectedInput y hywt
    rw [heval_iff] at hyeval
    obtain ⟨t0, ht0lt, ht0sat⟩ := hyeval
    -- Correct bracket index for each index list `C ∈ idxs`.
    have hb_ex : ∀ C ∈ idxs, ∃ b < nb, brs.getD b [] = C.map fun j => (j, u j) := by
      intro C hC
      have hPmem : (C.map fun j => (j, u j)) ∈ brs := by
        obtain ⟨hlen, hlt⟩ := mem_indexLists.mp hC
        refine mem_brackets.mpr ⟨by simpa using hlen, fun p hp => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        have hj' : j < k := hkk_eq ▸ hlt j hj
        exact ⟨hlt j hj, hun j hj'⟩
      obtain ⟨b, hb, hbeq⟩ := List.getElem_of_mem hPmem
      exact ⟨b, hb, by rw [List.getD_eq_getElem _ _ hb, hbeq]⟩
    choose! bOf hbOf_lt hbOf_eq using hb_ex
    let Z : Finset ℕ := insert t0 (idxs.toFinset.image fun C => nt + bOf C)
    have hZcard : Z.card ≤ 1 + idxs.length := by
      calc Z.card ≤ (idxs.toFinset.image fun C => nt + bOf C).card + 1 :=
            Finset.card_insert_le t0 _
        _ = 1 + (idxs.toFinset.image fun C => nt + bOf C).card := Nat.add_comm _ _
        _ ≤ 1 + idxs.toFinset.card := Nat.add_le_add_left Finset.card_image_le 1
        _ ≤ 1 + idxs.length := Nat.add_le_add_left (List.toFinset_card_le _) 1
    refine ⟨Z, ⟨?_, ?_⟩, hZcard⟩
    · intro e he
      simp only [Z, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at he
      rcases he with rfl | ⟨C, hC, rfl⟩
      · exact Nat.lt_add_right nb ht0lt
      · exact Nat.add_lt_add_left (hbOf_lt C hC) nt
    · intro M hM
      rcases List.mem_append.mp hM with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | hblk
          · exact ⟨t0, Finset.mem_insert_self _ _, List.mem_range.mpr ht0lt⟩
          · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hblk
            refine ⟨nt + bOf C, Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨C, List.mem_toFinset.mpr hC, rfl⟩), ?_⟩
            refine (hmem_blockOf C _).mpr ⟨bOf C, hbOf_lt C hC, rfl, ?_⟩
            rw [hbOf_eq C hC, List.map_map]; exact List.map_id C
        · obtain ⟨b₁, hb₁, h2'⟩ := List.mem_flatMap.mp h2
          obtain ⟨b₂, hb₂, h2''⟩ := List.mem_flatMap.mp h2'
          have hb₁lt : b₁ < nb := List.mem_range.mp hb₁
          have hb₂lt : b₂ < nb := List.mem_range.mp hb₂
          let P₁ := brs.getD b₁ []
          let P₂ := brs.getD b₂ []
          let C₁ := P₁.map Prod.fst
          let C₂ := P₂.map Prod.fst
          by_cases hcond : (!decide (C₁ = C₂) && !consistent P₁ P₂) = true
          · dsimp only [P₁, P₂, C₁, C₂, brs, kk] at hcond
            simp only [hcond, ↓reduceIte, List.mem_singleton] at h2''
            subst h2''
            have hC₁mem : C₁ ∈ idxs := by
              have hP1 : P₁ ∈ brs := by
                dsimp only [P₁]; rw [List.getD_eq_getElem _ _ hb₁lt]; exact List.getElem_mem _
              obtain ⟨hlen, hlt⟩ := mem_brackets.mp hP1
              refine mem_indexLists.mpr ⟨by simpa [C₁] using hlen, fun j hj => ?_⟩
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj; exact (hlt p hp).1
            have hC₂mem : C₂ ∈ idxs := by
              have hP2 : P₂ ∈ brs := by
                dsimp only [P₂]; rw [List.getD_eq_getElem _ _ hb₂lt]; exact List.getElem_mem _
              obtain ⟨hlen, hlt⟩ := mem_brackets.mp hP2
              refine mem_indexLists.mpr ⟨by simpa [C₂] using hlen, fun j hj => ?_⟩
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj; exact (hlt p hp).1
            have hcons_corr :
                consistent (brs.getD (bOf C₁) []) (brs.getD (bOf C₂) []) = true := by
              rw [hbOf_eq C₁ hC₁mem, hbOf_eq C₂ hC₂mem, consistent_iff]
              intro p hp q hq
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
              have hi' : i < k := hkk_eq ▸ (mem_indexLists.mp hC₁mem).2 i hi
              have hj' : j < k := hkk_eq ▸ (mem_indexLists.mp hC₂mem).2 j hj
              rw [pairOk_iff]
              exact ⟨(hmono.injOn.eq_iff hi' hj').symm,
                (hmono.lt_iff_lt (Set.mem_Iio.mpr hi') (Set.mem_Iio.mpr hj')).symm⟩
            have hnot_cons : consistent P₁ P₂ = false := by
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
              exact hcond.2
            by_cases h1eq : bOf C₁ = b₁
            · have h2ne : bOf C₂ ≠ b₂ := fun h2eq => by
                rw [h1eq, h2eq] at hcons_corr
                rw [hcons_corr] at hnot_cons; cases hnot_cons
              refine ⟨nt + bOf C₂, Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨C₂, List.mem_toFinset.mpr hC₂mem, rfl⟩),
                List.mem_append_right _ (List.mem_filter.mpr ⟨?_, by
                  simp only [decide_eq_true_eq, ne_eq]
                  intro h; exact h2ne (Nat.add_left_cancel h)⟩)⟩
              refine (hmem_blockOf C₂ _).mpr ⟨bOf C₂, hbOf_lt C₂ hC₂mem, rfl, ?_⟩
              rw [hbOf_eq C₂ hC₂mem, List.map_map]; exact List.map_id C₂
            · refine ⟨nt + bOf C₁, Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨C₁, List.mem_toFinset.mpr hC₁mem, rfl⟩),
                List.mem_append_left _ (List.mem_filter.mpr ⟨?_, by
                  simp only [decide_eq_true_eq, ne_eq]
                  intro h; exact h1eq (Nat.add_left_cancel h)⟩)⟩
              refine (hmem_blockOf C₁ _).mpr ⟨bOf C₁, hbOf_lt C₁ hC₁mem, rfl, ?_⟩
              rw [hbOf_eq C₁ hC₁mem, List.map_map]; exact List.map_id C₁
          · dsimp only [P₁, P₂, C₁, C₂, brs, kk] at hcond
            simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte,
              List.not_mem_nil] at h2''
      · obtain ⟨t, ht, h3'⟩ := List.mem_flatMap.mp h3
        obtain ⟨v, hv, h3''⟩ := List.mem_flatMap.mp h3'
        obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp h3''
        by_cases ht_eq : t = t0
        · rw [ht_eq] at hv ⊢
          obtain ⟨w, hwcl, hweval⟩ := ht0sat v hv cl hcl
          have hv' : v ∈ terms[t0] := by rwa [← List.getD_eq_getElem _ _ ht0lt]
          obtain ⟨hvlt, hvw, hvd⟩ := hterms_bd _ (List.getElem_mem ht0lt) v hv'
          obtain ⟨hwlt, hww, hwd⟩ :=
            (weftCNF_spec (r := d) (t := 0) c.isCodeFrom_code (!v.2)
              hvlt hvw (hvd.trans ho_dep)).1 cl hcl w hwcl
          have hsd : (WeftOne.smallDepths d n gates).getD w.1 (d + 1) ≤ d :=
            (WeftOne.getD_smallDepths_le c.isCodeFrom_code hwlt (Nat.eq_zero_of_le_zero hww)).trans
              (hwd.trans (hvd.trans ho_dep))
          obtain ⟨S, hScard, hSlt, hSdet⟩ :=
            WeftOne.exists_determining c.isCodeFrom_code hsd le_rfl
          obtain ⟨J, hJcard, hJlt, hJknow⟩ := exists_cover hmono S
          have hJlen : J.toList.length ≤ 2 ^ (d + 1) := by
            rw [Finset.length_toList, pow_succ, mul_comm]
            exact hJcard.trans (Nat.mul_le_mul_left 2 hScard)
          have hJmem : J.toList ∈ idxs :=
            mem_indexLists.mpr ⟨hJlen, fun j hj =>
              hkk_eq.symm ▸ hJlt j (Finset.mem_toList.mp hj)⟩
          have hJP : ∀ j ∈ J, (j, u j) ∈ brs.getD (bOf J.toList) [] := fun j hj => by
            rw [hbOf_eq J.toList hJmem]
            exact List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩
          have hPu : ∀ p ∈ brs.getD (bOf J.toList) [], p.1 < k ∧ p.2 = u p.1 := by
            intro p hp
            rw [hbOf_eq J.toList hJmem] at hp
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
            exact ⟨hJlt j (Finset.mem_toList.mp hj), rfl⟩
          have hdet := hSdet (List.ofFn (selectedInput n k u))
            (knowList n kk (brs.getD (bOf J.toList) [])) List.length_ofFn
            (length_knowList n kk _) fun s hs => by
            rw [getD_knowList _ (hSlt s hs), getD_ofFn_selectedInput u (hSlt s hs), hkk_eq]
            obtain ⟨bv, hbv⟩ := Option.ne_none_iff_exists'.mp (hJknow _ hJP s hs)
            rw [hbv, know_sound hmono hPu hbv]
          rw [hweval] at hdet
          refine ⟨nt + bOf J.toList, Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨J.toList, List.mem_toFinset.mpr hJmem, rfl⟩),
            List.mem_append_right _ ?_⟩
          refine List.mem_map.mpr ⟨bOf J.toList, List.mem_filter.mpr
            ⟨List.mem_range.mpr (hbOf_lt J.toList hJmem),
              List.any_eq_true.mpr ⟨w, hwcl, by simpa using hdet⟩⟩, rfl⟩
        · refine ⟨t0, Finset.mem_insert_self _ _, List.mem_append_left _
            (List.mem_filter.mpr ⟨List.mem_range.mpr ht0lt, by simp [Ne.symm ht_eq]⟩)⟩

/-! ### Polynomial-time computability of `wcs2ToHittingSet d` -/

private lemma computableInPolyTime_wcs2ToHittingSet (d : ℕ) :
    ComputableInPolyTime (wcs2ToHittingSet d) (encWCS 2 d) encHittingSet := by
  have hwc := encWCS_circuit_polyTime (t := 2) (d := d) .id'
  have hn := WeftCircuit.computableInPolyTime_numInputs hwc
  have hg := WeftCircuit.computableInPolyTime_gates hwc
  have houts := WeftCircuit.computableInPolyTime_outputs hwc
  have hk := encWCS_weight_polyTime (t := 2) (d := d) .id'
  have ho : ComputableInPolyTime
      (fun x : WCSInstance 2 d => x.circuit.toCircuit.2.code.2.getD 0 0) (encWCS 2 d) encNat :=
    listGetDWithInput houts (const 0) 0
  have hkk : ComputableInPolyTime
      (fun x : WCSInstance 2 d => min (x.circuit.toCircuit.1 + 1) x.weight)
      (encWCS 2 d) encUnary := by fun_prop
  have hterms : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      weftCNF d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
        (x.circuit.toCircuit.2.code.2.getD 0 0) false)
      (encWCS 2 d) (encList (encList (encPair encNat encBool))) :=
    poly_weftCNF d hn hg ho (const false)
  have hpairs : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      pairs x.circuit.toCircuit.1 (min (x.circuit.toCircuit.1 + 1) x.weight))
      (encWCS 2 d) (encList (encPair encUnary encUnary)) := by
    unfold pairs
    refine flatMapWithInput (range.comp hkk) ?_
    refine mapWithInput (range.comp (hn.comp (fst (encWCS 2 d) encUnary))) ?_
    exact ((snd (encWCS 2 d) encUnary).comp (fst _ _)).prod (snd _ _)
  let brsOf (x : WCSInstance 2 d) :=
    brackets d x.circuit.toCircuit.1 (min (x.circuit.toCircuit.1 + 1) x.weight)
  let ntOf (x : WCSInstance 2 d) :=
    (weftCNF d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
      (x.circuit.toCircuit.2.code.2.getD 0 0) false).length
  let blkOf (x : WCSInstance 2 d) (C : List ℕ) :=
    ((List.range (brsOf x).length).filter fun b =>
      decide (((brsOf x).getD b []).map Prod.fst = C)).map (ntOf x + ·)
  have hbrs : ComputableInPolyTime brsOf
      (encWCS 2 d) (encList (encList (encPair encUnary encUnary))) :=
    ComputableInPolyTime.listsUpTo hpairs _
  have hidxs : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      indexLists d (min (x.circuit.toCircuit.1 + 1) x.weight))
      (encWCS 2 d) (encList (encList encUnary)) :=
    ComputableInPolyTime.listsUpTo (range.comp hkk) _
  have hnt : ComputableInPolyTime ntOf (encWCS 2 d) encUnary :=
    (length (enc := encList (encPair encNat encBool))).comp hterms
  have hnb : ComputableInPolyTime (fun x : WCSInstance 2 d => (brsOf x).length)
      (encWCS 2 d) encUnary := (length (enc := encList (encPair encUnary encUnary))).comp hbrs
  have hblockOf : ComputableInPolyTime (fun p : WCSInstance 2 d × List ℕ => blkOf p.1 p.2)
      (encPair (encWCS 2 d) (encList encUnary)) (encList encUnary) := by
    let E1 := encPair (encWCS 2 d) (encList encUnary)
    have hfilt : ComputableInPolyTime (fun p : WCSInstance 2 d × List ℕ =>
        (List.range (brsOf p.1).length).filter fun b =>
          decide (((brsOf p.1).getD b []).map Prod.fst = p.2)) E1 (encList encUnary) := by
      refine filterWithInput (range.comp (hnb.comp (fst _ _))) ?_
      have hP := listGetDWithInput (hbrs.comp ((fst _ _).comp (fst E1 encUnary)))
        (snd E1 encUnary) []
      have hC : ComputableInPolyTime (fun q : (WCSInstance 2 d × List ℕ) × ℕ =>
          ((brsOf q.1.1).getD q.2 []).map Prod.fst) (encPair E1 encUnary) (encList encUnary) :=
        mapWithInput hP ((fst encUnary encUnary).comp (snd _ _))
      exact decide_eq' hC ((snd _ _).comp (fst E1 encUnary))
    refine mapWithInput hfilt ?_
    exact unary_add.comp ((hnt.comp ((fst _ _).comp (fst E1 encUnary))).prod (snd E1 encUnary))
  have hblockSets : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      List.range (ntOf x) :: (indexLists d (min (x.circuit.toCircuit.1 + 1) x.weight)).map
        (blkOf x)) (encWCS 2 d) (encList (encList encUnary)) :=
    (ComputableInPolyTime.cons (encList encUnary)).comp
      ((range.comp hnt).prod (mapWithInput hidxs hblockOf))
  have hconsSets : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      (List.range (brsOf x).length).flatMap fun b₁ =>
        (List.range (brsOf x).length).flatMap fun b₂ =>
          let P₁ := (brsOf x).getD b₁ []
          let P₂ := (brsOf x).getD b₂ []
          let C₁ := P₁.map Prod.fst
          let C₂ := P₂.map Prod.fst
          if !decide (C₁ = C₂) && !consistent P₁ P₂ then
            [(blkOf x C₁).filter (fun e => decide (e ≠ ntOf x + b₁)) ++
              (blkOf x C₂).filter (fun e => decide (e ≠ ntOf x + b₂))]
          else [])
      (encWCS 2 d) (encList (encList encUnary)) := by
    refine flatMapWithInput (range.comp hnb) ?_
    let E1 := encPair (encWCS 2 d) encUnary
    refine flatMapWithInput (range.comp (hnb.comp (fst _ _))) ?_
    let E2 := encPair E1 encUnary
    have hx := (fst (encWCS 2 d) encUnary).comp (fst E1 encUnary)
    have hb₁ := (snd (encWCS 2 d) encUnary).comp (fst E1 encUnary)
    have hb₂ := snd E1 encUnary
    have hP₁ := listGetDWithInput (hbrs.comp hx) hb₁ []
    have hP₂ := listGetDWithInput (hbrs.comp hx) hb₂ []
    have hC₁ : ComputableInPolyTime (fun q : (WCSInstance 2 d × ℕ) × ℕ =>
        ((brsOf q.1.1).getD q.1.2 []).map Prod.fst) E2 (encList encUnary) :=
      mapWithInput hP₁ ((fst encUnary encUnary).comp (snd _ _))
    have hC₂ : ComputableInPolyTime (fun q : (WCSInstance 2 d × ℕ) × ℕ =>
        ((brsOf q.1.1).getD q.2 []).map Prod.fst) E2 (encList encUnary) :=
      mapWithInput hP₂ ((fst encUnary encUnary).comp (snd _ _))
    have hcond := bool_and.comp
      ((bool_not.comp (decide_eq' hC₁ hC₂)).prod
        (bool_not.comp (computableInPolyTime_consistent hP₁ hP₂)))
    have hblk1 := hblockOf.comp (hx.prod hC₁)
    have hblk2 := hblockOf.comp (hx.prod hC₂)
    have hf1 : ComputableInPolyTime (fun q : (WCSInstance 2 d × ℕ) × ℕ =>
        (blkOf q.1.1 (((brsOf q.1.1).getD q.1.2 []).map Prod.fst)).filter fun e =>
          decide (e ≠ ntOf q.1.1 + q.1.2)) E2 (encList encUnary) := by
      refine filterWithInput hblk1 ?_
      exact (bool_not.comp (unary_eq' (snd E2 encUnary)
        (unary_add.comp ((hnt.comp (hx.comp (fst E2 encUnary))).prod
          (hb₁.comp (fst E2 encUnary)))))).of_enc_eq fun _ => by simp
    have hf2 : ComputableInPolyTime (fun q : (WCSInstance 2 d × ℕ) × ℕ =>
        (blkOf q.1.1 (((brsOf q.1.1).getD q.2 []).map Prod.fst)).filter fun e =>
          decide (e ≠ ntOf q.1.1 + q.2)) E2 (encList encUnary) := by
      refine filterWithInput hblk2 ?_
      exact (bool_not.comp (unary_eq' (snd E2 encUnary)
        (unary_add.comp ((hnt.comp (hx.comp (fst E2 encUnary))).prod
          (hb₂.comp (fst E2 encUnary)))))).of_enc_eq fun _ => by simp
    have hsing := (ComputableInPolyTime.cons (encList encUnary)).comp
      (((listAppend encUnary).comp (hf1.prod hf2)).prod (const []))
    exact hcond.ite' hsing (const [])
  have hsatSets : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      let n := x.circuit.toCircuit.1
      let gates := x.circuit.toCircuit.2.code.1
      let o := x.circuit.toCircuit.2.code.2.getD 0 0
      let kk := min (n + 1) x.weight
      let terms := weftCNF d n gates o false
      let brs := brackets d n kk
      let nt := terms.length
      let nb := brs.length
      (List.range nt).flatMap fun t =>
        (terms.getD t []).flatMap fun u =>
          (weftCNF d n gates u.1 (!u.2)).map fun cl =>
            ((List.range nt).filter fun t' => decide (t' ≠ t)) ++
              ((List.range nb).filter fun b =>
                cl.any fun v =>
                  (kleeneEval (knowList n kk (brs.getD b [])) gates).getD v.1 none == some v.2).map
                (nt + ·))
      (encWCS 2 d) (encList (encList encUnary)) := by
    refine flatMapWithInput (range.comp hnt) ?_
    let E1 := encPair (encWCS 2 d) encUnary
    have hterm := listGetDWithInput (hterms.comp (fst _ _)) (snd _ _) []
    refine flatMapWithInput hterm ?_
    let E2 := encPair E1 (encPair encNat encBool)
    have hx2 := (fst (encWCS 2 d) encUnary).comp (fst E1 (encPair encNat encBool))
    have ht2 := (snd (encWCS 2 d) encUnary).comp (fst E1 (encPair encNat encBool))
    have hu1 := (fst encNat encBool).comp (snd E1 (encPair encNat encBool))
    have hu2 := (snd encNat encBool).comp (snd E1 (encPair encNat encBool))
    have hcls : ComputableInPolyTime (fun q : (WCSInstance 2 d × ℕ) × (ℕ × Bool) =>
        weftCNF d q.1.1.circuit.toCircuit.1 q.1.1.circuit.toCircuit.2.code.1 q.2.1 (!q.2.2))
        E2 (encList (encList (encPair encNat encBool))) :=
      poly_weftCNF d (hn.comp hx2) (hg.comp hx2) hu1 (bool_not.comp hu2)
    refine mapWithInput hcls ?_
    let E3 := encPair E2 (encList (encPair encNat encBool))
    have hx3 := hx2.comp (fst E2 (encList (encPair encNat encBool)))
    have ht3 := ht2.comp (fst E2 (encList (encPair encNat encBool)))
    have hcl3 := snd E2 (encList (encPair encNat encBool))
    have hleft : ComputableInPolyTime
        (fun q : ((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool) =>
          (List.range (ntOf q.1.1.1)).filter fun t' => decide (t' ≠ q.1.1.2))
        E3 (encList encUnary) := by
      refine filterWithInput (range.comp (hnt.comp hx3)) ?_
      exact (bool_not.comp (unary_eq' (snd E3 encUnary)
        (ht3.comp (fst E3 encUnary)))).of_enc_eq fun _ => by simp
    have hfiltB : ComputableInPolyTime
        (fun q : ((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool) =>
          (List.range (brsOf q.1.1.1).length).filter fun b =>
            q.2.any fun v =>
              (kleeneEval (knowList q.1.1.1.circuit.toCircuit.1
                (min (q.1.1.1.circuit.toCircuit.1 + 1) q.1.1.1.weight)
                ((brsOf q.1.1.1).getD b []))
                q.1.1.1.circuit.toCircuit.2.code.1).getD v.1 none == some v.2)
        E3 (encList encUnary) := by
      refine filterWithInput (range.comp (hnb.comp hx3)) ?_
      let E4 := encPair E3 encUnary
      have hx4 := hx3.comp (fst E3 encUnary)
      have hb4 := snd E3 encUnary
      have hP4 := listGetDWithInput (hbrs.comp hx4) hb4 []
      have hkl : ComputableInPolyTime (fun q :
            (((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool)) × ℕ =>
          knowList (q.1.1.1.1.circuit.toCircuit.1)
            (min (q.1.1.1.1.circuit.toCircuit.1 + 1) q.1.1.1.1.weight)
            ((brsOf q.1.1.1.1).getD q.2 []))
          E4 (encList (encOption encBool)) := by
        unfold knowList
        refine mapWithInput (range.comp (hn.comp hx4)) ?_
        exact computableInPolyTime_know (hkk.comp (hx4.comp (fst E4 encUnary)))
          (hP4.comp (fst E4 encUnary)) (snd E4 encUnary)
      have hke := computableInPolyTime_kleeneEval hkl (hg.comp hx4)
      refine anyWithInput (hcl3.comp (fst E3 encUnary)) ?_
      let E5 := encPair E4 (encPair encNat encBool)
      have hval := listGetD_binary (encA := encOption encBool)
        (encL := encList (encOption encBool)) none (hke.comp (fst E4 (encPair encNat encBool)))
        ((fst encNat encBool).comp (snd E4 (encPair encNat encBool)))
      have hsome := (optionSome encBool).comp
        ((snd encNat encBool).comp (snd E4 (encPair encNat encBool)))
      have heq : ComputableInPolyTime (fun q :
            ((((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool)) × ℕ) × (ℕ × Bool) =>
          decide ((kleeneEval (knowList q.1.1.1.1.1.circuit.toCircuit.1
            (min (q.1.1.1.1.1.circuit.toCircuit.1 + 1) q.1.1.1.1.1.weight)
            ((brsOf q.1.1.1.1.1).getD q.1.2 []))
            q.1.1.1.1.1.circuit.toCircuit.2.code.1).getD q.2.1 none = some q.2.2))
          E5 encBool := decide_eq' hval hsome
      exact heq.of_enc_eq fun _ => by simp [Bool.beq_eq_decide_eq]
    have hright : ComputableInPolyTime
        (fun q : ((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool) =>
          ((List.range (brsOf q.1.1.1).length).filter fun b =>
            q.2.any fun v =>
              (kleeneEval (knowList q.1.1.1.circuit.toCircuit.1
                (min (q.1.1.1.circuit.toCircuit.1 + 1) q.1.1.1.weight)
                ((brsOf q.1.1.1).getD b []))
                q.1.1.1.circuit.toCircuit.2.code.1).getD v.1 none == some v.2).map
            (ntOf q.1.1.1 + ·)) E3 (encList encUnary) := by
      refine mapWithInput hfiltB ?_
      exact unary_add.comp ((hnt.comp (hx3.comp (fst E3 encUnary))).prod (snd E3 encUnary))
    exact (listAppend encUnary).comp (hleft.prod hright)
  have hallSets := (listAppend (encList encUnary)).comp
    (((listAppend (encList encUnary)).comp (hblockSets.prod hconsSets)).prod hsatSets)
  have hnum := unary_add.comp (hnt.prod hnb)
  have hbd := unary_to_binary.comp
    (unary_add.comp ((const 1).prod ((length (enc := encList encUnary)).comp hidxs)))
  exact (computableInPolyTime_hsInstMk (computableInPolyTime_hsMk hnum hallSets) hbd).of_enc_eq
    fun _ => rfl

/-- **Theorem `the:hs_para` (hardness half)**: Hitting Set parameterized by `λ` is `W[2]`-hard. -/
theorem HittingSet_w2Hard :
    WHard 2 encHittingSet HittingSetInstance.bound HittingSet := by
  rw [wHard_iff]
  intro d
  refine FPTReducible.of_computableInPolyTime (computableInPolyTime_wcs2ToHittingSet d)
    (h := fun k => (k + 1) ^ 2 ^ (d + 1) + 1) (fun x => ?_)
    (fun x => (wcs2ToHittingSet_mem_iff d x).symm)
  have hsz := WCS.ToClique.size_le d x.circuit.toCircuit.1 x.weight
  unfold WCS.ToClique.size at hsz
  unfold wcs2ToHittingSet
  dsimp only
  omega

/-- **Theorem `the:hs_para`**: Hitting Set parameterized by `λ` is `W[2]`-complete. -/
theorem HittingSet_w2Complete :
    HittingSet ∈ W 2 encHittingSet HittingSetInstance.bound ∧
      WHard 2 encHittingSet HittingSetInstance.bound HittingSet :=
  ⟨HittingSet_mem_W2, HittingSet_w2Hard⟩

end Papers.arxiv_2112_03605

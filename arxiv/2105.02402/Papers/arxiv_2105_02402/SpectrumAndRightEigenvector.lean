module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Du, Deyuan Meng, Mingjun Du,
   "Characterization of Collective Behaviors for Directed Signed Networks", arXiv:2105.02402 (v1),
   https://arxiv.org/abs/2105.02402. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02402.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directed Harary Cycle-Balance Theorem and Rooted-Subgraph Balance

This module formalizes the directed Harary cycle-balance theorem, sign-vector rigidity on
strongly connected structurally balanced signed digraphs, and the characterization of conditions
`C1 ∨ C2` and `C3` via structural balance of the induced rooted subgraph `G.induce G.rootedSet`
(and `G.rootedSubgraph m hm`) in Lean with standard Lean axioms.

## Main declarations

* `SignedDigraph.IsStronglyConnected.isStructurallyBalanced_iff_forall_isPositiveCycle`:
  directed Harary cycle-balance theorem for strongly connected signed digraphs.
* `SignedDigraph.IsStronglyConnected.signVector_eq_or_eq_neg`:
  uniqueness of the balancing sign vector up to global sign on strongly connected digraphs.
* `SignedDigraph.satisfiesC1_or_satisfiesC2_iff_induce_rootedSet`,
  `SignedDigraph.satisfiesC1_or_satisfiesC2_iff_isStructurallyBalanced_rootedSubgraph`:
  equivalence of `C1 ∨ C2` with structural balance of the rooted component.
* `SignedDigraph.satisfiesC3_iff_isStructurallyUnbalanced_induce_rootedSet`,
  `SignedDigraph.satisfiesC3_iff_isStructurallyUnbalanced_rootedSubgraph`:
  equivalence of `C3` with structural unbalance of the rooted component.

## Source correspondence

* Section II-B (`duwen-v11.tex`, lines 180–227, 241–246) and Section IV (`duwen-v11.tex`,
  lines 313–340): directed Harary cycle-balance characterization of `C1 ∨ C2` and `C3` via
  structural balance of the strongly connected rooted subgraph `𝒢_r`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_02402

namespace SignedDigraph

/-! ### Part 1: Directed Harary Cycle-Balance Theorem and Sign-Vector Rigidity -/

section DirectedHarary

variable {V : Type*}

private def walkProd (G : SignedDigraph V) : List V → ℝ
  | [] => 1
  | [_] => 1
  | u :: v :: rest => G.adjWeight v u * walkProd G (v :: rest)

private lemma walkProd_singleton (G : SignedDigraph V) (u : V) : walkProd G [u] = 1 := rfl

private lemma walkProd_cons_cons (G : SignedDigraph V) (u v : V) (rest : List V) :
    walkProd G (u :: v :: rest) = G.adjWeight v u * walkProd G (v :: rest) := rfl

private lemma walkProd_append_cons (G : SignedDigraph V) :
    ∀ (s : List V) (a : V) (t : List V),
      walkProd G (s ++ a :: t) = walkProd G (s ++ [a]) * walkProd G (a :: t)
  | [], _, _ => by simp [walkProd]
  | [_], _, _ => by simp [walkProd]
  | u :: v :: s, a, t => by
    have ih := walkProd_append_cons G (v :: s) a t
    simp only [List.cons_append] at ih ⊢
    rw [walkProd_cons_cons, ih, walkProd_cons_cons, mul_assoc]

private lemma walkProd_ne_zero_of_isChain (G : SignedDigraph V) :
    ∀ {l : List V}, l.IsChain G.HasEdge → walkProd G l ≠ 0
  | [], _ => one_ne_zero
  | [_], _ => one_ne_zero
  | u :: v :: rest, h => by
    rw [List.isChain_cons_cons] at h
    rw [walkProd_cons_cons]
    exact mul_ne_zero h.1 (walkProd_ne_zero_of_isChain G h.2)

private lemma cycleWeightProd_eq_walkProd (G : SignedDigraph V) (first : V) :
    ∀ (curr : V) (rest : List V),
      (List.zipWith (fun u v ↦ G.adjWeight v u) (curr :: rest) (rest ++ [first])).prod =
        walkProd G ((curr :: rest) ++ [first])
  | curr, [] => by simp [walkProd]
  | curr, next :: tl => by
    simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons]
    rw [cycleWeightProd_eq_walkProd G first next tl, List.cons_append, walkProd_cons_cons]

private lemma walkProd_closed_eq_cycleWeightProd (G : SignedDigraph V) (a : V) (rest : List V) :
    walkProd G ((a :: rest) ++ [a]) = G.cycleWeightProd (a :: rest) := by
  rw [cycleWeightProd_cons, cycleWeightProd_eq_walkProd]

private lemma split_not_nodup {α : Type*} :
    ∀ l : List α, ¬ l.Nodup → ∃ (x : α) (s u v : List α), l = s ++ x :: (u ++ x :: v)
  | [], h => absurd List.nodup_nil h
  | y :: l, h => by
    classical
    by_cases hy : y ∈ l
    · obtain ⟨u, v, huv⟩ := List.mem_iff_append.mp hy
      exact ⟨y, [], u, v, by simpa using huv⟩
    · have hl : ¬ l.Nodup := fun hnd ↦ h (List.nodup_cons.mpr ⟨hy, hnd⟩)
      obtain ⟨x, s, u, v, heq⟩ := split_not_nodup l hl
      exact ⟨x, y :: s, u, v, by simpa using heq⟩

private lemma walkProd_sub_pos_of_forall_pos_cycle (G : SignedDigraph V)
    (hcyc : ∀ c, G.IsDirectedCycle c → G.IsPositiveCycle c) :
    ∀ n : ℕ, ∀ (a : V) (l : List V), l.length ≤ n →
      ((a :: l) ++ [a]).IsChain G.HasEdge → 0 < walkProd G ((a :: l) ++ [a]) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a l hlen hchain
    by_cases hnodup : (a :: l).Nodup
    · have hc_len : 2 ≤ (a :: l).length := by
        cases l with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hchain
          exact absurd hchain.1 (G.irrefl_hasEdge a)
        | cons _ _ => simp
      have hch := List.isChain_append.mp hchain
      have hclose : ∀ hne : a :: l ≠ [],
          G.HasEdge ((a :: l).getLast hne) ((a :: l).head hne) := by
        intro hne
        have hrel := hch.2.2
        rw [List.getLast?_eq_some_getLast hne, List.head?_cons] at hrel
        exact hrel _ rfl _ rfl
      have hpos := (hcyc (a :: l) ⟨hc_len, hnodup, hch.1, hclose⟩).2
      rwa [walkProd_closed_eq_cycleWeightProd]
    · obtain ⟨x, s, u, v, hsplit⟩ := split_not_nodup (a :: l) hnodup
      have hfull : (a :: l) ++ [a] = s ++ (x :: u) ++ (x :: v ++ [a]) := by
        calc (a :: l) ++ [a] = (s ++ x :: (u ++ x :: v)) ++ [a] := by rw [hsplit]
          _ = s ++ (x :: u) ++ (x :: v ++ [a]) := by simp [List.append_assoc]
      have hchain' : ((s ++ (x :: u)) ++ (x :: v ++ [a])).IsChain G.HasEdge := by
        rwa [← hfull]
      have hpart := List.isChain_append.mp hchain'
      have hmid := List.isChain_append.mp hpart.1
      have hinner_chain : ((x :: u) ++ [x]).IsChain G.HasEdge := by
        have hxu_ne : x :: u ≠ [] := List.cons_ne_nil x u
        have hx_edge : G.HasEdge ((x :: u).getLast hxu_ne) x := by
          have hrel := hpart.2.2
          have hs_last : (s ++ x :: u).getLast? = some ((x :: u).getLast hxu_ne) := by
            rw [List.getLast?_append_of_ne_nil _ hxu_ne, List.getLast?_eq_some_getLast hxu_ne]
          rw [hs_last] at hrel
          exact hrel ((x :: u).getLast hxu_ne) rfl x (by simp)
        refine List.isChain_append.mpr ⟨hmid.2.1, List.IsChain.singleton x, ?_⟩
        intro c hc d hd
        rw [List.getLast?_eq_some_getLast hxu_ne, Option.mem_def, Option.some.injEq] at hc
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd
        rw [← hc, ← hd]
        exact hx_edge
      have houter_chain : ((s ++ x :: v) ++ [a]).IsChain G.HasEdge := by
        have hcomb : (s ++ (x :: v ++ [a])).IsChain G.HasEdge := by
          refine List.isChain_append.mpr ⟨hmid.1, hpart.2.1, ?_⟩
          intro c hc d hd
          have hrel := hmid.2.2 c hc x (by simp)
          simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hd
          rwa [← hd]
        simpa [List.append_assoc] using hcomb
      have hlen_split : (a :: l).length = s.length + u.length + v.length + 2 := by
        rw [hsplit]
        simp only [List.length_append, List.length_cons]
        omega
      have hu_lt : u.length < n := by
        simp only [List.length_cons] at hlen_split hlen
        omega
      have hinner_pos : 0 < walkProd G ((x :: u) ++ [x]) :=
        ih u.length hu_lt x u le_rfl hinner_chain
      have hprod_eq : walkProd G ((a :: l) ++ [a]) =
          walkProd G ((x :: u) ++ [x]) * walkProd G ((s ++ x :: v) ++ [a]) := by
        rw [hfull, List.append_assoc s (x :: u) (x :: v ++ [a])]
        have heq1 : (x :: u) ++ (x :: v ++ [a]) = x :: (u ++ x :: (v ++ [a])) := rfl
        rw [heq1, walkProd_append_cons G s x (u ++ x :: (v ++ [a]))]
        have hinner_mul : walkProd G (x :: (u ++ x :: (v ++ [a]))) =
            walkProd G ((x :: u) ++ [x]) * walkProd G (x :: (v ++ [a])) := by
          simpa [List.cons_append, List.append_assoc] using
            walkProd_append_cons G (x :: u) x (v ++ [a])
        have houter_mul : walkProd G ((s ++ x :: v) ++ [a]) =
            walkProd G (s ++ [x]) * walkProd G (x :: (v ++ [a])) := by
          simpa [List.append_assoc] using walkProd_append_cons G s x (v ++ [a])
        rw [hinner_mul, houter_mul]
        ring
      cases s with
      | nil =>
        have hax : a = x := by
          have := congrArg List.head? hsplit
          simpa using this
        subst hax
        have hv_lt : v.length < n := by
          simp only [List.length_nil, zero_add, List.length_cons] at hlen_split hlen
          omega
        have houter_pos : 0 < walkProd G ((a :: v) ++ [a]) :=
          ih v.length hv_lt a v le_rfl (by simpa using houter_chain)
        rw [hprod_eq]
        exact mul_pos hinner_pos (by simpa using houter_pos)
      | cons b s' =>
        have hba : b = a := by
          have := congrArg List.head? hsplit
          simpa using this.symm
        subst hba
        have hsv_lt : (s' ++ x :: v).length < n := by
          simp only [List.length_cons, List.length_append] at hlen_split hlen ⊢
          omega
        have houter_pos : 0 < walkProd G ((b :: (s' ++ x :: v)) ++ [b]) :=
          ih (s' ++ x :: v).length hsv_lt b (s' ++ x :: v) le_rfl (by simpa using houter_chain)
        rw [hprod_eq]
        exact mul_pos hinner_pos (by simpa using houter_pos)

private lemma walkProd_closed_pos_of_forall_pos_cycle (G : SignedDigraph V)
    (hcyc : ∀ c, G.IsDirectedCycle c → G.IsPositiveCycle c)
    {a : V} {l : List V} (hchain : ((a :: l) ++ [a]).IsChain G.HasEdge) :
    0 < walkProd G ((a :: l) ++ [a]) :=
  walkProd_sub_pos_of_forall_pos_cycle G hcyc l.length a l le_rfl hchain

private lemma list_split_endpoints {α : Type*} {p : List α} (hp : p ≠ []) :
    p = [p.head hp] ∨ ∃ l : List α, p = (p.head hp :: l) ++ [p.getLast hp] := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a t =>
    cases t with
    | nil => exact Or.inl rfl
    | cons b r =>
      have hne : b :: r ≠ [] := List.cons_ne_nil b r
      have hlast : (b :: r) = (b :: r).dropLast ++ [(b :: r).getLast hne] :=
        (List.dropLast_concat_getLast hne).symm
      refine Or.inr ⟨(b :: r).dropLast, ?_⟩
      simp only [List.head_cons, List.cons_append]
      congr 1

private lemma walkProd_concat_pos (G : SignedDigraph V)
    (hcyc : ∀ c, G.IsDirectedCycle c → G.IsPositiveCycle c)
    {u w : V} {p q : List V} (hp_ne : p ≠ []) (hq_ne : q ≠ [])
    (hp_ch : p.IsChain G.HasEdge) (hq_ch : q.IsChain G.HasEdge)
    (hp_hd : p.head hp_ne = u) (hp_lt : p.getLast hp_ne = w)
    (hq_hd : q.head hq_ne = w) (hq_lt : q.getLast hq_ne = u) :
    0 < walkProd G p * walkProd G q := by
  rcases list_split_endpoints hp_ne with hp1 | ⟨sp, hp2⟩ <;>
    rcases list_split_endpoints hq_ne with hq1 | ⟨sq, hq2⟩
  · have hp_u : p = [u] := by simpa [hp_hd] using hp1
    have hq_u : q = [w] := by simpa [hq_hd] using hq1
    rw [hp_u, hq_u, walkProd_singleton, walkProd_singleton, mul_one]
    exact zero_lt_one
  · have huw : u = w := by
      have hp_u : p = [u] := by simpa [hp_hd] using hp1
      have hlt' : p.getLast hp_ne = u := by
        simp only [hp_u, List.getLast_singleton]
      exact hlt'.symm.trans hp_lt
    subst huw
    have hp_u : p = [u] := by simpa [hp_hd] using hp1
    have hq_u : q = (u :: sq) ++ [u] := by rwa [hq_hd, hq_lt] at hq2
    rw [hp_u, walkProd_singleton, one_mul, hq_u]
    exact walkProd_closed_pos_of_forall_pos_cycle G hcyc (hq_u ▸ hq_ch)
  · have huw : w = u := by
      have hq_w : q = [w] := by simpa [hq_hd] using hq1
      have hlt' : q.getLast hq_ne = w := by
        simp only [hq_w, List.getLast_singleton]
      exact hlt'.symm.trans hq_lt
    subst huw
    have hq_w : q = [w] := by simpa [hq_hd] using hq1
    have hp_w : p = (w :: sp) ++ [w] := by rwa [hp_hd, hp_lt] at hp2
    rw [hq_w, walkProd_singleton, mul_one, hp_w]
    exact walkProd_closed_pos_of_forall_pos_cycle G hcyc (hp_w ▸ hp_ch)
  · rw [hp_hd, hp_lt] at hp2
    rw [hq_hd, hq_lt] at hq2
    have hch_all : ((u :: (sp ++ w :: sq)) ++ [u]).IsChain G.HasEdge := by
      have hp_ch' : ((u :: sp) ++ [w]).IsChain G.HasEdge := hp2 ▸ hp_ch
      have hq_ch' : ((w :: sq) ++ [u]).IsChain G.HasEdge := hq2 ▸ hq_ch
      have hp_part := List.isChain_append.mp hp_ch'
      have hcomb : ((u :: sp) ++ (w :: sq ++ [u])).IsChain G.HasEdge := by
        refine List.isChain_append.mpr ⟨hp_part.1, hq_ch', ?_⟩
        intro c hc d hd
        have hrel := hp_part.2.2 c hc w (by simp)
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hd
        rwa [← hd]
      simpa [List.append_assoc] using hcomb
    have hpos := walkProd_closed_pos_of_forall_pos_cycle G hcyc hch_all
    have hmul : walkProd G ((u :: (sp ++ w :: sq)) ++ [u]) = walkProd G p * walkProd G q := by
      have h1 : (u :: (sp ++ w :: sq)) ++ [u] = (u :: sp) ++ w :: (sq ++ [u]) := by
        simp [List.append_assoc]
      rw [h1, walkProd_append_cons G (u :: sp) w (sq ++ [u]), ← hp2,
        show (w :: (sq ++ [u])) = q from by simpa [List.cons_append] using hq2.symm]
    rwa [hmul] at hpos

/-- Directed Harary cycle-balance theorem: a strongly connected signed digraph is structurally
balanced if and only if every directed cycle is positive. -/
theorem IsStronglyConnected.isStructurallyBalanced_iff_forall_isPositiveCycle
    {G : SignedDigraph V} (hSC : G.IsStronglyConnected) :
    G.IsStructurallyBalanced ↔ ∀ c, G.IsDirectedCycle c → G.IsPositiveCycle c := by
  refine ⟨fun hbal _ hc ↦ hbal.isPositiveCycle hc, fun hcyc ↦ ?_⟩
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · rw [isStructurallyBalanced_iff_exists_signVector]
    exact ⟨fun i ↦ hEmpty.elim i, fun i ↦ hEmpty.elim i, fun i ↦ hEmpty.elim i⟩
  · rw [isStructurallyBalanced_iff_exists_signVector]
    let r₀ : V := Classical.arbitrary V
    have hex_walk : ∀ u : V, ∃ (p : List V) (hp : p ≠ []),
        p.IsChain G.HasEdge ∧ p.head hp = r₀ ∧ p.getLast hp = u :=
      fun u ↦ List.exists_isChain_ne_nil_of_relationReflTransGen ((hSC r₀).reflTransGen u)
    have hex_ret : ∀ u : V, ∃ (q : List V) (hq : q ≠ []),
        q.IsChain G.HasEdge ∧ q.head hq = u ∧ q.getLast hq = r₀ :=
      fun u ↦ List.exists_isChain_ne_nil_of_relationReflTransGen ((hSC u).reflTransGen r₀)
    choose wp hwp_ne hwp_ch hwp_hd hwp_lt using hex_walk
    choose wq hwq_ne hwq_ch hwq_hd hwq_lt using hex_ret
    let σ : V → ℝ := fun u ↦ if 0 < walkProd G (wp u) then 1 else -1
    have hσ : IsSignVector σ := fun u ↦ by dsimp only [σ]; split_ifs <;> simp
    have hσ_sign : ∀ (u : V) (p : List V) (hp : p ≠ []),
        p.IsChain G.HasEdge → p.head hp = r₀ → p.getLast hp = u →
        (0 < walkProd G p ↔ σ u = 1) := by
      intro u p hp hp_ch hp_hd hp_lt
      have hpq : 0 < walkProd G p * walkProd G (wq u) :=
        walkProd_concat_pos G hcyc hp (hwq_ne u) hp_ch (hwq_ch u) hp_hd hp_lt (hwq_hd u)
          (hwq_lt u)
      have hwpq : 0 < walkProd G (wp u) * walkProd G (wq u) :=
        walkProd_concat_pos G hcyc (hwp_ne u) (hwq_ne u) (hwp_ch u) (hwq_ch u) (hwp_hd u)
          (hwp_lt u) (hwq_hd u) (hwq_lt u)
      dsimp only [σ]
      constructor
      · intro hp_pos
        have hwq_pos : 0 < walkProd G (wq u) :=
          (mul_pos_iff_of_pos_left hp_pos).mp hpq
        have hwp_pos : 0 < walkProd G (wp u) :=
          (mul_pos_iff_of_pos_left hwq_pos).mp (by rw [mul_comm]; exact hwpq)
        simp [hwp_pos]
      · intro hσu
        have hwp_pos : 0 < walkProd G (wp u) := by
          by_contra hnot
          simp [hnot] at hσu
          norm_num at hσu
        have hwq_pos : 0 < walkProd G (wq u) :=
          (mul_pos_iff_of_pos_left hwp_pos).mp hwpq
        exact (mul_pos_iff_of_pos_left hwq_pos).mp (by rw [mul_comm]; exact hpq)
    refine ⟨σ, hσ, fun i j ↦ ?_⟩
    by_cases hij : G.adjWeight i j = 0
    · simp [hij]
    · have hedge : G.HasEdge j i := hij
      rcases list_split_endpoints (hwp_ne j) with hj1 | ⟨sj, hj2⟩
      · have hj_single : wp j = [r₀] := by simpa [hwp_hd j] using hj1
        have hjr : r₀ = j := by
          have hlt' : (wp j).getLast (hwp_ne j) = r₀ := by
            simp only [hj_single, List.getLast_singleton]
          exact hlt'.symm.trans (hwp_lt j)
        have hσj : σ j = 1 := by
          have hcond := (hσ_sign j (wp j) (hwp_ne j) (hwp_ch j) (hwp_hd j) (hwp_lt j)).mp
          rw [hj_single, walkProd_singleton] at hcond
          exact hcond zero_lt_one
        have hpi : ([j, i] : List V).IsChain G.HasEdge := List.isChain_pair.mpr hedge
        have hpi_prod : walkProd G [j, i] = G.adjWeight i j := by simp [walkProd]
        have hcond := hσ_sign i [j, i] (List.cons_ne_nil j [i]) hpi
          (by simpa using hjr.symm) rfl
        rw [hpi_prod] at hcond
        rcases lt_or_gt_of_ne hij with hneg | hpos
        · have hσi : σ i = -1 := (hσ i).resolve_right fun hi ↦
            absurd (hcond.mpr hi) (not_lt.mpr hneg.le)
          rw [hσi, hσj, abs_of_neg hneg]
          ring
        · have hσi : σ i = 1 := hcond.mp hpos
          rw [hσi, hσj, abs_of_pos hpos]
          ring
      · let pi : List V := (wp j) ++ [i]
        have hpi_ne : pi ≠ [] := List.append_ne_nil_of_right_ne_nil (wp j) (List.cons_ne_nil i [])
        have hpi_ch : pi.IsChain G.HasEdge := by
          refine List.isChain_append.mpr ⟨hwp_ch j, List.IsChain.singleton i, ?_⟩
          intro c hc d hd
          rw [List.getLast?_eq_some_getLast (hwp_ne j), Option.mem_def, Option.some.injEq] at hc
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd
          rw [← hc, ← hd, hwp_lt j]
          exact hedge
        have hpi_hd : pi.head hpi_ne = r₀ := by
          simp [pi, List.head_append_of_ne_nil (hwp_ne j), hwp_hd j]
        have hpi_lt : pi.getLast hpi_ne = i := by simp [pi]
        have hpi_prod : walkProd G pi = walkProd G (wp j) * G.adjWeight i j := by
          have hj_eq : wp j = (r₀ :: sj) ++ [j] := by rwa [hwp_hd j, hwp_lt j] at hj2
          have hpi_eq : pi = (r₀ :: sj) ++ j :: [i] := by
            simp [pi, hj_eq, List.append_assoc]
          rw [hpi_eq, walkProd_append_cons G (r₀ :: sj) j [i], ← hj_eq]
          simp [walkProd]
        have hcond := hσ_sign i pi hpi_ne hpi_ch hpi_hd hpi_lt
        rw [hpi_prod] at hcond
        have hne_wj : walkProd G (wp j) ≠ 0 := walkProd_ne_zero_of_isChain G (hwp_ch j)
        have hσj_iff : 0 < walkProd G (wp j) ↔ σ j = 1 :=
          hσ_sign j (wp j) (hwp_ne j) (hwp_ch j) (hwp_hd j) (hwp_lt j)
        rcases hσ j with hj_sign | hj_sign <;> rcases lt_or_gt_of_ne hij with hneg | hpos
        · have hj_neg : walkProd G (wp j) < 0 :=
            lt_of_le_of_ne (not_lt.mp (fun hp ↦ by linarith [hσj_iff.mp hp])) hne_wj
          have hσi : σ i = 1 := hcond.mp (mul_pos_of_neg_of_neg hj_neg hneg)
          rw [hσi, hj_sign, abs_of_neg hneg]
          ring
        · have hj_neg : walkProd G (wp j) < 0 :=
            lt_of_le_of_ne (not_lt.mp (fun hp ↦ by linarith [hσj_iff.mp hp])) hne_wj
          have hσi : σ i = -1 := (hσ i).resolve_right fun hi ↦
            absurd (hcond.mpr hi) (not_lt.mpr (mul_neg_of_neg_of_pos hj_neg hpos).le)
          rw [hσi, hj_sign, abs_of_pos hpos]
          ring
        · have hj_pos : 0 < walkProd G (wp j) := hσj_iff.mpr hj_sign
          have hσi : σ i = -1 := (hσ i).resolve_right fun hi ↦
            absurd (hcond.mpr hi) (not_lt.mpr (mul_neg_of_pos_of_neg hj_pos hneg).le)
          rw [hσi, hj_sign, abs_of_neg hneg]
          ring
        · have hj_pos : 0 < walkProd G (wp j) := hσj_iff.mpr hj_sign
          have hσi : σ i = 1 := hcond.mp (mul_pos hj_pos hpos)
          rw [hσi, hj_sign, abs_of_pos hpos]
          ring

/-- Sign-vector rigidity on strongly connected structurally balanced signed digraphs: any two
balancing sign vectors agree everywhere or are negatives of one another. -/
theorem IsStronglyConnected.signVector_eq_or_eq_neg {G : SignedDigraph V}
    (hSC : G.IsStronglyConnected) {σ τ : V → ℝ} (hσ : IsSignVector σ) (hτ : IsSignVector τ)
    (hbal_σ : ∀ i j, σ i * G.adjWeight i j * σ j = |G.adjWeight i j|)
    (hbal_τ : ∀ i j, τ i * G.adjWeight i j * τ j = |G.adjWeight i j|) :
    (∀ i, τ i = σ i) ∨ (∀ i, τ i = -σ i) := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · exact Or.inl fun i ↦ hEmpty.elim i
  · let r₀ : V := Classical.arbitrary V
    have hstep : ∀ {u w : V}, G.HasEdge u w → τ u * σ u = τ w * σ w := by
      intro u w huw
      have hs := hbal_σ w u
      have ht := hbal_τ w u
      have hne : G.adjWeight w u ≠ 0 := huw
      have hprod : (τ w * τ u) * G.adjWeight w u = (σ w * σ u) * G.adjWeight w u := by
        linarith
      have heq : τ w * τ u = σ w * σ u := mul_right_cancel₀ hne hprod
      have hcalc : (τ u * σ u) * (τ w * σ w) = (τ w * τ u) * (σ w * σ u) := by ring
      rw [heq, show (σ w * σ u) * (σ w * σ u) = (σ w * σ w) * (σ u * σ u) from by ring,
        hσ.mul_self w, hσ.mul_self u, mul_one] at hcalc
      have hu2 : (τ u * σ u) ^ 2 = 1 := by
        calc (τ u * σ u) ^ 2 = (τ u * τ u) * (σ u * σ u) := by ring
          _ = 1 := by rw [hτ.mul_self u, hσ.mul_self u, mul_one]
      have hw2 : (τ w * σ w) ^ 2 = 1 := by
        calc (τ w * σ w) ^ 2 = (τ w * τ w) * (σ w * σ w) := by ring
          _ = 1 := by rw [hτ.mul_self w, hσ.mul_self w, mul_one]
      rcases sq_eq_one_iff.mp hu2 with hu | hu <;>
        rcases sq_eq_one_iff.mp hw2 with hw | hw
      · linarith
      · rw [hu, hw] at hcalc; norm_num at hcalc
      · rw [hu, hw] at hcalc; norm_num at hcalc
      · linarith
    have hconst : ∀ i : V, τ i * σ i = τ r₀ * σ r₀ := by
      intro i
      have hrel := (hSC r₀).reflTransGen i
      induction hrel with
      | refl => rfl
      | tail _ hbc ih => exact (hstep hbc).symm.trans ih
    have hr0_sq : (τ r₀ * σ r₀) ^ 2 = 1 := by
      calc (τ r₀ * σ r₀) ^ 2 = (τ r₀ * τ r₀) * (σ r₀ * σ r₀) := by ring
        _ = 1 := by rw [hτ.mul_self r₀, hσ.mul_self r₀, mul_one]
    rcases sq_eq_one_iff.mp hr0_sq with hpos | hneg
    · refine Or.inl fun i ↦ ?_
      have hi := hconst i
      rw [hpos] at hi
      calc τ i = τ i * (σ i * σ i) := by rw [hσ.mul_self i, mul_one]
        _ = (τ i * σ i) * σ i := by ring
        _ = σ i := by rw [hi, one_mul]
    · refine Or.inr fun i ↦ ?_
      have hi := hconst i
      rw [hneg] at hi
      calc τ i = τ i * (σ i * σ i) := by rw [hσ.mul_self i, mul_one]
        _ = (τ i * σ i) * σ i := by ring
        _ = -σ i := by rw [hi, neg_one_mul]

/-- In a quasi-strongly connected signed digraph, `C1 ∨ C2` holds if and only if the induced
rooted subgraph `G.induce G.rootedSet` is structurally balanced. -/
theorem satisfiesC1_or_satisfiesC2_iff_induce_rootedSet (G : SignedDigraph V) :
    (G.SatisfiesC1 ∨ G.SatisfiesC2) ↔ (G.induce G.rootedSet).IsStructurallyBalanced := by
  classical
  rw [(G.isStronglyConnected_induce_rootedSet).isStructurallyBalanced_iff_forall_isPositiveCycle,
    satisfiesC1_or_satisfiesC2_iff]
  have map_prod : ∀ (first curr : G.rootedSet) (rest : List G.rootedSet),
      (List.zipWith (fun u v ↦ G.adjWeight v u)
        (curr.1 :: rest.map Subtype.val) (rest.map Subtype.val ++ [first.1])).prod =
      (List.zipWith (fun u v ↦ (G.induce G.rootedSet).adjWeight v u)
        (curr :: rest) (rest ++ [first])).prod := by
    intro first curr rest
    induction rest generalizing curr with
    | nil => rfl
    | cons next tl ih =>
      simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons, List.prod_cons]
      rw [ih next]
      rfl
  constructor
  · intro h c hc
    refine ⟨hc, ?_⟩
    rcases hc with ⟨hlen, hnodup, hchain, hclose⟩
    match c with
    | [] => simp at hlen
    | a :: rest =>
      let cf : List V := (a :: rest).map Subtype.val
      have hcfne : cf ≠ [] := by simp [cf]
      have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
      have hcfroot : G.IsRootedCycle cf :=
        ⟨⟨by simpa [cf] using hlen, hnodup.map Subtype.val_injective,
          List.isChain_map_of_isChain Subtype.val (fun _ _ hab ↦ hab) hchain, fun _ ↦ by
            rw [List.getLast_map hcfne, List.head_map hcfne]; exact hclose hne⟩,
          fun u hu ↦ let ⟨i, _, hi⟩ := List.mem_map.mp hu; hi ▸ i.2⟩
      have hpos := (h cf hcfroot).2
      have hcf_eq : cf = a.1 :: rest.map Subtype.val := rfl
      rw [hcf_eq, cycleWeightProd_cons, map_prod a a rest] at hpos
      rwa [cycleWeightProd_cons]
  · intro h c ⟨hc, hroots⟩
    refine ⟨hc, ?_⟩
    rcases hc with ⟨hlen, hnodup, hchain, hclose⟩
    match c with
    | [] => simp at hlen
    | a :: rest =>
      let b : G.rootedSet := ⟨a, hroots a (by simp)⟩
      let tl : List G.rootedSet := rest.attach.map fun x ↦
        ⟨x.1, hroots x.1 (List.mem_cons_of_mem a x.2)⟩
      have htl_map : tl.map Subtype.val = rest := by
        simp only [tl, List.map_map]
        have hfg : (Subtype.val ∘ fun x : {u // u ∈ rest} ↦
            (⟨x.1, hroots x.1 (List.mem_cons_of_mem a x.2)⟩ : G.rootedSet)) = Subtype.val := by
          ext; rfl
        rw [hfg, List.attach_map_subtype_val]
      have hmap_cr : (b :: tl).map Subtype.val = a :: rest := by simp [b, htl_map]
      have hcr_close : ∀ hne' : b :: tl ≠ [],
          (G.induce G.rootedSet).HasEdge ((b :: tl).getLast hne') ((b :: tl).head hne') := by
        intro hne'
        have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
        have h1 : ((b :: tl).getLast hne').1 = (a :: rest).getLast hne := by
          calc ((b :: tl).getLast hne').1
            _ = ((b :: tl).map Subtype.val).getLast (by simp) :=
                  (List.getLast_map (f := Subtype.val) (by simp)).symm
            _ = (a :: rest).getLast hne := by congr 1
        change G.HasEdge ((b :: tl).getLast hne').1 b.1
        rw [h1]
        exact hclose hne
      have hpos := (h (b :: tl) ⟨by simpa [← List.length_map Subtype.val, hmap_cr] using hlen,
        List.Nodup.of_map Subtype.val (hmap_cr.symm ▸ hnodup),
        List.isChain_of_isChain_map Subtype.val (fun _ _ hab ↦ hab) (hmap_cr.symm ▸ hchain),
        hcr_close⟩).2
      rw [cycleWeightProd_cons] at hpos ⊢
      have hmp := (map_prod b b tl).symm
      rw [htl_map] at hmp
      exact hmp ▸ hpos

/-- Under a standard rooted split `G.IsStandardRootedSplit m hm`, `C1 ∨ C2` holds if and only
if `G.rootedSubgraph m hm` is structurally balanced. -/
theorem satisfiesC1_or_satisfiesC2_iff_isStructurallyBalanced_rootedSubgraph {n : ℕ}
    {G : SignedDigraph (Fin n)} {m : ℕ} {hm : m ≤ n}
    (hsplit : G.IsStandardRootedSplit m hm) :
    (G.SatisfiesC1 ∨ G.SatisfiesC2) ↔ (G.rootedSubgraph m hm).IsStructurallyBalanced := by
  rw [satisfiesC1_or_satisfiesC2_iff_rootedSubgraph hsplit,
    (isStronglyConnected_rootedSubgraph hsplit).isStructurallyBalanced_iff_forall_isPositiveCycle]

/-- Condition C3 holds if and only if `G.induce G.rootedSet` is structurally unbalanced. -/
theorem satisfiesC3_iff_isStructurallyUnbalanced_induce_rootedSet (G : SignedDigraph V) :
    G.SatisfiesC3 ↔ (G.induce G.rootedSet).IsStructurallyUnbalanced := by
  rw [satisfiesC3_iff_not_satisfiesC1_or_satisfiesC2,
    satisfiesC1_or_satisfiesC2_iff_induce_rootedSet, isStructurallyUnbalanced_iff]

/-- Under a standard rooted split `G.IsStandardRootedSplit m hm`, condition C3 holds if and only
if `G.rootedSubgraph m hm` is structurally unbalanced. -/
theorem satisfiesC3_iff_isStructurallyUnbalanced_rootedSubgraph {n : ℕ}
    {G : SignedDigraph (Fin n)} {m : ℕ} {hm : m ≤ n}
    (hsplit : G.IsStandardRootedSplit m hm) :
    G.SatisfiesC3 ↔ (G.rootedSubgraph m hm).IsStructurallyUnbalanced := by
  rw [satisfiesC3_iff_not_satisfiesC1_or_satisfiesC2,
    satisfiesC1_or_satisfiesC2_iff_isStructurallyBalanced_rootedSubgraph hsplit,
    isStructurallyUnbalanced_iff]

end DirectedHarary

end SignedDigraph

end Papers.arxiv_2105_02402


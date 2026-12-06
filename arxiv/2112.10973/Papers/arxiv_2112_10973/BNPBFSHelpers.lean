module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10973.BNPProblem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time BFS, Equidistant Vertices, and Core Validity for `BNP`

Supporting polynomial-time graph primitives for Theorem `thm:bnp-fpt` (`main.tex:926-944`):

* `bfsDist`: polynomial-time multi-source breadth-first search returning vertex distances in unary,
  verified against `distToLandmarks` (`bfsDist_spec`, `computableInPolyTime_bfsDist`).
* `bnpDistinctLandmarks`, `equidistantIdxList`, and `isValidCore`: polynomial-time computation of
  the equidistant vertex indices and bounded-degree landmark-set validity (`isValidCore_iff`,
  `equidistantIdxList_spec`).
-/

public section

namespace Papers.arxiv_2112_10973

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time BFS Distance Computation -/

private def bfsInit (G : Graph) (S : List ℕ) : ℕ × List ℕ :=
  (0, G.distinctVertices.map fun v ↦ if v ∈ S then 0 else G.distinctVertices.length)

private def bfsStep (p : Graph × List ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  (st.1 + 1, (List.range p.2.length).map fun i ↦
    if st.2.getD i 0 < p.2.length then st.2.getD i 0
    else if (List.range p.2.length).any (fun j ↦
      p.1.adjBool (p.2.getD i 0) (p.2.getD j 0) && (st.2.getD j 0 == st.1))
    then st.1 + 1 else p.2.length)

/-- Multi-source BFS distances from `S` in `G`, indexed by `G.distinctVertices` (unreachable
vertices receive sentinel `G.distinctVertices.length`). -/
def bfsDist (G : Graph) (S : List ℕ) : List ℕ :=
  ((bfsStep (G, G.distinctVertices))^[G.distinctVertices.length] (bfsInit G S)).2

private theorem bfsStep_shape (G : Graph) (S : List ℕ) :
    ∀ k ≤ G.distinctVertices.length,
      let st := (bfsStep (G, G.distinctVertices))^[k] (bfsInit G S)
      st.1 = k ∧ st.2.length = G.distinctVertices.length ∧
      ∀ a ∈ st.2, a ≤ G.distinctVertices.length := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨rfl, by simp [bfsInit], fun a ha ↦ ?_⟩
    simp only [Function.iterate_zero, id_eq, bfsInit, List.mem_map] at ha
    obtain ⟨_, _, rfl⟩ := ha
    split_ifs <;> omega
  | succ k ih =>
    obtain ⟨hr, hlen, _⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨by simp [bfsStep, hr], by simp [bfsStep], fun a ha ↦ ?_⟩
    simp only [bfsStep, List.mem_map, List.mem_range] at ha
    obtain ⟨i, _, rfl⟩ := ha
    split_ifs with h1 h2
    · omega
    · rw [hr]; omega
    · exact le_rfl

private theorem edist_lt_card_of_reachable {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (h : G.Reachable u v) : G.edist u v < Fintype.card V := by
  classical
  obtain ⟨p⟩ := h
  let q := p.toPath
  have hnodup : q.1.support.Nodup := q.2.support_nodup
  have hlen : q.1.length + 1 ≤ Fintype.card V := by
    rw [← SimpleGraph.Walk.length_support]
    have hcard : q.1.support.toFinset.card ≤ Fintype.card V :=
      (Finset.card_le_univ _).trans (by simp)
    rwa [List.toFinset_card_of_nodup hnodup] at hcard
  have hed : G.edist u v ≤ q.1.length := SimpleGraph.edist_le q.1
  have hlt : ((q.1.length : ℕ) : ℕ∞) < (Fintype.card V : ℕ∞) := by
    exact_mod_cast (by omega : q.1.length < Fintype.card V)
  exact lt_of_le_of_lt hed hlt

private theorem bfsStep_inv (G : Graph) (S : List ℕ) :
    let V := G.distinctVertices
    let n := V.length
    let Ssub : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v ↦ v.1 ∈ S
    ∀ k ≤ n, ∀ i (hi : i < n),
      let d := ((bfsStep (G, V))^[k] (bfsInit G S)).2.getD i 0
      let vi := G.vertexEquiv ⟨i, hi⟩
      (d = n ∧ (k : ℕ∞) < distToLandmarks G.induced Ssub vi) ∨
      (d < n ∧ d ≤ k ∧ (d : ℕ∞) = distToLandmarks G.induced Ssub vi) := by
  classical
  intro V n Ssub k hk
  induction k with
  | zero =>
    intro i hi
    have hget : (bfsInit G S).2.getD i 0 = if V.getD i 0 ∈ S then 0 else n := by
      rw [bfsInit, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
        ← List.getD_eq_getElem V 0 hi]
    have hv_val : (G.vertexEquiv ⟨i, hi⟩ : ℕ) = V.getD i 0 := G.vertexEquiv_apply ⟨i, hi⟩
    simp only [Function.iterate_zero, id_eq, hget]
    by_cases hmem : V.getD i 0 ∈ S
    · right
      simp only [hmem, ↓reduceIte, Nat.cast_zero]
      refine ⟨by omega, le_rfl, ?_⟩
      symm
      rw [distToLandmarks_eq_zero_iff]
      simp only [Ssub, Finset.mem_filter, Finset.mem_univ, true_and, hv_val, hmem]
    · left
      simp only [hmem, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      have hne0 : distToLandmarks G.induced Ssub (G.vertexEquiv ⟨i, hi⟩) ≠ 0 := by
        rw [ne_eq, distToLandmarks_eq_zero_iff]
        simp only [Ssub, Finset.mem_filter, Finset.mem_univ, true_and, hv_val, hmem,
          not_false_eq_true]
      exact pos_iff_ne_zero.mpr hne0
  | succ k ih =>
    intro i hi
    obtain ⟨hr, hlen, _⟩ := bfsStep_shape G S k (by dsimp only [n, V] at hk; omega)
    set st := (bfsStep (G, V))^[k] (bfsInit G S)
    have hstep_get :
        ((bfsStep (G, V))^[k + 1] (bfsInit G S)).2.getD i 0 =
          if st.2.getD i 0 < n then st.2.getD i 0
          else if (List.range n).any (fun j ↦
            G.adjBool (V.getD i 0) (V.getD j 0) && (st.2.getD j 0 == k))
          then k + 1 else n := by
      rw [Function.iterate_succ_apply']
      change (bfsStep (G, V) st).2.getD i 0 = _
      rw [bfsStep, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hi),
        List.getElem_map, List.getElem_range, hr]
    rw [hstep_get]
    have hih : (st.2.getD i 0 = n ∧
          (k : ℕ∞) < distToLandmarks G.induced Ssub (G.vertexEquiv ⟨i, hi⟩)) ∨
        (st.2.getD i 0 < n ∧ st.2.getD i 0 ≤ k ∧
          (st.2.getD i 0 : ℕ∞) = distToLandmarks G.induced Ssub (G.vertexEquiv ⟨i, hi⟩)) :=
      ih (by omega) i hi
    rcases hih with ⟨hdi, hgt⟩ | ⟨hlt, hle, heq⟩
    · have hnotlt : ¬ st.2.getD i 0 < n := by omega
      simp only [hnotlt, ↓reduceIte]
      by_cases hany : (List.range n).any (fun j ↦
          G.adjBool (V.getD i 0) (V.getD j 0) && (st.2.getD j 0 == k)) = true
      · simp only [hany, ↓reduceIte]
        rw [List.any_eq_true] at hany
        obtain ⟨j, hj, hcond⟩ := hany
        have hjlt : j < n := List.mem_range.mp hj
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hadjB, hdj⟩ := hcond
        have hadj : G.induced.Adj (G.vertexEquiv ⟨i, hi⟩) (G.vertexEquiv ⟨j, hjlt⟩) := by
          rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff, G.vertexEquiv_apply,
            G.vertexEquiv_apply]
          exact hadjB
        have hdj_dist : (k : ℕ∞) = distToLandmarks G.induced Ssub (G.vertexEquiv ⟨j, hjlt⟩) := by
          have hihj : (st.2.getD j 0 = n ∧
                (k : ℕ∞) < distToLandmarks G.induced Ssub (G.vertexEquiv ⟨j, hjlt⟩)) ∨
              (st.2.getD j 0 < n ∧ st.2.getD j 0 ≤ k ∧
                (st.2.getD j 0 : ℕ∞) = distToLandmarks G.induced Ssub (G.vertexEquiv ⟨j, hjlt⟩)) :=
            ih (by omega) j hjlt
          rcases hihj with ⟨hjn, _⟩ | ⟨_, _, heqj⟩
          · omega
          · rwa [hdj] at heqj
        have hle_k1 : distToLandmarks G.induced Ssub (G.vertexEquiv ⟨i, hi⟩) ≤ (k + 1 : ℕ) := by
          have h1 := distToLandmarks_le_add_one_of_adj (L := Ssub) hadj
          rw [← hdj_dist] at h1
          exact_mod_cast h1
        have hge_k1 :
            ((k + 1 : ℕ) : ℕ∞) ≤ distToLandmarks G.induced Ssub (G.vertexEquiv ⟨i, hi⟩) := by
          cases hd : distToLandmarks G.induced Ssub (G.vertexEquiv ⟨i, hi⟩) with
          | top => exact le_top
          | coe m =>
            rw [hd] at hgt
            have hm : k < m := by exact_mod_cast hgt
            exact_mod_cast (by omega : k + 1 ≤ m)
        have heq_k1 :
            ((k + 1 : ℕ) : ℕ∞) = distToLandmarks G.induced Ssub (G.vertexEquiv ⟨i, hi⟩) :=
          le_antisymm hge_k1 hle_k1
        have hS_ne : Ssub.Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          rw [hem, distToLandmarks_empty] at heq_k1
          exact ENat.natCast_ne_top _ heq_k1
        obtain ⟨u, _, hueq⟩ := exists_mem_distToLandmarks_eq hS_ne (G.vertexEquiv ⟨i, hi⟩)
        have hreach : G.induced.Reachable (G.vertexEquiv ⟨i, hi⟩) u :=
          SimpleGraph.edist_ne_top_iff_reachable.mp
            (by rw [hueq, ← heq_k1]; exact ENat.natCast_ne_top _)
        have hlt_card := edist_lt_card_of_reachable hreach
        rw [hueq, ← heq_k1, Graph.card_vertexSubtype, ← Graph.length_distinctVertices] at hlt_card
        have hk1_lt : k + 1 < n := by exact_mod_cast hlt_card
        right
        exact ⟨hk1_lt, le_rfl, by simpa using heq_k1⟩
      · rw [ite_eq_right hany]
        left
        refine ⟨rfl, ?_⟩
        by_contra hnotgt
        push Not at hnotgt
        have hge_k1 :
            ((k + 1 : ℕ) : ℕ∞) ≤ distToLandmarks G.induced Ssub (G.vertexEquiv ⟨i, hi⟩) := by
          cases hd : distToLandmarks G.induced Ssub (G.vertexEquiv ⟨i, hi⟩) with
          | top => exact le_top
          | coe m =>
            rw [hd] at hgt
            have hm : k < m := by exact_mod_cast hgt
            exact_mod_cast (by omega : k + 1 ≤ m)
        have heq_k1 : distToLandmarks G.induced Ssub (G.vertexEquiv ⟨i, hi⟩) = (k + 1 : ℕ) :=
          le_antisymm (by simpa using hnotgt) hge_k1
        have hS_ne : Ssub.Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          rw [hem, distToLandmarks_empty] at heq_k1
          exact (ENat.natCast_ne_top _).symm heq_k1
        obtain ⟨u, huS, hueq⟩ := exists_mem_distToLandmarks_eq hS_ne (G.vertexEquiv ⟨i, hi⟩)
        rw [heq_k1, SimpleGraph.edist_comm] at hueq
        obtain ⟨w, hwu, hdw⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one
          (show G.induced.edist u (G.vertexEquiv ⟨i, hi⟩) = (k : ℕ) + 1 by simpa using hueq)
        have hdw_le : distToLandmarks G.induced Ssub w ≤ k := by
          have h1 := distToLandmarks_le_edist (G := G.induced) (v := w) huS
          rw [SimpleGraph.edist_comm, hdw] at h1
          exact h1
        have hdw_ge : (k : ℕ∞) ≤ distToLandmarks G.induced Ssub w := by
          have h1 := distToLandmarks_le_add_one_of_adj (L := Ssub) hwu.symm
          rw [heq_k1] at h1
          cases hdw' : distToLandmarks G.induced Ssub w with
          | top => exact le_top
          | coe m =>
            rw [hdw'] at h1
            have hm : k + 1 ≤ m + 1 := by exact_mod_cast h1
            exact_mod_cast (by omega : k ≤ m)
        have hdw_eq : distToLandmarks G.induced Ssub w = k := le_antisymm hdw_le hdw_ge
        let jFin := G.vertexEquiv.symm w
        have hw_eq : G.vertexEquiv jFin = w := G.vertexEquiv.apply_symm_apply w
        have hdj_eq : st.2.getD jFin.1 0 = k := by
          have hihj : (st.2.getD jFin.1 0 = n ∧
                (k : ℕ∞) < distToLandmarks G.induced Ssub (G.vertexEquiv jFin)) ∨
              (st.2.getD jFin.1 0 < n ∧ st.2.getD jFin.1 0 ≤ k ∧
                (st.2.getD jFin.1 0 : ℕ∞) = distToLandmarks G.induced Ssub (G.vertexEquiv jFin)) :=
            ih (by omega) jFin.1 jFin.2
          rcases hihj with ⟨_, hgtj⟩ | ⟨_, _, heqj⟩
          · rw [hw_eq, hdw_eq] at hgtj; exact absurd hgtj (lt_irrefl _)
          · rw [hw_eq, hdw_eq] at heqj; exact_mod_cast heqj
        have hadjB : G.adjBool (V.getD i 0) (V.getD jFin.1 0) = true := by
          rw [Graph.adjBool_eq_true_iff, ← G.vertexEquiv_apply ⟨i, hi⟩,
            ← G.vertexEquiv_apply jFin, ← Graph.induced_adj, hw_eq]
          exact hwu.symm
        apply hany
        rw [List.any_eq_true]
        refine ⟨jFin.1, List.mem_range.mpr jFin.2, ?_⟩
        simp only [hadjB, hdj_eq, beq_self_eq_true, Bool.and_self]
    · right
      rw [ite_eq_left hlt]
      exact ⟨hlt, by omega, heq⟩

/-- `bfsDist G S` has length equal to `G.distinctVertices.length`. -/
theorem bfsDist_length (G : Graph) (S : List ℕ) :
    (bfsDist G S).length = G.distinctVertices.length :=
  (bfsStep_shape G S G.distinctVertices.length le_rfl).2.1

/-- Correctness specification of `bfsDist`: finite entries match `distToLandmarks` exactly. -/
theorem bfsDist_spec (G : Graph) (S : List ℕ) :
    let Ssub : Finset {v // v ∈ G.vertices} := Finset.univ.filter fun v ↦ v.1 ∈ S
    ∀ i (hi : i < G.distinctVertices.length),
      let d := (bfsDist G S).getD i 0
      let vi := G.vertexEquiv ⟨i, hi⟩
      (d < G.distinctVertices.length ↔ distToLandmarks G.induced Ssub vi ≠ ⊤) ∧
      (d < G.distinctVertices.length → (d : ℕ∞) = distToLandmarks G.induced Ssub vi) := by
  classical
  intro Ssub i hi
  have hinv := bfsStep_inv G S G.distinctVertices.length le_rfl i hi
  dsimp only [bfsDist]
  rcases hinv with ⟨hdn, hgt⟩ | ⟨hlt, _, heq⟩
  · have htop : distToLandmarks G.induced Ssub (G.vertexEquiv ⟨i, hi⟩) = ⊤ := by
      by_contra hne
      have hS_ne : Ssub.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        exact hne (by rw [hem, distToLandmarks_empty])
      obtain ⟨u, _, hueq⟩ := exists_mem_distToLandmarks_eq hS_ne (G.vertexEquiv ⟨i, hi⟩)
      have hreach : G.induced.Reachable (G.vertexEquiv ⟨i, hi⟩) u :=
        SimpleGraph.edist_ne_top_iff_reachable.mp (hueq ▸ hne)
      have hlt_card := edist_lt_card_of_reachable hreach
      rw [hueq, Graph.card_vertexSubtype, ← Graph.length_distinctVertices] at hlt_card
      exact lt_asymm hgt hlt_card
    exact ⟨⟨fun h ↦ by omega, fun h ↦ absurd htop h⟩, fun h ↦ by omega⟩
  · exact ⟨⟨fun _ ↦ by rw [← heq]; exact ENat.natCast_ne_top _, fun _ ↦ hlt⟩, fun _ ↦ heq⟩

private theorem computableInPolyTime_bfsStep_any :
    ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ ↦
        (List.range q.1.1.2.length).any (fun j ↦
          q.1.1.1.adjBool (q.1.1.2.getD q.2 0) (q.1.1.2.getD j 0) &&
            (q.1.2.2.getD j 0 == q.1.2.1)))
      (encPair (encPair (encPair encGraph (encList encNat))
        (encPair encUnary (encList encUnary))) encUnary) encBool := by
  let encS := encPair (encPair encGraph (encList encNat)) (encPair encUnary (encList encUnary))
  let encQ := encPair encS encUnary
  let encR := encPair encQ encUnary
  have hq1 : ComputableInPolyTime (fun q : ((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ ↦ q.1)
      encQ encS := fst encS encUnary
  have hV : ComputableInPolyTime (fun q : ((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ ↦ q.1.1.2)
      encQ (encList encNat) := ((snd encGraph (encList encNat)).comp (fst _ _)).comp hq1
  have hn : ComputableInPolyTime (fun q : ((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ ↦ q.1.1.2.length)
      encQ encUnary := (length_list encNat).comp hV
  have hw1 : ComputableInPolyTime
      (fun w : (((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ ↦ w.1) encR encQ := fst encQ encUnary
  have hj : ComputableInPolyTime
      (fun w : (((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ ↦ w.2) encR encUnary := snd encQ encUnary
  have hG : ComputableInPolyTime
      (fun w : (((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ ↦ w.1.1.1.1) encR encGraph :=
    (((fst encGraph (encList encNat)).comp (fst _ _)).comp hq1).comp hw1
  have hVr : ComputableInPolyTime
      (fun w : (((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ ↦ w.1.1.1.2)
      encR (encList encNat) := hV.comp hw1
  have hi : ComputableInPolyTime
      (fun w : (((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ ↦ w.1.2) encR encUnary :=
    (snd encS encUnary).comp hw1
  have hd : ComputableInPolyTime
      (fun w : (((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ ↦ w.1.1.2.2)
      encR (encList encUnary) :=
    (((snd encUnary (encList encUnary)).comp (snd _ _)).comp hq1).comp hw1
  have hr : ComputableInPolyTime
      (fun w : (((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ ↦ w.1.1.2.1) encR encUnary :=
    (((fst encUnary (encList encUnary)).comp (snd _ _)).comp hq1).comp hw1
  have hadj := Graph.computableInPolyTime_adjBool_comp hG
    (listGetDWithInput hVr hi 0) (listGetDWithInput hVr hj 0)
  have heqr := unary_beq (listGetDWithInput hd hj 0) hr
  exact anyWithInput (range.comp hn) (bool_and.comp (hadj.prod heqr))

private theorem computableInPolyTime_bfsStep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × List ℕ) ↦ bfsStep p.1 p.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encUnary (encList encUnary)))
      (encPair encUnary (encList encUnary)) := by
  let encS := encPair (encPair encGraph (encList encNat)) (encPair encUnary (encList encUnary))
  let encQ := encPair encS encUnary
  have hV : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × List ℕ) ↦ p.1.2)
      encS (encList encNat) := (snd encGraph (encList encNat)).comp (fst _ _)
  have hr : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × List ℕ) ↦ p.2.1)
      encS encUnary := (fst encUnary (encList encUnary)).comp (snd _ _)
  have hd : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × List ℕ) ↦ p.2.2)
      encS (encList encUnary) := (snd encUnary (encList encUnary)).comp (snd _ _)
  have hn : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × List ℕ) ↦ p.1.2.length)
      encS encUnary := (length_list encNat).comp hV
  have hr1 : ComputableInPolyTime (fun p : (Graph × List ℕ) × (ℕ × List ℕ) ↦ p.2.1 + 1)
      encS encUnary := unary_add' hr (const 1)
  have hbody : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ ↦
        if q.1.2.2.getD q.2 0 < q.1.1.2.length then q.1.2.2.getD q.2 0
        else if (List.range q.1.1.2.length).any (fun j ↦
          q.1.1.1.adjBool (q.1.1.2.getD q.2 0) (q.1.1.2.getD j 0) &&
            (q.1.2.2.getD j 0 == q.1.2.1))
        then q.1.2.1 + 1 else q.1.1.2.length)
      encQ encUnary := by
    have hq1 : ComputableInPolyTime (fun q : ((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ ↦ q.1)
        encQ encS := fst encS encUnary
    have hi : ComputableInPolyTime (fun q : ((Graph × List ℕ) × (ℕ × List ℕ)) × ℕ ↦ q.2)
        encQ encUnary := snd encS encUnary
    have hnq := hn.comp hq1
    have hdi := listGetDWithInput (hd.comp hq1) hi 0
    have hlt := unary_lt' hdi hnq
    have hite := ComputableInPolyTime.ite hlt hdi
      (ComputableInPolyTime.ite computableInPolyTime_bfsStep_any (hr1.comp hq1) hnq)
    simpa only [decide_eq_true_eq, Function.comp_def] using hite
  exact hr1.prod (mapWithInput (range.comp hn) hbody)

/-- `bfsDist` is computable in polynomial time. -/
theorem computableInPolyTime_bfsDist :
    ComputableInPolyTime (fun p : Graph × List ℕ ↦ bfsDist p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encUnary) := by
  let encP := encPair encGraph (encList encNat)
  have hG : ComputableInPolyTime (fun p : Graph × List ℕ ↦ p.1) encP encGraph :=
    fst encGraph (encList encNat)
  have hS : ComputableInPolyTime (fun p : Graph × List ℕ ↦ p.2) encP (encList encNat) :=
    snd encGraph (encList encNat)
  have hV : ComputableInPolyTime (fun p : Graph × List ℕ ↦ p.1.distinctVertices)
      encP (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun p : Graph × List ℕ ↦ p.1.distinctVertices.length)
      encP encUnary := (length_list encNat).comp hV
  have hinit : ComputableInPolyTime (fun p : Graph × List ℕ ↦ bfsInit p.1 p.2)
      encP (encPair encUnary (encList encUnary)) := by
    have hmap : ComputableInPolyTime
        (fun q : (Graph × List ℕ) × ℕ ↦
          if q.2 ∈ q.1.2 then 0 else q.1.1.distinctVertices.length)
        (encPair encP encNat) encUnary := by
      have hq1 : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ ↦ q.1)
          (encPair encP encNat) encP := fst encP encNat
      have hq2 : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ ↦ q.2)
          (encPair encP encNat) encNat := snd encP encNat
      have hite := ComputableInPolyTime.ite (decide_mem (hS.comp hq1) hq2)
        (const 0) (hn.comp hq1)
      simpa only [decide_eq_true_eq, Function.comp_def] using hite
    exact (const 0).prod (mapWithInput hV hmap)
  have hbound : PolyBounded (fun p : Graph × List ℕ ↦ (encP p).length)
      (fun p : Graph × List ℕ ↦ 4 * ((encP p).length + 1) ^ 2) :=
    PolyBounded.of_forall_le 4 2 fun _ ↦ le_rfl
  have hstates : ∀ p : Graph × List ℕ, ∀ i ≤ p.1.distinctVertices.length,
      (encPair encUnary (encList encUnary)
        ((bfsStep (p.1, p.1.distinctVertices))^[i] (bfsInit p.1 p.2))).length ≤
      4 * ((encP p).length + 1) ^ 2 := by
    intro p i hi
    obtain ⟨hr, hlen, hle⟩ := bfsStep_shape p.1 p.2 i hi
    set st := (bfsStep (p.1, p.1.distinctVertices))^[i] (bfsInit p.1 p.2)
    set n := p.1.distinctVertices.length
    have hnL : n ≤ (encP p).length := by
      have h1 : n ≤ (encGraph p.1).length := Graph.length_distinctVertices_le p.1
      have h2 : (encGraph p.1).length ≤ (encP p).length := by
        change (encGraph p.1).length ≤ (encPair encGraph (encList encNat) p).length
        rw [length_encPair]; omega
      exact h1.trans h2
    have hlist_le : (encList encUnary st.2).length ≤ n * (2 * n + 1) := by
      have h1 := length_encList_le encUnary st.2 (b := n) fun a ha ↦ by
        simp only [encUnary_apply, List.length_replicate]; exact hle a ha
      rwa [hlen] at h1
    rw [length_encPair]
    have hr_len : (encUnary st.1).length ≤ n := by
      simp only [encUnary_apply, List.length_replicate, hr]; exact hi
    nlinarith
  have hiter := iterateWith (hG.prod hV) hn hinit computableInPolyTime_bfsStep hbound hstates
  exact (snd encUnary (encList encUnary)).comp hiter

/-! ### Equidistant Vertex List and Core Validity Check -/

/-- Deduplicated list of landmarks belonging to `x.graph.vertices`. -/
def bnpDistinctLandmarks (x : BNPInstance) : List ℕ :=
  (Graph.mk (x.landmarks.filter fun u ↦ decide (u ∈ x.graph.distinctVertices)) []).distinctVertices

/-- Membership in `bnpDistinctLandmarks`. -/
theorem mem_bnpDistinctLandmarks (x : BNPInstance) (u : ℕ) :
    u ∈ bnpDistinctLandmarks x ↔ u ∈ x.landmarks ∧ u ∈ x.graph.vertices := by
  simp [bnpDistinctLandmarks, Graph.mem_distinctVertices]

/-- `bnpDistinctLandmarks` has no duplicate entries. -/
theorem nodup_bnpDistinctLandmarks (x : BNPInstance) :
    (bnpDistinctLandmarks x).Nodup :=
  Graph.nodup_distinctVertices _

/-- `bnpDistinctLandmarks` is computable in polynomial time. -/
theorem computableInPolyTime_bnpDistinctLandmarks :
    ComputableInPolyTime bnpDistinctLandmarks encBNPInstance (encList encNat) := by
  have hV : ComputableInPolyTime (fun x : BNPInstance ↦ x.graph.distinctVertices)
      encBNPInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_bnpGraph
  have hfilt : ComputableInPolyTime
      (fun x : BNPInstance ↦ x.landmarks.filter fun u ↦ decide (u ∈ x.graph.distinctVertices))
      encBNPInstance (encList encNat) :=
    filterWithInput computableInPolyTime_bnpLandmarks
      (decide_mem (hV.comp (fst encBNPInstance encNat)) (snd encBNPInstance encNat))
  exact Graph.computableInPolyTime_distinctVertices.comp (encGraph_mk_polyTime hfilt (const []))

/-- Indices (in `x.graph.distinctVertices`) of vertices equidistant from at least two landmarks. -/
def equidistantIdxList (x : BNPInstance) : List ℕ :=
  let V := x.graph.distinctVertices
  let L := bnpDistinctLandmarks x
  let dL := bfsDist x.graph L
  (List.range V.length).filter fun i ↦
    decide (2 ≤ (L.filter fun l ↦ (bfsDist x.graph [l]).getD i 0 == dL.getD i 0).length)

/-- `equidistantIdxList` has no duplicate entries. -/
theorem nodup_equidistantIdxList (x : BNPInstance) : (equidistantIdxList x).Nodup :=
  List.nodup_range.filter _

/-- `equidistantIdxList` has length at most `x.graph.distinctVertices.length`. -/
theorem length_equidistantIdxList_le (x : BNPInstance) :
    (equidistantIdxList x).length ≤ x.graph.distinctVertices.length :=
  (List.length_filter_le _ _).trans (by simp)

private theorem computableInPolyTime_bfsDist_landmarks :
    ComputableInPolyTime (fun x : BNPInstance ↦ bfsDist x.graph (bnpDistinctLandmarks x))
      encBNPInstance (encList encUnary) := by
  simpa only [Function.comp_def] using
    computableInPolyTime_bfsDist.comp
      (computableInPolyTime_bnpGraph.prod computableInPolyTime_bnpDistinctLandmarks)

private theorem computableInPolyTime_equidistantTest :
    ComputableInPolyTime
      (fun p : BNPInstance × ℕ ↦
        decide (2 ≤ ((bnpDistinctLandmarks p.1).filter fun l ↦
          (bfsDist p.1.graph [l]).getD p.2 0 ==
            (bfsDist p.1.graph (bnpDistinctLandmarks p.1)).getD p.2 0).length))
      (encPair encBNPInstance encUnary) encBool := by
  let encP := encPair encBNPInstance encUnary
  let encQ := encPair encP encNat
  have hp1 : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ p.1) encP encBNPInstance :=
    fst encBNPInstance encUnary
  have hq1 : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.1) encQ encP :=
    fst encP encNat
  have hl : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.2) encQ encNat :=
    snd encP encNat
  have hGq : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.1.1.graph) encQ encGraph :=
    (computableInPolyTime_bnpGraph.comp hp1).comp hq1
  have hiq : ComputableInPolyTime (fun q : (BNPInstance × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
    (snd encBNPInstance encUnary).comp hq1
  have hdSingle : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦ bfsDist q.1.1.graph [q.2]) encQ (encList encUnary) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsDist.comp (hGq.prod (cons' hl (const [])))
  have hdl := listGetDWithInput hdSingle hiq 0
  have hdLq_list : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦ bfsDist q.1.1.graph (bnpDistinctLandmarks q.1.1))
      encQ (encList encUnary) := by
    simpa only [Function.comp_def] using
      (computableInPolyTime_bfsDist_landmarks.comp hp1).comp hq1
  have hdLq := listGetDWithInput hdLq_list hiq 0
  have hLp : ComputableInPolyTime (fun p : BNPInstance × ℕ ↦ bnpDistinctLandmarks p.1)
      encP (encList encNat) := by
    simpa only [Function.comp_def] using computableInPolyTime_bnpDistinctLandmarks.comp hp1
  have hbeq : ComputableInPolyTime
      (fun q : (BNPInstance × ℕ) × ℕ ↦
        (bfsDist q.1.1.graph [q.2]).getD q.1.2 0 ==
          (bfsDist q.1.1.graph (bnpDistinctLandmarks q.1.1)).getD q.1.2 0)
      (encPair encP encNat) encBool := unary_beq hdl hdLq
  have hfilt := filterWithInput
    (test := fun (p : BNPInstance × ℕ) (l : ℕ) ↦
      (bfsDist p.1.graph [l]).getD p.2 0 ==
        (bfsDist p.1.graph (bnpDistinctLandmarks p.1)).getD p.2 0)
    hLp hbeq
  simpa only [Function.comp_def] using unary_le' (const 2) ((length_list encNat).comp hfilt)

/-- `equidistantIdxList` is computable in polynomial time. -/
theorem computableInPolyTime_equidistantIdxList :
    ComputableInPolyTime equidistantIdxList encBNPInstance (encList encUnary) := by
  have hn : ComputableInPolyTime (fun x : BNPInstance ↦ x.graph.distinctVertices.length)
      encBNPInstance encUnary :=
    (length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_bnpGraph)
  exact filterWithInput (range.comp hn) computableInPolyTime_equidistantTest

/-- Polynomial-time check of the core validity side conditions for `BNPBoundedDeg Δ`. -/
def isValidCore (Δ : ℕ) (x : BNPInstance) : Bool :=
  let V := x.graph.distinctVertices
  let L := bnpDistinctLandmarks x
  let dL := bfsDist x.graph L
  !x.graph.vertices.isEmpty &&
  x.landmarks.all (fun u ↦ decide (u ∈ x.graph.vertices)) &&
  !L.isEmpty &&
  dL.all (fun d ↦ decide (d < V.length)) &&
  V.all (fun v ↦ decide ((V.filter fun w ↦ x.graph.adjBool v w).length ≤ Δ))

private theorem computableInPolyTime_isValidCore_deg (Δ : ℕ) :
    ComputableInPolyTime
      (fun x : BNPInstance ↦
        x.graph.distinctVertices.all (fun v ↦
          decide ((x.graph.distinctVertices.filter fun w ↦ x.graph.adjBool v w).length ≤ Δ)))
      encBNPInstance encBool := by
  let encP := encPair encBNPInstance encNat
  have hV : ComputableInPolyTime (fun x : BNPInstance ↦ x.graph.distinctVertices)
      encBNPInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_bnpGraph
  have hfilt : ComputableInPolyTime
      (fun p : BNPInstance × ℕ ↦
        p.1.graph.distinctVertices.filter fun w ↦ p.1.graph.adjBool p.2 w)
      encP (encList encNat) :=
    filterWithInput (hV.comp (fst encBNPInstance encNat))
      (Graph.computableInPolyTime_adjBool_comp
        ((computableInPolyTime_bnpGraph.comp (fst encBNPInstance encNat)).comp (fst encP encNat))
        ((snd encBNPInstance encNat).comp (fst encP encNat))
        (snd encP encNat))
  exact allWithInput hV (unary_le' ((length_list encNat).comp hfilt) (const Δ))

private theorem computableInPolyTime_boolNot {α : Type} {enc : α ↪ List Bool}
    {f : α → Bool} (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun a ↦ !f a) enc encBool := by
  have hite : ComputableInPolyTime (fun a ↦ if f a = true then false else true) enc encBool :=
    ComputableInPolyTime.ite hf (const false) (const true)
  have heq : (fun a ↦ if f a = true then false else true) = fun a ↦ !f a :=
    funext fun a ↦ by cases f a <;> rfl
  rwa [heq] at hite

/-- `isValidCore Δ` is computable in polynomial time. -/
theorem computableInPolyTime_isValidCore (Δ : ℕ) :
    ComputableInPolyTime (isValidCore Δ) encBNPInstance encBool := by
  have hverts : ComputableInPolyTime (fun x : BNPInstance ↦ x.graph.vertices)
      encBNPInstance (encList encNat) := by
    have hv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
    exact hv.comp computableInPolyTime_bnpGraph
  have hn : ComputableInPolyTime (fun x : BNPInstance ↦ x.graph.distinctVertices.length)
      encBNPInstance encUnary :=
    (length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp computableInPolyTime_bnpGraph)
  have h1 := computableInPolyTime_boolNot ((listIsEmpty' encNat).comp hverts)
  have h2 : ComputableInPolyTime
      (fun x : BNPInstance ↦ x.landmarks.all (fun u ↦ decide (u ∈ x.graph.vertices)))
      encBNPInstance encBool :=
    allWithInput computableInPolyTime_bnpLandmarks
      (decide_mem (hverts.comp (fst encBNPInstance encNat)) (snd encBNPInstance encNat))
  have h3 := computableInPolyTime_boolNot
    ((listIsEmpty' encNat).comp computableInPolyTime_bnpDistinctLandmarks)
  have h4 : ComputableInPolyTime
      (fun x : BNPInstance ↦
        (bfsDist x.graph (bnpDistinctLandmarks x)).all (fun d ↦
          decide (d < x.graph.distinctVertices.length)))
      encBNPInstance encBool :=
    allWithInput computableInPolyTime_bfsDist_landmarks
      (unary_lt' (snd encBNPInstance encUnary) (hn.comp (fst encBNPInstance encUnary)))
  unfold isValidCore
  exact bool_and.comp ((bool_and.comp ((bool_and.comp
    ((bool_and.comp (h1.prod h2)).prod h3)).prod h4)).prod
      (computableInPolyTime_isValidCore_deg Δ))

/-- Exact characterization of `isValidCore Δ x = true`. -/
theorem isValidCore_iff (Δ : ℕ) (x : BNPInstance) :
    isValidCore Δ x = true ↔
      x.graph.vertices ≠ [] ∧ (∀ u ∈ x.landmarks, u ∈ x.graph.vertices) ∧
      (bnpLandmarkFinset x).Nonempty ∧
      IsLandmarkSet x.graph.induced (bnpLandmarkFinset x) ∧
      maxDegree x.graph.induced ≤ Δ := by
  classical
  have hLsub : (Finset.univ.filter fun v : {u // u ∈ x.graph.vertices} ↦
      v.1 ∈ bnpDistinctLandmarks x) = bnpLandmarkFinset x := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_bnpDistinctLandmarks,
      mem_bnpLandmarkFinset]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, v.2⟩⟩
  have hdeg_eq : ∀ v : {u // u ∈ x.graph.vertices},
      (x.graph.distinctVertices.filter fun w ↦ x.graph.adjBool v.1 w).length =
        x.graph.induced.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnd : (x.graph.distinctVertices.filter fun w ↦ x.graph.adjBool v.1 w).Nodup :=
      (Graph.nodup_distinctVertices _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun w hw ↦ ⟨w, by
        simp only [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices] at hw
        exact hw.1⟩) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun w hw ↦ ?_)
    · simp only [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices,
        Graph.adjBool_eq_true_iff] at hw
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2
    · rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨w.1, ?_, Subtype.eta _ _⟩
      simp only [List.mem_toFinset, List.mem_filter, Graph.mem_distinctVertices,
        Graph.adjBool_eq_true_iff]
      exact ⟨w.2, hw⟩
  simp only [isValidCore, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨hneV, hLmem⟩, hneL⟩, hdlt⟩, hdeg⟩
    have hLne : (bnpLandmarkFinset x).Nonempty := by
      cases hL : bnpDistinctLandmarks x with
      | nil => exact absurd hL hneL
      | cons l _ =>
        have hl : l ∈ x.landmarks ∧ l ∈ x.graph.vertices :=
          (mem_bnpDistinctLandmarks x l).mp (hL ▸ List.mem_cons_self)
        exact ⟨⟨l, hl.2⟩, mem_bnpLandmarkFinset.mpr hl.1⟩
    have hLset : IsLandmarkSet x.graph.induced (bnpLandmarkFinset x) := by
      rw [isLandmarkSet_iff]
      intro v
      let iFin := x.graph.vertexEquiv.symm v
      have hv_eq : x.graph.vertexEquiv iFin = v := x.graph.vertexEquiv.apply_symm_apply v
      have hspec := bfsDist_spec x.graph (bnpDistinctLandmarks x) iFin.1 iFin.2
      rw [hLsub, hv_eq] at hspec
      have hdi_mem : (bfsDist x.graph (bnpDistinctLandmarks x)).getD iFin.1 0 ∈
          bfsDist x.graph (bnpDistinctLandmarks x) := by
        rw [List.getD_eq_getElem _ _ (by rw [bfsDist_length]; exact iFin.2)]
        exact List.getElem_mem _
      have hne_top : distToLandmarks x.graph.induced (bnpLandmarkFinset x) v ≠ ⊤ :=
        hspec.1.mp (hdlt _ hdi_mem)
      obtain ⟨u, huL, hueq⟩ := exists_mem_distToLandmarks_eq hLne v
      exact ⟨u, huL, SimpleGraph.edist_ne_top_iff_reachable.mp (hueq ▸ hne_top)⟩
    have hmax : maxDegree x.graph.induced ≤ Δ := by
      rw [maxDegree_le_iff]
      intro v
      rw [← hdeg_eq v]
      exact hdeg v.1 (Graph.mem_distinctVertices.mpr v.2)
    exact ⟨hneV, hLmem, hLne, hLset, hmax⟩
  · rintro ⟨hneV, hLmem, ⟨⟨l, hlV⟩, hlL⟩, hLset, hmax⟩
    refine ⟨⟨⟨⟨hneV, hLmem⟩, ?_⟩, ?_⟩, ?_⟩
    · intro hnil
      have : l ∈ bnpDistinctLandmarks x :=
        (mem_bnpDistinctLandmarks x l).mpr ⟨mem_bnpLandmarkFinset.mp hlL, hlV⟩
      simp [hnil] at this
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
      have hi' : i < x.graph.distinctVertices.length := by rwa [bfsDist_length] at hi
      have hspec := bfsDist_spec x.graph (bnpDistinctLandmarks x) i hi'
      rw [hLsub] at hspec
      rw [← List.getD_eq_getElem _ 0 hi]
      exact hspec.1.mpr (distToLandmarks_ne_top hLset _)
    · intro v hv
      have hvV : v ∈ x.graph.vertices := Graph.mem_distinctVertices.mp hv
      rw [hdeg_eq ⟨v, hvV⟩]
      exact (degree_le_maxDegree x.graph.induced ⟨v, hvV⟩).trans hmax

/-- Exact membership and length specification of `equidistantIdxList`. -/
theorem equidistantIdxList_spec (x : BNPInstance)
    (hL : IsLandmarkSet x.graph.induced (bnpLandmarkFinset x)) :
    (∀ i, i ∈ equidistantIdxList x ↔
      ∃ hi : i < x.graph.distinctVertices.length,
        x.graph.vertexEquiv ⟨i, hi⟩ ∈ equidistantVerts x.graph.induced (bnpLandmarkFinset x)) ∧
    (equidistantIdxList x).length = bnpEquidistantCount x := by
  classical
  have hLsub : (Finset.univ.filter fun v : {u // u ∈ x.graph.vertices} ↦
      v.1 ∈ bnpDistinctLandmarks x) = bnpLandmarkFinset x := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_bnpDistinctLandmarks,
      mem_bnpLandmarkFinset]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, v.2⟩⟩
  have hcard_eq : ∀ i (hi : i < x.graph.distinctVertices.length),
      ((bnpDistinctLandmarks x).filter fun l ↦
          (bfsDist x.graph [l]).getD i 0 ==
            (bfsDist x.graph (bnpDistinctLandmarks x)).getD i 0).length =
        ((bnpLandmarkFinset x).filter fun l ↦
          x.graph.induced.edist (x.graph.vertexEquiv ⟨i, hi⟩) l =
            distToLandmarks x.graph.induced (bnpLandmarkFinset x)
              (x.graph.vertexEquiv ⟨i, hi⟩)).card := by
    intro i hi
    set v := x.graph.vertexEquiv ⟨i, hi⟩
    have hspecL := bfsDist_spec x.graph (bnpDistinctLandmarks x) i hi
    rw [hLsub] at hspecL
    have hdL_lt : (bfsDist x.graph (bnpDistinctLandmarks x)).getD i 0 <
        x.graph.distinctVertices.length := hspecL.1.mpr (distToLandmarks_ne_top hL v)
    have hdL_eq : ((bfsDist x.graph (bnpDistinctLandmarks x)).getD i 0 : ℕ∞) =
        distToLandmarks x.graph.induced (bnpLandmarkFinset x) v := hspecL.2 hdL_lt
    have hnd : ((bnpDistinctLandmarks x).filter fun l ↦
        (bfsDist x.graph [l]).getD i 0 ==
          (bfsDist x.graph (bnpDistinctLandmarks x)).getD i 0).Nodup :=
      (nodup_bnpDistinctLandmarks x).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij (fun l hl ↦ ⟨l, by
        simp only [List.mem_toFinset, List.mem_filter, mem_bnpDistinctLandmarks] at hl
        exact hl.1.2⟩) (fun l hl ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun u hu ↦ ?_)
    · simp only [List.mem_toFinset, List.mem_filter, mem_bnpDistinctLandmarks, beq_iff_eq] at hl
      have hspecS := bfsDist_spec x.graph [l] i hi
      have hSsub : (Finset.univ.filter fun w : {u // u ∈ x.graph.vertices} ↦
          w.1 ∈ ([l] : List ℕ)) = {⟨l, hl.1.2⟩} := by
        ext w; simp [Subtype.ext_iff]
      dsimp only at hspecS
      rw [hSsub, distToLandmarks_singleton] at hspecS
      have hltS : (bfsDist x.graph [l]).getD i 0 < x.graph.distinctVertices.length := by omega
      have hed : x.graph.induced.edist v ⟨l, hl.1.2⟩ =
          distToLandmarks x.graph.induced (bnpLandmarkFinset x) v :=
        (hspecS.2 hltS).symm.trans ((congrArg Nat.cast hl.2).trans hdL_eq)
      exact Finset.mem_filter.mpr ⟨mem_bnpLandmarkFinset.mpr hl.1.1, hed⟩
    · obtain ⟨huL, hued⟩ := Finset.mem_filter.mp hu
      refine ⟨u.1, ?_, Subtype.eta _ _⟩
      simp only [List.mem_toFinset, List.mem_filter, mem_bnpDistinctLandmarks, beq_iff_eq]
      refine ⟨⟨mem_bnpLandmarkFinset.mp huL, u.2⟩, ?_⟩
      have hspecS := bfsDist_spec x.graph [u.1] i hi
      have hSsub : (Finset.univ.filter fun w : {u // u ∈ x.graph.vertices} ↦
          w.1 ∈ ([u.1] : List ℕ)) = {u} := by
        ext w; simp [Subtype.ext_iff]
      dsimp only at hspecS
      rw [hSsub, distToLandmarks_singleton] at hspecS
      have hne_top : x.graph.induced.edist v u ≠ ⊤ := by
        rw [hued]; exact distToLandmarks_ne_top hL v
      have hed := hspecS.2 (hspecS.1.mpr hne_top)
      rw [hued, ← hdL_eq] at hed
      exact_mod_cast hed
  have hmem_iff : ∀ i, i ∈ equidistantIdxList x ↔
      ∃ hi : i < x.graph.distinctVertices.length,
        x.graph.vertexEquiv ⟨i, hi⟩ ∈ equidistantVerts x.graph.induced (bnpLandmarkFinset x) := by
    intro i
    simp only [equidistantIdxList, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hge⟩
      refine ⟨hi, (mem_equidistantVerts).mpr ?_⟩
      rw [← hcard_eq i hi]; exact hge
    · rintro ⟨hi, heqV⟩
      refine ⟨hi, ?_⟩
      rw [hcard_eq i hi]; exact mem_equidistantVerts.mp heqV
  refine ⟨hmem_iff, ?_⟩
  rw [bnpEquidistantCount_of_isLandmarkSet hL]
  rw [← List.toFinset_card_of_nodup (nodup_equidistantIdxList x)]
  refine Finset.card_bij
    (fun i hi ↦ x.graph.vertexEquiv ⟨i, ((hmem_iff i).mp (List.mem_toFinset.mp hi)).1⟩)
    (fun i hi ↦ ((hmem_iff i).mp (List.mem_toFinset.mp hi)).2)
    (fun _ _ _ _ h ↦ congrArg Fin.val (x.graph.vertexEquiv.injective h))
    (fun v hv ↦ ?_)
  let iFin := x.graph.vertexEquiv.symm v
  refine ⟨iFin.1, List.mem_toFinset.mpr ((hmem_iff iFin.1).mpr ⟨iFin.2, by
    simpa [iFin] using hv⟩), by simp [iFin]⟩

end Papers.arxiv_2112_10973

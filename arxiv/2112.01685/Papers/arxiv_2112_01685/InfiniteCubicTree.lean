module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devin C. Jean, Suk J. Seo, "Fault-tolerant
   Identifying Codes in Special Classes of Graphs", arXiv:2112.01685,
   https://arxiv.org/abs/2112.01685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01685.InfiniteCubicTreeBase

import Papers.arxiv_2112_01685.Trees

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal RED:IC on the Infinite Cubic Tree $T_3$ (Theorem 12)

Constructs the optimal Type $C/A/U$ redundant identifying code `cubicTreeCode` on $T_3$, proves
its exact density $4/7$ via $\ell^1$ Markov contraction of $P^5$, and concludes **Theorem 12**
(`paper.md:259`) of Devin C. Jean and Suk J. Seo (`arXiv:2112.01685`) under standard Lean axioms.

## Main results

* `isRedIC_cubicTreeCode`: `cubicTreeCode` is a RED:IC on $T_3$.
* `codeDensity_cubicTreeCode_le`: `codeDensity infCubicTree cubicTreeCode ≤ 4 / 7`.
* `minRedIcDensity_infCubicTree`: **Theorem 12**, $\mathrm{RED:IC\%}(T_3) = 4/7$.
-/

public section

namespace Papers.arxiv_2112_01685

open SimpleGraph Filter Topology

/-! ### 5. Upper Bound for $T_3$: Type $C/A/U$ Code and $\ell^1$ Markov Contraction -/

/-- State transition for the $5$-state deterministic coloring of $T_3$ (`0=C, 1=A_C, 2=A_U, 3=U_A,
4=U_U`). The `Bool` selects `childL` (`true`) vs. `childR` (`false`). -/
private def nextTreeState : Fin 5 → Bool → Fin 5
  | 0, _ => 1
  | 1, _ => 3
  | 2, true => 0
  | 2, false => 3
  | 3, true => 2
  | 3, false => 4
  | 4, _ => 2

/-- Deterministic $5$-state assignment on reduced words of $T_3$. -/
private def treeState : List (Fin 3) → Fin 5
  | [] => 0
  | [_] => 1
  | b :: a :: l => nextTreeState (treeState (a :: l)) (decide (b = a + 1))

private theorem treeState_childL {u : CubicTreeVertex} (hu : u.word ≠ []) :
    treeState (childL u).word = nextTreeState (treeState u.word) true := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons a l =>
    rw [childL_word h]
    simp [treeState]

private theorem treeState_childR {u : CubicTreeVertex} (hu : u.word ≠ []) :
    treeState (childR u).word = nextTreeState (treeState u.word) false := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons a l =>
    rw [childR_word h]
    have hne : a + 2 ≠ a + 1 := by fin_cases a <;> decide
    simp [treeState, hne]

/-- The optimal RED:IC on $T_3$: vertices of type $C$ (`0`) or $A$ (`1, 2`). -/
def cubicTreeCode : Set CubicTreeVertex :=
  {u : CubicTreeVertex | (treeState u.word).val < 3}

/-- Consistency of parent state vs. vertex state along any edge `parentV u ~ u`. -/
private theorem treeState_parent_relation {u : CubicTreeVertex} (hu : u.word ≠ []) :
    let sp := treeState (parentV u).word
    let su := treeState u.word
    (su = 0 ∧ sp = 2) ∨ (su = 1 ∧ sp = 0) ∨ (su = 2 ∧ (sp = 3 ∨ sp = 4)) ∨
      (su = 3 ∧ (sp = 1 ∨ sp = 2)) ∨ (su = 4 ∧ sp = 3) := by
  cases h : u.word with
  | nil => exact absurd h hu
  | cons b tl =>
    cases htl : tl with
    | nil =>
      have hp : (parentV u).word = [] := by rw [parentV_word h, htl]
      dsimp only
      rw [hp]
      simp [treeState]
    | cons a l =>
      have hp : (parentV u).word = a :: l := by rw [parentV_word h, htl]
      have hsu : treeState (b :: a :: l) =
          nextTreeState (treeState (a :: l)) (decide (b = a + 1)) := rfl
      dsimp only
      rw [hp, hsu]
      generalize treeState (a :: l) = s
      generalize decide (b = a + 1) = dir
      fin_cases s <;> cases dir <;> simp [nextTreeState]

private theorem not_triangle_infCubicTree {a b c : CubicTreeVertex}
    (hab : infCubicTree.Adj a b) (hbc : infCubicTree.Adj b c) (hca : infCubicTree.Adj c a) :
    False := by
  have hlen : ∀ {x y : CubicTreeVertex}, infCubicTree.Adj x y →
      x.word.length = y.word.length + 1 ∨ y.word.length = x.word.length + 1 := by
    rintro x y (⟨_, h⟩ | ⟨_, h⟩) <;> [left; right] <;> simp [h]
  rcases hlen hab with h1 | h1 <;> rcases hlen hbc with h2 | h2 <;>
    rcases hlen hca with h3 | h3 <;> omega

/-- `cubicTreeCode` is a redundant identifying code on $T_3$. -/
theorem isRedIC_cubicTreeCode : IsRedundantIdentifyingCode infCubicTree cubicTreeCode := by
  refine isRedIC_of_isTree_adj infCubicTree_isTree ?_ ?_
  · -- Every vertex is at least 2-dominated.
    intro u
    rw [isAtLeastKDominated_two_iff]
    by_cases hu : u.word = []
    · have hu0 : u = cubicRoot := CubicTreeVertex.ext hu
      subst hu0
      refine ⟨cubicRoot, ⟨Or.inl rfl, by simp [cubicTreeCode, cubicRoot_word, treeState]⟩,
        ⟨[0], rfl⟩, ⟨Or.inr (Or.inr ⟨0, rfl⟩), by simp [cubicTreeCode, treeState]⟩,
        fun h ↦ by have := congrArg CubicTreeVertex.word h; simp [cubicRoot_word] at this⟩
    · have hrel := treeState_parent_relation hu
      have hcl := treeState_childL hu
      have hcr := treeState_childR hu
      have hp_adj := adj_parentV hu
      have hcl_adj := adj_childL hu
      have hcr_adj := adj_childR hu
      have hcl_ne_cr : childL u ≠ childR u := fun heq ↦ by
        cases h : u.word with
        | nil => exact absurd h hu
        | cons a l =>
          have := congrArg CubicTreeVertex.word heq
          rw [childL_word h, childR_word h] at this
          have ha : a + 1 = a + 2 := (List.cons.inj this).1
          fin_cases a <;> simp at ha
      rcases hrel with ⟨hsu, hsp⟩ | ⟨hsu, hsp⟩ | ⟨hsu, hsp⟩ | ⟨hsu, hsp⟩ | ⟨hsu, hsp⟩
      · -- u is 0 (C): u and parentV u are in S.
        exact ⟨u, ⟨Or.inl rfl, by simp [cubicTreeCode, hsu]⟩,
          parentV u, ⟨Or.inr hp_adj, by simp [cubicTreeCode, hsp]⟩, hp_adj.ne⟩
      · -- u is 1 (AC): u and parentV u are in S.
        exact ⟨u, ⟨Or.inl rfl, by simp [cubicTreeCode, hsu]⟩,
          parentV u, ⟨Or.inr hp_adj, by simp [cubicTreeCode, hsp]⟩, hp_adj.ne⟩
      · -- u is 2 (AU): u and childL u (state 0) are in S.
        exact ⟨u, ⟨Or.inl rfl, by simp [cubicTreeCode, hsu]⟩,
          childL u, ⟨Or.inr hcl_adj, by simp [cubicTreeCode, hcl, hsu, nextTreeState]⟩, hcl_adj.ne⟩
      · -- u is 3 (UA): parentV u (state 1 or 2) and childL u (state 2) are in S.
        have hp_in : parentV u ∈ cubicTreeCode := by
          rcases hsp with hsp | hsp <;> simp [cubicTreeCode, hsp]
        have hpc1 : parentV u ≠ childL u := fun heq ↦ by
          cases h : u.word with
          | nil => exact absurd h hu
          | cons a l =>
            have := congrArg (fun z ↦ z.word.length) heq
            simp [parentV_word h, childL_word h] at this
            omega
        exact ⟨parentV u, ⟨Or.inr hp_adj, hp_in⟩,
          childL u, ⟨Or.inr hcl_adj, by simp [cubicTreeCode, hcl, hsu, nextTreeState]⟩, hpc1⟩
      · -- u is 4 (UU): childL u (state 2) and childR u (state 2) are in S.
        exact ⟨childL u, ⟨Or.inr hcl_adj, by simp [cubicTreeCode, hcl, hsu, nextTreeState]⟩,
          childR u, ⟨Or.inr hcr_adj, by simp [cubicTreeCode, hcr, hsu, nextTreeState]⟩, hcl_ne_cr⟩
  · -- Every adjacent pair is 2-distinguished (WLOG v = parentV u).
    have hchild : ∀ u : CubicTreeVertex, u.word ≠ [] →
        IsKDistinguished infCubicTree cubicTreeCode 2 (parentV u) u := by
      intro u hu
      rw [isKDistinguished_two_iff]
      set p := parentV u
      have hpu : infCubicTree.Adj p u := (adj_parentV hu).symm
      -- Helper: any neighbor of p distinct from u is not in N[u] (tree has no triangles!).
      have hnot_u : ∀ z : CubicTreeVertex, infCubicTree.Adj p z → z ≠ u →
          z ∉ identifyingSet infCubicTree cubicTreeCode u := by
        intro z hpz hzu hz
        rcases hz.1 with rfl | huz
        · exact hzu rfl
        · exact not_triangle_infCubicTree hpu huz hpz.symm
      -- Helper: any neighbor of u distinct from p is not in N[p].
      have hnot_p : ∀ z : CubicTreeVertex, infCubicTree.Adj u z → z ≠ p →
          z ∉ identifyingSet infCubicTree cubicTreeCode p := by
        intro z huz hzp hz
        rcases hz.1 with rfl | hpz
        · exact hzp rfl
        · exact not_triangle_infCubicTree hpu huz hpz.symm
      have hcl_adj := adj_childL hu
      have hcr_adj := adj_childR hu
      have hcl_ne_p : childL u ≠ p := fun heq ↦ by
        cases h : u.word with
        | nil => exact absurd h hu
        | cons a l =>
          have := congrArg (fun z ↦ z.word.length) heq
          simp [p, parentV_word h, childL_word h] at this
          omega
      have hcr_ne_p : childR u ≠ p := fun heq ↦ by
        cases h : u.word with
        | nil => exact absurd h hu
        | cons a l =>
          have := congrArg (fun z ↦ z.word.length) heq
          simp [p, parentV_word h, childR_word h] at this
          omega
      have hcl_ne_cr : childL u ≠ childR u := fun heq ↦ by
        cases h : u.word with
        | nil => exact absurd h hu
        | cons a l =>
          have := congrArg CubicTreeVertex.word heq
          rw [childL_word h, childR_word h] at this
          have ha : a + 1 = a + 2 := (List.cons.inj this).1
          fin_cases a <;> simp at ha
      have hrel : (treeState u.word = 0 ∧ treeState p.word = 2) ∨
          (treeState u.word = 1 ∧ treeState p.word = 0) ∨
          (treeState u.word = 2 ∧ (treeState p.word = 3 ∨ treeState p.word = 4)) ∨
          (treeState u.word = 3 ∧ (treeState p.word = 1 ∨ treeState p.word = 2)) ∨
          (treeState u.word = 4 ∧ treeState p.word = 3) :=
        treeState_parent_relation hu
      have hcl_st := treeState_childL hu
      have hcr_st := treeState_childR hu
      rcases hrel with ⟨hsu, hsp⟩ | ⟨hsu, hsp⟩ | ⟨hsu, hsp⟩ | ⟨hsu, hsp⟩ | ⟨hsu, hsp⟩
      · -- u is 0 (C), p is 2 (AU): childL u (state 1) and childR u (state 1) are in N[u]∩S \ N[p].
        exact ⟨childL u, Or.inr ⟨⟨Or.inr hcl_adj, by simp [cubicTreeCode, hcl_st, hsu,
          nextTreeState]⟩,
            hnot_p _ hcl_adj hcl_ne_p⟩,
          childR u, Or.inr ⟨⟨Or.inr hcr_adj, by simp [cubicTreeCode, hcr_st, hsu, nextTreeState]⟩,
            hnot_p _ hcr_adj hcr_ne_p⟩, hcl_ne_cr⟩
      · -- u is 1 (AC), p is 0 (C): the two other neighbors of p are in S (if p=root, states 1,1;
        -- if p≠root, parent of p has state 2 and sibling of u has state 1)!
        obtain ⟨x, y, hxy_eq⟩ : ∃ x y, otherParentNbrs u = (x, y) :=
          ⟨(otherParentNbrs u).1, (otherParentNbrs u).2, rfl⟩
        have hoth := otherParentNbrs_spec hu
        rw [hxy_eq] at hoth
        obtain ⟨hxy, hxu, hyu, _, _, hnp⟩ := hoth
        have hpx : infCubicTree.Adj p x := by rw [← SimpleGraph.mem_neighborSet, hnp]; simp
        have hpy : infCubicTree.Adj p y := by rw [← SimpleGraph.mem_neighborSet, hnp]; simp
        have hxy_in : x ∈ cubicTreeCode ∧ y ∈ cubicTreeCode := by
          cases h : u.word with
          | nil => exact absurd h hu
          | cons a tl =>
            cases htl : tl with
            | nil =>
              have hwu : u.word = [a] := h.trans (congrArg (a :: ·) htl)
              have hoth' : otherParentNbrs u = (⟨[a + 1], rfl⟩, ⟨[a + 2], rfl⟩) :=
                otherParentNbrs_singleton hwu
              rw [hoth'] at hxy_eq
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy_eq
              simp [cubicTreeCode, treeState]
            | cons b l =>
              have hwu : u.word = a :: b :: l := h.trans (congrArg (a :: ·) htl)
              have hp_w : p.word = b :: l := by rw [parentV_word h, htl]
              have hp_ne : p.word ≠ [] := by rw [hp_w]; simp
              have hrel_p := treeState_parent_relation hp_ne
              have hgp_st : treeState (parentV p).word = 2 := by
                rcases hrel_p with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp_all
              have hoth_w : (otherParentNbrs u).1.word = l ∧
                  (otherParentNbrs u).2.word = (-(a + b)) :: b :: l :=
                otherParentNbrs_cons_cons_word hwu
              rw [hxy_eq] at hoth_w
              have hx_eq : x = parentV p :=
                CubicTreeVertex.ext (by rw [hoth_w.1, parentV_word hp_w])
              have hy_st : treeState y.word = 1 := by
                rw [hoth_w.2, treeState, ← hp_w, hsp]
                simp [nextTreeState]
              exact ⟨by simp [cubicTreeCode, hx_eq, hgp_st], by simp [cubicTreeCode, hy_st]⟩
        exact ⟨x, Or.inl ⟨⟨Or.inr hpx, hxy_in.1⟩, hnot_u x hpx hxu⟩,
          y, Or.inl ⟨⟨Or.inr hpy, hxy_in.2⟩, hnot_u y hpy hyu⟩, hxy⟩
      · -- u is 2 (AU), p is 3 (UA) or 4 (UU):
        -- childL u (state 0 ∈ S) is in N[u]∩S \ N[p], AND p has another neighbor in S!
        have hp_ne : p.word ≠ [] := by
          intro hnil
          have : treeState p.word = 0 := by rw [hnil]; rfl
          rcases hsp with hsp | hsp <;> simp_all
        obtain ⟨z, hpz, hzu, hzS⟩ : ∃ z, infCubicTree.Adj p z ∧ z ≠ u ∧ z ∈ cubicTreeCode := by
          rcases hsp with hsp | hsp
          · -- p is 3 (UA): parentV p has state 1 or 2 ∈ S, and parentV p ≠ u (length differs!).
            have hrel_p := treeState_parent_relation hp_ne
            have hgp_in : parentV p ∈ cubicTreeCode := by
              rcases hrel_p with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
              · simp_all
              · simp_all
              · simp_all
              · rcases h2 with h2 | h2 <;> simp [cubicTreeCode, h2]
              · simp_all
            have hgp_ne : parentV p ≠ u := fun heq ↦ by
              cases h : u.word with
              | nil => exact absurd h hu
              | cons a tl =>
                cases htl : tl with
                | nil => simp [p, parentV_word h, htl] at hp_ne
                | cons b l =>
                  have hpw : p.word = b :: l := by rw [parentV_word h, htl]
                  have := congrArg (fun q ↦ q.word.length) heq
                  simp [parentV_word hpw, h, htl] at this
                  omega
            exact ⟨parentV p, adj_parentV hp_ne, hgp_ne, hgp_in⟩
          · -- p is 4 (UU): both childL p and childR p have state 2 ∈ S, and one is ≠ u!
            have hcl_p_in : childL p ∈ cubicTreeCode := by
              simp [cubicTreeCode, treeState_childL hp_ne, hsp, nextTreeState]
            have hcr_p_in : childR p ∈ cubicTreeCode := by
              simp [cubicTreeCode, treeState_childR hp_ne, hsp, nextTreeState]
            by_cases h1 : childL p = u
            · have h2 : childR p ≠ u := by
                rw [← h1]
                intro heq
                cases hpw : p.word with
                | nil => exact hp_ne hpw
                | cons b l =>
                  have := congrArg CubicTreeVertex.word heq
                  rw [childR_word hpw, childL_word hpw] at this
                  have hb : b + 2 = b + 1 := (List.cons.inj this).1
                  fin_cases b <;> simp at hb
              exact ⟨childR p, adj_childR hp_ne, h2, hcr_p_in⟩
            · exact ⟨childL p, adj_childL hp_ne, h1, hcl_p_in⟩
        have hne_zc : z ≠ childL u := fun heq ↦ hnot_p (childL u) hcl_adj hcl_ne_p
          ⟨Or.inr (heq ▸ hpz), by simp [cubicTreeCode, hcl_st, hsu, nextTreeState]⟩
        exact ⟨z, Or.inl ⟨⟨Or.inr hpz, hzS⟩, hnot_u z hpz hzu⟩,
          childL u, Or.inr ⟨⟨Or.inr hcl_adj, by simp [cubicTreeCode, hcl_st, hsu, nextTreeState]⟩,
            hnot_p _ hcl_adj hcl_ne_p⟩, hne_zc⟩
      · -- u is 3 (UA), p is 1 (AC) or 2 (AU):
        -- childL u (state 2 ∈ S) is in N[u]∩S \ N[p], AND p has a C neighbor (state 0 ∈ S) ≠ u!
        have hp_ne : p.word ≠ [] := by
          intro hnil
          have : treeState p.word = 0 := by rw [hnil]; rfl
          rcases hsp with hsp | hsp <;> simp_all
        obtain ⟨z, hpz, hzu, hzS⟩ : ∃ z, infCubicTree.Adj p z ∧ z ≠ u ∧ z ∈ cubicTreeCode := by
          rcases hsp with hsp | hsp
          · -- p is 1 (AC): parentV p has state 0 ∈ S, and parentV p ≠ u.
            have hrel_p := treeState_parent_relation hp_ne
            have hgp_in : parentV p ∈ cubicTreeCode := by
              rcases hrel_p with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                simp_all [cubicTreeCode]
            have hgp_ne : parentV p ≠ u := fun heq ↦ by
              cases h : u.word with
              | nil => exact absurd h hu
              | cons a tl =>
                cases htl : tl with
                | nil => simp [p, parentV_word h, htl] at hp_ne
                | cons b l =>
                  have hpw : p.word = b :: l := by rw [parentV_word h, htl]
                  have := congrArg (fun q ↦ q.word.length) heq
                  simp [parentV_word hpw, h, htl] at this
                  omega
            exact ⟨parentV p, adj_parentV hp_ne, hgp_ne, hgp_in⟩
          · -- p is 2 (AU): childL p has state 0 ∈ S; since treeState u = 3 ≠ 0, childL p ≠ u!
            have hcl_p_st : treeState (childL p).word = 0 := by
              rw [treeState_childL hp_ne, hsp]; rfl
            have hne : childL p ≠ u := fun heq ↦ by rw [heq, hsu] at hcl_p_st; simp at hcl_p_st
            exact ⟨childL p, adj_childL hp_ne, hne, by simp [cubicTreeCode, hcl_p_st]⟩
        have hne_zc : z ≠ childL u := fun heq ↦ hnot_p (childL u) hcl_adj hcl_ne_p
          ⟨Or.inr (heq ▸ hpz), by simp [cubicTreeCode, hcl_st, hsu, nextTreeState]⟩
        exact ⟨z, Or.inl ⟨⟨Or.inr hpz, hzS⟩, hnot_u z hpz hzu⟩,
          childL u, Or.inr ⟨⟨Or.inr hcl_adj, by simp [cubicTreeCode, hcl_st, hsu, nextTreeState]⟩,
            hnot_p _ hcl_adj hcl_ne_p⟩, hne_zc⟩
      · -- u is 4 (UU), p is 3 (UA): childL u (state 2) and childR u (state 2) are in N[u]∩S \ N[p].
        exact ⟨childL u, Or.inr ⟨⟨Or.inr hcl_adj, by simp [cubicTreeCode, hcl_st, hsu,
          nextTreeState]⟩,
            hnot_p _ hcl_adj hcl_ne_p⟩,
          childR u, Or.inr ⟨⟨Or.inr hcr_adj, by simp [cubicTreeCode, hcr_st, hsu, nextTreeState]⟩,
            hnot_p _ hcr_adj hcr_ne_p⟩, hcl_ne_cr⟩
    intro u v hadj
    rcases hadj with ⟨a, huv⟩ | ⟨a, hvu⟩
    · have hu_ne : u.word ≠ [] := by rw [huv]; simp
      have hp : parentV u = v := CubicTreeVertex.ext (parentV_word huv)
      rw [← hp]
      have h := hchild u hu_ne
      rwa [isKDistinguished_iff_le_encard, symmDiff_comm] at h
    · have hv_ne : v.word ≠ [] := by rw [hvu]; simp
      have hp : parentV v = u := CubicTreeVertex.ext (parentV_word hvu)
      rw [← hp]
      exact hchild v hv_ne

/-- One-step sphere state distribution transition operator `P` on `Fin 5 → ℝ`. -/
private noncomputable def stepVec (v : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => v 2 / 2
  | 1 => v 0
  | 2 => v 3 / 2 + v 4
  | 3 => v 1 + v 2 / 2
  | 4 => v 3 / 2

/-- Stationary distribution $\pi = (1/7, 1/7, 2/7, 2/7, 1/7)$ of `stepVec`. -/
private noncomputable def piVec : Fin 5 → ℝ
  | 0 => 1 / 7
  | 1 => 1 / 7
  | 2 => 2 / 7
  | 3 => 2 / 7
  | 4 => 1 / 7

private theorem stepVec_piVec : stepVec piVec = piVec := by
  ext i; fin_cases i <;> simp [stepVec, piVec] <;> norm_num

private theorem stepVec_sub (u v : Fin 5 → ℝ) :
    stepVec (fun i ↦ u i - v i) = fun i ↦ stepVec u i - stepVec v i := by
  ext i; fin_cases i <;> simp [stepVec] <;> ring

private theorem sum_stepVec (d : Fin 5 → ℝ) :
    ∑ i : Fin 5, stepVec d i = ∑ i : Fin 5, d i := by
  simp only [Fin.sum_univ_five, stepVec]; ring

private theorem l1_stepVec_le (d : Fin 5 → ℝ) :
    ∑ i : Fin 5, |stepVec d i| ≤ ∑ i : Fin 5, |d i| := by
  simp only [Fin.sum_univ_five, stepVec]
  have h2 : |d 3 / 2 + d 4| ≤ |d 3| / 2 + |d 4| := by
    calc |d 3 / 2 + d 4| ≤ |d 3 / 2| + |d 4| := abs_add_le _ _
      _ = |d 3| / 2 + |d 4| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 : |d 1 + d 2 / 2| ≤ |d 1| + |d 2| / 2 := by
    calc |d 1 + d 2 / 2| ≤ |d 1| + |d 2 / 2| := abs_add_le _ _
      _ = |d 1| + |d 2| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h0 : |d 2 / 2| = |d 2| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h4 : |d 3 / 2| = |d 3| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Since every entry of $P^5$ is at least $1/16$, subtracting $\frac{1}{16} J$ gives a
nonnegative matrix of column sums $11/16$, yielding exact $\ell^1$ contraction on zero-sum
vectors. -/
private theorem l1_stepVec_iter5_le (d : Fin 5 → ℝ) (hsum : ∑ i : Fin 5, d i = 0) :
    ∑ i : Fin 5, |stepVec^[5] d i| ≤ (11 / 16 : ℝ) * ∑ i : Fin 5, |d i| := by
  simp only [Fin.sum_univ_five] at hsum ⊢
  have h0 : stepVec^[5] d 0 =
      (1 / 4 : ℝ) * d 0 + (1 / 16) * d 1 + (5 / 32) * d 2 + (1 / 8) * d 3 + (1 / 8) * d 4 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, stepVec]; ring
  have h1 : stepVec^[5] d 1 =
      (1 / 4 : ℝ) * d 0 + (1 / 4) * d 1 + (1 / 8) * d 2 + (1 / 16) * d 3 + (1 / 8) * d 4 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, stepVec]; ring
  have h2 : stepVec^[5] d 2 =
      (1 / 8 : ℝ) * d 0 + (1 / 4) * d 1 + (3 / 8) * d 2 + (9 / 32) * d 3 + (5 / 16) * d 4 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, stepVec]; ring
  have h3 : stepVec^[5] d 3 =
      (1 / 4 : ℝ) * d 0 + (5 / 16) * d 1 + (9 / 32) * d 2 + (3 / 8) * d 3 + (1 / 8) * d 4 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, stepVec]; ring
  have h4 : stepVec^[5] d 4 =
      (1 / 8 : ℝ) * d 0 + (1 / 8) * d 1 + (1 / 16) * d 2 + (5 / 32) * d 3 + (5 / 16) * d 4 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, stepVec]; ring
  -- Subtract (1/16) * (d 0 + d 1 + d 2 + d 3 + d 4) = 0 from each row!
  have e0 : stepVec^[5] d 0 =
      (3 / 16 : ℝ) * d 0 + (3 / 32) * d 2 + (1 / 16) * d 3 + (1 / 16) * d 4 := by linarith
  have e1 : stepVec^[5] d 1 =
      (3 / 16 : ℝ) * d 0 + (3 / 16) * d 1 + (1 / 16) * d 2 + (1 / 16) * d 4 := by linarith
  have e2 : stepVec^[5] d 2 =
      (1 / 16 : ℝ) * d 0 + (3 / 16) * d 1 + (5 / 16) * d 2 + (7 / 32) * d 3 + (1 / 4) * d 4 := by
    linarith
  have e3 : stepVec^[5] d 3 =
      (3 / 16 : ℝ) * d 0 + (1 / 4) * d 1 + (7 / 32) * d 2 + (5 / 16) * d 3 + (1 / 16) * d 4 := by
    linarith
  have e4 : stepVec^[5] d 4 =
      (1 / 16 : ℝ) * d 0 + (1 / 16) * d 1 + (3 / 32) * d 3 + (1 / 4) * d 4 := by linarith
  have ha0 : |stepVec^[5] d 0| ≤
      (3 / 16 : ℝ) * |d 0| + (3 / 32) * |d 2| + (1 / 16) * |d 3| + (1 / 16) * |d 4| := by
    rw [e0]
    have hA := abs_add_le ((3 / 16 : ℝ) * d 0 + (3 / 32) * d 2 + (1 / 16) * d 3) ((1 / 16) * d 4)
    have hB := abs_add_le ((3 / 16 : ℝ) * d 0 + (3 / 32) * d 2) ((1 / 16) * d 3)
    have hC := abs_add_le ((3 / 16 : ℝ) * d 0) ((3 / 32) * d 2)
    simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / 16),
      abs_of_pos (by positivity : (0 : ℝ) < 3 / 32),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 16)] at hA hB hC
    linarith
  have ha1 : |stepVec^[5] d 1| ≤
      (3 / 16 : ℝ) * |d 0| + (3 / 16) * |d 1| + (1 / 16) * |d 2| + (1 / 16) * |d 4| := by
    rw [e1]
    have hA := abs_add_le ((3 / 16 : ℝ) * d 0 + (3 / 16) * d 1 + (1 / 16) * d 2) ((1 / 16) * d 4)
    have hB := abs_add_le ((3 / 16 : ℝ) * d 0 + (3 / 16) * d 1) ((1 / 16) * d 2)
    have hC := abs_add_le ((3 / 16 : ℝ) * d 0) ((3 / 16) * d 1)
    simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / 16),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 16)] at hA hB hC
    linarith
  have ha2 : |stepVec^[5] d 2| ≤
      (1 / 16 : ℝ) * |d 0| + (3 / 16) * |d 1| + (5 / 16) * |d 2| + (7 / 32) * |d 3| +
        (1 / 4) * |d 4| := by
    rw [e2]
    have hA := abs_add_le ((1 / 16 : ℝ) * d 0 + (3 / 16) * d 1 + (5 / 16) * d 2 + (7 / 32) * d 3)
      ((1 / 4) * d 4)
    have hB := abs_add_le ((1 / 16 : ℝ) * d 0 + (3 / 16) * d 1 + (5 / 16) * d 2) ((7 / 32) * d 3)
    have hC := abs_add_le ((1 / 16 : ℝ) * d 0 + (3 / 16) * d 1) ((5 / 16) * d 2)
    have hD := abs_add_le ((1 / 16 : ℝ) * d 0) ((3 / 16) * d 1)
    simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 16),
      abs_of_pos (by positivity : (0 : ℝ) < 3 / 16),
      abs_of_pos (by positivity : (0 : ℝ) < 5 / 16),
      abs_of_pos (by positivity : (0 : ℝ) < 7 / 32),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)] at hA hB hC hD
    linarith
  have ha3 : |stepVec^[5] d 3| ≤
      (3 / 16 : ℝ) * |d 0| + (1 / 4) * |d 1| + (7 / 32) * |d 2| + (5 / 16) * |d 3| +
        (1 / 16) * |d 4| := by
    rw [e3]
    have hA := abs_add_le ((3 / 16 : ℝ) * d 0 + (1 / 4) * d 1 + (7 / 32) * d 2 + (5 / 16) * d 3)
      ((1 / 16) * d 4)
    have hB := abs_add_le ((3 / 16 : ℝ) * d 0 + (1 / 4) * d 1 + (7 / 32) * d 2) ((5 / 16) * d 3)
    have hC := abs_add_le ((3 / 16 : ℝ) * d 0 + (1 / 4) * d 1) ((7 / 32) * d 2)
    have hD := abs_add_le ((3 / 16 : ℝ) * d 0) ((1 / 4) * d 1)
    simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / 16),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 4),
      abs_of_pos (by positivity : (0 : ℝ) < 7 / 32),
      abs_of_pos (by positivity : (0 : ℝ) < 5 / 16),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 16)] at hA hB hC hD
    linarith
  have ha4 : |stepVec^[5] d 4| ≤
      (1 / 16 : ℝ) * |d 0| + (1 / 16) * |d 1| + (3 / 32) * |d 3| + (1 / 4) * |d 4| := by
    rw [e4]
    have hA := abs_add_le ((1 / 16 : ℝ) * d 0 + (1 / 16) * d 1 + (3 / 32) * d 3) ((1 / 4) * d 4)
    have hB := abs_add_le ((1 / 16 : ℝ) * d 0 + (1 / 16) * d 1) ((3 / 32) * d 3)
    have hC := abs_add_le ((1 / 16 : ℝ) * d 0) ((1 / 16) * d 1)
    simp only [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 16),
      abs_of_pos (by positivity : (0 : ℝ) < 3 / 32),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)] at hA hB hC
    linarith
  linarith

private theorem l1_stepVec_iter_le (n : ℕ) (d : Fin 5 → ℝ) (hsum : ∑ i : Fin 5, d i = 0) :
    ∑ i : Fin 5, |stepVec^[n] d i| ≤ (11 / 16 : ℝ) ^ (n / 5) * ∑ i : Fin 5, |d i| := by
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    by_cases h5 : n < 5
    · have hdiv : n / 5 = 0 := Nat.div_eq_of_lt h5
      rw [hdiv, pow_zero, one_mul]
      clear ih h5 hdiv hsum
      induction n with
      | zero => simp
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        exact (l1_stepVec_le _).trans ihk
    · have hge : 5 ≤ n := Nat.le_of_not_lt h5
      have hdecomp : n = (n - 5) + 5 := (Nat.sub_add_cancel hge).symm
      have hdiv : n / 5 = (n - 5) / 5 + 1 := by omega
      rw [hdiv, pow_succ, mul_assoc]
      have hiter : stepVec^[n] d = stepVec^[n - 5] (stepVec^[5] d) := by
        conv_lhs => rw [hdecomp]
        rw [Function.iterate_add_apply]
      rw [hiter]
      have hsum5 : ∑ i : Fin 5, stepVec^[5] d i = 0 := by
        have hstep_sum : ∀ k, ∑ i : Fin 5, stepVec^[k] d i = 0 := fun k ↦ by
          induction k with
          | zero => simpa using hsum
          | succ m ihm => rw [Function.iterate_succ_apply', sum_stepVec, ihm]
        exact hstep_sum 5
      exact (ih (n - 5) (by omega) _ hsum5).trans
        (mul_le_mul_of_nonneg_left (l1_stepVec_iter5_le d hsum)
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 16) _))

/-- Sphere state frequencies of `cubicTreeCode` on $S_{r + 1}$. -/
private noncomputable def stateFreq (r : ℕ) (i : Fin 5) : ℝ :=
  (∑ u ∈ sphereFinset (r + 1), if treeState u.word = i then (1 : ℝ) else 0) /
    ((sphereFinset (r + 1)).card : ℝ)

private theorem stateFreq_succ (r : ℕ) : stateFreq (r + 1) = stepVec (stateFreq r) := by
  have hcard : ((sphereFinset (r + 2)).card : ℝ) = 2 * ((sphereFinset (r + 1)).card : ℝ) := by
    simp only [card_sphereFinset_succ]; push_cast; ring
  have hc_ne : ((sphereFinset (r + 1)).card : ℝ) ≠ 0 := by
    rw [card_sphereFinset_succ]; positivity
  ext i
  have hsum : ∑ u ∈ sphereFinset (r + 2), (if treeState u.word = i then (1 : ℝ) else 0) =
      ∑ u ∈ sphereFinset (r + 1),
        ((if nextTreeState (treeState u.word) true = i then (1 : ℝ) else 0) +
         (if nextTreeState (treeState u.word) false = i then (1 : ℝ) else 0)) := by
    rw [sum_sphereFinset_succ_succ]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_ne : u.word ≠ [] := fun h ↦ by
      have := (mem_sphereFinset (r + 1) u).mp hu; simp [h] at this
    rw [treeState_childL hu_ne, treeState_childR hu_ne]
  have hpoint : ∀ u ∈ sphereFinset (r + 1),
      ((if nextTreeState (treeState u.word) true = i then (1 : ℝ) else 0) +
       (if nextTreeState (treeState u.word) false = i then (1 : ℝ) else 0)) =
      match i with
      | 0 => if treeState u.word = 2 then 1 else 0
      | 1 => 2 * (if treeState u.word = 0 then 1 else 0)
      | 2 => (if treeState u.word = 3 then 1 else 0) + 2 * (if treeState u.word = 4 then 1 else 0)
      | 3 => 2 * (if treeState u.word = 1 then 1 else 0) + (if treeState u.word = 2 then 1 else 0)
      | 4 => if treeState u.word = 3 then 1 else 0 := by
    intro u _
    generalize treeState u.word = s
    fin_cases i <;> fin_cases s <;> simp [nextTreeState] <;> norm_num
  unfold stateFreq
  rw [hcard, hsum, Finset.sum_congr rfl hpoint]
  fin_cases i <;>
  · simp only [stepVec, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp [hc_ne]

/-- Upper bound for Theorem 12 (`paper.md:259`): `cubicTreeCode` has vertex density at most $4/7$
at `cubicRoot`, hence `codeDensity infCubicTree cubicTreeCode ≤ 4/7`. -/
theorem codeDensity_cubicTreeCode_le : codeDensity infCubicTree cubicTreeCode ≤ (4 : ℝ) / 7 := by
  classical
  have hle_root : codeDensity infCubicTree cubicTreeCode ≤
      vertexDensity infCubicTree cubicTreeCode cubicRoot :=
    csInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact vertexDensity_nonneg _ _ _⟩ ⟨cubicRoot, rfl⟩
  refine hle_root.trans ?_
  -- Bound |ρ_r - 4/7| ≤ 2 * (11/16)^(r/5) via Markov contraction.
  let d₀ : Fin 5 → ℝ := fun i ↦ stateFreq 0 i - piVec i
  have hsf0_sum : ∑ i : Fin 5, stateFreq 0 i = 1 := by
    unfold stateFreq
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_comm]
    have h1 : ∀ u ∈ sphereFinset 1,
        ∑ i : Fin 5, (if treeState u.word = i then (1 : ℝ) else 0) = 1 := fun u _ ↦ by
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      mul_inv_cancel₀ (by rw [card_sphereFinset_succ]; positivity)]
  have hsum_d0 : ∑ i : Fin 5, d₀ i = 0 := by
    have hpi : ∑ i : Fin 5, piVec i = 1 := by simp [Fin.sum_univ_five, piVec]; norm_num
    simp only [d₀, Finset.sum_sub_distrib, hsf0_sum, hpi, sub_self]
  have hd_eq : ∀ r : ℕ, (fun i ↦ stateFreq r i - piVec i) = stepVec^[r] d₀ := fun r ↦ by
    induction r with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih, stepVec_sub, stateFreq_succ, stepVec_piVec]
  have hd0_l1 : ∑ i : Fin 5, |d₀ i| ≤ 2 := by
    have hsf0_nonneg : ∀ i, 0 ≤ stateFreq 0 i := fun i ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg _)
    have hpi_nonneg : ∀ i, 0 ≤ piVec i := fun i ↦ by fin_cases i <;> simp [piVec] <;> norm_num
    have hpi_sum : ∑ i : Fin 5, piVec i = 1 := by simp [Fin.sum_univ_five, piVec]; norm_num
    calc ∑ i : Fin 5, |stateFreq 0 i - piVec i|
        ≤ ∑ i : Fin 5, (|stateFreq 0 i| + |piVec i|) :=
          Finset.sum_le_sum fun i _ ↦ abs_sub _ _
      _ = ∑ i : Fin 5, stateFreq 0 i + ∑ i : Fin 5, piVec i := by
          rw [Finset.sum_add_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (by solve_by_elim)
      _ = 2 := by linarith
  have hcode_sphere : ∀ r : ℕ,
      (∑ u ∈ sphereFinset (r + 1), if u ∈ cubicTreeCode then (1 : ℝ) else 0) /
        ((sphereFinset (r + 1)).card : ℝ) ≤ 4 / 7 + 2 * (11 / 16 : ℝ) ^ (r / 5) := fun r ↦ by
    have heq : (∑ u ∈ sphereFinset (r + 1), if u ∈ cubicTreeCode then (1 : ℝ) else 0) /
        ((sphereFinset (r + 1)).card : ℝ) =
        stateFreq r 0 + stateFreq r 1 + stateFreq r 2 := by
      unfold stateFreq
      rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [cubicTreeCode, Set.mem_ofPred_eq]
      have hs : ∀ s : Fin 5, (if s.val < 3 then (1 : ℝ) else 0) =
          ((if s = 0 then (1 : ℝ) else 0) + (if s = 1 then 1 else 0)) +
            (if s = 2 then 1 else 0) := fun s ↦ by fin_cases s <;> norm_num
      rw [← hs (treeState u.word)]
      by_cases h : (treeState u.word).val < 3 <;> simp only [h, ↓reduceIte]
    rw [heq]
    have hpi012 : piVec 0 + piVec 1 + piVec 2 = 4 / 7 := by simp [piVec]; norm_num
    have hl1 : ∑ i : Fin 5, |stateFreq r i - piVec i| ≤ 2 * (11 / 16 : ℝ) ^ (r / 5) := by
      have := l1_stepVec_iter_le r d₀ hsum_d0
      rw [← hd_eq r] at this
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 16) (r / 5)]
    have hsum3 : (stateFreq r 0 - piVec 0) + (stateFreq r 1 - piVec 1) +
        (stateFreq r 2 - piVec 2) ≤ ∑ i : Fin 5, |stateFreq r i - piVec i| := by
      simp only [Fin.sum_univ_five]
      linarith [le_abs_self (stateFreq r 0 - piVec 0), le_abs_self (stateFreq r 1 - piVec 1),
        le_abs_self (stateFreq r 2 - piVec 2), abs_nonneg (stateFreq r 3 - piVec 3),
        abs_nonneg (stateFreq r 4 - piVec 4)]
    linarith
  -- Show ballDensityRatio ≤ 4/7 + ε eventually for every ε > 0!
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε / 4)
    (by norm_num : (11 / 16 : ℝ) < 1)
  let r₀ := 5 * m
  have hr₀_err : ∀ r ≥ r₀, 2 * (11 / 16 : ℝ) ^ (r / 5) ≤ ε / 2 := fun r hr ↦ by
    have hdiv : m ≤ r / 5 := by omega
    have hpow : (11 / 16 : ℝ) ^ (r / 5) ≤ (11 / 16 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiv
    linarith
  -- For R > r₀, split B_R into B_{r₀} (size ≤ 3 * 2^{r₀}) and shells r = r₀ + 1 .. R.
  have hball_le : ∀ R : ℕ, r₀ < R →
      ballDensityRatio infCubicTree cubicTreeCode cubicRoot R ≤
        4 / 7 + ε / 2 + (3 * (2 : ℝ) ^ r₀) / ((ballFinset R).card : ℝ) := by
    intro R hR
    have hnum_eq : ((cubicTreeCode ∩ closedBallSet infCubicTree cubicRoot R).ncard : ℝ) =
        ∑ u ∈ ballFinset R, if u ∈ cubicTreeCode then (1 : ℝ) else 0 := by
      rw [← coe_ballFinset_eq_closedBallSet R]
      have hset : cubicTreeCode ∩ (ballFinset R : Set CubicTreeVertex) =
          ((ballFinset R).filter (· ∈ cubicTreeCode) : Set CubicTreeVertex) := by
        ext u; simp [and_comm]
      rw [hset, Set.ncard_coe_finset, Finset.sum_boole]
    have hden_eq : ((closedBallSet infCubicTree cubicRoot R).ncard : ℝ) =
        ((ballFinset R).card : ℝ) := by
      rw [← coe_ballFinset_eq_closedBallSet R, Set.ncard_coe_finset]
    have hdisj : ((Finset.range (R + 1)) : Set ℕ).PairwiseDisjoint sphereFinset :=
      fun _ _ _ _ hne ↦ pairwiseDisjoint_sphereFinset hne
    have hsum_ball : ∑ u ∈ ballFinset R, (if u ∈ cubicTreeCode then (1 : ℝ) else 0) =
        ∑ r ∈ Finset.range (R + 1),
          ∑ u ∈ sphereFinset r, if u ∈ cubicTreeCode then (1 : ℝ) else 0 := by
      rw [ballFinset_eq_biUnion]; exact Finset.sum_biUnion hdisj
    have hcard_ball : ((ballFinset R).card : ℝ) =
        ∑ r ∈ Finset.range (R + 1), ((sphereFinset r).card : ℝ) := by
      rw [ballFinset_eq_biUnion]
      rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    have hterm_le : ∀ r ∈ Finset.range (R + 1),
        (∑ u ∈ sphereFinset r, if u ∈ cubicTreeCode then (1 : ℝ) else 0) ≤
          (4 / 7 + ε / 2) * ((sphereFinset r).card : ℝ) +
            if r ≤ r₀ then ((sphereFinset r).card : ℝ) else 0 := by
      intro r _
      by_cases hle : r ≤ r₀
      · simp only [hle, ↓reduceIte]
        have h1 : (∑ u ∈ sphereFinset r, if u ∈ cubicTreeCode then (1 : ℝ) else 0) ≤
            ((sphereFinset r).card : ℝ) := by
          calc ∑ u ∈ sphereFinset r, (if u ∈ cubicTreeCode then (1 : ℝ) else 0)
              ≤ ∑ _u ∈ sphereFinset r, (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
            _ = ((sphereFinset r).card : ℝ) := by simp
        have h2 : 0 ≤ (4 / 7 + ε / 2) * ((sphereFinset r).card : ℝ) :=
          mul_nonneg (by linarith) (Nat.cast_nonneg _)
        linarith
      · simp only [hle, ↓reduceIte, add_zero]
        have hr_pos : 1 ≤ r := by omega
        obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
        have hsc_pos : (0 : ℝ) < ((sphereFinset (k + 1)).card : ℝ) := by
          rw [card_sphereFinset_succ]; positivity
        have h1 := (div_le_iff₀ hsc_pos).mp (hcode_sphere k)
        have h2 := hr₀_err k (by omega)
        nlinarith
    have hsum_le : ∑ u ∈ ballFinset R, (if u ∈ cubicTreeCode then (1 : ℝ) else 0) ≤
        (4 / 7 + ε / 2) * ((ballFinset R).card : ℝ) + 3 * (2 : ℝ) ^ r₀ := by
      rw [hsum_ball, hcard_ball]
      calc ∑ r ∈ Finset.range (R + 1),
            ∑ u ∈ sphereFinset r, (if u ∈ cubicTreeCode then (1 : ℝ) else 0)
          ≤ ∑ r ∈ Finset.range (R + 1),
              ((4 / 7 + ε / 2) * ((sphereFinset r).card : ℝ) +
                if r ≤ r₀ then ((sphereFinset r).card : ℝ) else 0) :=
            Finset.sum_le_sum hterm_le
        _ = (4 / 7 + ε / 2) * (∑ r ∈ Finset.range (R + 1), ((sphereFinset r).card : ℝ)) +
              ∑ r ∈ Finset.range (R + 1), if r ≤ r₀ then ((sphereFinset r).card : ℝ) else 0 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (4 / 7 + ε / 2) * (∑ r ∈ Finset.range (R + 1), ((sphereFinset r).card : ℝ)) +
              3 * (2 : ℝ) ^ r₀ := by
            gcongr
            have hfilt : ∑ r ∈ Finset.range (R + 1),
                (if r ≤ r₀ then ((sphereFinset r).card : ℝ) else 0) =
                ((ballFinset r₀).card : ℝ) := by
              rw [← Finset.sum_filter]
              have hfeq : (Finset.range (R + 1)).filter (· ≤ r₀) = Finset.range (r₀ + 1) := by
                ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [hfeq, ballFinset_eq_biUnion]
              rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ pairwiseDisjoint_sphereFinset hne),
                Nat.cast_sum]
            rw [hfilt]
            exact_mod_cast (ballFinset_card_lt r₀).le
    have hden_pos : (0 : ℝ) < ((ballFinset R).card : ℝ) :=
      Nat.cast_pos.mpr (ballFinset_card_pos R)
    rw [ballDensityRatio_eq_div, hnum_eq, hden_eq]
    calc (∑ u ∈ ballFinset R, if u ∈ cubicTreeCode then (1 : ℝ) else 0) / ((ballFinset R).card : ℝ)
        ≤ ((4 / 7 + ε / 2) * ((ballFinset R).card : ℝ) + 3 * (2 : ℝ) ^ r₀) /
            ((ballFinset R).card : ℝ) := div_le_div_of_nonneg_right hsum_le hden_pos.le
      _ = 4 / 7 + ε / 2 + (3 * (2 : ℝ) ^ r₀) / ((ballFinset R).card : ℝ) := by
            rw [add_div, mul_div_cancel_right₀ _ hden_pos.ne']
  -- Choose R₁ so (3 * 2^{r₀}) / |B_R| ≤ ε / 2 for all R ≥ R₁.
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℕ, r₀ < R₁ ∧
    (3 * (2 : ℝ) ^ r₀) / ((ballFinset R₁).card : ℝ) ≤ ε / 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((3 * (2 : ℝ) ^ r₀) / (ε / 2) + 2)
    refine ⟨max (r₀ + 1) M, by omega, ?_⟩
    have hcard_ge : (M : ℝ) ≤ ((ballFinset (max (r₀ + 1) M)).card : ℝ) := by
      have h1 := card_ballFinset_add_two (max (r₀ + 1) M)
      have h2 : max (r₀ + 1) M < 2 ^ (max (r₀ + 1) M) := Nat.lt_two_pow_self
      have h3 : M ≤ (ballFinset (max (r₀ + 1) M)).card := by omega
      exact_mod_cast h3
    have hpos : (0 : ℝ) < ((ballFinset (max (r₀ + 1) M)).card : ℝ) :=
      Nat.cast_pos.mpr (ballFinset_card_pos _)
    rw [div_le_iff₀ hpos]
    have hM' : (3 * (2 : ℝ) ^ r₀) ≤ (M : ℝ) * (ε / 2) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp (by linarith :
        (3 * (2 : ℝ) ^ r₀) / (ε / 2) < M)
      linarith
    nlinarith
  have hev : ∀ᶠ R in atTop, ballDensityRatio infCubicTree cubicTreeCode cubicRoot R ≤
    4 / 7 + ε := by
    rw [eventually_atTop]
    refine ⟨R₁, fun R hR ↦ ?_⟩
    have hmono : ((ballFinset R₁).card : ℝ) ≤ ((ballFinset R).card : ℝ) := by
      have h1 := card_ballFinset_add_two R₁
      have h2 := card_ballFinset_add_two R
      have hpow : 2 ^ R₁ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
      exact_mod_cast (by omega : (ballFinset R₁).card ≤ (ballFinset R).card)
    have hdiv_le : (3 * (2 : ℝ) ^ r₀) / ((ballFinset R).card : ℝ) ≤
        (3 * (2 : ℝ) ^ r₀) / ((ballFinset R₁).card : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (ballFinset_card_pos R₁)) hmono
    linarith [hball_le R (by omega), hdiv_le, hR₁.2]
  exact limsup_le_of_le (isCoboundedUnder_ballDensityRatio _ _ _) hev

/-- **Theorem 12** (`paper.md:259`): The minimum density of a redundant identifying code on the
infinite cubic tree $T_3$ is exactly $\frac{4}{7}$. -/
theorem minRedIcDensity_infCubicTree : minRedIcDensity infCubicTree = (4 : ℝ) / 7 := by
  refine le_antisymm ?_ ?_
  · exact (minRedIcDensity_le_of_isRedIC isRedIC_cubicTreeCode).trans codeDensity_cubicTreeCode_le
  · exact le_minRedIcDensity_of_forall ⟨cubicTreeCode, isRedIC_cubicTreeCode⟩
      fun _ hS ↦ four_sevenths_le_codeDensity_infCubicTree hS


end Papers.arxiv_2112_01685

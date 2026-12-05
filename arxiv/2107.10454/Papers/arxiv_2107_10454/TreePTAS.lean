module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.TreeMetric
public import Papers.arxiv_2107_10454.Reduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted-Tree Segmented-TSP DP and $L_p$-TSP PTAS (`main.tex:501-510`)

This module proves `Lemma \ref{segTSP}` and `Corollary \ref{thm:PTAS}` of Farhadi–Toriello–Tetali
(`arXiv:2107.10454`) on weighted-tree metrics `TreePt T hT w hw`:

* `TreeDPState`, `treeDPNode`, `card_treeDPState`, `mem_treeDPNode_iff`: parameterized bottom-up
  tree dynamic program with polynomial state space `2^M * (B + 1)^M * (n + 1)^M` per tree node,
  capturing both:
  1. Strongly polynomial `(1 + ε)`-approximation (`treeSegmentedTSPSolver`) for arbitrary
     nonnegative real edge weights `w : Sym2 V → ℝ` (quantized with `B = O(M n / ε)`).
  2. Exact pseudo-polynomial solver (`treeSegmentedTSPSolver_exact`) for integer edge weights
     bounded by `Tmax` (resolving the weak NP-hardness nuance of `main.tex:505`).
* `corollary_PTAS_weightedTrees`: unconditional `(1 + ε)`-approximation (PTAS) for $L_p$-TSP on
  arbitrary weighted-tree metrics for every `1 ≤ p ≤ ∞` and `ε > 0`, obtained by composing
  `treeSegmentedTSPSolver` with `theorem_reduction_approx`.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

/-! ### Parameterized Bottom-Up Tree DP for $M$-Segmented TSP -/

section TreeDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite set of vertices in the rooted subtree `hT.sector o u`. -/
noncomputable def sectorFinset {T : SimpleGraph V} (hT : T.IsTree) (o u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ v ∈ hT.sector o u

omit [DecidableEq V] in
theorem mem_sectorFinset {T : SimpleGraph V} (hT : T.IsTree) (o u v : V) :
    v ∈ sectorFinset hT o u ↔ v ∈ hT.sector o u := by
  classical
  simp [sectorFinset]

omit [DecidableEq V] in
theorem sectorFinset_root {T : SimpleGraph V} (hT : T.IsTree) (o : V) :
    sectorFinset hT o o = Finset.univ := by
  ext v; simp [mem_sectorFinset]

omit [DecidableEq V] in
theorem card_sectorFinset_child_lt {T : SimpleGraph V} (hT : T.IsTree) (o u c : V)
    (hc : hT.IsChild o u c) :
    (sectorFinset hT o c).card < (sectorFinset hT o u).card := by
  refine Finset.card_lt_card ⟨fun v hv ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_sectorFinset] at hv ⊢
    exact hT.mem_sector_iff.mpr
      (hT.isAncestor_trans hc.isAncestor (hT.mem_sector_iff.mp hv))
  · have hu : u ∈ sectorFinset hT o u := (mem_sectorFinset hT o u u).mpr (hT.self_mem_sector o u)
    exact hT.notMem_sector_of_isChild hc ((mem_sectorFinset hT o c u).mp (hsub hu))

/-- DP state at a tree node `u` for `M`-segmented TSP with per-segment quantized budget cap `B`
and vertex count `n = |V|`. -/
@[ext]
structure TreeDPState (M n B : ℕ) where
  /-- Whether node `u` belongs to segment `r`'s subtree `A_r`. -/
  inNode : Fin M → Bool
  /-- Quantized edge cost accumulated by segment `r` strictly inside `sector o u`. -/
  cost : Fin M → Fin (B + 1)
  /-- Number of vertices in `sector o u` whose first covering segment is `r`. -/
  firstCnt : Fin M → Fin (n + 1)
deriving DecidableEq

instance instFintypeTreeDPState (M n B : ℕ) : Fintype (TreeDPState M n B) :=
  Fintype.ofEquiv ((Fin M → Bool) × (Fin M → Fin (B + 1)) × (Fin M → Fin (n + 1)))
    { toFun := fun ⟨i, c, f⟩ ↦ ⟨i, c, f⟩
      invFun := fun st ↦ ⟨st.inNode, st.cost, st.firstCnt⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Exact polynomial state-space size of `TreeDPState M n B`: `2^M * (B + 1)^M * (n + 1)^M`. -/
theorem card_treeDPState (M n B : ℕ) :
    Fintype.card (TreeDPState M n B) = 2 ^ M * (B + 1) ^ M * (n + 1) ^ M := by
  have h1 : Fintype.card (TreeDPState M n B) =
      Fintype.card ((Fin M → Bool) × (Fin M → Fin (B + 1)) × (Fin M → Fin (n + 1))) :=
    Fintype.card_congr
      { toFun := fun st ↦ ⟨st.inNode, st.cost, st.firstCnt⟩
        invFun := fun ⟨i, c, f⟩ ↦ ⟨i, c, f⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [h1, Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi]
  simp [mul_assoc]

/-- Previous segment endpoint `vPrev o ep r`: `o` when `r = 0`, and `ep (r - 1)` otherwise. -/
def segPrevVertex {M : ℕ} (o : V) (ep : Fin M → V) (r : Fin M) : V :=
  if h : r.val = 0 then o else ep ⟨r.val - 1, by omega⟩

/-- Local mask validity at node `u`: `u` must be included in segment `r` whenever `u` is one of
`{tops r, segPrevVertex o ep r, ep r}`, and excluded whenever `u ∉ hT.sector o (tops r)`. -/
def nodeMaskValid {T : SimpleGraph V} (hT : T.IsTree) (o : V) {M : ℕ}
    (ep tops : Fin M → V) (u : V) (inU : Fin M → Bool) : Prop :=
  ∀ r : Fin M,
    ((u = tops r ∨ u = segPrevVertex o ep r ∨ u = ep r) → inU r = true) ∧
    (u ∉ hT.sector o (tops r) → inU r = false)

/-- Self-count contribution of a single vertex `u` with membership mask `inU`: `1` for the
smallest segment `r` with `inU r = true`, `0` for all other segments. -/
def selfFirstCnt {M : ℕ} (inU : Fin M → Bool) (r : Fin M) : ℕ :=
  if inU r = true ∧ ∀ q : Fin M, q < r → inU q = false then 1 else 0

/-- Initial singleton-node DP states at `u` before merging children. -/
noncomputable def treeDPInit {T : SimpleGraph V} (hT : T.IsTree) (o : V) {M B : ℕ}
    (ep tops : Fin M → V) (u : V) : Finset (TreeDPState M (Fintype.card V) B) := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨o⟩
  exact (Finset.univ.filter fun inU : Fin M → Bool ↦ nodeMaskValid hT o ep tops u inU).image
    fun inU ↦
      { inNode := inU
        cost := fun _ ↦ ⟨0, Nat.zero_lt_succ B⟩
        firstCnt := fun r ↦ ⟨selfFirstCnt inU r, by
          unfold selfFirstCnt; split_ifs <;> omega⟩ }

/-- Merge a child node `c`'s DP table `childStates` into the accumulated table `acc` at `u`. -/
noncomputable def treeDPMergeChild {M B : ℕ} (tops : Fin M → V) (qCost : Fin M → V → ℕ)
    (c : V) (acc childStates : Finset (TreeDPState M (Fintype.card V) B)) :
    Finset (TreeDPState M (Fintype.card V) B) := by
  classical
  let compat (p : TreeDPState M (Fintype.card V) B × TreeDPState M (Fintype.card V) B) : Prop :=
    (∀ r : Fin M, p.2.inNode r = true → c ≠ tops r → p.1.inNode r = true) ∧
    (∀ r : Fin M, (p.1.cost r).val + (p.2.cost r).val +
      (if p.2.inNode r = true ∧ c ≠ tops r then qCost r c else 0) ≤ B) ∧
    (∀ r : Fin M, (p.1.firstCnt r).val + (p.2.firstCnt r).val ≤ Fintype.card V)
  exact ((acc ×ˢ childStates).filter compat).attach.image fun ⟨p, hp⟩ ↦
    have hcomp := (Finset.mem_filter.mp hp).2
    { inNode := p.1.inNode
      cost := fun r ↦ ⟨(p.1.cost r).val + (p.2.cost r).val +
          (if p.2.inNode r = true ∧ c ≠ tops r then qCost r c else 0),
        Nat.lt_succ_of_le (hcomp.2.1 r)⟩
      firstCnt := fun r ↦ ⟨(p.1.firstCnt r).val + (p.2.firstCnt r).val,
        Nat.lt_succ_of_le (hcomp.2.2 r)⟩ }

/-- Bottom-up tree DP computing all reachable `TreeDPState` tuples at node `u` by folding
`treeDPMergeChild` over the children of `u`. -/
noncomputable def treeDPNode {T : SimpleGraph V} (hT : T.IsTree) (o : V) {M B : ℕ}
    (ep tops : Fin M → V) (qCost : Fin M → V → ℕ) (u : V) :
    Finset (TreeDPState M (Fintype.card V) B) := by
  classical
  let children := (hT.childrenFinset o u).toList
  exact children.attach.foldl
    (fun acc ⟨c, hc⟩ ↦
      have hchild : hT.IsChild o u c :=
        (hT.mem_childrenFinset_iff).mp (Finset.mem_toList.mp hc)
      have hcard_lt : (sectorFinset hT o c).card < (sectorFinset hT o u).card :=
        card_sectorFinset_child_lt hT o u c hchild
      treeDPMergeChild tops qCost c acc (treeDPNode hT o ep tops qCost c))
    (treeDPInit hT o ep tops u)
termination_by (sectorFinset hT o u).card

/-- Local validity of a tuple of segment-subtrees `A : Fin M → Finset V` restricted to a subset
`D ⊆ sectorFinset hT o u` containing `u`, together with its realized `TreeDPState`. -/
def TreeSubtreeTupleOn {T : SimpleGraph V} (hT : T.IsTree) (o : V) {M B : ℕ}
    (ep tops : Fin M → V) (qCost : Fin M → V → ℕ) (u : V) (D : Finset V)
    (A : Fin M → Finset V) (st : TreeDPState M (Fintype.card V) B) : Prop :=
  (∀ r, A r ⊆ D) ∧
  (∀ r, (u ∈ A r ↔ st.inNode r = true)) ∧
  (∀ r, ∀ v ∈ A r, v ∈ hT.sector o (tops r)) ∧
  (∀ r, ∀ v ∈ D, (v = tops r ∨ v = segPrevVertex o ep r ∨ v = ep r) → v ∈ A r) ∧
  (∀ r, ∀ v ∈ A r, v ≠ u → v ≠ tops r → hT.treeParent o v ∈ A r) ∧
  (∀ r, (st.cost r).val = ∑ v ∈ ((A r).erase u).filter (· ≠ tops r), qCost r v) ∧
  (∀ r, (st.firstCnt r).val = ((A r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A q).card)

/-- **Exact soundness & completeness characterization of `treeDPNode`**: a state `st` belongs to
`treeDPNode hT o ep tops qCost u` iff it is realized by a valid tuple of segment-subtrees on
`sectorFinset hT o u`. -/
theorem mem_treeDPNode_iff {T : SimpleGraph V} (hT : T.IsTree) (o : V) {M B : ℕ}
    (ep tops : Fin M → V) (qCost : Fin M → V → ℕ) (u : V)
    (st : TreeDPState M (Fintype.card V) B) :
    st ∈ treeDPNode hT o ep tops qCost u ↔
      ∃ A : Fin M → Finset V,
        TreeSubtreeTupleOn hT o ep tops qCost u (sectorFinset hT o u) A st := by
  classical
  -- Strong induction on `(sectorFinset hT o u).card`.
  induction hn : (sectorFinset hT o u).card using Nat.strong_induction_on generalizing u st with
  | ind m ih =>
    -- Prove the fold invariant over any nodup prefix `cs` of children of `u`.
    let domOf (cs : List V) : Finset V :=
      insert u (cs.toFinset.biUnion fun c ↦ sectorFinset hT o c)
    have hfold : ∀ (cs : List V) (hnd : cs.Nodup) (hsub : ∀ c ∈ cs, hT.IsChild o u c)
        (st' : TreeDPState M (Fintype.card V) B),
        st' ∈ cs.attach.foldl
          (fun acc ⟨c, hc⟩ ↦
            treeDPMergeChild tops qCost c acc (treeDPNode hT o ep tops qCost c))
          (treeDPInit hT o ep tops u) ↔
        ∃ A : Fin M → Finset V,
          TreeSubtreeTupleOn hT o ep tops qCost u (domOf cs) A st' := by
      intro cs
      induction cs using List.reverseRecOn with
      | nil =>
        intro _ _ st'
        simp only [List.attach_nil, List.foldl_nil, domOf, List.toFinset_nil, Finset.biUnion_empty]
        constructor
        · intro hmem
          unfold treeDPInit at hmem
          obtain ⟨inU, hinU_mem, rfl⟩ := Finset.mem_image.mp hmem
          have hval := (Finset.mem_filter.mp hinU_mem).2
          refine ⟨fun r ↦ if inU r = true then {u} else ∅, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r; dsimp only; split_ifs <;> simp
          · intro r; dsimp only; split_ifs with h <;> simp [h]
          · intro r v hv
            by_cases h : inU r = true
            · simp only [h, ↓reduceIte, Finset.mem_singleton] at hv; subst hv
              by_contra hnot
              have := (hval r).2 hnot; simp [h] at this
            · simp [h] at hv
          · intro r v hv hreq
            simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hv; subst hv
            simp [(hval r).1 hreq]
          · intro r v hv hne
            dsimp only at hv
            split_ifs at hv
            · exact absurd (Finset.mem_singleton.mp hv) hne
            · simp at hv
          · intro r; dsimp only; split_ifs <;> simp
          · intro r
            dsimp only [selfFirstCnt]
            by_cases h1 : inU r = true ∧ ∀ q : Fin M, q < r → inU q = false
            · have hif : (if inU r = true ∧ ∀ q : Fin M, q < r → inU q = false
                  then (1 : ℕ) else 0) = 1 := ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn
              rw [hif]
              have hfilt : ({u} : Finset V).filter (fun v ↦ ∀ q : Fin M, q < r →
                  v ∉ if inU q = true then ({u} : Finset V) else ∅) = {u} := by
                ext v; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
                rintro rfl q hq
                simp [h1.2 q hq]
              simp only [h1.1, ↓reduceIte, hfilt, Finset.card_singleton]
            · by_cases h2 : inU r = true
              · have hif : (if inU r = true ∧ ∀ q : Fin M, q < r → inU q = false
                    then (1 : ℕ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h h1
                rw [hif]
                have hfilt : ({u} : Finset V).filter (fun v ↦ ∀ q : Fin M, q < r →
                    v ∉ if inU q = true then ({u} : Finset V) else ∅) = ∅ := by
                  ext v; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
                    iff_false, not_and]
                  rintro rfl hall
                  apply h1
                  refine ⟨h2, fun q hq ↦ ?_⟩
                  have := hall q hq
                  cases hqval : inU q <;> simp [hqval] at this ⊢
                simp only [h2, ↓reduceIte, hfilt, Finset.card_empty]
              · have hif : (if inU r = true ∧ ∀ q : Fin M, q < r → inU q = false
                    then (1 : ℕ) else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h.1 h2
                rw [hif]
                have h2' : inU r = false := Bool.eq_false_iff.mpr h2
                rw [h2']; simp
        · rintro ⟨A, hAsub, hAin, hAsec, hAreq, _, hAcost, hAcnt⟩
          unfold treeDPInit
          refine Finset.mem_image.mpr
            ⟨st'.inNode, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro r
            refine ⟨fun hreq ↦ (hAin r).mp (hAreq r u (Finset.mem_singleton_self u) hreq),
              fun hnot ↦ ?_⟩
            cases hval : st'.inNode r
            · rfl
            · exact absurd (hAsec r u ((hAin r).mpr hval)) hnot
          · ext r
            · rfl
            · have h0 : (st'.cost r).val = 0 := by
                rw [hAcost r]
                have hempty : (A r).erase u = ∅ := by
                  ext v; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
                  intro hne hv
                  have := hAsub r hv
                  simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at this
                  exact hne this
                simp [hempty]
              exact h0.symm
            · have hEq : A r = if st'.inNode r = true then {u} else ∅ := by
                ext v
                split_ifs with h
                · simp only [Finset.mem_singleton]
                  exact ⟨fun hv ↦ by simpa using hAsub r hv, fun hv ↦ hv ▸ (hAin r).mpr h⟩
                · simp only [Finset.notMem_empty, iff_false]
                  intro hv
                  have hvu : v = u := by simpa using hAsub r hv
                  subst hvu; exact h ((hAin r).mp hv)
              rw [hAcnt r]
              dsimp only [selfFirstCnt]
              split_ifs with h1
              · have hfilt : (A r).filter (fun v ↦ ∀ q : Fin M, q < r → v ∉ A q) = {u} := by
                  ext v
                  simp only [Finset.mem_filter, Finset.mem_singleton]
                  constructor
                  · intro ⟨hv, _⟩; simpa using hAsub r hv
                  · rintro rfl
                    refine ⟨(hAin r).mpr h1.1, fun q hq hvq ↦ ?_⟩
                    have := (hAin q).mp hvq
                    rw [h1.2 q hq] at this; cases this
                simp [hfilt]
              · have hfilt : (A r).filter (fun v ↦ ∀ q : Fin M, q < r → v ∉ A q) = ∅ := by
                  ext v
                  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro hv hall
                  have hvu : v = u := by simpa using hAsub r hv
                  subst hvu
                  apply h1
                  refine ⟨(hAin r).mp hv, fun q hq ↦ ?_⟩
                  cases hqval : st'.inNode q
                  · rfl
                  · exact absurd ((hAin q).mpr hqval) (hall q hq)
                simp [hfilt]
      | append_singleton cs c ihc =>
        intro hnd hsub st'
        have hnd_cs : cs.Nodup := (List.nodup_append.mp hnd).1
        have hc_not_in : c ∉ cs := fun hm ↦
          (List.nodup_append.mp hnd).2.2 c hm c List.mem_cons_self rfl
        have hsub_cs : ∀ c' ∈ cs, hT.IsChild o u c' := fun c' hc' ↦ hsub c' (by simp [hc'])
        have hc_child : hT.IsChild o u c := hsub c (by simp)
        -- Disjointness between `domOf cs` and `sectorFinset hT o c`!
        have hdisj : Disjoint (domOf cs) (sectorFinset hT o c) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rw [mem_sectorFinset] at hv2
          simp only [domOf, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset] at hv1
          rcases hv1 with rfl | ⟨c', hc', hv_c'⟩
          · exact hT.notMem_sector_of_isChild hc_child hv2
          · rw [mem_sectorFinset] at hv_c'
            have hne : c' ≠ c := fun hEq ↦ hc_not_in (hEq ▸ hc')
            exact Set.disjoint_left.mp
              (hT.disjoint_sector_of_isChild_ne (hsub_cs c' hc') hc_child hne) hv_c' hv2
        have hdom_eq : domOf (cs ++ [c]) = domOf cs ∪ sectorFinset hT o c := by
          ext v
          simp only [domOf, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
            Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨x, hx | rfl, hv⟩)
            · left; left; rfl
            · left; right; exact ⟨x, hx, hv⟩
            · right; exact hv
          · rintro ((rfl | ⟨x, hx, hv⟩) | hv)
            · left; rfl
            · right; exact ⟨x, Or.inl hx, hv⟩
            · right; exact ⟨c, Or.inr rfl, hv⟩
        have hattach : (cs ++ [c]).attach.foldl
            (fun acc ⟨x, _⟩ ↦
              treeDPMergeChild tops qCost x acc (treeDPNode hT o ep tops qCost x))
            (treeDPInit (B := B) hT o ep tops u) =
            treeDPMergeChild tops qCost c
              (cs.attach.foldl
                (fun acc ⟨x, _⟩ ↦
                  treeDPMergeChild tops qCost x acc (treeDPNode hT o ep tops qCost x))
                (treeDPInit (B := B) hT o ep tops u))
              (treeDPNode hT o ep tops qCost c) := by
          have hmap : ∀ (l : List V),
              l.attach.foldl
                (fun acc ⟨x, _⟩ ↦
                  treeDPMergeChild tops qCost x acc (treeDPNode hT o ep tops qCost x))
                (treeDPInit (B := B) hT o ep tops u) =
              l.foldl
                (fun acc x ↦
                  treeDPMergeChild tops qCost x acc (treeDPNode hT o ep tops qCost x))
                (treeDPInit (B := B) hT o ep tops u) := by
            intro l
            conv_rhs => rw [← List.map_id l, ← List.attach_map_val (f := id) (l := l)]
            rw [List.foldl_map]; rfl
          rw [hmap, hmap, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hattach]
        have hcard_lt : (sectorFinset hT o c).card < m :=
          hn ▸ card_sectorFinset_child_lt hT o u c hc_child
        have hih_c := fun stC ↦ ih (sectorFinset hT o c).card hcard_lt c stC rfl
        have hih_cs := ihc hnd_cs hsub_cs
        -- Prove `st' ∈ treeDPMergeChild ... ↔ ∃ A, TreeSubtreeTupleOn ... (domOf (cs ++ [c]))`.
        constructor
        · intro hmem
          unfold treeDPMergeChild at hmem
          obtain ⟨⟨⟨st1, st2⟩, hp⟩, _, hst_eq⟩ := Finset.mem_image.mp hmem
          obtain ⟨hp_prod, hcomp⟩ := Finset.mem_filter.mp hp
          obtain ⟨hst1_mem, hst2_mem⟩ := Finset.mem_product.mp hp_prod
          obtain ⟨A1, hA1⟩ := (hih_cs st1).mp hst1_mem
          obtain ⟨A2, hA2⟩ := (hih_c st2).mp hst2_mem
          refine ⟨fun r ↦ A1 r ∪ A2 r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro r; rw [hdom_eq]; exact Finset.union_subset_union (hA1.1 r) (hA2.1 r)
          · intro r
            have hu_not_A2 : u ∉ A2 r := fun hu2 ↦
              Finset.disjoint_left.mp hdisj (Finset.mem_insert_self u _) (hA2.1 r hu2)
            rw [← hst_eq]; simp only [Finset.mem_union, hu_not_A2, or_false]; exact hA1.2.1 r
          · intro r v hv
            rcases Finset.mem_union.mp hv with hv1 | hv2
            · exact hA1.2.2.1 r v hv1
            · exact hA2.2.2.1 r v hv2
          · intro r v hv hreq
            rw [hdom_eq, Finset.mem_union] at hv
            rcases hv with hv1 | hv2
            · exact Finset.mem_union_left _ (hA1.2.2.2.1 r v hv1 hreq)
            · exact Finset.mem_union_right _ (hA2.2.2.2.1 r v hv2 hreq)
          · intro r v hv hvu hvtop
            rcases Finset.mem_union.mp hv with hv1 | hv2
            · exact Finset.mem_union_left _ (hA1.2.2.2.2.1 r v hv1 hvu hvtop)
            · by_cases hvc : v = c
              · rw [hvc] at hv2 hvtop ⊢
                have hpar : hT.treeParent o c = u := hT.isAncestor_treeParent_of_isChild hc_child
                rw [hpar]
                have hst2_true : st2.inNode r = true := (hA2.2.1 r).mp hv2
                have hst1_true : st1.inNode r = true := hcomp.1 r hst2_true hvtop
                exact Finset.mem_union_left _ ((hA1.2.1 r).mpr hst1_true)
              · exact Finset.mem_union_right _ (hA2.2.2.2.2.1 r v hv2 hvc hvtop)
          · intro r
            rw [← hst_eq]
            dsimp only
            rw [hA1.2.2.2.2.2.1 r, hA2.2.2.2.2.2.1 r]
            have hdisj_r : Disjoint (A1 r) (A2 r) := hdisj.mono (hA1.1 r) (hA2.1 r)
            have hu_not_A2 : u ∉ A2 r := fun hu2 ↦
              Finset.disjoint_left.mp hdisj (Finset.mem_insert_self u _) (hA2.1 r hu2)
            have hsplit_er : ((A1 r ∪ A2 r).erase u).filter (· ≠ tops r) =
                (((A1 r).erase u).filter (· ≠ tops r)) ∪ ((A2 r).filter (· ≠ tops r)) := by
              ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
              constructor
              · rintro ⟨⟨hne_u, h1 | h2⟩, hne_t⟩
                · left; exact ⟨⟨hne_u, h1⟩, hne_t⟩
                · right; exact ⟨h2, hne_t⟩
              · rintro (⟨⟨hne_u, h1⟩, hne_t⟩ | ⟨h2, hne_t⟩)
                · exact ⟨⟨hne_u, Or.inl h1⟩, hne_t⟩
                · exact ⟨⟨fun hEq ↦ hu_not_A2 (hEq ▸ h2), Or.inr h2⟩, hne_t⟩
            rw [hsplit_er, Finset.sum_union (hdisj_r.mono
              (fun v hv ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hv).1)
              (fun v hv ↦ (Finset.mem_filter.mp hv).1)), add_assoc]
            congr 1
            by_cases hc_in : st2.inNode r = true ∧ c ≠ tops r
            · have hcA2 : c ∈ (A2 r).filter (· ≠ tops r) :=
                Finset.mem_filter.mpr ⟨(hA2.2.1 r).mpr hc_in.1, hc_in.2⟩
              have her : ((A2 r).filter (· ≠ tops r)).erase c =
                  ((A2 r).erase c).filter (· ≠ tops r) := by
                ext v; simp [Finset.mem_erase, Finset.mem_filter]; tauto
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hc_in h]
              rw [← Finset.sum_erase_add _ _ hcA2, her]
            · simp only [hc_in, ↓reduceIte, add_zero]
              congr 1
              ext v
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hv2⟩, hne_t⟩; exact ⟨hv2, hne_t⟩
              · intro ⟨hv2, hne_t⟩
                refine ⟨⟨fun hvc ↦ hc_in ⟨(hA2.2.1 r).mp (hvc ▸ hv2), hvc ▸ hne_t⟩, hv2⟩, hne_t⟩
          · intro r
            rw [← hst_eq]
            dsimp only
            rw [hA1.2.2.2.2.2.2 r, hA2.2.2.2.2.2.2 r]
            have hfilt_eq : ((A1 r ∪ A2 r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A1 q ∪ A2 q) =
                ((A1 r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A1 q) ∪
                ((A2 r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A2 q) := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_union, not_or]
              constructor
              · rintro ⟨h1 | h2, hall⟩
                · left; exact ⟨h1, fun q hq ↦ (hall q hq).1⟩
                · right; exact ⟨h2, fun q hq ↦ (hall q hq).2⟩
              · rintro (⟨h1, hall⟩ | ⟨h2, hall⟩)
                · refine ⟨Or.inl h1, fun q hq ↦ ⟨hall q hq, fun h2q ↦
                    Finset.disjoint_left.mp hdisj (hA1.1 r h1) (hA2.1 q h2q)⟩⟩
                · refine ⟨Or.inr h2, fun q hq ↦ ⟨fun h1q ↦
                    Finset.disjoint_left.mp hdisj (hA1.1 q h1q) (hA2.1 r h2), hall q hq⟩⟩
            rw [hfilt_eq, Finset.card_union_of_disjoint (hdisj.mono
              (fun v hv ↦ hA1.1 r (Finset.mem_filter.mp hv).1)
              (fun v hv ↦ hA2.1 r (Finset.mem_filter.mp hv).1))]
        · -- Completeness: split `A r` into `A1 r = A r ∩ domOf cs` and `A2 r = A r ∩ sector o c`.
          rintro ⟨A, hAsub, hAin, hAsec, hAreq, hAup, hAcost, hAcnt⟩
          let A1 (r : Fin M) : Finset V := A r ∩ domOf cs
          let A2 (r : Fin M) : Finset V := A r ∩ sectorFinset hT o c
          have hA_union : ∀ r, A r = A1 r ∪ A2 r := fun r ↦ by
            ext v; simp only [A1, A2, Finset.mem_union, Finset.mem_inter]
            constructor
            · intro hv; have := hdom_eq ▸ hAsub r hv; rw [Finset.mem_union] at this; tauto
            · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
          have hdisj_A : ∀ r₁ r₂, Disjoint (A1 r₁) (A2 r₂) := fun r₁ r₂ ↦
            hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
          have hu_in_dom : u ∈ domOf cs := Finset.mem_insert_self u _
          have hu_not_A2 : ∀ r, u ∉ A2 r := fun r hu2 ↦
            Finset.disjoint_left.mp hdisj hu_in_dom (Finset.mem_inter.mp hu2).2
          -- Build `st1` and `st2` and verify bounds `≤ B`, `≤ n`!
          have hcost_split : ∀ r,
              ∑ v ∈ ((A r).erase u).filter (· ≠ tops r), qCost r v =
              (∑ v ∈ ((A1 r).erase u).filter (· ≠ tops r), qCost r v) +
              (∑ v ∈ ((A2 r).erase c).filter (· ≠ tops r), qCost r v) +
              (if c ∈ A2 r ∧ c ≠ tops r then qCost r c else 0) := by
            intro r
            have hsp : ((A r).erase u).filter (· ≠ tops r) =
                (((A1 r).erase u).filter (· ≠ tops r)) ∪ ((A2 r).filter (· ≠ tops r)) := by
              rw [hA_union r]; ext v
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_union]
              constructor
              · rintro ⟨⟨hne_u, h1 | h2⟩, hne_t⟩
                · left; exact ⟨⟨hne_u, h1⟩, hne_t⟩
                · right; exact ⟨h2, hne_t⟩
              · rintro (⟨⟨hne_u, h1⟩, hne_t⟩ | ⟨h2, hne_t⟩)
                · exact ⟨⟨hne_u, Or.inl h1⟩, hne_t⟩
                · exact ⟨⟨fun hEq ↦ hu_not_A2 r (hEq ▸ h2), Or.inr h2⟩, hne_t⟩
            rw [hsp, Finset.sum_union ((hdisj_A r r).mono
              (fun v hv ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hv).1)
              (fun v hv ↦ (Finset.mem_filter.mp hv).1))]
            rw [add_assoc]; congr 1
            by_cases hc2 : c ∈ A2 r ∧ c ≠ tops r
            · have hc_mem : c ∈ (A2 r).filter (· ≠ tops r) := Finset.mem_filter.mpr hc2
              have her : ((A2 r).filter (· ≠ tops r)).erase c =
                  ((A2 r).erase c).filter (· ≠ tops r) := by
                ext v; simp [Finset.mem_erase, Finset.mem_filter]; tauto
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hc2 h]
              rw [← Finset.sum_erase_add _ _ hc_mem, her]
            · simp only [hc2, ↓reduceIte, add_zero]
              congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · intro ⟨hv2, hne_t⟩
                exact ⟨⟨fun hvc ↦ hc2 ⟨hvc ▸ hv2, hvc ▸ hne_t⟩, hv2⟩, hne_t⟩
              · rintro ⟨⟨_, hv2⟩, hne_t⟩; exact ⟨hv2, hne_t⟩
          have hcnt_split : ∀ r,
              ((A r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A q).card =
              ((A1 r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A1 q).card +
              ((A2 r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A2 q).card := by
            intro r
            have hfilt_eq : ((A r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A q) =
                ((A1 r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A1 q) ∪
                ((A2 r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A2 q) := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · intro ⟨hv, hall⟩
                rw [hA_union r, Finset.mem_union] at hv
                rcases hv with h1 | h2
                · left
                  exact ⟨h1, fun q hq h1q ↦ hall q hq (hA_union q ▸ Finset.mem_union_left _ h1q)⟩
                · right
                  exact ⟨h2, fun q hq h2q ↦ hall q hq (hA_union q ▸ Finset.mem_union_right _ h2q)⟩
              · rintro (⟨h1, hall⟩ | ⟨h2, hall⟩)
                · refine ⟨hA_union r ▸ Finset.mem_union_left _ h1, fun q hq hvq ↦ ?_⟩
                  rw [hA_union q, Finset.mem_union] at hvq
                  rcases hvq with h1q | h2q
                  · exact hall q hq h1q
                  · exact Finset.disjoint_left.mp (hdisj_A r q) h1 h2q
                · refine ⟨hA_union r ▸ Finset.mem_union_right _ h2, fun q hq hvq ↦ ?_⟩
                  rw [hA_union q, Finset.mem_union] at hvq
                  rcases hvq with h1q | h2q
                  · exact Finset.disjoint_left.mp (hdisj_A q r) h1q h2
                  · exact hall q hq h2q
            rw [hfilt_eq, Finset.card_union_of_disjoint ((hdisj_A r r).mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
          let st1 : TreeDPState M (Fintype.card V) B :=
            { inNode := st'.inNode
              cost := fun r ↦ ⟨∑ v ∈ ((A1 r).erase u).filter (· ≠ tops r), qCost r v, by
                have h1 := hcost_split r; have h2 := hAcost r; have h3 := (st'.cost r).isLt; omega⟩
              firstCnt := fun r ↦ ⟨((A1 r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A1 q).card, by
                have h1 := hcnt_split r; have h2 := hAcnt r
                have h3 := (st'.firstCnt r).isLt; omega⟩ }
          let st2 : TreeDPState M (Fintype.card V) B :=
            { inNode := fun r ↦ decide (c ∈ A2 r)
              cost := fun r ↦ ⟨∑ v ∈ ((A2 r).erase c).filter (· ≠ tops r), qCost r v, by
                have h1 := hcost_split r; have h2 := hAcost r; have h3 := (st'.cost r).isLt; omega⟩
              firstCnt := fun r ↦ ⟨((A2 r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A2 q).card, by
                have h1 := hcnt_split r; have h2 := hAcnt r
                have h3 := (st'.firstCnt r).isLt; omega⟩ }
          -- Verify `st1` and `st2` satisfy `TreeSubtreeTupleOn`.
          have hst1_in : st1 ∈ cs.attach.foldl
              (fun acc ⟨x, _⟩ ↦
                treeDPMergeChild tops qCost x acc (treeDPNode hT o ep tops qCost x))
              (treeDPInit (B := B) hT o ep tops u) := by
            rw [hih_cs st1]
            refine ⟨A1, fun r ↦ Finset.inter_subset_right, fun r ↦ ?_,
              fun r v hv ↦ hAsec r v (Finset.mem_inter.mp hv).1,
              fun r v hv hreq ↦ Finset.mem_inter.mpr
                ⟨hAreq r v (hdom_eq ▸ Finset.mem_union_left _ hv) hreq, hv⟩,
              fun r v hv hvu hvtop ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
            · simp only [A1, Finset.mem_inter, hu_in_dom, and_true]; exact hAin r
            · obtain ⟨hvA, hvdom⟩ := Finset.mem_inter.mp hv
              refine Finset.mem_inter.mpr ⟨hAup r v hvA hvu hvtop, ?_⟩
              simp only [domOf, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset] at hvdom ⊢
              rcases hvdom with rfl | ⟨c', hc', hvc'⟩
              · exact absurd rfl hvu
              · by_cases hv_eq : v = c'
                · rw [hv_eq]; left; exact hT.isAncestor_treeParent_of_isChild (hsub_cs c' hc')
                · right; refine ⟨c', hc', ?_⟩
                  rw [mem_sectorFinset] at hvc' ⊢
                  have hv_ne_o : v ≠ o := fun h0 ↦ by
                    subst h0
                    have := hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp hvc')
                    exact (hsub_cs c' hc').ne_root this
                  have hanc : hT.IsAncestor o c' v := hT.mem_sector_iff.mp hvc'
                  exact hT.mem_sector_iff.mpr
                    (((hT.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne_o).mp hanc).resolve_left
                      (Ne.symm hv_eq))
          have hst2_in : st2 ∈ treeDPNode hT o ep tops qCost c := by
            rw [hih_c st2]
            refine ⟨A2, fun r ↦ Finset.inter_subset_right, fun r ↦ by simp [st2],
              fun r v hv ↦ hAsec r v (Finset.mem_inter.mp hv).1,
              fun r v hv hreq ↦ Finset.mem_inter.mpr
                ⟨hAreq r v (hdom_eq ▸ Finset.mem_union_right _ hv) hreq, hv⟩,
              fun r v hv hvc hvtop ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
            obtain ⟨hvA, hvsec⟩ := Finset.mem_inter.mp hv
            have hvu : v ≠ u := fun hEq ↦ by
              rw [hEq] at hvsec
              exact hT.notMem_sector_of_isChild hc_child ((mem_sectorFinset hT o c u).mp hvsec)
            refine Finset.mem_inter.mpr ⟨hAup r v hvA hvu hvtop, ?_⟩
            rw [mem_sectorFinset] at hvsec ⊢
            have hv_ne_o : v ≠ o := fun h0 ↦ by
              subst h0
              exact hc_child.ne_root (hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp hvsec))
            exact hT.mem_sector_iff.mpr
              (((hT.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne_o).mp
                (hT.mem_sector_iff.mp hvsec)).resolve_left (Ne.symm hvc))
          -- Verify compatibility `(st1, st2)` and equality with `st'`!
          have hcomp : (∀ r : Fin M, st2.inNode r = true → c ≠ tops r → st1.inNode r = true) ∧
              (∀ r : Fin M, (st1.cost r).val + (st2.cost r).val +
                (if st2.inNode r = true ∧ c ≠ tops r then qCost r c else 0) ≤ B) ∧
              (∀ r : Fin M, (st1.firstCnt r).val + (st2.firstCnt r).val ≤ Fintype.card V) := by
            refine ⟨fun r hc2 hne_t ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
            · have hcA2 : c ∈ A2 r := by simpa [st2] using hc2
              have hcA : c ∈ A r := (Finset.mem_inter.mp hcA2).1
              have hcu : c ≠ u := hc_child.ne.symm
              have hpar := hAup r c hcA hcu hne_t
              rw [hT.isAncestor_treeParent_of_isChild hc_child] at hpar
              exact (hAin r).mp hpar
            · have h1 := hcost_split r; have h2 := hAcost r; have h3 := (st'.cost r).isLt
              have hiff : (st2.inNode r = true ∧ c ≠ tops r) ↔ (c ∈ A2 r ∧ c ≠ tops r) := by
                simp [st2]
              simp only [hiff]
              dsimp only [st1, st2]; omega
            · have h1 := hcnt_split r; have h2 := hAcnt r; have h3 := (st'.firstCnt r).isLt
              dsimp only [st1, st2]; omega
          unfold treeDPMergeChild
          refine Finset.mem_image.mpr ⟨⟨(st1, st2),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hst1_in, hst2_in⟩, hcomp⟩⟩,
            Finset.mem_attach _ _, ?_⟩
          ext r
          · rfl
          · have h1 := hcost_split r; have h2 := hAcost r
            have hiff : (st2.inNode r = true ∧ c ≠ tops r) ↔ (c ∈ A2 r ∧ c ≠ tops r) := by
              simp [st2]
            simp only [hiff]
            dsimp only [st1, st2]; omega
          · have h1 := hcnt_split r; have h2 := hAcnt r
            dsimp only [st1, st2]; omega
    -- Apply `hfold` to `cs := (hT.childrenFinset o u).toList`!
    have hdom_all : domOf (hT.childrenFinset o u).toList = sectorFinset hT o u := by
      ext v
      simp only [domOf, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
        Finset.mem_toList, hT.mem_childrenFinset_iff, mem_sectorFinset]
      have hsec_eq := hT.sector_eq_insert_biUnion_children o u
      have hmem_iff : v ∈ hT.sector o u ↔ v = u ∨ ∃ c, hT.IsChild o u c ∧ v ∈ hT.sector o c := by
        rw [hsec_eq]
        simp [hT.mem_children_iff]
      exact hmem_iff.symm
    rw [treeDPNode]
    rw [hfold (hT.childrenFinset o u).toList (Finset.nodup_toList _)
      (fun c hc ↦ (hT.mem_childrenFinset_iff).mp (Finset.mem_toList.mp hc)) st, hdom_all]

end TreeDP

/-! ### Weighted-Tree Segmented-TSP Solvers & Unconditional $L_p$-TSP PTAS -/

section TreePTASSolver

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge cost of parent edge `e_u` for segment `r` given guessed endpoints `ep`. -/
noncomputable def treeSegEdgeCost {T : SimpleGraph V} (hT : T.IsTree) (w : Sym2 V → ℝ)
    (o : V) {M : ℕ} (ep : Fin M → V) (r : Fin M) (u : V) : ℝ :=
  (treeSegEdgeMult hT o (segPrevVertex o ep r) (ep r) u : ℝ) * w (treeParentEdge hT o u)

/-- Generic DP solver for `M`-segmented TSP on a weighted tree `TreePt T hT w hw` given any
quantization `(B, qCost, scale)` and approximation factor `α` satisfying the per-edge upper bound
and feasible-instance quantization slack bound. -/
private noncomputable def treeSegmentedTSPSolveCore {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} (s : TreePt T hT w hw) {M : ℕ}
    (inst : SegmentedTSPInstance (TreePt T hT w hw) s M) (B : ℕ)
    (qCost : (Fin M → V) → Fin M → V → ℕ) (scale : Fin M → ℝ) (α : ℝ) :
    Option (Route (TreePt T hT w hw) s) := by
  classical
  let o := s.val
  let goodTuple (p : (Fin M → V) × (Fin M → V)) : Prop :=
    ∃ st : TreeDPState M (Fintype.card V) B,
      st ∈ treeDPNode hT o p.1 p.2 (qCost p.1) o ∧
      (∀ r : Fin M, (∑ q ∈ Finset.univ.filter (· ≤ r),
        scale q * ((st.cost q).val : ℝ)) ≤ α * inst.deadlines r) ∧
      (∀ r : Fin M, inst.counts r ≤
        ∑ q ∈ Finset.univ.filter (· ≤ r), (st.firstCnt q).val)
  exact if h : ∃ p : (Fin M → V) × (Fin M → V), goodTuple p then
    let p := h.choose
    let hst_ex : goodTuple p := h.choose_spec
    let st := hst_ex.choose
    have hst_mem : st ∈ treeDPNode hT o p.1 p.2 (qCost p.1) o := hst_ex.choose_spec.1
    have hA_ex : ∃ A : Fin M → Finset V,
        TreeSubtreeTupleOn hT o p.1 p.2 (qCost p.1) o (sectorFinset hT o o) A st :=
      (mem_treeDPNode_iff hT o p.1 p.2 (qCost p.1) o st).mp hst_mem
    let A := hA_ex.choose
    have hA_spec := hA_ex.choose_spec
    have hU : ∀ r : Fin M, ∃ U : List (TreePt T hT w hw),
        U.head? = some ⟨segPrevVertex o p.1 r⟩ ∧ U.getLast? = some ⟨p.1 r⟩ ∧
        (∀ v ∈ A r, (⟨v⟩ : TreePt T hT w hw) ∈ U) ∧
        walkLen U = ∑ u ∈ (A r).erase (p.2 r), treeSegEdgeCost hT w o p.1 r u := fun r ↦ by
      have hvalid : TreeSubtreeValid hT o (p.2 r) (A r) := by
        refine ⟨hA_spec.2.2.2.1 r (p.2 r) (by simp [sectorFinset_root]) (Or.inl rfl),
          hA_spec.2.2.1 r, fun v hv hvtop ↦ ?_⟩
        have hvo : v ≠ o := fun h0 ↦ by
          subst h0
          exact hvtop (hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp (hA_spec.2.2.1 r o hv))).symm
        exact hA_spec.2.2.2.2.1 r v hv hvo hvtop
      have ha : segPrevVertex o p.1 r ∈ A r :=
        hA_spec.2.2.2.1 r _ (by simp [sectorFinset_root]) (Or.inr (Or.inl rfl))
      have hb : p.1 r ∈ A r :=
        hA_spec.2.2.2.1 r _ (by simp [sectorFinset_root]) (Or.inr (Or.inr rfl))
      exact exists_treeWalk_of_subtree o (p.2 r) hvalid ha hb
    let walks : List (List (TreePt T hT w hw)) := (List.finRange M).map fun r ↦ (hU r).choose
    let fullWalk : List (TreePt T hT w hw) := joinOpenWalks s walks
    have hhd : fullWalk.head? = some s := by
      cases hM : M with
      | zero =>
        subst hM
        simp only [fullWalk, walks, List.finRange_zero, List.map_nil, joinOpenWalks_nil]
        rfl
      | succ M' =>
        have hne : walks ≠ [] := by simp [walks, hM]
        have hne_all : ∀ u ∈ walks, u ≠ [] := by
          intro u hu
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu
          intro hnil; have := (hU r).choose_spec.1; rw [hnil] at this; simp at this
        have hhd0 : (walks.head hne).head? = some s := by
          have h0 : walks.head hne = (hU ⟨0, by omega⟩).choose := by
            rw [List.head_eq_getElem]; simp [walks]
          rw [h0]
          simpa [segPrevVertex, o] using (hU ⟨0, by omega⟩).choose_spec.1
        have hgl_last : (walks.getLast hne).getLast? = some ⟨p.1 ⟨M', by omega⟩⟩ := by
          have hl : walks.getLast hne = (hU ⟨M', by omega⟩).choose := by
            rw [List.getLast_eq_getElem]; simp [walks, hM]
          rw [hl]; exact (hU ⟨M', by omega⟩).choose_spec.2.1
        have hchain : ∀ (i : ℕ) (hi : i + 1 < walks.length),
            (walks[i]'(by omega)).getLast? = (walks[i + 1]'hi).head? := by
          intro i hi
          simp only [walks, List.length_map, List.length_finRange] at hi
          simp only [walks, List.getElem_map, List.getElem_finRange]
          rw [(hU ⟨i, by omega⟩).choose_spec.2.1, (hU ⟨i + 1, hi⟩).choose_spec.1]
          simp [segPrevVertex]
        exact (joinOpenWalks_chain_spec s walks s ⟨p.1 ⟨M', by omega⟩⟩ hne hne_all
          hhd0 hgl_last hchain).1
    some (shortcutWalk fullWalk hhd)
  else none

private theorem treeSegmentedTSPSolveCore_sound {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} (s : TreePt T hT w hw) {M : ℕ}
    (inst : SegmentedTSPInstance (TreePt T hT w hw) s M) (B : ℕ)
    (qCost : (Fin M → V) → Fin M → V → ℕ) (scale : Fin M → ℝ) (α : ℝ)
    (_hscale_nn : ∀ r, 0 ≤ scale r)
    (hub : ∀ ep r u, u ≠ s.val →
      qCost ep r u ≤ B →
      treeSegEdgeCost hT w s.val ep r u ≤ scale r * (qCost ep r u : ℝ))
    {σ : Route (TreePt T hT w hw) s}
    (hsol : treeSegmentedTSPSolveCore s inst B qCost scale α = some σ) :
    SatisfiesDeadlines σ inst α := by
  classical
  let o := s.val
  unfold treeSegmentedTSPSolveCore at hsol
  dsimp only at hsol
  split_ifs at hsol with h
  injection hsol with hσ
  subst hσ
  -- Extract the DP witness `p, st, A, U`.
  let p := h.choose
  let hst_ex := h.choose_spec
  let st := hst_ex.choose
  have hst_mem : st ∈ treeDPNode hT o p.1 p.2 (qCost p.1) o := hst_ex.choose_spec.1
  have hst_cost : ∀ r : Fin M,
      (∑ q ∈ Finset.univ.filter (· ≤ r), scale q * ((st.cost q).val : ℝ)) ≤
        α * inst.deadlines r := hst_ex.choose_spec.2.1
  have hst_cnt : ∀ r : Fin M,
      inst.counts r ≤ ∑ q ∈ Finset.univ.filter (· ≤ r), (st.firstCnt q).val :=
    hst_ex.choose_spec.2.2
  have hA_ex : ∃ A : Fin M → Finset V,
      TreeSubtreeTupleOn hT o p.1 p.2 (qCost p.1) o (sectorFinset hT o o) A st :=
    (mem_treeDPNode_iff hT o p.1 p.2 (qCost p.1) o st).mp hst_mem
  let A := hA_ex.choose
  have hA_spec := hA_ex.choose_spec
  -- Check `SatisfiesDeadlines` at each segment `r : Fin M` with `0 < inst.counts r`.
  intro r hr_pos
  have hM_pos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  -- Extract walk properties from the exact construction in `treeSegmentedTSPSolveCore`.
  have hU_len : ∀ q : Fin M,
      ∑ u ∈ (A q).erase (p.2 q), treeSegEdgeCost hT w o p.1 q u ≤
        scale q * ((st.cost q).val : ℝ) := by
    intro q
    have her_eq : ((A q).erase o).filter (· ≠ p.2 q) = (A q).erase (p.2 q) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hu⟩, hne⟩; exact ⟨hne, hu⟩
      · rintro ⟨hne, hu⟩
        have huo : u ≠ o := fun h0 ↦ by
          subst h0
          exact hne (hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp (hA_spec.2.2.1 q o hu))).symm
        exact ⟨⟨huo, hu⟩, hne⟩
    have hcost_q : (st.cost q).val = ∑ u ∈ (A q).erase (p.2 q), qCost p.1 q u := by
      rw [hA_spec.2.2.2.2.2.1 q, her_eq]
    rw [hcost_q, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have huo : u ≠ o := fun h0 ↦ by
      subst h0
      exact (Finset.ne_of_mem_erase hu)
        (hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp
          (hA_spec.2.2.1 q o (Finset.mem_of_mem_erase hu)))).symm
    have hq_le_B : qCost p.1 q u ≤ B := by
      have h1 : qCost p.1 q u ≤ ∑ x ∈ (A q).erase (p.2 q), qCost p.1 q x :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
      have h2 := (st.cost q).isLt
      omega
    exact hub p.1 q u huo hq_le_B
  -- Reconstruct the exact `walks` list used inside `treeSegmentedTSPSolveCore`.
  -- Notice the goal's `shortcutWalk (joinOpenWalks s walks) _` directly has `walks` in the goal!
  generalize_proofs hA_pf hU_pf hhd_pf
  set walks : List (List (TreePt T hT w hw)) := (List.finRange M).map fun q ↦ (hU_pf q).choose
  have hne : walks ≠ [] := by simp [walks]; omega
  have hne_all : ∀ u ∈ walks, u ≠ [] := by
    intro u hu; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hu
    intro hnil; have := (hU_pf q).choose_spec.1; rw [hnil] at this; simp at this
  have hhd0 : (walks.head hne).head? = some s := by
    rw [List.head_eq_getElem]; simp only [walks, List.getElem_map]
    simpa [segPrevVertex, o] using (hU_pf ⟨0, hM_pos⟩).choose_spec.1
  have hgl_last : (walks.getLast hne).getLast? = some ⟨p.1 ⟨M - 1, by omega⟩⟩ := by
    rw [List.getLast_eq_getElem]
    simp only [walks, List.length_map, List.length_finRange, List.getElem_map,
      List.getElem_finRange]
    exact (hU_pf ⟨M - 1, by omega⟩).choose_spec.2.1
  have hchain : ∀ (i : ℕ) (hi : i + 1 < walks.length),
      (walks[i]'(by omega)).getLast? = (walks[i + 1]'hi).head? := by
    intro i hi
    simp only [walks, List.length_map, List.length_finRange] at hi
    simp only [walks, List.getElem_map, List.getElem_finRange]
    rw [(hU_pf ⟨i, by omega⟩).choose_spec.2.1, (hU_pf ⟨i + 1, hi⟩).choose_spec.1]
    simp [segPrevVertex]
  obtain ⟨suf, hsplit, hlen_take⟩ := joinOpenWalks_take_prefix s walks hne hne_all
    hhd0 hgl_last hchain (Nat.succ_pos r.val) (by simp [walks])
  -- Prefix `joinOpenWalks s (walks.take (r.val + 1))` covers `⋃_{q ≤ r} A q`!
  have hcov_card : inst.counts r ≤ (joinOpenWalks s (walks.take (r.val + 1))).toFinset.card := by
    have hdisj_first : Set.PairwiseDisjoint
        ((Finset.univ.filter (· ≤ r) : Finset (Fin M)) : Set (Fin M))
        (fun q : Fin M ↦ (A q).filter fun v ↦ ∀ q' : Fin M, q' < q → v ∉ A q') := by
      intro q₁ _ q₂ _ hne_q
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases lt_or_gt_of_ne hne_q with hlt | hgt
      · exact (Finset.mem_filter.mp hv2).2 q₁ hlt (Finset.mem_filter.mp hv1).1
      · exact (Finset.mem_filter.mp hv1).2 q₂ hgt (Finset.mem_filter.mp hv2).1
    have hsub_cov : ((Finset.univ.filter (· ≤ r)).biUnion fun q ↦
        (A q).filter fun v ↦ ∀ q' : Fin M, q' < q → v ∉ A q').image TreePt.mk ⊆
        (joinOpenWalks s (walks.take (r.val + 1))).toFinset := by
      intro pt hpt
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hpt
      obtain ⟨q, hq_le, hv_q⟩ := Finset.mem_biUnion.mp hv
      have hv_Aq : v ∈ A q := (Finset.mem_filter.mp hv_q).1
      have hq_val : q.val ≤ r.val := (Finset.mem_filter.mp hq_le).2
      have htake_ne : walks.take (r.val + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [walks] at this
      have htake_all : ∀ u ∈ walks.take (r.val + 1), u ≠ [] :=
        fun u hu ↦ hne_all u (List.mem_of_mem_take hu)
      have htake_hd : ((walks.take (r.val + 1)).head htake_ne).head? = some s := by
        rw [List.head_eq_getElem, List.getElem_take]
        simp only [walks, List.getElem_map]
        simpa [segPrevVertex, o] using (hU_pf ⟨0, hM_pos⟩).choose_spec.1
      have htake_gl : ((walks.take (r.val + 1)).getLast htake_ne).getLast? = some ⟨p.1 r⟩ := by
        rw [List.getLast_eq_getElem]
        have hl : (walks.take (r.val + 1)).length = r.val + 1 := by simp [walks]
        simp only [hl, Nat.add_sub_cancel, List.getElem_take]
        simp only [walks, List.getElem_map, List.getElem_finRange]
        exact (hU_pf r).choose_spec.2.1
      have htake_ch : ∀ (i : ℕ) (hi : i + 1 < (walks.take (r.val + 1)).length),
          ((walks.take (r.val + 1))[i]'(by omega)).getLast? =
            ((walks.take (r.val + 1))[i + 1]'hi).head? := by
        intro i hi
        have hl : (walks.take (r.val + 1)).length = r.val + 1 := by simp [walks]
        rw [List.getElem_take, List.getElem_take]
        exact hchain i (by simp [walks]; omega)
      have hmem_take : (hU_pf q).choose ∈ walks.take (r.val + 1) := by
        have hidx :
            (walks.take (r.val + 1))[q.val]'(by simp [walks]; omega) = (hU_pf q).choose := by
          rw [List.getElem_take]; simp [walks]
        exact hidx ▸ List.getElem_mem _
      have hmem_j := (joinOpenWalks_chain_spec s (walks.take (r.val + 1)) s ⟨p.1 r⟩
        htake_ne htake_all htake_hd htake_gl htake_ch).2.2.1 _ hmem_take ⟨v⟩
        ((hU_pf q).choose_spec.2.2.1 v hv_Aq)
      exact List.mem_toFinset.mpr hmem_j
    have hinj_mk : Function.Injective (TreePt.mk (T := T) (hT := hT) (w := w) (hw := hw)) :=
      fun _ _ h ↦ congrArg TreePt.val h
    calc inst.counts r
        ≤ ∑ q ∈ Finset.univ.filter (· ≤ r), (st.firstCnt q).val := hst_cnt r
      _ = ∑ q ∈ Finset.univ.filter (· ≤ r),
            ((A q).filter fun v ↦ ∀ q' : Fin M, q' < q → v ∉ A q').card := by
          refine Finset.sum_congr rfl fun q _ ↦ hA_spec.2.2.2.2.2.2 q
      _ = ((Finset.univ.filter (· ≤ r)).biUnion fun q ↦
            (A q).filter fun v ↦ ∀ q' : Fin M, q' < q → v ∉ A q').card :=
          (Finset.card_biUnion hdisj_first).symm
      _ = (((Finset.univ.filter (· ≤ r)).biUnion _).image TreePt.mk).card :=
          (Finset.card_image_of_injective _ hinj_mk).symm
      _ ≤ (joinOpenWalks s (walks.take (r.val + 1))).toFinset.card := Finset.card_le_card hsub_cov
  -- Prefix length `≤ α * inst.deadlines r`!
  have hlen_le : walkLen (joinOpenWalks s (walks.take (r.val + 1))) ≤ α * inst.deadlines r := by
    rw [hlen_take]
    have hsum_eq : ((walks.take (r.val + 1)).map walkLen).sum =
        ∑ q ∈ Finset.univ.filter (· ≤ r), walkLen (hU_pf q).choose := by
      have htake_eq : walks.take (r.val + 1) =
          (List.ofFn fun i : Fin (r.val + 1) ↦ (hU_pf ⟨i.val, by omega⟩).choose) := by
        refine List.ext_getElem (by simp [walks]) fun i hi1 hi2 ↦ by
          rw [List.getElem_take, List.getElem_ofFn]; simp [walks]
      rw [htake_eq, List.map_ofFn, List.sum_ofFn]
      refine Finset.sum_nbij (fun i : Fin (r.val + 1) ↦ (⟨i.val, by omega⟩ : Fin M)) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp; omega)⟩
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val (n := M)) h)
      · intro q hq
        have hqle : q.val ≤ r.val := (Finset.mem_filter.mp hq).2
        exact ⟨⟨q.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hsum_eq]
    calc ∑ q ∈ Finset.univ.filter (· ≤ r), walkLen (hU_pf q).choose
        = ∑ q ∈ Finset.univ.filter (· ≤ r),
            ∑ u ∈ (A q).erase (p.2 q), treeSegEdgeCost hT w o p.1 q u :=
          Finset.sum_congr rfl fun q _ ↦ (hU_pf q).choose_spec.2.2.2
      _ ≤ ∑ q ∈ Finset.univ.filter (· ≤ r), scale q * ((st.cost q).val : ℝ) :=
          Finset.sum_le_sum fun q _ ↦ hU_len q
      _ ≤ α * inst.deadlines r := hst_cost r
  -- Conclude via `stepTime_shortcutWalk_le_of_prefix_card`!
  have hstep := stepTime_shortcutWalk_le_of_prefix_card hhd_pf hsplit hcov_card
    ⟨inst.counts r - 1, lt_of_lt_of_le (Nat.sub_lt hr_pos Nat.zero_lt_one) (inst.counts_le r)⟩
    (Nat.sub_lt hr_pos Nat.zero_lt_one)
  exact hstep.trans hlen_le

private theorem treeSegmentedTSPSolveCore_complete {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} (s : TreePt T hT w hw) {M : ℕ}
    (inst : SegmentedTSPInstance (TreePt T hT w hw) s M) (B : ℕ)
    (qCost : (Fin M → V) → Fin M → V → ℕ) (scale : Fin M → ℝ) (α : ℝ)
    (hquant_fit : ∀ (ep : Fin M → V) (A : Fin M → Finset V) (tops : Fin M → V),
      (∀ r : Fin M, (∑ q ∈ Finset.univ.filter (· ≤ r),
        ∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q u) ≤ inst.deadlines r) →
      (∀ r : Fin M, (∑ u ∈ (A r).erase (tops r), qCost ep r u) ≤ B) ∧
      (∀ r : Fin M, (∑ q ∈ Finset.univ.filter (· ≤ r),
        scale q * ((∑ u ∈ (A q).erase (tops q), qCost ep q u : ℕ) : ℝ)) ≤ α * inst.deadlines r))
    (hfeas : inst.IsFeasible) :
    (treeSegmentedTSPSolveCore s inst B qCost scale α).isSome := by
  classical
  obtain ⟨σ, hsat⟩ := hfeas
  let o := s.val
  -- For each segment `r : Fin M`, take the maximal prefix index `idx r` covered by time `t_r`.
  let idx (r : Fin M) : ℕ :=
    max (inst.counts r)
      (Finset.univ.filter fun a : Fin (Fintype.card (TreePt T hT w hw)) ↦
        stepTime σ a ≤ inst.deadlines r).card
  -- Even simpler: take `cnt r := max 1 (inst.counts r)`? Wait: if `inst.counts r = 0`, segment `r`
  -- can simply stay at `segPrevVertex o ep r` (walk `[vPrev]`, length `0`)!
  -- Using `m r := max 1 (inst.counts r)` works if `s` is already at `stepTime 0 = 0 ≤ deadlines r`!
  -- YES! Because `stepTime σ 0 = 0 ≤ inst.deadlines r` ALWAYS!
  have hcard_pos : 0 < Fintype.card (TreePt T hT w hw) := Fintype.card_pos_iff.mpr ⟨s⟩
  let m (r : Fin M) : ℕ := max 1 (inst.counts r)
  have hm_pos : ∀ r, 0 < m r := fun r ↦ lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hm_le : ∀ r, m r ≤ Fintype.card (TreePt T hT w hw) := fun r ↦
    max_le hcard_pos (inst.counts_le r)
  have hm_mono : Monotone m := fun r₁ r₂ hr ↦ max_le_max le_rfl (inst.counts_mono hr)
  have hm_time : ∀ r : Fin M,
      stepTime σ ⟨m r - 1, by have := hm_pos r; have := hm_le r; omega⟩ ≤ inst.deadlines r := by
    intro r
    rcases Nat.eq_zero_or_pos (inst.counts r) with h0 | hpos
    · have hm1 : m r = 1 := by simp [m, h0]
      have hidx0 : (⟨m r - 1, by have := hm_pos r; have := hm_le r; omega⟩ :
          Fin (Fintype.card (TreePt T hT w hw))) = ⟨0, hcard_pos⟩ := Fin.ext (by simp [hm1])
      rw [hidx0, stepTime_zero]; exact inst.deadlines_nonneg r
    · have hmeq : m r = inst.counts r := max_eq_right hpos
      have hidx : (⟨m r - 1, by have := hm_pos r; have := hm_le r; omega⟩ :
          Fin (Fintype.card (TreePt T hT w hw))) =
          ⟨inst.counts r - 1, lt_of_lt_of_le (Nat.sub_lt hpos Nat.zero_lt_one)
            (inst.counts_le r)⟩ := Fin.ext (by simp [hmeq])
      rw [hidx]; simpa using hsat r hpos
  -- Split `σ` into `M` consecutive sub-walks `W_r` from `m(r-1) - 1` to `m(r) - 1`!
  let startIdx (r : Fin M) : ℕ := if h : r.val = 0 then 0 else m ⟨r.val - 1, by omega⟩ - 1
  let endIdx (r : Fin M) : ℕ := m r - 1
  have hse_le : ∀ r : Fin M, startIdx r ≤ endIdx r := fun r ↦ by
    dsimp only [startIdx, endIdx]
    split_ifs with h0
    · omega
    · have := hm_mono
        (show (⟨r.val - 1, by omega⟩ : Fin M) ≤ r from Fin.le_def.mpr (by dsimp; omega))
      omega
  have hend_lt : ∀ r : Fin M, endIdx r < Fintype.card (TreePt T hT w hw) := fun r ↦ by
    have := hm_pos r; have := hm_le r; dsimp [endIdx]; omega
  let W (r : Fin M) : List (TreePt T hT w hw) :=
    (List.finRange (endIdx r - startIdx r + 1)).map fun i ↦
      σ.order ⟨startIdx r + i.val, by have := hse_le r; have := hend_lt r; omega⟩
  let ep : Fin M → V := fun r ↦ (σ.order ⟨endIdx r, hend_lt r⟩).val
  have hW_hd : ∀ r : Fin M, (W r).head? = some ⟨segPrevVertex o ep r⟩ := by
    intro r
    unfold W
    rw [List.finRange_succ, List.map_cons, List.head?_cons]
    congr 1; apply TreePt.ext
    dsimp only [segPrevVertex, startIdx]
    split_ifs with h0
    · simp only [Fin.val_zero, add_zero]
      have hfin : (⟨0, by have := hend_lt r; omega⟩ :
          Fin (Fintype.card (TreePt T hT w hw))) = ⟨0, hcard_pos⟩ := Fin.ext rfl
      rw [hfin, σ.start_eq]
    · dsimp only [ep, endIdx]
      rfl
  have hW_gl : ∀ r : Fin M, (W r).getLast? = some ⟨ep r⟩ := by
    intro r
    have hne : W r ≠ [] := by simp [W]
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    congr 1; apply TreePt.ext
    simp only [W, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
    dsimp only [ep]; congr 2; apply Fin.ext; dsimp; have := hse_le r; omega
  -- Exact walk length of `W r`: `stepTime σ (endIdx r) - stepTime σ (startIdx r)`.
  have hW_len : ∀ r : Fin M,
      walkLen (W r) =
        stepTime σ ⟨endIdx r, hend_lt r⟩ -
        stepTime σ ⟨startIdx r, lt_of_le_of_lt (hse_le r) (hend_lt r)⟩ := by
    intro r
    have hgen : ∀ (d : ℕ) (hd : startIdx r + d < Fintype.card (TreePt T hT w hw)),
        walkLen ((List.finRange (d + 1)).map fun i ↦ σ.order ⟨startIdx r + i.val, by omega⟩) =
          stepTime σ ⟨startIdx r + d, hd⟩ -
          stepTime σ ⟨startIdx r, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.map_cons,
          walkLen_singleton]
        have hfin : (⟨startIdx r + 0, hd⟩ : Fin (Fintype.card (TreePt T hT w hw))) =
            ⟨startIdx r, by omega⟩ := Fin.ext (by simp)
        rw [hfin, sub_self]
      | succ d ih =>
        intro hd
        let l1 := (List.finRange (d + 1)).map fun i ↦ σ.order ⟨startIdx r + i.val, by omega⟩
        let l2 := (List.finRange (d + 2)).map fun i ↦ σ.order ⟨startIdx r + i.val, by omega⟩
        have hl2_eq : l2 = l1 ++ [σ.order ⟨startIdx r + d + 1, by omega⟩] := by
          refine List.ext_getElem (by simp [l1, l2]) fun i hi1 hi2 ↦ ?_
          simp only [l2, List.getElem_map, List.getElem_finRange]
          by_cases hlt : i < d + 1
          · rw [List.getElem_append_left (by simp [l1]; omega)]
            simp [l1]
          · rw [List.getElem_append_right (by simp [l1]; omega)]
            have hi : i = d + 1 := by simp [l2] at hi1; omega
            subst hi
            simp only [l1, List.length_map, List.length_finRange, Nat.sub_self,
              List.getElem_singleton]
            congr 1
        have hl1_ne : l1 ≠ [] := by simp [l1]
        have hl1_split : l1 = l1.dropLast ++ [σ.order ⟨startIdx r + d, by omega⟩] := by
          have h := (List.dropLast_append_getLast hl1_ne).symm
          have hgl : l1.getLast hl1_ne = σ.order ⟨startIdx r + d, by omega⟩ := by
            rw [List.getLast_eq_getElem]; simp [l1]
          rwa [hgl] at h
        change walkLen l2 = _
        rw [hl2_eq]
        conv_lhs => rw [hl1_split, List.append_assoc]
        have hcons : [σ.order ⟨startIdx r + d, by omega⟩] ++
            [σ.order ⟨startIdx r + d + 1, by omega⟩] =
            σ.order ⟨startIdx r + d, by omega⟩ :: [σ.order ⟨startIdx r + d + 1, by omega⟩] := rfl
        rw [hcons, walkLen_append_cons, ← hl1_split, ih (by omega), walkLen_cons_cons,
          walkLen_singleton, add_zero]
        have hstep_succ : stepTime σ ⟨startIdx r + (d + 1), hd⟩ =
            stepTime σ ⟨startIdx r + d, by omega⟩ +
            dist (σ.order ⟨startIdx r + d, by omega⟩) (σ.order ⟨startIdx r + d + 1, by omega⟩) := by
          rw [stepTime_eq_sum, stepTime_eq_sum]
          exact (Fin.sum_univ_castSucc (n := startIdx r + d)
            (f := fun i : Fin (startIdx r + d + 1) ↦
            dist (σ.order ⟨i.val, by omega⟩) (σ.order ⟨i.val + 1, by omega⟩)))
        linarith
    have hsub := hgen (endIdx r - startIdx r) (by have := hse_le r; have := hend_lt r; omega)
    have hidx_eq : (⟨startIdx r + (endIdx r - startIdx r), by
        have := hse_le r; have := hend_lt r; omega⟩ :
        Fin (Fintype.card (TreePt T hT w hw))) = ⟨endIdx r, hend_lt r⟩ :=
      Fin.ext (by dsimp; have := hse_le r; omega)
    rw [hidx_eq] at hsub
    exact hsub
  -- Telescoping sum of `walkLen (W q)` for `q ≤ r` equals `stepTime σ (endIdx r) ≤ deadlines r`!
  have htele : ∀ r : Fin M,
      ∑ q ∈ Finset.univ.filter (· ≤ r), walkLen (W q) = stepTime σ ⟨endIdx r, hend_lt r⟩ := by
    intro r
    have hind : ∀ (k : ℕ) (hk : k < M),
        ∑ q ∈ Finset.univ.filter (fun q : Fin M ↦ q.val ≤ k), walkLen (W q) =
          stepTime σ ⟨endIdx ⟨k, hk⟩, hend_lt ⟨k, hk⟩⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hfilt : (Finset.univ.filter fun q : Fin M ↦ q.val ≤ 0) = {⟨0, hk⟩} := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_singleton, hW_len ⟨0, hk⟩]
        have hst0 : (⟨startIdx ⟨0, hk⟩, by have := hse_le ⟨0, hk⟩; have := hend_lt ⟨0, hk⟩; omega⟩ :
            Fin (Fintype.card (TreePt T hT w hw))) = ⟨0, hcard_pos⟩ := Fin.ext (by simp [startIdx])
        rw [hst0, stepTime_zero, sub_zero]
      | succ k ih =>
        intro hk
        have hsplit : (Finset.univ.filter fun q : Fin M ↦ q.val ≤ k + 1) =
            insert ⟨k + 1, hk⟩ (Finset.univ.filter fun q : Fin M ↦ q.val ≤ k) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨k + 1, hk⟩ : Fin M) ∉ Finset.univ.filter fun q : Fin M ↦ q.val ≤ k := by
          simp
        rw [hsplit, Finset.sum_insert hnot, ih (by omega), hW_len ⟨k + 1, hk⟩]
        have hst_eq : (⟨startIdx ⟨k + 1, hk⟩, by
            have := hse_le ⟨k + 1, hk⟩; have := hend_lt ⟨k + 1, hk⟩; omega⟩ :
            Fin (Fintype.card (TreePt T hT w hw))) =
            ⟨endIdx ⟨k, by omega⟩, hend_lt ⟨k, by omega⟩⟩ := Fin.ext (by simp [startIdx, endIdx])
        rw [hst_eq]; ring
    exact hind r.val r.isLt
  -- Apply `treeWalk_lower_bound` to each segment walk `W r` to get `(tops r, A r)`!
  have hlb : ∀ r : Fin M,
      ∃ top ∈ treeHullFinset hT ((W r).map TreePt.val).toFinset,
        TreeSubtreeValid hT o top (treeHullFinset hT ((W r).map TreePt.val).toFinset) ∧
        segPrevVertex o ep r ∈ treeHullFinset hT ((W r).map TreePt.val).toFinset ∧
        ep r ∈ treeHullFinset hT ((W r).map TreePt.val).toFinset ∧
        ((W r).map TreePt.val).toFinset ⊆ treeHullFinset hT ((W r).map TreePt.val).toFinset ∧
        ∑ u ∈ (treeHullFinset hT ((W r).map TreePt.val).toFinset).erase top,
          treeSegEdgeCost hT w o ep r u ≤ walkLen (W r) := fun r ↦
    treeWalk_lower_bound o (hW_hd r) (hW_gl r)
  let A (r : Fin M) : Finset V := treeHullFinset hT ((W r).map TreePt.val).toFinset
  let tops (r : Fin M) : V := (hlb r).choose
  have htops_spec := fun r ↦ (hlb r).choose_spec
  have hcost_cum : ∀ r : Fin M,
      (∑ q ∈ Finset.univ.filter (· ≤ r),
        ∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w o ep q u) ≤ inst.deadlines r := fun r ↦
    (Finset.sum_le_sum fun q _ ↦ (htops_spec q).2.2.2.2.2).trans
      ((htele r).le.trans (hm_time r))
  obtain ⟨hfit_B, hfit_α⟩ := hquant_fit ep A tops hcost_cum
  -- Build the realized `TreeDPState` at root `o`!
  let st : TreeDPState M (Fintype.card V) B :=
    { inNode := fun r ↦ decide (o ∈ A r)
      cost := fun r ↦ ⟨∑ u ∈ (A r).erase (tops r), qCost ep r u, Nat.lt_succ_of_le (hfit_B r)⟩
      firstCnt := fun r ↦ ⟨((A r).filter fun v ↦ ∀ q : Fin M, q < r → v ∉ A q).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_le_univ _))⟩ }
  have hst_mem : st ∈ treeDPNode hT o ep tops (qCost ep) o := by
    rw [mem_treeDPNode_iff]
    refine ⟨A, fun r ↦ by simp [sectorFinset_root], fun r ↦ by simp [st],
      fun r v hv ↦ (htops_spec r).2.1.2.1 v hv,
      fun r v _ hreq ↦ ?_,
      fun r v hv _ hvtop ↦ (htops_spec r).2.1.2.2 v hv hvtop,
      fun r ↦ ?_, fun _ ↦ rfl⟩
    · rcases hreq with rfl | rfl | rfl
      · exact (htops_spec r).1
      · exact (htops_spec r).2.2.1
      · exact (htops_spec r).2.2.2.1
    · dsimp only [st]
      congr 1; ext v; simp only [Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨hne, hv⟩
        exact ⟨⟨(htops_spec r).2.1.ne_root hv hne, hv⟩, hne⟩
      · rintro ⟨⟨_, hv⟩, hne⟩; exact ⟨hne, hv⟩
  -- Verify cumulative first-cover count `≥ inst.counts r`!
  have hcnt_ge : ∀ r : Fin M,
      inst.counts r ≤ ∑ q ∈ Finset.univ.filter (· ≤ r), (st.firstCnt q).val := by
    intro r
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ.filter (· ≤ r) : Finset (Fin M)) : Set (Fin M))
        (fun q : Fin M ↦ (A q).filter fun v ↦ ∀ q' : Fin M, q' < q → v ∉ A q') := by
      intro q₁ _ q₂ _ hne_q
      change Disjoint _ _; rw [Finset.disjoint_left]; intro v hv1 hv2
      rcases lt_or_gt_of_ne hne_q with hlt | hgt
      · exact (Finset.mem_filter.mp hv2).2 q₁ hlt (Finset.mem_filter.mp hv1).1
      · exact (Finset.mem_filter.mp hv1).2 q₂ hgt (Finset.mem_filter.mp hv2).1
    have hunion : (Finset.univ.filter (· ≤ r)).biUnion (fun q ↦
        (A q).filter fun v ↦ ∀ q' : Fin M, q' < q → v ∉ A q') =
        (Finset.univ.filter (· ≤ r)).biUnion A := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, hq, hv, _⟩; exact ⟨q, hq, hv⟩
      · rintro ⟨q, hq, hv⟩
        let S : Finset (Fin M) := Finset.univ.filter fun q' ↦ v ∈ A q'
        have hneS : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        set q0 := S.min' hneS
        refine ⟨q0, (Finset.min'_le S q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)).trans hq,
          (Finset.mem_filter.mp (Finset.min'_mem S hneS)).2, fun q' hlt hvq' ↦ ?_⟩
        exact not_lt.mpr (Finset.min'_le S q' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvq'⟩)) hlt
    -- Every vertex `σ.order j` (`j < inst.counts r`) lies in `⋃_{q ≤ r} A q`!
    have hsub_σ : (Finset.univ.image fun j : Fin (inst.counts r) ↦
        (σ.order ⟨j.val, lt_of_lt_of_le j.isLt (inst.counts_le r)⟩).val) ⊆
        (Finset.univ.filter (· ≤ r)).biUnion A := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      -- Find the first segment `q ≤ r` with `j.val ≤ endIdx q`!
      let Q : Finset (Fin M) := Finset.univ.filter fun q ↦ j.val ≤ endIdx q
      have hrQ : r ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [endIdx, m]; have := j.isLt; omega⟩
      set q := Q.min' ⟨r, hrQ⟩
      have hq_le_r : q ≤ r := Finset.min'_le Q r hrQ
      have hj_le : j.val ≤ endIdx q := (Finset.mem_filter.mp (Finset.min'_mem Q ⟨r, hrQ⟩)).2
      have hj_ge : startIdx q ≤ j.val := by
        dsimp only [startIdx]
        split_ifs with h0
        · exact Nat.zero_le _
        · let qPrev : Fin M := ⟨q.val - 1, by omega⟩
          have hqPrev_lt : qPrev < q := Fin.lt_def.mpr (by dsimp [qPrev]; omega)
          have hnot : qPrev ∉ Q := fun hm ↦ not_lt.mpr (Finset.min'_le Q qPrev hm) hqPrev_lt
          have hgt : endIdx qPrev < j.val := by
            by_contra hle; push Not at hle
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          have hqeq : (⟨q.val - 1, by omega⟩ : Fin M) = qPrev := rfl
          rw [hqeq]; dsimp only [endIdx] at hgt; omega
      have hmem_W : σ.order ⟨j.val, lt_of_lt_of_le j.isLt (inst.counts_le r)⟩ ∈ W q := by
        refine List.mem_map.mpr ⟨⟨j.val - startIdx q, by omega⟩, List.mem_finRange _, ?_⟩
        congr 1; apply Fin.ext; dsimp; omega
      have hmem_Vset : (σ.order ⟨j.val, lt_of_lt_of_le j.isLt (inst.counts_le r)⟩).val ∈
          ((W q).map TreePt.val).toFinset :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem_W, rfl⟩)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_le_r⟩,
        (htops_spec q).2.2.2.2.1 hmem_Vset⟩
    have hinj : Function.Injective (fun j : Fin (inst.counts r) ↦
        (σ.order ⟨j.val, lt_of_lt_of_le j.isLt (inst.counts_le r)⟩).val) := fun a b h ↦ by
      have hpt : σ.order ⟨a.val, _⟩ = σ.order ⟨b.val, _⟩ := TreePt.ext h
      exact Fin.ext (by simpa using congrArg Fin.val (σ.order.injective hpt))
    calc inst.counts r
        = (Finset.univ.image fun j : Fin (inst.counts r) ↦
            (σ.order ⟨j.val, lt_of_lt_of_le j.isLt (inst.counts_le r)⟩).val).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      _ ≤ ((Finset.univ.filter (· ≤ r)).biUnion A).card := Finset.card_le_card hsub_σ
      _ = ((Finset.univ.filter (· ≤ r)).biUnion fun q ↦
            (A q).filter fun v ↦ ∀ q' : Fin M, q' < q → v ∉ A q').card := by rw [hunion]
      _ = ∑ q ∈ Finset.univ.filter (· ≤ r), (st.firstCnt q).val := Finset.card_biUnion hdisj
  -- Therefore the `if` condition in `treeSegmentedTSPSolveCore` holds!
  unfold treeSegmentedTSPSolveCore
  dsimp only
  have hex : ∃ p : (Fin M → V) × (Fin M → V),
      ∃ st ∈ treeDPNode hT o p.1 p.2 (qCost p.1) o,
        (∀ r : Fin M, (∑ q ∈ Finset.univ.filter (· ≤ r),
          scale q * ((st.cost q).val : ℝ)) ≤ α * inst.deadlines r) ∧
        (∀ r : Fin M, inst.counts r ≤
          ∑ q ∈ Finset.univ.filter (· ≤ r), (st.firstCnt q).val) :=
    ⟨(ep, tops), st, hst_mem, hfit_α, hcnt_ge⟩
  split_ifs with h
  · rfl
  · exact absurd hex h

/-- **Lemma `segTSP` (weighted-tree `(1 + ε)`-approximate solver, `main.tex:503-506`)**:
For any finite weighted tree `TreePt T hT w hw`, origin `s`, constant segment count `M`, and
`ε > 0`, quantization with `B = ⌈2 M n / ε⌉₊ + n + 1` yields a strongly polynomial
`(1 + ε)`-approximate `SegmentedTSPSolver` (independent of edge-weight aspect ratio). -/
noncomputable def treeSegmentedTSPSolver {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} (s : TreePt T hT w hw) (M : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    SegmentedTSPSolver (TreePt T hT w hw) s M (1 + ε) where
  solve inst := by
    classical
    let n := Fintype.card V
    let B := ⌈2 * (M : ℝ) * (n : ℝ) / ε⌉₊ + n + 1
    let scale (r : Fin M) : ℝ :=
      if inst.deadlines r = 0 then 0 else ε * inst.deadlines r / (2 * (M : ℝ) * (n : ℝ))
    let qCost (ep : Fin M → V) (r : Fin M) (u : V) : ℕ :=
      if inst.deadlines r = 0 then
        if treeSegEdgeCost hT w s.val ep r u = 0 then 0 else B + 1
      else ⌈treeSegEdgeCost hT w s.val ep r u / scale r⌉₊
    exact treeSegmentedTSPSolveCore s inst B qCost scale (1 + ε)
  complete inst hfeas := by
    classical
    let n := Fintype.card V
    let B := ⌈2 * (M : ℝ) * (n : ℝ) / ε⌉₊ + n + 1
    let scale (r : Fin M) : ℝ :=
      if inst.deadlines r = 0 then 0 else ε * inst.deadlines r / (2 * (M : ℝ) * (n : ℝ))
    let qCost (ep : Fin M → V) (r : Fin M) (u : V) : ℕ :=
      if inst.deadlines r = 0 then
        if treeSegEdgeCost hT w s.val ep r u = 0 then 0 else B + 1
      else ⌈treeSegEdgeCost hT w s.val ep r u / scale r⌉₊
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨s.val⟩
    refine treeSegmentedTSPSolveCore_complete s inst B qCost scale (1 + ε)
      (fun ep A tops hcum ↦ ?_) hfeas
    have hM_pos_of : ∀ r : Fin M, (0 : ℝ) < M := fun r ↦ by
      exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
    have hseg_le : ∀ q : Fin M,
        ∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q u ≤
          inst.deadlines q := fun q ↦ by
      have h1 : ∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q u ≤
          ∑ q' ∈ Finset.univ.filter (· ≤ q),
            ∑ u ∈ (A q').erase (tops q'), treeSegEdgeCost hT w s.val ep q' u :=
        Finset.single_le_sum
          (f := fun q' ↦ ∑ u ∈ (A q').erase (tops q'), treeSegEdgeCost hT w s.val ep q' u)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
            unfold treeSegEdgeCost; exact mul_nonneg (Nat.cast_nonneg _) (hw _))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
      exact h1.trans (hcum q)
    have hcard_er : ∀ q : Fin M, ((A q).erase (tops q)).card ≤ n := fun q ↦
      Finset.card_le_univ _
    have hper_q : ∀ q : Fin M,
        (∑ u ∈ (A q).erase (tops q), qCost ep q u) ≤ B ∧
        scale q * ((∑ u ∈ (A q).erase (tops q), qCost ep q u : ℕ) : ℝ) ≤
          (∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q u) +
            (ε / (2 * (M : ℝ))) * inst.deadlines q := by
      intro q
      have hM_pos := hM_pos_of q
      by_cases hdl0 : inst.deadlines q = 0
      · have hzero : ∀ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q u = 0 := by
          intro u hu
          have hnn : ∀ x ∈ (A q).erase (tops q),
              0 ≤ treeSegEdgeCost hT w s.val ep q x := fun _ _ ↦ by
            unfold treeSegEdgeCost; exact mul_nonneg (Nat.cast_nonneg _) (hw _)
          have hsum0 : ∑ x ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q x = 0 :=
            le_antisymm (hdl0 ▸ hseg_le q) (Finset.sum_nonneg hnn)
          exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 u hu
        have hq0 : ∑ u ∈ (A q).erase (tops q), qCost ep q u = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by simp [qCost, hdl0, hzero u hu]
        rw [hq0]
        simp only [scale, hdl0, ↓reduceIte, zero_le, CharP.cast_eq_zero, mul_zero,
          add_zero, true_and]
        exact Finset.sum_nonneg fun _ _ ↦ by
          unfold treeSegEdgeCost; exact mul_nonneg (Nat.cast_nonneg _) (hw _)
      · have hdl_pos : 0 < inst.deadlines q :=
          lt_of_le_of_ne (inst.deadlines_nonneg q) (Ne.symm hdl0)
        have hsc_pos : 0 < scale q := by
          dsimp only [scale]; simp only [hdl0, ↓reduceIte]; positivity
        have hsum_real : ((∑ u ∈ (A q).erase (tops q), qCost ep q u : ℕ) : ℝ) ≤
            (∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q u) / scale q +
              (((A q).erase (tops q)).card : ℝ) := by
          rw [Nat.cast_sum, Finset.sum_div]
          have hterm : ∀ u ∈ (A q).erase (tops q),
              (qCost ep q u : ℝ) ≤ treeSegEdgeCost hT w s.val ep q u / scale q + 1 := fun u _ ↦ by
            dsimp only [qCost]; simp only [hdl0, ↓reduceIte]
            have hnn : 0 ≤ treeSegEdgeCost hT w s.val ep q u / scale q := by
              unfold treeSegEdgeCost
              exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) hsc_pos.le
            exact (Nat.ceil_lt_add_one hnn).le
          calc _ ≤ ∑ u ∈ (A q).erase (tops q),
                  (treeSegEdgeCost hT w s.val ep q u / scale q + 1) :=
                Finset.sum_le_sum hterm
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        constructor
        · have hdiv_le : (∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q u) / scale q ≤
              2 * (M : ℝ) * (n : ℝ) / ε := by
            have h1 := div_le_div_of_nonneg_right (hseg_le q) hsc_pos.le
            have h2 : inst.deadlines q / scale q = 2 * (M : ℝ) * (n : ℝ) / ε := by
              dsimp only [scale]; simp only [hdl0, ↓reduceIte]; field_simp
            linarith
          have hc_le : (((A q).erase (tops q)).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_er q
          have hB_real : ((∑ u ∈ (A q).erase (tops q), qCost ep q u : ℕ) : ℝ) ≤ (B : ℝ) := by
            have hceil := Nat.le_ceil (2 * (M : ℝ) * (n : ℝ) / ε)
            dsimp only [B]; rw [Nat.cast_sum] at hsum_real; push_cast; linarith
          exact_mod_cast hB_real
        · have hmul := mul_le_mul_of_nonneg_left hsum_real hsc_pos.le
          have hsc_mul : scale q * (((A q).erase (tops q)).card : ℝ) ≤
              (ε / (2 * (M : ℝ))) * inst.deadlines q := by
            have hc_le : (((A q).erase (tops q)).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard_er q
            have h1 := mul_le_mul_of_nonneg_left hc_le hsc_pos.le
            have h2 : scale q * (n : ℝ) = (ε / (2 * (M : ℝ))) * inst.deadlines q := by
              dsimp only [scale]; simp only [hdl0, ↓reduceIte]; field_simp
            linarith
          have heq1 : scale q *
              ((∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q u) / scale q +
                (((A q).erase (tops q)).card : ℝ)) =
              (∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q u) +
                scale q * (((A q).erase (tops q)).card : ℝ) := by
            field_simp
          linarith
    refine ⟨fun r ↦ (hper_q r).1, fun r ↦ ?_⟩
    have hM_pos := hM_pos_of r
    calc ∑ q ∈ Finset.univ.filter (· ≤ r),
            scale q * ((∑ u ∈ (A q).erase (tops q), qCost ep q u : ℕ) : ℝ)
        ≤ ∑ q ∈ Finset.univ.filter (· ≤ r),
            ((∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q u) +
              (ε / (2 * (M : ℝ))) * inst.deadlines q) :=
          Finset.sum_le_sum fun q _ ↦ (hper_q q).2
      _ = (∑ q ∈ Finset.univ.filter (· ≤ r),
            ∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT w s.val ep q u) +
          ∑ q ∈ Finset.univ.filter (· ≤ r), (ε / (2 * (M : ℝ))) * inst.deadlines q :=
          Finset.sum_add_distrib
      _ ≤ inst.deadlines r +
          ∑ _q ∈ Finset.univ.filter (· ≤ r), (ε / (2 * (M : ℝ))) * inst.deadlines r := by
          refine add_le_add (hcum r) (Finset.sum_le_sum fun q hq ↦
            mul_le_mul_of_nonneg_left (inst.deadlines_mono (Finset.mem_filter.mp hq).2)
              (by positivity))
      _ ≤ inst.deadlines r + (M : ℝ) * ((ε / (2 * (M : ℝ))) * inst.deadlines r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((Finset.univ.filter (· ≤ r)).card : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast (Finset.card_le_univ _).trans (by simp)
          have hnn : 0 ≤ (ε / (2 * (M : ℝ))) * inst.deadlines r :=
            mul_nonneg (by positivity) (inst.deadlines_nonneg r)
          linarith [mul_le_mul_of_nonneg_right hc hnn]
      _ = (1 + ε / 2) * inst.deadlines r := by field_simp
      _ ≤ (1 + ε) * inst.deadlines r := by nlinarith [inst.deadlines_nonneg r]
  sound inst σ hsol := by
    classical
    let n := Fintype.card V
    let B := ⌈2 * (M : ℝ) * (n : ℝ) / ε⌉₊ + n + 1
    let scale (r : Fin M) : ℝ :=
      if inst.deadlines r = 0 then 0 else ε * inst.deadlines r / (2 * (M : ℝ) * (n : ℝ))
    let qCost (ep : Fin M → V) (r : Fin M) (u : V) : ℕ :=
      if inst.deadlines r = 0 then
        if treeSegEdgeCost hT w s.val ep r u = 0 then 0 else B + 1
      else ⌈treeSegEdgeCost hT w s.val ep r u / scale r⌉₊
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨s.val⟩
    refine treeSegmentedTSPSolveCore_sound s inst B qCost scale (1 + ε) (fun r ↦ ?_)
      (fun ep r u _ hqB ↦ ?_) hsol
    · dsimp only [scale]; split_ifs with h0
      · exact le_rfl
      · have hpos : 0 < inst.deadlines r := lt_of_le_of_ne (inst.deadlines_nonneg r) (Ne.symm h0)
        have hM : (0 : ℝ) < M := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
        positivity
    · dsimp only [scale, qCost] at hqB ⊢
      split_ifs at hqB ⊢ with h0 hc0
      · rw [hc0]; simp
      · omega
      · have hpos : 0 < inst.deadlines r := lt_of_le_of_ne (inst.deadlines_nonneg r) (Ne.symm h0)
        have hM : (0 : ℝ) < M := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
        have hsc : 0 < ε * inst.deadlines r / (2 * (M : ℝ) * (n : ℝ)) := by positivity
        have hceil := Nat.le_ceil (treeSegEdgeCost hT w s.val ep r u /
          (ε * inst.deadlines r / (2 * (M : ℝ) * (n : ℝ))))
        rw [div_le_iff₀ hsc] at hceil
        linarith

/-- **Exact (`1`-approximate) pseudo-polynomial solver on integer-weighted trees**
(`main.tex:503-506` exact variant when edge weights are nonnegative integers `wInt : Sym2 V → ℕ`
with `∀ r, inst.deadlines r ≤ Tmax`). -/
noncomputable def treeSegmentedTSPSolver_exact {T : SimpleGraph V} {hT : T.IsTree}
    (wInt : Sym2 V → ℕ) (s : TreePt T hT (fun e ↦ (wInt e : ℝ)) (fun _ ↦ Nat.cast_nonneg _))
    (M Tmax : ℕ) (hbound : ∀ e, wInt e ≤ Tmax) :
    SegmentedTSPSolver (TreePt T hT (fun e ↦ (wInt e : ℝ)) (fun _ ↦ Nat.cast_nonneg _)) s M 1 where
  solve inst := by
    classical
    let B := 2 * Fintype.card V * Tmax
    let qCost (ep : Fin M → V) (r : Fin M) (u : V) : ℕ :=
      treeSegEdgeMult hT s.val (segPrevVertex s.val ep r) (ep r) u *
        wInt (treeParentEdge hT s.val u)
    exact treeSegmentedTSPSolveCore s inst B qCost (fun _ ↦ 1) 1
  complete inst hfeas := by
    classical
    let B := 2 * Fintype.card V * Tmax
    let qCost (ep : Fin M → V) (r : Fin M) (u : V) : ℕ :=
      treeSegEdgeMult hT s.val (segPrevVertex s.val ep r) (ep r) u *
        wInt (treeParentEdge hT s.val u)
    refine treeSegmentedTSPSolveCore_complete s inst B qCost (fun _ ↦ 1) 1
      (fun ep A tops hcum ↦ ?_) hfeas
    have heq_cost : ∀ q, ((∑ u ∈ (A q).erase (tops q), qCost ep q u : ℕ) : ℝ) =
        ∑ u ∈ (A q).erase (tops q), treeSegEdgeCost hT (fun e ↦ (wInt e : ℝ)) s.val ep q u := by
      intro q; rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by simp [qCost, treeSegEdgeCost]
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
    · calc ∑ u ∈ (A r).erase (tops r), qCost ep r u
          ≤ ∑ _u ∈ (A r).erase (tops r), 2 * Tmax := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            dsimp only [qCost]
            exact Nat.mul_le_mul (treeSegEdgeMult_le_two hT s.val _ _ u) (hbound _)
        _ = ((A r).erase (tops r)).card * (2 * Tmax) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Fintype.card V * (2 * Tmax) := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
        _ = B := by dsimp [B]; ring
    · simp only [one_mul, heq_cost]
      exact hcum r
  sound inst σ hsol := by
    classical
    let B := 2 * Fintype.card V * Tmax
    let qCost (ep : Fin M → V) (r : Fin M) (u : V) : ℕ :=
      treeSegEdgeMult hT s.val (segPrevVertex s.val ep r) (ep r) u *
        wInt (treeParentEdge hT s.val u)
    exact treeSegmentedTSPSolveCore_sound s inst B qCost (fun _ ↦ 1) 1 (fun _ ↦ zero_le_one)
      (fun ep r u _ _ ↦ by simp [qCost, treeSegEdgeCost]) hsol

omit [DecidableEq V] in
/-- **Corollary `thm:PTAS` on Weighted Trees (`main.tex:407-410, 501-510`)**:
For every finite weighted tree `(T, w)` (`∀ e, 0 ≤ w e`), origin `s`, every `1 ≤ p ≤ ∞`, and
every `ε > 0`, there is a constructively built route `σ` on `TreePt T hT w hw` achieving
`lpCost p σ ≤ (1 + ε) * optLp p s`. -/
theorem corollary_PTAS_weightedTrees {T : SimpleGraph V} {hT : T.IsTree}
    {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e} (s : TreePt T hT w hw)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : Route (TreePt T hT w hw) s, lpCost p σ ≤ (1 + ε) * optLp p s := by
  classical
  let ε' := reductionEps ε
  have hε' : 0 < ε' := reductionEps_pos hε
  let solver := treeSegmentedTSPSolver s (reductionNumSegments p ε') hε'
  obtain ⟨σ, hσ⟩ := theorem_reduction_approx hε' (by linarith : 0 < 1 + ε') solver
  refine ⟨σ, hσ.trans ?_⟩
  have hsq : (1 + ε') * (1 + ε') ≤ 1 + ε := by
    rw [← sq]; exact one_add_reductionEps_sq_le hε
  exact mul_le_mul_of_nonneg_right hsq (optLp_nonneg p s)

end TreePTASSolver

end Papers.arxiv_2107_10454

end

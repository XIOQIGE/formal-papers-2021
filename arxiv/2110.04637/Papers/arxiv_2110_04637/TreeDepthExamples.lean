module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritajit Majumdar, Debasmita Bhoumik, Dhiraj
   Madan, Dhinakaran Vinayagamurthy, Shesha Raghunathan, Susmita Sur-Kolay, "Depth Optimized
   Ansatz Circuit in QAOA for Max-Cut", arXiv:2110.04637, https://arxiv.org/abs/2110.04637.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2110_04637.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cycle Graph Analysis, Height-vs.-Depth Separations, and Section 3.1 Conjecture

This module formalizes the structural graph examples, comparisons, and complexity conjecture from
Sections 2.2 and 3 of *Depth Optimized Ansatz Circuit in QAOA for Max-Cut* (`arXiv:2110.04637`):

- **2-Regular Cycle Analysis (`main.tex:187-204`, Fig. 3)**:
  - Traditional QAOA step count equals the chromatic index of `cycleGraph n`: exactly `2` for
    even `n = 2m ≥ 4` (`chromaticIndex_cycleGraph_even`, including `n = 6` in Fig. 3(a)) and `3`
    for odd `n = 2m + 1 ≥ 3` (`chromaticIndex_cycleGraph_odd`).
  - A DFS / Hamiltonian-path spanning tree of `cycleGraph n` has height `n - 1` and requires
    exactly `n - 1` tree steps (plus `1` back-edge step, giving `6` steps for `n = 6` in
    Fig. 3(b)).
  - Every rooted spanning tree `T` of `cycleGraph n` (`n ≥ 3`) satisfies `n - 1 ≤ 2 * treeHeight`,
    confirming linear `Ω(n)` depth (`two_mul_treeHeight_ge_of_cycleGraph`).
- **Height vs. Depth Separations (`main.tex:213-268`, Figs. 4 and 6)**:
  - `treePath4` (height `3`, depth `3`), `treeForkAt1` (height `2`, depth `3`, with branching
    factors `1, 2, 0, 0` matching `main.tex:268`), and `treeForkAt0` (height `2`, depth `2`),
    establishing both different-height/same-depth (`diff_height_same_depth`) and
    same-height/different-depth (`same_height_diff_depth`) witnesses.
- **Problem 1 Unordered vs. Ordered Schedule Separation (`main.tex:289-296`)**:
  - `treeSymmetric5` on `Fin 5` admits a 2-color `AncestorEdgeColoring` yet requires at least `3`
    steps in any `TreeStepSchedule` (`exists_ancestorColorable_two_not_stepSchedule_two`).
- **NP-Completeness Conjecture (`main.tex:279-300`)**:
  - Decision language `Problem1Decision` with binary encoding `encProblem1` and the explicit `Prop`
    definition `Problem1NPCompleteConjecture` built on `Cslib.Complexity.NPComplete` (zero axioms).
-/

public section

namespace Papers.arxiv_2110_04637

open SimpleGraph

/-! ### Generic Parent-Pointer Rooted Tree Constructor -/

section ParentTree

/-- Undirected simple graph induced by a strictly decreasing parent map
`p : Fin (n + 1) → Fin (n + 1)` rooted at `0`. -/
def treeOfParent {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩
    · have hlt := hp u hu; rw [heq] at hlt; exact lt_irrefl u hlt
    · have hlt := hp u hu; rw [heq] at hlt; exact lt_irrefl u hlt⟩

/-- Adjacency characterization for `treeOfParent`. -/
theorem treeOfParent_adj {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) (u v : Fin (n + 1)) :
    (treeOfParent p hp).Adj u v ↔ (u ≠ 0 ∧ p u = v) ∨ (v ≠ 0 ∧ p v = u) := by
  unfold treeOfParent
  exact Iff.rfl

instance instDecidableRelTreeOfParent {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) :
    DecidableRel (treeOfParent p hp).Adj :=
  fun u v ↦ decidable_of_iff' _ (treeOfParent_adj p hp u v)

private theorem treeOfParent_reachable_zero {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) (v : Fin (n + 1)) :
    (treeOfParent p hp).Reachable v 0 := by
  suffices h : ∀ k : ℕ, ∀ v : Fin (n + 1), v.1 = k → (treeOfParent p hp).Reachable v 0 from
    h v.1 v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hv
    by_cases hv0 : v = 0
    · rw [hv0]
    · have hlt : (p v).1 < k := hv ▸ hp v hv0
      have hadj : (treeOfParent p hp).Adj v (p v) :=
        (treeOfParent_adj p hp v (p v)).mpr (Or.inl ⟨hv0, rfl⟩)
      exact hadj.reachable.trans (ih (p v).1 hlt (p v) rfl)

private theorem treeOfParent_connected {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) :
    (treeOfParent p hp).Connected :=
  Connected.mk fun u v ↦
    (treeOfParent_reachable_zero p hp u).trans (treeOfParent_reachable_zero p hp v).symm

/-- Every strictly decreasing parent map `p` on `Fin (n + 1)` defines a tree rooted at `0`. -/
theorem isTree_treeOfParent {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) :
    (treeOfParent p hp).IsTree := by
  classical
  have hconn := treeOfParent_connected p hp
  refine ⟨hconn, ?_⟩
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image c.support.toFinset (fun x : Fin (n + 1) ↦ x.1) hne
  have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
  let c' := c.rotate m hm_supp
  have hc' : c'.IsCycle := hc.rotate hm_supp
  have hlen : 3 ≤ c'.length := hc'.three_le_length
  have hsupp_eq : ∀ x ∈ c'.support, x ∈ c.support := fun x hx ↦
    (Walk.mem_support_rotate_iff c m hm_supp).mp hx
  have hmax_c' : ∀ x ∈ c'.support, x.1 ≤ m.1 := fun x hx ↦
    hm_max x (List.mem_toFinset.mpr (hsupp_eq x hx))
  have hlen_zero : ∀ {w : (treeOfParent p hp).Walk m m}, w.Nil → w.length = 0 := fun h ↦ by
    cases h; rfl
  have hnot_nil : ¬ c'.Nil := fun h ↦ by have := hlen_zero h; omega
  have hadj1 : (treeOfParent p hp).Adj m c'.snd := c'.adj_snd hnot_nil
  have hadj2 : (treeOfParent p hp).Adj c'.penultimate m := c'.adj_penultimate hnot_nil
  have hsnd_mem : c'.snd ∈ c'.support := c'.getVert_mem_support 1
  have hpen_mem : c'.penultimate ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
  have hsnd_le : c'.snd.1 ≤ m.1 := hmax_c' c'.snd hsnd_mem
  have hpen_le : c'.penultimate.1 ≤ m.1 := hmax_c' c'.penultimate hpen_mem
  have hsnd_eq : c'.snd = p m := by
    rcases (treeOfParent_adj p hp _ _).mp hadj1 with ⟨_, h⟩ | ⟨hs, hps⟩
    · exact h.symm
    · have hlt : (p c'.snd).1 < c'.snd.1 := Fin.lt_def.mp (hp c'.snd hs)
      rw [hps] at hlt
      omega
  have hpen_eq : c'.penultimate = p m := by
    rcases (treeOfParent_adj p hp _ _).mp hadj2 with ⟨hpen0, hpp⟩ | ⟨_, h⟩
    · have hlt : (p c'.penultimate).1 < c'.penultimate.1 := Fin.lt_def.mp (hp c'.penultimate hpen0)
      rw [hpp] at hlt
      omega
    · exact h.symm
  have hne_sp : c'.snd ≠ c'.penultimate := by
    have hnodup := hc'.support_nodup
    have htail_len : c'.support.tail.length = c'.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have hget1 : c'.support.tail[0]'(by omega) = c'.snd := by
      have hgv := Walk.getVert_eq_support_getElem c' (by omega : 1 ≤ c'.length)
      change c'.support.tail[0]'(by omega) = c'.getVert 1
      rw [hgv, List.getElem_tail]
    have hget2 : c'.support.tail[c'.length - 2]'(by omega) = c'.penultimate := by
      have hgv := Walk.getVert_eq_support_getElem c' (by omega : c'.length - 1 ≤ c'.length)
      change c'.support.tail[c'.length - 2]'(by omega) = c'.getVert (c'.length - 1)
      rw [hgv, List.getElem_tail]
      congr 1; omega
    rw [← hget1, ← hget2]
    intro heq
    have hidx_eq := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega
  exact hne_sp (hsnd_eq.trans hpen_eq.symm)

/-- In `treeOfParent p hp`, the parent of every non-root vertex `v ≠ 0` is `p v`. -/
theorem treeParent_treeOfParent {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) {v : Fin (n + 1)} (hv : v ≠ 0) :
    (isTree_treeOfParent p hp).treeParent 0 v = p v := by
  let hT := isTree_treeOfParent p hp
  suffices hpath : ∀ w : Fin (n + 1),
      ∀ q : (treeOfParent p hp).Walk w 0, q.IsPath → w ≠ 0 → q.snd = p w by
    have hrev := hpath v (hT.uniquePath v 0) (hT.uniquePath_isPath v 0) hv
    have hchild : hT.IsChild 0 (p v) v := by
      refine ⟨(treeOfParent_adj p hp (p v) v).mpr (Or.inr ⟨hv, rfl⟩), ?_⟩
      rw [IsTree.isAncestor_def, ← hT.uniquePath_reverse v 0, Walk.support_reverse,
        List.mem_reverse, ← hrev]
      exact (hT.uniquePath v 0).getVert_mem_support 1
    exact hT.isAncestor_treeParent_of_isChild hchild
  intro w q hq hw0
  cases q with
  | nil => exact absurd rfl hw0
  | @cons _ u _ hadj tail =>
    simp only [Walk.snd_cons]
    rcases (treeOfParent_adj p hp _ _).mp hadj with ⟨_, hpw⟩ | ⟨hu0, hpu⟩
    · exact hpw.symm
    · exfalso
      have htail_path : tail.IsPath := ((Walk.cons_isPath_iff _ _).mp hq).1
      have hw_not : w ∉ tail.support := ((Walk.cons_isPath_iff _ _).mp hq).2
      have hne : tail.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr tail.start_mem_support⟩
      obtain ⟨m, hm_mem, hm_max⟩ :=
        Finset.exists_max_image tail.support.toFinset (fun x : Fin (n + 1) ↦ x.1) hne
      have hm_supp : m ∈ tail.support := List.mem_toFinset.mp hm_mem
      have hm_ge_u : u.1 ≤ m.1 := hm_max u (List.mem_toFinset.mpr tail.start_mem_support)
      have hwu : w.1 < u.1 := hpu ▸ Fin.lt_def.mp (hp u hu0)
      have hm0 : m ≠ 0 := by
        intro h0
        rw [h0] at hm_ge_u
        change u.1 ≤ 0 at hm_ge_u
        omega
      let t₂ := tail.dropUntil m hm_supp
      have ht₂_not_nil : ¬ t₂.Nil := Walk.not_nil_of_ne hm0
      have hadj_after : (treeOfParent p hp).Adj m t₂.snd := t₂.adj_snd ht₂_not_nil
      have hsnd_le : t₂.snd.1 ≤ m.1 :=
        hm_max t₂.snd (List.mem_toFinset.mpr (Walk.support_dropUntil_subset_support tail hm_supp
          (t₂.getVert_mem_support 1)))
      have hafter_eq : t₂.snd = p m := by
        rcases (treeOfParent_adj p hp _ _).mp hadj_after with ⟨_, h⟩ | ⟨hs0, hps⟩
        · exact h.symm
        · have hlt : (p t₂.snd).1 < t₂.snd.1 := Fin.lt_def.mp (hp t₂.snd hs0)
          rw [hps] at hlt
          omega
      by_cases hmu : m = u
      · have hw_in : w ∈ tail.support := by
          have hmem : t₂.snd ∈ tail.support :=
            Walk.support_dropUntil_subset_support tail hm_supp (t₂.getVert_mem_support 1)
          rwa [hafter_eq, hmu, hpu] at hmem
        exact hw_not hw_in
      · let t₁ := tail.takeUntil m hm_supp
        have ht₁_not_nil : ¬ t₁.Nil := Walk.not_nil_of_ne (Ne.symm hmu)
        have hadj_before : (treeOfParent p hp).Adj t₁.penultimate m :=
          t₁.adj_penultimate ht₁_not_nil
        have hpen_mem : t₁.penultimate ∈ tail.support :=
          Walk.support_takeUntil_subset_support tail hm_supp
            (t₁.getVert_mem_support (t₁.length - 1))
        have hpen_le : t₁.penultimate.1 ≤ m.1 :=
          hm_max t₁.penultimate (List.mem_toFinset.mpr hpen_mem)
        have hbefore_eq : t₁.penultimate = p m := by
          rcases (treeOfParent_adj p hp _ _).mp hadj_before with ⟨hp0, hpp⟩ | ⟨_, h⟩
          · have hlt : (p t₁.penultimate).1 < t₁.penultimate.1 :=
              Fin.lt_def.mp (hp t₁.penultimate hp0)
            rw [hpp] at hlt
            omega
          · exact h.symm
        have hspec := Walk.take_spec tail hm_supp
        have hnodup : tail.support.Nodup := htail_path.support_nodup
        rw [← hspec, Walk.support_append] at hnodup
        have h1 : t₁.penultimate ∈ t₁.support := t₁.getVert_mem_support (t₁.length - 1)
        have h2 : t₂.snd ∈ t₂.support.tail := by
          have hlen2 : 1 ≤ t₂.length := Nat.pos_of_ne_zero (by
            intro h0; exact ht₂_not_nil (Walk.length_eq_zero_iff.mp h0))
          have hgv := Walk.getVert_eq_support_getElem t₂ hlen2
          change t₂.getVert 1 ∈ t₂.support.tail
          refine List.mem_iff_getElem.mpr ⟨0, ?_, ?_⟩
          · rw [List.length_tail, Walk.length_support]; omega
          · rw [List.getElem_tail, ← hgv]
        rw [hbefore_eq, ← hafter_eq] at h1
        exact (List.nodup_append.mp hnodup).2.2 _ h1 _ h2 rfl

/-- In `treeOfParent p hp`, `v` is a child of `u` iff `v ≠ 0 ∧ p v = u`. -/
theorem isChild_treeOfParent_iff {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) {u v : Fin (n + 1)} :
    (isTree_treeOfParent p hp).IsChild 0 u v ↔ v ≠ 0 ∧ p v = u := by
  constructor
  · intro h
    refine ⟨h.ne_root, ?_⟩
    rw [← treeParent_treeOfParent p hp h.ne_root]
    exact (isTree_treeOfParent p hp).isAncestor_treeParent_of_isChild h
  · rintro ⟨hv, rfl⟩
    rw [← treeParent_treeOfParent p hp hv]
    exact (isTree_treeOfParent p hp).isChild_treeParent hv

/-- In `treeOfParent p hp`, the branching factor of `u` equals the number of non-root vertices `v`
with `p v = u`. -/
theorem branchingFactor_treeOfParent {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) (u : Fin (n + 1)) :
    branchingFactor (isTree_treeOfParent p hp) 0 u =
      (Finset.univ.filter fun v : Fin (n + 1) ↦ v ≠ 0 ∧ p v = u).card := by
  rw [branchingFactor_eq_card_childrenFinset]
  congr 1
  ext v
  simp only [IsTree.mem_childrenFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact isChild_treeOfParent_iff p hp

end ParentTree

/-! ### 2-Regular Cycle Graph Analysis (`main.tex:187-204`, Fig. 3) -/

section CycleGraph

/-- Canonical equivalence indexing the edges of `cycleGraph (k + 3)` by their starting vertex `a`
for the edge `s(a, a + 1)`. -/
noncomputable def cycleEdgeEquiv (k : ℕ) : Fin (k + 3) ≃ (cycleGraph (k + 3)).edgeSet := by
  refine Equiv.ofBijective (fun a ↦ ⟨s(a, a + 1), ?_⟩) ⟨?_, ?_⟩
  · rw [mem_edgeSet, cycleGraph_adj]
    right
    simp
  · intro a b h
    have hsym : s(a, a + 1) = s(b, b + 1) := congrArg Subtype.val h
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨hab, _⟩ | ⟨h1, h2⟩
    · exact hab
    · exfalso
      have h11 : (1 : Fin (k + 3)) + 1 = 0 := by
        have hsum : b + (1 + 1) = b + 0 := by
          rw [← add_assoc, ← h1, h2, add_zero]
        exact add_left_cancel hsum
      have hval : ((1 : Fin (k + 3)) + 1).1 = 0 := congrArg Fin.val h11
      have h1val : ((1 : Fin (k + 3)) : ℕ) = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega : 1 + 1 < k + 3)] at hval
      omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet, cycleGraph_adj] at he
      rcases he with huv | hvu
      · refine ⟨v, Subtype.ext ?_⟩
        have hu : u = v + 1 := (sub_eq_iff_eq_add.mp huv).trans (add_comm 1 v)
        change s(v, v + 1) = s(u, v)
        rw [hu, Sym2.eq_swap]
      · refine ⟨u, Subtype.ext ?_⟩
        have hv : v = u + 1 := (sub_eq_iff_eq_add.mp hvu).trans (add_comm 1 u)
        change s(u, u + 1) = s(u, v)
        rw [hv]

private theorem cycleEdgeEquiv_incident {k : ℕ} {a b : Fin (k + 3)} (hab : a ≠ b) {x : Fin (k + 3)}
    (ha : x ∈ ((cycleEdgeEquiv k a : (cycleGraph (k + 3)).edgeSet) : Sym2 (Fin (k + 3))))
    (hb : x ∈ ((cycleEdgeEquiv k b : (cycleGraph (k + 3)).edgeSet) : Sym2 (Fin (k + 3)))) :
    a = b + 1 ∨ b = a + 1 := by
  change x ∈ s(a, a + 1) at ha
  change x ∈ s(b, b + 1) at hb
  rw [Sym2.mem_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h | h
  · exact absurd h hab
  · exact Or.inl h
  · exact Or.inr h.symm
  · exact absurd (add_right_cancel h) hab

/-- For every even cycle `C_{2m}` (`m ≥ 2`), the traditional QAOA ansatz requires exactly `2`
steps (`chromaticIndex = 2`, `main.tex:187`, Fig. 3(a)). -/
theorem chromaticIndex_cycleGraph_even (m : ℕ) (hm : 2 ≤ m) :
    (cycleGraph (2 * m)).chromaticIndex = 2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * m = k + 3 := ⟨2 * m - 3, by omega⟩
  have heven : Even (k + 3) := ⟨m, by omega⟩
  have hle : (cycleGraph (k + 3)).chromaticIndex ≤ (2 : ℕ) := by
    rw [chromaticIndex_le_iff_edgeColorable, edgeColorable_iff_edgeColorableWith]
    let colFun : (cycleGraph (k + 3)).edgeSet → Fin 2 := fun e ↦
      ⟨((cycleEdgeEquiv k).symm e).1 % 2, Nat.mod_lt _ (by omega)⟩
    refine ⟨EdgeColoring.mk colFun ?_⟩
    intro e₁ e₂ x hne hx₁ hx₂
    set a := (cycleEdgeEquiv k).symm e₁
    set b := (cycleEdgeEquiv k).symm e₂
    have hab : a ≠ b := fun h ↦ hne ((cycleEdgeEquiv k).symm.injective h)
    have hxa : x ∈ ((cycleEdgeEquiv k a : (cycleGraph (k + 3)).edgeSet) : Sym2 _) := by
      simpa [a] using hx₁
    have hxb : x ∈ ((cycleEdgeEquiv k b : (cycleGraph (k + 3)).edgeSet) : Sym2 _) := by
      simpa [b] using hx₂
    have hadj := cycleEdgeEquiv_incident hab hxa hxb
    intro hcol
    have hmod : a.1 % 2 = b.1 % 2 := congrArg Fin.val hcol
    rcases hadj with h | h
    · rw [h] at hmod
      have hval : (b + 1).1 = (b.1 + 1) % (k + 3) := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
      rw [hval] at hmod
      rcases heven with ⟨r, hr⟩
      by_cases hwrap : b.1 + 1 < k + 3
      · rw [Nat.mod_eq_of_lt hwrap] at hmod; omega
      · have hbeq : b.1 + 1 = k + 3 := by omega
        rw [hbeq, Nat.mod_self] at hmod
        omega
    · rw [h] at hmod
      have hval : (a + 1).1 = (a.1 + 1) % (k + 3) := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
      rw [hval] at hmod
      rcases heven with ⟨r, hr⟩
      by_cases hwrap : a.1 + 1 < k + 3
      · rw [Nat.mod_eq_of_lt hwrap] at hmod; omega
      · have haeq : a.1 + 1 = k + 3 := by omega
        rw [haeq, Nat.mod_self] at hmod
        omega
  have hge : ¬ (cycleGraph (k + 3)).EdgeColorable 1 := by
    rintro ⟨c⟩
    have hne_ab : (0 : Fin (k + 3)) ≠ ⟨k + 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hne : cycleEdgeEquiv k 0 ≠ cycleEdgeEquiv k ⟨k + 2, by omega⟩ :=
      fun h ↦ hne_ab ((cycleEdgeEquiv k).injective h)
    have hx1 : (0 : Fin (k + 3)) ∈
        ((cycleEdgeEquiv k 0 : (cycleGraph (k + 3)).edgeSet) : Sym2 _) :=
      Sym2.mem_mk_left _ _
    have hx2 : (0 : Fin (k + 3)) ∈
        ((cycleEdgeEquiv k ⟨k + 2, by omega⟩ : (cycleGraph (k + 3)).edgeSet) : Sym2 _) := by
      have hwrap : (⟨k + 2, by omega⟩ : Fin (k + 3)) + 1 = 0 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
      change (0 : Fin (k + 3)) ∈ s(_, _)
      rw [hwrap]
      exact Sym2.mem_mk_right _ _
    have hcol_ne := EdgeColoring.ne_of_mem c hne hx1 hx2
    exact hcol_ne (Subsingleton.elim _ _)
  have hge2 : ((2 : ℕ) : ℕ∞) ≤ (cycleGraph (k + 3)).chromaticIndex := by
    by_contra hlt
    have hle1 : (cycleGraph (k + 3)).chromaticIndex ≤ (1 : ℕ) := by
      have : (cycleGraph (k + 3)).chromaticIndex < ((2 : ℕ) : ℕ∞) := not_le.mp hlt
      exact Order.le_of_lt_add_one this
    exact hge ((chromaticIndex_le_iff_edgeColorable _).mp hle1)
  rw [hk]
  exact le_antisymm hle hge2

/-- For every odd cycle `C_{2m+1}` (`m ≥ 1`), the traditional QAOA ansatz requires exactly `3`
steps (`chromaticIndex = 3`, `main.tex:187`). -/
theorem chromaticIndex_cycleGraph_odd (m : ℕ) (hm : 1 ≤ m) :
    (cycleGraph (2 * m + 1)).chromaticIndex = 3 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * m + 1 = k + 3 := ⟨2 * m - 2, by omega⟩
  have hle : (cycleGraph (k + 3)).chromaticIndex ≤ (3 : ℕ) := by
    rw [chromaticIndex_le_iff_edgeColorable, edgeColorable_iff_edgeColorableWith]
    let colFun : (cycleGraph (k + 3)).edgeSet → Fin 3 := fun e ↦
      let a := (cycleEdgeEquiv k).symm e
      if a.1 = k + 2 then 2 else ⟨a.1 % 2, by omega⟩
    refine ⟨EdgeColoring.mk colFun ?_⟩
    intro e₁ e₂ x hne hx₁ hx₂
    set a := (cycleEdgeEquiv k).symm e₁
    set b := (cycleEdgeEquiv k).symm e₂
    have hab : a ≠ b := fun h ↦ hne ((cycleEdgeEquiv k).symm.injective h)
    have hxa : x ∈ ((cycleEdgeEquiv k a : (cycleGraph (k + 3)).edgeSet) : Sym2 _) := by
      simpa [a] using hx₁
    have hxb : x ∈ ((cycleEdgeEquiv k b : (cycleGraph (k + 3)).edgeSet) : Sym2 _) := by
      simpa [b] using hx₂
    have hadj := cycleEdgeEquiv_incident hab hxa hxb
    intro hcol
    have hval_eq : (if a.1 = k + 2 then 2 else a.1 % 2) =
        (if b.1 = k + 2 then 2 else b.1 % 2) := by
      have h := congrArg Fin.val hcol
      simp only [colFun] at h
      change (if a.1 = k + 2 then (2 : Fin 3) else ⟨a.1 % 2, by omega⟩).1 =
        (if b.1 = k + 2 then (2 : Fin 3) else ⟨b.1 % 2, by omega⟩).1 at h
      split_ifs at h ⊢ <;> exact h
    rcases hadj with h | h
    · rw [h] at hval_eq
      have hval : (b + 1).1 = (b.1 + 1) % (k + 3) := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
      by_cases hb : b.1 = k + 2
      · have h0 : (b + 1).1 = 0 := by rw [hval, hb]; simp
        simp [hb, h0] at hval_eq
      · have hlt : b.1 + 1 < k + 3 := by omega
        have hstep : (b + 1).1 = b.1 + 1 := by rw [hval, Nat.mod_eq_of_lt hlt]
        by_cases hb1 : b.1 + 1 = k + 2
        · rw [hstep, ite_eq_left hb1, ite_eq_right hb] at hval_eq; omega
        · rw [hstep, ite_eq_right hb1, ite_eq_right hb] at hval_eq; omega
    · rw [h] at hval_eq
      have hval : (a + 1).1 = (a.1 + 1) % (k + 3) := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
      by_cases ha : a.1 = k + 2
      · have h0 : (a + 1).1 = 0 := by rw [hval, ha]; simp
        simp [ha, h0] at hval_eq
      · have hlt : a.1 + 1 < k + 3 := by omega
        have hstep : (a + 1).1 = a.1 + 1 := by rw [hval, Nat.mod_eq_of_lt hlt]
        by_cases ha1 : a.1 + 1 = k + 2
        · rw [hstep, ite_eq_left ha1, ite_eq_right ha] at hval_eq; omega
        · rw [hstep, ite_eq_right ha1, ite_eq_right ha] at hval_eq; omega
  have hnot2 : ¬ (cycleGraph (k + 3)).EdgeColorable 2 := by
    rintro ⟨c⟩
    let g : Fin (k + 3) → Fin 2 := fun a ↦ c (cycleEdgeEquiv k a)
    have hstep : ∀ (i : ℕ) (hi : i + 1 < k + 3),
        g ⟨i + 1, hi⟩ ≠ g ⟨i, by omega⟩ := by
      intro i hi
      have hne_v : (⟨i + 1, hi⟩ : Fin (k + 3)) ≠ ⟨i, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hne_e : cycleEdgeEquiv k ⟨i + 1, hi⟩ ≠ cycleEdgeEquiv k ⟨i, by omega⟩ :=
        fun h ↦ hne_v ((cycleEdgeEquiv k).injective h)
      have hx1 : (⟨i + 1, hi⟩ : Fin (k + 3)) ∈
          ((cycleEdgeEquiv k ⟨i + 1, hi⟩ : (cycleGraph (k + 3)).edgeSet) : Sym2 _) :=
        Sym2.mem_mk_left _ _
      have hx2 : (⟨i + 1, hi⟩ : Fin (k + 3)) ∈
          ((cycleEdgeEquiv k ⟨i, by omega⟩ : (cycleGraph (k + 3)).edgeSet) : Sym2 _) := by
        have heq : (⟨i, by omega⟩ : Fin (k + 3)) + 1 = ⟨i + 1, hi⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 3), Nat.mod_eq_of_lt hi]
        change (⟨i + 1, hi⟩ : Fin (k + 3)) ∈ s(_, _)
        rw [heq]
        exact Sym2.mem_mk_right _ _
      exact EdgeColoring.ne_of_mem c hne_e hx1 hx2
    have hpar : ∀ (i : ℕ) (hi : i < k + 3),
        (i % 2 = 0 → g ⟨i, hi⟩ = g 0) ∧ (i % 2 = 1 → g ⟨i, hi⟩ ≠ g 0) := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨fun _ ↦ rfl, fun h ↦ by omega⟩
      | succ i ih =>
        intro hi
        have ⟨heven_i, hodd_i⟩ := ih (by omega)
        have hne_step := hstep i hi
        constructor
        · intro hev
          have hodd : i % 2 = 1 := by omega
          have h1 := hodd_i hodd
          have hc1 : (g ⟨i + 1, hi⟩).1 ≠ (g ⟨i, by omega⟩).1 :=
            fun h ↦ hne_step (Fin.ext h)
          have hc2 : (g ⟨i, by omega⟩).1 ≠ (g 0).1 :=
            fun h ↦ h1 (Fin.ext h)
          exact Fin.ext (by omega)
        · intro hodd
          have hev : i % 2 = 0 := by omega
          rw [heven_i hev] at hne_step
          exact hne_step
    have hlast_eq : g ⟨k + 2, by omega⟩ = g 0 :=
      (hpar (k + 2) (by omega)).1 (by omega)
    have hne_last0 : (⟨k + 2, by omega⟩ : Fin (k + 3)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    have hne_e : cycleEdgeEquiv k ⟨k + 2, by omega⟩ ≠ cycleEdgeEquiv k 0 :=
      fun h ↦ hne_last0 ((cycleEdgeEquiv k).injective h)
    have hx1 : (0 : Fin (k + 3)) ∈
        ((cycleEdgeEquiv k ⟨k + 2, by omega⟩ : (cycleGraph (k + 3)).edgeSet) : Sym2 _) := by
      have hwrap : (⟨k + 2, by omega⟩ : Fin (k + 3)) + 1 = 0 := by
        ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 3)]
      change (0 : Fin (k + 3)) ∈ s(_, _)
      rw [hwrap]
      exact Sym2.mem_mk_right _ _
    have hx2 : (0 : Fin (k + 3)) ∈
        ((cycleEdgeEquiv k 0 : (cycleGraph (k + 3)).edgeSet) : Sym2 _) :=
      Sym2.mem_mk_left _ _
    exact EdgeColoring.ne_of_mem c hne_e hx1 hx2 hlast_eq
  have hge3 : ((3 : ℕ) : ℕ∞) ≤ (cycleGraph (k + 3)).chromaticIndex := by
    by_contra hlt
    have hle2 : (cycleGraph (k + 3)).chromaticIndex ≤ (2 : ℕ) := by
      have : (cycleGraph (k + 3)).chromaticIndex < ((3 : ℕ) : ℕ∞) := not_le.mp hlt
      exact Order.le_of_lt_add_one this
    exact hnot2 ((chromaticIndex_le_iff_edgeColorable _).mp hle2)
  rw [hk]
  exact le_antisymm hle hge3

/-- Explicit `n = 6` specialization (`main.tex:187`, Fig. 3(a)): traditional QAOA on `C_6` needs
`2` steps. -/
theorem chromaticIndex_cycleGraph_six : (cycleGraph 6).chromaticIndex = 2 :=
  chromaticIndex_cycleGraph_even 3 (by omega)

/-- Parent map for the Hamiltonian-path DFS tree `0 - 1 - ⋯ - n` rooted at `0`. -/
def pathParent (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.1 = 0 then 0 else ⟨i.1 - 1, by omega⟩

/-- Strict decrease of `pathParent` for non-root vertices. -/
theorem pathParent_lt (n : ℕ) (i : Fin (n + 1)) (hi : i ≠ 0) :
    pathParent n i < i := by
  have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
  unfold pathParent
  rw [dite_eq_right hi0]
  exact Fin.mk_lt_mk.mpr (by omega)

/-- The Hamiltonian-path spanning tree of `cycleGraph (n + 1)` produced by DFS from root `0`. -/
abbrev pathTree (n : ℕ) : SimpleGraph (Fin (n + 1)) :=
  treeOfParent (pathParent n) (pathParent_lt n)

/-- `pathTree n` is a tree. -/
theorem isTree_pathTree (n : ℕ) : (pathTree n).IsTree :=
  isTree_treeOfParent (pathParent n) (pathParent_lt n)

/-- For `n ≥ 2` (i.e. at least `3` vertices), `pathTree n` is a spanning tree of
`cycleGraph (n + 1)`. -/
theorem isSpanningTree_cycleGraph_pathTree (n : ℕ) (hn : 2 ≤ n) :
    IsSpanningTree (cycleGraph (n + 1)) (pathTree n) := by
  refine ⟨?_, isTree_pathTree n⟩
  intro u v huv
  have hadj : ∀ a b : Fin (n + 1), a ≠ 0 → pathParent n a = b → (cycleGraph (n + 1)).Adj a b := by
    intro a b ha hpa
    have ha0 : a.1 ≠ 0 := fun h ↦ ha (Fin.ext h)
    unfold pathParent at hpa
    rw [dite_eq_right ha0] at hpa
    have hval : a.1 = b.1 + 1 := by
      have := congrArg Fin.val hpa
      dsimp only at this
      omega
    rw [cycleGraph_adj']
    left
    have hsub : a - b = ⟨1, by omega⟩ := by
      have hab : a = b + ⟨1, by omega⟩ := by
        ext
        simp only [Fin.val_add]
        rw [Nat.mod_eq_of_lt (by omega : b.1 + 1 < n + 1)]
        exact hval
      rw [hab, add_sub_cancel_left]
    simp [hsub]
  rcases (treeOfParent_adj (pathParent n) (pathParent_lt n) u v).mp huv with ⟨hu, hp⟩ | ⟨hv, hp⟩
  · exact hadj u v hu hp
  · exact (hadj v u hv hp).symm

/-- In `pathTree n`, every vertex `v` has level `v.1`. -/
theorem level_pathTree (n : ℕ) (v : Fin (n + 1)) : level (pathTree n) 0 v = v.1 := by
  suffices h : ∀ k : ℕ, ∀ v : Fin (n + 1), v.1 = k → level (pathTree n) 0 v = k from
    h v.1 v rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    have hv0 : v = 0 := Fin.ext hv
    rw [hv0, level_root]
  | succ k ih =>
    intro v hv
    have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
    have hp : (isTree_pathTree n).treeParent 0 v = pathParent n v :=
      treeParent_treeOfParent (pathParent n) (pathParent_lt n) hv0
    have hpar_val : (pathParent n v).1 = k := by
      unfold pathParent
      rw [dite_eq_right (by omega : v.1 ≠ 0)]
      dsimp only; omega
    have hl := level_treeParent_add_one (isTree_pathTree n) hv0
    rw [hp, ih (pathParent n v) hpar_val] at hl
    exact hl.symm

/-- The Hamiltonian-path DFS tree on `n + 1` vertices has height `n` (`main.tex:128, 187`). -/
theorem treeHeight_pathTree (n : ℕ) : treeHeight (pathTree n) 0 = n := by
  apply le_antisymm
  · rw [treeHeight_le_iff]
    intro v
    rw [level_pathTree]
    omega
  · have h := level_le_treeHeight (pathTree n) 0 ⟨n, Nat.lt_succ_self n⟩
    rwa [level_pathTree] at h

/-- Every pair of distinct edges in `pathTree n` stands in the ancestor-descendant relation, so
both `ancestorChromaticIndex` and `minStepDepth` equal `n` (`main.tex:187`, Fig. 3(b): for
`C_6`, `n = 5` tree steps plus `1` back-edge step = `6` steps). -/
theorem ancestorChromaticIndex_pathTree (n : ℕ) :
    ancestorChromaticIndex (isTree_pathTree n) 0 = n := by
  have hle : ancestorChromaticIndex (isTree_pathTree n) 0 ≤ n := by
    simpa using ancestorChromaticIndex_le_card_sub_one (isTree_pathTree n) 0
  have hge : (n : ℕ∞) ≤ ancestorChromaticIndex (isTree_pathTree n) 0 := by
    rw [le_ancestorChromaticIndex_iff]
    intro k hk
    obtain ⟨c⟩ := (ancestorEdgeColorable_iff (isTree_pathTree n) 0 k).mp hk
    have hanc : ∀ u v : Fin (n + 1), u.1 ≤ v.1 → (isTree_pathTree n).IsAncestor 0 u v := by
      intro u v huv
      suffices h : ∀ d : ℕ, ∀ v : Fin (n + 1), v.1 = u.1 + d →
          (isTree_pathTree n).IsAncestor 0 u v from
        h (v.1 - u.1) v (by omega)
      intro d
      induction d with
      | zero =>
        intro v hv
        have heq : u = v := Fin.ext (by omega)
        rw [heq]
        exact (isTree_pathTree n).isAncestor_refl 0 v
      | succ d ih =>
        intro v hv
        have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
        have hpar_val : (pathParent n v).1 = u.1 + d := by
          unfold pathParent
          rw [dite_eq_right (by omega : v.1 ≠ 0)]
          dsimp only; omega
        have hp_anc := ih (pathParent n v) hpar_val
        have hchild : (isTree_pathTree n).IsChild 0 (pathParent n v) v :=
          (isChild_treeOfParent_iff (pathParent n) (pathParent_lt n)).mpr ⟨hv0, rfl⟩
        exact (isTree_pathTree n).isAncestor_trans hp_anc hchild.isAncestor
    have hinj : Function.Injective (fun e : (pathTree n).edgeSet ↦ c.toEdgeColoring e) := by
      intro e₁ e₂ heq
      by_contra hne
      have hne_c : edgeChild (isTree_pathTree n) 0 e₁ ≠ edgeChild (isTree_pathTree n) 0 e₂ :=
        fun h ↦ hne (edgeChild_injective (isTree_pathTree n) 0 h)
      rcases lt_or_gt_of_ne (fun h ↦ hne_c (Fin.ext h)) with hlt | hgt
      · have ha : IsAncestorEdge (isTree_pathTree n) 0 e₁ e₂ :=
          (isAncestorEdge_iff_strict_child (isTree_pathTree n)).mpr
            ⟨hanc _ _ (le_of_lt hlt), hne⟩
        exact c.ancestor_ne ha heq
      · have ha : IsAncestorEdge (isTree_pathTree n) 0 e₂ e₁ :=
          (isAncestorEdge_iff_strict_child (isTree_pathTree n)).mpr
            ⟨hanc _ _ (le_of_lt hgt), Ne.symm hne⟩
        exact c.ancestor_ne ha heq.symm
    have hcard_le : Fintype.card (pathTree n).edgeSet ≤ k := by
      have h := Fintype.card_le_of_injective _ hinj
      rwa [Fintype.card_fin] at h
    have hedge_card : Fintype.card (pathTree n).edgeSet = n := by
      have h := (isTree_pathTree n).card_edgeFinset
      change (pathTree n).edgeSet.toFinset.card + 1 = Fintype.card (Fin (n + 1)) at h
      rw [Set.toFinset_card, Fintype.card_fin] at h
      omega
    omega
  exact le_antisymm hle hge

/-- Ordered step depth of `pathTree n` equals `n`. -/
theorem minStepDepth_pathTree (n : ℕ) :
    minStepDepth (isTree_pathTree n) 0 = n := by
  apply le_antisymm
  · rw [minStepDepth_le_iff]
    simpa using exists_treeStepSchedule_card_sub_one (isTree_pathTree n) 0
  · rw [← ancestorChromaticIndex_pathTree n]
    exact ancestorChromaticIndex_le_minStepDepth (isTree_pathTree n) 0

/-- **Universal Linear Depth Lower Bound on `C_n` (`main.tex:187`)**: every rooted spanning tree
`T` of `cycleGraph n` (`n ≥ 3`), for any choice of root `r`, has `n - 1 ≤ 2 * treeHeight T r`. -/
theorem two_mul_treeHeight_ge_of_cycleGraph {n : ℕ} (hn : 3 ≤ n) {T : SimpleGraph (Fin n)}
    (hST : IsSpanningTree (cycleGraph n) T) (r : Fin n) :
    n - 1 ≤ 2 * treeHeight T r := by
  classical
  have hdeg_le : ∀ v : Fin n, T.degree v ≤ 2 := by
    intro v
    have h1 : T.degree v ≤ (cycleGraph n).degree v :=
      Finset.card_le_card fun w hw ↦ by
        rw [mem_neighborFinset] at hw ⊢
        exact hST.le hw
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [cycleGraph_degree_three_le] at h1
    exact h1
  have hbf_root : (hST.isTree.childrenFinset r r).card ≤ 2 := by
    rw [← branchingFactor_eq_card_childrenFinset, branchingFactor_root]
    exact hdeg_le r
  have hbf_ne : ∀ v : Fin n, v ≠ r → (hST.isTree.childrenFinset r v).card ≤ 1 := by
    intro v hv
    rw [← branchingFactor_eq_card_childrenFinset]
    have h1 := branchingFactor_add_one_eq_degree hST.isTree hv
    have h2 := hdeg_le v
    omega
  let L : ℕ → Finset (Fin n) := fun d ↦ Finset.univ.filter fun v ↦ level T r v = d
  have hL_card : ∀ d : ℕ, 1 ≤ d → (L d).card ≤ 2 := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        have hsub : L 1 ⊆ hST.isTree.childrenFinset r r := by
          intro v hv
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rw [IsTree.mem_childrenFinset_iff]
          have hv0 : v ≠ r := fun h ↦ by rw [h, level_root] at hv; omega
          have hp_lvl : level T r (hST.isTree.treeParent r v) = 0 := by
            have := level_treeParent_add_one hST.isTree hv0
            omega
          have hp_eq : hST.isTree.treeParent r v = r := (level_eq_zero_iff hST.isTree).mp hp_lvl
          have hc := hST.isTree.isChild_treeParent hv0
          rwa [hp_eq] at hc
        exact (Finset.card_le_card hsub).trans hbf_root
      · have hbi : L (d + 1) ⊆ (L d).biUnion (fun u ↦ hST.isTree.childrenFinset r u) := by
          intro v hv
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hv0 : v ≠ r := fun h ↦ by rw [h, level_root] at hv; omega
          rw [Finset.mem_biUnion]
          refine ⟨hST.isTree.treeParent r v, ?_, ?_⟩
          · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
            have := level_treeParent_add_one hST.isTree hv0
            omega
          · rw [IsTree.mem_childrenFinset_iff]
            exact hST.isTree.isChild_treeParent hv0
        have h1 : (L (d + 1)).card ≤ ∑ u ∈ L d, (hST.isTree.childrenFinset r u).card :=
          (Finset.card_le_card hbi).trans Finset.card_biUnion_le
        have h2 : ∑ u ∈ L d, (hST.isTree.childrenFinset r u).card ≤ ∑ _u ∈ L d, 1 := by
          refine Finset.sum_le_sum fun u hu ↦ hbf_ne u ?_
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          intro hur
          rw [hur, level_root] at hu
          omega
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
        exact (h1.trans h2).trans (ih (by omega))
  have hcover : Finset.univ.erase r ⊆ (Finset.Icc 1 (treeHeight T r)).biUnion L := by
    intro v hv
    rw [Finset.mem_erase] at hv
    rw [Finset.mem_biUnion]
    refine ⟨level T r v, Finset.mem_Icc.mpr ⟨?_, level_le_treeHeight T r v⟩, ?_⟩
    · by_contra h0
      have hzero : level T r v = 0 := by omega
      exact hv.1 ((level_eq_zero_iff hST.isTree).mp hzero)
    · simp [L]
  have hcard1 : n - 1 ≤ ∑ d ∈ Finset.Icc 1 (treeHeight T r), (L d).card := by
    have hc : (Finset.univ.erase r).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    rw [← hc]
    exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcard2 : ∑ d ∈ Finset.Icc 1 (treeHeight T r), (L d).card ≤
      ∑ _d ∈ Finset.Icc 1 (treeHeight T r), 2 :=
    Finset.sum_le_sum fun d hd ↦ hL_card d (Finset.mem_Icc.mp hd).1
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hcard2
  omega

end CycleGraph

/-! ### Height vs. Depth Separation Examples (`main.tex:213-268`, Figs. 4 and 6) -/

section HeightDepthSeparation

/-- Fig. 4(a) (`main.tex:220`): 4-vertex path `0 - 1 - 2 - 3` rooted at `0` (height `3`). -/
abbrev treePath4 : SimpleGraph (Fin 4) := pathTree 3

/-- Parent map for Fig. 4(b) & Fig. 6(a) (`main.tex:226, 251, 268`):
root `0` → child `1` → children `2, 3`. -/
def forkAt1Parent : Fin 4 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- Strict decrease of `forkAt1Parent` for non-root vertices. -/
theorem forkAt1Parent_lt (i : Fin 4) (hi : i ≠ 0) : forkAt1Parent i < i := by
  fin_cases i
  · exact absurd rfl hi
  · decide
  · decide
  · decide

/-- Fig. 4(b) & Fig. 6(a): 4-vertex rooted tree `{0-1, 1-2, 1-3}` of height `2` and depth `3`. -/
abbrev treeForkAt1 : SimpleGraph (Fin 4) := treeOfParent forkAt1Parent forkAt1Parent_lt

/-- `treeForkAt1` is a tree. -/
theorem isTree_treeForkAt1 : treeForkAt1.IsTree :=
  isTree_treeOfParent forkAt1Parent forkAt1Parent_lt

/-- Parent map for Fig. 6(b) (`main.tex:257`):
root `0` → children `1, 2`; `1` → child `3`. -/
def forkAt0Parent : Fin 4 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1

/-- Strict decrease of `forkAt0Parent` for non-root vertices. -/
theorem forkAt0Parent_lt (i : Fin 4) (hi : i ≠ 0) : forkAt0Parent i < i := by
  fin_cases i
  · exact absurd rfl hi
  · decide
  · decide
  · decide

/-- Fig. 6(b): 4-vertex rooted tree `{0-1, 0-2, 1-3}` of height `2` and depth `2`. -/
abbrev treeForkAt0 : SimpleGraph (Fin 4) := treeOfParent forkAt0Parent forkAt0Parent_lt

/-- `treeForkAt0` is a tree. -/
theorem isTree_treeForkAt0 : treeForkAt0.IsTree :=
  isTree_treeOfParent forkAt0Parent forkAt0Parent_lt

/-- Exact branching factors of `treeForkAt1` matching `main.tex:268`:
root `0` has branching factor `1`, vertex `1` has `2`, and leaves `2, 3` have `0`. -/
theorem branchingFactor_treeForkAt1 :
    branchingFactor isTree_treeForkAt1 0 0 = 1 ∧
      branchingFactor isTree_treeForkAt1 0 1 = 2 ∧
      branchingFactor isTree_treeForkAt1 0 2 = 0 ∧
      branchingFactor isTree_treeForkAt1 0 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [branchingFactor_treeOfParent]; decide

private theorem level_treeOfParent_of_ne {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (hp : ∀ i : Fin (n + 1), i ≠ 0 → p i < i) {v : Fin (n + 1)} (hv : v ≠ 0) :
    level (treeOfParent p hp) 0 v = level (treeOfParent p hp) 0 (p v) + 1 := by
  have h1 := level_treeParent_add_one (isTree_treeOfParent p hp) hv
  rw [treeParent_treeOfParent p hp hv] at h1
  exact h1.symm

/-- `treeForkAt1` has height `2` (`main.tex:226, 251`). -/
theorem treeHeight_treeForkAt1 : treeHeight treeForkAt1 0 = 2 := by
  have h1 : level treeForkAt1 0 1 = 1 := by
    rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeForkAt1 0 0 + 1 = 1; simp
  have h2 : level treeForkAt1 0 2 = 2 := by
    rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeForkAt1 0 1 + 1 = 2; omega
  have h3 : level treeForkAt1 0 3 = 2 := by
    rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeForkAt1 0 1 + 1 = 2; omega
  apply le_antisymm
  · rw [treeHeight_le_iff]
    intro v
    fin_cases v
    · simp
    · exact le_of_eq_of_le h1 (by omega)
    · exact le_of_eq h2
    · exact le_of_eq h3
  · have h := level_le_treeHeight treeForkAt1 0 2
    omega

/-- `treeForkAt0` has height `2` (`main.tex:257`). -/
theorem treeHeight_treeForkAt0 : treeHeight treeForkAt0 0 = 2 := by
  have h1 : level treeForkAt0 0 1 = 1 := by
    rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeForkAt0 0 0 + 1 = 1; simp
  have h2 : level treeForkAt0 0 2 = 1 := by
    rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeForkAt0 0 0 + 1 = 1; simp
  have h3 : level treeForkAt0 0 3 = 2 := by
    rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeForkAt0 0 1 + 1 = 2; omega
  apply le_antisymm
  · rw [treeHeight_le_iff]
    intro v
    fin_cases v
    · simp
    · exact le_of_eq_of_le h1 (by omega)
    · exact le_of_eq_of_le h2 (by omega)
    · exact le_of_eq h3
  · have h := level_le_treeHeight treeForkAt0 0 3
    omega

/-- `treeForkAt1` has Problem-1 chromatic index `3` (all 3 edges are incident at vertex `1`,
`main.tex:228, 259`). -/
theorem ancestorChromaticIndex_treeForkAt1 :
    ancestorChromaticIndex isTree_treeForkAt1 0 = 3 := by
  have hle : ancestorChromaticIndex isTree_treeForkAt1 0 ≤ (3 : ℕ) := by
    have h := ancestorChromaticIndex_le_card_sub_one isTree_treeForkAt1 0
    rw [Fintype.card_fin] at h
    exact h
  have hge : ((3 : ℕ) : ℕ∞) ≤ ancestorChromaticIndex isTree_treeForkAt1 0 := by
    rw [le_ancestorChromaticIndex_iff]
    intro k hk
    obtain ⟨c⟩ := (ancestorEdgeColorable_iff isTree_treeForkAt1 0 k).mp hk
    let e1 : treeForkAt1.edgeSet :=
      ⟨s(0, 1), (treeOfParent_adj forkAt1Parent forkAt1Parent_lt 0 1).mpr (Or.inr ⟨by decide, rfl⟩)⟩
    let e2 : treeForkAt1.edgeSet :=
      ⟨s(1, 2), (treeOfParent_adj forkAt1Parent forkAt1Parent_lt 1 2).mpr (Or.inr ⟨by decide, rfl⟩)⟩
    let e3 : treeForkAt1.edgeSet :=
      ⟨s(1, 3), (treeOfParent_adj forkAt1Parent forkAt1Parent_lt 1 3).mpr (Or.inr ⟨by decide, rfl⟩)⟩
    have h12 : c.toEdgeColoring e1 ≠ c.toEdgeColoring e2 :=
      c.toEdgeColoring.ne_of_mem (by decide) (x := 1) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    have h13 : c.toEdgeColoring e1 ≠ c.toEdgeColoring e3 :=
      c.toEdgeColoring.ne_of_mem (by decide) (x := 1) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    have h23 : c.toEdgeColoring e2 ≠ c.toEdgeColoring e3 :=
      c.toEdgeColoring.ne_of_mem (by decide) (x := 1) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have hcard : ({c.toEdgeColoring e1, c.toEdgeColoring e2, c.toEdgeColoring e3} :
        Finset (Fin k)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    rw [← hcard]
    exact (Finset.card_le_univ _).trans (by simp)
  exact le_antisymm hle hge

/-- `treeForkAt1` has minimum step depth `3`. -/
theorem minStepDepth_treeForkAt1 : minStepDepth isTree_treeForkAt1 0 = 3 := by
  apply le_antisymm
  · change minStepDepth isTree_treeForkAt1 0 ≤ (3 : ℕ)
    rw [minStepDepth_le_iff]
    simpa only [Fintype.card_fin, Nat.reduceSub] using
      exists_treeStepSchedule_card_sub_one isTree_treeForkAt1 0
  · rw [← ancestorChromaticIndex_treeForkAt1]
    exact ancestorChromaticIndex_le_minStepDepth isTree_treeForkAt1 0

/-- `treeForkAt0` has minimum step depth `2` (`main.tex:259`: step `0` executes `(0, 1)`, step `1`
executes `(0, 2)` and `(1, 3)` in parallel). -/
theorem minStepDepth_treeForkAt0 : minStepDepth isTree_treeForkAt0 0 = 2 := by
  have hle : minStepDepth isTree_treeForkAt0 0 ≤ (2 : ℕ) := by
    rw [minStepDepth_le_iff]
    let colFun : treeForkAt0.edgeSet → Fin 2 := fun e ↦
      if edgeChild isTree_treeForkAt0 0 e = 1 then 0 else 1
    have hparent : ∀ e : treeForkAt0.edgeSet,
        edgeParent isTree_treeForkAt0 0 e = forkAt0Parent (edgeChild isTree_treeForkAt0 0 e) := by
      intro e
      rw [edgeParent_eq_treeParent]
      exact treeParent_treeOfParent forkAt0Parent forkAt0Parent_lt (edgeChild_ne_root _ 0 e)
    have hvalid : ∀ ⦃e₁ e₂ : treeForkAt0.edgeSet⦄ ⦃x : Fin 4⦄,
        e₁ ≠ e₂ → x ∈ (e₁ : Sym2 (Fin 4)) → x ∈ (e₂ : Sym2 (Fin 4)) → colFun e₁ ≠ colFun e₂ := by
      intro e₁ e₂ x hne hx₁ hx₂
      have hne_c : edgeChild isTree_treeForkAt0 0 e₁ ≠ edgeChild isTree_treeForkAt0 0 e₂ :=
        fun h ↦ hne (edgeChild_injective _ 0 h)
      have hne1 := edgeChild_ne_root isTree_treeForkAt0 0 e₁
      have hne2 := edgeChild_ne_root isTree_treeForkAt0 0 e₂
      rw [edge_val_eq_mk isTree_treeForkAt0 0 e₁, hparent e₁, Sym2.mem_iff] at hx₁
      rw [edge_val_eq_mk isTree_treeForkAt0 0 e₂, hparent e₂, Sym2.mem_iff] at hx₂
      dsimp only [colFun]
      generalize edgeChild isTree_treeForkAt0 0 e₁ = c1 at *
      generalize edgeChild isTree_treeForkAt0 0 e₂ = c2 at *
      fin_cases c1 <;> fin_cases c2 <;>
        (try exact absurd rfl hne1) <;>
        (try exact absurd rfl hne2) <;>
        (try exact absurd rfl hne_c) <;>
        (try decide) <;>
        (simp only [forkAt0Parent] at hx₁ hx₂; rcases hx₁ with rfl | rfl <;> simp at hx₂)
    refine ⟨⟨EdgeColoring.mk colFun hvalid, ?_⟩⟩
    intro e₁ e₂ hanc
    have hlt := level_lt_of_isAncestorEdge isTree_treeForkAt0 hanc
    have hl0 : ∀ v : Fin 4, level treeForkAt0 0 v =
        if v = 0 then 0 else if v = 3 then 2 else 1 := by
      have h1 : level treeForkAt0 0 1 = 1 := by
        rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeForkAt0 0 0 + 1 = 1; simp
      have h2 : level treeForkAt0 0 2 = 1 := by
        rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeForkAt0 0 0 + 1 = 1; simp
      have h3 : level treeForkAt0 0 3 = 2 := by
        rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeForkAt0 0 1 + 1 = 2; omega
      intro v; fin_cases v <;> simp [h1, h2, h3]
    have hne1 := edgeChild_ne_root isTree_treeForkAt0 0 e₁
    have hne2 := edgeChild_ne_root isTree_treeForkAt0 0 e₂
    have hanc' : isTree_treeForkAt0.IsAncestor 0 (edgeChild isTree_treeForkAt0 0 e₁)
        (forkAt0Parent (edgeChild isTree_treeForkAt0 0 e₂)) := by
      rw [← hparent e₂]
      exact (isAncestorEdge_iff isTree_treeForkAt0).mp hanc
    rw [hl0, hl0] at hlt
    simp only [EdgeColoring.coe_mk, colFun]
    generalize hc1 : edgeChild isTree_treeForkAt0 0 e₁ = c1 at *
    generalize hc2 : edgeChild isTree_treeForkAt0 0 e₂ = c2 at *
    fin_cases c1 <;> fin_cases c2 <;> simp_all [forkAt0Parent]
    · have h2_lt := level_lt_of_isAncestor_ne isTree_treeForkAt0 hanc' (by decide)
      rw [hl0 2, hl0 1] at h2_lt
      simp at h2_lt
  have hge : ((2 : ℕ) : ℕ∞) ≤ minStepDepth isTree_treeForkAt0 0 := by
    rw [le_minStepDepth_iff]
    rintro k ⟨s⟩
    have h := s.treeHeight_le
    rwa [treeHeight_treeForkAt0] at h
  exact le_antisymm hle hge

/-- `treeForkAt0` has Problem-1 chromatic index `2`. -/
theorem ancestorChromaticIndex_treeForkAt0 :
    ancestorChromaticIndex isTree_treeForkAt0 0 = 2 := by
  apply le_antisymm
  · rw [← minStepDepth_treeForkAt0]
    exact ancestorChromaticIndex_le_minStepDepth isTree_treeForkAt0 0
  · change ((2 : ℕ) : ℕ∞) ≤ ancestorChromaticIndex isTree_treeForkAt0 0
    rw [le_ancestorChromaticIndex_iff]
    intro k hk
    obtain ⟨c⟩ := (ancestorEdgeColorable_iff isTree_treeForkAt0 0 k).mp hk
    let e1 : treeForkAt0.edgeSet :=
      ⟨s(0, 1), (treeOfParent_adj forkAt0Parent forkAt0Parent_lt 0 1).mpr (Or.inr ⟨by decide, rfl⟩)⟩
    let e2 : treeForkAt0.edgeSet :=
      ⟨s(0, 2), (treeOfParent_adj forkAt0Parent forkAt0Parent_lt 0 2).mpr (Or.inr ⟨by decide, rfl⟩)⟩
    have h12 : c.toEdgeColoring e1 ≠ c.toEdgeColoring e2 :=
      c.toEdgeColoring.ne_of_mem (by decide) (x := 0) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    have hcard : ({c.toEdgeColoring e1, c.toEdgeColoring e2} : Finset (Fin k)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    rw [← hcard]
    exact (Finset.card_le_univ _).trans (by simp)

/-- **Fig. 4 Separation (`main.tex:213-229`)**: `treePath4` and `treeForkAt1` have strictly
different heights (`3` vs `2`) yet identical circuit depth (`3`) and Problem-1 chromatic index
(`3`). -/
theorem diff_height_same_depth :
    treeHeight treePath4 0 ≠ treeHeight treeForkAt1 0 ∧
      minStepDepth (isTree_pathTree 3) 0 = minStepDepth isTree_treeForkAt1 0 ∧
      ancestorChromaticIndex (isTree_pathTree 3) 0 =
        ancestorChromaticIndex isTree_treeForkAt1 0 := by
  rw [treeHeight_pathTree, treeHeight_treeForkAt1, minStepDepth_pathTree, minStepDepth_treeForkAt1,
    ancestorChromaticIndex_pathTree, ancestorChromaticIndex_treeForkAt1]
  exact ⟨by decide, rfl, rfl⟩

/-- **Fig. 6 Separation (`main.tex:244-260`)**: `treeForkAt1` and `treeForkAt0` have the same
height (`2`) yet strictly different circuit depths (`3` vs `2`) and Problem-1 chromatic indices
(`3` vs `2`). -/
theorem same_height_diff_depth :
    treeHeight treeForkAt1 0 = treeHeight treeForkAt0 0 ∧
      minStepDepth isTree_treeForkAt1 0 ≠ minStepDepth isTree_treeForkAt0 0 ∧
      ancestorChromaticIndex isTree_treeForkAt1 0 ≠
        ancestorChromaticIndex isTree_treeForkAt0 0 := by
  rw [treeHeight_treeForkAt1, treeHeight_treeForkAt0, minStepDepth_treeForkAt1,
    minStepDepth_treeForkAt0, ancestorChromaticIndex_treeForkAt1,
    ancestorChromaticIndex_treeForkAt0]
  exact ⟨rfl, by decide, by decide⟩

end HeightDepthSeparation

/-! ### Unordered Problem-1 Coloring vs. Ordered Step Schedule Separation -/

section Problem1ScheduleSeparation

/-- Parent map for the 5-vertex centered path `2 - 1 - 0 - 3 - 4` rooted at `0`. -/
def symmetric5Parent : Fin 5 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 3

/-- Strict decrease of `symmetric5Parent` for non-root vertices. -/
theorem symmetric5Parent_lt (i : Fin 5) (hi : i ≠ 0) : symmetric5Parent i < i := by
  fin_cases i
  · exact absurd rfl hi
  · decide
  · decide
  · decide
  · decide

/-- 5-vertex rooted tree `{0-1, 1-2, 0-3, 3-4}` witnessing the gap between unordered Problem-1
ancestor-distinct coloring (`2` colors) and ordered circuit step scheduling (`3` steps). -/
abbrev treeSymmetric5 : SimpleGraph (Fin 5) := treeOfParent symmetric5Parent symmetric5Parent_lt

/-- `treeSymmetric5` is a tree. -/
theorem isTree_treeSymmetric5 : treeSymmetric5.IsTree :=
  isTree_treeOfParent symmetric5Parent symmetric5Parent_lt

/-- **Formalization Note Witness (`main.tex:289-296`)**: on `treeSymmetric5`, the literal
unordered conditions (i) and (ii) of Problem 1 can be satisfied with `2` colors
(`(0,1) ↦ 0, (1,2) ↦ 1, (0,3) ↦ 1, (3,4) ↦ 0`), whereas any ordered step schedule
`TreeStepSchedule` executing every ancestor edge strictly before its descendants requires at
least `3` steps (and achieves `3`). -/
theorem exists_ancestorColorable_two_not_stepSchedule_two :
    AncestorEdgeColorable isTree_treeSymmetric5 0 2 ∧
      ¬ Nonempty (TreeStepSchedule isTree_treeSymmetric5 0 2) ∧
      Nonempty (TreeStepSchedule isTree_treeSymmetric5 0 3) := by
  have hparent : ∀ e : treeSymmetric5.edgeSet,
      edgeParent isTree_treeSymmetric5 0 e =
        symmetric5Parent (edgeChild isTree_treeSymmetric5 0 e) := by
    intro e
    rw [edgeParent_eq_treeParent]
    exact treeParent_treeOfParent symmetric5Parent symmetric5Parent_lt (edgeChild_ne_root _ 0 e)
  have hl : ∀ v : Fin 5, level treeSymmetric5 0 v =
      if v = 0 then 0 else if v = 1 ∨ v = 3 then 1 else 2 := by
    have h1 : level treeSymmetric5 0 1 = 1 := by
      rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeSymmetric5 0 0 + 1 = 1; simp
    have h3 : level treeSymmetric5 0 3 = 1 := by
      rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeSymmetric5 0 0 + 1 = 1; simp
    have h2 : level treeSymmetric5 0 2 = 2 := by
      rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeSymmetric5 0 1 + 1 = 2; omega
    have h4 : level treeSymmetric5 0 4 = 2 := by
      rw [level_treeOfParent_of_ne _ _ (by decide)]; change level treeSymmetric5 0 3 + 1 = 2; omega
    intro v; fin_cases v <;> simp [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_⟩
  · let colFun : treeSymmetric5.edgeSet → Fin 2 := fun e ↦
      if edgeChild isTree_treeSymmetric5 0 e = 1 ∨ edgeChild isTree_treeSymmetric5 0 e = 4 then 0
      else 1
    have hvalid : ∀ ⦃e₁ e₂ : treeSymmetric5.edgeSet⦄ ⦃x : Fin 5⦄,
        e₁ ≠ e₂ → x ∈ (e₁ : Sym2 (Fin 5)) → x ∈ (e₂ : Sym2 (Fin 5)) → colFun e₁ ≠ colFun e₂ := by
      intro e₁ e₂ x hne hx₁ hx₂
      have hne_c : edgeChild isTree_treeSymmetric5 0 e₁ ≠ edgeChild isTree_treeSymmetric5 0 e₂ :=
        fun h ↦ hne (edgeChild_injective _ 0 h)
      have hne1 := edgeChild_ne_root isTree_treeSymmetric5 0 e₁
      have hne2 := edgeChild_ne_root isTree_treeSymmetric5 0 e₂
      rw [edge_val_eq_mk isTree_treeSymmetric5 0 e₁, hparent e₁, Sym2.mem_iff] at hx₁
      rw [edge_val_eq_mk isTree_treeSymmetric5 0 e₂, hparent e₂, Sym2.mem_iff] at hx₂
      dsimp only [colFun]
      generalize edgeChild isTree_treeSymmetric5 0 e₁ = c1 at *
      generalize edgeChild isTree_treeSymmetric5 0 e₂ = c2 at *
      fin_cases c1 <;> fin_cases c2 <;>
        (try exact absurd rfl hne1) <;>
        (try exact absurd rfl hne2) <;>
        (try exact absurd rfl hne_c) <;>
        (try decide) <;>
        (simp only [symmetric5Parent] at hx₁ hx₂; rcases hx₁ with rfl | rfl <;> simp at hx₂)
    rw [ancestorEdgeColorable_iff]
    refine ⟨⟨EdgeColoring.mk colFun hvalid, ?_⟩⟩
    intro e₁ e₂ hanc
    have hlt := level_lt_of_isAncestorEdge isTree_treeSymmetric5 hanc
    have hne1 := edgeChild_ne_root isTree_treeSymmetric5 0 e₁
    have hne2 := edgeChild_ne_root isTree_treeSymmetric5 0 e₂
    have hanc' : isTree_treeSymmetric5.IsAncestor 0 (edgeChild isTree_treeSymmetric5 0 e₁)
        (symmetric5Parent (edgeChild isTree_treeSymmetric5 0 e₂)) := by
      rw [← hparent e₂]
      exact (isAncestorEdge_iff isTree_treeSymmetric5).mp hanc
    rw [hl, hl] at hlt
    simp only [EdgeColoring.coe_mk, colFun]
    generalize edgeChild isTree_treeSymmetric5 0 e₁ = c1 at *
    generalize edgeChild isTree_treeSymmetric5 0 e₂ = c2 at *
    fin_cases c1 <;> fin_cases c2
    all_goals first
      | exact absurd rfl hne1
      | exact absurd rfl hne2
      | decide
      | exact absurd hlt (by decide)
      | (have hlt' := level_lt_of_isAncestor_ne isTree_treeSymmetric5 hanc' (by decide)
         rw [hl, hl] at hlt'
         exact absurd hlt' (by decide))
  · rintro ⟨s⟩
    let e1 := parentEdge isTree_treeSymmetric5 0 (show (1 : Fin 5) ≠ 0 by decide)
    let e2 := parentEdge isTree_treeSymmetric5 0 (show (2 : Fin 5) ≠ 0 by decide)
    let e3 := parentEdge isTree_treeSymmetric5 0 (show (3 : Fin 5) ≠ 0 by decide)
    let e4 := parentEdge isTree_treeSymmetric5 0 (show (4 : Fin 5) ≠ 0 by decide)
    have hc12 : isTree_treeSymmetric5.IsChild 0 1 2 :=
      (isChild_treeOfParent_iff symmetric5Parent symmetric5Parent_lt).mpr ⟨by decide, rfl⟩
    have hc34 : isTree_treeSymmetric5.IsChild 0 3 4 :=
      (isChild_treeOfParent_iff symmetric5Parent symmetric5Parent_lt).mpr ⟨by decide, rfl⟩
    have h12 : s.toEdgeColoring e1 < s.toEdgeColoring e2 :=
      s.ancestor_lt (isAncestorEdge_parentEdge_of_isChild isTree_treeSymmetric5
        (show (1 : Fin 5) ≠ 0 by decide) hc12)
    have h34 : s.toEdgeColoring e3 < s.toEdgeColoring e4 :=
      s.ancestor_lt (isAncestorEdge_parentEdge_of_isChild isTree_treeSymmetric5
        (show (3 : Fin 5) ≠ 0 by decide) hc34)
    have h13 : s.toEdgeColoring e1 ≠ s.toEdgeColoring e3 := by
      have hne : e1 ≠ e3 := by
        intro h
        have := congrArg (edgeChild isTree_treeSymmetric5 0) h
        simp [e1, e3] at this
      have hp1 : edgeParent isTree_treeSymmetric5 0 e1 = 0 := by
        rw [hparent e1]; simp [e1, symmetric5Parent]
      have hp3 : edgeParent isTree_treeSymmetric5 0 e3 = 0 := by
        rw [hparent e3]; simp [e3, symmetric5Parent]
      refine s.toEdgeColoring.ne_of_mem hne (x := 0) ?_ ?_
      · rw [edge_val_eq_mk isTree_treeSymmetric5 0 e1, hp1]; exact Sym2.mem_mk_left _ _
      · rw [edge_val_eq_mk isTree_treeSymmetric5 0 e3, hp3]; exact Sym2.mem_mk_left _ _
    have hc1 := s.toEdgeColoring e1
    have hc2 := s.toEdgeColoring e2
    have hc3 := s.toEdgeColoring e3
    have hc4 := s.toEdgeColoring e4
    omega
  · let colFun : treeSymmetric5.edgeSet → Fin 3 := fun e ↦
      if edgeChild isTree_treeSymmetric5 0 e = 1 then 0
      else if edgeChild isTree_treeSymmetric5 0 e = 4 then 2
      else 1
    have hvalid : ∀ ⦃e₁ e₂ : treeSymmetric5.edgeSet⦄ ⦃x : Fin 5⦄,
        e₁ ≠ e₂ → x ∈ (e₁ : Sym2 (Fin 5)) → x ∈ (e₂ : Sym2 (Fin 5)) → colFun e₁ ≠ colFun e₂ := by
      intro e₁ e₂ x hne hx₁ hx₂
      have hne_c : edgeChild isTree_treeSymmetric5 0 e₁ ≠ edgeChild isTree_treeSymmetric5 0 e₂ :=
        fun h ↦ hne (edgeChild_injective _ 0 h)
      have hne1 := edgeChild_ne_root isTree_treeSymmetric5 0 e₁
      have hne2 := edgeChild_ne_root isTree_treeSymmetric5 0 e₂
      rw [edge_val_eq_mk isTree_treeSymmetric5 0 e₁, hparent e₁, Sym2.mem_iff] at hx₁
      rw [edge_val_eq_mk isTree_treeSymmetric5 0 e₂, hparent e₂, Sym2.mem_iff] at hx₂
      dsimp only [colFun]
      generalize edgeChild isTree_treeSymmetric5 0 e₁ = c1 at *
      generalize edgeChild isTree_treeSymmetric5 0 e₂ = c2 at *
      fin_cases c1 <;> fin_cases c2 <;>
        (try exact absurd rfl hne1) <;>
        (try exact absurd rfl hne2) <;>
        (try exact absurd rfl hne_c) <;>
        (try decide) <;>
        (simp only [symmetric5Parent] at hx₁ hx₂; rcases hx₁ with rfl | rfl <;> simp at hx₂)
    refine ⟨⟨EdgeColoring.mk colFun hvalid, ?_⟩⟩
    intro e₁ e₂ hanc
    have hlt := level_lt_of_isAncestorEdge isTree_treeSymmetric5 hanc
    have hne1 := edgeChild_ne_root isTree_treeSymmetric5 0 e₁
    have hne2 := edgeChild_ne_root isTree_treeSymmetric5 0 e₂
    have hanc' : isTree_treeSymmetric5.IsAncestor 0 (edgeChild isTree_treeSymmetric5 0 e₁)
        (symmetric5Parent (edgeChild isTree_treeSymmetric5 0 e₂)) := by
      rw [← hparent e₂]
      exact (isAncestorEdge_iff isTree_treeSymmetric5).mp hanc
    rw [hl, hl] at hlt
    simp only [EdgeColoring.coe_mk, colFun]
    generalize edgeChild isTree_treeSymmetric5 0 e₁ = c1 at *
    generalize edgeChild isTree_treeSymmetric5 0 e₂ = c2 at *
    fin_cases c1 <;> fin_cases c2
    all_goals first
      | exact absurd rfl hne1
      | exact absurd rfl hne2
      | decide
      | exact absurd hlt (by decide)
      | (have hlt' := level_lt_of_isAncestor_ne isTree_treeSymmetric5 hanc' (by decide)
         rw [hl, hl] at hlt'
         exact absurd hlt' (by decide))

end Problem1ScheduleSeparation

/-! ### Section 3.1 NP-Completeness Conjecture (`main.tex:279-300`) -/

section ComplexityConjecture

open Turing.MultiTapeTM Cslib.Complexity

/-- Decision-problem instance for **Problem 1** (`main.tex:289-296`): an undirected graph on
`numVertices` vertices specified by an edge list `edges`, a root vertex `root`, and a color
budget `maxColors`. -/
@[ext]
structure Problem1Instance where
  /-- Number of vertices `n`. -/
  numVertices : ℕ
  /-- Undirected edge list on `{0, …, n - 1}`. -/
  edges : List (ℕ × ℕ)
  /-- Designated root vertex `r`. -/
  root : ℕ
  /-- Target upper bound `k` on the number of colors. -/
  maxColors : ℕ
  deriving DecidableEq

/-- Simple graph on `Fin inst.numVertices` determined by a `Problem1Instance`. -/
def Problem1Instance.toSimpleGraph (inst : Problem1Instance) :
    SimpleGraph (Fin inst.numVertices) where
  Adj u v := u ≠ v ∧ ((u.1, v.1) ∈ inst.edges ∨ (v.1, u.1) ∈ inst.edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Binary encoding of `Problem1Instance` into `List Bool` using `CslibFrontier`'s canonical
framed pair/list/binary-nat encodings. -/
def encProblem1 : Problem1Instance ↪ List Bool :=
  (⟨fun inst ↦ ((inst.numVertices, inst.edges), (inst.root, inst.maxColors)), by
      intro a b h
      simp only [Prod.mk.injEq] at h
      exact Problem1Instance.ext h.1.1 h.1.2 h.2.1 h.2.2⟩ :
    Problem1Instance ↪ (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ)).trans
    (encPair (encPair encNat (encList (encPair encNat encNat))) (encPair encNat encNat))

/-- Decision version of **Problem 1** (`main.tex:289-296`): instances `(G, r, k)` admitting a
spanning tree `T` of `G` rooted at `r` whose edges are `k`-colorable under Conditions (i) and
(ii) of Problem 1. -/
def Problem1Decision : Set Problem1Instance :=
  {inst | ∃ (hr : inst.root < inst.numVertices) (T : SimpleGraph (Fin inst.numVertices))
      (hT : IsSpanningTree inst.toSimpleGraph T),
      AncestorEdgeColorable hT.isTree ⟨inst.root, hr⟩ inst.maxColors}

/-- **Conjecture of Section 3.1 (`main.tex:279-300`)**: the decision version of Problem 1 is
NP-complete (explicit `Prop` definition, not an axiom). -/
def Problem1NPCompleteConjecture : Prop :=
  NPComplete encProblem1 Problem1Decision

end ComplexityConjecture

end Papers.arxiv_2110_04637

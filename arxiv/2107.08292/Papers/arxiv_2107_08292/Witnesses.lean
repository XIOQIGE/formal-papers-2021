module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mislav Blažević, Stefan Canzar, Khaled
   Elbassioni, Domagoj Matijević, "Anti Tai Mapping for Unordered Labeled Trees",
   arXiv:2107.08292, https://arxiv.org/abs/2107.08292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08292.SiAntimatchingOptimality
public import Papers.arxiv_2107_08292.AntiTaiDP
public import Papers.arxiv_2107_08292.DAG

import Mathlib.Tactic.FinCases

/-!
# Non-Degenerate Joint Non-Vacuity Witnesses

This module constructs concrete intended-domain objects witnessing the hypotheses and nontrivial
conclusions of the main theorems of *Anti Tai Mapping for Unordered Labeled Trees*
(`arXiv:2107.08292`):

- `branchTree4 : SimpleGraph (Fin 4)`: a branching depth-2 rooted tree (`0 - 1`, `0 - 2`, `1 - 3`,
  rooted at `0`), together with a 3-element si-antimatching `{(2, 0), (3, 1), (1, 2)}` and a
  3-element non-si-antimatching anti Tai mapping `{(2, 0), (3, 1), (1, 3)}` witnessing Section 1,
  Theorem 2.1, Theorem 2.2 (repaired), Lemma 2.4, Theorem 2.3 (repaired), Theorem 3.1, and
  Corollary 3.1 on strictly positive non-uniform weights.
- `diamondDag4 : Digraph (Fin 4)` and `chainDag3 : Digraph (Fin 3)`: a genuine non-tree diamond
  DAG (`0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`) paired with a 3-vertex chain DAG (`0 → 1 → 2`),
  witnessing Observation 3.1 (`dag_lowerbound`) and Observation 3.2 (`dag_antichain`) with a
  4-element antichain in `dagStrictProduct`.
-/

public section

namespace Papers.arxiv_2107_08292

open SimpleGraph

/-! ### Branching Depth-2 Rooted Tree `branchTree4` -/

section BranchTreeWitness

/-- A 4-vertex branching depth-2 tree on `Fin 4` with root `0` and edges `0-1`, `0-2`, `1-3`. -/
def branchTree4 : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
    (u = 1 ∧ v = 3) ∨ (v = 1 ∧ u = 3)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩

/-- Adjacency characterization of `branchTree4`. -/
theorem branchTree4_adj_iff {u v : Fin 4} :
    branchTree4.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
      (u = 1 ∧ v = 3) ∨ (v = 1 ∧ u = 3) := by
  rfl

/-- `branchTree4` is a tree. -/
theorem isTree_branchTree4 : branchTree4.IsTree := by
  have hconn : branchTree4.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 4, branchTree4.Reachable 0 w := by
      intro w
      fin_cases w
      · exact Reachable.refl 0
      · exact Adj.reachable (by simp [branchTree4])
      · exact Adj.reachable (by simp [branchTree4])
      · exact (Adj.reachable (by simp [branchTree4] : branchTree4.Adj 0 1)).trans
          (Adj.reachable (by simp [branchTree4] : branchTree4.Adj 1 3))
    exact (h0 u).symm.trans (h0 v)
  have hdeg0 : ∀ a : Fin 4, branchTree4.Adj 0 a → a = 1 ∨ a = 2 := by
    intro a ha
    fin_cases a <;> simp_all [branchTree4]
  have hdeg1 : ∀ a : Fin 4, branchTree4.Adj 1 a → a = 0 ∨ a = 3 := by
    intro a ha
    fin_cases a <;> simp_all [branchTree4]
  have hdeg2 : ∀ a : Fin 4, branchTree4.Adj 2 a → a = 0 := by
    intro a ha
    fin_cases a <;> simp_all [branchTree4]
  have hdeg3 : ∀ a : Fin 4, branchTree4.Adj 3 a → a = 1 := by
    intro a ha
    fin_cases a <;> simp_all [branchTree4]
  refine ⟨hconn, ?_⟩
  intro v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hvw tail =>
    cases tail with
    | nil => simp at hlen
    | @cons _ z _ hwz tail2 =>
      cases tail2 with
      | nil => simp at hlen
      | @cons _ q _ hzq tail3 =>
        have hnd : (Walk.cons hvw (Walk.cons hwz (Walk.cons hzq tail3))).support.tail.Nodup :=
          hp.support_nodup
        have hsupp : (Walk.cons hvw (Walk.cons hwz (Walk.cons hzq tail3))).support.tail =
            w :: z :: q :: tail3.support.tail := by
          simp [Walk.support_cons]
        rw [hsupp] at hnd
        have hw_not : w ∉ z :: q :: tail3.support.tail := (List.nodup_cons.mp hnd).1
        have hz_not : z ∉ q :: tail3.support.tail :=
          (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
        have hne_wz : w ≠ z := fun h ↦ hw_not (by simp [h])
        have hne_wq : w ≠ q := fun h ↦ hw_not (by simp [h])
        have hne_vz : v ≠ z := by
          intro hvz
          subst hvz
          have hedge := hp.edges_nodup
          simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hedge
          exact hedge.1 (Or.inl Sym2.eq_swap)
        have hw_ne_2 : w ≠ 2 := by
          rintro rfl
          exact hne_vz ((hdeg2 v hvw.symm).trans (hdeg2 z hwz).symm)
        have hw_ne_3 : w ≠ 3 := by
          rintro rfl
          exact hne_vz ((hdeg3 v hvw.symm).trans (hdeg3 z hwz).symm)
        have hz_ne_2 : z ≠ 2 := by
          rintro rfl
          exact hne_wq ((hdeg2 w hwz.symm).trans (hdeg2 q hzq).symm)
        have hz_ne_3 : z ≠ 3 := by
          rintro rfl
          exact hne_wq ((hdeg3 w hwz.symm).trans (hdeg3 q hzq).symm)
        have hcases : (w = 0 ∧ z = 1) ∨ (w = 1 ∧ z = 0) := by
          clear * - hne_wz hw_ne_2 hw_ne_3 hz_ne_2 hz_ne_3
          fin_cases w <;> fin_cases z <;> simp_all
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hv2 : v = 2 := (hdeg0 v hvw.symm).resolve_left hne_vz
          have hq3 : q = 3 := (hdeg1 q hzq).resolve_left hne_wq.symm
          subst hv2; subst hq3
          cases tail3 with
          | @cons _ t _ h3t tail4 =>
            have ht1 : t = 1 := hdeg3 t h3t
            subst ht1
            exact hz_not (by simp [Walk.support_cons])
        · have hv3 : v = 3 := (hdeg1 v hvw.symm).resolve_left hne_vz
          have hq2 : q = 2 := (hdeg0 q hzq).resolve_left hne_wq.symm
          subst hv3; subst hq2
          cases tail3 with
          | @cons _ t _ h2t tail4 =>
            have ht0 : t = 0 := hdeg2 t h2t
            subst ht0
            exact hz_not (by simp [Walk.support_cons])

/-- Parent of `1` in `branchTree4` rooted at `0` is `0`. -/
theorem treeParent_branchTree4_one :
    isTree_branchTree4.treeParent 0 1 = 0 := by
  rw [isTree_branchTree4.treeParent_eq_iff (by decide : (1 : Fin 4) ≠ 0),
    SimpleGraph.IsTree.isChild_def]
  exact ⟨by simp [branchTree4], isTree_branchTree4.isAncestor_root 0 1⟩

/-- Parent of `2` in `branchTree4` rooted at `0` is `0`. -/
theorem treeParent_branchTree4_two :
    isTree_branchTree4.treeParent 0 2 = 0 := by
  rw [isTree_branchTree4.treeParent_eq_iff (by decide : (2 : Fin 4) ≠ 0),
    SimpleGraph.IsTree.isChild_def]
  exact ⟨by simp [branchTree4], isTree_branchTree4.isAncestor_root 0 2⟩

/-- Parent of `3` in `branchTree4` rooted at `0` is `1`. -/
theorem treeParent_branchTree4_three :
    isTree_branchTree4.treeParent 0 3 = 1 := by
  have hadj : branchTree4.Adj (isTree_branchTree4.treeParent 0 3) 3 :=
    ((isTree_branchTree4.treeParent_eq_iff (by decide : (3 : Fin 4) ≠ 0)).mp rfl).1
  generalize isTree_branchTree4.treeParent 0 3 = p at hadj ⊢
  fin_cases p <;> simp_all [branchTree4]

/-- Explicit ancestor relation in `branchTree4` rooted at `0`. -/
theorem isAncestor_branchTree4_iff {u v : Fin 4} :
    isTree_branchTree4.IsAncestor 0 u v ↔ u = 0 ∨ u = v ∨ (u = 1 ∧ v = 3) := by
  constructor
  · intro h
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · by_cases huv : u = v
      · exact Or.inr (Or.inl huv)
      · have hv0 : v ≠ 0 := fun h0 ↦ hu0 (isTree_branchTree4.isAncestor_root_iff.mp (h0 ▸ h))
        have hpar : isTree_branchTree4.IsAncestor 0 u (isTree_branchTree4.treeParent 0 v) :=
          isAncestor_treeParent_of_strictAncestor isTree_branchTree4 ⟨h, huv⟩
        fin_cases v
        · exact (hv0 rfl).elim
        · change isTree_branchTree4.IsAncestor 0 u (isTree_branchTree4.treeParent 0 1) at hpar
          rw [treeParent_branchTree4_one] at hpar
          exact (hu0 (isTree_branchTree4.isAncestor_root_iff.mp hpar)).elim
        · change isTree_branchTree4.IsAncestor 0 u (isTree_branchTree4.treeParent 0 2) at hpar
          rw [treeParent_branchTree4_two] at hpar
          exact (hu0 (isTree_branchTree4.isAncestor_root_iff.mp hpar)).elim
        · change isTree_branchTree4.IsAncestor 0 u (isTree_branchTree4.treeParent 0 3) at hpar
          rw [treeParent_branchTree4_three] at hpar
          by_cases hu1 : u = 1
          · exact Or.inr (Or.inr ⟨hu1, rfl⟩)
          · have hpar2 := isAncestor_treeParent_of_strictAncestor isTree_branchTree4 ⟨hpar, hu1⟩
            rw [treeParent_branchTree4_one] at hpar2
            exact (hu0 (isTree_branchTree4.isAncestor_root_iff.mp hpar2)).elim
  · rintro (rfl | rfl | ⟨rfl, rfl⟩)
    · exact isTree_branchTree4.isAncestor_root 0 v
    · exact isTree_branchTree4.isAncestor_refl 0 u
    · rw [← treeParent_branchTree4_three]
      exact isTree_branchTree4.treeParent_isAncestor (by decide : (3 : Fin 4) ≠ 0)

/-- Strictly positive non-uniform integer weight function on `Fin 4 × Fin 4`. -/
@[expose] def branchWeight (a b : Fin 4) : ℕ :=
  a.val + 2 * b.val + 1

/-- Non-degenerate joint witness for Section 1, Theorems 2.1–2.3, Lemma 2.4, Theorem 3.1, and
Corollary 3.1 on the branching depth-2 tree `branchTree4` with strictly positive weights. -/
theorem witness_tree_main_results :
    let hT := isTree_branchTree4
    let S : Finset (Fin 4 × Fin 4) := {(2, 0), (3, 1), (1, 2)}
    let A : Finset (Fin 4 × Fin 4) := {(2, 0), (3, 1), (1, 3)}
    let P : Set (Fin 4) := rootPath hT 0 3
    IsSiAntimatching hT 0 hT 0 (S : Set (Fin 4 × Fin 4)) ∧
    IsAntiTaiMapping hT 0 hT 0 (A : Set (Fin 4 × Fin 4)) ∧
    ¬ IsSiAntimatching hT 0 hT 0 (A : Set (Fin 4 × Fin 4)) ∧
    (∃ (hP : IsRootToLeafPath hT 0 P),
      IsMaximalPath hT 0 (S : Set (Fin 4 × Fin 4)) P ∧
      StrictAncestor hT 0 (lowestAncestorOnPath hT 0 P hP 2) 1 ∧
      ∀ u ∈ relImage (S : Set (Fin 4 × Fin 4))
          (equivClassOnPath hT 0 P hP (domSet (S : Set (Fin 4 × Fin 4)) \ P)
            (lowestAncestorOnPath hT 0 P hP 2)),
        ∀ v ∈ lowestAncImage hT 0 P hP (S : Set (Fin 4 × Fin 4)) 1, hT.IsAncestor 0 u v) ∧
    0 < mappingWeight branchWeight S ∧
    mappingWeight branchWeight S ≤ siDPOpt hT 0 hT 0 branchWeight ∧
    maxWeightSiAntimatching hT 0 hT 0 branchWeight = siDPOpt hT 0 hT 0 branchWeight ∧
    antiTaiLowerDPOpt hT 0 hT 0 branchWeight ≤ maxWeightAntiTai hT 0 hT 0 branchWeight := by
  intro hT S A P
  have hS : IsSiAntimatching hT 0 hT 0 (S : Set (Fin 4 × Fin 4)) := by
    rw [isSiAntimatching_iff]
    intro p hp q hq hpq
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first
      | exact (hpq rfl).elim
      | (simp only [treeComparable_iff, isAncestor_branchTree4_iff]; decide)
  have hA : IsAntiTaiMapping hT 0 hT 0 (A : Set (Fin 4 × Fin 4)) := by
    rw [isAntiTaiMapping_iff]
    intro p hp q hq hpq
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first
      | exact (hpq rfl).elim
      | (simp only [isAncestor_branchTree4_iff]; decide)
  have hA_not_si : ¬ IsSiAntimatching hT 0 hT 0 (A : Set (Fin 4 × Fin 4)) := by
    intro hsi
    have h1 : ((3 : Fin 4), (1 : Fin 4)) ∈ (A : Set (Fin 4 × Fin 4)) := by simp [A]
    have h2 : ((1 : Fin 4), (3 : Fin 4)) ∈ (A : Set (Fin 4 × Fin 4)) := by simp [A]
    have hcomp := (hsi.comparable_iff h1 h2 (by decide)).mp
      (Or.inr (isAncestor_branchTree4_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    exact hcomp (Or.inl (isAncestor_branchTree4_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have hleaf3 : IsRootedLeaf hT 0 3 := by
    rw [isRootedLeaf_iff_no_strict_desc]
    intro w hw
    rw [isAncestor_branchTree4_iff] at hw
    rcases hw with h0 | rfl | ⟨h1, _⟩
    · exact absurd h0 (by decide)
    · rfl
    · exact absurd h1 (by decide)
  have hP : IsRootToLeafPath hT 0 P := ⟨3, hleaf3, rfl⟩
  have hdomS : domSet (S : Set (Fin 4 × Fin 4)) = {1, 2, 3} := by
    ext x
    simp only [mem_domSet_iff, S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨y, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hP_inter : P ∩ domSet (S : Set (Fin 4 × Fin 4)) = {1, 3} := by
    ext x
    simp only [Set.mem_inter_iff, P, mem_rootPath_iff, isAncestor_branchTree4_iff, hdomS,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hA₁ : domSet (S : Set (Fin 4 × Fin 4)) \ P = {2} := by
    ext x
    simp only [Set.mem_sdiff, P, mem_rootPath_iff, isAncestor_branchTree4_iff, hdomS,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hmax : IsMaximalPath hT 0 (S : Set (Fin 4 × Fin 4)) P := by
    rw [isMaximalPath_iff]
    refine ⟨hP, ?_⟩
    rintro P' ⟨ℓ', hleaf', rfl⟩
    rw [hP_inter, Set.ncard_pair (by decide : (1 : Fin 4) ≠ 3)]
    have hsub : rootPath hT 0 ℓ' ∩ domSet (S : Set (Fin 4 × Fin 4)) ⊆ {1, 3} ∨
        rootPath hT 0 ℓ' ∩ domSet (S : Set (Fin 4 × Fin 4)) ⊆ {2} := by
      fin_cases ℓ'
      · left; intro x hx
        simp only [Set.mem_inter_iff, mem_rootPath_iff, isAncestor_branchTree4_iff, hdomS,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        fin_cases x <;> simp_all
      · left; intro x hx
        simp only [Set.mem_inter_iff, mem_rootPath_iff, isAncestor_branchTree4_iff, hdomS,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        fin_cases x <;> simp_all
      · right; intro x hx
        simp only [Set.mem_inter_iff, mem_rootPath_iff, isAncestor_branchTree4_iff, hdomS,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        fin_cases x <;> simp_all
      · left; intro x hx
        simp only [Set.mem_inter_iff, mem_rootPath_iff, isAncestor_branchTree4_iff, hdomS,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        fin_cases x <;> simp_all
    rcases hsub with hsub | hsub
    · calc
        Set.ncard (rootPath hT 0 ℓ' ∩ domSet (S : Set (Fin 4 × Fin 4))) ≤
            Set.ncard ({1, 3} : Set (Fin 4)) :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 2 := Set.ncard_pair (by decide : (1 : Fin 4) ≠ 3)
    · calc
        Set.ncard (rootPath hT 0 ℓ' ∩ domSet (S : Set (Fin 4 × Fin 4))) ≤
            Set.ncard ({2} : Set (Fin 4)) :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 1 := Set.ncard_singleton 2
        _ ≤ 2 := by omega
  have hl2 : lowestAncestorOnPath hT 0 P hP 2 = 0 := by
    have hmem := lowestAncestorOnPath_mem hT 0 P hP 2
    have hanc := lowestAncestorOnPath_isAncestor hT 0 P hP 2
    rw [mem_rootPath_iff, isAncestor_branchTree4_iff] at hmem
    rw [isAncestor_branchTree4_iff] at hanc
    generalize lowestAncestorOnPath hT 0 P hP 2 = a at hmem hanc
    fin_cases a <;> simp_all
  have hsub2 : relImage (S : Set (Fin 4 × Fin 4)) (domSet (S : Set (Fin 4 × Fin 4)) \ P) ⊆ P := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [hA₁, Set.mem_singleton_iff] at hx
    subst hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] at hxy
    rcases hxy with ⟨_, rfl⟩ | ⟨h23, _⟩ | ⟨h21, _⟩
    · exact hP.root_mem
    · exact absurd h23 (by decide)
    · exact absurd h21 (by decide)
  have hno_anc : ∀ w ∈ relImage (S : Set (Fin 4 × Fin 4)) (P ∩ domSet (S : Set (Fin 4 × Fin 4))),
      ∀ u ∈ relImage (S : Set (Fin 4 × Fin 4)) (domSet (S : Set (Fin 4 × Fin 4)) \ P),
        ¬ StrictAncestor hT 0 w u := by
    intro w _ u hu hwu
    obtain ⟨x, hx, hxu⟩ := hu
    rw [hA₁, Set.mem_singleton_iff] at hx
    subst hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq] at hxu
    rcases hxu with ⟨_, rfl⟩ | ⟨h23, _⟩ | ⟨h21, _⟩
    · exact hwu.2 (hT.isAncestor_root_iff.mp hwu.1)
    · exact absurd h23 (by decide)
    · exact absurd h21 (by decide)
  have hlt_l2 : StrictAncestor hT 0 (lowestAncestorOnPath hT 0 P hP 2) 1 := by
    rw [hl2]
    exact ⟨hT.isAncestor_root 0 1, by decide⟩
  have hthm2 := (thm2_repaired hS hP hP hsub2 hno_anc
    (by rw [hP_inter]; exact Set.mem_insert 1 {3})
    (by rw [hA₁]; exact Set.mem_singleton 2)).mp hlt_l2
  have hwS_pos : 0 < mappingWeight branchWeight S := by
    rw [mappingWeight_eq_sum]
    have hmem : ((2 : Fin 4), (0 : Fin 4)) ∈ S := by simp [S]
    have hpos : 0 < branchWeight 2 0 := by simp [branchWeight]
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun p : Fin 4 × Fin 4 ↦ branchWeight p.1 p.2)
        (fun _ _ ↦ Nat.zero_le _) hmem)
  have hdp := thmdp_repaired hT 0 hT 0 branchWeight
  refine ⟨hS, hA, hA_not_si, ⟨hP, hmax, hlt_l2, hthm2⟩, hwS_pos, ?_, hdp,
    antiTaiLowerDPOpt_le_maxWeightAntiTai hT 0 hT 0 branchWeight⟩
  rw [← hdp]
  exact mappingWeight_le_maxWeightSiAntimatching branchWeight hS

/-- Explicit ancestor relation in the 3-vertex path `pathGraph 3` rooted at `0`. -/
theorem isAncestor_pathGraph3_iff {u v : Fin 3} :
    (isTree_pathGraph_add_one 2).IsAncestor 0 u v ↔ u ≤ v := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hp1 : (isTree_pathGraph_add_one 2).treeParent 0 1 = 0 := by
    rw [(isTree_pathGraph_add_one 2).treeParent_eq_iff h10, SimpleGraph.IsTree.isChild_def]
    exact ⟨by rw [pathGraph_adj]; decide, (isTree_pathGraph_add_one 2).isAncestor_root 0 1⟩
  have hp2 : (isTree_pathGraph_add_one 2).treeParent 0 2 = 1 := by
    have hadj : (pathGraph 3).Adj ((isTree_pathGraph_add_one 2).treeParent 0 2) 2 :=
      (((isTree_pathGraph_add_one 2).treeParent_eq_iff h20).mp rfl).1
    rw [pathGraph_adj] at hadj
    generalize (isTree_pathGraph_add_one 2).treeParent 0 2 = p at hadj ⊢
    fin_cases p <;> simp_all
  constructor
  · intro h
    by_cases hu0 : u = 0
    · subst hu0; exact Fin.zero_le v
    · by_cases huv : u = v
      · subst huv; exact le_rfl
      · have hv0 : v ≠ 0 := fun h0 ↦
          hu0 ((isTree_pathGraph_add_one 2).isAncestor_root_iff.mp (h0 ▸ h))
        have hpar := isAncestor_treeParent_of_strictAncestor (isTree_pathGraph_add_one 2) ⟨h, huv⟩
        fin_cases v
        · exact (hv0 rfl).elim
        · change (isTree_pathGraph_add_one 2).IsAncestor 0 u
            ((isTree_pathGraph_add_one 2).treeParent 0 1) at hpar
          rw [hp1] at hpar
          exact (hu0 ((isTree_pathGraph_add_one 2).isAncestor_root_iff.mp hpar)).elim
        · change (isTree_pathGraph_add_one 2).IsAncestor 0 u
            ((isTree_pathGraph_add_one 2).treeParent 0 2) at hpar
          rw [hp2] at hpar
          fin_cases u
          · exact (hu0 rfl).elim
          · decide
          · exact (huv rfl).elim
  · intro h
    fin_cases u <;> fin_cases v
    · exact (isTree_pathGraph_add_one 2).isAncestor_refl 0 0
    · exact (isTree_pathGraph_add_one 2).isAncestor_root 0 1
    · exact (isTree_pathGraph_add_one 2).isAncestor_root 0 2
    · exact absurd h (by decide)
    · exact (isTree_pathGraph_add_one 2).isAncestor_refl 0 1
    · change (isTree_pathGraph_add_one 2).IsAncestor 0 1 2
      rw [← hp2]; exact (isTree_pathGraph_add_one 2).treeParent_isAncestor h20
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact (isTree_pathGraph_add_one 2).isAncestor_refl 0 2

/-- Non-degenerate witness for Theorem 3.1 (`thmopt_pathTree`) pairing the 3-vertex path
`pathGraph 3` with the 4-vertex branching tree `branchTree4`. -/
theorem witness_thmopt_pathTree :
    let hP := isTree_pathGraph_add_one 2
    let hT := isTree_branchTree4
    let w : Fin 3 → Fin 4 → ℕ := fun a b ↦ a.val + b.val + 1
    maxWeightAntiTai hP 0 hT 0 w = gammaDP hP 0 hT 0 w 0 0 2 ∧
      0 < gammaDP hP 0 hT 0 w 0 0 2 := by
  intro hP hT w
  have hpath : ∀ a : Fin 3, hP.IsAncestor 0 a 2 := fun a ↦
    isAncestor_pathGraph3_iff.mpr (by fin_cases a <;> decide)
  have heq := thmopt_pathTree hP 0 2 hT 0 hpath (w := w) (fun _ _ ↦ Nat.zero_le _)
  refine ⟨heq, ?_⟩
  rw [← heq]
  have hsing : IsAntiTaiMapping hP 0 hT 0 ({((0 : Fin 3), (0 : Fin 4))} : Set (Fin 3 × Fin 4)) := by
    rw [isAntiTaiMapping_iff]
    intro p hp q hq hpq
    simp only [Set.mem_singleton_iff] at hp hq
    exact (hpq (hp.trans hq.symm)).elim
  have hle := mappingWeight_le_maxWeightAntiTai w (M := {(0, 0)}) (by simpa using hsing)
  have hpos : 0 < mappingWeight w {(0, 0)} := by simp [w]
  exact lt_of_lt_of_le hpos hle

end BranchTreeWitness

/-! ### Non-Tree Diamond DAG Witness for Section 3.2 (Observations 3.1 & 3.2) -/

section DagWitness

/-- 3-vertex directed path DAG `0 → 1 → 2` on `Fin 3`. -/
def chainDag3 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- 4-vertex diamond DAG `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3` on `Fin 4` (contains an undirected
4-cycle `0-1-3-2-0`, hence is genuinely not a tree). -/
def diamondDag4 : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)

/-- The identity bijection is a topological ordering of `chainDag3`. -/
theorem isTopologicalOrdering_chainDag3 :
    IsTopologicalOrdering chainDag3 (Equiv.refl (Fin 3)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [chainDag3]

/-- The identity bijection is a topological ordering of `diamondDag4`. -/
theorem isTopologicalOrdering_diamondDag4 :
    IsTopologicalOrdering diamondDag4 (Equiv.refl (Fin 4)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [diamondDag4]

/-- Strict linear reachability in `chainDag3`. -/
theorem chainDag3_strictReach :
    ∀ a b : Fin 3, a < b → dagStrictReach chainDag3 a b := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd hab (by decide)
  · exact Relation.TransGen.single (Or.inl ⟨rfl, rfl⟩)
  · exact Relation.TransGen.tail (Relation.TransGen.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact Relation.TransGen.single (Or.inr ⟨rfl, rfl⟩)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)
  · exact absurd hab (by decide)

/-- Non-degenerate witness for Observations 3.1 & 3.2 on the chain DAG `chainDag3` and the
non-tree diamond DAG `diamondDag4` with strictly positive non-uniform weights. -/
theorem witness_dag_observations :
    let w : Fin 3 → Fin 4 → ℕ := fun i j ↦ i.val + j.val + 1
    let M : Finset (Fin 3 × Fin 4) := {(0, 3), (1, 1), (1, 2), (2, 0)}
    diamondDag4.Adj 0 1 ∧ diamondDag4.Adj 0 2 ∧ diamondDag4.Adj 1 3 ∧ diamondDag4.Adj 2 3 ∧
    IsDagAntiTaiMapping chainDag3 diamondDag4 (M : Set (Fin 3 × Fin 4)) ∧
    IsAntichain (dagStrictProduct chainDag3 diamondDag4).Adj (M : Set (Fin 3 × Fin 4)) ∧
    0 < deltaDP w 2 0 ∧
    deltaDP w 2 0 ≤ maxWeightDagAntiTai chainDag3 diamondDag4 w ∧
    maxWeightDagAntiTai chainDag3 diamondDag4 w =
      maxWeightOver
        (fun N ↦ IsAntichain (dagStrictProduct chainDag3 diamondDag4).Adj (N : Set (Fin 3 × Fin 4)))
        w := by
  intro w M
  have hG₁ : Relation.Acyclic chainDag3.Adj := isTopologicalOrdering_chainDag3.acyclic
  have hG₂ : Relation.Acyclic diamondDag4.Adj := isTopologicalOrdering_diamondDag4.acyclic
  have hanti : IsAntichain (dagStrictProduct chainDag3 diamondDag4).Adj
      (M : Set (Fin 3 × Fin 4)) := by
    intro p hp q hq hpq hadj
    rw [dagStrictProduct_adj_iff] at hadj
    have hlt1 : p.1 < q.1 := isTopologicalOrdering_chainDag3.lt_of_dagStrictReach hadj.1
    have hlt2 : p.2 < q.2 := isTopologicalOrdering_diamondDag4.lt_of_dagStrictReach hadj.2
    simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact (hpq rfl).elim | exact absurd hlt1 (by decide) | exact absurd hlt2 (by decide)
  have hdagM : IsDagAntiTaiMapping chainDag3 diamondDag4 (M : Set (Fin 3 × Fin 4)) :=
    (isDagAntiTaiMapping_iff_isAntichain_dagStrictProduct hG₁ hG₂
      (Equiv.refl (Fin 3)) chainDag3_strictReach _).mpr hanti
  have hlb := dag_lowerbound hG₁ (by omega : 0 < 3) (by omega : 0 < 4)
    (Equiv.refl (Fin 3)) (Equiv.refl (Fin 4)) chainDag3_strictReach
    isTopologicalOrdering_diamondDag4 w
  have hpos : 0 < deltaDP w 2 0 := by
    rw [deltaDP_interior w 2 0 (by decide) (by decide)]
    have hw : 0 < w 2 0 := by simp [w]
    omega
  refine ⟨Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩,
    Or.inr ⟨Or.inl rfl, rfl⟩, Or.inr ⟨Or.inr rfl, rfl⟩,
    hdagM, hanti, hpos, hlb,
    dag_antichain hG₁ hG₂ (Equiv.refl (Fin 3)) chainDag3_strictReach w⟩

end DagWitness

end Papers.arxiv_2107_08292

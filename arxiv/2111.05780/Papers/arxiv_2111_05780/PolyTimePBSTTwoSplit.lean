module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Michiel
   Smid, "Approximating bottleneck spanning trees on partitioned tuples of points",
   arXiv:2111.05780, https://arxiv.org/abs/2111.05780. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05780.PolyTimeTreeOps

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time $k = 2$ Balanced Tree Split and Tree-Gluing Lemmas (Theorem 8)

This module provides:

* `matGet_self`, `matGet_symm`, `matGet_tri`: metric axioms specialized directly to `matGet`.
* `isTree_glue_two`, `isTree_glue_shared_root`: general tree-gluing lemmas combining two trees
  via a bridge edge or a unique shared root vertex.
* `pbstTwoSplit`, `computableInPolyTime_pbstTwoSplit`, `pbstTwoSplit_spec`: polynomial-time
  $k = 2$ balanced tree split (`main.tex:449-456`), partitioning any tree `(S, E)` rooted at leaf
  `r` into `(R ∋ r, B ∋ b)` of sizes `(a, |S| - a)` (`1 ≤ a < |S|`) with bottleneck `≤ 2 * W`.
-/

public section

namespace Papers.arxiv_2111_05780

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Metric `matGet` convenience lemmas -/

/-- Self-distance is `0` under `matGet`. -/
theorem matGet_self {D : List (List ℕ)} (hK : KCenter.IsInstance D) {u : ℕ} (hu : u < D.length) :
    matGet D u u = 0 := hK.dist_self u hu

/-- Distance symmetry under `matGet`. -/
theorem matGet_symm {D : List (List ℕ)} (hK : KCenter.IsInstance D) {u v : ℕ}
    (hu : u < D.length) (hv : v < D.length) :
    matGet D u v = matGet D v u := hK.isMetric.symm u hu v hv

/-- Triangle inequality under `matGet`. -/
theorem matGet_tri {D : List (List ℕ)} (hK : KCenter.IsInstance D) {u v w : ℕ}
    (hu : u < D.length) (hv : v < D.length) (hw : w < D.length) :
    matGet D u w ≤ matGet D u v + matGet D v w := hK.isMetric.triangle u hu v hv w hw

/-! ### Reusable tree-gluing lemmas (`isTree_glue_two`, `isTree_glue_shared_root`) -/

private theorem eq_of_le_isTree {V : Type*} {H G : SimpleGraph V}
    (hle : H ≤ G) (hH : H.Connected) (hG : G.IsTree) : H = G := by
  classical
  ext u v
  refine ⟨fun h => hle h, fun huv => ?_⟩
  by_contra hnot
  obtain ⟨w⟩ := hH u v
  let p := w.toPath
  let pG : G.Walk u v := p.1.map (SimpleGraph.Hom.ofLE hle)
  have hpG_path : pG.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact p.2.support_nodup.map (fun _ _ h => h)
  have hnot_mem : s(v, u) ∉ pG.edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e, he, heq⟩ := hmem
    have heH : e ∈ H.edgeSet := p.1.edges_subset_edgeSet he
    have heq' : e = s(v, u) := by simpa using heq
    rw [heq', SimpleGraph.mem_edgeSet] at heH
    exact hnot heH.symm
  have hcyc : (SimpleGraph.Walk.cons huv.symm pG).IsCycle :=
    ⟨⟨⟨List.nodup_cons.mpr ⟨hnot_mem, hpG_path.isTrail.edges_nodup⟩⟩, by simp⟩, by
      simpa only [SimpleGraph.Walk.support_cons, List.tail_cons] using hpG_path.support_nodup⟩
  exact hG.2 _ hcyc

private theorem parentGraph_bfs_eq_tree {D : List (List ℕ)} {A : List ℕ} {EA : List (ℕ × ℕ)}
    {a : ℕ} (hAnd : A.Nodup) (hAb : ∀ x ∈ A, x < D.length)
    (hTA : (edgeListGraph D A EA).IsTree) (haA : a ∈ A) :
    let tblA := bfsTable A EA a
    let parA : selectedVerts D A → selectedVerts D A := fun x =>
      if hxa : x.1.1 = a then ⟨⟨a, hAb a haA⟩, mem_selectedVerts.mpr haA⟩
      else
        let h := isValidBfsTable_of_isTree hAnd hAb hTA haA
        have hpA : bfsParent tblA x.1.1 ∈ A :=
          (h.2.1 _).mp (h.1.step x.1.1 ((h.2.1 _).mpr (mem_selectedVerts.mp x.2)) hxa).1
        ⟨⟨bfsParent tblA x.1.1, hAb _ hpA⟩, mem_selectedVerts.mpr hpA⟩
    SimpleGraph.parentGraph parA = edgeListGraph D A EA := by
  intro tblA parA
  obtain ⟨htA, hVA_iff, _, hVA_edge⟩ := isValidBfsTable_of_isTree hAnd hAb hTA haA
  refine eq_of_le_isTree ?_ ?_ hTA
  · intro x y hxy
    rw [SimpleGraph.parentGraph_adj] at hxy
    rw [edgeListGraph_adj]
    refine ⟨hxy.1, ?_⟩
    rcases hxy.2 with h1 | h2
    · have hxa : x.1.1 ≠ a := fun h => hxy.1 (Subtype.ext (Fin.ext (by
        have hv := congrArg (fun z : selectedVerts D A => z.1.1) h1
        simp only [parA, h, ↓reduceDIte] at hv; exact h.trans hv)))
      have hy_eq : y.1.1 = bfsParent tblA x.1.1 := by
        have hv := congrArg (fun z : selectedVerts D A => z.1.1) h1.symm
        simpa only [parA, hxa, ↓reduceDIte] using hv
      rw [hy_eq]
      exact hVA_edge x.1.1 ((hVA_iff _).mpr (mem_selectedVerts.mp x.2)) hxa
    · have hya : y.1.1 ≠ a := fun h => hxy.1 (Subtype.ext (Fin.ext (by
        have hv := congrArg (fun z : selectedVerts D A => z.1.1) h2
        simp only [parA, h, ↓reduceDIte] at hv; exact hv.symm.trans h.symm)))
      have hx_eq : x.1.1 = bfsParent tblA y.1.1 := by
        have hv := congrArg (fun z : selectedVerts D A => z.1.1) h2.symm
        simpa only [parA, hya, ↓reduceDIte] using hv
      rw [hx_eq]
      exact (hVA_edge y.1.1 ((hVA_iff _).mpr (mem_selectedVerts.mp y.2)) hya).symm
  · exact (isTree_parentGraph_of_rank_lt ⟨⟨a, hAb a haA⟩, mem_selectedVerts.mpr haA⟩ parA
      (fun x => bfsDepth tblA x.1.1) (by simp [parA]) (fun x hx => by
        have hxa : x.1.1 ≠ a := fun h => hx (Subtype.ext (Fin.ext h))
        have hst : bfsDepth tblA (bfsParent tblA x.1.1) + 1 = bfsDepth tblA x.1.1 :=
          (htA.step x.1.1 ((hVA_iff _).mpr (mem_selectedVerts.mp x.2)) hxa).2
        simp only [parA, hxa, ↓reduceDIte]; omega)).1

/-- Gluing two vertex-disjoint trees `(A, E_A)` and `(B, E_B)` via a single bridge edge `(a, b)`
with `a ∈ A` and `b ∈ B` produces a tree on `A ++ B` whose bottleneck is bounded by the maximum of
the two subtree bottlenecks and `matGet D a b`. -/
theorem isTree_glue_two {D : List (List ℕ)} {A B : List ℕ} {EA EB : List (ℕ × ℕ)} {a b : ℕ}
    (hK : KCenter.IsInstance D) (hAnd : A.Nodup) (hBnd : B.Nodup)
    (hAb : ∀ x ∈ A, x < D.length) (hBb : ∀ x ∈ B, x < D.length)
    (hDisj : ∀ x, x ∈ A → x ∉ B)
    (hEA_in : ∀ e ∈ EA, e.1 ∈ A ∧ e.2 ∈ A) (hEB_in : ∀ e ∈ EB, e.1 ∈ B ∧ e.2 ∈ B)
    (hTA : (edgeListGraph D A EA).IsTree) (hTB : (edgeListGraph D B EB).IsTree)
    (haA : a ∈ A) (hbB : b ∈ B) :
    (edgeListGraph D (A ++ B) ((a, b) :: (EA ++ EB))).IsTree ∧
    ∀ W,
      (∀ e ∈ EA, matGet D e.1 e.2 ≤ W) →
      (∀ e ∈ EB, matGet D e.1 e.2 ≤ W) →
      matGet D a b ≤ W →
      graphBottleneckNat D (edgeListGraph D (A ++ B) ((a, b) :: (EA ++ EB))) ≤ W := by
  classical
  let tblA := bfsTable A EA a
  let tblB := bfsTable B EB b
  obtain ⟨htA, hVA_iff, _, hVA_edge⟩ := isValidBfsTable_of_isTree hAnd hAb hTA haA
  obtain ⟨htB, hVB_iff, _, hVB_edge⟩ := isValidBfsTable_of_isTree hBnd hBb hTB hbB
  have hparA_eq := parentGraph_bfs_eq_tree hAnd hAb hTA haA
  have hparB_eq := parentGraph_bfs_eq_tree hBnd hBb hTB hbB
  have ha_ab : a ∈ A ++ B := List.mem_append_left B haA
  let ra : selectedVerts D (A ++ B) := ⟨⟨a, hAb a haA⟩, mem_selectedVerts.mpr ha_ab⟩
  let par : selectedVerts D (A ++ B) → selectedVerts D (A ++ B) := fun x =>
    if hA : x.1.1 ∈ A then
      if hxa : x.1.1 = a then ra
      else
        have hpA : bfsParent tblA x.1.1 ∈ A :=
          (hVA_iff _).mp (htA.step x.1.1 ((hVA_iff _).mpr hA) hxa).1
        ⟨⟨bfsParent tblA x.1.1, hAb _ hpA⟩, mem_selectedVerts.mpr (List.mem_append_left B hpA)⟩
    else
      have hB : x.1.1 ∈ B := (List.mem_append.mp (mem_selectedVerts.mp x.2)).resolve_left hA
      if hxb : x.1.1 = b then ra
      else
        have hpB : bfsParent tblB x.1.1 ∈ B :=
          (hVB_iff _).mp (htB.step x.1.1 ((hVB_iff _).mpr hB) hxb).1
        ⟨⟨bfsParent tblB x.1.1, hBb _ hpB⟩, mem_selectedVerts.mpr (List.mem_append_right A hpB)⟩
  let rank : selectedVerts D (A ++ B) → ℕ := fun x =>
    if x.1.1 ∈ A then bfsDepth tblA x.1.1 else A.length + 1 + bfsDepth tblB x.1.1
  have hpar_tree : (SimpleGraph.parentGraph par).IsTree := by
    refine isTree_parentGraph_of_rank_lt ra par rank (by simp only [par, ra, haA, ↓reduceDIte])
      (fun x hx => ?_)
    by_cases hA : x.1.1 ∈ A
    · have hxa : x.1.1 ≠ a := fun h => hx (Subtype.ext (Fin.ext h))
      have hst : bfsParent tblA x.1.1 ∈ bfsVerts tblA ∧
          bfsDepth tblA (bfsParent tblA x.1.1) + 1 = bfsDepth tblA x.1.1 :=
        htA.step x.1.1 ((hVA_iff _).mpr hA) hxa
      have hpA : bfsParent tblA x.1.1 ∈ A := (hVA_iff _).mp hst.1
      simp only [par, rank, hA, hxa, hpA, ↓reduceDIte, ↓reduceIte]
      omega
    · have hB : x.1.1 ∈ B := (List.mem_append.mp (mem_selectedVerts.mp x.2)).resolve_left hA
      by_cases hxb : x.1.1 = b
      · have hd0 : bfsDepth tblA a = 0 := htA.depth_root
        have hpar_x : par x = ra := by
          simp only [par, hA, ↓reduceDIte]; simp only [hxb, ↓reduceDIte]
        rw [hpar_x]
        simp only [rank, ra, haA, hA, ↓reduceIte, hd0]
        omega
      · have hst : bfsParent tblB x.1.1 ∈ bfsVerts tblB ∧
            bfsDepth tblB (bfsParent tblB x.1.1) + 1 = bfsDepth tblB x.1.1 :=
          htB.step x.1.1 ((hVB_iff _).mpr hB) hxb
        have hpB : bfsParent tblB x.1.1 ∈ B := (hVB_iff _).mp hst.1
        have hpA : bfsParent tblB x.1.1 ∉ A := fun h => hDisj _ h hpB
        simp only [par, rank, hA, hxb, hpA, ↓reduceDIte, ↓reduceIte]
        omega
  have hpar_of_EA : ∀ {u v : selectedVerts D (A ++ B)}, u ≠ v → (u.1.1, v.1.1) ∈ EA →
      par u = v ∨ par v = u := by
    intro u v huv hEA
    have huA : u.1.1 ∈ A := (hEA_in _ hEA).1
    have hvA : v.1.1 ∈ A := (hEA_in _ hEA).2
    have hadj : (edgeListGraph D A EA).Adj ⟨u.1, mem_selectedVerts.mpr huA⟩
        ⟨v.1, mem_selectedVerts.mpr hvA⟩ :=
      edgeListGraph_adj.mpr ⟨fun h => huv (Subtype.ext (congrArg (fun z : selectedVerts D A => z.1)
        h)), Or.inl hEA⟩
    rw [← hparA_eq, SimpleGraph.parentGraph_adj] at hadj
    rcases hadj.2 with h1 | h2
    · left; apply Subtype.ext; apply Fin.ext
      have hv := congrArg (fun z : selectedVerts D A => z.1.1) h1
      simp only [par, huA, ↓reduceDIte] at hv ⊢
      split_ifs at hv ⊢ <;> exact hv
    · right; apply Subtype.ext; apply Fin.ext
      have hv := congrArg (fun z : selectedVerts D A => z.1.1) h2
      simp only [par, hvA, ↓reduceDIte] at hv ⊢
      split_ifs at hv ⊢ <;> exact hv
  have hpar_of_EB : ∀ {u v : selectedVerts D (A ++ B)}, u ≠ v → (u.1.1, v.1.1) ∈ EB →
      par u = v ∨ par v = u := by
    intro u v huv hEB
    have huB : u.1.1 ∈ B := (hEB_in _ hEB).1
    have hvB : v.1.1 ∈ B := (hEB_in _ hEB).2
    have huA : u.1.1 ∉ A := fun h => hDisj _ h huB
    have hvA : v.1.1 ∉ A := fun h => hDisj _ h hvB
    have hadj : (edgeListGraph D B EB).Adj ⟨u.1, mem_selectedVerts.mpr huB⟩
        ⟨v.1, mem_selectedVerts.mpr hvB⟩ :=
      edgeListGraph_adj.mpr ⟨fun h => huv (Subtype.ext (congrArg (fun z : selectedVerts D B => z.1)
        h)), Or.inl hEB⟩
    rw [← hparB_eq, SimpleGraph.parentGraph_adj] at hadj
    rcases hadj.2 with h1 | h2
    · have hub : u.1.1 ≠ b := fun h => hadj.1 (Subtype.ext (Fin.ext (by
        have hv := congrArg (fun z : selectedVerts D B => z.1.1) h1
        simp only [h, ↓reduceDIte] at hv; exact h.trans hv)))
      left; apply Subtype.ext; apply Fin.ext
      have hv := congrArg (fun z : selectedVerts D B => z.1.1) h1
      simp only [par, huA, hub, ↓reduceDIte] at hv ⊢; exact hv
    · have hvb : v.1.1 ≠ b := fun h => hadj.1 (Subtype.ext (Fin.ext (by
        have hv := congrArg (fun z : selectedVerts D B => z.1.1) h2
        simp only [h, ↓reduceDIte] at hv; exact hv.symm.trans h.symm)))
      right; apply Subtype.ext; apply Fin.ext
      have hv := congrArg (fun z : selectedVerts D B => z.1.1) h2
      simp only [par, hvA, hvb, ↓reduceDIte] at hv ⊢; exact hv
  have hG_eq : edgeListGraph D (A ++ B) ((a, b) :: (EA ++ EB)) = SimpleGraph.parentGraph par := by
    ext x y
    rw [edgeListGraph_adj, SimpleGraph.parentGraph_adj]
    constructor
    · have hmem_to : ∀ {u v : selectedVerts D (A ++ B)}, u ≠ v →
          (u.1.1, v.1.1) ∈ (a, b) :: (EA ++ EB) → par u = v ∨ par v = u := by
        intro u v huv hm
        simp only [List.mem_cons, List.mem_append, Prod.mk.injEq] at hm
        rcases hm with ⟨hua, hvb⟩ | hEA | hEB
        · right; apply Subtype.ext; apply Fin.ext
          have hvA : v.1.1 ∉ A := fun h => hDisj _ h (hvb ▸ hbB)
          have hpar_v : par v = ra := by
            simp only [par, hvA, ↓reduceDIte]; simp only [hvb, ↓reduceDIte]
          rw [hpar_v]; exact hua.symm
        · exact hpar_of_EA huv hEA
        · exact hpar_of_EB huv hEB
      rintro ⟨hne, h1 | h2⟩
      · exact ⟨hne, hmem_to hne h1⟩
      · exact ⟨hne, (hmem_to hne.symm h2).symm⟩
    · have hdir : ∀ u v : selectedVerts D (A ++ B), u ≠ v → par u = v →
          (u.1.1, v.1.1) ∈ (a, b) :: (EA ++ EB) ∨ (v.1.1, u.1.1) ∈ (a, b) :: (EA ++ EB) := by
        intro u v huv hp
        by_cases huA : u.1.1 ∈ A
        · have hua : u.1.1 ≠ a := fun h => huv (by
            have hpa : par u = ra := by
              simp only [par, huA, ↓reduceDIte]; simp only [h, ↓reduceDIte]
            rw [← hp, hpa]; exact Subtype.ext (Fin.ext h))
          have hv_eq : v.1.1 = bfsParent tblA u.1.1 := by
            have hv := congrArg (fun z : selectedVerts D (A ++ B) => z.1.1) hp.symm
            simpa only [par, huA, hua, ↓reduceDIte] using hv
          rw [hv_eq]
          rcases hVA_edge u.1.1 ((hVA_iff _).mpr huA) hua with h | h
          · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_left _ h))
          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_left _ h))
        · have huB : u.1.1 ∈ B := (List.mem_append.mp (mem_selectedVerts.mp u.2)).resolve_left huA
          by_cases hub : u.1.1 = b
          · have hpu : par u = ra := by
              simp only [par, huA, ↓reduceDIte]; simp only [hub, ↓reduceDIte]
            have hva : v.1.1 = a := congrArg (fun z : selectedVerts D (A ++ B) => z.1.1)
              (hp.symm.trans hpu)
            right; rw [hva, hub]; exact List.mem_cons_self
          · have hv_eq : v.1.1 = bfsParent tblB u.1.1 := by
              have hv := congrArg (fun z : selectedVerts D (A ++ B) => z.1.1) hp.symm
              simpa only [par, huA, hub, ↓reduceDIte] using hv
            rw [hv_eq]
            rcases hVB_edge u.1.1 ((hVB_iff _).mpr huB) hub with h | h
            · exact Or.inl (List.mem_cons_of_mem _ (List.mem_append_right _ h))
            · exact Or.inr (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      rintro ⟨hne, h1 | h2⟩
      · exact ⟨hne, hdir x y hne h1⟩
      · exact ⟨hne, (hdir y x hne.symm h2).symm⟩
  refine ⟨hG_eq ▸ hpar_tree, fun W hWA hWB hab => ?_⟩
  rw [graphBottleneckNat_le_iff]
  intro x y hxy
  rw [← matGet_eq_finDist]
  have hmem : ∀ u v : selectedVerts D (A ++ B),
      (u.1.1, v.1.1) ∈ (a, b) :: (EA ++ EB) → matGet D u.1.1 v.1.1 ≤ W := by
    intro u v hm
    simp only [List.mem_cons, List.mem_append, Prod.mk.injEq] at hm
    rcases hm with ⟨h1, h2⟩ | hEA | hEB
    · rw [h1, h2]; exact hab
    · exact hWA _ hEA
    · exact hWB _ hEB
  rcases (edgeListGraph_adj.mp hxy).2 with h1 | h2
  · exact hmem x y h1
  · rw [matGet_symm hK x.1.2 y.1.2]; exact hmem y x h2

/-- Gluing two trees `(A, EA)` and `(B, EB)` that intersect at a single shared vertex `v` produces
a tree on `A ++ (B.filter (!decide (· = v)))` with edge list `EA ++ EB`. -/
theorem isTree_glue_shared_root {D : List (List ℕ)} {A B : List ℕ} {EA EB : List (ℕ × ℕ)} {v : ℕ}
    (hK : KCenter.IsInstance D) (hAnd : A.Nodup) (hBnd : B.Nodup)
    (hAb : ∀ x ∈ A, x < D.length) (hBb : ∀ x ∈ B, x < D.length)
    (hInter : ∀ x, x ∈ A → x ∈ B → x = v)
    (hEA_in : ∀ e ∈ EA, e.1 ∈ A ∧ e.2 ∈ A) (hEB_in : ∀ e ∈ EB, e.1 ∈ B ∧ e.2 ∈ B)
    (hTA : (edgeListGraph D A EA).IsTree) (hTB : (edgeListGraph D B EB).IsTree)
    (hvA : v ∈ A) (hvB : v ∈ B) :
    let U := A ++ B.filter fun x => !decide (x = v)
    U.Nodup ∧ (∀ x, x ∈ U ↔ x ∈ A ∨ x ∈ B) ∧ U.length = A.length + B.length - 1 ∧
    (edgeListGraph D U (EA ++ EB)).IsTree ∧
    ∀ W,
      (∀ e ∈ EA, matGet D e.1 e.2 ≤ W) →
      (∀ e ∈ EB, matGet D e.1 e.2 ≤ W) →
      graphBottleneckNat D (edgeListGraph D U (EA ++ EB)) ≤ W := by
  classical
  intro U
  have hB'_nd : (B.filter fun x => !decide (x = v)).Nodup := hBnd.filter _
  have hU_nd : U.Nodup := by
    rw [List.nodup_append]
    refine ⟨hAnd, hB'_nd, fun x hxA y hyB hxy => ?_⟩
    subst hxy
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hyB
    exact hyB.2 (hInter x hxA hyB.1)
  have hU_iff : ∀ x, x ∈ U ↔ x ∈ A ∨ x ∈ B := by
    intro x
    simp only [U, List.mem_append, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hxv : x = v
        · exact Or.inl (hxv ▸ hvA)
        · exact Or.inr ⟨h, hxv⟩
  have hU_len : U.length = A.length + B.length - 1 := by
    have hBv : (B.filter fun x => decide (x = v)).length = 1 := by
      have hfl : B.filter (fun x => decide (x = v)) = [v] := by
        have hnd := hBnd.filter (fun x => decide (x = v))
        have hm : ∀ x, x ∈ B.filter (fun x => decide (x = v)) ↔ x = v := fun x => by
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨And.right, fun h => ⟨h ▸ hvB, h⟩⟩
        cases h : B.filter fun x => decide (x = v) with
        | nil => have := (hm v).mpr rfl; rw [h] at this; simp at this
        | cons a t =>
          have ha : a = v := (hm a).mp (h ▸ List.mem_cons_self)
          subst ha
          cases t with
          | nil => rfl
          | cons c _ =>
            have hc : c = a := (hm c).mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            rw [h, List.nodup_cons] at hnd; exact absurd (hc ▸ List.mem_cons_self) hnd.1
      rw [hfl]; rfl
    have hsumL : ∀ L : List ℕ, (L.filter fun x => decide (x = v)).length +
        (L.filter fun x => !decide (x = v)).length = L.length := by
      intro L; induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons, List.length_cons]
        cases decide (a = v) <;> simp <;> omega
    have hsumB := hsumL B
    rw [List.length_append]; omega
  let tblA := bfsTable A EA v
  let tblB := bfsTable B EB v
  obtain ⟨htA, hVA_iff, _, hVA_edge⟩ := isValidBfsTable_of_isTree hAnd hAb hTA hvA
  obtain ⟨htB, hVB_iff, _, hVB_edge⟩ := isValidBfsTable_of_isTree hBnd hBb hTB hvB
  have hparA_eq := parentGraph_bfs_eq_tree hAnd hAb hTA hvA
  have hparB_eq := parentGraph_bfs_eq_tree hBnd hBb hTB hvB
  let rv : selectedVerts D U :=
    ⟨⟨v, hAb v hvA⟩, mem_selectedVerts.mpr ((hU_iff v).mpr (Or.inl hvA))⟩
  let par : selectedVerts D U → selectedVerts D U := fun x =>
    if hA : x.1.1 ∈ A then
      if hxv : x.1.1 = v then rv
      else
        have hpA : bfsParent tblA x.1.1 ∈ A :=
          (hVA_iff _).mp (htA.step x.1.1 ((hVA_iff _).mpr hA) hxv).1
        ⟨⟨bfsParent tblA x.1.1, hAb _ hpA⟩, mem_selectedVerts.mpr ((hU_iff _).mpr (Or.inl hpA))⟩
    else
      have hB : x.1.1 ∈ B := ((hU_iff _).mp (mem_selectedVerts.mp x.2)).resolve_left hA
      have hxv : x.1.1 ≠ v := fun h => hA (h ▸ hvA)
      have hpB : bfsParent tblB x.1.1 ∈ B :=
        (hVB_iff _).mp (htB.step x.1.1 ((hVB_iff _).mpr hB) hxv).1
      ⟨⟨bfsParent tblB x.1.1, hBb _ hpB⟩, mem_selectedVerts.mpr ((hU_iff _).mpr (Or.inr hpB))⟩
  let rank : selectedVerts D U → ℕ := fun x =>
    if x.1.1 ∈ A then bfsDepth tblA x.1.1 else A.length + 1 + bfsDepth tblB x.1.1
  have hpar_tree : (SimpleGraph.parentGraph par).IsTree := by
    refine isTree_parentGraph_of_rank_lt rv par rank (by simp only [par, rv, hvA, ↓reduceDIte])
      (fun x hx => ?_)
    by_cases hA : x.1.1 ∈ A
    · have hxv : x.1.1 ≠ v := fun h => hx (Subtype.ext (Fin.ext h))
      have hst : bfsParent tblA x.1.1 ∈ bfsVerts tblA ∧
          bfsDepth tblA (bfsParent tblA x.1.1) + 1 = bfsDepth tblA x.1.1 :=
        htA.step x.1.1 ((hVA_iff _).mpr hA) hxv
      have hpA : bfsParent tblA x.1.1 ∈ A := (hVA_iff _).mp hst.1
      simp only [par, rank, hA, hxv, hpA, ↓reduceDIte, ↓reduceIte]
      omega
    · have hB : x.1.1 ∈ B := ((hU_iff _).mp (mem_selectedVerts.mp x.2)).resolve_left hA
      have hxv : x.1.1 ≠ v := fun h => hA (h ▸ hvA)
      have hst : bfsParent tblB x.1.1 ∈ bfsVerts tblB ∧
          bfsDepth tblB (bfsParent tblB x.1.1) + 1 = bfsDepth tblB x.1.1 :=
        htB.step x.1.1 ((hVB_iff _).mpr hB) hxv
      have hpB : bfsParent tblB x.1.1 ∈ B := (hVB_iff _).mp hst.1
      by_cases hpA : bfsParent tblB x.1.1 ∈ A
      · have hpv : bfsParent tblB x.1.1 = v := hInter _ hpA hpB
        have hd0 : bfsDepth tblA v = 0 := htA.depth_root
        have hpar_x : (par x).1.1 = v := by simp only [par, hA, ↓reduceDIte]; exact hpv
        simp only [rank, hpar_x, hvA, hA, ↓reduceIte, hd0]
        omega
      · simp only [par, rank, hA, hpA, ↓reduceDIte, ↓reduceIte]
        omega
  have hG_eq : edgeListGraph D U (EA ++ EB) = SimpleGraph.parentGraph par := by
    have hpar_of_EA : ∀ {u w : selectedVerts D U}, u ≠ w → (u.1.1, w.1.1) ∈ EA →
        par u = w ∨ par w = u := by
      intro u w huw hEA
      have huA := (hEA_in _ hEA).1; have hwA := (hEA_in _ hEA).2
      have hadj : (edgeListGraph D A EA).Adj ⟨u.1, mem_selectedVerts.mpr huA⟩
          ⟨w.1, mem_selectedVerts.mpr hwA⟩ :=
        edgeListGraph_adj.mpr
          ⟨fun h => huw (Subtype.ext (congrArg (fun z : selectedVerts D A => z.1) h)), Or.inl hEA⟩
      rw [← hparA_eq, SimpleGraph.parentGraph_adj] at hadj
      rcases hadj.2 with h1 | h2
      · left; apply Subtype.ext; apply Fin.ext
        have hv := congrArg (fun z : selectedVerts D A => z.1.1) h1
        simp only [par, huA, ↓reduceDIte] at hv ⊢; split_ifs at hv ⊢ <;> exact hv
      · right; apply Subtype.ext; apply Fin.ext
        have hv := congrArg (fun z : selectedVerts D A => z.1.1) h2
        simp only [par, hwA, ↓reduceDIte] at hv ⊢; split_ifs at hv ⊢ <;> exact hv
    have hpar_of_EB : ∀ {u w : selectedVerts D U}, u ≠ w → (u.1.1, w.1.1) ∈ EB →
        par u = w ∨ par w = u := by
      intro u w huw hEB
      have huB := (hEB_in _ hEB).1; have hwB := (hEB_in _ hEB).2
      have hadj : (edgeListGraph D B EB).Adj ⟨u.1, mem_selectedVerts.mpr huB⟩
          ⟨w.1, mem_selectedVerts.mpr hwB⟩ :=
        edgeListGraph_adj.mpr
          ⟨fun h => huw (Subtype.ext (congrArg (fun z : selectedVerts D B => z.1) h)), Or.inl hEB⟩
      rw [← hparB_eq, SimpleGraph.parentGraph_adj] at hadj
      rcases hadj.2 with h1 | h2
      · have huv : u.1.1 ≠ v := fun h => hadj.1 (Subtype.ext (Fin.ext (by
          have hv := congrArg (fun z : selectedVerts D B => z.1.1) h1
          simp only [h, ↓reduceDIte] at hv; exact h.trans hv)))
        have huA : u.1.1 ∉ A := fun h => huv (hInter _ h huB)
        left; apply Subtype.ext; apply Fin.ext
        have hv := congrArg (fun z : selectedVerts D B => z.1.1) h1
        simp only [par, huA, huv, ↓reduceDIte] at hv ⊢; exact hv
      · have hwv : w.1.1 ≠ v := fun h => hadj.1 (Subtype.ext (Fin.ext (by
          have hv := congrArg (fun z : selectedVerts D B => z.1.1) h2
          simp only [h, ↓reduceDIte] at hv; exact hv.symm.trans h.symm)))
        have hwA : w.1.1 ∉ A := fun h => hwv (hInter _ h hwB)
        right; apply Subtype.ext; apply Fin.ext
        have hv := congrArg (fun z : selectedVerts D B => z.1.1) h2
        simp only [par, hwA, hwv, ↓reduceDIte] at hv ⊢; exact hv
    ext x y
    rw [edgeListGraph_adj, SimpleGraph.parentGraph_adj]
    constructor
    · rintro ⟨hne, h1 | h2⟩
      · rcases List.mem_append.mp h1 with hEA | hEB
        · exact ⟨hne, hpar_of_EA hne hEA⟩
        · exact ⟨hne, hpar_of_EB hne hEB⟩
      · rcases List.mem_append.mp h2 with hEA | hEB
        · exact ⟨hne, (hpar_of_EA hne.symm hEA).symm⟩
        · exact ⟨hne, (hpar_of_EB hne.symm hEB).symm⟩
    · have hdir : ∀ u w : selectedVerts D U, u ≠ w → par u = w →
          (u.1.1, w.1.1) ∈ EA ++ EB ∨ (w.1.1, u.1.1) ∈ EA ++ EB := by
        intro u w huw hp
        by_cases huA : u.1.1 ∈ A
        · have huv : u.1.1 ≠ v := fun h => huw (by
            have hpa : par u = rv := by
              simp only [par, huA, ↓reduceDIte]; simp only [h, ↓reduceDIte]
            rw [← hp, hpa]; exact Subtype.ext (Fin.ext h))
          have hw_eq : w.1.1 = bfsParent tblA u.1.1 := by
            have hv := congrArg (fun z : selectedVerts D U => z.1.1) hp.symm
            simpa only [par, huA, huv, ↓reduceDIte] using hv
          rw [hw_eq]
          rcases hVA_edge u.1.1 ((hVA_iff _).mpr huA) huv with h | h
          · exact Or.inl (List.mem_append_left _ h)
          · exact Or.inr (List.mem_append_left _ h)
        · have huB : u.1.1 ∈ B := ((hU_iff _).mp (mem_selectedVerts.mp u.2)).resolve_left huA
          have huv : u.1.1 ≠ v := fun h => huA (h ▸ hvA)
          have hw_eq : w.1.1 = bfsParent tblB u.1.1 := by
            have hv := congrArg (fun z : selectedVerts D U => z.1.1) hp.symm
            simpa only [par, huA, ↓reduceDIte] using hv
          rw [hw_eq]
          rcases hVB_edge u.1.1 ((hVB_iff _).mpr huB) huv with h | h
          · exact Or.inl (List.mem_append_right _ h)
          · exact Or.inr (List.mem_append_right _ h)
      rintro ⟨hne, h1 | h2⟩
      · exact ⟨hne, hdir x y hne h1⟩
      · exact ⟨hne, (hdir y x hne.symm h2).symm⟩
  refine ⟨hU_nd, hU_iff, hU_len, hG_eq ▸ hpar_tree, fun W hWA hWB => ?_⟩
  rw [graphBottleneckNat_le_iff]
  intro x y hxy
  rw [← matGet_eq_finDist]
  rcases (edgeListGraph_adj.mp hxy).2 with h1 | h2
  · rcases List.mem_append.mp h1 with hEA | hEB
    · exact hWA _ hEA
    · exact hWB _ hEB
  · rw [matGet_symm hK x.1.2 y.1.2]
    rcases List.mem_append.mp h2 with hEA | hEB
    · exact hWA _ hEA
    · exact hWB _ hEB

/-! ### Polynomial-time $k = 2$ balanced tree split (`pbstTwoSplit`) -/

/-- Bucket-sort vertices of `U` in ascending order of `bfsDepth tbl`. -/
@[expose] def sortByDepth (tbl : List ((ℕ × ℕ) × ℕ)) (U : List ℕ) : List ℕ :=
  (List.range tbl.length).flatMap fun d => U.filter fun u => decide (bfsDepth tbl u = d)

/-- Build a 2-hop spanning tree on `U` rooted at `rootU` by linking each `u ∈ U \ {rootU}` to
`bfsParent tbl u` if it lies in `U`, and otherwise to `bfsParent tbl (bfsParent tbl u)`. -/
@[expose] def twoSplitEdges (tbl : List ((ℕ × ℕ) × ℕ)) (U : List ℕ) (rootU : ℕ) : List (ℕ × ℕ) :=
  (U.filter fun u => !decide (u = rootU)).map fun u =>
    let p := bfsParent tbl u
    (u, if decide (p ∈ U) then p else bfsParent tbl p)

/-- Vertex set `R` of size `a` (containing root leaf `r`) chosen by `pbstTwoSplit`. -/
@[expose] def twoSplitVertsR (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (a : ℕ) : List ℕ :=
  let evens := V.filter fun u => decide (bfsDepth tbl u % 2 = 0)
  let odds := V.filter fun u => decide (bfsDepth tbl u % 2 = 1)
  if decide (a ≤ evens.length) then (sortByDepth tbl evens).take a
  else
    let B0 := (sortByDepth tbl odds).take (V.length - a)
    V.filter fun u => !decide (u ∈ B0)

/-- Vertex set `B` of size `|V| - a` (containing unique child `b`) chosen by `pbstTwoSplit`. -/
@[expose] def twoSplitVertsB (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (a : ℕ) : List ℕ :=
  let R := twoSplitVertsR tbl V a
  V.filter fun u => !decide (u ∈ R)

/-- Unique depth-`1` neighbor of leaf `r` in BFS table `tbl`. -/
@[expose] def twoSplitChildB (tbl : List ((ℕ × ℕ) × ℕ)) (V : List ℕ) (r : ℕ) : ℕ :=
  (V.filter fun u => decide (bfsDepth tbl u = 1)).headD r

/-- Polynomial-time $k = 2$ tree split (`main.tex:449-456`): given a tree `(S, E)` rooted at leaf
`r` and target size `a` (`1 ≤ a < |S|`), returns two vertex-disjoint spanning trees
`((R, ER), (B, EB))` with `r ∈ R`, unique neighbor `b ∈ B`, `|R| = a`, `|B| = |S| - a`, and every
edge of weight at most `2 * W`. -/
@[expose] def pbstTwoSplit (S : List ℕ) (E : List (ℕ × ℕ)) (r a : ℕ) :
    (List ℕ × List (ℕ × ℕ)) × (List ℕ × List (ℕ × ℕ)) :=
  let tbl := bfsTable S E r
  let V := bfsVerts tbl
  let R := twoSplitVertsR tbl V a
  let B := twoSplitVertsB tbl V a
  let b := twoSplitChildB tbl V r
  ((R, twoSplitEdges tbl R r), (B, twoSplitEdges tbl B b))

private theorem computableInPolyTime_sortByDepth :
    ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × List ℕ => sortByDepth p.1 p.2)
      (encPair (encList encBfsEntry) (encList encNat)) (encList encNat) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encP := encPair encT encL
  let encQ := encPair encP encUnary
  let encR := encPair encQ encNat
  have hT : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × List ℕ => p.1) encP encT :=
    fst encT encL
  have hRng : ComputableInPolyTime (fun p : List ((ℕ × ℕ) × ℕ) × List ℕ => List.range p.1.length)
      encP (encList encUnary) := range.comp ((length encBfsEntry).comp hT)
  have hinner : ComputableInPolyTime
      (fun q : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
        q.1.2.filter fun u => decide (bfsDepth q.1.1 u = q.2)) encQ encL := by
    have qU : ComputableInPolyTime (fun q : _ × ℕ => q.1.2) encQ encL :=
      (snd encT encL).comp (fst encP encUnary)
    have rT : ComputableInPolyTime (fun r : _ × ℕ => r.1.1.1) encR encT :=
      (fst encT encL).comp ((fst encP encUnary).comp (fst encQ encNat))
    have rd : ComputableInPolyTime (fun r : _ × ℕ => r.1.2) encR encNat :=
      unary_to_binary.comp ((snd encP encUnary).comp (fst encQ encNat))
    have hdep : ComputableInPolyTime (fun r : _ × ℕ => bfsDepth r.1.1.1 r.2) encR encNat := by
      simpa only [Function.comp_def] using
        computableInPolyTime_bfsDepth.comp (rT.prod (snd encQ encNat))
    exact filterWithInput (test := fun q u => decide (bfsDepth q.1.1 u = q.2))
      qU (decide_eq' hdep rd)
  exact flatMapWithInput (encA := encUnary)
    (f := fun p d => p.2.filter fun u => decide (bfsDepth p.1 u = d)) hRng hinner

private theorem computableInPolyTime_twoSplitEdges :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => twoSplitEdges p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBfsEntry) (encList encNat)) encNat)
      (encList (encPair encNat encNat)) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encTL := encPair encT encL
  let encP := encPair encTL encNat
  let encQ := encPair encP encNat
  have hU : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encP encL :=
    (snd encT encL).comp (fst encTL encNat)
  have hfilt : ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => p.1.2.filter fun u => !decide (u = p.2))
      encP encL :=
    filterWithInput (test := fun p u => !decide (u = p.2)) hU
      (bool_not.comp (decide_eq' (snd encP encNat) ((snd encTL encNat).comp (fst encP encNat))))
  have qT : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.1) encQ encT :=
    (fst encT encL).comp ((fst encTL encNat).comp (fst encP encNat))
  have qU : ComputableInPolyTime (fun q : _ × ℕ => q.1.1.2) encQ encL :=
    (snd encT encL).comp ((fst encTL encNat).comp (fst encP encNat))
  have qu : ComputableInPolyTime (fun q : _ × ℕ => q.2) encQ encNat := snd encP encNat
  have hp1 : ComputableInPolyTime (fun q : _ × ℕ => bfsParent q.1.1.1 q.2) encQ encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsParent.comp (qT.prod qu)
  have hp2 : ComputableInPolyTime
      (fun q : _ × ℕ => bfsParent q.1.1.1 (bfsParent q.1.1.1 q.2)) encQ encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsParent.comp (qT.prod hp1)
  have hmap := mapWithInput
    (f := fun p u => (u, if decide (bfsParent p.1.1 u ∈ p.1.2) then bfsParent p.1.1 u
      else bfsParent p.1.1 (bfsParent p.1.1 u)))
    hfilt (qu.prod (ite' (decide_mem qU hp1) hp1 hp2))
  simpa only [twoSplitEdges] using hmap

private theorem computableInPolyTime_twoSplitVertsR :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => twoSplitVertsR p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBfsEntry) (encList encNat)) encUnary) (encList encNat) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encTL := encPair encT encL
  let encP := encPair encTL encUnary
  let encQ := encPair encP encNat
  have hT : ComputableInPolyTime (fun p : _ × ℕ => p.1.1) encP encT :=
    (fst encT encL).comp (fst encTL encUnary)
  have hV : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encP encL :=
    (snd encT encL).comp (fst encTL encUnary)
  have ha : ComputableInPolyTime (fun p : _ × ℕ => p.2) encP encUnary := snd encTL encUnary
  have hdep : ComputableInPolyTime (fun q : _ × ℕ => bfsDepth q.1.1.1 q.2) encQ encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsDepth.comp ((hT.comp (fst encP encNat)).prod (snd encP encNat))
  have hmod2 : ComputableInPolyTime (fun q : _ × ℕ => bfsDepth q.1.1.1 q.2 % 2) encQ encNat := by
    simpa only [Function.comp_def] using binary_mod.comp (hdep.prod (const 2))
  have hevens := filterWithInput
    (test := fun p u => decide (bfsDepth p.1.1 u % 2 = 0)) hV (decide_eq' hmod2 (const 0))
  have hodds := filterWithInput
    (test := fun p u => decide (bfsDepth p.1.1 u % 2 = 1)) hV (decide_eq' hmod2 (const 1))
  have hcond := unary_le' ha ((length encNat).comp hevens)
  have hsortE : ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
        sortByDepth p.1.1 (p.1.2.filter fun u => decide (bfsDepth p.1.1 u % 2 = 0))) encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_sortByDepth.comp (hT.prod hevens)
  have hsortO : ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
        sortByDepth p.1.1 (p.1.2.filter fun u => decide (bfsDepth p.1.1 u % 2 = 1))) encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_sortByDepth.comp (hT.prod hodds)
  have hR0 := listTakeWithInput hsortE ha
  have hVsuba : ComputableInPolyTime (fun p : _ × ℕ => p.1.2.length - p.2) encP encUnary := by
    simpa only [Function.comp_def] using unary_sub.comp (((length encNat).comp hV).prod ha)
  have hB0 := listTakeWithInput hsortO hVsuba
  have hB0' : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ =>
        (sortByDepth q.1.1.1 (q.1.1.2.filter fun u => decide (bfsDepth q.1.1.1 u % 2 = 1))).take
          (q.1.1.2.length - q.1.2))
      (encPair encP encNat) encL := by
    simpa only [Function.comp_def] using hB0.comp (fst encP encNat)
  have hcomp_B0 := filterWithInput
    (test := fun p u => !decide (u ∈ (sortByDepth p.1.1
      (p.1.2.filter fun u => decide (bfsDepth p.1.1 u % 2 = 1))).take (p.1.2.length - p.2)))
    hV (bool_not.comp (decide_mem hB0' (snd encP encNat)))
  simpa only [twoSplitVertsR, Function.comp_def] using ite' hcond hR0 hcomp_B0

private theorem computableInPolyTime_twoSplitVertsB :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => twoSplitVertsB p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBfsEntry) (encList encNat)) encUnary) (encList encNat) := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encTL := encPair encT encL
  let encP := encPair encTL encUnary
  have hV : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encP encL :=
    (snd encT encL).comp (fst encTL encUnary)
  have hR' : ComputableInPolyTime
      (fun q : ((List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × ℕ => twoSplitVertsR q.1.1.1 q.1.1.2 q.1.2)
      (encPair encP encNat) encL := by
    simpa only [Function.comp_def] using computableInPolyTime_twoSplitVertsR.comp (fst encP encNat)
  exact filterWithInput (test := fun p u => !decide (u ∈ twoSplitVertsR p.1.1 p.1.2 p.2)) hV
    (bool_not.comp (decide_mem hR' (snd encP encNat)))

private theorem computableInPolyTime_twoSplitChildB :
    ComputableInPolyTime
      (fun p : (List ((ℕ × ℕ) × ℕ) × List ℕ) × ℕ => twoSplitChildB p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encBfsEntry) (encList encNat)) encNat) encNat := by
  let encT := encList encBfsEntry
  let encL := encList encNat
  let encTL := encPair encT encL
  let encP := encPair encTL encNat
  let encQ := encPair encP encNat
  have hT : ComputableInPolyTime (fun p : _ × ℕ => p.1.1) encP encT :=
    (fst encT encL).comp (fst encTL encNat)
  have hV : ComputableInPolyTime (fun p : _ × ℕ => p.1.2) encP encL :=
    (snd encT encL).comp (fst encTL encNat)
  have hr : ComputableInPolyTime (fun p : _ × ℕ => p.2) encP encNat := snd encTL encNat
  have hdep : ComputableInPolyTime (fun q : _ × ℕ => bfsDepth q.1.1.1 q.2) encQ encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_bfsDepth.comp ((hT.comp (fst encP encNat)).prod (snd encP encNat))
  have hfilt := filterWithInput (test := fun p u => decide (bfsDepth p.1.1 u = 1)) hV
    (decide_eq' hdep (const 1))
  exact listHeadDWithInput hfilt hr

/-- `pbstTwoSplit` is computable in polynomial time (with target size `a` in unary). -/
theorem computableInPolyTime_pbstTwoSplit :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => pbstTwoSplit p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair encVertsEdges (encPair encNat encUnary))
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair (encList encNat) (encList (encPair encNat encNat)))) := by
  let encEdge := encPair encNat encNat
  let encL := encList encNat
  let encT := encList encBfsEntry
  let encNU := encPair encNat encUnary
  let encP := encPair encVertsEdges encNU
  have hVE : ComputableInPolyTime (fun p : _ × _ => p.1) encP encVertsEdges :=
    fst encVertsEdges encNU
  have hr : ComputableInPolyTime (fun p : _ × _ => p.2.1) encP encNat :=
    (fst encNat encUnary).comp (snd encVertsEdges encNU)
  have ha : ComputableInPolyTime (fun p : _ × _ => p.2.2) encP encUnary :=
    (snd encNat encUnary).comp (snd encVertsEdges encNU)
  have htbl : ComputableInPolyTime (fun p : _ × _ => bfsTable p.1.1 p.1.2 p.2.1) encP encT := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsTable.comp (hVE.prod hr)
  have hV : ComputableInPolyTime (fun p : _ × _ => bfsVerts (bfsTable p.1.1 p.1.2 p.2.1))
      encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_bfsVerts.comp htbl
  have hTV := htbl.prod hV
  have hR : ComputableInPolyTime
      (fun p : _ × _ => twoSplitVertsR (bfsTable p.1.1 p.1.2 p.2.1)
        (bfsVerts (bfsTable p.1.1 p.1.2 p.2.1)) p.2.2) encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_twoSplitVertsR.comp (hTV.prod ha)
  have hB : ComputableInPolyTime
      (fun p : _ × _ => twoSplitVertsB (bfsTable p.1.1 p.1.2 p.2.1)
        (bfsVerts (bfsTable p.1.1 p.1.2 p.2.1)) p.2.2) encP encL := by
    simpa only [Function.comp_def] using computableInPolyTime_twoSplitVertsB.comp (hTV.prod ha)
  have hb : ComputableInPolyTime
      (fun p : _ × _ => twoSplitChildB (bfsTable p.1.1 p.1.2 p.2.1)
        (bfsVerts (bfsTable p.1.1 p.1.2 p.2.1)) p.2.1) encP encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_twoSplitChildB.comp (hTV.prod hr)
  have hER : ComputableInPolyTime
      (fun p : _ × _ => twoSplitEdges (bfsTable p.1.1 p.1.2 p.2.1)
        (twoSplitVertsR (bfsTable p.1.1 p.1.2 p.2.1)
          (bfsVerts (bfsTable p.1.1 p.1.2 p.2.1)) p.2.2) p.2.1) encP (encList encEdge) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_twoSplitEdges.comp ((htbl.prod hR).prod hr)
  have hEB : ComputableInPolyTime
      (fun p : _ × _ => twoSplitEdges (bfsTable p.1.1 p.1.2 p.2.1)
        (twoSplitVertsB (bfsTable p.1.1 p.1.2 p.2.1)
          (bfsVerts (bfsTable p.1.1 p.1.2 p.2.1)) p.2.2)
        (twoSplitChildB (bfsTable p.1.1 p.1.2 p.2.1)
          (bfsVerts (bfsTable p.1.1 p.1.2 p.2.1)) p.2.1)) encP (encList encEdge) := by
    simpa only [Function.comp_def] using
      computableInPolyTime_twoSplitEdges.comp ((htbl.prod hB).prod hb)
  exact (hR.prod hER).prod (hB.prod hEB)

private theorem sortByDepth_spec {V : List ℕ} {r : ℕ} {tbl : List ((ℕ × ℕ) × ℕ)}
    (htbl : IsValidBfsTable V r tbl) {U : List ℕ} (hUnd : U.Nodup) (hUV : ∀ u ∈ U, u ∈ V) :
    (sortByDepth tbl U).Nodup ∧
    (∀ u, u ∈ sortByDepth tbl U ↔ u ∈ U) ∧
    (sortByDepth tbl U).length = U.length ∧
    ∀ m u w, u ∈ (sortByDepth tbl U).take m → w ∈ U →
      bfsDepth tbl w < bfsDepth tbl u → w ∈ (sortByDepth tbl U).take m := by
  have hlen_tbl : tbl.length = V.length := by
    have := congrArg List.length htbl.verts_eq; rwa [bfsVerts_length] at this
  have hmem : ∀ u, u ∈ sortByDepth tbl U ↔ u ∈ U := by
    intro u
    simp only [sortByDepth, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, hu, _⟩; exact hu
    · intro hu
      exact ⟨bfsDepth tbl u, hlen_tbl ▸ bfsDepth_lt_length htbl (hUV u hu), hu, rfl⟩
  have hnd : (sortByDepth tbl U).Nodup := by
    rw [sortByDepth, List.nodup_flatMap]
    refine ⟨fun d _ => hUnd.filter _, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hxi hxj
    simp only [List.length_range] at hi hj
    simp only [List.getElem_range, List.mem_filter, decide_eq_true_eq] at hxi hxj
    omega
  have hlen : (sortByDepth tbl U).length = U.length := by
    rw [← List.toFinset_card_of_nodup hnd, ← List.toFinset_card_of_nodup hUnd]
    congr 1; ext u; simp only [List.mem_toFinset, hmem]
  have hmono : ∀ (D : List ℕ), D.Pairwise (· < ·) →
      (D.flatMap fun d => U.filter fun u => decide (bfsDepth tbl u = d)).Pairwise
        (fun x y => bfsDepth tbl x ≤ bfsDepth tbl y) := by
    intro D hD
    induction D with
    | nil => simp
    | cons d tl ih =>
      rw [List.pairwise_cons] at hD
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih hD.2, fun x hx y hy => ?_⟩
      · exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
          have hx := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi)).2
          have hy := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hj)).2
          omega
      · have hx' := of_decide_eq_true (List.mem_filter.mp hx).2
        obtain ⟨d', hd', hy'⟩ := List.mem_flatMap.mp hy
        have hy'' := of_decide_eq_true (List.mem_filter.mp hy').2
        have hlt := hD.1 d' hd'
        omega
  have hpw := hmono (List.range tbl.length) List.pairwise_lt_range
  refine ⟨hnd, hmem, hlen, fun m u w hu hw hlt => ?_⟩
  obtain ⟨j, hj, hu_eq⟩ := List.getElem_of_mem hu
  have hj_lt : j < m := by simp at hj; omega
  have hj_L : j < (sortByDepth tbl U).length := by simp at hj; omega
  have hu_L : (sortByDepth tbl U)[j]'hj_L = u := by simpa [List.getElem_take] using hu_eq
  obtain ⟨i, hi_L, hw_L⟩ := List.getElem_of_mem ((hmem w).mpr hw)
  have hi_lt : i < j := by
    by_contra hge
    by_cases hij : i = j
    · subst hij; rw [hw_L] at hu_L; subst hu_L; omega
    · have hji : j < i := by omega
      have hle : bfsDepth tbl ((sortByDepth tbl U)[j]'hj_L) ≤
          bfsDepth tbl ((sortByDepth tbl U)[i]'hi_L) :=
        List.pairwise_iff_getElem.mp hpw j i hj_L hi_L hji
      rw [hu_L, hw_L] at hle; omega
  have hi_take : i < ((sortByDepth tbl U).take m).length := by simp; omega
  have hEq : ((sortByDepth tbl U).take m)[i]'hi_take = w := by
    simpa [List.getElem_take] using hw_L
  rw [← hEq]
  exact List.getElem_mem hi_take

private theorem twoSplitEdges_spec {D : List (List ℕ)} {V U : List ℕ} {r rootU W : ℕ}
    {tbl : List ((ℕ × ℕ) × ℕ)} (hK : KCenter.IsInstance D) (htbl : IsValidBfsTable V r tbl)
    (hVb : ∀ x ∈ V, x < D.length) (hW : ∀ x ∈ V, x ≠ r → matGet D x (bfsParent tbl x) ≤ W)
    (hUV : ∀ x ∈ U, x ∈ V) (hroot : rootU ∈ U)
    (hstep : ∀ u ∈ U, u ≠ rootU →
      (bfsParent tbl u ∈ U ∧ bfsDepth tbl (bfsParent tbl u) < bfsDepth tbl u) ∨
      (bfsParent tbl u ∉ U ∧ bfsParent tbl (bfsParent tbl u) ∈ U ∧
        bfsDepth tbl (bfsParent tbl (bfsParent tbl u)) < bfsDepth tbl u ∧
        u ≠ r ∧ bfsParent tbl u ≠ r)) :
    (edgeListGraph D U (twoSplitEdges tbl U rootU)).IsTree ∧
    (∀ e ∈ twoSplitEdges tbl U rootU, e.1 ∈ U ∧ e.2 ∈ U ∧ matGet D e.1 e.2 ≤ 2 * W) ∧
    graphBottleneckNat D (edgeListGraph D U (twoSplitEdges tbl U rootU)) ≤ 2 * W := by
  classical
  have hUb : ∀ x ∈ U, x < D.length := fun x hx => hVb x (hUV x hx)
  let r0 : selectedVerts D U := ⟨⟨rootU, hUb rootU hroot⟩, mem_selectedVerts.mpr hroot⟩
  have hpar_mem : ∀ u ∈ U, u ≠ rootU →
      (if decide (bfsParent tbl u ∈ U) then bfsParent tbl u
       else bfsParent tbl (bfsParent tbl u)) ∈ U ∧
      bfsDepth tbl (if decide (bfsParent tbl u ∈ U) then bfsParent tbl u
        else bfsParent tbl (bfsParent tbl u)) < bfsDepth tbl u ∧
      matGet D u (if decide (bfsParent tbl u ∈ U) then bfsParent tbl u
        else bfsParent tbl (bfsParent tbl u)) ≤ 2 * W := by
    intro u hu hne
    rcases hstep u hu hne with ⟨hpU, hdep⟩ | ⟨hpNot, hppU, hdep, hur, hpr⟩
    · simp only [hpU, decide_true, ↓reduceIte]
      have h1 : matGet D u (bfsParent tbl u) ≤ W := by
        by_cases hur : u = r
        · rw [hur, htbl.parent_root, matGet_self hK (hVb r htbl.root_mem)]; exact Nat.zero_le W
        · exact hW u (hUV u hu) hur
      exact ⟨trivial, hdep, by omega⟩
    · simp only [hpNot, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hpV : bfsParent tbl u ∈ V := (htbl.step u (hUV u hu) hur).1
      have hppV : bfsParent tbl (bfsParent tbl u) ∈ V := (htbl.step _ hpV hpr).1
      have h1 := hW u (hUV u hu) hur
      have h2 := hW (bfsParent tbl u) hpV hpr
      have htri := matGet_tri hK (hUb u hu) (hVb _ hpV) (hVb _ hppV)
      exact ⟨hppU, hdep, by omega⟩
  let par : selectedVerts D U → selectedVerts D U := fun x =>
    if hx : x.1.1 = rootU then r0
    else
      have hm := (hpar_mem x.1.1 (mem_selectedVerts.mp x.2) hx).1
      ⟨⟨if decide (bfsParent tbl x.1.1 ∈ U) then bfsParent tbl x.1.1
        else bfsParent tbl (bfsParent tbl x.1.1), hUb _ hm⟩, mem_selectedVerts.mpr hm⟩
  have hT_par : (SimpleGraph.parentGraph par).IsTree :=
    isTree_parentGraph_of_rank_lt r0 par (fun x => bfsDepth tbl x.1.1) (by simp [par, r0])
      (fun x hx => by
        have hne : x.1.1 ≠ rootU := fun h => hx (Subtype.ext (Fin.ext h))
        simp only [par, hne, ↓reduceDIte]
        exact (hpar_mem x.1.1 (mem_selectedVerts.mp x.2) hne).2.1)
  have hG_eq : edgeListGraph D U (twoSplitEdges tbl U rootU) = SimpleGraph.parentGraph par := by
    have hdir : ∀ x y : selectedVerts D U,
        (x.1.1, y.1.1) ∈ twoSplitEdges tbl U rootU ↔ x ≠ y ∧ par x = y := by
      intro x y
      simp only [twoSplitEdges, List.mem_map, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not, Prod.mk.injEq]
      constructor
      · rintro ⟨u, ⟨huU, hne⟩, hux, hy⟩
        have hdep := (hpar_mem u huU hne).2.1
        have hxy : x ≠ y := fun h => by
          have hyx : y.1.1 = u := (congrArg (fun z : selectedVerts D U => z.1.1) h.symm).trans
            hux.symm
          rw [hy, hyx] at hdep; omega
        refine ⟨hxy, Subtype.ext (Fin.ext ?_)⟩
        simp only [par, ← hux, hne, ↓reduceDIte]; exact hy
      · rintro ⟨hne, hpx⟩
        have hxne : x.1.1 ≠ rootU := fun h => hne (by
          have : par x = r0 := by simp only [par, h, ↓reduceDIte]
          rw [← hpx, this]; exact Subtype.ext (Fin.ext h))
        refine ⟨x.1.1, ⟨mem_selectedVerts.mp x.2, hxne⟩, rfl, ?_⟩
        have hv := congrArg (fun z : selectedVerts D U => z.1.1) hpx
        simpa only [par, hxne, ↓reduceDIte] using hv
    ext x y
    rw [edgeListGraph_adj, SimpleGraph.parentGraph_adj]
    simp only [hdir]
    tauto
  have hE_ok : ∀ e ∈ twoSplitEdges tbl U rootU, e.1 ∈ U ∧ e.2 ∈ U ∧ matGet D e.1 e.2 ≤ 2 * W := by
    intro e he
    simp only [twoSplitEdges, List.mem_map, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not] at he
    obtain ⟨u, ⟨huU, hne⟩, rfl⟩ := he
    have hm := hpar_mem u huU hne
    exact ⟨huU, hm.1, hm.2.2⟩
  refine ⟨hG_eq ▸ hT_par, hE_ok, ?_⟩
  rw [graphBottleneckNat_le_iff]
  intro x y hxy
  rw [← matGet_eq_finDist]
  rcases (edgeListGraph_adj.mp hxy).2 with h1 | h2
  · exact (hE_ok _ h1).2.2
  · rw [matGet_symm hK x.1.2 y.1.2]; exact (hE_ok _ h2).2.2

/-- Specification of `pbstTwoSplit`: on any tree `(S, E)` with leaf `r` (unique neighbor `b`) and
target size `1 ≤ a < S.length`, returns two vertex-disjoint spanning trees `((R, ER), (B, EB))`
partitioning `S` with `r ∈ R`, `b ∈ B`, `|R| = a`, `|B| = |S| - a`, and every edge of weight
at most `2 * W`. -/
theorem pbstTwoSplit_spec {D : List (List ℕ)} {S : List ℕ} {E : List (ℕ × ℕ)} {r b a W : ℕ}
    (hK : KCenter.IsInstance D) (hSnd : S.Nodup) (hSb : ∀ v ∈ S, v < D.length)
    (hT : (edgeListGraph D S E).IsTree) (hrS : r ∈ S) (hbS : b ∈ S) (hbr : b ≠ r)
    (hleaf : ∀ u ∈ S, (u ≠ r ∧ ((u, r) ∈ E ∨ (r, u) ∈ E)) ↔ u = b)
    (hW : ∀ e ∈ E, matGet D e.1 e.2 ≤ W)
    (ha1 : 1 ≤ a) (ha2 : a < S.length) :
    let res := pbstTwoSplit S E r a
    res.1.1.Nodup ∧ res.2.1.Nodup ∧
    res.1.1.length = a ∧ res.2.1.length = S.length - a ∧
    (∀ v, v ∈ res.1.1 → v ∈ S) ∧ (∀ v, v ∈ res.2.1 → v ∈ S) ∧
    (∀ v ∈ S, v ∈ res.1.1 ∨ v ∈ res.2.1) ∧ (∀ v, ¬(v ∈ res.1.1 ∧ v ∈ res.2.1)) ∧
    r ∈ res.1.1 ∧ b ∈ res.2.1 ∧
    (edgeListGraph D res.1.1 res.1.2).IsTree ∧
    (edgeListGraph D res.2.1 res.2.2).IsTree ∧
    (∀ e ∈ res.1.2, e.1 ∈ res.1.1 ∧ e.2 ∈ res.1.1 ∧ matGet D e.1 e.2 ≤ 2 * W) ∧
    (∀ e ∈ res.2.2, e.1 ∈ res.2.1 ∧ e.2 ∈ res.2.1 ∧ matGet D e.1 e.2 ≤ 2 * W) := by
  intro res
  let tbl := bfsTable S E r
  let V := bfsVerts tbl
  obtain ⟨htbl, hViff, hVlen, hVedge⟩ := isValidBfsTable_of_isTree hSnd hSb hT hrS
  change IsValidBfsTable V r tbl at htbl
  change ∀ v, v ∈ V ↔ v ∈ S at hViff
  change V.length = S.length at hVlen
  change ∀ v ∈ V, v ≠ r → (v, bfsParent tbl v) ∈ E ∨ (bfsParent tbl v, v) ∈ E at hVedge
  have hVb : ∀ v ∈ V, v < D.length := fun v hv => hSb v ((hViff v).mp hv)
  have hVW : ∀ v ∈ V, v ≠ r → matGet D v (bfsParent tbl v) ≤ W := by
    intro v hv hne
    rcases hVedge v hv hne with h1 | h2
    · exact hW _ h1
    · rw [matGet_symm hK (hVb v hv) (hVb _ (htbl.step v hv hne).1)]; exact hW _ h2
  have hbV : b ∈ V := (hViff b).mpr hbS
  have hdep1_iff : ∀ u ∈ V, bfsDepth tbl u = 1 ↔ u = b := by
    intro u hu
    constructor
    · intro hd1
      have hur : u ≠ r := fun h => by rw [h, htbl.depth_root] at hd1; omega
      have hst := htbl.step u hu hur
      have hpr : bfsParent tbl u = r := (bfsDepth_eq_zero_iff htbl hst.1).mp (by omega)
      exact (hleaf u ((hViff u).mp hu)).mp ⟨hur, hpr ▸ hVedge u hu hur⟩
    · intro hub; subst hub
      have hex_d1 : ∃ u ∈ V, bfsDepth tbl u = 1 := by
        let d := bfsDepth tbl u
        have hdpos : 0 < d := by
          have := (bfsDepth_eq_zero_iff htbl hbV).not.mpr hbr; omega
        refine ⟨(bfsParent tbl)^[d - 1] u, iter_bfsParent_mem htbl hbV (d - 1), ?_⟩
        rw [iter_bfsParent_depth htbl hbV (d - 1)]; omega
      obtain ⟨w, hwV, hwd1⟩ := hex_d1
      have hwr : w ≠ r := fun h => by rw [h, htbl.depth_root] at hwd1; omega
      have hst_w := htbl.step w hwV hwr
      have hpw_r : bfsParent tbl w = r := (bfsDepth_eq_zero_iff htbl hst_w.1).mp (by omega)
      have hwu : w = u := (hleaf w ((hViff w).mp hwV)).mp ⟨hwr, hpw_r ▸ hVedge w hwV hwr⟩
      exact hwu ▸ hwd1
  have hb_eq : twoSplitChildB tbl V r = b := by
    dsimp only [twoSplitChildB]
    have hfl : V.filter (fun u => decide (bfsDepth tbl u = 1)) = [b] := by
      have hnd := htbl.nodup.filter (fun u => decide (bfsDepth tbl u = 1))
      have hm : ∀ u, u ∈ V.filter (fun u => decide (bfsDepth tbl u = 1)) ↔ u = b := fun u => by
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => (hdep1_iff u h.1).mp h.2, fun h => h ▸ ⟨hbV, (hdep1_iff b hbV).mpr rfl⟩⟩
      cases h : V.filter fun u => decide (bfsDepth tbl u = 1) with
      | nil => have := (hm b).mpr rfl; rw [h] at this; simp at this
      | cons x xs =>
        have hx : x = b := (hm x).mp (h ▸ List.mem_cons_self)
        subst hx
        cases xs with
        | nil => rfl
        | cons y _ =>
          have hy : y = x := (hm y).mp (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          rw [h, List.nodup_cons] at hnd; exact absurd (hy ▸ List.mem_cons_self) hnd.1
    rw [hfl, List.headD_cons]
  let evens := V.filter fun u => decide (bfsDepth tbl u % 2 = 0)
  let odds := V.filter fun u => decide (bfsDepth tbl u % 2 = 1)
  have hev_nd : evens.Nodup := htbl.nodup.filter _
  have hod_nd : odds.Nodup := htbl.nodup.filter _
  have hev_sub : ∀ u ∈ evens, u ∈ V := fun u hu => (List.mem_filter.mp hu).1
  have hod_sub : ∀ u ∈ odds, u ∈ V := fun u hu => (List.mem_filter.mp hu).1
  have hEO_sum : evens.length + odds.length = V.length := by
    rw [← List.toFinset_card_of_nodup hev_nd, ← List.toFinset_card_of_nodup hod_nd,
      ← List.toFinset_card_of_nodup htbl.nodup, ← Finset.card_union_of_disjoint]
    · congr 1; ext u
      simp only [Finset.mem_union, List.mem_toFinset, evens, odds, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hm : bfsDepth tbl u % 2 = 0
        · exact Or.inl ⟨h, hm⟩
        · exact Or.inr ⟨h, by omega⟩
    · rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [List.mem_toFinset, evens, odds, List.mem_filter, decide_eq_true_eq] at h1 h2
      omega
  obtain ⟨hSE_nd, hSE_mem, hSE_len, hSE_down⟩ := sortByDepth_spec htbl hev_nd hev_sub
  obtain ⟨hSO_nd, hSO_mem, hSO_len, hSO_down⟩ := sortByDepth_spec htbl hod_nd hod_sub
  have hr_ev : r ∈ evens := List.mem_filter.mpr ⟨htbl.root_mem, by simp [htbl.depth_root]⟩
  have hb_od : b ∈ odds := List.mem_filter.mpr ⟨hbV, by simp [(hdep1_iff b hbV).mpr rfl]⟩
  let R := twoSplitVertsR tbl V a
  let B := twoSplitVertsB tbl V a
  have hres_eq : res = ((R, twoSplitEdges tbl R r), (B, twoSplitEdges tbl B b)) := by
    simp only [res, pbstTwoSplit, tbl, V, R, B, hb_eq]
  rw [hres_eq]
  by_cases haE : a ≤ evens.length
  · have hR_eq : R = (sortByDepth tbl evens).take a := by
      simp only [R, twoSplitVertsR, evens, decide_eq_true haE, ↓reduceIte]
    have hRnd : R.Nodup := hR_eq ▸ hSE_nd.take
    have hBnd : B.Nodup := htbl.nodup.filter _
    have hRlen : R.length = a := by rw [hR_eq, List.length_take, hSE_len]; omega
    have hR_ev : ∀ u ∈ R, u ∈ evens := fun u hu =>
      (hSE_mem u).mp (List.mem_of_mem_take (hR_eq ▸ hu))
    have hRV : ∀ u ∈ R, u ∈ V := fun u hu => hev_sub u (hR_ev u hu)
    have hBV : ∀ u ∈ B, u ∈ V := fun u hu => (List.mem_filter.mp hu).1
    have hBlen : B.length = S.length - a := by
      rw [← hVlen]
      have hsum : R.length + B.length = V.length := by
        rw [← List.toFinset_card_of_nodup hRnd, ← List.toFinset_card_of_nodup hBnd,
          ← List.toFinset_card_of_nodup htbl.nodup, ← Finset.card_union_of_disjoint]
        · congr 1; ext u
          simp only [Finset.mem_union, List.mem_toFinset, B, twoSplitVertsB, List.mem_filter,
            Bool.not_eq_true', decide_eq_false_iff_not]
          exact ⟨fun h => h.elim (hRV u) And.left, fun h => by tauto⟩
        · rw [Finset.disjoint_left]; intro u h1 h2
          simp only [List.mem_toFinset, B, twoSplitVertsB, List.mem_filter, Bool.not_eq_true',
            decide_eq_false_iff_not] at h1 h2
          exact h2.2 h1
      omega
    have hrR : r ∈ R := by
      have hne : R ≠ [] := fun h => by rw [h] at hRlen; simp at hRlen; omega
      obtain ⟨u, _, hu⟩ := List.exists_cons_of_ne_nil hne
      have huR : u ∈ R := hu ▸ List.mem_cons_self
      by_cases hur : u = r
      · exact hur ▸ huR
      · have hdpos : 0 < bfsDepth tbl u := by
          have := (bfsDepth_eq_zero_iff htbl (hRV u huR)).not.mpr hur; omega
        rw [hR_eq]; exact hSE_down a u r (hR_eq ▸ huR) hr_ev (by rw [htbl.depth_root]; exact hdpos)
    have hbB : b ∈ B := by
      refine List.mem_filter.mpr ⟨hbV, ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hbR
      have h1 := of_decide_eq_true (List.mem_filter.mp (hR_ev b hbR)).2
      have h2 := (hdep1_iff b hbV).mpr rfl
      omega
    have hRtree := twoSplitEdges_spec hK htbl hVb hVW hRV hrR (fun u hu hur => by
      have hdu_ev : bfsDepth tbl u % 2 = 0 := of_decide_eq_true (List.mem_filter.mp (hR_ev u hu)).2
      have hdu_pos : 0 < bfsDepth tbl u := by
        have := (bfsDepth_eq_zero_iff htbl (hRV u hu)).not.mpr hur; omega
      have hst1 := htbl.step u (hRV u hu) hur
      have hp_od : bfsDepth tbl (bfsParent tbl u) % 2 = 1 := by omega
      have hp_not_R : bfsParent tbl u ∉ R := fun h => by
        have := of_decide_eq_true (List.mem_filter.mp (hR_ev _ h)).2; omega
      have hpr : bfsParent tbl u ≠ r := fun h => by rw [h, htbl.depth_root] at hp_od; omega
      have hst2 := htbl.step _ hst1.1 hpr
      have hpp_ev : bfsParent tbl (bfsParent tbl u) ∈ evens :=
        List.mem_filter.mpr ⟨hst2.1, decide_eq_true (by omega)⟩
      right
      exact ⟨hp_not_R, hR_eq.symm ▸ hSE_down a u _ (hR_eq ▸ hu) hpp_ev (by omega),
        by omega, hur, hpr⟩)
    have hBtree := twoSplitEdges_spec hK htbl hVb hVW hBV hbB (fun u hu hub => by
      have huV := hBV u hu
      have hur : u ≠ r := fun h => by
        have hnot := (List.mem_filter.mp hu).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnot
        exact hnot (h ▸ hrR)
      have hst1 := htbl.step u huV hur
      by_cases hpB : bfsParent tbl u ∈ B
      · exact Or.inl ⟨hpB, by omega⟩
      · have hpR : bfsParent tbl u ∈ R := by
          by_contra hnr
          exact hpB (List.mem_filter.mpr
            ⟨hst1.1, by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hnr⟩)
        have hdp_ev : bfsDepth tbl (bfsParent tbl u) % 2 = 0 :=
          of_decide_eq_true (List.mem_filter.mp (hR_ev _ hpR)).2
        have hdu_ne1 : bfsDepth tbl u ≠ 1 := fun h => hub ((hdep1_iff u huV).mp h)
        have hpr : bfsParent tbl u ≠ r := fun h => by rw [h, htbl.depth_root] at hst1; omega
        have hst2 := htbl.step _ hst1.1 hpr
        have hpp_not_R : bfsParent tbl (bfsParent tbl u) ∉ R := fun h => by
          have := of_decide_eq_true (List.mem_filter.mp (hR_ev _ h)).2; omega
        have hppB : bfsParent tbl (bfsParent tbl u) ∈ B :=
          List.mem_filter.mpr
            ⟨hst2.1, by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hpp_not_R⟩
        exact Or.inr ⟨hpB, hppB, by omega, hur, hpr⟩)
    refine ⟨hRnd, hBnd, hRlen, hBlen, fun v hv => (hViff v).mp (hRV v hv),
      fun v hv => (hViff v).mp (hBV v hv), fun v hv => ?_, fun v hv => ?_,
      hrR, hbB, hRtree.1, hBtree.1, hRtree.2.1, hBtree.2.1⟩
    · by_cases hvR : v ∈ R
      · exact Or.inl hvR
      · exact Or.inr (List.mem_filter.mpr
          ⟨(hViff v).mpr hv, by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hvR⟩)
    · have hnot := (List.mem_filter.mp hv.2).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnot
      exact hnot hv.1
  · let B0 := (sortByDepth tbl odds).take (V.length - a)
    have hR_eq : R = V.filter fun u => !decide (u ∈ B0) := by
      simp only [R, twoSplitVertsR, evens, odds, decide_eq_false haE, Bool.false_eq_true,
        ↓reduceIte, B0]
    have hB0_nd : B0.Nodup := hSO_nd.take
    have hB0_od : ∀ u ∈ B0, u ∈ odds := fun u hu => (hSO_mem u).mp (List.mem_of_mem_take hu)
    have hB0_V : ∀ u ∈ B0, u ∈ V := fun u hu => hod_sub u (hB0_od u hu)
    have hB_iff : ∀ u, u ∈ B ↔ u ∈ B0 := fun u => by
      dsimp only [B, twoSplitVertsB]
      have hR_eq' : twoSplitVertsR tbl V a = V.filter fun u => !decide (u ∈ B0) := hR_eq
      rw [hR_eq']
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨fun ⟨huV, hnot⟩ => by by_contra h; exact hnot ⟨huV, h⟩,
        fun h => ⟨hB0_V u h, fun h2 => h2.2 h⟩⟩
    have hBnd : B.Nodup := htbl.nodup.filter _
    have hRnd : R.Nodup := hR_eq ▸ htbl.nodup.filter _
    have hBlen : B.length = S.length - a := by
      have h1 : B.length = B0.length := by
        rw [← List.toFinset_card_of_nodup hBnd, ← List.toFinset_card_of_nodup hB0_nd]
        congr 1; ext u; simp only [List.mem_toFinset, hB_iff]
      rw [h1, List.length_take, hSO_len]; omega
    have hB_od : ∀ u ∈ B, u ∈ odds := fun u hu => hB0_od u ((hB_iff u).mp hu)
    have hBV : ∀ u ∈ B, u ∈ V := fun u hu => (List.mem_filter.mp hu).1
    have hRV : ∀ u ∈ R, u ∈ V := fun u hu => (List.mem_filter.mp (hR_eq ▸ hu)).1
    have hRlen : R.length = a := by
      have hsum : B.length + R.length = V.length := by
        rw [← List.toFinset_card_of_nodup hBnd, ← List.toFinset_card_of_nodup hRnd,
          ← List.toFinset_card_of_nodup htbl.nodup, ← Finset.card_union_of_disjoint]
        · congr 1; ext u
          simp only [Finset.mem_union, List.mem_toFinset, B, twoSplitVertsB, List.mem_filter,
            Bool.not_eq_true', decide_eq_false_iff_not]
          exact ⟨fun h => h.elim And.left (hRV u), fun h => by tauto⟩
        · rw [Finset.disjoint_left]; intro u h1 h2
          simp only [List.mem_toFinset, B, twoSplitVertsB, List.mem_filter, Bool.not_eq_true',
            decide_eq_false_iff_not] at h1 h2
          exact h1.2 h2
      omega
    have hbB : b ∈ B := by
      rw [hB_iff]
      have hB0len : B0.length = S.length - a := by
        rw [List.length_take, hSO_len]; omega
      have hne : B0 ≠ [] := fun h => by rw [h] at hB0len; simp at hB0len; omega
      obtain ⟨u, _, hu⟩ := List.exists_cons_of_ne_nil hne
      have huB0 : u ∈ B0 := hu ▸ List.mem_cons_self
      by_cases hub : u = b
      · exact hub ▸ huB0
      · have hdu_od : bfsDepth tbl u % 2 = 1 :=
          of_decide_eq_true (List.mem_filter.mp (hB0_od u huB0)).2
        have hdu_ne1 : bfsDepth tbl u ≠ 1 := fun h => hub ((hdep1_iff u (hB0_V u huB0)).mp h)
        have hdb : bfsDepth tbl b = 1 := (hdep1_iff b hbV).mpr rfl
        exact hSO_down (V.length - a) u b huB0 hb_od (by omega)
    have hrR : r ∈ R := by
      rw [hR_eq]
      refine List.mem_filter.mpr ⟨htbl.root_mem, ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hrB0
      have h1 := of_decide_eq_true (List.mem_filter.mp (hB0_od r hrB0)).2
      rw [htbl.depth_root] at h1; omega
    have hBtree := twoSplitEdges_spec hK htbl hVb hVW hBV hbB (fun u hu hub => by
      have hdu_od : bfsDepth tbl u % 2 = 1 := of_decide_eq_true (List.mem_filter.mp (hB_od u hu)).2
      have hdu_ne1 : bfsDepth tbl u ≠ 1 := fun h => hub ((hdep1_iff u (hBV u hu)).mp h)
      have hur : u ≠ r := fun h => by rw [h, htbl.depth_root] at hdu_od; omega
      have hst1 := htbl.step u (hBV u hu) hur
      have hp_not_B : bfsParent tbl u ∉ B := fun h => by
        have := of_decide_eq_true (List.mem_filter.mp (hB_od _ h)).2; omega
      have hpr : bfsParent tbl u ≠ r := fun h => by rw [h, htbl.depth_root] at hst1; omega
      have hst2 := htbl.step _ hst1.1 hpr
      have hpp_od : bfsParent tbl (bfsParent tbl u) ∈ odds :=
        List.mem_filter.mpr ⟨hst2.1, decide_eq_true (by omega)⟩
      right
      exact ⟨hp_not_B, (hB_iff _).mpr (hSO_down (V.length - a) u _ ((hB_iff u).mp hu) hpp_od
        (by omega)), by omega, hur, hpr⟩)
    have hRtree := twoSplitEdges_spec hK htbl hVb hVW hRV hrR (fun u hu hur => by
      have huV := hRV u hu
      have hst1 := htbl.step u huV hur
      by_cases hpR : bfsParent tbl u ∈ R
      · exact Or.inl ⟨hpR, by omega⟩
      · have hpB : bfsParent tbl u ∈ B :=
          List.mem_filter.mpr
            ⟨hst1.1, by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hpR⟩
        have hdp_od : bfsDepth tbl (bfsParent tbl u) % 2 = 1 :=
          of_decide_eq_true (List.mem_filter.mp (hB_od _ hpB)).2
        have hpr : bfsParent tbl u ≠ r := fun h => by rw [h, htbl.depth_root] at hdp_od; omega
        have hst2 := htbl.step _ hst1.1 hpr
        have hpp_not_B : bfsParent tbl (bfsParent tbl u) ∉ B := fun h => by
          have := of_decide_eq_true (List.mem_filter.mp (hB_od _ h)).2; omega
        have hppR : bfsParent tbl (bfsParent tbl u) ∈ R := by
          rw [hR_eq]
          exact List.mem_filter.mpr ⟨hst2.1, by
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            exact fun h => hpp_not_B ((hB_iff _).mpr h)⟩
        exact Or.inr ⟨hpR, hppR, by omega, hur, hpr⟩)
    refine ⟨hRnd, hBnd, hRlen, hBlen, fun v hv => (hViff v).mp (hRV v hv),
      fun v hv => (hViff v).mp (hBV v hv), fun v hv => ?_, fun v hv => ?_,
      hrR, hbB, hRtree.1, hBtree.1, hRtree.2.1, hBtree.2.1⟩
    · by_cases hvR : v ∈ R
      · exact Or.inl hvR
      · exact Or.inr (List.mem_filter.mpr
          ⟨(hViff v).mpr hv, by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hvR⟩)
    · have hnot := (List.mem_filter.mp hv.2).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnot
      exact hnot hv.1

end Papers.arxiv_2111_05780

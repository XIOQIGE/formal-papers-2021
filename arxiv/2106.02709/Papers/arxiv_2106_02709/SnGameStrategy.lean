module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaš Šemrl, "Domain Range Semigroups and
   Finite Representations", arXiv:2106.02709, https://arxiv.org/abs/2106.02709. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02709.SnClusters

/-!
# Eloise's One-Step Preservation Strategy on `S_n`

One-step response strategy showing that every valid `ClusterState n` with slack `k + 1` responds
to any move of Abelard in `Γ_(k+1)(S_n)` with a valid extension of slack `k` (Section 5,
`lem:ws`, `main.tex:377-471` of Jaš Šemrl, *Domain Range Semigroups and Finite Representations*,
`arXiv:2106.02709`).

## Main results

* `Papers.arxiv_2106_02709.ClusterState.canSurvive_of_valid_abSlack`: every valid cluster state
  with slack `k` survives `k` rounds of the finite representation game.
-/

public section

namespace Papers.arxiv_2106_02709

namespace ClusterState

/-! ### Eloise's One-Step Preservation Theorem on Valid `ClusterState`s -/

private theorem respond_step {n : ℕ} {C : ClusterState n} (hV : C.Valid) {k : ℕ}
    (hs : C.abSlack (k + 1)) (mv : AbelardMove C.toNetwork) :
    ∃ (c : EloiseChoice mv) (C' : ClusterState n),
      (applyChoice mv c).Extends C'.toNetwork ∧ C'.Valid ∧ C'.abSlack k := by
  have hslack_down : C.abSlack k :=
    abSlack_step hs le_rfl rfl rfl rfl (fun _ h ↦ .inl h)
  cases mv with
  | domRan x y a ha =>
    have hdr := edgeTop_dom_ran ha
    refine ⟨(), C, ?_, hV, hslack_down⟩
    exact extends_of_addTopSame (extends_of_addTopSame (Network.Extends.refl _)
      (fun _ ↦ hdr.1)) (fun _ ↦ hdr.2)
  | compDom x y z a b ha hab =>
    have hne0 : drComp a b ≠ .zero := fun h ↦ edgeTop_ne_zero (h ▸ hab)
    have hdom_eq : drDom b = drRan a := (snComp_dr_of_ne_zero hne0).2.2.symm
    refine ⟨(), C, ?_, hV, hslack_down⟩
    exact extends_of_addTopSame (Network.Extends.refl _)
      (fun _ ↦ hdom_eq.symm ▸ (edgeTop_dom_ran ha).2)
  | comp x y z a b ha hb =>
    refine ⟨none, C, ?_, hV, hslack_down⟩
    exact extends_of_addTopSame (Network.Extends.refl _) (fun _ ↦ edgeTop_comp hV ha hb)
  | dom x a hdom =>
    change Fin C.size at x
    have hloop : drDom a ∈ C.edgeTop x x := hdom
    cases a with
    | zero => exact (edgeTop_ne_zero hloop).elim
    | domD =>
      exact ⟨some x, C, extends_of_addTopSame (Network.Extends.refl _) (fun _ ↦ hloop),
        hV, hslack_down⟩
    | ranR =>
      exact ⟨some x, C, extends_of_addTopSame (Network.Extends.refl _) (fun _ ↦ hloop),
        hV, hslack_down⟩
    | m i =>
      exact ⟨some x, C, extends_of_addTopSame (Network.Extends.refl _) (fun _ ↦ hloop),
        hV, hslack_down⟩
    | eps i =>
      exact ⟨some x, C, extends_of_addTopSame (Network.Extends.refl _) (fun _ ↦ hloop),
        hV, hslack_down⟩
    | cd i =>
      have hx : ∃ cid, C.sort x = .nodeM i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, j, cid, hx, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact ⟨cid, hx⟩
        · exact (hneq rfl).elim
      obtain ⟨cid, hsort⟩ := hx
      exact ⟨some x, C,
        extends_of_addTopSame (Network.Extends.refl _) (fun _ ↦ edgeTop_cd_of_sortM hsort hsort),
        hV, hslack_down⟩
    | c i =>
      have hx : ∃ cid, C.sort x = .nodeM i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, j, cid, hx, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact ⟨cid, hx⟩
        · exact (hneq rfl).elim
      obtain ⟨cid, hsort⟩ := hx
      obtain ⟨y, hy⟩ := hV.hasE x i cid hsort
      exact ⟨some y, C, extends_of_addTopSame (Network.Extends.refl _)
        (fun _ ↦ .inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hsort, hy, rfl⟩)))))),
        hV, hslack_down⟩
    | d i =>
      have hx : ∃ cid, C.sort x = .nodeE i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, j, cid, hx, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact (hneq rfl).elim
        · exact ⟨cid, hx⟩
      obtain ⟨cid, hsort⟩ := hx
      obtain ⟨y, hy⟩ := hV.hasM x i cid hsort
      exact ⟨some y, C, extends_of_addTopSame (Network.Extends.refl _)
        (fun _ ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hsort, hy, rfl⟩))))))),
        hV, hslack_down⟩
    | a i =>
      have hx : C.sort x = .nodeD := by
        rcases hloop with ⟨_, hx, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact hx
        · exact (hneq rfl).elim
      let C' := C.addFreshCluster i false (some x) none true false
      have hV' : C'.Valid := addFreshCluster_valid hV (fun _ _ _ _ _ hr ↦ by cases hr)
      have hExt : (C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.a i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster (show C.size + 1 ≤ C.size + 2 by omega) rfl rfl rfl
            (addFreshCluster_oldEdgeTop_mono C i false (some x) none true false))
          (x.castAdd 2) ⟨C.size, show C.size < C.size + 2 by omega⟩ rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C', hx],
            by simp [C'],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (show C.size ≤ C.size + 2 by omega) rfl rfl rfl
        (fun _ hmem ↦ addFreshCluster_oldEdgeTop_step hV i false (some x) none true false
          (fun _ _ _ hr _ _ ↦ by cases hr) C.botX C.botY hmem)
      exact ⟨none, C', hExt, hV', hslack'⟩
    | acd i =>
      have hx : C.sort x = .nodeD := by
        rcases hloop with ⟨_, hx, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact hx
        · exact (hneq rfl).elim
      let C' := C.addFreshCluster i false (some x) none false false
      have hV' : C'.Valid := addFreshCluster_valid hV (fun _ _ _ _ _ hr ↦ by cases hr)
      have hExt : (C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.acd i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster (show C.size + 1 ≤ C.size + 2 by omega) rfl rfl rfl
            (addFreshCluster_oldEdgeTop_mono C i false (some x) none false false))
          (x.castAdd 2) ⟨C.size, show C.size < C.size + 2 by omega⟩ rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C', hx],
            by simp [C'],
            .inl ⟨rfl, by simp [C']⟩⟩))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (show C.size ≤ C.size + 2 by omega) rfl rfl rfl
        (fun _ hmem ↦ addFreshCluster_oldEdgeTop_step hV i false (some x) none false false
          (fun _ _ _ hr _ _ ↦ by cases hr) C.botX C.botY hmem)
      exact ⟨none, C', hExt, hV', hslack'⟩
    | ac i =>
      have hx : C.sort x = .nodeD := by
        rcases hloop with ⟨_, hx, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact hx
        · exact (hneq rfl).elim
      let C' := C.addFreshCluster i true (some x) none false false
      have hV' : C'.Valid := addFreshCluster_valid hV (fun _ _ _ _ _ hr ↦ by cases hr)
      have hExt : (C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.ac i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster (show C.size + 1 ≤ C.size + 2 by omega) rfl rfl rfl
            (addFreshCluster_oldEdgeTop_mono C i true (some x) none false false))
          (x.castAdd 2) ⟨C.size, show C.size < C.size + 2 by omega⟩ rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C', hx],
            by simp [C'],
            by simp [C'], rfl⟩)))))))
      have hslack' : C'.abSlack k := abSlack_step hs (show C.size ≤ C.size + 2 by omega) rfl rfl rfl
        (fun _ hmem ↦ addFreshCluster_oldEdgeTop_step hV i true (some x) none false false
          (fun _ _ _ hr _ _ ↦ by cases hr) C.botX C.botY hmem)
      exact ⟨none, C', hExt, hV', hslack'⟩
    | b i =>
      have hx : ∃ cid, C.sort x = .nodeM i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, j, cid, hx, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact ⟨cid, hx⟩
        · exact (hneq rfl).elim
      obtain ⟨cid, hsort⟩ := hx
      let C' := C.addFreshR (some (i, cid, some x)) none
      have hV' : C'.Valid := addFreshR_valid hV (fun _ _ _ h ↦ by
        cases h; exact ⟨hV.cid_sortM x i cid hsort, fun _ h' ↦ by cases h'; exact hsort⟩)
      have hExt : (C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.b i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster le_rfl rfl rfl rfl
            (fun u v ↦ (addFreshR_oldEdgeTop C _ _ u v).symm.subset))
          x.castSucc (Fin.last C.size) rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C', hsort],
            by simp [C'],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addFreshR_oldEdgeTop C _ _ C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
    | cdb i =>
      have hx : ∃ cid, C.sort x = .nodeM i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, j, cid, hx, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact ⟨cid, hx⟩
        · exact (hneq rfl).elim
      obtain ⟨cid, hsort⟩ := hx
      let C' := C.addFreshR (some (i, cid, none)) none
      have hV' : C'.Valid := addFreshR_valid hV (fun _ _ _ h ↦ by
        cases h; exact ⟨hV.cid_sortM x i cid hsort, fun _ h' ↦ by cases h'⟩)
      have hExt : (C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.cdb i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster le_rfl rfl rfl rfl
            (fun u v ↦ (addFreshR_oldEdgeTop C _ _ u v).symm.subset))
          x.castSucc (Fin.last C.size) rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C', hsort],
            by simp [C'],
            .inl ⟨rfl, by simp [C']⟩⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addFreshR_oldEdgeTop C _ _ C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
    | db i =>
      have hx : ∃ cid, C.sort x = .nodeE i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, j, cid, hx, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact (hneq rfl).elim
        · exact ⟨cid, hx⟩
      obtain ⟨cid, hsort⟩ := hx
      let C' := C.addFreshR (some (i, cid, none)) none
      have hV' : C'.Valid := addFreshR_valid hV (fun _ _ _ h ↦ by
        cases h; exact ⟨hV.cid_sortE x i cid hsort, fun _ h' ↦ by cases h'⟩)
      have hExt : (C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.db i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster le_rfl rfl rfl rfl
            (fun u v ↦ (addFreshR_oldEdgeTop C _ _ u v).symm.subset))
          x.castSucc (Fin.last C.size) rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C', hsort],
            by simp [C'],
            by simp [C'], rfl⟩)))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addFreshR_oldEdgeTop C _ _ C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
    | ab j =>
      have hx : C.sort x = .nodeD := by
        rcases hloop with ⟨_, hx, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact hx
        · exact (hneq rfl).elim
      let C' := C.addFreshR none (some (x, j))
      have hV' : C'.Valid := addFreshR_valid hV (fun _ _ _ h ↦ by cases h)
      have hExt : (C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.ab j)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster le_rfl rfl rfl rfl
            (fun u v ↦ (addFreshR_oldEdgeTop C _ _ u v).symm.subset))
          x.castSucc (Fin.last C.size) rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
            ⟨by simp [C', hx],
             by simp [C'], j, rfl,
             by simp [C']⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addFreshR_oldEdgeTop C _ _ C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
  | ran y a hran =>
    change Fin C.size at y
    have hloop : drRan a ∈ C.edgeTop y y := hran
    cases a with
    | zero => exact (edgeTop_ne_zero hloop).elim
    | domD =>
      exact ⟨some y, C, extends_of_addTopSame (Network.Extends.refl _) (fun _ ↦ hloop),
        hV, hslack_down⟩
    | ranR =>
      exact ⟨some y, C, extends_of_addTopSame (Network.Extends.refl _) (fun _ ↦ hloop),
        hV, hslack_down⟩
    | m i =>
      exact ⟨some y, C, extends_of_addTopSame (Network.Extends.refl _) (fun _ ↦ hloop),
        hV, hslack_down⟩
    | eps i =>
      exact ⟨some y, C, extends_of_addTopSame (Network.Extends.refl _) (fun _ ↦ hloop),
        hV, hslack_down⟩
    | cd i =>
      have hy : ∃ cid, C.sort y = .nodeM i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, j, cid, hy, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact ⟨cid, hy⟩
        · exact (hneq rfl).elim
      obtain ⟨cid, hsort⟩ := hy
      exact ⟨some y, C,
        extends_of_addTopSame (Network.Extends.refl _) (fun _ ↦ edgeTop_cd_of_sortM hsort hsort),
        hV, hslack_down⟩
    | c i =>
      have hy : ∃ cid, C.sort y = .nodeE i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, j, cid, hy, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact (hneq rfl).elim
        · exact ⟨cid, hy⟩
      obtain ⟨cid, hsort⟩ := hy
      obtain ⟨x, hx⟩ := hV.hasM y i cid hsort
      exact ⟨some x, C, extends_of_addTopSame (Network.Extends.refl _)
        (fun _ ↦ .inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hx, hsort, rfl⟩)))))),
        hV, hslack_down⟩
    | d i =>
      have hy : ∃ cid, C.sort y = .nodeM i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, j, cid, hy, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact ⟨cid, hy⟩
        · exact (hneq rfl).elim
      obtain ⟨cid, hsort⟩ := hy
      obtain ⟨x, hx⟩ := hV.hasE y i cid hsort
      exact ⟨some x, C, extends_of_addTopSame (Network.Extends.refl _)
        (fun _ ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hx, hsort, rfl⟩))))))),
        hV, hslack_down⟩
    | a i =>
      have hy : ∃ cid, C.sort y = .nodeM i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, j, cid, hy, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact ⟨cid, hy⟩
        · exact (hneq rfl).elim
      obtain ⟨cid, hsort⟩ := hy
      let C' := C.addFreshD (some (i, cid, some y)) none
      have hV' : C'.Valid := addFreshD_valid hV (fun _ _ _ h ↦ by
        cases h; exact ⟨hV.cid_sortM y i cid hsort, fun _ h' ↦ by cases h'; exact hsort⟩)
      have hExt : (C.toNetwork.addNode.addTopSame (Fin.last C.size) y.castSucc (Sn.a i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster le_rfl rfl rfl rfl
            (fun u v ↦ (addFreshD_oldEdgeTop C _ _ u v).symm.subset))
          (Fin.last C.size) y.castSucc rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C'],
            by simp [C', hsort],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addFreshD_oldEdgeTop C _ _ C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
    | acd i =>
      have hy : ∃ cid, C.sort y = .nodeM i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, j, cid, hy, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact ⟨cid, hy⟩
        · exact (hneq rfl).elim
      obtain ⟨cid, hsort⟩ := hy
      let C' := C.addFreshD (some (i, cid, none)) none
      have hV' : C'.Valid := addFreshD_valid hV (fun _ _ _ h ↦ by
        cases h; exact ⟨hV.cid_sortM y i cid hsort, fun _ h' ↦ by cases h'⟩)
      have hExt : (C.toNetwork.addNode.addTopSame (Fin.last C.size) y.castSucc (Sn.acd i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster le_rfl rfl rfl rfl
            (fun u v ↦ (addFreshD_oldEdgeTop C _ _ u v).symm.subset))
          (Fin.last C.size) y.castSucc rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C'],
            by simp [C', hsort],
            .inl ⟨rfl, by simp [C']⟩⟩))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addFreshD_oldEdgeTop C _ _ C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
    | ac i =>
      have hy : ∃ cid, C.sort y = .nodeE i cid := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, j, cid, hy, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact (hneq rfl).elim
        · exact ⟨cid, hy⟩
      obtain ⟨cid, hsort⟩ := hy
      let C' := C.addFreshD (some (i, cid, none)) none
      have hV' : C'.Valid := addFreshD_valid hV (fun _ _ _ h ↦ by
        cases h; exact ⟨hV.cid_sortE y i cid hsort, fun _ h' ↦ by cases h'⟩)
      have hExt : (C.toNetwork.addNode.addTopSame (Fin.last C.size) y.castSucc (Sn.ac i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster le_rfl rfl rfl rfl
            (fun u v ↦ (addFreshD_oldEdgeTop C _ _ u v).symm.subset))
          (Fin.last C.size) y.castSucc rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C'],
            by simp [C', hsort],
            by simp [C'], rfl⟩)))))))
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addFreshD_oldEdgeTop C _ _ C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
    | b i =>
      have hy : C.sort y = .nodeR := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, hy, _⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact hy
        · exact (hneq rfl).elim
      let C' := C.addFreshCluster i false none (some y) false true
      have hV' : C'.Valid := addFreshCluster_valid hV (fun _ _ _ _ hd _ ↦ by cases hd)
      have hExt : (C.toNetwork.addNode.addTopSame (Fin.last C.size) y.castSucc (Sn.b i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster (show C.size + 1 ≤ C.size + 2 by omega) rfl rfl rfl
            (addFreshCluster_oldEdgeTop_mono C i false none (some y) false true))
          ⟨C.size, show C.size < C.size + 2 by omega⟩ (y.castAdd 2) rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C'],
            by simp [C', hy],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (show C.size ≤ C.size + 2 by omega) rfl rfl rfl
        (fun _ hmem ↦ addFreshCluster_oldEdgeTop_step hV i false none (some y) false true
          (fun _ _ hd _ _ _ ↦ by cases hd) C.botX C.botY hmem)
      exact ⟨none, C', hExt, hV', hslack'⟩
    | cdb i =>
      have hy : C.sort y = .nodeR := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, hy, _⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact hy
        · exact (hneq rfl).elim
      let C' := C.addFreshCluster i false none (some y) false false
      have hV' : C'.Valid := addFreshCluster_valid hV (fun _ _ _ _ hd _ ↦ by cases hd)
      have hExt : (C.toNetwork.addNode.addTopSame (Fin.last C.size) y.castSucc (Sn.cdb i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster (show C.size + 1 ≤ C.size + 2 by omega) rfl rfl rfl
            (addFreshCluster_oldEdgeTop_mono C i false none (some y) false false))
          ⟨C.size, show C.size < C.size + 2 by omega⟩ (y.castAdd 2) rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C'],
            by simp [C', hy],
            .inl ⟨rfl, by simp [C']⟩⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (show C.size ≤ C.size + 2 by omega) rfl rfl rfl
        (fun _ hmem ↦ addFreshCluster_oldEdgeTop_step hV i false none (some y) false false
          (fun _ _ hd _ _ _ ↦ by cases hd) C.botX C.botY hmem)
      exact ⟨none, C', hExt, hV', hslack'⟩
    | db i =>
      have hy : C.sort y = .nodeR := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, hy, _⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact hy
        · exact (hneq rfl).elim
      let C' := C.addFreshCluster i true none (some y) false false
      have hV' : C'.Valid := addFreshCluster_valid hV (fun _ _ _ _ hd _ ↦ by cases hd)
      have hExt : (C.toNetwork.addNode.addTopSame (Fin.last C.size) y.castSucc (Sn.db i)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster (show C.size + 1 ≤ C.size + 2 by omega) rfl rfl rfl
            (addFreshCluster_oldEdgeTop_mono C i true none (some y) false false))
          ⟨C.size, show C.size < C.size + 2 by omega⟩ (y.castAdd 2) rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C'],
            by simp [C', hy],
            by simp [C'], rfl⟩)))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (show C.size ≤ C.size + 2 by omega) rfl rfl rfl
        (fun _ hmem ↦ addFreshCluster_oldEdgeTop_step hV i true none (some y) false false
          (fun _ _ hd _ _ _ ↦ by cases hd) C.botX C.botY hmem)
      exact ⟨none, C', hExt, hV', hslack'⟩
    | ab j =>
      have hy : C.sort y = .nodeR := by
        rcases hloop with ⟨_, _, h⟩ | ⟨_, hy, _⟩ | ⟨_, _, _, _, h | h⟩ | ⟨hneq, _⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;>
          try cases h
        · exact hy
        · exact (hneq rfl).elim
      let C' := C.addFreshD none (some (y, j))
      have hV' : C'.Valid := addFreshD_valid hV (fun _ _ _ h ↦ by cases h)
      have hExt : (C.toNetwork.addNode.addTopSame (Fin.last C.size) y.castSucc (Sn.ab j)).Extends
          C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_addNode_cluster le_rfl rfl rfl rfl
            (fun u v ↦ (addFreshD_oldEdgeTop C _ _ u v).symm.subset))
          (Fin.last C.size) y.castSucc rfl rfl ?_
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
            ⟨by simp [C'],
             by simp [C', hy], j, rfl,
             by simp [C']⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addFreshD_oldEdgeTop C _ _ C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
  | witness x z a b hab =>
    change Fin C.size at x z
    have hne0 : drComp a b ≠ .zero := fun h ↦ edgeTop_ne_zero (h ▸ hab)
    have hne0_sn : snComp a b ≠ .zero := drComp_sn a b ▸ hne0
    have hab_sn : snComp a b ∈ C.edgeTop x z := drComp_sn a b ▸ hab
    -- Handle DR factors first (already witnessed at `x` or `z`).
    by_cases haDR : snIsDR a = true
    · obtain ⟨hdom, hprod⟩ := snComp_eq_of_isDR_left_ne_zero haDR hne0_sn
      rw [hprod] at hab_sn
      refine ⟨some x, C, ?_, hV, hslack_down⟩
      exact extends_of_addTopSame (extends_of_addTopSame (Network.Extends.refl _)
        (fun _ ↦ hdom ▸ (edgeTop_dom_ran hab_sn).1)) (fun _ ↦ hab_sn)
    by_cases hbDR : snIsDR b = true
    · have haF : snIsDR a = false := Bool.eq_false_iff.mpr haDR
      obtain ⟨hran, hprod⟩ := snComp_eq_of_isDR_right_ne_zero haF hbDR hne0_sn
      rw [hprod] at hab_sn
      refine ⟨some z, C, ?_, hV, hslack_down⟩
      exact extends_of_addTopSame (extends_of_addTopSame (Network.Extends.refl _)
        (fun _ ↦ hab_sn)) (fun _ ↦ hran ▸ (edgeTop_dom_ran hab_sn).2)
    -- Helper for existing-node witness `some w`.
    have hexist : ∀ (w : Fin C.size), a ∈ C.edgeTop x w → b ∈ C.edgeTop w z →
        ∃ (c : EloiseChoice (AbelardMove.witness x z a b hab)) (C' : ClusterState n),
          (applyChoice (.witness x z a b hab) c).Extends C'.toNetwork ∧ C'.Valid ∧ C'.abSlack k :=
      fun w haw hbz ↦ ⟨some w, C,
        extends_of_addTopSame_val
          (extends_of_addTopSame_val (Network.Extends.refl _) x w rfl rfl haw)
          w z rfl rfl hbz, hV, hslack_down⟩
    -- Non-DR × Non-DR: dispatch all 20 nonzero pairs.
    have haF : snIsDR a = false := Bool.eq_false_iff.mpr haDR
    have hbF : snIsDR b = false := Bool.eq_false_iff.mpr hbDR
    have hab_val : drComp a b ∈ C.edgeTop x z := hab
    rcases snComp_nonDR_ne_zero_cases haF hbF hne0 with
      ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
      ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
      ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
      ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
      ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    all_goals
      simp only [drComp_sn, snComp_cd_cd, snComp_cd_b, snComp_cd_c, snComp_cd_cdb,
        snComp_a_cd, snComp_a_b, snComp_a_c, snComp_a_cdb, snComp_c_d, snComp_c_db,
        snComp_d_cd, snComp_d_b, snComp_d_c, snComp_d_cdb, snComp_ac_d, snComp_ac_db,
        snComp_acd_cd, snComp_acd_b, snComp_acd_c, snComp_acd_cdb] at hab_val
    -- 1. cd i * cd i = cd i -> existing node `x`
    · have hcd := hab_val
      rcases hcd with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, cid, hx, h | h⟩ |
        ⟨_, _, cid, hx, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
        ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
      · exact hexist x (edgeTop_cd_of_sortM hx hx) hab_val
      · exact hexist x (edgeTop_cd_of_sortM hx hx) hab_val
    -- 2. cd i * b i = cdb i -> add fresh `M_i`-node to `x`'s cluster with `edgeB mNew z`
    · have hxz : ∃ cid, C.sort x = .nodeM i cid ∧ C.sort z = .nodeR ∧ C.touchR i cid z := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, cid, hx, hz, ⟨h, htz⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hx, hz, htz⟩
      obtain ⟨cid, hx, hz, htz⟩ := hxz
      let C' := C.addMToCluster i cid false z
      have hV' : C'.Valid := addMToCluster_valid hV (hV.hasE x i cid hx) (hV.cid_sortM x i cid hx)
        (fun h ↦ by cases h) (fun _ ↦ htz)
      have hExt :
          ((C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.cd i)).addTopSame
          (Fin.last C.size) z.castSucc (Sn.b i)).Extends C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_of_addTopSame_val
            (extends_addNode_cluster le_rfl rfl rfl rfl
              (fun u v ↦ (addMToCluster_oldEdgeTop C i cid false z u v).symm.subset))
            x.castSucc (Fin.last C.size) rfl rfl ?_)
          (Fin.last C.size) z.castSucc rfl rfl ?_
        · exact edgeTop_cd_of_sortM (cid := cid) (by simp [C', hx])
            (by simp [C'])
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C'],
            by simp [C', hz],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addMToCluster_oldEdgeTop C i cid false z C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
    -- 3. cd i * c i = c i -> existing node `x`
    · have hx : ∃ cid, C.sort x = .nodeM i cid := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, cid, hx, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hx⟩
      obtain ⟨cid, hsort⟩ := hx
      exact hexist x (edgeTop_cd_of_sortM hsort hsort) hab_val
    -- 4. cd i * cdb i = cdb i -> existing node `x`
    · have hx : ∃ cid, C.sort x = .nodeM i cid := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, cid, hx, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hx⟩
      obtain ⟨cid, hsort⟩ := hx
      exact hexist x (edgeTop_cd_of_sortM hsort hsort) hab_val
    -- 5. a i * cd i = acd i -> add fresh `M_i`-node to `z`'s cluster with `edgeA x mNew`
    · have hxz : ∃ cid, C.sort x = .nodeD ∧ C.sort z = .nodeM i cid ∧ C.touchD x i cid := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, cid, hx, hz, ⟨h, htx⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hx, hz, htx⟩
      obtain ⟨cid, hx, hz, htx⟩ := hxz
      let C' := C.addMToCluster i cid true x
      have hV' : C'.Valid := addMToCluster_valid hV (hV.hasE z i cid hz) (hV.cid_sortM z i cid hz)
        (fun _ ↦ htx) (fun h ↦ by cases h)
      have hExt : ((C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.a i)).addTopSame
          (Fin.last C.size) z.castSucc (Sn.cd i)).Extends C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_of_addTopSame_val
            (extends_addNode_cluster le_rfl rfl rfl rfl
              (fun u v ↦ (addMToCluster_oldEdgeTop C i cid true x u v).symm.subset))
            x.castSucc (Fin.last C.size) rfl rfl ?_)
          (Fin.last C.size) z.castSucc rfl rfl ?_
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C', hx],
            by simp [C'],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))
        · exact edgeTop_cd_of_sortM (cid := cid) (by simp [C'])
            (by simp [C', hz])
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addMToCluster_oldEdgeTop C i cid true x C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
    -- 6. a i * b i = ab i -> add fresh cluster `(i, nextCid)` with `withA = true, withB = true`
    · have hxz : C.sort x = .nodeD ∧ C.sort z = .nodeR ∧ C.edgeAB x z i := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨hx, hz, _, heq, hab'⟩ <;> try cases h
        cases heq; exact ⟨hx, hz, hab'⟩
      rcases hxz with ⟨hx, hz, hab'⟩
      let C' := C.addFreshCluster i false (some x) (some z) true true
      have hV' : C'.Valid := addFreshCluster_valid hV (fun u w _ _ hu hw ↦ by
        cases hu; cases hw; exact hab')
      have hExt : ((C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.a i)).addTopSame
          (Fin.last C.size) z.castSucc (Sn.b i)).Extends C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_of_addTopSame_val
            (extends_addNode_cluster (show C.size + 1 ≤ C.size + 2 by omega) rfl rfl rfl
              (addFreshCluster_oldEdgeTop_mono C i false (some x) (some z) true true))
            (x.castAdd 2) ⟨C.size, show C.size < C.size + 2 by omega⟩ rfl rfl ?_)
          ⟨C.size, show C.size < C.size + 2 by omega⟩ (z.castAdd 2) rfl rfl ?_
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C', hx],
            by simp [C'],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C'],
            by simp [C', hz],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (show C.size ≤ C.size + 2 by omega) rfl rfl rfl
        (fun _ hmem ↦ addFreshCluster_oldEdgeTop_step hV i false (some x) (some z) true true
          (fun u w hu hw _ _ ↦ by cases hu; cases hw; exact .inr hab') C.botX C.botY hmem)
      exact ⟨none, C', hExt, hV', hslack'⟩
    -- 7. a i * c i = ac i -> add fresh `M_i`-node to `z`'s cluster with `edgeA x mNew`
    · have hxz : ∃ cid, C.sort x = .nodeD ∧ C.sort z = .nodeE i cid ∧ C.touchD x i cid := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, cid, hx, hz, htx, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hx, hz, htx⟩
      obtain ⟨cid, hx, hz, htx⟩ := hxz
      let C' := C.addMToCluster i cid true x
      have hV' : C'.Valid := addMToCluster_valid hV ⟨z, hz⟩ (hV.cid_sortE z i cid hz)
        (fun _ ↦ htx) (fun h ↦ by cases h)
      have hExt : ((C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.a i)).addTopSame
          (Fin.last C.size) z.castSucc (Sn.c i)).Extends C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_of_addTopSame_val
            (extends_addNode_cluster le_rfl rfl rfl rfl
              (fun u v ↦ (addMToCluster_oldEdgeTop C i cid true x u v).symm.subset))
            x.castSucc (Fin.last C.size) rfl rfl ?_)
          (Fin.last C.size) z.castSucc rfl rfl ?_
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C', hx],
            by simp [C'],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C'],
            by simp [C', hz], rfl⟩)))))
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addMToCluster_oldEdgeTop C i cid true x C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
    -- 8. a i * cdb i = ab (nextIdx i) -> fresh cluster with `withA = true, withB = false`
    · have hxz : C.sort x = .nodeD ∧ C.sort z = .nodeR ∧ C.edgeAB x z (nextIdx i) := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨hx, hz, _, heq, hab'⟩ <;> try cases h
        cases heq; exact ⟨hx, hz, hab'⟩
      rcases hxz with ⟨hx, hz, hab'⟩
      let C' := C.addFreshCluster i false (some x) (some z) true false
      have hV' : C'.Valid := addFreshCluster_valid hV (fun _ _ _ hwb _ _ ↦ by cases hwb)
      have hExt : ((C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.a i)).addTopSame
          (Fin.last C.size) z.castSucc (Sn.cdb i)).Extends C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_of_addTopSame_val
            (extends_addNode_cluster (show C.size + 1 ≤ C.size + 2 by omega) rfl rfl rfl
              (addFreshCluster_oldEdgeTop_mono C i false (some x) (some z) true false))
            (x.castAdd 2) ⟨C.size, show C.size < C.size + 2 by omega⟩ rfl rfl ?_)
          ⟨C.size, show C.size < C.size + 2 by omega⟩ (z.castAdd 2) rfl rfl ?_
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C', hx],
            by simp [C'],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C'],
            by simp [C', hz],
            .inl ⟨rfl, by simp [C']⟩⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (show C.size ≤ C.size + 2 by omega) rfl rfl rfl
        (fun _ hmem ↦ addFreshCluster_oldEdgeTop_step hV i false (some x) (some z) true false
          (fun u w hu hw _ _ ↦ by cases hu; cases hw; exact .inl hab') C.botX C.botY hmem)
      exact ⟨none, C', hExt, hV', hslack'⟩
    -- 9. c i * d i = cd i -> existing `E_i`-node `y` of cluster `(i, cid)`
    · have hxz : ∃ cid, C.sort x = .nodeM i cid ∧ C.sort z = .nodeM i cid := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, _, cid, hx, h | h⟩ |
          ⟨_, _, cid, hx, hz, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        · exact ⟨cid, hx, hx⟩
        · exact ⟨cid, hx, hz⟩
      obtain ⟨cid, hx, hz⟩ := hxz
      obtain ⟨y, hy⟩ := hV.hasE x i cid hx
      exact hexist y (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hx, hy, rfl⟩))))))
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hy, hz, rfl⟩)))))))
    -- 10. c i * db i = cdb i -> existing `E_i`-node `y` of cluster `(i, cid)`
    · have hxz : ∃ cid, C.sort x = .nodeM i cid ∧ C.sort z = .nodeR ∧ C.touchR i cid z := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, cid, hx, hz, ⟨h, htz⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hx, hz, htz⟩
      obtain ⟨cid, hx, hz, htz⟩ := hxz
      obtain ⟨y, hy⟩ := hV.hasE x i cid hx
      exact hexist y (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hx, hy, rfl⟩))))))
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl ⟨i, cid, hy, hz, htz, rfl⟩))))))))))
    -- 11. d i * cd i = d i -> existing node `z`
    · have hz : ∃ cid, C.sort z = .nodeM i cid := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, cid, _, hz, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hz⟩
      obtain ⟨cid, hsort⟩ := hz
      exact hexist z hab_val (edgeTop_cd_of_sortM hsort hsort)
    -- 12. d i * b i = db i -> add fresh `M_i`-node to `x`'s cluster with `edgeB mNew z`
    · have hxz : ∃ cid, C.sort x = .nodeE i cid ∧ C.sort z = .nodeR ∧ C.touchR i cid z := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, cid, hx, hz, htz, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hx, hz, htz⟩
      obtain ⟨cid, hx, hz, htz⟩ := hxz
      let C' := C.addMToCluster i cid false z
      have hV' : C'.Valid := addMToCluster_valid hV ⟨x, hx⟩ (hV.cid_sortE x i cid hx)
        (fun h ↦ by cases h) (fun _ ↦ htz)
      have hExt : ((C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.d i)).addTopSame
          (Fin.last C.size) z.castSucc (Sn.b i)).Extends C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_of_addTopSame_val
            (extends_addNode_cluster le_rfl rfl rfl rfl
              (fun u v ↦ (addMToCluster_oldEdgeTop C i cid false z u v).symm.subset))
            x.castSucc (Fin.last C.size) rfl rfl ?_)
          (Fin.last C.size) z.castSucc rfl rfl ?_
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C', hx],
            by simp [C'], rfl⟩))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid,
            by simp [C'],
            by simp [C', hz],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (Nat.le_succ _) rfl rfl rfl
        (fun _ hmem ↦ .inl ((addMToCluster_oldEdgeTop C i cid false z C.botX C.botY) ▸ hmem))
      exact ⟨none, C', hExt, hV', hslack'⟩
    -- 13. d i * c i = eps i -> existing `M_i`-node `w` of cluster `(i, cid)`
    · have hxz : x = z ∧ ∃ cid, C.sort x = .nodeE i cid := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨rfl, _, cid, hx, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨rfl, cid, hx⟩
      rcases hxz with ⟨rfl, cid, hx⟩
      obtain ⟨w, hw⟩ := hV.hasM x i cid hx
      exact hexist w (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hx, hw, rfl⟩)))))))
        (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hw, hx, rfl⟩))))))
    -- 14. d i * cdb i = db i -> existing `M_i`-node `w` of cluster `(i, cid)`
    · have hxz : ∃ cid, C.sort x = .nodeE i cid ∧ C.sort z = .nodeR ∧ C.touchR i cid z := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, cid, hx, hz, htz, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hx, hz, htz⟩
      obtain ⟨cid, hx, hz, htz⟩ := hxz
      obtain ⟨w, hw⟩ := hV.hasM x i cid hx
      exact hexist w (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hx, hw, rfl⟩)))))))
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
          ⟨i, cid, hw, hz, .inl ⟨rfl, htz⟩⟩)))))))))))
    -- 15. ac i * d i = acd i -> existing `E_i`-node `y` of cluster `(i, cid)`
    · have hxz : ∃ cid, C.sort x = .nodeD ∧ C.sort z = .nodeM i cid ∧ C.touchD x i cid := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, cid, hx, hz, ⟨h, htx⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hx, hz, htx⟩
      obtain ⟨cid, hx, hz, htx⟩ := hxz
      obtain ⟨y, hy⟩ := hV.hasE z i cid hz
      exact hexist y (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          (.inl ⟨i, cid, hx, hy, htx, rfl⟩))))))))
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hy, hz, rfl⟩)))))))
    -- 16. ac i * db i = ab (nextIdx i) -> fresh cluster (`eFirst = true`, no `a`/`b`)
    · have hxz : C.sort x = .nodeD ∧ C.sort z = .nodeR ∧ C.edgeAB x z (nextIdx i) := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨hx, hz, _, heq, hab'⟩ <;> try cases h
        cases heq; exact ⟨hx, hz, hab'⟩
      rcases hxz with ⟨hx, hz, hab'⟩
      let C' := C.addFreshCluster i true (some x) (some z) false false
      have hV' : C'.Valid := addFreshCluster_valid hV (fun _ _ hwa _ _ _ ↦ by cases hwa)
      have hExt :
          ((C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.ac i)).addTopSame
          (Fin.last C.size) z.castSucc (Sn.db i)).Extends C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_of_addTopSame_val
            (extends_addNode_cluster (show C.size + 1 ≤ C.size + 2 by omega) rfl rfl rfl
              (addFreshCluster_oldEdgeTop_mono C i true (some x) (some z) false false))
            (x.castAdd 2) ⟨C.size, show C.size < C.size + 2 by omega⟩ rfl rfl ?_)
          ⟨C.size, show C.size < C.size + 2 by omega⟩ (z.castAdd 2) rfl rfl ?_
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C', hx],
            by simp [C'],
            by simp [C'], rfl⟩)))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C'],
            by simp [C', hz],
            by simp [C'], rfl⟩)))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (show C.size ≤ C.size + 2 by omega) rfl rfl rfl
        (fun _ hmem ↦ addFreshCluster_oldEdgeTop_step hV i true (some x) (some z) false false
          (fun u w hu hw _ _ ↦ by cases hu; cases hw; exact .inl hab') C.botX C.botY hmem)
      exact ⟨none, C', hExt, hV', hslack'⟩
    -- 17. acd i * cd i = acd i -> existing node `z`
    · have hz : ∃ cid, C.sort z = .nodeM i cid := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, cid, _, hz, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hz⟩
      obtain ⟨cid, hsort⟩ := hz
      exact hexist z hab_val (edgeTop_cd_of_sortM hsort hsort)
    -- 18. acd i * b i = ab (nextIdx i) -> fresh cluster with `withA = false, withB = true`
    · have hxz : C.sort x = .nodeD ∧ C.sort z = .nodeR ∧ C.edgeAB x z (nextIdx i) := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨hx, hz, _, heq, hab'⟩ <;> try cases h
        cases heq; exact ⟨hx, hz, hab'⟩
      rcases hxz with ⟨hx, hz, hab'⟩
      let C' := C.addFreshCluster i false (some x) (some z) false true
      have hV' : C'.Valid := addFreshCluster_valid hV (fun _ _ hwa _ _ _ ↦ by cases hwa)
      have hExt :
          ((C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.acd i)).addTopSame
          (Fin.last C.size) z.castSucc (Sn.b i)).Extends C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_of_addTopSame_val
            (extends_addNode_cluster (show C.size + 1 ≤ C.size + 2 by omega) rfl rfl rfl
              (addFreshCluster_oldEdgeTop_mono C i false (some x) (some z) false true))
            (x.castAdd 2) ⟨C.size, show C.size < C.size + 2 by omega⟩ rfl rfl ?_)
          ⟨C.size, show C.size < C.size + 2 by omega⟩ (z.castAdd 2) rfl rfl ?_
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C', hx],
            by simp [C'],
            .inl ⟨rfl, by simp [C']⟩⟩))))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C'],
            by simp [C', hz],
            .inr ⟨rfl, by simp [C']⟩⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (show C.size ≤ C.size + 2 by omega) rfl rfl rfl
        (fun _ hmem ↦ addFreshCluster_oldEdgeTop_step hV i false (some x) (some z) false true
          (fun u w hu hw _ _ ↦ by cases hu; cases hw; exact .inl hab') C.botX C.botY hmem)
      exact ⟨none, C', hExt, hV', hslack'⟩
    -- 19. acd i * c i = ac i -> existing `M_i`-node `w` of cluster `(i, cid)`
    · have hxz : ∃ cid, C.sort x = .nodeD ∧ C.sort z = .nodeE i cid ∧ C.touchD x i cid := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, cid, hx, hz, htx, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, h, _⟩ <;> cases h
        exact ⟨cid, hx, hz, htx⟩
      obtain ⟨cid, hx, hz, htx⟩ := hxz
      obtain ⟨w, hw⟩ := hV.hasM z i cid hz
      exact hexist w (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨i, cid, hx, hw, .inl ⟨rfl, htx⟩⟩)))))))))
        (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hw, hz, rfl⟩))))))
    -- 20. acd i * cdb i = ab (nextIdx i) -> fresh cluster with `withA = false, withB = false`
    · have hxz : C.sort x = .nodeD ∧ C.sort z = .nodeR ∧ C.edgeAB x z (nextIdx i) := by
        rcases hab_val with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ |
          ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨hx, hz, _, heq, hab'⟩ <;> try cases h
        cases heq; exact ⟨hx, hz, hab'⟩
      rcases hxz with ⟨hx, hz, hab'⟩
      let C' := C.addFreshCluster i false (some x) (some z) false false
      have hV' : C'.Valid := addFreshCluster_valid hV (fun _ _ hwa _ _ _ ↦ by cases hwa)
      have hExt :
          ((C.toNetwork.addNode.addTopSame x.castSucc (Fin.last C.size) (Sn.acd i)).addTopSame
          (Fin.last C.size) z.castSucc (Sn.cdb i)).Extends C'.toNetwork := by
        refine extends_of_addTopSame_val
          (extends_of_addTopSame_val
            (extends_addNode_cluster (show C.size + 1 ≤ C.size + 2 by omega) rfl rfl rfl
              (addFreshCluster_oldEdgeTop_mono C i false (some x) (some z) false false))
            (x.castAdd 2) ⟨C.size, show C.size < C.size + 2 by omega⟩ rfl rfl ?_)
          ⟨C.size, show C.size < C.size + 2 by omega⟩ (z.castAdd 2) rfl rfl ?_
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C', hx],
            by simp [C'],
            .inl ⟨rfl, by simp [C']⟩⟩))))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, C.nextCid,
            by simp [C'],
            by simp [C', hz],
            .inl ⟨rfl, by simp [C']⟩⟩))))))))))
      have hslack' : C'.abSlack k := abSlack_step hs (show C.size ≤ C.size + 2 by omega) rfl rfl rfl
        (fun _ hmem ↦ addFreshCluster_oldEdgeTop_step hV i false (some x) (some z) false false
          (fun u w hu hw _ _ ↦ by cases hu; cases hw; exact .inl hab') C.botX C.botY hmem)
      exact ⟨none, C', hExt, hV', hslack'⟩

/-- A valid `ClusterState n` with `abSlack k` survives `k` rounds of `Γ_k(S_n)`. -/
theorem canSurvive_of_valid_abSlack {n : ℕ} :
    ∀ (k : ℕ) (C : ClusterState n), C.Valid → C.abSlack k → CanSurvive k C.toNetwork
  | 0, C, _, hs => (canSurvive_zero _).mpr (consistent_of_abSlack hs)
  | k + 1, C, hV, hs => by
    rw [canSurvive_succ]
    refine ⟨consistent_of_abSlack hs, fun mv ↦ ?_⟩
    obtain ⟨c, C', hExt, hV', hs'⟩ := respond_step hV hs mv
    exact ⟨c, C'.toNetwork, hExt, canSurvive_of_valid_abSlack k C' hV' hs'⟩


end ClusterState

end Papers.arxiv_2106_02709

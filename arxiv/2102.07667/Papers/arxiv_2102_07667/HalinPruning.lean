module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "Ban–Linial's Conjecture
   and treelike snarks", arXiv:2102.07667, https://arxiv.org/abs/2102.07667, DOI:
   https://doi.org/10.1002/jgt.22837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2102_07667.HalinPruningMap

/-!
# Near-Leaf Pruning of Cubic Halin Graphs

This module completes the inductive near-leaf pruning construction `CubicHalinGraph.pruneNearLeaves`
on cubic Halin graphs (Euler planarity, simplicity, $3$-regularity, clockwise outer-face cycle
preservation, and strict decrease of internal vertex count) for Jean Paul Zerafa,
*"Ban–Linial's Conjecture and treelike snarks"*, `arXiv:2102.07667` (`Manuscript.tex`, lines
131–140, Figure 6 `biggersmaller.pdf`).

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

universe u v

namespace CubicHalinGraph

variable {V : Type u} {D : Type v}
  [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

private lemma isPlanar_prunedCombMap (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    (H.prunedCombMap x hux huy).IsPlanar := by
  classical
  let M' := H.prunedCombMap x hux huy
  let y := H.succLeaf x
  have _ : Finite H.planeMap.Face := Finite.of_surjective _ Quot.mk_surjective
  let _ : Fintype H.planeMap.Face := Fintype.ofFinite _
  have _ : Finite M'.Face := Finite.of_surjective _ Quot.mk_surjective
  let _ : Fintype M'.Face := Fintype.ofFinite _
  let f_tri : H.planeMap.Face := H.planeMap.faceOf (H.inDart y)
  let d_uy := H.planeMap.α (H.treeDart y)
  have htri1 : H.planeMap.φ (H.inDart y) = H.treeDart x := H.φ_inDart_succLeaf x
  have htri2 : H.planeMap.φ (H.treeDart x) = d_uy := by
    rw [CombMap.φ_apply, (H.sigma_near_at_parent x hux huy).2.1]
  have htri3 : H.planeMap.φ d_uy = H.inDart y := by
    rw [CombMap.φ_α, (H.sigma_outerDart_and_treeDart y).2]
  have htri_pow : ∀ k : ℕ, (H.planeMap.φ ^ k) (H.inDart y) = H.inDart y ∨
      (H.planeMap.φ ^ k) (H.inDart y) = H.treeDart x ∨
      (H.planeMap.φ ^ k) (H.inDart y) = d_uy := fun k ↦ by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h | h
      · exact Or.inr (Or.inl (by rw [h, htri1]))
      · exact Or.inr (Or.inr (by rw [h, htri2]))
      · exact Or.inl (by rw [h, htri3])
  have hne_tri : ∀ e : H.PrunedDart x, H.planeMap.faceOf e.1 ≠ f_tri := fun e hEq ↦ by
    obtain ⟨k, hk⟩ := (Quotient.exact hEq.symm).exists_nat_pow_eq
    rcases htri_pow k with h | h | h <;>
      (have he : e.1 = _ := hk.symm.trans h
       exact e.2 (he ▸ by simp [isRemovedDart_iff, y, d_uy]))
  let g : M'.Face → {C : H.planeMap.Face // C ≠ f_tri} :=
    Quotient.lift (fun e ↦ ⟨H.planeMap.faceOf e.1, hne_tri e⟩) fun e₁ e₂ hsc ↦
      Subtype.ext (Quotient.sound ((H.sameCycle_φ_prunedCombMap_iff x hux huy e₁ e₂).mp hsc))
  have hg_bij : Function.Bijective g := by
    refine ⟨fun c₁ c₂ hEq ↦ Quotient.ind₂ (fun e₁ e₂ hEq ↦ Quotient.sound
        ((H.sameCycle_φ_prunedCombMap_iff x hux huy e₁ e₂).mpr
          (Quotient.exact (congrArg Subtype.val hEq)))) c₁ c₂ hEq,
      fun ⟨C, hC⟩ ↦ ?_⟩
    obtain ⟨d, hdC⟩ := Quotient.exists_rep C
    change H.planeMap.faceOf d = C at hdC
    subst hdC
    by_cases hd : H.IsRemovedDart x d
    · simp only [isRemovedDart_iff] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨M'.faceOf ⟨H.outerDart y, H.not_isRemovedDart_outerDart_y x hux huy⟩,
          Subtype.ext ?_⟩
        change H.planeMap.faceOf (H.outerDart (H.succLeaf x)) = H.planeMap.faceOf (H.outerDart x)
        rw [H.outerDart_succLeaf, H.planeMap.faceOf_φ]
      · exact absurd rfl hC
      · refine ⟨M'.faceOf ⟨H.inDart x, H.not_isRemovedDart_inDart_x x hux huy⟩, Subtype.ext ?_⟩
        change H.planeMap.faceOf (H.inDart x) = H.planeMap.faceOf (H.planeMap.α (H.treeDart x))
        rw [← (H.sigma_outerDart_and_treeDart x).2, ← CombMap.φ_α, H.planeMap.faceOf_φ]
      · exact absurd (by rw [← htri1, H.planeMap.faceOf_φ] :
          H.planeMap.faceOf (H.treeDart x) = f_tri) hC
      · have heq : H.planeMap.faceOf d_uy = f_tri := by
          rw [← htri2, H.planeMap.faceOf_φ, ← htri1, H.planeMap.faceOf_φ]
        exact absurd heq hC
      · refine ⟨M'.faceOf ⟨H.prunedParentDart x hux huy,
          H.not_isRemovedDart_parentDart x hux huy⟩, Subtype.ext ?_⟩
        change H.planeMap.faceOf (H.prunedParentDart x hux huy) =
          H.planeMap.faceOf (H.treeDart (H.succLeaf x))
        rw [← (H.sigma_near_at_parent x hux huy).2.2, ← CombMap.φ_apply, H.planeMap.faceOf_φ]
    · exact ⟨M'.faceOf ⟨d, hd⟩, rfl⟩
  have hiso' : M'.numIsolated = 0 := M'.numIsolated_eq_zero_of_forall fun w ↦ by
    by_cases hw : w = ⟨u, hux.ne, huy.ne⟩
    · exact ⟨⟨H.inDart x, H.not_isRemovedDart_inDart_x x hux huy⟩,
        hw ▸ (H.prunedVertProj_eq_u_iff x hux huy _).mpr (Or.inr (Or.inl (H.src_inDart x)))⟩
    · have hwu : w.1 ≠ u := fun h ↦ hw (Subtype.ext h)
      obtain ⟨⟨d, hd⟩⟩ := Fintype.card_pos_iff.mp (by rw [H.card_darts_at_src w.1]; omega)
      have hnr : ¬ H.IsRemovedDart x d := fun hr ↦ by
        rcases (H.isRemovedDart_endpoints x hux huy hr).1 with h | h | h
        · exact hwu (hd.symm.trans h)
        · exact w.2.1 (hd.symm.trans h)
        · exact w.2.2 (hd.symm.trans h)
      exact ⟨⟨d, hnr⟩, by
        change H.prunedVertProj x hux huy (H.planeMap.src d) = w
        rw [hd, H.prunedVertProj_of_not_xy x hux huy w.2.1 w.2.2]⟩
  have hiso : H.planeMap.numIsolated = 0 := H.planeMap.numIsolated_eq_zero_of_forall fun w ↦ by
    obtain ⟨⟨d, hd⟩⟩ := Fintype.card_pos_iff.mp (by rw [H.card_darts_at_src w]; omega)
    exact ⟨d, hd⟩
  have hF_sub : Fintype.card {C : H.planeMap.Face // C ≠ f_tri} + 1 =
      Fintype.card H.planeMap.Face := by
    rw [Fintype.card_subtype]
    have her : (Finset.univ.filter fun C : H.planeMap.Face ↦ C ≠ f_tri) =
        Finset.univ.erase f_tri := by ext C; simp [Finset.mem_erase]
    rw [her, Finset.card_erase_add_one (Finset.mem_univ f_tri), Finset.card_univ]
  have hF : M'.numFaces + 1 = H.planeMap.numFaces := by
    rw [M'.numFaces_eq_card_face hiso', H.planeMap.numFaces_eq_card_face hiso,
      Fintype.card_congr (Equiv.ofBijective g hg_bij), hF_sub]
  have hC' : M'.numComps = 1 := M'.numComps_eq_one_of_connected
    ((H.isTree_prunedTree x hux huy).connected.mono (H.prunedTree_le_prunedCombMap x hux huy))
  have hC : H.planeMap.numComps = 1 := H.planeMap.numComps_eq_one_of_connected
    (H.isTree.connected.mono H.tree_le_graph)
  have hV := H.card_prunedVert x
  have hD := H.card_prunedDart x hux huy
  have hE' := M'.two_mul_numEdges; have hE := H.planeMap.two_mul_numEdges
  have hP := H.isPlanar
  rw [CombMap.isPlanar_iff, CombMap.eulerChar_def, hC] at hP
  rw [CombMap.isPlanar_iff, CombMap.eulerChar_def, hC']
  dsimp only [M'] at *; omega

private lemma not_uxy {W : Type*} {a b c d : W} (h : ¬ (a = b ∨ a = c ∨ a = d)) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d :=
  ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr (Or.inl h2)), fun h3 ↦ h (Or.inr (Or.inr h3))⟩

private lemma noLoop_prunedCombMap (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (e : H.PrunedDart x) :
    (H.prunedCombMap x hux huy).src e ≠ (H.prunedCombMap x hux huy).tgt e := by
  let M' := H.prunedCombMap x hux huy
  let u' : H.PrunedVert x := ⟨u, hux.ne, huy.ne⟩
  have hu_ne_tgt : ∀ a : H.PrunedDart x, M'.src a = u' → M'.tgt a ≠ u' := fun a ha ht ↦ by
    have ht_uxy := (H.prunedVertProj_eq_u_iff x hux huy (H.planeMap.tgt a.1)).mp ht
    rcases (H.pruned_darts_at_uxy x hux huy a).mp
        ((H.prunedVertProj_eq_u_iff x hux huy _).mp ha) with h | h | h
    · rw [h, H.tgt_inDart] at ht_uxy
      rcases ht_uxy with h1 | h2 | h3
      · have := H.degree_near_parent hux; have := (H.succLeaf.symm x).2; rw [h1] at *; omega
      · exact H.succLeaf_symm_ne_self x (Subtype.ext h2)
      · exact H.succLeaf_ne_succLeaf_symm x (Subtype.ext h3.symm)
    · rw [h, ← H.coe_succLeaf] at ht_uxy
      rcases ht_uxy with h1 | h2 | h3
      · have := H.degree_near_parent hux; have := (H.succLeaf (H.succLeaf x)).2
        rw [h1] at *; omega
      · exact H.succLeaf_ne_succLeaf_symm x
          (by simpa using congrArg H.succLeaf.symm (Subtype.ext h2))
      · exact H.succLeaf_ne_self (H.succLeaf x) (Subtype.ext h3)
    · rw [h, prunedParentDart_def, H.tgt_dartOfAdj] at ht_uxy
      rcases ht_uxy with h1 | h2 | h3
      · exact (H.tree_adj_pruneThirdNeighbor x hux huy).ne h1.symm
      · exact H.pruneThirdNeighbor_ne_leaf x hux huy h2
      · exact H.pruneThirdNeighbor_ne_succLeaf x hux huy h3
  by_cases hs : M'.src e = u'
  · exact fun h ↦ hu_ne_tgt e hs (h.symm.trans hs)
  · by_cases ht : M'.tgt e = u'
    · exact fun h ↦ hs (h.trans ht)
    · intro h
      obtain ⟨_, h1x, h1y⟩ := not_uxy
        (mt (H.prunedVertProj_eq_u_iff x hux huy (H.planeMap.src e.1)).mpr hs)
      obtain ⟨_, h2x, h2y⟩ := not_uxy
        (mt (H.prunedVertProj_eq_u_iff x hux huy (H.planeMap.tgt e.1)).mpr ht)
      change H.prunedVertProj x hux huy (H.planeMap.src e.1) =
        H.prunedVertProj x hux huy (H.planeMap.tgt e.1) at h
      rw [H.prunedVertProj_of_not_xy x hux huy h1x h1y,
        H.prunedVertProj_of_not_xy x hux huy h2x h2y] at h
      exact H.noLoop e.1 (congrArg Subtype.val h)

private lemma noParallel_prunedCombMap (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (e₁ e₂ : H.PrunedDart x)
    (hs : (H.prunedCombMap x hux huy).src e₁ = (H.prunedCombMap x hux huy).src e₂)
    (ht : (H.prunedCombMap x hux huy).tgt e₁ = (H.prunedCombMap x hux huy).tgt e₂) :
    e₁ = e₂ := by
  let M' := H.prunedCombMap x hux huy
  let u' : H.PrunedVert x := ⟨u, hux.ne, huy.ne⟩
  have at_u : ∀ a₁ a₂ : H.PrunedDart x, M'.src a₁ = u' → M'.src a₂ = u' →
      M'.tgt a₁ = M'.tgt a₂ → a₁ = a₂ := by
    intro a₁ a₂ ha₁ ha₂ hta
    let p := H.succLeaf.symm x; let q := H.succLeaf (H.succLeaf x)
    let v := H.pruneThirdNeighbor x hux huy
    have hv3 : H.tree.degree v = 3 := H.degree_pruneThirdNeighbor hInt x hux huy
    have hpq : p.1 ≠ q.1 := fun h ↦ H.succLeaf_symm_ne_succLeaf_succLeaf hInt x (Subtype.ext h)
    have hpv : p.1 ≠ v := fun h ↦ by have hp1 : H.tree.degree p.1 = 1 := p.2; rw [h] at hp1; omega
    have hqv : q.1 ≠ v := fun h ↦ by have hq1 : H.tree.degree q.1 = 1 := q.2; rw [h] at hq1; omega
    have tgt_val : ∀ a : H.PrunedDart x, M'.src a = u' →
        (a.1 = H.inDart x ∧ (M'.tgt a).1 = p.1) ∨
        (a.1 = H.outerDart (H.succLeaf x) ∧ (M'.tgt a).1 = q.1) ∨
        (a.1 = H.prunedParentDart x hux huy ∧ (M'.tgt a).1 = v) := fun a ha ↦ by
      rcases (H.pruned_darts_at_uxy x hux huy a).mp
          ((H.prunedVertProj_eq_u_iff x hux huy _).mp ha) with h | h | h
      · refine Or.inl ⟨h, ?_⟩
        change (H.prunedVertProj x hux huy (H.planeMap.tgt a.1)).1 = p.1
        rw [h, H.tgt_inDart, H.prunedVertProj_of_not_xy x hux huy
          (fun hx ↦ H.succLeaf_symm_ne_self x (Subtype.ext hx))
          (fun hy ↦ H.succLeaf_ne_succLeaf_symm x (Subtype.ext hy.symm))]
      · refine Or.inr (Or.inl ⟨h, ?_⟩)
        change (H.prunedVertProj x hux huy (H.planeMap.tgt a.1)).1 = q.1
        rw [h, ← H.coe_succLeaf, H.prunedVertProj_of_not_xy x hux huy
          (fun hx ↦ H.succLeaf_ne_succLeaf_symm x
            (by simpa using congrArg H.succLeaf.symm (Subtype.ext hx)))
          (fun hy ↦ H.succLeaf_ne_self (H.succLeaf x) (Subtype.ext hy))]
      · refine Or.inr (Or.inr ⟨h, ?_⟩)
        change (H.prunedVertProj x hux huy (H.planeMap.tgt a.1)).1 = v
        rw [h, prunedParentDart_def, H.tgt_dartOfAdj, H.prunedVertProj_of_not_xy x hux huy
          (H.pruneThirdNeighbor_ne_leaf x hux huy)
          (H.pruneThirdNeighbor_ne_succLeaf x hux huy)]
    have htv := congrArg Subtype.val hta
    rcases tgt_val a₁ ha₁ with ⟨h1, t1⟩ | ⟨h1, t1⟩ | ⟨h1, t1⟩ <;>
      rcases tgt_val a₂ ha₂ with ⟨h2, t2⟩ | ⟨h2, t2⟩ | ⟨h2, t2⟩
    · exact Subtype.ext (h1.trans h2.symm)
    · exact absurd (t1.symm.trans (htv.trans t2)) hpq
    · exact absurd (t1.symm.trans (htv.trans t2)) hpv
    · exact absurd (t1.symm.trans (htv.trans t2)) hpq.symm
    · exact Subtype.ext (h1.trans h2.symm)
    · exact absurd (t1.symm.trans (htv.trans t2)) hqv
    · exact absurd (t1.symm.trans (htv.trans t2)) hpv.symm
    · exact absurd (t1.symm.trans (htv.trans t2)) hqv.symm
    · exact Subtype.ext (h1.trans h2.symm)
  by_cases hsu : M'.src e₁ = u'
  · exact at_u e₁ e₂ hsu (hs.symm.trans hsu) ht
  · by_cases htu : M'.tgt e₁ = u'
    · exact M'.α.injective (at_u (M'.α e₁) (M'.α e₂) htu (ht.symm.trans htu)
        (by rw [CombMap.tgt_α, CombMap.tgt_α, hs]))
    · obtain ⟨_, s1x, s1y⟩ := not_uxy
        (mt (H.prunedVertProj_eq_u_iff x hux huy (H.planeMap.src e₁.1)).mpr hsu)
      obtain ⟨_, s2x, s2y⟩ := not_uxy
        (mt (H.prunedVertProj_eq_u_iff x hux huy (H.planeMap.src e₂.1)).mpr
          (fun h ↦ hsu (hs.trans h)))
      obtain ⟨_, t1x, t1y⟩ := not_uxy
        (mt (H.prunedVertProj_eq_u_iff x hux huy (H.planeMap.tgt e₁.1)).mpr htu)
      obtain ⟨_, t2x, t2y⟩ := not_uxy
        (mt (H.prunedVertProj_eq_u_iff x hux huy (H.planeMap.tgt e₂.1)).mpr
          (fun h ↦ htu (ht.trans h)))
      change H.prunedVertProj x hux huy (H.planeMap.src e₁.1) =
        H.prunedVertProj x hux huy (H.planeMap.src e₂.1) at hs
      change H.prunedVertProj x hux huy (H.planeMap.tgt e₁.1) =
        H.prunedVertProj x hux huy (H.planeMap.tgt e₂.1) at ht
      rw [H.prunedVertProj_of_not_xy x hux huy s1x s1y,
        H.prunedVertProj_of_not_xy x hux huy s2x s2y] at hs
      rw [H.prunedVertProj_of_not_xy x hux huy t1x t1y,
        H.prunedVertProj_of_not_xy x hux huy t2x t2y] at ht
      exact Subtype.ext (H.noParallel e₁.1 e₂.1 (congrArg Subtype.val hs) (congrArg Subtype.val ht))

private lemma isCubic_prunedCombMap (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    (H.prunedCombMap x hux huy).toSimpleGraph.IsRegularOfDegree 3 := fun w ↦ by
  let M' := H.prunedCombMap x hux huy
  have hcard_src : Fintype.card {e : H.PrunedDart x // M'.src e = w} = 3 := by
    by_cases hw : w = ⟨u, hux.ne, huy.ne⟩
    · subst hw
      have hs_uv : H.planeMap.src (H.prunedParentDart x hux huy) = u := H.src_dartOfAdj _
      let e₁ : {e : H.PrunedDart x // M'.src e = ⟨u, hux.ne, huy.ne⟩} :=
        ⟨⟨H.inDart x, H.not_isRemovedDart_inDart_x x hux huy⟩,
          (H.prunedVertProj_eq_u_iff x hux huy _).mpr (Or.inr (Or.inl (H.src_inDart x)))⟩
      let e₂ : {e : H.PrunedDart x // M'.src e = ⟨u, hux.ne, huy.ne⟩} :=
        ⟨⟨H.outerDart (H.succLeaf x), H.not_isRemovedDart_outerDart_y x hux huy⟩,
          (H.prunedVertProj_eq_u_iff x hux huy _).mpr (Or.inr (Or.inr (H.src_outerDart _)))⟩
      let e₃ : {e : H.PrunedDart x // M'.src e = ⟨u, hux.ne, huy.ne⟩} :=
        ⟨⟨H.prunedParentDart x hux huy, H.not_isRemovedDart_parentDart x hux huy⟩,
          (H.prunedVertProj_eq_u_iff x hux huy _).mpr (Or.inl hs_uv)⟩
      have hxy : x.1 ≠ (H.succLeaf x).1 := fun h ↦ H.succLeaf_ne_self x (Subtype.ext h.symm)
      have h12 : e₁ ≠ e₂ := fun h ↦ hxy <| by
        have := congrArg (fun a ↦ H.planeMap.src a.1.1) h
        rwa [H.src_inDart, H.src_outerDart] at this
      have h13 : e₁ ≠ e₃ := fun h ↦ hux.ne.symm <| by
        have := congrArg (fun a ↦ H.planeMap.src a.1.1) h
        rwa [H.src_inDart, hs_uv] at this
      have h23 : e₂ ≠ e₃ := fun h ↦ huy.ne.symm <| by
        have := congrArg (fun a ↦ H.planeMap.src a.1.1) h
        rwa [H.src_outerDart, hs_uv] at this
      let S : Finset {e : H.PrunedDart x // M'.src e = ⟨u, hux.ne, huy.ne⟩} := {e₁, e₂, e₃}
      have hSuniv : S = Finset.univ := by
        ext a; simp only [S, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
        rcases (H.pruned_darts_at_uxy x hux huy a.1).mp
            ((H.prunedVertProj_eq_u_iff x hux huy _).mp a.2) with h | h | h
        · exact Or.inl (Subtype.ext (Subtype.ext h))
        · exact Or.inr (Or.inl (Subtype.ext (Subtype.ext h)))
        · exact Or.inr (Or.inr (Subtype.ext (Subtype.ext h)))
      rw [← Finset.card_univ, ← hSuniv, Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp [h12, h13]
    · have hwu : w.1 ≠ u := fun h ↦ hw (Subtype.ext h)
      have hnr_w : ∀ d : D, H.planeMap.src d = w.1 → ¬ H.IsRemovedDart x d := fun d hd hr ↦ by
        rcases (H.isRemovedDart_endpoints x hux huy hr).1 with h | h | h
        · exact hwu (hd.symm.trans h)
        · exact w.2.1 (hd.symm.trans h)
        · exact w.2.2 (hd.symm.trans h)
      let f : {e : H.PrunedDart x // M'.src e = w} ≃ {d : D // H.planeMap.src d = w.1} :=
        { toFun := fun e ↦ ⟨e.1.1, by
            have he := e.2
            have hnu : M'.src e.1 ≠ ⟨u, hux.ne, huy.ne⟩ := he.symm ▸ hw
            obtain ⟨_, hx, hy⟩ := not_uxy (mt (H.prunedVertProj_eq_u_iff x hux huy _).mpr hnu)
            change H.prunedVertProj x hux huy (H.planeMap.src e.1.1) = w at he
            rw [H.prunedVertProj_of_not_xy x hux huy hx hy] at he
            exact congrArg Subtype.val he⟩
          invFun := fun d ↦ ⟨⟨d.1, hnr_w d.1 d.2⟩, by
            change H.prunedVertProj x hux huy (H.planeMap.src d.1) = w
            rw [d.2, H.prunedVertProj_of_not_xy x hux huy w.2.1 w.2.2]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Fintype.card_congr f).trans (H.card_darts_at_src w.1)
  have hadj : ∀ e : {e : H.PrunedDart x // M'.src e = w}, M'.toSimpleGraph.Adj w (M'.tgt e.1) :=
    fun e ↦ ⟨fun h ↦ H.noLoop_prunedCombMap x hux huy e.1 (e.2.trans h), e.1, e.2, rfl⟩
  let g : {e : H.PrunedDart x // M'.src e = w} ≃ {z : H.PrunedVert x // M'.toSimpleGraph.Adj w z} :=
    { toFun := fun e ↦ ⟨M'.tgt e.1, hadj e⟩
      invFun := fun z ↦ ⟨z.2.2.choose, z.2.2.choose_spec.1⟩
      left_inv := fun e ↦ Subtype.ext <| H.noParallel_prunedCombMap hInt x hux huy _ _
        ((hadj e).2.choose_spec.1.trans e.2.symm) (hadj e).2.choose_spec.2
      right_inv := fun z ↦ Subtype.ext z.2.2.choose_spec.2 }
  exact (card_neighborSet_eq_degree (G := M'.toSimpleGraph) (v := w)).symm.trans
    ((Fintype.card_congr g.symm).trans hcard_src)

private noncomputable def prunedLeafEquiv (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    {w : H.PrunedVert x // (H.prunedTree x).degree w = 1} ≃ {z : H.Leaf // z ≠ x} where
  toFun w :=
    if hwu : w.1.1 = u then ⟨H.succLeaf x, H.succLeaf_ne_self x⟩
    else ⟨⟨w.1.1, (H.degree_prunedTree_of_ne x hux huy hwu).symm.trans w.2⟩,
      fun hx ↦ w.1.2.1 (congrArg Subtype.val hx)⟩
  invFun z :=
    if hzy : z.1 = H.succLeaf x then ⟨⟨u, hux.ne, huy.ne⟩, H.degree_prunedTree_parent x hux huy⟩
    else
      have hzu : z.1.1 ≠ u := fun h ↦ by
        have := H.degree_near_parent hux; have := z.1.2; rw [h] at *; omega
      have hzx : z.1.1 ≠ x.1 := fun h ↦ z.2 (Subtype.ext h)
      have hzy' : z.1.1 ≠ (H.succLeaf x).1 := fun h ↦ hzy (Subtype.ext h)
      ⟨⟨z.1.1, hzx, hzy'⟩, (H.degree_prunedTree_of_ne x hux huy hzu).trans z.1.2⟩
  left_inv w := by
    by_cases hwu : w.1.1 = u
    · simp only [hwu, ↓reduceDIte]; exact Subtype.ext (Subtype.ext hwu.symm)
    · have hny : (⟨w.1.1, (H.degree_prunedTree_of_ne x hux huy hwu).symm.trans w.2⟩ : H.Leaf) ≠
          H.succLeaf x := fun h ↦ w.1.2.2 (congrArg Subtype.val h)
      simp [hwu, hny]
  right_inv := fun ⟨z, hz⟩ ↦ by
    by_cases hzy : z = H.succLeaf x
    · subst hzy; simp
    · have hzu : z.1 ≠ u := fun h ↦ by
        have := H.degree_near_parent hux; have := z.2; rw [h] at *; omega
      simp [hzy, hzu]

private lemma not_isRemovedDart_outerDart_of_ne (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {z : H.Leaf} (hzx : z ≠ x) : ¬ H.IsRemovedDart x (H.outerDart z) := by
  have hu3 := H.degree_near_parent hux
  simp only [isRemovedDart_iff]
  rintro (h | h | h | h | h | h)
  · exact hzx (H.outerDart_injective h)
  · have hz : z = H.succLeaf x := Subtype.ext <| by
      have hs := congrArg H.planeMap.src h; rwa [H.src_outerDart, H.src_inDart] at hs
    exact H.inDart_ne_outerDart (H.succLeaf x) (hz ▸ h.symm)
  · have hs := congrArg H.planeMap.src h
    rw [H.src_outerDart, CombMap.src_α, H.tgt_treeDart,
      ← (H.tree_adj_leaf_iff x u).mp hux.symm] at hs
    have := z.2; rw [hs] at this; omega
  · have ht := congrArg H.planeMap.tgt h
    rw [← H.coe_succLeaf, H.tgt_treeDart, ← (H.tree_adj_leaf_iff x u).mp hux.symm] at ht
    have := (H.succLeaf z).2; rw [ht] at this; omega
  · have hs := congrArg H.planeMap.src h
    rw [H.src_outerDart, CombMap.src_α, H.tgt_treeDart,
      ← (H.tree_adj_leaf_iff (H.succLeaf x) u).mp huy.symm] at hs
    have := z.2; rw [hs] at this; omega
  · have ht := congrArg H.planeMap.tgt h
    rw [← H.coe_succLeaf, H.tgt_treeDart,
      ← (H.tree_adj_leaf_iff (H.succLeaf x) u).mp huy.symm] at ht
    have := (H.succLeaf z).2; rw [ht] at this; omega

private noncomputable def prunedOuterDart (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (w : {w : H.PrunedVert x // (H.prunedTree x).degree w = 1}) : H.PrunedDart x :=
  let z := H.prunedLeafEquiv x hux huy w
  ⟨H.outerDart z.1, H.not_isRemovedDart_outerDart_of_ne x hux huy z.2⟩

private lemma src_prunedOuterDart (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (w : {w : H.PrunedVert x // (H.prunedTree x).degree w = 1}) :
    (H.prunedCombMap x hux huy).src (H.prunedOuterDart x hux huy w) = w.1 := by
  change H.prunedVertProj x hux huy
    (H.planeMap.src (H.outerDart (H.prunedLeafEquiv x hux huy w).1)) = w.1
  rw [H.src_outerDart]
  by_cases hwu : w.1.1 = u
  · have hz : (H.prunedLeafEquiv x hux huy w).1 = H.succLeaf x := by simp [prunedLeafEquiv, hwu]
    rw [hz]
    exact ((H.prunedVertProj_eq_u_iff x hux huy _).mpr (Or.inr (Or.inr rfl))).trans
      (Subtype.ext hwu.symm)
  · have hz : (H.prunedLeafEquiv x hux huy w).1.1 = w.1.1 := by simp [prunedLeafEquiv, hwu]
    rw [hz, H.prunedVertProj_of_not_xy x hux huy w.1.2.1 w.1.2.2]

private lemma tgt_prunedOuterDart_isLeaf (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (w : {w : H.PrunedVert x // (H.prunedTree x).degree w = 1}) :
    (H.prunedTree x).degree
      ((H.prunedCombMap x hux huy).tgt (H.prunedOuterDart x hux huy w)) = 1 := by
  let z := (H.prunedLeafEquiv x hux huy w).1
  let s := H.succLeaf z
  change (H.prunedTree x).degree (H.prunedVertProj x hux huy (H.planeMap.tgt (H.outerDart z))) = 1
  rw [← H.coe_succLeaf]
  by_cases hs : s.1 = x.1 ∨ s.1 = (H.succLeaf x).1
  · rw [(H.prunedVertProj_eq_u_iff x hux huy s.1).mpr (Or.inr hs)]
    exact H.degree_prunedTree_parent x hux huy
  · rcases not_or.mp hs with ⟨hsx, hsy⟩
    have hsu : s.1 ≠ u := fun h ↦ by
      have := H.degree_near_parent hux; have := s.2; rw [h] at *; omega
    rw [H.prunedVertProj_of_not_xy x hux huy hsx hsy, H.degree_prunedTree_of_ne x hux huy hsu]
    exact s.2

private noncomputable def prunedCircuit (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    SimpleGraph (H.PrunedVert x) where
  Adj a b :=
    (∃ z, z.1 = a ∧ (H.prunedCombMap x hux huy).tgt (H.prunedOuterDart x hux huy z) = b) ∨
      (∃ z, z.1 = b ∧ (H.prunedCombMap x hux huy).tgt (H.prunedOuterDart x hux huy z) = a)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨z, rfl, hb⟩ | ⟨z, rfl, hb⟩ <;>
      exact H.noLoop_prunedCombMap x hux huy (H.prunedOuterDart x hux huy z)
        ((H.src_prunedOuterDart x hux huy z).trans hb.symm)⟩

private noncomputable instance instDecPrunedCircuit (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    DecidableRel (H.prunedCircuit x hux huy).Adj := Classical.decRel _

/-- Inductive planar pruning of a cubic Halin graph (`Manuscript.tex` lines 131–140, Figure 6
`biggersmaller.pdf`): when `2 ≤ Fintype.card H.InternalVert`, removing a clockwise consecutive
pair of near leaves `(x, H.succLeaf x)` and promoting their common neighbor `u` to a leaf yields
a smaller cubic Halin graph on `H.PrunedVert x` and `H.PrunedDart x`. -/
noncomputable def pruneNearLeaves (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    CubicHalinGraph (H.PrunedVert x) (H.PrunedDart x) where
  planeMap := H.prunedCombMap x hux huy
  isPlanar := H.isPlanar_prunedCombMap x hux huy
  noLoop := H.noLoop_prunedCombMap x hux huy
  noParallel := H.noParallel_prunedCombMap hInt x hux huy
  tree := H.prunedTree x
  isTree := H.isTree_prunedTree x hux huy
  no_deg_two w := by
    by_cases hwu : w.1 = u
    · rw [show w = ⟨u, hux.ne, huy.ne⟩ from Subtype.ext hwu, H.degree_prunedTree_parent x hux huy]
      omega
    · rw [H.degree_prunedTree_of_ne x hux huy hwu]; exact H.no_deg_two w.1
  circuit := H.prunedCircuit x hux huy
  disjoint_edges := by
    have hcard4 : 3 ≤ Fintype.card (H.PrunedVert x) := by
      have := H.card_prunedVert x; have := H.card_vert_eq; omega
    refine Set.disjoint_left.mpr fun e het hec ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have ht : (H.prunedTree x).Adj a b := by simpa using het
      have hc : (H.prunedCircuit x hux huy).Adj a b := by simpa using hec
      have hdeg : (H.prunedTree x).degree a = 1 ∧ (H.prunedTree x).degree b = 1 := by
        rcases hc with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
        · exact ⟨z.2, H.tgt_prunedOuterDart_isLeaf x hux huy z⟩
        · exact ⟨H.tgt_prunedOuterDart_isLeaf x hux huy z, z.2⟩
      exact no_adj_leaves_of_three_le_card (H.isTree_prunedTree x hux huy) hcard4 hdeg.1 hdeg.2 ht
  sup_eq := by
    let M' := H.prunedCombMap x hux huy
    let u' : H.PrunedVert x := ⟨u, hux.ne, huy.ne⟩
    apply le_antisymm
    · refine sup_le (H.prunedTree_le_prunedCombMap x hux huy) fun a b hc ↦ ?_
      rcases hc with ⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩
      · exact ⟨fun h ↦ H.noLoop_prunedCombMap x hux huy _
          ((H.src_prunedOuterDart x hux huy z).trans h),
          H.prunedOuterDart x hux huy z, H.src_prunedOuterDart x hux huy z, rfl⟩
      · exact (show M'.toSimpleGraph.Adj z.1 _ from
          ⟨fun h ↦ H.noLoop_prunedCombMap x hux huy _
            ((H.src_prunedOuterDart x hux huy z).trans h),
            H.prunedOuterDart x hux huy z, H.src_prunedOuterDart x hux huy z, rfl⟩).symm
    · have from_dart : ∀ e : H.PrunedDart x,
          (H.prunedTree x ⊔ H.prunedCircuit x hux huy).Adj (M'.src e) (M'.tgt e) := by
        have at_u : ∀ e : H.PrunedDart x, M'.src e = u' →
            (H.prunedTree x ⊔ H.prunedCircuit x hux huy).Adj u' (M'.tgt e) := fun e heu ↦ by
          rcases (H.pruned_darts_at_uxy x hux huy e).mp
              ((H.prunedVertProj_eq_u_iff x hux huy _).mp heu) with h | h | h
          · let p := H.succLeaf.symm x
            have hpx : p ≠ x := H.succLeaf_symm_ne_self x
            let z := (H.prunedLeafEquiv x hux huy).symm ⟨p, hpx⟩
            have hz_eq : H.prunedLeafEquiv x hux huy z = ⟨p, hpx⟩ :=
              (H.prunedLeafEquiv x hux huy).apply_symm_apply _
            have hp_xy : p.1 ≠ x.1 ∧ p.1 ≠ (H.succLeaf x).1 :=
              ⟨fun hx ↦ hpx (Subtype.ext hx),
               fun hy ↦ H.succLeaf_ne_succLeaf_symm x (Subtype.ext hy.symm)⟩
            have hte : M'.tgt e = z.1 := by
              change H.prunedVertProj x hux huy (H.planeMap.tgt e.1) = z.1
              rw [h, H.tgt_inDart, H.prunedVertProj_of_not_xy x hux huy hp_xy.1 hp_xy.2]
              have hpy : p ≠ H.succLeaf x := fun hy ↦ hp_xy.2 (congrArg Subtype.val hy)
              simp [z, prunedLeafEquiv, hpy]
            have htz : M'.tgt (H.prunedOuterDart x hux huy z) = u' := by
              change H.prunedVertProj x hux huy
                (H.planeMap.tgt (H.outerDart (H.prunedLeafEquiv x hux huy z).1)) = u'
              rw [hz_eq, ← H.coe_succLeaf, Equiv.apply_symm_apply]
              exact (H.prunedVertProj_eq_u_iff x hux huy x.1).mpr (Or.inr (Or.inl rfl))
            exact Or.inr (Or.inr ⟨z, hte.symm, htz⟩)
          · let z : {w : H.PrunedVert x // (H.prunedTree x).degree w = 1} :=
              ⟨u', H.degree_prunedTree_parent x hux huy⟩
            have hz_eq : (H.prunedLeafEquiv x hux huy z).1 = H.succLeaf x := by
              dsimp only [prunedLeafEquiv, z, u']; simp
            have hode : H.prunedOuterDart x hux huy z = e :=
              Subtype.ext (by simp [prunedOuterDart, hz_eq, h])
            exact Or.inr (Or.inl ⟨z, rfl, congrArg M'.tgt hode⟩)
          · have hte : M'.tgt e = ⟨H.pruneThirdNeighbor x hux huy,
                H.pruneThirdNeighbor_ne_leaf x hux huy,
                H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩ := by
              change H.prunedVertProj x hux huy (H.planeMap.tgt e.1) = _
              rw [h, prunedParentDart_def, H.tgt_dartOfAdj, H.prunedVertProj_of_not_xy x hux huy
                (H.pruneThirdNeighbor_ne_leaf x hux huy)
                (H.pruneThirdNeighbor_ne_succLeaf x hux huy)]
            rw [hte]; exact Or.inl (H.tree_adj_pruneThirdNeighbor x hux huy)
        intro e
        by_cases hs : M'.src e = u'
        · rw [hs]; exact at_u e hs
        · by_cases ht : M'.tgt e = u'
          · have hα := at_u (M'.α e) ht
            rw [CombMap.tgt_α] at hα; rw [ht]; exact hα.symm
          · obtain ⟨_, s1, s2⟩ := not_uxy (mt (H.prunedVertProj_eq_u_iff x hux huy _).mpr hs)
            obtain ⟨_, t1, t2⟩ := not_uxy (mt (H.prunedVertProj_eq_u_iff x hux huy _).mpr ht)
            have hsa : M'.src e = ⟨H.planeMap.src e.1, s1, s2⟩ :=
              H.prunedVertProj_of_not_xy x hux huy s1 s2
            have htb : M'.tgt e = ⟨H.planeMap.tgt e.1, t1, t2⟩ :=
              H.prunedVertProj_of_not_xy x hux huy t1 t2
            have hadjH : H.planeMap.toSimpleGraph.Adj (H.planeMap.src e.1) (H.planeMap.tgt e.1) :=
              ⟨H.noLoop e.1, e.1, rfl, rfl⟩
            rw [← H.sup_eq, sup_adj] at hadjH
            rw [hsa, htb]
            rcases hadjH with htr | hci
            · exact Or.inl htr
            · have lift_circ : ∀ (a b : H.PrunedVert x) (z : H.Leaf),
                  z.1 = a.1 → H.planeMap.tgt (H.outerDart z) = b.1 →
                  (H.prunedCircuit x hux huy).Adj a b := fun a b z hza hzb ↦ by
                have hzx : z ≠ x := fun h ↦ a.2.1 (hza.symm.trans (congrArg Subtype.val h))
                have hzy : z ≠ H.succLeaf x := fun h ↦
                  a.2.2 (hza.symm.trans (congrArg Subtype.val h))
                let z' := (H.prunedLeafEquiv x hux huy).symm ⟨z, hzx⟩
                have hz'_eq : (H.prunedLeafEquiv x hux huy z').1 = z :=
                  congrArg Subtype.val ((H.prunedLeafEquiv x hux huy).apply_symm_apply ⟨z, hzx⟩)
                have hz'_val : z'.1 = a := Subtype.ext (by simp [z', prunedLeafEquiv, hzy, hza])
                have htz' : M'.tgt (H.prunedOuterDart x hux huy z') = b := by
                  change H.prunedVertProj x hux huy
                    (H.planeMap.tgt (H.outerDart (H.prunedLeafEquiv x hux huy z').1)) = b
                  rw [hz'_eq, hzb, H.prunedVertProj_of_not_xy x hux huy b.2.1 b.2.2]
                exact Or.inl ⟨z', hz'_val, htz'⟩
              rcases (H.circuit_adj_iff _ _).mp hci with ⟨z, hza, hzb⟩ | ⟨z, hzb, hza⟩
              · exact Or.inr (lift_circ _ _ z hza hzb)
              · exact Or.inr (lift_circ _ _ z hzb hza).symm
      rintro a b ⟨_, e, rfl, rfl⟩; exact from_dart e
  outerDart := H.prunedOuterDart x hux huy
  src_outerDart := H.src_prunedOuterDart x hux huy
  tgt_outerDart_isLeaf := H.tgt_prunedOuterDart_isLeaf x hux huy
  outer_is_face_orbit w e := by
    rw [H.sameCycle_φ_prunedCombMap_iff x hux huy]
    change H.planeMap.φ.SameCycle (H.outerDart (H.prunedLeafEquiv x hux huy w).1) e.1 ↔ _
    rw [H.outer_is_face_orbit]
    constructor
    · rintro ⟨z, hz⟩
      have hzx : z ≠ x := fun h ↦
        e.2 (hz ▸ h ▸ by simp [isRemovedDart_iff])
      refine ⟨(H.prunedLeafEquiv x hux huy).symm ⟨z, hzx⟩, Subtype.ext ?_⟩
      change H.outerDart (H.prunedLeafEquiv x hux huy _).1 = e.1
      rwa [(H.prunedLeafEquiv x hux huy).apply_symm_apply]
    · rintro ⟨w', rfl⟩; exact ⟨(H.prunedLeafEquiv x hux huy w').1, rfl⟩
  circuit_adj_iff _ _ := Iff.rfl
  isCubic := H.isCubic_prunedCombMap hInt x hux huy

/-- The newly created leaf `⟨u, ...⟩` of `H.pruneNearLeaves hInt x hux huy`. -/
noncomputable def pruneNewLeaf (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    (H.pruneNearLeaves hInt x hux huy).Leaf :=
  ⟨⟨u, hux.ne, huy.ne⟩, H.degree_prunedTree_parent x hux huy⟩

@[simp]
theorem coe_pruneNewLeaf (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    ((H.pruneNewLeaf hInt x hux huy).1 : V) = u := by rfl

@[simp]
theorem tree_pruneNearLeaves_adj_iff (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (a b : H.PrunedVert x) :
    (H.pruneNearLeaves hInt x hux huy).tree.Adj a b ↔ H.tree.Adj a.1 b.1 := by rfl

theorem tree_pruneNearLeaves_adj_newLeaf_iff (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (w : H.PrunedVert x) :
    (H.pruneNearLeaves hInt x hux huy).tree.Adj (H.pruneNewLeaf hInt x hux huy).1 w ↔
      w = ⟨H.pruneThirdNeighbor x hux huy,
        H.pruneThirdNeighbor_ne_leaf x hux huy,
        H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩ := by
  refine ⟨fun huw ↦ Subtype.ext ?_, fun h ↦ h ▸ H.tree_adj_pruneThirdNeighbor x hux huy⟩
  have hm : w.1 ∈ H.tree.neighborFinset u \ {x.1, (H.succLeaf x).1} :=
    Finset.mem_sdiff.mpr ⟨(H.tree.mem_neighborFinset u w.1).mpr huw,
      fun hw ↦ (Finset.mem_insert.mp hw).elim w.2.1 (w.2.2 ∘ Finset.mem_singleton.mp)⟩
  rwa [H.mem_sdiff_pruneThirdNeighbor x hux huy, Finset.mem_singleton] at hm

/-- Lift a leaf `w ∉ {x, H.succLeaf x}` of `H` to the corresponding leaf of
`H.pruneNearLeaves hInt x hux huy`. -/
noncomputable def pruneLiftLeaf (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (w : H.Leaf) (hwx : w ≠ x) (hwy : w ≠ H.succLeaf x) :
    (H.pruneNearLeaves hInt x hux huy).Leaf :=
  ⟨⟨w.1, fun h ↦ hwx (Subtype.ext h), fun h ↦ hwy (Subtype.ext h)⟩,
    (H.degree_prunedTree_of_ne x hux huy fun hu ↦ by
      have := H.degree_near_parent hux; have := w.2; rw [hu] at *; omega).trans w.2⟩

@[simp]
theorem coe_pruneLiftLeaf (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (w : H.Leaf) (hwx : w ≠ x) (hwy : w ≠ H.succLeaf x) :
    ((H.pruneLiftLeaf hInt x hux huy w hwx hwy).1 : V) = w.1 := by rfl

theorem pruneLiftLeaf_ne_newLeaf (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (w : H.Leaf) (hwx : w ≠ x) (hwy : w ≠ H.succLeaf x) :
    H.pruneLiftLeaf hInt x hux huy w hwx hwy ≠ H.pruneNewLeaf hInt x hux huy := fun h ↦ by
  have hu : w.1 = u := congrArg (fun z ↦ z.1.1) h
  have := H.degree_near_parent hux; have := w.2; rw [hu] at *; omega

/-- Bijection between leaves `w ∉ {x, H.succLeaf x}` of `H` and leaves `≠ pruneNewLeaf` of
`H.pruneNearLeaves hInt x hux huy`. -/
noncomputable def pruneLeafEquiv (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    {w : H.Leaf // w ≠ x ∧ w ≠ H.succLeaf x} ≃
      {z : (H.pruneNearLeaves hInt x hux huy).Leaf //
        z ≠ H.pruneNewLeaf hInt x hux huy} where
  toFun w := ⟨H.pruneLiftLeaf hInt x hux huy w.1 w.2.1 w.2.2,
    H.pruneLiftLeaf_ne_newLeaf hInt x hux huy w.1 w.2.1 w.2.2⟩
  invFun z :=
    have hzu : z.1.1.1 ≠ u := fun h ↦ z.2 (Subtype.ext (Subtype.ext h))
    ⟨⟨z.1.1.1, (H.degree_prunedTree_of_ne x hux huy hzu).symm.trans z.1.2⟩,
      fun hx ↦ z.1.1.2.1 (congrArg Subtype.val hx),
      fun hy ↦ z.1.1.2.2 (congrArg Subtype.val hy)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_pruneLeafEquiv (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (w : {w : H.Leaf // w ≠ x ∧ w ≠ H.succLeaf x}) :
    (H.pruneLeafEquiv hInt x hux huy w).1 =
      H.pruneLiftLeaf hInt x hux huy w.1 w.2.1 w.2.2 := by
  dsimp only [pruneLeafEquiv]; rfl

@[simp]
theorem succLeaf_pruneNearLeaves_pred (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    (H.pruneNearLeaves hInt x hux huy).succLeaf
      (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
        (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm) =
      H.pruneNewLeaf hInt x hux huy := by
  apply Subtype.ext
  rw [HalinGraph.coe_succLeaf]
  have hpu : (H.succLeaf.symm x).1 ≠ u := fun h ↦ by
    have := H.degree_near_parent hux; have := (H.succLeaf.symm x).2; rw [h] at *; omega
  change H.prunedVertProj x hux huy
    (H.planeMap.tgt (H.outerDart (H.prunedLeafEquiv x hux huy _).1)) = ⟨u, hux.ne, huy.ne⟩
  have heq : (H.prunedLeafEquiv x hux huy
      (H.pruneLiftLeaf hInt x hux huy (H.succLeaf.symm x)
        (H.succLeaf_symm_ne_self x) (H.succLeaf_ne_succLeaf_symm x).symm)).1 =
      H.succLeaf.symm x := by
    ext; simp [prunedLeafEquiv, pruneLiftLeaf, hpu]
  rw [heq, ← H.coe_succLeaf, Equiv.apply_symm_apply]
  exact (H.prunedVertProj_eq_u_iff x hux huy x.1).mpr (Or.inr (Or.inl rfl))

@[simp]
theorem succLeaf_pruneNearLeaves_newLeaf (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    (H.pruneNearLeaves hInt x hux huy).succLeaf (H.pruneNewLeaf hInt x hux huy) =
      H.pruneLiftLeaf hInt x hux huy (H.succLeaf (H.succLeaf x))
        (fun h ↦ H.succLeaf_ne_succLeaf_symm x (by simpa using congrArg H.succLeaf.symm h))
        (H.succLeaf_ne_self (H.succLeaf x)) := by
  apply Subtype.ext
  rw [HalinGraph.coe_succLeaf]
  let q := H.succLeaf (H.succLeaf x)
  have hqx : q.1 ≠ x.1 := fun h ↦ H.succLeaf_ne_succLeaf_symm x
    (by simpa [q] using congrArg H.succLeaf.symm (Subtype.ext h))
  have hqy : q.1 ≠ (H.succLeaf x).1 := fun h ↦
    H.succLeaf_ne_self (H.succLeaf x) (Subtype.ext h)
  change H.prunedVertProj x hux huy
    (H.planeMap.tgt (H.outerDart (H.prunedLeafEquiv x hux huy _).1)) = _
  have heq : (H.prunedLeafEquiv x hux huy (H.pruneNewLeaf hInt x hux huy)).1 = H.succLeaf x := by
    dsimp only [prunedLeafEquiv, pruneNewLeaf]; simp
  rw [heq, ← H.coe_succLeaf, H.prunedVertProj_of_not_xy x hux huy hqx hqy]; rfl

@[simp]
theorem succLeaf_pruneNearLeaves_other (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (w : H.Leaf) (hwp : w ≠ H.succLeaf.symm x) (hwx : w ≠ x) (hwy : w ≠ H.succLeaf x) :
    (H.pruneNearLeaves hInt x hux huy).succLeaf
      (H.pruneLiftLeaf hInt x hux huy w hwx hwy) =
      H.pruneLiftLeaf hInt x hux huy (H.succLeaf w)
        (fun h ↦ hwp (by simpa using congrArg H.succLeaf.symm h))
        (fun h ↦ hwx (H.succLeaf.injective h)) := by
  apply Subtype.ext
  rw [HalinGraph.coe_succLeaf]
  have hwu : w.1 ≠ u := fun h ↦ by
    have := H.degree_near_parent hux; have := w.2; rw [h] at *; omega
  have hsx : (H.succLeaf w).1 ≠ x.1 := fun h ↦
    hwp (by simpa using congrArg H.succLeaf.symm (Subtype.ext h))
  have hsy : (H.succLeaf w).1 ≠ (H.succLeaf x).1 := fun h ↦
    hwx (H.succLeaf.injective (Subtype.ext h))
  change H.prunedVertProj x hux huy
    (H.planeMap.tgt (H.outerDart (H.prunedLeafEquiv x hux huy _).1)) = _
  have heq : (H.prunedLeafEquiv x hux huy (H.pruneLiftLeaf hInt x hux huy w hwx hwy)).1 = w := by
    ext; simp [prunedLeafEquiv, pruneLiftLeaf, hwu]
  rw [heq, ← H.coe_succLeaf, H.prunedVertProj_of_not_xy x hux huy hsx hsy]; rfl

@[simp]
theorem card_internalVert_pruneNearLeaves (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    Fintype.card (H.pruneNearLeaves hInt x hux huy).InternalVert + 1 =
      Fintype.card H.InternalVert := by
  have hV := H.card_prunedVert x
  have hc1 := (H.pruneNearLeaves hInt x hux huy).card_vert_eq
  have hc2 := H.card_vert_eq
  omega

end CubicHalinGraph


end Papers.arxiv_2102_07667

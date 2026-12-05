module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Martin Gronemann,
   Chrysanthi N. Raftopoulou, "On the Queue Number of Planar Graphs", arXiv:2106.08003,
   https://arxiv.org/abs/2106.08003. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2106_08003.StackTreeSector

/-!
# Sector–Polygon Order Isomorphism Around Every Interior Vertex of a `StackTree`

This module proves that around every interior vertex `u ∈ type3Verts (subtreeAt p)` of a
peeling-level component of a `StackTree`, there exists a constant cyclic shift `shift : Fin 3`
such that the shifted binary-tree sector order `sectorKeyLt (shiftSector shift _)` strictly
agrees with the counterclockwise outerplanar polygon cyclic distance order `tripleCycLo` on all
Type-3 child faces incident to `u`.

## Main results

* `Papers.arxiv_2106_08003.sectorKey_order_iso_tripleCycLo`: around every
  `u ∈ type3Verts (subtreeAt p)`, there exists `shift : Fin 3` such that
  `tripleCycLo pos u q₁ < tripleCycLo pos u q₂ ↔
   sectorKeyLt (shiftSector shift k₁) (shiftSector shift k₂)` for all incident Type-3 child faces.
-/

public section

namespace Papers.arxiv_2106_08003

section SectorCycAgreement

/-- `sectorKeyAtNode` monotonicity for an interior vertex `u ∈ type1Verts slot0 t`! -/
private lemma type1_sectorKey_mono {V : Type*} [DecidableEq V] (pos : V → ℕ) :
    ∀ (slot0 : Bool) (t : StackTree) (embed : StackNode t → V) (x vHi vLo : V)
      (u : StackNode t), u ∈ type1Verts slot0 t →
      Function.Injective embed →
      (vLo ≠ vHi ∧ ∀ w ∈ type1Verts slot0 t, embed w ≠ vLo ∧ embed w ≠ vHi) →
      -- `pos` increases strictly along `(u, vHi]`, then `[vLo, u)` (`0 < ... < pos vHi < pos vLo <
      -- ...`).
      (∀ w ∈ type1Verts slot0 t,
        ((type1Verts slot0 t).idxOf u < (type1Verts slot0 t).idxOf w → pos (embed w) < pos vHi) ∧
        ((type1Verts slot0 t).idxOf w < (type1Verts slot0 t).idxOf u → pos vLo < pos (embed w))) →
      pos vHi < pos vLo →
      (∀ w₁ ∈ type1Verts slot0 t, ∀ w₂ ∈ type1Verts slot0 t,
        (((type1Verts slot0 t).idxOf u < (type1Verts slot0 t).idxOf w₁ ∧
          (type1Verts slot0 t).idxOf w₁ < (type1Verts slot0 t).idxOf w₂) ∨
         ((type1Verts slot0 t).idxOf w₁ < (type1Verts slot0 t).idxOf w₂ ∧
          (type1Verts slot0 t).idxOf w₂ < (type1Verts slot0 t).idxOf u)) →
        pos (embed w₁) < pos (embed w₂)) →
      ∃ shift : Fin 3,
        ∀ q₁ ∈ type1ChildFaces slot0 t, ∀ q₂ ∈ type1ChildFaces slot0 t,
        ∀ k₁ k₂ : Fin 3 × List Bool,
          sectorKeyAtNode u q₁ = some k₁ → sectorKeyAtNode u q₂ = some k₂ →
          sectorKeyLt (shiftSector shift k₁) (shiftSector shift k₂) →
          let tr₁ := if slot0 then faceVertsAt embed x vHi vLo q₁
            else faceVertsAt embed vLo x vHi q₁
          let tr₂ := if slot0 then faceVertsAt embed x vHi vLo q₂
            else faceVertsAt embed vLo x vHi q₂
          (tr₁.1 ≠ tr₁.2.1 ∧ tr₁.2.1 ≠ tr₁.2.2 ∧ tr₁.2.2 ≠ tr₁.1) →
          (tr₂.1 ≠ tr₂.2.1 ∧ tr₂.2.1 ≠ tr₂.2.2 ∧ tr₂.2.2 ≠ tr₂.1) →
          tripleCycLo pos (embed u) tr₁ < tripleCycLo pos (embed u) tr₂ := by
  intro slot0 t
  induction t generalizing slot0 with
  | leaf => intro _ _ _ _ u hu; simp [type1Verts_leaf] at hu
  | node t0 t1 t2 ih0 ih1 ih2 =>
    intro embed x vHi vLo u hu hinj hdist hbounds hHiLo hmono
    -- Helper for index offsets in `LL.map fL ++ [.root] ++ LR.map fR`.
    have hidx_split : ∀ {sL sR : StackTree} (fL : StackNode sL → StackNode (.node t0 t1 t2))
        (fR : StackNode sR → StackNode (.node t0 t1 t2))
        (hfL : Function.Injective fL) (hfR : Function.Injective fR)
        (LL : List (StackNode sL)) (LR : List (StackNode sR)),
        type1Verts slot0 (.node t0 t1 t2) = LL.map fL ++ [.root] ++ LR.map fR →
        (∀ a, fL a ≠ .root) → (∀ b, fR b ≠ .root) → (∀ a b, fL a ≠ fR b) →
        (∀ w ∈ LL, (type1Verts slot0 (.node t0 t1 t2)).idxOf (fL w) = LL.idxOf w ∧
          (type1Verts slot0 (.node t0 t1 t2)).idxOf (fL w) < LL.length) ∧
        ((type1Verts slot0 (.node t0 t1 t2)).idxOf .root = LL.length) ∧
        (∀ w ∈ LR, (type1Verts slot0 (.node t0 t1 t2)).idxOf (fR w) =
          LL.length + 1 + LR.idxOf w) := by
      intro sL sR fL fR hfL hfR LL LR hEq hLr hRr hLR
      refine ⟨fun w hw ↦ ?_, ?_, fun w hw ↦ ?_⟩
      · have h1 : (type1Verts slot0 (.node t0 t1 t2)).idxOf (fL w) = LL.idxOf w := by
          rw [hEq, List.append_assoc, List.idxOf_append_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩),
            map_idxOf_inj fL hfL LL]
        exact ⟨h1, h1 ▸ List.idxOf_lt_length_iff.mpr hw⟩
      · rw [hEq, List.append_assoc,
          List.idxOf_append_of_notMem (fun hm ↦ by
            rcases List.mem_map.mp hm with ⟨a, _, h⟩; exact hLr a h)]; simp
      · have hnot : fR w ∉ LL.map fL ++ [.root] := by
          simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
          exact ⟨fun ⟨a, _, h⟩ ↦ hLR a w h, hRr w⟩
        rw [hEq, List.idxOf_append_of_notMem hnot, List.length_append, List.length_map,
          List.length_singleton, map_idxOf_inj fR hfR LR]
    cases slot0
    · -- `slot0 = false`: `(vLo, x, vHi)`, `type1Verts = t0.child0 ++ [.root] ++ t1.child1`.
      obtain ⟨hL_idx, hr_idx, hR_idx⟩ := hidx_split StackNode.child0 StackNode.child1
        (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
        (type1Verts false t0) (type1Verts true t1) (type1Verts_node_false t0 t1 t2)
        (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
      cases u with
      | root =>
        -- `shift = 1`: `go1` (sec 1 → 0) < `go2 .here` (sec 2 → 1) < `go0` (sec 0 → 2)!
        refine ⟨1, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt hne1 hne2 ↦ ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hne1 hne2 ⊢
        simp only [type1ChildFaces_node_false, List.mem_append, List.mem_map,
          List.mem_singleton] at hq₁ hq₂
        have hR_lt : ∀ w ∈ type1Verts true t1, pos (embed (.child1 w)) < pos vHi := fun w hw ↦
          (hbounds (.child1 w) (by simp [type1Verts_node_false, hw])).1
            (by rw [hr_idx, hR_idx w hw]; omega)
        have hL_gt : ∀ w ∈ type1Verts false t0, pos vLo < pos (embed (.child0 w)) := fun w hw ↦
          (hbounds (.child0 w) (by simp [type1Verts_node_false, hw])).2
            (by rw [hr_idx]; exact (hL_idx w hw).2)
        have hR_m : ∀ w₁ ∈ type1Verts true t1, ∀ w₂ ∈ type1Verts true t1,
            (type1Verts true t1).idxOf w₁ < (type1Verts true t1).idxOf w₂ →
            pos (embed (.child1 w₁)) < pos (embed (.child1 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
          hmono _ (by simp [type1Verts_node_false, hw₁]) _ (by simp [type1Verts_node_false, hw₂])
            (Or.inl ⟨by rw [hr_idx, hR_idx w₁ hw₁]; omega,
              by rw [hR_idx w₁ hw₁, hR_idx w₂ hw₂]; omega⟩)
        have hL_m : ∀ w₁ ∈ type1Verts false t0, ∀ w₂ ∈ type1Verts false t0,
            (type1Verts false t0).idxOf w₁ < (type1Verts false t0).idxOf w₂ →
            pos (embed (.child0 w₁)) < pos (embed (.child0 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
          hmono _ (by simp [type1Verts_node_false, hw₁]) _ (by simp [type1Verts_node_false, hw₂])
            (Or.inr ⟨by rw [(hL_idx w₁ hw₁).1, (hL_idx w₂ hw₂).1]; exact h,
              by rw [hr_idx]; exact (hL_idx w₂ hw₂).2⟩)
        have hmid_val : tripleCycLo pos (embed .root) (faceVertsAt embed vLo x vHi (.go2 .here)) =
            pos vHi := by
          have h1 := (hdist.2 .root (by simp [type1Verts_node_false])).2.symm
          have h2 := (hdist.2 .root (by simp [type1Verts_node_false])).1.symm
          rw [faceVertsAt_go2, faceVertsAt_here, tripleCycLo_of_thd _ _ _ h1 h2]
          dsimp only; omega
        have hR_bound : ∀ q' ∈ type1ChildFaces true t1, ∀ b', sectorBits 2 q' = some b' →
            let tr := faceVertsAt (embed ∘ .child1) x vHi (embed .root) q'
            (tr.1 ≠ tr.2.1 ∧ tr.2.1 ≠ tr.2.2 ∧ tr.2.2 ≠ tr.1) →
            tripleCycLo pos (embed .root) tr < pos vHi := by
          intro q' hq' b' hb' tr hnet
          dsimp only [tr] at hnet ⊢
          have hmem := memTriple_of_sectorBits_eq_some 2 (embed ∘ .child1) x vHi (embed .root) hb'
          have hvm := type1ChildFaces_verts_mem true t1 (embed ∘ .child1) x vHi (embed .root) q' hq'
          simp only [↓reduceIte] at hvm
          refine tripleCycLo_lt_of_bound pos (embed .root) hmem hnet
            fun z₁ z₂ h12 hz1 hz2 hm1 hm2 ↦ ?_
          have hcl : ∀ z, memTriple z (faceVertsAt (embed ∘ .child1) x vHi (embed .root) q') →
              z ≠ embed .root → z = vHi ∨ pos z < pos vHi := by
            intro z hmz hzn
            have hcl' : z = vHi ∨ z = embed .root ∨
                ∃ w ∈ type1Verts true t1, embed (.child1 w) = z := by
              rcases hmz with rfl | rfl | rfl
              · exact hvm.1
              · exact hvm.2.1
              · exact hvm.2.2
            rcases hcl' with rfl | rfl | ⟨w, hw, rfl⟩
            · exact Or.inl rfl
            · exact (hzn rfl).elim
            · exact Or.inr (hR_lt w hw)
          rcases hcl z₁ hm1 hz1 with rfl | h1 <;> rcases hcl z₂ hm2 hz2 with rfl | h2
          · exact (h12 rfl).elim
          · omega
          · omega
          · omega
        have hL_bound : ∀ q' ∈ type1ChildFaces false t0, ∀ b', sectorBits 2 q' = some b' →
            let tr := faceVertsAt (embed ∘ .child0) vLo x (embed .root) q'
            (tr.1 ≠ tr.2.1 ∧ tr.2.1 ≠ tr.2.2 ∧ tr.2.2 ≠ tr.1) →
            pos vLo ≤ tripleCycLo pos (embed .root) tr := by
          intro q' hq' b' hb' tr hnet
          dsimp only [tr] at hnet ⊢
          have hmem := memTriple_of_sectorBits_eq_some 2 (embed ∘ .child0) vLo x (embed .root) hb'
          have hvm := type1ChildFaces_verts_mem false t0 (embed ∘ .child0) x (embed .root) vLo
            q' hq'
          simp only [Bool.false_eq_true, ↓reduceIte] at hvm
          refine le_tripleCycLo_of_bound pos (embed .root) hmem hnet fun z hzn hmz ↦ ?_
          have hcl : z = embed .root ∨ z = vLo ∨
              ∃ w ∈ type1Verts false t0, embed (.child0 w) = z := by
            rcases hmz with rfl | rfl | rfl
            · exact hvm.1
            · exact hvm.2.1
            · exact hvm.2.2
          rcases hcl with rfl | rfl | ⟨w, hw, rfl⟩
          · exact (hzn rfl).elim
          · exact le_rfl
          · exact le_of_lt (hL_gt w hw)
        rcases hq₁ with (⟨q1', hq1', rfl⟩ | rfl) | ⟨q1', hq1', rfl⟩ <;>
          rcases hq₂ with (⟨q2', hq2', rfl⟩ | rfl) | ⟨q2', hq2', rfl⟩
        all_goals simp only [sectorKeyAtNode_root_go0, sectorKeyAtNode_root_go1,
          sectorKeyAtNode_root_go2, Option.map_eq_some_iff] at hk₁ hk₂
        all_goals rcases hk₁ with ⟨b₁, hb₁, rfl⟩; rcases hk₂ with ⟨b₂, hb₂, rfl⟩
        · have hblt : bitsLt b₁ b₂ := by
            rcases hlt with h | ⟨_, h⟩
            · simp only [shiftSector_fst] at h; exact absurd h (by decide)
            · exact h
          exact (type1_sectorBits_mono pos false t0 (embed ∘ .child0) x (embed .root) vLo
            (hinj.comp fun _ _ h ↦ by cases h; rfl) hL_m).2 hL_gt
            q1' hq1' q2' hq2' b₁ b₂ hb₁ hb₂ hblt
            ⟨(hdist.2 .root (by simp [type1Verts_node_false])).1.symm, fun w hw ↦
              ⟨(hdist.2 (.child0 w) (by simp [type1Verts_node_false, hw])).1, hinj.ne (by simp)⟩⟩
            hne1 hne2
        · rcases hlt with h | ⟨h, _⟩ <;>
            (simp only [shiftSector_fst] at h; exact absurd h (by decide))
        · rcases hlt with h | ⟨h, _⟩ <;>
            (simp only [shiftSector_fst] at h; exact absurd h (by decide))
        · rw [hmid_val]; exact lt_of_lt_of_le hHiLo (hL_bound q2' hq2' b₂ hb₂ hne2)
        · simp only [sectorBits_here, Option.some.injEq] at hb₁ hb₂; subst hb₁; subst hb₂
          exact (sectorKeyLt_irrefl _ hlt).elim
        · rcases hlt with h | ⟨h, _⟩ <;>
            (simp only [shiftSector_fst] at h; exact absurd h (by decide))
        · exact lt_trans (hR_bound q1' hq1' b₁ hb₁ hne1)
            (lt_of_lt_of_le hHiLo (hL_bound q2' hq2' b₂ hb₂ hne2))
        · rw [hmid_val]; exact hR_bound q1' hq1' b₁ hb₁ hne1
        · have hblt : bitsLt b₁ b₂ := by
            rcases hlt with h | ⟨_, h⟩
            · simp only [shiftSector_fst] at h; exact absurd h (by decide)
            · exact h
          exact (type1_sectorBits_mono pos true t1 (embed ∘ .child1) x vHi (embed .root)
            (hinj.comp fun _ _ h ↦ by cases h; rfl) hR_m).1 hR_lt
            q1' hq1' q2' hq2' b₁ b₂ hb₁ hb₂ hblt
            ⟨(hdist.2 .root (by simp [type1Verts_node_false])).2, fun w hw ↦
              ⟨hinj.ne (by simp), (hdist.2 (.child1 w) (by simp [type1Verts_node_false, hw])).2⟩⟩
            hne1 hne2
      | child0 u0 =>
        have hu0 : u0 ∈ type1Verts false t0 := by
          simp only [type1Verts_node_false, List.mem_append, List.mem_map,
            List.mem_singleton] at hu
          rcases hu with (⟨w, hw, h⟩ | h) | ⟨_, _, h⟩
          · cases h; exact hw
          · cases h
          · cases h
        obtain ⟨shift, hsh⟩ := ih0 false (embed ∘ .child0) x (embed .root) vLo u0 hu0
          (hinj.comp fun _ _ h ↦ by cases h; rfl)
          ⟨(hdist.2 .root (by simp [type1Verts_node_false])).1.symm, fun w hw ↦
            ⟨(hdist.2 (.child0 w) (by simp [type1Verts_node_false, hw])).1, hinj.ne (by simp)⟩⟩
          (fun w hw ↦ ⟨fun hlt ↦ hmono _ (by simp [type1Verts_node_false, hw]) .root
              (by simp [type1Verts_node_false])
              (Or.inl ⟨by rw [(hL_idx u0 hu0).1, (hL_idx w hw).1]; exact hlt,
                by rw [hr_idx]; exact (hL_idx w hw).2⟩),
            fun hlt ↦ (hbounds (.child0 w) (by simp [type1Verts_node_false, hw])).2
              (by rw [(hL_idx w hw).1, (hL_idx u0 hu0).1]; exact hlt)⟩)
          (lt_trans ((hbounds .root (by simp [type1Verts_node_false])).1
            (by rw [hr_idx]; exact (hL_idx u0 hu0).2)) hHiLo)
          (fun w₁ hw₁ w₂ hw₂ h ↦
            hmono _ (by simp [type1Verts_node_false, hw₁]) _ (by simp [type1Verts_node_false, hw₂])
              (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨by rw [(hL_idx u0 hu0).1, (hL_idx w₁ hw₁).1]; exact h1,
                      by rw [(hL_idx w₁ hw₁).1, (hL_idx w₂ hw₂).1]; exact h2⟩
                  · exact Or.inr ⟨by rw [(hL_idx w₁ hw₁).1, (hL_idx w₂ hw₂).1]; exact h1,
                      by rw [(hL_idx w₂ hw₂).1, (hL_idx u0 hu0).1]; exact h2⟩))
        refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt hne1 hne2 ↦ ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hne1 hne2 ⊢
        simp only [type1ChildFaces_node_false, List.mem_append, List.mem_map,
          List.mem_singleton] at hq₁ hq₂
        rcases hq₁ with (⟨q1', hq1', rfl⟩ | rfl) | ⟨q1', hq1', rfl⟩ <;>
          rcases hq₂ with (⟨q2', hq2', rfl⟩ | rfl) | ⟨q2', hq2', rfl⟩
        all_goals simp only [sectorKeyAtNode_child0_go0, sectorKeyAtNode_child0_go1,
          sectorKeyAtNode_child0_go2] at hk₁ hk₂
        · exact hsh q1' hq1' q2' hq2' k₁ k₂ hk₁ hk₂ hlt hne1 hne2
        all_goals first | cases hk₁ | cases hk₂
      | child1 u1 =>
        have hu1 : u1 ∈ type1Verts true t1 := by
          simp only [type1Verts_node_false, List.mem_append, List.mem_map,
            List.mem_singleton] at hu
          rcases hu with (⟨_, _, h⟩ | h) | ⟨w, hw, h⟩
          · cases h
          · cases h
          · cases h; exact hw
        obtain ⟨shift, hsh⟩ := ih1 true (embed ∘ .child1) x vHi (embed .root) u1 hu1
          (hinj.comp fun _ _ h ↦ by cases h; rfl)
          ⟨(hdist.2 .root (by simp [type1Verts_node_false])).2, fun w hw ↦
            ⟨hinj.ne (by simp), (hdist.2 (.child1 w) (by simp [type1Verts_node_false, hw])).2⟩⟩
          (fun w hw ↦ ⟨fun hlt ↦ (hbounds (.child1 w) (by simp [type1Verts_node_false, hw])).1
              (by rw [hR_idx u1 hu1, hR_idx w hw]; omega),
            fun hlt ↦ hmono .root (by simp [type1Verts_node_false]) _
              (by simp [type1Verts_node_false, hw])
              (Or.inr ⟨by rw [hr_idx, hR_idx w hw]; omega,
                by rw [hR_idx w hw, hR_idx u1 hu1]; omega⟩)⟩)
          (lt_trans hHiLo ((hbounds .root (by simp [type1Verts_node_false])).2
            (by rw [hr_idx, hR_idx u1 hu1]; omega)))
          (fun w₁ hw₁ w₂ hw₂ h ↦
            hmono _ (by simp [type1Verts_node_false, hw₁]) _ (by simp [type1Verts_node_false, hw₂])
              (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨by rw [hR_idx u1 hu1, hR_idx w₁ hw₁]; omega,
                      by rw [hR_idx w₁ hw₁, hR_idx w₂ hw₂]; omega⟩
                  · exact Or.inr ⟨by rw [hR_idx w₁ hw₁, hR_idx w₂ hw₂]; omega,
                      by rw [hR_idx w₂ hw₂, hR_idx u1 hu1]; omega⟩))
        refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt hne1 hne2 ↦ ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hne1 hne2 ⊢
        simp only [type1ChildFaces_node_false, List.mem_append, List.mem_map,
          List.mem_singleton] at hq₁ hq₂
        rcases hq₁ with (⟨q1', hq1', rfl⟩ | rfl) | ⟨q1', hq1', rfl⟩ <;>
          rcases hq₂ with (⟨q2', hq2', rfl⟩ | rfl) | ⟨q2', hq2', rfl⟩
        all_goals simp only [sectorKeyAtNode_child1_go0, sectorKeyAtNode_child1_go1,
          sectorKeyAtNode_child1_go2] at hk₁ hk₂
        all_goals try exact hsh q1' hq1' q2' hq2' k₁ k₂ hk₁ hk₂ hlt hne1 hne2
        all_goals first | cases hk₁ | cases hk₂
      | child2 _ =>
        simp only [type1Verts_node_false, List.mem_append, List.mem_map,
          List.mem_singleton] at hu
        rcases hu with (⟨_, _, h⟩ | h) | ⟨_, _, h⟩ <;> cases h
    · -- `slot0 = true`: `(x, vHi, vLo)`, `type1Verts = t2.child2 ++ [.root] ++ t0.child0`.
      obtain ⟨hL_idx, hr_idx, hR_idx⟩ := hidx_split StackNode.child2 StackNode.child0
        (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
        (type1Verts false t2) (type1Verts true t0) (type1Verts_node_true t0 t1 t2)
        (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
      cases u with
      | root =>
        -- `shift = 0`: `go0` (sec 0) < `go1 .here` (sec 1) < `go2` (sec 2)!
        refine ⟨0, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt hne1 hne2 ↦ ?_⟩
        simp only [↓reduceIte] at hne1 hne2 ⊢
        simp only [type1ChildFaces_node_true, List.mem_append, List.mem_map,
          List.mem_singleton] at hq₁ hq₂
        have hR_lt : ∀ w ∈ type1Verts true t0, pos (embed (.child0 w)) < pos vHi := fun w hw ↦
          (hbounds (.child0 w) (by simp [type1Verts_node_true, hw])).1
            (by rw [hr_idx, hR_idx w hw]; omega)
        have hL_gt : ∀ w ∈ type1Verts false t2, pos vLo < pos (embed (.child2 w)) := fun w hw ↦
          (hbounds (.child2 w) (by simp [type1Verts_node_true, hw])).2
            (by rw [hr_idx]; exact (hL_idx w hw).2)
        have hR_m : ∀ w₁ ∈ type1Verts true t0, ∀ w₂ ∈ type1Verts true t0,
            (type1Verts true t0).idxOf w₁ < (type1Verts true t0).idxOf w₂ →
            pos (embed (.child0 w₁)) < pos (embed (.child0 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
          hmono _ (by simp [type1Verts_node_true, hw₁]) _ (by simp [type1Verts_node_true, hw₂])
            (Or.inl ⟨by rw [hr_idx, hR_idx w₁ hw₁]; omega,
              by rw [hR_idx w₁ hw₁, hR_idx w₂ hw₂]; omega⟩)
        have hL_m : ∀ w₁ ∈ type1Verts false t2, ∀ w₂ ∈ type1Verts false t2,
            (type1Verts false t2).idxOf w₁ < (type1Verts false t2).idxOf w₂ →
            pos (embed (.child2 w₁)) < pos (embed (.child2 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
          hmono _ (by simp [type1Verts_node_true, hw₁]) _ (by simp [type1Verts_node_true, hw₂])
            (Or.inr ⟨by rw [(hL_idx w₁ hw₁).1, (hL_idx w₂ hw₂).1]; exact h,
              by rw [hr_idx]; exact (hL_idx w₂ hw₂).2⟩)
        have hmid_val : tripleCycLo pos (embed .root) (faceVertsAt embed x vHi vLo (.go1 .here)) =
            pos vHi := by
          have h1 := (hdist.2 .root (by simp [type1Verts_node_true])).2.symm
          have h2 := (hdist.2 .root (by simp [type1Verts_node_true])).1.symm
          rw [faceVertsAt_go1, faceVertsAt_here, tripleCycLo_of_thd _ _ _ h1 h2]
          dsimp only; omega
        have hR_bound : ∀ q' ∈ type1ChildFaces true t0, ∀ b', sectorBits 2 q' = some b' →
            let tr := faceVertsAt (embed ∘ .child0) x vHi (embed .root) q'
            (tr.1 ≠ tr.2.1 ∧ tr.2.1 ≠ tr.2.2 ∧ tr.2.2 ≠ tr.1) →
            tripleCycLo pos (embed .root) tr < pos vHi := by
          intro q' hq' b' hb' tr hnet
          dsimp only [tr] at hnet ⊢
          have hmem := memTriple_of_sectorBits_eq_some 2 (embed ∘ .child0) x vHi (embed .root) hb'
          have hvm := type1ChildFaces_verts_mem true t0 (embed ∘ .child0) x vHi (embed .root) q' hq'
          simp only [↓reduceIte] at hvm
          refine tripleCycLo_lt_of_bound pos (embed .root) hmem hnet
            fun z₁ z₂ h12 hz1 hz2 hm1 hm2 ↦ ?_
          have hcl : ∀ z, memTriple z (faceVertsAt (embed ∘ .child0) x vHi (embed .root) q') →
              z ≠ embed .root → z = vHi ∨ pos z < pos vHi := by
            intro z hmz hzn
            have hcl' : z = vHi ∨ z = embed .root ∨
                ∃ w ∈ type1Verts true t0, embed (.child0 w) = z := by
              rcases hmz with rfl | rfl | rfl
              · exact hvm.1
              · exact hvm.2.1
              · exact hvm.2.2
            rcases hcl' with rfl | rfl | ⟨w, hw, rfl⟩
            · exact Or.inl rfl
            · exact (hzn rfl).elim
            · exact Or.inr (hR_lt w hw)
          rcases hcl z₁ hm1 hz1 with rfl | h1 <;> rcases hcl z₂ hm2 hz2 with rfl | h2
          · exact (h12 rfl).elim
          · omega
          · omega
          · omega
        have hL_bound : ∀ q' ∈ type1ChildFaces false t2, ∀ b', sectorBits 2 q' = some b' →
            let tr := faceVertsAt (embed ∘ .child2) vLo x (embed .root) q'
            (tr.1 ≠ tr.2.1 ∧ tr.2.1 ≠ tr.2.2 ∧ tr.2.2 ≠ tr.1) →
            pos vLo ≤ tripleCycLo pos (embed .root) tr := by
          intro q' hq' b' hb' tr hnet
          dsimp only [tr] at hnet ⊢
          have hmem := memTriple_of_sectorBits_eq_some 2 (embed ∘ .child2) vLo x (embed .root) hb'
          have hvm := type1ChildFaces_verts_mem false t2 (embed ∘ .child2) x (embed .root) vLo
            q' hq'
          simp only [Bool.false_eq_true, ↓reduceIte] at hvm
          refine le_tripleCycLo_of_bound pos (embed .root) hmem hnet fun z hzn hmz ↦ ?_
          have hcl : z = embed .root ∨ z = vLo ∨
              ∃ w ∈ type1Verts false t2, embed (.child2 w) = z := by
            rcases hmz with rfl | rfl | rfl
            · exact hvm.1
            · exact hvm.2.1
            · exact hvm.2.2
          rcases hcl with rfl | rfl | ⟨w, hw, rfl⟩
          · exact (hzn rfl).elim
          · exact le_rfl
          · exact le_of_lt (hL_gt w hw)
        rcases hq₁ with (⟨q1', hq1', rfl⟩ | rfl) | ⟨q1', hq1', rfl⟩ <;>
          rcases hq₂ with (⟨q2', hq2', rfl⟩ | rfl) | ⟨q2', hq2', rfl⟩
        all_goals simp only [sectorKeyAtNode_root_go0, sectorKeyAtNode_root_go1,
          sectorKeyAtNode_root_go2, Option.map_eq_some_iff] at hk₁ hk₂
        all_goals rcases hk₁ with ⟨b₁, hb₁, rfl⟩; rcases hk₂ with ⟨b₂, hb₂, rfl⟩
        · have hblt : bitsLt b₁ b₂ := by
            rcases hlt with h | ⟨_, h⟩
            · simp only [shiftSector_fst] at h; exact absurd h (by decide)
            · exact h
          exact (type1_sectorBits_mono pos false t2 (embed ∘ .child2) x (embed .root) vLo
            (hinj.comp fun _ _ h ↦ by cases h; rfl) hL_m).2 hL_gt
            q1' hq1' q2' hq2' b₁ b₂ hb₁ hb₂ hblt
            ⟨(hdist.2 .root (by simp [type1Verts_node_true])).1.symm, fun w hw ↦
              ⟨(hdist.2 (.child2 w) (by simp [type1Verts_node_true, hw])).1, hinj.ne (by simp)⟩⟩
            hne1 hne2
        · rcases hlt with h | ⟨h, _⟩ <;>
            (simp only [shiftSector_fst] at h; exact absurd h (by decide))
        · rcases hlt with h | ⟨h, _⟩ <;>
            (simp only [shiftSector_fst] at h; exact absurd h (by decide))
        · rw [hmid_val]; exact lt_of_lt_of_le hHiLo (hL_bound q2' hq2' b₂ hb₂ hne2)
        · simp only [sectorBits_here, Option.some.injEq] at hb₁ hb₂; subst hb₁; subst hb₂
          exact (sectorKeyLt_irrefl _ hlt).elim
        · rcases hlt with h | ⟨h, _⟩ <;>
            (simp only [shiftSector_fst] at h; exact absurd h (by decide))
        · exact lt_trans (hR_bound q1' hq1' b₁ hb₁ hne1)
            (lt_of_lt_of_le hHiLo (hL_bound q2' hq2' b₂ hb₂ hne2))
        · rw [hmid_val]; exact hR_bound q1' hq1' b₁ hb₁ hne1
        · have hblt : bitsLt b₁ b₂ := by
            rcases hlt with h | ⟨_, h⟩
            · simp only [shiftSector_fst] at h; exact absurd h (by decide)
            · exact h
          exact (type1_sectorBits_mono pos true t0 (embed ∘ .child0) x vHi (embed .root)
            (hinj.comp fun _ _ h ↦ by cases h; rfl) hR_m).1 hR_lt
            q1' hq1' q2' hq2' b₁ b₂ hb₁ hb₂ hblt
            ⟨(hdist.2 .root (by simp [type1Verts_node_true])).2, fun w hw ↦
              ⟨hinj.ne (by simp), (hdist.2 (.child0 w) (by simp [type1Verts_node_true, hw])).2⟩⟩
            hne1 hne2
      | child0 u0 =>
        have hu0 : u0 ∈ type1Verts true t0 := by
          simp only [type1Verts_node_true, List.mem_append, List.mem_map,
            List.mem_singleton] at hu
          rcases hu with (⟨_, _, h⟩ | h) | ⟨w, hw, h⟩
          · cases h
          · cases h
          · cases h; exact hw
        obtain ⟨shift, hsh⟩ := ih0 true (embed ∘ .child0) x vHi (embed .root) u0 hu0
          (hinj.comp fun _ _ h ↦ by cases h; rfl)
          ⟨(hdist.2 .root (by simp [type1Verts_node_true])).2, fun w hw ↦
            ⟨hinj.ne (by simp), (hdist.2 (.child0 w) (by simp [type1Verts_node_true, hw])).2⟩⟩
          (fun w hw ↦ ⟨fun hlt ↦ (hbounds (.child0 w) (by simp [type1Verts_node_true, hw])).1
              (by rw [hR_idx u0 hu0, hR_idx w hw]; omega),
            fun hlt ↦ hmono .root (by simp [type1Verts_node_true]) _
              (by simp [type1Verts_node_true, hw])
              (Or.inr ⟨by rw [hr_idx, hR_idx w hw]; omega,
                by rw [hR_idx w hw, hR_idx u0 hu0]; omega⟩)⟩)
          (lt_trans hHiLo ((hbounds .root (by simp [type1Verts_node_true])).2
            (by rw [hr_idx, hR_idx u0 hu0]; omega)))
          (fun w₁ hw₁ w₂ hw₂ h ↦
            hmono _ (by simp [type1Verts_node_true, hw₁]) _ (by simp [type1Verts_node_true, hw₂])
              (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨by rw [hR_idx u0 hu0, hR_idx w₁ hw₁]; omega,
                      by rw [hR_idx w₁ hw₁, hR_idx w₂ hw₂]; omega⟩
                  · exact Or.inr ⟨by rw [hR_idx w₁ hw₁, hR_idx w₂ hw₂]; omega,
                      by rw [hR_idx w₂ hw₂, hR_idx u0 hu0]; omega⟩))
        refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt hne1 hne2 ↦ ?_⟩
        simp only [↓reduceIte] at hne1 hne2 ⊢
        simp only [type1ChildFaces_node_true, List.mem_append, List.mem_map,
          List.mem_singleton] at hq₁ hq₂
        rcases hq₁ with (⟨q1', hq1', rfl⟩ | rfl) | ⟨q1', hq1', rfl⟩ <;>
          rcases hq₂ with (⟨q2', hq2', rfl⟩ | rfl) | ⟨q2', hq2', rfl⟩
        all_goals simp only [sectorKeyAtNode_child0_go0, sectorKeyAtNode_child0_go1,
          sectorKeyAtNode_child0_go2] at hk₁ hk₂
        all_goals try exact hsh q1' hq1' q2' hq2' k₁ k₂ hk₁ hk₂ hlt hne1 hne2
        all_goals first | cases hk₁ | cases hk₂
      | child1 _ =>
        simp only [type1Verts_node_true, List.mem_append, List.mem_map,
          List.mem_singleton] at hu
        rcases hu with (⟨_, _, h⟩ | h) | ⟨_, _, h⟩ <;> cases h
      | child2 u2 =>
        have hu2 : u2 ∈ type1Verts false t2 := by
          simp only [type1Verts_node_true, List.mem_append, List.mem_map,
            List.mem_singleton] at hu
          rcases hu with (⟨w, hw, h⟩ | h) | ⟨_, _, h⟩
          · cases h; exact hw
          · cases h
          · cases h
        obtain ⟨shift, hsh⟩ := ih2 false (embed ∘ .child2) x (embed .root) vLo u2 hu2
          (hinj.comp fun _ _ h ↦ by cases h; rfl)
          ⟨(hdist.2 .root (by simp [type1Verts_node_true])).1.symm, fun w hw ↦
            ⟨(hdist.2 (.child2 w) (by simp [type1Verts_node_true, hw])).1, hinj.ne (by simp)⟩⟩
          (fun w hw ↦ ⟨fun hlt ↦ hmono _ (by simp [type1Verts_node_true, hw]) .root
              (by simp [type1Verts_node_true])
              (Or.inl ⟨by rw [(hL_idx u2 hu2).1, (hL_idx w hw).1]; exact hlt,
                by rw [hr_idx]; exact (hL_idx w hw).2⟩),
            fun hlt ↦ (hbounds (.child2 w) (by simp [type1Verts_node_true, hw])).2
              (by rw [(hL_idx w hw).1, (hL_idx u2 hu2).1]; exact hlt)⟩)
          (lt_trans ((hbounds .root (by simp [type1Verts_node_true])).1
            (by rw [hr_idx]; exact (hL_idx u2 hu2).2)) hHiLo)
          (fun w₁ hw₁ w₂ hw₂ h ↦
            hmono _ (by simp [type1Verts_node_true, hw₁]) _ (by simp [type1Verts_node_true, hw₂])
              (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨by rw [(hL_idx u2 hu2).1, (hL_idx w₁ hw₁).1]; exact h1,
                      by rw [(hL_idx w₁ hw₁).1, (hL_idx w₂ hw₂).1]; exact h2⟩
                  · exact Or.inr ⟨by rw [(hL_idx w₁ hw₁).1, (hL_idx w₂ hw₂).1]; exact h1,
                      by rw [(hL_idx w₂ hw₂).1, (hL_idx u2 hu2).1]; exact h2⟩))
        refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt hne1 hne2 ↦ ?_⟩
        simp only [↓reduceIte] at hne1 hne2 ⊢
        simp only [type1ChildFaces_node_true, List.mem_append, List.mem_map,
          List.mem_singleton] at hq₁ hq₂
        rcases hq₁ with (⟨q1', hq1', rfl⟩ | rfl) | ⟨q1', hq1', rfl⟩ <;>
          rcases hq₂ with (⟨q2', hq2', rfl⟩ | rfl) | ⟨q2', hq2', rfl⟩
        all_goals simp only [sectorKeyAtNode_child2_go0, sectorKeyAtNode_child2_go1,
          sectorKeyAtNode_child2_go2] at hk₁ hk₂
        · exact hsh q1' hq1' q2' hq2' k₁ k₂ hk₁ hk₂ hlt hne1 hne2
        all_goals first | cases hk₁ | cases hk₂

/-- `sectorKeyAtNode` monotonicity for an interior vertex `u ∈ type2Verts t` inside a Type-2 face
`(a, b, uOut)` where `uOut` precedes `type2Verts t` in cyclic order (so `pos` increases along
`type2Verts t` after `u`, then wraps past `uOut`,
  then increases along `type2Verts t` before `u`). -/
private lemma type2_sectorKey_mono {V : Type*} [DecidableEq V] (pos : V → ℕ) :
    ∀ (t : StackTree) (embed : StackNode t → V) (a b uOut : V)
      (u : StackNode t), u ∈ type2Verts t →
      Function.Injective embed →
      (∀ w ∈ type2Verts t, embed w ≠ uOut) →
      (∀ w ∈ type2Verts t,
        ((type2Verts t).idxOf u < (type2Verts t).idxOf w → pos (embed w) < pos uOut) ∧
        ((type2Verts t).idxOf w < (type2Verts t).idxOf u → pos uOut < pos (embed w))) →
      (∀ w₁ ∈ type2Verts t, ∀ w₂ ∈ type2Verts t,
        (((type2Verts t).idxOf u < (type2Verts t).idxOf w₁ ∧
          (type2Verts t).idxOf w₁ < (type2Verts t).idxOf w₂) ∨
         ((type2Verts t).idxOf w₁ < (type2Verts t).idxOf w₂ ∧
          (type2Verts t).idxOf w₂ < (type2Verts t).idxOf u)) →
        pos (embed w₁) < pos (embed w₂)) →
      ∃ shift : Fin 3,
        ∀ q₁ ∈ type2ChildFaces t, ∀ q₂ ∈ type2ChildFaces t,
        ∀ k₁ k₂ : Fin 3 × List Bool,
          sectorKeyAtNode u q₁ = some k₁ → sectorKeyAtNode u q₂ = some k₂ →
          sectorKeyLt (shiftSector shift k₁) (shiftSector shift k₂) →
          let tr₁ := faceVertsAt embed a b uOut q₁
          let tr₂ := faceVertsAt embed a b uOut q₂
          (tr₁.1 ≠ tr₁.2.1 ∧ tr₁.2.1 ≠ tr₁.2.2 ∧ tr₁.2.2 ≠ tr₁.1) →
          (tr₂.1 ≠ tr₂.2.1 ∧ tr₂.2.1 ≠ tr₂.2.2 ∧ tr₂.2.2 ≠ tr₂.1) →
          tripleCycLo pos (embed u) tr₁ < tripleCycLo pos (embed u) tr₂ := by
  intro t
  induction t with
  | leaf => intro _ _ _ _ u hu; simp [type2Verts_leaf] at hu
  | node t0 t1 t2 ih0 _ _ =>
    intro embed a b uOut u hu hinj hneu hbounds hmono
    let L2 := type1Verts false t2
    let L0 := type2Verts t0
    let L1 := type1Verts true t1
    let L := type2Verts (.node t0 t1 t2)
    have hidx2 : ∀ w ∈ L2, L.idxOf (.child2 w) = L2.idxOf w ∧ L.idxOf (.child2 w) < L2.length := by
      intro w hw
      have h1 : L.idxOf (.child2 w) = L2.idxOf w := by
        rw [show L = L2.map .child2 ++ ([.root] ++ L0.map .child0 ++ L1.map .child1)
          by simp [L, type2Verts_node, L2, L0, L1, List.append_assoc],
          List.idxOf_append_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩),
          map_idxOf_inj StackNode.child2 (fun _ _ h ↦ by cases h; rfl)]
      exact ⟨h1, h1 ▸ List.idxOf_lt_length_iff.mpr hw⟩
    have hidxr : L.idxOf .root = L2.length := by
      rw [show L = L2.map .child2 ++ ([.root] ++ (L0.map .child0 ++ L1.map .child1))
        by simp [L, type2Verts_node, L2, L0, L1, List.append_assoc],
        List.idxOf_append_of_notMem (fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h)]; simp
    have hidx0 : ∀ w ∈ L0, L.idxOf (.child0 w) = L2.length + 1 + L0.idxOf w ∧
        L.idxOf (.child0 w) < L2.length + 1 + L0.length := by
      intro w hw
      have hnot : (StackNode.child0 w : StackNode (.node t0 t1 t2)) ∉ L2.map .child2 ++ [.root]
        := by
        simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
        exact ⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩
      have h1 : L.idxOf (.child0 w) = L2.length + 1 + L0.idxOf w := by
        rw [show L = (L2.map .child2 ++ [.root]) ++ (L0.map .child0 ++ L1.map .child1)
          by simp [L, type2Verts_node, L2, L0, L1, List.append_assoc],
          List.idxOf_append_of_notMem hnot,
          List.idxOf_append_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩),
          List.length_append, List.length_map, List.length_singleton,
          map_idxOf_inj StackNode.child0 (fun _ _ h ↦ by cases h; rfl)]
      exact ⟨h1, by rw [h1]; have := List.idxOf_lt_length_iff.mpr hw; omega⟩
    have hidx1 : ∀ w ∈ L1, L.idxOf (.child1 w) = L2.length + 1 + L0.length + L1.idxOf w := by
      intro w hw
      have hnot : (StackNode.child1 w : StackNode (.node t0 t1 t2)) ∉
          L2.map .child2 ++ [.root] ++ L0.map .child0 := by
        simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
        exact ⟨⟨(fun ⟨_, _, h⟩ ↦ by cases h), (fun h ↦ by cases h)⟩, (fun ⟨_, _, h⟩ ↦ by cases h)⟩
      rw [show L = (L2.map .child2 ++ [.root] ++ L0.map .child0) ++ L1.map .child1
        by simp [L, type2Verts_node, L2, L0, L1],
        List.idxOf_append_of_notMem hnot, List.length_append, List.length_append,
        List.length_map, List.length_map, List.length_singleton,
        map_idxOf_inj StackNode.child1 (fun _ _ h ↦ by cases h; rfl)]
    dsimp only [L, L0, L1, L2] at hidx2 hidxr hidx0 hidx1
    have hmemL2 : ∀ w ∈ L2, (@StackNode.child2 t0 t1 t2 w) ∈ L := fun w hw ↦ by
      simp only [L, type2Verts_node, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨w, hw, rfl⟩))
    have hmemL0 : ∀ w ∈ L0, (@StackNode.child0 t0 t1 t2 w) ∈ L := fun w hw ↦ by
      simp only [L, type2Verts_node, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
    have hmemL1 : ∀ w ∈ L1, (@StackNode.child1 t0 t1 t2 w) ∈ L := fun w hw ↦ by
      simp only [L, type2Verts_node, List.mem_append, List.mem_map]
      exact Or.inr ⟨w, hw, rfl⟩
    cases u with
    | root =>
      -- `shift = 0`: `go0` (sec 0: `L0`) < `go1` (sec 1: `L1 ∪ {uOut}`) < `go2` (sec 2: `{uOut} ∪
      -- L2`)!
      refine ⟨0, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt hne1 hne2 ↦ ?_⟩
      simp only [type2ChildFaces_node, List.mem_append, List.mem_map] at hq₁ hq₂
      have h0_m : ∀ w₁ ∈ L0, ∀ w₂ ∈ L0, L0.idxOf w₁ < L0.idxOf w₂ →
          pos (embed (.child0 w₁)) < pos (embed (.child0 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
        hmono (.child0 w₁) (hmemL0 w₁ hw₁) (.child0 w₂) (hmemL0 w₂ hw₂)
          (Or.inl ⟨by rw [hidxr, (hidx0 w₁ hw₁).1]; omega,
            by rw [(hidx0 w₁ hw₁).1, (hidx0 w₂ hw₂).1]; dsimp only [L0] at h; omega⟩)
      have h1_m : ∀ w₁ ∈ L1, ∀ w₂ ∈ L1, L1.idxOf w₁ < L1.idxOf w₂ →
          pos (embed (.child1 w₁)) < pos (embed (.child1 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
        hmono (.child1 w₁) (hmemL1 w₁ hw₁) (.child1 w₂) (hmemL1 w₂ hw₂)
          (Or.inl ⟨by rw [hidxr, hidx1 w₁ hw₁]; omega,
            by rw [hidx1 w₁ hw₁, hidx1 w₂ hw₂]; dsimp only [L1] at h; omega⟩)
      have h2_m : ∀ w₁ ∈ L2, ∀ w₂ ∈ L2, L2.idxOf w₁ < L2.idxOf w₂ →
          pos (embed (.child2 w₁)) < pos (embed (.child2 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
        hmono (.child2 w₁) (hmemL2 w₁ hw₁) (.child2 w₂) (hmemL2 w₂ hw₂)
          (Or.inr ⟨by rw [(hidx2 w₁ hw₁).1, (hidx2 w₂ hw₂).1]; exact h,
            by rw [hidxr]; exact (hidx2 w₂ hw₂).2⟩)
      have h0_lt_1 : ∀ w0 ∈ L0, ∀ w1 ∈ L1, pos (embed (.child0 w0)) < pos (embed (.child1 w1)) :=
        fun w0 hw0 w1 hw1 ↦ hmono (.child0 w0) (hmemL0 w0 hw0) (.child1 w1) (hmemL1 w1 hw1)
          (Or.inl ⟨by rw [hidxr, (hidx0 w0 hw0).1]; omega,
            by rw [hidx1 w1 hw1]; exact lt_of_lt_of_le (hidx0 w0 hw0).2 (by omega)⟩)
      have h0_lt_u : ∀ w0 ∈ L0, pos (embed (.child0 w0)) < pos uOut := fun w0 hw0 ↦
        (hbounds (.child0 w0) (hmemL0 w0 hw0)).1
          (by rw [hidxr, (hidx0 w0 hw0).1]; omega)
      have h1_lt_u : ∀ w1 ∈ L1, pos (embed (.child1 w1)) < pos uOut := fun w1 hw1 ↦
        (hbounds (.child1 w1) (hmemL1 w1 hw1)).1
          (by rw [hidxr, hidx1 w1 hw1]; omega)
      have hu_lt_2 : ∀ w2 ∈ L2, pos uOut < pos (embed (.child2 w2)) := fun w2 hw2 ↦
        (hbounds (.child2 w2) (hmemL2 w2 hw2)).2
          (by rw [hidxr]; exact (hidx2 w2 hw2).2)
      rcases hq₁ with (⟨q1', hq1', rfl⟩ | ⟨q1', hq1', rfl⟩) | ⟨q1', hq1', rfl⟩ <;>
        rcases hq₂ with (⟨q2', hq2', rfl⟩ | ⟨q2', hq2', rfl⟩) | ⟨q2', hq2', rfl⟩
      all_goals simp only [sectorKeyAtNode_root_go0, sectorKeyAtNode_root_go1,
        sectorKeyAtNode_root_go2, Option.map_eq_some_iff] at hk₁ hk₂
      all_goals rcases hk₁ with ⟨b₁, hb₁, rfl⟩; rcases hk₂ with ⟨b₂, hb₂, rfl⟩
      · -- both in `go2` (sec 2)
        have hblt : bitsLt b₁ b₂ := by
          rcases hlt with h | ⟨_, h⟩
          · simp only [shiftSector_fst] at h; exact absurd h (by decide)
          · exact h
        exact (type1_sectorBits_mono pos false t2 (embed ∘ .child2) a (embed .root) uOut
          (hinj.comp fun _ _ h ↦ by cases h; rfl) h2_m).2 hu_lt_2
          q1' hq1' q2' hq2' b₁ b₂ hb₁ hb₂ hblt
          ⟨(hneu .root (by simp [type2Verts_node])).symm, fun w hw ↦
            ⟨hneu (.child2 w) (by simp [type2Verts_node, hw]), hinj.ne (by simp)⟩⟩
          hne1 hne2
      · rcases hlt with h | ⟨h, _⟩ <;>
          (simp only [shiftSector_fst] at h; exact absurd h (by decide))
      · rcases hlt with h | ⟨h, _⟩ <;>
          (simp only [shiftSector_fst] at h; exact absurd h (by decide))
      · -- `go0` (sec 0) < `go2` (sec 2): `go0` has verts `< pos uOut`, `go2` has `≥ pos uOut`.
        have hmem1 := memTriple_of_sectorBits_eq_some 2 (embed ∘ .child0) a b (embed .root) hb₁
        have hmem2 := memTriple_of_sectorBits_eq_some 2 (embed ∘ .child2) uOut a (embed .root) hb₂
        have hvm1 := type2ChildFaces_verts_mem t0 (embed ∘ .child0) a b (embed .root) q1' hq1'
        have hvm2 := type1ChildFaces_verts_mem false t2 (embed ∘ .child2) a (embed .root) uOut
          q2' hq2'
        simp only [Bool.false_eq_true, ↓reduceIte] at hvm2
        have h1 : tripleCycLo pos (embed .root)
          (faceVertsAt (embed ∘ .child0) a b (embed .root) q1') <
            pos uOut := by
          refine tripleCycLo_lt_of_bound pos (embed .root) hmem1 hne1 fun z₁ z₂ _ hz1 _ hm1 _ ↦ ?_
          have hcl : z₁ = embed .root ∨ ∃ w ∈ L0, embed (.child0 w) = z₁ := by
            rcases hm1 with rfl | rfl | rfl
            · exact hvm1.1
            · exact hvm1.2.1
            · exact hvm1.2.2
          rcases hcl with rfl | ⟨w, hw, rfl⟩
          · exact (hz1 rfl).elim
          · exact lt_of_le_of_lt (min_le_left _ _) (h0_lt_u w hw)
        have h2 : pos uOut ≤
            tripleCycLo pos (embed .root) (faceVertsAt (embed ∘ .child2) uOut a (embed .root) q2')
              := by
          refine le_tripleCycLo_of_bound pos (embed .root) hmem2 hne2 fun z hzn hmz ↦ ?_
          have hcl : z = embed .root ∨ z = uOut ∨ ∃ w ∈ L2, embed (.child2 w) = z := by
            rcases hmz with rfl | rfl | rfl
            · exact hvm2.1
            · exact hvm2.2.1
            · exact hvm2.2.2
          rcases hcl with rfl | rfl | ⟨w, hw, rfl⟩
          · exact (hzn rfl).elim
          · exact le_rfl
          · exact le_of_lt (hu_lt_2 w hw)
        exact lt_of_lt_of_le h1 h2
      · -- both in `go0` (sec 0)
        have hblt : bitsLt b₁ b₂ := by
          rcases hlt with h | ⟨_, h⟩
          · simp only [shiftSector_fst] at h; exact absurd h (by decide)
          · exact h
        exact type2_sectorBits_mono pos t0 (embed ∘ .child0) a b (embed .root)
          (hinj.comp fun _ _ h ↦ by cases h; rfl) h0_m (fun _ _ ↦ hinj.ne (by simp))
          q1' hq1' q2' hq2' b₁ b₂ hb₁ hb₂ hblt hne1 hne2
      · -- `go0` (sec 0) < `go1` (sec 1): `go0` non-root vertices lie in `L0`, `< L1 ∪ {uOut}`.
        have hmem1 := memTriple_of_sectorBits_eq_some 2 (embed ∘ .child0) a b (embed .root) hb₁
        have hmem2 := memTriple_of_sectorBits_eq_some 2 (embed ∘ .child1) b uOut (embed .root) hb₂
        have hvm1 := type2ChildFaces_verts_mem t0 (embed ∘ .child0) a b (embed .root) q1' hq1'
        have hvm2 := type1ChildFaces_verts_mem true t1 (embed ∘ .child1) b uOut (embed .root)
          q2' hq2'
        simp only [↓reduceIte] at hvm2
        -- Every non-root vertex of `tr₁` is in `L0`, and every non-root vertex of `tr₂` is in `L1 ∪
        -- {uOut}`.
        have h1_mem : ∀ z, z ≠ embed .root →
            memTriple z (faceVertsAt (embed ∘ .child0) a b (embed .root) q1') →
            ∃ w ∈ L0, embed (.child0 w) = z := by
          intro z hzn hmz
          have hcl : z = embed .root ∨ ∃ w ∈ L0, embed (.child0 w) = z := by
            rcases hmz with rfl | rfl | rfl
            · exact hvm1.1
            · exact hvm1.2.1
            · exact hvm1.2.2
          exact hcl.resolve_left hzn
        have h2_gt : ∀ w0 ∈ L0, ∀ z, z ≠ embed .root →
            memTriple z (faceVertsAt (embed ∘ .child1) b uOut (embed .root) q2') →
            pos (embed (.child0 w0)) < pos z := by
          intro w0 hw0 z hzn hmz
          have hcl : z = uOut ∨ z = embed .root ∨ ∃ w ∈ L1, embed (.child1 w) = z := by
            rcases hmz with rfl | rfl | rfl
            · exact hvm2.1
            · exact hvm2.2.1
            · exact hvm2.2.2
          rcases hcl with rfl | rfl | ⟨w1, hw1, rfl⟩
          · exact h0_lt_u w0 hw0
          · exact (hzn rfl).elim
          · exact h0_lt_1 w0 hw0 w1 hw1
        -- Pick the vertex achieving `tripleCycLo` of `tr₁`: it's in `L0`, strictly `<` both
        -- non-root vertices of `tr₂`!
        have hex1 : ∃ w0 ∈ L0, tripleCycLo pos (embed .root)
            (faceVertsAt (embed ∘ .child0) a b (embed .root) q1') ≤ pos (embed (.child0 w0)) := by
          dsimp only at hmem1
          rcases hmem1 with h1 | h2 | h3
          · obtain ⟨w0, hw0, hw0e⟩ := h1_mem _ (fun heq ↦ hne1.1 (h1.symm.trans heq.symm))
              (Or.inr (Or.inl rfl))
            refine ⟨w0, hw0, ?_⟩
            rw [tripleCycLo_of_fst pos _ _ h1.symm, hw0e]; exact min_le_left _ _
          · have h1n : (faceVertsAt (embed ∘ .child0) a b (embed .root) q1').1 ≠ embed .root :=
              fun heq ↦ hne1.1 (heq.trans h2)
            obtain ⟨w0, hw0, hw0e⟩ := h1_mem _ h1n (Or.inl rfl)
            refine ⟨w0, hw0, ?_⟩
            rw [tripleCycLo_of_snd pos _ _ h1n h2.symm, hw0e]; exact min_le_left _ _
          · have h1n : (faceVertsAt (embed ∘ .child0) a b (embed .root) q1').1 ≠ embed .root :=
              fun heq ↦ hne1.2.2 (h3.symm.trans heq.symm)
            have h2n : (faceVertsAt (embed ∘ .child0) a b (embed .root) q1').2.1 ≠ embed .root :=
              fun heq ↦ hne1.2.1 (heq.trans h3)
            obtain ⟨w0, hw0, hw0e⟩ := h1_mem _ h1n (Or.inl rfl)
            refine ⟨w0, hw0, ?_⟩
            rw [tripleCycLo_of_thd pos _ _ h1n h2n, hw0e]; exact min_le_left _ _
        obtain ⟨w0, hw0, hle1⟩ := hex1
        have hlt2 := le_tripleCycLo_of_bound pos (embed .root) hmem2 hne2
          (M := pos (embed (.child0 w0)) + 1) fun z hzn hmz ↦ h2_gt w0 hw0 z hzn hmz
        exact lt_of_le_of_lt hle1 (Nat.lt_of_succ_le hlt2)
      · -- `go1` (sec 1) < `go2` (sec 2): `go1` has `min < pos uOut ≤ min(go2)`!
        have hmem1 := memTriple_of_sectorBits_eq_some 2 (embed ∘ .child1) b uOut (embed .root) hb₁
        have hmem2 := memTriple_of_sectorBits_eq_some 2 (embed ∘ .child2) uOut a (embed .root) hb₂
        have hvm1 := type1ChildFaces_verts_mem true t1 (embed ∘ .child1) b uOut (embed .root)
          q1' hq1'
        have hvm2 := type1ChildFaces_verts_mem false t2 (embed ∘ .child2) a (embed .root) uOut
          q2' hq2'
        simp only [Bool.false_eq_true, ↓reduceIte] at hvm1 hvm2
        have h1 : tripleCycLo pos (embed .root)
            (faceVertsAt (embed ∘ .child1) b uOut (embed .root) q1') < pos uOut := by
          refine tripleCycLo_lt_of_bound pos (embed .root) hmem1 hne1
            fun z₁ z₂ h12 hz1 hz2 hm1 hm2 ↦ ?_
          have hcl : ∀ z, memTriple z (faceVertsAt (embed ∘ .child1) b uOut (embed .root) q1') →
              z ≠ embed .root → z = uOut ∨ pos z < pos uOut := by
            intro z hmz hzn
            have hcl' : z = uOut ∨ z = embed .root ∨ ∃ w ∈ L1, embed (.child1 w) = z := by
              rcases hmz with rfl | rfl | rfl
              · exact hvm1.1
              · exact hvm1.2.1
              · exact hvm1.2.2
            rcases hcl' with rfl | rfl | ⟨w, hw, rfl⟩
            · exact Or.inl rfl
            · exact (hzn rfl).elim
            · exact Or.inr (h1_lt_u w hw)
          rcases hcl z₁ hm1 hz1 with rfl | ha' <;> rcases hcl z₂ hm2 hz2 with rfl | hb'
          · exact (h12 rfl).elim
          · omega
          · omega
          · omega
        have h2 : pos uOut ≤
            tripleCycLo pos (embed .root) (faceVertsAt (embed ∘ .child2) uOut a (embed .root) q2')
              := by
          refine le_tripleCycLo_of_bound pos (embed .root) hmem2 hne2 fun z hzn hmz ↦ ?_
          have hcl : z = embed .root ∨ z = uOut ∨ ∃ w ∈ L2, embed (.child2 w) = z := by
            rcases hmz with rfl | rfl | rfl
            · exact hvm2.1
            · exact hvm2.2.1
            · exact hvm2.2.2
          rcases hcl with rfl | rfl | ⟨w, hw, rfl⟩
          · exact (hzn rfl).elim
          · exact le_rfl
          · exact le_of_lt (hu_lt_2 w hw)
        exact lt_of_lt_of_le h1 h2
      · rcases hlt with h | ⟨h, _⟩ <;>
          (simp only [shiftSector_fst] at h; exact absurd h (by decide))
      · -- both in `go1` (sec 1)
        have hblt : bitsLt b₁ b₂ := by
          rcases hlt with h | ⟨_, h⟩
          · simp only [shiftSector_fst] at h; exact absurd h (by decide)
          · exact h
        exact (type1_sectorBits_mono pos true t1 (embed ∘ .child1) b uOut (embed .root)
          (hinj.comp fun _ _ h ↦ by cases h; rfl) h1_m).1 h1_lt_u
          q1' hq1' q2' hq2' b₁ b₂ hb₁ hb₂ hblt
          ⟨hneu .root (by simp [type2Verts_node]), fun w hw ↦
            ⟨hinj.ne (by simp), hneu (.child1 w) (by simp [type2Verts_node, hw])⟩⟩
          hne1 hne2
    | child0 u0 =>
      have hu0 : u0 ∈ L0 := by
        simp only [type2Verts_node, List.mem_append, List.mem_map, List.mem_singleton] at hu
        rcases hu with ((⟨_, _, h⟩ | h) | ⟨w, hw, h⟩) | ⟨_, _, h⟩ <;> cases h; exact hw
      obtain ⟨shift, hsh⟩ := ih0 (embed ∘ .child0) a b (embed .root) u0 hu0
        (hinj.comp fun _ _ h ↦ by cases h; rfl) (fun _ _ ↦ hinj.ne (by simp))
        (fun w hw ↦ ⟨fun hlt ↦ lt_trans
            ((hbounds (.child0 w) (by simp [type2Verts_node, hw])).1
              (by rw [(hidx0 u0 hu0).1, (hidx0 w hw).1]; omega))
            ((hbounds .root (by simp [type2Verts_node])).2
              (by rw [hidxr, (hidx0 u0 hu0).1]; omega)),
          fun hlt ↦ hmono .root (by simp [type2Verts_node]) (.child0 w)
            (by simp [type2Verts_node, hw])
            (Or.inr ⟨by rw [hidxr, (hidx0 w hw).1]; omega,
              by rw [(hidx0 w hw).1, (hidx0 u0 hu0).1]; omega⟩)⟩)
        (fun w₁ hw₁ w₂ hw₂ h ↦
          hmono _ (by simp [type2Verts_node, hw₁]) _ (by simp [type2Verts_node, hw₂])
            (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨by rw [(hidx0 u0 hu0).1, (hidx0 w₁ hw₁).1]; omega,
                    by rw [(hidx0 w₁ hw₁).1, (hidx0 w₂ hw₂).1]; omega⟩
                · exact Or.inr ⟨by rw [(hidx0 w₁ hw₁).1, (hidx0 w₂ hw₂).1]; omega,
                    by rw [(hidx0 w₂ hw₂).1, (hidx0 u0 hu0).1]; omega⟩))
      refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt hne1 hne2 ↦ ?_⟩
      simp only [type2ChildFaces_node, List.mem_append, List.mem_map] at hq₁ hq₂
      rcases hq₁ with (⟨q1', hq1', rfl⟩ | ⟨q1', hq1', rfl⟩) | ⟨q1', hq1', rfl⟩ <;>
        rcases hq₂ with (⟨q2', hq2', rfl⟩ | ⟨q2', hq2', rfl⟩) | ⟨q2', hq2', rfl⟩
      all_goals simp only [sectorKeyAtNode_child0_go0, sectorKeyAtNode_child0_go1,
        sectorKeyAtNode_child0_go2] at hk₁ hk₂
      all_goals try exact hsh q1' hq1' q2' hq2' k₁ k₂ hk₁ hk₂ hlt hne1 hne2
      all_goals first | cases hk₁ | cases hk₂
    | child1 u1 =>
      have hu1 : u1 ∈ L1 := by
        simp only [type2Verts_node, List.mem_append, List.mem_map, List.mem_singleton] at hu
        rcases hu with ((⟨_, _, h⟩ | h) | ⟨_, _, h⟩) | ⟨w, hw, h⟩ <;> cases h; exact hw
      obtain ⟨shift, hsh⟩ := type1_sectorKey_mono pos true t1 (embed ∘ .child1) b uOut (embed .root)
        u1 hu1 (hinj.comp fun _ _ h ↦ by cases h; rfl)
        ⟨hneu .root (by simp [type2Verts_node]), fun w hw ↦
          ⟨hinj.ne (by simp), hneu (.child1 w) (by simp [type2Verts_node, hw])⟩⟩
        (fun w hw ↦ ⟨fun hlt ↦ (hbounds (.child1 w) (by simp [type2Verts_node, hw])).1
            (by rw [hidx1 u1 hu1, hidx1 w hw]; omega),
          fun hlt ↦ hmono .root (by simp [type2Verts_node]) (.child1 w)
            (by simp [type2Verts_node, hw])
            (Or.inr ⟨by rw [hidxr, hidx1 w hw]; omega,
              by rw [hidx1 w hw, hidx1 u1 hu1]; omega⟩)⟩)
        ((hbounds .root (by simp [type2Verts_node])).2 (by rw [hidxr, hidx1 u1 hu1]; omega))
        (fun w₁ hw₁ w₂ hw₂ h ↦
          hmono _ (by simp [type2Verts_node, hw₁]) _ (by simp [type2Verts_node, hw₂])
            (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨by rw [hidx1 u1 hu1, hidx1 w₁ hw₁]; omega,
                    by rw [hidx1 w₁ hw₁, hidx1 w₂ hw₂]; omega⟩
                · exact Or.inr ⟨by rw [hidx1 w₁ hw₁, hidx1 w₂ hw₂]; omega,
                    by rw [hidx1 w₂ hw₂, hidx1 u1 hu1]; omega⟩))
      refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt hne1 hne2 ↦ ?_⟩
      simp only [type2ChildFaces_node, List.mem_append, List.mem_map] at hq₁ hq₂
      rcases hq₁ with (⟨q1', hq1', rfl⟩ | ⟨q1', hq1', rfl⟩) | ⟨q1', hq1', rfl⟩ <;>
        rcases hq₂ with (⟨q2', hq2', rfl⟩ | ⟨q2', hq2', rfl⟩) | ⟨q2', hq2', rfl⟩
      all_goals simp only [sectorKeyAtNode_child1_go0, sectorKeyAtNode_child1_go1,
        sectorKeyAtNode_child1_go2] at hk₁ hk₂
      all_goals try exact hsh q1' hq1' q2' hq2' k₁ k₂ hk₁ hk₂ hlt hne1 hne2
      all_goals first | cases hk₁ | cases hk₂
    | child2 u2 =>
      have hu2 : u2 ∈ L2 := by
        simp only [type2Verts_node, List.mem_append, List.mem_map, List.mem_singleton] at hu
        rcases hu with ((⟨w, hw, h⟩ | h) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h; exact hw
      obtain ⟨shift, hsh⟩ := type1_sectorKey_mono pos false t2 (embed ∘ .child2) a (embed .root)
        uOut u2 hu2 (hinj.comp fun _ _ h ↦ by cases h; rfl)
        ⟨(hneu .root (by simp [type2Verts_node])).symm, fun w hw ↦
          ⟨hneu (.child2 w) (by simp [type2Verts_node, hw]), hinj.ne (by simp)⟩⟩
        (fun w hw ↦ ⟨fun hlt ↦ hmono (.child2 w) (by simp [type2Verts_node, hw]) .root
            (by simp [type2Verts_node])
            (Or.inl ⟨by rw [(hidx2 u2 hu2).1, (hidx2 w hw).1]; exact hlt,
              by rw [hidxr]; exact (hidx2 w hw).2⟩),
          fun hlt ↦ (hbounds (.child2 w) (by simp [type2Verts_node, hw])).2
            (by rw [(hidx2 w hw).1, (hidx2 u2 hu2).1]; exact hlt)⟩)
        ((hbounds .root (by simp [type2Verts_node])).1 (by rw [hidxr]; exact (hidx2 u2 hu2).2))
        (fun w₁ hw₁ w₂ hw₂ h ↦
          hmono _ (by simp [type2Verts_node, hw₁]) _ (by simp [type2Verts_node, hw₂])
            (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨by rw [(hidx2 u2 hu2).1, (hidx2 w₁ hw₁).1]; exact h1,
                    by rw [(hidx2 w₁ hw₁).1, (hidx2 w₂ hw₂).1]; exact h2⟩
                · exact Or.inr ⟨by rw [(hidx2 w₁ hw₁).1, (hidx2 w₂ hw₂).1]; exact h1,
                    by rw [(hidx2 w₂ hw₂).1, (hidx2 u2 hu2).1]; exact h2⟩))
      refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt hne1 hne2 ↦ ?_⟩
      simp only [type2ChildFaces_node, List.mem_append, List.mem_map] at hq₁ hq₂
      rcases hq₁ with (⟨q1', hq1', rfl⟩ | ⟨q1', hq1', rfl⟩) | ⟨q1', hq1', rfl⟩ <;>
        rcases hq₂ with (⟨q2', hq2', rfl⟩ | ⟨q2', hq2', rfl⟩) | ⟨q2', hq2', rfl⟩
      all_goals simp only [sectorKeyAtNode_child2_go0, sectorKeyAtNode_child2_go1,
        sectorKeyAtNode_child2_go2] at hk₁ hk₂
      · exact hsh q1' hq1' q2' hq2' k₁ k₂ hk₁ hk₂ hlt hne1 hne2
      all_goals first | cases hk₁ | cases hk₂

/-- **Main Sector–Polygon Order Isomorphism Theorem**: for any Type-3 face `p : FacePos T` and any
vertex `u ∈ type3Verts (subtreeAt p)` of its next-level outerplanar component, there exists a
constant cyclic shift `shift : Fin 3` such that on all Type-3 child faces
`q₁, q₂ ∈ type3ChildFaces (subtreeAt p)` incident to `u`, the counterclockwise polygon cyclic
distance order `tripleCycLo` agrees strictly with the shifted binary-tree sector order
`sectorKeyLt (shiftSector shift _)`. -/
theorem sectorKey_order_iso_tripleCycLo (T : StackTree) (p : FacePos T)
    (u : StackNode (subtreeAt p)) (hu : u ∈ type3Verts (subtreeAt p)) :
    let L := type3Verts (subtreeAt p)
    let pos : StackVert T → ℕ := fun v ↦
      match v with
      | Sum.inl _ => 0
      | Sum.inr z =>
        if hz : inSubFace p z then
          cycPos L.length (L.idxOf u) (L.idxOf (subNodeOfIn p z hz))
        else 0
    ∃ shift : Fin 3,
      ∀ q₁ ∈ type3ChildFaces (subtreeAt p), ∀ q₂ ∈ type3ChildFaces (subtreeAt p),
      ∀ k₁ k₂ : Fin 3 × List Bool,
        sectorKeyAtNode u q₁ = some k₁ → sectorKeyAtNode u q₂ = some k₂ →
        (tripleCycLo pos (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q₁)) <
          tripleCycLo pos (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q₂)) ↔
        sectorKeyLt (shiftSector shift k₁) (shiftSector shift k₂)) := by
  intro L pos
  have hpos_lift : ∀ w : StackNode (subtreeAt p),
      pos (Sum.inr (liftNodeAt p w)) = cycPos L.length (L.idxOf u) (L.idxOf w) := fun w ↦ by
    have hin : inSubFace p (liftNodeAt p w) := inSubFace_liftNodeAt p w
    have hsub : subNodeOfIn p (liftNodeAt p w) hin = w :=
      liftNodeAt_injective p (liftNodeAt_subNodeOfIn p (liftNodeAt p w) hin)
    simp only [pos, hin, ↓reduceDIte, hsub]
  -- Reduce to the forward implication `sectorKeyLt → tripleCycLo < tripleCycLo`.
  suffices hfwd : ∃ shift : Fin 3,
      ∀ q₁ ∈ type3ChildFaces (subtreeAt p), ∀ q₂ ∈ type3ChildFaces (subtreeAt p),
      ∀ k₁ k₂ : Fin 3 × List Bool,
        sectorKeyAtNode u q₁ = some k₁ → sectorKeyAtNode u q₂ = some k₂ →
        sectorKeyLt (shiftSector shift k₁) (shiftSector shift k₂) →
        tripleCycLo pos (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q₁)) <
          tripleCycLo pos (Sum.inr (liftNodeAt p u)) (faceVerts T (liftPosAt p q₂)) by
    obtain ⟨shift, hsh⟩ := hfwd
    refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ ↦ ⟨fun hlt ↦ ?_,
      hsh q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂⟩⟩
    rcases sectorKeyLt_trichotomy (shiftSector shift k₁) (shiftSector shift k₂) with h | heq | hgt
    · exact h
    · have hk : k₁ = k₂ := shiftSector_injective shift heq
      subst hk
      have hq : q₁ = q₂ := sectorKeyAtNode_injective u hk₁ hk₂
      subst hq; exact (lt_irrefl _ hlt).elim
    · exact (lt_asymm hlt (hsh q₂ hq₂ q₁ hq₁ k₂ k₁ hk₂ hk₁ hgt)).elim
  -- Rewrite `faceVerts T (liftPosAt p q)` via `faceVertsAt_liftPosAt`.
  set trP := faceVerts T p
  have hfv : ∀ q : FacePos (subtreeAt p),
      faceVerts T (liftPosAt p q) =
        faceVertsAt (Sum.inr ∘ liftNodeAt p) trP.1 trP.2.1 trP.2.2 q := fun q ↦
    faceVertsAt_liftPosAt Sum.inr (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) p q
  have hne_fv : ∀ q : FacePos (subtreeAt p),
      let tr := faceVertsAt (Sum.inr ∘ liftNodeAt p) trP.1 trP.2.1 trP.2.2 q
      tr.1 ≠ tr.2.1 ∧ tr.2.1 ≠ tr.2.2 ∧ tr.2.2 ≠ tr.1 := fun q ↦ by
    rw [← hfv q]; exact faceVerts_pairwise_ne T (liftPosAt p q)
  -- Case split on `subtreeAt p = .node t0 t1 t2`.
  have hcyc_mono : ∀ a b : StackNode (subtreeAt p), a ∈ L → b ∈ L →
      ((L.idxOf u < L.idxOf a ∧ L.idxOf a < L.idxOf b) ∨
       (L.idxOf a < L.idxOf b ∧ L.idxOf b < L.idxOf u)) →
      pos (Sum.inr (liftNodeAt p a)) < pos (Sum.inr (liftNodeAt p b)) := by
    intro a b ha hb h
    rw [hpos_lift a, hpos_lift b]
    have ha_lt : L.idxOf a < L.length := List.idxOf_lt_length_iff.mpr ha
    have hb_lt : L.idxOf b < L.length := List.idxOf_lt_length_iff.mpr hb
    have hu_lt : L.idxOf u < L.length := List.idxOf_lt_length_iff.mpr hu
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [cycPos_of_le (le_of_lt h1), cycPos_of_le (le_of_lt (lt_trans h1 h2))]; omega
    · rw [cycPos_of_gt (lt_trans h1 h2), cycPos_of_gt h2]; omega
  have hcyc_wrap : ∀ a b : StackNode (subtreeAt p), a ∈ L → b ∈ L →
      L.idxOf u < L.idxOf a → L.idxOf b < L.idxOf u →
      pos (Sum.inr (liftNodeAt p a)) < pos (Sum.inr (liftNodeAt p b)) := by
    intro a b ha hb h1 h2
    rw [hpos_lift a, hpos_lift b]
    have ha_lt : L.idxOf a < L.length := List.idxOf_lt_length_iff.mpr ha
    have hb_lt : L.idxOf b < L.length := List.idxOf_lt_length_iff.mpr hb
    have hu_lt : L.idxOf u < L.length := List.idxOf_lt_length_iff.mpr hu
    rw [cycPos_of_le (le_of_lt h1), cycPos_of_gt h2]; omega
  -- Generalize `emb := Sum.inr ∘ liftNodeAt p` and case-split on `s := subtreeAt p`.
  suffices hgen : ∀ (s : StackTree) (emb : StackNode s → StackVert T) (a b c : StackVert T)
      (u : StackNode s) (hu : u ∈ type3Verts s),
      Function.Injective emb →
      (∀ q : FacePos s,
        let tr := faceVertsAt emb a b c q
        tr.1 ≠ tr.2.1 ∧ tr.2.1 ≠ tr.2.2 ∧ tr.2.2 ≠ tr.1) →
      (∀ w₁ ∈ type3Verts s, ∀ w₂ ∈ type3Verts s,
        (((type3Verts s).idxOf u < (type3Verts s).idxOf w₁ ∧
          (type3Verts s).idxOf w₁ < (type3Verts s).idxOf w₂) ∨
         ((type3Verts s).idxOf w₁ < (type3Verts s).idxOf w₂ ∧
          (type3Verts s).idxOf w₂ < (type3Verts s).idxOf u)) →
        pos (emb w₁) < pos (emb w₂)) →
      (∀ w₁ ∈ type3Verts s, ∀ w₂ ∈ type3Verts s,
        (type3Verts s).idxOf u < (type3Verts s).idxOf w₁ →
        (type3Verts s).idxOf w₂ < (type3Verts s).idxOf u →
        pos (emb w₁) < pos (emb w₂)) →
      ∃ shift : Fin 3,
        ∀ q₁ ∈ type3ChildFaces s, ∀ q₂ ∈ type3ChildFaces s,
        ∀ k₁ k₂ : Fin 3 × List Bool,
          sectorKeyAtNode u q₁ = some k₁ → sectorKeyAtNode u q₂ = some k₂ →
          sectorKeyLt (shiftSector shift k₁) (shiftSector shift k₂) →
          tripleCycLo pos (emb u) (faceVertsAt emb a b c q₁) <
            tripleCycLo pos (emb u) (faceVertsAt emb a b c q₂) by
    obtain ⟨shift, hsh⟩ := hgen (subtreeAt p) (Sum.inr ∘ liftNodeAt p) trP.1 trP.2.1 trP.2.2 u hu
      (Sum.inr_injective.comp (liftNodeAt_injective p)) hne_fv
      (fun w₁ hw₁ w₂ hw₂ h ↦ hcyc_mono w₁ w₂ hw₁ hw₂ h)
      (fun w₁ hw₁ w₂ hw₂ h1 h2 ↦ hcyc_wrap w₁ w₂ hw₁ hw₂ h1 h2)
    refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt ↦ ?_⟩
    rw [hfv q₁, hfv q₂]
    exact hsh q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt
  intro s emb a b c u hu hinj hne_f hmono hwrap
  cases s with
  | leaf => simp [type3Verts_leaf] at hu
  | node t0 t1 t2 =>
    let M := type3Verts (.node t0 t1 t2)
    let M0 := type2Verts t0
    let M1 := type2Verts t1
    let M2 := type2Verts t2
    have hidxr : M.idxOf .root = 0 := by simp [M, type3Verts_node]
    have hidx0 : ∀ w ∈ M0, M.idxOf (.child0 w) = 1 + M0.idxOf w ∧
        M.idxOf (.child0 w) < 1 + M0.length := by
      intro w hw
      have h1 : M.idxOf (.child0 w) = 1 + M0.idxOf w := by
        rw [show M = [.root] ++ (M0.map .child0 ++ (M1.map .child1 ++ M2.map .child2))
          by simp [M, type3Verts_node, M0, M1, M2, List.append_assoc],
          List.idxOf_append_of_notMem (by simp),
          List.idxOf_append_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩),
          map_idxOf_inj StackNode.child0 (fun _ _ h ↦ by cases h; rfl)]; simp
      exact ⟨h1, by rw [h1]; have := List.idxOf_lt_length_iff.mpr hw; omega⟩
    have hidx1 : ∀ w ∈ M1, M.idxOf (.child1 w) = 1 + M0.length + M1.idxOf w ∧
        M.idxOf (.child1 w) < 1 + M0.length + M1.length := by
      intro w hw
      have hnot : (StackNode.child1 w : StackNode (.node t0 t1 t2)) ∉
          [.root] ++ M0.map .child0 := by
        simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
        exact ⟨(fun h ↦ by cases h), (fun ⟨_, _, h⟩ ↦ by cases h)⟩
      have h1 : M.idxOf (.child1 w) = 1 + M0.length + M1.idxOf w := by
        rw [show M = ([.root] ++ M0.map .child0) ++ (M1.map .child1 ++ M2.map .child2)
          by simp [M, type3Verts_node, M0, M1, M2, List.append_assoc],
          List.idxOf_append_of_notMem hnot,
          List.idxOf_append_of_mem (List.mem_map.mpr ⟨w, hw, rfl⟩),
          List.length_append, List.length_map, List.length_singleton,
          map_idxOf_inj StackNode.child1 (fun _ _ h ↦ by cases h; rfl)]
      exact ⟨h1, by rw [h1]; have := List.idxOf_lt_length_iff.mpr hw; omega⟩
    have hidx2 : ∀ w ∈ M2, M.idxOf (.child2 w) = 1 + M0.length + M1.length + M2.idxOf w := by
      intro w hw
      have hnot : (StackNode.child2 w : StackNode (.node t0 t1 t2)) ∉
          [.root] ++ M0.map .child0 ++ M1.map .child1 := by
        simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
        exact ⟨⟨(fun h ↦ by cases h), (fun ⟨_, _, h⟩ ↦ by cases h)⟩, (fun ⟨_, _, h⟩ ↦ by cases h)⟩
      rw [show M = ([.root] ++ M0.map .child0 ++ M1.map .child1) ++ M2.map .child2
        by simp [M, type3Verts_node, M0, M1, M2],
        List.idxOf_append_of_notMem hnot, List.length_append, List.length_append,
        List.length_map, List.length_map, List.length_singleton,
        map_idxOf_inj StackNode.child2 (fun _ _ h ↦ by cases h; rfl)]
    dsimp only [M, M0, M1, M2] at hidxr hidx0 hidx1 hidx2
    have hmem0 : ∀ w ∈ M0, (@StackNode.child0 t0 t1 t2 w) ∈ M := fun w hw ↦ by
      simp only [M, type3Verts_node, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨w, hw, rfl⟩))
    have hmem1 : ∀ w ∈ M1, (@StackNode.child1 t0 t1 t2 w) ∈ M := fun w hw ↦ by
      simp only [M, type3Verts_node, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
    have hmem2 : ∀ w ∈ M2, (@StackNode.child2 t0 t1 t2 w) ∈ M := fun w hw ↦ by
      simp only [M, type3Verts_node, List.mem_append, List.mem_map]
      exact Or.inr ⟨w, hw, rfl⟩
    cases u with
    | root =>
      refine ⟨0, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt ↦ ?_⟩
      simp only [type3ChildFaces_node, List.mem_append, List.mem_map] at hq₁ hq₂
      have h0_m : ∀ w₁ ∈ M0, ∀ w₂ ∈ M0, M0.idxOf w₁ < M0.idxOf w₂ →
          pos (emb (.child0 w₁)) < pos (emb (.child0 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
        hmono (.child0 w₁) (hmem0 w₁ hw₁) (.child0 w₂) (hmem0 w₂ hw₂)
          (Or.inl ⟨by rw [hidxr, (hidx0 w₁ hw₁).1]; omega,
            by rw [(hidx0 w₁ hw₁).1, (hidx0 w₂ hw₂).1]; dsimp only [M0] at h; omega⟩)
      have h1_m : ∀ w₁ ∈ M1, ∀ w₂ ∈ M1, M1.idxOf w₁ < M1.idxOf w₂ →
          pos (emb (.child1 w₁)) < pos (emb (.child1 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
        hmono (.child1 w₁) (hmem1 w₁ hw₁) (.child1 w₂) (hmem1 w₂ hw₂)
          (Or.inl ⟨by rw [hidxr, (hidx1 w₁ hw₁).1]; omega,
            by rw [(hidx1 w₁ hw₁).1, (hidx1 w₂ hw₂).1]; dsimp only [M1] at h; omega⟩)
      have h2_m : ∀ w₁ ∈ M2, ∀ w₂ ∈ M2, M2.idxOf w₁ < M2.idxOf w₂ →
          pos (emb (.child2 w₁)) < pos (emb (.child2 w₂)) := fun w₁ hw₁ w₂ hw₂ h ↦
        hmono (.child2 w₁) (hmem2 w₁ hw₁) (.child2 w₂) (hmem2 w₂ hw₂)
          (Or.inl ⟨by rw [hidxr, hidx2 w₁ hw₁]; omega,
            by rw [hidx2 w₁ hw₁, hidx2 w₂ hw₂]; dsimp only [M2] at h; omega⟩)
      have hblock_lt : ∀ {sA sB : StackTree} (fA : StackNode sA → StackNode (.node t0 t1 t2))
          (fB : StackNode sB → StackNode (.node t0 t1 t2)) (a1 b1 a2 b2 : StackVert T)
          (qA : FacePos sA) (qB : FacePos sB) (bA bB : List Bool),
          qA ∈ type2ChildFaces sA → qB ∈ type2ChildFaces sB →
          sectorBits 2 qA = some bA → sectorBits 2 qB = some bB →
          (∀ wA ∈ type2Verts sA, ∀ wB ∈ type2Verts sB, pos (emb (fA wA)) < pos (emb (fB wB))) →
          let trA := faceVertsAt (emb ∘ fA) a1 b1 (emb .root) qA
          let trB := faceVertsAt (emb ∘ fB) a2 b2 (emb .root) qB
          (trA.1 ≠ trA.2.1 ∧ trA.2.1 ≠ trA.2.2 ∧ trA.2.2 ≠ trA.1) →
          (trB.1 ≠ trB.2.1 ∧ trB.2.1 ≠ trB.2.2 ∧ trB.2.2 ≠ trB.1) →
          tripleCycLo pos (emb .root) trA < tripleCycLo pos (emb .root) trB := by
        intro sA sB fA fB a1 b1 a2 b2 qA qB bA bB hqA hqB hbA hbB hltAB trA trB hneA hneB
        dsimp only [trA, trB] at hneA hneB ⊢
        have hmemA := memTriple_of_sectorBits_eq_some 2 (emb ∘ fA) a1 b1 (emb .root) hbA
        have hmemB := memTriple_of_sectorBits_eq_some 2 (emb ∘ fB) a2 b2 (emb .root) hbB
        dsimp only at hmemA hmemB
        have hvmA := type2ChildFaces_verts_mem sA (emb ∘ fA) a1 b1 (emb .root) qA hqA
        have hvmB := type2ChildFaces_verts_mem sB (emb ∘ fB) a2 b2 (emb .root) qB hqB
        have hA_mem : ∀ z, z ≠ emb .root →
            memTriple z (faceVertsAt (emb ∘ fA) a1 b1 (emb .root) qA) →
            ∃ w ∈ type2Verts sA, emb (fA w) = z := by
          intro z hzn hmz
          have hcl : z = emb .root ∨ ∃ w ∈ type2Verts sA, emb (fA w) = z := by
            rcases hmz with rfl | rfl | rfl
            · exact hvmA.1
            · exact hvmA.2.1
            · exact hvmA.2.2
          exact hcl.resolve_left hzn
        have hexA : ∃ wA ∈ type2Verts sA, tripleCycLo pos (emb .root)
            (faceVertsAt (emb ∘ fA) a1 b1 (emb .root) qA) ≤ pos (emb (fA wA)) := by
          rcases hmemA with h1 | h2 | h3
          · obtain ⟨w, hw, hwe⟩ := hA_mem _ (fun heq ↦ hneA.1 (h1.symm.trans heq.symm))
              (Or.inr (Or.inl rfl))
            refine ⟨w, hw, ?_⟩
            rw [tripleCycLo_of_fst pos _ _ h1.symm, hwe]; exact min_le_left _ _
          · have h1n : (faceVertsAt (emb ∘ fA) a1 b1 (emb .root) qA).1 ≠ emb .root :=
              fun heq ↦ hneA.1 (heq.trans h2)
            obtain ⟨w, hw, hwe⟩ := hA_mem _ h1n (Or.inl rfl)
            refine ⟨w, hw, ?_⟩
            rw [tripleCycLo_of_snd pos _ _ h1n h2.symm, hwe]; exact min_le_left _ _
          · have h1n : (faceVertsAt (emb ∘ fA) a1 b1 (emb .root) qA).1 ≠ emb .root :=
              fun heq ↦ hneA.2.2 (h3.symm.trans heq.symm)
            have h2n : (faceVertsAt (emb ∘ fA) a1 b1 (emb .root) qA).2.1 ≠ emb .root :=
              fun heq ↦ hneA.2.1 (heq.trans h3)
            obtain ⟨w, hw, hwe⟩ := hA_mem _ h1n (Or.inl rfl)
            refine ⟨w, hw, ?_⟩
            rw [tripleCycLo_of_thd pos _ _ h1n h2n, hwe]; exact min_le_left _ _
        obtain ⟨wA, hwA, hleA⟩ := hexA
        have hleB := le_tripleCycLo_of_bound pos (emb .root) hmemB hneB
          (M := pos (emb (fA wA)) + 1) fun z hzn hmz ↦ by
            have hcl : z = emb .root ∨ ∃ w ∈ type2Verts sB, emb (fB w) = z := by
              rcases hmz with rfl | rfl | rfl
              · exact hvmB.1
              · exact hvmB.2.1
              · exact hvmB.2.2
            obtain ⟨wB, hwB, rfl⟩ := hcl.resolve_left hzn
            exact hltAB wA hwA wB hwB
        omega
      rcases hq₁ with (⟨q1', hq1', rfl⟩ | ⟨q1', hq1', rfl⟩) | ⟨q1', hq1', rfl⟩ <;>
        rcases hq₂ with (⟨q2', hq2', rfl⟩ | ⟨q2', hq2', rfl⟩) | ⟨q2', hq2', rfl⟩
      all_goals simp only [sectorKeyAtNode_root_go0, sectorKeyAtNode_root_go1,
        sectorKeyAtNode_root_go2, Option.map_eq_some_iff] at hk₁ hk₂
      all_goals rcases hk₁ with ⟨b₁, hb₁, rfl⟩; rcases hk₂ with ⟨b₂, hb₂, rfl⟩
      · have hblt : bitsLt b₁ b₂ := by
          rcases hlt with h | ⟨_, h⟩
          · simp only [shiftSector_fst] at h; exact absurd h (by decide)
          · exact h
        exact type2_sectorBits_mono pos t0 (emb ∘ .child0) a b (emb .root)
          (hinj.comp fun _ _ h ↦ by cases h; rfl) h0_m (fun _ _ ↦ hinj.ne (by simp))
          q1' hq1' q2' hq2' b₁ b₂ hb₁ hb₂ hblt (hne_f (.go0 q1')) (hne_f (.go0 q2'))
      · exact hblock_lt StackNode.child0 StackNode.child1 a b b c q1' q2' b₁ b₂ hq1' hq2' hb₁ hb₂
          (fun w0 hw0 w1 hw1 ↦ hmono _ (by simp [type3Verts_node, hw0]) _
            (by simp [type3Verts_node, hw1])
            (Or.inl ⟨by rw [hidxr, (hidx0 w0 hw0).1]; omega,
              by rw [(hidx1 w1 hw1).1]; exact lt_of_lt_of_le (hidx0 w0 hw0).2 (by omega)⟩))
          (hne_f (.go0 q1')) (hne_f (.go1 q2'))
      · exact hblock_lt StackNode.child0 StackNode.child2 a b c a q1' q2' b₁ b₂ hq1' hq2' hb₁ hb₂
          (fun w0 hw0 w2 hw2 ↦ hmono _ (by simp [type3Verts_node, hw0]) _
            (by simp [type3Verts_node, hw2])
            (Or.inl ⟨by rw [hidxr, (hidx0 w0 hw0).1]; omega,
              by rw [hidx2 w2 hw2]; exact lt_of_lt_of_le (hidx0 w0 hw0).2 (by omega)⟩))
          (hne_f (.go0 q1')) (hne_f (.go2 q2'))
      · rcases hlt with h | ⟨h, _⟩ <;>
          (simp only [shiftSector_fst] at h; exact absurd h (by decide))
      · have hblt : bitsLt b₁ b₂ := by
          rcases hlt with h | ⟨_, h⟩
          · simp only [shiftSector_fst] at h; exact absurd h (by decide)
          · exact h
        exact type2_sectorBits_mono pos t1 (emb ∘ .child1) b c (emb .root)
          (hinj.comp fun _ _ h ↦ by cases h; rfl) h1_m (fun _ _ ↦ hinj.ne (by simp))
          q1' hq1' q2' hq2' b₁ b₂ hb₁ hb₂ hblt (hne_f (.go1 q1')) (hne_f (.go1 q2'))
      · exact hblock_lt StackNode.child1 StackNode.child2 b c c a q1' q2' b₁ b₂ hq1' hq2' hb₁ hb₂
          (fun w1 hw1 w2 hw2 ↦ hmono _ (by simp [type3Verts_node, hw1]) _
            (by simp [type3Verts_node, hw2])
            (Or.inl ⟨by rw [hidxr, (hidx1 w1 hw1).1]; omega,
              by rw [hidx2 w2 hw2]; exact lt_of_lt_of_le (hidx1 w1 hw1).2 (by omega)⟩))
          (hne_f (.go1 q1')) (hne_f (.go2 q2'))
      · rcases hlt with h | ⟨h, _⟩ <;>
          (simp only [shiftSector_fst] at h; exact absurd h (by decide))
      · rcases hlt with h | ⟨h, _⟩ <;>
          (simp only [shiftSector_fst] at h; exact absurd h (by decide))
      · have hblt : bitsLt b₁ b₂ := by
          rcases hlt with h | ⟨_, h⟩
          · simp only [shiftSector_fst] at h; exact absurd h (by decide)
          · exact h
        exact type2_sectorBits_mono pos t2 (emb ∘ .child2) c a (emb .root)
          (hinj.comp fun _ _ h ↦ by cases h; rfl) h2_m (fun _ _ ↦ hinj.ne (by simp))
          q1' hq1' q2' hq2' b₁ b₂ hb₁ hb₂ hblt (hne_f (.go2 q1')) (hne_f (.go2 q2'))
    | child0 u0 =>
      have hu0 : u0 ∈ M0 := by
        simp only [type3Verts_node, List.mem_append, List.mem_map, List.mem_singleton] at hu
        rcases hu with ((h | ⟨w, hw, h⟩) | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;> cases h; exact hw
      obtain ⟨shift, hsh⟩ := type2_sectorKey_mono pos t0 (emb ∘ .child0) a b (emb .root) u0 hu0
        (hinj.comp fun _ _ h ↦ by cases h; rfl) (fun _ _ ↦ hinj.ne (by simp))
        (fun w hw ↦ ⟨fun hlt ↦ hwrap _ (by simp [type3Verts_node, hw]) .root
            (by simp [type3Verts_node])
            (by rw [(hidx0 u0 hu0).1, (hidx0 w hw).1]; omega)
            (by rw [hidxr, (hidx0 u0 hu0).1]; omega),
          fun hlt ↦ hmono .root (by simp [type3Verts_node]) _ (by simp [type3Verts_node, hw])
            (Or.inr ⟨by rw [hidxr, (hidx0 w hw).1]; omega,
              by rw [(hidx0 w hw).1, (hidx0 u0 hu0).1]; omega⟩)⟩)
        (fun w₁ hw₁ w₂ hw₂ h ↦
          hmono _ (by simp [type3Verts_node, hw₁]) _ (by simp [type3Verts_node, hw₂])
            (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨by rw [(hidx0 u0 hu0).1, (hidx0 w₁ hw₁).1]; omega,
                    by rw [(hidx0 w₁ hw₁).1, (hidx0 w₂ hw₂).1]; omega⟩
                · exact Or.inr ⟨by rw [(hidx0 w₁ hw₁).1, (hidx0 w₂ hw₂).1]; omega,
                    by rw [(hidx0 w₂ hw₂).1, (hidx0 u0 hu0).1]; omega⟩))
      refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt ↦ ?_⟩
      simp only [type3ChildFaces_node, List.mem_append, List.mem_map] at hq₁ hq₂
      rcases hq₁ with (⟨q1', hq1', rfl⟩ | ⟨q1', hq1', rfl⟩) | ⟨q1', hq1', rfl⟩ <;>
        rcases hq₂ with (⟨q2', hq2', rfl⟩ | ⟨q2', hq2', rfl⟩) | ⟨q2', hq2', rfl⟩
      all_goals simp only [sectorKeyAtNode_child0_go0, sectorKeyAtNode_child0_go1,
        sectorKeyAtNode_child0_go2] at hk₁ hk₂
      · exact hsh q1' hq1' q2' hq2' k₁ k₂ hk₁ hk₂ hlt (hne_f (.go0 q1')) (hne_f (.go0 q2'))
      all_goals first | cases hk₁ | cases hk₂
    | child1 u1 =>
      have hu1 : u1 ∈ M1 := by
        simp only [type3Verts_node, List.mem_append, List.mem_map, List.mem_singleton] at hu
        rcases hu with ((h | ⟨_, _, h⟩) | ⟨w, hw, h⟩) | ⟨_, _, h⟩ <;> cases h; exact hw
      obtain ⟨shift, hsh⟩ := type2_sectorKey_mono pos t1 (emb ∘ .child1) b c (emb .root) u1 hu1
        (hinj.comp fun _ _ h ↦ by cases h; rfl) (fun _ _ ↦ hinj.ne (by simp))
        (fun w hw ↦ ⟨fun hlt ↦ hwrap _ (by simp [type3Verts_node, hw]) .root
            (by simp [type3Verts_node])
            (by rw [(hidx1 u1 hu1).1, (hidx1 w hw).1]; omega)
            (by rw [hidxr, (hidx1 u1 hu1).1]; omega),
          fun hlt ↦ hmono .root (by simp [type3Verts_node]) _ (by simp [type3Verts_node, hw])
            (Or.inr ⟨by rw [hidxr, (hidx1 w hw).1]; omega,
              by rw [(hidx1 w hw).1, (hidx1 u1 hu1).1]; omega⟩)⟩)
        (fun w₁ hw₁ w₂ hw₂ h ↦
          hmono _ (by simp [type3Verts_node, hw₁]) _ (by simp [type3Verts_node, hw₂])
            (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨by rw [(hidx1 u1 hu1).1, (hidx1 w₁ hw₁).1]; omega,
                    by rw [(hidx1 w₁ hw₁).1, (hidx1 w₂ hw₂).1]; omega⟩
                · exact Or.inr ⟨by rw [(hidx1 w₁ hw₁).1, (hidx1 w₂ hw₂).1]; omega,
                    by rw [(hidx1 w₂ hw₂).1, (hidx1 u1 hu1).1]; omega⟩))
      refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt ↦ ?_⟩
      simp only [type3ChildFaces_node, List.mem_append, List.mem_map] at hq₁ hq₂
      rcases hq₁ with (⟨q1', hq1', rfl⟩ | ⟨q1', hq1', rfl⟩) | ⟨q1', hq1', rfl⟩ <;>
        rcases hq₂ with (⟨q2', hq2', rfl⟩ | ⟨q2', hq2', rfl⟩) | ⟨q2', hq2', rfl⟩
      all_goals simp only [sectorKeyAtNode_child1_go0, sectorKeyAtNode_child1_go1,
        sectorKeyAtNode_child1_go2] at hk₁ hk₂
      all_goals try exact (hsh q1' hq1' q2' hq2' k₁ k₂ hk₁ hk₂ hlt
        (hne_f (.go1 q1')) (hne_f (.go1 q2')))
      all_goals first | cases hk₁ | cases hk₂
    | child2 u2 =>
      have hu2 : u2 ∈ M2 := by
        simp only [type3Verts_node, List.mem_append, List.mem_map, List.mem_singleton] at hu
        rcases hu with ((h | ⟨_, _, h⟩) | ⟨_, _, h⟩) | ⟨w, hw, h⟩ <;> cases h; exact hw
      obtain ⟨shift, hsh⟩ := type2_sectorKey_mono pos t2 (emb ∘ .child2) c a (emb .root) u2 hu2
        (hinj.comp fun _ _ h ↦ by cases h; rfl) (fun _ _ ↦ hinj.ne (by simp))
        (fun w hw ↦ ⟨fun hlt ↦ hwrap (.child2 w) (hmem2 w hw) .root (by simp [type3Verts_node])
            (by rw [hidx2 u2 hu2, hidx2 w hw]; omega)
            (by rw [hidxr, hidx2 u2 hu2]; omega),
          fun hlt ↦ hmono .root (by simp [type3Verts_node]) (.child2 w) (hmem2 w hw)
            (Or.inr ⟨by rw [hidxr, hidx2 w hw]; omega,
              by rw [hidx2 w hw, hidx2 u2 hu2]; omega⟩)⟩)
        (fun w₁ hw₁ w₂ hw₂ h ↦
          hmono (.child2 w₁) (hmem2 w₁ hw₁) (.child2 w₂) (hmem2 w₂ hw₂)
            (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨by rw [hidx2 u2 hu2, hidx2 w₁ hw₁]; omega,
                    by rw [hidx2 w₁ hw₁, hidx2 w₂ hw₂]; omega⟩
                · exact Or.inr ⟨by rw [hidx2 w₁ hw₁, hidx2 w₂ hw₂]; omega,
                    by rw [hidx2 w₂ hw₂, hidx2 u2 hu2]; omega⟩))
      refine ⟨shift, fun q₁ hq₁ q₂ hq₂ k₁ k₂ hk₁ hk₂ hlt ↦ ?_⟩
      simp only [type3ChildFaces_node, List.mem_append, List.mem_map] at hq₁ hq₂
      rcases hq₁ with (⟨q1', hq1', rfl⟩ | ⟨q1', hq1', rfl⟩) | ⟨q1', hq1', rfl⟩ <;>
        rcases hq₂ with (⟨q2', hq2', rfl⟩ | ⟨q2', hq2', rfl⟩) | ⟨q2', hq2', rfl⟩
      all_goals simp only [sectorKeyAtNode_child2_go0, sectorKeyAtNode_child2_go1,
        sectorKeyAtNode_child2_go2] at hk₁ hk₂
      all_goals try exact (hsh q1' hq1' q2' hq2' k₁ k₂ hk₁ hk₂ hlt
        (hne_f (.go2 q1')) (hne_f (.go2 q2')))
      all_goals first | cases hk₁ | cases hk₂

end SectorCycAgreement

end Papers.arxiv_2106_08003

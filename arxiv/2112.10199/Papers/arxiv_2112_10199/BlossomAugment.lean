module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.BlossomPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Augmentation, Forest Growth, and Dual Update Operations for Edmonds' Weighted Blossom Algorithm

This module implements and verifies five of the seven atomic operations of Edmonds' primal-dual
weighted blossom algorithm:
1. `zeroExposedOp`: flips an even alternating path to a zero-dual `S`-vertex, strictly decreasing
   `exposedPosCount`.
2. `augmentFreeOp`: augments along a tight `S`-to-exposed-`Free` edge, strictly decreasing
   `exposedPosCount`.
3. `augmentOp`: augments along a tight cross-tree `S-S` edge, strictly decreasing
   `exposedPosCount` by at least `2`.
4. `growOp`: grows the alternating forest along a tight `S`-to-matched-`Free` edge, strictly
   decreasing `stagePotential` by at least `2`.
5. `dualUpdateOp`: performs a maximum feasible primal-dual shift `δ > 0`, preserving `ForestValid`
   and `stagePotential` while guaranteeing that either `exposedPosCount` strictly decreases or a
   tight structural/augmentation event becomes immediately available.

## Main definitions

* `Papers.arxiv_2112_10199.zeroExposedOp`
* `Papers.arxiv_2112_10199.augmentFreeOp`
* `Papers.arxiv_2112_10199.augmentOp`
* `Papers.arxiv_2112_10199.growOp`
* `Papers.arxiv_2112_10199.dualStepCands` / `dualStepDelta` / `dualUpdateOp`

## Main results

* `zeroExposedOp_spec`, `augmentFreeOp_spec`, `augmentOp_spec`
* `growOp_spec`
* `dualUpdateOp_spec`
-/

public section

namespace Papers.arxiv_2112_10199

/-! ### Stage-ending operation 1: `ZeroExposed` -/

/-- Flip the alternating path ending at `B = rootOf st.roots u` to expose `u` (which has `y u = 0`)
and reset the forest. -/
@[expose] noncomputable def zeroExposedOp {N : ℕ} (dflt : Fin N) (st : BlossomState N)
    (u : Fin N) : BlossomState N :=
  let B := rootOf st.roots u
  let p := extractAltPath dflt st B
  let (roots', mate') := flipAltPath dflt N p st.roots st.mate u
  resetForestFrom mate' st.y roots'

/-- `zeroExposedOp` produces a `ForestValid` state with strictly smaller `exposedPosCount`
whenever `u` lies in an `.even` blossom, `st.y u = 0`, and the tree root `p.first` has
`0 < st.y (p.first.base dflt)`. -/
theorem zeroExposedOp_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) {u : Fin N}
    (hev : vertexLabel dflt st u = .even) (hy0 : st.y u = 0)
    (hroot_pos : 0 < st.y ((extractAltPath dflt st (rootOf st.roots u)).first.base dflt)) :
    let st' := zeroExposedOp dflt st u
    ForestValid G dflt st' ∧ exposedPosCount st'.mate st'.y < exposedPosCount st.mate st.y := by
  unfold zeroExposedOp; dsimp only
  set B := rootOf st.roots u
  have hB_mem : B ∈ st.roots := (hv.core.rootOf_mem u).1
  have huB : u ∈ B.verts := (hv.core.rootOf_mem u).2
  have hB_ev : st.lbl (B.base dflt) = .even := hev
  obtain ⟨hp_val, hp_last⟩ := extractAltPath_spec hv hB_mem hB_ev
  set p := extractAltPath dflt st B
  set res := flipAltPath dflt N p st.roots st.mate u
  obtain ⟨hc', _, _, hout, huniq, _⟩ :=
    flipAltPath_spec p st.roots st.mate u hp_val hv.core (List.Perm.refl _)
      (fun X hX => AltPath.mem_roots_of_mem hp_val X hX) (fun _ _ => rfl) (hp_last.symm ▸ huB)
  refine ⟨resetForestFrom_valid hc', ?_⟩
  rw [resetForestFrom_mate, resetForestFrom_y]
  apply exposedPosCount_lt_of_ssubset
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hnone', hypos⟩ := mem_exposedPosSet_iff.mp hx
    refine mem_exposedPosSet_iff.mpr ⟨?_, hypos⟩
    by_cases hxp : x ∈ p.pathVerts
    · have hxu : x = u := (huniq x hxp).mp hnone'
      rw [hxu, hy0] at hypos; linarith
    · rw [hout x hxp] at hnone'; exact hnone'
  · intro hEq
    obtain ⟨hfirst_p, hfirst_r, _, hfirst_none, _⟩ := AltPath.first_spec hp_val
    set r0 := p.first.base dflt
    have hr0_in_p : r0 ∈ p.pathVerts :=
      (AltPath.mem_pathVerts_iff p r0).mpr
        ⟨p.first, hfirst_p, BlossomTree.base_mem_verts (hv.core.rootsValid p.first hfirst_r)⟩
    have hr0_old : r0 ∈ exposedPosSet st.mate st.y :=
      mem_exposedPosSet_iff.mpr ⟨hfirst_none, hroot_pos⟩
    have hr0_new : r0 ∈ exposedPosSet res.2 st.y := hEq ▸ hr0_old
    obtain ⟨hr0_none', _⟩ := mem_exposedPosSet_iff.mp hr0_new
    have hr0_eq_u : r0 = u := (huniq r0 hr0_in_p).mp hr0_none'
    rw [hr0_eq_u, hy0] at hroot_pos; linarith

/-! ### Stage-ending operation 2: `AugmentFree` -/

/-- Augment along a tight edge `(u_S, u_F)` from an `.even` vertex `u_S` to a vertex `u_F` inside
an exposed `.free` blossom `B_F`, then reset the forest. -/
@[expose] noncomputable def augmentFreeOp {N : ℕ} (dflt : Fin N) (st : BlossomState N)
    (u_S u_F : Fin N) : BlossomState N :=
  let B_S := rootOf st.roots u_S
  let B_F := rootOf st.roots u_F
  let p := extractAltPath dflt st B_S
  let (roots1, mate1) := flipAltPath dflt N p st.roots st.mate u_S
  let (B_F', mate2) := BlossomTree.rotateAux dflt N B_F mate1 u_F
  let mate3 := linkPair mate2 u_S u_F
  resetForestFrom mate3 st.y (replaceRoot dflt B_F B_F' roots1)

/-- `augmentFreeOp` produces a `ForestValid` state with strictly smaller `exposedPosCount`. -/
theorem augmentFreeOp_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) {u_S u_F : Fin N}
    (hev : vertexLabel dflt st u_S = .even) (hfree : vertexLabel dflt st u_F = .free)
    (hF_exp : st.mate ((rootOf st.roots u_F).base dflt) = none)
    (htight : G.w u_S u_F = edgeDual st.y (BlossomTree.forestOddDuals st.roots) u_S u_F)
    (hroot_pos : 0 < st.y ((extractAltPath dflt st (rootOf st.roots u_S)).first.base dflt)) :
    let st' := augmentFreeOp dflt st u_S u_F
    ForestValid G dflt st' ∧ exposedPosCount st'.mate st'.y < exposedPosCount st.mate st.y := by
  unfold augmentFreeOp; dsimp only
  set B_S := rootOf st.roots u_S
  set B_F := rootOf st.roots u_F
  have hBS_mem : B_S ∈ st.roots := (hv.core.rootOf_mem u_S).1
  have huS_mem : u_S ∈ B_S.verts := (hv.core.rootOf_mem u_S).2
  have hBF_mem : B_F ∈ st.roots := (hv.core.rootOf_mem u_F).1
  have huF_mem : u_F ∈ B_F.verts := (hv.core.rootOf_mem u_F).2
  obtain ⟨hp_val, hp_last⟩ := extractAltPath_spec hv hBS_mem hev
  set p := extractAltPath dflt st B_S
  -- `B_F` is not on `p` because every blossom on `p` is `.even` or `.odd`.
  have hBF_np : B_F ∉ p.blossoms := by
    have hno : ∀ {q : AltPath N}, q.ValidPath G dflt st →
        ∀ X ∈ q.blossoms, st.lbl (X.base dflt) ≠ .free := by
      intro q
      induction q with
      | root R =>
        intro hq X hX; simp only [AltPath.blossoms_root, List.mem_singleton] at hX; subst hX
        rw [hq.2.1]; decide
      | step prev B_T B_E _ _ ih =>
        intro hq X hX
        simp only [AltPath.blossoms_step, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hX
        rcases hX with hp' | rfl | rfl
        · exact ih hq.1 X hp'
        · rw [hq.2.2.2.1]; decide
        · rw [hq.2.2.2.2.1]; decide
    intro hmem; exact hno hp_val B_F hmem hfree
  have hdisj_Fp : Disjoint B_F.verts p.pathVerts := by
    rw [Finset.disjoint_left]
    intro x hxF hxp
    obtain ⟨X, hX, hxX⟩ := (AltPath.mem_pathVerts_iff p x).mp hxp
    have hEq := hv.core.eq_of_mem_verts hBF_mem (AltPath.mem_roots_of_mem hp_val X hX) hxF hxX
    exact hBF_np (hEq ▸ hX)
  -- Step 1: flip `p` to `u_S`.
  set res1 := flipAltPath dflt N p st.roots st.mate u_S
  obtain ⟨hc1, hperm1, hkeep1, hout1, huniq1, B_S', hBS'_in, hBS'_v, hBS'_b⟩ :=
    flipAltPath_spec p st.roots st.mate u_S hp_val hv.core (List.Perm.refl _)
      (fun X hX => AltPath.mem_roots_of_mem hp_val X hX) (fun _ _ => rfl) (hp_last.symm ▸ huS_mem)
  have hBF_in1 : B_F ∈ res1.1 := hkeep1 B_F hBF_mem hBF_np
  have hBF_free1 : res1.2 (B_F.base dflt) = none := by
    rw [hout1 _ (Finset.disjoint_left.mp hdisj_Fp
      (BlossomTree.base_mem_verts (hc1.rootsValid B_F hBF_in1)))]
    exact hF_exp
  -- Step 2: rotate `B_F` to `u_F`.
  set rF := BlossomTree.rotateAux dflt N B_F res1.2 u_F
  obtain ⟨hFv, hFb, _, hFd, hFval, hFmat, hFt, hm2, hm2_uF, hm2_out, hm2_tight⟩ :=
    BlossomTree.rotateAux_spec N B_F res1.2 u_F (le_of_lt (hc1.height_lt_N hBF_in1))
      (hc1.rootsValid B_F hBF_in1) (hc1.rootsMatches B_F hBF_in1) (hc1.rootsTight B_F hBF_in1)
      hc1.matching hBF_free1 huF_mem
  have huS_in_p : u_S ∈ p.pathVerts :=
    (AltPath.mem_pathVerts_iff p u_S).mpr
      ⟨p.last, (AltPath.last_spec hp_val).1, hp_last.symm ▸ huS_mem⟩
  have huS_not_F : u_S ∉ B_F.verts := Finset.disjoint_right.mp hdisj_Fp huS_in_p
  have huS_ne_uF : u_S ≠ u_F := fun h => huS_not_F (h ▸ huF_mem)
  have hm2_uS : rF.2 u_S = none := by
    rw [hm2_out u_S huS_not_F]; exact (huniq1 u_S huS_in_p).mpr rfl
  -- Step 3: link `(u_S, u_F)`.
  set m3 := linkPair rF.2 u_S u_F
  have hm3 : IsMatching m3 := isMatching_linkPair hm2 huS_ne_uF hm2_uS hm2_uF
  have hF_mat3 : rF.1.Matches m3 dflt := by
    refine matches_of_link_base hFval hFmat hm2 (hFb.symm ▸ hm2_uF) fun x hx hne => ?_
    have hxF : x ∈ B_F.verts := hFv ▸ hx
    have hne1 : x ≠ u_S := fun h => huS_not_F (h ▸ hxF)
    have hne2 : x ≠ u_F := hFb ▸ hne
    dsimp only [m3]; rw [linkPair_of_ne _ hne1 hne2]
  have hother_mat3 : ∀ B ∈ res1.1, B ≠ B_F → B.Matches m3 dflt := by
    intro B hB hneF
    have hdis := hc1.disjoint_of_ne hB hBF_in1 hneF
    by_cases hB_S' : B = B_S'
    · rw [hB_S'] at hB hdis ⊢
      refine matches_of_link_base (hc1.rootsValid B_S' hB)
        (BlossomTree.matches_congr (hc1.rootsValid B_S' hB)
          (fun x hx => (hm2_out x (Finset.disjoint_left.mp hdis hx)).symm)
          (hc1.rootsMatches B_S' hB))
        hm2 (hBS'_b.symm ▸ hm2_uS) fun x hx hne => ?_
      have hne1 : x ≠ u_S := hBS'_b ▸ hne
      have hne2 : x ≠ u_F := fun h => Finset.disjoint_left.mp hdis hx (h ▸ huF_mem)
      dsimp only [m3]; rw [linkPair_of_ne _ hne1 hne2]
    · refine BlossomTree.matches_congr (hc1.rootsValid B hB) (fun x hx => ?_)
        (hc1.rootsMatches B hB)
      have hne1 : x ≠ u_S := fun h =>
        hB_S' (hc1.eq_of_mem_verts hB hBS'_in (h ▸ hx) (hBS'_v.symm ▸ (hp_last.symm ▸ huS_mem)))
      have hne2 : x ≠ u_F := fun h => Finset.disjoint_left.mp hdis hx (h ▸ huF_mem)
      dsimp only [m3]
      rw [linkPair_of_ne _ hne1 hne2, hm2_out x (Finset.disjoint_left.mp hdis hx)]
  have hmtight3 : ∀ a b, m3 a = some b →
      G.w a b = edgeDual st.y (BlossomTree.forestOddDuals res1.1) a b := by
    intro a b hab
    dsimp only [m3] at hab
    by_cases ha1 : a = u_S
    · rw [ha1, linkPair_left] at hab; cases hab
      rw [ha1, edgeDual_eq_of_perm hperm1 u_S u_F]; exact htight
    · by_cases ha2 : a = u_F
      · rw [ha2, linkPair_right _ huS_ne_uF] at hab; cases hab
        rw [ha2, G.w_symm, edgeDual_symm, edgeDual_eq_of_perm hperm1 u_S u_F]; exact htight
      · rw [linkPair_of_ne _ ha1 ha2] at hab
        rcases hm2_tight a b hab with hm1_ab | ht2
        · exact hc1.matchedTight a b hm1_ab
        · exact ht2
  obtain ⟨hc3, _⟩ := coreValid_replaceRoot hc1 hBF_in1 hFv hFd hFval hF_mat3 hFt hm3
    hother_mat3 hmtight3
  refine ⟨resetForestFrom_valid hc3, ?_⟩
  rw [resetForestFrom_mate, resetForestFrom_y]
  apply exposedPosCount_lt_of_ssubset
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hnone3, hypos⟩ := mem_exposedPosSet_iff.mp hx
    refine mem_exposedPosSet_iff.mpr ⟨?_, hypos⟩
    by_cases hxp : x ∈ p.pathVerts
    · exfalso
      have hx_not_F : x ∉ B_F.verts := Finset.disjoint_right.mp hdisj_Fp hxp
      by_cases hxS : x = u_S
      · subst hxS; dsimp only [m3] at hnone3; rw [linkPair_left] at hnone3; cases hnone3
      · have hxF : x ≠ u_F := fun h => hx_not_F (h ▸ huF_mem)
        dsimp only [m3] at hnone3
        rw [linkPair_of_ne _ hxS hxF, hm2_out x hx_not_F] at hnone3
        exact hxS ((huniq1 x hxp).mp hnone3)
    · by_cases hxF_v : x ∈ B_F.verts
      · exfalso
        have hxS : x ≠ u_S := fun h => huS_not_F (h ▸ hxF_v)
        by_cases hxF : x = u_F
        · subst hxF
          dsimp only [m3] at hnone3
          rw [linkPair_right _ huS_ne_uF] at hnone3; cases hnone3
        · dsimp only [m3] at hnone3
          rw [linkPair_of_ne _ hxS hxF] at hnone3
          obtain ⟨v, _, hmv⟩ := BlossomTree.internal_matched_of_matches hm2 hFval hFmat x
            (hFv.symm ▸ hxF_v) (hFb.symm ▸ hxF)
          rw [hnone3] at hmv; cases hmv
      · have hxS : x ≠ u_S := fun h => hxp (h ▸ huS_in_p)
        have hxF : x ≠ u_F := fun h => hxF_v (h ▸ huF_mem)
        dsimp only [m3] at hnone3
        rw [linkPair_of_ne _ hxS hxF, hm2_out x hxF_v, hout1 x hxp] at hnone3
        exact hnone3
  · intro hEq
    obtain ⟨hfirst_p, hfirst_r, _, hfirst_none, _⟩ := AltPath.first_spec hp_val
    set r0 := p.first.base dflt
    have hr0_in_p : r0 ∈ p.pathVerts :=
      (AltPath.mem_pathVerts_iff p r0).mpr
        ⟨p.first, hfirst_p, BlossomTree.base_mem_verts (hv.core.rootsValid p.first hfirst_r)⟩
    have hr0_new : r0 ∈ exposedPosSet m3 st.y :=
      hEq ▸ mem_exposedPosSet_iff.mpr ⟨hfirst_none, hroot_pos⟩
    obtain ⟨hr0_none3, _⟩ := mem_exposedPosSet_iff.mp hr0_new
    have hr0_not_F : r0 ∉ B_F.verts := Finset.disjoint_right.mp hdisj_Fp hr0_in_p
    by_cases hr0S : r0 = u_S
    · rw [hr0S] at hr0_none3; dsimp only [m3] at hr0_none3
      rw [linkPair_left] at hr0_none3; cases hr0_none3
    · have hr0F : r0 ≠ u_F := fun h => hr0_not_F (h ▸ huF_mem)
      dsimp only [m3] at hr0_none3
      rw [linkPair_of_ne _ hr0S hr0F, hm2_out r0 hr0_not_F] at hr0_none3
      exact hr0S ((huniq1 r0 hr0_in_p).mp hr0_none3)

/-! ### Stage-ending operation 3: `Augment` -/

/-- Augment along a tight cross-tree edge `(u₁, u₂)` between two `.even` vertices in distinct
alternating trees, then reset the forest. -/
@[expose] noncomputable def augmentOp {N : ℕ} (dflt : Fin N) (st : BlossomState N)
    (u₁ u₂ : Fin N) : BlossomState N :=
  let B₁ := rootOf st.roots u₁
  let B₂ := rootOf st.roots u₂
  let p₁ := extractAltPath dflt st B₁
  let p₂ := extractAltPath dflt st B₂
  let (roots1, mate1) := flipAltPath dflt N p₁ st.roots st.mate u₁
  let (roots2, mate2) := flipAltPath dflt N p₂ roots1 mate1 u₂
  let mate3 := linkPair mate2 u₁ u₂
  resetForestFrom mate3 st.y roots2

/-- `augmentOp` produces a `ForestValid` state with strictly smaller `exposedPosCount`. -/
theorem augmentOp_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) {u₁ u₂ : Fin N}
    (hev₁ : vertexLabel dflt st u₁ = .even) (hev₂ : vertexLabel dflt st u₂ = .even)
    (hdiff : (extractAltPath dflt st (rootOf st.roots u₁)).first ≠
      (extractAltPath dflt st (rootOf st.roots u₂)).first)
    (htight : G.w u₁ u₂ = edgeDual st.y (BlossomTree.forestOddDuals st.roots) u₁ u₂)
    (hroot_pos : 0 < st.y ((extractAltPath dflt st (rootOf st.roots u₁)).first.base dflt)) :
    let st' := augmentOp dflt st u₁ u₂
    ForestValid G dflt st' ∧ exposedPosCount st'.mate st'.y < exposedPosCount st.mate st.y := by
  unfold augmentOp; dsimp only
  set B₁ := rootOf st.roots u₁
  set B₂ := rootOf st.roots u₂
  have hB1_mem : B₁ ∈ st.roots := (hv.core.rootOf_mem u₁).1
  have hu1_mem : u₁ ∈ B₁.verts := (hv.core.rootOf_mem u₁).2
  have hB2_mem : B₂ ∈ st.roots := (hv.core.rootOf_mem u₂).1
  have hu2_mem : u₂ ∈ B₂.verts := (hv.core.rootOf_mem u₂).2
  obtain ⟨hp1_val, hp1_last⟩ := extractAltPath_spec hv hB1_mem hev₁
  obtain ⟨hp2_val, hp2_last⟩ := extractAltPath_spec hv hB2_mem hev₂
  set p₁ := extractAltPath dflt st B₁
  set p₂ := extractAltPath dflt st B₂
  have hdisj_p : Disjoint p₁.pathVerts p₂.pathVerts :=
    AltPath.disjoint_of_first_ne hv hp1_val hp2_val hdiff
  have hp2_not_p1 : ∀ X ∈ p₂.blossoms, X ∉ p₁.blossoms := fun X hX2 hX1 =>
    hdiff (AltPath.first_eq_of_mem hv (st.depth (X.base dflt)) hp1_val hp2_val X hX1 hX2 le_rfl)
  -- Step 1: flip `p₁` to `u₁`.
  set res1 := flipAltPath dflt N p₁ st.roots st.mate u₁
  obtain ⟨hc1, hperm1, hkeep1, hout1, huniq1, B_end1, hBend1_in, hBend1_v, hBend1_b⟩ :=
    flipAltPath_spec p₁ st.roots st.mate u₁ hp1_val hv.core (List.Perm.refl _)
      (fun X hX => AltPath.mem_roots_of_mem hp1_val X hX) (fun _ _ => rfl) (hp1_last.symm ▸ hu1_mem)
  -- Step 2: flip `p₂` to `u₂`.
  set res2 := flipAltPath dflt N p₂ res1.1 res1.2 u₂
  obtain ⟨hc2, hperm2, hkeep2, hout2, huniq2, B_end2, hBend2_in, hBend2_v, hBend2_b⟩ :=
    flipAltPath_spec p₂ res1.1 res1.2 u₂ hp2_val hc1 hperm1
      (fun X hX => hkeep1 X (AltPath.mem_roots_of_mem hp2_val X hX) (hp2_not_p1 X hX))
      (fun x hx => hout1 x (Finset.disjoint_right.mp hdisj_p hx)) (hp2_last.symm ▸ hu2_mem)
  have hu1_in_p1 : u₁ ∈ p₁.pathVerts :=
    (AltPath.mem_pathVerts_iff p₁ u₁).mpr ⟨p₁.last, (AltPath.last_spec hp1_val).1,
      hp1_last.symm ▸ hu1_mem⟩
  have hu2_in_p2 : u₂ ∈ p₂.pathVerts :=
    (AltPath.mem_pathVerts_iff p₂ u₂).mpr ⟨p₂.last, (AltPath.last_spec hp2_val).1,
      hp2_last.symm ▸ hu2_mem⟩
  have hu1_ne_u2 : u₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hdisj_p hu1_in_p1 (h ▸ hu2_in_p2)
  have hm2_u1 : res2.2 u₁ = none := by
    rw [hout2 u₁ (Finset.disjoint_left.mp hdisj_p hu1_in_p1)]; exact (huniq1 u₁ hu1_in_p1).mpr rfl
  have hm2_u2 : res2.2 u₂ = none := (huniq2 u₂ hu2_in_p2).mpr rfl
  -- `B_end1` is still in `res2.1` since its vertices lie in `p₁.pathVerts` (disjoint from `p₂`).
  have hBend1_np2 : B_end1 ∉ p₂.blossoms := fun hmem =>
    Finset.disjoint_left.mp hdisj_p hu1_in_p1
      ((AltPath.mem_pathVerts_iff p₂ u₁).mpr
        ⟨B_end1, hmem, hBend1_v.symm ▸ (hp1_last.symm ▸ hu1_mem)⟩)
  have hBend1_in2 : B_end1 ∈ res2.1 := hkeep2 B_end1 hBend1_in hBend1_np2
  -- Step 3: link `(u₁, u₂)`!
  set m3 := linkPair res2.2 u₁ u₂
  have hm3 : IsMatching m3 := isMatching_linkPair hc2.matching hu1_ne_u2 hm2_u1 hm2_u2
  have hc3 : CoreValid G dflt m3 st.y res2.1 :=
    { matching := hm3
      dualFeasible := hc2.dualFeasible
      matchedTight := fun a b hab => by
        dsimp only [m3] at hab
        by_cases ha1 : a = u₁
        · rw [ha1, linkPair_left] at hab; cases hab
          rw [ha1, edgeDual_eq_of_perm (hperm2.trans hperm1) u₁ u₂]; exact htight
        · by_cases ha2 : a = u₂
          · rw [ha2, linkPair_right _ hu1_ne_u2] at hab; cases hab
            rw [ha2, G.w_symm, edgeDual_symm, edgeDual_eq_of_perm (hperm2.trans hperm1) u₁ u₂]
            exact htight
          · rw [linkPair_of_ne _ ha1 ha2] at hab; exact hc2.matchedTight a b hab
      rootsValid := hc2.rootsValid
      rootsMatches := fun B hB => by
        by_cases h1 : B = B_end1
        · subst h1
          refine matches_of_link_base (hc2.rootsValid B hB) (hc2.rootsMatches B hB) hc2.matching
            (hBend1_b.symm ▸ hm2_u1) fun x hx hne => ?_
          have hne1 : x ≠ u₁ := hBend1_b ▸ hne
          have hne2 : x ≠ u₂ := fun h => by
            have hx1 : x ∈ p₁.pathVerts :=
              (AltPath.mem_pathVerts_iff p₁ x).mpr ⟨p₁.last, (AltPath.last_spec hp1_val).1,
                hBend1_v ▸ hx⟩
            exact Finset.disjoint_left.mp hdisj_p hx1 (h ▸ hu2_in_p2)
          dsimp only [m3]; rw [linkPair_of_ne _ hne1 hne2]
        · by_cases h2 : B = B_end2
          · subst h2
            refine matches_of_link_base (hc2.rootsValid B hB) (hc2.rootsMatches B hB) hc2.matching
              (hBend2_b.symm ▸ hm2_u2) fun x hx hne => ?_
            have hne1 : x ≠ u₁ := fun h => by
              have hx2 : x ∈ p₂.pathVerts :=
                (AltPath.mem_pathVerts_iff p₂ x).mpr ⟨p₂.last, (AltPath.last_spec hp2_val).1,
                  hBend2_v ▸ hx⟩
              exact Finset.disjoint_left.mp hdisj_p (h ▸ hu1_in_p1) hx2
            have hne2 : x ≠ u₂ := hBend2_b ▸ hne
            dsimp only [m3]; rw [linkPair_of_ne _ hne1 hne2]
          · refine BlossomTree.matches_congr (hc2.rootsValid B hB) (fun x hx => ?_)
              (hc2.rootsMatches B hB)
            have hne1 : x ≠ u₁ := fun h =>
              h1 (hc2.eq_of_mem_verts hB hBend1_in2 (h ▸ hx)
                (hBend1_v.symm ▸ (hp1_last.symm ▸ hu1_mem)))
            have hne2 : x ≠ u₂ := fun h =>
              h2 (hc2.eq_of_mem_verts hB hBend2_in (h ▸ hx)
                (hBend2_v.symm ▸ (hp2_last.symm ▸ hu2_mem)))
            dsimp only [m3]; rw [linkPair_of_ne _ hne1 hne2]
      rootsTight := hc2.rootsTight
      rootsDisj := hc2.rootsDisj
      rootsCover := hc2.rootsCover }
  refine ⟨resetForestFrom_valid hc3, ?_⟩
  rw [resetForestFrom_mate, resetForestFrom_y]
  apply exposedPosCount_lt_of_ssubset
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hnone3, hypos⟩ := mem_exposedPosSet_iff.mp hx
    refine mem_exposedPosSet_iff.mpr ⟨?_, hypos⟩
    by_cases hxp1 : x ∈ p₁.pathVerts
    · exfalso
      have hx_np2 : x ∉ p₂.pathVerts := Finset.disjoint_left.mp hdisj_p hxp1
      by_cases hx1 : x = u₁
      · subst hx1; dsimp only [m3] at hnone3; rw [linkPair_left] at hnone3; cases hnone3
      · have hx2 : x ≠ u₂ := fun h => hx_np2 (h ▸ hu2_in_p2)
        dsimp only [m3] at hnone3
        rw [linkPair_of_ne _ hx1 hx2, hout2 x hx_np2] at hnone3
        exact hx1 ((huniq1 x hxp1).mp hnone3)
    · by_cases hxp2 : x ∈ p₂.pathVerts
      · exfalso
        have hx1 : x ≠ u₁ := fun h => hxp1 (h ▸ hu1_in_p1)
        by_cases hx2 : x = u₂
        · subst hx2
          dsimp only [m3] at hnone3
          rw [linkPair_right _ hu1_ne_u2] at hnone3; cases hnone3
        · dsimp only [m3] at hnone3
          rw [linkPair_of_ne _ hx1 hx2] at hnone3
          exact hx2 ((huniq2 x hxp2).mp hnone3)
      · have hx1 : x ≠ u₁ := fun h => hxp1 (h ▸ hu1_in_p1)
        have hx2 : x ≠ u₂ := fun h => hxp2 (h ▸ hu2_in_p2)
        dsimp only [m3] at hnone3
        rw [linkPair_of_ne _ hx1 hx2, hout2 x hxp2, hout1 x hxp1] at hnone3
        exact hnone3
  · intro hEq
    obtain ⟨hfirst_p, hfirst_r, _, hfirst_none, _⟩ := AltPath.first_spec hp1_val
    set r0 := p₁.first.base dflt
    have hr0_in_p1 : r0 ∈ p₁.pathVerts :=
      (AltPath.mem_pathVerts_iff p₁ r0).mpr
        ⟨p₁.first, hfirst_p, BlossomTree.base_mem_verts (hv.core.rootsValid p₁.first hfirst_r)⟩
    have hr0_new : r0 ∈ exposedPosSet m3 st.y :=
      hEq ▸ mem_exposedPosSet_iff.mpr ⟨hfirst_none, hroot_pos⟩
    obtain ⟨hr0_none3, _⟩ := mem_exposedPosSet_iff.mp hr0_new
    have hr0_np2 : r0 ∉ p₂.pathVerts := Finset.disjoint_left.mp hdisj_p hr0_in_p1
    by_cases hr01 : r0 = u₁
    · rw [hr01] at hr0_none3; dsimp only [m3] at hr0_none3
      rw [linkPair_left] at hr0_none3; cases hr0_none3
    · have hr02 : r0 ≠ u₂ := fun h => hr0_np2 (h ▸ hu2_in_p2)
      dsimp only [m3] at hr0_none3
      rw [linkPair_of_ne _ hr01 hr02, hout2 r0 hr0_np2] at hr0_none3
      exact hr01 ((huniq1 r0 hr0_in_p1).mp hr0_none3)

/-! ### Structural operation 4: `Grow` -/

/-- Grow the alternating forest along a tight edge `(u_S, u_F)` from `.even` blossom `B_S` into
a matched `.free` blossom `B_F` (whose base is matched to `.free` blossom `B_F'`), labeling
`B_F` as `.odd` and `B_F'` as `.even`. -/
@[expose] def growOp {N : ℕ} (dflt : Fin N) (st : BlossomState N)
    (u_S u_F : Fin N) : BlossomState N :=
  let B_S := rootOf st.roots u_S
  let B_F := rootOf st.roots u_F
  let b_F := B_F.base dflt
  let b_F' := (st.mate b_F).getD dflt
  let d := st.depth (B_S.base dflt)
  { mate := st.mate
    y := st.y
    roots := st.roots
    lbl := fun x => if x = b_F then .odd else if x = b_F' then .even else st.lbl x
    parentEdge := fun x => if x = b_F then some (u_F, u_S) else st.parentEdge x
    depth := fun x => if x = b_F then d + 1 else if x = b_F' then d + 2 else st.depth x }

/-- Matching projection of `growOp`. -/
@[simp] theorem growOp_mate {N : ℕ} (dflt : Fin N) (st : BlossomState N) (u_S u_F : Fin N) :
    (growOp dflt st u_S u_F).mate = st.mate := rfl

/-- Vertex-dual projection of `growOp`. -/
@[simp] theorem growOp_y {N : ℕ} (dflt : Fin N) (st : BlossomState N) (u_S u_F : Fin N) :
    (growOp dflt st u_S u_F).y = st.y := rfl

/-- Root-list projection of `growOp`. -/
@[simp] theorem growOp_roots {N : ℕ} (dflt : Fin N) (st : BlossomState N) (u_S u_F : Fin N) :
    (growOp dflt st u_S u_F).roots = st.roots := rfl

/-- Label projection of `growOp`. -/
theorem growOp_lbl {N : ℕ} (dflt : Fin N) (st : BlossomState N) (u_S u_F x : Fin N) :
    (growOp dflt st u_S u_F).lbl x =
      if x = (rootOf st.roots u_F).base dflt then .odd
      else if x = (st.mate ((rootOf st.roots u_F).base dflt)).getD dflt then .even
      else st.lbl x := rfl

/-- `growOp` preserves `ForestValid`, leaves `exposedPosCount` unchanged, and strictly decreases
`stagePotential` by at least `2`. -/
theorem growOp_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) {u_S u_F : Fin N}
    (hev : vertexLabel dflt st u_S = .even) (hfree : vertexLabel dflt st u_F = .free)
    {b_F' : Fin N} (hmat : st.mate ((rootOf st.roots u_F).base dflt) = some b_F')
    (htight : G.w u_S u_F = edgeDual st.y (BlossomTree.forestOddDuals st.roots) u_S u_F) :
    let st' := growOp dflt st u_S u_F
    ForestValid G dflt st' ∧
    exposedPosCount st'.mate st'.y = exposedPosCount st.mate st.y ∧
    stagePotential dflt st' + 2 ≤ stagePotential dflt st := by
  unfold growOp; dsimp only
  set B_S := rootOf st.roots u_S
  set B_F := rootOf st.roots u_F
  set b_F := B_F.base dflt
  have hBS_mem : B_S ∈ st.roots := (hv.core.rootOf_mem u_S).1
  have huS_mem : u_S ∈ B_S.verts := (hv.core.rootOf_mem u_S).2
  have hBF_mem : B_F ∈ st.roots := (hv.core.rootOf_mem u_F).1
  have huF_mem : u_F ∈ B_F.verts := (hv.core.rootOf_mem u_F).2
  rw [hmat, Option.getD_some]
  rcases hv.freeSpec B_F hBF_mem hfree with ⟨hnone, _⟩ | ⟨B_F', hBF'_mem, hBF'_free, hBF_mat⟩
  · rw [hmat] at hnone; cases hnone
  have hbF'_eq : b_F' = B_F'.base dflt := by rw [hmat] at hBF_mat; exact Option.some.inj hBF_mat
  subst hbF'_eq
  have hbF_free : st.lbl b_F = .free := (hv.vertexLabel_eq hBF_mem huF_mem).symm.trans hfree
  have hbS_ev : st.lbl (B_S.base dflt) = .even := (hv.vertexLabel_eq hBS_mem huS_mem).symm.trans hev
  have hbF_ne_bF' : b_F ≠ B_F'.base dflt := (hv.core.matching _ _ hmat).1
  have hbS_ne_bF : B_S.base dflt ≠ b_F := fun h => by
    have h1 := hbS_ev; rw [h, hbF_free] at h1; cases h1
  have hbS_ne_bF' : B_S.base dflt ≠ B_F'.base dflt := fun h => by
    have h1 := hbS_ev; rw [h, hBF'_free] at h1; cases h1
  have hmat_symm : st.mate (B_F'.base dflt) = some b_F := (hv.core.matching _ _ hmat).2
  set st' : BlossomState N :=
    { mate := st.mate
      y := st.y
      roots := st.roots
      lbl := fun x => if x = b_F then .odd else if x = B_F'.base dflt then .even else st.lbl x
      parentEdge := fun x => if x = b_F then some (u_F, u_S) else st.parentEdge x
      depth := fun x => if x = b_F then st.depth (B_S.base dflt) + 1
        else if x = B_F'.base dflt then st.depth (B_S.base dflt) + 2 else st.depth x }
  have hv' : ForestValid G dflt st' := by
    refine { core := hv.core, evenSpec := ?_, oddSpec := ?_, freeSpec := ?_ }
    · intro B hB hlbl
      by_cases h1 : B.base dflt = b_F
      · simp [st', h1] at hlbl
      · by_cases h2 : B.base dflt = B_F'.base dflt
        · right
          refine ⟨B_F, hBF_mem, by simp [st', b_F], ?_, ?_⟩
          · rw [h2]; exact hmat_symm
          · simp [st', h2, hbF_ne_bF'.symm, b_F]
        · have hB_ev : st.lbl (B.base dflt) = .even := by simpa [st', h1, h2] using hlbl
          rcases hv.evenSpec B hB hB_ev with ⟨hnone, hd0⟩ | ⟨B_T, hBT, hBT_odd, hBmat, hdep⟩
          · exact Or.inl ⟨hnone, by simp [st', h1, h2, hd0]⟩
          · have hBT_ne1 : B_T.base dflt ≠ b_F := fun h => by
              rw [h, hbF_free] at hBT_odd; cases hBT_odd
            have hBT_ne2 : B_T.base dflt ≠ B_F'.base dflt := fun h => by
              rw [h, hBF'_free] at hBT_odd; cases hBT_odd
            exact Or.inr ⟨B_T, hBT, by simp [st', hBT_ne1, hBT_ne2, hBT_odd], hBmat,
              by simp [st', h1, h2, hBT_ne1, hBT_ne2, hdep]⟩
    · intro B_T hBT hlbl
      by_cases h1 : B_T.base dflt = b_F
      · have hBT_eq : B_T = B_F := hv.core.eq_of_base_eq hBT hBF_mem h1
        subst hBT_eq
        refine ⟨⟨B_F', hBF'_mem, by simp [st', hbF_ne_bF'.symm], hmat,
            by simp [st', b_F, hbF_ne_bF'.symm]⟩,
          ⟨B_S, u_F, u_S, hBS_mem, by simp [st', hbS_ne_bF, hbS_ne_bF', hbS_ev],
            by simp [st', b_F], huF_mem, huS_mem,
            by rw [G.w_symm, edgeDual_symm]; exact htight,
            by simp [st', hbS_ne_bF, hbS_ne_bF', b_F]⟩⟩
      · by_cases h2 : B_T.base dflt = B_F'.base dflt
        · dsimp only [st'] at hlbl
          rw [ite_eq_right h1, ite_eq_left h2] at hlbl; cases hlbl
        · have hBT_odd : st.lbl (B_T.base dflt) = .odd := by simpa [st', h1, h2] using hlbl
          obtain ⟨⟨B_E, hBE, hBE_ev, hBmat, hdep1⟩,
            ⟨B_S0, w_T, w_S, hBS0, hBS0_ev, hpe, hwT, hwS, ht0, hdep2⟩⟩ :=
            hv.oddSpec B_T hBT hBT_odd
          have hBE_ne1 : B_E.base dflt ≠ b_F := fun h => by
            rw [h, hbF_free] at hBE_ev; cases hBE_ev
          have hBE_ne2 : B_E.base dflt ≠ B_F'.base dflt := fun h => by
            rw [h, hBF'_free] at hBE_ev; cases hBE_ev
          have hBS0_ne1 : B_S0.base dflt ≠ b_F := fun h => by
            rw [h, hbF_free] at hBS0_ev; cases hBS0_ev
          have hBS0_ne2 : B_S0.base dflt ≠ B_F'.base dflt := fun h => by
            rw [h, hBF'_free] at hBS0_ev; cases hBS0_ev
          exact ⟨⟨B_E, hBE, by simp [st', hBE_ne1, hBE_ne2, hBE_ev], hBmat,
              by simp [st', h1, h2, hBE_ne1, hBE_ne2, hdep1]⟩,
            ⟨B_S0, w_T, w_S, hBS0, by simp [st', hBS0_ne1, hBS0_ne2, hBS0_ev],
              by simp [st', h1, hpe], hwT, hwS, ht0,
              by simp [st', h1, h2, hBS0_ne1, hBS0_ne2, hdep2]⟩⟩
    · intro B_F0 hBF0 hlbl
      have h1 : B_F0.base dflt ≠ b_F := fun h => by
        dsimp only [st'] at hlbl; rw [ite_eq_left h] at hlbl; cases hlbl
      have h2 : B_F0.base dflt ≠ B_F'.base dflt := fun h => by
        dsimp only [st'] at hlbl; rw [ite_eq_right h1, ite_eq_left h] at hlbl; cases hlbl
      have hBF0_free : st.lbl (B_F0.base dflt) = .free := by simpa [st', h1, h2] using hlbl
      rcases hv.freeSpec B_F0 hBF0 hBF0_free with ⟨hnone, hy0⟩ | ⟨B_F1, hBF1, hBF1_free, hBmat⟩
      · exact Or.inl ⟨hnone, hy0⟩
      · have h1' : B_F1.base dflt ≠ b_F := fun h => by
          rw [h] at hBmat
          have hrev := (hv.core.matching _ _ hBmat).2
          rw [hmat] at hrev
          exact h2 (Option.some.inj hrev).symm
        have h2' : B_F1.base dflt ≠ B_F'.base dflt := fun h => by
          rw [h] at hBmat
          have hrev := (hv.core.matching _ _ hBmat).2
          rw [hmat_symm] at hrev
          exact h1 (Option.some.inj hrev).symm
        exact Or.inr ⟨B_F1, hBF1, by simp [st', h1', h2', hBF1_free], hBmat⟩
  refine ⟨hv', rfl, ?_⟩
  -- `sVerts` strictly grows by `B_F'.verts` (at least 1 vertex), and `nonEvenNodes` only decreases!
  have hs_sub : sVerts dflt st ⊂ sVerts dflt st' := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [mem_sVerts_iff] at hx ⊢
      obtain ⟨B, hB, hxB⟩ := hv.core.rootsCover x
      rw [hv.vertexLabel_eq hB hxB] at hx
      rw [hv'.vertexLabel_eq hB hxB]
      have h1 : B.base dflt ≠ b_F := fun h => by rw [h, hbF_free] at hx; cases hx
      have h2 : B.base dflt ≠ B_F'.base dflt := fun h => by rw [h, hBF'_free] at hx; cases hx
      simp [st', h1, h2, hx]
    · intro hEq
      have hbF'_in := BlossomTree.base_mem_verts (dflt := dflt) (hv.core.rootsValid B_F' hBF'_mem)
      have hmem' : B_F'.base dflt ∈ sVerts dflt st' := by
        rw [mem_sVerts_iff, hv'.vertexLabel_eq hBF'_mem hbF'_in]
        simp [st', hbF_ne_bF'.symm]
      have hmem : B_F'.base dflt ∈ sVerts dflt st := hEq ▸ hmem'
      rw [mem_sVerts_iff, hv.vertexLabel_eq hBF'_mem hbF'_in, hBF'_free] at hmem
      cases hmem
  have hs_lt : (sVerts dflt st).card < (sVerts dflt st').card := Finset.card_lt_card hs_sub
  have hnon_le : nonEvenNodes dflt st' ≤ nonEvenNodes dflt st :=
    nonEvenNodes_le_of_same_roots rfl fun B _ hB => by
      have h1 : B.base dflt ≠ b_F := fun h => by rw [h, hbF_free] at hB; cases hB
      have h2 : B.base dflt ≠ B_F'.base dflt := fun h => by rw [h, hBF'_free] at hB; cases hB
      simp [st', h1, h2, hB]
  exact stagePotential_add_two_le_of_sVerts_lt hs_lt hnon_le

/-! ### Dual update operation 5: `DualUpdate` -/

/-- Minimum element of a nonempty list of reals (returns `0` on empty list). -/
@[expose] noncomputable def listMinReal : List ℝ → ℝ
  | [] => 0
  | [a] => a
  | a :: b :: rest => min a (listMinReal (b :: rest))

/-- For any nonempty list `l`, `listMinReal l` lies in `l` and is `≤` every element of `l`. -/
theorem listMinReal_spec :
    ∀ {l : List ℝ}, l ≠ [] →
      listMinReal l ∈ l ∧ ∀ x ∈ l, listMinReal l ≤ x
  | [], h => absurd rfl h
  | [a], _ => ⟨List.mem_singleton_self a, fun _ hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact le_rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨hmem, hle⟩ := listMinReal_spec (l := b :: rest) (List.cons_ne_nil b rest)
    unfold listMinReal
    rcases le_total a (listMinReal (b :: rest)) with h | h
    · rw [min_eq_left h]
      refine ⟨List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hr
      · exact le_rfl
      · exact le_trans h (hle x hr)
    · rw [min_eq_right h]
      refine ⟨List.mem_cons_of_mem a hmem, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hr
      · exact h
      · exact hle x hr

/-- Candidate step sizes `δ₁, δ₂, δ₃, δ₄` for the primal-dual update of Edmonds' weighted blossom
algorithm. -/
@[expose] noncomputable def dualStepCands {N : ℕ} (G : WeightedGraph N) (dflt : Fin N)
    (st : BlossomState N) : List ℝ :=
  let bs := BlossomTree.forestOddDuals st.roots
  let c1 := (List.finRange N).filterMap fun u =>
    if vertexLabel dflt st u = .even then some (st.y u) else none
  let c2 := (List.finRange N).flatMap fun u =>
    (List.finRange N).filterMap fun v =>
      if vertexLabel dflt st u = .even ∧ vertexLabel dflt st v = .free then
        some (edgeSlack G st.y bs u v)
      else none
  let c3 := (List.finRange N).flatMap fun u =>
    (List.finRange N).flatMap fun v =>
      if vertexLabel dflt st u = .even ∧ vertexLabel dflt st v = .even ∧
          (rootOf st.roots u).base dflt ≠ (rootOf st.roots v).base dflt then
        [edgeSlack G st.y bs u v / 2]
      else []
  let c4 := st.roots.filterMap fun B =>
    match B with
    | .node _ _ z => if st.lbl (B.base dflt) = .odd then some (z / 2) else none
    | .leaf _ => none
  c1 ++ c2 ++ c3 ++ c4

/-- Exact primal-dual step length `δ = min(δ₁, δ₂, δ₃, δ₄)`. -/
@[expose] noncomputable def dualStepDelta {N : ℕ} (G : WeightedGraph N) (dflt : Fin N)
    (st : BlossomState N) : ℝ :=
  listMinReal (dualStepCands G dflt st)

/-- Shift the outer dual variable of a top-level blossom by `+2δ` (if `.even`), `-2δ` (if `.odd`),
or `0` (if `.free` or `.leaf`), leaving all nested sub-blossom duals unchanged. -/
@[expose] def shiftBlossomDual {N : ℕ} (dflt : Fin N) (lbl : Fin N → BLabel) (δ : ℝ) :
    BlossomTree N → BlossomTree N
  | .leaf v => .leaf v
  | .node cs es z =>
    match lbl ((BlossomTree.node cs es z).base dflt) with
    | .even => .node cs es (z + 2 * δ)
    | .odd => .node cs es (z - 2 * δ)
    | .free => .node cs es z

/-- Perform one primal-dual update with step `δ = dualStepDelta G dflt st`. -/
@[expose] noncomputable def dualUpdateOp {N : ℕ} (G : WeightedGraph N) (dflt : Fin N)
    (st : BlossomState N) : BlossomState N :=
  let δ := dualStepDelta G dflt st
  { mate := st.mate
    y := fun u =>
      match vertexLabel dflt st u with
      | .even => st.y u - δ
      | .odd => st.y u + δ
      | .free => st.y u
    roots := st.roots.map (shiftBlossomDual dflt st.lbl δ)
    lbl := st.lbl
    parentEdge := st.parentEdge
    depth := st.depth }

/-- Matching projection of `dualUpdateOp`. -/
@[simp] theorem dualUpdateOp_mate {N : ℕ} (G : WeightedGraph N) (dflt : Fin N)
    (st : BlossomState N) : (dualUpdateOp G dflt st).mate = st.mate := rfl

/-- Label projection of `dualUpdateOp`. -/
@[simp] theorem dualUpdateOp_lbl {N : ℕ} (G : WeightedGraph N) (dflt : Fin N)
    (st : BlossomState N) : (dualUpdateOp G dflt st).lbl = st.lbl := rfl

/-- Root-list projection of `dualUpdateOp`. -/
@[simp] theorem dualUpdateOp_roots {N : ℕ} (G : WeightedGraph N) (dflt : Fin N)
    (st : BlossomState N) :
    (dualUpdateOp G dflt st).roots =
      st.roots.map (shiftBlossomDual dflt st.lbl (dualStepDelta G dflt st)) := rfl

/-- Vertex-dual projection of `dualUpdateOp`. -/
theorem dualUpdateOp_y {N : ℕ} (G : WeightedGraph N) (dflt : Fin N) (st : BlossomState N)
    (u : Fin N) :
    (dualUpdateOp G dflt st).y u =
      match vertexLabel dflt st u with
      | .even => st.y u - dualStepDelta G dflt st
      | .odd => st.y u + dualStepDelta G dflt st
      | .free => st.y u := rfl

/-- `shiftBlossomDual` preserves `verts`, `base`, `height`, `countNodes`, and `Matches`. -/
private theorem shiftBlossomDual_basic {N : ℕ} (dflt : Fin N) (lbl : Fin N → BLabel) (δ : ℝ)
    (B : BlossomTree N) :
    (shiftBlossomDual dflt lbl δ B).verts = B.verts ∧
    (shiftBlossomDual dflt lbl δ B).base dflt = B.base dflt ∧
    (shiftBlossomDual dflt lbl δ B).countNodes = B.countNodes ∧
    (∀ mate, (shiftBlossomDual dflt lbl δ B).Matches mate dflt ↔ B.Matches mate dflt) := by
  cases B with
  | leaf v => simp [shiftBlossomDual]
  | node cs es z =>
    unfold shiftBlossomDual; dsimp only
    cases lbl ((BlossomTree.node cs es z).base dflt) <;>
      (dsimp only; exact ⟨by simp only [BlossomTree.verts_node], by cases cs <;> rfl,
        by simp only [BlossomTree.countNodes_node],
        fun mate => by simp only [BlossomTree.matches_node_iff]⟩)

/-- `shiftBlossomDual` preserves the base vertex of any blossom tree. -/
theorem shiftBlossomDual_base {N : ℕ} (dflt : Fin N) (lbl : Fin N → BLabel) (δ : ℝ)
    (B : BlossomTree N) :
    (shiftBlossomDual dflt lbl δ B).base dflt = B.base dflt :=
  (shiftBlossomDual_basic dflt lbl δ B).2.1

/-- Signed contribution of shifting `B`'s outer dual to the odd-set sum on pair `(u, v)`. -/
private theorem oddDuals_sum_shift {N : ℕ} (dflt : Fin N) (lbl : Fin N → BLabel) (δ : ℝ)
    (B : BlossomTree N) (u v : Fin N) (hne : u ≠ v) :
    ((shiftBlossomDual dflt lbl δ B).oddDuals.map
      fun bz => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0).sum =
    (B.oddDuals.map fun bz => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0).sum +
      if u ∈ B.verts ∧ v ∈ B.verts then
        match lbl (B.base dflt) with
        | .even => 2 * δ
        | .odd => -(2 * δ)
        | .free => 0
      else 0 := by
  cases B with
  | leaf w =>
    have hnot : ¬ (u ∈ (BlossomTree.leaf w).verts ∧ v ∈ (BlossomTree.leaf w).verts) := by
      rintro ⟨hu, hv⟩
      simp only [BlossomTree.verts_leaf, Finset.mem_singleton] at hu hv
      exact hne (hu.trans hv.symm)
    rw [ite_eq_right hnot]
    simp [shiftBlossomDual]
  | node cs es z =>
    have hverts_eq : ∀ z', (BlossomTree.node cs es z').verts = (BlossomTree.node cs es z).verts :=
      fun _ => by simp only [BlossomTree.verts_node]
    simp only [shiftBlossomDual]
    cases lbl ((BlossomTree.node cs es z).base dflt) <;>
      (dsimp only; simp only [BlossomTree.oddDuals_node, List.map_cons, List.sum_cons, hverts_eq];
        split_ifs <;> ring)

/-- Exact edge-dual shift formula for `dualUpdateOp` on every pair `(u, v)` with `u ≠ v`. -/
private theorem dualUpdate_edgeDual {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {st : BlossomState N} (hv : ForestValid G dflt st) (δ : ℝ) (u v : Fin N) (hne : u ≠ v) :
    let y' : Fin N → ℝ := fun x =>
      match vertexLabel dflt st x with
      | .even => st.y x - δ
      | .odd => st.y x + δ
      | .free => st.y x
    let roots' := st.roots.map (shiftBlossomDual dflt st.lbl δ)
    edgeDual y' (BlossomTree.forestOddDuals roots') u v =
      if (rootOf st.roots u).base dflt = (rootOf st.roots v).base dflt then
        edgeDual st.y (BlossomTree.forestOddDuals st.roots) u v
      else
        edgeDual st.y (BlossomTree.forestOddDuals st.roots) u v +
          (match vertexLabel dflt st u with | .even => -δ | .odd => δ | .free => 0) +
          (match vertexLabel dflt st v with | .even => -δ | .odd => δ | .free => 0) := by
  dsimp only
  -- Compute the blossom-dual sum change across `st.roots`.
  have hsum_shift : ∀ (l : List (BlossomTree N)),
      ((BlossomTree.forestOddDuals (l.map (shiftBlossomDual dflt st.lbl δ))).map
        fun bz => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0).sum =
      ((BlossomTree.forestOddDuals l).map
        fun bz => if u ∈ bz.1 ∧ v ∈ bz.1 then bz.2 else 0).sum +
      (l.map fun B => if u ∈ B.verts ∧ v ∈ B.verts then
        match st.lbl (B.base dflt) with | .even => 2 * δ | .odd => -(2 * δ) | .free => 0
        else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons B rest ih =>
      simp only [List.map_cons, BlossomTree.forestOddDuals_cons, List.map_append, List.sum_append,
        List.sum_cons]
      rw [oddDuals_sum_shift dflt st.lbl δ B u v hne, ih]
      ring
  have hdelta_sum :
      (st.roots.map fun B => if u ∈ B.verts ∧ v ∈ B.verts then
        match st.lbl (B.base dflt) with | .even => 2 * δ | .odd => -(2 * δ) | .free => 0
        else 0).sum =
      if (rootOf st.roots u).base dflt = (rootOf st.roots v).base dflt then
        match vertexLabel dflt st u with | .even => 2 * δ | .odd => -(2 * δ) | .free => 0
      else 0 := by
    set Bu := rootOf st.roots u
    set Bv := rootOf st.roots v
    have hBu_m : Bu ∈ st.roots := (hv.core.rootOf_mem u).1
    have hu_in : u ∈ Bu.verts := (hv.core.rootOf_mem u).2
    have hBv_m : Bv ∈ st.roots := (hv.core.rootOf_mem v).1
    have hv_in : v ∈ Bv.verts := (hv.core.rootOf_mem v).2
    by_cases hsame : Bu.base dflt = Bv.base dflt
    · rw [ite_eq_left hsame]
      have hBeq : Bu = Bv := hv.core.eq_of_base_eq hBu_m hBv_m hsame
      have huniq_sum : ∀ (l : List (BlossomTree N)), l.Nodup → Bu ∈ l →
          (∀ B ∈ l, u ∈ B.verts ∧ v ∈ B.verts → B = Bu) →
          (l.map fun B => if u ∈ B.verts ∧ v ∈ B.verts then
            match st.lbl (B.base dflt) with | .even => 2 * δ | .odd => -(2 * δ) | .free => 0
            else 0).sum =
          match st.lbl (Bu.base dflt) with | .even => 2 * δ | .odd => -(2 * δ) | .free => 0 := by
        intro l
        induction l with
        | nil => intro _ h; cases h
        | cons B rest ih =>
          intro hnd hmem hall
          obtain ⟨hBn, hrnd⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | hrest
          · have hrest0 : (rest.map fun X => if u ∈ X.verts ∧ v ∈ X.verts then
                match st.lbl (X.base dflt) with | .even => 2 * δ | .odd => -(2 * δ) | .free => 0
                else 0).sum = 0 := by
              apply List.sum_eq_zero
              intro x hx
              rw [List.mem_map] at hx
              obtain ⟨X, hXr, rfl⟩ := hx
              rw [ite_eq_right]
              intro huv; exact hBn (hall X (List.mem_cons_of_mem Bu hXr) huv ▸ hXr)
            rw [ite_eq_left ⟨hu_in, hBeq ▸ hv_in⟩, hrest0, add_zero]
          · have hnot : ¬ (u ∈ B.verts ∧ v ∈ B.verts) := fun huv =>
              hBn (hall B List.mem_cons_self huv ▸ hrest)
            rw [ite_eq_right hnot, zero_add]
            exact ih hrnd hrest (fun X hX => hall X (List.mem_cons_of_mem B hX))
      have hres := huniq_sum st.roots hv.core.roots_nodup hBu_m fun B hB huv =>
        hv.core.eq_of_mem_verts hB hBu_m huv.1 hu_in
      rw [hv.vertexLabel_eq hBu_m hu_in]
      exact hres
    · rw [ite_eq_right hsame]
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨B, hB, rfl⟩ := hx
      rw [ite_eq_right]
      rintro ⟨huB, hvB⟩
      have h1 := hv.core.eq_of_mem_verts hB hBu_m huB hu_in
      have h2 := hv.core.eq_of_mem_verts hB hBv_m hvB hv_in
      exact hsame (by rw [← h1, ← h2])
  have hsub := edgeDual_sub
    (fun x => match vertexLabel dflt st x with
      | .even => st.y x - δ | .odd => st.y x + δ | .free => st.y x)
    st.y
    (BlossomTree.forestOddDuals (st.roots.map (shiftBlossomDual dflt st.lbl δ)))
    (BlossomTree.forestOddDuals st.roots) u v
  rw [hsum_shift st.roots, hdelta_sum] at hsub
  by_cases hsame : (rootOf st.roots u).base dflt = (rootOf st.roots v).base dflt
  · rw [ite_eq_left hsame] at hsub ⊢
    have hlbl_eq : vertexLabel dflt st v = vertexLabel dflt st u :=
      vertexLabel_eq_of_rootOf_base_eq hsame.symm
    rw [hlbl_eq] at hsub
    cases hu : vertexLabel dflt st u <;> (rw [hu] at hsub; dsimp only at hsub ⊢; linarith)
  · rw [ite_eq_right hsame] at hsub ⊢
    cases hu : vertexLabel dflt st u <;> cases hv' : vertexLabel dflt st v <;>
      (rw [hu, hv'] at hsub; dsimp only at hsub ⊢; linarith)

/-- Full specification of `dualUpdateOp`: whenever `0 < exposedPosCount st.mate st.y` and none of
the immediate zero-dual, tight `S-Free`, tight cross-blossom `S-S`, or zero-dual odd-blossom
conditions holds, `dualUpdateOp` preserves `ForestValid` and `stagePotential`, does not increase
`exposedPosCount`, and guarantees that at least one of those four events now holds in `st'`. -/
theorem dualUpdateOp_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st)
    (hpos : 0 < exposedPosCount st.mate st.y)
    (hno_zero : ∀ u : Fin N, vertexLabel dflt st u = .even → 0 < st.y u)
    (hno_sf : ∀ u v : Fin N, vertexLabel dflt st u = .even → vertexLabel dflt st v = .free →
      0 < edgeSlack G st.y (BlossomTree.forestOddDuals st.roots) u v)
    (hno_ss : ∀ u v : Fin N, vertexLabel dflt st u = .even → vertexLabel dflt st v = .even →
      (rootOf st.roots u).base dflt ≠ (rootOf st.roots v).base dflt →
      0 < edgeSlack G st.y (BlossomTree.forestOddDuals st.roots) u v)
    (hno_exp : ∀ B ∈ st.roots, st.lbl (B.base dflt) = .odd →
      ∀ cs es z, B = .node cs es z → 0 < z) :
    let st' := dualUpdateOp G dflt st
    ForestValid G dflt st' ∧
    exposedPosCount st'.mate st'.y ≤ exposedPosCount st.mate st.y ∧
    stagePotential dflt st' = stagePotential dflt st ∧
    ((∃ u : Fin N, vertexLabel dflt st' u = .even ∧ st'.y u = 0) ∨
     (∃ u v : Fin N, vertexLabel dflt st' u = .even ∧ vertexLabel dflt st' v = .free ∧
        G.w u v = edgeDual st'.y (BlossomTree.forestOddDuals st'.roots) u v) ∨
     (∃ u v : Fin N, vertexLabel dflt st' u = .even ∧ vertexLabel dflt st' v = .even ∧
        (rootOf st'.roots u).base dflt ≠ (rootOf st'.roots v).base dflt ∧
        G.w u v = edgeDual st'.y (BlossomTree.forestOddDuals st'.roots) u v) ∨
     (∃ B ∈ st'.roots, st'.lbl (B.base dflt) = .odd ∧ ∃ cs es, B = .node cs es 0)) := by
  set cands := dualStepCands G dflt st
  set δ := dualStepDelta G dflt st
  -- Show `cands` is nonempty and all elements are strictly positive.
  obtain ⟨R0, hR0_mem, hR0_ev, _, _⟩ := hv.exists_even_root_of_exposedPosCount_pos hpos
  have hcands_ne : cands ≠ [] := by
    intro hnil
    have hmem : st.y (R0.base dflt) ∈ cands := by
      unfold cands dualStepCands
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
      rw [List.mem_filterMap]
      refine ⟨R0.base dflt, List.mem_finRange _, ?_⟩
      rw [hv.vertexLabel_eq hR0_mem (BlossomTree.base_mem_verts (hv.core.rootsValid R0 hR0_mem)),
        hR0_ev]
      rfl
    rw [hnil] at hmem; cases hmem
  obtain ⟨hδ_mem, hδ_le⟩ := listMinReal_spec hcands_ne
  -- Unpack membership in `cands`.
  have hmem_cands_cases : ∀ c ∈ cands,
      (∃ u : Fin N, vertexLabel dflt st u = .even ∧ c = st.y u) ∨
      (∃ u v : Fin N, vertexLabel dflt st u = .even ∧ vertexLabel dflt st v = .free ∧
        c = edgeSlack G st.y (BlossomTree.forestOddDuals st.roots) u v) ∨
      (∃ u v : Fin N, vertexLabel dflt st u = .even ∧ vertexLabel dflt st v = .even ∧
        (rootOf st.roots u).base dflt ≠ (rootOf st.roots v).base dflt ∧
        c = edgeSlack G st.y (BlossomTree.forestOddDuals st.roots) u v / 2) ∨
      (∃ B ∈ st.roots, st.lbl (B.base dflt) = .odd ∧
        ∃ cs es z, B = .node cs es z ∧ c = z / 2) := by
    intro c hc
    unfold cands dualStepCands at hc
    simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap, List.mem_finRange,
      true_and] at hc
    rcases hc with ((⟨u, hu⟩ | ⟨u, v, huv⟩) | ⟨u, v, huv⟩) | ⟨B, hB, hBz⟩
    · split_ifs at hu with h1
      left; exact ⟨u, h1, (Option.some.inj hu).symm⟩
    · split_ifs at huv with h1
      right; left; exact ⟨u, v, h1.1, h1.2, (Option.some.inj huv).symm⟩
    · split_ifs at huv with h1
      · simp only [List.mem_singleton] at huv
        right; right; left; exact ⟨u, v, h1.1, h1.2.1, h1.2.2, huv⟩
      · cases huv
    · cases B with
      | leaf _ => cases hBz
      | node cs es z =>
        split_ifs at hBz with h1
        right; right; right; exact ⟨.node cs es z, hB, h1, cs, es, z, rfl,
          (Option.some.inj hBz).symm⟩
  have hδ_pos : 0 < δ := by
    rcases hmem_cands_cases δ hδ_mem with ⟨u, hu, hδeq⟩ | ⟨u, v, hu, hv', hδeq⟩ |
      ⟨u, v, hu, hv', hne, hδeq⟩ | ⟨B, hB, hodd, cs, es, z, hBeq, hδeq⟩
    · rw [hδeq]; exact hno_zero u hu
    · rw [hδeq]; exact hno_sf u v hu hv'
    · have := hno_ss u v hu hv' hne; linarith
    · have := hno_exp B hB hodd cs es z hBeq; linarith
  have hδ_le_y : ∀ u : Fin N, vertexLabel dflt st u = .even → δ ≤ st.y u := fun u hu => by
    apply hδ_le
    unfold cands dualStepCands
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [List.mem_filterMap]
    exact ⟨u, List.mem_finRange u, by simp [hu]⟩
  have hδ_le_sf : ∀ u v : Fin N, vertexLabel dflt st u = .even → vertexLabel dflt st v = .free →
      δ ≤ edgeSlack G st.y (BlossomTree.forestOddDuals st.roots) u v := fun u v hu hv' => by
    apply hδ_le
    unfold cands dualStepCands
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    rw [List.mem_flatMap]
    refine ⟨u, List.mem_finRange u, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨v, List.mem_finRange v, by simp [hu, hv']⟩
  have hδ_le_ss : ∀ u v : Fin N, vertexLabel dflt st u = .even → vertexLabel dflt st v = .even →
      (rootOf st.roots u).base dflt ≠ (rootOf st.roots v).base dflt →
      2 * δ ≤ edgeSlack G st.y (BlossomTree.forestOddDuals st.roots) u v := fun u v hu hv' hne => by
    have h1 : δ ≤ edgeSlack G st.y (BlossomTree.forestOddDuals st.roots) u v / 2 := by
      apply hδ_le
      unfold cands dualStepCands
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [List.mem_flatMap]
      refine ⟨u, List.mem_finRange u, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨v, List.mem_finRange v, ?_⟩
      simp [hu, hv', hne]
    linarith
  have hδ_le_odd : ∀ B ∈ st.roots, st.lbl (B.base dflt) = .odd →
      ∀ cs es z, B = .node cs es z → 2 * δ ≤ z := fun B hB hodd cs es z hBeq => by
    have h1 : δ ≤ z / 2 := by
      apply hδ_le
      unfold cands dualStepCands
      refine List.mem_append_right _ ?_
      rw [List.mem_filterMap]
      exact ⟨B, hB, by rw [hBeq]; simp [hBeq ▸ hodd]⟩
    linarith
  set st' := dualUpdateOp G dflt st
  have hroots_val' : ∀ B' ∈ st'.roots, B'.Valid := by
    intro B' hB'
    dsimp only [st', dualUpdateOp] at hB'
    rw [List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    have hBv := hv.core.rootsValid B hB
    cases B with
    | leaf v => exact BlossomTree.valid_leaf v
    | node cs es z =>
      rw [BlossomTree.valid_node_iff] at hBv
      unfold shiftBlossomDual; dsimp only
      cases hlbl : st.lbl ((BlossomTree.node cs es z).base dflt) with
      | even =>
        rw [BlossomTree.valid_node_iff]
        exact ⟨hBv.1, hBv.2.1, hBv.2.2.1, by linarith [hBv.2.2.2.1], hBv.2.2.2.2⟩
      | odd =>
        have hle := hδ_le_odd (.node cs es z) hB hlbl cs es z rfl
        rw [BlossomTree.valid_node_iff]
        exact ⟨hBv.1, hBv.2.1, hBv.2.2.1, by linarith, hBv.2.2.2.2⟩
      | free =>
        rw [BlossomTree.valid_node_iff]
        exact hBv
  have hdual_feas' : IsDualFeasible G st'.y (BlossomTree.forestOddDuals st'.roots) := by
    refine ⟨?_, ?_, ?_⟩
    · intro u
      dsimp only [st', dualUpdateOp]
      cases hlbl : vertexLabel dflt st u with
      | even => linarith [hδ_le_y u hlbl]
      | odd => linarith [hv.core.dualFeasible.1 u]
      | free => exact hv.core.dualFeasible.1 u
    · intro bz hbz
      obtain ⟨B', hB', hbz_B'⟩ := List.mem_flatMap.mp hbz
      exact BlossomTree.oddDuals_valid (hroots_val' B' hB') bz hbz_B'
    · intro u v hne
      have hshift := dualUpdate_edgeDual hv δ u v hne
      dsimp only [st', dualUpdateOp]
      rw [hshift]
      have horig := hv.core.dualFeasible.2.2 u v hne
      split_ifs with hsame
      · exact horig
      · cases hu : vertexLabel dflt st u <;> cases hv' : vertexLabel dflt st v
        · linarith
        · have h1 := hδ_le_sf v u hv' hu
          have hs := edgeSlack_add_w (G := G) (y := st.y)
            (bs := BlossomTree.forestOddDuals st.roots) (u := v) (v := u)
          rw [G.w_symm, edgeDual_symm] at hs; linarith
        · linarith
        · have h1 := hδ_le_sf u v hu hv'
          have hs := edgeSlack_add_w (G := G) (y := st.y)
            (bs := BlossomTree.forestOddDuals st.roots) (u := u) (v := v)
          linarith
        · have h1 := hδ_le_ss u v hu hv' hsame
          have hs := edgeSlack_add_w (G := G) (y := st.y)
            (bs := BlossomTree.forestOddDuals st.roots) (u := u) (v := v)
          linarith
        · linarith
        · linarith
        · linarith
        · linarith
  -- Edge dual invariance on internal pairs (`u, v` in the same root) and matched/parent pairs!
  have hedge_same : ∀ B ∈ st.roots, ∀ u ∈ B.verts, ∀ v ∈ B.verts, u ≠ v →
      edgeDual st'.y (BlossomTree.forestOddDuals st'.roots) u v =
        edgeDual st.y (BlossomTree.forestOddDuals st.roots) u v := by
    intro B hB u hu v hv' hne
    have hshift := dualUpdate_edgeDual hv δ u v hne
    have h1 : (rootOf st.roots u).base dflt = (rootOf st.roots v).base dflt := by
      rw [hv.core.rootOf_eq hB hu, hv.core.rootOf_eq hB hv']
    simpa [st', dualUpdateOp, h1] using hshift
  have hedge_opp : ∀ u v : Fin N, u ≠ v →
      (vertexLabel dflt st u = .even ∧ vertexLabel dflt st v = .odd ∨
       vertexLabel dflt st u = .odd ∧ vertexLabel dflt st v = .even ∨
       vertexLabel dflt st u = .free ∧ vertexLabel dflt st v = .free) →
      edgeDual st'.y (BlossomTree.forestOddDuals st'.roots) u v =
        edgeDual st.y (BlossomTree.forestOddDuals st.roots) u v := by
    intro u v hne hcases
    have hshift := dualUpdate_edgeDual hv δ u v hne
    dsimp only [st', dualUpdateOp]
    rw [hshift]
    split_ifs with hsame
    · rfl
    · rcases hcases with ⟨hu, hv'⟩ | ⟨hu, hv'⟩ | ⟨hu, hv'⟩ <;> rw [hu, hv'] <;> ring
  have htight_shift : ∀ B ∈ st.roots,
      (shiftBlossomDual dflt st.lbl δ B).Tight G st'.y (BlossomTree.forestOddDuals st'.roots) := by
    intro B hB
    have hsub_tight : ∀ {T : BlossomTree N}, T.Valid → T.verts ⊆ B.verts →
        T.Tight G st.y (BlossomTree.forestOddDuals st.roots) →
        T.Tight G st'.y (BlossomTree.forestOddDuals st'.roots) := by
      intro T
      induction T using BlossomTree.ind with
      | hleaf _ => intro _ _ _; exact BlossomTree.tight_leaf _ _ _ _
      | hnode tcs tes tz tih =>
        intro htv htsub htt
        rw [BlossomTree.valid_node_iff] at htv
        rw [BlossomTree.tight_node_iff] at htt ⊢
        refine ⟨fun tc htc => tih tc htc (htv.2.2.2.2.1 tc htc)
          (fun x hx => htsub ((BlossomTree.mem_verts_node_iff tcs tes tz x).mpr ⟨tc, htc, hx⟩))
          (htt.1 tc htc), fun e he => ?_⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
        have hidx_c : idx < tcs.length := by omega
        have he1 : (tes[idx]'hidx).1 ∈ (tcs[idx]'hidx_c).verts :=
          (htv.2.2.2.2.2.2 idx hidx_c hidx).1
        have he2 : (tes[idx]'hidx).2 ∈
            (tcs[(idx + 1) % tcs.length]'(Nat.mod_lt _ (by omega))).verts :=
          (htv.2.2.2.2.2.2 idx hidx_c hidx).2
        have hne : (tes[idx]'hidx).1 ≠ (tes[idx]'hidx).2 := by
          intro hEq
          have hmod_ne : idx ≠ (idx + 1) % tcs.length := by
            by_cases hlast : idx + 1 = tcs.length
            · rw [hlast, Nat.mod_self]; omega
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
          exact Finset.disjoint_left.mp
            (htv.2.2.2.2.2.1 idx ((idx + 1) % tcs.length) hidx_c (Nat.mod_lt _ (by omega)) hmod_ne)
            he1 (hEq ▸ he2)
        have hm1 : (tes[idx]'hidx).1 ∈ B.verts :=
          htsub ((BlossomTree.mem_verts_node_iff tcs tes tz _).mpr ⟨_, List.getElem_mem _, he1⟩)
        have hm2 : (tes[idx]'hidx).2 ∈ B.verts :=
          htsub ((BlossomTree.mem_verts_node_iff tcs tes tz _).mpr ⟨_, List.getElem_mem _, he2⟩)
        rw [hedge_same B hB _ hm1 _ hm2 hne]
        exact htt.2 _ he
    have horig :=
      hsub_tight (hv.core.rootsValid B hB) (Finset.Subset.refl _) (hv.core.rootsTight B hB)
    cases B with
    | leaf _ => exact BlossomTree.tight_leaf _ _ _ _
    | node cs es z =>
      unfold shiftBlossomDual; dsimp only
      rw [BlossomTree.tight_node_iff] at horig
      cases st.lbl ((BlossomTree.node cs es z).base dflt) <;>
        (rw [BlossomTree.tight_node_iff]; exact horig)
  have hmatched_tight' : ∀ u v : Fin N, st'.mate u = some v →
      G.w u v = edgeDual st'.y (BlossomTree.forestOddDuals st'.roots) u v := by
    intro u v huv
    dsimp only [st', dualUpdateOp] at huv
    have hne : u ≠ v := (hv.core.matching u v huv).1
    obtain ⟨Bu, hBu, huB⟩ := hv.core.rootsCover u
    obtain ⟨Bv, hBv, hvB⟩ := hv.core.rootsCover v
    by_cases hsame : Bu = Bv
    · subst hsame
      rw [hedge_same Bu hBu u huB v hvB hne]; exact hv.core.matchedTight u v huv
    · -- Cross-root matched edge must connect bases of `Bu` and `Bv`!
      have hub : u = Bu.base dflt := by
        by_contra hne_b
        obtain ⟨w, hwB, hmw⟩ := BlossomTree.internal_matched_of_matches hv.core.matching
          (hv.core.rootsValid Bu hBu) (hv.core.rootsMatches Bu hBu) u huB hne_b
        rw [huv] at hmw
        exact Finset.disjoint_left.mp (hv.core.disjoint_of_ne hBu hBv hsame)
          (Option.some.inj hmw ▸ hwB) hvB
      have hvb : v = Bv.base dflt := by
        obtain ⟨B', hB', _, hv_base⟩ := hv.core.mate_base_eq_other_base hBu (hub ▸ huv)
        have hEq := hv.core.eq_of_mem_verts hBv hB' hvB
          (hv_base ▸ BlossomTree.base_mem_verts (hv.core.rootsValid B' hB'))
        subst hEq; exact hv_base
      have hcases : vertexLabel dflt st u = .even ∧ vertexLabel dflt st v = .odd ∨
          vertexLabel dflt st u = .odd ∧ vertexLabel dflt st v = .even ∨
          vertexLabel dflt st u = .free ∧ vertexLabel dflt st v = .free := by
        rw [hv.vertexLabel_eq hBu huB, hv.vertexLabel_eq hBv hvB]
        cases hlu : st.lbl (Bu.base dflt) with
        | even =>
          rcases hv.evenSpec Bu hBu hlu with ⟨hnone, _⟩ | ⟨B_T, hBT, hBT_odd, hBmat, _⟩
          · rw [← hub, huv] at hnone; cases hnone
          · rw [← hub, huv] at hBmat
            have hEq := hv.core.eq_of_base_eq hBv hBT (hvb.symm.trans (Option.some.inj hBmat))
            subst hEq; exact Or.inl ⟨rfl, hBT_odd⟩
        | odd =>
          obtain ⟨⟨B_E, hBE, hBE_ev, hBmat, _⟩, _⟩ := hv.oddSpec Bu hBu hlu
          rw [← hub, huv] at hBmat
          have hEq := hv.core.eq_of_base_eq hBv hBE (hvb.symm.trans (Option.some.inj hBmat))
          subst hEq; exact Or.inr (Or.inl ⟨rfl, hBE_ev⟩)
        | free =>
          rcases hv.freeSpec Bu hBu hlu with ⟨hnone, _⟩ | ⟨B_F', hBF', hBF'_free, hBmat⟩
          · rw [← hub, huv] at hnone; cases hnone
          · rw [← hub, huv] at hBmat
            have hEq := hv.core.eq_of_base_eq hBv hBF' (hvb.symm.trans (Option.some.inj hBmat))
            subst hEq; exact Or.inr (Or.inr ⟨rfl, hBF'_free⟩)
      rw [hedge_opp u v hne hcases]; exact hv.core.matchedTight u v huv
  have hcore' : CoreValid G dflt st'.mate st'.y st'.roots :=
    { matching := hv.core.matching
      dualFeasible := hdual_feas'
      matchedTight := hmatched_tight'
      rootsValid := hroots_val'
      rootsMatches := fun B' hB' => by
        dsimp only [st', dualUpdateOp] at hB'
        rw [List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'
        exact ((shiftBlossomDual_basic dflt st.lbl δ B).2.2.2 st.mate).mpr
          (hv.core.rootsMatches B hB)
      rootsTight := fun B' hB' => by
        dsimp only [st', dualUpdateOp] at hB'
        rw [List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'
        exact htight_shift B hB
      rootsDisj := fun i j hi hj hne => by
        dsimp only [st', dualUpdateOp] at hi hj ⊢
        rw [List.length_map] at hi hj
        simp only [List.getElem_map]
        rw [(shiftBlossomDual_basic dflt st.lbl δ (st.roots[i]'hi)).1,
          (shiftBlossomDual_basic dflt st.lbl δ (st.roots[j]'hj)).1]
        exact hv.core.rootsDisj i j hi hj hne
      rootsCover := fun u => by
        obtain ⟨B, hB, huB⟩ := hv.core.rootsCover u
        exact ⟨shiftBlossomDual dflt st.lbl δ B, List.mem_map.mpr ⟨B, hB, rfl⟩,
          (shiftBlossomDual_basic dflt st.lbl δ B).1.symm ▸ huB⟩ }
  have hv' : ForestValid G dflt st' := by
    refine { core := hcore', evenSpec := ?_, oddSpec := ?_, freeSpec := ?_ }
    · intro B' hB' hlbl
      dsimp only [st', dualUpdateOp] at hB' hlbl ⊢
      rw [List.mem_map] at hB'; obtain ⟨B, hB, rfl⟩ := hB'
      rw [(shiftBlossomDual_basic dflt st.lbl δ B).2.1] at hlbl ⊢
      rcases hv.evenSpec B hB hlbl with ⟨hnone, hd0⟩ | ⟨B_T, hBT, hBT_odd, hBmat, hdep⟩
      · exact Or.inl ⟨hnone, hd0⟩
      · exact Or.inr ⟨shiftBlossomDual dflt st.lbl δ B_T, List.mem_map.mpr ⟨B_T, hBT, rfl⟩,
          by rw [(shiftBlossomDual_basic dflt st.lbl δ B_T).2.1]; exact hBT_odd,
          by rw [(shiftBlossomDual_basic dflt st.lbl δ B_T).2.1]; exact hBmat,
          by rw [(shiftBlossomDual_basic dflt st.lbl δ B_T).2.1]; exact hdep⟩
    · intro B_T' hBT' hlbl
      dsimp only [st', dualUpdateOp] at hBT' hlbl ⊢
      rw [List.mem_map] at hBT'; obtain ⟨B_T, hBT, rfl⟩ := hBT'
      rw [(shiftBlossomDual_basic dflt st.lbl δ B_T).2.1] at hlbl ⊢
      obtain ⟨⟨B_E, hBE, hBE_ev, hBmat, hdep1⟩,
        ⟨B_S, w_T, w_S, hBS, hBS_ev, hpe, hwT, hwS, ht0, hdep2⟩⟩ := hv.oddSpec B_T hBT hlbl
      have hne_w : w_T ≠ w_S := fun hEq => by
        have hEqB := hv.core.eq_of_mem_verts hBT hBS hwT (hEq ▸ hwS)
        subst hEqB; omega
      have ht0' : G.w w_T w_S = edgeDual st'.y (BlossomTree.forestOddDuals st'.roots) w_T w_S := by
        rw [hedge_opp w_T w_S hne_w (Or.inr (Or.inl ⟨by rw [hv.vertexLabel_eq hBT hwT]; exact hlbl,
          by rw [hv.vertexLabel_eq hBS hwS]; exact hBS_ev⟩))]
        exact ht0
      exact ⟨⟨shiftBlossomDual dflt st.lbl δ B_E, List.mem_map.mpr ⟨B_E, hBE, rfl⟩,
          by rw [(shiftBlossomDual_basic dflt st.lbl δ B_E).2.1]; exact hBE_ev,
          by rw [(shiftBlossomDual_basic dflt st.lbl δ B_E).2.1]; exact hBmat,
          by rw [(shiftBlossomDual_basic dflt st.lbl δ B_E).2.1]; exact hdep1⟩,
        ⟨shiftBlossomDual dflt st.lbl δ B_S, w_T, w_S, List.mem_map.mpr ⟨B_S, hBS, rfl⟩,
          by rw [(shiftBlossomDual_basic dflt st.lbl δ B_S).2.1]; exact hBS_ev, hpe,
          (shiftBlossomDual_basic dflt st.lbl δ B_T).1.symm ▸ hwT,
          (shiftBlossomDual_basic dflt st.lbl δ B_S).1.symm ▸ hwS, ht0',
          by rw [(shiftBlossomDual_basic dflt st.lbl δ B_S).2.1]; exact hdep2⟩⟩
    · intro B_F' hBF' hlbl
      dsimp only [st', dualUpdateOp] at hBF' hlbl ⊢
      rw [List.mem_map] at hBF'; obtain ⟨B_F, hBF, rfl⟩ := hBF'
      rw [(shiftBlossomDual_basic dflt st.lbl δ B_F).2.1] at hlbl ⊢
      rcases hv.freeSpec B_F hBF hlbl with ⟨hnone, hy0⟩ | ⟨B_F1, hBF1, hBF1_free, hBmat⟩
      · left
        refine ⟨hnone, ?_⟩
        rw [hv.vertexLabel_eq hBF (BlossomTree.base_mem_verts (hv.core.rootsValid B_F hBF)), hlbl]
        exact hy0
      · exact Or.inr ⟨shiftBlossomDual dflt st.lbl δ B_F1, List.mem_map.mpr ⟨B_F1, hBF1, rfl⟩,
          by rw [(shiftBlossomDual_basic dflt st.lbl δ B_F1).2.1]; exact hBF1_free,
          by rw [(shiftBlossomDual_basic dflt st.lbl δ B_F1).2.1]; exact hBmat⟩
  -- Root bases and vertex labels are identical in `st'` and `st`!
  have hrootBase_eq :
      ∀ u : Fin N, (rootOf st'.roots u).base dflt = (rootOf st.roots u).base dflt := by
    intro u
    set B := rootOf st.roots u
    have hB := (hv.core.rootOf_mem u).1
    have huB := (hv.core.rootOf_mem u).2
    have hB' : shiftBlossomDual dflt st.lbl δ B ∈ st'.roots := List.mem_map.mpr ⟨B, hB, rfl⟩
    have huB' : u ∈ (shiftBlossomDual dflt st.lbl δ B).verts :=
      (shiftBlossomDual_basic dflt st.lbl δ B).1.symm ▸ huB
    rw [hv'.core.rootOf_eq hB' huB', (shiftBlossomDual_basic dflt st.lbl δ B).2.1]
  have hvlbl_eq : ∀ u : Fin N, vertexLabel dflt st' u = vertexLabel dflt st u := fun u =>
    vertexLabel_congr (hrootBase_eq u) rfl
  -- `exposedPosCount` does not increase.
  have hexp_le : exposedPosCount st'.mate st'.y ≤ exposedPosCount st.mate st.y := by
    apply Finset.card_le_card
    intro u hu
    obtain ⟨hnone, hypos'⟩ := mem_exposedPosSet_iff.mp hu
    refine mem_exposedPosSet_iff.mpr ⟨hnone, ?_⟩
    dsimp only [st', dualUpdateOp] at hypos'
    cases hlu : vertexLabel dflt st u with
    | even => rw [hlu] at hypos'; linarith
    | free => rw [hlu] at hypos'; exact hypos'
    | odd =>
      exfalso
      dsimp only [st', dualUpdateOp] at hnone
      obtain ⟨B, hB, huB⟩ := hv.core.rootsCover u
      have hub := hv.core.eq_base_of_mate_none hB huB hnone
      rw [hv.vertexLabel_eq hB huB] at hlu
      obtain ⟨⟨_, _, _, hmat, _⟩, _⟩ := hv.oddSpec B hB hlu
      rw [← hub, hnone] at hmat; cases hmat
  -- `stagePotential` is unchanged!
  have hpot_eq : stagePotential dflt st' = stagePotential dflt st :=
    stagePotential_congr (by ext u; simp [hvlbl_eq u])
      (nonEvenNodes_eq_of_map rfl fun B _ =>
        ⟨by dsimp only [st', dualUpdateOp]; rw [(shiftBlossomDual_basic dflt st.lbl _ B).2.1],
          (shiftBlossomDual_basic dflt st.lbl _ B).2.2.1⟩)
  -- At least one of the 4 tight events holds in `st'`!
  refine ⟨hv', hexp_le, hpot_eq, ?_⟩
  rcases hmem_cands_cases δ hδ_mem with ⟨u, hu, hδeq⟩ | ⟨u, v, hu, hv_f, hδeq⟩ |
    ⟨u, v, hu, hv_e, hne_b, hδeq⟩ | ⟨B, hB, hodd, cs, es, z, hBeq, hδeq⟩
  · left
    refine ⟨u, by rw [hvlbl_eq u]; exact hu, ?_⟩
    dsimp only [st', dualUpdateOp]
    rw [hu]; linarith
  · right; left
    have hne_uv : u ≠ v := fun h => by rw [h, hv_f] at hu; cases hu
    have hsame_f : (rootOf st.roots u).base dflt ≠ (rootOf st.roots v).base dflt := fun h => by
      have h1 : vertexLabel dflt st u = vertexLabel dflt st v := vertexLabel_eq_of_rootOf_base_eq h
      rw [hu, hv_f] at h1; cases h1
    refine ⟨u, v, by rw [hvlbl_eq u]; exact hu, by rw [hvlbl_eq v]; exact hv_f, ?_⟩
    have hshift := dualUpdate_edgeDual hv δ u v hne_uv
    dsimp only [st', dualUpdateOp]
    rw [hshift, ite_eq_right hsame_f, hu, hv_f]
    have hs := edgeSlack_add_w (G := G) (y := st.y)
      (bs := BlossomTree.forestOddDuals st.roots) (u := u) (v := v)
    linarith
  · right; right; left
    have hne_uv : u ≠ v := fun h => hne_b (by rw [h])
    refine ⟨u, v, by rw [hvlbl_eq u]; exact hu, by rw [hvlbl_eq v]; exact hv_e,
      by rw [hrootBase_eq u, hrootBase_eq v]; exact hne_b, ?_⟩
    have hshift := dualUpdate_edgeDual hv δ u v hne_uv
    dsimp only [st', dualUpdateOp]
    rw [hshift, ite_eq_right hne_b, hu, hv_e]
    have hs := edgeSlack_add_w (G := G) (y := st.y)
      (bs := BlossomTree.forestOddDuals st.roots) (u := u) (v := v)
    linarith
  · right; right; right
    refine ⟨shiftBlossomDual dflt st.lbl δ B, List.mem_map.mpr ⟨B, hB, rfl⟩,
      by dsimp only [st', dualUpdateOp]
         rw [(shiftBlossomDual_basic dflt st.lbl δ B).2.1]; exact hodd,
      cs, es, ?_⟩
    subst hBeq
    unfold shiftBlossomDual; dsimp only
    rw [hodd]; dsimp only
    congr 1; linarith

end Papers.arxiv_2112_10199

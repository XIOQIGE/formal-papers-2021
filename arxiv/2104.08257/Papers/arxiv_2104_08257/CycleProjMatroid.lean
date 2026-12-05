module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Walsh, "A New Matroid Lift
   Construction and an Application to Group-Labeled Graphs", arXiv:2104.08257,
   https://arxiv.org/abs/2104.08257, DOI: https://doi.org/10.37236/10372. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08257.LabeledGraph
public import PaperLib.Combinatorics.Matroid.ProjectiveGeometry
public import PaperLib.Combinatorics.Matroid.Quotient
public import Mathlib.FieldTheory.Finite.GaloisField

import all Papers.arxiv_2104_08257.LabeledGraph
import all PaperLib.Combinatorics.Graph.CycleMatroid
import all TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
import all TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition
import all PaperLib.Combinatorics.Matroid.Quotient
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Cycle Gains in Abelian Group-Labeled Graphs and the Projective Cycle Matroid

This module formalizes the cycle-gain inversion/uniqueness properties and Definition `cycle map`
($N(n, j, p, K)$) from Section 4 of Zach Walsh, *A New Matroid Lift Construction and an
Application to Group-Labeled Graphs* (`arXiv:2104.08257`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_08257.cycleGains_inv_mem`,
  `Papers.arxiv_2104_08257.cycleGains_subsingleton_up_to_inv`,
  `Papers.arxiv_2104_08257.cycleGains_nonempty_of_isCircuit`,
  `Papers.arxiv_2104_08257.one_notMem_cycleGains_of_not_balanced`,
  `Papers.arxiv_2104_08257.ne_one_of_mem_cycleGains_of_not_balanced`: inversion closure and
  uniqueness up to inversion of simple closed walk gains in abelian group-labeled graphs, and
  non-identity gains of unbalanced cycles in $K_n^\Gamma$.
* `Papers.arxiv_2104_08257.elemAbelianLinearEquiv`,
  `Papers.arxiv_2104_08257.elemAbelianToFieldVec`,
  `Papers.arxiv_2104_08257.cycleProjMap`,
  `Papers.arxiv_2104_08257.cycleProjMap_eq_mk_of_mem_cycleGains`,
  `Papers.arxiv_2104_08257.cycleProjMatroid`,
  `Papers.arxiv_2104_08257.cycleProjMatroid_isLoop_iff_of_loopless`,
  `Papers.arxiv_2104_08257.cycleProjMatroid_isQuotient`: the projective cycle map $g_i$ from
  unbalanced cycles of $K_n^{\mathbb{Z}_p^j}$ to $\mathrm{PG}((j/i) - 1, p^i)$ and the induced
  circuit matroid $N(n, j, p, K)$ (Definition `cycle map`).
-/

public section

open Set Graph Matroid
open scoped Graph Matroid Set.Notation LinearAlgebra.Projectivization

namespace Papers.arxiv_2104_08257

section CycleGainsAbelian

variable {V E Γ : Type*}

private lemma step_src_mk {G : Graph V E} {dir : E → V × V} (e : E) (f : Bool) (h : e ∈ E(G)) :
    (⟨e, f, h⟩ : OrientedStep G dir).src = if f then (dir e).1 else (dir e).2 := rfl

private lemma step_dst_mk {G : Graph V E} {dir : E → V × V} (e : E) (f : Bool) (h : e ∈ E(G)) :
    (⟨e, f, h⟩ : OrientedStep G dir).dst = if f then (dir e).2 else (dir e).1 := rfl

private lemma step_rev_mk {G : Graph V E} {dir : E → V × V} (e : E) (f : Bool) (h : e ∈ E(G)) :
    (⟨e, f, h⟩ : OrientedStep G dir).rev = ⟨e, !f, h⟩ := rfl

private lemma scw_next_idx {n : ℕ} {k : ℕ} (hk : k < n) :
    (k + 1) % n = if k + 1 < n then k + 1 else 0 := by
  split_ifs with hk1
  · exact Nat.mod_eq_of_lt hk1
  · have hkeq : k + 1 = n := by omega
    rw [hkeq, Nat.mod_self]

private lemma scw_dst_getElem {G : Graph V E} {dir : E → V × V} {C : Set E}
    {X : List (OrientedStep G dir)} (hX : IsSimpleClosedWalk G dir C X) {k} (hk : k < X.length) :
    X[k].dst = (X[(k + 1) % X.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hX.1))).src := by
  obtain ⟨hneX, hchX, hclX, _, _, _⟩ := hX
  simp only [scw_next_idx hk]
  split_ifs with hk1
  · exact List.isChain_iff_getElem.mp hchX k hk1
  · simp only [← List.head_eq_getElem hneX, hclX, List.getLast_eq_getElem]; congr 2; omega

private lemma scw_src_inj {G : Graph V E} {dir : E → V × V} {X : List (OrientedStep G dir)}
    (hnd : (X.map OrientedStep.src).Nodup) {i j} (hi : i < X.length) (hj : j < X.length)
    (heq : X[i].src = X[j].src) : i = j := by
  rw [List.nodup_iff_injective_getElem] at hnd
  exact Fin.ext_iff.mp (@hnd ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using heq))

private lemma isSimpleClosedWalk_reverse_rev {G : Graph V E} {dir : E → V × V} {C : Set E}
    {W : List (OrientedStep G dir)} (hW : IsSimpleClosedWalk G dir C W) :
    IsSimpleClosedWalk G dir C (W.reverse.map OrientedStep.rev) := by
  obtain ⟨hne, hch, hcl, hed, hC, hsrc⟩ := hW
  have hlen_pos : 0 < W.length := List.length_pos_iff.mpr hne
  refine ⟨by simp [hne], ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]; intro i hi
    simp only [List.length_map, List.length_reverse] at hi
    simp only [List.getElem_map, List.getElem_reverse, OrientedStep.dst_rev, OrientedStep.src_rev]
    have h := (List.isChain_iff_getElem.mp hch) (W.length - 1 - (i + 1)) (by omega)
    have h2 : W[W.length - 1 - (i + 1) + 1] = W[W.length - 1 - i] := by congr 1; omega
    rw [h2] at h; exact h.symm
  · simp only [List.head_map, List.head_reverse, List.getLast_map, List.getLast_reverse,
      OrientedStep.src_rev, OrientedStep.dst_rev, hcl]
  · have : (W.reverse.map OrientedStep.rev).map OrientedStep.edge =
        (W.map OrientedStep.edge).reverse := by
      rw [List.map_map, List.map_reverse]; congr 1
    rw [this, List.nodup_reverse]; exact hed
  · rw [← hC]; ext e; simp only [mem_ofPred_eq, List.mem_map, List.mem_reverse,
      exists_exists_and_eq_and]; rfl
  · rw [List.nodup_iff_injective_getElem]; intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [List.length_map, List.length_reverse] at hi hj
    simp only [List.getElem_map, List.getElem_reverse, OrientedStep.src_rev] at heq
    rw [scw_dst_getElem ⟨hne, hch, hcl, hed, hC, hsrc⟩ (by omega),
      scw_dst_getElem ⟨hne, hch, hcl, hed, hC, hsrc⟩ (by omega)] at heq
    have hmod := scw_src_inj hsrc (Nat.mod_lt _ hlen_pos) (Nat.mod_lt _ hlen_pos) heq
    rw [scw_next_idx (by omega), scw_next_idx (by omega)] at hmod
    split_ifs at hmod <;> (ext; dsimp; omega)

/-- For any group-labeled graph `(G, dir, φ)`, `cycleGains G dir φ C` is closed under group
inversion, realized by reversing the simple closed walk. -/
theorem cycleGains_inv_mem [Group Γ] {G : Graph V E} {dir : E → V × V} {φ : E → Γ}
    {C : Set E} {α : Γ} (hα : α ∈ cycleGains G dir φ C) :
    α⁻¹ ∈ cycleGains G dir φ C := by
  obtain ⟨W, hW, rfl⟩ := hα
  exact ⟨W.reverse.map OrientedStep.rev, isSimpleClosedWalk_reverse_rev hW,
    walkGain_reverse_rev φ W⟩

private lemma exists_rotation_eq_or_reverse_rev {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {C : Set E}
    {W₁ W₂ : List (OrientedStep G dir)}
    (hW₁ : IsSimpleClosedWalk G dir C W₁) (hW₂ : IsSimpleClosedWalk G dir C W₂) :
    ∃ A B : List (OrientedStep G dir),
      W₂ = A ++ B ∧ (B ++ A = W₁ ∨ B ++ A = W₁.reverse.map OrientedStep.rev) := by
  have hstep_link : ∀ s : OrientedStep G dir, G.IsLink s.edge s.src s.dst := fun s ↦ by
    have hd := hdir s.edge s.mem_edgeSet
    cases s with | mk e f h => cases f <;> simp [step_src_mk, step_dst_mk, hd, hd.symm]
  have hstep_eq_of_src : ∀ {s₁ s₂ : OrientedStep G dir},
      s₁.edge = s₂.edge → s₁.src = s₂.src → ¬ G.IsLoopAt s₁.edge s₁.src → s₁ = s₂ := by
    rintro ⟨e₁, f₁, h₁⟩ ⟨e₂, f₂, h₂⟩ rfl hsrc hnl; have hd := hdir e₁ h₁
    cases f₁ <;> cases f₂ <;> try rfl
    · rw [step_src_mk, step_src_mk] at hsrc; dsimp only at hsrc
      rw [step_src_mk] at hnl
      exact (hnl (isLink_self_iff.mp (by nth_rw 2 [hsrc]; exact hd.symm))).elim
    · rw [step_src_mk, step_src_mk] at hsrc; dsimp only at hsrc
      rw [step_src_mk] at hnl
      exact (hnl (isLink_self_iff.mp (by nth_rw 2 [hsrc]; exact hd))).elim
  have hlen_of_scw : ∀ {X Y : List (OrientedStep G dir)},
      IsSimpleClosedWalk G dir C X → IsSimpleClosedWalk G dir C Y → X.length = Y.length := by
    intro X Y ⟨_, _, _, hedX, hCX, _⟩ ⟨_, _, _, hedY, hCY, _⟩; classical
    have h1 : (X.map OrientedStep.edge).toFinset = (Y.map OrientedStep.edge).toFinset := by
      ext e; simp only [List.mem_toFinset]; exact Set.ext_iff.mp (hCX.trans hCY.symm) e
    have h2 := congrArg Finset.card h1
    rwa [List.toFinset_card_of_nodup hedX, List.toFinset_card_of_nodup hedY,
      List.length_map, List.length_map] at h2
  have hedge_inj : ∀ {X : List (OrientedStep G dir)}, (X.map OrientedStep.edge).Nodup →
      ∀ {i j} (hi : i < X.length) (hj : j < X.length), X[i].edge = X[j].edge → i = j := by
    intro X hnd i j hi hj heq; rw [List.nodup_iff_injective_getElem] at hnd
    exact Fin.ext_iff.mp (@hnd ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using heq))
  have hlen_eq := hlen_of_scw hW₁ hW₂
  obtain ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩ := hW₁
  obtain ⟨hne₂, hch₂, hcl₂, hed₂, hC₂, hsrc₂⟩ := hW₂
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (List.length_pos_iff.mpr hne₁)) with hlen1 | hlen2
  · cases W₁ with
    | nil => exact (hne₁ rfl).elim
    | cons s₁ t₁ =>
      cases t₁ with
      | cons _ _ => simp at hlen1
      | nil =>
        cases W₂ with
        | nil => exact (hne₂ rfl).elim
        | cons s₂ t₂ =>
          cases t₂ with
          | cons _ _ => simp at hlen_eq
          | nil =>
            have hmem : s₁.edge ∈ {e | e ∈ [s₂].map OrientedStep.edge} :=
              hC₂.symm ▸ (hC₁ ▸ List.mem_map_of_mem List.mem_cons_self)
            have hedge : s₁.edge = s₂.edge := by simpa using hmem
            refine ⟨[], [s₂], rfl, ?_⟩
            cases s₁ with | mk e₁ f₁ h₁ => cases s₂ with | mk e₂ f₂ h₂ =>
            dsimp at hedge; subst hedge
            cases f₁ <;> cases f₂ <;> simp [step_rev_mk]
  · have hno_loop : ∀ {X : List (OrientedStep G dir)} (hX : IsSimpleClosedWalk G dir C X),
        2 ≤ X.length → ∀ {k} (hk : k < X.length), ¬ G.IsLoopAt X[k].edge X[k].src := by
      intro X hX hlen2 k hk hl
      have hds : X[k].dst = X[k].src := (hstep_link X[k]).right_unique (isLink_self_iff.mp hl)
      rw [scw_dst_getElem hX hk] at hds
      have hidx := scw_src_inj hX.2.2.2.2.2 (Nat.mod_lt _ (by omega)) hk hds
      rw [scw_next_idx (by omega)] at hidx; split_ifs at hidx <;> omega
    have hrot_scw : ∀ {A B : List (OrientedStep G dir)},
        IsSimpleClosedWalk G dir C (A ++ B) → A ≠ [] → B ≠ [] →
        IsSimpleClosedWalk G dir C (B ++ A) := by
      intro A B ⟨hneAB, hchAB, hclAB, hedAB, hCAB, hsrcAB⟩ hA hB
      refine ⟨List.append_ne_nil_of_left_ne_nil hB A, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.isChain_append] at hchAB ⊢; refine ⟨hchAB.2.1, hchAB.1, fun x hx y hy ↦ ?_⟩
        rw [List.getLast?_eq_some_getLast hB] at hx; rw [List.head?_eq_some_head hA] at hy
        cases hx; cases hy
        rw [List.head_append_of_ne_nil hA,
          List.getLast_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil A hB)] at hclAB
        exact hclAB.symm
      · rw [List.head_append_of_ne_nil hB,
          List.getLast_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hB A)]
        exact ((List.isChain_append.mp hchAB).2.2 (A.getLast hA)
          (List.getLast?_eq_some_getLast hA) (B.head hB) (List.head?_eq_some_head hB)).symm
      · rw [List.map_append] at hedAB ⊢; exact List.nodup_append_comm.mp hedAB
      · rw [← hCAB]; ext e; simp [or_comm]
      · rw [List.map_append] at hsrcAB ⊢; exact List.nodup_append_comm.mp hsrcAB
    have huniq_same_head : ∀ {X Y : List (OrientedStep G dir)},
        IsSimpleClosedWalk G dir C X → IsSimpleClosedWalk G dir C Y →
        ∀ (hX : X ≠ []) (hY : Y ≠ []), X.head hX = Y.head hY → X = Y := by
      intro X Y hX hY hneX hneY hheadXY
      have hlenXY := hlen_of_scw hX hY
      have hlenX2 : 2 ≤ X.length := by
        rw [hlen_of_scw hX ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩]; omega
      refine List.ext_getElem hlenXY fun k hk _ ↦ ?_
      induction k with
      | zero => simpa [List.head_eq_getElem] using hheadXY
      | succ k ih =>
        have hk' : k < X.length := Nat.lt_of_succ_lt hk
        have hprev := ih hk'
        have hsrc_eq : X[k + 1].src = (Y[k + 1]'(hlenXY ▸ hk)).src := by
          rw [← List.isChain_iff_getElem.mp hX.2.1 k hk,
            ← List.isChain_iff_getElem.mp hY.2.1 k (hlenXY ▸ hk), hprev]
        have hedge_mem : (Y[k + 1]'(hlenXY ▸ hk)).edge ∈ C :=
          hY.2.2.2.2.1 ▸ List.mem_map_of_mem (List.getElem_mem _)
        obtain ⟨t, htX, hte⟩ := List.mem_map.mp (hX.2.2.2.2.1.symm ▸ hedge_mem)
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem htX
        have hinc : G.Inc X[m].edge X[k + 1].src := by
          rw [hte, hsrc_eq]; exact (hstep_link _).inc_left
        rcases hinc.eq_or_eq_of_isLink (hstep_link X[m]) with hms | hmd
        · obtain rfl := scw_src_inj hX.2.2.2.2.2 hm hk hms.symm
          exact hstep_eq_of_src hte hsrc_eq (hno_loop hX hlenX2 hk)
        · have hmod := scw_src_inj hX.2.2.2.2.2 hk (Nat.mod_lt _ (by omega))
            (hmd.trans (scw_dst_getElem hX hm))
          rw [scw_next_idx (by omega)] at hmod
          have hm_eq_k : m = k := by split_ifs at hmod; omega
          subst hm_eq_k
          have := hedge_inj hY.2.2.2.1 (hlenXY ▸ hk') (hlenXY ▸ hk)
            ((congrArg OrientedStep.edge (hprev (hlenXY ▸ hk'))).symm.trans hte)
          omega
    have hu_mem : (W₁.head hne₁).src ∈ W₂.map OrientedStep.src := by
      have hsC : (W₁.head hne₁).edge ∈ C :=
        hC₁ ▸ List.mem_map.mpr ⟨W₁.head hne₁, List.head_mem hne₁, rfl⟩
      obtain ⟨t, htW₂, hte⟩ := List.mem_map.mp (hC₂.symm ▸ hsC)
      have hinc0 : G.Inc t.edge (W₁.head hne₁).src := by rw [hte]; exact (hstep_link _).inc_left
      rcases hinc0.eq_or_eq_of_isLink (hstep_link t) with h | h
      · exact List.mem_map.mpr ⟨t, htW₂, h.symm⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem htW₂
        rw [h, scw_dst_getElem ⟨hne₂, hch₂, hcl₂, hed₂, hC₂, hsrc₂⟩ hk]
        exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
    obtain ⟨A, B, hW₂eq, hW₂'_scw, hne₂', hhead₂'_src⟩ :
        ∃ A B, W₂ = A ++ B ∧ IsSimpleClosedWalk G dir C (B ++ A) ∧
          ∃ h : B ++ A ≠ [], ((B ++ A).head h).src = (W₁.head hne₁).src := by
      obtain ⟨s, hsW₂, hssrc⟩ := List.mem_map.mp hu_mem
      obtain ⟨A, B, hW₂eq⟩ := List.append_of_mem hsW₂
      by_cases hA : A = []
      · subst hA; have hW₂B : W₂ = s :: B := by simpa using hW₂eq
        have hBA : (s :: B) ++ [] = W₂ := by simpa using hW₂B.symm
        exact ⟨[], s :: B, hW₂B, hBA ▸ ⟨hne₂, hch₂, hcl₂, hed₂, hC₂, hsrc₂⟩,
          hBA ▸ hne₂, by simpa [hW₂B] using hssrc⟩
      · exact ⟨A, s :: B, hW₂eq,
          hrot_scw (hW₂eq ▸ ⟨hne₂, hch₂, hcl₂, hed₂, hC₂, hsrc₂⟩) hA (List.cons_ne_nil s B),
          List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil s B) A,
          by simpa [List.head_append_of_ne_nil (List.cons_ne_nil s B)] using hssrc⟩
    let W₂' := B ++ A
    have hedge_head : (W₂'.head hne₂').edge ∈ C :=
      hW₂'_scw.2.2.2.2.1 ▸ List.mem_map.mpr ⟨W₂'.head hne₂', List.head_mem hne₂', rfl⟩
    obtain ⟨t, htW₁, hte⟩ := List.mem_map.mp (hC₁.symm ▸ hedge_head)
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem htW₁
    have hinc_head : G.Inc W₁[m].edge (W₁.head hne₁).src := by
      rw [hte, ← hhead₂'_src]; exact (hstep_link _).inc_left
    have hnl_head : ¬ G.IsLoopAt (W₂'.head hne₂').edge (W₂'.head hne₂').src := by
      have hl := hno_loop hW₂'_scw
        (hlen_of_scw hW₂'_scw ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩ ▸ hlen2)
        (List.length_pos_iff.mpr hne₂')
      rwa [← List.head_eq_getElem hne₂'] at hl
    refine ⟨A, B, hW₂eq, ?_⟩
    rcases hinc_head.eq_or_eq_of_isLink (hstep_link W₁[m]) with hms | hmd
    · rw [List.head_eq_getElem] at hms
      obtain rfl := scw_src_inj hsrc₁ (by omega) hm hms
      rw [← List.head_eq_getElem hne₁] at hte
      exact Or.inl (huniq_same_head hW₂'_scw ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩ hne₂' hne₁
        (hstep_eq_of_src hte.symm hhead₂'_src hnl_head))
    · rw [List.head_eq_getElem, scw_dst_getElem ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩ hm] at hmd
      have hmod := scw_src_inj hsrc₁ (by omega) (Nat.mod_lt _ (by omega)) hmd
      rw [scw_next_idx (by omega)] at hmod
      have hmlast : m = W₁.length - 1 := by split_ifs at hmod; omega
      let W₁R := W₁.reverse.map OrientedStep.rev
      have hW₁R := isSimpleClosedWalk_reverse_rev ⟨hne₁, hch₁, hcl₁, hed₁, hC₁, hsrc₁⟩
      have hne₁R : W₁R ≠ [] := by simp [W₁R, hne₁]
      refine Or.inr (huniq_same_head hW₂'_scw hW₁R hne₂' hne₁R ?_)
      simp only [W₁R, List.head_map, List.head_reverse]; refine hstep_eq_of_src ?_ ?_ hnl_head
      · have hlast_edge : (W₁.getLast (by simp [hne₁])).rev.edge =
            W₁[W₁.length - 1].edge := by
          rw [List.getLast_eq_getElem]; rfl
        rw [hlast_edge]; subst hmlast; exact hte.symm
      · simp [OrientedStep.src_rev, ← hcl₁, hhead₂'_src]

/-- In any abelian group-labeled graph `(G, dir, φ)`, any two simple closed walk gains around the
same cycle `C` are either equal or mutually inverse (`|φ(C)| ≤ 2`). -/
theorem cycleGains_subsingleton_up_to_inv [CommGroup Γ] {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) (φ : E → Γ) {C : Set E}
    {α β : Γ} (hα : α ∈ cycleGains G dir φ C) (hβ : β ∈ cycleGains G dir φ C) :
    β = α ∨ β = α⁻¹ := by
  obtain ⟨W₁, hW₁, rfl⟩ := hα
  obtain ⟨W₂, hW₂, rfl⟩ := hβ
  obtain ⟨A, B, rfl, hrot⟩ := exists_rotation_eq_or_reverse_rev hdir hW₁ hW₂
  have hcomm : walkGain φ (A ++ B) = walkGain φ (B ++ A) := by
    rw [walkGain_append, walkGain_append, mul_comm]
  rw [hcomm]
  rcases hrot with hEq | hRev
  · exact Or.inl (congrArg (walkGain φ) hEq)
  · exact Or.inr ((congrArg (walkGain φ) hRev).trans (walkGain_reverse_rev φ W₁))

private noncomputable def orientedStepOfIsLink {G : Graph V E} {dir : E → V × V}
    {e : E} {u v : V} (h : G.IsLink e u v) : OrientedStep G dir := by
  classical
  exact ⟨e, decide (u = (dir e).1 ∧ v = (dir e).2), h.edge_mem⟩

private lemma orientedStepOfIsLink_src {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {e : E} {u v : V}
    (h : G.IsLink e u v) : (orientedStepOfIsLink (dir := dir) h).src = u := by
  classical
  simp only [orientedStepOfIsLink, step_src_mk, decide_eq_true_eq]
  split_ifs with hfwd
  · exact hfwd.1.symm
  · exact ((h.eq_and_eq_or_eq_and_eq (hdir e h.edge_mem)).resolve_left hfwd).1.symm

private lemma orientedStepOfIsLink_dst {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {e : E} {u v : V}
    (h : G.IsLink e u v) : (orientedStepOfIsLink (dir := dir) h).dst = v := by
  classical
  simp only [orientedStepOfIsLink, step_dst_mk, decide_eq_true_eq]
  split_ifs with hfwd
  · exact hfwd.2.symm
  · exact ((h.eq_and_eq_or_eq_and_eq (hdir e h.edge_mem)).resolve_left hfwd).2.symm

private lemma orientedStepOfIsLink_symm {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {e : E} {u v : V}
    (h : G.IsLink e u v) (huv : u ≠ v) :
    orientedStepOfIsLink (dir := dir) h.symm = (orientedStepOfIsLink (dir := dir) h).rev := by
  classical
  simp only [orientedStepOfIsLink]
  ext
  · rfl
  · rw [step_rev_mk]
    rcases h.eq_and_eq_or_eq_and_eq (hdir e h.edge_mem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [huv, huv.symm]

private noncomputable def toOrientedWalk {G : Graph V E} {dir : E → V × V} :
    ∀ {u v : V}, G.Walk u v → List (OrientedStep G dir)
  | _, _, .nil => []
  | _, _, .cons _ h p => orientedStepOfIsLink h :: toOrientedWalk p

private lemma toOrientedWalk_edges {G : Graph V E} {dir : E → V × V} {u v : V} (p : G.Walk u v) :
    (toOrientedWalk (dir := dir) p).map OrientedStep.edge = p.edges := by
  induction p with
  | nil => simp [toOrientedWalk, Walk.edges_nil]
  | cons _ _ _ ih => simp [toOrientedWalk, orientedStepOfIsLink, Walk.edges_cons, ih]

private lemma toOrientedWalk_srcs {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {u v : V} (p : G.Walk u v) :
    (toOrientedWalk (dir := dir) p).map OrientedStep.src = p.support.dropLast := by
  induction p with
  | nil => simp [toOrientedWalk, Walk.support_nil]
  | cons e h p ih =>
    cases p with
    | nil =>
      simp [toOrientedWalk, orientedStepOfIsLink_src hdir, Walk.support_cons, Walk.support_nil]
    | cons e' h' p' =>
      rw [toOrientedWalk, List.map_cons, orientedStepOfIsLink_src hdir, Walk.support_cons,
        List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]
      exact congrArg (_ :: ·) ih

private lemma toOrientedWalk_append {G : Graph V E} {dir : E → V × V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    toOrientedWalk (dir := dir) (p.append q) = toOrientedWalk p ++ toOrientedWalk q := by
  induction p with
  | nil => simp [toOrientedWalk, Walk.nil_append]
  | cons _ _ _ ih => simp [toOrientedWalk, Walk.cons_append, ih]

private lemma toOrientedWalk_reverse_of_isPath {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) :
    toOrientedWalk (dir := dir) p.reverse = (toOrientedWalk p).reverse.map OrientedStep.rev := by
  induction p with
  | nil => simp [toOrientedWalk]
  | @cons a b c e h p' ih =>
    obtain ⟨hp', ha⟩ := (Walk.isPath_cons e h p').mp hp
    have hab : a ≠ b := fun hEq ↦ ha (hEq ▸ p'.start_mem_support)
    rw [Walk.reverse_cons, toOrientedWalk_append, ih hp', IsLink.toWalk_eq_cons, toOrientedWalk,
      toOrientedWalk]
    conv_rhs => rw [toOrientedWalk, List.reverse_cons, List.map_append, List.map_singleton]
    exact congrArg (_ ++ ·) (congrArg List.singleton (orientedStepOfIsLink_symm hdir h hab))

private lemma toOrientedWalk_isSimpleClosedWalk {G : Graph V E} {dir : E → V × V}
    (hdir : ∀ e ∈ E(G), G.IsLink e (dir e).1 (dir e).2) {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) :
    IsSimpleClosedWalk G dir (walkEdgeSet p) (toOrientedWalk p) := by
  have hne : toOrientedWalk (dir := dir) p ≠ [] := by
    cases p with | nil => exact (hp.ne_nil rfl).elim | cons _ _ _ => simp [toOrientedWalk]
  have hchain : ∀ {a b : V} (q : G.Walk a b),
      (toOrientedWalk (dir := dir) q).IsChain (fun s₁ s₂ ↦ s₁.dst = s₂.src) := by
    intro a b q; induction q with
    | nil => exact List.IsChain.nil
    | cons _ h q' ih =>
      cases q' with
      | nil => simp [toOrientedWalk]
      | cons _ h' q'' =>
        rw [toOrientedWalk, toOrientedWalk, List.isChain_cons_cons]
        exact ⟨(orientedStepOfIsLink_dst hdir h).trans (orientedStepOfIsLink_src hdir h').symm, ih⟩
  have hhead : ((toOrientedWalk (dir := dir) p).head hne).src = u := by
    cases p with | nil => exact (hp.ne_nil rfl).elim | cons _ h _ =>
      simp [toOrientedWalk, orientedStepOfIsLink_src hdir]
  have hlast : ∀ {a b : V} (q : G.Walk a b) (hq : toOrientedWalk (dir := dir) q ≠ []),
      ((toOrientedWalk (dir := dir) q).getLast hq).dst = b := by
    intro a b q; induction q with
    | nil => intro hq; exact (hq rfl).elim
    | cons _ h q' ih =>
      intro _; cases q' with
      | nil => simp [toOrientedWalk, orientedStepOfIsLink_dst hdir]
      | cons _ h' q'' =>
        simp only [toOrientedWalk]; exact ih (by simp [toOrientedWalk])
  refine ⟨hne, hchain p, hhead.trans (hlast p hne).symm,
    (toOrientedWalk_edges p).symm ▸ (Walk.isTrail_def p).mp hp.isTrail, ?_, ?_⟩
  · ext e; simp [toOrientedWalk_edges]
  · rw [toOrientedWalk_srcs hdir]
    exact (p.tail_support_perm_dropLast_support.nodup_iff).mp hp.support_tail_nodup

/-- Every circuit `C` of `(completeLabeledGraph n Γ).cycleMatroid` admits at least one simple
closed walk, so `cycleGains` is nonempty on `C`. -/
theorem cycleGains_nonempty_of_isCircuit [Group Γ] {n : ℕ}
    {C : Set (LabeledEdge n Γ)} (hC : (completeLabeledGraph n Γ).cycleMatroid.IsCircuit C) :
    (cycleGains (completeLabeledGraph n Γ) (canonicalDir n Γ) (canonicalGain n Γ) C).Nonempty := by
  obtain ⟨u, _, p, hp, hEq⟩ := cycleMatroid_isCircuit_iff.mp hC
  exact ⟨walkGain (canonicalGain n Γ) (toOrientedWalk (dir := canonicalDir n Γ) p),
    toOrientedWalk (dir := canonicalDir n Γ) p,
    hEq ▸ toOrientedWalk_isSimpleClosedWalk (fun e _ ↦ canonicalDir_isLink n Γ e) hp, rfl⟩

/-- For an unbalanced cycle `C` of $K_n^\Gamma$, `1 ∉ cycleGains ... C`. -/
theorem one_notMem_cycleGains_of_not_balanced [Group Γ] {n : ℕ}
    {C : Set (LabeledEdge n Γ)} (hC : (completeLabeledGraph n Γ).cycleMatroid.IsCircuit C)
    (hCbal : C ∉ completeBalancedCycles n Γ) :
    (1 : Γ) ∉ cycleGains (completeLabeledGraph n Γ) (canonicalDir n Γ) (canonicalGain n Γ) C :=
  fun h1 ↦ hCbal ⟨hC, h1⟩

/-- Every walk gain around an unbalanced cycle `C` of $K_n^\Gamma$ is non-identity. -/
theorem ne_one_of_mem_cycleGains_of_not_balanced [Group Γ] {n : ℕ}
    {C : Set (LabeledEdge n Γ)} (hC : (completeLabeledGraph n Γ).cycleMatroid.IsCircuit C)
    (hCbal : C ∉ completeBalancedCycles n Γ) {α : Γ}
    (hα : α ∈ cycleGains (completeLabeledGraph n Γ) (canonicalDir n Γ) (canonicalGain n Γ) C) :
    α ≠ 1 :=
  fun hEq ↦ one_notMem_cycleGains_of_not_balanced hC hCbal (hEq ▸ hα)

end CycleGainsAbelian

section CycleProjMatroid

private lemma finrank_zmod_pi_eq_finrank_galoisField_pi (p j i : ℕ) [Fact p.Prime]
    (hi : 0 < i) (hij : i ∣ j) :
    Module.finrank (ZMod p) (Fin j → ZMod p) =
      Module.finrank (ZMod p) (Fin (j / i) → GaloisField p i) := by
  rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype,
    GaloisField.finrank p hi.ne', Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Nat.div_mul_cancel hij]

/-- A `ℤ/pℤ`-linear isomorphism between `(Fin j → ZMod p)` and `(Fin (j / i) → GaloisField p i)`
for a positive divisor `i ∣ j`. -/
noncomputable def elemAbelianLinearEquiv (p j i : ℕ) [Fact p.Prime]
    (hi : 0 < i) (hij : i ∣ j) :
    (Fin j → ZMod p) ≃ₗ[ZMod p] (Fin (j / i) → GaloisField p i) :=
  LinearEquiv.ofFinrankEq (R := ZMod p) (M := Fin j → ZMod p)
    (M' := Fin (j / i) → GaloisField p i)
    (finrank_zmod_pi_eq_finrank_galoisField_pi p j i hi hij)

/-- Identification $f_i : \mathbb{Z}_p^j \to \mathbb{F}_{p^i}^{j/i}$ of the elementary abelian
group $\mathbb{Z}_p^j$ with the underlying $\mathbb{Z}_p$-vector space of
$\mathrm{GF}(p^i)^{j/i}$ for a positive divisor `i ∣ j`. -/
@[expose]
noncomputable def elemAbelianToFieldVec (p j i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    (α : Multiplicative (Fin j → ZMod p)) : Fin (j / i) → GaloisField p i :=
  elemAbelianLinearEquiv p j i hi hij (Multiplicative.toAdd α)

@[simp]
theorem elemAbelianToFieldVec_one (p j i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j) :
    elemAbelianToFieldVec p j i hi hij 1 = 0 := by simp [elemAbelianToFieldVec]

@[simp]
theorem elemAbelianToFieldVec_mul (p j i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    (α β : Multiplicative (Fin j → ZMod p)) :
    elemAbelianToFieldVec p j i hi hij (α * β) =
      elemAbelianToFieldVec p j i hi hij α + elemAbelianToFieldVec p j i hi hij β := by
  simp [elemAbelianToFieldVec]

@[simp]
theorem elemAbelianToFieldVec_inv (p j i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    (α : Multiplicative (Fin j → ZMod p)) :
    elemAbelianToFieldVec p j i hi hij α⁻¹ = -elemAbelianToFieldVec p j i hi hij α := by
  simp [elemAbelianToFieldVec]

@[simp]
theorem elemAbelianToFieldVec_eq_zero_iff (p j i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    {α : Multiplicative (Fin j → ZMod p)} :
    elemAbelianToFieldVec p j i hi hij α = 0 ↔ α = 1 := by simp [elemAbelianToFieldVec]

theorem elemAbelianToFieldVec_ne_zero (p j i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    {α : Multiplicative (Fin j → ZMod p)} (hα : α ≠ 1) :
    elemAbelianToFieldVec p j i hi hij α ≠ 0 :=
  (elemAbelianToFieldVec_eq_zero_iff p j i hi hij).not.mpr hα

private lemma ones_vec_ne_zero (p j i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j) (hj : 0 < j) :
    (fun _ : Fin (j / i) ↦ (1 : GaloisField p i)) ≠ 0 :=
  fun h0 ↦ one_ne_zero (congr_fun h0 ⟨0, Nat.div_pos (Nat.le_of_dvd hj hij) hi⟩)

/-- The projective cycle map $g_i$ sending each unbalanced cycle `C` of $K_n^{\mathbb{Z}_p^j}$
to the point `[f_i(α)]` of $\mathrm{PG}((j/i) - 1, p^i)$ spanned by any simple closed walk gain
`α ∈ cycleGains ... C`. -/
noncomputable def cycleProjMap (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    (hj : 0 < j) (C : Set (LabeledEdge n (Multiplicative (Fin j → ZMod p)))) :
    ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i) := by
  classical
  exact if hC :
      (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid.IsCircuit C ∧
      C ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p)) then
    let α := (cycleGains_nonempty_of_isCircuit hC.1).choose
    have hα := (cycleGains_nonempty_of_isCircuit hC.1).choose_spec
    Projectivization.mk (GaloisField p i) (elemAbelianToFieldVec p j i hi hij α)
      (elemAbelianToFieldVec_ne_zero p j i hi hij
        (ne_one_of_mem_cycleGains_of_not_balanced hC.1 hC.2 hα))
  else
    Projectivization.mk (GaloisField p i) (fun _ : Fin (j / i) ↦ (1 : GaloisField p i))
      (ones_vec_ne_zero p j i hi hij hj)

/-- Well-definedness of `cycleProjMap`: for any unbalanced cycle `C` of $K_n^{\mathbb{Z}_p^j}$
and any simple closed walk gain `β ∈ cycleGains ... C`, `cycleProjMap ... C = [f_i(β)]`. -/
theorem cycleProjMap_eq_mk_of_mem_cycleGains (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i)
    (hij : i ∣ j) (hj : 0 < j) {C : Set (LabeledEdge n (Multiplicative (Fin j → ZMod p)))}
    (hC : (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid.IsCircuit C)
    (hCbal : C ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p)))
    {β : Multiplicative (Fin j → ZMod p)}
    (hβ : β ∈ cycleGains (completeLabeledGraph n (Multiplicative (Fin j → ZMod p)))
      (canonicalDir n _) (canonicalGain n _) C) :
    cycleProjMap n j p i hi hij hj C =
      Projectivization.mk (GaloisField p i) (elemAbelianToFieldVec p j i hi hij β)
        (elemAbelianToFieldVec_ne_zero p j i hi hij
          (ne_one_of_mem_cycleGains_of_not_balanced hC hCbal hβ)) := by
  classical
  have hcond : (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid.IsCircuit C ∧
      C ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p)) := ⟨hC, hCbal⟩
  rw [cycleProjMap, dite_eq_left]
  swap; · exact hcond
  set α := (cycleGains_nonempty_of_isCircuit hcond.1).choose
  have hα := (cycleGains_nonempty_of_isCircuit hcond.1).choose_spec
  rcases cycleGains_subsingleton_up_to_inv
      (fun e _ ↦ canonicalDir_isLink n (Multiplicative (Fin j → ZMod p)) e)
      (canonicalGain n (Multiplicative (Fin j → ZMod p))) hα hβ with hEq | hInv
  · subst hEq; rfl
  · rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(-1 : (GaloisField p i)ˣ), ?_⟩
    simp [hInv]

private noncomputable def cycleProjRank (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    (hj : 0 < j) (K : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i)))
    (𝒞 : Set (Set (LabeledEdge n (Multiplicative (Fin j → ZMod p))))) : ℕ :=
  K.rk (cycleProjMap n j p i hi hij hj ''
    {C ∈ 𝒞 | C ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))})

private lemma isMatroidRankOn_cycleProjRank (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i)
    (hij : i ∣ j) (hj : 0 < j)
    (K : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i))) :
    IsMatroidRankOn
      {C | (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid.IsCircuit C}
      (cycleProjRank n j p i hi hij hj K) := by
  have : K.Finite := ⟨Set.toFinite K.E⟩
  refine ⟨by simp [cycleProjRank], fun 𝒞 _ C _ ↦ ?_, fun 𝒞₁ _ 𝒞₂ _ ↦ ?_⟩
  · by_cases hCbal : C ∈ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))
    · have himg : cycleProjMap n j p i hi hij hj ''
          {D ∈ insert C 𝒞 | D ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))} =
          cycleProjMap n j p i hi hij hj ''
            {D ∈ 𝒞 | D ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))} := by
        congr 1; ext D; by_cases hDC : D = C <;> simp [hDC, hCbal]
      simp only [cycleProjRank, himg]; exact ⟨le_rfl, Nat.le_succ _⟩
    · have himg : cycleProjMap n j p i hi hij hj ''
          {D ∈ insert C 𝒞 | D ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))} =
          insert (cycleProjMap n j p i hi hij hj C) (cycleProjMap n j p i hi hij hj ''
            {D ∈ 𝒞 | D ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))}) := by
        rw [← image_insert_eq]; congr 1; ext D; by_cases hDC : D = C <;> simp [hDC, hCbal]
      dsimp only [cycleProjRank]; rw [himg]
      exact ⟨K.rk_mono (subset_insert _ _), rk_insert_le (K.isRkFinite_set _) _⟩
  · set S₁ := {D ∈ 𝒞₁ | D ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))}
    set S₂ := {D ∈ 𝒞₂ | D ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))}
    have hinter_eq :
        {D ∈ 𝒞₁ ∩ 𝒞₂ | D ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))} =
        S₁ ∩ S₂ := by
      ext D; simp only [S₁, S₂, mem_ofPred_eq, mem_inter_iff]; tauto
    have hunion_eq :
        {D ∈ 𝒞₁ ∪ 𝒞₂ | D ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))} =
        S₁ ∪ S₂ := by
      ext D; simp only [S₁, S₂, mem_ofPred_eq, mem_union]; tauto
    dsimp only [cycleProjRank]; rw [hinter_eq, hunion_eq, image_union]
    have hmono := K.rk_mono (image_inter_subset (cycleProjMap n j p i hi hij hj) S₁ S₂)
    have hsub := K.rk_submod (cycleProjMap n j p i hi hij hj '' S₁)
      (cycleProjMap n j p i hi hij hj '' S₂)
    change K.rk (cycleProjMap n j p i hi hij hj '' (S₁ ∩ S₂)) +
        (K.rk (cycleProjMap n j p i hi hij hj '' S₁ ∪ cycleProjMap n j p i hi hij hj '' S₂)) ≤
      K.rk (cycleProjMap n j p i hi hij hj '' S₁) +
        K.rk (cycleProjMap n j p i hi hij hj '' S₂)
    omega

/-- **Definition `cycle map`**: for a matroid `K` on $\mathrm{PG}((j/i) - 1, p^i)$,
`cycleProjMatroid n j p i hi hij hj K` is the matroid $N(n, j, p, K)$ on the set of cycles of
$K_n^{\mathbb{Z}_p^j}$ with rank function
$r_N(\mathcal{C}) = r_K(\{g_i(C) \mid C \in \mathcal{C} \setminus \mathcal{B}\})$,
where $\mathcal{B} = \mathcal{B}_n^{\mathbb{Z}_p^j}$. -/
noncomputable def cycleProjMatroid (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    (hj : 0 < j) (K : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i))) :
    Matroid (Set (LabeledEdge n (Multiplicative (Fin j → ZMod p)))) :=
  ofSubmodularRank (Set.toFinite _) (cycleProjRank n j p i hi hij hj K)
    (isMatroidRankOn_cycleProjRank n j p i hi hij hj K)

/-- The ground set of `cycleProjMatroid` is the set of cycles of $K_n^{\mathbb{Z}_p^j}$. -/
@[simp, grind =]
theorem cycleProjMatroid_ground (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    (hj : 0 < j) (K : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i))) :
    (cycleProjMatroid n j p i hi hij hj K).E =
      {C | (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid.IsCircuit C} :=
  ofSubmodularRank_ground _ _ _

/-- `cycleProjMatroid` is a finite matroid. -/
instance instFiniteCycleProjMatroid (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    (hj : 0 < j) (K : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i))) :
    (cycleProjMatroid n j p i hi hij hj K).Finite :=
  instFiniteOfSubmodularRank _ _ _

/-- Subset rank formula for `cycleProjMatroid` on collections of cycles of $K_n^{\mathbb{Z}_p^j}$.
-/
theorem cycleProjMatroid_rk_eq (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    (hj : 0 < j) (K : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i)))
    {𝒞 : Set (Set (LabeledEdge n (Multiplicative (Fin j → ZMod p))))}
    (h𝒞 : 𝒞 ⊆ (cycleProjMatroid n j p i hi hij hj K).E) :
    (cycleProjMatroid n j p i hi hij hj K).rk 𝒞 =
      K.rk (cycleProjMap n j p i hi hij hj ''
        {C ∈ 𝒞 | C ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))}) :=
  ofSubmodularRank_rk_eq h𝒞

/-- Ambient rank formula for `cycleProjMatroid`. -/
theorem cycleProjMatroid_rank_eq (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    (hj : 0 < j) (K : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i))) :
    (cycleProjMatroid n j p i hi hij hj K).rank =
      K.rk (cycleProjMap n j p i hi hij hj ''
        {C ∈ (cycleProjMatroid n j p i hi hij hj K).E |
          C ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))}) :=
  ofSubmodularRank_rank_eq _ _ _

/-- When `K` is loopless on full ground set `Set.univ`, a cycle `C` of $K_n^{\mathbb{Z}_p^j}$ is a
loop of `cycleProjMatroid n j p i hi hij hj K` if and only if `C` is balanced. -/
theorem cycleProjMatroid_isLoop_iff_of_loopless (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i)
    (hij : i ∣ j) (hj : 0 < j)
    {K : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i))}
    [K.Loopless] (hKE : K.E = Set.univ)
    {C : Set (LabeledEdge n (Multiplicative (Fin j → ZMod p)))}
    (hC : (completeLabeledGraph n (Multiplicative (Fin j → ZMod p))).cycleMatroid.IsCircuit C) :
    (cycleProjMatroid n j p i hi hij hj K).IsLoop C ↔
      C ∈ completeBalancedCycles n (Multiplicative (Fin j → ZMod p)) := by
  let N := cycleProjMatroid n j p i hi hij hj K
  have hCE : C ∈ N.E := hC
  rw [← singleton_isCircuit, isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff,
    singleton_subset_iff, and_iff_left hCE]
  have hsdiff : ∀ x ∈ ({C} : Set _), N.Indep ({C} \ {x}) := by rintro x rfl; simp
  rw [and_iff_left hsdiff]
  dsimp only [N, cycleProjMatroid]
  rw [ofSubmodularRank_indep_iff, ncard_singleton, singleton_subset_iff, mem_ofPred_eq,
    and_iff_right hC]
  dsimp only [cycleProjRank]
  by_cases hCbal : C ∈ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))
  · have hemp : {D ∈ ({C} : Set _) |
        D ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))} = ∅ := by
      ext D; simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and,
        not_not]
      rintro rfl; exact hCbal
    rw [hemp, image_empty, K.rk_empty]; simp [hCbal]
  · have hsing : {D ∈ ({C} : Set _) |
        D ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))} = {C} := by
      ext D; simp only [mem_ofPred_eq, mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl; exact hCbal
    rw [hsing, image_singleton]
    have hnl : K.IsNonloop (cycleProjMap n j p i hi hij hj C) :=
      K.isNonloop_of_loopless (hKE ▸ mem_univ _)
    have hrk1 : K.rk {cycleProjMap n j p i hi hij hj C} = 1 := by
      rw [hnl.indep.rk_eq_ncard, ncard_singleton]
    rw [hrk1]; simp [hCbal]

/-- If `K'` is a quotient of `K`, then `cycleProjMatroid n j p i hi hij hj K'` is a quotient of
`cycleProjMatroid n j p i hi hij hj K`. -/
theorem cycleProjMatroid_isQuotient (n j p i : ℕ) [Fact p.Prime] (hi : 0 < i) (hij : i ∣ j)
    (hj : 0 < j) {K K' : Matroid (ℙ (GaloisField p i) (Fin (j / i) → GaloisField p i))}
    (hq : K'.IsQuotient K) :
    (cycleProjMatroid n j p i hi hij hj K').IsQuotient
      (cycleProjMatroid n j p i hi hij hj K) := by
  have : K.Finite := ⟨Set.toFinite K.E⟩
  have : K'.Finite := ⟨Set.toFinite K'.E⟩
  rw [isQuotient_iff_rk_sub_le]
  refine ⟨rfl, fun 𝒞₁ 𝒞₂ h12 h2E ↦ ?_⟩
  rw [cycleProjMatroid_rk_eq n j p i hi hij hj K' (h12.trans h2E),
    cycleProjMatroid_rk_eq n j p i hi hij hj K' h2E,
    cycleProjMatroid_rk_eq n j p i hi hij hj K (h12.trans h2E),
    cycleProjMatroid_rk_eq n j p i hi hij hj K h2E]
  set S₁ := cycleProjMap n j p i hi hij hj ''
    {C ∈ 𝒞₁ | C ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))}
  set S₂ := cycleProjMap n j p i hi hij hj ''
    {C ∈ 𝒞₂ | C ∉ completeBalancedCycles n (Multiplicative (Fin j → ZMod p))}
  have hS12 : S₁ ⊆ S₂ := image_mono fun C ⟨hC₁, hCb⟩ ↦ ⟨h12 hC₁, hCb⟩
  have hsub := hq.rk_sub_le (inter_subset_inter_left K.E hS12)
  rwa [← hq.ground_eq, rk_inter_ground, rk_inter_ground, hq.ground_eq,
    rk_inter_ground, rk_inter_ground] at hsub

end CycleProjMatroid

end Papers.arxiv_2104_08257

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïc Magne, Christophe Paul, Abhijat
   Sharma, Dimitrios M. Thilikos, "Edge-trewidth: Algorithmic and combinatorial properties",
   arXiv:2112.07524, https://arxiv.org/abs/2112.07524. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07524.UniversalObstructionsClaim4

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Section 5: Tree-Cut Width Incomparability and Weak-Topological-Minor Path Lifting

This module proves:

1. **Incomparability with tree-cut width (`paramIncomparable_wallImmersion_etw`)**:
   Following Wollan (2015), tree-cut width is parametrically equivalent to the wall-immersion
   parameter `wallImmersionParam`. We define the `θ_3`-star `thetaStarGraph m`, prove
   `etw (thetaStarGraph m).graph ≤ 3` and
   `IsImmersion (wallGraph r hr) (thetaStarGraph (wallGraph r hr).n)`, and prove
   `wallImmersionParam (thetaGraph k) = 0`, establishing
   `ParamIncomparable wallImmersionParam etwParam`.
2. **Weak-topological-minor path lifting (`WeakTopMinor.exists_path_avoiding_of_vdeg_ge`)** and
   vertex-count monotonicity (`WeakTopMinor.n_le`), used in `UniversalObstructionsObs1`.
-/

public section

namespace Papers.arxiv_2112_07524

open Combinatorics SimpleGraph

/-! ### 1. Incomparability with Tree-Cut Width (`wallImmersionParam`) -/

section TreeCutIncomparability

/-- The `θ_3`-star `thetaStarGraph m`: a center vertex `0` joined by `3` parallel edges to each
leaf `1, …, m` (`m + 1` vertices, `3 * m` edges). -/
@[expose] def thetaStarGraph (m : ℕ) : FinMultigraph where
  n := m + 1
  m := 3 * m
  graph := ⟨fun e : Fin (3 * m) ↦
    s(⟨0, Nat.zero_lt_succ m⟩, ⟨e.1 / 3 + 1, by have := e.isLt; omega⟩)⟩
  loopless := by
    rw [Multigraph.isLoopless_iff]
    intro e hdiag
    change (s((⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)), ⟨e.1 / 3 + 1, _⟩)).IsDiag at hdiag
    rw [Sym2.mk_isDiag_iff] at hdiag
    have hv := congrArg Fin.val hdiag; dsimp only at hv; omega

/-- Every `θ_3`-star has edge-treewidth at most `3` (witnessed by the natural linear layout
`0, 1, …, m`). -/
theorem etw_thetaStarGraph_le_three (m : ℕ) : etw (thetaStarGraph m).graph ≤ 3 := by
  classical
  rw [etw_le_iff, hasEtwLe_iff]
  refine ⟨(thetaStarGraph m).n, Equiv.refl _, layoutCost_le_iff.mpr fun i ↦ ?_⟩
  rw [deltaEC_eq]
  by_cases hi : i.1 = 0
  · have hcut : edgeCut (thetaStarGraph m).graph
        (layoutComp (thetaStarGraph m).graph (Equiv.refl _) i) = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      have hsub := edgeCut_layoutComp_subset_layoutSuffix (thetaStarGraph m).graph
        (Equiv.refl _) i he
      rcases mem_edgeCut_iff.mp hsub with ⟨_, _, v, hv, _⟩
      apply hv
      exact (mem_layoutSuffix_iff).mpr (Fin.le_def.mpr (by omega))
    rw [hcut, Set.ncard_empty]
    exact Nat.zero_le 3
  · have hcomp : layoutComp (thetaStarGraph m).graph (Equiv.refl _) i = {i} := by
      ext v
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hv
        rcases (mem_layoutComp_iff).mp hv with ⟨hvS, hreach⟩
        obtain ⟨p⟩ := hreach
        cases p with
        | nil => rfl
        | @cons _ w _ hadj _ =>
          have hadjG : (thetaStarGraph m).graph.Adj i w.1 :=
            (Multigraph.toSimpleGraph_adj _).mp hadj
          rcases ((thetaStarGraph m).graph.adj_iff).mp hadjG with ⟨_, e, he⟩
          change s(⟨0, _⟩, ⟨e.1 / 3 + 1, _⟩) = s(i, w.1) at he
          rcases Sym2.eq_iff.mp he with ⟨h0, _⟩ | ⟨h0, _⟩
          · have hv0 := congrArg Fin.val h0; dsimp only at hv0; omega
          · have hwS : i ≤ w.1 := (mem_layoutSuffix_iff).mp w.2
            have hv0 := congrArg Fin.val h0; dsimp only at hv0
            have hle : i.1 ≤ w.1.1 := Fin.le_def.mp hwS
            omega
      · intro hv; rw [hv]
        exact self_mem_layoutComp (thetaStarGraph m).graph (Equiv.refl _) i
    rw [hcomp]
    let E_i : Finset (Fin (3 * m)) :=
      Finset.univ.filter fun e : Fin (3 * m) ↦ e.1 / 3 + 1 = i.1
    have hsub : edgeCut (thetaStarGraph m).graph ({i} : Set (Fin (thetaStarGraph m).n)) ⊆
        (E_i : Set (Fin (3 * m))) := by
      intro e he
      rcases mem_edgeCut_iff.mp he with ⟨u, hu, v, hv, hlink⟩
      rw [Set.mem_singleton_iff] at hu
      have hends := hlink.ends_eq
      rw [hu] at hends
      change s(⟨0, _⟩, ⟨e.1 / 3 + 1, _⟩) = s(i, v) at hends
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rcases Sym2.eq_iff.mp hends with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact (hi (congrArg Fin.val h1).symm).elim
      · exact congrArg Fin.val h2
    have hcard : E_i.card ≤ 3 := by
      have hiLt : i.1 < m + 1 := i.isLt
      have himg : E_i ⊆ (Finset.univ : Finset (Fin 3)).image
          (fun r : Fin 3 ↦ ⟨3 * (i.1 - 1) + r.1, by have := r.isLt; omega⟩) := by
        intro e he
        have hdiv := (Finset.mem_filter.mp he).2
        refine Finset.mem_image.mpr ⟨⟨e.1 % 3, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
        exact Fin.ext (by dsimp only; omega)
      exact (Finset.card_le_card himg).trans (Finset.card_image_le.trans (by simp))
    calc (edgeCut (thetaStarGraph m).graph ({i} : Set (Fin (thetaStarGraph m).n))).ncard
        ≤ (E_i : Set (Fin (3 * m))).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = E_i.card := Set.ncard_coe_finset E_i
      _ ≤ 3 := hcard

/-- Vertex counts are monotone under `IsImmersion`. -/
theorem IsImmersion.n_le {H G : FinMultigraph} (h : IsImmersion H G) : H.n ≤ G.n := by
  induction h with
  | of_subgraph hsub =>
    rcases isMultigraphSubgraph_iff.mp hsub with ⟨f, hfV, _⟩
    have := Fintype.card_le_of_injective f.toVertex hfV
    simpa only [Fintype.card_fin] using this
  | of_lift hlift =>
    rcases liftStep_iff.mp hlift with ⟨_, _, _, _, _, _, _, _, _, _, fV, _, _, _⟩
    have := Fintype.card_congr fV
    simp only [Fintype.card_fin] at this
    exact this.symm.le
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Intermediate graph obtained from `H` by adding center `0`, keeping the first `t` edges of `H`
lifted on `{1, …, H.n}`, and splitting each remaining edge `j ≥ t` into two spokes to `0`. -/
private noncomputable def starLiftStage (H : FinMultigraph) (t : ℕ) (ht : t ≤ H.m) :
    FinMultigraph where
  n := H.n + 1
  m := 2 * H.m - t
  graph := ⟨fun e : Fin (2 * H.m - t) ↦
    if h1 : e.1 < t then
      s(⟨(edgeEndA H ⟨e.1, by omega⟩).1 + 1,
          by have := (edgeEndA H ⟨e.1, by omega⟩).isLt; omega⟩,
        ⟨(edgeEndB H ⟨e.1, by omega⟩).1 + 1,
          by have := (edgeEndB H ⟨e.1, by omega⟩).isLt; omega⟩)
    else if (e.1 - t) % 2 = 0 then
      s(⟨0, Nat.zero_lt_succ H.n⟩,
        ⟨(edgeEndA H ⟨t + (e.1 - t) / 2, by have := e.isLt; omega⟩).1 + 1,
          by have := (edgeEndA H ⟨t + (e.1 - t) / 2, by have := e.isLt; omega⟩).isLt; omega⟩)
    else
      s(⟨0, Nat.zero_lt_succ H.n⟩,
        ⟨(edgeEndB H ⟨t + (e.1 - t) / 2, by have := e.isLt; omega⟩).1 + 1,
          by have := (edgeEndB H ⟨t + (e.1 - t) / 2, by have := e.isLt; omega⟩).isLt; omega⟩)⟩
  loopless := by
    rw [Multigraph.isLoopless_iff]
    intro e hdiag
    change Sym2.IsDiag
      (if h1 : e.1 < t then _ else if (e.1 - t) % 2 = 0 then _ else _) at hdiag
    split_ifs at hdiag with h1 h2
    · rw [Sym2.mk_isDiag_iff] at hdiag
      have hval := congrArg Fin.val hdiag; dsimp only at hval
      exact edgeEnd_ne H ⟨e.1, by omega⟩ (Fin.ext (by omega))
    · rw [Sym2.mk_isDiag_iff] at hdiag
      have hval := congrArg Fin.val hdiag; dsimp only at hval; omega
    · rw [Sym2.mk_isDiag_iff] at hdiag
      have hval := congrArg Fin.val hdiag; dsimp only at hval; omega

/-- Every finite loopless multigraph `H` of maximum edge-degree `≤ 3` immerses in
`thetaStarGraph H.n`. -/
theorem isImmersion_of_edeg_le_three (H : FinMultigraph)
    (hdeg : ∀ v : Fin H.n, edeg H.graph v ≤ 3) :
    IsImmersion H (thetaStarGraph H.n) := by
  classical
  -- Step 1: `starLiftStage H 0` is a subgraph of `thetaStarGraph H.n`.
  have hstage0 : IsMultigraphSubgraph (starLiftStage H 0 (Nat.zero_le _)).graph
      (thetaStarGraph H.n).graph := by
    let G0 := starLiftStage H 0 (Nat.zero_le _)
    let endOf : Fin G0.m → Fin H.n := fun e ↦
      if e.1 % 2 = 0 then
        edgeEndA H ⟨e.1 / 2, by have := e.isLt; change e.1 < 2 * H.m at this; omega⟩
      else edgeEndB H ⟨e.1 / 2, by have := e.isLt; change e.1 < 2 * H.m at this; omega⟩
    let fiber (v : Fin H.n) : Finset (Fin G0.m) := Finset.univ.filter fun e ↦ endOf e = v
    have hfiber_card : ∀ v : Fin H.n, (fiber v).card ≤ 3 := by
      intro v
      let incSet : Finset (Fin H.m) := Finset.univ.filter fun e : Fin H.m ↦ H.graph.Inc e v
      have hcard_inc : incSet.card = edeg H.graph v := by
        rw [edeg_eq, ← Set.ncard_coe_finset]; congr 1; ext e; simp [incSet]
      have hmaps : Set.MapsTo
          (fun e : Fin G0.m ↦ (⟨e.1 / 2, by have := e.isLt; change e.1 < 2 * H.m at this; omega⟩ :
            Fin H.m)) (fiber v : Set (Fin G0.m)) (incSet : Set (Fin H.m)) := by
        intro e he
        have heq := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        dsimp only [endOf] at heq
        split_ifs at heq
        · rw [← heq]; exact (H.graph.inc_iff).mpr (edgeEnd_isLink H _).left_mem
        · rw [← heq]; exact (H.graph.inc_iff).mpr (edgeEnd_isLink H _).right_mem
      have hinj : Set.InjOn
          (fun e : Fin G0.m ↦ (⟨e.1 / 2, by have := e.isLt; change e.1 < 2 * H.m at this; omega⟩ :
            Fin H.m)) (fiber v : Set (Fin G0.m)) := by
        intro e1 he1 e2 he2 hdiv
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he1)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he2)).2
        have hdiv' : e1.1 / 2 = e2.1 / 2 := congrArg Fin.val hdiv
        have hmod : e1.1 % 2 = e2.1 % 2 := by
          dsimp only [endOf] at h1 h2
          by_cases m1 : e1.1 % 2 = 0 <;> by_cases m2 : e2.1 % 2 = 0
          · omega
          · simp only [m1, m2, ↓reduceIte] at h1 h2
            exfalso
            have hidx : (⟨e1.1 / 2, by have := e1.isLt; change e1.1 < 2 * H.m at this; omega⟩ :
                Fin H.m) = ⟨e2.1 / 2, by have := e2.isLt; change e2.1 < 2 * H.m at this; omega⟩ :=
              Fin.ext hdiv'
            rw [hidx] at h1
            exact edgeEnd_ne H _ (h1.trans h2.symm)
          · simp only [m1, m2, ↓reduceIte] at h1 h2
            exfalso
            have hidx : (⟨e1.1 / 2, by have := e1.isLt; change e1.1 < 2 * H.m at this; omega⟩ :
                Fin H.m) = ⟨e2.1 / 2, by have := e2.isLt; change e2.1 < 2 * H.m at this; omega⟩ :=
              Fin.ext hdiv'
            rw [hidx] at h1
            exact edgeEnd_ne H _ (h2.trans h1.symm)
          · omega
        exact Fin.ext (by omega)
      have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite _)
      rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hcard_inc] at hle
      exact hle.trans (hdeg v)
    let eqv (v : Fin H.n) : fiber v ≃ Fin (fiber v).card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe (fiber v))
    let φE : Fin G0.m → Fin (thetaStarGraph H.n).m := fun e ↦
      ⟨3 * (endOf e).1 + (eqv (endOf e) ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1, by
        have hlt := (eqv (endOf e) ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).isLt
        have h3 := hfiber_card (endOf e)
        have hv := (endOf e).isLt
        change 3 * (endOf e).1 + _ < 3 * H.n; omega⟩
    have hφE_inj : Function.Injective φE := by
      intro e1 e2 h
      have hval := congrArg Fin.val h; dsimp only [φE] at hval
      have hr1 := (eqv (endOf e1) ⟨e1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).isLt
      have hr2 := (eqv (endOf e2) ⟨e2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).isLt
      have hc1 := hfiber_card (endOf e1); have hc2 := hfiber_card (endOf e2)
      have hend_eq : endOf e1 = endOf e2 := Fin.ext (by omega)
      have hidx_eq : (eqv (endOf e1) ⟨e1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 =
          (eqv (endOf e2) ⟨e2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 := by omega
      have : ∀ (v1 v2 : Fin H.n) (hv : v1 = v2) (x1 : fiber v1) (x2 : fiber v2),
          (eqv v1 x1).1 = (eqv v2 x2).1 → x1.1 = x2.1 := by
        rintro v _ rfl x1 x2 h12
        exact congrArg Subtype.val ((eqv v).injective (Fin.ext h12))
      exact this _ _ hend_eq _ _ hidx_eq
    refine isMultigraphSubgraph_iff.mpr ⟨⟨id, φE, fun e ↦ ?_⟩, Function.injective_id, hφE_inj⟩
    have hr := (eqv (endOf e) ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).isLt
    have hc := hfiber_card (endOf e)
    have hdiv : (φE e).1 / 3 = (endOf e).1 := by dsimp only [φE]; omega
    dsimp only [thetaStarGraph, G0, starLiftStage]
    rw [congrFun Sym2.map_id _]
    have hnot0 : ¬ e.1 < 0 := by omega
    simp only [hnot0, ↓reduceDIte, Nat.sub_zero, Nat.zero_add]
    by_cases hm : e.1 % 2 = 0
    · simp only [hm, ↓reduceIte]
      have hde : (endOf e).1 =
          (edgeEndA H ⟨e.1 / 2, by have := e.isLt; change e.1 < 2 * H.m at this; omega⟩).1 := by
        dsimp only [endOf]; simp only [hm, ↓reduceIte]
      congr 2; omega
    · simp only [hm, ↓reduceIte]
      have hde : (endOf e).1 =
          (edgeEndB H ⟨e.1 / 2, by have := e.isLt; change e.1 < 2 * H.m at this; omega⟩).1 := by
        dsimp only [endOf]; simp only [hm, ↓reduceIte]
      congr 2; omega
  -- Step 2: Each stage `t → t + 1` is a single `LiftStep`.
  have hlift_step : ∀ (t : ℕ) (ht : t + 1 ≤ H.m),
      LiftStep (starLiftStage H t (by omega)) (starLiftStage H (t + 1) ht) := by
    intro t ht
    let G := starLiftStage H t (by omega)
    let G' := starLiftStage H (t + 1) ht
    let e₁ : Fin G.m := ⟨t, by change t < 2 * H.m - t; omega⟩
    let e₂ : Fin G.m := ⟨t + 1, by change t + 1 < 2 * H.m - t; omega⟩
    let u : Fin G.n := ⟨(edgeEndA H ⟨t, by omega⟩).1 + 1, by
      have := (edgeEndA H ⟨t, by omega⟩).isLt; change _ < H.n + 1; omega⟩
    let v : Fin G.n := ⟨0, Nat.zero_lt_succ H.n⟩
    let w : Fin G.n := ⟨(edgeEndB H ⟨t, by omega⟩).1 + 1, by
      have := (edgeEndB H ⟨t, by omega⟩).isLt; change _ < H.n + 1; omega⟩
    let e_new : Fin G'.m := ⟨t, by change t < 2 * H.m - (t + 1); omega⟩
    let fE : {e : Fin G.m // e ≠ e₁ ∧ e ≠ e₂} ≃ {e : Fin G'.m // e ≠ e_new} :=
      { toFun := fun e ↦
          if hlt : e.1.1 < t then
            ⟨⟨e.1.1, by change e.1.1 < 2 * H.m - (t + 1); omega⟩,
              fun h ↦ by have := congrArg Fin.val h; dsimp only [e_new] at this; omega⟩
          else
            ⟨⟨e.1.1 - 1, by
                have := e.1.isLt; change e.1.1 < 2 * H.m - t at this
                change e.1.1 - 1 < 2 * H.m - (t + 1); omega⟩,
              fun h ↦ by
                have hne1 : e.1.1 ≠ t := fun h0 ↦ e.2.1 (Fin.ext h0)
                have hne2 : e.1.1 ≠ t + 1 := fun h0 ↦ e.2.2 (Fin.ext h0)
                have := congrArg Fin.val h; dsimp only [e_new] at this; omega⟩
        invFun := fun e ↦
          if hlt : e.1.1 < t then
            ⟨⟨e.1.1, by change e.1.1 < 2 * H.m - t; omega⟩,
              ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [e₁] at this; omega,
               fun h ↦ by have := congrArg Fin.val h; dsimp only [e₂] at this; omega⟩⟩
          else
            ⟨⟨e.1.1 + 1, by
                have := e.1.isLt; change e.1.1 < 2 * H.m - (t + 1) at this
                change e.1.1 + 1 < 2 * H.m - t; omega⟩,
              ⟨fun h ↦ by have := congrArg Fin.val h; dsimp only [e₁] at this; omega,
               fun h ↦ by
                 have hne : e.1.1 ≠ t := fun h0 ↦ e.2 (Fin.ext h0)
                 have := congrArg Fin.val h; dsimp only [e₂] at this; omega⟩⟩
        left_inv := fun e ↦ by
          have hne1 : e.1.1 ≠ t := fun h0 ↦ e.2.1 (Fin.ext h0)
          have hne2 : e.1.1 ≠ t + 1 := fun h0 ↦ e.2.2 (Fin.ext h0)
          by_cases hlt : e.1.1 < t
          · simp only [hlt, ↓reduceDIte]
          · simp only [hlt, ↓reduceDIte]
            have hnot : ¬ e.1.1 - 1 < t := by omega
            simp only [hnot, ↓reduceDIte]; exact Subtype.ext (Fin.ext (by dsimp only; omega))
        right_inv := fun e ↦ by
          have hne : e.1.1 ≠ t := fun h0 ↦ e.2 (Fin.ext h0)
          by_cases hlt : e.1.1 < t
          · simp only [hlt, ↓reduceDIte]
          · simp only [hlt, ↓reduceDIte]
            have hnot : ¬ e.1.1 + 1 < t := by omega
            simp only [hnot, ↓reduceDIte]; exact Subtype.ext (Fin.ext (by dsimp only; omega)) }
    refine liftStep_iff.mpr ⟨e₁, e₂, u, v, w, fun h ↦ by
        have := congrArg Fin.val h; dsimp only [e₁, e₂] at this; omega,
      fun h ↦ edgeEnd_ne H ⟨t, by omega⟩ (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [u, w] at this; omega)),
      ?_, ?_, e_new, (Equiv.refl (Fin (H.n + 1)) : Fin G.n ≃ Fin G'.n), fE, ?_, ?_⟩
    · rw [Multigraph.isLink_iff]
      dsimp only [G, starLiftStage, e₁]
      have hnt : ¬ t < t := lt_irrefl t
      simp only [hnt, ↓reduceDIte, Nat.sub_self, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
        Nat.add_zero]
      exact Sym2.eq_swap
    · rw [Multigraph.isLink_iff]
      dsimp only [G, starLiftStage, e₂]
      have hnt : ¬ t + 1 < t := by omega
      have hmod : ¬ (t + 1 - t) % 2 = 0 := by omega
      simp only [hnt, ↓reduceDIte, hmod, ↓reduceIte]
      have hdiv : t + (t + 1 - t) / 2 = t := by omega
      have hfin : (⟨t + (t + 1 - t) / 2, by omega⟩ : Fin H.m) = ⟨t, by omega⟩ := Fin.ext hdiv
      exact congrArg (fun x : Fin H.m ↦
        s((⟨0, Nat.zero_lt_succ H.n⟩ : Fin (H.n + 1)),
          ⟨(edgeEndB H x).1 + 1, Nat.succ_lt_succ (edgeEndB H x).isLt⟩)) hfin
    · rw [Multigraph.isLink_iff]
      dsimp only [G', starLiftStage, e_new]
      simp only [Nat.lt_succ_self, ↓reduceDIte]; rfl
    · intro e
      have hne1 : e.1.1 ≠ t := fun h0 ↦ e.2.1 (Fin.ext h0)
      have hne2 : e.1.1 ≠ t + 1 := fun h0 ↦ e.2.2 (Fin.ext h0)
      by_cases hlt : e.1.1 < t
      · have hfE : (fE e).1.1 = e.1.1 := by
          dsimp only [fE, Equiv.coe_fn_mk]; split_ifs <;> [rfl; omega]
        have hlt1 : (fE e).1.1 < t + 1 := by omega
        change (if h1 : (fE e).1.1 < t + 1 then _ else _) =
          Sym2.map (fun x : Fin (H.n + 1) ↦ x) (if h1 : e.1.1 < t then _ else _)
        simp only [hlt1, hlt, ↓reduceDIte, Sym2.map_mk]
        have hfin : (⟨(fE e).1.1, by omega⟩ : Fin H.m) = ⟨e.1.1, by omega⟩ := Fin.ext hfE
        exact congrArg (fun x : Fin H.m ↦
          s((⟨(edgeEndA H x).1 + 1, Nat.succ_lt_succ (edgeEndA H x).isLt⟩ : Fin (H.n + 1)),
            ⟨(edgeEndB H x).1 + 1, Nat.succ_lt_succ (edgeEndB H x).isLt⟩)) hfin
      · have hfE : (fE e).1.1 = e.1.1 - 1 := by
          dsimp only [fE, Equiv.coe_fn_mk]; split_ifs <;> [omega; rfl]
        have hnot1 : ¬ (fE e).1.1 < t + 1 := by omega
        change (if h1 : (fE e).1.1 < t + 1 then _ else if ((fE e).1.1 - (t + 1)) % 2 = 0 then _
          else _) = Sym2.map (fun x : Fin (H.n + 1) ↦ x)
            (if h1 : e.1.1 < t then _ else if (e.1.1 - t) % 2 = 0 then _ else _)
        simp only [hnot1, hlt, ↓reduceDIte]
        have hmod_eq : ((fE e).1.1 - (t + 1)) % 2 = (e.1.1 - t) % 2 := by omega
        have hidx_eq : t + 1 + ((fE e).1.1 - (t + 1)) / 2 = t + (e.1.1 - t) / 2 := by omega
        have hfin : (⟨t + 1 + ((fE e).1.1 - (t + 1)) / 2,
            by have := (fE e).1.isLt; change (fE e).1.1 < 2 * H.m - (t + 1) at this; omega⟩ :
            Fin H.m) =
            ⟨t + (e.1.1 - t) / 2,
              by have := e.1.isLt; change e.1.1 < 2 * H.m - t at this; omega⟩ := Fin.ext hidx_eq
        by_cases hm : (e.1.1 - t) % 2 = 0
        · have hm' : ((fE e).1.1 - (t + 1)) % 2 = 0 := by omega
          simp only [hm, hm', ↓reduceIte, Sym2.map_mk]
          exact congrArg (fun x : Fin H.m ↦
            s((⟨0, Nat.zero_lt_succ H.n⟩ : Fin (H.n + 1)),
              ⟨(edgeEndA H x).1 + 1, Nat.succ_lt_succ (edgeEndA H x).isLt⟩)) hfin
        · have hm' : ¬ ((fE e).1.1 - (t + 1)) % 2 = 0 := by omega
          simp only [hm, hm', ↓reduceIte, Sym2.map_mk]
          exact congrArg (fun x : Fin H.m ↦
            s((⟨0, Nat.zero_lt_succ H.n⟩ : Fin (H.n + 1)),
              ⟨(edgeEndB H x).1 + 1, Nat.succ_lt_succ (edgeEndB H x).isLt⟩)) hfin
  -- Step 3: Induct from `0` to `H.m`.
  have hstages : ∀ (t : ℕ) (ht : t ≤ H.m),
      IsImmersion (starLiftStage H t ht) (starLiftStage H 0 (Nat.zero_le _)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact IsImmersion.of_subgraph (isMultigraphSubgraph_iff.mpr
        ⟨⟨id, id, fun _ ↦ (congrFun Sym2.map_id _).symm⟩,
          Function.injective_id, Function.injective_id⟩)
    | succ t ih =>
      intro ht
      exact (IsImmersion.of_lift (hlift_step t ht)).trans (ih (by omega))
  -- Step 4: `H` embeds as a subgraph of `starLiftStage H H.m`.
  have hsub_final : IsMultigraphSubgraph H.graph (starLiftStage H H.m le_rfl).graph := by
    let φV : Fin H.n → Fin (starLiftStage H H.m le_rfl).n :=
      fun v ↦ ⟨v.1 + 1, by have := v.isLt; change v.1 + 1 < H.n + 1; omega⟩
    let φE : Fin H.m → Fin (starLiftStage H H.m le_rfl).m :=
      fun e ↦ ⟨e.1, by have := e.isLt; change e.1 < 2 * H.m - H.m; omega⟩
    refine isMultigraphSubgraph_iff.mpr ⟨⟨φV, φE, fun e ↦ ?_⟩,
      fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only [φV] at this; omega),
      fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only [φE] at this; omega)⟩
    have hlt : (φE e).1 < H.m := e.isLt
    change (if h1 : (φE e).1 < H.m then _ else _) = Sym2.map φV (H.graph.ends e)
    simp only [hlt, ↓reduceDIte]
    rw [(edgeEnd_isLink H e).ends_eq, Sym2.map_mk]; rfl
  exact (IsImmersion.of_subgraph hsub_final).trans
    ((hstages H.m le_rfl).trans (IsImmersion.of_subgraph hstage0))

/-- Every wall `W_r` (`r ≥ 2`) immerses in `thetaStarGraph (wallGraph r hr).n`. -/
theorem isImmersion_wallGraph_thetaStarGraph {r : ℕ} (hr : 2 ≤ r) :
    IsImmersion (wallGraph r hr) (thetaStarGraph (wallGraph r hr).n) :=
  isImmersion_of_edeg_le_three (wallGraph r hr) (fun v ↦ (edeg_wallGraph_bounds hr v).2)

/-- Every wall `W_r` (`r ≥ 2`) has at least `r + 1` vertices (since `r ≤ tw(W_r) ≤ n - 1`). -/
private lemma wallGraph_n_ge {r : ℕ} (hr : 2 ≤ r) : r + 1 ≤ (wallGraph r hr).n := by
  have htw := le_treewidth_wallGraph hr
  by_contra hlt
  push Not at hlt
  let G := wallGraph r hr
  have htw' : r ≤ G.graph.toSimpleGraph.treewidth := htw
  have hlt' : G.n < r + 1 := hlt
  have hpos : 0 < G.n := by
    by_contra h0; push Not at h0
    have hG0 : G.n = 0 := by omega
    have htw0 : G.graph.toSimpleGraph.treewidth = 0 := by
      have hle : G.graph.toSimpleGraph.treewidth ≤ 0 := by
        let T : SimpleGraph (Fin 1) := ⊥
        let X : Fin 1 → Set (Fin G.n) := fun _ ↦ ∅
        have hT : T.IsTree := by
          refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨0, fun u ↦ ?_⟩, fun u c hc ↦ ?_⟩
          · fin_cases u; exact Reachable.refl _
          · rcases c with _ | ⟨hab, _⟩
            · exact hc.ne_nil rfl
            · exact hab.elim
        have hTD : G.graph.toSimpleGraph.IsTreeDecomposition T X := by
          rw [SimpleGraph.isTreeDecomposition_iff]
          refine ⟨hT, ?_, ?_, ?_⟩
          · ext x; exact (Nat.not_lt_zero x.1 (hG0 ▸ x.isLt)).elim
          · intro u; exact (Nat.not_lt_zero u.1 (hG0 ▸ u.isLt)).elim
          · intro v; exact (Nat.not_lt_zero v.1 (hG0 ▸ v.isLt)).elim
        exact SimpleGraph.treewidth_le_iff.mpr (SimpleGraph.hasTreewidthLe_iff.mpr
          ⟨1, T, X, SimpleGraph.isTreeDecompositionOfWidthLe_iff.mpr
            ⟨hTD, fun _ ↦ ⟨Set.toFinite _, by simp [X]⟩⟩⟩)
      omega
    omega
  -- Single bag `Set.univ` has cardinality `G.n`, so `tw(G) ≤ G.n - 1`.
  let T : SimpleGraph (Fin 1) := ⊥
  let X : Fin 1 → Set (Fin G.n) := fun _ ↦ Set.univ
  have hT : T.IsTree := by
    refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨0, fun u ↦ ?_⟩, fun u c hc ↦ ?_⟩
    · fin_cases u; exact Reachable.refl _
    · rcases c with _ | ⟨hab, _⟩
      · exact hc.ne_nil rfl
      · exact hab.elim
  have hTD : G.graph.toSimpleGraph.IsTreeDecomposition T X := by
    rw [SimpleGraph.isTreeDecomposition_iff]
    refine ⟨hT, by ext x; simp [X], fun _ _ _ ↦ ⟨0, trivial, trivial⟩, fun v a b ↦ ?_⟩
    have hab : a = b := Subtype.ext ((Fin.eq_zero a.1).trans (Fin.eq_zero b.1).symm)
    rw [hab]
  have htw_le : G.graph.toSimpleGraph.treewidth ≤ G.n - 1 :=
    SimpleGraph.treewidth_le_iff.mpr (SimpleGraph.hasTreewidthLe_iff.mpr
      ⟨1, T, X, SimpleGraph.isTreeDecompositionOfWidthLe_iff.mpr
        ⟨hTD, fun _ ↦ ⟨Set.toFinite _, by
          change (Set.univ : Set (Fin G.n)).ncard ≤ G.n - 1 + 1
          rw [Set.ncard_univ, Nat.card_fin]; omega⟩⟩⟩)
  omega

/-- The wall-immersion index set is always bounded above (`≤ G.n`). -/
theorem bddAbove_wallImmersion (G : FinMultigraph) :
    BddAbove {i : ℕ | IsImmersion (wallGraph (2 + i) (by omega)) G} := by
  refine ⟨G.n, fun i hi ↦ ?_⟩
  have h1 := wallGraph_n_ge (r := 2 + i) (by omega)
  have h2 := hi.n_le
  omega

/-- Every `θ_k` has `wallImmersionParam (thetaGraph k) = 0` (since `(thetaGraph k).n = 2 < 3`). -/
theorem wallImmersionParam_thetaGraph_eq_zero (k : ℕ) :
    wallImmersionParam (thetaGraph k) = 0 := by
  rw [wallImmersionParam_eq]
  have hempty : {i : ℕ | IsImmersion (wallGraph (2 + i) (by omega)) (thetaGraph k)} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro him
    have h1 := wallGraph_n_ge (r := 2 + i) (by omega)
    have h2 := him.n_le
    change (wallGraph (2 + i) (by omega)).n ≤ 2 at h2
    omega
  rw [hempty, csSup_empty]; rfl

/-- **Incomparability with tree-cut width** (`arXiv:2112.07524`, Section 5): the wall-immersion
parameter `wallImmersionParam` (parametrically equivalent to tree-cut width by Wollan 2015) and
edge-treewidth `etwParam` are parametrically incomparable. -/
theorem paramIncomparable_wallImmersion_etw :
    ParamIncomparable wallImmersionParam etwParam := by
  rw [paramIncomparable_iff]
  constructor
  · -- `¬ ParamLe wallImmersionParam etwParam`: witnessed by `thetaStarGraph`.
    intro hle_p
    rcases paramLe_iff.mp hle_p with ⟨f, hf⟩
    let M := max (max (f 0) (f 1)) (max (f 2) (f 3))
    let i := M + 1
    let G := thetaStarGraph (wallGraph (2 + i) (by omega)).n
    have him : IsImmersion (wallGraph (2 + i) (by omega)) G :=
      isImmersion_wallGraph_thetaStarGraph (r := 2 + i) (by omega)
    have hge : i ≤ wallImmersionParam G := by
      rw [wallImmersionParam_eq]
      exact le_csSup (bddAbove_wallImmersion G) him
    have hle : wallImmersionParam G ≤ f (etwParam G) := hf G
    have hetw : etwParam G ≤ 3 := by rw [etwParam_eq]; exact etw_thetaStarGraph_le_three _
    have hf_le : f (etwParam G) ≤ M := by
      have h0 : etwParam G = 0 ∨ etwParam G = 1 ∨ etwParam G = 2 ∨ etwParam G = 3 := by omega
      rcases h0 with h | h | h | h <;> rw [h] <;> omega
    omega
  · -- `¬ ParamLe etwParam wallImmersionParam`: witnessed by `thetaGraph`.
    intro hle_p
    rcases paramLe_iff.mp hle_p with ⟨f, hf⟩
    let k := (f 0 + 1) ^ 2 + 1
    have hle : etw (thetaGraph k).graph ≤ f (wallImmersionParam (thetaGraph k)) := by
      rw [← etwParam_eq]; exact hf (thetaGraph k)
    rw [wallImmersionParam_thetaGraph_eq_zero] at hle
    have hbic := biconnected_thetaGraph (k := k) (by omega)
    have hsq := biconnected_edeg_le_etw_sq (thetaGraph k).loopless hbic.1 hbic.2
      (⟨0, Nat.zero_lt_two⟩ : Fin (thetaGraph k).n)
    rw [edeg_thetaGraph] at hsq
    have hsq_le : etw (thetaGraph k).graph ^ 2 ≤ f 0 ^ 2 := Nat.pow_le_pow_left hle 2
    have : (f 0 + 1) ^ 2 < k := by dsimp only [k]; omega
    have : f 0 ^ 2 < (f 0 + 1) ^ 2 := by
      rw [pow_two, pow_two]
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _) (Nat.succ_pos _)
    omega

end TreeCutIncomparability

/-! ### 2. Lifting High-Degree-Avoiding Simple Paths Under `WeakTopMinor` -/

section PathLifting

/-- Along a single `contractEdge e₀` (`e₀` linking `x` and `y`), if `v0 ∉ {x, y}`, any simple path
in `(G.graph.contractEdge e₀).toSimpleGraph` avoiding `q v0` lifts to a simple path in
`G.graph.toSimpleGraph` avoiding `v0` of at least the same length. -/
private lemma lift_path_avoiding_contractEdge {G : FinMultigraph} {e₀ : Fin G.m} {x y v0 : Fin G.n}
    (hlink : G.graph.IsLink e₀ x y) (hv0x : v0 ≠ x) (hv0y : v0 ≠ y)
    {a b : Quotient (G.graph.contractSetoid e₀)}
    (p : (G.graph.contractEdge e₀).toSimpleGraph.Walk a b) (hp : p.IsPath)
    (hno : Quotient.mk _ v0 ∉ p.support) :
    ∃ (a' b' : Fin G.n) (p' : G.graph.toSimpleGraph.Walk a' b'),
      p'.IsPath ∧ v0 ∉ p'.support ∧ p.length ≤ p'.length := by
  classical
  let q : Fin G.n → Quotient (G.graph.contractSetoid e₀) := Quotient.mk _
  have hqx_eq : q x = q y :=
    (Multigraph.contractQuotient_mk_eq_iff G.graph e₀).mpr (Or.inr hlink.ends_eq)
  have hxy : G.graph.toSimpleGraph.Adj x y :=
    (Multigraph.toSimpleGraph_adj _).mpr
      ((G.graph.adj_iff).mpr ⟨G.loopless.ne_of_isLink hlink, e₀, hlink.ends_eq⟩)
  have hq_nonxy : ∀ u : Fin G.n, q u ≠ q x → u ≠ x ∧ u ≠ y := fun u hu ↦
    ⟨fun h ↦ hu (congrArg q h), fun h ↦ hu ((congrArg q h).trans hqx_eq.symm)⟩
  have hq_inj_nonxy : ∀ u₁ u₂ : Fin G.n, q u₁ ≠ q x → q u₁ = q u₂ → u₁ = u₂ := by
    intro u₁ u₂ hne heq
    rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at heq
    rcases heq with rfl | hpair
    · rfl
    · exfalso
      rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hne (congrArg q h1.symm)
      · exact hne ((congrArg q h2.symm).trans hqx_eq.symm)
  -- Lift an edge `(c, d)` of `contractEdge e₀` where neither endpoint is `q x`.
  have hlift_edge_free : ∀ {u₁ u₂ : Fin G.n}, q u₁ ≠ q x → q u₂ ≠ q x →
      (G.graph.contractEdge e₀).toSimpleGraph.Adj (q u₁) (q u₂) →
      G.graph.toSimpleGraph.Adj u₁ u₂ := by
    intro u₁ u₂ h1 h2 hadj
    rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at hadj
    rcases hadj with ⟨hne, ⟨e, _⟩, he⟩
    rcases G.graph.exists_isLink e with ⟨a₁, b₁, hab⟩
    rw [Multigraph.contractEdge_ends, hab.ends_eq] at he
    change s(q a₁, q b₁) = s(q u₁, q u₂) at he
    rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha' : a₁ = u₁ := (hq_inj_nonxy u₁ a₁ h1 ha.symm).symm
      have hb' : b₁ = u₂ := (hq_inj_nonxy u₂ b₁ h2 hb.symm).symm
      subst ha'; subst hb'
      exact (Multigraph.toSimpleGraph_adj _).mpr
        ((G.graph.adj_iff).mpr ⟨G.loopless.ne_of_isLink hab, e, hab.ends_eq⟩)
    · have ha' : a₁ = u₂ := (hq_inj_nonxy u₂ a₁ h2 ha.symm).symm
      have hb' : b₁ = u₁ := (hq_inj_nonxy u₁ b₁ h1 hb.symm).symm
      subst ha'; subst hb'
      exact (Multigraph.toSimpleGraph_adj _).mpr
        ((G.graph.adj_iff).mpr ⟨(G.loopless.ne_of_isLink hab).symm, e, hab.symm.ends_eq⟩)
  -- Lift an edge `(q x, q u)` where `q u ≠ q x`: gives `z ∈ {x, y}` adjacent to `u`.
  have hlift_edge_qx : ∀ {u : Fin G.n}, q u ≠ q x →
      (G.graph.contractEdge e₀).toSimpleGraph.Adj (q x) (q u) →
      ∃ z : Fin G.n, (z = x ∨ z = y) ∧ G.graph.toSimpleGraph.Adj z u := by
    intro u hu hadj
    rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at hadj
    rcases hadj with ⟨_, ⟨e, _⟩, he⟩
    rcases G.graph.exists_isLink e with ⟨a₁, b₁, hab⟩
    rw [Multigraph.contractEdge_ends, hab.ends_eq] at he
    change s(q a₁, q b₁) = s(q x, q u) at he
    have hmem_xy : ∀ z : Fin G.n, q z = q x → z = x ∨ z = y := by
      intro z hz
      rw [Multigraph.contractQuotient_mk_eq_iff, hlink.ends_eq] at hz
      rcases hz with rfl | hpair
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
    rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hb' : b₁ = u := (hq_inj_nonxy u b₁ hu hb.symm).symm
      subst hb'
      exact ⟨a₁, hmem_xy a₁ ha, (Multigraph.toSimpleGraph_adj _).mpr
        ((G.graph.adj_iff).mpr ⟨G.loopless.ne_of_isLink hab, e, hab.ends_eq⟩)⟩
    · have ha' : a₁ = u := (hq_inj_nonxy u a₁ hu ha.symm).symm
      subst ha'
      exact ⟨b₁, hmem_xy b₁ hb, (Multigraph.toSimpleGraph_adj _).mpr
        ((G.graph.adj_iff).mpr ⟨(G.loopless.ne_of_isLink hab).symm, e, hab.symm.ends_eq⟩)⟩
  -- Lift any simple path avoiding `q x` directly (same length, preimages map via `q`).
  have hlift_free : ∀ {c d : Quotient (G.graph.contractSetoid e₀)}
      (r : (G.graph.contractEdge e₀).toSimpleGraph.Walk c d),
      r.IsPath → q x ∉ r.support → q v0 ∉ r.support →
      ∃ (c' d' : Fin G.n) (r' : G.graph.toSimpleGraph.Walk c' d'),
        q c' = c ∧ q d' = d ∧ r'.IsPath ∧ r'.length = r.length ∧
        r'.support.map q = r.support ∧
        (∀ u ∈ r'.support, u ≠ x ∧ u ≠ y ∧ u ≠ v0) := by
    intro c d r
    induction r with
    | @nil c =>
      intro _ hnox hnov
      obtain ⟨c', rfl⟩ := Quotient.exists_rep c
      have hcx : q c' ≠ q x := fun h ↦ hnox (by rw [← h]; exact Walk.start_mem_support _)
      have hcv : c' ≠ v0 := fun h ↦ hnov (by rw [← h]; exact Walk.start_mem_support _)
      have hxy' := hq_nonxy c' hcx
      exact ⟨c', c', Walk.nil, rfl, rfl, Walk.IsPath.nil, rfl, rfl,
        fun u hu ↦ by
          rw [Walk.support_nil, List.mem_singleton] at hu; subst hu
          exact ⟨hxy'.1, hxy'.2, hcv⟩⟩
    | @cons c₁ c₂ c₃ hadj rest ih =>
      intro hr hnox hnov
      have hc1x : c₁ ≠ q x := fun h ↦ hnox (by simp [h])
      have hc1v : c₁ ≠ q v0 := fun h ↦ hnov (by simp [h])
      obtain ⟨u₁, rfl⟩ := Quotient.exists_rep c₁
      obtain ⟨c₂', d', r', hq2, hqd, hr', hlen', hmap', havoid'⟩ :=
        ih hr.of_cons (fun h ↦ hnox (List.mem_cons_of_mem _ h))
          (fun h ↦ hnov (List.mem_cons_of_mem _ h))
      subst hq2
      have hc2x : q c₂' ≠ q x := fun h ↦
        hnox (List.mem_cons_of_mem _ (h ▸ rest.start_mem_support))
      have hadj' : G.graph.toSimpleGraph.Adj u₁ c₂' := hlift_edge_free hc1x hc2x hadj
      have hu1_not : u₁ ∉ r'.support := by
        intro hmem
        have hqmem : q u₁ ∈ rest.support := by
          rw [← hmap']; exact List.mem_map.mpr ⟨u₁, hmem, rfl⟩
        exact (List.nodup_cons.mp hr.support_nodup).1 hqmem
      refine ⟨u₁, d', Walk.cons hadj' r', rfl, hqd, Walk.IsPath.cons hr' hu1_not,
        by rw [Walk.length_cons, Walk.length_cons, hlen'],
        by rw [Walk.support_cons, List.map_cons, hmap', Walk.support_cons],
        fun u hu ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hu
      rcases hu with hu | hu'
      · rw [hu]
        exact ⟨(hq_nonxy u₁ hc1x).1, (hq_nonxy u₁ hc1x).2, fun h ↦ hc1v (congrArg q h)⟩
      · exact havoid' u hu'
  -- Now split on whether `q x ∈ p.support`.
  by_cases hqx : q x ∈ p.support
  · let p1 := p.takeUntil (q x) hqx
    let p2 := p.dropUntil (q x) hqx
    have hp1 : p1.IsPath := hp.takeUntil hqx
    have hp2 : p2.IsPath := hp.dropUntil hqx
    have hno1 : q v0 ∉ p1.support := fun h ↦ hno (Walk.support_takeUntil_subset_support p hqx h)
    have hno2 : q v0 ∉ p2.support := fun h ↦ hno (Walk.support_dropUntil_subset_support p hqx h)
    have hlen_sum : p1.length + p2.length = p.length := by
      rw [← Walk.length_append, Walk.take_spec p hqx]
    -- Helper: lift a path starting at `q x` (`r : Walk (q x) d`, `1 ≤ r.length`).
    have hlift_from_qx : ∀ {d : Quotient (G.graph.contractSetoid e₀)}
        (r : (G.graph.contractEdge e₀).toSimpleGraph.Walk (q x) d),
        r.IsPath → 1 ≤ r.length → q v0 ∉ r.support →
        ∃ (z w d' : Fin G.n) (hz : z = x ∨ z = y) (hadj : G.graph.toSimpleGraph.Adj z w)
          (r' : G.graph.toSimpleGraph.Walk w d'),
          r'.IsPath ∧ r'.length + 1 = r.length ∧
          r'.support.map q = r.support.tail ∧
          (∀ u ∈ r'.support, u ≠ x ∧ u ≠ y ∧ u ≠ v0) := by
      intro d r hr hlen hnov
      obtain ⟨c, hadj, rest, hreq⟩ := walk_cons_decomp' r hlen
      have hrest_path : rest.IsPath := (hreq ▸ hr).of_cons
      have hqx_not : q x ∉ rest.support := (List.nodup_cons.mp (hreq ▸ hr).support_nodup).1
      have hqv_not : q v0 ∉ rest.support := fun h ↦
        hnov (by rw [hreq]; exact List.mem_cons_of_mem _ h)
      obtain ⟨w, d', r', hqw, _, hr', hlen', hmap', havoid'⟩ :=
        hlift_free rest hrest_path hqx_not hqv_not
      have hqw_ne : q w ≠ q x := fun h ↦
        hqx_not (by rw [← h, hqw]; exact rest.start_mem_support)
      have hadj_qw : (G.graph.contractEdge e₀).toSimpleGraph.Adj (q x) (q w) := by rwa [hqw]
      obtain ⟨z, hz, hadj'⟩ := hlift_edge_qx hqw_ne hadj_qw
      refine ⟨z, w, d', hz, hadj', r', hr', ?_, ?_, havoid'⟩
      · rw [hreq, Walk.length_cons, hlen']
      · rw [hreq, Walk.support_cons, List.tail_cons, hmap']
    by_cases h1 : p1.length = 0
    · by_cases h2 : p2.length = 0
      · exact ⟨x, x, Walk.nil, Walk.IsPath.nil, by simp [hv0x], by omega⟩
      · obtain ⟨z, w, d', hz, hadj, r', hr', hlen', _, havoid'⟩ :=
          hlift_from_qx p2 hp2 (by omega) hno2
        have hz_not : z ∉ r'.support := fun h ↦
          hz.elim (fun hx ↦ (havoid' z h).1 hx) (fun hy ↦ (havoid' z h).2.1 hy)
        have hzv : z ≠ v0 := hz.elim (fun hx ↦ hx ▸ hv0x.symm) (fun hy ↦ hy ▸ hv0y.symm)
        refine ⟨z, d', Walk.cons hadj r', Walk.IsPath.cons hr' hz_not, ?_, ?_⟩
        · rw [Walk.support_cons, List.mem_cons]; push Not
          exact ⟨hzv.symm, fun h ↦ (havoid' v0 h).2.2 rfl⟩
        · rw [Walk.length_cons]; omega
    · by_cases h2 : p2.length = 0
      · have hno1r : q v0 ∉ p1.reverse.support := by
          rwa [Walk.support_reverse, List.mem_reverse]
        obtain ⟨z, w, d', hz, hadj, r', hr', hlen', _, havoid'⟩ :=
          hlift_from_qx p1.reverse hp1.reverse (by rw [Walk.length_reverse]; omega) hno1r
        have hz_not : z ∉ r'.support := fun h ↦
          hz.elim (fun hx ↦ (havoid' z h).1 hx) (fun hy ↦ (havoid' z h).2.1 hy)
        have hzv : z ≠ v0 := hz.elim (fun hx ↦ hx ▸ hv0x.symm) (fun hy ↦ hy ▸ hv0y.symm)
        refine ⟨z, d', Walk.cons hadj r', Walk.IsPath.cons hr' hz_not, ?_, ?_⟩
        · rw [Walk.support_cons, List.mem_cons]; push Not
          exact ⟨hzv.symm, fun h ↦ (havoid' v0 h).2.2 rfl⟩
        · rw [Walk.length_cons]; rw [Walk.length_reverse] at hlen'; omega
      · -- Both `1 ≤ p1.length` and `1 ≤ p2.length`: join the two lifts at `z1, z2 ∈ {x, y}`!
        have hno1r : q v0 ∉ p1.reverse.support := by
          rwa [Walk.support_reverse, List.mem_reverse]
        obtain ⟨z1, w1, a', hz1, hadj1, r1, hr1, hlen1, hmap1, hav1⟩ :=
          hlift_from_qx p1.reverse hp1.reverse (by rw [Walk.length_reverse]; omega) hno1r
        obtain ⟨z2, w2, b', hz2, hadj2, r2, hr2, hlen2, hmap2, hav2⟩ :=
          hlift_from_qx p2 hp2 (by omega) hno2
        have hdisj : ∀ u ∈ r1.support, u ∉ r2.support := by
          intro u hu1 hu2
          have hq1 : q u ∈ p1.support := by
            have : q u ∈ p1.reverse.support.tail := by
              rw [← hmap1]; exact List.mem_map.mpr ⟨u, hu1, rfl⟩
            have hmem := List.mem_of_mem_tail this
            rwa [Walk.support_reverse, List.mem_reverse] at hmem
          have hq2 : q u ∈ p2.support.tail := by
            rw [← hmap2]; exact List.mem_map.mpr ⟨u, hu2, rfl⟩
          have hnod := hp.support_nodup
          rw [← Walk.take_spec p hqx, Walk.support_append] at hnod
          exact (List.nodup_append.mp hnod).2.2 (q u) hq1 (q u) hq2 rfl
        have hz1_not1 : z1 ∉ r1.support := fun h ↦
          hz1.elim (fun hx ↦ (hav1 z1 h).1 hx) (fun hy ↦ (hav1 z1 h).2.1 hy)
        have hz1_not2 : z1 ∉ r2.support := fun h ↦
          hz1.elim (fun hx ↦ (hav2 z1 h).1 hx) (fun hy ↦ (hav2 z1 h).2.1 hy)
        have hz2_not1 : z2 ∉ r1.support := fun h ↦
          hz2.elim (fun hx ↦ (hav1 z2 h).1 hx) (fun hy ↦ (hav1 z2 h).2.1 hy)
        have hz2_not2 : z2 ∉ r2.support := fun h ↦
          hz2.elim (fun hx ↦ (hav2 z2 h).1 hx) (fun hy ↦ (hav2 z2 h).2.1 hy)
        have hz1v : z1 ≠ v0 := hz1.elim (fun hx ↦ hx ▸ hv0x.symm) (fun hy ↦ hy ▸ hv0y.symm)
        have hz2v : z2 ≠ v0 := hz2.elim (fun hx ↦ hx ▸ hv0x.symm) (fun hy ↦ hy ▸ hv0y.symm)
        by_cases hzeq : z1 = z2
        · subst hzeq
          let leftP : G.graph.toSimpleGraph.Walk a' z1 := (Walk.cons hadj1 r1).reverse
          let rightP : G.graph.toSimpleGraph.Walk z1 b' := Walk.cons hadj2 r2
          refine ⟨a', b', leftP.append rightP, ?_, ?_, ?_⟩
          · rw [Walk.isPath_def, Walk.support_append]
            have hl_path : leftP.IsPath := (Walk.IsPath.cons hr1 hz1_not1).reverse
            have hr_tail : rightP.support.tail = r2.support := rfl
            rw [hr_tail]
            refine List.nodup_append.mpr ⟨hl_path.support_nodup, hr2.support_nodup,
              fun u hu1 u2 hu2 heq ↦ ?_⟩
            subst heq
            dsimp only [leftP] at hu1
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hu1
            rcases hu1 with rfl | hu1'
            · exact hz1_not2 hu2
            · exact hdisj u hu1' hu2
          · intro hv
            rcases (Walk.mem_support_append_iff _ _).mp hv with hL | hR
            · dsimp only [leftP] at hL
              rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hL
              rcases hL with h | h
              · exact hz1v h.symm
              · exact (hav1 v0 h).2.2 rfl
            · dsimp only [rightP] at hR
              rw [Walk.support_cons, List.mem_cons] at hR
              rcases hR with h | h
              · exact hz1v h.symm
              · exact (hav2 v0 h).2.2 rfl
          · rw [Walk.length_append]; dsimp only [leftP, rightP]
            rw [Walk.length_reverse, Walk.length_cons, Walk.length_cons]
            rw [Walk.length_reverse] at hlen1; omega
        · have hadj12 : G.graph.toSimpleGraph.Adj z1 z2 := by
            rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
            · exact (hzeq rfl).elim
            · exact hxy
            · exact hxy.symm
            · exact (hzeq rfl).elim
          let leftP : G.graph.toSimpleGraph.Walk a' z1 := (Walk.cons hadj1 r1).reverse
          let rightP : G.graph.toSimpleGraph.Walk z1 b' := Walk.cons hadj12 (Walk.cons hadj2 r2)
          refine ⟨a', b', leftP.append rightP, ?_, ?_, ?_⟩
          · rw [Walk.isPath_def, Walk.support_append]
            have hl_path : leftP.IsPath := (Walk.IsPath.cons hr1 hz1_not1).reverse
            have hr_tail : rightP.support.tail = z2 :: r2.support := rfl
            rw [hr_tail]
            refine List.nodup_append.mpr
              ⟨hl_path.support_nodup, List.nodup_cons.mpr ⟨hz2_not2, hr2.support_nodup⟩,
               fun u hu1 u2 hu2 heq ↦ ?_⟩
            subst heq
            dsimp only [leftP] at hu1
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hu1
            rw [List.mem_cons] at hu2
            rcases hu1 with rfl | hu1'
            · rcases hu2 with h | h
              · exact hzeq h
              · exact hz1_not2 h
            · rcases hu2 with rfl | hu2'
              · exact hz2_not1 hu1'
              · exact hdisj u hu1' hu2'
          · intro hv
            rcases (Walk.mem_support_append_iff _ _).mp hv with hL | hR
            · dsimp only [leftP] at hL
              rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at hL
              rcases hL with h | h
              · exact hz1v h.symm
              · exact (hav1 v0 h).2.2 rfl
            · dsimp only [rightP] at hR
              rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons] at hR
              rcases hR with h | h | h
              · exact hz1v h.symm
              · exact hz2v h.symm
              · exact (hav2 v0 h).2.2 rfl
          · rw [Walk.length_append]; dsimp only [leftP, rightP]
            rw [Walk.length_reverse, Walk.length_cons, Walk.length_cons, Walk.length_cons]
            rw [Walk.length_reverse] at hlen1; omega
  · obtain ⟨a', b', p', _, _, hp', hlen', _, hav'⟩ := hlift_free p hp hqx hno
    exact ⟨a', b', p', hp', fun h ↦ (hav' v0 h).2.2 rfl, hlen'.ge⟩

/-- Multigraph isomorphisms preserve `vdeg` along `toSimpleGraphIso`. -/
private lemma vdeg_of_iso {V₁ E₁ V₂ E₂ : Type*}
    {G : Multigraph V₁ E₁} {H : Multigraph V₂ E₂} (iso : Multigraph.Iso G H) (v : V₁) :
    vdeg H (iso.toSimpleGraphIso v) = vdeg G v := by
  rw [vdeg_eq, vdeg_eq]
  have himg : H.toSimpleGraph.neighborSet (iso.toSimpleGraphIso v) =
      iso.toSimpleGraphIso '' G.toSimpleGraph.neighborSet v := by
    ext x; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    exact ⟨fun h ↦ ⟨iso.toSimpleGraphIso.symm x,
        (iso.toSimpleGraphIso.map_rel_iff).mp (by rwa [iso.toSimpleGraphIso.apply_symm_apply]),
        iso.toSimpleGraphIso.apply_symm_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; exact iso.toSimpleGraphIso.map_rel_iff.mpr hy⟩
  rw [himg, Set.ncard_image_of_injective _ iso.toSimpleGraphIso.injective]

/-- If `WeakTopMinor H G`, `3 ≤ d ≤ vdeg H.graph v0`, and `H - v0` contains a simple path of length
`L`, then `G` contains a vertex `x0` with `d ≤ vdeg G.graph x0` and a simple path avoiding `x0`
of length at least `L`. -/
theorem WeakTopMinor.exists_path_avoiding_of_vdeg_ge {H G : FinMultigraph} {d L : ℕ} (hd : 3 ≤ d)
    (hwtp : WeakTopMinor H G) (v0 : Fin H.n) (hv0 : d ≤ vdeg H.graph v0)
    {a b : Fin H.n} (p : H.graph.toSimpleGraph.Walk a b) (hp : p.IsPath)
    (hno : v0 ∉ p.support) (hL : L ≤ p.length) :
    ∃ (x0 a' b' : Fin G.n) (q : G.graph.toSimpleGraph.Walk a' b'),
      d ≤ vdeg G.graph x0 ∧ q.IsPath ∧ x0 ∉ q.support ∧ L ≤ q.length := by
  classical
  -- Step 1: Lift across `WeakContractStar S H`.
  have hstar : ∀ {S H : FinMultigraph}, WeakContractStar S H →
      ∀ (v0 : Fin H.n), d ≤ vdeg H.graph v0 →
      ∀ {a b : Fin H.n} (p : H.graph.toSimpleGraph.Walk a b),
        p.IsPath → v0 ∉ p.support → L ≤ p.length →
        ∃ (v0' a' b' : Fin S.n) (p' : S.graph.toSimpleGraph.Walk a' b'),
          d ≤ vdeg S.graph v0' ∧ p'.IsPath ∧ v0' ∉ p'.support ∧ L ≤ p'.length := by
    intro S H hs
    induction hs with
    | @of_iso S H iso =>
      intro v0 hv0 a b p hp hno hL
      let g : H.graph.toSimpleGraph ≃g S.graph.toSimpleGraph := iso.symm.toSimpleGraphIso
      refine ⟨g v0, g a, g b, p.map g.toHom, ?_, hp.map g.injective, ?_,
        by rw [Walk.length_map]; exact hL⟩
      · rwa [vdeg_of_iso iso.symm v0]
      · intro hmem
        rw [Walk.support_map, List.mem_map] at hmem
        rcases hmem with ⟨u, hu, heq⟩
        have hveq : u = v0 := g.injective heq
        exact hno (hveq ▸ hu)
    | @step G M H hstep _ ih =>
      intro v0 hv0 a b p hp hno hL
      obtain ⟨v1, a1, b1, p1, hv1, hp1, hno1, hL1⟩ := ih v0 hv0 p hp hno hL
      rcases weakContractStep_iff.mp hstep with ⟨e₀, x, y, hlink, hvx, hex, hvy, hey, ⟨iso⟩⟩
      let q : Fin G.n → Quotient (G.graph.contractSetoid e₀) := Quotient.mk _
      let g : M.graph.toSimpleGraph ≃g (G.graph.contractEdge e₀).toSimpleGraph :=
        iso.symm.toSimpleGraphIso
      let c0 := g v1
      have hc0_deg : d ≤ vdeg (G.graph.contractEdge e₀) c0 := by
        rwa [vdeg_of_iso iso.symm v1]
      have hdegs := contractEdge_deg22_degrees hlink hvx hex hvy hey
      obtain ⟨u0, hu0_eq⟩ := Quotient.exists_rep c0
      have hu0x : u0 ≠ x := fun h ↦ by
        have h2 : vdeg (G.graph.contractEdge e₀) (q x) ≤ 2 := hdegs.2.1
        have hcq : c0 = q x := hu0_eq.symm.trans (congrArg q h)
        rw [hcq] at hc0_deg; omega
      have hu0y : u0 ≠ y := fun h ↦ by
        have h2 : vdeg (G.graph.contractEdge e₀) (q x) ≤ 2 := hdegs.2.1
        have hqx : q x = q y :=
          (Multigraph.contractQuotient_mk_eq_iff G.graph e₀).mpr (Or.inr hlink.ends_eq)
        have hcq : c0 = q x := hu0_eq.symm.trans ((congrArg q h).trans hqx.symm)
        rw [hcq] at hc0_deg; omega
      have hu0_deg : d ≤ vdeg G.graph u0 :=
        hc0_deg.trans (hu0_eq ▸ hdegs.2.2.2 u0 hu0x hu0y)
      have hno_c0 : q u0 ∉ (p1.map g.toHom).support := by
        intro hmem
        rw [Walk.support_map, List.mem_map] at hmem
        rcases hmem with ⟨w, hw, heq⟩
        have hveq : w = v1 := g.injective (heq.trans hu0_eq)
        exact hno1 (hveq ▸ hw)
      obtain ⟨a', b', p', hp', hno', hlen'⟩ :=
        lift_path_avoiding_contractEdge hlink hu0x hu0y
          (p1.map g.toHom) (hp1.map g.injective) hno_c0
      rw [Walk.length_map] at hlen'
      exact ⟨u0, a', b', p', hu0_deg, hp', hno', hL1.trans hlen'⟩
  -- Step 2: Push forward across `IsMultigraphSubgraph S.graph G.graph`.
  rcases weakTopMinor_iff.mp hwtp with ⟨S, hsub, hs⟩
  obtain ⟨v0', a', b', p', hv0', hp', hno', hL'⟩ := hstar hs v0 hv0 p hp hno hL
  rcases isMultigraphSubgraph_iff.mp hsub with ⟨f, hfV, _⟩
  let gHom : S.graph.toSimpleGraph →g G.graph.toSimpleGraph :=
    { toFun := f.toVertex
      map_rel' := fun {u v} hadj ↦ by
        rw [Multigraph.toSimpleGraph_adj, Multigraph.adj_iff] at hadj ⊢
        rcases hadj with ⟨hne, e, he⟩
        refine ⟨fun h ↦ hne (hfV h), f.toEdge e, ?_⟩
        rw [f.map_ends, he, Sym2.map_mk] }
  have hvdeg_le : vdeg S.graph v0' ≤ vdeg G.graph (f.toVertex v0') := by
    rw [vdeg_eq, vdeg_eq]
    have hmaps : Set.MapsTo f.toVertex (S.graph.toSimpleGraph.neighborSet v0')
        (G.graph.toSimpleGraph.neighborSet (f.toVertex v0')) := fun u hu ↦
      (SimpleGraph.mem_neighborSet _ _ _).mpr
        (gHom.map_rel ((SimpleGraph.mem_neighborSet _ _ _).mp hu))
    exact Set.ncard_le_ncard_of_injOn f.toVertex hmaps (hfV.injOn) (Set.toFinite _)
  refine ⟨f.toVertex v0', f.toVertex a', f.toVertex b', p'.map gHom,
    hv0'.trans hvdeg_le, hp'.map hfV, ?_, by rw [Walk.length_map]; exact hL'⟩
  intro hmem
  rw [Walk.support_map, List.mem_map] at hmem
  rcases hmem with ⟨u, hu, heq⟩
  exact hno' (hfV heq ▸ hu)

/-- Vertex counts are monotone under `WeakTopMinor`. -/
theorem WeakTopMinor.n_le {H G : FinMultigraph} (h : WeakTopMinor H G) : H.n ≤ G.n := by
  have hstar : ∀ {S H : FinMultigraph}, WeakContractStar S H → H.n ≤ S.n := by
    intro S H hs
    induction hs with
    | of_iso iso =>
      have := Nat.card_congr iso.vertexEquiv
      simp only [Nat.card_fin] at this; exact this.symm.le
    | @step G M H hstep _ ih =>
      rcases weakContractStep_iff.mp hstep with ⟨e₀, _, _, _, _, _, _, _, ⟨iso⟩⟩
      have hcard := Nat.card_congr iso.vertexEquiv
      rw [Nat.card_fin] at hcard
      have hle : Nat.card (Quotient (G.graph.contractSetoid e₀)) ≤ G.n := by
        have := Nat.card_le_card_of_surjective
          (Quotient.mk (G.graph.contractSetoid e₀)) Quotient.exists_rep
        simpa only [Nat.card_fin] using this
      omega
  rcases weakTopMinor_iff.mp h with ⟨S, hsub, hs⟩
  rcases isMultigraphSubgraph_iff.mp hsub with ⟨f, hfV, _⟩
  have h1 := Fintype.card_le_of_injective f.toVertex hfV
  simp only [Fintype.card_fin] at h1
  exact (hstar hs).trans h1

end PathLifting

end Papers.arxiv_2112_07524

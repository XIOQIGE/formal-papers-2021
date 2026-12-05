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

public import Papers.arxiv_2112_10199.Defs
public import Papers.arxiv_2112_10199.BlossomDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2112_10199.BlossomForest
import Papers.arxiv_2112_10199.BlossomPath
import Papers.arxiv_2112_10199.BlossomAugment
import Papers.arxiv_2112_10199.BlossomShrinkExpand

/-!
# Edmonds' Maximum-Weight Matching Algorithm (Outer Driver and Complexity Bound)

This module assembles the seven primal-dual blossom operations from `BlossomAugment` and
`BlossomShrinkExpand` into Edmonds' strongly polynomial maximum-weight matching algorithm
`edmondsMaxWeightMatching` on arbitrary undirected nonnegative-weight graphs, proving both exact
optimality (`IsMaxWeightMatching`) and a weight-independent `O(N^4)` step bound in `StepM` under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2112_10199.edmondsMaxWeightMatching`: Edmonds' primal-dual weighted blossom
  algorithm returning a matching `Fin N → Option (Fin N)` wrapped in `StepM`.

## Main results

* `Papers.arxiv_2112_10199.edmondsMaxWeightMatching_spec`: for every nonnegative-weight graph
  `G : WeightedGraph N`, `edmondsMaxWeightMatching G` computes an exact maximum-weight matching in
  at most `6 * (N + 1) ^ 4` elementary operations.
-/

public section

namespace Papers.arxiv_2112_10199

/-! ### Classical boolean predicate helper -/

/-- Convert a proposition to a `Bool` via `Classical.propDecidable`, avoiding global `Classical`
instance pollution. -/
private noncomputable def propBool (P : Prop) : Bool :=
  @ite Bool P (Classical.propDecidable P) true false

private theorem propBool_eq_true {P : Prop} : propBool P = true ↔ P := by
  unfold propBool; split_ifs with h <;> simp [h]

private theorem propBool_eq_false {P : Prop} : propBool P = false ↔ ¬ P := by
  unfold propBool; split_ifs with h <;> simp [h]

/-! ### Stage invariant: exposed `.even` roots have strictly positive dual potential -/

/-- Every exposed `.even` top-level blossom root has strictly positive dual potential `y > 0`. -/
private def ExposedRootsPos {N : ℕ} (dflt : Fin N) (st : BlossomState N) : Prop :=
  ∀ R ∈ st.roots, st.lbl (R.base dflt) = .even → st.mate (R.base dflt) = none →
    0 < st.y (R.base dflt)

/-- `resetForestFrom` always satisfies `ExposedRootsPos`. -/
private theorem exposedRootsPos_resetForestFrom {N : ℕ} {dflt : Fin N}
    {mate : Fin N → Option (Fin N)} {y : Fin N → ℝ} {roots : List (BlossomTree N)} :
    ExposedRootsPos dflt (resetForestFrom mate y roots) := by
  intro R _ hlbl _
  rw [resetForestFrom_lbl] at hlbl
  rw [resetForestFrom_y]
  by_cases h : isExposedPos mate y (R.base dflt) = true
  · exact (isExposedPos_eq_true_iff.mp h).2
  · rw [ite_eq_right h] at hlbl; cases hlbl

/-- `resetForest` preserves `ExposedRootsPos`. -/
private theorem exposedRootsPos_resetForest {N : ℕ} {dflt : Fin N} (st : BlossomState N) :
    ExposedRootsPos dflt (resetForest st) :=
  exposedRootsPos_resetForestFrom

/-- `growOp` preserves `ExposedRootsPos`. -/
private theorem exposedRootsPos_growOp {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {st : BlossomState N} (hv : ForestValid G dflt st) (hpos : ExposedRootsPos dflt st)
    {u_S u_F b_F' : Fin N} (hmat : st.mate ((rootOf st.roots u_F).base dflt) = some b_F') :
    ExposedRootsPos dflt (growOp dflt st u_S u_F) := by
  intro R hR hlbl hnone
  rw [growOp_roots] at hR
  rw [growOp_mate] at hnone
  rw [growOp_y]
  rw [growOp_lbl] at hlbl
  set b_F := (rootOf st.roots u_F).base dflt
  have hne1 : R.base dflt ≠ b_F := fun hEq => by rw [hEq, hmat] at hnone; cases hnone
  have hget : (st.mate b_F).getD dflt = b_F' := by rw [hmat]; rfl
  have hsym : st.mate b_F' = some b_F := (hv.core.matching b_F b_F' hmat).2
  have hne2 : R.base dflt ≠ b_F' := fun hEq => by rw [hEq, hsym] at hnone; cases hnone
  rw [hget, ite_eq_right hne1, ite_eq_right hne2] at hlbl
  exact hpos R hR hlbl hnone

/-- `shrinkOp` preserves `ExposedRootsPos`. -/
private theorem exposedRootsPos_shrinkOp {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {st : BlossomState N} (hv : ForestValid G dflt st) (hpos : ExposedRootsPos dflt st)
    {u₁ u₂ : Fin N} (hev₁ : vertexLabel dflt st u₁ = .even)
    (hev₂ : vertexLabel dflt st u₂ = .even)
    (hne_r : (rootOf st.roots u₁).base dflt ≠ (rootOf st.roots u₂).base dflt)
    (hsame : (extractAltPath dflt st (rootOf st.roots u₁)).first =
      (extractAltPath dflt st (rootOf st.roots u₂)).first) :
    ExposedRootsPos dflt (shrinkOp dflt st u₁ u₂) := by
  intro R hR hlbl hnone
  rw [shrinkOp_mate] at hnone
  rw [shrinkOp_y]
  rw [shrinkOp_lbl] at hlbl
  rcases mem_shrinkOp_roots_base_eq hR with hbase | hmem
  · set B₁ := rootOf st.roots u₁
    set B₂ := rootOf st.roots u₂
    obtain ⟨hp1_val, hp1_last⟩ := extractAltPath_spec hv (hv.core.rootOf_mem u₁).1 hev₁
    obtain ⟨hp2_val, hp2_last⟩ := extractAltPath_spec hv (hv.core.rootOf_mem u₂).1 hev₂
    have hp_ne : (extractAltPath dflt st B₁).last ≠ (extractAltPath dflt st B₂).last := fun h =>
      hne_r (by dsimp only [B₁, B₂] at h ⊢; rw [← hp1_last, ← hp2_last, h])
    have hlca := lcaSplit_spec hv hp1_val hp2_val hsame hp_ne
    rw [hbase] at hlbl hnone ⊢
    exact hpos _ hlca.1 hlbl hnone
  · exact hpos R hmem hlbl hnone

/-- `expandOp` preserves `ExposedRootsPos`. -/
private theorem exposedRootsPos_expandOp {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {st : BlossomState N} (hv : ForestValid G dflt st) (hpos : ExposedRootsPos dflt st)
    {B_T : BlossomTree N} (hBT_mem : B_T ∈ st.roots) (hBT_odd : st.lbl (B_T.base dflt) = .odd)
    {cs₀ : List (BlossomTree N)} {es₀ : List (Fin N × Fin N)}
    (hBT_eq : B_T = .node cs₀ es₀ 0) :
    ExposedRootsPos dflt (expandOp dflt st B_T) := by
  obtain ⟨⟨_, _, _, hBT_mat, _⟩, ⟨_, w_T, w_S, _, _, hpe, hwT, _, _, _⟩⟩ :=
    hv.oddSpec B_T hBT_mem hBT_odd
  have hBT_val : B_T.Valid := hv.core.rootsValid B_T hBT_mem
  have hBT_mat_in : B_T.Matches st.mate dflt := hv.core.rootsMatches B_T hBT_mem
  have hBT_tight : B_T.Tight G st.y (BlossomTree.forestOddDuals st.roots) :=
    hv.core.rootsTight B_T hBT_mem
  -- No vertex inside `B_T` can be exposed (its base is matched and internal vertices are matched).
  have hno_exp_in_BT : ∀ x ∈ B_T.verts, st.mate x ≠ none := by
    intro x hx hnone
    have hxb := hv.core.eq_base_of_mate_none hBT_mem hx hnone
    rw [hxb, hBT_mat] at hnone; cases hnone
  -- Unfold `expandOp` to inspect its roots and labels.
  set idx := BlossomTree.findChildIdx w_T cs₀
  set B₁ := if idx % 2 = 1 then B_T.reverseNode else B_T
  have hB1_node : ∃ cs es, B₁ = .node cs es 0 ∧ B₁.verts = B_T.verts := by
    by_cases hodd_i : idx % 2 = 1
    · have hB1_eq : B₁ = B_T.reverseNode := ite_eq_left hodd_i
      obtain ⟨hv1, _⟩ :=
        BlossomTree.reverseNode_spec hv.core.matching hBT_val hBT_mat_in hBT_tight
      have hhex : ∃ c ∈ cs₀, w_T ∈ c.verts :=
        (BlossomTree.mem_verts_node_iff cs₀ es₀ 0 w_T).mp (hBT_eq ▸ hwT)
      obtain ⟨hidx_lt, _⟩ := BlossomTree.findChildIdx_spec hhex
      obtain ⟨c0, r0, hcs0⟩ : ∃ c0 r0, cs₀ = c0 :: r0 :=
        List.exists_cons_of_ne_nil (by intro h; simp [h] at hidx_lt)
      refine ⟨c0 :: r0.reverse, (es₀.map Prod.swap).reverse, ?_, hB1_eq.symm ▸ hv1⟩
      rw [hB1_eq, hBT_eq, hcs0]; rfl
    · exact ⟨cs₀, es₀, (ite_eq_right hodd_i).trans hBT_eq,
        by dsimp only [B₁]; rw [ite_eq_right hodd_i]⟩
  obtain ⟨cs, es, hB1_eq, hB1_verts⟩ := hB1_node
  set twoR := if idx % 2 = 1 then cs₀.length - idx else idx
  set d := st.depth (B_T.base dflt)
  set rest_roots := st.roots.filter fun B => B.base dflt != B_T.base dflt
  have hexpand_eq := expandOp_eq_of_node hBT_eq hpe hB1_eq
  dsimp only at hexpand_eq
  rw [hexpand_eq]
  intro R hR hlbl hnone
  dsimp only at hR hlbl hnone ⊢
  have hcs_sub_BT : ∀ c ∈ cs, c.verts ⊆ B_T.verts := fun c hc x hxc =>
    hB1_verts ▸ hB1_eq.symm ▸ (BlossomTree.mem_verts_node_iff cs es 0 x).mpr ⟨c, hc, hxc⟩
  have h1val : (BlossomTree.node cs es 0).Valid := by
    rw [← hB1_eq]
    by_cases hodd_i : idx % 2 = 1
    · rw [show B₁ = B_T.reverseNode from ite_eq_left hodd_i]
      exact (BlossomTree.reverseNode_spec hv.core.matching hBT_val hBT_mat_in hBT_tight).2.2.2.2.1
    · rw [show B₁ = B_T from ite_eq_right hodd_i]; exact hBT_val
  rw [BlossomTree.valid_node_iff] at h1val
  have hR_not_cs : R ∉ cs := by
    intro hRcs
    have hRb_in : R.base dflt ∈ B_T.verts :=
      hcs_sub_BT R hRcs (BlossomTree.base_mem_verts (h1val.2.2.2.2.1 R hRcs))
    exact hno_exp_in_BT (R.base dflt) hRb_in hnone
  have hR_rest : R ∈ rest_roots := by
    rcases List.mem_append.mp hR with hc | hr
    · exact absurd hc hR_not_cs
    · exact hr
  have hR_in_roots : R ∈ st.roots := List.mem_of_mem_filter hR_rest
  have hR_ne_BT : R ≠ B_T := fun hEq => by
    have hf := (List.mem_filter.mp hR_rest).2
    rw [hEq] at hf; simp at hf
  have hfind_none : findBaseIdx dflt (R.base dflt) cs = none := by
    have haux : ∀ l : List (BlossomTree N), (∀ c ∈ l, c.base dflt ≠ R.base dflt) →
        findBaseIdx dflt (R.base dflt) l = none := by
      intro l; induction l with
      | nil => intro _; exact findBaseIdx_nil _ _
      | cons c r ih =>
        intro hall
        simp only [findBaseIdx_cons, ite_eq_right (hall c List.mem_cons_self),
          ih (fun c' hc' => hall c' (List.mem_cons_of_mem c hc')), Option.map_none]
    apply haux
    intro c hc hEq
    have hcb : c.base dflt ∈ B_T.verts :=
      hcs_sub_BT c hc (BlossomTree.base_mem_verts (h1val.2.2.2.2.1 c hc))
    have hRb : R.base dflt ∈ R.verts :=
      BlossomTree.base_mem_verts (hv.core.rootsValid R hR_in_roots)
    exact Finset.disjoint_left.mp (hv.core.disjoint_of_ne hBT_mem hR_in_roots hR_ne_BT.symm)
      (hEq ▸ hcb) hRb
  rw [hfind_none] at hlbl
  exact hpos R hR_in_roots hlbl hnone

/-- After `dualUpdateOp`, either `exposedPosCount` strictly drops or `ExposedRootsPos` still
holds! -/
private theorem exposedRootsPos_or_drop_dualUpdateOp {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {st : BlossomState N} (hv : ForestValid G dflt st)
    (hpos : ExposedRootsPos dflt st) :
    exposedPosCount (dualUpdateOp G dflt st).mate (dualUpdateOp G dflt st).y <
        exposedPosCount st.mate st.y ∨
    ExposedRootsPos dflt (dualUpdateOp G dflt st) := by
  set st' := dualUpdateOp G dflt st
  by_cases hdrop : exposedPosCount st'.mate st'.y < exposedPosCount st.mate st.y
  · exact Or.inl hdrop
  · right
    -- First show `exposedPosSet st'.mate st'.y ⊆ exposedPosSet st.mate st.y`.
    have hsub : exposedPosSet st'.mate st'.y ⊆ exposedPosSet st.mate st.y := by
      intro u hu
      obtain ⟨hnone, hy'⟩ := mem_exposedPosSet_iff.mp hu
      dsimp only [st'] at hnone hy'
      rw [dualUpdateOp_mate] at hnone
      rw [dualUpdateOp_y] at hy'
      refine mem_exposedPosSet_iff.mpr ⟨hnone, ?_⟩
      cases hlu : vertexLabel dflt st u with
      | even =>
        -- Wait: `δ` might be `≥ 0`, or even simpler: `u` exposed + `.even` gives `0 < st.y u`
        -- directly by `hpos`!
        obtain ⟨R, hR, huR⟩ := hv.core.rootsCover u
        have hub := hv.core.eq_base_of_mate_none hR huR hnone
        rw [hv.vertexLabel_eq hR huR] at hlu
        rw [hub]; exact hpos R hR hlu (hub ▸ hnone)
      | free => rw [hlu] at hy'; exact hy'
      | odd =>
        exfalso
        obtain ⟨R, hR, huR⟩ := hv.core.rootsCover u
        have hub := hv.core.eq_base_of_mate_none hR huR hnone
        rw [hv.vertexLabel_eq hR huR] at hlu
        obtain ⟨⟨_, _, _, hmat, _⟩, _⟩ := hv.oddSpec R hR hlu
        rw [← hub, hnone] at hmat; cases hmat
    have heq_set : exposedPosSet st'.mate st'.y = exposedPosSet st.mate st.y :=
      Finset.eq_of_subset_of_card_le hsub (Nat.not_lt.mp hdrop)
    intro R' hR' hlbl' hnone'
    dsimp only [st'] at hR' hlbl' hnone'
    rw [dualUpdateOp_roots] at hR'
    rw [dualUpdateOp_lbl] at hlbl'
    rw [dualUpdateOp_mate] at hnone'
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hR'
    have hbase_eq : (shiftBlossomDual dflt st.lbl (dualStepDelta G dflt st) R).base dflt =
        R.base dflt :=
      shiftBlossomDual_base dflt st.lbl (dualStepDelta G dflt st) R
    rw [hbase_eq] at hlbl' hnone' ⊢
    have hypos : 0 < st.y (R.base dflt) := hpos R hR hlbl' hnone'
    have hmem : R.base dflt ∈ exposedPosSet st'.mate st'.y :=
      heq_set.symm ▸ mem_exposedPosSet_iff.mpr ⟨hnone', hypos⟩
    exact (mem_exposedPosSet_iff.mp hmem).2

/-! ### Action selection and stage driver -/

/-- The eight discrete primal-dual actions inside one stage of Edmonds' weighted blossom
algorithm. -/
private inductive BlossomAction (N : ℕ) where
  | zeroExposed (u : Fin N)
  | augmentFree (u v : Fin N)
  | grow (u v : Fin N)
  | augment (u v : Fin N)
  | shrink (u v : Fin N)
  | expand (B : BlossomTree N)
  | dualUpdate

/-- Scan `st` to select the next applicable primal-dual action in priority order:
1. zero-dual `.even` vertex (`zeroExposed`),
2. tight `S-F` edge (`augmentFree` or `grow`),
3. tight cross-blossom `S-S` edge (`augment` or `shrink`),
4. zero-dual `.odd` blossom node (`expand`),
5. primal-dual update (`dualUpdate`). -/
private noncomputable def chooseAction {N : ℕ} (G : WeightedGraph N) (dflt : Fin N)
    (st : BlossomState N) : BlossomAction N :=
  let bs := BlossomTree.forestOddDuals st.roots
  let pairs := (List.finRange N).flatMap fun u => (List.finRange N).map fun v => (u, v)
  match (List.finRange N).find? fun u =>
      propBool (vertexLabel dflt st u = .even ∧ st.y u = 0) with
  | some u => .zeroExposed u
  | none =>
    match pairs.find? fun p =>
        propBool (vertexLabel dflt st p.1 = .even ∧ vertexLabel dflt st p.2 = .free ∧
          G.w p.1 p.2 = edgeDual st.y bs p.1 p.2) with
    | some (u, v) =>
      if (st.mate ((rootOf st.roots v).base dflt)).isNone then .augmentFree u v else .grow u v
    | none =>
      match pairs.find? fun p =>
          propBool (vertexLabel dflt st p.1 = .even ∧ vertexLabel dflt st p.2 = .even ∧
            (rootOf st.roots p.1).base dflt ≠ (rootOf st.roots p.2).base dflt ∧
            G.w p.1 p.2 = edgeDual st.y bs p.1 p.2) with
      | some (u, v) =>
        if (extractAltPath dflt st (rootOf st.roots u)).first.base dflt ≠
            (extractAltPath dflt st (rootOf st.roots v)).first.base dflt then
          .augment u v
        else
          .shrink u v
      | none =>
        match st.roots.find? fun B =>
            match B with
            | .node _ _ z => propBool (st.lbl (B.base dflt) = .odd ∧ z = 0)
            | .leaf _ => false with
        | some B => .expand B
        | none => .dualUpdate

/-- Execute one inner stage loop with fuel `fuel`, target exposed count `targetExp`, and
`canDual` (tracking whether a dual update is permitted before the next structural event). -/
private noncomputable def runStageLoop {N : ℕ} (G : WeightedGraph N) (dflt : Fin N)
    (targetExp : ℕ) : ℕ → Bool → BlossomState N → StepM (BlossomState N)
  | 0, _, st => StepM.pure (resetForest st)
  | fuel + 1, canDual, st =>
    if exposedPosCount st.mate st.y < targetExp then
      StepM.pure (resetForest st)
    else
      let stepCost := (N + 1) ^ 2
      match chooseAction G dflt st with
      | .zeroExposed u =>
        StepM.tick stepCost (resetForest (zeroExposedOp dflt st u))
      | .augmentFree u v =>
        StepM.tick stepCost (resetForest (augmentFreeOp dflt st u v))
      | .augment u v =>
        StepM.tick stepCost (resetForest (augmentOp dflt st u v))
      | .grow u v =>
        StepM.addSteps stepCost (runStageLoop G dflt targetExp fuel true (growOp dflt st u v))
      | .shrink u v =>
        StepM.addSteps stepCost (runStageLoop G dflt targetExp fuel true (shrinkOp dflt st u v))
      | .expand B =>
        StepM.addSteps stepCost (runStageLoop G dflt targetExp fuel true (expandOp dflt st B))
      | .dualUpdate =>
        if canDual then
          StepM.addSteps stepCost
            (runStageLoop G dflt targetExp fuel false (dualUpdateOp G dflt st))
        else
          StepM.tick stepCost (resetForest st)

/-- Specification of `runStageLoop`: if `2 * stagePotential + (if canDual then 1 else 0) < fuel`
and `canDual = false` guarantees a structural event is ready, then `runStageLoop` terminates with
a valid reset state whose `exposedPosCount` is strictly below `targetExp`, in at most
`fuel * (N + 1) ^ 2` steps. -/
private theorem runStageLoop_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N}
    {targetExp : ℕ} :
    ∀ (fuel : ℕ) (canDual : Bool) (st : BlossomState N),
      ForestValid G dflt st →
      ExposedRootsPos dflt st →
      0 < targetExp →
      exposedPosCount st.mate st.y ≤ targetExp →
      2 * stagePotential dflt st + (if canDual then 1 else 0) < fuel →
      (canDual = false → exposedPosCount st.mate st.y < targetExp ∨
        chooseAction G dflt st ≠ .dualUpdate) →
      let r := runStageLoop G dflt targetExp fuel canDual st
      ForestValid G dflt r.val ∧
      ExposedRootsPos dflt r.val ∧
      exposedPosCount r.val.mate r.val.y < targetExp ∧
      r.steps ≤ fuel * (N + 1) ^ 2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hlt _; omega
  | succ fuel ih =>
    intro canDual st hv hpos htpos hexp_le hlt hready
    unfold runStageLoop
    by_cases hdone : exposedPosCount st.mate st.y < targetExp
    · rw [ite_eq_left hdone]
      exact ⟨resetForest_valid hv, exposedRootsPos_resetForest st, hdone, Nat.zero_le _⟩
    · rw [ite_eq_right hdone]
      have hexp_eq : exposedPosCount st.mate st.y = targetExp := by omega
      have hexp_pos : 0 < exposedPosCount st.mate st.y := by omega
      -- Unpack `chooseAction G dflt st` by matching its 4 `List.find?` calls.
      unfold chooseAction
      set bs := BlossomTree.forestOddDuals st.roots
      set pairs := (List.finRange N).flatMap fun u => (List.finRange N).map fun v => (u, v)
      have hmem_pairs : ∀ u v : Fin N, (u, v) ∈ pairs := fun u v =>
        List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
          List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩
      cases h1 : (List.finRange N).find? fun u =>
          propBool (vertexLabel dflt st u = .even ∧ st.y u = 0) with
      | some u =>
        dsimp only
        have hp1 := List.find?_some h1
        obtain ⟨hev, hy0⟩ := propBool_eq_true.mp hp1
        obtain ⟨hp_val, _⟩ := extractAltPath_spec hv (hv.core.rootOf_mem u).1 hev
        have hfs := AltPath.first_spec hp_val
        have hr_pos : 0 < st.y ((extractAltPath dflt st (rootOf st.roots u)).first.base dflt) :=
          hpos _ hfs.2.1 hfs.2.2.1 hfs.2.2.2.1
        obtain ⟨hv', hdrop⟩ := zeroExposedOp_spec hv hev hy0 hr_pos
        exact ⟨resetForest_valid hv', exposedRootsPos_resetForest _,
          by simp only [StepM.tick_val, resetForest_mate, resetForest_y]; omega,
          by simp [Nat.succ_mul]⟩
      | none =>
        dsimp only
        have hno_zero : ∀ u : Fin N, vertexLabel dflt st u = .even → 0 < st.y u := by
          intro u hev
          have hne0 : st.y u ≠ 0 := fun hy0 =>
            (propBool_eq_true.not.mp (List.find?_eq_none.mp h1 u (List.mem_finRange u))) ⟨hev, hy0⟩
          exact lt_of_le_of_ne (hv.core.dualFeasible.1 u) (Ne.symm hne0)
        cases h2 : pairs.find? fun p =>
            propBool (vertexLabel dflt st p.1 = .even ∧ vertexLabel dflt st p.2 = .free ∧
              G.w p.1 p.2 = edgeDual st.y bs p.1 p.2) with
        | some uv =>
          rcases uv with ⟨u, v⟩
          dsimp only
          have hp2 := List.find?_some h2
          obtain ⟨hev, hfree, htight⟩ := propBool_eq_true.mp hp2
          dsimp only at hev hfree htight
          cases hm : st.mate ((rootOf st.roots v).base dflt) with
          | none =>
            simp only [Option.isNone_none, ite_true]
            obtain ⟨hp_val, _⟩ := extractAltPath_spec hv (hv.core.rootOf_mem u).1 hev
            have hfs := AltPath.first_spec hp_val
            have hr_pos : 0 < st.y ((extractAltPath dflt st (rootOf st.roots u)).first.base dflt) :=
              hpos _ hfs.2.1 hfs.2.2.1 hfs.2.2.2.1
            obtain ⟨hv', hdrop⟩ := augmentFreeOp_spec hv hev hfree hm htight hr_pos
            exact ⟨resetForest_valid hv', exposedRootsPos_resetForest _,
              by simp only [StepM.tick_val, resetForest_mate, resetForest_y]; omega,
              by simp [Nat.succ_mul]⟩
          | some b_F' =>
            simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
            obtain ⟨hv', hexp', hpot'⟩ := growOp_spec hv hev hfree hm htight
            have hpos' := exposedRootsPos_growOp hv hpos (u_S := u) hm
            have hlt' : 2 * stagePotential dflt (growOp dflt st u v) + 1 < fuel := by omega
            obtain ⟨h1', h2', h3', h4'⟩ := ih true (growOp dflt st u v) hv' hpos' htpos
              (by omega) hlt' (fun h => by cases h)
            refine ⟨h1', h2', h3', ?_⟩
            simp only [StepM.addSteps_steps]
            calc (runStageLoop G dflt targetExp fuel true (growOp dflt st u v)).steps + (N + 1) ^ 2
                ≤ fuel * (N + 1) ^ 2 + (N + 1) ^ 2 := Nat.add_le_add_right h4' _
              _ = (fuel + 1) * (N + 1) ^ 2 := by ring
        | none =>
          dsimp only
          have hno_sf : ∀ u v : Fin N, vertexLabel dflt st u = .even →
              vertexLabel dflt st v = .free →
              0 < edgeSlack G st.y bs u v := by
            intro u v hev hfree
            have hne_uv : u ≠ v := fun hEq => by rw [hEq, hfree] at hev; cases hev
            have hle := hv.core.dualFeasible.2.2 u v hne_uv
            have hne_eq : G.w u v ≠ edgeDual st.y bs u v := fun hEq =>
              (propBool_eq_true.not.mp (List.find?_eq_none.mp h2 (u, v) (hmem_pairs u v)))
                ⟨hev, hfree, hEq⟩
            exact edgeSlack_pos_iff.mpr (lt_of_le_of_ne hle hne_eq)
          cases h3 : pairs.find? fun p =>
              propBool (vertexLabel dflt st p.1 = .even ∧ vertexLabel dflt st p.2 = .even ∧
                (rootOf st.roots p.1).base dflt ≠ (rootOf st.roots p.2).base dflt ∧
                G.w p.1 p.2 = edgeDual st.y bs p.1 p.2) with
          | some uv =>
            rcases uv with ⟨u, v⟩
            dsimp only
            have hp3 := List.find?_some h3
            obtain ⟨hev₁, hev₂, hne_b, htight⟩ := propBool_eq_true.mp hp3
            dsimp only at hev₁ hev₂ hne_b htight
            by_cases hdiff_b : (extractAltPath dflt st (rootOf st.roots u)).first.base dflt ≠
                (extractAltPath dflt st (rootOf st.roots v)).first.base dflt
            · rw [ite_eq_left hdiff_b]; dsimp only
              obtain ⟨hp_val, _⟩ := extractAltPath_spec hv (hv.core.rootOf_mem u).1 hev₁
              have hfs := AltPath.first_spec hp_val
              have hr_pos :
                  0 < st.y ((extractAltPath dflt st (rootOf st.roots u)).first.base dflt) :=
                hpos _ hfs.2.1 hfs.2.2.1 hfs.2.2.2.1
              have hdiff : (extractAltPath dflt st (rootOf st.roots u)).first ≠
                  (extractAltPath dflt st (rootOf st.roots v)).first := fun hEq =>
                hdiff_b (by rw [hEq])
              obtain ⟨hv', hdrop⟩ := augmentOp_spec hv hev₁ hev₂ hdiff htight hr_pos
              exact ⟨resetForest_valid hv', exposedRootsPos_resetForest _,
                by simp only [StepM.tick_val, resetForest_mate, resetForest_y]; omega,
                by simp [Nat.succ_mul]⟩
            · rw [ite_eq_right hdiff_b]; dsimp only
              push Not at hdiff_b
              obtain ⟨hp1_val, _⟩ := extractAltPath_spec hv (hv.core.rootOf_mem u).1 hev₁
              obtain ⟨hp2_val, _⟩ := extractAltPath_spec hv (hv.core.rootOf_mem v).1 hev₂
              have hfs1 := AltPath.first_spec hp1_val
              have hfs2 := AltPath.first_spec hp2_val
              have hsame : (extractAltPath dflt st (rootOf st.roots u)).first =
                  (extractAltPath dflt st (rootOf st.roots v)).first :=
                hv.core.eq_of_base_eq hfs1.2.1 hfs2.2.1 hdiff_b
              obtain ⟨hv', hexp', hpot'⟩ := shrinkOp_spec hv hev₁ hev₂ hne_b hsame htight
              have hpos' := exposedRootsPos_shrinkOp hv hpos hev₁ hev₂ hne_b hsame
              have hlt' : 2 * stagePotential dflt (shrinkOp dflt st u v) + 1 < fuel := by omega
              obtain ⟨h1', h2', h3', h4'⟩ := ih true (shrinkOp dflt st u v) hv' hpos' htpos
                (by omega) hlt' (fun h => by cases h)
              refine ⟨h1', h2', h3', ?_⟩
              simp only [StepM.addSteps_steps]
              calc (runStageLoop G dflt targetExp fuel true (shrinkOp dflt st u v)).steps +
                    (N + 1) ^ 2
                  ≤ fuel * (N + 1) ^ 2 + (N + 1) ^ 2 := Nat.add_le_add_right h4' _
                _ = (fuel + 1) * (N + 1) ^ 2 := by ring
          | none =>
            dsimp only
            have hno_ss : ∀ u v : Fin N, vertexLabel dflt st u = .even →
                vertexLabel dflt st v = .even →
                (rootOf st.roots u).base dflt ≠ (rootOf st.roots v).base dflt →
                0 < edgeSlack G st.y bs u v := by
              intro u v hev₁ hev₂ hne_b
              have hne_uv : u ≠ v := fun hEq => hne_b (by rw [hEq])
              have hle := hv.core.dualFeasible.2.2 u v hne_uv
              have hne_eq : G.w u v ≠ edgeDual st.y bs u v := fun hEq =>
                (propBool_eq_true.not.mp (List.find?_eq_none.mp h3 (u, v) (hmem_pairs u v)))
                  ⟨hev₁, hev₂, hne_b, hEq⟩
              exact edgeSlack_pos_iff.mpr (lt_of_le_of_ne hle hne_eq)
            cases h4 : st.roots.find? fun B =>
                match B with
                | .node _ _ z => propBool (st.lbl (B.base dflt) = .odd ∧ z = 0)
                | .leaf _ => false with
            | some B =>
              dsimp only
              have hB_mem : B ∈ st.roots := List.mem_of_find?_eq_some h4
              have hB_p := List.find?_some h4
              cases hB_eq : B with
              | leaf v => rw [hB_eq] at hB_p; cases hB_p
              | node cs₀ es₀ z =>
                rw [hB_eq] at hB_p
                obtain ⟨hB_odd, rfl⟩ := propBool_eq_true.mp hB_p
                have hB_odd' : st.lbl (B.base dflt) = .odd := by rw [hB_eq]; exact hB_odd
                obtain ⟨hv', hexp', hpot'⟩ := expandOp_spec hv hB_mem hB_odd' hB_eq
                have hpos' := exposedRootsPos_expandOp hv hpos hB_mem hB_odd' hB_eq
                have hlt' : 2 * stagePotential dflt (expandOp dflt st B) + 1 < fuel := by omega
                obtain ⟨h1', h2', h3', h4'⟩ := ih true (expandOp dflt st B) hv' hpos' htpos
                  (by omega) hlt' (fun h => by cases h)
                rw [hB_eq] at h1' h2' h3' h4'
                refine ⟨h1', h2', h3', ?_⟩
                simp only [StepM.addSteps_steps]
                calc (runStageLoop G dflt targetExp fuel true
                      (expandOp dflt st (BlossomTree.node cs₀ es₀ 0))).steps + (N + 1) ^ 2
                    ≤ fuel * (N + 1) ^ 2 + (N + 1) ^ 2 := Nat.add_le_add_right h4' _
                  _ = (fuel + 1) * (N + 1) ^ 2 := by ring
            | none =>
              dsimp only
              have hno_exp : ∀ B ∈ st.roots, st.lbl (B.base dflt) = .odd →
                  ∀ cs es z, B = .node cs es z → 0 < z := by
                intro B hB hodd cs es z hBeq
                have hnn : 0 ≤ z := by
                  have hval := hv.core.rootsValid B hB
                  rw [hBeq, BlossomTree.valid_node_iff] at hval; exact hval.2.2.2.1
                have hne0 : z ≠ 0 := by
                  intro hz0
                  have hfn := List.find?_eq_none.mp h4 B hB
                  rw [hBeq, hz0] at hfn; dsimp only at hfn
                  rw [hz0] at hBeq
                  exact (propBool_eq_true.not.mp hfn) ⟨by rw [← hBeq]; exact hodd, rfl⟩
                exact lt_of_le_of_ne hnn (Ne.symm hne0)
              cases canDual with
              | false =>
                exfalso
                rcases hready rfl with hlt_exp | hne_act
                · exact hdone hlt_exp
                · apply hne_act
                  unfold chooseAction
                  dsimp only
                  rw [h1, h2, h3, h4]
              | true =>
                simp only [ite_true] at hlt ⊢
                set st' := dualUpdateOp G dflt st
                obtain ⟨hv', hexp_le', hpot_eq', hevents⟩ :=
                  dualUpdateOp_spec hv hexp_pos hno_zero hno_sf hno_ss hno_exp
                change ForestValid G dflt st' at hv'
                change exposedPosCount st'.mate st'.y ≤ exposedPosCount st.mate st.y at hexp_le'
                change stagePotential dflt st' = stagePotential dflt st at hpot_eq'
                have hready' : exposedPosCount st'.mate st'.y < targetExp ∨
                    chooseAction G dflt st' ≠ .dualUpdate := by
                  right
                  intro hact
                  unfold chooseAction at hact
                  dsimp only at hact
                  cases hc1 : (List.finRange N).find? fun u =>
                      propBool (vertexLabel dflt st' u = .even ∧ st'.y u = 0) with
                  | some u => rw [hc1] at hact; cases hact
                  | none =>
                    rw [hc1] at hact; dsimp only at hact
                    cases hc2 : pairs.find? fun p =>
                        propBool (vertexLabel dflt st' p.1 = .even ∧
                          vertexLabel dflt st' p.2 = .free ∧
                          G.w p.1 p.2 = edgeDual st'.y (BlossomTree.forestOddDuals st'.roots)
                            p.1 p.2) with
                    | some uv =>
                      rw [hc2] at hact; dsimp only at hact
                      split_ifs at hact
                    | none =>
                      rw [hc2] at hact; dsimp only at hact
                      cases hc3 : pairs.find? fun p =>
                          propBool (vertexLabel dflt st' p.1 = .even ∧
                            vertexLabel dflt st' p.2 = .even ∧
                            (rootOf st'.roots p.1).base dflt ≠ (rootOf st'.roots p.2).base dflt ∧
                            G.w p.1 p.2 = edgeDual st'.y (BlossomTree.forestOddDuals st'.roots)
                              p.1 p.2) with
                      | some uv =>
                        rw [hc3] at hact; dsimp only at hact
                        split_ifs at hact
                      | none =>
                        rw [hc3] at hact; dsimp only at hact
                        cases hc4 : st'.roots.find? fun B =>
                            match B with
                            | .node _ _ z => propBool (st'.lbl (B.base dflt) = .odd ∧ z = 0)
                            | .leaf _ => false with
                        | some B => rw [hc4] at hact; cases hact
                        | none =>
                          rcases hevents with ⟨u, hev, hy0⟩ | ⟨u, v, hev, hfree, htight⟩ |
                            ⟨u, v, hev₁, hev₂, hne_b, htight⟩ |
                            ⟨B, hB, hodd, cs, es, hBeq⟩
                          · exact (propBool_eq_true.not.mp (List.find?_eq_none.mp hc1 u
                              (List.mem_finRange u))) ⟨hev, hy0⟩
                          · exact (propBool_eq_true.not.mp (List.find?_eq_none.mp hc2 (u, v)
                              (hmem_pairs u v))) ⟨hev, hfree, htight⟩
                          · exact (propBool_eq_true.not.mp (List.find?_eq_none.mp hc3 (u, v)
                              (hmem_pairs u v))) ⟨hev₁, hev₂, hne_b, htight⟩
                          · have hfn := List.find?_eq_none.mp hc4 B hB
                            rw [hBeq] at hfn; dsimp only at hfn
                            exact (propBool_eq_true.not.mp hfn) ⟨by rw [← hBeq]; exact hodd, rfl⟩
                have hdrop_or := exposedRootsPos_or_drop_dualUpdateOp hv hpos
                change exposedPosCount st'.mate st'.y < exposedPosCount st.mate st.y ∨
                    ExposedRootsPos dflt st' at hdrop_or
                rcases hdrop_or with hdrop' | hpos'
                · cases fuel with
                  | zero => omega
                  | succ fuel' =>
                    have hdrop_t : exposedPosCount st'.mate st'.y < targetExp := by omega
                    have hstep_eq : runStageLoop G dflt targetExp (fuel' + 1) false st' =
                        StepM.pure (resetForest st') := by
                      unfold runStageLoop; rw [ite_eq_left hdrop_t]
                    rw [hstep_eq]
                    refine ⟨resetForest_valid hv', exposedRootsPos_resetForest _, hdrop_t, ?_⟩
                    simp only [StepM.addSteps_steps, StepM.pure_steps, Nat.zero_add]
                    calc (N + 1) ^ 2 = 1 * (N + 1) ^ 2 := (Nat.one_mul _).symm
                      _ ≤ (fuel' + 1 + 1) * (N + 1) ^ 2 :=
                        Nat.mul_le_mul_right _ (by omega)
                · have hlt' : 2 * stagePotential dflt st' + 0 < fuel := by omega
                  obtain ⟨h1', h2', h3', h4'⟩ := ih false st' hv' hpos' htpos
                    (by omega) hlt' (fun _ => hready')
                  refine ⟨h1', h2', h3', ?_⟩
                  simp only [StepM.addSteps_steps]
                  calc (runStageLoop G dflt targetExp fuel false st').steps + (N + 1) ^ 2
                      ≤ fuel * (N + 1) ^ 2 + (N + 1) ^ 2 := Nat.add_le_add_right h4' _
                    _ = (fuel + 1) * (N + 1) ^ 2 := by ring

/-- Run up to `stages` primal-dual stages until `exposedPosCount st.mate st.y = 0`. -/
private noncomputable def runStages {N : ℕ} (G : WeightedGraph N) (dflt : Fin N) :
    ℕ → BlossomState N → StepM (BlossomState N)
  | 0, st => StepM.pure st
  | k + 1, st =>
    let e := exposedPosCount st.mate st.y
    if e = 0 then
      StepM.pure st
    else
      StepM.bind (runStageLoop G dflt e (6 * N + 2) true st) (runStages G dflt k)

/-- Specification of `runStages`: if `exposedPosCount st.mate st.y ≤ stages`, then `runStages`
reaches `exposedPosCount = 0` with `ForestValid` preserved in at most
`stages * (6 * N + 2) * (N + 1) ^ 2` steps. -/
private theorem runStages_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} :
    ∀ (stages : ℕ) (st : BlossomState N),
      ForestValid G dflt st →
      ExposedRootsPos dflt st →
      exposedPosCount st.mate st.y ≤ stages →
      let r := runStages G dflt stages st
      ForestValid G dflt r.val ∧
      exposedPosCount r.val.mate r.val.y = 0 ∧
      r.steps ≤ stages * ((6 * N + 2) * (N + 1) ^ 2) := by
  intro stages
  induction stages with
  | zero =>
    intro st hv _ hle
    exact ⟨hv, Nat.eq_zero_of_le_zero hle, by simp [runStages]⟩
  | succ k ih =>
    intro st hv hpos hle
    unfold runStages; dsimp only
    by_cases h0 : exposedPosCount st.mate st.y = 0
    · rw [ite_eq_left h0]
      exact ⟨hv, h0, Nat.zero_le _⟩
    · rw [ite_eq_right h0]
      have hpos_e : 0 < exposedPosCount st.mate st.y := Nat.pos_of_ne_zero h0
      have hpot := hv.stagePotential_le
      obtain ⟨hv1, hpos1, hdrop1, hsteps1⟩ := runStageLoop_spec (G := G) (dflt := dflt)
        (targetExp := exposedPosCount st.mate st.y) (6 * N + 2) true st
        hv hpos hpos_e le_rfl (by simp only [ite_true]; omega) (fun h => by cases h)
      set r1 := runStageLoop G dflt (exposedPosCount st.mate st.y) (6 * N + 2) true st
      obtain ⟨hv2, hzero2, hsteps2⟩ := ih r1.val hv1 hpos1 (by omega)
      refine ⟨hv2, hzero2, ?_⟩
      simp only [StepM.bind_steps]
      calc r1.steps + (runStages G dflt k r1.val).steps
          ≤ (6 * N + 2) * (N + 1) ^ 2 + k * ((6 * N + 2) * (N + 1) ^ 2) :=
            Nat.add_le_add hsteps1 hsteps2
        _ = (k + 1) * ((6 * N + 2) * (N + 1) ^ 2) := by ring

/-! ### Public Edmonds maximum-weight matching algorithm and specification -/

/-- Edmonds' strongly polynomial maximum-weight matching algorithm on an undirected graph
`G : WeightedGraph N` with nonnegative edge weights, returning a matching wrapped in `StepM`. -/
noncomputable def edmondsMaxWeightMatching {N : ℕ} (G : WeightedGraph N) :
    StepM (Fin N → Option (Fin N)) :=
  if hN : 0 < N then
    let dflt : Fin N := ⟨0, hN⟩
    let st0 := initState G
    let r := runStages G dflt N st0
    ⟨r.val.mate, (N + 1) ^ 2 + r.steps⟩
  else
    StepM.pure (emptyMatching N)

/-- **Edmonds' Maximum-Weight Matching Theorem**: for every undirected graph `G : WeightedGraph N`
with nonnegative edge weights, `edmondsMaxWeightMatching G` computes an exact maximum-weight
matching in at most `6 * (N + 1) ^ 4` elementary operations (independent of the edge weights). -/
theorem edmondsMaxWeightMatching_spec {N : ℕ} (G : WeightedGraph N) :
    IsMaxWeightMatching G (edmondsMaxWeightMatching G).val ∧
    (edmondsMaxWeightMatching G).steps ≤ 6 * (N + 1) ^ 4 := by
  unfold edmondsMaxWeightMatching
  by_cases hN : 0 < N
  · rw [dite_eq_left hN]; dsimp only
    set dflt : Fin N := ⟨0, hN⟩
    have hv0 : ForestValid G dflt (initState G) := initState_valid G dflt
    have hpos0 : ExposedRootsPos dflt (initState G) := exposedRootsPos_resetForestFrom
    have hexp0 : exposedPosCount (initState G).mate (initState G).y ≤ N :=
      exposedPosCount_le _ _
    obtain ⟨hv_end, hzero_end, hsteps_end⟩ := runStages_spec N (initState G) hv0 hpos0 hexp0
    refine ⟨hv_end.core.isMaxWeightMatching_of_exposedPosCount_zero hzero_end, ?_⟩
    calc (N + 1) ^ 2 + (runStages G dflt N (initState G)).steps
        ≤ (N + 1) ^ 2 + N * ((6 * N + 2) * (N + 1) ^ 2) := Nat.add_le_add_left hsteps_end _
      _ = (6 * N ^ 2 + 2 * N + 1) * (N + 1) ^ 2 := by ring
      _ ≤ (6 * (N + 1) ^ 2) * (N + 1) ^ 2 := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = 6 * (N + 1) ^ 4 := by ring
  · rw [dite_eq_right hN]
    refine ⟨⟨isMatching_emptyMatching N, fun mate' _ => ?_⟩, by simp⟩
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
    subst hN0
    simp

end Papers.arxiv_2112_10199

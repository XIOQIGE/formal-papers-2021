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

public import Papers.arxiv_2112_10199.BlossomAugment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blossom Shrinking and Odd-Blossom Expansion for Edmonds' Weighted Blossom Algorithm

This module implements and verifies the two structural blossom-tree operations of Edmonds'
weighted blossom algorithm:
1. `shrinkOp`: given a tight edge `(u₁, u₂)` between distinct `.even` roots in the same
   alternating tree, contracts the odd cycle formed via `lcaSplit` into a new `.even` root
   blossom with dual `z = 0`, preserving `ForestValid` and `exposedPosCount` while decreasing
   `stagePotential` by at least `2`.
2. `expandOp`: given an `.odd` top-level `node` blossom with dual `z = 0`, expands it into its
   children along the even cycle path from the entry vertex `w_T` to the base child, shifting
   depths monotonically so `ForestValid` and `exposedPosCount` are preserved while `stagePotential`
   strictly decreases by at least `1`.

## Main definitions

* `Papers.arxiv_2112_10199.shrinkOp`: odd-cycle blossom contraction.
* `Papers.arxiv_2112_10199.expandOp`: zero-dual odd-blossom expansion.

## Main results

* `shrinkOp_spec`: `ForestValid`, `exposedPosCount` preservation, and `stagePotential` drop `≥ 2`.
* `expandOp_spec`: `ForestValid`, `exposedPosCount` preservation, and `stagePotential` drop `≥ 1`.
-/

public section

namespace Papers.arxiv_2112_10199

/-! ### Common list-partition and permutation helpers -/

/-- If `cs` is a duplicate-free list whose elements all appear in a duplicate-free list `roots`,
then `roots` is a permutation of `cs ++ roots.filter (fun B => !bases.contains (B.base dflt))`
assuming unique bases on `roots`. -/
private theorem perm_subset_append_filter {N : ℕ} {dflt : Fin N}
    {roots cs : List (BlossomTree N)}
    (hnodup_r : roots.Nodup) (hnodup_c : cs.Nodup)
    (hsub : ∀ B ∈ cs, B ∈ roots)
    (hbase_inj : ∀ B₁ ∈ roots, ∀ B₂ ∈ roots, B₁.base dflt = B₂.base dflt → B₁ = B₂) :
    roots.Perm (cs ++ roots.filter fun B => !(cs.map (BlossomTree.base dflt)).contains
      (B.base dflt)) := by
  have hmem_filt : ∀ B,
      B ∈ roots.filter (fun B => !(cs.map (BlossomTree.base dflt)).contains (B.base dflt)) ↔
        B ∈ roots ∧ B ∉ cs := by
    intro B
    rw [List.mem_filter]
    constructor
    · rintro ⟨hBr, hf⟩
      refine ⟨hBr, fun hBc => ?_⟩
      have hc : (cs.map (BlossomTree.base dflt)).contains (B.base dflt) = true :=
        List.contains_iff_mem.mpr (List.mem_map.mpr ⟨B, hBc, rfl⟩)
      rw [hc] at hf; cases hf
    · rintro ⟨hBr, hBnc⟩
      refine ⟨hBr, ?_⟩
      cases hc : (cs.map (BlossomTree.base dflt)).contains (B.base dflt) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨C, hCc, hCb⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
        exact hBnc (hbase_inj C (hsub C hCc) B hBr hCb ▸ hCc)
  have hnd_rhs : (cs ++ roots.filter fun B => !(cs.map (BlossomTree.base dflt)).contains
      (B.base dflt)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup_c, hnodup_r.filter _, fun B hBc B' hB'f hEq => ?_⟩
    subst hEq
    exact ((hmem_filt B).mp hB'f).2 hBc
  rw [List.perm_ext_iff_of_nodup hnodup_r hnd_rhs]
  intro B
  rw [List.mem_append, hmem_filt]
  by_cases hBc : B ∈ cs
  · exact ⟨fun _ => Or.inl hBc, fun _ => hsub B hBc⟩
  · simp [hBc]

/-! ### Structural operation 6: `Shrink` -/

/-- Forward edges along an arm descending from `start` to `target`: alternating unmatched
`(w_S, w_T)` and matched `(B_T.base, B_E.base)`. -/
@[expose] def armFwdEdges {N : ℕ} (dflt : Fin N) : List (ArmStep N) → List (Fin N × Fin N)
  | [] => []
  | (B_T, B_E, w_T, w_S) :: rest => (w_S, w_T) :: (B_T.base dflt, B_E.base dflt) ::
      armFwdEdges dflt rest

/-- Reverse edges climbing an arm back up from `target` to `start`: alternating matched
`(B_E.base, B_T.base)` and unmatched `(w_T, w_S)`. -/
@[expose] def armRevEdges {N : ℕ} (dflt : Fin N) : List (ArmStep N) → List (Fin N × Fin N)
  | [] => []
  | (B_T, B_E, w_T, w_S) :: rest => armRevEdges dflt rest ++
      [(B_E.base dflt, B_T.base dflt), (w_T, w_S)]

/-- `armBlossoms` has length `2 * arm.length`. -/
private theorem armBlossoms_length {N : ℕ} (arm : List (ArmStep N)) :
    (armBlossoms arm).length = 2 * arm.length := by
  induction arm with
  | nil => simp
  | cons s rest ih => rcases s with ⟨_, _, _, _⟩; simp [ih]; omega

/-- `armFwdEdges` has length `2 * arm.length`. -/
private theorem armFwdEdges_length {N : ℕ} (dflt : Fin N) (arm : List (ArmStep N)) :
    (armFwdEdges dflt arm).length = 2 * arm.length := by
  induction arm with
  | nil => simp [armFwdEdges]
  | cons s rest ih => rcases s with ⟨_, _, _, _⟩; simp [armFwdEdges, ih]; omega

/-- `armRevEdges` has length `2 * arm.length`. -/
private theorem armRevEdges_length {N : ℕ} (dflt : Fin N) (arm : List (ArmStep N)) :
    (armRevEdges dflt arm).length = 2 * arm.length := by
  induction arm with
  | nil => simp [armRevEdges]
  | cons s rest ih => rcases s with ⟨_, _, _, _⟩; simp [armRevEdges, ih]; omega

/-- Contract the odd cycle determined by `lcaSplit` on a tight same-tree `S-S` edge `(u₁, u₂)`
into a new top-level `.even` blossom with dual `z = 0`. -/
@[expose] def shrinkOp {N : ℕ} (dflt : Fin N) (st : BlossomState N)
    (u₁ u₂ : Fin N) : BlossomState N :=
  let B₁ := rootOf st.roots u₁
  let B₂ := rootOf st.roots u₂
  let p₁ := extractAltPath dflt st B₁
  let p₂ := extractAltPath dflt st B₂
  let (L, a₁, a₂) := lcaSplit dflt st p₁ p₂
  let cs := L :: (armBlossoms a₁ ++ (armBlossoms a₂).reverse)
  let es := armFwdEdges dflt a₁ ++ [(u₁, u₂)] ++ armRevEdges dflt a₂
  let B_new := BlossomTree.node cs es 0
  let bases := cs.map (BlossomTree.base dflt)
  { mate := st.mate
    y := st.y
    roots := B_new :: st.roots.filter fun B => !bases.contains (B.base dflt)
    lbl := st.lbl
    parentEdge := st.parentEdge
    depth := st.depth }

/-- Matching projection of `shrinkOp`. -/
@[simp] theorem shrinkOp_mate {N : ℕ} (dflt : Fin N) (st : BlossomState N) (u₁ u₂ : Fin N) :
    (shrinkOp dflt st u₁ u₂).mate = st.mate := rfl

/-- Vertex-dual projection of `shrinkOp`. -/
@[simp] theorem shrinkOp_y {N : ℕ} (dflt : Fin N) (st : BlossomState N) (u₁ u₂ : Fin N) :
    (shrinkOp dflt st u₁ u₂).y = st.y := rfl

/-- Label projection of `shrinkOp`. -/
@[simp] theorem shrinkOp_lbl {N : ℕ} (dflt : Fin N) (st : BlossomState N) (u₁ u₂ : Fin N) :
    (shrinkOp dflt st u₁ u₂).lbl = st.lbl := rfl

/-- Every root `R ∈ (shrinkOp dflt st u₁ u₂).roots` either has the same base as the LCA blossom
from `lcaSplit` or was already a root of `st`. -/
theorem mem_shrinkOp_roots_base_eq {N : ℕ} {dflt : Fin N} {st : BlossomState N}
    {u₁ u₂ : Fin N} {R : BlossomTree N} (hR : R ∈ (shrinkOp dflt st u₁ u₂).roots) :
    R.base dflt = (lcaSplit dflt st (extractAltPath dflt st (rootOf st.roots u₁))
      (extractAltPath dflt st (rootOf st.roots u₂))).1.base dflt ∨ R ∈ st.roots := by
  unfold shrinkOp at hR; dsimp only at hR
  generalize lcaSplit dflt st (extractAltPath dflt st (rootOf st.roots u₁))
    (extractAltPath dflt st (rootOf st.roots u₂)) = spl at hR ⊢
  rcases spl with ⟨L, a₁, a₂⟩
  rcases List.mem_cons.mp hR with rfl | hfilt
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_filter hfilt)

/-- Forward-arm indexing specification: every edge `k < 2 * a.length` of `armFwdEdges` connects
consecutive entries of `start :: armBlossoms a` (with odd indices matched and all edges tight). -/
private theorem armFwd_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) :
    ∀ (a : List (ArmStep N)) (start target : BlossomTree N),
      start ∈ st.roots → ValidArm G dflt st start a target →
      ((start :: armBlossoms a)[2 * a.length]'(by simp [armBlossoms_length]) = target) ∧
      (∀ (k : ℕ) (hk : k < 2 * a.length),
        let e := (armFwdEdges dflt a)[k]'(by rw [armFwdEdges_length]; exact hk)
        let c₁ := (start :: armBlossoms a)[k]'(by simp [armBlossoms_length]; omega)
        let c₂ := (start :: armBlossoms a)[k + 1]'(by simp [armBlossoms_length]; omega)
        e.1 ∈ c₁.verts ∧ e.2 ∈ c₂.verts ∧
        G.w e.1 e.2 = edgeDual st.y (BlossomTree.forestOddDuals st.roots) e.1 e.2 ∧
        (k % 2 = 1 → e.1 = c₁.base dflt ∧ e.2 = c₂.base dflt ∧ st.mate e.1 = some e.2)) := by
  intro a
  induction a with
  | nil =>
    intro start target _ harm
    rw [validArm_nil_iff] at harm
    exact ⟨by simpa using harm, fun _ hk => by simp at hk⟩
  | cons s rest ih =>
    rcases s with ⟨B_T, B_E, w_T, w_S⟩
    intro start target hstart harm
    rcases harm with ⟨hBT, hBE, _, _, _, _, hwT, hwS, htight, hmat, hrest⟩
    obtain ⟨hlast, hstep⟩ := ih B_E target hBE hrest
    refine ⟨?_, ?_⟩
    · simp only [armBlossoms_cons, List.length_cons]
      have hidx : 2 * (rest.length + 1) = (2 * rest.length) + 2 := by omega
      simpa only [hidx, List.getElem_cons_succ] using hlast
    · intro k hk
      cases k with
      | zero =>
        simp only [armFwdEdges, armBlossoms_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        exact ⟨hwS, hwT, by rw [G.w_symm, edgeDual_symm]; exact htight, fun h => by omega⟩
      | succ k' =>
        cases k' with
        | zero =>
          simp only [armFwdEdges, armBlossoms_cons, List.getElem_cons_succ, List.getElem_cons_zero]
          have hsym := (hv.core.matching _ _ hmat).2
          exact ⟨BlossomTree.base_mem_verts (hv.core.rootsValid B_T hBT),
            BlossomTree.base_mem_verts (hv.core.rootsValid B_E hBE),
            hv.core.matchedTight _ _ hsym, fun _ => ⟨trivial, trivial, hsym⟩⟩
        | succ k'' =>
          have hk'' : k'' < 2 * rest.length := by simp at hk; omega
          simp only [armFwdEdges, armBlossoms_cons, List.getElem_cons_succ]
          obtain ⟨h1, h2, h3, h4⟩ := hstep k'' hk''
          exact ⟨h1, h2, h3, fun h => h4 (by omega)⟩

/-- Reverse-arm indexing specification: every edge `k < 2 * a.length` of `armRevEdges` connects
consecutive entries of `(armBlossoms a).reverse ++ [start]` (starting at `target`, with even
indices `k % 2 = 0` matched and all edges tight). -/
private theorem armRev_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) :
    ∀ (a : List (ArmStep N)) (start target : BlossomTree N),
      start ∈ st.roots → ValidArm G dflt st start a target →
      (((armBlossoms a).reverse ++ [start])[0]'(by simp) = target) ∧
      (∀ (k : ℕ) (hk : k < 2 * a.length),
        let e := (armRevEdges dflt a)[k]'(by rw [armRevEdges_length]; exact hk)
        let c₁ := ((armBlossoms a).reverse ++ [start])[k]'(by
          simp [armBlossoms_length]; omega)
        let c₂ := ((armBlossoms a).reverse ++ [start])[k + 1]'(by
          simp [armBlossoms_length]; omega)
        e.1 ∈ c₁.verts ∧ e.2 ∈ c₂.verts ∧
        G.w e.1 e.2 = edgeDual st.y (BlossomTree.forestOddDuals st.roots) e.1 e.2 ∧
        (k % 2 = 0 → e.1 = c₁.base dflt ∧ e.2 = c₂.base dflt ∧ st.mate e.1 = some e.2)) := by
  intro a
  induction a with
  | nil =>
    intro start target _ harm
    rw [validArm_nil_iff] at harm
    exact ⟨by simpa using harm, fun _ hk => by simp at hk⟩
  | cons s rest ih =>
    rcases s with ⟨B_T, B_E, w_T, w_S⟩
    intro start target hstart harm
    rcases harm with ⟨hBT, hBE, _, _, _, _, hwT, hwS, htight, hmat, hrest⟩
    obtain ⟨hfirst, hstep⟩ := ih B_E target hBE hrest
    have hrev_eq : (armBlossoms ((B_T, B_E, w_T, w_S) :: rest)).reverse ++ [start] =
        (armBlossoms rest).reverse ++ [B_E, B_T, start] := by
      simp [List.append_assoc]
    have hrev_eq' : ((armBlossoms rest).reverse ++ [B_E]) ++ [B_T, start] =
        (armBlossoms ((B_T, B_E, w_T, w_S) :: rest)).reverse ++ [start] := by
      simp [List.append_assoc]
    refine ⟨?_, ?_⟩
    · simp only [← hrev_eq']
      rw [List.getElem_append_left (by simp)]
      exact hfirst
    · intro k hk
      by_cases hlt : k < 2 * rest.length
      · have hge : (armRevEdges dflt ((B_T, B_E, w_T, w_S) :: rest))[k]'(by
            rw [armRevEdges_length]; exact hk) =
            (armRevEdges dflt rest)[k]'(by rw [armRevEdges_length]; exact hlt) := by
          simp only [armRevEdges]
          exact List.getElem_append_left (by rw [armRevEdges_length]; exact hlt)
        have hc1 : (((armBlossoms ((B_T, B_E, w_T, w_S) :: rest)).reverse ++ [start])[k]'(by
            simp [armBlossoms_length]; omega)) =
            (((armBlossoms rest).reverse ++ [B_E])[k]'(by simp [armBlossoms_length]; omega)) := by
          simp only [← hrev_eq']
          exact List.getElem_append_left (by simp [armBlossoms_length]; omega)
        have hc2 : (((armBlossoms ((B_T, B_E, w_T, w_S) :: rest)).reverse ++ [start])[k + 1]'(by
            simp [armBlossoms_length]; omega)) =
            (((armBlossoms rest).reverse ++ [B_E])[k + 1]'(by
              simp [armBlossoms_length]; omega)) := by
          simp only [← hrev_eq']
          exact List.getElem_append_left (by simp [armBlossoms_length]; omega)
        dsimp only; rw [hge, hc1, hc2]
        exact hstep k hlt
      · by_cases hk1 : k = 2 * rest.length
        · have hge : (armRevEdges dflt ((B_T, B_E, w_T, w_S) :: rest))[k]'(by
              rw [armRevEdges_length]; exact hk) =
              (B_E.base dflt, B_T.base dflt) := by
            simp only [armRevEdges]
            rw [List.getElem_append_right (by rw [armRevEdges_length]; omega)]
            simp [armRevEdges_length, hk1]
          have hc1 : (((armBlossoms ((B_T, B_E, w_T, w_S) :: rest)).reverse ++ [start])[k]'(by
              simp [armBlossoms_length]; omega)) = B_E := by
            simp only [hrev_eq]
            rw [List.getElem_append_right (by simp [armBlossoms_length]; omega)]
            simp [armBlossoms_length, hk1]
          have hc2 : (((armBlossoms ((B_T, B_E, w_T, w_S) :: rest)).reverse ++ [start])[k + 1]'(by
              simp [armBlossoms_length]; omega)) = B_T := by
            simp only [hrev_eq]
            rw [List.getElem_append_right (by simp [armBlossoms_length]; omega)]
            simp [armBlossoms_length, hk1]
          dsimp only; rw [hge, hc1, hc2]
          exact ⟨BlossomTree.base_mem_verts (hv.core.rootsValid B_E hBE),
            BlossomTree.base_mem_verts (hv.core.rootsValid B_T hBT),
            hv.core.matchedTight _ _ hmat, fun _ => ⟨rfl, rfl, hmat⟩⟩
        · have hk2 : k = 2 * rest.length + 1 := by simp at hk; omega
          have hge : (armRevEdges dflt ((B_T, B_E, w_T, w_S) :: rest))[k]'(by
              rw [armRevEdges_length]; exact hk) = (w_T, w_S) := by
            simp only [armRevEdges]
            rw [List.getElem_append_right (by rw [armRevEdges_length]; omega)]
            simp [armRevEdges_length, hk2]
          have hc1 : (((armBlossoms ((B_T, B_E, w_T, w_S) :: rest)).reverse ++ [start])[k]'(by
              simp [armBlossoms_length]; omega)) = B_T := by
            simp only [hrev_eq]
            rw [List.getElem_append_right (by simp [armBlossoms_length]; omega)]
            simp [armBlossoms_length, hk2]
          have hc2 : (((armBlossoms ((B_T, B_E, w_T, w_S) :: rest)).reverse ++ [start])[k + 1]'(by
              simp [armBlossoms_length]; omega)) = start := by
            simp only [hrev_eq]
            rw [List.getElem_append_right (by simp [armBlossoms_length]; omega)]
            have hsub2 : k + 1 - (armBlossoms rest).reverse.length = 2 := by
              simp [armBlossoms_length]; omega
            simp only [hsub2]; rfl
          dsimp only; rw [hge, hc1, hc2]
          exact ⟨hwT, hwS, htight, fun h => by omega⟩

/-- Full specification of `shrinkOp`: preserves `ForestValid` and `exposedPosCount`, and strictly
decreases `stagePotential` by at least `2`. -/
theorem shrinkOp_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) {u₁ u₂ : Fin N}
    (hev₁ : vertexLabel dflt st u₁ = .even) (hev₂ : vertexLabel dflt st u₂ = .even)
    (hne_r : (rootOf st.roots u₁).base dflt ≠ (rootOf st.roots u₂).base dflt)
    (hsame : (extractAltPath dflt st (rootOf st.roots u₁)).first =
      (extractAltPath dflt st (rootOf st.roots u₂)).first)
    (htight : G.w u₁ u₂ = edgeDual st.y (BlossomTree.forestOddDuals st.roots) u₁ u₂) :
    let st' := shrinkOp dflt st u₁ u₂
    ForestValid G dflt st' ∧
    exposedPosCount st'.mate st'.y = exposedPosCount st.mate st.y ∧
    stagePotential dflt st' + 2 ≤ stagePotential dflt st := by
  unfold shrinkOp; dsimp only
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
  have hp_ne : p₁.last ≠ p₂.last := fun h => hne_r (by rw [← hp1_last, ← hp2_last, h])
  have hlca := lcaSplit_spec hv hp1_val hp2_val hsame hp_ne
  generalize hspl : lcaSplit dflt st p₁ p₂ = spl at hlca ⊢
  rcases spl with ⟨L, a₁, a₂⟩
  obtain ⟨hL_mem, hL_ev, ha1, ha2, hne1, hne2, hdisj12, hnonempty⟩ := hlca
  rw [hp1_last] at ha1; rw [hp2_last] at ha2
  set cs := L :: (armBlossoms a₁ ++ (armBlossoms a₂).reverse)
  set es := armFwdEdges dflt a₁ ++ [(u₁, u₂)] ++ armRevEdges dflt a₂
  set B_new := BlossomTree.node cs es 0
  set bases := cs.map (BlossomTree.base dflt)
  set rest_roots := st.roots.filter fun B => !bases.contains (B.base dflt)
  set roots' := B_new :: rest_roots
  -- Lengths and Nodup of `cs`.
  have hlen_cs : cs.length = 2 * a₁.length + 2 * a₂.length + 1 := by
    simp [cs, armBlossoms_length]
  have hlen_es : es.length = cs.length := by
    simp [es, hlen_cs, armFwdEdges_length, armRevEdges_length]; omega
  have hlen3 : 3 ≤ cs.length := by
    rcases hnonempty with h1 | h2
    · have : 0 < a₁.length := List.length_pos_of_ne_nil h1; omega
    · have : 0 < a₂.length := List.length_pos_of_ne_nil h2; omega
  have hodd_cs : Odd cs.length := ⟨a₁.length + a₂.length, by omega⟩
  have hcs_sub : ∀ c ∈ cs, c ∈ st.roots := by
    intro c hc
    simp only [cs, List.mem_cons, List.mem_append, List.mem_reverse] at hc
    rcases hc with rfl | h1 | h2
    · exact hL_mem
    · exact mem_roots_of_mem_armBlossoms ha1 c h1
    · exact mem_roots_of_mem_armBlossoms ha2 c h2
  have hcs_nodup : cs.Nodup := by
    simp only [cs, List.nodup_cons, List.mem_append, List.mem_reverse, not_or, List.nodup_append]
    exact ⟨⟨fun h => hne1 L h rfl, fun h => hne2 L h rfl⟩,
      nodup_armBlossoms ha1, List.nodup_reverse.mpr (nodup_armBlossoms ha2),
      fun x hx y hy hEq => hdisj12 x hx (hEq ▸ hy)⟩
  -- Odd-set dual permutation: `(B_new.verts, 0) :: forestOddDuals st.roots` ~ `roots'`.
  have hperm_roots : st.roots.Perm (cs ++ rest_roots) :=
    perm_subset_append_filter hv.core.roots_nodup hcs_nodup hcs_sub
      (fun X hX Y hY hb => hv.core.eq_of_base_eq hX hY hb)
  have hperm_duals :
      (BlossomTree.forestOddDuals roots').Perm
        ((B_new.verts, (0 : ℝ)) :: BlossomTree.forestOddDuals st.roots) := by
    rw [show roots' = B_new :: rest_roots from rfl, BlossomTree.forestOddDuals_cons]
    simp only [B_new, BlossomTree.oddDuals_node, List.cons_append]
    refine List.Perm.cons _ ?_
    change (BlossomTree.forestOddDuals cs ++ BlossomTree.forestOddDuals rest_roots).Perm _
    rw [← BlossomTree.forestOddDuals_append]
    exact BlossomTree.forestOddDuals_perm hperm_roots.symm
  have hedge_eq : ∀ u v : Fin N,
      edgeDual st.y (BlossomTree.forestOddDuals roots') u v =
        edgeDual st.y (BlossomTree.forestOddDuals st.roots) u v := fun u v => by
    rw [edgeDual_eq_of_perm hperm_duals u v, edgeDual_cons_zero]
  -- Cycle-edge validity, tightness, and odd-index matching for `B_new`.
  obtain ⟨hfwd_last, hfwd_edge⟩ := armFwd_spec hv a₁ L B₁ hL_mem ha1
  obtain ⟨hrev_first, hrev_edge⟩ := armRev_spec hv a₂ L B₂ hL_mem ha2
  have hcycle : ∀ (i : ℕ) (hi : i < cs.length) (he : i < es.length),
      (es[i]'he).1 ∈ (cs[i]'hi).verts ∧
      (es[i]'he).2 ∈ (cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega))).verts ∧
      G.w (es[i]'he).1 (es[i]'he).2 = edgeDual st.y (BlossomTree.forestOddDuals st.roots)
        (es[i]'he).1 (es[i]'he).2 ∧
      (i % 2 = 1 → (es[i]'he).1 = (cs[i]'hi).base dflt ∧
        (es[i]'he).2 = (cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega))).base dflt ∧
        st.mate (es[i]'he).1 = some (es[i]'he).2) := by
    intro i hi he
    have hcs_split : cs = (L :: armBlossoms a₁) ++ (armBlossoms a₂).reverse := rfl
    by_cases h1 : i < 2 * a₁.length
    · have hmod : (i + 1) % cs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have he_eq : es[i]'he = (armFwdEdges dflt a₁)[i]'(by rw [armFwdEdges_length]; exact h1) := by
        simp only [es, List.append_assoc]
        exact List.getElem_append_left (by rw [armFwdEdges_length]; exact h1)
      have hc1 : cs[i]'hi = (L :: armBlossoms a₁)[i]'(by simp [armBlossoms_length]; omega) := by
        simp only [hcs_split]
        exact List.getElem_append_left (by simp [armBlossoms_length]; omega)
      have hc2 : cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega)) =
          (L :: armBlossoms a₁)[i + 1]'(by simp [armBlossoms_length]; omega) := by
        have hlt1 : i + 1 < (L :: armBlossoms a₁).length := by simp [armBlossoms_length]; omega
        simp only [hmod]
        simp only [hcs_split]
        exact List.getElem_append_left hlt1
      rw [he_eq, hc1, hc2]
      exact hfwd_edge i h1
    · by_cases h2 : i = 2 * a₁.length
      · have he_eq : es[i]'he = (u₁, u₂) := by
          simp only [es, List.append_assoc]
          rw [List.getElem_append_right (by rw [armFwdEdges_length]; omega)]
          have h0 : i - (armFwdEdges dflt a₁).length = 0 := by rw [armFwdEdges_length]; omega
          simp only [h0, List.cons_append, List.getElem_cons_zero]
        have hc1 : cs[i]'hi = B₁ := by
          simp only [hcs_split]
          rw [List.getElem_append_left (by simp [armBlossoms_length]; omega)]
          simpa only [h2] using hfwd_last
        have hc2 : cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega)) = B₂ := by
          by_cases ha2_nil : a₂.length = 0
          · have hmod : (i + 1) % cs.length = 0 := by
              have : i + 1 = cs.length := by omega
              rw [this, Nat.mod_self]
            have ha2_eq : a₂ = [] := List.eq_nil_of_length_eq_zero ha2_nil
            have hLB2 : L = B₂ := by rw [ha2_eq] at ha2; exact ha2
            have hget0 : cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega)) = L := by
              simp only [hmod, cs, List.getElem_cons_zero]
            exact hget0.trans hLB2
          · have hmod : (i + 1) % cs.length = 2 * a₁.length + 1 := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hge1 : (L :: armBlossoms a₁).length ≤ 2 * a₁.length + 1 := by
              simp [armBlossoms_length]
            have hget1 : cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega)) =
                (armBlossoms a₂).reverse[0]'(by simp [armBlossoms_length]; omega) := by
              simp only [hmod]
              simp only [hcs_split]
              rw [List.getElem_append_right hge1]
              have hsub0 : 2 * a₁.length + 1 - (L :: armBlossoms a₁).length = 0 := by
                simp [armBlossoms_length]
              simp only [hsub0]
            rw [hget1]
            have hpos_rev : 0 < (armBlossoms a₂).reverse.length := by
              simp [armBlossoms_length]; omega
            have h0_rev := List.getElem_append_left (as := (armBlossoms a₂).reverse) (bs := [L])
              hpos_rev (h' := by simp)
            rw [← h0_rev]; exact hrev_first
        rw [he_eq, hc1, hc2]
        exact ⟨hu1_mem, hu2_mem, htight, fun hodd => by omega⟩
      · set k := i - (2 * a₁.length + 1)
        have hk_def : k = i - (2 * a₁.length + 1) := rfl
        have hk : k < 2 * a₂.length := by omega
        have hk_par : i % 2 = 1 ↔ k % 2 = 0 := by omega
        have he_eq : es[i]'he =
            (armRevEdges dflt a₂)[k]'(by rw [armRevEdges_length]; exact hk) := by
          simp only [es]
          rw [List.getElem_append_right (by simp [armFwdEdges_length]; omega)]
          have : i - (armFwdEdges dflt a₁ ++ [(u₁, u₂)]).length = k := by
            simp [armFwdEdges_length]; omega
          simp only [this]
        have hc1 : cs[i]'hi = ((armBlossoms a₂).reverse ++ [L])[k]'(by
            simp [armBlossoms_length]; omega) := by
          rw [List.getElem_append_left (by simp [armBlossoms_length]; omega)]
          simp only [hcs_split]
          rw [List.getElem_append_right (by simp [armBlossoms_length]; omega)]
          congr 1; simp [armBlossoms_length]; omega
        have hc2 : cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega)) =
            ((armBlossoms a₂).reverse ++ [L])[k + 1]'(by simp [armBlossoms_length]; omega) := by
          by_cases hlast : i + 1 = cs.length
          · have hmod : (i + 1) % cs.length = 0 := by rw [hlast, Nat.mod_self]
            have hget0 : cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega)) = L := by
              simp only [hmod, cs, List.getElem_cons_zero]
            rw [hget0, List.getElem_append_right (by simp [armBlossoms_length]; omega)]
            have h0 : k + 1 - (armBlossoms a₂).reverse.length = 0 := by
              simp [armBlossoms_length]; omega
            simp only [h0, List.getElem_cons_zero]
          · have hmod : (i + 1) % cs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
            have hget1 : cs[(i + 1) % cs.length]'(Nat.mod_lt _ (by omega)) =
                (armBlossoms a₂).reverse[k + 1]'(by simp [armBlossoms_length]; omega) := by
              simp only [hmod]
              simp only [hcs_split]
              rw [List.getElem_append_right (by simp [armBlossoms_length]; omega)]
              congr 1; simp [armBlossoms_length]; omega
            rw [hget1, List.getElem_append_left (by simp [armBlossoms_length]; omega)]
        rw [he_eq, hc1, hc2]
        obtain ⟨h1', h2', h3', h4'⟩ := hrev_edge k hk
        exact ⟨h1', h2', h3', fun hodd => h4' (hk_par.mp hodd)⟩
  -- Build `B_new.Valid`, `B_new.Matches`, `B_new.Tight`.
  have hBnew_val : B_new.Valid := by
    rw [show B_new = .node cs es 0 from rfl, BlossomTree.valid_node_iff]
    refine ⟨hodd_cs, hlen3, hlen_es, le_rfl, fun c hc => hv.core.rootsValid c (hcs_sub c hc),
      fun i j hi hj hne => ?_, fun i hi he => ⟨(hcycle i hi he).1, (hcycle i hi he).2.1⟩⟩
    have hc_ne : cs[i]'hi ≠ cs[j]'hj := fun hEq =>
      hne (by
        have hinj := List.nodup_iff_injective_getElem.mp hcs_nodup
        exact congrArg Fin.val (hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hEq))
    exact hv.core.disjoint_of_ne (hcs_sub _ (List.getElem_mem hi))
      (hcs_sub _ (List.getElem_mem hj)) hc_ne
  have hBnew_mat : B_new.Matches st.mate dflt := by
    rw [show B_new = .node cs es 0 from rfl, BlossomTree.matches_node_iff]
    exact ⟨fun c hc => hv.core.rootsMatches c (hcs_sub c hc),
      fun i hi he hodd => (hcycle i hi he).2.2.2 hodd⟩
  have hBnew_tight : B_new.Tight G st.y (BlossomTree.forestOddDuals roots') := by
    apply tight_of_edgeDual_eq (fun u v => (hedge_eq u v).symm)
    rw [show B_new = .node cs es 0 from rfl, BlossomTree.tight_node_iff]
    refine ⟨fun c hc => hv.core.rootsTight c (hcs_sub c hc), fun e he => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact (hcycle i (by omega) hi).2.2.1
  -- Membership characterization of `rest_roots`.
  have hrest_iff : ∀ B, B ∈ rest_roots ↔ B ∈ st.roots ∧ B ∉ cs := by
    intro B
    rw [List.mem_filter]
    constructor
    · rintro ⟨hBr, hf⟩
      refine ⟨hBr, fun hBc => ?_⟩
      have hc : bases.contains (B.base dflt) = true :=
        List.contains_iff_mem.mpr (List.mem_map.mpr ⟨B, hBc, rfl⟩)
      rw [hc] at hf; cases hf
    · rintro ⟨hBr, hBnc⟩
      refine ⟨hBr, ?_⟩
      cases hc : bases.contains (B.base dflt) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨C, hCc, hCb⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
        exact hBnc (hv.core.eq_of_base_eq (hcs_sub C hCc) hBr hCb ▸ hCc)
  -- Build `CoreValid` for `roots'`.
  have hcore' : CoreValid G dflt st.mate st.y roots' := by
    refine
      { matching := hv.core.matching
        dualFeasible := ?_
        matchedTight := fun u v huv => by rw [hedge_eq u v]; exact hv.core.matchedTight u v huv
        rootsValid := fun B hB => by
          rcases List.mem_cons.mp hB with rfl | hr
          · exact hBnew_val
          · exact hv.core.rootsValid B ((hrest_iff B).mp hr).1
        rootsMatches := fun B hB => by
          rcases List.mem_cons.mp hB with rfl | hr
          · exact hBnew_mat
          · exact hv.core.rootsMatches B ((hrest_iff B).mp hr).1
        rootsTight := fun B hB => by
          rcases List.mem_cons.mp hB with rfl | hr
          · exact hBnew_tight
          · exact tight_of_edgeDual_eq (fun u v => (hedge_eq u v).symm)
              (hv.core.rootsTight B ((hrest_iff B).mp hr).1)
        rootsDisj := ?_
        rootsCover := ?_ }
    · refine ⟨hv.core.dualFeasible.1, ?_, fun u v hne => by
        rw [hedge_eq u v]; exact hv.core.dualFeasible.2.2 u v hne⟩
      intro bz hbz
      rcases List.mem_cons.mp (hperm_duals.mem_iff.mp hbz) with rfl | hrest
      · exact ⟨BlossomTree.odd_card_verts hBnew_val,
          BlossomTree.three_le_card_verts_node hBnew_val, le_rfl⟩
      · exact hv.core.dualFeasible.2.1 bz hrest
    · intro i j hi hj hne
      have hrest_nd : rest_roots.Nodup := hv.core.roots_nodup.filter _
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hne
        | succ j' =>
          simp only [roots', List.getElem_cons_zero, List.getElem_cons_succ]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨c, hcs_m, hxc⟩ := (BlossomTree.mem_verts_node_iff cs es 0 x).mp hx1
          obtain ⟨hBr, hBnc⟩ := (hrest_iff _).mp (List.getElem_mem (by simp [roots'] at hj; omega))
          exact hBnc (hv.core.eq_of_mem_verts (hcs_sub c hcs_m) hBr hxc hx2 ▸ hcs_m)
      | succ i' =>
        cases j with
        | zero =>
          simp only [roots', List.getElem_cons_zero, List.getElem_cons_succ]
          rw [Finset.disjoint_right]
          intro x hx1 hx2
          obtain ⟨c, hcs_m, hxc⟩ := (BlossomTree.mem_verts_node_iff cs es 0 x).mp hx1
          obtain ⟨hBr, hBnc⟩ := (hrest_iff _).mp (List.getElem_mem (by simp [roots'] at hi; omega))
          exact hBnc (hv.core.eq_of_mem_verts (hcs_sub c hcs_m) hBr hxc hx2 ▸ hcs_m)
        | succ j' =>
          simp only [roots', List.getElem_cons_succ]
          have hi' : i' < rest_roots.length := by simp [roots'] at hi; omega
          have hj' : j' < rest_roots.length := by simp [roots'] at hj; omega
          have hne_r' : rest_roots[i']'hi' ≠ rest_roots[j']'hj' := fun hEq => by
            have hinj := List.nodup_iff_injective_getElem.mp hrest_nd
            have h1 : i' = j' := congrArg Fin.val (hinj (a₁ := ⟨i', hi'⟩) (a₂ := ⟨j', hj'⟩) hEq)
            omega
          exact hv.core.disjoint_of_ne ((hrest_iff _).mp (List.getElem_mem hi')).1
            ((hrest_iff _).mp (List.getElem_mem hj')).1 hne_r'
    · intro u
      obtain ⟨B, hBr, huB⟩ := hv.core.rootsCover u
      by_cases hBc : B ∈ cs
      · exact ⟨B_new, List.mem_cons_self,
          (BlossomTree.mem_verts_node_iff cs es 0 u).mpr ⟨B, hBc, huB⟩⟩
      · exact ⟨B, List.mem_cons_of_mem B_new ((hrest_iff B).mpr ⟨hBr, hBc⟩), huB⟩
  -- Key helper: every `.odd` blossom in `cs` has its matched `.even` partner ALSO in `cs`!
  have hodd_in_cs_matched_in_cs : ∀ B_T ∈ cs, st.lbl (B_T.base dflt) = .odd →
      ∀ B_E ∈ st.roots, st.mate (B_E.base dflt) = some (B_T.base dflt) → B_E ∈ cs := by
    have harm_match : ∀ {start target : BlossomTree N} {arm : List (ArmStep N)},
        ValidArm G dflt st start arm target →
        ∀ B_T ∈ armBlossoms arm, st.lbl (B_T.base dflt) = .odd →
          ∀ B_E ∈ st.roots, st.mate (B_E.base dflt) = some (B_T.base dflt) →
            B_E ∈ armBlossoms arm := by
      intro start target arm
      induction arm generalizing start with
      | nil => intro _ _ h; cases h
      | cons s rest ih =>
        rcases s with ⟨bt, be, _, _⟩
        intro harm B_T hBT hodd B_E hBE hmat
        simp only [armBlossoms_cons, List.mem_cons] at hBT ⊢
        rcases hBT with rfl | rfl | hr
        · have h1 := (hv.core.matching _ _ hmat).2
          have h2 := (hv.core.matching _ _ harm.2.2.2.2.2.2.2.2.2.1).2
          rw [h1] at h2
          exact Or.inr (Or.inl (hv.core.eq_of_base_eq hBE harm.2.1 (Option.some.inj h2)))
        · rw [harm.2.2.2.1] at hodd; cases hodd
        · exact Or.inr (Or.inr (ih harm.2.2.2.2.2.2.2.2.2.2 B_T hr hodd B_E hBE hmat))
    intro B_T hBT hodd B_E hBE hmat
    simp only [cs, List.mem_cons, List.mem_append, List.mem_reverse] at hBT ⊢
    rcases hBT with rfl | h1 | h2
    · rw [hL_ev] at hodd; cases hodd
    · exact Or.inr (Or.inl (harm_match ha1 B_T h1 hodd B_E hBE hmat))
    · exact Or.inr (Or.inr (harm_match ha2 B_T h2 hodd B_E hBE hmat))
  -- Key helper: every `.free` blossom is NOT in `cs`!
  have hfree_not_cs : ∀ B ∈ cs, st.lbl (B.base dflt) ≠ .free := by
    have harm_nf : ∀ {start target : BlossomTree N} {arm : List (ArmStep N)},
        ValidArm G dflt st start arm target →
        ∀ X ∈ armBlossoms arm, st.lbl (X.base dflt) ≠ .free := by
      intro start target arm
      induction arm generalizing start with
      | nil => intro _ _ h; cases h
      | cons s rest ih =>
        rcases s with ⟨bt, be, _, _⟩
        intro harm X hX
        simp only [armBlossoms_cons, List.mem_cons] at hX
        rcases hX with rfl | rfl | hr
        · rw [harm.2.2.1]; decide
        · rw [harm.2.2.2.1]; decide
        · exact ih harm.2.2.2.2.2.2.2.2.2.2 X hr
    intro B hB
    simp only [cs, List.mem_cons, List.mem_append, List.mem_reverse] at hB
    rcases hB with rfl | h1 | h2
    · rw [hL_ev]; decide
    · exact harm_nf ha1 B h1
    · exact harm_nf ha2 B h2
  -- Key helper: every blossom in `cs` has depth `≥ st.depth (L.base dflt)`.
  have hcs_depth_ge : ∀ B ∈ cs, st.depth (L.base dflt) ≤ st.depth (B.base dflt) := by
    intro B hB
    simp only [cs, List.mem_cons, List.mem_append, List.mem_reverse] at hB
    rcases hB with rfl | h1 | h2
    · exact le_rfl
    · exact le_of_lt (depth_gt_of_mem_armBlossoms ha1 B h1)
    · exact le_of_lt (depth_gt_of_mem_armBlossoms ha2 B h2)
  set st' : BlossomState N :=
    { mate := st.mate, y := st.y, roots := roots', lbl := st.lbl,
      parentEdge := st.parentEdge, depth := st.depth }
  have hBnew_base : B_new.base dflt = L.base dflt := rfl
  have hv' : ForestValid G dflt st' := by
    refine { core := hcore', evenSpec := ?_, oddSpec := ?_, freeSpec := ?_ }
    · intro B hB hlbl
      rcases List.mem_cons.mp hB with rfl | hr
      · rw [hBnew_base] at hlbl ⊢
        rcases hv.evenSpec L hL_mem hlbl with ⟨hnone, hd0⟩ | ⟨B_T, hBT, hBT_odd, hmat, hdep⟩
        · exact Or.inl ⟨hnone, hd0⟩
        · have hBT_nc : B_T ∉ cs := fun hmem => by
            have := hcs_depth_ge B_T hmem; omega
          exact Or.inr ⟨B_T, List.mem_cons_of_mem B_new ((hrest_iff B_T).mpr ⟨hBT, hBT_nc⟩),
            hBT_odd, hmat, hdep⟩
      · obtain ⟨hBr, hBnc⟩ := (hrest_iff B).mp hr
        rcases hv.evenSpec B hBr hlbl with ⟨hnone, hd0⟩ | ⟨B_T, hBT, hBT_odd, hmat, hdep⟩
        · exact Or.inl ⟨hnone, hd0⟩
        · have hBT_nc : B_T ∉ cs := fun hmem =>
            hBnc (hodd_in_cs_matched_in_cs B_T hmem hBT_odd B hBr hmat)
          exact Or.inr ⟨B_T, List.mem_cons_of_mem B_new ((hrest_iff B_T).mpr ⟨hBT, hBT_nc⟩),
            hBT_odd, hmat, hdep⟩
    · intro B_T hBT hlbl
      rcases List.mem_cons.mp hBT with rfl | hr
      · dsimp only [st'] at hlbl; rw [hBnew_base, hL_ev] at hlbl; cases hlbl
      · obtain ⟨hBTr, hBTnc⟩ := (hrest_iff B_T).mp hr
        obtain ⟨⟨B_E, hBE, hBE_ev, hmat, hdep1⟩,
          ⟨B_S, w_T, w_S, hBS, hBS_ev, hpe, hwT, hwS, ht0, hdep2⟩⟩ := hv.oddSpec B_T hBTr hlbl
        refine ⟨?_, ?_⟩
        · by_cases hBEL : B_E = L
          · subst hBEL
            exact ⟨B_new, List.mem_cons_self, hBnew_base.symm ▸ hBE_ev, hBnew_base.symm ▸ hmat,
              hBnew_base.symm ▸ hdep1⟩
          · -- Notice `B_E ∉ cs` when `B_E ≠ L`!
            have hBE_not_cs : B_E ∉ cs := by
              intro hmem
              have hodd_par : ∀ {start target : BlossomTree N} {arm : List (ArmStep N)},
                  ValidArm G dflt st start arm target →
                  ∀ be ∈ armBlossoms arm, st.lbl (be.base dflt) = .even →
                    ∀ bt ∈ st.roots, st.mate (bt.base dflt) = some (be.base dflt) →
                      bt ∈ armBlossoms arm := by
                intro start target arm
                induction arm generalizing start with
                | nil => intro _ _ h; cases h
                | cons s rest ih =>
                  rcases s with ⟨bt0, be0, _, _⟩
                  intro harm be hbe hbev bt hbt hbm
                  simp only [armBlossoms_cons, List.mem_cons] at hbe ⊢
                  rcases hbe with rfl | rfl | hr'
                  · rw [harm.2.2.1] at hbev; cases hbev
                  · have h1 := (hv.core.matching _ _ hbm).2
                    rw [harm.2.2.2.2.2.2.2.2.2.1] at h1
                    exact Or.inl (hv.core.eq_of_base_eq hbt harm.1 (Option.some.inj h1).symm)
                  · exact Or.inr (Or.inr (ih harm.2.2.2.2.2.2.2.2.2.2 be hr' hbev bt hbt hbm))
              apply hBTnc
              simp only [cs, List.mem_cons, List.mem_append, List.mem_reverse] at hmem ⊢
              rcases hmem with rfl | h1 | h2
              · exact absurd rfl hBEL
              · exact Or.inr (Or.inl (hodd_par ha1 B_E h1 hBE_ev B_T hBTr hmat))
              · exact Or.inr (Or.inr (hodd_par ha2 B_E h2 hBE_ev B_T hBTr hmat))
            exact ⟨B_E, List.mem_cons_of_mem B_new ((hrest_iff B_E).mpr ⟨hBE, hBE_not_cs⟩),
              hBE_ev, hmat, hdep1⟩
        · by_cases hBS_c : B_S ∈ cs
          · exact ⟨B_new, w_T, w_S, List.mem_cons_self, hBnew_base.symm ▸ hL_ev, hpe, hwT,
              (BlossomTree.mem_verts_node_iff cs es 0 w_S).mpr ⟨B_S, hBS_c, hwS⟩,
              by rw [hedge_eq w_T w_S]; exact ht0,
              lt_of_le_of_lt (hcs_depth_ge B_S hBS_c) hdep2⟩
          · exact ⟨B_S, w_T, w_S, List.mem_cons_of_mem B_new ((hrest_iff B_S).mpr ⟨hBS, hBS_c⟩),
              hBS_ev, hpe, hwT, hwS, by rw [hedge_eq w_T w_S]; exact ht0, hdep2⟩
    · intro B_F hBF hlbl
      rcases List.mem_cons.mp hBF with rfl | hr
      · dsimp only [st'] at hlbl; rw [hBnew_base, hL_ev] at hlbl; cases hlbl
      · obtain ⟨hBFr, _⟩ := (hrest_iff B_F).mp hr
        rcases hv.freeSpec B_F hBFr hlbl with ⟨hnone, hy0⟩ | ⟨B_F', hBF', hBF'_free, hmat⟩
        · exact Or.inl ⟨hnone, hy0⟩
        · have hBF'_nc : B_F' ∉ cs := fun hmem => hfree_not_cs B_F' hmem hBF'_free
          exact Or.inr ⟨B_F', List.mem_cons_of_mem B_new ((hrest_iff B_F').mpr ⟨hBF', hBF'_nc⟩),
            hBF'_free, hmat⟩
  refine ⟨hv', rfl, ?_⟩
  -- Potential strictly drops by at least `2`: at least one `.odd` blossom in `cs` enters `sVerts`,
  -- and `nonEvenNodes` does not increase.
  obtain ⟨B_T0, hBT0_cs, hBT0_odd⟩ : ∃ B_T0 ∈ cs, st.lbl (B_T0.base dflt) = .odd := by
    rcases hnonempty with h1 | h2
    · cases ha1_eq : a₁ with
      | nil => exact absurd ha1_eq h1
      | cons s r =>
        rcases s with ⟨bt, be, wt, ws⟩
        rw [ha1_eq] at ha1
        exact ⟨bt, by simp [cs, ha1_eq], ha1.2.2.1⟩
    · cases ha2_eq : a₂ with
      | nil => exact absurd ha2_eq h2
      | cons s r =>
        rcases s with ⟨bt, be, wt, ws⟩
        rw [ha2_eq] at ha2
        exact ⟨bt, by simp [cs, ha2_eq], ha2.2.2.1⟩
  have hs_sub : sVerts dflt st ⊂ sVerts dflt st' := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [mem_sVerts_iff] at hx ⊢
      obtain ⟨B, hBr, hxB⟩ := hv.core.rootsCover x
      rw [hv.vertexLabel_eq hBr hxB] at hx
      by_cases hBc : B ∈ cs
      · rw [hv'.vertexLabel_eq (B := B_new) List.mem_cons_self
          ((BlossomTree.mem_verts_node_iff cs es 0 x).mpr ⟨B, hBc, hxB⟩)]
        exact hL_ev
      · rw [hv'.vertexLabel_eq (B := B) (List.mem_cons_of_mem B_new ((hrest_iff B).mpr ⟨hBr, hBc⟩))
          hxB]
        exact hx
    · intro hEq
      have hBT0_base := BlossomTree.base_mem_verts (dflt := dflt)
        (hv.core.rootsValid B_T0 (hcs_sub B_T0 hBT0_cs))
      have hmem' : B_T0.base dflt ∈ sVerts dflt st' := by
        rw [mem_sVerts_iff, hv'.vertexLabel_eq (B := B_new) List.mem_cons_self
          ((BlossomTree.mem_verts_node_iff cs es 0 _).mpr ⟨B_T0, hBT0_cs, hBT0_base⟩)]
        exact hL_ev
      have hmem : B_T0.base dflt ∈ sVerts dflt st := hEq ▸ hmem'
      rw [mem_sVerts_iff, hv.vertexLabel_eq (hcs_sub B_T0 hBT0_cs) hBT0_base, hBT0_odd] at hmem
      cases hmem
  have hs_lt : (sVerts dflt st).card < (sVerts dflt st').card := Finset.card_lt_card hs_sub
  have hnon_le : nonEvenNodes dflt st' ≤ nonEvenNodes dflt st :=
    nonEvenNodes_le_of_shrink_perm rfl hperm_roots (by rw [hBnew_base]; exact hL_ev)
      (fun _ _ => rfl)
  exact stagePotential_add_two_le_of_sVerts_lt hs_lt hnon_le

/-! ### Structural operation 7: `Expand` -/

/-- Find the index of the first tree in `cs` whose base equals `x`. -/
@[expose] def findBaseIdx {N : ℕ} (dflt : Fin N) (x : Fin N) : List (BlossomTree N) → Option ℕ
  | [] => none
  | c :: rest =>
    if c.base dflt = x then some 0 else (findBaseIdx dflt x rest).map (· + 1)

/-- `findBaseIdx` returns `none` on the empty list. -/
@[simp] theorem findBaseIdx_nil {N : ℕ} (dflt : Fin N) (x : Fin N) :
    findBaseIdx dflt x [] = none := rfl

/-- Step equation for `findBaseIdx` on a cons list. -/
@[simp] theorem findBaseIdx_cons {N : ℕ} (dflt : Fin N) (x : Fin N)
    (c : BlossomTree N) (rest : List (BlossomTree N)) :
    findBaseIdx dflt x (c :: rest) =
      if c.base dflt = x then some 0 else (findBaseIdx dflt x rest).map (· + 1) := rfl

/-- Specification of `findBaseIdx` on a list of pairwise base-distinct blossoms. -/
private theorem findBaseIdx_spec {N : ℕ} {dflt : Fin N} {x : Fin N} :
    ∀ {cs : List (BlossomTree N)},
      (∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
        (cs[i]'hi).base dflt ≠ (cs[j]'hj).base dflt) →
      (∀ (j : ℕ) (hj : j < cs.length), (cs[j]'hj).base dflt = x →
        findBaseIdx dflt x cs = some j) ∧
      ((∀ c ∈ cs, c.base dflt ≠ x) → findBaseIdx dflt x cs = none) := by
  intro cs
  induction cs with
  | nil => intro _; exact ⟨fun _ hj => by simp at hj, fun _ => rfl⟩
  | cons c rest ih =>
    intro hinj
    have hinj_r : ∀ (i j : ℕ) (hi : i < rest.length) (hj : j < rest.length), i ≠ j →
        (rest[i]'hi).base dflt ≠ (rest[j]'hj).base dflt := fun i j hi hj hne =>
      hinj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
    obtain ⟨ih_some, ih_none⟩ := ih hinj_r
    refine ⟨fun j hj hbx => ?_, fun hnone => ?_⟩
    · cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hbx
        simp [findBaseIdx, hbx]
      | succ j' =>
        simp only [List.getElem_cons_succ] at hbx
        have hcne : c.base dflt ≠ x := by
          rw [← hbx]
          exact hinj 0 (j' + 1) (by simp) hj (by omega)
        simp only [findBaseIdx, ite_eq_right hcne, ih_some j' (by simp at hj; omega) hbx,
          Option.map_some]
    · have hcne : c.base dflt ≠ x := hnone c List.mem_cons_self
      simp only [findBaseIdx, ite_eq_right hcne,
        ih_none (fun c' hc' => hnone c' (List.mem_cons_of_mem c hc')), Option.map_none]

/-- Expand a zero-dual `.odd` top-level `node` blossom `B_T` into its children along the even
cycle path from its entry child (containing `w_T`) to its base child `cs[0]`, preserving
`ForestValid` and `exposedPosCount` while decreasing `stagePotential` by at least `1`. -/
@[expose] def expandOp {N : ℕ} (dflt : Fin N) (st : BlossomState N)
    (B_T : BlossomTree N) : BlossomState N :=
  match B_T, st.parentEdge (B_T.base dflt) with
  | .node cs₀ _es₀ _, some (w_T, w_S) =>
    let idx := BlossomTree.findChildIdx w_T cs₀
    let B₁ := if idx % 2 = 1 then B_T.reverseNode else B_T
    let twoR := if idx % 2 = 1 then cs₀.length - idx else idx
    match B₁ with
    | .node cs es _ =>
      let d := st.depth (B_T.base dflt)
      let rest_roots := st.roots.filter fun B => B.base dflt != B_T.base dflt
      { mate := st.mate
        y := st.y
        roots := cs ++ rest_roots
        lbl := fun x =>
          match findBaseIdx dflt x cs with
          | some j => if j ≤ twoR then (if j % 2 = 0 then .odd else .even) else .free
          | none => st.lbl x
        parentEdge := fun x =>
          match findBaseIdx dflt x cs with
          | some j =>
            if j ≤ twoR ∧ j % 2 = 0 then
              if j = twoR then some (w_T, w_S) else es[j]?
            else none
          | none => st.parentEdge x
        depth := fun x =>
          match findBaseIdx dflt x cs with
          | some j => if j ≤ twoR then d + (twoR - j) else 0
          | none => if d < st.depth x then st.depth x + twoR else st.depth x }
    | .leaf _ => st
  | _, _ => st

/-- Explicit formula for `expandOp` on a `node` blossom with known parent edge and orientation. -/
theorem expandOp_eq_of_node {N : ℕ} {dflt : Fin N} {st : BlossomState N}
    {B_T : BlossomTree N} {cs₀ cs : List (BlossomTree N)}
    {es₀ es : List (Fin N × Fin N)} {z z' : ℝ} {w_T w_S : Fin N}
    (hBT_eq : B_T = .node cs₀ es₀ z)
    (hpe : st.parentEdge (B_T.base dflt) = some (w_T, w_S))
    (hB1 : (if BlossomTree.findChildIdx w_T cs₀ % 2 = 1 then B_T.reverseNode else B_T) =
      .node cs es z') :
    let idx := BlossomTree.findChildIdx w_T cs₀
    let twoR := if idx % 2 = 1 then cs₀.length - idx else idx
    let d := st.depth (B_T.base dflt)
    let rest_roots := st.roots.filter fun B => B.base dflt != B_T.base dflt
    expandOp dflt st B_T =
      { mate := st.mate
        y := st.y
        roots := cs ++ rest_roots
        lbl := fun x =>
          match findBaseIdx dflt x cs with
          | some j => if j ≤ twoR then (if j % 2 = 0 then .odd else .even) else .free
          | none => st.lbl x
        parentEdge := fun x =>
          match findBaseIdx dflt x cs with
          | some j =>
            if j ≤ twoR ∧ j % 2 = 0 then
              if j = twoR then some (w_T, w_S) else es[j]?
            else none
          | none => st.parentEdge x
        depth := fun x =>
          match findBaseIdx dflt x cs with
          | some j => if j ≤ twoR then d + (twoR - j) else 0
          | none => if d < st.depth x then st.depth x + twoR else st.depth x } := by
  subst hBT_eq
  unfold expandOp
  rw [hpe]; dsimp only
  rw [hB1]

/-- Full specification of `expandOp`: preserves `ForestValid` and `exposedPosCount`, and strictly
decreases `stagePotential` by at least `1`. -/
theorem expandOp_spec {N : ℕ} {G : WeightedGraph N} {dflt : Fin N} {st : BlossomState N}
    (hv : ForestValid G dflt st) {B_T : BlossomTree N}
    (hBT_mem : B_T ∈ st.roots) (hBT_odd : st.lbl (B_T.base dflt) = .odd)
    {cs₀ : List (BlossomTree N)} {es₀ : List (Fin N × Fin N)}
    (hBT_eq : B_T = .node cs₀ es₀ 0) :
    let st' := expandOp dflt st B_T
    ForestValid G dflt st' ∧
    exposedPosCount st'.mate st'.y = exposedPosCount st.mate st.y ∧
    stagePotential dflt st' + 1 ≤ stagePotential dflt st := by
  obtain ⟨⟨B_E, hBE_mem, hBE_ev, hBT_mat, hdep_BE⟩,
    ⟨B_S, w_T, w_S, hBS_mem, hBS_ev, hpe, hwT, hwS, htight_pe, hdep_BS⟩⟩ :=
    hv.oddSpec B_T hBT_mem hBT_odd
  have hBT_val : B_T.Valid := hv.core.rootsValid B_T hBT_mem
  have hBT_mat_in : B_T.Matches st.mate dflt := hv.core.rootsMatches B_T hBT_mem
  have hBT_tight : B_T.Tight G st.y (BlossomTree.forestOddDuals st.roots) :=
    hv.core.rootsTight B_T hBT_mem
  -- Orient `B_T` so `w_T` lies in an even-indexed child `cs[twoR]`.
  set idx := BlossomTree.findChildIdx w_T cs₀
  set B₁ := if idx % 2 = 1 then B_T.reverseNode else B_T
  set twoR := if idx % 2 = 1 then cs₀.length - idx else idx
  have hhex : ∃ c ∈ cs₀, w_T ∈ c.verts :=
    (BlossomTree.mem_verts_node_iff cs₀ es₀ 0 w_T).mp (hBT_eq ▸ hwT)
  obtain ⟨hidx_lt, hwT_idx⟩ := BlossomTree.findChildIdx_spec hhex
  have hB1 : B₁.verts = B_T.verts ∧ B₁.base dflt = B_T.base dflt ∧
      B₁.countNodes = B_T.countNodes ∧
      B₁.oddDuals.Perm B_T.oddDuals ∧ B₁.Valid ∧ B₁.Matches st.mate dflt ∧
      B₁.Tight G st.y (BlossomTree.forestOddDuals st.roots) ∧
      ∃ cs es, B₁ = .node cs es 0 ∧ cs.length = cs₀.length ∧
        twoR % 2 = 0 ∧ ∃ (htr : twoR < cs.length), w_T ∈ (cs[twoR]'htr).verts := by
    have hBT_val0 : (BlossomTree.node cs₀ es₀ 0).Valid := hBT_eq ▸ hBT_val
    rw [BlossomTree.valid_node_iff] at hBT_val0
    have hodd_L := hBT_val0.1
    by_cases hodd_i : idx % 2 = 1
    · have hB1_eq : B₁ = B_T.reverseNode := ite_eq_left hodd_i
      have htr_eq : twoR = cs₀.length - idx := ite_eq_left hodd_i
      rw [hB1_eq]
      obtain ⟨hv1, hb1, _, hd1, hvl1, hmt1, htt1⟩ :=
        BlossomTree.reverseNode_spec hv.core.matching hBT_val hBT_mat_in hBT_tight
      obtain ⟨c0, r0, hcs0⟩ : ∃ c0 r0, cs₀ = c0 :: r0 :=
        List.exists_cons_of_ne_nil (by intro h; simp [h] at hidx_lt)
      have hnode_eq : B_T.reverseNode =
          .node (c0 :: r0.reverse) (es₀.map Prod.swap).reverse 0 := by
        rw [hBT_eq, hcs0, BlossomTree.reverseNode_node_cons]
      have hcnt : B_T.reverseNode.countNodes = B_T.countNodes := by
        rw [hnode_eq, hBT_eq, hcs0, BlossomTree.countNodes_node, BlossomTree.countNodes_node]
        congr 1; simp [List.map_reverse, List.sum_reverse]
      have htr_ev : twoR % 2 = 0 := by obtain ⟨q, hq⟩ := hodd_L; omega
      have htr_lt : twoR < (c0 :: r0.reverse).length := by
        simp only [hcs0, List.length_cons, List.length_reverse] at hidx_lt htr_eq ⊢; omega
      refine ⟨hv1, hb1, hcnt, hd1, hvl1, hmt1, htt1,
        c0 :: r0.reverse, (es₀.map Prod.swap).reverse, hnode_eq, by simp [hcs0],
        htr_ev, htr_lt, ?_⟩
      have hidx_lt' : idx < (c0 :: r0).length := by rw [← hcs0]; exact hidx_lt
      have hidx_lt_r : idx < r0.length + 1 := by simpa only [List.length_cons] using hidx_lt'
      have htr_s : twoR = (r0.length - idx) + 1 := by
        rw [hcs0, List.length_cons] at htr_eq; omega
      have h1 : (c0 :: r0.reverse)[(r0.length - idx) + 1]'(by
          simp only [List.length_cons, List.length_reverse]; omega) =
          r0[idx - 1]'(by omega) := by
        rw [List.getElem_cons_succ, List.getElem_reverse]; congr 1; omega
      have h2 : (c0 :: r0)[idx]'hidx_lt' = r0[idx - 1]'(by omega) := by
        obtain ⟨i', hi'⟩ : ∃ i', idx = i' + 1 := ⟨idx - 1, by omega⟩
        simp [hi']
      have hget : (c0 :: r0.reverse)[twoR]'htr_lt = (c0 :: r0)[idx]'hidx_lt' := by
        simpa only [htr_s] using h1.trans h2.symm
      rw [hget]
      have hw' : w_T ∈ (cs₀[idx]'hidx_lt).verts := hwT_idx
      simpa only [hcs0] using hw'
    · have hB1_eq : B₁ = B_T := ite_eq_right hodd_i
      have htr_eq : twoR = idx := ite_eq_right hodd_i
      rw [hB1_eq]
      exact ⟨rfl, rfl, rfl, List.Perm.refl _, hBT_val, hBT_mat_in, hBT_tight,
        cs₀, es₀, hBT_eq, rfl, by omega, htr_eq.symm ▸ hidx_lt,
        by simpa only [htr_eq] using hwT_idx⟩
  obtain ⟨h1v, h1b, h1cnt, h1d, h1val, h1mat, h1t, cs, es, hB1_node, _, htr_ev, htr_lt, hwT_tr⟩ :=
    hB1
  set d := st.depth (B_T.base dflt)
  set rest_roots := st.roots.filter fun B => B.base dflt != B_T.base dflt
  set roots' := cs ++ rest_roots
  -- Unfold `expandOp` to the concrete state `st'`.
  have hexpand_eq := expandOp_eq_of_node hBT_eq hpe hB1_node
  dsimp only at hexpand_eq
  rw [hexpand_eq]
  set st' : BlossomState N :=
    { mate := st.mate
      y := st.y
      roots := roots'
      lbl := fun x =>
        match findBaseIdx dflt x cs with
        | some j => if j ≤ twoR then (if j % 2 = 0 then .odd else .even) else .free
        | none => st.lbl x
      parentEdge := fun x =>
        match findBaseIdx dflt x cs with
        | some j =>
          if j ≤ twoR ∧ j % 2 = 0 then
            if j = twoR then some (w_T, w_S) else es[j]?
          else none
        | none => st.parentEdge x
      depth := fun x =>
        match findBaseIdx dflt x cs with
        | some j => if j ≤ twoR then d + (twoR - j) else 0
        | none => if d < st.depth x then st.depth x + twoR else st.depth x }
  -- Unpack `B₁.Valid`, `B₁.Matches`, `B₁.Tight`.
  have h1val_u : (BlossomTree.node cs es 0).Valid := hB1_node ▸ h1val
  have h1mat_u : (BlossomTree.node cs es 0).Matches st.mate dflt := hB1_node ▸ h1mat
  have h1t_u : (BlossomTree.node cs es 0).Tight G st.y (BlossomTree.forestOddDuals st.roots) :=
    hB1_node ▸ h1t
  rw [BlossomTree.valid_node_iff] at h1val_u
  rcases h1val_u with ⟨hodd_cs, hlen3, helen, _, hcs_val, hcs_disj, hcs_ed⟩
  rw [BlossomTree.matches_node_iff] at h1mat_u
  rw [BlossomTree.tight_node_iff] at h1t_u
  have hcs_base_inj : ∀ (i j : ℕ) (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
      (cs[i]'hi).base dflt ≠ (cs[j]'hj).base dflt := fun i j hi hj hne hb =>
    Finset.disjoint_left.mp (hcs_disj i j hi hj hne)
      (BlossomTree.base_mem_verts (hcs_val _ (List.getElem_mem hi)))
      (hb ▸ BlossomTree.base_mem_verts (hcs_val _ (List.getElem_mem hj)))
  have hrest_iff : ∀ B, B ∈ rest_roots ↔ B ∈ st.roots ∧ B ≠ B_T := by
    intro B
    rw [List.mem_filter]
    constructor
    · rintro ⟨hBr, hne⟩; exact ⟨hBr, fun hEq => by subst hEq; simp at hne⟩
    · rintro ⟨hBr, hne⟩
      refine ⟨hBr, ?_⟩
      have hnb : B.base dflt ≠ B_T.base dflt := fun hb => hne (hv.core.eq_of_base_eq hBr hBT_mem hb)
      simp [hnb]
  have hcs_disj_rest : ∀ c ∈ cs, ∀ B ∈ rest_roots, Disjoint c.verts B.verts := by
    intro c hc B hB
    have hdis := hv.core.disjoint_of_ne hBT_mem ((hrest_iff B).mp hB).1 ((hrest_iff B).mp hB).2.symm
    rw [Finset.disjoint_left]
    intro x hxc hxB
    have hxBT : x ∈ B_T.verts :=
      h1v ▸ hB1_node.symm ▸ (BlossomTree.mem_verts_node_iff cs es 0 x).mpr ⟨c, hc, hxc⟩
    exact Finset.disjoint_left.mp hdis hxBT hxB
  have hrest_not_cs_base : ∀ B ∈ rest_roots, ∀ c ∈ cs, c.base dflt ≠ B.base dflt := by
    intro B hB c hc hEq
    exact Finset.disjoint_left.mp (hcs_disj_rest c hc B hB)
      (BlossomTree.base_mem_verts (hcs_val c hc))
      (hEq ▸ BlossomTree.base_mem_verts (hv.core.rootsValid B ((hrest_iff B).mp hB).1))
  -- Dual permutation: `(B₁.verts, 0) :: forestOddDuals roots'` ~ `forestOddDuals st.roots`.
  have hperm_roots : st.roots.Perm (B_T :: rest_roots) := by
    have hnd_rhs : (B_T :: rest_roots).Nodup :=
      List.nodup_cons.mpr ⟨fun h => ((hrest_iff B_T).mp h).2 rfl, hv.core.roots_nodup.filter _⟩
    rw [List.perm_ext_iff_of_nodup hv.core.roots_nodup hnd_rhs]
    intro B; rw [List.mem_cons, hrest_iff]
    by_cases hEq : B = B_T
    · subst hEq; simp [hBT_mem]
    · simp [hEq]
  have hperm_duals :
      ((B₁.verts, (0 : ℝ)) :: BlossomTree.forestOddDuals roots').Perm
        (BlossomTree.forestOddDuals st.roots) := by
    have h1 : (BlossomTree.forestOddDuals st.roots).Perm
        (B_T.oddDuals ++ BlossomTree.forestOddDuals rest_roots) := by
      rw [← BlossomTree.forestOddDuals_cons]
      exact BlossomTree.forestOddDuals_perm hperm_roots
    have h2 : B₁.oddDuals = (B₁.verts, (0 : ℝ)) :: cs.flatMap BlossomTree.oddDuals := by
      rw [hB1_node, BlossomTree.oddDuals_node]
    have h3 : ((B₁.verts, (0 : ℝ)) :: BlossomTree.forestOddDuals roots').Perm
        (B₁.oddDuals ++ BlossomTree.forestOddDuals rest_roots) := by
      rw [h2, List.cons_append, show roots' = cs ++ rest_roots from rfl,
        BlossomTree.forestOddDuals_append]
      exact List.Perm.refl _
    exact h3.trans ((h1d.append (List.Perm.refl _)).trans h1.symm)
  have hedge_eq : ∀ u v : Fin N,
      edgeDual st.y (BlossomTree.forestOddDuals roots') u v =
        edgeDual st.y (BlossomTree.forestOddDuals st.roots) u v := fun u v => by
    rw [← edgeDual_cons_zero st.y B₁.verts, edgeDual_eq_of_perm hperm_duals u v]
  -- Build `CoreValid` for `st'`.
  have hcore' : CoreValid G dflt st.mate st.y roots' := by
    refine
      { matching := hv.core.matching
        dualFeasible := ?_
        matchedTight := fun u v huv => by rw [hedge_eq u v]; exact hv.core.matchedTight u v huv
        rootsValid := fun B hB => by
          rcases List.mem_append.mp hB with hc | hr
          · exact hcs_val B hc
          · exact hv.core.rootsValid B ((hrest_iff B).mp hr).1
        rootsMatches := fun B hB => by
          rcases List.mem_append.mp hB with hc | hr
          · exact h1mat_u.1 B hc
          · exact hv.core.rootsMatches B ((hrest_iff B).mp hr).1
        rootsTight := fun B hB => by
          apply tight_of_edgeDual_eq (fun u v => (hedge_eq u v).symm)
          rcases List.mem_append.mp hB with hc | hr
          · exact h1t_u.1 B hc
          · exact hv.core.rootsTight B ((hrest_iff B).mp hr).1
        rootsDisj := ?_
        rootsCover := ?_ }
    · refine ⟨hv.core.dualFeasible.1, fun bz hbz =>
        hv.core.dualFeasible.2.1 bz (hperm_duals.mem_iff.mp (List.mem_cons_of_mem _ hbz)),
        fun u v hne => by rw [hedge_eq u v]; exact hv.core.dualFeasible.2.2 u v hne⟩
    · intro i j hi hj hne
      have hrest_nd : rest_roots.Nodup := hv.core.roots_nodup.filter _
      by_cases hi_c : i < cs.length <;> by_cases hj_c : j < cs.length
      · simp only [roots', List.getElem_append_left hi_c, List.getElem_append_left hj_c]
        exact hcs_disj i j hi_c hj_c hne
      · simp only [roots', List.getElem_append_left hi_c,
          List.getElem_append_right (Nat.not_lt.mp hj_c)]
        exact hcs_disj_rest _ (List.getElem_mem hi_c) _ (List.getElem_mem _)
      · simp only [roots', List.getElem_append_right (Nat.not_lt.mp hi_c),
          List.getElem_append_left hj_c]
        exact (hcs_disj_rest _ (List.getElem_mem hj_c) _ (List.getElem_mem _)).symm
      · simp only [roots', List.getElem_append_right (Nat.not_lt.mp hi_c),
          List.getElem_append_right (Nat.not_lt.mp hj_c)]
        have hi' : i - cs.length < rest_roots.length := by
          simp [roots'] at hi; omega
        have hj' : j - cs.length < rest_roots.length := by
          simp [roots'] at hj; omega
        have hne_r : rest_roots[i - cs.length]'hi' ≠ rest_roots[j - cs.length]'hj' := fun hEq => by
          have hinj := List.nodup_iff_injective_getElem.mp hrest_nd
          have h1 : i - cs.length = j - cs.length :=
            congrArg Fin.val (hinj (a₁ := ⟨i - cs.length, hi'⟩) (a₂ := ⟨j - cs.length, hj'⟩) hEq)
          omega
        exact hv.core.disjoint_of_ne ((hrest_iff _).mp (List.getElem_mem hi')).1
          ((hrest_iff _).mp (List.getElem_mem hj')).1 hne_r
    · intro u
      obtain ⟨B, hBr, huB⟩ := hv.core.rootsCover u
      by_cases hEq : B = B_T
      · subst hEq
        have hu1 : u ∈ (BlossomTree.node cs es 0).verts := hB1_node ▸ (h1v.symm ▸ huB)
        obtain ⟨c, hcm, huc⟩ := (BlossomTree.mem_verts_node_iff cs es 0 u).mp hu1
        exact ⟨c, List.mem_append_left rest_roots hcm, huc⟩
      · exact ⟨B, List.mem_append_right cs ((hrest_iff B).mpr ⟨hBr, hEq⟩), huB⟩
  -- Helper lemmas evaluating `st'.lbl`, `st'.parentEdge`, `st'.depth` on `cs[j]` and `rest_roots`.
  have hf_cs : ∀ (j : ℕ) (hj : j < cs.length),
      findBaseIdx dflt ((cs[j]'hj).base dflt) cs = some j := fun j hj =>
    (findBaseIdx_spec hcs_base_inj).1 j hj rfl
  have hf_rest : ∀ B ∈ rest_roots, findBaseIdx dflt (B.base dflt) cs = none := fun B hB =>
    (findBaseIdx_spec hcs_base_inj).2 (hrest_not_cs_base B hB)
  have hdepth_mono : ∀ a b : ℕ, a < b →
      (if d < a then a + twoR else a) < (if d < b then b + twoR else b) := by
    intro a b hab; split_ifs <;> omega
  have hcs0_base : (cs[0]'(by omega)).base dflt = B_T.base dflt := by
    obtain ⟨c0, r, hcs_eq⟩ : ∃ c0 r, cs = c0 :: r :=
      List.exists_cons_of_ne_nil (by intro h; simp [h] at hlen3)
    have h1 : B₁.base dflt = c0.base dflt := by rw [hB1_node, hcs_eq]; rfl
    have hget0 : cs[0]'(by omega) = c0 := by simp [hcs_eq]
    rw [hget0, ← h1, h1b]
  have hBS_ne_BT : B_S ≠ B_T := fun hEq => by subst hEq; omega
  have hBE_ne_BT : B_E ≠ B_T := fun hEq => by subst hEq; omega
  have hBS_in_rest : B_S ∈ rest_roots := (hrest_iff B_S).mpr ⟨hBS_mem, hBS_ne_BT⟩
  have hBE_in_rest : B_E ∈ rest_roots := (hrest_iff B_E).mpr ⟨hBE_mem, hBE_ne_BT⟩
  have hv' : ForestValid G dflt st' := by
    refine { core := hcore', evenSpec := ?_, oddSpec := ?_, freeSpec := ?_ }
    · -- `evenSpec`: either `B = cs[j]` (`j ≤ twoR`, `j` odd) or `B ∈ rest_roots`!
      intro B hB hlbl
      rcases List.mem_append.mp hB with hc | hr
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        dsimp only [st'] at hlbl
        rw [hf_cs j hj] at hlbl; dsimp only at hlbl
        have hj_le : j ≤ twoR := by by_contra h; rw [ite_eq_right h] at hlbl; cases hlbl
        rw [ite_eq_left hj_le] at hlbl
        have hj_odd : j % 2 = 1 := by by_contra h; rw [ite_eq_left (by omega)] at hlbl; cases hlbl
        have hj1_lt : j + 1 < cs.length := by omega
        have hj_e : j < es.length := by omega
        obtain ⟨ha, hb, hme⟩ := h1mat_u.2 j hj hj_e hj_odd
        have hmod : (j + 1) % cs.length = j + 1 := Nat.mod_eq_of_lt hj1_lt
        simp only [hmod] at hb
        right
        refine ⟨cs[j + 1]'hj1_lt, List.mem_append_left rest_roots (List.getElem_mem hj1_lt), ?_,
          by rw [← ha, ← hb]; exact hme, ?_⟩
        · dsimp only [st']; rw [hf_cs (j + 1) hj1_lt]; dsimp only
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · dsimp only [st']; rw [hf_cs j hj, hf_cs (j + 1) hj1_lt]; dsimp only
          rw [ite_eq_left hj_le, ite_eq_left (by omega)]
          omega
      · have hBr := ((hrest_iff B).mp hr).1
        have hB_ev : st.lbl (B.base dflt) = .even := by
          dsimp only [st'] at hlbl; rw [hf_rest B hr] at hlbl; exact hlbl
        rcases hv.evenSpec B hBr hB_ev with ⟨hnone, hd0⟩ | ⟨B_T0, hBT0, hBT0_odd, hmat0, hdep0⟩
        · left
          refine ⟨hnone, ?_⟩
          dsimp only [st']; rw [hf_rest B hr, hd0]; simp
        · right
          by_cases hEq : B_T0 = B_T
          · subst hEq
            refine ⟨cs[0]'(by omega), List.mem_append_left rest_roots (List.getElem_mem _), ?_,
              by rw [hcs0_base]; exact hmat0, ?_⟩
            · dsimp only [st']; rw [hf_cs 0 (by omega)]; simp
            · dsimp only [st']; rw [hf_cs 0 (by omega), hf_rest B hr]
              simp only [Nat.zero_le, ite_true, Nat.sub_zero]
              rw [ite_eq_left hdep0]; omega
          · have hBT0_r : B_T0 ∈ rest_roots := (hrest_iff B_T0).mpr ⟨hBT0, hEq⟩
            refine ⟨B_T0, List.mem_append_right cs hBT0_r, ?_, hmat0, ?_⟩
            · dsimp only [st']; rw [hf_rest B_T0 hBT0_r]; exact hBT0_odd
            · dsimp only [st']; rw [hf_rest B hr, hf_rest B_T0 hBT0_r]
              exact hdepth_mono _ _ hdep0
    · -- `oddSpec`: either `B_T' = cs[j]` (`j ≤ twoR`, `j` even) or `B_T' ∈ rest_roots`!
      intro B_T' hBT' hlbl
      rcases List.mem_append.mp hBT' with hc | hr
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        dsimp only [st'] at hlbl
        rw [hf_cs j hj] at hlbl; dsimp only at hlbl
        have hj_le : j ≤ twoR := by by_contra h; rw [ite_eq_right h] at hlbl; cases hlbl
        rw [ite_eq_left hj_le] at hlbl
        have hj_ev : j % 2 = 0 := by by_contra h; rw [ite_eq_right h] at hlbl; cases hlbl
        refine ⟨?_, ?_⟩
        · -- Matched `.even` child of `cs[j]` (`j` even): either `B_E` (if `j = 0`) or `cs[j - 1]`!
          by_cases hj0 : j = 0
          · subst hj0
            refine ⟨B_E, List.mem_append_right cs hBE_in_rest, ?_,
              by rw [hcs0_base]; exact hBT_mat, ?_⟩
            · dsimp only [st']; rw [hf_rest B_E hBE_in_rest]; exact hBE_ev
            · dsimp only [st']; rw [hf_cs 0 hj, hf_rest B_E hBE_in_rest]
              simp only [Nat.zero_le, ite_true, Nat.sub_zero]
              rw [ite_eq_left hdep_BE]; omega
          · have hjm1_lt : j - 1 < cs.length := by omega
            have hjm1_e : j - 1 < es.length := by omega
            have hjm1_odd : (j - 1) % 2 = 1 := by omega
            obtain ⟨ha, hb, hme⟩ := h1mat_u.2 (j - 1) hjm1_lt hjm1_e hjm1_odd
            have hmod : (j - 1 + 1) % cs.length = j := by
              have : j - 1 + 1 = j := by omega
              rw [this, Nat.mod_eq_of_lt hj]
            simp only [hmod] at hb
            have hsym := (hv.core.matching _ _ hme).2
            refine ⟨cs[j - 1]'hjm1_lt, List.mem_append_left rest_roots (List.getElem_mem hjm1_lt),
              ?_, by rw [← ha, ← hb]; exact hsym, ?_⟩
            · dsimp only [st']; rw [hf_cs (j - 1) hjm1_lt]; dsimp only
              rw [ite_eq_left (by omega), ite_eq_right (by omega)]
            · dsimp only [st']; rw [hf_cs j hj, hf_cs (j - 1) hjm1_lt]; dsimp only
              rw [ite_eq_left hj_le, ite_eq_left (by omega)]
              omega
        · -- Tight `parentEdge` of `cs[j]` (`j` even): either `(w_T, w_S)` to `B_S` (`j = twoR`)
          -- or `es[j]` to `cs[j + 1]` (`j < twoR`)!
          by_cases hj_tr : j = twoR
          · refine ⟨B_S, w_T, w_S, List.mem_append_right cs hBS_in_rest, ?_, ?_, ?_, hwS,
              by rw [hedge_eq w_T w_S]; exact htight_pe, ?_⟩
            · dsimp only [st']; rw [hf_rest B_S hBS_in_rest]; exact hBS_ev
            · dsimp only [st']; rw [hf_cs j hj]; dsimp only
              rw [ite_eq_left ⟨hj_le, hj_ev⟩, ite_eq_left hj_tr]
            · simpa only [hj_tr] using hwT_tr
            · dsimp only [st']; rw [hf_cs j hj, hf_rest B_S hBS_in_rest]; dsimp only
              rw [ite_eq_left hj_le]
              have hnot_gt : ¬ (d < st.depth (B_S.base dflt)) := by omega
              rw [ite_eq_right hnot_gt]; omega
          · have hj1_lt : j + 1 < cs.length := by omega
            have hj_e : j < es.length := by omega
            have hed := hcs_ed j hj hj_e
            have hmod : (j + 1) % cs.length = j + 1 := Nat.mod_eq_of_lt hj1_lt
            simp only [hmod] at hed
            refine ⟨cs[j + 1]'hj1_lt, (es[j]'hj_e).1, (es[j]'hj_e).2,
              List.mem_append_left rest_roots (List.getElem_mem hj1_lt), ?_, ?_,
              hed.1, hed.2, by rw [hedge_eq]; exact h1t_u.2 _ (List.getElem_mem hj_e), ?_⟩
            · dsimp only [st']; rw [hf_cs (j + 1) hj1_lt]; dsimp only
              rw [ite_eq_left (by omega), ite_eq_right (by omega)]
            · dsimp only [st']; rw [hf_cs j hj]; dsimp only
              rw [ite_eq_left ⟨hj_le, hj_ev⟩, ite_eq_right hj_tr,
                List.getElem?_eq_getElem hj_e]
            · dsimp only [st']; rw [hf_cs j hj, hf_cs (j + 1) hj1_lt]; dsimp only
              rw [ite_eq_left hj_le, ite_eq_left (by omega)]
              omega
      · have hBTr := ((hrest_iff B_T').mp hr).1
        have hBT'_odd : st.lbl (B_T'.base dflt) = .odd := by
          dsimp only [st'] at hlbl; rw [hf_rest B_T' hr] at hlbl; exact hlbl
        obtain ⟨⟨B_E0, hBE0, hBE0_ev, hmat0, hdep1⟩,
          ⟨B_S0, w_T0, w_S0, hBS0, hBS0_ev, hpe0, hwT0, hwS0, ht0, hdep2⟩⟩ :=
          hv.oddSpec B_T' hBTr hBT'_odd
        have hBE0_ne : B_E0 ≠ B_T := fun hEq => by subst hEq; rw [hBT_odd] at hBE0_ev; cases hBE0_ev
        have hBS0_ne : B_S0 ≠ B_T := fun hEq => by subst hEq; rw [hBT_odd] at hBS0_ev; cases hBS0_ev
        have hBE0_r : B_E0 ∈ rest_roots := (hrest_iff B_E0).mpr ⟨hBE0, hBE0_ne⟩
        have hBS0_r : B_S0 ∈ rest_roots := (hrest_iff B_S0).mpr ⟨hBS0, hBS0_ne⟩
        refine ⟨⟨B_E0, List.mem_append_right cs hBE0_r, ?_, hmat0, ?_⟩,
          ⟨B_S0, w_T0, w_S0, List.mem_append_right cs hBS0_r, ?_, ?_, hwT0, hwS0,
            by rw [hedge_eq w_T0 w_S0]; exact ht0, ?_⟩⟩
        · dsimp only [st']; rw [hf_rest B_E0 hBE0_r]; exact hBE0_ev
        · dsimp only [st']; rw [hf_rest B_T' hr, hf_rest B_E0 hBE0_r]
          exact hdepth_mono _ _ hdep1
        · dsimp only [st']; rw [hf_rest B_S0 hBS0_r]; exact hBS0_ev
        · dsimp only [st']; rw [hf_rest B_T' hr]; exact hpe0
        · dsimp only [st']; rw [hf_rest B_S0 hBS0_r, hf_rest B_T' hr]
          exact hdepth_mono _ _ hdep2
    · -- `freeSpec`: either `B_F = cs[j]` (`j > twoR`, matched in pairs!) or `B_F ∈ rest_roots`!
      intro B_F hBF hlbl
      rcases List.mem_append.mp hBF with hc | hr
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        dsimp only [st'] at hlbl
        rw [hf_cs j hj] at hlbl; dsimp only at hlbl
        have hj_gt : twoR < j := by
          by_contra h
          rw [ite_eq_left (Nat.not_lt.mp h)] at hlbl
          split_ifs at hlbl
        right
        rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hjm1_gt : twoR < j - 1 := by omega
          have hjm1_lt : j - 1 < cs.length := by omega
          have hjm1_e : j - 1 < es.length := by omega
          obtain ⟨ha, hb, hme⟩ := h1mat_u.2 (j - 1) hjm1_lt hjm1_e (by omega)
          have hmod : (j - 1 + 1) % cs.length = j := by
            have : j - 1 + 1 = j := by omega
            rw [this, Nat.mod_eq_of_lt hj]
          simp only [hmod] at hb
          have hsym := (hv.core.matching _ _ hme).2
          refine ⟨cs[j - 1]'hjm1_lt, List.mem_append_left rest_roots (List.getElem_mem hjm1_lt),
            ?_, by rw [← ha, ← hb]; exact hsym⟩
          dsimp only [st']; rw [hf_cs (j - 1) hjm1_lt]; dsimp only
          rw [ite_eq_right (by omega)]
        · have hj1_lt : j + 1 < cs.length := by obtain ⟨p, hp⟩ := hodd_cs; omega
          have hj_e : j < es.length := by omega
          obtain ⟨ha, hb, hme⟩ := h1mat_u.2 j hj hj_e (by omega)
          have hmod : (j + 1) % cs.length = j + 1 := Nat.mod_eq_of_lt hj1_lt
          simp only [hmod] at hb
          refine ⟨cs[j + 1]'hj1_lt, List.mem_append_left rest_roots (List.getElem_mem hj1_lt),
            ?_, by rw [← ha, ← hb]; exact hme⟩
          dsimp only [st']; rw [hf_cs (j + 1) hj1_lt]; dsimp only
          rw [ite_eq_right (by omega)]
      · have hBFr := ((hrest_iff B_F).mp hr).1
        have hBF_free : st.lbl (B_F.base dflt) = .free := by
          dsimp only [st'] at hlbl; rw [hf_rest B_F hr] at hlbl; exact hlbl
        rcases hv.freeSpec B_F hBFr hBF_free with ⟨hnone, hy0⟩ | ⟨B_F', hBF', hBF'_free, hmat⟩
        · exact Or.inl ⟨hnone, hy0⟩
        · have hBF'_ne : B_F' ≠ B_T := fun hEq => by
            subst hEq; rw [hBT_odd] at hBF'_free; cases hBF'_free
          have hBF'_r : B_F' ∈ rest_roots := (hrest_iff B_F').mpr ⟨hBF', hBF'_ne⟩
          refine Or.inr ⟨B_F', List.mem_append_right cs hBF'_r, ?_, hmat⟩
          dsimp only [st']; rw [hf_rest B_F' hBF'_r]; exact hBF'_free
  refine ⟨hv', rfl, ?_⟩
  -- Potential strictly drops by at least `1`: `sVerts st ⊆ sVerts st'` and `nonEvenNodes` drops!
  have hs_sub : sVerts dflt st ⊆ sVerts dflt st' := by
    intro x hx
    rw [mem_sVerts_iff] at hx ⊢
    obtain ⟨B, hBr, hxB⟩ := hv.core.rootsCover x
    rw [hv.vertexLabel_eq hBr hxB] at hx
    have hBne : B ≠ B_T := fun hEq => by subst hEq; rw [hBT_odd] at hx; cases hx
    have hB_in : B ∈ rest_roots := (hrest_iff B).mpr ⟨hBr, hBne⟩
    rw [hv'.vertexLabel_eq (List.mem_append_right cs hB_in) hxB]
    dsimp only [st']; rw [hf_rest B hB_in]; exact hx
  have hs_le : (sVerts dflt st).card ≤ (sVerts dflt st').card := Finset.card_le_card hs_sub
  have hnon_lt : nonEvenNodes dflt st' < nonEvenNodes dflt st :=
    nonEvenNodes_lt_of_expand_perm rfl hperm_roots (by rw [hBT_odd]; decide)
      (by rw [← h1cnt, hB1_node, BlossomTree.countNodes_node])
      (fun B hB => by dsimp only [st']; rw [hf_rest B hB])
  exact stagePotential_lt_of_nonEvenNodes_lt hs_le hnon_lt

end Papers.arxiv_2112_10199

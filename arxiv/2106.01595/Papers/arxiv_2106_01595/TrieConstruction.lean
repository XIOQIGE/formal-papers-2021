module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akio Nishimoto, Noriki Fujisato, Yuto
   Nakashima, Shunsuke Inenaga, "Position Heaps for Cartesian-tree Matching on Strings and
   Tries", arXiv:2106.01595, https://arxiv.org/abs/2106.01595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01595.FPTrie
public import Papers.arxiv_2106_01595.TrieRandomAccess
public import Papers.arxiv_2106_01595.AVLMap
public import Papers.arxiv_2106_01595.Factorization

import Mathlib.Data.List.Nodup

/-!
# Construction of the Cartesian-Tree Position Heap Index for Reversed Tries (Theorem 3)

Formalizes the constructive `O(N(σ_T + 1))`-space Cartesian-tree position heap index for
reversed tries (Theorem 3, `main.tex:961-1043` of Nishimoto–Fujisato–Nakashima–Inenaga,
`arXiv:2106.01595`; see `TrieCounterexamples.lean` for formal counterexamples to the
`slink`/`rslink`-based construction invariant in `main.tex:969-1038`):

* `buildTrieIndex` constructs the exact `CPH(T) = shtBuild (trieSHTSeq T)` with sorted child
  edges, Euler tour, exact maximal reach pointers `mrp`, the FP-trie `T_FP` equipped with
  `O(1)` level-ancestor queries (`LevelAncestorDS`), and the repaired Lemma 8 random-access
  `PD` oracle (`PDRandomAccessDS`).
* `buildTrieIndex_spec` proves exact correctness, exact `O(N(σ_T + 1))` stored space, and
  unconditional deterministic build time `O(N (h + 1) (σ_T + log(h + 2)))` where
  `h = shtHeight (cphTrie T)`.
-/

namespace Papers.arxiv_2106_01595

public section

open Cslib.Algorithms

/-! ### Exact `CPH(T)` Construction via `AVLNatMap` + Lemma 8 Oracle -/

section TrieIndexConstruction

variable {α : Type*} [LinearOrder α]

/-- Mutable build state for constructing `CPH(T) = shtBuild (trieSHTSeq T)` using per-node
`AVLNatMap` child dictionaries and the repaired Lemma 8 random-access `PD` oracle. -/
structure TrieCPHBuildState where
  /-- Number of nodes currently in the tree (`k + 1` after inserting `k` items). -/
  numNodes : ℕ
  /-- Parent ID array (length `numNodes`, `parent[0] = 0`). -/
  parent : List ℕ
  /-- Depth array (length `numNodes`, `depth[0] = 0`). -/
  depth : List ℕ
  /-- Incoming edge label array (length `numNodes`, `edgeLabel[0] = 0`). -/
  edgeLabel : List ℕ
  /-- Per-node balanced BST of outgoing edges `label ↦ childId` (temporary during construction). -/
  children : List AVLNatMap
  /-- Cumulative elementary build steps. -/
  steps : ℕ

/-- Initial single-root state (`node 0 = []`). -/
def initTrieCPHState : TrieCPHBuildState where
  numNodes := 1
  parent := [0]
  depth := [0]
  edgeLabel := [0]
  children := [.nil]
  steps := 1

/-- Walk down from `cur` at depth `d` querying `pdRA` at `(x, d + 1)` until reaching a missing
edge `c`, returning `(parentNode, edgeLabel, depthOfParent, walkSteps)`. -/
def insertTrieWalk (T : RevTrie α) (pdRA : PDRandomAccessDS α)
    (children : List AVLNatMap) (x : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, cur, d => (cur, 0, d, 1)
  | fuel + 1, cur, d =>
    let (c, stPD) := pdRandomAccessQuery T pdRA x (d + 1)
    let tCur := children.getD cur .nil
    let stLk := avlMapLookupSteps tCur c
    match avlMapLookup tCur c with
    | some ch =>
      let (pId, lbl, depP, stRec) := insertTrieWalk T pdRA children x fuel ch (d + 1)
      (pId, lbl, depP, stPD + stLk + 1 + stRec)
    | none =>
      (cur, c, d, stPD + stLk + 1)

/-- Insert the first `k` nodes (`1 .. k`, corresponding to `trieSHTSeq T` indices `0 .. k - 1`)
into the trie `CPH(T)`. -/
def buildTrieCPHAux (T : RevTrie α) (fpT : FPTrieData) (pdRA : PDRandomAccessDS α) :
    ℕ → TrieCPHBuildState
  | 0 => initTrieCPHState
  | k + 1 =>
    let st := buildTrieCPHAux T fpT pdRA k
    let x := fpT.repNode.getD (k + 1) 0
    let L := T.depth.getD x 0
    let (pId, lbl, depP, stWalk) := insertTrieWalk T pdRA st.children x L 0 0
    let newId := st.numNodes
    let tP := st.children.getD pId .nil
    let stIns := avlMapInsertSteps tP lbl newId
    { numNodes := newId + 1
      parent := st.parent ++ [pId]
      depth := st.depth ++ [depP + 1]
      edgeLabel := st.edgeLabel ++ [lbl]
      children := (st.children.set pId (avlMapInsert tP lbl newId)) ++ [.nil]
      steps := st.steps + stWalk + stIns + 1 }

/-- Invariant for `buildTrieCPHAux T fpT pdRA k` (`k ≤ (trieSHTSeq T).length`). -/
private def TrieCPHBuildInv (T : RevTrie α) (k : ℕ) (st : TrieCPHBuildState) : Prop :=
  let V := shtBuild ((trieSHTSeq T).take k)
  let h := shtHeight (cphTrie T)
  st.numNodes = k + 1 ∧
  st.parent.length = k + 1 ∧
  st.depth.length = k + 1 ∧
  st.edgeLabel.length = k + 1 ∧
  st.children.length = k + 1 ∧
  st.parent.getD 0 0 = 0 ∧
  st.depth.getD 0 0 = 0 ∧
  (∀ u, 1 ≤ u → u < k + 1 →
    st.parent.getD u 0 < u ∧
    st.depth.getD u 0 = st.depth.getD (st.parent.getD u 0) 0 + 1 ∧
    st.edgeLabel.getD u 0 ≤ st.depth.getD (st.parent.getD u 0) 0) ∧
  (∀ u < k + 1, nodePath st.parent st.depth st.edgeLabel u = V.getD u []) ∧
  (∀ u < k + 1, st.depth.getD u 0 = (V.getD u []).length) ∧
  (∀ u < k + 1, (st.children.getD u .nil).Valid ∧
    AVLNatMap.Functional (st.children.getD u .nil) ∧
    (st.children.getD u .nil).elements.card ≤ h + 1 ∧
    (∀ c ch, avlMapLookup (st.children.getD u .nil) c = some ch ↔
      ch < k + 1 ∧ V.getD ch [] = V.getD u [] ++ [c])) ∧
  st.steps ≤ k * ((h + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18)) + 1

/-- Prefix-slice validity of `trieSHTSeq T`. -/
private theorem validSHTSeq_take_trieSHTSeq (T : RevTrie α) (k : ℕ) :
    ValidSHTSeq ((trieSHTSeq T).take k) := by
  have hv := (validSHTSeq_iff (trieSHTSeq T)).mp (validSHTSeq_trieSHTSeq T)
  rw [validSHTSeq_iff]
  refine ⟨fun w hw => hv.1 w (List.mem_of_mem_take hw), fun i hi j hji hpref => ?_⟩
  rw [List.length_take] at hi
  simp only [List.getElem_take] at hpref
  exact hv.2 i (by omega) j hji hpref

/-- Helper: every entry of `cphTrie T` satisfies `u[j] ≤ j` (`u ∈ cphTrie T`). -/
private theorem cphTrie_entry_le (T : RevTrie α) :
    ∀ u ∈ cphTrie T, ∀ j (hj : j < u.length), u[j] ≤ j := by
  intro u hu j hj
  rw [cphTrie_eq_shtBuild] at hu
  rcases shtBuild_mem_nil_or_prefix (trieSHTSeq T) u hu with rfl | ⟨idx, hidx, hpref⟩
  · simp at hj
  · rw [getElem_trieSHTSeq T hidx] at hpref
    obtain ⟨r, hr⟩ := hpref
    have hj_pd : j < (pd (triePathStr T ((buildFpTrie T).repNode.getD (idx + 1) 0))).length := by
      rw [← hr, List.length_append]; omega
    have hget : u[j] = (pd (triePathStr T ((buildFpTrie T).repNode.getD (idx + 1) 0)))[j] := by
      have := List.getElem_append_left (as := u) (bs := r) (h := hj) (h' := by simp; omega)
      simpa only [hr] using this.symm
    rw [hget, getElem_pd]
    exact pdAt_le _ j

/-- Specification of `insertTrieWalk` at step `k` (`k < (trieSHTSeq T).length`). -/
private theorem insertTrieWalk_spec (T : RevTrie α) {pdRA : PDRandomAccessDS α}
    (hpd : PDRandomAccessSpec T pdRA) {k : ℕ} (hk : k < (trieSHTSeq T).length)
    {st : TrieCPHBuildState} (hinv : TrieCPHBuildInv T k st) :
    let fpT := buildFpTrie T
    let x := fpT.repNode.getD (k + 1) 0
    let w := (trieSHTSeq T)[k]
    let V := shtBuild ((trieSHTSeq T).take k)
    let h := shtHeight (cphTrie T)
    ∀ fuel cur d,
      cur < k + 1 →
      d < w.length →
      fuel = w.length - d →
      V.getD cur [] = w.take d →
      let (pId, lbl, depP, stW) := insertTrieWalk T pdRA st.children x fuel cur d
      pId < k + 1 ∧
      depP < w.length ∧
      V.getD pId [] = w.take depP ∧
      w.take (depP + 1) = V.getD pId [] ++ [lbl] ∧
      w.take (depP + 1) ∉ V ∧
      shortestFreshPrefix V w = V.getD pId [] ++ [lbl] ∧
      depP = st.depth.getD pId 0 ∧
      stW ≤ (depP - d + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 16) := by
  set fpT := buildFpTrie T
  have hfp : FPTrieSpec T fpT := buildFpTrie_spec T
  set W := trieSHTSeq T
  set x := fpT.repNode.getD (k + 1) 0
  set w := W[k]
  set V := shtBuild (W.take k)
  set h := shtHeight (cphTrie T)
  have hW_len : W.length = fpT.numFPNodes - 1 := length_trieSHTSeq T
  have hk1_lt : k + 1 < fpT.numFPNodes := by omega
  have hx_lt : x < T.numNodes := (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) hk1_lt).1
  have hw_eq : w = pd (triePathStr T x) := getElem_trieSHTSeq T hk
  have hw_len : w.length = T.depth.getD x 0 := by rw [hw_eq, length_pd, length_triePathStr]
  have hV_len : V.length = k + 1 := by
    rw [length_shtBuild, List.length_take]; omega
  have hV_closed : ∀ u ∈ V, ∀ p, p <+: u → p ∈ V :=
    shtBuild_prefix_closed (validSHTSeq_take_trieSHTSeq T k)
  have hw_not_mem : w ∉ V := by
    intro hmem
    rcases shtBuild_mem_nil_or_prefix (W.take k) w hmem with hnil | ⟨j, hj, hpref⟩
    · have hne := ((validSHTSeq_iff W).mp (validSHTSeq_trieSHTSeq T)).1 w (List.getElem_mem hk)
      exact hne hnil
    · rw [List.length_take] at hj
      rw [List.getElem_take] at hpref
      exact ((validSHTSeq_iff W).mp (validSHTSeq_trieSHTSeq T)).2 k hk j (by omega) hpref
  obtain ⟨_, _, _, _, _, _, _, _, _, hdep_eq, hch_inv, _⟩ := hinv
  dsimp only
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hd hfuel; omega
  | succ f ih =>
    intro cur d hcur hd hfuel hcur_eq
    have hq := hpd.2.2.2 x (d + 1) hx_lt (by omega) (by omega)
    rcases hq_eq : pdRandomAccessQuery T pdRA x (d + 1) with ⟨c, stPD⟩
    rw [hq_eq] at hq; dsimp only at hq
    obtain ⟨hc_eq, hstPD_le⟩ := hq
    have hc_get : c = w[d]'hd := by
      rw [hc_eq, Nat.add_sub_cancel, pdAt_take (triePathStr T x) (by omega)]
      simp only [hw_eq, getElem_pd]
    obtain ⟨hcv, hcf, hccard, hclk_iff⟩ := hch_inv cur hcur
    have hstLk_le :
        avlMapLookupSteps (st.children.getD cur .nil) c ≤ 2 * Nat.log 2 (h + 2) + 1 := by
      have h1 := avlMapLookupSteps_le hcv c
      have h2 : Nat.log 2 ((st.children.getD cur .nil).elements.card + 1) ≤ Nat.log 2 (h + 2) :=
        Nat.log_mono_right (by omega)
      omega
    unfold insertTrieWalk
    rw [hq_eq]; dsimp only
    cases hlk : avlMapLookup (st.children.getD cur .nil) c with
    | none =>
      dsimp only
      have hfresh : w.take (d + 1) ∉ V := by
        intro hmem
        obtain ⟨ch, hch_lt, hch_get⟩ := List.mem_iff_getElem.mp hmem
        have hch_gd : V.getD ch [] = V.getD cur [] ++ [c] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hch_lt, Option.getD_some,
            hch_get, hcur_eq, hc_get, List.take_succ_eq_append_getElem hd]
        have hsome := (hclk_iff c ch).mpr ⟨by omega, hch_gd⟩
        rw [hlk] at hsome; cases hsome
      have hcur_mem : w.take d ∈ V := by
        rw [← hcur_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
          Option.getD_some]; exact List.getElem_mem _
      have htake_d1 : w.take (d + 1) = V.getD cur [] ++ [c] := by
        rw [List.take_succ_eq_append_getElem hd, hcur_eq, hc_get]
      have hsfp : shortestFreshPrefix V w = V.getD cur [] ++ [c] := by
        rw [shortestFreshPrefix_eq_take_of_parent_mem hV_closed hd hcur_mem hfresh, htake_d1]
      have hd_cur : d = st.depth.getD cur 0 := by
        rw [hdep_eq cur hcur, hcur_eq, List.length_take]; omega
      exact ⟨hcur, hd, hcur_eq, htake_d1, hfresh, hsfp, hd_cur, by
        simp only [Nat.sub_self]; omega⟩
    | some ch =>
      dsimp only
      obtain ⟨hch_lt, hch_path⟩ := (hclk_iff c ch).mp hlk
      have hch_eq : V.getD ch [] = w.take (d + 1) := by
        rw [hch_path, hcur_eq, hc_get, ← List.take_succ_eq_append_getElem hd]
      have hd1_lt : d + 1 < w.length := by
        by_contra hge
        have heq_len : d + 1 = w.length := by omega
        have hmem_w : w ∈ V := by
          have : V.getD ch [] = w := by rw [hch_eq, heq_len, List.take_length]
          rw [← this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some]; exact List.getElem_mem _
        exact hw_not_mem hmem_w
      have hrec := ih ch (d + 1) hch_lt hd1_lt (by omega) hch_eq
      rcases hrec_eq : insertTrieWalk T pdRA st.children x f ch (d + 1) with ⟨pId, lbl, depP, stRec⟩
      rw [hrec_eq] at hrec; dsimp only at hrec ⊢
      obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩ := hrec
      have hdep_ge : d + 1 ≤ depP := by
        by_contra hlt
        have hlt' : depP + 1 ≤ d + 1 := by omega
        have hpref_ch : w.take (depP + 1) <+: w.take (d + 1) := by
          rw [← Nat.min_eq_left hlt', ← List.take_take]; exact List.take_prefix _ _
        have hch_mem : w.take (d + 1) ∈ V := by
          rw [← hch_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some]; exact List.getElem_mem _
        exact hp5 (hV_closed _ hch_mem _ hpref_ch)
      have hmul : (depP - d + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 16) =
          (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 16) +
          (depP - (d + 1) + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 16) := by
        have hsub : depP - d + 1 = 1 + (depP - (d + 1) + 1) := by omega
        rw [hsub, Nat.add_mul, Nat.one_mul]
      exact ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, by omega⟩

/-- Invariant preservation for `buildTrieCPHAux`. -/
private theorem buildTrieCPHAux_inv (T : RevTrie α) {pdRA : PDRandomAccessDS α}
    (hpd : PDRandomAccessSpec T pdRA) :
    ∀ k ≤ (trieSHTSeq T).length, TrieCPHBuildInv T k (buildTrieCPHAux T (buildFpTrie T) pdRA k)
  | 0, _ => by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h1 h2 => by omega, ?_, ?_, ?_, by
      simp [buildTrieCPHAux, initTrieCPHState]⟩
    · intro u hu; have hu0 : u = 0 := by omega
      subst hu0
      simp only [buildTrieCPHAux, initTrieCPHState, List.take_zero, shtBuild_nil,
        List.getD_cons_zero]
      exact nodePath_zero [0] [0] [0]
    · intro u hu; have hu0 : u = 0 := by omega
      subst hu0; simp [buildTrieCPHAux, initTrieCPHState]
    · intro u hu; have hu0 : u = 0 := by omega
      subst hu0
      refine ⟨avlMap_valid_nil, avlMap_functional_nil, by simp [buildTrieCPHAux, initTrieCPHState],
        fun c ch => ?_⟩
      simp only [buildTrieCPHAux, initTrieCPHState, List.getD_cons_zero]
      constructor
      · intro h; rw [avlMapLookup_eq_some_iff avlMap_valid_nil avlMap_functional_nil] at h
        simp at h
      · rintro ⟨hch, heq⟩
        have hch0 : ch = 0 := by omega
        subst hch0
        simp only [List.take_zero, shtBuild_nil, List.getD_cons_zero, List.nil_append] at heq
        cases heq
  | k + 1, hk => by
    have ih := buildTrieCPHAux_inv T hpd k (by omega)
    set fpT := buildFpTrie T
    set W := trieSHTSeq T
    set st := buildTrieCPHAux T fpT pdRA k
    set V := shtBuild (W.take k)
    set V' := shtBuild (W.take (k + 1))
    set h := shtHeight (cphTrie T)
    have hfp : FPTrieSpec T fpT := buildFpTrie_spec T
    have hW_len : W.length = fpT.numFPNodes - 1 := length_trieSHTSeq T
    have hk_W : k < W.length := by omega
    have hx_lt : fpT.repNode.getD (k + 1) 0 < T.numNodes :=
      (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) (by omega)).1
    have hw_len : (W[k]'hk_W).length = T.depth.getD (fpT.repNode.getD (k + 1) 0) 0 := by
      rw [getElem_trieSHTSeq T hk_W, length_pd, length_triePathStr]
    have hw_pos : 0 < (W[k]'hk_W).length := by
      have hne := ((validSHTSeq_iff W).mp (validSHTSeq_trieSHTSeq T)).1 _ (List.getElem_mem hk_W)
      exact List.length_pos_iff.mpr hne
    have hV_len : V.length = k + 1 := by rw [length_shtBuild, List.length_take]; omega
    have hV'_eq : V' = V ++ [shortestFreshPrefix V (W[k]'hk_W)] := by
      have htk : W.take (k + 1) = W.take k ++ [W[k]'hk_W] :=
        List.take_succ_eq_append_getElem hk_W
      simp only [V', V, htk, shtBuild_append_singleton]
    have hfuel_eq : T.depth.getD (fpT.repNode.getD (k + 1) 0) 0 = (W[k]'hk_W).length - 0 := by
      rw [hw_len, Nat.sub_zero]
    have hwalk := insertTrieWalk_spec T hpd hk_W ih
      (T.depth.getD (fpT.repNode.getD (k + 1) 0) 0) 0 0 (by omega) hw_pos hfuel_eq (by simp)
    rcases hwalk_eq : insertTrieWalk T pdRA st.children (fpT.repNode.getD (k + 1) 0)
        (T.depth.getD (fpT.repNode.getD (k + 1) 0) 0) 0 0 with ⟨pId, lbl, depP, stWalk⟩
    rw [hwalk_eq] at hwalk; dsimp only at hwalk
    obtain ⟨hp_lt, hdepP_lt, hp_path, htake_p1, hfresh, hsfp, hdepP_eq, hstWalk_le⟩ := hwalk
    obtain ⟨hnum, hplen, hdlen, helen, hclen, hp0, hd0, hpar_inv, hnp_inv, hdep_inv, hch_inv,
      hst_le⟩ := ih
    have hsfp_mem_cph : shortestFreshPrefix V (W[k]'hk_W) ∈ cphTrie T := by
      have h1 : shortestFreshPrefix V (W[k]'hk_W) ∈ V' := by rw [hV'_eq]; simp
      rw [cphTrie_eq_shtBuild]
      exact mem_shtBuild_of_mem_take (W := W) (m := k + 1) hk h1
    have hsfp_len_le : (shortestFreshPrefix V (W[k]'hk_W)).length ≤ h :=
      length_le_shtHeight hsfp_mem_cph
    have hdepP_le_h : depP + 1 ≤ h := by
      rw [hsfp, List.length_append, List.length_singleton, hp_path, List.length_take] at hsfp_len_le
      omega
    have hlbl_le_depP : lbl ≤ depP := by
      have hlen_sfp : depP < (shortestFreshPrefix V (W[k]'hk_W)).length := by
        rw [hsfp, List.length_append, List.length_singleton, hp_path, List.length_take]; omega
      have h1 := cphTrie_entry_le T _ hsfp_mem_cph depP hlen_sfp
      have hget : (shortestFreshPrefix V (W[k]'hk_W))[depP]'hlen_sfp = lbl := by
        have hlen_p : (V.getD pId []).length = depP := by rw [hp_path, List.length_take]; omega
        have hopt : (shortestFreshPrefix V (W[k]'hk_W))[depP]? = some lbl := by
          rw [hsfp, List.getElem?_append_right (le_of_eq hlen_p), hlen_p, Nat.sub_self,
            List.getElem?_cons_zero]
        rwa [List.getElem?_eq_getElem hlen_sfp, Option.some.injEq] at hopt
      rwa [hget] at h1
    have hV'_get : ∀ u, V'.getD u [] =
        if u = k + 1 then V.getD pId [] ++ [lbl] else V.getD u [] := fun u => by
      rw [hV'_eq, hsfp]
      by_cases hu : u = k + 1
      · rw [hu]; simp only [↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hV_len,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      · simp only [hu, ↓reduceIte]
        by_cases hlt : u < k + 1
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hV_len]; omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    have hstep_eq : buildTrieCPHAux T fpT pdRA (k + 1) =
        { numNodes := k + 2
          parent := st.parent ++ [pId]
          depth := st.depth ++ [depP + 1]
          edgeLabel := st.edgeLabel ++ [lbl]
          children :=
            (st.children.set pId (avlMapInsert (st.children.getD pId .nil) lbl (k + 1))) ++ [.nil]
          steps := st.steps + stWalk +
            avlMapInsertSteps (st.children.getD pId .nil) lbl (k + 1) + 1 } := by
      unfold buildTrieCPHAux; dsimp only
      rw [hwalk_eq]; dsimp only; rw [hnum]
    have hget_app : ∀ (l : List ℕ) (val u : ℕ), l.length = k + 1 →
        (l ++ [val]).getD u 0 = if u = k + 1 then val else l.getD u 0 := fun l val u hl => by
      by_cases hu : u = k + 1
      · rw [hu]; simp only [↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      · simp only [hu, ↓reduceIte]
        by_cases hlt : u < k + 1
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
            ← List.getD_eq_getElem?_getD]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hl]; omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    obtain ⟨htP_v, htP_f, htP_card, htP_lk⟩ := hch_inv pId hp_lt
    have hlbl_absent : avlMapLookup (st.children.getD pId .nil) lbl = none := by
      cases h : avlMapLookup (st.children.getD pId .nil) lbl with
      | none => rfl
      | some ch =>
        obtain ⟨hch_lt, hch_path⟩ := (htP_lk lbl ch).mp h
        have hm : V.getD pId [] ++ [lbl] ∈ V := by
          rw [← hch_path, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show ch < V.length by rw [hV_len]; omega), Option.getD_some]
          exact List.getElem_mem _
        rw [← htake_p1] at hm
        exact absurd hm hfresh
    obtain ⟨hins_v, hins_f, hins_el, _⟩ :=
      avlMapInsert_spec htP_v htP_f (v := k + 1)
        ((avlMapLookup_eq_none_iff htP_v htP_f lbl).mp hlbl_absent)
    have hins_card :
        (avlMapInsert (st.children.getD pId .nil) lbl (k + 1)).elements.card ≤ h + 1 := by
      refine card_elements_le_of_key_le hins_f fun p hp => ?_
      rw [hins_el, Finset.mem_insert] at hp
      rcases hp with rfl | hp_old
      · simp only [ofLex_toLex]; omega
      · have hpos := htP_f.1 p hp_old
        have hp_eq : p = toLex ((ofLex p).1, ((ofLex p).2 - 1) + 1) := by
          apply Equiv.injective ofLex; apply Prod.ext <;> simp; omega
        have hlk_p : avlMapLookup (st.children.getD pId .nil) (ofLex p).1 =
            some ((ofLex p).2 - 1) :=
          (avlMapLookup_eq_some_iff htP_v htP_f _ _).mpr (hp_eq ▸ hp_old)
        obtain ⟨hch_lt, hch_path⟩ := (htP_lk _ _).mp hlk_p
        have hch_mem_V : V.getD ((ofLex p).2 - 1) [] ∈ V := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _
        have hch_mem_cph : V.getD ((ofLex p).2 - 1) [] ∈ cphTrie T := by
          rw [cphTrie_eq_shtBuild]
          exact mem_shtBuild_of_mem_take (W := W) (m := k) (by omega) hch_mem_V
        have hlen_p : (V.getD pId []).length = depP := by rw [hp_path, List.length_take]; omega
        have h1 := cphTrie_entry_le T _ hch_mem_cph depP (by
          rw [hch_path, List.length_append, List.length_singleton, hlen_p]; omega)
        have hget : (V.getD ((ofLex p).2 - 1) [])[depP]'(by
            rw [hch_path, List.length_append, List.length_singleton, hlen_p]; omega) =
            (ofLex p).1 := by
          have hopt : (V.getD ((ofLex p).2 - 1) [])[depP]? = some (ofLex p).1 := by
            rw [hch_path, List.getElem?_append_right (le_of_eq hlen_p), hlen_p, Nat.sub_self,
              List.getElem?_cons_zero]
          rwa [List.getElem?_eq_getElem _, Option.some.injEq] at hopt
        rw [hget] at h1; omega
    have hstIns_le : avlMapInsertSteps (st.children.getD pId .nil) lbl (k + 1) ≤
        2 * Nat.log 2 (h + 2) + 1 := by
      have h1 := avlMapInsertSteps_le htP_v lbl (k + 1)
      have h2 : Nat.log 2 ((st.children.getD pId .nil).elements.card + 1) ≤ Nat.log 2 (h + 2) :=
        Nat.log_mono_right (by omega)
      omega
    have hch_get : ∀ u < k + 2,
        ((st.children.set pId (avlMapInsert (st.children.getD pId .nil) lbl (k + 1))) ++
          [Cslib.DataStructure.AVLTree.nil]).getD u .nil =
        if u = k + 1 then .nil
        else if u = pId then avlMapInsert (st.children.getD pId .nil) lbl (k + 1)
        else st.children.getD u .nil := fun u hu => by
      by_cases huk : u = k + 1
      · have hsl : (st.children.set pId
            (avlMapInsert (st.children.getD pId .nil) lbl (k + 1))).length = k + 1 := by
          rw [List.length_set, hclen]
        rw [huk]; simp only [↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hsl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      · simp only [huk, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hclen]; omega)]
        by_cases hup : u = pId
        · rw [hup]; simp only [↓reduceIte,
            List.getElem?_set_self (by omega : pId < st.children.length), Option.getD_some]
        · simp only [hup, ↓reduceIte, List.getElem?_set_ne (Ne.symm hup),
            ← List.getD_eq_getElem?_getD]
    have hclosed_st : ∀ u < st.parent.length, st.parent.getD u 0 < st.parent.length :=
        fun u hu => by
      rcases Nat.eq_zero_or_pos u with rfl | hu1
      · rw [hp0]; omega
      · have := (hpar_inv u hu1 (by omega)).1; omega
    have hnp_old : ∀ u < k + 1,
        nodePath (st.parent ++ [pId]) (st.depth ++ [depP + 1]) (st.edgeLabel ++ [lbl]) u =
        V.getD u [] := fun u hu => by
      rw [nodePath_append_of_closed hclosed_st (by omega) (by omega) (by omega)]
      exact hnp_inv u hu
    dsimp only [TrieCPHBuildInv]
    rw [hstep_eq]; dsimp only
    refine ⟨rfl, by simp [hplen], by simp [hdlen], by simp [helen], by simp [hclen],
      by
        rw [hget_app st.parent _ 0 hplen]
        simp only [show (0 : ℕ) ≠ k + 1 by omega, ↓reduceIte]; exact hp0,
      by
        rw [hget_app st.depth _ 0 hdlen]
        simp only [show (0 : ℕ) ≠ k + 1 by omega, ↓reduceIte]; exact hd0,
      fun u hu1 hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · rw [hget_app st.parent _ u hplen, hget_app st.depth _ u hdlen,
        hget_app st.edgeLabel _ u helen]
      by_cases huk : u = k + 1
      · rw [huk]; simp only [↓reduceIte]
        rw [hget_app st.depth _ pId hdlen]
        simp only [show pId ≠ k + 1 by omega, ↓reduceIte]
        exact ⟨hp_lt, by omega, by omega⟩
      · simp only [huk, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := hpar_inv u hu1 (by omega)
        rw [hget_app st.depth _ (st.parent.getD u 0) hdlen]
        simp only [show st.parent.getD u 0 ≠ k + 1 by omega, ↓reduceIte]
        exact ⟨h1, h2, h3⟩
    · rw [hV'_get u]
      by_cases huk : u = k + 1
      · rw [huk]; simp only [↓reduceIte]
        have hd_k1 : (st.depth ++ [depP + 1]).getD (k + 1) 0 =
            (st.depth ++ [depP + 1]).getD ((st.parent ++ [pId]).getD (k + 1) 0) 0 + 1 := by
          rw [hget_app st.depth _ (k + 1) hdlen, hget_app st.parent _ (k + 1) hplen]
          simp only [↓reduceIte]
          rw [hget_app st.depth _ pId hdlen]
          simp only [show pId ≠ k + 1 by omega, ↓reduceIte]; omega
        rw [nodePath_eq_parent_append (by omega) hd_k1,
          hget_app st.parent _ (k + 1) hplen, hget_app st.edgeLabel _ (k + 1) helen]
        simp only [↓reduceIte]
        rw [hnp_old pId hp_lt]
      · simp only [huk, ↓reduceIte]; exact hnp_old u (by omega)
    · rw [hget_app st.depth _ u hdlen, hV'_get u]
      by_cases huk : u = k + 1
      · rw [huk]; simp only [↓reduceIte, List.length_append, List.length_singleton, hdepP_eq]
        exact congrArg (· + 1) (hdep_inv pId hp_lt)
      · simp only [huk, ↓reduceIte]; exact hdep_inv u (by omega)
    · rw [hch_get u hu]
      by_cases huk : u = k + 1
      · rw [huk]; simp only [↓reduceIte]
        refine ⟨avlMap_valid_nil, avlMap_functional_nil, by simp, fun c ch => ?_⟩
        constructor
        · intro hlk
          rw [avlMapLookup_eq_some_iff avlMap_valid_nil avlMap_functional_nil] at hlk
          simp at hlk
        · rintro ⟨hch_lt, hch_eq⟩
          rw [hV'_get (k + 1), hV'_get ch] at hch_eq
          simp only [↓reduceIte] at hch_eq
          by_cases hchk : ch = k + 1
          · simp only [hchk, ↓reduceIte] at hch_eq
            have hlen := congrArg List.length hch_eq
            simp at hlen
          · simp only [hchk, ↓reduceIte] at hch_eq
            have hmem_sfp : V.getD pId [] ++ [lbl] ∈ V := by
              have hch_mem : V.getD ch [] ∈ V := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                  Option.getD_some]
                exact List.getElem_mem _
              exact shtBuild_prefix_closed (validSHTSeq_take_trieSHTSeq T k) _ hch_mem _
                ⟨[c], hch_eq.symm⟩
            rw [← htake_p1] at hmem_sfp
            exact absurd hmem_sfp hfresh
      · simp only [huk, ↓reduceIte]
        by_cases hup : u = pId
        · rw [hup]; simp only [↓reduceIte]
          refine ⟨hins_v, hins_f, hins_card, fun c ch => ?_⟩
          rw [avlMapLookup_eq_some_iff hins_v hins_f, hins_el, Finset.mem_insert,
            ← avlMapLookup_eq_some_iff htP_v htP_f, htP_lk, hV'_get pId, hV'_get ch]
          simp only [show pId ≠ k + 1 by omega, ↓reduceIte]
          constructor
          · rintro (heq | ⟨hch_lt, hch_eq⟩)
            · have hp' : c = lbl ∧ ch + 1 = k + 1 + 1 := by
                have := congrArg ofLex heq
                simpa [Prod.mk.injEq] using this
              have hceq : c = lbl := hp'.1
              have hcheq : ch = k + 1 := by omega
              rw [hcheq, hceq]; simp
            · simp only [show ch ≠ k + 1 by omega, ↓reduceIte]
              exact ⟨by omega, hch_eq⟩
          · rintro ⟨hch_lt, hch_eq⟩
            by_cases hchk : ch = k + 1
            · subst hchk
              simp only [↓reduceIte] at hch_eq
              have hc_eq : c = lbl := by
                have := List.append_cancel_left hch_eq
                exact (List.singleton_inj.mp this).symm
              left; rw [hc_eq]
            · simp only [hchk, ↓reduceIte] at hch_eq
              right; exact ⟨by omega, hch_eq⟩
        · simp only [hup, ↓reduceIte]
          obtain ⟨huv, huf, hucard, hulk⟩ := hch_inv u (by omega)
          refine ⟨huv, huf, hucard, fun c ch => ?_⟩
          rw [hulk, hV'_get u, hV'_get ch]
          simp only [huk, ↓reduceIte]
          constructor
          · rintro ⟨hch_lt, hch_eq⟩
            simp only [show ch ≠ k + 1 by omega, ↓reduceIte]
            exact ⟨by omega, hch_eq⟩
          · rintro ⟨hch_lt, hch_eq⟩
            by_cases hchk : ch = k + 1
            · subst hchk
              simp only [↓reduceIte] at hch_eq
              have hpar_eq : V.getD pId [] = V.getD u [] := by
                have h1 := congrArg List.dropLast hch_eq
                simpa [List.dropLast_concat] using h1
              have hV_nd : V.Nodup := shtBuild_nodup (validSHTSeq_take_trieSHTSeq T k)
              have hu_eq_p : u = pId := by
                have hu' : V.getD u [] = V[u]'(by omega) := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some]
                have hp' : V.getD pId [] = V[pId]'(by omega) := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                    Option.getD_some]
                rw [hu', hp'] at hpar_eq
                have hfin : (⟨pId, by omega⟩ : Fin V.length) = ⟨u, by omega⟩ :=
                  (List.nodup_iff_injective_getElem.mp hV_nd) hpar_eq
                have hval := congrArg Fin.val hfin; dsimp only at hval; omega
              exact absurd hu_eq_p hup
            · simp only [hchk, ↓reduceIte] at hch_eq
              exact ⟨by omega, hch_eq⟩
    · change stWalk ≤ (depP - 0 + 1) *
        (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 16) at hstWalk_le
      change st.steps ≤ k *
        ((h + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18)) + 1 at hst_le
      change st.steps + stWalk +
        avlMapInsertSteps (st.children.getD pId .nil) lbl (k + 1) + 1 ≤
        (k + 1) * ((h + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18)) + 1
      have hstep_k : stWalk + avlMapInsertSteps (st.children.getD pId .nil) lbl (k + 1) + 1 ≤
          (h + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) := by
        have h1 : (depP - 0 + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 16) ≤
            h * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 16) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (h + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) =
            h * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 16) +
            2 * h + (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) := by
          rw [Nat.add_mul, Nat.one_mul]
          have : h * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) =
              h * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 16) + 2 * h := by
            have heq : 15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18 =
                (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 16) + 2 := by omega
            rw [heq, Nat.mul_add, Nat.mul_comm h 2]
          omega
        omega
      rw [Nat.succ_mul]; omega

/-! ### Section 3: Exact Maximal Reach Pointers (`computeTrieMrp`) and `TrieCPHIndex` -/

/-- Walk down edge-sorted `CPH(T)` from `cur` at depth `d` using `pdRA` and `findChildEdge`
to locate `shtMrp (trieSHTSeq T) (v - 1)`. Returns `(mrpId, steps)`. -/
def mrpWalkAux (T : RevTrie α) (pdRA : PDRandomAccessDS α)
    (edges : List TreeEdge) (edgeStart : List ℕ) (x : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, cur, _ => (cur, 1)
  | fuel + 1, cur, d =>
    let (c, stPD) := pdRandomAccessQuery T pdRA x (d + 1)
    let (chOpt, stCh) := findChildEdge edges edgeStart cur c
    match chOpt with
    | some ch =>
      let (res, stRec) := mrpWalkAux T pdRA edges edgeStart x fuel ch (d + 1)
      (res, stPD + stCh + 1 + stRec)
    | none => (cur, stPD + stCh + 1)

/-- Compute `mrpNode` for FP-nodes `0 .. k` (`mrpNode[0] = 0`). Returns `(mrpNode, steps)`. -/
def computeTrieMrpAux (T : RevTrie α) (fpT : FPTrieData) (pdRA : PDRandomAccessDS α)
    (edges : List TreeEdge) (edgeStart : List ℕ) : ℕ → List ℕ × ℕ
  | 0 => ([0], 1)
  | k + 1 =>
    let (prev, stPrev) := computeTrieMrpAux T fpT pdRA edges edgeStart k
    let x := fpT.repNode.getD (k + 1) 0
    let L := T.depth.getD x 0
    let (mId, stW) := mrpWalkAux T pdRA edges edgeStart x L 0 0
    (prev ++ [mId], stPrev + stW + 1)

/-- Specification of `mrpWalkAux` on a `ValidCPHTree (cphTrie T)`. -/
private theorem mrpWalkAux_spec (T : RevTrie α) {pdRA : PDRandomAccessDS α}
    (hpd : PDRandomAccessSpec T pdRA) {parent depth edgeLabel : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ}
    (ht : ValidCPHTree (cphTrie T) parent depth edgeLabel edges edgeStart)
    {k : ℕ} (hk : k < (trieSHTSeq T).length) :
    let fpT := buildFpTrie T
    let x := fpT.repNode.getD (k + 1) 0
    let w := (trieSHTSeq T)[k]
    let V := cphTrie T
    let h := shtHeight V
    ∀ fuel cur d,
      cur < V.length →
      d ≤ w.length →
      fuel = w.length - d →
      V.getD cur [] = w.take d →
      let (mId, stW) := mrpWalkAux T pdRA edges edgeStart x fuel cur d
      mId < V.length ∧
      V.getD mId [] = shtMrp (trieSHTSeq T) k ∧
      stW ≤ (h - d + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) := by
  set fpT := buildFpTrie T
  have hfp : FPTrieSpec T fpT := buildFpTrie_spec T
  set W := trieSHTSeq T
  set x := fpT.repNode.getD (k + 1) 0
  set w := W[k]
  set V := cphTrie T
  set h := shtHeight V
  have hW_len : W.length = fpT.numFPNodes - 1 := length_trieSHTSeq T
  have hx_lt : x < T.numNodes := (hfp.2.2.2.2.2.2.2.2.2.2.2.2.1 (k + 1) (by omega)).1
  have hw_eq : w = pd (triePathStr T x) := getElem_trieSHTSeq T hk
  have hV_closed : ∀ u ∈ V, ∀ p, p <+: u → p ∈ V := cphTrie_prefix_closed T
  have hmrp_sp := shtMrp_spec W hk
  have hmrp_mem_V : shtMrp W k ∈ V := by dsimp only [V]; rw [cphTrie_eq_shtBuild]; exact hmrp_sp.1
  have hmrp_len_le : (shtMrp W k).length ≤ h := length_le_shtHeight hmrp_mem_V
  dsimp only
  intro fuel
  induction fuel with
  | zero =>
    intro cur d hcur hd hfuel hcur_eq
    unfold mrpWalkAux; dsimp only
    have hd_eq : d = w.length := by omega
    have hcur_w : V.getD cur [] = w := by rw [hcur_eq, hd_eq, List.take_length]
    have hw_mem : w ∈ V := by
      rw [← hcur_w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur, Option.getD_some]
      exact List.getElem_mem hcur
    have h1 : w <+: shtMrp W k :=
      hmrp_sp.2.2.2 w (by rw [← cphTrie_eq_shtBuild]; exact hw_mem) (List.prefix_refl w)
    have h2 : shtMrp W k <+: w := hmrp_sp.2.1
    have heq : shtMrp W k = w := h2.eq_of_length (le_antisymm h2.length_le h1.length_le)
    have hhd : d ≤ h := by
      have hlen := length_le_shtHeight hw_mem
      omega
    refine ⟨hcur, hcur_w.trans heq.symm, ?_⟩
    have : 1 ≤ (h - d + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) :=
      Nat.mul_pos (by omega) (by omega)
    omega
  | succ f ih =>
    intro cur d hcur hd hfuel hcur_eq
    have hd_lt : d < w.length := by omega
    have hdw_le : d + 1 ≤ T.depth.getD x 0 := by
      rw [hw_eq, length_pd, length_triePathStr] at hd_lt; omega
    have hq := hpd.2.2.2 x (d + 1) hx_lt (by omega) hdw_le
    rcases hq_eq : pdRandomAccessQuery T pdRA x (d + 1) with ⟨c, stPD⟩
    rw [hq_eq] at hq; dsimp only at hq
    obtain ⟨hc_eq, hstPD_le⟩ := hq
    have hc_get : c = w[d]'hd_lt := by
      rw [hc_eq, Nat.add_sub_cancel, pdAt_take (triePathStr T x) (by omega)]
      simp only [hw_eq, getElem_pd]
    have hfc := findChildEdge_spec ht hcur c
    rcases hfc_eq : findChildEdge edges edgeStart cur c with ⟨chOpt, stCh⟩
    rw [hfc_eq] at hfc; dsimp only at hfc
    obtain ⟨hfc_some, hfc_none, hstCh_le⟩ := hfc
    have hcur_mem : V.getD cur [] ∈ V := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcur, Option.getD_some]
      exact List.getElem_mem hcur
    have hcur_dep_le : depth.getD cur 0 ≤ h := by
      rw [ht.2.2.2.2.2.2.1 cur hcur]; exact length_le_shtHeight hcur_mem
    have hd_le_h : d ≤ h := by
      have := length_le_shtHeight hcur_mem
      rw [hcur_eq, List.length_take] at this; omega
    have hstCh_h : stCh ≤ 2 * Nat.log 2 (h + 2) + 2 := by
      have hlog : Nat.log 2 (depth.getD cur 0 + 1) ≤ Nat.log 2 (h + 2) :=
        Nat.log_mono_right (by omega)
      omega
    unfold mrpWalkAux
    rw [hq_eq]; dsimp only
    rw [hfc_eq]; dsimp only
    cases chOpt with
    | none =>
      dsimp only
      have hnot : w.take (d + 1) ∉ V := by
        have h1 := hfc_none.mp rfl
        rwa [hcur_eq, hc_get, ← List.take_succ_eq_append_getElem hd_lt] at h1
      have hmrp_eq : V.getD cur [] = shtMrp W k := by
        have hpref1 : V.getD cur [] <+: shtMrp W k := by
          refine hmrp_sp.2.2.2 _ (by rw [← cphTrie_eq_shtBuild]; exact hcur_mem) ?_
          rw [hcur_eq]; exact List.take_prefix d w
        have hmrp_take : shtMrp W k = w.take (shtMrp W k).length := by
          obtain ⟨r, hr⟩ := hmrp_sp.2.1
          change shtMrp W k = W[k].take (shtMrp W k).length
          rw [← hr, List.take_left]
        have hlen_le : (shtMrp W k).length ≤ d := by
          by_contra hgt
          have hsub : w.take (d + 1) <+: shtMrp W k := by
            rw [hmrp_take, ← Nat.min_eq_left (show d + 1 ≤ (shtMrp W k).length by omega),
              ← List.take_take]
            exact List.take_prefix _ _
          exact hnot (hV_closed _ hmrp_mem_V _ hsub)
        have hcur_len : (V.getD cur []).length = d := by
          rw [hcur_eq, List.length_take]; omega
        exact hpref1.eq_of_length (le_antisymm hpref1.length_le (by omega))
      refine ⟨hcur, hmrp_eq, ?_⟩
      change stPD + stCh + 1 ≤ (h - d + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18)
      have h1 : 1 * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) ≤
          (h - d + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    | some ch =>
      dsimp only
      obtain ⟨hch_lt, hch_path⟩ := (hfc_some ch).mp rfl
      have hch_eq : V.getD ch [] = w.take (d + 1) := by
        rw [hch_path, hcur_eq, hc_get, ← List.take_succ_eq_append_getElem hd_lt]
      have hd1_le_h : d + 1 ≤ h := by
        have hch_mem : V.getD ch [] ∈ V := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hch_lt, Option.getD_some]
          exact List.getElem_mem hch_lt
        have := length_le_shtHeight hch_mem
        rw [hch_eq, List.length_take] at this; omega
      have hrec := ih ch (d + 1) hch_lt (by omega) (by omega) hch_eq
      rcases hrec_eq : mrpWalkAux T pdRA edges edgeStart x f ch (d + 1) with ⟨mId, stRec⟩
      rw [hrec_eq] at hrec; dsimp only at hrec ⊢
      obtain ⟨hm1, hm2, hm3⟩ := hrec
      change stRec ≤ (h - (d + 1) + 1) *
        (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) at hm3
      have hmul : (h - d + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) =
          (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) +
          (h - (d + 1) + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) := by
        have hsub : h - d + 1 = 1 + (h - (d + 1) + 1) := by omega
        rw [hsub, Nat.add_mul, Nat.one_mul]
      refine ⟨hm1, hm2, ?_⟩
      change stPD + stCh + 1 + stRec ≤
        (h - d + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18)
      omega

/-- Complete Cartesian-tree position heap index for a reversed trie `T` (Theorem 3,
`main.tex:961-1043`), supporting `O(N(σ_T + 1))` stored space and `O(m(σ_P σ_T + log min{m, h}) +
occ)` pattern matching (Theorem 5). -/
structure TrieCPHIndex (α : Type*) where
  /-- Number of FP-trie nodes `N' ≤ N` (also number of nodes in `CPH(T)`). -/
  numFPNodes : ℕ
  /-- Constructed FP-trie `T_FP` with equivalence-class slices (`O(N)` space). -/
  fpTrie : FPTrieData
  /-- `O(1)`-query Bender–Farach-Colton level ancestor structure on `T_FP` (`O(N')` space). -/
  laFP : LevelAncestorDS
  /-- Repaired Lemma 8 random-access `PD` data structure on `T` (`O(N(σ_T + 1))` space). -/
  pdRA : PDRandomAccessDS α
  /-- Parent array of `CPH(T)` (`N'` entries). -/
  cphParent : List ℕ
  /-- Depth array of `CPH(T)` (`N'` entries). -/
  cphDepth : List ℕ
  /-- Incoming edge-label array of `CPH(T)` (`N'` entries). -/
  cphEdgeLabel : List ℕ
  /-- Edge-sorted adjacency array of `CPH(T)` (`N' - 1` entries). -/
  cphEdges : List TreeEdge
  /-- CSR offset array for `cphEdges` (`N' + 1` entries). -/
  cphEdgeStart : List ℕ
  /-- Euler tour preorder node array of `CPH(T)` (`N'` entries). -/
  order : List ℕ
  /-- Euler entry times (`N'` entries). -/
  tin : List ℕ
  /-- Euler exit times (`N'` entries). -/
  tout : List ℕ
  /-- Maximal reach pointer IDs (`N'` entries; `mrpNode[v]` = ID of `shtMrp W_T (v - 1)`). -/
  mrpNode : List ℕ
  /-- Height `h = shtHeight (cphTrie T)` of `CPH(T)`. -/
  cphHeight : ℕ
  /-- Total elementary preprocessing steps. -/
  buildSteps : ℕ
  /-- Total stored space (`O(N(σ_T + 1))`). -/
  space : ℕ

/-- Build the complete `TrieCPHIndex` for a reversed trie `T`. -/
def buildTrieIndex (T : RevTrie α) : TrieCPHIndex α :=
  let fpT := buildFpTrie T
  let N' := fpT.numFPNodes
  let laFP := buildLevelAncestor fpT.fpParent fpT.fpDepth fpT.fpEdges fpT.fpEdgeStart N'
  let pdRA := buildPDRandomAccess T
  let cphSt := buildTrieCPHAux T fpT pdRA (N' - 1)
  let sortedCPH := sortTreeEdges cphSt.parent cphSt.edgeLabel N' N'
  let euler := computeEulerTour sortedCPH.edges sortedCPH.edgeStart N'
  let (mrpNode, stMrp) :=
    computeTrieMrpAux T fpT pdRA sortedCPH.edges sortedCPH.edgeStart (N' - 1)
  let h := cphSt.depth.foldl max 0
  let treeSp := cphSt.parent.length + cphSt.depth.length + cphSt.edgeLabel.length +
    sortedCPH.edges.length + sortedCPH.edgeStart.length + euler.order.length +
    euler.tin.length + euler.tout.length + mrpNode.length
  { numFPNodes := N'
    fpTrie := fpT
    laFP := laFP
    pdRA := pdRA
    cphParent := cphSt.parent
    cphDepth := cphSt.depth
    cphEdgeLabel := cphSt.edgeLabel
    cphEdges := sortedCPH.edges
    cphEdgeStart := sortedCPH.edgeStart
    order := euler.order
    tin := euler.tin
    tout := euler.tout
    mrpNode := mrpNode
    cphHeight := h
    buildSteps := fpT.buildSteps + laFP.buildSteps + pdRA.buildSteps + cphSt.steps +
      sortedCPH.steps + euler.steps + stMrp + N'
    space := fpT.space + laFP.space + pdRA.space + treeSp }

/-- Complete specification of `TrieCPHIndex` (Theorem 3, `main.tex:961-1043`). -/
@[expose] def TrieCPHIndexSpec (T : RevTrie α) (idx : TrieCPHIndex α) : Prop :=
  let W := trieSHTSeq T
  let V := cphTrie T
  let h := shtHeight V
  idx.numFPNodes = (buildFpTrie T).numFPNodes ∧
  idx.fpTrie = buildFpTrie T ∧
  FPTrieSpec T idx.fpTrie ∧
  LevelAncestorSpec idx.fpTrie.fpParent idx.fpTrie.fpDepth idx.numFPNodes idx.laFP ∧
  PDRandomAccessSpec T idx.pdRA ∧
  ValidCPHTree V idx.cphParent idx.cphDepth idx.cphEdgeLabel idx.cphEdges idx.cphEdgeStart ∧
  idx.cphParent.length = idx.numFPNodes ∧
  idx.cphDepth.length = idx.numFPNodes ∧
  idx.cphEdgeLabel.length = idx.numFPNodes ∧
  idx.mrpNode.length = idx.numFPNodes ∧
  idx.order.length = idx.numFPNodes ∧
  idx.order.Nodup ∧
  (∀ v, v ∈ idx.order ↔ v < idx.numFPNodes) ∧
  idx.tin.length = idx.numFPNodes ∧
  idx.tout.length = idx.numFPNodes ∧
  (∀ u < idx.numFPNodes, idx.tin.getD u 0 < idx.tout.getD u 0 ∧
    idx.tout.getD u 0 ≤ idx.numFPNodes) ∧
  (∀ t < idx.numFPNodes, idx.tin.getD (idx.order.getD t 0) 0 = t) ∧
  (∀ u < idx.numFPNodes, ∀ v < idx.numFPNodes,
    V.getD u [] <+: V.getD v [] ↔
      idx.tin.getD u 0 ≤ idx.tin.getD v 0 ∧ idx.tin.getD v 0 < idx.tout.getD u 0) ∧
  (∀ k, 1 ≤ k → k < idx.numFPNodes →
    idx.mrpNode.getD k 0 < idx.numFPNodes ∧
    V.getD (idx.mrpNode.getD k 0) [] = shtMrp W (k - 1)) ∧
  idx.cphHeight = h ∧
  idx.space ≤ 190 * T.numNodes * (trieAlphabetSize T + 1) + 10 ∧
  idx.buildSteps ≤
    2 * T.numNodes * (h + 1) * (15 * trieAlphabetSize T + 2 * Nat.log 2 (h + 2) + 18) +
      160 * T.numNodes * (trieAlphabetSize T + 1) + 80 * T.numNodes + 30

/-- Helper: `IsTreeAnc` on `cphParent` coincides with prefix order on `cphTrie T`. -/
private theorem isTreeAnc_iff_prefix_cphTrie {V : List (List ℕ)} {parent depth edgeLabel : List ℕ}
    (hnd : V.Nodup)
    (hpar : ∀ u, 1 ≤ u → u < V.length →
      parent.getD u 0 < u ∧ depth.getD u 0 = depth.getD (parent.getD u 0) 0 + 1)
    (hnp : ∀ u < V.length, nodePath parent depth edgeLabel u = V.getD u []) :
    ∀ u < V.length, ∀ v < V.length,
      IsTreeAnc parent u v ↔ V.getD u [] <+: V.getD v [] := by
  have hstep_pref : ∀ v, 1 ≤ v → v < V.length →
      V.getD (parent.getD v 0) [] <+: V.getD v [] := fun v hv1 hv => by
    rw [← hnp v hv, ← hnp (parent.getD v 0) (Nat.lt_trans (hpar v hv1 hv).1 hv)]
    rw [nodePath_eq_parent_append (by omega) (hpar v hv1 hv).2]
    exact List.prefix_append _ _
  have hget_inj : ∀ a < V.length, ∀ b < V.length, V.getD a [] = V.getD b [] → a = b := by
    intro a ha b hb heq
    have ha' : V.getD a [] = V[a]'ha := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
    have hb' : V.getD b [] = V[b]'hb := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    rw [ha', hb'] at heq
    have hfin : (⟨a, ha⟩ : Fin V.length) = ⟨b, hb⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) heq
    exact congrArg Fin.val hfin
  intro u hu v hv
  constructor
  · intro hanc
    induction hanc with
    | refl => exact List.prefix_refl _
    | step hv0 hrest ih =>
      rename_i w
      have hpw_lt := (hpar w (by omega) hv).1
      exact (ih (Nat.lt_trans hpw_lt hv)).trans (hstep_pref w (by omega) hv)
  · intro hpref
    induction v using Nat.strongRecOn with
    | ind v ih =>
      rcases Nat.eq_or_lt_of_le hpref.length_le with hlen | hlt
      · have heq := hpref.eq_of_length hlen
        have huv : u = v := hget_inj u hu v hv heq
        rw [huv]; exact IsTreeAnc.refl _
      · have hv1 : 1 ≤ v := by
          by_contra h0; have hv0 : v = 0 := by omega
          subst hv0
          have hdv : (V.getD 0 []).length = 0 := by
            rw [← hnp 0 hv, nodePath_zero]; rfl
          omega
        have hp_lt := (hpar v hv1 hv).1
        have hp_pref : V.getD u [] <+: V.getD (parent.getD v 0) [] := by
          have hveq : V.getD v [] = V.getD (parent.getD v 0) [] ++ [edgeLabel.getD v 0] := by
            rw [← hnp v hv, ← hnp (parent.getD v 0) (Nat.lt_trans hp_lt hv)]
            exact nodePath_eq_parent_append (by omega) (hpar v hv1 hv).2
          have hlen_p : (V.getD (parent.getD v 0) []).length = (V.getD v []).length - 1 := by
            rw [hveq, List.length_append, List.length_singleton]; omega
          have htake_u : V.getD u [] = (V.getD v []).take (V.getD u []).length := by
            obtain ⟨r, hr⟩ := hpref; rw [← hr, List.take_left]
          have htake_p :
              V.getD (parent.getD v 0) [] = (V.getD v []).take ((V.getD v []).length - 1) := by
            rw [hveq, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]
          have hle_len : (V.getD u []).length ≤ (V.getD v []).length - 1 := by omega
          rw [htake_u, htake_p, ← Nat.min_eq_left hle_len, ← List.take_take]
          exact List.take_prefix _ _
        exact IsTreeAnc.step (by omega) (ih (parent.getD v 0) hp_lt (Nat.lt_trans hp_lt hv) hp_pref)

/-- Helper: specification of `computeTrieMrpAux`. -/
private theorem computeTrieMrpAux_spec (T : RevTrie α) {pdRA : PDRandomAccessDS α}
    (hpd : PDRandomAccessSpec T pdRA) {parent depth edgeLabel : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ}
    (ht : ValidCPHTree (cphTrie T) parent depth edgeLabel edges edgeStart) :
    ∀ k ≤ (trieSHTSeq T).length,
      let (mrpNode, st) :=
        computeTrieMrpAux T (buildFpTrie T) pdRA edges edgeStart k
      mrpNode.length = k + 1 ∧
      (∀ v, 1 ≤ v → v ≤ k →
        mrpNode.getD v 0 < (cphTrie T).length ∧
        (cphTrie T).getD (mrpNode.getD v 0) [] = shtMrp (trieSHTSeq T) (v - 1)) ∧
      st ≤ k * ((shtHeight (cphTrie T) + 1) *
        (15 * trieAlphabetSize T + 2 * Nat.log 2 (shtHeight (cphTrie T) + 2) + 18) + 1) + 1
  | 0, _ => by
    simp only [computeTrieMrpAux, List.length_singleton, Nat.zero_mul, Nat.zero_add, le_refl,
      and_true, true_and]
    intro _ h1 h2; omega
  | k + 1, hk => by
    have ih := computeTrieMrpAux_spec T hpd ht k (by omega)
    rcases hprev : computeTrieMrpAux T (buildFpTrie T) pdRA edges edgeStart k with ⟨prev, stPrev⟩
    rw [hprev] at ih; dsimp only at ih
    obtain ⟨hpl, hall, hstP⟩ := ih
    have hw_len : ((trieSHTSeq T)[k]'(by omega)).length =
        T.depth.getD ((buildFpTrie T).repNode.getD (k + 1) 0) 0 := by
      rw [getElem_trieSHTSeq T (by omega), length_pd, length_triePathStr]
    have hwalk := mrpWalkAux_spec T hpd ht (by omega : k < (trieSHTSeq T).length)
      (T.depth.getD ((buildFpTrie T).repNode.getD (k + 1) 0) 0) 0 0
      ht.1 (Nat.zero_le _) (by omega) (by rw [ht.2.2.1]; rfl)
    rcases hwalk_eq : mrpWalkAux T pdRA edges edgeStart
        ((buildFpTrie T).repNode.getD (k + 1) 0)
        (T.depth.getD ((buildFpTrie T).repNode.getD (k + 1) 0) 0) 0 0 with ⟨mId, stW⟩
    rw [hwalk_eq] at hwalk; dsimp only at hwalk
    obtain ⟨hm_lt, hm_eq, hstW⟩ := hwalk
    unfold computeTrieMrpAux
    rw [hprev]; dsimp only
    rw [hwalk_eq]; dsimp only
    refine ⟨by simp [hpl], fun v hv1 hvk => ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hvk with hlt | rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
        exact hall v hv1 (by omega)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpl,
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact ⟨hm_lt, hm_eq⟩
    · rw [Nat.sub_zero] at hstW
      rw [Nat.succ_mul]; omega

/-- Helper: `depth.foldl max 0 = shtHeight V` whenever `depth.length = V.length` and
`depth[u] = (V[u]).length`. -/
private theorem depth_foldl_max_eq_shtHeight (V : List (List ℕ)) (depth : List ℕ)
    (hlen : depth.length = V.length)
    (hdep : ∀ u < V.length, depth.getD u 0 = (V.getD u []).length) :
    depth.foldl max 0 = shtHeight V := by
  have heq : depth = V.map List.length := by
    refine List.ext_getElem (by rw [hlen, List.length_map]) fun i hi _ => ?_
    have hiV : i < V.length := by omega
    rw [List.getElem_map]
    have h1 := hdep i hiV
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiV, Option.getD_some] at h1
    exact h1
  rw [heq, shtHeight_eq]

/-- Arithmetic bound helper for `buildTrieIndex_spec` (isolated from local `let` context). -/
private theorem trieIndex_space_steps_bounds
    (N N' sig h fpSp laSp pdSp l1 l2 l3 l4 l5 l6 l7 l8 l9
      fpSt laSt pdSt cphSt seSt etSt mrpSt : ℕ)
    (hN1 : 1 ≤ N) (hN'1 : 1 ≤ N') (hN'N : N' ≤ N)
    (hfpSp : fpSp ≤ 9 * N + 2) (hlaSp : laSp ≤ 21 * N')
    (hpdSp : pdSp ≤ 150 * N * (sig + 1) + 4)
    (hl1 : l1 = N') (hl2 : l2 = N') (hl3 : l3 = N') (hl4 : l4 = N' - 1) (hl5 : l5 = N' + 1)
    (hl6 : l6 = N') (hl7 : l7 = N') (hl8 : l8 = N') (hl9 : l9 = N')
    (hfpSt : fpSt ≤ N * (3 * sig + 29) + 8)
    (hlaSt : laSt ≤ 31 * N' + 2)
    (hpdSt : pdSt ≤ 150 * N * (sig + 1) + 12)
    (hcphSt : cphSt ≤ (N' - 1) * ((h + 1) * (15 * sig + 2 * Nat.log 2 (h + 2) + 18)) + 1)
    (hseSt : seSt ≤ 7 * N' + 2 * N' + 2)
    (hetSt : etSt = 2 * N')
    (hmrpSt : mrpSt ≤ (N' - 1) * ((h + 1) * (15 * sig + 2 * Nat.log 2 (h + 2) + 18) + 1) + 1) :
    fpSp + laSp + pdSp + (l1 + l2 + l3 + l4 + l5 + l6 + l7 + l8 + l9) ≤
      190 * N * (sig + 1) + 10 ∧
    fpSt + laSt + pdSt + cphSt + seSt + etSt + mrpSt + N' ≤
      2 * N * (h + 1) * (15 * sig + 2 * Nat.log 2 (h + 2) + 18) +
        160 * N * (sig + 1) + 80 * N + 30 := by
  set B := (h + 1) * (15 * sig + 2 * Nat.log 2 (h + 2) + 18)
  have hN_mul : N ≤ N * (sig + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos _)
  have hsp1 : 190 * N * (sig + 1) = 190 * (N * (sig + 1)) := Nat.mul_assoc _ _ _
  have hsp2 : 150 * N * (sig + 1) = 150 * (N * (sig + 1)) := Nat.mul_assoc _ _ _
  have hsp3 : 160 * N * (sig + 1) = 160 * (N * (sig + 1)) := Nat.mul_assoc _ _ _
  have hfp_mul : N * (3 * sig + 29) = 3 * (N * (sig + 1)) + 26 * N := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm N 3 sig, Nat.mul_add]
    omega
  have hcph_le : (N' - 1) * B ≤ N * B := Nat.mul_le_mul_right B (by omega)
  have hmrp_le : (N' - 1) * (B + 1) ≤ N * B + N := by
    rw [Nat.mul_add, Nat.mul_one]
    have h1 := Nat.mul_le_mul_right B (show N' - 1 ≤ N by omega)
    omega
  have h2NB : 2 * N * (h + 1) * (15 * sig + 2 * Nat.log 2 (h + 2) + 18) = 2 * (N * B) := by
    dsimp only [B]; rw [Nat.mul_assoc, Nat.mul_assoc]
  exact ⟨by omega, by omega⟩

/-- Helper building `ValidCPHTree` from `TrieCPHBuildInv` and `sortTreeEdges`. -/
private theorem validCPHTree_of_build (T : RevTrie α) {N' : ℕ}
    {cphSt : TrieCPHBuildState} {sortedCPH : SortedTreeEdges}
    (hN'1 : 1 ≤ N') (hV_len : (cphTrie T).length = N')
    (hV_eq : shtBuild ((trieSHTSeq T).take (N' - 1)) = cphTrie T)
    (hcph_inv : TrieCPHBuildInv T (N' - 1) cphSt)
    (hse_eq : sortedCPH = sortTreeEdges cphSt.parent cphSt.edgeLabel N' N') :
    ValidRootedTreeSlices cphSt.parent cphSt.depth sortedCPH.edges sortedCPH.edgeStart N' ∧
    ValidCPHTree (cphTrie T) cphSt.parent cphSt.depth cphSt.edgeLabel
      sortedCPH.edges sortedCPH.edgeStart ∧
    sortedCPH.edges.length = N' - 1 ∧
    sortedCPH.edgeStart.length = N' + 1 ∧
    sortedCPH.steps ≤ 7 * N' + 2 * N' + 2 := by
  obtain ⟨hnum, hplen, hdlen, helen, _, hp0, hd0, hpar_inv, hnp_inv, hdep_inv, _, _⟩ := hcph_inv
  rw [hV_eq] at hnp_inv hdep_inv
  have hN'_sub : N' - 1 + 1 = N' := by omega
  rw [hN'_sub] at hnum hplen hdlen helen hpar_inv hnp_inv hdep_inv
  have hpar_prop : ∀ v, 1 ≤ v → v < N' →
      cphSt.parent.getD v 0 < v ∧
      cphSt.depth.getD v 0 = cphSt.depth.getD (cphSt.parent.getD v 0) 0 + 1 ∧
      cphSt.edgeLabel.getD v 0 < N' := by
    intro v hv1 hv
    obtain ⟨h1, h2, h3⟩ := hpar_inv v hv1 hv
    have hdep_le_u : ∀ w < N', cphSt.depth.getD w 0 ≤ w := by
      intro w
      induction w using Nat.strongRecOn with
      | ind w ih =>
        intro hw
        rcases Nat.eq_zero_or_pos w with rfl | hw1
        · rw [hd0]
        · obtain ⟨ha, hb, _⟩ := hpar_inv w hw1 hw
          have := ih (cphSt.parent.getD w 0) ha (Nat.lt_trans ha hw)
          omega
    have := hdep_le_u (cphSt.parent.getD v 0) (Nat.lt_trans h1 hv)
    exact ⟨h1, h2, by omega⟩
  have hvalid_cph : ValidRootedTreeSlices cphSt.parent cphSt.depth
      sortedCPH.edges sortedCPH.edgeStart N' := by
    rw [hse_eq]
    exact validRootedTreeSlices_of_sortTreeEdges cphSt.parent cphSt.depth
      cphSt.edgeLabel N' N' hN'1 hd0 hpar_prop
  have hse := sortTreeEdges_spec cphSt.parent cphSt.edgeLabel N' N'
    (fun u hu1 hu => Nat.lt_trans (hpar_prop u hu1 hu).1 hu)
    (fun u hu1 hu => (hpar_prop u hu1 hu).2.2)
  rw [← hse_eq] at hse
  obtain ⟨hse_el, hse_esl, _, _, hse_rng, hse_mem, hse_nd, hse_sl, hse_in, hse_mono, hse_st⟩ := hse
  have hvalidCPH : ValidCPHTree (cphTrie T) cphSt.parent cphSt.depth cphSt.edgeLabel
      sortedCPH.edges sortedCPH.edgeStart := by
    refine ⟨by omega, nodup_cphTrie T, cphTrie_getD_zero T, cphTrie_prefix_closed T,
      cphTrie_entry_le T, fun u hu => hnp_inv u (by omega), fun u hu => hdep_inv u (by omega),
      fun u hu hu0 => by
        obtain ⟨h1, h2, _⟩ := hpar_prop u (by omega) (by omega)
        exact ⟨by omega, h2⟩,
      fun u hu => ⟨(hse_rng u (by omega)).1, by rw [hse_el]; exact (hse_rng u (by omega)).2⟩,
      fun u hu k hlo hhi => ?_, fun u hu v hv hv0 hpar_v => ?_,
      fun u hu p q hlo hpq hhi => ?_⟩
    · have hk_lt : k < sortedCPH.edges.length :=
        lt_of_lt_of_le hhi (hse_el.symm ▸ (hse_rng u (by omega)).2)
      have hmem_k : sortedCPH.edges.getD k (0, 0, 0) ∈ sortedCPH.edges := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
        exact List.getElem_mem hk_lt
      obtain ⟨h1, h2, h3, h4⟩ := (hse_mem _).mp hmem_k
      have hp_eq : (sortedCPH.edges.getD k (0, 0, 0)).1 = u := hse_sl u (by omega) k hlo hhi
      have hpar_eq : cphSt.parent.getD (sortedCPH.edges.getD k (0, 0, 0)).2.2 0 = u :=
        h3.symm.trans hp_eq
      have hnp_c := @nodePath_eq_parent_append cphSt.parent cphSt.depth cphSt.edgeLabel
        (sortedCPH.edges.getD k (0, 0, 0)).2.2 (by omega)
        (hpar_prop _ h1 h2).2.1
      rw [hnp_inv _ h2, hpar_eq, hnp_inv u (by omega), ← h4] at hnp_c
      exact ⟨hp_eq, h1, by omega, hpar_eq, h4.symm, hnp_c⟩
    · have huN' : u < N' := by omega
      have hvN' : v < N' := by omega
      have hm_e : (u, cphSt.edgeLabel.getD v 0, v) ∈ sortedCPH.edges :=
        (hse_mem _).mpr ⟨Nat.pos_of_ne_zero hv0, hvN', hpar_v.symm, rfl⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm_e
      have hk_gd : sortedCPH.edges.getD k (0, 0, 0) = (u, cphSt.edgeLabel.getD v 0, v) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hget]
      obtain ⟨hlo, hhi⟩ := hse_in u huN' k (by omega) (by rw [hk_gd])
      exact ⟨k, hlo, hhi, hk_gd⟩
    · have hp_lt : p < sortedCPH.edges.length :=
        lt_of_lt_of_le (lt_trans hpq hhi) (hse_el.symm ▸ (hse_rng u (by omega)).2)
      have hq_lt : q < sortedCPH.edges.length :=
        lt_of_lt_of_le hhi (hse_el.symm ▸ (hse_rng u (by omega)).2)
      have hle_lbl := hse_mono u (by omega) p q hlo hpq hhi
      have hne_lbl : (sortedCPH.edges.getD p (0, 0, 0)).2.1 ≠
          (sortedCPH.edges.getD q (0, 0, 0)).2.1 := by
        intro heq_lbl
        have hmem_p : sortedCPH.edges.getD p (0, 0, 0) ∈ sortedCPH.edges := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt, Option.getD_some]
          exact List.getElem_mem hp_lt
        have hmem_q : sortedCPH.edges.getD q (0, 0, 0) ∈ sortedCPH.edges := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt, Option.getD_some]
          exact List.getElem_mem hq_lt
        obtain ⟨hp1, hp2, hp3, hp4⟩ := (hse_mem _).mp hmem_p
        obtain ⟨hq1, hq2, hq3, hq4⟩ := (hse_mem _).mp hmem_q
        have hpp := hse_sl u (by omega) p hlo (lt_trans hpq hhi)
        have hqp := hse_sl u (by omega) q (le_of_lt (lt_of_le_of_lt hlo hpq)) hhi
        have hpath_p : (cphTrie T).getD (sortedCPH.edges.getD p (0, 0, 0)).2.2 [] =
            (cphTrie T).getD u [] ++ [(sortedCPH.edges.getD p (0, 0, 0)).2.1] := by
          rw [← hnp_inv _ hp2, nodePath_eq_parent_append (by omega) (hpar_prop _ hp1 hp2).2.1,
            hp3.symm.trans hpp, hnp_inv u (by omega), ← hp4]
        have hpath_q : (cphTrie T).getD (sortedCPH.edges.getD q (0, 0, 0)).2.2 [] =
            (cphTrie T).getD u [] ++ [(sortedCPH.edges.getD q (0, 0, 0)).2.1] := by
          rw [← hnp_inv _ hq2, nodePath_eq_parent_append (by omega) (hpar_prop _ hq1 hq2).2.1,
            hq3.symm.trans hqp, hnp_inv u (by omega), ← hq4]
        have hpath_eq : (cphTrie T).getD (sortedCPH.edges.getD p (0, 0, 0)).2.2 [] =
            (cphTrie T).getD (sortedCPH.edges.getD q (0, 0, 0)).2.2 [] := by
          rw [hpath_p, hpath_q, heq_lbl]
        have hchild_eq : (sortedCPH.edges.getD p (0, 0, 0)).2.2 =
            (sortedCPH.edges.getD q (0, 0, 0)).2.2 := by
          have ha' : (cphTrie T).getD (sortedCPH.edges.getD p (0, 0, 0)).2.2 [] =
              (cphTrie T)[(sortedCPH.edges.getD p (0, 0, 0)).2.2]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hb' : (cphTrie T).getD (sortedCPH.edges.getD q (0, 0, 0)).2.2 [] =
              (cphTrie T)[(sortedCPH.edges.getD q (0, 0, 0)).2.2]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [ha', hb'] at hpath_eq
          have hfin :
              (⟨(sortedCPH.edges.getD p (0, 0, 0)).2.2, by omega⟩ : Fin (cphTrie T).length) =
              ⟨(sortedCPH.edges.getD q (0, 0, 0)).2.2, by omega⟩ :=
            (List.nodup_iff_injective_getElem.mp (nodup_cphTrie T)) hpath_eq
          exact congrArg Fin.val hfin
        have he_eq : sortedCPH.edges[p]'hp_lt = sortedCPH.edges[q]'hq_lt := by
          have hp_d : sortedCPH.edges.getD p (0, 0, 0) = sortedCPH.edges[p]'hp_lt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt, Option.getD_some]
          have hq_d : sortedCPH.edges.getD q (0, 0, 0) = sortedCPH.edges[q]'hq_lt := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt, Option.getD_some]
          rw [← hp_d, ← hq_d]
          ext <;> first | exact hpp.trans hqp.symm | exact heq_lbl | exact hchild_eq
        have hfin : (⟨p, hp_lt⟩ : Fin sortedCPH.edges.length) = ⟨q, hq_lt⟩ :=
          (List.nodup_iff_injective_getElem.mp hse_nd) he_eq
        have hval := congrArg Fin.val hfin; dsimp only at hval; omega
      omega
  exact ⟨hvalid_cph, hvalidCPH, hse_el, hse_esl, hse_st⟩

/-- Parameterized assembler avoiding `whnf` unfolding of `buildTrieIndex` sub-constructions. -/
private theorem mkTrieIndex_spec (T : RevTrie α)
    (fpT : FPTrieData) (laFP : LevelAncestorDS) (pdRA : PDRandomAccessDS α)
    (cphSt : TrieCPHBuildState) (sortedCPH : SortedTreeEdges) (euler : EulerTourResult)
    (mrpNode : List ℕ) (stMrp : ℕ)
    (hfp_eq : fpT = buildFpTrie T)
    (hfp : FPTrieSpec T fpT)
    (hlaFP : LevelAncestorSpec fpT.fpParent fpT.fpDepth fpT.numFPNodes laFP)
    (hpdRA : PDRandomAccessSpec T pdRA)
    (hcph_inv : TrieCPHBuildInv T (fpT.numFPNodes - 1) cphSt)
    (hse_eq : sortedCPH = sortTreeEdges cphSt.parent cphSt.edgeLabel fpT.numFPNodes fpT.numFPNodes)
    (het_eq : euler = computeEulerTour sortedCPH.edges sortedCPH.edgeStart fpT.numFPNodes)
    (hmrp_eq : (mrpNode, stMrp) =
      computeTrieMrpAux T fpT pdRA sortedCPH.edges sortedCPH.edgeStart (fpT.numFPNodes - 1)) :
    TrieCPHIndexSpec T
      { numFPNodes := fpT.numFPNodes
        fpTrie := fpT
        laFP := laFP
        pdRA := pdRA
        cphParent := cphSt.parent
        cphDepth := cphSt.depth
        cphEdgeLabel := cphSt.edgeLabel
        cphEdges := sortedCPH.edges
        cphEdgeStart := sortedCPH.edgeStart
        order := euler.order
        tin := euler.tin
        tout := euler.tout
        mrpNode := mrpNode
        cphHeight := cphSt.depth.foldl max 0
        buildSteps := fpT.buildSteps + laFP.buildSteps + pdRA.buildSteps + cphSt.steps +
          sortedCPH.steps + euler.steps + stMrp + fpT.numFPNodes
        space := fpT.space + laFP.space + pdRA.space +
          (cphSt.parent.length + cphSt.depth.length + cphSt.edgeLabel.length +
            sortedCPH.edges.length + sortedCPH.edgeStart.length + euler.order.length +
            euler.tin.length + euler.tout.length + mrpNode.length) } := by
  have hN1 : 1 ≤ T.numNodes := T.validTree.1
  have hN'1 : 1 ≤ fpT.numFPNodes := hfp.1
  have hN'N : fpT.numFPNodes ≤ T.numNodes := hfp.2.1
  have hW_len : (trieSHTSeq T).length = fpT.numFPNodes - 1 := by
    rw [length_trieSHTSeq, ← hfp_eq]
  have hV_len : (cphTrie T).length = fpT.numFPNodes := by
    rw [cphTrie_eq_shtBuild, length_shtBuild, hW_len]; omega
  have hV_eq : shtBuild ((trieSHTSeq T).take (fpT.numFPNodes - 1)) = cphTrie T := by
    rw [← hW_len, List.take_length, cphTrie_eq_shtBuild]
  obtain ⟨hvalid_cph, hvalidCPH, hse_el, hse_esl, hse_st⟩ :=
    validCPHTree_of_build T hN'1 hV_len hV_eq hcph_inv hse_eq
  obtain ⟨_, hplen, hdlen, helen, _, _, _, hpar_inv, hnp_inv, hdep_inv, _, hcph_st⟩ := hcph_inv
  rw [hV_eq] at hnp_inv hdep_inv
  have hN'_sub : fpT.numFPNodes - 1 + 1 = fpT.numFPNodes := by omega
  rw [hN'_sub] at hplen hdlen helen hpar_inv hnp_inv hdep_inv
  have het := computeEulerTour_spec hvalid_cph
  rw [← het_eq] at het
  obtain ⟨het_ol, het_nd, het_mem, het_tl, het_tol, het_rng, het_idx, het_anc, het_st⟩ := het
  have hmrp := computeTrieMrpAux_spec T hpdRA hvalidCPH (fpT.numFPNodes - 1) (by omega)
  rw [← hfp_eq, ← hmrp_eq] at hmrp; dsimp only at hmrp
  obtain ⟨hmrp_l, hmrp_all, hmrp_st⟩ := hmrp
  rw [hN'_sub] at hmrp_l
  have hheight : cphSt.depth.foldl max 0 = shtHeight (cphTrie T) :=
    depth_foldl_max_eq_shtHeight (cphTrie T) cphSt.depth (by omega)
      (fun u hu => hdep_inv u (by omega))
  have hanc_pref := isTreeAnc_iff_prefix_cphTrie (nodup_cphTrie T)
    (fun u hu1 hu => ⟨(hpar_inv u hu1 (by omega)).1, (hpar_inv u hu1 (by omega)).2.1⟩)
    (fun u hu => hnp_inv u (by omega))
  obtain ⟨hb_sp, hb_st⟩ := trieIndex_space_steps_bounds T.numNodes fpT.numFPNodes
    (trieAlphabetSize T) (shtHeight (cphTrie T)) fpT.space laFP.space pdRA.space
    cphSt.parent.length cphSt.depth.length cphSt.edgeLabel.length sortedCPH.edges.length
    sortedCPH.edgeStart.length euler.order.length euler.tin.length euler.tout.length mrpNode.length
    fpT.buildSteps laFP.buildSteps pdRA.buildSteps cphSt.steps sortedCPH.steps euler.steps stMrp
    hN1 hN'1 hN'N hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlaFP.2.1 hpdRA.2.1
    hplen hdlen helen hse_el hse_esl het_ol het_tl het_tol hmrp_l
    hfp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hlaFP.2.2.1 hpdRA.2.2.1
    hcph_st hse_st het_st hmrp_st
  dsimp only [TrieCPHIndexSpec]
  refine ⟨by rw [hfp_eq], hfp_eq, hfp, hlaFP, hpdRA, hvalidCPH, hplen, hdlen, helen, hmrp_l,
    het_ol, het_nd, het_mem, het_tl, het_tol, het_rng, het_idx, ?_, ?_, hheight, hb_sp, hb_st⟩
  · intro u hu v hv
    rw [← hanc_pref u (by omega) v (by omega)]
    exact het_anc u hu v hv
  · intro k hk1 hk
    obtain ⟨h1, h2⟩ := hmrp_all k hk1 (by omega)
    exact ⟨by omega, h2⟩

/-- **Main Theorem of `TrieConstruction.lean` (Theorem 3, `main.tex:961-1043`)**:
`buildTrieIndex T` constructs the complete Cartesian-tree position heap index for `T` with
exact `O(N(σ_T + 1))` stored space and unconditional deterministic preprocessing time
`O(N(h + 1)(σ_T + log(h + 2)))` under standard Lean axioms. -/
theorem buildTrieIndex_spec (T : RevTrie α) :
    TrieCPHIndexSpec T (buildTrieIndex T) := by
  unfold buildTrieIndex
  dsimp only
  have hfp := buildFpTrie_spec T
  have hlaFP := buildLevelAncestor_spec hfp.2.2.1
  have hpdRA := buildPDRandomAccess_spec T
  have hcph := buildTrieCPHAux_inv T hpdRA ((buildFpTrie T).numFPNodes - 1)
    (by rw [length_trieSHTSeq])
  exact mkTrieIndex_spec T (buildFpTrie T)
    (buildLevelAncestor (buildFpTrie T).fpParent (buildFpTrie T).fpDepth
      (buildFpTrie T).fpEdges (buildFpTrie T).fpEdgeStart (buildFpTrie T).numFPNodes)
    (buildPDRandomAccess T)
    (buildTrieCPHAux T (buildFpTrie T) (buildPDRandomAccess T) ((buildFpTrie T).numFPNodes - 1))
    (sortTreeEdges _ _ _ _) (computeEulerTour _ _ _)
    (computeTrieMrpAux T (buildFpTrie T) (buildPDRandomAccess T) _ _ _).1
    (computeTrieMrpAux T (buildFpTrie T) (buildPDRandomAccess T) _ _ _).2
    rfl hfp hlaFP hpdRA hcph rfl rfl rfl

end TrieIndexConstruction

end

end Papers.arxiv_2106_01595


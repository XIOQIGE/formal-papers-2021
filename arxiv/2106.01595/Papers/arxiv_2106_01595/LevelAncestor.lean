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

public import Papers.arxiv_2106_01595.LevelAncestorCore

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Static `O(N)`-Space, `O(N)`-Build, `O(1)`-Query Level Ancestor Data Structure

Completes the Bender–Farach-Colton (2004) static level ancestor data structure built atop
`LevelAncestorCore.lean`:

* Macro-tree + extended-ladder assembly (`buildMacroLadders`, `macroQuery`).
* Micro-tree Euler-walk bit encoding (`encodeBits` / `decodeBits` / `microTreeBits`),
  universal micro-tree lookup table (`decodeMicroTable`, total size `≤ 2^(2B) * B^2 ≤ 4 * N`),
  and linear-time micro-root metadata assignment (`buildMicroMetaAux`).
* `LevelAncestorDS`, `buildLevelAncestor`, `laQuery`, `LevelAncestorSpec`, and
  `buildLevelAncestor_spec`: `O(N)` space (`≤ 24 * N + 8`), `O(N)` build time (`≤ 36 * N + 8`),
  and exact `O(1)` (`≤ 12` steps) queries `laQuery ds u d = (parentAnc parent d u, st)`.
-/

namespace Papers.arxiv_2106_01595

public section

section LevelAncestorFull

/-! ### Macro-Tree & Extended-Ladder Assembly -/

/-- Macro-tree + extended-ladder component produced by Phases 1–2 (`O(N)` space & build time). -/
structure MacroLadderData where
  /-- Number of tree nodes `N`. -/
  numNodes : ℕ
  /-- Micro-tree size threshold `B = max 1 (⌊log₂ N / 4⌋)`. -/
  blockSize : ℕ
  /-- DFS pre-order traversal of the tree (length `N`). -/
  eulerOrder : List ℕ
  /-- DFS entry timestamp `tin[u]` for each node `u < N`. -/
  tin : List ℕ
  /-- DFS exit timestamp `tout[u]` for each node `u < N`. -/
  tout : List ℕ
  /-- Flattened array of extended-ladder node sequences (`≤ 2 N` entries). -/
  ladderNodes : List ℕ
  /-- Start offset `ladStart[u]` of node `u`'s extended ladder inside `ladderNodes`. -/
  ladStart : List ℕ
  /-- Depth `ladTopDepth[u]` of the top node of node `u`'s extended ladder. -/
  ladTopDepth : List ℕ
  /-- Descendant jump node `macroJump[u]` (macro leaf) assigned to each macro node `u`. -/
  macroJump : List ℕ
  /-- Compact index `jumpIdx[j]` of jump node `j` into `jumpTable`. -/
  jumpIdx : List ℕ
  /-- Power-of-two ancestor jump table (`2^k`-th ancestors) for all jump nodes. -/
  jumpTable : List (List ℕ)
  /-- Elementary preprocessing steps used to build the macro-tree and ladders. -/
  buildSteps : ℕ

/-- Build Euler tour, extended ladders, macro-jump pointers, and jump table in `O(N)` time/space. -/
def buildMacroLadders (parent depth : List ℕ) (edges : List TreeEdge) (edgeStart : List ℕ)
    (N : ℕ) : MacroLadderData :=
  let B := max 1 (Nat.log 2 N / 4)
  let et := computeEulerTour edges edgeStart N
  let revOrd := et.order.reverse
  let (hArr, hcArr, hSt) :=
    computeHeightAux parent revOrd (List.replicate N 1) (List.replicate N 0) 0
  let (ladNodes, ladStart, ladTopDepth, ladSt) :=
    buildLaddersAux parent depth hArr hcArr (List.range N) [] (List.replicate N 0)
      (List.replicate N 0) 0
  let (macroJump, jumpNodes, mjSt) :=
    computeMacroJumpAux parent et.tin et.tout B revOrd (List.replicate N false)
      (List.replicate N 0) [] 0
  let jumpIdx := assignJumpIdxAux jumpNodes 0 (List.replicate N 0)
  let logN := Nat.log 2 N
  let jumpTable := jumpNodes.map (buildJumpRow parent depth ladNodes ladStart ladTopDepth logN)
  let jtSteps := jumpNodes.length * (logN + 1)
  { numNodes := N
    blockSize := B
    eulerOrder := et.order
    tin := et.tin
    tout := et.tout
    ladderNodes := ladNodes
    ladStart := ladStart
    ladTopDepth := ladTopDepth
    macroJump := macroJump
    jumpIdx := jumpIdx
    jumpTable := jumpTable
    buildSteps := et.steps + hSt + ladSt + mjSt + jumpNodes.length + jtSteps }

/-- `O(1)` macro-node level ancestor query (`1 ≤ d ≤ depth[u]`, `u` macro):
1 jump-pointer lookup + 1 extended-ladder lookup. -/
def macroQuery (depth : List ℕ) (ml : MacroLadderData) (u d : ℕ) : ℕ :=
  let j := ml.macroJump.getD u 0
  let dTot := d + (depth.getD j 0 - depth.getD u 0)
  let r := Nat.log 2 dTot
  let row := ml.jumpTable.getD (ml.jumpIdx.getD j 0) []
  let w := row.getD r 0
  let rem := dTot - 2 ^ r
  ladderLookup depth ml.ladderNodes ml.ladStart ml.ladTopDepth w rem

/-- Complete specification of `buildMacroLadders` and `macroQuery`. -/
@[expose] def MacroLadderSpec (parent depth : List ℕ) (N : ℕ) (ml : MacroLadderData) : Prop :=
  ml.numNodes = N ∧
  ml.blockSize = max 1 (Nat.log 2 N / 4) ∧
  ml.eulerOrder.length = N ∧
  ml.eulerOrder.Nodup ∧
  (∀ v, v ∈ ml.eulerOrder ↔ v < N) ∧
  ml.tin.length = N ∧ ml.tout.length = N ∧
  (∀ u < N, ml.tin.getD u 0 < ml.tout.getD u 0 ∧ ml.tout.getD u 0 ≤ N) ∧
  (∀ idx < N, ml.tin.getD (ml.eulerOrder.getD idx 0) 0 = idx) ∧
  (∀ u < N, ∀ v < N,
    IsTreeAnc parent u v ↔
      ml.tin.getD u 0 ≤ ml.tin.getD v 0 ∧ ml.tin.getD v 0 < ml.tout.getD u 0) ∧
  ml.ladderNodes.length ≤ 2 * N ∧
  ml.ladStart.length = N ∧ ml.ladTopDepth.length = N ∧
  ml.macroJump.length = N ∧ ml.jumpIdx.length = N ∧
  (ml.jumpTable.map List.length).sum ≤ 4 * N ∧
  ml.buildSteps ≤ 14 * N + 2 ∧
  (∀ u < N, isMacroNode ml.tin ml.tout ml.blockSize u = true →
    ∀ d, 1 ≤ d → d ≤ depth.getD u 0 → macroQuery depth ml u d = parentAnc parent d u)

theorem buildMacroLadders_spec {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N) :
    MacroLadderSpec parent depth N (buildMacroLadders parent depth edges edgeStart N) := by
  have he := computeEulerTour_spec ht
  have hr := euler_reverse_props ht
  rcases het : computeEulerTour edges edgeStart N with ⟨ord, tin, tout, eSt⟩
  rw [het] at he hr; dsimp only at he hr
  obtain ⟨hl, hnd, hmem, htl, hol, hrng, hidx, hanc, heSt⟩ := he
  obtain ⟨hinj, htout, hpw⟩ := hr
  set B := max 1 (Nat.log 2 N / 4)
  set revOrd := ord.reverse
  have hrev_len : revOrd.length = N := by simp [revOrd, hl]
  have hrev_mem : ∀ v, v ∈ revOrd ↔ v < N := fun v => by simp [revOrd, hmem]
  have hh := computeHeightAux_spec ht hanc hrng revOrd [] (List.replicate N 1)
    (List.replicate N 0) 0
    (fun v hv => (hrev_mem v).mp hv) (fun _ h => by simp at h) (fun _ _ _ h => by simp at h)
    hpw List.length_replicate List.length_replicate
    (fun u hu => by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hu), Option.getD_some,
        List.getElem_replicate])
    (fun _ h => by simp at h)
    (fun u hu => Or.inl (by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hu), Option.getD_some,
        List.getElem_replicate]))
  rcases hheq : computeHeightAux parent revOrd (List.replicate N 1) (List.replicate N 0) 0 with
    ⟨hArr, hcArr, hSt⟩
  rw [hheq] at hh; dsimp only at hh
  obtain ⟨_, _, hge1, hmon_r, hhc_r, hhSt⟩ := hh
  have hmon : ∀ v < N, v ≠ 0 → hArr.getD v 0 + 1 ≤ hArr.getD (parent.getD v 0) 0 :=
    fun v hv => hmon_r v (by simpa [hrev_mem] using hv)
  have hhc : ∀ u < N, hArr.getD u 0 = 1 ∨
      (hcArr.getD u 0 ≠ 0 ∧ hcArr.getD u 0 < N ∧ parent.getD (hcArr.getD u 0) 0 = u ∧
       hArr.getD u 0 = hArr.getD (hcArr.getD u 0) 0 + 1) := by
    intro u hu; rcases hhc_r u hu with h | ⟨_, h2, h3, h4, h5⟩
    · exact Or.inl h
    · exact Or.inr ⟨h2, h3, h4, h5⟩
  have hlad := buildLaddersAux_spec ht hge1 hmon hhc (List.range N) [] (List.replicate N 0)
    (List.replicate N 0) 0 [] List.nodup_range (fun t ht' => List.mem_range.mp ht') List.nodup_nil
    (fun _ h => by simp at h) (fun _ _ _ _ _ h => by simp at h)
    List.length_replicate List.length_replicate (by simp) (by simp) (fun _ h => by simp at h)
  rcases hladeq : buildLaddersAux parent depth hArr hcArr (List.range N) [] (List.replicate N 0)
      (List.replicate N 0) 0 with ⟨ladNodes, ladStart, ladTopDepth, ladSt⟩
  rw [hladeq] at hlad; dsimp only at hlad
  obtain ⟨hls_l, hltd_l, hlad_len_cov, hcov_nd, hcov_N, hladSt_cov, hlad_inv_cov⟩ := hlad
  set newCov := [] ++ ((List.range N).filter (isLongPathTop parent hcArr)).flatMap
    (fun t => collectDownChain hcArr (hArr.getD t 0) t)
  have hcov_all : ∀ x < N, x ∈ newCov := by
    intro x hx
    obtain ⟨tN, ttop, hx_dn⟩ :=
      mem_downChain_of_findLongPathTop ht hmon hhc N x hx (by have := ht.2.2.2.1 x hx; omega)
        (hge1 x hx)
    simp only [newCov, List.nil_append, List.mem_flatMap, List.mem_filter, List.mem_range]
    exact ⟨_, ⟨tN, ttop⟩, hx_dn⟩
  have hcov_len_eq : newCov.length = N := by
    rw [← List.toFinset_card_of_nodup hcov_nd]
    have hset : newCov.toFinset = Finset.range N := by
      ext x; simp only [List.mem_toFinset, Finset.mem_range]
      exact ⟨hcov_N x, hcov_all x⟩
    rw [hset, Finset.card_range]
  have hmj := computeMacroJumpAux_spec ht B hanc hrng hinj htout revOrd []
    (List.replicate N false) (List.replicate N 0) [] 0
    (fun v hv => (hrev_mem v).mp hv) (fun _ h => by simp at h)
    (fun x hx => by simpa [hrev_mem] using hx) (fun _ _ _ h => by simp at h) hpw
    List.length_replicate List.length_replicate List.nodup_nil (fun _ h => by simp at h)
    (fun _ h => by simp at h)
    (fun u hu => ⟨fun hf => by
      have huN := (hrev_mem u).mp hu
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_replicate]; exact huN), Option.getD_some,
        List.getElem_replicate] at hf
      simp at hf,
      fun _ _ hc => by simp at hc⟩)
  rcases hmjeq : computeMacroJumpAux parent tin tout B revOrd (List.replicate N false)
      (List.replicate N 0) [] 0 with ⟨macroJump, jumpNodes, mjSt⟩
  rw [hmjeq] at hmj; dsimp only at hmj
  obtain ⟨hmj_l, hjnd, hjinv_r, hdone_mj, hmjSt⟩ := hmj
  have hjinv : ∀ j ∈ jumpNodes, j < N ∧ isMacroNode tin tout B j = true ∧
      ∀ w < N, IsTreeAnc parent j w → isMacroNode tin tout B w = true → w = j := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hjinv_r j hj
    exact ⟨(hrev_mem j).mp (by simpa using h1), h2,
      fun w hw => h3 w (by simpa [hrev_mem] using hw)⟩
  have hj_le_N : jumpNodes.length ≤ N := by
    have hsub : jumpNodes.toFinset ⊆ Finset.range N := fun j hj => by
      rw [Finset.mem_range]; exact (hjinv j (List.mem_toFinset.mp hj)).1
    have hc := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hjnd, Finset.card_range] at hc
  have hjt_bound : jumpNodes.length * (Nat.log 2 N + 1) ≤ 4 * N :=
    jumpNodes_table_bound ht hanc hrng hjnd hjinv
  obtain ⟨hji_l, hji_get, _⟩ := assignJumpIdxAux_spec N jumpNodes 0 (List.replicate N 0) hjnd
    (fun j hj => (hjinv j hj).1) List.length_replicate
  set jumpIdx := assignJumpIdxAux jumpNodes 0 (List.replicate N 0)
  set logN := Nat.log 2 N
  set jumpTable := jumpNodes.map (buildJumpRow parent depth ladNodes ladStart ladTopDepth logN)
  have hrow_spec : ∀ j ∈ jumpNodes,
      let row := buildJumpRow parent depth ladNodes ladStart ladTopDepth logN j
      row.length = logN + 1 ∧
      (∀ k ≤ logN, 2 ^ k ≤ depth.getD j 0 → row.getD k 0 = parentAnc parent (2 ^ k) j) := by
    intro j hj
    exact buildJumpRow_spec ht hge1 hmon
      (fun x hx => by
        obtain ⟨a1, a2, a3⟩ := hlad_inv_cov x (hcov_all x hx)
        exact ⟨a1, a2, fun d hd => (a3 d hd).2⟩)
      logN (hjinv j hj).1
  have hjt_sum : (jumpTable.map List.length).sum = jumpNodes.length * (logN + 1) := by
    have hmap : jumpTable.map List.length = jumpNodes.map (fun _ => logN + 1) := by
      simp only [jumpTable, List.map_map]
      exact List.map_congr_left fun j hj => (hrow_spec j hj).1
    have hrep : ∀ m c : ℕ, (List.replicate m c).sum = m * c := fun m c => by
      induction m with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega
    rw [hmap, List.map_const', hrep]
  have hml_eq : buildMacroLadders parent depth edges edgeStart N =
      { numNodes := N, blockSize := B, eulerOrder := ord, tin := tin, tout := tout,
        ladderNodes := ladNodes, ladStart := ladStart, ladTopDepth := ladTopDepth,
        macroJump := macroJump, jumpIdx := jumpIdx, jumpTable := jumpTable,
        buildSteps := eSt + hSt + ladSt + mjSt + jumpNodes.length +
          jumpNodes.length * (logN + 1) } := by
    unfold buildMacroLadders; dsimp only; rw [het]; dsimp only
    rw [hheq]; dsimp only; rw [hladeq]; dsimp only; rw [hmjeq]
  rw [hml_eq]
  dsimp only [MacroLadderSpec]
  have hjt_bound' : jumpNodes.length * (logN + 1) ≤ 4 * N := hjt_bound
  refine ⟨rfl, rfl, hl, hnd, hmem, htl, hol, hrng, hidx, hanc,
    by rw [hcov_len_eq] at hlad_len_cov; exact hlad_len_cov,
    hls_l, hltd_l, hmj_l, hji_l, by rw [hjt_sum]; exact hjt_bound',
    by rw [hcov_len_eq] at hladSt_cov; omega, ?_⟩
  intro u huN hmac d hd1 hd_le
  obtain ⟨hj_mem, huj_anc⟩ := hdone_mj u (by simpa [hrev_mem] using huN) hmac
  set j := macroJump.getD u 0
  have hjN : j < N := (hjinv j hj_mem).1
  have hdj_ge : depth.getD u 0 ≤ depth.getD j 0 := (depth_le_of_isTreeAnc ht hjN huj_anc).1
  set dTot := d + (depth.getD j 0 - depth.getD u 0)
  have hdTot_pos : 1 ≤ dTot := by omega
  have hdTot_le_dj : dTot ≤ depth.getD j 0 := by omega
  have hdTot_lt_N : dTot < N := by have := ht.2.2.2.1 j hjN; omega
  set r := Nat.log 2 dTot
  have hr_le_logN : r ≤ logN := Nat.log_mono_right (by omega)
  have h2r_le : 2 ^ r ≤ dTot := Nat.pow_log_le_self 2 (by omega)
  have hlt_2r1 : dTot < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) dTot
  have hrem_lt : dTot - 2 ^ r < 2 ^ r := by rw [Nat.pow_succ] at hlt_2r1; omega
  obtain ⟨k, hk, hjk⟩ := List.mem_iff_getElem.mp hj_mem
  have hji_eq : jumpIdx.getD j 0 = k := by
    have := hji_get k hk; rw [hjk] at this; simpa using this
  have hrow_eq : jumpTable.getD (jumpIdx.getD j 0) [] =
      buildJumpRow parent depth ladNodes ladStart ladTopDepth logN j := by
    rw [hji_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [jumpTable, hk]), Option.getD_some]
    simp [jumpTable, hjk]
  unfold macroQuery
  dsimp only
  rw [hrow_eq]
  have hw_eq : (buildJumpRow parent depth ladNodes ladStart ladTopDepth logN j).getD r 0 =
      parentAnc parent (2 ^ r) j := (hrow_spec j hj_mem).2 r hr_le_logN (by omega)
  rw [hw_eq]
  set w := parentAnc parent (2 ^ r) j
  obtain ⟨hwN, hwd, _⟩ := parentAnc_lt_and_depth ht (2 ^ r) j hjN (by omega)
  change w < N at hwN
  change depth.getD w 0 = depth.getD j 0 - 2 ^ r at hwd
  have hht_w : 2 ^ r + 1 ≤ hArr.getD w 0 := by
    have h1 : hArr.getD j 0 + 2 ^ r ≤ hArr.getD w 0 :=
      height_parentAnc_ge ht hmon (2 ^ r) j hjN (by omega)
    have h2 := hge1 j hjN
    omega
  obtain ⟨hl1, hl2, hl3⟩ := hlad_inv_cov w (hcov_all w hwN)
  have hrem_ok : dTot - 2 ^ r ≤ depth.getD w 0 - ladTopDepth.getD w 0 := by
    rcases hl1 with h0 | hle_h <;> omega
  rw [(hl3 (dTot - 2 ^ r) hrem_ok).2, ← parentAnc_add,
    show dTot - 2 ^ r + 2 ^ r = d + (depth.getD j 0 - depth.getD u 0) by omega,
    parentAnc_add, parentAnc_eq_of_isTreeAnc ht hjN huj_anc]

/-! ### Phase 3: Micro-Tree Bit Encoding & Universal Lookup Table -/

/-- MSB-first bit encoding with sentinel leading `1` (`encodeBits bs < 2^(1 + bs.length)`). -/
def encodeBitsAux (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: rest => encodeBitsAux (2 * acc + if b then 1 else 0) rest

/-- Encode a bit-list into a natural number `< 2^(1 + bs.length)`. -/
def encodeBits (bs : List Bool) : ℕ := encodeBitsAux 1 bs

/-- Exact inverse of `encodeBits`: strip the leading `1` sentinel bit and return the bit-list. -/
def decodeBits : ℕ → List Bool
  | 0 => []
  | 1 => []
  | n + 2 => decodeBits ((n + 2) / 2) ++ [decide ((n + 2) % 2 = 1)]

private theorem decodeBits_of_ge_two {m : ℕ} (hm : 2 ≤ m) :
    decodeBits m = decodeBits (m / 2) ++ [decide (m % 2 = 1)] := by
  rcases m with _ | _ | k
  · omega
  · omega
  · conv_lhs => rw [decodeBits]

private theorem decodeBits_encodeBitsAux :
    ∀ (bs : List Bool) (acc : ℕ), 1 ≤ acc →
      decodeBits (encodeBitsAux acc bs) = decodeBits acc ++ bs
  | [], _, _ => by simp [encodeBitsAux]
  | b :: rest, acc, hacc => by
    simp only [encodeBitsAux]
    set m := 2 * acc + if b then 1 else 0
    have hm2 : 2 ≤ m := by dsimp only [m]; cases b <;> simp <;> omega
    have hm_div : m / 2 = acc := by
      dsimp only [m]; cases b
      · simp
      · simp; omega
    have hm_mod : decide (m % 2 = 1) = b := by cases b <;> simp [m]
    rw [decodeBits_encodeBitsAux rest m (by omega), decodeBits_of_ge_two hm2, hm_div, hm_mod,
      List.append_assoc, List.singleton_append]

private theorem decodeBits_encodeBits (bs : List Bool) : decodeBits (encodeBits bs) = bs := by
  simpa [encodeBits, decodeBits] using decodeBits_encodeBitsAux bs 1 (le_refl 1)

private theorem encodeBitsAux_lt :
    ∀ (bs : List Bool) (acc k : ℕ), acc < 2 ^ k → encodeBitsAux acc bs < 2 ^ (k + bs.length)
  | [], acc, k, h => by simpa [encodeBitsAux] using h
  | b :: rest, acc, k, h => by
    simp only [encodeBitsAux, List.length_cons]
    have h1 : 2 * acc + (if b then 1 else 0) < 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; cases b <;> simp <;> omega
    have h2 := encodeBitsAux_lt rest (2 * acc + if b then 1 else 0) (k + 1) h1
    rwa [show k + 1 + rest.length = k + (rest.length + 1) by omega] at h2

private theorem encodeBits_lt (bs : List Bool) : encodeBits bs < 2 ^ (1 + bs.length) :=
  encodeBitsAux_lt bs 1 1 (by decide)

/-- Encode the DFS Euler-walk shape of a micro-tree's preorder node slice `v_0 :: rest` into bits:
moving from `prevD` to `v` pushes `prevD + 1 - depth[v]` `true` (up) bits then one `false` (down)
bit. -/
def microTreeBitsAux (depth : List ℕ) : ℕ → List ℕ → List Bool
  | _, [] => []
  | prevD, v :: rest =>
    let dv := depth.getD v 0
    List.replicate (prevD + 1 - dv) true ++ [false] ++ microTreeBitsAux depth dv rest

/-- Micro-tree shape bitstring for a preorder slice `r :: rest`. -/
def microTreeBits (depth : List ℕ) : List ℕ → List Bool
  | [] => []
  | r :: rest => microTreeBitsAux depth (depth.getD r 0) rest

private theorem microTreeBitsAux_len_le (depth : List ℕ) (d0 : ℕ) :
    ∀ (rest : List ℕ) (prevD : ℕ),
      d0 ≤ prevD →
      (∀ v ∈ rest, d0 + 1 ≤ depth.getD v 0) →
      (∀ i (hi : i < rest.length),
        depth.getD rest[i] 0 ≤ (if i = 0 then prevD else depth.getD (rest.getD (i - 1) 0) 0) + 1) →
      (microTreeBitsAux depth prevD rest).length ≤ 2 * rest.length + (prevD - d0)
  | [], _, _, _, _ => by simp [microTreeBitsAux]
  | v :: tail, prevD, hd0, hge, hstep => by
    have hdv_ge : d0 + 1 ≤ depth.getD v 0 := hge v List.mem_cons_self
    have hdv_le : depth.getD v 0 ≤ prevD + 1 := by
      have := hstep 0 (by simp); simpa using this
    have hih := microTreeBitsAux_len_le depth d0 tail (depth.getD v 0) (by omega)
      (fun w hw => hge w (List.mem_cons_of_mem v hw))
      (fun i hi => by
        have hs := hstep (i + 1) (by simp [hi])
        cases i with
        | zero =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            List.getElem_cons_succ, List.getD_cons_zero] at hs
          simpa using hs
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            List.getElem_cons_succ, List.getD_cons_succ] at hs ⊢
          exact hs)
    simp only [microTreeBitsAux, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega

/-- Replay a micro-tree bitstring to populate the `B`-row ancestor-stack table. -/
def decodeMicroSteps (B : ℕ) : List Bool → List ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | [], _, _, tbl => tbl
  | true :: rest, stk, next, tbl => decodeMicroSteps B rest stk.tail next tbl
  | false :: rest, stk, next, tbl =>
    let stk' := next :: stk
    let tbl' := if next < B then tbl.set next stk' else tbl
    decodeMicroSteps B rest stk' (next + 1) tbl'

/-- Decode integer `code` into a `B`-row micro-tree ancestor table (`tbl[loc][d] = local anc`). -/
def decodeMicroTable (B code : ℕ) : List (List ℕ) :=
  let initTbl := (List.replicate B ([] : List ℕ)).set 0 [0]
  decodeMicroSteps B (decodeBits code) [0] 1 initTbl

private theorem decodeMicroSteps_length_and_rows (B : ℕ) :
    ∀ bs stk next tbl,
      tbl.length = B → stk.length ≤ next →
      (∀ i < B, (tbl.getD i []).length ≤ B) →
      (decodeMicroSteps B bs stk next tbl).length = B ∧
      (∀ i < B, ((decodeMicroSteps B bs stk next tbl).getD i []).length ≤ B)
  | [], _, _, tbl, hl, _, hr => ⟨hl, hr⟩
  | true :: rest, stk, next, tbl, hl, hstk, hr =>
    decodeMicroSteps_length_and_rows B rest stk.tail next tbl hl
      (by cases stk with | nil => simp | cons _ _ => simp at hstk ⊢; omega) hr
  | false :: rest, stk, next, tbl, hl, hstk, hr => by
    dsimp only [decodeMicroSteps]
    by_cases hn : next < B
    · simp only [hn, ↓reduceIte]
      exact decodeMicroSteps_length_and_rows B rest (next :: stk) (next + 1)
        (tbl.set next (next :: stk)) (by simp [hl]) (by simp; omega) (fun i hi => by
          by_cases hin : i = next
          · subst hin
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
              List.length_cons]; omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hin),
              ← List.getD_eq_getElem?_getD]
            exact hr i hi)
    · simp only [hn, ↓reduceIte]
      exact decodeMicroSteps_length_and_rows B rest (next :: stk) (next + 1) tbl hl
        (by simp; omega) hr

private theorem decodeMicroTable_entries_le (B code : ℕ) :
    ((decodeMicroTable B code).map List.length).sum ≤ B * B := by
  unfold decodeMicroTable
  have hspec := decodeMicroSteps_length_and_rows B (decodeBits code) [0] 1
    ((List.replicate B ([] : List ℕ)).set 0 [0]) (by simp) (by simp) (fun i hi => by
      by_cases hi0 : i = 0
      · subst hi0
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; omega), Option.getD_some]
        simp; omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi0),
          List.getElem?_eq_getElem (by simp [hi]), Option.getD_some, List.getElem_replicate]
        simp)
  set tbl := decodeMicroSteps B (decodeBits code) [0] 1 ((List.replicate B []).set 0 [0])
  have hsum_le : ∀ (l : List (List ℕ)), (∀ r ∈ l, r.length ≤ B) →
      (l.map List.length).sum ≤ l.length * B := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro ha
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := ha a List.mem_cons_self
      have h2 := ih (fun r hr => ha r (List.mem_cons_of_mem a hr))
      omega
  have hall : ∀ r ∈ tbl, r.length ≤ B := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have := hspec.2 i (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  have := hsum_le tbl hall
  rwa [hspec.1] at this

private theorem decodeMicroSteps_replicate_true (B : ℕ) :
    ∀ k bs stk next tbl,
      decodeMicroSteps B (List.replicate k true ++ bs) stk next tbl =
      decodeMicroSteps B bs (stk.drop k) next tbl
  | 0, bs, stk, next, tbl => by simp
  | k + 1, bs, stk, next, tbl => by
    simp only [List.replicate_succ, List.cons_append, decodeMicroSteps]
    have hdrop : stk.tail.drop k = stk.drop (k + 1) := by cases stk <;> simp
    rw [decodeMicroSteps_replicate_true B k bs stk.tail next tbl, hdrop]

private theorem decodeMicroSteps_pres_lt (B : ℕ) :
    ∀ bs stk next tbl i, i < next →
      (decodeMicroSteps B bs stk next tbl).getD i [] = tbl.getD i []
  | [], _, _, _, _, _ => rfl
  | true :: rest, stk, next, tbl, i, hi =>
    decodeMicroSteps_pres_lt B rest stk.tail next tbl i hi
  | false :: rest, stk, next, tbl, i, hi => by
    dsimp only [decodeMicroSteps]
    rw [decodeMicroSteps_pres_lt B rest (next :: stk) (next + 1) _ i (by omega)]
    by_cases hn : next < B
    · simp only [hn, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (by omega : next ≠ i)]
    · simp only [hn, ↓reduceIte]

private theorem decodeMicroSteps_microTreeBits_spec {parent depth ord tin tout : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ} {N B r : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    (hl : ord.length = N) (hrng : ∀ u < N, tin.getD u 0 < tout.getD u 0 ∧ tout.getD u 0 ≤ N)
    (hidx : ∀ t < N, tin.getD (ord.getD t 0) 0 = t)
    (hmem : ∀ v, v ∈ ord ↔ v < N)
    (hanc : ∀ u < N, ∀ v < N,
      IsTreeAnc parent u v ↔ tin.getD u 0 ≤ tin.getD v 0 ∧ tin.getD v 0 < tout.getD u 0)
    (hrN : r < N) (hsub_le : tout.getD r 0 - tin.getD r 0 ≤ B) :
    let sr := tin.getD r 0
    let er := tout.getD r 0
    ∀ (rest : List ℕ) (next prev : ℕ) (stk : List ℕ) (tbl : List (List ℕ)),
      tbl.length = B →
      1 ≤ next → next + rest.length = er - sr →
      rest = (ord.drop (sr + next)).take (er - (sr + next)) →
      prev = ord.getD (sr + next - 1) 0 →
      stk.length = depth.getD prev 0 - depth.getD r 0 + 1 →
      (∀ d ≤ depth.getD prev 0 - depth.getD r 0,
        stk.getD d 0 = tin.getD (parentAnc parent d prev) 0 - sr) →
      let outTbl := decodeMicroSteps B (microTreeBitsAux depth (depth.getD prev 0) rest)
        stk next tbl
      ∀ j, j < rest.length →
        let u := ord.getD (sr + next + j) 0
        ∀ d ≤ depth.getD u 0 - depth.getD r 0,
          (outTbl.getD (next + j) []).getD d 0 = tin.getD (parentAnc parent d u) 0 - sr := by
  intro sr er rest
  induction rest with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ j hj; simp only [List.length_nil] at hj; omega
  | cons v tail ih =>
    intro next prev stk tbl htbl hnext1 hlen hrest hprev hstk_l hstk_v outTbl j hj
    have hr_rng := hrng r hrN
    have hv_idx_lt : sr + next < N := by
      simp only [List.length_cons] at hlen; dsimp only [sr, er] at hlen ⊢; omega
    have hv_eq : v = ord.getD (sr + next) 0 := by
      have h0 : (v :: tail)[0] = ((ord.drop (sr + next)).take (er - (sr + next)))[0]'(by
          rw [← hrest]; simp) := by simp [hrest]
      rw [List.getElem_cons_zero, List.getElem_take, List.getElem_drop] at h0
      simp only [Nat.add_zero] at h0
      rw [h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hprevN : prev < N := (hmem prev).mp (by
      rw [hprev, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _)
    have hvN : v < N := (hmem v).mp (by
      rw [hv_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _)
    have htin_prev : tin.getD prev 0 = sr + next - 1 := by rw [hprev]; exact hidx _ (by omega)
    have htin_v : tin.getD v 0 = sr + next := by rw [hv_eq]; exact hidx _ hv_idx_lt
    have hrv_anc : IsTreeAnc parent r v := (hanc r hrN v hvN).mpr ⟨by omega, by
      simp only [List.length_cons] at hlen; dsimp only [sr, er] at hlen htin_v ⊢; omega⟩
    have hv_ne_r : v ≠ r := fun heq => by rw [heq] at htin_v; omega
    have hv0 : v ≠ 0 := by
      intro h0; subst h0
      have := (depth_le_of_isTreeAnc ht hvN hrv_anc).2 (Ne.symm hv_ne_r)
      have := ht.2.1; omega
    obtain ⟨hpvN, hpvd⟩ := ht.2.2.1 v hvN hv0
    have hr_pv : IsTreeAnc parent r (parent.getD v 0) := by
      cases hrv_anc with
      | refl => exact absurd rfl hv_ne_r
      | step _ h => exact h
    have hpv_v : IsTreeAnc parent (parent.getD v 0) v := IsTreeAnc.step hv0 (IsTreeAnc.refl _)
    have htin_pv_lt : tin.getD (parent.getD v 0) 0 < tin.getD v 0 := by
      have h1 := ((hanc _ hpvN v hvN).mp hpv_v).1
      have hne : tin.getD (parent.getD v 0) 0 ≠ tin.getD v 0 := by
        intro heq
        have hv_pv := (hanc v hvN _ hpvN).mpr ⟨by omega, by have := (hrng v hvN).1; omega⟩
        have := (depth_le_of_isTreeAnc ht hpvN hv_pv).1; omega
      omega
    have htout_pv_gt : tin.getD v 0 < tout.getD (parent.getD v 0) 0 :=
      ((hanc _ hpvN v hvN).mp hpv_v).2
    have hpv_anc_prev : IsTreeAnc parent (parent.getD v 0) prev :=
      (hanc _ hpvN prev hprevN).mpr ⟨by omega, by omega⟩
    have hdpv_le_dprev : depth.getD (parent.getD v 0) 0 ≤ depth.getD prev 0 :=
      (depth_le_of_isTreeAnc ht hprevN hpv_anc_prev).1
    have hdr_le_dpv : depth.getD r 0 ≤ depth.getD (parent.getD v 0) 0 :=
      (depth_le_of_isTreeAnc ht hpvN hr_pv).1
    set up := depth.getD prev 0 + 1 - depth.getD v 0
    have hup_eq : up = depth.getD prev 0 - depth.getD (parent.getD v 0) 0 := by omega
    have hanc_up : parentAnc parent up prev = parent.getD v 0 := by
      rw [hup_eq]; exact parentAnc_eq_of_isTreeAnc ht hprevN hpv_anc_prev
    set stk' := next :: stk.drop up
    have hstk'_l : stk'.length = depth.getD v 0 - depth.getD r 0 + 1 := by
      simp only [stk', List.length_cons, List.length_drop, hstk_l]; omega
    have hstk'_v : ∀ d ≤ depth.getD v 0 - depth.getD r 0,
        stk'.getD d 0 = tin.getD (parentAnc parent d v) 0 - sr := by
      intro d hd
      cases d with
      | zero =>
        simp only [stk', List.getD_cons_zero, parentAnc_zero, htin_v]; omega
      | succ d' =>
        simp only [stk', List.getD_cons_succ, parentAnc_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
          hstk_v (up + d') (by omega), Nat.add_comm, parentAnc_add, hanc_up]
    have hnext_lt_B : next < B := by simp only [List.length_cons] at hlen; omega
    have hstep_eq :
        decodeMicroSteps B (microTreeBitsAux depth (depth.getD prev 0) (v :: tail)) stk next tbl =
        decodeMicroSteps B (microTreeBitsAux depth (depth.getD v 0) tail) stk' (next + 1)
          (tbl.set next stk') := by
      simp only [microTreeBitsAux, List.append_assoc, List.singleton_append]
      rw [decodeMicroSteps_replicate_true]
      simp only [decodeMicroSteps, hnext_lt_B, ↓reduceIte, stk', up]
    dsimp only [outTbl]
    rw [hstep_eq]
    cases j with
    | zero =>
      intro d hd
      simp only [Nat.add_zero] at hd ⊢
      rw [← hv_eq] at hd ⊢
      rw [decodeMicroSteps_pres_lt B _ _ (next + 1) _ next (by omega)]
      have hset : (tbl.set next stk').getD next [] = stk' := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
      rw [hset]
      exact hstk'_v d hd
    | succ j' =>
      intro d hd
      have htail_eq : tail = (ord.drop (sr + (next + 1))).take (er - (sr + (next + 1))) := by
        apply List.ext_getElem
        · rw [List.length_take, List.length_drop, hl]; simp only [List.length_cons] at hlen; omega
        · intro t ht1 ht2
          have hget : (v :: tail)[t + 1]'(by simp [ht1]) =
              ((ord.drop (sr + next)).take (er - (sr + next)))[t + 1]'(by
                rw [← hrest]; simp [ht1]) := by simp [hrest]
          rw [List.getElem_cons_succ, List.getElem_take, List.getElem_drop] at hget
          rw [hget, List.getElem_take, List.getElem_drop]
          congr 1; omega
      have hih := ih (next + 1) v stk' (tbl.set next stk') (by simp [htbl]) (by omega)
        (by simp only [List.length_cons] at hlen; omega) htail_eq
        (by rw [show sr + (next + 1) - 1 = sr + next by omega]; exact hv_eq)
        hstk'_l hstk'_v j' (by simpa using hj)
      have hidx1 : sr + next + (j' + 1) = sr + (next + 1) + j' := by omega
      have hidx2 : next + (j' + 1) = next + 1 + j' := by omega
      rw [hidx1] at hd ⊢
      rw [hidx2]
      exact hih d hd

/-- Assign `microRoot[w] := r` for every `w` in micro-tree slice. -/
def assignMicroRootAux (r : ℕ) : List ℕ → List ℕ → List ℕ
  | [], mr => mr
  | w :: rest, mr => assignMicroRootAux r rest (mr.set w r)

private theorem assignMicroRootAux_spec (r N : ℕ) :
    ∀ xs mr, mr.length = N → (∀ x ∈ xs, x < N) →
      (assignMicroRootAux r xs mr).length = N ∧
      (∀ x ∈ xs, (assignMicroRootAux r xs mr).getD x 0 = r) ∧
      (∀ x, x ∉ xs → (assignMicroRootAux r xs mr).getD x 0 = mr.getD x 0)
  | [], mr, hl, _ => ⟨hl, fun _ h => by simp at h, fun _ _ => rfl⟩
  | w :: rest, mr, hl, hlt => by
    have hwN := hlt w List.mem_cons_self
    obtain ⟨hl', hin, hout⟩ := assignMicroRootAux_spec r N rest (mr.set w r) (by simp [hl])
      (fun x hx => hlt x (List.mem_cons_of_mem w hx))
    dsimp only [assignMicroRootAux]
    refine ⟨hl', fun x hx => ?_, fun x hx => ?_⟩
    · rw [List.mem_cons] at hx
      rcases hx with hxw | hxr
      · rw [hxw]
        by_cases hwr : w ∈ rest
        · exact hin w hwr
        · rw [hout w hwr, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega),
            Option.getD_some]
      · exact hin x hxr
    · rw [List.mem_cons, not_or] at hx
      rw [hout x hx.2, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hx.1),
        ← List.getD_eq_getElem?_getD]

/-- Predicate testing whether `r` is a micro-root (`r` is micro and `parent[r]` is macro). -/
def isMicroRoot (parent tin tout : List ℕ) (B r : ℕ) : Bool :=
  !isMacroNode tin tout B r && isMacroNode tin tout B (parent.getD r 0)

/-- Populate `microRoot` and `microShape` across all micro-roots in `O(N)` total steps. -/
def buildMicroMetaAux (parent depth ord tin tout : List ℕ) (B : ℕ) :
    List ℕ → List ℕ → List ℕ → ℕ → List ℕ × List ℕ × ℕ
  | [], mr, ms, st => (mr, ms, st)
  | r :: rest, mr, ms, st =>
    if isMicroRoot parent tin tout B r then
      let s := tin.getD r 0
      let e := tout.getD r 0
      let slice := (ord.drop s).take (e - s)
      let code := encodeBits (microTreeBits depth slice)
      let mr' := assignMicroRootAux r slice mr
      let ms' := ms.set r code
      buildMicroMetaAux parent depth ord tin tout B rest mr' ms' (st + 2 * (e - s) + 1)
    else
      buildMicroMetaAux parent depth ord tin tout B rest mr ms (st + 1)

private theorem buildMicroMetaAux_spec {parent depth ord tin tout : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ} {N B : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    (hl : ord.length = N) (hmem : ∀ v, v ∈ ord ↔ v < N)
    (hrng : ∀ u < N, tin.getD u 0 < tout.getD u 0 ∧ tout.getD u 0 ≤ N)
    (hidx : ∀ t < N, tin.getD (ord.getD t 0) 0 = t)
    (hinj : ∀ u < N, ∀ v < N, tin.getD u 0 = tin.getD v 0 → u = v)
    (htout : ∀ u < N, ∀ v < N, IsTreeAnc parent u v → tout.getD v 0 ≤ tout.getD u 0)
    (hanc : ∀ u < N, ∀ v < N,
      IsTreeAnc parent u v ↔ tin.getD u 0 ≤ tin.getD v 0 ∧ tin.getD v 0 < tout.getD u 0) :
    ∀ (rs : List ℕ) (mr ms : List ℕ) (st : ℕ),
      rs.Nodup → (∀ r ∈ rs, r < N) →
      mr.length = N → ms.length = N →
      let res := buildMicroMetaAux parent depth ord tin tout B rs mr ms st
      let mRoots := rs.filter (isMicroRoot parent tin tout B)
      res.1.length = N ∧ res.2.1.length = N ∧
      (∀ r ∈ mRoots,
        res.2.1.getD r 0 = encodeBits (microTreeBits depth
          ((ord.drop (tin.getD r 0)).take (tout.getD r 0 - tin.getD r 0))) ∧
        ∀ u < N, IsTreeAnc parent r u → res.1.getD u 0 = r) ∧
      res.2.2 = st + rs.length +
        2 * (mRoots.map fun r => tout.getD r 0 - tin.getD r 0).sum
  | [], mr, ms, st, _, _, hmr, hms => by
    simp only [buildMicroMetaAux, List.filter_nil, List.not_mem_nil, false_implies, implies_true,
      List.length_nil, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨hmr, hms, trivial, trivial⟩
  | r :: rest, mr, ms, st, hnd, hlt, hmr, hms => by
    obtain ⟨hr_notin, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hrN : r < N := hlt r List.mem_cons_self
    dsimp only [buildMicroMetaAux]
    by_cases hmr_r : isMicroRoot parent tin tout B r = true
    · simp only [hmr_r, ↓reduceIte, List.filter_cons_of_pos hmr_r]
      set s := tin.getD r 0
      set e := tout.getD r 0
      set slice := (ord.drop s).take (e - s)
      set code := encodeBits (microTreeBits depth slice)
      have hslice_N : ∀ x ∈ slice, x < N := fun x hx =>
        (hmem x).mp (List.mem_of_mem_drop (List.mem_of_mem_take hx))
      have hslice_mem : ∀ u, u ∈ slice ↔ u < N ∧ IsTreeAnc parent r u := by
        intro u
        constructor
        · intro hu
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
          have hlen_sl : slice.length = e - s := by
            rw [List.length_take, List.length_drop, hl]; have := (hrng r hrN).2; omega
          have hj_lt : s + j < N := by have := (hrng r hrN).2; omega
          have hget : slice[j] = ord.getD (s + j) 0 := by
            rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega), Option.getD_some]
          have huN : slice[j] < N := hslice_N _ (List.getElem_mem hj)
          have ht_u : tin.getD slice[j] 0 = s + j := by rw [hget]; exact hidx _ hj_lt
          exact ⟨huN, (hanc r hrN _ huN).mpr ⟨by omega, by omega⟩⟩
        · rintro ⟨huN, hau⟩
          obtain ⟨h1, h2⟩ := (hanc r hrN u huN).mp hau
          have hu_ord : u ∈ ord := (hmem u).mpr huN
          obtain ⟨t, ht_l, hgt⟩ := List.mem_iff_getElem.mp hu_ord
          have ht_eq : tin.getD u 0 = t := by
            have hord_t : ord.getD t 0 = u := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_l, Option.getD_some, hgt]
            rw [← hord_t]
            exact hidx t (by omega)
          rw [List.mem_iff_getElem]
          refine ⟨t - s,
            by rw [List.length_take, List.length_drop, hl]; have := (hrng r hrN).2; omega,
            ?_⟩
          rw [List.getElem_take, List.getElem_drop]
          have hadd : s + (t - s) = t := by omega
          convert hgt using 2
      obtain ⟨hmr'_l, hmr'_in, hmr'_out⟩ := assignMicroRootAux_spec r N slice mr hmr hslice_N
      have hih := buildMicroMetaAux_spec (B := B) ht hl hmem hrng hidx hinj htout hanc rest
        (assignMicroRootAux r slice mr) (ms.set r code) (st + 2 * (e - s) + 1) hrest_nd
        (fun x hx => hlt x (List.mem_cons_of_mem r hx)) hmr'_l (by simp [hms])
      dsimp only at hih ⊢
      obtain ⟨r1, r2, r3, r4⟩ := hih
      -- Prove that no micro-root in `rest` has `r`'s descendants in its subtree, nor equals `r`!
      have hdisj_mr : ∀ r' ∈ rest, isMicroRoot parent tin tout B r' = true →
          ∀ u < N, IsTreeAnc parent r u → ¬IsTreeAnc parent r' u := by
        intro r' hr' hmr' u huN haru har'u
        have hr'N := hlt r' (List.mem_cons_of_mem r hr')
        have hne_rr' : r ≠ r' := fun heq => hr_notin (heq ▸ hr')
        have hcmp : IsTreeAnc parent r r' ∨ IsTreeAnc parent r' r := by
          obtain ⟨a1, a2⟩ := (hanc r hrN u huN).mp haru
          obtain ⟨b1, b2⟩ := (hanc r' hr'N u huN).mp har'u
          rcases le_or_gt (tin.getD r 0) (tin.getD r' 0) with hle | hlt'
          · exact Or.inl ((hanc r hrN r' hr'N).mpr ⟨hle, by omega⟩)
          · exact Or.inr ((hanc r' hr'N r hrN).mpr ⟨by omega, by omega⟩)
        rcases hcmp with h1 | h2
        · -- `IsTreeAnc parent r r'` with `r ≠ r'`: `parent[r']` is macro and descendant of `r`
          simp only [isMicroRoot, Bool.and_eq_true, Bool.not_eq_true'] at hmr_r hmr'
          have hr'0 : r' ≠ 0 := by
            intro h0; subst h0; have := hmr'.1
            rw [isMacroNode_zero] at this; exact Bool.noConfusion this
          have hr_pr' : IsTreeAnc parent r (parent.getD r' 0) := by
            cases h1 with
            | refl => exact absurd rfl hne_rr'
            | step _ h => exact h
          have hrmac := isMacroNode_of_isTreeAnc ht B hanc htout hrN
            (ht.2.2.1 r' hr'N hr'0).1 hr_pr' hmr'.2
          exact absurd hrmac (by simp [hmr_r.1])
        · simp only [isMicroRoot, Bool.and_eq_true, Bool.not_eq_true'] at hmr_r hmr'
          have hr0 : r ≠ 0 := by
            intro h0; subst h0; have := hmr_r.1
            rw [isMacroNode_zero] at this; exact Bool.noConfusion this
          have hr'_pr : IsTreeAnc parent r' (parent.getD r 0) := by
            cases h2 with
            | refl => exact absurd rfl hne_rr'.symm
            | step _ h => exact h
          have hr'mac := isMacroNode_of_isTreeAnc ht B hanc htout hr'N
            (ht.2.2.1 r hrN hr0).1 hr'_pr hmr_r.2
          exact absurd hr'mac (by simp [hmr'.1])
      -- `buildMicroMetaAux` never overwrites `ms[r]` or `mr[u]` when `r ∉ rest` and disjoint
      have hpres_ms : ∀ (xs : List ℕ) (m1 m2 : List ℕ) (s0 : ℕ), r ∉ xs →
          (buildMicroMetaAux parent depth ord tin tout B xs m1 m2 s0).2.1.getD r 0 =
            m2.getD r 0 := by
        intro xs; induction xs with
        | nil => intros; rfl
        | cons x tx ihx =>
          intro m1 m2 s0 hnr
          rw [List.mem_cons, not_or] at hnr
          dsimp only [buildMicroMetaAux]
          split
          · rw [ihx _ _ _ hnr.2, List.getD_eq_getElem?_getD,
              List.getElem?_set_ne (Ne.symm hnr.1), ← List.getD_eq_getElem?_getD]
          · exact ihx _ _ _ hnr.2
      have hpres_mr : ∀ (xs : List ℕ) (m1 m2 : List ℕ) (s0 u : ℕ),
          (∀ x ∈ xs, x < N) → m1.length = N → u < N →
          (∀ x ∈ xs, isMicroRoot parent tin tout B x = true → ¬IsTreeAnc parent x u) →
          (buildMicroMetaAux parent depth ord tin tout B xs m1 m2 s0).1.getD u 0 = m1.getD u 0 := by
        intro xs; induction xs with
        | nil => intros; rfl
        | cons x tx ihx =>
          intro m1 m2 s0 u hxsN hm1 huN hno
          dsimp only [buildMicroMetaAux]
          split
          · rename_i hmx
            set sx := tin.getD x 0
            set ex := tout.getD x 0
            set slx := (ord.drop sx).take (ex - sx)
            have hslx_N : ∀ y ∈ slx, y < N := fun y hy =>
              (hmem y).mp (List.mem_of_mem_drop (List.mem_of_mem_take hy))
            obtain ⟨hlx, _, houtx⟩ := assignMicroRootAux_spec x N slx m1 hm1 hslx_N
            have hu_notin : u ∉ slx := by
              intro hum
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hum
              have hxN := hxsN x List.mem_cons_self
              have hlen_x : slx.length = ex - sx := by
                rw [List.length_take, List.length_drop, hl]; have := (hrng x hxN).2; omega
              have hget : slx[j] = ord.getD (sx + j) 0 := by
                rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by have := (hrng x hxN).2; omega), Option.getD_some]
              have htu : tin.getD slx[j] 0 = sx + j := by
                rw [hget]; exact hidx _ (by have := (hrng x hxN).2; omega)
              exact hno x List.mem_cons_self hmx
                ((hanc x hxN _ huN).mpr ⟨by omega, by omega⟩)
            rw [ihx _ _ _ u (fun y hy => hxsN y (List.mem_cons_of_mem x hy)) hlx huN
              (fun y hy => hno y (List.mem_cons_of_mem x hy)), houtx u hu_notin]
          · exact ihx _ _ _ u (fun y hy => hxsN y (List.mem_cons_of_mem x hy)) hm1 huN
              (fun y hy => hno y (List.mem_cons_of_mem x hy))
      refine ⟨r1, r2, fun r' hr' => ?_, ?_⟩
      · rw [List.mem_cons] at hr'
        rcases hr' with hr'_eq | hr'_rest
        · rw [hr'_eq]
          refine ⟨?_, fun u huN hau => ?_⟩
          · rw [hpres_ms rest _ _ _ hr_notin, List.getD_eq_getElem?_getD,
              List.getElem?_set_self (by omega), Option.getD_some]
          · rw [hpres_mr rest _ _ _ u (fun x hx => hlt x (List.mem_cons_of_mem r hx)) hmr'_l huN
              (fun x hx hmx => hdisj_mr x hx hmx u huN hau),
              hmr'_in u ((hslice_mem u).mpr ⟨huN, hau⟩)]
        · exact r3 r' hr'_rest
      · simp only [List.length_cons, List.map_cons, List.sum_cons] at r4 ⊢; omega
    · have hmr_f : isMicroRoot parent tin tout B r = false := Bool.eq_false_iff.mpr hmr_r
      simp only [hmr_f, Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_cons_of_neg hmr_r]
      have hih := buildMicroMetaAux_spec (B := B) ht hl hmem hrng hidx hinj htout hanc rest mr ms
        (st + 1) hrest_nd (fun x hx => hlt x (List.mem_cons_of_mem r hx)) hmr hms
      simp only [List.length_cons]
      exact ⟨hih.1, hih.2.1, hih.2.2.1, by omega⟩

/-! ### Phase 4: Complete `LevelAncestorDS`, `buildLevelAncestor`, and `laQuery` -/

/-- Complete Bender–Farach-Colton static level ancestor data structure (`O(N)` space, `O(N)` build,
`O(1)` query). -/
structure LevelAncestorDS where
  /-- Number of tree nodes `N` (`0 .. N - 1`). -/
  numNodes : ℕ
  /-- Micro-tree size threshold `B = max 1 (Nat.log 2 N / 4)`. -/
  blockSize : ℕ
  /-- Copied parent array (length `N`). -/
  parent : List ℕ
  /-- Copied depth array (length `N`). -/
  depth : List ℕ
  /-- Macro-tree + extended-ladder component (`O(N)` space). -/
  macroData : MacroLadderData
  /-- For each micro node `u`, its micro-root `microRoot[u]` (length `N`). -/
  microRoot : List ℕ
  /-- For each micro-root `r`, its shape code `microShape[r] < 2^(2B)` (length `N`). -/
  microShape : List ℕ
  /-- Universal lookup table `microTable[code][localIdx][dist]` (`≤ 4 * N` entries). -/
  microTable : List (List (List ℕ))
  /-- Total preprocessing steps (`O(N)`). -/
  buildSteps : ℕ
  /-- Total stored entries across all arrays and tables (`O(N)`). -/
  space : ℕ

/-- Build the static `O(N)`-space, `O(N)`-time, `O(1)`-query `LevelAncestorDS`. -/
def buildLevelAncestor (parent depth : List ℕ) (edges : List TreeEdge) (edgeStart : List ℕ)
    (N : ℕ) : LevelAncestorDS :=
  let parArr := (List.range N).map fun u => parent.getD u 0
  let depArr := (List.range N).map fun u => depth.getD u 0
  let ml := buildMacroLadders parArr depArr edges edgeStart N
  let B := ml.blockSize
  let (microRoot, microShape, microMetaSt) :=
    buildMicroMetaAux parArr depArr ml.eulerOrder ml.tin ml.tout B ml.eulerOrder
      (List.replicate N 0) (List.replicate N 0) 0
  let microTable := (List.range (2 ^ (2 * B))).map (decodeMicroTable B)
  let microTableEntries := (microTable.map fun m => (m.map List.length).sum).sum
  let microTableSteps := 3 * 2 ^ (2 * B) * (B * B)
  let jtEntries := (ml.jumpTable.map List.length).sum
  { numNodes := N
    blockSize := B
    parent := parArr
    depth := depArr
    macroData := ml
    microRoot := microRoot
    microShape := microShape
    microTable := microTable
    buildSteps := ml.buildSteps + microMetaSt + microTableSteps + 2 * N
    space := parArr.length + depArr.length + ml.eulerOrder.length + ml.tin.length +
      ml.tout.length + ml.ladderNodes.length + ml.ladStart.length + ml.ladTopDepth.length +
      ml.macroJump.length + ml.jumpIdx.length + jtEntries + microRoot.length +
      microShape.length + microTableEntries }

/-- `O(1)` level ancestor query returning `(parentAnc parent d u, steps)` (`steps ≤ 12`). -/
def laQuery (ds : LevelAncestorDS) (u d : ℕ) : ℕ × ℕ :=
  if d = 0 then (u, 1)
  else if ds.depth.getD u 0 ≤ d then (0, 1)
  else
    let ml := ds.macroData
    if isMacroNode ml.tin ml.tout ds.blockSize u then
      (macroQuery ds.depth ml u d, 6)
    else
      let mr := ds.microRoot.getD u 0
      let du := ds.depth.getD u 0
      let dmr := ds.depth.getD mr 0
      if d ≤ du - dmr then
        let sr := ml.tin.getD mr 0
        let locU := ml.tin.getD u 0 - sr
        let code := ds.microShape.getD mr 0
        let locAnc := ((ds.microTable.getD code []).getD locU []).getD d 0
        (ml.eulerOrder.getD (sr + locAnc) 0, 5)
      else
        let p := ds.parent.getD mr 0
        let d' := d - (du - dmr + 1)
        if d' = 0 then (p, 4)
        else (macroQuery ds.depth ml p d', 10)

/-- Public specification of `LevelAncestorDS`: `O(1)` exact query (`≤ 12` steps), `O(N)` space
(`≤ 21 * N`), and `O(N)` build time (`≤ 31 * N + 2`). -/
@[expose] def LevelAncestorSpec (parent depth : List ℕ) (N : ℕ) (ds : LevelAncestorDS) : Prop :=
  ds.numNodes = N ∧
  ds.space ≤ 21 * N ∧
  ds.buildSteps ≤ 31 * N + 2 ∧
  (∀ u < N, ∀ d ≤ depth.getD u 0,
    (laQuery ds u d).1 = parentAnc parent d u ∧ (laQuery ds u d).2 ≤ 12)

/-- Helper: every micro node `u < N` has a micro-root ancestor `mr < N`. -/
private theorem exists_microRoot {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N B : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N) {tin tout : List ℕ} :
    ∀ fuel u, u < N → depth.getD u 0 ≤ fuel → isMacroNode tin tout B u = false →
      ∃ mr, mr < N ∧ isMicroRoot parent tin tout B mr = true ∧ IsTreeAnc parent mr u
  | 0, u, hu, hd, hmac => by
    have hu0 : u = 0 := by by_contra h; have := (ht.2.2.1 u hu h).2; omega
    subst hu0; rw [isMacroNode_zero] at hmac; exact Bool.noConfusion hmac
  | fuel + 1, u, hu, hd, hmac => by
    have hu0 : u ≠ 0 := by
      intro h0; subst h0; rw [isMacroNode_zero] at hmac; exact Bool.noConfusion hmac
    obtain ⟨hpN, hpd⟩ := ht.2.2.1 u hu hu0
    cases hpm : isMacroNode tin tout B (parent.getD u 0) with
    | true =>
      exact ⟨u, hu, by unfold isMicroRoot; rw [hmac, hpm]; rfl, IsTreeAnc.refl u⟩
    | false =>
      obtain ⟨mr, hmrN, hmr_m, hmr_a⟩ :=
        exists_microRoot ht fuel (parent.getD u 0) hpN (by omega) hpm
      exact ⟨mr, hmrN, hmr_m, IsTreeAnc.step hu0 hmr_a⟩

/-- Helper: `parentAnc` agrees when two parent arrays agree on all `< N`. -/
private theorem parentAnc_congr_lt {p1 p2 depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices p1 depth edges edgeStart N)
    (heq : ∀ u < N, p2.getD u 0 = p1.getD u 0) :
    ∀ d u, u < N → d ≤ depth.getD u 0 → parentAnc p2 d u = parentAnc p1 d u
  | 0, _, _, _ => by rw [parentAnc_zero, parentAnc_zero]
  | d + 1, u, hu, hd => by
    have hu0 : u ≠ 0 := by intro h0; subst h0; have := ht.2.1; omega
    obtain ⟨hpN, hpd⟩ := ht.2.2.1 u hu hu0
    rw [parentAnc_succ, parentAnc_succ, heq u hu]
    exact parentAnc_congr_lt ht heq d (p1.getD u 0) hpN (by omega)

/-- Helper: micro-tree slice decomposition and shape code bound `< 2 ^ (2 * B)`. -/
private theorem micro_slice_code_lt {parent depth ord tin tout : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ} {N B mr : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    (hord_l : ord.length = N) (hord_mem : ∀ v, v ∈ ord ↔ v < N)
    (hrng : ∀ u < N, tin.getD u 0 < tout.getD u 0 ∧ tout.getD u 0 ≤ N)
    (hidx : ∀ t < N, tin.getD (ord.getD t 0) 0 = t)
    (hinj : ∀ u < N, ∀ v < N, tin.getD u 0 = tin.getD v 0 → u = v)
    (hanc : ∀ u < N, ∀ v < N,
      IsTreeAnc parent u v ↔ tin.getD u 0 ≤ tin.getD v 0 ∧ tin.getD v 0 < tout.getD u 0)
    (hord_inv : ∀ x < N, ord.getD (tin.getD x 0) 0 = x)
    (hmrN : mr < N) (hsub_le_B : tout.getD mr 0 - tin.getD mr 0 ≤ B) :
    let sr := tin.getD mr 0
    let er := tout.getD mr 0
    let restSl := (ord.drop (sr + 1)).take (er - (sr + 1))
    (ord.drop sr).take (er - sr) = mr :: restSl ∧
    encodeBits (microTreeBits depth ((ord.drop sr).take (er - sr))) < 2 ^ (2 * B) := by
  intro sr er restSl
  have hmr_rng := hrng mr hmrN
  have hsr_lt_N : sr < N := by dsimp only [sr, er] at hmr_rng ⊢; omega
  have hord_sr : ord.getD sr 0 = mr := hord_inv mr hmrN
  have hsl_cons : (ord.drop sr).take (er - sr) = mr :: restSl := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, List.length_cons, List.length_take, List.length_drop,
        hord_l]
      dsimp only [sr, er] at hmr_rng ⊢; omega
    · intro i hi1 hi2
      cases i with
      | zero =>
        simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
        have hs' : sr < ord.length := by omega
        have hget : ord.getD sr 0 = ord[sr]'hs' := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs', Option.getD_some]
        rw [← hget, hord_sr]
      | succ k =>
        simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ, restSl]
        congr 1; omega
  refine ⟨hsl_cons, ?_⟩
  rw [hsl_cons]
  unfold microTreeBits
  have hrest_len : restSl.length = er - sr - 1 := by
    rw [List.length_take, List.length_drop, hord_l]; dsimp only [sr, er] at hmr_rng ⊢; omega
  have hbits_le : (microTreeBitsAux depth (depth.getD mr 0) restSl).length ≤
      2 * restSl.length := by
    have h1 := microTreeBitsAux_len_le depth (depth.getD mr 0) restSl (depth.getD mr 0)
      (le_refl _) (fun v hv => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        have hj_lt : sr + 1 + j < N := by dsimp only [sr, er] at hmr_rng ⊢; omega
        have hv_ord : restSl[j] = ord.getD (sr + 1 + j) 0 := by
          simp only [restSl, List.getElem_take, List.getElem_drop]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hvN : restSl[j] < N := (hord_mem _).mp (by
          rw [hv_ord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some]
          exact List.getElem_mem _)
        have htv : tin.getD restSl[j] 0 = sr + 1 + j := by rw [hv_ord]; exact hidx _ hj_lt
        have ha := (hanc mr hmrN _ hvN).mpr ⟨by omega, by omega⟩
        have hne : mr ≠ restSl[j] := fun heq => by rw [← heq] at htv; omega
        have := (depth_le_of_isTreeAnc ht hvN ha).2 hne
        omega)
      (fun i hi => by
        have hi_lt : sr + 1 + i < N := by dsimp only [sr, er] at hmr_rng ⊢; omega
        have hv_ord : restSl[i] = ord.getD (sr + 1 + i) 0 := by
          simp only [restSl, List.getElem_take, List.getElem_drop]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hvN : restSl[i] < N := (hord_mem _).mp (by
          rw [hv_ord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
            Option.getD_some]
          exact List.getElem_mem _)
        have htv : tin.getD restSl[i] 0 = sr + 1 + i := by rw [hv_ord]; exact hidx _ hi_lt
        have hrv := (hanc mr hmrN _ hvN).mpr ⟨by omega, by omega⟩
        have hv_ne_mr : restSl[i] ≠ mr := fun heq => by rw [heq] at htv; omega
        have hv0 : restSl[i] ≠ 0 := by
          intro h0; have := (depth_le_of_isTreeAnc ht hvN hrv).2 (Ne.symm hv_ne_mr)
          rw [h0, ht.2.1] at this; omega
        obtain ⟨hpvN, hpvd⟩ := ht.2.2.1 _ hvN hv0
        set prev := ord.getD (sr + i) 0
        have hprevN : prev < N := (hord_mem prev).mp (by
          rw [show prev = ord.getD (sr + i) 0 from rfl, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _)
        have htprev : tin.getD prev 0 = sr + i := hidx _ (by omega)
        have hpv_v := IsTreeAnc.step hv0 (IsTreeAnc.refl (parent.getD restSl[i] 0))
        have h1 := (hanc _ hpvN _ hvN).mp hpv_v
        have hne_tp : tin.getD (parent.getD restSl[i] 0) 0 ≠ tin.getD restSl[i] 0 :=
          fun heq => by have := hinj _ hpvN _ hvN heq; rw [this] at hpvd; omega
        have hpv_prev := (hanc _ hpvN prev hprevN).mpr ⟨by omega, by omega⟩
        have hdle := (depth_le_of_isTreeAnc ht hprevN hpv_prev).1
        have hprev_eq : (if i = 0 then depth.getD mr 0 else
            depth.getD (restSl.getD (i - 1) 0) 0) = depth.getD prev 0 := by
          by_cases hi0 : i = 0
          · subst hi0; simp only [↓reduceIte, prev, Nat.add_zero, hord_sr]
          · simp only [hi0, ↓reduceIte]
            have hr_prev : restSl.getD (i - 1) 0 = prev := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              simp only [restSl, List.getElem_take, List.getElem_drop, prev]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              congr 1; omega
            rw [hr_prev]
        rw [hprev_eq]; omega)
    omega
  have hlt := encodeBits_lt (microTreeBitsAux depth (depth.getD mr 0) restSl)
  have hexp : 1 + (microTreeBitsAux depth (depth.getD mr 0) restSl).length ≤ 2 * B := by
    dsimp only [sr, er] at hrest_len ⊢; omega
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hexp)

/-- **Main Theorem of `LevelAncestor.lean` (Bender–Farach-Colton 2004)**:
every rooted tree satisfying `ValidRootedTreeSlices` admits an unconditional `O(N)`-space,
`O(N)`-build, `O(1)`-query static level ancestor data structure under standard Lean axioms. -/
theorem buildLevelAncestor_spec {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N) :
    LevelAncestorSpec parent depth N (buildLevelAncestor parent depth edges edgeStart N) := by
  set parArr := (List.range N).map fun u => parent.getD u 0
  set depArr := (List.range N).map fun u => depth.getD u 0
  have hparArr_get : ∀ u < N, parArr.getD u 0 = parent.getD u 0 := fun u hu => by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [parArr, hu]), Option.getD_some]
    simp [parArr]
  have hdepArr_get : ∀ u < N, depArr.getD u 0 = depth.getD u 0 := fun u hu => by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [depArr, hu]), Option.getD_some]
    simp [depArr]
  have ht' : ValidRootedTreeSlices parArr depArr edges edgeStart N := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ht
    refine ⟨h1, by rw [hdepArr_get 0 (by omega)]; exact h2, fun u hu hu0 => ?_,
      fun u hu => by rw [hdepArr_get u hu]; exact h4 u hu, h5, fun u hu e he => ?_,
      fun v hv hv0 => ?_, h8⟩
    · obtain ⟨hpN, hpd⟩ := h3 u hu hu0
      rw [hparArr_get u hu, hdepArr_get u hu, hdepArr_get _ hpN]; exact ⟨hpN, hpd⟩
    · obtain ⟨a, b, c⟩ := h6 u hu e he
      rw [hparArr_get _ b]; exact ⟨a, b, c⟩
    · rw [hparArr_get v hv]; exact h7 v hv hv0
  have hml := buildMacroLadders_spec ht'
  set ml := buildMacroLadders parArr depArr edges edgeStart N
  obtain ⟨hN_eq, hB_eq, hord_l, hord_nd, hord_mem, htin_l, htout_l, hrng, hidx, hanc,
    hlad_l, hls_l, hltd_l, hmj_l, hji_l, hjt_le, hml_st, hmq⟩ := hml
  have hinj : ∀ u < N, ∀ v < N, ml.tin.getD u 0 = ml.tin.getD v 0 → u = v := by
    intro u hu v hv heq
    have huv := (hanc u hu v hv).mpr ⟨by omega, by have := (hrng u hu).1; omega⟩
    have hvu := (hanc v hv u hu).mpr ⟨by omega, by have := (hrng v hv).1; omega⟩
    by_contra hne
    have h1 := (depth_le_of_isTreeAnc ht' hv huv).2 hne
    have h2 := (depth_le_of_isTreeAnc ht' hu hvu).2 (Ne.symm hne)
    omega
  have htout : ∀ u < N, ∀ v < N, IsTreeAnc parArr u v → ml.tout.getD v 0 ≤ ml.tout.getD u 0 := by
    intro u hu v hv ha
    have hv_r := hrng v hv
    set t := ml.tout.getD v 0 - 1
    have htN : t < N := by omega
    set w := ml.eulerOrder.getD t 0
    have hwN : w < N := (hord_mem w).mp (by
      rw [show w = ml.eulerOrder[t]'(by omega) by
        rw [show w = ml.eulerOrder.getD t 0 from rfl, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]]
      exact List.getElem_mem _)
    have htw : ml.tin.getD w 0 = t := hidx t htN
    have hvw : IsTreeAnc parArr v w := (hanc v hv w hwN).mpr ⟨by omega, by omega⟩
    have hlt := ((hanc u hu w hwN).mp (ha.trans hvw)).2
    omega
  set B := ml.blockSize
  have hB1 : 1 ≤ B := by rw [hB_eq]; exact le_max_left 1 _
  have hmm := buildMicroMetaAux_spec (B := B) ht' hord_l hord_mem hrng hidx hinj htout hanc
    ml.eulerOrder (List.replicate N 0) (List.replicate N 0) 0 hord_nd
    (fun r hr => (hord_mem r).mp hr) List.length_replicate List.length_replicate
  rcases hmmeq : buildMicroMetaAux parArr depArr ml.eulerOrder ml.tin ml.tout B ml.eulerOrder
      (List.replicate N 0) (List.replicate N 0) 0 with ⟨microRoot, microShape, microMetaSt⟩
  rw [hmmeq] at hmm; dsimp only at hmm
  obtain ⟨hmr_l, hms_l, hmm_inv, hmm_st⟩ := hmm
  set mRoots := ml.eulerOrder.filter (isMicroRoot parArr ml.tin ml.tout B)
  have hmRoots_sum : (mRoots.map fun r => ml.tout.getD r 0 - ml.tin.getD r 0).sum ≤ N := by
    have hnd_mr : mRoots.Nodup := hord_nd.filter _
    have hdisj : (mRoots.toFinset : Set ℕ).PairwiseDisjoint
        (fun r => Finset.Ico (ml.tin.getD r 0) (ml.tout.getD r 0)) := by
      intro r1 hr1 r2 hr2 hne
      rw [Finset.mem_coe, List.mem_toFinset] at hr1 hr2
      obtain ⟨h1o, hm1⟩ := List.mem_filter.mp hr1
      obtain ⟨h2o, hm2⟩ := List.mem_filter.mp hr2
      have hr1N := (hord_mem r1).mp h1o
      have hr2N := (hord_mem r2).mp h2o
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_Ico] at ht1 ht2
      simp only [isMicroRoot, Bool.and_eq_true, Bool.not_eq_true'] at hm1 hm2
      rcases le_or_gt (ml.tin.getD r1 0) (ml.tin.getD r2 0) with hle | hlt'
      · have h12 := (hanc r1 hr1N r2 hr2N).mpr ⟨hle, by omega⟩
        have hr20 : r2 ≠ 0 := by
          intro h0; subst h0; have := hm2.1
          rw [isMacroNode_zero] at this; exact Bool.noConfusion this
        have h1p2 : IsTreeAnc parArr r1 (parArr.getD r2 0) := by
          cases h12 with
          | refl => exact absurd rfl hne
          | step _ h => exact h
        have := isMacroNode_of_isTreeAnc ht' B hanc htout hr1N
          (ht'.2.2.1 r2 hr2N hr20).1 h1p2 hm2.2
        exact absurd this (by simp [hm1.1])
      · have h21 := (hanc r2 hr2N r1 hr1N).mpr ⟨by omega, by omega⟩
        have hr10 : r1 ≠ 0 := by
          intro h0; subst h0; have := hm1.1
          rw [isMacroNode_zero] at this; exact Bool.noConfusion this
        have h2p1 : IsTreeAnc parArr r2 (parArr.getD r1 0) := by
          cases h21 with
          | refl => exact absurd rfl hne.symm
          | step _ h => exact h
        have := isMacroNode_of_isTreeAnc ht' B hanc htout hr2N
          (ht'.2.2.1 r1 hr1N hr10).1 h2p1 hm1.2
        exact absurd this (by simp [hm2.1])
    have hsub : mRoots.toFinset.biUnion
        (fun r => Finset.Ico (ml.tin.getD r 0) (ml.tout.getD r 0)) ⊆ Finset.range N := by
      intro t ht_m
      rw [Finset.mem_biUnion] at ht_m
      obtain ⟨r, hr, ht_ico⟩ := ht_m
      rw [List.mem_toFinset] at hr
      have hrN := (hord_mem r).mp (List.mem_filter.mp hr).1
      rw [Finset.mem_Ico] at ht_ico
      rw [Finset.mem_range]; have := (hrng r hrN).2; omega
    calc (mRoots.map fun r => ml.tout.getD r 0 - ml.tin.getD r 0).sum
        = ∑ r ∈ mRoots.toFinset, (ml.tout.getD r 0 - ml.tin.getD r 0) := by
          rw [← List.sum_toFinset _ hnd_mr]
      _ = ∑ r ∈ mRoots.toFinset, (Finset.Ico (ml.tin.getD r 0) (ml.tout.getD r 0)).card := by
          refine Finset.sum_congr rfl fun r _ => (Nat.card_Ico _ _).symm
      _ = (mRoots.toFinset.biUnion
            (fun r => Finset.Ico (ml.tin.getD r 0) (ml.tout.getD r 0))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.range N).card := Finset.card_le_card hsub
      _ = N := Finset.card_range N
  set microTable := (List.range (2 ^ (2 * B))).map (decodeMicroTable B)
  have hmt_entries : (microTable.map fun m => (m.map List.length).sum).sum ≤ 4 * N := by
    have h1 : (microTable.map fun m => (m.map List.length).sum).sum ≤
        2 ^ (2 * B) * (B * B) := by
      have haux : ∀ (codes : List ℕ),
          ((codes.map (decodeMicroTable B)).map fun m => (m.map List.length).sum).sum ≤
          codes.length * (B * B) := by
        intro codes; induction codes with
        | nil => simp
        | cons c cs ihc =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have := decodeMicroTable_entries_le B c; omega
      simpa [microTable, List.length_range] using haux (List.range (2 ^ (2 * B)))
    have h2 : 2 ^ (2 * B) * (B * B) ≤ 4 * N := by rw [hB_eq]; exact microTable_entries_le N ht.1
    omega
  have hmt_steps : 3 * 2 ^ (2 * B) * (B * B) ≤ 12 * N := by
    have h2 : 2 ^ (2 * B) * (B * B) ≤ 4 * N := by rw [hB_eq]; exact microTable_entries_le N ht.1
    rw [Nat.mul_assoc]; omega
  have hds_eq : buildLevelAncestor parent depth edges edgeStart N =
      { numNodes := N, blockSize := B, parent := parArr, depth := depArr, macroData := ml,
        microRoot := microRoot, microShape := microShape, microTable := microTable,
        buildSteps := ml.buildSteps + microMetaSt + 3 * 2 ^ (2 * B) * (B * B) + 2 * N,
        space := parArr.length + depArr.length + ml.eulerOrder.length + ml.tin.length +
          ml.tout.length + ml.ladderNodes.length + ml.ladStart.length + ml.ladTopDepth.length +
          ml.macroJump.length + ml.jumpIdx.length + (ml.jumpTable.map List.length).sum +
          microRoot.length + microShape.length +
          (microTable.map fun m => (m.map List.length).sum).sum } := by
    unfold buildLevelAncestor
    dsimp only [parArr, depArr, ml, B]
    rw [hmmeq]
  set ds := buildLevelAncestor parent depth edges edgeStart N
  have hds_space : ds.space ≤ 21 * N := by
    rw [show ds = _ from hds_eq]; dsimp only
    have h1 : parArr.length = N := by simp [parArr]
    have h2 : depArr.length = N := by simp [depArr]
    omega
  have hds_build : ds.buildSteps ≤ 31 * N + 2 := by
    rw [show ds = _ from hds_eq]; dsimp only
    omega
  refine ⟨by rw [show ds = _ from hds_eq], hds_space, hds_build, ?_⟩
  intro u huN d hd_le
  have hpa_eq : parentAnc parArr d u = parentAnc parent d u :=
    parentAnc_congr_lt ht hparArr_get d u huN hd_le
  rw [← hpa_eq]
  have hd_le' : d ≤ depArr.getD u 0 := by rw [hdepArr_get u huN]; exact hd_le
  rw [show ds = _ from hds_eq]
  unfold laQuery
  dsimp only
  by_cases hd0 : d = 0
  · subst hd0; rw [parentAnc_zero]; simp
  · simp only [hd0, ↓reduceIte]
    by_cases hd_full : depArr.getD u 0 ≤ d
    · simp only [hd_full, ↓reduceIte]
      have hdeq : d = depArr.getD u 0 := by omega
      rw [hdeq]; exact ⟨(parentAnc_eq_zero_of_depth ht' huN).symm, by decide⟩
    · simp only [hd_full, ↓reduceIte]
      cases humac : isMacroNode ml.tin ml.tout B u with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hmq u huN humac d (by omega) hd_le', by decide⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨mr, hmrN, hmr_m, hmr_anc⟩ :=
          exists_microRoot ht' N u huN (by have := ht'.2.2.2.1 u huN; omega) humac
        have hmr_in : mr ∈ mRoots :=
          List.mem_filter.mpr ⟨(hord_mem mr).mpr hmrN, hmr_m⟩
        obtain ⟨hms_mr, hmr_set⟩ := hmm_inv mr hmr_in
        have hmr_eq : microRoot.getD u 0 = mr := hmr_set u huN hmr_anc
        rw [hmr_eq]
        have hdu_ge_dmr : depArr.getD mr 0 ≤ depArr.getD u 0 :=
          (depth_le_of_isTreeAnc ht' huN hmr_anc).1
        simp only [isMicroRoot, Bool.and_eq_true, Bool.not_eq_true'] at hmr_m
        have hmr_ne0 : mr ≠ 0 := by
          intro h0; subst h0; have := hmr_m.1
          rw [isMacroNode_zero] at this; exact Bool.noConfusion this
        have hsub_le_B : ml.tout.getD mr 0 - ml.tin.getD mr 0 ≤ B := by
          by_contra hgt
          have htr := (isMacroNode_iff ml.tin ml.tout B mr).mpr (Or.inr (by omega))
          exact Bool.noConfusion (htr.symm.trans hmr_m.1)
        have hord_inv : ∀ x < N, ml.eulerOrder.getD (ml.tin.getD x 0) 0 = x := by
          intro x hxN
          have hmem_x : x ∈ ml.eulerOrder := (hord_mem x).mpr hxN
          obtain ⟨t, ht_l, hgt⟩ := List.mem_iff_getElem.mp hmem_x
          have hord_t : ml.eulerOrder.getD t 0 = x := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_l, Option.getD_some, hgt]
          have htx : ml.tin.getD x 0 = t := by rw [← hord_t]; exact hidx t (by omega)
          rw [htx, hord_t]
        by_cases hd_in : d ≤ depArr.getD u 0 - depArr.getD mr 0
        · simp only [hd_in, ↓reduceIte]
          refine ⟨?_, by decide⟩
          set sr := ml.tin.getD mr 0
          set er := ml.tout.getD mr 0
          set restSl := (ml.eulerOrder.drop (sr + 1)).take (er - (sr + 1))
          have hord_sr : ml.eulerOrder.getD sr 0 = mr := hord_inv mr hmrN
          obtain ⟨hsl_cons, hcode_lt'⟩ :=
            micro_slice_code_lt ht' hord_l hord_mem hrng hidx hinj hanc hord_inv hmrN hsub_le_B
          have hcode_lt : microShape.getD mr 0 < 2 ^ (2 * B) := by
            rw [hms_mr]; exact hcode_lt'
          have hrest_len : restSl.length = er - sr - 1 := by
            rw [List.length_take, List.length_drop, hord_l]; have := hrng mr hmrN; omega
          have hmt_get : microTable.getD (microShape.getD mr 0) [] =
              decodeMicroTable B (microShape.getD mr 0) := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem
                (by simp only [microTable, List.length_map, List.length_range]; exact hcode_lt),
              Option.getD_some]
            simp [microTable]
          rw [hmt_get]
          unfold decodeMicroTable
          rw [hms_mr, decodeBits_encodeBits,
            show (ml.eulerOrder.drop sr).take (er - sr) = mr :: restSl from hsl_cons]
          unfold microTreeBits
          have hu_ne_mr : u ≠ mr := fun heq => by rw [heq] at hd_in; omega
          have htin_u_gt : sr < ml.tin.getD u 0 := by
            have h1 := ((hanc mr hmrN u huN).mp hmr_anc).1
            have h2 : sr ≠ ml.tin.getD u 0 := fun heq => hu_ne_mr (hinj mr hmrN u huN heq).symm
            omega
          have htin_u_lt : ml.tin.getD u 0 < er := ((hanc mr hmrN u huN).mp hmr_anc).2
          have hu_ord : ml.eulerOrder.getD (ml.tin.getD u 0) 0 = u := hord_inv u huN
          have hdec := decodeMicroSteps_microTreeBits_spec ht' hord_l hrng hidx hord_mem hanc hmrN
            hsub_le_B restSl 1 mr [0] ((List.replicate B []).set 0 [0]) (by simp) (le_refl 1)
            (by omega) rfl (by simp only [Nat.add_sub_cancel]; exact hord_sr.symm) (by simp)
            (fun d' hd' => by
              have hd'0 : d' = 0 := by omega
              subst hd'0; rw [parentAnc_zero]; simp)
            (ml.tin.getD u 0 - sr - 1) (by omega)
          dsimp only at hdec
          have hidx_u1 : sr + 1 + (ml.tin.getD u 0 - sr - 1) = ml.tin.getD u 0 := by omega
          have hidx_u2 : 1 + (ml.tin.getD u 0 - sr - 1) = ml.tin.getD u 0 - sr := by omega
          rw [hidx_u1, hu_ord, hidx_u2] at hdec
          rw [hdec d hd_in]
          -- Show `sr + (tin[anc] - sr) = tin[anc]` and `eulerOrder[tin[anc]] = anc`
          set anc := parentAnc parArr d u
          obtain ⟨hancN, hanc_d, hanc_u⟩ := parentAnc_lt_and_depth ht' d u huN hd_le'
          have hmr_anc_anc : IsTreeAnc parArr mr anc := by
            have hsub_anc : parentAnc parArr (depArr.getD anc 0 - depArr.getD mr 0) anc = mr := by
              rw [show anc = parentAnc parArr d u from rfl, ← parentAnc_add,
                show depArr.getD (parentAnc parArr d u) 0 - depArr.getD mr 0 + d =
                  depArr.getD u 0 - depArr.getD mr 0 by omega]
              exact parentAnc_eq_of_isTreeAnc ht' huN hmr_anc
            rw [← hsub_anc]
            exact (parentAnc_lt_and_depth ht' (depArr.getD anc 0 - depArr.getD mr 0) anc hancN
              (by omega)).2.2
          have htin_anc_ge : sr ≤ ml.tin.getD anc 0 := ((hanc mr hmrN anc hancN).mp hmr_anc_anc).1
          rw [Nat.add_sub_cancel' htin_anc_ge]
          exact hord_inv anc hancN
        · simp only [hd_in, ↓reduceIte]
          set p := parArr.getD mr 0
          obtain ⟨hpN, hpd⟩ := ht'.2.2.1 mr hmrN hmr_ne0
          change depArr.getD mr 0 = depArr.getD p 0 + 1 at hpd
          set d' := d - (depArr.getD u 0 - depArr.getD mr 0 + 1)
          have hanc_p : parentAnc parArr (depArr.getD u 0 - depArr.getD mr 0 + 1) u = p := by
            rw [parentAnc_succ_right, parentAnc_eq_of_isTreeAnc ht' huN hmr_anc]
          by_cases hd'0 : d' = 0
          · simp only [hd'0, ↓reduceIte]
            have hdeq : d = depArr.getD u 0 - depArr.getD mr 0 + 1 := by omega
            rw [hdeq, hanc_p]
            exact ⟨rfl, by decide⟩
          · simp only [hd'0, ↓reduceIte]
            refine ⟨?_, by decide⟩
            rw [hmq p hpN hmr_m.2 d' (by omega) (by omega), ← hanc_p, ← parentAnc_add]
            congr 1; omega

end LevelAncestorFull

end

end Papers.arxiv_2106_01595

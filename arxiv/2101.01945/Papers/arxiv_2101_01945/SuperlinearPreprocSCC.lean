module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.SuperlinearPreprocSCCPass1

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7.1 Support: Kosaraju Pass 2 & Combined SCC Decomposition on CSR Graphs

Verifies Pass 2 (`kosarajuPass2Prog_spec`) and the combined 2-pass Kosaraju SCC decomposition
(`kosarajuSCCProg_spec`) on an unlabeled CSR graph `G` and its reversal `GR` in `O(V + M)`
Word-RAM steps.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 4. Pass 2 Invariant, Potential, and Correctness -/

/-- Number of outgoing `G`-edges already scanned in Pass 2 BFS. -/
@[expose] def pass2EdgesScanned (G : CSRGraph) (st : RAMState) : ℕ :=
  (∑ i ∈ Finset.range (st.regs 31),
    (G.off (st.mem 23 i + 1) - G.off (st.mem 23 i))) +
  if st.regs 31 < st.regs 32 then st.regs 33 - G.off (st.mem 23 (st.regs 31)) else 0

/-- Pass 2 potential `(V - ordIdx) + (V - qHead) + (M - edgesScanned)`. -/
@[expose] def pass2Pot (G : CSRGraph) (st : RAMState) : ℕ :=
  (G.numVerts - st.regs 30) + (G.numVerts - st.regs 31) +
    (G.numEdges - pass2EdgesScanned G st)

/-- Full Pass 2 loop invariant for `kosarajuPass2Prog` on `G` using `order` from bank `18`. -/
structure Pass2Inv (G : CSRGraph) (st0 st : RAMState) : Prop where
  hregs : ∀ r < 30, r ≠ 7 → st.regs r = st0.regs r
  hmems : ∀ b, b ≠ 19 → b ≠ 20 → b ≠ 22 → b ≠ 23 → ∀ a, st.mem b a = st0.mem b a
  hordIdx_le : st.regs 30 ≤ G.numVerts
  hq_le : st.regs 31 ≤ st.regs 32
  hqTail_le : st.regs 32 ≤ G.numVerts
  hnumSCC_le : st.regs 7 ≤ st.regs 32
  hactive_pos : st.regs 31 < st.regs 32 → 0 < st.regs 7
  hord_seen : ∀ t < st.regs 30, st.mem 20 (st0.mem 18 (G.numVerts - 1 - t)) = 1
  hseen_01 : ∀ v < G.numVerts, st.mem 20 v = 0 ∨ st.mem 20 v = 1
  hq_lt : ∀ i < st.regs 32, st.mem 23 i < G.numVerts
  hq_seen : ∀ i < st.regs 32, st.mem 20 (st.mem 23 i) = 1
  hq_inj : ∀ i j, i < st.regs 32 → j < st.regs 32 → st.mem 23 i = st.mem 23 j → i = j
  hseen_in_q : ∀ v < G.numVerts, st.mem 20 v = 1 → ∃ i < st.regs 32, st.mem 23 i = v
  hcomp_lt : ∀ v < G.numVerts, st.mem 20 v = 1 → st.mem 19 v < st.regs 7
  hsccOff0 : 0 < st.regs 7 → st.mem 22 0 = 0
  hsccOff_mono : ∀ c, c + 1 < st.regs 7 → st.mem 22 c < st.mem 22 (c + 1)
  hsccOff_last_lt : ∀ c < st.regs 7, st.mem 22 c < st.regs 32
  hsccOff_head : st.regs 31 < st.regs 32 → st.mem 22 (st.regs 7 - 1) ≤ st.regs 31
  hq_comp_eq : ∀ c < st.regs 7, ∀ i, st.mem 22 c ≤ i →
    i < (if c + 1 < st.regs 7 then st.mem 22 (c + 1) else st.regs 32) →
    st.mem 19 (st.mem 23 i) = c
  hcur_ge : st.regs 31 < st.regs 32 → G.off (st.mem 23 (st.regs 31)) ≤ st.regs 33
  hcur_le : st.regs 31 < st.regs 32 → st.regs 33 ≤ st.regs 34
  hcur_end : st.regs 31 < st.regs 32 → st.regs 34 = G.off (st.mem 23 (st.regs 31) + 1)
  hclosed_head : ∀ i < st.regs 31, ∀ w, G.hasEdge (st.mem 23 i) w →
    st.mem 20 w = 1 ∧ st.mem 19 w ≤ st.mem 19 (st.mem 23 i)
  hclosed_cur : st.regs 31 < st.regs 32 →
    ∀ p, G.off (st.mem 23 (st.regs 31)) ≤ p → p < st.regs 33 →
    st.mem 20 (G.dst p) = 1 ∧ st.mem 19 (G.dst p) ≤ st.regs 7 - 1
  hsame_scc : ∀ c < st.regs 7, ∀ v < G.numVerts, st.mem 20 v = 1 → st.mem 19 v = c →
    G.SameSCC (st.mem 23 (st.mem 22 c)) v
  hroot_ord : ∀ c < st.regs 7,
    st.regs 31 < st.regs 32 → c = st.regs 7 - 1 →
    ∃ t < st.regs 30, st0.mem 18 (G.numVerts - 1 - t) = st.mem 23 (st.mem 22 c) ∧
      ∀ t' < t, st.mem 20 (st0.mem 18 (G.numVerts - 1 - t')) = 1 ∧
        st.mem 19 (st0.mem 18 (G.numVerts - 1 - t')) < c
  hclosed_prev : ∀ u v, G.hasEdge u v → st.mem 20 u = 1 →
    (st.regs 31 < st.regs 32 → st.mem 19 u < st.regs 7 - 1) →
    st.mem 20 v = 1 ∧ st.mem 19 v ≤ st.mem 19 u

private theorem pass2Inv_of_sameMem {G : CSRGraph} {st0 st st' : RAMState}
    (hinv : Pass2Inv G st0 st) (hm : st'.mem = st.mem) (hr7 : st'.regs 7 = st.regs 7)
    (hr32 : st'.regs 32 = st.regs 32)
    (hregs : ∀ r < 30, r ≠ 7 → st'.regs r = st0.regs r)
    (hordIdx_le : st'.regs 30 ≤ G.numVerts)
    (hq_le : st'.regs 31 ≤ st'.regs 32)
    (hactive_pos : st'.regs 31 < st'.regs 32 → 0 < st'.regs 7)
    (hord_seen : ∀ t < st'.regs 30, st'.mem 20 (st0.mem 18 (G.numVerts - 1 - t)) = 1)
    (hsccOff_head : st'.regs 31 < st'.regs 32 → st'.mem 22 (st'.regs 7 - 1) ≤ st'.regs 31)
    (hcur_ge : st'.regs 31 < st'.regs 32 → G.off (st'.mem 23 (st'.regs 31)) ≤ st'.regs 33)
    (hcur_le : st'.regs 31 < st'.regs 32 → st'.regs 33 ≤ st'.regs 34)
    (hcur_end : st'.regs 31 < st'.regs 32 → st'.regs 34 = G.off (st'.mem 23 (st'.regs 31) + 1))
    (hclosed_head : ∀ i < st'.regs 31, ∀ w, G.hasEdge (st'.mem 23 i) w →
      st'.mem 20 w = 1 ∧ st'.mem 19 w ≤ st'.mem 19 (st'.mem 23 i))
    (hclosed_cur : st'.regs 31 < st'.regs 32 →
      ∀ p, G.off (st'.mem 23 (st'.regs 31)) ≤ p → p < st'.regs 33 →
      st'.mem 20 (G.dst p) = 1 ∧ st'.mem 19 (G.dst p) ≤ st'.regs 7 - 1)
    (hroot_ord : ∀ c < st'.regs 7,
      st'.regs 31 < st'.regs 32 → c = st'.regs 7 - 1 →
      ∃ t < st'.regs 30, st0.mem 18 (G.numVerts - 1 - t) = st'.mem 23 (st'.mem 22 c) ∧
        ∀ t' < t, st'.mem 20 (st0.mem 18 (G.numVerts - 1 - t')) = 1 ∧
          st'.mem 19 (st0.mem 18 (G.numVerts - 1 - t')) < c)
    (hclosed_prev : ∀ u v, G.hasEdge u v → st'.mem 20 u = 1 →
      (st'.regs 31 < st'.regs 32 → st'.mem 19 u < st'.regs 7 - 1) →
      st'.mem 20 v = 1 ∧ st'.mem 19 v ≤ st'.mem 19 u) :
    Pass2Inv G st0 st' :=
  { hregs, hordIdx_le, hq_le, hactive_pos, hord_seen, hsccOff_head,
    hcur_ge, hcur_le, hcur_end, hclosed_head, hclosed_cur, hroot_ord, hclosed_prev,
    hmems := hm ▸ hinv.hmems
    hqTail_le := hr32 ▸ hinv.hqTail_le
    hnumSCC_le := hr7 ▸ hr32 ▸ hinv.hnumSCC_le
    hseen_01 := hm ▸ hinv.hseen_01
    hq_lt := hm ▸ hr32 ▸ hinv.hq_lt
    hq_seen := hm ▸ hr32 ▸ hinv.hq_seen
    hq_inj := hm ▸ hr32 ▸ hinv.hq_inj
    hseen_in_q := hm ▸ hr32 ▸ hinv.hseen_in_q
    hcomp_lt := hm ▸ hr7 ▸ hinv.hcomp_lt
    hsccOff0 := hm ▸ hr7 ▸ hinv.hsccOff0
    hsccOff_mono := hm ▸ hr7 ▸ hinv.hsccOff_mono
    hsccOff_last_lt := hm ▸ hr7 ▸ hr32 ▸ hinv.hsccOff_last_lt
    hq_comp_eq := hm ▸ hr7 ▸ hr32 ▸ hinv.hq_comp_eq
    hsame_scc := hm ▸ hr7 ▸ hinv.hsame_scc }

private theorem Pass2Inv.edgesScanned_le {G : CSRGraph} {st0 st : RAMState}
    (h : Pass2Inv G st0 st) : pass2EdgesScanned G st ≤ G.numEdges := by
  dsimp only [pass2EdgesScanned]
  have hsub_sum : ∀ m ≤ st.regs 32,
      ∑ i ∈ Finset.range m, (G.off (st.mem 23 i + 1) - G.off (st.mem 23 i)) ≤ G.numEdges := by
    intro m hm
    rw [← G.sum_outDeg]
    have himg : (Finset.range m).image (fun i ↦ st.mem 23 i) ⊆ Finset.range G.numVerts := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (h.hq_lt i (by rw [Finset.mem_range] at hi; omega))
    calc ∑ i ∈ Finset.range m, (G.off (st.mem 23 i + 1) - G.off (st.mem 23 i))
        = ∑ v ∈ (Finset.range m).image (fun i ↦ st.mem 23 i), (G.off (v + 1) - G.off v) := by
          rw [Finset.sum_image (fun i hi j hj hij ↦
            h.hq_inj i j (by simp only [Finset.mem_coe, Finset.mem_range] at hi; omega)
              (by simp only [Finset.mem_coe, Finset.mem_range] at hj; omega) hij)]
      _ ≤ ∑ v ∈ Finset.range G.numVerts, (G.off (v + 1) - G.off v) :=
          Finset.sum_le_sum_of_subset himg
  split_ifs with hlt
  · have hle := hsub_sum (st.regs 31 + 1) (by omega)
    rw [Finset.sum_range_succ] at hle
    have hcur1 := h.hcur_le hlt
    have hcur2 := h.hcur_end hlt
    omega
  · exact (hsub_sum (st.regs 31) h.hq_le).trans (by omega)

private theorem Pass2Inv.qTail_lt_of_unseen {G : CSRGraph} {st0 st : RAMState}
    (h : Pass2Inv G st0 st) {w : ℕ} (hw : w < G.numVerts) (huw : st.mem 20 w = 0) :
    st.regs 32 < G.numVerts := by
  have hsub : (Finset.range (st.regs 32)).image (fun i ↦ st.mem 23 i) ⊆
      (Finset.range G.numVerts).erase w := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    have hi' := Finset.mem_range.mp hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (h.hq_lt i hi')⟩
    intro heq
    have hs := h.hq_seen i hi'
    rw [heq, huw] at hs; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (fun i hi j hj hij ↦
    h.hq_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij),
    Finset.card_range, Finset.card_erase_of_mem (Finset.mem_range.mpr hw),
    Finset.card_range] at hcard
  omega

/-- Helper: if `x` is already in a closed previous component `< curC`, then any `y` reachable from
`x` in `G` is also already seen with `comp[y] < curC`. -/
private theorem Pass2Inv.reaches_prev_closed {G : CSRGraph} {st0 st : RAMState}
    (h : Pass2Inv G st0 st) {x y : ℕ}
    (hseen : st.mem 20 x = 1) (hlt : st.mem 19 x < st.regs 7 - 1) (hxy : G.reaches x y) :
    st.mem 20 y = 1 ∧ st.mem 19 y < st.regs 7 - 1 := by
  have hgen : ∀ z, Relation.ReflTransGen G.hasEdge x z →
      st.mem 20 z = 1 ∧ st.mem 19 z < st.regs 7 - 1 := by
    intro z hrt
    induction hrt with
    | refl => exact ⟨hseen, hlt⟩
    | @tail p q _ hpq ih =>
      obtain ⟨hsq, hcq⟩ := h.hclosed_prev p q hpq ih.1 (fun _ ↦ ih.2)
      exact ⟨hsq, lt_of_le_of_lt hcq ih.2⟩
  exact hgen y hxy.2.2

/-- Key Kosaraju Pass 2 lemma: when BFS from root `r` of the current component `curC` discovers an
unseen vertex `w` via an edge `u → w` (with `u` in `curC`), `w` MUST belong to `r`'s SCC! -/
private theorem Pass2Inv.discovered_same_scc {G GR : CSRGraph} {st0 st : RAMState}
    (hV : GR.numVerts = G.numVerts)
    (hrev : ∀ u v, GR.hasEdge u v ↔ G.hasEdge v u)
    (hkos : ∀ a b, GR.hasEdge b a → ¬ GR.reaches a b →
      ∃ idx < G.numVerts, GR.SameSCC b (st0.mem 18 idx) ∧
        ∀ idx_x < G.numVerts, GR.reaches a (st0.mem 18 idx_x) → idx_x < idx)
    (h : Pass2Inv G st0 st) (hact : st.regs 31 < st.regs 32)
    {u w : ℕ} (hu : u < G.numVerts) (hsu : st.mem 20 u = 1)
    (hcu : st.mem 19 u = st.regs 7 - 1)
    (huw : G.hasEdge u w) (hseenW : st.mem 20 w = 0) :
    G.SameSCC (st.mem 23 (st.mem 22 (st.regs 7 - 1))) w := by
  have hpos := h.hactive_pos hact
  set curC := st.regs 7 - 1
  set r := st.mem 23 (st.mem 22 curC)
  have hru : G.SameSCC r u := h.hsame_scc curC (by omega) u hu hsu hcu
  have hrw : G.reaches r w := CSRGraph.reaches_trans hru.1 (G.reaches_single huw)
  refine ⟨hrw, ?_⟩
  by_contra hno
  obtain ⟨a, b, hra, hab, hnab, hbw⟩ := G.exists_scc_escape_edge hrw hno
  have hGR_ba : GR.hasEdge b a := (hrev b a).mpr hab
  have hGR_no : ¬ GR.reaches a b := by
    intro h1
    have hG_ba : G.reaches b a := (CSRGraph.reaches_rev_iff hV hrev a b).mp h1
    exact hnab ⟨G.reaches_single hab, hG_ba⟩
  obtain ⟨idx, hidx, hyC_GR, hlt_ord⟩ := hkos a b hGR_ba hGR_no
  obtain ⟨t, ht_lt, hrt, hprev_t⟩ := h.hroot_ord curC (by omega) hact rfl
  have hordIdx_le := h.hordIdx_le
  have hr_idx : G.numVerts - 1 - t < G.numVerts := by omega
  have hGR_ar : GR.reaches a r := (CSRGraph.reaches_rev_iff hV hrev a r).mpr hra.1
  have hlt_idx : G.numVerts - 1 - t < idx :=
    hlt_ord (G.numVerts - 1 - t) hr_idx (by rw [hrt]; exact hGR_ar)
  set t' := G.numVerts - 1 - idx
  have ht'_lt : t' < t := by omega
  have hidx_eq : G.numVerts - 1 - t' = idx := by omega
  obtain ⟨hy_seen, hy_prev⟩ := hprev_t t' ht'_lt
  rw [hidx_eq] at hy_seen hy_prev
  have hyb_G : G.reaches (st0.mem 18 idx) b :=
    (CSRGraph.reaches_rev_iff hV hrev b (st0.mem 18 idx)).mp hyC_GR.1
  have hyw_G : G.reaches (st0.mem 18 idx) w := CSRGraph.reaches_trans hyb_G hbw
  have hw_seen := (h.reaches_prev_closed hy_seen hy_prev hyw_G).1
  omega

private theorem exec_ite_pos {c : RAMExpr} {p1 p2 : RAMProg} {inp : RAMInput} {st : RAMState}
    (hc : c.eval inp st.regs ≠ 0) :
    (RAMProg.ite c p1 p2).exec inp st =
      let r := p1.exec inp st
      (r.1, 1 + c.ops + r.2.1, max (c.maxVal inp st.regs) r.2.2) := by
  simp only [
    RAMProg.exec_ite,
    hc, ne_eq, not_false_eq_true, ↓reduceIte]

private theorem exec_ite_zero {c : RAMExpr} {p1 p2 : RAMProg} {inp : RAMInput} {st : RAMState}
    (hc : c.eval inp st.regs = 0) :
    (RAMProg.ite c p1 p2).exec inp st =
      let r := p2.exec inp st
      (r.1, 1 + c.ops + r.2.1, max (c.maxVal inp st.regs) r.2.2) := by
  simp only [
    RAMProg.exec_ite,
    hc, ne_eq, not_true_eq_false, ↓reduceIte]

private theorem exec_seq_eq {p q : RAMProg} {inp : RAMInput} {st st1 st2 : RAMState}
    {s1 s2 m1 m2 : ℕ} (hp : p.exec inp st = (st1, s1, m1))
    (hq : q.exec inp st1 = (st2, s2, m2)) :
    (RAMProg.seq p q).exec inp st = (st2, s1 + s2, max m1 m2) := by
  simp only [
    RAMProg.exec_seq,
    hp, hq]

private def Pass2StepGoal (G : CSRGraph) (inp : RAMInput) (st0 st : RAMState) : Prop :=
  let (st', s, m) := kosarajuPass2Body.exec inp st
  Pass2Inv G st0 st' ∧ pass2Pot G st' < pass2Pot G st ∧ s ≤ 28 ∧
    m ≤ max (max G.numVerts G.numEdges) 30

private theorem pass2_B_bounds (V M : ℕ) :
    let B := max (max V M) 30
    V ≤ B ∧ M ≤ B ∧ 30 ≤ B :=
  ⟨(le_max_left _ _).trans (le_max_left _ _),
   (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩

private theorem kosarajuPass2Body_step_1a (G GR : CSRGraph) (inp : RAMInput) (st0 st : RAMState)
    (hV_eq : GR.numVerts = G.numVerts)
    (hrev : ∀ u v, GR.hasEdge u v ↔ G.hasEdge v u)
    (hGoff : ∀ i ≤ G.numVerts, st0.mem 1 i = G.off i)
    (hGdst : ∀ p < G.numEdges, st0.mem 2 p = G.dst p)
    (hkos : ∀ a b, GR.hasEdge b a → ¬ GR.reaches a b →
      ∃ idx < G.numVerts, GR.SameSCC b (st0.mem 18 idx) ∧
        ∀ idx_x < G.numVerts, GR.reaches a (st0.mem 18 idx_x) → idx_x < idx)
    (hinv : Pass2Inv G st0 st)
    (hact : st.regs 31 < st.regs 32)
    (hlt_e : st.regs 33 < st.regs 34) :
    Pass2StepGoal G inp st0 st := by
      dsimp only [Pass2StepGoal]
      set V := G.numVerts; set M := G.numEdges; set B := max (max V M) 30
      obtain ⟨hB_V, hB_M, hB_30⟩ := pass2_B_bounds V M
      have _hm1 : ∀ i ≤ V, st.mem 1 i = G.off i := fun i hi ↦ by
        rw [hinv.hmems 1 (by decide) (by decide) (by decide) (by decide) i]; exact hGoff i hi
      have hm2 : ∀ p < M, st.mem 2 p = G.dst p := fun p hp ↦ by
        rw [hinv.hmems 2 (by decide) (by decide) (by decide) (by decide) p]; exact hGdst p hp
      have hordIdx_le := hinv.hordIdx_le
      have hq_le := hinv.hq_le
      have hqTail_le := hinv.hqTail_le
      have hnumSCC_le := hinv.hnumSCC_le
      have hed_le := hinv.edgesScanned_le
      have hpos := hinv.hactive_pos hact
      have hcond1 : (RAMExpr.binOp .lt (.reg 31) (.reg 32)).eval inp st.regs ≠ 0 := by
        simp [hact]
      have hcond2 : (RAMExpr.binOp .lt (.reg 33) (.reg 34)).eval inp st.regs ≠ 0 := by
        simp [hlt_e]
      set qH := st.regs 31
      set qT := st.regs 32
      set curE := st.regs 33
      set curEnd := st.regs 34
      set u := st.mem 23 qH
      have hu_lt : u < V := hinv.hq_lt qH (by omega)
      have hsu : st.mem 20 u = 1 := hinv.hq_seen qH (by omega)
      have hcur_ge : G.off u ≤ curE := hinv.hcur_ge hact
      have hcur_le : curE ≤ curEnd := hinv.hcur_le hact
      have hcur_end : curEnd = G.off (u + 1) := hinv.hcur_end hact
      have hcurEnd_le : curEnd ≤ M := hcur_end ▸ G.off_le_numEdges (u + 1) hu_lt
      have hcu : st.mem 19 u = st.regs 7 - 1 := by
        have h := hinv.hq_comp_eq (st.regs 7 - 1) (by omega) qH (hinv.hsccOff_head hact)
          (by simp only [show ¬ (st.regs 7 - 1 + 1 < st.regs 7) by omega, ↓reduceIte]; exact hact)
        exact h
      rw [kosarajuPass2Body_eq, exec_ite_pos hcond1, exec_ite_pos hcond2]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      have hcurE_M : curE < M := by omega
      set w := G.dst curE
      have hw_lt : w < V := G.hdst curE hcurE_M
      have huw : G.hasEdge u w := ⟨hu_lt, curE, hcur_ge, by omega, rfl⟩
      have hm2_e : st.mem 2 curE = w := hm2 curE hcurE_M
      have hsw_01 := hinv.hseen_01 w hw_lt
      simp only [show st.regs 31 = qH from rfl, show st.regs 32 = qT from rfl,
        show st.regs 33 = curE from rfl, show st.regs 34 = curEnd from rfl,
        hact, hlt_e, ↓reduceIte,
        RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 35),
        RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 33), hm2_e]
      by_cases hsw0 : st.mem 20 w = 0
      · -- Branch 1a-i: `w` unseen, assign `comp[w] = ℓ - 1` and push to `sccVerts[qT]`
        have hqT_lt : qT < V := hinv.qTail_lt_of_unseen hw_lt hsw0
        have hsame_w := hinv.discovered_same_scc hV_eq hrev hkos hact
          hu_lt hsu hcu huw hsw0
        simp only [hsw0, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
          RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 36),
          RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 33),
          RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 36),
          RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 33),
          RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 35),
          RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 36),
          RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 33),
          RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 35),
          show st.regs 32 = qT from rfl]
        set st' := (((((((st.setReg 35 w).setReg 33 (curE + 1)).setReg 36 0).setMem 20 w 1).setMem
          19 w (st.regs 7 - 1)).setMem 23 qT w).setReg 32 (qT + 1))
        have hm19' : ∀ x, st'.mem 19 x = if x = w then st.regs 7 - 1 else st.mem 19 x := fun x ↦ by
          simp [st', RAMState.setMem_eq]
        have hm20' : ∀ x, st'.mem 20 x = if x = w then 1 else st.mem 20 x := fun x ↦ by
          simp [st', RAMState.setMem_eq]
        have hm22' : ∀ c, st'.mem 22 c = st.mem 22 c := fun c ↦ by simp [st', RAMState.setMem_eq]
        have hm23' : ∀ i, st'.mem 23 i = if i = qT then w else st.mem 23 i := fun i ↦ by
          simp [st', RAMState.setMem_eq]
        have hr7' : st'.regs 7 = st.regs 7 := by simp [st']
        have hr30' : st'.regs 30 = st.regs 30 := by simp [st']
        have hr31' : st'.regs 31 = qH := by simp [st', qH]
        have hr32' : st'.regs 32 = qT + 1 := by simp [st']
        have hr33' : st'.regs 33 = curE + 1 := by simp [st']
        have hr34' : st'.regs 34 = curEnd := by simp [st', curEnd]
        have hInv' : Pass2Inv G st0 st' :=
          { hregs := fun r hr h7 ↦ by
              simp [st', show r ≠ 32 by omega, show r ≠ 36 by omega, show r ≠ 33 by omega,
                show r ≠ 35 by omega, hinv.hregs r hr h7]
            hmems := fun b hb19 hb20 hb22 hb23 a ↦ by
              simp [st', RAMState.setMem_eq, hb19, hb20, hb23, hinv.hmems b hb19 hb20 hb22 hb23 a]
            hordIdx_le := by rw [hr30']; exact hordIdx_le
            hq_le := by rw [hr31', hr32']; omega
            hqTail_le := by rw [hr32']; omega
            hnumSCC_le := by rw [hr7', hr32']; omega
            hactive_pos := fun _ ↦ by rw [hr7']; exact hpos
            hord_seen := fun t ht ↦ by
              rw [hr30'] at ht; rw [hm20']; split_ifs <;> [rfl; exact hinv.hord_seen t ht]
            hseen_01 := fun v hv ↦ by
              rw [hm20']; split_ifs <;> [exact Or.inr rfl; exact hinv.hseen_01 v hv]
            hq_lt := fun i hi ↦ by
              rw [hr32'] at hi; rw [hm23']
              split_ifs <;> [exact hw_lt; exact hinv.hq_lt i (by omega)]
            hq_seen := fun i hi ↦ by
              rw [hr32'] at hi; rw [hm23', hm20']; split_ifs with h1' h2'
              · rfl
              · exact (h2' rfl).elim
              · rfl
              · exact hinv.hq_seen i (by omega)
            hq_inj := fun i j hi hj heq ↦ by
              rw [hr32'] at hi hj; rw [hm23', hm23'] at heq
              by_cases hiq : i = qT <;> by_cases hjq : j = qT
              · omega
              · simp only [hiq, hjq, ↓reduceIte] at heq
                have hs := hinv.hq_seen j (by omega); rw [← heq, hsw0] at hs; omega
              · simp only [hiq, hjq, ↓reduceIte] at heq
                have hs := hinv.hq_seen i (by omega); rw [heq, hsw0] at hs; omega
              · simp only [hiq, hjq, ↓reduceIte] at heq
                exact hinv.hq_inj i j (by omega) (by omega) heq
            hseen_in_q := fun v hv hsv ↦ by
              rw [hm20'] at hsv
              by_cases hvw : v = w
              · subst hvw; exact ⟨qT, by rw [hr32']; omega, by rw [hm23']; simp⟩
              · simp only [hvw, ↓reduceIte] at hsv
                obtain ⟨i, hi, hget⟩ := hinv.hseen_in_q v hv hsv
                exact ⟨i, by rw [hr32']; omega, by rw [hm23']; simp [show i ≠ qT by omega, hget]⟩
            hcomp_lt := fun v hv hsv ↦ by
              rw [hr7']; rw [hm20'] at hsv; rw [hm19']
              split_ifs with hvw
              · omega
              · simp only [hvw, ↓reduceIte] at hsv
                exact hinv.hcomp_lt v hv hsv
            hsccOff0 := fun h0 ↦ by rw [hm22']; exact hinv.hsccOff0 (by rw [← hr7']; exact h0)
            hsccOff_mono := fun c hc ↦ by
              rw [hr7'] at hc; rw [hm22', hm22']; exact hinv.hsccOff_mono c hc
            hsccOff_last_lt := fun c hc ↦ by
              rw [hr7'] at hc; rw [hm22', hr32']; have := hinv.hsccOff_last_lt c hc; omega
            hsccOff_head := fun _ ↦ by rw [hr7', hr31', hm22']; exact hinv.hsccOff_head hact
            hq_comp_eq := fun c hc i hi1 hi2 ↦ by
              rw [hr7'] at hc hi2; rw [hm22'] at hi1 hi2; rw [hr32'] at hi2
              rw [hm23', hm19']
              by_cases hiq : i = qT
              · subst hiq
                have hc_last : c = st.regs 7 - 1 := by
                  by_contra hne
                  have hlt_c : c + 1 < st.regs 7 := by omega
                  simp only [hlt_c, ↓reduceIte] at hi2
                  have := hinv.hsccOff_last_lt (c + 1) hlt_c; omega
                simp [hc_last]
              · simp only [hiq, ↓reduceIte]
                have hi_lt : i < qT := by
                  split_ifs at hi2 with h1'
                  · exact hi2.trans (hinv.hsccOff_last_lt (c + 1) h1')
                  · omega
                have hne_w : st.mem 23 i ≠ w := fun heq ↦ by
                  have hs := hinv.hq_seen i hi_lt; rw [heq, hsw0] at hs; omega
                simp only [hne_w, ↓reduceIte]
                exact hinv.hq_comp_eq c hc i hi1 (by split_ifs at hi2 ⊢ <;> omega)
            hcur_ge := fun _ ↦ by
              rw [hr31', hr33', hm23']; simp only [show qH ≠ qT by omega, ↓reduceIte]
              change G.off u ≤ curE + 1; omega
            hcur_le := fun _ ↦ by rw [hr33', hr34']; omega
            hcur_end := fun _ ↦ by
              rw [hr31', hr34', hm23']; simp only [show qH ≠ qT by omega, ↓reduceIte]
              exact hcur_end
            hclosed_head := fun i hi z hiz ↦ by
              rw [hr31'] at hi; rw [hm23'] at hiz ⊢
              simp only [show i ≠ qT by omega, ↓reduceIte] at hiz ⊢
              obtain ⟨hsz, hcz⟩ := hinv.hclosed_head i hi z hiz
              have hzw : z ≠ w := fun heq ↦ by rw [heq, hsw0] at hsz; omega
              have hiw : st.mem 23 i ≠ w := fun heq ↦ by
                have hs := hinv.hq_seen i (by omega); rw [heq, hsw0] at hs; omega
              rw [hm20', hm19', hm19']; simp [hzw, hiw, hsz, hcz]
            hclosed_cur := fun _ p hp1 hp2 ↦ by
              rw [hr31', hm23'] at hp1; simp only [show qH ≠ qT by omega, ↓reduceIte] at hp1
              rw [hr33'] at hp2; rw [hr7', hm20', hm19']
              by_cases hpe : p = curE
              · subst hpe; simp [w]
              · obtain ⟨hsp, hcp⟩ := hinv.hclosed_cur hact p hp1 (by omega)
                split_ifs <;> [exact ⟨rfl, le_rfl⟩; exact ⟨hsp, hcp⟩]
            hsame_scc := fun c hc v hv hsv hcv ↦ by
              rw [hr7'] at hc; rw [hm20'] at hsv; rw [hm19'] at hcv
              rw [hm22', hm23']
              have hne_root : st.mem 22 c ≠ qT := by
                have := hinv.hsccOff_last_lt c hc; omega
              simp only [hne_root, ↓reduceIte]
              by_cases hvw : v = w
              · subst hvw; simp only [↓reduceIte] at hcv; subst hcv; exact hsame_w
              · simp only [hvw, ↓reduceIte] at hsv hcv
                exact hinv.hsame_scc c hc v hv hsv hcv
            hroot_ord := fun c hc _ hcl ↦ by
              rw [hr7'] at hc hcl
              obtain ⟨t, ht, hrt, hprev⟩ := hinv.hroot_ord c hc hact hcl
              refine ⟨t, by rw [hr30']; exact ht, ?_, fun t' ht' ↦ ?_⟩
              · rw [hm22', hm23']
                have hne_r : st.mem 22 c ≠ qT := by have := hinv.hsccOff_last_lt c hc; omega
                simp [hne_r, hrt]
              · obtain ⟨hs1, hc1⟩ := hprev t' ht'
                have hne_w : st0.mem 18 (G.numVerts - 1 - t') ≠ w :=
                  fun heq ↦ by rw [heq, hsw0] at hs1; omega
                rw [hm20', hm19']; simp only [hne_w, ↓reduceIte]; exact ⟨hs1, hc1⟩
            hclosed_prev := fun x y hxy hsx hcx ↦ by
              rw [hr7', hr31', hr32'] at hcx
              rw [hm20'] at hsx; rw [hm19'] at hcx
              have hxw : x ≠ w := fun heq ↦ by
                subst heq; simp only [↓reduceIte] at hcx
                have := hcx (by omega); omega
              simp only [hxw, ↓reduceIte] at hsx hcx
              obtain ⟨hsy, hcy⟩ := hinv.hclosed_prev x y hxy hsx (fun _ ↦ hcx (by omega))
              have hyw : y ≠ w := fun heq ↦ by rw [heq, hsw0] at hsy; omega
              rw [hm20', hm19', hm19']; simp [hxw, hyw, hsy, hcy] }
        have hpot : pass2Pot G st' < pass2Pot G st := by
          dsimp only [pass2Pot, pass2EdgesScanned]
          have hsum_eq : ∑ i ∈ Finset.range qH,
                (G.off (st'.mem 23 i + 1) - G.off (st'.mem 23 i)) =
              ∑ i ∈ Finset.range qH,
                (G.off (st.mem 23 i + 1) - G.off (st.mem 23 i)) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi' : i < qH := Finset.mem_range.mp hi
            rw [hm23']; simp [show i ≠ qT by omega]
          have hscan_lt : pass2EdgesScanned G st < M := by
            dsimp only [pass2EdgesScanned]
            have hsub_sum : ∑ i ∈ Finset.range (qH + 1),
                (G.off (st.mem 23 i + 1) - G.off (st.mem 23 i)) ≤ M := by
              dsimp only [M]; rw [← G.sum_outDeg]
              have himg : (Finset.range (qH + 1)).image (fun i ↦ st.mem 23 i) ⊆
                  Finset.range V := by
                intro v hv; rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
                exact Finset.mem_range.mpr (hinv.hq_lt i (by rw [Finset.mem_range] at hi; omega))
              calc ∑ i ∈ Finset.range (qH + 1), (G.off (st.mem 23 i + 1) - G.off (st.mem 23 i))
                  = ∑ v ∈ (Finset.range (qH + 1)).image (fun i ↦ st.mem 23 i),
                      (G.off (v + 1) - G.off v) := by
                    rw [Finset.sum_image (fun i hi j hj hij ↦
                      hinv.hq_inj i j (by simp only [Finset.mem_coe, Finset.mem_range] at hi; omega)
                        (by simp only [Finset.mem_coe, Finset.mem_range] at hj; omega) hij)]
                _ ≤ ∑ v ∈ Finset.range V, (G.off (v + 1) - G.off v) :=
                    Finset.sum_le_sum_of_subset himg
            rw [Finset.sum_range_succ] at hsub_sum
            simp only [show st.mem 23 qH = u from rfl] at hsub_sum
            simp only [show st.regs 31 = qH from rfl, show st.regs 32 = qT from rfl,
              show st.regs 33 = curE from rfl, hact, ↓reduceIte,
              show st.mem 23 qH = u from rfl]
            omega
          rw [hr30', hr31', hr32', hr33', hsum_eq]
          simp only [show st.regs 31 = qH from rfl, show st.regs 32 = qT from rfl,
            show st.regs 33 = curE from rfl, show qH < qT + 1 by omega, hact, ↓reduceIte,
            hm23', show qH ≠ qT by omega, show st.mem 23 qH = u from rfl]
          dsimp only [pass2EdgesScanned] at hscan_lt
          simp only [show st.regs 31 = qH from rfl, show st.regs 32 = qT from rfl,
            show st.regs 33 = curE from rfl, hact, ↓reduceIte,
            show st.mem 23 qH = u from rfl] at hscan_lt
          omega
        refine ⟨hInv', hpot, by omega, ?_⟩
        repeat' first | apply max_le | omega
      · -- Branch 1a-ii: `w` already seen (`compSeen[w] = 1`), just advance `curE`
        have hsw1 : st.mem 20 w = 1 := hsw_01.resolve_left hsw0
        have hcw_le : st.mem 19 w ≤ st.regs 7 - 1 := by
          have := hinv.hcomp_lt w hw_lt hsw1; omega
        simp only [hsw0, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
        set st' := ((st.setReg 35 w).setReg 33 (curE + 1)).setReg 36 (st.mem 20 w)
        have hInv' : Pass2Inv G st0 st' := pass2Inv_of_sameMem hinv rfl (by simp [st'])
          (by simp [st'])
          (fun r hr h7 ↦ by
            simp [st', show r ≠ 36 by omega, show r ≠ 33 by omega, show r ≠ 35 by omega,
              hinv.hregs r hr h7])
          (by simpa [st'] using hordIdx_le) (by simpa [st'] using hq_le)
          (by simpa [st'] using hinv.hactive_pos) (by simpa [st'] using hinv.hord_seen)
          (by simpa [st'] using hinv.hsccOff_head)
          (fun _ ↦ by
            have h1 : st'.regs 31 = qH ∧ st'.regs 33 = curE + 1 ∧ st'.mem 23 qH = u := by
              simp [st', qH, u]
            rw [h1.1, h1.2.1, h1.2.2]; omega)
          (fun _ ↦ by simp [st']; omega) (fun _ ↦ by simpa [st'] using hcur_end)
          (by simpa [st'] using hinv.hclosed_head)
          (fun _ p hp1 hp2 ↦ by
            simp only [st', RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 36),
              RAMState.setReg_regs_self, RAMState.setReg_mem,
              RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 36),
              RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 33),
              RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 35),
              RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 36),
              RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 33),
              RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 35)] at hp1 hp2 ⊢
            by_cases hpe : p = curE
            · subst hpe; exact ⟨hsw1, hcw_le⟩
            · exact hinv.hclosed_cur hact p hp1 (by omega))
          (by simpa [st'] using hinv.hroot_ord) (by simpa [st'] using hinv.hclosed_prev)
        have hpot : pass2Pot G st' < pass2Pot G st := by
          dsimp only [pass2Pot, pass2EdgesScanned]
          have hscan_lt : pass2EdgesScanned G st < M := by
            dsimp only [pass2EdgesScanned]
            have hsub_sum : ∑ i ∈ Finset.range (qH + 1),
                (G.off (st.mem 23 i + 1) - G.off (st.mem 23 i)) ≤ M := by
              dsimp only [M]; rw [← G.sum_outDeg]
              have himg : (Finset.range (qH + 1)).image (fun i ↦ st.mem 23 i) ⊆
                  Finset.range V := by
                intro v hv; rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
                exact Finset.mem_range.mpr (hinv.hq_lt i (by rw [Finset.mem_range] at hi; omega))
              calc ∑ i ∈ Finset.range (qH + 1), (G.off (st.mem 23 i + 1) - G.off (st.mem 23 i))
                  = ∑ v ∈ (Finset.range (qH + 1)).image (fun i ↦ st.mem 23 i),
                      (G.off (v + 1) - G.off v) := by
                    rw [Finset.sum_image (fun i hi j hj hij ↦
                      hinv.hq_inj i j (by simp only [Finset.mem_coe, Finset.mem_range] at hi; omega)
                        (by simp only [Finset.mem_coe, Finset.mem_range] at hj; omega) hij)]
                _ ≤ ∑ v ∈ Finset.range V, (G.off (v + 1) - G.off v) :=
                    Finset.sum_le_sum_of_subset himg
            rw [Finset.sum_range_succ] at hsub_sum
            simp only [show st.mem 23 qH = u from rfl] at hsub_sum
            simp only [show st.regs 31 = qH from rfl, show st.regs 32 = qT from rfl,
              show st.regs 33 = curE from rfl, hact, ↓reduceIte,
              show st.mem 23 qH = u from rfl]
            omega
          simp only [st', RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 36),
            RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 33),
            RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 35),
            RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 36),
            RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 33),
            RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 35),
            RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 36),
            RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 33),
            RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 35),
            RAMState.setReg_regs_ne _ (by decide : (33 : ℕ) ≠ 36),
            RAMState.setReg_regs_self, RAMState.setReg_mem,
            show st.regs 31 = qH from rfl, show st.regs 32 = qT from rfl,
            show st.regs 33 = curE from rfl, hact, ↓reduceIte,
            show st.mem 23 qH = u from rfl]
          dsimp only [pass2EdgesScanned] at hscan_lt
          simp only [show st.regs 31 = qH from rfl, show st.regs 32 = qT from rfl,
            show st.regs 33 = curE from rfl, hact, ↓reduceIte,
            show st.mem 23 qH = u from rfl] at hscan_lt
          omega
        refine ⟨hInv', hpot, by omega, ?_⟩
        repeat' first | apply max_le | omega

private theorem kosarajuPass2Body_step_1b (G : CSRGraph) (inp : RAMInput) (st0 st : RAMState)
    (hGoff : ∀ i ≤ G.numVerts, st0.mem 1 i = G.off i)
    (hinv : Pass2Inv G st0 st)
    (hact : st.regs 31 < st.regs 32)
    (hlt_e : ¬ st.regs 33 < st.regs 34) :
    Pass2StepGoal G inp st0 st := by
      dsimp only [Pass2StepGoal]
      set V := G.numVerts; set M := G.numEdges; set B := max (max V M) 30
      obtain ⟨hB_V, hB_M, hB_30⟩ := pass2_B_bounds V M
      have hm1 : ∀ i ≤ V, st.mem 1 i = G.off i := fun i hi ↦ by
        rw [hinv.hmems 1 (by decide) (by decide) (by decide) (by decide) i]; exact hGoff i hi
      have hordIdx_le := hinv.hordIdx_le
      have hq_le := hinv.hq_le
      have hqTail_le := hinv.hqTail_le
      have hnumSCC_le := hinv.hnumSCC_le
      have hed_le := hinv.edgesScanned_le
      have hpos := hinv.hactive_pos hact
      have hcond1 : (RAMExpr.binOp .lt (.reg 31) (.reg 32)).eval inp st.regs ≠ 0 := by
        simp [hact]
      have hcond2 : (RAMExpr.binOp .lt (.reg 33) (.reg 34)).eval inp st.regs = 0 := by
        simp [hlt_e]
      set qH := st.regs 31
      set qT := st.regs 32
      set curE := st.regs 33
      set curEnd := st.regs 34
      set u := st.mem 23 qH
      have hu_lt : u < V := hinv.hq_lt qH (by omega)
      have hcur_ge : G.off u ≤ curE := hinv.hcur_ge hact
      have hcur_le : curE ≤ curEnd := hinv.hcur_le hact
      have hcur_end : curEnd = G.off (u + 1) := hinv.hcur_end hact
      have hcurEnd_le : curEnd ≤ M := hcur_end ▸ G.off_le_numEdges (u + 1) hu_lt
      have hcu : st.mem 19 u = st.regs 7 - 1 :=
        hinv.hq_comp_eq (st.regs 7 - 1) (by omega) qH (hinv.hsccOff_head hact)
          (by simp only [show ¬ (st.regs 7 - 1 + 1 < st.regs 7) by omega, ↓reduceIte]; exact hact)
      rw [kosarajuPass2Body_eq, exec_ite_pos hcond1, exec_ite_zero hcond2]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      have hcur_eq : curE = curEnd := by omega
      simp only [show st.regs 31 = qH from rfl, show st.regs 32 = qT from rfl,
        show st.regs 33 = curE from rfl, show st.regs 34 = curEnd from rfl,
        hact, hlt_e, ↓reduceIte,
        RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 31)]
      by_cases hmore : qH + 1 < qT
      · -- Branch 1b-i: next BFS vertex `u' = sccVerts[qH + 1]` exists in same SCC
        set u' := st.mem 23 (qH + 1)
        have hu'_lt : u' < V := hinv.hq_lt (qH + 1) hmore
        have hm1_u' : st.mem 1 u' = G.off u' := hm1 u' (by omega)
        have hm1_u'1 : st.mem 1 (u' + 1) = G.off (u' + 1) := hm1 (u' + 1) hu'_lt
        have hoff_u' : G.off u' ≤ M := G.off_le_numEdges u' (by omega)
        have hoff_u'1 : G.off (u' + 1) ≤ M := G.off_le_numEdges (u' + 1) hu'_lt
        simp only [hmore, ite_true, show ((1 : ℕ) ≠ 0) = True by decide,
          RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (35 : ℕ) ≠ 33),
          hm1_u', hm1_u'1]
        set st' := (((st.setReg 31 (qH + 1)).setReg 35 u').setReg 33 (G.off u')).setReg
          34 (G.off (u' + 1))
        have hInv' : Pass2Inv G st0 st' := pass2Inv_of_sameMem hinv rfl (by simp [st'])
          (by simp [st'])
          (fun r hr h7 ↦ by
            simp [st', show r ≠ 34 by omega, show r ≠ 33 by omega, show r ≠ 35 by omega,
              show r ≠ 31 by omega, hinv.hregs r hr h7])
          (by simpa [st'] using hordIdx_le) (by simp [st']; omega)
          (fun _ ↦ by simpa [st'] using hpos) (by simpa [st'] using hinv.hord_seen)
          (fun _ ↦ by have := hinv.hsccOff_head hact; simp [st']; omega)
          (fun _ ↦ by simp [st', u']) (fun _ ↦ by simp [st', G.hmono u' hu'_lt])
          (fun _ ↦ by simp [st', u'])
          (fun i hi z hiz ↦ by
            simp only [st', RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 34),
              RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 33),
              RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 35),
              RAMState.setReg_regs_self] at hi
            by_cases hiq : i < qH
            · exact hinv.hclosed_head i hiq z hiz
            · have hieq : i = qH := by omega
              subst hieq
              rcases hiz with ⟨_, p, hp1, hp2, rfl⟩
              change p < G.off (u + 1) at hp2
              obtain ⟨hs1, hc1⟩ := hinv.hclosed_cur hact p hp1 (by omega)
              exact ⟨hs1, by change st.mem 19 (G.dst p) ≤ st.mem 19 u; rw [hcu]; exact hc1⟩)
          (fun _ p hp1 hp2 ↦ by simp [st', u'] at hp1 hp2; omega)
          (fun c hc _ hcl ↦ by
            simpa [st'] using hinv.hroot_ord c (by simpa [st'] using hc) hact
              (by simpa [st'] using hcl))
          (fun x y hxy hsx hcx ↦
            hinv.hclosed_prev x y hxy hsx (fun _ ↦ by
              have := hcx (by simp [st', qH, qT, hmore])
              simpa [st'] using this))
        have hpot : pass2Pot G st' < pass2Pot G st := by
          dsimp only [pass2Pot, pass2EdgesScanned]
          have hr30' : st'.regs 30 = st.regs 30 := by simp [st']
          have hr31' : st'.regs 31 = qH + 1 := by simp [st']
          have hr32' : st'.regs 32 = qT := by simp [st', qT]
          have hr33' : st'.regs 33 = G.off u' := by simp [st']
          rw [hr30', hr31', hr32', hr33']
          simp only [hmore, show st.regs 31 = qH from rfl, show st.regs 32 = qT from rfl,
            show st.regs 33 = curE from rfl, hact, ↓reduceIte, st', RAMState.setReg_mem, u',
            Nat.sub_self, Nat.add_zero, Finset.sum_range_succ,
            show st.mem 23 qH = u from rfl, hcur_eq, hcur_end]
          omega
        refine ⟨hInv', hpot, by omega, ?_⟩
        repeat' first | apply max_le | omega
      · -- Branch 1b-ii: queue just emptied (`qH + 1 = qT`), SCC `ℓ - 1` is now closed!
        have hqH_eq : qH + 1 = qT := by omega
        simp only [hmore, ite_false, show ((0 : ℕ) ≠ 0) = False by decide]
        set st' := st.setReg 31 (qH + 1)
        have hclosed_all : ∀ i < qT, ∀ z, G.hasEdge (st.mem 23 i) z →
            st.mem 20 z = 1 ∧ st.mem 19 z ≤ st.mem 19 (st.mem 23 i) := by
          intro i hi z hiz
          by_cases hiq : i < qH
          · exact hinv.hclosed_head i hiq z hiz
          · have hieq : i = qH := by omega
            subst hieq
            rcases hiz with ⟨_, p, hp1, hp2, rfl⟩
            change p < G.off (u + 1) at hp2
            obtain ⟨hs1, hc1⟩ := hinv.hclosed_cur hact p hp1 (by omega)
            exact ⟨hs1, by change st.mem 19 (G.dst p) ≤ st.mem 19 u; rw [hcu]; exact hc1⟩
        have hInv' : Pass2Inv G st0 st' := pass2Inv_of_sameMem hinv rfl (by simp [st'])
          (by simp [st'])
          (fun r hr h7 ↦ by simp [st', show r ≠ 31 by omega, hinv.hregs r hr h7])
          (by simpa [st'] using hordIdx_le) (by simp [st']; omega)
          (fun hlt ↦ by simp [st'] at hlt; omega) (by simpa [st'] using hinv.hord_seen)
          (fun hlt ↦ by simp [st'] at hlt; omega) (fun hlt ↦ by simp [st'] at hlt; omega)
          (fun hlt ↦ by simp [st'] at hlt; omega) (fun hlt ↦ by simp [st'] at hlt; omega)
          (fun i hi z hiz ↦ by
            simp only [st', RAMState.setReg_regs_self, RAMState.setReg_mem] at hi ⊢
            exact hclosed_all i (by omega) z hiz)
          (fun hlt ↦ by simp [st'] at hlt; omega)
          (fun _ _ hlt _ ↦ by simp [st'] at hlt; omega)
          (fun x y hxy hsx _ ↦ by
            obtain ⟨i, hi, rfl⟩ := hinv.hseen_in_q x hxy.1 hsx
            exact hclosed_all i hi y hxy)
        have hpot : pass2Pot G st' < pass2Pot G st := by
          dsimp only [pass2Pot, pass2EdgesScanned]
          simp only [st', RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 31),
            RAMState.setReg_regs_ne _ (by decide : (32 : ℕ) ≠ 31),
            RAMState.setReg_regs_self, RAMState.setReg_mem,
            show st.regs 31 = qH from rfl, show st.regs 32 = qT from rfl,
            show st.regs 33 = curE from rfl, hmore, hact, ↓reduceIte,
            Finset.sum_range_succ, show st.mem 23 qH = u from rfl, hcur_eq, hcur_end]
          omega
        refine ⟨hInv', hpot, by omega, ?_⟩
        repeat' first | apply max_le | omega

private theorem kosarajuPass2Body_step_2a (G : CSRGraph) (inp : RAMInput) (st0 st : RAMState)
    (hV : st0.regs 4 = G.numVerts)
    (hGoff : ∀ i ≤ G.numVerts, st0.mem 1 i = G.off i)
    (hord_lt : ∀ i < G.numVerts, st0.mem 18 i < G.numVerts)
    (hinv : Pass2Inv G st0 st)
    (hact : ¬ st.regs 31 < st.regs 32)
    (hord_lt_V : st.regs 30 < G.numVerts)
    (hss0 : st.mem 20 (st0.mem 18 (G.numVerts - 1 - st.regs 30)) = 0) :
    Pass2StepGoal G inp st0 st := by
      dsimp only [Pass2StepGoal]
      set V := G.numVerts; set M := G.numEdges; set B := max (max V M) 30
      obtain ⟨hB_V, hB_M, hB_30⟩ := pass2_B_bounds V M
      have hst4 : st.regs 4 = V := (hinv.hregs 4 (by omega) (by decide)).trans hV
      have hm1 : ∀ i ≤ V, st.mem 1 i = G.off i := fun i hi ↦ by
        rw [hinv.hmems 1 (by decide) (by decide) (by decide) (by decide) i]; exact hGoff i hi
      have hm18 : ∀ i, st.mem 18 i = st0.mem 18 i := fun i ↦
        hinv.hmems 18 (by decide) (by decide) (by decide) (by decide) i
      have hordIdx_le := hinv.hordIdx_le
      have hq_le := hinv.hq_le
      have hqTail_le := hinv.hqTail_le
      have hnumSCC_le := hinv.hnumSCC_le
      have hcond_out : (RAMExpr.binOp .lt (.reg 31) (.reg 32)).eval inp st.regs = 0 := by
        simp [hact]
      have hq_eq : st.regs 31 = st.regs 32 := by omega
      set t := st.regs 30
      set qT := st.regs 32
      set ℓ := st.regs 7
      set idx := V - 1 - t
      have hidx_lt : idx < V := by omega
      set s := st0.mem 18 idx
      have hs_lt : s < V := hord_lt idx hidx_lt
      have hms_18 : st.mem 18 idx = s := hm18 idx
      have hqT_lt : qT < V := hinv.qTail_lt_of_unseen hs_lt hss0
      have hm1_s : st.mem 1 s = G.off s := hm1 s (by omega)
      have hm1_s1 : st.mem 1 (s + 1) = G.off (s + 1) := hm1 (s + 1) hs_lt
      have hoff_s : G.off s ≤ M := G.off_le_numEdges s (by omega)
      have hoff_s1 : G.off (s + 1) ≤ M := G.off_le_numEdges (s + 1) hs_lt
      set stMid := (((st.setReg 35 idx).setReg 30 (t + 1)).setReg 36 s).setReg 37 0
      set stMem := (((stMid.setMem 22 ℓ qT).setMem 20 s 1).setMem 19 s ℓ).setMem 23 qT s
      set st' := (((stMem.setReg 32 (qT + 1)).setReg 33 (G.off s)).setReg 34
        (G.off (s + 1))).setReg 7 (ℓ + 1)
      have hrun : ∃ sc mc, kosarajuPass2Body.exec inp st = (st', sc, mc) ∧ sc ≤ 28 ∧ mc ≤ B := by
        rw [kosarajuPass2Body_eq, exec_ite_zero hcond_out]
        have h1 : (RAMProg.assign 35 (.binOp .sub (.binOp .sub (.reg 4) (.lit 1)) (.reg 30))).exec
            inp st = (st.setReg 35 idx, 3, max idx (max (max (V - 1) (max V 1)) t)) := by
          simp [hst4, t, idx]
        have h2 : (RAMProg.assign 30 (.binOp .add (.reg 30) (.lit 1))).exec inp
            (st.setReg 35 idx) =
            ((st.setReg 35 idx).setReg 30 (t + 1), 2, max (t + 1) (max t 1)) := by
          simp [t]
        have h3 : (RAMProg.load 36 (.lit 18) (.reg 35)).exec inp
            ((st.setReg 35 idx).setReg 30 (t + 1)) =
            (((st.setReg 35 idx).setReg 30 (t + 1)).setReg 36 s, 1, max 18 (max idx s)) := by
          simp [hms_18]
        have h4 : (RAMProg.load 37 (.lit 20) (.reg 36)).exec inp
            (((st.setReg 35 idx).setReg 30 (t + 1)).setReg 36 s) =
            (stMid, 1, max 20 (max s 0)) := by
          simp [hss0, stMid]
        have hcond_in : (RAMExpr.binOp .eq (.reg 37) (.lit 0)).eval inp stMid.regs ≠ 0 := by
          simp [stMid]
        have hb1 : (RAMProg.store (.lit 22) (.reg 7) (.reg 32)).exec inp stMid =
            (stMid.setMem 22 ℓ qT, 1, max 22 (max ℓ qT)) := by
          simp [stMid, ℓ, qT]
        have hb2 : (RAMProg.store (.lit 20) (.reg 36) (.lit 1)).exec inp
            (stMid.setMem 22 ℓ qT) =
            ((stMid.setMem 22 ℓ qT).setMem 20 s 1, 1, max 20 (max s 1)) := by
          simp [stMid]
        have hb3 : (RAMProg.store (.lit 19) (.reg 36) (.reg 7)).exec inp
            ((stMid.setMem 22 ℓ qT).setMem 20 s 1) =
            (((stMid.setMem 22 ℓ qT).setMem 20 s 1).setMem 19 s ℓ, 1, max 19 (max s ℓ)) := by
          simp [stMid, ℓ]
        have hb4 : (RAMProg.store (.lit 23) (.reg 32) (.reg 36)).exec inp
            (((stMid.setMem 22 ℓ qT).setMem 20 s 1).setMem 19 s ℓ) =
            (stMem, 1, max 23 (max qT s)) := by
          simp [stMem, stMid, qT]
        have hb5 : (RAMProg.assign 32 (.binOp .add (.reg 32) (.lit 1))).exec inp stMem =
            (stMem.setReg 32 (qT + 1), 2, max (qT + 1) (max qT 1)) := by
          simp [stMem, stMid, qT]
        have hb6 : (RAMProg.load 33 (.lit 1) (.reg 36)).exec inp (stMem.setReg 32 (qT + 1)) =
            ((stMem.setReg 32 (qT + 1)).setReg 33 (G.off s), 1, max 1 (max s (G.off s))) := by
          simp [stMem, stMid, RAMState.setMem_eq, hm1_s]
        have hb7 : (RAMProg.load 34 (.lit 1) (.binOp .add (.reg 36) (.lit 1))).exec inp
            ((stMem.setReg 32 (qT + 1)).setReg 33 (G.off s)) =
            (((stMem.setReg 32 (qT + 1)).setReg 33 (G.off s)).setReg 34 (G.off (s + 1)),
              2, max 1 (max (max (s + 1) (max s 1)) (G.off (s + 1)))) := by
          simp [stMem, stMid, RAMState.setMem_eq, hm1_s1]
        have hb8 : (RAMProg.assign 7 (.binOp .add (.reg 7) (.lit 1))).exec inp
            (((stMem.setReg 32 (qT + 1)).setReg 33 (G.off s)).setReg 34 (G.off (s + 1))) =
            (st', 2, max (ℓ + 1) (max ℓ 1)) := by
          simp [st', stMem, stMid, ℓ]
        have hbody := exec_seq_eq hb1 (exec_seq_eq hb2 (exec_seq_eq hb3 (exec_seq_eq hb4
          (exec_seq_eq hb5 (exec_seq_eq hb6 (exec_seq_eq hb7 hb8))))))
        dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
        rw [exec_seq_eq h1 (exec_seq_eq h2 (exec_seq_eq h3 (exec_seq_eq h4
          (exec_ite_pos hcond_in))))]
        dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
        rw [hbody]
        dsimp [-ne_eq]
        refine ⟨_, _, rfl, by omega, ?_⟩
        simp only [show ¬ (st.regs 31 < st.regs 32) from hact, stMid, RAMState.setReg_regs_self,
          ↓reduceIte]
        repeat' first | apply max_le | omega
      obtain ⟨sc, mc, hrun_eq, hs_le, hm_le⟩ := hrun
      rw [hrun_eq]; dsimp only
      have hm19' : ∀ x, st'.mem 19 x = if x = s then ℓ else st.mem 19 x := fun x ↦ by
        simp [st', stMem, stMid, RAMState.setMem_eq]
      have hm20' : ∀ x, st'.mem 20 x = if x = s then 1 else st.mem 20 x := fun x ↦ by
        simp [st', stMem, stMid, RAMState.setMem_eq]
      have hm22' : ∀ c, st'.mem 22 c = if c = ℓ then qT else st.mem 22 c := fun c ↦ by
        simp [st', stMem, stMid, RAMState.setMem_eq]
      have hm23' : ∀ i, st'.mem 23 i = if i = qT then s else st.mem 23 i := fun i ↦ by
        simp [st', stMem, stMid, RAMState.setMem_eq]
      have hr7' : st'.regs 7 = ℓ + 1 := by simp [st', stMem, stMid]
      have hr30' : st'.regs 30 = t + 1 := by simp [st', stMem, stMid]
      have hr31' : st'.regs 31 = qT := by simp [st', stMem, stMid, hq_eq, qT]
      have hr32' : st'.regs 32 = qT + 1 := by simp [st', stMem, stMid]
      have hr33' : st'.regs 33 = G.off s := by simp [st', stMem, stMid]
      have hr34' : st'.regs 34 = G.off (s + 1) := by simp [st', stMem, stMid]
      have hInv' : Pass2Inv G st0 st' :=
        { hregs := fun r hr h7 ↦ by
            simp [st', stMem, stMid, h7, show r ≠ 34 by omega, show r ≠ 33 by omega,
              show r ≠ 32 by omega, show r ≠ 37 by omega, show r ≠ 36 by omega,
              show r ≠ 30 by omega, show r ≠ 35 by omega, hinv.hregs r hr h7]
          hmems := fun b hb19 hb20 hb22 hb23 a ↦ by
            simp [st', stMem, stMid, RAMState.setMem_eq, hb19, hb20, hb22, hb23,
              hinv.hmems b hb19 hb20 hb22 hb23 a]
          hordIdx_le := by rw [hr30']; omega
          hq_le := by rw [hr31', hr32']; omega
          hqTail_le := by rw [hr32']; omega
          hnumSCC_le := by rw [hr7', hr32']; omega
          hactive_pos := fun _ ↦ by rw [hr7']; omega
          hord_seen := fun t' ht' ↦ by
            rw [hr30'] at ht'; rw [hm20']
            by_cases hlt : t' < t
            · split_ifs <;> [rfl; exact hinv.hord_seen t' hlt]
            · have heq : t' = t := by omega
              subst heq; simp [s, idx, V]
          hseen_01 := fun v hv ↦ by
            rw [hm20']; split_ifs <;> [exact Or.inr rfl; exact hinv.hseen_01 v hv]
          hq_lt := fun i hi ↦ by
            rw [hr32'] at hi; rw [hm23']; split_ifs <;> [exact hs_lt; exact hinv.hq_lt i (by omega)]
          hq_seen := fun i hi ↦ by
            rw [hr32'] at hi; rw [hm23', hm20']; split_ifs with h1' h2'
            · rfl
            · exact (h2' rfl).elim
            · rfl
            · exact hinv.hq_seen i (by omega)
          hq_inj := fun i j hi hj heq ↦ by
            rw [hr32'] at hi hj; rw [hm23', hm23'] at heq
            by_cases hiq : i = qT <;> by_cases hjq : j = qT
            · omega
            · simp only [hiq, hjq, ↓reduceIte] at heq
              have hs1 := hinv.hq_seen j (by omega); rw [← heq, hss0] at hs1; omega
            · simp only [hiq, hjq, ↓reduceIte] at heq
              have hs1 := hinv.hq_seen i (by omega); rw [heq, hss0] at hs1; omega
            · simp only [hiq, hjq, ↓reduceIte] at heq
              exact hinv.hq_inj i j (by omega) (by omega) heq
          hseen_in_q := fun v hv hsv ↦ by
            rw [hm20'] at hsv
            by_cases hvs : v = s
            · subst hvs; exact ⟨qT, by rw [hr32']; omega, by rw [hm23']; simp⟩
            · simp only [hvs, ↓reduceIte] at hsv
              obtain ⟨i, hi, hget⟩ := hinv.hseen_in_q v hv hsv
              exact ⟨i, by rw [hr32']; omega, by rw [hm23']; simp [show i ≠ qT by omega, hget]⟩
          hcomp_lt := fun v hv hsv ↦ by
            rw [hr7']; rw [hm20'] at hsv; rw [hm19']
            split_ifs with hvs
            · omega
            · simp only [hvs, ↓reduceIte] at hsv
              have := hinv.hcomp_lt v hv hsv; omega
          hsccOff0 := fun _ ↦ by
            rw [hm22']
            by_cases h0 : ℓ = 0
            · have hq0 : qT = 0 := by
                by_contra hnz
                have hseen0 := hinv.hq_seen 0 (by omega)
                have := hinv.hcomp_lt _ (hinv.hq_lt 0 (by omega)) hseen0; omega
              simp [h0, hq0]
            · simp [Ne.symm h0, hinv.hsccOff0 (by omega)]
          hsccOff_mono := fun c hc ↦ by
            rw [hr7'] at hc; rw [hm22', hm22']
            by_cases hc1 : c + 1 = ℓ
            · simp only [show c ≠ ℓ by omega, hc1, ↓reduceIte]
              exact hinv.hsccOff_last_lt c (by omega)
            · simp only [show c ≠ ℓ by omega, hc1, ↓reduceIte]
              exact hinv.hsccOff_mono c (by omega)
          hsccOff_last_lt := fun c hc ↦ by
            rw [hr7'] at hc; rw [hm22', hr32']
            split_ifs with hcl
            · omega
            · have := hinv.hsccOff_last_lt c (by omega); omega
          hsccOff_head := fun _ ↦ by
            rw [hr7', hr31', hm22']; simp
          hq_comp_eq := fun c hc i hi1 hi2 ↦ by
            rw [hr7'] at hc hi2; rw [hr32'] at hi2; rw [hm22'] at hi1 hi2
            rw [hm23', hm19']
            by_cases hcl : c = ℓ
            · subst hcl
              simp only [↓reduceIte, show ¬ (ℓ + 1 < ℓ + 1) by omega] at hi1 hi2
              have hiq : i = qT := by omega
              simp [hiq]
            · simp only [hcl, ↓reduceIte] at hi1
              have hc_lt : c < ℓ := by omega
              by_cases hc1 : c + 1 = ℓ
              · simp only [hc1, show ℓ < ℓ + 1 by omega, ↓reduceIte] at hi2
                have hne_s : st.mem 23 i ≠ s := fun heq ↦ by
                  have hs1 := hinv.hq_seen i hi2; rw [heq, hss0] at hs1; omega
                simp only [show i ≠ qT by omega, hne_s, ↓reduceIte]
                exact hinv.hq_comp_eq c hc_lt i hi1
                  (by simp only [show ¬ (c + 1 < st.regs 7) by omega, ↓reduceIte]; exact hi2)
              · simp only [show c + 1 < ℓ + 1 by omega, hc1, ↓reduceIte] at hi2
                have hi_lt : i < qT := hi2.trans (hinv.hsccOff_last_lt (c + 1) (by omega))
                have hne_s : st.mem 23 i ≠ s := fun heq ↦ by
                  have hs1 := hinv.hq_seen i hi_lt; rw [heq, hss0] at hs1; omega
                simp only [show i ≠ qT by omega, hne_s, ↓reduceIte]
                exact hinv.hq_comp_eq c hc_lt i hi1
                  (by simp only [show c + 1 < st.regs 7 by omega, ↓reduceIte]; exact hi2)
          hcur_ge := fun _ ↦ by rw [hr31', hr33', hm23']; simp
          hcur_le := fun _ ↦ by rw [hr33', hr34']; exact G.hmono s hs_lt
          hcur_end := fun _ ↦ by rw [hr31', hr34', hm23']; simp
          hclosed_head := fun i hi z hiz ↦ by
            rw [hr31'] at hi; rw [hm23'] at hiz ⊢
            simp only [show i ≠ qT by omega, ↓reduceIte] at hiz ⊢
            obtain ⟨hsz, hcz⟩ := hinv.hclosed_head i (by omega) z hiz
            have hzs : z ≠ s := fun heq ↦ by rw [heq, hss0] at hsz; omega
            have his : st.mem 23 i ≠ s := fun heq ↦ by
              have hs1 := hinv.hq_seen i hi; rw [heq, hss0] at hs1; omega
            rw [hm20', hm19', hm19']; simp [hzs, his, hsz, hcz]
          hclosed_cur := fun _ p hp1 hp2 ↦ by
            rw [hr31', hm23'] at hp1; rw [hr33'] at hp2; simp at hp1; omega
          hsame_scc := fun c hc v hv hsv hcv ↦ by
            rw [hr7'] at hc; rw [hm20'] at hsv; rw [hm19'] at hcv
            rw [hm22', hm23']
            by_cases hcl : c = ℓ
            · subst hcl
              have hvs : v = s := by
                by_contra hne
                simp only [hne, ↓reduceIte] at hsv hcv
                have := hinv.hcomp_lt v hv hsv; omega
              subst hvs; simp only [↓reduceIte]
              exact ⟨G.reaches_refl_of_lt hs_lt, G.reaches_refl_of_lt hs_lt⟩
            · have hne_r : st.mem 22 c ≠ qT := by
                have := hinv.hsccOff_last_lt c (by omega); omega
              have hvs : v ≠ s := fun heq ↦ by subst heq; simp at hcv; exact hcl hcv.symm
              simp only [hcl, hne_r, ↓reduceIte]
              simp only [hvs, ↓reduceIte] at hsv hcv
              exact hinv.hsame_scc c (by omega) v hv hsv hcv
          hroot_ord := fun c hc _ hcl ↦ by
            rw [hr7'] at hc hcl
            have hcl' : c = ℓ := by omega
            subst hcl'
            refine ⟨t, by rw [hr30']; omega,
              by rw [hm22', hm23']; simp [s, idx, V], fun t' ht' ↦ ?_⟩
            have hseen' := hinv.hord_seen t' ht'
            have hne_s : st0.mem 18 (G.numVerts - 1 - t') ≠ s := fun heq ↦ by
              rw [heq, hss0] at hseen'; omega
            rw [hm20', hm19']
            simp only [hne_s, ↓reduceIte]
            exact ⟨hseen', hinv.hcomp_lt _ (hord_lt _ (by omega)) hseen'⟩
          hclosed_prev := fun x y hxy hsx hcx ↦ by
            rw [hr7', hr31', hr32'] at hcx
            rw [hm20'] at hsx; rw [hm19'] at hcx
            have hxs : x ≠ s := fun heq ↦ by
              subst heq; simp only [↓reduceIte] at hcx
              have := hcx (by omega); omega
            simp only [hxs, ↓reduceIte] at hsx hcx
            obtain ⟨hsy, hcy⟩ := hinv.hclosed_prev x y hxy hsx (fun h ↦ (hact h).elim)
            have hys : y ≠ s := fun heq ↦ by rw [heq, hss0] at hsy; omega
            rw [hm20', hm19', hm19']; simp [hxs, hys, hsy, hcy] }
      have hpot : pass2Pot G st' < pass2Pot G st := by
        dsimp only [pass2Pot, pass2EdgesScanned]
        have hsum_eq : ∑ i ∈ Finset.range qT,
              (G.off (st'.mem 23 i + 1) - G.off (st'.mem 23 i)) =
            ∑ i ∈ Finset.range qT,
              (G.off (st.mem 23 i + 1) - G.off (st.mem 23 i)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i < qT := Finset.mem_range.mp hi
          rw [hm23']; simp [show i ≠ qT by omega]
        rw [hr30', hr31', hr32', hr33', hsum_eq]
        simp only [show st.regs 30 = t from rfl, show st.regs 31 = qT from hq_eq,
          show st.regs 32 = qT from rfl, show qT < qT + 1 by omega, show ¬ (qT < qT) by omega,
          ↓reduceIte, hm23', Nat.sub_self, Nat.add_zero]
        omega
      exact ⟨hInv', hpot, hs_le, hm_le⟩

private theorem kosarajuPass2Body_step_2b (G : CSRGraph) (inp : RAMInput) (st0 st : RAMState)
    (hV : st0.regs 4 = G.numVerts)
    (hord_lt : ∀ i < G.numVerts, st0.mem 18 i < G.numVerts)
    (hinv : Pass2Inv G st0 st)
    (hact : ¬ st.regs 31 < st.regs 32)
    (hord_lt_V : st.regs 30 < G.numVerts)
    (hss0 : ¬ st.mem 20 (st0.mem 18 (G.numVerts - 1 - st.regs 30)) = 0) :
    Pass2StepGoal G inp st0 st := by
    dsimp only [Pass2StepGoal]
    set V := G.numVerts; set M := G.numEdges; set B := max (max V M) 30
    obtain ⟨hB_V, _, hB_30⟩ := pass2_B_bounds V M
    have hst4 : st.regs 4 = V := (hinv.hregs 4 (by omega) (by decide)).trans hV
    have hm18 : ∀ i, st.mem 18 i = st0.mem 18 i := fun i ↦
      hinv.hmems 18 (by decide) (by decide) (by decide) (by decide) i
    have hordIdx_le := hinv.hordIdx_le
    have hq_le := hinv.hq_le
    have hqTail_le := hinv.hqTail_le
    have hnumSCC_le := hinv.hnumSCC_le
    have hcond_out : (RAMExpr.binOp .lt (.reg 31) (.reg 32)).eval inp st.regs = 0 := by
      simp [hact]
    set t := st.regs 30
    set idx := V - 1 - t
    have hidx_lt : idx < V := by omega
    set s := st0.mem 18 idx
    have hs_lt : s < V := hord_lt idx hidx_lt
    have hms_18 : st.mem 18 idx = s := hm18 idx
    have hss_01 := hinv.hseen_01 s hs_lt
    have hss1 : st.mem 20 s = 1 := hss_01.resolve_left hss0
    set st' := (((st.setReg 35 idx).setReg 30 (t + 1)).setReg 36 s).setReg 37 1
    have hrun : ∃ sc mc, kosarajuPass2Body.exec inp st = (st', sc, mc) ∧ sc ≤ 28 ∧ mc ≤ B := by
      rw [kosarajuPass2Body_eq, exec_ite_zero hcond_out]
      have h1 : (RAMProg.assign 35 (.binOp .sub (.binOp .sub (.reg 4) (.lit 1)) (.reg 30))).exec
          inp st = (st.setReg 35 idx, 3, max idx (max (max (V - 1) (max V 1)) t)) := by
        simp [hst4, t, idx]
      have h2 : (RAMProg.assign 30 (.binOp .add (.reg 30) (.lit 1))).exec inp (st.setReg 35 idx) =
          ((st.setReg 35 idx).setReg 30 (t + 1), 2, max (t + 1) (max t 1)) := by
        simp [t]
      have h3 : (RAMProg.load 36 (.lit 18) (.reg 35)).exec inp
          ((st.setReg 35 idx).setReg 30 (t + 1)) =
          (((st.setReg 35 idx).setReg 30 (t + 1)).setReg 36 s, 1, max 18 (max idx s)) := by
        simp [hms_18]
      have h4 : (RAMProg.load 37 (.lit 20) (.reg 36)).exec inp
          (((st.setReg 35 idx).setReg 30 (t + 1)).setReg 36 s) =
          (st', 1, max 20 s) := by
        simp [hss1, st']
      have hcond_in : (RAMExpr.binOp .eq (.reg 37) (.lit 0)).eval inp st'.regs = 0 := by
        simp [st']
      dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
      rw [exec_seq_eq h1 (exec_seq_eq h2 (exec_seq_eq h3 (exec_seq_eq h4
        (exec_ite_zero hcond_in))))]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      refine ⟨_, _, rfl, by omega, ?_⟩
      simp only [show ¬ (st.regs 31 < st.regs 32) from hact, st', RAMState.setReg_regs_self,
        show ((1 : ℕ) = 0) = False by decide, ↓reduceIte]
      repeat' first | apply max_le | omega
    obtain ⟨sc, mc, hrun_eq, hsc_le, hmc_le⟩ := hrun
    rw [hrun_eq]; dsimp only
    have hInv' : Pass2Inv G st0 st' := pass2Inv_of_sameMem hinv rfl (by simp [st'])
      (by simp [st'])
      (fun r hr h7 ↦ by
        simp [st', show r ≠ 37 by omega, show r ≠ 36 by omega, show r ≠ 30 by omega,
          show r ≠ 35 by omega, hinv.hregs r hr h7])
      (by simp [st']; omega) (by simpa [st'] using hq_le)
      (by simpa [st'] using hinv.hactive_pos)
      (fun t' ht' ↦ by
        simp only [st', RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 37),
          RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 36),
          RAMState.setReg_regs_self, RAMState.setReg_mem] at ht' ⊢
        by_cases hlt : t' < t
        · exact hinv.hord_seen t' hlt
        · have heq : t' = t := by omega
          subst heq; exact hss1)
      (by simpa [st'] using hinv.hsccOff_head) (by simpa [st'] using hinv.hcur_ge)
      (by simpa [st'] using hinv.hcur_le) (by simpa [st'] using hinv.hcur_end)
      (by simpa [st'] using hinv.hclosed_head) (by simpa [st'] using hinv.hclosed_cur)
      (fun _ _ hlt _ ↦ (hact (by simpa [st'] using hlt)).elim)
      (by simpa [st'] using hinv.hclosed_prev)
    have hpot : pass2Pot G st' < pass2Pot G st := by
      dsimp only [pass2Pot, pass2EdgesScanned]
      have hr30' : st'.regs 30 = t + 1 := by simp [st']
      have hr31' : st'.regs 31 = st.regs 31 := by simp [st']
      have hr32' : st'.regs 32 = st.regs 32 := by simp [st']
      have hr33' : st'.regs 33 = st.regs 33 := by simp [st']
      rw [hr30', hr31', hr32', hr33']
      simp only [st', RAMState.setReg_mem, t]
      omega
    exact ⟨hInv', hpot, hsc_le, hmc_le⟩

private theorem kosarajuPass2Body_step_2 (G : CSRGraph) (inp : RAMInput) (st0 st : RAMState)
    (hV : st0.regs 4 = G.numVerts)
    (hGoff : ∀ i ≤ G.numVerts, st0.mem 1 i = G.off i)
    (hord_lt : ∀ i < G.numVerts, st0.mem 18 i < G.numVerts)
    (hinv : Pass2Inv G st0 st)
    (hact : ¬ st.regs 31 < st.regs 32)
    (hcond : (RAMExpr.binOp .add (.binOp .lt (.reg 31) (.reg 32))
      (.binOp .lt (.reg 30) (.reg 4))).eval inp st.regs ≠ 0) :
    let (st', s, m) := kosarajuPass2Body.exec inp st
    Pass2Inv G st0 st' ∧ pass2Pot G st' < pass2Pot G st ∧ s ≤ 28 ∧
      m ≤ max (max G.numVerts G.numEdges) 30 := by
  have hst4 : st.regs 4 = G.numVerts := (hinv.hregs 4 (by omega) (by decide)).trans hV
  have hord_lt_V : st.regs 30 < G.numVerts := by
    simp only [RAMExpr.eval_reg, RAMExpr.eval_binOp,
      RAMBinOp.eval_def, hact, ite_false, Nat.zero_add, hst4] at hcond
    by_contra hge; simp [hge] at hcond
  by_cases hss0 : st.mem 20 (st0.mem 18 (G.numVerts - 1 - st.regs 30)) = 0
  · exact kosarajuPass2Body_step_2a G inp st0 st hV hGoff hord_lt hinv hact hord_lt_V hss0
  · exact kosarajuPass2Body_step_2b G inp st0 st hV hord_lt hinv hact hord_lt_V hss0

-- Verifies one step of `kosarajuPass2Body`: preserves `Pass2Inv`, drops `pass2Pot`, bounds steps.
private theorem kosarajuPass2Body_step (G GR : CSRGraph) (inp : RAMInput) (st0 st : RAMState)
    (hV_eq : GR.numVerts = G.numVerts)
    (hrev : ∀ u v, GR.hasEdge u v ↔ G.hasEdge v u)
    (hV : st0.regs 4 = G.numVerts)
    (hGoff : ∀ i ≤ G.numVerts, st0.mem 1 i = G.off i)
    (hGdst : ∀ p < G.numEdges, st0.mem 2 p = G.dst p)
    (hord_lt : ∀ i < G.numVerts, st0.mem 18 i < G.numVerts)
    (hkos : ∀ a b, GR.hasEdge b a → ¬ GR.reaches a b →
      ∃ idx < G.numVerts, GR.SameSCC b (st0.mem 18 idx) ∧
        ∀ idx_x < G.numVerts, GR.reaches a (st0.mem 18 idx_x) → idx_x < idx)
    (hinv : Pass2Inv G st0 st)
    (hcond : (RAMExpr.binOp .add (.binOp .lt (.reg 31) (.reg 32))
      (.binOp .lt (.reg 30) (.reg 4))).eval inp st.regs ≠ 0) :
    let (st', s, m) := kosarajuPass2Body.exec inp st
    Pass2Inv G st0 st' ∧ pass2Pot G st' < pass2Pot G st ∧ s ≤ 28 ∧
      m ≤ max (max G.numVerts G.numEdges) 30 := by
  by_cases hact : st.regs 31 < st.regs 32
  · by_cases hlt_e : st.regs 33 < st.regs 34
    · exact kosarajuPass2Body_step_1a G GR inp st0 st hV_eq hrev hGoff hGdst hkos hinv hact hlt_e
    · exact kosarajuPass2Body_step_1b G inp st0 st hGoff hinv hact hlt_e
  · exact kosarajuPass2Body_step_2 G inp st0 st hV hGoff hord_lt hinv hact hcond

private theorem kosarajuPass2Prog_exec_eq (inp : RAMInput) (st stW : RAMState)
    (V M k sW mW : ℕ) (hV : st.regs 4 = V) (hM : st.regs 5 = M) (hk : 2 * V + M + 2 = k)
    (hrW : RAMProg.execWhile
      (.binOp .add (.binOp .lt (.reg 31) (.reg 32)) (.binOp .lt (.reg 30) (.reg 4)))
      inp (kosarajuPass2Body.exec inp) k
      ((((((st.setReg 7 0).setReg 30 0).setReg 31 0).setReg 32 0).setReg 33 0).setReg 34 0) =
      (stW, sW, mW)) :
    ∃ mF, kosarajuPass2Prog.exec inp st =
      (stW.setMem 22 (stW.regs 7) (stW.regs 4), sW + 11, mF) ∧
      (mW ≤ max (max V M) 30 → stW.regs 7 ≤ V → stW.regs 4 = V →
        mF ≤ max (2 * V + M + 2) 30) := by
  dsimp [-ne_eq, kosarajuPass2Prog_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
    RAMProg.exec_whileFuel]
  simp only [RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 34),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 33),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 32),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 31),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 30),
    RAMState.setReg_regs_ne _ (by decide : (4 : ℕ) ≠ 7),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 34),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 33),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 32),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 31),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 30),
    RAMState.setReg_regs_ne _ (by decide : (5 : ℕ) ≠ 7), hV, hM, hk, hrW]
  refine ⟨_, Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl), fun hmW h7 h4 ↦ ?_⟩
  rw [h4]; repeat' first | apply max_le | omega

private theorem kosarajuPass2_initInv (G : CSRGraph) (st : RAMState)
    (hSeen0 : ∀ u < G.numVerts, st.mem 20 u = 0) :
    Pass2Inv G st
      ((((((st.setReg 7 0).setReg 30 0).setReg 31 0).setReg 32 0).setReg 33 0).setReg 34 0) :=
  { hregs := fun r hr h7 ↦ by
      simp [h7, show r ≠ 34 by omega, show r ≠ 33 by omega, show r ≠ 32 by omega,
        show r ≠ 31 by omega, show r ≠ 30 by omega]
    hmems := fun _ _ _ _ _ _ ↦ rfl
    hordIdx_le := by simp, hq_le := by simp, hqTail_le := by simp, hnumSCC_le := by simp
    hactive_pos := fun h ↦ by simp at h, hord_seen := fun _ ht ↦ by simp at ht
    hseen_01 := fun v hv ↦ Or.inl (by simp [hSeen0 v hv])
    hq_lt := fun _ hi ↦ by simp at hi, hq_seen := fun _ hi ↦ by simp at hi
    hq_inj := fun _ _ hi _ _ ↦ by simp at hi
    hseen_in_q := fun v hv hs ↦ by simp [hSeen0 v hv] at hs
    hcomp_lt := fun v hv hs ↦ by simp [hSeen0 v hv] at hs
    hsccOff0 := fun h ↦ by simp at h, hsccOff_mono := fun _ hc ↦ by simp at hc
    hsccOff_last_lt := fun _ hc ↦ by simp at hc, hsccOff_head := fun h ↦ by simp at h
    hq_comp_eq := fun _ hc ↦ by simp at hc, hcur_ge := fun h ↦ by simp at h
    hcur_le := fun h ↦ by simp at h, hcur_end := fun h ↦ by simp at h
    hclosed_head := fun _ hi ↦ by simp at hi, hclosed_cur := fun h ↦ by simp at h
    hsame_scc := fun _ hc ↦ by simp at hc, hroot_ord := fun _ hc ↦ by simp at hc
    hclosed_prev := fun u _ hu hs _ ↦ by simp [hSeen0 u hu.1] at hs }

private theorem pass2_condMax {inp : RAMInput} {s : RAMState} {V M : ℕ}
    (h4 : s.regs 4 = V) (h30 : s.regs 30 ≤ V) (h31 : s.regs 31 ≤ V) (h32 : s.regs 32 ≤ V) :
    (RAMExpr.binOp .add (.binOp .lt (.reg 31) (.reg 32))
      (.binOp .lt (.reg 30) (.reg 4))).maxVal inp s.regs ≤ max (max V M) 30 := by
  dsimp [-ne_eq]
  by_cases h1 : s.regs 31 < s.regs 32 <;> by_cases h2 : s.regs 30 < s.regs 4 <;>
    simp only [h1, h2, ↓reduceIte] <;> omega

private theorem pass2_steps_le {sW V M : ℕ} (h : sW ≤ (2 * V + M + 1) * (1 + 3 + 28)) :
    sW + 11 ≤ 70 * V + 35 * M + 45 := by omega

/-- Full specification of Kosaraju Pass 2 (`kosarajuPass2Prog`) on `G`. -/
theorem kosarajuPass2Prog_spec (G GR : CSRGraph) (inp : RAMInput) (st : RAMState)
    (hV_eq : GR.numVerts = G.numVerts)
    (hrev : ∀ u v, GR.hasEdge u v ↔ G.hasEdge v u)
    (hV : st.regs 4 = G.numVerts) (hM : st.regs 5 = G.numEdges)
    (hGoff : ∀ i ≤ G.numVerts, st.mem 1 i = G.off i)
    (hGdst : ∀ p < G.numEdges, st.mem 2 p = G.dst p)
    (hord_lt : ∀ i < G.numVerts, st.mem 18 i < G.numVerts)
    (hord_surj : ∀ u < G.numVerts, ∃ i < G.numVerts, st.mem 18 i = u)
    (hkos : ∀ a b, GR.hasEdge b a → ¬ GR.reaches a b →
      ∃ idx < G.numVerts, GR.SameSCC b (st.mem 18 idx) ∧
        ∀ idx_x < G.numVerts, GR.reaches a (st.mem 18 idx_x) → idx_x < idx)
    (hSeen0 : ∀ u < G.numVerts, st.mem 20 u = 0) :
    let (st', s, m) := kosarajuPass2Prog.exec inp st
    let ℓ := st'.regs 7
    (∀ r < 30, r ≠ 7 → st'.regs r = st.regs r) ∧
    (∀ b, b ≠ 19 → b ≠ 20 → b ≠ 22 → b ≠ 23 → ∀ a, st'.mem b a = st.mem b a) ∧
    ℓ ≤ G.numVerts ∧
    (∀ u < G.numVerts, st'.mem 19 u < ℓ) ∧
    (∀ u v, G.hasEdge u v → st'.mem 19 v ≤ st'.mem 19 u) ∧
    (∀ u < G.numVerts, ∀ v < G.numVerts, st'.mem 19 u = st'.mem 19 v ↔ G.SameSCC u v) ∧
    st'.mem 22 0 = 0 ∧ st'.mem 22 ℓ = G.numVerts ∧
    (∀ c < ℓ, st'.mem 22 c < st'.mem 22 (c + 1)) ∧
    (∀ i < G.numVerts, st'.mem 23 i < G.numVerts) ∧
    (∀ i j, i < G.numVerts → j < G.numVerts → st'.mem 23 i = st'.mem 23 j → i = j) ∧
    (∀ v < G.numVerts, ∃ i < G.numVerts, st'.mem 23 i = v) ∧
    (∀ c < ℓ, ∀ i, st'.mem 22 c ≤ i → i < st'.mem 22 (c + 1) → st'.mem 19 (st'.mem 23 i) = c) ∧
    s ≤ 70 * G.numVerts + 35 * G.numEdges + 45 ∧
    m ≤ max (2 * G.numVerts + G.numEdges + 2) 30 := by
  set V := G.numVerts
  set M := G.numEdges
  set st0 := (((((st.setReg 7 0).setReg 30 0).setReg 31 0).setReg 32 0).setReg 33 0).setReg 34 0
  have hInv0 : Pass2Inv G st st0 := kosarajuPass2_initInv G st hSeen0
  have hpot0 : pass2Pot G st0 = 2 * V + M := by
    simp [pass2Pot, pass2EdgesScanned, st0]; omega
  set cond : RAMExpr := .binOp .add (.binOp .lt (.reg 31) (.reg 32)) (.binOp .lt (.reg 30) (.reg 4))
  have hcondMax : ∀ s, Pass2Inv G st s → cond.maxVal inp s.regs ≤ max (max V M) 30 :=
    fun s hs ↦ pass2_condMax ((hs.hregs 4 (by decide) (by decide)).trans hV)
      hs.hordIdx_le (hs.hq_le.trans hs.hqTail_le) hs.hqTail_le
  obtain ⟨k, hk⟩ : ∃ k, 2 * V + M + 2 = k := ⟨_, rfl⟩
  have hW := RAMProg.execWhile_inv cond inp (kosarajuPass2Body.exec inp)
    (Pass2Inv G st) (pass2Pot G) 28 (max (max V M) 30) hcondMax
    (fun s hs hc ↦ kosarajuPass2Body_step G GR inp st s hV_eq hrev hV hGoff hGdst
      hord_lt hkos hs hc)
    k st0 hInv0 (by rw [hpot0, ← hk]; exact Nat.le_succ _)
  obtain ⟨stW, sW, mW, hrW⟩ : ∃ stW sW mW,
      RAMProg.execWhile cond inp (kosarajuPass2Body.exec inp) k st0 =
      (stW, sW, mW) := ⟨_, _, _, rfl⟩
  obtain ⟨mF, hExecF, hmF⟩ := kosarajuPass2Prog_exec_eq inp st stW V M k sW mW hV hM hk hrW
  rw [hExecF]; dsimp only
  rw [hrW] at hW; dsimp only at hW
  obtain ⟨hInvW, hcond0, hsW, hmW⟩ := hW
  have h4W : stW.regs 4 = V := (hInvW.hregs 4 (by decide) (by decide)).trans hV
  have hnot_act : ¬ (stW.regs 31 < stW.regs 32) := by
    intro hlt
    dsimp [-ne_eq, cond] at hcond0
    simp only [hlt, ite_true] at hcond0; omega
  have hordW : stW.regs 30 = V := by
    dsimp [-ne_eq, cond] at hcond0
    simp only [h4W, hnot_act, ite_false, Nat.zero_add] at hcond0
    have hle := hInvW.hordIdx_le
    by_contra hne
    have hlt : stW.regs 30 < V := by omega
    simp [hlt] at hcond0
  have hall_seen : ∀ u < V, stW.mem 20 u = 1 := by
    intro u hu
    obtain ⟨idx, hidx, hget⟩ := hord_surj u hu
    have hseen := hInvW.hord_seen (V - 1 - idx) (by omega)
    rw [show V - 1 - (V - 1 - idx) = idx by omega, hget] at hseen
    exact hseen
  have hqTW : stW.regs 32 = V := by
    have hsurj : (Finset.range (stW.regs 32)).image (fun i ↦ stW.mem 23 i) = Finset.range V := by
      ext u; simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hInvW.hq_lt i hi
      · intro hu; exact hInvW.hseen_in_q u hu (hall_seen u hu)
    have hcard := congrArg Finset.card hsurj
    rw [Finset.card_image_of_injOn (fun i hi j hj hij ↦
      hInvW.hq_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij),
      Finset.card_range, Finset.card_range] at hcard
    exact hcard
  set ℓ := stW.regs 7
  have hℓ_le : ℓ ≤ V := hInvW.hnumSCC_le.trans hInvW.hqTail_le
  set stF := stW.setMem 22 ℓ V
  have hstF_eq : stW.setMem 22 (stW.regs 7) (stW.regs 4) = stF := by rw [h4W]
  rw [hstF_eq]
  have hcomp_reaches : ∀ u v, G.reaches u v → stW.mem 19 v ≤ stW.mem 19 u := by
    intro u v h
    have hrt := h.2.2; clear h
    induction hrt with
    | refl => exact le_rfl
    | @tail p q _ hpq ih =>
      exact (hInvW.hclosed_prev p q hpq (hall_seen p hpq.1) (fun h ↦ (hnot_act h).elim)).2.trans ih
  have hcond_ops : cond.ops = 3 := rfl
  rw [hpot0, hcond_ops] at hsW
  refine ⟨fun r hr h7 ↦ by simp [stF, hInvW.hregs r hr h7],
    fun b hb19 hb20 hb22 hb23 a ↦ by
      simp [stF, RAMState.setMem_eq, hb22, hInvW.hmems b hb19 hb20 hb22 hb23 a],
    by simpa [stF] using hℓ_le,
    fun u hu ↦ by
      simp only [stF, RAMState.setMem_eq, show ((19 : ℕ) = 22) = False by decide, false_and,
        ↓reduceIte]
      exact hInvW.hcomp_lt u hu (hall_seen u hu),
    fun u v huv ↦ by
      simp only [stF, RAMState.setMem_eq, show ((19 : ℕ) = 22) =
        False by decide,
        false_and, ↓reduceIte]
      exact (hInvW.hclosed_prev u v huv (hall_seen u huv.1) (fun h ↦ (hnot_act h).elim)).2,
    fun u hu v hv ↦ ?_,
    ?_, by simp [stF, RAMState.setMem_eq, ℓ], fun c hc ↦ ?_,
    fun i hi ↦ by
      simp only [stF, RAMState.setMem_eq, show ((23 : ℕ) = 22) = False by decide, false_and,
        ↓reduceIte]
      exact hInvW.hq_lt i (hqTW.symm ▸ hi),
    fun i j hi hj heq ↦ by
      simp only [stF, RAMState.setMem_eq, show ((23 : ℕ) = 22) = False by decide, false_and,
        ↓reduceIte] at heq
      exact hInvW.hq_inj i j (hqTW.symm ▸ hi) (hqTW.symm ▸ hj) heq,
    fun v hv ↦ by
      obtain ⟨i, hi, hget⟩ := hInvW.hseen_in_q v hv (hall_seen v hv)
      exact ⟨i, hqTW ▸ hi, by simp [stF, RAMState.setMem_eq, hget]⟩,
    fun c hc i hi1 hi2 ↦ ?_,
    pass2_steps_le hsW, hmF hmW hℓ_le h4W⟩
  · -- `comp[u] = comp[v] ↔ SameSCC G u v`
    simp only [stF, RAMState.setMem_eq, show ((19 : ℕ) = 22) = False by decide, false_and,
      ↓reduceIte]
    constructor
    · intro heq
      have hcu := hInvW.hcomp_lt u hu (hall_seen u hu)
      have h1 := hInvW.hsame_scc (stW.mem 19 u) hcu u hu (hall_seen u hu) rfl
      have h2 := hInvW.hsame_scc (stW.mem 19 u) hcu v hv (hall_seen v hv) heq.symm
      exact ⟨CSRGraph.reaches_trans h1.2 h2.1, CSRGraph.reaches_trans h2.2 h1.1⟩
    · rintro ⟨huv, hvu⟩
      exact le_antisymm (hcomp_reaches v u hvu) (hcomp_reaches u v huv)
  · -- `sccOff[0] = 0`
    simp only [stF, RAMState.setMem_eq, true_and]
    by_cases h0 : ℓ = 0
    · have hV0 : V = 0 := by
        by_contra hpos
        have := hInvW.hcomp_lt 0 (by omega) (hall_seen 0 (by omega)); omega
      simp [h0, hV0]
    · simp [Ne.symm h0, hInvW.hsccOff0 (by omega)]
  · -- `sccOff[c] < sccOff[c + 1]`
    simp only [stF, RAMState.setMem_eq, true_and] at hc ⊢
    by_cases hc1 : c + 1 = ℓ
    · simp only [show c ≠ ℓ by omega, hc1, ↓reduceIte]
      have := hInvW.hsccOff_last_lt c hc; omega
    · simp only [show c ≠ ℓ by omega, hc1, ↓reduceIte]
      exact hInvW.hsccOff_mono c (by omega)
  · -- `∀ i ∈ [sccOff[c], sccOff[c+1]), comp[sccVerts[i]] = c`
    simp only [stF, RAMState.setMem_eq, show ((19 : ℕ) = 22) = False by decide,
      show ((23 : ℕ) = 22) = False by decide, false_and, true_and, ↓reduceIte] at hc hi1 hi2 ⊢
    simp only [show c ≠ ℓ by omega, ↓reduceIte] at hi1
    by_cases hc1 : c + 1 = ℓ
    · simp only [hc1, ↓reduceIte] at hi2
      exact hInvW.hq_comp_eq c hc i hi1
        (by simp only [show ¬ (c + 1 < stW.regs 7) by omega, ↓reduceIte]; omega)
    · simp only [hc1, ↓reduceIte] at hi2
      exact hInvW.hq_comp_eq c hc i hi1
        (by simp only [show c + 1 < stW.regs 7 by omega, ↓reduceIte]; exact hi2)

/-! ### 5. Combined Kosaraju 2-Pass SCC Specification -/

/-- Full specification of `kosarajuSCCProg` on CSR graph `G` (banks `1, 2`) and its reversal `GR`
(banks `11, 12`): computes the strongly connected components in reverse topological order with
flat SCC buckets (`sccOff` in bank `22`, `sccVerts` in bank `23`) in `O(V + M)` steps. -/
theorem kosarajuSCCProg_spec (G GR : CSRGraph) (inp : RAMInput) (st : RAMState)
    (hV_eq : GR.numVerts = G.numVerts) (hM_eq : GR.numEdges = G.numEdges)
    (hrev : ∀ u v, GR.hasEdge u v ↔ G.hasEdge v u)
    (hV : st.regs 4 = G.numVerts) (hM : st.regs 5 = G.numEdges)
    (hGoff : ∀ i ≤ G.numVerts, st.mem 1 i = G.off i)
    (hGdst : ∀ p < G.numEdges, st.mem 2 p = G.dst p)
    (hGRoff : ∀ i ≤ G.numVerts, st.mem 11 i = GR.off i)
    (hGRdst : ∀ p < G.numEdges, st.mem 12 p = GR.dst p)
    (hCol0 : ∀ u < G.numVerts, st.mem 15 u = 0)
    (hSeen0 : ∀ u < G.numVerts, st.mem 20 u = 0) :
    let (st', s, m) := kosarajuSCCProg.exec inp st
    let ℓ := st'.regs 7
    (∀ r < 30, r ≠ 7 → st'.regs r = st.regs r) ∧
    (∀ b, b ≠ 15 → b ≠ 16 → b ≠ 17 → b ≠ 18 → b ≠ 19 → b ≠ 20 → b ≠ 22 → b ≠ 23 →
      ∀ a, st'.mem b a = st.mem b a) ∧
    ℓ ≤ G.numVerts ∧
    (∀ u < G.numVerts, st'.mem 19 u < ℓ) ∧
    (∀ u v, G.hasEdge u v → st'.mem 19 v ≤ st'.mem 19 u) ∧
    (∀ u < G.numVerts, ∀ v < G.numVerts, st'.mem 19 u = st'.mem 19 v ↔ G.SameSCC u v) ∧
    st'.mem 22 0 = 0 ∧ st'.mem 22 ℓ = G.numVerts ∧
    (∀ c < ℓ, st'.mem 22 c < st'.mem 22 (c + 1)) ∧
    (∀ i < G.numVerts, st'.mem 23 i < G.numVerts) ∧
    (∀ i j, i < G.numVerts → j < G.numVerts → st'.mem 23 i = st'.mem 23 j → i = j) ∧
    (∀ v < G.numVerts, ∃ i < G.numVerts, st'.mem 23 i = v) ∧
    (∀ c < ℓ, ∀ i, st'.mem 22 c ≤ i → i < st'.mem 22 (c + 1) → st'.mem 19 (st'.mem 23 i) = c) ∧
    s ≤ 160 * G.numVerts + 65 * G.numEdges + 85 ∧
    m ≤ max (3 * G.numVerts + G.numEdges + 2) 30 := by
  dsimp [-ne_eq, kosarajuSCCProg_eq, RAMProg.exec_ite, RAMProg.exec_forRange,
    RAMProg.exec_whileFuel]
  have h1 := kosarajuPass1Prog_spec GR inp st (by omega) (by omega)
    (fun i hi ↦ hGRoff i (by omega)) (fun p hp ↦ hGRdst p (by omega))
    (fun u hu ↦ hCol0 u (by omega))
  rcases hr1 : kosarajuPass1Prog.exec inp st with ⟨st1, s1, m1⟩
  rw [hr1] at h1; dsimp only at h1 ⊢
  obtain ⟨h1r, h1m, h1olt, _, h1osurj, h1kos, hs1, hm1⟩ := h1
  have h2 := kosarajuPass2Prog_spec G GR inp st1 hV_eq hrev
    ((h1r 4 (by omega)).trans hV) ((h1r 5 (by omega)).trans hM)
    (fun i hi ↦ by rw [h1m 1 (by decide) (by decide) (by decide) (by decide) i]; exact hGoff i hi)
    (fun p hp ↦ by rw [h1m 2 (by decide) (by decide) (by decide) (by decide) p]; exact hGdst p hp)
    (fun i hi ↦ by simpa [hV_eq] using h1olt i (by omega))
    (fun u hu ↦ by simpa [hV_eq] using h1osurj u (by omega))
    (fun a b hba hno ↦ by simpa [hV_eq] using h1kos a b hba hno)
    (fun u hu ↦ by rw [h1m 20 (by decide) (by decide) (by decide) (by decide) u]; exact hSeen0 u hu)
  rcases hr2 : kosarajuPass2Prog.exec inp st1 with ⟨st2, s2, m2⟩
  rw [hr2] at h2; dsimp only at h2 ⊢
  obtain ⟨h2r, h2m, hℓ, hclt, htopo, hscc, hoff0, hoffL, hoffM, hqlt, hqinj, hqsurj, hqcomp,
    hs2, hm2⟩ := h2
  refine ⟨fun r hr h7 ↦ (h2r r hr h7).trans (h1r r hr),
    fun b h15 h16 h17 h18 h19 h20 h22 h23 a ↦
      (h2m b h19 h20 h22 h23 a).trans (h1m b h15 h16 h17 h18 a),
    hℓ, hclt, htopo, hscc, hoff0, hoffL, hoffM, hqlt, hqinj, hqsurj, hqcomp,
    by rw [hV_eq, hM_eq] at hs1; omega,
    by rw [hV_eq, hM_eq] at hm1; repeat' first | apply max_le | omega⟩

end

end Papers.arxiv_2101_01945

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

public import Papers.arxiv_2101_01945.SuperlinearPreprocDPSorted

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 7.1 Support: Unsorted Pull-Based SCC Dynamic Programming (Corollary 7.3)

Implements and verifies `sccDPUnsortedProg`, which computes a duplicate-free prefix list `Z[c]`
of size `min K |sccTargets c|` for every SCC `c < ℓ` in `O((V + M) * K)` steps (eliminating the
`log K` heap factor needed for sorted enumeration in `SuperlinearPreprocDPSorted`).
-/

namespace Papers.arxiv_2101_01945

public section

/-- Append candidate `r31` directly to bank `27[r39 + r30]` if `r30 < K` and
`stamp[r31] ≠ c + 1`. -/
@[expose] def sccDPUnsortedInsertVal : RAMProg :=
  .ite (.binOp .lt (.reg 30) (.reg 6))
    (RAMProg.seqList
      [ .load 56 (.lit 24) (.reg 31)
      , .ite (.binOp .eq (.reg 56) (.binOp .add (.reg 42) (.lit 1)))
          .skip
          (RAMProg.seqList
            [ .store (.lit 24) (.reg 31) (.binOp .add (.reg 42) (.lit 1))
            , .store (.lit 27) (.binOp .add (.reg 39) (.reg 30)) (.reg 31)
            , .assign 30 (.binOp .add (.reg 30) (.lit 1)) ]) ])
    .skip

/-- Inner Z-list scan loop body for unsorted DP. -/
@[expose] def sccDPUnsortedZBody : RAMProg :=
  RAMProg.seqList
    [ .load 31 (.lit 27) (.binOp .add (.reg 52) (.reg 54))
    , sccDPUnsortedInsertVal ]

/-- Inner outgoing-edge scan loop body for unsorted DP. -/
@[expose] def sccDPUnsortedEdgeBody : RAMProg :=
  RAMProg.seqList
    [ .load 50 (.lit 2) (.binOp .add (.reg 47) (.reg 49))
    , .load 51 (.lit 19) (.reg 50)
    , .ite (.binOp .lt (.reg 51) (.reg 42))
        (RAMProg.seqList
          [ .load 52 (.lit 26) (.reg 51)
          , .load 53 (.lit 26) (.binOp .add (.reg 51) (.lit 1))
          , .forRange 54 (.binOp .sub (.reg 53) (.reg 52)) sccDPUnsortedZBody ])
        .skip ]

/-- Per-vertex body inside SCC `c` for unsorted DP. -/
@[expose] def sccDPUnsortedVertBody : RAMProg :=
  RAMProg.seqList
    [ .load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45))
    , .assign 55 (.binOp .mod (.reg 46) (.reg 3))
    , .ite (.binOp .eq (.reg 55) (.lit 1))
        (RAMProg.seqList
          [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
          , sccDPUnsortedInsertVal ])
        .skip
    , .load 47 (.lit 1) (.reg 46)
    , .load 48 (.lit 1) (.binOp .add (.reg 46) (.lit 1))
    , .forRange 49 (.binOp .sub (.reg 48) (.reg 47)) sccDPUnsortedEdgeBody ]

/-- Per-component body `c = 0 .. ℓ - 1` for unsorted DP. -/
@[expose] def sccDPUnsortedCompBody : RAMProg :=
  RAMProg.seqList
    [ .assign 30 (.lit 0)
    , .load 43 (.lit 22) (.reg 42)
    , .load 44 (.lit 22) (.binOp .add (.reg 42) (.lit 1))
    , .forRange 45 (.binOp .sub (.reg 44) (.reg 43)) sccDPUnsortedVertBody
    , .store (.lit 26) (.binOp .add (.reg 42) (.lit 1)) (.binOp .add (.reg 39) (.reg 30))
    , .assign 39 (.binOp .add (.reg 39) (.reg 30)) ]

/-- Complete unsorted pull-based SCC DP program for **Corollary 7.3**. -/
@[expose] def sccDPUnsortedProg : RAMProg :=
  RAMProg.seqList
    [ .assign 39 (.lit 0)
    , .store (.lit 26) (.lit 0) (.lit 0)
    , .forRange 42 (.reg 7) sccDPUnsortedCompBody ]

/-! ### 5. Verification of `sccDPUnsortedProg` (Corollary 7.3) -/

private theorem sccDPUnsortedInsertVal_spec (inp : RAMInput) (st : RAMState)
    (K len zBase c x N : ℕ) (S : Finset ℕ)
    (hK : 1 ≤ K) (hr6 : st.regs 6 = K) (hr30 : st.regs 30 = len) (hr31 : st.regs 31 = x)
    (hr39 : st.regs 39 = zBase) (hr42 : st.regs 42 = c) (hxN : x < N) (hlen : len ≤ K)
    (hStamp : ∀ y < N, st.mem 24 y = c + 1 ↔ y ∈ S)
    (hStampLe : ∀ y < N, st.mem 24 y ≤ c + 1)
    (hNd : (zSlice st zBase len).Nodup)
    (hMem : ∀ y, y ∈ zSlice st zBase len ↔ y ∈ S) :
    let (st', s, m) := sccDPUnsortedInsertVal.exec inp st
    let S' := if len < K then insert x S else S
    let len' := if len < K ∧ x ∉ S then len + 1 else len
    st'.regs 30 = len' ∧ len' ≤ K ∧
    (∀ r, r ≠ 30 → r ≠ 56 → st'.regs r = st.regs r) ∧
    (∀ b a, b ≠ 24 → (b ≠ 27 ∨ a < zBase + len) → st'.mem b a = st.mem b a) ∧
    (∀ y < N, st'.mem 24 y = c + 1 ↔ y ∈ S') ∧
    (∀ y < N, st'.mem 24 y ≤ c + 1) ∧
    (zSlice st' zBase len').Nodup ∧
    (∀ y, y ∈ zSlice st' zBase len' ↔ y ∈ S') ∧
    s ≤ 15 ∧
    m ≤ max (zBase + K) (max (c + 1) (max N (max K 27))) := by
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  dsimp [-ne_eq, sccDPUnsortedInsertVal, RAMProg.exec_ite, -RAMProg.exec_seq,
    -RAMProg.seqList_cons_cons, -RAMProg.seqList_singleton]
  simp only [hr30, hr6]
  by_cases hlt : len < K
  · simp only [hlt, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
    dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
    rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [hr31, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 56), hr42]
    have hstLe := hStampLe x hxN
    by_cases hmem : x ∈ S
    · have hstx : st.mem 24 x = c + 1 := (hStamp x hxN).mpr hmem
      have hS' : insert x S = S := Finset.insert_eq_of_mem hmem
      simp only [hstx, hmem, not_true_eq_false, and_false, ↓reduceIte,
        show ((1 : ℕ) ≠ 0) = True by decide]
      refine ⟨by simp [hr30], hlen,
        fun r _ h56 ↦ by simp [h56],
        fun _ _ _ _ ↦ rfl,
        fun y hy ↦ by rw [hS']; exact hStamp y hy,
        hStampLe, hNd, fun y ↦ by rw [hS']; exact hMem y, by omega,
        by repeat' first | apply max_le | omega⟩
    · have hstx : st.mem 24 x ≠ c + 1 := fun h ↦ hmem ((hStamp x hxN).mp h)
      simp only [hstx, hmem, not_false_eq_true, and_self, ↓reduceIte,
        show ((0 : ℕ) ≠ 0) = False by decide]
      simp only [RAMState.setReg_regs_self, RAMState.setReg_mem,
        RAMState.setReg_regs_ne _ (by decide : (30 : ℕ) ≠ 56),
        RAMState.setReg_regs_ne _ (by decide : (31 : ℕ) ≠ 56),
        RAMState.setReg_regs_ne _ (by decide : (39 : ℕ) ≠ 56), hr30, hr31, hr39]
      set st' :=
        ((((st.setReg 56 (st.mem 24 x)).setMem 24 x (c + 1)).setMem 27 (zBase + len) x).setReg
          30 (len + 1))
      have hslice' : zSlice st' zBase (len + 1) = zSlice st zBase len ++ [x] := by
        simp only [zSlice_eq, List.range_succ, List.map_append, List.map_singleton]
        congr 1
        · exact List.map_congr_left fun t ht ↦ by
            rw [List.mem_range] at ht
            simp [st', RAMState.setMem_eq, show t ≠ len by omega]
        · simp [st', RAMState.setMem_eq]
      refine ⟨by simp, by omega,
        fun r h30 h56 ↦ by simp [st', h30, h56],
        fun b a hb24 hba ↦ by
          simp only [RAMState.setReg_mem, RAMState.setMem_eq]
          rcases hba with hb27 | halt
          · simp [hb27, hb24]
          · simp [show a ≠ zBase + len by omega, hb24],
        fun y hy ↦ by
          simp only [RAMState.setReg_mem, RAMState.setMem_eq, show (24 : ℕ) ≠ 27 by decide,
            false_and, true_and, ↓reduceIte, Finset.mem_insert]
          by_cases hyx : y = x
          · subst hyx; simp
          · simp [hyx, hStamp y hy],
        fun y hy ↦ by
          simp only [RAMState.setReg_mem, RAMState.setMem_eq, show (24 : ℕ) ≠ 27 by decide,
            false_and, true_and, ↓reduceIte]
          split_ifs
          · exact le_rfl
          · exact hStampLe y hy,
        by
          rw [hslice', List.nodup_append]
          exact ⟨hNd, List.nodup_singleton _, fun a ha b hb ↦ by
            simp only [List.mem_singleton] at hb; subst hb
            rintro rfl; exact hmem ((hMem a).mp ha)⟩,
        fun y ↦ by
          rw [hslice', List.mem_append, List.mem_singleton, Finset.mem_insert, hMem y]
          tauto,
        by omega, by repeat' first | apply max_le | omega⟩
  · simp only [hlt, false_and, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
    refine ⟨hr30, hlen, by simp, by simp, hStamp, hStampLe, hNd, hMem,
      by omega, by repeat' first | apply max_le | omega⟩

private abbrev dpUMW (G : CSRGraph) (N Q K : ℕ) : ℕ :=
  max (G.numVerts * K + 1)
    (max (G.numEdges + 1) (max (2 * K + 2) (max (N + Q + 1) (max (G.numVerts + 1) 60))))

private lemma dpUMW_vk {G : CSRGraph} {N Q K x : ℕ} (h : x ≤ G.numVerts * K + 1) :
    x ≤ dpUMW G N Q K :=
  h.trans (le_max_left _ _)

private lemma dpUMW_m {G : CSRGraph} {N Q K x : ℕ} (h : x ≤ G.numEdges + 1) :
    x ≤ dpUMW G N Q K :=
  h.trans ((le_max_left _ _).trans (le_max_right _ _))

private lemma dpUMW_k {G : CSRGraph} {N Q K x : ℕ} (h : x ≤ 2 * K + 2) :
    x ≤ dpUMW G N Q K :=
  h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

private lemma dpUMW_nq {G : CSRGraph} {N Q K x : ℕ} (h : x ≤ N + Q + 1) :
    x ≤ dpUMW G N Q K :=
  h.trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

private lemma dpUMW_v {G : CSRGraph} {N Q K x : ℕ} (h : x ≤ G.numVerts + 1) :
    x ≤ dpUMW G N Q K :=
  h.trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))

private lemma dpUMW_c {G : CSRGraph} {N Q K x : ℕ} (h : x ≤ 60) :
    x ≤ dpUMW G N Q K :=
  h.trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))

private lemma dpUMW_of_ins {G : CSRGraph} {N Q K zBase c mI : ℕ}
    (hmI : mI ≤ max (zBase + K) (max (c + 1) (max N (max K 27))))
    (hzK : zBase + K ≤ G.numVerts * K) (hc : c ≤ G.numVerts) :
    mI ≤ dpUMW G N Q K :=
  hmI.trans (by
    repeat' apply max_le
    · exact dpUMW_vk (by omega)
    · exact dpUMW_v (by omega)
    · exact dpUMW_nq (by omega)
    · exact dpUMW_k (by omega)
    · exact dpUMW_c (by decide))

private def DPUnsortedOuterInv (G : CSRGraph) (N Q K : ℕ) (st : RAMState)
    (c : ℕ) (z : RAMState) : Prop :=
  (∀ r < 30, z.regs r = st.regs r) ∧
  (∀ b, b ≠ 24 → b ≠ 26 → b ≠ 27 → ∀ a, z.mem b a = st.mem b a) ∧
  z.mem 26 0 = 0 ∧
  z.regs 39 = z.mem 26 c ∧
  z.mem 26 c ≤ c * K ∧
  (∀ y < N, z.mem 24 y ≤ c) ∧
  (∀ c' < c, z.mem 26 c' ≤ z.mem 26 (c' + 1) ∧ z.mem 26 (c' + 1) - z.mem 26 c' ≤ K) ∧
  (∀ c' < c,
    let zs := zSlice z (z.mem 26 c') (z.mem 26 (c' + 1) - z.mem 26 c')
    zs.Nodup ∧
    (∀ x ∈ zs, x ∈ sccTargets G N Q (st.mem 19) c') ∧
    zs.length = min K (sccTargets G N Q (st.mem 19) c').card)

private lemma dpUnsortedOuterInv_zOff_le {G : CSRGraph} {N Q K : ℕ} {st : RAMState} {c : ℕ}
    {z : RAMState} (hO : DPUnsortedOuterInv G N Q K st c z) :
    ∀ a ≤ c, z.mem 26 a ≤ z.mem 26 c := by
  intro a ha
  have : ∀ d, a + d ≤ c → z.mem 26 a ≤ z.mem 26 (a + d) := by
    intro d; induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (hO.2.2.2.2.2.2.1 (a + d) (by omega)).1
  simpa [Nat.add_sub_of_le ha] using this (c - a) (by omega)

private def DPUnsortedCompInv (G : CSRGraph) (N Q K : ℕ) (st z : RAMState) (c : ℕ)
    (S : Finset ℕ) (u : RAMState) : Prop :=
  S ⊆ sccTargets G N Q (st.mem 19) c ∧
  S.card ≤ K ∧
  (∀ r < 30, u.regs r = st.regs r) ∧
  u.regs 30 = S.card ∧
  u.regs 39 = z.mem 26 c ∧ u.regs 42 = c ∧
  u.regs 43 = st.mem 22 c ∧ u.regs 44 = st.mem 22 (c + 1) ∧
  (∀ b a, b ≠ 24 → (b ≠ 27 ∨ a < z.mem 26 c) → u.mem b a = z.mem b a) ∧
  (∀ y < N, u.mem 24 y = c + 1 ↔ y ∈ S) ∧
  (∀ y < N, u.mem 24 y ≤ c + 1) ∧
  (zSlice u (z.mem 26 c) S.card).Nodup ∧
  (∀ y, y ∈ zSlice u (z.mem 26 c) S.card ↔ y ∈ S)

private theorem dpUnsortedZLoop_spec (G : CSRGraph) (N Q K ℓ : ℕ) (inp : RAMInput)
    (st z : RAMState) (hSCC : ValidSCCState G N Q K ℓ st)
    (c : ℕ) (hc : c < ℓ) (hO : DPUnsortedOuterInv G N Q K st c z)
    (c2 : ℕ) (hc2 : c2 < c) (u0 : RAMState) (S0 : Finset ℕ)
    (hCI0 : DPUnsortedCompInv G N Q K st z c S0 u0)
    (hsubC2 : sccTargets G N Q (st.mem 19) c2 ⊆ sccTargets G N Q (st.mem 19) c)
    (hr52 : u0.regs 52 = z.mem 26 c2)
    (t : ℕ) (ht : t ≤ z.mem 26 (c2 + 1) - z.mem 26 c2) :
    let (u', sZ, mZ) := RAMProg.execFor 54 (sccDPUnsortedZBody.exec inp) t 0 u0
    ∃ S', DPUnsortedCompInv G N Q K st z c S' u' ∧ S0 ⊆ S' ∧
      (∀ r, r = 45 ∨ r = 46 ∨ r = 47 ∨ r = 48 ∨ r = 49 ∨ r = 50 ∨ r = 51 ∨ r = 52 ∨ r = 53 →
        u'.regs r = u0.regs r) ∧
      (S'.card < K → ∀ j < t, z.mem 27 (z.mem 26 c2 + j) ∈ S') ∧
      sZ ≤ 22 * t ∧ mZ ≤ dpUMW G N Q K := by
  have hK := hSCC.hK
  have hℓ := hSCC.hℓ
  set zBase := z.mem 26 c
  set zStart := z.mem 26 c2
  set lenZ := z.mem 26 (c2 + 1) - z.mem 26 c2
  have hOzLe : zBase ≤ c * K := hO.2.2.2.2.1
  have hzBase_K : zBase + K ≤ G.numVerts * K := by
    calc zBase + K ≤ c * K + K := by omega
      _ = (c + 1) * K := by ring
      _ ≤ G.numVerts * K := Nat.mul_le_mul_right K (by omega)
  have hzEnd_le : z.mem 26 (c2 + 1) ≤ zBase :=
    dpUnsortedOuterInv_zOff_le hO (c2 + 1) (by omega)
  have hzStart_le : zStart ≤ z.mem 26 (c2 + 1) := (hO.2.2.2.2.2.2.1 c2 hc2).1
  have hseq : ∀ a b s, (RAMProg.seq a b).exec inp s =
      let r1 := a.exec inp s; let r2 := b.exec inp r1.1
      (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := fun _ _ _ ↦ rfl
  induction t with
  | zero =>
    exact ⟨S0, hCI0, Finset.Subset.refl _, fun _ _ ↦ rfl, fun _ _ h ↦ by omega,
      Nat.zero_le _, Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨S1, hCI1, hS01, hreg1, hcov1, hs1, hm1⟩ := ih (by omega)
    have hadd := RAMProg.execFor_add 54 (sccDPUnsortedZBody.exec inp) t 1 0 u0
    rcases hrT : RAMProg.execFor 54 (sccDPUnsortedZBody.exec inp) t 0 u0 with ⟨u1, s1, m1⟩
    rw [hrT] at hCI1 hreg1 hs1 hm1 hadd
    dsimp only at hCI1 hreg1 hs1 hm1 hadd
    rw [Nat.zero_add] at hadd; rw [hadd]; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    obtain ⟨hS1sub, hS1c, h1r, h1r30, h1r39, h1r42, h1r43, h1r44, h1m, h1st, h1stLe, h1Nd,
      h1Mem⟩ := hCI1
    set x := z.mem 27 (zStart + t)
    have hx_in_c2 : x ∈ sccTargets G N Q (st.mem 19) c2 := by
      have hx_zs : x ∈ zSlice z zStart lenZ := by
        simp only [zSlice_eq, List.mem_map, List.mem_range]; exact ⟨t, by omega, rfl⟩
      exact (hO.2.2.2.2.2.2.2 c2 hc2).2.1 x hx_zs
    have hx_in_c : x ∈ sccTargets G N Q (st.mem 19) c := hsubC2 hx_in_c2
    have hxN : x < N := (mem_sccTargets_iff.mp hx_in_c).1
    set u1a := (u1.setReg 54 t).setReg 31 x
    have hIns := sccDPUnsortedInsertVal_spec inp u1a K S1.card zBase c x N S1 hK
      (by simp [u1a, h1r 6 (by omega), hSCC.hr6])
      (by simp [u1a, h1r30]) (by simp [u1a]) (by simp [u1a, h1r39, zBase]) (by simp [u1a, h1r42])
      hxN hS1c (fun y hy ↦ by simpa [u1a] using h1st y hy)
      (fun y hy ↦ by simpa [u1a] using h1stLe y hy) h1Nd h1Mem
    rcases hrI : sccDPUnsortedInsertVal.exec inp u1a with ⟨u2, sI, mI⟩
    rw [hrI] at hIns; dsimp only at hIns
    obtain ⟨h2r30, h2len, h2r, h2m, h2st, h2stLe, h2Nd, h2Mem, hsI, hmI⟩ := hIns
    set S2 := if S1.card < K then insert x S1 else S1
    have hS2_card : S2.card = if S1.card < K ∧ x ∉ S1 then S1.card + 1 else S1.card := by
      dsimp only [S2]; split_ifs with h1 h2 h3
      · exact Finset.card_insert_of_notMem h2.2
      · have hx1 : x ∈ S1 := by tauto
        rw [Finset.insert_eq_of_mem hx1]
      · exact absurd h3.1 h1
      · rfl
    have hzb : sccDPUnsortedZBody.exec inp (u1.setReg 54 t) =
        (u2, 2 + sI, max (max (max 27 (max (zStart + t) (max zStart t))) x) mI) := by
      dsimp only [sccDPUnsortedZBody, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
      rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (52 : ℕ) ≠ 54),
        hreg1 52 (by omega), hr52, h1m 27 (zStart + t) (by decide) (Or.inr (by omega))]
      rw [show (u1.setReg 54 t).setReg 31 x = u1a from rfl, hrI]
    rw [hzb]; dsimp only
    have hS12 : S1 ⊆ S2 := by
      dsimp only [S2]; split_ifs
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.refl _
    refine ⟨S2,
      ⟨by dsimp only [S2]; split_ifs
          · exact Finset.insert_subset hx_in_c hS1sub
          · exact hS1sub,
       by rw [hS2_card]; exact h2len,
       fun r hr ↦ by rw [h2r r (by omega) (by omega)]; simp [u1a, show r ≠ 31 by omega,
         show r ≠ 54 by omega, h1r r hr],
       by rw [hS2_card]; exact h2r30,
       by rw [h2r 39 (by decide) (by decide)]; simp [u1a, h1r39],
       by rw [h2r 42 (by decide) (by decide)]; simp [u1a, h1r42],
       by rw [h2r 43 (by decide) (by decide)]; simp [u1a, h1r43],
       by rw [h2r 44 (by decide) (by decide)]; simp [u1a, h1r44],
       fun b a hb24 hba ↦
         (h2m b a hb24 (hba.elim Or.inl fun h ↦ Or.inr (by omega))).trans
           (h1m b a hb24 hba),
       h2st, h2stLe, by rw [hS2_card]; exact h2Nd, by rw [hS2_card]; exact h2Mem⟩,
      hS01.trans hS12,
      fun r hr ↦ by
        rw [h2r r (by omega) (by omega)]
        simp only [u1a, RAMState.setReg_regs_ne _ (show r ≠ 31 by omega),
          RAMState.setReg_regs_ne _ (show r ≠ 54 by omega)]
        exact hreg1 r hr,
      fun hltK j hj ↦ by
        have hS1lt : S1.card < K := (Finset.card_le_card hS12).trans_lt hltK
        by_cases hjt : j = t
        · subst hjt; dsimp only [S2]; simp only [hS1lt, ↓reduceIte]
          exact Finset.mem_insert_self _ _
        · exact hS12 (hcov1 hS1lt j (by omega)),
      by omega, ?_⟩
    have hM1 : mI ≤ dpUMW G N Q K := dpUMW_of_ins hmI hzBase_K (by omega)
    repeat' apply max_le
    all_goals first
      | exact hm1
      | exact hM1
      | exact dpUMW_c (by decide)
      | exact dpUMW_vk (by omega)
      | exact dpUMW_nq (by omega)

private theorem dpUnsortedEdgeLoop_spec (G : CSRGraph) (N Q K ℓ : ℕ) (inp : RAMInput)
    (st z : RAMState) (hSCC : ValidSCCState G N Q K ℓ st)
    (c : ℕ) (hc : c < ℓ) (hO : DPUnsortedOuterInv G N Q K st c z)
    (v : ℕ) (hv : v < G.numVerts) (hcv : st.mem 19 v = c) (u0 : RAMState) (S0 : Finset ℕ)
    (hCI0 : DPUnsortedCompInv G N Q K st z c S0 u0)
    (hr47 : u0.regs 47 = G.off v)
    (e : ℕ) (he : e ≤ G.off (v + 1) - G.off v) :
    let (u', sE, mE) := RAMProg.execFor 49 (sccDPUnsortedEdgeBody.exec inp) e 0 u0
    ∃ S', DPUnsortedCompInv G N Q K st z c S' u' ∧ S0 ⊆ S' ∧
      (∀ r, r = 45 ∨ r = 46 ∨ r = 47 ∨ r = 48 → u'.regs r = u0.regs r) ∧
      (S'.card < K → ∀ p < e, let w := G.dst (G.off v + p);
        st.mem 19 w < c → ∀ y ∈ zSlice z (z.mem 26 (st.mem 19 w))
          (z.mem 26 (st.mem 19 w + 1) - z.mem 26 (st.mem 19 w)), y ∈ S') ∧
      sE ≤ e * (22 * K + 25) ∧ mE ≤ dpUMW G N Q K := by
  have hK := hSCC.hK
  have hℓ := hSCC.hℓ
  have hOm := hO.2.1
  have hOzLe : z.mem 26 c ≤ c * K := hO.2.2.2.2.1
  have hzBase_K : z.mem 26 c + K ≤ G.numVerts * K := by
    calc z.mem 26 c + K ≤ c * K + K := by omega
      _ = (c + 1) * K := by ring
      _ ≤ G.numVerts * K := Nat.mul_le_mul_right K (by omega)
  have hoff_v1 : G.off (v + 1) ≤ G.numEdges := G.off_le_numEdges (v + 1) (by omega)
  have hoff_v : G.off v ≤ G.off (v + 1) := G.hmono v hv
  have hseq := fun a b s ↦ RAMProg.exec_seq a b inp s
  have hfor := fun r e b s ↦ RAMProg.exec_forRange r e b inp s
  induction e with
  | zero =>
    exact ⟨S0, hCI0, Finset.Subset.refl _, fun _ _ ↦ rfl, fun _ _ h ↦ by omega,
      Nat.zero_le _, Nat.zero_le _⟩
  | succ e ih =>
    obtain ⟨S1, hCI1, hS01, hreg1, hcov1, hs1, hm1⟩ := ih (by omega)
    have hadd := RAMProg.execFor_add 49 (sccDPUnsortedEdgeBody.exec inp) e 1 0 u0
    rcases hrE : RAMProg.execFor 49 (sccDPUnsortedEdgeBody.exec inp) e 0 u0 with ⟨u1, s1, m1⟩
    rw [hrE] at hCI1 hreg1 hs1 hm1 hadd
    dsimp only at hCI1 hreg1 hs1 hm1 hadd
    rw [Nat.zero_add] at hadd; rw [hadd]; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    obtain ⟨hS1sub, hS1c, h1r, h1r30, h1r39, h1r42, h1r43, h1r44, h1m, h1st, h1stLe, h1Nd,
      h1Mem⟩ := hCI1
    have hp_lt : G.off v + e < G.numEdges := by omega
    set w := G.dst (G.off v + e)
    have hedge : G.hasEdge v w := ⟨hv, G.off v + e, by omega, by omega, rfl⟩
    have hw_lt : w < G.numVerts := G.hdst _ hp_lt
    set c2 := st.mem 19 w
    have hc2_lt_ell : c2 < ℓ := hSCC.hcomp_lt w hw_lt
    set u1a := ((u1.setReg 49 e).setReg 50 w).setReg 51 c2
    have hpre2 : (RAMProg.seqList
        [ .load 50 (.lit 2) (.binOp .add (.reg 47) (.reg 49))
        , .load 51 (.lit 19) (.reg 50) ]).exec inp (u1.setReg 49 e) =
        (u1a, 3, max (max (max 2 (max (G.off v + e) (max (G.off v) e))) w)
          (max (max 19 w) c2)) := by
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (47 : ℕ) ≠ 49),
        hreg1 47 (by omega), hr47,
        h1m 2 _ (by decide) (Or.inl (by decide)), h1m 19 _ (by decide) (Or.inl (by decide)),
        hOm 2 (by decide) (by decide) (by decide),
        hOm 19 (by decide) (by decide) (by decide), hSCC.hGdst _ hp_lt]
      rfl
    have hbody_eq : sccDPUnsortedEdgeBody.exec inp (u1.setReg 49 e) =
        let r1 := (RAMProg.seqList
          [ .load 50 (.lit 2) (.binOp .add (.reg 47) (.reg 49))
          , .load 51 (.lit 19) (.reg 50) ]).exec inp (u1.setReg 49 e)
        let r2 := (RAMProg.ite (.binOp .lt (.reg 51) (.reg 42))
          (RAMProg.seqList
            [ .load 52 (.lit 26) (.reg 51)
            , .load 53 (.lit 26) (.binOp .add (.reg 51) (.lit 1))
            , .forRange 54 (.binOp .sub (.reg 53) (.reg 52)) sccDPUnsortedZBody ])
          .skip).exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
      dsimp only [sccDPUnsortedEdgeBody, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton,
        RAMProg.exec_seq]
      exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))
    rw [hbody_eq, hpre2]; dsimp only
    dsimp [-ne_eq, RAMProg.exec_ite, -RAMProg.exec_seq, -RAMProg.seqList_cons_cons,
      -RAMProg.seqList_singleton]
    simp only [u1a, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 51),
      RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 50),
      RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 49), h1r42]
    by_cases hc2_lt : c2 < c
    · simp only [hc2_lt, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
      set u1b := (u1a.setReg 52 (z.mem 26 c2)).setReg 53 (z.mem 26 (c2 + 1))
      have hCI1b : DPUnsortedCompInv G N Q K st z c S1 u1b :=
        ⟨hS1sub, hS1c,
         fun r hr ↦ by simp [u1b, u1a, show r ≠ 53 by omega, show r ≠ 52 by omega,
           show r ≠ 51 by omega, show r ≠ 50 by omega, show r ≠ 49 by omega, h1r r hr],
         by simp [u1b, u1a, h1r30], by simp [u1b, u1a, h1r39], by simp [u1b, u1a, h1r42],
         by simp [u1b, u1a, h1r43], by simp [u1b, u1a, h1r44],
         h1m, h1st, h1stLe, h1Nd, h1Mem⟩
      have hZL := dpUnsortedZLoop_spec G N Q K ℓ inp st z hSCC c hc hO c2 hc2_lt u1b S1 hCI1b
        (sccTargets_subset_of_edge hSCC.hscc hv hcv hedge)
        (by simp [u1b]) (z.mem 26 (c2 + 1) - z.mem 26 c2) le_rfl
      rcases hrZ : RAMProg.execFor 54 (sccDPUnsortedZBody.exec inp)
          (z.mem 26 (c2 + 1) - z.mem 26 c2) 0 u1b with ⟨u2, sZ, mZ⟩
      rw [hrZ] at hZL; dsimp only at hZL
      obtain ⟨S2, hCI2, hS12, hreg2, hcov2, hsZ, hmZ⟩ := hZL
      have hlenZ_le : z.mem 26 (c2 + 1) - z.mem 26 c2 ≤ K := (hO.2.2.2.2.2.2.1 c2 hc2_lt).2
      have hzEnd_le : z.mem 26 (c2 + 1) ≤ z.mem 26 c :=
        dpUnsortedOuterInv_zOff_le hO (c2 + 1) (by omega)
      have hzStart_le : z.mem 26 c2 ≤ z.mem 26 (c2 + 1) := (hO.2.2.2.2.2.2.1 c2 hc2_lt).1
      have hbranch : (RAMProg.seqList
          [ .load 52 (.lit 26) (.reg 51)
          , .load 53 (.lit 26) (.binOp .add (.reg 51) (.lit 1))
          , .forRange 54 (.binOp .sub (.reg 53) (.reg 52)) sccDPUnsortedZBody ]).exec inp u1a =
          (u2, 5 + sZ, max (max (max 26 c2) (z.mem 26 c2))
            (max (max (max 26 (max (c2 + 1) (max c2 1))) (z.mem 26 (c2 + 1)))
              (max (max (z.mem 26 (c2 + 1) - z.mem 26 c2)
                (max (z.mem 26 (c2 + 1)) (z.mem 26 c2))) mZ))) := by
        dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
        rw [hseq]; dsimp only; rw [hseq]; dsimp only; rw [hfor]
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [u1a, RAMState.setReg_regs_self, RAMState.setReg_mem,
          RAMState.setReg_regs_ne _ (by decide : (51 : ℕ) ≠ 52),
          RAMState.setReg_regs_ne _ (by decide : (52 : ℕ) ≠ 53),
          h1m 26 _ (by decide) (Or.inl (by decide))]
        rw [show (u1a.setReg 52 (z.mem 26 c2)).setReg 53 (z.mem 26 (c2 + 1)) = u1b from rfl,
          hrZ]
        exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
      rw [hbranch]; dsimp only
      refine ⟨S2, hCI2, hS01.trans hS12,
        fun r hr ↦ by
          rw [hreg2 r (by rcases hr with rfl | rfl | rfl | rfl <;> omega)]
          simp only [u1b, u1a, RAMState.setReg_regs_ne _ (show r ≠ 53 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 52 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 51 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 50 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 49 by omega)]
          exact hreg1 r hr,
        fun hltK p hp hwlt y hy ↦ by
          by_cases hpe : p = e
          · subst hpe
            simp only [zSlice_eq, List.mem_map, List.mem_range] at hy
            obtain ⟨j, hj, rfl⟩ := hy
            exact hcov2 hltK j hj
          · exact hS12
              (hcov1 ((Finset.card_le_card hS12).trans_lt hltK) p (by omega) hwlt y hy),
        by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
      repeat' apply max_le
      all_goals first
        | exact hm1
        | exact hmZ
        | exact dpUMW_c (by decide)
        | exact dpUMW_m (by omega)
        | exact dpUMW_v (by omega)
        | exact dpUMW_vk (by omega)
    · simp only [hc2_lt, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
      refine ⟨S1,
        ⟨hS1sub, hS1c,
         fun r hr ↦ by simp [show r ≠ 51 by omega, show r ≠ 50 by omega,
           show r ≠ 49 by omega, h1r r hr],
         by simp [h1r30], by simp [h1r39], by simp [h1r42],
         by simp [h1r43], by simp [h1r44],
         h1m, h1st, h1stLe, h1Nd, h1Mem⟩,
        hS01,
        fun r hr ↦ by
          simp only [RAMState.setReg_regs_ne _ (show r ≠ 51 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 50 by omega),
            RAMState.setReg_regs_ne _ (show r ≠ 49 by omega)]
          exact hreg1 r hr,
        fun hltK p hp hwlt y hy ↦ by
          by_cases hpe : p = e
          · subst hpe; exact absurd hwlt hc2_lt
          · exact hcov1 hltK p (by omega) hwlt y hy,
        by rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
      repeat' apply max_le
      all_goals first
        | exact hm1
        | exact dpUMW_c (by decide)
        | exact dpUMW_m (by omega)
        | exact dpUMW_v (by omega)

private theorem dpUnsortedVertLoop_spec (G : CSRGraph) (N Q K ℓ : ℕ) (inp : RAMInput)
    (st z : RAMState) (hSCC : ValidSCCState G N Q K ℓ st)
    (c : ℕ) (hc : c < ℓ) (hO : DPUnsortedOuterInv G N Q K st c z)
    (j : ℕ) (hj : j ≤ st.mem 22 (c + 1) - st.mem 22 c) :
    let (u', sV, mV) := RAMProg.execFor 45 (sccDPUnsortedVertBody.exec inp) j 0
      ((((z.setReg 42 c).setReg 30 0).setReg 43 (st.mem 22 c)).setReg 44 (st.mem 22 (c + 1)))
    ∃ S', DPUnsortedCompInv G N Q K st z c S' u' ∧
      (S'.card < K → ∀ i < j,
        let v := st.mem 23 (st.mem 22 c + i)
        (v % Q = 1 → v / Q ∈ S') ∧
        (∀ w, G.hasEdge v w → st.mem 19 w < c →
          ∀ y ∈ zSlice z (z.mem 26 (st.mem 19 w))
            (z.mem 26 (st.mem 19 w + 1) - z.mem 26 (st.mem 19 w)), y ∈ S')) ∧
      sV ≤ 50 * j +
        (∑ i ∈ Finset.range j,
          (G.off (st.mem 23 (st.mem 22 c + i) + 1) - G.off (st.mem 23 (st.mem 22 c + i)))) *
          (22 * K + 25) ∧
      mV ≤ dpUMW G N Q K := by
  have hQ := hSCC.hQ
  have hK := hSCC.hK
  have hV := hSCC.hV
  have hℓ := hSCC.hℓ
  have hOr := hO.1
  have hOm := hO.2.1
  have hOr39 := hO.2.2.2.1
  have hOzLe := hO.2.2.2.2.1
  have hOst := hO.2.2.2.2.2.1
  set sStart := st.mem 22 c
  set sEnd := st.mem 22 (c + 1)
  set zBase := z.mem 26 c
  set z0 := z.setReg 42 c
  set z1 := (((z0.setReg 30 0).setReg 43 sStart).setReg 44 sEnd)
  have hsEnd_le : sEnd ≤ G.numVerts := by
    rw [← hSCC.hsccOffL]; exact hSCC.sccOff_le (by omega) le_rfl
  have hzBase_K : zBase + K ≤ G.numVerts * K := by
    calc zBase + K ≤ c * K + K := by omega
      _ = (c + 1) * K := by ring
      _ ≤ G.numVerts * K := Nat.mul_le_mul_right K (by omega)
  have hseq := fun a b s ↦ RAMProg.exec_seq a b inp s
  have hfor := fun r e b s ↦ RAMProg.exec_forRange r e b inp s
  induction j with
  | zero =>
    refine ⟨∅,
      ⟨Finset.empty_subset _, by simp,
       fun r hr ↦ by simp [z1, z0, show r ≠ 44 by omega, show r ≠ 43 by omega,
         show r ≠ 30 by omega, show r ≠ 42 by omega, hOr r hr],
       by simp [z1], by simp [z1, z0, hOr39, zBase], by simp [z1, z0],
       by simp [z1, sStart], by simp [z1, sEnd],
       fun _ _ _ _ ↦ rfl,
       fun y hy ↦ by have := hOst y hy; simp only [z1, z0, RAMState.setReg_mem,
         Finset.notMem_empty, iff_false]; omega,
       fun y hy ↦ by have := hOst y hy; simp only [z1, z0, RAMState.setReg_mem]; omega,
       by simp [zSlice_eq], fun y ↦ by simp [zSlice_eq]⟩,
      fun _ _ h ↦ by omega, by simp, Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨S1, hCI1, hcov1, hs1, hm1⟩ := ih (by omega)
    have hadd := RAMProg.execFor_add 45 (sccDPUnsortedVertBody.exec inp) j 1 0 z1
    rcases hrJ : RAMProg.execFor 45 (sccDPUnsortedVertBody.exec inp) j 0 z1 with ⟨u1, s1, m1⟩
    rw [hrJ] at hCI1 hs1 hm1 hadd
    dsimp only at hCI1 hs1 hm1 hadd
    rw [Nat.zero_add] at hadd; rw [hadd]; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
    obtain ⟨hS1sub, hS1c, h1r, h1r30, h1r39, h1r42, h1r43, h1r44, h1m, h1st, h1stLe, h1Nd,
      h1Mem⟩ := hCI1
    set v := st.mem 23 (sStart + j)
    have hv_lt : v < G.numVerts := hSCC.hsccVertLt (sStart + j) (by omega)
    have hcv : st.mem 19 v = c := hSCC.hsccVertComp c hc (sStart + j) (by omega) (by omega)
    have hoff_v1 : G.off (v + 1) ≤ G.numEdges := G.off_le_numEdges (v + 1) (by omega)
    have hoff_v : G.off v ≤ G.off (v + 1) := G.hmono v hv_lt
    set u1a := ((u1.setReg 45 j).setReg 46 v).setReg 55 (v % Q)
    have hSelfStep : ∃ u2 S2 s2 m2,
        (RAMProg.seqList
          [ .load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45))
          , .assign 55 (.binOp .mod (.reg 46) (.reg 3))
          , .ite (.binOp .eq (.reg 55) (.lit 1))
              (RAMProg.seqList
                [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
                , sccDPUnsortedInsertVal ])
              .skip ]).exec inp (u1.setReg 45 j) = (u2, s2, m2) ∧
        DPUnsortedCompInv G N Q K st z c S2 u2 ∧ S1 ⊆ S2 ∧ u2.regs 46 = v ∧
        (S2.card < K → v % Q = 1 → v / Q ∈ S2) ∧
        s2 ≤ 32 ∧ m2 ≤ dpUMW G N Q K := by
      have hpre_v : (RAMProg.seq
          (.load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45)))
          (.assign 55 (.binOp .mod (.reg 46) (.reg 3)))).exec inp (u1.setReg 45 j) =
          (u1a, 4, max (max (max 23 (max (sStart + j) (max sStart j))) v)
            (max (v % Q) (max v Q))) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        simp only [RAMState.setReg_regs_self,
          RAMState.setReg_regs_ne _ (by decide : (43 : ℕ) ≠ 45),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 46),
          RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 45),
          h1r43, h1r 3 (by omega), hSCC.hr3,
          h1m 23 _ (by decide) (Or.inl (by decide)),
          hOm 23 (by decide) (by decide) (by decide)]
        rfl
      have hsp : (RAMProg.seqList
          [ .load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45))
          , .assign 55 (.binOp .mod (.reg 46) (.reg 3))
          , .ite (.binOp .eq (.reg 55) (.lit 1))
              (RAMProg.seqList
                [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
                , sccDPUnsortedInsertVal ])
              .skip ]).exec inp (u1.setReg 45 j) =
          let r1 := (RAMProg.seq
            (.load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45)))
            (.assign 55 (.binOp .mod (.reg 46) (.reg 3)))).exec inp (u1.setReg 45 j)
          let r2 := (RAMProg.ite (.binOp .eq (.reg 55) (.lit 1))
            (RAMProg.seqList
              [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
              , sccDPUnsortedInsertVal ])
            .skip).exec inp r1.1
          (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
        dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
        exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))
      rw [hsp, hpre_v]; dsimp only
      dsimp [-ne_eq, RAMProg.exec_ite, -RAMProg.exec_seq, -RAMProg.seqList_cons_cons,
        -RAMProg.seqList_singleton]
      simp only [u1a, RAMState.setReg_regs_self]
      by_cases hmod : v % Q = 1
      · simp only [hmod, ↓reduceIte, show ((1 : ℕ) ≠ 0) = True by decide]
        have hx_in : v / Q ∈ sccTargets G N Q (st.mem 19) c :=
          sccTargets_mem_of_self hV hQ hv_lt hcv hmod
        have hxN : v / Q < N := (mem_sccTargets_iff.mp hx_in).1
        set u1b := u1a.setReg 31 (v / Q)
        have hIns := sccDPUnsortedInsertVal_spec inp u1b K S1.card zBase c (v / Q) N S1 hK
          (by simp [u1b, u1a, h1r 6 (by omega), hSCC.hr6])
          (by simp [u1b, u1a, h1r30]) (by simp [u1b]) (by simp [u1b, u1a, h1r39, zBase])
          (by simp [u1b, u1a, h1r42]) hxN hS1c h1st h1stLe h1Nd h1Mem
        rcases hrI : sccDPUnsortedInsertVal.exec inp u1b with ⟨u2, sI, mI⟩
        rw [hrI] at hIns; dsimp only at hIns
        obtain ⟨h2r30, h2len, h2r, h2m, h2st, h2stLe, h2Nd, h2Mem, hsI, hmI⟩ := hIns
        set S2 := if S1.card < K then insert (v / Q) S1 else S1
        have hS2_card : S2.card =
            if S1.card < K ∧ v / Q ∉ S1 then S1.card + 1 else S1.card := by
          dsimp only [S2]; split_ifs with h1 h2 h3
          · exact Finset.card_insert_of_notMem h2.2
          · have hx1 : v / Q ∈ S1 := by tauto
            rw [Finset.insert_eq_of_mem hx1]
          · exact absurd h3.1 h1
          · rfl
        have hbr : (RAMProg.seqList
            [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
            , sccDPUnsortedInsertVal ]).exec inp u1a =
            (u2, 2 + sI, max (max (v / Q) (max v Q)) mI) := by
          dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
          rw [hseq]; dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
          simp only [u1a, RAMState.setReg_regs_self,
            RAMState.setReg_regs_ne _ (by decide : (46 : ℕ) ≠ 55),
            RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 55),
            RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 46),
            RAMState.setReg_regs_ne _ (by decide : (3 : ℕ) ≠ 45),
            h1r 3 (by omega), hSCC.hr3]
          rw [show u1a.setReg 31 (v / Q) = u1b from rfl, hrI]
        rw [show ((u1.setReg 45 j).setReg 46 v).setReg 55 1 = u1a by simp [u1a, hmod]]
        rw [hbr]; dsimp only
        have hS12 : S1 ⊆ S2 := by
          dsimp only [S2]; split_ifs
          · exact Finset.subset_insert _ _
          · exact Finset.Subset.refl _
        refine ⟨u2, S2, _, _, rfl,
          ⟨by dsimp only [S2]; split_ifs
              · exact Finset.insert_subset hx_in hS1sub
              · exact hS1sub,
           by rw [hS2_card]; exact h2len,
           fun r hr ↦ by rw [h2r r (by omega) (by omega)]; simp [u1b, u1a,
             show r ≠ 31 by omega, show r ≠ 55 by omega, show r ≠ 46 by omega,
             show r ≠ 45 by omega, h1r r hr],
           by rw [hS2_card]; exact h2r30,
           by rw [h2r 39 (by decide) (by decide)]; simp [u1b, u1a, h1r39],
           by rw [h2r 42 (by decide) (by decide)]; simp [u1b, u1a, h1r42],
           by rw [h2r 43 (by decide) (by decide)]; simp [u1b, u1a, h1r43],
           by rw [h2r 44 (by decide) (by decide)]; simp [u1b, u1a, h1r44],
           fun b a hb24 hba ↦
             (h2m b a hb24 (hba.elim Or.inl fun h ↦ Or.inr (by omega))).trans
               (h1m b a hb24 hba),
           h2st, h2stLe, by rw [hS2_card]; exact h2Nd, by rw [hS2_card]; exact h2Mem⟩,
          hS12,
          by rw [h2r 46 (by decide) (by decide)]; simp [u1b, u1a],
          fun hltK _ ↦ by
            have hS1lt : S1.card < K := (Finset.card_le_card hS12).trans_lt hltK
            dsimp only [S2]; simp only [hS1lt, ↓reduceIte]; exact Finset.mem_insert_self _ _,
          by omega, ?_⟩
        have hM1 : mI ≤ dpUMW G N Q K := dpUMW_of_ins hmI hzBase_K (by omega)
        have hvQ : v % Q < Q := Nat.mod_lt v (by omega)
        repeat' apply max_le
        all_goals first
          | exact hM1
          | exact dpUMW_c (by decide)
          | exact dpUMW_v (by omega)
          | exact dpUMW_nq (by omega)
      · simp only [hmod, ↓reduceIte, show ((0 : ℕ) ≠ 0) = False by decide]
        refine ⟨u1a, S1, _, _, rfl,
          ⟨hS1sub, hS1c,
           fun r hr ↦ by simp [u1a, show r ≠ 55 by omega, show r ≠ 46 by omega,
             show r ≠ 45 by omega, h1r r hr],
           by simp [u1a, h1r30], by simp [u1a, h1r39], by simp [u1a, h1r42],
           by simp [u1a, h1r43], by simp [u1a, h1r44],
           h1m, h1st, h1stLe, h1Nd, h1Mem⟩,
          Finset.Subset.refl _, by simp [u1a], fun _ ↦ False.elim,
          by omega, ?_⟩
        have hvQ : v % Q < Q := Nat.mod_lt v (by omega)
        repeat' apply max_le
        all_goals first
          | exact dpUMW_c (by decide)
          | exact dpUMW_v (by omega)
          | exact dpUMW_nq (by omega)
    rcases hSelfStep with ⟨u2, S2, s2, m2, hSelf_eq, hCI2, hS12, hu2r46, hselfCov, hs2, hm2⟩
    set u2a := (u2.setReg 47 (G.off v)).setReg 48 (G.off (v + 1))
    have hCI2a : DPUnsortedCompInv G N Q K st z c S2 u2a :=
      ⟨hCI2.1, hCI2.2.1,
       fun r hr ↦ by simp [u2a, show r ≠ 48 by omega, show r ≠ 47 by omega, hCI2.2.2.1 r hr],
       by simp [u2a, hCI2.2.2.2.1], by simp [u2a, hCI2.2.2.2.2.1],
       by simp [u2a, hCI2.2.2.2.2.2.1], by simp [u2a, hCI2.2.2.2.2.2.2.1],
       by simp [u2a, hCI2.2.2.2.2.2.2.2.1],
       hCI2.2.2.2.2.2.2.2.2.1, hCI2.2.2.2.2.2.2.2.2.2.1,
       hCI2.2.2.2.2.2.2.2.2.2.2.1, hCI2.2.2.2.2.2.2.2.2.2.2.2.1,
       hCI2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hEL := dpUnsortedEdgeLoop_spec G N Q K ℓ inp st z hSCC c hc hO v hv_lt hcv u2a S2
      hCI2a (by simp [u2a]) (G.off (v + 1) - G.off v) le_rfl
    rcases hrEL : RAMProg.execFor 49 (sccDPUnsortedEdgeBody.exec inp)
        (G.off (v + 1) - G.off v) 0 u2a with ⟨u3, sE, mE⟩
    rw [hrEL] at hEL; dsimp only at hEL
    obtain ⟨S3, hCI3, hS23, _, hcovE, hsE, hmE⟩ := hEL
    have hTail_eq : (RAMProg.seqList
        [ .load 47 (.lit 1) (.reg 46)
        , .load 48 (.lit 1) (.binOp .add (.reg 46) (.lit 1))
        , .forRange 49 (.binOp .sub (.reg 48) (.reg 47)) sccDPUnsortedEdgeBody ]).exec inp u2 =
        (u3, 5 + sE, max (max (max 1 v) (G.off v))
          (max (max (max 1 (max (v + 1) (max v 1))) (G.off (v + 1)))
            (max (max (G.off (v + 1) - G.off v) (max (G.off (v + 1)) (G.off v))) mE))) := by
      dsimp only [RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
      rw [hseq]; dsimp only; rw [hseq]; dsimp only; rw [hfor]
      dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
      simp only [RAMState.setReg_regs_self,
        RAMState.setReg_regs_ne _ (by decide : (46 : ℕ) ≠ 47),
        RAMState.setReg_regs_ne _ (by decide : (47 : ℕ) ≠ 48),
        hu2r46, hCI2.2.2.2.2.2.2.2.2.1 1 _ (by decide) (Or.inl (by decide)),
        hOm 1 (by decide) (by decide) (by decide),
        hSCC.hGoff v (by omega), hSCC.hGoff (v + 1) (by omega)]
      rw [show (u2.setReg 47 (G.off v)).setReg 48 (G.off (v + 1)) = u2a from rfl, hrEL]
      exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    have hvb_split : sccDPUnsortedVertBody.exec inp (u1.setReg 45 j) =
        let r1 := (RAMProg.seqList
          [ .load 46 (.lit 23) (.binOp .add (.reg 43) (.reg 45))
          , .assign 55 (.binOp .mod (.reg 46) (.reg 3))
          , .ite (.binOp .eq (.reg 55) (.lit 1))
              (RAMProg.seqList
                [ .assign 31 (.binOp .div (.reg 46) (.reg 3))
                , sccDPUnsortedInsertVal ])
              .skip ]).exec inp (u1.setReg 45 j)
        let r2 := (RAMProg.seqList
          [ .load 47 (.lit 1) (.reg 46)
          , .load 48 (.lit 1) (.binOp .add (.reg 46) (.lit 1))
          , .forRange 49 (.binOp .sub (.reg 48) (.reg 47))
              sccDPUnsortedEdgeBody ]).exec inp r1.1
        (r2.1, r1.2.1 + r2.2.1, max r1.2.2 r2.2.2) := by
      dsimp [-ne_eq, sccDPUnsortedVertBody, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))
    rw [hvb_split, hSelf_eq]; dsimp only
    rw [hTail_eq]; dsimp only
    refine ⟨S3, hCI3, fun hltK i hi ↦ ?_, ?_, ?_⟩
    · have hS2lt : S2.card < K := (Finset.card_le_card hS23).trans_lt hltK
      have hS1lt : S1.card < K := (Finset.card_le_card hS12).trans_lt hS2lt
      by_cases hij : i = j
      · subst i
        refine ⟨fun hm ↦ hS23 (hselfCov hS2lt hm), fun w hw hcw y hy ↦ ?_⟩
        obtain ⟨_, p, hp1, hp2, hdst⟩ := hw
        change G.off v ≤ p at hp1; change p < G.off (v + 1) at hp2
        have hpe : p - G.off v < G.off (v + 1) - G.off v := by omega
        have haddp : G.off v + (p - G.off v) = p := by omega
        have := hcovE hltK (p - G.off v) hpe
        rw [haddp, hdst] at this
        exact this hcw y hy
      · have hprev := hcov1 hS1lt i (by omega)
        exact ⟨fun hm ↦ hS23 (hS12 (hprev.1 hm)),
          fun w hw hcw y hy ↦ hS23 (hS12 (hprev.2 w hw hcw y hy))⟩
    · rw [Finset.sum_range_succ, Nat.add_mul]
      dsimp only [v] at hsE
      omega
    · repeat' apply max_le
      all_goals first
        | exact hm1
        | exact hm2
        | exact hmE
        | exact dpUMW_c (by decide)
        | exact dpUMW_v (by omega)
        | exact dpUMW_m (by omega)

private theorem dpUnsortedCompStep_spec (G : CSRGraph) (N Q K ℓ : ℕ) (inp : RAMInput)
    (st z : RAMState) (hSCC : ValidSCCState G N Q K ℓ st)
    (c : ℕ) (hc : c < ℓ) (hO : DPUnsortedOuterInv G N Q K st c z) :
    let (z', sC, mC) := sccDPUnsortedCompBody.exec inp (z.setReg 42 c)
    let nV := st.mem 22 (c + 1) - st.mem 22 c
    let nE := ∑ j ∈ Finset.range nV,
      (G.off (st.mem 23 (st.mem 22 c + j) + 1) - G.off (st.mem 23 (st.mem 22 c + j)))
    DPUnsortedOuterInv G N Q K st (c + 1) z' ∧
    sC ≤ nV * 50 + nE * (22 * K + 25) + 30 ∧
    mC ≤ dpUMW G N Q K := by
  have hQ := hSCC.hQ
  have hK := hSCC.hK
  have hℓ := hSCC.hℓ
  have hOm := hO.2.1
  have hOz0 := hO.2.2.1
  have hOzLe := hO.2.2.2.2.1
  have hOmono := hO.2.2.2.2.2.2.1
  have hOtop := hO.2.2.2.2.2.2.2
  set z0 := z.setReg 42 c
  set zBase := z.mem 26 c
  set sStart := st.mem 22 c
  set sEnd := st.mem 22 (c + 1)
  have hsStart_lt : sStart < sEnd := hSCC.hsccOffMono c hc
  have hsEnd_le : sEnd ≤ G.numVerts := by
    change st.mem 22 (c + 1) ≤ G.numVerts
    rw [← hSCC.hsccOffL]; exact hSCC.sccOff_le (by omega) le_rfl
  have hzBase_K : zBase + K ≤ G.numVerts * K := by
    calc zBase + K ≤ c * K + K := by omega
      _ = (c + 1) * K := by ring
      _ ≤ G.numVerts * K := Nat.mul_le_mul_right K (by omega)
  have hfor : ∀ r e b s, (RAMProg.forRange r e b).exec inp s =
      let res := RAMProg.execFor r (b.exec inp) (e.eval inp s.regs) 0 s
      (res.1, 1 + e.ops + res.2.1, max (e.maxVal inp s.regs) res.2.2) := fun _ _ _ _ ↦ rfl
  set z1 := (((z0.setReg 30 0).setReg 43 sStart).setReg 44 sEnd)
  have hpre3 : (RAMProg.seqList
      [ .assign 30 (.lit 0)
      , .load 43 (.lit 22) (.reg 42)
      , .load 44 (.lit 22) (.binOp .add (.reg 42) (.lit 1)) ]).exec inp z0 =
      (z1, 4, max 0 (max (max (max 22 c) sStart)
        (max (max 22 (max (c + 1) (max c 1))) sEnd))) := by
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [z0, RAMState.setReg_regs_self, RAMState.setReg_mem,
      RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 30),
      RAMState.setReg_regs_ne _ (by decide : (42 : ℕ) ≠ 43),
      hOm 22 (by decide) (by decide) (by decide)]
    rfl
  have hVAll := dpUnsortedVertLoop_spec G N Q K ℓ inp st z hSCC c hc hO (sEnd - sStart) le_rfl
  rcases hrV : RAMProg.execFor 45 (sccDPUnsortedVertBody.exec inp) (sEnd - sStart) 0 z1 with
    ⟨uV, sV, mV⟩
  rw [hrV] at hVAll; dsimp only at hVAll
  obtain ⟨SF, hCIF, hcovF, hsV, hmV⟩ := hVAll
  obtain ⟨hSFsub, hSFc, hFr, hFr30, hFr39, hFr42, _, _, hFm, _, hFstLe, hFNd, hFMem⟩ := hCIF
  have hSF_len : SF.card = min K (sccTargets G N Q (st.mem 19) c).card := by
    have hsStart_eq : sStart = st.mem 22 c := rfl
    have hsEnd_eq : sEnd = st.mem 22 (c + 1) := rfl
    have hleT : SF.card ≤ (sccTargets G N Q (st.mem 19) c).card := Finset.card_le_card hSFsub
    by_cases hltK : SF.card < K
    · have hTsub : sccTargets G N Q (st.mem 19) c ⊆ SF := by
        intro y hyT
        rcases sccTargets_mem_decomp hSCC.htopo hyT with
            ⟨hyV, hcy⟩ | ⟨v, w, hvV, hcv, hvw, hcw, hyW⟩
        · obtain ⟨i, hi1, hi2, hiv⟩ := hSCC.sccVert_of_comp hc hyV hcy
          have hstep := (hcovF hltK (i - sStart) (by omega)).1
          rw [show st.mem 22 c + (i - sStart) = i by omega, hiv] at hstep
          have hmod : (y * Q + 1) % Q = 1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hdiv : (y * Q + 1) / Q = y := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
              Nat.add_zero]
          simpa [hdiv] using hstep hmod
        · obtain ⟨i, hi1, hi2, hiv⟩ := hSCC.sccVert_of_comp hc hvV hcv
          have hstep := (hcovF hltK (i - sStart) (by omega)).2
          rw [show st.mem 22 c + (i - sStart) = i by omega, hiv] at hstep
          set zW := zSlice z (z.mem 26 (st.mem 19 w))
            (z.mem 26 (st.mem 19 w + 1) - z.mem 26 (st.mem 19 w))
          have hzW_sub : zW.toFinset ⊆ SF := fun a ha ↦
            hstep w hvw hcw a (List.mem_toFinset.mp ha)
          have hzW_ltK : zW.length < K := by
            have h1 := Finset.card_le_card hzW_sub
            rw [List.toFinset_card_of_nodup (hOtop (st.mem 19 w) hcw).1] at h1
            dsimp only [zW] at h1 ⊢; omega
          have hWcard : (sccTargets G N Q (st.mem 19) (st.mem 19 w)).card = zW.length := by
            have := (hOtop (st.mem 19 w) hcw).2.2
            change zW.length = _ at this
            omega
          have hWeq : zW.toFinset = sccTargets G N Q (st.mem 19) (st.mem 19 w) :=
            Finset.eq_of_subset_of_card_le
              (fun a ha ↦ (hOtop (st.mem 19 w) hcw).2.1 a (List.mem_toFinset.mp ha))
              (by rw [List.toFinset_card_of_nodup (hOtop (st.mem 19 w) hcw).1, hWcard])
          exact hzW_sub (hWeq.symm ▸ hyW)
      have hEq : (sccTargets G N Q (st.mem 19) c).card = SF.card :=
        le_antisymm (Finset.card_le_card hTsub) hleT
      omega
    · omega
  set uEnd := (uV.setMem 26 (c + 1) (zBase + SF.card)).setReg 39 (zBase + SF.card)
  have hComp_exec : sccDPUnsortedCompBody.exec inp z0 =
      (uEnd, 4 + (2 + sV) + 5,
        max (max 0 (max (max (max 22 c) sStart)
          (max (max 22 (max (c + 1) (max c 1))) sEnd)))
        (max (max (max (sEnd - sStart) (max sEnd sStart)) mV)
          (max (max 26 (max (max (c + 1) (max c 1)) (max (zBase + SF.card) (max zBase SF.card))))
            (max (zBase + SF.card) (max zBase SF.card))))) := by
    have hsp1 : sccDPUnsortedCompBody.exec inp z0 =
        let r1 := (RAMProg.seqList
          [ .assign 30 (.lit 0)
          , .load 43 (.lit 22) (.reg 42)
          , .load 44 (.lit 22) (.binOp .add (.reg 42) (.lit 1)) ]).exec inp z0
        let r2 := (RAMProg.forRange 45 (.binOp .sub (.reg 44) (.reg 43))
          sccDPUnsortedVertBody).exec inp r1.1
        let r3 := (RAMProg.seq
          (.store (.lit 26) (.binOp .add (.reg 42) (.lit 1)) (.binOp .add (.reg 39) (.reg 30)))
          (.assign 39 (.binOp .add (.reg 39) (.reg 30)))).exec inp r2.1
        (r3.1, r1.2.1 + r2.2.1 + r3.2.1, max r1.2.2 (max r2.2.2 r3.2.2)) := by
      dsimp [-ne_eq, sccDPUnsortedCompBody, RAMProg.exec_ite, RAMProg.exec_forRange,
        RAMProg.exec_whileFuel]
      exact Prod.ext rfl (Prod.ext (by ring) (by simp only [max_assoc]))
    rw [hsp1, hpre3]; dsimp only
    rw [hfor]; dsimp [-ne_eq]
    simp only [z1, RAMState.setReg_regs_self,
      RAMState.setReg_regs_ne _ (by decide : (43 : ℕ) ≠ 44), hrV]
    simp only [hFr42, hFr39, hFr30]
    rfl
  rw [hComp_exec]; dsimp only
  have huEnd_m26 : ∀ a, uEnd.mem 26 a = if a = c + 1 then zBase + SF.card else z.mem 26 a := by
    intro a
    simp only [uEnd, RAMState.setReg_mem, RAMState.setMem_eq, true_and]
    split_ifs
    · rfl
    · exact hFm 26 a (by decide) (Or.inl (by decide))
  have huEnd_m27_old : ∀ a < zBase, uEnd.mem 27 a = z.mem 27 a := fun a ha ↦ by
    simp only [uEnd, RAMState.setReg_mem, RAMState.setMem_eq, show (27 : ℕ) ≠ 26 by decide,
      false_and, ↓reduceIte]
    exact hFm 27 a (by decide) (Or.inr ha)
  refine ⟨⟨fun r hr ↦ by simp [uEnd, show r ≠ 39 by omega, hFr r hr],
    fun b h24 h26 h27 a ↦ by
      simp only [uEnd, RAMState.setReg_mem, RAMState.setMem_eq, h26, false_and, ↓reduceIte]
      exact (hFm b a h24 (Or.inl h27)).trans (hOm b h24 h26 h27 a),
    by rw [huEnd_m26 0]; simp [hOz0],
    by simp [uEnd, huEnd_m26],
    by rw [huEnd_m26]; simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]; omega,
    fun y hy ↦ by
      simp only [uEnd, RAMState.setReg_mem, RAMState.setMem_eq, show (24 : ℕ) ≠ 26 by decide,
        false_and, ↓reduceIte]
      exact hFstLe y hy,
    fun c' hc' ↦ by
      by_cases hcc : c' = c
      · subst c'
        rw [huEnd_m26 c, huEnd_m26 (c + 1)]
        simp only [show c ≠ c + 1 by omega, ↓reduceIte]
        exact ⟨by omega, by omega⟩
      · rw [huEnd_m26 c', huEnd_m26 (c' + 1)]
        simp only [show c' ≠ c + 1 by omega, show c' + 1 ≠ c + 1 by omega, ↓reduceIte]
        exact hOmono c' (by omega),
    fun c' hc' ↦ by
      by_cases hcc : c' = c
      · subst c'
        rw [huEnd_m26 c, huEnd_m26 (c + 1)]
        simp only [show c ≠ c + 1 by omega, ↓reduceIte,
          show zBase + SF.card - z.mem 26 c = SF.card by dsimp only [zBase]; omega]
        exact ⟨hFNd, fun x hx ↦ hSFsub ((hFMem x).mp hx), by rw [zSlice_length, hSF_len]⟩
      · rw [huEnd_m26 c', huEnd_m26 (c' + 1)]
        simp only [show c' ≠ c + 1 by omega, show c' + 1 ≠ c + 1 by omega, ↓reduceIte]
        have hle_b : z.mem 26 (c' + 1) ≤ zBase :=
          dpUnsortedOuterInv_zOff_le hO (c' + 1) (by omega)
        have hslice : zSlice uEnd (z.mem 26 c') (z.mem 26 (c' + 1) - z.mem 26 c') =
            zSlice z (z.mem 26 c') (z.mem 26 (c' + 1) - z.mem 26 c') :=
          zSlice_eq_of_agree fun a _ ha2 ↦ huEnd_m27_old a (by omega)
        rw [hslice]
        exact hOtop c' (by omega)⟩,
    by dsimp only [sStart, sEnd] at hsV ⊢; omega, ?_⟩
  repeat' apply max_le
  all_goals first
    | exact hmV
    | exact dpUMW_c (by decide)
    | exact dpUMW_v (by omega)
    | exact dpUMW_vk (by omega)

-- Verifies nested 4-level pull-based unsorted SCC DP loop with direct capped append.
/-- Exact specification of `sccDPUnsortedProg`: computes a duplicate-free prefix list `Z[c]` of
size `min K |sccTargets c|` for every SCC `c < ℓ` in `O((V + M) * K)` steps (no `log K` factor!). -/
theorem sccDPUnsortedProg_spec (G : CSRGraph) (N Q K ℓ : ℕ) (inp : RAMInput) (st : RAMState)
    (hSCC : ValidSCCState G N Q K ℓ st)
    (hStamp0 : ∀ y < N, st.mem 24 y = 0) :
    let (st', s, m) := sccDPUnsortedProg.exec inp st
    (∀ r < 30, st'.regs r = st.regs r) ∧
    (∀ b, b ≠ 24 → b ≠ 26 → b ≠ 27 → ∀ a, st'.mem b a = st.mem b a) ∧
    st'.mem 26 0 = 0 ∧
    (∀ c < ℓ, st'.mem 26 c ≤ st'.mem 26 (c + 1) ∧
      st'.mem 26 (c + 1) - st'.mem 26 c ≤ K) ∧
    st'.mem 26 ℓ ≤ ℓ * K ∧
    (∀ c < ℓ,
      let zs := zSlice st' (st'.mem 26 c) (st'.mem 26 (c + 1) - st'.mem 26 c)
      zs.Nodup ∧
      (∀ x ∈ zs, x ∈ sccTargets G N Q (st.mem 19) c) ∧
      zs.length = min K (sccTargets G N Q (st.mem 19) c).card) ∧
    s ≤ (G.numVerts + G.numEdges) * (25 * K + 70) + 40 * G.numVerts + 20 ∧
    m ≤ max (G.numVerts * K + 1)
        (max (G.numEdges + 1) (max (2 * K + 2) (max (N + Q + 1) (max (G.numVerts + 1) 60)))) := by
  have hℓ := hSCC.hℓ
  set sccOff := st.mem 22
  set sccVerts := st.mem 23
  have hseq := fun a b s ↦ RAMProg.exec_seq a b inp s
  have hfor := fun r e b s ↦ RAMProg.exec_forRange r e b inp s
  set st0 := (st.setReg 39 0).setMem 26 0 0
  have hLoop : ∀ (c : ℕ) (hc : c ≤ ℓ),
      let (z, sL, mL) := RAMProg.execFor 42 (sccDPUnsortedCompBody.exec inp) c 0 st0
      DPUnsortedOuterInv G N Q K st c z ∧
      sL ≤ 50 * sccOff c +
        (∑ i ∈ Finset.range (sccOff c), (G.off (sccVerts i + 1) - G.off (sccVerts i))) *
          (22 * K + 25) + 31 * c ∧
      mL ≤ dpUMW G N Q K := by
    intro c hc
    induction c with
    | zero =>
      refine ⟨⟨fun r hr ↦ by simp [st0, show r ≠ 39 by omega],
        fun b _ h26 _ a ↦ by simp [st0, RAMState.setMem_eq, h26],
        by simp [st0, RAMState.setMem_eq], by simp [st0, RAMState.setMem_eq],
        by simp [st0, RAMState.setMem_eq],
        fun y hy ↦ by simp [st0, RAMState.setMem_eq, hStamp0 y hy],
        fun _ h ↦ by omega, fun _ h ↦ by omega⟩,
        by simp [sccOff, hSCC.hsccOff0], Nat.zero_le _⟩
    | succ c ih =>
      obtain ⟨hO, hsL, hmL⟩ := ih (by omega)
      have hadd := RAMProg.execFor_add 42 (sccDPUnsortedCompBody.exec inp) c 1 0 st0
      rcases hrC : RAMProg.execFor 42 (sccDPUnsortedCompBody.exec inp) c 0 st0 with ⟨z, sL, mL⟩
      rw [hrC] at hO hsL hmL hadd; dsimp only at hO hsL hmL hadd
      rw [Nat.zero_add] at hadd; rw [hadd]; dsimp only [RAMProg.execFor_zero, RAMProg.execFor_succ]
      have hSt := dpUnsortedCompStep_spec G N Q K ℓ inp st z hSCC c (by omega) hO
      rcases hrS : sccDPUnsortedCompBody.exec inp (z.setReg 42 c) with ⟨z', sC, mC⟩
      rw [hrS] at hSt; dsimp only at hSt ⊢
      obtain ⟨hO', hsC, hmC⟩ := hSt
      have hmono : sccOff c ≤ sccOff (c + 1) := (hSCC.hsccOffMono c (by omega)).le
      have hsum_split :
          (∑ i ∈ Finset.range (sccOff (c + 1)), (G.off (sccVerts i + 1) - G.off (sccVerts i))) =
          (∑ i ∈ Finset.range (sccOff c), (G.off (sccVerts i + 1) - G.off (sccVerts i))) +
          (∑ j ∈ Finset.range (sccOff (c + 1) - sccOff c),
            (G.off (sccVerts (sccOff c + j) + 1) - G.off (sccVerts (sccOff c + j)))) := by
        rw [← Finset.sum_range_add, Nat.add_sub_of_le hmono]
      refine ⟨hO', ?_, ?_⟩
      · rw [hsum_split, Nat.add_mul]
        have hv_split : 50 * sccOff (c + 1) =
            50 * sccOff c + (sccOff (c + 1) - sccOff c) * 50 := by omega
        dsimp only [sccOff, sccVerts] at hv_split hsL hsC ⊢
        omega
      · repeat' apply max_le
        all_goals first
          | exact hmL
          | exact hmC
          | exact dpUMW_v (by omega)
  have hAll := hLoop ℓ le_rfl
  rcases hrF : RAMProg.execFor 42 (sccDPUnsortedCompBody.exec inp) ℓ 0 st0 with ⟨st', sL, mL⟩
  rw [hrF] at hAll; dsimp only at hAll
  obtain ⟨⟨hFr, hFm, hFz0, _, hFzL, _, hFmono, hFtop⟩, hsL, hmL⟩ := hAll
  have hrun : sccDPUnsortedProg.exec inp st =
      (st', 3 + sL, max 0 (max 26 (max ℓ mL))) := by
    dsimp only [sccDPUnsortedProg, RAMProg.seqList_cons_cons, RAMProg.seqList_singleton]
    rw [hseq]; dsimp only; rw [hseq]; dsimp only; rw [hfor]
    dsimp [-ne_eq, RAMProg.exec_ite, RAMProg.exec_forRange, RAMProg.exec_whileFuel]
    simp only [RAMState.setReg_regs_ne _ (by decide : (7 : ℕ) ≠ 39),
      hSCC.hr7]
    rw [show (st.setReg 39 0).setMem 26 0 0 = st0 from rfl, hrF]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by simp only [max_assoc]; rfl))
  rw [hrun]; dsimp only
  have hsumM : (∑ i ∈ Finset.range (sccOff ℓ), (G.off (sccVerts i + 1) - G.off (sccVerts i))) ≤
      G.numEdges := by
    rw [show sccOff ℓ = G.numVerts from hSCC.hsccOffL]
    exact hSCC.sum_edges_scc_le G.numVerts le_rfl
  refine ⟨hFr, hFm, hFz0, hFmono, hFzL, hFtop, ?_, ?_⟩
  · rw [show sccOff ℓ = G.numVerts from hSCC.hsccOffL] at hsL
    have h1 : (∑ i ∈ Finset.range G.numVerts, (G.off (sccVerts i + 1) - G.off (sccVerts i))) *
        (22 * K + 25) ≤ G.numEdges * (22 * K + 25) :=
      Nat.mul_le_mul_right _ (by simpa [sccOff, hSCC.hsccOffL] using hsumM)
    nlinarith
  · repeat' apply max_le
    all_goals first
      | exact hmL
      | exact dpUMW_c (by decide)
      | exact dpUMW_v (by omega)

end

end Papers.arxiv_2101_01945

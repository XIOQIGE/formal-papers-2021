module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangsoo Park, Sung Gwan Park, Bastien
   Cazaux, Kunsoo Park, Eric Rivals, "A Linear Time Algorithm for Constructing Hierarchical
   Overlap Graphs", arXiv:2102.12824v1, https://arxiv.org/abs/2102.12824v1. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.BFSCorrect
public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.TrieModel
public import CslibFrontier.Computability.WordRAM.Structured
public import Papers.arxiv_2102_12824.WordRAM.Code
public import Papers.arxiv_2102_12824.WordRAM.Mem
public import Papers.arxiv_2102_12824.WordRAM.Model

import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Word-RAM Verification of Phases 2–3 (`Build-HOG`)

Machine-checked Word-RAM execution proofs for:

* **Phase 2** (`exec_hogBuildTrie`): extended Aho–Corasick trie construction producing
  `HTrie.build inp.patterns` and setting `HOGReg.numStates = (PTrie.build inp.patterns).numStates`.
* **Phase 3** (`exec_hogBfsBuild`): breadth-first construction of `delta`, `fail`, and FIFO
  `queue` matching `PBFS.build (PTrie.build inp.patterns) inp.alphabetSize`.

## Main results

* `Papers.«arxiv-2102.12824».exec_hogBuildTrie`
* `Papers.«arxiv-2102.12824».exec_hogBfsBuild`
-/

public section

namespace Papers.arxiv_2102_12824

open Cslib.WordRAM
open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.Algorithms.WordRAM.AhoCorasick
open HOGReg

/-! ## Phase 2: Extended Aho–Corasick trie construction (`exec_hogBuildTrie`) -/

private theorem exec_hogTrieCharLoop (inp : HOGInput) (w : ℕ) (hw : Fits w inp.wordBound)
    (idx : ℕ) :
    ∀ (cs : List ℕ) (H : HTrie) (u : ℕ) (x : Data 36),
      (∀ a ∈ cs, a < inp.alphabetSize) →
      TreeInv inp.alphabetSize H.base →
      H.base.numStates + cs.length ≤ inp.maxS →
      u < H.base.numStates →
      HOGLayoutInv inp x →
      HOGMem inp H PBFS.init H.leafCnt (fun _ => 0) H.marked (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
      x.regs numStates = H.base.numStates →
      x.regs r0 = idx →
      x.regs r2 = cs.length →
      x.regs r3 = u →
      x.regs r1 + cs.length ≤ inp.trieBase →
      Block.HoldsList (x.regs r1) cs x.mem →
      ∃ y, ExecWithin w (.loop (.lt zero r2) hogTrieCharStepCode) x y
          (25 * cs.length + 2) ∧
        HOGLayoutInv inp y ∧
        HOGMem inp (H.insertChars idx u cs).1 PBFS.init
          (H.insertChars idx u cs).1.leafCnt (fun _ => 0) (H.insertChars idx u cs).1.marked
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) y.mem ∧
        y.regs numStates = (H.insertChars idx u cs).1.base.numStates ∧
        y.regs r0 = idx ∧
        y.regs r1 = x.regs r1 + cs.length ∧
        y.regs r2 = 0 ∧
        y.regs r3 = (H.insertChars idx u cs).2 ∧
        (∀ a < inp.trieBase, y.mem a = x.mem a) := by
  obtain ⟨_, hmaxS_le, _, hmul_le, htr_le⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro cs
  induction cs with
  | nil =>
    intro H u x _ _ _ _ hL hM hns hr0 hr2 hr3 _ _
    have hstop : ¬(Cond.lt zero r2).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr2, List.length_nil]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hM, hns, hr0, by simp, hr2, hr3,
      fun _ _ => rfl⟩
  | cons c cs ih =>
    intro H u x hcs hT hnum hu hL hM hns hr0 hr2 hr3 hr1_le hcs_mem
    have hc : c < inp.alphabetSize := hcs c List.mem_cons_self
    have hcs' : ∀ a ∈ cs, a < inp.alphabetSize := fun a ha => hcs a (List.mem_cons_of_mem c ha)
    have hread_c : x.mem (x.regs r1) = c := by
      have h0 := hcs_mem.get 0 (by simp)
      simpa [Block.read] using h0
    have hcs_tail : Block.HoldsList (x.regs r1 + 1) cs x.mem := by
      intro ⟨i, hi⟩
      dsimp only at hi
      have h1 := hcs_mem.get (i + 1) (by simp only [List.length_cons]; omega)
      simpa [Block.read, Nat.add_assoc, Nat.add_comm 1 i] using h1
    have hu_maxS : u < inp.maxS := by simp only [List.length_cons] at hnum; omega
    have hmul_uc := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu_maxS hc
    have htrie_read : x.mem (inp.trieBase + (u * inp.alphabetSize + c)) = H.base.trie u c := by
      rw [← Nat.add_assoc]; exact hM.trie_cell u hu_maxS c hc
    have hcond : (Cond.lt zero r2).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr2, List.length_cons]; omega
    obtain ⟨hT₁, hle₁, hstep_le, _, hv_lt, _, _⟩ := stepChar_spec hT hu hc
    have hs_lt : H.base.numStates < inp.maxS := by simp only [List.length_cons] at hnum; omega
    have hdep_u : H.base.depth u < inp.maxS := by
      have := depth_le_self hT u hu; omega
    -- Execute one body step `hogTrieCharStepCode` (≤ 23 instructions).
    have hstep_exec :
        ∃ x₁, ExecWithin w hogTrieCharStepCode x x₁ 23 ∧
          HOGLayoutInv inp x₁ ∧
          HOGMem inp (H.stepChar idx u c).1 PBFS.init
            (H.stepChar idx u c).1.leafCnt (fun _ => 0) (H.stepChar idx u c).1.marked
            (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) x₁.mem ∧
          x₁.regs numStates = (H.stepChar idx u c).1.base.numStates ∧
          x₁.regs r0 = idx ∧
          x₁.regs r1 = x.regs r1 + 1 ∧
          x₁.regs r2 = cs.length ∧
          x₁.regs r3 = (H.stepChar idx u c).2 ∧
          Block.HoldsList (x.regs r1 + 1) cs x₁.mem ∧
          (∀ a < inp.trieBase, x₁.mem a = x.mem a) := by
      by_cases h0 : H.base.trie u c = 0
      · have hmem_upd := hM.stepChar_new (idx := idx) hu_maxS hc hs_lt h0
        obtain ⟨hstep_fst, hstep_num, hstep_res⟩ := HTrie.stepChar_of_zero (idx := idx) h0
        have hstep_lc : (H.stepChar idx u c).1.leafCnt = H.leafCnt := by rw [hstep_fst]
        have hstep_mk : (H.stepChar idx u c).1.marked = H.marked := by rw [hstep_fst]
        have h43 : inp.depthBase + u ≠ inp.parentBase + H.base.numStates :=
          inp.reg_ne (i := 4) (j := 3) (by decide)
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hu_maxS _⟩
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hs_lt _⟩
        have h41 : inp.depthBase + u ≠ inp.trieBase + (u * inp.alphabetSize + c) :=
          inp.reg_ne (i := 4) (j := 1) (by decide)
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hu_maxS _⟩
            ⟨Nat.le_add_right _ _, by
              change inp.trieBase + (u * inp.alphabetSize + c) <
                inp.trieBase + inp.maxS * inp.alphabetSize; omega⟩
        have hdep_cell : x.mem (inp.depthBase + u) = H.base.depth u := hM.depth_cell u hu_maxS
        obtain ⟨x₁, he₁, hx_ns, hx_r0, hx_r1, hx_r2, hx_r3, hx_mem⟩ :=
          exec_hogTrieCharStepCode_zero hL hns hr0
            (by simpa only [List.length_cons] using hr2) hr3 hread_c (htrie_read.trans h0)
            hdep_cell h43 h41
            (hfit_le (x.regs r1 + 1) (by simp only [List.length_cons] at hr1_le; omega))
            (hfit_le cs.length (by simp only [List.length_cons] at hnum; omega))
            (hfit_le (u * inp.alphabetSize) (by omega))
            (hfit_le (u * inp.alphabetSize + c) (by omega))
            (inp.fits_of_lt_reg hw 2 (Nat.add_le_add_left hmul_uc.le inp.trieBase))
            (inp.fits_of_lt_reg hw 4 (Nat.add_le_add_left hs_lt.le inp.parentBase))
            (inp.fits_of_lt_reg hw 5 (Nat.add_le_add_left hu_maxS.le inp.depthBase))
            (hfit_le (H.base.depth u + 1) (by omega))
            (inp.fits_of_lt_reg hw 5 (Nat.add_le_add_left hs_lt.le inp.depthBase))
            (inp.fits_of_lt_reg hw 6 (Nat.add_le_add_left hs_lt.le inp.patIdxBase))
            (hfit_le (H.base.numStates + 1) (by omega))
        have hlow₁ : ∀ a < inp.trieBase, x₁.mem a = x.mem a := fun a ha => by
          rw [hx_mem,
            Function.update_of_ne (inp.ne_of_lt_trieBase ha 5 (by decide) inp.patIdxBase _),
            Function.update_of_ne (inp.ne_of_lt_trieBase ha 4 (by decide) inp.depthBase _),
            Function.update_of_ne (inp.ne_of_lt_trieBase ha 3 (by decide) inp.parentBase _),
            Function.update_of_ne (inp.ne_of_lt_trieBase ha 1 (by decide) inp.trieBase _)]
        have hcs₁ : Block.HoldsList (x.regs r1 + 1) cs x₁.mem :=
          hcs_tail.frame fun a _ ha2 =>
            hlow₁ a (by simp only [List.length_cons] at hr1_le; omega)
        exact ⟨x₁, he₁, hL.of_preserves he₁ (by decide),
          by rw [hx_mem, hstep_lc, hstep_mk]; exact hmem_upd,
          hx_ns.trans hstep_num.symm, hx_r0, hx_r1, hx_r2, hx_r3.trans hstep_res.symm, hcs₁, hlow₁⟩
      · have hpos : 0 < H.base.trie u c := Nat.pos_of_ne_zero h0
        obtain ⟨hstep_H, hstep_res⟩ := HTrie.stepChar_of_ne_zero (idx := idx) h0
        obtain ⟨x₁, he₁, hx_ns, hx_r0, hx_r1, hx_r2, hx_r3, hx_mem⟩ :=
          exec_hogTrieCharStepCode_pos hL hns hr0
            (by simpa only [List.length_cons] using hr2) hr3 hread_c htrie_read hpos
            (hfit_le (x.regs r1 + 1) (by simp only [List.length_cons] at hr1_le; omega))
            (hfit_le cs.length (by simp only [List.length_cons] at hnum; omega))
            (hfit_le (u * inp.alphabetSize) (by omega))
            (hfit_le (u * inp.alphabetSize + c) (by omega))
            (inp.fits_of_lt_reg hw 2 (Nat.add_le_add_left hmul_uc.le inp.trieBase))
        exact ⟨x₁, he₁, hL.of_preserves he₁ (by decide),
          by rw [hstep_H, hx_mem]; exact hM,
          by rw [hstep_H]; exact hx_ns, hx_r0, hx_r1, hx_r2, hx_r3.trans hstep_res.symm,
          hx_mem ▸ hcs_tail, fun _ _ => congrFun hx_mem _⟩
    obtain ⟨x₁, he₁, hL₁, hM₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hcs₁, hlow₁⟩ := hstep_exec
    have hbase_step : (H.stepChar idx u c).1.base = (H.base.stepChar u c).1 :=
      H.stepChar_base idx u c
    have hres_step : (H.stepChar idx u c).2 = (H.base.stepChar u c).2 := H.stepChar_snd idx u c
    obtain ⟨y, he₂, hLy, hMy, hnsy, hr0y, hr1y, hr2y, hr3y, hlow₂⟩ :=
      ih (H.stepChar idx u c).1 (H.stepChar idx u c).2 x₁ hcs'
        (hbase_step ▸ hT₁)
        (by rw [hbase_step]; simp only [List.length_cons] at hnum; omega)
        (by rw [hbase_step, hres_step]; exact hv_lt)
        hL₁ hM₁ hns₁ hr0₁ hr2₁ hr3₁
        (by rw [hr1₁]; simp only [List.length_cons] at hr1_le; omega)
        (hr1₁ ▸ hcs₁)
    refine ⟨y, (ExecWithin.loop_iter hcond he₁ he₂).mono (by simp only [List.length_cons]; omega),
      hLy, hMy, hnsy, hr0y, ?_, hr2y, hr3y, fun a ha => (hlow₂ a ha).trans (hlow₁ a ha)⟩
    rw [hr1y, hr1₁, List.length_cons]; omega

private theorem exec_hogTriePatLoop (inp : HOGInput) (w : ℕ) (hw : Fits w inp.wordBound) :
    ∀ (ps : List (List ℕ)) (idx : ℕ) (H : HTrie) (x : Data 36),
      idx + ps.length = inp.patterns.length →
      (∀ p ∈ ps, ∀ a ∈ p, a < inp.alphabetSize) →
      TreeInv inp.alphabetSize H.base →
      H.base.numStates + totalLen ps ≤ inp.maxS →
      (∀ u, H.leafCnt u ≤ idx) →
      HOGLayoutInv inp x →
      HOGMem inp H PBFS.init H.leafCnt (fun _ => 0) H.marked (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
      x.regs numStates = H.base.numStates →
      x.regs r0 = idx →
      x.regs r1 + (encodePatterns ps).length = inp.trieBase →
      Block.HoldsList (x.regs r1) (encodePatterns ps) x.mem →
      ∃ y, ExecWithin w (.loop (.lt r0 numPat) hogTriePatStepCode) x y
          (25 * totalLen ps + 20 * ps.length + 2) ∧
        HOGLayoutInv inp y ∧
        HOGMem inp (H.buildFrom idx ps) PBFS.init
          (H.buildFrom idx ps).leafCnt (fun _ => 0) (H.buildFrom idx ps).marked
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) y.mem ∧
        y.regs numStates = (H.buildFrom idx ps).base.numStates := by
  obtain ⟨_, _, hplen_le, _, htr_le⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro ps
  induction ps with
  | nil =>
    intro idx H x hidx _ _ _ _ hL hM hns hr0 _ _
    have hstop : ¬(Cond.lt r0 numPat).Holds x := by
      simp only [Cond.holds_lt, hr0, hL.h_numPat, List.length_nil] at hidx ⊢; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hM, hns⟩
  | cons p ps ih =>
    intro idx H x hidx hps hT hnum hlc_le hL hM hns hr0 hr1_eq hpat_mem
    have hp_val : ∀ a ∈ p, a < inp.alphabetSize := hps p List.mem_cons_self
    have hps_val : ∀ q ∈ ps, ∀ a ∈ q, a < inp.alphabetSize :=
      fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hcond : (Cond.lt r0 numPat).Holds x := by
      simp only [Cond.holds_lt, hr0, hL.h_numPat, List.length_cons] at hidx ⊢; omega
    have hlen_enc :
        (encodePatterns (p :: ps)).length = 1 + p.length + (encodePatterns ps).length := by
      simp only [encodePatterns, List.length_cons, List.length_append]; omega
    have hread_len : x.mem (x.regs r1) = p.length := holdsList_encodePatterns_head hpat_mem
    have hp_holds : Block.HoldsList (x.regs r1 + 1) p x.mem := holdsList_encodePatterns_pat hpat_mem
    have hps_holds : Block.HoldsList (x.regs r1 + 1 + p.length) (encodePatterns ps) x.mem :=
      holdsList_encodePatterns_tail hpat_mem
    obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hmem₁⟩ :
        ∃ x₁, ExecWithin (B := .standard) w (ram[ r2 ← *r1; r1 ← r1 + one; r3 ← #0 ]) x x₁ 3 ∧
          x₁.regs numStates = H.base.numStates ∧ x₁.regs r0 = idx ∧
          x₁.regs r1 = x.regs r1 + 1 ∧ x₁.regs r2 = p.length ∧ x₁.regs r3 = 0 ∧
          x₁.mem = x.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hL.h_one, hns, hr0, hread_len, hfit_le (x.regs r1 + 1) (by omega)]
      exact ⟨by wram_simp [hns], by wram_simp [hr0], by wram_simp, by wram_simp, by wram_simp,
        by wram_simp⟩
    have hL₁ := hL.of_preserves he₁ (by decide)
    obtain ⟨x₂, he₂, hL₂, hM₂, hns₂, hr0₂, hr1₂, hr2₂, hr3₂, hlow₂⟩ :=
      exec_hogTrieCharLoop inp w hw idx
        p H 0 x₁ hp_val hT (by simp only [totalLen_cons] at hnum; omega) hT.one_le
        hL₁ (hmem₁ ▸ hM) hns₁ hr0₁ hr2₁ hr3₁
        (by rw [hr1₁]; omega) (hr1₁ ▸ hmem₁ ▸ hp_holds)
    set res := H.insertChars idx 0 p
    have hbase_ic := H.insertChars_base idx 0 p
    have hT_ic := insertChars_spec p H.base 0 hT hT.one_le hp_val
    have hres_num_le : res.1.base.numStates ≤ H.base.numStates + p.length := by
      rw [hbase_ic.1]; exact hT_ic.2.2.1
    have hres_u_lt : res.2 < res.1.base.numStates := by
      rw [hbase_ic.1, hbase_ic.2]; exact hT_ic.2.2.2.1
    have hres_u_maxS : res.2 < inp.maxS := by
      simp only [totalLen_cons] at hnum; omega
    have hres_lc_eq : res.1.leafCnt = H.leafCnt := H.insertChars_leafCnt idx 0 p
    have hlc_u_le : res.1.leafCnt res.2 ≤ idx := hres_lc_eq ▸ hlc_le res.2
    have hlc_read : x₂.mem (inp.leafCntBase + res.2) = res.1.leafCnt res.2 :=
      hM₂.leafCnt_cell res.2 hres_u_maxS
    have hrc_read : x₂.mem (inp.rCardBase + res.2) = res.1.leafCnt res.2 :=
      hM₂.rCard_cell res.2 hres_u_maxS
    have h98 : inp.rCardBase + res.2 ≠ inp.leafCntBase + res.2 :=
      inp.reg_ne (i := 9) (j := 8) (by decide)
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hres_u_maxS _⟩
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hres_u_maxS _⟩
    obtain ⟨x₃, he₃, hns₃, hr0₃, hr1₃, hmem₃⟩ :
        ∃ x₃, ExecWithin (B := .standard) w (ram[
            r5 ← leafCntBase + r3; r6 ← *r5; r6 ← r6 + one; *r5 ← r6;
            r5 ← rCardBase + r3; r6 ← *r5; r6 ← r6 + one; *r5 ← r6;
            r5 ← markedBase + r3; *r5 ← one; r0 ← r0 + one ]) x₂ x₃ 11 ∧
          x₃.regs numStates = res.1.base.numStates ∧
          x₃.regs r0 = idx + 1 ∧
          x₃.regs r1 = x.regs r1 + 1 + p.length ∧
          x₃.mem = Function.update
            (Function.update
              (Function.update x₂.mem (inp.leafCntBase + res.2) (res.1.leafCnt res.2 + 1))
              (inp.rCardBase + res.2) (res.1.leafCnt res.2 + 1))
            (inp.markedBase + res.2) 1 := by
      refine WP.exists_execWithin ?_
      wram_exec [hL₂.h_one, hL₂.h_leafCntBase, hL₂.h_rCardBase, hL₂.h_markedBase,
        hns₂, hr0₂, hr1₂, hr1₁, hr3₂, hlc_read, hrc_read,
        Data.set_mem_apply, Data.write_mem_of_ne h98,
        inp.fits_of_lt_reg hw 9 (Nat.add_le_add_left hres_u_maxS.le inp.leafCntBase),
        hfit_le (res.1.leafCnt res.2 + 1) (by simp only [List.length_cons] at hidx; omega),
        inp.fits_of_lt_reg hw 10 (Nat.add_le_add_left hres_u_maxS.le inp.rCardBase),
        inp.fits_of_lt_reg hw 13 (Nat.add_le_add_left hres_u_maxS.le inp.markedBase),
        hfit_le (idx + 1) (by simp only [List.length_cons] at hidx; omega)]
      exact ⟨by wram_simp [hns₂], by wram_simp, by wram_simp [hr1₂, hr1₁], by wram_simp⟩
    have hL₃ := hL₂.of_preserves he₃ (by decide)
    have hM₃ : HOGMem inp (H.insertPat idx p) PBFS.init
        (H.insertPat idx p).leafCnt (fun _ => 0) (H.insertPat idx p).marked
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) x₃.mem := by
      rw [hmem₃]; exact hM₂.finishPat hres_u_maxS
    have hps_holds₃ : Block.HoldsList (x₃.regs r1) (encodePatterns ps) x₃.mem := by
      rw [hr1₃]
      refine hps_holds.frame fun a ha1 ha2 => ?_
      rw [hmem₃]
      have ha_lt : a < inp.trieBase := by omega
      rw [Function.update_of_ne (inp.ne_of_lt_trieBase ha_lt 12 (by decide) inp.markedBase _),
        Function.update_of_ne (inp.ne_of_lt_trieBase ha_lt 9 (by decide) inp.rCardBase _),
        Function.update_of_ne (inp.ne_of_lt_trieBase ha_lt 8 (by decide) inp.leafCntBase _)]
      exact (hlow₂ a ha_lt).trans (congrFun hmem₁ a)
    have hT_ip : TreeInv inp.alphabetSize (H.insertPat idx p).base := by
      rw [H.insertPat_base idx p]
      dsimp only [PTrie.insertPat]
      split_ifs with hpos
      · refine { hT_ic.1 with
          term_zero := by
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hT_ic.1.term_zero
          term_oob := fun x hx => by
            have hlt := hT_ic.2.2.2.1
            dsimp only at hx ⊢
            rw [Function.update_of_ne (by omega)]; exact hT_ic.1.term_oob x hx }
      · exact hT_ic.1
    have hnum_ip : (H.insertPat idx p).base.numStates = res.1.base.numStates :=
      H.insertPat_numStates idx p
    have hlc_ip : ∀ u, (H.insertPat idx p).leafCnt u ≤ idx + 1 := by
      intro u
      change Function.update res.1.leafCnt res.2 (res.1.leafCnt res.2 + 1) u ≤ idx + 1
      by_cases hu : u = res.2
      · subst hu; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hu, hres_lc_eq]; have := hlc_le u; omega
    obtain ⟨y, he_tl, hLy, hMy, hnsy⟩ := ih (idx + 1) (H.insertPat idx p) x₃
      (by simp only [List.length_cons] at hidx; omega) hps_val hT_ip
      (by rw [hnum_ip]; simp only [totalLen_cons] at hnum; omega)
      hlc_ip hL₃ hM₃ (hns₃.trans hnum_ip.symm) hr0₃
      (by rw [hr1₃]; omega) hps_holds₃
    exact ⟨y, (ExecWithin.loop_iter hcond (he₁.seq (he₂.seq he₃)) he_tl).mono
      (by simp only [totalLen_cons, List.length_cons]; omega), hLy, hMy, hnsy⟩

/-- Phase 2 execution proof: builds `HTrie.build inp.patterns`, initializes `rCard = leafCnt`
and `marked = H.marked`, and sets `HOGReg.numStates = H.base.numStates`. -/
theorem exec_hogBuildTrie (inp : HOGInput) (w : ℕ) (hv : inp.Valid) (hw : Fits w inp.wordBound)
    (x : Data 36) (hL : HOGLayoutInv inp x)
    (hM : HOGMem inp { HTrie.init with marked := fun _ => 0 } PBFS.init
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem) :
    let H := HTrie.build inp.patterns
    ∃ y, ExecWithin w hogBuildTrieCode x y
        (25 * totalLen inp.patterns + 20 * inp.patterns.length + 6) ∧
      HOGLayoutInv inp y ∧
      HOGMem inp H PBFS.init H.leafCnt (fun _ => 0) H.marked (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) y.mem ∧
      y.regs numStates = H.base.numStates := by
  dsimp only
  obtain ⟨h1_maxS, hmaxS_le, _, _, _⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  obtain ⟨x₀, he₀, hns₀, hr0₀, hr1₀, hmem₀⟩ :
      ∃ x₀, ExecWithin (B := .standard) w
          (ram[ numStates ← #1; *markedBase ← one; r0 ← #0; r1 ← patBase ]) x x₀ 4 ∧
        x₀.regs numStates = 1 ∧ x₀.regs r0 = 0 ∧ x₀.regs r1 = inp.patBase ∧
        x₀.mem = Function.update x.mem (inp.markedBase + 0) 1 := by
    refine WP.exists_execWithin ?_
    wram_exec [hL.h_one, hL.h_markedBase, hL.h_patBase, hfit_le 1 (by omega)]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  have hL₀ := hL.of_preserves he₀ (by decide)
  have hM₀ : HOGMem inp HTrie.init PBFS.init HTrie.init.leafCnt (fun _ => 0) HTrie.init.marked
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) x₀.mem := by
    have hupd := hM.write_marked (u₀ := 0) (v := 1) (by omega)
    rw [hmem₀, HTrie.init_marked_eq]
    exact
      { pats := hupd.pats, trie_cell := hupd.trie_cell, delta_cell := hupd.delta_cell
        parent_cell := hupd.parent_cell, depth_cell := hupd.depth_cell
        patIdx_cell := hupd.patIdx_cell, fail_cell := hupd.fail_cell, queue_cell := hupd.queue_cell
        leafCnt_cell := hupd.leafCnt_cell, rCard_cell := hupd.rCard_cell, up_cell := hupd.up_cell
        marked_cell := hupd.marked_cell, childSum_cell := hupd.childSum_cell
        nearAnc_cell := hupd.nearAnc_cell, nearFail_cell := hupd.nearFail_cell
        hogId_cell := hupd.hogId_cell, hi_zero := hupd.hi_zero }
  have hpat_eq := inp.patBase_add_length_encodePatterns
  have htot_lt := inp.totalLen_lt_maxS
  obtain ⟨y, he₁, hLy, hMy, hnsy⟩ := exec_hogTriePatLoop inp w hw inp.patterns 0 HTrie.init x₀
    (Nat.zero_add _) hv (treeInv_init inp.alphabetSize)
    (by rw [HTrie.init_numStates]; omega)
    (fun _ => le_rfl) hL₀ hM₀ hns₀ hr0₀ (by rw [hr1₀]; exact hpat_eq) (hr1₀ ▸ hM₀.pats)
  exact ⟨y, (he₀.seq he₁).mono (by omega), hLy, hMy, hnsy⟩

/-! ## Phase 3: Breadth-first failure-link and queue construction (`exec_hogBfsBuild`) -/

private theorem bfsTrieSetup (inp : HOGInput) (hv : inp.Valid)
    (H : HTrie) (hH : H = HTrie.build inp.patterns) :
    TreeInv inp.alphabetSize H.base ∧ H.base.numStates ≤ inp.maxS ∧
    (∀ s < H.base.numStates, ∀ a < inp.alphabetSize,
      IsNode inp.patterns (H.base.strOf s ++ [a]) ↔ 0 < H.base.trie s a) ∧
    (∀ u < H.base.numStates, H.base.isTerm u =
      if H.base.strOf u ≠ [] ∧ H.base.strOf u ∈ inp.patterns then 1 else 0) := by
  subst hH
  have hbase : (HTrie.build inp.patterns).base = PTrie.build inp.patterns :=
    HTrie.build_base_eq inp.patterns
  obtain ⟨hT, hT_maxS, _, _, hterm⟩ := hbase ▸ build_trie_spec inp.patterns inp.alphabetSize hv
  exact ⟨hT, hT_maxS, hbase ▸ trie_char_pos_iff inp.patterns inp.alphabetSize hv, hterm⟩

private theorem exec_hogBfsRootLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) :
    let H := HTrie.build inp.patterns
    ∀ (k a : ℕ) (B : PBFS) (x : Data 36),
      a + k = inp.alphabetSize →
      HOGLayoutInv inp x →
      HOGMem inp H B H.leafCnt (fun _ => 0) H.marked (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
      RootLoopInv inp.patterns inp.alphabetSize H.base a B →
      x.regs numStates = H.base.numStates →
      x.regs r0 = 0 →
      x.regs r1 = B.qTail →
      x.regs r4 = a →
      ∃ y, ExecWithin w (.loop (.lt r4 sigma) hogBfsRootStepCode) x y (14 * k + 2) ∧
        HOGLayoutInv inp y ∧
        HOGMem inp H (PBFS.rootLoop H.base k a B) H.leafCnt (fun _ => 0) H.marked (fun _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) y.mem ∧
        y.regs numStates = H.base.numStates ∧
        y.regs r0 = 0 ∧
        y.regs r1 = (PBFS.rootLoop H.base k a B).qTail := by
  dsimp only
  set H := HTrie.build inp.patterns
  obtain ⟨hT, hT_maxS', hchar, hterm⟩ := bfsTrieSetup inp hv H rfl
  obtain ⟨h1_maxS, hmaxS_le, _, _, _⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro k
  induction k with
  | zero =>
    intro a B x hak hL hM _ hns hr0 hr1 hr4
    have hstop : ¬(Cond.lt r4 sigma).Holds x := by
      simp only [Cond.holds_lt, hr4, hL.h_sigma]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hM, hns, hr0, hr1⟩
  | succ k' ih =>
    intro a B x hak hL hM hinv hns hr0 hr1 hr4
    have ha : a < inp.alphabetSize := by omega
    have hcond : (Cond.lt r4 sigma).Holds x := by
      simp only [Cond.holds_lt, hr4, hL.h_sigma]; omega
    have htrie_read : x.mem (inp.trieBase + a) = H.base.trie 0 a := by
      simpa [Nat.zero_mul, Nat.add_zero] using hM.trie_cell 0 (by omega) a ha
    have hqt_lt : B.qTail < H.base.numStates :=
      qTail_lt_numStates hT.one_le (fun i hi => ⟨(hinv.q_bounds i hi).1, (hinv.q_bounds i hi).2.1⟩)
        hinv.q_inj
    have ha1_fit : Fits w (a + 1) := inp.fits_of_le_alphabetSize hw (by omega)
    have ha_mul : a < inp.maxS * inp.alphabetSize := by
      have := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt (show 0 < inp.maxS by omega) ha
      omega
    have hda_fit : Fits w (inp.deltaBase + a) :=
      inp.fits_of_lt_reg hw 3 (Nat.add_le_add_left ha_mul.le inp.deltaBase)
    have hta_fit : Fits w (inp.trieBase + a) :=
      inp.fits_of_lt_reg hw 2 (Nat.add_le_add_left ha_mul.le inp.trieBase)
    set B' := PBFS.rootStep H.base B a
    have hinv' := rootStep_spec hT hchar hterm ha hinv
    have hstep :
        ∃ x₁, ExecWithin w hogBfsRootStepCode x x₁ 12 ∧
          HOGLayoutInv inp x₁ ∧
          HOGMem inp H B' H.leafCnt (fun _ => 0) H.marked (fun _ => 0)
            (fun _ => 0) (fun _ => 0) (fun _ => 0) x₁.mem ∧
          x₁.regs numStates = H.base.numStates ∧
          x₁.regs r0 = 0 ∧ x₁.regs r1 = B'.qTail ∧ x₁.regs r4 = a + 1 := by
      set s := H.base.trie 0 a
      by_cases hs_pos : 0 < s
      · have hs_lt : s < H.base.numStates := hT.trie_lt 0 hT.one_le a ha
        have hB'_qTail : B'.qTail = B.qTail + 1 := by
          dsimp only [B', PBFS.rootStep]
          simp only [show 0 < H.base.trie 0 a from hs_pos, ↓reduceIte]
        obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr4₁, hmem₁⟩ :=
          exec_hogBfsRootStepCode_pos hL hns hr0 hr1 hr4 htrie_read hs_pos hta_fit hda_fit ha1_fit
            (inp.fits_of_lt_reg hw 7 (Nat.add_le_add_left (by omega : s ≤ inp.maxS) inp.failBase))
            (inp.fits_of_lt_reg hw 8 (Nat.add_le_add_left (by omega : B.qTail ≤ inp.maxS)
              inp.queueBase))
            (hfit_le (B.qTail + 1) (by omega))
        have hM₁ := ((hM.write_delta (u₀ := 0) (a₀ := a) (v := s) (by omega) ha).write_fail
          (s := s) (v := 0) (by omega)).write_queue (qt := B.qTail) (v := s) (by omega)
        have hM₁' := hM₁.of_pbfs_eq (B₂ := B')
          (by dsimp only [B', PBFS.rootStep]; simp only [show 0 < H.base.trie 0 a from hs_pos,
              ↓reduceIte]; rfl)
          (by dsimp only [B', PBFS.rootStep]; simp only [show 0 < H.base.trie 0 a from hs_pos,
              ↓reduceIte]; rfl)
          (by dsimp only [B', PBFS.rootStep]; simp only [show 0 < H.base.trie 0 a from hs_pos,
              ↓reduceIte]; rfl)
        exact ⟨x₁, he₁, hL.of_preserves he₁ (by decide), hmem₁ ▸ hM₁', hns₁, hr0₁,
          hr1₁.trans hB'_qTail.symm, hr4₁⟩
      · have hs0 : H.base.trie 0 a = 0 := by omega
        have hB'_qTail : B'.qTail = B.qTail := by
          dsimp only [B', PBFS.rootStep]; simp only [show ¬(0 < H.base.trie 0 a) from hs_pos,
            ↓reduceIte]
        obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr4₁, hmem₁⟩ :=
          exec_hogBfsRootStepCode_zero hL hns hr0 hr1 hr4 (htrie_read.trans hs0)
            hta_fit hda_fit ha1_fit
        have hM₁ :=
          (hM.write_delta (u₀ := 0) (a₀ := a) (v := 0) (by omega) ha).of_pbfs_eq (B₂ := B')
            (by dsimp only [B', PBFS.rootStep]; simp only [show ¬(0 < H.base.trie 0 a) from hs_pos,
                ↓reduceIte])
            (by dsimp only [B', PBFS.rootStep]; simp only [show ¬(0 < H.base.trie 0 a) from hs_pos,
                ↓reduceIte])
            (by dsimp only [B', PBFS.rootStep]; simp only [show ¬(0 < H.base.trie 0 a) from hs_pos,
                ↓reduceIte])
        exact ⟨x₁, he₁, hL.of_preserves he₁ (by decide), hmem₁ ▸ hM₁, hns₁, hr0₁,
          hr1₁.trans hB'_qTail.symm, hr4₁⟩
    obtain ⟨x₁, he₁, hL₁, hM₁, hns₁, hr0₁, hr1₁, hr4₁⟩ := hstep
    obtain ⟨y, he₂, hLy, hMy, hnsy, hr0y, hr1y⟩ :=
      ih (a + 1) B' x₁ (by omega) hL₁ hM₁ hinv' hns₁ hr0₁ hr1₁ hr4₁
    exact ⟨y, (ExecWithin.loop_iter hcond he₁ he₂).mono (by omega), hLy, hMy, hnsy, hr0y, hr1y⟩

private theorem exec_hogBfsInnerLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) (qh r fr : ℕ) :
    let H := HTrie.build inp.patterns
    ∀ (k a : ℕ) (B : PBFS) (x : Data 36),
      a + k = inp.alphabetSize →
      HOGLayoutInv inp x →
      HOGMem inp H B H.leafCnt (fun _ => 0) H.marked (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
      InnerLoopInv inp.patterns inp.alphabetSize H.base qh r fr a B →
      x.regs numStates = H.base.numStates →
      x.regs r0 = B.qHead →
      x.regs r1 = B.qTail →
      x.regs r2 = r →
      x.regs r3 = fr →
      x.regs r4 = a →
      ∃ y, ExecWithin w (.loop (.lt r4 sigma) hogBfsInnerStepCode) x y (23 * k + 2) ∧
        HOGLayoutInv inp y ∧
        HOGMem inp H (PBFS.innerLoop H.base r fr k a B) H.leafCnt (fun _ => 0) H.marked
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) y.mem ∧
        y.regs numStates = H.base.numStates ∧
        y.regs r0 = (PBFS.innerLoop H.base r fr k a B).qHead ∧
        y.regs r1 = (PBFS.innerLoop H.base r fr k a B).qTail := by
  dsimp only
  set H := HTrie.build inp.patterns
  obtain ⟨hT, hT_maxS', hchar, hterm⟩ := bfsTrieSetup inp hv H rfl
  obtain ⟨_, hmaxS_le, _, hmul_le, _⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro k
  induction k with
  | zero =>
    intro a B x hak hL hM _ hns hr0 hr1 _ _ hr4
    have hstop : ¬(Cond.lt r4 sigma).Holds x := by
      simp only [Cond.holds_lt, hr4, hL.h_sigma]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hM, hns, hr0, hr1⟩
  | succ k' ih =>
    intro a B x hak hL hM hinv hns hr0 hr1 hr2 hr3 hr4
    have ha : a < inp.alphabetSize := by omega
    have hcond : (Cond.lt r4 sigma).Holds x := by
      simp only [Cond.holds_lt, hr4, hL.h_sigma]; omega
    have hqh_lt : qh < B.qTail := by have := hinv.qHead_eq; have := hinv.qHead_le; omega
    have hr_lt : r < H.base.numStates := (hinv.r_eq ▸ hinv.q_bounds qh hqh_lt).2
    have hfr_disc : fr ∈ B.disc := Finset.insert_subset_insert _
      (Finset.image_subset_image (Finset.range_subset_range.2 hqh_lt.le)) hinv.fr_mem
    have hfr_lt : fr < H.base.numStates := mem_disc_lt hT.one_le hinv.q_bounds hfr_disc
    have hqt_lt : B.qTail < H.base.numStates :=
      qTail_lt_numStates hT.one_le hinv.q_bounds hinv.q_inj
    have hrm_r := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt (show r < inp.maxS by omega) ha
    have hrm_fr := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
      (show fr < inp.maxS by omega) ha
    have htrie_read : x.mem (inp.trieBase + (r * inp.alphabetSize + a)) = H.base.trie r a := by
      rw [← Nat.add_assoc]; exact hM.trie_cell r (by omega) a ha
    have hdelta_read : x.mem (inp.deltaBase + (fr * inp.alphabetSize + a)) = B.delta fr a := by
      rw [← Nat.add_assoc]; exact hM.delta_cell fr (by omega) a ha
    have ha1_fit : Fits w (a + 1) := inp.fits_of_le_alphabetSize hw (by omega)
    set B' := PBFS.innerStep H.base r fr B a
    have hinv' := innerStep_spec hT hchar hterm ha hinv
    have hstep :
        ∃ x₁, ExecWithin w hogBfsInnerStepCode x x₁ 21 ∧
          HOGLayoutInv inp x₁ ∧
          HOGMem inp H B' H.leafCnt (fun _ => 0) H.marked (fun _ => 0)
            (fun _ => 0) (fun _ => 0) (fun _ => 0) x₁.mem ∧
          x₁.regs numStates = H.base.numStates ∧
          x₁.regs r0 = B'.qHead ∧ x₁.regs r1 = B'.qTail ∧
          x₁.regs r2 = r ∧ x₁.regs r3 = fr ∧ x₁.regs r4 = a + 1 := by
      set s := H.base.trie r a
      by_cases hs_pos : 0 < s
      · have hs_lt : s < H.base.numStates := hT.trie_lt r hr_lt a ha
        have hB'_qh : B'.qHead = B.qHead := by
          dsimp only [B', PBFS.innerStep]
          simp only [show 0 < H.base.trie r a from hs_pos, ↓reduceIte]
        have hB'_qt : B'.qTail = B.qTail + 1 := by
          dsimp only [B', PBFS.innerStep]
          simp only [show 0 < H.base.trie r a from hs_pos, ↓reduceIte]
        obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hr4₁, hmem₁⟩ :=
          exec_hogBfsInnerStepCode_pos hL hns hr0 hr1 hr2 hr3 hr4 htrie_read hdelta_read hs_pos
            ha1_fit
            (hfit_le (r * inp.alphabetSize) (by omega))
            (hfit_le (r * inp.alphabetSize + a) (by omega))
            (inp.fits_of_lt_reg hw 2 (Nat.add_le_add_left hrm_r.le inp.trieBase))
            (hfit_le (fr * inp.alphabetSize) (by omega))
            (hfit_le (fr * inp.alphabetSize + a) (by omega))
            (inp.fits_of_lt_reg hw 3 (Nat.add_le_add_left hrm_fr.le inp.deltaBase))
            (inp.fits_of_lt_reg hw 3 (Nat.add_le_add_left hrm_r.le inp.deltaBase))
            (inp.fits_of_lt_reg hw 7 (Nat.add_le_add_left (by omega : s ≤ inp.maxS) inp.failBase))
            (inp.fits_of_lt_reg hw 8 (Nat.add_le_add_left (by omega : B.qTail ≤ inp.maxS)
              inp.queueBase))
            (hfit_le (B.qTail + 1) (by omega))
        have hM₁ := ((hM.write_delta (u₀ := r) (a₀ := a) (v := s) (by omega) ha).write_fail
          (s := s) (v := B.delta fr a) (by omega)).write_queue (qt := B.qTail) (v := s) (by omega)
        have hM₁' := hM₁.of_pbfs_eq (B₂ := B')
          (by dsimp only [B', PBFS.innerStep]; simp only [show 0 < H.base.trie r a from hs_pos,
              ↓reduceIte]; rfl)
          (by dsimp only [B', PBFS.innerStep]; simp only [show 0 < H.base.trie r a from hs_pos,
              ↓reduceIte]; rfl)
          (by dsimp only [B', PBFS.innerStep]; simp only [show 0 < H.base.trie r a from hs_pos,
              ↓reduceIte]; rfl)
        exact ⟨x₁, he₁, hL.of_preserves he₁ (by decide), hmem₁ ▸ hM₁', hns₁,
          hr0₁.trans hB'_qh.symm, hr1₁.trans hB'_qt.symm, hr2₁, hr3₁, hr4₁⟩
      · have hs0 : H.base.trie r a = 0 := by omega
        have hB'_qh : B'.qHead = B.qHead := by
          dsimp only [B', PBFS.innerStep]; simp only [show ¬(0 < H.base.trie r a) from hs_pos,
            ↓reduceIte]
        have hB'_qt : B'.qTail = B.qTail := by
          dsimp only [B', PBFS.innerStep]; simp only [show ¬(0 < H.base.trie r a) from hs_pos,
            ↓reduceIte]
        obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hr4₁, hmem₁⟩ :=
          exec_hogBfsInnerStepCode_zero hL hns hr0 hr1 hr2 hr3 hr4 (htrie_read.trans hs0)
            hdelta_read ha1_fit
            (hfit_le (r * inp.alphabetSize) (by omega))
            (hfit_le (r * inp.alphabetSize + a) (by omega))
            (inp.fits_of_lt_reg hw 2 (Nat.add_le_add_left hrm_r.le inp.trieBase))
            (hfit_le (fr * inp.alphabetSize) (by omega))
            (hfit_le (fr * inp.alphabetSize + a) (by omega))
            (inp.fits_of_lt_reg hw 3 (Nat.add_le_add_left hrm_fr.le inp.deltaBase))
            (inp.fits_of_lt_reg hw 3 (Nat.add_le_add_left hrm_r.le inp.deltaBase))
        have hM₁ :=
          (hM.write_delta (u₀ := r) (a₀ := a) (v := B.delta fr a) (by omega) ha).of_pbfs_eq
            (B₂ := B')
            (by dsimp only [B', PBFS.innerStep]; simp only [show ¬(0 < H.base.trie r a) from hs_pos,
                ↓reduceIte])
            (by dsimp only [B', PBFS.innerStep]; simp only [show ¬(0 < H.base.trie r a) from hs_pos,
                ↓reduceIte])
            (by dsimp only [B', PBFS.innerStep]; simp only [show ¬(0 < H.base.trie r a) from hs_pos,
                ↓reduceIte])
        exact ⟨x₁, he₁, hL.of_preserves he₁ (by decide), hmem₁ ▸ hM₁, hns₁,
          hr0₁.trans hB'_qh.symm, hr1₁.trans hB'_qt.symm, hr2₁, hr3₁, hr4₁⟩
    obtain ⟨x₁, he₁, hL₁, hM₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hr4₁⟩ := hstep
    obtain ⟨y, he₂, hLy, hMy, hnsy, hr0y, hr1y⟩ :=
      ih (a + 1) B' x₁ (by omega) hL₁ hM₁ hinv' hns₁ hr0₁ hr1₁ hr2₁ hr3₁ hr4₁
    exact ⟨y, (ExecWithin.loop_iter hcond he₁ he₂).mono (by omega), hLy, hMy, hnsy, hr0y, hr1y⟩

private theorem exec_hogBfsOuterLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) :
    let H := HTrie.build inp.patterns
    ∀ (fuel : ℕ) (B : PBFS) (x : Data 36),
      HOGLayoutInv inp x →
      HOGMem inp H B H.leafCnt (fun _ => 0) H.marked (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
      BFSInv inp.patterns inp.alphabetSize H.base B →
      H.base.numStates - B.qHead ≤ fuel →
      x.regs numStates = H.base.numStates →
      x.regs r0 = B.qHead →
      x.regs r1 = B.qTail →
      ∃ y, ExecWithin w (.loop (.lt r0 r1) hogBfsOuterStepCode) x y
          ((23 * inp.alphabetSize + 10) * fuel + 2) ∧
        HOGLayoutInv inp y ∧
        HOGMem inp H (PBFS.outerLoop H.base inp.alphabetSize fuel B) H.leafCnt (fun _ => 0)
          H.marked (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) y.mem ∧
        y.regs numStates = H.base.numStates := by
  dsimp only
  set H := HTrie.build inp.patterns
  obtain ⟨hT, hT_maxS', hchar, hterm⟩ := bfsTrieSetup inp hv H rfl
  obtain ⟨_, hmaxS_le, _, hmul_le, _⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro fuel
  induction fuel with
  | zero =>
    intro B x hL hM hinv hfuel hns hr0 hr1
    have hqt_lt := qTail_lt_numStates hT.one_le hinv.q_bounds hinv.q_inj
    have hstop : ¬(Cond.lt r0 r1).Holds x := by
      simp only [Cond.holds_lt, hr0, hr1]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hM, hns⟩
  | succ fuel' ih =>
    intro B x hL hM hinv hfuel hns hr0 hr1
    dsimp only [PBFS.outerLoop]
    by_cases hlt : B.qHead < B.qTail
    · simp only [hlt, ↓reduceIte]
      have hcond : (Cond.lt r0 r1).Holds x := by simp only [Cond.holds_lt, hr0, hr1]; exact hlt
      set qh := B.qHead
      set r := B.queue qh
      set fr := B.fail r
      have hqt_lt := qTail_lt_numStates hT.one_le hinv.q_bounds hinv.q_inj
      obtain ⟨hr_pos, hr_lt⟩ := hinv.q_bounds qh hlt
      have hq_read : x.mem (inp.queueBase + qh) = r := hM.queue_cell qh (by omega)
      have hf_read : x.mem (inp.failBase + r) = fr := hM.fail_cell r (by omega)
      obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hr4₁, hmem₁⟩ :
          ∃ x₁, ExecWithin (B := .standard) w
              (ram[ r2 ← queueBase + r0; r2 ← *r2; r0 ← r0 + one;
                    r3 ← failBase + r2; r3 ← *r3; r4 ← #0 ]) x x₁ 6 ∧
            x₁.regs numStates = H.base.numStates ∧
            x₁.regs r0 = qh + 1 ∧ x₁.regs r1 = B.qTail ∧
            x₁.regs r2 = r ∧ x₁.regs r3 = fr ∧ x₁.regs r4 = 0 ∧ x₁.mem = x.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [hL.h_one, hL.h_queueBase, hL.h_failBase, hns, hr0, hr1, hq_read, hf_read,
          inp.fits_of_lt_reg hw 8 (Nat.add_le_add_left (by omega : qh ≤ inp.maxS) inp.queueBase),
          hfit_le (qh + 1) (by omega),
          inp.fits_of_lt_reg hw 7 (Nat.add_le_add_left (by omega : r ≤ inp.maxS) inp.failBase)]
        exact ⟨by wram_simp [hns], by wram_simp, by wram_simp [hr1], by wram_simp, by wram_simp,
          by wram_simp, by wram_simp⟩
      have hInner₀ : InnerLoopInv inp.patterns inp.alphabetSize H.base qh r fr 0
          { B with qHead := qh + 1 } := by
        have hfr_spec := hinv.tables.fail_spec r
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 hlt))) hr_pos
        have hfr_exp : fr ∈ B.expAt qh := by
          have hfd := hfr_spec.1
          have hfr_lt := mem_disc_lt hT.one_le hinv.q_bounds hfd
          have hdep : H.base.depth fr < H.base.depth r := by
            rw [hT.depth_eq fr hfr_lt, hT.depth_eq r hr_lt, hfr_spec.2]
            exact length_failure_lt _ (hT.str_ne_nil r hr_pos hr_lt)
          exact hinv.lt_depth_mem_exp fr hfr_lt hlt hdep
        refine
          { qHead_eq := rfl
            qHead_le := Nat.succ_le_of_lt hlt
            r_eq := rfl
            q_bounds := hinv.q_bounds
            q_inj := hinv.q_inj
            disc_iff := fun w hw => by simpa [PBFS.disc, PBFS.expAt] using hinv.disc_iff w hw
            q_mono := hinv.q_mono
            q_depth_ub := fun j hj => hinv.q_depth_ub j hj hlt
            lt_depth_mem_exp := fun v hv hdv => hinv.lt_depth_mem_exp v hv hlt hdv
            le_depth_mem_disc := fun v hv hdv => by
              rcases Nat.eq_zero_or_pos v with rfl | hv_pos
              · exact Finset.mem_insert_self 0 _
              · obtain ⟨u, huv, c, hc, htuc, hstr⟩ := hT.parent_exists v hv_pos hv
                have hdu : H.base.depth u < H.base.depth r := by
                  rw [hT.depth_eq v hv, hstr, List.length_append, List.length_singleton,
                    ← hT.depth_eq u (lt_trans huv hv)] at hdv; omega
                exact (hinv.disc_iff v hv).mpr
                  (Or.inr ⟨u, hinv.lt_depth_mem_exp u (lt_trans huv hv) hlt hdu, c, hc, htuc⟩)
            delta_exp := hinv.delta_spec
            delta_r := fun _ hc => absurd hc (Nat.not_lt_zero _)
            fr_mem := hfr_exp
            fr_str := hfr_spec.2
            tables :=
              { zero_vals := hinv.tables.zero_vals
                fail_spec := hinv.tables.fail_spec
                outHead_spec := hinv.tables.outHead_spec
                outNext_spec := hinv.tables.outNext_spec
                follow_spec := hinv.tables.follow_spec } }
      have hL₁ := hL.of_preserves he₁ (by decide)
      set B₁ : PBFS := { B with qHead := qh + 1 }
      obtain ⟨x₂, he₂, hL₂, hM₂, hns₂, hr0₂, hr1₂⟩ :=
        exec_hogBfsInnerLoop inp w hv hw qh r fr inp.alphabetSize 0 B₁ x₁ (Nat.zero_add _)
          hL₁ (hmem₁ ▸ hM.of_pbfs_eq rfl rfl rfl) hInner₀ hns₁ hr0₁ hr1₁ hr2₁ hr3₁ hr4₁
      obtain ⟨hinv₂, hqh₂⟩ := outerStep_spec hT hchar hterm hinv hlt
      have hfuel' :
          H.base.numStates - (PBFS.innerLoop H.base r fr inp.alphabetSize 0 B₁).qHead ≤ fuel' := by
        rw [hqh₂]; omega
      obtain ⟨y, he_tl, hLy, hMy, hnsy⟩ :=
        ih _ x₂ hL₂ hM₂ hinv₂ hfuel' hns₂ hr0₂ hr1₂
      exact ⟨y, (ExecWithin.loop_iter hcond (he₁.seq he₂) he_tl).mono
        (by rw [Nat.mul_succ]; omega), hLy, hMy, hnsy⟩
    · simp only [hlt, ↓reduceIte]
      have hstop : ¬(Cond.lt r0 r1).Holds x := by simp only [Cond.holds_lt, hr0, hr1]; exact hlt
      exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hM, hns⟩

/-- Phase 3 execution proof: builds `PBFS.build (HTrie.build inp.patterns).base inp.alphabetSize`
in `≤ 37 * inp.maxS * inp.alphabetSize + 10 * inp.maxS + 7` Word-RAM instructions. -/
theorem exec_hogBfsBuild (inp : HOGInput) (w : ℕ) (hv : inp.Valid) (hw : Fits w inp.wordBound)
    (x : Data 36) (hL : HOGLayoutInv inp x) :
    let H := HTrie.build inp.patterns
    HOGMem inp H PBFS.init H.leafCnt (fun _ => 0) H.marked (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
    x.regs numStates = H.base.numStates →
    ∃ y, ExecWithin w hogBfsBuildCode x y
        (37 * inp.maxS * inp.alphabetSize + 10 * inp.maxS + 7) ∧
      HOGLayoutInv inp y ∧
      HOGMem inp H (PBFS.build H.base inp.alphabetSize) H.leafCnt (fun _ => 0) H.marked
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) y.mem ∧
      y.regs numStates = H.base.numStates := by
  dsimp only
  intro hM hns
  set H := HTrie.build inp.patterns
  obtain ⟨hT, hT_maxS', hchar, hterm⟩ := bfsTrieSetup inp hv H rfl
  have h1_maxS : 1 ≤ inp.maxS := inp.one_le_maxS
  obtain ⟨x₀, he₀, hns₀, hr0₀, hr1₀, hr4₀, hmem₀⟩ :
      ∃ x₀, ExecWithin (B := .standard) w (ram[ r0 ← #0; r1 ← #0; r4 ← #0 ]) x x₀ 3 ∧
        x₀.regs numStates = H.base.numStates ∧
        x₀.regs r0 = 0 ∧ x₀.regs r1 = 0 ∧ x₀.regs r4 = 0 ∧ x₀.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hns]
    exact ⟨by wram_simp [hns], by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  have hL₀ := hL.of_preserves he₀ (by decide)
  obtain ⟨x₁, he₁, hL₁, hM₁, hns₁, hr0₁, hr1₁⟩ :=
    exec_hogBfsRootLoop inp w hv hw inp.alphabetSize 0 PBFS.init x₀ (Nat.zero_add _)
      hL₀ (hmem₀ ▸ hM) (rootLoopInv_init hT) hns₀ hr0₀ hr1₀ hr4₀
  obtain ⟨hBFS₀, hqh₀⟩ := bfsInv_rootLoop hT hchar hterm
  obtain ⟨y, he₂, hLy, hMy, hnsy⟩ :=
    exec_hogBfsOuterLoop inp w hv hw H.base.numStates _ x₁ hL₁ hM₁ hBFS₀ (Nat.sub_le _ _)
      hns₁ (hr0₁.trans hqh₀.symm) hr1₁
  have hcost : 3 + (14 * inp.alphabetSize + 2) +
      ((23 * inp.alphabetSize + 10) * H.base.numStates + 2) ≤
      37 * inp.maxS * inp.alphabetSize + 10 * inp.maxS + 7 := by
    have hmul1 : inp.alphabetSize * H.base.numStates ≤ inp.alphabetSize * inp.maxS :=
      Nat.mul_le_mul_left inp.alphabetSize hT_maxS'
    have hmul2 : inp.alphabetSize * 1 ≤ inp.alphabetSize * inp.maxS :=
      Nat.mul_le_mul_left inp.alphabetSize h1_maxS
    nlinarith
  exact ⟨y, ((he₀.seq he₁).seq he₂).mono hcost, hLy, hMy, hnsy⟩

end Papers.arxiv_2102_12824


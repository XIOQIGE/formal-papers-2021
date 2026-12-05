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

import CslibFrontier.Algorithms.Lean.KMP.Search
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Word-RAM Verification of Phase 4 (`|R(u)|` and KMP `up(u)`)

Machine-checked Word-RAM execution proofs for Phase 4 of `buildHOGCode`:

* **Phase 4a** (`exec_hogComputeRCard`): bottom-up subtree accumulation sweep followed by
  `leafCnt` subtraction, setting `rCard[u] = |R(S(u))|` for every `u < numStates` in
  `≤ 22 * maxS + 8` instructions.
* **Phase 4b** (`exec_hogComputeUp`): per-pattern `pnode` fill, amortized linear-time KMP
  border-array construction (with potential `10 * k`), and Equation (3) (`main.tex:245`)
  assignment setting `up[u] = stateUp P T u` for every `0 < u < numStates` in
  `≤ 58 * ‖P‖ + 24 * |P| + 6` instructions.

## Main results

* `Papers.«arxiv-2102.12824».exec_hogComputeRCard`
* `Papers.«arxiv-2102.12824».exec_hogComputeUp`
-/

public section

namespace Papers.arxiv_2102_12824

open Cslib.WordRAM
open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.Algorithms.Lean.KMP
open Cslib.Algorithms.WordRAM.AhoCorasick
open HOGReg

/-! ## Phase 4a: Bottom-up `|R(u)|` computation (`exec_hogComputeRCard`) -/

private theorem sum_leafCnt_eq (P : List (List ℕ)) (σ : ℕ)
    (hvalid : ∀ p ∈ P, ∀ a ∈ p, a < σ) :
    let H := HTrie.build P
    ∑ u ∈ Finset.range H.base.numStates, H.leafCnt u = P.length := by
  set H := HTrie.build P
  have hbase : H.base = PTrie.build P := HTrie.build_base_eq P
  obtain ⟨hT, _, _, hcomp, _⟩ := hbase ▸ build_trie_spec P σ hvalid
  have hE := HTrie.build_spec P σ hvalid
  classical
  have hend : ∀ i : Fin P.length, ∃ s < H.base.numStates, H.base.strOf s = P[i] := fun i =>
    hcomp P[i] (isNode_of_mem (List.getElem_mem _))
  let f : Fin P.length → ℕ := fun i => (hend i).choose
  have hf_lt : ∀ i, f i < H.base.numStates := fun i => (hend i).choose_spec.1
  have hf_str : ∀ i, H.base.strOf (f i) = P[i] := fun i => (hend i).choose_spec.2
  calc
    ∑ u ∈ Finset.range H.base.numStates, H.leafCnt u
      = ∑ u ∈ Finset.range H.base.numStates,
          (Finset.univ.filter fun i : Fin P.length => f i = u).card := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_lt : u < H.base.numStates := Finset.mem_range.mp hu
        rw [hE.leafCnt_spec u hu_lt]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => hT.str_inj _ (hf_lt i) u hu_lt ((hf_str i).trans h),
          fun h => by rw [← hf_str i, h]⟩
    _ = (Finset.univ : Finset (Fin P.length)).card := by
        rw [Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_range.mpr (hf_lt i)]
    _ = P.length := by simp

private theorem exec_hogSubPassLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    ∀ (k : ℕ) (sub : ℕ → ℕ) (x : Data 36),
      k < H.base.numStates →
      ∑ v ∈ Finset.range (k + 1), sub v ≤ inp.patterns.length →
      HOGLayoutInv inp x →
      HOGMem inp H B sub (fun _ => 0) H.marked (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
      x.regs numStates = H.base.numStates →
      x.regs r0 = k →
      ∃ y, ExecWithin w (.loop (.lt zero r0) hogSubPassStepCode) x y (11 * k + 2) ∧
        HOGLayoutInv inp y ∧
        HOGMem inp H B (subPass H.parent k sub) (fun _ => 0) H.marked (fun _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) y.mem ∧
        y.regs numStates = H.base.numStates := by
  dsimp only
  set H := HTrie.build inp.patterns
  set B := PBFS.build H.base inp.alphabetSize
  have hbase : H.base = PTrie.build inp.patterns := HTrie.build_base_eq inp.patterns
  obtain ⟨_, hT_maxS, _, _, _⟩ := hbase ▸ build_trie_spec inp.patterns inp.alphabetSize hv
  have hT_maxS' : H.base.numStates ≤ inp.maxS := hT_maxS
  have hE := HTrie.build_spec inp.patterns inp.alphabetSize hv
  obtain ⟨_, hmaxS_le, hplen_le, _, _⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro k
  induction k with
  | zero =>
    intro sub x _ _ hL hM hns hr0
    have hstop : ¬(Cond.lt zero r0).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr0]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hM, hns⟩
  | succ k' ih =>
    intro sub x hk hsum hL hM hns hr0
    have hcond : (Cond.lt zero r0).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr0]; omega
    set p := H.parent (k' + 1)
    have hp_lt : p < k' + 1 := (hE.parent_spec (k' + 1) (Nat.succ_pos k') hk).1
    have hpar_read : x.mem (inp.parentBase + (k' + 1)) = p := hM.parent_cell (k' + 1) (by omega)
    have hrc_k : x.mem (inp.rCardBase + (k' + 1)) = sub (k' + 1) :=
      hM.rCard_cell (k' + 1) (by omega)
    have hrc_p : x.mem (inp.rCardBase + p) = sub p := hM.rCard_cell p (by omega)
    have hsum_split : ∑ v ∈ Finset.range (k' + 1 + 1), sub v =
        (∑ v ∈ Finset.range (k' + 1), sub v) + sub (k' + 1) := Finset.sum_range_succ _ _
    have hp_mem : p ∈ Finset.range (k' + 1) := Finset.mem_range.mpr hp_lt
    have hsub_p_le : sub p ≤ ∑ v ∈ Finset.range (k' + 1), sub v :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp_mem
    have hadd_le : sub p + sub (k' + 1) ≤ inp.patterns.length := by omega
    obtain ⟨x₁, he₁, hns₁, hr0₁, hmem₁⟩ :=
      exec_hogSubPassStepCode hL hns hr0 hpar_read hrc_k hrc_p
        (inp.fits_of_lt_reg hw 4
          (Nat.add_le_add_left (by omega : k' + 1 ≤ inp.maxS) inp.parentBase))
        (inp.fits_of_lt_reg hw 10
          (Nat.add_le_add_left (by omega : k' + 1 ≤ inp.maxS) inp.rCardBase))
        (inp.fits_of_lt_reg hw 10 (Nat.add_le_add_left (by omega : p ≤ inp.maxS) inp.rCardBase))
        (hfit_le (sub p + sub (k' + 1)) (by omega))
        (hfit_le k' (by omega))
    set sub' := Function.update sub p (sub p + sub (k' + 1))
    have hsum' : ∑ v ∈ Finset.range (k' + 1), sub' v ≤ inp.patterns.length := by
      have hupd : ∑ v ∈ Finset.range (k' + 1), sub' v =
          (∑ v ∈ Finset.range (k' + 1), sub v) + sub (k' + 1) := by
        rw [← Finset.add_sum_erase _ _ hp_mem, ← Finset.add_sum_erase _ sub hp_mem]
        have hself : sub' p = sub p + sub (k' + 1) := Function.update_self _ _ _
        have herase : ∑ v ∈ (Finset.range (k' + 1)).erase p, sub' v =
            ∑ v ∈ (Finset.range (k' + 1)).erase p, sub v :=
          Finset.sum_congr rfl fun v hv => Function.update_of_ne (Finset.ne_of_mem_erase hv) _ _
        rw [hself, herase]; omega
      omega
    have hL₁ := hL.of_preserves he₁ (by decide)
    have hM₁ := hmem₁ ▸ hM.write_rCard (u₀ := p) (v := sub p + sub (k' + 1)) (by omega)
    obtain ⟨y, he₂, hLy, hMy, hnsy⟩ := ih sub' x₁ (by omega) hsum' hL₁ hM₁ hns₁ hr0₁
    exact ⟨y, (ExecWithin.loop_iter hcond he₁ he₂).mono (by omega), hLy, hMy, hnsy⟩

private theorem exec_hogSubLeafLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    let sub := subPass H.parent (H.base.numStates - 1) H.leafCnt
    ∀ (rem u : ℕ) (rc : ℕ → ℕ) (x : Data 36),
      u + rem = H.base.numStates →
      (∀ v < u, rc v = rCardModel H v) →
      (∀ v, u ≤ v → v < H.base.numStates → rc v = sub v) →
      HOGLayoutInv inp x →
      HOGMem inp H B rc (fun _ => 0) H.marked (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
      x.regs numStates = H.base.numStates →
      x.regs r0 = u →
      ∃ y, ExecWithin w (.loop (.lt r0 numStates) hogSubLeafStepCode) x y (9 * rem + 2) ∧
        HOGLayoutInv inp y ∧
        ∃ rc', (∀ v < H.base.numStates, rc' v = rCardModel H v) ∧
          HOGMem inp H B rc' (fun _ => 0) H.marked (fun _ => 0)
            (fun _ => 0) (fun _ => 0) (fun _ => 0) y.mem ∧
          y.regs numStates = H.base.numStates := by
  dsimp only
  set H := HTrie.build inp.patterns
  set B := PBFS.build H.base inp.alphabetSize
  set sub := subPass H.parent (H.base.numStates - 1) H.leafCnt
  have hbase : H.base = PTrie.build inp.patterns := HTrie.build_base_eq inp.patterns
  obtain ⟨_, hT_maxS, _, _, _⟩ := hbase ▸ build_trie_spec inp.patterns inp.alphabetSize hv
  have hT_maxS' : H.base.numStates ≤ inp.maxS := hT_maxS
  obtain ⟨_, hrc_spec⟩ := rCardModel_spec inp.patterns inp.alphabetSize hv
  obtain ⟨_, hmaxS_le, hplen_le, _, _⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro rem
  induction rem with
  | zero =>
    intro u rc x hsum hlt _ hL hM hns hr0
    have hstop : ¬(Cond.lt r0 numStates).Holds x := by
      simp only [Cond.holds_lt, hr0, hns]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, rc, fun v hv => hlt v (by omega),
      hM, hns⟩
  | succ rem' ih =>
    intro u rc x hsum hlt hge hL hM hns hr0
    have hu_lt : u < H.base.numStates := by omega
    have hcond : (Cond.lt r0 numStates).Holds x := by
      simp only [Cond.holds_lt, hr0, hns]; exact hu_lt
    have hrc_read : x.mem (inp.rCardBase + u) = sub u :=
      (hM.rCard_cell u (by omega)).trans (hge u le_rfl hu_lt)
    have hlc_read : x.mem (inp.leafCntBase + u) = H.leafCnt u := hM.leafCnt_cell u (by omega)
    obtain ⟨hlc_le, hsub_le, _⟩ := hrc_spec u hu_lt
    have hsub_le' : sub u ≤ inp.patterns.length := hsub_le
    obtain ⟨x₁, he₁, hns₁, hr0₁, hmem₁⟩ :=
      exec_hogSubLeafStepCode hL hns hr0 hrc_read hlc_read
        (inp.fits_of_lt_reg hw 10 (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.rCardBase))
        (inp.fits_of_lt_reg hw 9 (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.leafCntBase))
        (hfit_le (sub u - H.leafCnt u) (by omega))
        (hfit_le (u + 1) (by omega))
    have hL₁ := hL.of_preserves he₁ (by decide)
    have hM₁ := hmem₁ ▸ hM.write_rCard (u₀ := u) (v := sub u - H.leafCnt u) (by omega)
    obtain ⟨y, he₂, hLy, rc', hrc', hMy, hnsy⟩ := ih (u + 1)
      (Function.update rc u (sub u - H.leafCnt u)) x₁ (by omega)
      (fun v hv => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | rfl
        · rw [Function.update_of_ne hvlt.ne]; exact hlt v hvlt
        · rw [Function.update_self]; rfl)
      (fun v hv1 hv2 => by
        rw [Function.update_of_ne (by omega : v ≠ u)]; exact hge v (by omega) hv2)
      hL₁ hM₁ hns₁ hr0₁
    exact ⟨y, (ExecWithin.loop_iter hcond he₁ he₂).mono (by omega), hLy, rc', hrc', hMy, hnsy⟩

/-- Phase 4a execution proof: computes `|R(S(u))|` for every trie state `u < numStates` in
`≤ 20 * inp.maxS + 8` Word-RAM instructions. -/
theorem exec_hogComputeRCard (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) (x : Data 36) (hL : HOGLayoutInv inp x) :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    HOGMem inp H B H.leafCnt (fun _ => 0) H.marked (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
    x.regs numStates = H.base.numStates →
    ∃ y, ExecWithin w hogComputeRCardCode x y (20 * inp.maxS + 8) ∧
      HOGLayoutInv inp y ∧
      ∃ rCard,
        (∀ u < H.base.numStates, rCard u = (properPrefixSet inp.patterns (H.base.strOf u)).card) ∧
        HOGMem inp H B rCard (fun _ => 0) H.marked (fun _ => 0)
          (fun _ => 0) (fun _ => 0) (fun _ => 0) y.mem ∧
        y.regs numStates = H.base.numStates := by
  dsimp only
  intro hM hns
  set H := HTrie.build inp.patterns
  set B := PBFS.build H.base inp.alphabetSize
  have hbase : H.base = PTrie.build inp.patterns := HTrie.build_base_eq inp.patterns
  obtain ⟨hT, hT_maxS, _, _, _⟩ := hbase ▸ build_trie_spec inp.patterns inp.alphabetSize hv
  have hT_maxS' : H.base.numStates ≤ inp.maxS := hT_maxS
  obtain ⟨_, hrc_spec⟩ := rCardModel_spec inp.patterns inp.alphabetSize hv
  obtain ⟨_, hmaxS_le, _, _, _⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  have hsum_lc :
      ∑ v ∈ Finset.range (H.base.numStates - 1 + 1), H.leafCnt v ≤ inp.patterns.length := by
    have h1 := hT.one_le
    rw [Nat.sub_add_cancel h1]
    exact (sum_leafCnt_eq inp.patterns inp.alphabetSize hv).le
  obtain ⟨x₀, he₀, hns₀, hr0₀, hmem₀⟩ :
      ∃ x₀, ExecWithin (B := .standard) w (ram[ r0 ← numStates - one ]) x x₀ 1 ∧
        x₀.regs numStates = H.base.numStates ∧ x₀.regs r0 = H.base.numStates - 1 ∧
        x₀.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hL.h_one, hns, hT.one_le, hfit_le (H.base.numStates - 1) (by omega)]
    exact ⟨by wram_simp [hns], by wram_simp, by wram_simp⟩
  have hL₀ := hL.of_preserves he₀ (by decide)
  obtain ⟨x₁, he₁, hL₁, hM₁, hns₁⟩ := exec_hogSubPassLoop inp w hv hw (H.base.numStates - 1)
    H.leafCnt x₀ (Nat.sub_lt hT.one_le Nat.one_pos)
    hsum_lc hL₀ (hmem₀ ▸ hM) hns₀ hr0₀
  obtain ⟨x₂, he₂, hns₂, hr0₂, hmem₂⟩ :
      ∃ x₂, ExecWithin (B := .standard) w (ram[ r0 ← #0 ]) x₁ x₂ 1 ∧
        x₂.regs numStates = H.base.numStates ∧ x₂.regs r0 = 0 ∧ x₂.mem = x₁.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hns₁]
    exact ⟨by wram_simp [hns₁]; rfl, by wram_simp, by wram_simp⟩
  have hL₂ := hL₁.of_preserves he₂ (by decide)
  obtain ⟨y, he₃, hLy, rc', hrc', hMy, hnsy⟩ := exec_hogSubLeafLoop inp w hv hw H.base.numStates 0
    _ x₂ (Nat.zero_add _) (fun _ hv => absurd hv (Nat.not_lt_zero _)) (fun _ _ _ => rfl)
    hL₂ (hmem₂ ▸ hM₁) hns₂ hr0₂
  have hcost : (1 + (11 * (H.base.numStates - 1) + 2)) + (1 + (9 * H.base.numStates + 2)) ≤
      20 * inp.maxS + 8 := by omega
  refine ⟨y, ((he₀.seq he₁).seq (he₂.seq he₃)).mono hcost, hLy, rc', fun u hu => ?_, hMy, hnsy⟩
  exact (hrc' u hu).trans (hrc_spec u hu).2.2

/-! ## Phase 4b: KMP border arrays and `up(u)` (`exec_hogComputeUp`) -/

private theorem length_le_totalLen_of_mem {p : List ℕ} :
    ∀ {P : List (List ℕ)}, p ∈ P → p.length ≤ totalLen P
  | [], h => absurd h List.not_mem_nil
  | q :: qs, h => by
    rcases List.mem_cons.mp h with rfl | hq
    · simp only [totalLen_cons]; omega
    · simp only [totalLen_cons]; have := length_le_totalLen_of_mem hq; omega

private abbrev Phase4bMem (inp : HOGInput) (rCard up : ℕ → ℕ) (mem : ℕ → ℕ) : Prop :=
  let H := HTrie.build inp.patterns
  HOGMem inp H (PBFS.build H.base inp.alphabetSize) rCard up H.marked
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) mem

private structure Phase4bCtx (inp : HOGInput) (rCard up : ℕ → ℕ) (p : List ℕ) (x : Data 36) :
    Prop where
  hL : HOGLayoutInv inp x
  hM : Phase4bMem inp rCard up x.mem
  hns : x.regs numStates = (HTrie.build inp.patterns).base.numStates
  hr0 : x.regs r0 < inp.patterns.length
  hr1 : x.regs r1 + p.length ≤ inp.trieBase
  hr2 : x.regs r2 = p.length

private theorem exec_hogFillPnodeLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) {rCard up : ℕ → ℕ} {p : List ℕ} (hp : p ∈ inp.patterns) :
    let H := HTrie.build inp.patterns
    ∀ (rem l u : ℕ) (pnode : ℕ → ℕ) (x : Data 36),
      l + rem = p.length →
      u < H.base.numStates →
      H.base.strOf u = p.take l →
      (∀ j ≤ l, pnode j < H.base.numStates ∧ H.base.strOf (pnode j) = p.take j) →
      (∀ j ≤ l, x.mem (inp.pnodeBase + j) = pnode j) →
      Phase4bCtx inp rCard up p x →
      x.regs r3 = l →
      x.regs r4 = u →
      Block.HoldsList (x.regs r1) p x.mem →
      ∃ y, ExecWithin w (.loop (.lt r3 r2) hogFillPnodeStepCode) x y (12 * rem + 2) ∧
        HOGLayoutInv inp y ∧
        Phase4bMem inp rCard up y.mem ∧
        y.regs numStates = H.base.numStates ∧
        y.regs r0 = x.regs r0 ∧ y.regs r1 = x.regs r1 ∧ y.regs r2 = p.length ∧
        (∀ a < inp.trieBase, y.mem a = x.mem a) ∧
        ∃ pnode' : ℕ → ℕ,
          (∀ j ≤ p.length, pnode' j < H.base.numStates ∧ H.base.strOf (pnode' j) = p.take j) ∧
          (∀ j ≤ p.length, y.mem (inp.pnodeBase + j) = pnode' j) := by
  dsimp only [Phase4bMem]
  set H := HTrie.build inp.patterns
  set B := PBFS.build H.base inp.alphabetSize
  have hbase : H.base = PTrie.build inp.patterns := HTrie.build_base_eq inp.patterns
  obtain ⟨hT, hT_maxS, _, hcomp, _⟩ := hbase ▸ build_trie_spec inp.patterns inp.alphabetSize hv
  have hT_maxS' : H.base.numStates ≤ inp.maxS := hT_maxS
  have hchar := hbase ▸ trie_char_pos_iff inp.patterns inp.alphabetSize hv
  obtain ⟨_, hmaxS_le, _, hmul_le, htr_le⟩ := inp.basic_bounds
  have htot_lt := inp.totalLen_lt_maxS
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  have hp_len_le : p.length ≤ totalLen inp.patterns := length_le_totalLen_of_mem hp
  intro rem
  induction rem with
  | zero =>
    intro l u pnode x hsum _ _ hpn hpn_m ⟨hL, hM, hns, _, _, hr2⟩ hr3 _ _
    obtain rfl : l = p.length := by omega
    have hstop : ¬(Cond.lt r3 r2).Holds x := by simp only [Cond.holds_lt, hr3, hr2]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hM, hns, rfl, rfl, hr2,
      fun _ _ => rfl, pnode, hpn, hpn_m⟩
  | succ rem' ih =>
    intro l u pnode x hsum hu hstr hpn hpn_m ⟨hL, hM, hns, hr0, hr1, hr2⟩ hr3 hr4 hp_m
    have hl : l < p.length := by omega
    have hcond : (Cond.lt r3 r2).Holds x := by simp only [Cond.holds_lt, hr3, hr2]; exact hl
    set c := p[l]'hl
    have hc : c < inp.alphabetSize := hv p hp c (List.getElem_mem _)
    have hread_c : x.mem (x.regs r1 + l) = c := hp_m.get l hl
    have hmul_uc :=
      Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt (show u < inp.maxS by omega) hc
    have htrie_read : x.mem (inp.trieBase + (u * inp.alphabetSize + c)) = H.base.trie u c := by
      rw [← Nat.add_assoc]; exact hM.trie_cell u (by omega) c hc
    set u' := H.base.trie u c
    have hnode_next : IsNode inp.patterns (H.base.strOf u ++ [c]) := by
      dsimp only [c]
      rw [hstr, List.take_concat_get' p l hl]
      exact isNode_take hp (l + 1)
    have hu'_pos : 0 < u' := (hchar u hu c hc).mp hnode_next
    have hu'_lt : u' < H.base.numStates := hT.trie_lt u hu c hc
    have hu'_str : H.base.strOf u' = p.take (l + 1) := by
      obtain ⟨_, hs⟩ := (hT.trie_spec u hu c hc).resolve_left hu'_pos.ne'
      dsimp only [c] at hs
      rw [hs, hstr, List.take_concat_get' p l hl]
    have hl1_lt : l + 1 < inp.maxS := by omega
    obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hr4₁, hmem₁⟩ :=
      exec_hogFillPnodeStepCode hL hns hr2 hr3 hr4 hread_c htrie_read
        (hfit_le (x.regs r1 + l) (by omega))
        (hfit_le (u * inp.alphabetSize) (by omega))
        (hfit_le (u * inp.alphabetSize + c) (by omega))
        (inp.fits_of_lt_reg hw 2 (Nat.add_le_add_left hmul_uc.le inp.trieBase))
        (hfit_le (l + 1) (by omega))
        (inp.fits_of_lt_reg hw 12 (by
          change inp.pnodeBase + (l + 1) ≤ inp.pnodeBase + inp.maxS + inp.maxS; omega))
    have hL₁ := hL.of_preserves he₁ (by decide)
    have hM₁ := hmem₁ ▸ hM.write_scratch (a := inp.pnodeBase + (l + 1)) (v := u')
      (Or.inl ⟨Nat.le_add_right _ _, by
        change inp.pnodeBase + (l + 1) < inp.pnodeBase + inp.maxS + inp.maxS; omega⟩)
    have hlow₁ : ∀ a < inp.trieBase, x₁.mem a = x.mem a := fun a ha => by
      rw [hmem₁]; exact Function.update_of_ne (inp.ne_of_lt_trieBase ha 11 (by decide)
        inp.pnodeBase _) _ _
    set pnode₁ := Function.update pnode (l + 1) u'
    have hpn₁ : ∀ j ≤ l + 1, pnode₁ j < H.base.numStates ∧ H.base.strOf (pnode₁ j) = p.take j := by
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · rw [show pnode₁ j = pnode j from Function.update_of_ne hlt.ne _ _]
        exact hpn j (Nat.le_of_lt_succ hlt)
      · rw [show pnode₁ (l + 1) = u' from Function.update_self _ _ _]
        exact ⟨hu'_lt, hu'_str⟩
    have hpn_m₁ : ∀ j ≤ l + 1, x₁.mem (inp.pnodeBase + j) = pnode₁ j := by
      intro j hj
      rw [hmem₁]
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · rw [Function.update_of_ne (by omega), show pnode₁ j = pnode j from
          Function.update_of_ne hlt.ne _ _]
        exact hpn_m j (Nat.le_of_lt_succ hlt)
      · rw [Function.update_self, show pnode₁ (l + 1) = u' from Function.update_self _ _ _]
    have hp_m₁ : Block.HoldsList (x₁.regs r1) p x₁.mem := by
      rw [hr1₁]
      exact hp_m.frame fun a _ ha2 => hlow₁ a (by omega)
    obtain ⟨y, he₂, hLy, hMy, hnsy, hr0y, hr1y, hr2y, hlow₂, pnode', hpn', hpn_m'⟩ :=
      ih (l + 1) u' pnode₁ x₁ (by omega) hu'_lt hu'_str hpn₁ hpn_m₁
        ⟨hL₁, hM₁, hns₁, hr0₁.symm ▸ hr0, hr1₁.symm ▸ hr1, hr2₁⟩ hr3₁ hr4₁ hp_m₁
    exact ⟨y, (ExecWithin.loop_iter hcond he₁ he₂).mono (by omega), hLy, hMy, hnsy,
      hr0y.trans hr0₁, hr1y.trans hr1₁, hr2y,
      fun a ha => (hlow₂ a ha).trans (hlow₁ a ha), pnode', hpn', hpn_m'⟩

/-- Amortized KMP fallback loop in Phase 4b (`hogKmpFallbackBody`) with potential `10 * k`. -/
private theorem exec_hogKmpFallback (inp : HOGInput) (w : ℕ) (hw : Fits w inp.wordBound)
    (p : List ℕ) (pi : Array ℕ) (hdec : IsDecreasingTable pi) (k : ℕ) :
    ∀ (x : Data 36),
      HOGLayoutInv inp x →
      x.regs r6 = 1 →
      x.regs r4 = k →
      k < p.length →
      k ≤ pi.size →
      x.regs r1 + p.length ≤ inp.trieBase →
      pi.size ≤ inp.maxS →
      Block.HoldsList (x.regs r1) p x.mem →
      Block.HoldsList inp.borderBase pi.toList x.mem →
      ∃ y T, ExecWithin w (.loop (.lt zero r6) hogKmpFallbackBody) x y T ∧
        T + 10 * y.regs r4 ≤ 10 * k + 9 ∧
        ∃ hk' : y.regs r4 < p.length,
          (if p[y.regs r4]'hk' = x.regs r5 then y.regs r4 + 1 else 0) =
            advance p.toArray pi k (x.regs r5) ∧
          y.mem = x.mem ∧
          (∀ reg : Fin 36, reg ≠ r4 → reg ≠ r6 → reg ≠ r7 → y.regs reg = x.regs reg) := by
  obtain ⟨_, hmaxS_le, _, _, htr_le⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hL hr6 hr4 hk_lt hk_pi hr1_le hpi_le hpat hpi
    have hcond : (Cond.lt zero r6).Holds x := by simp only [Cond.holds_lt, hL.h_zero, hr6]; omega
    have hsz : p.toArray.size = p.length := List.size_toArray
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨x₁, he₁, hr4₁, hr6₁, hmem₁, hfr₁⟩ := exec_hogKmpFallbackBody_zero hL hr4
      have hstop : ¬(Cond.lt zero r6).Holds x₁ := by
        simp only [Cond.holds_lt, hfr₁ zero (by decide) (by decide) (by decide), hL.h_zero, hr6₁]
        omega
      refine ⟨x₁, 7, ExecWithin.loop_once hcond he₁ hstop, by rw [hr4₁]; omega,
        by rw [hr4₁]; exact hk_lt, ?_, hmem₁, hfr₁⟩
      simp only [hr4₁]
      rw [advance.eq_1]
      have hk_arr : 0 < p.toArray.size := by omega
      have hget : p.toArray[0]'hk_arr = p[0]'hk_lt := List.getElem_toArray _
      simp only [hk_arr, ↓reduceDIte, hget, ↓reduceIte]
    · have hk_pos : 0 < k := by omega
      have hread_p : x.mem (x.regs r1 + k) = p[k]'hk_lt := hpat.get k hk_lt
      have hk_arr : k < p.toArray.size := by omega
      have hget_arr : p.toArray[k]'hk_arr = p[k]'hk_lt := List.getElem_toArray _
      by_cases hmatch : p[k]'hk_lt = x.regs r5
      · obtain ⟨x₁, he₁, hr4₁, hr6₁, hmem₁, hfr₁⟩ :=
          exec_hogKmpFallbackBody_match hL hr4 hk_pos hread_p hmatch
            (hfit_le (x.regs r1 + k) (by omega))
        have hstop : ¬(Cond.lt zero r6).Holds x₁ := by
          simp only [Cond.holds_lt, hfr₁ zero (by decide) (by decide) (by decide), hL.h_zero, hr6₁]
          omega
        refine ⟨x₁, 9, ExecWithin.loop_once hcond he₁ hstop, by rw [hr4₁]; omega,
          by rw [hr4₁]; exact hk_lt, ?_, hmem₁, hfr₁⟩
        simp only [hr4₁, hmatch, ↓reduceIte]
        rw [advance.eq_1]
        simp only [hk_arr, ↓reduceDIte, hget_arr, hmatch, ↓reduceIte]
      · have hpi_idx : k - 1 < pi.size := by omega
        have hpi_list : k - 1 < pi.toList.length := by
          simpa only [Array.length_toList] using hpi_idx
        have hread_pi : x.mem (inp.borderBase + (k - 1)) = pi[k - 1]'hpi_idx := by
          have h1 := hpi.get (k - 1) hpi_list
          rwa [Array.getElem_toList] at h1
        set k' := pi[k - 1]'hpi_idx
        have hk'_le : k' ≤ k - 1 := hdec (k - 1) hpi_idx
        have hk'_lt : k' < k := by omega
        obtain ⟨x₁, he₁, hr4₁, hr6₁, hmem₁, hfr₁⟩ :=
          exec_hogKmpFallbackBody_step hL hr4 hr6 hk_pos hread_p hmatch hread_pi
            (hfit_le (x.regs r1 + k) (by omega))
            (hfit_le (k - 1) (by omega))
            (inp.fits_of_lt_reg hw 12 (Nat.add_le_add_left (by omega : k - 1 ≤ inp.maxS)
              inp.borderBase))
        have hL₁ := hL.of_preserves he₁ (by decide)
        obtain ⟨y, T', hy_exec, hy_pot, hk_y, hy_adv, hy_mem, hy_fr⟩ :=
          ih k' hk'_lt x₁ hL₁ hr6₁ hr4₁ (by omega) (by omega)
            (by rw [hfr₁ r1 (by decide) (by decide) (by decide)]; exact hr1_le) hpi_le
            (by rw [hfr₁ r1 (by decide) (by decide) (by decide), hmem₁]; exact hpat)
            (hmem₁ ▸ hpi)
        have hr5_eq : x₁.regs r5 = x.regs r5 := hfr₁ r5 (by decide) (by decide) (by decide)
        refine ⟨y, 8 + T' + 2, ExecWithin.loop_iter hcond he₁ hy_exec, by omega, hk_y, ?_,
          hy_mem.trans hmem₁, fun reg h1 h2 h3 => (hy_fr reg h1 h2 h3).trans (hfr₁ reg h1 h2 h3)⟩
        rw [hr5_eq] at hy_adv
        rw [hy_adv]
        conv_rhs => rw [advance.eq_1]
        simp only [hk_arr, ↓reduceDIte, hget_arr, hmatch, ↓reduceIte, hk0, hpi_idx,
          show pi[k - 1]'hpi_idx < k from hk'_lt]; rfl

private theorem exec_hogKmpLoop (inp : HOGInput) (w : ℕ) (hw : Fits w inp.wordBound)
    {rCard up : ℕ → ℕ} {p : List ℕ} (hp_le : p.length ≤ totalLen inp.patterns)
    (hp_pos : 0 < p.length) :
    let H := HTrie.build inp.patterns
    ∀ (rem q k : ℕ) (pi : Array ℕ) (x : Data 36),
      q + rem = p.length →
      1 ≤ q →
      pi.size = q →
      IsPrefixTableFor p.toArray pi →
      k = borderLen p q →
      Phase4bCtx inp rCard up p x →
      x.regs r3 = q →
      x.regs r4 = k →
      Block.HoldsList (x.regs r1) p x.mem →
      Block.HoldsList inp.borderBase pi.toList x.mem →
      ∃ y T, ExecWithin w (.loop (.lt r3 r2) hogKmpStepCode) x y T ∧
        T + 10 * y.regs r4 ≤ 32 * rem + 10 * k + 2 ∧
        HOGLayoutInv inp y ∧
        Phase4bMem inp rCard up y.mem ∧
        y.regs numStates = H.base.numStates ∧
        y.regs r0 = x.regs r0 ∧ y.regs r1 = x.regs r1 ∧ y.regs r2 = p.length ∧
        (∀ a, ¬(inp.borderBase ≤ a ∧ a < inp.borderBase + inp.maxS) → y.mem a = x.mem a) ∧
        ∀ j < p.length, y.mem (inp.borderBase + j) = borderLen p (j + 1) := by
  dsimp only [Phase4bMem]
  set H := HTrie.build inp.patterns
  set B := PBFS.build H.base inp.alphabetSize
  obtain ⟨h1_maxS, hmaxS_le, _, _, htr_le⟩ := inp.basic_bounds
  have htot_lt := inp.totalLen_lt_maxS
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro rem
  induction rem with
  | zero =>
    intro q k pi x hsum _ hsz htab _ ⟨hL, hM, hns, _, _, hr2⟩ hr3 hr4 _ hpi
    obtain rfl : q = p.length := by omega
    have hstop : ¬(Cond.lt r3 r2).Holds x := by simp only [Cond.holds_lt, hr3, hr2]; omega
    refine ⟨x, 2, ExecWithin.loop_exit hstop, by rw [hr4]; omega, hL, hM, hns, rfl, rfl, hr2,
      fun _ _ => rfl, fun j hj => ?_⟩
    have h1 := hpi.get j (by rw [Array.length_toList]; omega)
    rw [Array.getElem_toList] at h1
    exact h1.trans (htab.2 j (by omega))
  | succ rem' ih =>
    intro q k pi x hsum hq1 hsz htab hk ⟨hL, hM, hns, hr0, hr1, hr2⟩ hr3 hr4 hpat hpi
    have hq_lt : q < p.length := by omega
    have hcond : (Cond.lt r3 r2).Holds x := by simp only [Cond.holds_lt, hr3, hr2]; exact hq_lt
    have hk_lt_q : k < q := hk ▸ borderLen_lt (by omega) (List.ne_nil_of_length_pos hp_pos)
    have hread_ch : x.mem (x.regs r1 + q) = p[q]'hq_lt := hpat.get q hq_lt
    have hq_maxS : q < inp.maxS := by omega
    -- Step 1: read `ch = p[q]`, set `r6 := 1`.
    obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hr4₁, hr5₁, hr6₁, hmem₁⟩ :
        ∃ x₁, ExecWithin (B := .standard) w (ram[ r5 ← r1 + r3; r5 ← *r5; r6 ← #1 ]) x x₁ 3 ∧
          x₁.regs numStates = H.base.numStates ∧
          x₁.regs r0 = x.regs r0 ∧ x₁.regs r1 = x.regs r1 ∧ x₁.regs r2 = p.length ∧
          x₁.regs r3 = q ∧ x₁.regs r4 = k ∧ x₁.regs r5 = p[q]'hq_lt ∧ x₁.regs r6 = 1 ∧
          x₁.mem = x.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hns, hr2, hr3, hr4, hread_ch, hfit_le (x.regs r1 + q) (by omega),
        hfit_le 1 (by omega)]
      exact ⟨by wram_simp [hns]; rfl, by wram_simp, by wram_simp, by wram_simp [hr2],
        by wram_simp [hr3], by wram_simp [hr4], by wram_simp, by wram_simp, by wram_simp⟩
    -- Step 2: amortized fallback loop.
    have hL₁ := hL.of_preserves he₁ (by decide)
    obtain ⟨x₂, Tf, he₂, hTf_pot, hk₂_lt, hadv₂, hmem₂, hfr₂⟩ :=
      exec_hogKmpFallback inp w hw p pi htab.isDecreasingTable k x₁ hL₁ hr6₁ hr4₁
        (by omega) (by omega) (by rw [hr1₁]; exact hr1) (by omega)
        (by rw [hr1₁, hmem₁]; exact hpat) (hmem₁ ▸ hpi)
    have hL₂ := hL₁.of_preserves he₂ (by decide)
    have hr0₂ : x₂.regs r0 = x.regs r0 := (hfr₂ r0 (by decide) (by decide) (by decide)).trans hr0₁
    have hr1₂ : x₂.regs r1 = x.regs r1 := (hfr₂ r1 (by decide) (by decide) (by decide)).trans hr1₁
    have hr2₂ : x₂.regs r2 = p.length := (hfr₂ r2 (by decide) (by decide) (by decide)).trans hr2₁
    have hr3₂ : x₂.regs r3 = q := (hfr₂ r3 (by decide) (by decide) (by decide)).trans hr3₁
    have hr5₂ : x₂.regs r5 = p[q]'hq_lt := (hfr₂ r5 (by decide) (by decide) (by decide)).trans hr5₁
    have hns₂ : x₂.regs numStates = H.base.numStates :=
      (hfr₂ numStates (by decide) (by decide) (by decide)).trans hns₁
    set k₂ := x₂.regs r4
    have hr4₂ : x₂.regs r4 = k₂ := rfl
    set k' := if p[k₂]'hk₂_lt = p[q]'hq_lt then k₂ + 1 else 0
    have hk'_eq : k' = borderLen p (q + 1) := by
      have h1 : k' = advance p.toArray pi k (p[q]'hq_lt) := by simpa [k', k₂, hr5₁] using hadv₂
      rw [h1, advance_eq_nextLen (p[q]'hq_lt) htab (by omega) (by simp; omega)]
      rw [show p.toArray.toList = p from rfl, hk]
      exact (borderLen_succ hq1 hq_lt).symm
    have hread_pk2 : x₂.mem (x.regs r1 + k₂) = p[k₂]'hk₂_lt := by
      rw [hmem₂, hmem₁]; exact hpat.get k₂ hk₂_lt
    -- Step 3: final match check, write `border[q] := k'`, increment `r3`.
    obtain ⟨x₃, he₃, hns₃, hr0₃, hr1₃, hr2₃, hr3₃, hr4₃, hmem₃⟩ :
        ∃ x₃, ExecWithin (B := .standard) w (.seq (ram[ r7 ← r1 + r4; r7 ← *r7 ])
            (.seq (.branch (.eq r7 r5) (ram[ r4 ← r4 + one ]) (ram[ r4 ← #0 ]))
              (ram[ r7 ← borderBase + r3; *r7 ← r4; r3 ← r3 + one ]))) x₂ x₃ 8 ∧
          x₃.regs numStates = H.base.numStates ∧
          x₃.regs r0 = x.regs r0 ∧ x₃.regs r1 = x.regs r1 ∧ x₃.regs r2 = p.length ∧
          x₃.regs r3 = q + 1 ∧ x₃.regs r4 = k' ∧
          x₃.mem = Function.update x.mem (inp.borderBase + q) k' := by
      by_cases hm : p[k₂]'hk₂_lt = p[q]'hq_lt
      · refine WP.exists_execWithin ?_
        wram_exec [hL₂.h_one, hL₂.h_borderBase, hns₂, hr0₂, hr1₂, hr2₂, hr3₂, hr4₂, hr5₂,
          hread_pk2, hm,
          hfit_le (x.regs r1 + k₂) (by omega),
          hfit_le (k₂ + 1) (by omega),
          inp.fits_of_lt_reg hw 12 (Nat.add_le_add_left hq_maxS.le inp.borderBase),
          hfit_le (q + 1) (by omega)]
        exact ⟨by wram_simp [hns₂], by wram_simp [hr0₂], by wram_simp [hr1₂], by wram_simp [hr2₂],
          by wram_simp, by wram_simp [k', hm], by wram_simp [k', hm, hmem₂, hmem₁]⟩
      · refine WP.exists_execWithin ?_
        wram_exec [hL₂.h_one, hL₂.h_borderBase, hns₂, hr0₂, hr1₂, hr2₂, hr3₂, hr4₂, hr5₂,
          hread_pk2, hm,
          hfit_le (x.regs r1 + k₂) (by omega),
          inp.fits_of_lt_reg hw 12 (Nat.add_le_add_left hq_maxS.le inp.borderBase),
          hfit_le (q + 1) (by omega)]
        exact ⟨by wram_simp [hns₂], by wram_simp [hr0₂], by wram_simp [hr1₂], by wram_simp [hr2₂],
          by wram_simp, by wram_simp [k', hm], by wram_simp [k', hm, hmem₂, hmem₁]⟩
    have hL₃ := hL₂.of_preserves he₃ (by decide)
    have hM₃ := hmem₃ ▸ hM.write_scratch (a := inp.borderBase + q) (v := k')
      (Or.inl ⟨le_trans (Nat.le_add_right inp.pnodeBase inp.maxS) (Nat.le_add_right _ _),
        Nat.add_lt_add_left hq_maxS inp.borderBase⟩)
    have hpi_push : IsPrefixTableFor p.toArray (pi.push k') := by
      refine ⟨by simp [hsz]; omega, fun j hj => ?_⟩
      simp only [Array.size_push, hsz] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · rw [Array.getElem_push_lt (by omega)]; exact htab.2 j (by omega)
      · have hj_sz : j = pi.size := hsz.symm
        subst hj_sz
        rw [Array.getElem_push_eq, hk'_eq]
    have hpi_holds₃ : Block.HoldsList inp.borderBase (pi.push k').toList x₃.mem := by
      intro ⟨j, hj⟩
      dsimp only at hj
      have hj' := hj
      rw [Array.toList_push, List.length_append, List.length_singleton,
        Array.length_toList, hsz] at hj'
      change x₃.mem (inp.borderBase + j) = (pi.push k').toList[j]'hj
      rw [hmem₃]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
      · rw [Function.update_of_ne (by omega : inp.borderBase + j ≠ inp.borderBase + q)]
        have h1 := hpi.get j (by rw [Array.length_toList]; omega)
        have h2 : (pi.push k').toList[j]'hj =
            pi.toList[j]'(by rw [Array.length_toList]; omega) := by
          simp only [Array.toList_push]
          exact List.getElem_append_left (by rw [Array.length_toList]; omega)
        exact h1.trans h2.symm
      · rw [Function.update_self]
        simp [Array.toList_push,
          List.getElem_append_right (by rw [Array.length_toList, hsz]),
          Array.length_toList, hsz]
    have hpat₃ : Block.HoldsList (x₃.regs r1) p x₃.mem := by
      rw [hr1₃]
      exact hpat.frame fun a _ ha2 => by
        rw [hmem₃]
        have ha_lt : a < inp.trieBase := by omega
        exact Function.update_of_ne (ne_of_lt (lt_of_lt_of_le ha_lt
          (le_trans (inp.regBase_mono (by decide : (1 : Fin 19) ≤ 11))
            (le_trans (Nat.le_add_right inp.pnodeBase inp.maxS) (Nat.le_add_right _ _))))) _ _
    obtain ⟨y, T_tl, hy_exec, hy_pot, hLy, hMy, hnsy, hr0y, hr1y, hr2y, hframe_tl, hres⟩ :=
      ih (q + 1) k' (pi.push k') x₃ (by omega) (by omega) (by simp [hsz]) hpi_push hk'_eq
        ⟨hL₃, hM₃, hns₃, hr0₃.symm ▸ hr0, hr1₃.symm ▸ hr1, hr2₃⟩ hr3₃ hr4₃ hpat₃ hpi_holds₃
    have hbody_exec : ExecWithin w hogKmpStepCode x x₃ (3 + Tf + 8) :=
      (he₁.seq (he₂.seq he₃)).mono (by omega)
    have hk'_le_k2 : k' ≤ k₂ + 1 := by dsimp only [k']; split_ifs <;> omega
    refine ⟨y, (3 + Tf + 8) + T_tl + 2, ExecWithin.loop_iter hcond hbody_exec hy_exec,
      by omega, hLy, hMy, hnsy, hr0y.trans hr0₃, hr1y.trans hr1₃, hr2y,
      fun a ha => (hframe_tl a ha).trans
        (by rw [hmem₃]; exact Function.update_of_ne (fun heq => ha ⟨by omega, by omega⟩) _ _),
      hres⟩

private theorem exec_hogAssignUpLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) {rCard : ℕ → ℕ} {p : List ℕ} (hp : p ∈ inp.patterns)
    (pnode : ℕ → ℕ)
    (hpn : ∀ j ≤ p.length, pnode j < (HTrie.build inp.patterns).base.numStates ∧
      (HTrie.build inp.patterns).base.strOf (pnode j) = p.take j) :
    let H := HTrie.build inp.patterns
    ∀ (rem j : ℕ) (up : ℕ → ℕ) (x : Data 36),
      j + rem = p.length →
      (∀ u < H.base.numStates, 0 < u → up u = stateUp inp.patterns H.base u ∨ up u = 0) →
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ j → up (pnode ℓ) = stateUp inp.patterns H.base (pnode ℓ)) →
      (∀ i ≤ p.length, x.mem (inp.pnodeBase + i) = pnode i) →
      (∀ i < p.length, x.mem (inp.borderBase + i) = borderLen p (i + 1)) →
      Phase4bCtx inp rCard up p x →
      x.regs r3 = j →
      ∃ y, ExecWithin w (.loop (.lt r3 r2) hogAssignUpStepCode) x y (11 * rem + 2) ∧
        HOGLayoutInv inp y ∧
        y.regs numStates = H.base.numStates ∧
        y.regs r0 = x.regs r0 ∧ y.regs r1 = x.regs r1 ∧ y.regs r2 = p.length ∧
        (∀ a < inp.trieBase, y.mem a = x.mem a) ∧
        ∃ up',
          (∀ u < H.base.numStates, up u = stateUp inp.patterns H.base u →
            up' u = stateUp inp.patterns H.base u) ∧
          (∀ ℓ, 1 ≤ ℓ → ℓ ≤ p.length → up' (pnode ℓ) = stateUp inp.patterns H.base (pnode ℓ)) ∧
          (∀ u < H.base.numStates, 0 < u → up' u = stateUp inp.patterns H.base u ∨ up' u = 0) ∧
          Phase4bMem inp rCard up' y.mem := by
  dsimp only [Phase4bMem]
  set H := HTrie.build inp.patterns
  set B := PBFS.build H.base inp.alphabetSize
  have hbase : H.base = PTrie.build inp.patterns := HTrie.build_base_eq inp.patterns
  obtain ⟨_, hT_maxS, _, _, _⟩ := hbase ▸ build_trie_spec inp.patterns inp.alphabetSize hv
  have hT_maxS' : H.base.numStates ≤ inp.maxS := hT_maxS
  obtain ⟨_, hmaxS_le, _, _, htr_le⟩ := inp.basic_bounds
  have htot_lt := inp.totalLen_lt_maxS
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  have hp_len_le : p.length ≤ totalLen inp.patterns := length_le_totalLen_of_mem hp
  intro rem
  induction rem with
  | zero =>
    intro j up x hsum hup0 hupj _ _ ⟨hL, hM, hns, _, _, hr2⟩ hr3
    obtain rfl : j = p.length := by omega
    have hstop : ¬(Cond.lt r3 r2).Holds x := by simp only [Cond.holds_lt, hr3, hr2]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hns, rfl, rfl, hr2,
      fun _ _ => rfl, up, fun _ _ h => h, hupj, hup0, hM⟩
  | succ rem' ih =>
    intro j up x hsum hup0 hupj hpn_m hbd_m ⟨hL, hM, hns, hr0, hr1, hr2⟩ hr3
    have hj : j < p.length := by omega
    have hcond : (Cond.lt r3 r2).Holds x := by simp only [Cond.holds_lt, hr3, hr2]; exact hj
    set b := borderLen p (j + 1)
    have hb_lt : b < j + 1 := borderLen_lt (Nat.succ_pos j) (List.ne_nil_of_length_pos (by omega))
    have hbd_read : x.mem (inp.borderBase + j) = b := hbd_m j hj
    have hpn_b : x.mem (inp.pnodeBase + b) = pnode b := hpn_m b (by omega)
    have hpn_j1 : x.mem (inp.pnodeBase + (j + 1)) = pnode (j + 1) := hpn_m (j + 1) (by omega)
    set wSt := pnode b
    set uSt := pnode (j + 1)
    have huSt_lt : uSt < H.base.numStates := (hpn (j + 1) (by omega)).1
    have hwSt_lt : wSt < H.base.numStates := (hpn b (by omega)).1
    have hw_eq_up : wSt = stateUp inp.patterns H.base uSt := by
      rw [hbase]
      exact stateUp_eq_of_borderLen hv hp (Nat.succ_pos j) (by omega)
        (hbase ▸ huSt_lt) (hbase ▸ hwSt_lt)
        (hbase ▸ (hpn (j + 1) (by omega)).2) (hbase ▸ (hpn b (by omega)).2)
    obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hmem₁⟩ :=
      exec_hogAssignUpStepCode hL hns hr2 hr3 hbd_read hpn_b hpn_j1
        (inp.fits_of_lt_reg hw 12 (Nat.add_le_add_left (by omega : j ≤ inp.maxS) inp.borderBase))
        (inp.fits_of_lt_reg hw 12 (by
          change inp.pnodeBase + b ≤ inp.pnodeBase + inp.maxS + inp.maxS; omega))
        (hfit_le (j + 1) (by omega))
        (inp.fits_of_lt_reg hw 12 (by
          change inp.pnodeBase + (j + 1) ≤ inp.pnodeBase + inp.maxS + inp.maxS; omega))
        (inp.fits_of_lt_reg hw 11 (Nat.add_le_add_left (by omega : uSt ≤ inp.maxS) inp.upBase))
    have hL₁ := hL.of_preserves he₁ (by decide)
    have hM₁ := hmem₁ ▸ hM.write_up (u₀ := uSt) (v := wSt) (by omega)
    set up₁ := Function.update up uSt wSt
    have hpres_up : ∀ u < H.base.numStates, up u = stateUp inp.patterns H.base u →
        up₁ u = stateUp inp.patterns H.base u := by
      intro u hu heq
      dsimp only [up₁]
      by_cases huu : u = uSt
      · subst huu; rw [Function.update_self]; exact hw_eq_up
      · rw [Function.update_of_ne huu]; exact heq
    have hup0₁ : ∀ u < H.base.numStates, 0 < u →
        up₁ u = stateUp inp.patterns H.base u ∨ up₁ u = 0 := by
      intro u hu hu0
      dsimp only [up₁]
      by_cases huu : u = uSt
      · subst huu; left; rw [Function.update_self]; exact hw_eq_up
      · rw [Function.update_of_ne huu]; exact hup0 u hu hu0
    have hupj₁ :
        ∀ ℓ, 1 ≤ ℓ → ℓ ≤ j + 1 → up₁ (pnode ℓ) = stateUp inp.patterns H.base (pnode ℓ) := by
      intro ℓ hℓ1 hℓj
      rcases Nat.lt_or_eq_of_le hℓj with hlt | rfl
      · exact hpres_up (pnode ℓ) (hpn ℓ (by omega)).1 (hupj ℓ hℓ1 (Nat.le_of_lt_succ hlt))
      · dsimp only [up₁]; rw [Function.update_self]; exact hw_eq_up
    have hpn_m₁ : ∀ i ≤ p.length, x₁.mem (inp.pnodeBase + i) = pnode i := fun i hi => by
      have hu_lt_p : inp.upBase + uSt < inp.pnodeBase := by
        change inp.upBase + uSt < inp.upBase + inp.maxS; omega
      rw [hmem₁, Function.update_of_ne (by omega)]; exact hpn_m i hi
    have hbd_m₁ : ∀ i < p.length, x₁.mem (inp.borderBase + i) = borderLen p (i + 1) :=
        fun i hi => by
      have hu_lt_b : inp.upBase + uSt < inp.borderBase := by
        change inp.upBase + uSt < inp.upBase + inp.maxS + inp.maxS; omega
      rw [hmem₁, Function.update_of_ne (by omega)]; exact hbd_m i hi
    have hlow₁ : ∀ a < inp.trieBase, x₁.mem a = x.mem a := fun a ha => by
      rw [hmem₁]
      exact Function.update_of_ne (inp.ne_of_lt_trieBase ha 10 (by decide) inp.upBase _) _ _
    obtain ⟨y, he₂, hLy, hnsy, hr0y, hr1y, hr2y, hlow₂, up', hpres₂, hup_all, hup0', hMy⟩ :=
      ih (j + 1) up₁ x₁ (by omega) hup0₁ hupj₁ hpn_m₁ hbd_m₁
        ⟨hL₁, hM₁, hns₁, hr0₁.symm ▸ hr0, hr1₁.symm ▸ hr1, hr2₁⟩ hr3₁
    exact ⟨y, (ExecWithin.loop_iter hcond he₁ he₂).mono (by omega), hLy, hnsy,
      hr0y.trans hr0₁, hr1y.trans hr1₁, hr2y, fun a ha => (hlow₂ a ha).trans (hlow₁ a ha),
      up', fun u hu heq => hpres₂ u hu (hpres_up u hu heq), hup_all, hup0', hMy⟩

private theorem exec_hogUpPatLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) {rCard : ℕ → ℕ} :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    ∀ (ps : List (List ℕ)) (idx : ℕ) (up : ℕ → ℕ) (x : Data 36),
      idx + ps.length = inp.patterns.length →
      (∀ p ∈ ps, p ∈ inp.patterns) →
      (∀ u < H.base.numStates, 0 < u → up u = stateUp inp.patterns H.base u ∨ up u = 0) →
      HOGLayoutInv inp x →
      HOGMem inp H B rCard up H.marked (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
      x.regs numStates = H.base.numStates →
      x.regs r0 = idx →
      x.regs r1 + (encodePatterns ps).length = inp.trieBase →
      Block.HoldsList (x.regs r1) (encodePatterns ps) x.mem →
      ∃ y, ExecWithin w (.loop (.lt r0 numPat) hogUpPatStepCode) x y
          (60 * totalLen ps + 28 * ps.length + 2) ∧
        HOGLayoutInv inp y ∧
        y.regs numStates = H.base.numStates ∧
        ∃ up',
          (∀ u < H.base.numStates, up u = stateUp inp.patterns H.base u →
            up' u = stateUp inp.patterns H.base u) ∧
          (∀ p ∈ ps, ∀ u < H.base.numStates, 0 < u → H.base.strOf u <+: p →
            up' u = stateUp inp.patterns H.base u) ∧
          HOGMem inp H B rCard up' H.marked (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
            y.mem := by
  dsimp only
  set H := HTrie.build inp.patterns
  set B := PBFS.build H.base inp.alphabetSize
  have hbase : H.base = PTrie.build inp.patterns := HTrie.build_base_eq inp.patterns
  obtain ⟨hT, hT_maxS, _, _, _⟩ := hbase ▸ build_trie_spec inp.patterns inp.alphabetSize hv
  have hT_maxS' : H.base.numStates ≤ inp.maxS := hT_maxS
  obtain ⟨h1_maxS, hmaxS_le, hplen_le, _, htr_le⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro ps
  induction ps with
  | nil =>
    intro idx up x hidx _ _ hL hM hns hr0 _ _
    have hstop : ¬(Cond.lt r0 numPat).Holds x := by
      simp only [Cond.holds_lt, hr0, hL.h_numPat, List.length_nil] at hidx ⊢; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hns, up, fun _ _ h => h,
      fun _ h => absurd h List.not_mem_nil, hM⟩
  | cons p ps ih =>
    intro idx up x hidx hps hup0 hL hM hns hr0 hr1_eq hpat_m
    have hp : p ∈ inp.patterns := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, q ∈ inp.patterns := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hcond : (Cond.lt r0 numPat).Holds x := by
      simp only [Cond.holds_lt, hr0, hL.h_numPat, List.length_cons] at hidx ⊢; omega
    have hlen_enc :
        (encodePatterns (p :: ps)).length = 1 + p.length + (encodePatterns ps).length := by
      simp only [encodePatterns, List.length_cons, List.length_append]; omega
    have hread_len : x.mem (x.regs r1) = p.length := holdsList_encodePatterns_head hpat_m
    have hp_holds : Block.HoldsList (x.regs r1 + 1) p x.mem := holdsList_encodePatterns_pat hpat_m
    have hps_holds : Block.HoldsList (x.regs r1 + 1 + p.length) (encodePatterns ps) x.mem :=
      holdsList_encodePatterns_tail hpat_m
    have hp_len_le : p.length ≤ totalLen inp.patterns := by
      have : ∀ (P : List (List ℕ)), p ∈ P → p.length ≤ totalLen P := by
        intro P; induction P with
        | nil => intro h; exact absurd h List.not_mem_nil
        | cons q qs ihq =>
          intro h; rcases List.mem_cons.mp h with rfl | hq
          · simp only [totalLen_cons]; omega
          · simp only [totalLen_cons]; have := ihq hq; omega
      exact this inp.patterns hp
    -- Read `r2 := p.length`, `r1 := r1 + 1`.
    obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr2₁, hmem₁⟩ :
        ∃ x₁, ExecWithin (B := .standard) w (ram[ r2 ← *r1; r1 ← r1 + one ]) x x₁ 2 ∧
          x₁.regs numStates = H.base.numStates ∧ x₁.regs r0 = idx ∧
          x₁.regs r1 = x.regs r1 + 1 ∧ x₁.regs r2 = p.length ∧ x₁.mem = x.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hL.h_one, hns, hr0, hread_len, hfit_le (x.regs r1 + 1) (by omega)]
      exact ⟨by wram_simp [hns], by wram_simp [hr0], by wram_simp, by wram_simp, by wram_simp⟩
    have hL₁ := hL.of_preserves he₁ (by decide)
    -- Execute branch `if 0 < r2 then hogUpNonemptyCode else r3 ← #0`.
    have hbranch :
        ∃ x₂, ExecWithin w (.branch (.lt zero r2) hogUpNonemptyCode (ram[ r3 ← #0 ])) x₁ x₂
            (60 * p.length + 20) ∧
          HOGLayoutInv inp x₂ ∧
          x₂.regs numStates = H.base.numStates ∧
          x₂.regs r0 = idx ∧ x₂.regs r1 = x.regs r1 + 1 ∧ x₂.regs r2 = p.length ∧
          (∀ a < inp.trieBase, x₂.mem a = x.mem a) ∧
          ∃ up₁,
            (∀ u < H.base.numStates, up u = stateUp inp.patterns H.base u →
              up₁ u = stateUp inp.patterns H.base u) ∧
            (∀ u < H.base.numStates, 0 < u → H.base.strOf u <+: p →
              up₁ u = stateUp inp.patterns H.base u) ∧
            (∀ u < H.base.numStates, 0 < u → up₁ u = stateUp inp.patterns H.base u ∨ up₁ u = 0) ∧
            HOGMem inp H B rCard up₁ H.marked (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
              x₂.mem := by
      by_cases hp0 : 0 < p.length
      · have hbc : (Cond.lt zero r2).Holds x₁ := by
          simp only [Cond.holds_lt, hL₁.h_zero, hr2₁]; exact hp0
        -- Sub-phase 1: fill `pnode[0..p.length]`.
        obtain ⟨a₁, hea₁, hnsa₁, hr0a₁, hr1a₁, hr2a₁, hr3a₁, hr4a₁, hmema₁⟩ :
            ∃ a₁, ExecWithin (B := .standard) w
                (ram[ *pnodeBase ← zero; r3 ← #0; r4 ← #0 ]) x₁ a₁ 3 ∧
              a₁.regs numStates = H.base.numStates ∧ a₁.regs r0 = idx ∧
              a₁.regs r1 = x.regs r1 + 1 ∧ a₁.regs r2 = p.length ∧
              a₁.regs r3 = 0 ∧ a₁.regs r4 = 0 ∧
              a₁.mem = Function.update x.mem (inp.pnodeBase + 0) 0 := by
          refine WP.exists_execWithin ?_
          wram_exec [hL₁.h_zero, hL₁.h_pnodeBase, hns₁, hr0₁, hr1₁, hr2₁]
          exact ⟨by wram_simp [hns₁], by wram_simp [hr0₁], by wram_simp [hr1₁],
            by wram_simp [hr2₁], by wram_simp, by wram_simp, by wram_simp [hmem₁]⟩
        have hLa₁ := hL₁.of_preserves hea₁ (by decide)
        have hMa₁ := hmema₁ ▸ hM.write_scratch (a := inp.pnodeBase + 0) (v := 0)
          (Or.inl ⟨Nat.le_add_right _ _, by
            change inp.pnodeBase + 0 < inp.pnodeBase + inp.maxS + inp.maxS; omega⟩)
        have hlowa₁ : ∀ a < inp.trieBase, a₁.mem a = x.mem a := fun a ha => by
          rw [hmema₁]
          exact Function.update_of_ne (inp.ne_of_lt_trieBase ha 11 (by decide) inp.pnodeBase _) _ _
        obtain ⟨a₂, hea₂, hLa₂, hMa₂, hnsa₂, hr0a₂, hr1a₂, hr2a₂, hlowa₂, pnode, hpn, hpn_m⟩ :=
          exec_hogFillPnodeLoop inp w hv hw hp p.length 0 0 (fun _ => 0) a₁ (Nat.zero_add _)
            hT.one_le hT.str_zero
            (fun j hj => by
              obtain rfl : j = 0 := by omega
              exact ⟨hT.one_le, hT.str_zero⟩)
            (fun j hj => by
              obtain rfl : j = 0 := by omega
              rw [hmema₁, Function.update_self])
            ⟨hLa₁, hMa₁, hnsa₁, by rw [hr0a₁]; simp only [List.length_cons] at hidx; omega,
              by rw [hr1a₁]; omega, hr2a₁⟩ hr3a₁ hr4a₁
            (by rw [hr1a₁]; exact hp_holds.frame fun a _ ha2 => hlowa₁ a (by omega))
        -- Sub-phase 2: KMP `border[0..p.length - 1]`.
        obtain ⟨b₁, heb₁, hnsb₁, hr0b₁, hr1b₁, hr2b₁, hr3b₁, hr4b₁, hmemb₁⟩ :
            ∃ b₁, ExecWithin (B := .standard) w
                (ram[ *borderBase ← zero; r3 ← #1; r4 ← #0 ]) a₂ b₁ 3 ∧
              b₁.regs numStates = H.base.numStates ∧ b₁.regs r0 = idx ∧
              b₁.regs r1 = x.regs r1 + 1 ∧ b₁.regs r2 = p.length ∧
              b₁.regs r3 = 1 ∧ b₁.regs r4 = 0 ∧
              b₁.mem = Function.update a₂.mem (inp.borderBase + 0) 0 := by
          refine WP.exists_execWithin ?_
          wram_exec [hLa₂.h_zero, hLa₂.h_borderBase, hnsa₂, hr0a₂, hr1a₂, hr2a₂,
            hr0a₁, hr1a₁, hfit_le 1 (by omega)]
          exact ⟨by wram_simp [hnsa₂]; rfl, by wram_simp [hr0a₂, hr0a₁],
            by wram_simp [hr1a₂, hr1a₁], by wram_simp [hr2a₂], by wram_simp, by wram_simp,
            by wram_simp⟩
        have hLb₁ := hLa₂.of_preserves heb₁ (by decide)
        have hMb₁ := hmemb₁ ▸ hMa₂.write_scratch (a := inp.borderBase + 0) (v := 0)
          (Or.inl ⟨le_trans (Nat.le_add_right inp.pnodeBase inp.maxS) (Nat.le_add_right _ _),
            by change inp.borderBase + 0 < inp.borderBase + inp.maxS; omega⟩)
        have hlowb₁ : ∀ a < inp.trieBase, b₁.mem a = x.mem a := fun a ha => by
          have ha_lt_bd : a < inp.borderBase := lt_of_lt_of_le ha
            (le_trans (inp.regBase_mono (by decide : (1 : Fin 19) ≤ 11))
              (Nat.le_add_right inp.pnodeBase inp.maxS))
          rw [hmemb₁, Function.update_of_ne (by omega)]
          exact (hlowa₂ a ha).trans (hlowa₁ a ha)
        obtain ⟨b₂, Tk, heb₂, hTk_pot, hLb₂, hMb₂, hnsb₂, hr0b₂, hr1b₂, hr2b₂, hfr_b₂, hbd_m⟩ :=
          exec_hogKmpLoop inp w hw hp_len_le hp0 (p.length - 1) 1 0 #[0] b₁ (by omega) le_rfl rfl
            ⟨by simp; omega, fun j hj => by
              have hj0 : j = 0 := by simp at hj; omega
              subst hj0; simp [borderLen_one]⟩
            (borderLen_one p).symm
            ⟨hLb₁, hMb₁, hnsb₁, by rw [hr0b₁]; simp only [List.length_cons] at hidx; omega,
              by rw [hr1b₁]; omega, hr2b₁⟩ hr3b₁ hr4b₁
            (by rw [hr1b₁]; exact hp_holds.frame fun a _ ha2 => hlowb₁ a (by omega))
            (by intro ⟨j, hj⟩; dsimp only at hj; have hj0 : j = 0 := by simp at hj; omega
                subst hj0; simp [Block.read, hmemb₁, Function.update_self])
        have hpn_m_b₂ : ∀ i ≤ p.length, b₂.mem (inp.pnodeBase + i) = pnode i := fun i hi => by
          have htot_lt := inp.totalLen_lt_maxS
          have hi_lt : inp.pnodeBase + i < inp.borderBase := by
            change inp.pnodeBase + i < inp.pnodeBase + inp.maxS; omega
          rw [hfr_b₂ (inp.pnodeBase + i) (by omega), hmemb₁, Function.update_of_ne (by omega)]
          exact hpn_m i hi
        have hlowb₂ : ∀ a < inp.trieBase, b₂.mem a = x.mem a := fun a ha => by
          have ha_lt_bd : a < inp.borderBase := lt_of_lt_of_le ha
            (le_trans (inp.regBase_mono (by decide : (1 : Fin 19) ≤ 11))
              (Nat.le_add_right inp.pnodeBase inp.maxS))
          rw [hfr_b₂ a (by omega)]; exact hlowb₁ a ha
        -- Sub-phase 3: assign `up[pnode[l]] := pnode[border[l - 1]]`.
        obtain ⟨c₁, hec₁, hnsc₁, hr0c₁, hr1c₁, hr2c₁, hr3c₁, hmemc₁⟩ :
            ∃ c₁, ExecWithin (B := .standard) w (ram[ r3 ← #0 ]) b₂ c₁ 1 ∧
              c₁.regs numStates = H.base.numStates ∧ c₁.regs r0 = idx ∧
              c₁.regs r1 = x.regs r1 + 1 ∧ c₁.regs r2 = p.length ∧
              c₁.regs r3 = 0 ∧ c₁.mem = b₂.mem := by
          refine WP.exists_execWithin ?_
          wram_exec [hnsb₂, hr0b₂, hr1b₂, hr2b₂, hr0b₁, hr1b₁]
          exact ⟨by wram_simp [hnsb₂]; rfl, by wram_simp [hr0b₂, hr0b₁],
            by wram_simp [hr1b₂, hr1b₁], by wram_simp [hr2b₂], by wram_simp, by wram_simp⟩
        have hLc₁ := hLb₂.of_preserves hec₁ (by decide)
        obtain ⟨c₂, hec₂, hLc₂, hnsc₂, hr0c₂, hr1c₂, hr2c₂, hlowc₂, up₁, hpres₁, hup_p,
            hup0₁, hMc₂⟩ :=
          exec_hogAssignUpLoop inp w hv hw hp pnode hpn p.length 0 up c₁ (Nat.zero_add _)
            hup0 (fun _ h1 h2 => by omega) (hmemc₁ ▸ hpn_m_b₂) (hmemc₁ ▸ hbd_m)
            ⟨hLc₁, hmemc₁ ▸ hMb₂, hnsc₁,
              by rw [hr0c₁]; simp only [List.length_cons] at hidx; omega,
              by rw [hr1c₁]; omega, hr2c₁⟩ hr3c₁
        have hnonempty : ExecWithin w hogUpNonemptyCode x₁ c₂ (60 * p.length + 19) := by
          have hcost : (3 + (12 * p.length + 2)) + ((3 + Tk) + (1 + (11 * p.length + 2))) ≤
              60 * p.length + 19 := by omega
          exact ((hea₁.seq hea₂).seq ((heb₁.seq heb₂).seq (hec₁.seq hec₂))).mono hcost
        refine ⟨c₂, (ExecWithin.branch_pos hbc hnonempty).mono (by omega), hLc₂, hnsc₂,
          hr0c₂.trans hr0c₁, hr1c₂.trans hr1c₁, hr2c₂,
          fun a ha => (hlowc₂ a ha).trans (by rw [hmemc₁]; exact hlowb₂ a ha),
          up₁, hpres₁, ?_, hup0₁, hMc₂⟩
        intro u hu hu0 hupref
        have hlen_u_pos : 1 ≤ (H.base.strOf u).length :=
          List.length_pos_iff.mpr (hT.str_ne_nil u hu0 hu)
        have hlen_u_le : (H.base.strOf u).length ≤ p.length := hupref.length_le
        have hu_eq : u = pnode (H.base.strOf u).length :=
          hT.str_inj u hu (pnode (H.base.strOf u).length) (hpn _ hlen_u_le).1
            ((List.prefix_iff_eq_take.mp hupref).trans (hpn _ hlen_u_le).2.symm)
        rw [hu_eq]
        exact hup_p _ hlen_u_pos hlen_u_le
      · have hp_nil : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hbc : ¬(Cond.lt zero r2).Holds x₁ := by
          simp only [Cond.holds_lt, hL₁.h_zero, hr2₁]; omega
        obtain ⟨x₂, he₂, hns₂, hr0₂, hr1₂, hr2₂, hmem₂⟩ :
            ∃ x₂, ExecWithin (B := .standard) w (ram[ r3 ← #0 ]) x₁ x₂ 1 ∧
              x₂.regs numStates = H.base.numStates ∧ x₂.regs r0 = idx ∧
              x₂.regs r1 = x.regs r1 + 1 ∧ x₂.regs r2 = p.length ∧ x₂.mem = x.mem := by
          refine WP.exists_execWithin ?_
          wram_exec [hns₁, hr0₁, hr1₁, hr2₁]
          exact ⟨by wram_simp [hns₁], by wram_simp [hr0₁], by wram_simp [hr1₁],
            by wram_simp [hr2₁], by wram_simp [hmem₁]⟩
        refine ⟨x₂, (ExecWithin.branch_neg hbc he₂).mono (by omega),
          hL₁.of_preserves he₂ (by decide),
          hns₂, hr0₂, hr1₂, hr2₂, fun _ _ => congrFun hmem₂ _, up, fun _ _ h => h, ?_, hup0,
          hmem₂ ▸ hM⟩
        intro u hu hu0 hupref
        rw [hp_nil, List.prefix_nil] at hupref
        exact absurd hupref (hT.str_ne_nil u hu0 hu)
    obtain ⟨x₂, he₂, hL₂, hns₂, hr0₂, hr1₂, hr2₂, hlow₂, up₁, hpres₁, hup_p, hup0₁, hM₂⟩ := hbranch
    -- Advance `r1 += r2`, `r0 += 1`.
    obtain ⟨x₃, he₃, hns₃, hr0₃, hr1₃, hmem₃⟩ :
        ∃ x₃, ExecWithin (B := .standard) w (ram[ r1 ← r1 + r2; r0 ← r0 + one ]) x₂ x₃ 2 ∧
          x₃.regs numStates = H.base.numStates ∧
          x₃.regs r0 = idx + 1 ∧ x₃.regs r1 = x.regs r1 + 1 + p.length ∧
          x₃.mem = x₂.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hL₂.h_one, hns₂, hr0₂, hr1₂, hr2₂,
        hfit_le (x.regs r1 + 1 + p.length) (by omega),
        hfit_le (idx + 1) (by simp only [List.length_cons] at hidx; omega)]
      exact ⟨by wram_simp [hns₂], by wram_simp, by wram_simp, by wram_simp⟩
    have hL₃ := hL₂.of_preserves he₃ (by decide)
    have hps_holds₃ : Block.HoldsList (x₃.regs r1) (encodePatterns ps) x₃.mem := by
      rw [hr1₃]
      exact hps_holds.frame fun a _ ha2 => by rw [hmem₃]; exact hlow₂ a (by omega)
    obtain ⟨y, he_tl, hLy, hnsy, up', hpres₂, hup_ps, hMy⟩ :=
      ih (idx + 1) up₁ x₃ (by simp only [List.length_cons] at hidx; omega) hps' hup0₁
        hL₃ (hmem₃ ▸ hM₂) hns₃ hr0₃ (by rw [hr1₃]; omega) hps_holds₃
    refine ⟨y, (ExecWithin.loop_iter hcond (he₁.seq (he₂.seq he₃)) he_tl).mono
      (by simp only [totalLen_cons, List.length_cons]; omega), hLy, hnsy, up',
      fun u hu heq => hpres₂ u hu (hpres₁ u hu heq), ?_, hMy⟩
    intro q hq u hu hu0 huq
    rcases List.mem_cons.mp hq with rfl | hqps
    · exact hpres₂ u hu (hup_p u hu hu0 huq)
    · exact hup_ps q hqps u hu hu0 huq

/-- Phase 4b execution proof: computes `up[u] = stateUp inp.patterns H.base u` for every
`0 < u < H.base.numStates` in `≤ 60 * totalLen inp.patterns + 28 * inp.patterns.length + 4`
Word-RAM instructions. -/
theorem exec_hogComputeUp (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) {rCard : ℕ → ℕ} (x : Data 36) (hL : HOGLayoutInv inp x) :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    HOGMem inp H B rCard (fun _ => 0) H.marked (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
    x.regs numStates = H.base.numStates →
    ∃ y, ExecWithin w hogComputeUpCode x y
        (60 * totalLen inp.patterns + 28 * inp.patterns.length + 4) ∧
      HOGLayoutInv inp y ∧
      y.regs numStates = H.base.numStates ∧
      ∃ up, (∀ u < H.base.numStates, 0 < u → up u = stateUp inp.patterns H.base u) ∧
        HOGMem inp H B rCard up H.marked (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          y.mem := by
  dsimp only
  intro hM hns
  set H := HTrie.build inp.patterns
  set B := PBFS.build H.base inp.alphabetSize
  have hbase : H.base = PTrie.build inp.patterns := HTrie.build_base_eq inp.patterns
  obtain ⟨hT, _, hnode, _, _⟩ := hbase ▸ build_trie_spec inp.patterns inp.alphabetSize hv
  have hpat_eq := inp.patBase_add_length_encodePatterns
  obtain ⟨x₀, he₀, hns₀, hr0₀, hr1₀, hmem₀⟩ :
      ∃ x₀, ExecWithin (B := .standard) w (ram[ r0 ← #0; r1 ← patBase ]) x x₀ 2 ∧
        x₀.regs numStates = H.base.numStates ∧ x₀.regs r0 = 0 ∧ x₀.regs r1 = inp.patBase ∧
        x₀.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hL.h_patBase, hns]
    exact ⟨by wram_simp [hns], by wram_simp, by wram_simp, by wram_simp⟩
  have hL₀ := hL.of_preserves he₀ (by decide)
  obtain ⟨y, he₁, hLy, hnsy, up', _, hup_all, hMy⟩ :=
    exec_hogUpPatLoop inp w hv hw inp.patterns 0 (fun _ => 0) x₀ (Nat.zero_add _)
      (fun _ h => h) (fun _ _ _ => Or.inr rfl) hL₀ (hmem₀ ▸ hM) hns₀ hr0₀
      (by rw [hr1₀]; exact hpat_eq) (by rw [hr1₀, hmem₀]; exact hM.pats)
  refine ⟨y, (he₀.seq he₁).mono (by omega), hLy, hnsy, up', fun u hu hu0 => ?_, hMy⟩
  rcases hnode u hu with hnil | ⟨p, hp, hupref⟩
  · exact absurd hnil (hT.str_ne_nil u hu0 hu)
  · exact hup_all p hp u hu hu0 hupref

end Papers.arxiv_2102_12824

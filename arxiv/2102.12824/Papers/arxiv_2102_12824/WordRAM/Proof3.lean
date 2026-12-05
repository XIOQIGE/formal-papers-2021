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
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Structured
public import Papers.arxiv_2102_12824.WordRAM.Code
public import Papers.arxiv_2102_12824.WordRAM.Codec
public import Papers.arxiv_2102_12824.WordRAM.Mem
public import Papers.arxiv_2102_12824.WordRAM.Model

import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Word-RAM Verification of Phases 5–6 (Algorithm 1 Marking & BFS Contraction)

Machine-checked Word-RAM execution proofs for Phases 5 and 6 of `buildHOGCode`:

* **Phase 5** (`exec_hogMark`): runs Algorithm 1's `for i / while u ≠ root` marking pass using the
  `childSum` accumulator (`main.tex:261-276`), proving `marked[u] = hogMarkFn inp.patterns H.base u`
  for every `u < numStates` in `≤ 40 * ‖P‖ + 16 * |P| + 4` instructions.
* **Phase 6** (`exec_hogContractAndEmit`): performs the single BFS-order contraction of unmarked
  trie nodes and emits the flat length-prefixed encoding `encodeHOG inp` at `HOGReg.out` in
  `≤ 42 * maxS + 25` instructions while preserving `hi_zero` (all writes `< inp.spaceBound`).

## Main results

* `Papers.«arxiv-2102.12824».exec_hogMark`
* `Papers.«arxiv-2102.12824».exec_hogContractAndEmit`
-/

public section

namespace Papers.arxiv_2102_12824

open Cslib.WordRAM
open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.Algorithms.WordRAM.AhoCorasick
open HOGReg

/-! ## Phase 5: Algorithm 1 marking loop (`exec_hogMark`) -/

private theorem exec_hogWalkPatLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) {rCard up marked childSum : ℕ → ℕ} :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    ∀ (cs : List ℕ) (u : ℕ) (x : Data 36),
      (∀ a ∈ cs, a < inp.alphabetSize) →
      u < H.base.numStates →
      IsNode inp.patterns (H.base.strOf u ++ cs) →
      HOGLayoutInv inp x →
      HOGMem inp H B rCard up marked childSum (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
      x.regs numStates = H.base.numStates →
      x.regs r0 < inp.patterns.length →
      x.regs r1 + cs.length ≤ inp.trieBase →
      x.regs r2 = cs.length →
      x.regs r3 = u →
      Block.HoldsList (x.regs r1) cs x.mem →
      ∃ y, ExecWithin w (.loop (.lt zero r2) hogWalkPatStepCode) x y (11 * cs.length + 2) ∧
        HOGLayoutInv inp y ∧
        y.regs numStates = H.base.numStates ∧
        y.regs r0 = x.regs r0 ∧
        y.regs r1 = x.regs r1 + cs.length ∧
        y.regs r3 < H.base.numStates ∧
        H.base.strOf (y.regs r3) = H.base.strOf u ++ cs ∧
        y.mem = x.mem := by
  dsimp only
  set H := HTrie.build inp.patterns
  set B := PBFS.build H.base inp.alphabetSize
  have hbase : H.base = PTrie.build inp.patterns := HTrie.build_base_eq inp.patterns
  obtain ⟨hT, hT_maxS, _, _, _⟩ := hbase ▸ build_trie_spec inp.patterns inp.alphabetSize hv
  have hT_maxS' : H.base.numStates ≤ inp.maxS := hT_maxS
  have hchar := hbase ▸ trie_char_pos_iff inp.patterns inp.alphabetSize hv
  obtain ⟨_, _, _, hmul_le, htr_le⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro cs
  induction cs with
  | nil =>
    intro u x _ hu _ hL _ hns _ _ hr2 hr3 _
    have hstop : ¬(Cond.lt zero r2).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr2, List.length_nil]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hns, rfl, by simp,
      hr3.symm ▸ hu, by rw [hr3, List.append_nil], rfl⟩
  | cons c cs ih =>
    intro u x hcs hu hnode hL hM hns hr0 hr1 hr2 hr3 hcs_m
    have hc : c < inp.alphabetSize := hcs c List.mem_cons_self
    have hcs' : ∀ a ∈ cs, a < inp.alphabetSize := fun a ha => hcs a (List.mem_cons_of_mem c ha)
    have hcond : (Cond.lt zero r2).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr2, List.length_cons]; omega
    have hread_c : x.mem (x.regs r1) = c := by
      have h0 := hcs_m.get 0 (by simp)
      simpa [Block.read] using h0
    have hcs_tail : Block.HoldsList (x.regs r1 + 1) cs x.mem := by
      intro ⟨i, hi⟩
      dsimp only at hi
      have h1 := hcs_m.get (i + 1) (by simp only [List.length_cons]; omega)
      simpa [Block.read, Nat.add_assoc, Nat.add_comm 1 i] using h1
    have hmul_uc :=
      Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt (show u < inp.maxS by omega) hc
    have htrie_read : x.mem (inp.trieBase + (u * inp.alphabetSize + c)) = H.base.trie u c := by
      rw [← Nat.add_assoc]; exact hM.trie_cell u (by omega) c hc
    have hnode_c : IsNode inp.patterns (H.base.strOf u ++ [c]) :=
      hnode.of_prefix (by
        rw [show H.base.strOf u ++ c :: cs = (H.base.strOf u ++ [c]) ++ cs by simp]
        exact List.prefix_append _ _)
    set u' := H.base.trie u c
    have hu'_pos : 0 < u' := (hchar u hu c hc).mp hnode_c
    have hu'_lt : u' < H.base.numStates := hT.trie_lt u hu c hc
    have hu'_str : H.base.strOf u' = H.base.strOf u ++ [c] :=
      ((hT.trie_spec u hu c hc).resolve_left hu'_pos.ne').2
    obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hmem₁⟩ :=
      exec_hogWalkPatStepCode hL hns (by simpa only [List.length_cons] using hr2) hr3
        hread_c htrie_read
        (hfit_le (x.regs r1 + 1) (by simp only [List.length_cons] at hr1; omega))
        (hfit_le cs.length (by simp only [List.length_cons] at hr1; omega))
        (hfit_le (u * inp.alphabetSize) (by omega))
        (hfit_le (u * inp.alphabetSize + c) (by omega))
        (inp.fits_of_lt_reg hw 2 (Nat.add_le_add_left hmul_uc.le inp.trieBase))
    have hL₁ := hL.of_preserves he₁ (by decide)
    obtain ⟨y, he₂, hLy, hnsy, hr0y, hr1y, hr3y_lt, hr3y_str, hmem₂⟩ :=
      ih u' x₁ hcs' hu'_lt (by rwa [hu'_str, List.append_assoc, List.singleton_append])
        hL₁ (hmem₁ ▸ hM) hns₁ (hr0₁.symm ▸ hr0)
        (by rw [hr1₁]; simp only [List.length_cons] at hr1; omega) hr2₁ hr3₁
        (hr1₁ ▸ hmem₁ ▸ hcs_tail)
    refine ⟨y, (ExecWithin.loop_iter hcond he₁ he₂).mono (by simp only [List.length_cons]; omega),
      hLy, hnsy, hr0y.trans hr0₁, ?_, hr3y_lt, ?_, hmem₂.trans hmem₁⟩
    · rw [hr1y, hr1₁, List.length_cons]; omega
    · rwa [hu'_str, List.append_assoc, List.singleton_append] at hr3y_str

/-- Invariant for `childSum` during Phase 5's `while u > 0` loop on `failurePath P p`. -/
private def ChildSumInv (P : List (List ℕ)) (H : HTrie) (p : List ℕ) (k : ℕ)
    (childSum : ℕ → ℕ) : Prop :=
  (∀ v < H.base.numStates,
    (∀ j, k ≤ j → (hj : j + 1 < (failurePath P p).length) →
      H.base.strOf v ≠ (failurePath P p)[j]'(Nat.lt_of_succ_lt hj)) →
    childSum v = 0) ∧
  (∀ j, k ≤ j → (hj : j + 1 < (failurePath P p).length) →
    ∀ v < H.base.numStates, H.base.strOf v = (failurePath P p)[j]'(Nat.lt_of_succ_lt hj) →
      childSum v =
        ∑ m ∈ (Finset.range k).filter
            (fun m => up P ((failurePath P p).getD m []) =
              some ((failurePath P p)[j]'(Nat.lt_of_succ_lt hj))),
          (properPrefixSet P ((failurePath P p).getD m [])).card)

private theorem phase56Setup (inp : HOGInput) (hv : inp.Valid)
    (P : List (List ℕ)) (H : HTrie) (B : PBFS)
    (hP : P = inp.patterns) (hH : H = HTrie.build P)
    (hB : B = PBFS.build H.base inp.alphabetSize) :
    H.base = PTrie.build P ∧ TreeInv inp.alphabetSize H.base ∧ H.base.numStates ≤ inp.maxS ∧
    AutomatonInv P inp.alphabetSize H.base B ∧ HTrieExtraInv P H ∧
    B.qTail = H.base.numStates - 1 ∧
    (∀ i < B.qTail, 0 < B.queue i ∧ B.queue i < H.base.numStates) ∧
    (∀ i < B.qTail, ∀ j < B.qTail, B.queue i = B.queue j → i = j) := by
  subst hP hH hB
  have hbase : (HTrie.build inp.patterns).base = PTrie.build inp.patterns :=
    HTrie.build_base_eq inp.patterns
  obtain ⟨hT, hT_maxS, _, _, _⟩ := hbase ▸ build_trie_spec inp.patterns inp.alphabetSize hv
  have hAuto := hbase ▸ build_bfs_spec inp.patterns inp.alphabetSize hv
  have hE := HTrie.build_spec inp.patterns inp.alphabetSize hv
  obtain ⟨hqTail, hq_bounds, hq_inj, _, _⟩ :=
    hbase ▸ bfs_queue_spec inp.patterns inp.alphabetSize hv
  exact ⟨hbase, hT, hT_maxS, hAuto, hE, hqTail, hq_bounds, hq_inj⟩

private theorem exec_hogMarkWhileLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) {rCard upArr : ℕ → ℕ}
    (hrc : ∀ u < (HTrie.build inp.patterns).base.numStates,
      rCard u = (properPrefixSet inp.patterns ((HTrie.build inp.patterns).base.strOf u)).card)
    (hup : ∀ u < (HTrie.build inp.patterns).base.numStates, 0 < u →
      upArr u = stateUp inp.patterns (HTrie.build inp.patterns).base u)
    {p : List ℕ} :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    ∀ (rem k u : ℕ) (marked childSum : ℕ → ℕ) (x : Data 36),
      k + rem = (failurePath inp.patterns p).length - 1 →
      (hk : k < (failurePath inp.patterns p).length) →
      u < H.base.numStates →
      H.base.strOf u = (failurePath inp.patterns p)[k]'hk →
      (∀ v < H.base.numStates, marked v = 0 ∨ marked v = 1) →
      ChildSumInv inp.patterns H p k childSum →
      (∀ v, H.base.numStates ≤ v → childSum v = 0) →
      HOGLayoutInv inp x →
      HOGMem inp H B rCard upArr marked childSum (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
      x.regs numStates = H.base.numStates →
      x.regs r0 < inp.patterns.length →
      x.regs r1 ≤ inp.trieBase →
      x.regs r3 = u →
      ∃ y, ExecWithin w (.loop (.lt zero r3) hogMarkWhileStepCode) x y (26 * rem + 2) ∧
        HOGLayoutInv inp y ∧
        y.regs numStates = H.base.numStates ∧
        y.regs r0 = x.regs r0 ∧ y.regs r1 = x.regs r1 ∧
        (∀ a < inp.trieBase, y.mem a = x.mem a) ∧
        ∃ marked' childSum',
          (∀ v, childSum' v = 0) ∧
          (∀ v < H.base.numStates, marked' v = 0 ∨ marked' v = 1) ∧
          (∀ v < H.base.numStates, marked' v = 1 ↔
            marked v = 1 ∨
              ∃ (j : ℕ) (hj : j + 1 < (failurePath inp.patterns p).length),
                k ≤ j ∧ (auxSet inp.patterns p j 0).Nonempty ∧
                  H.base.strOf v = (failurePath inp.patterns p)[j]'(Nat.lt_of_succ_lt hj)) ∧
          HOGMem inp H B rCard upArr marked' childSum' (fun _ => 0) (fun _ => 0) (fun _ => 0)
            y.mem := by
  dsimp only
  set P := inp.patterns
  have hP_len : P.length = inp.patterns.length := rfl
  set H := HTrie.build P
  set B := PBFS.build H.base inp.alphabetSize
  obtain ⟨hbase, hT, hT_maxS', hAuto, _, _, _, _⟩ := phase56Setup inp hv P H B rfl rfl rfl
  obtain ⟨_, _, hplen_le, _, _⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro rem
  induction rem with
  | zero =>
    intro k u marked childSum x hsum hk hu hustr hmk01 hcs hcs_oob hL hM hns _ _ hr3
    have hk_last : k = (failurePath P p).length - 1 := by omega
    have hlast := failurePath_getLast P p
    rw [List.getLast_eq_getElem] at hlast
    have hu_nil : H.base.strOf u = [] := hustr.trans (by simpa [hk_last] using hlast)
    have hu0 : u = 0 := hT.str_inj u hu 0 hT.one_le (hu_nil.trans hT.str_zero.symm)
    have hstop : ¬(Cond.lt zero r3).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr3, hu0]; omega
    refine ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hns, rfl, rfl,
      fun _ _ => rfl, marked, childSum, fun v => ?_, hmk01, fun v _ => ?_, hM⟩
    · rcases lt_or_ge v H.base.numStates with hv | hv
      · exact hcs.1 v hv fun j hkj hj => by omega
      · exact hcs_oob v hv
    · simp only [iff_self_or]
      rintro ⟨j, hj, hkj, -, -⟩; omega
  | succ rem' ih =>
    intro k u marked childSum x hsum hk hu hustr hmk01 hcs hcs_oob hL hM hns hr0 hr1 hr3
    have hk1 : k + 1 < (failurePath P p).length := by omega
    have hu_str_ne : H.base.strOf u ≠ [] := hustr.symm ▸ failurePath_getElem_ne_nil P p hk1
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hz => hu_str_ne (hz ▸ hT.str_zero)
    have hcond : (Cond.lt zero r3).Holds x := by
      simp only [Cond.holds_lt, hL.h_zero, hr3]; exact hu_pos
    have hrc_u : rCard u = (properPrefixSet P ((failurePath P p)[k]'hk)).card := by
      rw [hrc u hu, hustr]
    have hcs_u : childSum u =
        ∑ m ∈ (Finset.range k).filter
            (fun m => up P ((failurePath P p).getD m []) = some ((failurePath P p)[k]'hk)),
          (properPrefixSet P ((failurePath P p).getD m [])).card :=
      hcs.2 k le_rfl hk1 u hu hustr
    have hadd_u := card_auxSet_zero_add_sum_up P p hk
    have hcs_le_rc : childSum u ≤ rCard u := by omega
    have hval_eq : rCard u - childSum u = (auxSet P p k 0).card := by omega
    have hrc_le_P : rCard u ≤ P.length := by
      rw [hrc_u]; exact (Finset.card_le_univ _).trans (by simp)
    -- Target `wSt = upArr u = stateUp P H.base u` and next state `fu = B.fail u`.
    set wSt := upArr u
    have hw_eq_stateUp : wSt = stateUp P H.base u := hup u hu hu_pos
    obtain ⟨hw_lt, hw_up_str, _, _⟩ := hbase ▸ stateUp_spec P inp.alphabetSize hv u
      (hbase ▸ hu) hu_pos
    have hw_lt' : wSt < H.base.numStates := hw_eq_stateUp.symm ▸ hw_lt
    have hw_up_str' : up P ((failurePath P p)[k]'hk) = some (H.base.strOf wSt) := by
      rw [← hustr, hw_eq_stateUp]; exact hw_up_str
    obtain ⟨q, hq_lt, hkq, hq_up⟩ := exists_index_of_up_failurePath P p hk1
    have hw_str_q : H.base.strOf wSt = (failurePath P p)[q]'hq_lt :=
      Option.some.inj (hw_up_str'.symm.trans hq_up)
    obtain ⟨hfu_lt, hfu_str, _⟩ := hAuto.fail_spec u hu hu_pos
    have hfu_str_k1 : H.base.strOf (B.fail u) = (failurePath P p)[k + 1]'hk1 := by
      rw [hfu_str, hustr, failurePath_getElem_succ P p hk1]
    -- Read cells for symbolic execution.
    have hread_rc : x.mem (inp.rCardBase + u) = rCard u := hM.rCard_cell u (by omega)
    have hread_cs : x.mem (inp.childSumBase + u) = childSum u := hM.childSum_cell u (by omega)
    have hread_up : x.mem (inp.upBase + u) = wSt := hM.up_cell u (by omega)
    have hread_fail : x.mem (inp.failBase + u) = B.fail u := hM.fail_cell u (by omega)
    -- Step A1: load `r4 := rCard[u]`, `r5 := &childSum[u]`, `r6 := childSum[u]`, `r7 := r4 - r6`.
    obtain ⟨x₀, heA1, hns₀, hr0₀, hr1₀, hr3₀, hr4₀, hr5₀, hr7₀, hmem₀⟩ :
        ∃ x₀, ExecWithin (B := .standard) w
            (ram[ r4 ← rCardBase + r3; r4 ← *r4; r5 ← childSumBase + r3; r6 ← *r5;
                  r7 ← r4 - r6 ]) x x₀ 5 ∧
          x₀.regs numStates = H.base.numStates ∧
          x₀.regs r0 = x.regs r0 ∧ x₀.regs r1 = x.regs r1 ∧ x₀.regs r3 = u ∧
          x₀.regs r4 = rCard u ∧ x₀.regs r5 = inp.childSumBase + u ∧
          x₀.regs r7 = rCard u - childSum u ∧ x₀.mem = x.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hL.h_rCardBase, hL.h_childSumBase, hns, hr3, hread_rc, hread_cs, hcs_le_rc,
        inp.fits_of_lt_reg hw 10 (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.rCardBase),
        inp.fits_of_lt_reg hw 14
          (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.childSumBase),
        hfit_le (rCard u - childSum u) (by omega)]
      exact ⟨by wram_simp [hns], by wram_simp, by wram_simp, by wram_simp [hr3],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    have hL₀ := hL.of_preserves heA1 (by decide)
    -- Step A2: conditionally mark `u` if `0 < r7`.
    set marked₁ := if 0 < rCard u - childSum u then Function.update marked u 1 else marked
    have hstepA2 :
        ∃ x₁, ExecWithin (B := .standard) w
            (.branch (.lt zero r7) (ram[ r8 ← markedBase + r3; *r8 ← one ]) (ram[ r8 ← #0 ]))
            x₀ x₁ 5 ∧
          HOGLayoutInv inp x₁ ∧
          HOGMem inp H B rCard upArr marked₁ childSum (fun _ => 0) (fun _ => 0) (fun _ => 0)
            x₁.mem ∧
          x₁.regs numStates = H.base.numStates ∧
          x₁.regs r0 = x.regs r0 ∧ x₁.regs r1 = x.regs r1 ∧ x₁.regs r3 = u ∧
          x₁.regs r4 = rCard u ∧ x₁.regs r5 = inp.childSumBase + u ∧
          (∀ a < inp.trieBase, x₁.mem a = x.mem a) := by
      by_cases hval : 0 < rCard u - childSum u
      · obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr3₁, hr4₁, hr5₁, hmem₁⟩ :
            ∃ x₁, ExecWithin (B := .standard) w
                (.branch (.lt zero r7) (ram[ r8 ← markedBase + r3; *r8 ← one ])
                  (ram[ r8 ← #0 ])) x₀ x₁ 5 ∧
              x₁.regs numStates = H.base.numStates ∧
              x₁.regs r0 = x.regs r0 ∧ x₁.regs r1 = x.regs r1 ∧ x₁.regs r3 = u ∧
              x₁.regs r4 = rCard u ∧ x₁.regs r5 = inp.childSumBase + u ∧
              x₁.mem = Function.update x.mem (inp.markedBase + u) 1 := by
          refine WP.exists_execWithin ?_
          wram_exec [hL₀.h_zero, hL₀.h_one, hL₀.h_markedBase, hns₀, hr0₀, hr1₀, hr3₀, hr4₀, hr5₀,
            hr7₀, hval,
            inp.fits_of_lt_reg hw 13
              (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.markedBase)]
          exact ⟨by wram_simp [hns₀], by wram_simp [hr0₀], by wram_simp [hr1₀],
            by wram_simp [hr3₀], by wram_simp [hr4₀], by wram_simp [hr5₀],
            by wram_simp [hmem₀]⟩
        exact ⟨x₁, he₁, hL₀.of_preserves he₁ (by decide),
          by rw [hmem₁]; dsimp only [marked₁]; simp only [hval, ↓reduceIte]
             exact hM.write_marked (u₀ := u) (v := 1) (by omega),
          hns₁, hr0₁, hr1₁, hr3₁, hr4₁, hr5₁,
          fun a ha => by
            rw [hmem₁]
            exact Function.update_of_ne (inp.ne_of_lt_trieBase ha 12 (by decide) inp.markedBase _)
              _ _⟩
      · obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr3₁, hr4₁, hr5₁, hmem₁⟩ :
            ∃ x₁, ExecWithin (B := .standard) w
                (.branch (.lt zero r7) (ram[ r8 ← markedBase + r3; *r8 ← one ])
                  (ram[ r8 ← #0 ])) x₀ x₁ 5 ∧
              x₁.regs numStates = H.base.numStates ∧
              x₁.regs r0 = x.regs r0 ∧ x₁.regs r1 = x.regs r1 ∧ x₁.regs r3 = u ∧
              x₁.regs r4 = rCard u ∧ x₁.regs r5 = inp.childSumBase + u ∧
              x₁.mem = x.mem := by
          refine WP.exists_execWithin ?_
          wram_exec [hL₀.h_zero, hns₀, hr0₀, hr1₀, hr3₀, hr4₀, hr5₀, hr7₀, hval]
          exact ⟨by wram_simp [hns₀], by wram_simp [hr0₀], by wram_simp [hr1₀],
            by wram_simp [hr3₀], by wram_simp [hr4₀], by wram_simp [hr5₀],
            by wram_simp [hmem₀]⟩
        exact ⟨x₁, he₁, hL₀.of_preserves he₁ (by decide),
          by rw [hmem₁]; dsimp only [marked₁]; simp only [hval, ↓reduceIte]; exact hM,
          hns₁, hr0₁, hr1₁, hr3₁, hr4₁, hr5₁, fun _ _ => congrFun hmem₁ _⟩
    obtain ⟨x₁, heA2, hL₁, hM₁, hns₁, hr0₁, hr1₁, hr3₁, hr4₁, hr5₁, hlowA⟩ := hstepA2
    -- Step B: clear `childSum[u] := 0`, read `wSt = up[u]`, conditionally add `rCard u` to
    -- `childSum[wSt]`, and advance `r3 := fail[u]`.
    set csClear := Function.update childSum u 0
    set childSum₁ :=
      if 0 < wSt then Function.update csClear wSt (csClear wSt + rCard u) else csClear
    have hwu_ne : wSt ≠ u := by
      intro heq
      have := failurePath_length_strictAnti P p hkq hq_lt
      rw [← hw_str_q, heq, hustr] at this; omega
    have hcs_w_bound : 0 < wSt → csClear wSt + rCard u ≤ P.length := by
      intro hw_pos
      have hq1 : q + 1 < (failurePath P p).length := by
        by_contra hge
        have hq_last : q = (failurePath P p).length - 1 := by omega
        have hlast := failurePath_getLast P p
        rw [List.getLast_eq_getElem] at hlast
        have : H.base.strOf wSt = [] := hw_str_q.trans (by simpa [hq_last] using hlast)
        exact hT.str_ne_nil wSt hw_pos hw_lt' this
      have hcs_w : csClear wSt =
          ∑ m ∈ (Finset.range k).filter
              (fun m => up P ((failurePath P p).getD m []) = some ((failurePath P p)[q]'hq_lt)),
            (properPrefixSet P ((failurePath P p).getD m [])).card := by
        rw [show csClear wSt = childSum wSt from Function.update_of_ne hwu_ne _ _]
        exact hcs.2 q hkq.le hq1 wSt hw_lt' hw_str_q
      have hsub_range : (Finset.range (k + 1)).filter
            (fun m => up P ((failurePath P p).getD m []) = some ((failurePath P p)[q]'hq_lt)) ⊆
          (Finset.range q).filter
            (fun m => up P ((failurePath P p).getD m []) = some ((failurePath P p)[q]'hq_lt)) :=
        Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_of_lt hkq))
      have hgetK : (failurePath P p).getD k [] = (failurePath P p)[k]'hk := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
      have hsum_k1 : csClear wSt + rCard u =
          ∑ m ∈ (Finset.range (k + 1)).filter
              (fun m => up P ((failurePath P p).getD m []) = some ((failurePath P p)[q]'hq_lt)),
            (properPrefixSet P ((failurePath P p).getD m [])).card := by
        have hcond_k : up P ((failurePath P p).getD k []) = some ((failurePath P p)[q]'hq_lt) := by
          rw [hgetK]; exact hq_up
        rw [Finset.range_add_one, Finset.filter_insert]
        simp only [hcond_k, ↓reduceIte]
        rw [Finset.sum_insert (by simp), hcs_w, hgetK, hrc_u, Nat.add_comm]
      have hsum_le_q := Finset.sum_le_sum_of_subset hsub_range
        (f := fun m => (properPrefixSet P ((failurePath P p).getD m [])).card)
      have hadd_q := card_auxSet_zero_add_sum_up P p hq_lt
      have hRq_le : (properPrefixSet P ((failurePath P p)[q]'hq_lt)).card ≤ P.length :=
        (Finset.card_le_univ _).trans (by simp)
      omega
    have hread_up₁ : x₁.mem (inp.upBase + u) = wSt := hM₁.up_cell u (by omega)
    have hstepB :
        ∃ x₂, ExecWithin (B := .standard) w
            (.seq (ram[ *r5 ← zero; r8 ← upBase + r3; r8 ← *r8 ])
              (.seq
                (.branch (.lt zero r8)
                  (ram[ r9 ← childSumBase + r8; r6 ← *r9; r6 ← r6 + r4; *r9 ← r6 ])
                  (ram[ r6 ← #0 ]))
                (ram[ r8 ← failBase + r3; r3 ← *r8 ]))) x₁ x₂ 14 ∧
          HOGLayoutInv inp x₂ ∧
          HOGMem inp H B rCard upArr marked₁ childSum₁ (fun _ => 0) (fun _ => 0) (fun _ => 0)
            x₂.mem ∧
          x₂.regs numStates = H.base.numStates ∧
          x₂.regs r0 = x.regs r0 ∧ x₂.regs r1 = x.regs r1 ∧ x₂.regs r3 = B.fail u ∧
          (∀ a < inp.trieBase, x₂.mem a = x₁.mem a) := by
      have hread_fail₁ : x₁.mem (inp.failBase + u) = B.fail u := hM₁.fail_cell u (by omega)
      have hup_ne_cs : inp.upBase + u ≠ inp.childSumBase + u :=
        inp.reg_ne (i := 10) (j := 13) (by decide)
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega : u < inp.maxS) _⟩
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega : u < inp.maxS) _⟩
      have hfail_ne_cs : ∀ v < inp.maxS, inp.failBase + u ≠ inp.childSumBase + v := fun v hv =>
        inp.reg_ne (i := 6) (j := 13) (by decide)
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega : u < inp.maxS) _⟩
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hv _⟩
      by_cases hw_pos : 0 < wSt
      · have hcs_w_ne : inp.childSumBase + wSt ≠ inp.childSumBase + u := by omega
        have hread_csw_cell : x₁.mem (inp.childSumBase + wSt) = csClear wSt := by
          rw [hM₁.childSum_cell wSt (by omega)]
          dsimp only [csClear]
          rw [Function.update_of_ne hwu_ne]
        have hbd := hcs_w_bound hw_pos
        obtain ⟨x₂, he₂, hns₂, hr0₂, hr1₂, hr3₂, hmem₂⟩ :
            ∃ x₂, ExecWithin (B := .standard) w
                (.seq (ram[ *r5 ← zero; r8 ← upBase + r3; r8 ← *r8 ])
                  (.seq
                    (.branch (.lt zero r8)
                      (ram[ r9 ← childSumBase + r8; r6 ← *r9; r6 ← r6 + r4; *r9 ← r6 ])
                      (ram[ r6 ← #0 ]))
                    (ram[ r8 ← failBase + r3; r3 ← *r8 ]))) x₁ x₂ 14 ∧
              x₂.regs numStates = H.base.numStates ∧
              x₂.regs r0 = x.regs r0 ∧ x₂.regs r1 = x.regs r1 ∧ x₂.regs r3 = B.fail u ∧
              x₂.mem = Function.update
                (Function.update x₁.mem (inp.childSumBase + u) 0)
                (inp.childSumBase + wSt) (csClear wSt + rCard u) := by
          refine WP.exists_execWithin ?_
          wram_exec [hL₁.h_zero, hL₁.h_upBase, hL₁.h_childSumBase, hL₁.h_failBase,
            hns₁, hr0₁, hr1₁, hr3₁, hr4₁, hr5₁, hread_up₁, hw_pos, hread_csw_cell, hread_fail₁,
            Data.set_mem_apply, Data.write_mem_of_ne hup_ne_cs, Data.write_mem_of_ne hcs_w_ne,
            Data.write_mem_of_ne (hfail_ne_cs wSt (by omega)),
            Data.write_mem_of_ne (hfail_ne_cs u (by omega)),
            inp.fits_of_lt_reg hw 11 (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.upBase),
            inp.fits_of_lt_reg hw 14
              (Nat.add_le_add_left (by omega : wSt ≤ inp.maxS) inp.childSumBase),
            hfit_le (csClear wSt + rCard u) (by omega),
            inp.fits_of_lt_reg hw 7 (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.failBase)]
          exact ⟨by wram_simp [hns₁], by wram_simp [hr0₁], by wram_simp [hr1₁],
            by wram_simp, by wram_simp⟩
        have hM₂ := (hM₁.write_childSum (u₀ := u) (v := 0) (by omega)).write_childSum
          (u₀ := wSt) (v := csClear wSt + rCard u) (by omega)
        exact ⟨x₂, he₂, hL₁.of_preserves he₂ (by decide),
          by rw [hmem₂]; dsimp only [childSum₁]; simp only [hw_pos, ↓reduceIte]; exact hM₂,
          hns₂, hr0₂, hr1₂, hr3₂,
          fun a ha => by
            rw [hmem₂,
              Function.update_of_ne (inp.ne_of_lt_trieBase ha 13 (by decide) inp.childSumBase _),
              Function.update_of_ne (inp.ne_of_lt_trieBase ha 13 (by decide) inp.childSumBase _)]⟩
      · have hw0 : wSt = 0 := by omega
        obtain ⟨x₂, he₂, hns₂, hr0₂, hr1₂, hr3₂, hmem₂⟩ :
            ∃ x₂, ExecWithin (B := .standard) w
                (.seq (ram[ *r5 ← zero; r8 ← upBase + r3; r8 ← *r8 ])
                  (.seq
                    (.branch (.lt zero r8)
                      (ram[ r9 ← childSumBase + r8; r6 ← *r9; r6 ← r6 + r4; *r9 ← r6 ])
                      (ram[ r6 ← #0 ]))
                    (ram[ r8 ← failBase + r3; r3 ← *r8 ]))) x₁ x₂ 14 ∧
              x₂.regs numStates = H.base.numStates ∧
              x₂.regs r0 = x.regs r0 ∧ x₂.regs r1 = x.regs r1 ∧ x₂.regs r3 = B.fail u ∧
              x₂.mem = Function.update x₁.mem (inp.childSumBase + u) 0 := by
          refine WP.exists_execWithin ?_
          wram_exec [hL₁.h_zero, hL₁.h_upBase, hL₁.h_failBase,
            hns₁, hr0₁, hr1₁, hr3₁, hr4₁, hr5₁, hread_up₁, hw0, hread_fail₁,
            Data.set_mem_apply, Data.write_mem_of_ne hup_ne_cs,
            Data.write_mem_of_ne (hfail_ne_cs u (by omega)),
            inp.fits_of_lt_reg hw 11 (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.upBase),
            inp.fits_of_lt_reg hw 7 (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.failBase)]
          exact ⟨by wram_simp [hns₁], by wram_simp [hr0₁], by wram_simp [hr1₁],
            by wram_simp, by wram_simp⟩
        have hM₂ := hM₁.write_childSum (u₀ := u) (v := 0) (by omega)
        exact ⟨x₂, he₂, hL₁.of_preserves he₂ (by decide),
          by rw [hmem₂]; dsimp only [childSum₁]; simp only [hw_pos, ↓reduceIte]; exact hM₂,
          hns₂, hr0₂, hr1₂, hr3₂,
          fun a ha => by
            rw [hmem₂]
            exact Function.update_of_ne (inp.ne_of_lt_trieBase ha 13 (by decide) inp.childSumBase _)
              _ _⟩
    obtain ⟨x₂, heB, hL₂, hM₂, hns₂, hr0₂, hr1₂, hr3₂, hlowB⟩ := hstepB
    -- Establish `ChildSumInv` at `k + 1`.
    have hgetK : (failurePath P p).getD k [] = (failurePath P p)[k]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    have hcs₁ : ChildSumInv P H p (k + 1) childSum₁ := by
      refine ⟨fun v hv hvout => ?_, fun j hkj hj v hv hvstr => ?_⟩
      · have hvw_ne : 0 < wSt → v ≠ wSt := by
          intro hw_pos hvw
          subst v
          have hq1 : q + 1 < (failurePath P p).length := by
            by_contra hge
            have hq_last : q = (failurePath P p).length - 1 := by omega
            have hlast := failurePath_getLast P p
            rw [List.getLast_eq_getElem] at hlast
            exact hT.str_ne_nil wSt hw_pos hw_lt' (hw_str_q.trans (by simpa [hq_last] using hlast))
          exact hvout q (Nat.succ_le_of_lt hkq) hq1 hw_str_q
        dsimp only [childSum₁, csClear]
        split_ifs with hw_pos
        · rw [Function.update_of_ne (hvw_ne hw_pos)]
          by_cases hvu : v = u
          · subst v; exact Function.update_self _ _ _
          · rw [Function.update_of_ne hvu]
            exact hcs.1 v hv fun j hkj hj => by
              rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
              · intro heq; exact hvu (hT.str_inj v hv u hu (heq.trans hustr.symm))
              · exact hvout j hlt hj
        · by_cases hvu : v = u
          · subst v; exact Function.update_self _ _ _
          · rw [Function.update_of_ne hvu]
            exact hcs.1 v hv fun j hkj hj => by
              rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
              · intro heq; exact hvu (hT.str_inj v hv u hu (heq.trans hustr.symm))
              · exact hvout j hlt hj
      · have hv_ne_u : v ≠ u := by
          intro hvu; subst v
          have := failurePath_length_strictAnti P p hkj (Nat.lt_of_succ_lt hj)
          rw [← hustr, hvstr] at this; omega
        have hprev := hcs.2 j (Nat.le_of_succ_le hkj) hj v hv hvstr
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hjq : j = q
        · subst j
          have hv_eq_w : v = wSt := hT.str_inj v hv wSt hw_lt' (hvstr.trans hw_str_q.symm)
          have hw_pos : 0 < wSt := Nat.pos_of_ne_zero fun hw0 =>
            failurePath_getElem_ne_nil P p hj (hw_str_q.symm.trans (hw0 ▸ hT.str_zero))
          have hcond_k :
              up P ((failurePath P p).getD k []) = some ((failurePath P p)[q]'hq_lt) := by
            rw [hgetK]; exact hq_up
          simp only [hcond_k, ↓reduceIte]
          rw [Finset.sum_insert (by simp), hgetK, ← hrc_u, ← hprev, Nat.add_comm]
          dsimp only [childSum₁, csClear]
          simp only [hw_pos, ↓reduceIte]
          rw [hv_eq_w, Function.update_self, Function.update_of_ne hwu_ne]
        · have hnot_up : ¬ (up P ((failurePath P p).getD k []) =
              some ((failurePath P p)[j]'(Nat.lt_of_succ_lt hj))) := by
            rw [hgetK, hq_up]
            intro heq
            have hstr_eq := Option.some.inj heq
            have hnd := nodup_failurePath P p
            rw [List.nodup_iff_injective_getElem] at hnd
            exact hjq (congrArg Fin.val (hnd (a₁ := ⟨q, hq_lt⟩)
              (a₂ := ⟨j, Nat.lt_of_succ_lt hj⟩) hstr_eq)).symm
          simp only [hnot_up, ↓reduceIte]
          rw [← hprev]
          have hvw_ne : v ≠ wSt := by
            intro heq
            have hstr_eq : (failurePath P p)[q]'hq_lt =
                (failurePath P p)[j]'(Nat.lt_of_succ_lt hj) :=
              hw_str_q.symm.trans (heq ▸ hvstr)
            have hnd := nodup_failurePath P p
            rw [List.nodup_iff_injective_getElem] at hnd
            exact hjq (congrArg Fin.val (hnd (a₁ := ⟨q, hq_lt⟩)
              (a₂ := ⟨j, Nat.lt_of_succ_lt hj⟩) hstr_eq)).symm
          dsimp only [childSum₁, csClear]
          split_ifs
          · rw [Function.update_of_ne hvw_ne, Function.update_of_ne hv_ne_u]
          · rw [Function.update_of_ne hv_ne_u]
    have hmk01₁ : ∀ v < H.base.numStates, marked₁ v = 0 ∨ marked₁ v = 1 := by
      intro v hv
      dsimp only [marked₁]
      split_ifs
      · by_cases hvu : v = u
        · subst v; exact Or.inr (Function.update_self _ _ _)
        · rw [Function.update_of_ne hvu]; exact hmk01 v hv
      · exact hmk01 v hv
    have hcs_oob₁ : ∀ v, H.base.numStates ≤ v → childSum₁ v = 0 := by
      intro v hv
      dsimp only [childSum₁, csClear]
      split_ifs
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hcs_oob v hv
      · rw [Function.update_of_ne (by omega)]
        exact hcs_oob v hv
    obtain ⟨y, he_tl, hLy, hnsy, hr0y, hr1y, hlow_tl, marked', childSum', hcs_zero, hmk01',
        hmk_iff, hMy⟩ :=
      ih (k + 1) (B.fail u) marked₁ childSum₁ x₂ (by omega) hk1 hfu_lt hfu_str_k1 hmk01₁ hcs₁
        hcs_oob₁ hL₂ hM₂ hns₂ (hr0₂.symm ▸ hr0) (hr1₂.symm ▸ hr1) hr3₂
    have heStep : ExecWithin w hogMarkWhileStepCode x x₂ 24 :=
      (heA1.seq (heA2.seq heB)).mono (by omega)
    refine ⟨y, (ExecWithin.loop_iter hcond heStep he_tl).mono (by omega),
      hLy, hnsy, hr0y.trans hr0₂, hr1y.trans hr1₂,
      fun a ha => (hlow_tl a ha).trans ((hlowB a ha).trans (hlowA a ha)),
      marked', childSum', hcs_zero, hmk01', fun v hv => ?_, hMy⟩
    rw [hmk_iff v hv]
    constructor
    · rintro (hm₁ | ⟨j, hj, hkj, hne, hvstr⟩)
      · dsimp only [marked₁] at hm₁
        split_ifs at hm₁ with hval
        · by_cases hvu : v = u
          · subst v
            exact Or.inr ⟨k, hk1, le_rfl, Finset.card_pos.mp (hval_eq ▸ hval), hustr⟩
          · rw [Function.update_of_ne hvu] at hm₁; exact Or.inl hm₁
        · exact Or.inl hm₁
      · exact Or.inr ⟨j, hj, Nat.le_of_succ_le hkj, hne, hvstr⟩
    · rintro (hm | ⟨j, hj, hkj, hne, hvstr⟩)
      · left
        dsimp only [marked₁]
        split_ifs
        · by_cases hvu : v = u
          · subst v; exact Function.update_self _ _ _
          · rw [Function.update_of_ne hvu]; exact hm
        · exact hm
      · rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
        · left
          have hvu : v = u := hT.str_inj v hv u hu (hvstr.trans hustr.symm)
          subst v
          dsimp only [marked₁]
          have hpos : 0 < rCard u - childSum u := hval_eq.symm ▸ Finset.card_pos.mpr hne
          simp only [hpos, ↓reduceIte, Function.update_self]
        · exact Or.inr ⟨j, hj, hlt, hne, hvstr⟩

private theorem exec_hogMarkPatLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) {rCard up : ℕ → ℕ}
    (hrc : ∀ u < (HTrie.build inp.patterns).base.numStates,
      rCard u = (properPrefixSet inp.patterns ((HTrie.build inp.patterns).base.strOf u)).card)
    (hup : ∀ u < (HTrie.build inp.patterns).base.numStates, 0 < u →
      up u = stateUp inp.patterns (HTrie.build inp.patterns).base u) :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    ∀ (ps : List (List ℕ)) (idx : ℕ) (marked : ℕ → ℕ) (x : Data 36),
      idx + ps.length = inp.patterns.length →
      (∀ p ∈ ps, p ∈ inp.patterns) →
      (∀ v < H.base.numStates, marked v = 0 ∨ marked v = 1) →
      marked 0 = 1 →
      (∀ p ∈ inp.patterns, ∀ v < H.base.numStates, H.base.strOf v = p → marked v = 1) →
      HOGLayoutInv inp x →
      HOGMem inp H B rCard up marked (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
      x.regs numStates = H.base.numStates →
      x.regs r0 = idx →
      x.regs r1 + (encodePatterns ps).length = inp.trieBase →
      Block.HoldsList (x.regs r1) (encodePatterns ps) x.mem →
      ∃ y, ExecWithin w (.loop (.lt r0 numPat) hogMarkPatStepCode) x y
          (38 * totalLen ps + 12 * ps.length + 2) ∧
        HOGLayoutInv inp y ∧
        y.regs numStates = H.base.numStates ∧
        ∃ marked',
          (∀ v < H.base.numStates, marked' v = 0 ∨ marked' v = 1) ∧
          (∀ v < H.base.numStates, marked' v = 1 ↔
            marked v = 1 ∨ ∃ p ∈ ps, ∃ t ∈ inp.patterns, IsLongestOverlap p t (H.base.strOf v)) ∧
          HOGMem inp H B rCard up marked' (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
            y.mem := by
  dsimp only
  set P := inp.patterns
  have hP_len : P.length = inp.patterns.length := rfl
  set H := HTrie.build P
  set B := PBFS.build H.base inp.alphabetSize
  obtain ⟨_, hT, hT_maxS', _, _, _, _, _⟩ := phase56Setup inp hv P H B rfl rfl rfl
  obtain ⟨_, _, hplen_le, _, htr_le⟩ := inp.basic_bounds
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  intro ps
  induction ps with
  | nil =>
    intro idx marked x hidx _ hmk01 _ _ hL hM hns hr0 _ _
    have hstop : ¬(Cond.lt r0 numPat).Holds x := by
      simp only [Cond.holds_lt, hr0, hL.h_numPat, List.length_nil] at hidx ⊢; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hns, marked, hmk01,
      fun v _ => by simp, hM⟩
  | cons p ps ih =>
    intro idx marked x hidx hps hmk01 hmk0 hmkP hL hM hns hr0 hr1_eq hpat_m
    have hp : p ∈ P := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, q ∈ P := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hcond : (Cond.lt r0 numPat).Holds x := by
      simp only [Cond.holds_lt, hr0, hL.h_numPat, List.length_cons] at hidx ⊢; omega
    have hlen_enc :
        (encodePatterns (p :: ps)).length = 1 + p.length + (encodePatterns ps).length := by
      simp only [encodePatterns, List.length_cons, List.length_append]; omega
    have hread_len : x.mem (x.regs r1) = p.length := holdsList_encodePatterns_head hpat_m
    have hp_holds : Block.HoldsList (x.regs r1 + 1) p x.mem := holdsList_encodePatterns_pat hpat_m
    have hps_holds : Block.HoldsList (x.regs r1 + 1 + p.length) (encodePatterns ps) x.mem :=
      holdsList_encodePatterns_tail hpat_m
    -- Read `r2 := p.length`, `r1 := r1 + 1`, `r3 := 0`.
    obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hmem₁⟩ :
        ∃ x₁, ExecWithin (B := .standard) w (ram[ r2 ← *r1; r1 ← r1 + one; r3 ← #0 ]) x x₁ 3 ∧
          x₁.regs numStates = H.base.numStates ∧ x₁.regs r0 = idx ∧
          x₁.regs r1 = x.regs r1 + 1 ∧ x₁.regs r2 = p.length ∧ x₁.regs r3 = 0 ∧
          x₁.mem = x.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hL.h_one, hns, hr0, hread_len, hfit_le (x.regs r1 + 1) (by omega)]
      exact ⟨by wram_simp [hns], by wram_simp [hr0], by wram_simp, by wram_simp,
        by wram_simp, by wram_simp⟩
    have hL₁ := hL.of_preserves he₁ (by decide)
    -- Walk trie to `u` representing `p`.
    obtain ⟨x₂, he₂, hL₂, hns₂, hr0₂, hr1₂, hu_lt, hu_str, hmem₂⟩ :=
      exec_hogWalkPatLoop inp w hv hw p 0 x₁ (fun a ha => hv p hp a ha) hT.one_le
        (by rw [show (HTrie.build inp.patterns).base.strOf 0 = [] from hT.str_zero,
          List.nil_append]; exact isNode_of_mem hp)
        hL₁ (hmem₁ ▸ hM) hns₁ (by rw [hr0₁]; simp only [List.length_cons] at hidx; omega)
        (by rw [hr1₁]; omega) hr2₁ hr3₁ (hr1₁ ▸ hmem₁ ▸ hp_holds)
    have hu_str' : H.base.strOf (x₂.regs r3) = p := by
      change (HTrie.build inp.patterns).base.strOf (x₂.regs r3) = p
      rw [hu_str, show (HTrie.build inp.patterns).base.strOf 0 = [] from hT.str_zero,
        List.nil_append]
    -- Run Algorithm 1 `while u > 0` loop.
    have hfp_pos := failurePath_length_pos P p
    have hfp_len := failurePath_length_le P p
    have hcs_init : ChildSumInv P H p 0 (fun _ => 0) :=
      ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩
    obtain ⟨x₃, he₃, hL₃, hns₃, hr0₃, hr1₃, hlow₃, marked₁, childSum₁, hcs_z, hmk01₁, hmk₁_iff,
        hM₃⟩ :=
      exec_hogMarkWhileLoop inp w hv hw hrc hup ((failurePath P p).length - 1) 0 (x₂.regs r3)
        marked (fun _ => 0) x₂ (Nat.zero_add _) hfp_pos hu_lt
        (hu_str'.trans (failurePath_getElem_zero P p).symm) hmk01 hcs_init (fun _ _ => rfl)
        hL₂ (hmem₂ ▸ hmem₁ ▸ hM) hns₂
        (by rw [hr0₂, hr0₁]; simp only [List.length_cons] at hidx; omega)
        (by rw [hr1₂, hr1₁]; omega) rfl
    have hM₃_zero : HOGMem inp H B rCard up marked₁ (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) x₃.mem :=
      { pats := hM₃.pats
        trie_cell := hM₃.trie_cell
        delta_cell := hM₃.delta_cell
        parent_cell := hM₃.parent_cell
        depth_cell := hM₃.depth_cell
        patIdx_cell := hM₃.patIdx_cell
        fail_cell := hM₃.fail_cell
        queue_cell := hM₃.queue_cell
        leafCnt_cell := hM₃.leafCnt_cell
        rCard_cell := hM₃.rCard_cell
        up_cell := hM₃.up_cell
        marked_cell := hM₃.marked_cell
        childSum_cell := fun v hv_maxS => (hM₃.childSum_cell v hv_maxS).trans (hcs_z v)
        nearAnc_cell := hM₃.nearAnc_cell
        nearFail_cell := hM₃.nearFail_cell
        hogId_cell := hM₃.hogId_cell
        hi_zero := hM₃.hi_zero }
    -- Increment `r0 := r0 + 1`.
    obtain ⟨x₄, he₄, hns₄, hr0₄, hr1₄, hmem₄⟩ :
        ∃ x₄, ExecWithin (B := .standard) w (ram[ r0 ← r0 + one ]) x₃ x₄ 1 ∧
          x₄.regs numStates = H.base.numStates ∧
          x₄.regs r0 = idx + 1 ∧ x₄.regs r1 = x.regs r1 + 1 + p.length ∧
          x₄.mem = x₃.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hL₃.h_one, hns₃, hr0₃, hr0₂, hr0₁, hr1₃, hr1₂, hr1₁,
        hfit_le (idx + 1) (by simp only [List.length_cons] at hidx; omega)]
      exact ⟨by wram_simp [hns₃]; rfl, by wram_simp [hr0₃, hr0₂, hr0₁],
        by wram_simp [hr1₃, hr1₂, hr1₁], by wram_simp⟩
    have hL₄ := hL₃.of_preserves he₄ (by decide)
    have hps_holds₄ : Block.HoldsList (x₄.regs r1) (encodePatterns ps) x₄.mem := by
      rw [hr1₄, hmem₄]
      exact hps_holds.frame fun a _ ha2 =>
        (hlow₃ a (by omega)).trans (by rw [hmem₂, hmem₁])
    -- Characterize `marked₁ v = 1` in terms of `IsLongestOverlap p t`.
    obtain ⟨pi, hpi, hp_eq⟩ := List.mem_iff_getElem.mp hp
    set pIdx : Fin P.length := ⟨pi, hpi⟩
    have hpIdx_eq : P[pIdx] = p := hp_eq
    have hmk₁_ov : ∀ v < H.base.numStates, marked₁ v = 1 ↔
        marked v = 1 ∨ ∃ t ∈ P, IsLongestOverlap p t (H.base.strOf v) := by
      intro v hv_lt
      rw [hmk₁_iff v hv_lt]
      constructor
      · rintro (hm | ⟨j, hj, _, hne, hvstr⟩)
        · exact Or.inl hm
        · rcases Nat.eq_zero_or_pos j with rfl | hj0
          · left
            rw [failurePath_getElem_zero] at hvstr
            exact hmkP p hp v hv_lt hvstr
          · right
            have hne' : (auxSet P P[pIdx] j 0).Nonempty := by simpa [hpIdx_eq] using hne
            have hj' : j < (failurePath P P[pIdx]).length := by
              simpa [hpIdx_eq] using Nat.lt_of_succ_lt hj
            obtain ⟨tIdx, hlo⟩ :=
              (auxSet_zero_nonempty_iff_exists_longestOverlap P pIdx hj0 hj').mp hne'
            refine ⟨P[tIdx], List.getElem_mem _, ?_⟩
            rw [show H.base.strOf v = (failurePath P p)[j]'(Nat.lt_of_succ_lt hj) from hvstr]
            simpa [hpIdx_eq] using hlo
      · rintro (hm | ⟨t, ht, hlo⟩)
        · exact Or.inl hm
        · by_cases hv0 : v = 0
          · subst hv0; exact Or.inl hmk0
          · obtain ⟨ti, hti, rfl⟩ := List.mem_iff_getElem.mp ht
            have hv_node : IsNode P (H.base.strOf v) :=
              Or.inr ⟨P[ti], List.getElem_mem _, hlo.1.2.1⟩
            obtain ⟨j, hj, hj0, hj_eq⟩ :=
              exists_index_failurePath_of_properSuffix_isNode P hlo.1.1 hv_node
            have hj1 : j + 1 < (failurePath P p).length := by
              by_contra hge
              have hlast_idx : j = (failurePath P p).length - 1 := by omega
              have hlast := failurePath_getLast P p
              rw [List.getLast_eq_getElem] at hlast
              have : (failurePath P p)[j]'hj = [] := by simpa [hlast_idx] using hlast
              exact hT.str_ne_nil v (Nat.pos_of_ne_zero hv0) hv_lt (hj_eq.symm.trans this)
            have hne : (auxSet P p j 0).Nonempty := by
              have hne' := (auxSet_zero_nonempty_iff_exists_longestOverlap P pIdx hj0
                (by simpa [hpIdx_eq] using hj)).mpr
                ⟨⟨ti, hti⟩, by simpa [hpIdx_eq, hj_eq] using hlo⟩
              simpa [hpIdx_eq] using hne'
            exact Or.inr ⟨j, hj1, Nat.zero_le j, hne, hj_eq.symm⟩
    obtain ⟨y, he_tl, hLy, hnsy, marked', hmk01', hmk'_iff, hMy⟩ :=
      ih (idx + 1) marked₁ x₄ (by simp only [List.length_cons] at hidx; omega) hps' hmk01₁
        ((hmk₁_ov 0 hT.one_le).mpr (Or.inl hmk0))
        (fun q hq v hv_lt hvq => (hmk₁_ov v hv_lt).mpr (Or.inl (hmkP q hq v hv_lt hvq)))
        hL₄ (hmem₄ ▸ hM₃_zero) hns₄ hr0₄ (by rw [hr1₄]; omega) hps_holds₄
    have hcost_body : 3 + (11 * p.length + 2) + (26 * ((failurePath P p).length - 1) + 2) + 1 ≤
        38 * p.length + 10 := by omega
    refine ⟨y, (ExecWithin.loop_iter hcond (he₁.seq (he₂.seq (he₃.seq he₄))) he_tl).mono
      (by simp only [totalLen_cons, List.length_cons]; omega), hLy, hnsy, marked', hmk01',
      fun v hv_lt => ?_, hMy⟩
    rw [hmk'_iff v hv_lt, hmk₁_ov v hv_lt]
    constructor
    · rintro ((hm | ⟨t, ht, hlo⟩) | ⟨q, hq, t, ht, hlo⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨p, List.mem_cons_self, t, ht, hlo⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, t, ht, hlo⟩
    · rintro (hm | ⟨q, hq, t, ht, hlo⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl (Or.inr ⟨t, ht, hlo⟩)
        · exact Or.inr ⟨q, hq', t, ht, hlo⟩

/-- Phase 5 execution proof: marks precisely `hogMarkFn inp.patterns H.base` in
`≤ 38 * totalLen inp.patterns + 12 * inp.patterns.length + 4` Word-RAM instructions. -/
theorem exec_hogMark (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) {rCard up : ℕ → ℕ}
    (hrc : ∀ u < (HTrie.build inp.patterns).base.numStates,
      rCard u = (properPrefixSet inp.patterns ((HTrie.build inp.patterns).base.strOf u)).card)
    (hup : ∀ u < (HTrie.build inp.patterns).base.numStates, 0 < u →
      up u = stateUp inp.patterns (HTrie.build inp.patterns).base u)
    (x : Data 36) (hL : HOGLayoutInv inp x) :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    HOGMem inp H B rCard up H.marked (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
    x.regs numStates = H.base.numStates →
    ∃ y, ExecWithin w hogMarkCode x y
        (38 * totalLen inp.patterns + 12 * inp.patterns.length + 4) ∧
      HOGLayoutInv inp y ∧
      y.regs numStates = H.base.numStates ∧
      ∃ marked',
        (∀ u < H.base.numStates, marked' u = hogMarkFn inp.patterns H.base u) ∧
        HOGMem inp H B rCard up marked' (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          y.mem := by
  dsimp only
  intro hM hns
  set P := inp.patterns
  set H := HTrie.build P
  set B := PBFS.build H.base inp.alphabetSize
  have hbase : H.base = PTrie.build P := HTrie.build_base_eq P
  obtain ⟨hT, _, _, _, _⟩ := hbase ▸ build_trie_spec P inp.alphabetSize hv
  have hE := HTrie.build_spec P inp.alphabetSize hv
  have hpat_eq := inp.patBase_add_length_encodePatterns
  obtain ⟨x₀, he₀, hns₀, hr0₀, hr1₀, hmem₀⟩ :
      ∃ x₀, ExecWithin (B := .standard) w (ram[ r0 ← #0; r1 ← patBase ]) x x₀ 2 ∧
        x₀.regs numStates = H.base.numStates ∧ x₀.regs r0 = 0 ∧ x₀.regs r1 = inp.patBase ∧
        x₀.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hL.h_patBase, hns]
    exact ⟨by wram_simp [hns], by wram_simp, by wram_simp, by wram_simp⟩
  have hL₀ := hL.of_preserves he₀ (by decide)
  have hmk01 : ∀ v < H.base.numStates, H.marked v = 0 ∨ H.marked v = 1 := fun v hv_lt => by
    rw [hE.marked_spec v hv_lt]; split_ifs <;> simp
  have hmk0 : H.marked 0 = 1 := by rw [hE.marked_spec 0 hT.one_le]; simp
  have hmkP : ∀ p ∈ P, ∀ v < H.base.numStates, H.base.strOf v = p → H.marked v = 1 := by
    intro p hp v hv_lt hvstr
    rw [hE.marked_spec v hv_lt, hvstr]
    simp only [hp, or_true, ↓reduceIte]
  obtain ⟨y, he₁, hLy, hnsy, marked', hmk01', hmk'_iff, hMy⟩ :=
    exec_hogMarkPatLoop inp w hv hw hrc hup P 0 H.marked x₀ (Nat.zero_add _)
      (fun _ h => h) hmk01 hmk0 hmkP hL₀ (hmem₀ ▸ hM) hns₀ hr0₀
      (by rw [hr1₀]; exact hpat_eq) (by rw [hr1₀, hmem₀]; exact hM.pats)
  refine ⟨y, (he₀.seq he₁).mono (by omega), hLy, hnsy, marked', fun u hu => ?_, hMy⟩
  rw [hogMarkFn_eq]
  have hiff : marked' u = 1 ↔ H.base.strOf u ∈ hogVertices P := by
    rw [hmk'_iff u hu, hE.marked_spec u hu, mem_hogVertices_iff, mem_ovSet_iff]
    constructor
    · intro h
      rcases h with h1 | hov
      · split_ifs at h1 with h0P
        · rcases h0P with rfl | hP
          · exact Or.inl hT.str_zero
          · exact Or.inr (Or.inl hP)
      · exact Or.inr (Or.inr hov)
    · rintro (hnil | hP | hov)
      · left
        have hu0 : u = 0 := hT.str_inj u hu 0 hT.one_le (hnil.trans hT.str_zero.symm)
        simp [hu0]
      · left
        have hP' : (HTrie.build P).base.strOf u ∈ P := hP
        simp [hP']
      · exact Or.inr hov
  rcases hmk01' u hu with h0 | h1
  · have hnot : ¬ (u < H.base.numStates ∧ H.base.strOf u ∈ hogVertices P) := fun h => by
      have := hiff.mpr h.2; omega
    simp [h0, hnot]
  · have hok : u < H.base.numStates ∧ H.base.strOf u ∈ hogVertices P := ⟨hu, hiff.mp h1⟩
    simp [h1, hok]

/-! ## Phase 6: BFS contraction and output emission (`exec_hogContractAndEmit`) -/

private theorem hogMem_write_out {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {a v : ℕ} (ha1 : inp.outBase ≤ a) (ha2 : a < inp.spaceBound) :
    HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId (Function.update mem a v) :=
  hM.write_scratch (Or.inr ⟨ha1, ha2⟩)

private theorem exec_hogContractMarked (inp : HOGInput) (w : ℕ) (hw : Fits w inp.wordBound)
    {H : HTrie} {B : PBFS} {rCard up marked : ℕ → ℕ} {st : ContractState}
    {idx u hp hf : ℕ} {x₀ : Data 36}
    (hu_maxS : u < inp.maxS) (hhp_maxS : hp < inp.maxS) (hhf_maxS : hf < inp.maxS)
    (hhp_ne_u : hp ≠ u) (hhf_ne_u : hf ≠ u)
    (hcnt_lt : st.hogCnt + 1 ≤ inp.spaceBound)
    (hp0_bound : inp.outBase + 2 + 4 * st.hogCnt + 4 ≤ inp.spaceBound)
    (hL₀ : HOGLayoutInv inp x₀)
    (hM : HOGMem inp H B rCard up marked (fun _ => 0) st.nearAnc st.nearFail st.hogId x₀.mem)
    (hns₀ : x₀.regs numStates = H.base.numStates) (hr0₀ : x₀.regs r0 = idx)
    (hr1₀ : x₀.regs r1 = B.qTail) (hr2₀ : x₀.regs r2 = st.hogCnt)
    (hr3₀ : x₀.regs r3 = inp.outBase + 2 + 4 * st.hogCnt)
    (hr4₀ : x₀.regs r4 = u) (hr5₀ : x₀.regs r5 = hp) (hr6₀ : x₀.regs r6 = hf) :
    let p0 := inp.outBase + 2 + 4 * st.hogCnt
    let m1 := Function.update x₀.mem (inp.nearAncBase + u) u
    let m2 := Function.update m1 (inp.nearFailBase + u) u
    let m3 := Function.update m2 (inp.hogIdBase + u) st.hogCnt
    let m4 := Function.update m3 p0 (st.hogId hp)
    let m5 := Function.update m4 (p0 + 1) (st.hogId hf)
    let m6 := Function.update m5 (p0 + 2) (H.patIdx u)
    let m7 := Function.update m6 (p0 + 3) (H.base.depth u)
    ∃ a₅, ExecWithin w hogContractMarkedCode x₀ a₅ 23 ∧
      HOGLayoutInv inp a₅ ∧
      HOGMem inp H B rCard up marked (fun _ => 0)
        (Function.update st.nearAnc u u) (Function.update st.nearFail u u)
        (Function.update st.hogId u st.hogCnt) a₅.mem ∧
      a₅.regs numStates = H.base.numStates ∧ a₅.regs r0 = idx ∧ a₅.regs r1 = B.qTail ∧
      a₅.regs r2 = st.hogCnt + 1 ∧ a₅.regs r3 = p0 + 4 ∧ a₅.mem = m7 := by
  dsimp only
  set p0 := inp.outBase + 2 + 4 * st.hogCnt
  set m1 := Function.update x₀.mem (inp.nearAncBase + u) u
  set m2 := Function.update m1 (inp.nearFailBase + u) u
  set m3 := Function.update m2 (inp.hogIdBase + u) st.hogCnt
  set m4 := Function.update m3 p0 (st.hogId hp)
  set m5 := Function.update m4 (p0 + 1) (st.hogId hf)
  set m6 := Function.update m5 (p0 + 2) (H.patIdx u)
  set m7 := Function.update m6 (p0 + 3) (H.base.depth u)
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  obtain ⟨a₁, hea₁, hnsa₁, hr0a₁, hr1a₁, hr2a₁, hr3a₁, hr4a₁, hr5a₁, hr6a₁, hmema₁⟩ :
      ∃ a₁, ExecWithin (B := .standard) w
          (ram[ r8 ← nearAncBase + r4; *r8 ← r4;
                r8 ← nearFailBase + r4; *r8 ← r4;
                r8 ← hogIdBase + r4; *r8 ← r2;
                r2 ← r2 + one ]) x₀ a₁ 7 ∧
        a₁.regs numStates = H.base.numStates ∧ a₁.regs r0 = idx ∧ a₁.regs r1 = B.qTail ∧
        a₁.regs r2 = st.hogCnt + 1 ∧ a₁.regs r3 = p0 ∧
        a₁.regs r4 = u ∧ a₁.regs r5 = hp ∧ a₁.regs r6 = hf ∧ a₁.mem = m3 := by
    refine WP.exists_execWithin ?_
    wram_exec [hL₀.h_one, hL₀.h_nearAncBase, hL₀.h_nearFailBase, hL₀.h_hogIdBase,
      hns₀, hr0₀, hr1₀, hr2₀, hr3₀, hr4₀, hr5₀, hr6₀,
      inp.fits_of_lt_reg hw 15 (Nat.add_le_add_left hu_maxS.le inp.nearAncBase),
      inp.fits_of_lt_reg hw 16 (Nat.add_le_add_left hu_maxS.le inp.nearFailBase),
      inp.fits_of_lt_reg hw 17 (Nat.add_le_add_left hu_maxS.le inp.hogIdBase),
      hfit_le (st.hogCnt + 1) hcnt_lt]
    exact ⟨by wram_simp [hns₀], by wram_simp [hr0₀], by wram_simp [hr1₀], by wram_simp,
      by wram_simp [hr3₀], by wram_simp [hr4₀], by wram_simp [hr5₀], by wram_simp [hr6₀],
      by wram_simp [m3, m2, m1]⟩
  have hLa₁ := hL₀.of_preserves hea₁ (by decide)
  set M : (ℕ → ℕ) → Prop := HOGMem inp H B rCard up marked (fun _ => 0)
    (Function.update st.nearAnc u u) (Function.update st.nearFail u u)
    (Function.update st.hogId u st.hogCnt)
  have hMa₁ : M a₁.mem := by
    rw [hmema₁]
    exact ((hM.write_nearAnc (u₀ := u) (v := u) hu_maxS).write_nearFail
      (u₀ := u) (v := u) hu_maxS).write_hogId (u₀ := u) (v := st.hogCnt) hu_maxS
  have hread_hp : a₁.mem (inp.hogIdBase + hp) = st.hogId hp := by
    rw [hMa₁.hogId_cell hp hhp_maxS, Function.update_of_ne hhp_ne_u]
  obtain ⟨a₂, hea₂, hnsa₂, hr0a₂, hr1a₂, hr2a₂, hr3a₂, hr4a₂, hr6a₂, hmema₂⟩ :
      ∃ a₂, ExecWithin (B := .standard) w
          (ram[ r8 ← hogIdBase + r5; r8 ← *r8; *r3 ← r8; r3 ← r3 + one ]) a₁ a₂ 4 ∧
        a₂.regs numStates = H.base.numStates ∧ a₂.regs r0 = idx ∧ a₂.regs r1 = B.qTail ∧
        a₂.regs r2 = st.hogCnt + 1 ∧ a₂.regs r3 = p0 + 1 ∧
        a₂.regs r4 = u ∧ a₂.regs r6 = hf ∧ a₂.mem = m4 := by
    refine WP.exists_execWithin ?_
    wram_exec [hLa₁.h_one, hLa₁.h_hogIdBase, hnsa₁, hr0a₁, hr1a₁, hr2a₁, hr3a₁, hr4a₁,
      hr5a₁, hr6a₁, hread_hp,
      inp.fits_of_lt_reg hw 17 (Nat.add_le_add_left hhp_maxS.le inp.hogIdBase),
      hfit_le (p0 + 1) (by omega)]
    exact ⟨by wram_simp [hnsa₁], by wram_simp [hr0a₁], by wram_simp [hr1a₁],
      by wram_simp [hr2a₁], by wram_simp, by wram_simp [hr4a₁], by wram_simp [hr6a₁],
      by wram_simp [hmema₁, m4]⟩
  have hLa₂ := hLa₁.of_preserves hea₂ (by decide)
  have hMa₂ : M a₂.mem := by
    rw [hmema₂]; exact hogMem_write_out (hmema₁ ▸ hMa₁) (by dsimp only [p0]; omega)
      (by dsimp only [p0]; omega)
  have hread_hf : a₂.mem (inp.hogIdBase + hf) = st.hogId hf := by
    rw [hMa₂.hogId_cell hf hhf_maxS, Function.update_of_ne hhf_ne_u]
  obtain ⟨a₃, hea₃, hnsa₃, hr0a₃, hr1a₃, hr2a₃, hr3a₃, hr4a₃, hmema₃⟩ :
      ∃ a₃, ExecWithin (B := .standard) w
          (ram[ r8 ← hogIdBase + r6; r8 ← *r8; *r3 ← r8; r3 ← r3 + one ]) a₂ a₃ 4 ∧
        a₃.regs numStates = H.base.numStates ∧ a₃.regs r0 = idx ∧ a₃.regs r1 = B.qTail ∧
        a₃.regs r2 = st.hogCnt + 1 ∧ a₃.regs r3 = p0 + 2 ∧ a₃.regs r4 = u ∧ a₃.mem = m5 := by
    refine WP.exists_execWithin ?_
    wram_exec [hLa₂.h_one, hLa₂.h_hogIdBase, hnsa₂, hr0a₂, hr1a₂, hr2a₂, hr3a₂, hr4a₂,
      hr6a₂, hread_hf,
      inp.fits_of_lt_reg hw 17 (Nat.add_le_add_left hhf_maxS.le inp.hogIdBase),
      hfit_le (p0 + 2) (by omega)]
    exact ⟨by wram_simp [hnsa₂], by wram_simp [hr0a₂], by wram_simp [hr1a₂],
      by wram_simp [hr2a₂], by wram_simp [Nat.add_assoc], by wram_simp [hr4a₂],
      by wram_simp [hmema₂, m5]⟩
  have hLa₃ := hLa₂.of_preserves hea₃ (by decide)
  have hMa₃ : M a₃.mem := by
    rw [hmema₃]; exact hogMem_write_out (hmema₂ ▸ hMa₂) (by dsimp only [p0]; omega)
      (by dsimp only [p0]; omega)
  have hread_pi : a₃.mem (inp.patIdxBase + u) = H.patIdx u := hMa₃.patIdx_cell u hu_maxS
  obtain ⟨a₄, hea₄, hnsa₄, hr0a₄, hr1a₄, hr2a₄, hr3a₄, hr4a₄, hmema₄⟩ :
      ∃ a₄, ExecWithin (B := .standard) w
          (ram[ r8 ← patIdxBase + r4; r8 ← *r8; *r3 ← r8; r3 ← r3 + one ]) a₃ a₄ 4 ∧
        a₄.regs numStates = H.base.numStates ∧ a₄.regs r0 = idx ∧ a₄.regs r1 = B.qTail ∧
        a₄.regs r2 = st.hogCnt + 1 ∧ a₄.regs r3 = p0 + 3 ∧ a₄.regs r4 = u ∧ a₄.mem = m6 := by
    refine WP.exists_execWithin ?_
    wram_exec [hLa₃.h_one, hLa₃.h_patIdxBase, hnsa₃, hr0a₃, hr1a₃, hr2a₃, hr3a₃, hr4a₃,
      hread_pi,
      inp.fits_of_lt_reg hw 6 (Nat.add_le_add_left hu_maxS.le inp.patIdxBase),
      hfit_le (p0 + 3) (by omega)]
    exact ⟨by wram_simp [hnsa₃], by wram_simp [hr0a₃], by wram_simp [hr1a₃],
      by wram_simp [hr2a₃], by wram_simp [Nat.add_assoc], by wram_simp [hr4a₃],
      by wram_simp [hmema₃, m6]⟩
  have hLa₄ := hLa₃.of_preserves hea₄ (by decide)
  have hMa₄ : M a₄.mem := by
    rw [hmema₄]; exact hogMem_write_out (hmema₃ ▸ hMa₃) (by dsimp only [p0]; omega)
      (by dsimp only [p0]; omega)
  have hread_dep : a₄.mem (inp.depthBase + u) = H.base.depth u := hMa₄.depth_cell u hu_maxS
  obtain ⟨a₅, hea₅, hnsa₅, hr0a₅, hr1a₅, hr2a₅, hr3a₅, hmema₅⟩ :
      ∃ a₅, ExecWithin (B := .standard) w
          (ram[ r8 ← depthBase + r4; r8 ← *r8; *r3 ← r8; r3 ← r3 + one ]) a₄ a₅ 4 ∧
        a₅.regs numStates = H.base.numStates ∧ a₅.regs r0 = idx ∧ a₅.regs r1 = B.qTail ∧
        a₅.regs r2 = st.hogCnt + 1 ∧ a₅.regs r3 = p0 + 4 ∧ a₅.mem = m7 := by
    refine WP.exists_execWithin ?_
    wram_exec [hLa₄.h_one, hLa₄.h_depthBase, hnsa₄, hr0a₄, hr1a₄, hr2a₄, hr3a₄, hr4a₄,
      hread_dep,
      inp.fits_of_lt_reg hw 5 (Nat.add_le_add_left hu_maxS.le inp.depthBase),
      hfit_le (p0 + 4) (by omega)]
    exact ⟨by wram_simp [hnsa₄], by wram_simp [hr0a₄], by wram_simp [hr1a₄],
      by wram_simp [hr2a₄], by wram_simp [Nat.add_assoc], by wram_simp [hmema₄, m7]⟩
  have hLa₅ := hLa₄.of_preserves hea₅ (by decide)
  have hM₇ : M a₅.mem := by
    rw [hmema₅]; exact hogMem_write_out (hmema₄ ▸ hMa₄) (by dsimp only [p0]; omega)
      (by dsimp only [p0]; omega)
  exact ⟨a₅, (hea₁.seq (hea₂.seq (hea₃.seq (hea₄.seq hea₅)))).mono (by omega),
    hLa₅, hM₇, hnsa₅, hr0a₅, hr1a₅, hr2a₅, hr3a₅, hmema₅⟩

private theorem exec_hogContractLoop (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) {rCard up marked : ℕ → ℕ}
    (hmk : ∀ u < (HTrie.build inp.patterns).base.numStates,
      marked u = hogMarkFn inp.patterns (HTrie.build inp.patterns).base u) :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    ∀ (rem idx : ℕ) (st : ContractState) (x : Data 36),
      idx + rem = B.qTail →
      1 ≤ st.hogCnt →
      st.hogCnt ≤ idx + 1 →
      st.entries.length = 4 * st.hogCnt →
      (∀ u < H.base.numStates, st.nearAnc u < H.base.numStates ∧
        st.nearFail u < H.base.numStates ∧ st.hogId u < st.hogCnt) →
      (∀ u < H.base.numStates, (st.nearAnc u = 0 ∨ ∃ j < idx, B.queue j = st.nearAnc u) ∧
        (st.nearFail u = 0 ∨ ∃ j < idx, B.queue j = st.nearFail u)) →
      HOGLayoutInv inp x →
      HOGMem inp H B rCard up marked (fun _ => 0) st.nearAnc st.nearFail st.hogId x.mem →
      Block.HoldsList (inp.outBase + 2) st.entries x.mem →
      x.regs numStates = H.base.numStates →
      x.regs r0 = idx →
      x.regs r1 = B.qTail →
      x.regs r2 = st.hogCnt →
      x.regs r3 = inp.outBase + 2 + 4 * st.hogCnt →
      ∃ y, ExecWithin w (.loop (.lt r0 r1) hogContractStepCode) x y (42 * rem + 2) ∧
        HOGLayoutInv inp y ∧
        let st' := contractLoop H B (hogMarkFn inp.patterns H.base) rem idx st
        HOGMem inp H B rCard up marked (fun _ => 0) st'.nearAnc st'.nearFail st'.hogId y.mem ∧
        Block.HoldsList (inp.outBase + 2) st'.entries y.mem ∧
        y.regs r2 = st'.hogCnt ∧
        y.regs r3 = inp.outBase + 2 + 4 * st'.hogCnt ∧
        st'.hogCnt ≤ inp.maxS ∧
        st'.entries.length = 4 * st'.hogCnt := by
  dsimp only
  set P := inp.patterns
  set H := HTrie.build P
  set B := PBFS.build H.base inp.alphabetSize
  obtain ⟨_, hT, hT_maxS', hAuto, hE, hqTail', hq_bounds, hq_inj⟩ :=
    phase56Setup inp hv P H B rfl rfl rfl
  have h1_ns : 1 ≤ H.base.numStates := hT.one_le
  obtain ⟨h1_maxS, hmaxS_le, _, _, _⟩ := inp.basic_bounds
  have hsb_out : inp.spaceBound = inp.outBase + 2 + 4 * inp.maxS := rfl
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  have hcell_ne : ∀ (i j : Fin 18), i ≠ j → ∀ (x y : ℕ),
      (inp.regBase i.castSucc ≤ x ∧ x < inp.regBase i.succ) →
      (inp.regBase j.castSucc ≤ y ∧ y < inp.regBase j.succ) → x ≠ y := fun _ _ hij _ _ hx hy =>
    inp.reg_ne hij hx hy
  intro rem
  induction rem with
  | zero =>
    intro idx st x hsum _ hcnt_le hlen _ _ hL hM hout _ hr0 hr1 hr2 hr3
    have hstop : ¬(Cond.lt r0 r1).Holds x := by simp only [Cond.holds_lt, hr0, hr1]; omega
    exact ⟨x, (ExecWithin.loop_exit hstop).mono (by omega), hL, hM, hout, hr2, hr3,
      by rw [contractLoop_zero]; omega, hlen⟩
  | succ rem' ih =>
    intro idx st x hsum hcnt_pos hcnt_le hlen hst_bd hst_proc hL hM hout hns hr0 hr1 hr2 hr3
    have hidx : idx < B.qTail := by omega
    have hcond : (Cond.lt r0 r1).Holds x := by simp only [Cond.holds_lt, hr0, hr1]; exact hidx
    set u := B.queue idx
    obtain ⟨hu0, hu_lt⟩ : 0 < u ∧ u < H.base.numStates := hq_bounds idx hidx
    set pu := H.parent u
    have hpu_lt : pu < H.base.numStates := lt_trans (hE.parent_spec u hu0 hu_lt).1 hu_lt
    set fu := B.fail u
    have hfu_lt : fu < H.base.numStates := (hAuto.fail_spec u hu_lt hu0).1
    set hp := st.nearAnc pu
    set hf := st.nearFail fu
    have hhp_lt : hp < H.base.numStates := (hst_bd pu hpu_lt).1
    have hhf_lt : hf < H.base.numStates := (hst_bd fu hfu_lt).2.1
    have hhp_ne_u : hp ≠ u := by
      rcases (hst_proc pu hpu_lt).1 with h0 | ⟨j, hj, hjq⟩
      · omega
      · intro heq; have := hq_inj j (lt_trans hj hidx) idx hidx (hjq.trans heq); omega
    have hhf_ne_u : hf ≠ u := by
      rcases (hst_proc fu hfu_lt).2 with h0 | ⟨j, hj, hjq⟩
      · omega
      · intro heq; have := hq_inj j (lt_trans hj hidx) idx hidx (hjq.trans heq); omega
    have hmk_u : marked u = hogMarkFn P H.base u := hmk u hu_lt
    -- Read prefix values for `hogContractStepCode`.
    have hq_read : x.mem (inp.queueBase + idx) = u := hM.queue_cell idx (by omega)
    have hpar_read : x.mem (inp.parentBase + u) = pu := hM.parent_cell u (by omega)
    have hna_read : x.mem (inp.nearAncBase + pu) = hp := hM.nearAnc_cell pu (by omega)
    have hf_read : x.mem (inp.failBase + u) = fu := hM.fail_cell u (by omega)
    have hnf_read : x.mem (inp.nearFailBase + fu) = hf := hM.nearFail_cell fu (by omega)
    have hmk_read : x.mem (inp.markedBase + u) = hogMarkFn P H.base u :=
      (hM.marked_cell u (by omega)).trans hmk_u
    set st₁ := contractStep H B.fail (hogMarkFn P H.base) u st
    set p0 := inp.outBase + 2 + 4 * st.hogCnt
    have hp0_bound : p0 + 4 ≤ inp.spaceBound := by omega
    have hreg_u : ∀ (r : Fin 18) (b v : ℕ), b = inp.regBase r.castSucc → v < inp.maxS →
        inp.regBase r.succ = inp.regBase r.castSucc + inp.maxS →
        inp.regBase r.castSucc ≤ b + v ∧ b + v < inp.regBase r.succ := fun r b v hb hv hr => by
      subst hb; exact ⟨Nat.le_add_right _ _, by rw [hr]; exact Nat.add_lt_add_left hv _⟩
    have hstep :
        ∃ x₁, ExecWithin w hogContractStepCode x x₁ 40 ∧
          HOGLayoutInv inp x₁ ∧
          HOGMem inp H B rCard up marked (fun _ => 0) st₁.nearAnc st₁.nearFail st₁.hogId x₁.mem ∧
          Block.HoldsList (inp.outBase + 2) st₁.entries x₁.mem ∧
          x₁.regs numStates = H.base.numStates ∧
          x₁.regs r0 = idx + 1 ∧ x₁.regs r1 = B.qTail ∧
          x₁.regs r2 = st₁.hogCnt ∧ x₁.regs r3 = inp.outBase + 2 + 4 * st₁.hogCnt ∧
          1 ≤ st₁.hogCnt ∧ st₁.hogCnt ≤ idx + 2 ∧ st₁.entries.length = 4 * st₁.hogCnt ∧
          (∀ v < H.base.numStates, st₁.nearAnc v < H.base.numStates ∧
            st₁.nearFail v < H.base.numStates ∧ st₁.hogId v < st₁.hogCnt) ∧
          (∀ v < H.base.numStates, (st₁.nearAnc v = 0 ∨ ∃ j < idx + 1, B.queue j = st₁.nearAnc v) ∧
            (st₁.nearFail v = 0 ∨ ∃ j < idx + 1, B.queue j = st₁.nearFail v)) := by
      have hu_na := hreg_u 14 inp.nearAncBase u rfl (by omega) rfl
      have hu_nf := hreg_u 15 inp.nearFailBase u rfl (by omega) rfl
      have hu_id := hreg_u 16 inp.hogIdBase u rfl (by omega) rfl
      -- Prefix: read `u`, `hp`, `hf`, and `marked[u]` into `r4..r7` (0 memory writes).
      obtain ⟨x₀, hePre, hns₀, hr0₀, hr1₀, hr2₀, hr3₀, hr4₀, hr5₀, hr6₀, hr7₀, hmem₀⟩ :
          ∃ x₀, ExecWithin (B := .standard) w
              (ram[ r4 ← queueBase + r0; r4 ← *r4;
                    r5 ← parentBase + r4; r5 ← *r5; r5 ← nearAncBase + r5; r5 ← *r5;
                    r6 ← failBase + r4; r6 ← *r6; r6 ← nearFailBase + r6; r6 ← *r6;
                    r7 ← markedBase + r4; r7 ← *r7 ]) x x₀ 12 ∧
            x₀.regs numStates = H.base.numStates ∧
            x₀.regs r0 = idx ∧ x₀.regs r1 = B.qTail ∧
            x₀.regs r2 = st.hogCnt ∧ x₀.regs r3 = p0 ∧
            x₀.regs r4 = u ∧ x₀.regs r5 = hp ∧ x₀.regs r6 = hf ∧
            x₀.regs r7 = hogMarkFn P H.base u ∧ x₀.mem = x.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [hL.h_queueBase, hL.h_parentBase, hL.h_nearAncBase, hL.h_failBase,
          hL.h_nearFailBase, hL.h_markedBase, hns, hr0, hr1, hr2, hr3,
          hq_read, hpar_read, hna_read, hf_read, hnf_read, hmk_read,
          inp.fits_of_lt_reg hw 8 (Nat.add_le_add_left (by omega : idx ≤ inp.maxS) inp.queueBase),
          inp.fits_of_lt_reg hw 4 (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.parentBase),
          inp.fits_of_lt_reg hw 15
            (Nat.add_le_add_left (by omega : pu ≤ inp.maxS) inp.nearAncBase),
          inp.fits_of_lt_reg hw 7 (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.failBase),
          inp.fits_of_lt_reg hw 16
            (Nat.add_le_add_left (by omega : fu ≤ inp.maxS) inp.nearFailBase),
          inp.fits_of_lt_reg hw 13 (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.markedBase)]
        exact ⟨by wram_simp [hns], by wram_simp [hr0], by wram_simp [hr1], by wram_simp [hr2],
          by wram_simp [hr3], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
          by wram_simp⟩
      have hL₀ := hL.of_preserves hePre (by decide)
      by_cases hmu : 0 < hogMarkFn P H.base u
      · have hbc : (Cond.lt zero r7).Holds x₀ := by
          simp only [Cond.holds_lt, hL₀.h_zero, hr7₀]; exact hmu
        obtain ⟨hst₁_na, hst₁_nf, hst₁_id, hst₁_cnt, hst₁_ent⟩ :=
          contractStep_of_pos H B.fail (hogMarkFn P H.base) u st hmu
        set m1 := Function.update x.mem (inp.nearAncBase + u) u
        set m2 := Function.update m1 (inp.nearFailBase + u) u
        set m3 := Function.update m2 (inp.hogIdBase + u) st.hogCnt
        set m4 := Function.update m3 p0 (st.hogId hp)
        set m5 := Function.update m4 (p0 + 1) (st.hogId hf)
        set m6 := Function.update m5 (p0 + 2) (H.patIdx u)
        set m7 := Function.update m6 (p0 + 3) (H.base.depth u)
        -- Execute marked branch via `exec_hogContractMarked`.
        obtain ⟨a₅, heMarked, hLa₅, hM₇, hnsa₅, hr0a₅, hr1a₅, hr2a₅, hr3a₅, hmema₅⟩ :=
          exec_hogContractMarked inp w hw (by omega) (by omega) (by omega) hhp_ne_u hhf_ne_u
            (by omega) hp0_bound hL₀ (hmem₀.symm ▸ hM) hns₀ hr0₀ hr1₀ hr2₀ hr3₀ hr4₀ hr5₀ hr6₀
        -- Postfix: `r0 ← r0 + one`.
        obtain ⟨x₁, hePost, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hmem₁⟩ :
            ∃ x₁, ExecWithin (B := .standard) w (ram[ r0 ← r0 + one ]) a₅ x₁ 1 ∧
              x₁.regs numStates = H.base.numStates ∧
              x₁.regs r0 = idx + 1 ∧ x₁.regs r1 = B.qTail ∧
              x₁.regs r2 = st.hogCnt + 1 ∧ x₁.regs r3 = p0 + 4 ∧ x₁.mem = m7 := by
          refine WP.exists_execWithin ?_
          wram_exec [hLa₅.h_one, hnsa₅, hr0a₅, hr1a₅, hr2a₅, hr3a₅, hfit_le (idx + 1) (by omega)]
          exact ⟨by wram_simp [hnsa₅], by wram_simp, by wram_simp [hr1a₅], by wram_simp [hr2a₅],
            by wram_simp [hr3a₅]; rfl,
            by wram_simp [hmema₅, hmem₀, m7, m6, m5, m4, m3, m2, m1]; rfl⟩
        have he₁ : ExecWithin w hogContractStepCode x x₁ 40 :=
          (hePre.seq ((ExecWithin.branch_pos hbc heMarked).seq hePost)).mono (by omega)
        have hout₁ : Block.HoldsList (inp.outBase + 2)
            (st.entries ++ [st.hogId hp, st.hogId hf, H.patIdx u, H.base.depth u]) x₁.mem := by
          intro ⟨i, hi⟩
          dsimp only at hi
          have hi' := hi
          simp only [List.length_append, List.length_cons, List.length_nil] at hi'
          change x₁.mem (inp.outBase + 2 + i) =
            (st.entries ++ [st.hogId hp, st.hogId hf, H.patIdx u, H.base.depth u])[i]'hi
          rw [hmem₁]
          by_cases hilt : i < st.entries.length
          · rw [List.getElem_append_left hilt]
            have hi_out : inp.regBase (17 : Fin 18).castSucc ≤ inp.outBase + 2 + i ∧
                inp.outBase + 2 + i < inp.regBase (17 : Fin 18).succ :=
              ⟨by change inp.outBase ≤ _; omega, by change _ < inp.spaceBound; omega⟩
            simp only [m7, m6, m5, m4, m3, m2, m1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (hcell_ne 17 16 (by decide) _ _ hi_out hu_id),
              Function.update_of_ne (hcell_ne 17 15 (by decide) _ _ hi_out hu_nf),
              Function.update_of_ne (hcell_ne 17 14 (by decide) _ _ hi_out hu_na)]
            exact hout.get i hilt
          · rw [List.getElem_append_right (by omega)]
            have haddr : inp.outBase + 2 + i = p0 + (i - st.entries.length) := by omega
            rw [haddr]
            rcases (show i - st.entries.length = 0 ∨ i - st.entries.length = 1 ∨
                i - st.entries.length = 2 ∨ i - st.entries.length = 3 by omega) with
              h0 | h1 | h2 | h3
            · simp only [h0, Nat.add_zero, List.getElem_cons_zero, m7, m6, m5, m4]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_self]
            · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero, m7, m6, m5]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_self]
            · simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero, m7, m6]
              rw [Function.update_of_ne (by omega), Function.update_self]
            · simp only [h3, List.getElem_cons_succ, List.getElem_cons_zero, m7]
              rw [Function.update_self]
        refine ⟨x₁, he₁, hL.of_preserves he₁ (by decide),
          by rw [hmem₁, show m7 = a₅.mem by rw [hmema₅, hmem₀], hst₁_na, hst₁_nf, hst₁_id]
             exact hM₇,
          hst₁_ent.symm ▸ hout₁, hns₁, hr0₁, hr1₁, hr2₁.trans hst₁_cnt.symm,
          hr3₁.trans (by rw [hst₁_cnt]; omega),
          by rw [hst₁_cnt]; omega, by rw [hst₁_cnt]; omega,
          by rw [hst₁_ent, hst₁_cnt, List.length_append]; simp [hlen]; omega,
          fun v hv_lt => ?_, fun v hv_lt => ?_⟩
        · rw [hst₁_na, hst₁_nf, hst₁_id, hst₁_cnt]
          by_cases hvu : v = u
          · subst hvu
            rw [Function.update_self, Function.update_self, Function.update_self]
            exact ⟨hu_lt, hu_lt, Nat.lt_succ_self _⟩
          · rw [Function.update_of_ne hvu, Function.update_of_ne hvu, Function.update_of_ne hvu]
            exact ⟨(hst_bd v hv_lt).1, (hst_bd v hv_lt).2.1, Nat.lt_succ_of_lt (hst_bd v hv_lt).2.2⟩
        · rw [hst₁_na, hst₁_nf]
          by_cases hvu : v = u
          · subst hvu
            rw [Function.update_self, Function.update_self]
            exact ⟨Or.inr ⟨idx, Nat.lt_succ_self idx, rfl⟩, Or.inr ⟨idx, Nat.lt_succ_self idx, rfl⟩⟩
          · rw [Function.update_of_ne hvu, Function.update_of_ne hvu]
            exact ⟨(hst_proc v hv_lt).1.imp_right fun ⟨j, hj, hq⟩ => ⟨j, Nat.lt_succ_of_lt hj, hq⟩,
              (hst_proc v hv_lt).2.imp_right fun ⟨j, hj, hq⟩ => ⟨j, Nat.lt_succ_of_lt hj, hq⟩⟩
      · have hbc : ¬(Cond.lt zero r7).Holds x₀ := by
          simp only [Cond.holds_lt, hL₀.h_zero, hr7₀]; exact hmu
        obtain ⟨hst₁_na, hst₁_nf, hst₁_id, hst₁_cnt, hst₁_ent⟩ :=
          contractStep_of_not_pos H B.fail (hogMarkFn P H.base) u st hmu
        obtain ⟨a₁, heNeg, hnsa₁, hr0a₁, hr1a₁, hr2a₁, hr3a₁, hmema₁⟩ :
            ∃ a₁, ExecWithin (B := .standard) w
                (ram[ r8 ← nearAncBase + r4; *r8 ← r5;
                      r8 ← nearFailBase + r4; *r8 ← r6 ]) x₀ a₁ 4 ∧
              a₁.regs numStates = H.base.numStates ∧
              a₁.regs r0 = idx ∧ a₁.regs r1 = B.qTail ∧
              a₁.regs r2 = st.hogCnt ∧ a₁.regs r3 = p0 ∧
              a₁.mem = Function.update
                (Function.update x.mem (inp.nearAncBase + u) hp)
                (inp.nearFailBase + u) hf := by
          refine WP.exists_execWithin ?_
          wram_exec [hL₀.h_nearAncBase, hL₀.h_nearFailBase, hns₀, hr0₀, hr1₀, hr2₀, hr3₀,
            hr4₀, hr5₀, hr6₀,
            inp.fits_of_lt_reg hw 15
              (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.nearAncBase),
            inp.fits_of_lt_reg hw 16
              (Nat.add_le_add_left (by omega : u ≤ inp.maxS) inp.nearFailBase)]
          exact ⟨by wram_simp [hns₀], by wram_simp [hr0₀], by wram_simp [hr1₀],
            by wram_simp [hr2₀], by wram_simp [hr3₀], by wram_simp [hmem₀]⟩
        have hLa₁ := hL₀.of_preserves heNeg (by decide)
        obtain ⟨x₁, hePost, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hmem₁⟩ :
            ∃ x₁, ExecWithin (B := .standard) w (ram[ r0 ← r0 + one ]) a₁ x₁ 1 ∧
              x₁.regs numStates = H.base.numStates ∧
              x₁.regs r0 = idx + 1 ∧ x₁.regs r1 = B.qTail ∧
              x₁.regs r2 = st.hogCnt ∧ x₁.regs r3 = p0 ∧
              x₁.mem = Function.update
                (Function.update x.mem (inp.nearAncBase + u) hp)
                (inp.nearFailBase + u) hf := by
          refine WP.exists_execWithin ?_
          wram_exec [hLa₁.h_one, hnsa₁, hr0a₁, hr1a₁, hr2a₁, hr3a₁, hfit_le (idx + 1) (by omega)]
          exact ⟨by wram_simp [hnsa₁], by wram_simp, by wram_simp [hr1a₁], by wram_simp [hr2a₁],
            by wram_simp [hr3a₁], by wram_simp [hmema₁]⟩
        have he₁ : ExecWithin w hogContractStepCode x x₁ 40 :=
          (hePre.seq ((ExecWithin.branch_neg hbc heNeg).seq hePost)).mono (by omega)
        have hM₁ := (hM.write_nearAnc (u₀ := u) (v := hp) (by omega)).write_nearFail
          (u₀ := u) (v := hf) (by omega)
        have hout₁ : Block.HoldsList (inp.outBase + 2) st.entries x₁.mem :=
          hout.frame fun a ha1 ha2 => by
            have ha_out : inp.regBase (17 : Fin 18).castSucc ≤ a ∧
                a < inp.regBase (17 : Fin 18).succ :=
              ⟨by change inp.outBase ≤ a; omega, by change a < inp.spaceBound; omega⟩
            rw [hmem₁,
              Function.update_of_ne (hcell_ne 17 15 (by decide) _ _ ha_out hu_nf),
              Function.update_of_ne (hcell_ne 17 14 (by decide) _ _ ha_out hu_na)]
        refine ⟨x₁, he₁, hL.of_preserves he₁ (by decide),
          by rw [hmem₁, hst₁_na, hst₁_nf, hst₁_id]; exact hM₁,
          hst₁_ent.symm ▸ hout₁, hns₁, hr0₁, hr1₁, hr2₁.trans hst₁_cnt.symm,
          hr3₁.trans (by rw [hst₁_cnt]), hst₁_cnt.symm ▸ hcnt_pos, by rw [hst₁_cnt]; omega,
          by rw [hst₁_ent, hst₁_cnt]; exact hlen, fun v hv_lt => ?_, fun v hv_lt => ?_⟩
        · rw [hst₁_na, hst₁_nf, hst₁_id, hst₁_cnt]
          by_cases hvu : v = u
          · subst hvu; rw [Function.update_self, Function.update_self]
            exact ⟨hhp_lt, hhf_lt, (hst_bd u hu_lt).2.2⟩
          · rw [Function.update_of_ne hvu, Function.update_of_ne hvu]
            exact hst_bd v hv_lt
        · rw [hst₁_na, hst₁_nf]
          by_cases hvu : v = u
          · subst hvu; rw [Function.update_self, Function.update_self]
            exact ⟨(hst_proc pu hpu_lt).1.imp_right fun ⟨j, hj, hq⟩ =>
                ⟨j, Nat.lt_succ_of_lt hj, hq⟩,
              (hst_proc fu hfu_lt).2.imp_right fun ⟨j, hj, hq⟩ => ⟨j, Nat.lt_succ_of_lt hj, hq⟩⟩
          · rw [Function.update_of_ne hvu, Function.update_of_ne hvu]
            exact ⟨(hst_proc v hv_lt).1.imp_right fun ⟨j, hj, hq⟩ => ⟨j, Nat.lt_succ_of_lt hj, hq⟩,
              (hst_proc v hv_lt).2.imp_right fun ⟨j, hj, hq⟩ => ⟨j, Nat.lt_succ_of_lt hj, hq⟩⟩
    obtain ⟨x₁, he₁, hL₁, hM₁, hout₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hcp₁, hcl₁, hlen₁, hbd₁,
        hproc₁⟩ := hstep
    obtain ⟨y, he₂, hLy, hMy, houty, hr2y, hr3y, hcnt_le', hlen'⟩ :=
      ih (idx + 1) st₁ x₁ (by omega) hcp₁ hcl₁ hlen₁ hbd₁ hproc₁ hL₁ hM₁ hout₁ hns₁ hr0₁ hr1₁
        hr2₁ hr3₁
    exact ⟨y, (ExecWithin.loop_iter hcond he₁ he₂).mono (by omega), hLy, hMy, houty, hr2y, hr3y,
      hcnt_le', hlen'⟩

/-- Phase 6 execution proof: contracts unmarked trie states in a single BFS pass and emits the
length-prefixed encoding `encodeHOG inp` at `HOGReg.out` in `≤ 42 * inp.maxS + 25` instructions,
preserving `hi_zero` (`y.mem a = 0` for all `a ≥ inp.spaceBound`). -/
theorem exec_hogContractAndEmit (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) {rCard up marked : ℕ → ℕ}
    (hmk : ∀ u < (HTrie.build inp.patterns).base.numStates,
      marked u = hogMarkFn inp.patterns (HTrie.build inp.patterns).base u)
    (x : Data 36) (hL : HOGLayoutInv inp x) :
    let H := HTrie.build inp.patterns
    let B := PBFS.build H.base inp.alphabetSize
    HOGMem inp H B rCard up marked (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) x.mem →
    x.regs numStates = H.base.numStates →
    ∃ y, ExecWithin w hogContractAndEmitCode x y (42 * inp.maxS + 25) ∧
      y.regs out = inp.outBase ∧
      outputList y.mem (y.regs out) = encodeHOG inp ∧
      Fits w (y.regs out + (encodeHOG inp).length) ∧
      (∀ a, inp.spaceBound ≤ a → y.mem a = 0) := by
  dsimp only
  intro hM hns
  set P := inp.patterns
  set H := HTrie.build P
  set B := PBFS.build H.base inp.alphabetSize
  obtain ⟨_, hT, hT_maxS', _, _, hqTail', _, _⟩ := phase56Setup inp hv P H B rfl rfl rfl
  obtain ⟨h1_maxS, hmaxS_le, _, _, _⟩ := inp.basic_bounds
  have hsb_out : inp.spaceBound = inp.outBase + 2 + 4 * inp.maxS := rfl
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  -- Step 1: initialize loop counters and write root entry `[0, 0, 0, 0]` at `outBase + 2`.
  set m1 := Function.update x.mem (inp.outBase + 2) 0
  set m2 := Function.update m1 (inp.outBase + 3) 0
  set m3 := Function.update m2 (inp.outBase + 4) 0
  set m4 := Function.update m3 (inp.outBase + 5) 0
  obtain ⟨x₁, he₁, hns₁, hr0₁, hr1₁, hr2₁, hr3₁, hmem₁⟩ :
      ∃ x₁, ExecWithin (B := .standard) w
          (ram[ r0 ← #0; r1 ← numStates - one; r2 ← #1;
                r3 ← out + one; r3 ← r3 + one;
                *r3 ← zero; r3 ← r3 + one;
                *r3 ← zero; r3 ← r3 + one;
                *r3 ← zero; r3 ← r3 + one;
                *r3 ← zero; r3 ← r3 + one ]) x x₁ 14 ∧
        x₁.regs numStates = H.base.numStates ∧
        x₁.regs r0 = 0 ∧ x₁.regs r1 = B.qTail ∧
        x₁.regs r2 = 1 ∧ x₁.regs r3 = inp.outBase + 2 + 4 * 1 ∧
        x₁.mem = m4 := by
    refine WP.exists_execWithin ?_
    have h1le : 1 ≤ H.base.numStates := hT.one_le
    wram_exec [hL.h_zero, hL.h_one, hL.h_out, hns, h1le,
      hfit_le 1 (by omega),
      hfit_le (H.base.numStates - 1) (by omega),
      hfit_le (inp.outBase + 1) (by omega),
      hfit_le (inp.outBase + 2) (by omega),
      hfit_le (inp.outBase + 3) (by omega),
      hfit_le (inp.outBase + 4) (by omega),
      hfit_le (inp.outBase + 5) (by omega),
      hfit_le (inp.outBase + 6) (by omega)]
    exact ⟨by wram_simp [hns], by wram_simp, by wram_simp [hqTail'], by wram_simp,
      by wram_simp [Nat.add_assoc], by wram_simp [m4, m3, m2, m1, Nat.add_assoc]⟩
  have hL₁ := hL.of_preserves he₁ (by decide)
  have hM₁ : HOGMem inp H B rCard up marked (fun _ => 0)
      ContractState.init.nearAnc ContractState.init.nearFail ContractState.init.hogId x₁.mem := by
    rw [hmem₁]
    exact hogMem_write_out
      (hogMem_write_out
        (hogMem_write_out
          (hogMem_write_out hM (by omega) (by omega))
          (by omega) (by omega))
        (by omega) (by omega))
      (by omega) (by omega)
  have hout₁ : Block.HoldsList (inp.outBase + 2) ContractState.init.entries x₁.mem := by
    intro ⟨i, hi⟩
    dsimp only at hi
    rw [hmem₁]
    rw [ContractState.init_entries_length] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · simp only [Block.read, Nat.add_zero, m4, m3, m2, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]; rfl
    · simp only [Block.read, m4, m3, m2]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]; rfl
    · simp only [Block.read, m4, m3]
      rw [Function.update_of_ne (by omega), Function.update_self]; rfl
    · simp only [Block.read, m4]
      rw [Function.update_self]; rfl
  -- Step 2: run BFS contraction loop over `B.qTail` non-root states.
  obtain ⟨x₂, he₂, hL₂, hM₂, hout₂, hr2₂, hr3₂, hcnt_le, hlen_ent⟩ :=
    exec_hogContractLoop inp w hv hw hmk B.qTail 0 ContractState.init x₁ (Nat.zero_add _)
      le_rfl le_rfl rfl (fun _ _ => ⟨hT.one_le, hT.one_le, Nat.zero_lt_one⟩)
      (fun _ _ => ⟨Or.inl rfl, Or.inl rfl⟩) hL₁ hM₁ hout₁ hns₁ hr0₁ hr1₁ hr2₁ hr3₁
  set st' := contractLoop H B (hogMarkFn P H.base) B.qTail 0 ContractState.init
  -- Step 3: write `mem[outBase + 1] := st'.hogCnt` and `mem[outBase] := 1 + 4 * st'.hogCnt`.
  have hsub_le : inp.outBase + 1 ≤ inp.outBase + 2 + 4 * st'.hogCnt := by omega
  have hsub_eq : inp.outBase + 2 + 4 * st'.hogCnt - (inp.outBase + 1) = 1 + 4 * st'.hogCnt := by
    omega
  obtain ⟨y, he₃, hout_reg, hmem₃⟩ :
      ∃ y, ExecWithin (B := .standard) w
          (ram[ r8 ← out + one; *r8 ← r2; r9 ← r3 - r8; *out ← r9 ]) x₂ y 5 ∧
        y.regs out = inp.outBase ∧
        y.mem = Function.update
          (Function.update x₂.mem (inp.outBase + 1) st'.hogCnt)
          inp.outBase (1 + 4 * st'.hogCnt) := by
    refine WP.exists_execWithin ?_
    wram_exec [hL₂.h_one, hL₂.h_out, hr2₂, hr3₂, hsub_le,
      hfit_le (inp.outBase + 1) (by omega),
      hfit_le (inp.outBase + 2 + 4 * st'.hogCnt - (inp.outBase + 1)) (by omega)]
    exact ⟨by wram_simp [hL₂.h_out], by wram_simp [hsub_eq]⟩
  have henc_eq : encodeHOG inp = st'.hogCnt :: st'.entries := encodeHOG_eq inp
  have hlen_cons : (st'.hogCnt :: st'.entries).length = 1 + 4 * st'.hogCnt := by
    rw [List.length_cons, hlen_ent]; omega
  have henc_len : (encodeHOG inp).length = 1 + 4 * st'.hogCnt := by
    rw [henc_eq, hlen_cons]
  have houtput : outputList y.mem (y.regs out) = encodeHOG inp := by
    rw [hout_reg, outputList_eq_iff, henc_eq, hlen_cons, hmem₃]
    refine ⟨Function.update_self _ _ _, fun ⟨i, hi⟩ => ?_⟩
    dsimp only at hi
    change Function.update (Function.update x₂.mem (inp.outBase + 1) st'.hogCnt) inp.outBase
        (1 + 4 * st'.hogCnt) (inp.outBase + 1 + i) = (st'.hogCnt :: st'.entries)[i]'hi
    rcases i with _ | j
    · simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [Function.update_of_ne (by omega), Function.update_self]
    · simp only [List.getElem_cons_succ]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hj : j < st'.entries.length := by
        simp only [List.length_cons] at hi; omega
      rw [show inp.outBase + 1 + (j + 1) = inp.outBase + 2 + j by omega]
      exact hout₂.get j hj
  have hMy := hogMem_write_out (a := inp.outBase) (v := 1 + 4 * st'.hogCnt)
    (hogMem_write_out (a := inp.outBase + 1) (v := st'.hogCnt) hM₂ (by omega) (by omega))
    (by omega) (by omega)
  exact ⟨y, (he₁.seq (he₂.seq he₃)).mono (by omega), hout_reg, houtput,
    hfit_le (y.regs out + (encodeHOG inp).length) (by rw [hout_reg, henc_len]; omega),
    fun a ha => by rw [hmem₃]; exact hMy.hi_zero a ha⟩

end Papers.arxiv_2102_12824

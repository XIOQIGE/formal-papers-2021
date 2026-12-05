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
public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Structured
public import Papers.arxiv_2102_12824.WordRAM.Code
public import Papers.arxiv_2102_12824.WordRAM.Model

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Workspace Memory Invariant `HOGMem` and Phase 1 Verification (`Build-HOG`)

Defines the unified workspace memory invariant `HOGMem` (including the contiguous prefix-space
guard `hi_zero : ∀ a, inp.spaceBound ≤ a → mem a = 0`), single-cell framing lemmas, and the
machine-checked Word-RAM execution proof for **Phase 1** (`exec_hogSetupAndClear`): header decode,
base-address setup, and zero-fill of `[trieBase, outBase)`.

## Main definitions

* `Papers.«arxiv-2102.12824».HOGMem`

## Main results

* `Papers.«arxiv-2102.12824».hogLayout_order`
* `Papers.«arxiv-2102.12824».exec_hogSetupAndClear`
-/

public section

namespace Papers.arxiv_2102_12824

open Cslib.WordRAM
open Cslib.Algorithms.Lean.AhoCorasick
open Cslib.Algorithms.WordRAM.AhoCorasick
open HOGReg

/-! ## Unified workspace memory invariant `HOGMem` and region-disjointness helpers -/

/-- Unified Word-RAM workspace memory invariant spanning all 6 phases of `buildHOGCode`,
plus the contiguous space-footprint invariant `hi_zero` guaranteeing every modified address lies
strictly below `inp.spaceBound`. -/
structure HOGMem (inp : HOGInput) (H : HTrie) (B : PBFS)
    (rCard up marked childSum nearAnc nearFail hogId : ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  pats : Block.HoldsList inp.patBase (encodePatterns inp.patterns) mem
  trie_cell : ∀ u < inp.maxS, ∀ c < inp.alphabetSize,
    mem (inp.trieBase + u * inp.alphabetSize + c) = H.base.trie u c
  delta_cell : ∀ u < inp.maxS, ∀ c < inp.alphabetSize,
    mem (inp.deltaBase + u * inp.alphabetSize + c) = B.delta u c
  parent_cell : ∀ u < inp.maxS, mem (inp.parentBase + u) = H.parent u
  depth_cell : ∀ u < inp.maxS, mem (inp.depthBase + u) = H.base.depth u
  patIdx_cell : ∀ u < inp.maxS, mem (inp.patIdxBase + u) = H.patIdx u
  fail_cell : ∀ u < inp.maxS, mem (inp.failBase + u) = B.fail u
  queue_cell : ∀ i < inp.maxS, mem (inp.queueBase + i) = B.queue i
  leafCnt_cell : ∀ u < inp.maxS, mem (inp.leafCntBase + u) = H.leafCnt u
  rCard_cell : ∀ u < inp.maxS, mem (inp.rCardBase + u) = rCard u
  up_cell : ∀ u < inp.maxS, mem (inp.upBase + u) = up u
  marked_cell : ∀ u < inp.maxS, mem (inp.markedBase + u) = marked u
  childSum_cell : ∀ u < inp.maxS, mem (inp.childSumBase + u) = childSum u
  nearAnc_cell : ∀ u < inp.maxS, mem (inp.nearAncBase + u) = nearAnc u
  nearFail_cell : ∀ u < inp.maxS, mem (inp.nearFailBase + u) = nearFail u
  hogId_cell : ∀ u < inp.maxS, mem (inp.hogIdBase + u) = hogId u
  hi_zero : ∀ a, inp.spaceBound ≤ a → mem a = 0

/-- Arithmetic helper bundling all base-address equations of `HOGInput`. -/
theorem hogLayout_order (inp : HOGInput) :
    inp.maxS = totalLen inp.patterns + 1 ∧
    inp.patBase = 4 ∧
    inp.trieBase = 4 + inp.patterns.length + totalLen inp.patterns ∧
    inp.deltaBase = inp.trieBase + inp.maxS * inp.alphabetSize ∧
    inp.parentBase = inp.deltaBase + inp.maxS * inp.alphabetSize ∧
    inp.depthBase = inp.parentBase + inp.maxS ∧
    inp.patIdxBase = inp.depthBase + inp.maxS ∧
    inp.failBase = inp.patIdxBase + inp.maxS ∧
    inp.queueBase = inp.failBase + inp.maxS ∧
    inp.leafCntBase = inp.queueBase + inp.maxS ∧
    inp.rCardBase = inp.leafCntBase + inp.maxS ∧
    inp.upBase = inp.rCardBase + inp.maxS ∧
    inp.pnodeBase = inp.upBase + inp.maxS ∧
    inp.borderBase = inp.pnodeBase + inp.maxS ∧
    inp.markedBase = inp.borderBase + inp.maxS ∧
    inp.childSumBase = inp.markedBase + inp.maxS ∧
    inp.nearAncBase = inp.childSumBase + inp.maxS ∧
    inp.nearFailBase = inp.nearAncBase + inp.maxS ∧
    inp.hogIdBase = inp.nearFailBase + inp.maxS ∧
    inp.outBase = inp.hogIdBase + inp.maxS ∧
    inp.spaceBound = inp.outBase + 2 + 4 * inp.maxS :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- Monotone sequence of the 19 region boundary addresses in `HOGInput`. -/
@[expose] def HOGInput.regBase (inp : HOGInput) (i : Fin 19) : ℕ :=
  match i.val with
  | 0 => inp.patBase
  | 1 => inp.trieBase
  | 2 => inp.deltaBase
  | 3 => inp.parentBase
  | 4 => inp.depthBase
  | 5 => inp.patIdxBase
  | 6 => inp.failBase
  | 7 => inp.queueBase
  | 8 => inp.leafCntBase
  | 9 => inp.rCardBase
  | 10 => inp.upBase
  | 11 => inp.pnodeBase
  | 12 => inp.markedBase
  | 13 => inp.childSumBase
  | 14 => inp.nearAncBase
  | 15 => inp.nearFailBase
  | 16 => inp.hogIdBase
  | 17 => inp.outBase
  | _ => inp.spaceBound

private theorem regBase_step (inp : HOGInput) (i : Fin 18) :
    inp.regBase i.castSucc ≤ inp.regBase i.succ := by
  rcases i with ⟨k, hk⟩
  match k with
  | 0 => change 4 ≤ 4 + inp.patterns.length + totalLen inp.patterns; omega
  | 1 => exact Nat.le_add_right _ _
  | 2 => exact Nat.le_add_right _ _
  | 3 => exact Nat.le_add_right _ _
  | 4 => exact Nat.le_add_right _ _
  | 5 => exact Nat.le_add_right _ _
  | 6 => exact Nat.le_add_right _ _
  | 7 => exact Nat.le_add_right _ _
  | 8 => exact Nat.le_add_right _ _
  | 9 => exact Nat.le_add_right _ _
  | 10 => exact Nat.le_add_right _ _
  | 11 =>
    exact le_trans (Nat.le_add_right inp.pnodeBase inp.maxS)
      (Nat.le_add_right inp.borderBase inp.maxS)
  | 12 => exact Nat.le_add_right _ _
  | 13 => exact Nat.le_add_right _ _
  | 14 => exact Nat.le_add_right _ _
  | 15 => exact Nat.le_add_right _ _
  | 16 => exact Nat.le_add_right _ _
  | 17 => exact le_trans (Nat.le_add_right inp.outBase 2) (Nat.le_add_right _ _)
  | _ + 18 => omega

private theorem regBase_mono_aux (inp : HOGInput) :
    ∀ (b a : ℕ) (ha : a < 19) (hb : b < 19), a ≤ b → inp.regBase ⟨a, ha⟩ ≤ inp.regBase ⟨b, hb⟩
  | 0, a, ha, hb, hab => by
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | b' + 1, a, ha, hb, hab => by
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (regBase_mono_aux inp b' a ha (by omega) (by omega))
        (regBase_step inp ⟨b', by omega⟩)

/-- Monotonicity of the 19 workspace region boundaries `HOGInput.regBase`. -/
theorem HOGInput.regBase_mono (inp : HOGInput) {i j : Fin 19} (hij : i ≤ j) :
    inp.regBase i ≤ inp.regBase j :=
  regBase_mono_aux inp j.val i.val i.isLt j.isLt hij

/-- Disjointness of two distinct workspace regions `i ≠ j`. -/
theorem HOGInput.reg_ne {inp : HOGInput} {i j : Fin 18} {x y : ℕ}
    (hij : i ≠ j)
    (hx : inp.regBase i.castSucc ≤ x ∧ x < inp.regBase i.succ)
    (hy : inp.regBase j.castSucc ≤ y ∧ y < inp.regBase j.succ) : x ≠ y := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := hlt
    exact ne_of_lt (lt_of_lt_of_le hx.2 (le_trans (inp.regBase_mono hle) hy.1))
  · have hle : j.succ ≤ i.castSucc := hgt
    exact ne_of_gt (lt_of_lt_of_le hy.2 (le_trans (inp.regBase_mono hle) hx.1))

private theorem reg_ne_hi {inp : HOGInput} {i : Fin 18} {x y : ℕ}
    (hx : inp.regBase i.castSucc ≤ x ∧ x < inp.regBase i.succ)
    (hy : inp.spaceBound ≤ y) : y ≠ x :=
  ne_of_gt (lt_of_lt_of_le hx.2 (le_trans (inp.regBase_mono (Fin.le_last _)) hy))

/-- Word-size fit for any address below region boundary `r.succ`. -/
theorem HOGInput.fits_of_lt_reg (inp : HOGInput) {w : ℕ} (hw : Fits w inp.wordBound)
    (r : Fin 19) {a : ℕ} (ha : a ≤ inp.regBase r) : Fits w a :=
  inp.fits_of_le_spaceBound hw (le_trans ha (inp.regBase_mono (Fin.le_last r)))

/-- `patBase + (encodePatterns patterns).length = trieBase`. -/
theorem HOGInput.patBase_add_length_encodePatterns (inp : HOGInput) :
    inp.patBase + (encodePatterns inp.patterns).length = inp.trieBase := by
  have hlen := length_encodePatterns inp.patterns
  rw [totalPatternLen_eq_totalLen] at hlen
  change 4 + (encodePatterns inp.patterns).length = 4 + inp.patterns.length + totalLen inp.patterns
  omega

/-- Basic scalar bounds below `inp.spaceBound` (`maxS`, `|P|`, `maxS * σ`, `trieBase`). -/
theorem HOGInput.basic_bounds (inp : HOGInput) :
    1 ≤ inp.maxS ∧ inp.maxS ≤ inp.spaceBound ∧ inp.patterns.length ≤ inp.spaceBound ∧
    inp.maxS * inp.alphabetSize ≤ inp.spaceBound ∧ inp.trieBase ≤ inp.spaceBound := by
  have hsb := inp.spaceBound_eq
  rw [Nat.mul_assoc] at hsb
  have h1 : 1 ≤ inp.maxS := inp.one_le_maxS
  exact ⟨h1, by omega, by omega, by omega, inp.regBase_mono (by decide : (1 : Fin 19) ≤ 18)⟩

/-- Any address `a < trieBase` is strictly below `b + d` when `b = inp.regBase r` (`1 ≤ r`). -/
theorem HOGInput.ne_of_lt_trieBase (inp : HOGInput) {a : ℕ} (ha : a < inp.trieBase)
    (r : Fin 19) (hr : (1 : Fin 19) ≤ r) (b d : ℕ) (hb : b = inp.regBase r := by rfl) :
    a ≠ b + d :=
  hb ▸ ne_of_lt (lt_of_lt_of_le ha (le_trans (inp.regBase_mono hr) (Nat.le_add_right _ _)))

/-- Reading the length prefix of `encodePatterns (p :: ps)` from a `Block.HoldsList`. -/
theorem holdsList_encodePatterns_head {mem : ℕ → ℕ} {base : ℕ} {p : List ℕ}
    {ps : List (List ℕ)} (h : Block.HoldsList base (encodePatterns (p :: ps)) mem) :
    mem base = p.length := by
  have h0 := h.get 0 (by simp [encodePatterns])
  simpa [encodePatterns, Block.read] using h0

/-- Extracting the pattern slice `p` from `Block.HoldsList base (encodePatterns (p :: ps)) mem`. -/
theorem holdsList_encodePatterns_pat {mem : ℕ → ℕ} {base : ℕ} {p : List ℕ}
    {ps : List (List ℕ)} (h : Block.HoldsList base (encodePatterns (p :: ps)) mem) :
    Block.HoldsList (base + 1) p mem := by
  intro ⟨i, hi⟩
  dsimp only at hi
  have hlt : i + 1 < (encodePatterns (p :: ps)).length := by
    simp only [encodePatterns, List.length_cons, List.length_append]
    omega
  have h1 := h.get (i + 1) hlt
  have h2 : (encodePatterns (p :: ps))[i + 1]'hlt = p[i]'hi := by
    simp [encodePatterns, List.getElem_append_left hi]
  simpa [Block.read, Nat.add_assoc, Nat.add_comm 1 i, h2] using h1

/-- Extracting the tail `encodePatterns ps` from `Block.HoldsList base (encodePatterns (p :: ps))`
in memory `mem`. -/
theorem holdsList_encodePatterns_tail {mem : ℕ → ℕ} {base : ℕ} {p : List ℕ}
    {ps : List (List ℕ)} (h : Block.HoldsList base (encodePatterns (p :: ps)) mem) :
    Block.HoldsList (base + 1 + p.length) (encodePatterns ps) mem := by
  intro ⟨i, hi⟩
  dsimp only at hi
  have hlt : p.length + i + 1 < (encodePatterns (p :: ps)).length := by
    simp only [encodePatterns, List.length_cons, List.length_append]
    omega
  have h1 := h.get (p.length + i + 1) hlt
  have h2 : (encodePatterns (p :: ps))[p.length + i + 1]'hlt = (encodePatterns ps)[i]'hi := by
    simp only [encodePatterns, List.getElem_cons_succ]
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  rw [Block.read, show base + 1 + p.length + i = base + (p.length + i + 1) by omega, h1, h2]
  rfl

private theorem cell2_in {base maxS σ u c : ℕ} (hu : u < maxS) (hc : c < σ) :
    base ≤ base + u * σ + c ∧ base + u * σ + c < base + maxS * σ := by
  have hmul : u * σ + c < maxS * σ := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hc
  exact ⟨by omega, by omega⟩

private theorem cell1_in {base maxS u : ℕ} (hu : u < maxS) :
    base ≤ base + u ∧ base + u < base + maxS :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hu base⟩

private theorem pat_in (inp : HOGInput) {x : ℕ}
    (hx1 : inp.patBase ≤ x) (hx2 : x < inp.patBase + (encodePatterns inp.patterns).length) :
    inp.regBase (0 : Fin 18).castSucc ≤ x ∧ x < inp.regBase (0 : Fin 18).succ := by
  have hlen := inp.patBase_add_length_encodePatterns
  exact ⟨hx1, by change x < inp.trieBase; omega⟩

private theorem keep {r k : Fin 18} (hne : r ≠ k) {α : Type*} {x : α} {P : Prop} :
    (r ≠ k → x = x) ∧ (r = k → P) :=
  ⟨fun _ => rfl, fun h => absurd h hne⟩

private theorem upd {k : Fin 18} {P Q : Prop} (hq : Q) :
    (k ≠ k → P) ∧ (k = k → Q) :=
  ⟨fun h => absurd rfl h, fun _ => hq⟩

/-- Generic single-write preservation lemma for `HOGMem`: if `a` belongs to region `r : Fin 18`,
every region `j ≠ r` is automatically preserved by `Function.update mem a v`. -/
private theorem HOGMem.update_in_region {inp : HOGInput} {H H' : HTrie} {B B' : PBFS}
    {rCard rCard' up up' marked marked' childSum childSum' nearAnc nearAnc' nearFail nearFail'
      hogId hogId' mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    (r : Fin 18) {a v : ℕ} (ha : inp.regBase r.castSucc ≤ a ∧ a < inp.regBase r.succ)
    (hpats : r = 0 →
      Block.HoldsList inp.patBase (encodePatterns inp.patterns) (Function.update mem a v) := by
      exact fun h => absurd h (by decide))
    (htrie : ∀ u < inp.maxS, ∀ c < inp.alphabetSize,
      (r ≠ 1 → H'.base.trie u c = H.base.trie u c) ∧
      (r = 1 →
        Function.update mem a v (inp.trieBase + u * inp.alphabetSize + c) = H'.base.trie u c) := by
      exact fun _ _ _ _ => keep (by decide))
    (hdelta : ∀ u < inp.maxS, ∀ c < inp.alphabetSize,
      (r ≠ 2 → B'.delta u c = B.delta u c) ∧
      (r = 2 →
        Function.update mem a v (inp.deltaBase + u * inp.alphabetSize + c) = B'.delta u c) := by
      exact fun _ _ _ _ => keep (by decide))
    (hpar : ∀ u < inp.maxS,
      (r ≠ 3 → H'.parent u = H.parent u) ∧
      (r = 3 → Function.update mem a v (inp.parentBase + u) = H'.parent u) := by
      exact fun _ _ => keep (by decide))
    (hdep : ∀ u < inp.maxS,
      (r ≠ 4 → H'.base.depth u = H.base.depth u) ∧
      (r = 4 → Function.update mem a v (inp.depthBase + u) = H'.base.depth u) := by
      exact fun _ _ => keep (by decide))
    (hpi : ∀ u < inp.maxS,
      (r ≠ 5 → H'.patIdx u = H.patIdx u) ∧
      (r = 5 → Function.update mem a v (inp.patIdxBase + u) = H'.patIdx u) := by
      exact fun _ _ => keep (by decide))
    (hfail : ∀ u < inp.maxS,
      (r ≠ 6 → B'.fail u = B.fail u) ∧
      (r = 6 → Function.update mem a v (inp.failBase + u) = B'.fail u) := by
      exact fun _ _ => keep (by decide))
    (hqueue : ∀ i < inp.maxS,
      (r ≠ 7 → B'.queue i = B.queue i) ∧
      (r = 7 → Function.update mem a v (inp.queueBase + i) = B'.queue i) := by
      exact fun _ _ => keep (by decide))
    (hlc : ∀ u < inp.maxS,
      (r ≠ 8 → H'.leafCnt u = H.leafCnt u) ∧
      (r = 8 → Function.update mem a v (inp.leafCntBase + u) = H'.leafCnt u) := by
      exact fun _ _ => keep (by decide))
    (hrc : ∀ u < inp.maxS,
      (r ≠ 9 → rCard' u = rCard u) ∧
      (r = 9 → Function.update mem a v (inp.rCardBase + u) = rCard' u) := by
      exact fun _ _ => keep (by decide))
    (hup : ∀ u < inp.maxS,
      (r ≠ 10 → up' u = up u) ∧
      (r = 10 → Function.update mem a v (inp.upBase + u) = up' u) := by
      exact fun _ _ => keep (by decide))
    (hmk : ∀ u < inp.maxS,
      (r ≠ 12 → marked' u = marked u) ∧
      (r = 12 → Function.update mem a v (inp.markedBase + u) = marked' u) := by
      exact fun _ _ => keep (by decide))
    (hcs : ∀ u < inp.maxS,
      (r ≠ 13 → childSum' u = childSum u) ∧
      (r = 13 → Function.update mem a v (inp.childSumBase + u) = childSum' u) := by
      exact fun _ _ => keep (by decide))
    (hna : ∀ u < inp.maxS,
      (r ≠ 14 → nearAnc' u = nearAnc u) ∧
      (r = 14 → Function.update mem a v (inp.nearAncBase + u) = nearAnc' u) := by
      exact fun _ _ => keep (by decide))
    (hnf : ∀ u < inp.maxS,
      (r ≠ 15 → nearFail' u = nearFail u) ∧
      (r = 15 → Function.update mem a v (inp.nearFailBase + u) = nearFail' u) := by
      exact fun _ _ => keep (by decide))
    (hid : ∀ u < inp.maxS,
      (r ≠ 16 → hogId' u = hogId u) ∧
      (r = 16 → Function.update mem a v (inp.hogIdBase + u) = hogId' u) := by
      exact fun _ _ => keep (by decide)) :
    HOGMem inp H' B' rCard' up' marked' childSum' nearAnc' nearFail' hogId'
      (Function.update mem a v) where
  pats := by
    by_cases hr : r = 0
    · exact hpats hr
    · exact hM.pats.frame fun x hx1 hx2 =>
        Function.update_of_ne (inp.reg_ne (Ne.symm hr) (pat_in inp hx1 hx2) ha) _ _
  trie_cell := fun u hu c hc => by
    by_cases hr : r = 1
    · exact (htrie u hu c hc).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 1) (Ne.symm hr) (cell2_in (base := inp.trieBase) hu hc) ha),
        (htrie u hu c hc).1 hr]
      exact hM.trie_cell u hu c hc
  delta_cell := fun u hu c hc => by
    by_cases hr : r = 2
    · exact (hdelta u hu c hc).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 2) (Ne.symm hr) (cell2_in (base := inp.deltaBase) hu hc) ha),
        (hdelta u hu c hc).1 hr]
      exact hM.delta_cell u hu c hc
  parent_cell := fun u hu => by
    by_cases hr : r = 3
    · exact (hpar u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 3) (Ne.symm hr) (cell1_in (base := inp.parentBase) hu) ha),
        (hpar u hu).1 hr]
      exact hM.parent_cell u hu
  depth_cell := fun u hu => by
    by_cases hr : r = 4
    · exact (hdep u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 4) (Ne.symm hr) (cell1_in (base := inp.depthBase) hu) ha),
        (hdep u hu).1 hr]
      exact hM.depth_cell u hu
  patIdx_cell := fun u hu => by
    by_cases hr : r = 5
    · exact (hpi u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 5) (Ne.symm hr) (cell1_in (base := inp.patIdxBase) hu) ha),
        (hpi u hu).1 hr]
      exact hM.patIdx_cell u hu
  fail_cell := fun u hu => by
    by_cases hr : r = 6
    · exact (hfail u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 6) (Ne.symm hr) (cell1_in (base := inp.failBase) hu) ha),
        (hfail u hu).1 hr]
      exact hM.fail_cell u hu
  queue_cell := fun i hi => by
    by_cases hr : r = 7
    · exact (hqueue i hi).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 7) (Ne.symm hr) (cell1_in (base := inp.queueBase) hi) ha),
        (hqueue i hi).1 hr]
      exact hM.queue_cell i hi
  leafCnt_cell := fun u hu => by
    by_cases hr : r = 8
    · exact (hlc u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 8) (Ne.symm hr) (cell1_in (base := inp.leafCntBase) hu) ha),
        (hlc u hu).1 hr]
      exact hM.leafCnt_cell u hu
  rCard_cell := fun u hu => by
    by_cases hr : r = 9
    · exact (hrc u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 9) (Ne.symm hr) (cell1_in (base := inp.rCardBase) hu) ha),
        (hrc u hu).1 hr]
      exact hM.rCard_cell u hu
  up_cell := fun u hu => by
    by_cases hr : r = 10
    · exact (hup u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 10) (Ne.symm hr) (cell1_in (base := inp.upBase) hu) ha),
        (hup u hu).1 hr]
      exact hM.up_cell u hu
  marked_cell := fun u hu => by
    by_cases hr : r = 12
    · exact (hmk u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 12) (Ne.symm hr) (cell1_in (base := inp.markedBase) hu) ha),
        (hmk u hu).1 hr]
      exact hM.marked_cell u hu
  childSum_cell := fun u hu => by
    by_cases hr : r = 13
    · exact (hcs u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 13) (Ne.symm hr) (cell1_in (base := inp.childSumBase) hu) ha),
        (hcs u hu).1 hr]
      exact hM.childSum_cell u hu
  nearAnc_cell := fun u hu => by
    by_cases hr : r = 14
    · exact (hna u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 14) (Ne.symm hr) (cell1_in (base := inp.nearAncBase) hu) ha),
        (hna u hu).1 hr]
      exact hM.nearAnc_cell u hu
  nearFail_cell := fun u hu => by
    by_cases hr : r = 15
    · exact (hnf u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 15) (Ne.symm hr) (cell1_in (base := inp.nearFailBase) hu) ha),
        (hnf u hu).1 hr]
      exact hM.nearFail_cell u hu
  hogId_cell := fun u hu => by
    by_cases hr : r = 16
    · exact (hid u hu).2 hr
    · rw [Function.update_of_ne
          (inp.reg_ne (i := 16) (Ne.symm hr) (cell1_in (base := inp.hogIdBase) hu) ha),
        (hid u hu).1 hr]
      exact hM.hogId_cell u hu
  hi_zero := fun x hx => by
    rw [Function.update_of_ne (reg_ne_hi ha hx)]
    exact hM.hi_zero x hx

private theorem update_cell1_eq {base u₀ u v : ℕ} {f mem : ℕ → ℕ}
    (hm : mem (base + u) = f u) :
    Function.update mem (base + u₀) v (base + u) = Function.update f u₀ v u := by
  by_cases h : u = u₀
  · subst h; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne h, hm]

private theorem update_cell2_eq {base σ u₀ a₀ u c v : ℕ} {f : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (ha₀ : a₀ < σ) (hc : c < σ) (hm : mem (base + u * σ + c) = f u c) :
    Function.update mem (base + (u₀ * σ + a₀)) v (base + u * σ + c) =
      if u = u₀ ∧ c = a₀ then v else f u c := by
  by_cases huc : u = u₀ ∧ c = a₀
  · rw [huc.1, huc.2, Nat.add_assoc, Function.update_self]
    simp only [and_self, ↓reduceIte]
  · have hne : base + u * σ + c ≠ base + (u₀ * σ + a₀) := fun heq =>
      huc (Nat.eq_of_add_mul_eq (b := u) (b' := u₀) hc ha₀ (by omega)).symm
    rw [Function.update_of_ne hne, hm]
    simp only [huc, ↓reduceIte]

/-- Writing to a scratch address in `[pnodeBase, markedBase)` or `[outBase, spaceBound)` preserves
every field of `HOGMem`. -/
theorem HOGMem.write_scratch {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {a v : ℕ}
    (ha : (inp.pnodeBase ≤ a ∧ a < inp.markedBase) ∨ (inp.outBase ≤ a ∧ a < inp.spaceBound)) :
    HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId (Function.update mem a v) := by
  rcases ha with ha1 | ha2
  · exact hM.update_in_region 11 ha1
  · exact hM.update_in_region 17 ha2

/-- Writing to `deltaBase + u₀ * σ + a₀` updates only `B.delta`. -/
theorem HOGMem.write_delta {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {u₀ a₀ v : ℕ} (hu₀ : u₀ < inp.maxS) (ha₀ : a₀ < inp.alphabetSize) :
    HOGMem inp H { B with delta := fun u c => if u = u₀ ∧ c = a₀ then v else B.delta u c }
      rCard up marked childSum nearAnc nearFail hogId
      (Function.update mem (inp.deltaBase + (u₀ * inp.alphabetSize + a₀)) v) := by
  have ha : inp.regBase (2 : Fin 18).castSucc ≤ inp.deltaBase + (u₀ * inp.alphabetSize + a₀) ∧
      inp.deltaBase + (u₀ * inp.alphabetSize + a₀) < inp.regBase (2 : Fin 18).succ := by
    have h := cell2_in (base := inp.deltaBase) hu₀ ha₀
    exact ⟨by change inp.deltaBase ≤ _; omega,
      by change _ < inp.deltaBase + inp.maxS * inp.alphabetSize; omega⟩
  exact hM.update_in_region 2 ha
    (hdelta := fun u hu c hc => upd (update_cell2_eq ha₀ hc (hM.delta_cell u hu c hc)))

/-- Writing to `failBase + s` updates only `B.fail`. -/
theorem HOGMem.write_fail {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {s v : ℕ} (hs : s < inp.maxS) :
    HOGMem inp H { B with fail := Function.update B.fail s v }
      rCard up marked childSum nearAnc nearFail hogId
      (Function.update mem (inp.failBase + s) v) :=
  hM.update_in_region 6 (cell1_in (base := inp.failBase) hs)
    (hfail := fun u hu => upd (update_cell1_eq (hM.fail_cell u hu)))

/-- Writing to `queueBase + qt` updates only `B.queue`. -/
theorem HOGMem.write_queue {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {qt v : ℕ} (hqt : qt < inp.maxS) :
    HOGMem inp H { B with queue := Function.update B.queue qt v }
      rCard up marked childSum nearAnc nearFail hogId
      (Function.update mem (inp.queueBase + qt) v) :=
  hM.update_in_region 7 (cell1_in (base := inp.queueBase) hqt)
    (hqueue := fun i hi => upd (update_cell1_eq (hM.queue_cell i hi)))

/-- Writing to `rCardBase + u₀` updates only `rCard`. -/
theorem HOGMem.write_rCard {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {u₀ v : ℕ} (hu₀ : u₀ < inp.maxS) :
    HOGMem inp H B (Function.update rCard u₀ v) up marked childSum nearAnc nearFail hogId
      (Function.update mem (inp.rCardBase + u₀) v) :=
  hM.update_in_region 9 (cell1_in (base := inp.rCardBase) hu₀)
    (hrc := fun u hu => upd (update_cell1_eq (hM.rCard_cell u hu)))

/-- Writing to `upBase + u₀` updates only `up`. -/
theorem HOGMem.write_up {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {u₀ v : ℕ} (hu₀ : u₀ < inp.maxS) :
    HOGMem inp H B rCard (Function.update up u₀ v) marked childSum nearAnc nearFail hogId
      (Function.update mem (inp.upBase + u₀) v) :=
  hM.update_in_region 10 (cell1_in (base := inp.upBase) hu₀)
    (hup := fun u hu => upd (update_cell1_eq (hM.up_cell u hu)))

/-- Writing to `markedBase + u₀` updates only `marked`. -/
theorem HOGMem.write_marked {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {u₀ v : ℕ} (hu₀ : u₀ < inp.maxS) :
    HOGMem inp H B rCard up (Function.update marked u₀ v) childSum nearAnc nearFail hogId
      (Function.update mem (inp.markedBase + u₀) v) :=
  hM.update_in_region 12 (cell1_in (base := inp.markedBase) hu₀)
    (hmk := fun u hu => upd (update_cell1_eq (hM.marked_cell u hu)))

/-- Writing to `childSumBase + u₀` updates only `childSum`. -/
theorem HOGMem.write_childSum {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {u₀ v : ℕ} (hu₀ : u₀ < inp.maxS) :
    HOGMem inp H B rCard up marked (Function.update childSum u₀ v) nearAnc nearFail hogId
      (Function.update mem (inp.childSumBase + u₀) v) :=
  hM.update_in_region 13 (cell1_in (base := inp.childSumBase) hu₀)
    (hcs := fun u hu => upd (update_cell1_eq (hM.childSum_cell u hu)))

/-- Writing to `nearAncBase + u₀` updates only `nearAnc`. -/
theorem HOGMem.write_nearAnc {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {u₀ v : ℕ} (hu₀ : u₀ < inp.maxS) :
    HOGMem inp H B rCard up marked childSum (Function.update nearAnc u₀ v) nearFail hogId
      (Function.update mem (inp.nearAncBase + u₀) v) :=
  hM.update_in_region 14 (cell1_in (base := inp.nearAncBase) hu₀)
    (hna := fun u hu => upd (update_cell1_eq (hM.nearAnc_cell u hu)))

/-- Writing to `nearFailBase + u₀` updates only `nearFail`. -/
theorem HOGMem.write_nearFail {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {u₀ v : ℕ} (hu₀ : u₀ < inp.maxS) :
    HOGMem inp H B rCard up marked childSum nearAnc (Function.update nearFail u₀ v) hogId
      (Function.update mem (inp.nearFailBase + u₀) v) :=
  hM.update_in_region 15 (cell1_in (base := inp.nearFailBase) hu₀)
    (hnf := fun u hu => upd (update_cell1_eq (hM.nearFail_cell u hu)))

/-- Writing to `hogIdBase + u₀` updates only `hogId`. -/
theorem HOGMem.write_hogId {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {u₀ v : ℕ} (hu₀ : u₀ < inp.maxS) :
    HOGMem inp H B rCard up marked childSum nearAnc nearFail (Function.update hogId u₀ v)
      (Function.update mem (inp.hogIdBase + u₀) v) :=
  hM.update_in_region 16 (cell1_in (base := inp.hogIdBase) hu₀)
    (hid := fun u hu => upd (update_cell1_eq (hM.hogId_cell u hu)))

/-- Updating `PBFS` fields that do not affect memory (`qHead`, `qTail`, `outHead`, `outNext`)
preserves `HOGMem`. -/
theorem HOGMem.of_pbfs_eq {inp : HOGInput} {H : HTrie} {B₁ B₂ : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B₁ rCard up marked childSum nearAnc nearFail hogId mem)
    (hd : B₂.delta = B₁.delta) (hf : B₂.fail = B₁.fail) (hq : B₂.queue = B₁.queue) :
    HOGMem inp H B₂ rCard up marked childSum nearAnc nearFail hogId mem where
  pats := hM.pats
  trie_cell := hM.trie_cell
  delta_cell := fun u hu c hc => (hM.delta_cell u hu c hc).trans (by rw [hd])
  parent_cell := hM.parent_cell
  depth_cell := hM.depth_cell
  patIdx_cell := hM.patIdx_cell
  fail_cell := fun u hu => (hM.fail_cell u hu).trans (by rw [hf])
  queue_cell := fun i hi => (hM.queue_cell i hi).trans (by rw [hq])
  leafCnt_cell := hM.leafCnt_cell
  rCard_cell := hM.rCard_cell
  up_cell := hM.up_cell
  marked_cell := hM.marked_cell
  childSum_cell := hM.childSum_cell
  nearAnc_cell := hM.nearAnc_cell
  nearFail_cell := hM.nearFail_cell
  hogId_cell := hM.hogId_cell
  hi_zero := hM.hi_zero

/-- Combined trie-allocation update for Phase 2 (`trie`, `parent`, `depth`, `patIdx`). -/
theorem HOGMem.stepChar_new {inp : HOGInput} {H : HTrie} {B : PBFS}
    {rCard up marked childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B rCard up marked childSum nearAnc nearFail hogId mem)
    {idx u₀ a : ℕ} (hu₀ : u₀ < inp.maxS) (ha : a < inp.alphabetSize)
    (hs : H.base.numStates < inp.maxS) (h0 : H.base.trie u₀ a = 0) :
    let s := H.base.numStates
    HOGMem inp (H.stepChar idx u₀ a).1 B rCard up marked childSum nearAnc nearFail hogId
      (Function.update
        (Function.update
          (Function.update
            (Function.update mem (inp.trieBase + (u₀ * inp.alphabetSize + a)) s)
            (inp.parentBase + s) u₀)
          (inp.depthBase + s) (H.base.depth u₀ + 1))
        (inp.patIdxBase + s) idx) := by
  set s := H.base.numStates
  have htr_in : inp.regBase (1 : Fin 18).castSucc ≤ inp.trieBase + (u₀ * inp.alphabetSize + a) ∧
      inp.trieBase + (u₀ * inp.alphabetSize + a) < inp.regBase (1 : Fin 18).succ := by
    have h := cell2_in (base := inp.trieBase) hu₀ ha
    exact ⟨by change inp.trieBase ≤ _; omega,
      by change _ < inp.trieBase + inp.maxS * inp.alphabetSize; omega⟩
  set H₁ : HTrie :=
    { H with base := { H.base with
        trie := fun u c => if u = u₀ ∧ c = a then s else H.base.trie u c } }
  have hM₁ : HOGMem inp H₁ B rCard up marked childSum nearAnc nearFail hogId
      (Function.update mem (inp.trieBase + (u₀ * inp.alphabetSize + a)) s) :=
    hM.update_in_region 1 htr_in
      (htrie := fun u hu c hc => upd (update_cell2_eq ha hc (hM.trie_cell u hu c hc)))
  set H₂ : HTrie := { H₁ with parent := Function.update H.parent s u₀ }
  have hM₂ : HOGMem inp H₂ B rCard up marked childSum nearAnc nearFail hogId
      (Function.update
        (Function.update mem (inp.trieBase + (u₀ * inp.alphabetSize + a)) s)
        (inp.parentBase + s) u₀) :=
    hM₁.update_in_region 3 (cell1_in (base := inp.parentBase) hs)
      (hpar := fun u hu => upd (update_cell1_eq (hM₁.parent_cell u hu)))
  set H₃ : HTrie :=
    { H₂ with base := { H₂.base with
        depth := Function.update H.base.depth s (H.base.depth u₀ + 1) } }
  have hM₃ : HOGMem inp H₃ B rCard up marked childSum nearAnc nearFail hogId
      (Function.update
        (Function.update
          (Function.update mem (inp.trieBase + (u₀ * inp.alphabetSize + a)) s)
          (inp.parentBase + s) u₀)
        (inp.depthBase + s) (H.base.depth u₀ + 1)) :=
    hM₂.update_in_region 4 (cell1_in (base := inp.depthBase) hs)
      (hdep := fun u hu => upd (update_cell1_eq (hM₂.depth_cell u hu)))
  rw [(HTrie.stepChar_of_zero h0).1]
  dsimp only [PTrie.stepChar]
  simp only [h0, ↓reduceIte]
  exact hM₃.update_in_region 5 (cell1_in (base := inp.patIdxBase) hs)
    (hpi := fun u hu => upd (update_cell1_eq (hM₃.patIdx_cell u hu)))

/-- End-of-pattern update in Phase 2 (`leafCnt`, `rCard`, `marked`). -/
theorem HOGMem.finishPat {inp : HOGInput} {H : HTrie} {B : PBFS}
    {up childSum nearAnc nearFail hogId mem : ℕ → ℕ}
    (hM : HOGMem inp H B H.leafCnt up H.marked childSum nearAnc nearFail hogId mem)
    {u₀ : ℕ} (hu₀ : u₀ < inp.maxS) :
    let base' :=
      if 0 < u₀ then { H.base with isTerm := Function.update H.base.isTerm u₀ 1 } else H.base
    let H' : HTrie :=
      { base := base'
        parent := H.parent
        patIdx := H.patIdx
        leafCnt := Function.update H.leafCnt u₀ (H.leafCnt u₀ + 1)
        marked := Function.update H.marked u₀ 1 }
    HOGMem inp H' B H'.leafCnt up H'.marked childSum nearAnc nearFail hogId
      (Function.update
        (Function.update
          (Function.update mem (inp.leafCntBase + u₀) (H.leafCnt u₀ + 1))
          (inp.rCardBase + u₀) (H.leafCnt u₀ + 1))
        (inp.markedBase + u₀) 1) := by
  have hbt : (if 0 < u₀ then { H.base with isTerm := Function.update H.base.isTerm u₀ 1 }
      else H.base).trie = H.base.trie := by split_ifs <;> rfl
  have hbd : (if 0 < u₀ then { H.base with isTerm := Function.update H.base.isTerm u₀ 1 }
      else H.base).depth = H.base.depth := by split_ifs <;> rfl
  set base' :=
    if 0 < u₀ then { H.base with isTerm := Function.update H.base.isTerm u₀ 1 } else H.base
  set H₁ : HTrie :=
    { base := base'
      parent := H.parent
      patIdx := H.patIdx
      leafCnt := Function.update H.leafCnt u₀ (H.leafCnt u₀ + 1)
      marked := H.marked }
  have hM₁ : HOGMem inp H₁ B H.leafCnt up H.marked childSum nearAnc nearFail hogId
      (Function.update mem (inp.leafCntBase + u₀) (H.leafCnt u₀ + 1)) :=
    hM.update_in_region 8 (cell1_in (base := inp.leafCntBase) hu₀)
      (htrie := fun _ _ _ _ =>
        ⟨fun _ => by dsimp only [H₁]; rw [hbt], fun h => absurd h (by decide)⟩)
      (hdep := fun _ _ => ⟨fun _ => by dsimp only [H₁]; rw [hbd], fun h => absurd h (by decide)⟩)
      (hlc := fun u hu => upd (update_cell1_eq (hM.leafCnt_cell u hu)))
  have hM₂ := hM₁.write_rCard (v := H.leafCnt u₀ + 1) hu₀
  have hM₃ := hM₂.write_marked (v := 1) hu₀
  exact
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
      childSum_cell := hM₃.childSum_cell
      nearAnc_cell := hM₃.nearAnc_cell
      nearFail_cell := hM₃.nearFail_cell
      hogId_cell := hM₃.hogId_cell
      hi_zero := hM₃.hi_zero }

/-! ## Phase 1: Header decode and scratch-table zero-fill (`exec_hogSetupAndClear`) -/

/-- Phase 1 execution proof: decodes `(σ, |P|, ‖P‖)`, initializes `HOGLayoutInv`, and clears
`[trieBase, outBase)` to `0` while keeping `mem[a] = 0` for all `a ≥ inp.spaceBound`. -/
theorem exec_hogSetupAndClear (inp : HOGInput) (w : ℕ) (hw : Fits w inp.wordBound) :
    ∃ y, ExecWithin w hogSetupAndClearCode (.init inp.encode) y
        (8 * inp.maxS * inp.alphabetSize + 60 * inp.maxS + 37) ∧
      HOGLayoutInv inp y ∧
      HOGMem inp { HTrie.init with marked := fun _ => 0 } PBFS.init
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) y.mem := by
  have hfit_le : ∀ v ≤ inp.spaceBound, Fits w v := fun _ hv => inp.fits_of_le_spaceBound hw hv
  have hfit_reg : ∀ i : Fin 19, Fits w (inp.regBase i) := fun i =>
    hfit_le _ (inp.regBase_mono (Fin.le_last i))
  have hsb := inp.spaceBound_eq
  rw [Nat.mul_assoc] at hsb
  have hf_ob : Fits w inp.outBase := hfit_reg 17
  have hf_ms : Fits w inp.maxS := hfit_le inp.maxS (by omega)
  generalize hd₀ : (Data.init inp.encode : Data 36) = d₀
  have hinit_list : Block.HoldsList 1
      (inp.alphabetSize :: inp.patterns.length :: totalLen inp.patterns ::
        encodePatterns inp.patterns) d₀.mem := by
    rw [← hd₀]; exact Block.holdsList_init inp.encode
  have hm1 : d₀.mem 1 = inp.alphabetSize := by simpa using hinit_list.get 0 (by simp)
  have hm2 : d₀.mem 2 = inp.patterns.length := by simpa using hinit_list.get 1 (by simp)
  have hm3 : d₀.mem 3 = totalLen inp.patterns := by simpa using hinit_list.get 2 (by simp)
  have hpats : Block.HoldsList inp.patBase (encodePatterns inp.patterns) d₀.mem := by
    intro ⟨i, hi⟩
    dsimp only at hi
    have hget := hinit_list.get (i + 3) (by simp only [List.length_cons]; omega)
    rw [Block.read, inp.patBase_add]
    simpa [Block.read, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hget
  have hhi0 : ∀ a, inp.spaceBound ≤ a → d₀.mem a = 0 := by
    intro a ha
    rw [← hd₀]
    have hlen_enc := inp.length_encode
    have hne0 : a ≠ 0 := by omega
    cases a with
    | zero => exact absurd rfl hne0
    | succ a' =>
      rw [Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      rfl
  obtain ⟨x₁, he₁, hz1, ho1, hsig1, hnp1, htp1, hms1, hpb1, hmem1⟩ :=
    exec_hogSetupHeaderCode (hfit_le 1 (by omega)) (hfit_le 2 (by omega)) (hfit_le 3 (by omega))
      (hfit_le 4 (by omega)) hf_ms hm1 hm2 hm3
  obtain ⟨x₂, he₂, hL₂, hr1₂, hmem2⟩ :=
    exec_hogSetupBaseCode hz1 ho1 hsig1 hnp1 htp1 hms1 hpb1 hfit_le
      (inp.regBase_mono (by decide : (17 : Fin 19) ≤ 18)) (by omega)
  have hspan := inp.outBase_sub_trieBase
  have htr_le_ob : inp.trieBase ≤ inp.outBase := inp.regBase_mono (by decide : (1 : Fin 19) ≤ 17)
  have he_zf := zeroFill_exec (w := w) (cur := r1) (stop := out) (zero := zero) (one := one)
    (x := x₂) (by decide) (by decide) (by decide) hL₂.h_zero hL₂.h_one
    (by rw [hr1₂, hL₂.h_out]; exact htr_le_ob) (by rw [hL₂.h_out]; exact hf_ob)
  set y : Data 36 :=
    { regs := Function.update x₂.regs r1 inp.outBase
      mem := Cslib.WordRAM.clear x₂.mem inp.trieBase (inp.outBase - inp.trieBase) }
  have hy_eq :
      ({ regs := Function.update x₂.regs r1 (x₂.regs out)
         mem := Cslib.WordRAM.clear x₂.mem (x₂.regs r1) (x₂.regs out - x₂.regs r1) } : Data 36) =
      y := by
    rw [hr1₂, hL₂.h_out]
  rw [hy_eq] at he_zf
  have he_all : ExecWithin w hogSetupAndClearCode d₀ y
      (8 * inp.maxS * inp.alphabetSize + 60 * inp.maxS + 37) := by
    have hcost : (10 + 21) + (4 * (inp.outBase - inp.trieBase) + 6) ≤
        8 * inp.maxS * inp.alphabetSize + 60 * inp.maxS + 37 := by
      rw [hspan, Nat.mul_assoc]; omega
    exact ((he₁.seq he₂).seq (he_zf.within.mono (by rw [hr1₂, hL₂.h_out]; omega))).mono hcost
  have hLy : HOGLayoutInv inp y := hL₂.of_preserves (he_zf.within) (by decide)
  have hmem_x2 : x₂.mem = d₀.mem := hmem2.trans hmem1
  have hclear_in : ∀ (i : Fin 18), (1 : Fin 19) ≤ i.castSucc → i.succ ≤ 17 →
      ∀ a, inp.regBase i.castSucc ≤ a ∧ a < inp.regBase i.succ →
        Cslib.WordRAM.clear x₂.mem inp.trieBase (inp.outBase - inp.trieBase) a = 0 := by
    intro i hi1 hi2 a ha
    have h1 : inp.trieBase ≤ a := le_trans (inp.regBase_mono hi1) ha.1
    have h2 : a < inp.outBase := lt_of_lt_of_le ha.2 (inp.regBase_mono hi2)
    exact Cslib.WordRAM.clear_of_owns ⟨h1, by dsimp only; omega⟩
  refine ⟨y, he_all, hLy, ?_⟩
  exact
    { pats := (hmem_x2 ▸ hpats).frame fun a ha1 ha2 =>
        Cslib.WordRAM.clear_of_not_owns fun hown =>
          not_lt_of_ge hown.1 (pat_in inp ha1 ha2).2
      trie_cell := fun u hu c hc =>
        hclear_in 1 (by decide) (by decide) _ (cell2_in (base := inp.trieBase) hu hc)
      delta_cell := fun u hu c hc =>
        hclear_in 2 (by decide) (by decide) _ (cell2_in (base := inp.deltaBase) hu hc)
      parent_cell := fun u hu =>
        hclear_in 3 (by decide) (by decide) _ (cell1_in (base := inp.parentBase) hu)
      depth_cell := fun u hu =>
        hclear_in 4 (by decide) (by decide) _ (cell1_in (base := inp.depthBase) hu)
      patIdx_cell := fun u hu =>
        hclear_in 5 (by decide) (by decide) _ (cell1_in (base := inp.patIdxBase) hu)
      fail_cell := fun u hu =>
        hclear_in 6 (by decide) (by decide) _ (cell1_in (base := inp.failBase) hu)
      queue_cell := fun i hi =>
        hclear_in 7 (by decide) (by decide) _ (cell1_in (base := inp.queueBase) hi)
      leafCnt_cell := fun u hu =>
        hclear_in 8 (by decide) (by decide) _ (cell1_in (base := inp.leafCntBase) hu)
      rCard_cell := fun u hu =>
        hclear_in 9 (by decide) (by decide) _ (cell1_in (base := inp.rCardBase) hu)
      up_cell := fun u hu =>
        hclear_in 10 (by decide) (by decide) _ (cell1_in (base := inp.upBase) hu)
      marked_cell := fun u hu =>
        hclear_in 12 (by decide) (by decide) _ (cell1_in (base := inp.markedBase) hu)
      childSum_cell := fun u hu =>
        hclear_in 13 (by decide) (by decide) _ (cell1_in (base := inp.childSumBase) hu)
      nearAnc_cell := fun u hu =>
        hclear_in 14 (by decide) (by decide) _ (cell1_in (base := inp.nearAncBase) hu)
      nearFail_cell := fun u hu =>
        hclear_in 15 (by decide) (by decide) _ (cell1_in (base := inp.nearFailBase) hu)
      hogId_cell := fun u hu =>
        hclear_in 16 (by decide) (by decide) _ (cell1_in (base := inp.hogIdBase) hu)
      hi_zero := fun a ha => by
        have hob : inp.outBase ≤ inp.spaceBound := inp.regBase_mono (by decide : (17 : Fin 19) ≤ 18)
        change Cslib.WordRAM.clear x₂.mem inp.trieBase (inp.outBase - inp.trieBase) a = 0
        rw [Cslib.WordRAM.clear_of_not_owns (fun hown => by dsimp only [Block.Owns] at hown; omega),
          hmem_x2]
        exact hhi0 a ha }

end Papers.arxiv_2102_12824

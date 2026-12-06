module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.GeneralPatternProg
public import Papers.arxiv_2112_14980.WordRAM.GeneralPatternStages

import Mathlib.Tactic.Ring

/-!
# General-Dimension (`d ≥ 2`) Persistent Invariants and Stage-Setup Specification

This module defines the persistent Word-RAM memory invariants `PatStateInv` and
`PatStageArraysInv`, proves prefix-adjacency congruence (`flatEqAdj_eq_patFlatEqAdj`), and
certifies `patStageSetupProg` (`patStageSetupProg_spec`), establishing `PatStageArraysInv` and
`GenHeavyPairsValid` for Stage `stage ∈ {1, …, d}` in `O_d(n)` operations.

## Main definitions

* `PatternSetup.extraAR`: compile-time list of `(a.val, r.val)` anchor/pivot pairs for `S.extras`.
* `PatStateInv`: persistent memory invariant (frontier, prefix-sorted `ord`, compressed labels for
  all `(2 + e) * d` functionals, and precomputed heavy-flat tables `patIsHeavy[0..d-1]`).
* `PatStageArraysInv`: per-stage array invariant for `patFlatEnd`, `patGEnd`, and `patNextHeavy`.

## Main results

* `list_getD_eq_getElem'`: `List.getD` to `List.getElem` helper used across stage proofs.
* `patStageSetupProg_spec`: full correctness and `O_d(n)` cost certificate for `patStageSetupProg`.
* `allHeavyPairsFrom_mem_stage_props`: every generated heavy pair satisfies the strict prefix-sum
  gap and higher-level equality conditions of Stage `stage`.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Compile-Time Extra Anchor/Pivot List & Persistent Invariants -/

/-- Compile-time list of `(anchor, pivot)` coordinate index pairs for `S.extras`. -/
@[expose] def PatternSetup.extraAR {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) : List (ℕ × ℕ) :=
  S.extras.map (fun x ↦ (x.2.1.val, x.2.2.val))

theorem PatternSetup.extraAR_eq {d : ℕ} {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) :
    S.extraAR = S.extras.map (fun x ↦ (x.2.1.val, x.2.2.val)) := rfl

theorem PatternSetup.extraAR_length {d : ℕ} {Q : Finset (Fin d → ℚ)} (S : PatternSetup d Q) :
    S.extraAR.length = S.extras.length := by
  rw [extraAR_eq S, List.length_map]

theorem PatternSetup.extraAR_valid {d : ℕ} {Q : Finset (Fin d → ℚ)} (S : PatternSetup d Q) :
    ExtraARValid d S.extraAR := by
  intro ar har
  rcases List.mem_map.mp har with ⟨x, hx, rfl⟩
  refine ⟨S.extras_anchor_lt x hx, x.2.2.isLt, fun heq ↦ S.extras_ne x hx (Fin.ext heq)⟩

/-- Persistent memory invariant maintained across all stages and batches for `d ≥ 2`. -/
structure PatStateInv {d : ℕ} {Q : Finset (Fin d → ℚ)} (S : PatternSetup d Q)
    (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (b : ℕ) (s : Memory.State) : Prop where
  fr_pos : 0 < s.frontier
  fr_eq : s.frontier = b + patAllocSz d S.extras.length P.length
  sorted : IsPrefixSortedOrd S P ord
  ord_mem : ∀ i < P.length, s.mem (patOrd b P.length + i) = ord i
  lbl_lt : ∀ l < patNumFuncs d S.extras.length, ∀ p < P.length,
    s.mem (patLbl b P.length l + p) < P.length
  lbl_eq_iff : ∀ l (hl : l < patNumFuncs d S.extras.length),
    ∀ p (hp : p < P.length), ∀ q (hq : q < P.length),
      s.mem (patLbl b P.length l + p) = s.mem (patLbl b P.length l + q) ↔
        evalLinComb (S.funcs[l]'(by rw [S.funcs_length]; exact hl)) (P[p]'hp) =
          evalLinComb (S.funcs[l]'(by rw [S.funcs_length]; exact hl)) (P[q]'hq)
  isHeavy_mem : ∀ k0 < d, ∀ p < P.length,
    s.mem (patIsHeavy b d S.extras.length P.length k0 + p) =
      if isHeavyPt S P ord (k0 + 1) p = true then 1 else 0

/-- Per-stage array invariant for `patFlatEnd`, `patGEnd`, and `patNextHeavy`. -/
@[expose] def PatStageArraysInv {d : ℕ} {Q : Finset (Fin d → ℚ)} (S : PatternSetup d Q)
    (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) (b stage : ℕ) (s : Memory.State) : Prop :=
  let e := S.extras.length
  let n := P.length
  (∀ i < n, s.mem (patFlatEnd b d e n + i) = flatEndOf S P ord stage i) ∧
  (∀ i < n, s.mem (patGEnd b d e n + i) = gEndOf S P ord stage i) ∧
  (∀ t ≤ n, s.mem (patNextHeavy b d e n + t) =
    nextHeavyFn (isHeavyRepOf S P ord stage) n (n - t) t)

theorem PatStateInv.lblsBounded {d : ℕ} {Q : Finset (Fin d → ℚ)} {S : PatternSetup d Q}
    {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b : ℕ} {s : Memory.State}
    (hinv : PatStateInv S P ord b s) :
    PatLblsBounded b d S.extras.length P.length s :=
  ⟨hinv.fr_pos, le_of_eq hinv.fr_eq.symm, hinv.lbl_lt⟩

theorem PatStateInv.of_agree_lt_flatEnd {d : ℕ} {Q : Finset (Fin d → ℚ)} {S : PatternSetup d Q}
    {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b : ℕ} {s s' : Memory.State}
    (hinv : PatStateInv S P ord b s) (hfr : s'.frontier = s.frontier)
    (hmem : ∀ a < patFlatEnd b d S.extras.length P.length, s'.mem a = s.mem a) :
    PatStateInv S P ord b s' := by
  let e := S.extras.length
  let n := P.length
  have hord_lt : ∀ i < n, patOrd b n + i < patFlatEnd b d e n := fun i hi ↦ by
    simp only [patOrd_addr]; omega
  have hlbl_lt : ∀ l < patNumFuncs d e, ∀ p < n, patLbl b n l + p < patFlatEnd b d e n :=
    fun l hl p hp ↦ by
      have h1 := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl
      have h2 : patIsHeavyBase b d e n ≤ patFlatEnd b d e n := by
        simp only [patIsHeavyBase_addr, patFlatEnd_addr]; omega
      omega
  have hih_lt : ∀ k0 < d, ∀ p < n, patIsHeavy b d e n k0 + p < patFlatEnd b d e n :=
    fun k0 hk0 p hp ↦ by
      have h1 := patIsHeavy_end_le_flatEnd (b := b) (d := d) (e := e) (n := n) hk0; omega
  exact {
    fr_pos := by rw [hfr]; exact hinv.fr_pos
    fr_eq := hfr.trans hinv.fr_eq
    sorted := hinv.sorted
    ord_mem := fun i hi ↦ by rw [hmem _ (hord_lt i hi)]; exact hinv.ord_mem i hi
    lbl_lt := fun l hl p hp ↦ by rw [hmem _ (hlbl_lt l hl p hp)]; exact hinv.lbl_lt l hl p hp
    lbl_eq_iff := fun l hl p hp q hq ↦ by
      rw [hmem _ (hlbl_lt l hl p hp), hmem _ (hlbl_lt l hl q hq)]
      exact hinv.lbl_eq_iff l hl p hp q hq
    isHeavy_mem := fun k0 hk0 p hp ↦ by
      rw [hmem _ (hih_lt k0 hk0 p hp)]; exact hinv.isHeavy_mem k0 hk0 p hp
  }

theorem PatStateInv.of_patPreserveExcept {d : ℕ} {Q : Finset (Fin d → ℚ)} {S : PatternSetup d Q}
    {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b m : ℕ} {s s' : Memory.State}
    (hinv : PatStateInv S P ord b s)
    (hp : PatPreserveExcept b d S.extras.length P.length m s s') :
    PatStateInv S P ord b s' := by
  exact {
    fr_pos := by rw [hp.1]; exact hinv.fr_pos
    fr_eq := hp.1.trans hinv.fr_eq
    sorted := hinv.sorted
    ord_mem := fun i hi ↦ by
      rw [hp.2.1 _ (by simp only [patOrd_addr]; omega)]; exact hinv.ord_mem i hi
    lbl_lt := fun l hl p hpn ↦ by rw [hp.2.2.1 l hl p hpn]; exact hinv.lbl_lt l hl p hpn
    lbl_eq_iff := fun l hl p hpn q hqn ↦ by
      rw [hp.2.2.1 l hl p hpn, hp.2.2.1 l hl q hqn]; exact hinv.lbl_eq_iff l hl p hpn q hqn
    isHeavy_mem := fun k0 hk0 p hpn ↦ by
      have h1 := patIsHeavy_end_le_flatEnd (b := b) (d := d) (e := S.extras.length)
        (n := P.length) hk0
      have h2 : patFlatEnd b d S.extras.length P.length ≤ patArr b d S.extras.length P.length := by
        simp only [patFlatEnd_addr, patArr_addr]; omega
      rw [hp.2.2.2.1 _ (by simp only [patIsHeavy_addr, patIsHeavyBase_addr]; omega) (by omega)]
      exact hinv.isHeavy_mem k0 hk0 p hpn
  }

theorem PatStateInv.of_patPreserveExceptRange {d : ℕ} {Q : Finset (Fin d → ℚ)}
    {S : PatternSetup d Q} {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b lo hi : ℕ} {s s' : Memory.State}
    (hinv : PatStateInv S P ord b s)
    (hp : PatPreserveExceptRange b d S.extras.length P.length lo hi s s') :
    PatStateInv S P ord b s' := by
  exact {
    fr_pos := by rw [hp.1]; exact hinv.fr_pos
    fr_eq := hp.1.trans hinv.fr_eq
    sorted := hinv.sorted
    ord_mem := fun i hi' ↦ by
      rw [hp.2.1 _ (by simp only [patOrd_addr]; omega)]; exact hinv.ord_mem i hi'
    lbl_lt := fun l hl p hpn ↦ by rw [hp.2.2.1 l hl p hpn]; exact hinv.lbl_lt l hl p hpn
    lbl_eq_iff := fun l hl p hpn q hqn ↦ by
      rw [hp.2.2.1 l hl p hpn, hp.2.2.1 l hl q hqn]; exact hinv.lbl_eq_iff l hl p hpn q hqn
    isHeavy_mem := fun k0 hk0 p hpn ↦ by
      have h1 := patIsHeavy_end_le_flatEnd (b := b) (d := d) (e := S.extras.length)
        (n := P.length) hk0
      have h2 : patFlatEnd b d S.extras.length P.length ≤ patArr b d S.extras.length P.length := by
        simp only [patFlatEnd_addr, patArr_addr]; omega
      rw [hp.2.2.2.1 _ (by simp only [patIsHeavy_addr, patIsHeavyBase_addr]; omega) (by omega)]
      exact hinv.isHeavy_mem k0 hk0 p hpn
  }

theorem patStageArrays_of_agree {d : ℕ} {Q : Finset (Fin d → ℚ)} {S : PatternSetup d Q}
    {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b stage : ℕ} {s s' : Memory.State}
    (harr : PatStageArraysInv S P ord b stage s)
    (hmem : ∀ a, patFlatEnd b d S.extras.length P.length ≤ a →
      a < patQU b d S.extras.length P.length → s'.mem a = s.mem a) :
    PatStageArraysInv S P ord b stage s' :=
  ⟨fun i hi ↦ by
     rw [hmem _ (by omega) (by simp only [patFlatEnd_addr, patQU_addr]; omega)]
     exact harr.1 i hi,
   fun i hi ↦ by
     rw [hmem _ (by simp only [patFlatEnd_addr, patGEnd_addr]; omega)
       (by simp only [patGEnd_addr, patQU_addr]; omega)]
     exact harr.2.1 i hi,
   fun t ht ↦ by
     rw [hmem _ (by simp only [patFlatEnd_addr, patNextHeavy_addr]; omega)
       (by simp only [patNextHeavy_addr, patQU_addr]; omega)]
     exact harr.2.2 t ht⟩

/-! ### Prefix-Adjacency Congruence (`flatEqAdj` = `patFlatEqAdj`) -/

theorem list_getD_eq_getElem' {α : Type*} (l : List α) (x : α) {i : ℕ} (hi : i < l.length) :
    l.getD i x = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem flatEqAdj_eq_patFlatEqAdj {d : ℕ} {Q : Finset (Fin d → ℚ)} {S : PatternSetup d Q}
    {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b p : ℕ} {s : Memory.State}
    (hp : p ≤ d) (hinv : PatStateInv S P ord b s)
    (hkp : ∀ c < d, s.mem (patKeyPtrs b d S.extras.length P.length + c) =
      patLbl b P.length (2 * d - 1 - c))
    {u : ℕ} (hu : u + 1 < P.length) :
    flatEqAdj s (patOrd b P.length) (patKeyPtrs b d S.extras.length P.length) p u =
      patFlatEqAdj S P ord p u := by
  apply Bool.eq_iff_iff.mpr
  rw [flatEqAdj_eq_all, patFlatEqAdj_eq]
  rw [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall c hc
    have hmem := hall c (List.mem_range.mpr hc)
    rw [decide_eq_true_eq, hkp c (by omega), hinv.ord_mem u (by omega),
      hinv.ord_mem (u + 1) hu] at hmem
    have hl_lt : 2 * d - 1 - c < patNumFuncs d S.extras.length := by
      have := two_mul_le_patNumFuncs d S.extras.length; omega
    have hu1 : ord u < P.length := hinv.sorted.1 u (by omega)
    have hu2 : ord (u + 1) < P.length := hinv.sorted.1 (u + 1) hu
    have hev := (hinv.lbl_eq_iff _ hl_lt _ hu1 _ hu2).mp hmem
    have hidx : 2 * d - 1 - c = d + (d - 1 - c) := by omega
    have hget := S.funcs_getElem_prefix ⟨d - 1 - c, by omega⟩
    have hfun : S.funcs[2 * d - 1 - c]'(by rw [S.funcs_length]; exact hl_lt) =
        S.prefixFunc ⟨d - 1 - c, by omega⟩ := by
      simpa only [hidx] using hget
    rw [hfun, S.evalLinComb_prefixFunc, S.evalLinComb_prefixFunc] at hev
    rw [list_getD_eq_getElem' P 0 hu1, list_getD_eq_getElem' P 0 hu2]
    simpa only [show d - 1 - c + 1 = d - c by omega] using hev
  · intro hall c hc
    rw [List.mem_range] at hc
    rw [decide_eq_true_eq, hkp c (by omega), hinv.ord_mem u (by omega), hinv.ord_mem (u + 1) hu]
    have hl_lt : 2 * d - 1 - c < patNumFuncs d S.extras.length := by
      have := two_mul_le_patNumFuncs d S.extras.length; omega
    have hu1 : ord u < P.length := hinv.sorted.1 u (by omega)
    have hu2 : ord (u + 1) < P.length := hinv.sorted.1 (u + 1) hu
    apply (hinv.lbl_eq_iff _ hl_lt _ hu1 _ hu2).mpr
    have hidx : 2 * d - 1 - c = d + (d - 1 - c) := by omega
    have hget := S.funcs_getElem_prefix ⟨d - 1 - c, by omega⟩
    have hfun : S.funcs[2 * d - 1 - c]'(by rw [S.funcs_length]; exact hl_lt) =
        S.prefixFunc ⟨d - 1 - c, by omega⟩ := by
      simpa only [hidx] using hget
    rw [hfun, S.evalLinComb_prefixFunc, S.evalLinComb_prefixFunc]
    have h1 := hall c hc
    rw [list_getD_eq_getElem' P 0 hu1, list_getD_eq_getElem' P 0 hu2] at h1
    simpa only [show d - 1 - c + 1 = d - c by omega] using h1

theorem flatEndFn_congr {f g : ℕ → Bool} {n : ℕ} (hfg : ∀ u, u + 1 < n → f u = g u) :
    ∀ fuel i, i < n → flatEndFn f n fuel i = flatEndFn g n fuel i := by
  intro fuel; induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro i hi; rw [flatEndFn_succ, flatEndFn_succ]
    by_cases hi1 : i + 1 < n
    · rw [hfg i hi1]
      split_ifs
      · exact ih (i + 1) hi1
      · rfl
    · simp only [hi1, false_and, ↓reduceIte]

theorem flatStartFn_congr {f g : ℕ → Bool} {n : ℕ} (hfg : ∀ u, u + 1 < n → f u = g u) :
    ∀ i, i < n → flatStartFn f i = flatStartFn g i := by
  intro i; induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi; rw [flatStartFn_succ, flatStartFn_succ, hfg i hi, ih (by omega)]

private theorem flatEndFn_zero_keys {d : ℕ} {Q : Finset (Fin d → ℚ)} (S : PatternSetup d Q)
    (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) :
    ∀ fuel i, i < P.length → P.length - i ≤ fuel + 1 →
      flatEndFn (patFlatEqAdj S P ord 0) P.length fuel i = P.length := by
  intro fuel; induction fuel with
  | zero => intro i hi hf; rw [flatEndFn_zero]; omega
  | succ fuel ih =>
    intro i hi hf; rw [flatEndFn_succ]
    have htrue : patFlatEqAdj S P ord 0 i = true := by simp [patFlatEqAdj_eq]
    by_cases hi1 : i + 1 < P.length
    · simp only [hi1, htrue, and_self, ↓reduceIte]; exact ih (i + 1) hi1 (by omega)
    · simp only [hi1, false_and, ↓reduceIte]; omega

private theorem flatStartFn_zero_keys {d : ℕ} {Q : Finset (Fin d → ℚ)} (S : PatternSetup d Q)
    (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) :
    ∀ i, flatStartFn (patFlatEqAdj S P ord 0) i = 0 := by
  intro i; induction i with
  | zero => rfl
  | succ i ih =>
    rw [flatStartFn_succ]
    have htrue : patFlatEqAdj S P ord 0 i = true := by simp [patFlatEqAdj_eq]
    simp only [htrue, ↓reduceIte]; exact ih

private theorem gEndOf_stage_d {d : ℕ} (hd : 1 ≤ d) {Q : Finset (Fin d → ℚ)} (S : PatternSetup d Q)
    (P : List (Fin d → ℤ)) (ord : ℕ → ℕ) {i : ℕ} (hi : i < P.length) :
    gEndOf S P ord d i = P.length := by
  rw [gEndOf_eq]
  simp only [Nat.sub_self, flatEndFn_zero_keys S P ord (P.length - i) i hi (Nat.le_succ _),
    flatStartFn_zero_keys S P ord i, Nat.sub_zero]
  have hlt := lt_flatThresh_top (d := d) (n := P.length) hd
  simp only [show ¬ flatThresh d P.length (d + 1) ≤ P.length by omega, ↓reduceIte]

/-! ### Stage-Setup Specification (`patStageSetupProg_spec`) -/

theorem mk_genHeavyPairsValid {d : ℕ} {Q : Finset (Fin d → ℚ)} {S : PatternSetup d Q}
    {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b stage idxI idxJ : ℕ} {s : Memory.State}
    (hst1 : 1 ≤ stage) (hstd : stage ≤ d)
    (hi : idxI ≤ P.length) (hj : idxJ ≤ P.length)
    (hrep : idxJ < P.length → isHeavyRepOf S P ord stage idxJ = 1)
    (hinv : PatStateInv S P ord b s)
    (harr : PatStageArraysInv S P ord b stage s) :
    GenHeavyPairsValid
      ⟨patOrd b P.length, patFlatEnd b d S.extras.length P.length,
       patGEnd b d S.extras.length P.length, patNextHeavy b d S.extras.length P.length,
       patQU b d S.extras.length P.length, patQW b d S.extras.length P.length,
       P.length, P.length, idxI, idxJ⟩
      (isHeavyRepOf S P ord stage) s := by
  have hfr : s.frontier = b + patAllocSz d S.extras.length P.length := hinv.fr_eq
  refine ⟨hinv.fr_pos, hi, hj, hrep,
    by dsimp only; simp only [patOrd_addr, patAllocSz_size] at hfr ⊢; omega,
    by dsimp only; simp only [patFlatEnd_addr, patAllocSz_size] at hfr ⊢; omega,
    by dsimp only; simp only [patGEnd_addr, patAllocSz_size] at hfr ⊢; omega,
    by dsimp only; simp only [patNextHeavy_addr, patAllocSz_size] at hfr ⊢; omega,
    by dsimp only; simp only [patQU_addr, patAllocSz_size] at hfr ⊢; omega,
    by dsimp only; simp only [patQW_addr, patAllocSz_size] at hfr ⊢; omega,
    Or.inl (by dsimp only; simp only [patOrd_addr]; omega),
    Or.inl (by dsimp only; simp only [patOrd_addr]; omega),
    Or.inl (by dsimp only; simp only [patFlatEnd_addr, patQU_addr]; omega),
    Or.inl (by dsimp only; simp only [patFlatEnd_addr, patQW_addr]; omega),
    Or.inl (by dsimp only; simp only [patGEnd_addr, patQU_addr]; omega),
    Or.inl (by dsimp only; simp only [patGEnd_addr, patQW_addr]; omega),
    Or.inl (by dsimp only; simp only [patNextHeavy_addr, patQU_addr]; omega),
    Or.inl (by dsimp only; simp only [patNextHeavy_addr, patQW_addr]; omega),
    Or.inl (by dsimp only; simp only [patQU_addr, patQW_addr]; omega),
    fun i hi' ↦ ?_, harr.2.2⟩
  dsimp only at hi' ⊢
  rw [harr.1 i hi', harr.2.1 i hi']
  refine ⟨(flatEndFn_spec (patFlatEqAdj S P ord (d - stage + 1)) P.length (P.length - i) i hi'
      (Nat.le_succ _)).2.1, ?_⟩
  rw [gEndOf_eq]; dsimp only
  have hge := (flatEndFn_spec (patFlatEqAdj S P ord (d - stage)) P.length (P.length - i) i hi'
    (Nat.le_succ _)).2.1
  split_ifs <;> omega

/-- Full semantic specification of `patStageSetupProg` (`needSetup = 1`). -/
theorem patStageSetupProg_spec {w d : ℕ} (hd2 : 2 ≤ d) {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b : ℕ}
    (c : PatCursor) {s : Memory.State}
    (hn : d + 1 ≤ P.length) (hst1 : 1 ≤ c.stage) (hstd : c.stage ≤ d)
    (hb_c : c.base = b) (hn_c : c.n = P.length)
    (hth_c : c.thresh = flatThresh d P.length c.stage)
    (hinv : PatStateInv S P ord b s) (hwf : Memory.WellFormed w s)
    (hfit : Fits w (b + patAllocSz d S.extras.length P.length + 40)) :
    let e := S.extras.length
    let n := P.length
    let c' := (Memory.spec 0).clientResult s (patStageSetupProg d e c)
    let s' := (Memory.spec 0).clientState s (patStageSetupProg d e c)
    let j0 := nextHeavyFn (isHeavyRepOf S P ord c.stage) n
      (n - flatEndOf S P ord c.stage 0) (flatEndOf S P ord c.stage 0)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (patStageSetupProg d e c)) ∧
    c' = ⟨0, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, 0, j0⟩ ∧
    PatStateInv S P ord b s' ∧
    PatStageArraysInv S P ord b c.stage s' ∧
    Memory.WellFormed w s' ∧
    GenHeavyPairsValid
      ⟨patOrd b n, patFlatEnd b d e n, patGEnd b d e n, patNextHeavy b d e n,
       patQU b d e n, patQW b d e n, n, n, 0, j0⟩ (isHeavyRepOf S P ord c.stage) s' ∧
    outputList s'.mem (patOut b d e n) = [] ∧
    memoryCost (patStageSetupProg d e c) s ≤ (12 * d + 22) * n + 6 * d + 12 := by
  intro e n c' s' j0
  have hfr : s.frontier = b + patAllocSz d e n := hinv.fr_eq
  have hfit_a : Fits w (b + patAllocSz d e n) := hfit.of_le (by dsimp only [e, n]; omega)
  have hn_fit : Fits w n := hfit_a.of_le (by simp only [patAllocSz_size]; omega)
  have h1_fit : Fits w 1 := hfit_a.of_le (by simp only [patAllocSz_size]; omega)
  -- Phase 1: `writePrefixKeyPtrsProg`
  obtain ⟨hv1, hm1, hkp1, hc1⟩ := writePrefixKeyPtrsProg_spec (w := w) (d := d) (e := e)
    (by omega) b n hinv.fr_pos (le_of_eq hfr.symm) hfit_a
  obtain ⟨s1, hs1_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s (writePrefixKeyPtrsProg d e (b, n)) := ⟨_, rfl⟩
  rw [← hs1_def] at hm1 hkp1
  have hs1_wf : Memory.WellFormed w s1 := by rw [hs1_def]; exact wellFormed_clientState _ hwf hv1
  have hs1_inv : PatStateInv S P ord b s1 := hinv.of_agree_lt_flatEnd hm1.1 (fun a ha ↦
    hm1.2 a (Or.inl (by simp only [e, n, patFlatEnd_addr, patKeyPtrs_addr] at ha ⊢; omega)))
  -- Phase 2: `markFlatRunsProg` for Stage `c.stage` (`patFlatEnd` and `patHeavyRep`)
  have hmv1 := (mk_markFlatValid_stage (b := b) (d := d) (e := e) (n := n)
    (p := d - c.stage + 1) (thresh := c.thresh) (s := s1) (by omega) (le_of_eq hs1_inv.fr_eq.symm)
    hkp1 (fun i hi ↦ by rw [hs1_inv.ord_mem i hi]; exact hs1_inv.sorted.1 i hi)
    (fun i hi j hj heq ↦ by
      rw [hs1_inv.ord_mem i hi, hs1_inv.ord_mem j hj] at heq
      exact hs1_inv.sorted.2.1 i hi j hj heq)).1
  obtain ⟨hv2, hm2, hm2_res, hc2⟩ := markFlatRunsProg_spec (w := w) (s := s1)
    ⟨patOrd b n, patKeyPtrs b d e n, patDummyHeavy b d e n, patHeavyRep b d e n,
     patFlatEnd b d e n, d - c.stage + 1, n, c.thresh⟩ hmv1 hn_fit h1_fit
  obtain ⟨s2, hs2_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s1 (markFlatRunsProg
        ⟨patOrd b n, patKeyPtrs b d e n, patDummyHeavy b d e n, patHeavyRep b d e n,
         patFlatEnd b d e n, d - c.stage + 1, n, c.thresh⟩) := ⟨_, rfl⟩
  rw [← hs2_def] at hm2 hm2_res
  have hs2_wf : Memory.WellFormed w s2 := by rw [hs2_def]; exact wellFormed_clientState _ hs1_wf hv2
  have hs2_inv : PatStateInv S P ord b s2 := hs1_inv.of_agree_lt_flatEnd hm2.1 (fun a ha ↦
    hm2.2 a
      (Or.inl (by simp only [e, n, patFlatEnd_addr, patDummyHeavy_addr] at ha ⊢; omega))
      (Or.inl (by simp only [e, n, patFlatEnd_addr, patHeavyRep_addr] at ha ⊢; omega))
      (Or.inl (by dsimp only [e, n] at ha ⊢; exact ha)))
  have hs2_kp : ∀ k < d, s2.mem (patKeyPtrs b d e n + k) = patLbl b n (2 * d - 1 - k) :=
    fun k hk ↦ by
      rw [hm2.2 _ (Or.inr (by simp only [patKeyPtrs_addr, patDummyHeavy_addr]; omega))
        (Or.inr (by simp only [patKeyPtrs_addr, patHeavyRep_addr]; omega))
        (Or.inr (by simp only [patKeyPtrs_addr, patFlatEnd_addr]; omega))]
      exact hkp1 k hk
  have hadj1 : ∀ u, u + 1 < n →
      flatEqAdj s1 (patOrd b n) (patKeyPtrs b d e n) (d - c.stage + 1) u =
        patFlatEqAdj S P ord (d - c.stage + 1) u :=
    fun u hu ↦ flatEqAdj_eq_patFlatEqAdj (by omega) hs1_inv hkp1 hu
  have hs2_fe : ∀ i < n, s2.mem (patFlatEnd b d e n + i) = flatEndOf S P ord c.stage i := by
    intro i hi
    have h1 := (hm2_res i hi).1
    dsimp only at h1
    rw [h1, flatEndFn_congr hadj1 (n - i) i hi]; rfl
  have hs2_rep : ∀ i < n, s2.mem (patHeavyRep b d e n + i) = isHeavyRepOf S P ord c.stage i := by
    intro i hi
    have h2 := (hm2_res i hi).2.2
    dsimp only at h2
    rw [h2, hth_c, flatEndFn_congr hadj1 (n - i) i hi, flatStartFn_congr hadj1 i hi,
      isHeavyRepOf_eq, isHeavyFlat_eq, flatEndOf_eq, flatStartOf_eq]
    simp only [decide_eq_true_eq, n]
    exact if_congr ⟨fun ⟨a, b⟩ ↦ ⟨b.symm, a⟩, fun ⟨a, b⟩ ↦ ⟨b, a.symm⟩⟩ rfl rfl
  -- Phase 4+5 tail specification (reused in both `c.stage < d` and `c.stage = d` branches)
  let tailProg : Memory.Prog PatCursor := do
    buildNextHeavyProg ⟨patHeavyRep b d e n, patNextHeavy b d e n, n⟩
    let fe0 ← Memory.read (patFlatEnd b d e n)
    let j0 ← Memory.read (patNextHeavy b d e n + fe0)
    Memory.write (patOut b d e n) 0
    pure ⟨0, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, 0, j0⟩
  have htail_spec : ∀ (s3 : Memory.State),
      PatStateInv S P ord b s3 → Memory.WellFormed w s3 →
      (∀ i < n, s3.mem (patFlatEnd b d e n + i) = flatEndOf S P ord c.stage i) →
      (∀ i < n, s3.mem (patHeavyRep b d e n + i) = isHeavyRepOf S P ord c.stage i) →
      (∀ i < n, s3.mem (patGEnd b d e n + i) = gEndOf S P ord c.stage i) →
      let s5 := (Memory.spec 0).clientState s3 tailProg
      let c5 := (Memory.spec 0).clientResult s3 tailProg
      (Memory.spec w).ValidHistory s3 ((Memory.spec w).clientHistory s3 tailProg) ∧
      c5 = ⟨0, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, 0, j0⟩ ∧
      PatStateInv S P ord b s5 ∧
      PatStageArraysInv S P ord b c.stage s5 ∧
      Memory.WellFormed w s5 ∧
      GenHeavyPairsValid
        ⟨patOrd b n, patFlatEnd b d e n, patGEnd b d e n, patNextHeavy b d e n,
         patQU b d e n, patQW b d e n, n, n, 0, j0⟩ (isHeavyRepOf S P ord c.stage) s5 ∧
      outputList s5.mem (patOut b d e n) = [] ∧
      memoryCost tailProg s3 ≤ 2 * n + 4 := by
    intro s3 hs3_inv hs3_wf hs3_fe hs3_rep hs3_ge
    obtain ⟨hv4, hm4, hnh4, hc4⟩ := buildNextHeavyProg_spec (w := w) (s := s3)
      ⟨patHeavyRep b d e n, patNextHeavy b d e n, n⟩
      (by rw [hs3_inv.fr_eq]; simp only [e, n, patHeavyRep_addr, patAllocSz_size]; omega)
      (by rw [hs3_inv.fr_eq]; simp only [e, n, patNextHeavy_addr, patAllocSz_size]; omega)
      (Or.inl (by simp only [patHeavyRep_addr, patNextHeavy_addr]; omega)) hn_fit
    dsimp only at hm4 hnh4 hc4
    obtain ⟨s4, hs4_def⟩ : ∃ st : Memory.State,
        st = (Memory.spec 0).clientState s3
          (buildNextHeavyProg ⟨patHeavyRep b d e n, patNextHeavy b d e n, n⟩) := ⟨_, rfl⟩
    rw [← hs4_def] at hm4 hnh4
    have hs4_wf : Memory.WellFormed w s4 := by
      rw [hs4_def]; exact wellFormed_clientState _ hs3_wf hv4
    have hs4_inv : PatStateInv S P ord b s4 := hs3_inv.of_agree_lt_flatEnd hm4.1 (fun a ha ↦
      hm4.2 a (Or.inl (by simp only [e, n, patFlatEnd_addr, patNextHeavy_addr] at ha ⊢; omega)))
    have hnh_congr : ∀ fuel t, t ≤ n → n - t ≤ fuel →
        nextHeavyFn (fun u ↦ s3.mem (patHeavyRep b d e n + u)) n fuel t =
          nextHeavyFn (isHeavyRepOf S P ord c.stage) n fuel t := by
      intro fuel; induction fuel with
      | zero => intro t _ _; rfl
      | succ fuel ih =>
        intro t ht hf; rw [nextHeavyFn_succ, nextHeavyFn_succ]
        by_cases htn : t < n
        · rw [hs3_rep t htn]
          by_cases h1 : isHeavyRepOf S P ord c.stage t = 1
          · simp only [htn, h1, ↓reduceIte]
          · simp only [htn, h1, ↓reduceIte]; exact ih (t + 1) (by omega) (by omega)
        · simp only [htn, ↓reduceIte]
    have hs4_arr : PatStageArraysInv S P ord b c.stage s4 :=
      ⟨fun i hi ↦ by
         rw [hm4.2 _ (Or.inl (by simp only [e, n, patFlatEnd_addr, patNextHeavy_addr]; omega))]
         exact hs3_fe i hi,
       fun i hi ↦ by
         rw [hm4.2 _ (Or.inl (by simp only [e, n, patGEnd_addr, patNextHeavy_addr]; omega))]
         exact hs3_ge i hi,
       fun t ht ↦ by rw [hnh4 t ht, hnh_congr (n - t) t ht le_rfl]⟩
    have hfe0_eq : s4.mem (patFlatEnd b d e n) = flatEndOf S P ord c.stage 0 := by
      simpa only [Nat.add_zero] using hs4_arr.1 0 (by omega)
    have hfe0_le : flatEndOf S P ord c.stage 0 ≤ n :=
      (flatEndFn_spec (patFlatEqAdj S P ord (d - c.stage + 1)) n (n - 0) 0 (by omega)
        (Nat.le_succ _)).2.1
    have hj0_eq : s4.mem (patNextHeavy b d e n + flatEndOf S P ord c.stage 0) = j0 :=
      hs4_arr.2.2 _ hfe0_le
    obtain ⟨s5, hs5_def⟩ : ∃ st : Memory.State,
        st = ⟨Function.update s4.mem (patOut b d e n) 0, s4.frontier⟩ := ⟨_, rfl⟩
    have hst_t : (Memory.spec 0).clientState s3 tailProg = s5 := by
      unfold tailProg
      rw [StateTransitionSpec.clientState_bind, ← hs4_def, clientState_bind_read, hfe0_eq,
        clientState_bind_read, hj0_eq, clientState_bind_write,
        StateTransitionSpec.clientState_pure, ← hs5_def]
    have hres_t : (Memory.spec 0).clientResult s3 tailProg =
        ⟨0, patOut b d e n, b, n, c.root, c.stage, c.thresh, 0, 0, j0⟩ := by
      unfold tailProg
      rw [StateTransitionSpec.clientResult_bind, ← hs4_def, clientResult_bind_read, hfe0_eq,
        clientResult_bind_read, hj0_eq, clientResult_bind_write,
        StateTransitionSpec.clientResult_pure]
    have hs5_inv : PatStateInv S P ord b s5 := hs4_inv.of_agree_lt_flatEnd (by rw [hs5_def])
      (fun a ha ↦ by
        rw [hs5_def]
        exact Function.update_of_ne
          (by simp only [e, n, patFlatEnd_addr, patOut_addr] at ha ⊢; omega) _ _)
    have hs5_arr : PatStageArraysInv S P ord b c.stage s5 := patStageArrays_of_agree hs4_arr
      (fun a _ ha2 ↦ by
        rw [hs5_def]
        exact Function.update_of_ne
          (by simp only [e, n, patQU_addr, patOut_addr] at ha2 ⊢; omega) _ _)
    have hs5_wf : Memory.WellFormed w s5 := by
      rw [hs5_def]; refine ⟨hs4_wf.1, fun a ↦ ?_⟩
      by_cases ha : a = patOut b d e n
      · subst ha; simp only [Function.update_self]; exact fits_zero w
      · simp only [Function.update_of_ne ha]; exact hs4_wf.2 a
    have hj0_sp := nextHeavyFn_spec (isHeavyRepOf S P ord c.stage) n
      (n - flatEndOf S P ord c.stage 0) (flatEndOf S P ord c.stage 0) hfe0_le le_rfl
    refine ⟨?_, hres_t, by rw [hst_t]; exact hs5_inv, by rw [hst_t]; exact hs5_arr,
      by rw [hst_t]; exact hs5_wf,
      by rw [hst_t]; exact mk_genHeavyPairsValid hst1 hstd (Nat.zero_le _) hj0_sp.2.1 hj0_sp.2.2.1
          hs5_inv hs5_arr,
      by rw [hst_t, hs5_def]; simp [outputList], ?_⟩
    · unfold tailProg
      refine validHistory_bind_step hv4 ?_; rw [clientState_width, ← hs4_def]
      refine validHistory_read_bind
        (by rw [hs4_inv.fr_eq]; simp only [e, n, patFlatEnd_addr, patAllocSz_size]; omega) ?_
      rw [hfe0_eq]
      refine validHistory_read_bind
        (by rw [hs4_inv.fr_eq]; simp only [e, n, patNextHeavy_addr, patAllocSz_size]; omega) ?_
      rw [hj0_eq]
      exact validHistory_write_bind
        (by rw [hs4_inv.fr_eq]; simp only [e, n, patOut_addr, patAllocSz_size]; omega)
        (fits_zero w) (validHistory_pure w _ _)
    · unfold tailProg
      rw [memoryCost_bind', ← hs4_def, memoryCost_bind', memoryCost_read, clientState_read,
        clientResult_read, hfe0_eq, memoryCost_bind', memoryCost_read, clientState_read,
        clientResult_read, hj0_eq, memoryCost_bind', memoryCost_write, memoryCost_pure]
      omega
  -- Combine Phases 1–5 by branching directly on `c.stage < d` vs `c.stage = d`
  dsimp only at hc2
  have hmul_2 : n * (3 * (d - c.stage + 1) + 6) ≤ n * (3 * d + 6) :=
    Nat.mul_le_mul_left n (by omega)
  have hring_2 : n * (3 * d + 6) = (3 * d + 6) * n := by ring
  have hring_tot : (3 * d + 6) * n + (3 * d + 9) * n + 2 * n = (6 * d + 17) * n := by ring
  have hdn_tot : (6 * d + 17) * n ≤ (12 * d + 22) * n := Nat.mul_le_mul_right n (by omega)
  by_cases hlt : c.stage < d
  · have hmv2 := (mk_markFlatValid_stage (b := b) (d := d) (e := e) (n := n)
      (p := d - c.stage) (thresh := 1) (s := s2) (by omega) (le_of_eq hs2_inv.fr_eq.symm)
      hs2_kp (fun i hi ↦ by rw [hs2_inv.ord_mem i hi]; exact hs2_inv.sorted.1 i hi)
      (fun i hi j hj heq ↦ by
        rw [hs2_inv.ord_mem i hi, hs2_inv.ord_mem j hj] at heq
        exact hs2_inv.sorted.2.1 i hi j hj heq)).2
    obtain ⟨hv3a, hm3a, hm3a_res, hc3a⟩ := markFlatRunsProg_spec (w := w) (s := s2)
      ⟨patOrd b n, patKeyPtrs b d e n, patDummyHeavy b d e n, patDummyRep b d e n,
       patGEnd b d e n, d - c.stage, n, 1⟩ hmv2 hn_fit h1_fit
    dsimp only at hm3a hm3a_res hc3a
    obtain ⟨s3a, hs3a_def⟩ : ∃ st : Memory.State,
        st = (Memory.spec 0).clientState s2 (markFlatRunsProg
          ⟨patOrd b n, patKeyPtrs b d e n, patDummyHeavy b d e n, patDummyRep b d e n,
           patGEnd b d e n, d - c.stage, n, 1⟩) := ⟨_, rfl⟩
    rw [← hs3a_def] at hm3a hm3a_res
    have hs3a_wf : Memory.WellFormed w s3a := by
      rw [hs3a_def]; exact wellFormed_clientState _ hs2_wf hv3a
    have hs3a_inv : PatStateInv S P ord b s3a := hs2_inv.of_agree_lt_flatEnd hm3a.1 (fun a ha ↦
      hm3a.2 a
        (Or.inl (by simp only [e, n, patFlatEnd_addr, patDummyHeavy_addr] at ha ⊢; omega))
        (Or.inl (by simp only [e, n, patFlatEnd_addr, patDummyRep_addr] at ha ⊢; omega))
        (Or.inl (by simp only [e, n, patFlatEnd_addr, patGEnd_addr] at ha ⊢; omega)))
    have hih_end := patIsHeavy_end_le_flatEnd (b := b) (d := d) (e := e) (n := n) hlt
    obtain ⟨hv3b, hm3b, hmask, hc3b⟩ := maskHeavyEndProg_spec (w := w) (s := s3a)
      ⟨patOrd b n, patIsHeavy b d e n c.stage, patGEnd b d e n, n⟩
      (by rw [hs3a_inv.fr_eq]; simp only [n, patOrd_addr, patAllocSz_size]; omega)
      (by rw [hs3a_inv.fr_eq]
          have : patFlatEnd b d e n ≤ b + patAllocSz d e n := by
            simp only [patFlatEnd_addr, patAllocSz_size]; omega
          dsimp only [e, n] at hih_end this ⊢; omega)
      (by rw [hs3a_inv.fr_eq]; simp only [e, n, patGEnd_addr, patAllocSz_size]; omega)
      (Or.inl (by simp only [patOrd_addr]; omega))
      (Or.inl (by have : patFlatEnd b d e n ≤ patGEnd b d e n := by
                    simp only [patFlatEnd_addr, patGEnd_addr]; omega
                  dsimp only at hih_end this ⊢; omega))
      (fun i hi ↦ by rw [hs3a_inv.ord_mem i hi]; exact hs3a_inv.sorted.1 i hi) hn_fit
    dsimp only at hm3b hmask hc3b
    obtain ⟨s3b, hs3b_def⟩ : ∃ st : Memory.State,
        st = (Memory.spec 0).clientState s3a (maskHeavyEndProg
          ⟨patOrd b n, patIsHeavy b d e n c.stage, patGEnd b d e n, n⟩) := ⟨_, rfl⟩
    rw [← hs3b_def] at hm3b hmask
    have hs3b_wf : Memory.WellFormed w s3b := by
      rw [hs3b_def]; exact wellFormed_clientState _ hs3a_wf hv3b
    have hadj2 : ∀ u, u + 1 < n →
        flatEqAdj s2 (patOrd b n) (patKeyPtrs b d e n) (d - c.stage) u =
          patFlatEqAdj S P ord (d - c.stage) u :=
      fun u hu ↦ flatEqAdj_eq_patFlatEqAdj (by omega) hs2_inv hs2_kp hu
    have hs3b_inv : PatStateInv S P ord b s3b := hs3a_inv.of_agree_lt_flatEnd hm3b.1 (fun a ha ↦
      hm3b.2 a (Or.inl (by simp only [e, n, patFlatEnd_addr, patGEnd_addr] at ha ⊢; omega)))
    have hs3b_fe : ∀ i < n, s3b.mem (patFlatEnd b d e n + i) = flatEndOf S P ord c.stage i :=
      fun i hi ↦ by
        rw [hm3b.2 _ (Or.inl (by simp only [patFlatEnd_addr, patGEnd_addr]; omega)),
          hm3a.2 _ (Or.inl (by simp only [patFlatEnd_addr, patDummyHeavy_addr]; omega))
            (Or.inl (by simp only [patFlatEnd_addr, patDummyRep_addr]; omega))
            (Or.inl (by simp only [patFlatEnd_addr, patGEnd_addr]; omega))]
        exact hs2_fe i hi
    have hs3b_rep : ∀ i < n, s3b.mem (patHeavyRep b d e n + i) = isHeavyRepOf S P ord c.stage i :=
      fun i hi ↦ by
        rw [hm3b.2 _ (Or.inr (by simp only [patHeavyRep_addr, patGEnd_addr]; omega)),
          hm3a.2 _ (Or.inl (by simp only [patHeavyRep_addr, patDummyHeavy_addr]; omega))
            (Or.inl (by simp only [patHeavyRep_addr, patDummyRep_addr]; omega))
            (Or.inr (by simp only [patHeavyRep_addr, patGEnd_addr]; omega))]
        exact hs2_rep i hi
    have hs3b_ge : ∀ i < n, s3b.mem (patGEnd b d e n + i) = gEndOf S P ord c.stage i :=
      fun i hi ↦ by
        have hm_i := hmask i hi
        rw [hm_i, hs3a_inv.ord_mem i hi,
          hs3a_inv.isHeavy_mem c.stage hlt _ (hs3a_inv.sorted.1 i hi),
          isHeavyPt_eq_at_ord hs3a_inv.sorted hi]
        have hge_i := (hm3a_res i hi).1
        rw [hge_i, flatEndFn_congr hadj2 (n - i) i hi, isHeavyFlat_eq]
        simp only [decide_eq_true_eq]
        rw [gEndOf_eq, flatEndOf_eq, flatStartOf_eq]
        dsimp only [n]
        have hsub : d - (c.stage + 1) + 1 = d - c.stage := by omega
        rw [hsub]
        by_cases hh : flatThresh d P.length (c.stage + 1) ≤
            flatEndFn (patFlatEqAdj S P ord (d - c.stage)) P.length (P.length - i) i -
              flatStartFn (patFlatEqAdj S P ord (d - c.stage)) i <;>
          simp only [hh, ↓reduceIte, zero_ne_one]
    obtain ⟨hvt, hrest, hinvt, harrt, hwft, hgvt, houtt, hct⟩ :=
      htail_spec s3b hs3b_inv hs3b_wf hs3b_fe hs3b_rep hs3b_ge
    have hst_eq : s' = (Memory.spec 0).clientState s3b tailProg := by
      dsimp only [s']; rw [patStageSetupProg_eq, hb_c, hn_c]
      rw [StateTransitionSpec.clientState_bind, ← hs1_def, StateTransitionSpec.clientState_bind,
        ← hs2_def]
      dsimp only; simp only [hlt, ↓reduceIte]
      rw [StateTransitionSpec.clientState_bind, ← hs3a_def, StateTransitionSpec.clientState_bind,
        ← hs3b_def]
    have hres_eq : c' = (Memory.spec 0).clientResult s3b tailProg := by
      dsimp only [c']; rw [patStageSetupProg_eq, hb_c, hn_c]
      rw [StateTransitionSpec.clientResult_bind, ← hs1_def, StateTransitionSpec.clientResult_bind,
        ← hs2_def]
      dsimp only; simp only [hlt, ↓reduceIte]
      rw [StateTransitionSpec.clientResult_bind, ← hs3a_def, StateTransitionSpec.clientResult_bind,
        ← hs3b_def]
    refine ⟨?_, hres_eq.trans hrest, hst_eq.symm ▸ hinvt, hst_eq.symm ▸ harrt,
      hst_eq.symm ▸ hwft, hst_eq.symm ▸ hgvt, hst_eq.symm ▸ houtt, ?_⟩
    · rw [patStageSetupProg_eq, hb_c, hn_c]
      refine validHistory_bind_step hv1 ?_; rw [clientState_width, ← hs1_def]
      refine validHistory_bind_step hv2 ?_; rw [clientState_width, ← hs2_def]
      dsimp only; simp only [hlt, ↓reduceIte]
      refine validHistory_bind_step hv3a ?_; rw [clientState_width, ← hs3a_def]
      refine validHistory_bind_step hv3b ?_; rw [clientState_width, ← hs3b_def]
      exact hvt
    · rw [patStageSetupProg_eq, hb_c, hn_c]
      rw [memoryCost_bind', ← hs1_def, memoryCost_bind', ← hs2_def]
      dsimp only; simp only [hlt, ↓reduceIte]
      rw [memoryCost_bind', ← hs3a_def, memoryCost_bind', ← hs3b_def]
      have hmul3 : n * (3 * (d - c.stage) + 6) ≤ n * (3 * d + 6) :=
        Nat.mul_le_mul_left n (by omega)
      have hring3 : n * (3 * d + 6) + 3 * n = (3 * d + 9) * n := by ring
      dsimp only [tailProg, n] at *
      omega
  · have hst_eq : c.stage = d := by omega
    obtain ⟨hv3, hm3, hfc3, hc3⟩ := fillConstProg_spec (w := w) (s := s2)
      ⟨patGEnd b d e n, n, n⟩
      (by rw [hs2_inv.fr_eq]; simp only [e, n, patGEnd_addr, patAllocSz_size]; omega) hn_fit
    dsimp only at hm3 hfc3 hc3
    obtain ⟨s3, hs3_def⟩ : ∃ st : Memory.State,
        st = (Memory.spec 0).clientState s2 (fillConstProg ⟨patGEnd b d e n, n, n⟩) := ⟨_, rfl⟩
    rw [← hs3_def] at hm3 hfc3
    have hs3_wf : Memory.WellFormed w s3 := by
      rw [hs3_def]; exact wellFormed_clientState _ hs2_wf hv3
    have hs3_inv : PatStateInv S P ord b s3 := hs2_inv.of_agree_lt_flatEnd hm3.1 (fun a ha ↦
      hm3.2 a (Or.inl (by simp only [e, n, patFlatEnd_addr, patGEnd_addr] at ha ⊢; omega)))
    have hs3_fe : ∀ i < n, s3.mem (patFlatEnd b d e n + i) = flatEndOf S P ord c.stage i :=
      fun i hi ↦ by
        rw [hm3.2 _ (Or.inl (by simp only [patFlatEnd_addr, patGEnd_addr]; omega))]
        exact hs2_fe i hi
    have hs3_rep : ∀ i < n, s3.mem (patHeavyRep b d e n + i) = isHeavyRepOf S P ord c.stage i :=
      fun i hi ↦ by
        rw [hm3.2 _ (Or.inr (by simp only [patHeavyRep_addr, patGEnd_addr]; omega))]
        exact hs2_rep i hi
    have hs3_ge : ∀ i < n, s3.mem (patGEnd b d e n + i) = gEndOf S P ord c.stage i :=
      fun i hi ↦ by
        rw [hst_eq, gEndOf_stage_d (by omega) S P ord hi]; exact hfc3 i hi
    obtain ⟨hvt, hrest, hinvt, harrt, hwft, hgvt, houtt, hct⟩ :=
      htail_spec s3 hs3_inv hs3_wf hs3_fe hs3_rep hs3_ge
    have hst_all : s' = (Memory.spec 0).clientState s3 tailProg := by
      dsimp only [s']; rw [patStageSetupProg_eq, hb_c, hn_c]
      rw [StateTransitionSpec.clientState_bind, ← hs1_def, StateTransitionSpec.clientState_bind,
        ← hs2_def]
      dsimp only; simp only [hlt, ↓reduceIte]
      rw [StateTransitionSpec.clientState_bind, ← hs3_def]
    have hres_all : c' = (Memory.spec 0).clientResult s3 tailProg := by
      dsimp only [c']; rw [patStageSetupProg_eq, hb_c, hn_c]
      rw [StateTransitionSpec.clientResult_bind, ← hs1_def, StateTransitionSpec.clientResult_bind,
        ← hs2_def]
      dsimp only; simp only [hlt, ↓reduceIte]
      rw [StateTransitionSpec.clientResult_bind, ← hs3_def]
    refine ⟨?_, hres_all.trans hrest, hst_all.symm ▸ hinvt, hst_all.symm ▸ harrt,
      hst_all.symm ▸ hwft, hst_all.symm ▸ hgvt, hst_all.symm ▸ houtt, ?_⟩
    · rw [patStageSetupProg_eq, hb_c, hn_c]
      refine validHistory_bind_step hv1 ?_; rw [clientState_width, ← hs1_def]
      refine validHistory_bind_step hv2 ?_; rw [clientState_width, ← hs2_def]
      dsimp only; simp only [hlt, ↓reduceIte]
      refine validHistory_bind_step hv3 ?_; rw [clientState_width, ← hs3_def]
      exact hvt
    · rw [patStageSetupProg_eq, hb_c, hn_c]
      rw [memoryCost_bind', ← hs1_def, memoryCost_bind', ← hs2_def]
      dsimp only; simp only [hlt, ↓reduceIte]
      rw [memoryCost_bind', ← hs3_def]
      have : n ≤ (3 * d + 9) * n := Nat.le_mul_of_pos_left n (by omega)
      dsimp only [tailProg, n] at *
      omega

/-! ### Helper: All Generated Stage Pairs Satisfy `flatEnd_lt_gEnd_props` -/

theorem allHeavyPairsFrom_mem_stage_props {d : ℕ} {Q : Finset (Fin d → ℚ)}
    {S : PatternSetup d Q} {P : List (Fin d → ℤ)} {ord : ℕ → ℕ}
    (hsort : IsPrefixSortedOrd S P ord) {stage idxI idxJ : ℕ}
    (hst1 : 1 ≤ stage) (hstd : stage ≤ d)
    (hidxJ_ge : idxI < P.length → flatEndOf S P ord stage idxI ≤ idxJ)
    {uw : ℕ × ℕ}
    (hmem : uw ∈ allHeavyPairsFrom ord (flatEndOf S P ord stage) (gEndOf S P ord stage)
      (isHeavyRepOf S P ord stage) P.length idxI idxJ) :
    ∃ (hu : uw.1 < P.length) (hw : uw.2 < P.length),
      0 < prefixSum stage (S.frame.transform (P[uw.2]'hw)) -
        prefixSum stage (S.frame.transform (P[uw.1]'hu)) ∧
      (∀ m, stage + 1 ≤ m → m ≤ d →
        prefixSum m (S.frame.transform (P[uw.1]'hu)) =
          prefixSum m (S.frame.transform (P[uw.2]'hw))) := by
  have hrow : ∀ r s0, r < P.length → flatEndOf S P ord stage r ≤ s0 →
      uw ∈ heavyPairsFromRow ord (isHeavyRepOf S P ord stage) (gEndOf S P ord stage) r s0 →
      ∃ (hu : uw.1 < P.length) (hw : uw.2 < P.length),
        0 < prefixSum stage (S.frame.transform (P[uw.2]'hw)) -
          prefixSum stage (S.frame.transform (P[uw.1]'hu)) ∧
        (∀ m, stage + 1 ≤ m → m ≤ d →
          prefixSum m (S.frame.transform (P[uw.1]'hu)) =
            prefixSum m (S.frame.transform (P[uw.2]'hw))) := by
    intro r s0 hr hs0 hp
    simp only [heavyPairsFromRow_eq_map, List.mem_map, List.mem_filter, List.mem_range] at hp
    rcases hp with ⟨j, ⟨⟨t, ht, rfl⟩, _⟩, rfl⟩
    have hprops := flatEnd_lt_gEnd_props hsort hst1 hstd hr (j := s0 + t) (by omega) (by omega)
    have hu : ord r < P.length := hsort.1 r hr
    have hw : ord (s0 + t) < P.length := hsort.1 (s0 + t) hprops.1
    refine ⟨hu, hw, ?_, ?_⟩
    · have hlt := hprops.2.2
      rw [list_getD_eq_getElem' P 0 hu, list_getD_eq_getElem' P 0 hw] at hlt
      dsimp only; omega
    · intro m hm1 hmd
      have heq := hprops.2.1 m hm1 hmd
      rwa [list_getD_eq_getElem' P 0 hu, list_getD_eq_getElem' P 0 hw] at heq
  rw [allHeavyPairsFrom_eq_ite] at hmem
  split_ifs at hmem with hi
  · rcases List.mem_append.mp hmem with h1 | h2
    · exact hrow idxI idxJ hi (hidxJ_ge hi) h1
    · rcases List.mem_flatMap.mp h2 with ⟨t, ht, hpt⟩
      rw [List.mem_range] at ht
      exact hrow (idxI + 1 + t) (flatEndOf S P ord stage (idxI + 1 + t)) (by omega) le_rfl hpt
  · simp at hmem

end Papers.arxiv_2112_14980

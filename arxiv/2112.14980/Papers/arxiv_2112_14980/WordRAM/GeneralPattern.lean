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

public import Papers.arxiv_2112_14980.WordRAM.GeneralPatternBatch
public import Papers.arxiv_2112_14980.WordRAM.GeneralPattern1D

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Pattern Scaled-Copy and Hypercube Enumeration on the Word RAM

This module proves the general-dimension headline theorems of Bernstine and Mizrahi
(`arXiv:2112.14980v1`), all unconditionally under standard Lean axioms:
* **Intro Theorem 2 (`main.tex:99–101`) & Theorem 3.2 (`main.tex:294–296`)**: for any fixed
  full-dimensional finite pattern `Q ⊂ ℝ ^ d` (`d ≥ 1`), there exists a deterministic Word-RAM
  `StreamingEnumerator` that enumerates every positively scaled copy of `Q` in any distinct
  `n`-point integer set `P ⊂ ℤ ^ d` with zero duplicates in
  `O_Q(n · ⌊n ^ (1 / d)⌋ + 1)` (`= O_Q(n ^ (1 + 1 / d))`) time and `O_Q(n)` space.
* **Proposition 3.1 (`main.tex:241–243`)**: for every `d ≥ 1`, there exists a deterministic
  Word-RAM `StreamingEnumerator` that enumerates all axis-parallel full-dimensional hypercubes
  determined by `n` distinct integer points in `ℝ ^ d` with zero duplicates in
  `O_d(n · ⌊n ^ (1 / d)⌋ + 1)` time and `O_d(n)` space.

## Main results

* `patInitProg_spec_ge`: initialization certificate establishing `PatStateInv`,
  `root = intRoot d n`, and `O_Q(n · intRoot d n + 1)` cost for `d ≥ 2` and `d + 1 ≤ n`.
* `pat_run_all_stages`: full multi-stage `MemoryBatchRun` induction across Stages `1 .. d`
  emitting `allStagesDecoded S P ord` in `O_Q(n · intRoot d n + 1)` operations.
* `theorem_scaled_copies_d2`: Theorem 3.2 for `d ≥ 2`.
* `theorem_scaled_copies_enumeration`: full Theorem 3.2 / Intro Theorem 2 for all `d ≥ 1`.
* `proposition_axis_parallel_hypercubes_enumeration`: Proposition 3.1 for all `d ≥ 1`.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Helper Lemmas on Memory Init, Allocation, and Signed Bounds -/

private theorem clientState_allocPat (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientState s (Memory.alloc k) =
      ⟨clear s.mem s.frontier k, s.frontier + k⟩ := rfl

private theorem clientResult_allocPat (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientResult s (Memory.alloc k) = s.frontier := rfl

private theorem signed_encode_ne_one' (z : ℤ) : Signed.encode z ≠ 1 := by
  unfold Signed.encode; split_ifs <;> omega

private theorem signed_encode_div_two' (z : ℤ) : Signed.encode z / 2 = z.natAbs := by
  unfold Signed.encode; split_ifs <;> omega

private theorem evalLinComb_natAbs_le' {d M : ℕ} (f : List (ℕ × ℤ)) (p : Fin d → ℤ)
    (hM : ∀ j : Fin d, (p j).natAbs ≤ M) :
    (evalLinComb f p).natAbs ≤ evalLinCombMag f * M := by
  induction f with
  | nil => simp [evalLinComb_nil, evalLinCombMag_nil]
  | cons jc rest ih =>
    rcases jc with ⟨j, c⟩
    simp only [evalLinComb_cons, evalLinCombMag_cons, Nat.add_mul]
    have h1 := Int.natAbs_add_le (if hj : j < d then c * p ⟨j, hj⟩ else 0) (evalLinComb rest p)
    have h2 : (if hj : j < d then c * p ⟨j, hj⟩ else 0).natAbs ≤ c.natAbs * M := by
      split_ifs with hj
      · rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (hM ⟨j, hj⟩)
      · simp
    omega

private theorem evalLinCombMag_le_max' {f : List (ℕ × ℤ)} {fs : List (List (ℕ × ℤ))}
    (hf : f ∈ fs) : evalLinCombMag f ≤ maxLinCombMag fs := by
  induction fs with
  | nil => simp at hf
  | cons g rest ih =>
    rcases List.mem_cons.mp hf with rfl | hr
    · exact Nat.le_max_left _ _
    · exact (ih hr).trans (Nat.le_max_right _ _)

private theorem list_getD_eq_getElem'' {α : Type*} (l : List α) (x : α) {i : ℕ}
    (hi : i < l.length) : l.getD i x = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Initialization Certificate (`patInitProg_spec_ge`, `d ≥ 2`, `d + 1 ≤ n`) -/

private theorem patInitProg_cost_arith {d e n ml cal c2 c3 c4 c5 c6 c7 : ℕ}
    (hd2 : 2 ≤ d) (hn : d + 1 ≤ n) (hml : ml ≤ d)
    (hcal : cal ≤ patAllocSz d e n + 1)
    (hc2 : c2 ≤ patNumFuncs d e * ((Nat.log 2 (n + 1) + 1) * (8 * n + 1) + (ml + 6) * n + 3))
    (hc3 : c3 ≤ (Nat.log 2 (n + 1) + 1) * (d + 1))
    (hc4 : c4 ≤ n) (hc5 : c5 ≤ 2 * d)
    (hc6 : c6 ≤ d * (3 * n + 11 * n + 1))
    (hc7 : c7 ≤ d * ((3 * d + 6) * n + 2)) :
    1 + cal + c2 + c3 + c4 + c5 + c6 + c7 + 1 ≤
      (patNumFuncs d e * (20 * d + 24) + 3 * patCardOf d e + 24 * d + 50) *
        (n * intRoot d n + 1) := by
  let r := intRoot d n
  let N := n * r + 1
  have hr_pos : 1 ≤ r := intRoot_pos (by omega) (by omega)
  have hn_le_nr : n ≤ n * r := Nat.le_mul_of_pos_right n hr_pos
  have hlog : Nat.log 2 (n + 1) ≤ d * (r + 1) := natLog_le_mul_intRoot_succ (by omega)
  have h2d : 2 * d ≤ patNumFuncs d e := two_mul_le_patNumFuncs d e
  have hlog1 : Nat.log 2 (n + 1) + 1 ≤ 2 * d * r + 1 := by
    have : d * (r + 1) ≤ d * (2 * r) := Nat.mul_le_mul_left d (by omega)
    linarith
  have hlog_step : (Nat.log 2 (n + 1) + 1) * (8 * n + 1) ≤ (17 * d + 9) * N := by
    have h1 := Nat.mul_le_mul_right (8 * n + 1) hlog1
    have h2 : 2 * r ≤ n * r := Nat.mul_le_mul_right r (by omega)
    have h3 : 2 * d * r ≤ d * (n * r) := by
      have := Nat.mul_le_mul_left d h2; linarith
    have h4 : (2 * d * r + 1) * (8 * n + 1) =
        16 * d * (n * r) + 2 * d * r + 8 * n + 1 := by ring
    have h5 : (17 * d + 9) * N =
        16 * d * (n * r) + d * (n * r) + 17 * d + 9 * (n * r) + 9 := by dsimp only [N]; ring
    linarith
  have hc2_b : c2 ≤ patNumFuncs d e * (18 * d + 18) * N := by
    have h1 : (ml + 6) * n + 3 ≤ (d + 9) * N := by
      have ha := Nat.mul_le_mul_right n (by omega : ml + 6 ≤ d + 6)
      have hb := Nat.mul_le_mul_left (d + 6) hn_le_nr
      have hc : (d + 9) * N = (d + 6) * (n * r) + 3 * (n * r) + d + 9 := by dsimp only [N]; ring
      linarith
    have h2 : (Nat.log 2 (n + 1) + 1) * (8 * n + 1) + (ml + 6) * n + 3 ≤ (18 * d + 18) * N := by
      have : (17 * d + 9) * N + (d + 9) * N = (18 * d + 18) * N := by ring
      linarith
    calc c2 ≤ _ := hc2
      _ ≤ patNumFuncs d e * ((18 * d + 18) * N) := Nat.mul_le_mul_left _ h2
      _ = patNumFuncs d e * (18 * d + 18) * N := by ring
  have hcal_b : cal ≤ (2 * patNumFuncs d e + 3 * patCardOf d e + d + 37) * N := by
    have h1 : patNumFuncs d e * (2 * n) ≤ 2 * patNumFuncs d e * (n * r) := by
      have := Nat.mul_le_mul_left (2 * patNumFuncs d e) hn_le_nr; linarith
    have h2 : d * n ≤ d * (n * r) := Nat.mul_le_mul_left d hn_le_nr
    have h3 : patCardOf d e * n ≤ patCardOf d e * (n * r) := Nat.mul_le_mul_left _ hn_le_nr
    simp only [patAllocSz_size] at hcal
    have hring : (2 * patNumFuncs d e + 3 * patCardOf d e + d + 37) * N =
        2 * patNumFuncs d e * (n * r) + 2 * patNumFuncs d e +
        3 * (patCardOf d e * (n * r)) + 3 * patCardOf d e +
        d * (n * r) + d + 37 * (n * r) + 37 := by dsimp only [N]; ring
    omega
  have hc3_b : c3 ≤ (2 * d + 2) * N := by
    have h1 := Nat.mul_le_mul_right (d + 1) hlog1
    have h2 := Nat.mul_le_mul_left (2 * d * r + 1) hn
    have h3 : (2 * d * r + 1) * n = 2 * d * (n * r) + n := by ring
    have h4 : (2 * d + 2) * N = 2 * d * (n * r) + 2 * d + 2 * (n * r) + 2 := by
      dsimp only [N]; ring
    linarith
  have hc4_b : c4 ≤ 1 * N := by dsimp only [N]; linarith
  have hc5_b : c5 ≤ 2 * d * N := by
    have := Nat.le_mul_of_pos_right (2 * d) (Nat.succ_pos (n * r))
    dsimp only [N]; linarith
  have hc6_b : c6 ≤ 15 * d * N := by
    have h1 : d * (3 * n + 11 * n + 1) = 14 * d * n + d := by ring
    have h2 := Nat.mul_le_mul_left (14 * d) hn_le_nr
    have h3 : 15 * d * N = 14 * d * (n * r) + d * (n * r) + 15 * d := by dsimp only [N]; ring
    linarith
  have hc7_b : c7 ≤ (3 * d * d + 6 * d + 2 * d) * N := by
    have h1 : d * ((3 * d + 6) * n + 2) = 3 * d * d * n + 6 * d * n + 2 * d := by ring
    have h2 := Nat.mul_le_mul_left (3 * d * d) hn_le_nr
    have h3 := Nat.mul_le_mul_left (6 * d) hn_le_nr
    have h4 : (3 * d * d + 6 * d + 2 * d) * N =
        3 * d * d * (n * r) + 3 * d * d + 6 * d * (n * r) + 6 * d +
        2 * d * (n * r) + 2 * d := by dsimp only [N]; ring
    omega
  have h3d2 : 3 * d * d ≤ 2 * patNumFuncs d e * d :=
    Nat.mul_le_mul_right d (by omega : 3 * d ≤ 2 * patNumFuncs d e)
  have hsum_coeff :
      (2 * patNumFuncs d e + 3 * patCardOf d e + d + 37) +
      patNumFuncs d e * (18 * d + 18) + (2 * d + 2) + 1 + 2 * d +
      15 * d + (3 * d * d + 6 * d + 2 * d) + 5 ≤
      patNumFuncs d e * (20 * d + 24) + 3 * patCardOf d e + 24 * d + 50 := by
    have hring : patNumFuncs d e * (20 * d + 24) =
        patNumFuncs d e * (18 * d + 18) + 2 * patNumFuncs d e * d + 6 * patNumFuncs d e := by
      ring
    omega
  have hmul_sum := Nat.mul_le_mul_right N hsum_coeff
  have hconsts : 1 + 1 ≤ 5 * N := by dsimp only [N]; omega
  change 1 + cal + c2 + c3 + c4 + c5 + c6 + c7 + 1 ≤ _ * N
  linarith

private theorem patInitProg_spec_ge {w d : ℕ} (hd2 : 2 ≤ d) {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) {P : List (Fin d → ℤ)} (hn : d + 1 ≤ P.length)
    (hfit_a : Fits w ((Memory.State.init (encodePoints P)).frontier +
      patAllocSz d S.extras.length P.length + 40))
    (h2dn : Fits w (2 ^ d * P.length + 4))
    (hMF : Fits w (2 * (maxLinCombMag S.funcs * (maxCoordMag P + 1)) + 4))
    (hwf0 : Memory.WellFormed w (Memory.State.init (encodePoints P))) :
    let e := S.extras.length
    let n := P.length
    let s := Memory.State.init (encodePoints P)
    let b := s.frontier
    let c₀ := (Memory.spec 0).clientResult s (patInitProg d e S.funcs ())
    let s₀ := (Memory.spec 0).clientState s (patInitProg d e S.funcs ())
    PatInitSafe d e S.funcs w () s ∧
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (patInitProg d e S.funcs ())) ∧
    c₀ = ⟨0, patOut b d e n, b, n, intRoot d n, 1, 1, 1, 0, 0⟩ ∧
    (∃ ord : ℕ → ℕ, PatStateInv S P ord b s₀) ∧
    Memory.WellFormed w s₀ ∧
    memoryCost (patInitProg d e S.funcs ()) s ≤
      (patNumFuncs d e * (20 * d + 24) + 3 * patCardOf d e + 24 * d + 50) *
        (n * intRoot d n + 1) := by
  intro e n s b c₀ s₀
  have hn_s : s.mem 1 = n := mem_init_encodePoints_len P
  have hb_eq : b = n * d + 2 := frontier_init_encodePoints P
  have hfr_in : 2 + d * n ≤ b := by rw [hb_eq, Nat.mul_comm]; omega
  have hflen : S.funcs.length = patNumFuncs d e := S.funcs_length
  have hfit_al : Fits w (b + patAllocSz d e n) := hfit_a.of_le (by dsimp only [e, n, b, s]; omega)
  have hn_fit : Fits w n := hfit_al.of_le (by simp only [patAllocSz_size]; omega)
  have h2d := two_mul_le_patNumFuncs d e
  -- Input coordinate bounds for `PatInitSafe`
  have hin_coord : ∀ p (hp : p < n), ∀ j (hj : j < d),
      s.mem (2 + d * p + j) = Signed.encode ((P[p]'hp) ⟨j, hj⟩) := fun p hp j hj ↦ by
    have hidx : 2 + d * p + j = 2 + (p * d + j) := by ring
    rw [hidx]; exact mem_init_encodePoints_coord P hp hj
  have hin_safe : ∀ a < 2 + d * n, 2 ≤ a → s.mem a ≠ 1 ∧ s.mem a / 2 ≤ maxCoordMag P := by
    intro a ha1 ha2
    let p := (a - 2) / d
    let j := (a - 2) % d
    have hj : j < d := Nat.mod_lt _ (by omega)
    have hp : p < n := Nat.div_lt_of_lt_mul (by omega)
    have ha_eq : a = 2 + d * p + j := by
      have := Nat.div_add_mod (a - 2) d; dsimp only [p, j]; omega
    rw [ha_eq, hin_coord p hp j hj]
    exact ⟨signed_encode_ne_one' _, by
      rw [signed_encode_div_two']
      exact natAbs_coord_le_maxCoordMag (List.getElem_mem hp) ⟨j, hj⟩⟩
  have hsafe : PatInitSafe d e S.funcs w () s := by
    refine ⟨hd2, hflen, S.funcs_idx_lt, by rw [hn_s]; exact hfr_in, by rw [hn_s]; exact hfit_a,
      by rw [hn_s]; exact h2dn, maxCoordMag P, hMF, by rw [hn_s]; exact hin_safe⟩
  -- Phase 1: `Memory.alloc (patAllocSz d e n)`
  obtain ⟨s1, hs1_def⟩ : ∃ st : Memory.State,
      st = ⟨clear s.mem b (patAllocSz d e n), b + patAllocSz d e n⟩ := ⟨_, rfl⟩
  have hs1_fr : s1.frontier = b + patAllocSz d e n := by rw [hs1_def]
  have hs1_in : ∀ a < 2 + d * n, s1.mem a = s.mem a := fun a ha ↦ by
    rw [hs1_def]
    exact clear_of_not_owns (by simp only [Block.Owns]; omega)
  have hs1_wf : Memory.WellFormed w s1 := by
    rw [hs1_def]; refine ⟨hfit_al, fun a ↦ ?_⟩
    by_cases hown : (Block.mk b (patAllocSz d e n)).Owns a
    · have hsub : a = b + (a - b) := by simp only [Block.Owns] at hown; omega
      have hlt : a - b < patAllocSz d e n := by simp only [Block.Owns] at hown; omega
      change Fits w (clear s.mem b (patAllocSz d e n) a)
      rw [hsub]
      change Fits w ((Block.mk b (patAllocSz d e n)).read (clear s.mem b (patAllocSz d e n))
        ⟨a - b, hlt⟩)
      rw [Block.realizes_clear s.mem b (patAllocSz d e n) ⟨a - b, hlt⟩]; exact fits_zero w
    · change Fits w (clear s.mem b (patAllocSz d e n) a)
      rw [clear_of_not_owns hown]; exact hwf0.2 a
  -- Phase 2: `compressAllFuncsProg`
  have hcv : CompressAllValid S.funcs ⟨patRaw b, patOrd b n, patTmp1 b n, patLblBase b n, d, n⟩
      s1 :=
    ⟨S.funcs_idx_lt, hfr_in, by rw [patRaw_addr, patOrd_addr],
      by simp only [patOrd_addr]; omega,
      by simp only [patTmp1_addr, patLblBase_addr]; omega,
      by rw [hs1_fr, hflen]; simp only [patLblBase_addr, patAllocSz_size]; omega⟩
  have hPfit : ∀ f ∈ S.funcs, ∀ p (hp : p < n),
      Fits w (Signed.encode (evalLinComb f (P[p]'hp))) := by
    intro f hf p hp
    have hbound := evalLinComb_natAbs_le' f (P[p]'hp) (fun j ↦
      natAbs_coord_le_maxCoordMag (List.getElem_mem hp) j)
    have hmag := evalLinCombMag_le_max' hf
    have hle1 : evalLinCombMag f * maxCoordMag P ≤ maxLinCombMag S.funcs * (maxCoordMag P + 1) :=
      Nat.mul_le_mul hmag (Nat.le_succ _)
    exact hMF.of_le (by unfold Signed.encode; split_ifs <;> omega)
  obtain ⟨hv2, hs2_fr, _, hs2_lbl_lt, hs2_lbl_iff, hc2⟩ :=
    compressAllFuncsProg_spec (w := w) S.funcs
      ⟨patRaw b, patOrd b n, patTmp1 b n, patLblBase b n, d, n⟩
      rfl rfl hcv hs1_wf hn_fit
      (fun p hp j hj ↦ by
        dsimp only at hp hj ⊢
        rw [hs1_in _ (by
          have hmul : d * (p + 1) ≤ d * n :=
            Nat.mul_le_mul_left d (by dsimp only [n] at hp ⊢; omega)
          rw [Nat.mul_succ] at hmul; omega)]
        exact hin_coord p hp j hj) hPfit
  obtain ⟨s2, hs2_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s1
        (compressAllFuncsProg S.funcs ⟨patRaw b, patOrd b n, patTmp1 b n, patLblBase b n, d, n⟩) :=
    ⟨_, rfl⟩
  rw [← hs2_def] at hs2_fr hs2_lbl_lt hs2_lbl_iff
  have hs2_wf : Memory.WellFormed w s2 := by rw [hs2_def]; exact wellFormed_clientState _ hs1_wf hv2
  have hs2_fr' : s2.frontier = b + patAllocSz d e n := hs2_fr.trans hs1_fr
  -- Phase 3: `intRootProg`
  obtain ⟨hv3, hs3_eq, hroot_eq, hc3⟩ := intRootProg_spec (w := w) ⟨d, n⟩ (s := s2)
    (by rw [hs2_fr']; simp only [patAllocSz_size]; omega)
  -- Phase 4: `initIotaProg`
  obtain ⟨hv4, hm4, hio4, hc4⟩ := initIotaProg_spec (w := w) ⟨patOrd b n, n⟩ (s := s2)
    (by rw [hs2_fr']; simp only [patOrd_addr, patAllocSz_size]; omega) hn_fit
  obtain ⟨s4, hs4_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s2 (initIotaProg ⟨patOrd b n, n⟩) := ⟨_, rfl⟩
  rw [← hs4_def] at hm4 hio4
  have hs4_wf : Memory.WellFormed w s4 := by rw [hs4_def]; exact wellFormed_clientState _ hs2_wf hv4
  have hs4_fr : s4.frontier = b + patAllocSz d e n := hm4.1.trans hs2_fr'
  -- Phase 5: `writePrefixKeyPtrsProg`
  obtain ⟨hv5, hm5, hkp5, hc5⟩ := writePrefixKeyPtrsProg_spec (w := w) (d := d) (e := e)
    (by omega) b n (s := s4) (by rw [hs4_fr]; simp only [patAllocSz_size]; omega)
    (le_of_eq hs4_fr.symm) hfit_al
  obtain ⟨s5, hs5_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s4 (writePrefixKeyPtrsProg d e (b, n)) := ⟨_, rfl⟩
  rw [← hs5_def] at hm5 hkp5
  have hs5_wf : Memory.WellFormed w s5 := by rw [hs5_def]; exact wellFormed_clientState _ hs4_wf hv5
  have hs5_fr : s5.frontier = b + patAllocSz d e n := hm5.1.trans hs4_fr
  have hs5_ord : ∀ i < n, s5.mem (patOrd b n + i) = i := fun i hi ↦ by
    rw [hm5.2 _ (Or.inl (by simp only [patOrd_addr]; omega))]; exact hio4 i hi
  have hs5_lbl_eq : ∀ l < patNumFuncs d e, ∀ p < n,
      s5.mem (patLbl b n l + p) = s2.mem (patLbl b n l + p) := fun l hl p hp ↦ by
    have hle := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl
    have his_kp : patIsHeavyBase b d e n ≤ patKeyPtrs b d e n := by
      simp only [patIsHeavyBase_addr, patKeyPtrs_addr]; omega
    rw [hm5.2 _ (Or.inl (by omega)), hm4.2 _ (Or.inr (by simp only [patOrd_addr]; omega))]
  have hs5_lbl_lt : ∀ l < patNumFuncs d e, ∀ p < n, s5.mem (patLbl b n l + p) < n :=
    fun l hl p hp ↦ by rw [hs5_lbl_eq l hl p hp]; exact hs2_lbl_lt l (hflen.symm ▸ hl) p hp
  -- Phase 6: `radixSortMultiProg`
  have hrv5 : RadixSortValid
      ⟨patOrd b n, patTmp1 b n, patCnt b d e n, patKeyPtrs b d e n, d, n, n⟩ s5 := by
    refine ⟨by rw [hs5_fr]; simp only [patOrd_addr, patAllocSz_size]; omega,
      by rw [hs5_fr]; simp only [patTmp1_addr, patAllocSz_size]; omega,
      by rw [hs5_fr]; simp only [patCnt_addr, patAllocSz_size]; omega,
      by rw [hs5_fr]; simp only [patKeyPtrs_addr, patAllocSz_size]; omega,
      Or.inl (by simp only [patOrd_addr]; omega),
      Or.inl (by simp only [patOrd_addr]; omega),
      Or.inl (by simp only [patCnt_addr, patTmp1_addr]; omega),
      Or.inr (by simp only [patOrd_addr]; omega),
      Or.inr (by simp only [patKeyPtrs_addr, patTmp1_addr]; omega),
      Or.inr (by simp only [patKeyPtrs_addr, patCnt_addr]; omega), ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp5 c hc, hs5_ord i hi, hs5_fr]
      have hl_lt : 2 * d - 1 - c < patNumFuncs d e := by omega
      have := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl_lt
      have : patIsHeavyBase b d e n ≤ b + patAllocSz d e n := by
        simp only [patIsHeavyBase_addr, patAllocSz_size]; omega
      omega
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp5 c hc, hs5_ord i hi]
      right; simp only [patOrd_addr]; omega
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp5 c hc, hs5_ord i hi]
      right; simp only [patLbl_addr, patTmp1_addr]; omega
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp5 c hc, hs5_ord i hi]
      left
      have hl_lt : 2 * d - 1 - c < patNumFuncs d e := by omega
      have := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl_lt
      have : patIsHeavyBase b d e n ≤ patCnt b d e n := by
        simp only [patCnt_addr, patIsHeavyBase_addr]; omega
      omega
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp5 c hc, hs5_ord i hi]
      exact hs5_lbl_lt _ (by omega) i hi
  obtain ⟨hv6, hm6, ⟨σ, hσ_eq, hσ_sort⟩, hc6⟩ := radixSortMultiProg_spec (w := w)
    ⟨patOrd b n, patTmp1 b n, patCnt b d e n, patKeyPtrs b d e n, d, n, n⟩ hrv5 hs5_wf hn_fit
  obtain ⟨s6, hs6_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s5
        (radixSortMultiProg ⟨patOrd b n, patTmp1 b n, patCnt b d e n, patKeyPtrs b d e n,
          d, n, n⟩) := ⟨_, rfl⟩
  rw [← hs6_def] at hm6 hσ_eq hσ_sort
  have hs6_wf : Memory.WellFormed w s6 := by rw [hs6_def]; exact wellFormed_clientState _ hs5_wf hv6
  have hs6_fr : s6.frontier = b + patAllocSz d e n := hm6.1.trans hs5_fr
  let ord : ℕ → ℕ := fun i ↦ if hi : i < n then (σ ⟨i, hi⟩).1 else 0
  have hs6_ord : ∀ i < n, s6.mem (patOrd b n + i) = ord i := fun i hi ↦ by
    have h1 := hσ_eq ⟨i, hi⟩; dsimp only at h1; rw [h1, hs5_ord _ (σ ⟨i, hi⟩).2]
    simp [ord, hi]
  have hs6_kp : ∀ c < d, s6.mem (patKeyPtrs b d e n + c) = patLbl b n (2 * d - 1 - c) :=
    fun c hc ↦ by
      rw [hm6.2 _ (Or.inr (by simp only [patOrd_addr]; omega))
        (Or.inr (by simp only [patKeyPtrs_addr, patCnt_addr]; omega))
        (Or.inr (by simp only [patKeyPtrs_addr, patTmp1_addr]; omega))]
      exact hkp5 c hc
  have hs6_lbl_eq : ∀ l < patNumFuncs d e, ∀ p < n,
      s6.mem (patLbl b n l + p) = s2.mem (patLbl b n l + p) := fun l hl p hp ↦ by
    have hle := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl
    have his_cnt : patIsHeavyBase b d e n ≤ patCnt b d e n := by
      simp only [patIsHeavyBase_addr, patCnt_addr]; omega
    rw [hm6.2 _ (Or.inr (by simp only [patOrd_addr]; omega))
      (Or.inl (by dsimp only at hle his_cnt ⊢; omega))
      (Or.inr (by simp only [patLbl_addr, patTmp1_addr]; omega))]
    exact hs5_lbl_eq l hl p hp
  have hord_lt : ∀ i < n, ord i < n := fun i hi ↦ by
    simp only [ord, hi, ↓reduceDIte]; exact (σ ⟨i, hi⟩).2
  have hord_inj : ∀ i < n, ∀ j < n, ord i = ord j → i = j := fun i hi j hj heq ↦ by
    simp only [ord, hi, hj, ↓reduceDIte] at heq
    exact congrArg Fin.val (σ.injective (Fin.ext heq))
  have hord_surj : ∀ p < n, ∃ i < n, ord i = p := fun p hp ↦
    ⟨(σ.symm ⟨p, hp⟩).1, (σ.symm ⟨p, hp⟩).2, by
      simp only [ord, (σ.symm ⟨p, hp⟩).2, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]⟩
  have hsorted : IsPrefixSortedOrd S P ord := by
    refine ⟨hord_lt, hord_inj, hord_surj, fun i j hij hj ↦ ?_⟩
    have hi : i < n := lt_trans hij hj
    have hkey_eq : ∀ c < d, ∀ u (hu : u < n) v (hv : v < n),
        (s5.mem (s5.mem (patKeyPtrs b d e n + c) + u) =
            s5.mem (s5.mem (patKeyPtrs b d e n + c) + v) ↔
          prefixSum (d - c) (S.frame.transform (P[u]'hu)) =
            prefixSum (d - c) (S.frame.transform (P[v]'hv))) ∧
        (s5.mem (s5.mem (patKeyPtrs b d e n + c) + u) <
            s5.mem (s5.mem (patKeyPtrs b d e n + c) + v) ↔
          prefixSum (d - c) (S.frame.transform (P[u]'hu)) <
            prefixSum (d - c) (S.frame.transform (P[v]'hv))) := by
      intro c hc u hu v hv
      have hl_lt : 2 * d - 1 - c < patNumFuncs d e := by omega
      rw [hkp5 c hc, hs5_lbl_eq _ hl_lt u hu, hs5_lbl_eq _ hl_lt v hv]
      have hiff := hs2_lbl_iff (2 * d - 1 - c) (hflen.symm ▸ hl_lt) u hu v hv
      have hidx : 2 * d - 1 - c = d + (d - 1 - c) := by omega
      have hget : S.funcs[2 * d - 1 - c]'(hflen.symm ▸ hl_lt) =
          S.prefixFunc ⟨d - 1 - c, by omega⟩ := by
        simpa only [hidx] using S.funcs_getElem_prefix ⟨d - 1 - c, by omega⟩
      rw [hget, S.evalLinComb_prefixFunc, S.evalLinComb_prefixFunc,
        show d - 1 - c + 1 = d - c by omega] at hiff
      simpa only [patLbl_addr, patLblBase_addr] using hiff
    have hs := hσ_sort ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hs
    rw [hs6_ord i hi, hs6_ord j hj] at hs
    rw [list_getD_eq_getElem'' P 0 (hord_lt i hi), list_getD_eq_getElem'' P 0 (hord_lt j hj)]
    rcases hs with ⟨c, _, hcd, hpre, hlt⟩ | ⟨heq, _⟩
    · left
      refine ⟨c, hcd, fun t ht ↦ ?_, ?_⟩
      · exact (hkey_eq t (by omega) _ (hord_lt i hi) _ (hord_lt j hj)).1.mp
          (hpre t (Nat.zero_le _) ht)
      · exact (hkey_eq c hcd _ (hord_lt i hi) _ (hord_lt j hj)).2.mp hlt
    · right
      intro c hc
      exact (hkey_eq c hc _ (hord_lt i hi) _ (hord_lt j hj)).1.mp (heq c (Nat.zero_le _) hc)
  -- Phase 7: `precomputeHeavyProg`
  obtain ⟨hv7, hp7, hih7, hc7⟩ := precomputeHeavyAux_spec (w := w) (d := d) (e := e) d le_rfl
    ⟨b, n, intRoot d n, 1⟩ (s := s6) (by simp) (le_of_eq hs6_fr.symm) hfit_al hs6_kp
    (fun i hi ↦ by rw [hs6_ord i hi]; exact hord_lt i hi)
    (fun i hi j hj heq ↦ by rw [hs6_ord i hi, hs6_ord j hj] at heq; exact hord_inj i hi j hj heq)
  obtain ⟨s7, hs7_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s6 (precomputeHeavyProg d e ((b, n), intRoot d n)) :=
    ⟨_, rfl⟩
  rw [show precomputeHeavyAux d e d ⟨b, n, intRoot d n, 1⟩ =
    precomputeHeavyProg d e ((b, n), intRoot d n) from rfl] at hp7 hih7 hc7
  rw [← hs7_def] at hp7 hih7
  have hs7_wf : Memory.WellFormed w s7 := by rw [hs7_def]; exact wellFormed_clientState _ hs6_wf hv7
  have hs7_fr : s7.frontier = b + patAllocSz d e n := hp7.1.trans hs6_fr
  -- Phase 8: zeroing `patOut`
  obtain ⟨s8, hs8_def⟩ : ∃ st : Memory.State,
      st = ⟨Function.update s7.mem (patOut b d e n) 0, s7.frontier⟩ := ⟨_, rfl⟩
  have hs8_wf : Memory.WellFormed w s8 := by
    rw [hs8_def]; refine ⟨hs7_wf.1, fun a ↦ ?_⟩
    by_cases ha : a = patOut b d e n
    · subst ha; simp only [Function.update_self]; exact fits_zero w
    · simp only [Function.update_of_ne ha]; exact hs7_wf.2 a
  have hs6_adj : ∀ k0 < d, ∀ u, u + 1 < n →
      flatEqAdj s6 (patOrd b n) (patKeyPtrs b d e n) (d - k0) u =
        patFlatEqAdj S P ord (d - k0) u := by
    intro k0 hk0 u hu
    apply Bool.eq_iff_iff.mpr; rw [flatEqAdj_eq_all, patFlatEqAdj_eq]
    rw [List.all_eq_true, decide_eq_true_eq]
    have hkey : ∀ c < d - k0,
        (s6.mem (patLbl b n (2 * d - 1 - c) + ord u) =
          s6.mem (patLbl b n (2 * d - 1 - c) + ord (u + 1))) ↔
        (prefixSum (d - c) (S.frame.transform (P.getD (ord u) 0)) =
          prefixSum (d - c) (S.frame.transform (P.getD (ord (u + 1)) 0))) := by
      intro c hc
      have hl_lt : 2 * d - 1 - c < patNumFuncs d e := by omega
      have hu1 := hord_lt u (by omega); have hu2 := hord_lt (u + 1) hu
      rw [hs6_lbl_eq _ hl_lt _ hu1, hs6_lbl_eq _ hl_lt _ hu2,
        list_getD_eq_getElem'' P 0 hu1, list_getD_eq_getElem'' P 0 hu2]
      have hiff := (hs2_lbl_iff (2 * d - 1 - c) (hflen.symm ▸ hl_lt) _ hu1 _ hu2).1
      have hidx : 2 * d - 1 - c = d + (d - 1 - c) := by omega
      have hget : S.funcs[2 * d - 1 - c]'(hflen.symm ▸ hl_lt) =
          S.prefixFunc ⟨d - 1 - c, by omega⟩ := by
        simpa only [hidx] using S.funcs_getElem_prefix ⟨d - 1 - c, by omega⟩
      rw [hget, S.evalLinComb_prefixFunc, S.evalLinComb_prefixFunc,
        show d - 1 - c + 1 = d - c by omega] at hiff
      simpa only [patLbl_addr, patLblBase_addr] using hiff
    constructor
    · intro hall c hc
      have h1 := hall c (List.mem_range.mpr hc)
      rw [decide_eq_true_eq, hs6_kp c (by omega), hs6_ord u (by omega),
        hs6_ord (u + 1) hu] at h1
      exact (hkey c hc).mp h1
    · intro hall c hc; rw [List.mem_range] at hc
      rw [decide_eq_true_eq, hs6_kp c (by omega), hs6_ord u (by omega), hs6_ord (u + 1) hu]
      exact (hkey c hc).mpr (hall c hc)
  have hs8_inv : PatStateInv S P ord b s8 := by
    refine {
      fr_pos := by rw [hs8_def, hs7_fr]; simp only [patAllocSz_size]; omega
      fr_eq := by rw [hs8_def]; exact hs7_fr
      sorted := hsorted
      ord_mem := fun i hi ↦ by
        rw [hs8_def]; dsimp only
        rw [Function.update_of_ne (by simp only [e, n, patOrd_addr]; omega),
          hp7.2.1 _ (by simp only [e, n, patOrd_addr]; omega)]
        exact hs6_ord i hi
      lbl_lt := fun l hl p hp ↦ by
        have hle := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl
        have his_out : patIsHeavyBase b d e n ≤ patOut b d e n := by
          simp only [patIsHeavyBase_addr, patOut_addr]; omega
        rw [hs8_def]; dsimp only
        rw [Function.update_of_ne (by dsimp only [e, n] at hle his_out ⊢; omega),
          hp7.2.1 _ (by simp only [e, n, patIsHeavy_addr, patIsHeavyBase_addr] at hle ⊢; omega),
          hs6_lbl_eq l hl p hp]
        exact hs2_lbl_lt l (hflen.symm ▸ hl) p hp
      lbl_eq_iff := fun l hl p hp q hq ↦ by
        have hle := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl
        have his_out : patIsHeavyBase b d e n ≤ patOut b d e n := by
          simp only [patIsHeavyBase_addr, patOut_addr]; omega
        rw [hs8_def]; dsimp only
        rw [Function.update_of_ne (by dsimp only [e, n] at hle his_out ⊢; omega),
          Function.update_of_ne (by dsimp only [e, n] at hle his_out ⊢; omega),
          hp7.2.1 _ (by simp only [e, n, patIsHeavy_addr, patIsHeavyBase_addr] at hle ⊢; omega),
          hp7.2.1 _ (by simp only [e, n, patIsHeavy_addr, patIsHeavyBase_addr] at hle ⊢; omega),
          hs6_lbl_eq l hl p hp, hs6_lbl_eq l hl q hq]
        simpa only [patLbl_addr, patLblBase_addr] using
          (hs2_lbl_iff l (hflen.symm ▸ hl) p hp q hq).1
      isHeavy_mem := fun k0 hk0 p hp ↦ by
        have hih_end := patIsHeavy_end_le_flatEnd (b := b) (d := d) (e := e) (n := n) hk0
        have hfe_out : patFlatEnd b d e n ≤ patOut b d e n := by
          simp only [patFlatEnd_addr, patOut_addr]; omega
        rw [hs8_def]; dsimp only
        rw [Function.update_of_ne (by dsimp only [e, n] at hih_end hfe_out ⊢; omega)]
        obtain ⟨i, hi, rfl⟩ := hord_surj p hp
        have h1 := hih7 k0 (by omega) hk0 i hi
        dsimp only at h1
        rw [hs6_ord i hi] at h1
        rw [h1, isHeavyPt_eq_at_ord hsorted hi,
          flatEndFn_congr (hs6_adj k0 hk0) (n - i) i hi,
          flatStartFn_congr (hs6_adj k0 hk0) i hi]
        rw [isHeavyFlat_eq]
        simp only [decide_eq_true_eq]
        rw [flatEndOf_eq, flatStartOf_eq, flatThresh_eq_pow]
        dsimp only [n]
        have hsub : d - (k0 + 1) + 1 = d - k0 := by omega
        rw [hsub, Nat.add_sub_cancel]
    }
  have hn_not_lt : ¬ n < d + 1 := by omega
  have hst_all : s₀ = s8 := by
    dsimp only [s₀]; rw [patInitProg_eq]
    rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hn_s,
      StateTransitionSpec.clientState_bind, clientState_allocPat, clientResult_allocPat]
    dsimp only [b] at hs1_def ⊢
    simp only [hn_not_lt, ↓reduceIte, ← hs1_def]
    rw [StateTransitionSpec.clientState_bind, ← hs2_def, StateTransitionSpec.clientState_bind,
      hs3_eq, hroot_eq, StateTransitionSpec.clientState_bind, ← hs4_def,
      StateTransitionSpec.clientState_bind, ← hs5_def, StateTransitionSpec.clientState_bind,
      ← hs6_def, StateTransitionSpec.clientState_bind, ← hs7_def, clientState_bind_write,
      StateTransitionSpec.clientState_pure, ← hs8_def]
  have hres_all : c₀ = ⟨0, patOut b d e n, b, n, intRoot d n, 1, 1, 1, 0, 0⟩ := by
    dsimp only [c₀]; rw [patInitProg_eq]
    rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hn_s,
      StateTransitionSpec.clientResult_bind, clientState_allocPat, clientResult_allocPat]
    dsimp only [b] at hs1_def ⊢
    simp only [hn_not_lt, ↓reduceIte, ← hs1_def]
    rw [StateTransitionSpec.clientResult_bind, ← hs2_def, StateTransitionSpec.clientResult_bind,
      hs3_eq, hroot_eq, StateTransitionSpec.clientResult_bind, ← hs4_def,
      StateTransitionSpec.clientResult_bind, ← hs5_def, StateTransitionSpec.clientResult_bind,
      ← hs6_def, StateTransitionSpec.clientResult_bind, ← hs7_def, clientResult_bind_write,
      StateTransitionSpec.clientResult_pure]
  refine ⟨hsafe, ?_, hres_all, ⟨ord, by rw [hst_all]; exact hs8_inv⟩,
    by rw [hst_all]; exact hs8_wf, ?_⟩
  · rw [patInitProg_eq]
    refine validHistory_read_bind (by dsimp only [b] at hb_eq; rw [hb_eq]; omega) ?_
    rw [hn_s]
    refine validHistory_alloc_bind (hfit_al.of_le (by omega)) ?_
    dsimp only [b] at hs1_def ⊢
    simp only [hn_not_lt, ↓reduceIte, ← hs1_def]
    refine validHistory_bind_step hv2 ?_; rw [clientState_width, ← hs2_def]
    refine validHistory_bind_step hv3 ?_
    rw [clientState_width, clientResult_width, hs3_eq, hroot_eq]
    refine validHistory_bind_step hv4 ?_; rw [clientState_width, ← hs4_def]
    refine validHistory_bind_step hv5 ?_; rw [clientState_width, ← hs5_def]
    refine validHistory_bind_step hv6 ?_; rw [clientState_width, ← hs6_def]
    refine validHistory_bind_step hv7 ?_; rw [clientState_width, ← hs7_def]
    exact validHistory_write_bind (by rw [hs7_fr]; simp only [patOut_addr, patAllocSz_size]; omega)
      (fits_zero w) (validHistory_pure w _ _)
  · rw [patInitProg_eq]
    rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hn_s,
      memoryCost_bind', memoryCost_alloc, clientState_allocPat, clientResult_allocPat]
    dsimp only [b] at hs1_def ⊢
    simp only [hn_not_lt, ↓reduceIte, ← hs1_def]
    rw [memoryCost_bind', ← hs2_def, memoryCost_bind', hs3_eq, hroot_eq, memoryCost_bind',
      ← hs4_def, memoryCost_bind', ← hs5_def, memoryCost_bind', ← hs6_def, memoryCost_bind',
      ← hs7_def, memoryCost_bind', memoryCost_write, memoryCost_pure, Nat.add_zero]
    rw [hflen] at hc2
    dsimp only [e, n, b] at hc2 hc3 hc4 hc5 hc6 hc7 ⊢
    have htot := patInitProg_cost_arith hd2 hn S.maxLinCombLen_funcs_le
      (by omega : patAllocSz d S.extras.length P.length + 1 ≤
        patAllocSz d S.extras.length P.length + 1)
      hc2 hc3 hc4 hc5 hc6 hc7
    omega

/-! ### Multi-Stage `MemoryBatchRun` Induction (`Stages 1 .. d`) -/

private theorem pat_run_stages {w d : ℕ} (hd2 : 2 ≤ d) {Q : Finset (Fin d → ℚ)}
    (S : PatternSetup d Q) {P : List (Fin d → ℤ)} {ord : ℕ → ℕ} {b : ℕ}
    (hn : d + 1 ≤ P.length)
    (hfit : Fits w (b + patAllocSz d S.extras.length P.length + 40))
    (h2dn : Fits w (2 ^ d * P.length + 4)) :
    let e := S.extras.length
    let n := P.length
    let Bcost := ((35 * d + 12) * patCardOf d e + 2 * d + 16) * n + 3 * d * patCardOf d e + 2
    let Scost := (12 * d + 22) * n + 6 * d + 12
    ∀ rem, rem ≤ d → ∀ (s : Memory.State),
      PatStateInv S P ord b s →
      Memory.WellFormed w s →
      rem > 0 →
      let stage := d + 1 - rem
      let c : PatCursor :=
        ⟨0, patOut b d e n, b, n, intRoot d n, stage, flatThresh d n stage, 1, 0, 0⟩
      ∃ (batches : List (List ℕ)) (cost : ℕ),
        MemoryBatchRun (patStepProg d e S.extraAR) PatCursor.done PatCursor.outBuf
          (PatStepSafe d e) (fun _ _ ↦ 0) w c s batches cost (b + patAllocSz d e n) ∧
        cost ≤ rem * (Scost + 2 + (intRoot d n + 1) * (Bcost + 2)) ∧
        decodeEnumeratedSets (patCardOf d e) P batches =
          (List.range rem).flatMap (fun j ↦
            let k := stage + j
            ((List.range n).flatMap (fun i ↦
              heavyPairsFromRow ord (isHeavyRepOf S P ord k) (gEndOf S P ord k) i
                (flatEndOf S P ord k i))).flatMap (fun uw ↦
              decodedPairCopy S P ord k uw.1 uw.2)) := by
  intro e n Bcost Scost rem
  induction rem with
  | zero => intro _ _ _ _ h0; omega
  | succ rem ih =>
    intro hrem s hinv hwf _
    let stage := d + 1 - (rem + 1)
    have hst1 : 1 ≤ stage := by dsimp only [stage]; omega
    have hstd : stage ≤ d := by dsimp only [stage]; omega
    have hpow_fit : Fits w ((intRoot d n + 1) ^ (d - 1)) :=
      h2dn.of_le ((succ_intRoot_pow_pred_le d n (by omega)).trans (by dsimp only [n]; omega))
    have hr1_fit : Fits w (intRoot d n + 1) :=
      hpow_fit.of_le (le_self_pow₀ (Nat.succ_pos _) (by omega))
    have hcard_pos : 0 < patCardOf d e := by simp only [patCardOf_val]; omega
    -- Step 0 of this stage: `patStageSetupProg` (`needSetup = 1`)
    let cSetup : PatCursor :=
      ⟨0, patOut b d e n, b, n, intRoot d n, stage, flatThresh d n stage, 1, 0, 0⟩
    have hsafe_setup : PatStepSafe d e w cSetup s :=
      ⟨hd2, hn, hst1, hstd, rfl, hpow_fit, hr1_fit, hinv.lblsBounded, hfit,
        fun i hi ↦ by rw [hinv.ord_mem i hi]; exact hinv.sorted.1 i hi,
        fun i hi j hj heq ↦ by
          rw [hinv.ord_mem i hi, hinv.ord_mem j hj] at heq
          exact hinv.sorted.2.1 i hi j hj heq,
        Or.inl rfl⟩
    obtain ⟨hv_s, hres_s, hinv_s, harr_s, hwf_s, hgv_s, hout_s, hc_s⟩ :=
      patStageSetupProg_spec hd2 S cSetup hn hst1 hstd rfl rfl rfl hinv hwf hfit
    dsimp only [cSetup] at hres_s hinv_s harr_s hout_s hc_s
    let j0 := nextHeavyFn (isHeavyRepOf S P ord stage) n
      (n - flatEndOf S P ord stage 0) (flatEndOf S P ord stage 0)
    obtain ⟨sA, hsA_def⟩ : ∃ st : Memory.State,
        st = (Memory.spec 0).clientState s (patStageSetupProg d e cSetup) := ⟨_, rfl⟩
    rw [← hsA_def] at hinv_s harr_s hwf_s hgv_s hout_s
    have hfe0_le : flatEndOf S P ord stage 0 ≤ n :=
      (flatEndFn_spec (patFlatEqAdj S P ord (d - stage + 1)) n (n - 0) 0 (by omega)
        (Nat.le_succ _)).2.1
    have hj0_sp := nextHeavyFn_spec (isHeavyRepOf S P ord stage) n
      (n - flatEndOf S P ord stage 0) (flatEndOf S P ord stage 0) hfe0_le le_rfl
    -- Inner fuel induction running all batches of Stage `stage` and then continuing to `rem`
    have hinner : ∀ fuel idxI idxJ (u : Memory.State),
        idxI ≤ n → idxJ ≤ n →
        (idxJ < n → isHeavyRepOf S P ord stage idxJ = 1) →
        (∀ uw ∈ allHeavyPairsFrom ord (flatEndOf S P ord stage) (gEndOf S P ord stage)
          (isHeavyRepOf S P ord stage) n idxI idxJ, StagePairProps S P stage uw) →
        PatStateInv S P ord b u →
        PatStageArraysInv S P ord b stage u →
        Memory.WellFormed w u →
        (allHeavyPairsFrom ord (flatEndOf S P ord stage) (gEndOf S P ord stage)
          (isHeavyRepOf S P ord stage) n idxI idxJ).length ≤ fuel * n →
        let cB : PatCursor :=
          ⟨0, patOut b d e n, b, n, intRoot d n, stage, flatThresh d n stage, 0, idxI, idxJ⟩
        ∃ (batches : List (List ℕ)) (cost : ℕ),
          MemoryBatchRun (patStepProg d e S.extraAR) PatCursor.done PatCursor.outBuf
            (PatStepSafe d e) (fun _ _ ↦ 0) w cB u batches cost (b + patAllocSz d e n) ∧
          cost ≤ (fuel + 1) * (Bcost + 2) + rem * (Scost + 2 + (intRoot d n + 1) * (Bcost + 2)) ∧
          decodeEnumeratedSets (patCardOf d e) P batches =
            (allHeavyPairsFrom ord (flatEndOf S P ord stage) (gEndOf S P ord stage)
              (isHeavyRepOf S P ord stage) n idxI idxJ).flatMap (fun uw ↦
                decodedPairCopy S P ord stage uw.1 uw.2) ++
            (List.range rem).flatMap (fun j ↦
              let k := (stage + 1) + j
              ((List.range n).flatMap (fun i ↦
                heavyPairsFromRow ord (isHeavyRepOf S P ord k) (gEndOf S P ord k) i
                  (flatEndOf S P ord k i))).flatMap (fun uw ↦
                decodedPairCopy S P ord k uw.1 uw.2)) := by
      intro fuel
      induction fuel with
      | zero =>
        intro idxI idxJ u hi hj hj_rep hj_ge hu_inv hu_arr hu_wf hlen0
        let cB : PatCursor :=
          ⟨0, patOut b d e n, b, n, intRoot d n, stage, flatThresh d n stage, 0, idxI, idxJ⟩
        have hgv_u := mk_genHeavyPairsValid hst1 hstd hi hj hj_rep hu_inv hu_arr
        have hsafe_b : PatStepSafe d e w cB u :=
          ⟨hd2, hn, hst1, hstd, rfl, hpow_fit, hr1_fit, hu_inv.lblsBounded, hfit,
            fun i hi' ↦ by rw [hu_inv.ord_mem i hi']; exact hu_inv.sorted.1 i hi',
            fun i hi' j hj' heq ↦ by
              rw [hu_inv.ord_mem i hi', hu_inv.ord_mem j hj'] at heq
              exact hu_inv.sorted.2.1 i hi' j hj' heq,
            Or.inr ⟨isHeavyRepOf S P ord stage, hgv_u⟩⟩
        obtain ⟨hv_b, hres_b, hinv_b, _, hwf_b, hni_le, _, _, _, hq_le, hterm, hpairs_b,
          hdvd_b, hdec_b, hc_b⟩ :=
          patBatchProg_spec hd2 S cB hst1 hstd rfl rfl hi hj hj_rep hj_ge hu_inv hu_arr
            hu_wf hfit
        dsimp only [cB] at hres_b hinv_b hni_le hq_le hterm hpairs_b hdvd_b hdec_b hc_b
        have hnil : allHeavyPairsFrom ord (flatEndOf S P ord stage) (gEndOf S P ord stage)
            (isHeavyRepOf S P ord stage) n idxI idxJ = [] :=
          List.eq_nil_of_length_eq_zero (by simpa using hlen0)
        let gpA : GenHeavyPairsArgs :=
          ⟨patOrd b n, patFlatEnd b d e n, patGEnd b d e n, patNextHeavy b d e n,
           patQU b d e n, patQW b d e n, n, n, idxI, idxJ⟩
        have hni_eq : ((Memory.spec 0).clientResult u (genHeavyPairsProg gpA)).1 = n := by
          rcases hterm with h | hq_n
          · exact h
          · exfalso
            have h1 := congrArg List.length hpairs_b
            rw [hnil, List.length_nil, List.length_append, List.length_ofFn, hq_n] at h1
            omega
        have hstep_eq : patStepProg d e S.extraAR cB = patBatchProg d e S.extraAR cB :=
          patStepProg_batch d e S.extraAR (by dsimp only [cB]; omega)
        have hnot_lt : ¬ ((Memory.spec 0).clientResult u (genHeavyPairsProg gpA)).1 < n := by
          rw [hni_eq]; exact lt_irrefl _
        obtain ⟨u', hu'_def⟩ : ∃ st : Memory.State,
            st = (Memory.spec 0).clientState u (patBatchProg d e S.extraAR cB) := ⟨_, rfl⟩
        rw [← hu'_def] at hinv_b hwf_b hdvd_b hdec_b
        have hrem_zero : allHeavyPairsFrom ord (flatEndOf S P ord stage) (gEndOf S P ord stage)
            (isHeavyRepOf S P ord stage) n
            ((Memory.spec 0).clientResult u (genHeavyPairsProg gpA)).1
            ((Memory.spec 0).clientResult u (genHeavyPairsProg gpA)).2.1 = [] := by
          rw [hni_eq, allHeavyPairsFrom_eq_nil_of_ge le_rfl]
        rw [hrem_zero, List.append_nil] at hpairs_b
        by_cases hrem0 : rem = 0
        · subst hrem0
          have hstd_eq : ¬ stage < d := by dsimp only [stage]; omega
          have hc'_eq : (Memory.spec 0).clientResult u (patStepProg d e S.extraAR cB) =
              ⟨1, patOut b d e n, b, n, intRoot d n, stage, flatThresh d n stage, 0,
                ((Memory.spec 0).clientResult u (genHeavyPairsProg gpA)).1,
                ((Memory.spec 0).clientResult u (genHeavyPairsProg gpA)).2.1⟩ := by
            rw [hstep_eq, hres_b]; dsimp only [gpA, e, n] at hnot_lt ⊢
            simp only [hnot_lt, hstd_eq, ↓reduceIte]
          let outB := outputList u'.mem (patOut b d e n)
          refine ⟨[outB], memoryCost (patBatchProg d e S.extraAR cB) u + 0 + 1 + 0, ?_, ?_, ?_⟩
          · have hstep := MemoryBatchRun.step (stepProg := patStepProg d e S.extraAR)
              (doneOf := PatCursor.done) (outBufOf := PatCursor.outBuf)
              (safeStep := PatStepSafe d e) (workStep := fun _ _ ↦ 0) (w := w) (c := cB) (s := u)
              rfl hsafe_b (by rw [hstep_eq]; exact hv_b)
              (.done (by rw [hc'_eq]; exact Nat.one_ne_zero))
            rw [hc'_eq, hstep_eq, ← hu'_def, hinv_b.fr_eq, max_self] at hstep
            exact hstep
          · simp only [Nat.zero_add, one_mul, Nat.zero_mul, Nat.add_zero]
            dsimp only [cB, Bcost, e, n] at hc_b ⊢; omega
          · rw [decodeEnumeratedSets_cons hcard_pos P hdvd_b, decodeEnumeratedSets_nil,
              List.append_nil, hdec_b, ← hpairs_b, List.range_zero, List.flatMap_nil,
              List.append_nil]
        · have hst_lt : stage < d := by dsimp only [stage]; omega
          have hth_nxt : flatThresh d n stage * (intRoot d n + 1) =
              flatThresh d n (stage + 1) := by
            rw [flatThresh_succ d n stage hst1, Nat.mul_comm]
          have hstage_eq : d + 1 - rem = stage + 1 := by dsimp only [stage]; omega
          have hc'_eq : (Memory.spec 0).clientResult u (patStepProg d e S.extraAR cB) =
              ⟨0, patOut b d e n, b, n, intRoot d n, d + 1 - rem, flatThresh d n (d + 1 - rem),
                1, 0, 0⟩ := by
            rw [hstep_eq, hres_b]; dsimp only [gpA, e, n] at hnot_lt hth_nxt ⊢
            simp only [hnot_lt, hst_lt, ↓reduceIte, hth_nxt, hstage_eq]
          obtain ⟨batchesRest, costRest, hrunRest, hcostRest, hdecRest⟩ :=
            ih (by omega) u' hinv_b hwf_b (by omega)
          let outB := outputList u'.mem (patOut b d e n)
          refine ⟨outB :: batchesRest,
            memoryCost (patBatchProg d e S.extraAR cB) u + 0 + 1 + costRest, ?_, ?_, ?_⟩
          · have hstep := MemoryBatchRun.step (stepProg := patStepProg d e S.extraAR)
              (doneOf := PatCursor.done) (outBufOf := PatCursor.outBuf)
              (safeStep := PatStepSafe d e) (workStep := fun _ _ ↦ 0) (w := w) (c := cB) (s := u)
              rfl hsafe_b (by rw [hstep_eq]; exact hv_b)
              (by rw [hc'_eq, hstep_eq, ← hu'_def]; exact hrunRest)
            rw [hc'_eq, hstep_eq, ← hu'_def, hinv_b.fr_eq, max_self] at hstep
            exact hstep
          · simp only [Nat.zero_add, one_mul]
            dsimp only [cB, Bcost, Scost, e, n] at hc_b hcostRest ⊢; omega
          · rw [decodeEnumeratedSets_cons hcard_pos P hdvd_b, hdec_b, ← hpairs_b, hdecRest,
              hstage_eq]
      | succ fuel ih_f =>
        intro idxI idxJ u hi hj hj_rep hj_ge hu_inv hu_arr hu_wf hlen
        let cB : PatCursor :=
          ⟨0, patOut b d e n, b, n, intRoot d n, stage, flatThresh d n stage, 0, idxI, idxJ⟩
        have hgv_u := mk_genHeavyPairsValid hst1 hstd hi hj hj_rep hu_inv hu_arr
        have hsafe_b : PatStepSafe d e w cB u :=
          ⟨hd2, hn, hst1, hstd, rfl, hpow_fit, hr1_fit, hu_inv.lblsBounded, hfit,
            fun i hi' ↦ by rw [hu_inv.ord_mem i hi']; exact hu_inv.sorted.1 i hi',
            fun i hi' j hj' heq ↦ by
              rw [hu_inv.ord_mem i hi', hu_inv.ord_mem j hj'] at heq
              exact hu_inv.sorted.2.1 i hi' j hj' heq,
            Or.inr ⟨isHeavyRepOf S P ord stage, hgv_u⟩⟩
        obtain ⟨hv_b, hres_b, hinv_b, harr_b, hwf_b, hni_le, hnj_le, hnj_rep, hni_ge, hq_le,
          hterm, hpairs_b, hdvd_b, hdec_b, hc_b⟩ :=
          patBatchProg_spec hd2 S cB hst1 hstd rfl rfl hi hj hj_rep hj_ge hu_inv hu_arr
            hu_wf hfit
        dsimp only [cB] at hres_b hinv_b harr_b hni_le hnj_le hnj_rep hni_ge hq_le
        dsimp only [cB] at hterm hpairs_b hdvd_b hdec_b hc_b
        have hstep_eq : patStepProg d e S.extraAR cB = patBatchProg d e S.extraAR cB :=
          patStepProg_batch d e S.extraAR (by dsimp only [cB]; omega)
        obtain ⟨u', hu'_def⟩ : ∃ st : Memory.State,
            st = (Memory.spec 0).clientState u (patBatchProg d e S.extraAR cB) := ⟨_, rfl⟩
        rw [← hu'_def] at hinv_b harr_b hwf_b hdvd_b hdec_b
        let gpA : GenHeavyPairsArgs :=
          ⟨patOrd b n, patFlatEnd b d e n, patGEnd b d e n, patNextHeavy b d e n,
           patQU b d e n, patQW b d e n, n, n, idxI, idxJ⟩
        let gen := (Memory.spec 0).clientResult u (genHeavyPairsProg gpA)
        by_cases hni_lt : gen.1 < n
        · have hq_eq : gen.2.2 = n := by
            rcases hterm with h | h
            · exfalso; dsimp only [gpA, gen] at hni_lt; rw [h] at hni_lt; exact lt_irrefl _ hni_lt
            · exact h
          have hrem_len : (allHeavyPairsFrom ord (flatEndOf S P ord stage) (gEndOf S P ord stage)
              (isHeavyRepOf S P ord stage) n gen.1 gen.2.1).length ≤ fuel * n := by
            have h1 := congrArg List.length hpairs_b
            rw [List.length_append, List.length_ofFn] at h1
            have h2 : (fuel + 1) * n = fuel * n + n := by ring
            dsimp only [gpA, gen, e, n] at hq_eq h1 h2 hlen ⊢; rw [hq_eq] at h1; omega
          obtain ⟨batchesRest, costRest, hrunRest, hcostRest, hdecRest⟩ :=
            ih_f gen.1 gen.2.1 u' hni_le hnj_le hnj_rep hni_ge hinv_b harr_b hwf_b hrem_len
          have hc'_eq : (Memory.spec 0).clientResult u (patStepProg d e S.extraAR cB) =
              ⟨0, patOut b d e n, b, n, intRoot d n, stage, flatThresh d n stage, 0,
                gen.1, gen.2.1⟩ := by
            rw [hstep_eq, hres_b]; dsimp only [gpA, gen, e, n] at hni_lt ⊢
            simp only [hni_lt, ↓reduceIte]
          let outB := outputList u'.mem (patOut b d e n)
          refine ⟨outB :: batchesRest,
            memoryCost (patBatchProg d e S.extraAR cB) u + 0 + 1 + costRest, ?_, ?_, ?_⟩
          · have hstep := MemoryBatchRun.step (stepProg := patStepProg d e S.extraAR)
              (doneOf := PatCursor.done) (outBufOf := PatCursor.outBuf)
              (safeStep := PatStepSafe d e) (workStep := fun _ _ ↦ 0) (w := w) (c := cB) (s := u)
              rfl hsafe_b (by rw [hstep_eq]; exact hv_b)
              (by rw [hc'_eq, hstep_eq, ← hu'_def]; exact hrunRest)
            rw [hc'_eq, hstep_eq, ← hu'_def, hinv_b.fr_eq, max_self] at hstep
            exact hstep
          · have hmul : (fuel + 1 + 1) * (Bcost + 2) = (fuel + 1) * (Bcost + 2) + (Bcost + 2) := by
              ring
            dsimp only [cB, Bcost, Scost, e, n] at hc_b hcostRest hmul ⊢; omega
          · rw [decodeEnumeratedSets_cons hcard_pos P hdvd_b, hdec_b, hdecRest, ← List.append_assoc,
              ← List.flatMap_append, ← hpairs_b]
        · have hni_eq : gen.1 = n := by dsimp only [gpA, gen, e, n] at hni_lt hni_le ⊢; omega
          have hrem_zero : allHeavyPairsFrom ord (flatEndOf S P ord stage) (gEndOf S P ord stage)
              (isHeavyRepOf S P ord stage) n gen.1 gen.2.1 = [] := by
            rw [hni_eq, allHeavyPairsFrom_eq_nil_of_ge le_rfl]
          rw [hrem_zero, List.append_nil] at hpairs_b
          by_cases hrem0 : rem = 0
          · subst hrem0
            have hstd_eq : ¬ stage < d := by dsimp only [stage]; omega
            have hc'_eq : (Memory.spec 0).clientResult u (patStepProg d e S.extraAR cB) =
                ⟨1, patOut b d e n, b, n, intRoot d n, stage, flatThresh d n stage, 0,
                  gen.1, gen.2.1⟩ := by
              rw [hstep_eq, hres_b]; dsimp only [gpA, gen, e, n] at hni_lt ⊢
              simp only [hni_lt, hstd_eq, ↓reduceIte]
            let outB := outputList u'.mem (patOut b d e n)
            refine ⟨[outB], memoryCost (patBatchProg d e S.extraAR cB) u + 0 + 1 + 0, ?_, ?_, ?_⟩
            · have hstep := MemoryBatchRun.step (stepProg := patStepProg d e S.extraAR)
                (doneOf := PatCursor.done) (outBufOf := PatCursor.outBuf)
                (safeStep := PatStepSafe d e) (workStep := fun _ _ ↦ 0) (w := w) (c := cB) (s := u)
                rfl hsafe_b (by rw [hstep_eq]; exact hv_b)
                (.done (by rw [hc'_eq]; exact Nat.one_ne_zero))
              rw [hc'_eq, hstep_eq, ← hu'_def, hinv_b.fr_eq, max_self] at hstep
              exact hstep
            · have : 1 * (Bcost + 2) ≤ (fuel + 1 + 1) * (Bcost + 2) :=
                Nat.mul_le_mul_right _ (by omega)
              simp only [Nat.zero_mul, Nat.add_zero] at *
              dsimp only [cB, Bcost, e, n] at hc_b this ⊢; omega
            · rw [decodeEnumeratedSets_cons hcard_pos P hdvd_b, decodeEnumeratedSets_nil,
                List.append_nil, hdec_b, ← hpairs_b, List.range_zero, List.flatMap_nil,
                List.append_nil]
          · have hst_lt : stage < d := by dsimp only [stage]; omega
            have hth_nxt : flatThresh d n stage * (intRoot d n + 1) =
                flatThresh d n (stage + 1) := by
              rw [flatThresh_succ d n stage hst1, Nat.mul_comm]
            have hstage_eq : d + 1 - rem = stage + 1 := by dsimp only [stage]; omega
            have hc'_eq : (Memory.spec 0).clientResult u (patStepProg d e S.extraAR cB) =
                ⟨0, patOut b d e n, b, n, intRoot d n, d + 1 - rem, flatThresh d n (d + 1 - rem),
                  1, 0, 0⟩ := by
              rw [hstep_eq, hres_b]; dsimp only [gpA, gen, e, n] at hni_lt hth_nxt ⊢
              simp only [hni_lt, hst_lt, ↓reduceIte, hth_nxt, hstage_eq]
            obtain ⟨batchesRest, costRest, hrunRest, hcostRest, hdecRest⟩ :=
              ih (by omega) u' hinv_b hwf_b (by omega)
            let outB := outputList u'.mem (patOut b d e n)
            refine ⟨outB :: batchesRest,
              memoryCost (patBatchProg d e S.extraAR cB) u + 0 + 1 + costRest, ?_, ?_, ?_⟩
            · have hstep := MemoryBatchRun.step (stepProg := patStepProg d e S.extraAR)
                (doneOf := PatCursor.done) (outBufOf := PatCursor.outBuf)
                (safeStep := PatStepSafe d e) (workStep := fun _ _ ↦ 0) (w := w) (c := cB) (s := u)
                rfl hsafe_b (by rw [hstep_eq]; exact hv_b)
                (by rw [hc'_eq, hstep_eq, ← hu'_def]; exact hrunRest)
              rw [hc'_eq, hstep_eq, ← hu'_def, hinv_b.fr_eq, max_self] at hstep
              exact hstep
            · have : 1 * (Bcost + 2) ≤ (fuel + 1 + 1) * (Bcost + 2) :=
                Nat.mul_le_mul_right _ (by omega)
              dsimp only [cB, Bcost, Scost, e, n] at hc_b hcostRest this ⊢; omega
            · rw [decodeEnumeratedSets_cons hcard_pos P hdvd_b, hdec_b, ← hpairs_b, hdecRest,
                hstage_eq]
    -- Connect setup step to `hinner` at `(0, j0)` with `fuel = intRoot d n`
    have hall0 : allHeavyPairsFrom ord (flatEndOf S P ord stage) (gEndOf S P ord stage)
        (isHeavyRepOf S P ord stage) n 0 j0 =
        (List.range n).flatMap (fun i ↦
          heavyPairsFromRow ord (isHeavyRepOf S P ord stage) (gEndOf S P ord stage) i
            (flatEndOf S P ord stage i)) := by
      have h1 := allHeavyPairsFrom_zero (ord := ord) (flatEnd := flatEndOf S P ord stage)
        (gEnd := gEndOf S P ord stage) (isRep := isHeavyRepOf S P ord stage) (n := n)
        (fun _ ↦ hfe0_le)
      have hn_pos : 0 < n := by omega
      simpa only [hn_pos, ↓reduceIte, j0] using h1
    have hlen_stage : (allHeavyPairsFrom ord (flatEndOf S P ord stage) (gEndOf S P ord stage)
        (isHeavyRepOf S P ord stage) n 0 j0).length ≤ intRoot d n * n := by
      rw [hall0, Nat.mul_comm]
      exact stageK_heavyPairs_length_le hinv.sorted hst1 hstd
    obtain ⟨batchesRest, costRest, hrunRest, hcostRest, hdecRest⟩ :=
      hinner (intRoot d n) 0 j0 sA (Nat.zero_le _) hj0_sp.2.1 hj0_sp.2.2.1
        (fun _ huw ↦ allHeavyPairsFrom_mem_stage_props hinv.sorted hst1 hstd (fun _ ↦ hj0_sp.1) huw)
        hinv_s harr_s hwf_s hlen_stage
    have hstep_setup : patStepProg d e S.extraAR cSetup = patStageSetupProg d e cSetup :=
      patStepProg_setup d e S.extraAR rfl
    refine ⟨[] :: batchesRest, memoryCost (patStageSetupProg d e cSetup) s + 0 + 1 + costRest,
      ?_, ?_, ?_⟩
    · have hstep_run := MemoryBatchRun.step (stepProg := patStepProg d e S.extraAR)
        (doneOf := PatCursor.done) (outBufOf := PatCursor.outBuf)
        (safeStep := PatStepSafe d e) (workStep := fun _ _ ↦ 0) (w := w) (c := cSetup) (s := s)
        rfl hsafe_setup (by rw [hstep_setup]; exact hv_s)
        (by rw [hstep_setup, hres_s, ← hsA_def]; exact hrunRest)
      rw [hstep_setup, hres_s, ← hsA_def, hout_s, hinv_s.fr_eq, max_self] at hstep_run
      exact hstep_run
    · have hmul : (rem + 1) * (Scost + 2 + (intRoot d n + 1) * (Bcost + 2)) =
          rem * (Scost + 2 + (intRoot d n + 1) * (Bcost + 2)) +
          (Scost + 2 + (intRoot d n + 1) * (Bcost + 2)) := by ring
      dsimp only [cSetup, Bcost, Scost, e, n] at hc_s hcostRest hmul ⊢; omega
    · rw [decodeEnumeratedSets_cons hcard_pos P (by simp), chunkList_nil, List.map_nil,
        List.nil_append, hdecRest, hall0, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map, Nat.add_zero]
      congr 1
      apply List.flatMap_congr; intro j _
      dsimp only
      rw [show stage + (j + 1) = stage + 1 + j by omega]

/-! ### Headline Theorems: Theorem 3.2 (Intro Theorem 2) and Proposition 3.1 -/

/-- **Theorem 3.2 (`d ≥ 2` case; `main.tex:99–101, 294–296`)**: For every full-dimensional finite
rational pattern `Q ⊂ ℝ ^ d` (`d ≥ 2`), there exists a deterministic Word-RAM
`StreamingEnumerator` that enumerates every positively scaled copy of `Q` in any distinct
`n`-point integer set `P ⊂ ℤ ^ d` with zero duplicates in `O_Q(n · intRoot d n + 1)` time and
`O_Q(n)` space. -/
theorem theorem_scaled_copies_d2
    {d : ℕ} (hd2 : 2 ≤ d)
    (Q : Finset (Fin d → ℚ))
    (hQ : IsFullDimensional (embedRatSet Q)) :
    ∃ (r Cw Ctime Cspace : ℕ) (E : StreamingEnumerator r),
      ∀ (P : List (Fin d → ℤ)) (w : ℕ),
        P.Nodup →
        Fits w (Cw * (P.length + maxCoordMag P + 1)) →
        ∃ batches : List (List ℕ),
          E.RunsWithin w (encodePoints P) batches
            (Ctime * (P.length * intRoot d P.length + 1))
            (Cspace * (P.length + 1)) ∧
          (decodeEnumeratedSets Q.card P batches).Nodup ∧
          (decodeEnumeratedSets Q.card P batches).toFinset =
            scaledCopiesIn (embedRatSet Q) (embedIntSet P.toFinset) := by
  classical
  obtain ⟨S⟩ := exists_patternSetup hd2 hQ
  let e := S.extras.length
  have hcard_eq : patCardOf d e = Q.card := S.patCard_eq_card
  obtain ⟨r, C, E, hE⟩ := StreamingEnumerator.ofRealizesBounded
    (hl := by rw [patCursor_width]; omega)
    (cursorEnc := WordEncoding.encode (α := PatCursor))
    (doneOf := PatCursor.done) (outBufOf := PatCursor.outBuf)
    patCursor_encode_zero patCursor_encode_one
    (patInitProg_realizesBounded d e S.funcs)
    (patStepProg_realizesBounded d e S.extraAR (by rw [S.extraAR_length]) S.extraAR_valid)
  let Cw : ℕ :=
    2 * patNumFuncs d e + 2 * patCardOf d e + 2 * d + 2 ^ d + 2 * maxLinCombMag S.funcs + 80
  let Cinit : ℕ := patNumFuncs d e * (20 * d + 24) + 3 * patCardOf d e + 24 * d + 50
  let Cloop : ℕ :=
    d * (12 * d + 22 + 6 * d + 14 +
      2 * ((35 * d + 12) * patCardOf d e + 2 * d + 16 + 3 * d * patCardOf d e + 4))
  let Ctime : ℕ := C * (Cinit + Cloop + 200)
  let Cspace : ℕ := 2 * patNumFuncs d e + 2 * patCardOf d e + 2 * d + 50
  refine ⟨r, Cw, Ctime, Cspace, E, fun P w hnd hfit ↦ ?_⟩
  let n := P.length
  let words := encodePoints P
  let s := Memory.State.init words
  let b := s.frontier
  have hn_s : s.mem 1 = n := mem_init_encodePoints_len P
  have hb_eq : b = n * d + 2 := frontier_init_encodePoints P
  have h2d_ge : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have halloc_le : b + patAllocSz d e n + 40 ≤ Cw * (n + maxCoordMag P + 1) := by
    rw [hb_eq]; simp only [patAllocSz_size, Cw]
    have h1 : n * d = d * n := Nat.mul_comm n d
    have h2 : patNumFuncs d e * (2 * n) = 2 * patNumFuncs d e * n := by ring
    have h2b : patCardOf d e * n + patCardOf d e * n = 2 * patCardOf d e * n := by ring
    have h2c : d * n + d * n = 2 * d * n := by ring
    have h3 : (2 * patNumFuncs d e + 2 * patCardOf d e + 2 * d + 2 ^ d +
        2 * maxLinCombMag S.funcs + 80) * (n + maxCoordMag P + 1) =
        2 * patNumFuncs d e * n + 2 * patNumFuncs d e * maxCoordMag P + 2 * patNumFuncs d e +
        2 * patCardOf d e * n + 2 * patCardOf d e * maxCoordMag P + 2 * patCardOf d e +
        2 * d * n + 2 * d * maxCoordMag P + 2 * d +
        2 ^ d * n + 2 ^ d * maxCoordMag P + 2 ^ d +
        2 * maxLinCombMag S.funcs * n + 2 * maxLinCombMag S.funcs * maxCoordMag P +
        2 * maxLinCombMag S.funcs + 80 * n + 80 * maxCoordMag P + 80 := by ring
    dsimp only [e, n] at h1 h2 h2b h2c h3 ⊢; omega
  have hfit_a : Fits w (b + patAllocSz d e n + 40) :=
    hfit.of_le (by dsimp only [n] at halloc_le ⊢; exact halloc_le)
  have hlen_fit : Fits w (words.length + 1) := by
    rw [encodePoints_length]
    exact hfit_a.of_le (by rw [hb_eq]; simp only [n, patAllocSz_size]; omega)
  have hin_fit : InputFits w words :=
    inputFits_encodePoints P
      (hfit_a.of_le (by rw [hb_eq]; simp only [n, patAllocSz_size]; omega))
      (hfit_a.of_le (by simp only [n, patAllocSz_size]; omega))
      (hfit.of_le (by
        have h1 : 2 ≤ Cw := by dsimp only [Cw]; omega
        have := Nat.mul_le_mul_right (P.length + maxCoordMag P + 1) h1
        omega))
  have h2dn : Fits w (2 ^ d * n + 4) := hfit.of_le (by
    have h1 : 2 ^ d + 4 ≤ Cw := by dsimp only [Cw]; omega
    have h2 := Nat.mul_le_mul_right (n + maxCoordMag P + 1) h1
    have h3 : (2 ^ d + 4) * (n + maxCoordMag P + 1) =
        2 ^ d * n + 2 ^ d * maxCoordMag P + 2 ^ d + 4 * n + 4 * maxCoordMag P + 4 := by ring
    dsimp only [n] at h2 h3 ⊢; omega)
  have hMF : Fits w (2 * (maxLinCombMag S.funcs * (maxCoordMag P + 1)) + 4) := hfit.of_le (by
    have h1 : 2 * maxLinCombMag S.funcs + 4 ≤ Cw := by dsimp only [Cw]; omega
    have h2 := Nat.mul_le_mul_right (n + maxCoordMag P + 1) h1
    have h3 : (2 * maxLinCombMag S.funcs + 4) * (n + maxCoordMag P + 1) =
        2 * maxLinCombMag S.funcs * n + 2 * (maxLinCombMag S.funcs * (maxCoordMag P + 1)) +
        4 * n + 4 * maxCoordMag P + 4 := by ring
    dsimp only [n] at h2 h3 ⊢; omega)
  have hpeak_le : b + patAllocSz d e n ≤ Cspace * (n + 1) := by
    rw [hb_eq]; simp only [patAllocSz_size, Cspace]
    have h1 : n * d = d * n := Nat.mul_comm n d
    have h2 : patNumFuncs d e * (2 * n) = 2 * patNumFuncs d e * n := by ring
    have h2b : patCardOf d e * n + patCardOf d e * n = 2 * patCardOf d e * n := by ring
    have h2c : d * n + d * n = 2 * d * n := by ring
    have h3 : (2 * patNumFuncs d e + 2 * patCardOf d e + 2 * d + 50) * (n + 1) =
        2 * patNumFuncs d e * n + 2 * patNumFuncs d e +
        2 * patCardOf d e * n + 2 * patCardOf d e +
        2 * d * n + 2 * d + 50 * n + 50 := by ring
    dsimp only [e, n] at h1 h2 h2b h2c h3 ⊢; omega
  by_cases hn_lt : n < d + 1
  · -- Small-`n` case (`n < d + 1`): 0 scaled copies possible, `patInitProg` returns `done = 1`
    have hin_coord : ∀ p (hp : p < n), ∀ j (hj : j < d),
        s.mem (2 + d * p + j) = Signed.encode ((P[p]'hp) ⟨j, hj⟩) := fun p hp j hj ↦ by
      have hidx : 2 + d * p + j = 2 + (p * d + j) := by ring
      rw [hidx]; exact mem_init_encodePoints_coord P hp hj
    have hsafe : PatInitSafe d e S.funcs w () s := by
      refine ⟨hd2, S.funcs_length, S.funcs_idx_lt,
        by rw [hn_s]; dsimp only [b] at hb_eq; rw [hb_eq, Nat.mul_comm]; omega,
        by rw [hn_s]; exact hfit_a, by rw [hn_s]; exact h2dn, maxCoordMag P, hMF, ?_⟩
      rw [hn_s]; intro a ha1 ha2
      let p := (a - 2) / d; let j := (a - 2) % d
      have hj : j < d := Nat.mod_lt _ (by omega)
      have hp : p < n := Nat.div_lt_of_lt_mul (by omega)
      have ha_eq : a = 2 + d * p + j := by
        have := Nat.div_add_mod (a - 2) d; dsimp only [p, j]; omega
      rw [ha_eq, hin_coord p hp j hj]
      exact ⟨signed_encode_ne_one' _, by
        rw [signed_encode_div_two']
        exact natAbs_coord_le_maxCoordMag (List.getElem_mem hp) ⟨j, hj⟩⟩
    have hval : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (patInitProg d e S.funcs ())) := by
      rw [patInitProg_eq]
      refine validHistory_read_bind (by dsimp only [b] at hb_eq; rw [hb_eq]; omega) ?_; rw [hn_s]
      refine validHistory_alloc_bind (hfit_a.of_le (by omega)) ?_
      simp only [hn_lt, ↓reduceIte]
      exact validHistory_write_bind (by simp only [patOut_addr, patAllocSz_size]; omega)
        (fits_zero w) (validHistory_pure w _ _)
    have hres0 : (Memory.spec 0).clientResult s (patInitProg d e S.funcs ()) =
        ⟨1, patOut b d e n, b, n, 0, 1, 1, 1, 0, 0⟩ := by
      rw [patInitProg_eq]
      rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hn_s,
        StateTransitionSpec.clientResult_bind, clientState_allocPat, clientResult_allocPat]
      simp only [hn_lt, ↓reduceIte]
      rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
    have hfr0 : ((Memory.spec 0).clientState s (patInitProg d e S.funcs ())).frontier =
        b + patAllocSz d e n := by
      rw [patInitProg_eq]
      rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hn_s,
        StateTransitionSpec.clientState_bind, clientState_allocPat, clientResult_allocPat]
      simp only [hn_lt, ↓reduceIte]
      rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
    have hcost0 : memoryCost (patInitProg d e S.funcs ()) s ≤ patAllocSz d e n + 4 := by
      rw [patInitProg_eq]
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hn_s,
        memoryCost_bind', memoryCost_alloc, clientState_allocPat, clientResult_allocPat]
      simp only [hn_lt, ↓reduceIte, memoryCost_bind', memoryCost_write, memoryCost_pure]
      omega
    have hrun : MemoryBatchRun (patStepProg d e S.extraAR) PatCursor.done PatCursor.outBuf
        (PatStepSafe d e) (fun _ _ ↦ 0) w
        ((Memory.spec 0).clientResult s (patInitProg d e S.funcs ()))
        ((Memory.spec 0).clientState s (patInitProg d e S.funcs ()))
        [] 0 (b + patAllocSz d e n) := by
      rw [← hfr0]; exact .done (by rw [hres0]; exact Nat.one_ne_zero)
    have hRW := hE w words [] 0 (b + patAllocSz d e n) hlen_fit hin_fit hsafe hval hrun
    refine ⟨[], StreamingEnumerator.RunsWithin.mono hRW ?_ (by rw [hfr0, max_self]; exact hpeak_le),
      by rw [decodeEnumeratedSets_nil]; exact List.nodup_nil, ?_⟩
    · have halloc_sm : patAllocSz d e n + 6 ≤ (Cinit + Cloop + 200) * (n * intRoot d n + 1) := by
        have hn_le_d : n ≤ d := by omega
        have h1 : patNumFuncs d e * (2 * n) ≤ patNumFuncs d e * (2 * d) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : patCardOf d e * n ≤ patCardOf d e * d := Nat.mul_le_mul_left _ hn_le_d
        have h3 : d * n ≤ d * d := Nat.mul_le_mul_left d hn_le_d
        have h4 : d * d ≤ patNumFuncs d e * d :=
          Nat.mul_le_mul_right d (by have := two_mul_le_patNumFuncs d e; omega)
        have h5 : 2 * (patCardOf d e * d) ≤ Cloop := by
          dsimp only [Cloop]
          have h5a : d * (2 * (3 * d * patCardOf d e)) ≤ Cloop := by
            apply Nat.mul_le_mul_left d; omega
          have h5b : 2 * (patCardOf d e * d) ≤ d * (2 * (3 * d * patCardOf d e)) := by
            have : 2 ≤ 6 * d := by omega
            have := Nat.mul_le_mul_left (patCardOf d e * d) this; linarith
          omega
        have h6 : 16 * n ≤ 16 * d := by omega
        have h7 : Cinit + Cloop + 200 ≤ (Cinit + Cloop + 200) * (n * intRoot d n + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have h8 : patNumFuncs d e * (20 * d + 24) =
            20 * (patNumFuncs d e * d) + 24 * patNumFuncs d e := by ring
        have h9 : patNumFuncs d e * (2 * d) = 2 * (patNumFuncs d e * d) := by ring
        simp only [patAllocSz_size, Cinit] at h7 ⊢
        omega
      calc C * (memoryCost (patInitProg d e S.funcs ()) s + 0 + 1 + 0 + 1)
          ≤ C * ((Cinit + Cloop + 200) * (n * intRoot d n + 1)) :=
            Nat.mul_le_mul_left C (by omega)
        _ = Ctime * (n * intRoot d n + 1) := by dsimp only [Ctime]; ring
    · rw [decodeEnumeratedSets_nil, List.toFinset_nil]
      ext X
      simp only [Finset.notMem_empty, false_iff, mem_scaledCopiesIn_iff]
      rintro ⟨hsub, lam, t, hlam, rfl⟩
      have hcardX : ((embedRatSet Q).image (fun q ↦ lam • q + t)).card = Q.card := by
        rw [Finset.card_image_of_injective]
        · exact card_embedRatSet Q
        · intro a b hab
          exact smul_right_injective (EuclideanSpace ℝ (Fin d)) hlam.ne' (add_right_cancel hab)
      have hle_P : Q.card ≤ n := by
        calc Q.card = ((embedRatSet Q).image (fun q ↦ lam • q + t)).card := hcardX.symm
          _ ≤ (embedIntSet P.toFinset).card := Finset.card_le_card hsub
          _ = P.toFinset.card := card_embedIntSet P.toFinset
          _ ≤ n := List.toFinset_card_le P
      have : d + 1 ≤ Q.card := by rw [← hcard_eq]; simp only [patCardOf_val]; omega
      omega
  · -- Main case (`d + 1 ≤ n`)
    have hn : d + 1 ≤ n := by omega
    have hwf0 : Memory.WellFormed w s := Memory.wellFormed_init hin_fit hlen_fit
    obtain ⟨hsafe, hval_init, hres_init, ⟨ord, hinv0⟩, hwf_init, hc_init⟩ :=
      patInitProg_spec_ge hd2 S hn hfit_a h2dn hMF hwf0
    obtain ⟨s₀, hs₀_def⟩ : ∃ st : Memory.State,
        st = (Memory.spec 0).clientState s (patInitProg d e S.funcs ()) := ⟨_, rfl⟩
    rw [← hs₀_def] at hinv0 hwf_init
    obtain ⟨batches, loopCost, hrun, hloop_c, hdec⟩ :=
      pat_run_stages hd2 S hn hfit_a h2dn d le_rfl s₀ hinv0 hwf_init (by omega)
    have hst_one : d + 1 - d = 1 := by omega
    have hth_one : flatThresh d n 1 = 1 := flatThresh_one d n
    have hrun' : MemoryBatchRun (patStepProg d e S.extraAR) PatCursor.done PatCursor.outBuf
        (PatStepSafe d e) (fun _ _ ↦ 0) w
        ((Memory.spec 0).clientResult s (patInitProg d e S.funcs ()))
        ((Memory.spec 0).clientState s (patInitProg d e S.funcs ()))
        batches loopCost (b + patAllocSz d e n) := by
      rw [hres_init, ← hs₀_def]
      dsimp only [e, n, b, s] at hst_one hth_one hrun ⊢
      simpa only [hst_one, hth_one] using hrun
    have hRW := hE w words batches loopCost (b + patAllocSz d e n) hlen_fit hin_fit hsafe
      hval_init hrun'
    have hdec_all : decodeEnumeratedSets Q.card P batches = allStagesDecoded S P ord := by
      rw [← hcard_eq, hdec]
      rw [allStagesDecoded_eq]
      apply List.flatMap_congr; intro k0 _
      simp only [hst_one, show 1 + k0 = k0 + 1 by omega]
    obtain ⟨hnd_all, heq_all⟩ := allStagesDecoded_nodup_and_eq hd2 S hnd hinv0.sorted
    have hr_pos : 1 ≤ intRoot d n := intRoot_pos (by omega) (by omega)
    have hn_le_nr : n ≤ n * intRoot d n := Nat.le_mul_of_pos_right n hr_pos
    have hloop_b : loopCost ≤ Cloop * (n * intRoot d n + 1) := by
      let Bcost := ((35 * d + 12) * patCardOf d e + 2 * d + 16) * n + 3 * d * patCardOf d e + 2
      let Scost := (12 * d + 22) * n + 6 * d + 12
      have hsc_le : Scost + 2 ≤ (12 * d + 22 + 6 * d + 14) * (n * intRoot d n + 1) := by
        dsimp only [Scost]
        have h1 : (12 * d + 22) * n ≤ (12 * d + 22) * (n * intRoot d n) :=
          Nat.mul_le_mul_left _ hn_le_nr
        have h2 : (12 * d + 22 + 6 * d + 14) * (n * intRoot d n + 1) =
            (12 * d + 22) * (n * intRoot d n) + (12 * d + 22) +
            (6 * d + 14) * (n * intRoot d n) + (6 * d + 14) := by ring
        omega
      have hbc_le : (intRoot d n + 1) * (Bcost + 2) ≤
          2 * ((35 * d + 12) * patCardOf d e + 2 * d + 16 + 3 * d * patCardOf d e + 4) *
            (n * intRoot d n + 1) := by
        have hr2 : intRoot d n + 1 ≤ 2 * intRoot d n := by omega
        have h1 := Nat.mul_le_mul_right (Bcost + 2) hr2
        have h2 : 2 * intRoot d n * (Bcost + 2) =
            2 * ((35 * d + 12) * patCardOf d e + 2 * d + 16) * (n * intRoot d n) +
            2 * (3 * d * patCardOf d e + 4) * intRoot d n := by dsimp only [Bcost]; ring
        have hr_le_nr : intRoot d n ≤ n * intRoot d n := Nat.le_mul_of_pos_left _ (by omega)
        have h3 : 2 * (3 * d * patCardOf d e + 4) * intRoot d n ≤
            2 * (3 * d * patCardOf d e + 4) * (n * intRoot d n) :=
          Nat.mul_le_mul_left _ hr_le_nr
        have h4 : 2 * ((35 * d + 12) * patCardOf d e + 2 * d + 16 + 3 * d * patCardOf d e + 4) *
              (n * intRoot d n + 1) =
            2 * ((35 * d + 12) * patCardOf d e + 2 * d + 16) * (n * intRoot d n) +
            2 * (3 * d * patCardOf d e + 4) * (n * intRoot d n) +
            2 * ((35 * d + 12) * patCardOf d e + 2 * d + 16 + 3 * d * patCardOf d e + 4) := by ring
        omega
      have hstep_b : Scost + 2 + (intRoot d n + 1) * (Bcost + 2) ≤
          (12 * d + 22 + 6 * d + 14 +
            2 * ((35 * d + 12) * patCardOf d e + 2 * d + 16 + 3 * d * patCardOf d e + 4)) *
            (n * intRoot d n + 1) := by
        have hring : (12 * d + 22 + 6 * d + 14 +
              2 * ((35 * d + 12) * patCardOf d e + 2 * d + 16 + 3 * d * patCardOf d e + 4)) *
              (n * intRoot d n + 1) =
            (12 * d + 22 + 6 * d + 14) * (n * intRoot d n + 1) +
            2 * ((35 * d + 12) * patCardOf d e + 2 * d + 16 + 3 * d * patCardOf d e + 4) *
              (n * intRoot d n + 1) := by ring
        omega
      calc loopCost
          ≤ d * (Scost + 2 + (intRoot d n + 1) * (Bcost + 2)) := hloop_c
        _ ≤ d * ((12 * d + 22 + 6 * d + 14 +
              2 * ((35 * d + 12) * patCardOf d e + 2 * d + 16 + 3 * d * patCardOf d e + 4)) *
              (n * intRoot d n + 1)) := Nat.mul_le_mul_left d hstep_b
        _ = Cloop * (n * intRoot d n + 1) := by dsimp only [Cloop]; ring
    refine ⟨batches, StreamingEnumerator.RunsWithin.mono hRW ?_
        (by rw [← hs₀_def, hinv0.fr_eq, max_self]; exact hpeak_le),
      by rw [hdec_all]; exact hnd_all, by rw [hdec_all]; exact heq_all⟩
    have hsum : memoryCost (patInitProg d e S.funcs ()) s + 0 + 1 + loopCost + 1 ≤
        (Cinit + Cloop + 200) * (n * intRoot d n + 1) := by
      have hring : (Cinit + Cloop + 200) * (n * intRoot d n + 1) =
          Cinit * (n * intRoot d n + 1) + Cloop * (n * intRoot d n + 1) +
          200 * (n * intRoot d n + 1) := by ring
      dsimp only [e, n, s, words, Cinit, Cloop] at hc_init hloop_b hring ⊢
      omega
    calc C * (memoryCost (patInitProg d e S.funcs ()) s + 0 + 1 + loopCost + 1)
        ≤ C * ((Cinit + Cloop + 200) * (n * intRoot d n + 1)) := Nat.mul_le_mul_left C hsum
      _ = Ctime * (n * intRoot d n + 1) := by dsimp only [Ctime]; ring

private def emptyEnumerator : StreamingEnumerator 3 where
  initCode := .op (.const ⟨1, by omega⟩ 1)
  nextBatchCode := .op (.copy ⟨0, by omega⟩ ⟨0, by omega⟩)
  frontierReg := ⟨0, by omega⟩
  doneReg := ⟨1, by omega⟩
  outBufReg := ⟨2, by omega⟩
  not_readsWidth := by simp [Code.ReadsWidth, Op.ReadsWidth]
  isRandFree := by simp [Code.IsRandFree]

/-- **Intro Theorem 2 (`main.tex:99–101`) & Theorem 3.2 (`main.tex:294–296`)**: For any dimension
`d ≥ 1` and any fixed full-dimensional finite pattern `Q ⊂ ℝ ^ d`, there exists a deterministic
Word-RAM `StreamingEnumerator` that enumerates every positively scaled copy of `Q` in any distinct
`n`-point integer set `P ⊂ ℤ ^ d` with zero duplicates in
`O_Q(n · ⌊n ^ (1 / d)⌋ + 1)` (`= O_Q(n ^ (1 + 1 / d))`) time and `O_Q(n)` space. -/
theorem theorem_scaled_copies_enumeration
    {d : ℕ} (hd : 1 ≤ d)
    (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (hQ : IsFullDimensional Q) :
    ∃ (r Cw Ctime Cspace : ℕ) (E : StreamingEnumerator r),
      ∀ (P : List (Fin d → ℤ)) (w : ℕ),
        P.Nodup →
        Fits w (Cw * (P.length + maxCoordMag P + 1)) →
        ∃ batches : List (List ℕ),
          E.RunsWithin w (encodePoints P) batches
            (Ctime * (P.length * intRoot d P.length + 1))
            (Cspace * (P.length + 1)) ∧
          (decodeEnumeratedSets Q.card P batches).Nodup ∧
          (decodeEnumeratedSets Q.card P batches).toFinset =
            scaledCopiesIn Q (embedIntSet P.toFinset) := by
  classical
  by_cases hrat : ∃ Q₀ : Finset (Fin d → ℚ), IsScaledCopy (embedRatSet Q₀) Q
  · obtain ⟨Q₀, hQ₀⟩ := hrat
    have hQ₀_full : IsFullDimensional (embedRatSet Q₀) := hQ₀.symm.isFullDimensional hQ
    have hcard : Q₀.card = Q.card := (hQ₀.card_eq.trans (card_embedRatSet Q₀)).symm
    have hrat_enum :
        ∃ (r Cw Ctime Cspace : ℕ) (E : StreamingEnumerator r),
          ∀ (P : List (Fin d → ℤ)) (w : ℕ),
            P.Nodup →
            Fits w (Cw * (P.length + maxCoordMag P + 1)) →
            ∃ batches : List (List ℕ),
              E.RunsWithin w (encodePoints P) batches
                (Ctime * (P.length * intRoot d P.length + 1))
                (Cspace * (P.length + 1)) ∧
              (decodeEnumeratedSets Q₀.card P batches).Nodup ∧
              (decodeEnumeratedSets Q₀.card P batches).toFinset =
                scaledCopiesIn (embedRatSet Q₀) (embedIntSet P.toFinset) := by
      rcases eq_or_lt_of_le hd with rfl | hlt
      · exact theorem_scaled_copies_1d Q₀ hQ₀_full
      · exact theorem_scaled_copies_d2 hlt Q₀ hQ₀_full
    obtain ⟨r, Cw, Ctime, Cspace, E, hE⟩ := hrat_enum
    refine ⟨r, Cw, Ctime, Cspace, E, fun P w hnd hfit ↦ ?_⟩
    obtain ⟨batches, hrun, hnd_b, heq_b⟩ := hE P w hnd hfit
    refine ⟨batches, hrun, ?_, ?_⟩
    · rwa [← hcard]
    · rw [← hcard, heq_b, scaledCopiesIn_eq_of_isScaledCopy hQ₀]
  · refine ⟨3, 2, 1, 1, emptyEnumerator, fun P w _ hfit ↦ ⟨[], ?_, ?_, ?_⟩⟩
    · refine ⟨(Data.init (encodePoints P)).set ⟨1, by omega⟩ 1, 1, 0, ?_, ?_, by omega⟩
      · exact ExecBounded.const (hfit.of_le (by omega))
      · exact .done (by simp [emptyEnumerator, Data.set])
    · rw [decodeEnumeratedSets_nil]; exact List.nodup_nil
    · rw [decodeEnumeratedSets_nil, List.toFinset_nil,
        (scaledCopiesIn_eq_empty_of_not_rat hrat P.toFinset).symm]

/-- **Proposition 3.1 (`main.tex:241–243`)**: For every dimension `d ≥ 1`, there exists a
deterministic Word-RAM `StreamingEnumerator` that enumerates all axis-parallel full-dimensional
hypercubes determined by any distinct `n`-point integer set `P ⊂ ℤ ^ d` with zero duplicates in
`O_d(n · ⌊n ^ (1 / d)⌋ + 1)` (`= O_d(n ^ (1 + 1 / d))`) time and `O_d(n)` space. -/
theorem proposition_axis_parallel_hypercubes_enumeration
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ (r Cw Ctime Cspace : ℕ) (E : StreamingEnumerator r),
      ∀ (P : List (Fin d → ℤ)) (w : ℕ),
        P.Nodup →
        Fits w (Cw * (P.length + maxCoordMag P + 1)) →
        ∃ batches : List (List ℕ),
          E.RunsWithin w (encodePoints P) batches
            (Ctime * (P.length * intRoot d P.length + 1))
            (Cspace * (P.length + 1)) ∧
          (decodeEnumeratedSets (2 ^ d) P batches).Nodup ∧
          (decodeEnumeratedSets (2 ^ d) P batches).toFinset =
            hypercubesIn (embedIntSet P.toFinset) := by
  obtain ⟨r, Cw, Ctime, Cspace, E, hE⟩ :=
    theorem_scaled_copies_enumeration hd (unitHypercubeVertices d)
      (isFullDimensional_unitHypercubeVertices d)
  refine ⟨r, Cw, Ctime, Cspace, E, fun P w hnd hfit ↦ ?_⟩
  obtain ⟨batches, hrun, hnd_b, heq_b⟩ := hE P w hnd hfit
  rw [card_unitHypercubeVertices] at hnd_b heq_b
  refine ⟨batches, hrun, hnd_b, heq_b.trans ?_⟩
  ext X
  rw [mem_scaledCopiesIn_iff, mem_hypercubesIn_iff]
  rfl

end Papers.arxiv_2112_14980

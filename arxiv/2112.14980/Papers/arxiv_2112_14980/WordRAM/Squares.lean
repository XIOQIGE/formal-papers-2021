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

public import Papers.arxiv_2112_14980.WordRAM.SquaresStage1
public import Papers.arxiv_2112_14980.Combinatorics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Axis-Parallel Square Enumeration on the Word RAM (`O(n √n)` Time, `O(n)` Space)

This module proves Intro Theorem 1 (`main.tex:82–84`) and Theorem 2.2 (`main.tex:180–182`) of
Bernstine and Mizrahi (`arXiv:2112.14980v1`): every finite planar point set `P` of `n` distinct
integer points admits a deterministic Word-RAM `StreamingEnumerator` that enumerates all
axis-parallel full-dimensional squares determined by `P` with zero duplicates in `O(n √n)`
time and `O(n)` space.

## Main definitions

* `Stage0StateInv`: Stage 0 memory invariant for vertical short-column pair streaming.

## Main results

* `stage0_run_batches`: complete Stage 0 + transition + Stage 1 `MemoryBatchRun` induction.
* `squaresInit_spec`: initialization specification establishing `Stage0StateInv`, exact Stage 0
  pair set, `≤ n √n` pairs, and `O(n √n)` initialization cost.
* `theorem_axis_parallel_squares_enumeration`: headline deterministic Word-RAM theorem for
  Intro Theorem 1 (`main.tex:82–84`) and Theorem 2.2 (`main.tex:180–182`).
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private theorem clientState_alloc (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientState s (Memory.alloc k) =
      ⟨clear s.mem s.frontier k, s.frontier + k⟩ := rfl

private theorem clientResult_alloc (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientResult s (Memory.alloc k) = s.frontier := rfl

/-! ### Stage 0 Output Bound and Step Core Certificate -/

private theorem stage0BatchOut_length_le (qA qB ms md isS : ℕ → ℕ) (q : ℕ) :
    (stage0BatchOut qA qB ms md isS q).length ≤ 8 * q := by
  rw [stage0BatchOut_eq_flatMap]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, stage0PairOut_eq,
      List.length_append]
    have h1 : (if 0 < ms (2 * q) ∧ 0 < md (2 * q)
        then [qA q, qB q, ms (2 * q) - 1, md (2 * q) - 1] else []).length ≤ 4 := by
      split_ifs <;> simp
    have h2 : (if 0 < md (2 * q + 1) ∧ 0 < ms (2 * q + 1) ∧ isS (md (2 * q + 1) - 1) = 0
        then [md (2 * q + 1) - 1, ms (2 * q + 1) - 1, qA q, qB q] else []).length ≤ 4 := by
      split_ifs <;> simp
    omega

private theorem outputList_congr {mem₁ mem₂ : ℕ → ℕ} {buf bound : ℕ}
    (hlen : mem₁ buf ≤ bound)
    (heq : ∀ a, buf ≤ a → a < buf + (bound + 1) → mem₂ a = mem₁ a) :
    outputList mem₂ buf = outputList mem₁ buf := by
  unfold outputList
  rw [heq buf le_rfl (by omega)]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact heq (buf + 1 + i) (by omega) (by omega)

/-- Stage 0 memory invariant for short-column vertical pair streaming. -/
structure Stage0StateInv (P : List (Fin 2 → ℤ)) (b : ℕ) (s : Memory.State) : Prop where
  lbl : SqLabelsInv P b s
  ord_lt : ∀ i < P.length, s.mem (sqOrd b P.length + i) < P.length
  re_b : ∀ i < P.length,
    i + 1 ≤ s.mem (sqRunEnd b P.length + i) ∧ s.mem (sqRunEnd b P.length + i) ≤ P.length
  pair_ok : ∀ ab ∈ allPairsFrom (fun i ↦ s.mem (sqOrd b P.length + i))
      (fun i ↦ s.mem (sqRunEnd b P.length + i)) P.length 0 1,
    ∃ (ha : ab.1 < P.length) (hb : ab.2 < P.length),
      P[ab.1] 0 = P[ab.2] 0 ∧ P[ab.1] 1 < P[ab.2] 1

private theorem stage0_step_core {w : ℕ} {P : List (Fin 2 → ℤ)} {b idxI idxJ : ℕ}
    {s : Memory.State} (hn : 0 < P.length) (hfit : Fits w (b + sqAllocSz P.length + 40))
    (hi : idxI ≤ P.length) (hij : idxI + 1 ≤ idxJ) (hwf : Memory.WellFormed w s)
    (hinv : Stage0StateInv P b s) :
    let n := P.length
    let c : SquaresCursor := ⟨0, sqOutBuf b n, b, n, 0, idxI, idxJ⟩
    ∃ (s6 : Memory.State) (nextI nextJ q : ℕ),
      SquaresStepSafe w c s ∧
      s6.frontier = b + sqAllocSz n ∧
      Memory.WellFormed w s6 ∧
      Stage0StateInv P b s6 ∧
      (∀ i < n, s6.mem (sqOrd b n + i) = s.mem (sqOrd b n + i) ∧
        s6.mem (sqRunEnd b n + i) = s.mem (sqRunEnd b n + i)) ∧
      nextI ≤ n ∧ nextI + 1 ≤ nextJ ∧ (nextI = n ∨ q = n) ∧
      s6.mem (sqOutBuf b n) ≤ 8 * n ∧
      (∃ head : List (ℕ × ℕ), head.length = q ∧
        allPairsFrom (fun i ↦ s.mem (sqOrd b n + i)) (fun i ↦ s.mem (sqRunEnd b n + i))
          n idxI idxJ =
        head ++ allPairsFrom (fun i ↦ s.mem (sqOrd b n + i)) (fun i ↦ s.mem (sqRunEnd b n + i))
          n nextI nextJ ∧
        4 ∣ (outputList s6.mem (sqOutBuf b n)).length ∧
        (chunkList 4 (outputList s6.mem (sqOutBuf b n))).map (decodePointTuple P) =
          head.flatMap (stage0DecodedPair P)) ∧
      (nextI < n →
        (Memory.spec 0).clientState s (squaresStepProg c) = s6 ∧
        (Memory.spec 0).clientResult s (squaresStepProg c) =
          ⟨0, sqOutBuf b n, b, n, 0, nextI, nextJ⟩ ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (squaresStepProg c)) ∧
        memoryCost (squaresStepProg c) s ≤ 260 * n + 15) ∧
      (nextI = n →
        (Memory.spec 0).clientState s (squaresStepProg c) =
          (Memory.spec 0).clientState s6 (squaresTransitionProg (b, n)) ∧
        (Memory.spec 0).clientResult s (squaresStepProg c) =
          (Memory.spec 0).clientResult s6 (squaresTransitionProg (b, n)) ∧
        ((Memory.spec w).ValidHistory s6
            ((Memory.spec w).clientHistory s6 (squaresTransitionProg (b, n))) →
          (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (squaresStepProg c))) ∧
        memoryCost (squaresStepProg c) s ≤
          260 * n + 15 + memoryCost (squaresTransitionProg (b, n)) s6) := by
  dsimp only
  set n := P.length
  have hch := sqStep_lookup_phases b n n idxI idxJ
    (sqLblY b n) (sqLblS b n) (sqLblY b n) (sqLblD b n)
    hn le_rfl hi hij (by rw [hinv.lbl.fr]) (hfit.of_le (by simp only [sqAllocSz_size]; omega))
    ⟨by simp only [sqLblY_addr, sqOrd_addr]; omega, by simp only [sqLblY_addr]; omega,
     by simp only [sqLblS_addr, sqOrd_addr]; omega, by simp only [sqLblS_addr]; omega,
     by simp only [sqLblY_addr, sqOrd_addr]; omega, by simp only [sqLblY_addr]; omega,
     by simp only [sqLblD_addr, sqOrd_addr]; omega, by simp only [sqLblD_addr]; omega⟩
    (fun p hp ↦ ⟨(hinv.lbl.lbl_lt p hp).2.1, (hinv.lbl.lbl_lt p hp).2.2.1,
      (hinv.lbl.lbl_lt p hp).2.1, (hinv.lbl.lbl_lt p hp).2.2.2⟩)
    hinv.ord_lt hinv.re_b hwf
  let gpArgs : GenPairsArgs := ⟨sqOrd b n, sqRunEnd b n, sqQA b n, sqQB b n, n, n, idxI, idxJ⟩
  obtain ⟨hv_gp, hm_gp, hni_le, hnj_ge, hq_le, hdone_or, hpairs_eq, _⟩ :=
    genPairsProg_spec (w := w) gpArgs hch.1 hwf
  dsimp only [gpArgs] at hm_gp hni_le hnj_ge hq_le hdone_or hpairs_eq
  let gen := (Memory.spec 0).clientResult s (genPairsProg gpArgs)
  let nextI := gen.1
  let nextJ := gen.2.1
  let q := gen.2.2
  have hq_le' : q ≤ n := hq_le
  let s1 := (Memory.spec 0).clientState s (genPairsProg gpArgs)
  let bd1Args : BuildDualArgs :=
    ⟨sqLblY b n, sqLblS b n, sqQA b n, sqQB b n, sqKey0 b n, sqKey1 b n, n, q⟩
  obtain ⟨hv_bd1, hm_bd1, hbd1_base, hbd1_q, _⟩ :=
    buildDualQueriesProg_spec (w := w) bd1Args hch.2.1 (wellFormed_clientState _ hwf hv_gp)
  dsimp only [bd1Args] at hm_bd1 hbd1_base hbd1_q
  let s2 := (Memory.spec 0).clientState s1 (buildDualQueriesProg bd1Args)
  let lu1Args : Lookup2Args :=
    ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
     sqMatchS b n, n, 2 * q⟩
  obtain ⟨hv_lu1, _, hs3_frame, hlu1_res, _⟩ := lookup2Prog_spec (w := w) lu1Args hch.2.2.1
    (wellFormed_clientState _ (wellFormed_clientState _ hwf hv_gp) hv_bd1)
    (hfit.of_le (by simp only [lu1Args, sqAllocSz_size]; omega))
    (hfit.of_le (by simp only [lu1Args, sqKey0_addr, sqAllocSz_size]; omega))
    (hfit.of_le (by simp only [lu1Args, sqKey1_addr, sqAllocSz_size]; omega))
  dsimp only [lu1Args] at hs3_frame hlu1_res
  let s3 := (Memory.spec 0).clientState s2 (lookup2Prog lu1Args)
  let bd2Args : BuildDualArgs :=
    ⟨sqLblY b n, sqLblD b n, sqQB b n, sqQA b n, sqKey0 b n, sqKey1 b n, n, q⟩
  obtain ⟨hv_bd2, hm_bd2, hbd2_base, hbd2_q, _⟩ :=
    buildDualQueriesProg_spec (w := w) bd2Args hch.2.2.2.1
      (wellFormed_clientState _
        (wellFormed_clientState _ (wellFormed_clientState _ hwf hv_gp) hv_bd1) hv_lu1)
  dsimp only [bd2Args] at hm_bd2 hbd2_base hbd2_q
  let s4 := (Memory.spec 0).clientState s3 (buildDualQueriesProg bd2Args)
  let lu2Args : Lookup2Args :=
    ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
     sqMatchD b n, n, 2 * q⟩
  obtain ⟨hv_lu2, _, _, hlu2_res, _⟩ := lookup2Prog_spec (w := w) lu2Args hch.2.2.2.2.1
    (wellFormed_clientState _
      (wellFormed_clientState _
        (wellFormed_clientState _ (wellFormed_clientState _ hwf hv_gp) hv_bd1) hv_lu1) hv_bd2)
    (hfit.of_le (by simp only [lu2Args, sqAllocSz_size]; omega))
    (hfit.of_le (by simp only [lu2Args, sqKey0_addr, sqAllocSz_size]; omega))
    (hfit.of_le (by simp only [lu2Args, sqKey1_addr, sqAllocSz_size]; omega))
  dsimp only [lu2Args] at hlu2_res
  let s5 := (Memory.spec 0).clientState s4 (lookup2Prog lu2Args)
  let e0Args : EmitStage0Args :=
    ⟨sqQA b n, sqQB b n, sqMatchS b n, sqMatchD b n, sqIsShort b n, sqOutBuf b n, n, q⟩
  obtain ⟨hv_e0, hm_e0, hout_e0, hc_e0⟩ := emitStage0Prog_spec (w := w) e0Args
    hch.2.2.2.2.2.1 hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hfit.of_le (by simp only [e0Args, sqAllocSz_size]; omega))
  dsimp only [e0Args] at hm_e0 hout_e0 hc_e0
  let s6 := (Memory.spec 0).clientState s5 (emitStage0Prog e0Args)
  have hs5_pre := hch.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs5_qab := hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs5_ms := hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs3_pre : ∀ a, a < sqKey0 b n → s3.mem a = s1.mem a := fun a ha' ↦ by
    rw [hs3_frame a (by simp only [sqKey0_addr, sqArr_addr] at ha' ⊢; omega)
      (by simp only [sqKey0_addr, sqTmp_addr] at ha' ⊢; omega)
      (by simp only [sqKey0_addr, sqCnt_addr] at ha' ⊢; omega)
      (by simp only [sqKey0_addr, sqKeyPtrs_addr] at ha' ⊢; omega)
      (by simp only [sqKey0_addr, sqMatchS_addr] at ha' ⊢; omega),
      hm_bd1.2 a (by simp only [sqKey0_addr] at ha' ⊢; omega)
        (by simp only [sqKey0_addr, sqKey1_addr] at ha' ⊢; omega)]
  have hpairs_ok : ∀ t < q, ∃ (ha : s5.mem (sqQA b n + t) < n) (hb : s5.mem (sqQB b n + t) < n),
      P[s5.mem (sqQA b n + t)] 0 = P[s5.mem (sqQB b n + t)] 0 ∧
      P[s5.mem (sqQA b n + t)] 1 < P[s5.mem (sqQB b n + t)] 1 := by
    intro t ht
    rw [(hs5_qab t ht).1, (hs5_qab t ht).2]
    have hmem_rem : (s1.mem (sqQA b n + t), s1.mem (sqQB b n + t)) ∈
        allPairsFrom (fun i ↦ s.mem (sqOrd b n + i)) (fun i ↦ s.mem (sqRunEnd b n + i))
          n idxI idxJ := by
      rw [hpairs_eq, List.mem_append]; left
      rw [List.mem_ofFn]; exact ⟨⟨t, ht⟩, rfl⟩
    exact hinv.pair_ok _ (allPairsFrom_mem_of_tail hij hmem_rem)
  have hs5_is : ∀ (p : ℕ) (hp : p < n),
      s5.mem (sqIsShort b n + p) = if sqIsShortCol P (P[p] 0) then 1 else 0 := fun p hp ↦ by
    rw [hs5_pre _ (by simp only [sqIsShort_addr, sqQA_addr]; omega)]
    exact hinv.lbl.isShort_eq p hp
  have hs1Y : ∀ u < n, s1.mem (sqLblY b n + u) = s.mem (sqLblY b n + u) := fun u hu ↦
    hm_gp.2 _ (by simp only [sqLblY_addr, sqQA_addr]; omega)
      (by simp only [sqLblY_addr, sqQB_addr]; omega)
  have hs1S : ∀ u < n, s1.mem (sqLblS b n + u) = s.mem (sqLblS b n + u) := fun u hu ↦
    hm_gp.2 _ (by simp only [sqLblS_addr, sqQA_addr]; omega)
      (by simp only [sqLblS_addr, sqQB_addr]; omega)
  have hs3Y : ∀ u < n, s3.mem (sqLblY b n + u) = s.mem (sqLblY b n + u) := fun u hu ↦ by
    rw [hs3_pre _ (by simp only [sqLblY_addr, sqKey0_addr]; omega)]; exact hs1Y u hu
  have hs3D : ∀ u < n, s3.mem (sqLblD b n + u) = s.mem (sqLblD b n + u) := fun u hu ↦ by
    rw [hs3_pre _ (by simp only [sqLblD_addr, sqKey0_addr]; omega)]
    exact hm_gp.2 _ (by simp only [sqLblD_addr, sqQA_addr]; omega)
      (by simp only [sqLblD_addr, sqQB_addr]; omega)
  have hbatch_dec : (chunkList 4 (outputList s6.mem (sqOutBuf b n))).map (decodePointTuple P) =
      (List.ofFn (fun t : Fin q ↦ (s1.mem (sqQA b n + t.1), s1.mem (sqQB b n + t.1)))).flatMap
        (stage0DecodedPair P) := by
    rw [hout_e0]
    have hfn_eq : List.ofFn (fun t : Fin q ↦ (s5.mem (sqQA b n + t.1), s5.mem (sqQB b n + t.1))) =
        List.ofFn (fun t : Fin q ↦ (s1.mem (sqQA b n + t.1), s1.mem (sqQB b n + t.1))) := by
      apply List.ext_getElem (by simp) (fun i hi1 _ ↦ ?_)
      simp only [List.getElem_ofFn]
      have hiq : i < q := by simpa using hi1
      exact Prod.ext (hs5_qab i hiq).1 (hs5_qab i hiq).2
    rw [← hfn_eq]
    apply decode_stage0BatchOut hs5_is hpairs_ok
    · intro t ht
      have htn : t < n := by omega
      have hqa_eq : s5.mem (sqQA b n + t) = s1.mem (sqQA b n + t) := (hs5_qab t ht).1
      have hqb_eq : s5.mem (sqQB b n + t) = s1.mem (sqQB b n + t) := (hs5_qab t ht).2
      have ha : s5.mem (sqQA b n + t) < n := (hpairs_ok t ht).1
      have hb : s5.mem (sqQB b n + t) < n := (hpairs_ok t ht).2.1
      have hq0 : s2.mem (sqKey0 b n + (n + 2 * t)) = s1.mem (sqLblY b n + s1.mem (sqQA b n + t)) :=
        (hbd1_q t ht).1
      have hq1 : s2.mem (sqKey1 b n + (n + 2 * t)) = s1.mem (sqLblS b n + s1.mem (sqQB b n + t)) :=
        (hbd1_q t ht).2.1
      rw [← hqa_eq] at hq0
      rw [← hqb_eq] at hq1
      have h2t : 2 * t < 2 * q := by omega
      have hlu := hlu1_res (2 * t) h2t
      have hms_eq : s5.mem (sqMatchS b n + 2 * t) = s3.mem (sqMatchS b n + 2 * t) :=
        hs5_ms (2 * t) h2t
      rw [← hms_eq] at hlu
      refine ⟨fun h0 p hp ↦ ?_, fun p hp1 ↦ ?_⟩
      · intro ⟨hy, hs⟩
        apply hlu.1 h0 p hp
        have hb0 : s2.mem (sqKey0 b n + p) = s1.mem (sqLblY b n + p) := (hbd1_base p hp).1
        have hb1 : s2.mem (sqKey1 b n + p) = s1.mem (sqLblS b n + p) := (hbd1_base p hp).2
        change s2.mem (sqKey0 b n + (n + 2 * t)) = s2.mem (sqKey0 b n + p) ∧
          s2.mem (sqKey1 b n + (n + 2 * t)) = s2.mem (sqKey1 b n + p)
        rw [hq0, hq1, hb0, hb1, hs1Y _ ha, hs1Y _ hp, hs1S _ hb, hs1S _ hp]
        exact ⟨(hinv.lbl.lbl_rel _ ha p hp).2.2.1.mpr hy.symm,
          (hinv.lbl.lbl_rel _ hb p hp).2.2.2.2.1.mpr hs.symm⟩
      · obtain ⟨hp, h0, h1⟩ := hlu.2 p hp1
        have hb0 : s2.mem (sqKey0 b n + p) = s1.mem (sqLblY b n + p) := (hbd1_base p hp).1
        have hb1 : s2.mem (sqKey1 b n + p) = s1.mem (sqLblS b n + p) := (hbd1_base p hp).2
        change s2.mem (sqKey0 b n + (n + 2 * t)) = s2.mem (sqKey0 b n + p) at h0
        change s2.mem (sqKey1 b n + (n + 2 * t)) = s2.mem (sqKey1 b n + p) at h1
        rw [hq0, hb0, hs1Y _ ha, hs1Y _ hp] at h0
        rw [hq1, hb1, hs1S _ hb, hs1S _ hp] at h1
        exact ⟨hp, ((hinv.lbl.lbl_rel _ ha p hp).2.2.1.mp h0).symm,
          ((hinv.lbl.lbl_rel _ hb p hp).2.2.2.2.1.mp h1).symm⟩
    · intro t ht
      have htn : t < n := by omega
      have hqa_eq : s5.mem (sqQA b n + t) = s1.mem (sqQA b n + t) := (hs5_qab t ht).1
      have hqb_eq : s5.mem (sqQB b n + t) = s1.mem (sqQB b n + t) := (hs5_qab t ht).2
      have h3qb : s3.mem (sqQB b n + t) = s1.mem (sqQB b n + t) :=
        hs3_pre _ (by simp only [sqQB_addr, sqKey0_addr]; omega)
      have h3qa : s3.mem (sqQA b n + t) = s1.mem (sqQA b n + t) :=
        hs3_pre _ (by simp only [sqQA_addr, sqKey0_addr]; omega)
      have ha : s5.mem (sqQA b n + t) < n := (hpairs_ok t ht).1
      have hb : s5.mem (sqQB b n + t) < n := (hpairs_ok t ht).2.1
      have hq0 : s4.mem (sqKey0 b n + (n + 2 * t)) = s3.mem (sqLblY b n + s3.mem (sqQB b n + t)) :=
        (hbd2_q t ht).1
      have hq1 : s4.mem (sqKey1 b n + (n + 2 * t)) = s3.mem (sqLblD b n + s3.mem (sqQA b n + t)) :=
        (hbd2_q t ht).2.1
      rw [h3qb, ← hqb_eq] at hq0
      rw [h3qa, ← hqa_eq] at hq1
      have hlu := hlu2_res (2 * t) (by omega)
      refine ⟨fun h0 p hp ↦ ?_, fun p hp1 ↦ ?_⟩
      · intro ⟨hy, hd⟩
        apply hlu.1 h0 p hp
        have hb0 : s4.mem (sqKey0 b n + p) = s3.mem (sqLblY b n + p) := (hbd2_base p hp).1
        have hb1 : s4.mem (sqKey1 b n + p) = s3.mem (sqLblD b n + p) := (hbd2_base p hp).2
        change s4.mem (sqKey0 b n + (n + 2 * t)) = s4.mem (sqKey0 b n + p) ∧
          s4.mem (sqKey1 b n + (n + 2 * t)) = s4.mem (sqKey1 b n + p)
        rw [hq0, hq1, hb0, hb1, hs3Y _ hb, hs3Y _ hp, hs3D _ ha, hs3D _ hp]
        exact ⟨(hinv.lbl.lbl_rel _ hb p hp).2.2.1.mpr hy.symm,
          (hinv.lbl.lbl_rel _ ha p hp).2.2.2.2.2.mpr hd.symm⟩
      · obtain ⟨hp, h0, h1⟩ := hlu.2 p hp1
        have hb0 : s4.mem (sqKey0 b n + p) = s3.mem (sqLblY b n + p) := (hbd2_base p hp).1
        have hb1 : s4.mem (sqKey1 b n + p) = s3.mem (sqLblD b n + p) := (hbd2_base p hp).2
        change s4.mem (sqKey0 b n + (n + 2 * t)) = s4.mem (sqKey0 b n + p) at h0
        change s4.mem (sqKey1 b n + (n + 2 * t)) = s4.mem (sqKey1 b n + p) at h1
        rw [hq0, hb0, hs3Y _ hb, hs3Y _ hp] at h0
        rw [hq1, hb1, hs3D _ ha, hs3D _ hp] at h1
        exact ⟨hp, ((hinv.lbl.lbl_rel _ hb p hp).2.2.1.mp h0).symm,
          ((hinv.lbl.lbl_rel _ ha p hp).2.2.2.2.2.mp h1).symm⟩
    · intro t ht
      have htn : t < n := by omega
      have hqa_eq : s5.mem (sqQA b n + t) = s1.mem (sqQA b n + t) := (hs5_qab t ht).1
      have hqb_eq : s5.mem (sqQB b n + t) = s1.mem (sqQB b n + t) := (hs5_qab t ht).2
      have ha : s5.mem (sqQA b n + t) < n := (hpairs_ok t ht).1
      have hb : s5.mem (sqQB b n + t) < n := (hpairs_ok t ht).2.1
      have hq0 : s2.mem (sqKey0 b n + (n + (2 * t + 1))) =
          s1.mem (sqLblY b n + s1.mem (sqQB b n + t)) := (hbd1_q t ht).2.2.1
      have hq1 : s2.mem (sqKey1 b n + (n + (2 * t + 1))) =
          s1.mem (sqLblS b n + s1.mem (sqQA b n + t)) := (hbd1_q t ht).2.2.2
      rw [← hqb_eq] at hq0
      rw [← hqa_eq] at hq1
      have h2t1 : 2 * t + 1 < 2 * q := by omega
      have hlu := hlu1_res (2 * t + 1) h2t1
      have hms_eq : s5.mem (sqMatchS b n + (2 * t + 1)) = s3.mem (sqMatchS b n + (2 * t + 1)) :=
        hs5_ms (2 * t + 1) h2t1
      rw [← hms_eq] at hlu
      refine ⟨fun h0 p hp ↦ ?_, fun p hp1 ↦ ?_⟩
      · intro ⟨hy, hs⟩
        apply hlu.1 h0 p hp
        have hb0 : s2.mem (sqKey0 b n + p) = s1.mem (sqLblY b n + p) := (hbd1_base p hp).1
        have hb1 : s2.mem (sqKey1 b n + p) = s1.mem (sqLblS b n + p) := (hbd1_base p hp).2
        change s2.mem (sqKey0 b n + (n + (2 * t + 1))) = s2.mem (sqKey0 b n + p) ∧
          s2.mem (sqKey1 b n + (n + (2 * t + 1))) = s2.mem (sqKey1 b n + p)
        rw [hq0, hq1, hb0, hb1, hs1Y _ hb, hs1Y _ hp, hs1S _ ha, hs1S _ hp]
        exact ⟨(hinv.lbl.lbl_rel _ hb p hp).2.2.1.mpr hy.symm,
          (hinv.lbl.lbl_rel _ ha p hp).2.2.2.2.1.mpr hs.symm⟩
      · obtain ⟨hp, h0, h1⟩ := hlu.2 p hp1
        have hb0 : s2.mem (sqKey0 b n + p) = s1.mem (sqLblY b n + p) := (hbd1_base p hp).1
        have hb1 : s2.mem (sqKey1 b n + p) = s1.mem (sqLblS b n + p) := (hbd1_base p hp).2
        change s2.mem (sqKey0 b n + (n + (2 * t + 1))) = s2.mem (sqKey0 b n + p) at h0
        change s2.mem (sqKey1 b n + (n + (2 * t + 1))) = s2.mem (sqKey1 b n + p) at h1
        rw [hq0, hb0, hs1Y _ hb, hs1Y _ hp] at h0
        rw [hq1, hb1, hs1S _ ha, hs1S _ hp] at h1
        exact ⟨hp, ((hinv.lbl.lbl_rel _ hb p hp).2.2.1.mp h0).symm,
          ((hinv.lbl.lbl_rel _ ha p hp).2.2.2.2.1.mp h1).symm⟩
    · intro t ht
      have htn : t < n := by omega
      have hqa_eq : s5.mem (sqQA b n + t) = s1.mem (sqQA b n + t) := (hs5_qab t ht).1
      have hqb_eq : s5.mem (sqQB b n + t) = s1.mem (sqQB b n + t) := (hs5_qab t ht).2
      have h3qb : s3.mem (sqQB b n + t) = s1.mem (sqQB b n + t) :=
        hs3_pre _ (by simp only [sqQB_addr, sqKey0_addr]; omega)
      have h3qa : s3.mem (sqQA b n + t) = s1.mem (sqQA b n + t) :=
        hs3_pre _ (by simp only [sqQA_addr, sqKey0_addr]; omega)
      have ha : s5.mem (sqQA b n + t) < n := (hpairs_ok t ht).1
      have hb : s5.mem (sqQB b n + t) < n := (hpairs_ok t ht).2.1
      have hq0 : s4.mem (sqKey0 b n + (n + (2 * t + 1))) =
          s3.mem (sqLblY b n + s3.mem (sqQA b n + t)) := (hbd2_q t ht).2.2.1
      have hq1 : s4.mem (sqKey1 b n + (n + (2 * t + 1))) =
          s3.mem (sqLblD b n + s3.mem (sqQB b n + t)) := (hbd2_q t ht).2.2.2
      rw [h3qa, ← hqa_eq] at hq0
      rw [h3qb, ← hqb_eq] at hq1
      have hlu := hlu2_res (2 * t + 1) (by omega)
      refine ⟨fun h0 p hp ↦ ?_, fun p hp1 ↦ ?_⟩
      · intro ⟨hy, hd⟩
        apply hlu.1 h0 p hp
        have hb0 : s4.mem (sqKey0 b n + p) = s3.mem (sqLblY b n + p) := (hbd2_base p hp).1
        have hb1 : s4.mem (sqKey1 b n + p) = s3.mem (sqLblD b n + p) := (hbd2_base p hp).2
        change s4.mem (sqKey0 b n + (n + (2 * t + 1))) = s4.mem (sqKey0 b n + p) ∧
          s4.mem (sqKey1 b n + (n + (2 * t + 1))) = s4.mem (sqKey1 b n + p)
        rw [hq0, hq1, hb0, hb1, hs3Y _ ha, hs3Y _ hp, hs3D _ hb, hs3D _ hp]
        exact ⟨(hinv.lbl.lbl_rel _ ha p hp).2.2.1.mpr hy.symm,
          (hinv.lbl.lbl_rel _ hb p hp).2.2.2.2.2.mpr hd.symm⟩
      · obtain ⟨hp, h0, h1⟩ := hlu.2 p hp1
        have hb0 : s4.mem (sqKey0 b n + p) = s3.mem (sqLblY b n + p) := (hbd2_base p hp).1
        have hb1 : s4.mem (sqKey1 b n + p) = s3.mem (sqLblD b n + p) := (hbd2_base p hp).2
        change s4.mem (sqKey0 b n + (n + (2 * t + 1))) = s4.mem (sqKey0 b n + p) at h0
        change s4.mem (sqKey1 b n + (n + (2 * t + 1))) = s4.mem (sqKey1 b n + p) at h1
        rw [hq0, hb0, hs3Y _ ha, hs3Y _ hp] at h0
        rw [hq1, hb1, hs3D _ hb, hs3D _ hp] at h1
        exact ⟨hp, ((hinv.lbl.lbl_rel _ ha p hp).2.2.1.mp h0).symm,
          ((hinv.lbl.lbl_rel _ hb p hp).2.2.2.2.2.mp h1).symm⟩
  have hfr_s6 : s6.frontier = b + sqAllocSz n := by
    rw [hm_e0.1, hch.2.2.2.2.2.2.2.2.2.2.2.1, hinv.lbl.fr]
  have hs6_pre : ∀ a, a < sqQA b n → s6.mem a = s.mem a := fun a ha ↦ by
    rw [hm_e0.2 a (by simp only [sqQA_addr, sqOutBuf_addr] at ha ⊢; omega), hs5_pre a ha]
  have hs6_ord : ∀ i < n, s6.mem (sqOrd b n + i) = s.mem (sqOrd b n + i) := fun i hi' ↦
    hs6_pre _ (by simp only [sqOrd_addr, sqQA_addr]; omega)
  have hs6_re : ∀ i < n, s6.mem (sqRunEnd b n + i) = s.mem (sqRunEnd b n + i) := fun i hi' ↦
    hs6_pre _ (by simp only [sqRunEnd_addr, sqQA_addr]; omega)
  have hs6_all0 : allPairsFrom (fun i ↦ s6.mem (sqOrd b n + i))
      (fun i ↦ s6.mem (sqRunEnd b n + i)) n 0 1 =
      allPairsFrom (fun i ↦ s.mem (sqOrd b n + i)) (fun i ↦ s.mem (sqRunEnd b n + i)) n 0 1 :=
    allPairsFrom_congr (fun t ht ↦ by rw [hs6_re t ht]; exact (hinv.re_b t ht).2) hs6_ord hs6_re
  have hinv' : Stage0StateInv P b s6 :=
    ⟨hinv.lbl.preserve (by rw [hfr_s6, hinv.lbl.fr])
      (fun a ha ↦ hs6_pre a (by simp only [sqRunEnd_addr, sqQA_addr] at ha ⊢; omega)),
     fun i hi' ↦ by rw [hs6_ord i hi']; exact hinv.ord_lt i hi',
     fun i hi' ↦ by rw [hs6_re i hi']; exact hinv.re_b i hi',
     fun ab hab ↦ hinv.pair_ok ab (hs6_all0 ▸ hab)⟩
  have hout_len : s6.mem (sqOutBuf b n) ≤ 8 * n := by
    have h1 : (outputList s6.mem (sqOutBuf b n)).length = s6.mem (sqOutBuf b n) := by
      simp [outputList]
    rw [← h1, hout_e0]
    exact (stage0BatchOut_length_le _ _ _ _ _ _).trans (by omega)
  have hlu_c : memoryCost (genPairsProg gpArgs) s + memoryCost (buildDualQueriesProg bd1Args) s1 +
      memoryCost (lookup2Prog lu1Args) s2 + memoryCost (buildDualQueriesProg bd2Args) s3 +
      memoryCost (lookup2Prog lu2Args) s4 ≤ 240 * n + 12 :=
    hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hce0 : memoryCost (emitStage0Prog e0Args) s5 ≤ 17 * q + 1 := hc_e0
  let c : SquaresCursor := ⟨0, sqOutBuf b n, b, n, 0, idxI, idxJ⟩
  have hstep_eq : squaresStepProg c = squaresStepStage0Prog c := squaresStepProg_stage0 rfl
  refine ⟨s6, nextI, nextJ, q,
    ⟨hn, by rw [hinv.lbl.fr], hfit, hinv.lbl.lbl_lt,
      by simp only [↓reduceIte]; exact ⟨hi, hij, hinv.ord_lt, hinv.re_b⟩⟩,
    hfr_s6, wellFormed_clientState _ hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hv_e0,
    hinv', fun i hi' ↦ ⟨hs6_ord i hi', hs6_re i hi'⟩,
    hni_le, hnj_ge, hdone_or, hout_len,
    ⟨List.ofFn (fun t : Fin q ↦ (s1.mem (sqQA b n + t.1), s1.mem (sqQB b n + t.1))),
      List.length_ofFn, by simpa only [s1] using hpairs_eq,
      by rw [hout_e0]; exact stage0BatchOut_dvd _ _ _ _ _ _, hbatch_dec⟩, ?_, ?_⟩
  · intro hlt_n
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep_eq, squaresStepStage0Prog_eq]; dsimp only [c]
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
      change (Memory.spec 0).clientState s6
        (if nextI < n then pure (⟨0, sqOutBuf b n, b, n, 0, nextI, nextJ⟩ : SquaresCursor)
         else squaresTransitionProg (b, n)) = s6
      simp only [hlt_n, ↓reduceIte]; exact StateTransitionSpec.clientState_pure _ _
    · rw [hstep_eq, squaresStepStage0Prog_eq]; dsimp only [c]
      rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind]
      change (Memory.spec 0).clientResult s6
        (if nextI < n then pure (⟨0, sqOutBuf b n, b, n, 0, nextI, nextJ⟩ : SquaresCursor)
         else squaresTransitionProg (b, n)) = _
      simp only [hlt_n, ↓reduceIte]; exact StateTransitionSpec.clientResult_pure _ _
    · rw [hstep_eq, squaresStepStage0Prog_eq]; dsimp only [c]
      refine validHistory_bind_step hv_gp ?_; rw [clientState_width, clientResult_width]
      refine validHistory_bind_step hv_bd1 ?_; rw [clientState_width]
      refine validHistory_bind_step hv_lu1 ?_; rw [clientState_width]
      refine validHistory_bind_step hv_bd2 ?_; rw [clientState_width]
      refine validHistory_bind_step hv_lu2 ?_; rw [clientState_width]
      refine validHistory_bind_step hv_e0 ?_; rw [clientState_width]
      change (Memory.spec w).ValidHistory s6
        ((Memory.spec w).clientHistory s6
          (if nextI < n then pure (⟨0, sqOutBuf b n, b, n, 0, nextI, nextJ⟩ : SquaresCursor)
           else squaresTransitionProg (b, n)))
      simp only [hlt_n, ↓reduceIte]; exact validHistory_pure w _ _
    · rw [hstep_eq, squaresStepStage0Prog_eq]; dsimp only [c]
      rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
        memoryCost_bind', memoryCost_bind']
      have hif : memoryCost
          (if nextI < n then pure (⟨0, sqOutBuf b n, b, n, 0, nextI, nextJ⟩ : SquaresCursor)
           else squaresTransitionProg (b, n)) s6 = 0 := by simp [hlt_n]
      change memoryCost (genPairsProg gpArgs) s + (memoryCost (buildDualQueriesProg bd1Args) s1 +
        (memoryCost (lookup2Prog lu1Args) s2 + (memoryCost (buildDualQueriesProg bd2Args) s3 +
         (memoryCost (lookup2Prog lu2Args) s4 + (memoryCost (emitStage0Prog e0Args) s5 + _))))) ≤
        260 * n + 15
      rw [hif]; omega
  · intro hni_n
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hstep_eq, squaresStepStage0Prog_eq]; dsimp only [c]
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind]
      change (Memory.spec 0).clientState s6
        (if nextI < n then pure (⟨0, sqOutBuf b n, b, n, 0, nextI, nextJ⟩ : SquaresCursor)
         else squaresTransitionProg (b, n)) = _
      simp only [hni_n, lt_irrefl, ↓reduceIte]
    · rw [hstep_eq, squaresStepStage0Prog_eq]; dsimp only [c]
      rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind]
      change (Memory.spec 0).clientResult s6
        (if nextI < n then pure (⟨0, sqOutBuf b n, b, n, 0, nextI, nextJ⟩ : SquaresCursor)
         else squaresTransitionProg (b, n)) = _
      simp only [hni_n, lt_irrefl, ↓reduceIte]
    · intro hv_tr
      rw [hstep_eq, squaresStepStage0Prog_eq]; dsimp only [c]
      refine validHistory_bind_step hv_gp ?_; rw [clientState_width, clientResult_width]
      refine validHistory_bind_step hv_bd1 ?_; rw [clientState_width]
      refine validHistory_bind_step hv_lu1 ?_; rw [clientState_width]
      refine validHistory_bind_step hv_bd2 ?_; rw [clientState_width]
      refine validHistory_bind_step hv_lu2 ?_; rw [clientState_width]
      refine validHistory_bind_step hv_e0 ?_; rw [clientState_width]
      change (Memory.spec w).ValidHistory s6
        ((Memory.spec w).clientHistory s6
          (if nextI < n then pure (⟨0, sqOutBuf b n, b, n, 0, nextI, nextJ⟩ : SquaresCursor)
           else squaresTransitionProg (b, n)))
      simp only [hni_n, lt_irrefl, ↓reduceIte]; exact hv_tr
    · rw [hstep_eq, squaresStepStage0Prog_eq]; dsimp only [c]
      rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
        memoryCost_bind', memoryCost_bind']
      have hif : memoryCost
          (if nextI < n then pure (⟨0, sqOutBuf b n, b, n, 0, nextI, nextJ⟩ : SquaresCursor)
           else squaresTransitionProg (b, n)) s6 =
          memoryCost (squaresTransitionProg (b, n)) s6 := by
        simp only [hni_n, lt_irrefl, ↓reduceIte]
      change memoryCost (genPairsProg gpArgs) s + (memoryCost (buildDualQueriesProg bd1Args) s1 +
        (memoryCost (lookup2Prog lu1Args) s2 + (memoryCost (buildDualQueriesProg bd2Args) s3 +
         (memoryCost (lookup2Prog lu2Args) s4 + (memoryCost (emitStage0Prog e0Args) s5 + _))))) ≤
        260 * n + 15 + memoryCost (squaresTransitionProg (b, n)) s6
      rw [hif]; omega

/-! ### Stage 0 + Transition + Stage 1 Batch Induction -/

private theorem stage0_finish_to_stage1 {w : ℕ} {P : List (Fin 2 → ℤ)} {b idxI idxJ : ℕ}
    {s s6 : Memory.State} {head : List (ℕ × ℕ)}
    (hnd : P.Nodup) (hn : 0 < P.length) (hfit : Fits w (b + sqAllocSz P.length + 40))
    (hsafe : SquaresStepSafe w ⟨0, sqOutBuf b P.length, b, P.length, 0, idxI, idxJ⟩ s)
    (hwf_s6 : Memory.WellFormed w s6) (hinv_s6 : Stage0StateInv P b s6)
    (hout_len : s6.mem (sqOutBuf b P.length) ≤ 8 * P.length)
    (hpairs_eq' : allPairsFrom (fun i ↦ s.mem (sqOrd b P.length + i))
      (fun i ↦ s.mem (sqRunEnd b P.length + i)) P.length idxI idxJ = head)
    (hdvd : 4 ∣ (outputList s6.mem (sqOutBuf b P.length)).length)
    (hdec : (chunkList 4 (outputList s6.mem (sqOutBuf b P.length))).map (decodePointTuple P) =
      head.flatMap (stage0DecodedPair P))
    (hst_c : (Memory.spec 0).clientState s
        (squaresStepProg ⟨0, sqOutBuf b P.length, b, P.length, 0, idxI, idxJ⟩) =
      (Memory.spec 0).clientState s6 (squaresTransitionProg (b, P.length)))
    (hres_c : (Memory.spec 0).clientResult s
        (squaresStepProg ⟨0, sqOutBuf b P.length, b, P.length, 0, idxI, idxJ⟩) =
      (Memory.spec 0).clientResult s6 (squaresTransitionProg (b, P.length)))
    (hval_imp : (Memory.spec w).ValidHistory s6
        ((Memory.spec w).clientHistory s6 (squaresTransitionProg (b, P.length))) →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s
          (squaresStepProg ⟨0, sqOutBuf b P.length, b, P.length, 0, idxI, idxJ⟩)))
    (hcost_tr : memoryCost
        (squaresStepProg ⟨0, sqOutBuf b P.length, b, P.length, 0, idxI, idxJ⟩) s ≤
      260 * P.length + 15 + memoryCost (squaresTransitionProg (b, P.length)) s6) :
    ∃ (batches : List (List ℕ)) (cost : ℕ) (pairs₁ : List (ℕ × ℕ)),
      MemoryBatchRun squaresStepProg SquaresCursor.done SquaresCursor.outBuf SquaresStepSafe
        (fun _ _ ↦ 0) w ⟨0, sqOutBuf b P.length, b, P.length, 0, idxI, idxJ⟩ s
        batches cost (b + sqAllocSz P.length) ∧
      cost ≤ (310 * P.length + 30) +
        (Nat.sqrt P.length + 1) * (255 * P.length + 20) ∧
      pairs₁.Nodup ∧
      (∀ ab : ℕ × ℕ, ab ∈ pairs₁ ↔
        ∃ (ha : ab.1 < P.length) (hb : ab.2 < P.length),
          P[ab.1] 1 = P[ab.2] 1 ∧ P[ab.1] 0 < P[ab.2] 0 ∧
          ¬ sqIsShortCol P (P[ab.1] 0) ∧ ¬ sqIsShortCol P (P[ab.2] 0)) ∧
      decodeEnumeratedSets 4 P batches =
        (allPairsFrom (fun i ↦ s.mem (sqOrd b P.length + i))
          (fun i ↦ s.mem (sqRunEnd b P.length + i)) P.length idxI idxJ).flatMap
            (stage0DecodedPair P) ++ pairs₁.flatMap (stage1DecodedPair P) := by
  set n := P.length with hn_def
  let c : SquaresCursor := ⟨0, sqOutBuf b n, b, n, 0, idxI, idxJ⟩
  obtain ⟨hv_tr, hfr_s7, hwf_s7, hbuf_eq, hres_tr, hinv1, hp1_nd, hp1_len, hp1_iff, hc_tr⟩ :=
    squaresTransition_spec hnd hn hfit hwf_s6 hinv_s6.lbl
  let s7 := (Memory.spec 0).clientState s6 (squaresTransitionProg (b, n))
  let c' := (Memory.spec 0).clientResult s6 (squaresTransitionProg (b, n))
  let m := s7.mem (sqMetaM b n)
  have hres_tr' : c' = if m = 0 then ⟨1, sqOutBuf b n, b, n, 1, 0, 1⟩
      else ⟨0, sqOutBuf b n, b, n, 1, 0, 1⟩ := hres_tr
  have hc_tr' : memoryCost (squaresTransitionProg (b, n)) s6 ≤ 42 * n + 10 := hc_tr
  have hfr_s7' : s7.frontier = b + sqAllocSz n := hfr_s7
  have hst_c' : (Memory.spec 0).clientState s (squaresStepProg c) = s7 := hst_c
  have hres_c' : (Memory.spec 0).clientResult s (squaresStepProg c) = c' := hres_c
  have hcost_tr' : memoryCost (squaresStepProg c) s ≤
      260 * n + 15 + memoryCost (squaresTransitionProg (b, n)) s6 := hcost_tr
  have hval_c : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (squaresStepProg c)) := hval_imp hv_tr
  have hcost_c : memoryCost (squaresStepProg c) s ≤ 305 * n + 25 := by omega
  have hout_eq : outputList s7.mem (sqOutBuf b n) = outputList s6.mem (sqOutBuf b n) :=
    outputList_congr hout_len hbuf_eq
  by_cases hm0 : m = 0
  · have hc'_val : c' = ⟨1, sqOutBuf b n, b, n, 1, 0, 1⟩ := by
      rw [hres_tr']; simp only [hm0, ↓reduceIte]
    have hrun : MemoryBatchRun squaresStepProg SquaresCursor.done SquaresCursor.outBuf
        SquaresStepSafe (fun _ _ ↦ 0) w c s [outputList s7.mem (sqOutBuf b n)]
        ((memoryCost (squaresStepProg c) s + 0 + 1) + 0)
        (max (b + sqAllocSz n) (b + sqAllocSz n)) := by
      have hstep := MemoryBatchRun.step (stepProg := squaresStepProg)
        (doneOf := SquaresCursor.done) (outBufOf := SquaresCursor.outBuf)
        (safeStep := SquaresStepSafe) (workStep := fun _ _ ↦ 0) (w := w) (c := c) (s := s)
        rfl hsafe hval_c (.done (by rw [hres_c', hc'_val]; exact Nat.one_ne_zero))
      rw [hst_c', hres_c', hc'_val, hfr_s7'] at hstep
      exact hstep
    rw [max_self] at hrun
    refine ⟨_, _, _, hrun, by rw [← hn_def]; omega, hp1_nd, hp1_iff, ?_⟩
    have hp1_nil : allPairsFrom (fun i ↦ s7.mem (sqOrd b n + i))
        (fun i ↦ s7.mem (sqRunEnd b n + i)) m 0 1 = [] :=
      allPairsFrom_eq_nil_of_ge (by omega)
    rw [decodeEnumeratedSets_cons (by omega) P (by rw [hout_eq]; exact hdvd),
      decodeEnumeratedSets_nil, List.append_nil, hout_eq, hdec, ← hpairs_eq']
    change _ = _ ++ (allPairsFrom (fun i ↦ s7.mem (sqOrd b n + i))
      (fun i ↦ s7.mem (sqRunEnd b n + i)) m 0 1).flatMap (stage1DecodedPair P)
    rw [hp1_nil, List.flatMap_nil, List.append_nil]
  · have hc'_val : c' = ⟨0, sqOutBuf b n, b, n, 1, 0, 1⟩ := by
      rw [hres_tr']; simp only [hm0, ↓reduceIte]
    obtain ⟨b1, c1, hrun1, hc1_le, hdec1⟩ :=
      stage1_run_batches hn hfit (Nat.sqrt n) 0 1 s7 (Nat.zero_le _) le_rfl hwf_s7 hinv1
        (by simpa [Nat.mul_comm] using hp1_len)
    have hc1_le' : c1 ≤ (Nat.sqrt n + 1) * (255 * n + 20) := hc1_le
    have hrun : MemoryBatchRun squaresStepProg SquaresCursor.done SquaresCursor.outBuf
        SquaresStepSafe (fun _ _ ↦ 0) w c s (outputList s7.mem (sqOutBuf b n) :: b1)
        ((memoryCost (squaresStepProg c) s + 0 + 1) + c1)
        (max (b + sqAllocSz n) (b + sqAllocSz n)) := by
      have hstep := MemoryBatchRun.step (stepProg := squaresStepProg)
        (doneOf := SquaresCursor.done) (outBufOf := SquaresCursor.outBuf)
        (safeStep := SquaresStepSafe) (workStep := fun _ _ ↦ 0) (w := w) (c := c) (s := s)
        rfl hsafe hval_c (by rw [hst_c', hres_c', hc'_val]; exact hrun1)
      rw [hst_c', hres_c', hc'_val, hfr_s7'] at hstep
      exact hstep
    rw [max_self] at hrun
    refine ⟨_, _, _, hrun, by rw [← hn_def]; omega, hp1_nd, hp1_iff, ?_⟩
    rw [decodeEnumeratedSets_cons (by omega) P (by rw [hout_eq]; exact hdvd), hout_eq,
      hdec, hdec1, ← hpairs_eq']

private theorem stage0_run_batches {w : ℕ} {P : List (Fin 2 → ℤ)} {b : ℕ}
    (hnd : P.Nodup) (hn : 0 < P.length) (hfit : Fits w (b + sqAllocSz P.length + 40)) :
    ∀ k idxI idxJ (s : Memory.State),
      idxI ≤ P.length → idxI + 1 ≤ idxJ →
      Memory.WellFormed w s →
      Stage0StateInv P b s →
      (allPairsFrom (fun i ↦ s.mem (sqOrd b P.length + i))
        (fun i ↦ s.mem (sqRunEnd b P.length + i)) P.length idxI idxJ).length ≤ k * P.length →
      ∃ (batches : List (List ℕ)) (cost : ℕ) (pairs₁ : List (ℕ × ℕ)),
        MemoryBatchRun squaresStepProg SquaresCursor.done SquaresCursor.outBuf SquaresStepSafe
          (fun _ _ ↦ 0) w ⟨0, sqOutBuf b P.length, b, P.length, 0, idxI, idxJ⟩ s
          batches cost (b + sqAllocSz P.length) ∧
        cost ≤ (k + 1) * (310 * P.length + 30) +
          (Nat.sqrt P.length + 1) * (255 * P.length + 20) ∧
        pairs₁.Nodup ∧
        (∀ ab : ℕ × ℕ, ab ∈ pairs₁ ↔
          ∃ (ha : ab.1 < P.length) (hb : ab.2 < P.length),
            P[ab.1] 1 = P[ab.2] 1 ∧ P[ab.1] 0 < P[ab.2] 0 ∧
            ¬ sqIsShortCol P (P[ab.1] 0) ∧ ¬ sqIsShortCol P (P[ab.2] 0)) ∧
        decodeEnumeratedSets 4 P batches =
          (allPairsFrom (fun i ↦ s.mem (sqOrd b P.length + i))
            (fun i ↦ s.mem (sqRunEnd b P.length + i)) P.length idxI idxJ).flatMap
              (stage0DecodedPair P) ++ pairs₁.flatMap (stage1DecodedPair P) := by
  intro k
  induction k with
  | zero =>
    intro idxI idxJ s hi hij hwf hinv hlen
    set n := P.length with hn_def
    obtain ⟨s6, nextI, nextJ, q, hsafe, _, hwf_s6, hinv_s6, _, _, _, hdone_or, hout_len,
      ⟨head, hhead_len, hpairs_eq, hdvd, hdec⟩, _, htr⟩ :=
      stage0_step_core hn hfit hi hij hwf hinv
    have hrem_nil : allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
        (fun i ↦ s.mem (sqRunEnd b n + i)) n idxI idxJ = [] :=
      List.eq_nil_of_length_eq_zero (by omega)
    have hq0 : head.length = 0 := by
      have h := congrArg List.length hpairs_eq
      change (allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
        (fun i ↦ s.mem (sqRunEnd b n + i)) n idxI idxJ).length = _ at h
      rw [hrem_nil, List.length_nil, List.length_append] at h
      omega
    have hni_n : nextI = n := by
      rcases hdone_or with h1 | h2
      · exact h1
      · omega
    have htail_nil : allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
        (fun i ↦ s.mem (sqRunEnd b n + i)) n nextI nextJ = [] :=
      allPairsFrom_eq_nil_of_ge hni_n.ge
    rw [htail_nil, List.append_nil] at hpairs_eq
    obtain ⟨hst_c, hres_c, hval_imp, hcost_tr⟩ := htr hni_n
    obtain ⟨batches, cost, pairs₁, hrun, hc, hp1_nd, hp1_iff, hdec_all⟩ :=
      stage0_finish_to_stage1 hnd hn hfit hsafe hwf_s6 hinv_s6 hout_len hpairs_eq hdvd hdec
        hst_c hres_c hval_imp hcost_tr
    exact ⟨batches, cost, pairs₁, hrun, by simpa using hc, hp1_nd, hp1_iff, hdec_all⟩
  | succ k ih =>
    intro idxI idxJ s hi hij hwf hinv hlen
    set n := P.length with hn_def
    let c : SquaresCursor := ⟨0, sqOutBuf b n, b, n, 0, idxI, idxJ⟩
    obtain ⟨s6, nextI, nextJ, q, hsafe, hfr_s6, hwf_s6, hinv_s6, hpres_s6,
      hni_le, hnj_ge, hdone_or, hout_len,
      ⟨head, hhead_len, hpairs_eq, hdvd, hdec⟩, hcont, htr⟩ :=
      stage0_step_core hn hfit hi hij hwf hinv
    by_cases hlt_n : nextI < n
    · have hq_n : head.length = n := by
        rcases hdone_or with h1 | h2
        · omega
        · omega
      obtain ⟨hst_c, hres_c, hval_c, hcost_c⟩ := hcont hlt_n
      have htail_eq : allPairsFrom (fun i ↦ s6.mem (sqOrd b n + i))
          (fun i ↦ s6.mem (sqRunEnd b n + i)) n nextI nextJ =
          allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
            (fun i ↦ s.mem (sqRunEnd b n + i)) n nextI nextJ :=
        allPairsFrom_congr (fun t ht ↦ by rw [(hpres_s6 t ht).2]; exact (hinv.re_b t ht).2)
          (fun t ht ↦ (hpres_s6 t ht).1) (fun t ht ↦ (hpres_s6 t ht).2)
      have hlen_tail : (allPairsFrom (fun i ↦ s6.mem (sqOrd b n + i))
          (fun i ↦ s6.mem (sqRunEnd b n + i)) n nextI nextJ).length ≤ k * n := by
        rw [htail_eq]
        have h := congrArg List.length hpairs_eq
        change (allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
          (fun i ↦ s.mem (sqRunEnd b n + i)) n idxI idxJ).length =
          (head ++ allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
            (fun i ↦ s.mem (sqRunEnd b n + i)) n nextI nextJ).length at h
        rw [List.length_append, hq_n] at h
        have hmul : (k + 1) * n = k * n + n := by ring
        omega
      obtain ⟨restB, restC, pairs₁, hrest_run, hrest_c, hp1_nd, hp1_iff, hrest_dec⟩ :=
        ih nextI nextJ s6 hni_le hnj_ge hwf_s6 hinv_s6 hlen_tail
      have hrest_c' : restC ≤ (k + 1) * (310 * n + 30) + (Nat.sqrt n + 1) * (255 * n + 20) :=
        hrest_c
      have hrun : MemoryBatchRun squaresStepProg SquaresCursor.done SquaresCursor.outBuf
          SquaresStepSafe (fun _ _ ↦ 0) w c s (outputList s6.mem (sqOutBuf b n) :: restB)
          ((memoryCost (squaresStepProg c) s + 0 + 1) + restC)
          (max (b + sqAllocSz n) (b + sqAllocSz n)) := by
        have hstep := MemoryBatchRun.step (stepProg := squaresStepProg)
          (doneOf := SquaresCursor.done) (outBufOf := SquaresCursor.outBuf)
          (safeStep := SquaresStepSafe) (workStep := fun _ _ ↦ 0) (w := w) (c := c) (s := s)
          rfl hsafe hval_c (by rw [hst_c, hres_c]; exact hrest_run)
        rw [hst_c, hres_c, hfr_s6] at hstep
        exact hstep
      rw [max_self] at hrun
      refine ⟨_, _, pairs₁, hrun, ?_, hp1_nd, hp1_iff, ?_⟩
      · have hcost_c' : memoryCost (squaresStepProg c) s ≤ 260 * n + 15 := hcost_c
        have hmul : (k + 1 + 1) * (310 * n + 30) = (k + 1) * (310 * n + 30) + (310 * n + 30) := by
          ring
        rw [← hn_def]; omega
      · rw [decodeEnumeratedSets_cons (by omega) P hdvd, hdec, hrest_dec, htail_eq,
          hpairs_eq, List.flatMap_append, List.append_assoc]
    · have hni_n : nextI = n := by omega
      have htail_nil : allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
          (fun i ↦ s.mem (sqRunEnd b n + i)) n nextI nextJ = [] :=
        allPairsFrom_eq_nil_of_ge hni_n.ge
      rw [htail_nil, List.append_nil] at hpairs_eq
      obtain ⟨hst_c, hres_c, hval_imp, hcost_tr⟩ := htr hni_n
      obtain ⟨batches, cost, pairs₁, hrun, hc, hp1_nd, hp1_iff, hdec_all⟩ :=
        stage0_finish_to_stage1 hnd hn hfit hsafe hwf_s6 hinv_s6 hout_len hpairs_eq hdvd hdec
          hst_c hres_c hval_imp hcost_tr
      have hc' : cost ≤ (310 * n + 30) + (Nat.sqrt n + 1) * (255 * n + 20) := hc
      have hmul : (k + 1 + 1) * (310 * n + 30) = (k + 1) * (310 * n + 30) + (310 * n + 30) := by
        ring
      exact ⟨batches, cost, pairs₁, hrun, by rw [← hn_def]; omega, hp1_nd, hp1_iff, hdec_all⟩

/-! ### Initialization Certificate (`squaresInitProg`) -/

private theorem squaresInit_spec_pos {w : ℕ} {P : List (Fin 2 → ℤ)}
    (hnd : P.Nodup) (hn : 0 < P.length)
    (hfit : Fits w (60 * (P.length + maxCoordMag P + 1))) :
    let words := encodePoints P
    let s := Memory.State.init words
    let b := s.frontier
    let n := P.length
    let c₀ := (Memory.spec 0).clientResult s (squaresInitProg ())
    let s₀ := (Memory.spec 0).clientState s (squaresInitProg ())
    let pairs₀ := allPairsFrom (fun i ↦ s₀.mem (sqOrd b n + i))
      (fun i ↦ s₀.mem (sqRunEnd b n + i)) n 0 1
    SquaresInitSafe w () s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (squaresInitProg ())) ∧
    c₀ = ⟨0, sqOutBuf b n, b, n, 0, 0, 1⟩ ∧
    s₀.frontier = b + sqAllocSz n ∧
    Memory.WellFormed w s₀ ∧
    Stage0StateInv P b s₀ ∧
    pairs₀.Nodup ∧
    pairs₀.length ≤ n * Nat.sqrt n ∧
    (∀ ab, ab ∈ pairs₀ ↔
      ∃ (ha : ab.1 < n) (hb : ab.2 < n),
        P[ab.1] 0 = P[ab.2] 0 ∧ P[ab.1] 1 < P[ab.2] 1 ∧ sqIsShortCol P (P[ab.1] 0)) ∧
    memoryCost (squaresInitProg ()) s ≤ 350 * (n * Nat.sqrt n + 1) := by
  dsimp only
  let words := encodePoints P
  let s := Memory.State.init words
  let b := s.frontier
  set n := P.length
  have hn_s : s.mem 1 = n := mem_init_encodePoints_len P
  have hb_eq : b = n * 2 + 2 := frontier_init_encodePoints P
  have hfit_b : Fits w (b + sqAllocSz n + 40) :=
    hfit.of_le (by simp only [sqAllocSz_size]; omega)
  have hwf : Memory.WellFormed w s :=
    Memory.wellFormed_init (inputFits_encodePoints P
      (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega)))
      (by rw [encodePoints_length]; exact hfit.of_le (by omega))
  let px : ℕ → ℤ := fun i ↦ if hi : i < n then P[i] 0 else 0
  let py : ℕ → ℤ := fun i ↦ if hi : i < n then P[i] 1 else 0
  have hin : ∀ i < n, s.mem (2 + 2 * i) = Signed.encode (px i) ∧
      s.mem (2 + 2 * i + 1) = Signed.encode (py i) := fun i hi ↦ by
    have h0 := mem_init_encodePoints_coord P hi (show 0 < 2 by omega)
    have h1 := mem_init_encodePoints_coord P hi (show 1 < 2 by omega)
    have ha0 : 2 + (i * 2 + 0) = 2 + 2 * i := by omega
    have ha1 : 2 + (i * 2 + 1) = 2 + 2 * i + 1 := by omega
    rw [ha0] at h0; rw [ha1] at h1
    simp only [px, py, hi, ↓reduceDIte]
    exact ⟨h0, h1⟩
  have hinF : ∀ i < n, Fits w (Signed.encode (px i) + Signed.encode (py i) + 3) := fun i hi ↦ by
    have h0 := natAbs_coord_le_maxCoordMag (List.getElem_mem hi) (0 : Fin 2)
    have h1 := natAbs_coord_le_maxCoordMag (List.getElem_mem hi) (1 : Fin 2)
    simp only [px, py, hi, ↓reduceDIte]
    exact hfit.of_le (by unfold Signed.encode; split_ifs <;> omega)
  have hsafe_init : SquaresInitSafe w () s := by
    refine ⟨by rw [hn_s]; omega, by rw [hn_s]; exact hfit_b, fun i hi ↦ ?_⟩
    rw [hn_s] at hi
    obtain ⟨h0, h1⟩ := hin i hi
    exact ⟨⟨px i, py i, h0, h1⟩, by rw [h0, h1]; exact hinF i hi⟩
  have hch := sqInit_phases (w := w) (s := s) px py (by rw [hn_s]; omega)
    (by rw [hn_s]; omega) (by rw [hn_s]; exact hfit_b.of_le (by simp only [sqAllocSz_size]; omega))
    (by rw [hn_s]; exact hin) (by rw [hn_s]; exact hinF) hwf
  rw [hn_s] at hch
  let s1 : Memory.State := ⟨clear s.mem b (sqAllocSz n), b + sqAllocSz n⟩
  have hs1_wf : Memory.WellFormed w s1 := by
    refine ⟨hfit_b.of_le (by simp only [s1, sqAllocSz_size]; omega), fun a ↦ ?_⟩
    by_cases ho : (Block.mk b (sqAllocSz n)).Owns a
    · simp only [s1, clear_of_owns ho]; exact fits_zero w
    · simp only [s1, clear_of_not_owns ho]; exact hwf.2 a
  have hin1 : ∀ i < n, s1.mem (2 + 2 * i) = Signed.encode (px i) ∧
      s1.mem (2 + 2 * i + 1) = Signed.encode (py i) := fun i hi ↦ by
    have hno0 : ¬ (Block.mk b (sqAllocSz n)).Owns (2 + 2 * i) := by
      simp only [Block.Owns]; omega
    have hno1 : ¬ (Block.mk b (sqAllocSz n)).Owns (2 + 2 * i + 1) := by
      simp only [Block.Owns]; omega
    simp only [s1, clear_of_not_owns hno0, clear_of_not_owns hno1]
    exact hin i hi
  have hin1F : ∀ i < n, Fits w (Signed.encode (px i)) ∧ Fits w (Signed.encode (py i)) ∧
      Fits w (Signed.encode (px i + py i)) ∧ Fits w (Signed.encode (py i - px i)) := fun i hi ↦ by
    have hf := hinF i hi
    refine ⟨hf.of_le (by omega), hf.of_le (by omega), hf.of_le ?_, hf.of_le ?_⟩ <;>
      (unfold Signed.encode; split_ifs <;> omega)
  obtain ⟨hv_raw, _, _, hc_raw⟩ := fillRawSquaresProg_spec (w := w) (s := s1) b n px py
    (by omega) (by simp only [s1, sqAllocSz_size]; omega) hin1 hin1F
  let s2 := (Memory.spec 0).clientState s1 (fillRawSquaresProg (b, n))
  have hs2_wf : Memory.WellFormed w s2 := wellFormed_clientState _ hs1_wf hv_raw
  obtain ⟨hv_cX, _, _, _, _, hc_cX⟩ := compressProg_spec (w := w)
    ⟨sqRawX b n, sqOrd b n, sqTmp b n, sqLblX b n, n⟩ hch.1 hs2_wf
    (hfit_b.of_le (by simp only [sqAllocSz_size]; omega))
  let s3 := (Memory.spec 0).clientState s2
    (compressProg ⟨sqRawX b n, sqOrd b n, sqTmp b n, sqLblX b n, n⟩)
  have hs3_wf : Memory.WellFormed w s3 := wellFormed_clientState _ hs2_wf hv_cX
  obtain ⟨hv_cY, _, _, _, _, hc_cY⟩ := compressProg_spec (w := w)
    ⟨sqRawY b n, sqOrd b n, sqTmp b n, sqLblY b n, n⟩ hch.2.1 hs3_wf
    (hfit_b.of_le (by simp only [sqAllocSz_size]; omega))
  let s4 := (Memory.spec 0).clientState s3
    (compressProg ⟨sqRawY b n, sqOrd b n, sqTmp b n, sqLblY b n, n⟩)
  have hs4_wf : Memory.WellFormed w s4 := wellFormed_clientState _ hs3_wf hv_cY
  obtain ⟨hv_cS, _, _, _, _, hc_cS⟩ := compressProg_spec (w := w)
    ⟨sqRawS b n, sqOrd b n, sqTmp b n, sqLblS b n, n⟩ hch.2.2.1 hs4_wf
    (hfit_b.of_le (by simp only [sqAllocSz_size]; omega))
  let s5 := (Memory.spec 0).clientState s4
    (compressProg ⟨sqRawS b n, sqOrd b n, sqTmp b n, sqLblS b n, n⟩)
  have hs5_wf : Memory.WellFormed w s5 := wellFormed_clientState _ hs4_wf hv_cS
  obtain ⟨hv_cD, _, _, _, _, hc_cD⟩ := compressProg_spec (w := w)
    ⟨sqRawD b n, sqOrd b n, sqTmp b n, sqLblD b n, n⟩ hch.2.2.2.1 hs5_wf
    (hfit_b.of_le (by simp only [sqAllocSz_size]; omega))
  let s6 := (Memory.spec 0).clientState s5
    (compressProg ⟨sqRawD b n, sqOrd b n, sqTmp b n, sqLblD b n, n⟩)
  have hs6_wf : Memory.WellFormed w s6 := wellFormed_clientState _ hs5_wf hv_cD
  have hs6_fr : s6.frontier = b + sqAllocSz n := hch.2.2.2.2.2.2.1
  have hs6_lbl_lt := hch.2.2.2.2.2.2.2.1
  have hs6_lbl_rel := hch.2.2.2.2.2.2.2.2
  obtain ⟨hv_rt, hs7_eq, hr_eq, hc_rt⟩ := intRootProg_spec (w := w) (s := s6) ⟨2, n⟩
    (by rw [hs6_fr]; simp only [sqAllocSz_size]; omega)
  let s7 := (Memory.spec 0).clientState s6 (intRootProg ⟨2, n⟩)
  let r := (Memory.spec 0).clientResult s6 (intRootProg ⟨2, n⟩)
  have hs7_s6 : s7 = s6 := hs7_eq
  have hr_sqrt : r = Nat.sqrt n := by simpa [r, intRoot_two] using hr_eq
  have hs7_wf : Memory.WellFormed w s7 := hs7_s6.symm ▸ hs6_wf
  obtain ⟨hv_io, hm_io, hio_v, hc_io⟩ := initIotaProg_spec (w := w) (s := s7) ⟨sqOrd b n, n⟩
    (by rw [hs7_s6, hs6_fr]; simp only [sqOrd_addr, sqAllocSz_size]; omega)
    (hfit_b.of_le (by simp only [sqAllocSz_size]; omega))
  let s8 := (Memory.spec 0).clientState s7 (initIotaProg ⟨sqOrd b n, n⟩)
  have hs8_wf : Memory.WellFormed w s8 := wellFormed_clientState _ hs7_wf hv_io
  have hs8_fr : s8.frontier = b + sqAllocSz n := by rw [hm_io.1, hs7_s6, hs6_fr]
  let sbArgs : SortBy2KeysArgs :=
    ⟨sqOrd b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n, sqLblX b n, sqLblY b n, n, n⟩
  obtain ⟨hv_sb, hs9_fr_eq, hs9_frame, ⟨σ, hσ_eq, hσ_sort⟩, hc_sb⟩ :=
    sortBy2KeysProg_spec (w := w) sbArgs hch.2.2.2.2.1 hs8_wf
      (hfit_b.of_le (by simp only [sbArgs, sqAllocSz_size]; omega))
      (hfit_b.of_le (by simp only [sbArgs, sqLblX_addr, sqAllocSz_size]; omega))
      (hfit_b.of_le (by simp only [sbArgs, sqLblY_addr, sqAllocSz_size]; omega))
  dsimp only [sbArgs] at hs9_frame hσ_eq hσ_sort hc_sb
  let s9 := (Memory.spec 0).clientState s8 (sortBy2KeysProg sbArgs)
  have hs9_wf : Memory.WellFormed w s9 := wellFormed_clientState _ hs8_wf hv_sb
  have hs9_fr : s9.frontier = b + sqAllocSz n := hs9_fr_eq.trans hs8_fr
  let mrArgs : MarkRunsArgs := ⟨sqOrd b n, sqLblX b n, sqIsShort b n, sqRunEnd b n, n, n, r⟩
  obtain ⟨hv_mr, hm_mr, hmr_res, hc_mr⟩ := markRunsProg_spec (w := w) mrArgs hch.2.2.2.2.2.1
    (hfit_b.of_le (by simp only [mrArgs, sqAllocSz_size]; omega))
    (hfit_b.of_le (by omega))
  dsimp only [mrArgs] at hm_mr hmr_res hc_mr
  let s10 := (Memory.spec 0).clientState s9 (markRunsProg mrArgs)
  have hs10_wf : Memory.WellFormed w s10 := wellFormed_clientState _ hs9_wf hv_mr
  have hs10_fr : s10.frontier = b + sqAllocSz n := hm_mr.1.trans hs9_fr
  let s11 : Memory.State := ⟨Function.update s10.mem (sqMetaM b n) n, s10.frontier⟩
  let s12 : Memory.State := ⟨Function.update s11.mem (sqOutBuf b n) 0, s11.frontier⟩
  have hs12_fr : s12.frontier = b + sqAllocSz n := hs10_fr
  have hs12_wf : Memory.WellFormed w s12 := by
    refine ⟨hfit_b.of_le (by
        dsimp only [s12, s11]; rw [hs10_fr]; simp only [sqAllocSz_size]; omega),
      fun a ↦ ?_⟩
    by_cases h1 : a = sqOutBuf b n
    · subst h1; simp only [s12, Function.update_self]; exact fits_zero w
    · simp only [s12, Function.update_of_ne h1]
      by_cases h2 : a = sqMetaM b n
      · subst h2; simpa [s11] using hfit_b.of_le (by simp only [sqAllocSz_size]; omega)
      · simp only [s11, Function.update_of_ne h2]; exact hs10_wf.2 a
  have hst_all : (Memory.spec 0).clientState s (squaresInitProg ()) = s12 := by
    rw [squaresInitProg_eq]
    rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hn_s,
      StateTransitionSpec.clientState_bind, clientState_alloc, clientResult_alloc]
    change (Memory.spec 0).clientState s1 (if n = 0 then _ else _) = s12
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, clientState_bind_write, clientState_bind_write,
      StateTransitionSpec.clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s (squaresInitProg ()) =
      ⟨0, sqOutBuf b n, b, n, 0, 0, 1⟩ := by
    rw [squaresInitProg_eq]
    rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hn_s,
      StateTransitionSpec.clientResult_bind, clientState_alloc, clientResult_alloc]
    change (Memory.spec 0).clientResult s1 (if n = 0 then _ else _) = _
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, clientResult_bind_write, clientResult_bind_write,
      StateTransitionSpec.clientResult_pure]
  -- Preserve compressed labels `sqLblX..sqLblD` from `s6` to `s12`.
  have hlbl_s9 : ∀ a, a < sqOrd b n → s9.mem a = s6.mem a := fun a ha ↦ by
    rw [hs9_frame a (by simp only [sqOrd_addr] at ha ⊢; omega)
      (by simp only [sqOrd_addr, sqTmp_addr] at ha ⊢; omega)
      (by simp only [sqOrd_addr, sqCnt_addr] at ha ⊢; omega)
      (by simp only [sqOrd_addr, sqKeyPtrs_addr] at ha ⊢; omega),
      hm_io.2 a (by simp only [sqOrd_addr] at ha ⊢; omega), hs7_s6]
  have hlbl_s12 : ∀ a, a < sqOrd b n → s12.mem a = s6.mem a := fun a ha ↦ by
    have hne1 : a ≠ sqOutBuf b n := by simp only [sqOrd_addr, sqOutBuf_addr] at ha ⊢; omega
    have hne2 : a ≠ sqMetaM b n := by simp only [sqOrd_addr, sqMetaM_addr] at ha ⊢; omega
    simp only [s12, s11, Function.update_of_ne hne1, Function.update_of_ne hne2]
    rw [hm_mr.2 a (by simp only [sqOrd_addr, sqIsShort_addr] at ha ⊢; omega)
      (by simp only [sqOrd_addr, sqRunEnd_addr] at ha ⊢; omega)]
    exact hlbl_s9 a ha
  -- Characterize `ord` in `s9` and `s12` as the permutation `σ` of `Fin n`.
  have hs9_ord : ∀ i (hi : i < n), s9.mem (sqOrd b n + i) = (σ ⟨i, hi⟩).1 := fun i hi ↦ by
    rw [hσ_eq ⟨i, hi⟩, hio_v _ (σ ⟨i, hi⟩).2]
  have hs12_ord : ∀ i < n, s12.mem (sqOrd b n + i) = s9.mem (sqOrd b n + i) := fun i hi ↦ by
    have hne1 : sqOrd b n + i ≠ sqOutBuf b n := by simp only [sqOrd_addr, sqOutBuf_addr]; omega
    have hne2 : sqOrd b n + i ≠ sqMetaM b n := by simp only [sqOrd_addr, sqMetaM_addr]; omega
    simp only [s12, s11, Function.update_of_ne hne1, Function.update_of_ne hne2]
    exact hm_mr.2 _ (by simp only [sqOrd_addr, sqIsShort_addr]; omega)
      (by simp only [sqOrd_addr, sqRunEnd_addr]; omega)
  have hs12_is : ∀ i < n, s12.mem (sqIsShort b n + i) = s10.mem (sqIsShort b n + i) := fun i hi ↦ by
    simp only [s12, s11,
      Function.update_of_ne (by simp only [sqIsShort_addr, sqOutBuf_addr]; omega :
        sqIsShort b n + i ≠ sqOutBuf b n),
      Function.update_of_ne (by simp only [sqIsShort_addr, sqMetaM_addr]; omega :
        sqIsShort b n + i ≠ sqMetaM b n)]
  have hs12_re : ∀ i < n, s12.mem (sqRunEnd b n + i) = s10.mem (sqRunEnd b n + i) := fun i hi ↦ by
    simp only [s12, s11,
      Function.update_of_ne (by simp only [sqRunEnd_addr, sqOutBuf_addr]; omega :
        sqRunEnd b n + i ≠ sqOutBuf b n),
      Function.update_of_ne (by simp only [sqRunEnd_addr, sqMetaM_addr]; omega :
        sqRunEnd b n + i ≠ sqMetaM b n)]
  have hs8_lblX : ∀ v < n, s8.mem (sqLblX b n + v) = s6.mem (sqLblX b n + v) := fun v hv ↦ by
    rw [hm_io.2 _ (by simp only [sqLblX_addr, sqOrd_addr]; omega), hs7_s6]
  have hs8_lblY : ∀ v < n, s8.mem (sqLblY b n + v) = s6.mem (sqLblY b n + v) := fun v hv ↦ by
    rw [hm_io.2 _ (by simp only [sqLblY_addr, sqOrd_addr]; omega), hs7_s6]
  -- Monotonicity of `keyAt` and exact `sqColCard` equality for every `x`-run.
  let keyAt : ℕ → ℕ := fun i ↦ s9.mem (sqLblX b n + s9.mem (sqOrd b n + i))
  have hkeyAt_eq : ∀ i (hi : i < n), keyAt i = s6.mem (sqLblX b n + (σ ⟨i, hi⟩).1) := fun i hi ↦ by
    simp only [keyAt, hs9_ord i hi]
    have hσi : (σ ⟨i, hi⟩).1 < n := (σ ⟨i, hi⟩).2
    exact hlbl_s9 _ (by simp only [sqLblX_addr, sqOrd_addr]; omega)
  have hkeyAt_mono : ∀ a < n, ∀ c < n, a < c → keyAt a ≤ keyAt c := by
    intro a ha c hc hac
    have hs := hσ_sort ⟨a, ha⟩ ⟨c, hc⟩ hac
    dsimp only at hs
    rw [hs9_ord a ha, hs9_ord c hc, hs8_lblX _ (σ ⟨a, ha⟩).2, hs8_lblX _ (σ ⟨c, hc⟩).2] at hs
    rw [hkeyAt_eq a ha, hkeyAt_eq c hc]
    rcases hs with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hrun_len_eq : ∀ i (hi : i < n),
      runEndFn keyAt n (n - i) i - runStartFn keyAt i = sqColCard P (P[(σ ⟨i, hi⟩).1] 0) := by
    intro i hi
    rw [run_len_eq_filter_card hi hkeyAt_mono, sqColCard_eq]
    apply Finset.card_bij (fun j _ ↦ σ j)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hkeyAt_eq j.1 j.2, hkeyAt_eq i hi] at hj
      have h1 := (hs6_lbl_rel _ (σ j).2 _ (σ ⟨i, hi⟩).2).1.mp hj
      have hσj : (σ j).1 < n := (σ j).2
      have hσi : (σ ⟨i, hi⟩).1 < n := (σ ⟨i, hi⟩).2
      simpa only [px, hσj, hσi, ↓reduceDIte] using h1
    · intro j₁ _ j₂ _ h; exact σ.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨σ.symm p, ?_, Equiv.apply_symm_apply σ p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hkeyAt_eq (σ.symm p).1 (σ.symm p).2, hkeyAt_eq i hi, Equiv.apply_symm_apply]
      have hp' : p.1 < n := p.2
      have hσi : (σ ⟨i, hi⟩).1 < n := (σ ⟨i, hi⟩).2
      exact (hs6_lbl_rel p.1 hp' _ hσi).1.mpr (by simpa only [px, hp', hσi, ↓reduceDIte] using hp)
  have hlbl12 : SqLabelsInv P b s12 := by
    refine ⟨hs12_fr, fun p hp ↦ ?_, fun i hi j hj ↦ ?_, fun p hp ↦ ?_⟩
    · rw [hlbl_s12 _ (by simp only [sqLblX_addr, sqOrd_addr]; omega),
        hlbl_s12 _ (by simp only [sqLblY_addr, sqOrd_addr]; omega),
        hlbl_s12 _ (by simp only [sqLblS_addr, sqOrd_addr]; omega),
        hlbl_s12 _ (by simp only [sqLblD_addr, sqOrd_addr]; omega)]
      exact hs6_lbl_lt p hp
    · rw [hlbl_s12 _ (by simp only [sqLblX_addr, sqOrd_addr]; omega),
        hlbl_s12 _ (by simp only [sqLblX_addr, sqOrd_addr]; omega),
        hlbl_s12 _ (by simp only [sqLblY_addr, sqOrd_addr]; omega),
        hlbl_s12 _ (by simp only [sqLblY_addr, sqOrd_addr]; omega),
        hlbl_s12 _ (by simp only [sqLblS_addr, sqOrd_addr]; omega),
        hlbl_s12 _ (by simp only [sqLblS_addr, sqOrd_addr]; omega),
        hlbl_s12 _ (by simp only [sqLblD_addr, sqOrd_addr]; omega),
        hlbl_s12 _ (by simp only [sqLblD_addr, sqOrd_addr]; omega)]
      have hi' : i < n := hi
      have hj' : j < n := hj
      simpa only [px, py, hi', hj', ↓reduceDIte] using hs6_lbl_rel i hi' j hj'
    · rw [hs12_is p hp]
      let i := (σ.symm ⟨p, hp⟩).1
      have hi : i < n := (σ.symm ⟨p, hp⟩).2
      have hσp : σ ⟨i, hi⟩ = ⟨p, hp⟩ := Equiv.apply_symm_apply σ ⟨p, hp⟩
      have hord_i : s9.mem (sqOrd b n + i) = p := by rw [hs9_ord i hi, hσp]
      have h1 := (hmr_res i hi).1
      rw [hord_i] at h1
      change s10.mem (sqIsShort b n + p) =
        if runEndFn keyAt n (n - i) i - runStartFn keyAt i ≤ r then 1 else 0 at h1
      have hP_eq : P[(σ ⟨i, hi⟩).1] = P[p] := by congr 1; exact congrArg Fin.val hσp
      rw [h1, hrun_len_eq i hi, hr_sqrt, hP_eq]
      rfl
  have hre12_b : ∀ i < n, i + 1 ≤ s12.mem (sqRunEnd b n + i) ∧ s12.mem (sqRunEnd b n + i) ≤ n := by
    intro i hi
    rw [hs12_re i hi]
    have h2 := (hmr_res i hi).2
    change s10.mem (sqRunEnd b n + i) =
      if runEndFn keyAt n (n - i) i - runStartFn keyAt i ≤ r then
        runEndFn keyAt n (n - i) i
      else i + 1 at h2
    rw [h2]
    split_ifs
    · obtain ⟨hgt, hle, _⟩ := runEndFn_spec keyAt n (n - i) i hi (by omega)
      exact ⟨by omega, hle⟩
    · exact ⟨le_rfl, by omega⟩
  have hre12_diff : ∀ i < n, s12.mem (sqRunEnd b n + i) - (i + 1) ≤ Nat.sqrt n := by
    intro i hi
    rw [hs12_re i hi]
    have h2 := (hmr_res i hi).2
    change s10.mem (sqRunEnd b n + i) =
      if runEndFn keyAt n (n - i) i - runStartFn keyAt i ≤ r then
        runEndFn keyAt n (n - i) i
      else i + 1 at h2
    rw [h2, hr_sqrt]
    split_ifs with hsh
    · have hrs_le := (runStartFn_spec keyAt i).1
      omega
    · omega
  have hord12_inj : ∀ i < n, ∀ j < n,
      s12.mem (sqOrd b n + i) = s12.mem (sqOrd b n + j) → i = j := by
    intro i hi j hj heq
    rw [hs12_ord i hi, hs12_ord j hj, hs9_ord i hi, hs9_ord j hj] at heq
    exact congrArg Fin.val (σ.injective (Fin.ext heq))
  obtain ⟨hp0_nd, hp0_mem⟩ := allPairsFrom_nodup_and_mem hord12_inj hre12_b
  have hp0_iff : ∀ ab, ab ∈ allPairsFrom (fun i ↦ s12.mem (sqOrd b n + i))
      (fun i ↦ s12.mem (sqRunEnd b n + i)) n 0 1 ↔
      ∃ (ha : ab.1 < n) (hb : ab.2 < n),
        P[ab.1] 0 = P[ab.2] 0 ∧ P[ab.1] 1 < P[ab.2] 1 ∧ sqIsShortCol P (P[ab.1] 0) := by
    intro ab
    rw [hp0_mem]
    constructor
    · rintro ⟨i, hi, j, hij, hj_re, rfl⟩
      have hj : j < n := lt_of_lt_of_le hj_re (hre12_b i hi).2
      rw [hs12_ord i hi, hs12_ord j hj, hs9_ord i hi, hs9_ord j hj]
      have h2 := (hmr_res i hi).2
      rw [hs12_re i hi] at hj_re
      change s10.mem (sqRunEnd b n + i) =
        if runEndFn keyAt n (n - i) i - runStartFn keyAt i ≤ r then
          runEndFn keyAt n (n - i) i
        else i + 1 at h2
      rw [h2] at hj_re
      have hsh_cond : runEndFn keyAt n (n - i) i - runStartFn keyAt i ≤ r := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hj_re
        omega
      simp only [hsh_cond, ↓reduceIte] at hj_re
      have hkeq : keyAt j = keyAt i :=
        (run_interval_iff_keyEq hi hkeyAt_mono j hj).mp
          ⟨(runStartFn_spec keyAt i).1.trans hij.le, hj_re⟩
      have hx_lbl : s6.mem (sqLblX b n + (σ ⟨i, hi⟩).1) = s6.mem (sqLblX b n + (σ ⟨j, hj⟩).1) := by
        rw [← hkeyAt_eq i hi, ← hkeyAt_eq j hj]; exact hkeq.symm
      have hσi : (σ ⟨i, hi⟩).1 < n := (σ ⟨i, hi⟩).2
      have hσj : (σ ⟨j, hj⟩).1 < n := (σ ⟨j, hj⟩).2
      have hx_eq : P[(σ ⟨i, hi⟩).1] 0 = P[(σ ⟨j, hj⟩).1] 0 := by
        have h1 := (hs6_lbl_rel _ hσi _ hσj).1.mp hx_lbl
        simpa only [px, hσi, hσj, ↓reduceDIte] using h1
      have hy_lt : P[(σ ⟨i, hi⟩).1] 1 < P[(σ ⟨j, hj⟩).1] 1 := by
        have hs := hσ_sort ⟨i, hi⟩ ⟨j, hj⟩ hij
        dsimp only at hs
        rw [hs9_ord i hi, hs9_ord j hj, hs8_lblX _ hσi, hs8_lblX _ hσj,
          hs8_lblY _ hσi, hs8_lblY _ hσj] at hs
        rcases hs with hlt_x | ⟨_, hlt_y⟩ | ⟨_, heq_y, _⟩
        · omega
        · have h1 := (hs6_lbl_rel _ hσi _ hσj).2.2.2.1.mp hlt_y
          simpa only [py, hσi, hσj, ↓reduceDIte] using h1
        · have hy_eq : P[(σ ⟨i, hi⟩).1] 1 = P[(σ ⟨j, hj⟩).1] 1 := by
            have h1 := (hs6_lbl_rel _ hσi _ hσj).2.2.1.mp heq_y
            simpa only [py, hσi, hσj, ↓reduceDIte] using h1
          have hpt : P[(σ ⟨i, hi⟩).1] = P[(σ ⟨j, hj⟩).1] := by
            funext k; fin_cases k <;> assumption
          have hidx := (List.Nodup.getElem_inj_iff hnd).mp hpt
          have := congrArg Fin.val (σ.injective (Fin.ext hidx))
          omega
      have hsh : sqIsShortCol P (P[(σ ⟨i, hi⟩).1] 0) := by
        rw [sqIsShortCol_iff, ← hrun_len_eq i hi, ← hr_sqrt]
        exact hsh_cond
      exact ⟨(σ ⟨i, hi⟩).2, (σ ⟨j, hj⟩).2, hx_eq, hy_lt, hsh⟩
    · rintro ⟨ha, hb, hx, hy, hsh⟩
      let i := (σ.symm ⟨ab.1, ha⟩).1
      let j := (σ.symm ⟨ab.2, hb⟩).1
      have hi : i < n := (σ.symm ⟨ab.1, ha⟩).2
      have hj : j < n := (σ.symm ⟨ab.2, hb⟩).2
      have hip : (σ ⟨i, hi⟩).1 = ab.1 := congrArg Fin.val (Equiv.apply_symm_apply σ ⟨ab.1, ha⟩)
      have hjp : (σ ⟨j, hj⟩).1 = ab.2 := congrArg Fin.val (Equiv.apply_symm_apply σ ⟨ab.2, hb⟩)
      have hij : i < j := by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with he | hji
        · have hfin : (⟨i, hi⟩ : Fin n) = ⟨j, hj⟩ := Fin.ext he.symm
          have h1 : ab.1 = ab.2 := by rw [← hip, ← hjp, hfin]
          have hpt : P[ab.1] 1 = P[ab.2] 1 := by
            rcases ab with ⟨a1, a2⟩; dsimp only at h1 ⊢; subst h1; rfl
          omega
        · have hs := hσ_sort ⟨j, hj⟩ ⟨i, hi⟩ hji
          dsimp only at hs
          rw [hs9_ord j hj, hs9_ord i hi, hs8_lblX _ (σ ⟨j, hj⟩).2, hs8_lblX _ (σ ⟨i, hi⟩).2,
            hs8_lblY _ (σ ⟨j, hj⟩).2, hs8_lblY _ (σ ⟨i, hi⟩).2, hip, hjp] at hs
          have hxeq : s6.mem (sqLblX b n + ab.2) = s6.mem (sqLblX b n + ab.1) :=
            (hs6_lbl_rel ab.2 hb ab.1 ha).1.mpr
              (by simpa only [px, ha, hb, ↓reduceDIte] using hx.symm)
          have hylt : s6.mem (sqLblY b n + ab.1) < s6.mem (sqLblY b n + ab.2) :=
            (hs6_lbl_rel ab.1 ha ab.2 hb).2.2.2.1.mpr
              (by simpa only [py, ha, hb, ↓reduceDIte] using hy)
          rcases hs with h1 | ⟨_, h2⟩ | ⟨_, h2, _⟩ <;> omega
      have hkeq : keyAt j = keyAt i := by
        rw [hkeyAt_eq j hj, hkeyAt_eq i hi, hip, hjp]
        exact (hs6_lbl_rel ab.2 hb ab.1 ha).1.mpr
          (by simpa only [px, ha, hb, ↓reduceDIte] using hx.symm)
      have hsh_cond : runEndFn keyAt n (n - i) i - runStartFn keyAt i ≤ r := by
        have hP_eq : P[(σ ⟨i, hi⟩).1] = P[ab.1] := by congr 1
        rw [hrun_len_eq i hi, hP_eq, hr_sqrt]; exact hsh
      have hj_re : j < s12.mem (sqRunEnd b n + i) := by
        rw [hs12_re i hi]
        have h2 := (hmr_res i hi).2
        change s10.mem (sqRunEnd b n + i) =
          if runEndFn keyAt n (n - i) i - runStartFn keyAt i ≤ r then
            runEndFn keyAt n (n - i) i
          else i + 1 at h2
        rw [h2]; simp only [hsh_cond, ↓reduceIte]
        exact ((run_interval_iff_keyEq hi hkeyAt_mono j hj).mpr hkeq).2
      exact ⟨i, hi, j, hij, hj_re, by rw [hs12_ord i hi, hs12_ord j hj, hs9_ord i hi, hs9_ord j hj,
        hip, hjp]⟩
  -- Cost bound: `O(n log n) ≤ 350 * (n * √n + 1)` via `natLog_le_mul_intRoot_succ`.
  have hcost_all : memoryCost (squaresInitProg ()) s ≤ 350 * (n * Nat.sqrt n + 1) := by
    rw [squaresInitProg_eq]
    rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hn_s,
      memoryCost_bind', memoryCost_alloc, clientState_alloc, clientResult_alloc]
    have hn0 : n ≠ 0 := by omega
    have hif : memoryCost
        (if n = 0 then do
          Memory.write (sqOutBuf b n) 0
          pure (⟨1, sqOutBuf b n, b, 0, 0, 0, 1⟩ : SquaresCursor)
        else do
          fillRawSquaresProg (b, n)
          compressProg ⟨sqRawX b n, sqOrd b n, sqTmp b n, sqLblX b n, n⟩
          compressProg ⟨sqRawY b n, sqOrd b n, sqTmp b n, sqLblY b n, n⟩
          compressProg ⟨sqRawS b n, sqOrd b n, sqTmp b n, sqLblS b n, n⟩
          compressProg ⟨sqRawD b n, sqOrd b n, sqTmp b n, sqLblD b n, n⟩
          let r' ← intRootProg ⟨2, n⟩
          initIotaProg ⟨sqOrd b n, n⟩
          sortBy2KeysProg sbArgs
          markRunsProg ⟨sqOrd b n, sqLblX b n, sqIsShort b n, sqRunEnd b n, n, n, r'⟩
          Memory.write (sqMetaM b n) n
          Memory.write (sqOutBuf b n) 0
          pure (⟨0, sqOutBuf b n, b, n, 0, 0, 1⟩ : SquaresCursor)) s1 =
        memoryCost (fillRawSquaresProg (b, n)) s1 +
        memoryCost (compressProg ⟨sqRawX b n, sqOrd b n, sqTmp b n, sqLblX b n, n⟩) s2 +
        memoryCost (compressProg ⟨sqRawY b n, sqOrd b n, sqTmp b n, sqLblY b n, n⟩) s3 +
        memoryCost (compressProg ⟨sqRawS b n, sqOrd b n, sqTmp b n, sqLblS b n, n⟩) s4 +
        memoryCost (compressProg ⟨sqRawD b n, sqOrd b n, sqTmp b n, sqLblD b n, n⟩) s5 +
        memoryCost (intRootProg ⟨2, n⟩) s6 +
        memoryCost (initIotaProg ⟨sqOrd b n, n⟩) s7 +
        memoryCost (sortBy2KeysProg sbArgs) s8 +
        memoryCost (markRunsProg mrArgs) s9 + 2 := by
      simp only [hn0, ↓reduceIte]
      rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
        memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
        memoryCost_bind', memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, memoryCost_pure]
      ring
    change 1 + (sqAllocSz n + 1 + _) ≤ 350 * (n * Nat.sqrt n + 1)
    rw [hif]
    have hlog : Nat.log 2 (n + 1) ≤ 2 * (Nat.sqrt n + 1) := by
      simpa [intRoot_two] using natLog_le_mul_intRoot_succ (d := 2) (n := n) (by omega)
    have hsq1 : 1 ≤ Nat.sqrt n := by
      have := Nat.sqrt_le_sqrt (show 1 ≤ n by omega); simpa using this
    have hmul_log : (Nat.log 2 (n + 1) + 1) * (8 * n + 1) ≤ 45 * (n * Nat.sqrt n) := by
      have h1 : Nat.log 2 (n + 1) + 1 ≤ 5 * Nat.sqrt n := by omega
      have h2 : 8 * n + 1 ≤ 9 * n := by omega
      calc (Nat.log 2 (n + 1) + 1) * (8 * n + 1)
          ≤ (5 * Nat.sqrt n) * (9 * n) := Nat.mul_le_mul h1 h2
        _ = 45 * (n * Nat.sqrt n) := by ring
    have hrt_le : (Nat.log 2 (n + 1) + 1) * (2 + 1) ≤ 15 * (n * Nat.sqrt n) := by
      have h1 : Nat.log 2 (n + 1) + 1 ≤ 5 * Nat.sqrt n := by omega
      have h2 : Nat.sqrt n ≤ n * Nat.sqrt n := Nat.le_mul_of_pos_left _ hn
      omega
    have hn_le_nsq : n ≤ n * Nat.sqrt n := Nat.le_mul_of_pos_right _ hsq1
    have hc_raw' : memoryCost (fillRawSquaresProg (b, n)) s1 ≤ 6 * n := hc_raw
    have hc_cX' : memoryCost (compressProg ⟨sqRawX b n, sqOrd b n, sqTmp b n, sqLblX b n, n⟩) s2 ≤
        (Nat.log 2 (n + 1) + 1) * (8 * n + 1) + 4 * n + 3 := hc_cX
    have hc_cY' : memoryCost (compressProg ⟨sqRawY b n, sqOrd b n, sqTmp b n, sqLblY b n, n⟩) s3 ≤
        (Nat.log 2 (n + 1) + 1) * (8 * n + 1) + 4 * n + 3 := hc_cY
    have hc_cS' : memoryCost (compressProg ⟨sqRawS b n, sqOrd b n, sqTmp b n, sqLblS b n, n⟩) s4 ≤
        (Nat.log 2 (n + 1) + 1) * (8 * n + 1) + 4 * n + 3 := hc_cS
    have hc_cD' : memoryCost (compressProg ⟨sqRawD b n, sqOrd b n, sqTmp b n, sqLblD b n, n⟩) s5 ≤
        (Nat.log 2 (n + 1) + 1) * (8 * n + 1) + 4 * n + 3 := hc_cD
    have hc_rt' : memoryCost (intRootProg ⟨2, n⟩) s6 ≤ (Nat.log 2 (n + 1) + 1) * (2 + 1) := hc_rt
    have hc_io' : memoryCost (initIotaProg ⟨sqOrd b n, n⟩) s7 ≤ n := hc_io
    have hc_sb' : memoryCost (sortBy2KeysProg sbArgs) s8 ≤ 36 * n + 4 :=
      hc_sb.trans (by omega)
    have hc_mr' : memoryCost (markRunsProg mrArgs) s9 ≤ 10 * n + 3 := hc_mr
    simp only [sqAllocSz_size]
    omega
  refine ⟨hsafe_init, ?_, hres_all, by rw [hst_all]; exact hs12_fr,
    by rw [hst_all]; exact hs12_wf, ?_, ?_, ?_, ?_, hcost_all⟩
  · rw [squaresInitProg_eq]
    refine validHistory_read_bind (by change 1 < b; rw [hb_eq]; omega) ?_
    rw [hn_s]
    refine validHistory_alloc_bind
      (hfit_b.of_le (by change b + sqAllocSz n ≤ b + sqAllocSz n + 40; omega)) ?_
    change (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (if n = 0 then _ else _))
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    refine validHistory_bind_step hv_raw ?_; rw [clientState_width]
    refine validHistory_bind_step hv_cX ?_; rw [clientState_width]
    refine validHistory_bind_step hv_cY ?_; rw [clientState_width]
    refine validHistory_bind_step hv_cS ?_; rw [clientState_width]
    refine validHistory_bind_step hv_cD ?_; rw [clientState_width]
    refine validHistory_bind_step hv_rt ?_; rw [clientState_width, clientResult_width]
    refine validHistory_bind_step hv_io ?_; rw [clientState_width]
    refine validHistory_bind_step hv_sb ?_; rw [clientState_width]
    refine validHistory_bind_step hv_mr ?_; rw [clientState_width]
    refine validHistory_write_bind
      (by change sqMetaM b n < s10.frontier; rw [hs10_fr]
          simp only [sqMetaM_addr, sqAllocSz_size]; omega)
      (hfit_b.of_le (by simp only [sqAllocSz_size]; omega)) ?_
    refine validHistory_write_bind
      (by change sqOutBuf b n < s11.frontier; dsimp only [s11]; rw [hs10_fr]
          simp only [sqOutBuf_addr, sqAllocSz_size]; omega)
      (fits_zero w) (validHistory_pure w _ _)
  · rw [hst_all]
    exact ⟨hlbl12, fun i hi ↦ by rw [hs12_ord i hi, hs9_ord i hi]; exact (σ ⟨i, hi⟩).2,
      hre12_b, fun ab hab ↦ let ⟨ha, hb, hx, hy, _⟩ := (hp0_iff ab).mp hab; ⟨ha, hb, hx, hy⟩⟩
  · rw [hst_all]; exact hp0_nd
  · rw [hst_all]
    exact allPairsFrom_length_le hre12_diff
  · rw [hst_all]; exact hp0_iff

/-! ### Headline Theorem: Intro Theorem 1 (`main.tex:82–84`) & Theorem 2.2 (`main.tex:180–182`) -/

/-- **Intro Theorem 1 (`main.tex:82–84`) and Theorem 2.2 (`main.tex:180–182`)**:
There exists a deterministic Word-RAM streaming enumerator that, given any finite planar point
set `P` of `n` distinct integer points (encoded via `encodePoints P` in words of bit-width `w`
sufficient for `O(n + maxCoordMag P + 1)`), enumerates every axis-parallel full-dimensional
square determined by `P` with zero duplicates in `O(n √n)` time and `O(n)` space. -/
theorem theorem_axis_parallel_squares_enumeration :
    ∃ (r Cw Ctime Cspace : ℕ) (E : StreamingEnumerator r),
      ∀ (P : List (Fin 2 → ℤ)) (w : ℕ),
        P.Nodup →
        Fits w (Cw * (P.length + maxCoordMag P + 1)) →
        ∃ batches : List (List ℕ),
          E.RunsWithin w (encodePoints P) batches
            (Ctime * (P.length * Nat.sqrt P.length + 1))
            (Cspace * (P.length + 1)) ∧
          (decodeEnumeratedSets 4 P batches).Nodup ∧
          (decodeEnumeratedSets 4 P batches).toFinset = squaresIn (embedIntSet P.toFinset) := by
  obtain ⟨r, C, E, hE⟩ := StreamingEnumerator.ofRealizesBounded
    (hl := by rw [squaresCursor_width]; omega)
    (cursorEnc := WordEncoding.encode (α := SquaresCursor))
    (doneOf := SquaresCursor.done) (outBufOf := SquaresCursor.outBuf)
    squaresCursor_encode_zero squaresCursor_encode_one
    squaresInitProg_realizesBounded squaresStepProg_realizesBounded
  refine ⟨r, 60, C * 1650, 42, E, fun P w hnd hfit ↦ ?_⟩
  let n := P.length
  let words := encodePoints P
  have hlen_fit : Fits w (words.length + 1) := by
    rw [encodePoints_length]; exact hfit.of_le (by omega)
  have hin_fit : InputFits w words :=
    inputFits_encodePoints P (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
  by_cases hn0 : n = 0
  · have hPnil : P = [] := List.eq_nil_of_length_eq_zero hn0
    subst hPnil
    let s := Memory.State.init (encodePoints ([] : List (Fin 2 → ℤ)))
    have hn_s : s.mem 1 = 0 := mem_init_encodePoints_len []
    have hfr_s : s.frontier = 2 := frontier_init_encodePoints []
    have hsafe : SquaresInitSafe w () s :=
      ⟨by rw [hn_s, hfr_s],
       by rw [hn_s, hfr_s]; simp only [sqAllocSz_size]; exact hfit.of_le (by omega),
       fun i hi ↦ by rw [hn_s] at hi; omega⟩
    have hval : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (squaresInitProg ())) := by
      rw [squaresInitProg_eq]
      refine validHistory_read_bind (by rw [hfr_s]; omega) ?_
      rw [hn_s]
      refine validHistory_alloc_bind
        (by rw [hfr_s]; simp only [sqAllocSz_size]; exact hfit.of_le (by omega)) ?_
      simp only [↓reduceIte]
      refine validHistory_write_bind
        (by rw [hfr_s]; simp only [sqOutBuf_addr, sqAllocSz_size]; omega)
        (fits_zero w) (validHistory_pure w _ _)
    have hres0 : (Memory.spec 0).clientResult s (squaresInitProg ()) =
        ⟨1, sqOutBuf 2 0, 2, 0, 0, 0, 1⟩ := by
      rw [squaresInitProg_eq]
      rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hn_s,
        StateTransitionSpec.clientResult_bind, clientState_alloc, clientResult_alloc, hfr_s]
      simp only [↓reduceIte]
      rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
    have hfr0 : ((Memory.spec 0).clientState s (squaresInitProg ())).frontier = 18 := by
      rw [squaresInitProg_eq]
      rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hn_s,
        StateTransitionSpec.clientState_bind, clientState_alloc, clientResult_alloc, hfr_s]
      simp only [↓reduceIte]
      rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
      simp [sqAllocSz_size]
    have hcost0 : memoryCost (squaresInitProg ()) s ≤ 20 := by
      rw [squaresInitProg_eq]
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hn_s,
        memoryCost_bind', memoryCost_alloc, clientState_alloc, clientResult_alloc]
      simp only [↓reduceIte]
      rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      simp only [sqAllocSz_size]; omega
    have hrun : MemoryBatchRun squaresStepProg SquaresCursor.done SquaresCursor.outBuf
        SquaresStepSafe (fun _ _ ↦ 0) w
        ((Memory.spec 0).clientResult s (squaresInitProg ()))
        ((Memory.spec 0).clientState s (squaresInitProg ())) [] 0 18 :=
      .done (by rw [hres0]; exact Nat.one_ne_zero)
    have hRW := hE w (encodePoints ([] : List (Fin 2 → ℤ))) [] 0 18 hlen_fit hin_fit hsafe hval hrun
    refine ⟨[], ?_, by rw [decodeEnumeratedSets_nil]; exact List.nodup_nil, ?_⟩
    · refine StreamingEnumerator.RunsWithin.mono hRW ?_ (by rw [hfr0, max_self]; omega)
      have h1 : memoryCost (squaresInitProg ()) s + 0 + 1 + 0 + 1 ≤
          1650 * (0 * Nat.sqrt 0 + 1) := by omega
      calc C * (memoryCost (squaresInitProg ()) s + 0 + 1 + 0 + 1)
          ≤ C * (1650 * (0 * Nat.sqrt 0 + 1)) := Nat.mul_le_mul_left C h1
        _ = C * 1650 * (0 * Nat.sqrt 0 + 1) := by ring
    · rw [decodeEnumeratedSets_nil, List.toFinset_nil]
      ext S
      rw [mem_squaresIn_iff_squareOfVerts]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨_, _, _, _, _, ⟨a, _⟩, _⟩
      exact Fin.elim0 a
  · have hn : 0 < n := by omega
    obtain ⟨hsafe, hval, hc0, hfr0, hwf0, hinv0, hp0_nd, hp0_len, hp0_iff, hc_init⟩ :=
      squaresInit_spec_pos (w := w) hnd hn hfit
    let s := Memory.State.init words
    let b := s.frontier
    have hb_eq : b = n * 2 + 2 := frontier_init_encodePoints P
    have hfit_b : Fits w (b + sqAllocSz n + 40) :=
      hfit.of_le (by simp only [sqAllocSz_size]; omega)
    let s₀ := (Memory.spec 0).clientState s (squaresInitProg ())
    obtain ⟨batches, loopCost, pairs₁, hrun, hloop_c, hp1_nd, hp1_iff, hdec⟩ :=
      stage0_run_batches hnd hn hfit_b (Nat.sqrt n) 0 1 s₀ (Nat.zero_le _) le_rfl hwf0 hinv0
        (by simpa [Nat.mul_comm] using hp0_len)
    have hrun' : MemoryBatchRun squaresStepProg SquaresCursor.done SquaresCursor.outBuf
        SquaresStepSafe (fun _ _ ↦ 0) w
        ((Memory.spec 0).clientResult s (squaresInitProg ())) s₀
        batches loopCost (b + sqAllocSz n) := by
      rw [hc0]; exact hrun
    have hRW := hE w words batches loopCost (b + sqAllocSz n) hlen_fit hin_fit hsafe hval hrun'
    have hloop_c' : loopCost ≤
        (Nat.sqrt n + 1) * (310 * n + 30) + (Nat.sqrt n + 1) * (255 * n + 20) := hloop_c
    have hc_init' : memoryCost (squaresInitProg ()) s ≤ 350 * (n * Nat.sqrt n + 1) := hc_init
    have hfr0' : s₀.frontier = b + sqAllocSz n := hfr0
    have hsq1 : 1 ≤ Nat.sqrt n := by
      have := Nat.sqrt_le_sqrt (show 1 ≤ n by omega); simpa using this
    have hn_le_nsq : n ≤ n * Nat.sqrt n := Nat.le_mul_of_pos_right _ hsq1
    have hloop_bound : loopCost ≤ 1250 * (n * Nat.sqrt n + 1) := by
      have h1 : (Nat.sqrt n + 1) * (310 * n + 30) + (Nat.sqrt n + 1) * (255 * n + 20) =
          565 * (n * Nat.sqrt n) + 565 * n + 50 * Nat.sqrt n + 50 := by ring
      have hsq_le : Nat.sqrt n ≤ n * Nat.sqrt n := Nat.le_mul_of_pos_left _ hn
      omega
    have hpeak : max s₀.frontier (b + sqAllocSz n) ≤ 42 * (n + 1) := by
      rw [hfr0', max_self]; simp only [sqAllocSz_size]; omega
    obtain ⟨hnd_dec, heq_dec⟩ :=
      squares_decoded_nodup_and_eq hnd hp0_nd hp1_nd hp0_iff hp1_iff
    refine ⟨batches, StreamingEnumerator.RunsWithin.mono hRW ?_ hpeak,
      by rw [hdec]; exact hnd_dec, by rw [hdec]; exact heq_dec⟩
    have hsum : memoryCost (squaresInitProg ()) s + 0 + 1 + loopCost + 1 ≤
        1650 * (n * Nat.sqrt n + 1) := by omega
    calc C * (memoryCost (squaresInitProg ()) s + 0 + 1 + loopCost + 1)
        ≤ C * (1650 * (n * Nat.sqrt n + 1)) := Nat.mul_le_mul_left C hsum
      _ = C * 1650 * (n * Nat.sqrt n + 1) := by ring

end Papers.arxiv_2112_14980

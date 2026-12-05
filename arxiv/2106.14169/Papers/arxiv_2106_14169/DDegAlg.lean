module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Manne, Geevarghese Philip, Saket
   Saurabh, Prafullkumar Tale, "$\alpha$-approximate Reductions: a Novel Source of Heuristics
   for Better Approximation Algorithms", arXiv:2106.14169, https://arxiv.org/abs/2106.14169.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14169.DDegPhase4
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# End-to-End `O(n log n + m)` Word-RAM Algorithm for Reduction Rule 3.3 (Lemma 3.5)

This module assembles Phase 4 (the outer lazy-bucket loop `dDegMainLoopCode`) with Phases 0–3
(`dDegPreprocessCode`) into the complete `44`-register `.standard` Word-RAM program `dDegProgram`,
and proves **Lemma 3.5** (`lemma:rr-time`, `main.tex:823-851`):

* `dDegProgram` is a single fixed deterministic `44`-register `.standard` Word-RAM program
  (reusing `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`).
* On any `G : CSRBlueRedGraph` whose CSR word encoding fits in `w`-bit words with
  `Fits w (G.n * G.n + 24 * (G.n + G.m + 2))`, `dDegProgram` outputs `dDegWords G` in at most
  `420 * (G.n * Nat.clog 2 G.n + G.n + G.m + 1)` instructions (`O(n log n + m)` time).
* The returned `(dDegX G, dDegPsi G)` satisfies `IsValidDDegWitness` (properties (1)–(3) of
  Reduction Rule 3.3), reduces `G` to `reduceDDeg G.toBlueRedGraph (dDegX G)`, is maximal (hence
  nonempty whenever any non-adjacent pair of blue vertices exists), and yields a `2`-approximate
  reduction rule via Lemma 3.4.

## Main definitions

* `Papers.arxiv_2106_14169.dDegPot`: amortized potential bounding Phase 4 in `O(n + m)` steps.
* `Papers.arxiv_2106_14169.dDegMainLoopCode`, `Papers.arxiv_2106_14169.dDegCode`,
  `Papers.arxiv_2106_14169.dDegProgram`: complete `O(n log n + m)` Word-RAM algorithm.

## Main results

* `Papers.arxiv_2106_14169.computesListInTime_dDegProgram`: `O(n log n + m)` Word-RAM
  certificate.
* `Papers.arxiv_2106_14169.lemma_dDeg_time`: complete formalization of Lemma 3.5.
-/

public section

namespace Papers.arxiv_2106_14169

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.DFS
open DDegReg

/-! ### Phase 4 Outer Loop Code and Amortized Potential -/

section MainLoop

/-- Commit `(x, z)` to `inX`/`psi`, turn `N[x]` red, and mark `N[z]` in `inNz`. -/
def dDegCommitPairCode : Code .standard 44 :=
  (ram[
    rAddr ← rInXOutB + rX;
    *rAddr ← rOne;
    rAddr ← rPsiOutB + rX;
    *rAddr ← rZ ]).seq
  (dDegCommitXCode.seq dDegCommitZCode)

/-- Process a live popped vertex `rX`: clear `availX[rX]`, stamp `N[rX]`, search `zNext`, and
commit `(rX, rZ)` whenever `rZ < rN`. -/
def dDegLiveBody : Code .standard 44 :=
  (ram[
    rAddr ← rAvailXB + rX;
    *rAddr ← rZero ]).seq
  (dDegMarkNxCode.seq
  (dDegFindZCode.seq (Code.branch (Cond.lt rZ rN) dDegCommitPairCode (ram[ rTmp ← rTmp ]))))

/-- Pop head of non-empty bucket `rDeg` into `rX` and run `dDegLiveBody` if live and fresh. -/
def dDegPopAndDispatch : Code .standard 44 :=
  (ram[
    rNode ← rNode - rOne;
    rAddr ← rPoolVertB + rNode;
    rX ← *rAddr;
    rAddr ← rPoolNextB + rNode;
    rNext ← *rAddr;
    rAddr ← rBHeadB + rDeg;
    *rAddr ← rNext;
    rAddr ← rAvailXB + rX;
    rTmp ← *rAddr;
    rAddr ← rBlueDegB + rX;
    rTmp2 ← *rAddr ]).seq
  (Code.branch (Cond.eq rTmp rOne)
    (Code.branch (Cond.eq rTmp2 rDeg) dDegLiveBody (ram[ rTmp ← rTmp ]))
    (ram[ rTmp ← rTmp ]))

/-- One iteration of the outer bucket-queue loop, matching `dDegStep G st` 1-to-1. -/
def dDegMainBody : Code .standard 44 :=
  (ram[
    rDeg ← rCurDeg - rOne;
    rAddr ← rBHeadB + rDeg;
    rNode ← *rAddr ]).seq
  (Code.branch (Cond.eq rNode rZero) (ram[ rCurDeg ← rDeg ]) dDegPopAndDispatch)

/-- Phase 4: outer bucket-queue loop `while 0 < curDegPlusOne`. -/
def dDegMainLoopCode : Code .standard 44 :=
  Code.loop (Cond.lt rZero rCurDeg) dDegMainBody

/-- Complete structured Word-RAM code for Reduction Rule 3.3 (Phases 0–4). -/
def dDegCode : Code .standard 44 :=
  dDegPreprocessCode.seq dDegMainLoopCode

/-- Complete flat `.standard` Word-RAM program for Lemma 3.5 returning `dDegWords G`. -/
def dDegProgram : Program .standard 44 :=
  dDegCode.program rOutPtr

/-- Amortized potential function paying for every instruction of Phase 4 in `O(n + m)` time. -/
@[expose] def dDegPot (G : CSRBlueRedGraph) (st : DDegState G.n) : ℕ :=
  20 * st.curDegPlusOne +
    30 * bucketLen G.n st +
    16 * st.zList.length +
    100 * availXWeight G st +
    65 * blueWeight G st +
    25 * nzWeight G st

private theorem bucketLen_dDegInit_le (G : CSRBlueRedGraph) :
    bucketLen G.n (dDegInit G) ≤ G.n := by
  have haux : ∀ (L : List (Fin G.n)) (b₀ : Fin G.n → List (Fin G.n)),
      (∑ d : Fin G.n,
        ((L.foldl
          (fun b v =>
            if G.blue v = true then
              let d : Fin G.n := ⟨blueDegOf G G.blue v, blueDegOf_lt_n G G.blue v⟩
              Function.update b d (v :: b d)
            else b) b₀) d).length) ≤
        (∑ d : Fin G.n, (b₀ d).length) + L.length := by
    intro L
    induction L with
    | nil => intro b₀; simp
    | cons a rest ih =>
      intro b₀
      dsimp only [List.foldl_cons, List.length_cons]
      by_cases ha : G.blue a = true
      · simp only [ha, ↓reduceIte]
        let da : Fin G.n := ⟨blueDegOf G G.blue a, blueDegOf_lt_n G G.blue a⟩
        have h1 := ih (Function.update b₀ da (a :: b₀ da))
        rw [bucketLen_push] at h1
        exact h1.trans (by omega)
      · split_ifs
        exact (ih b₀).trans (by omega)
  have h0 := haux (List.finRange G.n) (fun _ => [])
  rw [bucketLen_eq_sum, dDegInit_buckets]
  simpa using h0

private theorem dDegPot_init_le (G : CSRBlueRedGraph) :
    dDegPot G (dDegInit G) ≤ 256 * G.n + 190 * G.twoM := by
  have hbuk := bucketLen_dDegInit_le G
  have hsum : (∑ u : Fin G.n, ((G.adj u).length + 1)) = G.twoM + G.n := by
    rw [Finset.sum_add_distrib, ← G.twoM_eq_sum_lengths]
    simp
  have hax : availXWeight G (dDegInit G) ≤ G.twoM + G.n := by
    rw [← hsum]
    exact Finset.sum_le_sum fun u _ => by split_ifs <;> omega
  have hbl : blueWeight G (dDegInit G) ≤ G.twoM + G.n := by
    rw [← hsum]
    exact Finset.sum_le_sum fun u _ => by split_ifs <;> omega
  have hnz : nzWeight G (dDegInit G) = G.twoM + G.n := nzWeight_dDegInit G
  have hzlen : (dDegInit G).zList.length = G.n := length_zOrder G
  unfold dDegPot
  change 20 * G.n + 30 * bucketLen G.n (dDegInit G) + 16 * (dDegInit G).zList.length +
    100 * availXWeight G (dDegInit G) + 65 * blueWeight G (dDegInit G) +
    25 * nzWeight G (dDegInit G) ≤ 256 * G.n + 190 * G.twoM
  omega

private theorem iterate_dDegStep_inv (G : CSRBlueRedGraph) (k : ℕ) :
    DDegInv G ((dDegStep G)^[k] (dDegInit G)) := by
  induction k with
  | zero => exact dDegInv_init G
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (dDegStep_inv G ih).1

private theorem iterate_dDegStep_eq_dDegFinal (G : CSRBlueRedGraph) {k : ℕ}
    (h0 : ((dDegStep G)^[k] (dDegInit G)).curDegPlusOne = 0) :
    (dDegStep G)^[k] (dDegInit G) = dDegFinal G := by
  have hfix : ∀ s : DDegState G.n, s.curDegPlusOne = 0 →
      ∀ m, (dDegStep G)^[m] s = s := fun s hs m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      exact dDegStep_of_zero hs
  by_cases hle : k ≤ dDegFuel G
  · rw [dDegFinal_eq]
    rw [show dDegFuel G = (dDegFuel G - k) + k by omega, Function.iterate_add_apply]
    exact (hfix _ h0 _).symm
  · rw [show k = (k - dDegFuel G) + dDegFuel G by omega, Function.iterate_add_apply]
    exact hfix (dDegFinal G) (dDegFinal_inv_and_done G).2 _

/-- Single-cell memory update helper for `DDegMemAt`: writing `inX[x] := 1` and `psi[x] := z`. -/
private theorem dDegMemAt_setInX_psi {G : CSRBlueRedGraph} {st : DDegState G.n} {pt : ℕ}
    {mem : ℕ → ℕ} (h : DDegMemAt G st pt mem) (x z : Fin G.n) :
    DDegMemAt G
      { st with
        inX := Function.update st.inX x true
        psi := Function.update st.psi x z.val } pt
      (Function.update (Function.update mem (5 + 3 * G.n + G.twoM + x.val) 1)
        (5 + 4 * G.n + G.twoM + x.val) z.val) :=
  { hcsr := ⟨fun a ha => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h.hcsr.1 a ha,
      fun a i hi => by
        have := G.csrOffset_add_lt_twoM a hi
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact h.hcsr.2 a i hi⟩
    houtLen := by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h.houtLen
    hblue := fun v => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h.hblue v
    hinX := fun v => by
      dsimp only
      rw [Function.update_of_ne (by omega)]
      by_cases hvx : v = x
      · subst hvx; rw [Function.update_self, Function.update_self]; rfl
      · rw [Function.update_of_ne (by intro heq; exact hvx (Fin.ext (by omega))),
          Function.update_of_ne hvx]
        exact h.hinX v
    hpsi := fun v => by
      dsimp only
      by_cases hvx : v = x
      · subst hvx; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (by intro heq; exact hvx (Fin.ext (by omega))),
          Function.update_of_ne (by omega), Function.update_of_ne hvx]
        exact h.hpsi v
    havailX := fun v => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h.havailX v
    havailZ := fun v => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h.havailZ v
    hinNz := fun v => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h.hinNz v
    hblueDeg := fun v => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h.hblueDeg v
    hbuckets := h.hbuckets.frame le_rfl
      (fun _ => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
      (fun _ _ => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
      (fun _ _ => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    hzList := h.hzList.frame fun _ _ => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    hmarkNx := fun v w hv => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h.hmarkNx v w hv
    hpool_bound := h.hpool_bound }

/-- Step specification of `dDegMainBody`: advances `st = (dDegStep G)^[k] (dDegInit G)` to
`dDegStep G st` while paying `t + 2` out of `dDegPot G`. -/
private theorem dDegMainBody_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2)))
    (st : DDegState G.n) (hI : DDegInv G st) (hpos : 0 < st.curDegPlusOne) {s : Data 44}
    (hregs : DDegRegs G s) (hcd : s.regs rCurDeg = st.curDegPlusOne)
    (hmem : DDegMemAt G st (s.regs rPoolTop) s.mem) :
    ∃ y t, ExecWithin w dDegMainBody s y t ∧
      DDegRegs G y ∧ y.regs rCurDeg = (dDegStep G st).curDegPlusOne ∧
      DDegMemAt G (dDegStep G st) (y.regs rPoolTop) y.mem ∧
      dDegPot G (dDegStep G st) + (t + 2) ≤ dDegPot G st := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  have hcur_le : st.curDegPlusOne ≤ G.n := hI.cur_le
  have hcond_step : 0 < st.curDegPlusOne ∧ st.curDegPlusOne ≤ G.n := ⟨hpos, hcur_le⟩
  let d : Fin G.n := ⟨st.curDegPlusOne - 1, by omega⟩
  let nd := s.mem (5 + 9 * G.n + G.twoM + d.val)
  have hnd_le : nd ≤ s.regs rPoolTop := (hmem.hbuckets d).ptr_le
  have hpt_le : s.regs rPoolTop ≤ G.n + G.twoM := hmem.poolTop_le
  let s1 := (((s.set rDeg d.val).set rAddr (5 + 9 * G.n + G.twoM + d.val)).set rNode nd)
  have hs1 : ExecWithin (B := .standard) w
      (ram[ rDeg ← rCurDeg - rOne; rAddr ← rBHeadB + rDeg; rNode ← *rAddr ]) s s1 3 := by
    wram_exec [hregs.hOne, hregs.hBHeadB, hcd]
  have hs1_r : DDegRegs G s1 :=
    hregs.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
  cases hbd : st.buckets d with
  | nil =>
    -- Empty bucket `d`: decrement `rCurDeg`.
    have hnd0 : nd = 0 := by
      have hb := hmem.hbuckets d
      rw [hbd] at hb
      cases h : nd with
      | zero => rfl
      | succ _ => dsimp only [nd] at h; rw [h] at hb; exact False.elim hb
    have hhc : (Cond.eq rNode rZero).Holds s1 := by
      simp only [Cond.holds_eq, hs1_r.hZero]
      wram_simp [s1, hnd0]
    let y := s1.set rCurDeg d.val
    have hy_ex : ExecWithin (B := .standard) w (ram[ rCurDeg ← rDeg ]) s1 y 1 := by
      wram_exec [show s1.regs rDeg = d.val by wram_simp [s1]]
    have hstep_eq : dDegStep G st = { st with curDegPlusOne := st.curDegPlusOne - 1 } :=
      dDegStep_of_nil hcond_step hbd
    refine ⟨y, 5, (hs1.seq (ExecWithin.branch_pos hhc hy_ex)).mono (by omega),
      hs1_r.of_set (by decide) _, by rw [hstep_eq]; wram_simp [y, d], ?_, ?_⟩
    · rw [hstep_eq]
      have hpt_y : y.regs rPoolTop = s.regs rPoolTop := by wram_simp [y, s1]
      rw [hpt_y]
      exact { hmem with hcsr := hmem.hcsr }
    · rw [hstep_eq]
      unfold dDegPot
      rw [bucketLen_eq_of_buckets_eq (s1 := { st with curDegPlusOne := st.curDegPlusOne - 1 })
            (s2 := st) rfl,
        availXWeight_eq_of_availX_eq (s1 := { st with curDegPlusOne := st.curDegPlusOne - 1 })
            (s2 := st) rfl,
        blueWeight_eq_of_blue_eq (s1 := { st with curDegPlusOne := st.curDegPlusOne - 1 })
            (s2 := st) rfl,
        nzWeight_eq_of_inNz_eq (s1 := { st with curDegPlusOne := st.curDegPlusOne - 1 })
            (s2 := st) rfl]
      dsimp only
      omega
  | cons x rest =>
    -- Non-empty bucket `d`: pop `x` and check `availX[x] = 1 ∧ blueDeg[x] = d`.
    have hpl := hmem.hbuckets d
    rw [hbd] at hpl
    obtain ⟨p, hnd_eq⟩ : ∃ p, nd = p + 1 := by
      cases h : nd with
      | zero => dsimp only [nd] at h; rw [h] at hpl; exact False.elim hpl
      | succ p => exact ⟨p, rfl⟩
    have hpl' : p < s.regs rPoolTop ∧ s.mem (6 + 15 * G.n + G.twoM + p) = x.val ∧
        PoolListAt G.n (6 + 15 * G.n + G.twoM) (6 + 16 * G.n + 2 * G.twoM) p s.mem
          (s.mem (6 + 16 * G.n + 2 * G.twoM + p)) rest := by
      dsimp only [nd] at hnd_eq; rw [hnd_eq] at hpl; exact hpl
    obtain ⟨hp_lt, hpv, hrest_pl⟩ := hpl'
    let nxtPtr := s.mem (6 + 16 * G.n + 2 * G.twoM + p)
    have hnxt_le : nxtPtr ≤ p := hrest_pl.ptr_le
    have hhc_neg : ¬ (Cond.eq rNode rZero).Holds s1 := by
      simp only [Cond.holds_eq, hs1_r.hZero]
      have hnd1 : s1.regs rNode = p + 1 := by wram_simp [s1, hnd_eq]
      rw [hnd1]; omega
    let st1 : DDegState G.n := { st with buckets := Function.update st.buckets d rest }
    have hbl1 : bucketLen G.n st1 + 1 = bucketLen G.n st := bucketLen_pop st.buckets d x rest hbd
    let mem1 := Function.update s.mem (5 + 9 * G.n + G.twoM + d.val) nxtPtr
    have hmem1 : DDegMemAt G st1 (s.regs rPoolTop) mem1 := by
      dsimp only [mem1]
      exact
        { hcsr := ⟨fun a ha => by rw [Function.update_of_ne (by omega)]; exact hmem.hcsr.1 a ha,
            fun a i hi => by
              have := G.csrOffset_add_lt_twoM a hi
              rw [Function.update_of_ne (by omega)]; exact hmem.hcsr.2 a i hi⟩
          houtLen := by rw [Function.update_of_ne (by omega)]; exact hmem.houtLen
          hblue := fun v => by rw [Function.update_of_ne (by omega)]; exact hmem.hblue v
          hinX := fun v => by rw [Function.update_of_ne (by omega)]; exact hmem.hinX v
          hpsi := fun v => by rw [Function.update_of_ne (by omega)]; exact hmem.hpsi v
          havailX := fun v => by rw [Function.update_of_ne (by omega)]; exact hmem.havailX v
          havailZ := fun v => by rw [Function.update_of_ne (by omega)]; exact hmem.havailZ v
          hinNz := fun v => by rw [Function.update_of_ne (by omega)]; exact hmem.hinNz v
          hblueDeg := fun v => by rw [Function.update_of_ne (by omega)]; exact hmem.hblueDeg v
          hbuckets := hmem.hbuckets.pop d x rest hbd hnd_eq (Function.update_self _ _ _)
            (fun d' hd' => Function.update_of_ne (by
              intro heq; exact hd' (Fin.ext (by omega))) _ _)
            (fun _ _ => Function.update_of_ne (by omega) _ _)
            (fun _ _ => Function.update_of_ne (by omega) _ _)
          hzList := hmem.hzList.frame fun _ _ => Function.update_of_ne (by omega) _ _
          hmarkNx := fun v w hv => by
            rw [Function.update_of_ne (by omega)]; exact hmem.hmarkNx v w hv
          hpool_bound := hmem.hpool_bound }
    have hpop_ex : ∃ s2, ExecWithin w (ram[
        rNode ← rNode - rOne; rAddr ← rPoolVertB + rNode; rX ← *rAddr;
        rAddr ← rPoolNextB + rNode; rNext ← *rAddr; rAddr ← rBHeadB + rDeg; *rAddr ← rNext;
        rAddr ← rAvailXB + rX; rTmp ← *rAddr; rAddr ← rBlueDegB + rX; rTmp2 ← *rAddr ])
        s1 s2 11 ∧
        DDegRegs G s2 ∧ s2.regs rX = x.val ∧ s2.regs rDeg = d.val ∧
        s2.regs rPoolTop = s.regs rPoolTop ∧ s2.regs rCurDeg = st.curDegPlusOne ∧
        s2.regs rTmp = (st1.availX x).toNat ∧ s2.regs rTmp2 = st1.blueDeg x ∧
        s2.mem = mem1 := by
      apply WP.exists_execWithin
      have hs1_nd : s1.regs rNode = p + 1 := by wram_simp [s1, hnd_eq]
      have hs1_deg : s1.regs rDeg = d.val := by wram_simp [s1]
      have hs1_pv : s1.mem (6 + 15 * G.n + G.twoM + p) = x.val := hpv
      have hs1_pn : s1.mem (6 + 16 * G.n + 2 * G.twoM + p) = nxtPtr := rfl
      have hs1_ax : s1.mem (5 + 5 * G.n + G.twoM + x.val) = (st1.availX x).toNat := hmem.havailX x
      have hs1_dg : s1.mem (5 + 8 * G.n + G.twoM + x.val) = st1.blueDeg x := hmem.hblueDeg x
      wram_exec [hs1_r.hOne, hs1_r.hPoolVertB, hs1_r.hPoolNextB, hs1_r.hBHeadB,
        hs1_r.hAvailXB, hs1_r.hBlueDegB, hs1_nd, hs1_deg, hs1_pv, hs1_pn, hs1_ax, hs1_dg]
      exact ⟨hs1_r.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
        |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_write _ _
        |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
        |>.of_set (by decide) _,
        by wram_simp, by wram_simp [hs1_deg], by wram_simp [s1], by wram_simp [s1, hcd],
        by wram_simp, by wram_simp, by wram_simp [Data.write_mem, Data.set_mem, mem1, s1]⟩
    obtain ⟨s2, hs2_ex, hs2_r, hs2_x, hs2_deg, hs2_pt, hs2_cd, hs2_tmp, hs2_tmp2, hs2_mem⟩ :=
      hpop_ex
    by_cases hlive : st1.availX x = true ∧ st1.blueDeg x = d.val
    · -- Live candidate `x`: clear `availX[x]`, stamp `N[x]`, search `zNext`, maybe commit `(x, z)`.
      have hc1 : (Cond.eq rTmp rOne).Holds s2 := by
        simp only [Cond.holds_eq, hs2_tmp, hs2_r.hOne, hlive.1]; rfl
      have hc2 : (Cond.eq rTmp2 rDeg).Holds s2 := by
        simp only [Cond.holds_eq, hs2_tmp2, hs2_deg, hlive.2]
      let st2 : DDegState G.n := { st1 with availX := Function.update st1.availX x false }
      have hax_drop : availXWeight G st2 + ((G.adj x).length + 1) = availXWeight G st :=
        sum_update_false_drop st.availX (fun u => (G.adj u).length + 1) x hlive.1
      let s3 := (s2.set rAddr (5 + 5 * G.n + G.twoM + x.val)).write
        (5 + 5 * G.n + G.twoM + x.val) 0
      have hs3_ex : ExecWithin (B := .standard) w
          (ram[ rAddr ← rAvailXB + rX; *rAddr ← rZero ]) s2 s3 2 := by
        wram_exec [hs2_r.hAvailXB, hs2_r.hZero, hs2_x]
      have hs3_r : DDegRegs G s3 := hs2_r.of_set (by decide) _ |>.of_write _ _
      have hs3_mem : DDegMemAt G st2 (s.regs rPoolTop) s3.mem := by
        have hmeq : s3.mem = Function.update mem1 (5 + 5 * G.n + G.twoM + x.val) 0 := by
          dsimp only [s3]; rw [Data.write_mem, Data.set_mem, hs2_mem]
        rw [hmeq]
        exact dDegMemAt_clearAvailX hmem1 x
      have hfresh_x : ∀ u : Fin G.n, s3.mem (5 + 10 * G.n + G.twoM + u.val) ≠ x.val + 1 :=
        fun u => by
          dsimp only [s3]
          rw [Data.write_mem, Data.set_mem, Function.update_of_ne (by omega), hs2_mem]
          exact hmem1.hmarkNx x u hlive.1
      obtain ⟨s4, hs4_ex, hs4_r, hs4_x, hs4_st, hs4_pt, hs4_cd, hs4_mk, hs4_mk_pres, hs4_fr⟩ :=
        dDegMarkNxCode_spec G hfit x (s.regs rPoolTop) st.curDegPlusOne (s := s3) hs3_r
          (by wram_simp [s3, hs2_x]) (by wram_simp [s3, hs2_pt]) (by wram_simp [s3, hs2_cd])
          hs3_mem.hcsr hfresh_x
      have hs4_mem : DDegMemAt G st2 (s.regs rPoolTop) s4.mem :=
        { hcsr := ⟨fun a ha => by rw [hs4_fr _ (by omega)]; exact hs3_mem.hcsr.1 a ha,
            fun a i hi => by
              have := G.csrOffset_add_lt_twoM a hi
              rw [hs4_fr _ (by omega)]; exact hs3_mem.hcsr.2 a i hi⟩
          houtLen := by rw [hs4_fr _ (by omega)]; exact hs3_mem.houtLen
          hblue := fun v => by rw [hs4_fr _ (by omega)]; exact hs3_mem.hblue v
          hinX := fun v => by rw [hs4_fr _ (by omega)]; exact hs3_mem.hinX v
          hpsi := fun v => by rw [hs4_fr _ (by omega)]; exact hs3_mem.hpsi v
          havailX := fun v => by rw [hs4_fr _ (by omega)]; exact hs3_mem.havailX v
          havailZ := fun v => by rw [hs4_fr _ (by omega)]; exact hs3_mem.havailZ v
          hinNz := fun v => by rw [hs4_fr _ (by omega)]; exact hs3_mem.hinNz v
          hblueDeg := fun v => by rw [hs4_fr _ (by omega)]; exact hs3_mem.hblueDeg v
          hbuckets := hs3_mem.hbuckets.frame le_rfl (fun _ => hs4_fr _ (by omega))
            (fun _ _ => hs4_fr _ (by omega)) (fun _ _ => hs4_fr _ (by omega))
          hzList := hs3_mem.hzList.frame fun _ _ => hs4_fr _ (by omega)
          hmarkNx := fun v u hv => by
            have hvx : v ≠ x := fun h => by subst h; simp [st2] at hv
            exact hs4_mk_pres v u hvx (hs3_mem.hmarkNx v u hv)
          hpool_bound := hs3_mem.hpool_bound }
      let blocked : Fin G.n → Bool := fun z => decide (z = x ∨ z ∈ G.adj x)
      let res := findAndPruneZ st2.availZ blocked st2.zList
      have hznd : st2.zList.Nodup := hI.zList_sub.nodup (zOrder_nodup G)
      obtain ⟨s5, hs5_ex, hs5_r, hs5_x, hs5_pt, hs5_cd, hs5_z, hs5_zL, hs5_fr⟩ :=
        dDegFindZCode_spec G hfit x st2.availZ (s.regs rPoolTop) st.curDegPlusOne st2.zList hznd
          (s := s4) hs4_r hs4_x hs4_st hs4_pt hs4_cd hs4_mem.hzList hs4_mem.havailZ hs4_mk
      let st3 : DDegState G.n := { st2 with zList := res.2 }
      have hres_len_le : res.2.length ≤ st.zList.length :=
        (findAndPruneZ_sublist _ _ _).length_le
      have hs5_mem : DDegMemAt G st3 (s.regs rPoolTop) s5.mem :=
        { hcsr := ⟨fun a ha => by rw [hs5_fr _ (by omega)]; exact hs4_mem.hcsr.1 a ha,
            fun a i hi => by
              have := G.csrOffset_add_lt_twoM a hi
              rw [hs5_fr _ (by omega)]; exact hs4_mem.hcsr.2 a i hi⟩
          houtLen := by rw [hs5_fr _ (by omega)]; exact hs4_mem.houtLen
          hblue := fun v => by rw [hs5_fr _ (by omega)]; exact hs4_mem.hblue v
          hinX := fun v => by rw [hs5_fr _ (by omega)]; exact hs4_mem.hinX v
          hpsi := fun v => by rw [hs5_fr _ (by omega)]; exact hs4_mem.hpsi v
          havailX := fun v => by rw [hs5_fr _ (by omega)]; exact hs4_mem.havailX v
          havailZ := fun v => by rw [hs5_fr _ (by omega)]; exact hs4_mem.havailZ v
          hinNz := fun v => by rw [hs5_fr _ (by omega)]; exact hs4_mem.hinNz v
          hblueDeg := fun v => by rw [hs5_fr _ (by omega)]; exact hs4_mem.hblueDeg v
          hbuckets := hs4_mem.hbuckets.frame le_rfl (fun _ => hs5_fr _ (by omega))
            (fun _ _ => hs5_fr _ (by omega)) (fun _ _ => hs5_fr _ (by omega))
          hzList := hs5_zL
          hmarkNx := fun v u hv => by rw [hs5_fr _ (by omega)]; exact hs4_mem.hmarkNx v u hv
          hpool_bound := hs4_mem.hpool_bound }
      cases hres1 : res.1 with
      | none =>
        -- No valid witness `z`: skip commit branch and finish with `st3`.
        have hs5_zN : s5.regs rZ = G.n := by
          change s5.regs rZ = (match res.1 with | none => G.n | some z => z.val) at hs5_z
          rw [hres1] at hs5_z; exact hs5_z
        have hzn_neg : ¬ (Cond.lt rZ rN).Holds s5 := by
          simp only [Cond.holds_lt, hs5_zN, hs5_r.hN, lt_self_iff_false, not_false_eq_true]
        let y := s5.set rTmp (s5.regs rTmp)
        have hy_nop : ExecWithin (B := .standard) w (ram[ rTmp ← rTmp ]) s5 y 1 := by
          exact Exec.copy.within
        have hstep_eq : dDegStep G st = st3 := by
          rw [dDegStep_of_cons hcond_step hbd]
          dsimp only
          have hlive' : st.availX x = true ∧ st.blueDeg x = st.curDegPlusOne - 1 := hlive
          simp only [hlive'.1, hlive'.2, and_self, ↓reduceIte]
          have hres1' : (findAndPruneZ st.availZ (fun z => decide (z = x ∨ z ∈ G.adj x))
              st.zList).1 = none := hres1
          rw [hres1']
        have hlive_ex : ExecWithin w dDegLiveBody s2 y _ :=
          hs3_ex.seq (hs4_ex.seq (hs5_ex.seq
            (ExecWithin.branch_neg (pos := dDegCommitPairCode) hzn_neg hy_nop)))
        have hdisp_ex : ExecWithin w dDegPopAndDispatch s1 y _ :=
          hs2_ex.seq (ExecWithin.branch_pos (neg := ram[ rTmp ← rTmp ]) hc1
            (ExecWithin.branch_pos (neg := ram[ rTmp ← rTmp ]) hc2 hlive_ex))
        have hfull_ex : ExecWithin w dDegMainBody s y _ :=
          hs1.seq (ExecWithin.branch_neg (pos := ram[ rCurDeg ← rDeg ]) hhc_neg hdisp_ex)
        refine ⟨y,
          16 * (st.zList.length - res.2.length) + 23 * (G.adj x).length + 68,
          hfull_ex.mono (by dsimp only [res, blocked, st2, st1]; omega),
          hs5_r.of_set (by decide) _, by rw [hstep_eq]; wram_simp [y, hs5_cd]; rfl, ?_, ?_⟩
        · rw [hstep_eq]
          have hpt_y : y.regs rPoolTop = s.regs rPoolTop := by wram_simp [y, hs5_pt]
          rw [hpt_y]; exact hs5_mem
        · rw [hstep_eq]
          unfold dDegPot
          change 20 * st.curDegPlusOne + 30 * bucketLen G.n st1 + 16 * res.2.length +
            100 * availXWeight G st2 + 65 * blueWeight G st + 25 * nzWeight G st + _ ≤ _
          omega
      | some z =>
        -- Valid witness `z`: write `inX[x] := 1`, `psi[x] := z`, run `commitX` then `commitZ`.
        have hs5_zv : s5.regs rZ = z.val := by
          change s5.regs rZ = (match res.1 with | none => G.n | some z => z.val) at hs5_z
          rw [hres1] at hs5_z; exact hs5_z
        have hzn_pos : (Cond.lt rZ rN).Holds s5 := by
          simp only [Cond.holds_lt, hs5_zv, hs5_r.hN]; exact z.isLt
        let st4 : DDegState G.n :=
          { st3 with
            inX := Function.update st3.inX x true
            psi := Function.update st3.psi x z.val }
        let s6 := (((s5.set rAddr (5 + 3 * G.n + G.twoM + x.val)).write
          (5 + 3 * G.n + G.twoM + x.val) 1).set rAddr (5 + 4 * G.n + G.twoM + x.val)).write
          (5 + 4 * G.n + G.twoM + x.val) z.val
        have hs6_ex : ExecWithin (B := .standard) w (ram[
            rAddr ← rInXOutB + rX; *rAddr ← rOne; rAddr ← rPsiOutB + rX; *rAddr ← rZ ])
            s5 s6 4 := by
          wram_exec [hs5_r.hInXOutB, hs5_r.hOne, hs5_r.hPsiOutB, hs5_x, hs5_zv]
        have hs6_r : DDegRegs G s6 :=
          hs5_r.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _ |>.of_write _ _
        have hs6_mem : DDegMemAt G st4 (s6.regs rPoolTop) s6.mem := by
          have hpt6 : s6.regs rPoolTop = s.regs rPoolTop := by wram_simp [s6, hs5_pt]
          have hmeq6 : s6.mem = Function.update (Function.update s5.mem
              (5 + 3 * G.n + G.twoM + x.val) 1) (5 + 4 * G.n + G.twoM + x.val) z.val := by
            dsimp only [s6]; wram_simp [Data.write_mem, Data.set_mem]
          rw [hpt6, hmeq6]
          exact dDegMemAt_setInX_psi hs5_mem x z
        have hdeg4 : ∀ v, st4.blueDeg v < G.n := fun v => by
          change st.blueDeg v < G.n
          rw [hI.blueDeg_eq v]; exact blueDegOf_lt_n G st.blue v
        obtain ⟨s7, tX, hs7_ex, htX, hbw7, hbl7, hax7, hnz7_eq, hcd7, hzl7, hs7_r, _, hs7_z, hs7_cd,
            hs7_mem⟩ :=
          dDegCommitXCode_spec G hfit st4 x z.val st.curDegPlusOne (s := s6) hs6_r
            (by wram_simp [s6, hs5_x]) (by wram_simp [s6, hs5_zv]) (by wram_simp [s6, hs5_cd])
            hs6_mem hdeg4
        have hz_av : st.availZ z = true :=
          (findAndPruneZ_some hres1).2.1
        have hz_nz : st.inNz z = false ∧ ∀ u ∈ G.adj z, st.inNz u = false :=
          ((hI.availZ_eq z).mp hz_av).2
        have hnz7_z : (commitX G st4 x).inNz z = false := by rw [hnz7_eq]; exact hz_nz.1
        have hnz7_adj : ∀ u ∈ G.adj z, (commitX G st4 x).inNz u = false := fun u hu => by
          rw [hnz7_eq]; exact hz_nz.2 u hu
        obtain ⟨y, tZ, hy_ex, htZ, hnz8, hbw8, hbl8, hax8, hcd8, hzl8, hy_r, hy_pt, hy_cd,
            hy_mem⟩ :=
          dDegCommitZCode_spec G hfit (commitX G st4 x) z (s7.regs rPoolTop) st.curDegPlusOne
            (s := s7) hs7_r hs7_z rfl hs7_cd hs7_mem hnz7_z hnz7_adj
        have hstep_eq : dDegStep G st = commitZ G (commitX G st4 x) z := by
          rw [dDegStep_of_cons hcond_step hbd]
          dsimp only
          have hlive' : st.availX x = true ∧ st.blueDeg x = st.curDegPlusOne - 1 := hlive
          simp only [hlive'.1, hlive'.2, and_self, ↓reduceIte]
          have hres1' : (findAndPruneZ st.availZ (fun z => decide (z = x ∨ z ∈ G.adj x))
              st.zList).1 = some z := hres1
          rw [hres1']
        have hcur_eq : (dDegStep G st).curDegPlusOne = st.curDegPlusOne := by
          rw [hstep_eq, hcd8, hcd7]
        have hzlen_eq : (dDegStep G st).zList.length = res.2.length := by
          rw [hstep_eq, hzl8, hzl7]
        have hpair_ex : ExecWithin w dDegCommitPairCode s5 y _ := hs6_ex.seq (hs7_ex.seq hy_ex)
        have hlive_ex : ExecWithin w dDegLiveBody s2 y _ :=
          hs3_ex.seq (hs4_ex.seq (hs5_ex.seq
            (ExecWithin.branch_pos (neg := ram[ rTmp ← rTmp ]) hzn_pos hpair_ex)))
        have hdisp_ex : ExecWithin w dDegPopAndDispatch s1 y _ :=
          hs2_ex.seq (ExecWithin.branch_pos (neg := ram[ rTmp ← rTmp ]) hc1
            (ExecWithin.branch_pos (neg := ram[ rTmp ← rTmp ]) hc2 hlive_ex))
        have hfull_ex : ExecWithin w dDegMainBody s y _ :=
          hs1.seq (ExecWithin.branch_neg (pos := ram[ rCurDeg ← rDeg ]) hhc_neg hdisp_ex)
        refine ⟨y, 16 * (st.zList.length - res.2.length) + 23 * (G.adj x).length + 70 + tX + tZ,
          hfull_ex.mono (by dsimp only [res, blocked, st2, st1]; omega),
          hy_r, by rw [hcur_eq]; exact hy_cd, by rw [hstep_eq, hy_pt]; exact hy_mem, ?_⟩
        have hnz7_wt : nzWeight G (commitX G st4 x) = nzWeight G st :=
          nzWeight_eq_of_inNz_eq hnz7_eq
        have hbw4 : blueWeight G st4 = blueWeight G st := rfl
        have hbl4 : bucketLen G.n st4 = bucketLen G.n st1 := rfl
        have hax4 : availXWeight G st4 = availXWeight G st2 := rfl
        rw [hbw4] at htX hbw7 hbl7
        rw [hbl4] at hbl7
        rw [hax4] at hax7
        rw [hnz7_wt] at htZ hnz8
        unfold dDegPot
        rw [hcur_eq, hzlen_eq, hstep_eq, hbw8, hbl8]
        omega
    · -- Stale bucket entry: discard `x` and finish with `st1`.
      have hstep_eq : dDegStep G st = st1 := by
        rw [dDegStep_of_cons hcond_step hbd]
        dsimp only
        have hlive' : ¬ (st.availX x = true ∧ st.blueDeg x = st.curDegPlusOne - 1) := hlive
        split_ifs
        rfl
      have hbr : ∃ y, ExecWithin w
          (Code.branch (Cond.eq rTmp rOne)
            (Code.branch (Cond.eq rTmp2 rDeg) dDegLiveBody (ram[ rTmp ← rTmp ]))
            (ram[ rTmp ← rTmp ])) s2 y 4 ∧
          DDegRegs G y ∧ y.regs rCurDeg = st.curDegPlusOne ∧
          y.regs rPoolTop = s.regs rPoolTop ∧ y.mem = mem1 := by
        by_cases hax1 : st1.availX x = true
        · have hc1 : (Cond.eq rTmp rOne).Holds s2 := by
            simp only [Cond.holds_eq, hs2_tmp, hs2_r.hOne, hax1]; rfl
          have hdeg_ne : st1.blueDeg x ≠ d.val := fun h => hlive ⟨hax1, h⟩
          have hc2 : ¬ (Cond.eq rTmp2 rDeg).Holds s2 := by
            simp only [Cond.holds_eq, hs2_tmp2, hs2_deg]; exact hdeg_ne
          let y := s2.set rTmp (s2.regs rTmp)
          exact ⟨y, ExecWithin.branch_pos hc1 (ExecWithin.branch_neg hc2 Exec.copy.within),
            hs2_r.of_set (by decide) _, by wram_simp [y, hs2_cd], by wram_simp [y, hs2_pt],
            by wram_simp [y, hs2_mem]⟩
        · have haxf : st1.availX x = false := by cases h : st1.availX x <;> simp_all
          have hc1 : ¬ (Cond.eq rTmp rOne).Holds s2 := by
            simp only [Cond.holds_eq, hs2_tmp, hs2_r.hOne, haxf]; decide
          let y := s2.set rTmp (s2.regs rTmp)
          exact ⟨y, (ExecWithin.branch_neg hc1 Exec.copy.within).mono (by omega),
            hs2_r.of_set (by decide) _, by wram_simp [y, hs2_cd], by wram_simp [y, hs2_pt],
            by wram_simp [y, hs2_mem]⟩
      obtain ⟨y, hy_br, hy_r, hy_cd, hy_pt, hy_mem⟩ := hbr
      refine ⟨y, 20,
        (hs1.seq (ExecWithin.branch_neg hhc_neg (hs2_ex.seq hy_br))).mono (by omega),
        hy_r, by rw [hstep_eq]; exact hy_cd, by rw [hstep_eq, hy_pt, hy_mem]; exact hmem1, ?_⟩
      rw [hstep_eq]
      unfold dDegPot
      change 20 * st.curDegPlusOne + 30 * bucketLen G.n st1 + 16 * st.zList.length +
        100 * availXWeight G st + 65 * blueWeight G st + 25 * nzWeight G st + _ ≤ _
      omega

/-- Phase 4 specification: from `dDegInit G` in memory, runs `dDegMainLoopCode` in
`≤ 256 * n + 190 * twoM + 2` instructions and leaves `dDegFinal G` in memory. -/
theorem dDegMainLoopCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) {x : Data 44}
    (hregs : DDegRegs G x) (hcd : x.regs rCurDeg = G.n)
    (hmem : DDegMemAt G (dDegInit G) (x.regs rPoolTop) x.mem) :
    ∃ y, ExecWithin w dDegMainLoopCode x y (256 * G.n + 190 * G.twoM + 2) ∧
      DDegRegs G y ∧ DDegMemAt G (dDegFinal G) (y.regs rPoolTop) y.mem := by
  let Inv (y : Data 44) : Prop :=
    ∃ k : ℕ,
      let st := (dDegStep G)^[k] (dDegInit G)
      DDegRegs G y ∧ y.regs rCurDeg = st.curDegPlusOne ∧
      DDegMemAt G st (y.regs rPoolTop) y.mem
  -- Use `Nat.find` on `Inv` to define a deterministic potential on valid states.
  classical
  let Φ (y : Data 44) : ℕ :=
    if h : Inv y then dDegPot G ((dDegStep G)^[Nat.find h] (dDegInit G)) else 0
  have hpot_eq : ∀ y k,
      let st := (dDegStep G)^[k] (dDegInit G)
      DDegRegs G y → y.regs rCurDeg = st.curDegPlusOne →
      DDegMemAt G st (y.regs rPoolTop) y.mem →
      Φ y = dDegPot G st := by
    intro y k st hry hrcd hcmem
    have hInv : Inv y := ⟨k, hry, hrcd, hcmem⟩
    let k' := Nat.find hInv
    have hk' := Nat.find_spec hInv
    have heq_pot : dDegPot G ((dDegStep G)^[k'] (dDegInit G)) = dDegPot G st := by
      set st' := (dDegStep G)^[k'] (dDegInit G)
      have hcur : st'.curDegPlusOne = st.curDegPlusOne := by rw [← hk'.2.1, hrcd]
      have hbl_eq : st'.blue = st.blue := funext fun u => by
        have h1 := hk'.2.2.hblue u; have h2 := hcmem.hblue u
        cases a : st'.blue u <;> cases b : st.blue u <;> simp_all
      have hax_eq : st'.availX = st.availX := funext fun u => by
        have h1 := hk'.2.2.havailX u; have h2 := hcmem.havailX u
        cases a : st'.availX u <;> cases b : st.availX u <;> simp_all
      have hnz_eq : st'.inNz = st.inNz := funext fun u => by
        have h1 := hk'.2.2.hinNz u; have h2 := hcmem.hinNz u
        cases a : st'.inNz u <;> cases b : st.inNz u <;> simp_all
      have hpl_uniq : ∀ {lim ptr : ℕ} {L1 L2 : List (Fin G.n)},
          PoolListAt G.n (6 + 15 * G.n + G.twoM) (6 + 16 * G.n + 2 * G.twoM) lim y.mem ptr L1 →
          PoolListAt G.n (6 + 15 * G.n + G.twoM) (6 + 16 * G.n + 2 * G.twoM) lim y.mem ptr L2 →
          L1 = L2 := by
        intro lim ptr L1
        induction L1 generalizing lim ptr with
        | nil =>
          intro L2 h1 h2
          cases ptr with
          | zero => cases L2 with | nil => rfl | cons _ _ => exact False.elim h2
          | succ _ => exact False.elim h1
        | cons a r1 ih =>
          intro L2 h1 h2
          cases ptr with
          | zero => exact False.elim h1
          | succ p =>
            cases L2 with
            | nil => exact False.elim h2
            | cons b r2 =>
              have hab : a = b := Fin.ext (by rw [← h1.2.1, h2.2.1])
              subst hab
              exact congrArg (a :: ·) (ih h1.2.2 h2.2.2)
      have hbuk_eq : st'.buckets = st.buckets := funext fun d =>
        hpl_uniq (hk'.2.2.hbuckets d) (hcmem.hbuckets d)
      have hzl_uniq : ∀ {prev : ℕ} {L1 L2 : List (Fin G.n)},
          ZChainAt G.n (5 + 11 * G.n + G.twoM) y.mem prev L1 →
          ZChainAt G.n (5 + 11 * G.n + G.twoM) y.mem prev L2 → L1 = L2 := by
        intro prev L1
        induction L1 generalizing prev with
        | nil =>
          intro L2 h1 h2
          cases L2 with
          | nil => rfl
          | cons b _ =>
            have : G.n = b.val := h1.symm.trans h2.1
            omega
        | cons a r1 ih =>
          intro L2 h1 h2
          cases L2 with
          | nil =>
            have : a.val = G.n := h1.1.symm.trans h2
            omega
          | cons b r2 =>
            have hab : a = b := Fin.ext (h1.1.symm.trans h2.1)
            subst hab
            exact congrArg (a :: ·) (ih h1.2 h2.2)
      have hzl_eq : st'.zList = st.zList := hzl_uniq hk'.2.2.hzList hcmem.hzList
      rw [dDegPot, dDegPot, hcur, bucketLen_eq_of_buckets_eq hbuk_eq, hzl_eq,
        availXWeight_eq_of_availX_eq hax_eq, blueWeight_eq_of_blue_eq hbl_eq,
        nzWeight_eq_of_inNz_eq hnz_eq]
    simp only [Φ, hInv, ↓reduceDIte]
    exact heq_pot
  have hstep : ∀ y, Inv y → (Cond.lt rZero rCurDeg).Holds y →
      ∃ z t, ExecWithin w dDegMainBody y z t ∧ Inv z ∧ Φ z + (t + 2) ≤ Φ y := by
    intro y ⟨k, hry, hrcd, hcmem⟩ hc
    set st := (dDegStep G)^[k] (dDegInit G)
    have hpos : 0 < st.curDegPlusOne := by
      simpa only [Cond.holds_lt, hry.hZero, hrcd] using hc
    have hIk : DDegInv G st := iterate_dDegStep_inv G k
    obtain ⟨z, t, hz_ex, hz_r, hz_cd, hz_mem, hdrop⟩ :=
      dDegMainBody_spec G hfit st hIk hpos hry hrcd hcmem
    have hnext_eq : (dDegStep G)^[k + 1] (dDegInit G) = dDegStep G st :=
      Function.iterate_succ_apply' (dDegStep G) k (dDegInit G)
    have hΦy := hpot_eq y k hry hrcd hcmem
    have hΦz := hpot_eq z (k + 1) hz_r (by rw [hnext_eq]; exact hz_cd)
      (by rw [hnext_eq]; exact hz_mem)
    rw [hnext_eq] at hΦz
    refine ⟨z, t, hz_ex, ⟨k + 1, hz_r, by rw [hnext_eq]; exact hz_cd,
      by rw [hnext_eq]; exact hz_mem⟩, by rw [hΦy, hΦz]; exact hdrop⟩
  have hx_inv : Inv x := ⟨0, hregs, hcd, hmem⟩
  obtain ⟨y, hy_loop, ⟨k, hry, hrcd, hcmem⟩, hstop⟩ :=
    execWithin_loop_potential Inv Φ hstep x hx_inv
  have h0 : ((dDegStep G)^[k] (dDegInit G)).curDegPlusOne = 0 := by
    simp only [Cond.holds_lt, hry.hZero, hrcd, not_lt, Nat.le_zero] at hstop
    exact hstop
  have hfin : (dDegStep G)^[k] (dDegInit G) = dDegFinal G := iterate_dDegStep_eq_dDegFinal G h0
  have hΦx : Φ x = dDegPot G (dDegInit G) := hpot_eq x 0 hregs hcd hmem
  have hpot0 := dDegPot_init_le G
  refine ⟨y, hy_loop.mono (by rw [hΦx]; omega), hry, by rwa [← hfin]⟩

end MainLoop

/-! ### End-to-End `O(n log n + m)` Program Certificate and Lemma 3.5 -/

section ProgramSpec

/-- **Reduction Rule 3.3 Witness Validity**: `(dDegX G, dDegPsi G)` satisfies all properties of
`IsValidDDegWitness` (`prop:outside-nbr`, `prop:no-edges`, `prop:no-intersect`). -/
theorem dDegFinal_validWitness (G : CSRBlueRedGraph) :
    IsValidDDegWitness G.toBlueRedGraph (dDegX G) (dDegPsi G) :=
  (dDegFinal_inv_and_done G).1.valid_witness

/-- **Reduced Graph Identity**: the blue-red bipartition output by `dDegFinal G` equals
`reduceDDeg G.toBlueRedGraph (dDegX G)` (`V_b' = V_b \ N[X]`, `V_r' = V_r ∪ N[X]`). -/
theorem dDegFinal_reducedGraph (G : CSRBlueRedGraph) :
    dDegGraph G = reduceDDeg G.toBlueRedGraph (dDegX G) := by
  have hI := (dDegFinal_inv_and_done G).1
  have hblue_iff : ∀ v : Fin G.n, (dDegFinal G).blue v = true ↔
      G.blue v = true ∧ ¬ (v ∈ dDegX G ∨ ∃ x ∈ dDegX G, G.toSimpleGraph.Adj x v) := fun v => by
    rw [hI.blue_eq v]
    simp only [mem_dDegX]
    constructor
    · rintro ⟨hb, hall⟩
      refine ⟨hb, ?_⟩
      rintro (hvX | ⟨x, hx, hadj⟩)
      · exact (hall v hvX).1 rfl
      · exact (hall x hx).2 hadj
    · rintro ⟨hb, hnot⟩
      refine ⟨hb, fun x hx => ⟨?_, ?_⟩⟩
      · rintro rfl; exact hnot (Or.inl hx)
      · intro hadj; exact hnot (Or.inr ⟨x, hx, hadj⟩)
  ext v
  · rfl
  · simp only [dDegGraph_blue, reduceDDeg_blue, CSRBlueRedGraph.toBlueRedGraph_blue,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_setClosedNeighborFinset]
    exact hblue_iff v
  · simp only [dDegGraph_red, reduceDDeg_red, CSRBlueRedGraph.toBlueRedGraph_red,
      Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_union,
      mem_setClosedNeighborFinset]
    have h := hblue_iff v
    by_cases hnx : v ∈ dDegX G ∨ ∃ x ∈ dDegX G, G.toSimpleGraph.Adj x v <;>
      cases hgb : G.blue v <;> cases hfb : (dDegFinal G).blue v <;> simp_all

/-- **Maximality**: at termination, no vertex `x ∈ V_b'` outside `⋃ N[ψ(X)]` has any non-neighbor
`z ∈ V_b'` whose closed neighborhood is disjoint from `⋃ N[ψ(X)]`. -/
theorem dDegFinal_maximal (G : CSRBlueRedGraph) (x z : Fin G.n)
    (hx : (dDegFinal G).blue x = true) (hxn : (dDegFinal G).inNz x = false)
    (hz : (dDegFinal G).availZ z = true) :
    z = x ∨ z ∈ G.adj x := by
  obtain ⟨hI, hdone⟩ := dDegFinal_inv_and_done G
  have haxf : (dDegFinal G).availX x = false := by
    cases h : (dDegFinal G).availX x
    · rfl
    · have := (hI.availX_in_bucket x h).1
      omega
  exact hI.rejected_x x hx hxn haxf z hz

/-- **Non-Triviality**: whenever `V_b` contains at least one pair of distinct non-adjacent
vertices `x, z` (i.e., whenever any nonempty valid witness for Reduction Rule 3.3 exists), the
greedy algorithm produces a **nonempty** set `dDegX G`. -/
theorem dDegFinal_nonempty_of_nonadjacent (G : CSRBlueRedGraph) {x z : Fin G.n}
    (hx : x ∈ G.toBlueRedGraph.blue) (hz : z ∈ G.toBlueRedGraph.blue)
    (hne : z ≠ x) (hnadj : ¬ G.toSimpleGraph.Adj x z) :
    (dDegX G).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hI := (dDegFinal_inv_and_done G).1
  have hnoX : ∀ u : Fin G.n, (dDegFinal G).inX u = false := fun u => by
    cases h : (dDegFinal G).inX u
    · rfl
    · have : u ∈ dDegX G := (mem_dDegX G u).mpr h
      rw [hemp] at this; simp at this
  have hnoNz : ∀ u : Fin G.n, (dDegFinal G).inNz u = false := fun u => by
    cases h : (dDegFinal G).inNz u
    · rfl
    · obtain ⟨w, hw, _⟩ := (hI.inNz_eq u).mp h
      rw [hnoX w] at hw; simp at hw
  have hbx : (dDegFinal G).blue x = true :=
    (hI.blue_eq x).mpr ⟨(G.mem_toBlueRedGraph_blue x).mp hx, fun u hu => by
      rw [hnoX u] at hu; simp at hu⟩
  have hbz : (dDegFinal G).blue z = true :=
    (hI.blue_eq z).mpr ⟨(G.mem_toBlueRedGraph_blue z).mp hz, fun u hu => by
      rw [hnoX u] at hu; simp at hu⟩
  have haz : (dDegFinal G).availZ z = true :=
    (hI.availZ_eq z).mpr ⟨hbz, hnoNz z, fun u _ => hnoNz u⟩
  rcases dDegFinal_maximal G x z hbx (hnoNz x) haz with rfl | hadj
  · exact hne rfl
  · exact hnadj hadj

/-- **`2`-Approximation Guarantee**: combining `dDegFinal G` with `liftDDeg (dDegX G)` yields a
`2`-approximate reduction rule via Lemma 3.4 (`lemma_dDeg_two_approx`). -/
theorem dDegFinal_two_approx (G : CSRBlueRedGraph) (S' : Finset (Fin G.n)) :
    approxRatio (dsValue G.toBlueRedGraph (liftDDeg (dDegX G) S'))
        (dsOpt G.toBlueRedGraph : ENNReal) ≤
      2 * approxRatio (dsValue (dDegGraph G) S') (dsOpt (dDegGraph G) : ENNReal) := by
  rw [dDegFinal_reducedGraph G]
  exact lemma_dDeg_two_approx (dDegFinal_validWitness G) S'

/-- End-to-end execution specification of `dDegCode` returning `dDegWords G` in
`≤ 52 * n * Nat.clog 2 n + 327 * n + 209 * twoM + 61` instructions. -/
theorem dDegCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) :
    ∃ y, ExecWithin w dDegCode (Data.init G.encodeCSR) y
        (52 * G.n * Nat.clog 2 G.n + 327 * G.n + 209 * G.twoM + 61) ∧
      outputList y.mem (y.regs rOutPtr) = dDegWords G ∧
      Fits w (y.regs rOutPtr + (dDegWords G).length) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  obtain ⟨s1, hs1_ex, hs1_r, hs1_cd, hs1_mem⟩ := dDegPreprocessCode_spec G hfit
  obtain ⟨y, hy_ex, hy_r, hy_mem⟩ := dDegMainLoopCode_spec G hfit hs1_r hs1_cd hs1_mem
  refine ⟨y, (hs1_ex.seq hy_ex).mono (by omega), ?_, ?_⟩
  · rw [outputList_eq_iff, hy_r.hOutPtr]
    refine ⟨by rw [hy_mem.houtLen, length_dDegWords], ?_⟩
    intro ⟨i, hi⟩
    change y.mem (4 + 2 * G.n + G.twoM + 1 + i) = (dDegWords G)[i]
    have hi3 : i < 3 * G.n := by simpa [length_dDegWords] using hi
    by_cases h1 : i < G.n
    · rw [getElem_dDegWords_blue G h1,
        show 4 + 2 * G.n + G.twoM + 1 + i = 5 + 2 * G.n + G.twoM + i by omega]
      exact hy_mem.hblue ⟨i, h1⟩
    · by_cases h2 : i < 2 * G.n
      · rw [getElem_dDegWords_inX G (by omega) h2,
          show 4 + 2 * G.n + G.twoM + 1 + i = 5 + 3 * G.n + G.twoM + (i - G.n) by omega]
        exact hy_mem.hinX ⟨i - G.n, by omega⟩
      · rw [getElem_dDegWords_psi G (by omega) hi3,
          show 4 + 2 * G.n + G.twoM + 1 + i = 5 + 4 * G.n + G.twoM + (i - 2 * G.n) by omega]
        exact hy_mem.hpsi ⟨i - 2 * G.n, by omega⟩
  · rw [hy_r.hOutPtr, length_dDegWords]
    exact hfit.of_le (by omega)

/-- **Word-RAM `O(n log n + m)` time certificate for Lemma 3.5 (`lemma:rr-time`,
`main.tex:823-851`)**: `dDegProgram` computes `dDegWords G` in at most
`420 * (n * Nat.clog 2 n + n + m + 1)` instructions. -/
theorem computesListInTime_dDegProgram :
    dDegProgram.ComputesListInTime
      (fun _ G => G.encodeCSR)
      (fun G _ => 420 * (G.n * Nat.clog 2 G.n + G.n + G.m + 1))
      (fun G w => Fits w (G.n * G.n + 24 * (G.n + G.m + 2)))
      dDegWords := by
  intro G w hfit hinf
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  obtain ⟨t, ht, hle⟩ := dDegCode.computesListInTime_program rOutPtr
    (fun G _ hfit _ => dDegCode_spec G hfit) G w hfit hinf
  dsimp only at hle ⊢
  have hassoc : 52 * G.n * Nat.clog 2 G.n = 52 * (G.n * Nat.clog 2 G.n) := Nat.mul_assoc _ _ _
  exact ⟨t, ht, by omega⟩

/-- **Lemma 3.5 (`lemma:rr-time`, `main.tex:823-851`)**: there exists a fixed deterministic
Word-RAM algorithm running in `O(n log n + m)` time
(`≤ 420 * (n * Nat.clog 2 n + n + m + 1)` instructions) that takes `G(V_b, V_r)` as input,
computes a maximal valid witness `(dDegX G, dDegPsi G)` satisfying properties (1)–(3) of
Reduction Rule 3.3 (nonempty whenever any pair of distinct non-adjacent blue vertices exists),
reduces `G` to `reduceDDeg G.toBlueRedGraph (dDegX G)`, and guarantees a `2`-approximate
reduction rule via Lemma 3.4. -/
theorem lemma_dDeg_time :
    ∃ (r C : ℕ) (p : Program .standard r),
      p.ComputesListInTime
        (fun _ G => G.encodeCSR)
        (fun G _ => C * (G.n * Nat.clog 2 G.n + G.n + G.m + 1))
        (fun G w => Fits w (G.n * G.n + 24 * (G.n + G.m + 2)))
        dDegWords ∧
      (∀ G : CSRBlueRedGraph,
        IsValidDDegWitness G.toBlueRedGraph (dDegX G) (dDegPsi G) ∧
        dDegGraph G = reduceDDeg G.toBlueRedGraph (dDegX G) ∧
        (∀ x z : Fin G.n,
          x ∈ G.toBlueRedGraph.blue → z ∈ G.toBlueRedGraph.blue →
          z ≠ x → ¬ G.toSimpleGraph.Adj x z → (dDegX G).Nonempty) ∧
        (∀ S' : Finset (Fin G.n),
          approxRatio (dsValue G.toBlueRedGraph (liftDDeg (dDegX G) S'))
              (dsOpt G.toBlueRedGraph : ENNReal) ≤
            2 * approxRatio (dsValue (dDegGraph G) S') (dsOpt (dDegGraph G) : ENNReal))) :=
  ⟨44, 420, dDegProgram,
    computesListInTime_dDegProgram,
    fun G => ⟨dDegFinal_validWitness G, dDegFinal_reducedGraph G,
      fun _ _ hx hz hne hnadj => dDegFinal_nonempty_of_nonadjacent G hx hz hne hnadj,
      dDegFinal_two_approx G⟩⟩

end ProgramSpec

end Papers.arxiv_2106_14169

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

public import CslibFrontier.Algorithms.WordRAM.MergeSort
public import Papers.arxiv_2106_14169.DDegSpec
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Word-RAM Data Structures and Initialization Subroutines for Reduction Rule 3.3 (Lemma 3.5)

This module defines the `44`-register `.standard` Word-RAM register layout, memory-representation
invariants (`ZChainAt`, `ZListAt`, `PoolListAt`, `BucketsAt`, `DDegMemAt`), and verified
preprocessing phases (Phases 0–3) for the `O(n log n + m)` greedy algorithm of **Lemma 3.5**
(`lemma:rr-time`, `main.tex:823-851`):

* **Phase 0 (`dDegSetupCode`)**: reads `n` and `2m`, initializes all 23 fixed array base pointers
  in registers `0..22`, sets `rPoolTop := 0` and `rCurDeg := n`, and writes output length `3n`.
* **Phase 1 (`dDegScdCode`)**: computes `scd_nbr(v) = ∑_{u ∈ N(v)} deg(u)` for every vertex `v` in
  `O(n + m)` instructions (`20 * n + 11 * twoM + 3`).
* **Phase 2 (`dDegSortCode`)**: invokes `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm` renamed
  onto registers `26..43` (leaving registers `0..25` untouched) in
  `52 * n * Nat.clog 2 n + 5 * n + 11` instructions to produce `zOrder G`.
* **Phase 3 (`dDegBuildZNextCode`, `dDegCopyBlueCode`, `dDegInitBucketsCode`)**: threads `zOrder G`
  into the singly-linked `zNext[0..n]` array, copies initial blue flags into
  `blueOut`/`availX`/`availZ`, computes initial `blueDeg[v]`, and populates the lazy bucket queue
  (`bHead`/`poolVert`/`poolNext`) to match `dDegInit G` exactly in `O(n + m)` instructions.

## Main definitions

* `Papers.arxiv_2106_14169.DDegReg`: register assignments in `Fin 44`.
* `Papers.arxiv_2106_14169.DDegRegs`, `Papers.arxiv_2106_14169.ZChainAt`,
  `Papers.arxiv_2106_14169.PoolListAt`, `Papers.arxiv_2106_14169.BucketsAt`,
  `Papers.arxiv_2106_14169.DDegMemAt`: Word-RAM memory representation invariants.
* `Papers.arxiv_2106_14169.dDegSetupCode`, `Papers.arxiv_2106_14169.dDegScdCode`,
  `Papers.arxiv_2106_14169.dDegSortCode`, `Papers.arxiv_2106_14169.dDegBuildZNextCode`,
  `Papers.arxiv_2106_14169.dDegCopyBlueCode`, `Papers.arxiv_2106_14169.dDegInitBucketsCode`,
  `Papers.arxiv_2106_14169.dDegPreprocessCode`: Phases 0–3.

## Main results

* `Papers.arxiv_2106_14169.dDegPreprocessCode_spec`: complete Phases 0–3 execution certificate
  establishing `DDegMemAt G (dDegInit G)` within `52 * n * Nat.clog 2 n + 71 * n + 19 * twoM + 59`
  instructions.
-/

public section

namespace Papers.arxiv_2106_14169

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.DFS
open Cslib.Algorithms.WordRAM.MergeSort

/-! ### Register Layout (`Fin 44`) and Persistent Base Invariant -/

namespace DDegReg

/-- Constant `0`. -/
abbrev rZero : Fin 44 := 0
/-- Constant `1`. -/
abbrev rOne : Fin 44 := 1
/-- Vertex count `n`. -/
abbrev rN : Fin 44 := 2
/-- Directed arc count `2m`. -/
abbrev rTwoM : Fin 44 := 3
/-- CSR offset array base `3`. -/
abbrev rOffB : Fin 44 := 4
/-- CSR edge array base `4 + n`. -/
abbrev rEdgeB : Fin 44 := 5
/-- Input blue-flag array base `4 + n + 2m`. -/
abbrev rBlueInB : Fin 44 := 6
/-- Output list header pointer `4 + 2n + 2m`. -/
abbrev rOutPtr : Fin 44 := 7
/-- Output blue-flag array base `5 + 2n + 2m`. -/
abbrev rBlueOutB : Fin 44 := 8
/-- Output `X`-indicator array base `5 + 3n + 2m`. -/
abbrev rInXOutB : Fin 44 := 9
/-- Output `ψ`-array base `5 + 4n + 2m`. -/
abbrev rPsiOutB : Fin 44 := 10
/-- `availX` array base `5 + 5n + 2m`. -/
abbrev rAvailXB : Fin 44 := 11
/-- `availZ` array base `5 + 6n + 2m`. -/
abbrev rAvailZB : Fin 44 := 12
/-- `inNz` array base `5 + 7n + 2m`. -/
abbrev rInNzB : Fin 44 := 13
/-- `blueDeg` array base `5 + 8n + 2m`. -/
abbrev rBlueDegB : Fin 44 := 14
/-- Bucket head array base `5 + 9n + 2m`. -/
abbrev rBHeadB : Fin 44 := 15
/-- `N[x]` stamp array base `5 + 10n + 2m`. -/
abbrev rMarkNxB : Fin 44 := 16
/-- Singly-linked `zNext` array base `5 + 11n + 2m` (size `n + 1`, head at `+ n`, NIL = `n`). -/
abbrev rZNextB : Fin 44 := 17
/-- `scd_nbr` key array base `6 + 12n + 2m`. -/
abbrev rScdB : Fin 44 := 18
/-- Sorted `z`-permutation array base `6 + 13n + 2m`. -/
abbrev rZPermB : Fin 44 := 19
/-- MergeSort scratch buffer base `6 + 14n + 2m`. -/
abbrev rZBufB : Fin 44 := 20
/-- Bucket pool vertex array base `6 + 15n + 2m` (size `n + 2m`). -/
abbrev rPoolVertB : Fin 44 := 21
/-- Bucket pool next-pointer array base `6 + 16n + 4m` (size `n + 2m`). -/
abbrev rPoolNextB : Fin 44 := 22
/-- Current bucket pool allocation top `poolTop ≤ n + 2m`. -/
abbrev rPoolTop : Fin 44 := 23
/-- Current active maximum bucket index `+ 1` (`curDegPlusOne ≤ n`). -/
abbrev rCurDeg : Fin 44 := 24
/-- Current popped candidate vertex `x`. -/
abbrev rX : Fin 44 := 25
/-- Found valid witness `z` (or `n` when none exists). -/
abbrev rZ : Fin 44 := 26
/-- Outer vertex/neighbor register `u`. -/
abbrev rU : Fin 44 := 27
/-- Inner neighbor register `w`. -/
abbrev rW : Fin 44 := 28
/-- Outer CSR cursor `j`. -/
abbrev rJ : Fin 44 := 29
/-- Outer CSR end `jEnd`. -/
abbrev rJEnd : Fin 44 := 30
/-- Inner CSR cursor `k`. -/
abbrev rK : Fin 44 := 31
/-- Inner CSR end `kEnd`. -/
abbrev rKEnd : Fin 44 := 32
/-- Previous pointer in `zNext` scan. -/
abbrev rPrev : Fin 44 := 33
/-- Current pointer in `zNext` scan. -/
abbrev rCurr : Fin 44 := 34
/-- Stamp `x + 1` for `O(1)` membership in `N[x]`. -/
abbrev rStamp : Fin 44 := 35
/-- Bucket degree temporary. -/
abbrev rDeg : Fin 44 := 36
/-- Pool node index temporary. -/
abbrev rNode : Fin 44 := 37
/-- Pool next pointer temporary. -/
abbrev rNext : Fin 44 := 38
/-- Accumulator for `scd_nbr` / `blueDeg`. -/
abbrev rSum : Fin 44 := 39
/-- Memory address temporary. -/
abbrev rAddr : Fin 44 := 40
/-- Value temporary 1. -/
abbrev rTmp : Fin 44 := 41
/-- Value temporary 2. -/
abbrev rTmp2 : Fin 44 := 42
/-- Value temporary 3. -/
abbrev rTmp3 : Fin 44 := 43

/-- Injective register map embedding `mergeSortPerm` (`Fin 18`) into scratch bank `26..43`. -/
@[expose] def msMap (i : Fin 18) : Fin 44 := ⟨26 + i.val, by omega⟩

theorem msMap_injective : Function.Injective msMap := fun a b h => by
  have hv := congrArg Fin.val h
  simp only [msMap] at hv
  exact Fin.ext (by omega)

theorem msMap_ne_of_lt (j : Fin 18) (i : Fin 44) (hi : i.val < 26) : msMap j ≠ i := fun h => by
  have hv := congrArg Fin.val h
  simp only [msMap] at hv
  omega

end DDegReg

open DDegReg

/-- Persistent fixed-base register invariant (registers `0..22`). -/
structure DDegRegs (G : CSRBlueRedGraph) (x : Data 44) : Prop where
  hZero : x.regs rZero = 0
  hOne : x.regs rOne = 1
  hN : x.regs rN = G.n
  hTwoM : x.regs rTwoM = G.twoM
  hOffB : x.regs rOffB = 3
  hEdgeB : x.regs rEdgeB = 4 + G.n
  hBlueInB : x.regs rBlueInB = 4 + G.n + G.twoM
  hOutPtr : x.regs rOutPtr = 4 + 2 * G.n + G.twoM
  hBlueOutB : x.regs rBlueOutB = 5 + 2 * G.n + G.twoM
  hInXOutB : x.regs rInXOutB = 5 + 3 * G.n + G.twoM
  hPsiOutB : x.regs rPsiOutB = 5 + 4 * G.n + G.twoM
  hAvailXB : x.regs rAvailXB = 5 + 5 * G.n + G.twoM
  hAvailZB : x.regs rAvailZB = 5 + 6 * G.n + G.twoM
  hInNzB : x.regs rInNzB = 5 + 7 * G.n + G.twoM
  hBlueDegB : x.regs rBlueDegB = 5 + 8 * G.n + G.twoM
  hBHeadB : x.regs rBHeadB = 5 + 9 * G.n + G.twoM
  hMarkNxB : x.regs rMarkNxB = 5 + 10 * G.n + G.twoM
  hZNextB : x.regs rZNextB = 5 + 11 * G.n + G.twoM
  hScdB : x.regs rScdB = 6 + 12 * G.n + G.twoM
  hZPermB : x.regs rZPermB = 6 + 13 * G.n + G.twoM
  hZBufB : x.regs rZBufB = 6 + 14 * G.n + G.twoM
  hPoolVertB : x.regs rPoolVertB = 6 + 15 * G.n + G.twoM
  hPoolNextB : x.regs rPoolNextB = 6 + 16 * G.n + 2 * G.twoM

theorem DDegRegs.of_regs_eq {G : CSRBlueRedGraph} {x y : Data 44} (hx : DDegRegs G x)
    (heq : ∀ i : Fin 44, i.val < 23 → y.regs i = x.regs i) : DDegRegs G y :=
  { hZero := by rw [heq rZero (by decide), hx.hZero]
    hOne := by rw [heq rOne (by decide), hx.hOne]
    hN := by rw [heq rN (by decide), hx.hN]
    hTwoM := by rw [heq rTwoM (by decide), hx.hTwoM]
    hOffB := by rw [heq rOffB (by decide), hx.hOffB]
    hEdgeB := by rw [heq rEdgeB (by decide), hx.hEdgeB]
    hBlueInB := by rw [heq rBlueInB (by decide), hx.hBlueInB]
    hOutPtr := by rw [heq rOutPtr (by decide), hx.hOutPtr]
    hBlueOutB := by rw [heq rBlueOutB (by decide), hx.hBlueOutB]
    hInXOutB := by rw [heq rInXOutB (by decide), hx.hInXOutB]
    hPsiOutB := by rw [heq rPsiOutB (by decide), hx.hPsiOutB]
    hAvailXB := by rw [heq rAvailXB (by decide), hx.hAvailXB]
    hAvailZB := by rw [heq rAvailZB (by decide), hx.hAvailZB]
    hInNzB := by rw [heq rInNzB (by decide), hx.hInNzB]
    hBlueDegB := by rw [heq rBlueDegB (by decide), hx.hBlueDegB]
    hBHeadB := by rw [heq rBHeadB (by decide), hx.hBHeadB]
    hMarkNxB := by rw [heq rMarkNxB (by decide), hx.hMarkNxB]
    hZNextB := by rw [heq rZNextB (by decide), hx.hZNextB]
    hScdB := by rw [heq rScdB (by decide), hx.hScdB]
    hZPermB := by rw [heq rZPermB (by decide), hx.hZPermB]
    hZBufB := by rw [heq rZBufB (by decide), hx.hZBufB]
    hPoolVertB := by rw [heq rPoolVertB (by decide), hx.hPoolVertB]
    hPoolNextB := by rw [heq rPoolNextB (by decide), hx.hPoolNextB] }

theorem DDegRegs.of_set {G : CSRBlueRedGraph} {x : Data 44} (hx : DDegRegs G x)
    {r : Fin 44} (hr : 23 ≤ r.val) (v : ℕ) : DDegRegs G (x.set r v) :=
  hx.of_regs_eq fun i hi => by
    have hne : i ≠ r := fun h => by subst h; omega
    simp [Data.set_regs, Function.update_of_ne hne]

theorem DDegRegs.of_write {G : CSRBlueRedGraph} {x : Data 44} (hx : DDegRegs G x)
    (a v : ℕ) : DDegRegs G (x.write a v) :=
  hx.of_regs_eq fun _ _ => rfl

/-! ### Memory Representation Predicates (`ZChainAt`, `PoolListAt`, `BucketsAt`, `DDegMemAt`) -/

section Rep

/-- Singly-linked chain in `zNext` starting from predecessor cell `prev` (`n` = NIL sentinel). -/
@[expose] def ZChainAt (n zNextB : ℕ) (mem : ℕ → ℕ) : ℕ → List (Fin n) → Prop
  | prev, [] => mem (zNextB + prev) = n
  | prev, z :: rest => mem (zNextB + prev) = z.val ∧ ZChainAt n zNextB mem z.val rest

/-- Singly-linked `zList` stored in `zNext[0..n]` with sentinel head at index `n`. -/
@[expose] def ZListAt (n zNextB : ℕ) (mem : ℕ → ℕ) (L : List (Fin n)) : Prop :=
  ZChainAt n zNextB mem n L

theorem ZChainAt.frame {n zNextB : ℕ} {mem mem' : ℕ → ℕ} {prev : ℕ} {L : List (Fin n)}
    (h : ZChainAt n zNextB mem prev L)
    (hprev : mem' (zNextB + prev) = mem (zNextB + prev))
    (hL : ∀ z ∈ L, mem' (zNextB + z.val) = mem (zNextB + z.val)) :
    ZChainAt n zNextB mem' prev L := by
  induction L generalizing prev with
  | nil => simpa [ZChainAt, hprev] using h
  | cons z rest ih =>
    exact ⟨by rw [hprev]; exact h.1,
      ih h.2 (hL z List.mem_cons_self) fun w hw => hL w (List.mem_cons_of_mem z hw)⟩

theorem ZListAt.frame {n zNextB : ℕ} {mem mem' : ℕ → ℕ} {L : List (Fin n)}
    (h : ZListAt n zNextB mem L)
    (heq : ∀ i ≤ n, mem' (zNextB + i) = mem (zNextB + i)) :
    ZListAt n zNextB mem' L :=
  ZChainAt.frame h (heq n le_rfl) fun z _ => heq z.val (Nat.le_of_lt z.isLt)

/-- Singly-linked bucket stack stored in `(poolVert, poolNext)` with strictly decreasing pool
indices `< limit` (`0` = empty, `p + 1` = slot `p`). -/
@[expose] def PoolListAt (n pvB pnB : ℕ) : ℕ → (ℕ → ℕ) → ℕ → List (Fin n) → Prop
  | _, _, 0, [] => True
  | _, _, 0, _ :: _ => False
  | _, _, _ + 1, [] => False
  | limit, mem, p + 1, v :: rest =>
      p < limit ∧ mem (pvB + p) = v.val ∧ PoolListAt n pvB pnB p mem (mem (pnB + p)) rest

theorem PoolListAt.mono {n pvB pnB limit limit' : ℕ} {mem mem' : ℕ → ℕ} {ptr : ℕ}
    {L : List (Fin n)} (h : PoolListAt n pvB pnB limit mem ptr L) (hle : limit ≤ limit')
    (hpv : ∀ p < limit, mem' (pvB + p) = mem (pvB + p))
    (hpn : ∀ p < limit, mem' (pnB + p) = mem (pnB + p)) :
    PoolListAt n pvB pnB limit' mem' ptr L := by
  induction L generalizing limit limit' ptr with
  | nil =>
    cases ptr with
    | zero => trivial
    | succ _ => exact False.elim h
  | cons v rest ih =>
    cases ptr with
    | zero => exact False.elim h
    | succ p =>
      obtain ⟨hp, hv, hrest⟩ := h
      refine ⟨by omega, by rw [hpv p hp]; exact hv, ?_⟩
      rw [hpn p hp]
      exact ih hrest le_rfl (fun q hq => hpv q (by omega)) (fun q hq => hpn q (by omega))

theorem PoolListAt.ptr_le {n pvB pnB limit : ℕ} {mem : ℕ → ℕ} {ptr : ℕ} {L : List (Fin n)}
    (h : PoolListAt n pvB pnB limit mem ptr L) : ptr ≤ limit := by
  cases L with
  | nil => cases ptr with | zero => omega | succ _ => exact False.elim h
  | cons _ _ => cases ptr with | zero => exact False.elim h | succ p => exact h.1

/-- All `n` degree buckets represented in `(bHead, poolVert, poolNext)` within pool size `top`. -/
@[expose] def BucketsAt (n bhB pvB pnB top : ℕ) (mem : ℕ → ℕ)
    (buckets : Fin n → List (Fin n)) : Prop :=
  ∀ d : Fin n, PoolListAt n pvB pnB top mem (mem (bhB + d.val)) (buckets d)

theorem BucketsAt.frame {n bhB pvB pnB top top' : ℕ} {mem mem' : ℕ → ℕ}
    {buckets : Fin n → List (Fin n)} (h : BucketsAt n bhB pvB pnB top mem buckets)
    (hle : top ≤ top')
    (hbh : ∀ d : Fin n, mem' (bhB + d.val) = mem (bhB + d.val))
    (hpv : ∀ p < top, mem' (pvB + p) = mem (pvB + p))
    (hpn : ∀ p < top, mem' (pnB + p) = mem (pnB + p)) :
    BucketsAt n bhB pvB pnB top' mem' buckets := fun d => by
  rw [hbh d]
  exact (h d).mono hle hpv hpn

theorem BucketsAt.empty {n bhB pvB pnB : ℕ} {mem : ℕ → ℕ}
    (h0 : ∀ d : Fin n, mem (bhB + d.val) = 0) :
    BucketsAt n bhB pvB pnB 0 mem (fun _ => []) := fun d => by
  rw [h0 d]; trivial

theorem BucketsAt.push {n bhB pvB pnB top : ℕ} {mem mem' : ℕ → ℕ}
    {buckets : Fin n → List (Fin n)} (h : BucketsAt n bhB pvB pnB top mem buckets)
    (d v : Fin n)
    (hbh_self : mem' (bhB + d.val) = top + 1)
    (hbh_ne : ∀ d' : Fin n, d' ≠ d → mem' (bhB + d'.val) = mem (bhB + d'.val))
    (hpv_top : mem' (pvB + top) = v.val)
    (hpn_top : mem' (pnB + top) = mem (bhB + d.val))
    (hpv_old : ∀ p < top, mem' (pvB + p) = mem (pvB + p))
    (hpn_old : ∀ p < top, mem' (pnB + p) = mem (pnB + p)) :
    BucketsAt n bhB pvB pnB (top + 1) mem' (Function.update buckets d (v :: buckets d)) := by
  intro d'
  by_cases hdd : d' = d
  · subst hdd
    rw [Function.update_self, hbh_self]
    refine ⟨Nat.lt_succ_self top, hpv_top, ?_⟩
    rw [hpn_top]
    exact (h d').mono le_rfl hpv_old hpn_old
  · rw [Function.update_of_ne hdd, hbh_ne d' hdd]
    exact (h d').mono (Nat.le_succ top) hpv_old hpn_old

theorem BucketsAt.pop {n bhB pvB pnB top : ℕ} {mem mem' : ℕ → ℕ}
    {buckets : Fin n → List (Fin n)} (h : BucketsAt n bhB pvB pnB top mem buckets)
    (d x : Fin n) (rest : List (Fin n)) (hbd : buckets d = x :: rest) {p : ℕ}
    (hhead : mem (bhB + d.val) = p + 1)
    (hbh_self : mem' (bhB + d.val) = mem (pnB + p))
    (hbh_ne : ∀ d' : Fin n, d' ≠ d → mem' (bhB + d'.val) = mem (bhB + d'.val))
    (hpv : ∀ q < top, mem' (pvB + q) = mem (pvB + q))
    (hpn : ∀ q < top, mem' (pnB + q) = mem (pnB + q)) :
    BucketsAt n bhB pvB pnB top mem' (Function.update buckets d rest) := by
  intro d'
  by_cases hdd : d' = d
  · subst hdd
    have hd := h d'
    rw [hbd, hhead] at hd
    obtain ⟨hp, _, hrest⟩ := hd
    rw [Function.update_self, hbh_self]
    exact hrest.mono (Nat.le_of_lt hp)
      (fun q hq => hpv q (by omega)) (fun q hq => hpn q (by omega))
  · rw [Function.update_of_ne hdd, hbh_ne d' hdd]
    exact (h d').mono le_rfl hpv hpn

/-- Complete Word-RAM memory invariant matching abstract greedy state `st : DDegState G.n`. -/
structure DDegMemAt (G : CSRBlueRedGraph) (st : DDegState G.n) (poolTop : ℕ)
    (mem : ℕ → ℕ) : Prop where
  hcsr : CSRAt G.adj 3 (4 + G.n) mem
  houtLen : mem (4 + 2 * G.n + G.twoM) = 3 * G.n
  hblue : ∀ u : Fin G.n, mem (5 + 2 * G.n + G.twoM + u.val) = (st.blue u).toNat
  hinX : ∀ u : Fin G.n, mem (5 + 3 * G.n + G.twoM + u.val) = (st.inX u).toNat
  hpsi : ∀ u : Fin G.n, mem (5 + 4 * G.n + G.twoM + u.val) = st.psi u
  havailX : ∀ u : Fin G.n, mem (5 + 5 * G.n + G.twoM + u.val) = (st.availX u).toNat
  havailZ : ∀ u : Fin G.n, mem (5 + 6 * G.n + G.twoM + u.val) = (st.availZ u).toNat
  hinNz : ∀ u : Fin G.n, mem (5 + 7 * G.n + G.twoM + u.val) = (st.inNz u).toNat
  hblueDeg : ∀ u : Fin G.n, mem (5 + 8 * G.n + G.twoM + u.val) = st.blueDeg u
  hbuckets : BucketsAt G.n (5 + 9 * G.n + G.twoM) (6 + 15 * G.n + G.twoM)
    (6 + 16 * G.n + 2 * G.twoM) poolTop mem st.buckets
  hzList : ZListAt G.n (5 + 11 * G.n + G.twoM) mem st.zList
  hmarkNx : ∀ v w : Fin G.n, st.availX v = true → mem (5 + 10 * G.n + G.twoM + w.val) ≠ v.val + 1
  hpool_bound : poolTop + (∑ w : Fin G.n, if st.blue w then (G.adj w).length else 0) ≤
    G.n + G.twoM

theorem DDegMemAt.poolTop_le {G : CSRBlueRedGraph} {st : DDegState G.n} {poolTop : ℕ}
    {mem : ℕ → ℕ} (h : DDegMemAt G st poolTop mem) : poolTop ≤ G.n + G.twoM := by
  have := h.hpool_bound; omega

end Rep

/-! ### Phase 0: Setup (`dDegSetupCode`) -/

section Phase0

/-- Phase 0: read `n` and `2m`, initialize all 23 base pointers, `rPoolTop := 0`, `rCurDeg := n`,
and write the output length `3 * n` at `rOutPtr`. -/
def dDegSetupCode : Code .standard 44 := ram[
  rZero ← #0;
  rOne ← #1;
  rN ← *rOne;
  rAddr ← #2;
  rTwoM ← *rAddr;
  rOffB ← #3;
  rAddr ← #4;
  rEdgeB ← rAddr + rN;
  rBlueInB ← rEdgeB + rTwoM;
  rOutPtr ← rBlueInB + rN;
  rBlueOutB ← rOutPtr + rOne;
  rInXOutB ← rBlueOutB + rN;
  rPsiOutB ← rInXOutB + rN;
  rAvailXB ← rPsiOutB + rN;
  rAvailZB ← rAvailXB + rN;
  rInNzB ← rAvailZB + rN;
  rBlueDegB ← rInNzB + rN;
  rBHeadB ← rBlueDegB + rN;
  rMarkNxB ← rBHeadB + rN;
  rZNextB ← rMarkNxB + rN;
  rTmp ← rZNextB + rN;
  rScdB ← rTmp + rOne;
  rZPermB ← rScdB + rN;
  rZBufB ← rZPermB + rN;
  rPoolVertB ← rZBufB + rN;
  rTmp ← rPoolVertB + rN;
  rPoolNextB ← rTmp + rTwoM;
  rPoolTop ← #0;
  rCurDeg ← rN;
  rTmp ← rN + rN;
  rTmp ← rTmp + rN;
  *rOutPtr ← rTmp ]

theorem dDegSetupCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) :
    ∃ y, ExecWithin w dDegSetupCode (Data.init G.encodeCSR) y 32 ∧
      DDegRegs G y ∧ y.regs rPoolTop = 0 ∧ y.regs rCurDeg = G.n ∧
      y.mem (4 + 2 * G.n + G.twoM) = 3 * G.n ∧
      (∀ a, a ≠ 4 + 2 * G.n + G.twoM → y.mem a = (Data.init G.encodeCSR : Data 44).mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  apply WP.exists_execWithin
  unfold dDegSetupCode
  have hn := G.init_n (r := 44)
  have hm := G.init_twoM (r := 44)
  wram_exec [hn, hm]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, by wram_simp, by wram_simp, ?_, ?_⟩
  case refine_24 =>
    wram_simp [Data.write_mem]
    have hidx : 4 + G.n + G.twoM + G.n = 4 + 2 * G.n + G.twoM := by omega
    rw [hidx, Function.update_self]; omega
  case refine_25 =>
    intro a ha
    wram_simp [Data.write_mem]
    rw [Function.update_of_ne (by omega)]
  all_goals first | (wram_simp; done) | (wram_simp; omega)

end Phase0

/-! ### Phase 1: Second-Neighborhood Degree Sums (`dDegScdCode`) -/

section Phase1

theorem secondNeighborhoodSum_le_sq (G : CSRBlueRedGraph) (u : Fin G.n) :
    secondNeighborhoodSum G.toSimpleGraph u ≤ G.n * G.n := by
  rw [G.secondNeighborhoodSum_eq_list_sum u]
  have hdeg : ∀ w : Fin G.n, (G.adj w).length ≤ G.n := fun w => by
    rw [← List.toFinset_card_of_nodup (G.nodup w)]
    exact (Finset.card_le_univ _).trans (by simp)
  have hlen : (G.adj u).length ≤ G.n := hdeg u
  have hsum : ((G.adj u).map fun w => (G.adj w).length).sum ≤ (G.adj u).length * G.n := by
    have hmap : ∀ L : List (Fin G.n), (L.map fun w => (G.adj w).length).sum ≤ L.length * G.n := by
      intro L
      induction L with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hdeg a
        calc (G.adj a).length + (rest.map fun w => (G.adj w).length).sum
            ≤ G.n + rest.length * G.n := Nat.add_le_add ha ih
          _ = (rest.length + 1) * G.n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact hmap (G.adj u)
  exact hsum.trans (Nat.mul_le_mul_right G.n hlen)

/-- Inner header of Phase 1: load `off[u]`, `off[u + 1]` and zero `rSum`. -/
def dDegScdInnerInit : Code .standard 44 := ram[
  rAddr ← rOffB + rU;
  rJ ← *rAddr;
  rAddr ← rAddr + rOne;
  rJEnd ← *rAddr;
  rSum ← #0 ]

/-- Inner loop of Phase 1: accumulate `deg(w) = off[w + 1] - off[w]` over `w ∈ adj[u]`. -/
def dDegScdInnerLoop : Code .standard 44 := ram[
  while rJ < rJEnd do [
    rAddr ← rEdgeB + rJ;
    rW ← *rAddr;
    rAddr ← rOffB + rW;
    rTmp ← *rAddr;
    rAddr ← rAddr + rOne;
    rTmp2 ← *rAddr;
    rTmp2 ← rTmp2 - rTmp;
    rSum ← rSum + rTmp2;
    rJ ← rJ + rOne ] ]

/-- One vertex step of Phase 1: compute `scd[u] = ∑_{w ∈ adj u} deg(w)` and advance `rU`. -/
def dDegScdBody : Code .standard 44 :=
  (dDegScdInnerInit.seq dDegScdInnerLoop).seq (ram[
    rAddr ← rScdB + rU;
    *rAddr ← rSum;
    rU ← rU + rOne ])

/-- Phase 1: fill `rScdB[0..n)` with `scdKeyList G` in `O(n + m)` instructions. -/
def dDegScdCode : Code .standard 44 := ram[
  rU ← #0;
  while rU < rN do [ ⟪dDegScdBody⟫ ] ]

private theorem dDegScdInner_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) (u : Fin G.n) {x : Data 44}
    (hregs : DDegRegs G x) (hU : x.regs rU = u.val) (hpt : x.regs rPoolTop = 0)
    (hcd : x.regs rCurDeg = G.n) (hcsr : CSRAt G.adj 3 (4 + G.n) x.mem) :
    ∃ y, ExecWithin w (dDegScdInnerInit.seq dDegScdInnerLoop) x y (11 * (G.adj u).length + 7) ∧
      DDegRegs G y ∧ y.regs rU = u.val ∧ y.regs rPoolTop = 0 ∧ y.regs rCurDeg = G.n ∧
      y.regs rSum = secondNeighborhoodSum G.toSimpleGraph u ∧ y.mem = x.mem := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let off0 := csrOffset G.adj u.val
  let off1 := csrOffset G.adj (u.val + 1)
  have hsucc : off1 = off0 + (G.adj u).length := G.csrOffset_succ_eq u
  have hfitOff1 : Fits w off1 :=
    hfit.of_le (by have := G.csrOffset_succ_le_twoM u; dsimp [off1]; omega)
  have hpref : ExecWithin w dDegScdInnerInit x
      (((((x.set rAddr (3 + u.val)).set rJ off0).set rAddr (3 + u.val + 1)).set rJEnd off1).set
        rSum 0) 5 := by
    have hm0 : x.mem (3 + u.val) = off0 := hcsr.1 u.val (Nat.le_of_lt u.isLt)
    have hm1 : x.mem (3 + u.val + 1) = off1 := by
      have ha : 3 + u.val + 1 = 3 + (u.val + 1) := by omega
      rw [ha]; exact hcsr.1 (u.val + 1) (show u.val + 1 ≤ G.n by omega)
    unfold dDegScdInnerInit
    wram_exec [hregs.hOffB, hU, hregs.hOne, hm0, hm1]
  let x₀ := ((((x.set rAddr (3 + u.val)).set rJ off0).set rAddr (3 + u.val + 1)).set
    rJEnd off1).set rSum 0
  let P (j : ℕ) (y : Data 44) : Prop :=
    DDegRegs G y ∧ y.regs rU = u.val ∧ y.regs rPoolTop = 0 ∧ y.regs rCurDeg = G.n ∧
    y.regs rJEnd = off1 ∧ off0 ≤ j ∧ y.mem = x.mem ∧
    y.regs rSum = (((G.adj u).take (j - off0)).map fun v => (G.adj v).length).sum
  have hbody (y : Data 44) (hy : P (y.regs rJ) y) (hlt : y.regs rJ < off1) :
      ∃ z, ExecWithin w (ram[
          rAddr ← rEdgeB + rJ; rW ← *rAddr; rAddr ← rOffB + rW; rTmp ← *rAddr;
          rAddr ← rAddr + rOne; rTmp2 ← *rAddr; rTmp2 ← rTmp2 - rTmp;
          rSum ← rSum + rTmp2; rJ ← rJ + rOne ]) y z 9 ∧
        P (y.regs rJ + 1) z ∧ z.regs rJ = y.regs rJ + 1 := by
    obtain ⟨hry, hru, hrpt, hrcd, hjend, hge, hmem, hsum⟩ := hy
    let k := y.regs rJ - off0
    have hk : k < (G.adj u).length := by omega
    let wv : Fin G.n := (G.adj u)[k]
    have hlt2 : y.regs rJ < G.twoM := by
      have := G.csrOffset_succ_le_twoM u; dsimp [off1] at hlt; omega
    have hedge : y.mem (4 + G.n + y.regs rJ) = wv.val := by
      rw [hmem, show 4 + G.n + y.regs rJ = 4 + G.n + off0 + k by omega]
      exact hcsr.2 u k hk
    have hw0 : y.mem (3 + wv.val) = csrOffset G.adj wv.val := by
      rw [hmem]; exact hcsr.1 wv.val (Nat.le_of_lt wv.isLt)
    have hw1 : y.mem (3 + wv.val + 1) = csrOffset G.adj (wv.val + 1) := by
      rw [hmem, show 3 + wv.val + 1 = 3 + (wv.val + 1) by omega]
      exact hcsr.1 (wv.val + 1) (show wv.val + 1 ≤ G.n by omega)
    have hwsucc : csrOffset G.adj (wv.val + 1) = csrOffset G.adj wv.val + (G.adj wv).length :=
      G.csrOffset_succ_eq wv
    have hsubw : csrOffset G.adj (wv.val + 1) - csrOffset G.adj wv.val = (G.adj wv).length := by
      omega
    have htake : (G.adj u).take (y.regs rJ + 1 - off0) = (G.adj u).take k ++ [wv] := by
      rw [show y.regs rJ + 1 - off0 = k + 1 by omega, List.take_succ_eq_append_getElem hk]
    have hsum_step : y.regs rSum + (G.adj wv).length =
        (((G.adj u).take (y.regs rJ + 1 - off0)).map fun v => (G.adj v).length).sum := by
      rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hsum]
    have hsum_le : y.regs rSum + (G.adj wv).length ≤ G.n * G.n := by
      rw [hsum_step]
      have hsub := (List.take_sublist (y.regs rJ + 1 - off0) (G.adj u)).map
        (fun v => (G.adj v).length)
      have hle_sum : (((G.adj u).take (y.regs rJ + 1 - off0)).map
          fun v => (G.adj v).length).sum ≤ ((G.adj u).map fun v => (G.adj v).length).sum :=
        hsub.sum_le_sum (fun _ _ => Nat.zero_le _)
      rw [← G.secondNeighborhoodSum_eq_list_sum u] at hle_sum
      exact hle_sum.trans (secondNeighborhoodSum_le_sq G u)
    have hfitW1 : Fits w (csrOffset G.adj (wv.val + 1)) :=
      hfit.of_le (by have := G.csrOffset_succ_le_twoM wv; omega)
    apply WP.exists_execWithin
    wram_exec [hry.hEdgeB, hry.hOffB, hry.hOne, hedge, hw0, hw1, hsubw]
    refine ⟨⟨hry.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _,
      by wram_simp [hru], by wram_simp [hrpt], by wram_simp [hrcd], by wram_simp [hjend],
      by omega, by wram_simp [hmem], by wram_simp [hsum_step]⟩, by wram_simp⟩
  have hx₀ : P (x₀.regs rJ) x₀ :=
    ⟨hregs.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_set (by decide) _ |>.of_set (by decide) _,
      by wram_simp [x₀, hU], by wram_simp [x₀, hpt], by wram_simp [x₀, hcd],
      by wram_simp [x₀], by wram_simp [x₀]; exact le_rfl, rfl, by wram_simp [x₀]; simp⟩
  obtain ⟨y, hy, ⟨hry, hru, hrpt, hrcd, _, _, hmem, hsum⟩, _⟩ := ExecWithin.loop_count P
    (fun y hy => hy.2.2.2.2.1) hbody (by wram_simp [x₀]; omega) hx₀
  have hsub : off1 - x₀.regs rJ = (G.adj u).length := by wram_simp [x₀]; omega
  refine ⟨y, (hpref.seq hy).mono (by rw [hsub]; omega), hry, hru, hrpt, hrcd, ?_, hmem⟩
  rw [hsum, show off1 - off0 = (G.adj u).length by omega, List.take_length,
    G.secondNeighborhoodSum_eq_list_sum u]

theorem dDegScdCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) {x : Data 44}
    (hregs : DDegRegs G x) (hpt : x.regs rPoolTop = 0) (hcd : x.regs rCurDeg = G.n)
    (hcsr : CSRAt G.adj 3 (4 + G.n) x.mem) :
    ∃ y, ExecWithin w dDegScdCode x y (20 * G.n + 11 * G.twoM + 3) ∧
      DDegRegs G y ∧ y.regs rPoolTop = 0 ∧ y.regs rCurDeg = G.n ∧
      Block.HoldsList (6 + 12 * G.n + G.twoM) (scdKeyList G) y.mem ∧
      (∀ a, ¬ (6 + 12 * G.n + G.twoM ≤ a ∧ a < 6 + 13 * G.n + G.twoM) → y.mem a = x.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let S := 6 + 12 * G.n + G.twoM
  let Inv (y : Data 44) : Prop :=
    DDegRegs G y ∧ y.regs rPoolTop = 0 ∧ y.regs rCurDeg = G.n ∧ y.regs rU ≤ G.n ∧
    (∀ u : Fin G.n, u.val < y.regs rU →
      y.mem (S + u.val) = secondNeighborhoodSum G.toSimpleGraph u) ∧
    (∀ a, ¬ (S ≤ a ∧ a < S + G.n) → y.mem a = x.mem a)
  let Φ (y : Data 44) : ℕ :=
    20 * (G.n - y.regs rU) +
      11 * ∑ u : Fin G.n, if u.val < y.regs rU then 0 else (G.adj u).length
  have hstep : ∀ y, Inv y → (Cond.lt rU rN).Holds y →
      ∃ z t, ExecWithin w dDegScdBody y z t ∧ Inv z ∧ Φ z + (t + 2) ≤ Φ y := by
    intro y ⟨hry, hrpt, hrcd, hle, hpre, hfr⟩ hc
    have hlt : y.regs rU < G.n := by simpa only [Cond.holds_lt, hry.hN] using hc
    let u : Fin G.n := ⟨y.regs rU, hlt⟩
    have hcsr_y : CSRAt G.adj 3 (4 + G.n) y.mem :=
      ⟨fun a ha => by rw [hfr _ (by dsimp [S]; omega)]; exact hcsr.1 a ha,
       fun a k hk => by
        have := G.csrOffset_add_lt_twoM a hk
        rw [hfr _ (by dsimp [S]; omega)]; exact hcsr.2 a k hk⟩
    obtain ⟨y1, hy1, hry1, hru1, hrpt1, hrcd1, hsum1, hmem1⟩ :=
      dDegScdInner_spec G hfit u hry rfl hrpt hrcd hcsr_y
    have htail : ∃ z, ExecWithin w (ram[ rAddr ← rScdB + rU; *rAddr ← rSum; rU ← rU + rOne ])
        y1 z 3 ∧ Inv z ∧ z.regs rU = y.regs rU + 1 := by
      apply WP.exists_execWithin
      wram_exec [hry1.hScdB, hru1, hry1.hOne, hsum1]
      refine ⟨⟨hry1.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _,
        by wram_simp [hrpt1], by wram_simp [hrcd1], by wram_simp; omega, ?_, ?_⟩,
        by wram_simp; rfl⟩
      · intro v hv
        wram_simp [Data.write_mem, Data.set_mem] at hv ⊢
        rw [hmem1]
        by_cases hvu : v.val = u.val
        · have hveq : v = u := Fin.ext hvu
          subst hveq; dsimp [S]; rw [Function.update_self]
        · rw [Function.update_of_ne (by dsimp [S, u] at hvu ⊢; omega)]
          exact hpre v (by dsimp [u] at hv hvu; omega)
      · intro a ha
        wram_simp [Data.write_mem, Data.set_mem]
        rw [Function.update_of_ne (by dsimp [S] at ha ⊢; omega), hmem1]
        exact hfr a ha
    obtain ⟨z, hz, hIz, hzu⟩ := htail
    refine ⟨z, 11 * (G.adj u).length + 10, (hy1.seq hz).mono (by omega), hIz, ?_⟩
    · dsimp only [Φ]
      rw [hzu]
      have hdrop :
          (∑ v : Fin G.n, if v.val < y.regs rU + 1 then 0 else (G.adj v).length) +
            (G.adj u).length =
          ∑ v : Fin G.n, if v.val < y.regs rU then 0 else (G.adj v).length := by
        have hpt' : ∀ v : Fin G.n,
            (if v.val < y.regs rU + 1 then 0 else (G.adj v).length) +
              (if v = u then (G.adj u).length else 0) =
            if v.val < y.regs rU then 0 else (G.adj v).length := fun v => by
          by_cases hvu : v = u
          · subst hvu; simp [u]
          · have hne : v.val ≠ y.regs rU := fun h => hvu (Fin.ext h)
            have : (v.val < y.regs rU + 1) ↔ (v.val < y.regs rU) := by omega
            simp [hvu, this]
        calc (∑ v : Fin G.n, if v.val < y.regs rU + 1 then 0 else (G.adj v).length) +
              (G.adj u).length
            = ∑ v : Fin G.n,
                ((if v.val < y.regs rU + 1 then 0 else (G.adj v).length) +
                  if v = u then (G.adj u).length else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u]; simp
          _ = ∑ v : Fin G.n, if v.val < y.regs rU then 0 else (G.adj v).length :=
              Finset.sum_congr rfl fun v _ => hpt' v
      omega
  let x₀ := x.set rU 0
  have hinit : ExecWithin (B := .standard) w (ram[ rU ← #0 ]) x x₀ 1 := by wram_exec
  have hx₀ : Inv x₀ :=
    ⟨hregs.of_set (by decide) _, by wram_simp [x₀, hpt], by wram_simp [x₀, hcd], by simp [x₀],
      fun _ h => by simp [x₀] at h, fun _ _ => rfl⟩
  obtain ⟨y, hloop, ⟨hry, hrpt, hrcd, hle, hpre, hfr⟩, hstop⟩ :=
    execWithin_loop_potential Inv Φ hstep x₀ hx₀
  have hueq : y.regs rU = G.n := by
    simp only [Cond.holds_lt, hry.hN, not_lt] at hstop; omega
  have hΦ0 : Φ x₀ = 20 * G.n + 11 * G.twoM := by
    simp only [Φ, x₀, Data.set_regs, Function.update_self, Nat.sub_zero, Nat.not_lt_zero,
      ↓reduceIte, G.twoM_eq_sum_lengths]
  refine ⟨y, (hinit.seq hloop).mono (by rw [hΦ0]; omega), hry, hrpt, hrcd, ?_,
    fun a ha => hfr a (by dsimp [S]; omega)⟩
  intro ⟨i, hi⟩
  have hiN : i < G.n := by simpa [length_scdKeyList] using hi
  change y.mem (6 + 12 * G.n + G.twoM + i) = (scdKeyList G)[i]
  rw [hpre ⟨i, hiN⟩ (by omega), getElem_scdKeyList]

end Phase1

/-! ### Phase 2: Stable Merge Sort by `scd_nbr` (`dDegSortCode`) -/

section Phase2

/-- Load `mergeSortPerm` arguments into scratch bank `26..43`. -/
def dDegSortPrep : Code .standard 44 :=
  (Code.op (Op.copy (msMap Reg.len) rN)).seq
  ((Code.op (Op.copy (msMap Reg.keyBase) rScdB)).seq
  ((Code.op (Op.copy (msMap Reg.permBase) rZPermB)).seq
   (Code.op (Op.copy (msMap Reg.bufBase) rZBufB))))

/-- Phase 2: sort vertices stably by `scd_nbr` using `MergeSort.mergeSortPerm` on bank `26..43`. -/
def dDegSortCode : Code .standard 44 :=
  dDegSortPrep.seq (mergeSortPerm.rename msMap)

theorem dDegSortCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) {x : Data 44}
    (hregs : DDegRegs G x) (hpt : x.regs rPoolTop = 0) (hcd : x.regs rCurDeg = G.n)
    (hkeys : Block.HoldsList (6 + 12 * G.n + G.twoM) (scdKeyList G) x.mem) :
    ∃ y, ExecWithin w dDegSortCode x y (52 * G.n * Nat.clog 2 G.n + 5 * G.n + 11) ∧
      DDegRegs G y ∧ y.regs rPoolTop = 0 ∧ y.regs rCurDeg = G.n ∧
      Block.HoldsList (6 + 13 * G.n + G.twoM) ((zOrder G).map Fin.val) y.mem ∧
      (∀ a, ¬ (6 + 13 * G.n + G.twoM ≤ a ∧ a < 6 + 15 * G.n + G.twoM) → y.mem a = x.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let x1 := (((x.set (msMap Reg.len) G.n).set
    (msMap Reg.keyBase) (6 + 12 * G.n + G.twoM)).set
    (msMap Reg.permBase) (6 + 13 * G.n + G.twoM)).set
    (msMap Reg.bufBase) (6 + 14 * G.n + G.twoM)
  have hprep : ExecWithin w dDegSortPrep x x1 4 := by
    unfold dDegSortPrep
    wram_exec [hregs.hN, hregs.hScdB, hregs.hZPermB, hregs.hZBufB]
  have hx1_comap :
      (x1.comap msMap).regs Reg.len = (scdKeyList G).length ∧
      (x1.comap msMap).regs Reg.keyBase = 6 + 12 * G.n + G.twoM ∧
      (x1.comap msMap).regs Reg.permBase = 6 + 13 * G.n + G.twoM ∧
      (x1.comap msMap).regs Reg.bufBase = 6 + 14 * G.n + G.twoM := by
    rw [length_scdKeyList]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      simp only [Data.comap_regs, x1]
      wram_simp
  have hsort_raw := mergeSortPerm_exec (w := w)
    (kb := 6 + 12 * G.n + G.twoM) (pb := 6 + 13 * G.n + G.twoM)
    (bb := 6 + 14 * G.n + G.twoM) (scdKeyList G) (x1.comap msMap)
    hx1_comap.1 hx1_comap.2.1 hx1_comap.2.2.1 hx1_comap.2.2.2 hkeys
    (by rw [length_scdKeyList]; omega) (by rw [length_scdKeyList]; omega)
    (hfit.of_le (by rw [length_scdKeyList]; omega))
  obtain ⟨y, hy, ⟨perm, hmod, hhold, hperm, hpw, _, _, _, _, _⟩, hframe⟩ :=
    ExecWithin.rename_post msMap_injective hsort_raw
  have hperm_eq : perm = (zOrder G).map Fin.val := by
    rw [length_scdKeyList] at hperm
    exact perm_eq_zOrder_map_val G hperm hpw
  have hx1_regs : DDegRegs G x1 :=
    hregs.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_set (by decide) _ |>.of_set (by decide) _
  have hry : DDegRegs G y :=
    hx1_regs.of_regs_eq fun i hi => hframe i fun j => msMap_ne_of_lt j i (by omega)
  have hrpt : y.regs rPoolTop = 0 := by
    rw [hframe rPoolTop (fun j => msMap_ne_of_lt j rPoolTop (by decide))]
    dsimp only [x1]; wram_simp [hpt]
  have hrcd : y.regs rCurDeg = G.n := by
    rw [hframe rCurDeg (fun j => msMap_ne_of_lt j rCurDeg (by decide))]
    dsimp only [x1]; wram_simp [hcd]
  refine ⟨y, (hprep.seq hy).mono (by rw [length_scdKeyList]; omega), hry, hrpt, hrcd,
    hperm_eq ▸ hhold, fun a ha => ?_⟩
  have hmod' := Modifies.block_iff.mp hmod a
  rw [length_scdKeyList] at hmod'
  exact hmod' (by dsimp only; omega)

end Phase2

/-! ### Phase 3: Initialize `zNext`, Flags, `blueDeg`, and Lazy Buckets (`dDegInitCode`) -/

section Phase3

/-- Phase 3a: initialize traversal pointers for threading `zNext`. -/
def dDegBuildZNextInit : Code .standard 44 := ram[ rPrev ← rN; rU ← #0 ]

/-- Loop body threading `zPerm[0..n)` into `zNext[0..n]`. -/
def dDegBuildZNextLoop : Code .standard 44 := ram[
  while rU < rN do [
    rAddr ← rZPermB + rU;
    rCurr ← *rAddr;
    rAddr ← rZNextB + rPrev;
    *rAddr ← rCurr;
    rPrev ← rCurr;
    rU ← rU + rOne ] ]

/-- Terminate `zNext` chain with NIL sentinel `n`. -/
def dDegBuildZNextTail : Code .standard 44 := ram[
  rAddr ← rZNextB + rPrev;
  *rAddr ← rN ]

/-- Phase 3a: thread `zPerm[0..n)` into singly-linked `zNext[0..n]` (head at `+ n`, NIL = `n`). -/
def dDegBuildZNextCode : Code .standard 44 :=
  dDegBuildZNextInit.seq (dDegBuildZNextLoop.seq dDegBuildZNextTail)

private theorem zChainAt_of_prefix {n zNextB : ℕ} {mem : ℕ → ℕ} {L : List (Fin n)}
    (hhead : ∀ h0 : 0 < L.length, mem (zNextB + n) = (L[0]).val)
    (hstep : ∀ i (hi : i + 1 < L.length), mem (zNextB + (L[i]'(by omega)).val) = (L[i + 1]).val)
    (htail : (L = [] → mem (zNextB + n) = n) ∧
      ∀ hpos : 0 < L.length, mem (zNextB + (L[L.length - 1]'(by omega)).val) = n) :
    ZListAt n zNextB mem L := by
  have haux : ∀ k (hk : k ≤ L.length),
      let prev := if hk0 : k = 0 then n else (L[k - 1]'(by omega)).val
      ZChainAt n zNextB mem prev (L.drop k) := by
    intro k hk
    have hrev : ∀ m (hm : m ≤ L.length),
        let k := L.length - m
        let prev := if hk0 : k = 0 then n else (L[k - 1]'(by omega)).val
        ZChainAt n zNextB mem prev (L.drop k) := by
      intro m
      induction m with
      | zero =>
        intro _
        dsimp only [Nat.sub_zero]
        rw [List.drop_length]
        unfold ZChainAt
        split_ifs with h0
        · exact htail.1 (List.eq_nil_of_length_eq_zero h0)
        · exact htail.2 (by omega)
      | succ m ih =>
        intro hm
        have hlt : L.length - (m + 1) < L.length := by omega
        have hdrop : L.drop (L.length - (m + 1)) =
            L[L.length - (m + 1)] :: L.drop (L.length - m) := by
          rw [List.drop_eq_getElem_cons hlt]
          congr 2; omega
        dsimp only
        rw [hdrop]
        unfold ZChainAt
        refine ⟨?_, ?_⟩
        · split_ifs with h0
          · have heq0 : L.length - (m + 1) = 0 := h0
            simpa [heq0] using hhead (by omega)
          · have hidx : L.length - (m + 1) - 1 + 1 = L.length - (m + 1) := by omega
            have hs := hstep (L.length - (m + 1) - 1) (by omega)
            simpa [hidx] using hs
        · have hih := ih (by omega)
          have hne0 : L.length - m ≠ 0 := by omega
          have hsub : L.length - m - 1 = L.length - (m + 1) := by omega
          simpa [hne0, hsub] using hih
    simpa [Nat.sub_sub_self hk] using hrev (L.length - k) (by omega)
  simpa [ZListAt] using haux 0 (Nat.zero_le _)

theorem dDegBuildZNextCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) {x : Data 44}
    (hregs : DDegRegs G x) (hpt : x.regs rPoolTop = 0) (hcd : x.regs rCurDeg = G.n)
    (hperm : Block.HoldsList (6 + 13 * G.n + G.twoM) ((zOrder G).map Fin.val) x.mem) :
    ∃ y, ExecWithin w dDegBuildZNextCode x y (8 * G.n + 7) ∧
      DDegRegs G y ∧ y.regs rPoolTop = 0 ∧ y.regs rCurDeg = G.n ∧
      ZListAt G.n (5 + 11 * G.n + G.twoM) y.mem (zOrder G) ∧
      (∀ a, ¬ (5 + 11 * G.n + G.twoM ≤ a ∧ a ≤ 5 + 12 * G.n + G.twoM) → y.mem a = x.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let ZB := 5 + 11 * G.n + G.twoM
  let L := zOrder G
  have hLlen : L.length = G.n := length_zOrder G
  have hLnd : L.Nodup := zOrder_nodup G
  let prevAt (k : ℕ) : ℕ :=
    if hk : 0 < k ∧ k ≤ G.n then (L[k - 1]'(by omega)).val else G.n
  let P (k : ℕ) (y : Data 44) : Prop :=
    DDegRegs G y ∧ y.regs rPoolTop = 0 ∧ y.regs rCurDeg = G.n ∧
    k ≤ G.n ∧ y.regs rPrev = prevAt k ∧
    (0 < k → (h0 : 0 < L.length) → y.mem (ZB + G.n) = (L[0]'h0).val) ∧
    (∀ i (hi : i + 1 < k) (hL : i + 1 < L.length),
      y.mem (ZB + (L[i]'(by omega)).val) = (L[i + 1]'hL).val) ∧
    (∀ a, ¬ (ZB ≤ a ∧ a ≤ ZB + G.n) → y.mem a = x.mem a)
  have hbody (y : Data 44) (hy : P (y.regs rU) y) (hlt : y.regs rU < G.n) :
      ∃ z, ExecWithin w (ram[
          rAddr ← rZPermB + rU; rCurr ← *rAddr; rAddr ← rZNextB + rPrev;
          *rAddr ← rCurr; rPrev ← rCurr; rU ← rU + rOne ]) y z 6 ∧
        P (y.regs rU + 1) z ∧ z.regs rU = y.regs rU + 1 := by
    obtain ⟨hry, hrpt, hrcd, hle, hprev, hhead, hlinks, hfr⟩ := hy
    have hread : y.mem (6 + 13 * G.n + G.twoM + y.regs rU) = (L[y.regs rU]'(by omega)).val := by
      rw [hfr _ (by dsimp [ZB]; omega)]
      have hget := hperm.get (y.regs rU) (by simp [L, hLlen, hlt])
      simpa [L] using hget
    have hprev_le : prevAt (y.regs rU) ≤ G.n := by
      dsimp only [prevAt]
      split_ifs with h0
      · exact Nat.le_of_lt (L[y.regs rU - 1]'(by omega)).isLt
      · exact le_rfl
    have hcurr_lt : (L[y.regs rU]'(by omega)).val < G.n := (L[y.regs rU]'(by omega)).isLt
    apply WP.exists_execWithin
    wram_exec [hry.hZPermB, hry.hZNextB, hry.hOne, hprev, hread]
    refine ⟨⟨hry.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_write _ _ |>.of_set (by decide) _ |>.of_set (by decide) _,
      by wram_simp [hrpt], by wram_simp [hrcd], by omega, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · wram_simp [prevAt]
      split_ifs
      · rfl
      · omega
    · intro _ h0L
      wram_simp [Data.write_mem, Data.set_mem]
      by_cases h0 : y.regs rU = 0
      · have hp : prevAt (y.regs rU) = G.n := by simp [prevAt, h0]
        rw [hp]; dsimp [ZB]; rw [Function.update_self]; simp [h0]
      · have h0' : 0 < y.regs rU := by omega
        have hp : prevAt (y.regs rU) = (L[y.regs rU - 1]'(by omega)).val := by
          simp [prevAt, h0', hle]
        have hlt_n : prevAt (y.regs rU) < G.n := by
          rw [hp]; exact (L[y.regs rU - 1]'(by omega)).isLt
        rw [Function.update_of_ne (by dsimp [ZB]; omega)]
        exact hhead (by omega) h0L
    · intro i hi hLi
      wram_simp [Data.write_mem, Data.set_mem]
      by_cases hieq : i + 1 = y.regs rU
      · have h0 : 0 < y.regs rU := by omega
        have hp : prevAt (y.regs rU) = (L[i]'(by omega)).val := by
          simp only [prevAt, h0, hle, and_self, ↓reduceDIte]
          congr 2; omega
        rw [hp]; dsimp [ZB]; rw [Function.update_self]
        congr 2; omega
      · have hne_idx : i < y.regs rU - 1 := by omega
        have hne_val : (L[i]'(by omega)).val ≠ prevAt (y.regs rU) := by
          dsimp only [prevAt]
          split_ifs with h0
          · intro heq
            have hfin : L[i]'(by omega) = L[y.regs rU - 1]'(by omega) := Fin.ext heq
            have hidx := (List.nodup_iff_injective_getElem.mp hLnd)
              (a₁ := ⟨i, by omega⟩) (a₂ := ⟨y.regs rU - 1, by omega⟩) hfin
            have hve := congrArg Fin.val hidx
            dsimp at hve; omega
          · exact Nat.ne_of_lt (L[i]'(by omega)).isLt
        rw [Function.update_of_ne (by dsimp [ZB]; omega)]
        exact hlinks i (by omega) hLi
    · intro a ha
      wram_simp [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne (by dsimp [ZB] at ha ⊢; omega)]
      exact hfr a ha
  let x₀ := (x.set rPrev G.n).set rU 0
  have hinit : ExecWithin w dDegBuildZNextInit x x₀ 2 := by
    unfold dDegBuildZNextInit; wram_exec [hregs.hN]
  have hx₀ : P (x₀.regs rU) x₀ :=
    ⟨hregs.of_set (by decide) _ |>.of_set (by decide) _,
      by wram_simp [x₀, hpt], by wram_simp [x₀, hcd], by simp [x₀],
      by wram_simp [x₀, prevAt]; simp, fun h _ => by simp [x₀] at h,
      fun _ h _ => by simp [x₀] at h, fun _ _ => rfl⟩
  obtain ⟨y1, hy1, ⟨hry1, hrpt1, hrcd1, _, hprev1, hhead1, hlinks1, hfr1⟩, _⟩ :=
    ExecWithin.loop_count P (fun y hy => hy.1.hN) hbody (by simp [x₀]) hx₀
  have hprev1_le : prevAt G.n ≤ G.n := by
    dsimp only [prevAt]
    split_ifs with h0
    · exact Nat.le_of_lt (L[G.n - 1]'(by omega)).isLt
    · exact le_rfl
  have htail : ∃ y, ExecWithin w dDegBuildZNextTail y1 y 2 ∧
      DDegRegs G y ∧ y.regs rPoolTop = 0 ∧ y.regs rCurDeg = G.n ∧
      ZListAt G.n ZB y.mem L ∧
      (∀ a, ¬ (ZB ≤ a ∧ a ≤ ZB + G.n) → y.mem a = x.mem a) := by
    apply WP.exists_execWithin
    unfold dDegBuildZNextTail
    wram_exec [hry1.hZNextB, hry1.hN, hprev1]
    refine ⟨hry1.of_set (by decide) _ |>.of_write _ _, by wram_simp [hrpt1],
      by wram_simp [hrcd1], ?_, ?_⟩
    · refine zChainAt_of_prefix ?_ ?_ ⟨?_, ?_⟩
      · intro hpos
        wram_simp [Data.write_mem, Data.set_mem]
        have hpos' : 0 < G.n := by omega
        have hp : prevAt G.n = (L[G.n - 1]'(by omega)).val := by simp [prevAt, hpos']
        have hlt_n : prevAt G.n < G.n := by rw [hp]; exact (L[G.n - 1]'(by omega)).isLt
        rw [Function.update_of_ne (by dsimp [ZB]; omega)]
        exact hhead1 (by omega) hpos
      · intro i hi
        wram_simp [Data.write_mem, Data.set_mem]
        have hpos' : 0 < G.n := by omega
        have hp : prevAt G.n = (L[G.n - 1]'(by omega)).val := by simp [prevAt, hpos']
        have hne : (L[i]'(by omega)).val ≠ prevAt G.n := by
          rw [hp]
          intro heq
          have hfin : L[i]'(by omega) = L[G.n - 1]'(by omega) := Fin.ext heq
          have hidx := (List.nodup_iff_injective_getElem.mp hLnd)
            (a₁ := ⟨i, by omega⟩) (a₂ := ⟨G.n - 1, by omega⟩) hfin
          have hve := congrArg Fin.val hidx
          dsimp at hve; omega
        rw [Function.update_of_ne (by dsimp [ZB]; omega)]
        exact hlinks1 i (by omega) hi
      · intro hnil
        have h0 : G.n = 0 := by rw [← hLlen, hnil]; rfl
        wram_simp [Data.write_mem, Data.set_mem]
        have hp : prevAt G.n = G.n := by simp [prevAt, h0]
        rw [hp]; dsimp [ZB]; rw [Function.update_self]
      · intro hpos
        wram_simp [Data.write_mem, Data.set_mem]
        have hpos' : 0 < G.n := by omega
        have hp : prevAt G.n = (L[G.n - 1]'(by omega)).val := by simp [prevAt, hpos']
        rw [hp]; dsimp [ZB]; simp only [hLlen]; rw [Function.update_self]
    · intro a ha
      wram_simp [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne (by dsimp [ZB] at ha ⊢; omega)]
      exact hfr1 a ha
  obtain ⟨y, hy, hry, hrpt, hrcd, hzL, hfr⟩ := htail
  refine ⟨y, (hinit.seq (hy1.seq hy)).mono (by simp [x₀]; omega), hry, hrpt, hrcd, hzL,
    fun a ha => hfr a (by dsimp [ZB]; omega)⟩

/-- Phase 3b: copy `blueIn[0..n)` into `blueOut`, `availX`, and `availZ`. -/
def dDegCopyBlueCode : Code .standard 44 := ram[
  rU ← #0;
  while rU < rN do [
    rAddr ← rBlueInB + rU;
    rTmp ← *rAddr;
    rAddr ← rBlueOutB + rU;
    *rAddr ← rTmp;
    rAddr ← rAvailXB + rU;
    *rAddr ← rTmp;
    rAddr ← rAvailZB + rU;
    *rAddr ← rTmp;
    rU ← rU + rOne ] ]

theorem dDegCopyBlueCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) {x : Data 44}
    (hregs : DDegRegs G x) (hpt : x.regs rPoolTop = 0) (hcd : x.regs rCurDeg = G.n)
    (hblue : ∀ u : Fin G.n, x.mem (4 + G.n + G.twoM + u.val) = (G.blue u).toNat) :
    ∃ y, ExecWithin w dDegCopyBlueCode x y (11 * G.n + 3) ∧
      DDegRegs G y ∧ y.regs rPoolTop = 0 ∧ y.regs rCurDeg = G.n ∧
      (∀ u : Fin G.n, y.mem (5 + 2 * G.n + G.twoM + u.val) = (G.blue u).toNat) ∧
      (∀ u : Fin G.n, y.mem (5 + 5 * G.n + G.twoM + u.val) = (G.blue u).toNat) ∧
      (∀ u : Fin G.n, y.mem (5 + 6 * G.n + G.twoM + u.val) = (G.blue u).toNat) ∧
      (∀ a, ¬ (5 + 2 * G.n + G.twoM ≤ a ∧ a < 5 + 3 * G.n + G.twoM) →
            ¬ (5 + 5 * G.n + G.twoM ≤ a ∧ a < 5 + 7 * G.n + G.twoM) → y.mem a = x.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let P (k : ℕ) (y : Data 44) : Prop :=
    DDegRegs G y ∧ y.regs rPoolTop = 0 ∧ y.regs rCurDeg = G.n ∧
    (∀ u : Fin G.n, u.val < k → y.mem (5 + 2 * G.n + G.twoM + u.val) = (G.blue u).toNat) ∧
    (∀ u : Fin G.n, u.val < k → y.mem (5 + 5 * G.n + G.twoM + u.val) = (G.blue u).toNat) ∧
    (∀ u : Fin G.n, u.val < k → y.mem (5 + 6 * G.n + G.twoM + u.val) = (G.blue u).toNat) ∧
    (∀ a, ¬ (5 + 2 * G.n + G.twoM ≤ a ∧ a < 5 + 3 * G.n + G.twoM) →
          ¬ (5 + 5 * G.n + G.twoM ≤ a ∧ a < 5 + 7 * G.n + G.twoM) → y.mem a = x.mem a)
  have hbody (y : Data 44) (hy : P (y.regs rU) y) (hlt : y.regs rU < G.n) :
      ∃ z, ExecWithin w (ram[
          rAddr ← rBlueInB + rU; rTmp ← *rAddr;
          rAddr ← rBlueOutB + rU; *rAddr ← rTmp;
          rAddr ← rAvailXB + rU; *rAddr ← rTmp;
          rAddr ← rAvailZB + rU; *rAddr ← rTmp;
          rU ← rU + rOne ]) y z 9 ∧
        P (y.regs rU + 1) z ∧ z.regs rU = y.regs rU + 1 := by
    obtain ⟨hry, hrpt, hrcd, hb, hax, haz, hfr⟩ := hy
    have hread : y.mem (4 + G.n + G.twoM + y.regs rU) = (G.blue ⟨y.regs rU, hlt⟩).toNat := by
      rw [hfr _ (by omega) (by omega)]
      exact hblue ⟨y.regs rU, hlt⟩
    apply WP.exists_execWithin
    wram_exec [hry.hBlueInB, hry.hBlueOutB, hry.hAvailXB, hry.hAvailZB, hry.hOne, hread]
    refine ⟨⟨hry.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_write _ _ |>.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _
      |>.of_write _ _ |>.of_set (by decide) _,
      by wram_simp [hrpt], by wram_simp [hrcd], ?_, ?_, ?_, ?_⟩, by wram_simp⟩
    · intro u hu
      wram_simp [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hue : u.val = y.regs rU
      · have hfin : u = ⟨y.regs rU, hlt⟩ := Fin.ext hue
        subst hfin; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact hb u (by omega)
    · intro u hu
      wram_simp [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne (by omega)]
      by_cases hue : u.val = y.regs rU
      · have hfin : u = ⟨y.regs rU, hlt⟩ := Fin.ext hue
        subst hfin; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hax u (by omega)
    · intro u hu
      wram_simp [Data.write_mem, Data.set_mem]
      by_cases hue : u.val = y.regs rU
      · have hfin : u = ⟨y.regs rU, hlt⟩ := Fin.ext hue
        subst hfin; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact haz u (by omega)
    · intro a ha1 ha2
      wram_simp [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hfr a ha1 ha2
  let x₀ := x.set rU 0
  have hinit : ExecWithin (B := .standard) w (ram[ rU ← #0 ]) x x₀ 1 := by wram_exec
  have hx₀ : P (x₀.regs rU) x₀ :=
    ⟨hregs.of_set (by decide) _, by wram_simp [x₀, hpt], by wram_simp [x₀, hcd],
      fun _ h => by simp [x₀] at h, fun _ h => by simp [x₀] at h,
      fun _ h => by simp [x₀] at h, fun _ _ _ => rfl⟩
  obtain ⟨y, hy, ⟨hry, hrpt, hrcd, hb, hax, haz, hfr⟩, _⟩ :=
    ExecWithin.loop_count P (fun y hy => hy.1.hN) hbody (by simp [x₀]) hx₀
  refine ⟨y, (hinit.seq hy).mono (by simp [x₀]; omega), hry, hrpt, hrcd,
    fun u => hb u u.isLt, fun u => hax u u.isLt, fun u => haz u u.isLt, hfr⟩

/-- Phase 3c inner header: load `off[u]`, `off[u + 1]` and zero `rSum`. -/
def dDegInitBlueDegInit : Code .standard 44 := ram[
  rAddr ← rOffB + rU;
  rJ ← *rAddr;
  rAddr ← rAddr + rOne;
  rJEnd ← *rAddr;
  rSum ← #0 ]

/-- Phase 3c inner loop: count blue neighbors of `u` into `rSum`. -/
def dDegInitBlueDegLoop : Code .standard 44 := ram[
  while rJ < rJEnd do [
    rAddr ← rEdgeB + rJ;
    rW ← *rAddr;
    rAddr ← rBlueOutB + rW;
    rTmp ← *rAddr;
    rSum ← rSum + rTmp;
    rJ ← rJ + rOne ] ]

/-- Phase 3c vertex body: compute `blueDeg[u]` and, if `blue[u] = 1`, push `u` onto bucket
`blueDeg[u]`. -/
def dDegInitBucketsBody : Code .standard 44 :=
  (dDegInitBlueDegInit.seq dDegInitBlueDegLoop).seq (ram[
    rAddr ← rBlueDegB + rU;
    *rAddr ← rSum;
    rAddr ← rBlueOutB + rU;
    rTmp ← *rAddr;
    if rTmp = rOne then [
      rAddr ← rBHeadB + rSum;
      rNext ← *rAddr;
      rAddr ← rPoolVertB + rPoolTop;
      *rAddr ← rU;
      rAddr ← rPoolNextB + rPoolTop;
      *rAddr ← rNext;
      rPoolTop ← rPoolTop + rOne;
      rAddr ← rBHeadB + rSum;
      *rAddr ← rPoolTop ]
    else [ rTmp ← rTmp ];
    rU ← rU + rOne ])

/-- Phase 3c: compute initial `blueDeg` and populate the lazy bucket queue for `dDegInit G`. -/
def dDegInitBucketsCode : Code .standard 44 := ram[
  rU ← #0;
  while rU < rN do [ ⟪dDegInitBucketsBody⟫ ] ]

private theorem dDegInitBlueDeg_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) (u : Fin G.n) (pt : ℕ) {x : Data 44}
    (hregs : DDegRegs G x) (hU : x.regs rU = u.val) (hpt : x.regs rPoolTop = pt)
    (hcd : x.regs rCurDeg = G.n) (hcsr : CSRAt G.adj 3 (4 + G.n) x.mem)
    (hblue : ∀ v : Fin G.n, x.mem (5 + 2 * G.n + G.twoM + v.val) = (G.blue v).toNat) :
    ∃ y, ExecWithin w (dDegInitBlueDegInit.seq dDegInitBlueDegLoop) x y
        (8 * (G.adj u).length + 7) ∧
      DDegRegs G y ∧ y.regs rU = u.val ∧ y.regs rPoolTop = pt ∧ y.regs rCurDeg = G.n ∧
      y.regs rSum = blueDegOf G G.blue u ∧ y.mem = x.mem := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let off0 := csrOffset G.adj u.val
  let off1 := csrOffset G.adj (u.val + 1)
  have hsucc : off1 = off0 + (G.adj u).length := G.csrOffset_succ_eq u
  have hfitOff1 : Fits w off1 :=
    hfit.of_le (by have := G.csrOffset_succ_le_twoM u; dsimp [off1]; omega)
  have hpref : ExecWithin w dDegInitBlueDegInit x
      (((((x.set rAddr (3 + u.val)).set rJ off0).set rAddr (3 + u.val + 1)).set rJEnd off1).set
        rSum 0) 5 := by
    have hm0 : x.mem (3 + u.val) = off0 := hcsr.1 u.val (Nat.le_of_lt u.isLt)
    have hm1 : x.mem (3 + u.val + 1) = off1 := by
      rw [show 3 + u.val + 1 = 3 + (u.val + 1) by omega]
      exact hcsr.1 (u.val + 1) (show u.val + 1 ≤ G.n by omega)
    unfold dDegInitBlueDegInit
    wram_exec [hregs.hOffB, hU, hregs.hOne, hm0, hm1]
  let x₀ := ((((x.set rAddr (3 + u.val)).set rJ off0).set rAddr (3 + u.val + 1)).set
    rJEnd off1).set rSum 0
  let P (j : ℕ) (y : Data 44) : Prop :=
    DDegRegs G y ∧ y.regs rU = u.val ∧ y.regs rPoolTop = pt ∧ y.regs rCurDeg = G.n ∧
    y.regs rJEnd = off1 ∧ off0 ≤ j ∧ y.mem = x.mem ∧
    y.regs rSum = (((G.adj u).take (j - off0)).filter fun v => G.blue v).length
  have hbody (y : Data 44) (hy : P (y.regs rJ) y) (hlt : y.regs rJ < off1) :
      ∃ z, ExecWithin w (ram[
          rAddr ← rEdgeB + rJ; rW ← *rAddr; rAddr ← rBlueOutB + rW; rTmp ← *rAddr;
          rSum ← rSum + rTmp; rJ ← rJ + rOne ]) y z 6 ∧
        P (y.regs rJ + 1) z ∧ z.regs rJ = y.regs rJ + 1 := by
    obtain ⟨hry, hru, hrpt, hrcd, hjend, hge, hmem, hsum⟩ := hy
    let k := y.regs rJ - off0
    have hk : k < (G.adj u).length := by omega
    let wv : Fin G.n := (G.adj u)[k]
    have hlt2 : y.regs rJ < G.twoM := by
      have := G.csrOffset_succ_le_twoM u; dsimp [off1] at hlt; omega
    have hedge : y.mem (4 + G.n + y.regs rJ) = wv.val := by
      rw [hmem, show 4 + G.n + y.regs rJ = 4 + G.n + off0 + k by omega]
      exact hcsr.2 u k hk
    have hbw : y.mem (5 + 2 * G.n + G.twoM + wv.val) = (G.blue wv).toNat := by
      rw [hmem]; exact hblue wv
    have htake : (G.adj u).take (y.regs rJ + 1 - off0) = (G.adj u).take k ++ [wv] := by
      rw [show y.regs rJ + 1 - off0 = k + 1 by omega, List.take_succ_eq_append_getElem hk]
    have hsum_step : y.regs rSum + (G.blue wv).toNat =
        (((G.adj u).take (y.regs rJ + 1 - off0)).filter fun v => G.blue v).length := by
      rw [htake, List.filter_append, List.length_append, hsum]
      dsimp only [k]
      cases hb : G.blue wv <;> simp [hb]
    have hsum_le : y.regs rSum + (G.blue wv).toNat ≤ G.n := by
      rw [hsum_step]
      have h1 := List.length_filter_le (fun v => G.blue v) ((G.adj u).take (y.regs rJ + 1 - off0))
      have h2 := List.length_take_le (y.regs rJ + 1 - off0) (G.adj u)
      have h3 : (G.adj u).length ≤ G.n := by
        rw [← List.toFinset_card_of_nodup (G.nodup u)]
        exact (Finset.card_le_univ _).trans (by simp)
      omega
    apply WP.exists_execWithin
    wram_exec [hry.hEdgeB, hry.hBlueOutB, hry.hOne, hedge, hbw]
    refine ⟨⟨hry.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _,
      by wram_simp [hru], by wram_simp [hrpt], by wram_simp [hrcd], by wram_simp [hjend],
      by omega, by wram_simp [hmem], by wram_simp [hsum_step]⟩, by wram_simp⟩
  have hx₀ : P (x₀.regs rJ) x₀ :=
    ⟨hregs.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_set (by decide) _ |>.of_set (by decide) _,
      by wram_simp [x₀, hU], by wram_simp [x₀, hpt], by wram_simp [x₀, hcd],
      by wram_simp [x₀], by wram_simp [x₀]; exact le_rfl, rfl, by wram_simp [x₀]; simp⟩
  obtain ⟨y, hy, ⟨hry, hru, hrpt, hrcd, _, _, hmem, hsum⟩, _⟩ := ExecWithin.loop_count P
    (fun y hy => hy.2.2.2.2.1) hbody (by wram_simp [x₀]; omega) hx₀
  have hsub : off1 - x₀.regs rJ = (G.adj u).length := by wram_simp [x₀]; omega
  refine ⟨y, (hpref.seq hy).mono (by rw [hsub]; omega), hry, hru, hrpt, hrcd, ?_, hmem⟩
  rw [hsum, show off1 - off0 = (G.adj u).length by omega, List.take_length]; rfl

/-- Step-function matching `dDegInit G`'s bucket fold over the first `k` vertices. -/
private def initBucketPrefix (G : CSRBlueRedGraph) (k : ℕ) : Fin G.n → List (Fin G.n) :=
  ((List.finRange G.n).take k).foldl
    (fun b v =>
      if G.blue v = true then
        let d : Fin G.n := ⟨blueDegOf G G.blue v, blueDegOf_lt_n G G.blue v⟩
        Function.update b d (v :: b d)
      else b)
    (fun _ => [])

theorem dDegInitBucketsCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) {x : Data 44}
    (hregs : DDegRegs G x) (hpt : x.regs rPoolTop = 0) (hcd : x.regs rCurDeg = G.n)
    (hcsr : CSRAt G.adj 3 (4 + G.n) x.mem)
    (hblue : ∀ u : Fin G.n, x.mem (5 + 2 * G.n + G.twoM + u.val) = (G.blue u).toNat)
    (hbh0 : ∀ d : Fin G.n, x.mem (5 + 9 * G.n + G.twoM + d.val) = 0) :
    ∃ y, ExecWithin w dDegInitBucketsCode x y (27 * G.n + 8 * G.twoM + 3) ∧
      DDegRegs G y ∧ y.regs rPoolTop ≤ G.n ∧ y.regs rCurDeg = G.n ∧
      (∀ u : Fin G.n, y.mem (5 + 8 * G.n + G.twoM + u.val) = blueDegOf G G.blue u) ∧
      BucketsAt G.n (5 + 9 * G.n + G.twoM) (6 + 15 * G.n + G.twoM)
        (6 + 16 * G.n + 2 * G.twoM) (y.regs rPoolTop) y.mem (dDegInit G).buckets ∧
      (∀ a, ¬ (5 + 8 * G.n + G.twoM ≤ a ∧ a < 5 + 10 * G.n + G.twoM) →
            ¬ (6 + 15 * G.n + G.twoM ≤ a ∧ a < 6 + 17 * G.n + 3 * G.twoM) →
            y.mem a = x.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let Inv (y : Data 44) : Prop :=
    DDegRegs G y ∧ y.regs rU ≤ G.n ∧ y.regs rPoolTop ≤ y.regs rU ∧ y.regs rCurDeg = G.n ∧
    (∀ u : Fin G.n, u.val < y.regs rU →
      y.mem (5 + 8 * G.n + G.twoM + u.val) = blueDegOf G G.blue u) ∧
    BucketsAt G.n (5 + 9 * G.n + G.twoM) (6 + 15 * G.n + G.twoM)
      (6 + 16 * G.n + 2 * G.twoM) (y.regs rPoolTop) y.mem (initBucketPrefix G (y.regs rU)) ∧
    (∀ a, ¬ (5 + 8 * G.n + G.twoM ≤ a ∧ a < 5 + 10 * G.n + G.twoM) →
          ¬ (6 + 15 * G.n + G.twoM ≤ a ∧ a < 6 + 17 * G.n + 3 * G.twoM) →
          y.mem a = x.mem a)
  let Φ (y : Data 44) : ℕ :=
    27 * (G.n - y.regs rU) +
      8 * ∑ u : Fin G.n, if u.val < y.regs rU then 0 else (G.adj u).length
  have hstep : ∀ y, Inv y → (Cond.lt rU rN).Holds y →
      ∃ z t, ExecWithin w dDegInitBucketsBody y z t ∧ Inv z ∧ Φ z + (t + 2) ≤ Φ y := by
    intro y ⟨hry, hle, hpt_le, hrcd, hdeg_pre, hbuk, hfr⟩ hc
    have hlt : y.regs rU < G.n := by simpa only [Cond.holds_lt, hry.hN] using hc
    let u : Fin G.n := ⟨y.regs rU, hlt⟩
    have hcsr_y : CSRAt G.adj 3 (4 + G.n) y.mem :=
      ⟨fun a ha => by rw [hfr _ (by omega) (by omega)]; exact hcsr.1 a ha,
       fun a k hk => by
        have := G.csrOffset_add_lt_twoM a hk
        rw [hfr _ (by omega) (by omega)]; exact hcsr.2 a k hk⟩
    have hblue_y : ∀ v : Fin G.n, y.mem (5 + 2 * G.n + G.twoM + v.val) = (G.blue v).toNat :=
      fun v => by rw [hfr _ (by omega) (by omega)]; exact hblue v
    obtain ⟨y1, hy1, hry1, hru1, hrpt1, hrcd1, hsum1, hmem1⟩ :=
      dDegInitBlueDeg_spec G hfit u (y.regs rPoolTop) hry rfl rfl hrcd hcsr_y hblue_y
    have hdeg_lt : blueDegOf G G.blue u < G.n := blueDegOf_lt_n G G.blue u
    have htake : (List.finRange G.n).take (y.regs rU + 1) =
        (List.finRange G.n).take (y.regs rU) ++ [u] := by
      have hlen_fr : (List.finRange G.n).length = G.n := List.length_finRange
      rw [List.take_succ_eq_append_getElem (by omega)]
      simp [u]
    have htail : ∃ z, ExecWithin w (ram[
        rAddr ← rBlueDegB + rU; *rAddr ← rSum;
        rAddr ← rBlueOutB + rU; rTmp ← *rAddr;
        if rTmp = rOne then [
          rAddr ← rBHeadB + rSum; rNext ← *rAddr;
          rAddr ← rPoolVertB + rPoolTop; *rAddr ← rU;
          rAddr ← rPoolNextB + rPoolTop; *rAddr ← rNext;
          rPoolTop ← rPoolTop + rOne;
          rAddr ← rBHeadB + rSum; *rAddr ← rPoolTop ]
        else [ rTmp ← rTmp ];
        rU ← rU + rOne ]) y1 z 16 ∧ Inv z ∧ z.regs rU = y.regs rU + 1 := by
      apply WP.exists_execWithin
      have hbu : y1.mem (5 + 2 * G.n + G.twoM + u.val) = (G.blue u).toNat := by
        rw [hmem1]; exact hblue_y u
      cases hgb : G.blue u
      · rw [hgb] at hbu
        wram_exec [hry1.hBlueDegB, hry1.hBlueOutB, hry1.hOne, hru1, hsum1, hbu]
        refine ⟨⟨hry1.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _
          |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _,
          by wram_simp; dsimp only [u]; omega, by wram_simp [hrpt1]; dsimp only [u]; omega,
          by wram_simp [hrcd1], ?_, ?_, ?_⟩,
          by wram_simp; rfl⟩
        · intro v hv
          wram_simp [Data.write_mem, Data.set_mem] at hv ⊢
          rw [hmem1]
          by_cases hvu : v.val = u.val
          · have hveq : v = u := Fin.ext hvu; subst hveq; rw [Function.update_self]
          · rw [Function.update_of_ne (by dsimp [u] at hvu ⊢; omega)]
            exact hdeg_pre v (by dsimp [u] at hv hvu; omega)
        · wram_simp [Data.write_mem, Data.set_mem, hrpt1]
          have hpref_eq : initBucketPrefix G (y.regs rU + 1) = initBucketPrefix G (y.regs rU) := by
            simp [initBucketPrefix, htake, List.foldl_append, hgb]
          rw [show u.val + 1 = y.regs rU + 1 from rfl, hpref_eq]
          exact hbuk.frame le_rfl
            (fun d => by rw [Function.update_of_ne (by omega), hmem1])
            (fun p _ => by rw [Function.update_of_ne (by omega), hmem1])
            (fun p _ => by rw [Function.update_of_ne (by omega), hmem1])
        · intro a ha1 ha2
          wram_simp [Data.write_mem, Data.set_mem]
          rw [Function.update_of_ne (by omega), hmem1]; exact hfr a ha1 ha2
      · rw [hgb] at hbu
        let d0 : Fin G.n := ⟨blueDegOf G G.blue u, hdeg_lt⟩
        have hhd_le : y.mem (5 + 9 * G.n + G.twoM + d0.val) ≤ y.regs rPoolTop :=
          (hbuk d0).ptr_le
        have hhd_rd : y1.mem (5 + 9 * G.n + G.twoM + blueDegOf G G.blue u) =
            y.mem (5 + 9 * G.n + G.twoM + d0.val) := by
          rw [hmem1]
        wram_exec [hry1.hBlueDegB, hry1.hBlueOutB, hry1.hBHeadB, hry1.hPoolVertB, hry1.hPoolNextB,
          hry1.hOne, hru1, hrpt1, hsum1, hbu, hhd_rd]
        refine ⟨⟨hry1.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _
          |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
          |>.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _ |>.of_write _ _
          |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _,
          by wram_simp; omega, by wram_simp; omega, by wram_simp [hrcd1], ?_, ?_, ?_⟩,
          by wram_simp; rfl⟩
        · intro v hv
          wram_simp [Data.write_mem, Data.set_mem] at hv ⊢
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), hmem1]
          by_cases hvu : v.val = u.val
          · have hveq : v = u := Fin.ext hvu; subst hveq; rw [Function.update_self]
          · rw [Function.update_of_ne (by dsimp [u] at hvu ⊢; omega)]
            exact hdeg_pre v (by dsimp [u] at hv hvu; omega)
        · wram_simp [Data.write_mem, Data.set_mem]
          have hpref_eq : initBucketPrefix G (y.regs rU + 1) =
              Function.update (initBucketPrefix G (y.regs rU)) d0
                (u :: initBucketPrefix G (y.regs rU) d0) := by
            simp [initBucketPrefix, htake, List.foldl_append, hgb, d0]
          rw [show u.val + 1 = y.regs rU + 1 from rfl, hpref_eq]
          refine hbuk.push d0 u ?_ ?_ ?_ ?_ ?_ ?_
          · exact Function.update_self _ _ _
          · intro d' hd'
            have hne : d'.val ≠ d0.val := fun h => hd' (Fin.ext h)
            dsimp only [d0] at hne
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem1]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_self]
          · intro p hp
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem1]
          · intro p hp
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem1]
        · intro a ha1 ha2
          wram_simp [Data.write_mem, Data.set_mem]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmem1]
          exact hfr a ha1 ha2
    obtain ⟨z, hz, hIz, hzu⟩ := htail
    refine ⟨z, 8 * (G.adj u).length + 23, (hy1.seq hz).mono (by omega), hIz, ?_⟩
    dsimp only [Φ]
    rw [hzu]
    have hdrop :
        (∑ v : Fin G.n, if v.val < y.regs rU + 1 then 0 else (G.adj v).length) +
          (G.adj u).length =
        ∑ v : Fin G.n, if v.val < y.regs rU then 0 else (G.adj v).length := by
      have hpt' : ∀ v : Fin G.n,
          (if v.val < y.regs rU + 1 then 0 else (G.adj v).length) +
            (if v = u then (G.adj u).length else 0) =
          if v.val < y.regs rU then 0 else (G.adj v).length := fun v => by
        by_cases hvu : v = u
        · subst hvu; simp [u]
        · have hne : v.val ≠ y.regs rU := fun h => hvu (Fin.ext h)
          have : (v.val < y.regs rU + 1) ↔ (v.val < y.regs rU) := by omega
          simp [hvu, this]
      calc (∑ v : Fin G.n, if v.val < y.regs rU + 1 then 0 else (G.adj v).length) +
            (G.adj u).length
          = ∑ v : Fin G.n,
              ((if v.val < y.regs rU + 1 then 0 else (G.adj v).length) +
                if v = u then (G.adj u).length else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u]; simp
        _ = ∑ v : Fin G.n, if v.val < y.regs rU then 0 else (G.adj v).length :=
            Finset.sum_congr rfl fun v _ => hpt' v
    omega
  let x₀ := x.set rU 0
  have hinit : ExecWithin (B := .standard) w (ram[ rU ← #0 ]) x x₀ 1 := by wram_exec
  have hx₀ : Inv x₀ :=
    ⟨hregs.of_set (by decide) _, by simp [x₀], by wram_simp [x₀, hpt], by wram_simp [x₀, hcd],
      fun _ h => by simp [x₀] at h,
      by
        have hpt0 : x₀.regs rPoolTop = 0 := by wram_simp [x₀, hpt]
        have hu0 : x₀.regs rU = 0 := by wram_simp [x₀]
        rw [hpt0, hu0]
        simpa [x₀, initBucketPrefix] using
          BucketsAt.empty (pvB := 6 + 15 * G.n + G.twoM) (pnB := 6 + 16 * G.n + 2 * G.twoM) hbh0,
      fun _ _ _ => rfl⟩
  obtain ⟨y, hloop, ⟨hry, _, hpt_le, hrcd, hdeg_pre, hbuk, hfr⟩, hstop⟩ :=
    execWithin_loop_potential Inv Φ hstep x₀ hx₀
  have hueq : y.regs rU = G.n := by
    simp only [Cond.holds_lt, hry.hN, not_lt] at hstop; omega
  have hΦ0 : Φ x₀ = 27 * G.n + 8 * G.twoM := by
    simp only [Φ, x₀, Data.set_regs, Function.update_self, Nat.sub_zero, Nat.not_lt_zero,
      ↓reduceIte, G.twoM_eq_sum_lengths]
  have hbuk_eq : initBucketPrefix G (y.regs rU) = (dDegInit G).buckets := by
    rw [hueq, dDegInit_buckets]; simp only [initBucketPrefix]; rw [List.take_of_length_le (by simp)]
  refine ⟨y, (hinit.seq hloop).mono (by rw [hΦ0]; omega), hry, by omega, hrcd,
    fun u => hdeg_pre u (by omega), hbuk_eq ▸ hbuk, hfr⟩

/-- Combined preprocessing code (Phases 0–3) producing `dDegInit G` in memory. -/
def dDegPreprocessCode : Code .standard 44 :=
  dDegSetupCode.seq (dDegScdCode.seq (dDegSortCode.seq
    (dDegBuildZNextCode.seq (dDegCopyBlueCode.seq dDegInitBucketsCode))))

/-- Complete specification of Phases 0–3: from `Data.init G.encodeCSR`, runs in
`52 * n * Nat.clog 2 n + 71 * n + 19 * twoM + 59` instructions and establishes
`DDegMemAt G (dDegInit G) (y.regs rPoolTop) y.mem`. -/
theorem dDegPreprocessCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) :
    ∃ y, ExecWithin w dDegPreprocessCode (Data.init G.encodeCSR) y
        (52 * G.n * Nat.clog 2 G.n + 71 * G.n + 19 * G.twoM + 59) ∧
      DDegRegs G y ∧ y.regs rCurDeg = G.n ∧
      DDegMemAt G (dDegInit G) (y.regs rPoolTop) y.mem := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  obtain ⟨s0, hs0_ex, hs0_r, hs0_pt, hs0_cd, hs0_len, hs0_fr⟩ := dDegSetupCode_spec G hfit
  have hs0_csr : CSRAt G.adj 3 (4 + G.n) s0.mem :=
    ⟨fun a ha => by rw [hs0_fr _ (by omega)]; exact (G.csrAt_init (r := 44)).1 a ha,
     fun a k hk => by
      have := G.csrOffset_add_lt_twoM a hk
      rw [hs0_fr _ (by omega)]; exact (G.csrAt_init (r := 44)).2 a k hk⟩
  obtain ⟨s1, hs1_ex, hs1_r, hs1_pt, hs1_cd, hs1_keys, hs1_fr⟩ :=
    dDegScdCode_spec G hfit hs0_r hs0_pt hs0_cd hs0_csr
  obtain ⟨s2, hs2_ex, hs2_r, hs2_pt, hs2_cd, hs2_perm, hs2_fr⟩ :=
    dDegSortCode_spec G hfit hs1_r hs1_pt hs1_cd hs1_keys
  obtain ⟨s3, hs3_ex, hs3_r, hs3_pt, hs3_cd, hs3_zL, hs3_fr⟩ :=
    dDegBuildZNextCode_spec G hfit hs2_r hs2_pt hs2_cd hs2_perm
  have hs3_blue : ∀ u : Fin G.n, s3.mem (4 + G.n + G.twoM + u.val) = (G.blue u).toNat := fun u => by
    rw [hs3_fr _ (by omega), hs2_fr _ (by omega), hs1_fr _ (by omega), hs0_fr _ (by omega)]
    exact G.init_blue u
  obtain ⟨s4, hs4_ex, hs4_r, hs4_pt, hs4_cd, hs4_b, hs4_ax, hs4_az, hs4_fr⟩ :=
    dDegCopyBlueCode_spec G hfit hs3_r hs3_pt hs3_cd hs3_blue
  have hs4_csr : CSRAt G.adj 3 (4 + G.n) s4.mem :=
    ⟨fun a ha => by
      rw [hs4_fr _ (by omega) (by omega), hs3_fr _ (by omega), hs2_fr _ (by omega),
        hs1_fr _ (by omega)]
      exact hs0_csr.1 a ha,
     fun a k hk => by
      have := G.csrOffset_add_lt_twoM a hk
      rw [hs4_fr _ (by omega) (by omega), hs3_fr _ (by omega), hs2_fr _ (by omega),
        hs1_fr _ (by omega)]
      exact hs0_csr.2 a k hk⟩
  have hs4_bh0 : ∀ d : Fin G.n, s4.mem (5 + 9 * G.n + G.twoM + d.val) = 0 := fun d => by
    rw [hs4_fr _ (by omega) (by omega), hs3_fr _ (by omega), hs2_fr _ (by omega),
      hs1_fr _ (by omega), hs0_fr _ (by omega)]
    exact G.init_zero_past (by rw [CSRBlueRedGraph.workBase_eq]; omega)
  obtain ⟨s5, hs5_ex, hs5_r, hs5_pt_le, hs5_cd, hs5_deg, hs5_buk, hs5_fr⟩ :=
    dDegInitBucketsCode_spec G hfit hs4_r hs4_pt hs4_cd hs4_csr hs4_b hs4_bh0
  refine ⟨s5,
    (hs0_ex.seq (hs1_ex.seq (hs2_ex.seq (hs3_ex.seq (hs4_ex.seq hs5_ex))))).mono (by omega),
    hs5_r, hs5_cd, ?_⟩
  have hsum_le : (∑ w : Fin G.n, if G.blue w then (G.adj w).length else 0) ≤ G.twoM := by
    rw [G.twoM_eq_sum_lengths]
    exact Finset.sum_le_sum fun w _ => by split_ifs <;> omega
  have hzero_init : ∀ a, 5 + 2 * G.n + G.twoM ≤ a →
      (Data.init G.encodeCSR : Data 44).mem a = 0 := fun a ha =>
    G.init_zero_past (by rw [CSRBlueRedGraph.workBase_eq]; omega)
  have hmem_s5_eq : ∀ a,
      (5 + 3 * G.n + G.twoM ≤ a ∧ a < 5 + 5 * G.n + G.twoM) ∨
      (5 + 7 * G.n + G.twoM ≤ a ∧ a < 5 + 8 * G.n + G.twoM) ∨
      (5 + 10 * G.n + G.twoM ≤ a ∧ a < 5 + 11 * G.n + G.twoM) →
      s5.mem a = 0 := fun a ha => by
    rw [hs5_fr _ (by omega) (by omega), hs4_fr _ (by omega) (by omega),
      hs3_fr _ (by omega), hs2_fr _ (by omega), hs1_fr _ (by omega), hs0_fr _ (by omega)]
    exact hzero_init a (by omega)
  refine
    { hcsr := ⟨fun a ha => by rw [hs5_fr _ (by omega) (by omega)]; exact hs4_csr.1 a ha,
        fun a k hk => by
          have := G.csrOffset_add_lt_twoM a hk
          rw [hs5_fr _ (by omega) (by omega)]; exact hs4_csr.2 a k hk⟩
      houtLen := by
        rw [hs5_fr _ (by omega) (by omega), hs4_fr _ (by omega) (by omega),
          hs3_fr _ (by omega), hs2_fr _ (by omega), hs1_fr _ (by omega), hs0_len]
      hblue := fun u => by rw [hs5_fr _ (by omega) (by omega)]; exact hs4_b u
      hinX := fun u => hmem_s5_eq _ (Or.inl ⟨by omega, by omega⟩)
      hpsi := fun u => hmem_s5_eq _ (Or.inl ⟨by omega, by omega⟩)
      havailX := fun u => by rw [hs5_fr _ (by omega) (by omega)]; exact hs4_ax u
      havailZ := fun u => by rw [hs5_fr _ (by omega) (by omega)]; exact hs4_az u
      hinNz := fun u => hmem_s5_eq _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
      hblueDeg := hs5_deg
      hbuckets := hs5_buk
      hzList := hs3_zL.frame fun i hi => by
        rw [hs5_fr _ (by omega) (by omega), hs4_fr _ (by omega) (by omega)]
      hmarkNx := fun v w _ => by
        rw [hmem_s5_eq _ (Or.inr (Or.inr ⟨by omega, by omega⟩))]; omega
      hpool_bound := by
        change s5.regs rPoolTop + (∑ w : Fin G.n, if G.blue w then (G.adj w).length else 0) ≤
          G.n + G.twoM
        omega }

end Phase3

end Papers.arxiv_2106_14169

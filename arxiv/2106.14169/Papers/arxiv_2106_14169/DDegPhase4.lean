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

public import Papers.arxiv_2106_14169.DDegSubroutines
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Phase 4 Word-RAM Subroutines for Reduction Rule 3.3 (Lemma 3.5)

This module implements and verifies the four inner Word-RAM subroutines executed inside the main
bucket-queue loop of **Lemma 3.5** (`lemma:rr-time`, `main.tex:823-851`):

1. `dDegMarkNxCode`: stamps `markNx[w] := x + 1` for every `w ∈ N[x]` in `7 * deg(x) + 9`
   instructions, giving `O(1)` membership tests for `N[x]` without ever clearing `markNx`.
2. `dDegFindZCode`: scans and lazily prunes the singly-linked `zNext` chain to find the first
   vertex `z ∉ N[x]` with `availZ[z] = 1` (matching `findAndPruneZ` 1-to-1) in
   `≤ 16 * (L.length - res.2.length) + 16 * deg(x) + 36` instructions.
3. `dDegCommitXCode`: turns every `u ∈ N[x]` from blue to red (`dDegTurnRedOneCode`), updating
   `blueDeg` and pushing updated neighbors onto the lazy degree buckets (matching `commitX` 1-to-1)
   in `≤ 10 * deg(x) + 18 * ΔblueWeight + 12` instructions.
4. `dDegCommitZCode`: marks `N[z]` in `inNz` and clears `availX`/`availZ` across `N[z]` and
   `N²[z]` (`dDegMarkNzOneCode`, matching `commitZ` 1-to-1) in `≤ 20 * ΔnzWeight + 10`
   instructions.

## Main definitions

* `Papers.arxiv_2106_14169.blueWeight`, `Papers.arxiv_2106_14169.nzWeight`,
  `Papers.arxiv_2106_14169.bucketLen`, `Papers.arxiv_2106_14169.availXWeight`:
  amortized potential components.
* `Papers.arxiv_2106_14169.dDegMarkNxCode`, `Papers.arxiv_2106_14169.dDegFindZCode`,
  `Papers.arxiv_2106_14169.dDegTurnRedOneCode`, `Papers.arxiv_2106_14169.dDegCommitXCode`,
  `Papers.arxiv_2106_14169.dDegMarkNzOneCode`, `Papers.arxiv_2106_14169.dDegCommitZCode`:
  verified Phase 4 Word-RAM subroutines.

## Main results

* `Papers.arxiv_2106_14169.dDegMarkNxCode_spec`
* `Papers.arxiv_2106_14169.dDegFindZCode_spec`
* `Papers.arxiv_2106_14169.dDegCommitXCode_spec`
* `Papers.arxiv_2106_14169.dDegCommitZCode_spec`
-/

public section

namespace Papers.arxiv_2106_14169

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.DFS
open DDegReg

/-! ### Amortized Potential Components & Memory Frame Helpers -/

section Potentials

/-- Sum of `deg(u) + 1` over currently blue vertices. -/
@[expose] def blueWeight (G : CSRBlueRedGraph) (st : DDegState G.n) : ℕ :=
  ∑ u : Fin G.n, if st.blue u then (G.adj u).length + 1 else 0

/-- Sum of `deg(u) + 1` over vertices not yet in `inNz`. -/
@[expose] def nzWeight (G : CSRBlueRedGraph) (st : DDegState G.n) : ℕ :=
  ∑ u : Fin G.n, if st.inNz u then 0 else (G.adj u).length + 1

/-- Sum of `deg(u) + 1` over vertices still available for `X`. -/
@[expose] def availXWeight (G : CSRBlueRedGraph) (st : DDegState G.n) : ℕ :=
  ∑ u : Fin G.n, if st.availX u then (G.adj u).length + 1 else 0

/-- Total number of entries across all `n` lazy degree buckets. -/
@[expose] def bucketLen (n : ℕ) (st : DDegState n) : ℕ :=
  ∑ d : Fin n, (st.buckets d).length

theorem blueWeight_eq_of_blue_eq {G : CSRBlueRedGraph} {s1 s2 : DDegState G.n}
    (h : s1.blue = s2.blue) : blueWeight G s1 = blueWeight G s2 := by simp [blueWeight, h]

theorem nzWeight_eq_of_inNz_eq {G : CSRBlueRedGraph} {s1 s2 : DDegState G.n}
    (h : s1.inNz = s2.inNz) : nzWeight G s1 = nzWeight G s2 := by simp [nzWeight, h]

theorem availXWeight_eq_of_availX_eq {G : CSRBlueRedGraph} {s1 s2 : DDegState G.n}
    (h : s1.availX = s2.availX) : availXWeight G s1 = availXWeight G s2 := by
  simp [availXWeight, h]

theorem bucketLen_eq_of_buckets_eq {n : ℕ} {s1 s2 : DDegState n} (h : s1.buckets = s2.buckets) :
    bucketLen n s1 = bucketLen n s2 := by simp [bucketLen, h]

theorem bucketLen_eq_sum {n : ℕ} (st : DDegState n) :
    bucketLen n st = ∑ d : Fin n, (st.buckets d).length := rfl

theorem nzWeight_dDegInit (G : CSRBlueRedGraph) : nzWeight G (dDegInit G) = G.twoM + G.n := by
  rw [nzWeight]
  simp only [dDegInit_inNz, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib,
    ← G.twoM_eq_sum_lengths]
  simp

private theorem sum_update_point {n : ℕ} {α : Type*} (f : Fin n → α) (g : α → Fin n → ℕ)
    (u : Fin n) (a : α) :
    (∑ v : Fin n, g (Function.update f u a v) v) + g (f u) u =
      (∑ v : Fin n, g (f v) v) + g a u := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hrest : ∑ v ∈ Finset.univ.erase u, g (Function.update f u a v) v =
      ∑ v ∈ Finset.univ.erase u, g (f v) v :=
    Finset.sum_congr rfl fun v hv => by simp [Finset.ne_of_mem_erase hv]
  simp only [Function.update_self, hrest]; omega

theorem sum_update_false_drop {n : ℕ} (f : Fin n → Bool) (w : Fin n → ℕ) (u : Fin n)
    (hfu : f u = true) :
    (∑ v : Fin n, if Function.update f u false v then w v else 0) + w u =
      ∑ v : Fin n, if f v then w v else 0 := by
  have := sum_update_point f (fun b v => if b then w v else 0) u false
  simp only [hfu, ↓reduceIte, Bool.false_eq_true, add_zero] at this; exact this

private theorem sum_update_true_drop {n : ℕ} (f : Fin n → Bool) (w : Fin n → ℕ) (u : Fin n)
    (hfu : f u = false) :
    (∑ v : Fin n, if Function.update f u true v then 0 else w v) + w u =
      ∑ v : Fin n, if f v then 0 else w v := by
  have := sum_update_point f (fun b v => if b then 0 else w v) u true
  simp only [hfu, Bool.false_eq_true, ↓reduceIte, add_zero] at this; exact this

private theorem sum_blue_le_of_imp {n : ℕ} {f g : Fin n → Bool} {w : Fin n → ℕ}
    (h : ∀ v, g v = true → f v = true) :
    (∑ v : Fin n, if g v then w v else 0) ≤ ∑ v : Fin n, if f v then w v else 0 :=
  Finset.sum_le_sum fun v _ => by cases hgv : g v <;> simp [h v, hgv]

theorem bucketLen_push {n : ℕ} (b : Fin n → List (Fin n)) (d v : Fin n) :
    (∑ d' : Fin n, (Function.update b d (v :: b d) d').length) =
      (∑ d' : Fin n, (b d').length) + 1 := by
  have := sum_update_point b (fun L _ => L.length) d (v :: b d)
  simp only [List.length_cons] at this; omega

theorem bucketLen_pop {n : ℕ} (b : Fin n → List (Fin n)) (d x : Fin n) (rest : List (Fin n))
    (hbd : b d = x :: rest) :
    (∑ d' : Fin n, (Function.update b d rest d').length) + 1 = ∑ d' : Fin n, (b d').length := by
  have := sum_update_point b (fun L _ => L.length) d rest
  rw [hbd, List.length_cons] at this; omega

private theorem csrAt_update_ge {G : CSRBlueRedGraph} {mem : ℕ → ℕ}
    (h : CSRAt G.adj 3 (4 + G.n) mem) {a v : ℕ} (ha : 4 + G.n + G.twoM ≤ a) :
    CSRAt G.adj 3 (4 + G.n) (Function.update mem a v) :=
  ⟨fun i hi => by rw [Function.update_of_ne (by omega)]; exact h.1 i hi,
   fun u k hk => by
    have := G.csrOffset_add_lt_twoM u hk
    rw [Function.update_of_ne (by omega)]; exact h.2 u k hk⟩

/-- Shared frame lemma for single-cell updates inside `blue`/`availX`/`availZ`/`inNz`
(disjoint from CSR, `outLen`, `inX`, `psi`, `blueDeg`, buckets, `zNext`, and `markNx`). -/
private theorem dDegMemAt_single_array {G : CSRBlueRedGraph} {st st' : DDegState G.n} {pt a val : ℕ}
    {mem : ℕ → ℕ} (h : DDegMemAt G st pt mem)
    (ha_lo : 5 + 2 * G.n + G.twoM ≤ a) (ha_hi : a < 5 + 8 * G.n + G.twoM)
    (ha_not_xp : a < 5 + 3 * G.n + G.twoM ∨ 5 + 5 * G.n + G.twoM ≤ a)
    (hblue : ∀ v : Fin G.n, Function.update mem a val (5 + 2 * G.n + G.twoM + v.val) =
      (st'.blue v).toNat)
    (havX : ∀ v : Fin G.n, Function.update mem a val (5 + 5 * G.n + G.twoM + v.val) =
      (st'.availX v).toNat)
    (havZ : ∀ v : Fin G.n, Function.update mem a val (5 + 6 * G.n + G.twoM + v.val) =
      (st'.availZ v).toNat)
    (hinNz : ∀ v : Fin G.n, Function.update mem a val (5 + 7 * G.n + G.twoM + v.val) =
      (st'.inNz v).toNat)
    (hfix : st'.inX = st.inX ∧ st'.psi = st.psi ∧ st'.blueDeg = st.blueDeg ∧
      st'.buckets = st.buckets ∧ st'.zList = st.zList)
    (hax_imp : ∀ v, st'.availX v = true → st.availX v = true)
    (hpool : pt + (∑ v : Fin G.n, if st'.blue v then (G.adj v).length else 0) ≤ G.n + G.twoM) :
    DDegMemAt G st' pt (Function.update mem a val) :=
  { hcsr := csrAt_update_ge h.hcsr (by omega)
    houtLen := by rw [Function.update_of_ne (by omega)]; exact h.houtLen
    hblue := hblue
    hinX := fun v => by rw [hfix.1, Function.update_of_ne (by omega)]; exact h.hinX v
    hpsi := fun v => by rw [hfix.2.1, Function.update_of_ne (by omega)]; exact h.hpsi v
    havailX := havX
    havailZ := havZ
    hinNz := hinNz
    hblueDeg := fun v => by rw [hfix.2.2.1, Function.update_of_ne (by omega)]; exact h.hblueDeg v
    hbuckets := hfix.2.2.2.1 ▸ h.hbuckets.frame le_rfl
      (fun _ => Function.update_of_ne (by omega) _ _)
      (fun _ _ => Function.update_of_ne (by omega) _ _)
      (fun _ _ => Function.update_of_ne (by omega) _ _)
    hzList := hfix.2.2.2.2 ▸ h.hzList.frame fun _ _ => Function.update_of_ne (by omega) _ _
    hmarkNx := fun v z hv => by
      rw [Function.update_of_ne (by omega)]; exact h.hmarkNx v z (hax_imp v hv)
    hpool_bound := hpool }

private theorem update_bool_cell {n : ℕ} {f : Fin n → Bool} {base : ℕ} {mem : ℕ → ℕ}
    (hf : ∀ v : Fin n, mem (base + v.val) = (f v).toNat) (u : Fin n) (b : Bool) (v : Fin n) :
    Function.update mem (base + u.val) b.toNat (base + v.val) =
      (Function.update f u b v).toNat := by
  by_cases hvu : v = u
  · subst hvu; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne (by intro e; exact hvu (Fin.ext (by omega))),
      Function.update_of_ne hvu]; exact hf v

private theorem dDegMemAt_clearAvailZ {G : CSRBlueRedGraph} {st : DDegState G.n} {pt : ℕ}
    {mem : ℕ → ℕ} (h : DDegMemAt G st pt mem) (wv : Fin G.n) :
    DDegMemAt G { st with availZ := Function.update st.availZ wv false } pt
      (Function.update mem (5 + 6 * G.n + G.twoM + wv.val) 0) :=
  dDegMemAt_single_array h (by omega) (by omega) (Or.inr (by omega))
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.hblue v)
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.havailX v)
    (update_bool_cell h.havailZ wv false)
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.hinNz v)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ hv => hv) h.hpool_bound

theorem dDegMemAt_clearAvailX {G : CSRBlueRedGraph} {st : DDegState G.n} {pt : ℕ}
    {mem : ℕ → ℕ} (h : DDegMemAt G st pt mem) (u : Fin G.n) :
    DDegMemAt G { st with availX := Function.update st.availX u false } pt
      (Function.update mem (5 + 5 * G.n + G.twoM + u.val) 0) :=
  dDegMemAt_single_array h (by omega) (by omega) (Or.inr (by omega))
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.hblue v)
    (update_bool_cell h.havailX u false)
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.havailZ v)
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.hinNz v)
    ⟨rfl, rfl, rfl, rfl, rfl⟩
    (fun v hv => by
      dsimp only at hv; by_cases hvu : v = u
      · subst hvu; simp at hv
      · simpa [hvu] using hv)
    h.hpool_bound

private theorem dDegMemAt_clearBlue {G : CSRBlueRedGraph} {st : DDegState G.n} {pt : ℕ}
    {mem : ℕ → ℕ} (h : DDegMemAt G st pt mem) (u : Fin G.n) (hbu : st.blue u = true) :
    DDegMemAt G { st with blue := Function.update st.blue u false } pt
      (Function.update mem (5 + 2 * G.n + G.twoM + u.val) 0) :=
  dDegMemAt_single_array h (by omega) (by omega) (Or.inl (by omega))
    (update_bool_cell h.hblue u false)
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.havailX v)
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.havailZ v)
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.hinNz v)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ hv => hv)
    (by dsimp only; have := sum_update_false_drop st.blue (fun v => (G.adj v).length) u hbu
        have := h.hpool_bound; omega)

private theorem dDegMemAt_setInNz {G : CSRBlueRedGraph} {st : DDegState G.n} {pt : ℕ}
    {mem : ℕ → ℕ} (h : DDegMemAt G st pt mem) (u : Fin G.n) :
    DDegMemAt G { st with inNz := Function.update st.inNz u true } pt
      (Function.update mem (5 + 7 * G.n + G.twoM + u.val) 1) :=
  dDegMemAt_single_array h (by omega) (by omega) (Or.inr (by omega))
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.hblue v)
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.havailX v)
    (fun v => by rw [Function.update_of_ne (by omega)]; exact h.havailZ v)
    (update_bool_cell h.hinNz u true)
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ hv => hv) h.hpool_bound

/-- Tight potential-difference loop rule charging `Φ x - Φ y + 2` instructions. -/
private theorem execWithin_loop_potential_diff {B : Basis} {r w : ℕ} {cond : Cond r}
    {body : Code B r} (Inv : Data r → Prop) (Φ : Data r → ℕ)
    (hstep : ∀ x, Inv x → cond.Holds x →
      ∃ z t, ExecWithin w body x z t ∧ Inv z ∧ Φ z + (t + 2) ≤ Φ x) :
    ∀ x, Inv x →
      ∃ y, ExecWithin w (.loop cond body) x y (Φ x - Φ y + 2) ∧
        Inv y ∧ ¬ cond.Holds y ∧ Φ y ≤ Φ x := by
  intro x hx
  suffices h : ∀ n x, Φ x ≤ n → Inv x →
      ∃ y, ExecWithin w (.loop cond body) x y (Φ x - Φ y + 2) ∧ Inv y ∧ ¬ cond.Holds y ∧ Φ y ≤ Φ x
    from h (Φ x) x le_rfl hx
  intro n; induction n with
  | zero =>
    intro x hΦ hx; by_cases hc : cond.Holds x
    · obtain ⟨_, _, _, _, hdec⟩ := hstep x hx hc; omega
    · exact ⟨x, (ExecWithin.loop_exit hc).mono (by omega), hx, hc, le_rfl⟩
  | succ n ih =>
    intro x hΦ hx; by_cases hc : cond.Holds x
    · obtain ⟨z, t, htz, hz, hdec⟩ := hstep x hx hc
      obtain ⟨y, hy, hIy, hstop, hΦy⟩ := ih z (by omega) hz
      exact ⟨y, (ExecWithin.loop_iter hc htz hy).mono (by omega), hIy, hstop, by omega⟩
    · exact ⟨x, (ExecWithin.loop_exit hc).mono (by omega), hx, hc, le_rfl⟩

end Potentials

/-! ### Subroutine 1: Stamp `N[x]` (`dDegMarkNxCode`) -/

section MarkNx

/-- Stamp `x` with `x + 1` in `markNx` and load `off[x]`, `off[x + 1]`. -/
def dDegMarkNxInit : Code .standard 44 := ram[
  rStamp ← rX + rOne;
  rAddr ← rMarkNxB + rX;
  *rAddr ← rStamp;
  rAddr ← rOffB + rX;
  rJ ← *rAddr;
  rAddr ← rAddr + rOne;
  rJEnd ← *rAddr ]

/-- Stamp every neighbor `w ∈ adj x` with `rStamp = x + 1` in `markNx`. -/
def dDegMarkNxLoop : Code .standard 44 := ram[
  while rJ < rJEnd do [
    rAddr ← rEdgeB + rJ;
    rW ← *rAddr;
    rAddr ← rMarkNxB + rW;
    *rAddr ← rStamp;
    rJ ← rJ + rOne ] ]

/-- Stamp `markNx[w] := x + 1` for all `w ∈ N[x]` in `7 * deg(x) + 9` instructions. -/
def dDegMarkNxCode : Code .standard 44 :=
  dDegMarkNxInit.seq dDegMarkNxLoop

theorem dDegMarkNxCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2))) (x : Fin G.n) (pt cd : ℕ) {s : Data 44}
    (hregs : DDegRegs G s) (hX : s.regs rX = x.val) (hpt : s.regs rPoolTop = pt)
    (hcd : s.regs rCurDeg = cd) (hcsr : CSRAt G.adj 3 (4 + G.n) s.mem)
    (hfresh : ∀ u : Fin G.n, s.mem (5 + 10 * G.n + G.twoM + u.val) ≠ x.val + 1) :
    ∃ y, ExecWithin w dDegMarkNxCode s y (7 * (G.adj x).length + 9) ∧
      DDegRegs G y ∧ y.regs rX = x.val ∧ y.regs rStamp = x.val + 1 ∧
      y.regs rPoolTop = pt ∧ y.regs rCurDeg = cd ∧
      (∀ u : Fin G.n,
        y.mem (5 + 10 * G.n + G.twoM + u.val) = x.val + 1 ↔ (u = x ∨ u ∈ G.adj x)) ∧
      (∀ v u : Fin G.n, v ≠ x →
        s.mem (5 + 10 * G.n + G.twoM + u.val) ≠ v.val + 1 →
        y.mem (5 + 10 * G.n + G.twoM + u.val) ≠ v.val + 1) ∧
      (∀ a, ¬ (5 + 10 * G.n + G.twoM ≤ a ∧ a < 5 + 11 * G.n + G.twoM) → y.mem a = s.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let MB := 5 + 10 * G.n + G.twoM
  let off0 := csrOffset G.adj x.val
  let off1 := csrOffset G.adj (x.val + 1)
  have hsucc : off1 = off0 + (G.adj x).length := G.csrOffset_succ_eq x
  have hfitOff1 : Fits w off1 :=
    hfit.of_le (by have := G.csrOffset_succ_le_twoM x; dsimp [off1]; omega)
  let s₀ := ((((((s.set rStamp (x.val + 1)).set rAddr (MB + x.val)).write (MB + x.val)
    (x.val + 1)).set rAddr (3 + x.val)).set rJ off0).set rAddr (3 + x.val + 1)).set rJEnd off1
  have hinit : ExecWithin w dDegMarkNxInit s s₀ 7 := by
    have hm0 : s.mem (3 + x.val) = off0 := hcsr.1 x.val (Nat.le_of_lt x.isLt)
    have hm1 : s.mem (3 + x.val + 1) = off1 := by
      rw [show 3 + x.val + 1 = 3 + (x.val + 1) by omega]
      exact hcsr.1 (x.val + 1) (show x.val + 1 ≤ G.n by omega)
    unfold dDegMarkNxInit
    wram_exec [hregs.hOne, hregs.hMarkNxB, hregs.hOffB, hX, hm0, hm1]
  let P (j : ℕ) (y : Data 44) : Prop :=
    DDegRegs G y ∧ y.regs rX = x.val ∧ y.regs rStamp = x.val + 1 ∧
    y.regs rPoolTop = pt ∧ y.regs rCurDeg = cd ∧ y.regs rJEnd = off1 ∧ off0 ≤ j ∧
    (∀ u : Fin G.n,
      y.mem (MB + u.val) =
        if u = x ∨ u ∈ (G.adj x).take (j - off0) then x.val + 1 else s.mem (MB + u.val)) ∧
    (∀ a, ¬ (MB ≤ a ∧ a < MB + G.n) → y.mem a = s.mem a)
  have hbody (y : Data 44) (hy : P (y.regs rJ) y) (hlt : y.regs rJ < off1) :
      ∃ z, ExecWithin w (ram[ rAddr ← rEdgeB + rJ; rW ← *rAddr; rAddr ← rMarkNxB + rW;
          *rAddr ← rStamp; rJ ← rJ + rOne ]) y z 5 ∧
        P (y.regs rJ + 1) z ∧ z.regs rJ = y.regs rJ + 1 := by
    obtain ⟨hry, hrx, hrst, hrpt, hrcd, hjend, hge, hmk, hfr⟩ := hy
    let k := y.regs rJ - off0
    have hk : k < (G.adj x).length := by omega
    let wv : Fin G.n := (G.adj x)[k]
    have hlt2 : y.regs rJ < G.twoM := by
      have := G.csrOffset_succ_le_twoM x; dsimp [off1] at hlt; omega
    have hedge : y.mem (4 + G.n + y.regs rJ) = wv.val := by
      rw [hfr _ (by dsimp [MB]; omega), show 4 + G.n + y.regs rJ = 4 + G.n + off0 + k by omega]
      exact hcsr.2 x k hk
    apply WP.exists_execWithin
    wram_exec [hry.hEdgeB, hry.hMarkNxB, hry.hOne, hrst, hedge]
    refine ⟨⟨hry.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_write _ _ |>.of_set (by decide) _,
      by wram_simp [hrx], by wram_simp [hrst], by wram_simp [hrpt], by wram_simp [hrcd],
      by wram_simp [hjend], by omega, ?_, ?_⟩, by wram_simp⟩
    · intro u
      wram_simp [Data.write_mem, Data.set_mem]
      have htake : (G.adj x).take (y.regs rJ + 1 - off0) = (G.adj x).take k ++ [wv] := by
        rw [show y.regs rJ + 1 - off0 = k + 1 by omega, List.take_succ_eq_append_getElem hk]
      simp only [htake, List.mem_append, List.mem_singleton]
      by_cases huw : u = wv
      · subst huw; dsimp [MB]; rw [Function.update_self]; simp
      · rw [Function.update_of_ne (by dsimp [MB]; intro h; exact huw (Fin.ext (by omega)))]
        simpa [huw, k] using hmk u
    · intro a ha
      wram_simp [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne (by dsimp [MB] at ha ⊢; omega)]
      exact hfr a ha
  have hx₀ : P (s₀.regs rJ) s₀ :=
    ⟨hregs.of_set (by decide) _ |>.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _
      |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _,
      by wram_simp [s₀, hX], by wram_simp [s₀], by wram_simp [s₀, hpt], by wram_simp [s₀, hcd],
      by wram_simp [s₀], by wram_simp [s₀]; exact le_rfl,
      fun u => by
        wram_simp [s₀, Data.write_mem, Data.set_mem]
        by_cases hux : u = x
        · subst hux; rw [Function.update_self]; simp
        · rw [Function.update_of_ne (by dsimp [MB]; intro h; exact hux (Fin.ext (by omega)))]
          simp [hux],
      fun a ha => by
        wram_simp [s₀, Data.write_mem, Data.set_mem]
        rw [Function.update_of_ne (by dsimp [MB] at ha ⊢; omega)]⟩
  obtain ⟨y, hy, ⟨hry, hrx, hrst, hrpt, hrcd, _, _, hmk, hfr⟩, _⟩ := ExecWithin.loop_count P
    (fun y hy => hy.2.2.2.2.2.1) hbody (by wram_simp [s₀]; omega) hx₀
  have hsub : off1 - s₀.regs rJ = (G.adj x).length := by wram_simp [s₀]; omega
  have hmk_all : ∀ u : Fin G.n,
      y.mem (MB + u.val) = if u = x ∨ u ∈ G.adj x then x.val + 1 else s.mem (MB + u.val) := by
    intro u
    have h := hmk u
    rw [show off1 - off0 = (G.adj x).length by omega, List.take_length] at h
    exact h
  refine ⟨y, (hinit.seq hy).mono (by rw [hsub]; omega), hry, hrx, hrst, hrpt, hrcd, ?_, ?_,
    fun a ha => hfr a (by dsimp [MB]; omega)⟩
  · intro u
    rw [hmk_all u]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun heq => absurd heq (hfresh u), fun hc => absurd hc h⟩
  · intro v u hvx hne
    rw [hmk_all u]
    split_ifs with h
    · intro heq; exact hvx (Fin.ext (by omega))
    · exact hne

end MarkNx

/-! ### Subroutine 2: Lazy-Pruning `zNext` Search (`dDegFindZCode`) -/

section FindZ

/-- Initialize `rPrev := n`, `rCurr := zNext[n]`, `rZ := n`. -/
def dDegFindZInit : Code .standard 44 := ram[
  rPrev ← rN;
  rAddr ← rZNextB + rN;
  rCurr ← *rAddr;
  rZ ← rN ]

/-- Walk and lazily unlink dead entries from `zNext`, stopping at the first unblocked live `z`. -/
def dDegFindZLoop : Code .standard 44 := ram[
  while rCurr < rN do [
    rAddr ← rAvailZB + rCurr;
    rTmp ← *rAddr;
    if rTmp = rZero then [
      rAddr ← rZNextB + rCurr;
      rCurr ← *rAddr;
      rAddr ← rZNextB + rPrev;
      *rAddr ← rCurr ]
    else [
      rAddr ← rMarkNxB + rCurr;
      rTmp ← *rAddr;
      if rTmp = rStamp then [
        rPrev ← rCurr;
        rAddr ← rZNextB + rCurr;
        rCurr ← *rAddr ]
      else [
        rZ ← rCurr;
        rCurr ← rN ] ] ] ]

/-- Full `findAndPruneZ` subroutine on `zNext`. -/
def dDegFindZCode : Code .standard 44 :=
  dDegFindZInit.seq dDegFindZLoop

private theorem dDegFindZLoop_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2)))
    (x : Fin G.n) (availZ : Fin G.n → Bool) (pt cd : ℕ) (L : List (Fin G.n))
    (hLnd : L.Nodup) :
    ∀ {prev : ℕ} {s : Data 44},
      prev ≤ G.n →
      (∀ u ∈ L, u.val ≠ prev) →
      DDegRegs G s → s.regs rX = x.val → s.regs rStamp = x.val + 1 →
      s.regs rPoolTop = pt → s.regs rCurDeg = cd →
      s.regs rPrev = prev → s.regs rCurr = s.mem (5 + 11 * G.n + G.twoM + prev) →
      s.regs rZ = G.n →
      ZChainAt G.n (5 + 11 * G.n + G.twoM) s.mem prev L →
      (∀ u : Fin G.n, s.mem (5 + 6 * G.n + G.twoM + u.val) = (availZ u).toNat) →
      (∀ u : Fin G.n,
        s.mem (5 + 10 * G.n + G.twoM + u.val) = x.val + 1 ↔ (u = x ∨ u ∈ G.adj x)) →
      let blocked : Fin G.n → Bool := fun z => decide (z = x ∨ z ∈ G.adj x)
      let res := findAndPruneZ availZ blocked L
      ∃ y, ExecWithin w dDegFindZLoop s y
          (16 * (L.length - res.2.length) + 16 * (L.filter blocked).length + 16) ∧
        DDegRegs G y ∧ y.regs rX = x.val ∧ y.regs rPoolTop = pt ∧ y.regs rCurDeg = cd ∧
        y.regs rZ = (match res.1 with | none => G.n | some z => z.val) ∧
        ZChainAt G.n (5 + 11 * G.n + G.twoM) y.mem prev res.2 ∧
        (∀ a, a ≠ 5 + 11 * G.n + G.twoM + prev →
          (∀ u ∈ L, a ≠ 5 + 11 * G.n + G.twoM + u.val) → y.mem a = s.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let ZB := 5 + 11 * G.n + G.twoM
  induction L with
  | nil =>
    intro prev s hple _ hry hrx _ hrpt hrcd _ hcurr hrz hch _ _
    have hcurN : s.regs rCurr = G.n := by rw [hcurr]; exact hch
    have hexit : ¬ (Cond.lt rCurr rN).Holds s := by
      simp only [Cond.holds_lt, hcurN, hry.hN, lt_self_iff_false, not_false_eq_true]
    exact ⟨s, (ExecWithin.loop_exit hexit).mono (by omega), hry, hrx, hrpt, hrcd, hrz, hch,
      fun _ _ _ => rfl⟩
  | cons a rest ih =>
    intro prev s hple hneP hry hrx hrst hrpt hrcd hprev hcurr hrz hch havz hmk
    have ⟨ha_not_mem, hrest_nd⟩ := List.nodup_cons.mp hLnd
    have hcurr_a : s.regs rCurr = a.val := by rw [hcurr]; exact hch.1
    have hcond : (Cond.lt rCurr rN).Holds s := by
      simp only [Cond.holds_lt, hcurr_a, hry.hN]; exact a.isLt
    have haz_a : s.mem (5 + 6 * G.n + G.twoM + a.val) = (availZ a).toNat := havz a
    cases ha_av : availZ a
    · -- Dead vertex `a`: unlink `a` from `zNext` and recurse on `rest` with same `prev`.
      rw [ha_av] at haz_a
      let nxt := s.mem (ZB + a.val)
      have hnxt_le : nxt ≤ G.n := by
        cases rest with
        | nil => exact le_of_eq hch.2
        | cons b _ => dsimp [nxt, ZB]; rw [hch.2.1]; exact Nat.le_of_lt b.isLt
      have hstep : ∃ s1, ExecWithin w (ram[
          rAddr ← rAvailZB + rCurr; rTmp ← *rAddr;
          if rTmp = rZero then [
            rAddr ← rZNextB + rCurr; rCurr ← *rAddr;
            rAddr ← rZNextB + rPrev; *rAddr ← rCurr ]
          else [
            rAddr ← rMarkNxB + rCurr; rTmp ← *rAddr;
            if rTmp = rStamp then [
              rPrev ← rCurr; rAddr ← rZNextB + rCurr; rCurr ← *rAddr ]
            else [ rZ ← rCurr; rCurr ← rN ] ] ]) s s1 8 ∧
          DDegRegs G s1 ∧ s1.regs rX = x.val ∧ s1.regs rStamp = x.val + 1 ∧
          s1.regs rPoolTop = pt ∧ s1.regs rCurDeg = cd ∧
          s1.regs rPrev = prev ∧ s1.regs rCurr = nxt ∧ s1.regs rZ = G.n ∧
          s1.mem = Function.update s.mem (ZB + prev) nxt := by
        apply WP.exists_execWithin
        wram_exec [hry.hAvailZB, hry.hZero, hry.hZNextB, hcurr_a, hprev, haz_a]
        refine ⟨hry.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
          |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_write _ _,
          by wram_simp [hrx], by wram_simp [hrst], by wram_simp [hrpt], by wram_simp [hrcd],
          by wram_simp [hprev], by wram_simp [nxt, ZB], by wram_simp [hrz],
          by wram_simp [Data.write_mem, Data.set_mem, nxt, ZB]⟩
      obtain ⟨s1, hs1_ex, hs1_r, hs1_x, hs1_st, hs1_pt, hs1_cd, hs1_p, hs1_c, hs1_z, hs1_mem⟩ :=
        hstep
      have hch1 : ZChainAt G.n ZB s1.mem prev rest := by
        cases rest with
        | nil =>
          change s1.mem (ZB + prev) = G.n
          rw [hs1_mem, Function.update_self]; exact hch.2
        | cons b rest' =>
          refine ⟨?_, ?_⟩
          · rw [hs1_mem, Function.update_self]; exact hch.2.1
          · exact hch.2.2.frame
              (by
                rw [hs1_mem, Function.update_of_ne]
                have hbp := hneP b (List.mem_cons_of_mem a List.mem_cons_self)
                omega)
              (fun w hw => by
                rw [hs1_mem, Function.update_of_ne]
                have hwp := hneP w (List.mem_cons_of_mem a (List.mem_cons_of_mem b hw))
                omega)
      have hcurr1 : s1.regs rCurr = s1.mem (ZB + prev) := by
        rw [hs1_c, hs1_mem, Function.update_self]
      obtain ⟨y, hy_ex, hy_r, hy_x, hy_pt, hy_cd, hy_z, hy_ch, hy_fr⟩ :=
        ih hrest_nd hple (fun u hu => hneP u (List.mem_cons_of_mem a hu))
          hs1_r hs1_x hs1_st hs1_pt hs1_cd hs1_p hcurr1 hs1_z hch1
          (fun u => by
            rw [hs1_mem, Function.update_of_ne (by dsimp [ZB]; omega)]; exact havz u)
          (fun u => by
            rw [hs1_mem, Function.update_of_ne (by dsimp [ZB]; omega)]; exact hmk u)
      have hres_eq :
          findAndPruneZ availZ (fun z => decide (z = x ∨ z ∈ G.adj x)) (a :: rest) =
            findAndPruneZ availZ (fun z => decide (z = x ∨ z ∈ G.adj x)) rest := by
        rw [findAndPruneZ_cons]; simp [ha_av]
      have hlen_le :
          (findAndPruneZ availZ (fun z => decide (z = x ∨ z ∈ G.adj x)) rest).2.length ≤
            rest.length :=
        (findAndPruneZ_sublist _ _ _).length_le
      have hfilt_le :
          (rest.filter fun z => decide (z = x ∨ z ∈ G.adj x)).length ≤
            ((a :: rest).filter fun z => decide (z = x ∨ z ∈ G.adj x)).length := by
        simp only [List.filter_cons]
        split_ifs <;> simp
      refine ⟨y, ?_, hy_r, hy_x, hy_pt, hy_cd, by simpa only [hres_eq] using hy_z,
        by simpa only [hres_eq] using hy_ch, fun addr h1 h2 => ?_⟩
      · have hcomb := ExecWithin.loop_iter hcond hs1_ex hy_ex
        refine hcomb.mono ?_
        rw [hres_eq]
        simp only [List.length_cons]
        omega
      · rw [hy_fr addr h1 (fun u hu => h2 u (List.mem_cons_of_mem a hu)), hs1_mem,
          Function.update_of_ne (by dsimp [ZB]; exact h1)]
    · -- Live vertex `a`: check `markNx[a] = x + 1`.
      rw [ha_av] at haz_a
      by_cases hblk : a = x ∨ a ∈ G.adj x
      · -- Blocked live vertex `a`: keep `a`, advance `rPrev := a`, `rCurr := zNext[a]`.
        have hma : s.mem (5 + 10 * G.n + G.twoM + a.val) = x.val + 1 := (hmk a).mpr hblk
        let nxt := s.mem (ZB + a.val)
        have hstep : ∃ s1, ExecWithin w (ram[
            rAddr ← rAvailZB + rCurr; rTmp ← *rAddr;
            if rTmp = rZero then [
              rAddr ← rZNextB + rCurr; rCurr ← *rAddr;
              rAddr ← rZNextB + rPrev; *rAddr ← rCurr ]
            else [
              rAddr ← rMarkNxB + rCurr; rTmp ← *rAddr;
              if rTmp = rStamp then [
                rPrev ← rCurr; rAddr ← rZNextB + rCurr; rCurr ← *rAddr ]
              else [ rZ ← rCurr; rCurr ← rN ] ] ]) s s1 10 ∧
            DDegRegs G s1 ∧ s1.regs rX = x.val ∧ s1.regs rStamp = x.val + 1 ∧
            s1.regs rPoolTop = pt ∧ s1.regs rCurDeg = cd ∧
            s1.regs rPrev = a.val ∧ s1.regs rCurr = nxt ∧ s1.regs rZ = G.n ∧
            s1.mem = s.mem := by
          apply WP.exists_execWithin
          wram_exec [hry.hAvailZB, hry.hZero, hry.hMarkNxB, hry.hZNextB, hcurr_a, hrst, haz_a, hma]
          refine ⟨hry.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
            |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
            |>.of_set (by decide) _,
            by wram_simp [hrx], by wram_simp [hrst], by wram_simp [hrpt], by wram_simp [hrcd],
            by wram_simp, by wram_simp [nxt, ZB], by wram_simp [hrz], rfl⟩
        obtain ⟨s1, hs1_ex, hs1_r, hs1_x, hs1_st, hs1_pt, hs1_cd, hs1_p, hs1_c, hs1_z, hs1_mem⟩ :=
          hstep
        obtain ⟨y, hy_ex, hy_r, hy_x, hy_pt, hy_cd, hy_z, hy_ch, hy_fr⟩ :=
          ih hrest_nd (Nat.le_of_lt a.isLt)
            (fun u hu heq => ha_not_mem (Fin.ext heq ▸ hu))
            hs1_r hs1_x hs1_st hs1_pt hs1_cd hs1_p (by rw [hs1_c, hs1_mem]) hs1_z
            (by rw [hs1_mem]; exact hch.2)
            (by rw [hs1_mem]; exact havz)
            (by rw [hs1_mem]; exact hmk)
        have hblk_b : decide (a = x ∨ a ∈ G.adj x) = true := decide_eq_true hblk
        have hres_eq :
            findAndPruneZ availZ (fun z => decide (z = x ∨ z ∈ G.adj x)) (a :: rest) =
              let r := findAndPruneZ availZ (fun z => decide (z = x ∨ z ∈ G.adj x)) rest
              (r.1, a :: r.2) := by
          rw [findAndPruneZ_cons]; simp [ha_av, hblk_b]
        have hprev_eq : y.mem (ZB + prev) = a.val := by
          rw [hy_fr (ZB + prev) (by have := hneP a List.mem_cons_self; omega)
            (fun u hu => by have := hneP u (List.mem_cons_of_mem a hu); omega), hs1_mem]
          exact hch.1
        refine ⟨y, ?_, hy_r, hy_x, hy_pt, hy_cd, ?_, ?_, fun addr h1 h2 => ?_⟩
        · have hcomb := ExecWithin.loop_iter hcond hs1_ex hy_ex
          have hlen_le :
              (findAndPruneZ availZ (fun z => decide (z = x ∨ z ∈ G.adj x)) rest).2.length ≤
                rest.length :=
            (findAndPruneZ_sublist _ _ _).length_le
          refine hcomb.mono ?_
          rw [hres_eq]
          simp only [List.length_cons, List.filter_cons, hblk_b, ↓reduceIte]
          omega
        · rw [hres_eq]; exact hy_z
        · rw [hres_eq]; exact ⟨hprev_eq, hy_ch⟩
        · rw [hy_fr addr (h2 a List.mem_cons_self)
            (fun u hu => h2 u (List.mem_cons_of_mem a hu)), hs1_mem]
      · -- Unblocked live vertex `a`: set `rZ := a`, `rCurr := n`, exit loop immediately!
        have hma : s.mem (5 + 10 * G.n + G.twoM + a.val) ≠ x.val + 1 := fun heq =>
          hblk ((hmk a).mp heq)
        have hstep : ∃ s1, ExecWithin w (ram[
            rAddr ← rAvailZB + rCurr; rTmp ← *rAddr;
            if rTmp = rZero then [
              rAddr ← rZNextB + rCurr; rCurr ← *rAddr;
              rAddr ← rZNextB + rPrev; *rAddr ← rCurr ]
            else [
              rAddr ← rMarkNxB + rCurr; rTmp ← *rAddr;
              if rTmp = rStamp then [
                rPrev ← rCurr; rAddr ← rZNextB + rCurr; rCurr ← *rAddr ]
              else [ rZ ← rCurr; rCurr ← rN ] ] ]) s s1 10 ∧
            DDegRegs G s1 ∧ s1.regs rX = x.val ∧ s1.regs rPoolTop = pt ∧
            s1.regs rCurDeg = cd ∧ s1.regs rZ = a.val ∧ s1.regs rCurr = G.n ∧
            s1.mem = s.mem := by
          apply WP.exists_execWithin
          wram_exec [hry.hAvailZB, hry.hZero, hry.hMarkNxB, hry.hN, hcurr_a, hrst, haz_a, hma]
          refine ⟨hry.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
            |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _,
            by wram_simp [hrx], by wram_simp [hrpt], by wram_simp [hrcd],
            by wram_simp, by wram_simp, rfl⟩
        obtain ⟨s1, hs1_ex, hs1_r, hs1_x, hs1_pt, hs1_cd, hs1_z, hs1_c, hs1_mem⟩ := hstep
        have hexit : ¬ (Cond.lt rCurr rN).Holds s1 := by
          simp only [Cond.holds_lt, hs1_c, hs1_r.hN, lt_self_iff_false, not_false_eq_true]
        have hblk_b : decide (a = x ∨ a ∈ G.adj x) = false := decide_eq_false hblk
        have hres_eq :
            findAndPruneZ availZ (fun z => decide (z = x ∨ z ∈ G.adj x)) (a :: rest) =
              (some a, a :: rest) := by
          rw [findAndPruneZ_cons]; simp [ha_av, hblk_b]
        refine ⟨s1, (ExecWithin.loop_once hcond hs1_ex hexit).mono (by omega),
          hs1_r, hs1_x, hs1_pt, hs1_cd, by rw [hres_eq]; exact hs1_z,
          by rw [hres_eq, hs1_mem]; exact hch, fun _ _ _ => by rw [hs1_mem]⟩

private theorem length_filter_blocked_le (G : CSRBlueRedGraph) (x : Fin G.n) (L : List (Fin G.n))
    (hnd : L.Nodup) :
    (L.filter fun z => decide (z = x ∨ z ∈ G.adj x)).length ≤ (G.adj x).length + 1 := by
  have hndF : (L.filter fun z => decide (z = x ∨ z ∈ G.adj x)).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hndF]
  have hsub : (L.filter fun z => decide (z = x ∨ z ∈ G.adj x)).toFinset ⊆
      (x :: G.adj x).toFinset := by
    intro u hu
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
    rw [List.mem_toFinset, List.mem_cons]
    exact hu.2
  exact (Finset.card_le_card hsub).trans (by
    simpa [List.length_cons] using List.toFinset_card_le (x :: G.adj x))

theorem dDegFindZCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2)))
    (x : Fin G.n) (availZ : Fin G.n → Bool) (pt cd : ℕ) (L : List (Fin G.n))
    (hLnd : L.Nodup) {s : Data 44}
    (hregs : DDegRegs G s) (hX : s.regs rX = x.val) (hSt : s.regs rStamp = x.val + 1)
    (hpt : s.regs rPoolTop = pt) (hcd : s.regs rCurDeg = cd)
    (hzL : ZListAt G.n (5 + 11 * G.n + G.twoM) s.mem L)
    (havz : ∀ u : Fin G.n, s.mem (5 + 6 * G.n + G.twoM + u.val) = (availZ u).toNat)
    (hmk : ∀ u : Fin G.n,
      s.mem (5 + 10 * G.n + G.twoM + u.val) = x.val + 1 ↔ (u = x ∨ u ∈ G.adj x)) :
    let res := findAndPruneZ availZ (fun z => decide (z = x ∨ z ∈ G.adj x)) L
    ∃ y, ExecWithin w dDegFindZCode s y
        (16 * (L.length - res.2.length) + 16 * (G.adj x).length + 36) ∧
      DDegRegs G y ∧ y.regs rX = x.val ∧ y.regs rPoolTop = pt ∧ y.regs rCurDeg = cd ∧
      y.regs rZ = (match res.1 with | none => G.n | some z => z.val) ∧
      ZListAt G.n (5 + 11 * G.n + G.twoM) y.mem res.2 ∧
      (∀ a, ¬ (5 + 11 * G.n + G.twoM ≤ a ∧ a ≤ 5 + 12 * G.n + G.twoM) → y.mem a = s.mem a) := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let s₀ := (((s.set rPrev G.n).set rAddr (5 + 11 * G.n + G.twoM + G.n)).set rCurr
    (s.mem (5 + 11 * G.n + G.twoM + G.n))).set rZ G.n
  have hinit : ExecWithin w dDegFindZInit s s₀ 4 := by
    unfold dDegFindZInit
    wram_exec [hregs.hN, hregs.hZNextB]
  have hs0_r : DDegRegs G s₀ :=
    hregs.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_set (by decide) _
  obtain ⟨y, hy, hry, hrx, hrpt, hrcd, hrz, hch, hfr⟩ :=
    dDegFindZLoop_spec G hfit x availZ pt cd L hLnd (s := s₀) le_rfl
      (fun u _ => Nat.ne_of_lt u.isLt) hs0_r
      (by wram_simp [s₀, hX]) (by wram_simp [s₀, hSt]) (by wram_simp [s₀, hpt])
      (by wram_simp [s₀, hcd]) (by wram_simp [s₀]) (by wram_simp [s₀]) (by wram_simp [s₀])
      hzL havz hmk
  have hfilt := length_filter_blocked_le G x L hLnd
  refine ⟨y, (hinit.seq hy).mono (by omega), hry, hrx, hrpt, hrcd, hrz, hch, fun a ha => ?_⟩
  exact hfr a (by omega) (fun u _ => by omega)

end FindZ

/-! ### Subroutine 3: Turn `N[x]` Red and Update Buckets (`dDegCommitXCode`) -/

section CommitX

/-- Inner loop of `turnRedOne`: decrement `blueDeg[w]` and push `w` onto bucket `blueDeg[w]`. -/
def dDegTurnRedOneLoop : Code .standard 44 := ram[
  while rK < rKEnd do [
    rAddr ← rEdgeB + rK;
    rW ← *rAddr;
    rAddr ← rBlueDegB + rW;
    rDeg ← *rAddr;
    rDeg ← rDeg - rOne;
    *rAddr ← rDeg;
    rAddr ← rBHeadB + rDeg;
    rNext ← *rAddr;
    rAddr ← rPoolVertB + rPoolTop;
    *rAddr ← rW;
    rAddr ← rPoolNextB + rPoolTop;
    *rAddr ← rNext;
    rPoolTop ← rPoolTop + rOne;
    rAddr ← rBHeadB + rDeg;
    *rAddr ← rPoolTop;
    rK ← rK + rOne ] ]

/-- Turn vertex `rU` from blue to red (if currently blue), matching `turnRedOne G st u`. -/
def dDegTurnRedOneCode : Code .standard 44 := ram[
  rAddr ← rBlueOutB + rU;
  rTmp ← *rAddr;
  if rTmp = rOne then [
    *rAddr ← rZero;
    rAddr ← rAvailXB + rU;
    *rAddr ← rZero;
    rAddr ← rAvailZB + rU;
    *rAddr ← rZero;
    rAddr ← rOffB + rU;
    rK ← *rAddr;
    rAddr ← rAddr + rOne;
    rKEnd ← *rAddr;
    ⟪dDegTurnRedOneLoop⟫ ]
  else [ rTmp ← rTmp ] ]

/-- Load CSR slice `[off[x], off[x + 1])` for `dDegCommitXLoop`. -/
def dDegCommitXInit : Code .standard 44 := ram[
  rAddr ← rOffB + rX;
  rJ ← *rAddr;
  rAddr ← rAddr + rOne;
  rJEnd ← *rAddr ]

/-- One step of `dDegCommitXLoop`: load neighbor `rU := edge[rJ]`, call `dDegTurnRedOneCode`,
and advance `rJ`. -/
def dDegCommitXStep : Code .standard 44 :=
  (ram[ rAddr ← rEdgeB + rJ; rU ← *rAddr ]).seq
    (dDegTurnRedOneCode.seq (ram[ rJ ← rJ + rOne ]))

/-- Apply `dDegTurnRedOneCode` to each `u ∈ adj x`. -/
def dDegCommitXLoop : Code .standard 44 :=
  Code.loop (Cond.lt rJ rJEnd) dDegCommitXStep

/-- Turn every `u ∈ N[x]` from blue to red, matching `commitX G st x`. -/
def dDegCommitXCode : Code .standard 44 :=
  (ram[ rU ← rX ]).seq (dDegTurnRedOneCode.seq (dDegCommitXInit.seq dDegCommitXLoop))

private theorem decBlueDegOne_props {G : CSRBlueRedGraph} {st : DDegState G.n}
    (hdeg_lt : ∀ v, st.blueDeg v < G.n) (w : Fin G.n) :
    let st' := decBlueDegOne G.n st w
    st'.blue = st.blue ∧ st'.inX = st.inX ∧ st'.psi = st.psi ∧
    st'.availX = st.availX ∧ st'.availZ = st.availZ ∧ st'.inNz = st.inNz ∧
    st'.curDegPlusOne = st.curDegPlusOne ∧ st'.zList = st.zList ∧
    (∀ v, st'.blueDeg v < G.n) ∧
    bucketLen G.n st' = bucketLen G.n st + 1 := by
  have hd : st.blueDeg w - 1 < G.n := by have := hdeg_lt w; omega
  rw [decBlueDegOne_of_lt hd]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun v => ?_, bucketLen_push _ _ _⟩
  dsimp only
  by_cases hvw : v = w
  · subst hvw; rw [Function.update_self]; exact hd
  · rw [Function.update_of_ne hvw]; exact hdeg_lt v

private theorem dDegTurnRedOneCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2)))
    (st : DDegState G.n) (u : Fin G.n) (xval zval jval jend cd : ℕ) {s : Data 44}
    (hregs : DDegRegs G s) (hU : s.regs rU = u.val) (hX : s.regs rX = xval)
    (hZ : s.regs rZ = zval) (hJ : s.regs rJ = jval) (hJE : s.regs rJEnd = jend)
    (hcd : s.regs rCurDeg = cd)
    (hmem : DDegMemAt G st (s.regs rPoolTop) s.mem)
    (hdeg_lt : ∀ v, st.blueDeg v < G.n) :
    let st' := turnRedOne G st u
    ∃ y t, ExecWithin w dDegTurnRedOneCode s y t ∧
      t ≤ 5 + 18 * (blueWeight G st - blueWeight G st') ∧
      blueWeight G st' ≤ blueWeight G st ∧
      bucketLen G.n st' ≤ bucketLen G.n st + (blueWeight G st - blueWeight G st') ∧
      availXWeight G st' ≤ availXWeight G st ∧
      st'.inNz = st.inNz ∧ st'.curDegPlusOne = st.curDegPlusOne ∧ st'.zList = st.zList ∧
      (∀ v, st'.blueDeg v < G.n) ∧
      DDegRegs G y ∧ y.regs rX = xval ∧ y.regs rZ = zval ∧
      y.regs rJ = jval ∧ y.regs rJEnd = jend ∧ y.regs rCurDeg = cd ∧
      DDegMemAt G st' (y.regs rPoolTop) y.mem := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  cases hbu : st.blue u
  · -- `st.blue u = false`: no-op in 5 instructions.
    have hread : s.mem (5 + 2 * G.n + G.twoM + u.val) = 0 := by
      rw [hmem.hblue u, hbu]; rfl
    have hex : ∃ y, ExecWithin w dDegTurnRedOneCode s y 5 ∧
        DDegRegs G y ∧ y.regs rX = xval ∧ y.regs rZ = zval ∧
        y.regs rJ = jval ∧ y.regs rJEnd = jend ∧ y.regs rCurDeg = cd ∧
        y.regs rPoolTop = s.regs rPoolTop ∧ y.mem = s.mem := by
      apply WP.exists_execWithin
      unfold dDegTurnRedOneCode
      wram_exec [hregs.hBlueOutB, hregs.hOne, hU, hread]
      exact ⟨hregs.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _,
        by wram_simp [hX], by wram_simp [hZ], by wram_simp [hJ], by wram_simp [hJE],
        by wram_simp [hcd], by wram_simp, rfl⟩
    obtain ⟨y, hy, hry, hrx, hrz, hrj, hrje, hrcd, hrpt, hym⟩ := hex
    have hst' : turnRedOne G st u = st := turnRedOne_of_false hbu
    refine ⟨y, 5, hy, by omega, by simp [hst'], by simp [hst'], by simp [hst'], by simp [hst'],
      by simp [hst'], by simp [hst'], by simpa [hst'] using hdeg_lt, hry, hrx, hrz, hrj, hrje,
      hrcd, ?_⟩
    rw [hst', hrpt, hym]; exact hmem
  · -- `st.blue u = true`: clear flags and fold `decBlueDegOne` over `G.adj u`.
    have hread : s.mem (5 + 2 * G.n + G.twoM + u.val) = 1 := by
      rw [hmem.hblue u, hbu]; rfl
    let st1 : DDegState G.n :=
      { st with
        blue := Function.update st.blue u false
        availX := Function.update st.availX u false
        availZ := Function.update st.availZ u false }
    let off0 := csrOffset G.adj u.val
    let off1 := csrOffset G.adj (u.val + 1)
    have hsucc : off1 = off0 + (G.adj u).length := G.csrOffset_succ_eq u
    have hfitOff1 : Fits w off1 :=
      hfit.of_le (by have := G.csrOffset_succ_le_twoM u; dsimp [off1]; omega)
    have hblue_drop_deg :
        (∑ v : Fin G.n, if st1.blue v then (G.adj v).length else 0) + (G.adj u).length =
          ∑ v : Fin G.n, if st.blue v then (G.adj v).length else 0 :=
      sum_update_false_drop st.blue (fun v => (G.adj v).length) u hbu
    have hblue_drop_wt : blueWeight G st1 + ((G.adj u).length + 1) = blueWeight G st :=
      sum_update_false_drop st.blue (fun v => (G.adj v).length + 1) u hbu
    have hax_le1 : availXWeight G st1 ≤ availXWeight G st :=
      sum_blue_le_of_imp fun v hv => by
        by_cases hvu : v = u
        · subst hvu; simp [st1] at hv
        · simpa [st1, hvu] using hv
    have hpt_headroom :
        s.regs rPoolTop + (G.adj u).length +
          (∑ v : Fin G.n, if st1.blue v then (G.adj v).length else 0) ≤ G.n + G.twoM := by
      have := hmem.hpool_bound; omega
    let curSt (k : ℕ) : DDegState G.n := ((G.adj u).take k).foldl (decBlueDegOne G.n) st1
    let P (j : ℕ) (y : Data 44) : Prop :=
      let k := j - off0
      let cs := curSt k
      DDegRegs G y ∧ y.regs rX = xval ∧ y.regs rZ = zval ∧
      y.regs rJ = jval ∧ y.regs rJEnd = jend ∧ y.regs rCurDeg = cd ∧
      y.regs rKEnd = off1 ∧ off0 ≤ j ∧ j ≤ off1 ∧
      y.regs rPoolTop = s.regs rPoolTop + k ∧
      cs.blue = st1.blue ∧ cs.availX = st1.availX ∧ cs.inNz = st1.inNz ∧
      cs.curDegPlusOne = st1.curDegPlusOne ∧ cs.zList = st1.zList ∧
      bucketLen G.n cs = bucketLen G.n st + k ∧
      (∀ v, cs.blueDeg v < G.n) ∧
      DDegMemAt G cs (y.regs rPoolTop) y.mem
    have hloop_body (y : Data 44) (hy : P (y.regs rK) y) (hlt : y.regs rK < off1) :
        ∃ z, ExecWithin w (ram[
            rAddr ← rEdgeB + rK; rW ← *rAddr; rAddr ← rBlueDegB + rW; rDeg ← *rAddr;
            rDeg ← rDeg - rOne; *rAddr ← rDeg; rAddr ← rBHeadB + rDeg; rNext ← *rAddr;
            rAddr ← rPoolVertB + rPoolTop; *rAddr ← rW; rAddr ← rPoolNextB + rPoolTop;
            *rAddr ← rNext; rPoolTop ← rPoolTop + rOne; rAddr ← rBHeadB + rDeg;
            *rAddr ← rPoolTop; rK ← rK + rOne ]) y z 16 ∧
          P (y.regs rK + 1) z ∧ z.regs rK = y.regs rK + 1 := by
      obtain ⟨hry, hrx, hrz, hrj, hrje, hrcd, hke, hge, hle, hpt_eq, hcs_b, hcs_ax, hcs_nz,
        hcs_cd, hcs_zl, hcs_bl, hcs_deg, hcmem⟩ := hy
      let k := y.regs rK - off0
      have hk : k < (G.adj u).length := by omega
      let wv : Fin G.n := (G.adj u)[k]
      let cs := curSt k
      have hlt2 : y.regs rK < G.twoM := by
        have := G.csrOffset_succ_le_twoM u; dsimp [off1] at hlt; omega
      have hpt_lt : y.regs rPoolTop < G.n + G.twoM := by omega
      have hdeg_w_lt : cs.blueDeg wv < G.n := hcs_deg wv
      have hdNew_lt : cs.blueDeg wv - 1 < G.n := by omega
      let dNew : Fin G.n := ⟨cs.blueDeg wv - 1, hdNew_lt⟩
      have hedge : y.mem (4 + G.n + y.regs rK) = wv.val := by
        rw [show 4 + G.n + y.regs rK = 4 + G.n + off0 + k by omega]
        exact hcmem.hcsr.2 u k hk
      have hdeg_rd : y.mem (5 + 8 * G.n + G.twoM + wv.val) = cs.blueDeg wv := hcmem.hblueDeg wv
      have hbh_le : y.mem (5 + 9 * G.n + G.twoM + dNew.val) ≤ y.regs rPoolTop :=
        (hcmem.hbuckets dNew).ptr_le
      have htake : (G.adj u).take (y.regs rK + 1 - off0) = (G.adj u).take k ++ [wv] := by
        rw [show y.regs rK + 1 - off0 = k + 1 by omega, List.take_succ_eq_append_getElem hk]
      have hcs_next : curSt (y.regs rK + 1 - off0) = decBlueDegOne G.n cs wv := by
        simp only [curSt, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
      have hprops := decBlueDegOne_props hcs_deg wv
      apply WP.exists_execWithin
      wram_exec [hry.hEdgeB, hry.hBlueDegB, hry.hOne, hry.hBHeadB, hry.hPoolVertB, hry.hPoolNextB,
        hedge, hdeg_rd]
      refine ⟨⟨hry.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
        |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _
        |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _
        |>.of_write _ _ |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_write _ _
        |>.of_set (by decide) _,
        by wram_simp [hrx], by wram_simp [hrz], by wram_simp [hrj], by wram_simp [hrje],
        by wram_simp [hrcd], by wram_simp [hke], by omega, by omega, by wram_simp; omega,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wram_simp⟩
      · rw [hcs_next, hprops.1, hcs_b]
      · rw [hcs_next, hprops.2.2.2.1, hcs_ax]
      · rw [hcs_next, hprops.2.2.2.2.2.1, hcs_nz]
      · rw [hcs_next, hprops.2.2.2.2.2.2.1, hcs_cd]
      · rw [hcs_next, hprops.2.2.2.2.2.2.2.1, hcs_zl]
      · rw [hcs_next, hprops.2.2.2.2.2.2.2.2.2, hcs_bl]; omega
      · rw [hcs_next]; exact hprops.2.2.2.2.2.2.2.2.1
      · rw [hcs_next]
        wram_simp [Data.write_mem, Data.set_mem]
        have hcs'_eq : decBlueDegOne G.n cs wv =
            { cs with
              blueDeg := Function.update cs.blueDeg wv (cs.blueDeg wv - 1)
              buckets := Function.update cs.buckets dNew (wv :: cs.buckets dNew) } :=
          decBlueDegOne_of_lt hdNew_lt
        rw [hcs'_eq]
        have hupd4 : ∀ a,
            (a ≠ 5 + 8 * G.n + G.twoM + wv.val ∧ a ≠ 6 + 15 * G.n + G.twoM + y.regs rPoolTop ∧
             a ≠ 6 + 16 * G.n + 2 * G.twoM + y.regs rPoolTop ∧
             a ≠ 5 + 9 * G.n + G.twoM + (cs.blueDeg wv - 1)) →
            Function.update (Function.update (Function.update (Function.update y.mem
              (5 + 8 * G.n + G.twoM + wv.val) (cs.blueDeg wv - 1))
              (6 + 15 * G.n + G.twoM + y.regs rPoolTop) wv.val)
              (6 + 16 * G.n + 2 * G.twoM + y.regs rPoolTop)
                (y.mem (5 + 9 * G.n + G.twoM + (cs.blueDeg wv - 1))))
              (5 + 9 * G.n + G.twoM + (cs.blueDeg wv - 1)) (y.regs rPoolTop + 1) a = y.mem a :=
          fun a ⟨h1, h2, h3, h4⟩ => by
            rw [Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
              Function.update_of_ne h1]
        refine
          { hcsr := ⟨fun a ha => by rw [hupd4 _ (by omega)]; exact hcmem.hcsr.1 a ha,
             fun a i hi => by
              have := G.csrOffset_add_lt_twoM a hi
              rw [hupd4 _ (by omega)]; exact hcmem.hcsr.2 a i hi⟩
            houtLen := by rw [hupd4 _ (by omega)]; exact hcmem.houtLen
            hblue := fun v => by rw [hupd4 _ (by omega)]; exact hcmem.hblue v
            hinX := fun v => by rw [hupd4 _ (by omega)]; exact hcmem.hinX v
            hpsi := fun v => by rw [hupd4 _ (by omega)]; exact hcmem.hpsi v
            havailX := fun v => by rw [hupd4 _ (by omega)]; exact hcmem.havailX v
            havailZ := fun v => by rw [hupd4 _ (by omega)]; exact hcmem.havailZ v
            hinNz := fun v => by rw [hupd4 _ (by omega)]; exact hcmem.hinNz v
            hblueDeg := fun v => by
              dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]
              by_cases hvw : v = wv
              · subst hvw; rw [Function.update_self, Function.update_self]
              · rw [Function.update_of_ne (by intro h; exact hvw (Fin.ext (by omega))),
                  Function.update_of_ne hvw]
                exact hcmem.hblueDeg v
            hbuckets := by
              refine hcmem.hbuckets.push dNew wv (Function.update_self _ _ _) ?_ ?_ ?_ ?_ ?_
              · intro d' hd'
                have hne : d'.val ≠ dNew.val := fun h => hd' (Fin.ext h)
                dsimp only [dNew] at hne
                exact hupd4 _ (by omega)
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_self]
              · rw [Function.update_of_ne (by omega), Function.update_self]
              · intro p hp; exact hupd4 _ (by omega)
              · intro p hp; exact hupd4 _ (by omega)
            hzList := hcmem.hzList.frame fun _ _ => hupd4 _ (by omega)
            hmarkNx := fun v z hv => by rw [hupd4 _ (by omega)]; exact hcmem.hmarkNx v z hv
            hpool_bound := by dsimp only; rw [hcs_b]; omega }
    let x₀ : Data 44 :=
      ((((((((((s.set rAddr (5 + 2 * G.n + G.twoM + u.val)).set rTmp 1).write
        (5 + 2 * G.n + G.twoM + u.val) 0).set rAddr (5 + 5 * G.n + G.twoM + u.val)).write
        (5 + 5 * G.n + G.twoM + u.val) 0).set rAddr (5 + 6 * G.n + G.twoM + u.val)).write
        (5 + 6 * G.n + G.twoM + u.val) 0).set rAddr (3 + u.val)).set rK off0).set rAddr
        (3 + u.val + 1)).set rKEnd off1
    have hx₀_mem : DDegMemAt G st1 (x₀.regs rPoolTop) x₀.mem := by
      have hpt0 : x₀.regs rPoolTop = s.regs rPoolTop := by wram_simp [x₀]
      rw [hpt0]
      have hmem0 : x₀.mem =
          Function.update (Function.update (Function.update s.mem
            (5 + 2 * G.n + G.twoM + u.val) 0) (5 + 5 * G.n + G.twoM + u.val) 0)
            (5 + 6 * G.n + G.twoM + u.val) 0 := by
        dsimp only [x₀]; wram_simp [Data.write_mem, Data.set_mem]
      rw [hmem0]
      exact dDegMemAt_clearAvailZ (dDegMemAt_clearAvailX (dDegMemAt_clearBlue hmem u hbu) u) u
    have hx₀_cur : curSt (x₀.regs rK - off0) = st1 := by
      have hk0 : x₀.regs rK = off0 := by wram_simp [x₀]
      simp [curSt, hk0]
    have hx₀_P : P (x₀.regs rK) x₀ :=
      ⟨hregs.of_set (by decide) _ |>.of_set (by decide) _ |>.of_write _ _
        |>.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _ |>.of_write _ _
        |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
        |>.of_set (by decide) _,
        by wram_simp [x₀, hX], by wram_simp [x₀, hZ], by wram_simp [x₀, hJ],
        by wram_simp [x₀, hJE], by wram_simp [x₀, hcd], by wram_simp [x₀],
        by wram_simp [x₀]; exact le_rfl, by wram_simp [x₀]; omega, by wram_simp [x₀],
        by rw [hx₀_cur], by rw [hx₀_cur], by rw [hx₀_cur], by rw [hx₀_cur], by rw [hx₀_cur],
        by rw [hx₀_cur]; wram_simp [x₀]; rfl, by rw [hx₀_cur]; exact hdeg_lt,
        by rw [hx₀_cur]; exact hx₀_mem⟩
    have hex : ∃ y, ExecWithin w dDegTurnRedOneCode s y (18 * (G.adj u).length + 14) ∧
        P off1 y := by
      have hm0 : s.mem (3 + u.val) = off0 := hmem.hcsr.1 u.val (Nat.le_of_lt u.isLt)
      have hm1 : s.mem (3 + u.val + 1) = off1 := by
        rw [show 3 + u.val + 1 = 3 + (u.val + 1) by omega]
        exact hmem.hcsr.1 (u.val + 1) (show u.val + 1 ≤ G.n by omega)
      apply WP.exists_execWithin
      unfold dDegTurnRedOneCode
      wram_exec [hregs.hBlueOutB, hregs.hOne, hregs.hZero, hregs.hAvailXB, hregs.hAvailZB,
        hregs.hOffB, hU, hread, hm0, hm1]
      have hcall := ExecWithin.loop_count P (fun y hy => hy.2.2.2.2.2.2.1) hloop_body
        (x := x₀) (by wram_simp [x₀]; omega) hx₀_P
      have hsub : off1 - x₀.regs rK = (G.adj u).length := by wram_simp [x₀]; omega
      rw [hsub] at hcall
      wram_call hcall with y ⟨hPy, _⟩
      exact ⟨by omega, hPy⟩
    obtain ⟨y, hy_ex, hry, hrx, hrz, hrj, hrje, hrcd, _, _, _, _, hcs_b, hcs_ax, hcs_nz,
      hcs_cd, hcs_zl, hcs_bl, hcs_deg, hcmem⟩ := hex
    have hst'_eq : curSt (off1 - off0) = turnRedOne G st u := by
      rw [turnRedOne_of_true hbu]
      simp only [curSt, show off1 - off0 = (G.adj u).length by omega, List.take_length, st1]
    have hbw' : blueWeight G (turnRedOne G st u) = blueWeight G st1 := by
      rw [← hst'_eq]; simp [blueWeight, hcs_b]
    have hax' : availXWeight G (turnRedOne G st u) = availXWeight G st1 := by
      rw [← hst'_eq]; simp [availXWeight, hcs_ax]
    have hnz' : (turnRedOne G st u).inNz = st.inNz := by rw [← hst'_eq, hcs_nz]
    have hbl' : bucketLen G.n (turnRedOne G st u) = bucketLen G.n st + (G.adj u).length := by
      rw [← hst'_eq, hcs_bl]; omega
    refine ⟨y, 18 * (G.adj u).length + 14, hy_ex, by omega, by omega, by omega,
      by omega, hnz', by rw [← hst'_eq, hcs_cd], by rw [← hst'_eq, hcs_zl], by rwa [← hst'_eq],
      hry, hrx, hrz, hrj, hrje, hrcd, by rwa [← hst'_eq]⟩

theorem dDegCommitXCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2)))
    (st : DDegState G.n) (x : Fin G.n) (zval cd : ℕ) {s : Data 44}
    (hregs : DDegRegs G s) (hX : s.regs rX = x.val) (hZ : s.regs rZ = zval)
    (hcd : s.regs rCurDeg = cd)
    (hmem : DDegMemAt G st (s.regs rPoolTop) s.mem)
    (hdeg_lt : ∀ v, st.blueDeg v < G.n) :
    let st' := commitX G st x
    ∃ y t, ExecWithin w dDegCommitXCode s y t ∧
      t ≤ 10 * (G.adj x).length + 18 * (blueWeight G st - blueWeight G st') + 12 ∧
      blueWeight G st' ≤ blueWeight G st ∧
      bucketLen G.n st' ≤ bucketLen G.n st + (blueWeight G st - blueWeight G st') ∧
      availXWeight G st' ≤ availXWeight G st ∧
      st'.inNz = st.inNz ∧ st'.curDegPlusOne = st.curDegPlusOne ∧ st'.zList = st.zList ∧
      DDegRegs G y ∧ y.regs rX = x.val ∧ y.regs rZ = zval ∧ y.regs rCurDeg = cd ∧
      DDegMemAt G st' (y.regs rPoolTop) y.mem := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let s0 := s.set rU x.val
  have hs0 : ExecWithin (B := .standard) w (ram[ rU ← rX ]) s s0 1 := by wram_exec [hX]
  let st1 := turnRedOne G st x
  obtain ⟨s1, t1, hs1_ex, ht1, hbw1, hbl1, hax1, hnz1, hcd1, hzl1, hdeg1, hs1_r, hs1_x, hs1_z,
      _, _, hs1_cd, hs1_mem⟩ :=
    dDegTurnRedOneCode_spec G hfit st x x.val zval (s0.regs rJ) (s0.regs rJEnd) cd (s := s0)
      (hregs.of_set (by decide) _) (by wram_simp [s0]) (by wram_simp [s0, hX])
      (by wram_simp [s0, hZ]) rfl rfl (by wram_simp [s0, hcd]) hmem hdeg_lt
  let off0 := csrOffset G.adj x.val
  let off1 := csrOffset G.adj (x.val + 1)
  have hsucc : off1 = off0 + (G.adj x).length := G.csrOffset_succ_eq x
  have hfitOff1 : Fits w off1 :=
    hfit.of_le (by have := G.csrOffset_succ_le_twoM x; dsimp [off1]; omega)
  let s2 := (((s1.set rAddr (3 + x.val)).set rJ off0).set rAddr (3 + x.val + 1)).set rJEnd off1
  have hs2 : ExecWithin w dDegCommitXInit s1 s2 4 := by
    have hm0 : s1.mem (3 + x.val) = off0 := hs1_mem.hcsr.1 x.val (Nat.le_of_lt x.isLt)
    have hm1 : s1.mem (3 + x.val + 1) = off1 := by
      rw [show 3 + x.val + 1 = 3 + (x.val + 1) by omega]
      exact hs1_mem.hcsr.1 (x.val + 1) (show x.val + 1 ≤ G.n by omega)
    unfold dDegCommitXInit
    wram_exec [hs1_r.hOffB, hs1_x, hs1_r.hOne, hm0, hm1]
  let curSt (j : ℕ) : DDegState G.n := ((G.adj x).take (j - off0)).foldl (turnRedOne G) st1
  let Inv (y : Data 44) : Prop :=
    let cs := curSt (y.regs rJ)
    DDegRegs G y ∧ y.regs rX = x.val ∧ y.regs rZ = zval ∧ y.regs rCurDeg = cd ∧
    y.regs rJEnd = off1 ∧ off0 ≤ y.regs rJ ∧ y.regs rJ ≤ off1 ∧
    blueWeight G cs ≤ blueWeight G st1 ∧
    bucketLen G.n cs ≤ bucketLen G.n st1 + (blueWeight G st1 - blueWeight G cs) ∧
    availXWeight G cs ≤ availXWeight G st1 ∧
    cs.inNz = st1.inNz ∧ cs.curDegPlusOne = st1.curDegPlusOne ∧ cs.zList = st1.zList ∧
    (∀ v, cs.blueDeg v < G.n) ∧
    DDegMemAt G cs (y.regs rPoolTop) y.mem
  let Φ (y : Data 44) : ℕ := 10 * (off1 - y.regs rJ) + 18 * blueWeight G (curSt (y.regs rJ))
  have hstep : ∀ y, Inv y → (Cond.lt rJ rJEnd).Holds y →
      ∃ z t, ExecWithin w dDegCommitXStep y z t ∧ Inv z ∧ Φ z + (t + 2) ≤ Φ y := by
    intro y ⟨hry, hrx, hrz, hrcd, hjend, hge, hle, hbw, hbl, hax, hnz, hcdi, hzli, hdeg, hcmem⟩ hc
    have hlt : y.regs rJ < off1 := by simpa only [Cond.holds_lt, hjend] using hc
    let k := y.regs rJ - off0
    have hk : k < (G.adj x).length := by omega
    let uv : Fin G.n := (G.adj x)[k]
    have hlt2 : y.regs rJ < G.twoM := by
      have := G.csrOffset_succ_le_twoM x; dsimp [off1] at hlt; omega
    have hedge : y.mem (4 + G.n + y.regs rJ) = uv.val := by
      rw [show 4 + G.n + y.regs rJ = 4 + G.n + off0 + k by omega]
      exact hcmem.hcsr.2 x k hk
    let y1 := (y.set rAddr (4 + G.n + y.regs rJ)).set rU uv.val
    have hy1 : ExecWithin (B := .standard) w (ram[ rAddr ← rEdgeB + rJ; rU ← *rAddr ]) y y1 2 := by
      wram_exec [hry.hEdgeB, hedge]
    obtain ⟨y2, t2, hy2, ht2, hbw2, hbl2, hax2, hnz2, hcd2, hzl2, hdeg2, hy2_r, hy2_x, hy2_z,
        hy2_j, hy2_je, hy2_cd, hy2_mem⟩ :=
      dDegTurnRedOneCode_spec G hfit (curSt (y.regs rJ)) uv x.val zval (y.regs rJ) off1 cd (s := y1)
        (hry.of_set (by decide) _ |>.of_set (by decide) _)
        (by wram_simp [y1]) (by wram_simp [y1, hrx]) (by wram_simp [y1, hrz])
        (by wram_simp [y1]) (by wram_simp [y1, hjend]) (by wram_simp [y1, hrcd]) hcmem hdeg
    let z := y2.set rJ (y.regs rJ + 1)
    have hz_inc : ExecWithin (B := .standard) w (ram[ rJ ← rJ + rOne ]) y2 z 1 := by
      wram_exec [hy2_r.hOne, hy2_j]
    have htake : (G.adj x).take (y.regs rJ + 1 - off0) = (G.adj x).take k ++ [uv] := by
      rw [show y.regs rJ + 1 - off0 = k + 1 by omega, List.take_succ_eq_append_getElem hk]
    have hcur_next : curSt (z.regs rJ) = turnRedOne G (curSt (y.regs rJ)) uv := by
      have hzj : z.regs rJ = y.regs rJ + 1 := by wram_simp [z]
      rw [hzj]; simp only [curSt, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    refine ⟨z, t2 + 3, (hy1.seq (hy2.seq hz_inc)).mono (by omega), ?_, ?_⟩
    · refine ⟨hy2_r.of_set (by decide) _, by wram_simp [z, hy2_x], by wram_simp [z, hy2_z],
        by wram_simp [z, hy2_cd], by wram_simp [z, hy2_je], by wram_simp [z]; omega,
        by wram_simp [z]; omega, by rw [hcur_next]; omega, by rw [hcur_next]; omega,
        by rw [hcur_next]; exact hax2.trans hax, by rw [hcur_next, hnz2, hnz],
        by rw [hcur_next, hcd2, hcdi], by rw [hcur_next, hzl2, hzli],
        by rw [hcur_next]; exact hdeg2, by rw [hcur_next]; exact hy2_mem⟩
    · dsimp only [Φ]
      have hzj : z.regs rJ = y.regs rJ + 1 := by wram_simp [z]
      rw [hcur_next, hzj]
      omega
  have hs2_cur : curSt (s2.regs rJ) = st1 := by
    have hj : s2.regs rJ = off0 := by wram_simp [s2]
    simp [curSt, hj]
  have hs2_inv : Inv s2 :=
    ⟨hs1_r.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_set (by decide) _,
      by wram_simp [s2, hs1_x], by wram_simp [s2, hs1_z], by wram_simp [s2, hs1_cd],
      by wram_simp [s2], by wram_simp [s2]; exact le_rfl, by wram_simp [s2]; omega,
      by rw [hs2_cur], by rw [hs2_cur]; omega, by rw [hs2_cur], by rw [hs2_cur],
      by rw [hs2_cur], by rw [hs2_cur], by rw [hs2_cur]; exact hdeg1,
      by rw [hs2_cur]; exact hs1_mem⟩
  obtain ⟨y, hy_loop, ⟨hry, hrx, hrz, hrcd, hjend, _, hle, hbw, hbl, hax, hnz, hcdi, hzli, _,
      hcmem⟩, hstop, _⟩ := execWithin_loop_potential_diff Inv Φ hstep s2 hs2_inv
  have hjeq : y.regs rJ = off1 := by
    simp only [Cond.holds_lt, hjend, not_lt] at hstop; omega
  have hcur_fin : curSt (y.regs rJ) = commitX G st x := by
    rw [hjeq, commitX_eq]
    simp only [curSt, show off1 - off0 = (G.adj x).length by omega, List.take_length, st1]
  have hΦ2 : Φ s2 = 10 * (G.adj x).length + 18 * blueWeight G st1 := by
    dsimp only [Φ]; rw [hs2_cur]; wram_simp [s2]; omega
  have hΦy : Φ y = 18 * blueWeight G (commitX G st x) := by
    dsimp only [Φ]; rw [hcur_fin, hjeq]; simp
  rw [hcur_fin] at hbw hbl hax hnz hcdi hzli hcmem
  dsimp only [st1] at hbw hbl hax hnz hcdi hzli hΦ2
  refine ⟨y, 1 + t1 + 4 + (Φ s2 - Φ y + 2),
    (hs0.seq (hs1_ex.seq (hs2.seq hy_loop))).mono (by omega), ?_, by omega, by omega,
    hax.trans hax1, hnz.trans hnz1, hcdi.trans hcd1, hzli.trans hzl1, hry, hrx, hrz, hrcd, hcmem⟩
  rw [hΦ2, hΦy]; omega

end CommitX

/-! ### Subroutine 4: Mark `N[z]` in `inNz` and Update `availZ` (`dDegCommitZCode`) -/

section CommitZ

/-- Inner loop of `markNzOne`: clear `availZ[w]` for all `w ∈ adj u`. -/
def dDegMarkNzOneLoop : Code .standard 44 := ram[
  while rK < rKEnd do [
    rAddr ← rEdgeB + rK;
    rW ← *rAddr;
    rAddr ← rAvailZB + rW;
    *rAddr ← rZero;
    rK ← rK + rOne ] ]

/-- Mark vertex `rU` in `inNz` and clear `availX[rU]`, `availZ[rU]`, and (if newly entering
`inNz`) `availZ[w]` for all `w ∈ adj rU`, matching `markNzOne G st u`. -/
def dDegMarkNzOneCode : Code .standard 44 := ram[
  rAddr ← rAvailXB + rU;
  *rAddr ← rZero;
  rAddr ← rAvailZB + rU;
  *rAddr ← rZero;
  rAddr ← rInNzB + rU;
  rTmp ← *rAddr;
  if rTmp = rZero then [
    *rAddr ← rOne;
    rAddr ← rOffB + rU;
    rK ← *rAddr;
    rAddr ← rAddr + rOne;
    rKEnd ← *rAddr;
    ⟪dDegMarkNzOneLoop⟫ ]
  else [ rTmp ← rTmp ] ]

/-- Load CSR slice `[off[z], off[z + 1])` for `dDegCommitZLoop`. -/
def dDegCommitZInit : Code .standard 44 := ram[
  rAddr ← rOffB + rZ;
  rJ ← *rAddr;
  rAddr ← rAddr + rOne;
  rJEnd ← *rAddr ]

/-- One step of `dDegCommitZLoop`: load neighbor `rU := edge[rJ]`, call `dDegMarkNzOneCode`,
and advance `rJ`. -/
def dDegCommitZStep : Code .standard 44 :=
  (ram[ rAddr ← rEdgeB + rJ; rU ← *rAddr ]).seq
    (dDegMarkNzOneCode.seq (ram[ rJ ← rJ + rOne ]))

/-- Apply `dDegMarkNzOneCode` to each `u ∈ adj z`. -/
def dDegCommitZLoop : Code .standard 44 :=
  Code.loop (Cond.lt rJ rJEnd) dDegCommitZStep

/-- Mark every `u ∈ N[z]` via `markNzOne`, matching `commitZ G st z`. -/
def dDegCommitZCode : Code .standard 44 :=
  (ram[ rU ← rZ ]).seq (dDegMarkNzOneCode.seq (dDegCommitZInit.seq dDegCommitZLoop))

private theorem dDegMarkNzOneCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2)))
    (st : DDegState G.n) (u : Fin G.n) (zval jval jend pt cd : ℕ) {s : Data 44}
    (hregs : DDegRegs G s) (hU : s.regs rU = u.val) (hZ : s.regs rZ = zval)
    (hJ : s.regs rJ = jval) (hJE : s.regs rJEnd = jend) (hpt : s.regs rPoolTop = pt)
    (hcd : s.regs rCurDeg = cd) (hmem : DDegMemAt G st pt s.mem)
    (hnz_u : st.inNz u = false) :
    let st' := markNzOne G st u
    ∃ y, ExecWithin w dDegMarkNzOneCode s y (7 * (G.adj u).length + 14) ∧
      nzWeight G st' + ((G.adj u).length + 1) = nzWeight G st ∧
      (∀ v : Fin G.n, st'.inNz v = if v = u then true else st.inNz v) ∧
      blueWeight G st' = blueWeight G st ∧
      bucketLen G.n st' = bucketLen G.n st ∧
      availXWeight G st' ≤ availXWeight G st ∧
      st'.curDegPlusOne = st.curDegPlusOne ∧ st'.zList = st.zList ∧
      DDegRegs G y ∧ y.regs rZ = zval ∧ y.regs rJ = jval ∧ y.regs rJEnd = jend ∧
      y.regs rPoolTop = pt ∧ y.regs rCurDeg = cd ∧
      DDegMemAt G st' pt y.mem := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let st1 : DDegState G.n :=
    { st with
      availX := Function.update st.availX u false
      availZ := Function.update st.availZ u false }
  let st2 : DDegState G.n := { st1 with inNz := Function.update st1.inNz u true }
  have hread_nz : s.mem (5 + 7 * G.n + G.twoM + u.val) = 0 := by
    rw [hmem.hinNz u, hnz_u]; rfl
  let off0 := csrOffset G.adj u.val
  let off1 := csrOffset G.adj (u.val + 1)
  have hsucc : off1 = off0 + (G.adj u).length := G.csrOffset_succ_eq u
  have hfitOff1 : Fits w off1 :=
    hfit.of_le (by have := G.csrOffset_succ_le_twoM u; dsimp [off1]; omega)
  let curSt (k : ℕ) : DDegState G.n :=
    ((G.adj u).take k).foldl (fun s w => { s with availZ := Function.update s.availZ w false }) st2
  have hcur_fields : ∀ k, (curSt k).blue = st.blue ∧ (curSt k).inX = st.inX ∧
      (curSt k).psi = st.psi ∧ (curSt k).availX = st1.availX ∧ (curSt k).inNz = st2.inNz ∧
      (curSt k).blueDeg = st.blueDeg ∧ (curSt k).buckets = st.buckets ∧
      (curSt k).curDegPlusOne = st.curDegPlusOne ∧ (curSt k).zList = st.zList := by
    intro k
    have haux : ∀ (L : List (Fin G.n)) (s0 : DDegState G.n),
        let sf := L.foldl (fun s w => { s with availZ := Function.update s.availZ w false }) s0
        sf.blue = s0.blue ∧ sf.inX = s0.inX ∧ sf.psi = s0.psi ∧ sf.availX = s0.availX ∧
        sf.inNz = s0.inNz ∧ sf.blueDeg = s0.blueDeg ∧ sf.buckets = s0.buckets ∧
        sf.curDegPlusOne = s0.curDegPlusOne ∧ sf.zList = s0.zList := by
      intro L
      induction L with
      | nil => intro s0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | cons a rest ih => intro s0; exact ih _
    exact haux ((G.adj u).take k) st2
  let P (j : ℕ) (y : Data 44) : Prop :=
    DDegRegs G y ∧ y.regs rZ = zval ∧ y.regs rJ = jval ∧ y.regs rJEnd = jend ∧
    y.regs rPoolTop = pt ∧ y.regs rCurDeg = cd ∧ y.regs rKEnd = off1 ∧ off0 ≤ j ∧
    DDegMemAt G (curSt (j - off0)) pt y.mem
  have hloop_body (y : Data 44) (hy : P (y.regs rK) y) (hlt : y.regs rK < off1) :
      ∃ z, ExecWithin w (ram[ rAddr ← rEdgeB + rK; rW ← *rAddr; rAddr ← rAvailZB + rW;
          *rAddr ← rZero; rK ← rK + rOne ]) y z 5 ∧
        P (y.regs rK + 1) z ∧ z.regs rK = y.regs rK + 1 := by
    obtain ⟨hry, hrz, hrj, hrje, hrpt, hrcd, hke, hge, hcmem⟩ := hy
    let k := y.regs rK - off0
    have hk : k < (G.adj u).length := by omega
    let wv : Fin G.n := (G.adj u)[k]
    have hlt2 : y.regs rK < G.twoM := by
      have := G.csrOffset_succ_le_twoM u; dsimp [off1] at hlt; omega
    have hedge : y.mem (4 + G.n + y.regs rK) = wv.val := by
      rw [show 4 + G.n + y.regs rK = 4 + G.n + off0 + k by omega]
      exact hcmem.hcsr.2 u k hk
    have htake : (G.adj u).take (y.regs rK + 1 - off0) = (G.adj u).take k ++ [wv] := by
      rw [show y.regs rK + 1 - off0 = k + 1 by omega, List.take_succ_eq_append_getElem hk]
    have hcs_next : curSt (y.regs rK + 1 - off0) =
        { curSt k with availZ := Function.update (curSt k).availZ wv false } := by
      simp only [curSt, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    apply WP.exists_execWithin
    wram_exec [hry.hEdgeB, hry.hAvailZB, hry.hZero, hry.hOne, hedge]
    refine ⟨⟨hry.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_write _ _ |>.of_set (by decide) _,
      by wram_simp [hrz], by wram_simp [hrj], by wram_simp [hrje], by wram_simp [hrpt],
      by wram_simp [hrcd], by wram_simp [hke], by omega, ?_⟩, by wram_simp⟩
    rw [hcs_next]
    wram_simp [Data.write_mem, Data.set_mem]
    exact dDegMemAt_clearAvailZ hcmem wv
  let x₀ : Data 44 :=
    ((((((((((s.set rAddr (5 + 5 * G.n + G.twoM + u.val)).write
      (5 + 5 * G.n + G.twoM + u.val) 0).set rAddr (5 + 6 * G.n + G.twoM + u.val)).write
      (5 + 6 * G.n + G.twoM + u.val) 0).set rAddr (5 + 7 * G.n + G.twoM + u.val)).set rTmp 0).write
      (5 + 7 * G.n + G.twoM + u.val) 1).set rAddr (3 + u.val)).set rK off0).set rAddr
      (3 + u.val + 1)).set rKEnd off1
  have hx₀_mem : DDegMemAt G st2 pt x₀.mem := by
    have hmem0 : x₀.mem =
        Function.update (Function.update (Function.update s.mem
          (5 + 5 * G.n + G.twoM + u.val) 0) (5 + 6 * G.n + G.twoM + u.val) 0)
          (5 + 7 * G.n + G.twoM + u.val) 1 := by
      dsimp only [x₀]; wram_simp [Data.write_mem, Data.set_mem]
    rw [hmem0]
    exact dDegMemAt_setInNz (dDegMemAt_clearAvailZ (dDegMemAt_clearAvailX hmem u) u) u
  have hx₀_P : P (x₀.regs rK) x₀ :=
    ⟨hregs.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _ |>.of_write _ _
      |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_write _ _ |>.of_set (by decide) _
      |>.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _,
      by wram_simp [x₀, hZ], by wram_simp [x₀, hJ], by wram_simp [x₀, hJE], by wram_simp [x₀, hpt],
      by wram_simp [x₀, hcd], by wram_simp [x₀], by wram_simp [x₀]; exact le_rfl,
      by wram_simp [x₀, curSt]; exact hx₀_mem⟩
  have hex : ∃ y, ExecWithin w dDegMarkNzOneCode s y (7 * (G.adj u).length + 14) ∧ P off1 y := by
    have hm0 : s.mem (3 + u.val) = off0 := hmem.hcsr.1 u.val (Nat.le_of_lt u.isLt)
    have hm1 : s.mem (3 + u.val + 1) = off1 := by
      rw [show 3 + u.val + 1 = 3 + (u.val + 1) by omega]
      exact hmem.hcsr.1 (u.val + 1) (show u.val + 1 ≤ G.n by omega)
    apply WP.exists_execWithin
    unfold dDegMarkNzOneCode
    wram_exec [hregs.hAvailXB, hregs.hZero, hregs.hAvailZB, hregs.hInNzB, hregs.hOne, hregs.hOffB,
      hU, hread_nz, hm0, hm1]
    have hcall := ExecWithin.loop_count P (fun y hy => hy.2.2.2.2.2.2.1) hloop_body
      (x := x₀) (by wram_simp [x₀]; omega) hx₀_P
    have hsub : off1 - x₀.regs rK = (G.adj u).length := by wram_simp [x₀]; omega
    rw [hsub] at hcall
    wram_call hcall with y ⟨hPy, _⟩
    exact ⟨by omega, hPy⟩
  obtain ⟨y, hy_ex, hry, hrz, hrj, hrje, hrpt, hrcd, _, _, hcmem⟩ := hex
  have hst'_eq : curSt (off1 - off0) = markNzOne G st u := by
    rw [markNzOne_of_false hnz_u]
    simp only [curSt, show off1 - off0 = (G.adj u).length by omega, List.take_length, st2, st1]
  have hf := hcur_fields (off1 - off0)
  rw [hst'_eq] at hf
  refine ⟨y, hy_ex, ?_, ?_, ?_, ?_, ?_, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2, hry, hrz, hrj,
    hrje, hrpt, hrcd, by rwa [← hst'_eq]⟩
  · simp only [nzWeight, hf.2.2.2.2.1, st2, st1]
    exact sum_update_true_drop st.inNz (fun v => (G.adj v).length + 1) u hnz_u
  · intro v
    rw [hf.2.2.2.2.1]
    by_cases hvu : v = u
    · subst hvu; simp [st2, st1]
    · simp [st2, st1, hvu]
  · simp [blueWeight, hf.1]
  · simp [bucketLen, hf.2.2.2.2.2.2.1]
  · simp only [availXWeight, hf.2.2.2.1, st1]
    exact sum_blue_le_of_imp fun v hv => by
      by_cases hvu : v = u
      · subst hvu; simp at hv
      · simpa [hvu] using hv

theorem dDegCommitZCode_spec (G : CSRBlueRedGraph) {w : ℕ}
    (hfit : Fits w (G.n * G.n + 24 * (G.n + G.m + 2)))
    (st : DDegState G.n) (z : Fin G.n) (pt cd : ℕ) {s : Data 44}
    (hregs : DDegRegs G s) (hZ : s.regs rZ = z.val)
    (hpt : s.regs rPoolTop = pt) (hcd : s.regs rCurDeg = cd)
    (hmem : DDegMemAt G st pt s.mem)
    (hnz_z : st.inNz z = false) (hnz_adj : ∀ u ∈ G.adj z, st.inNz u = false) :
    let st' := commitZ G st z
    ∃ y t, ExecWithin w dDegCommitZCode s y t ∧
      t ≤ 20 * (nzWeight G st - nzWeight G st') + 10 ∧
      nzWeight G st' ≤ nzWeight G st ∧
      blueWeight G st' = blueWeight G st ∧
      bucketLen G.n st' = bucketLen G.n st ∧
      availXWeight G st' ≤ availXWeight G st ∧
      st'.curDegPlusOne = st.curDegPlusOne ∧ st'.zList = st.zList ∧
      DDegRegs G y ∧ y.regs rPoolTop = pt ∧ y.regs rCurDeg = cd ∧
      DDegMemAt G st' pt y.mem := by
  have h2m : G.twoM = 2 * G.m := G.twoM_eq_two_mul_m
  let s0 := s.set rU z.val
  have hs0 : ExecWithin (B := .standard) w (ram[ rU ← rZ ]) s s0 1 := by wram_exec [hZ]
  let st1 := markNzOne G st z
  obtain ⟨s1, hs1_ex, hnz1, hnz1_eq, hbw1, hbl1, hax1, hcd1, hzl1, hs1_r, hs1_z, _, _, hs1_pt,
      hs1_cd, hs1_mem⟩ :=
    dDegMarkNzOneCode_spec G hfit st z z.val (s0.regs rJ) (s0.regs rJEnd) pt cd (s := s0)
      (hregs.of_set (by decide) _) (by wram_simp [s0]) (by wram_simp [s0, hZ])
      rfl rfl (by wram_simp [s0, hpt]) (by wram_simp [s0, hcd]) hmem hnz_z
  let off0 := csrOffset G.adj z.val
  let off1 := csrOffset G.adj (z.val + 1)
  have hsucc : off1 = off0 + (G.adj z).length := G.csrOffset_succ_eq z
  have hfitOff1 : Fits w off1 :=
    hfit.of_le (by have := G.csrOffset_succ_le_twoM z; dsimp [off1]; omega)
  let s2 := (((s1.set rAddr (3 + z.val)).set rJ off0).set rAddr (3 + z.val + 1)).set rJEnd off1
  have hs2 : ExecWithin w dDegCommitZInit s1 s2 4 := by
    have hm0 : s1.mem (3 + z.val) = off0 := hs1_mem.hcsr.1 z.val (Nat.le_of_lt z.isLt)
    have hm1 : s1.mem (3 + z.val + 1) = off1 := by
      rw [show 3 + z.val + 1 = 3 + (z.val + 1) by omega]
      exact hs1_mem.hcsr.1 (z.val + 1) (show z.val + 1 ≤ G.n by omega)
    unfold dDegCommitZInit
    wram_exec [hs1_r.hOffB, hs1_z, hs1_r.hOne, hm0, hm1]
  let curSt (j : ℕ) : DDegState G.n := ((G.adj z).take (j - off0)).foldl (markNzOne G) st1
  let Inv (y : Data 44) : Prop :=
    let cs := curSt (y.regs rJ)
    DDegRegs G y ∧ y.regs rZ = z.val ∧ y.regs rPoolTop = pt ∧ y.regs rCurDeg = cd ∧
    y.regs rJEnd = off1 ∧ off0 ≤ y.regs rJ ∧ y.regs rJ ≤ off1 ∧
    nzWeight G cs ≤ nzWeight G st1 ∧
    (∀ k (hk : k < (G.adj z).length), y.regs rJ - off0 ≤ k → cs.inNz ((G.adj z)[k]) = false) ∧
    blueWeight G cs = blueWeight G st1 ∧
    bucketLen G.n cs = bucketLen G.n st1 ∧
    availXWeight G cs ≤ availXWeight G st1 ∧
    cs.curDegPlusOne = st1.curDegPlusOne ∧ cs.zList = st1.zList ∧
    DDegMemAt G cs pt y.mem
  let Φ (y : Data 44) : ℕ := 20 * nzWeight G (curSt (y.regs rJ))
  have hstep : ∀ y, Inv y → (Cond.lt rJ rJEnd).Holds y →
      ∃ y' t, ExecWithin w dDegCommitZStep y y' t ∧ Inv y' ∧ Φ y' + (t + 2) ≤ Φ y := by
    intro y ⟨hry, hrz, hrpt, hrcd, hjend, hge, hle, hnz, hrem_nz, hbw, hbl, hax, hcdi, hzli,
      hcmem⟩ hc
    have hlt : y.regs rJ < off1 := by simpa only [Cond.holds_lt, hjend] using hc
    let k := y.regs rJ - off0
    have hk : k < (G.adj z).length := by omega
    let uv : Fin G.n := (G.adj z)[k]
    have hlt2 : y.regs rJ < G.twoM := by
      have := G.csrOffset_succ_le_twoM z; dsimp [off1] at hlt; omega
    have hedge : y.mem (4 + G.n + y.regs rJ) = uv.val := by
      rw [show 4 + G.n + y.regs rJ = 4 + G.n + off0 + k by omega]
      exact hcmem.hcsr.2 z k hk
    have hnz_uv : (curSt (y.regs rJ)).inNz uv = false := hrem_nz k hk le_rfl
    let y1 := (y.set rAddr (4 + G.n + y.regs rJ)).set rU uv.val
    have hy1 : ExecWithin (B := .standard) w (ram[ rAddr ← rEdgeB + rJ; rU ← *rAddr ]) y y1 2 := by
      wram_exec [hry.hEdgeB, hedge]
    obtain ⟨y2, hy2, hnz2, hnz2_eq, hbw2, hbl2, hax2, hcd2, hzl2, hy2_r, hy2_z, hy2_j, hy2_je,
        hy2_pt, hy2_cd, hy2_mem⟩ :=
      dDegMarkNzOneCode_spec G hfit (curSt (y.regs rJ)) uv z.val (y.regs rJ) off1 pt cd (s := y1)
        (hry.of_set (by decide) _ |>.of_set (by decide) _)
        (by wram_simp [y1]) (by wram_simp [y1, hrz]) (by wram_simp [y1])
        (by wram_simp [y1, hjend]) (by wram_simp [y1, hrpt]) (by wram_simp [y1, hrcd])
        hcmem hnz_uv
    let y' := y2.set rJ (y.regs rJ + 1)
    have hy'_inc : ExecWithin (B := .standard) w (ram[ rJ ← rJ + rOne ]) y2 y' 1 := by
      wram_exec [hy2_r.hOne, hy2_j]
    have htake : (G.adj z).take (y.regs rJ + 1 - off0) = (G.adj z).take k ++ [uv] := by
      rw [show y.regs rJ + 1 - off0 = k + 1 by omega, List.take_succ_eq_append_getElem hk]
    have hcur_next : curSt (y'.regs rJ) = markNzOne G (curSt (y.regs rJ)) uv := by
      have hy'j : y'.regs rJ = y.regs rJ + 1 := by wram_simp [y']
      rw [hy'j]; simp only [curSt, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    refine ⟨y', 7 * (G.adj uv).length + 17, (hy1.seq (hy2.seq hy'_inc)).mono (by omega), ?_, ?_⟩
    · refine ⟨hy2_r.of_set (by decide) _, by wram_simp [y', hy2_z], by wram_simp [y', hy2_pt],
        by wram_simp [y', hy2_cd], by wram_simp [y', hy2_je], by wram_simp [y']; omega,
        by wram_simp [y']; omega, by rw [hcur_next]; omega, ?_,
        by rw [hcur_next, hbw2, hbw], by rw [hcur_next, hbl2, hbl],
        by rw [hcur_next]; exact hax2.trans hax, by rw [hcur_next, hcd2, hcdi],
        by rw [hcur_next, hzl2, hzli], by rw [hcur_next]; exact hy2_mem⟩
      intro k' hk' hk'_ge
      rw [hcur_next, hnz2_eq]
      have hy'j : y'.regs rJ = y.regs rJ + 1 := by wram_simp [y']
      have hne_u : (G.adj z)[k'] ≠ uv := by
        intro heq
        have hinj := (List.nodup_iff_injective_getElem.mp (G.nodup z))
          (a₁ := ⟨k', hk'⟩) (a₂ := ⟨k, hk⟩) heq
        have hv := congrArg Fin.val hinj
        dsimp at hv; omega
      simp only [hne_u, ↓reduceIte]
      exact hrem_nz k' hk' (by omega)
    · dsimp only [Φ]
      rw [hcur_next]
      omega
  have hs2_cur : curSt (s2.regs rJ) = st1 := by
    have hj : s2.regs rJ = off0 := by wram_simp [s2]
    simp [curSt, hj]
  have hs2_inv : Inv s2 :=
    ⟨hs1_r.of_set (by decide) _ |>.of_set (by decide) _ |>.of_set (by decide) _
      |>.of_set (by decide) _,
      by wram_simp [s2, hs1_z], by wram_simp [s2, hs1_pt], by wram_simp [s2, hs1_cd],
      by wram_simp [s2], by wram_simp [s2]; exact le_rfl, by wram_simp [s2]; omega,
      by rw [hs2_cur],
      fun k hk _ => by
        rw [hs2_cur, hnz1_eq]
        have hne : (G.adj z)[k] ≠ z := fun heq => by
          have hm := List.getElem_mem hk; rw [heq] at hm; exact G.loopless z hm
        simp only [hne, ↓reduceIte]
        exact hnz_adj _ (List.getElem_mem hk),
      by rw [hs2_cur], by rw [hs2_cur], by rw [hs2_cur], by rw [hs2_cur], by rw [hs2_cur],
      by rw [hs2_cur]; exact hs1_mem⟩
  obtain ⟨y, hy_loop, ⟨hry, _, hrpt, hrcd, hjend, _, _, hnz, _, hbw, hbl, hax, hcdi, hzli, hcmem⟩,
      hstop, _⟩ := execWithin_loop_potential_diff Inv Φ hstep s2 hs2_inv
  have hjeq : y.regs rJ = off1 := by
    simp only [Cond.holds_lt, hjend, not_lt] at hstop; omega
  have hcur_fin : curSt (y.regs rJ) = commitZ G st z := by
    rw [hjeq, commitZ_eq]
    simp only [curSt, show off1 - off0 = (G.adj z).length by omega, List.take_length, st1]
  have hΦ2 : Φ s2 = 20 * nzWeight G st1 := by dsimp only [Φ]; rw [hs2_cur]
  have hΦy : Φ y = 20 * nzWeight G (commitZ G st z) := by dsimp only [Φ]; rw [hcur_fin]
  rw [hcur_fin] at hnz hbw hbl hax hcdi hzli hcmem
  dsimp only [st1] at hnz hbw hbl hax hcdi hzli hΦ2
  refine ⟨y, 1 + (7 * (G.adj z).length + 14) + 4 + (Φ s2 - Φ y + 2),
    (hs0.seq (hs1_ex.seq (hs2.seq hy_loop))).mono (by omega), ?_, by omega,
    hbw.trans hbw1, hbl.trans hbl1, hax.trans hax1, hcdi.trans hcd1, hzli.trans hzl1,
    hry, hrpt, hrcd, hcmem⟩
  rw [hΦ2, hΦy]; omega

end CommitZ

end Papers.arxiv_2106_14169
